#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <assert.h>

#include "memory.h"
#include "fail.h"
#include "address.h"
#include "block_header.h"
#include "vmtypes.h"

#define FREE_LIST_COUNT 32
#define LARGE_FREE_LIST (FREE_LIST_COUNT - 1)
#define NULL_ADDR ((value)0)

struct memory {
  value* start;       // beginning of the VM address space
  value* end;         // one word past the VM address space
  value* heap_start;  // first heap word, always a block header
  value* heap_end;    // one word past the heap

  // One bit per heap word.
  value* bitmap;
  size_t bitmap_words;

  // Segregated free lists.  For free blocks of payload size > 0, the first
  // payload word stores the virtual address of the next free block.
  value* free_lists[FREE_LIST_COUNT];
};

char* memory_get_identity() {
  return "mark-and-sweep GC with bitmap and segregated free lists";
}

static size_t ceil_div(size_t n, size_t d) {
  return (n + d - 1) / d;
}

static size_t heap_word_count(memory* self) {
  return (size_t)(self->heap_end - self->heap_start);
}

static bool ptr_in_vm(memory* self, const value* ptr) {
  return ptr >= self->start && ptr <= self->end;
}

static bool block_has_heap_header(memory* self, const value* block) {
  if (!self->heap_start || !self->heap_end)
    return false;
  if (block < self->heap_start + HEADER_SIZE || block > self->heap_end)
    return false;

  const value* header = block - HEADER_SIZE;
  return header >= self->heap_start && header < self->heap_end;
}

static size_t bitmap_index_for_block(memory* self, const value* block) {
  assert(block_has_heap_header(self, block));

  // Normal L3 block addresses point to the first payload word.  Size-0 blocks
  // have no payload word, so their header word is used as their bitmap slot.
  if (block_size(block) == 0)
    return (size_t)((block - HEADER_SIZE) - self->heap_start);

  assert(block < self->heap_end);
  return (size_t)(block - self->heap_start);
}

static bool bitmap_get(memory* self, const value* block) {
  const size_t index = bitmap_index_for_block(self, block);
  assert(index < heap_word_count(self));
  const size_t word = index / VALUE_BITS;
  const size_t bit = index % VALUE_BITS;
  assert(word < self->bitmap_words);
  return (self->bitmap[word] & ((value)1u << bit)) != 0;
}

static void bitmap_set(memory* self, const value* block) {
  const size_t index = bitmap_index_for_block(self, block);
  assert(index < heap_word_count(self));
  const size_t word = index / VALUE_BITS;
  const size_t bit = index % VALUE_BITS;
  assert(word < self->bitmap_words);
  self->bitmap[word] |= ((value)1u << bit);
}

static void bitmap_clear(memory* self, const value* block) {
  const size_t index = bitmap_index_for_block(self, block);
  assert(index < heap_word_count(self));
  const size_t word = index / VALUE_BITS;
  const size_t bit = index % VALUE_BITS;
  assert(word < self->bitmap_words);
  self->bitmap[word] &= ~((value)1u << bit);
}

static int free_list_index(value size) {
  return size < LARGE_FREE_LIST ? (int)size : LARGE_FREE_LIST;
}

static value* next_free_block(memory* self, value* block) {
  assert(block_size(block) > 0);
  return block[0] == NULL_ADDR ? NULL : addr_v_to_p(self->start, block[0]);
}

static void set_next_free_block(memory* self, value* block, value* next) {
  assert(block_size(block) > 0);
  block[0] = next ? addr_p_to_v(self->start, next) : NULL_ADDR;
}

static void clear_free_lists(memory* self) {
  for (int i = 0; i < FREE_LIST_COUNT; ++i)
    self->free_lists[i] = NULL;
}

static void insert_free_block(memory* self, value* block) {
  assert(block_tag(block) == tag_FreeBlock);
  assert(block_has_heap_header(self, block));
  bitmap_clear(self, block);

  if (block_size(block) == 0)
    return;

  const int index = free_list_index(block_size(block));
  set_next_free_block(self, block, self->free_lists[index]);
  self->free_lists[index] = block;
}

static value* detach_suitable_free_block(memory* self, value size) {
  const int start_index = free_list_index(size);

  for (int i = start_index; i < FREE_LIST_COUNT; ++i) {
    value* previous = NULL;
    value* current = self->free_lists[i];

    while (current) {
      assert(block_tag(current) == tag_FreeBlock);
      assert(block_size(current) > 0);
      value* next = next_free_block(self, current);

      if (block_size(current) >= size) {
        if (previous)
          set_next_free_block(self, previous, next);
        else
          self->free_lists[i] = next;
        return current;
      }

      previous = current;
      current = next;
    }
  }

  return NULL;
}

static void remove_free_block(memory* self, value* target) {
  if (!target || block_size(target) == 0)
    return;
  int index = free_list_index(block_size(target));
  value* previous = NULL;
  value* current = self->free_lists[index];
  while (current) {
    value* next = next_free_block(self, current);
    if (current == target) {
      if (previous) set_next_free_block(self, previous, next);
      else self->free_lists[index] = next;
      return;
    }
    previous = current;
    current = next;
  }
}

static void make_free_block(memory* self, value* block, value size) {
  block_set_tag_size(block, tag_FreeBlock, size);
  insert_free_block(self, block);
}

typedef struct {
  value** data;
  size_t size;
  size_t capacity;
} mark_stack;

static void mark_stack_init(mark_stack* stack) {
  stack->capacity = 1024;
  stack->size = 0;
  stack->data = malloc(stack->capacity * sizeof(value*));
  if (!stack->data)
    fail("cannot allocate garbage-collector marking stack");
}

static void mark_stack_destroy(mark_stack* stack) {
  free(stack->data);
  stack->data = NULL;
  stack->size = 0;
  stack->capacity = 0;
}

static void mark_stack_push(mark_stack* stack, value* block) {
  if (stack->size == stack->capacity) {
    const size_t new_capacity = stack->capacity * 2;
    value** new_data = realloc(stack->data, new_capacity * sizeof(value*));
    if (!new_data)
      fail("cannot grow garbage-collector marking stack");
    stack->data = new_data;
    stack->capacity = new_capacity;
  }
  stack->data[stack->size++] = block;
}

static value* mark_stack_pop(mark_stack* stack) {
  assert(stack->size > 0);
  return stack->data[--stack->size];
}

static bool mark_stack_is_empty(const mark_stack* stack) {
  return stack->size == 0;
}

static void mark_heap_block(memory* self, value* block, mark_stack* stack) {
  if (!block_has_heap_header(self, block))
    return;
  if (!bitmap_get(self, block))
    return;

  // During marking, a cleared bit means “marked”.
  bitmap_clear(self, block);
  mark_stack_push(stack, block);
}

static void mark_value(memory* self, value maybe_addr, mark_stack* stack) {
  if ((maybe_addr & (VALUE_BYTES - 1)) != 0)
    return;

  const size_t word_index = (size_t)(maybe_addr >> LOG2_VALUE_BYTES);
  const size_t memory_words = (size_t)(self->end - self->start);
  if (word_index > memory_words)
    return;

  mark_heap_block(self, self->start + word_index, stack);
}

static bool looks_like_top_frame(memory* self, value* block) {
  if (!ptr_in_vm(self, block))
    return false;
  if (block <= self->start || block > self->heap_start)
    return false;
  return block_tag(block) == tag_RegisterFrame;
}

static void scan_block_fields(memory* self, value* block, mark_stack* stack) {
  const tag block_kind = block_tag(block);
  const value size = block_size(block);

  if (block_kind == tag_String)
    return;

  const value first_field = block_kind == tag_Function ? 1 : 0;
  for (value i = first_field; i < size; ++i)
    mark_value(self, block[i], stack);
}

static void scan_top_frame(memory* self, value* frame, mark_stack* stack) {
  if (!looks_like_top_frame(self, frame))
    return;

  scan_block_fields(self, frame, stack);

  // The caller can be in the other top-frame block, which is outside the heap
  // and would not be found by ordinary heap marking.
  if (block_size(frame) > 1 && (frame[1] & (VALUE_BYTES - 1)) == 0) {
    const size_t word_index = (size_t)(frame[1] >> LOG2_VALUE_BYTES);
    const size_t memory_words = (size_t)(self->end - self->start);
    if (word_index <= memory_words) {
      value* maybe_other_frame = self->start + word_index;
      if (maybe_other_frame != frame && looks_like_top_frame(self, maybe_other_frame))
        scan_block_fields(self, maybe_other_frame, stack);
    }
  }
}

static void mark_from_roots(memory* self, value* root, value* extra_root) {
  mark_stack stack;
  mark_stack_init(&stack);

  scan_top_frame(self, root, &stack);

  if (extra_root) {
    if (block_has_heap_header(self, extra_root))
      mark_heap_block(self, extra_root, &stack);
    else
      scan_top_frame(self, extra_root, &stack);
  }

  while (!mark_stack_is_empty(&stack))
    scan_block_fields(self, mark_stack_pop(&stack), &stack);

  mark_stack_destroy(&stack);
}

static void sweep(memory* self) {
  clear_free_lists(self);

  value* cursor = self->heap_start;
  while (cursor < self->heap_end) {
    value* block = cursor + HEADER_SIZE;
    const value size = block_size(block);
    const size_t total_size = (size_t)size + HEADER_SIZE;
    assert(cursor + total_size <= self->heap_end);

    const bool unreachable =
      block_tag(block) != tag_FreeBlock && bitmap_get(self, block);
    const bool already_free = block_tag(block) == tag_FreeBlock;

    if (unreachable || already_free) {
      value* free_header = cursor;
      size_t free_total_size = 0;

      do {
        value* free_block = cursor + HEADER_SIZE;
        const value free_size = block_size(free_block);
        const size_t free_block_total_size = (size_t)free_size + HEADER_SIZE;
        assert(cursor + free_block_total_size <= self->heap_end);

        if (block_tag(free_block) != tag_FreeBlock)
          bitmap_clear(self, free_block);

        free_total_size += free_block_total_size;
        cursor += free_block_total_size;

        if (cursor >= self->heap_end)
          break;

        value* next_block = cursor + HEADER_SIZE;
        const bool next_unreachable =
          block_tag(next_block) != tag_FreeBlock && bitmap_get(self, next_block);
        const bool next_free = block_tag(next_block) == tag_FreeBlock;
        if (!next_unreachable && !next_free)
          break;
      } while (true);

      assert(free_total_size >= HEADER_SIZE);
      assert(free_total_size - HEADER_SIZE <= 0xFFFFFFu);
      make_free_block(self, free_header + HEADER_SIZE,
                      (value)(free_total_size - HEADER_SIZE));
    } else {
      // Reachable allocated blocks were marked by clearing their bitmap bit.
      // Restore the between-GCs invariant: allocated blocks have a set bit.
      bitmap_set(self, block);
      cursor += total_size;
    }
  }
}

static void collect(memory* self, value* root, value* extra_root) {
  mark_from_roots(self, root, extra_root);
  sweep(self);
}

static value* allocate_from_free_block(memory* self, tag tag, value size, value* free_block) {
  assert(block_tag(free_block) == tag_FreeBlock);
  assert(block_size(free_block) >= size);

  const value old_size = block_size(free_block);
  const size_t leftover_words = (size_t)old_size - size;

  block_set_tag_size(free_block, tag, size);
  bitmap_set(self, free_block);

  if (leftover_words > 0) {
    value* leftover_block = free_block + size + HEADER_SIZE;
    make_free_block(self, leftover_block, (value)(leftover_words - HEADER_SIZE));
  }

  return free_block;
}

static value* memory_allocate_internal(memory* self,
                                       tag tag,
                                       value size,
                                       value* root,
                                       value* extra_root) {
  assert(tag <= 0xFF);
  assert(size <= 0xFFFFFFu);

  value* free_block = detach_suitable_free_block(self, size);
  if (!free_block) {
    collect(self, root, extra_root);
    free_block = detach_suitable_free_block(self, size);
  }

  if (!free_block)
    fail("no memory left (block of size %u requested)", size);

  return allocate_from_free_block(self, tag, size, free_block);
}

memory* memory_create(size_t total_byte_size) {
  const size_t effective_words = total_byte_size / sizeof(value);

  value* memory_start = calloc(effective_words, sizeof(value));
  if (!memory_start)
    fail("cannot allocate %zd bytes of memory", total_byte_size);

  memory* self = calloc(1, sizeof(memory));
  if (!self)
    fail("cannot allocate memory");

  self->start = memory_start;
  self->end = memory_start + effective_words;
  return self;
}

void memory_destroy(memory* self) {
  free(self->start);
  free(self);
}

value* memory_get_start(memory* self) {
  return self->start;
}

value* memory_get_end(memory* self) {
  return self->end;
}

void memory_set_heap_start(memory* self, value* heap_start) {
  assert(heap_start >= self->start && heap_start < self->end);

  const size_t available_words = (size_t)(self->end - heap_start);
  if (available_words < HEADER_SIZE + 1)
    fail("not enough memory for heap and GC bitmap");

  size_t bitmap_words = ceil_div(available_words, VALUE_BITS + 1);
  while (bitmap_words < available_words &&
         ceil_div(available_words - bitmap_words, VALUE_BITS) > bitmap_words)
    ++bitmap_words;
  while (bitmap_words > 0 &&
         ceil_div(available_words - bitmap_words + 1, VALUE_BITS) <= bitmap_words - 1)
    --bitmap_words;

  const size_t heap_words = available_words - bitmap_words;
  if (heap_words < HEADER_SIZE + 1)
    fail("not enough memory for heap and GC bitmap");

  self->heap_start = heap_start;
  self->heap_end = heap_start + heap_words;
  self->bitmap = self->heap_end;
  self->bitmap_words = bitmap_words;
  memset(self->bitmap, 0, self->bitmap_words * sizeof(value));
  clear_free_lists(self);

  value* initial_block = self->heap_start + HEADER_SIZE;
  make_free_block(self, initial_block, (value)(heap_words - HEADER_SIZE));
}

value* memory_allocate(memory* self,
                       tag tag,
                       value size,
                       value* root) {
  return memory_allocate_internal(self, tag, size, root, NULL);
}

value* memory_copy_of_block(memory* self, value* block, value* root) {
  tag tag = block_tag(block);
  value size = block_size(block);
  value* copy = memory_allocate_internal(self, tag, size, root, block);
  memcpy(copy, block, size * sizeof(value));
  return copy;
}

void memory_free_block(memory* self, value* block) {
  if (!block_has_heap_header(self, block))
    return;

  value* header = block - HEADER_SIZE;
  size_t total_size = (size_t)block_size(block) + HEADER_SIZE;
  bitmap_clear(self, block);

  value* next_header = header + total_size;
  if (next_header < self->heap_end) {
    value* next_block = next_header + HEADER_SIZE;
    if (block_tag(next_block) == tag_FreeBlock) {
      remove_free_block(self, next_block);
      total_size += (size_t)block_size(next_block) + HEADER_SIZE;
    }
  }

  assert(total_size >= HEADER_SIZE);
  assert(total_size - HEADER_SIZE <= 0xFFFFFFu);
  block = header + HEADER_SIZE;
  make_free_block(self, block, (value)(total_size - HEADER_SIZE));
}

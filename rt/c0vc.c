#include <limits.h>
#include <stdbool.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif

#define C0VC_ARRAY_HEADER_SIZE ((int)sizeof(int64_t))

extern int _c0_main(void);

#ifndef C0VC_NO_MAIN
int main(void) {
  printf("%d\n", _c0_main());
  return 0;
}
#endif

/* Run-time failures print `FILE:LINE:COL: error: MESSAGE` when the compiler
   knows the source position, as for contract checks, else `error: MESSAGE`. */

/* Print `msg` and end the program with signal `sig`, as cc0 does. A failed
   check is not a crash, so no core dump is written: crash reporters such as
   apport ignore `ulimit -c 0` and can take seconds per failure. */
static void __c0vc_fail(const char *prefix, const char *msg, int sig) {
  fflush(stdout);
  fprintf(stderr, "%s%s\n", prefix, msg);
  fflush(stderr);
#ifdef __linux__
  prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);
#endif
  raise(sig);
  exit(1);
}

void __c0vc_abort(const char *msg) {
  __c0vc_fail("", msg, SIGABRT);
}

void __c0vc_memory_error(const char *msg) {
  __c0vc_fail("error: ", msg, SIGUSR2);
}

void __c0vc_arith_error(const char *msg) {
  __c0vc_fail("error: ", msg, SIGFPE);
}

void __c0vc_error(const char *msg) {
  __c0vc_abort(msg);
}

void __c0vc_assert(bool cond, const char *msg) {
  if (!cond) {
    __c0vc_abort(msg);
  }
}

int __c0vc_checked_div(int lhs, int rhs) {
  if (rhs == 0) {
    __c0vc_arith_error("division by zero");
  }
  if (lhs == INT_MIN && rhs == -1) {
    __c0vc_arith_error("division overflow");
  }
  return lhs / rhs;
}

int __c0vc_checked_mod(int lhs, int rhs) {
  if (rhs == 0) {
    __c0vc_arith_error("modulo by zero");
  }
  if (lhs == INT_MIN && rhs == -1) {
    __c0vc_arith_error("modulo overflow");
  }
  return lhs % rhs;
}

int __c0vc_checked_shr(int lhs, int rhs) {
  if (rhs < 0 || rhs >= 32) {
    __c0vc_arith_error("shift amount out of range");
  }
  return lhs >> rhs;
}

int __c0vc_checked_shl(int lhs, int rhs) {
  if (rhs < 0 || rhs >= 32) {
    __c0vc_arith_error("shift amount out of range");
  }
  return (int)((uint32_t)lhs << rhs);
}

void* __c0vc_alloc(int size) {
  if (size < 0) {
    __c0vc_abort("error: invalid allocation size");
  }
  size_t bytes = size == 0 ? 1 : (size_t)size;
  void* ptr = calloc(1, bytes);
  if (ptr == NULL) {
    __c0vc_abort("error: out of memory");
  }
  return ptr;
}

void* __c0vc_alloc_array(int count, int elem_size) {
  if (count < 0) {
    __c0vc_memory_error("negative array allocation size");
  }
  if (elem_size < 0) {
    __c0vc_abort("error: invalid array allocation size");
  }
  if (elem_size != 0 && count > (INT_MAX - C0VC_ARRAY_HEADER_SIZE) / elem_size) {
    __c0vc_memory_error("array allocation size overflow");
  }
  size_t bytes = (size_t)C0VC_ARRAY_HEADER_SIZE + ((size_t)count * (size_t)elem_size);
  char* raw = (char*)calloc(1, bytes);
  if (raw == NULL) {
    __c0vc_memory_error("out of memory");
  }
  *((int64_t*)raw) = (int64_t)count;
  return raw + C0VC_ARRAY_HEADER_SIZE;
}

void* __c0vc_check_ptr(void* ptr) {
  if (ptr == NULL) {
    __c0vc_memory_error("null pointer dereference");
  }
  return ptr;
}

int __c0vc_array_length(void* arr) {
  // The default array is NULL and has length 0, so every access to it is
  // out of bounds.
  if (arr == NULL) {
    return 0;
  }
  return (int)(*((int64_t*)((char*)arr - C0VC_ARRAY_HEADER_SIZE)));
}

void* __c0vc_check_array_access(void* arr, int index) {
  int length = __c0vc_array_length(arr);
  if (index < 0 || index >= length) {
    __c0vc_memory_error("array index out of bounds");
  }
  return arr;
}

/* The <string> and <conio> libraries. A C0 string is an immutable,
   NUL-terminated C string; NULL is the empty string, the default value of
   string fields and array elements. A C0 char is an int holding an ASCII code,
   and a char[] holds ints. Strings are never freed, like all C0 memory. */

static const char *__c0vc_str(const char *s) {
  return s == NULL ? "" : s;
}

/* A library precondition failed: abort as a failed contract does. */
static void __c0vc_lib_require(bool cond, const char *msg) {
  if (!cond) {
    __c0vc_fail("error: ", msg, SIGABRT);
  }
}

static char *__c0vc_str_alloc(size_t len) {
  if (len > INT_MAX) {
    __c0vc_memory_error("string too long");
  }
  char *s = (char *)malloc(len + 1);
  if (s == NULL) {
    __c0vc_memory_error("out of memory");
  }
  s[len] = '\0';
  return s;
}

int string_length(const char *s) {
  return (int)strlen(__c0vc_str(s));
}

int string_charat(const char *s, int idx) {
  s = __c0vc_str(s);
  __c0vc_lib_require(0 <= idx && (size_t)idx < strlen(s), "string_charat: index out of bounds");
  return (unsigned char)s[idx];
}

const char *string_join(const char *a, const char *b) {
  a = __c0vc_str(a);
  b = __c0vc_str(b);
  size_t la = strlen(a), lb = strlen(b);
  char *s = __c0vc_str_alloc(la + lb);
  memcpy(s, a, la);
  memcpy(s + la, b, lb);
  return s;
}

const char *string_sub(const char *a, int start, int end) {
  a = __c0vc_str(a);
  __c0vc_lib_require(0 <= start && start <= end && (size_t)end <= strlen(a),
                     "string_sub: range out of bounds");
  char *s = __c0vc_str_alloc((size_t)(end - start));
  memcpy(s, a + start, (size_t)(end - start));
  return s;
}

bool string_equal(const char *a, const char *b) {
  return strcmp(__c0vc_str(a), __c0vc_str(b)) == 0;
}

int string_compare(const char *a, const char *b) {
  int c = strcmp(__c0vc_str(a), __c0vc_str(b));
  return c < 0 ? -1 : c > 0 ? 1 : 0;
}

const char *string_fromint(int i) {
  char buf[16];
  int n = snprintf(buf, sizeof buf, "%d", i);
  char *s = __c0vc_str_alloc((size_t)n);
  memcpy(s, buf, (size_t)n);
  return s;
}

const char *string_frombool(bool b) {
  return b ? "true" : "false";
}

const char *string_fromchar(int c) {
  __c0vc_lib_require(c != 0, "string_fromchar: the character is '\\0'");
  char *s = __c0vc_str_alloc(1);
  s[0] = (char)c;
  return s;
}

const char *string_tolower(const char *a) {
  a = __c0vc_str(a);
  size_t len = strlen(a);
  char *s = __c0vc_str_alloc(len);
  for (size_t i = 0; i < len; i++) {
    s[i] = ('A' <= a[i] && a[i] <= 'Z') ? (char)(a[i] - 'A' + 'a') : a[i];
  }
  return s;
}

bool string_terminated(int *A, int n) {
  __c0vc_lib_require(0 <= n && n <= __c0vc_array_length(A),
                     "string_terminated: length out of bounds");
  for (int i = 0; i < n; i++) {
    if (A[i] == 0) {
      return true;
    }
  }
  return false;
}

int *string_to_chararray(const char *s) {
  s = __c0vc_str(s);
  int len = string_length(s);
  if (len == INT_MAX) {
    __c0vc_memory_error("string too long");
  }
  int *A = (int *)__c0vc_alloc_array(len + 1, (int)sizeof(int));
  for (int i = 0; i < len; i++) {
    A[i] = (unsigned char)s[i];
  }
  return A;
}

const char *string_from_chararray(int *A) {
  int n = __c0vc_array_length(A);
  int len = 0;
  while (len < n && A[len] != 0) {
    len++;
  }
  __c0vc_lib_require(len < n, "string_from_chararray: the array is not terminated by '\\0'");
  char *s = __c0vc_str_alloc((size_t)len);
  for (int i = 0; i < len; i++) {
    s[i] = (char)A[i];
  }
  return s;
}

int char_ord(int c) {
  return c;
}

int char_chr(int n) {
  __c0vc_lib_require(0 <= n && n <= 127, "char_chr: not an ASCII code");
  return n;
}

void print(const char *s) {
  fputs(__c0vc_str(s), stdout);
}

void println(const char *s) {
  fputs(__c0vc_str(s), stdout);
  fputc('\n', stdout);
}

void printint(int i) {
  printf("%d", i);
}

void printbool(bool b) {
  fputs(b ? "true" : "false", stdout);
}

void printchar(int c) {
  fputc(c, stdout);
}

void flush(void) {
  fflush(stdout);
}

bool eof(void) {
  int c = getchar();
  if (c == EOF) {
    return true;
  }
  ungetc(c, stdin);
  return false;
}

const char *readline(void) {
  __c0vc_lib_require(!eof(), "readline: end of input");
  size_t cap = 64, len = 0;
  char *buf = (char *)malloc(cap);
  if (buf == NULL) {
    __c0vc_memory_error("out of memory");
  }
  int c;
  while ((c = getchar()) != EOF && c != '\n') {
    if (len + 1 == cap) {
      cap *= 2;
      buf = (char *)realloc(buf, cap);
      if (buf == NULL) {
        __c0vc_memory_error("out of memory");
      }
    }
    buf[len++] = (char)c;
  }
  if (len > 0 && buf[len - 1] == '\r') {
    len--;
  }
  buf[len] = '\0';
  return buf;
}

#ifdef C0VC_WITH_LIB
typedef int c0_float;
typedef void* c0_double;

union float_or_int {
  int as_int;
  float as_float;
};

union double_or_ptr {
  void* as_ptr;
  double as_double;
};

c0_float fadd(c0_float a, c0_float b) {
  union float_or_int x; x.as_int = a;
  union float_or_int y; y.as_int = b;
  union float_or_int z; z.as_float = x.as_float + y.as_float;
  return z.as_int;
}

c0_float fsub(c0_float a, c0_float b) {
  union float_or_int x; x.as_int = a;
  union float_or_int y; y.as_int = b;
  union float_or_int z; z.as_float = x.as_float - y.as_float;
  return z.as_int;
}

c0_float fmul(c0_float a, c0_float b) {
  union float_or_int x; x.as_int = a;
  union float_or_int y; y.as_int = b;
  union float_or_int z; z.as_float = x.as_float * y.as_float;
  return z.as_int;
}

c0_float fdiv(c0_float a, c0_float b) {
  union float_or_int x; x.as_int = a;
  union float_or_int y; y.as_int = b;
  union float_or_int z; z.as_float = x.as_float / y.as_float;
  return z.as_int;
}

bool fless(c0_float a, c0_float b) {
  union float_or_int x; x.as_int = a;
  union float_or_int y; y.as_int = b;
  return x.as_float < y.as_float;
}

c0_float itof(int a) {
  union float_or_int x; x.as_float = (float)a;
  return x.as_int;
}

int ftoi(c0_float a) {
  union float_or_int x; x.as_int = a;
  return (int)x.as_float;
}

c0_double dadd(c0_double a, c0_double b) {
  union double_or_ptr x; x.as_ptr = a;
  union double_or_ptr y; y.as_ptr = b;
  union double_or_ptr z; z.as_double = x.as_double + y.as_double;
  return z.as_ptr;
}

c0_double dsub(c0_double a, c0_double b) {
  union double_or_ptr x; x.as_ptr = a;
  union double_or_ptr y; y.as_ptr = b;
  union double_or_ptr z; z.as_double = x.as_double - y.as_double;
  return z.as_ptr;
}

c0_double dmul(c0_double a, c0_double b) {
  union double_or_ptr x; x.as_ptr = a;
  union double_or_ptr y; y.as_ptr = b;
  union double_or_ptr z; z.as_double = x.as_double * y.as_double;
  return z.as_ptr;
}

c0_double ddiv(c0_double a, c0_double b) {
  union double_or_ptr x; x.as_ptr = a;
  union double_or_ptr y; y.as_ptr = b;
  union double_or_ptr z; z.as_double = x.as_double / y.as_double;
  return z.as_ptr;
}

bool dless(c0_double a, c0_double b) {
  union double_or_ptr x; x.as_ptr = a;
  union double_or_ptr y; y.as_ptr = b;
  return x.as_double < y.as_double;
}

c0_double itod(int a) {
  union double_or_ptr x; x.as_double = (float)a;
  return x.as_ptr;
}

int dtoi(c0_double a) {
  union double_or_ptr x; x.as_ptr = a;
  return (int)x.as_double;
}

void print_dub(c0_double a) {
  union double_or_ptr x; x.as_ptr = a;
  fprintf(stderr, "%g\n", x.as_double);
}

void print_fpt(c0_float a) {
  union float_or_int x; x.as_int = a;
  fprintf(stderr, "%g\n", x.as_float);
}

void print_int(int n) {
  fprintf(stderr, "%d\n", n);
}

void print_hex(int n) {
  fprintf(stderr, "0x%08X\n", n);
}
#endif

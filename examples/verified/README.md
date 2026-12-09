# Verified examples

Small C0 programs that `c0vc --verify` proves completely: no run-time error
(array bounds, NULL, division, shifts) and every contract holds.

| Program | What is proved |
|---|---|
| `max_array.c0` | The result is at least every element and is one of them. |
| `first_index.c0` | Linear search returns the first occurrence of `x`, or -1 when `x` is absent. |
| `stack.c0` | A bounded array stack keeps its representation invariant through `push` and `pop`. |
| `midpoint.c0` | `lo + (hi - lo) / 2` never overflows (checked int model). |
| `string_index.c0` | Finds the first occurrence of a character in a string; proves `index_of(',', "hello, world") == 5`. |

```sh
c0vc --verify examples/verified/max_array.c0
c0vc --verify --int-model=checked examples/verified/midpoint.c0
```

Each program also has a `main`, so it can be compiled with run-time contract
checks and run: `c0vc --emit=exe -d examples/verified/stack.c0`.

Quantified properties ("every element ...") are written as pure C0 functions
with a single search loop, like `ge_all` and `is_in`; the verifier turns those
into quantifiers. Properties that need induction, such as sortedness
implying `A[i] <= A[j]` for all `i < j`, are out of reach for now, so binary
search and sorting are not here yet.

To see a failure, change `i < n` to `i <= n` in `max_array.c0`. The verifier
flags the access `A[i]` (line 35) as possibly out of bounds and cannot prove
the invariant `i <= n` (line 32).

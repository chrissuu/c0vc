# c0vc

`c0vc` is a Lean 4 implementation of a C0/C1 frontend with two current
backends:

- an LLVM IR backend used for executable testing, and
- a StrataBoole backend used for verification-oriented output.

C0 is a safer subset of C developed at CMU for teaching foundational data
structures, algorithms, and imperative programming. Its emphasis on memory
safety, contracts, and local reasoning makes it a good fit for translation into
an imperative verification language.

## Installation

This project is built with Lean 4 and Lake. Install Lean using
[`elan`](https://github.com/leanprover/elan), then build the compiler:

```sh
lake build c0vc
```

The compiler is `.lake/build/bin/c0vc`. It embeds its C runtime, so it can be
copied anywhere on `PATH`. Run `c0vc --help` for the options.

### C0 Syntax Highlighting
Consider installing the C0 syntax highlighting Visual Studio Code extension, available [here](https://marketplace.visualstudio.com/items?itemName=15122staff.c0-lsp).


## Backends

The LLVM backend exists primarily as a validation path for the frontend. It lets
the compiler run generated programs, which is useful for testing a substantial part of the translation while the verified path is still being built.

The StrataBoole backend lowers typed C0/C1 programs into Boole and can run the
Strata verifier on the result. C0 runtime checks (null dereferences, array
bounds, division by zero, shifts, `assert`, `error`) and contracts
(`//@requires`, `//@ensures`, `//@loop_invariant`, `//@assert`) become proof
obligations, and failures are reported at the C0 source location. See
[`C0VC/StrataBoole/README.md`](C0VC/StrataBoole/README.md) for the translation
and memory model.

## Usage

Build the compiler with Lake:

```sh
lake build c0vc
```

Emit LLVM IR, or a linked executable. Executables are built with `$CC` if it
is set (it must accept LLVM IR, e.g. clang), otherwise with the first `clang`
on `PATH`, at `-O1` by default (`-O0` to `-O3` with `-O`):

```sh
lake exe c0vc --emit=llvm path/to/program.c0
lake exe c0vc --emit=exe path/to/program.c0
```

Add `-d` (`--dyn-check`) to check contracts at run time, like `cc0 -d`:
`@requires` on entry, `@ensures` before each return, `@assert` in place, and
loop invariants before every evaluation of the loop condition. A failed
contract aborts the program.

Emit StrataBoole:

```sh
lake exe c0vc --emit=boole path/to/program.c0
```

The Boole target writes `<input-basename>.boole.st` in the current working
directory, or the file given with `-o`. A `main` function is not required.

Verify a program (needs `z3` on `PATH`, or `--solver=cvc5`):

```sh
lake exe c0vc --verify path/to/program.c0
```

```text
program.c0:12:10: error: array index may be out of bounds
program.c0: 7 of 8 proof obligations verified
```

### Libraries

`#use <string>` and `#use <conio>` provide the C0 string and console
libraries; their contracts are in [`C0VC/Lib/`](C0VC/Lib). `#use "file.c0"`
includes another source file, once. The other C0 libraries (`<util>`,
`<parse>`, `<file>`, `<args>`, `<img>`, `<rand>`) are not provided yet.

```c
#use <string>
#use <conio>

int main() {
  string s = string_join("Hello, ", "world");
  println(s);
  return string_length(s);
}
```

`--int-model=bv32` (the default) uses exact 32-bit C0 arithmetic;
`--int-model=checked` uses unbounded integers and adds an overflow obligation to
every arithmetic operation. Run `c0vc --help` for all options.

## Tests

```sh
lake test                           # every suite
lake test -- verify/                # only tests whose path contains verify/
lake test -- --update               # rewrite the expected output
```

The suites need `z3` on `PATH` and a C compiler for `--emit=exe`. See
[tests/README.md](tests/README.md) for the layout.

## Repository Layout

- `C0VC/Ast/` contains the parsed, elaborated, and typed AST passes.
- `C0VC/LLVM/` contains the LLVM IR backend.
- `C0VC/StrataBoole/` contains the Boole IR, C0-to-Boole lowering, struct
  layout model, and text renderer.
- `Top.lean` wires the command-line frontend and emit targets together.
- `LANGUAGE.md` records C0/C1 language notes that affect this compiler.
- `WORKLOG.md` tracks design notes and implementation progress.

Both LLVM and StrataBoole backends share the modules in `Ast/` up through
`TypedAst`.

## Gaps
Known StrataBoole gaps include:

- contracts calling functions that allocate, and recursive or loop-based spec
  functions other than the standard search loop (these stay uninterpreted)
- framing finer than one heap map per struct field or array element type
- `\hastag` and C1 `void*`
- string literals in contracts; strings are described only through the
  `<string>` contracts and the lengths and characters of literals
- slow symbolic execution for long runs of straight-line writes to one map.

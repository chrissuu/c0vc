# Tests

`lake test` builds `c0vc` and runs every suite with the harness in
[Harness.lean](Harness.lean). Each test has an expected-output file next to it.

```sh
lake test                           # every suite
lake test -- run/ cli/              # only tests whose path contains run/ or cli/
lake test -- --update               # rewrite the expected output
lake test -- -j 4                   # 4 tests at a time (default: one per CPU)
```

The harness needs `z3` on `PATH` and a C compiler for `--emit=exe` (`clang` on
`PATH`, or `$CC`). Set `$C0VC` to test a binary other than
`.lake/build/bin/c0vc`.

| Suite | Directory | What runs | Expected output |
|---|---|---|---|
| `run` | `tests/run/*.c0` | `c0vc --emit=exe`, then the program | stdout, `stderr:` lines, exit status |
| `reject` | `tests/reject/*.c0` | `c0vc`, which must fail | the diagnostics |
| `verify` | `tests/verify/*.c0` | `c0vc --verify` | the verifier's report |
| `examples` | `examples/verified/*.c0` | `c0vc --verify` | must verify completely |
| `cli` | `tests/cli/*.args` | `c0vc` with the arguments in the file | stdout, `stderr:` lines, exit status |

A `// args: ...` line in a program adds compiler options, for example `-d` to
check contracts at run time or `-l lib.h0` for a library header.

## Differential check

In the `verify` and `examples` suites, every program that the verifier proves
completely and that has a `main` is also compiled with `-d` and run. It must
not fail: a contract failure, arithmetic error or memory error in a verified
program is a verifier bug.

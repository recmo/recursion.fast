# Single-binary prover build

Use the repository Nix development shell and the staged release sources
described in [open.md](open.md). The assembler consumes the compact matrix
from [typed.md](typed.md). Only the resulting `entry/prover/*.s` go into
the submission. Put the build directory outside the submitted entry.

```bash
t=submissions/final/packed674/unified/terminal
out=$(realpath .lake/674work/unified)
export GLIBC_STATIC_LIB=$(dirname "$(echo /nix/store/*-glibc-*-static/lib/libc.a)")
ps -eo pid,etime,rss,comm --sort=-rss | head
nice -n 19 bash "$t/package-native.sh" "$out" "$out/term-matrix.packed" \
    "$out/entry-native"
```

The optional fourth argument points to an existing `handoff.s` from
`unified/build.sh`. With it the script skips rebuilding that unchanged
witness sender. Use an empty target `prover/` directory. For local
iteration, `LINK_PREBUILT=1` reuses the generated accelerated terminal assembly
file in the build directory. Rebuild them after changing any terminal
source or matrix.

The pinned source digests are checked before modifying any CPU tier.
The original dispatch handles setup, CPU selection, worker startup and
the ready/go exchange. The hook runs after the successful
go branch and its input-line cleanup, just before a zero-argument
system time call. No caller-saved value is live across that call.
The hook therefore runs before the previous-proof thread, fresh leaf
prover, service connection and signature requests.

Missing and ordinary previous files return control to the existing
driver. Step 15 retains the existing two-borrow hook. Its 613,952-byte
output selects the final step. The new code checks the full checkpoint
including signatures and the statement before constructing the unified
argument and final proof. It writes one signed file, flushes done and
exits. It uses no inter-request state outside the runner's signed file.

The release uses a single accelerated terminal and requires x86-64-v4.
Packaging selects the layout supported by the submitted Lean verifier.
See [release staging](../README.md#release-staging-and-badge-checks) for
the archive, certificate and replay checks.

To test the hook against a signed step-15 checkpoint without a service,
run the following command. The valid checkpoint should reach the missing
socket. A modified signature should fail before connecting.

```bash
python3 -B "$t/check-hook.py" "$out/asm-accelerated/final.s" accelerated \
    "$out/stream15" 15
```

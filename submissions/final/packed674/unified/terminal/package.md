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
iteration, `LINK_PREBUILT=1` reuses both generated terminal assembly
files in the build directory. Rebuild them after changing any terminal
source or matrix.

The pinned source digests are checked before modifying any CPU tier.
The original dispatch handles setup, CPU selection, worker startup and
the ready/go exchange. In each tier the hook runs after the successful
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

The x86-64-v2 hook tests CPUID leaf 1, ECX bit 1. It selects the
accelerated terminal when PCLMULQDQ is present and the portable one
otherwise. The two v4 tiers select the accelerated terminal directly.
Both engines use the x86-64-v2 baseline. Only the accelerated engine
adds PCLMULQDQ. The generated assembly passes through the
pinned compatibility and symbol-renaming tools, including checks on
unconditional startup code. The link uses all nine assembly files and
the harness's static gcc flags. The extra Nix library search directory
only locates the development shell's static glibc.

## Targeted hook checks

Use a stream whose step 15 is a real signed checkpoint. The checks
link each assembly entry against a minimal launcher. They run without
a signer or oracle, so the valid checkpoint must reach a deliberately
absent test socket. A modified signature must fail before that point.
The missing previous file and an ordinary previous proof must both
return to the caller. Run the accelerated check on a PCLMULQDQ CPU.

```bash
for tier in portable accelerated; do
    python3 -B "$t/check-hook.py" "$out/asm-$tier/final.s" "$tier" \
        "$out/stream15" 15
done
```

These checks do not replace a timed and secure stream through the
assembled binary or certification against the final Lean submission.

## Local packaging result

The local build linked in 15.775 seconds. The static binary was
49,511,872 bytes. Both entry-point checks passed with the real
step-15 checkpoint. The assembly portion of the development package
fit the season limits.

| Metric | Used | Limit |
|---|---:|---:|
| Assembly files | 9 | 256 |
| Assembly bytes | 198,431,151 | 268,435,456 |
| Largest individual assembly file | 39,933,420 | 134,217,728 |

The four existing setup files from the checkpoint stream total
85,540,671 bytes. With those files the new binary would occupy
135,052,543 bytes of the 4,294,967,296-byte combined setup cap.

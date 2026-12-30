# Can intermediate WHIR tuning reach 97 pages?

At master's terminal rates and 15/12/9 queries, dropping the middle
binary fold gives 16 × 12,416 coefficients or 397,312 K words. A page is
4,096 words. All sixteen lanes must be available to reach this capacity.
The earlier 14-lane control carried only 84 live pages.

## WHIR screen

The [five-checkpoint layout](Fold.md) occupies 518,875 words, a deficit
of 121,563. Four typed compression passes and dense placement reduce
the modeled deficit to 97,108. [The screen](goal97.py) reuses the
[measured matrix counts](tuned.csv) with 25 words per checkpoint per
permutation, including the 450 other windows and a dummy. Each column
below gives excess K words over 97 pages. Negative values mean spare.

| Intermediate heights | Queries | Grinding | Five checkpoints | Four | Three |
|---|---|---|---:|---:|---:|
|22/20|31/20|20/20|97,108|34,708|−27,692|
|22/22|30/17|24/19|89,799|28,599|−32,601|
|23/22|27/17|21/19|86,804|26,004|−34,796|
|24/24 (7/5)|24/15|21/24|76,882|17,682|−41,518|
|26/26|20/13|20/20|65,567|8,167|−49,233|

The 26/26 schedule already exceeds the [fuel proxy](Fold.md) by more
than an order of magnitude. Its 31,541-word saving over the dense
control comes from 25,000 state words, 3,642 typed and 2,899 stream
words. Increasing intermediate domains further looks unpromising.

### How much could better opening checks save?

I generated an intentionally inadmissible 1+1 matrix at 22/20 to measure
the common cost. All five projection checks passed. It retained 133,766
typed words and 15,173 stream words after compression, versus 143,558
and 26,519 in the control. This diagnostic is outside the verifier.
It gives an optimistic cost proxy, without proving a lower bound.

With those small non-state regions, five checkpoints would permit
195,430 trace bytes. The real trace is 277,143. The quaternary schedule
model reproduces all 11 measured trace lengths and the diagnostic. For
heights 18 through 26, first fold seven, second fold four through seven
and at most 24 grinding bits per level, I relaxed admission to just
q × (height − log₂ low length) > 208. This follows from the strict
square-root agreement requirement and the query inequality. Even this
relaxation projects 248,335 bytes at best, with 19/13 draws at 26/26.
It leaves 99,969 words for typed and stream storage, 48,970 below the
1+1 proxy. The cap schedule and fixed transcript are assumptions of
this screen. A different verifier or transcript could change them.

## Three checkpoints

[The native layout test](checkpoints.rs) saves rounds 8, 16 and 24 at
stride 2,560. It matched every one of 2,560 final states against the
reference permutation, checked the real unsigned child trace digest
and round-tripped the 16-column address map. With the existing two-pass
typed allocation, the first free offset is 387,803, leaving 9,509 words.
The state, other inputs, stream plus signature, bits and typed regions
occupy 47, 2, 7, 1 and 38 aligned pages. [Lean](Fixed.lean) checks the
capacity and inverse mapping. Other windows use synthetic inputs and
the typed, bit and signature regions use labels.

The separate [95-live-page opening runs](fit97.csv) used synthetic
dense weights, 4/3/4, the revised conditional ticket from [Fixed.md](Fixed.md)
and an explicit nonce table. All three passed native replay and eight
mutations each. Median compact size was 30,753 bytes, prover 8.079 s,
reader 5.555 ms, 882 oracle calls. The earlier [master opening](timings.csv)
median was 32,072 bytes. This leaves 1,319 bytes of opening savings or
1,260 after the 59-byte reveal, before changing the sponge proof. The
fixed opening saves 1,298 bytes independently of path variation.
Timings come from separate local runs.

The risk is the eight-round sponge reduction. At the earlier rough
976 bytes per added round, four extra rounds over master's four would
cost about 3,904 bytes. That projection would erase the opening saving.
The next useful target is an eight-round reduction with less than 1,260
bytes of additional total overhead, or a different way to cut the cost
of the common trace. This is a storage result only. It leaves the signed
witness projection, composed soundness, fallback coverage, qV and fuel
proofs open. The production submission and fallback are unchanged.

## Reproduction

Use the repository development shell and staged paths from [Fold.md](Fold.md).
Running tune.sh with JOINT_DIR now checks both layouts. In a separate
scratch directory with Matrix.olean on LEAN_PATH and the tune.sh build
directory in TUNE, set p to the absolute positions directory and run

```sh
python3 -B "$p/goal97.py"
lean -j1 "$p/Fixed.lean"
for f in check reduce kernels; do cp "$TUNE/$f" .; done
unset WHIR_REVEAL
lean -j1 -s524288 --run "$p/Generate.lean" 20-1-1-20-20-2-22-6 > sizes
python3 -B "$p/census.py" < sizes > allresults
python3 -B "$p/goal97.py" --diagnostic
export RUSTFLAGS="-C target-cpu=native" CARGO_TARGET_DIR="$PWD/target"
python3 -B "$p/fixed.py" "$MASTER_NATIVE" "$PWD/fit97paid" fit97paid
cargo build --offline -j1 --release --manifest-path fit97paid/Cargo.toml
for seed in 739391 739392 739393; do
    export OPENING_FIXTURE="$PWD/fit97paid/$seed"
    mkdir "$OPENING_FIXTURE"
    target/release/bench_fit97paid "$seed" > "$OPENING_FIXTURE/log" 2>&1
done
python3 -B "$p/fixed_report.py" "$PWD" --fit97 > fit97.csv
```

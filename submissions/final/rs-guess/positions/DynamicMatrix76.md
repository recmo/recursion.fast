# 14/11/9 public matrix

[DynamicMatrix76Fast](DynamicMatrix76Fast.lean) supplies a pure `evaluate t : Trial.Entry.Capture.Matrix`. Its inputs are a reusable template, both expanded digest arrays, the batching challenge and the matrix point. The native reference scalar appears only in the [differential test](TestMatrix76.lean).

## Matrix construction

The staged `r14/src/public.bin.lz4` contains 1,648,897 terms. The plan changes exactly one 64-bit field in each of 32,812 terms. The [fixture builder](matrix_fixture76.py) removes all variable fields before grouping. It needs no statement, oracle, proof or matrix challenge.

| Component | Count |
|---|---:|
| Unchanged terms | 1,616,085 |
| Route updates | 1,756 |
| Real coefficient updates | 15,550 |
| Imaginary coefficient updates | 15,506 |
| Extra product constraints | 974 |
| Terms after adding the six taps per constraint | 1,654,741 |

The unchanged terms factor into 34,442 selector and high-coordinate groups. Their low-coordinate patterns share 516,977 taps across 16,741 distinct patterns. Each tap uses seven bits of the row and six bits of the column, plus a coefficient chosen from 253 fixed values. The test file occupies 3,460,456 bytes.

[DynamicMatrix76](DynamicMatrix76.lean) computes 11,137 coefficient words from the two public chains. The first 44 words bind all 11 digests. The 31 positions of the first layer contribute 23 words apiece. The 20 positions of the second layer contribute 519 apiece. The evaluator reuses the verifier's normalized vanishing and basis functions and the public coefficient lists. It also recomputes 1,756 route offsets, moves the two hidden digests to 154593 and the accumulator to 152555, and installs the translated product rows at row 524288.

## What is proved

* `evaluate_ok` gives the existing `Grid.Compact.CoefficientOk` contract for every template and both public arrays. This includes every batching challenge and point. The fast case computes on 41 coordinates and the fallback uses the original coefficient function through the staged chunk evaluator.
* [DynamicMatrix76Words](DynamicMatrix76Words.lean) proves that each four-word disclosure block is a complete digest, and the per-query coefficients at offsets `44 + 23*i` and `757 + 519*i` recover the reference evaluations after the leading position and vanishing factors. It proves all routing blocks use the corresponding four-way digits and cap offsets, with four copies for the four digest words.
* [DynamicMatrix76Packed](DynamicMatrix76Packed.lean) proves route offsets are at most 279. It proves that changing a packed address or either coefficient field and then decoding produces precisely the Lean term. The row, selector and column bounds hold when the template validation checks pass.
* [DynamicMatrix76Rows](DynamicMatrix76Rows.lean) proves that satisfying the installed matrix implies satisfaction of the 974 translated accumulator products and all typed rows before the public word moves. The proof uses the validity and reversibility guards. The `checked_ok` theorem obtains both from the static template check, which inspects individual low coordinates for reversibility only for groups whose high column coordinate is one of the six values affected by the move. Its `lift_rows` theorem additionally lifts the memory through all three symbolic sparse substitutions, given a `Sparse.Matches` hypothesis about the actual substitutions.

* [DynamicMatrix76Symbolic](DynamicMatrix76Symbolic.lean) gives an executable symbolic comparison. `finite_ok` proves that comparing the three expanded selectors on a finite row interval suffices for `Sparse.Matches` for all disclosures. A term names a column, an optional public offset, a list of coefficient indices and an extension-field scale. The full key is checked before combining terms. Hash or sort tag collisions cannot justify a merge. The public route region starts at 1,048,576, where all three inverse maps act as the identity.
* [DynamicMatrix76Plan](DynamicMatrix76Plan.lean) proves that the symbolic rendering of a valid template yields the actual `formRows (sourceRows t a b)` when the companion limbs and route bases pass `plain`. [DynamicMatrix76Index](DynamicMatrix76Index.lean) indexes the template by row once and proves lookup is equivalent to filtering the original list. Its `recover_compared` theorem uses a single successful comparison of 524,288 rows and the template guards to recover the raw equations and all 974 translated accumulator products. It takes the symbolic raw rows and three inverse plans as inputs.

## Recovering the child wiring

[DynamicMatrix76Program](DynamicMatrix76Program.lean) builds the specialized 7/6 program from its two public digest arrays. A successful layout construction carries `ly.Ok q`, obtained from `okBX`. [DynamicMatrix76Child](DynamicMatrix76Child.lean) proves that decoding the output of `V.rowsKG` yields a permutation of the actual typed entries `Ty.entsE` and that satisfying these equations gives `WiringRelE`. [DynamicMatrix76Expand](DynamicMatrix76Expand.lean) restores the temporary evaluation slots by the public linear forms. Its proof holds for arbitrary base-field linear substitutions, including any column permutation.

[DynamicMatrix76Raw](DynamicMatrix76Raw.lean) proves the raw decoding step. [DynamicMatrix76Input](DynamicMatrix76Input.lean) consumes four pairs of byte arrays. These are the raw matrix, the release inverse and the two reduction inverses, each paired with its edit list. The resulting `Inputs` is an untrusted hint. Its `accepts` check validates the template and all three sparse passes.

The reference and archive paths help diagnose the uniform implementation below.

* [DynamicMatrix76Derive](DynamicMatrix76Derive.lean) gives a reference implementation. `Child.prepare` solves and checks the actual layout, expands its generated rows and keeps a hinted term only when resolving it reproduces the entire generated entry. `derive_ok` holds for all inputs and arbitrary hints. `prepared_wiring` takes the checked result and the terminal zero equations to the child wiring relation and all 974 translated accumulator products. This path regenerates the entire child on each disclosure. It has no performance claim.
* [DynamicMatrix76Recover](DynamicMatrix76Recover.lean) isolates what allows the comparison to run once before verification. `Child.RepresentsChild` states that resolving the static raw hints gives the generated child entries in order, after linear-form expansion. Given this equality, `derive_eq` proves that the reference construction returns the original inputs and `recover_child` uses the static comparison directly. The exact ordered equality is sensitive to zero coefficients, because `splitEnt` omits zero limbs while raw edits retain their slots.

* [DynamicMatrix76Dense](DynamicMatrix76Dense.lean) and [DynamicMatrix76Uniform](DynamicMatrix76Uniform.lean) permit coefficient words to vanish. They prove that lowering the entire coordinate-0 row, retaining zeros and ignoring order, agrees with the sparse typed semantics. `recover_dense` accepts a permutation of the nonzero entries instead of literal equality. [DynamicMatrix76Labels](DynamicMatrix76Labels.lean) assigns each public instruction its digest, position, vanishing coefficient, evaluation coefficient or routing offset. [DynamicMatrix76Mark](DynamicMatrix76Mark.lean) proves that a source mark evaluates to exactly its raw packed entry under every admissible disclosure, including repeated positions and zero limbs.

* [DynamicMatrix76Decode](DynamicMatrix76Decode.lean) and [DynamicMatrix76Static](DynamicMatrix76Static.lean) decode the archived edits to typed labels. `recover_archive` consumes the checked archive and a `Labeled` correspondence with the source program.

* [DynamicMatrix76Gates](DynamicMatrix76Gates.lean) builds instruction chunks for the three families of moving rows. Digest checks use the constant operand of a linear row. Path checks use the second argument address. Extension-field linear rows carry the same public multiplier in both coordinates. [DynamicMatrix76Offsets](DynamicMatrix76Offsets.lean) bounds every routed address by a list of four path offsets or 64 cap offsets.

* [DynamicMatrix76Columns](DynamicMatrix76Columns.lean) and [DynamicMatrix76Substitute](DynamicMatrix76Substitute.lean) prove a disclosure-independent substitution. The slot check identifies temporary words for the high and final evaluations. Every target expands to seven or 518 paired words. A route is checked over all its possible offsets. A source coefficient can vanish at verification time.

* [DynamicMatrix76Alias](DynamicMatrix76Alias.lean) reconciles two names for the same coefficient. The final basis starts with one and the public position. The archive uses a constant for the first and the second basis label for all second-layer fold positions. `Mark.normalize_ok` proves both identities before comparison. This removes the 120 fold rows and 20 final evaluation rows that would otherwise compare unequal symbolically.

* [DynamicMatrix76Assemble](DynamicMatrix76Assemble.lean) assembles the static gate chunks and the fixed auxiliary rows. `recover_plan` takes its terms from those chunks, so the raw archive is optional. Its `valid` check depends on the layout, chunks, inverse plans and public template. It has no disclosure parameter.

## Uniform specialization

[DynamicMatrix76Verified](DynamicMatrix76Verified.lean) proves `Shape.verified` for the actual 14/11/9 program. The only circuit-specific check is `accepted s t small ly`, independent of both digest arrays. For every seven-digest and four-digest pair, the theorem gives the checked layout for `child a b`, its complete wiring relation on the restored memory and all translated accumulator products, assuming the terminal zero equations. Its kernel proof has no raw archive correspondence hypothesis.

[Shape](DynamicMatrix76Shape.lean), [Instances](DynamicMatrix76Instances.lean) and [Chunk](DynamicMatrix76Chunk.lean) preserve layout validity, instruction clocks and the lowered entries across assignments. [Group](DynamicMatrix76Group.lean) and [Build](DynamicMatrix76Build.lean) relate the labeled program builder to the original segment grouping. [Routes](DynamicMatrix76Routes.lean), [Links](DynamicMatrix76Links.lean), [Folds](DynamicMatrix76Folds.lean), [Products](DynamicMatrix76Products.lean), [Stages](DynamicMatrix76Stages.lean) and [Batch](DynamicMatrix76Batch.lean) implement the actual specialized callbacks. Their composition proves `code_ok` for the original `Trial.publicLinks` and `Trial.finish` code.

[DynamicMatrix76Compile](DynamicMatrix76Compile.lean) exposes a pure `Shape.setup`. It takes the packed template bytes and the three pairs of inverse hints. It constructs and checks the layout and raw matrix once. The result carries the proof consumed by `Shape.Setup.wiring`. [View](DynamicMatrix76View.lean), [Clocks](DynamicMatrix76Clocks.lean), [KeyIndex](DynamicMatrix76KeyIndex.lean) and [Guard](DynamicMatrix76Guard.lean) use array-backed instruction access, hashed slot lookup and direct limb selection. The kernel checks that successful execution implies the original static guard.

[Child76](Child76.md) proves replay, signature checking and child acceptance from the recovered wiring plus the layout and public-cell conditions stated there.

## Checking the sparse plan

The optional `--compare` diagnostic first checks byte equality between all four compressed matrix and patch assets and the archived files. It expands the raw plan through the release inverse and the two reduction inverses. Each public coefficient index is an independent indeterminate. Each route index is an independent address offset. Terms can cancel only if row, selector, address base, route index and coefficient monomial match. The two additive selectors share an index. The test checks all variable coefficients in both plans have zero in the fixed companion limb.

On the archived `fixture0` plans this produced 1,992,554 expanded taps. They comprise 1,953,084 constants, 34,202 linear terms and 5,268 variable addresses. All 1,809,491 distinct symbolic keys canceled against the compiled public plan. There were no higher-degree terms. This is a deterministic Python diagnostic and depends on the specified substitution ranges and the archived plans. It does not show that the symbolic raw plan is the child verifier.

## Local reproduction

From the experiment directory with the kernel overlay first on `LEAN_PATH`, set `src` to this source directory and use the repository Nix shell. Prepare the AVX2 challenge captures described in [Opening76](Opening76.md) with the stems `fixture76/fresh` and `fixture76/archive`. Test files and statements are read from the fresh and archived streams.

```bash
mkdir -p matrix76
python3 -B "$src/matrix_fixture76.py" r14/src matrix76/template.bin
python3 -B "$src/matrix_fixture76.py" --compare r14/src ../recovered
RF_GENERATE_MATRIX_PLAN=1 lean -j1 -s524288 "$src/TestMatrix76.lean"
```

The Lean interpreter also accepted the full 524,288-row symbolic comparison using the archived 1,896,644 raw terms and the three inverse plans. [DynamicMatrix76Cache](DynamicMatrix76Cache.lean) materializes lookup indices before the row loop. `cached_eq` proves that this is definitionally equal to the original `Inputs.accepts`. The unmaterialized run timed out at 300 seconds. One local cached diagnostic took 45,576 ms from initial load through acceptance. The template and hints were ready by 21,433 ms, all label and index checks by 24,253 ms, and the final loop took 21,323 ms. These are interpreter setup and validation times. They do not measure verifier time. The `RF_CHECK_MATRIX_PLAN` flag opts into the same comparison alongside the two challenge checks. This archived comparison is a regression test. The uniform certificate instead generates the raw rows directly.

With `RF_GENERATE_MATRIX_PLAN=1`, Lean instead assembles the actual child and passes only the template and three inverse pairs to `Shape.setup`. A local Lean interpreter run of this entry point accepted all 52 blocks and all 524,288 comparison rows in 79,079 ms, with a sampled process peak of 2,865,684 KiB. No archived raw matrix is supplied to this path. The final 23 modules replayed in the kernel in 423 ms. `#print axioms` on `Setup.wiring`, `compile`, `setup` and `Cached.compare_ok` listed only `propext`, `Classical.choice` and `Quot.sound`. This checks the implication from successful setup for every digest pair of the required sizes. The concrete successful execution is an interpreter test. Compiled badge startup and verification timings remain separate checks.

## Embedding the checked plan

Generate a Lean module for the staging directory with the following command.

```bash
python3 -B "$src/matrix_fixture76.py" --embed matrix76/template.bin ../recovered matrix76/DynamicMatrix76StaticData.lean
```

[DynamicMatrix76Compact](DynamicMatrix76Compact.lean) reads the template and three inverse maps from four strings of six-bit digits. Template patches store only one constant bit. Inverse maps encode runs of consecutive references and share a coefficient dictionary. In the 14/11/9 test this produced 4,844,258 bytes of Lean source. The encoded components occupy 2,706,612, 1,364,641, 563,086 and 209,730 bytes. The decoder forwards the result to the same static comparison. Soundness requires no assumptions about the generator or the embedded strings.

A local interpreter check of the generated `Trial.Entry.DynamicMatrix.staticSetup` returned a layout with 52 blocks in 76.746 seconds of process wall time and sampled peak 2,889,480 KiB. This check preceded the addition of the erased `Setup.compiled` proof. No timing here establishes the 16-second compiled badge startup bound.

[DynamicMatrix76Ready](DynamicMatrix76Ready.lean) connects a successful setup to [the scheduled relation](OpeningTrace76Relation.lean). `Setup.ready_eq` identifies the same layout for every admissible disclosure. `Setup.checked_slots` derives the template check and slot separation from the comparison. `Record76.Valid.setup_relation` uses that layout for both the event schedule and child reconstruction. A kernel replay of 56 modules through this theorem took 3,351 ms and only the three standard axioms were reported.

[GuardRead76](GuardRead76.lean) checks static reads on the blank program. The finite `ReadGuard.distinct` check excludes digest and route rows as QLT address generators. [GuardRead76Linear](GuardRead76Linear.lean) and [GuardRead76Rows](GuardRead76Rows.lean) prove that every public specialization then has exactly the same read check. These three modules replayed in 25 ms.

On the generated 52-block layout, a separate local interpreter check passed `aliases` and `readCheck`. Layout construction took 11,520 ms, the alias check 1 ms and the read check 1,553 ms. The repository source rule reported zero findings on the 89 matrix, child and integration files checked together, including the generated data module.

## Static checks and witness recovery

[GuardChecks76](GuardChecks76.lean) checks a single layout against static row shapes, read locations, signature cells and aliases. The theorem `checks_ok` gives the child guard for every 7- and 4-digest pair on that layout. [PublicSetup76](PublicSetup76.lean) evaluates the existing `flagB` and the layout check before constructing a `ReadyPlan`. Its `ready_relation` theorem uses these checks and the symbolic comparison to reconstruct an accepted signed child. The Lean kernel replayed this module in 2 ms and reported only `propext`, `Classical.choice` and `Quot.sound` for the theorem.

The machine replays the Fiat–Shamir transcript from the existing log. The 277 entries of [PublicChain76](PublicChain76.lean) describe the logical schedule. The machine retains the wider 327-entry scan table used by the shared scanner. The following indices are zero-based. Each pair uses the two consecutive digest answers beginning at the listed index.

| Layer | Challenge pair starts | Start in the virtual tape, bytes |
|---|---|---:|
| First | 158, 164, 169, 171 | 4744 |
| Middle | 208, 214, 219, 223 | 9392 |
| Last | 260, 266, 271, 275 | 13240 |

[PublicCaptured76](PublicCaptured76.lean) proves correspondence with the transcript accepted by the reader. It covers the bound header, 35 initial challenges, 120 front draws, the batching challenge, all three opening blocks and both transitions. The first block starts with seven samples and only draws two fresh probes. [PublicFacts76](PublicFacts76.lean) combines this correspondence with authenticated root entries, the public high polynomials and the visible opening sites. It also proves that the log contains a later bounded query for each root, as required by the extractor's log projection.

After normalization, the signed child occupies 17,620 pairs in columns 10 and 11. [PublicInstall76](PublicInstall76.lean) interleaves four runs directly into the output buffer. It copies 3,851 pairs starting at row 20,981 of column 10 and 13,769 pairs from the start of column 11. [PublicEmit76](PublicEmit76.lean) reads 34,643 trace words followed by the 597 signature words. The two statement digests come from the child's reconstructed header. [PublicFinish76](PublicFinish76.lean) proves decoding yields the same witness used by the relation theorem.

[PublicSize76](PublicSize76.lean) proves the public terminal occupies 425,847 statements plus the prefix code. A local `sizeIR` evaluation on the assembled prefix returned 48,719 statements, giving 474,566 total against an allocation of 477,799. These counts apply to the terminal only. They leave 3,233 statements within that allocation.

An interpreter run of `preparePlan` on the generated `staticSetup` accepted 52 blocks. Setup took 74,165 ms and the full remaining checks, including `flagB`, took 99,120 ms. The total measured interval was 173,285 ms and sampled peak RSS was 2,963,708 KiB. This is a functional test. The compiled badge startup time still needs separate measurement.

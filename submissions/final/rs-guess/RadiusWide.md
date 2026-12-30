# Fewer groups with about four percent more marks

For an intermediate agreement threshold with the same list caps, see
[the recovered profile](RadiusRecovered.md).

Keep the domains, dimensions, list bits, bands and collision thresholds
of [the coarse proof](Radius.md). Use 70,000 marks on L0 and 6,100 on
L1. The agreement fractions increase by 4.17% and 3.74% relative to the
coarse values. The absolute increases are 0.02225 and 0.00365 percentage
points. The separate allowance for repeated sites stays at 20.

## A sufficient inequality for a whole block

For r consecutive predecessor counts and either tail, let the site
values be uᵢ with sum S and endpoints X ≤ uᵢ ≤ Y. Put μᵢ = E uᵢ
and v = S/r. With signed constraints E C ≤ 0, nonnegative λ,ρ and
any center z, set

    D = max(0, v−z−λ·C, z−v−ρ·C).

For every block, whatever its length,

    Σ μᵢ² ≤ E [2zS − rz² + rD² + (rY−S)(S−rX)/r].

Indeed E D ≥ |E v−z|. Apply the square inequality to D and separately
to each uᵢ−v. The remaining site variance is at most the last term
because Σ (Y−uᵢ)(uᵢ−X) ≥ 0. This also covers a singleton. The same
inequality applies when a cut is discarded, provided its coefficients
are erased from both corrections. Only the retained constraints enter
the proof.

Thus every trial can be regrouped and reweighted at a parent. Its
probabilities, prices and clipping choices must be checked afresh.
For each rounded clipping polynomial c+bS−hS² with h ≥ 0, use the
[common chord proof](RadiusCoarse.md) at the new k/m. For a chord on
[L,R] with endpoint margins A,B above that polynomial it suffices that

    A,B ≥ 0,    max(0,h(R−L)²−A−B)² ≤ 4AB.

At parameter t the margin equals (1−t)²A+t²B plus
t(1−t)(A+B−h(R−L)²), which is nonnegative by completing the square.
One chord covers all 185 choices at once. There are 65 and 81 such
intervals. Candidate intercepts are supplied as integers. Only these
chord inequalities and the endpoint bounds justify their use.

The auxiliary lists concern the same sites and the same smaller
dimensions and excess thresholds. Their proof is unchanged. Extend
the final shortening chord to the new excess m−k and recompute each
slope. The atom and low-collision tests only gain slack since k/m
decreases and m/n increases. Use the original tilt thresholds. The
band end test also improves since m²/(nk) increases. All repeat and
history charges use the new m. This gives the same contradiction by
averaging positive leaf scores as in [the main proof](Radius.md).

## What survives in the certificate

| Layer | Leaves | Trials | Groups | Distinct cells | Leaf intervals | Endpoint checks |
|---|---:|---:|---:|---:|---:|---:|
| [L0](radius_wide0.jsonl.gz) | 172 | 274 | 3,593 | 558 | 11,953 | 23,906 |
| [L1](radius_wide1.jsonl.gz) | 117 | 209 | 3,333 | 544 | 8,519 | 17,038 |
| Total | 289 | 483 | 6,926 | 1,102 | 20,472 | 40,944 |

The packed experiment subdivides intervals to share range calculations.
The scalar checker uses the original cover directly. This removes
1,165 leaf intervals without changing any trial or threshold.

With the [pair chord](RadiusPairChord.md) and unchanged L2, the
exception bound is (334 + 274 + 124 + 209 + 326) · 2⁻²⁸⁰ =
**1,267 · 2⁻²⁸⁰**. The standalone slot replay uses the older
485 + 157 auxiliary trials and independently checks the same caps.

The original proof had 877 leaves and 4,803 trials. Compared with
the [coarse proof](RadiusCoarse.md), this step removes just 12 of
301 leaves. Its main benefit is eliminating 4,767 of 11,693 groups.
The grouped inequality and shared chords are unchanged, so there
are no new types of case to formalize.

To find the witnesses we pooled descendants at each candidate parent,
removed unavailable corrections and tried deleting low-weight trials.
For each retained set we tried one, two or four equal parts per dyadic
range of slot indices, leaving shorter groups alone when that would
increase the count. We averaged pair probabilities with weights
proportional to predecessor counts, averaged late probabilities
uniformly and took the middle slot's shape and corrections. A sampled
linear program suggested the weights. The replay uses only the saved
integers, checks the entire continuous frequency domain and compares
every packed endpoint with its scalar score.

## What Lean proves

The full scalar check passed on both layers. The [list theorem](RadiusPairList.lean.in)
counts **all** degree-below-k coefficient tuples with at least m
agreements on a chosen set of sites D. The evaluation points on D
must be distinct. Both D and the received word can depend on the
draws. For the probability statement take the uniform distribution
on all functions from the sites to a field of size 2⁶⁴.

| Theorem | Sites | k | m | List cap | Probability of exceeding the cap |
|---|---:|---:|---:|---:|---:|
| `RadiusWitness0.list_probability` | 12,582,912 | 24,838 | 70,000 | 2⁸⁰ | ≤ 608 · 2⁻²⁸⁰ |
| `RadiusWitness1.list_probability` | 6,029,312 | 1,556 | 6,100 | 2⁷⁷ | ≤ 333 · 2⁻²⁸⁰ |

To pass from arbitrary agreement counts to the marked-list theorem,
choose exactly m matching sites per candidate. Inclusion preserves
distinctness, and two candidates agree at every common mark because
each agrees with the table there. Hence the event that *some* D
and table violate the bound lies inside the same protocol exception
set. There is no union cost for choosing D or the table.

The 73 table modules discharge every endpoint hypothesis.

For L2, Lean checks all [41 bands](RadiusL2Groups.md) and 143
trials at 590 marks and 76 list bits. The [restriction proof](RadiusL2Restrict.lean)
extends a bad array to every completion on 21 blocks. This gives
the [same bound](RadiusL2Final.lean) for any smaller number of sites,
including the 19 blocks used by the model.

[RadiusCombined.list_probability](RadiusCombined.lean) proves the
joint failure bound **1,267 · 2⁻²⁸⁰**. Each layer's entire array must
be uniform. The arrays can depend on one another. Each layer already
quantifies over the distinct subdomain and the table after the draws.
All four probability theorems use only the three standard axioms.

## Local build and kernel cost

The [parallel driver](radius_build.py) builds the transitive imports of
the combined theorem with one Lean thread per worker. It schedules long
import chains first and larger numerical modules ahead of smaller ones.
The source rule found zero issues across the **524 modules** in this
closure (3,991,472 bytes). Adding the 479 existing Lean files would
leave 21 files and 6,529,546 bytes under the season caps.

The local proxy built fresh Lean modules in two consecutive stages,
with eight workers on an Intel Core i5-14500 and Mathlib already built.
The second stage reused the shared modules from the first. Of the 328
first-stage sources, seven had one extra trailing blank line compared
with the regenerated files scanned above.

| Stage | Modules built | Wall seconds |
|---|---:|---:|
| L0 and L1 through `RadiusPairList` | 328 | 648.431 |
| Remaining L2 imports and `RadiusCombined` | 196 | 197.311 |
| Total | 524 | **845.742** |

The earlier sequential check spent about 2 h 43 min on the 73 L0/L1
table modules and 31 min 33 s on the 78 L2 bands. Those timings exclude
shared proofs and use a different worker count. The current checks keep
the same list sizes, thresholds and probability bound.

Summing the durations of individual workers in this run gives
3,997.8 seconds for the main tables and 402.5 seconds for the bands.
These sums include startup and CPU contention. They are useful for
comparing the numerical workload independently of the parallel wall time.

The competition budgets 1,200 seconds for building the entire entry,
and 600 seconds for exports and kernel replay. The list theorems are
still separate from the verifier certificate.

For a replay sample, sort each group of numerical modules by worker
duration and choose the middle one (upper middle for an even count).
Use the local kernel replay diagnostic with the other imports preloaded.

| Sample | Modules in group | Single-threaded replay |
|---|---:|---:|
| `RadiusScalar0Part92` | 43 | 32.599 s |
| `RadiusScalar1Part80` | 30 | 57.920 s |
| `RadiusL2Region72` | 78 | 1.630 s |

Multiplication by the respective module counts gives about **3,266 s**
for numerical checks alone. Module sizes vary and the samples were
selected by build duration, so this is a rough extrapolation. It excludes
exports and shared proofs. The comparator budget remains a blocker.
The next substantial saving needs to reduce the main layers' arithmetic
per endpoint or share it across leaves. Extra workers only help the build.

## From a leaf to its assigned cells

Both [main list theorems](RadiusPairMain.lean.in) now use the proved
auxiliary lists. For each trial, collect the rounded fee and block
coefficients. The [price checks](RadiusGroupSigns.lean) imply that
the indexed coefficient is nonnegative and both variance and square
coefficients are nonpositive. Joining blocks with the same predecessor
range preserves those signs and the total score. Each range therefore
requires just one upper or lower sum per threshold in the linear part,
chosen according to the **sum** of its signed slopes. The two
[endpoint totals](RadiusGroupPlan.lean) then suffice by interpolation.

The [leaf enumeration](RadiusLeafOrder.lean.in) visits bands in order
and the left branch before the right. Every admissible walk occurs
in this list. Apply the [mask identity](RadiusGroupCover.lean) to it.
Each set bit requires a local certificate on that exact interval and
leaf. At a fork, the parent mask or both child masks suffice. The
intervals are closed, so either child works at a shared boundary.
This leaves 11,953 and 8,519 local certificates on the two layers.

The [endpoint theorem](RadiusGroupLocal.lean) reduces a local
certificate to finite inequalities. It checks the common input
lines and derives the entire interior bound from the endpoints.
The [scalar checker](RadiusGroupCheck.lean) uses the
[telescoping identities](RadiusTelescope.md) for all range totals.
The [rounding proof](RadiusGroupTickProof.lean) supplies the cut,
spread, history and indexed bounds for arbitrary valid inputs. Only
the interval limits, positive range indices and two integer signs
remain to be checked.

The [fast table](RadiusFastTable.lean) splits signed outputs into
differences of naturals. It computes the truncated positive part of
a product (a−b)(c−d) as (a−b)₊(c−d)₊ + (b−a)₊(d−c)₊. The proof
recovers the exact scalar table, including rounding at zero.

The [score check](RadiusFastSign.lean) accumulates gains and losses
separately. For slope c and block length r, the lower price has the form
r·10⁷−n. Move c₊r·10⁷ into the constant term. This leaves a debit
of c₊n + (−c)₊·tip. For the squared residual, use
⌊(r·10⁷−n)/r⌋ = 10⁷−⌈n/r⌉ and split each correction dot product
into its positive and negative contributions. Natural subtraction
implements the positive parts of the two residuals exactly. The
[comparison proof](RadiusFastProof.lean) shows that the resulting
strict inequality implies the original endpoint test. Even a positive
square or spread coefficient would only mean a credit was dropped.

The [batch lemma](RadiusGroupBatch.lean) replaces a mask traversal
by the list of intervals carrying one leaf's bit. Proving that every
entry passes on a prefix and on its complementary suffix suffices
by concatenation. Consequently the generator can choose batch lengths
without certifying any counts. The last check always covers the entire
remaining suffix. Each batch checks at most 32 intervals, with shorter
batches on leaves with many groups to keep memory bounded.

## Transcript tradeoff

The [fold model](fold_trials.py) retains 96/46/19 blocks, 14/16/16
columns, 4/4/4 folding and the sparse live counts. Use 15/11/9 draws.
The extra L0 draw adds 224 fixed bytes. At 28.3 million trials the
aggregate search risk bound is 0.01344% rounded up. The nonce
exhaustion bound is below 2.14 · 10⁻²².

| Seed | Streams | Mean bytes | 99th percentile bytes | 99th percentile work |
|---|---:|---:|---:|---:|
| 571019 | 200,000 | 34,877.42 | 35,411 | 27,253,025 |
| 820173 | 200,000 | 34,876.27 | 35,409 | 27,252,667 |

The pooled mean is **34,876.84 bytes**, 345.81 above the coarse
model and 715.72 above the original 34,161.12-byte baseline.
No holdout was below 32 KiB. Work counts do not measure verifier
or secure-step time. This variant buys a smaller Lean proof at
the cost of a larger modeled transcript.

## Reproduce

From this directory in the development shell, with the search
dependencies and built Mathlib checkout, run

    python radius_slots.py --core --wide --scalar-cover --incidence /tmp/core-scalar.json
    python radius_slots.py --rungs --wide --scalar-cover --incidence /tmp/rungs-scalar.json
    python radius_local.py ../../../.lake/fastcert --wide --pair-rows --scalar-tables --l2-tables --incidence /tmp/core-scalar.json /tmp/rungs-scalar.json --jobs 8

Omit `--l2-tables` for the two main layers. Add `--replay` to
repeat the arithmetic in a single-threaded kernel pass. The build
timer starts after generating the sources and excludes Mathlib setup.
Use `python fold_trials.py --wide` for the transcript model.

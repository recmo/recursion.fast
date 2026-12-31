# Opening evidence for public 14/11/9

The public schedule changes the probe counts in the first block. The private
`BEEP.Block` constructor requires six seed probes and a new probe in its third
round. Public 14/11/9 uses seven seed probes and skips that draw. The proofs
below separate the projection algebra from probe accounting.

* [OpeningTrace76](OpeningTrace76.lean) inverts the actual four-iteration
  reader loop. `Four` retains all four state transitions and the live sample
  counts enforced by the guard. For each challenge pair, `Seen` identifies the
  group input from the preceding cursor, the eight-byte nonce, both answers
  in the same log, the ticket bound and the field values.
* [OpeningTrace76Run](OpeningTrace76Run.lean) proves `Trace.run` from successful
  execution of `Opening.prepare`. Its witness includes the initial answers,
  lambda, both switch steps with their seed and row reads, the three sets of
  four pairs, and the final recovery result. `Run.split` gives the concatenation
  of the three lists of four alphas and the exact low polynomial. The latter
  retains 97 coefficients, pads to 132 slots and takes the first 128.
* [OpeningTrace76Front](OpeningTrace76Front.lean) generalizes the private lane
  projection identity to those actual four-element lists. `Run.front` applies
  the sparse-to-dense projection theorem to arbitrary physical terms. The
  reader can use it without constructing a fictitious private probe history.
* [OpeningTrace76Seed](OpeningTrace76Seed.lean) and
  [OpeningTrace76Public](OpeningTrace76Public.lean) extract the 35-digest
  initial and 30-digest later seed chains. For each probe they identify a
  sample in the corresponding reader state, including all four axes.
* [OpeningTrace76Rounds](OpeningTrace76Rounds.lean) proves the step recurrence
  for fresh and fixed rounds. [OpeningTrace76Blocks](OpeningTrace76Blocks.lean)
  supplies `First` for the first layer and reuses `BEEP.Block` for the other
  two. [OpeningTrace76History](OpeningTrace76History.lean) proves `Run.history`
  from the opening run and initial recovery, including all 15 observed
  segments at their actual ticket prices and the output sample list.
* [OpeningTrace76Fixed](OpeningTrace76Fixed.lean) proves the price bound and
  invariant transition when the fresh batch is empty. The resulting third
  round has just two answers. [OpeningTrace76Forward](OpeningTrace76Forward.lean)
  and [OpeningTrace76Later](OpeningTrace76Later.lean) prove the four round
  price bounds and propagate the invariant through each block. This requires
  a safe starting state, a clean log, a live event book and a plan assigning
  the indicated events to the corresponding log entries.
* [OpeningTrace76Joint](OpeningTrace76Joint.lean) adds collisions between
  distinct candidate polynomials to each seed event. `First.joint_card`
  and `Later.joint_card` cover up to 2^96 candidates at degrees 24,837,
  1,555 and 100. They require the domain size conditions, candidate count and
  degree, and probe path list bounds of 2^80, 2^77 and 2^76 respectively.
  `unique` uses absence of the collision event to distinguish candidates.
* [OpeningTrace76Domain](OpeningTrace76Domain.lean) and
  [OpeningTrace76Prices](OpeningTrace76Prices.lean) discharge those conditions
  for the three sampled arrays. The hypotheses exclude a marked subdomain
  and 16 repeated sites, and require starting agreement at the recovered
  thresholds of 69,000, 6,000 and 590. These statements are deterministic.
  The probability bound for avoiding the marked event still needs to be
  connected to the public allocator.
* [OpeningTrace76Select](OpeningTrace76Select.lean) and
  [OpeningTrace76Recover](OpeningTrace76Recover.lean) select a polynomial
  tuple from the seed checks. `First.recover` and `Later.recover` establish
  the degree, weight claim, seed checks and agreement within four errors
  on every injective batch of matching sites. The proof assumes at least
  21 sites beyond the agreement threshold, matching oracle assignments
  for each representative choice, clean and live oracle state, no 16
  repeated sites, and the degree, final checks and projected claim for the
  folded polynomial.
* `Path`, `Rows`, `Openings`, `Sampled` and `Authenticated` invert
  the public multipath reader. [Run.authenticated](OpeningTrace76Authenticated.lean)
  supplies all three opening witnesses, including the 192-byte first
  payload, its zero padding to 224 bytes for hashing and 256 bytes for evaluation, and the final evaluation check.
* `Freeze` and `Prefix` recover authenticated rows from the log through
  the root, assuming no ambiguous prefix or late edge at the site.
  `Digits`, `Mass`, `Draw` and `Quota` account for 40-bit reduction bias
  and continuation requests. `Late` and `Pool` bound the probability of
  too many passing draws and the number of short-label targets per node.
* `Coverage`, `Bound` and [Verified](OpeningTrace76Verified.lean) connect
  the draw and row proofs to `First.from_openings` and `Later.from_openings`.
  The agreement margin of 21 follows from the logged draw, the bound on
  exceptional sites and evaluation consistency of the sampled rows.
* `BankTop`, `BankCount`, `BankMean`, `BankStep` and `Ledger` adapt the
  short-label potential to the recovered grades, actual request sizes and
  14/11/9 draw counts. `Exceptions` and `Hits` connect the classification
  of header keys to the reader. `Retro` and `Binding` prove the late-edge
  charge and freeze the prefix for an arbitrary root decoder that uses
  only the log before a draw and its request.
* [Discharge](OpeningTrace76Discharge.lean) proves `Auth.draw_release` for
  the excess charged by a fresh draw and `Auth.discharge` for the binding
  premise of both recovery theorems. The latter requires a clean log in
  budget, no overflow of the passing-draw pool, consistent points, a
  preceding root correctly decoded at the draw and an assigned live test.
* `Root`, `Window` and [Rooted](OpeningTrace76Rooted.lean) prove
  `Run.rooted` from successful recovery, preparation and final row checking
  on a clean log. Each of the three root digests has a unique index and
  a parent query in the log before the seed containing the digest. The
  proof checks the first seed's reconstructed eight-byte nonce and bounds
  the later seed query lengths from the empty pending buffer after round four.

The `Initial.recover` and `Run` facts in `Public.accepted` supply the two
arguments of `Run.history`. After compiling the modules in the order above,
the targeted kernel replay is

```sh
lean -j1 -s524288 --run ../RadiusReplay.lean OpeningTrace76 OpeningTrace76Run \
  OpeningTrace76Front OpeningTrace76Seed OpeningTrace76Public OpeningTrace76Rounds \
  OpeningTrace76Blocks OpeningTrace76History OpeningTrace76Fixed OpeningTrace76Forward \
  OpeningTrace76Later OpeningTrace76Joint OpeningTrace76Domain OpeningTrace76Prices \
  OpeningTrace76Select OpeningTrace76Recover \
  OpeningTrace76{Path,Rows,Openings,Sampled,Authenticated,Freeze,Prefix} \
  OpeningTrace76{Digits,Mass,Draw,Quota,Late,Pool,Coverage,Bound,Verified} \
  OpeningTrace76{BankTop,BankCount,BankMean,BankStep,Ledger} \
  OpeningTrace76{Exceptions,Hits,Retro,Binding,Discharge,Root,Window,Rooted}
```

## Public history and oracle accounting

The later modules connect these witnesses to a single schedule. Each name
below is a suffix of `OpeningTrace76` unless linked separately.

* `Chain`, `Past`, `Track`, `Anchor`, `Slots` and `Prelude` reconstruct the
  transcript ending just before a request. The public header uses 54 at
  byte seven, distinct from the inner protocol. The bound seed records both
  expansion endpoints. Its two leading requests and the 35 initial seed
  answers put the start of the grid at index 37.
* `Pairs`, `Flow`, `Transit`, `RowsTrack`, `SeedView`, `Stage` and `Staged`
  recover challenge pairs, roots and the two transitions. `Dispatch` and
  `Polynomial` select the event for a position draw from this history and
  the completed domain. The first two evaluations combine the selected
  next message with four high coefficients at shifts eight and four. The
  final evaluation reads the 101-coefficient terminal polynomial.
  [Covered](OpeningTrace76Covered.lean) proves all three authenticated
  agreement bounds from one safe schedule, including terminal agreement
  of at least 611.
* `Keys`, `Mask`, `Average`, `Keyed`, `Events` and `Budget` use the actual
  16-byte requests and four words per digest for 12,582,912, 6,029,312
  and 2,490,368 sites. The averaging proof handles disclosure of a fresh
  domain key, the variable number of charts, the first leaf's 197-byte
  Merkle query and the extra charge for a draw on the primary plan.
* `Variable`, `Risk`, `Law`, `Live` and [Security](OpeningTrace76Security.lean)
  combine this budget with the binding ledger and the legacy inner
  potential. `Live` provides one assignment consistent with every logged
  point read. Every chart's plan is live on that same assignment.
  `Opening76Domain.secure` gives the conditional knowledge soundness
  reduction at 2⁻¹²⁸. It requires the verifier query bound, deterministic
  extraction on the specified logs, and the external list price.
  [ListPrice76](ListPrice76.lean) reduces the price to the three radius
  certificates. The allowances are 527, 294 and 326 times 2⁻²⁸⁰,
  respectively. The union bound uses 1,309 times 2⁻²⁸⁰ and adds three
  times 2⁻²⁷² for 16 repeated sites.
* `Head`, `FrontPlan`, `GridData`, `GridHeader` and `FrontFixed` prove the grid
  and first batching assignments. Only the canonical 120-byte public header
  enters the specification. The 112-byte pending buffer and prior seed
  answers recover the seven initial samples. A grid request is aligned
  to eight bytes, so it cannot collide with the odd-length Merkle requests.
* `Charts`, `SeedTests`, `SeedRoute`, `SeedAssigned`, `SwitchRoute`, `Locations`
  and `Plan` allocate each chart a slot, bind seed tests to the exact log
  prefix at the corresponding root and reserve the switch tests. The
  joint seed loss depends on the sampled word and candidates alone.
* `RoundPlace` and `Placed` supply the additional fields in
  [Sequence76](Sequence76.lean). Each round retains the actual query,
  log history and parser identities for both sample advice and fresh
  checks. `Feed`, `ReadFeed`, `Pulse`, `Posted`, `PulseAssigned`, `RoundIndex`
  and `RoundTests` turn these identities into an assignment for all twelve
  rounds. `Loss`, `FirstIssued`, `MiddleIssued`, `LastIssued` and
  [Issued](OpeningTrace76Issued.lean) combine them with the seeds and both
  switches to establish `Sequence.Issued`.
* [Relation](OpeningTrace76Relation.lean) defines `Public.openingEvents`.
  `Record76.Valid.scheduled_relation` supplies the child witness relation
  from an accepted record, a live assignment, the static flags and the
  checked matrix layout. Its statement has no outstanding event assignment
  premises. Connecting that witness to the machine extractor, establishing
  the concrete layout checks and supplying the generated radius
  certificates are separate obligations.

## Local check

The full overlay loader [speed_replay.py](speed_replay.py) includes the
opening modules in dependency order. A targeted replay with
[RadiusReplay.lean](../RadiusReplay.lean) covered the 99 opening modules
and 59 local dependencies on the path through `scheduled_relation`.
The kernel replayed 2,635 declarations in 9.953 seconds locally. This
timing excludes compilation and loading imports. It measures proof
checking only. The axiom audit of `scheduled_relation`, `Route.issued`,
`Opening76Domain.live` and `Opening76Domain.secure` reported
`propext`, `Classical.choice` and `Quot.sound`.

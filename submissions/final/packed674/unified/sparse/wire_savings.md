# First-eligible wire budget

Run `python3 -B wire_savings.py --logical PATH/terminal.bin` in the
development shell. Supply a logical proof before the sparse in-place
transformation. Run `python3 -B test_wire_savings.py` for the boundary,
round-trip, allocation, and rounding tests. Neither script changes the
release. The model assumes independent uniform ticket lanes at distinct
query prefixes. The results describe native reliability and expected
payload size. They do not change the Lean soundness or completeness bounds.

## What the current decoder permits

The current verifier and extractor assign every byte a fixed role.
The 19 unused front bits must pass the zero-padding guard. The first
48 bytes of the first row suffix hold 21 opening nonces. Every other
suffix byte carries displaced Merkle path data. Removing an additional
byte needs a decoder change. Recovering a missing nonce by asking the
oracle would change the signed trace, and the extractor has no such oracle.

The [page check](check.rs) finds 192 live pages of 256. Sixteen pages
feed each extension-field column. Four of the 16 columns are already
zero, saving 64 bytes per first-layer row. A fifth such column would
require at most 176 live pages. The final row already omits the last
16-byte lane, reconstructed by the affine fold. In the 41,700-byte
logical fixture, the only byte positions constant across all rows of
a layer were exactly those 64 first-layer zeros. That observation rules
out more static zero suffixes for this fixture. It does not exclude other
algebraic dependencies.

Coalescing repeated positions could save at most 0.011719 bytes on
average before metadata. For each position with preimage count w its
expected distinct contribution is 1 − (1 − w/2^40)^q. There are exactly
two adjacent possible weights with multiplicities given by the quotient
and remainder of 2^40 divided by the domain size. The logical rows must
still repeat in order for transcript absorption.

## Nonces

For a ticket probability p and a w-bit slot the first eligible nonce
overflows with probability (1 − p)^(2^w). One more bit squares that
probability. Choosing the largest current overflow probability for each
new bit maximizes the joint fit probability. The printed tails below are
log2 union bounds across the indicated fields.

| Fixed allocation | Bits | Log2 tail bound | Byte saving |
|---|---:|---:|---:|
| Current front | 989 plus 19 padding | −44.591 | 0 |
| Current openings | 384 | −214.134 | 0 |
| Rebalanced openings | 376 | −210.542 | 1 |
| Rebalanced openings | 368 | −167.933 | 2 |
| Rebalanced openings | 328 | −42.636 | 7 |

The 328-bit option gives a combined front and opening bound of about
2^−42.305. These fixed options retain a finite overflow risk. A change
confined to the last draw, outside the extractor's early replay, would
need 24 bits to gain one byte. Its tail alone would be about 2^−27.992.
Reintroducing the 1.2 billion trial window also requires at least 31 bits
for that draw or a fallback.

The isolated two-mode opening codec uses a selector in the first suffix.
A compact 36-byte table reclaims 1,220 bytes. In raw mode all original
u64 fields stay at their logical addresses and one suffix byte carries
the selector, reclaiming 1,087 bytes. Both branches retain every root,
high tail and front offset. The expected saving relative to the release
is 11.7873 bytes at a 0.15993% fallback probability. The optional-search
fixture takes the raw branch at 40,613 bytes and decodes byte-for-byte.
An integrated implementation would need both slot plans, selector
validation, restored prefix equality, and machine size and fuel checks.

A combined front and opening Rice code has a modeled mean of 89.3686
bytes including byte rounding and a global selector, saving 84.6314
bytes. Decode at most 32 unary bits per field. After 32 ones, read a
literal u64. Otherwise read the configured remainder. Use all 161 raw
u64s if the stream would exceed the 1,382 available bytes. The mean is
calculated before that global fallback, whose ideal-model probability
is below 2^−1857. This requires a new machine decoder with a checked
cursor, a maximum of 5,152 unary iterations, separate raw and literal
paths and exact restoration of the 7,224-byte expanded front. The 48-bit
front split and slot 164 in the existing fixed decoder cannot be reused
unchanged. This option is an estimate only.

Even that larger change leaves the first-eligible mean near 41,073 bytes.
Prioritize changing the code or opening schedule before adding a new
variable-length machine decoder.

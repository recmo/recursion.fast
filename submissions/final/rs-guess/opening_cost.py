"""Exact expected L0 multiproof bytes under independent uniform position draws."""
from fractions import Fraction


def siblings(draws, height=23):
    # A node is sent iff its subtree is empty and its sibling's is occupied.
    result = Fraction()
    for depth in range(1, height + 1):
        nodes = 1 << depth
        left = height - depth
        width = 29 if left < 3 else 30 if left < 6 else 31
        result += width * nodes * (Fraction(nodes - 1, nodes)**draws
                                   - Fraction(nodes - 2, nodes)**draws)
    return result


def fixed(columns, draws, terminal):
    # Front, L0 reduction, L1, final reduction excluding its polynomial,
    # L2 rows, then replace the 21 eight-byte nonces by 48 packed bytes.
    return (5800 + 1216 + draws * columns * 16 + 1032 + 11 * 256
            + 832 + (terminal + 4) * 16 + 9 * 240 - 21 * 8 + 48)


if __name__ == "__main__":
    assert siblings(1) == 3 * 29 + 3 * 30 + 17 * 31
    assert siblings(2, 1) == Fraction(29, 2)
    old, new = fixed(11, 17, 128), fixed(14, 16, 97)
    assert (old, new) == (18840, 18936)
    saved = old - new + siblings(17) - siblings(16)
    for width, draws, size in [(11, 17, old), (14, 16, new)]:
        print(f"{width} columns, {size} fixed bytes, {float(siblings(draws)):.3f} mean L0 sibling bytes")
    print(f"Expected saving including fixed fields {float(saved):.3f} bytes")

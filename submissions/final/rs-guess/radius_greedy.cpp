// Pick a contiguous cover for one fixed leaf. Lean independently checks all
// accepted endpoints, so the search need not establish interval monotonicity.
#define CHORDS
#define JUMP
#define GROUPS
#define COARSE
#define SIMPLE_HISTORY
#define RATIONAL_TILT
#include "radius_slots.cpp"

extern "C" L greedy_ends(const L* words, L size, L* ys, L capacity) {
    const auto end = words + size;
    Leaf leaf;
    leaf.el = *words++;
    leaf.eh = *words++;
    L cuts = *words++;
    for (L i = 0; i < cuts; ++i, words += 3)
        leaf.cuts.push_back({words[0], words[1], words[2]});
    leaf.dual.assign(words, words + cuts + 4);
    words += cuts + 4;
    leaf.collected.read(words);
    assert(words == end);
    auto check = [&](L left, L right) {
        Chords cell(left, right);
        for (auto& side : cell.side)
            if (!leaf.positive(side, side.support, side.freq)) return false;
        return true;
    };
    L left = 0, count = 0;
    while (left < Y) {
        if (count == capacity) return -1;
        // The zero cell and the factor of two keep the native helper's
        // intermediate gap and support bounds inside their integer ranges.
        L lo = left, hi = left ? min(Y, 2 * left) : Y / T;
        if (check(left, hi)) {
            lo = hi;
        } else {
            while (hi - lo > max(1L, (lo - left) / 30)) {
                L mid = (lo + hi) / 2;
                if (check(left, mid)) lo = mid;
                else hi = mid;
            }
        }
        if (lo == left) return 0;
        ys[count++] = lo;
        left = lo;
    }
    return count;
}

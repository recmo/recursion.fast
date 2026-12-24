// Offline diagnostic for Grid.wireDirect. Calls the actual gate exports.
#include <lean/lean.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef lean_object *Obj;
#include "eliminate-cache.h"
extern Obj initialize_RFBadgeVerify(uint8_t);
extern Obj l_Lvm6_V_fe2At(Obj, Obj);
extern Obj l_Packed674_Unified_Terminal_Grid_localCache;
extern Obj l_Packed674_Unified_Terminal_Grid_productBank;
extern uint8_t l_Packed674_Unified_Terminal_liveOk;
extern Obj l_Packed674_Unified_Terminal_Matrix_Cache_direct(Obj, Obj, Obj, Obj);
extern Obj l_Packed674_Unified_Terminal_Matrix_Cache_oneLookup(Obj, Obj, Obj);

static uint64_t now(clockid_t timer) {
    struct timespec t;
    if (clock_gettime(timer, &t)) abort();
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

// Little-endian trace records. Check the entire typed segment of the chain,
// including the first draw after the column sumcheck, before timing.
static int read_point(FILE *file, uint8_t point[42][32]) {
    uint8_t previous[32], query[1024];
    for (int i = 0; i <= 196; i++) {
        uint64_t n;
        if (fread(&n, 8, 1, file) != 1 || n > sizeof(query) ||
            fread(query, 1, n, file) != n) return 0;
        if (i >= 134) {
            uint64_t expected = i < 154 ? 40 : i == 174 ? 88 : i == 196 ? 56 : 72;
            if (n != expected || memcmp(query, previous, 32)) return 0;
        }
        if (fread(previous, 1, 32, file) != 32) return 0;
        if (i >= 154 && i < 196) memcpy(point[i-154], previous, 32);
    }
    return 1;
}

static Obj fe(const uint8_t *digest) {
    Obj bytes = lean_alloc_sarray(1, 32, 32);
    memcpy(lean_sarray_cptr(bytes), digest, 32);
    Obj value = l_Lvm6_V_fe2At(bytes, lean_box(0));
    lean_dec(bytes);
    return value;
}

int main(int argc, char **argv) {
    if (argc < 2 || argc > 7) return 2;
    uint8_t point[42][32];
    FILE *file = fopen(argv[1], "rb");
    if (!file || !read_point(file, point)) {
        fprintf(stderr, "missing or malformed typed trace prefix\n");
        return 2;
    }
    fclose(file);
    Obj init = initialize_RFBadgeVerify(1);
    lean_io_mark_end_initialization();
    if (!lean_io_result_is_ok(init) || !l_Packed674_Unified_Terminal_liveOk) return 3;
    lean_dec(init);
    Obj caches[6] = {l_Packed674_Unified_Terminal_Grid_localCache};
    Obj banks[6] = {l_Packed674_Unified_Terminal_Grid_productBank};
    int count = argc-1;
    for (int j=1; j<count; j++) build_offline(argv[j+1], &caches[j], &banks[j]);
    if (count > 1) for (int j=0; j<count; j++) report_patterns(j, caches[j]);
    uint64_t ref[6][2] = {0};
    for (int i = -1; i < 31; i++) {
      for (int pass=0; pass<count; pass++) {
        int which = (pass + i + 1) % count;
        Obj cache = caches[which], bank = banks[which];
        // Fresh FE2 values and list ownership, outside the timed interval.
        Obj gamma = fe(point[20]), xs = lean_box(0);
        for (int j = 41; j >= 0; j--) {
            if (j == 20) continue;
            Obj cons = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(cons, 0, fe(point[j]));
            lean_ctor_set(cons, 1, xs);
            xs = cons;
        }
        uint64_t start = now(CLOCK_MONOTONIC), cpu = now(CLOCK_THREAD_CPUTIME_ID);
        Obj value = i < 0 ?
            l_Packed674_Unified_Terminal_Matrix_Cache_oneLookup(cache, gamma, xs) :
            l_Packed674_Unified_Terminal_Matrix_Cache_direct(cache, bank, gamma, xs);
        cpu = now(CLOCK_THREAD_CPUTIME_ID) - cpu;
        uint64_t ns = now(CLOCK_MONOTONIC) - start;
        uint64_t x = lean_ctor_get_uint64(value, 0), y = lean_ctor_get_uint64(value, 8);
        lean_dec(value);
        if (count > 1) printf("variant%d ", which);
        if (i < 0) {
            ref[which][0] = x; ref[which][1] = y;
            printf("reference %016" PRIx64 " %016" PRIx64 "\n", x, y);
        } else {
            if (ref[which][0] != x || ref[which][1] != y) return 4;
            printf("direct_ns %d %" PRIu64 " %" PRIu64 "\n", i, ns, cpu);
        }
      }
    }
    return 0;
}

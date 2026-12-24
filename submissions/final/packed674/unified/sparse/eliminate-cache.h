// Offline benchmark only. Build the same cache and lookup tables from the
// transformed entries. Nothing is installed in the submission or the badge.
extern Obj l_Packed674_Unified_Terminal_Matrix_build(Obj);
extern Obj l_Lvm6_V_Locality_arrange(Obj);
extern Obj l_Lvm6_V_Products_prepare(Obj);

static void build_offline(const char *path, Obj *cache, Obj *bank) {
    FILE *f = fopen(path, "rb");
    if (!f || fseek(f,0,SEEK_END)) abort();
    long len = ftell(f);
    if (len <= 0 || len % 24 || len > 2400000L*24) abort();
    rewind(f);
    size_t n = len/24;
    Obj entries = lean_alloc_array(n,n);
    for (size_t i = 0; i < n; ++i) {
        uint64_t row[3];
        if (fread(row,sizeof(row),1,f)!=1 || row[0] >= (1ULL<<43)) abort();
        Obj value = lean_alloc_ctor(0,0,16);
        lean_ctor_set_uint64(value,0,row[1]);
        lean_ctor_set_uint64(value,8,row[2]);
        Obj entry = lean_alloc_ctor(0,2,0);
        lean_ctor_set(entry,0,value);
        lean_ctor_set(entry,1,lean_box(row[0]));
        lean_array_set_core(entries,i,entry);
    }
    fclose(f);
    Obj raw = l_Packed674_Unified_Terminal_Matrix_build(entries);
    Obj local = lean_alloc_ctor(0,6,0);
    for (int i=0;i<6;i++) {
        Obj field = lean_ctor_get(raw,i);
        lean_inc(field);
        if (i==1) field = l_Lvm6_V_Locality_arrange(field);
        lean_ctor_set(local,i,field);
    }
    lean_dec(raw);
    Obj groups = lean_ctor_get(lean_ctor_get(local,1),1);
    lean_inc(groups);
    *bank = l_Lvm6_V_Products_prepare(groups);
    *cache = local;
    lean_mark_persistent(*cache);
    lean_mark_persistent(*bank);
}

// Count work after Lean has interned the low patterns, before timed calls.
static void report_patterns(int variant, Obj cache) {
    Obj pats = lean_ctor_get(lean_ctor_get(cache, 1), 0);
    size_t units = 0, weighted = 0, groups = 0;
    for (size_t i = 0; i < lean_array_size(pats); i++) {
        Obj pat = lean_array_get_core(pats, i);
        units += lean_array_size(lean_ctor_get(pat, 0));
        Obj coeffs = lean_ctor_get(pat, 1);
        groups += lean_array_size(coeffs);
        for (size_t j = 0; j < lean_array_size(coeffs); j++) {
            Obj pair = lean_array_get_core(coeffs, j);
            weighted += lean_array_size(lean_ctor_get(pair, 1));
        }
    }
    fprintf(stderr, "variant%d patterns %zu units %zu weighted %zu groups %zu\n",
            variant, lean_array_size(pats), units, weighted, groups);
}

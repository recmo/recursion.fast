// Dev-only test-16steps callback. No service keys or production data.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void save(const char *name, const void *buf, size_t n) {
    FILE *f = fopen(name, "wb");
    if (!f || fwrite(buf, 1, n, f) != n || fclose(f)) abort();
}

_Noreturn void export_fixture(const uint64_t *words, size_t len, const uint8_t *header) {
    fprintf(stderr, "terminal stack %zu words\n", len);
    fprintf(stderr, "header %02x %02x %02x %02x %02x %02x %02x %02x\n",header[0],header[1],header[2],header[3],header[4],header[5],header[6],header[7]);
    if (len != (1u << 21) || memcmp(header, "Slvm6\0\0\3", 8)) abort();
    save("header.bin", header, 840);
    save("stack.bin", words, len * sizeof(*words));
    exit(0);
}

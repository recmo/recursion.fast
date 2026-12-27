// Diagnostic only. Preload into a local badge run outside the harness.
// Warm libgcc's unwinder before arming SIGPROF. A record fits in one write.
#define _GNU_SOURCE
#include <execinfo.h>
#include <link.h>
#include <signal.h>
#include <stdint.h>
#include <sys/time.h>
#include <unistd.h>
#include <stdlib.h>

static int out;
static void sample(int sig) {
    (void)sig;
    void *stack[64] = {0};
    backtrace(stack, 64);
    if (write(out, stack, sizeof stack) != sizeof stack) _exit(70);
}

static int base(struct dl_phdr_info *obj, size_t size, void *data) {
    (void)size;
    (void)data;
    if (write(out, &obj->dlpi_addr, 8) != 8) _exit(71);
    return 1;
}

__attribute__((constructor)) static void start(void) {
    const char *fd = getenv("RF_SAMPLE_FD");
    if (!fd) return;
    out = atoi(fd);
    void *stack[4];
    backtrace(stack, 4);
    dl_iterate_phdr(base, NULL);
    struct sigaction action = {.sa_handler=sample, .sa_flags=SA_RESTART};
    struct itimerval interval = {{0,1000},{0,1000}};
    if (sigaction(SIGPROF, &action, NULL) || setitimer(ITIMER_PROF, &interval, NULL)) _exit(72);
}

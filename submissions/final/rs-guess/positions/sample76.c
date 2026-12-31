#define _GNU_SOURCE
#include <signal.h>
#include <sys/time.h>
#include <unistd.h>
#include <stdint.h>
#include <link.h>
#include <fcntl.h>
static int fd;
static void sample(int sig,siginfo_t *info,void *ctx){
 uintptr_t pc=((ucontext_t*)ctx)->uc_mcontext.gregs[REG_RIP];
 write(fd,&pc,sizeof(pc));
}
static int base(struct dl_phdr_info *obj,size_t size,void *data){
 write(fd,&obj->dlpi_addr,8);return 1;
}
__attribute__((constructor)) static void start(void){
 fd=open(".lake/pc",O_CREAT|O_TRUNC|O_WRONLY,0600);
 dl_iterate_phdr(base,0);
 struct sigaction action={.sa_sigaction=sample,.sa_flags=SA_SIGINFO|SA_RESTART};
 sigaction(SIGPROF,&action,0);
 struct itimerval interval={{0,1000},{0,1000}};
 setitimer(ITIMER_PROF,&interval,0);
}

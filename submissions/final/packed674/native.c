// Dev-only adapter for the pinned v2 test-16steps binary.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>

typedef struct { size_t cap; unsigned char *ptr; size_t len; } Vec;
extern void write_signed(Vec *, void *);
static void save(const char *name, const void *buf, size_t n) {
    FILE *f = fopen(name, "wb");
    assert(f && fwrite(buf, 1, n, f) == n && !fclose(f));
}
static void load(const char *name, void *buf, size_t n) {
    FILE *f = fopen(name, "rb");
    assert(f && fread(buf, 1, n, f) == n && fgetc(f) == EOF && !fclose(f));
}
void save_children(unsigned char *frame) {
    Vec a, b;
    write_signed(&a,frame+688);
    write_signed(&b,frame+1488);
    save("left.signed",a.ptr,a.len);
    save("right.signed",b.ptr,b.len);
    save("statements",frame+864,64);
    save("leaf",frame+2176,64);
    Vec acc;
    memcpy(&acc,frame+800,sizeof acc);
    assert(acc.len == 44);
    save("acc",acc.ptr,16*acc.len);
    save("acc_tail",frame+824,16);
    fprintf(stderr,"saved test children %zu %zu\n",a.len,b.len);
}
void compare_stack(const void *q, size_t n, const void *h) {
    assert(n == 1u<<21);
    void *buf = malloc(n*8);
    load("stack.bin",buf,n*8);
    assert(!memcmp(q,buf,n*8));
    load("header.bin",buf,840);
    assert(!memcmp(h,buf,840));
    free(buf);
    fprintf(stderr,"matched B stack and header\n");
}
typedef struct { Vec pending, body, trace, forbidden; void *oracle, *vtable; unsigned char state[32]; } Tr;
void start_packed(Tr *tr) {
    unsigned char seed[160];
    load("seed.bin",seed,sizeof seed);
    assert(!tr->pending.len && !tr->body.len && tr->trace.len == 2);
    assert(!memcmp(tr->state,seed,32));
    memcpy(tr->state,seed+32,32);
    tr->pending = (Vec){96,malloc(96),96};
    memcpy(tr->pending.ptr,seed+64,96);
    fprintf(stderr,"entered native front\n");
}
unsigned char packed_active;
void *save_front(Tr *tr, void *frob, Vec *typed) {
    fprintf(stderr,"front pending %zu body %zu trace %zu typed %zu\n",tr->pending.len,tr->body.len,tr->trace.len,typed->len);
    assert(tr->body.len < 10000 && tr->trace.len < 300);
    save("front.body",tr->body.ptr,tr->body.len);
    save("front.state",tr->state,32);
    FILE *f=fopen("front.trace","wb");
    assert(f);
    for(size_t i=0;i<tr->trace.len;i++) {
        Vec q;
        unsigned char *item=tr->trace.ptr+i*56;
        memcpy(&q,item,sizeof q);
        assert(q.len <= 1048576);
        fwrite(&q.len,8,1,f);
        fwrite(q.ptr,1,q.len,f);
        fwrite(item+24,1,32,f);
    }
    assert(!fclose(f));
    assert(typed->len == 1);
    // claimOfBHF on the single typed claim puts it before Frobenius.
    unsigned char *claims = malloc(304);
    memcpy(claims,typed->ptr,152);
    memcpy(claims+152,frob,152);
    packed_active=1;
    return claims;
}

// Development shortcut. Replay the two exact test proofs saved by the
// three-step run through the original parser and native witness builder.
extern void read_signed(void *,const void *,size_t);
static void restore_signed(const char *name,void *out) {
    FILE *f=fopen(name,"rb");
    assert(f && !fseek(f,0,SEEK_END));
    long n=ftell(f);
    assert(n>0 && n<(1<<22));
    rewind(f);
    void *buf=malloc(n);
    assert(buf && fread(buf,1,n,f)==(size_t)n && !fclose(f));
    read_signed(out,buf,n);
    assert(*(uint64_t *)out!=UINT64_MAX);
    free(buf);
}
void restore_children(unsigned char *frame) {
    restore_signed("left.signed",frame+688);
    restore_signed("right.signed",frame+1488);
    load("statements",frame+864,64);
    load("leaf",frame+2176,64);
    Vec acc={44,malloc(704),44};
    load("acc",acc.ptr,704);
    memcpy(frame+800,&acc,sizeof acc);
    load("acc_tail",frame+824,16);
    fprintf(stderr,"restored native child proofs\n");
}

typedef struct { uint64_t lo,hi; } E;
typedef struct { Vec point; size_t off; E scale; } Point;
typedef struct { Vec low, gamma; size_t index; E scale; } Lane;
typedef struct { Vec point; size_t off; E weights[128]; } Ring;
typedef struct { Vec points,lanes,rings; E target; } Terms;
_Static_assert(sizeof(Point)==48 && sizeof(Lane)==72 && sizeof(Ring)==2080 && sizeof(Terms)==88,"#674 term ABI");
static void put(FILE *f,const void *data,size_t n) {
    assert(fwrite(data,1,n,f)==n);
}
static void put_vec(FILE *f,Vec v) {
    assert(v.len<=v.cap && v.len<=(1u<<21));
    put(f,&v.len,8);
    put(f,v.ptr,v.len*16);
}
_Noreturn void save_terms(Terms *t,Tr *tr,size_t bits) {
    fprintf(stderr,"native batched terms %zu points %zu lanes %zu rings %zu bits, %zu trace\n",
            t->points.len,t->lanes.len,t->rings.len,bits,tr->trace.len);
    assert(bits<=21 && t->points.len<65536 && t->lanes.len<65536 && t->rings.len<65536);
    FILE *f=fopen("terms.bin","wb");
    assert(f);
    put(f,tr->state,32);
    put(f,&t->target,16);
    put(f,&bits,8);
    put(f,&t->points.len,8);
    put(f,&t->lanes.len,8);
    put(f,&t->rings.len,8);
    for(size_t j=0;j<t->points.len;j++) {
        Point p=((Point *)t->points.ptr)[j];
        put(f,&p.off,8);
        put(f,&p.scale,16);
        put_vec(f,p.point);
    }
    for(size_t j=0;j<t->lanes.len;j++) {
        Lane l=((Lane *)t->lanes.ptr)[j];
        put(f,&l.index,8);
        put(f,&l.scale,16);
        put_vec(f,l.low);
        put_vec(f,l.gamma);
    }
    for(size_t j=0;j<t->rings.len;j++) {
        Ring r=((Ring *)t->rings.ptr)[j];
        put(f,&r.off,8);
        put(f,r.weights,sizeof r.weights);
        put_vec(f,r.point);
    }
    assert(!fclose(f));
    exit(0);
}

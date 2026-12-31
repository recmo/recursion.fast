// Diagnostic for the low half of Lvm6.V.bmul64. No badge or evaluator changes.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <random>
#include <utility>
using W = uint64_t;
constexpr W m = 0x1111111111111111ULL;
inline W original(W a, W b) {
    W x=a&m, y=a&(m<<1), z=a&(m<<2), w=a&(m<<3);
    W p=b&m, q=b&(m<<1), r=b&(m<<2), s=b&(m<<3);
    return ((x*p ^ y*s ^ z*r ^ w*q)&m) |
           ((x*q ^ y*p ^ z*s ^ w*r)&(m<<1)) |
           ((x*r ^ y*q ^ z*p ^ w*s)&(m<<2)) |
           ((x*s ^ y*r ^ z*q ^ w*p)&(m<<3));
}
inline W pairMul(W a,W b,W x,W y) {
    W l=a*x, h=b*y, c=(a^b)*(x^y)^l^h;
    return (l&m)^((c&m)<<1)^((h&m)<<2);
}
inline W nine(W a,W b) {
    W x=a&m, y=(a>>1)&m, z=(a>>2)&m, w=(a>>3)&m;
    W p=b&m, q=(b>>1)&m, r=(b>>2)&m, s=(b>>3)&m;
    W l=pairMul(x,y,p,q), h=pairMul(z,w,r,s);
    return l ^ ((pairMul(x^z,y^w,p^r,q^s)^l^h)<<2) ^ (h<<4);
}
template<auto mul>
[[gnu::noinline]] W batch(const std::array<std::pair<W,W>,1024>& in,W seed) {
    W v=0;
    for(auto [a,b]:in) v ^= mul(a^seed,b);
    return v;
}
int main(){
    std::mt19937_64 rng(76);
    for(W i : {W(0),W(1),~W(0),m,m<<3,W(1)<<63})
        for(W j : {W(0),W(1),~W(0),m,m<<3,W(1)<<63})
            if(original(i,j)!=nine(i,j)) return 1;
    for(int i=0;i<2000000;i++) {
        W x=rng(),y=rng();
        if(original(x,y)!=nine(x,y)) return 1;
    }
    std::array<std::pair<W,W>,1024> in;
    for(auto& p:in) p={rng(),rng()};
    std::array<double,21> times[2];
    W check[2]={};
    for(int i=0;i<21;i++) for(int j=0;j<2;j++){
        int k=(i+j)%2;
        auto f=k?batch<nine>:batch<original>;
        auto start=std::chrono::steady_clock::now();
        for(W t=0;t<4096;t++) check[k]+=f(in,t+i*4096);
        times[k][i]=std::chrono::duration<double,std::nano>(
            std::chrono::steady_clock::now()-start).count()/(4096*1024);
    }
    if(check[0]!=check[1]) return 2;
    for(auto& t:times) std::sort(t.begin(),t.end());
    printf("16 products %.3f ns, 9 products %.3f ns, ratio %.3f, checksum %llx\n",
           times[0][10],times[1][10],times[1][10]/times[0][10],(unsigned long long)check[0]);
}

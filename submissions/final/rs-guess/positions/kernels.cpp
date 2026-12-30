// Isolated sparse products on deterministic synthetic field inputs.
// g++ -O3 -mpclmul -std=c++20 kernels.cpp -o kernels
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
#include <immintrin.h>

using K = uint64_t;
inline K mul(K a,K b) {
    auto t = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a),_mm_cvtsi64_si128(b),0);
    auto r = _mm_cvtsi64_si128(27);
    auto u = _mm_clmulepi64_si128(t,r,1);
    auto v = _mm_clmulepi64_si128(u,r,1);
    return _mm_cvtsi128_si64(t ^ u ^ v);
}
struct E {
    K a,b;
    E operator+(E v) const {return {a^v.a,b^v.b};}
    E scale(K x) const {return {mul(a,x),mul(b,x)};}
    E operator*(E v) const {
        K p=mul(a,v.a),q=mul(b,v.b);
        return {p^q,mul(a^b,v.a^v.b)^p^q^mul(2,q)};
    }
};
struct Entry { K key; E c; };
static_assert(sizeof(Entry)==24);

template<class F> double bench(F f) {
    std::array<double,13> samples;
    for (double &t:samples) {
        auto start=std::chrono::steady_clock::now();
        f();
        asm volatile("" ::: "memory");
        t=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();
    }
    std::sort(samples.begin(),samples.end());
    return samples[6];
}
#ifndef NO_BENCH
int main(int argc,char** argv){
    std::mt19937_64 rnd(42);
    std::vector<K> z(1<<21);
    for(auto &x:z) x=rnd();
    std::vector<E> m(4<<20), weight(4<<20), projection(1<<21);
    for(auto &x:weight) x={rnd(),rnd()};
    for(int i=1;i<argc;++i){
        std::ifstream in(argv[i],std::ios::binary|std::ios::ate);
        if(!in || in.tellg()%sizeof(Entry)) return 1;
        std::vector<Entry> rows(in.tellg()/sizeof(Entry));
        in.seekg(0);
        if(!in.read(reinterpret_cast<char*>(rows.data()),rows.size()*sizeof(Entry))) return 1;
        for(auto t:rows) if(t.key>>43) return 1;
        std::sort(rows.begin(),rows.end(),[](auto u,auto v){return (u.key%4194304)<(v.key%4194304);});
        auto p=bench([&]{
            std::fill(m.begin(),m.end(),E{});
            for(auto [k,c]:rows){
                auto &e=m[k%4194304];
                e=e+c.scale(z[k>>22]);
            }
        });
        auto v=bench([&]{
            std::fill(projection.begin(),projection.end(),E{});
            for(auto [k,c]:rows){
                auto &e=projection[k>>22];
                e=e+c*weight[k%4194304];
            }
        });
        E lhs={},rhs={};
        for(size_t j=0;j<m.size();j++) lhs=lhs+m[j]*weight[j];
        for(size_t j=0;j<projection.size();j++) rhs=rhs+projection[j].scale(z[j]);
        if(lhs.a!=rhs.a || lhs.b!=rhs.b) return 2;
        std::cout<<argv[i]<<" "<<rows.size()<<" "<<p<<" "<<v<<"\n";
    }
}
#endif

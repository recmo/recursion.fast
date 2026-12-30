// One simultaneous substitution pass on the four release selectors.
// Inputs in [lo, hi) are renumbered densely, other addresses stay put.
#define NO_BENCH
#include "kernels.cpp"
#include <cassert>
#include <map>
#include <tuple>
using namespace std;
using Form = vector<pair<unsigned,K>>;
constexpr unsigned gate=1116161, one=gate-1+1024+21*512+4;
constexpr K mask=(1<<22)-1;
K inverse(K x){
    K a=1;
    for(int i=63;i>=0;--i) {
        a=mul(a,a);
        if(i) a=mul(a,x);
    }
    assert(mul(a,x)==1);
    return a;
}
void canonical(vector<Entry>& v) {
    sort(v.begin(),v.end(),[](auto x,auto y){
        return pair(x.key&mask,x.key>>22)<pair(y.key&mask,y.key>>22);
    });
    size_t n=0;
    for(auto e:v) {
        if(n && v[n-1].key==e.key) e.c=e.c+v[--n].c;
        if(e.c.a || e.c.b) v[n++]=e;
    }
    v.resize(n);
}
int main(int argc,char** argv){
    if(argc!=6) return 1;
    unsigned lo=stoul(argv[2]),hi=lo+stoul(argv[3]),cap=stoul(argv[4]);
    assert(hi<=gate && (lo==0 || lo==1<<20));
    ifstream in(argv[1],ios::binary|ios::ate);
    if(!in || in.tellg()%sizeof(Entry)) return 1;
    vector<Entry> xs(in.tellg()/sizeof(Entry));
    in.seekg(0);
    if(!in.read((char*)xs.data(),xs.size()*sizeof(Entry))) return 1;
    canonical(xs);
    vector<unsigned> refs(1<<21);
    for(auto e:xs) refs.at(e.key>>22)++;
    vector<Form> equations;
    vector<tuple<unsigned,unsigned,unsigned,unsigned>> choices;
    for(size_t i=0,j;i<xs.size();i=j){
        j=i;
        bool variable[2]={};
        E scalar[2]={};
        while(j<xs.size() && ((xs[j].key^xs[i].key)&(mask-3))==0){
            auto [key,c]=xs[j++];
            auto s=key&3,y=key>>22;
            if(s<2) {
                if(y==gate || y==one) scalar[s]=scalar[s]+c;
                else variable[s]=true;
            }
        }
        if(variable[0] && variable[1]) continue;
        int fixed=variable[0]?1:0;
        map<unsigned,E> terms;
        for(auto k=i;k<j;k++){
            auto [key,c]=xs[k];
            auto s=key&3,y=key>>22;
            if(s!=unsigned(fixed)) terms[y]=terms[y]+(s<2?scalar[fixed]*c:c);
        }
        for(int coord=0;coord<2;coord++){
            Form eq;
            for(auto [y,v]:terms) if(K t=coord?v.b:v.a) eq.emplace_back(y,t);
            if(eq.size()>cap+1 || eq.empty()) continue;
            // Keep the trace recoverable from stream words and constants only.
            if(lo && any_of(eq.begin(),eq.end(),[&](auto t){
                return t.first!=gate && t.first!=one && (t.first<lo || t.first>=hi);
            })) continue;
            for(auto [y,c]:eq) if(lo<=y && y<hi)
                choices.emplace_back(eq.size(),refs[y],y,equations.size());
            equations.push_back(move(eq));
        }
    }
    sort(choices.begin(),choices.end());
    vector<bool> pivot(hi),protect(hi);
    vector<Form> sub(hi-lo);
    for(auto [sz,n,y,i]:choices) {
        if(pivot[y] || protect[y]) continue;
        auto& eq=equations[i];
        if(any_of(eq.begin(),eq.end(),[&](auto t){return t.first<hi && pivot[t.first];})) continue;
        K v=0;
        for(auto [z,c]:eq) if(z==y) v=c==1?1:inverse(c);
        assert(v);
        pivot[y]=true;
        for(auto [z,c]:eq) if(z!=y) {
            sub[y-lo].emplace_back(z,mul(c,v));
            if(z<hi) protect[z]=true;
        }
    }
    unsigned count=0;
    vector<unsigned> dest(hi-lo);
    for(unsigned y=lo;y<hi;y++) if(!pivot[y]) {
        dest[y-lo]=lo+count++;
        sub[y-lo].emplace_back(y,1);
    }
    ofstream inv(string(argv[5])+".inv",ios::binary),out(argv[5],ios::binary);
    ofstream keep(string(argv[5])+".keep",ios::binary);
    for(unsigned y=lo;y<hi;y++) if(!pivot[y]) keep.write((char*)&y,sizeof y);
    if(!keep) return 2;
    for(unsigned y=lo;y<hi;y++) for(auto& [z,c]:sub[y-lo]){
        if(z>=lo && z<hi){assert(!pivot[z]);z=dest[z-lo];}
        Entry e{y,{z,c}};
        inv.write((char*)&e,sizeof e);
    }
    vector<Entry> reduced;
    for(auto [key,c]:xs){
        auto y=key>>22;
        if(y<lo || y>=hi) reduced.push_back({key,c});
        else for(auto [z,t]:sub[y-lo]) reduced.push_back({(K(z)<<22)|(key&mask),c.scale(t)});
    }
    canonical(reduced);
    out.write((char*)reduced.data(),reduced.size()*sizeof(Entry));
    if(!inv || !out) return 2;
    cout<<count<<" "<<reduced.size()<<endl;
    return 0;
}

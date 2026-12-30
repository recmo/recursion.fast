// Exact coefficient comparison for a supplied public input, with no witness.
#define main reduce_main
#include "reduce.cpp"
#undef main
#include <filesystem>
namespace fs=std::filesystem;
using Matrix=vector<Entry>;

Matrix read_entries(const fs::path& path,bool header=false) {
    ifstream f(path,ios::binary|ios::ate);
    assert(f && f.tellg()%sizeof(Entry)==0);
    Matrix a(f.tellg()/sizeof(Entry));
    f.seekg(0);
    assert(f.read(reinterpret_cast<char*>(a.data()),a.size()*sizeof(Entry)));
    if(header){
        assert(a.size()==1+a[0].c.a+a[0].c.b);
        a.erase(a.begin(),a.begin()+1+a[0].c.b);
    }
    return a;
}

void substitute(Matrix& a,const fs::path& inverse,unsigned limit,bool release) {
    vector<Form> sub(limit);
    for(auto [y,v]:read_entries(inverse)) sub.at(y).emplace_back(v.a,v.b);
    Matrix b;
    b.reserve(a.size());
    for(auto [key,c]:a){
        unsigned y=key>>22;
        if(y>=limit || (release && y>=17*16384 && y<48*16384)){
            b.push_back({key,c});
        } else {
            for(auto [z,k]:sub[y]) b.push_back({(K(z)<<22)|(key&mask),c.scale(k)});
        }
    }
    a.swap(b);
}

void equal(Matrix& a,Matrix b) {
    for(Matrix* m:{&a,&b}){
        // The release combines the two additive selectors of each gate.
        for(auto& e:*m) if((e.key&3)==3) --e.key;
        canonical(*m);
    }
    assert(a.size()==b.size());
    for(size_t i=0;i<min(a.size(),b.size());++i){
        auto x=a[i],y=b[i];
        if(x.key!=y.key || x.c.a!=y.c.a || x.c.b!=y.c.b){
            cerr<<"coefficient mismatch at "<<i<<" "<<(x.key>>22)<<" "<<(y.key>>22)<<" "<<(x.key&mask)<<" "<<(y.key&mask)<<endl;
            exit(2);
        }
    }
}

int main(int argc,char** argv){
    if(argc!=3) return 1;
    fs::path trial=argv[1],reference=argv[2];
    auto raw=read_entries(trial/"raw.bin",true);
    equal(raw,read_entries(reference/"raw.bin",true));
    substitute(raw,trial/"release.inv",53*16384,true);
    substitute(raw,trial/"reduce0.inv",188718,false);
    substitute(raw,trial/"reduce1.inv",163165,false);
    equal(raw,read_entries(trial/"public.bin",true));
    cout<<"matched raw selectors and lifted reduced coefficients for "<<reference<<endl;
}

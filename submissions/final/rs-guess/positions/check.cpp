#define NO_BENCH
#include "kernels.cpp"

// Check all four linear maps separately after restoring each random input.
std::vector<E> evaluate(const char *name, const std::vector<K>& z) {
    std::ifstream in(name,std::ios::binary);
    if(!in) throw std::runtime_error(name);
    std::vector<E> out(4<<20);
    Entry e;
    while(in.read(reinterpret_cast<char*>(&e),sizeof e)){
        E &v=out.at(e.key%4194304);
        v=v+e.c.scale(z.at(e.key>>22));
    }
    return out;
}
int main(int argc,char **argv){
    if(argc!=4 && argc!=5) return 1;
    std::mt19937_64 rnd(18);
    for(int trial=0;trial<3;trial++){
        std::vector<K> z(1<<21);
        for(auto &k:z) k=rnd();
        auto restored=z;
        std::fill_n(restored.begin()+(argc==5?std::stoul(argv[4]):0),std::stoul(argv[3]),0);
        std::ifstream inv(std::string(argv[2])+".inv",std::ios::binary);
        if(!inv) return 1;
        Entry e;
        while(inv.read(reinterpret_cast<char*>(&e),sizeof e))
            restored.at(e.key)^=mul(z.at(e.c.a),e.c.b);
        auto a=evaluate(argv[1],restored), b=evaluate(argv[2],z);
        for(size_t i=0;i<a.size();i++) if(a[i].a!=b[i].a || a[i].b!=b[i].b) return 2;
    }
    std::cout<<"restored all selectors, three inputs\n";
}

// Expose uniformly spaced accepted range/cell pairs for the Lean timing check.
extern "C" int sample_ranges(L* out,L samples){
 L stride=range_count()/samples;
 assert(stride>0);
 L offset=stride/2;
 auto put=[&](I x){assert(x>=0 && x<=INT64_MAX);*out++=L(x);};
 auto hits=[&](Hits p){put(p.miss.lo);put(p.miss.hi);put(p.one.lo);put(p.one.hi);};
 for(auto& [cell,rs]:ranges){
   for(auto [a,b]:rs){
     if(offset-- > 0)continue;
     offset=stride-1;
     auto [l,h]=cell;
     Powers left,right;
     left.init(l,h,l);right.init(l,h,h);
     put(l);put(h);put(a);put(b);
     for(int i=2;i>=0;i--)put(left.at(max(0,a-i)).last.miss.hi);
     for(auto p:{&left,&right}){
       p->left=&left;p->right=&right;
       auto pre=p->at(a).last;
       auto& block=p->sums(b-a);
       hits(pre);hits(block.sum);
       put(block.indexed.miss.lo);put(block.indexed.one.lo);
       for(int j:{0,1}){
         put(p->at(a+1).last.below(j).hi);
         put(p->at(b).last.below(j).lo);
       }
       L r=b-a,g3=p->gaps(a+1,b).three;
       put((I(1)<<62)+down((pre*block.indexed).one.lo-3*I(g3)*r*(r-1)/2,unit/P));
       for(int j:{0,1}){
         auto u=jump_inputs(*p,a,b,j);
         put((I(1)<<62)+u.bot);put((I(1)<<62)+u.tip);
         put((I(1)<<32)+floor_div(u.bot,r));put((I(1)<<32)+ceil_div(u.tip,r));
         put(u.scatter+up(I(middle?71:50)*u.v*P,500));
       }
     }
     if(!--samples)return 1;
   }
 }
 return 0;
}

// Compare sharing unperturbed tails at a frequency with packing by range.
extern "C" void range_layout(L* out,L lanes){
 map<pair<int,int>,set<L>> endpoints;
 map<pair<int,int>,L> counts;
 for(auto& [cell,rs]:ranges){
   for(auto r:rs){
     endpoints[r].insert(cell.first);
     endpoints[r].insert(cell.second);
     counts[r]++;
   }
 }
 out[0]=counts.size();
 out[1]=out[2]=0;
 for(auto& [r,n]:counts){
   out[1]+=endpoints[r].size();
   out[2]+=(n+lanes-1)/lanes;
 }
}

// Each row gives the cell, the leaf and its number of square terms.
vector<L> layout_rows;
extern "C" const L* layout_data(){return layout_rows.data();}
extern "C" L layout_size(){return layout_rows.size();}

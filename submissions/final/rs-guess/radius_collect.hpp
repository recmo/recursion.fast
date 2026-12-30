// Inputs are the directed rational coefficients from radius_collect.py.
#ifdef BATCH
// Inputs to the independent packed evaluator. Only accepted cells survive.
vector<L> features;
extern "C" L feature_size(){return features.size();}
extern "C" const L* feature_data(){return features.data();}
#endif
struct SquareTerm {
 L tail,z,price;
 Corr plus,minus;
};
struct CollectedRow {
 L start,count,index,b[2],h[2];
 vector<SquareTerm> squares;
 I score(const Powers& pow,const L* constraints) const {
   L end=start+count;
   auto prefix=pow.at(start).last;
   auto& block=pow.sums(count);
   auto [g2,g3]=pow.gaps(start+1,end);
   L weighted=(prefix*block.indexed).one.lo-3*g3*count*(count-1)/2;
   L indexLo=down(weighted,unit/P);
   I result=I(index)*indexLo*P;
#ifdef BATCH
   features.push_back(indexLo);
#endif
   L lo[2],hi[2];
   for(int j:{0,1}){
     auto inputs=jump_inputs(pow,start,end,j);
     lo[j]=floor_div(inputs.bot,count);
     hi[j]=ceil_div(inputs.tip,count);
     L linear=b[j]>=0?inputs.bot:inputs.tip;
     result+=I(b[j])*linear*P;
     constexpr L e=middle?71:50;
     I variance=inputs.scatter+up(I(e)*inputs.v*P,500);
     result-=I(h[j])*variance;
#ifdef BATCH
     assert(0<=variance && variance<=INT64_MAX);
     features.insert(features.end(),{linear,L(variance),lo[j],hi[j]});
#endif
   }
   for(auto& q:squares){
     L p=max({0L,hi[q.tail]-q.z-q.plus(constraints),
                  q.z-lo[q.tail]-q.minus(constraints)});
     result-=I(q.price)*p*p;
     ++attempt.runs;
     if(!p)++attempt.zero;
     attempt.corrections+=q.plus.terms.size()+q.minus.terms.size();
   }
   ++attempt.groups;
   attempt.slots+=count;
   return result;
 }
};
struct Collected {
 L factor,constant;
 vector<CollectedRow> rows;
 void read(const L*& p){
   factor=*p++;constant=*p++;
   L size=*p++;
   for(int i=0;i<size;i++){
     CollectedRow row;
     row.start=*p++;row.count=*p++;row.index=*p++;
     for(auto& x:row.b)x=*p++;
     for(auto& x:row.h)x=*p++;
     L n=*p++;
     for(int j=0;j<n;j++){
       SquareTerm q;
       q.tail=*p++;q.z=*p++;q.price=*p++;
       for(Corr* c:{&q.plus,&q.minus}){
         L width=*p++;
         for(int l=0;l<width;l++,p+=2)c->terms.emplace_back(p[0],p[1]);
       }
       row.squares.push_back(move(q));
     }
     rows.push_back(move(row));
   }
 }
 I score(const Powers& pow,const L* constraints,I dual) const {
   I total=(dual*factor+I(constant)*P)*P;
   for(auto& row:rows)total+=row.score(pow,constraints);
   return total;
 }
};
extern "C" L correction_count(){return accepted.corrections;}

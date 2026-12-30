// Fixed-point bounds at one frequency. First moments use zero-based prices.
#include <bitset>
#include <set>
constexpr L unit=100000000000LL;
struct Range {
 L lo,hi;
 Range operator+(Range b) const {return {lo+b.lo,hi+b.hi};}
 Range times(L a) const {return {lo*a,hi*a};}
 Range operator*(Range b) const {
   return {down(I(lo)*b.lo,unit),up(I(hi)*b.hi,unit)};
 }
};
struct Hits {
 Range miss,one;
 Hits operator+(Hits b) const {return {miss+b.miss,one+b.one};}
 Hits operator*(Hits b) const {return {miss*b.miss,miss*b.one+one*b.miss};}
 Hits times(L a) const {return {miss.times(a),one.times(a)};}
 Range below(int j) const {return j?miss:miss+one;}
};
struct Block {
 Hits last,sum,indexed;
 Block join(const Block& b,L n) const {
   return {last*b.last,sum+last*b.sum,indexed+last*(b.indexed+b.sum.times(n))};
 }
};
struct Powers {
 const Powers *left,*right;
 L l,h,z;
 mutable map<int,Block> table;
 mutable bitset<T+1> requested,full;
 const Block& sums(int i) const {
   full.set(i);
   return at(i);
 }
 void init(L a,L b,L y){
   l=a;h=b;z=y;
   L q=y*(unit/Y);
   Hits single{{unit-q,unit-q},{q,q}};
   table[0]={{{unit,unit},{}},{},{}};
   table[1]={single,single,{}};
 }
 const Block& at(int i) const {
   requested.set(i);
   auto [it,fresh]=table.try_emplace(i);
   if(fresh){
     int j=i/2;
     it->second=at(j).join(at(i-j),j);
   }
   return it->second;
 }
 // Upper bounds for the interpolation errors from P_i(2), P_i(3).
 struct Errors { L two,three; };
 Errors gaps(L first,L i) const {
   I d=I(h-l)*(h-l);
   I num=d*i*(i-1)*unit,den=8*I(Y)*Y;
   L g=(num+den-1)/den;
   L cap=l?L((d*unit+4*I(l)*l-1)/(4*I(l)*l)):g;
   L a=up(I(g)*left->at(max(0L,first-2)).last.miss.hi,unit);
   L b=i<3?0:up(I(g)*left->at(max(0L,first-3)).last.miss.hi,unit);
   b=up(I(b)*(i-2)*h,3*Y);
   return {min(a,cap),min({b,g,cap})};
 }
 L cut(int i,L sign) const {
   auto s=at(i).last.below(0);
   auto [a,b]=gaps(i,i);
   return sign>0?down(unit-s.hi-a,unit/P):up(unit-s.lo+3*b,unit/P);
 }
 // Price at predecessor i+1 is base. Every following step adds step.
 I linear(int i,int end,L base,L step,L beta) const {
   assert(step>=0 && beta>=0);
   auto first=at(i).last;
   auto& block=sums(end-i);
   auto past=first*block.sum;
   auto index=(first*block.indexed).one;
   auto [g2,g3]=gaps(i+1,end);
   L r=end-i;
   L one=base>=0?past.one.lo-3*g3*r:past.one.hi+2*g2*r;
   I cost=I(base)*one+I(step)*(index.lo-3*g3*r*(r-1)/2);
   I result=cost/(unit/P)-(cost%(unit/P)<0);
   return result+I(beta)*down(r*unit-past.below(0).hi-g2*r,unit/P);
 }
};

// Count the union of length requests for each accepted cell, even across
// cache eviction. Include both child lengths of every nontrivial join.
map<pair<L,L>,array<bitset<T+1>,2>> lengths;
// Both endpoint coordinates and the sums depend only on z. Share them
// across cells ending or starting at the same frequency.
struct Demand {
 bitset<T+1> all,full;
};
map<L,Demand> frequencies;
L joins(bitset<T+1> bits){
 L count=0;
 for(int i=T;i>=2;i--)if(bits[i]){
   ++count;
   bits.set(i/2);
   bits.set(i-i/2);
 }
 return count;
}
extern "C" void projection_counts(L* out){
 out[0]=out[1]=0;
 for(auto& entry:frequencies){
   auto& d=entry.second;
   L full=joins(d.full);
   out[0]+=full;
   out[1]+=joins(d.all)-full;
 }
}
#ifdef BATCH
// Use a common set of lengths within each consecutive frequency batch.
extern "C" void packet_counts(L* out,int lanes){
 out[0]=out[1]=0;
 Demand packet;
 int n=0;
 for(auto& entry:frequencies){
   if(n%lanes==0)packet=Demand{};
   packet.all|=entry.second.all;
   packet.full|=entry.second.full;
   if(++n%lanes==0 || n==int(frequencies.size())){
     L full=joins(packet.full);
     out[0]+=full;
     out[1]+=joins(packet.all)-full;
   }
 }
}
#endif
extern "C" L block_joins(){
 L count=0;
 for(auto& entry:lengths)for(auto bits:entry.second)count+=joins(bits);
 return count;
}

#ifdef COARSE
// A group may use different corrections in every trial. Its two endpoint
// tail sums, variances, and error terms depend only on this range and cell.
map<pair<L,L>,set<pair<int,int>>> ranges;
extern "C" L range_count(){
 L count=0;
 for(auto& entry:ranges)count+=entry.second.size();
 return count;
}
#endif

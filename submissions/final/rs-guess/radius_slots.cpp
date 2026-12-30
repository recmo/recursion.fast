// Integer interval kernel for radius_slots.py, including the partition by E z.
// Each call checks one leaf, with cells shared across leaves.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <vector>
#include <map>
#include <array>
using namespace std;
using L=int64_t;
using I=__int128;
constexpr bool middle = MARKS==5600 || MARKS==5880 || MARKS==6000 || MARKS==6100 || MARKS==5450;
constexpr L Y=10000000000LL,P=10000000,A=500000000,U=1<<24,m=MARKS,k=m==500?101:middle?1556:24838,n=m==500?2490368:m==5450?5242880:middle?6029312:12582912;
constexpr int T=m==500 ? 16600 : middle ? 6250 : (m==62500 || m==63000) ? 3200 : (m==64000 || m==67200 || m==69000 || m==70000 || m==63500) ? 2200 : 1350;
L down(I a,L b){
 I z=a>=0?a/b:-((-a+b-1)/b);
 assert(INT64_MIN<=z && z<=INT64_MAX);
 return L(z);
}
L up(I a,L b){return -down(-a,b);}
// Lower bound for U log2(a/b) by binary squaring.
L loglo(L a,L b){
 int e=0;
 while(a<b)a*=2,--e;
 while(a>=2*b)b*=2,++e;
 I x=(I(a)<<60)/b;
 for(int i=0;i<24;i++){
   x=x*x>>60;e*=2;
   if(x>=(I(2)<<60)){e++;x>>=1;}
 }
 return e;
}
#ifdef CHORDS
#include "radius_chords.hpp"
#else
struct Cell{
 L ll,lh,lower=0,tilt=0;
 int low[T*2],high[T*2],var[T*2],before[T+1],after[T+1],pairLow[T],pairHigh[T];
 Cell(L l,L h){
  if constexpr(m==66000 || m==65000 || m==64000 || m==63500 || m==62500 || m==63000 || middle || m==500){
    constexpr I S=10000000000000000LL,b=I(Y)<<30;
    constexpr L peak=(m==500 ? 204 : middle ? 278 : m==62500 ? 398 : m==63000 ? 395 : m==63500 ? 392 : m==64000 ? 389 : m==65000 ? 383 : 377)*Y/1000;
    I den=b-3*(peak-l);
    I e=(S*b+den-1)/den;
    for(int i=0;i<30;i++)e=(e*e+S-1)/S;
    if constexpr(m==64000 || m==63500 || m==62500 || m==63000 || middle || m==500){
      I e0=S*(b+3*(peak-h))/b;
      for(int i=0;i<30;i++)e0=e0*e0/S;
      lower=L(I(P)*l*e0/(Y*S));
    }
    tilt=L((I(P)*h*e+Y*S-1)/(Y*S));
  }
  ll=down(P*loglo(k*Y,m*h),U);
  lh=up(-P*loglo(m*max(1L,l),k*Y),U);
  // a,c round zero and one hits up at l. b,d round down at h.
  L a=A,b=A,c=0,d=0;
  for(L i=1;i<=T;i++){
   int j=2*i-2;
   before[i]=a;after[i]=b;
   pairLow[i-1]=I(i)*l*b/(50*Y);
   pairHigh[i-1]=min(P,up(I(i)*h*a,50*Y));
   c=(c*(Y-l)+l*a+Y-1)/Y;
   d=(d*(Y-h)+h*b)/Y;
   a=(a*(Y-l)+Y-1)/Y;
   b=b*(Y-h)/Y;
   low[j]=max(0L,(A-a-c)/50);
   high[j]=(A-b-d+49)/50;
   low[j+1]=(A-a)/50;
   high[j+1]=(A-b+49)/50;
   L v=(high[j]*h+Y-1)/Y;
   v=(v*before[max(1L,i-1)]+A-1)/A;
   L variance=i==1?0:up(I(v)*(Y+(i-1)*h),Y);
   assert(0<=variance && variance<5*P);
   var[j]=variance;
   var[j+1]=(((high[j+1]*h+Y-1)/Y)*before[i]+A-1)/A;
  }
 }
};
map<pair<L,L>,Cell> cache;
#endif
// Exact signed rounding for slot calculations. Overflow traps are
// enabled by the Python driver, including in the products below.
L floor_div(L x,L y){return x/y-(x%y<0);}
L ceil_div(L x,L y){return x/y+(x%y>0);}
struct Corr {
 vector<pair<L,L>> terms;
 L operator()(const L* lo) const {
   L sum=0;
   for(auto [i,g]:terms)sum+=g*lo[i];
   return floor_div(sum,1000000);
 }
};
struct Slot{
 L d,z,c,b,a;
 Corr plus,minus;
 L clip(L u,L top,L v,L cp,L cn,L& error) const {
   if(!d && m!=500)return floor_div(u*k,m);
   L radius=max({0L,top-z-cp,z-u-cn});
   assert(radius<=200*P);
   L sq=(radius*radius+P-1)/P+ceil_div(z*(2*top-z),P);
   if constexpr(m==500){
     error=ceil_div(5*sq+u,6)-floor_div(2*k*u,m)+(P*k*k+m*m-1)/(m*m)+(5*v+35)/36;
     if(!d)return floor_div(u*k,m);
     if(d>0)return floor_div(2*u+2*(P*k/m)-d-ceil_div(error*P,d),4);
   }
   if(d<0){
     L second=sq+(m==500 ? (v+5)/6 : (m==5600 || m==5880) ? (71*v+499)/500 : (v+9)/10);
     return c+floor_div(b*u-a*second,100000);
   }
   L moment=(m==5600 || m==5880) ? ceil_div(429*sq+71*u,500)+(30459*v+249999)/250000
                    : ceil_div(9*sq+u,10)+(9*v+99)/100;
   L mom=moment-floor_div(2*k*u,m)+(P*k*k+m*m-1)/(m*m);
   return floor_div(2*u+2*(P*k/m)-d-ceil_div(mom*P,d),4);
 }
};
#ifdef GROUPS
#include "radius_groups.hpp"
#ifdef RANGE_SAMPLE
#include "radius_range_sample.hpp"
#endif
#endif
struct Group {
 L count,pairPrice,logMiss,beta,cb,bonus=0;
 Slot slot[2];
};
struct Trial {
 L w,t,ca,fee,cost;
 vector<Group> groups;
};
#ifdef COARSE
#include "radius_collect.hpp"
#endif
struct Leaf {
 int el,eh;
 vector<array<L,3>> cuts;
 vector<L> dual;
#ifdef COARSE
 Collected collected;
#else
 vector<Trial> terms;
#endif
 L count=0;
#ifdef RANGE_SAMPLE
 L leaf_id=0;
#endif
 bool good(L l,L h){
   ++count;
   auto key=make_pair(l,h);
#ifdef CHORDS
   auto it=chord_cache.find(key);
   if(it==chord_cache.end()){
     if(chord_cache.size()>=900)chord_cache.clear();
     it=chord_cache.try_emplace(key,l,h).first;
   }
#ifdef GROUPS
   attempt=accepted;
#endif
#ifdef JUMP
   for(auto& g:it->second.side){
     g.powers.requested.reset();
     g.powers.full.reset();
   }
#endif
#ifdef BATCH
   size_t start=features.size();
#endif
   for(auto& g:it->second.side)if(!positive(g,g.support,g.freq)){
#ifdef BATCH
     features.resize(start);
#endif
     return false;
   }
#ifdef GROUPS
   accepted=attempt;
#endif
#ifdef JUMP
   for(int i=0;i<2;i++){
     auto& p=it->second.side[i].powers;
     lengths[key][i]|=p.requested;
     auto& d=frequencies[p.z];
     d.all|=p.requested;
     d.full|=p.full;
   }
#endif
#ifdef COARSE
   auto& used=ranges[key];
   for(auto& row:collected.rows)used.emplace(row.start,row.start+row.count);
#endif
#ifdef RANGE_SAMPLE
   L squares=0;
   for(auto& row:collected.rows)squares+=row.squares.size();
   layout_rows.insert(layout_rows.end(),{l,h,leaf_id,squares});
#endif
   ++cover[key];
   return true;
#else
   auto it=cache.find(key);
   if(it==cache.end()){
     if(cache.size()>=(m==500 ? 1250 : middle ? 3300 : 19000))cache.clear();
     it=cache.try_emplace(key,l,h).first;
   }
   return positive(it->second,down(I(P)*(m*Y-n*h),n*h),down(I(P)*(m*l-k*Y),m*Y));
#endif
 }
 template<class Bounds>
 bool positive(const Bounds& g,L support,L freq){
#ifdef JUMP
   const auto& sums=g.powers;
#elif defined(GROUPS)
   if(!g.prefix)g.prefix=make_unique<Prefixes>(g);
   const auto& sums=*g.prefix;
#endif
   constexpr L step=(middle || m==500) ? 3000000 : 2700000;
   L lo[80]={g.ll-step*eh,step*el-g.lh-10};
   for(unsigned i=0;i<cuts.size();i++){
    auto [j,c,sign]=cuts[i];
    if(!j)lo[i+2]=sign>0?g.lower-c:c-g.tilt;
#ifdef JUMP
    else lo[i+2]=sign*(sums.cut(j,sign)-c);
#else
    else lo[i+2]=sign>0?g.low[2*j-2]-c:c-g.high[2*j-2];
#endif
   }
   I total=I(dual[0])*support+I(dual[1])*freq;
   for(unsigned i=2;i<dual.size();i++)total+=I(dual[i])*lo[i-2];
#ifdef COARSE
#ifdef BATCH
   features.insert(features.end(),{support,freq});
   features.insert(features.end(),lo,lo+dual.size()-2);
#endif
   return collected.score(sums,lo,total)>0;
#else
   for(auto& q:terms){
    I score=0;
    // Pair prices rise by minus logMiss at each step of the group.
    int i=0;
    for(auto& row:q.groups){
      L B[2]={},bonus=0,base=row.pairPrice;
      L cp[2],cn[2];
      for(int j=0;j<2;j++){
        cp[j]=row.slot[j].plus(lo);
        cn[j]=row.slot[j].minus(lo);
      }
#ifdef GROUPS
      int end=i+row.count;
      attempt.slots+=row.count;
      ++attempt.groups;
#ifdef JUMP
      score+=sums.linear(i,end,base,-row.logMiss,row.beta);
      for(int j=0;j<2;j++)
        B[j]=group_clip(row.slot[j],sums,i,end,cp[j],cn[j],j,el);
      i=end;
#else
      I linear=sums.price(i,end,base,-row.logMiss)
              +I(row.beta)*(sums.tail[0][end].lo-sums.tail[0][i].lo);
      L grouped[2];
      for(int j=0;j<2;j++)
        grouped[j]=group_clip(row.slot[j],sums.tail[j],i,end,cp[j],cn[j],el);
#ifdef GROUP_CHECK
      I original=score;
#else
      score+=linear;
      B[0]=grouped[0];B[1]=grouped[1];
      i=end;
#endif
#endif
#endif
#if !defined(GROUPS) || defined(GROUP_CHECK)
      for(int rep=0;rep<row.count;rep++,i++){
        score+=I(base)*(base>=0?g.pairLow[i]:g.pairHigh[i])+I(row.beta)*g.low[2*i];
        base-=row.logMiss;
        for(int j=0;j<2;j++){
          int z=2*i+j;
          L error=0;
          L bound=row.slot[j].clip(g.low[z],g.high[z],g.var[z],cp[j],cn[j],error);
          B[j]+=bound;
          if constexpr(m==500)
            if(!j && row.bonus)bonus+=(m-k)*(g.low[z]-bound)-m*error;
        }
      }
#ifdef GROUP_CHECK
      assert(score-original==linear && grouped[0]>=B[0] && grouped[1]>=B[1]);
#endif
#endif
      score+=I(row.cb)*B[0]+I(q.ca)*B[1];
      if constexpr(m==500)score+=down(I(69)*U*bonus,100*m);
    }
    assert(i==q.t-1);
    // RadiusReveal charges singletons at the upper endpoint of their probability.
    I debit=I(q.cost)*g.tilt;
    if constexpr(m==500)debit=(I(q.cost)*P*g.before[q.t]+A-1)/A;
    total+=I(q.w)*down(score*m+I(q.fee)*P-debit,U*(q.t-1)*k);
   }
   return total>0;
#endif
 }
 L visit(L l,L h){
   if((h<=2*l || h<=Y/T) && good(l,h))return 0;
   if(l+1==h)return h;
   L z=(l+h)/2;
   L first=visit(l,z);
   return first?first:visit(z,h);
 }
};
extern "C" L validate(const L* p,L size_words,L* count){
 auto end=p+size_words;
 Leaf f;
#ifdef RANGE_SAMPLE
 static L leaf_id=0;
 f.leaf_id=leaf_id++;
#endif
 f.el=*p++;f.eh=*p++;
 L size=*p++;
 for(int i=0;i<size;i++,p+=3)f.cuts.push_back({p[0],p[1],p[2]});
 f.dual.assign(p,p+size+4);p+=size+4;
#ifdef COARSE
 f.collected.read(p);
#else
 L num=*p++;
 for(int i=0;i<num;i++){
   Trial q;
   q.w=*p++;q.t=*p++;q.ca=*p++;q.fee=*p++;q.cost=*p++;
   L len=*p++;
   for(int j=0;j<len;j++){
     Group g;
     g.count=*p++;g.pairPrice=*p++;g.logMiss=*p++;g.beta=*p++;g.cb=*p++;
     if constexpr(m==500)g.bonus=*p++;
     for(auto& slot:g.slot){
       slot.d=*p++;slot.z=*p++;slot.c=*p++;slot.b=*p++;slot.a=*p++;
       for(Corr* c:{&slot.plus,&slot.minus}){
         L nterms=*p++;
         for(int l=0;l<nterms;l++,p+=2)c->terms.emplace_back(p[0],p[1]);
       }
     }
     q.groups.push_back(move(g));
   }
   f.terms.push_back(move(q));
 }
#endif
 assert(p==end);
#ifdef BATCH
 features.clear();
#endif
 auto ans=f.visit(0,Y);
 *count=f.count;
 return ans;
}

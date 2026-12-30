// Affine bounds at a common interpolation parameter. See RadiusChords.md.
static_assert(m==64000 || m==5600 || m==67200 || m==5880 || m==69000 || m==6000 || m==70000 || m==6100);
constexpr L scale=10000000000000LL;
struct Line {
 L x[2];
 Line operator+(Line b) const {return {x[0]+b.x[0],x[1]+b.x[1]};}
 Line operator-(Line b) const {return {x[0]-b.x[0],x[1]-b.x[1]};}
 Line times(L c) const {return {c*x[0],c*x[1]};}
 // Product = chord - t(1-t) times the product of the increments.
 Line product(Line b,bool upper) const {
   I gap=I(x[1]-x[0])*(b.x[1]-b.x[0]);
   auto at=[&](int i){
     I v=4*I(x[i])*b.x[i];
     return upper?up(v-min(I(0),gap),4*scale):down(v-max(I(0),gap),4*scale);
   };
   return {at(0),at(1)};
 }
};
#ifdef JUMP
#include "radius_jump.hpp"
#elif defined(GROUPS)
#include <memory>
struct Prefixes;
#endif
struct Ends {
#ifdef JUMP
 Powers powers;
#elif defined(GROUPS)
 mutable unique_ptr<Prefixes> prefix;
#endif
 L ll,lh,lower,tilt,support,freq;
#ifndef JUMP
 int low[T*2],high[T*2],var[T*2],pairLow[T],pairHigh[T];
#endif
};
struct Chords {
 Ends side[2];
 Chords(L l,L h){
   Line one{scale,scale}, y{l*(scale/Y),h*(scale/Y)}, miss=one-y;
#ifdef RATIONAL_TILT
   // Search with the same rational tilt as the binary proof. Twelve
   // directed squarings bracket the 4096th power. The independent
   // replay computes the exact floor using arbitrary-precision integers.
   constexpr L peak=(middle?278:389)*Y/1000, S=100000000000000000LL;
   constexpr L b=4096*Y;
   auto tilt_bound=[](L z,bool upper){
     L a=b+3*(z-peak);
     L s=upper?up(I(S)*b,a):down(I(S)*b,a);
     for(int i=0;i<12;i++)
       s=upper?up(I(s)*s,S):down(I(s)*s,S);
     return s/(S/scale)+(upper?1:0);
   };
   L e=tilt_bound(l,false),u=tilt_bound(l,true);
   Line below{e,e-up(I(u)*3*4096*(h-l),b+3*(l-peak))};
   Line above{u,tilt_bound(h,true)};
#else
   // Upper secant, lower tangent at l, for exp(3(peak-y)).
   constexpr L peak=(middle?278:389)*Y/1000, S=10000000000000000LL;
   constexpr I b=I(Y)<<30;
   auto exp_bound=[](L x,bool upper){
     I s=upper?(S*b+b-x-1)/(b-x):S*(b+x)/b;
     for(int i=0;i<30;i++)s=(s*s+(upper?S-1:0))/S;
     return L(upper?(s+S/scale-1)/(S/scale):s/(S/scale));
   };
   L e=exp_bound(3*(peak-l),false);
   Line below{e, e-up(I(exp_bound(3*(peak-l),true))*3*(h-l),Y)};
   Line above{exp_bound(3*(peak-l),true),exp_bound(3*(peak-h),true)};
#endif
   for(int a=0;a<2;a++){
     L z=a?h:l;
     auto& g=side[a];
     g.lower=down(below.product(y,false).x[a],scale/P);
     g.tilt=up(above.product(y,true).x[a],scale/P);
     g.freq=down(I(P)*(m*z-k*Y),m*Y);
     // Tangent to p/y at the midpoint. The denominator needs 128 bits.
     g.support=!l ? down(I(P)*m*Y,n*h)-P : L((4*I(P)*m*Y*(l+h-z))/(I(n)*(l+h)*(l+h)))-P;
     g.ll=down(P*loglo(k*Y,m*(l?z:h)),U);
     g.lh=up(-P*loglo(m*max(1L,l?z:l),k*Y),U);
     if(l)g.ll-=L((3*I(P)*(h-l)*(h-l)+8*I(l)*h-1)/(8*I(l)*h));
   }
#ifdef JUMP
   side[0].powers.init(l,h,l);
   side[1].powers.init(l,h,h);
   for(auto& g:side){
     g.powers.left=&side[0].powers;
     g.powers.right=&side[1].powers;
   }
#else
   Line pl=one,ph=one,prev{};
   for(L i=1;i<=T;i++){
     auto bl=pl.product(y,false),bh=ph.product(y,true);
     pl=pl.product(miss,false);
     ph=ph.product(miss,true);
     Line u1=one-ph, U1=one-pl, u2=u1-bh.times(i), U2=U1-bl.times(i);
     Line v1=U1.product(bh,true);
     Line v2=U2.product(prev+prev.product(y,true).times(i-1),true);
     prev=bh;
     for(int a=0;a<2;a++){
       auto& g=side[a];
       auto pack=[](L value,bool upper){
         L v=upper?up(value,scale/P):down(value,scale/P);
         assert(-10*P<=v && v<=10*P);
         return int(v);
       };
       int j=2*i-2;
       g.pairLow[i-1]=pack(i*bl.x[a],false);
       g.pairHigh[i-1]=pack(i*bh.x[a],true);
       g.low[j]=pack(u2.x[a],false);
       g.high[j]=pack(U2.x[a],true);
       g.low[j+1]=pack(u1.x[a],false);
       g.high[j+1]=pack(U1.x[a],true);
       g.var[j]=pack(v2.x[a],true);
       g.var[j+1]=pack(v1.x[a],true);
     }
   }
#endif
 }
#ifdef JUMP
 Chords(const Chords&)=delete; // Powers refers to its companion in this cache node.
#endif
};
map<pair<L,L>,Chords> chord_cache;
// Count the cover separately from unsuccessful bisection attempts.
map<pair<L,L>,L> cover;
extern "C" L cover_size(L* distinct){
 L total=0;
 for(auto& entry:cover)total+=entry.second;
 *distinct=cover.size();
 return total;
}

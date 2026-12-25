// Exact bounding boxes on S^3. No floating-point geometry, no assumptions about contact degrees.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error This verifier requires assertions.
#endif
using namespace std;
using I=int64_t; using W=__int128_t;
struct Z{int32_t a,b;};  // a+b phi
using V=array<Z,5>;
using Edge=pair<int,int>;
struct Surd{ I a,b; }; // a+b sqrt(5)
int sign(Surd q) {
 if(!q.b)return(q.a>0)-(q.a<0);
 if(!q.a||((q.a>0)==(q.b>0)))return q.b>0 ? 1:-1;
 W diff=W(q.a)*q.a-5*W(q.b)*q.b;
 return diff>0?(q.a>0?1:-1):(q.b>0?1:-1);
}
Surd prod(Z x,Z y){ // 4xy
 I a=2LL*x.a+x.b,b=x.b,c=2LL*y.a+y.b,d=y.b;
 return {a*c+5*b*d,a*d+b*c};
}
int test(const V &x,const V &y,bool diag=false){
 auto [u,v]=prod(x[4],y[4]);
 I p=5*u+10*v+(diag?4:-4),q=2*u+5*v;
 for(int k=0;k<4;k++){auto [a,b]=prod(x[k],y[k]);p-=a;q-=b;}
 return sign({p,q}); // sign(-dot-1), or sign(1-dot) on diagonal
}
bool pole(const V& x){
 Z sum{};
 for(int i=0;i<3;i++){sum.a+=x[i].a;sum.b+=x[i].b;}
 if(sign({2LL*sum.a+sum.b,sum.b})>=0)return true;
 auto [u,v]=prod(x[4],x[4]);auto [a,b]=prod(sum,sum);
 return sign({15*u+30*v-a,6*u+15*v-b})>0;
}
const I D=I(1)<<56,F=116591636300909180LL,G=I(1)<<39;
W lower(Z x){return W(x.a)*D+W(x.b)*(F+(x.b<0));}
W upper(Z x){return W(x.a)*D+W(x.b)*(F+(x.b>0));}
I down(W a,W b){
 assert(b>0 && a>=-10*b && a<=10*b);
 return I(a*G/b)-(a<0);
}
struct Box{I l[4],h[4];};
Box box(const V&x){
 Box b;
 W l=lower(x[4]),h=upper(x[4]);assert(l>0 && h>=l);
 // If z is a point of this cap, ||alpha*s*z - x_spatial|| <= 1.
 for(int i=0;i<4;i++){
   W a=lower(x[i])-D,c=-upper(x[i])-D;
   b.l[i]=down(a,a<0?l:h);
   b.h[i]=-down(c,c<0?l:h);
   assert(b.l[i]<=b.h[i]);
 }
 return b;
}
bool disjoint(const Box& a,const Box& b){
 for(int i=0;i<4;i++)if(a.l[i]>b.h[i]||b.l[i]>a.h[i])return true;
 return false;
}
struct Node{Box b; int lo,hi,first=-1,second=-1;};
struct Census{
 I ruled=0,exact=0,contacts=0,overlaps=0;
};
vector<Node> tree;vector<V> points;vector<Box> bounds;vector<int> order;
int build(int lo,int hi){
 Box b=bounds[order[lo]];
 for(int i=lo+1;i<hi;i++){
  auto &x=bounds[order[i]];
  for(int k=0;k<4;k++){b.l[k]=min(b.l[k],x.l[k]);b.h[k]=max(b.h[k],x.h[k]);}
 }
 int index=int(tree.size());tree.push_back({b,lo,hi});
 if(hi-lo>12){
  int mid=(lo+hi)/2;
  int axis=0;for(int k=1;k<4;k++)if(b.h[k]-b.l[k]>b.h[axis]-b.l[axis])axis=k;
  nth_element(order.begin()+lo,order.begin()+mid,order.begin()+hi,[axis](int a,int c){
   const auto &x=bounds[a],&y=bounds[c];
   return x.l[axis]+x.h[axis]<y.l[axis]+y.h[axis];});
  int first=build(lo,mid),second=build(mid,hi);
  tree[index].first=first;tree[index].second=second;
 }
 return index;
}
template<typename Hit> void query(int p,int start,int i,Census &s,Hit&hit){
 const Node &t=tree[p];
 if(t.hi<=start)return;
 if(disjoint(bounds[i],t.b)){s.ruled+=t.hi-max(start,t.lo);return;}
 if(t.first>=0){query(t.first,start,i,s,hit);query(t.second,start,i,s,hit);return;}
 for(int j=max(start,t.lo);j<t.hi;j++){
   int id=order[j];
   if(disjoint(bounds[i],bounds[id])){s.ruled++;continue;}
   int z=test(points[i],points[id]);
   s.exact++;
   if(z<0)s.overlaps++;
   if(z==0){s.contacts++;hit(i,id);}
 }
}
int main(int argc,char **argv){
 assert(argc==4);
 const int n=stoi(argv[2]);
 assert(n>0&&n<16000000);
 assert(W(F)*F-W(D)*F-W(D)*D<0 && W(F+1)*(F+1)-W(D)*(F+1)-W(D)*D>0);
 points.resize(n);bounds.resize(n);order.resize(n);iota(order.begin(),order.end(),0);
 ifstream f(argv[1]);int poles=0,top=0;
 for(auto &v:points){
  for(auto &x:v){f>>x.a>>x.b;assert(f&&abs(I(x.a))<=10000000&&abs(I(x.b))<=10000000);
     top=max({top,abs(x.a),abs(x.b)});}
  assert(test(v,v,true)==0);assert(lower(v[4])>0);poles+=pole(v);bounds[&v-points.data()]=box(v);
 }
 string extra;assert(!(f>>extra)&&f.eof());
 assert(poles==n);  // strict exterior point for stereographic projection
 cout<<"n "<<n<<" norms ok, v5 positive, pole outside "<<poles<<" max coeff "<<top<<endl;
 build(0,n);
 Census total;
 vector<int>degree(n);
 vector<Edge> edges;
 bool write=string(argv[3])!="-";
 #pragma omp parallel
 {
  Census local;vector<Edge> partial;
  auto hit=[&](int i,int j){
    if(write)partial.emplace_back(min(i,j),max(i,j));
    #pragma omp atomic update
    degree[i]++;
    #pragma omp atomic update
    degree[j]++;
  };
  #pragma omp for schedule(dynamic,256)
  for(int k=0;k<n-1;k++){
   I old=local.exact+local.ruled;
   query(0,k+1,order[k],local,hit);
   assert(local.exact+local.ruled-old==n-k-1);
  }
  #pragma omp critical
  {
    total.exact+=local.exact;total.ruled+=local.ruled;total.contacts+=local.contacts;total.overlaps+=local.overlaps;
    if(write)edges.insert(edges.end(),partial.begin(),partial.end());
  }
 }
 assert(total.exact+total.ruled==I(n)*(n-1)/2);
 cout<<"pairs "<<total.exact+total.ruled<<" box_separated "<<total.ruled<<" exact_tests "<<total.exact
     <<" contacts "<<total.contacts<<" overlaps "<<total.overlaps<<" score "<<1214*total.contacts-7656LL*n<<endl;
 map<int,int> freq;
 for(int i:degree)freq[i]++;
 cout<<"degree:count";for(auto [k,m]:freq)cout<<" "<<k<<":"<<m;cout<<endl;
 assert(accumulate(degree.begin(),degree.end(),I(0))==2*total.contacts);
 if(write){
   sort(edges.begin(),edges.end());assert(adjacent_find(edges.begin(),edges.end())==edges.end());
   assert(I(edges.size())==total.contacts);ofstream out(argv[3]);
   for(auto [i,j]:edges)out<<i<<" "<<j<<"\n";
   out.close();assert(out);
 }
 return total.overlaps==0?0:1;
}

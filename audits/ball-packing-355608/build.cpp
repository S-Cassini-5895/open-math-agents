// Generate exact packings from dual-graph words and masks, using
// integer phi-components of (v1,...,v4,v5/alpha).  C++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
#include <cassert>
#ifdef NDEBUG
#error This verifier requires assertions.
#endif
using namespace std;
using I=int64_t;
using W=array<I,10>;
using P=array<int,4>;
const P mirrors[3]={{2,0,0,0},{1,1,1,1},{1,1,1,-1}};
W flip(W u,P p){
  // k = p.x - 2 phi^2 s. Use k/2, integral for this orbit.
  I a=0,b=0;
  for(int j=0;j<4;j++){a+=u[2*j]*p[j];b+=u[2*j+1]*p[j];}
  assert(a%2==0&&b%2==0);
  a=a/2-u[8]-u[9];b=b/2-u[8]-2*u[9];
  for(int j=0;j<4;j++){u[2*j]-=(2*a+b)*p[j];u[2*j+1]-=(a+3*b)*p[j];}
  u[8]-=2*a;u[9]-=2*b;return u;
}
int main(int argc,char**argv){
 assert(argc==3);
 vector<W> initial;
 P perm={0,1,2,3};
 do{
  int inv=0;
  for(int i=0;i<4;i++)for(int j=0;j<i;j++)inv+=perm[j]>perm[i];
  if(inv%2)continue;
  for(int mask=0;mask<8;mask++){
   W u={1,1,0,1,1,0,0,0,1,0},v=u;
   for(int i=0;i<4;i++)for(int k=0;k<2;k++) v[2*i+k]=u[2*perm[i]+k]*((mask>>perm[i])&1?-1:1);
   initial.push_back(v);
  }
 }while(next_permutation(perm.begin(),perm.end()));
 assert(initial.size()==96);
 vector<P> poles;
 for(int i=0;i<4;i++)for(int t:{2,-2}){P p={};p[i]=t;poles.push_back(p);}
 for(int mask=0;mask<16;mask++){P p={};for(int i=0;i<4;i++)p[i]=(mask>>i&1)?1:-1;poles.push_back(p);}
 vector<int> labels;
 for(P p:poles){
   W v={};v[8]=1;for(int i=0;i<4;i++)v[2*i+1]=p[i];
   int mask=0;
   for(int i=0;i<3;i++) if(p==mirrors[i])mask=1<<i;
   labels.push_back(mask);initial.push_back(v);
 }
 vector<W> packed;
 ifstream in(argv[1]); string word; int mask;int atoms=0,capcount=0;
 while(in>>word>>mask){
   if(word=="-")word="";
   assert(word.size()<=25 && word.find_first_not_of("012")==string::npos);
   assert(mask>=0 && mask<8);
   atoms++;
   for(int i=0;i<120;i++){
    if(i>=96 && (mask&labels[i-96]))continue;
    capcount+=(i>=96);
    W v=initial[i];
    for(auto p=word.rbegin();p!=word.rend();p++)v=flip(v,mirrors[*p-'0']);
    packed.push_back(v);
   }
 }
 assert(in.eof()&&atoms>0);
 sort(packed.begin(),packed.end());packed.erase(unique(packed.begin(),packed.end()),packed.end());
 ofstream out(argv[2]);I mx=0;
 for(auto &v:packed){for(auto t:v){out<<t<<" ";mx=max(mx,abs(t));}out<<"\n";}
 out.close();assert(bool(out));
 cout<<argv[1]<<" atoms "<<atoms<<" caps "<<capcount<<" unique balls "<<packed.size()<<" largest coefficient "<<mx<<"\n";
}

// Exact fixed-format checker for the Zenodo v1 data. No external libraries.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
#include <omp.h>
using namespace std;
using I=int64_t;
using B=__int128_t;
struct Q {
 I a=0,b=0; // a + b phi
 Q operator+(Q y)const{return {a+y.a,b+y.b};}
 Q operator-(Q y)const{return {a-y.a,b-y.b};}
 Q operator*(Q y)const{return {a*y.a+b*y.b,a*y.b+b*(y.a+y.b)};}
 int sign() const {
  I u=2*a+b;
  if(!b) return (u>0)-(u<0);
  if(!u|| (u<0)==(b<0))return b>0?1:-1;
  return B(u)*u>5*B(b)*b ? (u>0?1:-1) : (b>0?1:-1);
 }
};
using V=array<Q,5>;
constexpr Q one={1,0}, alpha2={3,4};
Q inner(const V&x,const V&y){
 return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]+x[3]*y[3]-(alpha2*x[4])*y[4];
}
void need(bool t,const string&s){if(!t){cerr<<"failed "<<s<<endl;exit(1);}}
I integer(const string&s){
 I v;auto p=from_chars(s.data(),s.data()+s.size(),v);
 need(p.ec==errc() && p.ptr==s.data()+s.size() && -1000000000<=v && v<=1000000000,"integer");return v;
}
I four(string s){
 size_t k=s.find('/');if(k==string::npos)return 4*integer(s);
 I q=integer(s.substr(k+1));need(q==1||q==2||q==4,"denominator");return integer(s.substr(0,k))*(4/q);
}
V parse(string s){
 istringstream in(s);string tok;V v;
 for(int i=0;i<5;i++){
  need(bool(in>>tok),"column");I c[4]={}; size_t start=0;
  for(int j=0;;j++){
    need(j<4,"degree");auto pos=tok.find(',',start); c[j]=four(tok.substr(start,pos-start));
    if(pos==string::npos)break;
    start=pos+1;
  }
  int h=i==4;
  need(c[1-h]==0&&c[3-h]==0,"parity");
  I u=c[h]+3*c[h+2];
  need(u%4==0,"phi-integral");v[i]={u/4,c[h+2]};
 }
 need(!(in>>tok),"extra");return v;
}
int main(int argc,char**argv){
 need(argc==3,"syntax: all input output-prefix");string pref=argv[2];
 ifstream input(argv[1]);string s;
 while(getline(input,s)&&s.size()&&s[0]=='#'){}
 need(s=="poly 5 0 -10 0 1"&&getline(input,s)&&s=="interval 3 4"&&getline(input,s)&&s.substr(0,2)=="n ","header");
 int n=integer(s.substr(2));need(n>0 && n<2000000,"size");
 vector<V> a(n);I M=0;int poles[2]={};
 ofstream pack(pref+".phi");
 for(int i=0;i<n;i++){
  need(bool(getline(input,s)),"short");V x=parse(s);a[i]=x;
  for(auto z:x){M=max(M,max(abs(z.a),abs(z.b)));pack<<z.a<<' '<<z.b<<' ';}pack<<'\n';
  need(M<=10000000,"coefficient range");
  need((inner(x,x)-one).sign()==0 && x[4].sign()>0,"norm or orientation");
  Q sum=x[0]+x[1]+x[2];
  if(sum.sign()>=0 || (Q{9,12}*x[4]*x[4]-sum*sum).sign()>0)poles[0]++;
  if(sum.sign()<=0 || (Q{9,12}*x[4]*x[4]-sum*sum).sign()>0)poles[1]++;
 }
 need(!getline(input,s)&&input.eof(),"long");pack.close();
 need(bool(pack) && poles[0]==n, "coordinate output or projection pole");
 cout<<n<<" valid, max coefficient "<<M<<" pole coverage (exteriors) "<<poles[0]<<" "<<poles[1]<<endl;
 vector<vector<int>> graph(n);I pairs=0,overlaps=0;Q mn;I count=0;
 #pragma omp parallel reduction(+:pairs,overlaps)
 {
  Q best;I cnt=0;
  #pragma omp for schedule(dynamic,32)
  for(int i=0;i<n;i++){
    const V x=a[i];Q time=alpha2*x[4];
    for(int j=i+1;j<n;j++){
     const V &y=a[j];
     Q g=time*y[4]-one-x[0]*y[0]-x[1]*y[1]-x[2]*y[2]-x[3]*y[3];
     int sign=g.sign();pairs++;
     if(!sign)graph[i].push_back(j);
     else if(sign<0)overlaps++;
     else if(!cnt || (g-best).sign()<0){best=g;cnt=1;}
     else if(g.a==best.a && g.b==best.b)cnt++;
    }
  }
  #pragma omp critical
  {
   if(cnt){if(!count||(best-mn).sign()<0){mn=best;count=cnt;}
   else if(best.a==mn.a&&best.b==mn.b)count+=cnt;}
  }
 }
 vector<int> deg(n,0);ofstream edges(pref+".edges");I E=0;
 for(int i=0;i<n;i++)for(int j:graph[i]){edges<<i<<' '<<j<<'\n';deg[i]++;deg[j]++;E++;}
 edges.close();need(bool(edges),"edge output");map<int,int> hist;for(int k:deg)hist[k]++;
 cout<<"pairs "<<pairs<<" contacts "<<E<<" strict "<<pairs-E-overlaps<<" overlaps "<<overlaps<<" score "<<1214*E-7656LL*n<<"\n";
 cout<<"min positive slack "<<mn.a<<" + "<<mn.b<<" phi count "<<count<<"\ndegrees";
 for(auto [k,m]:hist)cout<<" "<<k<<":"<<m;
 cout<<"\n";need(!overlaps&&pairs==I(n)*(n-1)/2,"pairs or overlap");
}

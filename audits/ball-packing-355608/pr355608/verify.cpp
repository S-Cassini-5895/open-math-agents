// S-Cassini-5895. Standalone exact audit for the submitted format subset.
// a+b*sqrt(5) represents TWICE a spatial coordinate, or twice v5/theta.
// theta>0, theta^2=(5+sqrt(5))/2. No numerical approximation used.
#include <array>
#include <iostream>
#include <vector>
#include <map>
#include <sstream>
#include <fstream>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <string>
using namespace std;
using I=int64_t;
struct Q {
    I a,b;
    Q operator+(Q y) const {return {a+y.a,b+y.b};}
    Q operator-(Q y) const {return {a-y.a,b-y.b};}
    Q operator*(Q y) const {return {a*y.a+5*b*y.b,a*y.b+b*y.a};}
    int sign() const {
        if(!b) return (a>0)-(a<0);
        if(!a || (a<0)==(b<0)) return (b>0?1:-1);
        __int128 d=__int128(a)*a-5*__int128(b)*b;
        return d>0 ? (a>0?1:-1):(b>0?1:-1); // sqrt(5) irrational
    }
};
using V=array<Q,5>;
const Q twice_square{5,1};
Q dot8(const V&x,const V&y) {
    Q r=x[0]*y[0]+x[1]*y[1]+x[2]*y[2]+x[3]*y[3];
    return (r+r)-(twice_square*(x[4]*y[4]));
}
void check(bool ok,const char* m){ if(!ok){cerr<<m<<"\n";exit(1);} }
V parse(const string& line) {
    V v;
    istringstream in(line);
    string w;
    for(int k=0;k<5;k++) {
        check(bool(in>>w),"short row");
        I c[4]={};
        size_t pos=0;
        for(int i=0;;i++) {
            check(i<4,"degree");
            size_t end=w.find(',',pos);
            auto s=w.substr(pos,end-pos);
            auto p=from_chars(s.data(),s.data()+s.size(),c[i]);
            check(p.ec==errc() && p.ptr==s.data()+s.size() && c[i]>=-5000 && c[i]<=5000,"coefficient");
            if(end==string::npos) break;
            pos=end+1;
        }
        int o=k==4;
        check(!c[1-o] && !c[3-o],"unexpected power");
        v[k]={2*c[o]+5*c[o+2],c[o+2]};
    }
    check(!(in>>w),"extra column");
    return v;
}
int main(int argc,char**argv) {
    check(argc==3,"usage: verify INPUT EDGEFILE");
    ifstream in(argv[1]);ofstream out(argv[2]);string row;
    for(string header:{"poly 5 0 -5 0 1","interval 3/2 2","n 25599"})
        check(getline(in,row) && row==header,"wrong header");
    vector<V> v;
    while(getline(in,row)) {
        V x=parse(row);
        check((dot8(x,x)-Q{8,0}).sign()==0,"unit norm");
        check(x[4].sign()>0,"nonpositive fifth coordinate");
        // q=(-1,-1,-1,0)/sqrt(3). Need sqrt(3)*theta*x[4] > -(x[0]+x[1]+x[2]).
        Q s=x[0]+x[1]+x[2];
        check(s.sign()>=0 || ((Q{15,3}*x[4]*x[4])-(Q{2,0}*s*s)).sign()>0,"pole not exterior");
        v.push_back(x);
    }
    check(in.eof() && v.size()==25599,"bad row count");
    I n=v.size(),E=0,pairs=0,closest_count=0;
    Q closest{};
    vector<int> deg(n,0);
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
        pairs++;
        Q gap=Q{-8,0}-dot8(v[i],v[j]); // 8*(-1-<v_i,v_j>)
        int z=gap.sign();
        if(z<0){cerr<<"overlap "<<i<<" "<<j<<"\n";return 1;}
        if(!z) {out<<i<<" "<<j<<"\n"; E++;deg[i]++;deg[j]++;}
        else if(!closest_count || (gap-closest).sign()<0){closest=gap;closest_count=1;}
        else if(gap.a==closest.a && gap.b==closest.b) closest_count++;
    }
    out.close();check(bool(out),"edge file");
    map<int,int> hist;
    for(int k:deg)hist[k]++;
    cout<<"n "<<n<<" norm_failures 0 nonpositive_v5 0 pole_failures 0\n"
        <<"pairs "<<pairs<<" contacts "<<E<<" strict "<<pairs-E<<" overlap 0\n"
        <<"min positive -1-dot = ("<<closest.a<<" + "<<closest.b<<"*sqrt(5))/8 multiplicity "<<closest_count<<"\n"
        <<"degree:count";
    for(auto h:hist) cout<<" "<<h.first<<":"<<h.second;
    cout<<"\nscore "<<2*607*E-7656*n<<"\n";
    check(pairs==n*(n-1)/2 && 2*607*E>7656*n,"target missed");
}

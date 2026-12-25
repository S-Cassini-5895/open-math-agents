// A second check of the phi files. Integer support planes in a rotated
// basis, dual-tree pair traversal, direct arithmetic in Z[phi].
// No code from the author or the first box checker is called here.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error This verifier requires assertions.
#endif
using I=int64_t;
using L=__int128_t;
struct Phi {
    I a,b;
    Phi operator+(Phi y)const{return {a+y.a,b+y.b};}
    Phi operator-(Phi y)const{return {a-y.a,b-y.b};}
    Phi operator*(I y)const{return {a*y,b*y};}
    Phi operator*(Phi y)const{return {a*y.a+b*y.b,a*y.b+b*y.a+b*y.b};}
    int sign() const {
        if(b==0)return (a>0)-(a<0);
        if(a==0 || (a>0)==(b>0))return (b>0?1:-1);
        // Conjugate of phi is negative, so a+b*phi' has sign(a).
        L norm=L(a)*a+L(a)*b-L(b)*b;
        return (norm>0?1:-1)*(a>0?1:-1);
    }
    I approx() const {return a*102334155LL+b*165580141LL;}
};
constexpr Phi unit{1,0},weight{3,4};
constexpr int scale=100000000;
struct Point {
    array<int,10> coords;
    Phi get(int j) const{return {coords[2*j],coords[2*j+1]};}
};
struct Rect {
    array<int,4> lo,hi;
    bool apart(const Rect& y) const{
        for(int k=0;k<4;k++)if(hi[k]<y.lo[k] || lo[k]>y.hi[k])return true;
        return false;
    }
    void include(const Rect& y) {
        for(int k=0;k<4;k++){lo[k]=min(lo[k],y.lo[k]);hi[k]=max(hi[k],y.hi[k]);}
    }
};
struct Cluster {
    Rect rect;
    int start,end,left,right;
    int size()const{return end-start;}
};
vector<Point> points;
vector<Rect> rects;
vector<int> ids;
vector<Cluster> clusters;
vector<pair<int,int>> contacts;
I skipped=0,checked=0;
Phi dot(int i,int j){
    Phi total{0,0};
    for(int k=0;k<4;k++)total=total+points[i].get(k)*points[j].get(k);
    return total-points[i].get(4)*points[j].get(4)*weight;
}
// Return q such that q*s <= scale*w. Approximation only proposes q.
// Verify all plane inequalities exactly, fail closed if proposal is invalid.
int support(Phi w,Phi s){
    L v=L(w.approx())*scale/s.approx()-2;
    assert(-1000000000<=v && v<=1000000000);
    int q=int(v);
    assert((w*scale-s*q).sign()>=0);
    return q;
}
Rect enclose(const Point& x){
    const Phi s=x.get(4);
    assert(s.sign()>0 && s.approx()>0);
    Rect b;
    for(int k=0;k<4;k++){
        Phi w{0,0};
        for(int j=0;j<4;j++)w=w+x.get(j)*(__builtin_parity(k&j)?-1:1);
        // Hadamard rows have Euclidean norm 2.
        b.lo[k]=support(w-unit*2,s);
        b.hi[k]=-support(w*(-1)-unit*2,s);
        assert(b.hi[k]>=b.lo[k]);
    }
    return b;
}
int make_cluster(int l,int r){
    Rect box=rects[ids[l]];
    for(int j=l+1;j<r;j++)box.include(rects[ids[j]]);
    int first=-1,second=-1;
    if(r-l>8){
        int axis=0;
        for(int j=1;j<4;j++)
            if(box.hi[j]-box.lo[j]>box.hi[axis]-box.lo[axis])axis=j;
        int m=(l+r)/2;
        nth_element(ids.begin()+l,ids.begin()+m,ids.begin()+r,[axis](int i,int j){
            // sort by upper endpoint, breaking ties by original index
            auto u=rects[i].hi[axis],v=rects[j].hi[axis];
            return u==v?i<j:u<v;
        });
        first=make_cluster(l,m);second=make_cluster(m,r);
    }
    clusters.push_back({box,l,r,first,second});
    return int(clusters.size())-1;
}
void join(int p,int q){
    const Cluster &x=clusters[p],&y=clusters[q];
    if(p==q && x.left>=0){
        join(x.left,x.left);join(x.left,x.right);join(x.right,x.right);
        return;
    }
    if(x.rect.apart(y.rect)){skipped+=I(x.size())*y.size();return;}
    if(x.size()<y.size()){join(q,p);return;}
    if(x.left>=0){join(x.left,q);join(x.right,q);return;}
    for(int a=x.start;a<x.end;a++)for(int b=p==q?a+1:y.start;b<y.end;b++){
        int i=ids[a],j=ids[b];
        if(rects[i].apart(rects[j])){skipped++;continue;}
        int z=(dot(i,j)+unit).sign();
        checked++;
        if(z>0){cerr<<"overlap "<<i<<" "<<j<<"\n";exit(1);}
        if(z==0)contacts.emplace_back(min(i,j),max(i,j));
    }
}
int main(int argc,char**argv){
    assert(argc==4);
    int n=stoi(argv[2]);assert(n>2 && n<=11000000);
    FILE *f=fopen(argv[1],"r");assert(f);
    points.resize(n);ids.resize(n);rects.resize(n);
    for(int i=0;i<n;i++){
        for(int& z:points[i].coords){
            assert(fscanf(f,"%d",&z)==1 && -10000000<=z && z<=10000000);
        }
        ids[i]=i;
        assert((dot(i,i)-unit).sign()==0);
        rects[i]=enclose(points[i]);
    }
    char more;assert(fscanf(f," %c",&more)==EOF&&feof(f));fclose(f);
    cout<<"checked "<<n<<" norms and "<<8LL*n<<" support planes"<<endl;
    clusters.reserve(n/2+1);
    contacts.reserve(7LL*n);
    int root=make_cluster(0,n);
    join(root,root);
    cout<<"skipped "<<skipped<<" exact "<<checked<<" contacts "<<contacts.size()<<endl;
    assert(skipped+checked==I(n)*(n-1)/2);
    sort(contacts.begin(),contacts.end());
    assert(adjacent_find(contacts.begin(),contacts.end())==contacts.end());
    FILE* out=fopen(argv[3],"w");assert(out);
    for(auto e:contacts)fprintf(out,"%d %d\n",e.first,e.second);
    assert(fclose(out)==0);
}

// C++17. All comparisons affecting the search use integer arithmetic.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=__uint128_t;
using L=uint64_t;
constexpr unsigned bits=126;
constexpr unsigned cutoff=1u<<22;
constexpr U limit=U(1)<<bits;
static_assert(2*U(cutoff)*cutoff*cutoff*cutoff*cutoff > (3*limit)/cutoff);
U common(U a,U b) {while (b){U z=a%b;a=b;b=z;}return a;}
U sq(U x){return x*x;}
string fmt(U x){return x<10?to_string((int)x):fmt(x/10)+char('0'+x%10);}
vector<unsigned> primes;
void sieve(){
    vector<bool> composite(cutoff+1);
    for(unsigned p=3;p<=cutoff;p+=2) if(!composite[p]){
        primes.push_back(p);
        if(p<=cutoff/p) for(unsigned j=p*p;j<=cutoff;j+=2*p) composite[j]=true;
    }
}
// Factor list of the reduced denominator V. M is the least integer with V|M^2.
struct List{
    struct Entry{L p;unsigned v;};
    Entry f[40]{};
    unsigned n=0;
    L M=1;
    bool add(L p,unsigned v,L bound){
        unsigned i=0;
        while(i<n && f[i].p!=p)++i;
        if(i==n){assert(n<40);f[n++]={p,0};}
        for(unsigned j=0;j<v;++j){
            if(f[i].v++%2==0){
                if(U(M)*p>bound)return false;
                M*=p;
            }
        }
        return true;
    }
    // Append factors of c <= sigma(y) < 3y/2. y | Y, c | Y/y.
    bool append(U c,L bound){
        if(c==1)return true;
        // Strip common factors before using square size tests on the residue.
        for(unsigned i=0;i<n;++i){
            L p=f[i].p;
            if(c%p)continue;
            unsigned v=0;
            do{++v;c/=p;}while(c%p==0);
            if(!add(p,v,bound))return false;
        }
        unsigned j=0;
        for(unsigned t:{64u,512u,4096u,32768u,262144u,cutoff}){
            while(j<primes.size() && primes[j]<=t){
                L p=primes[j++];
                if(c<sq(p))break;
                if(c%p)continue;
                unsigned v=0;
                do{++v;c/=p;}while(c%p==0);
                if(!add(p,v,bound))return false;
            }
            if(c==1)return true;
            L room=bound/M;
            if(c<=sq(t))return c<=room && add((L)c,1,bound);
            if(c>sq(room))return false;
            if(c<sq(t)*t){
                // At most two factors. If nonsquare they are distinct.
                L root=L(__builtin_sqrtl((long double)c));
                while(sq(root)>c)--root;
                while(sq(root+1)<=c)++root;
                if(sq(root)==c)return add(root,2,bound);
                if(c>room)return false;
            }
        }
        abort(); // cutoff proof makes this unreachable
    }
};
struct Stats{L visits=0,branches=0,hits=0;};
void visit(U a,U v,U x,L room,const List& b,Stats& stats){
    ++stats.visits;
    if(v==1){
        if(a==1){
            ++stats.hits;
            #pragma omp critical
            cout<<"Y="<<fmt(x)<<"\n";
        }
        return;
    }
    assert(v>1 && a>v && a<2*v && b.n);
    List rest=b;
    unsigned i=0;
    for(unsigned j=1;j<b.n;++j)if(b.f[j].p>b.f[i].p)i=j;
    auto [p,e]=b.f[i];
    rest.f[i]=rest.f[--rest.n];
    L z=1;
    for(unsigned j=0;j<e;j+=2)z*=p;
    rest.M/=z;
    L top=room/rest.M;
    U pe=sq(z)/(e%2?p:1);
    U base=v/pe;
    assert(v%pe==0);
    for(;z<=top;){
        ++stats.branches;
        U y=sq(z);
        // sigma(y) must divide a times the remaining square.
        if(y/a>=sq(room/z))break;
        U s=y+(y-1)/(p-1);
        U d=common(s,a),c=s/d;
        U cap=sq(room/z);
        if(base<=cap/c && common(c,x)==1){
            U den=base*c;
            U mul=y/pe;
            if(a/d<=(2*den-1)/mul){
                U num=(a/d)*mul;
                if(num<=den && (den!=1 || num!=1))break;
                if(num>den || (den==1 && num==1)){
                    List next=rest;
                    if(next.append(c,room/z))visit(num,den,x*y,room/z,next,stats);
                }
            }
        }
        if(U(z)*p>top)break;
        z*=p;
    }
}
int main(int argc,char**argv){
    unsigned k=argc>1?stoi(argv[1]):20;
    if(k<2||k>26)return 1;
    sieve();
    L visits=0,branches=0,hits=0;
    #pragma omp parallel for schedule(dynamic,128) reduction(+:visits,branches,hits)
    for(int D=3;D<(1<<k);D+=2){
        List b;
        Stats stats;
        if(!b.append(D,L(1)<<(bits/2)))abort();
        visit(2*D-1,D,1,L(1)<<(bits/2),b,stats);
        visits+=stats.visits;branches+=stats.branches;hits+=stats.hits;
    }
    cout<<"D < 2^"<<k<<", Y <= 2^"<<bits<<", visits "<<visits<<", powers "<<branches<<", hits "<<hits<<"\n";
}

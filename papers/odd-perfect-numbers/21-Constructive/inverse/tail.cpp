// Prefix enumeration complementing inverse.cpp. C++17, no external libraries.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=__uint128_t;
using L=uint64_t;
string fmt(U x){return x<10?to_string((int)x):fmt(x/10)+char('0'+x%10);}
constexpr unsigned splitbits=26;
constexpr U M=U(1)<<splitbits;

vector<unsigned> primes;
struct Stats{L nodes=0,near=0,tests=0,rows=0,hits=0;};
bool prime(L p){
    for(L q=3;q*q<=p;q+=2)if(p%q==0)return false;
    return p>=3 && p%2;
}
struct Work{U x,s;L room;unsigned idx;};
vector<Work> work;
void descend(U x,U s,L room,unsigned idx,Stats& st,bool split){
    if (split && x>(U(1)<<24)){
        work.push_back({x,s,room,idx});return;
    }

    st.nodes++;
    const U d=2*x-s;
    const U ceiling=(2*x+M-1)/M;
    const U gap=2*d>ceiling?2*d-ceiling:0;
    const U ratio=s/d;
    auto prev=primes[idx-1];
    L high=room;
    if(gap)high=min<U>(high,(4*x-1)/gap);
    else ++st.near;
    if(high>prev && high>ratio){
        // Last base p. If p does not divide s then p < ratio+2, with
        // unrounded ratio. If p divides s then p <= s.
        high=min<U>(high,max<U>(s,ratio+2));
        for(L p=(max<L>(prev,(L)ratio)+1)|1;p<=high;p+=2){
            st.tests++;
            if(p>ratio+2 && s%p!=0)continue;
            for(L z=p;z<=room;){
                st.rows++;
                const U y=U(z)*z;
                const U out=s*(y+(y-1)/(p-1));
                const U total=x*y;
                if(out>=2*total)break;
                const U delta=2*total-out;
                if(delta<=total/M && total%delta==0 && prime(p)){
                    ++st.hits;
                    #pragma omp critical
                    cout<<"Y="<<fmt(total)<<" D="<<fmt(total/delta)<<"\n";
                }
                if(z>room/p)break;
                z*=p;
            }
        }
    }
    // At least two primes remain.
    unsigned b=63-__builtin_clzll(room);
    for(unsigned j=idx;j<primes.size();++j){
        L p=primes[j];
        if(p*p>room)return;
        unsigned n=b/(63-__builtin_clzll(p));
        if(gap*p>=4*n*x)return;
        for(L z=p;z<=room/p;){
            U y=U(z)*z;
            U sn=s*(y+(y-1)/(p-1));
            if(sn>=2*x*y)break;
            descend(x*y,sn,room/z,j+1,st,split);
            z*=p;
        }
    }
    if (U(primes.back())*primes.back() <= room){cerr<<"incomplete "<<fmt(x)<<" "<<prev<<" "<<room<<"\n";abort();}
}
int main(int argc,char**argv){
    int bits=argc>1?stoi(argv[1]):38;
    if(bits<2 || bits>63)return 1;
    unsigned cap=1u<<min(25,(bits+1)/2);
    vector<bool> composite(cap+1);
    primes.push_back(1);
    for(unsigned p=3;p<=cap;p+=2) if(!composite[p]){
        primes.push_back(p);
        if(p<=cap/p) for(unsigned j=p*p;j<=cap;j+=2*p) composite[j]=true;
    }
    Stats s;
    descend(1,1,L(1)<<bits,1,s,true);
    #pragma omp parallel
    {
        Stats a;
        #pragma omp for schedule(dynamic,1)
        for(size_t i=0;i<work.size();++i){
            auto [x,y,m,j]=work[i];
            descend(x,y,m,j,a,false);
        }
        #pragma omp critical
        {
            s.nodes+=a.nodes; s.near+=a.near;
            s.tests+=a.tests; s.rows+=a.rows; s.hits+=a.hits;
        }
    }
    cout<<"D >= 2^"<<splitbits<<", Y <= 2^"<<2*bits<<", prefixes "<<s.nodes<<", near "<<s.near<<", last integers "<<s.tests<<", last powers "<<s.rows<<", hits "<<s.hits<<"\n";
}

// Independent finite checker for the equality sieve.
// Build with g++ -std=c++17 -O3 -fopenmp audit_equal.cpp -o audit_equal
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <algorithm>
using U=std::uint64_t;
using V=std::uint32_t;
struct Cut{V r,first,mask;};
constexpr U W=30000000, T=360000000000ULL, D=1000000000000000000ULL;
static_assert(T%(30*W)==0);
U powmod(U a,U b,U m){
    if(b==0)return 1;
    U z=powmod(a,b/2,m); z=z*z%m;
    return b&1?z*a%m:z;
}
U poly(U x,int n,U p){
    U v=1;
    for(int i=1;i<n;i++)v=(x*v+1)%p;
    return v;
}
int main(){
    // Linear sieve and a separate CRT progression for each class mod 30.
    std::vector<U> primes;
    std::vector<V> lp(4000001);
    for(U p=2;p<lp.size();p++){
        if(!lp[p]){primes.push_back(p);lp[p]=p;}
        for(U r:primes){
            if(p*r>=lp.size()||r>lp[p])break;
            lp[p*r]=r;
        }
    }
    U total=0,n=0;
    for(U b:{11,17,23,29}){
        std::vector<Cut> cuts;
        std::vector<U> exceptions;
        for(U r:primes){
            if(r<=5)continue;
            U z=1;
            while(z%30)z+=r;
            U inv=z/30;
            auto add=[&](U a,V mask){
                U first=((a+5*r-b)*inv)%r;
                if((30*first+b)%r!=a)throw std::logic_error("lift");
                cuts.push_back({V(r),V(first),mask});
            };
            if(r*r<=T){
                add(0,3);
                if(r%30==b)exceptions.push_back(r);
            }
            if(r%3==1){
                U g=1;
                for(U test=r-2;g==1;test--)g=powmod(test,(r-1)/3,r);
                for(U h:{g,g*g%r}){
                    if(h%30==b&&h*h+h+1==r)exceptions.push_back(h);
                    add(h,3);
                }
            }
            if(r<701)for(U a=0;a<r;a++){
                U h=poly(a,3,r);
                if(poly(h,5,r)==0)add(a,2);
                if(poly(h,3,r)==0)add(a,1);
            }
        }
        U count=0,sum=0;
        #pragma omp parallel for schedule(dynamic) reduction(+:count,sum)
        for(int c=0;c<int(T/30/W);c++){
            U beg=W*c;
            std::vector<unsigned char> fail(W,b==29?2:0);
            for(auto x:cuts){
                U j=(x.first+U(x.r)-beg%x.r)%x.r;
                for(;j<W;j+=x.r)fail[j]|=x.mask;
            }
            for(U j=0;j<W;j++)if(fail[j]!=3){
                U p=30*(beg+j)+b;
                if(p>=701){count++;sum+=D/p+(D%p!=0);}
            }
        }
        // All exceptional inputs are primes <= 600000 or primes with F(p)
        // itself prime <= 4000000. Directly handle their possible over-removal.
        std::sort(exceptions.begin(),exceptions.end());
        exceptions.erase(std::unique(exceptions.begin(),exceptions.end()),exceptions.end());
        for(U p:exceptions)if(p>=701&&lp[p]==p){
            U h=p*p+p+1;
            bool t=true,s=true;
            for(U r:primes){
                if(r>=701)break;
                if(r>=5&&poly(h,3,r)==0)s=false;
                if(r>=5&&poly(h,5,r)==0)t=false;
            }
            if(!s&&!t)continue;
            for(U r:primes){
                if(r*r>h)break;
                if(h%r==0){t=s=false;break;}
            }
            if(s||t){count++;sum+=D/p+(D%p!=0);}
        }
        std::cout<<b<<" "<<count<<" "<<sum<<std::endl;
        total+=sum;n+=count;
    }
    std::cout<<"limit "<<T<<" survivors "<<n<<" numerator "<<total<<" denominator "<<D<<std::endl;
}

// Direct upper bound for reciprocal sum over seed sources on [701,T].
// g++ -O3 -std=c++17 -fopenmp sieve_equal.cpp -o sieve_equal
// OMP_NUM_THREADS=6 ./sieve_equal
#include <iostream>
#include <vector>
#include <array>
#include <cmath>
#include <algorithm>
#include <cstdint>
#include <stdexcept>
using I=std::uint64_t;
using W=std::uint32_t;
constexpr I T=360000000000ULL, step=40000000, low=701, lim=4000000;
constexpr I D=1000000000000000000ULL;
static_assert(T%(step*6)==0);
struct Rule{W r,off,start; unsigned char mask;};
I pw(I b,I n,I r){
    I v=1;
    while(n){if(n&1)v=v*b%r;b=b*b%r;n/=2;}
    return v;
}
int main(){
    std::vector<bool> marked(lim+1);
    std::vector<Rule> rules;
    for(I r=2;r<=lim;r++){
        if(marked[r])continue;
        for(I m=r*r;m<=lim;m+=r)marked[m]=true;
        if(r<5)continue;
        auto add=[&](I a,I start,unsigned char mask){
            while(a%6!=5)a+=r;
            rules.push_back({W(r),W(a/6),W(start/6),mask});
        };
        if(r*r<=T)add(0,r+6,0);
        if(r%3==1){
            I u=1;
            for(I b=2;u==1;b++)u=pw(b,(r-1)/3,r);
            if((u*u+u+1)%r)throw std::logic_error("root");
            for(I a:{u,r-u-1}){
                // Ignore this congruence at the prime F(p) itself.
                add(a,a*a+a+1==r?a+6:0,0);
            }
        }
        if(r<low){
            for(I a=0;a<r;a++){
                I b=(a*a+a+1)%r;
                if((b*b+b+1)%r==0)add(a,0,2);
                if((b*b*b*b+b*b*b+b*b+b+1)%r==0)add(a,0,1);
            }
        }
    }
    I cnt=0,mass=0;
    #pragma omp parallel for schedule(dynamic)
    for(int chunk=0;chunk<int(T/(step*6));chunk++){
        I beg=chunk*step,n=0,s=0;
        std::vector<unsigned char> pass(step,3);
        for(auto R:rules){
            I left=std::max(beg,I(R.start)),off=left%R.r;
            I a=left+(R.off>=off?R.off-off:R.off+R.r-off);
            for(I k=a-beg;k<step;k+=R.r)pass[k]&=R.mask;
        }
        for(I k=0;k<step;k++)if(pass[k]){
            I p=6*(k+beg)+5;
            if(p>=low){n++;s+=(D-1)/p+1;}
        }
        #pragma omp critical
        {
            cnt+=n;mass+=s;
            std::cerr<<chunk<<" "<<n<<" "<<s<<"\n";
        }
    }
    std::cout<<"limit "<<T<<" survivors "<<cnt<<" numerator "<<mass<<" denominator "<<D<<"\n";
}

// Alternate audit of the four single-label progressions.
// g++ -O3 -fopenmp -std=c++17 independent_core.cpp -o independent_core
// OMP_NUM_THREADS=2 ./independent_core
#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
using I=std::uint64_t;
using W=std::uint32_t;
constexpr I hi=360000000000ULL, lo=100000000, unit=180000000000000000ULL;
constexpr I width=300000000, groups=hi/30/width;
static_assert(groups*width*30==hi);
struct rule {W prime,offset;};
I powmod(I a,I b,I p) {
    I x=1;
    while(b){ if(b%2)x=x*a%p; b/=2; a=a*a%p; }
    return x;
}
I inverse30(I p) {
    // Solve 30 times an integer equal to 1 modulo p.
    I t=1;
    while(t%30)t+=p;
    return t/30;
}
int main(){
    std::vector<bool> composite(lo+1);
    std::vector<I> primes;
    for(I p=2;p<lo;p++) if(!composite[p]){
        primes.push_back(p);
        for(I m=2*p;m<lo;m+=p)composite[m]=true;
    }
    if(primes.size()!=5761455) throw std::runtime_error("primes");
    for(I a:{11,7,13,19}){
        const I j=a==11?3:5;
        std::vector<rule> cuts;
        for(I p:primes){
            if(p<7)continue;
            if(p*p>hi && (p-1)%j)continue;
            I inv=inverse30(p);
            auto add=[&](I b){
                I offset=(((b+5*p-a)%p)*inv)%p;
                if((30*offset+a)%p!=b)throw std::runtime_error("offset");
                cuts.push_back({W(p),W(offset)});
            };
            if(p*p<=hi) add(0);
            if((p-1)%j==0){
                I root=1;
                for(I candidate=2;root==1;candidate++)
                    root=powmod(candidate,(p-1)/j,p);
                I b=root, k=0;
                while(b!=1){
                    add(b);
                    b=b*root%p;
                    if(++k>=j)throw std::runtime_error("root count");
                }
                if(k+1!=j)throw std::runtime_error("order");
            }
        }
        I n=0,s=0;
        #pragma omp parallel for schedule(dynamic) reduction(+:n,s)
        for(I block=0;block<groups;block++){
            I start=block*width;
            std::vector<I> bits((width+63)/64,~I(0));
            for(auto c:cuts){
                I p=c.prime, h=(hi/30+c.offset-start)%p;
                h=(h+p-(hi/30)%p)%p;
                for(I v=h;v<width;v+=p)bits[v>>6]&=~(I(1)<<(v&63));
            }
            for(I word=0;word<bits.size();word++){
                I flags=bits[word];
                while(flags){
                    I i=word*64+__builtin_ctzll(flags);
                    flags&=flags-1;
                    I p=30*(start+i)+a;
                    if(p>lo && p<hi){
                        n++; s+=(unit+p-1)/p;
                    }
                }
            }
            #pragma omp critical
            std::cerr<<a<<" block "<<block<<"\n";
        }
        std::cout<<"residue "<<a<<" count "<<n<<" numerator "<<s<<std::endl;
    }
}

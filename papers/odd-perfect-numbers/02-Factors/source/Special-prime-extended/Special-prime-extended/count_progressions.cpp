// g++ -O3 -std=c++17 -fopenmp count_progressions.cpp -o count_progressions
// OMP_NUM_THREADS=5 ./count_progressions
// One byte for four residue classes. Bit 0 is for exponent 2, bits 1-3 for exponent 4.
// Each finished stripe is independent. The published rounding is always upward.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;
using W=std::uint32_t;
constexpr U Y=100000000, T=360000000000ULL;
constexpr U D=180000000000000000ULL, T0=90000000000ULL;
constexpr U stride=100000000, parts=T/(30*stride);
constexpr U values[]={11,7,13,19};
static_assert(T%(30*stride)==0 && D%T==0 && D%T0==0);
struct Row{ W prime; W first[4]; unsigned char mask; };
U power(U b,U e,U p){
    if(e==0)return 1;
    U x=power(b,e/2,p);
    x=x*x%p;
    return e%2?(x*b)%p:x;
}
int main(){
    std::vector<Row> rules;
    rules.reserve(12000000);
    std::vector<bool> composite(Y+1);
    U npr=1;
    for(U r=3;r<Y;r+=2){
        if(composite[r])continue;
        for(U n=r*r;n<=Y;n+=2*r) composite[n]=true;
        ++npr;
        if(r<=5)continue;
        // Without modular inverses, lift each root to the requested class mod 30.
        auto append=[&](U root,unsigned char bit){
            Row row{};
            row.prime=r; row.mask=bit;
            for(int h=0;h<4;h++){
                U z=root;
                while(z%30!=values[h]) z+=r;
                row.first[h]=z/30;
                if(z>=30*r || (30*U(row.first[h])+values[h])%r!=root)
                    throw std::logic_error("lift");
            }
            rules.push_back(row);
        };
        if(r*r<=T)append(0,3);
        for(U j:{5,3}){
            if(r%j!=1)continue;
            U z=1;
            for(U b=r-2;z==1;b--)z=power(b,(r-1)/j,r);
            for(U a=1;a<j;a++){
                U root=power(z,a,r), value=1;
                for(U i=1;i<j;i++)value=(value*root+1)%r;
                if(value!=0 || root==1)throw std::logic_error("not a root");
                append(root,j==3?1:2);
            }
        }
    }
    if(npr!=5761455)throw std::logic_error("prime count");
    std::array<U,4> cnt{}, sums{};
    #pragma omp parallel for schedule(dynamic)
    for(int chunk=0;chunk<int(parts);chunk++){
        U low=U(chunk)*stride;
        std::array<U,4> count{},mass{};
        std::vector<unsigned char> bits(stride,15);
        for(const auto& row:rules){
            U r=row.prime, offset=low%r;
            for(int h=0;h<4;h++){
                if((h==0&&row.mask==2)||(h>0&&row.mask==1))continue;
                U k=row.first[h]>=offset ? row.first[h]-offset : r+row.first[h]-offset;
                unsigned char keep=~(1u<<h);
                for(;k<stride;k+=r) bits[k]&=keep;
            }
        }
        for(U k=0;k<stride;k++)if(bits[k]){
            for(int h=0;h<4;h++){
                if(!(bits[k]&(1u<<h)))continue;
                U p=30*(low+k)+values[h];
                if(p<=Y)continue;
                count[h]++;
                mass[h]+=(D-1)/p+1;
            }
        }
        #pragma omp critical
        {
          for(int h=0;h<4;h++){
            cnt[h]+=count[h];sums[h]+=mass[h];
          }
          std::cerr<<"stripe "<<chunk<<" complete\n";
        }
    }
    U total=0, mass=0;
    for(int h=0;h<4;h++){
        std::cout<<"residue "<<values[h]<<" count "<<cnt[h]<<" numerator "<<sums[h]<<"\n";
        total+=cnt[h];mass+=sums[h];
    }
    std::cout<<"total count "<<total<<" numerator "<<mass<<" denominator "<<D<<"\n";
}

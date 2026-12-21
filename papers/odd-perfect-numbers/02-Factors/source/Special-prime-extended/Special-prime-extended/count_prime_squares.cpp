// g++ -O3 -std=c++17 -fopenmp count_prime_squares.cpp -o count_prime_squares
// OMP_NUM_THREADS=5 ./count_prime_squares
// Three residues share one byte. Two bits per residue stand for exponents 2 and 4.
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
constexpr U values[]={17,23,29};
static_assert(T%(30*stride)==0 && D%T==0 && D%T0==0);
struct Row{ W prime; W first[3]; unsigned char mask; };
struct Summary{
    U n[4]{}, sum=0, cost=0, rounded=0, credited=0;
};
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
            for(int h=0;h<3;h++){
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
    std::vector<Summary> stats(parts);
    #pragma omp parallel for schedule(dynamic)
    for(int chunk=0;chunk<int(parts);chunk++){
        U low=U(chunk)*stride;
        Summary out;
        std::vector<unsigned char> bits(stride,63);
        for(const auto& row:rules){
            U r=row.prime, offset=low%r;
            for(int h=0;h<3;h++){
                U k=row.first[h]>=offset ? row.first[h]-offset : r+row.first[h]-offset;
                unsigned char keep=~(row.mask<<(2*h));
                for(;k<stride;k+=r) bits[k]&=keep;
            }
        }
        for(U k=0;k<stride;k++){
            if(!bits[k])continue;
            for(int h=0;h<3;h++){
                int flag=(bits[k]>>(2*h))&3;
                if(!flag)continue;
                U p=30*(low+k)+values[h];
                if(p<=Y)continue;
                ++out.n[flag];
                U d=(D-1)/p+1;
                U pay=(flag==2?2:1)*(D/T);
                out.sum+=d;
                out.cost+=(d>pay?d-pay:0);
                if(p<T0){
                    U d0=100000000000000000ULL;
                    out.rounded+=(d0+p-1)/p;
                    out.credited+=(d0+p-1)/p-d0/T0;
                }
            }
        }
        stats[chunk]=out;
        #pragma omp critical
        std::cerr<<"stripe "<<chunk<<" complete\n";
    }
    Summary total;
    for(U i=0;i<parts;i++){
        Summary v=stats[i];
        for(int f=1;f<4;f++)total.n[f]+=v.n[f];
        total.sum+=v.sum;total.cost+=v.cost;
        total.rounded+=v.rounded;total.credited+=v.credited;
        if((i+1)*stride*30==T0 || i+1==parts)
            std::cout<<"Through "<<(i+1)*stride*30<<": "<<total.n[1]<<" "
                     <<total.n[2]<<" "<<total.n[3]<<"\n";
    }
    std::cout<<"90-billion comparison: "<<total.rounded<<" "<<total.credited
        <<"\nReciprocal upper numerator "<<total.sum
        <<"\nCount excess numerator "<<total.sum-(total.n[1]+total.n[2]+total.n[3])*(D/T)
        <<"\nWeight excess numerator "<<total.cost<<"\nDenominator "<<D<<"\n";
}

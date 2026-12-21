// g++ -O3 -std=c++17 -fopenmp count_wide.cpp -o count_wide
// OMP_NUM_THREADS=4 ./count_wide
// Integer-only independent sieve of the three residue classes, in chunks.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <algorithm>
using u64=std::uint64_t;
using u32=std::uint32_t;
constexpr u64 Y=100000000, T=90000000000ULL, D=100000000000000000ULL;
constexpr u32 residues[]={17,23,29};
static_assert(T%30==0);
struct Strike {u32 r,root,inv; unsigned char mask;};
static u64 modpow(u64 a,u64 b,u64 r){
    u64 m=1;
    while(b){if(b&1) m=m*a%r; a=a*a%r; b>>=1;}
    return m;
}
int main(){
    std::vector<Strike> rows;
    rows.reserve(12000000);
    std::vector<bool> cross(Y+1);
    u64 npr=0;
    for(u64 r=2;r<=Y;r++){
        if(cross[r]) continue;
        npr++;
        for(u64 i=r*r;i<=Y;i+=r) cross[i]=true;
        if(r<=5 || (r*r>T && r%3!=1 && r%5!=1))continue;
        u64 inv=modpow(30,r-2,r);
        if(30*inv%r!=1)throw std::logic_error("inverse");
        if(r*r<=T)rows.push_back({u32(r),0,u32(inv),0});
        for(u64 j:{3,5}){
            if((r-1)%j)continue;
            u64 z=1;
            for(u64 a=2;z==1;a++) z=modpow(a,(r-1)/j,r);
            if(!z || modpow(z,j,r)!=1)throw std::logic_error("order");
            u64 w=z;
            for(unsigned i=1;i<j;i++){
                rows.push_back({u32(r),u32(w),u32(inv),(unsigned char)(j==3?2:1)});
                w=w*z%r;
            }
        }
    }
    if(npr!=5761455) throw std::logic_error("sieve range");
    constexpr u64 block=150000000;
    constexpr int chunks=((T/30)+block-1)/block;
    u64 count=0,mass=0,excess=0,only3=0,only5=0,both=0;
    #pragma omp parallel for schedule(dynamic) reduction(+:count,mass,excess,only3,only5,both)
    for(int task=0;task<3*chunks;task++){
        const u64 a=residues[task%3], base=(task/3)*block;
        const u64 len=std::min(block,T/30-base);
        std::vector<unsigned char> flags(len,3);
        for(const Strike &row:rows){
            u64 r=row.r, start=((row.root+30*r-a)*row.inv+T/30*r-base)%r;
            for(u64 i=start;i<len;i+=r)flags[i]&=row.mask;
        }
        u64 num=0;
        for(u64 i=0;i<len;i++)if(flags[i]){
            u64 p=30*(base+i)+a;
            if(p<=Y) continue;
            num++;
            only3+=flags[i]==1; only5+=flags[i]==2; both+=flags[i]==3;
            u64 unit=(D+p-1)/p;
            mass+=unit; excess+=unit-D/T;
        }
        count+=num;
        #pragma omp critical
        std::cerr<<"chunk "<<task<<"   count "<<num<<"\n";
    }
    std::cout<<"primes through Y = "<<npr<<"\nsurvivors = "<<count
        <<" (3 only "<<only3<<", 5 only "<<only5<<", both "<<both
        <<")\nreciprocal numerator <= "<<mass<<" / "<<D
        <<"\nexcess numerator <= "<<excess<<" / "<<D<<"\n";
}

// Bound the reciprocal mass of the small ordinary bases by a segmented sieve.
// Build with g++ -O3 -std=c++17 -fopenmp blocks.cpp -o blocks
#include <cstdint>
#include <iostream>
#include <vector>
#include <cassert>
#include <algorithm>
#include <array>
using u64 = std::uint64_t;
using u32 = std::uint32_t;
constexpr u64 Lo = 100000000ULL, Hi = 1200000000000ULL, Scale = 1000000000000000ULL;
constexpr u32 Bound=10000000, Block=1U<<22;
u64 power(u64 a,u64 k,u64 p){
    u64 r=1;
    for(; k; k>>=1,a=a*a%p) if(k&1) r=r*a%p;
    return r;
}
struct Mark{u32 p,i;};
struct Result{u64 count=0,weight=0;};
using Positions=std::vector<Mark>;
Positions roots(u32 d){
    std::vector<bool> comp(Bound+1);
    for(u32 p=2;p*p<=Bound;p++) if(!comp[p])
        for(u32 k=p*p;k<=Bound;k+=p) comp[k]=true;
    Positions list;
    for(u32 p=7;p<=Bound;p++) if(!comp[p]){
        list.push_back({p,0});
        if(p%d!=1) continue;
        u64 g=1;
        for(u64 a=2;g==1 && a<p;a++) g=power(a,(p-1)/d,p);
        assert(g>1 && power(g,d,p)==1);
        for(u32 j=1;j<d;j++)list.push_back({p,u32(power(g,j,p))});
    }
    return list;
}
Result scan(u32 r,const Positions &list){
    Positions queue;
    queue.reserve(list.size());
    const u64 begin=(Lo-r+29)/30, end=(Hi-r+29)/30;
    u32 last=0,inv=0;
    for(auto [p,a]:list){
        if(last!=p){inv=power(30,p-2,p);last=p;}
        u64 j=((u64(a)+p-r%p)*inv+p-begin%p)%p;
        queue.push_back({p,u32(j)});
    }
    Result ret;
    std::vector<u64> marks(Block/64);
    for(u64 first=begin;first<end;first+=Block){
        const u32 len=std::min<u64>(Block,end-first);
        std::fill(marks.begin(),marks.end(),0);
        for(Mark &m:queue){
            u32 i=m.i;
            for(;i<len;i+=m.p) marks[i/64]|=u64(1)<<(i%64);
            m.i=i-len;
        }
        for(u32 j=0;j<(len+63)/64;j++){
            u64 left=~marks[j];
            while(left){
                u32 i=j*64+__builtin_ctzll(left);
                left&=left-1;
                if(i>=len)break;
                u64 x=30*(first+i)+r;
                assert(x>=Lo && x<Hi);
                ++ret.count;
                ret.weight+=(Scale+x-1)/x;
            }
        }
    }
    return ret;
}
int main(){
    const auto A=roots(3),B=roots(5);
    constexpr u32 rs[]={11,17,23,29,7,13,17,19,23,29};
    std::array<Result,10> ans;
    #pragma omp parallel for schedule(dynamic) num_threads(5)
    for(int j=0;j<10;j++) ans[j]=scan(rs[j],j<4?A:B);
    u64 sum=0;
    for(int j=0;j<10;j++){
        sum+=ans[j].weight;
        std::cout<<"d="<<(j<4?3:5)<<" r="<<rs[j]<<" count="<<ans[j].count<<" upper="<<ans[j].weight<<std::endl;
    }
    std::cout<<"Sum of upper numerators over "<<Scale<<" = "<<sum<<std::endl;
}

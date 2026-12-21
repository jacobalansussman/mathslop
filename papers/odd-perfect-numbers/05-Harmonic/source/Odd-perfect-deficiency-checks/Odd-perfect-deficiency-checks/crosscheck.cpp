// Independent segmented count. Compile as C++17 or newer.
#include <vector>
#include <cassert>
#include <iostream>
#include <algorithm>
#include <numeric>
using namespace std;
using Z=long long;
constexpr Z Y=10000000000LL, D=1000000000000LL;
Z f(Z p){return p*p+p+1;}
int main(){
    vector<bool> prime(1000001,true);
    vector<pair<int,int>> roots;
    vector<int> small;
    for(int q=2;q<=1000000;q++){
        if(!prime[q])continue;
        for(int k=q*2;k<=1000000;k+=q)prime[k]=false;
        if(q<=100000)roots.emplace_back(q,0);
        if(q%3==1){
            int r=1;
            while(f(r)%q)++r;
            roots.emplace_back(q,r);
            roots.emplace_back(q,q-1-r);
            if(q<1000)small.push_back(q);
        }
    }
    Z counts[2]={}, sums[2]={};
    constexpr Z width=20000000;
    vector<unsigned char> good(width);
    for(Z low=1;low<=Y;low+=width){
        fill(good.begin(),good.end(),1);
        for(auto [q,r]:roots){
            Z pos=(r-low%q+q)%q;
            if(r==0 && low+pos==q)pos+=q;
            for(;pos<width;pos+=q)good[pos]=0;
        }
        for(Z j=0;j<width;j++){
            if(!good[j])continue;
            Z p=low+j;
            if(p<=1000)continue;
            if(p<=1000000){
                if(p%3==1)continue;
                bool reject=false;
                for(auto q:small)if(f(f(p)%q)%q==0){reject=true;break;}
                if(reject)continue;
            }
            int slot=(p%3==2);
            counts[slot]++;
            sums[slot]+=(D+p-2)/(p-1);
        }
    }
    for(int j: {0,1})cout<<counts[j]<<" "<<sums[j]<<endl;
    assert(counts[0]==28195323 && counts[1]==28167921);
    assert(sums[0]==30953035807 && sums[1]==49060845144);
}

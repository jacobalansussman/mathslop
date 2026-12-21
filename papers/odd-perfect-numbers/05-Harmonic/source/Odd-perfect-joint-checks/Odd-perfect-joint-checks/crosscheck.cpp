// Optional independent finite checks. Compile as C++17 or newer.
#include <cassert>
#include <iostream>
#include <vector>
#include <fstream>
#include <algorithm>
using namespace std;
using Z=long long;
constexpr Z Y=10000000000LL,D=1000000000000LL;
Z f(Z p){return p*p+p+1;}
void cells(){
    ifstream input("charges.txt");
    const int n=240,h=12*n;
    int w[2][h];
    for(int i=0;i<h;i++){input>>w[0][i]>>w[1][i];assert(input);}
    for(int d=0;d<2;d++)for(int i=0;i<h;i++){
        assert(33000<=w[d][i] && w[d][i]<=167000);
        for(int j=0;j<h;j++){
            const int m=(d?1:3)*n*n;
            if(i*j<m && (i+1)*(j+1)>=m)
                assert(Z(i)*w[d][i]+Z(j)*w[d][j]>=Z(d?190000:390000)*n);
            for(int e=0;e<2;e++){
                if(w[d][i]+w[e][j]<=200000)continue;
                if((i+j+1)%n==0){
                    int k=(i+j+1)/n;
                    assert(k%2==0 || (k-d-e-3)%3!=0);
                }
                if(j>i && (j-i)%n==0){
                    int k=(j-i)/n;
                    assert(k%2==1 || (k-e+d)%3!=0);
                }
            }
        }
    }
    cout<<"All pairs of cells passed."<<endl;
}
int main(){
    cells();
    vector<bool> prime(1000001,true);
    vector<pair<int,int>> roots;
    vector<int> small;
    for(int q=2;q<=1000000;q++){
        if(!prime[q])continue;
        for(int k=q*2;k<=1000000;k+=q)prime[k]=false;
        if(q<=3)continue;
        if(q<=100000)roots.emplace_back(q,0);
        if(q%3==1){
            int r=1;
            while(f(r)%q)++r;
            roots.emplace_back(q,r);
            roots.emplace_back(q,q-1-r);
            if(q<1000)small.push_back(q);
        }
    }
    constexpr Z width=3000000;
    vector<unsigned char> good(width);
    for(Z phase: {1,5}){
        Z count=0,sum=0;
        for(Z low=phase;low<=Y;low+=6*width){
            fill(good.begin(),good.end(),1);
            for(auto [q,r]:roots){
                Z pos=(r-low%q+q)%q;
                while(pos%6!=0)pos+=q;
                pos/=6;
                if(r==0 && low+6*pos==q)pos+=q;
                for(;pos<width;pos+=q)good[pos]=0;
            }
            for(Z j=0;j<width;j++){
                if(!good[j])continue;
                Z p=low+6*j;
                if(p>Y || p<=(phase==1?1000000:1000))continue;
                bool reject=false;
                for(auto q:small){
                    Z x=f(p%q)%q;
                    // Test q | x*x + d*x + d*d directly.
                    Z d=phase==1?3:1;
                    if((x*x+d*x+d*d)%q==0){reject=true;break;}
                }
                if(reject)continue;
                count++;sum+=(D+p-2)/(p-1);
            }
        }
        cout<<phase<<" "<<count<<" "<<sum<<endl;
        assert(count==(phase==1?8786484:9894068));
        assert(sum==(phase==1?9661820285LL:28806591662LL));
    }
}

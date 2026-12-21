#include <vector>
#include <cstdint>
#include <iostream>
using u=uint64_t;
struct Digit {u a,b;};
inline Digit mul(Digit x,Digit y,u p){
    u t=x.a*y.a;
    return {t%p, (t/p+x.a*y.b+x.b*y.a)%p};
}
int main(){
    const int B=1000000; std::vector<int>P;
    for(int i=3;i<=B;i+=2){
        bool ok=true;
        for(int d:P){if(d*d>i)break;if(i%d==0){ok=false;break;}}
        if(ok)P.push_back(i);
    }
    std::vector<std::vector<int>>R(P.size());
    #pragma omp parallel for schedule(dynamic,8)
    for(int i=0;i<(int)P.size();i++){
        unsigned p=P[i]; int bits=31-__builtin_clz(p-1);
        for(unsigned q:P){
            if(q==p)continue;
            Digit w{q%p,q/p%p},z=w;
            for(int b=bits-1;b>=0;--b){
                z=mul(z,z,p);
                if(((p-1)>>b)&1) z=mul(z,w,p);
            }
            if(z.a==1 && !z.b) R[i].push_back(q);
        }
    }
    for(int i=0;i<(int)P.size();i++) for(int q:R[i]) std::cout<<P[i]<<' '<<q<<'\n';
}

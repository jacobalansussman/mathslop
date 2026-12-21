#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <utility>
#include <cstdlib>
using u64=uint64_t;
using wide=__uint128_t;
u64 pw(u64 x, int e, u64 m) {
    u64 y=1;
    while(e>0){if(e&1)y=wide(y)*x%m;e>>=1;if(e)x=wide(x)*x%m;}
    return y;
}
int main(int argc,char**argv){
    int B=argc>1?atoi(argv[1]):1000000;
    if (B<3 || B>10000000) return 1;
    std::vector<bool> composite(B+1);
    std::vector<int> primes;
    for(int i=2;i<=B;++i)if(!composite[i]){
        if(i>2)primes.push_back(i);
        if(i<=B/i)for(int j=i*i;j<=B;j+=i)composite[j]=true;
    }
    int n=primes.size();
    std::vector<std::vector<int>> out(n);
    #pragma omp parallel for schedule(dynamic,8)
    for(int i=0;i<n;++i){
        int p=primes[i]; u64 m=u64(p)*p;
        for(int q:primes) if(p!=q && pw(q,p-1,m)==1) out[i].push_back(q);
    }
    u64 count=0;
    for(int i=0;i<n;++i)for(int q:out[i]){std::cout<<primes[i]<<' '<<q<<'\n';++count;}
    std::cerr<<"base bound "<<B<<", odd primes "<<n<<", ordered distinct pairs "<<u64(n)*(n-1)<<", lifts "<<count<<"\n";
}

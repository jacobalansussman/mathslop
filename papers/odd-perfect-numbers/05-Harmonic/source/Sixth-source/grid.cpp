#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr int D=128,T0=16,T1=64, N=8886110,first=D*T0, last=D*T1;
constexpr I unit=100000000000000LL, big=10000000000000000LL;
constexpr I ceildiv(W a,W b){return I((a+b-1)/b);}
struct Interval{I lo,hi;};
I lowerLogMantissa(I a,I b){
    const I z=W(big)*(a-b)/(a+b);
    const I zz=W(z)*z/big;
    I sum=0,y=z;
    for(int j=0;j<20;++j){sum+=y/(2*j+1); y=W(y)*zz/big;}
    return 2*sum;
}
Interval logBounds(int a){
    static const I l2=lowerLogMantissa(2,1);
    int e=31-__builtin_clz(unsigned(a));
    I logLo=e*l2+lowerLogMantissa(a,I(1)<<e);
    return {logLo,logLo+(e+1)*500};
}
int lowbin(I x){return W(x)*D/big;}
int highbin(I x){return ceildiv(W(x)*D,big);}
struct Term{I pLo,pHi,nLo,nHi;};
void verify(int m,I C,I betaScaled){
    vector<Interval> f(N+1,{big,big}),grid(last+2);
    vector<I> lbin(first+1),ubin(first+1);
    vector<Term> kernels(last+2);
    vector<bool> sieve(N+1);
    I Mlo=0, Mworst=0;
    assert(logBounds(N).hi<16*big && logBounds(N+1).lo>16*big);
    for(int p=2;p<=N;++p)if(!sieve[p]){
        int r=p<=5?0:(m-1)*(p%m==1);
        for(int i=p;i<=N;i+=p){
            sieve[i]=true;
            f[i]={f[i].lo*r/(p-1-r),ceildiv(W(f[i].hi)*r,p-1-r)};
        }
        if(p<=N/p)for(int i=p*p;i<=N;i+=p*p) f[i]={0,0};
        if(!r)continue;
        Interval lp=logBounds(p);
        Mworst=max(Mworst,lp.hi-Mlo);
        Mlo+=lp.lo*r/(p-1);
        I floorWeight=lp.lo,ceilWeight=lp.hi;
        for(int k=1;k*lp.lo<=T1*big;k++){
            int i=lowbin(k*lp.lo),j=highbin(k*lp.hi);
            assert(i>0 && j<=last+1);
            floorWeight=floorWeight*r/(p-1-r);
            ceilWeight=ceildiv(W(ceilWeight)*r,p-1-r);
            if(k%2){
                kernels[j].pLo+=floorWeight;
                kernels[i].pHi+=ceilWeight;
            }else{
                kernels[j].nLo+=floorWeight;
                kernels[i].nHi+=ceilWeight;
            }
        }
    }
    Mworst=max(Mworst,T0*big-Mlo);
    assert(Mworst<=betaScaled*(big/1000));
    for(int i=1;i<=N;i++)if(f[i].hi){
        Interval x=logBounds(i);
        int j=i==1?0:highbin(x.hi);
        lbin[j]+=f[i].lo;
        int k=highbin(x.lo);
        ubin[k]+=f[i].hi;
    }
    I sLo=0,sHi=0;
    W iLo=0,iHi=0;
    for(int n=0;n<=first;n++){
        sLo+=lbin[n];sHi+=ubin[n];
        grid[n]={sLo/(big/unit),ceildiv(sHi,big/unit)};
        iLo+=grid[n].lo;
        if(n)iHi+=grid[n].hi;
    }
    vector<W> sumLo(last+1),sumHi(last+1);
    for(int i=1;i<=first;i++){
        sumLo[i]=sumLo[i-1]+grid[i-1].lo;
        sumHi[i]=sumHi[i-1]+grid[i].hi;
    }
    vector<int> idx;
    for(int i=1;i<=last;++i)if(kernels[i].pHi||kernels[i].nHi||kernels[i].pLo||kernels[i].nLo)idx.push_back(i);
    constexpr I tailerr=big/50;
    for(int n=first+1;n<=last;n++){
        W low=0,high=0;
        for(int i:idx){
           if(i>n)break;
           auto s=grid[n-i];auto w=kernels[i];
           low+=W(s.lo)*w.pLo-W(s.hi)*w.nHi;
           high+=W(s.hi)*w.pHi-W(s.lo)*w.nLo;
        }
        low-=W(tailerr)*grid[n-first].hi;
        high+=W(tailerr)*grid[n-first].hi;
        low=D*low+big*(iLo+sumLo[n-first]);
        high=D*high+big*(iHi+sumHi[n-first]);
        assert(low>0 && high>0);
        assert(low < W(30)*unit*big*n && high < W(30)*unit*big*(n-1));
        grid[n]={I(low/(W(big)*n)),ceildiv(high,W(big)*(n-1))};
        grid[n].lo=max(grid[n].lo,grid[n-1].lo);
        assert(grid[n].lo<=grid[n].hi && grid[n].hi<1000*unit);
        iLo+=grid[n].lo;iHi+=grid[n].hi;
        sumLo[n]=sumLo[n-1]+grid[n-1].lo;
        sumHi[n]=sumHi[n-1]+grid[n].hi;
    }


    I Imin=0; I Asc[3]={0,0,0};
    I Glow[3]={10000,10000,10000};
    for(int n=0;n<last;n++){
      if(n>=4*D+121){
          int k=n<7*D ? 0:n<16*D ? 1:2;
          I val=ceildiv(W(grid[n+1].hi-Imin)*1000,unit);
          Asc[k]=max(Asc[k],val);
          I g=I((W(grid[n].lo)*D*1000000-W(n+1)*C*1000*unit)/(W(C)*D*unit));
          Glow[k]=min(Glow[k],g);
      }
      Imin=I((W(Imin)*D+grid[n].lo)/(D+1));
    }
    I I64=I(sumLo[last]*1000/(D*W(unit)));
    I T=64000+betaScaled+20;
    printf("m=%d I64x1000=%lld, tail=%d\n",m,(long long)I64,int(W(2)*I64*1000000*9998>=W(C)*T*T*10000));
    assert(W(2)*I64*1000000*9998>=W(C)*T*T*10000);
    for(int k=0;k<3;k++){
      const int shifts[2][3]={{2133,2215,2265},{2139,2454,2519}};
      const int moments[2][3]={{374,339,410},{353,322,372}};
      assert(Glow[k]>=shifts[m==5][k]);
      assert(Asc[k]<=moments[m==5][k]);
      assert(Asc[k]<= (m==3 ? 410 : 375));
    }
    for(int k=0;k<3;k++) printf(" k=%d A per 1000=%lld G extra/1000=%lld\n",k,(long long)Asc[k],(long long)Glow[k]);
}
int main(){
    verify(3,327,2198); verify(5,290,2475);
}

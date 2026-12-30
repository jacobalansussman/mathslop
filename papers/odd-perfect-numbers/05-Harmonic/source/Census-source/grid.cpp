#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr int D=512,T0=16,T1=96, N=8886110,first=D*T0, last=D*T1;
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
void verify(int m,I C,I c,I betaScaled){
    vector<Interval> f(N+1,{big,big}),grid(last+2);
    vector<I> lbin(first+1),ubin(first+1);
    vector<Term> kernels(last+2);
    vector<bool> sieve(N+1);
    I Mlo=0, Mworst=0;
    assert(logBounds(N).hi<16*big && logBounds(N+1).lo>16*big);
    for(int p=2;p<=N;++p)if(!sieve[p]){
        int r=p<=5?0:1+(m-1)*(p%m==1);
        for(int i=p;i<=N;i+=p){
            sieve[i]=true;
            f[i]={f[i].lo*r/(p-r),ceildiv(W(f[i].hi)*r,p-r)};
        }
        if(p<=N/p)for(int i=p*p;i<=N;i+=p*p) f[i]={0,0};
        if(!r)continue;
        Interval lp=logBounds(p);
        Mworst=max(Mworst,2*lp.hi-Mlo);
        Mlo+=lp.lo*r/p;
        I floorWeight=lp.lo,ceilWeight=lp.hi;
        for(int k=1;k*lp.lo<=T1*big;k++){
            int i=lowbin(k*lp.lo),j=highbin(k*lp.hi);
            assert(i>0 && j<=last+1);
            floorWeight=floorWeight*r/(p-r);
            ceilWeight=ceildiv(W(ceilWeight)*r,p-r);
            if(k%2){
                kernels[j].pLo+=floorWeight;
                kernels[i].pHi+=ceilWeight;
            }else{
                kernels[j].nLo+=floorWeight;
                kernels[i].nHi+=ceilWeight;
            }
        }
    }
    Mworst=max(Mworst,2*T0*big-Mlo);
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
        low=D*low+big*(iLo+2*sumLo[n-first]);
        high=D*high+big*(iHi+2*sumHi[n-first]);
        assert(low>0 && high>0);
        grid[n]={I(low/(W(big)*n)),ceildiv(high,W(big)*(n-1))};
        grid[n].lo=max(grid[n].lo,grid[n-1].lo);
        assert(grid[n].lo<=grid[n].hi && grid[n].hi<1000*unit);
        iLo+=grid[n].lo;iHi+=grid[n].hi;
        sumLo[n]=sumLo[n-1]+grid[n-1].lo;
        sumHi[n]=sumHi[n-1]+grid[n].hi;
    }
    I B=betaScaled+20;
    bool ok=true;
    double cMin=50.;
    int at=0;
    // Upper bound for the losses at small sieve moduli.
    for(int i=0;i<14*D;++i){
        W u=i+6*D;
        int K=m==3?22:24;
        assert(W(K)*D*D*grid[i+1].hi<=u*u*unit);
    }
    for(int n=lowbin(logBounds(50000).lo);n<last;++n){
        W val=1000LL*(n+1)+c*D;
        if(W(2)*C*1000*D*D*grid[n].lo < W(unit)*val*val)ok=false;
        double s=sqrt(2.*C/1000.*double(grid[n].lo)/unit)-double(n+1)/D;
        if(s<cMin)cMin=s,at=n;
    }
    I integ=I(sumLo[last]*1000000/(D*W(unit)));
    W Tb=I(T1)*1000+B;
    bool tail=(W(6)*C*integ*9998>=Tb*Tb*Tb*10000);
    printf("m=%d worstM %.10f M16 %.10f C=%.3f c=%.3f min=%.9f at %.3f grid %d\n",m,double(Mworst)/big,double(Mlo)/big,C/1000.,c/1000.,cMin,double(at)/D,ok);
    for(int n:{16,24,40,60,80,96}){
      printf(" %d %.7f..%.7f\n",n,double(grid[D*n].lo)/unit,double(grid[D*n].hi)/unit);
    }
    printf(" int=%.6f Ctail=%.9f B=%g tail=%d\n",integ/1.e6,pow(T1+B/1000.,3)/(6*integ/1.e6*.9998),B/1000.,tail);
    assert(ok && tail);
}
int main(){
   verify(3,11480,4450,4743);
   verify(5,12940,4620,4931);
}

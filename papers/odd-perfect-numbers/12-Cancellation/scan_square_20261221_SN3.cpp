// SN3. GNU C++17, assertions on. Positive integer arithmetic.
// g++ -O3 -fopenmp -std=c++17 scan_square_20261221_SN3.cpp -o scan_sn3
// ./scan_sn3 1000000000
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using u=uint64_t;
using big=__uint128_t;
#ifdef NDEBUG
#error "Assertions are required."
#endif
bool square(u a) {
    u lo=0,hi=a+1;
    while(hi-lo>1){u m=(hi+lo)/2; if(m*m<=a)lo=m;else hi=m;}
    return lo*lo==a;
}
int main(int argc,char**argv){
    const u L=argc==2?stoull(argv[1]):250000;
    if (L<15 || L>1000000000) return 2;
    // Odd SPF only. A zero odd entry above 1 denotes a prime.
    const u bound=2*L+1;
    vector<uint16_t> spf(bound/2+1);
    vector<unsigned> primes;
    for(u i=3;i<=bound;i+=2) if(!spf[i/2]){
        primes.push_back(i);
        for(u j=i*i;j<=bound;j+=2*i)if(!spf[j/2])spf[j/2]=i;
    }
    u count=0,def=0,pruned=0,kernels=0,qtests=0,tests=0,small=0,bad=0,basefail=0;
    #pragma omp parallel for schedule(dynamic,4096) reduction(+:count,def,pruned,kernels,qtests,tests,small,bad,basefail)
    for(u t=15;t<=L;t+=2) {
        if(!spf[t/2])continue;
        const u s=t*t;
        u w=t,b=s,rows[10],n=0,S=1;
        while(w>1) {
            u p=spf[w/2]?spf[w/2]:w, x=1;
            do {w/=p; x*=p;}while(w%p==0);
            u y=x*x;
            b=min(b,y);
            // 1+p+...+y = y+(y-1)/(p-1) avoids overflow.
            assert(n<10);
            rows[n]=y+(y-1)/(p-1);
            S*=rows[n++];
        }
        if(n<2)continue;
        count++;
        if(S>=2*s)continue;
        def++;
        const u G=gcd(s,S), B=S/G, C=s/G;
        assert(b<=t && B>C && B<2*C);
        if(B<b) {
            basefail++;
            #pragma omp critical
            cout<<"uncertified base "<<t<<" "<<B<<" "<<b<<endl;
            continue;
        }
        // Choose a divisor Y of B with Y>=b. Every successful Q must
        // divide Y, since otherwise Y divides A. Use small rows last
        // during cancellation, then first when building Y.
        sort(rows,rows+n);
        u debt=G;
        for(u i=n;i>0;){--i; u f=gcd(rows[i],debt);rows[i]/=f;debt/=f;}
        assert(debt==1);
        u Y=1;
        for(u i=0;i<n&&Y<b;i++)Y*=rows[i];
        assert(Y>=b && B%Y==0);
        // All parts of B coprime to Y stay in A even for higher alpha.
        u outside=B/Y;
        while(outside>=b){u f=gcd(outside,Y);if(f==1)break;outside/=f;}
        if(outside>=b){pruned++;continue;}
        auto inspect=[&](u q){
            if(q%4!=1||t%q==0)return;
            u R=B;
            while(R%q==0)R/=q;
            if(R>=b)return;
            qtests++;
            // Minimal square multiple of R. No rejection uses this test.
            u res=R,F=1;
            for(u p:primes){
                if(p*p>res)break;
                if(res%p)continue;
                bool odd=false;
                do {res/=p;odd=!odd;}while(res%p==0);
                if(odd)F*=p;
            }
            F*=res;
            kernels+=R*F<b;
            const u qp=B/R;
            const big lim=big(2)*b*qp;
            big W=q;
            for(;;){
                if(W>=lim)break;
                tests++;
                u g=W<qp?u(W):qp;
                u U=B/g; // U divides A
                if(U<b){
                    big H=(W+(W-1)/(q-1))/2;
                    u d=gcd(u(H%C),C);
                    big V=H/d;
                    if(V<b && U*u(V)<b) {
                        u A=U*u(V);
                        // Reduced D = (C/d)*(W/g). Compare without multiplying.
                        u c=C/d; big rem=W/g;
                        if(rem>A/c){
                            assert(rem<=big(2)*A/c);
                            u D=c*u(rem);
                            assert(A<D&&D<2*A&&gcd(A,D)==1);
                            small++;bad+=square(A);
                            if(square(A))assert(R*F<b);
                            #pragma omp critical
                            cout<<"t "<<t<<" q "<<q<<" q^alpha "<<u(W)<<" A "<<A<<" D "<<D<<" b "<<b<<" square "<<square(A)<<endl;
                            // The scan reports W in 64 bits. Ensure the cast is exact.
                            assert(W==u(W));
                        }
                    }
                }
                // Only when the next exponent might be admissible.
                for(int i=0;i<4&&W<lim;i++)W=W>(lim-1)/q ? lim : W*q;
            }
        };
        // Y<2L^2. Trial divisors through 2L suffice.
        u z=Y;
        for(u p:primes){
            if(p*p>z)break;
            if(z%p==0){inspect(p); do{z/=p;}while(z%p==0);}
        }
        if(z>1)inspect(z);
    }
    cout<<"t_limit "<<L<<" regular "<<count<<" deficient "<<def<<" B_below_b "<<basefail<<'\n';
    cout<<"coprime_prunes "<<pruned<<" q_tests "<<qtests<<" square_filter_survivors "<<kernels<<" exponent_tests "<<tests<<'\n';
    cout<<"below_b "<<small<<" square_below_b "<<bad<<endl;
    return basefail||bad;
}

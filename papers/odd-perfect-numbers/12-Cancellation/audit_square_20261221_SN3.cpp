// SN3 independent implementation. GNU C++17 and GMP C++.
// g++ -std=c++17 -O3 -fopenmp audit_square_20261221_SN3.cpp -lgmpxx -lgmp -o audit_sn3
// ./audit_sn3 1000000000
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <cassert>
#include <numeric>
#include <algorithm>
using namespace std;
using U=unsigned long;
using V=__uint128_t;
static_assert(sizeof(U)==8);
#ifdef NDEBUG
#error assertions required
#endif
int main(int argc,char**argv){
    U n=argc==2?stoul(argv[1]):250000;
    assert(n>=15&&n<=1000000000);
    // Factor odd t by the largest marking prime at most sqrt(n).
    vector<unsigned short> marks((n+1)/2);
    vector<U> trial;
    for(U p=3;p*p<=2*n+1;p+=2)if(!marks[p>>1]){
        trial.push_back(p);
        for(U i=p*p;i<=n;i+=2*p)marks[i>>1]=p;
    }
    U regular=0,deficient=0,basefail=0,tests=0,small=0,hits=0;
    #pragma omp parallel for schedule(dynamic,32768) reduction(+:regular,deficient,basefail,tests,small,hits)
    for(U t=15;t<=n;t+=2){
        if(!marks[t>>1])continue;
        U rem=t, b=t*t, S=1, factor[10], count=0;
        while(rem!=1){
            U p=marks[rem>>1]?marks[rem>>1]:rem;
            U x=1,v=1;
            do {rem/=p; x*=p*p; v=v*p*p+p+1;}while(rem%p==0);
            assert(count<10);
            factor[count++]=v;
            b=min(b,x);
            S*=v;
        }
        if(count<2)continue;
        regular++;
        U s=t*t;
        if(S>=2*s)continue;
        deficient++;
        U B=S/gcd(S,s);
        if(B<b){basefail++;continue;}
        // Intersect prime choices of two disjoint divisors when possible.
        U Y=1, left=B;
        for(U i=0;Y<b&&i<count;i++){
            U f=gcd(left,factor[i]);
            left/=f; Y*=f;
        }
        assert(Y>=b && Y*left==B);
        if(left>=b)Y=gcd(Y,left);
        if(Y==1)continue;
        auto check_q=[&](U q){
            if(q%4!=1 || s%q==0)return;
            U co=B;
            while(co%q==0)co/=q;
            if(co>=b)return;
            tests++;
            // Compute actual divisor sums in GMP from scratch. No use of the
            // projected A formula or the square filter from the main checker.
            mpz_class w=q, h=q+1, cap=mpz_class(B/co)*2*b;
            while(w<cap){
                mpz_class m=w*s,z=h*S,g;
                mpz_gcd(g.get_mpz_t(),m.get_mpz_t(),z.get_mpz_t());
                if(z<2*m && z<2*b*g){
                    mpz_class A=z/(2*g),D=m/g;
                    assert(z==A*g*2);
                    small++;hits+=mpz_perfect_square_p(A.get_mpz_t())!=0;
                    #pragma omp critical
                    cout<<"audit small t "<<t<<" q "<<q<<" power "<<w<<" A "<<A<<" D "<<D<<" b "<<b<<endl;
                }
                for(int j=0;j<4;j++){w*=q;h+=w;}
            }
        };
        // Divide Y by small primes, then by all odd integers if necessary.
        for(U r:trial){
            if(r*r>Y)break;
            if(Y%r==0){check_q(r);do{Y/=r;}while(Y%r==0);}
        }
        for(U r=trial.back()+2;r*r<=Y;r+=2)if(Y%r==0){
            check_q(r);do{Y/=r;}while(Y%r==0);
        }
        if(Y>1)check_q(Y);
    }
    cout<<"audit t_limit "<<n<<" regular "<<regular<<" deficient "<<deficient
        <<" B_below_b "<<basefail<<" q_tests "<<tests<<" below_b "<<small
        <<" square_below_b "<<hits<<endl;
    return basefail||hits;
}

// Exhaustive finite check for the seven y-columns. C++17, OpenMP, GMP.
// g++ -std=c++17 -O3 -fopenmp columns.cpp -lgmpxx -lgmp -o columns
// ./columns [Q]   If Q is omitted all seven rows run.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>
#include <omp.h>

using Z = mpz_class;
constexpr std::array<int,7> cases{6361,271177,287257,318841,747673,949513,978217};

static void require(bool b, const char* reason) {
    if (!b) throw std::runtime_error(reason);
}
static bool prime(int n) {
    if (n<2) return false;
    for (int i=2; i<=n/i; ++i) if (n%i==0) return false;
    return true;
}
static Z ipow(unsigned a, unsigned n) {
    Z r;
    mpz_ui_pow_ui(r.get_mpz_t(),a,n);
    return r;
}
static Z power(const Z& a, unsigned n, const Z& m) {
    Z r;
    mpz_powm_ui(r.get_mpz_t(),a.get_mpz_t(),n,m.get_mpz_t());
    return r;
}
static int order(int a,int p) {
    std::int64_t r=1;
    for (int i=1; i<p; ++i) {
        r=(r*a)%p;
        if (r==1) return i;
    }
    throw std::logic_error("nonunit");
}

// Lift a nonidentity ell-th root from modulo y to modulo y^bound.
// If a^ell = 1 + e and y^k | e then a*(1-e/ell) is correct mod y^(2k).
static Z generator(int y,int ell,int bound) {
    Z a=1;
    for(int b=2; a==1 && b<y; ++b) a=power(b,(y-1)/ell,y);
    require(a!=1 && power(a,ell,y)==1,"base root");
    for(int k=1; k<bound; k*=2) {
        const Z m=ipow(y,std::min(2*k,bound));
        Z e=power(a,ell,m)-1;
        // Division by ell modulo m. Here m = 1 mod ell.
        e+=((ell-mpz_fdiv_ui(e.get_mpz_t(),ell))%ell)*m;
        require(e%ell==0,"division");
        a=a*(m+1-e/ell)%m;
    }
    require(a>0 && a%y!=1 && power(a,ell,ipow(y,bound))==1,"lift");
    return a;
}

struct Column {
    int y, M, bound;
    Z mod, R;
    std::vector<Z> blocks;
    explicit Column(int Q) : y((Q+1)/2), M(order(y,Q)), bound(M-2), mod(ipow(y,bound)) {
        require(prime(Q) && Q%4==1 && prime(y) && prime(M) && M>=5,"input");
        require((y-1)%(2*M)==0 && order(M,y)%2==0,"one-way target");
        const Z S=(ipow(y,M)-1)/(y-1);
        const Z den=Z(Q)*M;
        require(S%den==0,"cofactor divisibility");
        R=S/den;
        require(R%M!=0 && R%Q!=0 && R>1 && R<mod,"cofactor size or multiplicity");
        // y^3 fits in one unsigned long on a 64-bit Linux build.
        require(sizeof(unsigned long)>=8 && ipow(y,3).fits_ulong_p(),"word size");
        for (int n=3; n<bound; n*=2) blocks.push_back(ipow(y,n));
    }

    // Write the digits at indices [offset,offset+n), least significant first.
    // For n>3 split at the largest length 3*2^j strictly below n.
    void digits(const Z& x,int n,int j,int* out) const {
        if (n<=3) {
            unsigned long u=x.get_ui();
            for(int i=0;i<n;++i) {out[i]=u%y; u/=y;}
            return;
        }
        while ((3<<j)>=n) --j;
        int split=3<<j;
        Z q,r;
        mpz_tdiv_qr(q.get_mpz_t(),r.get_mpz_t(),x.get_mpz_t(),blocks[j].get_mpz_t());
        digits(r,split,j-1,out);
        digits(q,n-split,j-1,out+split);
    }

    void verify(int ell) const {
        const Z a=generator(y,ell,bound);
        // Exactly ell-1 distinct nonidentity reductions modulo y guarantee
        // that every lift at every lower precision is represented once.
        std::set<int> seen;
        std::int64_t z=1;
        const long c=mpz_fdiv_ui(a.get_mpz_t(),y);
        for (int i=1;i<ell;++i) {
            z=z*c%y;
            require(z!=1 && seen.insert((int)z).second,"repeated reduction");
        }
        long long pairs=0, congruent=0, hits=0;
        #pragma omp parallel reduction(+:pairs,congruent,hits)
        {
            int threads=omp_get_num_threads(), id=omp_get_thread_num();
            int begin=1+(ell-1)*id/threads, end=1+(ell-1)*(id+1)/threads;
            std::vector<int> v(bound);
            Z root=power(a,begin,mod);
            for(int i=begin;i<end;++i) {
                digits(root,bound,(int)blocks.size()-1,v.data());
                int residue=0;
                for(int h=1;h<=bound;++h) {
                    ++pairs;
                    residue=(residue+v[h-1])%(2*M); // y = 1 mod 2M
                    if (residue!=1) continue;
                    ++congruent;
                    const Z p=root%ipow(y,h);
                    require(p>1 && p%(2*M)==1,"prefix");
                    if (R%p==0) {
                        ++hits;
                        #pragma omp critical
                        std::cerr<<"Divisor at y="<<y<<" ell="<<ell<<" i="<<i<<" h="<<h<<"\n";
                    }
                }
                if(i+1<end) root=root*a%mod;
            }
        }
        require(pairs==(long long)bound*(ell-1),"incomplete search");
        std::cout<<2*y-1<<" "<<y<<" "<<M<<" "<<ell<<" "<<pairs<<" "<<congruent<<" "<<hits<<std::endl;
        require(hits==0,"unresolved divisor");
    }
};

int main(int argc,char** argv) {
    require(argc<=2,"usage: ./columns [Q]");
    int done=0;
    std::cout<<"Q y M ell prefixes congruent divisors"<<std::endl;
    for (int Q:cases) {
        if (argc==2 && std::stoi(argv[1])!=Q) continue;
        const Column col(Q);
        for(int ell=3;ell<col.y;ell+=2)
            if((col.y-1)%ell==0 && prime(ell)) col.verify(ell);
        ++done;
    }
    require(done>0,"unknown Q");
    std::cout<<"Exhausted "<<done<<" input(s)."<<std::endl;
}

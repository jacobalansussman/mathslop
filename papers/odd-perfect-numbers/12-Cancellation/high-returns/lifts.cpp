// Certified finite sieve for small representatives, limited to the seven M.
// Compile: g++ -std=c++17 -O3 -fopenmp lifts.cpp -lgmpxx -lgmp -o lifts
// Usage: ./lifts [cap]. The published cap is 256. No primality oracle is used.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>

using Z = mpz_class;

static void require(bool ok, const char* reason) {
    if (!ok) throw std::runtime_error(reason);
}
static Z power(const Z& a, const Z& n, const Z& modulus) {
    Z r;
    mpz_powm(r.get_mpz_t(), a.get_mpz_t(), n.get_mpz_t(), modulus.get_mpz_t());
    return r;
}
static Z common(const Z& a, const Z& b) {
    Z d;
    mpz_gcd(d.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return d;
}
static Z primorial(unsigned long n) {
    Z r;
    mpz_primorial_ui(r.get_mpz_t(), n);
    return r;
}
static bool prime(int n) {
    if (n < 2) return false;
    for (int i=2; i<=n/i; ++i) if (n%i==0) return false;
    return true;
}
static std::vector<Z> roots(int M, const Z& modulus) {
    // modulus = M^(cap+1). For each odd prime ell | M-1, take every
    // nonidentity power of a root of exact order ell, without overlap.
    std::vector<Z> all;
    std::set<int> seen;
    for (int ell=3; ell<M; ell+=2) {
        if ((M-1)%ell || !prime(ell)) continue;
        const Z exponent = (modulus/M)*((M-1)/ell);
        Z a = 1;
        for (int b=2; b<M && a % M == 1; ++b)
            a = power(b, exponent, modulus);
        require(a % M != 1 && power(a,ell,modulus)==1,"root generation");
        Z x = 1;
        for (int j=1; j<ell; ++j) {
            x = x*a % modulus;
            int t = mpz_fdiv_ui(x.get_mpz_t(), M);
            require(t>1 && seen.insert(t).second,"repeated or trivial root");
            all.push_back(x);
        }
    }
    return all;
}

// At leaf i obtain the product of all p_j - 1 for j != i modulo p_i - 1.
// Given the product outside a node modulo that node's product, include
// the sibling product before reducing at each child. No coprimality needed.
static std::vector<Z> others(const std::vector<Z>& candidates) {
    if (candidates.empty()) return {};
    std::size_t n=1;
    while (n<candidates.size()) n*=2;
    std::vector<Z> tree(2*n,1);
    for (std::size_t i=0; i<candidates.size(); ++i) tree[n+i]=candidates[i]-1;
    for (std::size_t i=n-1; i>0; --i) tree[i]=tree[2*i]*tree[2*i+1];
    std::vector<Z> outer(2*n);
    outer[1]=1;
    for (std::size_t i=1; i<n; ++i) {
        const Z& l=tree[2*i];
        const Z& r=tree[2*i+1];
        outer[2*i]=(outer[i]*r)%l;
        outer[2*i+1]=(outer[i]*l)%r;
    }
    return {outer.begin()+n,outer.begin()+n+candidates.size()};
}

static void row(int M, int cap) {
    require(prime(M) && M<=40759,"base");
    Z modulus;
    mpz_ui_pow_ui(modulus.get_mpz_t(),M,cap+1);
    const auto rr=roots(M,modulus);
    const Z small=primorial(1000);
    long tested=0, passed=0;
    std::vector<std::vector<Z>> out(rr.size());
    std::vector<Z> worst(rr.size(),1);

    // A leading digit of zero gives a lift to h+1 and therefore does
    // not have exact valuation h. Check the extra digit even at the cap.
    #pragma omp parallel for schedule(dynamic,1) reduction(+:tested,passed)
    for (int i=0; i<(int)rr.size(); ++i) {
        Z x=rr[i], m=modulus;
        for (int h=cap; h>=2; --h) {
            m/=M;
            Z p=x%m;
            ++tested;
            bool exact=(p!=x);
            x=p;
            if (!exact || p<=100000 || p%2==0) continue;
            // Both orders odd, so quadratic reciprocity forbids two
            // primes congruent to 3 mod 4 on a reciprocal edge.
            if (M%4==3 && p%4==3) continue;
            if (common(p,small)!=1) continue;
            ++passed;
            if (power(2,p-1,p)!=1) continue;
            const Z ceiling=(m+p-1)/p;
            if (ceiling>worst[i]) worst[i]=ceiling;
            out[i].push_back(p);
        }
    }
    std::vector<Z> candidates;
    for (const auto& v : out) candidates.insert(candidates.end(),v.begin(),v.end());
    std::sort(candidates.begin(),candidates.end());
    require(std::adjacent_find(candidates.begin(),candidates.end())==candidates.end(),
            "duplicate candidate");
    const Z C=*std::max_element(worst.begin(),worst.end());
    require(C*(M+2)<Z(100000)*100000, "one small representative might suffice");
    const auto outer=others(candidates);
    const Z low=primorial(50000);
    long compatible=0, orderTests=0;
    for (std::size_t i=0; i<candidates.size(); ++i) {
        const Z& p=candidates[i];
        Z d=common(p-1,outer[i]);
        // Strip all prime powers at or below 50000. None can be H.
        while (d>50000) {
            const Z f=common(d,low);
            if (f==1) break;
            d/=f;
        }
        if (d>50000) ++orderTests;
        // A partner with the same H would force H|d and p|M^d-1.
        if (d>50000 && power(M,d,p)==1) ++compatible;
    }
    std::cout<<M<<" "<<rr.size()<<" "<<tested<<" "<<passed<<" "
             <<candidates.size()<<" "<<C<<" "<<orderTests<<" "<<compatible<<std::endl;
    require(compatible==0,"unresolved common order");
}

int main(int argc, char** argv) {
    int cap=argc==1 ? 256 : std::stoi(argv[1]);
    require(cap>=2 && cap<=256 && argc<=2,"cap must be in [2,256]");
    std::cout<<"cap "<<cap<<"\nM roots tested Fermat_tests retained C order_tests compatible"<<std::endl;
    for(int M: {53,11299,11969,2657,31153,39563,40759}) row(M,cap);
    std::cout<<"All seven bounded small-return configurations excluded."<<std::endl;
}

// Finite companion to section 7. Compile with C++17 and GMP.
// Each worker handles one fixed input. No factoring of the two sums is needed.
#include <array>
#include <future>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <gmpxx.h>

constexpr unsigned limit = 50000;
constexpr std::array<unsigned, 7> rows{6361, 271177, 287257, 318841,
                                       747673, 949513, 978217};

bool prime(unsigned p) {
    if (p < 2) return false;
    for (unsigned i = 2; i <= p / i; ++i)
        if (p % i == 0) return false;
    return true;
}
mpz_class geometric(unsigned base, unsigned length) {
    mpz_class x;
    mpz_ui_pow_ui(x.get_mpz_t(), base, length);
    return (x - 1) / (base - 1);
}
unsigned check(unsigned Q, const std::vector<unsigned>& lengths) {
    const unsigned y = (Q + 1) / 2;
    if (!prime(Q) || !prime(y)) throw std::logic_error("composite base");
    unsigned M = 1;
    unsigned long long residue = y;
    while (residue != 1 && M < Q) {
        residue = (residue * y) % Q;
        ++M;
    }
    if (!prime(M) || M >= limit || (y-1) % M != 0)
        throw std::logic_error("unexpected order");
    const mpz_class S = geometric(y, M);
    const mpz_class divisor = mpz_class(Q) * M;
    if (S % divisor != 0) throw std::logic_error("missing divisor");
    const mpz_class R = S / divisor;
    mpz_class g;
    for (const auto h : lengths) {
        const auto F = geometric(M, h);
        mpz_gcd(g.get_mpz_t(), R.get_mpz_t(), F.get_mpz_t());
        if (g != 1)
            throw std::runtime_error("nontrivial gcd at Q=" + std::to_string(Q)
                                     + " H=" + std::to_string(h));
    }
    return M;
}
int main() {
    std::vector<unsigned> lengths;
    for (unsigned h = 3; h <= limit; h += 2)
        if (prime(h)) lengths.push_back(h);
    std::cout << "Odd primes through " << limit << " = " << lengths.size() << '\n';
    std::vector<std::future<unsigned>> jobs;
    for (auto Q : rows)
        jobs.push_back(std::async(std::launch::async, check, Q, std::cref(lengths)));
    for (unsigned i = 0; i < rows.size(); ++i) {
        const auto M = jobs[i].get();
        std::cout << "Q=" << rows[i] << " M=" << M << " all gcds 1" << std::endl;
    }
    std::cout << "Passed " << lengths.size() * rows.size() << " exact gcd checks.\n";
}

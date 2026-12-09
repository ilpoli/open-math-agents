#include <gmpxx.h>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <set>
#include <tuple>

// Search primitive odd cycles by odd period and total number of halvings.
int main(int argc, char **argv) {
  if (argc != 3) return 1;
  const unsigned periods = std::stoul(argv[1]), bits = std::stoul(argv[2]);
  const unsigned precision = bits + 96;
  uint64_t shapes = 0, eligible = 0, tested = 0;
  std::set<std::tuple<mpz_class, mpz_class, unsigned>> cycles;
  for (unsigned k = 2; k <= periods; ++k) {
    // All odd entries of a primitive k-cycle are distinct, at least 1,3,...,2k-1.
    // Upper-bound their reciprocal sum by rounding each term up to a 2^-32 multiple.
    uint64_t harmonic = 0;
    for (unsigned i = 0; i < k; ++i)
      harmonic += ((uint64_t(1) << 32) + 2*i) / (2*i+1);
    for (unsigned r = 1; r < k; ++r) {
      // For E=hk+r, multiply the fractional root by 2^h by shifting.
      mpz_class v = mpz_class(1) << (precision*k+r), root;
      mpz_root(root.get_mpz_t(), v.get_mpz_t(), k);
      for (unsigned h = 1; h < bits; ++h) {
        ++shapes;
        unsigned shift = precision-h;
        mpz_class q = root >> shift;
        if (mpz_even_p(q.get_mpz_t())) continue;
        mpz_class frac = root - (q << shift);
        if (!frac) {std::cerr << "insufficient precision\n"; return 2;}
        mpz_class scale = mpz_class(1) << shift;
        // AM-GM: k(2^(E/k)-q) <= sum_i 1/n_i.
        if ((frac*k << 32) > scale*static_cast<unsigned long>(harmonic)) continue;
        ++eligible;
        mpz_class max_min = scale/frac;
        if (!mpz_fits_ulong_p(max_min.get_mpz_t())) {std::cerr<<"seed range overflow\n"; return 3;}
        unsigned E = k*h+r;
        for (unsigned long m = 1; m <= max_min.get_ui(); m+=2) {
          ++tested;
          mpz_class x = m;
          unsigned used = 0;
          for (unsigned j = 1; j <= k; ++j) {
            x *= q;
            ++x;
            unsigned long a = mpz_scan1(x.get_mpz_t(),0);
            if (a > E-used || used+a+(k-j) > E) break;
            used += a;
            x >>= a;
            if (x < m) break;
            if (x == m) {
              if (j == k && used == E && cycles.emplace(q,x,k).second)
                std::cout << "cycle " << q << " min " << m << " period " << k << " halvings " << E << std::endl;
              break;
            }
          }
        }
      }
    }
    if (k%20==0) std::cerr << "completed period " << k << "\n";
  }
  std::cout << "shapes " << shapes << " eligible " << eligible << " seed tests " << tested
            << " cycles " << cycles.size() << "\n";
}

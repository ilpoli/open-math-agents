#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using U = uint64_t;
using Wide = unsigned __int128;

// F(3m+1)=3g(m)+1, where F is two signed shortcut steps.
constexpr std::array<U,4> slope{3,1,9,3}, intercept{0,0,5,2};
template<class T> T g(T m) {
    unsigned r = m % 4;
    return slope[r]*(m/4)+intercept[r];
}
constexpr int depth=9;
constexpr U B=U(1)<<(2*depth);
struct Jump { U a,b; };
std::vector<Jump> table(B);
struct Counts { U starts=0, jumps=0, longest=0; };
void drop(U m, Counts &c) {
    Wide val=m;
    U work=0;
    do {
        if (val==0 || (work && val==m) || work>1000000) {
            std::fprintf(stderr,"unresolved m=%llu jump-count=%llu\n",
                         (unsigned long long)m,(unsigned long long)work);
            std::exit(2);
        }
        auto [a,b]=table[U(val%B)];
        if (val/B>(~Wide(0)-b)/a) throw std::overflow_error("exact jump exceeded 128 bits");
        val=a*(val/B)+b;
        ++work;
    } while (val>=m);
    ++c.starts;
    c.jumps+=work;
    c.longest=std::max(c.longest,work);
}
int main(int argc,char **argv) {
    if (argc!=3) return 1;
    U lo=std::stoull(argv[1]), hi=std::stoull(argv[2]);
    if (lo==0 || hi<lo || hi>(U(1)<<60)) return 1;
    std::vector<bool> easy(B);
    // For z=Bq+r, a j-step endpoint is a*(B/4^j)*q+b.
    for (U r=0;r<B;++r) {
        U b=r,a=1,scale=B;
        for (int j=1;j<=depth;++j) {
            a*=slope[b%4]; b=g(b); scale/=4;
            if (a*scale<=B && a*scale+b<B+r) easy[r]=true;
        }
        table[r]={a,b};
    }
    // A lower residue with the same slope and intercept gives a smaller
    // starting point reaching precisely the same value after depth steps.
    std::map<std::pair<U,U>,U> smallest;
    std::vector<U> residues;
    for (U r=0;r<B;++r) {
        auto [a,b]=table[r];
        if (!smallest.emplace(std::pair{a,b},r).second) easy[r]=true;
        if (!easy[r]) residues.push_back(r);
    }
    Counts c;
    for (U m=lo;m<B && m<=hi;++m) drop(m,c);
    for (U q=std::max<U>(1,lo/B);q<=hi/B;++q) {
        for (U r:residues) {
            U m=B*q+r;
            if (m>=lo && m<=hi) drop(m,c);
        }
    }
    std::printf("m=[%llu,%llu] survivors=%zu/%llu explicit=%llu exact_jumps=%llu max_jumps=%llu\n",
        (unsigned long long)lo,(unsigned long long)hi,residues.size(),(unsigned long long)B,
        (unsigned long long)c.starts,(unsigned long long)c.jumps,(unsigned long long)c.longest);
}

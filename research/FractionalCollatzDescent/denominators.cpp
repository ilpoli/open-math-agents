#include <gmpxx.h>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>

using Cursor = std::vector<int>::const_iterator;

bool lift(int d, Cursor first, Cursor end, mpq_class &x) {
    mpz_class c=0, e=1, multiplier=1;
    for (auto i=first; i!=end; ++i) {
        if (2 * *i>=d) { c=3*c+e; multiplier*=3; }
        e*=2;
    }
    x=mpq_class(c,e-multiplier);
    x.canonicalize();
    if (x.get_den()!=d || mpz_fdiv_ui(x.get_num_mpz_t(),d)!=(unsigned)*first) return false;
    mpq_class y=x;
    for (auto i=first; i!=end; ++i) {
        if (y.get_den()!=d || mpz_fdiv_ui(y.get_num_mpz_t(),d)!=(unsigned)*i) return false;
        if (2 * *i>=d) y=3*y+1;
        y/=2;
    }
    return y==x;
}

int next_residue(int r, int d) {
    int t=(2*r<d?r:3*r)%d;
    return (t+(t%2)*d)/2;
}

bool control() {
    mpq_class known("7494339892/407730749"), recovered;
    int d=407730749, r=mpz_fdiv_ui(known.get_num_mpz_t(),d);
    std::vector<int> word;
    for (int i=0;i<29;++i) {
        word.push_back(r);
        r=next_residue(r,d);
    }
    return r==word.front() && lift(d,word.begin(),word.end(),recovered) && recovered==known;
}

// A cycle staying outside (-B,B) with h upper branches and p steps satisfies
// ((3B-1)/B)^h <= 2^p <= ((3B+1)/B)^h. Its reduced denominator divides
// 2^p-3^h. Generate all such divisors through a chosen bound.
int main(int argc, char **argv) {
    if (!control()) return 3;
    if (argc != 4) return 2;
    int B = std::stoi(argv[1]), period = std::stoi(argv[2]), limit = std::stoi(argv[3]);
    if (B<2 || period<1 || limit<2 || limit>100000000) return 2;
    std::vector<bool> prime(limit+1,true);
    for (long a=2; a*a<=limit; ++a)
        if (prime[a]) for(long b=a*a; b<=limit; b+=a) prime[b]=false;
    std::vector<int> primes;
    for(int q=2;q<=limit;++q) if(prime[q]) primes.push_back(q);
    mpz_class primorial, lo=1, hi=1, base=1, three=1;
    mpz_primorial_ui(primorial.get_mpz_t(),limit);
    std::map<int,std::set<std::pair<int,int>>> targets;
    int p=0, pairs=0;
    for(int h=1; h<=period; ++h) {
        lo*=3*B-1; hi*=3*B+1; base*=B; three*=3;
        while((base<<p)<lo) ++p;
        if(p>period) break;
        for(int k=p; k<=period && (base<<k)<=hi; ++k) {
            ++pairs;
            mpz_class delta=abs((mpz_class(1)<<k)-three);
            mpz_class small;
            mpz_gcd(small.get_mpz_t(),delta.get_mpz_t(),primorial.get_mpz_t());
            std::vector<int> divisors={1};
            for(int q:primes) {
                if(small==1) break;
                if(!mpz_divisible_ui_p(small.get_mpz_t(),q)) continue;
                mpz_divexact_ui(small.get_mpz_t(),small.get_mpz_t(),q);
                size_t size=divisors.size();
                long power=1;
                while(power<=limit/q && mpz_divisible_ui_p(delta.get_mpz_t(),q)) {
                    power*=q;
                    mpz_divexact_ui(delta.get_mpz_t(),delta.get_mpz_t(),q);
                    for(size_t i=0;i<size;++i)
                        if(divisors[i]<=limit/power) divisors.push_back(divisors[i]*power);
                }
            }
            for(int d:divisors) targets[d].insert({k,h});
        }
    }
    long long total=0;
    for(auto &[d,v]:targets) total+=d;
    std::fprintf(stderr,"%d pairs, %zu denominators, %lld total residues\n",pairs,targets.size(),total);
    // Find cycles of the residue graph and test the affine fixed point.
    long long checked=0, matches=0;
    for(auto &[d,words]:targets) {
        std::vector<int> seen(d),path;
        int rest=d;
        for(int q:primes) {
            if(q>rest/q) break;
            if(rest%q) continue;
            for(int r=0;r<d;r+=q) seen[r]=-1;
            do rest/=q; while(rest%q==0);
        }
        if(rest>1) for(int r=0;r<d;r+=rest) seen[r]=-1;
        for(int s=0; s<d; ++s) {
            if(seen[s]) continue;
            int r=s;
            path.clear();
            while(!seen[r]) {
                seen[r]=s+1; path.push_back(r);
                r=next_residue(r,d);
            }
            if(seen[r]!=s+1) continue;
            auto first=std::find(path.begin(),path.end(),r);
            int k=path.end()-first;
            if(k>period) continue;
            int h=std::count_if(first,path.end(),[d](int u){return 2*u>=d;});
            if(!words.count({k,h})) continue;
            ++checked;
            mpq_class x;
            if(lift(d,first,path.end(),x)) {
                std::printf("CYCLE %s p=%d h=%d\n",x.get_str().c_str(),k,h);
                ++matches;
            }
        }
    }
    std::printf("%d pairs, %zu denominators (max %d), %lld residues, %lld candidate words, %lld cycles\n",
                pairs,targets.size(),targets.empty()?0:targets.rbegin()->first,total,checked,matches);
}

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

// Indices u represent odd targets 2u+1. Costs count factors of two
// removed in the forward edge. At depth d the costs depend only on u mod 3^d.
int main(int argc, char **argv) {
  const int limit = argc>1 ? std::atoi(argv[1]) : 14;
  unsigned mod=1;
  std::vector<uint8_t> cost(1,0), unhit(1,1);
  uint64_t power3=1;
  for (int d=1;d<=limit;++d) {
    std::vector<uint8_t> next(3*mod), remain(3*mod);
    unsigned long long obstacles=0, newHits=0;
    power3*=3;
    int threshold=63-__builtin_clzll(power3);
    for (unsigned u=0;u<3*mod;++u) {
      unsigned q=u/3,r=u%3;
      unsigned v=(r==0 ? 4*q : 2*q+r/2)%mod;
      int e=(r==0 ? 2 : 1);
      const int jump=(r==1 ? 1 : 2);
      int best=e+cost[v];
      for(e+=jump;e+d-1<best;e+=jump) {
        v=((v<<jump)+(1U<<(jump-1)))%mod;
        best=std::min(best,e+cost[v]);
      }
      next[u]=best;
      remain[u]=unhit[u%mod] && best>threshold;
      obstacles+=remain[u];
      newHits+=unhit[u%mod] && !remain[u];
    }
    std::printf("depth %d modulus %u remaining %llu new %llu central_cost %u max_cost %u\n",d,3*mod,obstacles,newHits,next[0],*std::max_element(next.begin(),next.end()));
    if(d==limit && d<=10) { for(unsigned u=0;u<next.size();++u) if(remain[u]) std::printf("%u ",u); std::puts(""); }
    std::fflush(stdout);
    mod*=3;cost.swap(next);unhit.swap(remain);
  }
}

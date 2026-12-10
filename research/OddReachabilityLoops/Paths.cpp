#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>

// A prefix reaching index v at the representative u also reaches v + 2^e*t
// at u + 3^d*t. Retaining fewer paths can only leave extra uncovered classes.
using U=uint64_t;
struct Prefix { unsigned e; U v; bool operator<(const Prefix &a) const {return e!=a.e ? e<a.e : v<a.v;} };
struct Node {U u; std::vector<Prefix> p;};
int main(int argc,char**argv){
  unsigned depth=argc>1?std::atoi(argv[1]):18, width=argc>2?std::atoi(argv[2]):6;
  if(depth>32 || width<1 || width>128) return 2;
  U mod=1;
  std::vector<Node> nodes{{0,{{0,0}}}};
  for(unsigned d=1;d<=depth;++d){
    std::vector<Node> next;
    std::map<unsigned,U> val;
    U threshold=63-__builtin_clzll(3*mod);
    for(const auto &n:nodes)for(unsigned j=0;j<3;++j){
      bool hit=false;
      std::vector<Prefix> children;
      for(auto p:n.p){
        U u=p.v+(U(j)<<p.e),q=u/3,r=u%3;
        unsigned emin=r==0?2:1, jump=r==1?1:2;
        if(p.e+emin<=threshold){hit=true;break;}
        U v=r==0?4*q:2*q+r/2;
        for(unsigned e=p.e+emin;e<=threshold+6 && e<60;e+=jump){
          children.push_back({e,v});
          v=(v<<jump)+(1U<<(jump-1));
        }
      }
      if(hit)continue;
      std::sort(children.begin(),children.end());
      children.erase(std::unique(children.begin(),children.end(),[](auto a,auto b){return a.e==b.e && a.v==b.v;}),children.end());
      if(children.size()>width)children.resize(width);
      U u=n.u+mod*j;
      next.push_back({u,std::move(children)});
      unsigned v=0;
      if(u==0)v=d;else for(U t=u;t%3==0;t/=3)++v;
      ++val[v];
    }
    nodes.swap(next);mod*=3;
    std::printf("%u %llu %zu",d,(unsigned long long)mod,nodes.size());
    for(auto [v,n]:val)std::printf(" v%u=%llu",v,(unsigned long long)n);
    std::puts("");std::fflush(stdout);
    if(nodes.size()>2000000){std::puts("frontier limit");break;}
  }
}

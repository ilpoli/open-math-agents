#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

// The argument is the largest start. Each seed tested here has the shape
// q=4k+3, with q and 6k+5 both prime. All other seeds >1 drop within two shortcuts.
using U = uint64_t;
using Wide = __uint128_t;
U powerMod(U a,U e,U n) {
    U v=1;
    while(e) {
        if(e&1) v=Wide(v)*a%n;
        a=Wide(a)*a%n;
        e>>=1;
    }
    return v;
}
bool prime64(U n) {
    for(U p:{2,3,5,7,11,13,17,19,23,29,31,37,41,43})
        if(n%p==0) return n==p;
    if(n<47) return false;
    U d=n-1;
    unsigned s=0;
    while(!(d&1)) {++s;d>>=1;}
    // For n<4,759,123,141 the three integer bases below are deterministic.
    const std::array<U,7> small={2,7,61,0,0,0,0};
    const std::array<U,7> full={2,325,9375,28178,450775,9780504,1795265022};
    for(U a:n<4759123141ULL?small:full) {
        if(!a || a%n==0) continue;
        U z=powerMod(a,d,n);
        if(z==1 || z==n-1) continue;
        bool passed=false;
        for(unsigned j=1;j<s;j++) {
            z=Wide(z)*z%n;
            if(z==n-1) {passed=true;break;}
        }
        if(!passed) return false;
    }
    return true;
}
struct Strike { U p,next; };
int main(int argc,char** argv) {
    if(argc!=2) return 1;
    U bound=std::stoull(argv[1]);
    if(bound<3 || bound>1000000000000ULL) return 1;
    U last=(bound-3)/4, top=6*last+5;
    U root=1;
    while((root+1)*(root+1)<=top) ++root;
    std::vector<bool> composite(root+1);
    std::vector<Strike> strikes;
    for(U p=2;p<=root;p++) if(!composite[p]) {
        for(U j=p*p;j<=root;j+=p) composite[j]=true;
        for(auto [a,b]:{std::pair<U,U>{4,3},{6,5}}) {
            if(a%p==0) continue;
            U r=((p-b%p)%p)*powerMod(a%p,p-2,p)%p;
            // Do not strike a linear form when its value is p itself.
            const U lo=p*p>b?(p*p-b+a-1)/a:0;
            if(r<lo) r+=((lo-r+p-1)/p)*p;
            strikes.push_back({p,r});
        }
    }
    const U block=1<<18;
    std::vector<uint8_t> good(block);
    U pairs=0,maxLength=0,lengthSeed=0,peak=0,peakSeed=0;
    for(U base=0;base<=last;base+=block) {
        const U end=std::min(base+block,last+1);
        std::fill(good.begin(),good.begin()+(end-base),1);
        for(auto& strike:strikes) {
            U j=strike.next;
            for(;j<end;j+=strike.p) good[j-base]=0;
            strike.next=j;
        }
        for(U k=base;k<end;k++) if(good[k-base]) {
            ++pairs;
            const U q=4*k+3;
            U x=9*k+8; // (3*((3*q+1)/2)+1)/2
            U steps=2,localPeak=2*x;
            while(x>=q) {
                if(steps>10000 || x>(std::numeric_limits<U>::max()-1)/3) {
                    std::cout<<"unresolved "<<q<<" x "<<x<<" steps "<<steps<<std::endl;
                    return 2;
                }
                if((x&1) && prime64(x)) {
                    U next=3*x+1;
                    localPeak=std::max(localPeak,next);
                    x=next/2;
                } else x/=2;
                ++steps;
            }
            if(localPeak>peak) {peak=localPeak;peakSeed=q;}
            if(steps>maxLength) {maxLength=steps;lengthSeed=q;}
        }
    }
    std::cout<<"covered "<<bound<<" prime_pairs "<<pairs
             <<" longest_shortcut_descent "<<maxLength<<" start "<<lengthSeed
             <<" largest_raw_peak_before_descent_for_pairs "<<peak<<" start "<<peakSeed<<"\n";
}

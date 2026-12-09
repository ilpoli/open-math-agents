#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = unsigned __int128;
const U limit = ~U(0);
std::vector<U> lucas{2, 1, 3, 4};
std::vector<int> small;
std::string decimal(U n) {
    if (n < 10) return std::to_string(int(n));
    return decimal(n / 10) + char('0' + n % 10);
}
std::vector<int> digits(U n) {
    std::vector<int> out;
    while (n >= 3) {
        int i = std::upper_bound(lucas.begin()+2, lucas.end(), n)-lucas.begin()-1;
        out.push_back(i);
        n -= lucas[i];
    }
    if (n) out.push_back(n == 1 ? 1 : 0);
    return out;
}
// A negative result represents an invalid shift.
int direct(int n) {
    auto list = digits(n);
    int m = 0;
    for (int &i : list) {
        if (!i) return -1;
        m += int(lucas[--i]);
    }
    return digits(m) == list ? m : -1;
}
void setup() {
    while (limit - lucas.back() >= lucas[lucas.size()-2])
        lucas.push_back(lucas.back()+lucas[lucas.size()-2]);
    small.resize(1<<22);
    int k = 2;
    for(int n=0;n<int(small.size());++n) {
        while(lucas[k+1]<=U(n)) ++k;
        if(k<5) small[n]=direct(n);
        else {
            int tail=small[n-int(lucas[k])];
            small[n]=tail<0 ? -1 : int(lucas[k-1])+tail;
        }
        if(n<100000 && small[n]!=direct(n)) throw std::runtime_error("greedy disagreement");
    }
}
U step(U n) {
    U tail=n, offset=0;
    auto end=lucas.end();
    while(tail>=small.size()) {
        auto digit=std::upper_bound(lucas.begin()+2,end,tail)-1;
        tail-=*digit;
        offset+=*(digit-1);
        end=digit;
    }
    int m=small[size_t(tail)];
    if(m>=0) return offset+U(m);
    if(n>limit/2) throw std::overflow_error("128-bit doubling");
    return 2*n;
}
int main(int argc,char** argv) {
    if(argc!=3) return 1;
    setup();
    auto lo=std::stoull(argv[1]), hi=std::stoull(argv[2]);
    U peak=0; uint64_t peakSeed=0,longSeed=0,total=0; int longest=0;
    for(uint64_t n=lo;n<=hi;++n) {
        if(n==2 || n==5 || n==23 || n==70) continue;
        U x=n; int t=0;
        do {
            try { x=step(x); } catch (const std::overflow_error&) {
                std::cout<<"overflow "<<n<<" "<<decimal(x)<<" "<<t<<std::endl; return 3;
            }
            ++t;
            if(x>peak) {peak=x;peakSeed=n;}
            if((x%5==0)!=(n%5==0)) throw std::runtime_error("basin mismatch");
            if(x==2 || x==5 || x==23 || x==70) break;
            if(t>=100000 || x==n) {
                std::cout<<"candidate "<<n<<" "<<decimal(x)<<" "<<t<<std::endl; return 2;
            }
        } while(x>=n);
        total+=t;
        if(t>longest) {longest=t;longSeed=n;}
        if(n%10000000==0 || n==hi) std::cout<<lo<<".."<<n<<" steps "<<total<<" longest "<<longest<<" at "<<longSeed<<" peak "<<decimal(peak)<<" at "<<peakSeed<<std::endl;
    }
}

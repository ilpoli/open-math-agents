#include <gmpxx.h>
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>

constexpr unsigned width = 16, size = 1U << width;
struct Jump { unsigned long slope, offset; int net, peak; };
std::array<Jump,size> table;
uint64_t jumps = 0, refinements = 0, max_jumps = 0;
unsigned long small_peak = 0;
unsigned last_failure=0, failures=0, peak_k=0, peak_f=0;
long global_peak=0;

unsigned long half(unsigned long x) { return x%2 ? (3*x+1)/2 : x/2; }

void setup() {
    for (unsigned r=0; r<size; ++r) {
        unsigned long x=r, y=size+r;
        int net=0, peak=0;
        for (unsigned j=0; j<width; ++j) {
            net+=x%2 ? 1 : -1;
            peak=std::max(net,peak);
            x=half(x); y=half(y);
        }
        table[r]={y-x,x,net,peak};
        if (!r) continue;
        x=r;
        for (unsigned j=0; x!=1; ++j) {
            if (j>10000 || x>1000000000) std::abort();
            if (x%2) x=3*x+1;
            else x/=2;
            small_peak=std::max(small_peak,x);
        }
    }
}

bool check(mpz_class x, const mpz_class& cap, unsigned k, unsigned factor) {
    uint64_t count=0;
    long net=0, peak=0;
    while (x>=size) {
        // Each half-step sends x+1 to at most 2*(x+1). The skipped raw
        // odd peak is twice the result of its half-step.
        if (mpz_sizeinbase(x.get_mpz_t(),2)+width+2 >= mpz_sizeinbase(cap.get_mpz_t(),2)) {
            ++refinements;
            mpz_class y=x;
            for (unsigned j=0; j<width; ++j) {
                if (mpz_odd_p(y.get_mpz_t())) y=3*y+1;
                if (y>cap) { std::cout<<"COUNTEREXAMPLE "<<k<<" "<<factor<<" "<<count<<" "<<j<<" "<<y<<std::endl; return false; }
                y>>=1;
            }
        }
        const auto [a,b,delta,within]=table[mpz_fdiv_ui(x.get_mpz_t(),size)];
        peak=std::max(peak,net+within); net+=delta;
        x>>=width; x*=a; x+=b;
        if (++count>50000000) {std::cerr<<"unresolved "<<k<<" "<<factor<<std::endl; return false;}
    }
    unsigned long tail=x.get_ui();
    while (tail!=1) {
        net+=tail%2 ? 1 : -1;
        peak=std::max(peak,net);
        tail=half(tail);
    }
    peak=std::max(peak,net+1); // The repeating half-step cycle at 1 has net zero.
    if (peak>global_peak) {global_peak=peak; peak_k=k; peak_f=factor;}
    if (static_cast<unsigned long>(peak)>7*((k-2)/10)) {++failures;last_failure=k;}
    if (small_peak>cap) {
        while(x!=1) {if(mpz_odd_p(x.get_mpz_t())) x=3*x+1; else x>>=1; if(x>cap) return false;}
    }
    jumps+=count; max_jumps=std::max(max_jumps,count);
    return true;
}

int main(int argc,char**argv){
    if(argc!=3) return 1;
    unsigned lo=std::stoul(argv[1]), hi=std::stoul(argv[2]);
    if(lo<6 || hi<lo || hi>1000000) return 1;
    setup();
    mpz_class power; mpz_ui_pow_ui(power.get_mpz_t(),3,lo);
    for(unsigned k=lo; k<=hi; ++k,power*=3) {
        for(unsigned f: {1U,2U}) {
            mpz_class cap=3*f; cap<<=2*k; cap+=4;
            if(!check(f*power+1,cap,k,f)) return 2;
        }
    }
    std::cout<<"k="<<lo<<".."<<hi<<" n="<<2*lo<<".."<<2*hi+1<<" jumps="<<jumps<<" slow_blocks="<<refinements
             <<" max_blocks="<<max_jumps<<" small_tail_peak="<<small_peak<<" imbalance_failures="<<failures<<" last_failure_k="<<last_failure
             <<" max_imbalance="<<global_peak<<" at_k="<<peak_k<<" factor="<<peak_f<<std::endl;
}

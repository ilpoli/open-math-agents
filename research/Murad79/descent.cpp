#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <vector>
#include <gmpxx.h>

using U = uint64_t;
static_assert(sizeof(unsigned long) == sizeof(U), "GMP conversion requires a 64-bit unsigned long");
constexpr std::array<unsigned,22> primes{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79};
template<unsigned q> inline void strip(U &x) { while(x % q == 0) x /= q; }
template<unsigned P> inline U next(U x){
    x=P*x+1;
    x>>=__builtin_ctzll(x);
    strip<3>(x);strip<5>(x);strip<7>(x);
    if constexpr(P>=11) strip<11>(x);
    if constexpr(P>=79){
        strip<13>(x);strip<17>(x);strip<19>(x);strip<23>(x);strip<29>(x);
        strip<31>(x);strip<37>(x);strip<41>(x);strip<43>(x);strip<47>(x);
        strip<53>(x);strip<59>(x);strip<61>(x);strip<67>(x);strip<71>(x);strip<73>(x);
    }
    return x;
}

template<unsigned P> int run(U lo,U hi){
    U rough=0,big=0,moves=0,longest=0,longStart=0;
    for(U offset=lo;offset<=hi;offset+=1048576){
        U limit=std::min<U>(hi+1,offset+1048576);
        std::vector<uint8_t> good(limit-offset,1);
        for(unsigned prime:primes){
            if(prime>P)break;
            for(U j=(prime-offset%prime)%prime;j<good.size();j+=prime) good[j]=0;
        }
        for(U j=0;j<good.size();++j){
            if(!good[j])continue;
            U x=offset+j,start=x,steps=0;
            ++rough;
            do{
                if(x>(std::numeric_limits<U>::max()-1)/P){
                    ++big;
                    mpz_class v((unsigned long)x);
                    do{
                        v=P*v+1;
                        for(unsigned q:primes){
                            if(q>=P)break;
                            while(mpz_divisible_ui_p(v.get_mpz_t(),q))mpz_divexact_ui(v.get_mpz_t(),v.get_mpz_t(),q);
                        }
                        ++steps;
                        if(steps>1000000){std::printf("UNRESOLVED %llu\n",(unsigned long long)start);return 2;}
                    }while(!mpz_fits_ulong_p(v.get_mpz_t()));
                    x=v.get_ui();
                }else{ x=next<P>(x); ++steps; }
                if(steps>1000000){std::printf("UNRESOLVED %llu\n",(unsigned long long)start);return 2;}
                if(x==start){std::printf("CYCLE p=%u start=%llu period=%llu\n",P,(unsigned long long)start,(unsigned long long)steps);return 1;}
            }while(x>start);
            moves+=steps;
            if(steps>longest){longest=steps;longStart=start;}
        }
        if((offset-lo)%(1048576ULL*64)==0 && offset>lo){std::printf("completed through %llu\n",(unsigned long long)(limit-1));std::fflush(stdout);}
    }
    std::printf("p %u range %llu %llu rough %llu moves %llu big %llu longest %llu start %llu\n",P,(unsigned long long)lo,(unsigned long long)hi,(unsigned long long)rough,(unsigned long long)moves,(unsigned long long)big,(unsigned long long)longest,(unsigned long long)longStart);
    return 0;
}
int main(int argc,char**argv){
    if(argc!=4)return 3;
    U lo=strtoull(argv[2],nullptr,10),hi=strtoull(argv[3],nullptr,10);
    if(lo<2||hi<lo)return 3;
    if(atoi(argv[1])==11)return run<11>(lo,hi);
    if(atoi(argv[1])==79)return run<79>(lo,hi);
    return 3;
}

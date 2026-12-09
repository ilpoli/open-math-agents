#include <algorithm>
#include <array>
#include <cstdio>
#include <iostream>
#include <vector>
#include <string>
using I=unsigned __int128;
using V=std::vector<I>;
I parse(const char*s){ I n=0; while(*s)n=10*n+(*s++-'0');return n;}
std::string dec(I n){if(n==0)return "0";std::string s;while(n){s+=char('0'+n%10);n/=10;}std::reverse(s.begin(),s.end());return s;}
std::vector<unsigned> A{71,61,53,43,37,29,19,13,7,2},B{73,67,59,47,41,31,23,17,11,5,3};
template<class F> void enumerate(const std::vector<unsigned>&ps,size_t i,size_t end,I x,I lim,F&f){
    if(i==end){f(x);return;}
    for(;x<=lim;x*=ps[i])enumerate(ps,i+1,end,x,lim,f);
}
V small(const std::vector<unsigned>&ps,I root){
    V out; auto push=[&](I x){out.push_back(x);};
    enumerate(ps,0,ps.size(),1,root,push);
    std::sort(out.begin(),out.end());return out;
}
I nearest(const std::vector<unsigned>&ps,const V&other,I n,I cap,I best){
    auto q=ps.back();V powers{1};while(powers.back()<=cap/q)powers.push_back(powers.back()*q);
    auto scan=[&](I base){
        auto pend=std::upper_bound(powers.begin(),powers.end(),cap/base);
        auto oend=std::upper_bound(other.begin(),other.end(),cap/base);
        if(pend-powers.begin()<=oend-other.begin()){
            for(auto i=powers.begin();i!=pend;++i){
                I v=base*(*i);auto it=std::upper_bound(other.begin(),oend,n/v);
                if(it!=oend){I candidate=v*(*it);if(candidate<best)best=candidate;}
            }
        }else{
            for(auto i=other.begin();i!=oend;++i){
                I v=base*(*i);auto it=std::upper_bound(powers.begin(),pend,n/v);
                if(it!=pend){I candidate=v*(*it);if(candidate<best)best=candidate;}
            }
        }
    };
    enumerate(ps,0,ps.size()-1,1,cap,scan);return best;
}
int main(int argc,char**argv){
    if(argc!=3)return 1;
    I n=parse(argv[1]),root=parse(argv[2]),cap=2*n+2;
    if(n>(I(1)<<115) || root*root>cap || (root+1)*(root+1)<=cap)return 2;
    I best=cap;
    best=nearest(A,small(B,root),n,cap,best);
    best=nearest(B,small(A,root),n,cap,best);
    std::cout<<dec(best)<<"\n";
}

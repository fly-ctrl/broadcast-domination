// Integer check for (4,3) or (4,4) by binary subdivision of all 84 free positions.
// C++17 with a 128-bit unsigned integer type (Clang or GCC).
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

using M=unsigned __int128;
using P=pair<int,int>;
static void need(bool b){if(!b)throw runtime_error("integer verification failed");}
static M bit(int j){return M(1)<<j;}
static int first(M x){
    need(x!=0);
    return uint64_t(x)?__builtin_ctzll(uint64_t(x)):64+__builtin_ctzll(uint64_t(x>>64));
}
static string decimal(M x){
    if(!x)return "0";
    string s;
    while(x){s=char('0'+x%10)+s;x/=10;}
    return s;
}
static P sub(P p,P q){return {p.first-q.first,p.second-q.second};}
static P transform(P p,int k){
    if(k&1)swap(p.first,p.second);
    return {k&2?-p.first:p.first,k&4?-p.second:p.second};
}
static int length(P p){return abs(p.first)+abs(p.second);}
static vector<P> B;
static int idx(P p){
    int j=int(find(B.begin(),B.end(),p)-B.begin());
    need(j<85);
    return j;
}
struct Reader {
    ifstream f;
    Reader(const char* s):f(s){need(bool(f));}
    char next(){f>>ws;return char(f.peek());}
    void match(string s){for(char c:s){need(next()==c);f.get();}}
    int num(){int x;f>>x;need(bool(f)&&x>=-10000&&x<=10000);return x;}
    P point(){match("[");int x=num();match(",");int y=num();match("]");return {x,y};}
};
static int demand,unit,scale,radius,target;
static unordered_map<int,int> pay5[25];
static map<pair<int,M>,int> pairs;
static void read(Reader& f,bool transfer){
    f.match("[");
    while(f.next()!=']'){
        f.match("[");P u=f.point();f.match(",[");vector<P> set;
        while(f.next()!=']'){
            set.push_back(f.point());
            if(f.next()==']')break;
            f.match(",");
        }
        f.match("],");int w=f.num();f.match("]");
        for(int k=0;k<8;k++)for(int r=0;r<=int(transfer);r++){
            P v=transform(r?sub({0,0},u):u,k);
            int j=idx(v),s=0;M mask=0;
            for(P p:set){
                P b=transform(r?sub(p,u):p,k);
                int a=idx(b);
                need(!(mask&bit(a)));
                mask|=bit(a);
                if(transfer)need(length(b)<=radius&&length(sub(b,v))<=radius);
                else {need(a<25);s+=4-length(b);}
            }
            need(mask&bit(j));
            if(transfer){
                need(j>0&&(mask&1));
                auto x=pairs.emplace(make_pair(j,mask),r?-w:w);
                need(x.first->second==(r?-w:w));
            }else{
                need(s>demand&&s<=5&&j<25&&w>=0);
                auto x=pay5[j].emplace(int(mask),w);
                need(x.first->second==w);
            }
        }
        if(f.next()==']')break;
        f.match(",");
    }
    f.match("]");
}
static int amount(int j,int signal,int mask){
    if(signal<=demand)return 0;
    if(signal<=5){
        auto it=pay5[j].find(mask);
        if(it!=pay5[j].end())return it->second;
    }
    return scale*((unit*(4-length(B[j]))*(signal-demand))/signal);
}
struct Rule{int j; M present,empty;int value;};
static vector<Rule> rules;
static vector<int> live[85];
struct Hit{int i,b,w;};
static vector<Hit> change[85];
static int root[25],pattern[25],sig[25],leftover[25];
static M touches[25];
static int good5;
static void masks(int j,int total,int mask){
    if(j==25&&total>demand&&total<=5){
        int sum=0;
        for(int i=0;i<25;i++)if(mask&(1<<i)){
            int w=amount(i,total,mask);
            if(total==4)for(int b=13;b<25;b++)if(!(mask&(1<<b)))
                need(w<=amount(i,5,mask|(1<<b)));
            need(0<=w&&w<=amount(i,6,0));
            sum+=w;
        }
        need(sum<=240*(total-demand));
        good5++;
    }else if(j<25&&total<=5){
        masks(j+1,total,mask);
        masks(j+1,total+4-length(B[j]),mask|(1<<j));
    }
}
static void initialize(){
    masks(0,0,0);
    for(auto& x:pairs){
        auto [j,present]=x.first;
        M empty=0,rev=0;
        for(int i=0;i<int(B.size())&&length(B[i])<=radius;i++){
            P p=sub(B[i],B[j]);
            if(present&bit(i))rev|=bit(idx(p));
            else if(length(p)<=radius)empty|=bit(i);
        }
        need(pairs.at({idx(sub({0,0},B[j])),rev})==-x.second);
        live[0].push_back(int(rules.size()));
        rules.push_back({j,present,empty,x.second});
    }
    for(int i=0;i<25;i++){
        root[i]=idx(sub({0,0},B[i]));
        pattern[i]=1<<root[i];sig[i]=4-length(B[i]);
        for(int j=1;j<85;j++){
            P v=sub(B[j],B[i]);
            if(length(v)>3)continue;
            int w=4-length(v);
            change[j].push_back({i,1<<idx(v),w});
            touches[i]|=bit(j);leftover[i]+=w;
        }
        need(leftover[i]+sig[i]==44);
    }
    cout<<"Small signal masks "<<good5<<", transfer keys "<<rules.size()<<endl;
}
static M impossible,paid;
static uint64_t visited=0;
static vector<M> equalStars;
static void search(M yes,M freebits,int level){
    visited++;
    M volume=bit(84-level);
    int bound=0;
    M candidates=0;
    for(int i=0;i<25;i++){
        if(sig[i]+leftover[i]<demand){impossible+=volume;return;}
        if(sig[i]<demand&&!candidates)candidates=touches[i]&freebits;
        bound+=amount(root[i],sig[i],pattern[i]);
    }
    // Take the least possible deduction for each neighbor. Count a
    // positive term only when it already applies on the entire subcube.
    int previous=-1,least=0;
    for(int k:live[level]){
        const Rule& r=rules[k];
        if(previous!=r.j){bound+=least;least=0;previous=r.j;}
        if(r.value<0)least=min(least,r.value);
        else if(!((r.present|r.empty)&freebits))bound+=r.value;
    }
    bound+=least;
    if(bound>target){paid+=volume;return;}
    if(!freebits){
        need(level==84&&bound==target);
        equalStars.push_back(yes);
        paid++;
        return;
    }
    int j=first(candidates?candidates:freebits);
    M u=bit(j);
    auto& child=live[level+1];
    child.clear();
    for(int k:live[level])if(!(rules[k].present&u))child.push_back(k);
    for(auto a:change[j])leftover[a.i]-=a.w;
    search(yes,freebits^u,level+1);
    child.clear();
    for(int k:live[level])if(!(rules[k].empty&u))child.push_back(k);
    for(auto a:change[j]){sig[a.i]+=a.w;pattern[a.i]|=a.b;}
    search(yes|u,freebits^u,level+1);
    for(auto a:change[j]){sig[a.i]-=a.w;pattern[a.i]^=a.b;leftover[a.i]+=a.w;}
}
int main(int argc,char** argv) try {
    need(argc==2||argc==3);
    for(int r=0;r<=6;r++)for(int x=-r;x<=r;x++)for(int y=-r;y<=r;y++)
        if(abs(x)+abs(y)==r)B.push_back({x,y});
    need(B.size()==85);
    Reader f(argv[1]);
    f.match("{\"radius\":");radius=f.num();
    f.match(",\"unit\":");unit=f.num();
    demand=radius==5?4:3;
    need((radius==5&&unit==30)||(radius==6&&unit==60));
    target=240*(44-13*3);
    if(demand==4)target=240*(44-10*4);
    f.match(",\"flow\":");read(f,true);
    f.match(",\"payments\":");read(f,false);
    f.match(",\"scale\":");scale=f.num();need(scale*unit==240);
    f.match("}");f.f>>ws;need(f.f.eof());
    cout<<"Demand "<<demand<<", target "<<target<<" / 240"<<endl;
    initialize();
    search(1,bit(85)-2,0);
    need(impossible+paid==bit(84));
    cout<<"Nodes "<<visited<<", locally impossible "<<decimal(impossible)
        <<", bounded "<<decimal(paid)<<", sum "<<decimal(impossible+paid)<<endl;
    cout<<"Equality stars "<<equalStars.size()<<endl;
    if(argc==3){
        ofstream out(argv[2]);
        for(M s:equalStars)out<<decimal(s)<<"\n";
        out.close();
        need(bool(out));
    }
    cout<<"PASS all 2^84 assignments"<<endl;
    return 0;
} catch (const exception& e) {
    cerr<<"FAIL "<<e.what()<<endl;
    return 1;
}

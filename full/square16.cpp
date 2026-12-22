// Exact proof that a 16 by 16 (3,3) broadcast needs at least 53 towers.
// C++17 with 128-bit integers. No solver or external data. The optional
// argument is a 16 by 16 upper bound, used as a positive control.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using Bits=uint64_t;
using Big=__uint128_t;
using Point=pair<int,int>;
static void check(bool test,const char* message){
    if(!test)throw runtime_error(message);
}
static int number(Bits m){return __builtin_popcountll(m);}
static int least(Bits m){return __builtin_ctzll(m);}
static Bits unit(int i){return Bits(1)<<i;}
static Bits square(int x,int y){return unit(8*x+y);}
static Bits transpose(Bits s){
    Bits a=0;
    while(s){
        int k=least(s);
        a|=square(k%8,k/8);s&=s-1;
    }
    return a;
}
static int signal(int x,int y,int u,int v){
    return max(0,3-abs(x-u)-abs(y-v));
}

// Minimize excess on an exposed cut. Need one extra bit at depth one
// and up to three units on the edge. The pair of current bits is
// (preceding outside tower, current outside tower) in the nearest row.
static int surcharge(int n,unsigned inner,unsigned edge){
    int best[4]={0,0,999,999};
    for(int i=0;i<n;i++){
        int next[4]={999,999,999,999};
        const int r=(inner>>i)&1,d=(edge>>(2*i))&3;
        for(int k=0;k<4;k++){
            int a=k/2,b=k%2;
            if(b<r||best[k]==999)continue;
            for(int c=0;c<=1;c++){
                if(c&&n==16&&i==15)continue;
                int supply=a+2*b+c;
                // The second outside row can independently add zero or one.
                if(supply+1<d)continue;
                int val=best[k]+b-r+max(supply-d,0);
                next[2*b+c]=min(next[2*b+c],val);
            }
        }
        copy(next,next+4,best);
    }
    return *min_element(best,best+4);
}
static int charges[1<<18];
struct Cut{
    unsigned need,offer;
    int balance;
};
struct Corner{
    Bits centers;
    int value;
    Cut right;
};
static vector<Corner> light;
static map<Bits,vector<Bits>> halves;
static long long scanned[2],eligible[2],links,assembled;
static const int HALF=110;
static int least_score=10000;

static void add_towers(int grid[16][16],Bits s,bool right,bool top){
    while(s){
        int u=least(s)/8,v=least(s)%8;
        if(right)u=15-u;
        if(top)v=15-v;
        for(int x=max(0,u-2);x<=min(15,u+2);x++)
            for(int y=max(0,v-2);y<=min(15,v+2);y++)
                grid[x][y]+=signal(x,y,u,v);
        s&=s-1;
    }
}
// After joining, re-evaluate the entire half in ordinary coordinates.
static int half_score(Bits left,Bits right){
    int grid[16][16]{};
    add_towers(grid,left,false,false);
    add_towers(grid,right,true,false);
    int inside=0,outside=0;
    unsigned edge=0,inner=0;
    for(int x=0;x<16;x++){
        for(int y=0;y<8;y++){
            int r=max(0,3-grid[x][y]);
            if(y<6&&r)return 999;
            if(y==6){if(r>1)return 999;inner|=unsigned(r)<<x;}
            if(y==7)edge|=unsigned(r)<<(2*x);
            inside+=min(3,grid[x][y]);
        }
        outside+=grid[x][8]+grid[x][9];
    }
    int spent=19*(number(left)+number(right))-inside-outside;
    return spent+surcharge(16,inner,edge);
}

static void join(const Corner& a){
    for(const Corner& b:light){
        if(b.value>min(a.value,HALF-a.value))break;
        if((a.right.need&~b.right.offer)||(b.right.need&~a.right.offer))continue;
        // Replace both one-sided minima by the actual surplus on the cuts.
        if(a.value+b.value+a.right.balance+b.right.balance>HALF)continue;
        links++;
        if(half_score(a.centers,b.centers)>HALF)continue;
        assembled++;
        halves[a.centers].push_back(b.centers);
        halves[b.centers].push_back(a.centers);
    }
}

// For a quadrant store sites still needing >= one, two, three units.
struct Remaining{
    Bits one,two,three;
    Remaining minus(const Remaining& a)const{
        return {(one&~a.one)|(two&~a.two)|(three&~a.three),
                (two&~a.one)|(three&~a.two),three&~a.one};
    }
    int sum()const{return number(one)+number(two)+number(three);}
};
struct Tower{
    Remaining supply{};
    int price=19;
    Bits bit=0;
};
static Tower candidate[64];
static Bits possible[64],residue[8][8];
static Remaining maximum_external;
static int phase,limit;
static int code(Remaining r,bool right){
    int a=0,b=0;
    for(int i=0;i<6;i++){
        Bits v=right?residue[6][i]:residue[i][6];
        Bits u=right?residue[7][i]:residue[i][7];
        if(r.one&v)a|=1<<i;
        int t=!!(r.one&u)+!!(r.two&u)+!!(r.three&u);
        b|=t<<(2*i);
    }
    return a+(b<<6);
}
static void record(Bits chosen,Remaining r,int raw){
    scanned[phase]++;
    int u=code(r,true);
    int score=raw+charges[u];
    if(score>limit)return;
    score+=charges[code(r,false)];
    if(score>limit)return;
    eligible[phase]++;
    least_score=min(least_score,score);
    unsigned need=u&63,offer=(chosen>>56)&63;
    int diff=number(offer)-number(need)-charges[u];
    for(int i=0;i<6;i++){
        int d=(u>>(6+2*i))&3;
        int y=2*!!(chosen&square(7,i))+!!(chosen&square(6,i))
              +!!(chosen&square(7,i+1))+(i>0&&bool(chosen&square(7,i-1)));
        diff+=y-d;
        need|=((1u<<d)-1)<<(6+3*i);
        offer|=((1u<<min(y,3))-1)<<(6+3*i);
    }
    Corner c{chosen,score,{need,offer,diff}};
    if(phase==0)light.push_back(c);
    else join(c);
}
static void enumerate(Bits chosen,Bits available,Remaining r,int paid){
    int raw=paid+r.sum()-192;
    if(raw>limit)return;
    Bits open=(r.one&~maximum_external.one)|(r.two&~maximum_external.two)
             |(r.three&~maximum_external.three);
    Bits pool=available;
    if(open)pool&=possible[least(open)];
    else record(chosen,r,raw);
    while(pool){
        int k=least(pool);
        pool&=pool-1;available&=~unit(k);
        auto& t=candidate[k];
        enumerate(chosen|t.bit,available,r.minus(t.supply),paid+t.price);
    }
}
static void insert(Remaining& s,int pos,int v){
    if(v>=1)s.one|=unit(pos);
    if(v>=2)s.two|=unit(pos);
    if(v>=3)s.three|=unit(pos);
}
static void build_halves(){
    vector<tuple<int,int,int>> pts;
    for(int i=0;i<8;i++)for(int j=0;j<8;j++)pts.emplace_back(i*i+j*j,i,j);
    sort(pts.begin(),pts.end());
    for(int i=0;i<64;i++){
        auto [rank,x,y]=pts[i];
        residue[x][y]=unit(i);
        candidate[i].bit=square(x,y);
        for(int j=0;j<64;j++){
            auto [rank2,u,v]=pts[j];
            int val=signal(x,y,u,v);
            if(val)possible[j]|=unit(i);
            insert(candidate[i].supply,j,val);
        }
        int other=0;
        for(int u=0;u<10;u++)for(int v=0;v<10;v++)
            if(u>=8||v>=8)other+=signal(x,y,u,v);
        candidate[i].price-=other;
        insert(maximum_external,i,other);
    }
    for(int m=0;m<(1<<18);m++)charges[m]=surcharge(6,m&63,m>>6);
    for(phase=0;phase<=1;phase++){
        limit=phase==0?HALF/2:HALF-least_score;
        enumerate(0,~Bits(0),{~Bits(0),~Bits(0),~Bits(0)},0);
        cout<<"Quarter budget "<<limit<<" locally possible "<<scanned[phase]
            <<" after cut minima "<<eligible[phase]<<endl;
        if(!phase){
            check(!light.empty()&&least_score==40,"minimum burden");
            sort(light.begin(),light.end(),[](auto a,auto b){return a.value<b.value;});
        }
    }
    long long pairs=0;
    for(auto& entry:halves){
        auto& v=entry.second;
        sort(v.begin(),v.end());
        v.erase(unique(v.begin(),v.end()),v.end());
        pairs+=v.size();
    }
    cout<<"Cut-compatible "<<links<<", full-half test "<<assembled
        <<", oriented halves "<<pairs<<endl;
}

// Final quadrant. Use the original 16 by 16 coordinates. All sites out of
// reach must already be satisfied, and the remaining deficits are exact.
static vector<Point> active;
static Big power[64][3];
static Bits sources[128];
static int width(Big u){return number(Bits(u))+number(Bits(u>>64));}
static int index_first(Big u){return Bits(u)?least(Bits(u)):64+least(Bits(u>>64));}
static void setup_final(){
    vector<tuple<int,int,int,int>> order;
    for(int x=0;x<16;x++)for(int y=0;y<16;y++){
        int d=max(0,8-x)+max(0,8-y);
        if(d<=2)order.emplace_back(-d,30-x-y,x,y);
    }
    sort(order.begin(),order.end());
    check(order.size()==97,"final neighborhood");
    for(auto [d,k,x,y]:order){
        int a=int(active.size());
        active.emplace_back(x,y);
        for(int i=0;i<64;i++){
            int t=signal(x,y,15-i/8,15-i%8);
            if(t)sources[a]|=unit(i);
            for(int j=0;j<t;j++)power[i][j]|=Big(1)<<a;
        }
    }
}
static long long visits,triples,local_ok;
static bool solve(Big r,Big s,Big t,Bits freebits,int left){
    visits++;
    if(!r)return true;
    if(left==0||width(r)+width(s)+width(t)>19*left)return false;
    int a=index_first(r);
    Bits cand=sources[a]&freebits;
    while(cand){
        int k=least(cand);
        cand&=cand-1;
        freebits&=~unit(k);
        const Big* b=power[k];
        if(solve((r&~b[0])|(s&~b[1])|(t&~b[2]),(s&~b[0])|(t&~b[1]),
                 t&~b[0],freebits,left-1))return true;
    }
    return false;
}
static bool extend(Bits x,Bits y,Bits z,int n){
    int remain=n-number(x)-number(y)-number(z);
    if(remain<0)return false;
    int g[16][16]{};
    add_towers(g,x,false,false);
    add_towers(g,y,true,false);
    add_towers(g,z,false,true);
    for(int i=0;i<16;i++)for(int j=0;j<16;j++)
        if(max(0,8-i)+max(0,8-j)>2&&g[i][j]<3)return false;
    Big a=0,b=0,c=0;
    for(size_t k=0;k<active.size();k++){
        auto [i,j]=active[k];
        if(g[i][j]<3)a|=Big(1)<<k;
        if(g[i][j]<2)b|=Big(1)<<k;
        if(g[i][j]<1)c|=Big(1)<<k;
    }
    local_ok++;
    return solve(a,b,c,~Bits(0),remain);
}
static void control(const char* file){
    ifstream in(file);
    Bits part[4]{};
    for(int y=0;y<16;y++){
        string row;
        in>>row;check(row.size()==16,"board width");
        for(int x=0;x<16;x++){
            if(row[x]=='#')part[(x>=8)+2*(y>=8)]|=square(min(x,15-x),min(y,15-y));
            else check(row[x]=='.',"board alphabet");
        }
    }
    string extra;
    check(!(in>>extra),"trailing row");
    int g[16][16]{},n=0;
    for(int i=0;i<4;i++){
        add_towers(g,part[i],i&1,i&2);
        n+=number(part[i]);
    }
    check(n==53,"control size");
    for(auto& row:g)for(int s:row)check(s>=3,"control supply");
    bool found=false;
    for(int j=0;j<4;j++){
        Bits a=part[j],b=part[j^1],c=part[j^2];
        if(half_score(a,b)<=119&&half_score(transpose(a),transpose(c))<=119){
            check(extend(a,b,c,53),"missed 53-tower completion");
            found=true;break;
        }
    }
    check(found,"no admissible control cuts");
    cout<<"PASS positive control on 53-tower board"<<endl;
    local_ok=visits=0;
}
int main(int argc,char**argv)try{
    check(argc<=2,"usage: square16 [16.txt]");
    setup_final();
    if(argc==2)control(argv[1]);
    build_halves();
    for(const auto& p:halves){
        auto second=halves.find(transpose(p.first));
        if(second==halves.end())continue;
        for(Bits b:p.second)for(Bits c:second->second){
            triples++;
            check(!extend(p.first,b,transpose(c),52),"counterexample to lower bound");
        }
    }
    cout<<"All ordered triples "<<triples<<", locally feasible "<<local_ok
        <<", completion nodes "<<visits<<endl;
    check(scanned[0]==120546&&eligible[0]==12796&&scanned[1]==27114843
          &&eligible[1]==6366660&&links==110301&&assembled==14233,
          "quarter or join count differs");
    check(triples==455958&&local_ok==399668&&visits==1928559138,
          "completion count differs");
    cout<<"PASS at least 53 towers required"<<endl;
    return 0;
}catch(const exception& e){
    cerr<<"FAIL "<<e.what()<<endl;
    return 1;
}

// Strength four, independent walk for audit_local.py. The input uses
// Euclidean order, not the order of bits in the other star lists.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Word = unsigned __int128;
static Word bit(int i){ return Word(1)<<i; }
static int pop(Word m){return __builtin_popcountll(uint64_t(m))+__builtin_popcountll(uint64_t(m>>64));}
#define require(b) do { if(!(b)) throw runtime_error("failed: " #b); } while(0)
static Word read_mask(){
    string s; cin>>s; require(s.size()==85);
    Word m=0;
    for(int i=0;i<85;i++){
        require(s[i]=='0'||s[i]=='1');
        if(s[i]=='1')m|=bit(i);
    }
    return m;
}
struct Hash {
    size_t operator()(Word m)const{
        return uint64_t(m)^(uint64_t(m>>64)*0x9e3779b97f4a7c15ULL);
    }
};
struct Receiver{
    Word region;
    int payment[45];
    unordered_map<Word,int,Hash> adjust;
};
struct Lens{Word yes,no; int delta;};
static Receiver receiver[25];
static vector<Lens> flow;
static vector<int> live[86];
static int demand,target;
static Word volume=0;
static int supply[25],remaining[25];
static vector<pair<int,int>> effect[85];
static int64_t visits=0, equal_count=0;

static void exact(Word p, int cost, const vector<int>& events){
    for(int e:events) if((p&flow[e].yes)==flow[e].yes)cost+=flow[e].delta;
    if(cost<target) cerr<<"Violation cost "<<cost<<" mask "<<uint64_t(p>>64)<<"/"<<uint64_t(p)<<"\n";
    require(cost>=target);
    if(cost==target){
        equal_count++;
        for(int i=0;i<85;i++) cout<<((p&bit(i))?'1':'0');
        cout<<'\n';
    }
}

// Partition by the first additional occupied site servicing ONE deficient
// receiver. If none is deficient, include the all-vacant completion too.
static void walk(Word chosen,Word free,int depth,int forced){
    visits++;
    Word options=free;
    int few=86;
    bool deficit=false;
    int price=0;
    for(int v=0;v<25;v++){
        int s=supply[v];
        if(s<demand){
            if(s+remaining[v]<demand){volume+=bit(pop(free));return;}
            Word C=receiver[v].region & free;
            int n=pop(C);
            if(n<few){few=n; options=C;}
            deficit=true;
        }else if(s>demand){
            auto& R=receiver[v];
            int a=R.payment[s];
            if(s<6){
                auto it=R.adjust.find(chosen & R.region);
                if(it!=R.adjust.end())a=it->second;
            }
            price+=a;
        }
    }
    int deductions=0;
    auto& next=live[depth+1];
    next.clear();
    for(int k:live[depth]){
        auto r=flow[k];
        if((chosen&r.no)||(r.yes&~(chosen|free))) continue;
        if(!((r.no|r.yes)&free)){forced+=r.delta; continue;}
        next.push_back(k);
        deductions+=min(0,r.delta); // even mutually exclusive deductions
    }
    if(price+forced+deductions>target){volume+=bit(pop(free));return;}
    if(!deficit){
        exact(chosen,price+forced,next);
        volume++;
    }else{
        // No remaining contributor for the selected deficit is present.
        volume+=bit(pop(free^options));
    }
    Word restore=options;
    while(options){
        Word a=options&-options;
        int k=pop(a-1);
        options^=a; free^=a;
        for(auto [v,w]:effect[k]){remaining[v]-=w; supply[v]+=w;}
        walk(chosen|a,free,depth+1,forced);
        for(auto [v,w]:effect[k])supply[v]-=w;
    }
    while(restore){
        Word a=restore&-restore; restore^=a;
        for(auto [v,w]:effect[pop(a-1)])remaining[v]+=w;
    }
}
int main() try {
    cin>>demand;
    require(demand==3||demand==4);
    target=demand==3 ? 1200:960;
    int u=demand==3 ? 60:30;
    for(int v=0;v<25;v++){
        auto& R=receiver[v];
        string row;cin>>row;
        require(row.size()==85&&row[0]>'0');
        for(int k=0;k<85;k++){
            int w=row[k]-'0';
            require(w>=0&&w<=4);
            if(!w) continue;
            R.region|=bit(k);
            if(k==0)supply[v]+=w;
            else {remaining[v]+=w; effect[k].push_back({v,w});}
        }
        require(pop(R.region)==25&&supply[v]+remaining[v]==44);
        for(int s=demand+1;s<=44;s++)R.payment[s]=(240/u)*(u*supply[v]*(s-demand)/s);
        int n;cin>>n;
        for(int k=0;k<n;k++){
            Word m=read_mask();
            int w;cin>>w;
            require((m&R.region)==m&&w>=0&&w<=1200&&R.adjust.emplace(m,w).second);
        }
    }
    int n;cin>>n;
    require(n==(demand==3?2632:704));
    for(int i=0;i<n;i++){
        Word a=read_mask(), b=read_mask();
        int w;cin>>w;
        require((a&1)&&!(a&b)&&w>=-10000&&w<=10000);
        flow.push_back({a,b,w});
        live[0].push_back(i);
    }
    require(bool(cin));
    walk(1,bit(85)-2,0,0);
    require(volume==bit(84));
    cerr<<"Demand "<<demand<<" independent nodes "<<visits<<", 2^84 covered, "
        <<equal_count<<" equalities\n";
}

catch(const exception& e){cerr<<e.what()<<"\n";return 1;}

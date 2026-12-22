// A second exact check of shares.json by disjoint subcubes of the 40 free bits.
// Compile as C++17 and pass the path to the certificate as the sole argument.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using P=pair<int,int>;
using Mask=uint64_t;
static void need(bool b){ if(!b) throw runtime_error("certificate check failed"); }
P dif(P a,P b){return {a.first-b.first,a.second-b.second};}
int norm(P a){return abs(a.first)+abs(a.second);}
P tr(P a,int k){
    if(k&1)swap(a.first,a.second);
    return {k&2?-a.first:a.first,k&4?-a.second:a.second};
}
struct Input{
    ifstream in;
    Input(const char *f):in(f){need(bool(in));}
    char first(){in>>ws;return char(in.peek());}
    void expect(string s){for(char c:s){need(first()==c);in.get();}}
    int num(){int x;in>>x;need(bool(in)&&x>=-1000000&&x<=1000000);return x;}
    P point(){expect("[");int x=num();expect(",");int y=num();expect("]");return {x,y};}
};
static vector<P> pos;
static int indexof(P p){
    int j=int(find(pos.begin(),pos.end(),p)-pos.begin());
    need(j<41);return j;
}
Mask bit(int i){return Mask(1)<<i;}
static int unit, caps[13][8192];
static map<pair<int,Mask>,int> flow;
static void read_rows(Input& f,bool transfer){
    f.expect("[");
    while(f.first()!=']'){
        f.expect("[");P u=f.point();f.expect(",[");vector<P>A;
        while(f.first()!=']'){
            A.push_back(f.point());
            if(f.first()==']')break;
            f.expect(",");
        }
        f.expect("],");int w=f.num();f.expect("]");
        for(int k=0;k<8;k++)for(int rev=0;rev<=int(transfer);rev++){
            P shift=rev?u:P{0,0};
            int j=indexof(tr(rev?dif({0,0},u):u,k));
            Mask M=0;
            for(P a:A){
                int i=indexof(tr(dif(a,shift),k));
                need(!(M&bit(i)));
                M|=bit(i);
                if(transfer)need(norm(dif(pos[i],pos[j]))<=4);
            }
            need(M&bit(j));
            if(transfer){
                need(j>0&&(M&1));
                auto x=flow.emplace(make_pair(j,M),rev?-w:w);
                need(x.first->second==(rev?-w:w));
            }else{
                need(M<8192&&j<13&&0<=w&&w<=unit);
                // Apply to every superpattern, independently of the Python subset recursion.
                for(int z=0;z<8192;z++)if((z&M)==M)caps[j][z]=min(caps[j][z],w);
            }
        }
        if(f.first()==']')break;
        f.expect(",");
    }
    f.expect("]");
}
#ifndef READ_SHARES_ONLY
struct Rule{Mask yes,no;int value;};
static vector<Rule> edges;
static int pow3[14],state[13];
static vector<int> best[13];
static vector<pair<int,int>> touched[41];
static long long nodes,cut_infeasible,cut_paid,leaves;
static long long high=0;
// Ternary digit 0 unknown, 1 present, 2 absent. Max over exactly feasible
// completions of ONE receiving diamond, ignoring the other 12.
static void prepare(){
    pow3[0]=1;
    for(int i=1;i<=13;i++)pow3[i]=3*pow3[i-1];
    for(int i=0;i<13;i++)best[i].assign(pow3[13],-1);
    int valid=0;
    for(int z=0;z<8192;z++){
        int sig=0,total=0,s=0;
        for(int i=0;i<13;i++){
            if(z&bit(i)){
                sig+=3-norm(pos[i]);total+=caps[i][z];s+=pow3[i];
            }else s+=2*pow3[i];
        }
        if(sig<3)continue;
        need(total>=unit);valid++;
        for(int i=0;i<13;i++)if(z&bit(i))best[i][s]=caps[i][z];
    }
    for(int i=0;i<13;i++){
        for(int j=0;j<13;j++){
            // Receiver at -pos[i]. Offset pos[j] from it corresponds to
            // the actual tower position pos[j]-pos[i].
            touched[indexof(dif(pos[j],pos[i]))].push_back({i,pow3[j]});
            int h=pow3[j];
            int *a=best[i].data();
            for(int s=0;s<pow3[13];s+=3*h)
                for(int k=s;k<s+h;k++)a[k]=max(a[k+h],a[k+2*h]);
        }
        state[i]=pow3[i];
    }
    for(auto &p:flow){
        auto [j,yes]=p.first;
        Mask no=0,reverse=0;
        for(int i=0;i<41;i++){
            P v=dif(pos[i],pos[j]);
            if(yes&bit(i))reverse|=bit(indexof(v));
            else if(norm(v)<=4)no|=bit(i);
        }
        int k=indexof(dif({0,0},pos[j]));
        need(flow.at({k,reverse})==-p.second);
        edges.push_back({yes,no,p.second});
    }
    cout<<"Receivers "<<valid<<", directed transfers "<<edges.size()<<endl;
}
static void visit(Mask yes,Mask absent,int first){
    nodes++;
    long long sum=0,volume=1LL<<(41-first);
    for(int i=0;i<13;i++){
        int c=best[i][state[i]];
        if(c<0){cut_infeasible+=volume;return;}
        sum+=c;
    }
    // Sum every possible positive adjustment, and only forced negative ones.
    Mask unknown=((Mask(1)<<41)-1)^(yes|absent);
    for(auto &r:edges){
        if((r.yes&absent)||(r.no&yes))continue;
        if(r.value>0||!((r.yes|r.no)&unknown))sum+=r.value;
    }
    if(3LL*sum<=17LL*unit){
        high=max(high,sum);cut_paid+=volume;leaves++;return;
    }
    if(first==41){
        cerr<<"Violation "<<sum<<" at mask "<<yes<<endl;need(false);
    }
    for(auto [j,c]:touched[first])state[j]+=c;
    visit(yes|bit(first),absent,first+1);
    for(auto [j,c]:touched[first])state[j]+=c;
    visit(yes,absent|bit(first),first+1);
    for(auto [j,c]:touched[first])state[j]-=2*c;
}
int main(int argc,char **argv) try {
    need(argc==2);
    for(int r=0;r<=4;r++)for(int i=-r;i<=r;i++)for(int j=-r;j<=r;j++)
        if(abs(i)+abs(j)==r)pos.push_back({i,j});
    need(pos.size()==41);
    Input f(argv[1]);f.expect("{\"unit\":");unit=f.num();need(unit>0);
    for(auto &row:caps)fill(begin(row),end(row),unit);
    f.expect(",\"share\":");read_rows(f,false);
    f.expect(",\"transfer\":");read_rows(f,true);f.expect("}");f.in>>ws;need(f.in.eof());
    prepare();
    visit(1,0,1);
    cout<<"Nodes "<<nodes<<", bounded subcubes "<<leaves<<", largest accepted upper bound "<<high<<" / "<<unit<<endl;
    cout<<"Excluded locally "<<cut_infeasible<<" + bounded "<<cut_paid<<" = "<<cut_paid+cut_infeasible<<endl;
    need(cut_paid>0&&cut_paid+cut_infeasible==(1LL<<40));
    cout<<"PASS all 2^40 completions"<<endl;
    return 0;
} catch (const exception& e) {
    cerr<<"FAIL "<<e.what()<<endl;
    return 1;
}
#endif

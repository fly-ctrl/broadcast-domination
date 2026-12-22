// A second integer verification of the finite edge lower bound.
// Only use the original C++ decoder of the Section 12 share/flow data.
#define READ_SHARES_ONLY
#include "partition17.cpp"
#include <tuple>
using I=long long;
static I factor,levels[2];
static int prices[2][8192][13];
static map<tuple<int,P,Mask>,int> side;
static Mask reflect(Mask set,P by,int k){
    Mask t=0;
    for(int i=0;i<41;i++)if(set&bit(i))
        t|=bit(indexof(tr(dif(pos[i],by),k)));
    return t;
}
static void load(Input& r){
    r.expect("{\"factor\":");factor=r.num();need(factor==330);
    r.expect(",\"levels\":[");
    auto amount=[&](){int w;r.in>>w;need(r.in&&-50000000<w&&w<50000000);return w;};
    auto mask=[&](){Mask w;r.in>>w;need(r.in&&w&&w<bit(41));return w;};
    levels[0]=amount();r.expect(",");levels[1]=amount();
    need(20*levels[0]>=29*factor*unit&&10*levels[1]>=21*factor*unit);
    r.expect("],\"prices\":[");
    while(r.first()!=']'){
        r.expect("[");int c=r.num();r.expect(",");Mask z=mask();
        r.expect(",");P p=r.point();r.expect(",");int w=amount();r.expect("]");
        need((c==0||c==1)&&z<8192&&w>0&&(z&bit(indexof(p))));
        for(int j=0;j<13;j++)if(z&bit(j))
            need(pos[j].second>=0&&(!c||pos[j].first>=0));
        for(int k:{0,c?1:2}){
            int j=indexof(tr(p,k));
            int& a=prices[c][reflect(z,{0,0},k)][j];
            need(!a||a==w);a=w;
        }
        if(r.first()!=']')r.expect(",");
    }
    r.expect("],\"flow\":[");
    while(r.first()!=']'){
        r.expect("[");int h=r.num();r.expect(",");P d=r.point();
        r.expect(",");Mask z=mask();r.expect(",");int w=amount();r.expect("]");
        need(d!=P{0,0}&&(z&bit(indexof(d)))&&(z&1));
        for(int j=0;j<41;j++)if(z&bit(j))
            need(norm(dif(pos[j],d))<=4&&h+pos[j].second>=0);
        for(P p:{P{0,0},d})for(int k:{0,2}){
            int y=h+p.second;need(0<=y&&y<=3);
            P v=tr(p==d?dif({0,0},d):d,k);
            Mask s=reflect(z,p,k);
            int w1=p==d?-w:w;
            need(side.emplace(make_tuple(y,v,s),w1).first->second==w1);
        }
        if(r.first()!=']')r.expect(",");
    }
    r.expect("]}");r.in>>ws;need(r.in.eof());
    for(int c:{0,1}){
        int valid=0;
        for(int z=1;z<8192;z++){
            int sig=0;I total=0;bool ok=true;
            for(int j=0;j<13;j++)if(z&bit(j)){
                if(pos[j].second<0||(c&&pos[j].first<0)){ok=false;break;}
                sig+=3-norm(pos[j]);total+=prices[c][z][j];
            }
            if(!ok||sig<3)continue;
            valid++;need(total>=levels[c]);
        }
        cout<<(c?"Corner":"Side")<<" exact masks "<<valid<<" price "<<levels[c]<<endl;
    }
    cout<<"Side keys "<<side.size()<<endl;
}
// Each projection maps all still undecided local bits to a maximum
// by a ternary recursion. The next global bit is chosen adaptively.
struct Receiver{
    int delta[41]{},state=0,kind=-1,j=0;
    vector<int> high;
    int eval(int s){
        int& ref=high[s];if(ref!=-2)return ref;
        int a=0,b=1;
        for(int i=0;i<13;i++,b*=3){
            int digit=s/b%3;
            if(!digit){
                int none=eval(s+b),yes=eval(s+2*b);
                return ref=max(none,yes);
            }
            if(digit==2)a|=1<<i;
        }
        int sig=0;
        for(int i=0;i<13;i++)if(a&bit(i))sig+=3-norm(pos[i]);
        if(sig<3)return ref=-1;
        return ref=kind<0?int(factor*caps[j][a]):prices[kind][a][j];
    }
    void init(int i,int x,int y,Mask allowed){
        high.assign(1594323,-2);
        int k=x==0&&y>0?1:0;
        if(!min(x,y))kind=int(!x&&!y);
        j=indexof(tr(dif({0,0},pos[i]),k));
        int b=1;
        for(int a=0;a<13;a++,b*=3){
            P p=tr(pos[a],k);
            int q=indexof({p.first+pos[i].first,p.second+pos[i].second});
            delta[q]=b;
            if(!(allowed&bit(q)))state+=b;
            if(q==0)state+=2*b;
        }
    }
};
struct Transfer{int key;Mask yes,no;I w;};
struct Search{
    vector<Receiver> table;
    vector<Transfer> terms;
    Mask allowed=0;
    I excluded=0,safe=0,nodes=0;
    void add(int k,P v,Mask z,I cost){
        if(z&~allowed)return;
        Mask m=0;
        for(int j=0;j<41;j++)if(norm(dif(pos[j],v))<=4)m|=bit(j);
        need((m&z)==z);
        terms.push_back({41*k+indexof(v),z,(m&allowed)^z,cost});
    }
    void setup(int a,int b){
        for(int i=0;i<41;i++)if(pos[i].first>=-a&&pos[i].second>=-b)allowed|=bit(i);
        for(int i=0;i<13;i++)if(allowed&bit(i)){
            table.emplace_back();
            table.back().init(i,a+pos[i].first,b+pos[i].second,allowed);
        }
        for(auto &e:flow)add(0,pos[e.first.first],e.first.second,e.second*factor);
        for(auto &item:side){
            auto [l,v,z]=item.first;
            if(l==b)add(1,v,z,item.second);
            if(l==a)add(2,tr(v,1),reflect(z,{0,0},1),item.second);
        }
    }
    void go(Mask yes,Mask remaining){
        ++nodes;
        Mask absent=allowed^(remaining|yes);
        I volume=I(1)<<__builtin_popcountll(remaining);
        I upper=0;int freq[41]{};
        for(auto& r:table){
            int v=r.eval(r.state);
            if(v<0){excluded+=volume;return;}
            upper+=v;
            if(v)for(int i=1;i<41;i++)if(r.delta[i])freq[i]++;
        }
        // At most one transfer per key (rule family and displacement).
        I possible[123]{};
        for(const auto& f:terms){
            if((f.yes&absent)||(f.no&yes))continue;
            if(!((f.yes|f.no)&remaining))upper+=f.w;
            else possible[f.key]=max(possible[f.key],f.w);
        }
        for(I w:possible)upper+=w;
        if(3*upper<=17*factor*unit){safe+=volume;return;}
        need(remaining!=0);
        int k=-1;
        for(int i=1;i<41;i++)if((remaining&bit(i))&&(k<0||freq[i]>freq[k]))k=i;
        for(auto& r:table)r.state+=r.delta[k];
        go(yes,remaining^bit(k));
        for(auto& r:table)r.state+=r.delta[k];
        go(yes|bit(k),remaining^bit(k));
        for(auto& r:table)r.state-=2*r.delta[k];
    }
};
int main(int argc,char**argv) try{
    need(argc==3);
    for(int d=0;d<=4;d++)for(int x=-d;x<=d;x++)for(int y=-d;y<=d;y++)
        if(abs(x)+abs(y)==d)pos.emplace_back(x,y);
    Input f(argv[1]);
    f.expect("{\"unit\":");unit=f.num();need(unit==29952);
    for(auto& row:caps)fill(begin(row),end(row),unit);
    f.expect(",\"share\":");read_rows(f,false);
    f.expect(",\"transfer\":");read_rows(f,true);f.expect("}");f.in>>ws;need(f.in.eof());
    Input g(argv[2]);load(g);
    I total=0;
    for(int b=0;b<=3;b++)for(int a=b;a<=4;a++){
        Search s;s.setup(a,b);s.go(1,s.allowed^1);
        I assignments=I(1)<<(__builtin_popcountll(s.allowed)-1);
        need(s.safe&&s.safe+s.excluded==assignments);
        cout<<a<<" "<<b<<" nodes "<<s.nodes<<" assignments "<<assignments<<endl;
        total+=assignments;
    }
    cout<<"PASS "<<total<<" assignments over 14 boundary cases"<<endl;
    return 0;
}catch(const exception& e){
    cerr<<"FAIL "<<e.what()<<endl;return 1;
}

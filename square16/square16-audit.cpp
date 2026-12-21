// Second implementation of the quadrant proof in Sections 2-4 of square16.pdf.
// g++ -std=c++17 -O3 -march=native square16-audit.cpp -o audit
// No external data or solver. Run ./audit for the lower bound.
// Optionally pass 16.txt to test the supplied witness and completion routine.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
int bits(U a){return __builtin_popcountll(a);}
int first(U a){return __builtin_ctzll(a);}
int first(W a){return U(a)?first(U(a)):64+first(U(a>>64));}
template<class T> struct Digits{ // low and high planes of binary values 0..3
    T l=0,h=0;
    void put(int k,int v){
        if(v&1)l|=T(1)<<k;
        if(v&2)h|=T(1)<<k;
    }
    int at(int k) const{return ((l>>k)&1)+2*((h>>k)&1);}
    T positive()const{return l|h;}
    Digits sub(Digits y)const{
        T borrow=y.l&~l;
        T under=(y.h&~h)|(~(h^y.h)&borrow);
        return {(l^y.l)&~under,(h^y.h^borrow)&~under};
    }
};
int powerAt(int x,int y,int u,int v){return max(0,3-abs(x-u)-abs(y-v));}
int cell(U a,int x,int y){return (a>>(8*y+x))&1;}
U flip(U a){
    U b=0;
    for(int q=0;q<64;q++)if(a>>q&1)b|=U(1)<<(8*(q%8)+q/8);
    return b;
}
// Exhaust ALL outlines for a 6+1 or 16 bit boundary. For the second row,
// one bit is forced exactly where the first row falls short by one.
int minimumLoss(int n,int must,const int *d){
    int mask=(1<<(n+(n==6)))-1;
    int best=1000;
    for(int w=must;w<=mask;w=(w+1)|must){
        int score=bits((w^must)&((1<<n)-1));
        for(int j=0;j<n&&score<best;j++){
            int in=((w<<1)>>j&1)+2*(w>>j&1)+(w>>(j+1)&1);
            if(in+1<d[j]){score=1000;break;}
            score+=max(in-d[j],0);
        }
        best=min(best,score);
        if(!best)break;
    }
    return best;
}
int fees[262144];
int side(Digits<U> a, bool alongx){
    int id=0;
    for(int i=0;i<6;i++){
        int j=alongx?48+i:i*8+6;
        id|=a.at(j)<<i;
        id|=a.at(j+(alongx?8:1))<<(6+2*i);
    }
    return id;
}
struct Piece{U towers;int loss,edge;};
vector<Piece> light;
map<U,set<U>> halves;
Digits<U> castQ[64],other;
U can[64];
int price[64],smallest=1000;
long long seen,kept;
int fullLoss(U a,U b){
    int g[8][16]={};
    int lost=0;
    for(int y=0;y<8;y++)for(int x=0;x<16;x++){
        if(!cell(x<8?a:b,min(x,15-x),y))continue;
        for(int i=x-2;i<=x+2;i++)for(int j=y-2;j<=y+2;j++){
            int p=powerAt(x,y,i,j);
            if(i<0||i>=16||j<0)lost+=p;
            else if(j<8)g[j][i]+=p;
        }
    }
    int must=0,d[16]={};
    for(int y=0;y<8;y++)for(int x=0;x<16;x++){
        int r=3-g[y][x];
        if(r<=0)lost-=r;
        else if(y==7)d[x]=r;
        else if(y==6&&r==1)must|=1<<x;
        else return 1000;
    }
    if(lost>110)return 1000;
    return lost+minimumLoss(16,must,d);
}
struct Border{unsigned need,offer;int net;};
Border boundary(Piece a){
    unsigned need=0,offer=0;
    int net=-fees[a.edge];
    // Unary fields for two rows, with four bits per position.
    for(int i=0;i<6;i++){
        int j=(a.edge>>i)&1,k=(a.edge>>(6+2*i))&3;
        int x=cell(a.towers,7,i);
        int y=2*x+cell(a.towers,6,i)+cell(a.towers,7,i+1)+(i?cell(a.towers,7,i-1):0);
        need|=(8*j+(1<<k)-1)<<(4*i);
        offer|=(8*x+(1<<min(y,3))-1)<<(4*i);
        net+=x+y-j-k;
    }
    return {need,offer,net};
}
vector<Border> borders;
void pairUp(Piece a){
    auto u=boundary(a);
    for(size_t i=0;i<light.size();i++){
        Piece b=light[i];
        if(b.loss>min(a.loss,110-a.loss))break;
        auto v=borders[i];
        if((u.need&~v.offer)||(v.need&~u.offer))continue;
        if(a.loss+b.loss+u.net+v.net>110)continue;
        if(fullLoss(a.towers,b.towers)<=110){
            halves[a.towers].insert(b.towers);
            halves[b.towers].insert(a.towers);
        }
    }
}
void grow(U towers,U freeSet,Digits<U> deficit,int paid,int bound){
    int base=paid+bits(deficit.l)+2*bits(deficit.h)-192;
    if(base>bound)return;
    U missing=deficit.sub(other).positive(), options=freeSet;
    if(missing)options&=can[first(missing)];
    else{
        seen++;
        int edge=side(deficit,false);
        int cost=base+fees[edge]+fees[side(deficit,true)];
        if(cost<=bound){
            kept++;
            smallest=min(smallest,cost);
            Piece a{towers,cost,edge};
            if(bound==55)light.push_back(a);else pairUp(a);
        }
    }
    while(options){
        int k=first(options);U bit=U(1)<<k;
        freeSet^=bit; options^=bit;
        grow(towers|bit,freeSet,deficit.sub(castQ[k]),paid+price[k],bound);
    }
}
void setup(){
    for(int i=0;i<262144;i++){
        int d[6];
        for(int j=0;j<6;j++)d[j]=i>>(6+2*j)&3;
        fees[i]=minimumLoss(6,i&63,d);
    }
    for(int i=0;i<64;i++){
        int x=i%8,y=i/8,out=0;
        for(int a=x-2;a<=x+2;a++)for(int b=y-2;b<=y+2;b++){
            int v=powerAt(x,y,a,b);
            if(!v||a<0||b<0)continue;
            if(a>=8||b>=8)out+=v;
            else {castQ[i].put(b*8+a,v);can[b*8+a]|=U(1)<<i;}
        }
        price[i]=19-out;
        other.put(i,min(out,3));
    }
}
vector<pair<int,int>> cells;
Digits<W> cover[64];
U choices[128];
void prepareLast(){
    // Order targets by domain size and then row-major from the outside.
    for(int n=1;n<=13;n++)for(int s=0;s<=30;s++)for(int x=15;x>=0;x--){
        int y=s-x;
        if(y<0||y>15||max(x-7,0)+max(y-7,0)>2)continue;
        int count=0;for(int k=0;k<64;k++)count+=powerAt(x,y,k%8,k/8)>0;
        if(count!=n)continue;
        int pos=cells.size();
        cells.push_back({15-x,15-y});
        for(int i=0;i<64;i++){
            int v=powerAt(x,y,i%8,i/8);
            cover[i].put(pos,v);
            if(v)choices[pos]|=U(1)<<i;
        }
    }
    if(cells.size()!=97)throw runtime_error("target count");
}
long long nodes=0;
bool fillLast(Digits<W> d,int n,U allowed){
    nodes++;
    if(!d.positive())return true;
    if(n<=0)return false;
    int need=bits(U(d.l))+bits(U(d.l>>64))+2*(bits(U(d.h))+bits(U(d.h>>64)));
    if(need>19*n)return false;
    int k=first(d.positive());
    U options=choices[k]&allowed;
    while(options){
        int j=first(options);
        U bit=U(1)<<j;
        allowed^=bit; options^=bit;
        if(fillLast(d.sub(cover[j]),n-1,allowed))return true;
    }
    return false;
}
long long viable=0;
bool finish(U a,U b,U c,int n){
    n-=bits(a)+bits(b)+bits(c);
    if(n<0)return false;
    int signal[16][16]={};
    for(int x=0;x<16;x++)for(int y=0;y<16;y++){
        if(x>=8&&y>=8)continue;
        if(!cell(x>=8?b:y>=8?c:a,min(x,15-x),min(y,15-y)))continue;
        for(int i=max(0,x-2);i<=min(x+2,15);i++)
          for(int j=max(0,y-2);j<=min(y+2,15);j++)signal[i][j]+=powerAt(x,y,i,j);
    }
    for(int x=0;x<16;x++)for(int y=0;y<16;y++)
        if(max(8-x,0)+max(8-y,0)>2&&signal[x][y]<3)return false;
    viable++;
    Digits<W> d;
    for(size_t i=0;i<cells.size();i++){
        auto [x,y]=cells[i];
        d.put(i,max(0,3-signal[x][y]));
    }
    return fillLast(d,n,~U(0));
}
int main(int argc,char**argv){
    prepareLast();
    if(argc==2){
        ifstream in(argv[1]);string row;U q[4]={};int num=0;
        for(int y=0;y<16;y++){
            if(!(in>>row)||row.size()!=16||row.find_first_not_of(".#")!=string::npos)return 2;
            for(int x=0;x<16;x++)if(row[x]=='#'){
                num++;q[(x/8)+2*(y/8)]|=U(1)<<(min(x,15-x)+8*min(y,15-y));
            }
        }
        if(in>>row||num!=53)return 2;
        for(int i=0;i<16;i++)for(int j=0;j<16;j++){
            int total=0;
            for(int x=0;x<16;x++)for(int y=0;y<16;y++)
              if(cell(q[x/8+2*(y/8)],min(x,15-x),min(y,15-y)))total+=powerAt(x,y,i,j);
            if(total<3)return 2;
        }
        if(!finish(q[0],q[1],q[2],53))return 3;
        cout<<"53-tower witness and positive completion passed"<<endl;
        nodes=viable=0;
    }
    setup();
    for(int stage=0;stage<2;stage++){
        seen=kept=0;int bound=stage?110-smallest:55;
        grow(0,~U(0),{~U(0),~U(0)},0,bound);
        cout<<bound<<" scanned "<<seen<<" admitted "<<kept<<" min "<<smallest<<endl;
        if(!stage){
            if(light.empty())return 4;
            sort(light.begin(),light.end(),[](Piece a,Piece b){return a.loss<b.loss;});
            for(auto p:light)borders.push_back(boundary(p));
        }
    }
    cout<<"halves generated"<<endl;
    long long pairs=0,triples=0;
    for(auto& [a,bs]:halves){
        pairs+=bs.size();auto it=halves.find(flip(a));if(it==halves.end())continue;
        for(U b:bs)for(U d:it->second){
            triples++;
            if(finish(a,b,flip(d),52)){cerr<<"52-tower completion exists"<<endl;return 1;}
        }
    }
    cout<<"halves "<<pairs<<" triples "<<triples<<" viable "<<viable<<" nodes "<<nodes<<endl;
    cout<<"No completion at budget 52."<<endl;
}

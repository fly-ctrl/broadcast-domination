// A separate check of the strength-three demand-four lower bound.
// Compile alongside partition17.cpp, whose parser also handles the transfer table.
#define READ_SHARES_ONLY
#include "partition17.cpp"
using Count=long long;
struct Clause {Mask yes,no; int amount;};
static vector<Clause> edges[41];
static int weight[13][41];
static Mask scope[13];
static Count nodes,impossible,paid,tight;
static ofstream stars;
static void init(){
    for(int i=0;i<13;i++){
        int total=0;
        for(int j=0;j<41;j++){
            int a=max(0,3-norm(dif(pos[i],pos[j])));
            weight[i][j]=a;total+=a;
            if(a)scope[i]|=bit(j);
        }
        need(total==19);
    }
    for(auto &item:flow){
        auto [j,yes]=item.first;
        Mask lens=0,reverse=0;
        for(int i=0;i<41;i++){
            P q=dif(pos[i],pos[j]);
            if(norm(q)<=4)lens|=bit(i);
            if(yes&bit(i))reverse|=bit(indexof(q));
        }
        int back=indexof(dif({0,0},pos[j]));
        need(flow.at({back,reverse})==-item.second);
        edges[j].push_back({yes,lens^yes,-item.second});
    }
}
static void visit(Mask yes,Mask freebits){
    nodes++;
    Count volume=Count(1)<<__builtin_popcountll(freebits);
    Count lower=0;
    Mask branch=freebits;
    int minchoices=42,score[41]{};
    for(int j=0;j<13;j++){
        int s=0,extra=0;
        Mask unseen=scope[j]&freebits;
        for(Mask m=scope[j]&yes;m;m&=m-1)s+=weight[j][__builtin_ctzll(m)];
        for(Mask m=unseen;m;m&=m-1){
            int i=__builtin_ctzll(m);
            score[i]++;
            extra+=weight[j][i];
        }
        if(s+extra<4){impossible+=volume;return;}
        if(s<4){
            int k=__builtin_popcountll(unseen);
            if(k<minchoices){branch=unseen;minchoices=k;}
        }else lower+=unit*weight[j][0]*(s-4)/s;
    }
    Mask no=~(yes|freebits);
    for(int i=1;i<41;i++){
        if(no&bit(i))continue;
        // At most one transfer is active for tower i.
        int smallest=0;
        for(auto &f:edges[i]){
            if((f.yes&no)||(f.no&yes))continue;
            if(!((f.yes|f.no)&freebits)){smallest=f.amount;break;}
            smallest=min(smallest,f.amount);
        }
        lower+=smallest;
    }
    if(lower>unit){paid+=volume;return;}
    if(!freebits){
        if(lower<unit)cerr<<"Insufficient payment at mask "<<yes<<": "<<lower<<endl;
        need(lower==unit);
        tight++;stars<<yes<<'\n';return;
    }
    // Split a bit inside a deficient receiver first. Break ties by incidence.
    need(branch!=0);
    int k=__builtin_ctzll(branch);
    for(Mask m=branch;m;m&=m-1){
        int i=__builtin_ctzll(m);
        if(score[i]>score[k])k=i;
    }
    visit(yes,freebits^bit(k));
    visit(yes|bit(k),freebits^bit(k));
}
int main(int argc,char **argv)try{
    need(argc==3);
    for(int r=0;r<=4;r++)for(int x=-r;x<=r;x++)for(int y=-r;y<=r;y++)
        if(abs(x)+abs(y)==r)pos.push_back({x,y});
    Input in(argv[1]);
    in.expect("{\"unit\":");unit=in.num();need(unit==2520);
    in.expect(",\"transfer\":");read_rows(in,true);
    in.expect("}");in.in>>ws;need(in.in.eof());
    init();
    stars.open(argv[2]);need(bool(stars));
    visit(1,bit(41)-2);
    stars.close();need(bool(stars));
    cout<<"Nodes "<<nodes<<", ruled out "<<impossible<<", safe "<<paid
        <<", tight "<<tight<<endl;
    need(tight&&impossible+paid+tight==(Count(1)<<40));
    cout<<"PASS all 2^40 assignments"<<endl;
    return 0;
}catch(const exception& e){
    cerr<<"FAIL "<<e.what()<<endl;
    return 1;
}

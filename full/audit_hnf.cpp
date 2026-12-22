// Independent finite audit of G, H, I. Enumerate horizontal Hermite
// normal forms in the original Manhattan grid. No reduced-basis probes.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <stdexcept>
#include <vector>
using namespace std;
using HNF=array<int,3>; // generators (a,0), (b,g), 0<=b<a
static long long tested=0, survived=0, equalities=0, standards=0;
static void need(bool ok,const char* s){if(!ok)throw runtime_error(s);}
static int mod(int n,int d){return (n%d+d)%d;}

static HNF form(int x,int y,int u,int v){
    int d=abs(x*v-u*y);
    while(v!=0){
        int k=y/v;
        x-=k*u;y-=k*v;
        swap(x,u);swap(y,v);
    }
    if(y<0)x=-x,y=-y;
    int a=abs(u);
    need(a*y==d && d>0,"basis");
    return {a,mod(x,a),y};
}
static void include(set<HNF>& ans,int p,int q,int z,int w){
    need((p-q)%2==0&&(w-z)%2==0,"checkerboard");
    int x=(p+q)/2,y=(p-q)/2,u=(w-z)/2,v=-(z+w)/2;
    for(int s:{1,-1})for(int e:{1,-1}){
        ans.insert(form(s*x,e*y,s*u,e*v));
        ans.insert(form(s*y,e*x,s*v,e*u));
    }
}

// A vector at height j*g is shortest on that row if the horizontal
// displacement is the distance of j*b to a multiple of a.
static bool separated(int a,int b,int g,int bound){
    if(a<bound)return false;
    int x=0;
    for(int y=g;y<bound;y+=g){
        x+=b;if(x>=a)x-=a;
        if(y+min(x,a-x)<bound)return false;
    }
    return true;
}

// Check the entire a by g period via projections of the signal kernel.
// Height y+(j*g) of an offset is represented at abscissa x-j*b.
// Each offset contributes, even if previous offsets have the same image.
static bool covers(int a,int b,int g,int t,int r,int X=0,int Y=0,bool two=false){
    vector<int> row(a);
    for(int y=0;y<g;y++){
        fill(row.begin(),row.end(),0);
        for(int c=0;c<=int(two);c++){
            int u=c*X,h=c*Y;
            int j=(h-t-y)/g-1;
            for(;y+g*j<h+t;j++){
                int high=t-abs(y+g*j-h);
                if(high<=0)continue;
                int x=mod(u-b*j-high+1,a);
                for(int k=1-high;k<high;k++){
                    row[x]+=high-abs(k);
                    if(++x==a)x=0;
                }
            }
        }
        if(*min_element(row.begin(),row.end())<r)return false;
    }
    return true;
}

static set<HNF> prediction(int t,int r,int& best,int& standard){
    int D=2*t-r,C=4*t-r,m=r/2,M=C/2,e=C%2,N=M+2*e;
    int U=D*D+m*m-(r+m)%2,V=-1;
    for(int j=0;j<=N;j++)V=max(V,6*j*N-16*j*j-2*e*(M+1));
    best=max(U,V);
    set<HNF> expected;
    if(r==2){
        for(int k=0;k<=D;k+=2)include(expected,D,k,0,D);
    }else if(best==U){
        for(int q=r%2;q<=r;q+=2)for(int z=r%2;z+q<=r;z+=2)
            if(D*D+q*z==best)include(expected,D,q,z,D);
    }
    if(best==V)for(int j=0;j<=N;j++)
        if(6*j*N-16*j*j-2*e*(M+1)==best)
            include(expected,M+e-2*j,M+e-4*j,2*j-e,4*j-e);
    if(t==r)switch(t){
        case 3:include(expected,2,0,1,5);break;
        case 4:include(expected,4,0,1,5);include(expected,4,0,3,5);break;
        case 5:include(expected,4,0,1,7);break;
        case 15:include(expected,14,4,9,17);break;
        case 16:include(expected,15,5,10,18);break;
    }
    standard=0;
    for(int x=0;x<=D;x++)if(gcd(x,m)==1){
        int y=D-m-2*x;
        standard=max(standard,D*D+m*m-y*y);
    }
    if(r==12 && t%6==0)standard=D*D+24;
    if(e)standard=max(standard,V);
    else for(int j=0;j<=M;j++){
        if(gcd(M,j)==1)standard=max(standard,6*j*M-16*j*j);
        standard=max(standard,(M+1-2*j)*(4*j-2)+2*j*(M+1-4*j));
    }
    if(t==8 && r==8)standard=78;
    need(standard<=best && best%2==0 && standard%2==0,"formulas");
    return expected;
}

// A cheap necessary test in the original coordinates. For 24 sites
// (k*step,0), count all towers in rows (j*g) meeting the segment.
static bool strip(int a,int b,int g,int t,int r){
    int step=max(1,t/8), L=24*step, J=(t-1)/g;
    int val[25]={};
    int x=mod(-J*b,a);
    for(int j=-J;j<=J;j++){
        int h=t-abs(j)*g;
        int u=x;
        while(u-a> -h)u-=a;
        for(;u<L+h;u+=a){
            if(u+h<=step)continue;
            int first=u-h<=0?1:1+(u-h)/step;
            int last=min(24,(u+h-1)/step);
            for(int k=first;k<=last;k++)val[k]+=h-abs(u-k*step);
        }
        x+=b;
        if(x>=a)x-=a;
    }
    return *min_element(val+1,val+25)>=r;
}


static long long filtered=0;
static void audit(int t,int r,bool spacing){
    int lattice,standard,D=2*t-r;
    auto predicted=prediction(t,r,lattice,standard);
    // A closed 1-ball contributes five at positive integer level t-1.
    // In general the ball of radius n has 1+2n(n+1) grid sites.
    int mass=0;
    for(int n=t-r;n<t;n++)mass+=1+2*n*(n+1);
    int p=0;
    bool seen=false;
    set<HNF> found;
    for(int d=standard/2;d<=mass/r;d++){
        // The pair claim in Section 26. The least admissible spacing
        // is nondecreasing with index. Work with twice the excess.
        while(spacing && p<=D){
            int paid=0;
            for(int k=1;k<=r;k++){
                int width=D-max(p,abs(r+1-2*k));
                paid+=width*width;
            }
            if(paid<=2*(mass-r*d))break;
            p++;
        }
        need(p<=D,"short vector");
        for(int g=1;g<=d;g++){
            // Only primitive y-projection needs testing strictly below
            // the proposed best single lattice, including its standard rival.
            if(g>1 && 2*d<lattice)break;
            if(d%g!=0)continue;
            int a=d/g;
            tested+=a;
            for(int b=0;b<a;b++){
                if(spacing && !separated(a,b,g,p))continue;
                survived++;
                if(!strip(a,b,g,t,r))continue;
                filtered++;
                if(!covers(a,b,g,t,r))continue;
                need(2*d<=lattice,"larger lattice");
                if(2*d==lattice)found.insert({a,b,g});
                if(g==1){
                    need(2*d==standard,"larger standard");
                    seen=true;
                    standards++;
                }
            }
        }
    }
    need(seen && found==predicted && !found.empty(),"equality set");
    equalities+=found.size();
}

static void pairs(){
    int won=0,failed=0;
    for(int t=3;t<32;t++)for(int r=2;r<=t;r++){
        int C=4*t-r;if(C>=96)continue;
        int M=C/2,e=C%2,J=(3*M+e+4)/8,L=3*M+e-4*J;
        int best,stdIndex;
        prediction(t,r,best,stdIndex);
        if(J*L<=best)continue;
        int Y=J/2,X=2*M-2*J-Y;
        need(0<Y && Y<J,"cosets");
        bool ok=covers(L,mod(M-J,L),J,t,r,X,Y,true);
        need(ok!=(t==6 && r==6),"H small");
        if(ok)won++;else failed++;
    }
    need(won==19 && failed==1,"small pair count");
    cout<<"Two cosets: "<<won<<" gains and one exceptional shift\n";
}
int main(int argc,char** argv)try{
    bool spacing=argc==1;
    need(spacing || (argc==2 && string(argv[1])=="--no-spacing"),"use [--no-spacing]");
    if(!spacing)cout<<"Direct test without the pair or spacing bound"<<endl;
    int count=0;
    for(int t=3;t<=63;t++)for(int r=2;r<=t;r++){
        try{audit(t,r,spacing);}
        catch(...){cerr<<"At t="<<t<<" r="<<r<<"\n";throw;}
        if(t%10==0&&r==t) cerr<<t<<" tested "<<tested<<(spacing?" separated ":" unfiltered ")<<survived<<" strip "<<filtered<<endl;
        ++count;
    }
    cout<<count<<" pairs, HNF screened "<<tested<<(spacing?", after spacing ":", unfiltered ")<<survived
        <<", through strip "<<filtered<<", maximizing HNFs "<<equalities<<", best standard slopes "<<standards<<endl;
    pairs();
    cout<<"PASS original-coordinate lattice and standard classifications"<<endl;
}catch(const exception& e){cerr<<e.what()<<endl;return 1;}


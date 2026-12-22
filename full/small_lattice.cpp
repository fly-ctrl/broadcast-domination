// Direct finite scan of candidate single grid lattices for small strengths.
#include <iostream>
#include <set>
#include <array>
#include <numeric>
#include <stdexcept>
#include <algorithm>
#include <cstdlib>
using namespace std;
long long countall=0,secondary=0;
int candidate(int t,int r){
    int a=2*t-r,C=4*t-r,m=r/2,e=C%2,M=C/2,N=M+2*e,d=(3*N+8)/16;
    return max(a*a+m*m-((m+r)%2), 6*N*d-16*d*d-2*e*(M+1));
}
struct Lattice{
    int t,r,p,q,z,w,H;
    bool covers(int x,int y) const {
        if((x-y)%2)throw runtime_error("off grid");
        int grid=0;
        // At any contributing tower p*i-z*j,q*i+w*j both coordinate errors
        // are strictly less than t. Invert the basis, using overestimates.
        int u=w*x+z*y,v=p*y-q*x;
        int i0=u/H,i1=t*(w+z)/H+2,j0=v/H,j1=t*(p+q)/H+2;
        for(int i=i0-i1;i<=i0+i1;i++)for(int j=j0-j1;j<=j0+j1;j++){
            grid+=max(0,t-max(abs(i*p-j*z-x),abs(i*q+j*w-y)));
            if(grid>=r)return true;
        }
        return false;
    }
    bool broadcast() const {
        int x=(p-z)/2,y=(q+w)/2;
        if(!covers(x,y+abs(x-y)%2))return false;
        if(!covers(abs(w-t)%2,w-t))return false;
        x=-z/2;y=w/2;
        if(!covers(x+abs(x-y)%2,y))return false;
        if(!covers(0,2*(t/4)))return false;
        if(!covers(2*(t/4),0))return false;
        secondary++;
        // The box encloses 0, A, B, A+B and their entire convex hull.
        for(int i=0;i<=p+z;i++)for(int j=(p+i)%2;j<=q+w;j+=2)
            if(!covers(p-i,j))return false;
        return true;
    }
};
using Basis=array<int,4>;
// The predicted sets in the manuscript. Store only tuples with p<=t.
// For r>=3 and H2>=H1 we explicitly require each second-branch tuple
// to occur in this finite scan, including both choices at a rounding tie.
set<Basis> expected(int t,int r){
    int D=2*t-r,m=r/2,C=D+2*t,M=C/2,e=C%2,N=M+2*e;
    int best=candidate(t,r);
    set<Basis> wanted;
    if(D<=t)for(int q=r%2;q<=2*m;q+=2){
        if(D*D+q*(2*m-q)==best)wanted.insert({D,q,2*m-q,D});
    }
    for(int j=(3*N+7)/16;j<=(3*N+8)/16;j++){
        int p=M+e-2*j,q=p-2*j,z=2*j-e,w=z+2*j;
        if(p*w+q*z==best)wanted.insert({p,q,z,w});
    }
    if(t==r){
        if(t==3)wanted.insert({2,0,1,5});
        if(t==4){wanted.insert({4,0,1,5});wanted.insert({4,0,3,5});}
        if(t==5)wanted.insert({4,0,1,7});
        if(t==15)wanted.insert({14,4,9,17});
        if(t==16)wanted.insert({15,5,10,18});
    }
    return wanted;
}

// Verify the best standard pattern. Compute the proposed value by the
// arithmetic formula. Every candidate with larger determinant than
// the first family is then checked directly, regardless of its shape.
int closest(int a,int b,int m){
    int l=a/b,h=l+1;
    while(gcd(l,m)!=1)l--;
    while(gcd(h,m)!=1)h++;
    return a-l*b<=h*b-a?l:h;
}
void standard_check(){
    long long bases=0,orientable=0;
    int gains=0;
    secondary=0;
    for(int t=3;t<=63;t++)for(int r=3;r<=t;r++){
        int D=2*t-r,m=r/2,C=D+2*t,M=C/2,e=C%2,N=M+2*e;
        int x=closest(D-m,2,m),b=D-2*x;
        if(b<0||b>2*m)throw runtime_error("width");
        int A=D*D+b*(2*m-b);
        if(r==12&&t%6==0)A=D*D+24;
        int checkA=0;
        for(int u=r%2;u<=r;u+=2)for(int v=r%2;v+u<=r;v+=2){
            if(gcd((D-u)/2,(u+v)/2)==1)checkA=max(checkA,D*D+u*v);
        }
        if(A!=checkA)throw runtime_error("first family");
        int d=closest(3*N,16,e?1:M),i=closest(3*M+5,16,1);
        int B=6*N*d-16*d*d-2*e*(M+1);
        int E=e?0:(M+1-2*i)*(4*i-2)+(M+1-4*i)*2*i;
        int target=(t==8&&r==8)?78:max({A,B,E});
        int best=A;
        for(int p=1;p<=D;p++){
            int cost=0;
            for(int j=1;j<=r;j++){
                int side=D-max(p,abs(2*j-r-1));
                cost+=side*side;
            }
            int upper=(r*(3*D*D+r*r+2)-3*cost)/(3*r);
            if(upper<=A)continue;
            for(int q=p%2;q<=p;q+=2)for(int z=0;z<p;z++){
                int first=max(p,(A-q*z)/p+1);
                for(int w=first+((first+z)%2);p*w+q*z<=upper;w+=2){
                    if(p>t&&(w>D||p+q+z+w>C))continue;
                    bases++;
                    if(gcd((p-q)/2,(w+z)/2)!=1&&gcd((p+q)/2,(w-z)/2)!=1)continue;
                    orientable++;
                    int H=p*w+q*z;
                    if(Lattice{t,r,p,q,z,w,H}.broadcast())best=max(best,H);
                }
            }
        }
        if(target!=best)throw runtime_error("standard formula");
        gains+=(best>A);
    }
    cout<<"Standard screen: bases "<<bases<<", primitive projection "<<orientable
        <<", secondary scans "<<secondary<<", improvements on first family "<<gains<<endl;
    if(bases!=4115825||orientable!=3461544)throw runtime_error("standard counts");
    cout<<"PASS standard optimum for 3 <= r <= t <= 63"<<endl;
}

int main(){
    int tight=0;
    for(int t=3;t<=63;t++){
        for(int r=3;r<=t;r++){
            set<Basis> found;
            int a=2*t-r,L=candidate(t,r);
            int U=3*a*a+r*r+2;
            for(int p=1;p<=t;p++){
                // Pair claims with the shortest vector.
                int cost=0;
                for(int j=1;j<=r;j++){
                    int b=a-max(p,abs(2*j-r-1));
                    cost+=b*b;
                }
                if(3*cost>r*(U-3*L))continue;
                for(int q=p%2;q<=p;q+=2)for(int z=0;z<p;z++){
                    // First possible height with determinant at least L.
                    int u=max(p,(L-q*z+p-1)/p);
                    for(int w=u+((u+z)%2);3*(p*w+q*z)<=U;w+=2){
                        int H=p*w+q*z;
                        countall++;
                        if(Lattice{t,r,p,q,z,w,H}.broadcast()){
                            if(H!=L)throw runtime_error("strictly better lattice");
                            found.insert({p,q,z,w});
                        }
                    }
                }
            }
            if(found!=expected(t,r))throw runtime_error("unexpected equality list");
            tight+=int(found.size());
        }
    }
    cout<<"Bases "<<countall<<", secondary scans "<<secondary<<", optimal "<<tight<<endl;
    if(countall!=7179516||tight!=97)return 1;
    cout<<"PASS exclusion and complete equality lists for 3 <= r <= t <= 63"<<endl;
    standard_check();
}

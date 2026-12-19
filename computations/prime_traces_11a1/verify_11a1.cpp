// Reproduce the finite inequalities in the elliptic window addendum.
// C++17, GCC or Clang with signed 128-bit integers. Do not use -DNDEBUG.
#ifdef NDEBUG
#error "Assertions are required"
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <utility>
#include <vector>
#include <cstdlib>
using namespace std;
using Z = __int128_t;
using ll = long long;
constexpr int N = 10000000, primitive = 3;
#ifdef SECOND_MODULUS
constexpr int M=469762049, odd_factor=7; // 7*2^26 + 1
#else
constexpr int M=167772161, odd_factor=5; // 5*2^25 + 1
#endif
constexpr Z L = Z(1000000000)*1000000000; // 10^18 for logs
constexpr Z F = 1000000;
constexpr Z Q = L*F;                      // 10^24 for A
constexpr Z R = 10000000;                 // 10^7 for diagonal bounds
Z mag(Z x){return x<0?-x:x;}
int power(int x,int n) {
    int r=1;
    for(;n;n>>=1) {
        if(n&1) r=ll(r)*x%M;
        x=ll(x)*x%M;
    }
    return r;
}
void transform(vector<int>& a, bool inverse) {
    int n=int(a.size());
    assert((M-1)%n==0 && (n&(n-1))==0);
    for (int i=1,j=0;i<n;i++) {
        int b=n>>1;
        for(;j&b;b>>=1) j^=b;
        j^=b;
        if(i<j) swap(a[i],a[j]);
    }
    for(int m=2;m<=n;m*=2) {
        int w=power(primitive,(M-1)/m);
        if(inverse) w=power(w,M-2);
        for(int i=0;i<n;i+=m) {
            int v=1;
            for(int j=i;j<i+m/2;j++) {
                int u=a[j],b=ll(a[j+m/2])*v%M;
                int s=u+b, d=u-b;
                a[j]=s>=M?s-M:s;
                a[j+m/2]=d<0?d+M:d;
                v=ll(v)*w%M;
            }
        }
    }
    if(inverse) {
        int inv=power(n,M-2);
        for(int& x:a) x=ll(x)*inv%M;
    }
}
vector<int> coefficients() {
    for(int i=2;ll(i)*i<=M;i++) assert(M%i!=0);
    assert(power(primitive,(M-1)/2)!=1 && power(primitive,(M-1)/odd_factor)!=1);
    int length=1;
    while(length<2*N) length*=2;
    vector<pair<int,int>> euler{{0,1}};
    for(int j=1;j*(3*j-1)/2<N;j++) {
        for(int sign:{-1,1}) {
            int k=j*(3*j+sign)/2;
            if(k<N) euler.push_back({k,(j%2)?-1:1});
        }
    }
    // Product of Euler's series in q and q^11, truncated below degree N.
    vector<int> co(length);
    for(auto [a,x]:euler) for(auto [b,y]:euler) {
        if(a+11*b>=N) break;
        co[a+11*b]+=x*y;
    }
    for(int& x:co){assert(x>-M && x<M);if(x<0)x+=M;}
    transform(co,false);
    for(int& x:co) x=ll(x)*x%M;
    transform(co,true);
    return co; // a_p is coefficient p-1, from the prefactor q
}
Z logpart(int a,int b) {
    // a/b in [0,1/3]. Return a lower integer for L times 2 atanh(a/b).
    assert(a>=0 && 3*a<=b);
    Z z=L*a/b, z2=z*z/L, w=z, sum=0;
    for(int j=0;j<21;j++) {
        sum+=w/(2*j+1);
        w=w*z2/L;
    }
    return 2*sum;
}
Z logfloor(int p) {
    const static Z l2=logpart(1,3);
    int k=0;
    while((2<<k)<=p) k++;
    return k*l2+logpart(p-(1<<k),p+(1<<k));
}
struct Prime {int p,ap; Z l;};
vector<Prime> traces(const char *table) {
    auto co=coefficients();
    vector<bool> composite(N+1);
    vector<Prime> primes;
    ifstream input;
    if(table) {input.open(table);assert(input.good());}
    for(int p=2;p<=N;p++) if(!composite[p]) {
        if(ll(p)*p<=N) for(int j=p*p;j<=N;j+=p) composite[j]=true;
        int a=co[p-1]; if(a>M/2) a-=M;
        assert(ll(a)*a<=4LL*p);
        if(p<=100 && p!=11) {
            int np=1;
            for(int x=0;x<p;x++) for(int y=0;y<p;y++)
                np+=((y*y+y-x*x*x+x*x+10*x+20)%p==0);
            assert(a==p+1-np);
        }
        if(p==11) assert(a==1);
        if(table) {
            int r,c;
            assert((input>>r>>c) && r==p && c==a);
        }
        Z l=logfloor(p);
        assert(l>=0 && l<17*L);
        primes.push_back({p,a,l});
    }
    if(table) {string rest;assert(!(input>>rest));}
    assert(primes.size()==664579);
    return primes;
}
struct Change{int s,i,a,b;};
void upper(const vector<Prime>& primes) {
    // s=2x. Between adjacent events, U_approx=(A*x/Q+B/(L*x))/3.
    vector<Change> changes;
    for(int i=0;i<(int)primes.size();i++) {
        int p=primes[i].p;
        changes.push_back({p,i,4,-1});
        if(2*p<=N) changes.push_back({2*p,i,-5,5});
        if(4*p<=N) changes.push_back({4*p,i,1,-4});
    }
    changes.push_back({100,0,0,0});
    changes.push_back({N,0,0,0});
    sort(changes.begin(),changes.end(),[](Change a,Change b){return a.s<b.s;});
    Z A=0,B=0;
    int count=0, max_units=0,where=0;
    auto test=[&](int s){
        if(s<100) return;
        Z num=mag(A*s*s+4*B*F);
        Z den=6*s*Q;
        // Record a rigorous upper bound in units of 1/10000.
        Z units=num/(den/10000)+1;
        assert(units<=8099);
        if(units>max_units){max_units=(int)units;where=s;}
        count++;
    };
    for(size_t j=0;j<changes.size();) {
        int s=changes[j].s;
        test(s);
        do{
            Change h=changes[j++];
            auto v=primes[h.i];
            Z b=v.ap*v.l;
            A+=h.a*(b*F/(Z(v.p)*v.p)); // signed truncation toward zero
            B+=h.b*b;
        }while(j<changes.size() && changes[j].s==s);
        test(s);
    }
    cout<<"Endpoint checks (both sides): "<<count<<'\n'
        <<"Largest upper bound before log/truncation error: "
        <<max_units<<"/10000 at 2x="<<where<<'\n';
}
void lower(const vector<Prime>& primes) {
    int n=0;
    Z least=10000000;
    int where=0;
    for(int u=100;u<N;) {
        int v=min(N,17*u/16); // u <= 2x <= v
        assert(v>u);
        Z sum=0;
        auto i=lower_bound(primes.begin(),primes.end(),v/4,
                    [](const Prime& t,int x){return t.p<x;});
        for(;i!=primes.end() && i->p<u;i++) {
            Z p=i->p;
            // z = min(u/(2p), 2p/v). k_min = max(0,(4z-1/z)/3).
            Z a=u,b=2*p;
            if(Z(u)*v>4*p*p){a=2*p;b=v;}
            if(2*a<=b) continue;
            assert(a<=b);
            Z k=R*(4*a*a-b*b)/(3*a*b);
            Z d=R*abs(i->ap)*i->l/(p*L);
            assert(0<=k && k<=R && 0<=d && d<=2*R);
            sum+=(k*d)*(k*d);
        }
        assert(sum>R*R*R*R);
        Z units=sum/(R*R*R*R/10000);
        if(units<least){least=units;where=u;}
        u=v;
        n++;
    }
    cout<<"Diagonal blocks: "<<n<<'\n'<<"Smallest lower bound: "
        <<(ll)least<<"/10000 in block starting at 2x="<<where<<'\n';
}
int main(int argc,char** argv) {
    assert(argc<=2);
    auto p=traces(argc==2?argv[1]:nullptr);
    cout<<"Prime traces recomputed: "<<p.size()<<" through "<<N<<'\n';
    if(argc==2) cout<<"Supplied table agrees at every prime.\n";
    upper(p);
    lower(p);
    cout<<"PASS: |U(x)| < 81/100 and D(x)>1 on [50, 5000000].\n";
}

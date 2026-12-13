#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
// V_n mod mod for order m, via polynomial x^n mod (x^m-x^{m-1}-...-1)
ll vmod(int m, ll n, ll mod){
  if(n==0) return m%mod;
  ll res[32]={0}, base[32]={0}, tmp[64];
  res[0]=1%mod; if(m>1) base[1]=1%mod; else base[0]=1%mod;
  ll e=n;
  while(e){
    // multiply selected polys: we do generic lambda via loop over two cases
    for(int which=0;which<2;which++){
      if(which==0 && !(e&1)) continue;
      ll *a = (which==0)?res:base;
      ll *b = base;
      memset(tmp,0,sizeof(tmp));
      for(int i=0;i<m;i++) if(a[i]) for(int j=0;j<m;j++) if(b[j])
        tmp[i+j]=(tmp[i+j]+a[i]*b[j])%mod;
      for(int k=2*m-2;k>=m;k--) if(tmp[k]){
        ll coef=tmp[k]%mod;
        for(int i=0;i<m;i++) tmp[k-m+i]=(tmp[k-m+i]+coef)%mod;
      }
      memcpy(a,tmp,sizeof(ll)*m);
    }
    e>>=1;
  }
  ll ans=0;
  for(int i=0;i<m;i++){
    ll Vi = (i==0)? (m%mod) : (( (1LL<<i)-1)%mod);
    ans=(ans+res[i]*Vi)%mod;
  }
  return ans;
}
char *is_comp;
void sieve(ll N){ is_comp=calloc(N+1,1); for(ll p=2;p*p<=N;p++) if(!is_comp[p]) for(ll j=p*p;j<=N;j+=p) is_comp[j]=1; }
int is_composite(ll n){ return n>=4 && is_comp[n]; }
int main(int argc,char**argv){
  int m=atoi(argv[1]); ll N=atoll(argv[2]); int odd_only=atoi(argv[3]);
  sieve(N); int cnt=0;
  for(ll q=4;q<=N;q++){
    if(odd_only && q%2==0) continue;
    if(!is_composite(q)) continue;
    if(vmod(m,q,q)==1%q){ printf("%lld ",q); fflush(stdout); cnt++; }
  }
  printf("\ncount=%d m=%d N=%lld odd_only=%d\n",cnt,m,N,odd_only);
  return 0;
}

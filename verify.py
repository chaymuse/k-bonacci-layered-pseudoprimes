import sympy as sp

def V_seq(m, N):
    V=[0]*(N+1)
    V[0]=m
    for n in range(1,N+1):
        if n<=m: V[n]=2**n-1
        else: V[n]=sum(V[n-i] for i in range(1,m+1))
    return V

# 1 identity via Newton / recurrence initial check independent: power sums from companion matrix trace
import numpy as np
for m in range(2,9):
    # companion for x^m = x^{m-1}+...+1
    C=np.zeros((m,m),dtype=object)
    C[0,:]=1
    for i in range(1,m): C[i,i-1]=1
    P=np.eye(m,dtype=object)
    vals=[]
    for n in range(0,2*m+3):
        vals.append(int(np.trace(P)))
        P=P@C
    print(f"m={m} V0..V{2*m+2}={vals}  2^n-1 for 1..m ok={all(vals[n]==2**n-1 for n in range(1,m+1))}")

def Vmod(m,n,mod):
    # linear rec with Kitamasa / linear rec exponentiation via polynomial mod char poly
    # x^n mod (x^m-x^{m-1}-...-1), V_n = sum coeff_i * V_i, V0=m,V_i=2^i-1 (1<=i<m)
    if n==0: return m%mod
    # poly multiply mod char
    def mul(a,b):
        c=[0]*(2*m-1)
        for i,ai in enumerate(a):
            if ai:
                for j,bj in enumerate(b):
                    if bj: c[i+j]=(c[i+j]+ai*bj)%mod
        for k in range(2*m-2,m-1,-1):
            if c[k]:
                coef=c[k]
                # x^k = x^{k-m}*(x^{m-1}+...+1)
                for i in range(m):
                    c[k-m+i]=(c[k-m+i]+coef)%mod
        return c[:m]
    res=[1]+[0]*(m-1); base=[0,1]+[0]*(m-2) if m>1 else [1]
    e=n
    while e:
        if e&1: res=mul(res,base)
        base=mul(base,base); e>>=1
    V0=[m]+[2**i-1 for i in range(1,m)]
    return sum(res[i]*V0[i] for i in range(m))%mod

# sanity vs direct
for m in range(2,7):
    V=V_seq(m,60)
    assert all(Vmod(m,n,10**9+7)==V[n]%(10**9+7) for n in range(61)), m
print("Vmod sanity ok")

def is_prime(n):
    return sp.isprime(n)

# prime congruence
bad=[]
for m in range(2,11):
    for p in sp.primerange(2,500):
        if Vmod(m,int(p),int(p))!=1%p: bad.append((m,int(p),Vmod(m,int(p),int(p))))
print("prime Vp mod p !=1 cases m=2..10 p<500:",bad)

# pseudoprimes: composite q, V_q =1 mod q
for m in [2,3,4,5,6,7,8,10]:
    lst=[]; lst_odd=[]
    for q in range(4,20000):
        if is_prime(q): continue
        if Vmod(m,q,q)==1%q:
            lst.append(q)
            if q%2==1: lst_odd.append(q)
            if len(lst_odd)>=12: break
    print(f"m={m} pseudoprimes (all) first: {lst[:12]}  odd first12: {lst_odd[:12]}")

# Fermat base2 pseudoprimes (Poulet) odd composite 2^(q-1)=1 mod q
poulet=[q for q in range(9,5000,2) if not is_prime(q) and pow(2,q-1,q)==1][:12]
print("Poulet base-2 Fermat pseudoprimes:",poulet)

# check m>=q equivalence sample q=341 (11*31) m=2..12
for q in [341,561,705,2465]:
    print(f"q={q} factor={sp.factorint(q)} Vq mod q by m:",{m:Vmod(m,q,q) for m in range(2,13)})

# p expression
for p in [3,5,7,11,13,17,19]:
    val=p**(p-1)-(p**(p-1)-1)//(p-1)
    print(f"p={p} p^(p-1)-(p^(p-1)-1)/(p-1)={val} factor={sp.factorint(val)}")
for x in [3,5,7]:
    for n in [1,2,4,6]:
        val=x**n-(x**n-1)//(x-1)
        print(f"x={x} n={n} val={val} factor={sp.factorint(val)}")

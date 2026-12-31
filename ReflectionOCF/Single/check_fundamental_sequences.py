"""Test of the fundamental sequences of `ReflectionOCF/Single/FundamentalSequences.lean` (same rules, in Python).

usage: python check_fundamental_sequences.py N SET SECONDS     e.g.  7 0 55   or   5 k 55

All legal values of cost <= N are listed (SET: large atoms that get cost 1), and their collapses C(x, 0). For each limit v:
v[n] is legal, v[n] < v[n+1] < v, and v[n] passes the largest listed term below v. If the cofinality is a regular value, the same for v[x], for some x.
"""
import sys,time
sys.setrecursionlimit(100000)
from functools import cmp_to_key
# hash-consed terms
tab={}
class Tm:
    __slots__=('k','a','b','c','i')
def mkt(k,a=None,b=None,c=None):
    key=(k,a and a.i,b and b.i,c and c.i)
    t=tab.get(key)
    if t is None:
        t=Tm();t.k=k;t.a=a;t.b=b;t.c=c;t.i=len(tab)+1;tab[key]=t
    return t
Z=mkt(0)
def C(a,b): return mkt(1,a,b)
def A(a,b,c): return mkt(2,a,b,c)
ltm={}
def lt(x,y):
    if x is y or y.k==0: return False
    if x.k==0: return True
    if x.k==1 and y.k==2: return True
    if x.k==2 and y.k==1: return False
    key=(x.i,y.i); r=ltm.get(key)
    if r is not None: return r
    if x.k==2:
        r = lt(x.a,y.a) if x.a is not y.a else (lt(x.b,y.b) if x.b is not y.b else lt(x.c,y.c))
    else:
        a,b,a2,b2=x.a,x.b,y.a,y.b
        if a is a2: r=lt(b,b2)
        elif lt(a,a2): r= lt(b,y) and coh(y,a)
        else: r= not (lt(b2,x) and coh(x,a2))
    ltm[key]=r; return r
hm={}
def hull(k,s,x):
    if x.k==0: return True
    key=(k.i,s.i,x.i); r=hm.get(key)
    if r is not None: return r
    f=lambda a: hull(k,s,a) and (a.k!=1 or lt(a,s))
    if x.k==1: r= lt(x,k) or (f(x.a) and hull(k,s,x.b))
    else: r= f(x.a) and lt(x.b,s) and hull(k,s,x.b) and f(x.c)
    hm[key]=r; return r
def coh(k,x):
    if x.k==0: return True
    if x.k==1: return hull(k,x,x)
    return coh(k,x.a) and hull(k,x.b,x.b) and coh(k,x.c)
def least(a,b):
    return b is Z or a is Z or (b.k==1 and (b.a is a or (lt(a,b.a) and coh(b,a))))
lm={}
def legal(x):
    r=lm.get(x.i)
    if r is None:
        if x.k==0:r=True
        elif x.k==1:r=legal(x.a) and legal(x.b) and x.b.k!=2 and least(x.a,x.b)
        else: r=legal(x.a) and legal(x.b) and legal(x.c) and x.a is not Z and x.b is not Z and x.b.k!=2 and (x.c.k!=2 or lt(x.c.a,x.a))
        lm[x.i]=r
    return r
one=C(Z,Z); T=A(one,one,Z); Om=C(T,Z)
def num(x):
    n=0
    while x.k==1 and x.a is Z: x=x.b;n+=1
    return n if x is Z else None
def show(x):
    n=num(x)
    if n is not None: return str(n)
    if x is Om: return 'Ω'
    if x.k==1: return f"C({show(x.a)},{show(x.b)})"
    p='T' if x.a is one else f"T^({show(x.a)})"
    if x.b is not one: p+='·'+show(x.b)
    return p if x.c is Z else p+'+'+show(x.c)
def mx(x,y): return y if lt(x,y) else x
# nodes over base th
def nodes(th,x,acc):
    if x.k==0: return
    if x.k==2: nodes(th,x.a,acc);nodes(th,x.b,acc);nodes(th,x.c,acc);return
    if x.a is Z: nodes(th,x.b,acc);return
    if x in acc: return
    acc.add(x)
    if not lt(x,th): nodes(th,x.a,acc);nodes(th,x.b,acc)
def crit(t):
    th=t
    """the largest critical part"""
    acc=set(); nodes(th,t.a,acc); nodes(th,t.b,acc)
    m=t.b
    for d in acc:
        if lt(d,t): m=mx(m,d)
    return m
def fit(a,x):
    """least b with C(a,b)=C(a,x)"""
    if x.k==0 or a is Z: return x
    if least(a,x): return x
    if x.a is Z: return fit(a,x.b)
    if lt(x,C(a,fit(a,x.b))): return fit(a,x.b)
    m=x.b if False else Z
    acc=set(); nodes(x,x.a,acc); nodes(x,x.b,acc)
    for d in acc:
        if lt(d,x): m=mx(m,d)
    return fit(a,m)
def mk(a,x): return C(a,fit(a,x))
# active coefficient of an expression/argument: returns (kind, coef, rebuild)
#  'succ': a = a0+1 -> a0 ;  'top': rebuild(s) puts s at T position ; 'co': coefficient c limit, rebuild(c')
def tpow(e,c,r):
    """T^e*c + r with e possibly 0"""
    if c is Z: return r
    if e is Z: return c  # r must be 0
    return A(e,c,r)
def active(a):
    if a.k==1:
        if a.a is Z: return ('succ',a.b,None)
        return ('co',a,lambda x:x)
    e,c,r=a.a,a.b,a.c
    if r is not Z:
        k,p,f=active(r)
        if k=='succ': return (k,A(e,c,p),None)
        return (k,p,lambda x:A(e,c,f(x)))
    if not (c.k==1 and c.a is Z): return ('co',c,lambda x:tpow(e,x,Z))
    c0=c.b
    pre=lambda y: y if c0 is Z else A(e,c0,y)
    k,p,f=active(e)
    if k=='succ': return ('top',None,lambda s:pre(tpow(p,s,Z)))
    return (k,p,lambda x:pre(tpow(f(x),one,Z)))
def path(v):
    P=[v]
    while True:
        k,p,f=active(P[-1].a)
        if k=='co': P.append(p)
        else: return P,k
def seq(v,n):
    P,kind=path(v)
    m=[crit(t) for t in P]
    K=len(P)-1; tk=P[K]
    def up(x,i,stop):  # replace P[i] by x, go up to P[stop]
        while i>stop:
            i-=1; x=mk(active(P[i].a)[2](x),m[i])
        return x
    if kind=='succ':
        a0=active(tk.a)[1]; x=m[K]
        for _ in range(n+1): x=mk(a0,x)
        return up(x,K,0)
    j=K-1
    while j>=0 and not lt(P[j],tk): j-=1
    if j<0: return None  # regular cofinality
    f=active(tk.a)[2]
    c=P[j+1]
    fc=f(c)
    if lt(m[K],P[j]) and not lt(P[j].a,fc):   # tk collapses to P[j]
        x=C(Z,m[j])
        for q in range(n+1): x=up(x,K,j)
        return up(x,j,0)
    m0=mx(m[K],m[j])
    s=one
    for q in range(n+1):
        y=mk(f(s),m0)
        if q<n: s=up(y,K,j+1)
    return up(y,K,0)
def enum(N,atoms=()):
    ex=[[] for _ in range(N+1)]
    ex[0]=[Z]
    for k in range(1,N+1):
        out=[]
        for i in range(k):
            for a in ex[i]:
                for b in ex[k-1-i]:
                    t=C(a,b)
                    if b.k!=2 and least(a,b): lm[t.i]=True; out.append(t)
        for i in range(1,k):
            for a in ex[i]:
                for j in range(1,k-i+1):
                    for b in ex[j]:
                        if b.k==2: continue
                        for c in ex[k-i-j]:
                            if c.k!=2 or lt(c.a,a):
                                t=A(a,b,c); lm[t.i]=True; out.append(t)
        if k==1: out=[t for t in out if t not in atoms]+list(atoms)
        seen=set(ex[1]) if k>1 else set()
        ex[k]=[t for t in out if t not in seen]
    return ex
N=int(sys.argv[1]); nm=sys.argv[2]; LIM=float(sys.argv[3]); CAP=10**9
t0=time.time()
P=lambda e,c=one,r=Z:A(e,c,r)
TT=P(T); W=C(TT,Z); T1=A(one,one,one); W1=C(P(T1),Z); H=C(P(W),Z); H2=C(P(W,W),Z); T2=P(one,C(Z,one)); M=C(P(C(Z,one)),Z)
R=C(P(TT),Z); G=C(P(P(one,W)),Z); w0=C(one,Z)
AT={'0':(),'f':(W,H,T,P(W)),'g':(W1,W,T,TT,P(T1)),'h':(M,C(T,M),T,P(C(Z,one))),'i':(R,W,TT,T),'j':(W,G,P(P(one,W)),T,P(W)),'k':(H,H2,W,T),'l':(R,C(P(P(T,W)),Z),T,TT),'m':(W,C(P(T2),Z),T,T2),'n':(W1,C(P(W1),Z),T,P(W1)),'o':(M,C(P(one,M),Z),T,C(P(one,one,M),Z)),'p':(R,C(P(R),Z),T,TT,P(R))}[nm]
for t in AT: assert legal(t),show(t)
ex=enum(N,AT); al=list(dict.fromkeys(t for l in ex for t in l if t.k!=2))
# also collapse everything
al+= [t for t in dict.fromkeys(mk(x,Z) for l in ex for x in l) if t not in set(al)] if len(al)<200000 else []
al=list(dict.fromkeys(al))
key=cmp_to_key(lambda x,y:-1 if lt(x,y) else (1 if lt(y,x) else 0))
al.sort(key=key)
t1=time.time()-t0
import bisect,random
pos={t:i for i,t in enumerate(al)}
bad={};cnt={'w':0,'reg':0,'self':0};part='';hard=0
def add(e,*a): bad.setdefault(e,[]).append(a)
idx=list(range(1,len(al)))
if len(idx)>CAP: random.seed(5); idx=sorted(random.sample(idx,CAP))
random.seed(1); random.shuffle(idx)
def fsx(v,x):
    Pt,k=path(v); y=x
    for i in range(len(Pt)-2,-1,-1): y=mk(active(Pt[i].a)[2](y),crit(Pt[i]))
    return y
for q,i in enumerate(idx):
    v=al[i]
    if v.a is Z: continue
    if time.time()-t0>LIM: part=f'stopped after {q}';break
    w=al[i-1]; x=seq(v,0)
    if x is None:
        pi=path(v)[0][-1]
        if pi is v: cnt['self']+=1; continue
        cnt['reg']+=1
        if not lt(pi,v): add('dom>v',v,0,pi,None); continue
        j=pos.get(pi); 
        if j is None: j=bisect.bisect_left(al,key(pi),key=key)
        prev=None; xs=sorted(set([1,2,3,j//2,j-2,j-1]))
        for h in xs:
            if h<1 or h>=j: continue
            y=fsx(v,al[h])
            if not legal(y): add('Rillegal',v,h,al[h],y);break
            if not lt(y,v): add('Rnotless',v,h,al[h],y);break
            if prev is not None and not lt(prev,y): add('Rnotinc',v,h,al[h],y);break
            prev=y
        else:
            if not lt(w,prev) :
                # try successors of largest param
                y=fsx(v,C(Z,C(Z,al[j-1])))
                if not lt(w,y): add('Rcof',v,0,w,y)
        continue
    cnt['w']+=1; prev=None; done=False
    for n in range(0,N+4):
        x=seq(v,n)
        if not legal(x): add('illegal',v,n,w,x);break
        if not lt(x,v): add('notless',v,n,w,x);break
        if prev is not None and not lt(prev,x): add('notinc',v,n,w,x);break
        prev=x
        if lt(w,x):
            done=True
            if n>=2:break
    else:
        if not done: add('cof',v,n,w,x)
    if n>2: hard+=1
print('N',N,nm,'values',len(al),cnt,'hard',hard,{k:len(l) for k,l in bad.items()},part,round(t1,1),round(time.time()-t0,1))
for k,l in bad.items():
    l.sort(key=lambda q:len(show(q[0])))
    for v,n,w,x in l[:3]: print('  ',k,'v=',show(v)[:220],'n=',n,'w=',show(w)[:220],'x=',x and show(x)[:260])
sys.exit(1 if bad else 0)

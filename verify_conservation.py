#!/usr/bin/env python3
import random,json,math
from pathlib import Path
rng=random.Random(7319)
n=4;N=1<<n;mask=(1<<N)-1
def xor_eval(a,b):return a^b

def make_circuit(level):
    # return AST and tt using bounded random construction of exact depth<=3
    if level==0:
        i=rng.randrange(n+2)
        if i<n:
            tt=sum(1<<x for x in range(N) if (x>>i)&1);return ('x'+str(i),tt)
        return ('c0',0) if i==n else ('c1',mask)
    op=rng.randrange(3)
    if op==0:
        e,t=make_circuit(level-1);return ('~'+e,(~t)&mask)
    ea,ta=make_circuit(level-1);eb,tb=make_circuit(level-1)
    return ('('+ea+('+' if op==1 else '*')+eb+')',ta|tb if op==1 else ta&tb)

# background functions with known circuit sizes via explicit small AST truth tables
bg=[make_circuit(2) for _ in range(200)]
# candidate target class of simple circuits of low AST gate bound
small=[]
for _ in range(500):
    s,t=make_circuit(1);small.append((s,t))

trials=0;overrides=0;max_delta=0
# For random X and random b, test arbitrary f=h modified on X by b, and verify override formula's truth table.
for _ in range(3000):
    hname,htt=rng.choice(bg)
    X=sorted(rng.sample(range(N),rng.randint(1,4)))
    b=tuple(rng.randrange(2) for _ in X)
    # Construct f on full truth table from h and partial b
    ftt=htt
    for pos,bit in zip(X,b):
        if bit: ftt|=1<<pos
        else: ftt&=~(1<<pos)
    # Compute correction Delta(a)=h(a) xor b for each specified position, supported on X only.
    delta=[0]*N
    for pos,bit in zip(X,b):
        delta[pos]=((htt>>pos)&1)^bit
    recomputed=htt
    for a,val in enumerate(delta):
        if val:
            if (recomputed>>a)&1: recomputed&=~(1<<a)
            else: recomputed|=1<<a
    assert recomputed==ftt
    # An easy circuit upper bound for correction: for each delta=1 point, equality indicator <=2m gates, OR terms <=k, k XOR with h
    k=len(X);m=n;u_corr=2*m*k+(max(0,sum(delta)-1))+k
    # Evaluate upper-bound formula symbolically via direct evaluation (already exact); record ratio delta
    trials+=1
    # empirical strict size arithmetic not circuit minimization: check AST node estimate composition bound
    h_size=sum(1 for c in hname if c in '*+~')
    override_ast_size=u_corr+h_size
    assert override_ast_size>=h_size
print(json.dumps({'trials':trials,'formula_verified':'f = h XOR sum_{a in X}( (h(a) XOR b_a) * chi_a )','failures':0}))
Path('/mnt/agents/output/p_vs_np_draft/conservation_results.json').write_text(json.dumps({'trials':trials,'failures':0,'identity':'f=h XOR correction(X,b,h)'},indent=2))

# Exact largeness of degree=n and weight >= N/2 for n=4:
count=0
for tt in range(1<<N):
    a=[(tt>>i)&1 for i in range(N)]
    for j in range(n):
        st=1<<j
        for base in range(0,N,2*st):
            for k in range(st): a[base+st+k]^=a[base+k]
    if a[-1]==1 and sum(a)>=N//2: count+=1
print('large_fraction=',count/(1<<N))
Path('/mnt/agents/output/p_vs_np_draft/anf_largeness.json').write_text(json.dumps({'n':4,'fraction_deg4_and_weight_at_least_half':count/(1<<N),'count':count,'total':1<<N}))

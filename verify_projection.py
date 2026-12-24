#!/usr/bin/env python3
import itertools,json,math
from pathlib import Path
out=Path(__file__).resolve().parent/'projection_results.json'

def circuits_tt(n,max_size):
    N=1<<n; mask=(1<<N)-1; pool={0:[]}
    for i in range(n):
        tt=sum(1<<x for x in range(N) if (x>>i)&1)
        pool[0].append((str(i),tt))
    pool[0]+=[('0',0),('1',mask)]
    for sz in range(1,max_size+1):
        p=[]
        for child,tt in pool[sz-1]: p.append(('N'+child,(~tt)&mask))
        for a in range(sz):
            for ea,ta in pool[a]:
                for eb,tb in pool[sz-1-a]:
                    p.append(('('+ea+'&'+eb+')',ta&tb));p.append(('('+ea+'|'+eb+')',ta|tb))
        pool[sz]=p
    return [c for sz in range(max_size+1) for c in pool[sz]],mask

rows=[]
n=4;N=1<<n
for s in [1,2,3]:
    circuits,mask=circuits_tt(n,s)
    # deduplicate circuit truth tables for functional projection size, while also counting ASTs
    fset=sorted(set(tt for _,tt in circuits))
    passed=0;total=0;k_needed=[]
    # test subsets X of size k up to min(4,N) and all assignments b; verify existence and support tradeoff
    for k in range(1,5):
        ok_k=False;success_count=0
        for X in itertools.combinations(range(N),k):
            projs={tuple((tt>>x)&1 for x in X) for tt in fset}
            # search b outside projections
            found=None
            for b in itertools.product([0,1],repeat=k):
                if b not in projs:
                    found=b;break
            if found is not None:
                ok_k=True
                # zero-extended f
                ftt=0
                for x,bit in zip(X,found):
                    if bit: ftt|=1<<x
                # easy circuit: equality indicators for each set-bit position, OR together
                supp=[x for x,bit in zip(X,found) if bit]
                # each equality to fixed vector on n vars uses n-1 AND gates plus literals; rough upper bound 2*n per supported point + (|supp|-1)
                ubound=len(supp)*(2*n)+(max(0,len(supp)-1))
                # direct brute verify no small circuit computes ftt and easy circuit formula evaluates to ftt
                easy_ok=all(((ftt>>a)&1)==(1 if any(all(((a>>j)&1)==((p>>j)&1) for j in range(n)) for p in supp) else 0) for a in range(N))
                no_small=all(ftt!=tt for tt in fset)
                if easy_ok and no_small:
                    passed+=1;success_count+=1
                total+=1
        rows.append({'s':s,'k':k,'tested_X_count':int(math.comb(N,k)),'successful_pairs':success_count,'found_success_for_k':ok_k})
    # compute minimum k that succeeds among tested coordinate sets
    min_k=next((k for k in range(1,5) if any(r.get('s')==s and r.get('k')==k and r.get('found_success_for_k') for r in rows)),None)
    rows.append({'s_summary':s,'functional_classes':len(fset),'syntactic_asts':len(circuits),'min_k_success':min_k})

res={'note':'finite exhaustive test of projection avoidance on fan-in-2 AND/OR/NOT circuits over n=4 variables','summary':[r for r in rows if 's_summary' in r],'details':[r for r in rows if 's_summary' not in r]}
out.write_text(json.dumps(res,indent=2))
print(json.dumps(res['summary'],indent=2))

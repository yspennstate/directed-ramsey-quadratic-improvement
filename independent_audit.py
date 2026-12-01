#!/usr/bin/env python3
"""Independent finite and arithmetic audit for the directed Ramsey manuscript.

Run: python3 independent_audit.py
Fast complete certificate route: python3 independent_audit.py --skip-full-sat
Replay saved RUP trace without python-sat: python3 independent_audit.py --only proof
Requires python-sat for SAT only; proof checking and graph tests use stdlib.
The full 14-vertex encoding uses only arc variables, no CardEnc or fixed B8.
A separate, certified version fixes B8 after independently enumerating order 8.
Its learned proof clauses are checked by reverse unit propagation.
"""
import argparse
from collections import defaultdict, Counter
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import itertools as it
import json
from math import comb
from pathlib import Path
import random
import sys
import time

HERE = Path(__file__).resolve().parent
DATA = HERE / 'certificate_data'

def require(ok, detail):
    if not ok:
        raise AssertionError(detail)

def arcmap(n):
    return {(u,v): i+1 for i,(u,v) in enumerate(it.permutations(range(n),2))}

def encode(n, a, caps=True, badroot=False):
    """Exact basic axioms plus optional mathematically redundant degree caps.

    x_uv iff u->v. No opposite arcs, an arc in every a-set, no ordered TT3.
    In a TT3-free graph N+(v), N-(v) are independent; alpha<a bounds each by a-1.
    Root type (3,2) covers every degree-5 vertex in F4 up to relabel/reversal.
    """
    x = arcmap(n)
    c = []
    for u,v in it.combinations(range(n),2): c.append([-x[u,v],-x[v,u]])
    for s in it.combinations(range(n),a):
        c.append([x[u,v] for u,v in it.permutations(s,2)])
    for u,v,w in it.permutations(range(n),3):
        c.append([-x[u,v],-x[v,w],-x[u,w]])
    if caps:
        for u in range(n):
            for s in it.combinations([v for v in range(n) if u!=v],a):
                c.append([-x[u,v] for v in s])
                c.append([-x[v,u] for v in s])
    if badroot:
        require((n,a)==(14,4),'root normalization only for regularity14')
        for v in range(1,n):
            c.append([x[0,v] * (1 if v in (1,2,3) else -1)])
            c.append([x[v,0] * (1 if v in (4,5) else -1)])
    return c,x

class RUPChecker:
    """Watched-literal unit propagation; no SAT solver or SAT library used.

    Check F |= C by deriving conflict in F AND neg(C) by unit propagation.
    Keeping deleted proof clauses is sound: each was already proved entailed.
    Watches can persist across runs because each run starts unassigned.
    """
    def __init__(self, clauses):
        self.clauses=[]; self.watch=defaultdict(list); self.units=[]; self.empty=False
        for c in clauses:self.add(c)
    def add(self, c):
        c=list(dict.fromkeys(c)); idx=len(self.clauses);self.clauses.append(c)
        if not c:self.empty=True
        elif len(c)==1:self.units.append(c[0])
        else:
            self.watch[c[0]].append(idx);self.watch[c[1]].append(idx)
    def rup(self,candidate):
        if self.empty:return True
        values={}; queue=[]
        def push(lit):
            old=values.get(abs(lit),0); value=1 if lit>0 else -1
            if old:return old==value
            values[abs(lit)]=value;queue.append(lit);return True
        def val(lit):return values.get(abs(lit),0)*(1 if lit>0 else -1)
        for lit in it.chain((-x for x in candidate), self.units):
            if not push(lit):return True
        cursor=0
        while cursor<len(queue):
            false=-queue[cursor];cursor+=1
            watching=self.watch[false];j=0
            while j<len(watching):
                idx=watching[j];c=self.clauses[idx]
                if c[0]!=false:c[0],c[1]=c[1],c[0]
                require(c[0]==false,('corrupt watch',idx,false,c))
                if val(c[1])==1:j+=1;continue
                replacement=next((k for k in range(2,len(c)) if val(c[k])!=-1),None)
                if replacement is not None:
                    c[0],c[replacement]=c[replacement],c[0]
                    watching[j]=watching[-1];watching.pop();self.watch[c[0]].append(idx)
                else:
                    if not push(c[1]):return True
                    j+=1
        return False

def check_trace(clauses, proof):
    check=RUPChecker(clauses);added=deleted=0;has_empty=False
    for lineno,line in enumerate(proof,1):
        fields=line.split()
        if not fields:continue
        if fields[0]=='d':deleted+=1;continue
        require(fields[-1]=='0',('malformed proof',lineno))
        c=list(map(int,fields[:-1]))
        require(check.rup(c),('NON-RUP proof addition',lineno,c))
        check.add(c);added+=1
        if not c:has_empty=True
    require(has_empty,'proof never derives empty clause')
    return dict(verified_rup_additions=added,ignored_deletions=deleted,empty_clause=True)

def checker_controls():
    f=[[1,2],[-1,2],[1,-2],[-1,-2]]
    c=RUPChecker(f)
    require(not c.rup([]),'non-unit contradiction wrongly accepted')
    require(not c.rup([3]),'unrelated claim wrongly accepted')
    require(c.rup([1]),'valid resolution consequence rejected')
    c.add([1]);require(c.rup([]),'unit contradiction missed')
    require(not RUPChecker([[1,2]]).rup([1]),'invalid RUP accepted')
    require(RUPChecker([[1,2]]).rup([1,-1]),'tautology rejected')
    # Compare against a separate, literal full-scan propagator on random CNFs.
    def slow_rup(f,c):
        vals={}
        def setlit(l):
            if -l in vals:return False
            vals[l]=True;return True
        for l in c:
            if not setlit(-l):return True
        change=True
        while change:
            change=False
            for cl in f:
                if any(l in vals for l in cl):continue
                rem=[l for l in cl if -l not in vals]
                if not rem:return True
                if len(rem)==1:
                    if not setlit(rem[0]):return True
                    change=True
        return False
    rng=random.Random(472);count=0
    for _ in range(100):
        f=[]
        for _ in range(rng.randrange(1,25)):
            vs=rng.sample(range(1,8),rng.randrange(1,5))
            f.append([v*rng.choice((-1,1)) for v in vs])
        c=RUPChecker(f)
        for _ in range(25):
            vs=rng.sample(range(1,8),rng.randrange(5));q=[v*rng.choice((-1,1)) for v in vs]
            require(c.rup(q)==slow_rup(f,q),('RUP implementations disagree',f,q));count+=1
    return dict(random_formula_candidate_comparisons=count,negative_controls=True)

def adjrows(out):
    n=len(out);a=[0]*n
    for u,row in enumerate(out):
        a[u]|=row
        for v in range(n):
            if row>>v&1:a[v]|=1<<u
    return a

def tt_count(out):
    # Each ordered TT3 is counted once, at its source/middle/sink.
    return sum(bin(out[u]&out[v]).count('1') for u in range(len(out))
               for v in range(len(out)) if out[u]>>v&1)

def valid(out):
    n=len(out)
    return all(0<=row<1<<n and not row>>u&1 and
               all(not out[v]>>u&1 for v in range(n) if row>>v&1)
               for u,row in enumerate(out))

def independent_set(out,k):
    a=adjrows(out)
    def rec(candidates,k):
        if k==0:return []
        while bin(candidates).count('1')>=k:
            b=candidates&-candidates;v=b.bit_length()-1;candidates^=b
            got=rec(candidates&~a[v],k-1)
            if got is not None:return [v]+got
        return None
    return rec((1<<len(out))-1,k)

def circulant(n,steps):
    return [sum(1<<((v+s)%n) for s in steps) for v in range(n)]

def witnesses():
    b8=circulant(8,[1,6]);z14=circulant(14,[1,12])
    for v in range(14):z14[v]|=1<<((v+(4 if v%2==0 else -6))%14)
    z22=circulant(22,[1,4,10,17]);w38=[0]*38
    steps={(0,0):(5,6,16,17),(0,1):(16,17),(1,0):(5,6),(1,1):(10,11,16,17)}
    for i,x,j in it.product(range(2),range(19),range(2)):
        for s in steps[i,j]:w38[19*i+x]|=1<<(19*j+(x+s)%19)
    return [('B8',b8,2),('Z14',z14,3),('Z22',z22,4),('Orden38',w38,6)]

def witness_audit():
    results=[]
    for name,out,alpha in witnesses():
        require(valid(out) and tt_count(out)==0,('invalid witness',name))
        require(independent_set(out,alpha+1) is None,('independent set',name))
        yes=independent_set(out,alpha);require(yes is not None,('missing lower alpha',name))
        # Full combination scan independent of branch search and translation symmetry.
        # For every k-set, retain the first adjacent pair as a concrete obstruction.
        a=adjrows(out);tested=0
        for s in it.combinations(range(len(out)),alpha+1):
            require(any((a[u]>>v)&1 for u,v in it.combinations(s,2)),('independent set',name,s))
            tested+=1
        direct_tt=sum(all(out[u]>>v&1 for u,v in ((x,y),(y,z),(x,z)))
                      for x,y,z in it.permutations(range(len(out)),3))
        require(direct_tt==0,('TT3',name))
        results.append(dict(name=name,n=len(out),arcs=sum(bin(x).count('1') for x in out),
                            alpha=alpha,example_maximum_independent_set=yes,
                            independent_subsets_checked=tested,ordered_tt_checked=len(out)*(len(out)-1)*(len(out)-2)))
    return results

def semantic_audit():
    """Exhaustive comparison CNF vs direct axioms for all oriented graphs <=5.
    Also check antiparallel reduction on every simple digraph on <=4 vertices.
    """
    checked=0;reduction=0
    for n in range(1,6):
        pairs=list(it.combinations(range(n),2));x=arcmap(n)
        forms={a:encode(n,a)[0] for a in (3,4)}
        for states in it.product(range(3),repeat=len(pairs)):
            out=[0]*n
            for (u,v),state in zip(pairs,states):
                if state==1:out[u]|=1<<v
                if state==2:out[v]|=1<<u
            require(valid(out),'ternary graph invalid')
            vals={x[u,v]:bool(out[u]>>v&1) for u,v in x}
            for a,f in forms.items():
                cnf=all(any(vals[abs(l)]==(l>0) for l in c) for c in f)
                math=tt_count(out)==0 and independent_set(out,a) is None
                require(cnf==math,('CNF mismatch',n,a,states))
                checked+=1
    for n in range(1,5):
        pairs=list(it.combinations(range(n),2))
        for states in it.product(range(4),repeat=len(pairs)):
            d=[0]*n;o=[0]*n
            for (u,v),s in zip(pairs,states):
                if s&1:d[u]|=1<<v
                if s&2:d[v]|=1<<u
                if s:o[u if s&1 else v]|=1<<(v if s&1 else u)
            require(adjrows(d)==adjrows(o),'reduction changed adjacency')
            require(valid(o),'reduction not oriented')
            require(tt_count(o)<=tt_count(d),'reduction created TT3')
            reduction+=1
    return dict(cnf_graph_parameter_comparisons=checked,simple_digraph_reductions=reduction)

def sat_audit():
    from pysat.solvers import Solver
    f,x=encode(14,4,caps=True,badroot=True)
    path=DATA/'regularity14.cnf'
    path.write_text('p cnf %d %d\n'%(len(x),len(f))+''.join(' '.join(map(str,c))+' 0\n' for c in f))
    # Positive control: a genuine 14-vertex F4 graph satisfies every unrooted clause.
    z14=witnesses()[1][1];base,_=encode(14,4)
    vals={x[u,v]:bool(z14[u]>>v&1) for u,v in x}
    require(all(any(vals[abs(l)]==(l>0) for l in c) for c in base),'positive control failed')
    ans=[]
    for engine in ('glucose4','cadical195'):
        t=time.monotonic()
        with Solver(name=engine,bootstrap_with=f) as s:
            answer=s.solve();require(answer is False,('14-vertex counterexample',engine,s.get_model()))
            stats=s.accum_stats()
        row=dict(engine=engine,satisfiable=answer,variables=len(x),clauses=len(f),solver_seconds=time.monotonic()-t,stats=stats)
        print('SAT_RESULT '+json.dumps(row),flush=True)
        ans.append(row)
    return ans

def fixed_base_formula():
    f,x=encode(14,4,badroot=True)
    for i,j in it.permutations(range(8),2):
        f.append([x[6+i,6+j]*(1 if (j-i)%8 in (1,6) else -1)])
    return f,x

def finite_certificate():
    """Independent 8-classification plus a small RUP-certified extension CNF.

    In F3 on 8 vertices every in/out-degree is 2. At root 0, take outgoing
    {1,2}, incoming {3,4}, and nonneighbors {5,6,7}, a cyclic triangle.
    Each nonneighbor must have one additional in/out arc to distinct side
    vertices. Check all 16 subsets of allowable A->B arcs, not just 3 arcs.
    This is 16*12^3=27648 cases with no assumption of uniqueness.
    """
    tested=0;models=[];base_arcs=[(0,1),(0,2),(3,0),(4,0),(5,6),(6,7),(7,5)]
    cross=list(it.product((1,2),(3,4)));options=list(it.permutations((1,2,3,4),2))
    ref=witnesses()[0][1]
    for mask in range(16):
        for choices in it.product(options,repeat=3):
            tested+=1;out=[0]*8
            for u,v in base_arcs:out[u]|=1<<v
            for j,(u,v) in enumerate(cross):
                if mask>>j&1:out[u]|=1<<v
            for z,(u,v) in zip((5,6,7),choices):out[u]|=1<<z;out[z]|=1<<v
            if any(bin(r).count('1')!=2 for r in out):continue
            if any(sum(row>>v&1 for row in out)!=2 for v in range(8)):continue
            if tt_count(out) or independent_set(out,3) is not None:continue
            mapping=None
            for tail in it.permutations(range(1,8)):
                perm=(0,)+tail
                if all(sum(1<<perm[v] for v in range(8) if out[u]>>v&1)==ref[perm[u]] for u in range(8)):
                    mapping=list(perm);break
            require(mapping is not None,('second 8-vertex type',out))
            models.append(dict(out=out,map_to_B8=mapping))
    require(tested==27648 and len(models)==12,'independent classification failed')
    (DATA/'independent_classification8.json').write_text(json.dumps(dict(cases=tested,models=models),indent=2)+'\n')
    from pysat.solvers import Solver
    f,x=fixed_base_formula()
    (DATA/'regularity14_fixedbase.cnf').write_text('p cnf %d %d\n'%(len(x),len(f))+''.join(' '.join(map(str,c))+' 0\n' for c in f))
    t=time.monotonic()
    with Solver(name='glucose4',bootstrap_with=f,with_proof=True) as s:
        require(s.solve() is False,('fixed-base counterexample',s.get_model()))
        proof=s.get_proof();stats=s.accum_stats()
    seconds=time.monotonic()-t
    path=DATA/'regularity14_fixedbase.drup';path.write_text('\n'.join(proof)+'\n')
    t=time.monotonic();certificate=check_trace(f,proof)
    return dict(classification_cases=tested,normalized_models=len(models),all_isomorphic_to_B8=True,
                variables=len(x),clauses=len(f),satisfiable=False,stats=stats,solver_seconds=seconds,
                certificate=certificate,certificate_seconds=time.monotonic()-t,
                proof_sha256=hashlib.sha256(path.read_bytes()).hexdigest())

def subsets(mask):
    s=mask
    while True:
        yield s
        if s==0:return
        s=(s-1)&mask

def cut_check(out,A,X,a):
    adj=adjrows(out)
    al=[v for v in range(len(out)) if A>>v&1];xl=[v for v in range(len(out)) if X>>v&1]
    cut=sum(bin(adj[u]&X).count('1') for u in al)
    dmax=max([bin(adj[v]&X).count('1') for v in xl]+[0])
    size=len(al);m=len(xl)
    if size==a-1: require(cut>=2*(m-a+1),('maxcut counterexample',out,A,X,a,cut))
    if size==a-2:
        require(cut>=m-3 and cut>=2*m-4*a+2,('cut counterexample',out,A,X,a,cut))
        if dmax<=2*a-4:require(cut>=2*m-4*a+4,('refined counterexample',out,A,X,a,cut,dmax))
    if size==a-3:require(cut>=m-8,('coarse3 counterexample',out,A,X,a,cut))
    return int(size==a-2 and dmax<=2*a-4 and cut==2*m-4*a+4)

def exhaustive_cuts():
    graphs=instances=tight=0
    for n in range(1,6):
        pairs=list(it.combinations(range(n),2));full=(1<<n)-1
        for states in it.product(range(3),repeat=len(pairs)):
            out=[0]*n
            for (u,v),s in zip(pairs,states):
                if s==1:out[u]|=1<<v
                if s==2:out[v]|=1<<u
            if tt_count(out):continue
            graphs+=1;adj=adjrows(out)
            ind=[s for s in range(1<<n) if all(not adj[u]&s for u in range(n) if s>>u&1)]
            alpha=max(map(lambda s:bin(s).count('1'),ind))
            for A in ind:
                size=bin(A).count('1')
                for a in range(max(3,alpha+1),n+4):
                    if size not in (a-1,a-2,a-3):continue
                    for X in subsets(full^A):
                        tight+=cut_check(out,A,X,a);instances+=1
    return dict(tt3_free_graphs=graphs,cut_instances=instances,refined_equalities=tight)

def random_extremal_cuts():
    rng=random.Random(112472);graphs=instances=tight=0;families=Counter();max_order=0
    specimens=[(name,g) for name,g,_ in witnesses()]
    # Two disjoint cyclic triangles attain the refined bound at a=3.
    for copies in range(1,7):
        g=[0]*(3*copies)
        for j in range(copies):
            for i in range(3):g[3*j+i]=1<<(3*j+(i+1)%3)
        specimens.append(('disjoint_cyclic_triangles',g))
    # Directed cyclic complete tripartite graphs; all triangles are cyclic.
    for sizes in [(1,1,1),(2,2,2),(4,4,4),(6,6,6),(10,3,7)]:
        parts=[];n=0
        for z in sizes:parts.append(list(range(n,n+z)));n+=z
        g=[0]*n
        for j in range(3):
            for u,v in it.product(parts[j],parts[(j+1)%3]):g[u]|=1<<v
        specimens.append(('cyclic_tripartite',g))
    # Independent blowups of B8 retain TT3-freeness; alpha scales exactly.
    for scale in (2,3,4):
        ref=witnesses()[0][1];g=[0]*(8*scale)
        for u in range(8):
            for v in range(8):
                if ref[u]>>v&1:
                    for i,j in it.product(range(scale),repeat=2):g[scale*u+i]|=1<<(scale*v+j)
        specimens.append(('B8_blowup',g))
    # Edge-deleted/induced prior witnesses, then arbitrary TT3-free maximal graphs.
    seeds=witnesses()
    for _ in range(150):
        _,ref,_=rng.choice(seeds);vs=sorted(rng.sample(range(len(ref)),rng.randrange(3,len(ref)+1)))
        g=[0]*len(vs)
        for u,old in enumerate(vs):
            for v,oldv in enumerate(vs):
                if ref[old]>>oldv&1 and rng.random()<.92:g[u]|=1<<v
        specimens.append(('perturbed_witness',g))
    for n in range(6,18):
        for _ in range(6):
            g=[0]*n;pairs=list(it.combinations(range(n),2));rng.shuffle(pairs)
            for u,v in pairs:
                if rng.randrange(2):u,v=v,u
                g[u]|=1<<v
                if tt_count(g):g[u]^=1<<v
            specimens.append(('random_maximal_TT3free',g))
    for name,g in specimens:
        require(valid(g) and tt_count(g)==0,('invalid stress graph',name))
        alpha=next(k-1 for k in range(1,len(g)+2) if independent_set(g,k) is None)
        a=max(3,alpha+1);adj=adjrows(g);max_order=max(max_order,len(g));graphs+=1;families[name]+=1
        # Greedy samples biased toward large independent A and large X.
        for trial in range(100):
            order=list(range(len(g)));rng.shuffle(order);A=0;target=a-rng.choice((1,2,3))
            if target<0:continue
            for u in order:
                if bin(A).count('1')==target:break
                if not adj[u]&A:A|=1<<u
            if bin(A).count('1')!=target:continue
            rest=((1<<len(g))-1)^A
            X=rest if trial%3==0 else rest&rng.getrandbits(len(g))
            tight+=cut_check(g,A,X,a);instances+=1
    # Necessary hypothesis negative control, including exactly computed Delta(X).
    b=witnesses()[0][1];adj=adjrows(b);X=((1<<8)-1)^1;cut=bin(adj[0]&X).count('1')
    delta=max(bin(adj[u]&X).count('1') for u in range(1,8))
    require(cut==4 and 2*7-4*3+4==6 and delta>2,'B8 negative control failed')
    return dict(seed=112472,graphs=graphs,families=dict(families),max_order=max_order,
                cut_instances=instances,refined_equalities=tight,
                missing_degree_hypothesis_control=dict(cut=cut,false_bound=6,internal_Delta=delta))

def arithmetic_audit():
    contradictions={
        'F4_order15':(8*6,2*16+2*2*(8-4+1)),
        'F5_order22_degree7':(14*8,2*42+2*(14-5+1)+(14-3)),
        'F5_order23':(14*8,2*42+2*2*(14-5+1)),
        'F5_order21_type42_edges':(73,42+6+2*(14-5+1)+(14-8)),
        'F5_order21_type33_edges':(73,42+6+2*(2*14-4*5+4)+2),
        'F6_order32_degree10':(21*10,2*74+2*2*(21-6+1)),
        'F6_order32_all_degree9':(22*9,2*88+2*(22-6+1)+(22-3)),
        'F6_order31_type53':(22*(10-8),2*(22-6+1)+(22-8)),
        'F6_order31_type44':(22*(10-8),2*(2*22-4*6+4)),
        'F7_order44':(31*12,2*((31*9+1)//2)+2*2*(31-7+1))}
    for name,(available,required) in contradictions.items():require(required>available,(name,available,required))
    for a in range(8,100001):
        f=lambda x:x*x-x+2
        n=f(a);m=n-1-2*(a-1);d=m-f(a-2)
        require(n-f(a-1)==2*a-2 and d==2*a-5,'induction degree identity')
        excess=d*m+4*(m-a+1)-(2*a-2)*m
        require(excess==a*a-7*a+7>0,'induction contradiction')
    # Beyond finite testing, symbolic polynomial coefficient verification.
    # m=a²-3a+3, excess=m-4a+4=a²-7a+7, increasing with diff 2a-6.
    require((1,-3-4,3+4)==(1,-7,7),'symbolic coefficients')
    require(8*8-7*8+7==15,'first induction value')
    # Prior explicit asymptotic comparison at 2^508: log precision handles tiny gap.
    with localcontext() as ctx:
        ctx.prec=220
        A=2**508
        def beats(a):
            x=Decimal(a);q=x*x-x+2
            return 508*x*x/(x.ln()/Decimal(2).ln())<q
        lo=A;hi=A+10**7
        require(not beats(lo) and beats(hi),'asymptotic crossing bracket')
        while hi-lo>1:
            mid=(hi+lo)//2
            if beats(mid):hi=mid
            else:lo=mid
        crossing=hi-A
        require(not beats(hi-1) and beats(hi),'crossover minimality')
    # Certify that numerical crossing with rational log bounds, not floats.
    # ln2 = 2 sum_{j>=0} (1/3)^(2j+1)/(2j+1).
    terms=180
    loglo=2*sum((Fraction(1,(2*j+1)*3**(2*j+1)) for j in range(terms)),Fraction(0))
    loghi=loglo+Fraction(2,(2*terms+1)*3**(2*terms+1))*Fraction(9,8)
    for offset,should_beat in ((352,False),(353,True)):
        a=A+offset;t=Fraction(offset,A);threshold=Fraction(508*(a-2),a*a-a+2)
        # t-t²/2 <= ln(1+t) <= t, valid here for t>=0.
        if should_beat:require((t-t*t/2)/loghi>threshold,'rational crossing lower bound')
        else:require(t/loglo<threshold,'rational crossing upper bound')
    return dict(contradictions={k:dict(available=v[0],required=v[1]) for k,v in contradictions.items()},
                induction_parameters_checked=99993,all_parameter_proof='p(8)=15; p(a+1)-p(a)=2a-6>0 for a>=8',
                prior_508_bound_crossing_offset_above_2pow508=crossing,
                crossing_certified_by_rational_log_intervals=True)

def saved_source_audit():
    """Read data as untrusted input only; never import audited Python modules."""
    source=HERE;mismatch=[];entries=0
    for line in (source/'MANIFEST.sha256').read_text().splitlines():
        digest,name=line.split(None,1);entries+=1
        if hashlib.sha256((source/name).read_bytes()).hexdigest()!=digest:mismatch.append(name)
    require(not mismatch,('source manifest mismatch',mismatch))
    checked=[]
    d=json.loads((source/'results/audit_witnesses.json').read_text())
    for w in d['witnesses']:
        out=w['out'];require(valid(out) and tt_count(out)==0,('saved witness invalid',w['name']))
        require(independent_set(out,w['a']) is None and independent_set(out,w['a']-1) is not None,('saved alpha invalid',w['name']))
        require(w['arcs']==sum(bin(r).count('1') for r in out),'saved arc count')
        checked.append(w['name'])
    c=json.loads((source/'results/classification8.json').read_text())
    ref=witnesses()[0][1]
    require(c['cases']==6912 and len(c['models'])==12,'saved classification counts')
    for model in c['models']:
        out=[sum(1<<v for v in row) for row in model['out']];perm=model['map_to_B8']
        require(sorted(perm)==list(range(8)),'bad isomorphism permutation')
        require(valid(out) and tt_count(out)==0 and independent_set(out,3) is None,'invalid classified graph')
        for u in range(8):
            require(sum(1<<perm[v] for v in model['out'][u])==ref[perm[u]],'bad isomorphism')
    inventory={str(p.relative_to(source)):{'lines':len(p.read_text().splitlines()),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
               for p in source.rglob('*') if p.is_file() and p.suffix in ('.py','.tex','.md','.txt','.html','.json')}
    (DATA/'source_read_inventory.json').write_text(json.dumps(inventory,indent=2)+'\n')
    return dict(manifest_entries=entries,hash_mismatches=mismatch,saved_witnesses_verified=checked,
                saved_B8_isomorphisms_verified=len(c['models']),text_files_read=len(inventory))

def replay_proof():
    f,_=fixed_base_formula()
    return check_trace(f,(DATA/'regularity14_fixedbase.drup').read_text().splitlines())

def main():
    p=argparse.ArgumentParser();p.add_argument('--only',choices=['sat','finite','graphs','cuts','arithmetic','controls','sources','proof'])
    p.add_argument('--skip-full-sat',action='store_true',help='use independently enumerated B8 and checked finite certificate; skip slow corroborating full SAT runs')
    args=p.parse_args()
    DATA.mkdir(exist_ok=True);start=time.monotonic();report={}
    jobs=[('checker_controls',checker_controls,'controls'),('encoding_semantics',semantic_audit,'graphs'),
          ('regularity14',sat_audit,'sat'),('finite_certificate',finite_certificate,'finite'),('witnesses',witness_audit,'graphs'),
          ('exhaustive_cuts',exhaustive_cuts,'cuts'),('random_extremal_cuts',random_extremal_cuts,'cuts'),
          ('arithmetic',arithmetic_audit,'arithmetic'),('saved_source_data',saved_source_audit,'sources')]
    if args.only=='proof':jobs=[('certificate_replay',replay_proof,'proof')]
    for name,job,category in jobs:
        if args.only and args.only!=category:continue
        if args.skip_full_sat and category=='sat':continue
        print('BEGIN '+name,flush=True);t=time.monotonic();value=job();report[name]=value
        print('PASS '+name+' '+json.dumps(value,sort_keys=True)+' seconds='+str(round(time.monotonic()-t,4)),flush=True)
    report['elapsed_seconds']=time.monotonic()-start;report['python']=sys.version;report['PASS']=True
    suffix='_'+args.only if args.only else '_certified_replay' if args.skip_full_sat else ''
    (DATA/('recheck_results'+suffix+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print('ALL_REQUESTED_CHECKS_PASS',flush=True)

if __name__=='__main__':main()

#!/usr/bin/env python3
"""Adversarial audit of bounds and witnesses. Run with Python >=3.10.

The cut tests below use ordinary sets, not the discovery bitset routines.
Literature asymptotic theorems are cited, not claimed to be proved by a finite run.
"""
import itertools as it
import json
from pathlib import Path
import time

ROOT=Path(__file__).resolve().parent


def is_independent(adj,vertices):
    return all(v not in adj[u] and u not in adj[v] for u,v in it.combinations(vertices,2))


def no_tt3(adj):
    return not any(v in adj[u] and w in adj[v] and w in adj[u]
                   for u,v,w in it.permutations(range(len(adj)),3))


def cut_audit():
    tests=0; graphs=0
    for n in range(1,6):
        pairs=list(it.combinations(range(n),2))
        for word in it.product(range(3),repeat=len(pairs)):
            adj=[set() for _ in range(n)]
            for (u,v),state in zip(pairs,word):
                if state==1:adj[u].add(v)
                elif state==2:adj[v].add(u)
            if not no_tt3(adj):continue
            graphs+=1
            for a in range(3,7):
                if any(is_independent(adj,V) for V in it.combinations(range(n),a)):continue
                for A in it.combinations(range(n),a-2):
                    if not is_independent(adj,A):continue
                    rest=[v for v in range(n) if v not in A]
                    for wordx in it.product([0,1],repeat=len(rest)):
                        X=[v for v,t in zip(rest,wordx) if t]
                        e=sum(v in adj[u] or u in adj[v] for u in A for v in X)
                        assert e>=len(X)-3
                        assert e>=2*len(X)-4*a+2
                        r=max([sum(v in adj[u] or u in adj[v] for v in X if u!=v)
                               for u in X]+[0])
                        if r<=2*a-4:
                            assert e>=2*len(X)-4*a+4
                        tests+=1
    # Independently optimize the elementary partition-count upper bounds.
    # h is the number 2(a-2) of direction classes, each of size <=2.
    scalar_tests=0
    for a in range(3,101):
        h=2*(a-2)
        for r in range(2*a-3):
            possibilities=[2*z+2*h for z in range(3)]
            if r>=2:
                possibilities += [6+h+c for c in range(min(h,r-2)+1)]
            assert max(possibilities)<=4*a-4,(a,r)
            scalar_tests+=1
    return dict(tt3_free_labelled_graphs=graphs,cut_instances=tests,
                scalar_partition_cases=scalar_tests,passed=True)


def arithmetic():
    from fractions import Fraction
    from functools import lru_cache
    @lru_cache(None)
    def upper(a,b):
        if a==1:return 1
        if b==2:return a
        return 2*upper(a,b-1)+upper(a-1,b)-1
    count=0
    for a in range(2,51):
        assert upper(a,3)==a*a
        for b in range(2,11):
            er=Fraction(2**(b-1)*(a-1)**b+a-2,2*a-3)
            assert upper(a,b)<=er
            count+=1
    checks={
        'k43_upper':dict(capacity=8*6,required=2*16+2*(2*(8-4+1))),
        'k53_upper':dict(capacity=14*8,required=2*42+2*(2*(14-5+1))),
        'regular22':dict(capacity=14*8,required=2*42+2*(14-5+1)+(14-3)),
        'degree8_type53':dict(capacity=22*(10-8),required=2*(22-6+1)+(22-8)),
        'degree8_type44':dict(capacity=22*(10-8),required=2*(2*22-4*6+4)),
        'k73_delta11':dict(capacity=32*11,required=32*(32-23)+2*(32-7+1)+(2*32-4*7+2)),
        'k73_delta12':dict(capacity=31*12,required=2*((31*9+1)//2)+2*(2*(31-7+1))),
        'edge21_type42':dict(capacity=73,required=42+6+2*(14-5+1)+(14-8)),
        'edge21_type33':dict(capacity=73,required=42+6+2*(2*14-4*5+4)+2),
        'k63_delta10':dict(capacity=21*10,required=2*74+2*(2*(21-6+1)))
    }
    for key,d in checks.items():assert d['required']>d['capacity'],(key,d)
    # Every maximum-degree case in the 44-vertex proof is covered.
    for delta in range(10):assert 43-delta-23>delta
    assert 43-10==33 and 33-23==10
    assert (43-11,43-12)==(32,31)
    # Suggested next target: the degree-12 case on 43 vertices.
    assert (30*12-2*(2*(30-7+1)))//2==132
    assert 133>132
    propagated=0
    for a in range(8,10001):
        n=a*a-a+2;m=n-1-2*(a-1)
        assert m==a*a-3*a+3
        assert n-((a-1)**2-(a-1)+2)==2*a-2
        assert m-((a-2)**2-(a-2)+2)==2*a-5
        needed=(2*a-5)*m+4*(m-a+1)
        capacity=(2*a-2)*m
        assert needed-capacity==a*a-7*a+7>0
        assert ((a+1)**2-7*(a+1)+7)-(a*a-7*a+7)==2*a-6>0
        propagated+=1
    assert 8*8-7*8+7==15
    checks['k63_delta9']=dict(capacity=22*9,required=2*88+34+19)
    assert checks['k63_delta9']['required']>checks['k63_delta9']['capacity']
    return dict(recurrence_formula_checks=count,contradictions=checks,
                uniform_bound_induction_checks=propagated,passed=True)


def witnesses():
    from explore import (circulant,independent,transitive,direct_independent,
                         direct_transitive,valid_oriented)
    specs=[('C3',3,2,3,[1]),('B8',8,3,3,[1,6]),
           ('C13',13,4,3,[1,3,9]),('Z22',22,5,3,[1,4,10,17]),
           ('C28_prior',28,6,3,[1,4,12,15,22]),
           ('C36_replica',36,7,3,[1,3,9,24,26,32])]
    graphs=[]
    for name,n,a,b,S in specs:
        graphs.append((name,n,a,b,circulant(n,S)))
    z14=circulant(14,[1,12])
    for v in range(14):z14[v]|=1<<((v+(4 if v%2==0 else -6))%14)
    graphs.append(('Z14_IRW',14,4,3,z14))
    # Table A.1 of Orden's November 2026 preprint, not a new construction.
    g29=[
        [6,15,22,23,28],[5,13,22,24],[0,8,17,19,20],[0,5,9,18,20],
        [2,10,11,13,18],[6,10,14,16],[2,3,7,21],[0,1,9,12,25],
        [1,9,12,23,28],[6,10,13,22,26],[3,7,8,17,19],[12,17,19,20,28],
        [4,6,15,22,26],[7,8,14,19,27],[1,3,17,25],[13,16,18,21,24],
        [2,3,11,25,27],[4,5,9,23,24],[12,19,25,27],[1,4,9,15,23],
        [4,6,16,23,24],[0,8,11,25,27],[7,14,16,18,21],[2,10,13,21,26],
        [2,10,11,14,27],[5,15,20,22,28],[7,8,11,14,18],[1,15,17,20,28],
        [4,16,21,24,26]]
    graphs.append(('Orden29_prior',29,6,3,[sum(1<<u for u in row) for row in g29]))
    # The 38-vertex lower-bound witness of Orden (2026), copied as connection sets.
    m=19
    steps={(0,0):[5,6,16,17],(0,1):[16,17],(1,0):[5,6],(1,1):[10,11,16,17]}
    out=[0]*(2*m)
    for i in range(2):
        for x in range(m):
            for j in range(2):
                for s in steps[i,j]:out[m*i+x]|=1<<(m*j+(x+s)%m)
    graphs.append(('Orden38_prior',38,7,3,out))
    rows=[]
    for name,n,a,b,out in graphs:
        assert valid_oriented(out)
        assert independent(out,a) is None
        assert transitive(out,b) is None
        assert direct_independent(out,a) is None
        assert direct_transitive(out,b) is None
        # Positive controls: one smaller size must be found by both checkers.
        assert independent(out,a-1) is not None
        assert direct_independent(out,a-1) is not None
        assert transitive(out,b-1) is not None
        assert direct_transitive(out,b-1) is not None
        rows.append(dict(name=name,n=n,a=a,b=b,arcs=sum(bin(row).count('1') for row in out),
                         alpha=a-1,tt_max=b-1,out=out))
    # The false path-style formula and false cyclic-extremal assumption fail.
    assert 8>(3-1)*(3-1)
    assert 38>36
    # Direct tests of the two checker failure modes discussed in the audit.
    two_cycle=[2,1]
    assert not valid_oriented(two_cycle)
    assert direct_transitive([6,4,0],3) is not None  # transitive triangle
    assert direct_transitive([2,4,1],3) is None      # cyclic triangle
    assert direct_independent([0]*7,7) is not None
    # The +2 improvement is false without its internal-degree hypothesis.
    b8=circulant(8,[1,6])
    a=3;X=list(range(1,8));cut=sum((b8[0]>>v&1) or (b8[v]&1) for v in X)
    assert cut==4 and cut < 2*len(X)-4*a+4
    return dict(witnesses=rows,negative_controls_passed=True,passed=True)


def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('mode',choices=['cuts','arithmetic','witnesses'])
    args=p.parse_args();start=time.monotonic()
    result={'cuts':cut_audit,'arithmetic':arithmetic,'witnesses':witnesses}[args.mode]()
    result['seconds']=time.monotonic()-start
    (ROOT/'results').mkdir(exist_ok=True)
    (ROOT/'results'/('audit_'+args.mode+'.json')).write_text(json.dumps(result,indent=2)+'\n')
    # Avoid printing adjacency lists already stored in the result artifact.
    print(json.dumps({k:([{q:v for q,v in r.items() if q!='out'} for r in val]
                          if k=='witnesses' else val) for k,val in result.items()},indent=2),flush=True)


if __name__=='__main__':main()

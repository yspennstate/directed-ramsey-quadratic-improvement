#!/usr/bin/env python3
"""Independent finite audit of the 14-vertex regularity lemma.

This file deliberately does not import explore.py. It enumerates attachment
types to B8 with ordinary sets and checks induced triples/quadruples directly.
The SAT check encodes the whole 14-vertex problem, without assuming B8 uniqueness.
"""
import itertools as it
import json
from pathlib import Path
import time

ROOT = Path(__file__).resolve().parent


def formula(n, a):
    from pysat.card import CardEnc
    from pysat.formula import IDPool
    pool = IDPool()
    arc = {(u,v):pool.id(('arc',u,v)) for u in range(n) for v in range(n) if u != v}
    edge = {(u,v):pool.id(('edge',u,v)) for u in range(n) for v in range(u+1,n)}
    clauses = []
    for (u,v), e in edge.items():
        x,y=arc[u,v],arc[v,u]
        clauses.extend([[-x,-y],[-e,x,y],[-x,e],[-y,e]])
    for vertices in it.combinations(range(n),a):
        clauses.append([edge[u,v] for u,v in it.combinations(vertices,2)])
    for u,v,w in it.permutations(range(n),3):
        clauses.append([-arc[u,v],-arc[v,w],-arc[u,w]])
    # Consequences of k(a-1,3)<=9 in the case (n,a)=(14,4).
    for u in range(n):
        for row in [[arc[u,v] for v in range(n) if u!=v],
                    [arc[v,u] for v in range(n) if u!=v]]:
            clauses.extend(CardEnc.atmost(row,bound=a-1,vpool=pool).clauses)
        if n==14 and a==4:
            incident=[edge[min(u,v),max(u,v)] for v in range(n) if u!=v]
            clauses.extend(CardEnc.atleast(incident,bound=5,vpool=pool).clauses)
    return clauses,arc,edge,pool


def sat14(solver):
    from pysat.solvers import Solver
    clauses,arc,edge,pool = formula(14,4)
    # Any vertex of degree 5 has type (3,2) up to global reversal.
    # Relabel its outgoing vertices 1,2,3 and incoming vertices 4,5.
    for u in range(1,14):
        clauses.append([arc[0,u] if u in [1,2,3] else -arc[0,u]])
        clauses.append([arc[u,0] if u in [4,5] else -arc[u,0]])
    start=time.monotonic()
    with Solver(name=solver,bootstrap_with=clauses) as s:
        sat=s.solve()
        if sat:
            raise AssertionError(('REGULARITY COUNTEREXAMPLE',s.get_model()))
    return dict(solver=solver,satisfiable=sat,clauses=len(clauses),
                seconds=time.monotonic()-start)


def good(adjacency,a=4):
    n=len(adjacency)
    for u,v,w in it.permutations(range(n),3):
        if v in adjacency[u] and w in adjacency[v] and w in adjacency[u]:
            return False
    for vertices in it.combinations(range(n),a):
        if all(v not in adjacency[u] and u not in adjacency[v]
               for u,v in it.combinations(vertices,2)):
            return False
    return True


def attachments():
    base=[{(v+1)%8,(v-2)%8} for v in range(8)]
    types=[]
    for word in it.product(range(3),repeat=8):
        adj=[set(row) for row in base]+[set()]
        for u,state in enumerate(word):
            if state==1: adj[8].add(u)
            if state==2: adj[u].add(8)
        if good(adj):
            types.append(word)
    return types


def enumeration14():
    """Exhaust all possible 3-out,2-in neighborhoods of a degree-5 vertex.

    Base indices 0..7 are B8; the degree-5 vertex is 8. Its three outgoing
    neighbors are 9..11, and its two incoming neighbors are 12,13.
    Types and the two B vertices may repeat; ordering removes only permutations
    of vertices in the same side.
    """
    start=time.monotonic()
    base=[{(v+1)%8,(v-2)%8} for v in range(8)]+[set()]
    alltypes=attachments()
    # state 1 is new->base, state 2 is base->new.
    atypes=[w for w in alltypes if w.count(1)<=3 and w.count(2)<=2]
    btypes=[w for w in alltypes if w.count(1)<=2 and w.count(2)<=3]

    def extend(adj,word,oldlinks):
        new=len(adj)
        ans=[set(row) for row in adj]+[set()]
        for u,state in enumerate(word):
            if state==1: ans[new].add(u)
            if state==2: ans[u].add(new)
        for u,state in oldlinks.items():
            if state==1:ans[new].add(u)
            if state==2:ans[u].add(new)
        return ans

    def cap(adj):
        return all(len(row)<=3 for row in adj) and all(
            sum(v in row for row in adj)<=3 for v in range(len(adj)))

    # In an independent pair of A vertices, common base nonneighbors must be
    # pairwise adjacent, or those two plus two base vertices form I4.
    def pair_ok(w,z):
        if any(x==y!=0 for x,y in zip(w,z)):return False
        zero=[u for u in range(8) if w[u]==z[u]==0]
        return all(v in base[u] or u in base[v] for u,v in it.combinations(zero,2))

    pairs={}
    for i,w in enumerate(atypes):
        pairs[i]=[j for j in range(i,len(atypes)) if pair_ok(w,atypes[j])]
    atriples=0; extensions=0; bpairs=0; solutions=0
    for i,w in enumerate(atypes):
        js=set(pairs[i])
        for j in pairs[i]:
            z=atypes[j]
            for k in pairs[j]:
                if k not in js:continue
                t=atypes[k]
                if any(w[u]==z[u]==t[u]==0 for u in range(8)):continue
                words=[w,z,t]
                # At most 16 base-to-neighbor arcs altogether; B contributes >=5.
                if sum(x!=0 for word in words for x in word)>11:continue
                adj=base
                for word in words:adj=extend(adj,word,{8:2})
                if not cap(adj) or not good(adj):continue
                atriples+=1
                bs=[]
                for word in btypes:
                    for mask in range(1,8):
                        links={8:1}
                        links.update({9+h:2 for h in range(3) if mask>>h&1})
                        adjb=extend(adj,word,links)
                        if len(adjb[12])+sum(12 in row for row in adjb)<5:continue
                        if cap(adjb) and good(adjb):bs.append((word,links,adjb))
                extensions+=len(bs)
                for r,(_,_,adjb) in enumerate(bs):
                    for word,links,_ in bs[r:]:
                        bpairs+=1
                        final=extend(adjb,word,links)
                        if not cap(final) or not good(final):continue
                        if any(len(final[u])+sum(u in row for row in final)<5
                               for u in range(14)):continue
                        solutions+=1
                        raise AssertionError(('REGULARITY COUNTEREXAMPLE',final))
    return dict(attachment_types=len(alltypes),a_types=len(atypes),b_types=len(btypes),
                a_triples=atriples,b_extensions=extensions,b_pairs=bpairs,
                counterexamples=solutions,seconds=time.monotonic()-start)


def classify8():
    """6912 cases: 4 choices for three A->B arcs, 12^3 X attachments.

    Degree bounds force every degree to be (2,2). X is a directed triangle.
    Each X vertex therefore has one incoming and one outgoing neighbor in A+B.
    Degree summation forces exactly three of the four possible A->B arcs.
    """
    ref=[{(v+1)%8,(v-2)%8} for v in range(8)]
    options=list(it.permutations([1,2,3,4],2))
    tested=0; models=[]
    for ab in it.combinations([(1,3),(1,4),(2,3),(2,4)],3):
        for choices in it.product(options,repeat=3):
            tested+=1
            out=[set() for _ in range(8)]
            for u,v in [(0,1),(0,2),(3,0),(4,0),(5,6),(6,7),(7,5)]+list(ab):
                out[u].add(v)
            for x,(u,v) in zip([5,6,7],choices):
                out[u].add(x);out[x].add(v)
            if any(len(row)!=2 for row in out):continue
            if any(sum(v in row for row in out)!=2 for v in range(8)):continue
            if not good(out,a=3):continue
            mapping=None
            for tail in it.permutations(range(1,8)):
                perm=(0,)+tail
                if all({perm[v] for v in out[u]}==ref[perm[u]] for u in range(8)):
                    mapping=perm;break
            assert mapping is not None,('SECOND ISOMORPHISM TYPE',out)
            models.append(dict(out=[sorted(row) for row in out],map_to_B8=list(mapping)))
    assert models
    # Negative controls must fail.
    assert not good([set() for _ in range(8)],a=3)
    modified=[set(row) for row in ref];modified[0].add(3)
    assert not good(modified,a=3)
    return dict(cases=tested,valid_labelled_models=len(models),
                isomorphism_types=1,models=models,negative_controls_passed=True)


def main():
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('--solver',default='cadical195')
    p.add_argument('--attachments',action='store_true')
    p.add_argument('--enumerate',action='store_true')
    p.add_argument('--classify8',action='store_true')
    args=p.parse_args()
    if args.classify8:
        ans=classify8()
    elif args.enumerate:
        ans=enumeration14()
    elif args.attachments:
        ans=dict(attachment_types=len(attachments()))
    else:
        ans=sat14(args.solver)
    (ROOT/'results').mkdir(exist_ok=True)
    name='classification8.json' if args.classify8 else 'regularity_enumeration.json' if args.enumerate else 'regularity_'+args.solver+('_attachments' if args.attachments else '')+'.json'
    (ROOT/'results'/name).write_text(json.dumps(ans,indent=2)+'\n')
    print(json.dumps(ans,indent=2),flush=True)


if __name__=='__main__':main()

#!/usr/bin/env python3
"""Reproducible searches for the directed Ramsey numbers k(a,b). No remote data or floating point decisions.

The cyclic search is exhaustive within its stated order and degree range.
SAT results are cross-checks, not substitutes for the paper's hand proofs.
"""
import argparse
import itertools as it
import json
import math
from pathlib import Path
import random
import time

ROOT = Path(__file__).resolve().parent
popcount = int.bit_count if hasattr(int, "bit_count") else lambda n: bin(n).count("1")


def circulant(n, steps):
    return [sum(1 << ((v + s) % n) for s in steps) for v in range(n)]


def valid_oriented(out):
    n = len(out)
    return all(not (out[i] >> i & 1) and not (out[i] >> n)
               and all(not (out[j] >> i & 1) for j in range(n)
                       if out[i] >> j & 1) for i in range(n))


def independent(out, size, anchored=False):
    """Bitset branch search; returns an actual set or None."""
    n = len(out)
    full = (1 << n) - 1
    incoming = [0] * n
    for v, row in enumerate(out):
        for u in range(n):
            if row >> u & 1:
                incoming[u] |= 1 << v
    compat = [full & ~(out[v] | incoming[v] | (1 << v)) for v in range(n)]

    def rec(candidates, k):
        if k == 0:
            return []
        while popcount(candidates) >= k:
            bit = candidates & -candidates
            v = bit.bit_length() - 1
            candidates ^= bit
            ans = rec(candidates & compat[v], k - 1)
            if ans is not None:
                return [v] + ans
        return None

    if anchored:
        # Sound only when the caller knows that translations are automorphisms.
        ans = rec(compat[0], size - 1)
        return None if ans is None else [0] + ans
    return rec(full, size)


def transitive(out, size):
    """A transitive tournament has a source; recurse in its out-neighbourhood."""
    def rec(candidates, k):
        if k == 0:
            return []
        if popcount(candidates) < k:
            return None
        remaining = candidates
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            v = bit.bit_length() - 1
            ans = rec(candidates & out[v], k - 1)
            if ans is not None:
                return [v] + ans
        return None
    return rec((1 << len(out)) - 1, size)


def direct_independent(out, size):
    """Independent checker: combinations and individual arc lookups."""
    for vertices in it.combinations(range(len(out)), size):
        if all(not ((out[u] >> v & 1) or (out[v] >> u & 1))
               for u, v in it.combinations(vertices, 2)):
            return list(vertices)
    return None


def direct_transitive(out, size):
    """Independent checker: completeness plus distinct tournament scores."""
    for vertices in it.combinations(range(len(out)), size):
        if all((out[u] >> v & 1) + (out[v] >> u & 1) == 1
               for u, v in it.combinations(vertices, 2)):
            scores = sorted(sum(out[u] >> v & 1 for v in vertices)
                            for u in vertices)
            if scores == list(range(size)):
                return list(vertices)
    return None


def sumfree_skew(n, steps):
    s = set(steps)
    return (0 not in s and not (s & {(-x) % n for x in s})
            and not (s & {(x + y) % n for x in s for y in s}))


def step_sets(n, degree):
    """All increasing skew sum-free step sets of exactly the given size.

    Adding x forbids -x, 2x, x+s, x-s, s-x and all solutions of 2y=x.
    These are precisely all newly created violations; no symmetry pruning.
    """
    full = ((1 << n) - 1) ^ 1
    halves = [sum(1 << y for y in range(1, n) if 2*y % n == x)
              for x in range(n)]
    def rec(steps, available):
        if len(steps) == degree:
            yield tuple(steps)
            return
        need = degree - len(steps)
        while popcount(available) >= need:
            bit = available & -available
            available ^= bit
            x = bit.bit_length() - 1
            if 2*x % n == 0:  # x=-x cannot be an oriented step
                continue
            ban = (1 << ((-x) % n)) | (1 << (2*x % n)) | halves[x]
            for s in steps:
                ban |= ((1 << ((x+s) % n)) | (1 << ((x-s) % n))
                        | (1 << ((s-x) % n)))
            yield from rec(steps + [x], available & ~ban)
    yield from rec([], full)


def cyclic_search(n, a, min_degree=0, max_degree=None):
    if max_degree is None:
        max_degree = a - 1  # N+(0) is independent in a TT3-free graph.
    start = time.monotonic()
    counts = {}
    for d in range(min_degree, max_degree + 1):
        tested = 0
        for steps in step_sets(n, d):
            tested += 1
            out = circulant(n, steps)
            if independent(out, a, anchored=True) is None:
                # Always perform the full, non-anchored check for a witness.
                assert independent(out, a) is None
                assert valid_oriented(out) and transitive(out, 3) is None
                return dict(n=n, a=a, min_degree=min_degree, max_degree=max_degree,
                            counts=counts, last_degree=d, last_tested=tested,
                            steps=list(steps), seconds=time.monotonic()-start)
        counts[str(d)] = tested
    return dict(n=n, a=a, min_degree=min_degree, max_degree=max_degree,
                counts=counts, steps=None, seconds=time.monotonic()-start)


def sat_case(n, a, b, solver='cadical195'):
    from pysat.solvers import Solver
    arc = {(i, j): 1 + i*(n-1) + j - (j > i) for i in range(n)
           for j in range(n) if i != j}
    clauses = [[-arc[i, j], -arc[j, i]] for i in range(n) for j in range(i+1,n)]
    for vertices in it.combinations(range(n), a):
        clauses.append([arc[i,j] for i in vertices for j in vertices if i != j])
    for order in it.permutations(range(n), b):
        clauses.append([-arc[order[i],order[j]] for i in range(b) for j in range(i+1,b)])
    start = time.monotonic()
    with Solver(name=solver, bootstrap_with=clauses) as s:
        answer = s.solve()
        result = dict(n=n, a=a, b=b, solver=solver, satisfiable=answer,
                      clauses=len(clauses), seconds=time.monotonic()-start)
        if answer:
            model = set(x for x in s.get_model() if x > 0)
            out = [sum(1 << j for j in range(n) if i != j and arc[i,j] in model)
                   for i in range(n)]
            assert valid_oriented(out)
            assert direct_independent(out, a) is None
            assert direct_transitive(out, b) is None
            result['out'] = out
    return result


def save(name, data):
    (ROOT / 'results').mkdir(exist_ok=True)
    (ROOT / 'results' / name).write_text(json.dumps(data, indent=2) + '\n')


def sanity():
    checked = 0
    # Exhaust all labelled oriented graphs through order 5, including empty sets.
    for n in range(1, 6):
        pairs = list(it.combinations(range(n), 2))
        for states in it.product(range(3), repeat=len(pairs)):
            out = [0] * n
            for (u,v), state in zip(pairs, states):
                if state == 1: out[u] |= 1 << v
                if state == 2: out[v] |= 1 << u
            assert valid_oriented(out)
            for k in range(2, min(n+2, 5)):
                assert (independent(out,k) is None) == (direct_independent(out,k) is None)
                assert (transitive(out,k) is None) == (direct_transitive(out,k) is None)
            checked += 1
    cyclic = 0
    # Enumerate all step subsets, independently of step_sets.
    for n in range(2, 11):
        expected = {d:set() for d in range(n)}
        for bits in range(1 << (n-1)):
            steps = tuple(s for s in range(1,n) if bits >> (s-1) & 1)
            out = circulant(n, steps)
            ok = valid_oriented(out) and direct_transitive(out,3) is None
            assert sumfree_skew(n, steps) == ok
            if ok: expected[len(steps)].add(steps)
            cyclic += 1
        for d in range(n):
            actual = list(step_sets(n,d))
            assert len(actual) == len(set(actual))
            assert set(actual) == expected[d], (n,d)
    return dict(labelled_graphs=checked, cyclic_subsets=cyclic, passed=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest='mode', required=True)
    sub.add_parser('sanity')
    c = sub.add_parser('cyclic')
    c.add_argument('n',type=int); c.add_argument('a',type=int)
    c.add_argument('--min-degree',type=int,default=0)
    c.add_argument('--max-degree',type=int)
    s = sub.add_parser('sat')
    for x in ['n','a','b']: s.add_argument(x,type=int)
    s.add_argument('--solver',default='cadical195')
    args = p.parse_args()
    if args.mode == 'sanity':
        result = sanity(); name = 'sanity.json'
    elif args.mode == 'cyclic':
        result = cyclic_search(args.n,args.a,args.min_degree,args.max_degree)
        name = f'cyclic_n{args.n}_a{args.a}.json'
    else:
        result = sat_case(args.n,args.a,args.b,args.solver)
        name = f'sat_n{args.n}_a{args.a}_b{args.b}_{args.solver}.json'
    save(name,result)
    print(json.dumps(result,indent=2),flush=True)


if __name__ == '__main__':
    main()

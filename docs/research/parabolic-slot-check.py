#!/usr/bin/env python3
"""Exact finite tests of a candidate slot model, NOT source-fence equivalence."""
from collections import Counter
from hashlib import sha256
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path
import json


def inv(word):
    return sum(word[i] > word[j] for i in range(len(word)) for j in range(i+1, len(word)))


def mul(p, q):
    r = Counter()
    for a, x in p.items():
        for b, y in q.items():
            r[a+b] += x*y
    return dict(r)


def qint(a):
    return {i: 1 for i in range(a)}


def qfact(a):
    r = {0: 1}
    for j in range(1, a+1):
        r = mul(r, qint(j))
    return r


def check(name, arcs, content, expected):
    arcs = sorted(arcs, key=lambda p: (p[1]-p[0], p[0]))
    slots = tuple(j for j, k in sorted(content.items()) for _ in range(k))
    n = len(arcs)
    assert len(slots) == n
    capacities, offsets = [], []
    for index, (a, b) in enumerate(arcs):
        earlier = arcs[:index]
        desc = sum(a < c and d < b for c, d in earlier)
        left = sum(d < a for c, d in earlier)
        assert all((a < c and d < b) or d < a or b < c for c, d in earlier)
        capacities.append(sum(a <= j < b for j in slots)-desc)
        offsets.append(sum(j < a for j in slots)-left)
    assert all(a > 0 for a in capacities)
    labeled_qsum, colored_reps, ranks_seen = Counter(), {}, set()
    legal_count = parabolic_checks = step_checks = 0
    for perm in permutations(range(n)):
        if not all(a <= slots[s] < b for (a, b), s in zip(arcs, perm)):
            continue
        legal_count += 1
        labeled_qsum[inv(perm)] += 1
        remaining = list(range(n))
        ranks = []
        for index, ((a, b), chosen) in enumerate(zip(arcs, perm)):
            eligible_positions = [i for i, s in enumerate(remaining) if a <= slots[s] < b]
            assert eligible_positions == list(range(offsets[index], offsets[index]+capacities[index]))
            rank = remaining.index(chosen)-offsets[index]
            assert 0 <= rank < capacities[index]
            ranks.append(rank)
            remaining.remove(chosen)
            step_checks += 1
        assert inv(perm) == sum(offsets)+sum(ranks)
        ranks_seen.add(tuple(ranks))
        word = tuple(slots[s] for s in perm)
        queues = {j: [s for s in range(n) if slots[s] == j] for j in content}
        canonical = tuple(queues[j].pop(0) for j in word)
        assert inv(canonical) == inv(word)
        colored_reps[word] = canonical
        # The color parabolic acts on SLOT VALUES on the left with this
        # one-line convention. Inverse permutations give right cosets.
        tau = list(range(n))
        for source, target in zip(canonical, perm):
            tau[source] = target
        assert all(slots[tau[s]] == slots[s] for s in range(n))
        assert inv(perm) == inv(canonical)+inv(tau)
        parabolic_checks += 1
    assert len(ranks_seen) == legal_count == prod(capacities)
    for ranks in product(*(range(a) for a in capacities)):
        remaining, perm = list(range(n)), []
        for index, ((a,b), rank) in enumerate(zip(arcs, ranks)):
            chosen = remaining[offsets[index]+rank]
            assert a <= slots[chosen] < b
            perm.append(chosen)
            remaining.remove(chosen)
        assert tuple(ranks) in ranks_seen
    offset = sum(offsets)
    colored_qsum = Counter(inv(rep) for rep in colored_reps.values())
    assert min(colored_qsum) == offset
    normalized = {degree-offset: count for degree, count in colored_qsum.items()}
    assert all(degree >= 0 and count > 0 for degree, count in normalized.items())
    product_qints = {0: 1}
    for a in capacities:
        product_qints = mul(product_qints, qint(a))
    assert dict(labeled_qsum) == {degree+offset: count for degree,count in product_qints.items()}
    parabolic_poincare = {0: 1}
    for k in content.values():
        parabolic_poincare = mul(parabolic_poincare, qfact(k))
    assert mul(normalized, parabolic_poincare) == product_qints
    assert normalized == expected
    greedy = []
    remaining = list(range(n))
    for (a,b) in arcs:
        chosen = next(s for s in remaining if a <= slots[s] < b)
        greedy.append(chosen)
        remaining.remove(chosen)
    assert inv(greedy) == offset
    assert tuple(greedy) == colored_reps[tuple(slots[s] for s in greedy)]
    return {"name":name,"arcs_in_innermost_order":arcs,"content":content,
            "slot_colors":slots,"capacities":capacities,"offsets":offsets,
            "total_offset":offset,"legal_labeled_permutations":legal_count,
            "colored_configurations":len(colored_reps),"step_checks":step_checks,
            "parabolic_length_checks":parabolic_checks,
            "normalized_colored_qsum":normalized,"expected_source_or_candidate_qsum":expected,
            "all_rank_vectors_bijective":True,"greedy_is_minimal_parabolic_rep":True}


def prime_fiber_diagnostic(max_n=7):
    """Necessary Gaussian-product screen, using direct colored words only."""
    def matchings(points):
        if not points:
            yield ()
            return
        first = points[0]
        for index in range(1,len(points),2):
            for left in matchings(points[1:index]):
                for right in matchings(points[index+1:]):
                    yield ((first,points[index]),)+left+right
    prime_cases = contents = configurations = 0
    layers = []
    for n in range(1,max_n+1):
        for matching in matchings(tuple(range(1,2*n+1))):
            arcs = sorted(matching,key=lambda p:(p[1]-p[0],p[0]))
            fibers = {}
            for word in product(*(range(a,b) for a,b in arcs)):
                fibers.setdefault(tuple(sorted(word)),[]).append(word)
            for key, words in fibers.items():
                contents += 1
                configurations += len(words)
                size = len(words)
                if size not in [2,3,5,7,11,13]:
                    continue
                prime_cases += 1
                offset = sum(sum(j<a for j in key)-sum(d<a for c,d in arcs[:r])
                             for r,(a,b) in enumerate(arcs))
                qsum = Counter(inv(word)-offset for word in words)
                assert qsum == qint(size), (n,arcs,key,dict(qsum))
        layers.append({"n":n,"cumulative_prime_cases":prime_cases,
                       "cumulative_attained_contents":contents,
                       "cumulative_configurations":configurations})
    return {"status":"no prime-fiber Gaussian obstruction found",
            "tested_fiber_sizes":[2,3,5,7,11,13],"layers":layers,
            "scope":"Necessary finite screen only; does not prove a Gaussian factorization or source-fence equivalence."}


def queue_check(name, input_arcs, content):
    """Enumerate all tree queues and compare pointwise to actual configurations."""
    arcs = sorted(input_arcs,key=lambda p:(p[1]-p[0],p[0]))
    def strictly_inside(v,w):
        a,b=arcs[v];c,d=arcs[w]
        return a<c and d<b
    parents = {}
    for v in range(len(arcs)):
        containers = [u for u in range(len(arcs)) if strictly_inside(u,v)]
        parents[v] = min(containers,key=lambda u:arcs[u][1]-arcs[u][0]) if containers else None
    children = {v:[w for w in range(len(arcs)) if parents[w]==v] for v in range(len(arcs))}
    roots = [v for v in range(len(arcs)) if parents[v] is None]
    def origins(v):
        a,b=arcs[v]
        out=[("child",w) for w in children[v]]
        for j in range(a,b):
            if not any(arcs[w][0]<=j<arcs[w][1] for w in children[v]):
                out.append(("direct",j))
        return sorted(out,key=lambda o:arcs[o[1]][0] if o[0]=="child" else o[1])
    def which(v,color):
        for index,(kind,label) in enumerate(origins(v)):
            if (kind=="direct" and label==color) or (kind=="child" and arcs[label][0]<=color<arcs[label][1]):
                return index
        raise AssertionError((v,color))
    def residual(v,assignment):
        q=[];u=parents[v];a,b=arcs[v]
        while u is not None:
            if a<=assignment[u]<b:q.append(assignment[u])
            u=parents[u]
        return tuple(q)
    def inverse_weight(v,assignment):
        combined=(assignment[v],)+residual(v,assignment)
        oo=origins(v);word=tuple(which(v,j) for j in combined)
        weight=inv(word)
        for index,(kind,label) in enumerate(oo):
            projected=tuple(color for color,origin in zip(combined,word) if origin==index)
            if kind=="direct":
                assert projected==(label,)*content.get(label,0)
            else:
                assert projected==residual(label,assignment)
                weight+=inverse_weight(label,assignment)
        return weight
    def interleavings(lengths):
        def rec(counts,word):
            if not any(counts):
                yield tuple(word);return
            for i,count in enumerate(counts):
                if count:
                    nxt=list(counts);nxt[i]-=1
                    yield from rec(nxt,word+[i])
        yield from rec(lengths,[])
    def generate(v):
        oo=origins(v)
        possibilities=[]
        for kind,label in oo:
            possibilities.append(generate(label) if kind=="child" else [({},(label,)*content.get(label,0),0)])
        out=[]
        for choices in product(*possibilities):
            queues=[choice[1] for choice in choices]
            assignment={}
            weight=sum(choice[2] for choice in choices)
            for choice in choices:assignment.update(choice[0])
            assert sum(map(len,queues))>=1
            for word in interleavings(list(map(len,queues))):
                positions=[0]*len(queues);combined=[]
                for origin in word:
                    combined.append(queues[origin][positions[origin]])
                    positions[origin]+=1
                updated=dict(assignment);updated[v]=combined[0]
                out.append((updated,tuple(combined[1:]),weight+inv(word)))
        return out
    generated={}
    for choices in product(*(generate(v) for v in roots)):
        assignment={};weight=0
        for aa,qq,ww in choices:
            assert not qq
            assignment.update(aa);weight+=ww
        word=tuple(assignment[v] for v in range(len(arcs)))
        assert word not in generated
        generated[word]=weight
    slots=tuple(j for j,k in sorted(content.items()) for _ in range(k))
    B=sum(sum(j<a for j in slots)-sum(d<a for c,d in arcs[:index])
          for index,(a,b) in enumerate(arcs))
    actual={}
    for word in product(*(range(a,b) for a,b in arcs)):
        if Counter(word)!=Counter(content):continue
        assignment=dict(enumerate(word))
        weight=sum(inverse_weight(v,assignment) for v in roots)
        assert weight==inv(word)-B
        actual[word]=weight
    assert generated==actual
    return {"name":name,"configurations":len(actual),"queue_generation_is_bijective":True,
            "inverse_queues_use_closest_outward_ancestor_order":True,
            "local_origin_inversions_equal_normalized_global_inversions":True,
            "qsum":dict(Counter(actual.values()))}


def main():
    printed = [(1,10),(2,9),(3,6),(4,5),(7,8),(11,12)]
    cases = [
        check("n4_shared_color_diagnostic",[(1,8),(2,7),(3,6),(4,5)],{3:2,4:1,6:1},qint(2)),
        check("source_p88_first_example",printed,{3:1,4:2,5:1,7:1,11:1},mul(qint(3),qint(2))),
        check("source_p88_second_example",printed,{3:1,4:3,7:1,11:1},qint(3)),
        check("n3_unpaid_twin_diagnostic",[(1,6),(2,5),(3,4)],{2:1,3:1,4:1},qint(2)),
    ]
    here = Path(__file__).resolve().parent
    source = here.parent.parent / "source/2302.09354v2.pdf"
    result = {"status":"all finite slot-model tests passed","cases":cases,
              "prime_fiber_diagnostic":prime_fiber_diagnostic(),
              "queue_checks":[
                  queue_check("n4_shared_color",[(1,8),(2,7),(3,6),(4,5)],{3:2,4:1,6:1}),
                  queue_check("printed_first",printed,{3:1,4:2,5:1,7:1,11:1}),
                  queue_check("printed_second",printed,{3:1,4:3,7:1,11:1}),
                  queue_check("n5_unpaid_internal_shuffle",[(1,10),(2,9),(3,8),(4,7),(5,6)],{4:1,5:2,6:1,7:1})],
              "source_pdf_sha256":sha256(source.read_bytes()).hexdigest(),
              "script_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
              "scope":"Finite tests of the proposed canonical slot model only. Agreement with two printed examples does not establish equivalence to all source counting-fence traces. No Lean verification.",
              "parabolic_convention":"Left action on slot values; inverse permutations convert to right cosets."}
    target = here / "parabolic-slot-check.json"
    target.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(json.dumps({"status":result["status"],"cases":[{"name":c["name"],"a":c["capacities"],"B":c["total_offset"],"fiber":c["colored_configurations"],"qsum":c["normalized_colored_qsum"]} for c in cases]},sort_keys=True))


if __name__ == "__main__":
    main()

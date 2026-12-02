# Counting-fence source design and canonical-slot assessment

**Status:** explicit finite geometry before regrouping; actual n=2 traces are forced; the all-size source regrouping bridge is not yet established. The candidate canonical slot polynomial is mathematically explicit and passes the recorded checks, but has not been identified with the author's all-size Gaussian-fence prescription. No all-trace span or bare numeric-factor-list replacement is proposed.

## Sources and boundaries

Read original Nge arXiv:2302.09354v2 §§3.6.1–3.6.2, printed pp.85–90 / PDF pp.103–108, with particular visual reinspection of printed pp.86,87,88,90. Original PDF SHA256 is bound below. Also read `full-source-statement-design.md` completely. Its §4/§6 grading statement predates the accepted precision repair: the literal displayed p.90 rule is θ(t)φ(t²)t^(−ℓ), whereas the simplified alternating worked example uses θ(t²). The new full-size design must distinguish those readings; it must not retain the old assertion that the source display fixes θ(t²).

The owner-selected task is the full universal assertion with every n, original node, and original matching. A complete finite n=2 witness can refute it. However, a precise all-size definition of the source family still requires honest treatment of the recipe. Neither a source's asserted well-definedness nor low-size agreement supplies the missing all-size semantics.

## Finite geometry with a defensible p.86 reading

An arc r=(a,b) has level n−(b−a−1)/2 and sites at every original integer column a≤j<b. Its depth at j counts strictly inner arcs crossing j. The cross diagram is the finite row/column incidence relation with original arc identifiers retained; marks choose one incident column per arc. Content is the count of marks at each original column. A configuration, not just its content, is retained as the recipe's initial choice.

The p.86 phrase about complete rows admits the following **relative-grid reading**, consistent with Figure3.6.1.2. A candidate rectangle [l,r]×[u,v] is valid if, at every level h∈[u,v], its sites in columns [l,r] are either all present or all absent. Thus a longer original arc row may be sliced by the rectangle: the figure's columns3–5 rectangle includes the complete c4 segment and proper segments of c5,c6. Requiring every met *original* arc row in full is ruled out by that figure.

For any nonempty subset of current marked crosses, compute its ordinary coordinate bounding box. Keep it exactly when it satisfies this full-or-empty row test. If it fails, there is no valid containing rectangle under this reading: enlarging cannot repair a partially filled intermediate row. This interprets the source's “possibly empty” qualification. The fence is the inclusion-maximal kept boxes over all nonempty mark subsets. Singleton bounds are one-by-one, as explicitly required on p.86. All operations are finite and deterministic once the current ordered diagram is fixed. This is a disclosed reading, not a claim that the prose uniquely fixes it.

For a fence rectangle, its nonempty horizontal site intersections are lattice segments. A segment is effective precisely when its mark lies inside the rectangle; an intersecting row whose mark lies elsewhere is potential. A cross is exclusive when it belongs to exactly one maximal fence rectangle. The extremal-level condition on p.88 can be checked against the marked rows of that rectangle. Local versus global extremality should be stated, rather than hidden in a predicate; the inspected text does not explicitly disambiguate that scope.

**Useful exact lemma:** if an i-mark is exclusive to rectangle R, all current i-marks lie in R. Any pair of same-column marks spans a valid width-one box, which extends to a maximal fence rectangle. That maximal rectangle contains the exclusive witness and must therefore be R. This lemma locates the whole color group; it does **not** justify deleting its shared occurrences.

## What a complete trace must retain

A trace state needs the following concrete finite data, not only (y,z) factors:

1. Surviving original arc IDs and their row levels; original site relation and a current site relation.
2. An ordered partition of original columns into current grouped classes, with every mark retaining its original column/color role. If a quotient is used, the map and induced site relation must be explicit.
3. Remaining marks and content, both by original color roles and grouped columns. Deleted marks/rows remain in an allocation ledger.
4. The actual current fence; for each rectangle its row segments, effective/potential status, mark memberships and exclusive memberships.
5. For a chosen rectangle/color, the extremal exclusive witness, the effective-row pool, the exact selected subset, the chosen local multiplicity z, and the Gaussian factor [y choose z].
6. Whether the fence is frozen during a local phase or recomputed after each row deletion; the source says re-fence after grouping but does not specify all intermediate timing.
7. Exact partial-row deletion, the next partition and the eligibility rule for each merge, with an account of which color distinctions the preceding allocation factor already counted.
8. A terminating terminal one-rectangle sampling phase recording actual successive row pools/subsets. Unpaid distinctions among its remaining colors must still contribute the ordinary Gaussian multinomial.

The initial short-arc deletion on p.87 is a separate forced step: delete each original one-site arc and its chosen mark, decrementing its content and recording factor1. It must not silently become a general permission to merge every pair of residual twin columns before counting their color allocations.

A chosen-trace family can assign **one** complete such trace to every attained content of **every** matching, then form one vector per matching by the source's Schur/major-index sum. It must not sum vectors from all traces into a larger span. To make “legal trace” fully meaningful, the local update in items5–7 still needs the source bridge below. An arbitrary next partition tagged legal, a desired Gaussian answer, or a product whose value at1 has the correct cardinality is insufficient.

## Two concrete delimiters for proposed updates

### Rejected whole-color deletion rule

Take n=4, arcs in outer-to-inner order (1,8),(2,7),(3,6),(4,5), and marks (3,6,3,4). Their levels are1,2,3,4. Delete the forced short arc at line4. The fence consists of

* R1: column3, levels1–3; outer and inner marked3 rows are effective, the middle row marked6 is potential.
* R2: columns3–6, levels1–2; the outer3 and middle6 marks are effective.

The inner3 is exclusive to R1, while outer3 is shared. If a proposed rule counts global k3=2 from y=2, deletes *both*3 rows, and merely re-fences, it outputs1. The actual fiber has exactly two configurations: (3,6,3,4) and (6,3,3,4). Thus whole-color deletion is a rejected interpretation, not a confirmed source error.

Keeping only exclusive-row deletion could retain the shared occurrence. Alternatively the owner's partial-z interpretation charges [2 choose1] and then groups the residual3,6 colors after removing the exclusive inner row. Both can match this example; this numerical agreement does not decide which transition is the intended recipe. A local orbit/allocation invariant is needed.

### Rejected premature twin collapse

For n=3, arcs (1,6),(2,5),(3,4), marks (2,4,3), delete the short line3 row. The two surviving rows admit columns2 and4 identically. Nevertheless those colors still have two assignments and need [2 choose1]. Collapsing all twin columns immediately yields1 and erases an unpaid distinction.

Twin-column equality is useful as a safe *incidence* quotient: union and intersection projections then agree and every original mark stays incident. It does not establish that color distinctions have already been counted. In the n=4 partial-z suggestion, the same factor [2] is charged before grouping; charging it again would double count. Consequently an ordered column partition plus row deletion, without an allocation ledger or a proved equivalent local invariant, is not an adequate complete state.

These examples were checked directly on finite configurations. No source defect is attributed to them because the rejected updates are interpretations of ambiguous prose, not fully verified original rules.

## Canonical labeled-slot model: exact finite construction and checked argument

For content k, expand each color j into k_j consecutive ordered labeled slots. Order arc rows innermost first by increasing (endpoint gap,left endpoint). Write

    a_r = number of slots in I_r − number of proper descendant rows,
    B_r = number of slots strictly left of I_r − number of earlier disjoint-left rows.

Every earlier row is a proper descendant or disjoint. Therefore, after any valid choices on earlier rows, the available slots in I_r form one interval in the ordered remaining-slot list, of length a_r and starting at B_r. For attained contents every a_r is positive. Choosing the local rank l_r∈{0,…,a_r−1} is a bijection from the product of these finite intervals to legal labeled permutations: recover it greedily by selecting remaining position B_r+l_r. Completion holds because later capacities are independent of the earlier choices. The Lehmer inversion count is exactly ΣB_r+Σl_r. Hence the labeled generating polynomial is q^(ΣB_r)∏[a_r]_q.

Permuting slot labels within each original color block preserves legality. With the convention w=row→slot, this parabolic acts on slot values **on the left**; inverse permutations convert the statement to right cosets. Stable assignment of consecutive slot labels to each color's occurrences gives the minimal parabolic representative. Every legal w uniquely factors into that representative and a within-block permutation, with additive inversion length. The labeled polynomial therefore factors by ∏[k_j]_q!. The all-leftmost greedy legal permutation is already a minimal color representative, has inversion ΣB_r, and proves the normalized colored polynomial has nonnegative exponents and coefficients.

This gives an entirely canonical candidate

    Φ_slot(c,k;q) = Σ_(actual configurations α of content k) q^(inv(colorword(α))−ΣB_r),

equivalently the normalized parabolic quotient. It is not an arbitrary numeric factorization. The ordering and weight are fixed by actual original rows, colors and slots.

The remaining **source bridge is genuine**: the source defines φ by its successive Gaussian counting-fence factors, rather than by this inversion statistic. To identify them, one must show every chosen legal fence phase corresponds to an ordered finite-row subset allocation, with the source's exact partial-deletion/regrouping rule, and that its normalized inversion generating polynomial factors as [y choose z] times the residual one. That entails precise treatment of potential rows, shared marks and already-paid color distinctions. Agreement at q=1 or on printed examples does not establish this identity. Until that bridge is proved or a source-supported deterministic operational reading is reviewed, Φ_slot must be labeled a candidate mathematical normalization, not the registered original φ.

## Concrete queue state and geometric rectangle bridge

The owner's tree-queue construction supplies the missing paid/unpaid ledger for a canonical **candidate** implementation. The following is an exact finite combinatorial construction, not just a factorization of numbers.

Give the arc containment forest its immediate-child relation. For node v write I_v for its column interval, N_v for its subtree size and b_v=K(I_v)−N_v. Attained content implies b_v≥0; each root has b_v=0. Direct columns of v are those in I_v but in no immediate child's interval. For v the ordered input origins are its children and direct columns, arranged geometrically left to right. A child w supplies a queue of length b_w. Direct column j supplies k_j identical labels j. Their total length is

    sum_child b_w + sum_direct k_j = b_v+1.

Choose a word of input-origin indices with these multiplicities. Stably interleave the input queues according to that word, consume the head as the label assigned to arc v, and return the tail of length b_v. Repeat bottom up; every root returns the empty queue. The local Gaussian multinomial is the inversion generating function of these actual ordered-origin words. Thus an input column may carry an internally ordered queue of original colors, rather than being an unrecorded merger that discards distinctions.

There is an explicit inverse from every actual configuration. For node v, list labels consumed by strict ancestors whose colors lie in I_v, ordered from the closest ancestor outward; this is its returned queue. Prepend v's own label. Project this combined sequence to each input origin. A direct-column projection is exactly k_j identical copies; a child-origin projection is precisely that child's returned queue. The resulting origin word uniquely determines the local stable interleaving. Consequently queue data and actual configurations are in bijection, for all sizes. The surviving original-color roles are retained throughout, so both n=3 and n=5 unpaid-shuffle diagnostics are represented correctly.

Local origin inversions also match the normalized global statistic. A pair of consumed labels contributes at the first node where their origin queues meet, provided both labels remain present before the earlier consumption. Their origin order there is their geometric color order. Global inversions not represented this way are exactly those forced by a later-consumed label lying strictly to the left of an earlier row's interval; these are counted by ΣB_r. This gives the pointwise identity sum(local origin inversions)=inv(colorword)−ΣB_r. The script checks both the inverse and this identity pointwise in the recorded examples.

The local multinomials telescope:

    product_v [b_v+1]! / (product_child_w [b_w]! product_direct_j [k_j]!)
      = product_v [b_v+1] / product_j [k_j]!.

Since b_v+1=a_v, this is the capacity quotient. The queue bijection explains the factors rather than using this equality as their definition.

A useful **actual-fence geometry lemma** connects this state to p.88. Once all strict descendant rows of an innermost remaining arc v have been removed, every surviving row meeting I_v is v or an ancestor and contains all of I_v. The bounding box of the current marks whose original colors lie in I_v is therefore a valid relative-grid rectangle. It has b_v+1 effective rows: all descendant marks have been removed, leaving v's mark and exactly b_v ancestor marks. It is maximal among mark-generated boxes. Adding an outside-I_v mark would make v's own row partial, while all inside-I_v marks were already included. Thus v's mark is exclusive to this actual fence rectangle. This provides a concrete geometric single witness and effective-row pool for every node.

This improves the bridge substantially, but does not silently settle the source's deletion prose. The queue phase samples **all** input-origin allocations to that row pool, retires v's arc row, and carries the ancestor roles in the tail. The source instead speaks of deleting single p_i marks/rows while continuing other singles, then grouping the remaining p_j. Identifying the two requires an explicit reading of whether a row is deleted from a temporary allocation pool or from the whole arc diagram, or a proved reordering of the source's successive sampling phases. Merely counting the exclusive origin and immediately collapsing all other colors is insufficient: the n=5 example below loses an internal factor.

For the fully nested n=5 arcs (1,10),(2,9),(3,8),(4,7),(5,6), use marks (5,6,7,4,5). After the forced short row is removed, v=(4,7) has effective marks4,6,5 and a potential row marked7. Only mark4 is exclusive to its rectangle; the other two share a wider parent rectangle. Its queue inputs are direct4, direct6, and a child-returned5, each of length1, so its full allocation factor is [3][2]. Charging only [3 choose1] and forgetting the internal relative order of shared5,6 misses [2]. The next parent supplies [3], giving total [3]^2[2] and18 actual configurations. This is a delimiter for an incomplete grouping interpretation, not an established source error.

## Executed tests and n=2 consequences

`parabolic-slot-check.py` independently enumerates legal labeled permutations and all local-rank tuples for the n=4 diagnostic and both printed p.88 examples; it checks contiguous remaining-slot intervals, every inversion decomposition, color-parabolic length additivity, greedy minimality, and direct normalized colored sums. Results:

* n=4: a=(1,2,2,1), ΣB=2, Φ_slot=1+q.
* Printed first example: a=(2,1,1,3,2,1), ΣB=7, Φ_slot=[3][2]=1+2q+2q²+q³.
* Printed second example: a=(3,1,1,3,2,1), ΣB=7, Φ_slot=[3]=1+q+q².
* n=3 unpaid-twin diagnostic: a=(1,2,1), ΣB=1, Φ_slot=1+q.

A necessary Gaussian-product screen used direct colored configurations for every matching through n=7: 138,749 attained contents and635,201 configurations cumulatively. All45,088 fibers of sizes2,3,5,7,11,13 had normalized polynomial [fiber]_q; no prime-fiber obstruction was found. This finite screen proves neither general Gaussian factorization nor the source bridge.

For n=2 the actual source traces do not encounter these unresolved operations. Matching(12)(34) has only forced short rows; matching(14)(23) has one forced inner row and then one surviving marked cross. Each attained content has factor1, with no overlapping rectangle, shared mark, nontrivial color allocation or grouping choice. Thus every disclosed sequential reading respecting those explicit forced/singleton clauses gives φ=1 for these contents. This is a direct finite check, not an all-size independence theorem. It preserves the existing counterexample while the full-size definition obligation is addressed.

No Lean builds, native state changes, English changes, new agents or repeated54-contraction tests were made. This document grants no endpoint acceptance, proof credit or original-source equivalence for the candidate normalization.

## Bound inputs and artifacts

* `source/2302.09354v2.pdf`: `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`
* `docs/research/full-source-statement-design.md`: `6bb1874b271e1f426239cb36e06abb45e61df8d098a7c34c5a8b6b9e03ac7da9`
* `docs/research/parabolic-slot-check.py`: `2a4d5c44a819d9c33c51a1de81456deb876d17a70d5b72a623bf6c9f9926b3eb`
* `docs/research/parabolic-slot-check.json`: `ca426b46ea4df7014a220651e2174e8c11f133d234c585e836e4fe94431df961`

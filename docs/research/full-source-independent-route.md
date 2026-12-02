# Independent all-size source-statement route

Scope: source/design review only. Read the existing full-source-statement design and Nge arXiv:2302.09354v2 §§3.1,3.5,3.6, printed pp.79–80,84–91. Original PDF SHA256 a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb. No English, Lean, state or engine edits; no build or new agent.

## Main conclusion

One complete recipe trace per matching, containing one fiber subtrace for every attained content, is the right data shape. Proving that **every** admissible n=2 family fails invariance would refute even the existential-family all-size TL assertion. This requires no global choice-independence theorem and no proof of trace existence for all n. It does require explicit all-size recipe semantics before calling the formal statement a faithful translation. Merely supplying an `IsNge` predicate or numeric factorization is insufficient for equivalence.

The current design is not yet ready for an exact all-source registration. Its stated unresolved fence/regrouping semantics are genuine, and its grading/output/certificate passages are stale: use the literal theta(t) convention in the official original definition, retain worked theta(t²) as a separate reading, and replace the old coefficient functional by the accepted grading-uniform one. Full TL factorization also needs a disclosed coefficient-parameter/normalization reading absent from the original text.

## 1. Explicit source data, for all n

Retain the declared Laurent ring R=C[t,t^(-1)], all n>=1, all 2n ordered endpoints, and all nodes i in {1,...,2n-1}. Use the free creation-polynomial realization, complete annihilation coefficient-shift maps, actual partition Schur determinants, integer Durfee statistic and full size<=n sum for Sigma from the design. These are all-size definitions, not low-degree tables.

A matching is a perfect noninterleaving pairing. An arc r=(a,b) admits each line a<=j<b. A configuration chooses one admitted line on every arc; its content k records all line multiplicities. `Content(c)` is the finite attained image. Distinguish contents from configurations: sum each content once, with its Gaussian fiber weight, not once for every representative.

Define `MatchingTrace(c)` as a finite collection with **one actual completed source-counting subtrace for every k in Content(c)**. Each subtrace includes its representative configuration, all local geometric choices, state changes and binomial factors. Define `Family(n)` as one such `MatchingTrace(c)` for each crossingless matching c of size n. Thus one matching trace does not mean choosing only one content/configuration and discarding the others.

For an explicit grading read e in {1,2}, the output is

v_D(c)=sum_(k attained) sum_(multipartitions lambda_j of k_j)
 t^(-ell_D(c,k)) phi_D(c,k;t²)
 product_j theta_(lambda_j)(t^e) product_j s_(j,lambda_j).

Here e=1 is the literal displayed grading rule; e=2 describes the worked-example exponents. Theta is the sum over standard tableaux of q^major, without multiplying by an additional ungraded tableau dimension. Phi is the product of the **recorded legal** Gaussian factors. This gives one polynomial per matching for each chosen complete trace family.

### A useful all-size depth lemma, independent of the fence algorithm

For a fixed line j, all arcs covering j form a chain under nesting. Put a_j=#arcs covering j and d_r=#proper ancestors of arc r. For each allowed cross (r,j), its top-to-bottom depth is

ell(r,j)=a_j-1-d_r.

Proof: every other arc covering j is either a proper ancestor or a proper descendant of r; there can be no disjoint or crossing arc covering that line. Exactly the descendants are above r in the source's below-baseline drawing. Therefore, for a configuration of content k,

ell(config)=sum_j k_j(a_j-1)-sum_r d_r.

This is content-dependent, independent of the chosen representative, for direct combinatorial reasons. It can replace an unproved appeal to source Lemma3.6.3 for depth. It does not establish Phi independence.

## 2. Correct quantifiers; what does and does not follow

For a fixed family D at size n, set W(n,D)=span_R{v_D(c):c runs over ALL size-n matchings}. This is one vector per matching. It is never the span over all possible trace outputs.

A transparent full operational positive assertion can say

for every n>=1, there exists D:Family(n), together with an inherited TL factorization of the prescribed Sigma operators on W(n,D).

A global common TL parameter should be quantified outside the n quantifier if the intended representation uses one Jones parameter for all sizes. In any case, the counterexample is independent of that parameter. One can instead state the arbitrary-choice reading with `for every D:Family(n)`; however that is a stronger positive assertion unless recipe independence has been established. Do not silently call these logically equivalent.

The existential-family formulation is a necessary consequence of the author's construction-plus-conjecture: any genuinely specified source family supplies such a D. Refuting this weaker positive assertion is a stronger negative result and therefore refutes every possible source-selected family, without needing source choice independence. But **necessary consequence is not automatic biconditional equivalence**. Equivalence with the author's single well-defined vc requires either (a) verified recipe independence plus existence, or (b) explicitly declaring and justifying the existential operational reading as the chosen source interpretation. A PR should say which is being registered.

Avoid quantifying first over one global family D for all n in a universally quantified premise: if no global family has yet been built, this can be vacuous, and using a size2 counterexample would require constructing all other sizes. Quantify local families after n, or use an existential complete-family assertion that a hypothetical positive theorem itself supplies.

## 3. Full TL compatibility, rather than arbitrary actions

The source's p.80 preservation sentence explicitly concerns the p.84 Sigma operators. An abstract TL action on W does not suffice. The factorization must include the commuting-square equation, for every generator i and w in W,

inclusion(rho(b_i)(w)) = Sigma_(i,n)(inclusion(w)),

where rho is the TL-algebra representation and b_i is its prescribed braid element. Then generator preservation follows immediately; no assumption of faithfulness is needed. This is the exact bridge used by the n=2 obstruction.

I inspected the p.79 diagram directly: A multiplies the cup-cap generator U_i and A^(-1) multiplies the straight-through identity, so b_i=A U_i+A^(-1)1; the loop parameter is delta=−A²−A^(-2). Replacing A by A^(-1) gives the swapped convention, equivalent under existential A, but the citation should identify the actual diagram correctly. TL relations are U_i²=delta U_i, U_i U_(i±1) U_i=U_i and distant commutation. Equivalently a representation of the explicitly presented TL algebra supplies these endomorphisms.

**Parameter gap:** the source does not give a relation between A and t, nor explicitly say that A must be a Laurent unit of C[t,t^(-1)]. Existential A in R^× is a coherent fully disclosed reading, but excludes e.g. square-root parameter extensions unless a separate normalization/extension argument shows they are covered. It is not an automatic exact translation of all conceivable intended Kauffman parameter choices. Requiring A=t would be invented. Normalizing braid generators by a writhe character also cannot be silently inserted into an assertion advertised as the exact printed factorization.

A useful robust auxiliary endpoint can quantify over any nontrivial C-algebra S equipped with an R-algebra map and an invertible A in S, and require compatible TL maps on the coefficient-extended prescribed span. The same polynomial certificate evaluates to 2 in S and hence remains nonzero. Thus parameter extensions and normalizations that preserve linear compatibility cannot evade the obstruction. This proves more coefficient-robust failure, but should be documented as an auxiliary/generalized assertion; it does not resolve the source's missing A/t identification by fiat.

## 4. Forced n=2 route for every trace family

For A=(12)(34), the only attained content is (1,0,1); its representative and forced short-arc deletions are unique and every Gaussian factor is1. Thus v_A=xz for every admissible local trace.

For B=(14)(23), the inner short arc forces line2, while the outer selects line1,2 or3. Each of the three attained contents has a singleton configuration fiber. Initial depths are0,0,1 for these cases. Direct forced/singleton source steps contribute only Gaussian factors1. This must be proved from the actual legality rules, not stored in `Family` as an assumed desired output. It yields

v_B=xy+yz+t^(-1)H+cE,

with c=1 under the literal definition and c=t under the worked-example grading. The accepted stronger coefficient lemma permits arbitrary c, so any unresolved alternating reading is irrelevant.

The full source operator specializes, by enumerating every partition of size<=2, to the current finite Sigma. Its image of v_A is

xz−t^(-1)(xy+yz)+t^(-2)H+E.

The ordinary-polynomial functional

L=t²([H]+[y²])−t[xy]

annihilates E, v_A and v_B for all c, but takes value2 on that image. Therefore **for every complete admissible Family(2), no inherited factorization exists**, even after allowed nontrivial C-algebra coefficient extensions. A hypothetical full positive assertion supplies its own D at n=2, and the contradiction completes the negative all-size theorem. No all-n existence or independence theorem is used in this extraction.

## 5. Exact remaining construction gap

The admissibility relation must still be concretely defined. A plausible reading of the fence geometry is: consider bounding rectangles of nonempty subsets of marks; retain rectangles whose intersection with each retained diagram level is a full grid segment or empty; singleton rectangles are explicitly one-by-one; the fence consists of inclusion-maximal retained rectangles. This reproduces the pictured narrow/broad fence rectangles better than requiring every entire original arc-row met by a rectangle to be contained. It is a candidate reading, not yet a certified source-equivalent implementation.

The principal unresolved operation is the p.88 overlap/elimination/regrouping update. The text says to choose an extremal single occurrence, count all p_i^(k_i) using y_i effective segments, delete single occurrences and their curve rows, continue with other singles, then regard the remaining indices in the chosen rectangle as one column. It does not specify how residual non-single occurrences of the same i are allocated, which exact rows are deleted in a multiple-rectangle case, or how column regrouping changes later rectangle inclusion/multiplicity. A guessed transition relation could admit vectors never produced by the source, or exclude legitimate ones. That is a formulation gap, not a proved false source theorem.

A numeric condition `product binomial(y,z)=card(actual fiber)` is a transparent overapproximation, not an equivalent recipe: equal integers can have different Gaussian lifts. It may be useful as a **weaker necessary-condition intermediate theorem** (its n=2 singleton fibers force every Gaussian factor to be1), whose negation still implies the source obstruction after a proved recipe-to-overapproximation map. It cannot replace the advertised full original recipe definition or be mislabeled exact admissibility.

Minimal honest closeout: fix and source-justify these local state transitions and disclose the A/coefficient convention; then define the all-size family and full TL compatibility first, run source endpoint review, and derive its negation through the existing n=2 result. Until those source-design obligations are settled, do not advertise an exact fully equivalent all-size formalization or disguise the finite certificate/opaque assumptions as that endpoint. Independent finite verification can continue unchanged.

# Independent replacement-target review

## Nge, arXiv:2302.09354v2: confirmed n=2 obstruction

**Decision:** accept the counterexample to the intended inherited-action formulation of Conjecture 3.6.4. The source's isolated final conjecture does not specify the action, so state the scope explicitly. No claim is made against the vacuous possibility of placing some unrelated Temperley–Lieb action on the abstract span.

Read the actual v2 PDF (front matter identifies 21 February 2023), especially printed pp.79–85 and 86–91. Rendered the operator formulas and the cross diagram to check extraction, orientation and the parameter conventions.

The action is genuinely part of the stated intent: §3.1, printed p.80/PDF p.98, says verbatim: “Hence, the vector subspace spanned by the crossingless matchings is conjectured to be preserved by the braid operators via the Temperley-Lieb representation.” Immediately below, the outline identifies §3.5 as defining those braid operators. Thus invariant span under the printed Σ is a necessary condition of the announced construction.

Work over characteristic zero and specialize the Laurent parameter to t=1. Use n=2, so the graph is A3 and degree is m=2. Write pi=p_i^(1), qi=q_i^(1), and H=p_2^(2), E=p_2^(11), with H+E=p2². All vectors below act on the vacuum v0. There are exactly two crossingless matchings: the partner of endpoint 1 is 2, 3 or 4. Partner 3 would force the intersecting pair (24); partners 2 and 4 force respectively (34) and (23). Thus the complete list is:

- a=(12)(34), giving va=p1p3 v0;
- b=(14)(23), giving vb=(p1p2+p2²+p2p3)v0.

These follow directly from the §3.6 construction. For a there is one cross choice per arc. For b the inner arc can only choose vertical line 2, while the outer arc chooses 1,2,3. At t=1 all three spreading coefficients are 1, and the repeated-index choice decomposes as H+E. Figure 3.6.1.1 (printed p.86/PDF p.104) draws arcs below the baseline: inner line-2 cross has ell=0; outer line-2 cross has ell=1. This agrees with the generic vector vb=(p1p2+p2p3+t^(-1)H+tE)v0, although the t=1 argument avoids all grading-presentation ambiguities.

The Durfee statistic gives d_empty=0,d_(1)=1,d_(2)=2,d_(11)=0. Thus §3.5, printed p.84/PDF p.102, gives

Σ_(2,2)=1-p2q2+H q_2^(11)+E q_2^(2) at t=1.

The explicit adjacent-node relation in §3.3, printed p.82/PDF p.100, is

q_i^(r)p_j^(s)=p_j^(s)q_i^(r)+p_j^(s-1)q_i^(r-1) for |i-j|=1.

It yields q2(p1p3v0)=(p1+p3)v0 and q_2^(2)(p1p3v0)=v0. Since q_2^(11)=q2²-q_2^(2), it also gives q_2^(11)(p1p3v0)=v0. Therefore

Σ_(2,2) va = (p1p3-p1p2-p2p3+p2²)v0.

If this were αva+βvb, coefficients of p1p3 and p1p2 force α=1 and β=-1, but the coefficient of p2² would then be -1 instead of +1. The Fock construction in §3.4 identifies these as independent creation-algebra monomials. Hence the two-dimensional span is not invariant. Any nonzero scalar renormalization of Σ, or addition of a scalar identity term as in the usual braid/TL change of generators, leaves the same obstruction.

There is no specialization loophole: the two source vectors have distinct pivot monomials p1p3 and p1p2 with unit coefficients for all t. The generic action is

Σ_(2,2) va = [p1p3-t^(-1)(p1p2+p2p3)+t^(-2)H+E]v0.

Membership in span{va,vb} forces α=1,β=-t^(-1) from the mixed coefficients, whereas the H coefficient would have to be -t^(-2) and is +t^(-2). This is already a contradiction over C(t), with no specialization needed.

**Source-error record:** precise affected claim is the span invariance asserted in §3.1 p.80 and intended by Conjecture 3.6.4 p.91, under §3.5's operators and §3.6's vectors. Confirmed counterexample above satisfies n=2, graph A3, m=2, characteristic zero, and the printed definitions. The defect is an overstrong conclusion for these particular formulas. It does not assess the established type-B braid results in Chapters 1–2, nor establish a counterexample to an unspecified alternate TL action. Conjecture 3.6.5's proposed procedure loses this required representation input; no independent numerical claim about all possible Jones-polynomial constructions is made.

**Status search:** the thesis/ANU repository and current arXiv PDF still advertise the conjecture. Targeted searches for the arXiv ID, author/Fock/TL terms and counterexamples did not locate a published resolution. This is bounded search evidence, not worldwide novelty certification.

**Owner-theory relevance:** string creation/annihilation contractions and the S2 group-dot projectors (1+s)/2 and (1−s)/2 organize the H/E split of p2², using the owner's finite-parabolic diagrammatic calculus in its smallest symmetric-group case. The same strings encode two annihilator strands contracting with the two distinct-color creator strands. This is useful bookkeeping, but the explicit counterexample needs only the thesis's own Heisenberg relation and degree-two Schur decomposition. Full Mackey decomposition and the owner's deeper bicategorical results are not essential; do not claim otherwise.

## Additional source-local defect: printed inverse operator

A separate direct degree-two calculation finds that the printed primed operator is not inverse to Σ for general t. Let [2]=t+t^(-1), [3]=t²+1+t^(-2). At one node, the same-node relation gives q1 H=[2]p1, q1 E=[2]p1, q^(2)H=[3], q^(2)E=1, q^(11)H=1, q^(11)E=[3] on the vacuum. Substitution in the exact printed formulas gives

Σ H=t² E,
Σ′ E=(t^6+t^4-1)H,
Σ′Σ H=(t^8+t^6-t²)H ≠ H.

For example t=2 gives 316H. This refutes the first inverse identity proposed in the Strategy of Proof immediately after Conjecture 3.5.1 (printed p.85/PDF p.103), as printed. It need not mean Σ alone cannot satisfy braid relations with some different inverse. Retain as a separate formula-level finding; it is unnecessary for the n=2 span counterexample.

## Bodish–Brundan–Elias, arXiv:2410.15167v3

Read the introduction's full hypotheses and exact conjecture. The field has characteristic different from 2, l has matching parity with t∈{0,1}, the polynomial invariant algebra A=k[x1,...,xl]^(Sl) is graded with |xi|=2, and the target uses extended singular Soergel bimodules of type Dl, including the graph-automorphism twist in B's left action. The conjecture on p.5 is full faithfulness of the specific C-linear graded monoidal functor Θ, hence equivalence after graded Karoubi completion. A Grothendieck-ring isomorphism is already proved and is insufficient for full faithfulness.

The source states the missing difficulty precisely: dimensions on the source category side and bases for Hom_(A-A)(A,B^[2n]) are not established; adjunction alone fails to determine the relevant bilinear form because the module V(l) is reducible over the coideal algebra. The 2026 journal abstract (Representation Theory 30, 68–133, DOI 10.1090/ert/710) still calls the equivalence a conjecture. No complete positive proof or counterexample was found here. General group-algebra Mackey calculus does not establish the polynomial-invariant Frobenius-extension morphism bases required for full faithfulness. Leave this candidate unresolved; do not claim a practical full route from the owner manuscript alone.

## Bound source artifacts

Source PDF and the relevant rendered/extracted pages are bound by SHA-256 in `nge-independent-source-provenance.json`. That inventory includes printed pp.79–91 (PDF pp.97–109, selected pages), covering the explicit preservation claim, Heisenberg/Fock definitions, operator formula, cross construction and final conjectures. Rendered inspection directly checked PDF pp.102,104,108; surrounding source text was read from the version-bound PDF extraction. No Lean builds or repository edits were performed.

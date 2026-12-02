# Focused source check: Lemma3.6.3 proof display

2 December2026. **Confirmed finding: a missing Schur multiplicity in a proof display.** This finding is scoped to that display and its subsequent scalar q-factorial equality. It is not a verdict that the whole of Lemma3.6.3 is false, and it does not change the frozen matching-vector definition or the n2 counterexample.

## Exact source and reading

Freshly extracted and visually inspected the actual original PDF at printed p.83/PDF101 and pp.90–91/PDF108–109, not only earlier notes. Source: Nge, arXiv:2302.09354v2, local `source/2302.09354v2.pdf`, SHA256 `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`. Fresh page images are `/tmp/nge-source-precision-101.png`, `...-108.png`, and `...-109.png`.

On p.83 the general partition-labelled creation element is defined by the Jacobi–Trudi determinant, and the accompanying paragraph explicitly identifies the Schur-function construction. Thus p_i^lambda is a single Schur element indexed by a partition, not the sum of f^lambda copies or an index over individual tableaux. Page90 separately defines theta_lambda as a sum over **all standard tableaux** of that partition. Page91, proof of Lemma3.6.3, first paragraph, prints the unweighted partition-sum identity

`p_i^k = sum_(lambda partition k) p_i^lambda`

and then the corresponding unweighted scalar spreading-polynomial sum as a q-factorial. The displayed index is partitions, with no tableau index or multiplicity. The surrounding text does not redefine that sum as a multiset sum.

## Verified three-box discrepancy under the source's hypotheses

Take n3 and the fully nested matching `(1,6),(2,5),(3,4)`, with every mark on line3. This is an attained content k_3=3, all other k_j=0. Its fiber has exactly one configuration; its Gaussian configuration factor is1. The three depths are2,1,0, so ell3. It is therefore a permitted instance of the proof's repeated-index case.

Put h1=p_i^(1), h2=p_i^(2), h3=p_i^(3). The actual Jacobi–Trudi polynomials are

`s_(3)=h3`,

`s_(2,1)=h1*h2-h3`,

`s_(1,1,1)=h1^3-2*h1*h2+h3`.

Their unweighted sum is `h1^3-h1*h2+h3`, which differs from h1^3 by the nonzero free-creation polynomial `h3-h1*h2`. The correct Schur expansion is

`h1^3=s_(3)+2*s_(2,1)+s_(1,1,1)`.

Thus the displayed expansion needs the standard tableau multiplicities f^lambda (here1,2,1).

There is one standard tableau of shape(3), two of shape(2,1) with major indices1,2 (the latter polynomial is explicit on source p.90), and one of shape(1,1,1) with major index3. Hence

`theta_(3)=1`, `theta_(2,1)=t+t^2`, `theta_(1,1,1)=t^3`.

The unweighted sum is `1+t+t^2+t^3`, of value4 at t1. By contrast `[3]!_t=(1+t)(1+t+t^2)=1+2t+2t^2+t^3`, of value6 at t1. Evaluating at t1 removes the depth shift and either source grading convention, so the discrepancy cannot be repaired by that separate grading ambiguity. If sp is extended linearly to the **raw** vector h1^3, its correct scalar expansion is `sum_lambda f^lambda sp(s_lambda)`, not the printed unweighted sum. Up to the explicitly prescribed depth/parameter factors, that weighted tableau polynomial is the q-factorial in this example.

## Disposition and limits

The proof's unweighted Schur expansion and its use of the unweighted scalar sum as a q-factorial are confirmed incorrect as written. A correct ordinary expansion inserts f^lambda; a scalar linear extension of sp must insert the same coefficients. No source-corrected full proof of Lemma3.6.3 is claimed here.

This example does **not** falsify the lemma's first conclusion: its unweighted spreading-polynomial sum has four nonzero terms, exactly ell+1. With the literal grading it is `t^-3(1+t+t^2+t^3)`; with the worked-example grading it is `t^-3(1+t^2+t^4+t^6)`. The lemma's second phrase, about the total number of basis elements required, does not unambiguously distinguish distinct Schur support from counting repeated summands. The correct raw expansion has three distinct shapes but four summand copies. This check therefore records a proof-display error rather than attributing a false complete lemma conclusion from ambiguous wording.

## Frozen matching-vector coefficient: no second f^lambda

The source's step8 on p.91 sums the weighted contributions of basis vectors indexed by membership in a set/image; its coefficient prescription in step7c–d already contains theta_lambda. At t1, theta_lambda(1)=f^lambda. For this unique-fiber example the frozen definition

`v_c=sum_lambda theta_lambda(t)*s_lambda` with the prescribed common factors

therefore specializes to coefficients1,2,1 and exactly the actual raw configuration vector h1^3. Adding another f^lambda would give coefficients1,4,1 and would fail this raw t1 comparison. Thus the frozen distinct-basis-vector sum with **one** theta factor is the supported coefficient reading. The scalar linear-extension issue in the proof is a separate operation; correcting that scalar identity is not a reason to multiply step8's vector coefficients a second time.

No English, native, Lean or ledger file was edited; this is a source-check note for root's disposition. The n2 case has f^lambda=1 for both two-box shapes and is unaffected.

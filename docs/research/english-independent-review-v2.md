# Independent English review, grading-uniform revision

**Decision: accept.** Read the entire revised TeX, all five PDF pages, and all five current rendered previews in `evidence/english-preview-v2`. Re-inspected the original source's printed p.90/PDF108 directly as an image. No new English repair is necessary. This review supersedes the earlier English acceptance for the current manuscript; v1 records remain historical evidence, not current source-coverage certificates.

## Earlier-review correction and original-source comparison

My v1 review incorrectly treated the grading used by the worked example's simplified exponents as the literal displayed definition. The revised manuscript makes the distinction explicit. Source Section3.6.2, step7(d), printed p.90/PDF108, displays theta(t)·phi(t²)·t^(−ell), with the substitution attached to the phi factor, while its alternating worked example simplifies as though the theta factor were also evaluated at t². In that example theta=t, phi=1+2t+2t²+t³ and ell=4: leaving theta unchanged yields t^(−3)+2t^(−1)+2t+t³, whereas the printed simplified result is t^(−2)+2+2t²+t⁴. This is the source-local grading discrepancy recorded by the revision. The paper does not relabel the worked-example reading as the source's literal definition.

For the nested four-point matching, the displayed rule gives vB(1)=xy+yz+t^(−1)H+E; the worked-example grading gives vB(t)=xy+yz+t^(−1)H+tE. The two matchings, marked-cross choices, depths and symmetric H coefficient are identical under both readings. For A, the unique configuration gives xz. For B, the outer arc selects line1,2 or3 while the inner arc selects line2; mixed choices have depth0, and the repeated line2 choice has total depth1. All counting factors are1. The two major-index polynomials are1 andt, giving precisely the two reported E coefficients. The corrected paper retains these complete source cases rather than choosing a new convention.

Original mathematical target is unchanged: Conjecture3.6.4 with the inherited-action meaning explicitly stated in Section3.1, printed p.80/PDF98, which requires preservation by Section3.5's operators. The manuscript's abstract names that exact target, distinguishes both source readings, and limits its counterexample to the prescribed action. It does not claim that the vector space admits no abstract Temperley–Lieb action or separately solve Conjecture3.6.5.

## Uniform proof check

Write E=y²−H and, in the independent channel coordinates, f=a·xz+b·xy+d·yz+r·H+s·E. The ordinary polynomial coordinates satisfy [H]f=r−s and [y²]f=s. Therefore the new Laurent-linear functional

L(f)=t²([H]f+[y²]f)−t[xy]f

is exactly t²r−tb on this subspace, and L(E)=0. It follows, with no restriction on the Laurent polynomial c, that

- L(vA)=0;
- L(vB(c))=t²((t^(−1)−c)+c)−t=0;
- L(Sigma_(2,2)vA)=t²((t^(−2)−1)+1)−t(−t^(−1))=2.

These are identities over C[t,t^(−1)], not a specialization or a test on a few c values. Extension to C(t) preserves the same obstruction. Every nonzero complex specialization of t is valid in the same free creation-polynomial realization, and both prescribed source readings are included. The certificate does not depend on the inconsistent alternating coefficient.

The braid operator is unchanged from the source: Sigma_(2,2)=1−t^(−1)yq2+t^(−2)Hq2^(11)+E q2^(2), retaining the transpose on the annihilation partition. The contractions q2(xz)=x+z and q2^(2)(xz)=q2^(11)(xz)=1 still follow from the source's positive adjacent-node relation, the vacuum, and q2^(11)=q2²−q2^(2). No same-node quantum-integer value, uncertain grading convention, repaired action or assumed noninvariance enters.

The introduction's restriction-through-inclusion implication is correct: if T on an ambient module satisfies T∘inclusion=inclusion∘S for an endomorphism S of the submodule, then T maps the submodule into itself. Applying this necessary condition to the actual matching span does not require a new Jones parameter or a claim that the entire ambient action is Temperley–Lieb. A single valid n=2 failure refutes the universal source preservation requirement.

## Owner language, rendering and limits

The S2 regular-group-algebra explanation remains precise: e±=(1±s)/2 split symmetric and alternating lines, and both lines restrict trivially to S1×S1. The picture is expressly an explanatory projector identity with channel labels, not an asserted functor or identification of the owner bimodule category with the Heisenberg category. The revised certificate now uses that split constructively by extracting the symmetric coordinate and killing the alternating coordinate. All contraction scalars remain checked from Nge's own relations. The abstract and body accurately state that the full generalized parabolic Mackey theorem is unnecessary.

All five revised rendered pages are readable, with complete formulas and diagrams and no clipping or overlap. The displayed functional and proof values on page4 match the TeX and PDF extraction. The source/PDF build receipt matches independently recomputed hashes:

- TeX: `a08869d86f86c90972d36804c9ea2deb615fccc885f300aa89989a7ea95f6b7b`.
- Revised five-page PDF: `41f58114f0cce6e716465f7022efb7358f4f7ce4f53210c8c8bb427d9a72fc86`.
- Nge source PDF: `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`.

No English, Lean or native-state edit was made in this review. No Lean build or new agent was used. Native translation acceptance and proof credit are outside this English review; the reported paused Step3 state does not establish a completed proof. Earlier v1 source-reading assertions are superseded by the explicit correction above. No fresh prior-art or posting-status investigation was performed in this pass.

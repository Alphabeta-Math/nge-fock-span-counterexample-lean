# Selected original conjecture and current status

Selected: arxiv2302.09354v2, Conjecture3.6.4 printedp91, as explicitly interpreted by the author in §3.1 printedp80: preservation of the prescribed matching span under the given §3.5 braid operators. The current source comparison is the [English v2 review](english-independent-review-v2.md), supported by the [exact-computation v2 review](exact-computation-review-v2.md). Earlier reviews remain historical records; their treatment of the worked-example grading as the literal displayed rule is superseded. Current LeftToSolve status is unformalized, solutionnull. Existing PR134223/134234 only concern proved Gaussian-productLemma3.6.1, not this conjecture. A bounded later-literature search found no resolution; no worldwide priority guarantee.

The reviewed English v2 manuscript proves the full universal preservation assertion false using the exhaustive two matching vectors at n=2. Writing E=y²−H, these are vA=xz and vB(c)=xy+yz+t^(-1)H+cE. The displayed source rule θ(t)φ(t²)t^(-ell) gives c=1, while the worked example’s simplified exponents give c=t. The Laurent-linear functional L=t²([H]+[y²])−t[xy], with complete-creation monomial coefficients, gives L(vA)=L(vB(c))=0 for every Laurent c and L(Sigma_(2,2)vA)=2. Thus the source grading discrepancy does not affect the obstruction. No arbitrary abstract TL action or repaired construction is ruled out; separate Conj3.6.5 is not independently solved. Native Lean must link the exact source construction, Fock polynomial realization and operator before claiming the same endpoint. A necessary finite obstruction fully refutes a universal conjecture; it does not require proving a new global matching-normalization theorem. The new manuscript, not the120page thesis, is the native workflow article.

An earlier candidate MO373157 was rejected after discovery of Gijswijt2009 priorwork; its assessment is retained. It is not an active proofgoal.

## Supervisory clarification of the introductory implication

`InheritedActionNecessaryCondition` is the general typing implication used in
the introduction, together with its application to the actual four-point case.
It is not a requirement to construct a full all-size Temperley–Lieb action or
to prove the universal conjectured invariance. An endomorphism of a submodule
whose extension is the specified ambient operator forces invariance of that
submodule. A universally quantified proof of this linear-algebra fact is
valid, but its exact specialization to the reviewed source vectors and
operator at n2 must also be explicit in the endpoint chain and checked by the
continuing coordinator. A generic family lemma alone does not establish the
source comparison. The actual matching and operator suppliers already belong
to this plan; no new planned ID is requested.

No relation between a Jones parameter A and the source parameter t is provided
or needed for this necessary implication. Do not invent an independent
Laurent coefficient extension in which A acts by an arbitrary nonscalar
endomorphism. This clarification leaves the original universal conjecture,
the reviewed five-page English v2 argument, every existing main result, and its complete
two-arc refutation unchanged. See `formalization-scope-notes.md`.

Native Lean translation and verification remain pending. English/PDF acceptance and exact-computation checks grant no native proof credit. For current formulas use the two v2 reviews; the [historical evidence index](README.md) identifies earlier unchanged records.

## Owner-selected full original statement route and English v3

The owner explicitly selected a full original all-size statement-and-proof PR, continuing general formalization first. The catalogue-notice option is canceled. The v3 English appendix now gives the complete positive fixed-context conjecture, canonical paid postorder construction and stronger uniform negative theorem. Two independent reviews accepted the source reading and mathematics. Original partial-order independence is not assumed; the paid queue data and local Young-parabolic Gaussian sampling make the chosen standard refinement explicit. The ambient K,t,A are fixed for the positive assertion, with no invented relation or independence; only the negative theorem quantifies uniformly over all contexts.

The native extension decision `submission/full-source-extension.json` contains four necessary source-construction lemmas and the full refutation. It is staged for admission after the existing core settles, preserving prior endpoints and the same continuing Step4 coordinator. English acceptance does not grant Lean proof credit. The mandatory upstream statement-before-proof merge gate will be respected.

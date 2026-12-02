# Independent review of the complete v3 English manuscript

**Verdict: accept.** The final assembled main text, included all-size appendix, eleven-page PDF and all eleven rendered pages were read. No concrete mathematical, source-scope or rendering defect was found, and no reviewer edit was made. This is English/source/visual acceptance only; it grants no Lean endpoint, compiler, axiom or workflow credit.

## Exact reviewed artifacts

- Main TeX: `ad22bbda9081bf8d815fdcd4c87344729bef8403e6fb5d892d57e78d1ae1cbf8`.
- Included `english/full-source-appendix.tex`: `8961e45335cd3d0d751f38c519ffdbc47445989c2a0a7bc5bd642eb0953eaa89`.
- Assembled PDF: `47218dcb76c1ab947601c6451b714e2be639687ab803fabf2bdc833638ea2e1b`, 321,912 bytes, eleven pages.
- Original `source/2302.09354v2.pdf`: `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`.

These values were independently recomputed and compared with the build receipt, whose `source_inputs` binds **both** TeX files. The accompanying JSON binds all eleven current images in `evidence/english-preview-v3`, source PDF, context/source-reading notes and this report. Older v1/v2 reviews remain historical; they do not certify these new all-size definitions and lemmas.

## Scoped coset-terminology refresh

After the full review, root made only the terminology correction in Lemma6: the statement now names the quotient P\S_m and its cosets Pd, and the proof says “its coset Pd.” The existing equation w=p∘d, inversion additivity, Gaussian identities and every endpoint are unchanged. I compared the archived and current appendix directly: these are the only two textual replacements. This is a clarification of the already specified multiplication convention, not a mathematical repair.

The formerly accepted inputs, PDF and reviews are archived under `evidence/checkpoints/full-source-v3/coset-terminology`. The new build receipt binds both current sources. Images1–6 and11 are byte-identical to their previously reviewed versions; images7–10 changed by reflow and were visually rechecked. The new quotient notation and its proof are complete and readable, as are the shifted continuations. All eleven image hashes and final source/PDF bindings were refreshed. The full mathematical verdict above is carried forward; no new full mathematical review cycle was performed.

## Source comparison and abstract

Re-inspected original PDF97/printed79 (Kauffman diagram), PDF104/printed86 (crosses and fence), PDF106/printed88 (elimination/regrouping and Grassmannian choices), and PDF108/printed90 (grading rule and worked example). The previously checked original pp.80,82–85,87,89,91 supply the inherited-action sentence, Heisenberg/Fock/operator definitions, construction and conjecture. Read the canonical-batch source-faithfulness verdict and the fixed Jones-context recommendation.

The abstract names Conjecture3.6.4, the original all-size matching-span setting and actual Section3.5 operators. It states the finite obstruction, distinguishes displayed grading c=1 from worked-example c=t, and explicitly discloses the paid postorder counting convention used for the all-size formulation. It claims uniform negative results, not that Nge printed a positive assertion for every unrelated coefficient context. Neither the abstract nor appendix asserts nonexistence of arbitrary unrelated TL actions, resolves every repaired construction, or separately proves/disproves the Jones-recovery Conjecture3.6.5.

The displayed-rule/worked-example distinction corrects the v1 source-reading error retained in the historical review. No current proof depends on deciding the inconsistent alternating coefficient: the functional annihilates that entire channel. No new literature error was found in this pass.

## Main finite proof

The four-endpoint matching classification is exhaustive. The marked configurations give vA=xz and vB(c)=xy+yz+t^(-1)H+cE, with E=y²−H. The mixed contents have depth0, the repeated line2 content has depth1, and all counting factors are1. The unchanged source operator and positive adjacent relation give

Sigma22(vA)=xz−t^(-1)(xy+yz)+t^(-2)H+E.

The ordinary-polynomial functional L=t²([H]+[y²])−t[xy] is well-defined on the full free creation ring. In channel coordinates a·xz+b·xy+d·yz+r·H+s·E it is t²r−tb. Thus its values on vA,vB(c),Sigma22(vA) are exactly0,0,2 for every c. The Laurent, fraction-field and nonzero complex-specialization conclusions follow without a specialization loophole or assumed nonmembership.

## All-size Definition4 and Lemmas5–8

**Definition4:** all n>=1, all nodes1,...,2n−1 and all crossingless matchings are retained. The finite attained-content set is used once per content. The arc forest, direct columns, surplus, Gaussian origin-word product, content depth, free weighted polynomial ring, Schur/tableau factors, coefficient shifts, integer Durfee statistic and full partition sum define actual all-size data. There is no opaque source-legality predicate, numeric-only factor list, assumed invariance, or union-of-all-trace span. The convention is clearly a disclosed deterministic refinement, rather than a claim of arbitrary partial-order independence.

**Lemma5 (surplus/depth):** noncrossing gives laminar intervals. Attainment supplies all subtree marks inside the relevant interval, hence nonnegative surplus. Children and direct columns partition it, yielding the exact local surplus identity. Root surplus vanishes by nonnegativity and the total n-mark count. At a cross, covering arcs form a chain, partitioned into the chosen arc, its ancestors and the inner arcs above it. Summing proves the stated depth formula and its content dependence. No unproved source counting lemma is assumed.

**Lemma6 (parabolic Gaussian):** label each origin by a consecutive value block. Sorting labels within their occurrences gives d and a unique block permutation p with w=p∘d. Cross-origin inversions are unchanged, while internal inversions are exactly those of p; this proves inversion additivity and shortest representatives of the explicit quotient P\S_m, with cosets Pd. The insertion proof gives [m]_q!, and the two-origin position differences give partitions in a rectangle. Gaussian factorial identities telescope as identities in Z[q], so evaluation needs no denominator. The regular induction string from the trivial subgroup permits every permutation dot; the text correctly makes q-length an external grading rather than inferring it from an ungraded bimodule map.

**Lemma7 (graded queue and paid geometry):** fixed local multiplicities define a product of origin-word sets. Bottom-up shuffling, head consumption and tail return uses every token once. The inverse queue lists the colors assigned to ancestors inside each interval, in nearest-to-farthest order; its length is the surplus, and disjoint child/direct regions recover the unique origin word. Thus the bijection is genuine. The tuple weight is explicitly q to the sum of local inversions, so its generating function factors into the defined local Gaussian polynomials; it is not inferred from an ungraded cardinality alone. After descendant processing, retained intersecting rows contain the whole slice and the effective count is b_v+1. The complete-slice compatible-box convention is explicitly defined. The highest mark has its unique maximal box. Child macrocolumns and direct columns are contiguous with equal retained-row support, making the full Gaussian allocation legitimate before collapse. The queue retains paid internal order, and the parent does not count it again. This supports the adopted canonical reading without claiming equivalence of every informal partial-single order.

**Lemma8 (full Fock shifts):** coefficient extraction is K-linear; Q_i(0) is identity and positive coefficients kill the vacuum. Multiplicativity gives the contraction formula, with the original positive adjacent sign and the finite-sum same-node coefficient. Extending shifts to fix both auxiliary variables makes the two compositions agree on every creation generator by their finite convolution sum. Coefficient comparison therefore proves all-node annihilator commutation. The weighted-degree argument lowers degree by the extracted index; Schur permutation indices sum to the partition size. Matching vectors consequently lie in the required component, and the full finite Sigma sum is an actual endomorphism. No braid, inverse or desired preservation relation is assumed.

The all-size Gaussian construction is justified by these explicit new lemmas under the disclosed source reading. The paper does not cite a capacity-ratio theorem as an unproved supplier, nor attribute its queue bookkeeping to Nge.

## Full Definition9 and Theorem10

The coefficient algebra K is nonzero, commutative, unital and complex; t and A are units fixed outside the n quantifier. No relation, algebraic independence or extra writhe scalar is imposed. The source p.79 diagram has exactly A times the cup-cap U_i plus A^(-1) times identity, and delta=−A²−A^(-2).

Definition9 includes every size, all TL algebra relations and the literal inclusion compatibility Sigma∘iota=iota∘(A U_i+A^(-1)id). It is a full inherited representation assertion, rather than preservation alone or an unrelated action. The positive C_epsilon(K,t,A) is fixed-context; only the new negative theorem quantifies over all contexts. Parameter extensions and specializations are therefore covered without guessing A=t or losing root extensions.

Theorem10 specializes the actual all-size definitions at n=i=2. The Gaussian factors, depths and tableau factors give the entire two-generator matching span, in both modes. The full Sigma specializes to the previously derived source formula. The coefficient functional has values0,0,2 over K. Since2 has inverse given by the complex scalar1/2, it is nonzero. Compatibility would place the image in the span, contradicting that functional. This proves negation of the full all-size assertion in each context, not merely a special-case replacement positive statement.

## Owner use, visuals and review limits

Owner language is used accurately at two scales: S2 symmetric/alternating projectors in the finite calculation, and eligible permutation dots/minimal Young-parabolic shuffles in the all-size Gaussian lemma. The text explicitly excludes a functor identifying the owner bimodule category with the Heisenberg category, does not claim q-length comes from ungraded evaluation, and does not claim the full Mackey theorem is essential.

All eleven rendered pages were visually inspected. Definitions, diagrams, formulas, lemma continuations and the complete negative proof are readable and uncut; no overlap or missing mathematical content was found. The split of proof text across pages does not interrupt a definition or omit a step.

This review does not certify Lean translations, native inventory completeness, compilation, recursive axioms, external supplier artifacts, engine transitions, publication or a site checker. No fresh prior-art search was performed. No manuscript, Lean, native-state or engine file was changed by this review, and no new agent was spawned. The only files authored are this review and its machine-readable binding.

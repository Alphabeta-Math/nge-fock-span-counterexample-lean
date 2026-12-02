# Final independent English-manuscript review

**Decision:** accept the final manuscript and rebuilt five-page PDF after one local owner-language precision repair. Mathematics, original-source comparison, abstract, proof scope and final rendered artifacts are accepted. No active English findings remain.

## Coverage and exact original claim

Read the entire TeX manuscript, the entire five-page PDF extracted from disk, and all five rendered page images. Rechecked the version-bound original `source/2302.09354v2.pdf` at printed pp.80,82–84,86–87,90–91 (PDF98,100–102,104–105,108–109); this is the same source PDF previously inspected in the independent route assessment. The original PDF SHA-256 is `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`.

The abstract precisely names Conjecture 3.6.4, the degree-n type-A_(2n−1) Fock realization, the prescribed matching vectors and the specified Section 3.5 action. It correctly binds the terse final conjecture to Section 3.1 p.80: “Hence, the vector subspace spanned by the crossingless matchings is conjectured to be preserved by the braid operators via the Temperley-Lieb representation.” The result is a complete counterexample to this inherited-action formulation. The paper neither substitutes an unrelated action nor asserts that no abstract Temperley–Lieb action can exist. It does not claim a separate resolution of Conjecture 3.6.5 or of the source's Chapters 1–2.

## Proof verification

1. The two-matchings list is exhaustive: pairing endpoint1 with3 forces crossing arcs; the other two partners force exactly A=(12)(34) and B=(14)(23).
2. The actual Section3.6 construction gives vA=xz and vB=xy+yz+t^(-1)H+tE. The diagram's below-baseline orientation correctly gives depth0 for mixed choices and depths0,1 for the repeated line2 choice. Every counting factor is1. The two major-index factors are1,t; substituting t², as confirmed by the source's explicit worked example on p.90, gives the H/E coefficients t^(-1),t. No invalid general counting lemma is needed.
3. The source's plus-sign adjacent relation gives q2(xz)=x+z and q2^(2)(xz)=1. Since q2^(11)=q2²−q2^(2) and q2²(xz)=2, the alternating contraction is also1. The numbered proof retains the transpose in the source operator and obtains Sigma_(2,2)vA=xz−t^(-1)(xy+yz)+t^(-2)H+E exactly.
4. H=p2^(2) is independent of y=p2^(1) in the free positive creation algebra; E=y²−H. Hence the polynomial-coefficient comparison does not collapse independent Schur channels or use an assumed action.
5. The requested functional is exactly L=[y²]−t[xy], with every other creation exponent zero. It is Laurent-linear, and direct substitution gives L(vA)=0, L(vB)=t−t=0, L(Sigma vA)=1−t(−t^(-1))=2. It remains a nonzero certificate over C(t), and at every nonzero complex specialization in this same free realization. Thus the paper proves genuine nonmembership, rather than assuming it.

## Owner-language repair and diagram

One local precision defect was repaired in Section2. The prior sentence “restriction from S2 to S1×S1 separates the two permutations” was potentially misleading: both irreducible S2 lines restrict to the same trivial representation of that subgroup. The repaired paragraph states the exact regular-group-algebra fact: C[S2] has basis1,s, and e±=(1±s)/2 split its symmetric/alternating lines; both lines restrict trivially. It explicitly says the picture records this projector identity with H/E channel labels and does not assert a functor between the owner bimodule category and the Heisenberg category.

This is compatible with the owner's eligible linear-dot language: on the S2 regular group algebra, the two projectors are central idempotents, and right multiplication realizes the corresponding bimodule maps. Their elementary identities are verified from s²=1. The picture is useful notation for the two channels, not evidence of a category identification or an action-evaluation theorem. The actual contraction coefficients remain derived from Nge's printed relations. The abstract and final discussion explicitly say the full generalized parabolic Mackey theorem is unnecessary. No additional mathematical dependency or endpoint was introduced.

Exact before/after text and source hashes are retained in `english-independent-review-repair.json`. The repaired TeX hash is `6fd0fa812c10b473ce55a9b404f237b4480f1c7c8d6b71cb7b9157874fb91b7b`. Root was told before the PDF rebuild. Root then regenerated the five-page PDF and all previews; this reviewer re-read the rebuilt PDF in full and visually inspected all five current page images, including the repaired paragraph and projector picture on page2. This reviewer did not rebuild the PDF or edit Lean/proof-state files.

## Source findings, status and limits

The substantive source finding is the intended span invariance being false under the source's own operators, with the exhaustive permitted n=2 example. The manuscript accurately keeps this scope. The separately observed inverse-operator defect is absent from this paper and is not silently used as a supplier. The source's Gaussian-factorial and shifted-quantum-integer typos are not used in the argument. Existing source-error records remain separate from the small generated-English repair above.

Read the repository's final source/status review and cached search summaries. The paper appropriately describes its later-work search as bounded, distinguishes the Gaussian-product prior PRs from the named conjecture, and does not claim worldwide priority certainty. This final English review did not rerun those network searches or independently certify publication/Lean workflow completion. No Lean builds, proof-state changes, new agents or unrelated exploration were performed.

The final five-page PDF and all five current previews are readable, with complete formulas, intact diagrams and no clipping or overlap. The repaired page2 paragraph renders in full and precisely limits the explanatory projector picture. The current build receipt binds repaired TeX `6fd0fa812c10b473ce55a9b404f237b4480f1c7c8d6b71cb7b9157874fb91b7b` to PDF `bb415c14326718d30b5c05d8ea5c7a20c1045d671ab719e96afaf62e8fa86695`; both hashes were independently recomputed from disk. The machine-readable review binds these final artifacts and all five reviewed page images. This is English/PDF acceptance only, with no Lean verification credit.

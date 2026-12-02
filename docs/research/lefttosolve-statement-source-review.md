# Independent source review of the official closed statement

**Verdict: accept after a comment-only disclosure repair.** The pure submission definitions and standalone positive-statement template faithfully implement the complete source assertion under the explicitly selected R-linear/existential-Jones and canonical paid-batch readings. No mathematical definition, theorem type or quantifier was edited. No Lean build, new test battery, native-state, English, engine or Git operation was performed.

## Reviewed inputs and evidence

Read `lefttosolve/NgeSubmission/Source.lean` and `submission/StatementCandidate.lean.in` completely, the accepted-type and positive-body snapshots, the extraction/pin/verification receipts, both minimum kernel connection declarations, and the existing source-reading documents. Independently compared the missing-API backport with the actual pinned native Mathlib source. Source correspondence is checked against the previously read Nge v2 §§3.1,3.3–3.6 and accepted English all-size definitions/proofs, not inferred merely from a compiler success.

Current pure source SHA256: `4482ec75e197e2bf1f5d542e9be230850ae4fddb30d8f5995d77d37fce26869f`.

Current standalone template SHA256: `9356746450c03556c2816dce9d23d8a1860eddccb2e9dd5aa865b2ccb935bc7a`.

The copied positive body has exactly8053 characters /8293 UTF-8 bytes, SHA256 `3d2830a98bba5684f7c08f7b95e46bf52ff1889117992ade2f03650b8f5ff2bb`. It is byte-exact in both files and equals the accepted-body snapshot after removing that snapshot file's single final newline. The full accepted negative-type snapshot likewise has only its archival final newline beyond the bound8364-character type. This is a body/type connection, not a proof of the proposition.

## Closed declaration and quantifiers

The template has no section variables or ambient parameters on `main`. Its only named theorem declaration is

`theorem main : NgeOriginalConjecture := by sorry`.

`NgeOriginalConjecture` is exactly `exists A : R^units, FullInheritedTLClaim R formalT A displayedMode`, with R=`LaurentPolynomial Complex`. One A is fixed outside the positive all-size quantifier. Closing `@main` therefore does not insert a positive universal coefficient-context assertion. The general K,t,A predicate remains infrastructure, not the registered closed positive theorem.

`formalT` has underlying value `LaurentPolynomial.T 1` and inverse `T (-1)`; the two unit laws follow from exponent addition. It is the formal source Laurent grading unit, not a chosen specialization. `displayedMode.val=1`; `workedMode.val=2` is separately defined and is not selected for the original declaration.

The standalone template contains exactly one `sorry` token, the intentional main-body hole. It contains no other named theorem declaration, added axiom, opaque assertion, native_decide or admitted supplier. The pure library source contains no `sorry` token and no named theorem declaration; its unit-structure laws are proved rather than assumed. The template is explicitly outside the verified library and does not claim proof of the positive conjecture or its negation.

## Full all-size construction review

1. **Matchings and source indexing.** `Point=Fin(2*n)` and `Node=Fin(2*n-1)` are the source's endpoints and lines shifted down by1. The fixed-point-free involution records every perfect pairing. The noninterleaving predicate excludes exactly the crossing pattern; if its inequality holds, both tested endpoints are necessarily left endpoints. `Arc` selects each pair's left endpoint once. The cover condition is the correct half-open interval a<=j<b in these zero-based coordinates.
2. **Forest and contents.** `below`, immediate `children`, and `direct` implement strict nesting, maximal descendant arcs and minimal-cover direct columns. All allowed configurations are enumerated before taking the finite image of their content, so each attained content occurs once. The subtree and height counts are genuine finite counts. Natural subtraction in `surplus` agrees with the nonnegative source surplus on every attained content, as proved by the accepted English surplus lemma; its off-domain values are not used in vectors. `depth` uses integer arithmetic and exactly sum(k_j*height_j)−n−strictPairs.
3. **Actual Gaussian origins.** A child macrocolumn is tagged by that child's left endpoint; a direct column is tagged by its own line. Child tags are distinct, lie in their own intervals, and cannot collide with a parent's direct column. Their numerical order is the required geometric interleaving. `originWords` enumerates all words of the exact local surplus-plus-one length and exact local multiplicities. The inversion count is over increasing positions and decreasing origin labels. `phi` is the product of those actual Gaussian word sums, not an opaque legality predicate or a numeric-only factor list. This is the disclosed paid-batch source interpretation.
4. **Tableau/major index.** The equivalence from `Fin μ.card` to diagram cells enumerates fillings bijectively. The row/column inequalities impose the standard tableau conditions. Descents compare rows of successive labels; the stored zero-based label contributes a.val+1, the correct positive major-index summand. `theta` is one major-index sum. The vector has exactly one theta factor for each node, with no extra ungraded tableau-dimension multiplier.
5. **Free Fock realization and degree.** Creators are `(Node,PNat)`, with complete-creation variables independently represented in the multivariate polynomial ring and weighted by the positive index. The integer-index h definition gives a variable at every positive index,1 at0 and0 at negative indices. `F` is the actual degree-n component. `W` is its inclusion-preimage of the full matching-vector span; because the actual vectors are homogeneous of degree n, this is the English matching span in F, not an unrelated finite model or a silently enlarged union of all trace outputs.
6. **Schur and annihilation conventions.** JT entries use integer rowLen−rowIndex+columnIndex; zero-based rows/columns give exactly the original indices. Negative indices are killed before natural coefficient extraction. Determinants use every row, and annihilation uses the full permutation sum with signs and initially row-ordered composition, as permitted by the proved commuting-shift identities. The partition-to-diagram conversion is the exact native definition, not a substitute shape encoding.
7. **Actual source shifts and Sigma.** `cShift` has the finite-sum same-node shifted quantum integer, positive adjacent r=0,1 coefficients and only the distant r=0 coefficient. The algebra homomorphism Q and coefficient maps q implement these contractions directly. The Durfee count is the diagram's diagonal-cell count, and its statistic uses integer arithmetic. Sigma sums over every partition of every m=0,...,n; the annihilation diagram is transposed. Its coefficient is the actual integer unit power (-1)^d*t^(−d), including negative d, with no natural-exponent truncation. No braid, inverse, invariance or nonmembership fact is assumed.
8. **Grading.** The vector's Gaussian factor is evaluated at t², and theta at t^(mode.val), followed by the source integer depth shift. Mode1 is the displayed theta(t)·phi(t²)·t^(−ell) rule. The worked-example grading remains mode2. This retains the original displayed case and separately covers the source discrepancy.

## TL assertion and source-interpretation limits

`delta=−(A²+A^(−2))`. For every n>=1 the predicate requires actual K-linear endomorphisms on the full matching span. It includes their quadratic, both adjacent triple, and distant-commutation relations for every valid index. The final equality is the actual source Sigma applied through the literal inclusions, equal to the included endomorphism A·U_i+A^(−1)Id. This is the exact cup-cap/identity order of the p.79 diagram. It cannot be satisfied by an unrelated TL action lacking the inclusion compatibility.

The registered closed proposition selects the disclosed R-linear interpretation: the unspecified scalar Jones unit is existential representation data in the declared source ring and common to all sizes. No A=t relation, algebraic independence, extra writhe scalar or universal-positive-context assumption is inserted. If the author intended an extension-valued Jones parameter, that is a separate reading; the stronger negative theorem addresses it directly. Negation of the R-existential alone is not falsely claimed to imply failure after extension. The source's terse conjecture and implicit fence bookkeeping remain explicitly acknowledged interpretive limits.

## Source-comment repair

The initial standalone headers delegated two essential caveats entirely to a linked document. With root authorization, I added exactly two self-contained paragraphs to each existing module header:

- the canonical postorder, paid full Gaussian allocation and ordered-surplus reading, with no claim of verbatim source bookkeeping or equivalence of all partial fence orders;
- the displayed-versus-worked grading formulas and the fact that the original statement selects mode1.

Every byte from the first `namespace YoungDiagram` through the end of each file is unchanged. Both FullInheritedTLClaim bodies, formalT, the closed declaration and its one intended main hole are unchanged. The exact patch and before/after hashes are retained in `evidence/submission/source-compat/comment-disclosure-refresh.json` and `.patch`.

Current full-file hashes were refreshed in `verification.json`. The original compiler receipts retain their actual pre-comment source input hashes; they were not rewritten to pretend a new compilation occurred. The compiled definitions, .olean artifact, connection declarations and recursive axiom evidence are unchanged. The source-compat README explicitly records this carry-forward.

## Pins, backport and kernel evidence

Native context: Lean4.36.0-rc2, Mathlib65d730f7150f21fdfa32f3e73a3f549c1f96a0e9. Isolated submission compatibility context: Lean4.33.1, Mathlib0df444a360eaa60ab8c11dca51a86af692955474. Toolchain/config/manifest and compiler receipts agree on the latter pin; the recorded native pin is separate.

The sole mathematical-API backport is `YoungDiagram.ofPartition`, absent in the older target. Its definition text was independently compared with the actual native Mathlib file and is byte-identical: sorted partition parts passed to `ofRowLens`. The upstream file hash matches the extraction receipt (`f8a4b228452e133dd44e0921330f3a6cbaa703552ef135707cda516b18851f12`); attribution and Apache2 license are retained. The noncomputable annotation on formalT affects compilation policy, not its value.

The already compiled `acceptedTypeConnection` uses rfl to identify the accepted native negative TYPE with the universal contextual negation of the exported pure predicate. `closedStatementConnection` uses rfl to identify the exact R-existential closed proposition. Their recorded recursive axioms, and those printed for the exported definitions, are only propext, Classical.choice and Quot.sound. All bound receipt/artifact hashes were checked. No new connection build or theorem-proof compilation was run in this review, and none was needed for the comment-only repair.

These receipts show compatibility and exact definitional connections. They do not prove or refute the conjecture, confer native proof credit, or turn the statement template's intentional hole into a verified result.

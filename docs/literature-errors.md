# Source findings

Confirmed: Nge arxiv2302.09354v2, Conj3.6.4 p91, with intended preservation assertion §3.1p80, is contradicted by the complete n2 matching computation in the English manuscript. The prescribed Sigma2,2 image is outside the actual matching span. This concerns the specified inherited action, not arbitrary TL actions or chapters1–2.

Confirmed typographical inconsistencies: p88 Gaussian factorial display has [y]! where [z]! is needed (y2,z1 gives1 instead of1+t); p82 shifted quantum-integer rational display omits the endpoint shift (r1 gives1 instead of t+t^-1). The main counterexample depends on neither typo. Exact locators/evidence are in docs/research/nge-literature-errors.json.

Additional independently verified source finding: p85 displayed unprimed/primed inverse identity fails at degree2,t2: Sigma Sigma′ H=H+60E. The exact computation is retained in docs/research/nge-inverse-supplement.md and verify-nge-inverse.json. This is not promoted to a separate disproof that the unprimed operators alone fail braidrelations, nor an additional main formalizationgoal.

All confirmed source findings are listed here and in the linked JSON ledger. Formalization failures, incomplete source access and unresolved suspicions are not source errors. No repaired matching or operator theorem has been proved here.

Source findings encountered while excluding other candidates are recorded
separately in `docs/research/excluded-candidate-findings.md`; they are not
additional claims about Nge's thesis or additional proof goals.

## Formalization guidance, not a source finding

The introductory `InheritedActionNecessaryCondition` endpoint is a typing
implication, not a proof of the conjectured universal invariance. A general
compatible-endomorphism-implies-invariance lemma must be explicitly applied
to the reviewed actual four-point matching span and the specified operator
in the final endpoint chain. This comparison cannot be replaced by arbitrary
families alone. No independent Jones parameter or full all-size quotient
presentation is needed for that elementary implication. The full root-owned
clarification is in `docs/research/status-and-scope.md` and
`docs/research/formalization-scope-notes.md`; it changes neither the English
theorem nor the original conjecture's scope, and grants no review or proof
credit. Independent endpoint reviewers still decide whether the exact
translation and source instantiation are adequate.

## Grading discrepancy and manuscript correction

The displayed prescription on printed p90 is theta(t) phi(t^2) t^(-ell); its worked alternating example uses simplified powers consistent with theta(t^2). For the repeated-middle four-point configuration these give coefficients 1 and t on E, respectively. This is a confirmed internal source discrepancy, independently checked on the actual page. The revised English proof covers arbitrary E coefficient c, including both readings: the symmetric-channel functional t²([H]+[y²])−t[xy] gives0,0,2.

Our earlier English manuscript and review followed the worked grading and incorrectly presented it as the unique literal rule. That generated source-interpretation error is corrected in English v2, not a further original-source error. Original quotes and reviews remain historical evidence; current bindings are in the two v2 independent reviews and corrected-endpoints-v2.md. Native source repairs require fresh Step3 reviews and grant no proof credit.

## Jacobi–Trudi row index

Printedp83/PDF101 writes lambda_j-k+l inside a determinant indexed by k,l. The unbound j must be the row index k; the current English already uses lambda_a-a+b. This is a confirmed indexing typo, independently checked on the original high-resolution page. The creation/annihilation ± subscripts on that page are correct; a separate low-resolution reading concern about them was dismissed and retained only as a generated-reading record.

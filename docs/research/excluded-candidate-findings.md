# Findings from excluded candidates

These findings are not ingredients of the Nge counterexample and do not add
formalization goals.

The proposed Young-symmetrizer coefficient problem MO373157 was excluded:
Gijswijt's earlier work already supplies the relevant determinant polynomial
and fixed-row computation. This is a status exclusion, not an error in the
original question. Exact sources and reading limits are in
`prior-work-assessment.md`.

In reading the existing answer to MO348612, a separate mathematical error
was observed in Johannes Hahn's answer348660 (https://mathoverflow.net/a/348660):
the claim that the diagonal algebra has maximal dimension among commutative
subalgebras of every complex d×d matrix algebra is false. For d4, the span of
I,E13,E14,E23,E24 is a five-dimensional commutative unital subalgebra.
Every product of two of the four listed matrix units is0, since their column
indices lie in{3,4} and their row indices lie in{1,2}; I commutes with all.
The five matrices are independent by their entries, and5>4. This disproves
that general matrix-algebra claim and invalidates the answer's stated route
to its maximum-dimension formula. It does not by itself classify the original
symmetric-group centralizers. The question was not selected as our target.
The exact fetched answer is retained in the original local scouting evidence
`/tmp/lts-candidate-20261202-new/mo-answers.json`; this report does not assert
a new complete resolution of MO348612.

Internal source-reading concern only: Nge p83's displayed mixed-node general
Schur commutation line appears to repeat the creation index i on its right
side where the left side has j. This was not used in the argument and is not
needed as a source-defect finding here. The proof uses the unambiguous adjacent
complete-generator relation on p82 and the inverse generating series on p83.
No correction to that unused general Schur display is asserted by the paper.

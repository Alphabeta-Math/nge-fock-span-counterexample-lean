# Prior-work assessment: MO373157

Assessment date: 2026-12-02. Disposition: **exclude as a candidate genuinely unresolved research problem for the proposed determinant-polynomial solution**.

The live MathOverflow question remains unanswered, and the cached LeftToSolve record has `solution: null`. These are platform statuses, not evidence that the proposed mathematical content is new. The exact determinant signed-count polynomial, together with its fixed-row polynomial-time computation, already occurs in pre-2020 literature. The translation to the group-algebra coefficient in the question is an elementary double-coset multiplicity calculation.

## Decisive primary source

Dion Gijswijt, *Block diagonalization for algebra’s associated with block codes*, [arXiv:0910.4515v1](https://arxiv.org/pdf/0910.4515v1), §3.2, printed pp. 8–9 (PDF pages 8–9), equations (19)–(26), Proposition 3. The arXiv abstract page records submission on 23 October 2009, v1 only; the downloaded PDF has an automatically generated title date of 26 October 2018. Both predate MO373157 (2 October 2020).

Use his `p` for the number of rows and his `lambda*` for the conjugate partition. He defines

- `Q_k(X) = k! det(X_[k],[k])`, equation (20).
- `P_lambda(X) = product_j Q_{lambda*_j}(X)`, equation (21).
- `f_A = sum_D X^D <A_D,A>`, equation (19).

Proposition 3 proves `P_lambda = f_{e_lambda e_lambda^T}`. Crucially, the proof gives the exact candidate signed polynomial, not merely a representation-theoretic existence claim: equation (23) reduces its right-hand side to

`|C_lambda| sum_{sigma in C_lambda} sgn(sigma) X^{D(sigma t_lambda,t_lambda)}`,

and equations (25)–(26) identify this with `|C_lambda| product_j det X_[lambda*_j],[lambda*_j]`.

Immediately before Proposition 3 he states that for fixed `p` the polynomial can be computed in `O(n dim A)` time. Proposition 1 (printed p. 5) gives `dim A = binomial(n+p^2-1,p^2-1)`. This is already the fixed-row polynomial-time feature of the proposed solution. His convention is `D(a,b)_{ij}=#{k:a_k=i,b_k=j}`, equation (8), printed p. 5; `t_lambda` has entry `i` in each box of row `i` (printed p. 6, immediately following (13)). Thus `D(sigma t_lambda,t_lambda)_{ij}=|sigma R_i intersect R_j|`, the transpose of the proposed `M(sigma)`. The determinant product is invariant under transposition, so this convention difference is harmless.

Actual reading: definitions (8)–(10), Proposition 1, the tableau/action definitions and (13), §3.2 through the full proof of Proposition 3, and the statement of Theorem 7. I did not verify the entire block-diagonalization paper or its later examples.

## Independent published corroboration

Bart Litjens, Sven Polak, Alexander Schrijver, *Semidefinite bounds for nonbinary codes based on quadruples*, [arXiv:1602.02531v1](https://arxiv.org/pdf/1602.02531v1), Appendix 1 (§4.1), printed pp. 11–12, Proposition 3 and equations (37)–(41). [Journal version](https://link.springer.com/article/10.1007/s10623-016-0216-5), Designs, Codes and Cryptography 84 (2017), 87–100, DOI 10.1007/s10623-016-0216-5.

This is a more general polynomial in two semistandard tableaux `tau,sigma`, with row-equivalent-tableau sums and two column alternations. Equation (38) expresses it as `|C_lambda|` times a sum of products of column determinants. Taking both tableaux row-constant (`tau(i,j)=sigma(i,j)=i` in ordinary row/column coordinates) makes each row-equivalence class a singleton, and the result is precisely `|C_lambda| product_j det X_[lambda'_j],[lambda'_j]`. The proposition explicitly states polynomial time for fixed alphabet size `m`. The paper credits Gijswijt for this computational method in its text preceding Lemma 2 (printed p. 9) and reference [5].

Actual reading: §2.1 definitions of row/column groups and tableaux and equation (7), the polynomial/coefficient discussion immediately before and in Lemma 2, and all of Appendix 1, including Proposition 3. I did not verify the coding bounds or all the representation-theoretic reductions. The downloaded PDF is v1 (8 February 2016); the journal bibliographic page was used only for publication metadata.

## Elementary connection to exactly P(T)N(T)P(T)

Let `R=product_i Sym(R_i)`, `C=product_j Sym(C_j)`, `M(g)_{ij}=|R_i intersect g R_j|`, and `F_lambda(X)=product_j det X_[lambda'_j],[lambda'_j]`. For a fixed `q in C`, there are no pairs `(r,s) in R x R` with `rqs=g` unless `RqR=RgR`, equivalently `M(q)=M(g)`. If a pair exists, the number is

`|R intersect q R q^{-1}| = product_{i,j} M(g)_{ij}!`.

The intersection group permutes each of the sets `R_i intersect q R_j` independently; this proves the equality and makes the normalization explicit. Consequently

`[g] PNP = (product_ij M(g)_ij!) sum_{q in C: M(q)=M(g)} sgn(q)`.

Each column of height `d` independently contributes `det X_[d],[d]`, so the final signed sum is `[X^{M(g)}]F_lambda(X)`. This is exactly the polynomial in Gijswijt's proof, after division by the positive integer `|C|` and harmless transposition.

This connection was checked directly from the subgroup action, not cited as a verbatim published PNP theorem. It is too elementary a specialization/normalization to support a claim that the determinant representation or fixed-row algorithm solves a newly unresolved mathematical problem.

## Honest answer scope and limits

An exposition of this formula would answer the original question's request for formulas/useful representations and supply an exact sign algorithm. It would be useful as an answer to an unanswered MO post. It does **not** establish a novel resolution of a genuinely unresolved research conjecture. The word “reasonable” in the question has no formal complexity bound; this literature already supplies polynomial dependence on `n` for fixed number of rows. A uniform polynomial-time algorithm with varying row count is a stronger, different problem and is not established by these formulas or by the proposed target-pruned DP.

The Sage code linked in the original comments performs explicit small-instance support counting. A mere finite exact algorithm would not distinguish the proposal from already acknowledged computation. The proposed determinant DP gives a cleaner implementation, but its core polynomial representation and fixed-row tractability have prior art. No verified worldwide novelty claim should be made for target-pruning either: it is the ordinary coefficient-extraction truncation principle.

A closely related genuinely difficult family is the all-ones monomial coefficient in `det(X)^r`, including the Alon–Tarsi Latin-square nonvanishing conjecture for even `r`. This is a structural subcase rather than a tractable replacement established here. I have not completed a current-status assessment for this family and do not recommend presenting it as a new solved candidate.

## Other leads and limits

Matthew Fayers, *On the structure of Specht modules*, J. London Math. Soc. 67 (2003), 85–102, [author PDF](https://webspace.maths.qmul.ac.uk/m.fayers/papers/specht3.pdf), printed pp. 9–10, gives a signed admissible-edge-colouring model for polytabloid inner products. I inspected the graph/colouring passage as background only; it was not needed for the exclusion argument. Jolliffe–Martin, *On the Schaper Numbers of Partitions*, also uses this model; only indexed snippets and bibliography were inspected, so no exact-source coverage is asserted for that paper.

No mathematical error was confirmed in the consulted passages. This was a focused prior-art search, not a comprehensive literature survey. Repository files and Lean workflows were not mutated.

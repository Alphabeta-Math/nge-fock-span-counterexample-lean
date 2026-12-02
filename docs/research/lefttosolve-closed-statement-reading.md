# Official closed LeftToSolve statement reading

Accepted source-reading decision: register the declared-ring, R-linear existential Jones-parameter reading. This submission note closes the already accepted Definition9; it changes neither the frozen English manuscript/PDF nor any Lean or native state. The fuller independent interpretation assessment is `closed-lts-source-statement-reading.md`.

## Exact positive statement

Let

- R=C[t,t^(-1)], implemented as `LaurentPolynomial Complex`;
- `formalT : Rˣ` be the canonical Laurent unit t;
- C_1(R,formalT,A) be the explicit full assertion of English Definition9, using the **displayed** source grading and all-size canonical matching construction.

The official closed proposition is

`exists A : R^units, C_1(R,formalT,A)`.

One Jones unit A is fixed **outside** the all-size quantifier. Expanded, this retains every n>=1, every prescribed matching vector, every node1,...,2n−1, all Temperley–Lieb relations with delta=−A²−A^(-2), and the exact source inclusion compatibility

Sigma_(i,n) composed with inclusion
 = inclusion composed with (A U_i+A^(-1) Id).

A declaration template is:

```lean
abbrev R := LaurentPolynomial Complex

-- Defined from the formal Laurent monomials t and t^(-1).
noncomputable def formalT : Rˣ := ...

def NgeOriginalConjecture : Prop :=
  ∃ A : Rˣ, FullInheritedTLClaim R formalT A .displayed

theorem main : NgeOriginalConjecture := by
  sorry
```

Names and routine constructors must match the actual implementation. This is a statement-PR template, not a proved positive theorem or a proposed opaque supplier. The implementation of `FullInheritedTLClaim` must be the explicit pure proposition from Definition9, not a supplied assumption or a size-two surrogate.

There must be **no ambient K, t, A theorem arguments** left in `main`. The protocol's `type_of% @main` must expand to the closed existential above. A theorem declared with implicit `{K}` and parameter units would close as positive `forall contexts, C`, which is not the registered source reading.

## Copyable source comment

> We use the declared R-linear reading, with R=C[t,t^(-1)] and t its formal Laurent unit. Nge's Section3.1, pp.79–80, specifies compatibility with the Section3.5 braid operators through the skein element A U_i+A^(-1)Id, but gives no A/t identification. The otherwise unspecified Jones unit is therefore included existentially with the representation data, with one A in R^units common to all sizes. The statement retains all n>=1, all prescribed crossingless-matching vectors, all TL relations and the literal inclusion compatibility; it does not assert the positive claim for every coefficient context or every A. The displayed grading rule is primary. The source's implicit counting/regrouping bookkeeping is implemented by the disclosed canonical paid-postorder Grassmannian construction in the linked source note. If the author intended A only after coefficient extension, that is a separate possible reading; the accompanying stronger negative theorem also rules out those nontrivial complex-algebra contexts.

## Why this is the selected source reading

The source explicitly constructs the matching span over R. “Forms a Temperley–Lieb representation” asserts existence of representation data; under this declared-ring reading, the unspecified scalar Jones unit belongs to that existential data. This is a disclosed standard interpretation of the missing parameter, permitted by the source-ambiguity protocol. It is not a claim that the source uniquely printed this closed proposition verbatim.

The exact diagram on printed p.79/PDF97 has A multiplying the cup-cap generator U_i and A^(-1) multiplying the straight-through identity. No A=t identification, algebraic independence, extra writhe-normalization scalar or unrelated abstract TL action is inserted. The source's p.80 preservation sentence fixes the inherited-action meaning.

Restricting the official declaration to the displayed grading preserves the original-case endpoint. The separate worked-example mode is covered by the stronger theorem, not substituted into the original declaration.

## Negative proof and exact quantifier limit

The stronger mathematical theorem is

`forall nonzero commutative unital complex algebras K,
 forall t A : K^units, not C_1(K,t,A)`.

Instantiating K=R and t=formalT proves the negation of the official statement by eliminating its existential A. The proof PR therefore targets

`not NgeOriginalConjecture`.

Definition9 and the uniform negative theorem already include this corollary. No PDF edit is needed to record the protocol closure.

If the intended Jones parameter lies only in a coefficient extension, the **stronger uniform theorem** directly refutes that fixed extension context. Do not claim that the negation of the R-valued existential alone implies failure after extension; that would require an unproved descent implication. Likewise do not present the open-context theorem as though its positive universal closure were the official original conjecture.

The selected statement is the full all-size assertion under its disclosed R-linear reading, not preservation alone or a finite replacement. Its source-reading qualification remains explicit.

## Frozen English binding and review scope

The accepted English artifacts remain unchanged:

- Main TeX: `ad22bbda9081bf8d815fdcd4c87344729bef8403e6fb5d892d57e78d1ae1cbf8`.
- Appendix TeX: `8961e45335cd3d0d751f38c519ffdbc47445989c2a0a7bc5bd642eb0953eaa89`.
- Eleven-page PDF: `47218dcb76c1ab947601c6451b714e2be639687ab803fabf2bdc833638ea2e1b`.

Original source: arXiv:2302.09354v2, PDF SHA256 `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`.

This document grants no Lean compilation, axiom, endpoint or native workflow credit. No English, PDF, Lean, native-state or engine file was edited to create it.

# Jones-context reading of the full source conjecture

This is a source/formulation recommendation, not a registered Lean endpoint, proof receipt or native-state change. Read against Nge arXiv:2302.09354v2 §3.1, printed pp.79–80, §3.5 pp.84–85 and Conjecture3.6.4 p.91. No main English/PDF, Lean or engine edit is made here.

## Decision and source convention

Use one **fixed but arbitrary Jones context** throughout the positive all-size conjecture. Then prove the stronger negative assertion for every such context. This avoids imposing an unprinted algebraic independence relation or identifying the Jones unit with the grading unit.

The actual diagram on printed p.79/PDF97 assigns

pi_A(sigma_i) = A U_i + A^(-1) 1,

where U_i is the cup–cap diagram and 1 is the straight-through diagram. The loop parameter is delta=−A²−A^(-2). The source subsequently says on p.80 that the matching-vector span is to be preserved by the braid operators “via the Temperley-Lieb representation.” Therefore a full inherited-action formalization must require compatibility between this braid element and the actual Section3.5 Sigma operator after inclusion into the source Fock space. An unrelated TL action on the abstract span does not satisfy the claim.

The source does not specify an equation relating A and t. It also does not state that A must already belong to C[t,t^(-1)]. Do not invent A=t, A²=t, A²=t^(-1) or any other relation; do not assume A and t are algebraically independent. Do not insert an additional writhe-normalization scalar kappa into the exact p.79 compatibility equation.

## 1. The common context

A Jones context consists of:

- a commutative, nontrivial C-algebra K;
- a unit tau in K, interpreting the source grading indeterminate t;
- a unit A in K, interpreting the Kauffman parameter.

The context is fixed once, outside every size quantifier. All sizes use the same K, tau and A. There is a canonical C-algebra homomorphism C[t,t^(-1)]→K sending t to tau, so the prescribed source Fock polynomials and operators can be evaluated in this context. This is scalar evaluation of the original formulas, not a replacement action.

Use Gaussian **polynomials** and finite-sum shifted quantum integers, not rational expressions whose denominators could vanish. Negative powers of tau and A are legitimate because they are units. No division by a Gaussian polynomial or factorial is needed in the operational recipe. The ordinary scalar2 remains nonzero: in a nontrivial C-algebra it is a unit and cannot be zero.

This context includes the original Laurent ring with any chosen Jones unit it contains, rings with additional root parameters, an algebraically independent formal Jones variable, and nonzero complex grading specializations. No flatness or injectivity assumption on the Laurent-evaluation map is needed for the obstruction, because its final certificate is the constant2. The assertion over a fixed context is still the positive statement being formulated; the choice to prove its negation uniformly is a strengthening of the negative theorem.

## 2. Actual source objects for every size

For n>=1, define the weighted degree-n part of the free creation-polynomial Fock space for nodes {1,...,2n−1} over K. Define complete annihilators by the source coefficient-shift relation, partition annihilators/creators by the Schur determinant, and Sigma_(i,n) by the entire size<=n partition sum from printed p.84, including the transpose on the annihilation partition.

Let c range over **all** crossingless matchings of 2n ordered boundary points. Use the disclosed canonical postorder/paid-Grassmannian interpretation of Section3.6's counting recipe, retaining its precise source comparison in the dedicated construction note. The original displayed grading is theta(tau)·phi(tau²)·tau^(-ell); the worked-example alternative can be a separate supported definition, not silently substituted for the displayed rule.

Let v_c be the resulting actual polynomial and

W_n = span_K {v_c : c a crossingless matching of 2n points}.

There is one vector per matching from the fixed canonical recipe. This is not a union-of-all-traces span. No unproved global choice-independence theorem is an implicit field of W_n. Write iota_n:W_n→F_n for the literal submodule inclusion.

The correctness and disclosure of the all-size canonical recipe are separate source-construction obligations. This Jones-context recommendation does not waive them or turn an opaque legality predicate into a definition.

## 3. Full positive conjecture C at a fixed context

Set delta_A=−A²−A^(-2). Let TL_K(2n,delta_A) be the unital K-algebra on generators U_i (1<=i<=2n−1), with

U_i²=delta_A U_i,
U_i U_(i+1) U_i=U_i and U_(i+1) U_i U_(i+1)=U_(i+1),
U_i U_j=U_j U_i when |i−j|>1.

Define C(K,tau,A) to mean:

For every n>=1, there exists a unital K-algebra representation

rho_n : TL_K(2n,delta_A) → End_K(W_n)

such that for every i in {1,...,2n−1} and every w in W_n,

Sigma_(i,n)(iota_n(w))
 = A · iota_n(rho_n(U_i)(w)) + A^(-1) · iota_n(w).       (*)

Equivalently, the inclusion intertwines the actual Sigma operator with rho_n(A U_i+A^(-1)1). This is the full TL-representation-and-inherited-action assertion, not preservation alone. The TL relations and equation(*) are substantive requirements. An abstract TL representation lacking(*) is not enough.

No ambient braid theorem is assumed. If the full positive assertion held, the standard TL skein elements would themselves supply the restricted braid action; the p.85 global braid conjecture is not used as a supplier. The primed formula Sigma′ is not included as an assumed inverse: the separate incorrect inverse formula is not needed to formulate or disprove Conjecture3.6.4's inherited positive-generator action.

## 4. Quantifier precision and the stronger negative theorem

The positive statement is C(K,tau,A) **at one fixed context**:

C(K,tau,A) := forall n>=1, exists rho_n, TLRelations(rho_n) and Compat(*).

It is not attributed to the source as the printed assertion

forall JonesContext, C(K,tau,A).

The proposed negative theorem is stronger:

forall JonesContext(K,tau,A), not C(K,tau,A).

Thus whatever relation the intended common grading/Jones parameters satisfy, its fixed context is covered. Universal quantification over contexts belongs to the new negative result, not to a claim about what the author explicitly conjectured.

Do not replace this by requiring algebraically independent t,A in C[t±1,A±1] for the positive assertion. That would introduce an unprinted genericity requirement and can manufacture scalar obstructions even in sizes unrelated to the intended counterexample. Likewise, restricting A to a unit of C[t±1] could exclude an intended root extension. Both are special contexts that the negative theorem may instantiate; neither should be silently the sole meaning of the source conjecture.

## 5. Why the n=2 proof refutes the full C

Fix an arbitrary Jones context and suppose C(K,tau,A). Specialize its size quantifier to n=2, obtaining rho_2 and(*). Every right-hand side of(*) lies in the included matching span, so the actual Sigma_(2,2) must preserve W_2.

The actual source cases give v_A=xz and v_B=xy+yz+tau^(-1)H+cE, with E=y²−H; c=1 for the displayed rule and c=tau for the worked-example reading. In fact the current finite coefficient argument works for every c in K. The K-linear functional

L=tau²([H]+[y²])−tau[xy]

vanishes on both matching generators and hence on W_2. It takes value2 on Sigma_(2,2)v_A, using only the printed positive adjacent relation and actual source operator. Since2≠0 in K, compatibility(*) is impossible. A never enters this contradiction.

This is a proof of the negation of the fully quantified TL assertion C, through a permitted finite witness. It does not replace the positive statement by a two-dimensional surrogate or by preservation alone. It does not assume any all-size normalization, choice independence, ambient braid faithfulness or Jones-polynomial recovery theorem.

## Source-equivalence verdict and limits

This is a defensible disclosed standard parameter-context reading of the inherited TL assertion. It keeps the exact p.79 skein element and treats the unspecified common parameters as parameters, instead of choosing a new relation or a normalization. The uniform negative theorem also covers every specialization/relation in that context class, so no source case is lost by guessing a relation.

The source's lone sentence Conjecture3.6.4 is terse; its inherited-action meaning is supplied by §3.1 pp.79–80. That documented interpretation remains necessary. The separate all-size recipe must also be transparently defined and justified as the disclosed standard canonical reading; this note does not certify arbitrary partial-single source orders. Neither the parameterized C definition nor this note is a native reviewed Lean endpoint or a completed formal proof.

Source binding: `source/2302.09354v2.pdf`, SHA256 `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`. Printed p.79/PDF97 diagram and p.80/PDF98 preservation sentence were directly inspected during this source-review session.

# Fixed Jones contexts and the full inherited TL assertion

Independent source-formulation assessment, 2 December2026. No Lean, native workflow, state, engine or publication action was performed. This note evaluates the proposed mathematical statement; it does not grant statement-review acceptance.

## Verdict

**Defensible with explicit scope:** define the full all-size inherited Temperley–Lieb assertion `C(K,t,A)` in a **fixed ambient Jones context**, and prove the stronger negative theorem that `C(K,t,A)` fails in every such context. This avoids inventing a relation between A and t, avoids forcing A into the original Laurent ring, and covers any intended specialization or square-root extension.

**Do not conflate this with an unprinted positive universal statement.** The source does not explicitly assert `forall K,t,A, C(K,t,A)`. Calling that stronger positive statement literally the original conjecture would not preserve its coefficient quantifiers. Nor is `not (forall contexts,C(context))` the same conclusion as the proved `forall contexts,not C(context)`: the former requires just one failing context and could leave an intended related-parameter context untouched. A faithful submission must expose the fixed ambient parameters and retain the genuinely uniform negative theorem, rather than silently moving the context quantifier through negation.

This is a disclosed ambient-parameter formalization and a generalized **negative result**. It is not evidence that Nge intended t and A to be algebraically independent, or that every pair of scalar values was a positive conjectural claim. The distinction should be visible in both the definition documentation and the eventual registered theorem/disproof type.

## Actual source comparison

Nge arXiv:2302.09354v2, local `source/2302.09354v2.pdf`, SHA256 `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`:

- Printed p.79/PDF97 introduces the Kauffman assignment `pi_A(sigma_i)=A U_i+A^(-1) Id`. It says the coefficients are dictated by the type-II Reidemeister move. It does not identify A with the Heisenberg parameter t or specify an algebraic relation between them.
- Printed p.80/PDF98 explicitly requires the matching-vector subspace to be preserved by the braid operators via this Temperley–Lieb representation. This fixes an **inherited** compatibility requirement, rather than the existence of any unrelated abstract action.
- Printed pp.82–84/PDF100–102 define the Heisenberg/Fock construction over the Laurent parameter t and define the actual Sigma operators using that parameter.
- Printed p.90/PDF108 supplies the displayed grading rule; current English v2 distinguishes it from the worked-example exponent discrepancy. Use the literal rule for the main chosen construction, with the worked rule retained as a separately covered reading.
- Printed p.91/PDF109 states Conjecture3.6.4 for the span in degree n and type A_(2n-1). The matching construction is for every positive n. The corresponding generator range is1,...,2n-1, hence the standard TL strand count here is2n; the n+1 in the generic introductory braid picture is a separate indexing variable.

I reread the relevant passages and previously inspected the original p.79 operator picture directly. Neither an A=t identification nor independent generic parameters occur as an explicit source datum. A common algebra containing specified units is a neutral way to provide a setting for both displayed formulas without adding either assertion.

## The fixed ambient context

A Jones context consists of:

1. a nontrivial commutative unital C-algebra K;
2. a chosen unit t in K;
3. a chosen unit A in K.

There is no hypothesis that t,A are independent or related. They are held fixed throughout all n, rather than chosen separately after seeing a particular n. “No assumed relation” means precisely that the theorem's proof does not use a relation; it does **not** mean a positive claim that all pairs were intended by the source.

Every such t determines a homomorphism `C[T,T^-1] -> K`, sending the formal Heisenberg parameter T to t, by the universal property of the Laurent polynomial ring. No injectivity is required. A may be the image of any Kauffman parameter in the same algebra. Thus this context includes:

- the original formal Laurent setting when the intended A belongs to it;
- an extension adjoining a square root or another algebraic relation between A and t;
- specializations to nonzero complex numbers;
- settings where A and t satisfy any other intended relation.

It also includes extra contexts which the source did not claim positively. The new theorem is stronger on its negative side by covering those too.

Use the free complete-creation polynomial ring over K for the Fock realization. The all-size Gaussian, Schur and shift definitions are finite polynomial/Laurent expressions, so their evaluation is defined at every unit t. Apparent denominators in a power-sum generating presentation must not be used to exclude roots of unity: the chosen complete-generator/shift definitions avoid that issue. The positivity and canonical recipe results are established before this scalar evaluation. No global choice-independence or desired invariance assertion is assumed in the context.

## Full positive assertion in that fixed context

Fix the disclosed canonical postorder paid Gaussian construction, with one chosen matching vector per matching. For each n>=1 let F_n(K,t) be the full creation-polynomial Fock realization, its degree-n part as appropriate, and W_n(K,t) the K-span of **all** its prescribed crossingless-matching vectors on2n points. Let iota_n denote the actual inclusion of this submodule into the ambient Fock space. The canonical construction and its source-reading disclosure are separate prerequisites; the context does not hide them in an opaque predicate.

Put `delta=-(A²+A^(-2))`. Define the TL algebra by the usual generator relations, for indices1,...,2n-1:

`U_i²=delta U_i`,

`U_i U_(i+1) U_i=U_i`, `U_(i+1) U_i U_(i+1)=U_(i+1)`,

`U_i U_j=U_j U_i` when |i-j|>1.

The full fixed-context assertion `C(K,t,A)` is:

For every n>=1 there exist K-linear endomorphisms `U_i` of W_n, for every1<=i<=2n-1, satisfying all those relations, with the exact commuting square

`Sigma_(i,n) o iota_n
 = iota_n o (A*U_i+A^(-1)*Id_(W_n))`.

This is equivalent to giving a unital representation of the presented TL algebra on W_n together with that exact compatibility for the source's positive braid generators. The RHS is an endomorphism of W_n before inclusion; no ambient map called U_i is substituted for it.

This includes the algebra/factorization requirement omitted by a bare invariant-span statement. The standard inverse expression `A^(-1)U_i+A Id` follows from the quadratic TL relation with this delta. If the full source interpretation also identifies its separately printed Sigma-prime with the negative braid generator, add its corresponding commuting square explicitly; the counterexample below contradicts the positive square already. Do not silently declare the source Sigma-prime an inverse by definition.

No arbitrary writhe factor kappa has been inserted. The precise p.79 assignment is retained. If a later source comparison establishes that the Heisenberg generators were meant to be normalized by some scalar, that is a separately stated variant; preservation would still be necessary, so the same obstruction applies. It is unnecessary to invent such a factor now.

This statement does not add the stronger claim that the map from the formal link-pattern basis c to its polynomial vector is an intertwiner for each diagram reconnection unless that additional claim is independently source-justified. It does not assert Conjecture3.5.1 on the entire ambient Fock space or the separate Jones-polynomial Conjecture3.6.5.

## Why the negative theorem is uniform without changing the source claim

The proved stronger theorem has the form

`for every Jones context (K,t,A), not C(K,t,A)`.

The counterexample uses n=i=2. In the free complete-creation polynomial ring over K write x,y,z,H for the four independent generators, and E=y²-H. The actual canonical n2 outputs have

`v_A=xz`, `v_B(c)=xy+yz+t^(-1)H+cE`,

with c1 under the displayed grading rule and ct under the worked example. The same calculation works for every c in K. The specified ambient image is

`Sigma_(2,2)v_A=xz-t^(-1)(xy+yz)+t^(-2)H+E`.

Define the K-linear coefficient functional

`L(f)=t²([H]f+[y²]f)-t[xy]f`.

It gives L(v_A)=L(v_B(c))=0 and L(Sigma_(2,2)v_A)=2. Coefficient extraction is well defined because the creation ring is free over K; E is y²-H, not another independent variable. The previous scalar identities use only t being a unit and ring algebra, so evaluation in K preserves them.

The scalar2 is nonzero in every nontrivial unital C-algebra K: the map from the field C into K is injective, equivalently2 has inverse the image of1/2. Consequently the image does not lie in W_2. Every proposed positive commuting square would force that membership. This contradicts the square for every A, regardless of any relation to t or choice of TL endomorphisms.

Therefore the uniform negative theorem covers the intended source parameter setting as soon as it is placed in any such context. It does not need to select which relation the author intended. This is the reason the generalized negative result is appropriate; it is not an assertion that an unprinted stronger positive conjecture was disproved instead of the intended one.

## Suggested wording and registration limits

Suggested mathematical wording:

> We formulate the inherited-action assertion in a fixed common coefficient context: a nontrivial commutative complex algebra with specified invertible Heisenberg and Kauffman parameters t and A. No relation or independence between those parameters is assumed. For that context the source assertion has its full range over every positive n, all2n-1 generators and all crossingless matchings, and requires the TL relations and exact p.79 compatibility. Our counterexample proves its negation uniformly in the ambient context; in particular it applies to every intended relation or scalar extension of the two parameters.

The original ambient Laurent setting is recovered by evaluation/extension, not renamed as an assertion about arbitrary K. The source coefficient ring and literal grading should be explicitly named in the statement docstring. The stronger uniform negative theorem should be separately visible in the proof's final exported statement.

A registration which defines the **positive** main statement as `forall JonesContexts,C` and then supplies only `not(forall JonesContexts,C)` would risk an unprinted strengthening and an inadequate parameter conclusion. A registration which existentially chooses one favorable/failing context also changes quantifiers. The theorem type and elaborated implicit context parameters must be reviewed rather than relying only on prose to hide this distinction.

If the site's interface requires one exact positive proposition with every ambient parameter closed, the statement reviewer must approve how the source's unspecified common parameter setting is represented. This assessment supports the fixed-context formulation and the genuinely uniform negative theorem; it is not approval to conceal a different context quantifier in `main` or to claim a merely necessary property is the full TL assertion. The full n quantifiers and TL compatibility above remain explicit in every case.

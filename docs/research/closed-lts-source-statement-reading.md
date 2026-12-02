# Closed LeftToSolve statement: declared-ring existential Jones reading

This note addresses the closed positive declaration extracted by `type_of% @main`. It is a source-interpretation assessment, not a Lean proof, native endpoint acceptance or manuscript edit.

## Recommended closed positive type

Let R be the source's coefficient ring C[t,t^(-1)] and let formalT be its canonical Laurent unit t. Let C_1(R,formalT,A) be the already explicit full all-size inherited TL assertion with the literal displayed grading, every matching, every positive size, all TL relations, and the exact p.79 inclusion compatibility.

Register the closed positive proposition

`exists A : R^units, C_1(R,formalT,A)`.

The one A is fixed outside the all-size quantifier. Do not move its existential inside `forall n`. Do not leave K,t,A as section/theorem parameters in the official `main`, since their closure would instead produce an unprinted positive universal assertion over all contexts.

A Lean declaration shape, with names adapted to the actual implementation, is:

```lean
abbrev SourceCoeff := LaurentPolynomial Complex

-- Canonical unit whose underlying Laurent polynomial is the formal monomial t.
noncomputable def sourceGradingUnit : SourceCoeffˣ := ...

def NgeOriginalConjecture : Prop :=
  ∃ A : SourceCoeffˣ,
    FullInheritedTLClaim SourceCoeff sourceGradingUnit A .displayed

-- Positive declaration in the statement PR; all-size construction and
-- FullInheritedTLClaim must already be explicit, source-reviewed definitions.
theorem main : NgeOriginalConjecture := by
  sorry
```

The ellipsis describes a routine definition to be implemented; it is not an opaque parameter or a proposed axiom. The official positive statement must have no remaining ambient coefficient algebra, grading unit or Jones unit arguments. Expanding `NgeOriginalConjecture` leaves only the existential Jones unit and the full all-size TL assertion over the fixed source ring.

## Source-faithfulness verdict

**Yes: this is a defensible explicitly disclosed standard R-linear reading under the protocol's permission to resolve ambiguous source text.** Nge explicitly constructs the Fock and matching span over R=C[t,t^(-1)]. “Forms a Temperley–Lieb representation” asserts existence of representation data; under this R-linear reading the unspecified scalar Jones parameter is part of that existential data. It is not a demand that every scalar parameter work, and it does not choose A=t or algebraic independence.

The exact p.79 diagram is pi_A(sigma_i)=A U_i+A^(-1)Id with delta=−A²−A^(-2). Keep that assignment and the actual Sigma inclusion square in C_1; an unrelated abstract TL action does not qualify. No writhe-normalization scalar is inserted. The fixed canonical paid-postorder construction and displayed grading must remain disclosed exactly as in the all-size source definition, not hidden in an assumed “source vector” property.

This is **not a claim that the source uniquely determines this closed proposition verbatim**. The source leaves the A/t relation and whether A is introduced only after coefficient extension unspecified. If A was intended in an extension of R, the R-valued existential is one declared-ring interpretation, not a biconditional translation of every extension interpretation. The source comment must say that rather than calling the ambiguity resolved by logic alone.

This qualification does not make the chosen all-size assertion a finite substitute or an arbitrary strengthened positive conjecture. It retains the declared source coefficient ring and all substantive representation requirements. It resolves an omitted scalar as existential data, consistently with the existential representation claim. Acceptance as a source registration rests on the disclosed standard-reading permission, not on pretending an exact printed A/t specification exists.

## Proposed statement-PR source comment

> We use the declared R-linear reading, with R=C[t,t^(-1)] and t its formal Laurent unit. Nge's Section3.1, pp.79–80, specifies compatibility with the Section3.5 braid operators through the skein element A U_i+A^(-1)Id, but gives no A/t identification. The otherwise unspecified Jones unit is therefore included existentially with the representation data, with one A in R^units common to all sizes. The statement retains all n>=1, all prescribed crossingless-matching vectors, all TL relations and the literal inclusion compatibility; it does not assert the positive claim for every coefficient context or every A. The displayed grading rule is primary. The source's implicit counting/regrouping bookkeeping is implemented by the disclosed canonical paid-postorder Grassmannian construction described in the linked source note. If the author intended A only after coefficient extension, that is a separate possible reading; the accompanying stronger negative theorem also rules out all such nontrivial complex-algebra contexts.

## Negative theorem and the extension limitation

The existing mathematical negative family is stronger:

`forall nontrivial commutative C-algebras K, forall t A : K^units,
 not C_1(K,t,A)`.

It immediately proves the negation of the closed registered proposition by taking K=R and t=formalT and eliminating its existential A. The proof PR must prove `not NgeOriginalConjecture`, not replace the registered statement by the open-context family.

Separately, that same stronger theorem directly refutes each possible coefficient-extension reading by its own instantiation. It is incorrect to claim that `not (exists A in R^units, C_1(R,t,A))` **alone** implies failure after every extension. The implication uses the stronger uniform theorem, not a fictitious descent/equivalence result. There is no need to prove that an extension-valued Jones unit descends to R or that a square root belongs to R.

Similarly, a positive `exists context, C(context)` is merely a weaker positive consequence unless that existential context is itself the explicitly selected source reading; it should not silently replace the fixed-R declaration recommended above. A positive theorem with implicit parameters `{K} ... (t A)` closes universally and is also not the recommended registration. The fixed-context family C remains useful infrastructure and the uniform negative result remains mathematically sound; neither alone specifies the protocol's closed original statement.

## Scope and binding

No English, Lean, native-state or engine edit, build or new agent was used in this assessment. Source: Nge arXiv:2302.09354v2, original PDF SHA256 `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`, especially printed pp.79–80,82–84,90–91. This recommendation is conditional on the explicit full all-size construction and C definition already being source-reviewed; it is not permission to use a supplied opaque predicate or omit the full TL compatibility.

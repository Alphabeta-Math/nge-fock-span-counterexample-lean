# Source-faithful finite obstruction

This note is mathematical implementation advice, not an accepted Lean endpoint,
proof receipt, dependency approval, or replacement for the native coordinator.

In the inventory, `InheritedActionNecessaryCondition` concerns an implication:
the proposed inherited Temperley--Lieb action would entail preservation of
each matching span. The manuscript's equation(1) is that necessary condition
of a conjecture, not an asserted established universal invariance theorem.
It must not become a supplier assuming or proving the very invariance that
the final counterexample refutes. Preserve this logical distinction in its
endpoint translation and in the proof graph.

The introductory implication is a general linear-algebra fact: an operator
which is the extension, through submodule inclusion, of an endomorphism of a
submodule preserves that submodule. Proving this universally over modules,
submodules and operators is legitimate and covers the source instance. The
full endpoint chain must then specialize it explicitly to the actual
four-point matching span and the specified operator, using the reviewed
`ActualPrescribedMatchingVectors`, `SpecifiedDegreeTwoBraidOperator` and
`ContractionsAndBraidImage` suppliers. The final source comparison may not be
replaced by a generic lemma alone. The coordinator must check this actual
specialization. This preserves the original universal negative conclusion;
it does not require defining every higher-n matching polynomial merely to
express the general typing implication. No new planned ID is requested.

No relationship between the thesis's Jones parameter A and its Heisenberg
parameter t is needed or supplied. A conjectured Temperley--Lieb action would
in particular give a compatible linear endomorphism of W2 for the specified
generator. Disproving that necessary restriction already excludes the full
inherited action. An independent Laurent parameter A acting by a nonscalar
endomorphism is not part of the source formulation and should not be added.

The actual target needs only the exhaustive four-point matching construction,
the actual degree-two operator applied to xz, and the coefficient functional.
The source's Section3.4 identifies Fock space with the free creation-polynomial
space. A finite polynomial realization must preserve that identification and
the printed adjacent plus sign. H=p_2^(2) is an independent creation variable;
E=y²−H is not another independent generator. No desired independence or
noninvariance hypothesis should be inserted into the theorem.

The current reviewed English v2 retains both readings of the source's
printed p.90 grading discrepancy. The displayed rule is
θ(t)φ(t²)t^(-ell), giving the nested vector
vB(1)=xy+yz+t^(-1)H+E. The worked example's simplified exponents use
θ(t²)φ(t²)t^(-ell), giving vB(t)=xy+yz+t^(-1)H+tE.
Neither reading changes the symmetric coefficient t^(-1) or the operator.
Use vB(c)=xy+yz+t^(-1)H+cE and the uniform certificate

    L(f)=t²([H]f+[y²]f)−t[xy]f.

These are coefficients in the free complete-creation polynomial ring,
with every other creation exponent zero. Since E=y²−H, L(E)=0;
L(vA)=L(vB(c))=0 for every Laurent c, while L(Sigma_(2,2)vA)=2.
The former [y²]−t[xy] certificate and an unqualified assertion that
vB has coefficient tE belong only to the earlier worked-example reading.
Do not carry either into current endpoints as the literal source rule.
The two v2 reviews, `english-independent-review-v2.md` and
`exact-computation-review-v2.md`, supersede that source-reading claim;
older computation and review files are preserved as historical evidence
in the accompanying `README.md` index. This note grants no translation
acceptance or completed Lean verification; native verification remains pending.

If a global polynomial definition of the low-degree annihilators is useful,
the canonical shift construction avoids inventing their values. Let the full
creation ring have variables h_(j,m), m≥1, with h_(j,0)=1 and negative index0.
The annihilation generating operator Q_i(u) is the algebra homomorphism sending

    h_(j,m) ↦ Σ_(r=0..m) c_(i,j,r) h_(j,m−r) u^r.

For adjacent nodes c_0=c_1=1 and all higher c_r=0; for distant nodes c_0=1
and higher c_r=0; for the same node c_r=[r+1] with the source's shifted
quantum-integer sum. On a polynomial this is a finite polynomial in u, so
q_i^(a) is its u^a coefficient. Multiplicativity directly gives the source
q-p commutation relations. The constant coefficient is the identity and
positive coefficients kill the vacuum1. In particular the adjacent shift
sends x↦x+u and z↦z+u, so its first two coefficients on xz are x+z and1.
The source inverse generating series gives q_i^(11)=q_i²−q_i^(2), hence1
on xz. This is the actual Fock action's low-degree calculation; an unrelated
linear map merely declared to have those values would not supply the same
connection. The native translation reviewers/coordinator decide the exact
faithful implementation and record any necessary departure from English.

It is unnecessary to prove braid relations for all degrees: their validity
is itself an upstream conjecture and is not used by the counterexample.
Likewise no all-n classification of spreading-polynomial normal forms is
needed for an exhaustive n2 obstruction. Source bounds and all four-point
marked configurations must still be explicit. A local coefficient certificate
is a full refutation of the original universal invariance statement, not a
proof of a weaker centrality or representation-shadow theorem.

The English group-dot projectors explain the symmetric/alternating split;
their general algebra identities are established independently of Nge's
category. They do not give a functor identifying the two categories.
Reuse any applicable verified owner proof rather than reauthoring it, but
do not add a proof of the whole Mackey theorem or the whole owner library
as an unnecessary dependency.

## Step3 exports: timing clarification

The public all-size source definitions and closed original predicate are required before delivery. Native Step3 returns only a Lean type/value, so a fully explicit local-let endpoint is valid there. Step4 support must expose equivalent public pure definitions without changing that reviewed endpoint. Rejecting the mathematical endpoint solely because globals are not already installed during type-only translation applies the delivery obligation too early. This clarification changes no mathematical claim or final export requirement and grants no proof or review credit. Two fresh reviews of the final endpoint remain required.

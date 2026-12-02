# Nge §3.5: independent inverse-identity check

**Conclusion:** the printed pair Σ,Σ′ is definitely not mutually inverse, already in degree two at t=2. This refutes the explicit proposed inverse identity in the proof strategy. It is not a cleaner, completely interpretation-free refutation of the standalone sentence Conjecture 3.5.1, because that sentence does not explicitly assign Σ′ to an inverse braid generator. Keep the primary §3.6.4 noninvariance result and record this as a separate confirmed source-local formula defect.

## Exact source and wording

Source: Nge, *From Homological Algebra to Topology via Type B Zigzag Algebra and Heisenberg Algebra*, arXiv:2302.09354v2, 21 February 2023.

- §3.5, printed p.84/PDF p.102: “Next, we introduce the braid operators Σi,m, Σ′i,m : F^m_(A_(2n−1)) → F^m_(A_(2n−1)) of multiplying with ςi,m, ς′i,m respectively.” The two operator formulas and both sums are displayed immediately above. I inspected the rendered page directly.
- Conjecture 3.5.1, printed p.85/PDF p.103: “These braid operators define a braid group action representation on the Fock space.”
- Immediately following: “Strategy of Proof. Prove the following identity”, followed first by the product of the displayed unprimed and primed sums equaling `id`, and then by a braid identity. I inspected this rendered page directly too.

This establishes the intended inverse role of the primed formula strongly, through an explicit identity, but the conjecture sentence alone does not contain the word “inverse” or state a map σi^(-1)↦Σ′i,m. A claim about Σ alone cannot be refuted merely by exhibiting a wrong candidate inverse.

There are literal typesetting defects in the Strategy display: its unprimed truncation is printed `0≥|λ|≤n`, whereas the defining formula on p.84 correctly uses `0≤|λ|≤m`; it also uses n instead of m. The calculation below sets n=m=2 and uses the unambiguous defining operators from p.84, so correcting these bounds does not repair the inverse failure. Under a strictly literal reading of `0≥|λ|≤n`, the first factor would be only the empty-partition term; that malformed identity also fails. Do not characterize the mathematical failure as merely this bound typo.

## Exact degree-two computation

Take n=2 (type A3), choose any vertex i, and take m=2. All expressions below include the vacuum v0. Put

u=p_i^(1), H=p_i^(2), E=p_i^(11)=u²−H,
q=q_i^(1), Q=q_i^(2), R=q_i^(11)=q²−Q.

The Schur identities for (11) follow directly from the §3.3 Jacobi–Trudi definition (printed p.83/PDF p.101). The empty partition, (1), (2), (11) have d=0,1,2,0 respectively. Therefore the exact printed §3.5 formulas truncate to

Σ=1−t^(-1)uq+t^(-2)HR+EQ,
Σ′=1−tuq+t^4 HR+t² EQ.

Use the explicit finite-sum convention for quantum integers on printed p.82/PDF p.100:

a=[2]=t+t^(-1), b=[3]=t²+1+t^(-2).

The same-node Heisenberg relation on that page, and the vacuum annihilation in §3.4, give

qH=au, qE=au;
QH=b, QE=1;
RH=1, RE=b.

For completeness: Q(u²)=a² by commuting Q through two u's; hence QE=a²−b=1. Similarly q²H=q²E=a², giving RH=a²−b=1 and RE=a²−1=b. No adjacent-node or crossingless-matching convention enters.

On the ordered basis (H,E), with columns representing images, the operators are

Σ = [[0,t^(-4)],[t²,1−t^(-2)]],
Σ′ = [[t^4−t²,t^6+t^4−1],[t^4,0]].

Consequently, in the same product order as the source's intended first identity,

ΣΣ′H = H+(t^6−t²)E.

At t=2 this is H+60E, unequal to H because H,E are independent in the free creation algebra. The reverse product also fails:

Σ′ΣH=(t^8+t^6−t²)H=316H at t=2.

The parameter 2 is nonzero and all Laurent coefficients are regular there. In characteristic zero, 60E≠0. This is an exact rational counterexample, not numerical approximation.

Independent computation using weighted-degree-two polynomials in the free variables u,H reproduces all six contractions and both composites. Artifacts: `verify-nge-inverse.py` and `verify-nge-inverse.json`. At t=2 its derivative operators are q=(5/2)(∂u+u∂H), Q=(21/4)∂H+(25/8)∂u², R=q²−Q, which exactly realize the displayed contraction table through degree two.

## Limits and disposition

1. **Confirmed:** the defining primed operator is not the inverse of the defining unprimed operator; the explicitly proposed inverse identity is false after correcting its obvious truncation typo.
2. **Intended-action reading:** the specified assignment of positive generators to Σ and negative generators to Σ′ cannot be a braid-group action.
3. **Standalone conjecture wording:** the source does not explicitly spell out that assignment in the single sentence Conjecture 3.5.1. Thus the inversion failure alone is not a fully literal disproof of the possibility that the unprimed Σ operators braid and have some different inverses. This remains unassessed here.
4. **Concrete evidence for that distinction:** Σ's degree-two determinant is −t^(-2), so this block is invertible. Its true inverse is [[1−t²,t^(-2)],[t^4,0]], distinct from the printed Σ′. Replacing only the degree-two coefficient t^4 of HR in Σ′ by 1 repairs this block; no general repaired formula or theorem is claimed.
5. No statement is made against the thesis's established type-B braid results in earlier chapters. No Lean build, new agent, or existing-repository edit was used.

## Source binding

PDF SHA-256: `a33b49f0a28dfdb413c49457a2fc826e259f7f93aa62e54d5df61edf7e7e2fcb`.

The relevant source pages 100–103 (printed pp.82–85) and their rendered/extracted SHA-256 values are in `nge-independent-source-provenance.json`, created during the independent main review. The displayed formulas on PDF pp.102–103 were visually inspected again for this supplement.

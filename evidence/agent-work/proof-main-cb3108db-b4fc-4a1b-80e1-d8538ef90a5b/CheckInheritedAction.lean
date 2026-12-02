import FockCounterexample.CreationPolynomialFockRealization

theorem InheritedActionNecessaryCondition : (
let R := _root_.LaurentPolynomial _root_.Complex
let I := _root_.Fin 3 × _root_.PNat
let Fock := _root_.MvPolynomial I R
let End := Fock →ₗ[R] Fock
let tPower := _root_.CreationPolynomialFockRealization.1
let create : I → Fock := _root_.CreationPolynomialFockRealization.2.2.1 3
let middle : _root_.Fin 3 := 1
let complete (j : _root_.Fin 3) (m : _root_.Nat) : Fock :=
  if h : 0 < m then create (j, ⟨m, h⟩) else 1
let shift (j : _root_.Fin 3) (k : _root_.Nat) : R :=
  if j = middle then
    _root_.Finset.sum (_root_.Finset.range (k + 1)) (fun b => tPower (2 * (b : _root_.Int) - (k : _root_.Int)))
  else if k ≤ 1 then 1 else 0
let substitute (a : I) : _root_.Polynomial Fock :=
  _root_.Finset.sum (_root_.Finset.range (a.2.val + 1)) (fun k =>
    _root_.Polynomial.C (shift a.1 k • complete a.1 (a.2.val - k)) * _root_.Polynomial.X ^ k)
let q (k : _root_.Nat) : End :=
  _root_.LinearMap.comp
    (_root_.LinearMap.restrictScalars R (_root_.Polynomial.lcoeff Fock k))
    (_root_.AlgHom.toLinearMap (_root_.MvPolynomial.aeval substitute))
let qAlt : End := _root_.LinearMap.comp (q 1) (q 1) - q 2
let y := create (middle, 1)
let H := create (middle, 2)
let rows : _root_.Fin 4 → _root_.List _root_.Nat := ![[], [1], [2], [1, 1]]
let d (s : _root_.Fin 4) : _root_.Int :=
  let parts := rows s
  let r := _root_.List.length
    (_root_.List.filter (fun row => _root_.Decidable.decide (row.2 < row.1))
      (_root_.List.zipIdx parts))
  let horizontal := _root_.List.sum (_root_.List.map (fun n => n - r) (_root_.List.take r parts))
  let vertical := _root_.List.sum (_root_.List.drop r parts)
  (horizontal : _root_.Int) - (vertical : _root_.Int) + (r : _root_.Int)
let transpose : _root_.Equiv.Perm (_root_.Fin 4) := _root_.Equiv.swap 2 3
let pSchur : _root_.Fin 4 → Fock := ![1, y, H, y ^ 2 - H]
let qSchur : _root_.Fin 4 → End := ![_root_.LinearMap.id, q 1, q 2, qAlt]
let sigma : End :=
  _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Fin 4)) (fun s =>
    (((-1 : R) ^ (_root_.Int.natAbs (d s))) * tPower (-d s)) •
      _root_.LinearMap.comp (_root_.LinearMap.mulLeft R (pSchur s)) (qSchur (transpose s)))
let x := create (0, 1)
let z := create (2, 1)
let E := y ^ 2 - H
let vA := x * z
let T : _root_.Int → R := _root_.LaurentPolynomial.T
let vB (c : R) : Fock :=
  x * y + y * z + T (-1) • H + c • E
let W (c : R) : _root_.Submodule R Fock :=
  _root_.Submodule.span R ({vA} : _root_.Set Fock) ⊔
    _root_.Submodule.span R ({vB c} : _root_.Set Fock)
let literalSpan := W 1
let workedSpan := W (T 1)
let necessary {M : Type} [_root_.AddCommGroup M] [_root_.Module R M]
    (U : _root_.Submodule R M) (op : _root_.Module.End R M) : Prop :=
  (∃ lift : _root_.Module.End R U,
    _root_.LinearMap.comp (_root_.Submodule.subtype U) lift =
      _root_.LinearMap.comp op (_root_.Submodule.subtype U)) →
    _root_.Submodule.map op U ≤ U
(∀ (M : Type) [_root_.AddCommGroup M] [_root_.Module R M]
    (U : _root_.Submodule R M) (op : _root_.Module.End R M), necessary U op) ∧
  necessary literalSpan sigma ∧ necessary workedSpan sigma
) :=
(by
  intro R I Fock End tPower create middle complete shift substitute q qAlt y H rows d
    transpose pSchur qSchur sigma x z E vA T vB W literalSpan workedSpan necessary
  -- English v2 §1: a restriction through inclusion sends each member of
  -- the submodule back into it. Take a preimage of an element of the image
  -- and evaluate the commuting equality at that preimage.
  have preserves (M : Type) [AddCommGroup M] [Module R M]
      (U : Submodule R M) (op : Module.End R M) : necessary U op := by
    rintro ⟨lift, commutes⟩ image hImage
    obtain ⟨preimage, hPreimage, hImageEq⟩ := Submodule.mem_map.mp hImage
    let u : U := ⟨preimage, hPreimage⟩
    have hCommutes : (lift u : M) = op preimage :=
      congrArg (fun f : U →ₗ[R] M => f u) commutes
    rw [← hImageEq, ← hCommutes]
    exact (lift u).property
  -- Nge's printed p. 90 displays θ(t)φ(t²)t^(-ℓ), giving c = 1
  -- when θ = t, φ = 1 and ℓ = 1. The worked alternating simplification
  -- uses θ(t²), giving c = t for the same data (English v2 §3, Step 3).
  -- Apply the implication to both evaluated spans and the source sum for
  -- Σ_(2,2). ActualPrescribedMatchingVectors identifies the two source
  -- spans with these evaluated spans in the final obstruction.
  exact ⟨preserves, preserves Fock literalSpan sigma, preserves Fock workedSpan sigma⟩)

#print axioms InheritedActionNecessaryCondition

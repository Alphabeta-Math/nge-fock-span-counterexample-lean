import FockCounterexample.SpecifiedDegreeTwoBraidOperator
import FockCounterexample.OrdinaryAdjunctionCupAndCap

set_option maxHeartbeats 2000000

theorem TwoAnnihilationContractionAndAlternatingSplit : (
let R := LaurentPolynomial Complex
let I := Fin 3 × PNat
let Fock := MvPolynomial I R
let End := Module.End R Fock
let tPower := CreationPolynomialFockRealization.1
let create : I → Fock := CreationPolynomialFockRealization.2.2.1 3
let middle : Fin 3 := 1
let complete (j : Fin 3) (m : Nat) : Fock :=
  if h : 0 < m then create (j, ⟨m, h⟩) else 1
let shift (j : Fin 3) (k : Nat) : R :=
  if j = middle then
    Finset.sum (Finset.range (k + 1)) (fun b => tPower (2 * (b : Int) - (k : Int)))
  else if k ≤ 1 then 1 else 0
let substitute (a : I) : Polynomial Fock :=
  Finset.sum (Finset.range (a.2.val + 1)) (fun k =>
    Polynomial.C (shift a.1 k • complete a.1 (a.2.val - k)) * Polynomial.X ^ k)
let q (k : Nat) : End :=
  ((Polynomial.lcoeff Fock k).restrictScalars R).comp (MvPolynomial.aeval substitute).toLinearMap
let completeAnnihilators : PowerSeries End :=
  PowerSeries.mk (fun k => if k = 0 then 1 else q k)
let qAlt : End := PowerSeries.coeff 2 (PowerSeries.invOfUnit completeAnnihilators 1)
let xz := create (0, 1) * create (2, 1)
q 1 (q 1 xz) = 2 ∧
  q 2 xz = 1 ∧
  qAlt = (q 1).comp (q 1) - q 2 ∧
  qAlt xz = 1
) :=
(by
  intro R I Fock End tPower create middle complete shift substitute q
    completeAnnihilators qAlt xz

  -- Xiao §4, Lemma 2, Steps 1–2, using Nge §3.3 (printed p. 82).
  -- The q maps are the substitution coefficient maps in
  -- SpecifiedDegreeTwoBraidOperator. The ordinary cup and cap organize
  -- the straightening as in OrdinaryAdjunctionCupAndCap. In the Fock
  -- realization the positive adjacent relation supplies its scalar 1.
  -- The same-node shifted quantum integer is unused: its p. 82 printed
  -- fraction gives 1 at r=1, whereas the displayed sum gives t⁻¹+t.
  let x : Fock := create (0, 1)
  let z : Fock := create (2, 1)
  have hxz : xz = x * z := rfl
  have completeOne (j : Fin 3) : complete j 1 = create (j, 1) := by
    simp only [complete, dite_eq_left (by decide : 0 < (1 : Nat)), PNat.mk_ofNat]
  have completeZero (j : Fin 3) : complete j 0 = 1 := by
    simp only [complete, Nat.lt_irrefl, dite_false]
  have adjacent (j : Fin 3) (hj : j ≠ middle) :
      substitute (j, 1) = Polynomial.C (create (j, 1)) + Polynomial.X := by
    have shiftZero : shift j 0 = 1 := by simp [shift, hj]
    have shiftOne : shift j 1 = 1 := by simp [shift, hj]
    let term (k : Nat) : Polynomial Fock :=
      Polynomial.C (shift j k • complete j (1 - k)) * Polynomial.X ^ k
    change (∑ k ∈ Finset.range 2, term k) = _
    rw [show (2 : Nat) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [term, Nat.sub_zero, Nat.sub_self, shiftZero, shiftOne,
      one_smul, completeOne, completeZero, pow_zero, pow_one, mul_one,
      Polynomial.C_1, one_mul]
  let Q : Fock →ₐ[R] Polynomial Fock := MvPolynomial.aeval substitute
  have qCoeff (k : Nat) (f : Fock) : q k f = (Q f).coeff k := rfl
  have straightened (j : Fin 3) (hj : j ≠ middle) :
      Q (create (j, 1)) = Polynomial.C (create (j, 1)) + Polynomial.X := by
    have creator : create (j, 1) = MvPolynomial.X (j, 1) := rfl
    calc
      Q (create (j, 1)) = substitute (j, 1) := by
        rw [creator]
        exact MvPolynomial.aeval_X substitute (j, 1)
      _ = _ := adjacent j hj
  have hx : Q x = Polynomial.C x + Polynomial.X :=
    straightened 0 (by decide)
  have hz : Q z = Polynomial.C z + Polynomial.X :=
    straightened 2 (by decide)

  -- The coefficient convolution is the straightening past the two
  -- creators. Each linear factor has one positive contraction and
  -- no term in degree two. The product of the two degree-one terms
  -- is the surviving vacuum term in the complete contraction.
  have antidiagonalOne :
      Finset.antidiagonal (1 : Nat) = {(0, 1), (1, 0)} := by decide
  have antidiagonalTwo :
      Finset.antidiagonal (2 : Nat) = {(0, 2), (1, 1), (2, 0)} := by decide
  have adjacentProduct {A : Type} [CommRing A] (a b : A) :
      let P := (Polynomial.C a + Polynomial.X) * (Polynomial.C b + Polynomial.X)
      P.coeff 1 = a + b ∧ P.coeff 2 = 1 := by
    dsimp only
    constructor
    · rw [Polynomial.coeff_mul, antidiagonalOne]
      simp [Polynomial.coeff_X]
    · rw [Polynomial.coeff_mul, antidiagonalTwo]
      simp [Polynomial.coeff_X]
  have single : q 1 xz = x + z := by
    rw [qCoeff, hxz, map_mul, hx, hz]
    exact (adjacentProduct x z).1
  have double : q 1 (q 1 xz) = 2 := by
    rw [single, map_add, qCoeff, qCoeff, hx, hz]
    simp [Polynomial.coeff_X, one_add_one_eq_two]
  have completeTwo : q 2 xz = 1 := by
    rw [qCoeff, hxz, map_mul, hx, hz]
    exact (adjacentProduct x z).2

  -- Step 2 applies the inverse-series comparison of equation (3) on
  -- the annihilation side. TwoBoxCreationSchurIdentity states the
  -- creation instance. Here the coefficient ring is the endomorphism
  -- ring, so the convolution keeps the order of the factors.
  have inverseQuadratic {S : Type} [Ring S] (a : Nat → S) (ha0 : a 0 = 1) :
      PowerSeries.coeff 2 (PowerSeries.invOfUnit (PowerSeries.mk a) 1) =
        a 1 * a 1 - a 2 := by
    let A := PowerSeries.mk a
    let B := PowerSeries.invOfUnit A 1
    have hA : PowerSeries.constantCoeff A = ↑(1 : Sˣ) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Units.val_one]
      exact (PowerSeries.coeff_mk 0 a).trans ha0
    have hAB : A * B = 1 := PowerSeries.mul_invOfUnit A 1 hA
    have hB0 : PowerSeries.coeff 0 B = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simpa only [B, inv_one, Units.val_one] using
        PowerSeries.constantCoeff_invOfUnit A (1 : Sˣ)
    have hOne : PowerSeries.coeff 1 (A * B) = 0 := by rw [hAB]; simp
    rw [PowerSeries.coeff_mul, antidiagonalOne] at hOne
    have hB1 : PowerSeries.coeff 1 B = -a 1 :=
      eq_neg_of_add_eq_zero_left (by simpa [A, ha0, hB0] using hOne)
    have hTwo : PowerSeries.coeff 2 (A * B) = 0 := by rw [hAB]; simp
    rw [PowerSeries.coeff_mul, antidiagonalTwo] at hTwo
    change PowerSeries.coeff 2 B = a 1 * a 1 - a 2
    apply eq_sub_iff_add_eq.mpr
    rw [← sub_eq_zero, sub_eq_add_neg, add_assoc, add_comm (a 2)]
    simpa [A, ha0, hB0, hB1] using hTwo

  -- This split identifies the inverse coefficient with the
  -- alternating linear map (composition minus q 2) in the registered
  -- braid expansion. The independent S₂ projectors supply the channel
  -- names in the manuscript.
  let a (k : Nat) : End := if k = 0 then 1 else q k
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = q 1 := by simp [a]
  have ha2 : a 2 = q 2 := by simp [a]
  have split : qAlt = (q 1).comp (q 1) - q 2 := by
    change PowerSeries.coeff 2 (PowerSeries.invOfUnit (PowerSeries.mk a) 1) =
      q 1 * q 1 - q 2
    rw [inverseQuadratic a ha0, ha1, ha2]
  refine ⟨double, completeTwo, split, ?_⟩
  rw [split, LinearMap.sub_apply, LinearMap.comp_apply, double, completeTwo,
    ← one_add_one_eq_two, add_sub_cancel_right])

#print axioms TwoAnnihilationContractionAndAlternatingSplit


#check OrdinaryAdjunctionCupAndCap

-- Check that the endpoint rewrites the alternating operator in the supplier's
-- actual expansion, on its declared weighted-degree-two domain.
example : (
let R := LaurentPolynomial Complex
let I := Fin 3 × PNat
let Fock := MvPolynomial I R
let End := Fock →ₗ[R] Fock
let tPower := CreationPolynomialFockRealization.1
let create : I → Fock := CreationPolynomialFockRealization.2.2.1 3
let degreeTwo := CreationPolynomialFockRealization.2.2.2.2.2.1 3 2
let middle : Fin 3 := 1
let complete (j : Fin 3) (m : Nat) : Fock :=
  if h : 0 < m then create (j, ⟨m, h⟩) else 1
let shift (j : Fin 3) (k : Nat) : R :=
  if j = middle then
    Finset.sum (Finset.range (k + 1)) (fun b => tPower (2 * (b : Int) - (k : Int)))
  else if k ≤ 1 then 1 else 0
let substitute (a : I) : Polynomial Fock :=
  Finset.sum (Finset.range (a.2.val + 1)) (fun k =>
    Polynomial.C (shift a.1 k • complete a.1 (a.2.val - k)) * Polynomial.X ^ k)
let q (k : Nat) : End :=
  ((Polynomial.lcoeff Fock k).restrictScalars R).comp (MvPolynomial.aeval substitute).toLinearMap
let qAlt : End := (q 1).comp (q 1) - q 2
let y := create (middle, 1)
let H := create (middle, 2)
let E := PowerSeries.coeff 2 (PowerSeries.invOfUnit (PowerSeries.mk (complete middle)) 1)
let rows : Fin 4 → List Nat := ![[], [1], [2], [1, 1]]
let d (s : Fin 4) : Int :=
  let parts := rows s
  let r := (parts.zipIdx.filter (fun row => decide (row.2 < row.1))).length
  let horizontal := ((parts.take r).map (fun n => n - r)).sum
  let vertical := (parts.drop r).sum
  (horizontal : Int) - (vertical : Int) + (r : Int)
let transpose : Equiv.Perm (Fin 4) := Equiv.swap 2 3
let pSchur : Fin 4 → Fock := ![1, y, H, y ^ 2 - H]
let qSchur : Fin 4 → End := ![LinearMap.id, q 1, q 2, qAlt]
let sigma : End :=
  Finset.sum (Finset.univ : Finset (Fin 4)) (fun s =>
    (((-1 : R) ^ (Int.natAbs (d s))) * tPower (-d s)) •
      (LinearMap.mulLeft R (pSchur s)).comp (qSchur (transpose s)))
let inverseQ : End :=
  PowerSeries.coeff 2 (PowerSeries.invOfUnit (PowerSeries.mk
    (fun k => if k = 0 then 1 else q k)) 1)
∀ f : degreeTwo,
  sigma f.val = f.val - tPower (-1) • (y * q 1 f.val) +
    tPower (-2) • (H * inverseQ f.val) + E * q 2 f.val
) := by
  intro R I Fock End tPower create degreeTwo middle complete shift substitute q qAlt
    y H E rows d transpose pSchur qSchur sigma inverseQ f
  have hi : inverseQ = qAlt := TwoAnnihilationContractionAndAlternatingSplit.2.2.1
  rw [hi]
  exact SpecifiedDegreeTwoBraidOperator.2.2.2.2 f

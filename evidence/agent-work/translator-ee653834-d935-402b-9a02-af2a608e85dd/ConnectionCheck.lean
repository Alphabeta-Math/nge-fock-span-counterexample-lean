import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Notation

def SpecifiedDegreeTwoBraidOperator : Prop := (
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
d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 2 ∧ d 3 = 0 ∧
  ∀ f : degreeTwo,
    sigma f.val = f.val - tPower (-1) • (y * q 1 f.val) +
      tPower (-2) • (H * qAlt f.val) + E * q 2 f.val
)


private theorem evaluateExpansion (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (t1 t2 : R) (y H E : A) (q1 qAlt q2 : A →ₗ[R] A) (f : A) :
    (LinearMap.mulLeft R 1 ∘ₗ LinearMap.id +
      (-t1) • (LinearMap.mulLeft R y ∘ₗ q1) +
      t2 • (LinearMap.mulLeft R H ∘ₗ qAlt) +
      (LinearMap.mulLeft R E ∘ₗ q2) : A →ₗ[R] A) f =
      f - t1 • (y * q1 f) + t2 • (H * qAlt f) + E * q2 f := by
  simp [sub_eq_add_neg]

example (TwoBoxCreationSchurIdentity : (
let R := LaurentPolynomial Complex
let Fock := MvPolynomial (Fin 3 × PNat) R
let create := CreationPolynomialFockRealization.2.2.1 3
let y := create (1, 1)
let H := create (1, 2)
let complete : PowerSeries Fock :=
  PowerSeries.mk (fun n => if h : 0 < n then create (1, ⟨n, h⟩) else 1)
let E := PowerSeries.coeff 2 (PowerSeries.invOfUnit complete 1)
E = y ^ 2 - H
)) : SpecifiedDegreeTwoBraidOperator := by
  unfold SpecifiedDegreeTwoBraidOperator
  intro R I Fock End tPower create degreeTwo middle complete shift substitute q qAlt y H E
    rows d transpose pSchur qSchur sigma
  have h0 : d 0 = 0 := by decide
  have h1 : d 1 = 1 := by decide
  have h2 : d 2 = 2 := by decide
  have h3 : d 3 = 0 := by decide
  refine ⟨h0, h1, h2, h3, ?_⟩
  intro f
  have t0 : tPower 0 = 1 := LaurentPolynomial.T_zero
  have hE : E = y ^ 2 - H := TwoBoxCreationSchurIdentity
  have ht0 : transpose 0 = 0 := by decide
  have ht1 : transpose 1 = 1 := by decide
  have ht2 : transpose 2 = 3 := by decide
  have ht3 : transpose 3 = 2 := by decide
  have hp0 : pSchur 0 = 1 := rfl
  have hp1 : pSchur 1 = y := rfl
  have hp2 : pSchur 2 = H := rfl
  have hp3 : pSchur 3 = y ^ 2 - H := rfl
  have hq0 : qSchur 0 = LinearMap.id := rfl
  have hq1 : qSchur 1 = q 1 := rfl
  have hq2 : qSchur 2 = q 2 := rfl
  have hq3 : qSchur 3 = qAlt := rfl
  dsimp only [sigma]
  rw [Fin.sum_univ_four, h0, h1, h2, h3, ht0, ht1, ht2, ht3, hp0, hp1, hp2, hp3,
    hq0, hq1, hq2, hq3, hE]
  have hAbs1 : Int.natAbs (1 : Int) = 1 := rfl
  have hAbs2 : Int.natAbs (2 : Int) = 2 := rfl
  simp only [Int.neg_zero, t0, Int.natAbs_zero, hAbs1, hAbs2, pow_zero, pow_one,
    neg_one_sq, neg_mul, one_mul, one_smul]
  exact evaluateExpansion R Fock (tPower (-1)) (tPower (-2)) y H (y ^ 2 - H)
    (q 1) qAlt (q 2) f.val

import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Notation

example (r : Nat) (a : Fin r × PNat) :
    CreationPolynomialFockRealization.2.2.1 r a = MvPolynomial.X a := rfl

example (r : Nat) : CreationPolynomialFockRealization.2.1 r = 1 := rfl

example (k : Int) : CreationPolynomialFockRealization.1 k = LaurentPolynomial.T k := rfl

example :
    CreationPolynomialFockRealization.2.2.2.2.2.1 3 2 =
      MvPolynomial.weightedHomogeneousSubmodule (LaurentPolynomial Complex)
        (fun a : Fin 3 × PNat => a.2.val) 2 := rfl

def ReviewedEndpoint : Prop := (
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

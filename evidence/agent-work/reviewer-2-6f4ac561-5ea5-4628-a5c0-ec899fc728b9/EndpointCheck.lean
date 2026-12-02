import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.PowerSeries.Inverse

def TwoAnnihilationContractionAndAlternatingSplit : Prop := (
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
)

example : CreationPolynomialFockRealization.2.1 3 = 1 := rfl

example : CreationPolynomialFockRealization.2.2.1 3 = MvPolynomial.X := rfl

example : CreationPolynomialFockRealization.1 = LaurentPolynomial.T := rfl

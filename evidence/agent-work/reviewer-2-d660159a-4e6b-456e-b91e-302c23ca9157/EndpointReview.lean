import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.MvPolynomial.Basic
import FockCounterexample.CreationPolynomialFockRealization

def ReviewedEndpoint : Prop := (
let Creator := Fin 3 × PNat
let index : Fin 4 → Creator := ![(0, 1), (1, 1), (2, 1), (1, 2)]
let independence := fun (R : Type) [CommRing R]
    (create : Creator → MvPolynomial Creator R) =>
  let Fock := MvPolynomial Creator R
  let x := create (index 0)
  let y := create (index 1)
  let z := create (index 2)
  let H := create (index 3)
  let complete : PowerSeries Fock :=
    PowerSeries.mk (fun n => if h : 0 < n then create (1, ⟨n, h⟩) else 1)
  let E := PowerSeries.coeff 2 (PowerSeries.invOfUnit complete 1)
  let realization : Fock →ₐ[R] Fock := MvPolynomial.aeval create
  Function.Injective (MvPolynomial.aeval (R := R) (fun i : Fin 4 => create (index i))) ∧
  Function.Injective realization ∧
  LinearIndependent R (fun d : Creator →₀ Nat => realization (MvPolynomial.monomial d 1)) ∧
  LinearIndependent R (![x * z, x * y, y * z, H, y ^ 2] : Fin 5 → Fock) ∧
  LinearIndependent R (![x * z, x * y, y * z, H, E] : Fin 5 → Fock)
independence (LaurentPolynomial Complex) (CreationPolynomialFockRealization.2.2.1 3) ∧
independence (RatFunc Complex) MvPolynomial.X
)

example (r : Nat) :
    CreationPolynomialFockRealization.2.1 r =
      (1 : MvPolynomial (Fin r × PNat) (LaurentPolynomial Complex)) := rfl

example (r : Nat) :
    CreationPolynomialFockRealization.2.2.1 r =
      (MvPolynomial.X : Fin r × PNat → MvPolynomial (Fin r × PNat) (LaurentPolynomial Complex)) := rfl

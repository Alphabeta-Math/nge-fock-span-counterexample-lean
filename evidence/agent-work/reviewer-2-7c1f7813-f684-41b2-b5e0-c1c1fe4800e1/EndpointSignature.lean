import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

abbrev ReviewedEndpoint :=
  let R := LaurentPolynomial Complex
  let Creator := fun r : Nat => Fin r × PNat
  let Fock := fun r : Nat => MvPolynomial (Creator r) R
  Σ (tPower : Int → R)
    (vacuum : (r : Nat) → Fock r)
    (create : (r : Nat) → Creator r → Fock r)
    (monomialVectors : Fin 5 → Fock 3)
    (schurVectors : Fin 5 → Fock 3),
    { degree : (r : Nat) → Nat → Submodule R (Fock r) //
      (∀ k : Int, tPower k = LaurentPolynomial.T k) ∧
      (∀ r : Nat, Function.Bijective
        (fun f : Fock r => MvPolynomial.aeval (create r) f * vacuum r)) ∧
      (∀ r : Nat, ∀ a b : Creator r, create r a * create r b = create r b * create r a) ∧
      (∀ r m : Nat, degree r m =
        MvPolynomial.weightedHomogeneousSubmodule R (fun a : Creator r => a.2.val) m) ∧
      (let x := create 3 (0, 1)
       let y := create 3 (1, 1)
       let z := create 3 (2, 1)
       let H := create 3 (1, 2)
       let v := vacuum 3
       monomialVectors = ![x * z * v, x * y * v, y * z * v, H * v, y ^ 2 * v] ∧
       schurVectors = ![x * z * v, x * y * v, y * z * v, H * v, (y ^ 2 - H) * v]) ∧
      (∀ i : Fin 5, monomialVectors i ∈ degree 3 2 ∧ schurVectors i ∈ degree 3 2) ∧
      LinearIndependent R monomialVectors ∧ LinearIndependent R schurVectors }

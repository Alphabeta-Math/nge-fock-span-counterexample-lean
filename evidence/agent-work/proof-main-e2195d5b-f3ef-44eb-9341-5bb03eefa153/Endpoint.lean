import Mathlib.RingTheory.PowerSeries.Inverse
import FockCounterexample.CreationPolynomialFockRealization

set_option maxHeartbeats 2000000

theorem TwoBoxCreationSchurIdentity : (
let R := LaurentPolynomial Complex
let Fock := MvPolynomial (Fin 3 × PNat) R
let create := CreationPolynomialFockRealization.2.2.1 3
let y := create (1, 1)
let H := create (1, 2)
let complete : PowerSeries Fock :=
  PowerSeries.mk (fun n => if h : 0 < n then create (1, ⟨n, h⟩) else 1)
let E := PowerSeries.coeff 2 (PowerSeries.invOfUnit complete 1)
E = y ^ 2 - H) :=
(by
  -- Manuscript §2, equation (3), and Nge, arXiv:2302.09354v2, printed p. 83:
  -- the two generating functions multiply to 1. The elementary series
  -- has sign (-1)^n in degree n, so its quadratic coefficient is E.
  -- Printed p. 90 displays θ(t)φ(t²)t^(-ℓ), while the worked exponents
  -- use θ(t²). In the repeated-middle four-point configuration these
  -- give weights 1 and t on E, respectively. Both use this same E.
  have inverseQuadratic (S : Type) [Ring S] (a : Nat → S) (ha0 : a 0 = 1) :
      PowerSeries.coeff 2 (PowerSeries.invOfUnit (PowerSeries.mk a) 1) =
        a 1 ^ 2 - a 2 := by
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
    -- PowerSeries.coeff_mul expands the defining formal series product.
    -- Degree one gives B₁ = −a₁ for the quadratic comparison.
    have antidiagonalOne :
        Finset.antidiagonal (1 : Nat) = {(0, 1), (1, 0)} := by decide
    have antidiagonalTwo :
        Finset.antidiagonal (2 : Nat) = {(0, 2), (1, 1), (2, 0)} := by decide
    have hOne : PowerSeries.coeff 1 (A * B) = 0 := by rw [hAB]; simp
    rw [PowerSeries.coeff_mul, antidiagonalOne] at hOne
    have hB1 : PowerSeries.coeff 1 B = -a 1 :=
      eq_neg_of_add_eq_zero_left (by simpa [A, ha0, hB0] using hOne)
    have hTwo : PowerSeries.coeff 2 (A * B) = 0 := by rw [hAB]; simp
    rw [PowerSeries.coeff_mul, antidiagonalTwo] at hTwo
    change PowerSeries.coeff 2 B = a 1 ^ 2 - a 2
    apply eq_sub_iff_add_eq.mpr
    rw [pow_two, ← sub_eq_zero, sub_eq_add_neg, add_assoc, add_comm (a 2)]
    simpa [A, ha0, hB0, hB1] using hTwo
  -- Apply the comparison to the registered Fock creators at node 2
  -- (Fin index 1), using the series with degree-zero coefficient 1.
  intro R Fock create y H complete E
  let a (n : Nat) : Fock := if h : 0 < n then create (1, ⟨n, h⟩) else 1
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = y := by simp only [a, dite_eq_left (by decide : 0 < (1 : Nat)), y, PNat.mk_ofNat]
  have ha2 : a 2 = H := by simp only [a, dite_eq_left (by decide : 0 < (2 : Nat)), H, PNat.mk_ofNat]
  change PowerSeries.coeff 2 (PowerSeries.invOfUnit (PowerSeries.mk a) 1) = y ^ 2 - H
  rw [inverseQuadratic Fock a ha0, ha1, ha2])

#print axioms TwoBoxCreationSchurIdentity

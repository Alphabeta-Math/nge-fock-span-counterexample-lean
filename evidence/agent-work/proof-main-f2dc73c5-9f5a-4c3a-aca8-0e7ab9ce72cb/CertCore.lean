import Vector
import FockConnection

namespace FockCounterexample.AllSizeSource.Finite
open FockCounterexample.AllSizeSource
open scoped Classical BigOperators
set_option maxHeartbeats 2000000

variable {K : Type*} [CommRing K]

def ex (j : Node 2) (m : PNat) (d : Nat) : Creator 2 →₀ Nat :=
  Finsupp.single (j,m) d

noncomputable def cert (t : Kˣ) : P K 2 →ₗ[K] K :=
  ((t : K)^2) • (MvPolynomial.lcoeff K (ex 1 2 1) + MvPolynomial.lcoeff K (ex 1 1 2))
    - (t : K) • MvPolynomial.lcoeff K (ex 0 1 1 + ex 1 1 1)

theorem monomial_xz : (x*z : P K 2) = MvPolynomial.monomial (ex 0 1 1 + ex 2 1 1) 1 := by
  change MvPolynomial.X (0,1) * MvPolynomial.X (2,1) = _
  rw [MvPolynomial.X_def, MvPolynomial.X_def, MvPolynomial.monomial_mul_monomial, one_mul]

theorem monomial_xy : (x*y : P K 2) = MvPolynomial.monomial (ex 0 1 1 + ex 1 1 1) 1 := by
  change MvPolynomial.X (0,1) * MvPolynomial.X (1,1) = _
  rw [MvPolynomial.X_def, MvPolynomial.X_def, MvPolynomial.monomial_mul_monomial, one_mul]

theorem monomial_yz : (y*z : P K 2) = MvPolynomial.monomial (ex 1 1 1 + ex 2 1 1) 1 := by
  change MvPolynomial.X (1,1) * MvPolynomial.X (2,1) = _
  rw [MvPolynomial.X_def, MvPolynomial.X_def, MvPolynomial.monomial_mul_monomial, one_mul]

theorem monomial_H : (H : P K 2) = MvPolynomial.monomial (ex 1 2 1) 1 := rfl

theorem monomial_yy : (y^2 : P K 2) = MvPolynomial.monomial (ex 1 1 2) 1 := by
  exact MvPolynomial.X_pow_eq_monomial _ _

theorem cert_monomial (t : Kˣ) (d : Creator 2 →₀ Nat) :
    cert t (MvPolynomial.monomial d 1) =
      (t : K)^2 * ((if d = ex 1 2 1 then 1 else 0) + (if d = ex 1 1 2 then 1 else 0)) -
        (t : K) * (if d = ex 0 1 1 + ex 1 1 1 then 1 else 0) := by
  simp [cert, MvPolynomial.coeff_monomial]

-- All other creation exponents are zero. A differing coordinate witnesses
-- each required inequality of finitely supported exponents.
private theorem exp_xz_H : ex 0 1 1 + ex 2 1 1 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0,1)) h
  have hbad : (1 : Nat) = 0 := hh
  contradiction
private theorem exp_xz_yy : ex 0 1 1 + ex 2 1 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  revert hh
  decide

private theorem exp_xz_xy : ex 0 1 1 + ex 2 1 1 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (2, 1)) h
  revert hh
  decide

private theorem exp_xy_H : ex 0 1 1 + ex 1 1 1 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  revert hh
  decide

private theorem exp_xy_yy : ex 0 1 1 + ex 1 1 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  revert hh
  decide

private theorem exp_yz_H : ex 1 1 1 + ex 2 1 1 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (2, 1)) h
  revert hh
  decide

private theorem exp_yz_yy : ex 1 1 1 + ex 2 1 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (2, 1)) h
  revert hh
  decide

private theorem exp_yz_xy : ex 1 1 1 + ex 2 1 1 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  revert hh
  decide

private theorem exp_H_yy : ex 1 2 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (1, 2)) h
  revert hh
  decide

private theorem exp_H_xy : ex 1 2 1 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (1, 2)) h
  revert hh
  decide

private theorem exp_yy_H : ex 1 1 2 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (1, 2)) h
  revert hh
  decide

private theorem exp_yy_xy : ex 1 1 2 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  revert hh
  decide

theorem cert_xz (t : Kˣ) : cert t (x*z) = 0 := by
  rw [monomial_xz, cert_monomial]
  simp [exp_xz_H, exp_xz_yy, exp_xz_xy]

theorem cert_xy (t : Kˣ) : cert t (x*y) = -(t : K) := by
  rw [monomial_xy, cert_monomial]
  simp [exp_xy_H, exp_xy_yy]

theorem cert_yz (t : Kˣ) : cert t (y*z) = 0 := by
  rw [monomial_yz, cert_monomial]
  simp [exp_yz_H, exp_yz_yy, exp_yz_xy]

theorem cert_H (t : Kˣ) : cert t (H) = (t : K)^2 := by
  rw [monomial_H, cert_monomial]
  simp [exp_H_yy, exp_H_xy]

theorem cert_yy (t : Kˣ) : cert t (y^2) = (t : K)^2 := by
  rw [monomial_yy, cert_monomial]
  simp [exp_yy_H, exp_yy_xy]

theorem cert_E (t : Kˣ) : cert t E = 0 := by
  rw [map_sub, cert_yy, cert_H, sub_self]

theorem cert_vector (t : Kˣ) (mode : Mode) (c : Matching 2) : cert t (vector t mode c) = 0 := by
  have hu : (((t⁻¹ : Kˣ) : K)) * (t : K) = 1 := t.inv_val
  rcases matchingCases c with rfl | rfl
  · rw [vectorA, cert_xz]
  · rw [vectorB]
    simp only [map_add, LinearMap.map_smul, cert_xy, cert_yz, cert_H, cert_E,
      smul_eq_mul, add_zero, mul_zero]
    calc
      -(t : K) + ((t⁻¹ : Kˣ) : K) * (t : K)^2 =
          -(t : K) + ((((t⁻¹ : Kˣ) : K)) * (t : K)) * (t : K) := by rw [pow_two, mul_assoc]
      _ = 0 := by rw [hu, one_mul, neg_add_cancel]

variable [Nontrivial K] [Algebra Complex K]

theorem cert_image (t : Kˣ) :
    cert t (x*z - ((t⁻¹ : Kˣ) : K) • (x*y+y*z) +
      (((t ^ (-2 : Int)) : Kˣ) : K) • H + E) = 2 := by
  have hu : (((t⁻¹ : Kˣ) : K)) * (t : K) = 1 := t.inv_val
  have hu2 : (((t ^ (-2 : Int) : Kˣ) : K)) * (t : K)^2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    rfl
  simp [cert_xz, cert_xy, cert_yz, cert_H, cert_E, smul_eq_mul, hu, hu2]
  norm_num

end FockCounterexample.AllSizeSource.Finite

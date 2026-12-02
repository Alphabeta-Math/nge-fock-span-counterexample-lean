import Operator

namespace FockCounterexample.AllSizeSource.Finite
open FockCounterexample.AllSizeSource
open scoped Classical BigOperators
set_option maxHeartbeats 2000000

variable {K : Type*} [CommRing K]

noncomputable def ex (j : Node 2) (m : PNat) (d : Nat) : Creator 2 →₀ Nat :=
  Finsupp.single (j,m) d

noncomputable def cert (t : Kˣ) : P K 2 →ₗ[K] K :=
  ((t : K)^2) • (MvPolynomial.lcoeff K (ex 1 2 1) + MvPolynomial.lcoeff K (ex 1 1 2))
    - (t : K) • MvPolynomial.lcoeff K (ex 0 1 1 + ex 1 1 1)

theorem monomial_xz : (x*z : P K 2) = MvPolynomial.monomial (ex 0 1 1 + ex 2 1 1) 1 := by
  change (MvPolynomial.monomial (ex 0 1 1) (1 : K)) * MvPolynomial.monomial (ex 2 1 1) 1 = _
  rw [MvPolynomial.monomial_mul_monomial, one_mul]

theorem monomial_xy : (x*y : P K 2) = MvPolynomial.monomial (ex 0 1 1 + ex 1 1 1) 1 := by
  change (MvPolynomial.monomial (ex 0 1 1) (1 : K)) * MvPolynomial.monomial (ex 1 1 1) 1 = _
  rw [MvPolynomial.monomial_mul_monomial, one_mul]

theorem monomial_yz : (y*z : P K 2) = MvPolynomial.monomial (ex 1 1 1 + ex 2 1 1) 1 := by
  change (MvPolynomial.monomial (ex 1 1 1) (1 : K)) * MvPolynomial.monomial (ex 2 1 1) 1 = _
  rw [MvPolynomial.monomial_mul_monomial, one_mul]

theorem monomial_H : (H : P K 2) = MvPolynomial.monomial (ex 1 2 1) 1 := rfl

theorem monomial_yy : (y^2 : P K 2) = MvPolynomial.monomial (ex 1 1 2) 1 := by
  exact MvPolynomial.X_pow_eq_monomial

theorem cert_monomial (t : Kˣ) (d : Creator 2 →₀ Nat) :
    cert t (MvPolynomial.monomial d 1) =
      (t : K)^2 * ((if d = ex 1 2 1 then 1 else 0) + (if d = ex 1 1 2 then 1 else 0)) -
        (t : K) * (if d = ex 0 1 1 + ex 1 1 1 then 1 else 0) := by
  simp [cert, MvPolynomial.coeff_monomial, mul_add]

-- All other creation exponents are zero. A differing coordinate witnesses
-- each required inequality of finitely supported exponents.
private theorem exp_xz_H : ex 0 1 1 + ex 2 1 1 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0,1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh
private theorem exp_xz_yy : ex 0 1 1 + ex 2 1 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_xz_xy : ex 0 1 1 + ex 2 1 1 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (2, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_xy_H : ex 0 1 1 + ex 1 1 1 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_xy_yy : ex 0 1 1 + ex 1 1 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_yz_H : ex 1 1 1 + ex 2 1 1 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (2, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_yz_yy : ex 1 1 1 + ex 2 1 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (2, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_yz_xy : ex 1 1 1 + ex 2 1 1 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_H_yy : ex 1 2 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (1, 2)) h
  simp [ex, Prod.mk.injEq] at hh

private theorem exp_H_xy : ex 1 2 1 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (1, 2)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_yy_H : ex 1 1 2 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (1, 2)) h
  simp [ex, Prod.mk.injEq] at hh

private theorem exp_yy_xy : ex 1 1 2 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

theorem cert_xz (t : Kˣ) : cert t (x*z) = 0 := by
  rw [monomial_xz, cert_monomial]
  simp only [ite_eq_right exp_xz_H, ite_eq_right exp_xz_yy, ite_eq_right exp_xz_xy]
  simp

theorem cert_xy (t : Kˣ) : cert t (x*y) = -(t : K) := by
  rw [monomial_xy, cert_monomial]
  simp only [ite_eq_right exp_xy_H, ite_eq_right exp_xy_yy]
  simp

theorem cert_yz (t : Kˣ) : cert t (y*z) = 0 := by
  rw [monomial_yz, cert_monomial]
  simp only [ite_eq_right exp_yz_H, ite_eq_right exp_yz_yy, ite_eq_right exp_yz_xy]
  simp

theorem cert_H (t : Kˣ) : cert t (H) = (t : K)^2 := by
  rw [monomial_H, cert_monomial]
  simp only [ite_eq_right exp_H_yy, ite_eq_right exp_H_xy]
  simp

theorem cert_yy (t : Kˣ) : cert t (y^2) = (t : K)^2 := by
  rw [monomial_yy, cert_monomial]
  simp only [ite_eq_right exp_yy_H, ite_eq_right exp_yy_xy]
  simp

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

theorem cert_sigma (t : Kˣ) : cert t (sigma (n := 2) t 1 (x*z)) = 2 := by
  have hu : (((t⁻¹ : Kˣ) : K)) * (t : K) = 1 := t.inv_val
  have hu2 : (((t ^ (-2 : Int) : Kˣ) : K)) * (t : K)^2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    norm_num
  rw [sigma_xz]
  simp only [map_add, map_sub, LinearMap.map_smul, cert_xz, cert_xy, cert_yz, cert_H,
    cert_yy, sub_self, smul_eq_mul, add_zero, zero_add, mul_neg, hu, hu2,
    sub_neg_eq_add, one_add_one_eq_two]

-- The coefficient functional vanishes on the entire span. Compatibility
-- applies to the actual iterated-subtype element with underlying polynomial xz.
theorem uniformRefutation (t A : Kˣ) (mode : Mode) :
    ¬ FullInheritedTLClaim K t A mode := by
  intro hclaim
  obtain ⟨U, _, _, _, compatible⟩ := hclaim 2 (by decide)
  have spanKer : Submodule.span K (Set.range (vector (n := 2) t mode)) ≤ LinearMap.ker (cert t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    exact cert_vector t mode c
  have hdegree : x*z ∈ F K 2 := by
    have hv := (sourceFockIdentities t mode 2 (by decide)).2.2.2.1 cA
    rwa [vectorA] at hv
  let f : F K 2 := ⟨x*z, hdegree⟩
  have hspan : f ∈ W 2 t mode := by
    change x*z ∈ Submodule.span K (Set.range (vector (n := 2) t mode))
    rw [← vectorA t mode]
    exact Submodule.subset_span ⟨cA, rfl⟩
  let w : W 2 t mode := ⟨f, hspan⟩
  let out : W 2 t mode :=
    (show Module.End K (W 2 t mode) from (A : K) • U 1 + ((A⁻¹ : Kˣ) : K) • LinearMap.id) w
  have eqOut : sigma (n := 2) t 1 (x*z) = (out.val.val : P K 2) := compatible 1 w
  have hout : (out.val.val : P K 2) ∈ Submodule.span K (Set.range (vector (n := 2) t mode)) :=
    out.property
  have hval : cert t (out.val.val : P K 2) = 0 := spanKer hout
  have twoZero : (2 : K) = 0 := (cert_sigma t).symm.trans ((congrArg (cert t) eqOut).trans hval)
  have half : (2 : K) * algebraMap Complex K ((2 : Complex)⁻¹) = 1 := by
    rw [← map_ofNat (algebraMap Complex K), ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  rw [twoZero, zero_mul] at half
  exact zero_ne_one half

end FockCounterexample.AllSizeSource.Finite

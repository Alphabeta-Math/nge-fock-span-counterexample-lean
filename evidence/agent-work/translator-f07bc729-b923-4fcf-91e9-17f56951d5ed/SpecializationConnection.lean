import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.LinearAlgebra.TensorProduct.Tower

abbrev LaurentCoeffs := LaurentPolynomial Complex

def SpecializationStatement {I : Type}
    (W₂ : Submodule LaurentCoeffs (MvPolynomial I LaurentCoeffs))
    (sigma : MvPolynomial I LaurentCoeffs →ₗ[LaurentCoeffs] MvPolynomial I LaurentCoeffs) : Prop :=
  let R := LaurentPolynomial Complex
  let Fock := MvPolynomial I R
  ∀ (a : Complex) (ha : a ≠ 0),
    let evalAt : R →+* Complex := LaurentPolynomial.eval₂ (RingHom.id Complex) (Units.mk0 a ha)
    letI : Algebra R Complex := RingHom.toAlgebra evalAt
    let specialize : Fock →+* MvPolynomial I Complex := MvPolynomial.map evalAt
    let coords := AlgEquiv.toLinearEquiv (MvPolynomial.algebraTensorAlgEquiv (σ := I) R Complex)
    let sigmaAt := LinearMap.comp coords.toLinearMap
      (LinearMap.comp (LinearMap.baseChange Complex sigma) coords.symm.toLinearMap)
    let WAt := Submodule.span Complex (Set.image (fun f : Fock => specialize f) (W₂ : Set Fock))
    ¬ (∀ f ∈ WAt, sigmaAt f ∈ WAt)

private theorem mapCertificate {I : Type} (a : Complex) (ha : a ≠ 0)
    (m n : I →₀ Nat) (f : MvPolynomial I LaurentCoeffs) :
    let evalAt := LaurentPolynomial.eval₂ (RingHom.id Complex) (Units.mk0 a ha)
    (MvPolynomial.lcoeff Complex m - a • MvPolynomial.lcoeff Complex n)
        (MvPolynomial.map evalAt f) =
      evalAt ((MvPolynomial.lcoeff LaurentCoeffs m -
        LaurentPolynomial.T (R := Complex) 1 • MvPolynomial.lcoeff LaurentCoeffs n) f) := by
  let evalAt := LaurentPolynomial.eval₂ (RingHom.id Complex) (Units.mk0 a ha)
  have hT : evalAt (LaurentPolynomial.T (R := Complex) 1) = a := by
    simpa only [Nat.cast_one, pow_one, Units.val_mk0] using
      LaurentPolynomial.eval₂_T_n (RingHom.id Complex) (Units.mk0 a ha) 1
  change (MvPolynomial.map evalAt f).coeff m -
      a * (MvPolynomial.map evalAt f).coeff n =
    evalAt (f.coeff m - LaurentPolynomial.T (R := Complex) 1 * f.coeff n)
  simp only [MvPolynomial.coeff_map, map_sub, map_mul, hT]

theorem specializeNoninvariance {I : Type}
    (W₂ : Submodule LaurentCoeffs (MvPolynomial I LaurentCoeffs))
    (sigma : MvPolynomial I LaurentCoeffs →ₗ[LaurentCoeffs] MvPolynomial I LaurentCoeffs)
    (v : MvPolynomial I LaurentCoeffs) (m n : I →₀ Nat)
    (hv : v ∈ W₂)
    (hker : W₂ ≤ LinearMap.ker (MvPolynomial.lcoeff LaurentCoeffs m -
      LaurentPolynomial.T (R := Complex) 1 • MvPolynomial.lcoeff LaurentCoeffs n))
    (hvalue : (MvPolynomial.lcoeff LaurentCoeffs m -
      LaurentPolynomial.T (R := Complex) 1 • MvPolynomial.lcoeff LaurentCoeffs n) (sigma v) = 2) :
    SpecializationStatement W₂ sigma := by
  intro a ha
  let evalAt := LaurentPolynomial.eval₂ (RingHom.id Complex) (Units.mk0 a ha)
  letI : Algebra LaurentCoeffs Complex := RingHom.toAlgebra evalAt
  let specialize : MvPolynomial I LaurentCoeffs →+* MvPolynomial I Complex :=
    MvPolynomial.map evalAt
  let coords := MvPolynomial.algebraTensorAlgEquiv (σ := I) LaurentCoeffs Complex
  let WAt := Submodule.span Complex (Set.image (fun f => specialize f)
    (W₂ : Set (MvPolynomial I LaurentCoeffs)))
  let sigmaAt := LinearMap.comp coords.toLinearEquiv.toLinearMap
    (LinearMap.comp (LinearMap.baseChange Complex sigma) coords.toLinearEquiv.symm.toLinearMap)
  let LAt := MvPolynomial.lcoeff Complex m - a • MvPolynomial.lcoeff Complex n
  have mapImage : sigmaAt (specialize v) = specialize (sigma v) := by
    change coords (sigma.baseChange Complex (coords.symm
      (MvPolynomial.map (algebraMap LaurentCoeffs Complex) v))) =
      MvPolynomial.map (algebraMap LaurentCoeffs Complex) (sigma v)
    rw [MvPolynomial.algebraTensorAlgEquiv_symm_map, LinearMap.baseChange_tmul,
      MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  have hkerAt : WAt ≤ LinearMap.ker LAt := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    have hf₀ := LinearMap.mem_ker.mp (hker hf)
    apply LinearMap.mem_ker.mpr
    rw [show LAt (specialize f) = _ from mapCertificate a ha m n f, hf₀, map_zero]
  have hvalAt : LAt (specialize (sigma v)) = 2 := by
    rw [show LAt (specialize (sigma v)) = _ from mapCertificate a ha m n (sigma v),
      hvalue, map_ofNat]
  change ¬ (∀ f ∈ WAt, sigmaAt f ∈ WAt)
  intro h
  have hmem : specialize v ∈ WAt := Submodule.subset_span ⟨v, hv, rfl⟩
  have hout := h (specialize v) hmem
  rw [mapImage] at hout
  have hzero := LinearMap.mem_ker.mp (hkerAt hout)
  rw [hvalAt] at hzero
  exact two_ne_zero hzero

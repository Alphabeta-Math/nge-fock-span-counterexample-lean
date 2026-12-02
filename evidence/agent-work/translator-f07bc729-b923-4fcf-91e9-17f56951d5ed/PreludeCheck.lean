import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.LinearAlgebra.TensorProduct.Tower

#check _root_.RingHom.toAlgebra
#check _root_.LinearMap.baseChange
#check _root_.MvPolynomial.algebraTensorAlgEquiv
#check _root_.MvPolynomial.algebraTensorAlgEquiv_symm_map
#check _root_.Submodule.map_mem_map
#check _root_.AlgEquiv.toLinearEquiv
#check _root_.LinearEquiv.toLinearMap
#check _root_.LaurentPolynomial.eval₂_T_n

private def specializationType {I : Type}
    (W : Submodule (LaurentPolynomial Complex) (MvPolynomial I (LaurentPolynomial Complex)))
    (sigma : MvPolynomial I (LaurentPolynomial Complex) →ₗ[LaurentPolynomial Complex]
      MvPolynomial I (LaurentPolynomial Complex)) : Prop :=
  let R := LaurentPolynomial Complex
  let Fock := MvPolynomial I R
  ∀ (a : Complex) (ha : a ≠ 0),
    let evalAt : R →+* Complex := LaurentPolynomial.eval₂ (RingHom.id Complex) (Units.mk0 a ha)
    letI : Algebra R Complex := RingHom.toAlgebra evalAt
    let specialize : Fock →+* MvPolynomial I Complex := MvPolynomial.map evalAt
    let coords := AlgEquiv.toLinearEquiv (MvPolynomial.algebraTensorAlgEquiv (σ := I) R Complex)
    let sigmaAt := LinearMap.comp coords.toLinearMap
      (LinearMap.comp (LinearMap.baseChange Complex sigma) coords.symm.toLinearMap)
    let WAt := Submodule.span Complex (Set.image (fun f : Fock => specialize f) (W : Set Fock))
    ¬ Submodule.map sigmaAt WAt ≤ WAt

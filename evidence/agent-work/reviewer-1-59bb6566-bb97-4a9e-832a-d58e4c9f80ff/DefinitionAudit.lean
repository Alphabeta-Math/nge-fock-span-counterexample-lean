import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.MvPolynomial

example (k : Int) :
    CreationPolynomialFockRealization.1 k = LaurentPolynomial.T k := rfl

example (a : Fin 3 × PNat) :
    CreationPolynomialFockRealization.2.2.1 3 a = MvPolynomial.X a := rfl

example : CreationPolynomialFockRealization.2.1 3 = 1 := rfl

open scoped TensorProduct

example {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {I : Type} (op : MvPolynomial I R →ₗ[R] MvPolynomial I R)
    (f : MvPolynomial I R) :
    let coords := (MvPolynomial.algebraTensorAlgEquiv (σ := I) R S).toLinearEquiv
    let opAt := coords.toLinearMap.comp
      ((op.baseChange S).comp coords.symm.toLinearMap)
    opAt (MvPolynomial.map (algebraMap R S) f) =
      MvPolynomial.map (algebraMap R S) (op f) := by
  dsimp
  have coordsAtOne (p : MvPolynomial I R) :
      MvPolynomial.algebraTensorAlgEquiv R S (1 ⊗ₜ[R] p) =
        MvPolynomial.map (algebraMap R S) p := by
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  rw [← coordsAtOne f, ← coordsAtOne (op f)]
  simp only [AlgEquiv.symm_apply_apply, LinearMap.baseChange_tmul]

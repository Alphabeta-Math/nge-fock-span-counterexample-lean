-- Adapted from the checked ScalarExtensionConnection.lean translation
-- artifact. Intertwining uses linearity and coefficient mapping.
private lemma fullObstruction_extend_apply {I R K : Type*}
    [CommSemiring R] [CommSemiring K] (toK : R →+* K)
    (op : Module.End R (MvPolynomial I R)) (f : MvPolynomial I R) :
    (Module.Basis.constr (MvPolynomial.basisMonomials I K) K
      (fun a => MvPolynomial.map toK (op (MvPolynomial.monomial a 1))))
      (MvPolynomial.map toK f) = MvPolynomial.map toK (op f) := by
  have mapScalar (r : R) (g : MvPolynomial I R) :
      MvPolynomial.map toK (r • g) = toK r • MvPolynomial.map toK g := by
    simp [MvPolynomial.smul_eq_C_mul]
  have onBasis (a : I →₀ Nat) :
      (Module.Basis.constr (MvPolynomial.basisMonomials I K) K
        (fun b => MvPolynomial.map toK (op (MvPolynomial.monomial b 1))))
        (MvPolynomial.monomial a 1) =
          MvPolynomial.map toK (op (MvPolynomial.monomial a 1)) :=
    Module.Basis.constr_basis (MvPolynomial.basisMonomials I K) K
      (fun b => MvPolynomial.map toK (op (MvPolynomial.monomial b 1))) a
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial a r =>
    have asScalar : (MvPolynomial.monomial a r : MvPolynomial I R) =
        r • MvPolynomial.monomial a 1 := by
      simp [MvPolynomial.smul_monomial]
    simp only [asScalar, mapScalar, map_smul, MvPolynomial.map_monomial, map_one, onBasis]

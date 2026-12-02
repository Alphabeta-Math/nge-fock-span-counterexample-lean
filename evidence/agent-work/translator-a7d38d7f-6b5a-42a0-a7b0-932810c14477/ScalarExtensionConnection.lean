import Mathlib.RingTheory.MvPolynomial.Basic

private lemma mapPolynomial_smul {I R K : Type*}
    [CommSemiring R] [CommSemiring K] (toK : R →+* K)
    (r : R) (f : MvPolynomial I R) :
    MvPolynomial.map toK (r • f) = toK r • MvPolynomial.map toK f := by
  simp [MvPolynomial.smul_eq_C_mul]

private noncomputable def extendOperator {I R K : Type*}
    [CommSemiring R] [CommSemiring K] (toK : R →+* K)
    (op : Module.End R (MvPolynomial I R)) : Module.End K (MvPolynomial I K) :=
  Module.Basis.constr (MvPolynomial.basisMonomials I K) K
    (fun a => MvPolynomial.map toK (op (MvPolynomial.monomial a 1)))

private lemma extendOperator_onMonomial {I R K : Type*}
    [CommSemiring R] [CommSemiring K] (toK : R →+* K)
    (op : Module.End R (MvPolynomial I R)) (a : I →₀ Nat) :
    extendOperator toK op (MvPolynomial.monomial a 1) =
      MvPolynomial.map toK (op (MvPolynomial.monomial a 1)) :=
  Module.Basis.constr_basis (MvPolynomial.basisMonomials I K) K
    (fun b => MvPolynomial.map toK (op (MvPolynomial.monomial b 1))) a

private lemma extendOperator_onMappedPolynomial {I R K : Type*}
    [CommSemiring R] [CommSemiring K] (toK : R →+* K)
    (op : Module.End R (MvPolynomial I R)) (f : MvPolynomial I R) :
    extendOperator toK op (MvPolynomial.map toK f) = MvPolynomial.map toK (op f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial a r =>
    have hr : (MvPolynomial.monomial a r : MvPolynomial I R) =
        r • MvPolynomial.monomial a 1 := by
      simp [MvPolynomial.smul_monomial]
    simp only [hr, mapPolynomial_smul, map_smul, MvPolynomial.map_monomial,
      map_one, extendOperator_onMonomial]

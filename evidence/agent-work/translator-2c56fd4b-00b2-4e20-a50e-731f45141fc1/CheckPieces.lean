import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

private abbrev I (r : Nat) := Fin r × PNat

private theorem independentMonomials (R : Type) [CommRing R] :
    let x := MvPolynomial.X (R := R) ((0, 1) : I 3)
    let y := MvPolynomial.X (R := R) ((1, 1) : I 3)
    let z := MvPolynomial.X (R := R) ((2, 1) : I 3)
    let H := MvPolynomial.X (R := R) ((1, 2) : I 3)
    LinearIndependent R (![x * z, x * y, y * z, H, y ^ 2] :
      Fin 5 → MvPolynomial (I 3) R) := by
  let a : I 3 := (0, 1)
  let b : I 3 := (1, 1)
  let c : I 3 := (2, 1)
  let h : I 3 := (1, 2)
  let d : Fin 5 → I 3 →₀ Nat :=
    ![Finsupp.single a 1 + Finsupp.single c 1, Finsupp.single a 1 + Finsupp.single b 1,
      Finsupp.single b 1 + Finsupp.single c 1, Finsupp.single h 1, Finsupp.single b 2]
  let signature (e : I 3 →₀ Nat) := (e a, e b, e c)
  let codes : Fin 5 → Nat × Nat × Nat :=
    ![(1, 0, 1), (1, 1, 0), (0, 1, 1), (0, 0, 0), (0, 2, 0)]
  have hcodes : ∀ i, signature (d i) = codes i := by
    intro i
    fin_cases i <;> simp [d, signature, codes, Finsupp.single_apply, a, b, c, h] <;> decide
  have codesInjective : Function.Injective codes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | simp [codes] at hij
  have hd : Function.Injective d := fun {i j} hij =>
    codesInjective ((hcodes i).symm.trans ((congrArg signature hij).trans (hcodes j)))
  have hb := (MvPolynomial.basisMonomials (I 3) R).linearIndependent.comp d hd
  dsimp only at ⊢
  convert hb using 1
  funext i
  fin_cases i <;> simp [Function.comp_apply, d, MvPolynomial.monomial_add_single,
    ← MvPolynomial.X_pow_eq_monomial, a, b, c, h]

private theorem independentSchur (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (f : Fin 5 → M) (hf : LinearIndependent R f) :
    LinearIndependent R (![f 0, f 1, f 2, f 3, f 4 - f 3] : Fin 5 → M) := by
  have h := hf.update 4 (f 4 - f 3) (by
    refine ⟨1, Submonoid.one_mem _, Finsupp.single 4 1 - Finsupp.single 3 1, ?_, ?_⟩
    · simp
    · simp [Finsupp.linearCombination_single])
  convert h using 1
  funext i
  fin_cases i <;> simp [Function.update]

private theorem finiteDegreeTwo (R : Type) [CommRing R] :
    let F := MvPolynomial (I 3) R
    let x : F := MvPolynomial.X (0, 1)
    let y : F := MvPolynomial.X (1, 1)
    let z : F := MvPolynomial.X (2, 1)
    let H : F := MvPolynomial.X (1, 2)
    let degreeTwo := MvPolynomial.weightedHomogeneousSubmodule R (fun a : I 3 => a.2.val) 2
    (∀ i : Fin 5, (![x * z, x * y, y * z, H, y ^ 2] : Fin 5 → F) i ∈ degreeTwo) ∧
    (∀ i : Fin 5, (![x * z, x * y, y * z, H, y ^ 2 - H] : Fin 5 → F) i ∈ degreeTwo) := by
  let w (a : I 3) := a.2.val
  let p (a : I 3) := MvPolynomial.X (R := R) a
  have hp (a : I 3) : MvPolynomial.IsWeightedHomogeneous w (p a) (w a) :=
    MvPolynomial.isWeightedHomogeneous_X R w a
  have hxz := (hp (0, 1)).mul (hp (2, 1))
  have hxy := (hp (0, 1)).mul (hp (1, 1))
  have hyz := (hp (1, 1)).mul (hp (2, 1))
  have hH := hp (1, 2)
  have hyy := (hp (1, 1)).pow 2
  have hE := hyy.sub hH
  dsimp only
  constructor <;> intro i <;> fin_cases i
  all_goals first | exact hxz | exact hxy | exact hyz | exact hH | exact hyy | exact hE

#print axioms independentMonomials
#print axioms independentSchur
#print axioms finiteDegreeTwo

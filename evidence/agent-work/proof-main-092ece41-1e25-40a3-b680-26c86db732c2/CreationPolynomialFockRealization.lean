import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 2000000

/-
Nge, arXiv:2302.09354v2, §3.4, printed pp. 83–84 identifies the Fock space
with polynomials in the commuting complete creators on the vacuum. Here
`(i,k) : Fin r × PNat` denotes the source node `i+1` and creation degree
`k`. The vacuum is 1, each creator is X, and evaluation at X is the
identity. The weight of X(i,k) is k, as in the grading on printed p. 84.

The reviewed English v2 manuscript uses the polynomial subalgebra on
x, y, z, H before its coefficient certificate. The reviewed Lean value
implements the same monomial argument directly in the full polynomial
ring. The five exponent vectors have distinct restrictions to x, y, z,
so they give five distinct elements of the monomial basis. The Schur
change replaces y² by y² − H. The pivot coefficient and the scalar in
LinearIndependent.update are both 1, satisfying both non-zero-divisor
conditions over the Laurent coefficient ring. This establishes
independence and weighted-degree membership for the two selected
families inside the full degree-two submodule.

The grading discrepancy on Nge's printed p. 90 concerns the matching
prescription. Its displayed θ(t) φ(t²) t^(−ℓ) gives coefficient 1 on
y² − H in the repeated-middle configuration, and the simplified
worked exponents give coefficient t. Both use the same creation
realization and the same Schur basis change proved here.
-/

noncomputable def CreationPolynomialFockRealization : (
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
) :=
(by
  let R := LaurentPolynomial Complex
  let I := fun r : Nat => Fin r × PNat
  let F := fun r : Nat => MvPolynomial (I r) R
  let tPower : Int → R := LaurentPolynomial.T
  let vacuum (r : Nat) : F r := 1
  let create (r : Nat) (a : I r) : F r := MvPolynomial.X a
  let degree (r m : Nat) : Submodule R (F r) :=
    MvPolynomial.weightedHomogeneousSubmodule R (fun a : I r => a.2.val) m
  let x := create 3 (0, 1)
  let y := create 3 (1, 1)
  let z := create 3 (2, 1)
  let H := create 3 (1, 2)
  let v := vacuum 3
  let monomials : Fin 5 → F 3 := ![x * z * v, x * y * v, y * z * v, H * v, y ^ 2 * v]
  let schur : Fin 5 → F 3 := ![x * z * v, x * y * v, y * z * v, H * v, (y ^ 2 - H) * v]
  have independentMonomials (R : Type) [CommRing R] :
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

  have independentSchur (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
      (f : Fin 5 → M) (hf : LinearIndependent R f) :
      LinearIndependent R (![f 0, f 1, f 2, f 3, f 4 - f 3] : Fin 5 → M) := by
    have h := hf.update 4 (f 4 - f 3) (by
      refine ⟨1, Submonoid.one_mem _, Finsupp.single 4 1 - Finsupp.single 3 1, ?_, ?_⟩
      · simp
      · simp [Finsupp.linearCombination_single])
    convert h using 1
    funext i
    fin_cases i <;> simp [Function.update]

  have finiteDegreeTwo (R : Type) [CommRing R] :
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
  refine ⟨tPower, vacuum, create, monomials, schur, degree, (fun _ => rfl), ?_,
    (fun _ a b => mul_comm (create _ a) (create _ b)), (fun _ _ => rfl),
    ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · show ∀ r : Nat, Function.Bijective
      (fun f : F r => MvPolynomial.aeval (create r) f * vacuum r)
    intro r
    change Function.Bijective
      (fun f : F r => MvPolynomial.aeval (MvPolynomial.X : I r → F r) f * 1)
    simp only [MvPolynomial.aeval_X_left_apply, mul_one]
    exact ⟨fun _ _ h => h, fun f => ⟨f, rfl⟩⟩
  · show ∀ i : Fin 5, monomials i ∈ degree 3 2 ∧ schur i ∈ degree 3 2
    intro i
    have h := finiteDegreeTwo R
    simpa only [monomials, schur, x, y, z, H, v, vacuum, mul_one] using
      And.intro (h.1 i) (h.2 i)
  · show LinearIndependent R monomials
    simpa only [monomials, x, y, z, H, v, vacuum, mul_one] using independentMonomials R
  · show LinearIndependent R schur
    have h := independentSchur R (F 3) monomials (by
      simpa only [monomials, x, y, z, H, v, vacuum, mul_one] using independentMonomials R)
    convert h using 1
    funext i
    fin_cases i <;> simp [monomials, schur, v, vacuum])

#print axioms CreationPolynomialFockRealization

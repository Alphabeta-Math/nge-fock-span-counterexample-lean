import Mathlib.FieldTheory.RatFunc.Basic
import FockCounterexample.CreationPolynomialFockRealization
import FockCounterexample.TwoBoxCreationSchurIdentity

set_option maxHeartbeats 2000000

theorem CreationPolynomialIndependence : (
let Creator := Fin 3 × PNat
let index : Fin 4 → Creator := ![(0, 1), (1, 1), (2, 1), (1, 2)]
let independence := fun (R : Type) [CommRing R]
    (create : Creator → MvPolynomial Creator R) =>
  let Fock := MvPolynomial Creator R
  let x := create (index 0)
  let y := create (index 1)
  let z := create (index 2)
  let H := create (index 3)
  let complete : PowerSeries Fock :=
    PowerSeries.mk (fun n => if h : 0 < n then create (1, ⟨n, h⟩) else 1)
  let E := PowerSeries.coeff 2 (PowerSeries.invOfUnit complete 1)
  let realization : Fock →ₐ[R] Fock := MvPolynomial.aeval create
  Function.Injective (MvPolynomial.aeval (R := R) (fun i : Fin 4 => create (index i))) ∧
  Function.Injective realization ∧
  LinearIndependent R (fun d : Creator →₀ Nat => realization (MvPolynomial.monomial d 1)) ∧
  LinearIndependent R (![x * z, x * y, y * z, H, y ^ 2] : Fin 5 → Fock) ∧
  LinearIndependent R (![x * z, x * y, y * z, H, E] : Fin 5 → Fock)
independence (LaurentPolynomial Complex) (CreationPolynomialFockRealization.2.2.1 3) ∧
independence (RatFunc Complex) MvPolynomial.X
) :=
(by
  -- Reviewed manuscript v2, §5, before Theorem 3 (commit 4882b9d5e88b8b0519c04c335a906f7393f210a6),
  -- uses Nge's creation-polynomial realization (arXiv:2302.09354v2, §3.4,
  -- printed pp. 83–84). The full exponent basis
  -- retains every positive creation degree at each node. The four-variable
  -- subalgebra uses just the four distinct labels of manuscript equation (3).
  intro Creator index independence
  have index_injective : Function.Injective index := by
    intro i j hij
    have heq := congrArg (fun a : Creator => (a.1.val, a.2.val)) hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | simp [index] at heq

  -- Rename inserts the four generators. Evaluation at all the full-ring
  -- generators is the identity, so it carries the entire monomial basis.
  have full_basis (R : Type) [CommRing R] :
      Function.Injective (MvPolynomial.aeval (R := R)
        (fun i : Fin 4 => MvPolynomial.X (R := R) (index i))) ∧
      Function.Injective (MvPolynomial.aeval (R := R)
        (MvPolynomial.X : Creator → MvPolynomial Creator R)) ∧
      LinearIndependent R (fun d : Creator →₀ Nat =>
        MvPolynomial.aeval (R := R) (MvPolynomial.X (R := R)) (MvPolynomial.monomial d 1)) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [MvPolynomial.rename_eq_aeval, Function.comp_def] using
        (MvPolynomial.rename_injective (R := R) index index_injective)
    · intro f g h
      simpa only [MvPolynomial.aeval_X_left_apply] using h
    · simpa only [MvPolynomial.aeval_X_left_apply, MvPolynomial.coe_basisMonomials] using
        (MvPolynomial.basisMonomials Creator R).linearIndependent

  constructor
  · -- Use the registered Laurent realization, whose vacuum is 1 and creators
    -- are X. Its two independence projections are the two finite families in §5.
    let R := LaurentPolynomial Complex
    let Fock := MvPolynomial Creator R
    let x : Fock := MvPolynomial.X (0, 1)
    let y : Fock := MvPolynomial.X (1, 1)
    let z : Fock := MvPolynomial.X (2, 1)
    let H : Fock := MvPolynomial.X (1, 2)
    have hb := full_basis R
    have hp := CreationPolynomialFockRealization.2.2.2.2.2.property.2.2.2.2.2.2
    dsimp only [independence]
    refine ⟨hb.1, hb.2.1, hb.2.2, ?_, ?_⟩
    · change LinearIndependent R (![x * z, x * y, y * z, H, y ^ 2] : Fin 5 → Fock)
      have hm := hp.1
      change LinearIndependent R
        (![x * z * 1, x * y * 1, y * z * 1, H * 1, y ^ 2 * 1] : Fin 5 → Fock) at hm
      simpa only [mul_one] using hm
    · let A : PowerSeries Fock := PowerSeries.mk
        (fun n => if h : 0 < n then MvPolynomial.X (1, ⟨n, h⟩) else 1)
      change LinearIndependent R
        (![x * z, x * y, y * z, H, PowerSeries.coeff 2 (PowerSeries.invOfUnit A 1)] :
          Fin 5 → Fock)
      -- The displayed grading on Nge's printed p. 90 gives weight 1 on E,
      -- while the worked exponents give t. Both multiply the same Schur vector.
      have he : PowerSeries.coeff 2 (PowerSeries.invOfUnit A 1) = y ^ 2 - H :=
        TwoBoxCreationSchurIdentity
      rw [he]
      have hs := hp.2
      change LinearIndependent R
        (![x * z * 1, x * y * 1, y * z * 1, H * 1, (y ^ 2 - H) * 1] : Fin 5 → Fock) at hs
      simpa only [mul_one] using hs
  · -- The registered finite projections and Schur identity are Laurent-specific.
    -- For C(t), restrict the same full exponent basis and repeat the same
    -- unit-pivot change and degree-one/two inverse-series comparison locally.
    let R := RatFunc Complex
    let Fock := MvPolynomial Creator R
    let a : Creator := (0, 1)
    let b : Creator := (1, 1)
    let c : Creator := (2, 1)
    let h : Creator := (1, 2)
    let x : Fock := MvPolynomial.X a
    let y : Fock := MvPolynomial.X b
    let z : Fock := MvPolynomial.X c
    let H : Fock := MvPolynomial.X h
    let f : Fin 5 → Fock := ![x * z, x * y, y * z, H, y ^ 2]
    let d : Fin 5 → Creator →₀ Nat :=
      ![Finsupp.single a 1 + Finsupp.single c 1, Finsupp.single a 1 + Finsupp.single b 1,
        Finsupp.single b 1 + Finsupp.single c 1, Finsupp.single h 1, Finsupp.single b 2]
    have hd : Function.Injective d := by
      -- Restrict the exponents to x, y, z. The five triples already distinguish
      -- the monomials, including H with triple (0, 0, 0).
      let signature (e : Creator →₀ Nat) := (e a, e b, e c)
      let codes : Fin 5 → Nat × Nat × Nat :=
        ![(1, 0, 1), (1, 1, 0), (0, 1, 1), (0, 0, 0), (0, 2, 0)]
      have hcodes : ∀ i, signature (d i) = codes i := by
        intro i
        fin_cases i <;> simp [d, signature, codes, Finsupp.single_apply, a, b, c, h] <;> decide
      have hcodes_injective : Function.Injective codes := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | simp [codes] at hij
      intro i j hij
      exact hcodes_injective ((hcodes i).symm.trans ((congrArg signature hij).trans (hcodes j)))
    have hf : LinearIndependent R f := by
      have hb := (MvPolynomial.basisMonomials Creator R).linearIndependent.comp d hd
      convert hb using 1
      funext i
      fin_cases i <;> simp [f, x, y, z, H, Function.comp_apply, d, MvPolynomial.monomial_add_single,
        ← MvPolynomial.X_pow_eq_monomial]
    have hs : LinearIndependent R (![x * z, x * y, y * z, H, y ^ 2 - H] : Fin 5 → Fock) := by
      -- Both the pivot and the auxiliary scalar in update are 1, hence regular.
      have hu := hf.update 4 (f 4 - f 3) (by
        refine ⟨1, Submonoid.one_mem _, Finsupp.single 4 1 - Finsupp.single 3 1, ?_, ?_⟩
        · simp
        · simp [Finsupp.linearCombination_single])
      convert hu using 1
      funext i
      fin_cases i <;> simp [f, Function.update]
    have inverse_quadratic (S : Type) [Ring S] (u : Nat → S) (hu0 : u 0 = 1) :
        PowerSeries.coeff 2 (PowerSeries.invOfUnit (PowerSeries.mk u) 1) =
          u 1 ^ 2 - u 2 := by
      let A := PowerSeries.mk u
      let B := PowerSeries.invOfUnit A 1
      have hA : PowerSeries.constantCoeff A = ↑(1 : Sˣ) := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Units.val_one]
        exact (PowerSeries.coeff_mk 0 u).trans hu0
      have hAB : A * B = 1 := PowerSeries.mul_invOfUnit A 1 hA
      have hB0 : PowerSeries.coeff 0 B = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simpa only [B, inv_one, Units.val_one] using
          PowerSeries.constantCoeff_invOfUnit A (1 : Sˣ)
      have hdiag1 : Finset.antidiagonal (1 : Nat) = {(0, 1), (1, 0)} := by decide
      have hdiag2 : Finset.antidiagonal (2 : Nat) = {(0, 2), (1, 1), (2, 0)} := by decide
      have hOne : PowerSeries.coeff 1 (A * B) = 0 := by rw [hAB]; simp
      rw [PowerSeries.coeff_mul, hdiag1] at hOne
      have hB1 : PowerSeries.coeff 1 B = -u 1 :=
        eq_neg_of_add_eq_zero_left (by simpa [A, hu0, hB0] using hOne)
      have hTwo : PowerSeries.coeff 2 (A * B) = 0 := by rw [hAB]; simp
      rw [PowerSeries.coeff_mul, hdiag2] at hTwo
      change PowerSeries.coeff 2 B = u 1 ^ 2 - u 2
      apply eq_sub_iff_add_eq.mpr
      rw [pow_two, ← sub_eq_zero, sub_eq_add_neg, add_assoc, add_comm (u 2)]
      simpa [A, hu0, hB0, hB1] using hTwo
    let u (n : Nat) : Fock := if hn : 0 < n then MvPolynomial.X (1, ⟨n, hn⟩) else 1
    have he : PowerSeries.coeff 2 (PowerSeries.invOfUnit (PowerSeries.mk u) 1) = y ^ 2 - H := by
      have hu0 : u 0 = 1 := by simp [u]
      have hu1 : u 1 = y := rfl
      have hu2 : u 2 = H := rfl
      rw [inverse_quadratic Fock u hu0, hu1, hu2]
    have hb := full_basis R
    dsimp only [independence]
    refine ⟨hb.1, hb.2.1, hb.2.2, hf, ?_⟩
    change LinearIndependent R
      (![x * z, x * y, y * z, H, PowerSeries.coeff 2 (PowerSeries.invOfUnit
        (PowerSeries.mk u) 1)] : Fin 5 → Fock)
    rw [he]
    exact hs)

#print axioms CreationPolynomialIndependence

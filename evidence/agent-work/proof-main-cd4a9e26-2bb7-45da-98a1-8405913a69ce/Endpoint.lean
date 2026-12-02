import FockCounterexample.CreationPolynomialFockRealization
import FockCounterexample.TwoBoxCreationSchurIdentity

set_option maxHeartbeats 2000000

theorem SpecifiedDegreeTwoBraidOperator : (
let R := LaurentPolynomial Complex
let I := Fin 3 × PNat
let Fock := MvPolynomial I R
let End := Fock →ₗ[R] Fock
let tPower := CreationPolynomialFockRealization.1
let create : I → Fock := CreationPolynomialFockRealization.2.2.1 3
let degreeTwo := CreationPolynomialFockRealization.2.2.2.2.2.1 3 2
let middle : Fin 3 := 1
let complete (j : Fin 3) (m : Nat) : Fock :=
  if h : 0 < m then create (j, ⟨m, h⟩) else 1
let shift (j : Fin 3) (k : Nat) : R :=
  if j = middle then
    Finset.sum (Finset.range (k + 1)) (fun b => tPower (2 * (b : Int) - (k : Int)))
  else if k ≤ 1 then 1 else 0
let substitute (a : I) : Polynomial Fock :=
  Finset.sum (Finset.range (a.2.val + 1)) (fun k =>
    Polynomial.C (shift a.1 k • complete a.1 (a.2.val - k)) * Polynomial.X ^ k)
let q (k : Nat) : End :=
  ((Polynomial.lcoeff Fock k).restrictScalars R).comp (MvPolynomial.aeval substitute).toLinearMap
let qAlt : End := (q 1).comp (q 1) - q 2
let y := create (middle, 1)
let H := create (middle, 2)
let E := PowerSeries.coeff 2 (PowerSeries.invOfUnit (PowerSeries.mk (complete middle)) 1)
let rows : Fin 4 → List Nat := ![[], [1], [2], [1, 1]]
let d (s : Fin 4) : Int :=
  let parts := rows s
  let r := (parts.zipIdx.filter (fun row => decide (row.2 < row.1))).length
  let horizontal := ((parts.take r).map (fun n => n - r)).sum
  let vertical := (parts.drop r).sum
  (horizontal : Int) - (vertical : Int) + (r : Int)
let transpose : Equiv.Perm (Fin 4) := Equiv.swap 2 3
let pSchur : Fin 4 → Fock := ![1, y, H, y ^ 2 - H]
let qSchur : Fin 4 → End := ![LinearMap.id, q 1, q 2, qAlt]
let sigma : End :=
  Finset.sum (Finset.univ : Finset (Fin 4)) (fun s =>
    (((-1 : R) ^ (Int.natAbs (d s))) * tPower (-d s)) •
      (LinearMap.mulLeft R (pSchur s)).comp (qSchur (transpose s)))
d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 2 ∧ d 3 = 0 ∧
  ∀ f : degreeTwo,
    sigma f.val = f.val - tPower (-1) • (y * q 1 f.val) +
      tPower (-2) • (H * qAlt f.val) + E * q 2 f.val
) :=
(by
  intro R I Fock End tPower create degreeTwo middle complete shift substitute q qAlt y H E
    rows d transpose pSchur qSchur sigma
  -- Nge §3.3, printed p. 82. In type A₃ both nodes other than
  -- the middle one are adjacent. Keep the positive adjacent coefficient.
  -- The printed fraction (t⁻ʳ - tʳ)/(t⁻¹ - t) gives 1 at r=1.
  -- Its displayed Laurent sum gives t⁻¹+t and defines the shift here.
  have laurentPower (k : Int) : tPower k = LaurentPolynomial.T k :=
    CreationPolynomialFockRealization.2.2.2.2.2.2.1 k
  have t0 : tPower 0 = 1 := (laurentPower 0).trans LaurentPolynomial.T_zero
  have shiftZero (j : Fin 3) : shift j 0 = 1 := by
    by_cases hj : j = middle
    · simp [shift, hj, Finset.sum_range_succ, t0]
    · simp [shift, hj]
  have adjacentShift (j : Fin 3) (hj : j ≠ middle) (k : Nat) :
      shift j k = if k ≤ 1 then 1 else 0 := by
    simp only [shift, ite_eq_right hj]
  have sameShift (k : Nat) :
      shift middle k =
        Finset.sum (Finset.range (k + 1))
          (fun b => LaurentPolynomial.T (2 * (b : Int) - (k : Int))) := by
    simp only [shift, ite_eq_left rfl, laurentPower]
  have createX (a : I) : create a = MvPolynomial.X a := rfl
  let Q : Fock →ₐ[R] Polynomial Fock := MvPolynomial.aeval substitute
  have qCoeff (k : Nat) (f : Fock) : q k f = (Q f).coeff k := rfl
  let term (a : I) (k : Nat) : Fock := shift a.1 k • complete a.1 (a.2.val - k)
  have coeffSubstitute (a : I) (k : Nat) :
      (substitute a).coeff k = if k ≤ a.2.val then term a k else 0 := by
    let indices := Finset.range (a.2.val + 1)
    change (∑ i ∈ indices, Polynomial.C (term a i) * Polynomial.X ^ i).coeff k = _
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow, eq_comm (a := k)]
    rw [Finset.sum_ite_eq']
    simp only [indices, Finset.mem_range, Nat.lt_succ_iff]
  -- Use an auxiliary polynomial variable to encode the complete
  -- annihilators on the free creation space of §3.4, printed pp. 83–84.
  -- Multiplicativity followed by coefficient convolution recovers the
  -- source straightening rule, with negative degrees omitted by the bounds.
  have recurrence (k : Nat) (a : I) (f : Fock) :
      q k (create a * f) =
        ∑ i ∈ Finset.range (min k a.2.val + 1), term a i * q (k - i) f := by
    rw [qCoeff, map_mul, createX, MvPolynomial.aeval_X, Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (substitute a).coeff i * (Q f).coeff j)]
    let small := Finset.range (min k a.2.val + 1)
    let large := Finset.range (k + 1)
    have incl : small ⊆ large := by
      intro i hi
      simp only [small, large, Finset.mem_range, Nat.lt_succ_iff] at hi ⊢
      exact hi.trans (min_le_left _ _)
    change (∑ i ∈ large, (substitute a).coeff i * (Q f).coeff (k - i)) =
      ∑ i ∈ small, term a i * q (k - i) f
    calc
      _ = ∑ i ∈ small, (substitute a).coeff i * (Q f).coeff (k - i) := by
        symm
        apply Finset.sum_subset incl
        intro i hi hn
        have hb : ¬ i ≤ a.2.val := by
          simp only [small, large, Finset.mem_range, Nat.lt_succ_iff, le_min_iff] at hi hn
          exact fun h => hn ⟨hi, h⟩
        rw [coeffSubstitute, ite_eq_right hb, zero_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        have hb : i ≤ a.2.val := by
          simp only [small, Finset.mem_range, Nat.lt_succ_iff] at hi
          exact hi.trans (min_le_right _ _)
        rw [coeffSubstitute, ite_eq_left hb, qCoeff]
  let v : Fock := CreationPolynomialFockRealization.2.1 3
  have vOne : v = 1 := rfl
  have vacuum (k : Nat) : q k v = if k = 0 then 1 else 0 := by
    rw [vOne, qCoeff, map_one, Polynomial.coeff_one]
  have zeroOrder (f : Fock) : q 0 f = f := by
    let constant : Fock →+* Fock := Polynomial.constantCoeff.comp Q.toRingHom
    have h : constant = RingHom.id Fock := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change (Q (MvPolynomial.C r)).coeff 0 = MvPolynomial.C r
        rw [MvPolynomial.aeval_C]
        change (Polynomial.C (MvPolynomial.C r)).coeff 0 = MvPolynomial.C r
        exact Polynomial.coeff_C_zero
      · intro a
        change (Q (MvPolynomial.X a)).coeff 0 = MvPolynomial.X a
        rw [MvPolynomial.aeval_X, coeffSubstitute, ite_eq_left (Nat.zero_le _)]
        change shift a.1 0 • complete a.1 (a.2.val - 0) = MvPolynomial.X a
        rw [shiftZero, one_smul, Nat.sub_zero]
        change (if h : 0 < a.2.val then create (a.1, ⟨a.2.val, h⟩) else 1) =
          MvPolynomial.X a
        rw [dite_eq_left (show 0 < a.2.val from a.2.property)]
        exact createX a
    change constant f = f
    rw [h, RingHom.id_apply]
  -- The vacuum and this recurrence determine the source action on
  -- creation words. R-linearity extends the agreement to the polynomial space.
  have agreesOnFock (ann : Nat → End)
      (hVacuum : ∀ k, ann k v = if k = 0 then 1 else 0)
      (hRecurrence : ∀ (k : Nat) (a : I) (f : Fock),
        ann k (create a * f) =
          ∑ i ∈ Finset.range (min k a.2.val + 1), term a i * ann (k - i) f)
      (f : Fock) : ∀ k, ann k f = q k f := by
    induction f using MvPolynomial.induction_on with
    | C r =>
        intro k
        have scalarVacuum : r • v = MvPolynomial.C r := by
          rw [vOne, Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]
        rw [← scalarVacuum, map_smul, map_smul, hVacuum, vacuum]
    | add f g hf hg =>
        intro k
        rw [map_add, map_add, hf k, hg k]
    | mul_X f a hf =>
        intro k
        rw [← createX, mul_comm f, hRecurrence, recurrence]
        simp only [hf]
  -- Every replacement of a creator of weight b has auxiliary degree
  -- at most b. For an exponent monomial the resulting bound adds over
  -- the factors, so every q above weight two vanishes on the source slice.
  let weight (a : I) := a.2.val
  have substituteDegree (a : I) : (substitute a).natDegree ≤ weight a := by
    let indices := Finset.range (a.2.val + 1)
    change (∑ i ∈ indices, Polynomial.C (term a i) * Polynomial.X ^ i).natDegree ≤ _
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have monomialDegree (d : I →₀ Nat) (r : R) :
      (Q (MvPolynomial.monomial d r)).natDegree ≤ Finsupp.weight weight d := by
    change (MvPolynomial.aeval substitute (MvPolynomial.monomial d r)).natDegree ≤ _
    rw [MvPolynomial.aeval_monomial]
    change (Polynomial.C (MvPolynomial.C r) * d.prod
      (fun a e => substitute a ^ e)).natDegree ≤ _
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    change (∏ a ∈ d.support, substitute a ^ d a).natDegree ≤
      ∑ a ∈ d.support, d a * weight a
    exact (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun a _ => Polynomial.natDegree_pow_le_of_le _ (substituteDegree a))
  have vanishesAboveSlice (f : degreeTwo) (k : Nat) (hk : 2 < k) : q k f.val = 0 := by
    have hf : MvPolynomial.IsWeightedHomogeneous weight f.val 2 := f.property
    refine hf.induction_on (motive := fun p _ => q k p = 0) (map_zero _) ?_ ?_
    · intro p g _ _ hp hg
      rw [map_add, hp, hg, add_zero]
    · intro d r hd
      rw [qCoeff]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((monomialDegree d r).trans_lt (hd ▸ hk))
  -- Xiao §4, equation (5), expanding the four partitions in Nge §3.5
  -- (printed p. 84). The two-row Jacobi–Trudi determinant on p. 83
  -- gives composition q 1 squared minus q 2. The annihilation-side
  -- inverse-series comparison belongs to the contraction-and-split
  -- endpoint. The transpose fixes the empty and one-box partitions
  -- and exchanges the two two-box partitions, pairing H with qAlt
  -- and E with q 2.
  -- The separate primed-inverse claim on p. 85 fails even with the
  -- defining p. 84 truncation: at t=2 the tested composite sends H to
  -- H+60E (docs/research/nge-inverse-supplement.md). This expansion
  -- uses the unprimed sum of p. 84.
  have h0 : d 0 = 0 := by decide
  have h1 : d 1 = 1 := by decide
  have h2 : d 2 = 2 := by decide
  have h3 : d 3 = 0 := by decide
  refine ⟨h0, h1, h2, h3, ?_⟩
  intro f
  -- The earlier ConnectionCheck.lean uses this identity as a hypothesis.
  -- The imported theorem supplies exactly that inverse-series equality.
  have hE : E = y ^ 2 - H := TwoBoxCreationSchurIdentity
  have ht0 : transpose 0 = 0 := by decide
  have ht1 : transpose 1 = 1 := by decide
  have ht2 : transpose 2 = 3 := by decide
  have ht3 : transpose 3 = 2 := by decide
  have hp0 : pSchur 0 = 1 := rfl
  have hp1 : pSchur 1 = y := rfl
  have hp2 : pSchur 2 = H := rfl
  have hp3 : pSchur 3 = y ^ 2 - H := rfl
  have hq0 : qSchur 0 = LinearMap.id := rfl
  have hq1 : qSchur 1 = q 1 := rfl
  have hq2 : qSchur 2 = q 2 := rfl
  have hq3 : qSchur 3 = qAlt := rfl
  -- Adapt the connection check's symbolic evaluation of the four maps.
  have evaluateExpansion (S A : Type) [CommRing S] [CommRing A] [Algebra S A]
      (t1 t2 : S) (y H E : A) (q1 qAlt q2 : A →ₗ[S] A) (f : A) :
      (LinearMap.mulLeft S 1 ∘ₗ LinearMap.id +
        (-t1) • (LinearMap.mulLeft S y ∘ₗ q1) +
        t2 • (LinearMap.mulLeft S H ∘ₗ qAlt) +
        (LinearMap.mulLeft S E ∘ₗ q2) : A →ₗ[S] A) f =
        f - t1 • (y * q1 f) + t2 • (H * qAlt f) + E * q2 f := by
    simp [sub_eq_add_neg]
  dsimp only [sigma]
  rw [Fin.sum_univ_four, h0, h1, h2, h3, ht0, ht1, ht2, ht3, hp0, hp1, hp2, hp3,
    hq0, hq1, hq2, hq3, hE]
  have hAbs1 : Int.natAbs (1 : Int) = 1 := rfl
  have hAbs2 : Int.natAbs (2 : Int) = 2 := rfl
  simp only [Int.neg_zero, t0, Int.natAbs_zero, hAbs1, hAbs2, pow_zero, pow_one,
    neg_one_sq, neg_mul, one_mul, one_smul]
  exact evaluateExpansion R Fock (tPower (-1)) (tPower (-2)) y H (y ^ 2 - H)
    (q 1) qAlt (q 2) f.val)

#print axioms CreationPolynomialFockRealization
#print axioms TwoBoxCreationSchurIdentity
#print axioms SpecifiedDegreeTwoBraidOperator

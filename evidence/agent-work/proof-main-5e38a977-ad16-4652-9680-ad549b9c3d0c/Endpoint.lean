import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Module
import MackeyDiagrams.AlgebraDot
import FockCounterexample.EligibleLinearGroupDotLabel

set_option maxHeartbeats 2000000

/-- Order the regular basis by the two distinct elements of the group. -/
private theorem twoStrandOrderedBasis {G : Type*} [Group G] [Fintype G]
    (s : G) (hs_ne : s ≠ 1) (cardG : Fintype.card G = 2) :
    ∃ basis : Module.Basis (Fin 2) Complex (MonoidAlgebra Complex G),
      basis 0 = 1 ∧ basis 1 = MonoidAlgebra.single s 1 := by
  classical
  let index : Fin 2 → G := fun i => if i = 0 then 1 else s
  have index_zero : index 0 = 1 := by simp [index]
  have index_one : index 1 = s := by simp [index]
  have casesIndex : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have index_injective : Function.Injective index := by
    intro i j h
    rcases casesIndex i with rfl | rfl <;> rcases casesIndex j with rfl | rfl
    · rfl
    · exact (hs_ne (index_one.symm.trans (h.symm.trans index_zero))).elim
    · exact (hs_ne (index_one.symm.trans (h.trans index_zero))).elim
    · rfl
  let order : Fin 2 ≃ G := Equiv.ofBijective index
    ((Fintype.bijective_iff_injective_and_card index).2 ⟨index_injective, by
      rw [cardG]
      decide⟩)
  let basis : Module.Basis (Fin 2) Complex (MonoidAlgebra Complex G) :=
    (MonoidAlgebra.basis G Complex).reindex order.symm
  have basis_zero : basis 0 = 1 := by
    dsimp only [basis]
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, MonoidAlgebra.basis_apply]
    change MonoidAlgebra.single (index 0) 1 = 1
    rw [index_zero]
    rfl
  have basis_one : basis 1 = MonoidAlgebra.single s 1 := by
    dsimp only [basis]
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, MonoidAlgebra.basis_apply]
    change MonoidAlgebra.single (index 1) 1 = MonoidAlgebra.single s 1
    rw [index_one]
  exact ⟨basis, basis_zero, basis_one⟩

/-- The §2 projector calculation with the regular basis held symbolic. -/
private theorem twoStrandProjectorSpectra {A : Type*} [Ring A] [Algebra Complex A]
    (swap : A) (swap_sq : swap * swap = 1) (basis : Module.Basis (Fin 2) Complex A)
    (basis_zero : basis 0 = 1) (basis_one : basis 1 = swap) :
    let half : Complex := 1 / 2
    let ePlus : A := half • (1 + swap)
    let eMinus : A := half • (1 - swap)
    let symmetric : Submodule Complex A := Submodule.span Complex {ePlus}
    let alternating : Submodule Complex A := Submodule.span Complex {eMinus}
    ePlus + eMinus = 1 ∧
    ePlus * eMinus = 0 ∧
    ePlus * ePlus = ePlus ∧
    eMinus * eMinus = eMinus ∧
    LinearMap.range (LinearMap.mulRight Complex ePlus) = symmetric ∧
    LinearMap.range (LinearMap.mulRight Complex eMinus) = alternating ∧
    IsCompl symmetric alternating ∧
    (∀ x : A, (x ∈ symmetric ↔ x * swap = x) ∧ (x ∈ alternating ↔ x * swap = -x)) := by
  intro half ePlus eMinus symmetric alternating
  -- We use the two eigenvalue equations following from swap² = 1 to compute
  -- the products in §2, and expand in the regular basis to identify the ranges.
  have sumProjectors : ePlus + eMinus = 1 := by
    dsimp only [ePlus, eMinus, half]
    module
  have mulPlus (x : A) : x * ePlus = half • (x + x * swap) := by
    simp only [ePlus, mul_smul_comm, mul_add, mul_one]
  have mulMinus (x : A) : x * eMinus = half • (x - x * swap) := by
    simp only [eMinus, mul_smul_comm, mul_sub, mul_one]
  have plusSwap : ePlus * swap = ePlus := by
    simp only [ePlus, smul_mul_assoc, add_mul, one_mul, swap_sq, add_comm]
  have minusSwap : eMinus * swap = -eMinus := by
    simp only [eMinus, smul_mul_assoc, sub_mul, one_mul, swap_sq, ← smul_neg, neg_sub]
  have swapPlus : swap * ePlus = ePlus := by
    rw [mulPlus, swap_sq, add_comm]
  have swapMinus : swap * eMinus = -eMinus := by
    rw [mulMinus, swap_sq]
    simp only [eMinus, ← smul_neg, neg_sub]
  have fixPlus (x : A) (hx : x * swap = x) : x * ePlus = x := by
    rw [mulPlus, hx]
    dsimp only [half]
    module
  have fixMinus (x : A) (hx : x * swap = -x) : x * eMinus = x := by
    rw [mulMinus, hx]
    dsimp only [half]
    module
  have zeroProduct : ePlus * eMinus = 0 := by rw [mulMinus, plusSwap, sub_self, smul_zero]
  have idemPlus : ePlus * ePlus = ePlus := fixPlus ePlus plusSwap
  have idemMinus : eMinus * eMinus = eMinus := fixMinus eMinus minusSwap
  have expand (x : A) : basis.repr x 0 • (1 : A) + basis.repr x 1 • swap = x := by
    simpa only [Fin.sum_univ_two, basis_zero, basis_one] using basis.sum_repr x
  have inSymmetric : ePlus ∈ symmetric := Submodule.subset_span (Set.mem_singleton _)
  have inAlternating : eMinus ∈ alternating := Submodule.subset_span (Set.mem_singleton _)
  have rangePlus : LinearMap.range (LinearMap.mulRight Complex ePlus) = symmetric := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change x * ePlus ∈ symmetric
      rw [← expand x, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, swapPlus,
        ← add_smul]
      exact symmetric.smul_mem _ inSymmetric
    · apply Submodule.span_le.mpr
      rintro _ rfl
      exact ⟨ePlus, idemPlus⟩
  have rangeMinus : LinearMap.range (LinearMap.mulRight Complex eMinus) = alternating := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change x * eMinus ∈ alternating
      rw [← expand x, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, swapMinus,
        smul_neg]
      exact alternating.add_mem (alternating.smul_mem _ inAlternating)
        (alternating.neg_mem (alternating.smul_mem _ inAlternating))
    · apply Submodule.span_le.mpr
      rintro _ rfl
      exact ⟨eMinus, idemMinus⟩
  have positiveEigen (x : A) : x ∈ symmetric ↔ x * swap = x := by
    rw [← rangePlus]
    constructor
    · rintro ⟨y, rfl⟩
      change (y * ePlus) * swap = y * ePlus
      rw [mul_assoc, plusSwap]
    · intro hx
      exact ⟨x, fixPlus x hx⟩
  have negativeEigen (x : A) : x ∈ alternating ↔ x * swap = -x := by
    rw [← rangeMinus]
    constructor
    · rintro ⟨y, rfl⟩
      change (y * eMinus) * swap = -(y * eMinus)
      rw [mul_assoc, minusSwap, mul_neg]
    · intro hx
      exact ⟨x, fixMinus x hx⟩
  have split : IsCompl symmetric alternating := by
    constructor
    · apply Submodule.disjoint_def.mpr
      intro x hp hm
      have hx : x = -x := ((positiveEigen x).mp hp).symm.trans ((negativeEigen x).mp hm)
      have htwo : (2 : Complex) • x = 0 := by
        rw [two_smul]
        exact (congrArg (x + ·) hx).trans (add_neg_cancel x)
      exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
    · apply codisjoint_iff.mpr
      apply top_unique
      intro x _
      refine Submodule.mem_sup.mpr ⟨x * ePlus, ?_, x * eMinus, ?_, ?_⟩
      · rw [← rangePlus]
        exact ⟨x, rfl⟩
      · rw [← rangeMinus]
        exact ⟨x, rfl⟩
      · rw [← mul_add, sumProjectors, mul_one]
  exact ⟨sumProjectors, zeroProduct, idemPlus, idemMinus, rangePlus, rangeMinus, split,
    fun x => ⟨positiveEigen x, negativeEigen x⟩⟩

/-- Realize the two signed projector labels using the checked eligible-dot evaluator. -/
private theorem twoStrandSignedDots {S : Type*} [Group S] {H G : Subgroup S}
    (a : MackeyDiagrams.ConjEmbedding H G) (s : G) (hs_ne : s ≠ 1)
    (trivial : ∀ h : H, a.toHom h = 1) :
    let A := MonoidAlgebra Complex G
    let swap : A := MonoidAlgebra.single s 1
    let half : Complex := 1 / 2
    let ePlus : A := half • (1 + swap)
    let eMinus : A := half • (1 - swap)
    ∃ d : MackeyDiagrams.Dot a a, d.element = s ∧
      let identity := Finsupp.single (MackeyDiagrams.Dot.id a) half
      let positive := MackeyDiagrams.Diagram.linearUpDot (identity + Finsupp.single d half)
      let negative := MackeyDiagrams.Diagram.linearUpDot (identity - Finsupp.single d half)
      ∀ x : A, positive.eval.toLinearMap x.coeff = (x * ePlus).coeff ∧
        negative.eval.toLinearMap x.coeff = (x * eMinus).coeff := by
  classical
  intro A swap half ePlus eMinus
  have singleOne : MonoidAlgebra.single (1 : G) (1 : Complex) = (1 : A) := rfl
  let d : MackeyDiagrams.Dot a a := ⟨s, fun h => by rw [trivial h, one_mul, mul_one]⟩
  let identityDot := MackeyDiagrams.Dot.id a
  have different : identityDot ≠ d := by
    intro eq
    exact hs_ne (congrArg MackeyDiagrams.Dot.element eq).symm
  let label (c : Finsupp (MackeyDiagrams.Dot a a) Complex) : A :=
    c.sum (fun dot z => MonoidAlgebra.single dot.element z)
  -- The source pictures give the signed labels. The registered eligible-dot
  -- supplier gives their action by right multiplication on all coefficients.
  have evalLabel (c : Finsupp (MackeyDiagrams.Dot a a) Complex) (x : A) :
      (MackeyDiagrams.Diagram.linearUpDot c).eval.toLinearMap x.coeff =
        (x * label c).coeff := by
    let supplied := EligibleLinearGroupDotLabel a a c
    have hlabel : supplied.1 = label c := supplied.2.2.property.1
    rw [← hlabel]
    exact supplied.2.2.property.2.2.1 x
  have labelPair (r : Complex) :
      label (Finsupp.single identityDot half + Finsupp.single d r) =
        half • (1 : A) + r • swap := by
    have disjoint : Disjoint (Finsupp.single identityDot half).support
        (Finsupp.single d r).support :=
      Disjoint.mono Finsupp.support_single_subset Finsupp.support_single_subset
        (Finset.disjoint_singleton.mpr different)
    let term (dot : MackeyDiagrams.Dot a a) (z : Complex) : A :=
      MonoidAlgebra.single dot.element z
    have sumSingle (dot : MackeyDiagrams.Dot a a) (z : Complex) :
        (Finsupp.single dot z).sum term = term dot z :=
      Finsupp.sum_single_index (h := term) (MonoidAlgebra.single_zero dot.element)
    change (Finsupp.single identityDot half + Finsupp.single d r).sum term = _
    rw [Finsupp.sum_add_index_of_disjoint disjoint term, sumSingle, sumSingle, ← singleOne]
    change MonoidAlgebra.single (1 : G) half + MonoidAlgebra.single s r =
      half • MonoidAlgebra.single (1 : G) 1 + r • MonoidAlgebra.single s 1
    have singleScale (g : G) (z : Complex) :
        z • (MonoidAlgebra.single g 1 : A) = MonoidAlgebra.single g z :=
      (MonoidAlgebra.smul_single' z g 1).trans (congrArg (MonoidAlgebra.single g) (mul_one z))
    rw [singleScale, singleScale]
  have posLabel : label (Finsupp.single identityDot half + Finsupp.single d half) = ePlus := by
    dsimp only [ePlus]
    rw [labelPair, smul_add]
  have negLabel : label (Finsupp.single identityDot half - Finsupp.single d half) = eMinus := by
    dsimp only [eMinus]
    rw [sub_eq_add_neg, ← Finsupp.single_neg, labelPair, smul_sub, neg_smul,
      sub_eq_add_neg]
  refine ⟨d, rfl, ?_⟩
  dsimp only
  intro x
  constructor
  · rw [evalLabel, posLabel]
  · rw [evalLabel, negLabel]

theorem TwoStrandGroupAlgebraProjectors : (
let S := Equiv.Perm (Fin 2)
let H : Subgroup S := ⊥
let G : Subgroup S := ⊤
let a : MackeyDiagrams.ConjEmbedding H G :=
  MackeyDiagrams.ConjEmbedding.ofConjugator (1 : S) (fun _ => Subgroup.mem_top _)
let s : G := ⟨Equiv.swap (0 : Fin 2) (1 : Fin 2), Subgroup.mem_top _⟩
let A := MonoidAlgebra Complex G
let swap : A := MonoidAlgebra.single s 1
let half : Complex := 1 / 2
let ePlus : A := half • (1 + swap)
let eMinus : A := half • (1 - swap)
let symmetric : Submodule Complex A := Submodule.span Complex {ePlus}
let alternating : Submodule Complex A := Submodule.span Complex {eMinus}
ePlus + eMinus = 1 ∧
ePlus * eMinus = 0 ∧
ePlus * ePlus = ePlus ∧
eMinus * eMinus = eMinus ∧
(∃ basis : Module.Basis (Fin 2) Complex A, basis 0 = 1 ∧ basis 1 = swap) ∧
LinearMap.range (LinearMap.mulRight Complex ePlus) = symmetric ∧
LinearMap.range (LinearMap.mulRight Complex eMinus) = alternating ∧
IsCompl symmetric alternating ∧
(∀ x : A, (x ∈ symmetric ↔ x * swap = x) ∧ (x ∈ alternating ↔ x * swap = -x)) ∧
(∀ (h : H) (x : A), x ∈ symmetric ∨ x ∈ alternating →
  x * MonoidAlgebra.single (MackeyDiagrams.ConjEmbedding.toHom a h) 1 = x) ∧
(∃ d : MackeyDiagrams.Dot a a, MackeyDiagrams.Dot.element d = s ∧
  let identity := Finsupp.single (MackeyDiagrams.Dot.id a) half
  let positive := MackeyDiagrams.Diagram.linearUpDot (identity + Finsupp.single d half)
  let negative := MackeyDiagrams.Diagram.linearUpDot (identity - Finsupp.single d half)
  ∀ x : A,
    MackeyDiagrams.Biset.Hom.toLinearMap (MackeyDiagrams.Diagram.eval positive)
      (MonoidAlgebra.coeff x) = MonoidAlgebra.coeff (x * ePlus) ∧
    MackeyDiagrams.Biset.Hom.toLinearMap (MackeyDiagrams.Diagram.eval negative)
      (MonoidAlgebra.coeff x) = MonoidAlgebra.coeff (x * eMinus))
) :=
(by
  classical
  intro S H G a s A swap half ePlus eMinus symmetric alternating
  -- Manuscript §2 starts with the transposition relation in the regular group algebra.
  have hs : s * s = 1 := by
    apply Subtype.ext
    exact Equiv.swap_mul_self (0 : Fin 2) 1
  have hs_ne : s ≠ 1 := by
    intro h
    have h0 : Equiv.swap (0 : Fin 2) 1 0 = 0 :=
      congrArg (fun g : G => (g.val : Equiv.Perm (Fin 2)) 0) h
    rw [Equiv.swap_apply_left] at h0
    exact (by decide : (1 : Fin 2) ≠ 0) h0
  have singleOne : MonoidAlgebra.single (1 : G) (1 : Complex) = (1 : A) := rfl
  have swap_sq : swap * swap = 1 := by
    change MonoidAlgebra.single s (1 : Complex) * MonoidAlgebra.single s 1 = 1
    rw [MonoidAlgebra.single_mul_single, hs, mul_one, singleOne]

  -- Cardinality makes the ordered pair (1, s) exhaustive, so the regular basis
  -- can be reindexed by Fin 2 and used for the §2 projector calculation.
  let : Fintype G := Fintype.ofEquiv S (Subgroup.topEquiv (G := S)).symm.toEquiv
  have cardG : Fintype.card G = 2 := by
    rw [Fintype.card_congr (Subgroup.topEquiv (G := S)).toEquiv, Fintype.card_perm]
    decide
  obtain ⟨basis, basis_zero, basis_one⟩ := twoStrandOrderedBasis s hs_ne cardG
  obtain ⟨sumProjectors, zeroProduct, idemPlus, idemMinus, rangePlus, rangeMinus, split,
    eigenlines⟩ := twoStrandProjectorSpectra swap swap_sq basis basis_zero basis_one

  -- The final §2 review replaced the wording “restriction from S2 to S1×S1
  -- separates the two permutations”. The only element of the bottom subgroup
  -- acts as 1 on both lines, so both restrictions are trivial.
  have trivial (h : H) : a.toHom h = 1 := by
    have hh : h = 1 := Subtype.ext (Subgroup.mem_bot.mp h.property)
    rw [hh, map_one]
  refine ⟨sumProjectors, zeroProduct, idemPlus, idemMinus, ⟨basis, basis_zero, basis_one⟩,
    rangePlus, rangeMinus, split, eigenlines, ?_, twoStrandSignedDots a s hs_ne trivial⟩
  intro h x _
  rw [trivial h, singleOne, mul_one])

#print axioms TwoStrandGroupAlgebraProjectors

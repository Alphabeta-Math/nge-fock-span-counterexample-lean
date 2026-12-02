import Mathlib.Basic.Complex.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.Units
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option maxHeartbeats 2000000

namespace NgeCanonicalFock

open scoped BigOperators
open Finset

noncomputable section

abbrev Creator (J : Type*) := J × PNat
abbrev Fock (K J : Type*) [CommRing K] := MvPolynomial (Creator J) K

variable {K : Type*} [CommRing K] {J : Type*}

def complete (j : J) (m : Int) : Fock K J :=
  if hm : 0 < m.toNat then MvPolynomial.X (j, ⟨m.toNat, hm⟩)
  else if m = 0 then 1 else 0

private theorem complete_zero (j : J) : complete (K := K) j 0 = 1 := by
  simp [complete]

private theorem complete_pnat (v : Creator J) :
    complete (K := K) v.1 (v.2.val : Int) = MvPolynomial.X v := by
  obtain ⟨j, ⟨m, hm⟩⟩ := v
  simp [complete, hm]

def shiftFactor {n : Nat} (t : Kˣ) (i j : Fin n) (r : Nat) : K :=
  if i = j then
    ∑ a ∈ range (r + 1), (((t ^ (-(r : Int) + 2 * (a : Int))) : Kˣ) : K)
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
    if r ≤ 1 then 1 else 0
  else if r = 0 then 1 else 0

private theorem shiftFactor_zero {n : Nat} (t : Kˣ) (i j : Fin n) :
    shiftFactor t i j 0 = 1 := by
  simp [shiftFactor]

def shift (c : J → J → Nat → K) (i : J) : Fock K J →ₐ[K] Polynomial (Fock K J) :=
  MvPolynomial.aeval (fun v : Creator J =>
    ∑ r ∈ range (v.2.val + 1), Polynomial.monomial r
      (c i v.1 r • complete v.1 ((v.2.val : Int) - (r : Int))))

def annihilator (c : J → J → Nat → K) (i : J) (a : Nat) : Fock K J →ₗ[K] Fock K J :=
  ((Polynomial.lcoeff (Fock K J) a).restrictScalars K).comp (shift c i).toLinearMap

section ShiftIdentities

variable (c : J → J → Nat → K) (hc : ∀ i j, c i j 0 = 1)
include hc

-- Appendix A, Lemma 8, first paragraph. Use the actual generating-series
-- substitution on the positive creators, with the vacuum as its m = 0 case.
-- For Nge p. 82 the finite shifted sum is used: at r = 1 it gives t + t⁻¹,
-- whereas the printed rational shorthand omits the endpoint shift and gives 1.
-- The adjacent coefficient at r = 1 is positive as in Definition 4.
private theorem coeff_shift_complete (i j : J) (m r : Nat) :
    (shift c i (complete j (m : Int))).coeff r =
      if r ≤ m then c i j r • complete j ((m : Int) - (r : Int)) else 0 := by
  cases m with
  | zero =>
    by_cases hr : r = 0
    · subst r
      simp [complete_zero, hc]
    · simp [complete_zero, hr, Polynomial.coeff_one]
  | succ m =>
    let v : Creator J := (j, ⟨m + 1, Nat.succ_pos m⟩)
    have hv : complete (K := K) j (↑(m + 1) : Int) = MvPolynomial.X v :=
      complete_pnat v
    rw [hv, shift, MvPolynomial.aeval_X, Polynomial.finsetSum_coeff]
    change (∑ a ∈ range (m + 1 + 1), (Polynomial.monomial a
      (c i j a • complete j (↑(m + 1) - ↑a))).coeff r) = _
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp only [mem_range, Nat.lt_succ_iff]

omit hc in
private theorem annihilator_one (i : J) (a : Nat) :
    annihilator c i a 1 = if a = 0 then 1 else 0 := by
  change (shift c i 1).coeff a = _
  rw [map_one, Polynomial.coeff_one]

private theorem annihilator_zero (i : J) (f : Fock K J) : annihilator c i 0 f = f := by
  let F := Fock K J
  let constant : F →+* F := Polynomial.constantCoeff.comp (shift c i).toRingHom
  have heq : constant = RingHom.id F := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (shift c i (MvPolynomial.C r)).coeff 0 = MvPolynomial.C r
      rw [shift, MvPolynomial.aeval_C]
      exact Polynomial.coeff_C_zero
    · intro v
      change (shift c i (MvPolynomial.X v)).coeff 0 = MvPolynomial.X v
      rw [← complete_pnat v, coeff_shift_complete c hc, ite_eq_left (Nat.zero_le _)]
      simp [hc, complete_pnat]
  change constant f = f
  rw [heq, RingHom.id_apply]

private theorem recurrence_full (i j : J) (a m : Nat) (f : Fock K J) :
    annihilator c i a (complete j (m : Int) * f) =
      ∑ r ∈ range (a + 1), if r ≤ m then
        c i j r • (complete j ((m : Int) - (r : Int)) * annihilator c i (a - r) f)
      else 0 := by
  change (shift c i (complete j (m : Int) * f)).coeff a = _
  rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r s => (shift c i (complete j (m : Int))).coeff r * (shift c i f).coeff s)]
  apply Finset.sum_congr rfl
  intro r _
  rw [coeff_shift_complete c hc]
  split_ifs
  · exact smul_mul_assoc _ _ _
  · exact zero_mul _

private theorem recurrence (i j : J) (a m : Nat) (f : Fock K J) :
    annihilator c i a (complete j (m : Int) * f) =
      ∑ r ∈ range (min a m + 1),
        c i j r • (complete j ((m : Int) - (r : Int)) * annihilator c i (a - r) f) := by
  rw [recurrence_full c hc]
  have hsub : range (min a m + 1) ⊆ range (a + 1) := by
    intro r hr
    simp only [mem_range, Nat.lt_succ_iff, le_min_iff] at hr ⊢
    exact hr.1
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro r hr
    have hm : r ≤ m := (Nat.lt_succ_iff.mp (mem_range.mp hr)).trans (min_le_right _ _)
    simp [hm]
  · intro r hr hsmall
    have hm : ¬ r ≤ m := by
      simp only [mem_range, Nat.lt_succ_iff, le_min_iff] at hr hsmall
      exact fun h => hsmall ⟨hr, h⟩
    simp [hm]

-- Appendix A, Lemma 8, second paragraph. Compare the two-variable
-- compositions coefficientwise. Induction adjoins one creation generator;
-- the common summation region on that generator is r + s ≤ m.
private theorem composition_on_creator (i j k : J) (a b m : Nat) (f : Fock K J) :
    annihilator c i a (annihilator c j b (complete k (m : Int) * f)) =
      ∑ s ∈ range (b + 1), ∑ r ∈ range (a + 1), if r + s ≤ m then
        (c i k r * c j k s) •
          (complete k ((m : Int) - (r : Int) - (s : Int)) *
            annihilator c i (a - r) (annihilator c j (b - s) f))
      else 0 := by
  rw [recurrence_full c hc j, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ≤ m
  · have hs' : ((m - s : Nat) : Int) = (m : Int) - (s : Int) := by omega
    rw [ite_eq_left hs, map_smul, ← hs', recurrence_full c hc i, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : r ≤ m - s
    · have hrs : r + s ≤ m := by omega
      have he : ((m - s : Nat) : Int) - (r : Int) = (m : Int) - (r : Int) - (s : Int) := by omega
      rw [ite_eq_left hr, ite_eq_left hrs, smul_smul, mul_comm (c j k s), he]
    · have hrs : ¬ r + s ≤ m := by omega
      simp [hr, hrs]
  · rw [ite_eq_right hs, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have hrs : ¬ r + s ≤ m := by omega
    simp [hrs]

private theorem annihilator_comm (i j : J) (f : Fock K J) :
    ∀ a b, annihilator c i a (annihilator c j b f) =
      annihilator c j b (annihilator c i a f) := by
  induction f using MvPolynomial.induction_on with
  | C x =>
    intro a b
    have hx : MvPolynomial.C x = x • (1 : Fock K J) := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]
    rw [hx, map_smul, map_smul, map_smul, map_smul]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp [annihilator_one, ha, hb]
  | add f g hf hg =>
    intro a b
    simp only [map_add, hf a b, hg a b]
  | mul_X f v hf =>
    intro a b
    rw [mul_comm f, ← complete_pnat v,
      composition_on_creator c hc i j, composition_on_creator c hc j i, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro r _
    have he : (v.2.val : Int) - (s : Int) - (r : Int) =
        (v.2.val : Int) - (r : Int) - (s : Int) := by omega
    rw [hf (a - s) (b - r), Nat.add_comm s r, mul_comm (c i v.1 s), he]

end ShiftIdentities

def degree (K J : Type*) [CommRing K] (d : Nat) : Submodule K (Fock K J) :=
  MvPolynomial.weightedHomogeneousSubmodule K (fun v : Creator J => v.2.val) d

-- Appendix A, Lemma 8, third paragraph. Integer weights let the same
-- invariant express both a homogeneous coefficient and a forced zero.
private def signedDegree (K J : Type*) [CommRing K] (d : Int) : Submodule K (Fock K J) :=
  MvPolynomial.weightedHomogeneousSubmodule K (fun v : Creator J => (v.2.val : Int)) d

private theorem weight_cast (e : Creator J →₀ Nat) :
    Finsupp.weight (fun v : Creator J => (v.2.val : Int)) e =
      (Finsupp.weight (fun v : Creator J => v.2.val) e : Int) := by
  simp [Finsupp.weight_apply, Finsupp.sum]

private theorem signedDegree_nat (d : Nat) :
    signedDegree K J (d : Int) = degree K J d := by
  ext f
  simp only [signedDegree, degree, MvPolynomial.mem_weightedHomogeneousSubmodule,
    MvPolynomial.IsWeightedHomogeneous, weight_cast, Int.natCast_inj]

private theorem signedDegree_neg {d : Int} (hd : d < 0) :
    signedDegree K J d = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  apply MvPolynomial.IsWeightedHomogeneous.eq_zero_of_no_monomials hf
  intro e
  rw [weight_cast]
  omega

private theorem signedDegree_shift (a d : Nat) :
    signedDegree K J ((d : Int) - (a : Int)) =
      if a ≤ d then degree K J (d - a) else ⊥ := by
  by_cases h : a ≤ d
  · rw [ite_eq_left h, ← Int.ofNat_sub h, signedDegree_nat]
  · rw [ite_eq_right h, signedDegree_neg (by omega)]

private theorem complete_degree (j : J) (d : Int) :
    complete j d ∈ signedDegree K J d := by
  by_cases hp : 0 < d.toNat
  · have hd : (d.toNat : Int) = d := by omega
    rw [complete, dite_eq_left hp]
    let v : Creator J := (j, ⟨d.toNat, hp⟩)
    change MvPolynomial.X v ∈ signedDegree K J d
    rw [← hd]
    exact MvPolynomial.isWeightedHomogeneous_X K (fun v : Creator J => (v.2.val : Int)) v
  · rw [complete, dite_eq_right hp]
    by_cases hz : d = 0
    · subst d
      simp only [ite_true]
      exact MvPolynomial.isWeightedHomogeneous_one K _
    · rw [ite_eq_right hz]
      exact Submodule.zero_mem _

private def GradedSeries (d : Int) (p : Polynomial (Fock K J)) : Prop :=
  ∀ a : Nat, p.coeff a ∈ signedDegree K J (d - (a : Int))

private theorem graded_C (x : K) :
    GradedSeries 0 (Polynomial.C (MvPolynomial.C x : Fock K J)) := by
  intro a
  cases a with
  | zero =>
    rw [Polynomial.coeff_C_zero, Nat.cast_zero, sub_zero]
    exact MvPolynomial.isWeightedHomogeneous_C (fun v : Creator J => (v.2.val : Int)) x
  | succ a => simp

private theorem graded_mul {d e : Int} {p q : Polynomial (Fock K J)}
    (hp : GradedSeries d p) (hq : GradedSeries e q) : GradedSeries (d + e) (p * q) := by
  intro a
  rw [Polynomial.coeff_mul]
  apply Submodule.sum_mem
  intro r hr
  have hr' : r.1 + r.2 = a := Finset.mem_antidiagonal.mp hr
  have he : d - (r.1 : Int) + (e - (r.2 : Int)) = d + e - (a : Int) := by omega
  rw [← he]
  exact MvPolynomial.IsWeightedHomogeneous.mul (hp r.1) (hq r.2)

private theorem graded_prod {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial (Fock K J)) (d : ι → Int)
    (hp : ∀ x ∈ s, GradedSeries (d x) (p x)) :
    GradedSeries (∑ x ∈ s, d x) (∏ x ∈ s, p x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (graded_C (J := J) (1 : K))
  | insert x s hx ih =>
    simp only [sum_insert hx, prod_insert hx]
    exact graded_mul (hp x (mem_insert_self _ _))
      (ih fun y hy => hp y (mem_insert_of_mem hy))

private theorem graded_pow {d : Int} {p : Polynomial (Fock K J)}
    (hp : GradedSeries d p) (n : Nat) : GradedSeries ((n : Int) * d) (p ^ n) := by
  induction n with
  | zero => simpa using (graded_C (J := J) (1 : K))
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using graded_mul ih hp

section ShiftDegrees

variable (c : J → J → Nat → K) (hc : ∀ i j, c i j 0 = 1)
include hc

private theorem graded_shift_creator (i : J) (v : Creator J) :
    GradedSeries (v.2.val : Int) (shift c i (MvPolynomial.X v)) := by
  intro a
  rw [← complete_pnat v, coeff_shift_complete c hc]
  split_ifs with h
  · exact Submodule.smul_mem _ _ (complete_degree _ _)
  · exact Submodule.zero_mem _

private theorem graded_shift (i : J) {d : Int} {f : Fock K J}
    (hf : f ∈ signedDegree K J d) : GradedSeries d (shift c i f) := by
  change MvPolynomial.IsWeightedHomogeneous (fun v : Creator J => (v.2.val : Int)) f d at hf
  refine hf.induction_on (motive := fun p _ => GradedSeries d (shift c i p)) ?_ ?_ ?_
  · intro a
    simp
  · intro f g _ _ hf hg a
    rw [map_add, Polynomial.coeff_add]
    exact Submodule.add_mem _ (hf a) (hg a)
  · intro e x he
    have hprod := graded_prod e.support (fun v => (shift c i (MvPolynomial.X v)) ^ e v)
      (fun v => (e v : Int) * (v.2.val : Int))
      (fun v _ => graded_pow (graded_shift_creator c hc i v) (e v))
    have total : (∑ v ∈ e.support, (e v : Int) * (v.2.val : Int)) = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using he
    have hmul := graded_mul (graded_C (J := J) x) hprod
    rw [zero_add, total] at hmul
    simpa only [shift, MvPolynomial.aeval_X, MvPolynomial.aeval_monomial,
      Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, Finsupp.prod] using hmul

def annihilatorInt (c : J → J → Nat → K) (i : J) (a : Int) :
    Fock K J →ₗ[K] Fock K J :=
  if 0 ≤ a then annihilator c i a.toNat else 0

private theorem annihilator_degree (i : J) (a : Nat) {d : Int} {f : Fock K J}
    (hf : f ∈ signedDegree K J d) :
    annihilator c i a f ∈ signedDegree K J (d - (a : Int)) :=
  graded_shift c hc i hf a

private theorem annihilatorInt_degree (i : J) (a : Int) {d : Int} {f : Fock K J}
    (hf : f ∈ signedDegree K J d) :
    annihilatorInt c i a f ∈ signedDegree K J (d - a) := by
  by_cases ha : 0 ≤ a
  · rw [annihilatorInt, ite_eq_left ha, ← Int.toNat_of_nonneg ha]
    exact annihilator_degree c hc i a.toNat hf
  · simp [annihilatorInt, ha]


end ShiftDegrees

-- Nge, printed p. 83, has an unbound j in λ_j − k + l. For example,
-- using a fixed first-row length for λ = (2,1) gives weight 4 instead
-- of 3. Definition 4 uses the row k, which is used throughout here.
def jtIndex (μ : YoungDiagram) (a b : Nat) : Int :=
  (μ.rowLen a : Int) - (a : Int) + (b : Int)

def schur (j : J) (μ : YoungDiagram) : Fock K J :=
  Matrix.det (fun a b : Fin μ.rowLens.length => complete j (jtIndex μ a.val b.val))

private theorem sum_jtIndex (μ : YoungDiagram) (π : Equiv.Perm (Fin μ.rowLens.length)) :
    (∑ a, jtIndex μ a.val (π a).val) = (μ.card : Int) := by
  have hrows : (∑ a : Fin μ.rowLens.length, μ.rowLen a.val) = μ.card := by
    calc
      _ = (List.ofFn fun a : Fin μ.rowLens.length => μ.rowLen a.val).sum := List.sum_ofFn.symm
      _ = μ.rowLens.sum := by
        congr 1
        conv_rhs => rw [← List.ofFn_get μ.rowLens]
        congr 1
        funext a
        exact YoungDiagram.get_rowLens.symm
      _ = μ.card := μ.sum_rowLens_eq_card
  have hperm := Equiv.sum_comp π (fun a : Fin μ.rowLens.length => (a.val : Int))
  simp only [jtIndex, Finset.sum_add_distrib, Finset.sum_sub_distrib, hperm,
    sub_add_cancel, ← Nat.cast_sum, hrows]

private theorem schur_degree (j : J) (μ : YoungDiagram) :
    schur (K := K) j μ ∈ signedDegree K J (μ.card : Int) := by
  let M : Matrix (Fin μ.rowLens.length) (Fin μ.rowLens.length) (Fock K J) :=
    fun a b => complete j (jtIndex μ a.val b.val)
  change M.det ∈ signedDegree K J (μ.card : Int)
  rw [Matrix.det_apply M]
  apply Submodule.sum_mem
  intro π _
  have hindex : (∑ a, jtIndex μ (π a).val a.val) = (μ.card : Int) := by
    calc
      _ = ∑ a, jtIndex μ a.val (π.symm a).val := by
        simpa using Equiv.sum_comp π
          (fun a : Fin μ.rowLens.length => jtIndex μ a.val (π.symm a).val)
      _ = _ := sum_jtIndex μ π.symm
  have h := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
    (fun a : Fin μ.rowLens.length => complete (K := K) j (jtIndex μ (π a).val a.val))
    (fun a => jtIndex μ (π a).val a.val) (fun _ _ => complete_degree _ _)
  rw [hindex] at h
  rw [Units.smul_def]
  exact zsmul_mem h _

def annihilate (c : J → J → Nat → K) (i : J) (μ : YoungDiagram) :
    Fock K J →ₗ[K] Fock K J :=
  ∑ π : Equiv.Perm (Fin μ.rowLens.length),
    ((Equiv.Perm.sign π : Int) : K) •
      (List.ofFn (fun a : Fin μ.rowLens.length => jtIndex μ a.val (π a).val)).foldr
        (fun a L => (annihilatorInt c i a).comp L) LinearMap.id

private theorem fold_annihilate_apply (c : J → J → Nat → K) (i : J) (l : List Int)
    (f : Fock K J) :
    (l.foldr (fun a L => (annihilatorInt c i a).comp L) LinearMap.id) f =
      l.foldr (fun a g => annihilatorInt c i a g) f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, LinearMap.comp_apply, ih]

theorem annihilate_apply (c : J → J → Nat → K) (i : J) (μ : YoungDiagram) (f : Fock K J) :
    annihilate c i μ f =
      ∑ π : Equiv.Perm (Fin μ.rowLens.length),
        ((Equiv.Perm.sign π : Int) : K) •
          (List.ofFn (fun a : Fin μ.rowLens.length => jtIndex μ a.val (π a).val)).foldr
            (fun a g => annihilatorInt c i a g) f := by
  simp only [annihilate, LinearMap.sum_apply, LinearMap.smul_apply, fold_annihilate_apply]

section SchurIdentities

variable (c : J → J → Nat → K) (hc : ∀ i j, c i j 0 = 1)
include hc

private theorem fold_annihilate_degree (i : J) (l : List Int) {d : Int} {f : Fock K J}
    (hf : f ∈ signedDegree K J d) :
    l.foldr (fun a g => annihilatorInt c i a g) f ∈ signedDegree K J (d - l.sum) := by
  induction l with
  | nil => simpa using hf
  | cons a l ih =>
    simp only [List.foldr_cons, List.sum_cons]
    have h := annihilatorInt_degree c hc i a ih
    rwa [show d - l.sum - a = d - (a + l.sum) by omega] at h

private theorem annihilate_degree (i : J) (μ : YoungDiagram) {d : Int} {f : Fock K J}
    (hf : f ∈ signedDegree K J d) :
    annihilate c i μ f ∈ signedDegree K J (d - (μ.card : Int)) := by
  rw [annihilate_apply]
  apply Submodule.sum_mem
  intro π _
  apply Submodule.smul_mem
  have hsum : (List.ofFn (fun a : Fin μ.rowLens.length => jtIndex μ a.val (π a).val)).sum =
      (μ.card : Int) := List.sum_ofFn.trans (sum_jtIndex μ π)
  rw [← hsum]
  exact fold_annihilate_degree c hc i _ hf

end SchurIdentities

def durfee (μ : YoungDiagram) : Nat :=
  ((range μ.rowLens.length).filter (fun a : Nat => (a, a) ∈ μ.cells)).card

def statistic (μ : YoungDiagram) : Int :=
  let r := durfee μ
  2 * (∑ a ∈ range r, (μ.rowLen a : Int)) - (μ.card : Int) -
    (r : Int) ^ (2 : Nat) + (r : Int)

def sigma (t : Kˣ) (c : J → J → Nat → K) (n : Nat) (i : J) :
    Fock K J →ₗ[K] Fock K J :=
  ∑ m ∈ range (n + 1), ∑ partition : Nat.Partition m,
    let μ := YoungDiagram.ofPartition partition
    let d := statistic μ
    (↑((-1 : Kˣ) ^ d) * ↑(t ^ (-d)) : K) •
      (LinearMap.mulLeft K (schur i μ)).comp (annihilate c i μ.transpose)

theorem sigma_apply (t : Kˣ) (c : J → J → Nat → K) (n : Nat) (i : J) (f : Fock K J) :
    sigma t c n i f =
      ∑ m ∈ range (n + 1), ∑ partition : Nat.Partition m,
        let μ := YoungDiagram.ofPartition partition
        let d := statistic μ
        (↑((-1 : Kˣ) ^ d) * ↑(t ^ (-d)) : K) • (schur i μ * annihilate c i μ.transpose f) := by
  simp only [sigma, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]

private theorem sigma_degree (t : Kˣ) (c : J → J → Nat → K) (hc : ∀ i j, c i j 0 = 1)
    (n : Nat) (i : J) (f : Fock K J) (hf : f ∈ degree K J n) :
    sigma t c n i f ∈ degree K J n := by
  rw [sigma_apply, ← signedDegree_nat] at *
  apply Submodule.sum_mem
  intro m _
  apply Submodule.sum_mem
  intro p _
  let μ := YoungDiagram.ofPartition p
  apply Submodule.smul_mem
  have ha := annihilate_degree c hc i μ.transpose hf
  rw [YoungDiagram.card_transpose] at ha
  have h := MvPolynomial.IsWeightedHomogeneous.mul (schur_degree (K := K) i μ) ha
  have he : (μ.card : Int) + ((n : Int) - (μ.card : Int)) = (n : Int) := by omega
  rwa [he] at h


abbrev Point (n : Nat) := Fin (2 * n)
abbrev Node (n : Nat) := Fin (2 * n - 1)

abbrev Matching (n : Nat) := {c : Point n → Point n //
  Function.Involutive c ∧ (∀ a, c a ≠ a) ∧
    ∀ a b, ¬ (a < b ∧ b < c a ∧ c a < c b)}

abbrev Arc {n : Nat} (c : Matching n) := {a : Point n // a < c.val a}

-- Every point is the left or right endpoint of exactly one arc.
-- This is the arc count used in Lemma 8's multipartition argument.
private def arcEndpoints {n : Nat} (c : Matching n) : Arc c × Bool ≃ Point n where
  toFun p := if p.2 then c.val p.1.val else p.1.val
  invFun a := if h : a < c.val a then (⟨a, h⟩, false) else
    (⟨c.val a, by
      rw [c.property.1 a]
      exact lt_of_le_of_ne (le_of_not_gt h) (c.property.2.1 a)⟩, true)
  left_inv := by
    rintro ⟨a, b⟩
    cases b
    · simp [a.property]
    · have hnot : ¬ c.val a.val < c.val (c.val a.val) := by
        rw [c.property.1 a.val]
        exact not_lt_of_ge a.property.le
      simp only [ite_true, dite_eq_right hnot, Prod.mk.injEq, and_true]
      exact Subtype.ext (c.property.1 a.val)
  right_inv := by
    intro a
    by_cases ha : a < c.val a
    · simp [ha]
    · simpa [ha] using c.property.1 a

private theorem arc_card {n : Nat} (c : Matching n) : Fintype.card (Arc c) = n := by
  have he := Fintype.card_congr (arcEndpoints c)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Point] at he
  omega

abbrev covers {n : Nat} (c : Matching n) (v : Arc c) (j : Node n) : Prop :=
  v.val.val ≤ j.val ∧ j.val < (c.val v.val).val

def content {n : Nat} (c : Matching n) (α : Arc c → Node n) (j : Node n) : Nat := by
  classical
  exact (Finset.filter (fun v : Arc c => α v = j) Finset.univ).card

def contents {n : Nat} (c : Matching n) : Finset (Node n → Nat) := by
  classical
  exact (Finset.filter (fun α : Arc c → Node n => ∀ v, covers c v (α v))
    Finset.univ).image (content c)

private theorem sum_content {n : Nat} (c : Matching n) (k : Node n → Nat)
    (hk : k ∈ contents c) : ∑ j, k j = n := by
  classical
  obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hk
  have he := Finset.card_eq_sum_card_fiberwise
    (f := α) (s := Finset.univ) (t := Finset.univ) (fun x _ => Finset.mem_univ (α x))
  exact he.symm.trans (arc_card c)

-- The depth and both word/tableau generating functions are K-scalars.
-- Their explicit values are immaterial to this homogeneous-degree claim.
private theorem vector_degree {n : Nat} (c : Matching n)
    (coefficient : (Node n → Nat) → K) (tableau : YoungDiagram → K) :
    (∑ k ∈ contents c, coefficient k •
      ∑ partitions : (j : Node n) → Nat.Partition (k j),
        ∏ j, tableau (YoungDiagram.ofPartition (partitions j)) •
          schur j (YoungDiagram.ofPartition (partitions j))) ∈ degree K (Node n) n := by
  rw [← signedDegree_nat]
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro p _
  have htotal : (∑ j : Node n, (k j : Int)) = (n : Int) := by
    rw [← Nat.cast_sum, sum_content c k hk]
  rw [← htotal]
  apply MvPolynomial.IsWeightedHomogeneous.prod
  intro j _
  apply Submodule.smul_mem (signedDegree K (Node n) (k j : Int))
  simpa only [YoungDiagram.card_ofPartition] using
    (schur_degree (K := K) j (YoungDiagram.ofPartition (p j)))

end
end NgeCanonicalFock

theorem CanonicalAllSizeFockShiftIdentities : (
show Prop from by
  classical
  exact
    ∀ (K : Type*) [CommRing K] [Nontrivial K] [Algebra Complex K]
      (t _A : Kˣ) (ε : {e : Nat // e = 1 ∨ e = 2}) (n : Nat), 0 < n →
    let Point := Fin (2 * n)
    let Node := Fin (2 * n - 1)
    let Match := {c : Point → Point //
      Function.Involutive c ∧ (∀ a, c a ≠ a) ∧
        ∀ a b, ¬ (a < b ∧ b < c a ∧ c a < c b)}
    let Arc := fun c : Match => {a : Point // a < c.val a}
    let covers := fun (c : Match) (v : Arc c) (j : Node) =>
      v.val.val ≤ j.val ∧ j.val < (c.val v.val).val
    let below := fun (c : Match) (w v : Arc c) =>
      v.val < w.val ∧ c.val w.val < c.val v.val
    let children := fun (c : Match) (v : Arc c) =>
      Finset.filter (fun w : Arc c =>
        below c w v ∧ ¬ ∃ u : Arc c, below c w u ∧ below c u v) Finset.univ
    let direct := fun (c : Match) (v : Arc c) (j : Node) =>
      covers c v j ∧ ¬ ∃ w : Arc c, below c w v ∧ covers c w j
    let content := fun (c : Match) (α : Arc c → Node) (j : Node) =>
      (Finset.filter (fun v : Arc c => α v = j) Finset.univ).card
    let contents := fun c : Match =>
      (Finset.filter (fun α : Arc c → Node => ∀ v, covers c v (α v))
        Finset.univ).image (content c)
    let subtreeSize := fun (c : Match) (v : Arc c) =>
      (Finset.filter (fun w : Arc c => w = v ∨ below c w v) Finset.univ).card
    let surplus := fun (c : Match) (k : Node → Nat) (v : Arc c) =>
      (Finset.sum (Finset.filter (covers c v) Finset.univ) k) - subtreeSize c v
    let height := fun (c : Match) (j : Node) =>
      (Finset.filter (fun v : Arc c => covers c v j) Finset.univ).card
    let strictPairs := fun c : Match =>
      (Finset.filter (fun p : Arc c × Arc c => below c p.2 p.1) Finset.univ).card
    let depth := fun (c : Match) (k : Node → Nat) =>
      (Finset.sum Finset.univ (fun j : Node => (k j : Int) * (height c j : Int)))
        - (n : Int) - (strictPairs c : Int)
    -- A child role is labeled by its left column. Unused columns have multiplicity zero.
    let multiplicity := fun (c : Match) (k : Node → Nat) (v : Arc c) (j : Node) =>
      (if direct c v j then k j else 0) +
        Finset.sum ((children c v).filter (fun w => w.val.val = j.val)) (surplus c k)
    let originWords := fun (c : Match) (k : Node → Nat) (v : Arc c) =>
      Finset.filter (fun ω : Fin (surplus c k v + 1) → Node =>
        ∀ j : Node, (Finset.filter (fun a => ω a = j) Finset.univ).card =
          multiplicity c k v j) Finset.univ
    let inv := fun (m : Nat) (ω : Fin m → Node) =>
      (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ω p.2 < ω p.1)
        Finset.univ).card
    let phi := fun (c : Match) (k : Node → Nat) (z : K) =>
      Finset.prod Finset.univ (fun v : Arc c =>
        Finset.sum (originWords c k v) (fun ω => z ^ inv (surplus c k v + 1) ω))
    let tableaux := fun μ : YoungDiagram =>
      Finset.filter (fun T : Fin μ.card ≃ ↥μ.cells =>
        ∀ x y : ↥μ.cells,
          ((x.val.1 = y.val.1 ∧ x.val.2 < y.val.2) ∨
            (x.val.2 = y.val.2 ∧ x.val.1 < y.val.1)) → T.symm x < T.symm y)
        Finset.univ
    let maj := fun (μ : YoungDiagram) (T : Fin μ.card ≃ ↥μ.cells) =>
      Finset.sum (Finset.filter (fun a : Fin μ.card =>
        ∃ b : Fin μ.card, b.val = a.val + 1 ∧ (T a).val.1 < (T b).val.1)
        Finset.univ) (fun a => a.val + 1)
    let theta := fun (μ : YoungDiagram) (z : K) =>
      Finset.sum (tableaux μ) (fun T => z ^ maj μ T)
    let Creator := Node × PNat
    let P := MvPolynomial Creator K
    let deg := fun d : Nat =>
      MvPolynomial.weightedHomogeneousSubmodule K (fun v : Creator => v.2.val) d
    let h : Node → Int → P := fun j m =>
      if hm : 0 < m.toNat then
        MvPolynomial.X (R := K) ((j, ⟨m.toNat, hm⟩) : Creator)
      else if m = 0 then (1 : P) else 0
    let cShift := fun (i j : Node) (r : Nat) =>
      if i = j then
        Finset.sum (Finset.range (r + 1))
          (fun a => (((t ^ (-(r : Int) + 2 * (a : Int))) : Kˣ) : K))
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        if r ≤ 1 then (1 : K) else 0
      else if r = 0 then (1 : K) else 0
    let Q : Node → (P →ₐ[K] Polynomial P) := fun i =>
      MvPolynomial.aeval (R := K) (fun v : Creator =>
        Finset.sum (Finset.range (v.2.val + 1)) (fun r =>
          Polynomial.monomial r
            (cShift i v.1 r • h v.1 ((v.2.val : Int) - (r : Int)))))
    let q := fun (i : Node) (a : Nat) (f : P) =>
      Polynomial.lcoeff P a (Q i f)
    let qInt : Node → Int → P → P := fun i a f =>
      if 0 ≤ a then q i a.toNat f else 0
    let jt := fun (μ : YoungDiagram) (a b : Nat) =>
      (μ.rowLen a : Int) - (a : Int) + (b : Int)
    let schur : Node → YoungDiagram → P := fun j μ =>
      Matrix.det (fun a b : Fin μ.rowLens.length => h j (jt μ a.val b.val))
    let annihilate : Node → YoungDiagram → P → P := fun i μ f =>
      Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin μ.rowLens.length)))
        (fun π =>
          ((Equiv.Perm.sign π : Int) : K) •
            (List.ofFn (fun a : Fin μ.rowLens.length => jt μ a.val (π a).val)).foldr
              (qInt i) f)
    let durfee := fun μ : YoungDiagram =>
      (Finset.filter (fun a : Nat => (a, a) ∈ μ.cells)
        (Finset.range μ.rowLens.length)).card
    let statistic := fun μ : YoungDiagram =>
      let r := durfee μ
      2 * (Finset.sum (Finset.range r) (fun a => (μ.rowLen a : Int))) -
        (μ.card : Int) - (r : Int) ^ (2 : Nat) + (r : Int)
    let sigma := fun (i : Node) (f : P) =>
      Finset.sum (Finset.range (n + 1)) (fun m =>
        Finset.sum Finset.univ (fun partition : Nat.Partition m =>
          let μ := YoungDiagram.ofPartition partition
          let d := statistic μ
          (↑((-1 : Kˣ) ^ d) * ↑(t ^ (-d)) : K) •
            (schur i μ * annihilate i μ.transpose f)))
    let vector := fun c : Match =>
      Finset.sum (contents c) (fun k =>
        ((((t ^ (-depth c k)) : Kˣ) : K) * phi c k ((t : K) ^ (2 : Nat))) •
          Finset.sum Finset.univ (fun partitions : (j : Node) → Nat.Partition (k j) =>
            Finset.prod Finset.univ (fun j : Node =>
              let μ := YoungDiagram.ofPartition (partitions j)
              theta μ ((t : K) ^ ε.val) • schur j μ)))
    (∀ (i : Node) (a : Nat), ∃ L : P →ₗ[K] P, ∀ f, L f = q i a f) ∧
    (∀ (i j : Node) (a b : Nat) (f : P), q i a (q j b f) = q j b (q i a f)) ∧
    (∀ i : Node, q i 0 = (id : P → P)) ∧
    (∀ (i : Node) (a : Nat), 0 < a → q i a 1 = 0) ∧
    (∀ (i j : Node) (a m : Nat) (f : P),
      q i a (h j (m : Int) * f) =
        Finset.sum (Finset.range (min a m + 1)) (fun r =>
          cShift i j r • (h j ((m : Int) - (r : Int)) * q i (a - r) f))) ∧
    (∀ (i : Node) (a d : Nat) (f : P), f ∈ deg d →
      q i a f ∈ (if a ≤ d then deg (d - a) else ⊥)) ∧
    (∀ (i : Node) (μ : YoungDiagram) (d : Nat) (f : P), f ∈ deg d →
      schur i μ * f ∈ deg (d + μ.card) ∧
        annihilate i μ f ∈ (if μ.card ≤ d then deg (d - μ.card) else ⊥)) ∧
    (∀ c : Match, vector c ∈ deg n) ∧
    (∀ i : Node, ∃ L : (deg n) →ₗ[K] (deg n),
      ∀ f : deg n, (L f : P) = sigma i (f : P))
) :=
(open NgeCanonicalFock in
by
  classical
  -- The reviewed type has an outer local let from its type-as-term elaboration.
  intro _endpoint K _ _ _ t _A ε n _hn
  intro Point Node Match Arc covers below children direct content contents
    subtreeSize surplus height strictPairs depth multiplicity originWords inv phi tableaux maj theta
    Creator P deg h cShift Q q qInt jt schur annihilate durfee statistic sigma vector
  -- The finite Laurent proof SpecifiedDegreeTwoBraidOperator motivates the
  -- coefficient reindexing. The helpers here establish the all-node identities
  -- over K directly, with no extension or specialization hypothesis.
  let c0 : Node → Node → Nat → K := shiftFactor t
  have hc0 : ∀ i j, c0 i j 0 = 1 := shiftFactor_zero t
  have hq (i : Node) (a : Nat) (f : P) : q i a f = annihilator c0 i a f := rfl
  have hqInt (i : Node) (a : Int) (f : P) :
      qInt i a f = annihilatorInt c0 i a f := by
    by_cases ha : 0 ≤ a <;> simp [qInt, annihilatorInt, hq, ha]
  have han (i : Node) (μ : YoungDiagram) (f : P) :
      annihilate i μ f = NgeCanonicalFock.annihilate c0 i μ f := by
    rw [annihilate_apply]
    simp only [annihilate, jtIndex, jt, ← hqInt]
  have hsig (i : Node) (f : P) : sigma i f = NgeCanonicalFock.sigma t c0 n i f := by
    rw [sigma_apply]
    simp only [sigma, han]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a
    exact ⟨annihilator c0 i a, fun f => (hq i a f).symm⟩
  · intro i j a b f
    simp only [hq]
    exact annihilator_comm c0 hc0 i j f a b
  · intro i
    funext f
    exact (hq i 0 f).trans (annihilator_zero c0 hc0 i f)
  · intro i a ha
    rw [hq, annihilator_one, ite_eq_right (Nat.ne_of_gt ha)]
  · intro i j a m f
    simp only [hq]
    exact recurrence c0 hc0 i j a m f
  · intro i a d f hf
    have hf' : f ∈ signedDegree K Node (d : Int) := by
      rw [signedDegree_nat]
      exact hf
    have hh := annihilator_degree c0 hc0 i a hf'
    rw [signedDegree_shift] at hh
    rw [hq]
    exact hh
  · intro i μ d f hf
    have hf' : f ∈ signedDegree K Node (d : Int) := by
      rw [signedDegree_nat]
      exact hf
    constructor
    · have hh : NgeCanonicalFock.schur i μ * f ∈ signedDegree K Node
          ((μ.card : Int) + (d : Int)) :=
        MvPolynomial.IsWeightedHomogeneous.mul (schur_degree (K := K) i μ) hf'
      rw [add_comm, ← Nat.cast_add, signedDegree_nat] at hh
      exact hh
    · have hh := annihilate_degree c0 hc0 i μ hf'
      rw [signedDegree_shift] at hh
      rw [han]
      exact hh
  · intro c
    have hcontents : contents c = NgeCanonicalFock.contents c := by
      rfl
    simp only [vector, hcontents]
    exact vector_degree c
      (fun k => (((t ^ (-depth c k)) : Kˣ) : K) * phi c k ((t : K) ^ (2 : Nat)))
      (fun μ => theta μ ((t : K) ^ ε.val))
  · intro i
    refine ⟨(NgeCanonicalFock.sigma t c0 n i).restrict
      (sigma_degree t c0 hc0 n i), ?_⟩
    intro f
    exact (hsig i f.val).symm)

#print axioms CanonicalAllSizeFockShiftIdentities

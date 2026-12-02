import Mathlib.Basic.Complex.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.Units
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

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
  obtain ⟨j, m⟩ := v
  simp [complete]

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
  split_ifs <;> simp [smul_mul_assoc, annihilator]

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

end
end NgeCanonicalFock

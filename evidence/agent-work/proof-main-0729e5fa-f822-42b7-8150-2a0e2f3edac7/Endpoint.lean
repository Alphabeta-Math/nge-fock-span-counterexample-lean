import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Perm
import Proofs.OneSidedTableauCosetRepresentatives
import FockCounterexample.EligibleLinearGroupDotLabel

set_option maxHeartbeats 2000000

open scoped BigOperators
open Finset

namespace GaussianSamplingAux

noncomputable section

abbrev Q := Polynomial Int

def invs {m h : Nat} (w : Fin m → Fin h) : Finset (Fin m × Fin m) :=
  univ.filter fun p => p.1 < p.2 ∧ w p.2 < w p.1

abbrev inv {m h : Nat} (w : Fin m → Fin h) := (invs w).card

def fiber {m h : Nat} (w : Fin m → Fin h) (a : Fin h) : Finset (Fin m) :=
  univ.filter fun i => w i = a

@[simp] theorem mem_fiber {m h : Nat} (w : Fin m → Fin h) (a : Fin h) (i : Fin m) :
    i ∈ fiber w a ↔ w i = a := by simp [fiber]

def words (m h : Nat) (s : Fin h → Nat) : Finset (Fin m → Fin h) :=
  univ.filter fun w => ∀ a, (fiber w a).card = s a

abbrev Word (m h : Nat) (s : Fin h → Nat) := ↥(words m h s)

theorem card_fiber {m h : Nat} {s : Fin h → Nat} (w : Word m h s) (a : Fin h) :
    (fiber w.val a).card = s a :=
  (mem_filter.mp w.property).2 a

def weight {m h : Nat} (w : Fin m → Fin h) : Q := Polynomial.X ^ inv w

def multi (m h : Nat) (s : Fin h → Nat) : Q := ∑ w ∈ words m h s, weight w

def binary (y z : Nat) : Fin 2 → Nat := Fin.cases z (fun _ : Fin 1 => y - z)

@[simp] theorem binary_zero (y z : Nat) : binary y z 0 = z := rfl
@[simp] theorem binary_one (y z : Nat) : binary y z 1 = y - z := rfl

abbrev gauss (y z : Nat) := multi y 2 (binary y z)

def factorial (r : Nat) : Q :=
  ∏ a ∈ range r, ∑ b ∈ range (a + 1), (Polynomial.X : Q) ^ b

def rectangles (y z : Nat) : Finset (Fin z → Fin (y - z + 1)) :=
  univ.filter fun rows => ∀ i j, i ≤ j → rows j ≤ rows i

theorem two_cases (a : Fin 2) : a = 0 ∨ a = 1 := by omega

theorem card_fibers {m h : Nat} (w : Fin m → Fin h) :
    (∑ a, (fiber w a).card) = m := by
  unfold fiber
  rw [← card_eq_sum_card_fiberwise (s := univ) (fun i _ => mem_univ (w i))]
  simp

theorem binary_word {y z : Nat} (w : Fin y → Fin 2) (hw : (fiber w 0).card = z) :
    w ∈ words y 2 (binary y z) := by
  have hs := card_fibers w
  rw [Fin.sum_univ_two, hw] at hs
  refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
  rcases two_cases a with rfl | rfl
  · simpa using hw
  · rw [binary_one]; omega

-- The zero-based formula uses the number of positions strictly before a zero.
theorem inv_binary {y z : Nat} (w : Word y 2 (binary y z)) :
    inv w.val =
      ∑ i : Fin z, (((fiber w.val 0).orderIsoOfFin (by simpa using card_fiber w 0) i).val.val
        - i.val) := by
  let O := fiber w.val 0
  have hO : O.card = z := by simpa [O] using card_fiber w 0
  let e := O.orderIsoOfFin hO
  change inv w.val = ∑ i : Fin z, ((e i).val.val - i.val)
  let assign : Fin y × Fin y → Fin y := Prod.snd
  have maps : ∀ p ∈ invs w.val, assign p ∈ O := by
    intro p hp
    have hi := (mem_filter.mp hp).2.2
    have hz : w.val p.2 = 0 := by omega
    simpa [assign, O] using hz
  rw [show inv w.val = ∑ j ∈ O, ((invs w.val).filter (fun p => assign p = j)).card
        from card_eq_sum_card_fiberwise maps, ← sum_attach, attach_eq_univ]
  symm
  apply Fintype.sum_equiv e.toEquiv
  intro i
  symm
  let j := (e i).val
  have hj : w.val j = 0 := (mem_fiber _ _ _).mp (e i).property
  have hcard : (((invs w.val).filter fun p => assign p = j).card) =
      ((Iio j).filter fun k => w.val k ≠ 0).card := by
    apply card_bij (fun p _ => p.1)
    · intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      have hp' := (mem_filter.mp hp).2
      change p.2 = j at he
      rw [he, hj] at hp'
      exact mem_filter.mpr ⟨mem_Iio.mpr hp'.1, by omega⟩
    · intro p hp p' hp' hh
      have h₂ : p.2 = j := (mem_filter.mp hp).2
      have h₂' : p'.2 = j := (mem_filter.mp hp').2
      exact Prod.ext hh (h₂.trans h₂'.symm)
    · intro k hk
      obtain ⟨hk, hk'⟩ := mem_filter.mp hk
      refine ⟨(k,j), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩, rfl⟩
      exact ⟨mem_Iio.mp hk, by
        change w.val j < w.val k
        rw [hj]
        exact lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hk')⟩
  have before : ((Iio j).filter fun k => w.val k = 0).card = i.val := by
    rw [← Fin.card_Iio i]
    apply card_bij (fun k hk => e.symm ⟨k, (mem_fiber _ _ _).mpr (mem_filter.mp hk).2⟩)
    · intro k hk
      apply mem_Iio.mpr
      apply e.lt_iff_lt.mp
      rw [e.apply_symm_apply]
      change k < j
      exact mem_Iio.mp (mem_filter.mp hk).1
    · intro k hk k' hk' hh
      exact congrArg Subtype.val (e.symm.injective hh)
    · intro l hl
      have hl' : (e l).val < j := e.strictMono (mem_Iio.mp hl)
      refine ⟨(e l).val, mem_filter.mpr ⟨mem_Iio.mpr hl', ?_⟩, e.symm_apply_apply l⟩
      exact (mem_fiber _ _ _).mp (e l).property
  have htotal := card_filter_add_card_filter_not (s := Iio j) (p := fun k => w.val k = 0)
  rw [before, Fin.card_Iio] at htotal
  change ((invs w.val).filter fun p => assign p = j).card = j.val - i.val
  rw [hcard]
  have htotal' : i.val + ((Iio j).filter fun k => w.val k ≠ 0).card = j.val := htotal
  omega

theorem strict_gain {z y : Nat} {e : Fin z → Fin y} (he : StrictMono e)
    (i j : Fin z) (hij : i ≤ j) :
    (e i).val + (j.val - i.val) ≤ (e j).val := by
  suffices H : ∀ k (j : Fin z), j.val = i.val + k → (e i).val + k ≤ (e j).val by
    have h : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
    exact H _ _ h.symm
  intro k
  induction k with
  | zero =>
    intro j hj
    have h : j = i := Fin.ext (by omega)
    subst j
    simp
  | succ k ih =>
    intro j hj
    let l : Fin z := ⟨i.val + k, by have := j.isLt; omega⟩
    have hlt : l < j := by change i.val + k < j.val; omega
    have hl := ih l rfl
    have ht : (e l).val < (e j).val := he hlt
    omega

theorem strict_diff {z y : Nat} {e : Fin z → Fin y} (he : StrictMono e) (hy : z ≤ y) :
    (∀ i, i.val ≤ (e i).val) ∧
    (∀ i, (e i).val - i.val ≤ y - z) ∧
    Monotone (fun i => (e i).val - i.val) := by
  have hlow (i : Fin z) : i.val ≤ (e i).val := by
    let zero : Fin z := ⟨0, by have := i.isLt; omega⟩
    have h := strict_gain he zero i (Nat.zero_le _)
    change (e zero).val + (i.val - 0) ≤ (e i).val at h
    omega
  refine ⟨hlow, ?_, ?_⟩
  · intro i
    let last : Fin z := ⟨z - 1, by have := i.isLt; omega⟩
    have hil : i ≤ last := by change i.val ≤ z - 1; omega
    have h := strict_gain he i last hil
    change (e i).val + (z - 1 - i.val) ≤ (e last).val at h
    have := (e last).isLt
    omega
  · intro i j hij
    have h := strict_gain he i j hij
    have hi := hlow i
    have hj := hlow j
    change i.val ≤ j.val at hij
    change (e i).val - i.val ≤ (e j).val - j.val
    omega

def zeroPos {y z : Nat} (w : Word y 2 (binary y z)) : Fin z ↪o Fin y :=
  (fiber w.val 0).orderEmbOfFin (by simpa using card_fiber w 0)

def toRect {y z : Nat} (hy : z ≤ y) (w : Word y 2 (binary y z)) :
    ↥(rectangles y z) := by
  have h := strict_diff (zeroPos w).strictMono hy
  let f (i : Fin z) : Fin (y - z + 1) :=
    ⟨(zeroPos w i.rev).val - i.rev.val, Nat.lt_succ_of_le (h.2.1 _)⟩
  refine ⟨f, mem_filter.mpr ⟨mem_univ _, fun i j hij => ?_⟩⟩
  exact h.2.2 (Fin.rev_le_rev.mpr hij)

def fromRectPos {y z : Nat} (hy : z ≤ y) (r : ↥(rectangles y z)) :
    Fin z ↪o Fin y := by
  let f (i : Fin z) : Fin y := ⟨i.val + (r.val i.rev).val, by
    have hi := i.isLt
    have hr := (r.val i.rev).isLt
    omega⟩
  refine OrderEmbedding.ofStrictMono f ?_
  intro i j hij
  have h := (mem_filter.mp r.property).2 j.rev i.rev (Fin.rev_le_rev.mpr hij.le)
  change (r.val i.rev).val ≤ (r.val j.rev).val at h
  change i.val + (r.val i.rev).val < j.val + (r.val j.rev).val
  change i.val < j.val at hij
  omega

def fromRect {y z : Nat} (hy : z ≤ y) (r : ↥(rectangles y z)) :
    Word y 2 (binary y z) := by
  let S := (univ : Finset (Fin z)).map (fromRectPos hy r).toEmbedding
  let w (j : Fin y) : Fin 2 := if j ∈ S then 0 else 1
  have hf : fiber w 0 = S := by ext j; by_cases h : j ∈ S <;> simp [w, h]
  exact ⟨w, binary_word w (by simp [hf, S])⟩

theorem fromRect_zero {y z : Nat} (hy : z ≤ y) (r : ↥(rectangles y z)) (j : Fin y) :
    (fromRect hy r).val j = 0 ↔ ∃ i, fromRectPos hy r i = j := by
  change (if j ∈ (univ : Finset (Fin z)).map (fromRectPos hy r).toEmbedding then
    (0 : Fin 2) else 1) = 0 ↔ _
  simp only [ite_eq_left_iff, one_ne_zero, imp_false, not_not, mem_map, mem_univ, true_and]
  rfl

theorem rect_pos_round_trip {y z : Nat} (hy : z ≤ y) (r : ↥(rectangles y z)) :
    zeroPos (fromRect hy r) = fromRectPos hy r := by
  symm
  apply orderEmbOfFin_unique'
  intro x
  exact (mem_fiber _ _ _).mpr ((fromRect_zero hy r _).mpr ⟨x, rfl⟩)

def rectEquiv {y z : Nat} (hy : z ≤ y) :
    Word y 2 (binary y z) ≃ ↥(rectangles y z) where
  toFun := toRect hy
  invFun := fromRect hy
  left_inv w := by
    have pos : fromRectPos hy (toRect hy w) = zeroPos w := by
      apply RelEmbedding.ext
      intro i
      apply Fin.ext
      change i.val + ((zeroPos w i.rev.rev).val - i.rev.rev.val) = (zeroPos w i).val
      rw [Fin.rev_rev]
      exact Nat.add_sub_of_le ((strict_diff (zeroPos w).strictMono hy).1 i)
    apply Subtype.ext
    funext j
    have h : (fromRect hy (toRect hy w)).val j = 0 ↔ w.val j = 0 := by
      rw [fromRect_zero, pos, ← mem_fiber]
      change j ∈ Set.range (zeroPos w) ↔ j ∈ fiber w.val 0
      rw [show Set.range (zeroPos w) = (fiber w.val 0 : Set (Fin y)) by
        exact range_orderEmbOfFin _ _]
      rfl
    rcases two_cases ((fromRect hy (toRect hy w)).val j) with h₁ | h₁ <;>
      rcases two_cases (w.val j) with h₂ | h₂ <;> simp_all
  right_inv r := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    change (zeroPos (fromRect hy r) i.rev).val - i.rev.val = (r.val i).val
    rw [rect_pos_round_trip]
    change i.rev.val + (r.val i.rev.rev).val - i.rev.val = (r.val i).val
    simp

-- Reversing the zero-based rank differences makes the rectangle rows
-- weakly decreasing without changing their total area.
theorem gaussian_rectangle {y z : Nat} (hy : z ≤ y) :
    gauss y z = ∑ r ∈ rectangles y z, (Polynomial.X : Q) ^ (∑ i, (r i).val) := by
  unfold gauss multi
  rw [← sum_attach, ← sum_attach (s := rectangles y z), attach_eq_univ, attach_eq_univ]
  apply Fintype.sum_equiv (rectEquiv hy)
  intro w
  unfold weight
  congr 1
  rw [inv_binary]
  apply Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin z))
  intro i
  change (zeroPos w i).val - i.val = (zeroPos w i.rev.rev).val - i.rev.rev.val
  rw [Fin.rev_rev]


def prev {h : Nat} (s : Fin h → Nat) (a : Fin h) : Nat := ∑ k ∈ Iio a, s k
def upto {h : Nat} (s : Fin h → Nat) (a : Fin h) : Nat := ∑ k ∈ Iic a, s k

theorem upto_eq {h : Nat} (s : Fin h → Nat) (a : Fin h) :
    upto s a = prev s a + s a := by
  have he : Iic a = insert a (Iio a) := by
    ext x
    simp only [mem_Iic, mem_insert, mem_Iio]
    exact le_iff_eq_or_lt
  rw [upto, he, sum_insert (by simp), prev, add_comm]

theorem upto_le_prev {h : Nat} (s : Fin h → Nat) {a b : Fin h} (hab : a < b) :
    upto s a ≤ prev s b :=
  sum_le_sum_of_subset (fun _ hx => mem_Iio.mpr ((mem_Iic.mp hx).trans_lt hab))

theorem upto_le_total {h : Nat} (s : Fin h → Nat) (a : Fin h) :
    upto s a ≤ ∑ k, s k := sum_le_sum_of_subset (subset_univ _)

def block {m h : Nat} (s : Fin h → Nat) (a : Fin h) : Set (Fin m) :=
  {i | prev s a ≤ i.val ∧ i.val < upto s a}

theorem ordered_blocks {m h : Nat} {s : Fin h → Nat} {a b : Fin h} {i j : Fin m}
    (hab : a < b) (hi : i ∈ block s a) (hj : j ∈ block s b) : i < j := by
  show i.val < j.val
  exact lt_of_lt_of_le hi.2 ((upto_le_prev s hab).trans hj.1)

theorem block_unique {m h : Nat} {s : Fin h → Nat} {a b : Fin h} {i : Fin m}
    (ha : i ∈ block s a) (hb : i ∈ block s b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (lt_irrefl i (ordered_blocks hab ha hb)).elim
  · exact hab
  · exact (lt_irrefl i (ordered_blocks hab hb ha)).elim

theorem upto_last {h : Nat} (s : Fin (h + 1) → Nat) :
    upto s (Fin.last h) = ∑ k, s k := by
  unfold upto
  congr
  ext a
  simp [Fin.le_last]

theorem prev_last {h : Nat} (s : Fin (h + 1) → Nat) :
    prev s (Fin.last h) = ∑ k : Fin h, s k.castSucc := by
  have he : (Iio (Fin.last h)) = univ.map (Fin.castSuccEmb (n := h)) := by
    ext a
    simp only [mem_Iio, mem_map, mem_univ, true_and, Fin.castSuccEmb_apply]
    constructor
    · intro ha
      exact ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
    · rintro ⟨b, rfl⟩
      exact b.isLt
  simp [prev, he]

theorem block_cover {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m) (i : Fin m) :
    ∃ a, i ∈ block s a := by
  induction h generalizing m with
  | zero =>
    have hm : m = 0 := by simpa using hs.symm
    subst m
    exact Fin.elim0 i
  | succ h ih =>
    by_cases hi : i.val < prev s (Fin.last h)
    · let m' := prev s (Fin.last h)
      let s' (a : Fin h) := s a.castSucc
      obtain ⟨a, ha⟩ := ih (s := s') (m := m') (prev_last s).symm ⟨i.val, hi⟩
      refine ⟨a.castSucc, ?_⟩
      change prev s a.castSucc ≤ i.val ∧ i.val < upto s a.castSucc
      rw [prev, upto, Fin.sum_Iio_castSucc, Fin.sum_Iic_castSucc]
      exact ha
    · refine ⟨Fin.last h, Nat.le_of_not_gt hi, ?_⟩
      rw [upto_last, hs]
      exact i.isLt

def blockIso {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m) (a : Fin h) :
    Fin (s a) ≃o ↥(block (m := m) s a) := by
  have hu : upto s a ≤ m := (upto_le_total s a).trans_eq hs
  have he := upto_eq s a
  let f (j : Fin (s a)) : ↥(block (m := m) s a) :=
    ⟨⟨prev s a + j.val, by have := j.isLt; omega⟩, by
      change prev s a ≤ prev s a + j.val ∧ prev s a + j.val < upto s a
      have := j.isLt
      omega⟩
  let g (j : ↥(block (m := m) s a)) : Fin (s a) :=
    ⟨j.val.val - prev s a, by
      have hj := j.property
      change prev s a ≤ j.val.val ∧ j.val.val < upto s a at hj
      omega⟩
  refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
  · intro j
    apply Fin.ext
    dsimp [g, f]
    omega
  · intro j
    apply Subtype.ext
    apply Fin.ext
    have hj := j.property.1
    change prev s a ≤ j.val.val at hj
    dsimp [g, f]
    omega
  · intro i j
    change prev s a + i.val ≤ prev s a + j.val ↔ i.val ≤ j.val
    omega

def origin {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m) (i : Fin m) : Fin h :=
  (block_cover hs i).choose

theorem origin_mem {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m) (i : Fin m) :
    i ∈ block s (origin hs i) := (block_cover hs i).choose_spec

theorem origin_eq {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m)
    (i : Fin m) (a : Fin h) : origin hs i = a ↔ i ∈ block s a := by
  constructor
  · rintro rfl
    exact origin_mem hs i
  · exact block_unique (origin_mem hs i)

def permWord {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m)
    (w : Equiv.Perm (Fin m)) : Word m h s := by
  refine ⟨origin hs ∘ w, mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩⟩
  rw [← Fintype.card_coe]
  let e : ↥(fiber (origin hs ∘ w) a) ≃ ↥(block (m := m) s a) :=
    Equiv.subtypeEquiv w (fun i => by simp [origin_eq])
  simpa using Fintype.card_congr (e.trans (blockIso hs a).symm.toEquiv)


theorem word_positive {m h : Nat} {s : Fin h → Nat} (w : Word m h s) (i : Fin m) :
    0 < s (w.val i) := by
  rw [← card_fiber w (w.val i)]
  exact card_pos.mpr ⟨i, (mem_fiber _ _ _).mpr rfl⟩

-- The supplier uses natural tokens and nonempty rows. The transport preserves
-- the order of token values, and deleting empty rows preserves the word alphabet.
def tokenIso (m : Nat) : Fin m ≃o ↥(range m) where
  toFun i := ⟨i.val, mem_range.mpr i.isLt⟩
  invFun i := ⟨i.val, mem_range.mp i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem singleton_support_trivial {X : Finset Nat} (x : ↥X) :
    (Equiv.Perm.ofSubtype (p := fun y : ↥X => y ∈ ({x} : Finset ↥X))).range = ⊥ := by
  classical
  apply le_antisymm ?_ bot_le
  intro g hg
  rw [Equiv.Perm.mem_range_ofSubtype_iff] at hg
  rw [Subgroup.mem_bot]
  apply Equiv.Perm.ext
  intro y
  by_contra h
  have hy : y = x := mem_singleton.mp (hg (Equiv.Perm.mem_support.mpr h))
  have hgy : g y = x := mem_singleton.mp (hg (Equiv.Perm.mem_support.mpr (fun hh =>
    h (g.injective hh))))
  exact h (hgy.trans hy.symm)

-- Use the rank formula in the owner's OneSidedTableauCosetRepresentatives
-- at e365e037251b6961dd46aad7dd37066d28745dcf on the indicator matrices.
-- The staged pins and hashes, original successful build receipt, and import
-- axiom audit are in evidence/owner-tableau-reuse/{manifest.json,
-- original-compile-receipt.json,Audit.log}. The endpoint has a stabilizer
-- presentation of the Young subgroup, so the proof checks its coset relation
-- using pointwise block preservation after transporting the representative.
theorem sortedRep_exists {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m) :
    ∃ rep : Word m h s → Equiv.Perm (Fin m),
      (∀ w i, rep w i ∈ block s (w.val i)) ∧
      (∀ w i j, i < j → w.val i = w.val j → rep w i < rep w j) := by
  classical
  let X := range m
  let T := tokenIso m
  let D := (univ : Finset (Fin h)).filter fun a => 0 < s a
  let E := D.orderIsoOfFin rfl
  let a (i : Fin D.card) : Fin h := (E i).val
  have a_inj : Function.Injective a := fun _ _ he => E.injective (Subtype.ext he)
  have a_mem (i : Fin D.card) : 0 < s (a i) := (mem_filter.mp (E i).property).2
  have a_find (c : Fin h) (hc : 0 < s c) : ∃ i, a i = c := by
    let x : ↥D := ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
    exact ⟨E.symm x, congrArg Subtype.val (E.apply_symm_apply x)⟩
  let A (i : Fin D.card) : Finset ↥X := univ.filter fun x => T.symm x ∈ block s (a i)
  let B (j : Fin m) : Finset ↥X := {T j}
  have Amem (i : Fin D.card) (x : ↥X) : x ∈ A i ↔ T.symm x ∈ block s (a i) := by
    simp [A]
  have A_card (i : Fin D.card) : (A i).card = s (a i) := by
    let e : ↥(A i) ≃ ↥(block (m := m) s (a i)) :=
      Equiv.subtypeEquiv T.symm.toEquiv (Amem i)
    rw [← Fintype.card_coe]
    simpa using Fintype.card_congr (e.trans (blockIso hs (a i)).symm.toEquiv)
  have An (i : Fin D.card) : (A i).Nonempty := card_pos.mp (by rw [A_card]; exact a_mem i)
  have Ad : Pairwise (fun i i' => Disjoint (A i) (A i')) := by
    intro i i' hn
    apply disjoint_left.mpr
    intro x hx hx'
    exact hn (a_inj (block_unique ((Amem i x).mp hx) ((Amem i' x).mp hx')))
  have Ac (x : ↥X) : ∃ i, x ∈ A i := by
    obtain ⟨c, hc⟩ := block_cover hs (T.symm x)
    obtain ⟨i, hi⟩ := a_find c (by
      have hl := hc.1
      have hu := hc.2
      rw [upto_eq] at hu
      omega)
    exact ⟨i, (Amem i x).mpr (by simpa only [hi] using hc)⟩
  have Bd : Pairwise (fun j j' => Disjoint (B j) (B j')) := by
    intro j j' hn
    exact disjoint_singleton.mpr (fun he => hn (T.injective he))
  have Bc (x : ↥X) : ∃ j, x ∈ B j := ⟨T.symm x, by simp [B]⟩
  have Hbot : (⨆ j : Fin m, (Equiv.Perm.ofSubtype
      (p := fun x : ↥X => x ∈ B j)).range) = ⊥ := by
    apply le_antisymm (iSup_le fun j => ?_) bot_le
    exact le_of_eq (singleton_support_trivial (T j))
  obtain ⟨representative, rank_formula, _, _⟩ :=
    OneSidedTableauCosetRepresentatives X D.card m A B An (fun _ => card_singleton _)
      Ad Bd Ac Bc Hbot
  let mat (w : Word m h s) : Fin D.card → Fin m → Nat :=
    fun i j => if w.val j = a i then 1 else 0
  have mat_entry (w : Word m h s) (i : Fin D.card) (j : Fin m) :
      0 < mat w i j ↔ w.val j = a i := by
    by_cases he : w.val j = a i <;> simp [mat, he]
  have mat_row (w : Word m h s) (i : Fin D.card) : ∑ j, mat w i j = (A i).card := by
    rw [A_card, ← card_fiber w (a i), card_eq_sum_ones]
    change (∑ j : Fin m, if w.val j = a i then 1 else 0) = _
    rw [sum_ite]
    simp [fiber]
  have mat_col (w : Word m h s) (j : Fin m) : ∑ i, mat w i j = (B j).card := by
    obtain ⟨i, hi⟩ := a_find (w.val j) (word_positive w j)
    have hsum : ∑ k, mat w k j = mat w i j := by
      apply sum_eq_single i
      · intro k _ hk
        have hne : w.val j ≠ a k := fun he => hk (a_inj (he.symm.trans hi.symm))
        simp [mat, hne]
      · simp
    rw [hsum]
    simp [mat, hi, B]
  let R (w : Word m h s) : {M : Fin D.card → Fin m → Nat //
      (∀ i, ∑ j, M i j = (A i).card) ∧ (∀ j, ∑ i, M i j = (B j).card)} :=
    ⟨mat w, mat_row w, mat_col w⟩
  let y (j : Fin m) : ↥(B j) := ⟨T j, mem_singleton_self _⟩
  let rep (w : Word m h s) := (T.symm.toEquiv.permCongr) (representative (R w))
  have rep_row (w : Word m h s) (j : Fin m) :
      ∃ i, ∃ x : ↥(A i), representative (R w) (T j) = x.val ∧
        w.val j = a i ∧
        (((A i).orderIsoOfFin rfl).symm x).val = ∑ k ∈ Iio j, mat w i k := by
    obtain ⟨i, hi⟩ := Ac (representative (R w) (T j))
    let x : ↥(A i) := ⟨representative (R w) (T j), hi⟩
    obtain ⟨k, hk, _⟩ := (rank_formula (R w) i j x (y j)).mp rfl
    have hp : 0 < mat w i j := Nat.zero_lt_of_lt k.isLt
    have hw := (mat_entry w i j).mp hp
    have hk0 : k.val = 0 := by
      have ht : k.val < mat w i j := k.isLt
      simpa [mat, hw] using ht
    refine ⟨i, x, rfl, hw, ?_⟩
    change (((A i).orderIsoOfFin rfl).symm x).val =
      (∑ l ∈ Iio j, mat w i l) + k.val at hk
    simpa only [hk0, add_zero] using hk
  refine ⟨rep, ?_, ?_⟩
  · intro w j
    obtain ⟨i, x, hx, hw, _⟩ := rep_row w j
    change T.symm (representative (R w) (T j)) ∈ block s (w.val j)
    rw [hx, hw]
    exact (Amem i x).mp x.property
  · intro w j k hjk hsame
    obtain ⟨i, x, hx, hwi, hxi⟩ := rep_row w j
    obtain ⟨i', x', hx', hwi', hxi'⟩ := rep_row w k
    have hii : i' = i := a_inj (hwi'.symm.trans (hsame.symm.trans hwi))
    subst i'
    have hlt : (((A i).orderIsoOfFin rfl).symm x).val <
        (((A i).orderIsoOfFin rfl).symm x').val := by
      rw [hxi, hxi']
      exact sum_lt_sum_of_subset (Iio_subset_Iio hjk.le) (mem_Iio.mpr hjk)
        (by simp) ((mat_entry w i j).mpr hwi) (fun _ _ _ => Nat.zero_le _)
    change T.symm (representative (R w) (T j)) < T.symm (representative (R w) (T k))
    rw [hx, hx']
    exact T.symm.strictMono (((A i).orderIsoOfFin rfl).symm.lt_iff_lt.mp hlt)


def positionIso {m h : Nat} {s : Fin h → Nat} (w : Word m h s) (a : Fin h) :
    Fin (s a) ≃o ↥(fiber w.val a) := (fiber w.val a).orderIsoOfFin (card_fiber w a)

def sourceSlots {m h : Nat} {s : Fin h → Nat} (w : Word m h s) :
    (Σ a, Fin (s a)) ≃ Fin m :=
  (Equiv.sigmaCongrRight fun a => (positionIso w a).toEquiv.trans
    (Equiv.subtypeEquiv (Equiv.refl (Fin m)) fun _ => mem_fiber _ _ _)).trans
    (Equiv.sigmaFiberEquiv w.val)

def targetSlots {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m) :
    (Σ a, Fin (s a)) ≃ Fin m :=
  (Equiv.sigmaCongrRight fun a => (blockIso hs a).toEquiv.trans
    (Equiv.subtypeEquiv (Equiv.refl (Fin m)) fun i => (origin_eq hs i a).symm)).trans
    (Equiv.sigmaFiberEquiv (origin hs))

theorem source_apply {m h : Nat} {s : Fin h → Nat} (w : Word m h s)
    (a : Fin h) (i : Fin (s a)) :
    sourceSlots w ⟨a,i⟩ = (positionIso w a i).val := rfl

theorem target_apply {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m)
    (a : Fin h) (i : Fin (s a)) :
    targetSlots hs ⟨a,i⟩ = (blockIso hs a i).val := rfl

-- In the manuscript's w = p ∘ d, the value permutation p is expressed
-- here in each block's ranks. The sorted d sends the source ranks to the
-- same target ranks, so the two rank transports recover the restriction of p.
def internal {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m)
    (p : Equiv.Perm (Fin m)) (a : Fin h) : Equiv.Perm (Fin (s a)) :=
  (positionIso (permWord hs p) a).toEquiv.trans
    ((Equiv.subtypeEquiv p (fun i => by simp [permWord, origin_eq])).trans
      (blockIso hs a).symm.toEquiv)

theorem internal_apply {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m)
    (p : Equiv.Perm (Fin m)) (a : Fin h) (i : Fin (s a)) :
    p (sourceSlots (permWord hs p) ⟨a,i⟩) = targetSlots hs ⟨a, internal hs p a i⟩ := by
  rw [source_apply, target_apply]
  let b : ↥(block (m := m) s a) := ⟨p (positionIso (permWord hs p) a i).val,
    (origin_eq hs _ a).mp ((mem_fiber (permWord hs p).val _ _).mp
      (positionIso (permWord hs p) a i).property)⟩
  change b.val = ((blockIso hs a) ((blockIso hs a).symm b)).val
  exact congrArg Subtype.val ((blockIso hs a).apply_symm_apply b).symm

def assemble {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m)
    (w : Word m h s) (u : ∀ a, Equiv.Perm (Fin (s a))) : Equiv.Perm (Fin m) :=
  (sourceSlots w).symm.trans ((Equiv.sigmaCongrRight u).trans (targetSlots hs))

theorem assemble_at {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m)
    (w : Word m h s) (u : ∀ a, Equiv.Perm (Fin (s a))) (a : Fin h) (i : Fin (s a)) :
    assemble hs w u (sourceSlots w ⟨a,i⟩) = targetSlots hs ⟨a,u a i⟩ := by
  simp [assemble, Equiv.sigmaCongrRight]

def permutation_decomposes {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m) :
    Equiv.Perm (Fin m) ≃ (Word m h s × (∀ a, Equiv.Perm (Fin (s a)))) where
  toFun p := (permWord hs p, internal hs p)
  invFun pair := assemble hs pair.1 pair.2
  left_inv p := by
    apply Equiv.Perm.ext
    intro i
    obtain ⟨⟨a,k⟩, rfl⟩ := (sourceSlots (permWord hs p)).surjective i
    rw [assemble_at, internal_apply]
  right_inv pair := by
    obtain ⟨w,u⟩ := pair
    let p := assemble hs w u
    suffices he : permWord hs p = w by
      change (permWord hs p, internal hs p) = (w,u)
      refine Prod.ext he ?_
      funext a
      apply Equiv.Perm.ext
      intro i
      have H := internal_apply hs p a i
      rw [he, show p = assemble hs w u by rfl, assemble_at] at H
      exact (eq_of_heq (Sigma.mk.inj_iff.mp ((targetSlots hs).injective H)).2).symm
    apply Subtype.ext
    funext i
    obtain ⟨⟨a,k⟩, rfl⟩ := (sourceSlots w).surjective i
    change origin hs (p (sourceSlots w ⟨a,k⟩)) = w.val (sourceSlots w ⟨a,k⟩)
    rw [assemble_at, source_apply, target_apply]
    exact ((origin_eq hs _ a).mpr (blockIso hs a (u a k)).property).trans
      (((mem_fiber _ _ _).mp (positionIso w a k).property).symm)


theorem word_inverse {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m)
    (p : Equiv.Perm (Fin m)) {a b : Fin m}
    (hne : (permWord hs p).val a ≠ (permWord hs p).val b) :
    p a < p b ↔ (permWord hs p).val a < (permWord hs p).val b := by
  have hpa := origin_mem hs (p a)
  have hpb := origin_mem hs (p b)
  constructor
  · intro hp
    exact lt_of_not_ge (fun he => (not_lt_of_ge hp.le)
      (ordered_blocks (lt_of_le_of_ne he (Ne.symm hne)) hpb hpa))
  · intro hp
    exact ordered_blocks hp hpa hpb

def sameInversions {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m)
    (p : Equiv.Perm (Fin m)) : Finset (Fin m × Fin m) :=
  (invs p.toFun).filter fun ij => (permWord hs p).val ij.1 = (permWord hs p).val ij.2

theorem within_count {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m)
    (p : Equiv.Perm (Fin m)) (a : Fin h) :
    ((sameInversions hs p).filter fun ij => (permWord hs p).val ij.1 = a).card =
      inv (internal hs p a).toFun := by
  let w := permWord hs p
  let e := positionIso w a
  let t := blockIso hs a
  let u := internal hs p a
  have eval (i : Fin (s a)) : p (e i).val = (t (u i)).val := internal_apply hs p a i
  symm
  apply card_bij (fun ij _ => ((e ij.1).val, (e ij.2).val))
  · intro ij h
    have hi := (mem_filter.mp h).2
    have hf (i : Fin (s a)) : w.val (e i).val = a := (mem_fiber _ _ _).mp (e i).property
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
    · change (e ij.1).val < (e ij.2).val ∧ p (e ij.2).val < p (e ij.1).val
      rw [eval, eval]
      exact ⟨e.strictMono hi.1, t.strictMono hi.2⟩
    · exact (hf _).trans (hf _).symm
    · exact hf _
  · intro ij _ ij' _ he
    exact Prod.ext (e.injective (Subtype.ext (congrArg Prod.fst he)))
      (e.injective (Subtype.ext (congrArg Prod.snd he)))
  · intro ij hj
    obtain ⟨hj, ha⟩ := mem_filter.mp hj
    obtain ⟨hj, hab⟩ := mem_filter.mp hj
    have hi := (mem_filter.mp hj).2
    let i : ↥(fiber w.val a) := ⟨ij.1, (mem_fiber _ _ _).mpr ha⟩
    let j : ↥(fiber w.val a) := ⟨ij.2, (mem_fiber _ _ _).mpr (hab.symm.trans ha)⟩
    let ii := e.symm i
    let jj := e.symm j
    have ei : e ii = i := e.apply_symm_apply i
    have ej : e jj = j := e.apply_symm_apply j
    refine ⟨(ii,jj), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · change ii < jj ∧ u jj < u ii
      refine ⟨e.lt_iff_lt.mp (by rw [ei, ej]; exact hi.1), t.lt_iff_lt.mp ?_⟩
      change (t (u jj)).val < (t (u ii)).val
      rw [← eval, ← eval, ei, ej]
      exact hi.2
    · change ((e ii).val, (e jj).val) = ij
      rw [ei, ej]

theorem length_decomp {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m)
    (p : Equiv.Perm (Fin m)) :
    inv p.toFun = inv (permWord hs p).val + ∑ a, inv (internal hs p a).toFun := by
  let w := permWord hs p
  have diff : ((invs p.toFun).filter fun ij => ¬ w.val ij.1 = w.val ij.2) = invs w.val := by
    ext ij
    simp only [invs, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hi, hp⟩, hn⟩
      exact ⟨hi, (word_inverse hs p (Ne.symm hn)).mp hp⟩
    · rintro ⟨hi, hw⟩
      exact ⟨⟨hi, (word_inverse hs p hw.ne).mpr hw⟩, hw.ne.symm⟩
  have H := card_filter_add_card_filter_not (s := invs p.toFun)
    (p := fun ij => w.val ij.1 = w.val ij.2)
  rw [diff, add_comm] at H
  have same : (sameInversions hs p).card =
      ∑ a, ((sameInversions hs p).filter fun ij => w.val ij.1 = a).card :=
    card_eq_sum_card_fiberwise (fun ij _ => mem_univ (w.val ij.1))
  change (invs p.toFun).card = (invs w.val).card + _
  rw [← H]
  change (invs w.val).card + (sameInversions hs p).card = _
  rw [same]
  congr 1
  exact sum_congr rfl (fun a _ => within_count hs p a)

def parabolic {m h : Nat} (s : Fin h → Nat) : Subgroup (Equiv.Perm (Fin m)) :=
  letI : MulAction (Equiv.Perm (Fin m)) (Set (Fin m)) := Set.mulActionSet
  ⨅ a, MulAction.stabilizer (Equiv.Perm (Fin m)) (block (m := m) s a)

theorem parabolic_mem {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m)
    (g : Equiv.Perm (Fin m)) :
    g ∈ parabolic (m := m) s ↔ ∀ i, origin hs (g i) = origin hs i := by
  let _ : MulAction (Equiv.Perm (Fin m)) (Set (Fin m)) := Set.mulActionSet
  unfold parabolic
  rw [Subgroup.mem_iInf]
  simp only [MulAction.mem_stabilizer_set]
  constructor
  · intro H i
    exact (origin_eq hs _ _).mpr ((H (origin hs i) i).mpr (origin_mem hs i))
  · intro H a i
    change g i ∈ block s a ↔ i ∈ block s a
    rw [← origin_eq hs, ← origin_eq hs, H i]

theorem same_coset {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m)
    (p q : Equiv.Perm (Fin m)) :
    QuotientGroup.rightRel (parabolic s) p q ↔ permWord hs p = permWord hs q := by
  rw [QuotientGroup.rightRel_apply, parabolic_mem hs]
  constructor
  · intro H
    apply Subtype.ext
    funext i
    have h := H (p i)
    change origin hs (q (p.symm (p i))) = origin hs (p i) at h
    rw [p.symm_apply_apply] at h
    exact h.symm
  · intro H i
    have h := congrArg (fun w : Word m h s => w.val (p⁻¹ i)) H
    change origin hs (p (p⁻¹ i)) = origin hs (q (p⁻¹ i)) at h
    change origin hs (p (p.symm i)) = origin hs (q (p.symm i)) at h
    rw [p.apply_symm_apply] at h
    exact h.symm

theorem inv_zero_mono {n : Nat} (p : Equiv.Perm (Fin n))
    (hp : inv p.toFun = 0) : StrictMono p := by
  intro i j hij
  by_contra hc
  have hne : p i ≠ p j := fun he => hij.ne (p.injective he)
  have hm : (i,j) ∈ invs p.toFun :=
    mem_filter.mpr ⟨mem_univ _, hij, lt_of_le_of_ne (le_of_not_gt hc) (Ne.symm hne)⟩
  exact (not_lt_of_ge (Nat.le_of_eq hp)) (card_pos.mpr ⟨_, hm⟩)

theorem mono_inv_zero {n : Nat} (p : Equiv.Perm (Fin n))
    (hp : StrictMono p) : inv p.toFun = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact (hp (mem_filter.mp hx).2.1).asymm ((mem_filter.mp hx).2.2)

theorem coset_minima {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m) :
    ∃ rep : Word m h s → Equiv.Perm (Fin m),
      (∀ w, (∀ i, rep w i ∈ block s (w.val i)) ∧ inv (rep w).toFun = inv w.val ∧
        ∀ p : Equiv.Perm (Fin m), QuotientGroup.rightRel (parabolic s) (rep w) p →
          inv (rep w).toFun ≤ inv p.toFun ∧
          (inv p.toFun = inv (rep w).toFun → p = rep w)) ∧
      (∀ p : Equiv.Perm (Fin m),
        ∃! w : Word m h s, QuotientGroup.rightRel (parabolic s) (rep w) p) := by
  obtain ⟨rep, rep_mem, rep_mono⟩ := sortedRep_exists hs
  have rep_origin (w : Word m h s) : permWord hs (rep w) = w :=
    Subtype.ext (funext fun i => (origin_eq hs _ _).mpr (rep_mem w i))
  have rep_internal (w : Word m h s) (a : Fin h) : internal hs (rep w) a = 1 := by
    have hm : StrictMono (internal hs (rep w) a) := by
      intro i j hij
      have hi := internal_apply hs (rep w) a i
      have hj := internal_apply hs (rep w) a j
      rw [rep_origin, source_apply, target_apply] at hi hj
      apply (blockIso hs a).lt_iff_lt.mp
      change (blockIso hs a (internal hs (rep w) a i)).val <
        (blockIso hs a (internal hs (rep w) a j)).val
      rw [← hi, ← hj]
      apply rep_mono w _ _ ((positionIso w a).strictMono hij)
      exact ((mem_fiber _ _ _).mp (positionIso w a i).property).trans
        (((mem_fiber _ _ _).mp (positionIso w a j).property).symm)
    exact Equiv.Perm.ext (fun _ => hm.apply_eq)
  have rep_inv (w : Word m h s) : inv (rep w).toFun = inv w.val := by
    rw [length_decomp hs (rep w), rep_origin]
    simp only [rep_internal]
    have hz (a : Fin h) : inv (1 : Equiv.Perm (Fin (s a))).toFun = 0 :=
      mono_inv_zero 1 strictMono_id
    simp only [hz, sum_const_zero, add_zero]
  refine ⟨rep, ?_, ?_⟩
  · intro w
    refine ⟨rep_mem w, rep_inv w, ?_⟩
    intro p hp
    have hword := ((same_coset hs _ _).mp hp).symm
    rw [rep_origin] at hword
    have hlen := length_decomp hs p
    rw [hword] at hlen
    rw [rep_inv, hlen]
    refine ⟨Nat.le_add_right _ _, fun H => ?_⟩
    have hzero (a : Fin h) : inv (internal hs p a).toFun = 0 := by
      have ht := single_le_sum (f := fun a => inv (internal hs p a).toFun)
        (fun _ _ => Nat.zero_le _) (mem_univ a)
      omega
    apply (permutation_decomposes hs).injective
    refine Prod.ext (hword.trans (rep_origin w).symm) ?_
    funext a
    change internal hs p a = internal hs (rep w) a
    rw [rep_internal]
    exact Equiv.Perm.ext (fun _ => (inv_zero_mono _ (hzero a)).apply_eq)
  · intro p
    refine ⟨permWord hs p, (same_coset hs _ _).mpr (rep_origin _), ?_⟩
    intro w hw
    exact (rep_origin w).symm.trans ((same_coset hs _ _).mp hw)


-- English v3 Lemma 6 starts with regular induction from the trivial subgroup.
-- This is the checked singleton-label connection. Its scalar is 1, and the
-- exponent in the next lemma is assigned separately by ordinary inversions.
def regularEmbedding (G : Type*) [Group G] :
    MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) (⊤ : Subgroup G) :=
  ⟨Subgroup.inclusion bot_le, ⟨1, by intro x; simp⟩⟩

theorem regularLabel {G : Type*} [Group G] (g : G) :
    let a := regularEmbedding G
    ∃ d : MackeyDiagrams.Dot a a,
      (d.element : G) = g ∧
      (EligibleLinearGroupDotLabel a a (Finsupp.single d 1)).1 =
        MonoidAlgebra.single d.element 1 := by
  classical
  let a := regularEmbedding G
  let d : MackeyDiagrams.Dot a a :=
    ⟨⟨g, Subgroup.mem_top g⟩, by
      intro h
      have hh : h = 1 := Subtype.ext (Subgroup.mem_bot.mp h.property)
      rw [hh, map_one, one_mul, mul_one]⟩
  refine ⟨d, rfl, ?_⟩
  let c : Finsupp (MackeyDiagrams.Dot a a) Complex := Finsupp.single d 1
  have he := (EligibleLinearGroupDotLabel a a c).2.2.property.1
  change (EligibleLinearGroupDotLabel a a c).1 = MonoidAlgebra.single d.element 1
  rw [he]
  simp [c]

def lengthPolynomial (n : Nat) : Q :=
  ∑ p : Equiv.Perm (Fin n), weight p.toFun

theorem lengthPolynomial_split {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m) :
    lengthPolynomial m = multi m h s * ∏ a, lengthPolynomial (s a) := by
  classical
  have H (p : Equiv.Perm (Fin m)) :
      weight p.toFun = weight (permWord hs p).val * ∏ a, weight (internal hs p a).toFun := by
    obtain ⟨d, hd, _⟩ := regularLabel p
    rw [← hd]
    simp only [weight, length_decomp hs (d.element : Equiv.Perm (Fin m)), pow_add,
      prod_pow_eq_pow_sum]
  unfold lengthPolynomial multi
  rw [← sum_attach (s := words m h s), attach_eq_univ, Fintype.prod_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (permutation_decomposes hs) _ _ H

theorem binary_total {y z : Nat} (hz : z ≤ y) : ∑ a, binary y z a = y := by
  rw [Fin.sum_univ_two, binary_zero, binary_one]
  omega

theorem binary_word_of_one {y z : Nat} (w : Fin y → Fin 2)
    (hw : (fiber w 1).card = y - z) (hz : z ≤ y) :
    w ∈ words y 2 (binary y z) := by
  apply binary_word
  have hs := card_fibers w
  rw [Fin.sum_univ_two, hw] at hs
  omega

-- Inserting the unique largest label at position i gives one inversion for
-- each position after i. The smaller-label ordering is the internal factor.
def singleLargest (n : Nat) (i : Fin (n + 1)) : Word (n + 1) 2 (binary (n + 1) n) := by
  let w (j : Fin (n + 1)) : Fin 2 := if j = i then 1 else 0
  have hf : fiber w 1 = {i} := by
    ext j
    by_cases h : j = i <;> simp [w, h]
  exact ⟨w, binary_word_of_one w (by simp [hf]) (Nat.le_succ n)⟩

theorem largest_one {n : Nat} (i j : Fin (n + 1)) :
    (singleLargest n i).val j = 1 ↔ j = i := by
  change (if j = i then (1 : Fin 2) else 0) = 1 ↔ j = i
  by_cases h : j = i <;> simp [h]

theorem largest_equiv (n : Nat) :
    Function.Bijective (singleLargest n) := by
  constructor
  · intro i j h
    have hi : (singleLargest n j).val i = 1 := by rw [← h]; exact (largest_one _ _).mpr rfl
    exact (largest_one j i).mp hi
  · intro w
    have h : (fiber w.val 1).card = 1 := by simpa using card_fiber w 1
    obtain ⟨i, hi⟩ := card_eq_one.mp h
    refine ⟨i, Subtype.ext (funext fun j => ?_)⟩
    have ht : (singleLargest n i).val j = 1 ↔ w.val j = 1 := by
      rw [largest_one, ← mem_fiber, hi, mem_singleton]
    rcases two_cases ((singleLargest n i).val j) with h₁ | h₁ <;>
      rcases two_cases (w.val j) with h₂ | h₂ <;> simp_all

theorem largest_inv {n : Nat} (i : Fin (n + 1)) :
    inv (singleLargest n i).val = i.rev.val := by
  let w := singleLargest n i
  have h : invs w.val = (Ioi i).map ⟨fun j => (i,j), fun _ _ hh => congrArg Prod.snd hh⟩ := by
    ext p
    rcases p with ⟨a,b⟩
    simp only [invs, mem_filter, mem_univ, true_and, mem_map, mem_Ioi]
    change (a < b ∧ w.val b < w.val a) ↔ ∃ j, i < j ∧ (i,j) = (a,b)
    constructor
    · rintro ⟨hab, hp⟩
      have ha : w.val a = 1 := by
        rcases two_cases (w.val a) with h | h
        · rw [h] at hp
          exact ((not_lt_of_ge (Fin.zero_le _)) hp).elim
        · exact h
      have hai := (largest_one i a).mp ha
      exact ⟨b, hai ▸ hab, Prod.ext hai.symm rfl⟩
    · rintro ⟨j, hj, he⟩
      have ha : i = a := congrArg Prod.fst he
      have hb : j = b := congrArg Prod.snd he
      subst a
      subst b
      refine ⟨hj, ?_⟩
      have hi : w.val i = 1 := (largest_one i i).mpr rfl
      have hne : w.val j ≠ 1 := fun he => hj.ne ((largest_one i j).mp he).symm
      rcases two_cases (w.val j) with h | h
      · rw [hi, h]
        decide
      · exact (hne h).elim
  change (invs w.val).card = _
  rw [h, card_map, Fin.card_Ioi, Fin.val_rev]
  omega

theorem gauss_largest (n : Nat) :
    gauss (n + 1) n = ∑ i ∈ range (n + 1), (Polynomial.X : Q) ^ i := by
  unfold gauss multi
  rw [← sum_attach, attach_eq_univ, sum_range]
  symm
  let e := Equiv.ofBijective (singleLargest n) (largest_equiv n)
  apply Fintype.sum_equiv ((Fin.revPerm : Equiv.Perm (Fin (n + 1))).trans e)
  intro i
  change (Polynomial.X : Q) ^ i.val = (Polynomial.X : Q) ^ inv (singleLargest n i.rev).val
  rw [largest_inv, Fin.rev_rev]

theorem inv_identity (n : Nat) : inv (1 : Equiv.Perm (Fin n)).toFun = 0 :=
  mono_inv_zero 1 strictMono_id

theorem lengthPolynomial_small (n : Nat) (hn : n ≤ 1) : lengthPolynomial n = 1 := by
  have h (p : Equiv.Perm (Fin n)) : p = 1 := by
    apply Equiv.Perm.ext
    intro i
    exact Fin.ext (by have h₁ := (p i).isLt; have h₂ := i.isLt; change (p i).val = i.val; omega)
  unfold lengthPolynomial
  rw [sum_eq_single (1 : Equiv.Perm (Fin n))]
  · change (Polynomial.X : Q) ^ inv (1 : Equiv.Perm (Fin n)).toFun = 1
    rw [inv_identity, pow_zero]
  · intro p _ hp
    exact (hp (h p)).elim
  · simp

theorem lengthPolynomial_eq_factorial (n : Nat) : lengthPolynomial n = factorial n := by
  induction n with
  | zero => rw [lengthPolynomial_small 0 (by decide)]; simp [factorial]
  | succ n ih =>
    rw [lengthPolynomial_split (binary_total (Nat.le_succ n)), Fin.prod_univ_two,
      binary_zero, binary_one, show n + 1 - n = 1 by omega,
      lengthPolynomial_small 1 (by decide), mul_one, ih]
    change gauss (n + 1) n * factorial n = factorial (n + 1)
    rw [gauss_largest]
    unfold factorial
    rw [prod_range_succ, mul_comm]

theorem factorial_split {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m) :
    factorial m = multi m h s * ∏ a, factorial (s a) := by
  simpa only [lengthPolynomial_eq_factorial] using lengthPolynomial_split hs

theorem factorial_nonzero (n : Nat) : factorial n ≠ 0 := by
  let eval0 : Q →+* Int := Polynomial.evalRingHom 0
  have geom (a : Nat) : eval0 (∑ b ∈ range (a + 1), (Polynomial.X : Q) ^ b) = 1 := by
    rw [map_sum, sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [eval0, zero_pow hb]
    · simp
  intro hz
  have he := congrArg eval0 hz
  simp only [factorial, map_prod, geom, prod_const_one, map_zero] at he
  contradiction

theorem prefix_factorial {h : Nat} (s : Fin h → Nat) :
    factorial (∑ a, s a) =
      (∏ a, gauss (upto s a) (s a)) * ∏ a, factorial (s a) := by
  induction h with
  | zero => simp [factorial]
  | succ h ih =>
    let t (a : Fin h) := s a.castSucc
    have prev_eq : prev s (Fin.last h) = ∑ a, t a := prev_last s
    have upto_eq_last : upto s (Fin.last h) - s (Fin.last h) = ∑ a, t a := by
      rw [upto_eq, Nat.add_sub_cancel, prev_eq]
    have hle : s (Fin.last h) ≤ upto s (Fin.last h) := by rw [upto_eq]; omega
    have last_split : factorial (upto s (Fin.last h)) =
        gauss (upto s (Fin.last h)) (s (Fin.last h)) *
          (factorial (s (Fin.last h)) * factorial (∑ a, t a)) := by
      simpa only [Fin.prod_univ_two, binary_zero, binary_one, upto_eq_last] using
        factorial_split (binary_total hle)
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    rw [← upto_last s, last_split, ih t]
    simp only [upto, Fin.sum_Iic_castSucc, t]
    ring

-- Lemma 6 writes the telescoping ratio in Q(q). Cancel the common nonzero
-- factorial product directly in ℤ[X]; all identities are polynomial.
theorem successive {m h : Nat} {s : Fin h → Nat} (hs : ∑ a, s a = m) :
    multi m h s = ∏ a, gauss (upto s a) (s a) := by
  apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun a _ => factorial_nonzero (s a)))
  rw [← factorial_split hs, ← prefix_factorial s, hs]

end
end GaussianSamplingAux

theorem YoungParabolicGaussianSampling : (
let q : _root_.Polynomial _root_.Int := _root_.Polynomial.X
let invCount {m h : _root_.Nat} (word : _root_.Fin m → _root_.Fin h) : _root_.Nat :=
  _root_.Finset.card (_root_.Finset.filter
    (fun ij : _root_.Fin m × _root_.Fin m => ij.1 < ij.2 ∧ word ij.2 < word ij.1)
    _root_.Finset.univ)
let originWords (m h : _root_.Nat) (sizes : _root_.Fin h → _root_.Nat) :
    _root_.Finset (_root_.Fin m → _root_.Fin h) :=
  _root_.Finset.filter
    (fun word => ∀ a : _root_.Fin h,
      _root_.Finset.card (_root_.Finset.filter
        (fun i : _root_.Fin m => word i = a) _root_.Finset.univ) = sizes a)
    _root_.Finset.univ
let multinomial (m h : _root_.Nat) (sizes : _root_.Fin h → _root_.Nat) :=
  _root_.Finset.sum (originWords m h sizes) (fun word => q ^ invCount word)
let gaussian (y z : _root_.Nat) :=
  multinomial y 2 (_root_.Fin.cases z (fun _ : _root_.Fin 1 => y - z))
let qFactorial (r : _root_.Nat) :=
  _root_.Finset.prod (_root_.Finset.range r) (fun a =>
    _root_.Finset.sum (_root_.Finset.range (a + 1)) (fun b => q ^ b))
let rectangle (y z : _root_.Nat) :
    _root_.Finset (_root_.Fin z → _root_.Fin (y - z + 1)) :=
  _root_.Finset.filter
    (fun rows => ∀ i j : _root_.Fin z, i ≤ j → rows j ≤ rows i)
    _root_.Finset.univ
(∀ (m h : _root_.Nat) (sizes : _root_.Fin h → _root_.Nat),
  _root_.Finset.sum _root_.Finset.univ sizes = m →
  let cumulativeSize (a : _root_.Fin h) := _root_.Finset.sum (_root_.Finset.Iic a) sizes
  let block (a : _root_.Fin h) : _root_.Set (_root_.Fin m) :=
    { i | _root_.Finset.sum (_root_.Finset.Iio a) sizes ≤ i.val ∧ i.val < cumulativeSize a }
  letI : _root_.MulAction (_root_.Equiv.Perm (_root_.Fin m)) (_root_.Set (_root_.Fin m)) :=
    _root_.Set.mulActionSet
  let P : _root_.Subgroup (_root_.Equiv.Perm (_root_.Fin m)) :=
    _root_.iInf (fun a => _root_.MulAction.stabilizer (_root_.Equiv.Perm (_root_.Fin m)) (block a))
  let Word := ↥(originWords m h sizes)
  let coset := _root_.QuotientGroup.rightRel P
  (∃ rep : Word → _root_.Equiv.Perm (_root_.Fin m),
    (∀ word : Word,
      (∀ i : _root_.Fin m, rep word i ∈ block (word.val i)) ∧
      invCount (rep word).toFun = invCount word.val ∧
      (∀ w : _root_.Equiv.Perm (_root_.Fin m), coset (rep word) w →
        invCount (rep word).toFun ≤ invCount w.toFun ∧
        (invCount w.toFun = invCount (rep word).toFun → w = rep word))) ∧
    (∀ w : _root_.Equiv.Perm (_root_.Fin m), ∃! word : Word, coset (rep word) w)) ∧
  qFactorial m = multinomial m h sizes *
    _root_.Finset.prod _root_.Finset.univ (fun a => qFactorial (sizes a)) ∧
  multinomial m h sizes =
    _root_.Finset.prod _root_.Finset.univ (fun a => gaussian (cumulativeSize a) (sizes a))) ∧
(∀ y z : _root_.Nat, z ≤ y →
  gaussian y z =
    _root_.Finset.sum (rectangle y z) (fun rows =>
      q ^ _root_.Finset.sum _root_.Finset.univ (fun i => (rows i).val)))
) :=
(by
  -- English v3, Appendix A, Lemma 6. The owner’s rank formula supplies
  -- the sorted representatives. Count cross-origin and internal inversions
  -- separately, then enumerate permutations by insertion of the maximum.
  -- Nge arXiv:2302.09354v2, §3.6.2 step 7b, printed p. 88, has [y]! in place of [z]! in the denominator
  -- (y = 2, z = 1 gives 1 instead of 1 + t). The v3 polynomial identities
  -- use the corrected denominator, with telescoping in the polynomial ring.
  constructor
  · intro m h sizes hs
    exact ⟨GaussianSamplingAux.coset_minima hs, GaussianSamplingAux.factorial_split hs,
      GaussianSamplingAux.successive hs⟩
  · intro y z hy
    exact GaussianSamplingAux.gaussian_rectangle hy)

#print axioms YoungParabolicGaussianSampling

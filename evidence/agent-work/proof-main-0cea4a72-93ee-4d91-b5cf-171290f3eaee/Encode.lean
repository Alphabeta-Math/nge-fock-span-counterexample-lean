import Effective

open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace NgePaidQueue
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [LinearOrder C]
variable (F : Forest V C) (k : C → Nat)

abbrev Nonnegative := ∀ v : V, 0 ≤ Int.ofNat ((F.I v).sum k) - Int.ofNat (subtreeSize F v)
abbrev RowCount (v : V) := surplus F k v + 1
abbrev Words (v : V) := GaussianSamplingAux.Word (RowCount F k v) (Starts F v).card
  (size F k (surplus F k) v)
abbrev Tuple := (v : V) → Words F k v
abbrev Output := (v : V) → Fin (RowCount F k v) → C
abbrev QueueFamily := (v : V) → Fin (surplus F k v) → C

def preceding {m h : Nat} (word : Fin m → Fin h) (i : Fin m) : Nat :=
  ((GaussianSamplingAux.fiber word (word i)).filter fun j => j < i).card

def order (hn : Nonnegative F k) (α : Configuration F k) (v : V) :
    Fin (RowCount F k v) ≃ ↥(effective F k α v) :=
  rowOrder F k α v (effective_card F k α v (hn v))

def markedOutput (hn : Nonnegative F k) (α : Configuration F k) : Output F k :=
  fun v i => α.val (order F k hn α v i).val

theorem markedOutput_valid (hn : Nonnegative F k) (α : Configuration F k)
    (v : V) (i : Fin (RowCount F k v)) : markedOutput F k hn α v i ∈ F.I v :=
  ((mem_effective F k).mp (order F k hn α v i).property).2

theorem markedOutput_head (hn : Nonnegative F k) (α : Configuration F k) (v : V) :
    markedOutput F k hn α v 0 = α.val v :=
  congrArg α.val (rowOrder_head F k α v (effective_card F k α v (hn v)))

def markedWord (hn : Nonnegative F k) (α : Configuration F k) (v : V)
    (i : Fin (RowCount F k v)) : Origin F v :=
  origin F (markedOutput_valid F k hn α v i)

theorem markedWord_eq (hn : Nonnegative F k) (α : Configuration F k)
    {v : V} (i : Fin (RowCount F k v)) (a : Origin F v) :
    markedWord F k hn α v i = a ↔ markedOutput F k hn α v i ∈ Region F v a :=
  origin_eq F _ a

def childPosition (hn : Nonnegative F k) (α : Configuration F k)
    {v w : V} (hw : w ∈ Children F v) (j : Fin (surplus F k w)) : Fin (RowCount F k v) :=
  let r := order F k hn α w j.succ
  have hr : r.val ≠ w := by
    intro e
    have hh := rowOrder_head F k α w (effective_card F k α w (hn w))
    have h : j.succ = (0 : Fin (RowCount F k w)) :=
      (order F k hn α w).injective (Subtype.ext (e.trans hh.symm))
    exact Fin.succ_ne_zero j h
  (order F k hn α v).symm ⟨r.val, ((effective_child F k hw).mp ⟨r.property, hr⟩).1⟩

theorem childPosition_row (hn : Nonnegative F k) (α : Configuration F k)
    {v w : V} (hw : w ∈ Children F v) (j : Fin (surplus F k w)) :
    (order F k hn α v (childPosition F k hn α hw j)).val =
      (order F k hn α w j.succ).val := by
  unfold childPosition
  dsimp only
  rw [Equiv.apply_symm_apply]

theorem childPosition_mem (hn : Nonnegative F k) (α : Configuration F k)
    {v w : V} {a : Origin F v} (hw : w ∈ Children F v) (hr : Region F v a = F.I w)
    (j : Fin (surplus F k w)) :
    childPosition F k hn α hw j ∈ GaussianSamplingAux.fiber (markedWord F k hn α v) a := by
  apply (GaussianSamplingAux.mem_fiber _ _ _).mpr
  apply (markedWord_eq F k hn α _ a).mpr
  change α.val (order F k hn α v (childPosition F k hn α hw j)).val ∈ _
  rw [childPosition_row, hr]
  exact markedOutput_valid F k hn α w j.succ

def childEquiv (hn : Nonnegative F k) (α : Configuration F k)
    {v w : V} {a : Origin F v} (hw : w ∈ Children F v) (hr : Region F v a = F.I w) :
    Fin (surplus F k w) ≃ ↥(GaussianSamplingAux.fiber (markedWord F k hn α v) a) := by
  let f : Fin (surplus F k w) → ↥(GaussianSamplingAux.fiber (markedWord F k hn α v) a) :=
    fun j => ⟨childPosition F k hn α hw j, childPosition_mem F k hn α hw hr j⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro j j' h
    have h' : childPosition F k hn α hw j = childPosition F k hn α hw j' :=
      congrArg Subtype.val h
    apply Fin.succ_injective _
    apply (order F k hn α w).injective
    apply Subtype.ext
    rw [← childPosition_row F k hn α hw j, ← childPosition_row F k hn α hw j', h']
  · rintro ⟨i, hi⟩
    let r := order F k hn α v i
    have hc : α.val r.val ∈ F.I w := hr ▸ (markedWord_eq F k hn α i a).mp
      ((GaussianSamplingAux.mem_fiber _ _ _).mp hi)
    obtain ⟨hrw, hnw⟩ := (effective_child F k hw).mpr ⟨r.property, hc⟩
    let p := (order F k hn α w).symm ⟨r.val, hrw⟩
    have h' : (order F k hn α w p).val = r.val := congrArg Subtype.val
      ((order F k hn α w).apply_symm_apply _)
    have hp : p ≠ 0 := by
      intro e
      have hh : (order F k hn α w 0).val = w :=
        rowOrder_head F k α w (effective_card F k α w (hn w))
      rw [e, hh] at h'
      exact hnw h'.symm
    obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero hp
    have h'' : (order F k hn α w j.succ).val = r.val := hj ▸ h'
    refine ⟨j, Subtype.ext ?_⟩
    apply (order F k hn α v).injective
    exact Subtype.ext ((childPosition_row F k hn α hw j).trans h'')

theorem childEquiv_strict (hn : Nonnegative F k) (α : Configuration F k)
    {v w : V} {a : Origin F v} (hw : w ∈ Children F v) (hr : Region F v a = F.I w) :
    StrictMono fun j => (childEquiv F k hn α hw hr j).val := by
  intro i j h
  change childPosition F k hn α hw i < childPosition F k hn α hw j
  apply (rowOrder_strict F k α v (effective_card F k α v (hn v))).lt_iff_lt.mp
  change F.level (order F k hn α v (childPosition F k hn α hw i)).val <
    F.level (order F k hn α v (childPosition F k hn α hw j)).val
  rw [childPosition_row, childPosition_row]
  exact rowOrder_strict F k α w (effective_card F k α w (hn w)) (Fin.succ_lt_succ_iff.mpr h)

theorem marked_direct_count (hn : Nonnegative F k) (α : Configuration F k)
    {v : V} {a : Origin F v} (hd : start F v a ∈ Direct F v)
    (hr : Region F v a = {start F v a}) :
    (GaussianSamplingAux.fiber (markedWord F k hn α v) a).card = k (start F v a) := by
  have he (i : Fin (RowCount F k v)) :
      i ∈ GaussianSamplingAux.fiber (markedWord F k hn α v) a ↔
        α.val (order F k hn α v i).val = start F v a := by
    rw [GaussianSamplingAux.mem_fiber, markedWord_eq, hr, mem_singleton]
    rfl
  rw [← congrFun α.property.2 (start F v a)]
  change _ = (univ.filter fun r => α.val r = start F v a).card
  refine Finset.card_bij (fun i _ => (order F k hn α v i).val) ?_ ?_ ?_
  · intro i hi
    exact (mem_filter_univ _).mpr ((he i).mp hi)
  · intro i _ j _ h
    exact (order F k hn α v).injective (Subtype.ext h)
  · intro r h
    have hh := (mem_filter_univ _).mp h
    obtain ⟨hv, hsub⟩ := (direct_mem F).mp hd
    have hrow : r ∈ effective F k α v := (mem_effective F k).mpr
      ⟨fun hs => hsub ⟨r, hs, hh ▸ α.property.1 r⟩, hh.symm ▸ hv⟩
    let i := (order F k hn α v).symm ⟨r, hrow⟩
    have hi : (order F k hn α v i).val = r := congrArg Subtype.val
      ((order F k hn α v).apply_symm_apply _)
    exact ⟨i, (he i).mpr (hi.symm ▸ hh), hi⟩

def encode (hn : Nonnegative F k) (α : Configuration F k) : Tuple F k := fun v => by
  refine ⟨markedWord F k hn α v, (mem_filter_univ _).mpr fun a => ?_⟩
  rcases role_cases F a with ⟨hd, hc, hr⟩ | ⟨hd, w, hc, hw, _, hr⟩
  · simpa [size, hd, hc] using marked_direct_count F k hn α hd hr
  · have h := Fintype.card_congr (childEquiv F k hn α hw hr)
    rw [Fintype.card_fin, Fintype.card_coe] at h
    simpa [size, hd, hc] using h.symm

/-- The postorder rule expressed on complete outputs. Its tail at a child is
read in increasing occurrence order. -/
def Follows (words : Tuple F k) (out : Output F k) :=
  ∀ (v : V) (i : Fin (RowCount F k v)),
    let word := (words v).val
    let a := word i
    let color := out v i
    color ∈ Region F v a ∧
    (start F v a ∈ Direct F v → color = start F v a) ∧
    (∀ w ∈ RoleChildren F v a, ∃ j : Fin (surplus F k w),
      j.val = preceding word i ∧ color = out w j.succ)

theorem encode_follows (hn : Nonnegative F k) (α : Configuration F k) :
    Follows F k (encode F k hn α) (markedOutput F k hn α) := by
  intro v i
  let word := markedWord F k hn α v
  let a := word i
  have ha : markedOutput F k hn α v i ∈ Region F v a :=
    (markedWord_eq F k hn α i a).mp rfl
  refine ⟨ha, ?_, ?_⟩
  · intro hd
    rcases role_cases F a with ⟨_, _, hr⟩ | ⟨hn, _⟩
    · exact mem_singleton.mp (hr ▸ ha)
    · exact (hn hd).elim
  · intro w hw
    change w ∈ RoleChildren F v a at hw
    rcases role_cases F a with ⟨_, hc, _⟩ | ⟨_, u, hc, hu, _, hr⟩
    · simp [hc] at hw
    · have he : w = u := mem_singleton.mp (hc ▸ hw)
      subst u
      let e := childEquiv F k hn α hu hr
      let j := e.symm ⟨i, (GaussianSamplingAux.mem_fiber _ _ _).mpr rfl⟩
      have hj : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply _)
      have hcard := rank_of_equiv _ e id (childEquiv_strict F k hn α hu hr) j
      change ((GaussianSamplingAux.fiber word a).filter fun l => l < (e j).val).card = j.val at hcard
      rw [hj] at hcard
      refine ⟨j, hcard.symm, ?_⟩
      have hrow := childPosition_row F k hn α hu j
      change childPosition F k hn α hu j = i at hj
      rw [hj] at hrow
      exact congrArg α.val hrow

end
end NgePaidQueue

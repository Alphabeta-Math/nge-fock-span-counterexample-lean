import Queue

open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace NgePaidQueue
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [LinearOrder C]
variable (F : Forest V C) (k : C → Nat)

def Content (α : V → C) (j : C) : Nat := (univ.filter fun v => α v = j).card

abbrev Configuration := {α : V → C // (∀ v, α v ∈ F.I v) ∧ Content α = k}

def subtreeSize (v : V) : Nat :=
  (@Finset.filter V (fun w => F.I w ⊆ F.I v) (Classical.decPred _) univ).card

def surplus (v : V) : Nat := (Int.ofNat ((F.I v).sum k) - Int.ofNat (subtreeSize F v)).toNat

def effective (α : Configuration F k) (v : V) : Finset V :=
  @Finset.filter V (fun r => ¬ F.I r ⊂ F.I v ∧ α.val r ∈ F.I v) (Classical.decPred _) univ

def rowRank (α : Configuration F k) (v r : V) : Nat :=
  ((effective F k α v).filter fun s => F.level s < F.level r).card

theorem mem_effective {α : Configuration F k} {v r : V} :
    r ∈ effective F k α v ↔ ¬ F.I r ⊂ F.I v ∧ α.val r ∈ F.I v := by
  simp [effective]

theorem effective_ancestor {α : Configuration F k} {v r : V}
    (hr : r ∈ effective F k α v) : r = v ∨ F.I v ⊂ F.I r := by
  obtain ⟨hr, hc⟩ := (mem_effective F k).mp hr
  exact (compatible_row F hc).mp ⟨hr, α.property.1 r⟩

theorem effective_subset {α : Configuration F k} {v r : V}
    (hr : r ∈ effective F k α v) : F.I v ⊆ F.I r := by
  rcases effective_ancestor F k hr with rfl | h
  · exact Subset.rfl
  · exact h.subset

theorem self_effective (α : Configuration F k) (v : V) : v ∈ effective F k α v :=
  (mem_effective F k).mpr ⟨fun h => lt_irrefl _ h, α.property.1 v⟩

theorem effective_level {α : Configuration F k} {v r : V}
    (hr : r ∈ effective F k α v) : F.level v ≤ F.level r := by
  rcases effective_ancestor F k hr with rfl | h
  · exact le_rfl
  · exact (F.level_lt h).le

theorem effective_level_inj (α : Configuration F k) (v : V) :
    Set.InjOn F.level (effective F k α v : Set V) := by
  intro r hr s hs he
  have hr' := effective_subset F k hr
  have hs' := effective_subset F k hs
  rcases F.lam r s with h | h | h
  · exact (strict_or_eq F h).resolve_right (fun ht => (F.level_lt ht).ne he)
  · exact ((strict_or_eq F h).resolve_right (fun ht => (F.level_lt ht).ne he.symm)).symm
  · exact (Finset.disjoint_left.mp h (hr' (F.left_mem v)) (hs' (F.left_mem v))).elim

theorem countMarks (α : Configuration F k) (s : Finset C) :
    (univ.filter fun r => α.val r ∈ s).card = s.sum k := by
  let marked : Finset V := univ.filter fun r => α.val r ∈ s
  have maps : Set.MapsTo α.val (↑marked) (↑s) := by
    intro r hr
    simpa [marked] using hr
  refine (Finset.card_eq_sum_card_fiberwise maps).trans ?_
  apply Finset.sum_congr rfl
  intro j hj
  refine Eq.trans ?_ (congrFun α.property.2 j)
  change _ = (univ.filter fun r => α.val r = j).card
  congr 1
  ext r
  simp only [marked, mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨h.symm ▸ hj, h⟩⟩

-- The box retains the marks in the interval after removing exactly the
-- proper subtree marks. This makes its row count independent of the marking.
theorem effective_card (α : Configuration F k) (v : V)
    (hn : 0 ≤ Int.ofNat ((F.I v).sum k) - Int.ofNat (subtreeSize F v)) :
    (effective F k α v).card = surplus F k v + 1 := by
  let marked : Finset V := univ.filter fun r => α.val r ∈ F.I v
  let proper := @Finset.filter V (fun w => F.I w ⊂ F.I v) (Classical.decPred _) univ
  have hproper (r : V) : r ∈ proper ↔ F.I r ⊂ F.I v := by simp [proper]
  have hpart : marked = proper ∪ effective F k α v := by
    ext r
    simp only [marked, mem_filter_univ, mem_union, hproper, mem_effective]
    constructor
    · intro h
      by_cases h' : F.I r ⊂ F.I v
      · exact Or.inl h'
      · exact Or.inr ⟨h', h⟩
    · rintro (h | h)
      · exact h.subset (α.property.1 r)
      · exact h.2
  have hd : Disjoint proper (effective F k α v) := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    exact ((mem_effective F k).mp hr').1 ((hproper r).mp hr)
  have hs : (insert v proper).card = subtreeSize F v := by
    congr 1
    ext r
    simp only [mem_insert, hproper, mem_filter_univ]
    exact ⟨fun h => h.elim (fun e => e ▸ Subset.rfl) (fun ht => ht.subset), strict_or_eq F⟩
  rw [card_insert_of_notMem ((hproper v).not.mpr (lt_irrefl _))] at hs
  have h := countMarks F k α (F.I v)
  change marked.card = (F.I v).sum k at h
  rw [hpart, card_union_of_disjoint hd] at h
  have hb := Int.toNat_of_nonneg hn
  change Int.ofNat (surplus F k v) = _ at hb
  simp only [Int.ofNat_eq_natCast] at hb
  omega

theorem rank_of_equiv {S T : Type} (s : Finset S) [LinearOrder T] {m : Nat}
    (e : Fin m ≃ ↥s) (f : S → T)
    (he : StrictMono fun i => f (e i).val) (i : Fin m) :
    (s.filter fun x => f x < f (e i).val).card = i.val := by
  rw [← Fin.card_Iio i]
  symm
  refine Finset.card_bij (fun j _ => (e j).val) ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨(e j).property, he (mem_Iio.mp hj)⟩
  · intro j _ l _ h
    exact e.injective (Subtype.ext h)
  · intro x hx
    obtain ⟨hs, hl⟩ := mem_filter.mp hx
    let j := e.symm ⟨x, hs⟩
    have hj : e j = ⟨x, hs⟩ := e.apply_symm_apply _
    exact ⟨j, mem_Iio.mpr (he.lt_iff_lt.mp (by simpa only [hj] using hl)),
      congrArg Subtype.val hj⟩

def levelEquiv (α : Configuration F k) (v : V) :
    ↥(effective F k α v) ≃ ↥((effective F k α v).image F.level) := by
  let s := effective F k α v
  let t := s.image F.level
  have inj : Set.InjOn F.level (s : Set V) := effective_level_inj F k α v
  let f : ↥s → ↥t := fun x => ⟨F.level x.val, mem_image_of_mem _ x.property⟩
  exact Equiv.ofBijective f ⟨fun x y e => Subtype.ext (inj x.property y.property
    (congrArg Subtype.val e)), by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩⟩

def rowOrder (α : Configuration F k) (v : V) {m : Nat}
    (hc : (effective F k α v).card = m) : Fin m ≃ ↥(effective F k α v) :=
  let hcard := (Finset.card_image_of_injOn (effective_level_inj F k α v)).trans hc
  (((effective F k α v).image F.level).orderIsoOfFin hcard).toEquiv.trans
    (levelEquiv F k α v).symm

theorem rowOrder_strict (α : Configuration F k) (v : V) {m : Nat}
    (hc : (effective F k α v).card = m) :
    StrictMono fun i => F.level (rowOrder F k α v hc i).val := by
  let t := (effective F k α v).image F.level
  have hcard : t.card = m := (Finset.card_image_of_injOn (effective_level_inj F k α v)).trans hc
  let e := levelEquiv F k α v
  let o := t.orderIsoOfFin hcard
  have he (i : Fin m) : F.level (rowOrder F k α v hc i).val = (o i).val :=
    congrArg Subtype.val (e.apply_symm_apply (o i))
  intro i j hij
  dsimp only
  rw [he i, he j]
  exact o.strictMono hij

theorem rowOrder_rank (α : Configuration F k) (v : V) {m : Nat}
    (hc : (effective F k α v).card = m) (i : Fin m) :
    rowRank F k α v (rowOrder F k α v hc i).val = i.val :=
  rank_of_equiv _ _ _ (rowOrder_strict F k α v hc) i

theorem rowOrder_head (α : Configuration F k) (v : V) {m : Nat}
    (hc : (effective F k α v).card = m + 1) :
    (rowOrder F k α v hc 0).val = v := by
  let e := rowOrder F k α v hc
  let i := e.symm ⟨v, self_effective F k α v⟩
  have hi : (e i).val = v := congrArg Subtype.val (e.apply_symm_apply _)
  have hz : i = 0 := by
    by_contra h
    have hh := rowOrder_strict F k α v hc (Fin.pos_iff_ne_zero.mpr h)
    change F.level (e 0).val < F.level (e i).val at hh
    rw [hi] at hh
    exact hh.not_ge (effective_level F k (e 0).property)
  rw [hz] at hi
  exact hi

theorem effective_child {α : Configuration F k} {v w r : V} (hw : w ∈ Children F v) :
    (r ∈ effective F k α w ∧ r ≠ w) ↔ r ∈ effective F k α v ∧ α.val r ∈ F.I w := by
  have hw' := (child_mem F).mp hw
  constructor
  · rintro ⟨hr, hn⟩
    have ht := (effective_ancestor F k hr).resolve_left hn
    have hr' := (mem_effective F k).mp hr
    refine ⟨(mem_effective F k).mpr ⟨?_, hw'.1.subset hr'.2⟩, hr'.2⟩
    exact fun h => hw'.2 ⟨r, ht, h⟩
  · rintro ⟨hr, hc⟩
    refine ⟨(mem_effective F k).mpr ⟨?_, hc⟩, ?_⟩
    · exact fun h => ((mem_effective F k).mp hr).1 (h.trans hw'.1)
    · exact fun e => ((mem_effective F k).mp hr).1 (e ▸ hw'.1)

end
end NgePaidQueue

import FockCounterexample.CanonicalAllSizeSurplusAndDepthIdentities
import FockCounterexample.YoungParabolicGaussianSampling

set_option maxHeartbeats 2000000

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace NgePaidQueue
noncomputable section

-- Lemma 7, Appendix A of Alphabeta Math's English v3. Work with symbolic
-- finite intervals throughout. The endpoint supplies the matching intervals.
structure Forest (V C : Type) [LinearOrder C] where
  I : V → Finset C
  level : V → Nat
  left : V → C
  key : C → Nat
  key_inj : Function.Injective key
  left_mem : ∀ v, left v ∈ I v
  left_le : ∀ v j, j ∈ I v → left v ≤ j
  convex : ∀ v j j' z, j ∈ I v → j' ∈ I v → j ≤ z → z ≤ j' → z ∈ I v
  level_lt : ∀ {v w}, I v ⊂ I w → level v < level w
  inj : Function.Injective I
  lam : ∀ v w, I v ⊆ I w ∨ I w ⊆ I v ∨ Disjoint (I v) (I w)

variable {V C : Type} [Fintype V] [DecidableEq V] [LinearOrder C]
variable (F : Forest V C)
include F

def Children (v : V) : Finset V :=
  @Finset.filter V (fun w => F.I w ⊂ F.I v ∧ ¬ ∃ u, F.I w ⊂ F.I u ∧ F.I u ⊂ F.I v)
    (Classical.decPred _) univ

def Direct (v : V) : Finset C :=
  @Finset.filter C (fun j => ¬ ∃ w, F.I w ⊂ F.I v ∧ j ∈ F.I w)
    (Classical.decPred _) (F.I v)

def Starts (v : V) : Finset C :=
  @Finset.filter C (fun j => j ∈ Direct F v ∨ ∃ w ∈ Children F v, F.key j = F.key (F.left w))
    (Classical.decPred _) (F.I v)

abbrev Origin (v : V) := Fin (Starts F v).card

def start (v : V) (a : Origin F v) : C := ((Starts F v).orderIsoOfFin rfl a).val

def RoleChildren (v : V) (a : Origin F v) : Finset V :=
  (Children F v).filter (fun w => F.key (start F v a) = F.key (F.left w))

def Region (v : V) (a : Origin F v) : Finset C :=
  @Finset.filter C (fun j => (start F v a ∈ Direct F v ∧ j = start F v a) ∨
    ∃ w ∈ RoleChildren F v a, j ∈ F.I w) (Classical.decPred _) (F.I v)

def size (k : C → Nat) (b : V → Nat) (v : V) (a : Origin F v) : Nat :=
  (if start F v a ∈ Direct F v then k (start F v a) else 0) +
    (RoleChildren F v a).sum b

theorem child_mem {w v : V} :
    w ∈ Children F v ↔ F.I w ⊂ F.I v ∧ ¬ ∃ u, F.I w ⊂ F.I u ∧ F.I u ⊂ F.I v := by
  simp [Children]

theorem direct_mem {j : C} {v : V} :
    j ∈ Direct F v ↔ j ∈ F.I v ∧ ¬ ∃ w, F.I w ⊂ F.I v ∧ j ∈ F.I w := by
  simp [Direct]

theorem strict_or_eq {v w : V} (h : F.I v ⊆ F.I w) : v = w ∨ F.I v ⊂ F.I w := by
  by_cases e : v = w
  · exact Or.inl e
  · exact Or.inr (ssubset_of_subset_of_ne h (fun h' => e (F.inj h')))

theorem compatible_row {v r : V} {j : C} (hj : j ∈ F.I v) :
    (¬ F.I r ⊂ F.I v ∧ j ∈ F.I r) ↔ r = v ∨ F.I v ⊂ F.I r := by
  constructor
  · rintro ⟨hn, hr⟩
    rcases F.lam r v with h | h | h
    · exact (strict_or_eq F h).resolve_right hn |> Or.inl
    · exact (strict_or_eq F h).elim (fun e => Or.inl e.symm) Or.inr
    · exact (Finset.disjoint_left.mp h hr hj).elim
  · rintro (rfl | h)
    · exact ⟨fun ht => lt_irrefl _ ht, hj⟩
    · exact ⟨fun ht => lt_asymm h ht, h.subset hj⟩

theorem children_disjoint {v w u : V} (hw : w ∈ Children F v)
    (hu : u ∈ Children F v) (hwu : w ≠ u) : Disjoint (F.I w) (F.I u) := by
  rcases F.lam w u with h | h | h
  · exact (hwu ((strict_or_eq F h).resolve_right
      (fun hs => (child_mem F |>.mp hw).2 ⟨u, hs, (child_mem F |>.mp hu).1⟩))).elim
  · exact (hwu ((strict_or_eq F h).resolve_right
      (fun hs => (child_mem F |>.mp hu).2 ⟨w, hs, (child_mem F |>.mp hw).1⟩)).symm).elim
  · exact h

theorem child_cover {w v : V} (h : F.I w ⊂ F.I v) :
    ∃ u ∈ Children F v, F.I w ⊆ F.I u := by
  induction w using (measure (fun w => (F.I v).card - (F.I w).card)).wf.induction with
  | h w ih =>
    by_cases hm : ∃ u, F.I w ⊂ F.I u ∧ F.I u ⊂ F.I v
    · obtain ⟨u, hwu, huv⟩ := hm
      have h₁ := Finset.card_lt_card hwu
      have h₂ := Finset.card_lt_card huv
      have hm : (F.I v).card - (F.I u).card < (F.I v).card - (F.I w).card := by omega
      obtain ⟨p, hp, hup⟩ := ih u hm huv
      exact ⟨p, hp, hwu.subset.trans hup⟩
    · exact ⟨w, (child_mem F).mpr ⟨h, hm⟩, Subset.rfl⟩

theorem child_parent {w : V} (h : ∃ v, F.I w ⊂ F.I v) :
    ∃! v, w ∈ Children F v := by
  obtain ⟨v, hv⟩ := h
  have ex (v : V) (hv : F.I w ⊂ F.I v) : ∃ p, w ∈ Children F p := by
    induction v using (measure (fun v => (F.I v).card)).wf.induction with
    | h v ih =>
      by_cases hm : ∃ u, F.I w ⊂ F.I u ∧ F.I u ⊂ F.I v
      · obtain ⟨u, hwu, huv⟩ := hm
        exact ih u (Finset.card_lt_card huv) hwu
      · exact ⟨v, (child_mem F).mpr ⟨hv, hm⟩⟩
  obtain ⟨p, hp⟩ := ex v hv
  refine ⟨p, hp, fun q hq => ?_⟩
  obtain ⟨hp', hpm⟩ := (child_mem F).mp hp
  obtain ⟨hq', hqm⟩ := (child_mem F).mp hq
  rcases F.lam q p with hl | hl | hl
  · exact (strict_or_eq F hl).resolve_right fun hs => hpm ⟨q, hq', hs⟩
  · exact ((strict_or_eq F hl).resolve_right fun hs => hqm ⟨p, hp', hs⟩).symm
  · exact (Finset.disjoint_left.mp hl (hq'.subset (F.left_mem w))
      (hp'.subset (F.left_mem w))).elim

theorem direct_unique {j : C} {w v : V} (hw : j ∈ Direct F w)
    (hv : j ∈ Direct F v) : w = v := by
  obtain ⟨hw, hwd⟩ := (direct_mem F).mp hw
  obtain ⟨hv, hvd⟩ := (direct_mem F).mp hv
  rcases F.lam w v with hl | hl | hl
  · exact (strict_or_eq F hl).resolve_right fun hs => hvd ⟨w, hs, hw⟩
  · exact ((strict_or_eq F hl).resolve_right fun hs => hwd ⟨v, hs, hv⟩).symm
  · exact (Finset.disjoint_left.mp hl hw hv).elim

theorem direct_exists {j : C} {v : V} (h : j ∈ F.I v) : ∃ w, j ∈ Direct F w := by
  induction v using (measure (fun v => (F.I v).card)).wf.induction with
  | h v ih =>
    by_cases he : ∃ w, F.I w ⊂ F.I v ∧ j ∈ F.I w
    · obtain ⟨w, hw, hj⟩ := he
      exact ih w (Finset.card_lt_card hw) hj
    · exact ⟨v, (direct_mem F).mpr ⟨h, he⟩⟩

theorem start_lt (v : V) : StrictMono (start F v) := by
  intro a b h
  exact (Starts F v).orderEmbOfFin rfl |>.strictMono h

theorem role_child_mem {v : V} {a : Origin F v} {w : V} :
    w ∈ RoleChildren F v a ↔ w ∈ Children F v ∧ start F v a = F.left w := by
  simp only [RoleChildren, mem_filter]
  exact and_congr_right fun _ => F.key_inj.eq_iff

theorem mem_starts {v : V} {j : C} :
    j ∈ Starts F v ↔ j ∈ F.I v ∧
      (j ∈ Direct F v ∨ ∃ w ∈ Children F v, F.key j = F.key (F.left w)) := by
  simp only [Starts, mem_filter]

theorem mem_region {v : V} {a : Origin F v} {j : C} :
    j ∈ Region F v a ↔ j ∈ F.I v ∧ ((start F v a ∈ Direct F v ∧ j = start F v a) ∨
      ∃ w ∈ RoleChildren F v a, j ∈ F.I w) := by
  simp only [Region, mem_filter]

theorem child_of_start {v : V} {w u : V} (hw : w ∈ Children F v) (hu : u ∈ Children F v)
    (he : F.left w = F.left u) : w = u := by
  by_contra hn
  exact Finset.disjoint_left.mp (children_disjoint F hw hu hn) (F.left_mem w)
    (he ▸ F.left_mem u)

theorem child_start {v w : V} (hw : w ∈ Children F v) :
    ∃! a : Origin F v, w ∈ RoleChildren F v a := by
  have hm : F.left w ∈ Starts F v := by
    apply (mem_starts F).mpr
    exact ⟨(child_mem F |>.mp hw).1.subset (F.left_mem w), Or.inr ⟨w, hw, rfl⟩⟩
  let a := ((Starts F v).orderIsoOfFin rfl).symm ⟨F.left w, hm⟩
  have ha : start F v a = F.left w := congrArg Subtype.val
    (((Starts F v).orderIsoOfFin rfl).apply_symm_apply ⟨F.left w, hm⟩)
  exact ⟨a, (role_child_mem F).mpr ⟨hw, ha⟩, fun b hb =>
    (start_lt F v).injective ((role_child_mem F |>.mp hb).2.trans ha.symm)⟩

theorem direct_start {v : V} {j : C} (hj : j ∈ Direct F v) :
    ∃ a : Origin F v, start F v a = j := by
  have hm : j ∈ Starts F v := (mem_starts F).mpr ⟨(direct_mem F |>.mp hj).1, Or.inl hj⟩
  exact ⟨((Starts F v).orderIsoOfFin rfl).symm ⟨j, hm⟩,
    congrArg Subtype.val (((Starts F v).orderIsoOfFin rfl).apply_symm_apply ⟨j, hm⟩)⟩

theorem role_cases {v : V} (a : Origin F v) :
    (start F v a ∈ Direct F v ∧ RoleChildren F v a = ∅ ∧ Region F v a = {start F v a}) ∨
    (start F v a ∉ Direct F v ∧ ∃ w, RoleChildren F v a = {w} ∧
      w ∈ Children F v ∧ start F v a = F.left w ∧ Region F v a = F.I w) := by
  have hm : start F v a ∈ Starts F v := (((Starts F v).orderIsoOfFin rfl) a).property
  have hs := (mem_starts F).mp hm
  rcases hs.2 with hd | ⟨w, hw, he⟩
  · have hr : RoleChildren F v a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hc, he⟩ := (role_child_mem F).mp hw
      exact (direct_mem F |>.mp hd).2 ⟨w, (child_mem F |>.mp hc).1, he.symm ▸ F.left_mem w⟩
    refine Or.inl ⟨hd, hr, ?_⟩
    ext j
    simp only [mem_region, hd, hr, notMem_empty, false_and, exists_false, or_false,
      true_and, mem_singleton]
    exact ⟨And.right, fun h => ⟨h.symm ▸ hs.1, h⟩⟩
  · have he := F.key_inj he
    have hd : start F v a ∉ Direct F v := fun hd => (direct_mem F |>.mp hd).2
      ⟨w, (child_mem F |>.mp hw).1, he.symm ▸ F.left_mem w⟩
    have hr : RoleChildren F v a = {w} := by
      ext u
      rw [role_child_mem, mem_singleton]
      exact ⟨fun ⟨hu, hu'⟩ => child_of_start F hu hw (hu'.symm.trans he),
        fun e => e ▸ ⟨hw, he⟩⟩
    refine Or.inr ⟨hd, w, hr, hw, he, ?_⟩
    ext j
    simp only [Region, mem_filter, hd, false_and, false_or, hr, mem_singleton, exists_eq_left]
    exact ⟨And.right, fun h => ⟨(child_mem F |>.mp hw).1.subset h, h⟩⟩

theorem region_cover (v : V) (j : C) :
    (∃ a : Origin F v, j ∈ Region F v a) ↔ j ∈ F.I v := by
  constructor
  · rintro ⟨a, ha⟩
    exact ((mem_region F).mp ha).1
  · intro hj
    by_cases hd : j ∈ Direct F v
    · obtain ⟨a, ha⟩ := direct_start F hd
      exact ⟨a, (mem_region F).mpr ⟨hj, Or.inl ⟨ha.symm ▸ hd, ha.symm⟩⟩⟩
    · have he : ∃ w, F.I w ⊂ F.I v ∧ j ∈ F.I w := by
        by_contra h
        exact hd ((direct_mem F).mpr ⟨hj, h⟩)
      obtain ⟨w, hw, hjw⟩ := he
      obtain ⟨u, hu, hwu⟩ := child_cover F hw
      obtain ⟨a, ha, _⟩ := child_start F hu
      exact ⟨a, (mem_region F).mpr ⟨hj, Or.inr ⟨u, ha, hwu hjw⟩⟩⟩

theorem region_convex (v : V) (a : Origin F v) (j j' z : C)
    (hj : j ∈ Region F v a) (hj' : j' ∈ Region F v a) (h : j ≤ z) (h' : z ≤ j') :
    z ∈ Region F v a := by
  rcases role_cases F a with ⟨_, _, hr⟩ | ⟨_, w, _, _, _, hr⟩
  · rw [hr, mem_singleton] at hj hj' ⊢
    exact le_antisymm (hj' ▸ h') (hj ▸ h)
  · rw [hr] at hj hj' ⊢
    exact F.convex w j j' z hj hj' h h'

theorem start_min (v : V) (a : Origin F v) :
    start F v a ∈ Region F v a ∧ ∀ j ∈ Region F v a, start F v a ≤ j := by
  rcases role_cases F a with ⟨_, _, hr⟩ | ⟨_, w, _, _, he, hr⟩
  · simp [hr]
  · simpa only [he, hr] using And.intro (F.left_mem w) (F.left_le w)

theorem start_not_other {v : V} {a b : Origin F v} (h : a ≠ b) :
    start F v b ∉ Region F v a := by
  have hn : start F v a ≠ start F v b := fun he => h ((start_lt F v).injective he)
  rcases role_cases F a with ⟨_, _, hr⟩ | ⟨_, w, _, hw, hwa, hr⟩
  · simpa [hr] using Ne.symm hn
  rw [hr]
  rcases role_cases F b with ⟨hd, _, _⟩ | ⟨_, u, _, hu, hub, _⟩
  · exact fun hb => (direct_mem F |>.mp hd).2 ⟨w, (child_mem F |>.mp hw).1, hb⟩
  · have hwu : w ≠ u := fun e => hn (hwa.trans (e ▸ hub.symm))
    exact fun hb => Finset.disjoint_left.mp (children_disjoint F hw hu hwu) hb
      (hub.symm ▸ F.left_mem u)

theorem region_order {v : V} {a b : Origin F v} {j j' : C} (hab : a < b)
    (hj : j ∈ Region F v a) (hj' : j' ∈ Region F v b) : j < j' := by
  have hs : start F v a < start F v b := start_lt F v hab
  have h : j < start F v b := by
    by_contra! hn
    exact start_not_other F hab.ne
      (region_convex F v a _ _ _ (start_min F v a).1 hj hs.le hn)
  exact h.trans_le ((start_min F v b).2 j' hj')

theorem region_unique {v : V} {a b : Origin F v} {j : C}
    (ha : j ∈ Region F v a) (hb : j ∈ Region F v b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (lt_irrefl _ (region_order F h ha hb)).elim
  · exact h
  · exact (lt_irrefl _ (region_order F h hb ha)).elim

def origin {v : V} {j : C} (h : j ∈ F.I v) : Origin F v :=
  ((region_cover F v j).mpr h).choose

theorem origin_mem {v : V} {j : C} (h : j ∈ F.I v) :
    j ∈ Region F v (origin F h) := ((region_cover F v j).mpr h).choose_spec

theorem origin_eq {v : V} {j : C} (h : j ∈ F.I v) (a : Origin F v) :
    origin F h = a ↔ j ∈ Region F v a := by
  exact ⟨fun e => e ▸ origin_mem F h, fun ha => region_unique F (origin_mem F h) ha⟩

end
end NgePaidQueue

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

open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace NgePaidQueue
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [LinearOrder C]
variable (F : Forest V C) (k : C → Nat)

abbrev Box (C : Type) := (Nat × Nat) × (C × C)
def rowInBox (B : Box C) (r : V) := B.1.1 ≤ F.level r ∧ F.level r ≤ B.1.2
def colInBox (B : Box C) (j : C) := B.2.1 ≤ j ∧ j ≤ B.2.2

def boundsMarks (α : Configuration F k) (rows : Finset V) (B : Box C) :=
  (∀ r ∈ rows, rowInBox F B r ∧ colInBox B (α.val r)) ∧
    (∃ r ∈ rows, F.level r = B.1.1) ∧
    (∃ r ∈ rows, F.level r = B.1.2) ∧
    (∃ r ∈ rows, α.val r = B.2.1) ∧
    (∃ r ∈ rows, α.val r = B.2.2)

def compatible (v : V) (B : Box C) :=
  ∀ r : V, ¬ F.I r ⊂ F.I v → rowInBox F B r →
    (∀ j : C, colInBox B j → j ∈ F.I r) ∨
    (∀ j : C, colInBox B j → j ∉ F.I r)

def compatibleMarkedBox (α : Configuration F k) (v : V) (B : Box C) :=
  compatible F v B ∧ ∃ rows : Finset V, (∀ r ∈ rows, ¬ F.I r ⊂ F.I v) ∧ boundsMarks F k α rows B

def contained (small large : Box C) :=
  large.1.1 ≤ small.1.1 ∧ small.1.2 ≤ large.1.2 ∧
    large.2.1 ≤ small.2.1 ∧ small.2.2 ≤ large.2.2

-- Use the complete-slice convention in Lemma 7. The visible hull is formed
-- after proper descendants are removed. Every retained row that meets its
-- horizontal slice contains the whole slice, including any unmarked row.
theorem effective_box (α : Configuration F k) (v : V) :
    ∃ B : Box C, boundsMarks F k α (effective F k α v) B ∧
      compatibleMarkedBox F k α v B ∧ rowInBox F B v ∧ colInBox B (α.val v) ∧
      (∀ r : V, r ∈ effective F k α v ↔
        ¬ F.I r ⊂ F.I v ∧ rowInBox F B r ∧ colInBox B (α.val r)) ∧
      (∀ B' : Box C, compatibleMarkedBox F k α v B' →
        rowInBox F B' v → colInBox B' (α.val v) → contained B' B) := by
  let rows := effective F k α v
  have hv : v ∈ rows := self_effective F k α v
  let levels := rows.image F.level
  let cols := rows.image α.val
  have hl : levels.Nonempty := ⟨F.level v, mem_image_of_mem _ hv⟩
  have hc : cols.Nonempty := ⟨α.val v, mem_image_of_mem _ hv⟩
  let B : Box C := ((levels.min' hl, levels.max' hl), (cols.min' hc, cols.max' hc))
  have hrow (r : V) (hr : r ∈ rows) : rowInBox F B r := by
    have he : F.level r ∈ levels := mem_image_of_mem _ hr
    exact ⟨min'_le _ _ he, le_max' _ _ he⟩
  have hcol (r : V) (hr : r ∈ rows) : colInBox B (α.val r) := by
    have he : α.val r ∈ cols := mem_image_of_mem _ hr
    exact ⟨min'_le _ _ he, le_max' _ _ he⟩
  have rowLo : ∃ r ∈ rows, F.level r = B.1.1 := mem_image.mp (min'_mem levels hl)
  have rowHi : ∃ r ∈ rows, F.level r = B.1.2 := mem_image.mp (max'_mem levels hl)
  have colLo : ∃ r ∈ rows, α.val r = B.2.1 := mem_image.mp (min'_mem cols hc)
  have colHi : ∃ r ∈ rows, α.val r = B.2.2 := mem_image.mp (max'_mem cols hc)
  have hbounds : boundsMarks F k α rows B :=
    ⟨fun r hr => ⟨hrow r hr, hcol r hr⟩, rowLo, rowHi, colLo, colHi⟩
  have hslice (j : C) (hj : colInBox B j) : j ∈ F.I v := by
    obtain ⟨r, hr, he⟩ := colLo
    obtain ⟨s, hs, he'⟩ := colHi
    exact F.convex v (α.val r) (α.val s) j ((mem_effective F k).mp hr).2
      ((mem_effective F k).mp hs).2 (he.symm ▸ hj.1) (he'.symm ▸ hj.2)
  have hret (r : V) (hr : r ∈ rows) : ¬ F.I r ⊂ F.I v := ((mem_effective F k).mp hr).1
  refine ⟨B, hbounds, ⟨?_, rows, hret, hbounds⟩, hrow v hv, hcol v hv, ?_, ?_⟩
  · intro r hr _
    by_cases h : ∃ j, colInBox B j ∧ j ∈ F.I r
    · obtain ⟨j, hj, hir⟩ := h
      rcases (compatible_row F (hslice j hj)).mp ⟨hr, hir⟩ with rfl | hh
      · exact Or.inl hslice
      · exact Or.inl fun z hz => hh.subset (hslice z hz)
    · exact Or.inr fun j hj he => h ⟨j, hj, he⟩
  · intro r
    exact ⟨fun hr => ⟨hret r hr, hrow r hr, hcol r hr⟩,
      fun ⟨hr, _, hj⟩ => (mem_effective F k).mpr ⟨hr, hslice _ hj⟩⟩
  · rintro B' ⟨hcompat, rs, hret', hmarks, ⟨r, hr, er⟩, ⟨s, hs, es⟩,
      ⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ hv' hm'
    have hslice' : ∀ j : C, colInBox B' j → j ∈ F.I v :=
      (hcompat v (fun h => lt_irrefl _ h) hv').resolve_right
        (fun he => he _ hm' (α.property.1 v))
    have hall (z : V) (hz : z ∈ rs) : z ∈ rows :=
      (mem_effective F k).mpr ⟨hret' z hz, hslice' _ (hmarks z hz).2⟩
    exact ⟨er ▸ (hrow r (hall r hr)).1, es ▸ (hrow s (hall s hs)).2,
      ex ▸ (hcol x (hall x hx)).1, ey ▸ (hcol y (hall y hy)).2⟩

end
end NgePaidQueue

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

open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace NgePaidQueue
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [LinearOrder C]
variable (F : Forest V C) (k : C → Nat)

def occurrence {m h : Nat} {s : Fin h → Nat} (w : GaussianSamplingAux.Word m h s) (i : Fin m) :
    Fin (s (w.val i)) :=
  (GaussianSamplingAux.positionIso w (w.val i)).symm
    ⟨i, (GaussianSamplingAux.mem_fiber _ _ _).mpr rfl⟩

theorem occurrence_val {m h : Nat} {s : Fin h → Nat} (w : GaussianSamplingAux.Word m h s)
    (i : Fin m) : (occurrence w i).val = preceding w.val i := by
  let p := GaussianSamplingAux.positionIso w (w.val i)
  have hp : (p (occurrence w i)).val = i :=
    congrArg Subtype.val (p.apply_symm_apply _)
  have hh := rank_of_equiv _ p.toEquiv id
    (fun _ _ h => p.strictMono h) (occurrence w i)
  change ((GaussianSamplingAux.fiber w.val (w.val i)).filter fun l => l < (p (occurrence w i)).val).card =
    (occurrence w i).val at hh
  rw [hp] at hh
  exact hh.symm

theorem slot_occurrence {m h : Nat} {s : Fin h → Nat}
    (w : GaussianSamplingAux.Word m h s) (a : Fin h) (j : Fin (s a)) :
    let i := GaussianSamplingAux.sourceSlots w ⟨a,j⟩
    w.val i = a ∧ preceding w.val i = j.val := by
  dsimp only
  let p := GaussianSamplingAux.positionIso w a
  have he : GaussianSamplingAux.sourceSlots w ⟨a,j⟩ = (p j).val := rfl
  rw [he]
  have hv : w.val (p j).val = a := (GaussianSamplingAux.mem_fiber _ _ _).mp (p j).property
  refine ⟨hv, ?_⟩
  unfold preceding
  rw [hv]
  exact rank_of_equiv _ p.toEquiv id (fun _ _ h => p.strictMono h) j

theorem size_direct {v : V} {a : Origin F v} (hd : start F v a ∈ Direct F v) :
    size F k (surplus F k) v a = k (start F v a) := by
  rcases role_cases F a with ⟨_, h, _⟩ | ⟨h, _⟩
  · simp [size, hd, h]
  · exact (h hd).elim

theorem size_child {v : V} {a : Origin F v} {w : V} (hw : w ∈ RoleChildren F v a) :
    size F k (surplus F k) v a = surplus F k w := by
  rcases role_cases F a with ⟨_, h, _⟩ | ⟨hd, u, he, _, _, _⟩
  · simp [h] at hw
  · have hx : w = u := mem_singleton.mp (he ▸ hw)
    simp [size, hd, he, hx]

theorem role_child_exists {v : V} {a : Origin F v} (hd : start F v a ∉ Direct F v) :
    ∃ w, w ∈ RoleChildren F v a := by
  rcases role_cases F a with ⟨h, _⟩ | ⟨_, w, he, _, _, _⟩
  · exact (hd h).elim
  · exact ⟨w, he.symm ▸ mem_singleton_self w⟩

theorem role_child_unique {v : V} {a : Origin F v} {u w : V}
    (hu : u ∈ RoleChildren F v a) (hw : w ∈ RoleChildren F v a) : u = w := by
  obtain ⟨hu, hu'⟩ := (role_child_mem F).mp hu
  obtain ⟨hw, hw'⟩ := (role_child_mem F).mp hw
  exact child_of_start F hu hw (hu'.symm.trans hw')

def slotColor (v : V) (a : Origin F v) (j : Fin (size F k (surplus F k) v a))
    (get : ∀ w ∈ Children F v, Fin (surplus F k w) → C) : C :=
  if hd : start F v a ∈ Direct F v then start F v a
  else
    let w := (role_child_exists F hd).choose
    let hw := (role_child_exists F hd).choose_spec
    get w ((role_child_mem F).mp hw).1 (Fin.cast (size_child F k hw) j)

theorem slotColor_direct {v : V} {a : Origin F v} {j : Fin (size F k (surplus F k) v a)}
    (get : ∀ w ∈ Children F v, Fin (surplus F k w) → C) (hd : start F v a ∈ Direct F v) :
    slotColor F k v a j get = start F v a := by simp [slotColor, hd]

theorem slotColor_child {v : V} {a : Origin F v} {w : V} {j : Fin (size F k (surplus F k) v a)}
    (get : ∀ w ∈ Children F v, Fin (surplus F k w) → C) (hw : w ∈ RoleChildren F v a) :
    slotColor F k v a j get = get w ((role_child_mem F).mp hw).1 (Fin.cast (size_child F k hw) j) := by
  have hd : start F v a ∉ Direct F v := by
    rcases role_cases F a with ⟨_, h, _⟩ | ⟨hd, _⟩
    · simp [h] at hw
    · exact hd
  rw [slotColor, dite_eq_right hd]
  let u := (role_child_exists F hd).choose
  have hu : u ∈ RoleChildren F v a := (role_child_exists F hd).choose_spec
  change get u ((role_child_mem F).mp hu).1 (Fin.cast (size_child F k hu) j) = _
  have he := role_child_unique F hu hw
  subst w
  rfl

def decodeOutput (words : Tuple F k) : Output F k :=
  (measure fun v => (F.I v).card).wf.fix (fun v get i =>
    slotColor F k v ((words v).val i) (occurrence (words v) i)
      (fun w hw j => get w (card_lt_card ((child_mem F).mp hw).1) j.succ))

theorem decodeOutput_eq (words : Tuple F k) (v : V) (i : Fin (RowCount F k v)) :
    decodeOutput F k words v i = slotColor F k v ((words v).val i) (occurrence (words v) i)
      (fun w _ j => decodeOutput F k words w j.succ) := by
  unfold decodeOutput
  rw [WellFounded.fix_eq]

theorem decode_follows (words : Tuple F k) : Follows F k words (decodeOutput F k words) := by
  intro v
  induction v using (measure fun v => (F.I v).card).wf.induction with
  | h v ih =>
    intro i
    let a := (words v).val i
    let l := occurrence (words v) i
    let out := decodeOutput F k words
    have he : out v i = slotColor F k v a l (fun w _ j => out w j.succ) :=
      decodeOutput_eq F k words v i
    change out v i ∈ Region F v a ∧ (start F v a ∈ Direct F v → out v i = start F v a) ∧
      (∀ w ∈ RoleChildren F v a, ∃ j : Fin (surplus F k w),
        j.val = preceding (words v).val i ∧ out v i = out w j.succ)
    rcases role_cases F a with ⟨hd, hc, hr⟩ | ⟨hd, w, hc, hw, _, hr⟩
    · rw [he, slotColor_direct F k _ hd, hr, hc]
      exact ⟨mem_singleton_self _, fun _ => rfl, by simp⟩
    · have hmem : w ∈ RoleChildren F v a := hc.symm ▸ mem_singleton_self w
      let j := Fin.cast (size_child F k hmem) l
      have hout : out v i = out w j.succ := he.trans (slotColor_child F k _ hmem)
      obtain ⟨hj, _, _⟩ := ih w (card_lt_card ((child_mem F).mp hw).1) j.succ
      have hi : out w j.succ ∈ F.I w := (mem_region F).mp hj |>.1
      refine ⟨by rw [hout, hr]; exact hi, fun h => (hd h).elim, ?_⟩
      intro u hu
      have h : u = w := mem_singleton.mp (hc ▸ hu)
      subst u
      exact ⟨j, occurrence_val (words v) i, hout⟩

-- A fixed family of origin words determines every output uniquely by
-- well-founded induction on interval cardinality.
theorem follows_unique {words : Tuple F k} {out out' : Output F k}
    (h : Follows F k words out) (h' : Follows F k words out') : out = out' := by
  funext v
  induction v using (measure fun v => (F.I v).card).wf.induction with
  | h v ih =>
    funext i
    let a := (words v).val i
    have hl := h v i
    have hr := h' v i
    rcases role_cases F a with ⟨hd, _, _⟩ | ⟨_, w, he, hw, _, _⟩
    · exact (hl.2.1 hd).trans (hr.2.1 hd).symm
    · have hm : w ∈ RoleChildren F v a := he.symm ▸ mem_singleton_self w
      obtain ⟨j, hj, hcolor⟩ := hl.2.2 w hm
      obtain ⟨j', hj', hcolor'⟩ := hr.2.2 w hm
      have hindex : j = j' := Fin.ext (hj.trans hj'.symm)
      rw [hcolor, hcolor', hindex, ih w (card_lt_card ((child_mem F).mp hw).1)]

end
end NgePaidQueue

open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace NgePaidQueue
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [LinearOrder C]
variable (F : Forest V C) (k : C → Nat)

abbrev RootZero := ∀ v : V, (¬ ∃ w, F.I v ⊂ F.I w) → surplus F k v = 0

theorem follows_at_slot {words : Tuple F k} {out : Output F k} (h : Follows F k words out)
    (v : V) (a : Origin F v) (l : Fin (size F k (surplus F k) v a)) :
    let i := GaussianSamplingAux.sourceSlots (words v) ⟨a, l⟩
    (start F v a ∈ Direct F v → out v i = start F v a) ∧
    (∀ w (hw : w ∈ RoleChildren F v a), out v i = out w (Fin.cast (size_child F k hw) l).succ) := by
  dsimp only
  let i := GaussianSamplingAux.sourceSlots (words v) ⟨a, l⟩
  obtain ⟨hi, hl⟩ := slot_occurrence (words v) a l
  obtain ⟨_, hd, hc⟩ := h v i
  change (words v).val i = a at hi
  change preceding (words v).val i = l.val at hl
  change (start F v ((words v).val i) ∈ Direct F v → out v i =
    start F v ((words v).val i)) at hd
  change ∀ w ∈ RoleChildren F v ((words v).val i), ∃ j : Fin (surplus F k w),
    j.val = preceding (words v).val i ∧ out v i = out w j.succ at hc
  refine ⟨fun ha => hd (by simpa only [hi] using ha) |>.trans (congrArg (start F v) hi), ?_⟩
  intro w hw
  obtain ⟨j, hj, he⟩ := hc w (by simpa only [hi] using hw)
  have hji : j = Fin.cast (size_child F k hw) l := Fin.ext (hj.trans hl)
  exact he.trans (congrArg (fun p : Fin (surplus F k w) => out w p.succ) hji)

-- Count one original color at a time. Reindex positions by their origin and
-- occurrence number. The child contribution is exactly its ordered tail.
def tailCount (out : Output F k) (j : C) (v : V) : Nat :=
  ∑ i : Fin (surplus F k v), if out v i.succ = j then 1 else 0

theorem sum_partition {A B : Type} [Fintype A] [DecidableEq B] (parts : A → Finset B)
    (s : Finset B) (h : ∀ b, b ∈ s ↔ ∃ a, b ∈ parts a)
    (hu : ∀ a a' b, b ∈ parts a → b ∈ parts a' → a = a') (f : B → Nat) :
    (∑ a, (parts a).sum f) = s.sum f := by
  have hs : univ.biUnion parts = s := by
    ext b
    simp only [mem_biUnion, mem_univ, true_and, h b]
  rw [← hs, Finset.sum_biUnion]
  intro a _ a' _ hn
  exact Finset.disjoint_left.mpr (fun b hb hb' => hn (hu a a' b hb hb'))

theorem direct_sum (v : V) (j : C) :
    (∑ a : Origin F v, if start F v a ∈ Direct F v then
      (if start F v a = j then k (start F v a) else 0) else 0) =
      if j ∈ Direct F v then k j else 0 := by
  by_cases hd : j ∈ Direct F v
  · obtain ⟨a, ha⟩ := direct_start F hd
    rw [ite_eq_left hd, Finset.sum_eq_single a]
    · simp [ha, hd]
    · intro a' _ hn
      have hne : start F v a' ≠ j := fun h => hn ((start_lt F v).injective (h.trans ha.symm))
      simp [hne]
    · simp
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro a _
    by_cases he : start F v a = j
    · simp [he, hd]
    · simp [he]

theorem count_step {words : Tuple F k} {out : Output F k} (h : Follows F k words out)
    (v : V) (j : C) :
    (∑ i : Fin (RowCount F k v), if out v i = j then 1 else 0) =
      (if j ∈ Direct F v then k j else 0) + (Children F v).sum (tailCount F k out j) := by
  let term := fun i : Fin (RowCount F k v) => if out v i = j then (1 : Nat) else 0
  let s := size F k (surplus F k) v
  let p := GaussianSamplingAux.sourceSlots (words v)
  let d := fun a : Origin F v => if start F v a ∈ Direct F v then
    (if start F v a = j then k (start F v a) else 0) else 0
  have hslot (a : Origin F v) :
      (∑ l : Fin (s a), term (p ⟨a,l⟩)) =
        d a + (RoleChildren F v a).sum (tailCount F k out j) := by
    rcases role_cases F a with ⟨hd, hc, _⟩ | ⟨hd, w, hc, _, _, _⟩
    · have he (l : Fin (s a)) : term (p ⟨a,l⟩) =
          if start F v a = j then 1 else 0 :=
        if_congr (Iff.of_eq (congrArg (fun x => x = j) ((follows_at_slot F k h v a l).1 hd))) rfl rfl
      simp only [he, d, hd, ite_true, hc, sum_empty, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change size F k (surplus F k) v a * (if start F v a = j then 1 else 0) = _
      rw [size_direct F k hd]
      split <;> simp
    · have hw : w ∈ RoleChildren F v a := hc.symm ▸ mem_singleton_self w
      simp only [d, hd, ite_false, hc, Finset.sum_singleton, zero_add, tailCount]
      apply Fintype.sum_equiv (finCongr (size_child F k hw))
      intro l
      exact if_congr (Iff.of_eq (congrArg (fun x => x = j) ((follows_at_slot F k h v a l).2 w hw))) rfl rfl
  have hchildren : (∑ a : Origin F v, (RoleChildren F v a).sum (tailCount F k out j)) =
      (Children F v).sum (tailCount F k out j) := by
    apply sum_partition
    · intro w
      exact ⟨fun hw => ⟨(child_start F hw).choose, (child_start F hw).choose_spec.1⟩,
        fun ⟨_, hw⟩ => ((role_child_mem F).mp hw).1⟩
    · intro a a' w ha ha'
      exact (start_lt F v).injective (((role_child_mem F).mp ha).2.trans
        ((role_child_mem F).mp ha').2.symm)
  calc
    (∑ i, term i) = ∑ x : Σ a : Origin F v, Fin (s a), term (p x) :=
      (Fintype.sum_equiv p (fun x => term (p x)) term (fun _ => rfl)).symm
    _ = ∑ a : Origin F v, ∑ l : Fin (s a), term (p ⟨a,l⟩) := Fintype.sum_sigma _
    _ = (∑ a : Origin F v, d a) + (Children F v).sum (tailCount F k out j) := by
      simp only [hslot, Finset.sum_add_distrib, hchildren]
    _ = _ := congrArg (fun t => t + (Children F v).sum (tailCount F k out j)) (direct_sum F k v j)

theorem total_direct (attained : Nonempty (Configuration F k)) (j : C) :
    (∑ v : V, if j ∈ Direct F v then k j else 0) = k j := by
  by_cases h : ∃ v, j ∈ Direct F v
  · obtain ⟨v, hv⟩ := h
    rw [Finset.sum_eq_single v, ite_eq_left hv]
    · intro w _ hn
      exact ite_eq_right (fun hw => hn (direct_unique F hw hv))
    · simp
  · obtain ⟨α⟩ := attained
    have hn (r : V) : α.val r ≠ j := by
      intro he
      exact h (direct_exists F (he ▸ α.property.1 r))
    have hz := congrFun α.property.2 j
    change (univ.filter fun r => α.val r = j).card = k j at hz
    have hd (v : V) : j ∉ Direct F v := fun hv => h ⟨v, hv⟩
    simp [hn] at hz
    simp [hd, ← hz]

theorem total_tails (rootZero : RootZero F k) (out : Output F k) (j : C) :
    (∑ v : V, (Children F v).sum (tailCount F k out j)) = ∑ v : V, tailCount F k out j v := by
  classical
  let s : Finset V := univ.filter fun w => ∃ v, F.I w ⊂ F.I v
  have hs : (∑ v : V, (Children F v).sum (tailCount F k out j)) =
      s.sum (tailCount F k out j) := by
    apply sum_partition
    · intro w
      simp only [s, mem_filter_univ]
      exact ⟨fun h => ⟨(child_parent F h).choose, (child_parent F h).choose_spec.1⟩,
        fun ⟨v, hv⟩ => ⟨v, ((child_mem F).mp hv).1⟩⟩
    · intro v v' w hv hv'
      have h := (child_parent F ⟨v, ((child_mem F).mp hv).1⟩).choose_spec.2
      exact (h v hv).trans (h v' hv').symm
  rw [hs]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  have hr : ¬ ∃ w, F.I v ⊂ F.I w := by simpa [s] using hv
  have hz := rootZero v hr
  exact Finset.sum_eq_zero (fun i _ => (Nat.not_lt_zero _ (i.isLt.trans_le hz.le)).elim)

/-- Head plus tail equals the incoming allocation. Sum over all arcs, then
cancel every child tail against the same tail at its own vertex. Roots have
empty tails. This is the bottom-up conservation argument of Lemma 7
written as a single finite-sum identity for each original column. -/
theorem content_heads (attained : Nonempty (Configuration F k)) (rootZero : RootZero F k)
    {words : Tuple F k} {out : Output F k} (h : Follows F k words out) :
    Content (fun v => out v 0) = k := by
  funext j
  have hs (v : V) :
      (if out v 0 = j then 1 else 0) + tailCount F k out j v =
      (if j ∈ Direct F v then k j else 0) + (Children F v).sum (tailCount F k out j) := by
    rw [← count_step F k h v j, Fin.sum_univ_succ]
    rfl
  have H := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hs v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, total_direct F k attained,
    total_tails F k rootZero] at H
  exact (Finset.card_filter _ _).trans (Nat.add_right_cancel H)

def decoded (attained : Nonempty (Configuration F k)) (rootZero : RootZero F k)
    (words : Tuple F k) : Configuration F k :=
  let out := decodeOutput F k words
  ⟨fun v => out v 0, fun v => ((mem_region F).mp (decode_follows F k words v 0).1).1,
    content_heads F k attained rootZero (decode_follows F k words)⟩

theorem decoded_encode (hn : Nonnegative F k) (attained : Nonempty (Configuration F k))
    (rootZero : RootZero F k) (α : Configuration F k) :
    decoded F k attained rootZero (encode F k hn α) = α := by
  have he := follows_unique F k (decode_follows F k (encode F k hn α)) (encode_follows F k hn α)
  apply Subtype.ext
  funext v
  change decodeOutput F k (encode F k hn α) v 0 = α.val v
  rw [he, markedOutput_head]

-- Once the heads are fixed, the root outputs are fixed. A child's tail
-- is the corresponding ordered restriction of the known parent output.
theorem follows_injective [Fintype C] (rootZero : RootZero F k) {words words' : Tuple F k}
    {out out' : Output F k} (h : Follows F k words out) (h' : Follows F k words' out')
    (hh : ∀ v, out v 0 = out' v 0) : words = words' := by
  have equiv_word (v : V) (he : out v = out' v) : words v = words' v := by
    apply Subtype.ext
    funext i
    exact region_unique F ((h v i).1) (by rw [he]; exact (h' v i).1)
  have eq_out (v : V) : out v = out' v := by
    induction v using (measure fun v => Fintype.card C - (F.I v).card).wf.induction with
    | h v ih =>
      have ht (j : Fin (surplus F k v)) : out v j.succ = out' v j.succ := by
        by_cases hex : ∃ w, F.I v ⊂ F.I w
        · obtain ⟨p, hp, _⟩ := child_parent F hex
          have hlt := card_lt_card ((child_mem F).mp hp).1
          have hbound : (F.I p).card ≤ Fintype.card C := Finset.card_le_univ _
          have hm : Fintype.card C - (F.I p).card < Fintype.card C - (F.I v).card := by omega
          have he := ih p hm
          have hew := equiv_word p he
          obtain ⟨a, ha, _⟩ := child_start F hp
          let l := Fin.cast (size_child F k ha).symm j
          have hl : Fin.cast (size_child F k ha) l = j := Fin.ext rfl
          have h₁ := (follows_at_slot F k h p a l).2 v ha
          have h₂ := (follows_at_slot F k h' p a l).2 v ha
          rw [hew, he, hl] at h₁
          rw [hl] at h₂
          exact h₁.symm.trans h₂
        · have hz := rootZero v hex
          exact (Nat.not_lt_zero _ (j.isLt.trans_le hz.le)).elim
      funext i
      exact Fin.cases (hh v) ht i
  funext v
  exact equiv_word v (eq_out v)

end
end NgePaidQueue

open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace NgePaidQueue
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [LinearOrder C]
variable (F : Forest V C) (k : C → Nat)

def queueOutput (α : Configuration F k) (queues : QueueFamily F k) : Output F k :=
  fun v => Fin.cases (α.val v) (queues v)

theorem queue_sample [Fintype C] (hn : Nonnegative F k) (attained : Nonempty (Configuration F k))
    (rootZero : RootZero F k) :
    ∃ sample : Tuple F k ≃ Configuration F k,
      ∀ words : Tuple F k, let α := sample words
        ∃! queues : QueueFamily F k, ∀ (v : V) (i : Fin (RowCount F k v)),
          let word := (words v).val
          let a := word i
          let color := queueOutput F k α queues v i
          color ∈ Region F v a ∧
          (start F v a ∈ Direct F v → color = start F v a) ∧
          (∀ w ∈ RoleChildren F v a, ∃ j : Fin (surplus F k w),
            j.val = preceding word i ∧ color = queues w j) ∧
          (∃ r ∈ effective F k α v, rowRank F k α v r = i.val ∧ color = α.val r) := by
  let d := decoded F k attained rootZero
  have hi : Function.Injective d := fun x y h =>
    follows_injective F k rootZero (decode_follows F k x) (decode_follows F k y) (fun v =>
      congrArg (fun a : Configuration F k => a.val v) h)
  have hs : Function.Surjective d := fun α => ⟨encode F k hn α, decoded_encode F k hn attained rootZero α⟩
  let e := Equiv.ofBijective d ⟨hi, hs⟩
  refine ⟨e, fun words => ?_⟩
  let α := e words
  have he : encode F k hn α = words := hi (decoded_encode F k hn attained rootZero α)
  let out := markedOutput F k hn α
  have hf : Follows F k words out := he ▸ encode_follows F k hn α
  let q : QueueFamily F k := fun v j => out v j.succ
  have hq : queueOutput F k α q = out := by
    funext v i
    exact Fin.cases (motive := fun i => queueOutput F k α q v i = out v i)
      (markedOutput_head F k hn α v).symm (fun _ => rfl) i
  refine ⟨q, ?_, ?_⟩
  · intro v i
    have hv := hf v i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hq]; exact hv.1
    · rw [hq]; exact hv.2.1
    · rw [hq]; exact hv.2.2
    · let r := order F k hn α v i
      refine ⟨r.val, r.property, rowOrder_rank F k α v (effective_card F k α v (hn v)) i, ?_⟩
      rw [hq]
      rfl
  · intro q' h
    have hfollow : Follows F k words (queueOutput F k α q') := fun v i =>
      let hv := h v i
      ⟨hv.1, hv.2.1, hv.2.2.1⟩
    have heq := follows_unique F k hfollow (hq.symm ▸ hf : Follows F k words (queueOutput F k α q))
    funext v j
    exact congrArg (fun output : Output F k => output v j.succ) heq

abbrev Allocation (α : Configuration F k) (v : V) :=
  { place : ↥(effective F k α v) → Origin F v //
    (∀ a : Origin F v, (univ.filter fun r => place r = a).card = size F k (surplus F k) v a) ∧
    (∀ r : ↥(effective F k α v), Region F v (place r) ⊆ F.I r.val) }

theorem paid_allocation (hn : Nonnegative F k) (α : Configuration F k) (v : V) :
    ∃ o : Fin (RowCount F k v) ≃ ↥(effective F k α v),
      (∀ i, rowRank F k α v (o i).val = i.val) ∧
      (∃ allocate : Words F k v ≃ Allocation F k α v,
        ∀ (word : Words F k v) i, (allocate word).val (o i) = word.val i) := by
  let o := order F k hn α v
  let transport := Equiv.arrowCongr o (Equiv.refl (Origin F v))
  have ht (f : Fin (RowCount F k v) → Origin F v) (r : ↥(effective F k α v)) :
      transport f r = f (o.symm r) := rfl
  have hc (f : Fin (RowCount F k v) → Origin F v) (a : Origin F v) :
      (GaussianSamplingAux.fiber f a).card = (univ.filter fun r => transport f r = a).card := by
    refine Finset.card_bij (fun i _ => o i) ?_ ?_ ?_
    · intro i hi
      simpa [ht] using (GaussianSamplingAux.mem_fiber f a i).mp hi
    · intro i _ j _ h
      exact o.injective h
    · intro r hr
      have h := (mem_filter_univ r).mp hr
      exact ⟨o.symm r, (GaussianSamplingAux.mem_fiber f a _).mpr (by simpa only [ht] using h),
        o.apply_symm_apply r⟩
  refine ⟨o, rowOrder_rank F k α v (effective_card F k α v (hn v)), ?_⟩
  let t : Words F k v ≃ Allocation F k α v := Equiv.subtypeEquiv transport (fun f => by
    simp only [GaussianSamplingAux.words, mem_filter_univ]
    constructor
    · intro hf
      refine ⟨fun a => (hc f a).symm.trans (hf a), fun r j hj => ?_⟩
      exact effective_subset F k r.property ((mem_region F).mp hj).1
    · intro hf a
      exact (hc f a).trans (hf.1 a))
  refine ⟨t, fun word i => ?_⟩
  change word.val (o.symm (o i)) = word.val i
  rw [Equiv.symm_apply_apply]

theorem weight_sum :
    (∑ words : Tuple F k, (Polynomial.X : Polynomial Int) ^
      ∑ v : V, GaussianSamplingAux.inv (words v).val) =
      ∏ v : V, GaussianSamplingAux.multi (RowCount F k v) (Starts F v).card
        (size F k (surplus F k) v) := by
  let W := fun (v : V) (w : Words F k v) => GaussianSamplingAux.weight w.val
  have h (v : V) : (∑ w : Words F k v, W v w) =
      GaussianSamplingAux.multi (RowCount F k v) (Starts F v).card (size F k (surplus F k) v) := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach
      (GaussianSamplingAux.words (RowCount F k v) (Starts F v).card (size F k (surplus F k) v))
      (fun w => GaussianSamplingAux.weight w)
  simp_rw [← Finset.prod_pow_eq_pow_sum, ← h]
  exact (Fintype.prod_sum W).symm

theorem paid_gaussian (hn : Nonnegative F k) (attained : Nonempty (Configuration F k)) (v : V) :
    GaussianSamplingAux.multi (RowCount F k v) (Starts F v).card (size F k (surplus F k) v) =
    ∏ a : Origin F v,
      GaussianSamplingAux.gauss (∑ z ∈ Iic a, size F k (surplus F k) v z) (size F k (surplus F k) v a) := by
  obtain ⟨α⟩ := attained
  let word := encode F k hn α v
  -- The attained marking gives an origin word with the listed counts.
  -- Counting its fibers verifies the total needed by the registered
  -- parabolic Gaussian factorization.
  have ht := GaussianSamplingAux.card_fibers word.val
  simp_rw [GaussianSamplingAux.card_fiber word] at ht
  exact GaussianSamplingAux.successive ht

end
end NgePaidQueue

open Finset
set_option linter.unusedSectionVars false

namespace NgePaidQueue
section Matching

variable {n : Nat}
variable (M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Fin (2 * n))))

noncomputable def arcs : Finset (Fin (2 * n) × Fin (2 * n)) :=
  @Finset.filter _ (fun p => p.1 < p.2 ∧ M.Adj p.1 p.2) (Classical.decPred _) univ

abbrev Arc := ↥(arcs M)

def interval (v : Arc M) : Finset (Fin (2 * n - 1)) :=
  univ.filter fun j => v.val.1.val ≤ j.val ∧ j.val < v.val.2.val

def leftGap (v : Arc M) : Fin (2 * n - 1) :=
  ⟨v.val.1.val, by
    have h : v.val.1.val < v.val.2.val := (show v.val.1 < v.val.2 ∧ M.Adj v.val.1 v.val.2 by
      simpa only [arcs, mem_filter_univ] using v.property).1
    have h' := v.val.2.isLt
    omega⟩

theorem leftGap_mem (v : Arc M) : leftGap M v ∈ interval M v := by
  have h : v.val.1 < v.val.2 ∧ M.Adj v.val.1 v.val.2 := by
    simpa only [arcs, mem_filter_univ] using v.property
  simpa only [interval, mem_filter_univ, leftGap, le_refl, true_and] using (show v.val.1.val < v.val.2.val from h.1)

theorem ends_le {v w : Arc M} (h : interval M v ⊆ interval M w) :
    w.val.1.val ≤ v.val.1.val ∧ v.val.2.val ≤ w.val.2.val := by
  have hl := h (leftGap_mem M v)
  have hv : v.val.1 < v.val.2 ∧ M.Adj v.val.1 v.val.2 := by
    simpa only [arcs, mem_filter_univ] using v.property
  have hv' : v.val.1.val < v.val.2.val := hv.1
  have hb := v.val.2.isLt
  let r : Fin (2 * n - 1) := ⟨v.val.2.val - 1, by omega⟩
  have hr : r ∈ interval M v := by
    simp only [interval, mem_filter_univ, r]
    omega
  have hright := h hr
  simp only [interval, mem_filter_univ, leftGap, r] at hl hright
  exact ⟨hl.1, by omega⟩

theorem interval_injective : Function.Injective (interval M) := by
  intro v w h
  obtain ⟨h₁, h₂⟩ := ends_le M h.le
  obtain ⟨h₃, h₄⟩ := ends_le M h.ge
  exact Subtype.ext (Prod.ext (Fin.ext (Nat.le_antisymm h₃ h₁)) (Fin.ext (Nat.le_antisymm h₂ h₄)))

def matchingForest
    (lam : ∀ v w : Arc M, interval M v ⊆ interval M w ∨ interval M w ⊆ interval M v ∨
      Disjoint (interval M v) (interval M w)) :
    Forest (Arc M) (Fin (2 * n - 1)) where
  I := interval M
  level v := v.val.2.val - v.val.1.val
  left := leftGap M
  key := Fin.val
  key_inj := fun _ _ h => Fin.ext h
  left_mem := leftGap_mem M
  left_le := by
    intro v j hj
    exact ((mem_filter_univ j).mp hj).1
  convex := by
    intro v j j' z hj hj' h h'
    simp only [interval, mem_filter_univ] at hj hj' ⊢
    have hz : j.val ≤ z.val := h
    have hz' : z.val ≤ j'.val := h'
    exact ⟨hj.1.trans hz, hz'.trans_lt hj'.2⟩
  level_lt := by
    intro v w h
    obtain ⟨hl, hr⟩ := ends_le M h.subset
    have hv := ((mem_filter_univ (leftGap M v)).mp (leftGap_mem M v)).2
    change v.val.1.val < v.val.2.val at hv
    by_contra! h'
    have hl' : w.val.1 = v.val.1 := Fin.ext (by omega)
    have hr' : v.val.2 = w.val.2 := Fin.ext (by omega)
    have he : v = w := Subtype.ext (Prod.ext hl'.symm hr')
    exact (lt_irrefl _ (he ▸ h))
  inj := interval_injective M
  lam := lam

end Matching
end NgePaidQueue

theorem CanonicalPaidPostorderConfigurationSampling : (
∀ n : _root_.Nat, 0 < n →
  let Point := _root_.Fin (2 * n)
  let Column := _root_.Fin (2 * n - 1)
  ∀ M : _root_.SimpleGraph.Subgraph (⊤ : _root_.SimpleGraph Point),
    _root_.SimpleGraph.Subgraph.IsPerfectMatching M →
    (∀ a b c d : Point, a < b → b < c → c < d →
      ¬ (_root_.SimpleGraph.Subgraph.Adj M a c ∧
         _root_.SimpleGraph.Subgraph.Adj M b d)) →
    let arcs : _root_.Finset (Point × Point) :=
      @_root_.Finset.filter (Point × Point)
        (fun p => p.1 < p.2 ∧ _root_.SimpleGraph.Subgraph.Adj M p.1 p.2)
        (_root_.Classical.decPred _) _root_.Finset.univ
    let Arc := ↥arcs
    let interval := fun v : Arc =>
      _root_.Finset.filter
        (fun j : Column => v.val.1.val ≤ j.val ∧ j.val < v.val.2.val)
        _root_.Finset.univ
    let inside := fun w v : Arc => interval w ⊂ interval v
    let children := fun v : Arc =>
      @_root_.Finset.filter Arc
        (fun w => inside w v ∧ ¬ ∃ u : Arc, inside w u ∧ inside u v)
        (_root_.Classical.decPred _) _root_.Finset.univ
    let direct := fun v : Arc =>
      @_root_.Finset.filter Column
        (fun j => ¬ ∃ w : Arc, inside w v ∧ j ∈ interval w)
        (_root_.Classical.decPred _) (interval v)
    let subtreeSize := fun v : Arc =>
      _root_.Finset.card
        (@_root_.Finset.filter Arc (fun w => interval w ⊆ interval v)
          (_root_.Classical.decPred _) _root_.Finset.univ)
    let valid := fun α : Arc → Column => ∀ v : Arc, α v ∈ interval v
    let content := fun (α : Arc → Column) (j : Column) =>
      _root_.Finset.card (_root_.Finset.filter (fun v : Arc => α v = j) _root_.Finset.univ)
    ∀ k : Column → _root_.Nat,
      (∃ α : Arc → Column, valid α ∧ content α = k) →
      let Configuration := {α : Arc → Column // valid α ∧ content α = k}
      let surplus := fun v : Arc =>
        _root_.Int.toNat (_root_.Int.ofNat (_root_.Finset.sum (interval v) k) -
          _root_.Int.ofNat (subtreeSize v))
      let rowCount := fun v : Arc => surplus v + 1
      let roleStarts := fun v : Arc =>
        @_root_.Finset.filter Column
          (fun j => j ∈ direct v ∨ ∃ w ∈ children v, j.val = w.val.1.val)
          (_root_.Classical.decPred _) (interval v)
      let Origin := fun v : Arc => _root_.Fin (_root_.Finset.card (roleStarts v))
      let start := fun (v : Arc) (a : Origin v) =>
        ((_root_.Finset.orderIsoOfFin (roleStarts v) rfl) a).val
      let roleChildren := fun (v : Arc) (a : Origin v) =>
        _root_.Finset.filter (fun w => (start v a).val = w.val.1.val) (children v)
      let region := fun (v : Arc) (a : Origin v) =>
        @_root_.Finset.filter Column
          (fun j => (start v a ∈ direct v ∧ j = start v a) ∨
            ∃ w ∈ roleChildren v a, j ∈ interval w)
          (_root_.Classical.decPred _) (interval v)
      let multiplicity := fun (v : Arc) (a : Origin v) =>
        (if start v a ∈ direct v then k (start v a) else 0) +
          _root_.Finset.sum (roleChildren v a) surplus
      let q : _root_.Polynomial _root_.Int := _root_.Polynomial.X
      let positions {m h : _root_.Nat} (word : _root_.Fin m → _root_.Fin h) (a : _root_.Fin h) :=
        _root_.Finset.filter (fun i => word i = a) _root_.Finset.univ
      let originWords (m h : _root_.Nat) (sizes : _root_.Fin h → _root_.Nat) :=
        _root_.Finset.filter
          (fun word : _root_.Fin m → _root_.Fin h =>
            ∀ a : _root_.Fin h, _root_.Finset.card (positions word a) = sizes a)
          _root_.Finset.univ
      let invCount {m h : _root_.Nat} (word : _root_.Fin m → _root_.Fin h) :=
        _root_.Finset.card (_root_.Finset.filter
          (fun ij : _root_.Fin m × _root_.Fin m => ij.1 < ij.2 ∧ word ij.2 < word ij.1)
          _root_.Finset.univ)
      let localWords := fun v : Arc =>
        originWords (rowCount v) (_root_.Finset.card (roleStarts v)) (multiplicity v)
      let WordTuple := (v : Arc) → ↥(localWords v)
      let TupleSet : _root_.Finset WordTuple := _root_.Finset.univ
      let localWeight := fun v : Arc =>
        _root_.Finset.sum (localWords v) (fun word => q ^ invCount word)
      let phi :=
        _root_.Finset.prod (_root_.Finset.univ : _root_.Finset Arc) localWeight
      let gaussian (y z : _root_.Nat) :=
        _root_.Finset.sum
          (originWords y 2 (_root_.Fin.cases z (fun _ : _root_.Fin 1 => y - z)))
          (fun word => q ^ invCount word)
      let cumulativeSize := fun (v : Arc) (a : Origin v) =>
        _root_.Finset.sum (_root_.Finset.Iic a) (multiplicity v)
      let retained := fun (v r : Arc) => ¬ inside r v
      let rowLevel := fun r : Arc =>
        r.val.2.val - r.val.1.val
      let effectiveRows := fun (α : Configuration) (v : Arc) =>
        @_root_.Finset.filter Arc
          (fun r => retained v r ∧ α.val r ∈ interval v)
          (_root_.Classical.decPred _) _root_.Finset.univ
      let rowRank (α : Configuration) (v r : Arc) :=
        _root_.Finset.card (_root_.Finset.filter
          (fun s => rowLevel s < rowLevel r) (effectiveRows α v))
      let EffectiveRow := fun (α : Configuration) (v : Arc) => ↥(effectiveRows α v)
      let Allocation := fun (α : Configuration) (v : Arc) =>
        { place : EffectiveRow α v → Origin v //
          (∀ a : Origin v, _root_.Finset.card (_root_.Finset.filter
            (fun r : EffectiveRow α v => place r = a) _root_.Finset.univ) = multiplicity v a) ∧
          (∀ r : EffectiveRow α v, region v (place r) ⊆ interval r.val) }
      let QueueFamily := (v : Arc) → _root_.Fin (surplus v) → Column
      let queueOutput (α : Configuration) (queues : QueueFamily) (v : Arc) :
          _root_.Fin (rowCount v) → Column :=
        _root_.Fin.cases (α.val v) (queues v)
      let preceding := fun {m h : _root_.Nat} (word : _root_.Fin m → _root_.Fin h)
          (i : _root_.Fin m) =>
        _root_.Finset.card (_root_.Finset.filter (fun j => j < i) (positions word (word i)))
      let Box := (_root_.Nat × _root_.Nat) × (Column × Column)
      let rowInBox := fun (box : Box) (r : Arc) =>
        box.1.1 ≤ rowLevel r ∧ rowLevel r ≤ box.1.2
      let colInBox := fun (box : Box) (j : Column) =>
        box.2.1 ≤ j ∧ j ≤ box.2.2
      let boundsMarks := fun (α : Configuration) (rows : _root_.Finset Arc) (box : Box) =>
        (∀ r ∈ rows, rowInBox box r ∧ colInBox box (α.val r)) ∧
        (∃ r ∈ rows, rowLevel r = box.1.1) ∧
        (∃ r ∈ rows, rowLevel r = box.1.2) ∧
        (∃ r ∈ rows, α.val r = box.2.1) ∧
        (∃ r ∈ rows, α.val r = box.2.2)
      let compatible := fun (v : Arc) (box : Box) =>
        ∀ r : Arc, retained v r → rowInBox box r →
          (∀ j : Column, colInBox box j → j ∈ interval r) ∨
          (∀ j : Column, colInBox box j → j ∉ interval r)
      let compatibleMarkedBox := fun (α : Configuration) (v : Arc) (box : Box) =>
        compatible v box ∧
          ∃ rows : _root_.Finset Arc, (∀ r ∈ rows, retained v r) ∧ boundsMarks α rows box
      let contained := fun (small large : Box) =>
        large.1.1 ≤ small.1.1 ∧ small.1.2 ≤ large.1.2 ∧
        large.2.1 ≤ small.2.1 ∧ small.2.2 ≤ large.2.2
      (∃ sample : _root_.Equiv WordTuple Configuration,
        ∀ words : WordTuple,
          let α := sample words
          ∃! queues : QueueFamily, ∀ (v : Arc) (i : _root_.Fin (rowCount v)),
            let word := (words v).val
            let a := word i
            let color := queueOutput α queues v i
            color ∈ region v a ∧
            (start v a ∈ direct v → color = start v a) ∧
            (∀ w ∈ roleChildren v a, ∃ j : _root_.Fin (surplus w),
              j.val = preceding word i ∧ color = queues w j) ∧
            (∃ r ∈ effectiveRows α v,
              rowRank α v r = i.val ∧ color = α.val r)) ∧
      (∀ words : WordTuple,
        _root_.Finset.prod (_root_.Finset.univ : _root_.Finset Arc)
          (fun v => q ^ invCount (words v).val) =
        q ^ _root_.Finset.sum (_root_.Finset.univ : _root_.Finset Arc)
          (fun v => invCount (words v).val)) ∧
      (_root_.Finset.sum TupleSet
        (fun words => q ^ _root_.Finset.sum (_root_.Finset.univ : _root_.Finset Arc)
          (fun v => invCount (words v).val)) = phi) ∧
      (∀ (α : Configuration) (v : Arc),
        _root_.Finset.card (effectiveRows α v) = rowCount v ∧
        (∃ box : Box,
          boundsMarks α (effectiveRows α v) box ∧
          compatibleMarkedBox α v box ∧ rowInBox box v ∧ colInBox box (α.val v) ∧
          (∀ r : Arc, r ∈ effectiveRows α v ↔
            retained v r ∧ rowInBox box r ∧ colInBox box (α.val r)) ∧
          (∀ other : Box, compatibleMarkedBox α v other →
            rowInBox other v → colInBox other (α.val v) → contained other box)) ∧
        (∃ order : _root_.Equiv (_root_.Fin (rowCount v)) (EffectiveRow α v),
          (∀ i, rowRank α v (order i).val = i.val) ∧
          (∃ allocate : _root_.Equiv (↥(localWords v)) (Allocation α v),
            ∀ (word : ↥(localWords v)) i, (allocate word).val (order i) = word.val i))) ∧
      (∀ v : Arc,
        (∀ j : Column, (∃ a : Origin v, j ∈ region v a) ↔ j ∈ interval v) ∧
        (∀ (a b : Origin v) (j j' : Column), a < b →
          j ∈ region v a → j' ∈ region v b → j < j') ∧
        (∀ (a : Origin v) (j j' z : Column),
          j ∈ region v a → j' ∈ region v a → j ≤ z → z ≤ j' → z ∈ region v a) ∧
        (∀ (a : Origin v) (j : Column) (r : Arc), j ∈ region v a →
          (retained v r ∧ j ∈ interval r ↔ r = v ∨ inside v r)) ∧
        localWeight v =
          _root_.Finset.prod (_root_.Finset.univ : _root_.Finset (Origin v))
            (fun a => gaussian (cumulativeSize v a) (multiplicity v a)))
) :=
(by
  -- Alphabeta Math, English v3 Appendix A, Lemma 7 (PDF p. 8).
  -- The complete-slice boxes and paid postorder queues implement the
  -- deterministic batch refinement reviewed in
  -- docs/research/canonical-batch-source-faithfulness-verdict.md
  -- for Nge, arXiv:2302.09354v2, §3.6.2(7a–b), printed pp. 86–88.
  -- Each contiguous group has identical retained-row support. Preserve
  -- each original color and its order in the tail after recording the
  -- full local Gaussian allocation.
  -- The displayed factorial ratio on printed p. 88 has [y]! in the
  -- denominator where [z]! is needed: y = 2, z = 1 gives 1 instead of
  -- 1 + t in Nge's notation. Use Definition 4's inversion sum and the
  -- registered polynomial factorization GaussianSamplingAux.successive
  -- from YoungParabolicGaussianSampling. Its multiplicity-total hypothesis
  -- follows by counting the fibers of the word extracted from an attained
  -- marking. Use that count to connect the row count to the role sizes.
  -- Reuse GaussianSamplingAux.positionIso and sourceSlots from the same
  -- registered module to enumerate and reindex the word's occurrences.
  -- Use CanonicalAllSizeSurplusAndDepthIdentities for laminarity, integer
  -- surplus nonnegativity and vanishing root surplus at this same content.
  -- Introduce the symbolic endpoint definitions without expanding all their uses.
  intro n hn Point Column M perfect crossingless arcs Arc interval inside children direct
    subtreeSize valid content k attained Configuration surplus rowCount roleStarts Origin start
    roleChildren region multiplicity q positions originWords invCount localWords WordTuple TupleSet
    localWeight phi gaussian cumulativeSize retained rowLevel effectiveRows rowRank EffectiveRow
    Allocation QueueFamily queueOutput preceding Box rowInBox colInBox boundsMarks compatible
    compatibleMarkedBox contained
  obtain ⟨lam, nonneg, root, _, _⟩ :=
    CanonicalAllSizeSurplusAndDepthIdentities n hn M perfect crossingless k attained
  let F := NgePaidQueue.matchingForest M lam
  have hneg : NgePaidQueue.Nonnegative F k := nonneg
  have hroot : NgePaidQueue.RootZero F k := fun v h =>
    congrArg Int.toNat (root v h)
  have hex : Nonempty (NgePaidQueue.Configuration F k) := by
    obtain ⟨α, hv, hc⟩ := attained
    exact ⟨⟨α, hv, hc⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact NgePaidQueue.queue_sample F k hneg hex hroot
  · intro words
    exact Finset.prod_pow_eq_pow_sum _ _ _
  · exact NgePaidQueue.weight_sum F k
  · intro α v
    exact ⟨NgePaidQueue.effective_card F k α v (hneg v),
      NgePaidQueue.effective_box F k α v, NgePaidQueue.paid_allocation F k hneg α v⟩
  · intro v
    exact ⟨NgePaidQueue.region_cover F v, fun _ _ _ _ => NgePaidQueue.region_order F,
      NgePaidQueue.region_convex F v,
      fun _ _ _ hj => NgePaidQueue.compatible_row F ((NgePaidQueue.mem_region F).mp hj).1,
      NgePaidQueue.paid_gaussian F k hneg hex v⟩)

#print axioms CanonicalPaidPostorderConfigurationSampling

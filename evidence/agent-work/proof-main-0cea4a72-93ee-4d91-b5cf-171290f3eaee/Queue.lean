import FockCounterexample.CanonicalAllSizeSurplusAndDepthIdentities
import FockCounterexample.YoungParabolicGaussianSampling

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

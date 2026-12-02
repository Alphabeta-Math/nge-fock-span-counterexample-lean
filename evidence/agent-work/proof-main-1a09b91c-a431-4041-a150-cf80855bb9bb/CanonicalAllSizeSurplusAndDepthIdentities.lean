import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

set_option maxHeartbeats 2000000

namespace NgeSurplusDepth

open Finset

section Forest

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
variable (I : V → Finset C)

private abbrev Laminar : Prop :=
  ∀ v w, I v ⊆ I w ∨ I w ⊆ I v ∨ Disjoint (I v) (I w)

private noncomputable def children (v : V) : Finset V :=
  @Finset.filter V (fun w => I w ⊂ I v ∧ ¬ ∃ u, I w ⊂ I u ∧ I u ⊂ I v)
    (Classical.decPred _) univ

private noncomputable def direct (v : V) : Finset C :=
  @Finset.filter C (fun j => ¬ ∃ w, I w ⊂ I v ∧ j ∈ I w)
    (Classical.decPred _) (I v)

private noncomputable def subtree (v : V) : Finset V :=
  @Finset.filter V (fun w => I w ⊆ I v) (Classical.decPred _) univ

private def content (a : V → C) (j : C) : ℕ :=
  (univ.filter fun v => a v = j).card

private def cover (j : C) : Finset V :=
  univ.filter fun v => j ∈ I v

private noncomputable def ancestors (v : V) : Finset V :=
  @Finset.filter V (fun w => I v ⊂ I w) (Classical.decPred _) univ

private noncomputable def depthArcs (v : V) (j : C) : Finset V :=
  @Finset.filter V (fun w => I w ⊂ I v ∧ j ∈ I w) (Classical.decPred _) univ

private noncomputable def pairs : Finset (V × V) :=
  @Finset.filter (V × V) (fun p => I p.2 ⊂ I p.1) (Classical.decPred _) univ

omit [Fintype C] [DecidableEq V] in
private theorem maximalChild {P : V → Prop}
    (mono : ∀ {w u}, I w ⊆ I u → P w → P u)
    {v r : V} (hr : I r ⊂ I v) (hp : P r) :
    ∃ w ∈ children I v, P w := by
  classical
  let candidates : Finset V := univ.filter fun w => I w ⊂ I v ∧ P w
  have hmem (w : V) : w ∈ candidates ↔ I w ⊂ I v ∧ P w := by simp [candidates]
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image candidates (fun u => (I u).card)
    ⟨r, (hmem r).2 ⟨hr, hp⟩⟩
  obtain ⟨hwv, hwp⟩ := (hmem w).1 hw
  refine ⟨w, ?_, hwp⟩
  simp only [children, mem_filter_univ]
  refine ⟨hwv, ?_⟩
  rintro ⟨u, hwu, huv⟩
  have hle := hmax u ((hmem u).2 ⟨huv, mono (Finset.ssubset_iff_subset_ne.1 hwu).1 hwp⟩)
  exact (not_le_of_gt (Finset.card_lt_card hwu)) hle

omit [Fintype C] [DecidableEq V] [DecidableEq C] in
private theorem childDisjoint (inj : Function.Injective I) (lam : Laminar I) (v : V) :
    (↑(children I v) : Set V).PairwiseDisjoint I := by
  intro w hw u hu hne
  change w ∈ children I v at hw
  change u ∈ children I v at hu
  simp only [children, mem_filter_univ] at hw hu
  rcases lam w u with h | h | h
  · exact (hw.2 ⟨u, Finset.ssubset_iff_subset_ne.2 ⟨h, fun e => hne (inj e)⟩, hu.1⟩).elim
  · exact (hu.2 ⟨w, Finset.ssubset_iff_subset_ne.2 ⟨h, fun e => hne (inj e).symm⟩, hw.1⟩).elim
  · exact h

-- English v3, Lemma 5: partition the interval into child intervals and direct
-- columns. Cardinality maximization here implements the maximal-child choice.
omit [Fintype C] [DecidableEq V] in
private theorem intervalSum (inj : Function.Injective I) (lam : Laminar I)
    (k : C → ℕ) (v : V) :
    (I v).sum k = (children I v).sum (fun w => (I w).sum k) + (direct I v).sum k := by
  have hunion : (children I v).biUnion I ∪ direct I v = I v := by
    ext j
    simp only [mem_union, mem_biUnion, direct, mem_filter]
    constructor
    · rintro (⟨w, hw, hj⟩ | ⟨hj, _⟩)
      · simp only [children, mem_filter_univ] at hw
        have hwv := hw.1
        exact (Finset.ssubset_iff_subset_ne.1 hwv).1 hj
      · exact hj
    · intro hj
      by_cases h : ∃ w, I w ⊂ I v ∧ j ∈ I w
      · obtain ⟨w, hw, hjw⟩ := h
        exact Or.inl (maximalChild I (P := fun u => j ∈ I u) (fun h hj => h hj) hw hjw)
      · exact Or.inr ⟨hj, h⟩
  have hdisj : Disjoint ((children I v).biUnion I) (direct I v) := by
    rw [Finset.disjoint_left]
    intro j hj hdir
    obtain ⟨w, hw, hjw⟩ := mem_biUnion.1 hj
    simp only [children, mem_filter_univ] at hw
    simp only [direct, mem_filter] at hdir
    exact hdir.2 ⟨w, hw.1, hjw⟩
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_biUnion (childDisjoint I inj lam v)]

omit [Fintype C] in
private theorem subtreeCount (inj : Function.Injective I) (lam : Laminar I)
    (nonempty : ∀ v, (I v).Nonempty) (v : V) :
    (subtree I v).card = 1 + (children I v).sum (fun w => (subtree I w).card) := by
  have hpartition : insert v ((children I v).biUnion (subtree I)) = subtree I v := by
    ext r
    simp only [mem_insert, mem_biUnion, subtree, mem_filter_univ]
    constructor
    · rintro (rfl | ⟨w, hw, hrw⟩)
      · exact fun _ hj => hj
      · simp only [children, mem_filter_univ] at hw
        exact hrw.trans (Finset.ssubset_iff_subset_ne.1 hw.1).1
    · intro h
      by_cases e : I r = I v
      · exact Or.inl (inj e)
      · exact Or.inr (maximalChild I (P := fun u => I r ⊆ I u)
          (fun h h' => h'.trans h) (Finset.ssubset_iff_subset_ne.2 ⟨h, e⟩)
          (fun _ hj => hj))
  have hv : v ∉ (children I v).biUnion (subtree I) := by
    intro h
    obtain ⟨w, hw, hvw⟩ := mem_biUnion.1 h
    simp only [children, subtree, mem_filter_univ] at hw hvw
    have hlt := Finset.card_lt_card hw.1
    have hle := Finset.card_le_card hvw
    omega
  have hdisj : (↑(children I v) : Set V).PairwiseDisjoint (subtree I) := by
    intro w hw u hu hne
    change Disjoint (subtree I w) (subtree I u)
    rw [Finset.disjoint_left]
    intro r hrw hru
    simp only [subtree, mem_filter_univ] at hrw hru
    obtain ⟨j, hj⟩ := nonempty r
    exact (Finset.disjoint_left.1 (childDisjoint I inj lam v hw hu hne))
      (hrw hj) (hru hj)
  rw [← hpartition, Finset.card_insert_of_notMem hv, Finset.card_biUnion hdisj, Nat.add_comm]

omit [Fintype C] [DecidableEq V] in
private theorem countMarks (a : V → C) (s : Finset C) :
    (univ.filter fun r => a r ∈ s).card = s.sum (content a) := by
  let marked : Finset V := univ.filter fun r => a r ∈ s
  have maps : Set.MapsTo a (↑marked) (↑s) := by
    intro r hr
    simpa [marked] using hr
  refine (Finset.card_eq_sum_card_fiberwise maps).trans ?_
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ext r
  simp only [marked, mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨h.symm ▸ hj, h⟩⟩

omit [Fintype C] [DecidableEq V] in
private theorem subtreeContributes (a : V → C) (valid : ∀ r, a r ∈ I r) (v : V) :
    subtree I v ⊆ univ.filter fun r => a r ∈ I v := by
  intro r hr
  simp only [subtree, mem_filter_univ] at hr ⊢
  exact hr (valid r)

-- For the root surplus, compare the two finite sets directly. Laminarity
-- and validity put an arc marked inside a root in that root's subtree.
-- This gives the equality obtained by summing over all roots in Lemma 5.
omit [Fintype C] [DecidableEq V] in
private theorem rootMarks (lam : Laminar I) (a : V → C) (valid : ∀ r, a r ∈ I r)
    (v : V) (root : ¬ ∃ u, I v ⊂ I u) :
    (I v).sum (content a) = (subtree I v).card := by
  rw [← countMarks]
  congr 1
  apply Subset.antisymm _ (subtreeContributes I a valid v)
  intro r hr
  simp only [subtree, mem_filter_univ] at hr ⊢
  rcases lam r v with h | h | h
  · exact h
  · by_cases e : I v = I r
    · rw [e]
    · exact (root ⟨r, Finset.ssubset_iff_subset_ne.2 ⟨h, e⟩⟩).elim
  · exact (Finset.disjoint_left.1 h (valid r) hr).elim

omit [Fintype C] in
private theorem surplusIdentity (inj : Function.Injective I) (lam : Laminar I)
    (nonempty : ∀ v, (I v).Nonempty) (k : C → ℕ) (v : V) :
    let b := fun w => Int.ofNat ((I w).sum k) - Int.ofNat (subtree I w).card
    b v + 1 = (children I v).sum b + (direct I v).sum (fun j => Int.ofNat (k j)) := by
  dsimp only
  simp only [Int.ofNat_eq_natCast, Finset.sum_sub_distrib, ← Nat.cast_sum]
  have hI := intervalSum I inj lam k v
  have hS := subtreeCount I inj lam nonempty v
  change (↑((I v).sum k) : ℤ) - ↑((subtree I v).card) + 1 =
    ↑((children I v).sum (fun w => (I w).sum k)) -
      ↑((children I v).sum (fun w => (subtree I w).card)) + ↑((direct I v).sum k)
  omega

-- Nge, §3.6.1, step 3 (printed p. 85) numbers crosses from top to bottom.
-- At a marked column the covering arcs split into the marked arc itself,
-- its strict ancestors and its strict descendants covering the mark.
-- The descendants in this last class are the inner arcs above the cross.
omit [Fintype C] in
private theorem coverCount (inj : Function.Injective I) (lam : Laminar I)
    (v : V) {j : C} (hj : j ∈ I v) :
    (cover I j).card = 1 + (ancestors I v).card + (depthArcs I v j).card := by
  have hp : insert v (ancestors I v ∪ depthArcs I v j) = cover I j := by
    ext w
    simp only [mem_insert, mem_union, ancestors, depthArcs, cover, mem_filter_univ]
    constructor
    · rintro (rfl | hw | hw)
      · exact hj
      · exact (Finset.ssubset_iff_subset_ne.1 hw).1 hj
      · exact hw.2
    · intro hw
      by_cases e : w = v
      · exact Or.inl e
      · right
        rcases lam v w with h | h | h
        · exact Or.inl (Finset.ssubset_iff_subset_ne.2 ⟨h, fun q => e (inj q).symm⟩)
        · exact Or.inr ⟨Finset.ssubset_iff_subset_ne.2 ⟨h, fun q => e (inj q)⟩, hw⟩
        · exact (Finset.disjoint_left.1 h hj hw).elim
  have hv : v ∉ ancestors I v ∪ depthArcs I v j := by
    simp [ancestors, depthArcs]
  have hd : Disjoint (ancestors I v) (depthArcs I v j) := by
    rw [Finset.disjoint_left]
    intro w ha hw
    simp only [ancestors, depthArcs, mem_filter_univ] at ha hw
    have h₁ := Finset.card_lt_card ha
    have h₂ := Finset.card_lt_card hw.1
    omega
  rw [← hp, Finset.card_insert_of_notMem hv, Finset.card_union_of_disjoint hd]
  omega

omit [DecidableEq V] in
private theorem sumCoverByColumn (a : V → C) :
    (univ : Finset V).sum (fun r => (cover I (a r)).card) =
      (univ : Finset C).sum (fun j => content a j * (cover I j).card) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := a)
    (t := (univ : Finset C)) (fun _ _ => mem_univ _) (fun r => (cover I (a r)).card)]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    _ = ((univ : Finset V).filter fun r => a r = j).sum
          (fun _ => (cover I j).card) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [(mem_filter_univ r).1 hr]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, content]
      rfl

omit [Fintype C] [DecidableEq V] [DecidableEq C] in
private theorem countAncestorPairs :
    (pairs I).card = (univ : Finset V).sum (fun v => (ancestors I v).card) := by
  let weight := fun (p : V × V) => @ite ℕ (I p.2 ⊂ I p.1) (Classical.propDecidable _) 1 0
  have hp : (pairs I).card = (univ : Finset (V × V)).sum weight := by
    exact @Finset.card_filter _ (fun p : V × V => I p.2 ⊂ I p.1)
      (Classical.decPred _) univ
  rw [hp, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  exact (@Finset.card_filter _ (fun w : V => I v ⊂ I w) (Classical.decPred _) univ).symm

private theorem totalDepthCount (inj : Function.Injective I) (lam : Laminar I)
    (a : V → C) (valid : ∀ v, a v ∈ I v) :
    (univ : Finset C).sum (fun j => content a j * (cover I j).card) =
      Fintype.card V + (pairs I).card +
        (univ : Finset V).sum (fun v => (depthArcs I v (a v)).card) := by
  rw [← sumCoverByColumn I a, countAncestorPairs I]
  calc
    _ = (univ : Finset V).sum (fun v =>
          1 + (ancestors I v).card + (depthArcs I v (a v)).card) :=
      Finset.sum_congr rfl (fun v _ => coverCount I inj lam v (valid v))
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, Nat.mul_one, Finset.card_univ]
      rfl

end Forest

section Matching

variable {n : ℕ}
variable (M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Fin (2 * n))))

private noncomputable def arcs : Finset (Fin (2 * n) × Fin (2 * n)) :=
  @Finset.filter _ (fun p => p.1 < p.2 ∧ M.Adj p.1 p.2) (Classical.decPred _) univ

private abbrev Arc := ↥(arcs M)

private def interval (v : Arc M) : Finset (Fin (2 * n - 1)) :=
  univ.filter fun j => v.val.1.val ≤ j.val ∧ j.val < v.val.2.val

private theorem edge (v : Arc M) : v.val.1 < v.val.2 ∧ M.Adj v.val.1 v.val.2 := by
  simpa only [arcs, mem_filter_univ] using v.property

private theorem partnerUnique (perfect : M.IsPerfectMatching)
    {a b c : Fin (2 * n)} (hab : M.Adj a b) (hac : M.Adj a c) : b = c := by
  obtain ⟨p, _, h⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 perfect a
  exact (h b hab).trans (h c hac).symm

-- Zero-based points retain the half-open interval of the manuscript. Its
-- first gap is at the left endpoint and its last gap precedes the right endpoint.
private theorem intervalEnds (v : Arc M) :
    ∃ l r : Fin (2 * n - 1), l.val = v.val.1.val ∧ r.val + 1 = v.val.2.val ∧
      l ∈ interval M v ∧ r ∈ interval M v := by
  have hv := (edge M v).1
  have hv' : v.val.1.val < v.val.2.val := hv
  have hb := v.val.2.isLt
  let l : Fin (2 * n - 1) := ⟨v.val.1.val, by omega⟩
  let r : Fin (2 * n - 1) := ⟨v.val.2.val - 1, by omega⟩
  refine ⟨l, r, rfl, ?_, ?_, ?_⟩
  · dsimp [r]
    omega
  · simp only [interval, mem_filter_univ, l]
    exact ⟨le_rfl, hv'⟩
  · simp only [interval, mem_filter_univ, r]
    omega

private theorem intervalNonempty (v : Arc M) : (interval M v).Nonempty := by
  obtain ⟨l, _, _, _, hl, _⟩ := intervalEnds M v
  exact ⟨l, hl⟩

private theorem intervalInjective : Function.Injective (interval M) := by
  intro v w e
  obtain ⟨lv, rv, hlv, hrv, hvl, hvr⟩ := intervalEnds M v
  obtain ⟨lw, rw, hlw, hrw, hwl, hwr⟩ := intervalEnds M w
  rw [e] at hvl hvr
  rw [← e] at hwl hwr
  simp only [interval, mem_filter_univ] at hvl hvr hwl hwr
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    omega

private theorem intervalsLaminar (perfect : M.IsPerfectMatching)
    (crossingless : ∀ a b c d : Fin (2 * n), a < b → b < c → c < d →
      ¬ (M.Adj a c ∧ M.Adj b d)) : Laminar (interval M) := by
  have ordered (v w : Arc M) (hl : v.val.1.val ≤ w.val.1.val) :
      interval M w ⊆ interval M v ∨ Disjoint (interval M v) (interval M w) := by
    by_cases hr : w.val.2.val ≤ v.val.2.val
    · left
      intro j hj
      simp only [interval, mem_filter_univ] at hj ⊢
      omega
    by_cases hd : v.val.2.val ≤ w.val.1.val
    · right
      rw [Finset.disjoint_left]
      intro j hv hw
      simp only [interval, mem_filter_univ] at hv hw
      omega
    have hl' : v.val.1 < w.val.1 := by
      change v.val.1.val < w.val.1.val
      by_contra h
      have he : v.val.1 = w.val.1 := Fin.ext (by omega)
      have hv := (edge M v).2
      rw [he] at hv
      have he' := partnerUnique M perfect hv (edge M w).2
      exact hr (le_of_eq (congrArg Fin.val he'.symm))
    exact (crossingless _ _ _ _ hl' (lt_of_not_ge hd) (lt_of_not_ge hr)
      ⟨(edge M v).2, (edge M w).2⟩).elim
  intro v w
  rcases le_total v.val.1.val w.val.1.val with h | h
  · exact Or.inr (ordered v w h)
  · rcases ordered w v h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)

-- Count points by the two ends of each oriented edge. The endpoint map
-- uses adjacency symmetry and unique partners directly to identify each
-- point with its oriented arc and side.
private theorem arcCount (perfect : M.IsPerfectMatching) : Fintype.card (Arc M) = n := by
  let endPoint : Arc M × Bool → Fin (2 * n) :=
    fun p => if p.2 then p.1.val.2 else p.1.val.1
  have hinj : Function.Injective endPoint := by
    rintro ⟨v, b⟩ ⟨w, c⟩ h
    have hv := edge M v
    have hw := edge M w
    cases b <;> cases c <;> simp only [endPoint, Bool.false_eq_true, ite_false, ite_true] at h
    · rw [h] at hv
      have hr := partnerUnique M perfect hv.2 hw.2
      exact Prod.ext (Subtype.ext (Prod.ext h hr)) rfl
    · have hrev := hw.2.symm
      rw [← h] at hrev
      have hr := partnerUnique M perfect hv.2 hrev
      rw [hr, h] at hv
      exact (not_lt_of_ge (le_of_lt hw.1) hv.1).elim
    · have hrev := hv.2.symm
      rw [h] at hrev
      have hr := partnerUnique M perfect hrev hw.2
      rw [hr, h] at hv
      exact (not_lt_of_ge (le_of_lt hw.1) hv.1).elim
    · have hrev := hv.2.symm
      rw [h] at hrev
      have hl := partnerUnique M perfect hrev hw.2.symm
      exact Prod.ext (Subtype.ext (Prod.ext hl h)) rfl
  have hsurj : Function.Surjective endPoint := by
    intro a
    obtain ⟨b, hab, _⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 perfect a
    rcases lt_or_gt_of_ne hab.ne with h | h
    · let v : Arc M := ⟨(a, b), by simpa [arcs] using And.intro h hab⟩
      exact ⟨(v, false), rfl⟩
    · let v : Arc M := ⟨(b, a), by simpa [arcs] using And.intro h hab.symm⟩
      exact ⟨(v, true), rfl⟩
  have h := Fintype.card_congr (Equiv.ofBijective endPoint ⟨hinj, hsurj⟩)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  omega

end Matching

end NgeSurplusDepth

theorem CanonicalAllSizeSurplusAndDepthIdentities : (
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
    let root := fun v : Arc => ¬ ∃ u : Arc, inside v u
    let subtreeSize := fun v : Arc =>
      _root_.Finset.card
        (@_root_.Finset.filter Arc (fun w => interval w ⊆ interval v)
          (_root_.Classical.decPred _) _root_.Finset.univ)
    let valid := fun α : Arc → Column => ∀ v : Arc, α v ∈ interval v
    let content := fun (α : Arc → Column) (j : Column) =>
      _root_.Finset.card (_root_.Finset.filter (fun v : Arc => α v = j) _root_.Finset.univ)
    let height := fun j : Column =>
      _root_.Finset.card (_root_.Finset.filter (fun v : Arc => j ∈ interval v) _root_.Finset.univ)
    let ancestorPairs :=
      _root_.Finset.card
        (@_root_.Finset.filter (Arc × Arc) (fun p => inside p.2 p.1)
          (_root_.Classical.decPred _) _root_.Finset.univ)
    let totalDepth := fun α : Arc → Column =>
      _root_.Finset.sum (_root_.Finset.univ : _root_.Finset Arc) (fun v =>
        _root_.Finset.card
          (@_root_.Finset.filter Arc (fun w => inside w v ∧ α v ∈ interval w)
            (_root_.Classical.decPred _) _root_.Finset.univ))
    ∀ k : Column → _root_.Nat,
      (∃ α : Arc → Column, valid α ∧ content α = k) →
      let insideContent := fun v : Arc => _root_.Finset.sum (interval v) k
      let surplus := fun v : Arc =>
        _root_.Int.ofNat (insideContent v) - _root_.Int.ofNat (subtreeSize v)
      let contentDepth :=
        _root_.Int.ofNat (_root_.Finset.sum (_root_.Finset.univ : _root_.Finset Column)
          (fun j => k j * height j)) - _root_.Int.ofNat n - _root_.Int.ofNat ancestorPairs
      (∀ v w : Arc,
        interval v ⊆ interval w ∨ interval w ⊆ interval v ∨
          _root_.Disjoint (interval v) (interval w)) ∧
      (∀ v : Arc, 0 ≤ surplus v) ∧
      (∀ v : Arc, root v → surplus v = 0) ∧
      (∀ v : Arc, surplus v + 1 =
        _root_.Finset.sum (children v) surplus +
          _root_.Finset.sum (direct v) (fun j => _root_.Int.ofNat (k j))) ∧
      (∀ α : Arc → Column, valid α → content α = k →
        _root_.Int.ofNat (totalDepth α) = contentDepth) ∧
      0 ≤ contentDepth ∧
      (∀ α β : Arc → Column, valid α → content α = k → valid β → content β = k →
        totalDepth α = totalDepth β)
) :=
(by
  -- Alphabeta Math, English v3 Appendix A, Lemma 5 (PDF p. 7).
  -- Use a valid marking for the surplus bounds. The depth count applies
  -- to every marking of the given content.
  intro n _
  dsimp only
  intro M perfect crossingless k attained
  change ∃ a : NgeSurplusDepth.Arc M → Fin (2 * n - 1),
    (∀ v, a v ∈ NgeSurplusDepth.interval M v) ∧ NgeSurplusDepth.content a = k at attained
  obtain ⟨a, valid, ha⟩ := attained
  let I := NgeSurplusDepth.interval M
  have lam := NgeSurplusDepth.intervalsLaminar M perfect crossingless
  have inj := NgeSurplusDepth.intervalInjective M
  have nonempty := NgeSurplusDepth.intervalNonempty M
  have hdepth (a' : NgeSurplusDepth.Arc M → Fin (2 * n - 1))
      (valid' : ∀ v, a' v ∈ I v) (ha' : NgeSurplusDepth.content a' = k) :
      Int.ofNat (Finset.univ.sum (fun v => (NgeSurplusDepth.depthArcs I v (a' v)).card)) =
        Int.ofNat (Finset.univ.sum (fun j => k j * (NgeSurplusDepth.cover I j).card)) -
          Int.ofNat n - Int.ofNat (NgeSurplusDepth.pairs I).card := by
    have h := NgeSurplusDepth.totalDepthCount I inj lam a' valid'
    rw [ha', NgeSurplusDepth.arcCount M perfect] at h
    simp only [Int.ofNat_eq_natCast]
    omega
  refine ⟨lam, ?_, ?_, NgeSurplusDepth.surplusIdentity I inj lam nonempty k, hdepth, ?_, ?_⟩
  · intro v
    have h := Finset.card_le_card (NgeSurplusDepth.subtreeContributes I a valid v)
    rw [NgeSurplusDepth.countMarks, ha] at h
    change 0 ≤ Int.ofNat ((I v).sum k) - Int.ofNat (NgeSurplusDepth.subtree I v).card
    simp only [Int.ofNat_eq_natCast]
    omega
  · intro v root
    have h := NgeSurplusDepth.rootMarks I lam a valid v root
    rw [ha] at h
    change Int.ofNat ((I v).sum k) - Int.ofNat (NgeSurplusDepth.subtree I v).card = 0
    simp only [Int.ofNat_eq_natCast]
    omega
  · have h := hdepth a valid ha
    change 0 ≤ Int.ofNat (Finset.univ.sum (fun j => k j * (NgeSurplusDepth.cover I j).card)) -
      Int.ofNat n - Int.ofNat (NgeSurplusDepth.pairs I).card
    simp only [Int.ofNat_eq_natCast] at h ⊢
    omega
  · intro a' b' va ea vb eb
    have h₁ := hdepth a' va ea
    have h₂ := hdepth b' vb eb
    change (Finset.univ.sum (fun v => (NgeSurplusDepth.depthArcs I v (a' v)).card)) =
      (Finset.univ.sum (fun v => (NgeSurplusDepth.depthArcs I v (b' v)).card))
    simp only [Int.ofNat_eq_natCast] at h₁ h₂
    omega)

#print axioms CanonicalAllSizeSurplusAndDepthIdentities

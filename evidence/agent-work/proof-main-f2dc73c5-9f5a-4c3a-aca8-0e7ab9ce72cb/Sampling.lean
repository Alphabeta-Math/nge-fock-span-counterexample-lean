import Graph

namespace FockCounterexample.AllSizeSource
open scoped Classical BigOperators
open Finset
set_option maxHeartbeats 2000000

private theorem mapFilter {V V' : Type*} [Fintype V] [Fintype V']
    (e : V ≃ V') (p : V → Prop) (p' : V' → Prop)
    [DecidablePred p] [DecidablePred p'] (hp : ∀ v, p v ↔ p' (e v)) :
    (univ.filter p).map e.toEmbedding = univ.filter p' := by
  ext v'
  simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hp _).mp hv
  · intro h
    exact ⟨e.symm v', (hp _).mpr (by simpa only [Equiv.apply_symm_apply] using h),
      e.apply_symm_apply _⟩

private theorem cardFilter {V V' : Type*} [Fintype V] [Fintype V']
    (e : V ≃ V') (p : V → Prop) (p' : V' → Prop)
    [DecidablePred p] [DecidablePred p'] (hp : ∀ v, p v ↔ p' (e v)) :
    (univ.filter p).card = (univ.filter p').card := by
  rw [← mapFilter e p p' hp, card_map]

private theorem graphSubset {n : Nat} (c : Matching n) (w v : Arc c) :
    NgePaidQueue.interval (matchingGraph c) (graphArc c w) ⊆
      NgePaidQueue.interval (matchingGraph c) (graphArc c v) ↔ w = v ∨ below c w v := by
  constructor
  · intro hs
    by_cases he : w = v
    · exact Or.inl he
    · exact Or.inr ((graphInside c w v).mp (Finset.ssubset_iff_subset_ne.mpr ⟨hs,
        fun he' => he ((graphArc c).injective (NgePaidQueue.interval_injective _ he'))⟩))
  · rintro (rfl | h)
    · exact Subset.rfl
    · exact ((graphInside c w v).mpr h).subset

theorem subtree_bridge {n : Nat} (c : Matching n) (v : Arc c)
    (lam : ∀ a b : NgePaidQueue.Arc (matchingGraph c),
      NgePaidQueue.interval (matchingGraph c) a ⊆ NgePaidQueue.interval (matchingGraph c) b ∨
      NgePaidQueue.interval (matchingGraph c) b ⊆ NgePaidQueue.interval (matchingGraph c) a ∨
      Disjoint (NgePaidQueue.interval (matchingGraph c) a) (NgePaidQueue.interval (matchingGraph c) b)) :
    subtreeSize c v = NgePaidQueue.subtreeSize
      (NgePaidQueue.matchingForest (matchingGraph c) lam) (graphArc c v) := by
  unfold subtreeSize NgePaidQueue.subtreeSize
  exact @cardFilter _ _ _ _ (graphArc c) _ _ _ (Classical.decPred _) (fun w => (graphSubset c w v).symm)

theorem graphContent {n : Nat} (c : Matching n) (α : Arc c → Node n) :
    content c α = NgePaidQueue.Content (α ∘ (graphArc c).symm) := by
  funext j
  unfold content NgePaidQueue.Content
  apply cardFilter (graphArc c) _ _
  intro v
  simp

theorem attained_graph {n : Nat} (c : Matching n) (k : Node n → Nat) (hk : k ∈ contents c) :
    ∃ α : NgePaidQueue.Arc (matchingGraph c) → Node n,
      (∀ v, α v ∈ NgePaidQueue.interval (matchingGraph c) v) ∧ NgePaidQueue.Content α = k := by
  obtain ⟨α, hα, rfl⟩ := mem_image.mp hk
  have ha : ∀ v, covers c v (α v) := (mem_filter.mp hα).2
  refine ⟨α ∘ (graphArc c).symm, ?_, (graphContent c α).symm⟩
  intro v
  obtain ⟨w, rfl⟩ := (graphArc c).surjective v
  rw [graphInterval]
  simpa only [interval, mem_filter, mem_univ, true_and, Function.comp_apply, Equiv.symm_apply_apply]
    using ha w

private theorem graphHeight {n : Nat} (c : Matching n) (j : Node n) :
    height c j = (univ.filter (fun v => j ∈ NgePaidQueue.interval (matchingGraph c) v)).card := by
  unfold height
  apply cardFilter (graphArc c) _ _
  intro v
  rw [graphInterval]
  simp only [interval, mem_filter, mem_univ, true_and]

private theorem graphPairs {n : Nat} (c : Matching n) :
    strictPairs c =
      (@Finset.filter (NgePaidQueue.Arc (matchingGraph c) × NgePaidQueue.Arc (matchingGraph c))
        (fun p => NgePaidQueue.interval (matchingGraph c) p.2 ⊂ NgePaidQueue.interval (matchingGraph c) p.1)
        (Classical.decPred _) univ).card := by
  unfold strictPairs
  exact @cardFilter _ _ _ _ ((graphArc c).prodCongr (graphArc c)) _ _ _ (Classical.decPred _)
    (fun p => (graphInside c p.2 p.1).symm)

def graphSurplusDepth {n : Nat} (hn : 0 < n) (c : Matching n) (k : Node n → Nat)
    (hk : k ∈ contents c) :=
  CanonicalAllSizeSurplusAndDepthIdentities n hn (matchingGraph c)
    (graph_perfect c) (graph_crossingless c) (k := k) (attained_graph c k hk)

noncomputable def samplingForest {n : Nat} (hn : 0 < n) (c : Matching n) (k : Node n → Nat)
    (hk : k ∈ contents c) :=
  NgePaidQueue.matchingForest (matchingGraph c) (graphSurplusDepth hn c k hk).1

theorem sourceSurplus {n : Nat} (hn : 0 < n) (c : Matching n) (k : Node n → Nat)
    (hk : k ∈ contents c) (v : Arc c) :
    (surplus c k v : Int) =
      (↑((interval c v).sum k) : Int) - (subtreeSize c v : Int) := by
  have hv := (graphSurplusDepth hn c k hk).2.1 (graphArc c v)
  change 0 ≤ (↑((NgePaidQueue.interval (matchingGraph c) (graphArc c v)).sum k) : Int) -
    (NgePaidQueue.subtreeSize (samplingForest hn c k hk) (graphArc c v) : Int) at hv
  have hsubtree : subtreeSize c v =
      NgePaidQueue.subtreeSize (samplingForest hn c k hk) (graphArc c v) :=
    subtree_bridge c v (graphSurplusDepth hn c k hk).1
  rw [graphInterval, ← hsubtree] at hv
  unfold surplus
  exact Nat.cast_sub (by exact_mod_cast sub_nonneg.mp hv)

theorem sourceDepth {n : Nat} (hn : 0 < n) (c : Matching n) (k : Node n → Nat)
    (hk : k ∈ contents c) (α : Arc c → Node n) (ha : ∀ v, covers c v (α v)) (he : content c α = k) :
    ((∑ v : Arc c, (univ.filter (fun w => below c w v ∧ covers c w (α v))).card : Nat) : Int) =
      depth c k := by
  let e := graphArc c
  let a := α ∘ e.symm
  have hv (v : NgePaidQueue.Arc (matchingGraph c)) : a v ∈ NgePaidQueue.interval (matchingGraph c) v := by
    obtain ⟨w, rfl⟩ := e.surjective v
    change a (e w) ∈ NgePaidQueue.interval (matchingGraph c) (graphArc c w)
    rw [graphInterval]
    simpa only [interval, mem_filter, mem_univ, true_and, a, Function.comp_apply, Equiv.symm_apply_apply]
      using ha w
  have hd := (graphSurplusDepth hn c k hk).2.2.2.2.1 a hv ((graphContent c α).symm.trans he)
  let count (v : NgePaidQueue.Arc (matchingGraph c)) :=
    (@Finset.filter _ (fun w => NgePaidQueue.interval (matchingGraph c) w ⊂
      NgePaidQueue.interval (matchingGraph c) v ∧ a v ∈ NgePaidQueue.interval (matchingGraph c) w)
      (Classical.decPred _) univ).card
  change ((∑ v, count v : Nat) : Int) =
    ((∑ j, k j * (univ.filter (fun v => j ∈ NgePaidQueue.interval (matchingGraph c) v)).card : Nat) : Int)
      - (n : Int) - Int.ofNat ((@Finset.filter _
        (fun p : NgePaidQueue.Arc (matchingGraph c) × NgePaidQueue.Arc (matchingGraph c) =>
          NgePaidQueue.interval (matchingGraph c) p.2 ⊂ NgePaidQueue.interval (matchingGraph c) p.1)
        (Classical.decPred _) univ).card) at hd
  have hs : (∑ v : Arc c, (univ.filter (fun w => below c w v ∧ covers c w (α v))).card) =
      ∑ v, count v := by
    apply Fintype.sum_equiv e
    intro v
    unfold count
    apply @cardFilter _ _ _ _ e _ _ _ (Classical.decPred _)
    intro w
    change (_ ∧ _) ↔ (NgePaidQueue.interval (matchingGraph c) (graphArc c w) ⊂
      NgePaidQueue.interval (matchingGraph c) (graphArc c v) ∧ a (e v) ∈
        NgePaidQueue.interval (matchingGraph c) (graphArc c w))
    rw [graphInside, graphInterval]
    simp only [a, Function.comp_apply, Equiv.symm_apply_apply, interval, mem_filter, mem_univ, true_and]
  rw [hs, hd, ← graphPairs]
  simp only [depth, graphHeight c, Nat.cast_sum, Nat.cast_mul, Int.ofNat_eq_natCast]

end FockCounterexample.AllSizeSource

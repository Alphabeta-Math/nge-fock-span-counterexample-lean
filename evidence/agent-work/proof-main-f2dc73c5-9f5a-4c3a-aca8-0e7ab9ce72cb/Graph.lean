import Source
import FockCounterexample.CanonicalPaidPostorderConfigurationSampling
import FockCounterexample.FourEndpointCrossinglessMatchings

namespace FockCounterexample.AllSizeSource
open scoped Classical BigOperators
open Finset
set_option maxHeartbeats 2000000

def matchingGraph {n : Nat} (c : Matching n) :
    SimpleGraph.Subgraph (⊤ : SimpleGraph (Point n)) where
  verts := Set.univ
  Adj a b := c.val a = b
  adj_sub := by
    intro a b h
    change a ≠ b
    rintro rfl
    exact c.property.2.1 _ h
  edge_vert := fun _ => Set.mem_univ _
  symm := by
    constructor
    intro a b h
    exact h ▸ c.property.1 a

theorem graph_perfect {n : Nat} (c : Matching n) : (matchingGraph c).IsPerfectMatching := by
  apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
  intro a
  exact ⟨c.val a, rfl, fun b h => Eq.symm h⟩

theorem graph_crossingless {n : Nat} (c : Matching n) (a b e d : Point n)
    (hab : a < b) (hbe : b < e) (hed : e < d) :
    ¬ ((matchingGraph c).Adj a e ∧ (matchingGraph c).Adj b d) := by
  rintro ⟨ha, hb⟩
  change c.val a = e at ha
  change c.val b = d at hb
  exact c.property.2.2 a b ⟨hab, ha.symm ▸ hbe, ha.symm ▸ hb.symm ▸ hed⟩

noncomputable def graphMatching {n : Nat} {M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Point n))}
    (hp : M.IsPerfectMatching)
    (hc : ∀ a b e d : Point n, a < b → b < e → e < d → ¬ (M.Adj a e ∧ M.Adj b d)) :
    Matching n := by
  let hex := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hp
  let partner (a : Point n) := Classical.choose (hex a)
  have adj (a : Point n) : M.Adj a (partner a) := (Classical.choose_spec (hex a)).1
  have uniq {a b : Point n} (h : M.Adj a b) : b = partner a :=
    (Classical.choose_spec (hex a)).2 _ h
  refine ⟨partner, fun a => (uniq (adj a).symm).symm, ?_, ?_⟩
  · intro a h
    exact M.loopless.irrefl _ (h ▸ adj a)
  · intro a b h
    exact hc a b (partner a) (partner b) h.1 h.2.1 h.2.2 ⟨adj a, adj b⟩

theorem graphMatching_adj {n : Nat} {M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Point n))}
    (hp : M.IsPerfectMatching)
    (hc : ∀ a b e d : Point n, a < b → b < e → e < d → ¬ (M.Adj a e ∧ M.Adj b d))
    (a b : Point n) : M.Adj a b ↔ (graphMatching hp hc).val a = b := by
  let h := Classical.choose_spec (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hp a)
  exact ⟨fun hab => (h.2 _ hab).symm, fun e => e ▸ h.1⟩

theorem memGraphArcs {n : Nat} (c : Matching n) (p : Point n × Point n) :
    p ∈ NgePaidQueue.arcs (matchingGraph c) ↔ p.1 < p.2 ∧ c.val p.1 = p.2 := by
  simp only [NgePaidQueue.arcs, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

noncomputable def graphArc {n : Nat} (c : Matching n) :
    Arc c ≃ NgePaidQueue.Arc (matchingGraph c) where
  toFun v := ⟨(v.val, c.val v.val), (memGraphArcs c _).mpr ⟨v.property, rfl⟩⟩
  invFun v := ⟨v.val.1, by
    obtain ⟨hlt, h⟩ := (memGraphArcs c _).mp v.property
    exact h.symm ▸ hlt⟩
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    exact Prod.ext rfl ((memGraphArcs c _).mp v.property).2

theorem graphInterval {n : Nat} (c : Matching n) (v : Arc c) :
    NgePaidQueue.interval (matchingGraph c) (graphArc c v) = interval c v := rfl

theorem graphInside {n : Nat} (c : Matching n) (w v : Arc c) :
    NgePaidQueue.interval (matchingGraph c) (graphArc c w) ⊂
      NgePaidQueue.interval (matchingGraph c) (graphArc c v) ↔ below c w v := by
  constructor
  · intro hin
    have hne : w.val ≠ v.val := by
      intro he
      have : w = v := Subtype.ext he
      subst w
      exact lt_irrefl _ hin
    obtain ⟨hl, hr⟩ := NgePaidQueue.ends_le _ hin.subset
    change v.val.val ≤ w.val.val at hl
    change (c.val w.val).val ≤ (c.val v.val).val at hr
    have hne' : c.val w.val ≠ c.val v.val := fun h => hne (c.property.1.injective h)
    change (v.val.val < w.val.val) ∧ ((c.val w.val).val < (c.val v.val).val)
    exact ⟨lt_of_le_of_ne hl (Ne.symm (fun h => hne (Fin.ext h))),
      lt_of_le_of_ne hr (fun h => hne' (Fin.ext h))⟩
  · rintro ⟨hl, hr⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · rw [graphInterval, graphInterval]
      intro j hj
      have h : covers c w j := (mem_filter_univ _).mp hj
      exact (mem_filter_univ _).mpr ⟨(show v.val.val ≤ w.val.val from hl.le).trans h.1,
        h.2.trans (show (c.val w.val).val < (c.val v.val).val from hr)⟩
    · intro e
      have he := (graphArc c).injective (NgePaidQueue.interval_injective _ e)
      exact (ne_of_gt hl) (congrArg Subtype.val he)

end FockCounterexample.AllSizeSource

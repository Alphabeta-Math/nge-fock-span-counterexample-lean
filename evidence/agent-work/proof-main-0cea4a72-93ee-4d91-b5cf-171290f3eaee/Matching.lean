import FockCounterexample.CanonicalAllSizeSurplusAndDepthIdentities
import Queue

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

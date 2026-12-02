import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

def CanonicalAllSizeSurplusAndDepthIdentities : Prop :=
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

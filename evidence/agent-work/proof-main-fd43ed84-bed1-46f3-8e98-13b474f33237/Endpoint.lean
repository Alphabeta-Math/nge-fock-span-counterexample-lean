import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.FinCases

theorem FourEndpointCrossinglessMatchings :
  ∀ M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Fin 4)),
    (SimpleGraph.Subgraph.IsPerfectMatching M ∧
      (∀ a b c d : Fin 4, a < b → b < c → c < d →
        ¬ (SimpleGraph.Subgraph.Adj M a c ∧ SimpleGraph.Subgraph.Adj M b d))) ↔
    (SimpleGraph.Subgraph.edgeSet M = {Sym2.mk 0 1, Sym2.mk 2 3} ∨
      SimpleGraph.Subgraph.edgeSet M = {Sym2.mk 0 3, Sym2.mk 1 2}) :=
by
  intro M
  have allVertices (v : Fin 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
    fin_cases v <;> decide
  have adjOfEdgeSet {a b c d i j : Fin 4}
      (h : M.edgeSet = {Sym2.mk a b, Sym2.mk c d}) :
      M.Adj i j ↔ (i = a ∧ j = b ∨ i = b ∧ j = a) ∨
        (i = c ∧ j = d ∨ i = d ∧ j = c) := by
    rw [← SimpleGraph.Subgraph.mem_edgeSet, h]
    -- Sym2.eq_iff expresses unordered edge equality in endpoint coordinates.
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨perfect, noncrossing⟩
    -- Alphabeta Math, proof verification item 1 and manuscript §3.
    -- Vertices 0 through 3 encode the ordered boundary points 1 through 4.
    have partners := SimpleGraph.Subgraph.isPerfectMatching_iff.mp perfect
    have unique {a b c : Fin 4} (hab : M.Adj a b) (hac : M.Adj a c) : b = c := by
      obtain ⟨p, _, hp⟩ := partners a
      exact (hp _ hab).trans (hp _ hac).symm
    -- Once a–b is used, the remaining two vertices c and d must pair.
    have remaining {a b c d : Fin 4} (hab : M.Adj a b) (hca : c ≠ a) (hcb : c ≠ b)
        (cover : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d) : M.Adj c d := by
      obtain ⟨v, hcv, _⟩ := partners c
      rcases cover v with rfl | rfl | rfl | rfl
      · exact (hcb (unique hcv.symm hab)).elim
      · exact (hca (unique hcv.symm hab.symm)).elim
      · exact (M.loopless.irrefl _ hcv).elim
      · exact hcv
    -- Uniqueness of partners upgrades the two forced adjacencies to edge-set equality.
    have edges {a b c d : Fin 4} (hab : M.Adj a b) (hcd : M.Adj c d)
        (cover : ∀ v, v = a ∨ v = b ∨ v = c ∨ v = d) :
        M.edgeSet = {Sym2.mk a b, Sym2.mk c d} := by
      ext e
      refine Sym2.inductionOn e fun i j => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [SimpleGraph.Subgraph.mem_edgeSet]
      constructor
      · intro hij
        rcases cover i with rfl | rfl | rfl | rfl
        · left
          rw [unique hij hab]
        · left
          rw [unique hij hab.symm, Sym2.eq_swap]
        · right
          rw [unique hij hcd]
        · right
          rw [unique hij hcd.symm, Sym2.eq_swap]
      · intro h
        apply SimpleGraph.Subgraph.mem_edgeSet.mp
        rcases h with h | h
        · rw [h]
          exact SimpleGraph.Subgraph.mem_edgeSet.mpr hab
        · rw [h]
          exact SimpleGraph.Subgraph.mem_edgeSet.mpr hcd
    obtain ⟨p, h0p, _⟩ := partners 0
    rcases allVertices p with rfl | rfl | rfl | rfl
    · exact (M.loopless.irrefl 0 h0p).elim
    · exact Or.inl (edges h0p (remaining h0p (by decide) (by decide) allVertices) allVertices)
    · have cover (v : Fin 4) : v = 0 ∨ v = 2 ∨ v = 1 ∨ v = 3 := by
        fin_cases v <;> decide
      have h13 : M.Adj 1 3 := remaining h0p (by decide) (by decide) cover
      exact (noncrossing 0 1 2 3 (by decide) (by decide) (by decide) ⟨h0p, h13⟩).elim
    · have cover (v : Fin 4) : v = 0 ∨ v = 3 ∨ v = 1 ∨ v = 2 := by
        fin_cases v <;> decide
      exact Or.inr (edges h0p (remaining h0p (by decide) (by decide) cover) cover)
  · intro listed
    -- The reverse implication of the Lean equivalence checks the partner table
    -- and reads the first and third positions of the only increasing quadruple.
    constructor
    · apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
      intro v
      rcases listed with h | h <;>
        fin_cases v <;>
        simp +decide [adjOfEdgeSet h, ExistsUnique]
    · intro a b c d hab hbc hcd crossing
      have ha : a = 0 := by omega
      have hc : c = 2 := by omega
      have h02 : M.Adj 0 2 := ha ▸ hc ▸ crossing.1
      rcases listed with h | h <;>
        simp +decide [adjOfEdgeSet h] at h02

#print axioms FourEndpointCrossinglessMatchings

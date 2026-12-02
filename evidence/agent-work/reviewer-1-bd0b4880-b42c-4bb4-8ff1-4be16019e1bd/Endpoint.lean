import Mathlib.Combinatorics.SimpleGraph.Matching

def FourEndpointCrossinglessMatchings : Prop :=
  ∀ M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Fin 4)),
    (SimpleGraph.Subgraph.IsPerfectMatching M ∧
      (∀ a b c d : Fin 4, a < b → b < c → c < d →
        ¬ (SimpleGraph.Subgraph.Adj M a c ∧ SimpleGraph.Subgraph.Adj M b d))) ↔
    (SimpleGraph.Subgraph.edgeSet M = {Sym2.mk 0 1, Sym2.mk 2 3} ∨
      SimpleGraph.Subgraph.edgeSet M = {Sym2.mk 0 3, Sym2.mk 1 2})

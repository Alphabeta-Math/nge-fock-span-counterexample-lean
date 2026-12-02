import Source
import FockCounterexample.CanonicalAllSizeFockShiftIdentities

namespace FockCounterexample.AllSizeSource
open scoped Classical BigOperators

variable {K : Type*} [CommRing K] [Nontrivial K] [Algebra Complex K]

/-- The construction lands in weight n and the source shift is a linear endomorphism there.
The other projections identify the coefficient operations used at degree two. -/
theorem sourceFockIdentities (t : Kˣ) (mode : Mode) (n : Nat) (hn : 0 < n) :
    (∀ i : Node n, q (n := n) t i 0 = id) ∧
    (∀ (i : Node n) (a : Nat), 0 < a → q (n := n) t i a 1 = 0) ∧
    (∀ (i j : Node n) (a m : Nat) (f : P K n),
      q (n := n) t i a (h (n := n) j (m : Int) * f) =
        ∑ r ∈ Finset.range (min a m + 1),
          cShift (n := n) t i j r • (h (n := n) j ((m : Int) - (r : Int)) * q (n := n) t i (a-r) f)) ∧
    (∀ c : Matching n, vector t mode c ∈ F K n) ∧
    (∀ i : Node n, ∃ L : Module.End K (F K n),
      ∀ f : F K n, (L f : P K n) = sigma (n := n) t i f) := by
  obtain ⟨_, _, h0, h1, hr, _, _, hv, hs⟩ :=
    CanonicalAllSizeFockShiftIdentities K t 1 mode n hn
  exact ⟨h0, h1, hr, hv, hs⟩

end FockCounterexample.AllSizeSource

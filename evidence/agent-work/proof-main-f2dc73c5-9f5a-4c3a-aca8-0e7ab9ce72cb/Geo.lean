import Graph
import FockCounterexample.FourEndpointCrossinglessMatchings

namespace FockCounterexample.AllSizeSource
namespace Finite
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def cA : Matching 2 :=
  ⟨![1,0,3,2], by unfold Function.Involutive; decide⟩

def cB : Matching 2 :=
  ⟨![3,2,1,0], by unfold Function.Involutive; decide⟩

def kA : Node 2 → Nat := ![1,0,1]
def kL : Node 2 → Nat := ![1,1,0]
def kM : Node 2 → Nat := ![0,2,0]
def kR : Node 2 → Nat := ![0,1,1]

theorem contentsA : contents cA = {kA} := by decide
theorem contentsB : contents cB = {kL,kM,kR} := by decide
theorem depthA : depth cA kA = 0 := by decide
theorem depthL : depth cB kL = 0 := by decide
theorem depthM : depth cB kM = 1 := by decide
theorem depthR : depth cB kR = 0 := by decide
theorem wordsA : ∀ v : Arc cA, ∃ j : Node 2, originWords cA kA v = {fun _ => j} := by decide
theorem wordsL : ∀ v : Arc cB, ∃ j : Node 2, originWords cB kL v = {fun _ => j} := by decide
theorem wordsM : ∀ v : Arc cB, ∃ j : Node 2, originWords cB kM v = {fun _ => j} := by decide
theorem wordsR : ∀ v : Arc cB, ∃ j : Node 2, originWords cB kR v = {fun _ => j} := by decide

theorem matchingCases (c : Matching 2) : c = cA ∨ c = cB := by
  obtain h | h := FourEndpointCrossinglessMatchings (matchingGraph c)
    |>.mp ⟨graph_perfect c, graph_crossingless c⟩
  · left
    apply Subtype.ext
    funext a
    change (matchingGraph c).Adj a (cA.val a)
    rw [← SimpleGraph.Subgraph.mem_edgeSet, h]
    fin_cases a <;> simp [cA]
  · right
    apply Subtype.ext
    funext a
    change (matchingGraph c).Adj a (cB.val a)
    rw [← SimpleGraph.Subgraph.mem_edgeSet, h]
    fin_cases a <;> simp [cB]

theorem gaussianOne {K : Type*} [CommRing K] {n : Nat} (c : Matching n)
    (k : Node n → Nat) (z : K)
    (h : ∀ v : Arc c, ∃ j : Node n, originWords c k v = {fun _ => j}) :
    phi c k z = 1 := by
  classical
  unfold phi
  apply Finset.prod_eq_one
  intro v _
  obtain ⟨j, hj⟩ := h v
  rw [localGaussian, hj, Finset.sum_singleton]
  simp [inversionCount]

end Finite
end FockCounterexample.AllSizeSource

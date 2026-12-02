import Geo
import Shapes

namespace FockCounterexample.AllSizeSource.Finite
open FockCounterexample.AllSizeSource
open scoped Classical BigOperators
set_option maxHeartbeats 2000000

theorem univSingleton {ι : Type*} [Fintype ι] [Subsingleton ι] (i : ι) :
    (Finset.univ : Finset ι) = {i} := by
  ext j
  simp [Subsingleton.elim j i]

variable {K : Type*} [CommRing K]

noncomputable abbrev x : P K 2 := h (n := 2) 0 1
noncomputable abbrev y : P K 2 := h (n := 2) 1 1
noncomputable abbrev z : P K 2 := h (n := 2) 2 1
noncomputable abbrev H : P K 2 := h (n := 2) 1 2
noncomputable abbrev E : P K 2 := y ^ 2 - H

noncomputable def partitionSum {n : Nat} (j : Node n) (m : Nat) (a : K) : P K n :=
  ∑ p : Nat.Partition m, theta (YoungDiagram.ofPartition p) a • schur (n := n) j (YoungDiagram.ofPartition p)

@[simp] theorem partitionSum0 {n : Nat} (j : Node n) (a : K) : partitionSum j 0 a = 1 := by
  unfold partitionSum
  rw [univSingleton p0, Finset.sum_singleton]
  simp

@[simp] theorem partitionSum1 {n : Nat} (j : Node n) (a : K) :
    partitionSum j 1 a = h (n := n) j 1 := by
  unfold partitionSum
  rw [univSingleton p1, Finset.sum_singleton]
  simp

@[simp] theorem partitionSum2 {n : Nat} (j : Node n) (a : K) :
    partitionSum j 2 a = h (n := n) j 2 + a • (h (n := n) j 1 ^ 2 - h (n := n) j 2) := by
  unfold partitionSum
  rw [parts2, Finset.sum_insert (by simpa using distinctParts), Finset.sum_singleton]
  simp

theorem vector_terms {n : Nat} (t : Kˣ) (mode : Mode) (c : Matching n) :
    vector t mode c = ∑ k ∈ contents c, (((t ^ (-depth c k) : Kˣ) : K) * phi c k ((t : K) ^ 2)) •
      ∏ j : Node n, partitionSum j (k j) ((t : K) ^ mode.val) := by
  unfold vector
  simp only [partitionSum, Fintype.prod_sum]

theorem prod_node (f : Node 2 → P K 2) : (∏ j, f j) = f 0 * f 1 * f 2 := by
  exact Fin.prod_univ_three _

theorem vectorA (t : Kˣ) (mode : Mode) : vector t mode cA = x * z := by
  rw [vector_terms, contentsA, Finset.sum_singleton, depthA, gaussianOne cA kA _ wordsA]
  simp [prod_node, kA]

theorem vectorB (t : Kˣ) (mode : Mode) :
    vector t mode cB = x*y + y*z + ((t⁻¹ : Kˣ) : K) • H +
      (((t⁻¹ : Kˣ) : K) * (t : K)^mode.val) • E := by
  have hL : kL ∉ ({kM,kR} : Finset (Node 2 → Nat)) := by decide
  have hM : kM ∉ ({kR} : Finset (Node 2 → Nat)) := by decide
  rw [vector_terms, contentsB, Finset.sum_insert hL, Finset.sum_insert hM, Finset.sum_singleton,
    depthL, depthM, depthR, gaussianOne cB kL _ wordsL, gaussianOne cB kM _ wordsM,
    gaussianOne cB kR _ wordsR]
  simp [prod_node, kL, kM, kR, smul_add, smul_smul]
  abel

end FockCounterexample.AllSizeSource.Finite

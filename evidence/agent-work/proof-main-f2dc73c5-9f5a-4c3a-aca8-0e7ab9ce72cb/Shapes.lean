import Source
import FockCounterexample.CanonicalAllSizeFockShiftIdentities

namespace FockCounterexample.AllSizeSource.Finite
open FockCounterexample.AllSizeSource
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def d0 : YoungDiagram := YoungDiagram.ofRowLens [] (by decide)
def d1 : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
def dR : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)
def dC : YoungDiagram := YoungDiagram.ofRowLens [1,1] (by decide)

def p0 : Nat.Partition 0 := Nat.Partition.indiscrete 0
def p1 : Nat.Partition 1 := Nat.Partition.indiscrete 1
def pR : Nat.Partition 2 := Nat.Partition.indiscrete 2
def pC : Nat.Partition 2 := Nat.Partition.ofSums 2 ([1,1] : List Nat) rfl

theorem parts2 : (Finset.univ : Finset (Nat.Partition 2)) = {pR,pC} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  obtain ⟨l, h⟩ := Quotient.exists_rep p.parts
  have hsum : l.sum = 2 := by
    rw [← Multiset.sum_coe, show (↑l : Multiset Nat) = p.parts from h]
    exact p.parts_sum
  have hpos (a : Nat) (ha : a ∈ l) : 0 < a := p.parts_pos (by rw [← show (↑l : Multiset Nat) = p.parts from h]; exact Multiset.mem_coe.mpr ha)
  cases l with
  | nil => simp at hsum
  | cons a tl =>
    have ha := hpos a (by simp)
    cases tl with
    | nil =>
      left
      have he : a = 2 := by simpa using hsum
      subst a
      exact Nat.Partition.ext h.symm
    | cons b tl =>
      have hb := hpos b (by simp)
      cases tl with
      | nil =>
        right
        simp only [List.sum_cons, List.sum_nil] at hsum
        have he : a = 1 ∧ b = 1 := by omega
        obtain ⟨rfl, rfl⟩ := he
        exact Nat.Partition.ext h.symm
      | cons c tl =>
        have hc := hpos c (by simp)
        simp only [List.sum_cons] at hsum
        omega
theorem distinctParts : pR ≠ pC := by decide
@[simp] theorem dia0 : YoungDiagram.ofPartition p0 = d0 := by
  unfold YoungDiagram.ofPartition d0
  have hp : p0.parts = ([] : List Nat) := rfl
  congr 1
  rw [hp, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

@[simp] theorem dia1 : YoungDiagram.ofPartition p1 = d1 := by
  unfold YoungDiagram.ofPartition d1
  have hp : p1.parts = ([1] : List Nat) := rfl
  congr 1
  rw [hp, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

@[simp] theorem diaR : YoungDiagram.ofPartition pR = dR := by
  unfold YoungDiagram.ofPartition dR
  have hp : pR.parts = ([2] : List Nat) := rfl
  congr 1
  rw [hp, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

@[simp] theorem diaC : YoungDiagram.ofPartition pC = dC := by
  unfold YoungDiagram.ofPartition dC
  have hp : pC.parts = ([1,1] : List Nat) := rfl
  congr 1
  rw [hp, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

@[simp] theorem trans0 : d0.transpose = d0 := by
  apply YoungDiagram.ext
  decide
@[simp] theorem trans1 : d1.transpose = d1 := by
  apply YoungDiagram.ext
  decide
@[simp] theorem transR : dR.transpose = dC := by
  apply YoungDiagram.ext
  decide
@[simp] theorem transC : dC.transpose = dR := by
  apply YoungDiagram.ext
  decide

@[simp] theorem rows0 : d0.rowLens = [] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
@[simp] theorem rows1 : d1.rowLens = [1] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
@[simp] theorem rowsR : dR.rowLens = [2] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
@[simp] theorem rowsC : dC.rowLens = [1,1] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)

def standard {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) : Prop :=
  ∀ x y : ↥μ.cells,
    ((x.val.1 = y.val.1 ∧ x.val.2 < y.val.2) ∨
      (x.val.2 = y.val.2 ∧ x.val.1 < y.val.1)) → T.symm x < T.symm y

local instance standardDec {μ : YoungDiagram} : DecidablePred (@standard μ) := fun T => by
  unfold standard
  infer_instance

def ranks (μ : YoungDiagram) : Finset (Fin μ.card ≃ ↥μ.cells) :=
  Finset.univ.filter standard

def descends {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) (a : Fin μ.card) : Prop :=
  ∃ b : Fin μ.card, b.val = a.val + 1 ∧ (T a).val.1 < (T b).val.1

local instance descendsDec {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) :
    DecidablePred (descends T) := fun _ => by unfold descends; infer_instance

def rankMaj {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) : Nat :=
  (Finset.univ.filter (descends T)).sum (fun a => a.val + 1)

theorem rank_bridge (μ : YoungDiagram) : tableaux μ = ranks μ := by
  unfold tableaux ranks
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, standard]

theorem major_bridge {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) :
    majorIndex μ T = rankMaj T := by
  unfold majorIndex rankMaj
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, descends]

theorem rankCard0 : (ranks d0).card = 1 := by decide
theorem rankCard1 : (ranks d1).card = 1 := by decide
theorem rankCardR : (ranks dR).card = 1 := by decide
theorem rankCardC : (ranks dC).card = 1 := by decide
theorem maj0 : ∀ T ∈ ranks d0, rankMaj T = 0 := by decide
theorem maj1 : ∀ T ∈ ranks d1, rankMaj T = 0 := by decide
theorem majR : ∀ T ∈ ranks dR, rankMaj T = 0 := by decide
theorem majC : ∀ T ∈ ranks dC, rankMaj T = 1 := by decide

theorem theta_pow {K : Type*} [CommRing K] (μ : YoungDiagram) (z : K) (m : Nat)
    (hc : (ranks μ).card = 1) (hm : ∀ T ∈ ranks μ, rankMaj T = m) :
    theta μ z = z ^ m := by
  classical
  unfold theta
  rw [rank_bridge]
  calc
    _ = ∑ _T ∈ ranks μ, z ^ m := Finset.sum_congr rfl (fun T hT => by rw [major_bridge, hm T hT])
    _ = z ^ m := by simp [hc]

@[simp] theorem theta0 {K : Type*} [CommRing K] (z : K) : theta d0 z = 1 := by
  simpa using theta_pow d0 z 0 rankCard0 maj0
@[simp] theorem theta1 {K : Type*} [CommRing K] (z : K) : theta d1 z = 1 := by
  simpa using theta_pow d1 z 0 rankCard1 maj1
@[simp] theorem thetaR {K : Type*} [CommRing K] (z : K) : theta dR z = 1 := by
  simpa using theta_pow dR z 0 rankCardR majR
@[simp] theorem thetaC {K : Type*} [CommRing K] (z : K) : theta dC z = z := by
  simpa using theta_pow dC z 1 rankCardC majC

variable {K : Type*} [CommRing K] {n : Nat}

noncomputable def schurRows (j : Node n) (rows : List Nat) : P K n :=
  Matrix.det (fun a b : Fin rows.length => h (n := n) j (↑rows[a] - (a.val : Int) + (b.val : Int)))

theorem schur_eq_rows (j : Node n) (μ : YoungDiagram) :
    schur (K := K) (n := n) j μ = schurRows j μ.rowLens := by
  unfold schur schurRows
  congr 1
  funext a b
  change h (n := n) j (jt μ a.val b.val) = h (n := n) j (↑(μ.rowLens[a.val]) - (a.val : Int) + (b.val : Int))
  rw [YoungDiagram.get_rowLens]
  rfl

theorem hZero (j : Node n) : h (K := K) (n := n) j 0 = 1 := rfl

@[simp] theorem schur0 (j : Node n) : schur (K := K) (n := n) j d0 = 1 := by
  rw [schur_eq_rows, rows0]
  exact Matrix.det_fin_zero

@[simp] theorem schur1 (j : Node n) : schur (K := K) (n := n) j d1 = h (n := n) j 1 := by
  rw [schur_eq_rows, rows1]
  exact Matrix.det_fin_one _

@[simp] theorem schurR (j : Node n) : schur (K := K) (n := n) j dR = h (n := n) j 2 := by
  rw [schur_eq_rows, rowsR]
  exact Matrix.det_fin_one _

@[simp] theorem schurC (j : Node n) :
    schur (K := K) (n := n) j dC = h (n := n) j 1 ^ 2 - h (n := n) j 2 := by
  rw [schur_eq_rows, rowsC]
  unfold schurRows
  let M : Matrix (Fin 2) (Fin 2) (P K n) := fun a b =>
    h (K := K) (n := n) j (↑([1,1][a.val]) - (a.val : Int) + (b.val : Int))
  change M.det = _
  rw [Matrix.det_fin_two, pow_two]
  change h (n := n) j 1 * h (n := n) j 1 - h (n := n) j 2 * h (n := n) j 0 = _
  rw [hZero, mul_one]

end FockCounterexample.AllSizeSource.Finite

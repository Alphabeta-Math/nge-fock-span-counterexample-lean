import Mathlib.Basic.Complex.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.Units
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable def checkTranslatedEndpoint : Prop :=
show Prop from by
  classical
  exact
    ∀ (K : Type*) [CommRing K] [Nontrivial K] [Algebra Complex K]
      (t _A : Kˣ) (ε : {e : Nat // e = 1 ∨ e = 2}) (n : Nat), 0 < n →
    let Point := Fin (2 * n)
    let Node := Fin (2 * n - 1)
    let Match := {c : Point → Point //
      Function.Involutive c ∧ (∀ a, c a ≠ a) ∧
        ∀ a b, ¬ (a < b ∧ b < c a ∧ c a < c b)}
    let Arc := fun c : Match => {a : Point // a < c.val a}
    let covers := fun (c : Match) (v : Arc c) (j : Node) =>
      v.val.val ≤ j.val ∧ j.val < (c.val v.val).val
    let below := fun (c : Match) (w v : Arc c) =>
      v.val < w.val ∧ c.val w.val < c.val v.val
    let children := fun (c : Match) (v : Arc c) =>
      Finset.filter (fun w : Arc c =>
        below c w v ∧ ¬ ∃ u : Arc c, below c w u ∧ below c u v) Finset.univ
    let direct := fun (c : Match) (v : Arc c) (j : Node) =>
      covers c v j ∧ ¬ ∃ w : Arc c, below c w v ∧ covers c w j
    let content := fun (c : Match) (α : Arc c → Node) (j : Node) =>
      (Finset.filter (fun v : Arc c => α v = j) Finset.univ).card
    let contents := fun c : Match =>
      (Finset.filter (fun α : Arc c → Node => ∀ v, covers c v (α v))
        Finset.univ).image (content c)
    let subtreeSize := fun (c : Match) (v : Arc c) =>
      (Finset.filter (fun w : Arc c => w = v ∨ below c w v) Finset.univ).card
    let surplus := fun (c : Match) (k : Node → Nat) (v : Arc c) =>
      (Finset.sum (Finset.filter (covers c v) Finset.univ) k) - subtreeSize c v
    let height := fun (c : Match) (j : Node) =>
      (Finset.filter (fun v : Arc c => covers c v j) Finset.univ).card
    let strictPairs := fun c : Match =>
      (Finset.filter (fun p : Arc c × Arc c => below c p.2 p.1) Finset.univ).card
    let depth := fun (c : Match) (k : Node → Nat) =>
      (Finset.sum Finset.univ (fun j : Node => (k j : Int) * (height c j : Int)))
        - (n : Int) - (strictPairs c : Int)
    -- A child role is labeled by its left column. Unused columns have multiplicity zero.
    let multiplicity := fun (c : Match) (k : Node → Nat) (v : Arc c) (j : Node) =>
      (if direct c v j then k j else 0) +
        Finset.sum ((children c v).filter (fun w => w.val.val = j.val)) (surplus c k)
    let originWords := fun (c : Match) (k : Node → Nat) (v : Arc c) =>
      Finset.filter (fun ω : Fin (surplus c k v + 1) → Node =>
        ∀ j : Node, (Finset.filter (fun a => ω a = j) Finset.univ).card =
          multiplicity c k v j) Finset.univ
    let inv := fun (m : Nat) (ω : Fin m → Node) =>
      (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ω p.2 < ω p.1)
        Finset.univ).card
    let phi := fun (c : Match) (k : Node → Nat) (z : K) =>
      Finset.prod Finset.univ (fun v : Arc c =>
        Finset.sum (originWords c k v) (fun ω => z ^ inv (surplus c k v + 1) ω))
    let tableaux := fun μ : YoungDiagram =>
      Finset.filter (fun T : Fin μ.card ≃ ↥μ.cells =>
        ∀ x y : ↥μ.cells,
          ((x.val.1 = y.val.1 ∧ x.val.2 < y.val.2) ∨
            (x.val.2 = y.val.2 ∧ x.val.1 < y.val.1)) → T.symm x < T.symm y)
        Finset.univ
    let maj := fun (μ : YoungDiagram) (T : Fin μ.card ≃ ↥μ.cells) =>
      Finset.sum (Finset.filter (fun a : Fin μ.card =>
        ∃ b : Fin μ.card, b.val = a.val + 1 ∧ (T a).val.1 < (T b).val.1)
        Finset.univ) (fun a => a.val + 1)
    let theta := fun (μ : YoungDiagram) (z : K) =>
      Finset.sum (tableaux μ) (fun T => z ^ maj μ T)
    let Creator := Node × PNat
    let P := MvPolynomial Creator K
    let deg := fun d : Nat =>
      MvPolynomial.weightedHomogeneousSubmodule K (fun v : Creator => v.2.val) d
    let h : Node → Int → P := fun j m =>
      if hm : 0 < m.toNat then
        MvPolynomial.X (R := K) ((j, ⟨m.toNat, hm⟩) : Creator)
      else if m = 0 then (1 : P) else 0
    let cShift := fun (i j : Node) (r : Nat) =>
      if i = j then
        Finset.sum (Finset.range (r + 1))
          (fun a => (((t ^ (-(r : Int) + 2 * (a : Int))) : Kˣ) : K))
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        if r ≤ 1 then (1 : K) else 0
      else if r = 0 then (1 : K) else 0
    let Q : Node → (P →ₐ[K] Polynomial P) := fun i =>
      MvPolynomial.aeval (R := K) (fun v : Creator =>
        Finset.sum (Finset.range (v.2.val + 1)) (fun r =>
          Polynomial.monomial r
            (cShift i v.1 r • h v.1 ((v.2.val : Int) - (r : Int)))))
    let q := fun (i : Node) (a : Nat) (f : P) =>
      Polynomial.lcoeff P a (Q i f)
    let qInt : Node → Int → P → P := fun i a f =>
      if 0 ≤ a then q i a.toNat f else 0
    let jt := fun (μ : YoungDiagram) (a b : Nat) =>
      (μ.rowLen a : Int) - (a : Int) + (b : Int)
    let schur : Node → YoungDiagram → P := fun j μ =>
      Matrix.det (fun a b : Fin μ.rowLens.length => h j (jt μ a.val b.val))
    let annihilate : Node → YoungDiagram → P → P := fun i μ f =>
      Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin μ.rowLens.length)))
        (fun π =>
          ((Equiv.Perm.sign π : Int) : K) •
            (List.ofFn (fun a : Fin μ.rowLens.length => jt μ a.val (π a).val)).foldr
              (qInt i) f)
    let durfee := fun μ : YoungDiagram =>
      (Finset.filter (fun a : Nat => (a, a) ∈ μ.cells)
        (Finset.range μ.rowLens.length)).card
    let statistic := fun μ : YoungDiagram =>
      let r := durfee μ
      2 * (Finset.sum (Finset.range r) (fun a => (μ.rowLen a : Int))) -
        (μ.card : Int) - (r : Int) ^ (2 : Nat) + (r : Int)
    let sigma := fun (i : Node) (f : P) =>
      Finset.sum (Finset.range (n + 1)) (fun m =>
        Finset.sum Finset.univ (fun partition : Nat.Partition m =>
          let μ := YoungDiagram.ofPartition partition
          let d := statistic μ
          (↑((-1 : Kˣ) ^ d) * ↑(t ^ (-d)) : K) •
            (schur i μ * annihilate i μ.transpose f)))
    let vector := fun c : Match =>
      Finset.sum (contents c) (fun k =>
        ((((t ^ (-depth c k)) : Kˣ) : K) * phi c k ((t : K) ^ (2 : Nat))) •
          Finset.sum Finset.univ (fun partitions : (j : Node) → Nat.Partition (k j) =>
            Finset.prod Finset.univ (fun j : Node =>
              let μ := YoungDiagram.ofPartition (partitions j)
              theta μ ((t : K) ^ ε.val) • schur j μ)))
    (∀ (i : Node) (a : Nat), ∃ L : P →ₗ[K] P, ∀ f, L f = q i a f) ∧
    (∀ (i j : Node) (a b : Nat) (f : P), q i a (q j b f) = q j b (q i a f)) ∧
    (∀ i : Node, q i 0 = (id : P → P)) ∧
    (∀ (i : Node) (a : Nat), 0 < a → q i a 1 = 0) ∧
    (∀ (i j : Node) (a m : Nat) (f : P),
      q i a (h j (m : Int) * f) =
        Finset.sum (Finset.range (min a m + 1)) (fun r =>
          cShift i j r • (h j ((m : Int) - (r : Int)) * q i (a - r) f))) ∧
    (∀ (i : Node) (a d : Nat) (f : P), f ∈ deg d →
      q i a f ∈ (if a ≤ d then deg (d - a) else ⊥)) ∧
    (∀ (i : Node) (μ : YoungDiagram) (d : Nat) (f : P), f ∈ deg d →
      schur i μ * f ∈ deg (d + μ.card) ∧
        annihilate i μ f ∈ (if μ.card ≤ d then deg (d - μ.card) else ⊥)) ∧
    (∀ c : Match, vector c ∈ deg n) ∧
    (∀ i : Node, ∃ L : (deg n) →ₗ[K] (deg n),
      ∀ f : deg n, (L f : P) = sigma i (f : P))

import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.RingTheory.PowerSeries.Inverse

private def FourEndpointCrossinglessMatchings : Prop :=
∀ M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Fin 4)),
  (SimpleGraph.Subgraph.IsPerfectMatching M ∧
    (∀ a b c d : Fin 4, a < b → b < c → c < d →
      ¬ (SimpleGraph.Subgraph.Adj M a c ∧ SimpleGraph.Subgraph.Adj M b d))) ↔
  (SimpleGraph.Subgraph.edgeSet M = {Sym2.mk 0 1, Sym2.mk 2 3} ∨
    SimpleGraph.Subgraph.edgeSet M = {Sym2.mk 0 3, Sym2.mk 1 2})

private def FourEndpointMarkedCrossConfigurations : Prop :=
let R := LaurentPolynomial Complex
let Fock := MvPolynomial (Fin 3 × PNat) R
let T : Int → R := LaurentPolynomial.T
let create := CreationPolynomialFockRealization.2.2.1 3
let p := fun i : Fin 3 => create (i, 1)
let h := fun i : Fin 3 => create (i, 2)
let complete := fun i : Fin 3 =>
  (PowerSeries.mk (fun n => if hn : 0 < n then create (i, ⟨n, hn⟩) else 1) :
    PowerSeries Fock)
let e := fun i : Fin 3 =>
  PowerSeries.coeff 2 (PowerSeries.invOfUnit (complete i) 1)
let A : Fin 2 → Fin 4 × Fin 4 := ![(0, 1), (2, 3)]
let B : Fin 2 → Fin 4 × Fin 4 := ![(1, 2), (0, 3)]
let edges := fun arcs : Fin 2 → Fin 4 × Fin 4 =>
  ({Sym2.mk (arcs 0).1 (arcs 0).2, Sym2.mk (arcs 1).1 (arcs 1).2} :
    Set (Sym2 (Fin 4)))
let lines := fun arc : Fin 4 × Fin 4 =>
  Finset.filter (fun i : Fin 3 => arc.1.val ≤ i.val ∧ i.val < arc.2.val) Finset.univ
let depth := fun (arcs : Fin 2 → Fin 4 × Fin 4) (r : Fin 2) (i : Fin 3) =>
  Finset.card (Finset.filter (fun s : Fin 2 => s < r ∧ i ∈ lines (arcs s)) Finset.univ)
let choices := fun arcs : Fin 2 → Fin 4 × Fin 4 =>
  Finset.product (lines (arcs 0)) (lines (arcs 1))
let word := fun c : Fin 3 × Fin 3 => (min c.1 c.2, max c.1 c.2)
let fiber := fun arcs (c : Fin 3 × Fin 3) =>
  Finset.filter (fun d => word d = word c) (choices arcs)
let gaussianOne := fun (scale : Int) (n : Nat) =>
  Finset.sum (Finset.range n) (fun j => T (scale * Int.ofNat j))
let phi := fun (scale : Int) arcs (c : Fin 3 × Fin 3) =>
  let first := Finset.filter
    (fun r : Fin 2 => r = 0 ∧ lines (arcs r) = {c.1}) Finset.univ
  let remaining := Finset.filter
    (fun r : Fin 2 => r ≠ 0 ∧ c.2 ∈ lines (arcs r)) Finset.univ
  gaussianOne scale (Finset.card first) * gaussianOne scale (Finset.card remaining)
let tableaux := Finset.filter (fun f : Fin 2 × Fin 2 => f.1 < f.2) Finset.univ
let theta := fun (scale : Int) (column : Bool) =>
  Finset.sum tableaux
    (fun f => T (scale * (if column = true ∧ f.1 < f.2 then 1 else 0)))
let weight := fun arcs (c : Fin 3 × Fin 3) =>
  phi 2 arcs c * T (- Int.ofNat (depth arcs 0 c.1 + depth arcs 1 c.2))
let completeWord := fun c : Fin 3 × Fin 3 => p (word c).1 * p (word c).2
let contribution := fun arcs (c : Fin 3 × Fin 3) =>
  if c.1 = c.2 then
    (weight arcs c * theta 2 false) • h c.1 + (weight arcs c * theta 2 true) • e c.1
  else weight arcs c • completeWord c
let mixed := fun arcs (c : Fin 3 × Fin 3) (v : Fock) =>
  fiber arcs c = {c} ∧
  depth arcs 0 c.1 = 0 ∧ depth arcs 1 c.2 = 0 ∧
  phi 1 arcs c = 1 ∧ weight arcs c = 1 ∧
  completeWord c = v ∧ contribution arcs c = v
(∀ M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Fin 4)),
  SimpleGraph.Subgraph.IsPerfectMatching M →
  (∀ a b c d : Fin 4, a < b → b < c → c < d →
    ¬ (SimpleGraph.Subgraph.Adj M a c ∧ SimpleGraph.Subgraph.Adj M b d)) →
  SimpleGraph.Subgraph.edgeSet M = edges A ∨ SimpleGraph.Subgraph.edgeSet M = edges B) ∧
(lines (A 0) = {0} ∧ lines (A 1) = {2} ∧ choices A = {(0, 2)} ∧
  mixed A (0, 2) (p 0 * p 2)) ∧
(lines (B 0) = {1} ∧ lines (B 1) = {0, 1, 2} ∧ choices B = {(1, 0), (1, 1), (1, 2)} ∧
  mixed B (1, 0) (p 0 * p 1) ∧ mixed B (1, 2) (p 1 * p 2)) ∧
(fiber B (1, 1) = {(1, 1)} ∧ depth B 0 1 = 0 ∧ depth B 1 1 = 1 ∧
  depth B 0 1 + depth B 1 1 = 1 ∧ completeWord (1, 1) = p 1 ^ 2 ∧
  phi 1 B (1, 1) = 1 ∧ theta 1 false = 1 ∧ theta 1 true = T 1 ∧
  weight B (1, 1) * theta 2 false = T (-1) ∧
  weight B (1, 1) * theta 2 true = T 1 ∧
  contribution B (1, 1) = T (-1) • h 1 + T 1 • e 1 ∧
  ¬ ∃ s : R, s • (h 1 + e 1) = contribution B (1, 1)) ∧
(Finset.sum (choices A) (contribution A) = p 0 * p 2 ∧
  Finset.sum (choices B) (contribution B) = p 0 * p 1 + p 1 * p 2 + T (-1) • h 1 + T 1 • e 1)

private theorem classifiedMatchings (checked : FourEndpointCrossinglessMatchings) :
let A : Fin 2 → Fin 4 × Fin 4 := ![(0, 1), (2, 3)]
let B : Fin 2 → Fin 4 × Fin 4 := ![(1, 2), (0, 3)]
let edges := fun arcs : Fin 2 → Fin 4 × Fin 4 =>
  ({Sym2.mk (arcs 0).1 (arcs 0).2, Sym2.mk (arcs 1).1 (arcs 1).2} :
    Set (Sym2 (Fin 4)))
let Matching := { M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Fin 4)) //
  SimpleGraph.Subgraph.IsPerfectMatching M ∧
  (∀ a b c d : Fin 4, a < b → b < c → c < d →
    ¬ (SimpleGraph.Subgraph.Adj M a c ∧ SimpleGraph.Subgraph.Adj M b d)) }
∀ M : Matching,
  SimpleGraph.Subgraph.edgeSet M.val = edges A ∨
    SimpleGraph.Subgraph.edgeSet M.val = edges B :=
  fun M => ((checked M.val).1 M.property).imp id
    (fun h => h.trans (Set.pair_comm (Sym2.mk 0 3) (Sym2.mk 1 2)))

private theorem allPrescribedVectors (checked : FourEndpointMarkedCrossConfigurations) :
let R := LaurentPolynomial Complex
let Fock := MvPolynomial (Fin 3 × PNat) R
let T : Int → R := LaurentPolynomial.T
let create := _root_.CreationPolynomialFockRealization.2.2.1 3
let p := fun i : Fin 3 => create (i, 1)
let h := fun i : Fin 3 => create (i, 2)
let complete := fun i : Fin 3 =>
  (PowerSeries.mk (fun n => if hn : 0 < n then create (i, ⟨n, hn⟩) else 1) :
    PowerSeries Fock)
let e := fun i : Fin 3 =>
  PowerSeries.coeff 2 (PowerSeries.invOfUnit (complete i) 1)
let A : Fin 2 → Fin 4 × Fin 4 := ![(0, 1), (2, 3)]
let B : Fin 2 → Fin 4 × Fin 4 := ![(1, 2), (0, 3)]
let lines := fun arc : Fin 4 × Fin 4 =>
  Finset.filter (fun i : Fin 3 => arc.1.val ≤ i.val ∧ i.val < arc.2.val) Finset.univ
let depth := fun (arcs : Fin 2 → Fin 4 × Fin 4) (r : Fin 2) (i : Fin 3) =>
  Finset.card (Finset.filter (fun s : Fin 2 => s < r ∧ i ∈ lines (arcs s)) Finset.univ)
let choices := fun arcs : Fin 2 → Fin 4 × Fin 4 =>
  Finset.product (lines (arcs 0)) (lines (arcs 1))
let word := fun c : Fin 3 × Fin 3 => (min c.1 c.2, max c.1 c.2)
let gaussianOne := fun (scale : Int) (n : Nat) =>
  Finset.sum (Finset.range n) (fun j => T (scale * Int.ofNat j))
let phi := fun (scale : Int) arcs (c : Fin 3 × Fin 3) =>
  let first := Finset.filter
    (fun r : Fin 2 => r = 0 ∧ lines (arcs r) = {c.1}) Finset.univ
  let remaining := Finset.filter
    (fun r : Fin 2 => r ≠ 0 ∧ c.2 ∈ lines (arcs r)) Finset.univ
  gaussianOne scale (Finset.card first) * gaussianOne scale (Finset.card remaining)
let tableaux := Finset.filter (fun f : Fin 2 × Fin 2 => f.1 < f.2) Finset.univ
let theta := fun (scale : Int) (column : Bool) =>
  Finset.sum tableaux
    (fun f => T (scale * (if column = true ∧ f.1 < f.2 then 1 else 0)))
let weight := fun arcs (c : Fin 3 × Fin 3) =>
  phi 2 arcs c * T (- Int.ofNat (depth arcs 0 c.1 + depth arcs 1 c.2))
let completeWord := fun c : Fin 3 × Fin 3 => p (word c).1 * p (word c).2
let contribution := fun arcs (c : Fin 3 × Fin 3) =>
  if c.1 = c.2 then
    (weight arcs c * theta 2 false) • h c.1 + (weight arcs c * theta 2 true) • e c.1
  else weight arcs c • completeWord c
let prescribed := fun arcs => Finset.sum (choices arcs) (contribution arcs)
let x := p 0
let y := p 1
let z := p 2
let H := h 1
let E := e 1
let vA := prescribed A
let vB := prescribed B
vA = x * z ∧ vB = x * y + y * z + T (-1) • H + T 1 • E :=
  checked.2.2.2.2

private theorem sourceArcOrdering :
let A : Fin 2 → Fin 4 × Fin 4 := ![(0, 1), (2, 3)]
let B : Fin 2 → Fin 4 × Fin 4 := ![(1, 2), (0, 3)]
let arcLength := fun arc : Fin 4 × Fin 4 => arc.2.val - arc.1.val
let ordered := fun arcs : Fin 2 → Fin 4 × Fin 4 =>
  (arcs 0).1 < (arcs 0).2 ∧ (arcs 1).1 < (arcs 1).2 ∧
  (arcLength (arcs 0) < arcLength (arcs 1) ∨
    (arcLength (arcs 0) = arcLength (arcs 1) ∧ (arcs 0).1 < (arcs 1).1))
ordered A ∧ ordered B := by decide

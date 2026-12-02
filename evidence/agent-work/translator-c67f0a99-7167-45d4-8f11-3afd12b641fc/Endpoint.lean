import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.RingTheory.PowerSeries.Inverse

def ActualPrescribedMatchingVectors : Prop :=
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
let arcLength := fun arc : Fin 4 × Fin 4 => arc.2.val - arc.1.val
let ordered := fun arcs : Fin 2 → Fin 4 × Fin 4 =>
  (arcs 0).1 < (arcs 0).2 ∧ (arcs 1).1 < (arcs 1).2 ∧
  (arcLength (arcs 0) < arcLength (arcs 1) ∨
    (arcLength (arcs 0) = arcLength (arcs 1) ∧ (arcs 0).1 < (arcs 1).1))
let Matching := { M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Fin 4)) //
  SimpleGraph.Subgraph.IsPerfectMatching M ∧
  (∀ a b c d : Fin 4, a < b → b < c → c < d →
    ¬ (SimpleGraph.Subgraph.Adj M a c ∧ SimpleGraph.Subgraph.Adj M b d)) }
let W₂ : Submodule R Fock := Submodule.span R
  {v | ∃ (M : Matching) (arcs : Fin 2 → Fin 4 × Fin 4),
    edges arcs = SimpleGraph.Subgraph.edgeSet M.val ∧ ordered arcs ∧ v = prescribed arcs}
let x := p 0
let y := p 1
let z := p 2
let H := h 1
let E := e 1
let vA := prescribed A
let vB := prescribed B
let degreeTwo := _root_.CreationPolynomialFockRealization.2.2.2.2.2.1 3 2
vA = x * z ∧
vB = x * y + y * z + T (-1) • H + T 1 • E ∧
W₂ = Submodule.span R ({vA} : Set Fock) ⊔ Submodule.span R ({vB} : Set Fock) ∧
W₂ ≤ degreeTwo

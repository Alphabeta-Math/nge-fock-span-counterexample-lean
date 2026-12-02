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
let R := _root_.LaurentPolynomial _root_.Complex
let Fock := _root_.MvPolynomial (_root_.Fin 3 × _root_.PNat) R
let T : _root_.Int → R := _root_.LaurentPolynomial.T
let create := _root_.CreationPolynomialFockRealization.2.2.1 3
let p := fun i : _root_.Fin 3 => create (i, 1)
let h := fun i : _root_.Fin 3 => create (i, 2)
let complete := fun i : _root_.Fin 3 =>
  (_root_.PowerSeries.mk (fun n => if hn : 0 < n then create (i, ⟨n, hn⟩) else 1) :
    _root_.PowerSeries Fock)
let e := fun i : _root_.Fin 3 =>
  _root_.PowerSeries.coeff 2 (_root_.PowerSeries.invOfUnit (complete i) 1)
let A : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(0, 1), (2, 3)]
let B : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(1, 2), (0, 3)]
let edges := fun arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 =>
  ({_root_.Sym2.mk (arcs 0).1 (arcs 0).2, _root_.Sym2.mk (arcs 1).1 (arcs 1).2} :
    _root_.Set (_root_.Sym2 (_root_.Fin 4)))
let lines := fun arc : _root_.Fin 4 × _root_.Fin 4 =>
  _root_.Finset.filter (fun i : _root_.Fin 3 => arc.1.val ≤ i.val ∧ i.val < arc.2.val)
    _root_.Finset.univ
let depth := fun (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
    (r : _root_.Fin 2) (i : _root_.Fin 3) =>
  _root_.Finset.card
    (_root_.Finset.filter (fun s : _root_.Fin 2 => s < r ∧ i ∈ lines (arcs s))
      _root_.Finset.univ)
let choices := fun arcs => _root_.Finset.product (lines (arcs 0)) (lines (arcs 1))
let word := fun c : _root_.Fin 3 × _root_.Fin 3 =>
  (_root_.Min.min c.1 c.2, _root_.Max.max c.1 c.2)
let fiber := fun arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
  _root_.Finset.filter (fun d => word d = word c) (choices arcs)
let gaussianOne := fun (scale : _root_.Int) (n : _root_.Nat) =>
  _root_.Finset.sum (_root_.Finset.range n) (fun j => T (scale * _root_.Int.ofNat j))
let phi := fun (scale : _root_.Int) arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
  let first := _root_.Finset.filter
    (fun r : _root_.Fin 2 => r = 0 ∧ lines (arcs r) = {c.1}) _root_.Finset.univ
  let remaining := _root_.Finset.filter
    (fun r : _root_.Fin 2 => r ≠ 0 ∧ c.2 ∈ lines (arcs r)) _root_.Finset.univ
  gaussianOne scale (_root_.Finset.card first) * gaussianOne scale (_root_.Finset.card remaining)
let tableaux := _root_.Finset.filter
  (fun f : _root_.Fin 2 × _root_.Fin 2 => f.1 < f.2) _root_.Finset.univ
let theta := fun (scale : _root_.Int) (column : _root_.Bool) =>
  _root_.Finset.sum tableaux
    (fun f => T (scale * (if column = true ∧ f.1 < f.2 then 1 else 0)))
let mixedTheta := fun (scale : _root_.Int) =>
  (_root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Fin 1))
    (fun _ => T (scale * 0))) ^ 2
let weight := fun arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
  phi 2 arcs c * T (- _root_.Int.ofNat (depth arcs 0 c.1 + depth arcs 1 c.2))
let spreading := fun (thetaScale : _root_.Int) column arcs c =>
  theta thetaScale column * weight arcs c
let completeWord := fun c : _root_.Fin 3 × _root_.Fin 3 =>
  p (word c).1 * p (word c).2
let contribution := fun (thetaScale : _root_.Int) arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
  if c.1 = c.2 then
    spreading thetaScale false arcs c • h c.1 + spreading thetaScale true arcs c • e c.1
  else (mixedTheta thetaScale * weight arcs c) • completeWord c
let mixed := fun arcs (c : _root_.Fin 3 × _root_.Fin 3) (v : Fock) =>
  fiber arcs c = {c} ∧
  depth arcs 0 c.1 = 0 ∧ depth arcs 1 c.2 = 0 ∧
  phi 1 arcs c = 1 ∧ phi 2 arcs c = 1 ∧ weight arcs c = 1 ∧
  completeWord c = v ∧ contribution 1 arcs c = v ∧ contribution 2 arcs c = v
let prescribed := fun (thetaScale : _root_.Int) arcs =>
  _root_.Finset.sum (choices arcs) (contribution thetaScale arcs)
let vB := fun c : R => p 0 * p 1 + p 1 * p 2 + T (-1) • h 1 + c • e 1
(∀ M : _root_.SimpleGraph.Subgraph (⊤ : _root_.SimpleGraph (_root_.Fin 4)),
  (_root_.SimpleGraph.Subgraph.IsPerfectMatching M ∧
    (∀ a b c d : _root_.Fin 4, a < b → b < c → c < d →
      ¬ (_root_.SimpleGraph.Subgraph.Adj M a c ∧ _root_.SimpleGraph.Subgraph.Adj M b d))) ↔
  (_root_.SimpleGraph.Subgraph.edgeSet M = edges A ∨ _root_.SimpleGraph.Subgraph.edgeSet M = edges B)) ∧
(lines (A 0) = {0} ∧ lines (A 1) = {2} ∧ choices A = {(0, 2)} ∧
  mixed A (0, 2) (p 0 * p 2)) ∧
(lines (B 0) = {1} ∧ lines (B 1) = {0, 1, 2} ∧ choices B = {(1, 0), (1, 1), (1, 2)} ∧
  mixed B (1, 0) (p 0 * p 1) ∧ mixed B (1, 2) (p 1 * p 2)) ∧
(fiber B (1, 1) = {(1, 1)} ∧ depth B 0 1 = 0 ∧ depth B 1 1 = 1 ∧
  depth B 0 1 + depth B 1 1 = 1 ∧ completeWord (1, 1) = p 1 ^ 2 ∧
  e 1 = p 1 ^ 2 - h 1 ∧ phi 1 B (1, 1) = 1 ∧ phi 2 B (1, 1) = 1 ∧
  theta 1 false = 1 ∧ theta 1 true = T 1 ∧
  spreading 1 false B (1, 1) = T (-1) ∧ spreading 1 true B (1, 1) = 1 ∧
  spreading 2 false B (1, 1) = T (-1) ∧ spreading 2 true B (1, 1) = T 1 ∧
  contribution 1 B (1, 1) = T (-1) • h 1 + e 1 ∧
  contribution 2 B (1, 1) = T (-1) • h 1 + T 1 • e 1) ∧
(prescribed 1 A = p 0 * p 2 ∧ prescribed 1 B = vB 1 ∧
  prescribed 2 A = p 0 * p 2 ∧ prescribed 2 B = vB (T 1))

private theorem matchingHasOrderedArcs (checked : FourEndpointCrossinglessMatchings) :
let A : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(0, 1), (2, 3)]
let B : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(1, 2), (0, 3)]
let edges := fun arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 =>
  ({_root_.Sym2.mk (arcs 0).1 (arcs 0).2, _root_.Sym2.mk (arcs 1).1 (arcs 1).2} :
    _root_.Set (_root_.Sym2 (_root_.Fin 4)))
let arcLength := fun arc : _root_.Fin 4 × _root_.Fin 4 => arc.2.val - arc.1.val
let ordered := fun arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 =>
  (arcs 0).1 < (arcs 0).2 ∧ (arcs 1).1 < (arcs 1).2 ∧
  (arcLength (arcs 0) < arcLength (arcs 1) ∨
    (arcLength (arcs 0) = arcLength (arcs 1) ∧ (arcs 0).1 < (arcs 1).1))
let Matching := { M : _root_.SimpleGraph.Subgraph (⊤ : _root_.SimpleGraph (_root_.Fin 4)) //
  _root_.SimpleGraph.Subgraph.IsPerfectMatching M ∧
    (∀ a b c d : _root_.Fin 4, a < b → b < c → c < d →
      ¬ (_root_.SimpleGraph.Subgraph.Adj M a c ∧ _root_.SimpleGraph.Subgraph.Adj M b d)) }
∀ M : Matching, ∃ arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4,
  edges arcs = _root_.SimpleGraph.Subgraph.edgeSet M.val ∧ ordered arcs := by
  intro A B edges arcLength ordered Matching M
  rcases (checked M.val).1 M.property with hA | hB
  · exact ⟨A, hA.symm, by decide⟩
  · exact ⟨B, (_root_.Set.pair_comm (_root_.Sym2.mk 1 2) (_root_.Sym2.mk 0 3)).trans hB.symm,
      by decide⟩

private theorem evaluatesBothReadings (checked : FourEndpointMarkedCrossConfigurations) :
let R := _root_.LaurentPolynomial _root_.Complex
let Fock := _root_.MvPolynomial (_root_.Fin 3 × _root_.PNat) R
let T : _root_.Int → R := _root_.LaurentPolynomial.T
let create := _root_.CreationPolynomialFockRealization.2.2.1 3
let p := fun i : _root_.Fin 3 => create (i, 1)
let h := fun i : _root_.Fin 3 => create (i, 2)
let complete := fun i : _root_.Fin 3 =>
  (_root_.PowerSeries.mk (fun n => if hn : 0 < n then create (i, ⟨n, hn⟩) else 1) :
    _root_.PowerSeries Fock)
let e := fun i : _root_.Fin 3 =>
  _root_.PowerSeries.coeff 2 (_root_.PowerSeries.invOfUnit (complete i) 1)
let A : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(0, 1), (2, 3)]
let B : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(1, 2), (0, 3)]
let edges := fun arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 =>
  ({_root_.Sym2.mk (arcs 0).1 (arcs 0).2, _root_.Sym2.mk (arcs 1).1 (arcs 1).2} :
    _root_.Set (_root_.Sym2 (_root_.Fin 4)))
let lines := fun arc : _root_.Fin 4 × _root_.Fin 4 =>
  _root_.Finset.filter (fun i : _root_.Fin 3 => arc.1.val ≤ i.val ∧ i.val < arc.2.val)
    _root_.Finset.univ
let depth := fun (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
    (r : _root_.Fin 2) (i : _root_.Fin 3) =>
  _root_.Finset.card
    (_root_.Finset.filter (fun s : _root_.Fin 2 => s < r ∧ i ∈ lines (arcs s))
      _root_.Finset.univ)
let choices := fun arcs => _root_.Finset.product (lines (arcs 0)) (lines (arcs 1))
let word := fun c : _root_.Fin 3 × _root_.Fin 3 =>
  (_root_.Min.min c.1 c.2, _root_.Max.max c.1 c.2)
let gaussianOne := fun (scale : _root_.Int) (n : _root_.Nat) =>
  _root_.Finset.sum (_root_.Finset.range n) (fun j => T (scale * _root_.Int.ofNat j))
let phi := fun (scale : _root_.Int) arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
  let first := _root_.Finset.filter
    (fun r : _root_.Fin 2 => r = 0 ∧ lines (arcs r) = {c.1}) _root_.Finset.univ
  let remaining := _root_.Finset.filter
    (fun r : _root_.Fin 2 => r ≠ 0 ∧ c.2 ∈ lines (arcs r)) _root_.Finset.univ
  gaussianOne scale (_root_.Finset.card first) * gaussianOne scale (_root_.Finset.card remaining)
let tableaux := _root_.Finset.filter
  (fun f : _root_.Fin 2 × _root_.Fin 2 => f.1 < f.2) _root_.Finset.univ
let theta := fun (scale : _root_.Int) (column : _root_.Bool) =>
  _root_.Finset.sum tableaux
    (fun f => T (scale * (if column = true ∧ f.1 < f.2 then 1 else 0)))
let mixedTheta := fun (scale : _root_.Int) =>
  (_root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Fin 1))
    (fun _ => T (scale * 0))) ^ 2
let weight := fun arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
  phi 2 arcs c * T (- _root_.Int.ofNat (depth arcs 0 c.1 + depth arcs 1 c.2))
let spreading := fun (thetaScale : _root_.Int) column arcs c =>
  theta thetaScale column * weight arcs c
let completeWord := fun c : _root_.Fin 3 × _root_.Fin 3 =>
  p (word c).1 * p (word c).2
let contribution := fun (thetaScale : _root_.Int) arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
  if c.1 = c.2 then
    spreading thetaScale false arcs c • h c.1 + spreading thetaScale true arcs c • e c.1
  else (mixedTheta thetaScale * weight arcs c) • completeWord c
let prescribed := fun (thetaScale : _root_.Int) arcs =>
  _root_.Finset.sum (choices arcs) (contribution thetaScale arcs)
let x := p 0
let y := p 1
let z := p 2
let H := h 1
let E := y ^ 2 - H
let vA := x * z
let vB := fun c : R => x * y + y * z + T (-1) • H + c • E
prescribed 1 A = vA ∧ prescribed 1 B = vB 1 ∧
  prescribed 2 A = vA ∧ prescribed 2 B = vB (T 1) := by
  have he := checked.2.2.2.1.2.2.2.2.2.1
  rcases checked.2.2.2.2 with ⟨hA₁, hB₁, hA₂, hB₂⟩
  exact ⟨hA₁, by rw [he] at hB₁; exact hB₁,
    hA₂, by rw [he] at hB₂; exact hB₂⟩

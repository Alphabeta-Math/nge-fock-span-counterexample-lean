import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Combinatorics.SimpleGraph.Matching

private abbrev R := LaurentPolynomial Complex
private abbrev Fock := MvPolynomial (Fin 3 × PNat) R
private noncomputable abbrev create := CreationPolynomialFockRealization.2.2.1 3
private abbrev Arcs := Fin 2 → Fin 4 × Fin 4
private noncomputable abbrev XZ : Fock := create (0, 1) * create (2, 1)

private noncomputable def oldVector : Fock :=
  let T : _root_.Int → R := _root_.LaurentPolynomial.T
  let p := fun i : _root_.Fin 3 => create (i, 1)
  let h := fun i : _root_.Fin 3 => create (i, 2)
  let completeSeries := fun i : _root_.Fin 3 =>
    (_root_.PowerSeries.mk (fun n => if hn : 0 < n then create (i, ⟨n, hn⟩) else 1) :
      _root_.PowerSeries Fock)
  let e := fun i : _root_.Fin 3 =>
    _root_.PowerSeries.coeff 2 (_root_.PowerSeries.invOfUnit (completeSeries i) 1)
  let A : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(0, 1), (2, 3)]
  let lines := fun arc : _root_.Fin 4 × _root_.Fin 4 =>
    _root_.Finset.filter (fun i : _root_.Fin 3 => arc.1.val ≤ i.val ∧ i.val < arc.2.val) _root_.Finset.univ
  let depth := fun (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) (r : _root_.Fin 2) (i : _root_.Fin 3) =>
    _root_.Finset.card (_root_.Finset.filter (fun s : _root_.Fin 2 => s < r ∧ i ∈ lines (arcs s)) _root_.Finset.univ)
  let choices := fun arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 =>
    _root_.Finset.product (lines (arcs 0)) (lines (arcs 1))
  let word := fun c : _root_.Fin 3 × _root_.Fin 3 => (_root_.Min.min c.1 c.2, _root_.Max.max c.1 c.2)
  let gaussianOne := fun (scale : _root_.Int) (n : _root_.Nat) =>
    _root_.Finset.sum (_root_.Finset.range n) (fun j => T (scale * _root_.Int.ofNat j))
  let phi := fun (scale : _root_.Int) arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
    let first := _root_.Finset.filter
      (fun r : _root_.Fin 2 => r = 0 ∧ lines (arcs r) = {c.1}) _root_.Finset.univ
    let remaining := _root_.Finset.filter
      (fun r : _root_.Fin 2 => r ≠ 0 ∧ c.2 ∈ lines (arcs r)) _root_.Finset.univ
    gaussianOne scale (_root_.Finset.card first) * gaussianOne scale (_root_.Finset.card remaining)
  let tableaux := _root_.Finset.filter (fun f : _root_.Fin 2 × _root_.Fin 2 => f.1 < f.2) _root_.Finset.univ
  let theta := fun (scale : _root_.Int) (column : _root_.Bool) =>
    _root_.Finset.sum tableaux
      (fun f => T (scale * (if column = true ∧ f.1 < f.2 then 1 else 0)))
  let weight := fun arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
    phi 2 arcs c * T (- _root_.Int.ofNat (depth arcs 0 c.1 + depth arcs 1 c.2))
  let completeWord := fun c : _root_.Fin 3 × _root_.Fin 3 => p (word c).1 * p (word c).2
  let oldContribution := fun arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
    if c.1 = c.2 then
      (weight arcs c * theta 2 false) • h c.1 + (weight arcs c * theta 2 true) • e c.1
    else weight arcs c • completeWord c
  let oldPrescribed := fun arcs => _root_.Finset.sum (choices arcs) (oldContribution arcs)
  oldPrescribed A

private noncomputable def actualVector : Int → Fock :=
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
  fun s => prescribed s A

private def ActualMatchingSignature : Prop :=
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
  let arcLength := fun arc : _root_.Fin 4 × _root_.Fin 4 => arc.2.val - arc.1.val
  let ordered := fun arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 =>
    (arcs 0).1 < (arcs 0).2 ∧ (arcs 1).1 < (arcs 1).2 ∧
    (arcLength (arcs 0) < arcLength (arcs 1) ∨
      (arcLength (arcs 0) = arcLength (arcs 1) ∧ (arcs 0).1 < (arcs 1).1))
  let Matching := { M : _root_.SimpleGraph.Subgraph (⊤ : _root_.SimpleGraph (_root_.Fin 4)) //
    _root_.SimpleGraph.Subgraph.IsPerfectMatching M ∧
      (∀ a b c d : _root_.Fin 4, a < b → b < c → c < d →
        ¬ (_root_.SimpleGraph.Subgraph.Adj M a c ∧ _root_.SimpleGraph.Subgraph.Adj M b d)) }
  let W₂ := fun thetaScale : _root_.Int =>
    _root_.Submodule.span R
      {v : Fock | ∃ (M : Matching) (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4),
        edges arcs = _root_.SimpleGraph.Subgraph.edgeSet M.val ∧ ordered arcs ∧
          v = prescribed thetaScale arcs}
  let x := p 0
  let y := p 1
  let z := p 2
  let H := h 1
  let E := y ^ 2 - H
  let vA := x * z
  let vB := fun c : R => x * y + y * z + T (-1) • H + c • E
  let degreeTwo := _root_.CreationPolynomialFockRealization.2.2.2.2.2.1 3 2
  let realizes := fun (thetaScale : _root_.Int) (c : R) =>
    prescribed thetaScale A = vA ∧ prescribed thetaScale B = vB c ∧
    W₂ thetaScale =
      _root_.Submodule.span R ({vA} : _root_.Set Fock) ⊔
        _root_.Submodule.span R ({vB c} : _root_.Set Fock) ∧
    W₂ thetaScale ≤ degreeTwo
  realizes 1 1 ∧ realizes 2 (T 1)

private theorem trivialMixedTheta (scale : Int) :
    (Finset.sum (Finset.univ : Finset (Fin 1))
      (fun _ => (LaurentPolynomial.T (R := Complex) (scale * 0)))) ^ 2 = 1 := by
  simp

open scoped BigOperators in
private theorem same_weighted_sum
    (cs : Finset (Fin 3 × Fin 3)) (weight : (Fin 3 × Fin 3) → R)
    (theta : Bool → R) (h e : Fin 3 → Fock) (word : (Fin 3 × Fin 3) → Fock)
    (factor : R) (hf : factor = 1) :
    (∑ c ∈ cs, if c.1 = c.2 then
      (weight c * theta false) • h c.1 + (weight c * theta true) • e c.1
      else weight c • word c) =
    (∑ c ∈ cs, if c.1 = c.2 then
      (theta false * weight c) • h c.1 + (theta true * weight c) • e c.1
      else (factor * weight c) • word c) := by
  apply Finset.sum_congr rfl
  intro c hc
  rw [hf, one_mul, mul_comm (weight c) (theta false), mul_comm (weight c) (theta true)]

private theorem old_eq_worked : oldVector = actualVector 2 := by
  let T : _root_.Int → R := _root_.LaurentPolynomial.T
  let p := fun i : _root_.Fin 3 => create (i, 1)
  let h := fun i : _root_.Fin 3 => create (i, 2)
  let completeSeries := fun i : _root_.Fin 3 =>
    (_root_.PowerSeries.mk (fun n => if hn : 0 < n then create (i, ⟨n, hn⟩) else 1) :
      _root_.PowerSeries Fock)
  let e := fun i : _root_.Fin 3 =>
    _root_.PowerSeries.coeff 2 (_root_.PowerSeries.invOfUnit (completeSeries i) 1)
  let A : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(0, 1), (2, 3)]
  let lines := fun arc : _root_.Fin 4 × _root_.Fin 4 =>
    _root_.Finset.filter (fun i : _root_.Fin 3 => arc.1.val ≤ i.val ∧ i.val < arc.2.val) _root_.Finset.univ
  let depth := fun (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) (r : _root_.Fin 2) (i : _root_.Fin 3) =>
    _root_.Finset.card (_root_.Finset.filter (fun s : _root_.Fin 2 => s < r ∧ i ∈ lines (arcs s)) _root_.Finset.univ)
  let choices := fun arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 =>
    _root_.Finset.product (lines (arcs 0)) (lines (arcs 1))
  let word := fun c : _root_.Fin 3 × _root_.Fin 3 => (_root_.Min.min c.1 c.2, _root_.Max.max c.1 c.2)
  let gaussianOne := fun (scale : _root_.Int) (n : _root_.Nat) =>
    _root_.Finset.sum (_root_.Finset.range n) (fun j => T (scale * _root_.Int.ofNat j))
  let phi := fun (scale : _root_.Int) (arcs : Arcs) (c : _root_.Fin 3 × _root_.Fin 3) =>
    let first := _root_.Finset.filter
      (fun r : _root_.Fin 2 => r = 0 ∧ lines (arcs r) = {c.1}) _root_.Finset.univ
    let remaining := _root_.Finset.filter
      (fun r : _root_.Fin 2 => r ≠ 0 ∧ c.2 ∈ lines (arcs r)) _root_.Finset.univ
    gaussianOne scale (_root_.Finset.card first) * gaussianOne scale (_root_.Finset.card remaining)
  let tableaux := _root_.Finset.filter (fun f : _root_.Fin 2 × _root_.Fin 2 => f.1 < f.2) _root_.Finset.univ
  let theta := fun (scale : _root_.Int) (column : _root_.Bool) =>
    _root_.Finset.sum tableaux
      (fun f => T (scale * (if column = true ∧ f.1 < f.2 then 1 else 0)))
  let weight := fun (arcs : Arcs) (c : _root_.Fin 3 × _root_.Fin 3) =>
    phi 2 arcs c * T (- _root_.Int.ofNat (depth arcs 0 c.1 + depth arcs 1 c.2))
  let completeWord := fun c : _root_.Fin 3 × _root_.Fin 3 => p (word c).1 * p (word c).2
  let mixedTheta := fun (scale : _root_.Int) =>
    (_root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Fin 1))
      (fun _ => T (scale * 0))) ^ 2
  exact same_weighted_sum (choices A) (weight A) (theta 2) h e completeWord
    (mixedTheta 2) (trivialMixedTheta 2)

private theorem same_input_in_both_modes (h : ActualMatchingSignature) :
    oldVector = actualVector 1 ∧ oldVector = actualVector 2 ∧ oldVector = XZ := by
  change (actualVector 1 = XZ ∧ _) ∧ (actualVector 2 = XZ ∧ _) at h
  exact ⟨old_eq_worked.trans (h.2.1.trans h.1.1.symm),
    old_eq_worked, old_eq_worked.trans h.2.1⟩

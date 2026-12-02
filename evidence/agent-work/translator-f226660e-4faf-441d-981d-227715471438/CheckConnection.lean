import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.PowerSeries.Inverse

def InheritedActionNecessaryCondition : Prop :=
  by
    classical
    exact
      let R := _root_.LaurentPolynomial _root_.Complex
      let Node := fun n : _root_.PNat => _root_.Fin (2 * n.val - 1)
      let Point := fun n : _root_.PNat => _root_.Fin (2 * n.val)
      let FockAt := fun n : _root_.PNat => _root_.MvPolynomial (Node n × _root_.PNat) R
      let degree := fun n : _root_.PNat =>
        _root_.CreationPolynomialFockRealization.2.2.2.2.2.1 (2 * n.val - 1) n.val
      let createAt := fun n : _root_.PNat => _root_.CreationPolynomialFockRealization.2.2.1 (2 * n.val - 1)
      let tPower := _root_.CreationPolynomialFockRealization.1
      let MatchingAt := fun n : _root_.PNat =>
        { M : _root_.SimpleGraph.Subgraph (⊤ : _root_.SimpleGraph (Point n)) //
          _root_.SimpleGraph.Subgraph.IsPerfectMatching M ∧
            (∀ a b c d : Point n, a < b → b < c → c < d →
              ¬ (_root_.SimpleGraph.Subgraph.Adj M a c ∧ _root_.SimpleGraph.Subgraph.Adj M b d)) }
      let adjacent := fun (n : _root_.PNat) (i j : Node n) =>
        i.val + 1 = j.val ∨ j.val + 1 = i.val
      let completeAt := fun (n : _root_.PNat) (i : Node n) (k : _root_.Int) =>
        if h : 0 < k.toNat then createAt n (i, ⟨k.toNat, h⟩)
        else if k = 0 then (1 : FockAt n) else 0
      let qAt := fun (n : _root_.PNat) (i : Node n) (k : _root_.Int) =>
        if k < 0 then (0 : _root_.Module.End R (FockAt n)) else
          let shift := fun a : Node n × _root_.PNat =>
            _root_.Finset.sum (_root_.Finset.range (a.2.val + 1)) fun s =>
              let c : R :=
                if i = a.1 then
                  _root_.Finset.sum (_root_.Finset.range (s + 1)) fun j => tPower (2 * (j : _root_.Int) - s)
                else if s = 0 ∨ (adjacent n i a.1 ∧ s = 1) then 1 else 0
              _root_.Polynomial.monomial s (c • completeAt n a.1 ((a.2.val : _root_.Int) - s))
          _root_.LinearMap.comp
            (_root_.LinearMap.restrictScalars R (_root_.Polynomial.lcoeff (R := FockAt n) k.toNat))
            (_root_.AlgHom.toLinearMap (_root_.MvPolynomial.aeval shift))
      let schur := fun (n : _root_.PNat) (h : _root_.Int → _root_.Module.End R (FockAt n)) (shape : _root_.YoungDiagram) =>
        let rows := _root_.Fin shape.rowLens.length
        _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Equiv.Perm rows)) fun σ =>
          ((_root_.Equiv.Perm.sign σ : _root_.Intˣ) : _root_.Int) •
            _root_.List.prod (_root_.List.ofFn (fun r : rows => h ((shape.rowLen r : _root_.Int) - r.val + (σ r).val)))
      let pSchur := fun (n : _root_.PNat) (i : Node n) (shape : _root_.YoungDiagram) =>
        schur n (fun k => _root_.LinearMap.mulLeft R (completeAt n i k)) shape (1 : FockAt n)
      let durfee := fun (shape : _root_.YoungDiagram) =>
        _root_.Finset.sup shape.cells (fun b => if b.1 = b.2 then b.1 + 1 else 0)
      let statistic := fun (shape : _root_.YoungDiagram) =>
        let d := durfee shape
        (_root_.Finset.card (_root_.Finset.filter (fun b => b.1 < d ∧ d ≤ b.2) shape.cells) : _root_.Int) -
        _root_.Finset.card (_root_.Finset.filter (fun b => d ≤ b.1 ∧ b.2 < d) shape.cells) + d
      let sigmaAt := fun (n : _root_.PNat) (i : Node n) =>
        _root_.Finset.sum (_root_.Finset.range (n.val + 1)) fun k =>
          _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Nat.Partition k)) fun p =>
            let shape := _root_.YoungDiagram.ofPartition p
            let d := statistic shape
            let c : R := (if _root_.Even d then 1 else -1) * tPower (-d)
            c • _root_.LinearMap.comp (_root_.LinearMap.mulLeft R (pSchur n i shape))
              (schur n (qAt n i) (_root_.YoungDiagram.transpose shape))
      let I := _root_.Fin 3 × _root_.PNat
      let Fock := _root_.MvPolynomial I R
      let T : _root_.Int → R := _root_.LaurentPolynomial.T
      let create : I → Fock := _root_.CreationPolynomialFockRealization.2.2.1 3
      let middle : _root_.Fin 3 := 1
      let complete (j : _root_.Fin 3) (m : _root_.Nat) : Fock :=
        if h : 0 < m then create (j, ⟨m, h⟩) else 1
      let p (i : _root_.Fin 3) := create (i, 1)
      let h (i : _root_.Fin 3) := create (i, 2)
      let e (i : _root_.Fin 3) :=
        _root_.PowerSeries.coeff 2
          (_root_.PowerSeries.invOfUnit (_root_.PowerSeries.mk (complete i)) 1)
      let edges (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
        ({_root_.Sym2.mk (arcs 0).1 (arcs 0).2, _root_.Sym2.mk (arcs 1).1 (arcs 1).2} :
          _root_.Set (_root_.Sym2 (_root_.Fin 4)))
      let lines (arc : _root_.Fin 4 × _root_.Fin 4) :=
        _root_.Finset.filter (fun i : _root_.Fin 3 => arc.1.val ≤ i.val ∧ i.val < arc.2.val)
          _root_.Finset.univ
      let depth (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
          (r : _root_.Fin 2) (i : _root_.Fin 3) :=
        _root_.Finset.card
          (_root_.Finset.filter (fun s : _root_.Fin 2 => s < r ∧ i ∈ lines (arcs s))
            _root_.Finset.univ)
      let choices (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
        _root_.Finset.product (lines (arcs 0)) (lines (arcs 1))
      let word (c : _root_.Fin 3 × _root_.Fin 3) :=
        (_root_.Min.min c.1 c.2, _root_.Max.max c.1 c.2)
      let gaussianOne (scale : _root_.Int) (n : _root_.Nat) :=
        _root_.Finset.sum (_root_.Finset.range n) (fun j => T (scale * _root_.Int.ofNat j))
      let phi (scale : _root_.Int) (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
          (c : _root_.Fin 3 × _root_.Fin 3) :=
        let first := _root_.Finset.filter
          (fun r : _root_.Fin 2 => r = 0 ∧ lines (arcs r) = {c.1}) _root_.Finset.univ
        let remaining := _root_.Finset.filter
          (fun r : _root_.Fin 2 => r ≠ 0 ∧ c.2 ∈ lines (arcs r)) _root_.Finset.univ
        gaussianOne scale (_root_.Finset.card first) * gaussianOne scale (_root_.Finset.card remaining)
      let tableaux :=
        _root_.Finset.filter (fun f : _root_.Fin 2 × _root_.Fin 2 => f.1 < f.2) _root_.Finset.univ
      let theta (scale : _root_.Int) (column : _root_.Bool) :=
        _root_.Finset.sum tableaux
          (fun f => T (scale * (if column = true ∧ f.1 < f.2 then 1 else 0)))
      let spreadingParameterExponent : _root_.Int := 2
      let weight (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
          (c : _root_.Fin 3 × _root_.Fin 3) :=
        phi spreadingParameterExponent arcs c * T (- _root_.Int.ofNat (depth arcs 0 c.1 + depth arcs 1 c.2))
      let completeWord (c : _root_.Fin 3 × _root_.Fin 3) := p (word c).1 * p (word c).2
      let contribution (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
          (c : _root_.Fin 3 × _root_.Fin 3) :=
        if c.1 = c.2 then
          (weight arcs c * theta spreadingParameterExponent false) • h c.1 + (weight arcs c * theta spreadingParameterExponent true) • e c.1
        else weight arcs c • completeWord c
      let prescribed (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
        _root_.Finset.sum (choices arcs) (contribution arcs)
      let arcLength (arc : _root_.Fin 4 × _root_.Fin 4) := arc.2.val - arc.1.val
      let ordered (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
        (arcs 0).1 < (arcs 0).2 ∧ (arcs 1).1 < (arcs 1).2 ∧
        (arcLength (arcs 0) < arcLength (arcs 1) ∨
          (arcLength (arcs 0) = arcLength (arcs 1) ∧ (arcs 0).1 < (arcs 1).1))
      let Matching := { M : _root_.SimpleGraph.Subgraph (⊤ : _root_.SimpleGraph (_root_.Fin 4)) //
        _root_.SimpleGraph.Subgraph.IsPerfectMatching M ∧
        (∀ a b c d : _root_.Fin 4, a < b → b < c → c < d →
          ¬ (_root_.SimpleGraph.Subgraph.Adj M a c ∧ _root_.SimpleGraph.Subgraph.Adj M b d)) }
      let W₂ : _root_.Submodule R Fock := _root_.Submodule.span R
        {v | ∃ (M : Matching) (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4),
          edges arcs = _root_.SimpleGraph.Subgraph.edgeSet M.val ∧ ordered arcs ∧ v = prescribed arcs}
      let End := Fock →ₗ[R] Fock
      let shift (j : _root_.Fin 3) (k : _root_.Nat) : R :=
        if j = middle then
          _root_.Finset.sum (_root_.Finset.range (k + 1))
            (fun b => tPower (2 * (b : _root_.Int) - (k : _root_.Int)))
        else if k ≤ 1 then 1 else 0
      let substitute (a : I) : _root_.Polynomial Fock :=
        _root_.Finset.sum (_root_.Finset.range (a.2.val + 1)) (fun k =>
          _root_.Polynomial.C (shift a.1 k • complete a.1 (a.2.val - k)) * _root_.Polynomial.X ^ k)
      let q (k : _root_.Nat) : End :=
        _root_.LinearMap.comp (_root_.LinearMap.restrictScalars R (_root_.Polynomial.lcoeff Fock k))
          (_root_.AlgHom.toLinearMap (_root_.MvPolynomial.aeval substitute))
      let qAlt : End := _root_.LinearMap.comp (q 1) (q 1) - q 2
      let y := p middle
      let H := h middle
      let rows : _root_.Fin 4 → _root_.List _root_.Nat := ![[], [1], [2], [1, 1]]
      let d (s : _root_.Fin 4) : _root_.Int :=
        let parts := rows s
        let r := _root_.List.length
          (_root_.List.filter (fun row => _root_.Decidable.decide (row.2 < row.1))
            (_root_.List.zipIdx parts))
        let horizontal := _root_.List.sum (_root_.List.map (fun n => n - r) (_root_.List.take r parts))
        let vertical := _root_.List.sum (_root_.List.drop r parts)
        (horizontal : _root_.Int) - (vertical : _root_.Int) + (r : _root_.Int)
      let transpose : _root_.Equiv.Perm (_root_.Fin 4) := _root_.Equiv.swap 2 3
      let pSchur : _root_.Fin 4 → Fock := ![1, y, H, y ^ 2 - H]
      let qSchur : _root_.Fin 4 → End := ![_root_.LinearMap.id, q 1, q 2, qAlt]
      let sigma₂₂ : End :=
        _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Fin 4)) (fun s =>
          (((-1 : R) ^ (_root_.Int.natAbs (d s))) * tPower (-d s)) •
            _root_.LinearMap.comp (_root_.LinearMap.mulLeft R (pSchur s)) (qSchur (transpose s)))
      let compatible {M : Type} [_root_.AddCommGroup M] [_root_.Module R M]
          (W : _root_.Submodule R M) (op : _root_.Module.End R M) : Prop :=
        ∃ lift : _root_.Module.End R W, ∀ w : W, (lift w : M) = op (w : M)
      let preserves {M : Type} [_root_.AddCommGroup M] [_root_.Module R M]
          (W : _root_.Submodule R M) (op : _root_.Module.End R M) : Prop :=
        _root_.Submodule.map op W ≤ W
      (∀ (v : (n : _root_.PNat) → MatchingAt n → degree n),
        let W := fun n : _root_.PNat =>
          _root_.Submodule.span R (_root_.Set.range (fun c : MatchingAt n => (v n c).val))
        (∀ (n : _root_.PNat) (i : Node n), compatible (W n) (sigmaAt n i)) →
          ∀ (n : _root_.PNat) (i : Node n), preserves (W n) (sigmaAt n i)) ∧
      (compatible W₂ sigma₂₂ → preserves W₂ sigma₂₂)

#print axioms InheritedActionNecessaryCondition

def RegisteredCertificateFiniteImplication : Prop :=
  let R := _root_.LaurentPolynomial _root_.Complex
  let I := _root_.Fin 3 × _root_.PNat
  let Fock := _root_.MvPolynomial I R
  let T : _root_.Int → R := _root_.LaurentPolynomial.T
  let tPower := _root_.CreationPolynomialFockRealization.1
  let create : I → Fock := _root_.CreationPolynomialFockRealization.2.2.1 3
  let middle : _root_.Fin 3 := 1
  let complete (j : _root_.Fin 3) (m : _root_.Nat) : Fock :=
    if h : 0 < m then create (j, ⟨m, h⟩) else 1
  let p (i : _root_.Fin 3) := create (i, 1)
  let h (i : _root_.Fin 3) := create (i, 2)
  let e (i : _root_.Fin 3) :=
    _root_.PowerSeries.coeff 2
      (_root_.PowerSeries.invOfUnit (_root_.PowerSeries.mk (complete i)) 1)
  let A : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(0, 1), (2, 3)]
  let B : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(1, 2), (0, 3)]
  let edges (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
    ({_root_.Sym2.mk (arcs 0).1 (arcs 0).2, _root_.Sym2.mk (arcs 1).1 (arcs 1).2} :
      _root_.Set (_root_.Sym2 (_root_.Fin 4)))
  let lines (arc : _root_.Fin 4 × _root_.Fin 4) :=
    _root_.Finset.filter (fun i : _root_.Fin 3 => arc.1.val ≤ i.val ∧ i.val < arc.2.val)
      _root_.Finset.univ
  let depth (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
      (r : _root_.Fin 2) (i : _root_.Fin 3) :=
    _root_.Finset.card
      (_root_.Finset.filter (fun s : _root_.Fin 2 => s < r ∧ i ∈ lines (arcs s))
        _root_.Finset.univ)
  let choices (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
    _root_.Finset.product (lines (arcs 0)) (lines (arcs 1))
  let word (c : _root_.Fin 3 × _root_.Fin 3) :=
    (_root_.Min.min c.1 c.2, _root_.Max.max c.1 c.2)
  let gaussianOne (scale : _root_.Int) (n : _root_.Nat) :=
    _root_.Finset.sum (_root_.Finset.range n) (fun j => T (scale * _root_.Int.ofNat j))
  let phi (scale : _root_.Int) (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
      (c : _root_.Fin 3 × _root_.Fin 3) :=
    let first := _root_.Finset.filter
      (fun r : _root_.Fin 2 => r = 0 ∧ lines (arcs r) = {c.1}) _root_.Finset.univ
    let remaining := _root_.Finset.filter
      (fun r : _root_.Fin 2 => r ≠ 0 ∧ c.2 ∈ lines (arcs r)) _root_.Finset.univ
    gaussianOne scale (_root_.Finset.card first) * gaussianOne scale (_root_.Finset.card remaining)
  let tableaux :=
    _root_.Finset.filter (fun f : _root_.Fin 2 × _root_.Fin 2 => f.1 < f.2) _root_.Finset.univ
  let theta (scale : _root_.Int) (column : _root_.Bool) :=
    _root_.Finset.sum tableaux
      (fun f => T (scale * (if column = true ∧ f.1 < f.2 then 1 else 0)))
  let weight (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
      (c : _root_.Fin 3 × _root_.Fin 3) :=
    phi 2 arcs c * T (- _root_.Int.ofNat (depth arcs 0 c.1 + depth arcs 1 c.2))
  let completeWord (c : _root_.Fin 3 × _root_.Fin 3) := p (word c).1 * p (word c).2
  let contribution (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
      (c : _root_.Fin 3 × _root_.Fin 3) :=
    if c.1 = c.2 then
      (weight arcs c * theta 2 false) • h c.1 + (weight arcs c * theta 2 true) • e c.1
    else weight arcs c • completeWord c
  let prescribed (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
    _root_.Finset.sum (choices arcs) (contribution arcs)
  let arcLength (arc : _root_.Fin 4 × _root_.Fin 4) := arc.2.val - arc.1.val
  let ordered (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
    (arcs 0).1 < (arcs 0).2 ∧ (arcs 1).1 < (arcs 1).2 ∧
    (arcLength (arcs 0) < arcLength (arcs 1) ∨
      (arcLength (arcs 0) = arcLength (arcs 1) ∧ (arcs 0).1 < (arcs 1).1))
  let Matching := { M : _root_.SimpleGraph.Subgraph (⊤ : _root_.SimpleGraph (_root_.Fin 4)) //
    _root_.SimpleGraph.Subgraph.IsPerfectMatching M ∧
    (∀ a b c d : _root_.Fin 4, a < b → b < c → c < d →
      ¬ (_root_.SimpleGraph.Subgraph.Adj M a c ∧ _root_.SimpleGraph.Subgraph.Adj M b d)) }
  let W₂ : _root_.Submodule R Fock := _root_.Submodule.span R
    {v | ∃ (M : Matching) (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4),
      edges arcs = _root_.SimpleGraph.Subgraph.edgeSet M.val ∧ ordered arcs ∧ v = prescribed arcs}
  let vA := prescribed A
  let vB := prescribed B
  let End := Fock →ₗ[R] Fock
  let shift (j : _root_.Fin 3) (k : _root_.Nat) : R :=
    if j = middle then
      _root_.Finset.sum (_root_.Finset.range (k + 1))
        (fun b => tPower (2 * (b : _root_.Int) - (k : _root_.Int)))
    else if k ≤ 1 then 1 else 0
  let substitute (a : I) : _root_.Polynomial Fock :=
    _root_.Finset.sum (_root_.Finset.range (a.2.val + 1)) (fun k =>
      _root_.Polynomial.C (shift a.1 k • complete a.1 (a.2.val - k)) * _root_.Polynomial.X ^ k)
  let q (k : _root_.Nat) : End :=
    _root_.LinearMap.comp (_root_.LinearMap.restrictScalars R (_root_.Polynomial.lcoeff Fock k))
      (_root_.AlgHom.toLinearMap (_root_.MvPolynomial.aeval substitute))
  let qAlt : End := _root_.LinearMap.comp (q 1) (q 1) - q 2
  let y := p middle
  let H := h middle
  let rows : _root_.Fin 4 → _root_.List _root_.Nat := ![[], [1], [2], [1, 1]]
  let d (s : _root_.Fin 4) : _root_.Int :=
    let parts := rows s
    let r := _root_.List.length
      (_root_.List.filter (fun row => _root_.Decidable.decide (row.2 < row.1))
        (_root_.List.zipIdx parts))
    let horizontal := _root_.List.sum (_root_.List.map (fun n => n - r) (_root_.List.take r parts))
    let vertical := _root_.List.sum (_root_.List.drop r parts)
    (horizontal : _root_.Int) - (vertical : _root_.Int) + (r : _root_.Int)
  let transpose : _root_.Equiv.Perm (_root_.Fin 4) := _root_.Equiv.swap 2 3
  let pSchur : _root_.Fin 4 → Fock := ![1, y, H, y ^ 2 - H]
  let qSchur : _root_.Fin 4 → End := ![_root_.LinearMap.id, q 1, q 2, qAlt]
  let sigma : End :=
    _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Fin 4)) (fun s =>
      (((-1 : R) ^ (_root_.Int.natAbs (d s))) * tPower (-d s)) •
        _root_.LinearMap.comp (_root_.LinearMap.mulLeft R (pSchur s)) (qSchur (transpose s)))
  (∃ lift : _root_.Module.End R W₂, ∀ w : W₂, (lift w : Fock) = sigma (w : Fock)) →
    _root_.Submodule.map sigma W₂ ≤ W₂

example (h : InheritedActionNecessaryCondition) : RegisteredCertificateFiniteImplication := h.2

noncomputable def ActualSpan :
  let R := _root_.LaurentPolynomial _root_.Complex
  let Fock := _root_.MvPolynomial (_root_.Fin 3 × _root_.PNat) R
  Submodule R Fock :=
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
  W₂

noncomputable def CertificateSpan :
  let R := _root_.LaurentPolynomial _root_.Complex
  let Fock := _root_.MvPolynomial (_root_.Fin 3 × _root_.PNat) R
  Submodule R Fock :=
  let R := _root_.LaurentPolynomial _root_.Complex
  let I := _root_.Fin 3 × _root_.PNat
  let Fock := _root_.MvPolynomial I R
  let T : _root_.Int → R := _root_.LaurentPolynomial.T
  let tPower := _root_.CreationPolynomialFockRealization.1
  let create : I → Fock := _root_.CreationPolynomialFockRealization.2.2.1 3
  let middle : _root_.Fin 3 := 1
  let complete (j : _root_.Fin 3) (m : _root_.Nat) : Fock :=
    if h : 0 < m then create (j, ⟨m, h⟩) else 1
  let p (i : _root_.Fin 3) := create (i, 1)
  let h (i : _root_.Fin 3) := create (i, 2)
  let e (i : _root_.Fin 3) :=
    _root_.PowerSeries.coeff 2
      (_root_.PowerSeries.invOfUnit (_root_.PowerSeries.mk (complete i)) 1)
  let A : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(0, 1), (2, 3)]
  let B : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(1, 2), (0, 3)]
  let edges (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
    ({_root_.Sym2.mk (arcs 0).1 (arcs 0).2, _root_.Sym2.mk (arcs 1).1 (arcs 1).2} :
      _root_.Set (_root_.Sym2 (_root_.Fin 4)))
  let lines (arc : _root_.Fin 4 × _root_.Fin 4) :=
    _root_.Finset.filter (fun i : _root_.Fin 3 => arc.1.val ≤ i.val ∧ i.val < arc.2.val)
      _root_.Finset.univ
  let depth (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
      (r : _root_.Fin 2) (i : _root_.Fin 3) :=
    _root_.Finset.card
      (_root_.Finset.filter (fun s : _root_.Fin 2 => s < r ∧ i ∈ lines (arcs s))
        _root_.Finset.univ)
  let choices (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
    _root_.Finset.product (lines (arcs 0)) (lines (arcs 1))
  let word (c : _root_.Fin 3 × _root_.Fin 3) :=
    (_root_.Min.min c.1 c.2, _root_.Max.max c.1 c.2)
  let gaussianOne (scale : _root_.Int) (n : _root_.Nat) :=
    _root_.Finset.sum (_root_.Finset.range n) (fun j => T (scale * _root_.Int.ofNat j))
  let phi (scale : _root_.Int) (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
      (c : _root_.Fin 3 × _root_.Fin 3) :=
    let first := _root_.Finset.filter
      (fun r : _root_.Fin 2 => r = 0 ∧ lines (arcs r) = {c.1}) _root_.Finset.univ
    let remaining := _root_.Finset.filter
      (fun r : _root_.Fin 2 => r ≠ 0 ∧ c.2 ∈ lines (arcs r)) _root_.Finset.univ
    gaussianOne scale (_root_.Finset.card first) * gaussianOne scale (_root_.Finset.card remaining)
  let tableaux :=
    _root_.Finset.filter (fun f : _root_.Fin 2 × _root_.Fin 2 => f.1 < f.2) _root_.Finset.univ
  let theta (scale : _root_.Int) (column : _root_.Bool) :=
    _root_.Finset.sum tableaux
      (fun f => T (scale * (if column = true ∧ f.1 < f.2 then 1 else 0)))
  let weight (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
      (c : _root_.Fin 3 × _root_.Fin 3) :=
    phi 2 arcs c * T (- _root_.Int.ofNat (depth arcs 0 c.1 + depth arcs 1 c.2))
  let completeWord (c : _root_.Fin 3 × _root_.Fin 3) := p (word c).1 * p (word c).2
  let contribution (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
      (c : _root_.Fin 3 × _root_.Fin 3) :=
    if c.1 = c.2 then
      (weight arcs c * theta 2 false) • h c.1 + (weight arcs c * theta 2 true) • e c.1
    else weight arcs c • completeWord c
  let prescribed (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
    _root_.Finset.sum (choices arcs) (contribution arcs)
  let arcLength (arc : _root_.Fin 4 × _root_.Fin 4) := arc.2.val - arc.1.val
  let ordered (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
    (arcs 0).1 < (arcs 0).2 ∧ (arcs 1).1 < (arcs 1).2 ∧
    (arcLength (arcs 0) < arcLength (arcs 1) ∨
      (arcLength (arcs 0) = arcLength (arcs 1) ∧ (arcs 0).1 < (arcs 1).1))
  let Matching := { M : _root_.SimpleGraph.Subgraph (⊤ : _root_.SimpleGraph (_root_.Fin 4)) //
    _root_.SimpleGraph.Subgraph.IsPerfectMatching M ∧
    (∀ a b c d : _root_.Fin 4, a < b → b < c → c < d →
      ¬ (_root_.SimpleGraph.Subgraph.Adj M a c ∧ _root_.SimpleGraph.Subgraph.Adj M b d)) }
  let W₂ : _root_.Submodule R Fock := _root_.Submodule.span R
    {v | ∃ (M : Matching) (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4),
      edges arcs = _root_.SimpleGraph.Subgraph.edgeSet M.val ∧ ordered arcs ∧ v = prescribed arcs}
  let vA := prescribed A
  let vB := prescribed B
  W₂

noncomputable def SourceOperator :
  let R := _root_.LaurentPolynomial _root_.Complex
  let Fock := _root_.MvPolynomial (_root_.Fin 3 × _root_.PNat) R
  Module.End R Fock :=
  let R := LaurentPolynomial Complex
  let I := Fin 3 × PNat
  let Fock := MvPolynomial I R
  let End := Fock →ₗ[R] Fock
  let tPower := CreationPolynomialFockRealization.1
  let create : I → Fock := CreationPolynomialFockRealization.2.2.1 3
  let degreeTwo := CreationPolynomialFockRealization.2.2.2.2.2.1 3 2
  let middle : Fin 3 := 1
  let complete (j : Fin 3) (m : Nat) : Fock :=
    if h : 0 < m then create (j, ⟨m, h⟩) else 1
  let shift (j : Fin 3) (k : Nat) : R :=
    if j = middle then
      Finset.sum (Finset.range (k + 1)) (fun b => tPower (2 * (b : Int) - (k : Int)))
    else if k ≤ 1 then 1 else 0
  let substitute (a : I) : Polynomial Fock :=
    Finset.sum (Finset.range (a.2.val + 1)) (fun k =>
      Polynomial.C (shift a.1 k • complete a.1 (a.2.val - k)) * Polynomial.X ^ k)
  let q (k : Nat) : End :=
    ((Polynomial.lcoeff Fock k).restrictScalars R).comp (MvPolynomial.aeval substitute).toLinearMap
  let qAlt : End := (q 1).comp (q 1) - q 2
  let y := create (middle, 1)
  let H := create (middle, 2)
  let E := PowerSeries.coeff 2 (PowerSeries.invOfUnit (PowerSeries.mk (complete middle)) 1)
  let rows : Fin 4 → List Nat := ![[], [1], [2], [1, 1]]
  let d (s : Fin 4) : Int :=
    let parts := rows s
    let r := (parts.zipIdx.filter (fun row => decide (row.2 < row.1))).length
    let horizontal := ((parts.take r).map (fun n => n - r)).sum
    let vertical := (parts.drop r).sum
    (horizontal : Int) - (vertical : Int) + (r : Int)
  let transpose : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let pSchur : Fin 4 → Fock := ![1, y, H, y ^ 2 - H]
  let qSchur : Fin 4 → End := ![LinearMap.id, q 1, q 2, qAlt]
  let sigma : End :=
    Finset.sum (Finset.univ : Finset (Fin 4)) (fun s =>
      (((-1 : R) ^ (Int.natAbs (d s))) * tPower (-d s)) •
        (LinearMap.mulLeft R (pSchur s)).comp (qSchur (transpose s)))
  sigma

noncomputable def CertificateOperator :
  let R := _root_.LaurentPolynomial _root_.Complex
  let Fock := _root_.MvPolynomial (_root_.Fin 3 × _root_.PNat) R
  Module.End R Fock :=
  let R := _root_.LaurentPolynomial _root_.Complex
  let I := _root_.Fin 3 × _root_.PNat
  let Fock := _root_.MvPolynomial I R
  let T : _root_.Int → R := _root_.LaurentPolynomial.T
  let tPower := _root_.CreationPolynomialFockRealization.1
  let create : I → Fock := _root_.CreationPolynomialFockRealization.2.2.1 3
  let middle : _root_.Fin 3 := 1
  let complete (j : _root_.Fin 3) (m : _root_.Nat) : Fock :=
    if h : 0 < m then create (j, ⟨m, h⟩) else 1
  let p (i : _root_.Fin 3) := create (i, 1)
  let h (i : _root_.Fin 3) := create (i, 2)
  let e (i : _root_.Fin 3) :=
    _root_.PowerSeries.coeff 2
      (_root_.PowerSeries.invOfUnit (_root_.PowerSeries.mk (complete i)) 1)
  let A : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(0, 1), (2, 3)]
  let B : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(1, 2), (0, 3)]
  let edges (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
    ({_root_.Sym2.mk (arcs 0).1 (arcs 0).2, _root_.Sym2.mk (arcs 1).1 (arcs 1).2} :
      _root_.Set (_root_.Sym2 (_root_.Fin 4)))
  let lines (arc : _root_.Fin 4 × _root_.Fin 4) :=
    _root_.Finset.filter (fun i : _root_.Fin 3 => arc.1.val ≤ i.val ∧ i.val < arc.2.val)
      _root_.Finset.univ
  let depth (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
      (r : _root_.Fin 2) (i : _root_.Fin 3) :=
    _root_.Finset.card
      (_root_.Finset.filter (fun s : _root_.Fin 2 => s < r ∧ i ∈ lines (arcs s))
        _root_.Finset.univ)
  let choices (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
    _root_.Finset.product (lines (arcs 0)) (lines (arcs 1))
  let word (c : _root_.Fin 3 × _root_.Fin 3) :=
    (_root_.Min.min c.1 c.2, _root_.Max.max c.1 c.2)
  let gaussianOne (scale : _root_.Int) (n : _root_.Nat) :=
    _root_.Finset.sum (_root_.Finset.range n) (fun j => T (scale * _root_.Int.ofNat j))
  let phi (scale : _root_.Int) (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
      (c : _root_.Fin 3 × _root_.Fin 3) :=
    let first := _root_.Finset.filter
      (fun r : _root_.Fin 2 => r = 0 ∧ lines (arcs r) = {c.1}) _root_.Finset.univ
    let remaining := _root_.Finset.filter
      (fun r : _root_.Fin 2 => r ≠ 0 ∧ c.2 ∈ lines (arcs r)) _root_.Finset.univ
    gaussianOne scale (_root_.Finset.card first) * gaussianOne scale (_root_.Finset.card remaining)
  let tableaux :=
    _root_.Finset.filter (fun f : _root_.Fin 2 × _root_.Fin 2 => f.1 < f.2) _root_.Finset.univ
  let theta (scale : _root_.Int) (column : _root_.Bool) :=
    _root_.Finset.sum tableaux
      (fun f => T (scale * (if column = true ∧ f.1 < f.2 then 1 else 0)))
  let weight (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
      (c : _root_.Fin 3 × _root_.Fin 3) :=
    phi 2 arcs c * T (- _root_.Int.ofNat (depth arcs 0 c.1 + depth arcs 1 c.2))
  let completeWord (c : _root_.Fin 3 × _root_.Fin 3) := p (word c).1 * p (word c).2
  let contribution (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
      (c : _root_.Fin 3 × _root_.Fin 3) :=
    if c.1 = c.2 then
      (weight arcs c * theta 2 false) • h c.1 + (weight arcs c * theta 2 true) • e c.1
    else weight arcs c • completeWord c
  let prescribed (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
    _root_.Finset.sum (choices arcs) (contribution arcs)
  let arcLength (arc : _root_.Fin 4 × _root_.Fin 4) := arc.2.val - arc.1.val
  let ordered (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4) :=
    (arcs 0).1 < (arcs 0).2 ∧ (arcs 1).1 < (arcs 1).2 ∧
    (arcLength (arcs 0) < arcLength (arcs 1) ∨
      (arcLength (arcs 0) = arcLength (arcs 1) ∧ (arcs 0).1 < (arcs 1).1))
  let Matching := { M : _root_.SimpleGraph.Subgraph (⊤ : _root_.SimpleGraph (_root_.Fin 4)) //
    _root_.SimpleGraph.Subgraph.IsPerfectMatching M ∧
    (∀ a b c d : _root_.Fin 4, a < b → b < c → c < d →
      ¬ (_root_.SimpleGraph.Subgraph.Adj M a c ∧ _root_.SimpleGraph.Subgraph.Adj M b d)) }
  let W₂ : _root_.Submodule R Fock := _root_.Submodule.span R
    {v | ∃ (M : Matching) (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4),
      edges arcs = _root_.SimpleGraph.Subgraph.edgeSet M.val ∧ ordered arcs ∧ v = prescribed arcs}
  let vA := prescribed A
  let vB := prescribed B
  let End := Fock →ₗ[R] Fock
  let shift (j : _root_.Fin 3) (k : _root_.Nat) : R :=
    if j = middle then
      _root_.Finset.sum (_root_.Finset.range (k + 1))
        (fun b => tPower (2 * (b : _root_.Int) - (k : _root_.Int)))
    else if k ≤ 1 then 1 else 0
  let substitute (a : I) : _root_.Polynomial Fock :=
    _root_.Finset.sum (_root_.Finset.range (a.2.val + 1)) (fun k =>
      _root_.Polynomial.C (shift a.1 k • complete a.1 (a.2.val - k)) * _root_.Polynomial.X ^ k)
  let q (k : _root_.Nat) : End :=
    _root_.LinearMap.comp (_root_.LinearMap.restrictScalars R (_root_.Polynomial.lcoeff Fock k))
      (_root_.AlgHom.toLinearMap (_root_.MvPolynomial.aeval substitute))
  let qAlt : End := _root_.LinearMap.comp (q 1) (q 1) - q 2
  let y := p middle
  let H := h middle
  let rows : _root_.Fin 4 → _root_.List _root_.Nat := ![[], [1], [2], [1, 1]]
  let d (s : _root_.Fin 4) : _root_.Int :=
    let parts := rows s
    let r := _root_.List.length
      (_root_.List.filter (fun row => _root_.Decidable.decide (row.2 < row.1))
        (_root_.List.zipIdx parts))
    let horizontal := _root_.List.sum (_root_.List.map (fun n => n - r) (_root_.List.take r parts))
    let vertical := _root_.List.sum (_root_.List.drop r parts)
    (horizontal : _root_.Int) - (vertical : _root_.Int) + (r : _root_.Int)
  let transpose : _root_.Equiv.Perm (_root_.Fin 4) := _root_.Equiv.swap 2 3
  let pSchur : _root_.Fin 4 → Fock := ![1, y, H, y ^ 2 - H]
  let qSchur : _root_.Fin 4 → End := ![_root_.LinearMap.id, q 1, q 2, qAlt]
  let sigma : End :=
    _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Fin 4)) (fun s =>
      (((-1 : R) ^ (_root_.Int.natAbs (d s))) * tPower (-d s)) •
        _root_.LinearMap.comp (_root_.LinearMap.mulLeft R (pSchur s)) (qSchur (transpose s)))
  sigma

example : ActualSpan = CertificateSpan := rfl

example : SourceOperator = CertificateOperator := rfl

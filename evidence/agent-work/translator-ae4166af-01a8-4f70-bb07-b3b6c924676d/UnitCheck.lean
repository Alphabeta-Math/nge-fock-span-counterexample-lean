import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Endpoint

def ObstructionAtUnitSpecialization : Prop :=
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
  let evalAt : R →+* _root_.Complex :=
    _root_.LaurentPolynomial.eval₂ (_root_.RingHom.id _root_.Complex) (_root_.Units.mk0 (1 : _root_.Complex) _root_.one_ne_zero)
  letI : _root_.Algebra R _root_.Complex := _root_.RingHom.toAlgebra evalAt
  let specialize : Fock →+* _root_.MvPolynomial I _root_.Complex := _root_.MvPolynomial.map evalAt
  let coords := _root_.AlgEquiv.toLinearEquiv
    (_root_.MvPolynomial.algebraTensorAlgEquiv (σ := I) R _root_.Complex)
  let sigmaAt := _root_.LinearMap.comp (_root_.LinearEquiv.toLinearMap coords)
    (_root_.LinearMap.comp (_root_.LinearMap.baseChange _root_.Complex sigma)
      (_root_.LinearEquiv.toLinearMap (_root_.LinearEquiv.symm coords)))
  let WAt := _root_.Submodule.span _root_.Complex
    (_root_.Set.image (fun f : Fock => specialize f) (W₂ : _root_.Set Fock))
  let x := specialize (p 0)
  let y := specialize (p 1)
  let z := specialize (p 2)
  let vA := specialize (prescribed A)
  let vB := specialize (prescribed B)
  let w := sigmaAt vA
  let dyy : I →₀ _root_.Nat := _root_.Finsupp.single (1, 1) 2
  let dxy : I →₀ _root_.Nat :=
    _root_.Finsupp.single (0, 1) 1 + _root_.Finsupp.single (1, 1) 1
  vA = x * z ∧
  vB = y * (x + y + z) ∧
  w = (x - y) * (z - y) ∧
  _root_.MvPolynomial.lcoeff _root_.Complex dyy w = 1 ∧
  _root_.MvPolynomial.lcoeff _root_.Complex dxy w = -1 ∧
  (∀ f ∈ WAt, _root_.MvPolynomial.lcoeff _root_.Complex dyy f = _root_.MvPolynomial.lcoeff _root_.Complex dxy f) ∧
  w ∉ WAt

example (h : _root_.ObstructionAtEveryNonzeroComplexSpecialization) :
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
    let evalAt : R →+* _root_.Complex :=
      _root_.LaurentPolynomial.eval₂ (_root_.RingHom.id _root_.Complex) (_root_.Units.mk0 (1 : _root_.Complex) _root_.one_ne_zero)
    letI : _root_.Algebra R _root_.Complex := _root_.RingHom.toAlgebra evalAt
    let specialize : Fock →+* _root_.MvPolynomial I _root_.Complex := _root_.MvPolynomial.map evalAt
    let coords := _root_.AlgEquiv.toLinearEquiv
      (_root_.MvPolynomial.algebraTensorAlgEquiv (σ := I) R _root_.Complex)
    let sigmaAt := _root_.LinearMap.comp (_root_.LinearEquiv.toLinearMap coords)
      (_root_.LinearMap.comp (_root_.LinearMap.baseChange _root_.Complex sigma)
        (_root_.LinearEquiv.toLinearMap (_root_.LinearEquiv.symm coords)))
    let WAt := _root_.Submodule.span _root_.Complex
      (_root_.Set.image (fun f : Fock => specialize f) (W₂ : _root_.Set Fock))
    ¬ (∀ f ∈ WAt, sigmaAt f ∈ WAt) :=
  h 1 _root_.one_ne_zero

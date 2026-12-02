import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Inverse

private def ActualPrescribedMatchingVectors : Prop :=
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

private def matchingConnection : Prop :=
  let R := _root_.LaurentPolynomial _root_.Complex
  let I := _root_.Fin 3 × _root_.PNat
  let Fock := _root_.MvPolynomial I R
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
  let W := fun c : R =>
    _root_.Submodule.span R ({vA} : _root_.Set Fock) ⊔
      _root_.Submodule.span R ({vB c} : _root_.Set Fock)
  prescribed 1 A = vA ∧ prescribed 2 A = vA ∧
  W₂ 1 = W 1 ∧ W₂ 2 = W (T 1)

example (h : ActualPrescribedMatchingVectors) : matchingConnection :=
  ⟨h.1.1, h.2.1, h.1.2.2.1, h.2.2.2.1⟩

private noncomputable def sigmaInCertificate : (_root_.MvPolynomial (_root_.Fin 3 × _root_.PNat) (_root_.LaurentPolynomial _root_.Complex)) →ₗ[_root_.LaurentPolynomial _root_.Complex]
    _root_.MvPolynomial (_root_.Fin 3 × _root_.PNat) (_root_.LaurentPolynomial _root_.Complex) :=
  let R := _root_.LaurentPolynomial _root_.Complex
  let Fock := _root_.MvPolynomial (_root_.Fin 3 × _root_.PNat) R
  let create := _root_.CreationPolynomialFockRealization.2.2.1 3
  let p := fun i : _root_.Fin 3 => create (i, 1)
  let h := fun i : _root_.Fin 3 => create (i, 2)
  let I := _root_.Fin 3 × _root_.PNat
  let End := Fock →ₗ[R] Fock
  let tPower := _root_.CreationPolynomialFockRealization.1
  let middle : _root_.Fin 3 := 1
  let complete (j : _root_.Fin 3) (m : _root_.Nat) : Fock :=
    if h : 0 < m then create (j, ⟨m, h⟩) else 1
  let y := p middle
  let H := h middle
  let shift (j : _root_.Fin 3) (k : _root_.Nat) : R :=
    if j = middle then
      _root_.Finset.sum (_root_.Finset.range (k + 1)) (fun b => tPower (2 * (b : _root_.Int) - (k : _root_.Int)))
    else if k ≤ 1 then 1 else 0
  let substitute (a : I) : _root_.Polynomial Fock :=
    _root_.Finset.sum (_root_.Finset.range (a.2.val + 1)) (fun k =>
      _root_.Polynomial.C (shift a.1 k • complete a.1 (a.2.val - k)) * _root_.Polynomial.X ^ k)
  let q (k : _root_.Nat) : End :=
    ((_root_.Polynomial.lcoeff Fock k).restrictScalars R).comp (_root_.MvPolynomial.aeval substitute).toLinearMap
  let qAlt : End := (q 1).comp (q 1) - q 2
  let rows : _root_.Fin 4 → _root_.List _root_.Nat := ![[], [1], [2], [1, 1]]
  let d (s : _root_.Fin 4) : _root_.Int :=
    let parts := rows s
    let r := (parts.zipIdx.filter (fun row => _root_.Decidable.decide (row.2 < row.1))).length
    let horizontal := ((parts.take r).map (fun n => n - r)).sum
    let vertical := (parts.drop r).sum
    (horizontal : _root_.Int) - (vertical : _root_.Int) + (r : _root_.Int)
  let transpose : _root_.Equiv.Perm (_root_.Fin 4) := _root_.Equiv.swap 2 3
  let pSchur : _root_.Fin 4 → Fock := ![1, y, H, y ^ 2 - H]
  let qSchur : _root_.Fin 4 → End := ![_root_.LinearMap.id, q 1, q 2, qAlt]
  let sigma : End :=
    _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Fin 4)) (fun s =>
      (((-1 : R) ^ (_root_.Int.natAbs (d s))) * tPower (-d s)) •
        (_root_.LinearMap.mulLeft R (pSchur s)).comp (qSchur (transpose s)))
  sigma

private noncomputable def sigmaInContractions : (_root_.MvPolynomial (_root_.Fin 3 × _root_.PNat) (_root_.LaurentPolynomial _root_.Complex)) →ₗ[_root_.LaurentPolynomial _root_.Complex]
    _root_.MvPolynomial (_root_.Fin 3 × _root_.PNat) (_root_.LaurentPolynomial _root_.Complex) :=
  let R := _root_.LaurentPolynomial _root_.Complex
  let I := _root_.Fin 3 × _root_.PNat
  let Fock := _root_.MvPolynomial I R
  let End := Fock →ₗ[R] Fock
  let tPower := _root_.CreationPolynomialFockRealization.1
  let create : I → Fock := _root_.CreationPolynomialFockRealization.2.2.1 3
  let middle : _root_.Fin 3 := 1
  let complete (j : _root_.Fin 3) (m : _root_.Nat) : Fock :=
    if h : 0 < m then create (j, ⟨m, h⟩) else 1
  let shift (j : _root_.Fin 3) (k : _root_.Nat) : R :=
    if j = middle then
      _root_.Finset.sum (_root_.Finset.range (k + 1)) (fun b => tPower (2 * (b : _root_.Int) - (k : _root_.Int)))
    else if k ≤ 1 then 1 else 0
  let substitute (a : I) : _root_.Polynomial Fock :=
    _root_.Finset.sum (_root_.Finset.range (a.2.val + 1)) (fun k =>
      _root_.Polynomial.C (shift a.1 k • complete a.1 (a.2.val - k)) * _root_.Polynomial.X ^ k)
  let q (k : _root_.Nat) : End :=
    ((_root_.Polynomial.lcoeff Fock k).restrictScalars R).comp (_root_.MvPolynomial.aeval substitute).toLinearMap
  let qAlt : End := (q 1).comp (q 1) - q 2
  let y := create (middle, 1)
  let H := create (middle, 2)
  let rows : _root_.Fin 4 → _root_.List _root_.Nat := ![[], [1], [2], [1, 1]]
  let d (s : _root_.Fin 4) : _root_.Int :=
    let parts := rows s
    let r := (parts.zipIdx.filter (fun row => _root_.Decidable.decide (row.2 < row.1))).length
    let horizontal := ((parts.take r).map (fun n => n - r)).sum
    let vertical := (parts.drop r).sum
    (horizontal : _root_.Int) - (vertical : _root_.Int) + (r : _root_.Int)
  let transpose : _root_.Equiv.Perm (_root_.Fin 4) := _root_.Equiv.swap 2 3
  let pSchur : _root_.Fin 4 → Fock := ![1, y, H, y ^ 2 - H]
  let qSchur : _root_.Fin 4 → End := ![_root_.LinearMap.id, q 1, q 2, qAlt]
  let sigma : End :=
    _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Fin 4)) (fun s =>
      (((-1 : R) ^ (_root_.Int.natAbs (d s))) * tPower (-d s)) •
        (_root_.LinearMap.mulLeft R (pSchur s)).comp (qSchur (transpose s)))
  sigma

example : sigmaInCertificate = sigmaInContractions := rfl

example (a : _root_.Fin 3 × _root_.PNat) :
    _root_.CreationPolynomialFockRealization.2.2.1 3 a =
      _root_.MvPolynomial.X (R := _root_.LaurentPolynomial _root_.Complex) a := rfl

example (k : _root_.Int) :
    _root_.CreationPolynomialFockRealization.1 k =
      _root_.LaurentPolynomial.T (R := _root_.Complex) k := rfl

example :
    _root_.LaurentPolynomial.eval₂ _root_.RatFunc.C
      (_root_.Units.mk0 (_root_.RatFunc.X (K := _root_.Complex)) _root_.RatFunc.X_ne_zero)
      (_root_.LaurentPolynomial.T 1) = _root_.RatFunc.X := by
  rw [_root_.LaurentPolynomial.eval₂_T, zpow_one]
  rfl

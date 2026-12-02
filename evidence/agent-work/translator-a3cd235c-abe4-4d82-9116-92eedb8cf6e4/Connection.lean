import Mathlib.Combinatorics.SimpleGraph.Matching
import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Notation

def ContractionsAndBraidImage : Prop :=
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
  let E := _root_.PowerSeries.coeff 2 (_root_.PowerSeries.invOfUnit (_root_.PowerSeries.mk (complete middle)) 1)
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
  let x := create (0, 1)
  let z := create (2, 1)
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
  let contribution := fun arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
    if c.1 = c.2 then
      (weight arcs c * theta 2 false) • h c.1 + (weight arcs c * theta 2 true) • e c.1
    else weight arcs c • completeWord c
  let prescribed := fun arcs => _root_.Finset.sum (choices arcs) (contribution arcs)
  let vA := prescribed A
  q 1 (x * z) = x + z ∧
  q 2 (x * z) = 1 ∧
  qAlt (x * z) = 1 ∧
  sigma vA = x * z - tPower (-1) • (x * y + y * z) + tPower (-2) • H + E

private def SpecifiedDegreeTwoBraidOperator : Prop :=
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
  d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 2 ∧ d 3 = 0 ∧
    ∀ f : degreeTwo,
      sigma f.val = f.val - tPower (-1) • (y * q 1 f.val) +
        tPower (-2) • (H * qAlt f.val) + E * q 2 f.val

private def TwoAnnihilationContractionAndAlternatingSplit : Prop :=
  let R := LaurentPolynomial Complex
  let I := Fin 3 × PNat
  let Fock := MvPolynomial I R
  let End := Module.End R Fock
  let tPower := CreationPolynomialFockRealization.1
  let create : I → Fock := CreationPolynomialFockRealization.2.2.1 3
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
  let completeAnnihilators : PowerSeries End :=
    PowerSeries.mk (fun k => if k = 0 then 1 else q k)
  let qAlt : End := PowerSeries.coeff 2 (PowerSeries.invOfUnit completeAnnihilators 1)
  let xz := create (0, 1) * create (2, 1)
  q 1 (q 1 xz) = 2 ∧
    q 2 xz = 1 ∧
    qAlt = (q 1).comp (q 1) - q 2 ∧
    qAlt xz = 1

private def ActualPrescribedMatchingVectors : Prop :=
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

private theorem matchingMembership {R M : Type*}
    [Semiring R] [AddCommMonoid M] [Module R M] {W degreeTwo : Submodule R M} {a b : M}
    (hW : W = Submodule.span R ({a} : Set M) ⊔ Submodule.span R ({b} : Set M))
    (hdegree : W ≤ degreeTwo) : a ∈ degreeTwo := by
  apply hdegree
  rw [hW]
  exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton a))

private theorem matchingLink (h : ActualPrescribedMatchingVectors) :
  let R := _root_.LaurentPolynomial _root_.Complex
  let I := _root_.Fin 3 × _root_.PNat
  let Fock := _root_.MvPolynomial I R
  let create : I → Fock := _root_.CreationPolynomialFockRealization.2.2.1 3
  let x := create (0, 1)
  let z := create (2, 1)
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
  let contribution := fun arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
    if c.1 = c.2 then
      (weight arcs c * theta 2 false) • h c.1 + (weight arcs c * theta 2 true) • e c.1
    else weight arcs c • completeWord c
  let prescribed := fun arcs => _root_.Finset.sum (choices arcs) (contribution arcs)
  let vA := prescribed A
  let degreeTwo := _root_.CreationPolynomialFockRealization.2.2.2.2.2.1 3 2
  vA = x * z ∧ vA ∈ degreeTwo := 
  ⟨h.1, matchingMembership h.2.2.1 h.2.2.2⟩

private theorem alternateEvaluation {R M : Type*}
    [Semiring R] [AddCommMonoid M] [Module R M] {f g : M →ₗ[R] M}
    {a b : M} (hs : f = g) (ha : f a = b) : g a = b :=
  (congrArg (fun map : M →ₗ[R] M => map a) hs).symm.trans ha

private theorem alternatingLink (h : TwoAnnihilationContractionAndAlternatingSplit) :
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
  let x := create (0, 1)
  let z := create (2, 1)
  q 2 (x * z) = 1 ∧ qAlt (x * z) = 1 :=
  ⟨h.2.1, alternateEvaluation h.2.2.1 h.2.2.2⟩

private theorem operatorLink (h : SpecifiedDegreeTwoBraidOperator) :
  let R := _root_.LaurentPolynomial _root_.Complex
  let I := _root_.Fin 3 × _root_.PNat
  let Fock := _root_.MvPolynomial I R
  let End := Fock →ₗ[R] Fock
  let tPower := _root_.CreationPolynomialFockRealization.1
  let create : I → Fock := _root_.CreationPolynomialFockRealization.2.2.1 3
  let degreeTwo := _root_.CreationPolynomialFockRealization.2.2.2.2.2.1 3 2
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
  let E := _root_.PowerSeries.coeff 2 (_root_.PowerSeries.invOfUnit (_root_.PowerSeries.mk (complete middle)) 1)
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
  ∀ f : degreeTwo,
    sigma f.val = f.val - tPower (-1) • (y * q 1 f.val) +
      tPower (-2) • (H * qAlt f.val) + E * q 2 f.val :=
  h.2.2.2.2

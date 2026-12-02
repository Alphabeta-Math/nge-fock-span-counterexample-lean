import FockCounterexample.SpecifiedDegreeTwoBraidOperator
import FockCounterexample.TwoAnnihilationContractionAndAlternatingSplit
import FockCounterexample.ActualPrescribedMatchingVectors

set_option maxHeartbeats 2000000

theorem ContractionsAndBraidImage : (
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
) :=
(by
  intro R I Fock End tPower create middle complete shift substitute q qAlt y H E
    rows d transpose pSchur qSchur sigma x z T p h completeSeries e A lines depth
    choices word gaussianOne phi tableaux theta weight completeWord contribution prescribed vA

  -- Xiao §4, Lemma 2, Step 1. Nge (arXiv:2302.09354v2), §3.3,
  -- printed p. 82, gives the positive unit coefficient at each adjacent node.
  -- Taking the first coefficient of the product is the vacuum straightening
  -- past the two creators. The same-node fraction on p. 82 gives 1 at r=1,
  -- whereas the displayed sum gives t⁻¹+t. Only the adjacent case enters here.
  -- The registered contraction theorem exposes the iterated and degree-two
  -- contractions. Its corresponding single-contraction calculation is local.
  have completeOne (j : Fin 3) : complete j 1 = create (j, 1) := by
    simp only [complete, dite_eq_left (by decide : 0 < (1 : Nat)), PNat.mk_ofNat]
  have completeZero (j : Fin 3) : complete j 0 = 1 := by
    simp only [complete, Nat.lt_irrefl, dite_false]
  have adjacent (j : Fin 3) (hj : j ≠ middle) :
      substitute (j, 1) = Polynomial.C (create (j, 1)) + Polynomial.X := by
    have shiftZero : shift j 0 = 1 := by simp [shift, hj]
    have shiftOne : shift j 1 = 1 := by simp [shift, hj]
    let term (k : Nat) : Polynomial Fock :=
      Polynomial.C (shift j k • complete j (1 - k)) * Polynomial.X ^ k
    change (∑ k ∈ Finset.range 2, term k) = _
    rw [show (2 : Nat) = 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [term, Nat.sub_zero, Nat.sub_self, shiftZero, shiftOne, one_smul,
      completeOne, completeZero, pow_zero, pow_one, mul_one, Polynomial.C_1, one_mul]
  let Q : Fock →ₐ[R] Polynomial Fock := MvPolynomial.aeval substitute
  have straightened (j : Fin 3) (hj : j ≠ middle) :
      Q (create (j, 1)) = Polynomial.C (create (j, 1)) + Polynomial.X := by
    have creator : create (j, 1) = MvPolynomial.X (j, 1) := rfl
    calc
      Q (create (j, 1)) = substitute (j, 1) := by
        rw [creator]
        exact MvPolynomial.aeval_X substitute (j, 1)
      _ = _ := adjacent j hj
  have hx : Q x = Polynomial.C x + Polynomial.X := straightened 0 (by decide)
  have hz : Q z = Polynomial.C z + Polynomial.X := straightened 2 (by decide)
  have antidiagonalOne :
      Finset.antidiagonal (1 : Nat) = {(0, 1), (1, 0)} := by decide
  have single : q 1 (x * z) = x + z := by
    change (Q (x * z)).coeff 1 = x + z
    rw [map_mul, hx, hz, Polynomial.coeff_mul, antidiagonalOne]
    simp [Polynomial.coeff_X]

  -- Step 2. Reuse the complete contraction and the inverse-series split.
  -- Evaluation of the split identifies the inverse-series annihilator with
  -- the composition-minus map used by the reviewed endpoint and the operator.
  have contractions := TwoAnnihilationContractionAndAlternatingSplit
  have doubleComplete : q 2 (x * z) = 1 := contractions.2.1
  let inverseAlt : End :=
    PowerSeries.coeff 2 (PowerSeries.invOfUnit (PowerSeries.mk
      (fun k => if k = 0 then 1 else q k)) 1)
  have split : inverseAlt = qAlt := contractions.2.2.1
  have inverseValue : inverseAlt (x * z) = 1 := contractions.2.2.2
  have alternate : qAlt (x * z) = 1 :=
    (congrArg (fun op : End => op (x * z)) split).symm.trans inverseValue

  -- The reviewed v_A sum predates the two-grading matching theorem. Compare
  -- its terms at A with the worked-scale sum. The only choice has distinct
  -- lines, so no two-box theta factor or order of its scalar factors enters.
  -- The extra mixed theta is 1, independent of scale. In Nge §3.6.2 item 7(d),
  -- printed p. 90, theta(t) in the display gives E coefficient 1 at the
  -- repeated middle line of B, while the worked theta(t²) gives t. This
  -- discrepancy does not affect the only term of A.
  -- The Gaussian factorial denominator on printed p. 88 gives 1 for
  -- (y,z) = (2,1), while the product gives 1+t. The matching supplier
  -- uses the singleton counts, so that denominator is unnecessary here.
  let choice : Fin 3 × Fin 3 := (0, 2)
  have singleChoice : choices A = {choice} := by decide
  have distinctLines : choice.1 ≠ choice.2 := by decide
  let correctedTheta (scale : Int) (column : Bool) :=
    ∑ f ∈ tableaux, T (scale * (if column = true ∧ f.1 < f.2 then 1 else 0))
  let mixedTheta (scale : Int) : R :=
    (∑ _ ∈ (Finset.univ : Finset (Fin 1)), T (scale * 0)) ^ 2
  have mixedThetaOne (scale : Int) : mixedTheta scale = 1 := by
    simp [mixedTheta, T, LaurentPolynomial.T_zero]
  let correctedContribution (scale : Int) (c : Fin 3 × Fin 3) :=
    if c.1 = c.2 then
      (correctedTheta scale false * weight A c) • h c.1 +
        (correctedTheta scale true * weight A c) • e c.1
    else (mixedTheta scale * weight A c) • completeWord c
  let workedA : Fock := ∑ c ∈ choices A, correctedContribution 2 c
  have matching := ActualPrescribedMatchingVectors.2
  have workedAValue : workedA = x * z := matching.1
  have compatibility : vA = workedA := by
    change (∑ c ∈ choices A, contribution A c) =
      ∑ c ∈ choices A, correctedContribution 2 c
    rw [singleChoice, Finset.sum_singleton, Finset.sum_singleton]
    simp only [contribution, correctedContribution, ite_eq_right distinctLines,
      mixedThetaOne, one_mul]
  have vAValue : vA = x * z := compatibility.trans workedAValue

  -- Step 3. The supplier expands the transposed partition sum of Nge §3.5
  -- on the degree-two subtype. Obtain its membership hypothesis from the
  -- worked matching span, then substitute the three contractions.
  let degreeTwo := CreationPolynomialFockRealization.2.2.2.2.2.1 3 2
  have generatorMembership {W : Submodule R Fock} {b : Fock}
      (spanEq : W = Submodule.span R ({x * z} : Set Fock) ⊔
        Submodule.span R ({b} : Set Fock))
      (degreeBound : W ≤ degreeTwo) : x * z ∈ degreeTwo := by
    apply degreeBound
    rw [spanEq]
    exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton (x * z)))
  have degree : x * z ∈ degreeTwo := generatorMembership matching.2.2.1 matching.2.2.2
  have expansion (f : degreeTwo) :
      sigma f.val = f.val - tPower (-1) • (y * q 1 f.val) +
        tPower (-2) • (H * qAlt f.val) + E * q 2 f.val :=
    SpecifiedDegreeTwoBraidOperator.2.2.2.2 f
  have image :
      sigma (x * z) = x * z - tPower (-1) • (y * q 1 (x * z)) +
        tPower (-2) • (H * qAlt (x * z)) + E * q 2 (x * z) :=
    expansion ⟨x * z, degree⟩
  refine ⟨single, doubleComplete, alternate, ?_⟩
  rw [vAValue, image, single, doubleComplete, alternate, mul_one, mul_one,
    mul_add, mul_comm y x]
)

#print axioms ContractionsAndBraidImage

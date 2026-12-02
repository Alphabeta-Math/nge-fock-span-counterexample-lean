import Mathlib.FieldTheory.RatFunc.AsPolynomial
import FockCounterexample.ActualPrescribedMatchingVectors
import FockCounterexample.ContractionsAndBraidImage
import FockCounterexample.CreationPolynomialIndependence
import FockCounterexample.TwoBoxCreationSchurIdentity

set_option maxHeartbeats 2000000

theorem CoefficientCertificateOfNoninvariance : (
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
let End := Fock →ₗ[R] Fock
let tPower := _root_.CreationPolynomialFockRealization.1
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
let W := fun c : R =>
  _root_.Submodule.span R ({vA} : _root_.Set Fock) ⊔
    _root_.Submodule.span R ({vB c} : _root_.Set Fock)
let w := sigma vA
let dH : I →₀ _root_.Nat := _root_.Finsupp.single (1, 2) 1
let dyy : I →₀ _root_.Nat := _root_.Finsupp.single (1, 1) 2
let dxy : I →₀ _root_.Nat :=
  _root_.Finsupp.single (0, 1) 1 + _root_.Finsupp.single (1, 1) 1
let L : Fock →ₗ[R] R :=
  (T 1) ^ 2 • (_root_.MvPolynomial.lcoeff R dH + _root_.MvPolynomial.lcoeff R dyy) -
    T 1 • _root_.MvPolynomial.lcoeff R dxy
let K := _root_.RatFunc _root_.Complex
let tK : K := _root_.RatFunc.X
let toK : R →+* K :=
  _root_.LaurentPolynomial.eval₂ _root_.RatFunc.C (_root_.Units.mk0 tK _root_.RatFunc.X_ne_zero)
let extend : Fock →+* _root_.MvPolynomial I K := _root_.MvPolynomial.map toK
let extendSpan := fun U : _root_.Submodule R Fock =>
  _root_.Submodule.span K (_root_.Set.image (fun f : Fock => extend f) (U : _root_.Set Fock))
let LK : _root_.MvPolynomial I K →ₗ[K] K :=
  tK ^ 2 • (_root_.MvPolynomial.lcoeff K dH + _root_.MvPolynomial.lcoeff K dyy) -
    tK • _root_.MvPolynomial.lcoeff K dxy
let certifies := fun U : _root_.Submodule R Fock =>
  U ≤ _root_.LinearMap.ker L ∧ w ∉ U ∧
    extendSpan U ≤ _root_.LinearMap.ker LK ∧ extend w ∉ extendSpan U
w = vA - T (-1) • (x * y + y * z) + T (-2) • H + E ∧
L E = 0 ∧ L vA = 0 ∧ L w = 2 ∧ L w ≠ 0 ∧
LK (extend E) = 0 ∧ LK (extend vA) = 0 ∧ LK (extend w) = 2 ∧ LK (extend w) ≠ 0 ∧
(∀ c : R, L (vB c) = 0 ∧ LK (extend (vB c)) = 0 ∧ certifies (W c)) ∧
certifies (W₂ 1) ∧ certifies (W₂ 2)
) :=
(by
  intro R I Fock T create p h completeSeries e edges lines depth choices word gaussianOne
    phi tableaux theta mixedTheta weight spreading completeWord contribution prescribed
    arcLength ordered Matching W₂ x y z H E vA vB End tPower middle complete shift
    substitute q qAlt rows d transpose pSchur qSchur sigma W w dH dyy dxy L K tK
    toK extend extendSpan LK certifies

  -- Xiao, revised manuscript §5, Step 1 and equation (8). The three
  -- finitely supported exponents use zero at every omitted creator. Use
  -- the registered independence in the actual creation model to distinguish
  -- the exponents, then compute each pairing by the monomial coefficient rule.
  let ix : I := (0, 1)
  let iy : I := (1, 1)
  let iz : I := (2, 1)
  let mons : Fin 5 → Fock := ![vA, x * y, y * z, H, y ^ 2]
  let exps : Fin 5 → I →₀ Nat :=
    ![Finsupp.single ix 1 + Finsupp.single iz 1, dxy,
      Finsupp.single iy 1 + Finsupp.single iz 1, dH, dyy]
  have hx : x = MvPolynomial.X ix := rfl
  have hy : y = MvPolynomial.X iy := rfl
  have hz : z = MvPolynomial.X iz := rfl
  have hH : H = MvPolynomial.X (1, 2) := rfl
  have monomialForm (j : Fin 5) : mons j = MvPolynomial.monomial (exps j) 1 := by
    fin_cases j <;>
      simp [mons, exps, vA, dxy, dH, dyy, hx, hy, hz, hH, ix, iy, iz,
        MvPolynomial.monomial_add_single, ← MvPolynomial.X_pow_eq_monomial]
  have independent : LinearIndependent R mons :=
    CreationPolynomialIndependence.1.2.2.2.1
  have expInjective : Function.Injective exps := by
    intro i j hij
    exact independent.injective ((monomialForm i).trans
      ((congrArg (fun e : I →₀ Nat => MvPolynomial.monomial e (1 : R)) hij).trans
        (monomialForm j).symm))
  have coefficient (i j : Fin 5) :
      AddMonoidAlgebra.coeff (mons i) (exps j) = if i = j then 1 else 0 := by
    rw [monomialForm, MvPolynomial.coeff_monomial]
    by_cases hij : i = j
    · simp [hij]
    · have hne : exps i ≠ exps j := fun he => hij (expInjective he)
      simp only [ite_eq_right hij, ite_eq_right hne]
  have Lapply (f : Fock) :
      L f = (T 1)^2 * (AddMonoidAlgebra.coeff f dH + AddMonoidAlgebra.coeff f dyy) -
        T 1 * AddMonoidAlgebra.coeff f dxy := rfl
  have onMonomial (i : Fin 5) :
      L (mons i) = (T 1)^2 * ((if i = 3 then 1 else 0) + (if i = 4 then 1 else 0)) -
        T 1 * (if i = 1 then 1 else 0) := by
    rw [Lapply]
    change (T 1)^2 * (AddMonoidAlgebra.coeff (mons i) (exps 3) +
      AddMonoidAlgebra.coeff (mons i) (exps 4)) -
        T 1 * AddMonoidAlgebra.coeff (mons i) (exps 1) = _
    rw [coefficient, coefficient, coefficient]
  have onA : L vA = 0 := by
    simpa [mons] using onMonomial 0
  have onXY : L (x * y) = -T 1 := by
    simpa [mons] using onMonomial 1
  have onYZ : L (y * z) = 0 := by
    simpa [mons] using onMonomial 2
  have onH : L H = (T 1)^2 := by
    simpa [mons] using onMonomial 3
  have onYY : L (y ^ 2) = (T 1)^2 := by
    simpa [mons] using onMonomial 4

  -- Step 2. Evaluate on the two Schur channels separately, so the
  -- alternating channel cancels before inserting either grading coefficient.
  -- Nge §3.6.2(7d), printed p. 90 (arXiv:2302.09354v2 PDF p. 108),
  -- displays theta(t) phi(t²) t^(-ell). The worked example has theta=t,
  -- phi=1+2t+2t²+t³ and ell=4. The display gives t^(-3)+2t^(-1)+2t+t³,
  -- whereas the worked line gives t^(-2)+2+2t²+t⁴. At n=2 the resulting
  -- coefficients on E are 1 and t. The symbolic c covers both readings.
  have onE : L E = 0 := by
    change L (y ^ 2 - H) = _
    rw [map_sub, onYY, onH, sub_self]
  have laurentPair (m n : Int) (hmn : m + n = 0) : T m * T n = 1 := by
    change LaurentPolynomial.T m * LaurentPolynomial.T n = (1 : R)
    rw [← LaurentPolynomial.T_add, hmn, LaurentPolynomial.T_zero]
  have squareT : (T 1)^2 = T 2 := by
    change (LaurentPolynomial.T 1 : R)^2 = LaurentPolynomial.T 2
    rw [LaurentPolynomial.T_pow]
    rfl
  have pairOne : T (-1) * T 1 = 1 := laurentPair (-1) 1 (by decide)
  have pairSquareOne : T (-1) * (T 1)^2 = T 1 := by
    rw [pow_two, ← mul_assoc, pairOne, one_mul]
  have pairSquareTwo : T (-2) * (T 1)^2 = 1 := by
    rw [squareT, laurentPair (-2) 2 (by decide)]
  have onB (c : R) : L (vB c) = 0 := by
    change L (x * y + y * z + T (-1) • H + c • E) = _
    simp only [map_add, map_smul, onXY, onYZ, onH, onE, smul_eq_mul, mul_zero,
      add_zero, pairSquareOne, neg_add_cancel]

  have spanLiteral : W₂ 1 = W 1 := ActualPrescribedMatchingVectors.1.2.2.1
  have spanWorked : W₂ 2 = W (T 1) := ActualPrescribedMatchingVectors.2.2.2.1
  have kernelSpan (c : R) : W c ≤ LinearMap.ker L := by
    change Submodule.span R ({vA} : Set Fock) ⊔ Submodule.span R ({vB c} : Set Fock) ≤ _
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro f rfl
      exact LinearMap.mem_ker.mpr onA
    · rintro f rfl
      exact LinearMap.mem_ker.mpr (onB c)

  -- Step 3. The contraction supplier uses the earlier presentation of
  -- the disjoint vector. The source has just one mixed choice there. Its
  -- mixed theta factor is 1, which identifies the two sums at A without
  -- needing to compare their repeated-line clauses.
  let A : Fin 2 → Fin 4 × Fin 4 := ![(0, 1), (2, 3)]
  let choice : Fin 3 × Fin 3 := (0, 2)
  let contractionTerm (arcs : Fin 2 → Fin 4 × Fin 4) (c : Fin 3 × Fin 3) : Fock :=
    if c.1 = c.2 then
      (weight arcs c * theta 2 false) • h c.1 + (weight arcs c * theta 2 true) • e c.1
    else weight arcs c • completeWord c
  let contractionA : Fock := ∑ c ∈ choices A, contractionTerm A c
  have choiceA : choices A = {choice} := by decide
  have mixed : choice.1 ≠ choice.2 := by decide
  have mixedWeight : mixedTheta 2 = 1 := by simp [mixedTheta, T, LaurentPolynomial.T_zero]
  have sameA : contractionA = prescribed 2 A := by
    change (∑ c ∈ choices A, contractionTerm A c) = ∑ c ∈ choices A, contribution 2 A c
    rw [choiceA, Finset.sum_singleton, Finset.sum_singleton]
    simp only [contractionTerm, contribution, ite_eq_right mixed, mixedWeight, one_mul]
  have workedA : prescribed 2 A = vA := ActualPrescribedMatchingVectors.2.1
  have schurE : e middle = E := TwoBoxCreationSchurIdentity
  have sourceImage : sigma contractionA =
      vA - T (-1) • (x * y + y * z) + T (-2) • H + e middle :=
    ContractionsAndBraidImage.2.2.2
  rw [sameA, workedA, schurE] at sourceImage
  have image : w = vA - T (-1) • (x * y + y * z) + T (-2) • H + E := sourceImage
  have onW : L w = 2 := by
    rw [image, map_add, map_add, map_sub, map_smul, map_add, map_smul,
      onA, onXY, onYZ, onH, onE]
    simp only [add_zero, smul_eq_mul, mul_neg, pairOne, pairSquareTwo, sub_neg_eq_add,
      zero_add, one_add_one_eq_two]

  -- The English scalar-extension step is implemented by coefficientwise
  -- base change on the entire polynomial ring, and then by taking the
  -- K-span of the image of the entire Laurent submodule.
  have toKt : toK (T 1) = tK := by
    change LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 tK RatFunc.X_ne_zero)
      (LaurentPolynomial.T 1) = tK
    rw [LaurentPolynomial.eval₂_T, zpow_one]
    rfl
  have baseChange (f : Fock) : LK (extend f) = toK (L f) := by
    change tK^2 * (AddMonoidAlgebra.coeff (MvPolynomial.map toK f) dH +
      AddMonoidAlgebra.coeff (MvPolynomial.map toK f) dyy) -
        tK * AddMonoidAlgebra.coeff (MvPolynomial.map toK f) dxy = toK (L f)
    simp only [Lapply, MvPolynomial.coeff_map, map_sub, map_mul, map_add, map_pow, toKt]
  have onKE : LK (extend E) = 0 := by rw [baseChange, onE, map_zero]
  have onKA : LK (extend vA) = 0 := by rw [baseChange, onA, map_zero]
  have onKB (c : R) : LK (extend (vB c)) = 0 := by rw [baseChange, onB, map_zero]
  have onKW : LK (extend w) = 2 := by rw [baseChange, onW, map_ofNat]
  have onKWne : LK (extend w) ≠ 0 := by
    rw [onKW]
    exact two_ne_zero
  -- Characteristic zero of C(t) also detects the nonzero Laurent value.
  have onWne : L w ≠ 0 := by
    intro hw
    exact onKWne (by rw [baseChange, hw, map_zero])
  have certify (U : Submodule R Fock) (hU : U ≤ LinearMap.ker L) : certifies U := by
    have hKU : extendSpan U ≤ LinearMap.ker LK := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f, hf, rfl⟩
      have hfL := LinearMap.mem_ker.mp (hU hf)
      exact LinearMap.mem_ker.mpr (by rw [baseChange, hfL, map_zero])
    exact ⟨hU, fun hw => onWne (LinearMap.mem_ker.mp (hU hw)),
      hKU, fun hw => onKWne (LinearMap.mem_ker.mp (hKU hw))⟩
  refine ⟨image, onE, onA, onW, onWne, onKE, onKA, onKW, onKWne,
    fun c => ⟨onB c, onKB c, certify (W c) (kernelSpan c)⟩, ?_, ?_⟩
  · rw [spanLiteral]
    exact certify (W 1) (kernelSpan 1)
  · rw [spanWorked]
    exact certify (W (T 1)) (kernelSpan (T 1)))

#print axioms CoefficientCertificateOfNoninvariance

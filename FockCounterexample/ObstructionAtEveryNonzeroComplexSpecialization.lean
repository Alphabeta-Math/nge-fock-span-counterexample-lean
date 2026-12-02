import Mathlib.RingTheory.TensorProduct.MvPolynomial
import FockCounterexample.ActualPrescribedMatchingVectors
import FockCounterexample.ContractionsAndBraidImage
import FockCounterexample.CoefficientCertificateOfNoninvariance

set_option maxHeartbeats 2000000

-- The operator, power, and coefficient lemmas below reuse the checked
-- translator artifact under evidence/agent-work/
-- translator-a26f13b9-606e-4498-b023-1139808d45dd/Endpoint.lean.
private abbrev LaurentCoefficients := LaurentPolynomial Complex

private theorem specialize_operator {I : Type}
    (evalAt : LaurentCoefficients →+* Complex)
    (sigma : MvPolynomial I LaurentCoefficients →ₗ[LaurentCoefficients]
      MvPolynomial I LaurentCoefficients)
    (f : MvPolynomial I LaurentCoefficients) :
    letI : Algebra LaurentCoefficients Complex := RingHom.toAlgebra evalAt
    let coords := AlgEquiv.toLinearEquiv
      (MvPolynomial.algebraTensorAlgEquiv (σ := I) LaurentCoefficients Complex)
    let sigmaAt := LinearMap.comp coords.toLinearMap
      (LinearMap.comp (LinearMap.baseChange Complex sigma) coords.symm.toLinearMap)
    sigmaAt (MvPolynomial.map evalAt f) = MvPolynomial.map evalAt (sigma f) := by
  letI : Algebra LaurentCoefficients Complex := RingHom.toAlgebra evalAt
  let coords := MvPolynomial.algebraTensorAlgEquiv (σ := I) LaurentCoefficients Complex
  change coords (sigma.baseChange Complex (coords.symm
    (MvPolynomial.map (algebraMap LaurentCoefficients Complex) f))) =
    MvPolynomial.map (algebraMap LaurentCoefficients Complex) (sigma f)
  rw [MvPolynomial.algebraTensorAlgEquiv_symm_map, LinearMap.baseChange_tmul,
    MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]

private theorem specialize_powers (u : Complex) (hu : u ≠ 0) :
    let evalAt := LaurentPolynomial.eval₂ (RingHom.id Complex) (Units.mk0 u hu)
    evalAt (LaurentPolynomial.T 1) = u ∧
    evalAt (LaurentPolynomial.T (-1)) = u⁻¹ ∧
    evalAt (LaurentPolynomial.T (-2)) = (u⁻¹) ^ 2 := by
  let evalAt := LaurentPolynomial.eval₂ (RingHom.id Complex) (Units.mk0 u hu)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.cast_one, pow_one, Units.val_mk0] using
      LaurentPolynomial.eval₂_T_n (RingHom.id Complex) (Units.mk0 u hu) 1
  · simpa only [Nat.cast_one, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0] using
      LaurentPolynomial.eval₂_T_neg_n (RingHom.id Complex) (Units.mk0 u hu) 1
  · simpa only [Nat.cast_ofNat, Units.val_inv_eq_inv_val, Units.val_mk0] using
      LaurentPolynomial.eval₂_T_neg_n (RingHom.id Complex) (Units.mk0 u hu) 2

private theorem specialize_correction_functional {I : Type} (u : Complex) (hu : u ≠ 0)
    (dH dyy dxy : I →₀ Nat) (f : MvPolynomial I LaurentCoefficients) :
    let R := LaurentCoefficients
    let evalAt := LaurentPolynomial.eval₂ (RingHom.id Complex) (Units.mk0 u hu)
    ((u ^ 2) • (MvPolynomial.lcoeff Complex dH + MvPolynomial.lcoeff Complex dyy) -
      u • MvPolynomial.lcoeff Complex dxy) (MvPolynomial.map evalAt f) =
      evalAt (((LaurentPolynomial.T 1 : R) ^ 2 •
        (MvPolynomial.lcoeff R dH + MvPolynomial.lcoeff R dyy) -
          (LaurentPolynomial.T 1 : R) • MvPolynomial.lcoeff R dxy) f) := by
  let R := LaurentCoefficients
  let evalAt := LaurentPolynomial.eval₂ (RingHom.id Complex) (Units.mk0 u hu)
  have hT : evalAt (LaurentPolynomial.T 1) = u := (specialize_powers u hu).1
  change u ^ 2 * ((MvPolynomial.map evalAt f).coeff dH + (MvPolynomial.map evalAt f).coeff dyy) -
    u * (MvPolynomial.map evalAt f).coeff dxy =
    evalAt ((LaurentPolynomial.T 1 : R) ^ 2 * (f.coeff dH + f.coeff dyy) -
      LaurentPolynomial.T 1 * f.coeff dxy)
  simp only [MvPolynomial.coeff_map, map_sub, map_add, map_mul, map_pow, hT]

private theorem specialize_smul {I : Type} (ev : LaurentCoefficients →+* Complex)
    (a : LaurentCoefficients) (f : MvPolynomial I LaurentCoefficients) :
    MvPolynomial.map ev (a • f) = ev a • MvPolynomial.map ev f := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]

private theorem span_specialize_pair {I : Type} (ev : LaurentCoefficients →+* Complex)
    (a b : MvPolynomial I LaurentCoefficients) :
    let S := ({a} : Set (MvPolynomial I LaurentCoefficients)) ∪ {b}
    let map : MvPolynomial I LaurentCoefficients →+* MvPolynomial I Complex :=
      MvPolynomial.map ev
    Submodule.span Complex (map '' (Submodule.span LaurentCoefficients S : Set _)) =
      Submodule.span Complex ({map a} : Set _) ⊔ Submodule.span Complex ({map b} : Set _) := by
  intro S map
  rw [← Submodule.span_union]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    refine Submodule.span_induction (p := fun g _ =>
      map g ∈ Submodule.span Complex (({map a} : Set _) ∪ {map b})) ?_ ?_ ?_ ?_ hf
    · intro g hg
      rcases hg with hg | hg
      · rw [Set.mem_singleton_iff.mp hg]
        exact Submodule.subset_span (Set.mem_union_left _ (Set.mem_singleton _))
      · rw [Set.mem_singleton_iff.mp hg]
        exact Submodule.subset_span (Set.mem_union_right _ (Set.mem_singleton _))
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro g h _ _ hg hh
      rw [map_add]
      exact Submodule.add_mem _ hg hh
    · intro r g _ hg
      change MvPolynomial.map ev (r • g) ∈ _
      rw [specialize_smul]
      exact Submodule.smul_mem _ _ hg
  · apply Submodule.span_le.mpr
    intro g hg
    apply Submodule.subset_span
    rcases hg with hg | hg
    · exact ⟨a, Submodule.subset_span (Set.mem_union_left _ (Set.mem_singleton _)),
        (Set.mem_singleton_iff.mp hg).symm⟩
    · exact ⟨b, Submodule.subset_span (Set.mem_union_right _ (Set.mem_singleton _)),
        (Set.mem_singleton_iff.mp hg).symm⟩

theorem ObstructionAtEveryNonzeroComplexSpecialization : (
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
let End := Fock →ₗ[R] Fock
let tPower := _root_.CreationPolynomialFockRealization.1
let middle : _root_.Fin 3 := 1
let completeAtNode (j : _root_.Fin 3) (m : _root_.Nat) : Fock :=
  if h : 0 < m then create (j, ⟨m, h⟩) else 1
let shift (j : _root_.Fin 3) (k : _root_.Nat) : R :=
  if j = middle then
    _root_.Finset.sum (_root_.Finset.range (k + 1)) (fun b => tPower (2 * (b : _root_.Int) - (k : _root_.Int)))
  else if k ≤ 1 then 1 else 0
let substitute (a : I) : _root_.Polynomial Fock :=
  _root_.Finset.sum (_root_.Finset.range (a.2.val + 1)) (fun k =>
    _root_.Polynomial.C (shift a.1 k • completeAtNode a.1 (a.2.val - k)) * _root_.Polynomial.X ^ k)
let q (k : _root_.Nat) : End :=
  _root_.LinearMap.comp (_root_.LinearMap.restrictScalars R (_root_.Polynomial.lcoeff Fock k))
    (_root_.AlgHom.toLinearMap (_root_.MvPolynomial.aeval substitute))
let qAlt : End := _root_.LinearMap.comp (q 1) (q 1) - q 2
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
let dH : I →₀ _root_.Nat := _root_.Finsupp.single (1, 2) 1
let dyy : I →₀ _root_.Nat := _root_.Finsupp.single (1, 1) 2
let dxy : I →₀ _root_.Nat :=
  _root_.Finsupp.single (0, 1) 1 + _root_.Finsupp.single (1, 1) 1
∀ (u : _root_.Complex) (hu : u ≠ 0),
  let evalAt : R →+* _root_.Complex :=
    _root_.LaurentPolynomial.eval₂ (_root_.RingHom.id _root_.Complex) (_root_.Units.mk0 u hu)
  letI : _root_.Algebra R _root_.Complex := _root_.RingHom.toAlgebra evalAt
  let FockAt := _root_.MvPolynomial I _root_.Complex
  let specialize : Fock →+* FockAt := _root_.MvPolynomial.map evalAt
  let coords := _root_.AlgEquiv.toLinearEquiv
    (_root_.MvPolynomial.algebraTensorAlgEquiv (σ := I) R _root_.Complex)
  let sigmaAt : FockAt →ₗ[_root_.Complex] FockAt :=
    _root_.LinearMap.comp (_root_.LinearEquiv.toLinearMap coords)
      (_root_.LinearMap.comp (_root_.LinearMap.baseChange _root_.Complex sigma)
        (_root_.LinearEquiv.toLinearMap (_root_.LinearEquiv.symm coords)))
  let xAt := specialize x
  let yAt := specialize y
  let zAt := specialize z
  let HAt := specialize H
  let EAt := yAt ^ 2 - HAt
  let vAAt := xAt * zAt
  let vBAt := fun c : _root_.Complex =>
    xAt * yAt + yAt * zAt + u⁻¹ • HAt + c • EAt
  let w := sigmaAt vAAt
  let LAt : FockAt →ₗ[_root_.Complex] _root_.Complex :=
    (u ^ 2) • (_root_.MvPolynomial.lcoeff _root_.Complex dH +
      _root_.MvPolynomial.lcoeff _root_.Complex dyy) -
      u • _root_.MvPolynomial.lcoeff _root_.Complex dxy
  let WAt := fun c : _root_.Complex =>
    _root_.Submodule.span _root_.Complex ({vAAt} : _root_.Set FockAt) ⊔
      _root_.Submodule.span _root_.Complex ({vBAt c} : _root_.Set FockAt)
  let sourceSpanAt := fun thetaScale : _root_.Int =>
    _root_.Submodule.span _root_.Complex
      (_root_.Set.image (fun f : Fock => specialize f) (W₂ thetaScale : _root_.Set Fock))
  let fails := fun U : _root_.Submodule _root_.Complex FockAt =>
    ¬ (∀ f ∈ U, sigmaAt f ∈ U)
  let actualReading := fun (thetaScale : _root_.Int) (cLaurent : R) (c : _root_.Complex) =>
    specialize (prescribed thetaScale A) = vAAt ∧
    specialize (prescribed thetaScale B) = specialize (vB cLaurent) ∧
    specialize (vB cLaurent) = vBAt c ∧
    sourceSpanAt thetaScale = WAt c ∧
    fails (sourceSpanAt thetaScale)
  specialize vA = vAAt ∧
  specialize (sigma vA) = w ∧
  w = xAt * zAt - u⁻¹ • (xAt * yAt + yAt * zAt) + (u⁻¹) ^ 2 • HAt + EAt ∧
  LAt vAAt = 0 ∧ LAt w = 2 ∧
  (∀ c : _root_.Complex, LAt (vBAt c) = 0 ∧ fails (WAt c)) ∧
  actualReading 1 1 1 ∧ actualReading 2 (T 1) u
) :=
(by
  intro R I Fock T create p h complete e A B edges lines depth choices word
    gaussianOne phi tableaux theta mixedTheta weight spreading completeWord
    contribution prescribed arcLength ordered Matching W₂ x y z H E vA vB
    End tPower middle completeAtNode shift substitute q qAlt rows d transpose
    pSchur qSchur sigma dH dyy dxy u hu evalAt FockAt specialize coords
    sigmaAt xAt yAt zAt HAt EAt vAAt vBAt w LAt WAt sourceSpanAt fails actualReading

  -- Xiao, §3, Lemma 1, Steps 1–3. Nge §3.6.2, Step 7(d), printed p. 90
  -- (arXiv:2302.09354v2, PDF p. 108) displays θ(t)φ(t²)t⁻ˡ. The worked
  -- alternating example prints t⁻² + 2 + 2t² + t⁴, whereas its displayed
  -- t·φ(t²)·t⁻⁴ expands to t⁻³ + 2t⁻¹ + 2t + t³. For the repeated
  -- middle line, θ=t and the depth is 1, giving c=1 or c=t respectively.
  -- Both actual source spans come from the registered matching theorem.
  have workedA : prescribed 2 A = vA := ActualPrescribedMatchingVectors.2.1

  -- §4, Lemma 2, Step 3. The contraction supplier uses the earlier
  -- presentation of the disjoint matching. Its sole choice is mixed, so
  -- the corrected mixed tableau factor 1 makes the two sums agree.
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
  -- The registered Schur identity puts the supplier's inverse-series
  -- coefficient into the ordinary creation coordinates used by L.
  have schurE : e middle = E := TwoBoxCreationSchurIdentity
  have sourceImage : sigma contractionA =
      vA - T (-1) • (x * y + y * z) + T (-2) • H + e middle :=
    ContractionsAndBraidImage.2.2.2
  rw [sameA, workedA, schurE] at sourceImage

  -- §5, Steps 1–3. Use the Laurent certificate with the same full
  -- exponent vectors. The commutation of L with evaluation transports
  -- its values, and tensor coordinates identify the specialized operator
  -- with the scalar extension on each 1 ⊗ f.
  let L : Fock →ₗ[R] R := (T 1) ^ 2 • (MvPolynomial.lcoeff R dH +
    MvPolynomial.lcoeff R dyy) - T 1 • MvPolynomial.lcoeff R dxy
  obtain ⟨_, _, certA, certW, _, _, _, _, _, certB, _, _⟩ :=
    CoefficientCertificateOfNoninvariance
  have onA : L vA = 0 := certA
  have onW : L (sigma vA) = 2 := certW
  have onB (c : R) : L (vB c) = 0 := (certB c).1
  have functional (f : Fock) : LAt (specialize f) = evalAt (L f) :=
    specialize_correction_functional u hu dH dyy dxy f
  have powers : evalAt (T 1) = u ∧ evalAt (T (-1)) = u⁻¹ ∧
      evalAt (T (-2)) = (u⁻¹) ^ 2 := specialize_powers u hu
  obtain ⟨atT, atInv, atInvSq⟩ := powers
  have mappedA : specialize vA = vAAt := map_mul specialize x z
  have mappedE : specialize E = EAt := by
    change specialize (y ^ 2 - H) = (specialize y) ^ 2 - specialize H
    rw [map_sub, map_pow]
  have mapScalar (r : R) (f : Fock) :
      specialize (r • f) = evalAt r • specialize f := specialize_smul evalAt r f
  have mappedB (c : R) : specialize (vB c) = vBAt (evalAt c) := by
    change specialize (x * y + y * z + T (-1) • H + c • E) = _
    simp only [map_add, map_mul, mapScalar, atInv, mappedE, vBAt, xAt, yAt, zAt, HAt]
  have operator : sigmaAt (specialize vA) = specialize (sigma vA) :=
    specialize_operator evalAt sigma vA
  have mappedImage : specialize (sigma vA) = w := by
    rw [← operator, mappedA]
  have imageFormula : w = xAt * zAt - u⁻¹ • (xAt * yAt + yAt * zAt) +
      (u⁻¹) ^ 2 • HAt + EAt := by
    rw [← mappedImage, sourceImage]
    simp only [map_add, map_sub, map_mul, mapScalar, atInv, atInvSq, mappedE, mappedA,
      vAAt, xAt, yAt, zAt, HAt]
  have onAtA : LAt vAAt = 0 := by rw [← mappedA, functional, onA, map_zero]
  have onAtW : LAt w = 2 := by rw [← mappedImage, functional, onW, map_ofNat]
  have onAtB (c : Complex) : LAt (vBAt c) = 0 := by
    have hLift : evalAt (LaurentPolynomial.C c) = c :=
      LaurentPolynomial.eval₂_C (RingHom.id Complex) (Units.mk0 u hu) c
    rw [← hLift, ← mappedB, functional, onB, map_zero]

  have allC (c : Complex) : LAt (vBAt c) = 0 ∧ fails (WAt c) := by
    refine ⟨onAtB c, ?_⟩
    have inKernel : WAt c ≤ LinearMap.ker LAt := by
      change Submodule.span Complex ({vAAt} : Set FockAt) ⊔
        Submodule.span Complex ({vBAt c} : Set FockAt) ≤ LinearMap.ker LAt
      refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro f rfl
        exact LinearMap.mem_ker.mpr onAtA
      · rintro f rfl
        exact LinearMap.mem_ker.mpr (onAtB c)
    have inSpan : vAAt ∈ WAt c := by
      have hLe : Submodule.span Complex ({vAAt} : Set FockAt) ≤ WAt c := le_sup_left
      exact hLe (Submodule.subset_span (Set.mem_singleton vAAt))
    intro preserves
    have vanishes : LAt w = 0 := LinearMap.mem_ker.mp (inKernel (preserves vAAt inSpan))
    rw [onAtW] at vanishes
    exact two_ne_zero vanishes

  -- For the actual source, specialize the entire Laurent submodule.
  -- Span induction and the two mapped generators identify its complex span.
  have reading (s : Int) (cR : R) (c : Complex) (hc : evalAt cR = c)
      (ha : prescribed s A = vA) (hb : prescribed s B = vB cR)
      (hs : W₂ s = Submodule.span R ({vA} : Set Fock) ⊔
        Submodule.span R ({vB cR} : Set Fock)) : actualReading s cR c := by
    have hMappedB : specialize (vB cR) = vBAt c := (mappedB cR).trans (congrArg vBAt hc)
    have hSpan : sourceSpanAt s = WAt c := by
      change Submodule.span Complex ((fun f : Fock => specialize f) '' (W₂ s : Set Fock)) =
        Submodule.span Complex ({vAAt} : Set FockAt) ⊔
          Submodule.span Complex ({vBAt c} : Set FockAt)
      rw [hs, ← Submodule.span_union, ← mappedA, ← hMappedB]
      exact span_specialize_pair evalAt vA (vB cR)
    exact ⟨(congrArg specialize ha).trans mappedA, congrArg specialize hb,
      hMappedB, hSpan, hSpan ▸ (allC c).2⟩
  exact ⟨mappedA, mappedImage, imageFormula, onAtA, onAtW, allC,
    reading 1 1 1 (map_one evalAt) ActualPrescribedMatchingVectors.1.1
      ActualPrescribedMatchingVectors.1.2.1 ActualPrescribedMatchingVectors.1.2.2.1,
    reading 2 (T 1) u atT workedA
      ActualPrescribedMatchingVectors.2.2.1 ActualPrescribedMatchingVectors.2.2.2.1⟩)

import FockCounterexample.InheritedActionNecessaryCondition
import FockCounterexample.ActualPrescribedMatchingVectors
import FockCounterexample.CoefficientCertificateOfNoninvariance

set_option maxHeartbeats 2000000

-- Adapted from the checked ScalarExtensionConnection.lean translation
-- artifact. Intertwining uses linearity and coefficient mapping.
private lemma fullObstruction_extend_apply {I R K : Type*}
    [CommSemiring R] [CommSemiring K] (toK : R →+* K)
    (op : Module.End R (MvPolynomial I R)) (f : MvPolynomial I R) :
    (Module.Basis.constr (MvPolynomial.basisMonomials I K) K
      (fun a => MvPolynomial.map toK (op (MvPolynomial.monomial a 1))))
      (MvPolynomial.map toK f) = MvPolynomial.map toK (op f) := by
  have mapScalar (r : R) (g : MvPolynomial I R) :
      MvPolynomial.map toK (r • g) = toK r • MvPolynomial.map toK g := by
    simp [MvPolynomial.smul_eq_C_mul]
  have onBasis (a : I →₀ Nat) :
      (Module.Basis.constr (MvPolynomial.basisMonomials I K) K
        (fun b => MvPolynomial.map toK (op (MvPolynomial.monomial b 1))))
        (MvPolynomial.monomial a 1) =
          MvPolynomial.map toK (op (MvPolynomial.monomial a 1)) :=
    Module.Basis.constr_basis (MvPolynomial.basisMonomials I K) K
      (fun b => MvPolynomial.map toK (op (MvPolynomial.monomial b 1))) a
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial a r =>
    have asScalar : (MvPolynomial.monomial a r : MvPolynomial I R) =
        r • MvPolynomial.monomial a 1 := by
      simp [MvPolynomial.smul_monomial]
    simp only [asScalar, mapScalar, map_smul, MvPolynomial.map_monomial, map_one, onBasis]

theorem FullObstructionToTheConjecturedInheritedAction : (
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
let Matching (n : _root_.Nat) := { M : _root_.SimpleGraph.Subgraph (⊤ : _root_.SimpleGraph (_root_.Fin (2 * n))) //
  _root_.SimpleGraph.Subgraph.IsPerfectMatching M ∧
    (∀ a b c d : _root_.Fin (2 * n), a < b → b < c → c < d →
      ¬ (_root_.SimpleGraph.Subgraph.Adj M a c ∧ _root_.SimpleGraph.Subgraph.Adj M b d)) }
let W₂ := fun thetaScale : _root_.Int =>
  _root_.Submodule.span R
    {v : Fock | ∃ (M : Matching 2) (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4),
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
let completeGenerator (j : _root_.Fin 3) (m : _root_.Nat) : Fock :=
  if h : 0 < m then create (j, ⟨m, h⟩) else 1
let shift (j : _root_.Fin 3) (k : _root_.Nat) : R :=
  if j = middle then
    _root_.Finset.sum (_root_.Finset.range (k + 1)) (fun b => tPower (2 * (b : _root_.Int) - (k : _root_.Int)))
  else if k ≤ 1 then 1 else 0
let substitute (a : I) : _root_.Polynomial Fock :=
  _root_.Finset.sum (_root_.Finset.range (a.2.val + 1)) (fun k =>
    _root_.Polynomial.C (shift a.1 k • completeGenerator a.1 (a.2.val - k)) * _root_.Polynomial.X ^ k)
let q (k : _root_.Nat) : End :=
  _root_.LinearMap.comp
    (_root_.LinearMap.restrictScalars R (_root_.Polynomial.lcoeff Fock k))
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
let W (c : R) :=
  _root_.Submodule.span R ({vA} : _root_.Set Fock) ⊔
    _root_.Submodule.span R ({vB c} : _root_.Set Fock)
let K := _root_.RatFunc _root_.Complex
let toK : R →+* K :=
  _root_.LaurentPolynomial.eval₂ _root_.RatFunc.C
    (_root_.Units.mk0 (_root_.RatFunc.X : K) _root_.RatFunc.X_ne_zero)
let F (n : _root_.Nat) := _root_.MvPolynomial (_root_.Fin (2 * n - 1) × _root_.PNat) R
let FK (n : _root_.Nat) := _root_.MvPolynomial (_root_.Fin (2 * n - 1) × _root_.PNat) K
let degree (n : _root_.Nat) :=
  _root_.CreationPolynomialFockRealization.2.2.2.2.2.1 (2 * n - 1) n
let extendSpan {n : _root_.Nat} (U : _root_.Submodule R (F n)) : _root_.Submodule K (FK n) :=
  _root_.Submodule.span K
    (_root_.Set.image (fun f : F n => _root_.MvPolynomial.map toK f) (U : _root_.Set (F n)))
let extendOp {n : _root_.Nat} (op : _root_.Module.End R (F n)) : _root_.Module.End K (FK n) :=
  _root_.Module.Basis.constr (_root_.MvPolynomial.basisMonomials
    (_root_.Fin (2 * n - 1) × _root_.PNat) K) K
    (fun a => _root_.MvPolynomial.map toK (op (_root_.MvPolynomial.monomial a 1)))
let fails (U : _root_.Submodule R Fock) : Prop :=
  ¬ (_root_.Submodule.map sigma U ≤ U)
let failsAfterExtension (U : _root_.Submodule R Fock) : Prop :=
  ¬ (_root_.Submodule.map (extendOp (n := 2) sigma) (extendSpan (n := 2) U) ≤
    extendSpan (n := 2) U)
let noCompatibleRestriction (U : _root_.Submodule R Fock) : Prop :=
  ¬ ∃ lift : _root_.Module.End R U,
    _root_.LinearMap.comp (_root_.Submodule.subtype U) lift =
      _root_.LinearMap.comp sigma (_root_.Submodule.subtype U)
let refutesUniversalPreservation (U : _root_.Submodule R Fock) : Prop :=
  ∀ (vectors : (n : _root_.Nat) → Matching n → degree n)
    (operators : (n : _root_.Nat) → _root_.Fin (2 * n - 1) → _root_.Module.End R (F n)),
    let spans (n : _root_.Nat) : _root_.Submodule R (F n) :=
      _root_.Submodule.span R (_root_.Set.range (fun m : Matching n => (vectors n m).val))
    spans 2 = U → operators 2 1 = sigma →
      (¬ ∀ n : _root_.Nat, 1 ≤ n → ∀ i : _root_.Fin (2 * n - 1),
        _root_.Submodule.map (operators n i) (spans n) ≤ spans n) ∧
      (¬ ∀ n : _root_.Nat, 1 ≤ n → ∀ i : _root_.Fin (2 * n - 1),
        _root_.Submodule.map (extendOp (operators n i)) (extendSpan (spans n)) ≤
          extendSpan (spans n))
let obstructsPrescribedSpan (thetaScale : _root_.Int) : Prop :=
  let U := W₂ thetaScale
  fails U ∧ failsAfterExtension U ∧ noCompatibleRestriction U ∧ refutesUniversalPreservation U
(∀ c : R, fails (W c) ∧ failsAfterExtension (W c)) ∧
  obstructsPrescribedSpan 1 ∧ obstructsPrescribedSpan 2
) :=
(by
  intro R I Fock T create p h complete e edges lines depth choices word gaussianOne
    phi tableaux theta mixedTheta weight spreading completeWord contribution prescribed
    arcLength ordered Matching W₂ x y z H E vA vB End tPower middle completeGenerator shift
    substitute q qAlt rows d transpose pSchur qSchur sigma W K toK F FK degree extendSpan
    extendOp fails failsAfterExtension noCompatibleRestriction refutesUniversalPreservation
    obstructsPrescribedSpan

  -- English v2 §5, Steps 1–3. The registered certificate gives the full
  -- ordinary-creation coefficient test, including value 2 on sigma vA
  -- over both coefficient rings. Its contraction supplier uses the actual
  -- positive adjacent relations and the transpose in the source operator.
  have witnessOutside (c : R) :
      sigma vA ∉ W c ∧ MvPolynomial.map toK (sigma vA) ∉ extendSpan (n := 2) (W c) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, certificateForAll, _, _⟩ :=
      CoefficientCertificateOfNoninvariance
    obtain ⟨_, _, _, outside, _, outsideExtended⟩ := certificateForAll c
    exact ⟨outside, outsideExtended⟩

  -- Make explicit the operator identification implicit in the manuscript's
  -- scalar extension. The reviewed operator is K-linear on the full
  -- creation-monomial basis. The adapter matches its action on the image
  -- of vA over the exact Laurent-to-rational coefficient map.
  have extendedImage :
      extendOp (n := 2) sigma (MvPolynomial.map toK vA) =
        MvPolynomial.map toK (sigma vA) :=
    fullObstruction_extend_apply toK sigma vA
  have uniform (c : R) : fails (W c) ∧ failsAfterExtension (W c) := by
    have inSpan : vA ∈ W c := by
      change vA ∈ Submodule.span R ({vA} : Set Fock) ⊔
        Submodule.span R ({vB c} : Set Fock)
      exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton vA))
    have inExtendedSpan : MvPolynomial.map toK vA ∈ extendSpan (n := 2) (W c) :=
      Submodule.subset_span ⟨vA, inSpan, rfl⟩
    obtain ⟨outside, outsideExtended⟩ := witnessOutside c
    constructor
    · intro preserves
      exact outside (preserves (Submodule.mem_map_of_mem inSpan))
    · intro preserves
      rw [← extendedImage] at outsideExtended
      exact outsideExtended (preserves (Submodule.mem_map_of_mem inExtendedSpan))

  -- Nge §3.6.2(7d), printed p. 90 / PDF p. 108, displays theta(t) phi(t²)
  -- t^(-ell). Its alternating worked example has theta=t, ell=4 and
  -- phi=1+2t+2t²+t³. The displayed rule gives t^(-3)+2t^(-1)+2t+t³;
  -- the simplified line gives t^(-2)+2+2t²+t⁴, using theta(t²).
  -- English v2 §3 Step 3 replaces the earlier worked-only reading with
  -- both actual four-point spans. The arbitrary c certificate covers both.
  have literalSpan : W₂ 1 = W 1 := ActualPrescribedMatchingVectors.1.2.2.1
  have workedSpan : W₂ 2 = W (T 1) := ActualPrescribedMatchingVectors.2.2.2.1

  -- In English §1, equation (1) encodes the necessary preservation in
  -- Nge §3.1 (printed p. 80) for Conjecture 3.6.4 (printed p. 91).
  -- Specialize each hypothetical universal claim at n=2 and the middle
  -- node, whose zero-based index is 1. The actual span and operator
  -- identifications are precisely the equalities used in this step.
  have refutes (U : Submodule R Fock) (overLaurent : fails U)
      (overRational : failsAfterExtension U) : refutesUniversalPreservation U := by
    intro vectors operators spans spanAtTwo operatorAtMiddle
    constructor
    · intro allPreserve
      have atTwo := allPreserve 2 (by decide) (1 : Fin 3)
      rw [operatorAtMiddle, spanAtTwo] at atTwo
      exact overLaurent atTwo
    · intro allPreserve
      have atTwo := allPreserve 2 (by decide) (1 : Fin 3)
      rw [operatorAtMiddle, spanAtTwo] at atTwo
      exact overRational atTwo

  have finish (scale : Int) (c : R) (spanEq : W₂ scale = W c)
      (necessary : (∃ lift : Module.End R (W c),
        (W c).subtype.comp lift = sigma.comp (W c).subtype) →
          Submodule.map sigma (W c) ≤ W c) : obstructsPrescribedSpan scale := by
    -- Apply the introductory restriction implication at the evaluated
    -- matching span and the source operator, then transport along spanEq.
    obtain ⟨overLaurent, overRational⟩ := uniform c
    have noRestriction : noCompatibleRestriction (W c) := fun h => overLaurent (necessary h)
    change fails (W₂ scale) ∧ failsAfterExtension (W₂ scale) ∧
      noCompatibleRestriction (W₂ scale) ∧ refutesUniversalPreservation (W₂ scale)
    rw [spanEq]
    exact ⟨overLaurent, overRational, noRestriction, refutes (W c) overLaurent overRational⟩

  exact ⟨uniform,
    finish 1 1 literalSpan InheritedActionNecessaryCondition.2.1,
    finish 2 (T 1) workedSpan InheritedActionNecessaryCondition.2.2⟩)

#print axioms FullObstructionToTheConjecturedInheritedAction

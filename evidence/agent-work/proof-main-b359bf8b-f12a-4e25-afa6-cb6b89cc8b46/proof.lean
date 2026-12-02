by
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
    finish 2 (T 1) workedSpan InheritedActionNecessaryCondition.2.2⟩

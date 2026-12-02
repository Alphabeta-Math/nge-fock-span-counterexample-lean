by
  intro R Fock T create p h complete e A B edges lines depth choices word
    gaussianOne phi tableaux theta mixedTheta weight spreading completeWord
    contribution prescribed arcLength ordered Matching W₂ x y z H E vA vB
    degreeTwo realizes

  -- Alphabeta Math, reviewed English v2, §3, Lemma 1, Steps 1–3.
  -- The registered marked-cross proof computes the sole choice for A, the
  -- two mixed choices for B, and the repeated-middle choice of depth 1.
  -- Nge §3.6.2, item 7(d), printed p. 90 / PDF p. 108 displays
  -- θ(t)φ(t²)t⁻ˡ. Its alternating example simplifies to t⁻² + 2 + 2t² + t⁴,
  -- although substituting in φ alone gives t⁻³ + 2t⁻¹ + 2t + t³.
  -- The marked-cross result evaluates both gradings, with coefficients 1
  -- and T 1 on the alternating vector, and identifies that vector with E.
  have checked := FourEndpointMarkedCrossConfigurations
  have he : e 1 = E := checked.2.2.2.1.2.2.2.2.2.1
  obtain ⟨hA₁, hB₁, hA₂, hB₂⟩ := checked.2.2.2.2
  have evalA₁ : prescribed 1 A = vA := hA₁
  have evalA₂ : prescribed 2 A = vA := hA₂
  have convertB (scale : Int) (c : R)
      (hv : prescribed scale B = x * y + y * z + T (-1) • H + c • e 1) :
      prescribed scale B = vB c :=
    hv.trans (congrArg (fun alternating => x * y + y * z + T (-1) • H +
      c • alternating) he)
  have evalB₁ := convertB 1 1 hB₁
  have evalB₂ := convertB 2 (T 1) hB₂

  have exhaustive (M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Fin 4))) :
      (M.IsPerfectMatching ∧ (∀ a b c d : Fin 4, a < b → b < c → c < d →
        ¬ (M.Adj a c ∧ M.Adj b d))) ↔ (M.edgeSet = edges A ∨ M.edgeSet = edges B) := by
    change _ ↔ (M.edgeSet = {Sym2.mk 0 1, Sym2.mk 2 3} ∨
      M.edgeSet = {Sym2.mk 1 2, Sym2.mk 0 3})
    rw [Set.pair_comm (Sym2.mk 1 2) (Sym2.mk 0 3)]
    exact FourEndpointCrossinglessMatchings M

  -- The manuscript works with the two drawn matchings. To apply its
  -- exhaustion to the Lean generating set, show that a graph edge set
  -- determines its arc list in Nge §3.6.1 item 1's shorter-arc/left-to-right order.
  have orderedA : ordered A := by decide
  have orderedB : ordered B := by decide
  have orientedEdge {a b : Fin 4 × Fin 4} (ha : a.1 < a.2) (hb : b.1 < b.2)
      (heq : Sym2.mk a.1 a.2 = Sym2.mk b.1 b.2) : a = b := by
    rcases Sym2.mk_eq_mk_iff.mp heq with hab | hab
    · exact hab
    · rw [hab] at ha
      exact (not_lt_of_ge hb.le ha).elim
  have uniqueArcs (a b : Fin 2 → Fin 4 × Fin 4) (ha : ordered a) (hb : ordered b)
      (hs : edges a = edges b) : a = b := by
    obtain ⟨ha₀, ha₁, hao⟩ := ha
    obtain ⟨hb₀, hb₁, hbo⟩ := hb
    have orientation (u : Fin 4 × Fin 4) (hu : u.1 < u.2)
        (hm : Sym2.mk u.1 u.2 ∈ edges b) : u = b 0 ∨ u = b 1 := by
      change Sym2.mk u.1 u.2 ∈ {Sym2.mk (b 0).1 (b 0).2, Sym2.mk (b 1).1 (b 1).2} at hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      exact hm.imp (orientedEdge hu hb₀) (orientedEdge hu hb₁)
    have h₀ : a 0 = b 0 ∨ a 0 = b 1 := orientation (a 0) ha₀ (hs ▸ Set.mem_insert _ _)
    have h₁ : a 1 = b 0 ∨ a 1 = b 1 :=
      orientation (a 1) ha₁ (hs ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
    · rw [h₀, h₁] at hao
      omega
    · funext i
      fin_cases i
      · exact h₀
      · exact h₁
    · rw [h₀, h₁] at hao
      omega
    · rw [h₀, h₁] at hao
      omega

  -- Realize each displayed pair as a spanning subgraph. The strict ends
  -- exclude the diagonal, so the reverse exhaustion implication applies.
  have edgeSetWitness (arcs : Fin 2 → Fin 4 × Fin 4) (ho : ordered arcs) :
      ∃ M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Fin 4)), M.edgeSet = edges arcs := by
    let G := SimpleGraph.fromEdgeSet (edges arcs)
    let M := SimpleGraph.toSubgraph (G := (⊤ : SimpleGraph (Fin 4))) G le_top
    refine ⟨M, ?_⟩
    change (SimpleGraph.fromEdgeSet (edges arcs)).edgeSet = edges arcs
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
    refine Set.disjoint_left.mpr ?_
    intro s hs hd
    change s ∈ {Sym2.mk (arcs 0).1 (arcs 0).2, Sym2.mk (arcs 1).1 (arcs 1).2} at hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact ho.1.ne (Sym2.mk_isDiag_iff.mp hd)
    · exact ho.2.1.ne (Sym2.mk_isDiag_iff.mp hd)

  obtain ⟨MA, hMA⟩ := edgeSetWitness A orderedA
  obtain ⟨MB, hMB⟩ := edgeSetWitness B orderedB
  let mA : Matching := ⟨MA, (exhaustive MA).2 (Or.inl hMA)⟩
  let mB : Matching := ⟨MB, (exhaustive MB).2 (Or.inr hMB)⟩

  -- Use the realized Fock grading on the five registered Schur vectors.
  -- Their displayed vacuum factor is 1 in the polynomial realization.
  let model := CreationPolynomialFockRealization
  have schurDegree (i : Fin 5) :
      (![x * z, x * y, y * z, H, E] : Fin 5 → Fock) i ∈ degreeTwo := by
    have hm := (model.2.2.2.2.2.property.2.2.2.2.2.1 i).2
    change (![x * z * 1, x * y * 1, y * z * 1, H * 1, E * 1] : Fin 5 → Fock) i ∈
      degreeTwo at hm
    simpa only [mul_one] using hm

  -- The set equality exhibits both generators and exhausts every admissible
  -- input to the prescribed sum. The degree assertion then follows by span.
  have finish (scale : Int) (c : R) (ha : prescribed scale A = vA)
      (hb : prescribed scale B = vB c) : realizes scale c := by
    let generators : Set Fock :=
      {v | ∃ (M : Matching) (arcs : Fin 2 → Fin 4 × Fin 4),
        edges arcs = M.val.edgeSet ∧ ordered arcs ∧ v = prescribed scale arcs}
    have hg : generators = ({vA} : Set Fock) ∪ {vB c} := by
      ext v
      change (∃ (M : Matching) (arcs : Fin 2 → Fin 4 × Fin 4),
        edges arcs = M.val.edgeSet ∧ ordered arcs ∧ v = prescribed scale arcs) ↔
        v ∈ ({vA} : Set Fock) ∪ {vB c}
      simp only [Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨M, arcs, hedges, ho, rfl⟩
        rcases (exhaustive M.val).1 M.property with hA | hB
        · exact Or.inl ((congrArg (prescribed scale)
            (uniqueArcs arcs A ho orderedA (hedges.trans hA))).trans ha)
        · exact Or.inr ((congrArg (prescribed scale)
            (uniqueArcs arcs B ho orderedB (hedges.trans hB))).trans hb)
      · rintro (rfl | rfl)
        · exact ⟨mA, A, hMA.symm, orderedA, ha.symm⟩
        · exact ⟨mB, B, hMB.symm, orderedB, hb.symm⟩
    have hspan : W₂ scale =
        Submodule.span R ({vA} : Set Fock) ⊔ Submodule.span R ({vB c} : Set Fock) := by
      change Submodule.span R generators = _
      rw [hg, Submodule.span_union]
    refine ⟨ha, hb, hspan, ?_⟩
    change Submodule.span R generators ≤ degreeTwo
    rw [hg]
    apply Submodule.span_le.mpr
    intro v hv
    simp only [Set.mem_union, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact schurDegree 0
    · exact degreeTwo.add_mem
        (degreeTwo.add_mem (degreeTwo.add_mem (schurDegree 1) (schurDegree 2))
          (degreeTwo.smul_mem (T (-1)) (schurDegree 3)))
        (degreeTwo.smul_mem c (schurDegree 4))

  exact ⟨finish 1 1 evalA₁ evalB₁, finish 2 (T 1) evalA₂ evalB₂⟩

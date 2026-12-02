by
  intro R I Fock End tPower create middle complete shift substitute q qAlt y H rows d
    transpose pSchur qSchur sigma x z E vA T vB W literalSpan workedSpan necessary
  -- English v2 §1: a restriction through inclusion sends each member of
  -- the submodule back into it. Take a preimage of an element of the image
  -- and evaluate the commuting equality at that preimage.
  have preserves (M : Type) [AddCommGroup M] [Module R M]
      (U : Submodule R M) (op : Module.End R M) : necessary U op := by
    rintro ⟨lift, commutes⟩ image hImage
    obtain ⟨preimage, hPreimage, hImageEq⟩ := Submodule.mem_map.mp hImage
    let u : U := ⟨preimage, hPreimage⟩
    have hCommutes : (lift u : M) = op preimage :=
      congrArg (fun f : U →ₗ[R] M => f u) commutes
    rw [← hImageEq, ← hCommutes]
    exact (lift u).property
  -- Nge's printed p. 90 displays θ(t)φ(t²)t^(-ℓ), giving c = 1
  -- when θ = t, φ = 1 and ℓ = 1. The worked alternating simplification
  -- uses θ(t²), giving c = t for the same data (English v2 §3, Step 3).
  -- Apply the implication to both evaluated spans and the source sum for
  -- Σ_(2,2). ActualPrescribedMatchingVectors identifies the two source
  -- spans with these evaluated spans in the final obstruction.
  exact ⟨preserves, preserves Fock literalSpan sigma, preserves Fock workedSpan sigma⟩

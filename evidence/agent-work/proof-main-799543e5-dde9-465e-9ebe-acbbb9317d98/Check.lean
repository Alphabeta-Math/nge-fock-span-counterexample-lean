import Mathlib.Basic.Complex.Basic
import MackeyDiagrams.AlgebraDot

noncomputable def OrdinaryAdjunctionCupAndCap : (∀ {U : Type*} [Group U] {H G : Subgroup U} (α : MackeyDiagrams.ConjEmbedding H G),
  let I := MackeyDiagrams.Biset.induction α
  let D := MackeyDiagrams.Biset.restriction α
  let DI := MackeyDiagrams.Biset.tensor D I
  let ID := MackeyDiagrams.Biset.tensor I D
  { maps :
      MackeyDiagrams.Biset.Hom Complex (MackeyDiagrams.Biset.regular H) DI ×
      MackeyDiagrams.Biset.Hom Complex ID (MackeyDiagrams.Biset.regular G) ×
      ((DI.carrier →₀ Complex) ≃ₗ[Complex] (G →₀ Complex)) //
    (∀ (h : H) (c : Complex),
      maps.1.toLinearMap (Finsupp.single h c) =
        Finsupp.single (MackeyDiagrams.Biset.pair D I (α.toHom h) 1) c) ∧
    (∀ (x y : G) (c : Complex),
      maps.2.1.toLinearMap (Finsupp.single (MackeyDiagrams.Biset.pair I D x y) c) =
        Finsupp.single (x * y) c) ∧
    (∀ (x y : G) (c : Complex),
      maps.2.2 (Finsupp.single (MackeyDiagrams.Biset.pair D I x y) c) =
        Finsupp.single (x * y) c) ∧
    (∀ (g : H × H) (z : DI.carrier →₀ Complex),
      maps.2.2 (MackeyDiagrams.Biset.actLinear Complex DI g z) =
        Finsupp.lmapDomain Complex Complex
          (fun x : G => α.toHom g.1 * x * (α.toHom g.2)⁻¹) (maps.2.2 z)) }) :=
(fun {U} _ {H G} α => by
  -- Xiao, Cups and caps, pinned article lines 490–501. Linearize the balanced
  -- group-biset tensors to model the tensor products over the middle group algebras.
  let I := MackeyDiagrams.Biset.induction α
  let D := MackeyDiagrams.Biset.restriction α
  let DI := MackeyDiagrams.Biset.tensor D I
  let identify : (DI.carrier →₀ Complex) ≃ₗ[Complex] (G →₀ Complex) :=
    Finsupp.domLCongr (MackeyDiagrams.Generator.mixedEquiv α α)
  refine ⟨⟨MackeyDiagrams.Generator.ordinaryCup Complex α,
    MackeyDiagrams.Generator.multiplicationCap Complex α, identify⟩, ?_, ?_, ?_, ?_⟩
  -- The unit sends h to the class of (α(h), 1).
  · intro h c
    change (MackeyDiagrams.Generator.ordinaryCup Complex α).toLinearMap _ = _
    unfold MackeyDiagrams.Generator.ordinaryCup
    rw [MackeyDiagrams.Biset.Hom.ofFunction_single]
  -- The counit multiplies the two entries of the balanced pair.
  · intro x y c
    change (MackeyDiagrams.Generator.multiplicationCap Complex α).toLinearMap _ = _
    unfold MackeyDiagrams.Generator.multiplicationCap
    rw [MackeyDiagrams.Biset.Hom.ofFunction_single]
    rfl
  -- Lift multiplication on the restriction–induction carrier to the group basis.
  · intro x y c
    rw [show identify = Finsupp.domLCongr (R := Complex)
      (MackeyDiagrams.Generator.mixedEquiv α α) from rfl, Finsupp.domLCongr_single]
    rfl
  -- Associativity gives equivariance on balanced representatives, and
  -- finite-support linearity extends it to every element.
  · intro g z
    have basisEquivariance (b : DI.carrier) :
        MackeyDiagrams.Generator.mixedEquiv α α (MackeyDiagrams.Biset.act DI g b) =
          α.toHom g.1 * MackeyDiagrams.Generator.mixedEquiv α α b * (α.toHom g.2)⁻¹ := by
      refine Quotient.inductionOn b (fun (p : G × G) => ?_)
      change (α.toHom g.1 * p.1 * (1 : G)⁻¹) *
          (1 * p.2 * (α.toHom g.2)⁻¹) =
        α.toHom g.1 * (p.1 * p.2) * (α.toHom g.2)⁻¹
      simp [mul_assoc]
    have linearEquivariance :
        identify.toLinearMap.comp (MackeyDiagrams.Biset.actLinear Complex DI g) =
          (Finsupp.lmapDomain Complex Complex
            (fun x : G => α.toHom g.1 * x * (α.toHom g.2)⁻¹)).comp identify.toLinearMap := by
      apply Finsupp.lhom_ext
      intro b c
      simp only [LinearMap.comp_apply, MackeyDiagrams.Biset.actLinear_single,
        LinearEquiv.coe_coe, identify, Finsupp.domLCongr_single, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, basisEquivariance]
    exact LinearMap.congr_fun linearEquivariance z)

#print axioms OrdinaryAdjunctionCupAndCap

#check MackeyDiagrams.Generator.ordinaryCup
#check MackeyDiagrams.Generator.multiplicationCap
#check MackeyDiagrams.Generator.mixedEquiv
#check MackeyDiagrams.Biset.Hom.ofFunction_single
#check MackeyDiagrams.Biset.actLinear_single
#print axioms MackeyDiagrams.Generator.ordinaryCup
#print axioms MackeyDiagrams.Generator.multiplicationCap
#print axioms MackeyDiagrams.Generator.mixedEquiv
#print axioms MackeyDiagrams.Biset.Hom.ofFunction_single
#print axioms MackeyDiagrams.Biset.actLinear_single

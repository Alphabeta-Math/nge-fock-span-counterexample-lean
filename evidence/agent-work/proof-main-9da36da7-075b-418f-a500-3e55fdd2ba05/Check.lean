import Mathlib.Basic.Complex.Basic
import MackeyDiagrams.AlgebraDot

set_option maxHeartbeats 2000000

/-!
Ian Xiao's linear-dot prescription (pinned manuscript, lines 462–475) is
implemented by indexing the finite support by eligible dots. Their
intertwining gives the centralizer witness α⁻¹ d β under the two
representative hypotheses.

The owner evaluates the finite diagrams on single basis vectors. In Lean we
convert the owner's support-list sums to finset sums and use linearity to
extend those evaluations to the entire group algebra. For the down strand we
invert each supported group element before multiplying on the left, keeping
its original scalar coefficient.
-/

noncomputable def EligibleLinearGroupDotLabel : (∀ {U : Type _} [Group U] {H G : Subgroup U}
  (a b : MackeyDiagrams.ConjEmbedding H G)
  (c : Finsupp (MackeyDiagrams.Dot a b) Complex),
  Σ label : MonoidAlgebra Complex G,
  Σ up : MackeyDiagrams.Diagram Complex (MackeyDiagrams.Word.up a) (MackeyDiagrams.Word.up b),
  { down : MackeyDiagrams.Diagram Complex
      (MackeyDiagrams.Word.down a) (MackeyDiagrams.Word.down b) //
    label = Finset.sum c.support (fun d => MonoidAlgebra.single d.element (c d)) ∧
    (∀ d ∈ c.support,
      (∀ h : H, a.toHom h * d.element = d.element * b.toHom h) ∧
      (∀ α β : U,
        (∀ h : H, (a.toHom h : U) = α * (h : U) * α⁻¹) →
        (∀ h : H, (b.toHom h : U) = β * (h : U) * β⁻¹) →
        ∃ z ∈ Subgroup.centralizer (H : Set U), (d.element : U) = α * z * β⁻¹)) ∧
    (∀ x : MonoidAlgebra Complex G,
      up.eval.toLinearMap x.coeff = (x * label).coeff) ∧
    (∀ x : MonoidAlgebra Complex G,
      down.eval.toLinearMap x.coeff =
        (Finset.sum c.support
          (fun d => c d • (MonoidAlgebra.single d.element⁻¹ 1 * x))).coeff) }) :=
(fun {U} [Group U] {H G} a b c => by
  let label : MonoidAlgebra Complex G :=
    Finset.sum c.support (fun d => MonoidAlgebra.single d.element (c d))
  let up := MackeyDiagrams.Diagram.linearUpDot c
  let down := MackeyDiagrams.Diagram.linearDownDot c
  refine ⟨label, up, down, rfl, ?_, ?_, ?_⟩
  · intro d _
    refine ⟨d.intertwines, ?_⟩
    intro α β hα hβ
    refine ⟨α⁻¹ * (d.element : U) * β, ?_, by group⟩
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have hd := congrArg (fun g : G => (g : U)) (d.intertwines ⟨h, hh⟩)
    change (a.toHom ⟨h, hh⟩ : U) * (d.element : U) =
      (d.element : U) * (b.toHom ⟨h, hh⟩ : U) at hd
    rw [hα, hβ] at hd
    change h * (α⁻¹ * (d.element : U) * β) =
      (α⁻¹ * (d.element : U) * β) * h
    calc
      _ = α⁻¹ * ((α * h * α⁻¹) * (d.element : U)) * β := by group
      _ = α⁻¹ * ((d.element : U) * (β * h * β⁻¹)) * β := by rw [hd]
      _ = _ := by group
  · let coeffs : MonoidAlgebra Complex G ≃ₗ[Complex] Finsupp G Complex :=
      MonoidAlgebra.coeffLinearEquiv Complex
    let right : Finsupp G Complex →ₗ[Complex] Finsupp G Complex :=
      coeffs.toLinearMap.comp ((LinearMap.mulRight Complex label).comp coeffs.symm.toLinearMap)
    have basis (g : G) :
        up.eval.toLinearMap (Finsupp.single g 1) = right (Finsupp.single g 1) := by
      change (MackeyDiagrams.Diagram.linearUpDot c).eval.toLinearMap
        (Finsupp.single g 1) = coeffs (MonoidAlgebra.single g 1 * label)
      rw [MackeyDiagrams.Diagram.eval_linearUpDot_single, Finset.sum_map_toList]
      dsimp only [label]
      rw [Finset.mul_sum, map_sum]
      simp only [MonoidAlgebra.single_mul_single, one_mul,
        Finsupp.smul_single_one, coeffs, MonoidAlgebra.coeffLinearEquiv_apply,
        MonoidAlgebra.coeff_single]
    have h : up.eval.toLinearMap = right := by
      apply Finsupp.lhom_ext
      intro g r
      rw [← Finsupp.smul_single_one, LinearMap.map_smul, LinearMap.map_smul, basis]
    intro x
    rw [h]
    rfl
  · let inverseTerms : MonoidAlgebra Complex G :=
      Finset.sum c.support (fun d => MonoidAlgebra.single d.element⁻¹ (c d))
    let coeffs : MonoidAlgebra Complex G ≃ₗ[Complex] Finsupp G Complex :=
      MonoidAlgebra.coeffLinearEquiv Complex
    let left : Finsupp G Complex →ₗ[Complex] Finsupp G Complex :=
      coeffs.toLinearMap.comp
        ((LinearMap.mulLeft Complex inverseTerms).comp coeffs.symm.toLinearMap)
    have basis (g : G) :
        down.eval.toLinearMap (Finsupp.single g 1) = left (Finsupp.single g 1) := by
      change (MackeyDiagrams.Diagram.linearDownDot c).eval.toLinearMap
        (Finsupp.single g 1) = coeffs (inverseTerms * MonoidAlgebra.single g 1)
      rw [MackeyDiagrams.Diagram.eval_linearDownDot_single, Finset.sum_map_toList]
      dsimp only [inverseTerms]
      rw [Finset.sum_mul, map_sum]
      simp only [MonoidAlgebra.single_mul_single, mul_one,
        Finsupp.smul_single_one, coeffs, MonoidAlgebra.coeffLinearEquiv_apply,
        MonoidAlgebra.coeff_single]
    have h : down.eval.toLinearMap = left := by
      apply Finsupp.lhom_ext
      intro g r
      rw [← Finsupp.smul_single_one, LinearMap.map_smul, LinearMap.map_smul, basis]
    intro x
    rw [h]
    change (inverseTerms * x).coeff = _
    dsimp only [inverseTerms]
    rw [Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    rw [← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one])

#check MackeyDiagrams.Dot.intertwines
#check MackeyDiagrams.Diagram.eval_linearUpDot_single
#check MackeyDiagrams.Diagram.eval_linearDownDot_single
#print axioms MackeyDiagrams.Dot.intertwines
#print axioms MackeyDiagrams.Diagram.eval_linearUpDot_single
#print axioms MackeyDiagrams.Diagram.eval_linearDownDot_single
#print axioms EligibleLinearGroupDotLabel

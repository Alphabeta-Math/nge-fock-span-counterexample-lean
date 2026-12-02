import Mathlib.Basic.Complex.Basic
import MackeyDiagrams.AlgebraDot

noncomputable def TwoStrandGroupAlgebraProjectors : Prop :=
  let S := Equiv.Perm (Fin 2)
  let H : Subgroup S := ⊥
  let G : Subgroup S := ⊤
  let a : MackeyDiagrams.ConjEmbedding H G :=
    MackeyDiagrams.ConjEmbedding.ofConjugator (1 : S) (fun _ => Subgroup.mem_top _)
  let s : G := ⟨Equiv.swap (0 : Fin 2) (1 : Fin 2), Subgroup.mem_top _⟩
  let A := MonoidAlgebra Complex G
  let swap : A := MonoidAlgebra.single s 1
  let half : Complex := 1 / 2
  let ePlus : A := half • (1 + swap)
  let eMinus : A := half • (1 - swap)
  let symmetric : Submodule Complex A := Submodule.span Complex {ePlus}
  let alternating : Submodule Complex A := Submodule.span Complex {eMinus}
  ePlus + eMinus = 1 ∧
  ePlus * eMinus = 0 ∧
  ePlus * ePlus = ePlus ∧
  eMinus * eMinus = eMinus ∧
  (∃ basis : Module.Basis (Fin 2) Complex A, basis 0 = 1 ∧ basis 1 = swap) ∧
  LinearMap.range (LinearMap.mulRight Complex ePlus) = symmetric ∧
  LinearMap.range (LinearMap.mulRight Complex eMinus) = alternating ∧
  IsCompl symmetric alternating ∧
  (∀ x : A, (x ∈ symmetric ↔ x * swap = x) ∧ (x ∈ alternating ↔ x * swap = -x)) ∧
  (∀ (h : H) (x : A), x ∈ symmetric ∨ x ∈ alternating →
    x * MonoidAlgebra.single (MackeyDiagrams.ConjEmbedding.toHom a h) 1 = x) ∧
  (∃ d : MackeyDiagrams.Dot a a, MackeyDiagrams.Dot.element d = s ∧
    let identity := Finsupp.single (MackeyDiagrams.Dot.id a) half
    let positive := MackeyDiagrams.Diagram.linearUpDot (identity + Finsupp.single d half)
    let negative := MackeyDiagrams.Diagram.linearUpDot (identity - Finsupp.single d half)
    ∀ x : A,
      MackeyDiagrams.Biset.Hom.toLinearMap (MackeyDiagrams.Diagram.eval positive)
        (MonoidAlgebra.coeff x) = MonoidAlgebra.coeff (x * ePlus) ∧
      MackeyDiagrams.Biset.Hom.toLinearMap (MackeyDiagrams.Diagram.eval negative)
        (MonoidAlgebra.coeff x) = MonoidAlgebra.coeff (x * eMinus))

#print axioms TwoStrandGroupAlgebraProjectors

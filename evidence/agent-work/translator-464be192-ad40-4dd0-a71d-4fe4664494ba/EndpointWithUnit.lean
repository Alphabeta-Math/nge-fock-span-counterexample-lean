import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.LinearAlgebra.Basis.Defs

theorem InheritedActionNecessaryCondition : (
let R := LaurentPolynomial Complex
let Node := fun n : PNat => Fin (2 * n.val - 1)
let degree := CreationPolynomialFockRealization.2.2.2.2.2.1
let Fock := fun n : PNat => ↥(degree (2 * n.val - 1) n.val)
let CrossinglessMatching := fun n : PNat =>
  { M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Fin (2 * n.val))) //
    SimpleGraph.Subgraph.IsPerfectMatching M ∧
      (∀ a b c d : Fin (2 * n.val), a < b → b < c → c < d →
        ¬ (SimpleGraph.Subgraph.Adj M a c ∧ SimpleGraph.Subgraph.Adj M b d)) }
∀ (prescribedVector : (n : PNat) → CrossinglessMatching n → Fock n)
  (sigma : (n : PNat) → Node n → Module.End R (Fock n)) (A : Rˣ),
  let W := fun n : PNat => Submodule.span R (Set.range (prescribedVector n))
  let u := fun (n : PNat) (i : Node n) => FreeAlgebra.ι R i
  let a : R := A
  let aInv : R := ↑(A⁻¹ : Rˣ)
  let loopValue := -(a ^ 2 + aInv ^ 2)
  let relations := fun (n : PNat) (x y : FreeAlgebra R (Node n)) =>
    (∃ i : Node n, x = u n i * u n i ∧ y = loopValue • u n i) ∨
    (∃ i j : Node n, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      x = u n i * u n j * u n i ∧ y = u n i) ∨
    (∃ i j : Node n, (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
      x = u n i * u n j ∧ y = u n j * u n i)
  let TL := fun n : PNat => RingQuot (relations n)
  let braidImage := fun (n : PNat) (i : Node n) =>
    RingQuot.mkAlgHom R (relations n) (a • u n i + aInv • (1 : FreeAlgebra R (Node n)))
  (∀ n : PNat, ∃ rho : TL n →ₐ[R] Module.End R (W n),
    ∀ (i : Node n) (v : W n),
      ((rho (braidImage n i) v : W n) : Fock n) = sigma n i (v : Fock n)) →
  ∀ (n : PNat) (i : Node n), Submodule.map (sigma n i) (W n) ≤ W n
) := by
  intro R Node degree Fock CrossinglessMatching prescribedVector sigma A
    W u a aInv loopValue relations TL braidImage inherited n i
  obtain ⟨rho, compatible⟩ := inherited n
  rintro _ ⟨v, hv, rfl⟩
  rw [← compatible i ⟨v, hv⟩]
  exact (rho _ ⟨v, hv⟩).property

#print axioms InheritedActionNecessaryCondition

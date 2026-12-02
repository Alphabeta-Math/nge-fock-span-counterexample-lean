import FockCounterexample.CreationPolynomialFockRealization
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.RingQuot
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Basis.Defs

noncomputable def InheritedActionNecessaryCondition : Prop :=
  by
    classical
    exact
      let R := LaurentPolynomial Complex
      let Node := fun n : PNat => Fin (2 * n.val - 1)
      let Point := fun n : PNat => Fin (2 * n.val)
      let F := fun n : PNat => MvPolynomial (Node n × PNat) R
      let degree := fun n : PNat =>
        CreationPolynomialFockRealization.2.2.2.2.2.1 (2 * n.val - 1) n.val
      let create := fun n : PNat => CreationPolynomialFockRealization.2.2.1 (2 * n.val - 1)
      let tPower := CreationPolynomialFockRealization.1
      let Matching := fun n : PNat =>
        { M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Point n)) //
          SimpleGraph.Subgraph.IsPerfectMatching M ∧
            (∀ a b c d : Point n, a < b → b < c → c < d →
              ¬ (SimpleGraph.Subgraph.Adj M a c ∧ SimpleGraph.Subgraph.Adj M b d)) }
      let adjacent := fun (n : PNat) (i j : Node n) =>
        i.val + 1 = j.val ∨ j.val + 1 = i.val
      let complete := fun (n : PNat) (i : Node n) (k : Int) =>
        if h : 0 < k.toNat then create n (i, ⟨k.toNat, h⟩)
        else if k = 0 then (1 : F n) else 0
      let q := fun (n : PNat) (i : Node n) (k : Int) =>
        if k < 0 then (0 : Module.End R (F n)) else
          let shift := fun a : Node n × PNat =>
            Finset.sum (Finset.range (a.2.val + 1)) fun s =>
              let c : R :=
                if i = a.1 then
                  Finset.sum (Finset.range (s + 1)) fun j => tPower (2 * (j : Int) - s)
                else if s = 0 ∨ (adjacent n i a.1 ∧ s = 1) then 1 else 0
              Polynomial.monomial s (c • complete n a.1 ((a.2.val : Int) - s))
          LinearMap.comp
            (LinearMap.restrictScalars R (Polynomial.lcoeff (R := F n) k.toNat))
            (AlgHom.toLinearMap (MvPolynomial.aeval shift))
      let schur := fun (n : PNat) (h : Int → Module.End R (F n)) (shape : YoungDiagram) =>
        let rows := Fin shape.rowLens.length
        Finset.sum (Finset.univ : Finset (Equiv.Perm rows)) fun σ =>
          ((Equiv.Perm.sign σ : Intˣ) : Int) •
            List.prod (List.ofFn (fun r : rows => h ((shape.rowLen r : Int) - r.val + (σ r).val)))
      let pSchur := fun (n : PNat) (i : Node n) (shape : YoungDiagram) =>
        schur n (fun k => LinearMap.mulLeft R (complete n i k)) shape (1 : F n)
      let durfee := fun (shape : YoungDiagram) =>
        Finset.sup shape.cells (fun b => if b.1 = b.2 then b.1 + 1 else 0)
      let statistic := fun (shape : YoungDiagram) =>
        let d := durfee shape
        (Finset.card (Finset.filter (fun b => b.1 < d ∧ d ≤ b.2) shape.cells) : Int) -
        Finset.card (Finset.filter (fun b => d ≤ b.1 ∧ b.2 < d) shape.cells) + d
      let sigma := fun (n : PNat) (i : Node n) =>
        Finset.sum (Finset.range (n.val + 1)) fun k =>
          Finset.sum (Finset.univ : Finset (Nat.Partition k)) fun p =>
            let shape := YoungDiagram.ofPartition p
            let d := statistic shape
            let c : R := (if Even d then 1 else -1) * tPower (-d)
            c • LinearMap.comp (LinearMap.mulLeft R (pSchur n i shape))
              (schur n (q n i) (YoungDiagram.transpose shape))
      let arcs := fun (n : PNat) (M : Matching n) =>
        Finset.filter (fun a : Point n × Point n =>
          a.1 < a.2 ∧ SimpleGraph.Subgraph.Adj M.val a.1 a.2) Finset.univ
      let crosses := fun (n : PNat) (a : Point n × Point n) (i : Node n) =>
        a.1.val ≤ i.val ∧ i.val < a.2.val
      let marks := fun (n : PNat) (M : Matching n) =>
        Finset.filter (fun f : (↥(arcs n M)) → Node n => ∀ a, crosses n a.val (f a))
          Finset.univ
      let profile := fun (n : PNat) (M : Matching n) (f : (↥(arcs n M)) → Node n)
          (i : Node n) =>
        Finset.card (Finset.filter (fun a => f a = i) Finset.univ)
      let profiles := fun (n : PNat) (M : Matching n) =>
        Finset.image (profile n M) (marks n M)
      let fiber := fun (n : PNat) (M : Matching n) (m : Node n → Nat) =>
        Finset.filter (fun f => profile n M f = m) (marks n M)
      let heightSum := fun (n : PNat) (M : Matching n) (m : Node n → Nat) =>
        Finset.sup (fiber n M m) fun f =>
          Finset.sum (Finset.univ : Finset (↥(arcs n M))) fun a =>
            Finset.card (Finset.filter (fun b : Point n × Point n =>
              a.val.1 < b.1 ∧ b.2 < a.val.2 ∧ crosses n b (f a)) (arcs n M))
      let theta := fun (shape : YoungDiagram) =>
        let Cell := ↥shape.cells
        let Filling := Cell → Fin shape.card
        Finset.sum (Finset.filter (fun T : Filling =>
          Function.Bijective T ∧
            (∀ a b : Cell, a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a < T b) ∧
            (∀ a b : Cell, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b))
          Finset.univ) fun T =>
            tPower (Finset.sum (Finset.univ : Finset Cell) fun a =>
              if ∃ b : Cell, (T b).val = (T a).val + 1 ∧ a.val.1 < b.val.1
              then ((T a).val : Int) + 1 else 0)
      let gaussianAtTSquared := fun (y z : Nat) =>
        Finset.sum (Finset.range (z * (y - z) + 1)) fun k =>
          Finset.sum (Finset.filter (fun p : Nat.Partition k =>
            p.parts.card ≤ z ∧ (∀ u ∈ p.parts, u ≤ y - z)) Finset.univ) fun _ =>
              tPower (2 * (k : Int))
      ∀ (countingFenceFactors : (n : PNat) → Matching n → (Node n → Nat) → List (Nat × Nat)),
        (∀ (n : PNat) (M : Matching n) (m : Node n → Nat), m ∈ profiles n M →
          (∀ yz ∈ countingFenceFactors n M m, yz.2 ≤ yz.1) ∧
            List.prod (List.map (fun yz => Nat.choose yz.1 yz.2) (countingFenceFactors n M m)) =
              (fiber n M m).card) →
        let prescribedVector := fun (n : PNat) (M : Matching n) =>
          Finset.sum (profiles n M) fun m =>
            let B : R := if n.val = 2 then 1 else
              List.prod (List.map (fun yz => gaussianAtTSquared yz.1 yz.2) (countingFenceFactors n M m))
            (B * tPower (-(heightSum n M m : Int))) •
              Finset.sum (Finset.univ : Finset ((i : Node n) → Nat.Partition (m i))) fun p =>
                Finset.prod (Finset.univ : Finset (Node n)) fun i =>
                  let shape := YoungDiagram.ofPartition (p i)
                  theta shape • pSchur n i shape
        let W := fun n : PNat =>
          Submodule.comap (Submodule.subtype (degree n))
            (Submodule.span R (Set.range (prescribedVector n)))
        let incl := fun n : PNat =>
          LinearMap.comp (Submodule.subtype (degree n)) (Submodule.subtype (W n))
        (∃ A : Rˣ,
          let a : R := A
          let aInv : R := ↑(A⁻¹ : Rˣ)
          let loopValue := -(a ^ 2 + aInv ^ 2)
          let u := fun (n : PNat) (i : Node n) => FreeAlgebra.ι R i
          let relations := fun (n : PNat) (x y : FreeAlgebra R (Node n)) =>
            (∃ i : Node n, x = u n i * u n i ∧ y = loopValue • u n i) ∨
            (∃ i j : Node n, adjacent n i j ∧ x = u n i * u n j * u n i ∧ y = u n i) ∨
            (∃ i j : Node n, (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
              x = u n i * u n j ∧ y = u n j * u n i)
          ∀ n : PNat, ∃ rho : RingQuot (relations n) →ₐ[R] Module.End R (W n),
            ∀ (i : Node n) (v : W n),
              let braidImage := RingQuot.mkAlgHom R (relations n)
                (a • u n i + aInv • (1 : FreeAlgebra R (Node n)))
              incl n (rho braidImage v) = sigma n i (incl n v)) →
        ∀ (n : PNat) (i : Node n),
          Submodule.map (sigma n i) (LinearMap.range (incl n)) ≤ LinearMap.range (incl n)

#print axioms InheritedActionNecessaryCondition

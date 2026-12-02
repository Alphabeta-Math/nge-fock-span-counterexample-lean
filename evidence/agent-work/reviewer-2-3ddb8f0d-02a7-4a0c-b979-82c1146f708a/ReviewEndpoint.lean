import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Order.Interval.Finset.Fin
import FockCounterexample.EligibleLinearGroupDotLabel
import Proofs.OneSidedTableauCosetRepresentatives


def reviewedEndpoint : Prop :=
  let q : _root_.Polynomial _root_.Int := _root_.Polynomial.X
  let invCount {m h : _root_.Nat} (word : _root_.Fin m → _root_.Fin h) : _root_.Nat :=
    _root_.Finset.card (_root_.Finset.filter
      (fun ij : _root_.Fin m × _root_.Fin m => ij.1 < ij.2 ∧ word ij.2 < word ij.1)
      _root_.Finset.univ)
  let originWords (m h : _root_.Nat) (sizes : _root_.Fin h → _root_.Nat) :
      _root_.Finset (_root_.Fin m → _root_.Fin h) :=
    _root_.Finset.filter
      (fun word => ∀ a : _root_.Fin h,
        _root_.Finset.card (_root_.Finset.filter
          (fun i : _root_.Fin m => word i = a) _root_.Finset.univ) = sizes a)
      _root_.Finset.univ
  let multinomial (m h : _root_.Nat) (sizes : _root_.Fin h → _root_.Nat) :=
    _root_.Finset.sum (originWords m h sizes) (fun word => q ^ invCount word)
  let gaussian (y z : _root_.Nat) :=
    multinomial y 2 (_root_.Fin.cases z (fun _ : _root_.Fin 1 => y - z))
  let qFactorial (r : _root_.Nat) :=
    _root_.Finset.prod (_root_.Finset.range r) (fun a =>
      _root_.Finset.sum (_root_.Finset.range (a + 1)) (fun b => q ^ b))
  let rectangle (y z : _root_.Nat) :
      _root_.Finset (_root_.Fin z → _root_.Fin (y - z + 1)) :=
    _root_.Finset.filter
      (fun rows => ∀ i j : _root_.Fin z, i ≤ j → rows j ≤ rows i)
      _root_.Finset.univ
  (∀ (m h : _root_.Nat) (sizes : _root_.Fin h → _root_.Nat),
    _root_.Finset.sum _root_.Finset.univ sizes = m →
    let cumulativeSize (a : _root_.Fin h) := _root_.Finset.sum (_root_.Finset.Iic a) sizes
    let block (a : _root_.Fin h) : _root_.Set (_root_.Fin m) :=
      { i | _root_.Finset.sum (_root_.Finset.Iio a) sizes ≤ i.val ∧ i.val < cumulativeSize a }
    letI : _root_.MulAction (_root_.Equiv.Perm (_root_.Fin m)) (_root_.Set (_root_.Fin m)) :=
      _root_.Set.mulActionSet
    let P : _root_.Subgroup (_root_.Equiv.Perm (_root_.Fin m)) :=
      _root_.iInf (fun a => _root_.MulAction.stabilizer (_root_.Equiv.Perm (_root_.Fin m)) (block a))
    let Word := ↥(originWords m h sizes)
    let coset := _root_.QuotientGroup.rightRel P
    (∃ rep : Word → _root_.Equiv.Perm (_root_.Fin m),
      (∀ word : Word,
        (∀ i : _root_.Fin m, rep word i ∈ block (word.val i)) ∧
        invCount (rep word).toFun = invCount word.val ∧
        (∀ w : _root_.Equiv.Perm (_root_.Fin m), coset (rep word) w →
          invCount (rep word).toFun ≤ invCount w.toFun ∧
          (invCount w.toFun = invCount (rep word).toFun → w = rep word))) ∧
      (∀ w : _root_.Equiv.Perm (_root_.Fin m), ∃! word : Word, coset (rep word) w)) ∧
    qFactorial m = multinomial m h sizes *
      _root_.Finset.prod _root_.Finset.univ (fun a => qFactorial (sizes a)) ∧
    multinomial m h sizes =
      _root_.Finset.prod _root_.Finset.univ (fun a => gaussian (cumulativeSize a) (sizes a))) ∧
  (∀ y z : _root_.Nat, z ≤ y →
    gaussian y z =
      _root_.Finset.sum (rectangle y z) (fun rows =>
        q ^ _root_.Finset.sum _root_.Finset.univ (fun i => (rows i).val)))

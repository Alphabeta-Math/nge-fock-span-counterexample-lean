import Mathlib.Basic.Complex.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Units
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace FockCounterexample.AllSizeSource

open scoped Classical

universe u

def Mode := {e : _root_.Nat // e = 1 ∨ e = 2}

def Mode.displayed : Mode := ⟨1, Or.inl rfl⟩

def Mode.worked : Mode := ⟨2, Or.inr rfl⟩

abbrev Point (n : _root_.Nat) := _root_.Fin (2 * n)

abbrev Node (n : _root_.Nat) := _root_.Fin (2 * n - 1)

/-- Points and columns are indexed from zero. -/
def Matching (n : _root_.Nat) := {c : Point n → Point n //
  _root_.Function.Involutive c ∧ (∀ a, c a ≠ a) ∧
    ∀ a b, ¬ (a < b ∧ b < c a ∧ c a < c b)}

abbrev Arc {n : _root_.Nat} (c : Matching n) := {a : Point n // a < c.val a}

abbrev covers {n : _root_.Nat} (c : Matching n) (v : Arc c) (j : Node n) : Prop :=
  v.val.val ≤ j.val ∧ j.val < (c.val v.val).val

noncomputable def interval {n : _root_.Nat} (c : Matching n) (v : Arc c) :
    _root_.Finset (Node n) :=
  _root_.Finset.filter (covers c v) _root_.Finset.univ

abbrev below {n : _root_.Nat} (c : Matching n) (w v : Arc c) : Prop :=
  v.val < w.val ∧ c.val w.val < c.val v.val

noncomputable def children {n : _root_.Nat} (c : Matching n) (v : Arc c) :
    _root_.Finset (Arc c) :=
  _root_.Finset.filter (fun w : Arc c =>
    below c w v ∧ ¬ ∃ u : Arc c, below c w u ∧ below c u v) _root_.Finset.univ

abbrev direct {n : _root_.Nat} (c : Matching n) (v : Arc c) (j : Node n) : Prop :=
  covers c v j ∧ ¬ ∃ w : Arc c, below c w v ∧ covers c w j

noncomputable def content {n : _root_.Nat} (c : Matching n)
    (α : Arc c → Node n) (j : Node n) : _root_.Nat :=
  (_root_.Finset.filter (fun v : Arc c => α v = j) _root_.Finset.univ).card

noncomputable def contents {n : _root_.Nat} (c : Matching n) :
    _root_.Finset (Node n → _root_.Nat) :=
  (_root_.Finset.filter (fun α : Arc c → Node n => ∀ v, covers c v (α v))
    _root_.Finset.univ).image (content c)

noncomputable def subtreeSize {n : _root_.Nat} (c : Matching n) (v : Arc c) : _root_.Nat :=
  (_root_.Finset.filter (fun w : Arc c => w = v ∨ below c w v) _root_.Finset.univ).card

noncomputable def surplus {n : _root_.Nat} (c : Matching n)
    (k : Node n → _root_.Nat) (v : Arc c) : _root_.Nat :=
  (_root_.Finset.sum (interval c v) k) - subtreeSize c v

noncomputable def height {n : _root_.Nat} (c : Matching n) (j : Node n) : _root_.Nat :=
  (_root_.Finset.filter (fun v : Arc c => covers c v j) _root_.Finset.univ).card

noncomputable def strictPairs {n : _root_.Nat} (c : Matching n) : _root_.Nat :=
  (_root_.Finset.filter (fun p : Arc c × Arc c => below c p.2 p.1) _root_.Finset.univ).card

noncomputable def depth {n : _root_.Nat} (c : Matching n) (k : Node n → _root_.Nat) :
    _root_.Int :=
  (_root_.Finset.sum _root_.Finset.univ (fun j : Node n =>
    (k j : _root_.Int) * (height c j : _root_.Int))) - (n : _root_.Int) -
      (strictPairs c : _root_.Int)

/-- A child role is labeled by its left column. Unused columns have multiplicity zero. -/
noncomputable def multiplicity {n : _root_.Nat} (c : Matching n) (k : Node n → _root_.Nat)
    (v : Arc c) (j : Node n) : _root_.Nat :=
  (if direct c v j then k j else 0) +
    _root_.Finset.sum ((children c v).filter (fun w => w.val.val = j.val)) (surplus c k)

noncomputable def originWords {n : _root_.Nat} (c : Matching n) (k : Node n → _root_.Nat)
    (v : Arc c) : _root_.Finset (_root_.Fin (surplus c k v + 1) → Node n) :=
  _root_.Finset.filter (fun ω : _root_.Fin (surplus c k v + 1) → Node n =>
    ∀ j : Node n, (_root_.Finset.filter (fun a => ω a = j) _root_.Finset.univ).card =
      multiplicity c k v j) _root_.Finset.univ

noncomputable def inversionCount {n m : _root_.Nat} (ω : _root_.Fin m → Node n) :
    _root_.Nat :=
  (_root_.Finset.filter
    (fun p : _root_.Fin m × _root_.Fin m => p.1 < p.2 ∧ ω p.2 < ω p.1)
    _root_.Finset.univ).card

noncomputable def localGaussian {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (c : Matching n) (k : Node n → _root_.Nat) (v : Arc c) (z : K) : K :=
  _root_.Finset.sum (originWords c k v) (fun ω => z ^ inversionCount ω)

noncomputable def phi {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (c : Matching n) (k : Node n → _root_.Nat) (z : K) : K :=
  _root_.Finset.prod _root_.Finset.univ (fun v : Arc c => localGaussian c k v z)

abbrev PaidWordTuple {n : _root_.Nat} (c : Matching n) (k : Node n → _root_.Nat) :=
  (v : Arc c) → ↥(originWords c k v)

/-- Closing endpoints give left-to-right postorder in the interval forest. -/
noncomputable def postorder {n : _root_.Nat} (c : Matching n) : _root_.List (Arc c) :=
  (_root_.Finset.univ : _root_.Finset (Arc c)).toList.mergeSort
    (fun v w => @_root_.Decidable.decide (c.val v.val ≤ c.val w.val) inferInstance)

/-- Each stored list consists of the assigned color followed by the ordered surplus. -/
noncomputable def paidPostorder {n : _root_.Nat} (c : Matching n) (k : Node n → _root_.Nat)
    (words : PaidWordTuple c k) : Arc c → _root_.List (Node n) :=
  (postorder c).foldl (fun outputs v =>
    let word := (words v).val
    let colors := _root_.List.ofFn (fun i : _root_.Fin (surplus c k v + 1) =>
      let j := word i
      let earlier := (_root_.Finset.filter (fun a => a < i ∧ word a = j)
        _root_.Finset.univ).card
      let queue :=
        if direct c v j then _root_.List.replicate (k j) j
        else
          match (children c v).toList.find? (fun w => @_root_.Decidable.decide (w.val.val = j.val) inferInstance) with
          | some w => (outputs w).tail
          | none => []
      queue[earlier]?)
    _root_.Function.update outputs v (colors.filterMap (fun color => color)))
    (fun _ => [])

noncomputable def tableaux (μ : _root_.YoungDiagram) :
    _root_.Finset (_root_.Fin μ.card ≃ ↥μ.cells) :=
  _root_.Finset.filter (fun T : _root_.Fin μ.card ≃ ↥μ.cells =>
    ∀ x y : ↥μ.cells,
      ((x.val.1 = y.val.1 ∧ x.val.2 < y.val.2) ∨
        (x.val.2 = y.val.2 ∧ x.val.1 < y.val.1)) → T.symm x < T.symm y)
    _root_.Finset.univ

noncomputable def majorIndex (μ : _root_.YoungDiagram)
    (T : _root_.Fin μ.card ≃ ↥μ.cells) : _root_.Nat :=
  _root_.Finset.sum (_root_.Finset.filter (fun a : _root_.Fin μ.card =>
    ∃ b : _root_.Fin μ.card, b.val = a.val + 1 ∧ (T a).val.1 < (T b).val.1)
    _root_.Finset.univ) (fun a => a.val + 1)

noncomputable def theta {K : Type u} [_root_.CommRing K] (μ : _root_.YoungDiagram)
    (z : K) : K :=
  _root_.Finset.sum (tableaux μ) (fun T => z ^ majorIndex μ T)

abbrev Creator (n : _root_.Nat) := Node n × _root_.PNat

abbrev P (K : Type u) [_root_.CommSemiring K] (n : _root_.Nat) := _root_.MvPolynomial (Creator n) K

def degreeSlice (K : Type u) [_root_.CommRing K] (n d : _root_.Nat) :
    _root_.Submodule K (P K n) :=
  _root_.MvPolynomial.weightedHomogeneousSubmodule K (fun v : Creator n => v.2.val) d

noncomputable def h {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (j : Node n) (m : _root_.Int) : P K n :=
  if hm : 0 < m.toNat then
    _root_.MvPolynomial.X (R := K) ((j, ⟨m.toNat, hm⟩) : Creator n)
  else if m = 0 then 1 else 0

def cShift {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (i j : Node n) (r : _root_.Nat) : K :=
  if i = j then
    _root_.Finset.sum (_root_.Finset.range (r + 1))
      (fun a => (((t ^ (-(r : _root_.Int) + 2 * (a : _root_.Int))) : Kˣ) : K))
  else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
    if r ≤ 1 then 1 else 0
  else if r = 0 then 1 else 0

noncomputable def Q {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (i : Node n) : P K n →ₐ[K] _root_.Polynomial (P K n) :=
  _root_.MvPolynomial.aeval (R := K) (fun v : Creator n =>
    _root_.Finset.sum (_root_.Finset.range (v.2.val + 1)) (fun r =>
      _root_.Polynomial.monomial r
        (cShift (n := n) t i v.1 r • h (n := n) v.1 ((v.2.val : _root_.Int) - (r : _root_.Int)))))

noncomputable def q {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (i : Node n) (a : _root_.Nat) (f : P K n) : P K n :=
  _root_.Polynomial.lcoeff (P K n) a (Q (n := n) t i f)

noncomputable def qInt {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (i : Node n) (a : _root_.Int) (f : P K n) : P K n :=
  if 0 ≤ a then q (n := n) t i a.toNat f else 0

def jt (μ : _root_.YoungDiagram) (a b : _root_.Nat) : _root_.Int :=
  (μ.rowLen a : _root_.Int) - (a : _root_.Int) + (b : _root_.Int)

noncomputable def schur {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (j : Node n) (μ : _root_.YoungDiagram) : P K n :=
  _root_.Matrix.det (fun a b : _root_.Fin μ.rowLens.length => h (n := n) j (jt μ a.val b.val))

noncomputable def annihilate {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (i : Node n) (μ : _root_.YoungDiagram) (f : P K n) : P K n :=
  _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Equiv.Perm (_root_.Fin μ.rowLens.length)))
    (fun π =>
      ((_root_.Equiv.Perm.sign π : _root_.Int) : K) •
        (_root_.List.ofFn (fun a : _root_.Fin μ.rowLens.length => jt μ a.val (π a).val)).foldr
          (qInt (n := n) t i) f)

def durfee (μ : _root_.YoungDiagram) : _root_.Nat :=
  (_root_.Finset.filter (fun a : _root_.Nat => (a, a) ∈ μ.cells)
    (_root_.Finset.range μ.rowLens.length)).card

def statistic (μ : _root_.YoungDiagram) : _root_.Int :=
  let r := durfee μ
  2 * (_root_.Finset.sum (_root_.Finset.range r) (fun a => (μ.rowLen a : _root_.Int))) -
    (μ.card : _root_.Int) - (r : _root_.Int) ^ (2 : _root_.Nat) + (r : _root_.Int)

noncomputable def sigma {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (i : Node n) (f : P K n) : P K n :=
  _root_.Finset.sum (_root_.Finset.range (n + 1)) (fun m =>
    _root_.Finset.sum _root_.Finset.univ (fun partition : _root_.Nat.Partition m =>
      let μ := _root_.YoungDiagram.ofPartition partition
      let d := statistic μ
      (↑((-1 : Kˣ) ^ d) * ↑(t ^ (-d)) : K) •
        (schur (n := n) i μ * annihilate (n := n) t i μ.transpose f)))

noncomputable def vector {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (mode : Mode) (c : Matching n) : P K n :=
  _root_.Finset.sum (contents c) (fun k =>
    ((((t ^ (-depth c k)) : Kˣ) : K) * phi c k ((t : K) ^ (2 : _root_.Nat))) •
      _root_.Finset.sum _root_.Finset.univ (fun partitions : (j : Node n) → _root_.Nat.Partition (k j) =>
        _root_.Finset.prod _root_.Finset.univ (fun j : Node n =>
          let μ := _root_.YoungDiagram.ofPartition (partitions j)
          theta μ ((t : K) ^ mode.val) • schur (n := n) j μ)))

abbrev F (K : Type u) [_root_.CommRing K] (n : _root_.Nat) := degreeSlice K n n

noncomputable def W {K : Type u} [_root_.CommRing K] (n : _root_.Nat)
    (t : Kˣ) (mode : Mode) : _root_.Submodule K (F K n) :=
  _root_.Submodule.comap (_root_.Submodule.subtype (F K n))
    (_root_.Submodule.span K (_root_.Set.range (vector (n := n) t mode)))

noncomputable def iota {K : Type u} [_root_.CommRing K] {n : _root_.Nat}
    (t : Kˣ) (mode : Mode) : W n t mode →ₗ[K] F K n :=
  _root_.Submodule.subtype (W n t mode)

/-- The complete positive assertion of Definition 9 in a fixed context. -/
def FullInheritedTLClaim (K : Type u) [_root_.CommRing K] [_root_.Nontrivial K]
    [_root_.Algebra _root_.Complex K] (t A : Kˣ) (mode : Mode) : Prop :=
  let delta : K := -(((A ^ (2 : _root_.Int) : Kˣ) : K) + ((A ^ (-2 : _root_.Int) : Kˣ) : K))
  ∀ n : _root_.Nat, 1 ≤ n →
    let Span := W n t mode
    let inclusion := iota (n := n) t mode
    let embed := _root_.Submodule.subtype (F K n)
    ∃ U : Node n → _root_.Module.End K Span,
      (∀ i : Node n, _root_.LinearMap.comp (U i) (U i) = delta • U i) ∧
      (∀ i j : Node n, j.val = i.val + 1 →
        _root_.LinearMap.comp (U i) (_root_.LinearMap.comp (U j) (U i)) = U i ∧
        _root_.LinearMap.comp (U j) (_root_.LinearMap.comp (U i) (U j)) = U j) ∧
      (∀ i j : Node n, i.val + 1 < j.val ∨ j.val + 1 < i.val →
        _root_.LinearMap.comp (U i) (U j) = _root_.LinearMap.comp (U j) (U i)) ∧
      (∀ (i : Node n) (w : Span),
        sigma (n := n) t i (embed (inclusion w)) =
          embed (inclusion (((A : K) • U i + ((A⁻¹ : Kˣ) : K) •
            (_root_.LinearMap.id : _root_.Module.End K Span)) w)))

abbrev R := _root_.LaurentPolynomial _root_.Complex

noncomputable def formalT : Rˣ where
  val := _root_.LaurentPolynomial.T 1
  inv := _root_.LaurentPolynomial.T (-1)
  val_inv := (_root_.LaurentPolynomial.T_add 1 (-1)).symm.trans _root_.LaurentPolynomial.T_zero
  inv_val := (_root_.LaurentPolynomial.T_add (-1) 1).symm.trans _root_.LaurentPolynomial.T_zero

end FockCounterexample.AllSizeSource

/-- The owner's closed R-linear reading, with one Jones unit for all sizes. -/
def NgeOriginalConjecture : Prop :=
  ∃ A : _root_.FockCounterexample.AllSizeSource.Rˣ,
    _root_.FockCounterexample.AllSizeSource.FullInheritedTLClaim
      _root_.FockCounterexample.AllSizeSource.R _root_.FockCounterexample.AllSizeSource.formalT A
      _root_.FockCounterexample.AllSizeSource.Mode.displayed

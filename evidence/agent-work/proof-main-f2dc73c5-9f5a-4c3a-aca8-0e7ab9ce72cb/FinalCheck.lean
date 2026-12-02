import Mathlib.Algebra.Polynomial.Laurent
import FockCounterexample.CanonicalAllSizeSurplusAndDepthIdentities
import FockCounterexample.YoungParabolicGaussianSampling
import FockCounterexample.CanonicalPaidPostorderConfigurationSampling
import FockCounterexample.CanonicalAllSizeFockShiftIdentities
import FockCounterexample.FourEndpointCrossinglessMatchings

set_option maxHeartbeats 2000000

/-!
Alphabeta Math, English v3 Appendix A, Theorem 10 and Definitions 4 and 9.
The Lean statement retains the reviewed local-let expression. The public
source definitions and the type equality below expose its components with
the same Finsets, determinants, degrees and full TL compatibility.
The definitions resume the project's Step 3 export-timing checkpoint and
the equality is checked at the native Lean and Mathlib pins.

Proof provenance. FourEndpointCrossinglessMatchings supplies the exhaustive
four-endpoint list via matchingGraph. CanonicalAllSizeFockShiftIdentities
supplies degree membership (used to build the witness xz), the zeroth and
vacuum coefficient laws and the adjacent recurrence (used in the operator
calculation). Its degree-slice endomorphism projection certifies the public
operator. CanonicalAllSizeSurplusAndDepthIdentities supplies laminarity,
nonnegative surplus and the marked-depth identity via graphArc.
CanonicalPaidPostorderConfigurationSampling supplies the sampler at the
attained content and its local Gaussian factorization. The word connection
uses GaussianSamplingAux from YoungParabolicGaussianSampling and transports
the actual word fibers and inversions along the increasing role embedding.

The earlier native Laurent proofs ActualPrescribedMatchingVectors,
SpecifiedDegreeTwoBraidOperator, ContractionsAndBraidImage and
CoefficientCertificateOfNoninvariance use the earlier finite presentations.
The four-point Lean calculation here follows their reductions while
evaluating the reviewed all-size Finsets and operator over arbitrary K.
The older declarations serve as checked proof patterns. The contradiction
uses the four-point computations and the exact inclusion square.

Source findings for Nge, arXiv:2302.09354v2. At p. 88 the factorial display
uses [y]! in the denominator where [z]! is needed (y=2, z=1 gives 1
instead of 1+t). Definition 4 uses the finite word sums. At p. 82 the
rational shorthand gives 1 at r=1 where the finite same-node shift gives
t+t⁻¹. The proof uses the positive adjacent coefficient 1. The unbound j
in the p. 83 Jacobi–Trudi display is the row index; the determinant uses
rowLen a - a + b. The p. 90 display uses θ(t), and the worked example
uses powers consistent with θ(t²), giving respectively 1 and t as the
two-box column coefficient in the repeated-middle term. The certificate
kills that column direction in both modes. The p. 91 Lemma 3.6.3 proof
display omits the Specht multiplicity: at weight 3 and t=1 its scalar
sum is 4, while [3]! is 6. The vector retains one θ per Schur basis
element. The separate p. 85 inverse display fails on H in degree 2 at
t=2, where the composition gives H+60E. The proof only uses the stated
positive braid operator. Source ledger: docs/literature-errors.md.

The public closed predicate follows the owner's declared-ring reading
(docs/research/lefttosolve-closed-statement-reading.md): the formal Laurent
unit and displayed mode 1 are fixed, with one existential Jones unit for
all sizes. The source's implicit fence regrouping uses the disclosed
canonical paid-postorder refinement (English v3 Definition 4); the
uniform refutation covers both grading modes and all fixed contexts.
-/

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

namespace FockCounterexample.AllSizeSource
open scoped Classical BigOperators
open Finset
set_option maxHeartbeats 2000000

def matchingGraph {n : Nat} (c : Matching n) :
    SimpleGraph.Subgraph (⊤ : SimpleGraph (Point n)) where
  verts := Set.univ
  Adj a b := c.val a = b
  adj_sub := by
    intro a b h
    change a ≠ b
    rintro rfl
    exact c.property.2.1 _ h
  edge_vert := fun _ => Set.mem_univ _
  symm := by
    constructor
    intro a b h
    exact h ▸ c.property.1 a

theorem graph_perfect {n : Nat} (c : Matching n) : (matchingGraph c).IsPerfectMatching := by
  apply SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
  intro a
  exact ⟨c.val a, rfl, fun b h => Eq.symm h⟩

theorem graph_crossingless {n : Nat} (c : Matching n) (a b e d : Point n)
    (hab : a < b) (hbe : b < e) (hed : e < d) :
    ¬ ((matchingGraph c).Adj a e ∧ (matchingGraph c).Adj b d) := by
  rintro ⟨ha, hb⟩
  change c.val a = e at ha
  change c.val b = d at hb
  exact c.property.2.2 a b ⟨hab, ha.symm ▸ hbe, ha.symm ▸ hb.symm ▸ hed⟩

noncomputable def graphMatching {n : Nat} {M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Point n))}
    (hp : M.IsPerfectMatching)
    (hc : ∀ a b e d : Point n, a < b → b < e → e < d → ¬ (M.Adj a e ∧ M.Adj b d)) :
    Matching n := by
  let hex := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hp
  let partner (a : Point n) := Classical.choose (hex a)
  have adj (a : Point n) : M.Adj a (partner a) := (Classical.choose_spec (hex a)).1
  have uniq {a b : Point n} (h : M.Adj a b) : b = partner a :=
    (Classical.choose_spec (hex a)).2 _ h
  refine ⟨partner, fun a => (uniq (adj a).symm).symm, ?_, ?_⟩
  · intro a h
    exact M.loopless.irrefl _ (h ▸ adj a)
  · intro a b h
    exact hc a b (partner a) (partner b) h.1 h.2.1 h.2.2 ⟨adj a, adj b⟩

theorem graphMatching_adj {n : Nat} {M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Point n))}
    (hp : M.IsPerfectMatching)
    (hc : ∀ a b e d : Point n, a < b → b < e → e < d → ¬ (M.Adj a e ∧ M.Adj b d))
    (a b : Point n) : M.Adj a b ↔ (graphMatching hp hc).val a = b := by
  let h := Classical.choose_spec (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hp a)
  exact ⟨fun hab => (h.2 _ hab).symm, fun e => e ▸ h.1⟩

theorem memGraphArcs {n : Nat} (c : Matching n) (p : Point n × Point n) :
    p ∈ NgePaidQueue.arcs (matchingGraph c) ↔ p.1 < p.2 ∧ c.val p.1 = p.2 := by
  simp only [NgePaidQueue.arcs, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

noncomputable def graphArc {n : Nat} (c : Matching n) :
    Arc c ≃ NgePaidQueue.Arc (matchingGraph c) where
  toFun v := ⟨(v.val, c.val v.val), (memGraphArcs c _).mpr ⟨v.property, rfl⟩⟩
  invFun v := ⟨v.val.1, by
    obtain ⟨hlt, h⟩ := (memGraphArcs c _).mp v.property
    exact h.symm ▸ hlt⟩
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    exact Prod.ext rfl ((memGraphArcs c _).mp v.property).2

theorem graphInterval {n : Nat} (c : Matching n) (v : Arc c) :
    NgePaidQueue.interval (matchingGraph c) (graphArc c v) = interval c v := rfl

theorem graphInside {n : Nat} (c : Matching n) (w v : Arc c) :
    NgePaidQueue.interval (matchingGraph c) (graphArc c w) ⊂
      NgePaidQueue.interval (matchingGraph c) (graphArc c v) ↔ below c w v := by
  constructor
  · intro hin
    have hne : w.val ≠ v.val := by
      intro he
      have : w = v := Subtype.ext he
      subst w
      exact lt_irrefl _ hin
    obtain ⟨hl, hr⟩ := NgePaidQueue.ends_le _ hin.subset
    change v.val.val ≤ w.val.val at hl
    change (c.val w.val).val ≤ (c.val v.val).val at hr
    have hne' : c.val w.val ≠ c.val v.val := fun h => hne (c.property.1.injective h)
    change (v.val.val < w.val.val) ∧ ((c.val w.val).val < (c.val v.val).val)
    exact ⟨lt_of_le_of_ne hl (Ne.symm (fun h => hne (Fin.ext h))),
      lt_of_le_of_ne hr (fun h => hne' (Fin.ext h))⟩
  · rintro ⟨hl, hr⟩
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · rw [graphInterval, graphInterval]
      intro j hj
      have h : covers c w j := (mem_filter_univ _).mp hj
      exact (mem_filter_univ _).mpr ⟨(show v.val.val ≤ w.val.val from hl.le).trans h.1,
        h.2.trans (show (c.val w.val).val < (c.val v.val).val from hr)⟩
    · intro e
      have he := (graphArc c).injective (NgePaidQueue.interval_injective _ e)
      exact (ne_of_gt hl) (congrArg Subtype.val he)

end FockCounterexample.AllSizeSource

namespace FockCounterexample.AllSizeSource
open scoped Classical BigOperators
open Finset
set_option maxHeartbeats 2000000

private theorem mapFilter {V V' : Type*} [Fintype V] [Fintype V']
    (e : V ≃ V') (p : V → Prop) (p' : V' → Prop)
    [DecidablePred p] [DecidablePred p'] (hp : ∀ v, p v ↔ p' (e v)) :
    (univ.filter p).map e.toEmbedding = univ.filter p' := by
  ext v'
  simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hp _).mp hv
  · intro h
    exact ⟨e.symm v', (hp _).mpr (by simpa only [Equiv.apply_symm_apply] using h),
      e.apply_symm_apply _⟩

private theorem cardFilter {V V' : Type*} [Fintype V] [Fintype V']
    (e : V ≃ V') (p : V → Prop) (p' : V' → Prop)
    [DecidablePred p] [DecidablePred p'] (hp : ∀ v, p v ↔ p' (e v)) :
    (univ.filter p).card = (univ.filter p').card := by
  rw [← mapFilter e p p' hp, card_map]

private theorem graphSubset {n : Nat} (c : Matching n) (w v : Arc c) :
    NgePaidQueue.interval (matchingGraph c) (graphArc c w) ⊆
      NgePaidQueue.interval (matchingGraph c) (graphArc c v) ↔ w = v ∨ below c w v := by
  constructor
  · intro hs
    by_cases he : w = v
    · exact Or.inl he
    · exact Or.inr ((graphInside c w v).mp (Finset.ssubset_iff_subset_ne.mpr ⟨hs,
        fun he' => he ((graphArc c).injective (NgePaidQueue.interval_injective _ he'))⟩))
  · rintro (rfl | h)
    · exact Subset.rfl
    · exact ((graphInside c w v).mpr h).subset

theorem subtree_bridge {n : Nat} (c : Matching n) (v : Arc c)
    (lam : ∀ a b : NgePaidQueue.Arc (matchingGraph c),
      NgePaidQueue.interval (matchingGraph c) a ⊆ NgePaidQueue.interval (matchingGraph c) b ∨
      NgePaidQueue.interval (matchingGraph c) b ⊆ NgePaidQueue.interval (matchingGraph c) a ∨
      Disjoint (NgePaidQueue.interval (matchingGraph c) a) (NgePaidQueue.interval (matchingGraph c) b)) :
    subtreeSize c v = NgePaidQueue.subtreeSize
      (NgePaidQueue.matchingForest (matchingGraph c) lam) (graphArc c v) := by
  unfold subtreeSize NgePaidQueue.subtreeSize
  exact @cardFilter _ _ _ _ (graphArc c) _ _ _ (Classical.decPred _) (fun w => (graphSubset c w v).symm)

theorem graphContent {n : Nat} (c : Matching n) (α : Arc c → Node n) :
    content c α = NgePaidQueue.Content (α ∘ (graphArc c).symm) := by
  funext j
  unfold content NgePaidQueue.Content
  apply cardFilter (graphArc c) _ _
  intro v
  simp

theorem attained_graph {n : Nat} (c : Matching n) (k : Node n → Nat) (hk : k ∈ contents c) :
    ∃ α : NgePaidQueue.Arc (matchingGraph c) → Node n,
      (∀ v, α v ∈ NgePaidQueue.interval (matchingGraph c) v) ∧ NgePaidQueue.Content α = k := by
  obtain ⟨α, hα, rfl⟩ := mem_image.mp hk
  have ha : ∀ v, covers c v (α v) := (mem_filter.mp hα).2
  refine ⟨α ∘ (graphArc c).symm, ?_, (graphContent c α).symm⟩
  intro v
  obtain ⟨w, rfl⟩ := (graphArc c).surjective v
  rw [graphInterval]
  simpa only [interval, mem_filter, mem_univ, true_and, Function.comp_apply, Equiv.symm_apply_apply]
    using ha w

private theorem graphHeight {n : Nat} (c : Matching n) (j : Node n) :
    height c j = (univ.filter (fun v => j ∈ NgePaidQueue.interval (matchingGraph c) v)).card := by
  unfold height
  apply cardFilter (graphArc c) _ _
  intro v
  rw [graphInterval]
  simp only [interval, mem_filter, mem_univ, true_and]

private theorem graphPairs {n : Nat} (c : Matching n) :
    strictPairs c =
      (@Finset.filter (NgePaidQueue.Arc (matchingGraph c) × NgePaidQueue.Arc (matchingGraph c))
        (fun p => NgePaidQueue.interval (matchingGraph c) p.2 ⊂ NgePaidQueue.interval (matchingGraph c) p.1)
        (Classical.decPred _) univ).card := by
  unfold strictPairs
  exact @cardFilter _ _ _ _ ((graphArc c).prodCongr (graphArc c)) _ _ _ (Classical.decPred _)
    (fun p => (graphInside c p.2 p.1).symm)

def graphSurplusDepth {n : Nat} (hn : 0 < n) (c : Matching n) (k : Node n → Nat)
    (hk : k ∈ contents c) :=
  CanonicalAllSizeSurplusAndDepthIdentities n hn (matchingGraph c)
    (graph_perfect c) (graph_crossingless c) (k := k) (attained_graph c k hk)

noncomputable def samplingForest {n : Nat} (hn : 0 < n) (c : Matching n) (k : Node n → Nat)
    (hk : k ∈ contents c) :=
  NgePaidQueue.matchingForest (matchingGraph c) (graphSurplusDepth hn c k hk).1

theorem sourceSurplus {n : Nat} (hn : 0 < n) (c : Matching n) (k : Node n → Nat)
    (hk : k ∈ contents c) (v : Arc c) :
    (surplus c k v : Int) =
      (↑((interval c v).sum k) : Int) - (subtreeSize c v : Int) := by
  have hv := (graphSurplusDepth hn c k hk).2.1 (graphArc c v)
  change 0 ≤ (↑((NgePaidQueue.interval (matchingGraph c) (graphArc c v)).sum k) : Int) -
    (NgePaidQueue.subtreeSize (samplingForest hn c k hk) (graphArc c v) : Int) at hv
  have hsubtree : subtreeSize c v =
      NgePaidQueue.subtreeSize (samplingForest hn c k hk) (graphArc c v) :=
    subtree_bridge c v (graphSurplusDepth hn c k hk).1
  rw [graphInterval, ← hsubtree] at hv
  unfold surplus
  exact Nat.cast_sub (by exact_mod_cast sub_nonneg.mp hv)

theorem sourceDepth {n : Nat} (hn : 0 < n) (c : Matching n) (k : Node n → Nat)
    (hk : k ∈ contents c) (α : Arc c → Node n) (ha : ∀ v, covers c v (α v)) (he : content c α = k) :
    ((∑ v : Arc c, (univ.filter (fun w => below c w v ∧ covers c w (α v))).card : Nat) : Int) =
      depth c k := by
  let e := graphArc c
  let a := α ∘ e.symm
  have hv (v : NgePaidQueue.Arc (matchingGraph c)) : a v ∈ NgePaidQueue.interval (matchingGraph c) v := by
    obtain ⟨w, rfl⟩ := e.surjective v
    change a (e w) ∈ NgePaidQueue.interval (matchingGraph c) (graphArc c w)
    rw [graphInterval]
    simpa only [interval, mem_filter, mem_univ, true_and, a, Function.comp_apply, Equiv.symm_apply_apply]
      using ha w
  have hd := (graphSurplusDepth hn c k hk).2.2.2.2.1 a hv ((graphContent c α).symm.trans he)
  let count (v : NgePaidQueue.Arc (matchingGraph c)) :=
    (@Finset.filter _ (fun w => NgePaidQueue.interval (matchingGraph c) w ⊂
      NgePaidQueue.interval (matchingGraph c) v ∧ a v ∈ NgePaidQueue.interval (matchingGraph c) w)
      (Classical.decPred _) univ).card
  change ((∑ v, count v : Nat) : Int) =
    ((∑ j, k j * (univ.filter (fun v => j ∈ NgePaidQueue.interval (matchingGraph c) v)).card : Nat) : Int)
      - (n : Int) - Int.ofNat ((@Finset.filter _
        (fun p : NgePaidQueue.Arc (matchingGraph c) × NgePaidQueue.Arc (matchingGraph c) =>
          NgePaidQueue.interval (matchingGraph c) p.2 ⊂ NgePaidQueue.interval (matchingGraph c) p.1)
        (Classical.decPred _) univ).card) at hd
  have hs : (∑ v : Arc c, (univ.filter (fun w => below c w v ∧ covers c w (α v))).card) =
      ∑ v, count v := by
    apply Fintype.sum_equiv e
    intro v
    unfold count
    apply @cardFilter _ _ _ _ e _ _ _ (Classical.decPred _)
    intro w
    change (_ ∧ _) ↔ (NgePaidQueue.interval (matchingGraph c) (graphArc c w) ⊂
      NgePaidQueue.interval (matchingGraph c) (graphArc c v) ∧ a (e v) ∈
        NgePaidQueue.interval (matchingGraph c) (graphArc c w))
    rw [graphInside, graphInterval]
    simp only [a, Function.comp_apply, Equiv.symm_apply_apply, interval, mem_filter, mem_univ, true_and]
  rw [hs, hd, ← graphPairs]
  simp only [depth, graphHeight c, Nat.cast_sum, Nat.cast_mul, Int.ofNat_eq_natCast]

end FockCounterexample.AllSizeSource

namespace FockCounterexample.AllSizeSource
open scoped Classical BigOperators
open Finset
open GaussianSamplingAux (Word fiber words weight multi card_fiber word_positive)
set_option maxHeartbeats 2000000

theorem fiber_relabel {m h d : Nat} (e : Fin h ↪o Fin d) (w : Fin m → Fin h) (a : Fin h) :
    fiber (e ∘ w) (e a) = fiber w a := by
  ext i
  simp [GaussianSamplingAux.mem_fiber, e.injective.eq_iff]

theorem fiber_off_range {m h d : Nat} (e : Fin h ↪o Fin d) (w : Fin m → Fin h)
    (j : Fin d) (hj : j ∉ Set.range e) : fiber (e ∘ w) j = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact hj ⟨w i, (GaussianSamplingAux.mem_fiber (e ∘ w) j i).mp hi⟩

noncomputable def wordTransport {m h d : Nat} (e : Fin h ↪o Fin d) (r : Fin d → Nat)
    (zeroOff : ∀ j ∉ Set.range e, r j = 0) : Word m h (r ∘ e) ≃ Word m d r := by
  let forward (w : Word m h (r ∘ e)) : Word m d r := ⟨e ∘ w.val, by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hj
      rw [fiber_relabel]
      exact card_fiber w a
    · rw [fiber_off_range e w.val j hj, card_empty, zeroOff j hj]⟩
  apply Equiv.ofBijective forward
  constructor
  · intro w w' hww'
    apply Subtype.ext
    funext i
    exact e.injective (congrFun (congrArg Subtype.val hww') i)
  · intro w
    have existsPre (i : Fin m) : ∃ a, e a = w.val i := by
      by_contra hn
      have hz := zeroOff (w.val i) hn
      have hp := word_positive w i
      omega
    let u i := Classical.choose (existsPre i)
    have hu : e ∘ u = w.val := funext fun i => Classical.choose_spec (existsPre i)
    have hmem : u ∈ words m h (r ∘ e) := by
      refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
      rw [← fiber_relabel e u a, hu]
      exact card_fiber w (e a)
    exact ⟨⟨u, hmem⟩, Subtype.ext hu⟩

theorem preserve_inv {m h d : Nat} (e : Fin h ↪o Fin d) (w : Fin m → Fin h) :
    GaussianSamplingAux.inv (e ∘ w) = GaussianSamplingAux.inv w := by
  unfold GaussianSamplingAux.inv GaussianSamplingAux.invs
  congr 1
  ext p
  simp [e.lt_iff_lt]

theorem evaluate_multi {K : Type*} [CommRing K] {m h d : Nat}
    (e : Fin h ↪o Fin d) (r : Fin d → Nat)
    (zeroOff : ∀ j ∉ Set.range e, r j = 0) (z : K) :
    Polynomial.eval₂ (Int.castRingHom K) z (multi m h (r ∘ e)) =
      ∑ w ∈ words m d r, z ^ GaussianSamplingAux.inv w := by
  unfold GaussianSamplingAux.multi
  rw [Polynomial.eval₂_finsetSum]
  rw [← Finset.sum_coe_sort (s := words m h (r ∘ e)), ← Finset.sum_coe_sort (s := words m d r)]
  apply Fintype.sum_equiv (wordTransport e r zeroOff)
  intro w
  change Polynomial.eval₂ (Int.castRingHom K) z (weight w.val) = z ^ GaussianSamplingAux.inv (e ∘ w.val)
  simp [weight, preserve_inv]

end FockCounterexample.AllSizeSource

namespace FockCounterexample.AllSizeSource
open scoped Classical BigOperators
open Finset
set_option maxHeartbeats 2000000

section Paid

variable {n : Nat} (hn : 0 < n) (c : Matching n) (k : Node n → Nat) (hk : k ∈ contents c)
local notation "G" => matchingGraph c
local notation "e" => graphArc c
local notation "F" => samplingForest hn c k hk

theorem graphQueueSurplus (v : Arc c) :
    NgePaidQueue.surplus F k (e v) = surplus c k v := by
  unfold NgePaidQueue.surplus
  change (Int.ofNat ((NgePaidQueue.interval G (e v)).sum k) -
    Int.ofNat (NgePaidQueue.subtreeSize F (e v))).toNat = _
  have hsubtree : subtreeSize c v = NgePaidQueue.subtreeSize F (e v) :=
    subtree_bridge c v (graphSurplusDepth hn c k hk).1
  rw [graphInterval, ← hsubtree]
  change (↑((interval c v).sum k) - (subtreeSize c v : Int)).toNat = _
  rw [← sourceSurplus hn c k hk v]
  simp

theorem graphChildren (v w : Arc c) :
    e w ∈ NgePaidQueue.Children F (e v) ↔ w ∈ children c v := by
  have hfilter : w ∈ children c v ↔ below c w v ∧
      ¬ ∃ u : Arc c, below c w u ∧ below c u v := by
    unfold children
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  rw [NgePaidQueue.child_mem F, hfilter]
  change (NgePaidQueue.interval G (e w) ⊂ NgePaidQueue.interval G (e v) ∧
    ¬ ∃ u, NgePaidQueue.interval G (e w) ⊂ NgePaidQueue.interval G u ∧
      NgePaidQueue.interval G u ⊂ NgePaidQueue.interval G (e v)) ↔ _
  rw [graphInside]
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨u, hwu, huv⟩
    obtain ⟨u, rfl⟩ := (e).surjective u
    exact ⟨u, (graphInside c w u).mp hwu, (graphInside c u v).mp huv⟩
  · rintro ⟨u, hwu, huv⟩
    exact ⟨e u, (graphInside c w u).mpr hwu, (graphInside c u v).mpr huv⟩

private theorem graphCovers (v : Arc c) (j : Node n) :
    j ∈ NgePaidQueue.interval G (e v) ↔ covers c v j := by
  rw [graphInterval, interval]
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

theorem graphDirect (v : Arc c) (j : Node n) :
    j ∈ NgePaidQueue.Direct F (e v) ↔ direct c v j := by
  rw [NgePaidQueue.direct_mem F]
  change (j ∈ NgePaidQueue.interval G (e v) ∧ ¬ ∃ w,
    NgePaidQueue.interval G w ⊂ NgePaidQueue.interval G (e v) ∧
      j ∈ NgePaidQueue.interval G w) ↔ _
  unfold direct
  rw [graphCovers c v j]
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨w, hw, hc⟩
    obtain ⟨w, rfl⟩ := (e).surjective w
    exact ⟨w, (graphInside c w v).mp hw, (graphCovers c w j).mp hc⟩
  · rintro ⟨w, hw, hc⟩
    exact ⟨e w, (graphInside c w v).mpr hw, (graphCovers c w j).mpr hc⟩

theorem startValues (v : Arc c) :
    Set.range (NgePaidQueue.start F (e v)) = ↑(NgePaidQueue.Starts F (e v)) := by
  ext j
  constructor
  · rintro ⟨a, rfl⟩
    exact ((NgePaidQueue.Starts F (e v)).orderIsoOfFin rfl a).property
  · intro hj
    let rank := (NgePaidQueue.Starts F (e v)).orderIsoOfFin rfl
    exact ⟨rank.symm ⟨j, hj⟩, congrArg Subtype.val (rank.apply_symm_apply ⟨j, hj⟩)⟩

theorem zeroOutsideStarts (v : Arc c) (j : Node n)
    (hj : j ∉ Set.range (NgePaidQueue.start F (e v))) : multiplicity c k v j = 0 := by
  rw [startValues] at hj
  change j ∉ NgePaidQueue.Starts F (e v) at hj
  have hdir : ¬ direct c v j := by
    intro h
    apply hj
    have hd := (graphDirect hn c k hk v j).mpr h
    exact (NgePaidQueue.mem_starts F).mpr ⟨(NgePaidQueue.direct_mem F).mp hd |>.1, Or.inl hd⟩
  unfold multiplicity
  rw [ite_eq_right hdir, zero_add]
  apply Finset.sum_eq_zero
  intro w hw
  obtain ⟨hc, hleft⟩ := mem_filter.mp hw
  have hchild := (graphChildren hn c k hk v w).mpr hc
  have hjw : j = (F).left (e w) := Fin.ext hleft.symm
  have hcov : j ∈ (F).I (e v) := by
    exact (NgePaidQueue.child_mem F |>.mp hchild).1.subset (hjw ▸ (F).left_mem (e w))
  exact (hj ((NgePaidQueue.mem_starts F).mpr ⟨hcov, Or.inr ⟨e w, hchild, hleft.symm⟩⟩)).elim

theorem roleSize (v : Arc c) (a : NgePaidQueue.Origin F (e v)) :
    NgePaidQueue.size F k (NgePaidQueue.surplus F k) (e v) a =
      multiplicity c k v (NgePaidQueue.start F (e v) a) := by
  let j := NgePaidQueue.start F (e v) a
  change (if j ∈ NgePaidQueue.Direct F (e v) then k j else 0) +
    (NgePaidQueue.RoleChildren F (e v) a).sum (NgePaidQueue.surplus F k) =
      (if direct c v j then k j else 0) +
        ((children c v).filter (fun w => w.val.val = j.val)).sum (surplus c k)
  have hd : (if j ∈ NgePaidQueue.Direct F (e v) then k j else 0) =
      (if direct c v j then k j else 0) :=
    if_congr (graphDirect hn c k hk v j) rfl rfl
  rw [hd]
  congr 1
  symm
  have hmem (w : Arc c) :
      w ∈ (children c v).filter (fun w => w.val.val = j.val) ↔
        e w ∈ NgePaidQueue.RoleChildren F (e v) a := by
    rw [mem_filter, NgePaidQueue.role_child_mem, graphChildren hn c k hk]
    constructor
    · rintro ⟨hw, he⟩
      exact ⟨hw, Fin.ext he.symm⟩
    · rintro ⟨hw, he⟩
      exact ⟨hw, congrArg Fin.val he.symm⟩
  exact Finset.sum_bij (fun w _ => e w) (fun w hw => (hmem w).mp hw)
    (fun w _ w' _ hh => (e).injective hh)
    (fun w' hw' => by obtain ⟨w,rfl⟩ := (e).surjective w'; exact ⟨w,(hmem w).mpr hw',rfl⟩)
    (fun w _ => (graphQueueSurplus hn c k hk w).symm)

/-- The registered paid sampler instantiated with this matching and an actual attained content. -/
def graphPaidSampling :=
  CanonicalPaidPostorderConfigurationSampling n hn G (graph_perfect c) (graph_crossingless c)
    k (attained_graph c k hk)

noncomputable def roleEmbedding (v : Arc c) :
    Fin (NgePaidQueue.Starts F (e v)).card ↪o Node n :=
  OrderEmbedding.ofStrictMono (NgePaidQueue.start F (e v)) (NgePaidQueue.start_lt F (e v))

noncomputable def roleWordEquiv (v : Arc c) :
    NgePaidQueue.Words F k (e v) ≃ ↥(originWords c k v) := by
  let rank := roleEmbedding hn c k hk v
  have hs : NgePaidQueue.size F k (NgePaidQueue.surplus F k) (e v) =
      multiplicity c k v ∘ rank := funext (roleSize hn c k hk v)
  change GaussianSamplingAux.Word (NgePaidQueue.surplus F k (e v)+1) _ _ ≃ _
  rw [graphQueueSurplus hn c k hk v, hs]
  exact wordTransport rank (multiplicity c k v) (zeroOutsideStarts hn c k hk v)

noncomputable def markingEquiv :
    {α : Arc c → Node n // (∀ v, covers c v (α v)) ∧ content c α = k} ≃
      NgePaidQueue.Configuration F k := by
  refine Equiv.subtypeEquiv ((e).arrowCongr (Equiv.refl _)) fun α => ?_
  change ((∀ v, covers c v (α v)) ∧ content c α = k) ↔
    ((∀ v, (α ∘ (e).symm) v ∈ NgePaidQueue.interval G v) ∧
      NgePaidQueue.Content (α ∘ (e).symm) = k)
  rw [graphContent c α]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hv v
    obtain ⟨w, rfl⟩ := (e).surjective v
    exact (graphCovers c w _).mpr (by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hv w)
  · intro hv w
    have h := (graphCovers c w _).mp (hv (e w))
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h

/-- The verified paid-postorder sampling bijection, with words labeled by
actual columns and configurations labeled by the left endpoints. -/
noncomputable def sourcePaidSample :
    PaidWordTuple c k ≃ {α : Arc c → Node n // (∀ v, covers c v (α v)) ∧ content c α = k} := by
  let sample := Classical.choose (graphPaidSampling hn c k hk).1
  let rankWords := (e).piCongr (fun v => (roleWordEquiv hn c k hk v).symm)
  exact rankWords.trans (sample.trans (markingEquiv hn c k hk).symm)

theorem sourceLocalWeight {K : Type*} [CommRing K] (v : Arc c) (z : K) :
    localGaussian c k v z =
    Polynomial.eval₂ (Int.castRingHom K) z
      (GaussianSamplingAux.multi (NgePaidQueue.RowCount F k (e v)) (NgePaidQueue.Starts F (e v)).card
        (NgePaidQueue.size F k (NgePaidQueue.surplus F k) (e v))) := by
  let rank := roleEmbedding hn c k hk v
  let size := NgePaidQueue.size F k (NgePaidQueue.surplus F k) (e v)
  have hsize : size = multiplicity c k v ∘ rank :=
    funext (roleSize hn c k hk v)
  change localGaussian c k v z = Polynomial.eval₂ (Int.castRingHom K) z
    (GaussianSamplingAux.multi (NgePaidQueue.RowCount F k (e v)) _ size)
  rw [hsize]
  have hz := evaluate_multi (m := NgePaidQueue.RowCount F k (e v)) rank
    (multiplicity c k v) (zeroOutsideStarts hn c k hk v) z
  rw [hz]
  unfold NgePaidQueue.RowCount
  rw [graphQueueSurplus hn c k hk v]
  rfl

/-- Evaluate the supplied integer Gaussian factors at the source scalar. -/
theorem sourceLocalGaussianFactors {K : Type*} [CommRing K] (v : Arc c) (z : K) :
    localGaussian c k v z =
      Polynomial.eval₂ (Int.castRingHom K) z
        (∏ a : NgePaidQueue.Origin F (e v),
          GaussianSamplingAux.gauss
            (GaussianSamplingAux.upto (NgePaidQueue.size F k (NgePaidQueue.surplus F k) (e v)) a)
            (NgePaidQueue.size F k (NgePaidQueue.surplus F k) (e v) a)) := by
  rw [sourceLocalWeight hn c k hk]
  congr 1
  exact (graphPaidSampling hn c k hk).2.2.2.2 (e v) |>.2.2.2.2

/-- The reviewed word weight is the evaluation of the sampler's full
integer weight polynomial, with the same attained content. -/
theorem sourcePhiPolynomial {K : Type*} [CommRing K] (z : K) :
    phi c k z = Polynomial.eval₂ (Int.castRingHom K) z
      (∏ v : NgePaidQueue.Arc G,
        GaussianSamplingAux.multi (NgePaidQueue.RowCount F k v) (NgePaidQueue.Starts F v).card
          (NgePaidQueue.size F k (NgePaidQueue.surplus F k) v)) := by
  rw [Polynomial.eval₂_finsetProd]
  unfold phi
  exact Fintype.prod_equiv (graphArc c) _ _ (fun v => sourceLocalWeight hn c k hk v z)

/-- Ordered tableaux and word factors only contribute scalars in the Fock calculation.
This identity certifies the source's t² Gaussian weight at every attained content. -/
theorem sourcePhi {K : Type*} [CommRing K] (t : Kˣ) :
    phi c k ((t : K)^2) =
      ∏ v : Arc c, Polynomial.eval₂ (Int.castRingHom K) ((t : K)^2)
        (∏ a : NgePaidQueue.Origin F (e v),
          GaussianSamplingAux.gauss
            (GaussianSamplingAux.upto (NgePaidQueue.size F k (NgePaidQueue.surplus F k) (e v)) a)
            (NgePaidQueue.size F k (NgePaidQueue.surplus F k) (e v) a)) := by
  unfold phi
  exact Finset.prod_congr rfl fun v _ => sourceLocalGaussianFactors hn c k hk v _

end Paid
end FockCounterexample.AllSizeSource

namespace FockCounterexample.AllSizeSource
namespace Finite
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def cA : Matching 2 :=
  ⟨![1,0,3,2], by unfold Function.Involutive; decide⟩

def cB : Matching 2 :=
  ⟨![3,2,1,0], by unfold Function.Involutive; decide⟩

def kA : Node 2 → Nat := ![1,0,1]
def kL : Node 2 → Nat := ![1,1,0]
def kM : Node 2 → Nat := ![0,2,0]
def kR : Node 2 → Nat := ![0,1,1]

theorem contentsA : contents cA = {kA} := by decide
theorem contentsB : contents cB = {kL,kM,kR} := by decide
theorem depthA : depth cA kA = 0 := by decide
theorem depthL : depth cB kL = 0 := by decide
theorem depthM : depth cB kM = 1 := by decide
theorem depthR : depth cB kR = 0 := by decide
theorem wordsA : ∀ v : Arc cA, ∃ j : Node 2, originWords cA kA v = {fun _ => j} := by decide
theorem wordsL : ∀ v : Arc cB, ∃ j : Node 2, originWords cB kL v = {fun _ => j} := by decide
theorem wordsM : ∀ v : Arc cB, ∃ j : Node 2, originWords cB kM v = {fun _ => j} := by decide
theorem wordsR : ∀ v : Arc cB, ∃ j : Node 2, originWords cB kR v = {fun _ => j} := by decide

theorem matchingCases (c : Matching 2) : c = cA ∨ c = cB := by
  obtain h | h := FourEndpointCrossinglessMatchings (matchingGraph c)
    |>.mp ⟨graph_perfect c, graph_crossingless c⟩
  · left
    apply Subtype.ext
    funext a
    change (matchingGraph c).Adj a (cA.val a)
    rw [← SimpleGraph.Subgraph.mem_edgeSet, h]
    fin_cases a <;> simp [cA]
  · right
    apply Subtype.ext
    funext a
    change (matchingGraph c).Adj a (cB.val a)
    rw [← SimpleGraph.Subgraph.mem_edgeSet, h]
    fin_cases a <;> simp [cB]

theorem gaussianOne {K : Type*} [CommRing K] {n : Nat} (c : Matching n)
    (k : Node n → Nat) (z : K)
    (h : ∀ v : Arc c, ∃ j : Node n, originWords c k v = {fun _ => j}) :
    phi c k z = 1 := by
  classical
  unfold phi
  apply Finset.prod_eq_one
  intro v _
  obtain ⟨j, hj⟩ := h v
  rw [localGaussian, hj, Finset.sum_singleton]
  simp [inversionCount]

end Finite
end FockCounterexample.AllSizeSource

namespace FockCounterexample.AllSizeSource.Finite
open FockCounterexample.AllSizeSource
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def d0 : YoungDiagram := YoungDiagram.ofRowLens [] (by decide)
def d1 : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
def dR : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)
def dC : YoungDiagram := YoungDiagram.ofRowLens [1,1] (by decide)

def p0 : Nat.Partition 0 := Nat.Partition.indiscrete 0
def p1 : Nat.Partition 1 := Nat.Partition.indiscrete 1
def pR : Nat.Partition 2 := Nat.Partition.indiscrete 2
def pC : Nat.Partition 2 := Nat.Partition.ofSums 2 ([1,1] : List Nat) rfl

theorem parts2 : (Finset.univ : Finset (Nat.Partition 2)) = {pR,pC} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  obtain ⟨l, h⟩ := Quotient.exists_rep p.parts
  have hsum : l.sum = 2 := by
    rw [← Multiset.sum_coe, show (↑l : Multiset Nat) = p.parts from h]
    exact p.parts_sum
  have hpos (a : Nat) (ha : a ∈ l) : 0 < a := p.parts_pos (by rw [← show (↑l : Multiset Nat) = p.parts from h]; exact Multiset.mem_coe.mpr ha)
  cases l with
  | nil => simp at hsum
  | cons a tl =>
    have ha := hpos a (by simp)
    cases tl with
    | nil =>
      left
      have he : a = 2 := by simpa using hsum
      subst a
      exact Nat.Partition.ext h.symm
    | cons b tl =>
      have hb := hpos b (by simp)
      cases tl with
      | nil =>
        right
        simp only [List.sum_cons, List.sum_nil] at hsum
        have he : a = 1 ∧ b = 1 := by omega
        obtain ⟨rfl, rfl⟩ := he
        exact Nat.Partition.ext h.symm
      | cons c tl =>
        have hc := hpos c (by simp)
        simp only [List.sum_cons] at hsum
        omega
theorem distinctParts : pR ≠ pC := by decide
@[simp] theorem dia0 : YoungDiagram.ofPartition p0 = d0 := by
  unfold YoungDiagram.ofPartition d0
  have hp : p0.parts = ([] : List Nat) := rfl
  congr 1
  rw [hp, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

@[simp] theorem dia1 : YoungDiagram.ofPartition p1 = d1 := by
  unfold YoungDiagram.ofPartition d1
  have hp : p1.parts = ([1] : List Nat) := rfl
  congr 1
  rw [hp, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

@[simp] theorem diaR : YoungDiagram.ofPartition pR = dR := by
  unfold YoungDiagram.ofPartition dR
  have hp : pR.parts = ([2] : List Nat) := rfl
  congr 1
  rw [hp, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

@[simp] theorem diaC : YoungDiagram.ofPartition pC = dC := by
  unfold YoungDiagram.ofPartition dC
  have hp : pC.parts = ([1,1] : List Nat) := rfl
  congr 1
  rw [hp, Multiset.coe_sort]
  apply List.mergeSort_eq_self
  decide

@[simp] theorem trans0 : d0.transpose = d0 := by
  apply YoungDiagram.ext
  decide
@[simp] theorem trans1 : d1.transpose = d1 := by
  apply YoungDiagram.ext
  decide
@[simp] theorem transR : dR.transpose = dC := by
  apply YoungDiagram.ext
  decide
@[simp] theorem transC : dC.transpose = dR := by
  apply YoungDiagram.ext
  decide

@[simp] theorem rows0 : d0.rowLens = [] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
@[simp] theorem rows1 : d1.rowLens = [1] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
@[simp] theorem rowsR : dR.rowLens = [2] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
@[simp] theorem rowsC : dC.rowLens = [1,1] := YoungDiagram.rowLens_ofRowLens_eq_self (by decide)

def standard {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) : Prop :=
  ∀ x y : ↥μ.cells,
    ((x.val.1 = y.val.1 ∧ x.val.2 < y.val.2) ∨
      (x.val.2 = y.val.2 ∧ x.val.1 < y.val.1)) → T.symm x < T.symm y

local instance standardDec {μ : YoungDiagram} : DecidablePred (@standard μ) := fun T => by
  unfold standard
  infer_instance

def ranks (μ : YoungDiagram) : Finset (Fin μ.card ≃ ↥μ.cells) :=
  Finset.univ.filter standard

def descends {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) (a : Fin μ.card) : Prop :=
  ∃ b : Fin μ.card, b.val = a.val + 1 ∧ (T a).val.1 < (T b).val.1

local instance descendsDec {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) :
    DecidablePred (descends T) := fun _ => by unfold descends; infer_instance

def rankMaj {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) : Nat :=
  (Finset.univ.filter (descends T)).sum (fun a => a.val + 1)

theorem rank_bridge (μ : YoungDiagram) : tableaux μ = ranks μ := by
  unfold tableaux ranks
  ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, standard]

theorem major_bridge {μ : YoungDiagram} (T : Fin μ.card ≃ ↥μ.cells) :
    majorIndex μ T = rankMaj T := by
  unfold majorIndex rankMaj
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, descends]

theorem rankCard0 : (ranks d0).card = 1 := by decide
theorem rankCard1 : (ranks d1).card = 1 := by decide
theorem rankCardR : (ranks dR).card = 1 := by decide
theorem rankCardC : (ranks dC).card = 1 := by decide
theorem maj0 : ∀ T ∈ ranks d0, rankMaj T = 0 := by decide
theorem maj1 : ∀ T ∈ ranks d1, rankMaj T = 0 := by decide
theorem majR : ∀ T ∈ ranks dR, rankMaj T = 0 := by decide
theorem majC : ∀ T ∈ ranks dC, rankMaj T = 1 := by decide

theorem theta_pow {K : Type*} [CommRing K] (μ : YoungDiagram) (z : K) (m : Nat)
    (hc : (ranks μ).card = 1) (hm : ∀ T ∈ ranks μ, rankMaj T = m) :
    theta μ z = z ^ m := by
  classical
  unfold theta
  rw [rank_bridge]
  calc
    _ = ∑ _T ∈ ranks μ, z ^ m := Finset.sum_congr rfl (fun T hT => by rw [major_bridge, hm T hT])
    _ = z ^ m := by simp [hc]

@[simp] theorem theta0 {K : Type*} [CommRing K] (z : K) : theta d0 z = 1 := by
  simpa using theta_pow d0 z 0 rankCard0 maj0
@[simp] theorem theta1 {K : Type*} [CommRing K] (z : K) : theta d1 z = 1 := by
  simpa using theta_pow d1 z 0 rankCard1 maj1
@[simp] theorem thetaR {K : Type*} [CommRing K] (z : K) : theta dR z = 1 := by
  simpa using theta_pow dR z 0 rankCardR majR
@[simp] theorem thetaC {K : Type*} [CommRing K] (z : K) : theta dC z = z := by
  simpa using theta_pow dC z 1 rankCardC majC

variable {K : Type*} [CommRing K] {n : Nat}

noncomputable def schurRows (j : Node n) (rows : List Nat) : P K n :=
  Matrix.det (fun a b : Fin rows.length => h (n := n) j (↑rows[a] - (a.val : Int) + (b.val : Int)))

theorem schur_eq_rows (j : Node n) (μ : YoungDiagram) :
    schur (K := K) (n := n) j μ = schurRows j μ.rowLens := by
  unfold schur schurRows
  congr 1
  funext a b
  change h (n := n) j (jt μ a.val b.val) = h (n := n) j (↑(μ.rowLens[a.val]) - (a.val : Int) + (b.val : Int))
  rw [YoungDiagram.get_rowLens]
  rfl

theorem hZero (j : Node n) : h (K := K) (n := n) j 0 = 1 := rfl

@[simp] theorem schur0 (j : Node n) : schur (K := K) (n := n) j d0 = 1 := by
  rw [schur_eq_rows, rows0]
  exact Matrix.det_fin_zero

@[simp] theorem schur1 (j : Node n) : schur (K := K) (n := n) j d1 = h (n := n) j 1 := by
  rw [schur_eq_rows, rows1]
  exact Matrix.det_fin_one _

@[simp] theorem schurR (j : Node n) : schur (K := K) (n := n) j dR = h (n := n) j 2 := by
  rw [schur_eq_rows, rowsR]
  exact Matrix.det_fin_one _

@[simp] theorem schurC (j : Node n) :
    schur (K := K) (n := n) j dC = h (n := n) j 1 ^ 2 - h (n := n) j 2 := by
  rw [schur_eq_rows, rowsC]
  unfold schurRows
  let M : Matrix (Fin 2) (Fin 2) (P K n) := fun a b =>
    h (K := K) (n := n) j (↑([1,1][a.val]) - (a.val : Int) + (b.val : Int))
  change M.det = _
  rw [Matrix.det_fin_two, pow_two]
  change h (n := n) j 1 * h (n := n) j 1 - h (n := n) j 2 * h (n := n) j 0 = _
  rw [hZero, mul_one]

end FockCounterexample.AllSizeSource.Finite

namespace FockCounterexample.AllSizeSource
open scoped Classical BigOperators

variable {K : Type*} [CommRing K] [Nontrivial K] [Algebra Complex K]

/-- The construction lands in weight n and the source shift is a linear endomorphism there.
The other projections identify the coefficient operations used at degree two. -/
theorem sourceFockIdentities (t : Kˣ) (mode : Mode) (n : Nat) (hn : 0 < n) :
    (∀ i : Node n, q (n := n) t i 0 = id) ∧
    (∀ (i : Node n) (a : Nat), 0 < a → q (n := n) t i a 1 = 0) ∧
    (∀ (i j : Node n) (a m : Nat) (f : P K n),
      q (n := n) t i a (h (n := n) j (m : Int) * f) =
        ∑ r ∈ Finset.range (min a m + 1),
          cShift (n := n) t i j r • (h (n := n) j ((m : Int) - (r : Int)) * q (n := n) t i (a-r) f)) ∧
    (∀ c : Matching n, vector t mode c ∈ F K n) ∧
    (∀ i : Node n, ∃ L : Module.End K (F K n),
      ∀ f : F K n, (L f : P K n) = sigma (n := n) t i f) := by
  obtain ⟨_, _, h0, h1, hr, _, _, hv, hs⟩ :=
    CanonicalAllSizeFockShiftIdentities K t 1 mode n hn
  exact ⟨h0, h1, hr, hv, hs⟩

end FockCounterexample.AllSizeSource

namespace FockCounterexample.AllSizeSource.Finite
open FockCounterexample.AllSizeSource
open scoped Classical BigOperators
set_option maxHeartbeats 2000000

theorem univSingleton {ι : Type*} [Fintype ι] [Subsingleton ι] (i : ι) :
    (Finset.univ : Finset ι) = {i} := by
  ext j
  simp [Subsingleton.elim j i]

variable {K : Type*} [CommRing K]

noncomputable abbrev x : P K 2 := h (n := 2) 0 1
noncomputable abbrev y : P K 2 := h (n := 2) 1 1
noncomputable abbrev z : P K 2 := h (n := 2) 2 1
noncomputable abbrev H : P K 2 := h (n := 2) 1 2
noncomputable abbrev E : P K 2 := y ^ 2 - H

noncomputable def partitionSum {n : Nat} (j : Node n) (m : Nat) (a : K) : P K n :=
  ∑ p : Nat.Partition m, theta (YoungDiagram.ofPartition p) a • schur (n := n) j (YoungDiagram.ofPartition p)

@[simp] theorem partitionSum0 {n : Nat} (j : Node n) (a : K) : partitionSum j 0 a = 1 := by
  unfold partitionSum
  rw [univSingleton p0, Finset.sum_singleton]
  simp

@[simp] theorem partitionSum1 {n : Nat} (j : Node n) (a : K) :
    partitionSum j 1 a = h (n := n) j 1 := by
  unfold partitionSum
  rw [univSingleton p1, Finset.sum_singleton]
  simp

@[simp] theorem partitionSum2 {n : Nat} (j : Node n) (a : K) :
    partitionSum j 2 a = h (n := n) j 2 + a • (h (n := n) j 1 ^ 2 - h (n := n) j 2) := by
  unfold partitionSum
  rw [parts2, Finset.sum_insert (by simpa using distinctParts), Finset.sum_singleton]
  simp

theorem vector_terms {n : Nat} (t : Kˣ) (mode : Mode) (c : Matching n) :
    vector t mode c = ∑ k ∈ contents c, (((t ^ (-depth c k) : Kˣ) : K) * phi c k ((t : K) ^ 2)) •
      ∏ j : Node n, partitionSum j (k j) ((t : K) ^ mode.val) := by
  unfold vector
  simp only [partitionSum, Fintype.prod_sum]

theorem prod_node (f : Node 2 → P K 2) : (∏ j, f j) = f 0 * f 1 * f 2 := by
  exact Fin.prod_univ_three _

theorem vectorA (t : Kˣ) (mode : Mode) : vector t mode cA = x * z := by
  rw [vector_terms, contentsA, Finset.sum_singleton, depthA, gaussianOne cA kA _ wordsA]
  simp [prod_node, kA]

theorem vectorB (t : Kˣ) (mode : Mode) :
    vector t mode cB = x*y + y*z + ((t⁻¹ : Kˣ) : K) • H +
      (((t⁻¹ : Kˣ) : K) * (t : K)^mode.val) • E := by
  have hL : kL ∉ ({kM,kR} : Finset (Node 2 → Nat)) := by decide
  have hM : kM ∉ ({kR} : Finset (Node 2 → Nat)) := by decide
  rw [vector_terms, contentsB, Finset.sum_insert hL, Finset.sum_insert hM, Finset.sum_singleton,
    depthL, depthM, depthR, gaussianOne cB kL _ wordsL, gaussianOne cB kM _ wordsM,
    gaussianOne cB kR _ wordsR]
  simp [prod_node, kL, kM, kR, smul_add, smul_smul]
  abel

end FockCounterexample.AllSizeSource.Finite

namespace FockCounterexample.AllSizeSource.Finite
open FockCounterexample.AllSizeSource
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

variable {K : Type*} [CommRing K]

/-- Read the permutation formula directly on the finite list of row lengths. -/
noncomputable def annRows {n : Nat} (t : Kˣ) (i : Node n) (rows : List Nat) (f : P K n) : P K n :=
  ∑ π : Equiv.Perm (Fin rows.length), ((Equiv.Perm.sign π : Int) : K) •
    (List.ofFn (fun a : Fin rows.length => ↑rows[a.val] - (a.val : Int) + ((π a).val : Int))).foldr
      (qInt (n := n) t i) f

theorem ann_eq_rows {n : Nat} (t : Kˣ) (i : Node n) (μ : YoungDiagram) (f : P K n) :
    annihilate (n := n) t i μ f = annRows t i μ.rowLens f := by
  unfold annihilate annRows
  apply Finset.sum_congr rfl
  intro π _
  simp only [YoungDiagram.get_rowLens, jt]

theorem qIntNat {n : Nat} (t : Kˣ) (i : Node n) (a : Nat) (f : P K n) :
    qInt (n := n) t i (a : Int) f = q (n := n) t i a f := by
  simp [qInt]

theorem ann0 {n : Nat} (t : Kˣ) (i : Node n) (f : P K n) :
    annihilate t i d0 f = f := by
  rw [ann_eq_rows, rows0]
  unfold annRows
  change (∑ π : Equiv.Perm (Fin 0), ((Equiv.Perm.sign π : Int) : K) • f) = _
  rw [univSingleton (1 : Equiv.Perm (Fin 0))]
  simp

theorem annSingleRow {n : Nat} (t : Kˣ) (i : Node n) (m : Nat) (f : P K n) :
    annRows t i [m] f = q (n := n) t i m f := by
  unfold annRows
  change (∑ π : Equiv.Perm (Fin 1), ((Equiv.Perm.sign π : Int) : K) •
    (List.ofFn (fun a : Fin 1 => (m : Int) - (a.val : Int) + ((π a).val : Int))).foldr
      (qInt (n := n) t i) f) = _
  rw [univSingleton (1 : Equiv.Perm (Fin 1)), Finset.sum_singleton]
  simpa using qIntNat t i m f

theorem permTwo : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide

theorem annC {n : Nat} (t : Kˣ) (i : Node n) (f : P K n)
    (h0 : ∀ f : P K n, q (n := n) t i 0 f = f) :
    annihilate t i dC f =
      q (n := n) t i 1 (q (n := n) t i 1 f) - q (n := n) t i 2 f := by
  rw [ann_eq_rows, rowsC]
  unfold annRows
  let term (π : Equiv.Perm (Fin 2)) :=
    ((Equiv.Perm.sign π : Int) : K) •
      (List.ofFn (fun a : Fin 2 => (1 : Int) - (a.val : Int) + ((π a).val : Int))).foldr
        (qInt (n := n) t i) f
  change (∑ π : Equiv.Perm (Fin 2), term π) = _
  have hneq : (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap 0 1} : Finset _) := by decide
  rw [permTwo, Finset.sum_insert hneq, Finset.sum_singleton]
  have e1 : term 1 = q (n := n) t i 1 (q (n := n) t i 1 f) := by
    unfold term
    simp only [map_one, Units.val_one, Int.cast_one, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil]
    change (1 : K) • qInt (n := n) t i 1 (qInt (n := n) t i 1 f) = _
    simp only [one_smul, ← Int.ofNat_one, qIntNat]
  have es : term (Equiv.swap 0 1) = -(q (n := n) t i 2 f) := by
    unfold term
    simp only [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil]
    change (-1 : K) • qInt (n := n) t i 2 (qInt (n := n) t i 0 f) = _
    rw [show (2 : Int) = (↑(2 : Nat) : Int) from rfl, qIntNat,
      show (0 : Int) = (↑(0 : Nat) : Int) from rfl, qIntNat, h0, neg_one_smul]
  rw [e1, es, sub_eq_add_neg]

@[simp] theorem stat0 : statistic d0 = 0 := by
  have hr : durfee d0 = 0 := by
    unfold durfee
    rw [rows0]
    decide
  unfold statistic
  simp only [hr]
  have hcard : d0.card = 0 := by decide
  norm_num [hcard]

@[simp] theorem stat1 : statistic d1 = 1 := by
  have hr : durfee d1 = 1 := by
    unfold durfee
    rw [rows1]
    decide
  unfold statistic
  simp only [hr]
  have hrow : d1.rowLen 0 = 1 := by
    rw [← YoungDiagram.get_rowLens (h := by rw [rows1]; decide)]
    simp [rows1]
  rw [Finset.sum_range_one, hrow]
  have hcard : d1.card = 1 := by decide
  norm_num [hcard]

@[simp] theorem statR : statistic dR = 2 := by
  have hr : durfee dR = 1 := by
    unfold durfee
    rw [rowsR]
    decide
  unfold statistic
  simp only [hr]
  have hrow : dR.rowLen 0 = 2 := by
    rw [← YoungDiagram.get_rowLens (h := by rw [rowsR]; decide)]
    simp [rowsR]
  rw [Finset.sum_range_one, hrow]
  have hcard : dR.card = 2 := by decide
  norm_num [hcard]

@[simp] theorem statC : statistic dC = 0 := by
  have hr : durfee dC = 1 := by
    unfold durfee
    rw [rowsC]
    decide
  unfold statistic
  simp only [hr]
  have hrow : dC.rowLen 0 = 1 := by
    rw [← YoungDiagram.get_rowLens (h := by rw [rowsC]; decide)]
    simp [rowsC]
  rw [Finset.sum_range_one, hrow]
  have hcard : dC.card = 2 := by decide
  norm_num [hcard]

section Contractions

-- The same-node formula from Nge p. 82 has a typo in its rational shorthand:
-- at r = 1 that shorthand gives 1, while the finite definition gives t⁻¹+t.
-- The adjacent case used here is the source's positive coefficient 1.
theorem adjacent_shifts [Nontrivial K] [Algebra Complex K] (t : Kˣ) :
    q (n := 2) t 1 1 (x*z) = x+z ∧
    q (n := 2) t 1 2 (x*z) = 1 ∧
    q (n := 2) t 1 1 (x+z) = 2 := by
  obtain ⟨hzero, hone, hr, _, _⟩ := sourceFockIdentities t Mode.displayed 2 (by decide)
  have h0 (f : P K 2) : q (n := 2) t 1 0 f = f := congrFun (hzero 1) f
  have hunit1 := hone 1 1 (by decide)
  have hunit2 := hone 1 2 (by decide)
  have cl0 : cShift (n := 2) t 1 0 0 = 1 := by simp [cShift]
  have cl1 : cShift (n := 2) t 1 0 1 = 1 := by simp [cShift]
  have cr0 : cShift (n := 2) t 1 2 0 = 1 := by simp [cShift]
  have cr1 : cShift (n := 2) t 1 2 1 = 1 := by simp [cShift]
  have hz1 : q (n := 2) t 1 1 z = 1 := by
    change q (n := 2) t 1 1 (h (n := 2) 2 (↑(1 : Nat) : Int)) = 1
    rw [← mul_one (h (n := 2) 2 (↑(1 : Nat) : Int)), hr]
    simp [Finset.sum_range_succ, cr0, cr1, hunit1, h0, hZero]
  have hz2 : q (n := 2) t 1 2 z = 0 := by
    change q (n := 2) t 1 2 (h (n := 2) 2 (↑(1 : Nat) : Int)) = 0
    rw [← mul_one (h (n := 2) 2 (↑(1 : Nat) : Int)), hr]
    simp [Finset.sum_range_succ, cr0, cr1, hunit1, hunit2, hZero]
  have hx1 : q (n := 2) t 1 1 x = 1 := by
    change q (n := 2) t 1 1 (h (n := 2) 0 (↑(1 : Nat) : Int)) = 1
    rw [← mul_one (h (n := 2) 0 (↑(1 : Nat) : Int)), hr]
    simp [Finset.sum_range_succ, cl0, cl1, hunit1, h0, hZero]
  refine ⟨?_, ?_, ?_⟩
  · change q (n := 2) t 1 1 (h (n := 2) 0 (↑(1 : Nat) : Int) * z) = _
    rw [hr]
    simp [Finset.sum_range_succ, cl0, cl1, hz1, h0, hZero, x]
  · change q (n := 2) t 1 2 (h (n := 2) 0 (↑(1 : Nat) : Int) * z) = _
    rw [hr]
    simp [Finset.sum_range_succ, cl0, cl1, hz1, hz2, hZero]
  · unfold q
    rw [map_add, map_add]
    change q (n := 2) t 1 1 x + q (n := 2) t 1 1 z = _
    rw [hx1, hz1, one_add_one_eq_two]

theorem sumFourParts {S : Type*} [AddCommMonoid S] (f : (m : Nat) → Nat.Partition m → S) :
    (∑ m ∈ Finset.range 3, ∑ p : Nat.Partition m, f m p) =
      f 0 p0 + f 1 p1 + (f 2 pR + f 2 pC) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    univSingleton p0, Finset.sum_singleton, univSingleton p1, Finset.sum_singleton,
    parts2, Finset.sum_insert (by simpa using distinctParts), Finset.sum_singleton]

private noncomputable def sigmaTerm (t : Kˣ) (m : Nat) (p : Nat.Partition m) : P K 2 :=
  let μ := YoungDiagram.ofPartition p
  let d := statistic μ
  ((↑((-1 : Kˣ) ^ d) * ↑(t ^ (-d))) : K) •
    (schur (n := 2) 1 μ * annihilate (n := 2) t 1 μ.transpose (x*z))

private theorem sigmaTerm0 (t : Kˣ) : sigmaTerm t 0 p0 = x*z := by
  simp [sigmaTerm, ann0]

private theorem sigmaTerm1 (t : Kˣ)
    (hq : q (n := 2) t 1 1 (x*z) = x+z) :
    sigmaTerm t 1 p1 = -(((t⁻¹ : Kˣ) : K) • (y*(x+z))) := by
  have ho : annihilate (n := 2) t 1 d1 (x*z) = x+z := by
    rw [ann_eq_rows, rows1, annSingleRow, hq]
  simp [sigmaTerm, ho, y]

private theorem sigmaTermR (t : Kˣ) (hc : annihilate (n := 2) t 1 dC (x*z) = 1) :
    sigmaTerm t 2 pR = (((t ^ (-2 : Int)) : Kˣ) : K) • H := by
  have hsign : (-1 : Kˣ) ^ (2 : Int) = 1 := by rw [zpow_ofNat]; simp
  simp only [sigmaTerm, diaR, statR, transR, hc, schurR, hsign, Units.val_one, one_mul, mul_one, H]

private theorem sigmaTermC (t : Kˣ) (hq : q (n := 2) t 1 2 (x*z) = 1) :
    sigmaTerm t 2 pC = E := by
  have hr : annihilate (n := 2) t 1 dR (x*z) = 1 := by
    rw [ann_eq_rows, rowsR, annSingleRow, hq]
  simp [sigmaTerm, hr, E, y, H]

-- Appendix A, Theorem 10, operator calculation. Evaluate each partition
-- term in the actual degree-two truncation over the arbitrary ring.
-- The finite ContractionsAndBraidImage proof uses a Laurent-specific
-- operator presentation. Here the generic shift theorem gives the
-- contractions in the reviewed all-size presentation.
theorem sigma_xz [Nontrivial K] [Algebra Complex K] (t : Kˣ) :
    sigma (n := 2) t 1 (x*z) = x*z - ((t⁻¹ : Kˣ) : K) • (x*y+y*z) +
      (((t ^ (-2 : Int)) : Kˣ) : K) • H + E := by
  obtain ⟨hzero, _, _, _, _⟩ := sourceFockIdentities t Mode.displayed 2 (by decide)
  obtain ⟨q1, q2, qsum⟩ := adjacent_shifts t
  have hc : annihilate (n := 2) t 1 dC (x*z) = 1 := by
    rw [annC _ _ _ (congrFun (hzero 1)), q1, qsum, q2]
    norm_num
  change (∑ m ∈ Finset.range 3, ∑ p : Nat.Partition m, sigmaTerm t m p) = _
  rw [sumFourParts, sigmaTerm0, sigmaTerm1 t q1, sigmaTermR t hc, sigmaTermC t q2]
  rw [sub_eq_add_neg, mul_add, mul_comm y x]
  abel

end Contractions

end FockCounterexample.AllSizeSource.Finite

namespace FockCounterexample.AllSizeSource.Finite
open FockCounterexample.AllSizeSource
open scoped Classical BigOperators
set_option maxHeartbeats 2000000

variable {K : Type*} [CommRing K]

noncomputable def ex (j : Node 2) (m : PNat) (d : Nat) : Creator 2 →₀ Nat :=
  Finsupp.single (j,m) d

noncomputable def cert (t : Kˣ) : P K 2 →ₗ[K] K :=
  ((t : K)^2) • (MvPolynomial.lcoeff K (ex 1 2 1) + MvPolynomial.lcoeff K (ex 1 1 2))
    - (t : K) • MvPolynomial.lcoeff K (ex 0 1 1 + ex 1 1 1)

theorem monomial_xz : (x*z : P K 2) = MvPolynomial.monomial (ex 0 1 1 + ex 2 1 1) 1 := by
  change (MvPolynomial.monomial (ex 0 1 1) (1 : K)) * MvPolynomial.monomial (ex 2 1 1) 1 = _
  rw [MvPolynomial.monomial_mul_monomial, one_mul]

theorem monomial_xy : (x*y : P K 2) = MvPolynomial.monomial (ex 0 1 1 + ex 1 1 1) 1 := by
  change (MvPolynomial.monomial (ex 0 1 1) (1 : K)) * MvPolynomial.monomial (ex 1 1 1) 1 = _
  rw [MvPolynomial.monomial_mul_monomial, one_mul]

theorem monomial_yz : (y*z : P K 2) = MvPolynomial.monomial (ex 1 1 1 + ex 2 1 1) 1 := by
  change (MvPolynomial.monomial (ex 1 1 1) (1 : K)) * MvPolynomial.monomial (ex 2 1 1) 1 = _
  rw [MvPolynomial.monomial_mul_monomial, one_mul]

theorem monomial_H : (H : P K 2) = MvPolynomial.monomial (ex 1 2 1) 1 := rfl

theorem monomial_yy : (y^2 : P K 2) = MvPolynomial.monomial (ex 1 1 2) 1 := by
  exact MvPolynomial.X_pow_eq_monomial

theorem cert_monomial (t : Kˣ) (d : Creator 2 →₀ Nat) :
    cert t (MvPolynomial.monomial d 1) =
      (t : K)^2 * ((if d = ex 1 2 1 then 1 else 0) + (if d = ex 1 1 2 then 1 else 0)) -
        (t : K) * (if d = ex 0 1 1 + ex 1 1 1 then 1 else 0) := by
  simp [cert, MvPolynomial.coeff_monomial, mul_add]

-- All other creation exponents are zero. A differing coordinate witnesses
-- each required inequality of finitely supported exponents.
private theorem exp_xz_H : ex 0 1 1 + ex 2 1 1 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0,1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh
private theorem exp_xz_yy : ex 0 1 1 + ex 2 1 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_xz_xy : ex 0 1 1 + ex 2 1 1 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (2, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_xy_H : ex 0 1 1 + ex 1 1 1 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_xy_yy : ex 0 1 1 + ex 1 1 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_yz_H : ex 1 1 1 + ex 2 1 1 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (2, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_yz_yy : ex 1 1 1 + ex 2 1 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (2, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_yz_xy : ex 1 1 1 + ex 2 1 1 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_H_yy : ex 1 2 1 ≠ ex 1 1 2 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (1, 2)) h
  simp [ex, Prod.mk.injEq] at hh

private theorem exp_H_xy : ex 1 2 1 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (1, 2)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

private theorem exp_yy_H : ex 1 1 2 ≠ ex 1 2 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (1, 2)) h
  simp [ex, Prod.mk.injEq] at hh

private theorem exp_yy_xy : ex 1 1 2 ≠ ex 0 1 1 + ex 1 1 1 := by
  intro h
  have hh := congrArg (fun d : Creator 2 →₀ Nat => d (0, 1)) h
  simp [ex, Finsupp.add_apply, Prod.mk.injEq] at hh

theorem cert_xz (t : Kˣ) : cert t (x*z) = 0 := by
  rw [monomial_xz, cert_monomial]
  simp only [ite_eq_right exp_xz_H, ite_eq_right exp_xz_yy, ite_eq_right exp_xz_xy]
  simp

theorem cert_xy (t : Kˣ) : cert t (x*y) = -(t : K) := by
  rw [monomial_xy, cert_monomial]
  simp only [ite_eq_right exp_xy_H, ite_eq_right exp_xy_yy]
  simp

theorem cert_yz (t : Kˣ) : cert t (y*z) = 0 := by
  rw [monomial_yz, cert_monomial]
  simp only [ite_eq_right exp_yz_H, ite_eq_right exp_yz_yy, ite_eq_right exp_yz_xy]
  simp

theorem cert_H (t : Kˣ) : cert t (H) = (t : K)^2 := by
  rw [monomial_H, cert_monomial]
  simp only [ite_eq_right exp_H_yy, ite_eq_right exp_H_xy]
  simp

theorem cert_yy (t : Kˣ) : cert t (y^2) = (t : K)^2 := by
  rw [monomial_yy, cert_monomial]
  simp only [ite_eq_right exp_yy_H, ite_eq_right exp_yy_xy]
  simp

theorem cert_E (t : Kˣ) : cert t E = 0 := by
  rw [map_sub, cert_yy, cert_H, sub_self]

theorem cert_vector (t : Kˣ) (mode : Mode) (c : Matching 2) : cert t (vector t mode c) = 0 := by
  have hu : (((t⁻¹ : Kˣ) : K)) * (t : K) = 1 := t.inv_val
  rcases matchingCases c with rfl | rfl
  · rw [vectorA, cert_xz]
  · rw [vectorB]
    simp only [map_add, LinearMap.map_smul, cert_xy, cert_yz, cert_H, cert_E,
      smul_eq_mul, add_zero, mul_zero]
    calc
      -(t : K) + ((t⁻¹ : Kˣ) : K) * (t : K)^2 =
          -(t : K) + ((((t⁻¹ : Kˣ) : K)) * (t : K)) * (t : K) := by rw [pow_two, mul_assoc]
      _ = 0 := by rw [hu, one_mul, neg_add_cancel]

variable [Nontrivial K] [Algebra Complex K]

theorem cert_sigma (t : Kˣ) : cert t (sigma (n := 2) t 1 (x*z)) = 2 := by
  have hu : (((t⁻¹ : Kˣ) : K)) * (t : K) = 1 := t.inv_val
  have hu2 : (((t ^ (-2 : Int) : Kˣ) : K)) * (t : K)^2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
    norm_num
  rw [sigma_xz]
  simp only [map_add, map_sub, LinearMap.map_smul, cert_xz, cert_xy, cert_yz, cert_H,
    cert_yy, sub_self, smul_eq_mul, add_zero, zero_add, mul_neg, hu, hu2,
    sub_neg_eq_add, one_add_one_eq_two]

-- The coefficient functional vanishes on the entire span. Compatibility
-- applies to the actual iterated-subtype element with underlying polynomial xz.
theorem uniformRefutation (t A : Kˣ) (mode : Mode) :
    ¬ FullInheritedTLClaim K t A mode := by
  intro hclaim
  obtain ⟨U, _, _, _, compatible⟩ := hclaim 2 (by decide)
  have spanKer : Submodule.span K (Set.range (vector (n := 2) t mode)) ≤ LinearMap.ker (cert t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    exact cert_vector t mode c
  have hdegree : x*z ∈ F K 2 := by
    have hv := (sourceFockIdentities t mode 2 (by decide)).2.2.2.1 cA
    rwa [vectorA] at hv
  let f : F K 2 := ⟨x*z, hdegree⟩
  have hspan : f ∈ W 2 t mode := by
    change x*z ∈ Submodule.span K (Set.range (vector (n := 2) t mode))
    rw [← vectorA t mode]
    exact Submodule.subset_span ⟨cA, rfl⟩
  let w : W 2 t mode := ⟨f, hspan⟩
  let out : W 2 t mode :=
    (show Module.End K (W 2 t mode) from (A : K) • U 1 + ((A⁻¹ : Kˣ) : K) • LinearMap.id) w
  have eqOut : sigma (n := 2) t 1 (x*z) = (out.val.val : P K 2) := compatible 1 w
  have hout : (out.val.val : P K 2) ∈ Submodule.span K (Set.range (vector (n := 2) t mode)) :=
    out.property
  have hval : cert t (out.val.val : P K 2) = 0 := spanKer hout
  have twoZero : (2 : K) = 0 := (cert_sigma t).symm.trans ((congrArg (cert t) eqOut).trans hval)
  have half : (2 : K) * algebraMap Complex K ((2 : Complex)⁻¹) = 1 := by
    rw [← map_ofNat (algebraMap Complex K), ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  rw [twoZero, zero_mul] at half
  exact zero_ne_one half

end FockCounterexample.AllSizeSource.Finite

theorem ngeAcceptedTypeConnection :
  (show Prop from by
  classical
  exact
    ∀ (K : Type*) [_root_.CommRing K] [_root_.Nontrivial K] [_root_.Algebra _root_.Complex K],
    let Mode := {e : _root_.Nat // e = 1 ∨ e = 2}
    let FullInheritedTLClaim (t A : Kˣ) (mode : Mode) : Prop :=
      let delta : K := -(((A ^ (2 : _root_.Int) : Kˣ) : K) +
        ((A ^ (-2 : _root_.Int) : Kˣ) : K))
      ∀ n : _root_.Nat, 1 ≤ n →
      let Point := _root_.Fin (2 * n)
      let Node := _root_.Fin (2 * n - 1)
      let Match := {c : Point → Point //
        _root_.Function.Involutive c ∧ (∀ a, c a ≠ a) ∧
          ∀ a b, ¬ (a < b ∧ b < c a ∧ c a < c b)}
      let Arc := fun c : Match => {a : Point // a < c.val a}
      let covers := fun (c : Match) (v : Arc c) (j : Node) =>
        v.val.val ≤ j.val ∧ j.val < (c.val v.val).val
      let below := fun (c : Match) (w v : Arc c) =>
        v.val < w.val ∧ c.val w.val < c.val v.val
      let children := fun (c : Match) (v : Arc c) =>
        _root_.Finset.filter (fun w : Arc c =>
          below c w v ∧ ¬ ∃ u : Arc c, below c w u ∧ below c u v) _root_.Finset.univ
      let direct := fun (c : Match) (v : Arc c) (j : Node) =>
        covers c v j ∧ ¬ ∃ w : Arc c, below c w v ∧ covers c w j
      let content := fun (c : Match) (α : Arc c → Node) (j : Node) =>
        (_root_.Finset.filter (fun v : Arc c => α v = j) _root_.Finset.univ).card
      let contents := fun c : Match =>
        (_root_.Finset.filter (fun α : Arc c → Node => ∀ v, covers c v (α v))
          _root_.Finset.univ).image (content c)
      let subtreeSize := fun (c : Match) (v : Arc c) =>
        (_root_.Finset.filter (fun w : Arc c => w = v ∨ below c w v) _root_.Finset.univ).card
      let surplus := fun (c : Match) (k : Node → _root_.Nat) (v : Arc c) =>
        (_root_.Finset.sum (_root_.Finset.filter (covers c v) _root_.Finset.univ) k) - subtreeSize c v
      let height := fun (c : Match) (j : Node) =>
        (_root_.Finset.filter (fun v : Arc c => covers c v j) _root_.Finset.univ).card
      let strictPairs := fun c : Match =>
        (_root_.Finset.filter (fun p : Arc c × Arc c => below c p.2 p.1) _root_.Finset.univ).card
      let depth := fun (c : Match) (k : Node → _root_.Nat) =>
        (_root_.Finset.sum _root_.Finset.univ (fun j : Node => (k j : _root_.Int) * (height c j : _root_.Int)))
          - (n : _root_.Int) - (strictPairs c : _root_.Int)
      let multiplicity := fun (c : Match) (k : Node → _root_.Nat) (v : Arc c) (j : Node) =>
        (if direct c v j then k j else 0) +
          _root_.Finset.sum ((children c v).filter (fun w => w.val.val = j.val)) (surplus c k)
      let originWords := fun (c : Match) (k : Node → _root_.Nat) (v : Arc c) =>
        _root_.Finset.filter (fun ω : _root_.Fin (surplus c k v + 1) → Node =>
          ∀ j : Node, (_root_.Finset.filter (fun a => ω a = j) _root_.Finset.univ).card =
            multiplicity c k v j) _root_.Finset.univ
      let inv := fun (m : _root_.Nat) (ω : _root_.Fin m → Node) =>
        (_root_.Finset.filter (fun p : _root_.Fin m × _root_.Fin m => p.1 < p.2 ∧ ω p.2 < ω p.1)
          _root_.Finset.univ).card
      let phi := fun (c : Match) (k : Node → _root_.Nat) (z : K) =>
        _root_.Finset.prod _root_.Finset.univ (fun v : Arc c =>
          _root_.Finset.sum (originWords c k v) (fun ω => z ^ inv (surplus c k v + 1) ω))
      let tableaux := fun μ : _root_.YoungDiagram =>
        _root_.Finset.filter (fun T : _root_.Fin μ.card ≃ ↥μ.cells =>
          ∀ x y : ↥μ.cells,
            ((x.val.1 = y.val.1 ∧ x.val.2 < y.val.2) ∨
              (x.val.2 = y.val.2 ∧ x.val.1 < y.val.1)) → T.symm x < T.symm y)
          _root_.Finset.univ
      let maj := fun (μ : _root_.YoungDiagram) (T : _root_.Fin μ.card ≃ ↥μ.cells) =>
        _root_.Finset.sum (_root_.Finset.filter (fun a : _root_.Fin μ.card =>
          ∃ b : _root_.Fin μ.card, b.val = a.val + 1 ∧ (T a).val.1 < (T b).val.1)
          _root_.Finset.univ) (fun a => a.val + 1)
      let theta := fun (μ : _root_.YoungDiagram) (z : K) =>
        _root_.Finset.sum (tableaux μ) (fun T => z ^ maj μ T)
      let Creator := Node × _root_.PNat
      let P := _root_.MvPolynomial Creator K
      let deg := fun d : _root_.Nat =>
        _root_.MvPolynomial.weightedHomogeneousSubmodule K (fun v : Creator => v.2.val) d
      let h : Node → _root_.Int → P := fun j m =>
        if hm : 0 < m.toNat then
          _root_.MvPolynomial.X (R := K) ((j, ⟨m.toNat, hm⟩) : Creator)
        else if m = 0 then (1 : P) else 0
      let cShift := fun (i j : Node) (r : _root_.Nat) =>
        if i = j then
          _root_.Finset.sum (_root_.Finset.range (r + 1))
            (fun a => (((t ^ (-(r : _root_.Int) + 2 * (a : _root_.Int))) : Kˣ) : K))
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
          if r ≤ 1 then (1 : K) else 0
        else if r = 0 then (1 : K) else 0
      let Q : Node → (P →ₐ[K] _root_.Polynomial P) := fun i =>
        _root_.MvPolynomial.aeval (R := K) (fun v : Creator =>
          _root_.Finset.sum (_root_.Finset.range (v.2.val + 1)) (fun r =>
            _root_.Polynomial.monomial r
              (cShift i v.1 r • h v.1 ((v.2.val : _root_.Int) - (r : _root_.Int)))))
      let q := fun (i : Node) (a : _root_.Nat) (f : P) =>
        _root_.Polynomial.lcoeff P a (Q i f)
      let qInt : Node → _root_.Int → P → P := fun i a f =>
        if 0 ≤ a then q i a.toNat f else 0
      let jt := fun (μ : _root_.YoungDiagram) (a b : _root_.Nat) =>
        (μ.rowLen a : _root_.Int) - (a : _root_.Int) + (b : _root_.Int)
      let schur : Node → _root_.YoungDiagram → P := fun j μ =>
        _root_.Matrix.det (fun a b : _root_.Fin μ.rowLens.length => h j (jt μ a.val b.val))
      let annihilate : Node → _root_.YoungDiagram → P → P := fun i μ f =>
        _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Equiv.Perm (_root_.Fin μ.rowLens.length)))
          (fun π =>
            ((_root_.Equiv.Perm.sign π : _root_.Int) : K) •
              (_root_.List.ofFn (fun a : _root_.Fin μ.rowLens.length => jt μ a.val (π a).val)).foldr
                (qInt i) f)
      let durfee := fun μ : _root_.YoungDiagram =>
        (_root_.Finset.filter (fun a : _root_.Nat => (a, a) ∈ μ.cells)
          (_root_.Finset.range μ.rowLens.length)).card
      let statistic := fun μ : _root_.YoungDiagram =>
        let r := durfee μ
        2 * (_root_.Finset.sum (_root_.Finset.range r) (fun a => (μ.rowLen a : _root_.Int))) -
          (μ.card : _root_.Int) - (r : _root_.Int) ^ (2 : _root_.Nat) + (r : _root_.Int)
      let sigma := fun (i : Node) (f : P) =>
        _root_.Finset.sum (_root_.Finset.range (n + 1)) (fun m =>
          _root_.Finset.sum _root_.Finset.univ (fun partition : _root_.Nat.Partition m =>
            let μ := _root_.YoungDiagram.ofPartition partition
            let d := statistic μ
            (↑((-1 : Kˣ) ^ d) * ↑(t ^ (-d)) : K) •
              (schur i μ * annihilate i μ.transpose f)))
      let vector := fun c : Match =>
        _root_.Finset.sum (contents c) (fun k =>
          ((((t ^ (-depth c k)) : Kˣ) : K) * phi c k ((t : K) ^ (2 : _root_.Nat))) •
            _root_.Finset.sum _root_.Finset.univ (fun partitions : (j : Node) → _root_.Nat.Partition (k j) =>
              _root_.Finset.prod _root_.Finset.univ (fun j : Node =>
                let μ := _root_.YoungDiagram.ofPartition (partitions j)
                theta μ ((t : K) ^ mode.val) • schur j μ)))
      let F := deg n
      let W : _root_.Submodule K F :=
        _root_.Submodule.comap (_root_.Submodule.subtype F)
          (_root_.Submodule.span K (_root_.Set.range vector))
      let iota := _root_.Submodule.subtype W
      let embed := _root_.Submodule.subtype F
      ∃ U : Node → _root_.Module.End K W,
        (∀ i : Node, _root_.LinearMap.comp (U i) (U i) = delta • U i) ∧
        (∀ i j : Node, j.val = i.val + 1 →
          _root_.LinearMap.comp (U i) (_root_.LinearMap.comp (U j) (U i)) = U i ∧
          _root_.LinearMap.comp (U j) (_root_.LinearMap.comp (U i) (U j)) = U j) ∧
        (∀ i j : Node, i.val + 1 < j.val ∨ j.val + 1 < i.val →
          _root_.LinearMap.comp (U i) (U j) = _root_.LinearMap.comp (U j) (U i)) ∧
        (∀ (i : Node) (w : W),
          sigma i (embed (iota w)) =
            embed (iota (((A : K) • U i + ((A⁻¹ : Kˣ) : K) •
              (_root_.LinearMap.id : _root_.Module.End K W)) w)))
    ∀ (t A : Kˣ) (mode : Mode), ¬ FullInheritedTLClaim t A mode) =
  (∀ (K : Type*) [CommRing K] [Nontrivial K] [Algebra Complex K] (t A : Kˣ)
      (mode : FockCounterexample.AllSizeSource.Mode),
    ¬ FockCounterexample.AllSizeSource.FullInheritedTLClaim K t A mode) := rfl

theorem ngeOriginalConjectureConnection :
    NgeOriginalConjecture =
      (∃ A : (LaurentPolynomial Complex)ˣ,
        FockCounterexample.AllSizeSource.FullInheritedTLClaim (LaurentPolynomial Complex)
          FockCounterexample.AllSizeSource.formalT A FockCounterexample.AllSizeSource.Mode.displayed) := rfl

theorem ngeOriginalConjectureRefuted : ¬ NgeOriginalConjecture := by
  rintro ⟨A, hA⟩
  exact FockCounterexample.AllSizeSource.Finite.uniformRefutation
    FockCounterexample.AllSizeSource.formalT A FockCounterexample.AllSizeSource.Mode.displayed hA

theorem OriginalAllSizeInheritedTemperleyLiebConjectureRefutation : (show Prop from by
  classical
  exact
    ∀ (K : Type*) [_root_.CommRing K] [_root_.Nontrivial K] [_root_.Algebra _root_.Complex K],
    let Mode := {e : _root_.Nat // e = 1 ∨ e = 2}
    let FullInheritedTLClaim (t A : Kˣ) (mode : Mode) : Prop :=
      let delta : K := -(((A ^ (2 : _root_.Int) : Kˣ) : K) +
        ((A ^ (-2 : _root_.Int) : Kˣ) : K))
      ∀ n : _root_.Nat, 1 ≤ n →
      let Point := _root_.Fin (2 * n)
      let Node := _root_.Fin (2 * n - 1)
      let Match := {c : Point → Point //
        _root_.Function.Involutive c ∧ (∀ a, c a ≠ a) ∧
          ∀ a b, ¬ (a < b ∧ b < c a ∧ c a < c b)}
      let Arc := fun c : Match => {a : Point // a < c.val a}
      let covers := fun (c : Match) (v : Arc c) (j : Node) =>
        v.val.val ≤ j.val ∧ j.val < (c.val v.val).val
      let below := fun (c : Match) (w v : Arc c) =>
        v.val < w.val ∧ c.val w.val < c.val v.val
      let children := fun (c : Match) (v : Arc c) =>
        _root_.Finset.filter (fun w : Arc c =>
          below c w v ∧ ¬ ∃ u : Arc c, below c w u ∧ below c u v) _root_.Finset.univ
      let direct := fun (c : Match) (v : Arc c) (j : Node) =>
        covers c v j ∧ ¬ ∃ w : Arc c, below c w v ∧ covers c w j
      let content := fun (c : Match) (α : Arc c → Node) (j : Node) =>
        (_root_.Finset.filter (fun v : Arc c => α v = j) _root_.Finset.univ).card
      let contents := fun c : Match =>
        (_root_.Finset.filter (fun α : Arc c → Node => ∀ v, covers c v (α v))
          _root_.Finset.univ).image (content c)
      let subtreeSize := fun (c : Match) (v : Arc c) =>
        (_root_.Finset.filter (fun w : Arc c => w = v ∨ below c w v) _root_.Finset.univ).card
      let surplus := fun (c : Match) (k : Node → _root_.Nat) (v : Arc c) =>
        (_root_.Finset.sum (_root_.Finset.filter (covers c v) _root_.Finset.univ) k) - subtreeSize c v
      let height := fun (c : Match) (j : Node) =>
        (_root_.Finset.filter (fun v : Arc c => covers c v j) _root_.Finset.univ).card
      let strictPairs := fun c : Match =>
        (_root_.Finset.filter (fun p : Arc c × Arc c => below c p.2 p.1) _root_.Finset.univ).card
      let depth := fun (c : Match) (k : Node → _root_.Nat) =>
        (_root_.Finset.sum _root_.Finset.univ (fun j : Node => (k j : _root_.Int) * (height c j : _root_.Int)))
          - (n : _root_.Int) - (strictPairs c : _root_.Int)
      let multiplicity := fun (c : Match) (k : Node → _root_.Nat) (v : Arc c) (j : Node) =>
        (if direct c v j then k j else 0) +
          _root_.Finset.sum ((children c v).filter (fun w => w.val.val = j.val)) (surplus c k)
      let originWords := fun (c : Match) (k : Node → _root_.Nat) (v : Arc c) =>
        _root_.Finset.filter (fun ω : _root_.Fin (surplus c k v + 1) → Node =>
          ∀ j : Node, (_root_.Finset.filter (fun a => ω a = j) _root_.Finset.univ).card =
            multiplicity c k v j) _root_.Finset.univ
      let inv := fun (m : _root_.Nat) (ω : _root_.Fin m → Node) =>
        (_root_.Finset.filter (fun p : _root_.Fin m × _root_.Fin m => p.1 < p.2 ∧ ω p.2 < ω p.1)
          _root_.Finset.univ).card
      let phi := fun (c : Match) (k : Node → _root_.Nat) (z : K) =>
        _root_.Finset.prod _root_.Finset.univ (fun v : Arc c =>
          _root_.Finset.sum (originWords c k v) (fun ω => z ^ inv (surplus c k v + 1) ω))
      let tableaux := fun μ : _root_.YoungDiagram =>
        _root_.Finset.filter (fun T : _root_.Fin μ.card ≃ ↥μ.cells =>
          ∀ x y : ↥μ.cells,
            ((x.val.1 = y.val.1 ∧ x.val.2 < y.val.2) ∨
              (x.val.2 = y.val.2 ∧ x.val.1 < y.val.1)) → T.symm x < T.symm y)
          _root_.Finset.univ
      let maj := fun (μ : _root_.YoungDiagram) (T : _root_.Fin μ.card ≃ ↥μ.cells) =>
        _root_.Finset.sum (_root_.Finset.filter (fun a : _root_.Fin μ.card =>
          ∃ b : _root_.Fin μ.card, b.val = a.val + 1 ∧ (T a).val.1 < (T b).val.1)
          _root_.Finset.univ) (fun a => a.val + 1)
      let theta := fun (μ : _root_.YoungDiagram) (z : K) =>
        _root_.Finset.sum (tableaux μ) (fun T => z ^ maj μ T)
      let Creator := Node × _root_.PNat
      let P := _root_.MvPolynomial Creator K
      let deg := fun d : _root_.Nat =>
        _root_.MvPolynomial.weightedHomogeneousSubmodule K (fun v : Creator => v.2.val) d
      let h : Node → _root_.Int → P := fun j m =>
        if hm : 0 < m.toNat then
          _root_.MvPolynomial.X (R := K) ((j, ⟨m.toNat, hm⟩) : Creator)
        else if m = 0 then (1 : P) else 0
      let cShift := fun (i j : Node) (r : _root_.Nat) =>
        if i = j then
          _root_.Finset.sum (_root_.Finset.range (r + 1))
            (fun a => (((t ^ (-(r : _root_.Int) + 2 * (a : _root_.Int))) : Kˣ) : K))
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then
          if r ≤ 1 then (1 : K) else 0
        else if r = 0 then (1 : K) else 0
      let Q : Node → (P →ₐ[K] _root_.Polynomial P) := fun i =>
        _root_.MvPolynomial.aeval (R := K) (fun v : Creator =>
          _root_.Finset.sum (_root_.Finset.range (v.2.val + 1)) (fun r =>
            _root_.Polynomial.monomial r
              (cShift i v.1 r • h v.1 ((v.2.val : _root_.Int) - (r : _root_.Int)))))
      let q := fun (i : Node) (a : _root_.Nat) (f : P) =>
        _root_.Polynomial.lcoeff P a (Q i f)
      let qInt : Node → _root_.Int → P → P := fun i a f =>
        if 0 ≤ a then q i a.toNat f else 0
      let jt := fun (μ : _root_.YoungDiagram) (a b : _root_.Nat) =>
        (μ.rowLen a : _root_.Int) - (a : _root_.Int) + (b : _root_.Int)
      let schur : Node → _root_.YoungDiagram → P := fun j μ =>
        _root_.Matrix.det (fun a b : _root_.Fin μ.rowLens.length => h j (jt μ a.val b.val))
      let annihilate : Node → _root_.YoungDiagram → P → P := fun i μ f =>
        _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Equiv.Perm (_root_.Fin μ.rowLens.length)))
          (fun π =>
            ((_root_.Equiv.Perm.sign π : _root_.Int) : K) •
              (_root_.List.ofFn (fun a : _root_.Fin μ.rowLens.length => jt μ a.val (π a).val)).foldr
                (qInt i) f)
      let durfee := fun μ : _root_.YoungDiagram =>
        (_root_.Finset.filter (fun a : _root_.Nat => (a, a) ∈ μ.cells)
          (_root_.Finset.range μ.rowLens.length)).card
      let statistic := fun μ : _root_.YoungDiagram =>
        let r := durfee μ
        2 * (_root_.Finset.sum (_root_.Finset.range r) (fun a => (μ.rowLen a : _root_.Int))) -
          (μ.card : _root_.Int) - (r : _root_.Int) ^ (2 : _root_.Nat) + (r : _root_.Int)
      let sigma := fun (i : Node) (f : P) =>
        _root_.Finset.sum (_root_.Finset.range (n + 1)) (fun m =>
          _root_.Finset.sum _root_.Finset.univ (fun partition : _root_.Nat.Partition m =>
            let μ := _root_.YoungDiagram.ofPartition partition
            let d := statistic μ
            (↑((-1 : Kˣ) ^ d) * ↑(t ^ (-d)) : K) •
              (schur i μ * annihilate i μ.transpose f)))
      let vector := fun c : Match =>
        _root_.Finset.sum (contents c) (fun k =>
          ((((t ^ (-depth c k)) : Kˣ) : K) * phi c k ((t : K) ^ (2 : _root_.Nat))) •
            _root_.Finset.sum _root_.Finset.univ (fun partitions : (j : Node) → _root_.Nat.Partition (k j) =>
              _root_.Finset.prod _root_.Finset.univ (fun j : Node =>
                let μ := _root_.YoungDiagram.ofPartition (partitions j)
                theta μ ((t : K) ^ mode.val) • schur j μ)))
      let F := deg n
      let W : _root_.Submodule K F :=
        _root_.Submodule.comap (_root_.Submodule.subtype F)
          (_root_.Submodule.span K (_root_.Set.range vector))
      let iota := _root_.Submodule.subtype W
      let embed := _root_.Submodule.subtype F
      ∃ U : Node → _root_.Module.End K W,
        (∀ i : Node, _root_.LinearMap.comp (U i) (U i) = delta • U i) ∧
        (∀ i j : Node, j.val = i.val + 1 →
          _root_.LinearMap.comp (U i) (_root_.LinearMap.comp (U j) (U i)) = U i ∧
          _root_.LinearMap.comp (U j) (_root_.LinearMap.comp (U i) (U j)) = U j) ∧
        (∀ i j : Node, i.val + 1 < j.val ∨ j.val + 1 < i.val →
          _root_.LinearMap.comp (U i) (U j) = _root_.LinearMap.comp (U j) (U i)) ∧
        (∀ (i : Node) (w : W),
          sigma i (embed (iota w)) =
            embed (iota (((A : K) • U i + ((A⁻¹ : Kˣ) : K) •
              (_root_.LinearMap.id : _root_.Module.End K W)) w)))
    ∀ (t A : Kˣ) (mode : Mode), ¬ FullInheritedTLClaim t A mode) :=
(by
  rw [ngeAcceptedTypeConnection]
  intro K _ _ _ t A mode
  exact FockCounterexample.AllSizeSource.Finite.uniformRefutation t A mode)

#print axioms OriginalAllSizeInheritedTemperleyLiebConjectureRefutation
#print axioms ngeAcceptedTypeConnection
#print axioms ngeOriginalConjectureConnection
#print axioms ngeOriginalConjectureRefuted
#print axioms FockCounterexample.AllSizeSource.sourcePhi
#print axioms FockCounterexample.AllSizeSource.sourceDepth
#print axioms FockCounterexample.AllSizeSource.sourcePaidSample
#print axioms FockCounterexample.AllSizeSource.sourceFockIdentities

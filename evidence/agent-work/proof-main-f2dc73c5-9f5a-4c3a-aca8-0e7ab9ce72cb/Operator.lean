import Vector
import FockConnection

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

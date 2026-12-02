import FockCounterexample.FourEndpointCrossinglessMatchings
import FockCounterexample.TwoBoxCreationSchurIdentity

set_option maxHeartbeats 2000000

theorem FourEndpointMarkedCrossConfigurations : (
let R := _root_.LaurentPolynomial _root_.Complex
let Fock := _root_.MvPolynomial (_root_.Fin 3 × _root_.PNat) R
let T : _root_.Int → R := _root_.LaurentPolynomial.T
let create := _root_.CreationPolynomialFockRealization.2.2.1 3
let p := fun i : _root_.Fin 3 => create (i, 1)
let h := fun i : _root_.Fin 3 => create (i, 2)
let complete := fun i : _root_.Fin 3 =>
  (_root_.PowerSeries.mk (fun n => if hn : 0 < n then create (i, ⟨n, hn⟩) else 1) :
    _root_.PowerSeries Fock)
let e := fun i : _root_.Fin 3 =>
  _root_.PowerSeries.coeff 2 (_root_.PowerSeries.invOfUnit (complete i) 1)
let A : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(0, 1), (2, 3)]
let B : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 := ![(1, 2), (0, 3)]
let edges := fun arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 =>
  ({_root_.Sym2.mk (arcs 0).1 (arcs 0).2, _root_.Sym2.mk (arcs 1).1 (arcs 1).2} :
    _root_.Set (_root_.Sym2 (_root_.Fin 4)))
let lines := fun arc : _root_.Fin 4 × _root_.Fin 4 =>
  _root_.Finset.filter (fun i : _root_.Fin 3 => arc.1.val ≤ i.val ∧ i.val < arc.2.val)
    _root_.Finset.univ
let depth := fun (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4)
    (r : _root_.Fin 2) (i : _root_.Fin 3) =>
  _root_.Finset.card
    (_root_.Finset.filter (fun s : _root_.Fin 2 => s < r ∧ i ∈ lines (arcs s))
      _root_.Finset.univ)
let choices := fun arcs => _root_.Finset.product (lines (arcs 0)) (lines (arcs 1))
let word := fun c : _root_.Fin 3 × _root_.Fin 3 =>
  (_root_.Min.min c.1 c.2, _root_.Max.max c.1 c.2)
let fiber := fun arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
  _root_.Finset.filter (fun d => word d = word c) (choices arcs)
let gaussianOne := fun (scale : _root_.Int) (n : _root_.Nat) =>
  _root_.Finset.sum (_root_.Finset.range n) (fun j => T (scale * _root_.Int.ofNat j))
let phi := fun (scale : _root_.Int) arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
  let first := _root_.Finset.filter
    (fun r : _root_.Fin 2 => r = 0 ∧ lines (arcs r) = {c.1}) _root_.Finset.univ
  let remaining := _root_.Finset.filter
    (fun r : _root_.Fin 2 => r ≠ 0 ∧ c.2 ∈ lines (arcs r)) _root_.Finset.univ
  gaussianOne scale (_root_.Finset.card first) * gaussianOne scale (_root_.Finset.card remaining)
let tableaux := _root_.Finset.filter
  (fun f : _root_.Fin 2 × _root_.Fin 2 => f.1 < f.2) _root_.Finset.univ
let theta := fun (scale : _root_.Int) (column : _root_.Bool) =>
  _root_.Finset.sum tableaux
    (fun f => T (scale * (if column = true ∧ f.1 < f.2 then 1 else 0)))
let mixedTheta := fun (scale : _root_.Int) =>
  (_root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Fin 1))
    (fun _ => T (scale * 0))) ^ 2
let weight := fun arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
  phi 2 arcs c * T (- _root_.Int.ofNat (depth arcs 0 c.1 + depth arcs 1 c.2))
let spreading := fun (thetaScale : _root_.Int) column arcs c =>
  theta thetaScale column * weight arcs c
let completeWord := fun c : _root_.Fin 3 × _root_.Fin 3 =>
  p (word c).1 * p (word c).2
let contribution := fun (thetaScale : _root_.Int) arcs (c : _root_.Fin 3 × _root_.Fin 3) =>
  if c.1 = c.2 then
    spreading thetaScale false arcs c • h c.1 + spreading thetaScale true arcs c • e c.1
  else (mixedTheta thetaScale * weight arcs c) • completeWord c
let mixed := fun arcs (c : _root_.Fin 3 × _root_.Fin 3) (v : Fock) =>
  fiber arcs c = {c} ∧
  depth arcs 0 c.1 = 0 ∧ depth arcs 1 c.2 = 0 ∧
  phi 1 arcs c = 1 ∧ phi 2 arcs c = 1 ∧ weight arcs c = 1 ∧
  completeWord c = v ∧ contribution 1 arcs c = v ∧ contribution 2 arcs c = v
let prescribed := fun (thetaScale : _root_.Int) arcs =>
  _root_.Finset.sum (choices arcs) (contribution thetaScale arcs)
let vB := fun c : R => p 0 * p 1 + p 1 * p 2 + T (-1) • h 1 + c • e 1
(∀ M : _root_.SimpleGraph.Subgraph (⊤ : _root_.SimpleGraph (_root_.Fin 4)),
  (_root_.SimpleGraph.Subgraph.IsPerfectMatching M ∧
    (∀ a b c d : _root_.Fin 4, a < b → b < c → c < d →
      ¬ (_root_.SimpleGraph.Subgraph.Adj M a c ∧ _root_.SimpleGraph.Subgraph.Adj M b d))) ↔
  (_root_.SimpleGraph.Subgraph.edgeSet M = edges A ∨ _root_.SimpleGraph.Subgraph.edgeSet M = edges B)) ∧
(lines (A 0) = {0} ∧ lines (A 1) = {2} ∧ choices A = {(0, 2)} ∧
  mixed A (0, 2) (p 0 * p 2)) ∧
(lines (B 0) = {1} ∧ lines (B 1) = {0, 1, 2} ∧ choices B = {(1, 0), (1, 1), (1, 2)} ∧
  mixed B (1, 0) (p 0 * p 1) ∧ mixed B (1, 2) (p 1 * p 2)) ∧
(fiber B (1, 1) = {(1, 1)} ∧ depth B 0 1 = 0 ∧ depth B 1 1 = 1 ∧
  depth B 0 1 + depth B 1 1 = 1 ∧ completeWord (1, 1) = p 1 ^ 2 ∧
  e 1 = p 1 ^ 2 - h 1 ∧ phi 1 B (1, 1) = 1 ∧ phi 2 B (1, 1) = 1 ∧
  theta 1 false = 1 ∧ theta 1 true = T 1 ∧
  spreading 1 false B (1, 1) = T (-1) ∧ spreading 1 true B (1, 1) = 1 ∧
  spreading 2 false B (1, 1) = T (-1) ∧ spreading 2 true B (1, 1) = T 1 ∧
  contribution 1 B (1, 1) = T (-1) • h 1 + e 1 ∧
  contribution 2 B (1, 1) = T (-1) • h 1 + T 1 • e 1) ∧
(prescribed 1 A = p 0 * p 2 ∧ prescribed 1 B = vB 1 ∧
  prescribed 2 A = p 0 * p 2 ∧ prescribed 2 B = vB (T 1))
) :=
(by
  intro R Fock T create p h complete e A B edges lines depth choices word fiber
    gaussianOne phi tableaux theta mixedTheta weight spreading completeWord contribution
    mixed prescribed vB
  -- Alphabeta Math, reviewed English v2 (4882b9d), §3, Lemma 1, Steps 1–3.
  -- Use the registered matching exhaustion. Its presentation puts B's outer
  -- arc first, so commute the unordered edge pair to the source's short-first order.
  have matching (M : SimpleGraph.Subgraph (⊤ : SimpleGraph (Fin 4))) :
      (M.IsPerfectMatching ∧ (∀ a b c d : Fin 4, a < b → b < c → c < d →
        ¬ (M.Adj a c ∧ M.Adj b d))) ↔ (M.edgeSet = edges A ∨ M.edgeSet = edges B) := by
    change _ ↔ (M.edgeSet = {Sym2.mk 0 1, Sym2.mk 2 3} ∨
      M.edgeSet = {Sym2.mk 1 2, Sym2.mk 0 3})
    rw [Set.pair_comm (Sym2.mk 1 2) (Sym2.mk 0 3)]
    exact FourEndpointCrossinglessMatchings M

  -- Nge §3.6.1–2, items 5–7. Boundary points and vertical lines are
  -- zero-based here. With these two diagrams, the earlier intersections
  -- on a vertical line are precisely those above the chosen cross.
  -- The depth filter counts them, and a pair of choices marks one cross per row.
  have memLines (i : Fin 3) (arc : Fin 4 × Fin 4) :
      i ∈ lines arc ↔ arc.1.val ≤ i.val ∧ i.val < arc.2.val := by
    simp only [lines, Finset.mem_filter, Finset.mem_univ, true_and]
  have linesA0 : lines (A 0) = {0} := by
    ext i
    rw [memLines, Finset.mem_singleton]
    change (0 ≤ i.val ∧ i.val < 1) ↔ i = 0
    fin_cases i <;> decide
  have linesA1 : lines (A 1) = {2} := by
    ext i
    rw [memLines, Finset.mem_singleton]
    change (2 ≤ i.val ∧ i.val < 3) ↔ i = 2
    fin_cases i <;> decide
  have linesB0 : lines (B 0) = {1} := by
    ext i
    rw [memLines, Finset.mem_singleton]
    change (1 ≤ i.val ∧ i.val < 2) ↔ i = 1
    fin_cases i <;> decide
  have linesB1 : lines (B 1) = {0, 1, 2} := by
    ext i
    rw [memLines]
    change (0 ≤ i.val ∧ i.val < 3) ↔ i ∈ ({0, 1, 2} : Finset (Fin 3))
    fin_cases i <;> decide
  have memChoices (arcs : Fin 2 → Fin 4 × Fin 4) (i j : Fin 3) :
      (i, j) ∈ choices arcs ↔ i ∈ lines (arcs 0) ∧ j ∈ lines (arcs 1) :=
    Finset.mem_product
  have choicesA : choices A = {(0, 2)} := by
    change (lines (A 0)).product (lines (A 1)) = _
    rw [linesA0, linesA1]
    exact Finset.singleton_product_singleton
  have choicesB : choices B = {(1, 0), (1, 1), (1, 2)} := by
    ext ij
    obtain ⟨i, j⟩ := ij
    simp only [memChoices, linesB0, linesB1, Finset.mem_singleton]
    fin_cases i <;> fin_cases j <;> decide

  have depthFirst (arcs : Fin 2 → Fin 4 × Fin 4) (i : Fin 3) : depth arcs 0 i = 0 := by
    change (Finset.univ.filter (fun s : Fin 2 => s < 0 ∧ i ∈ lines (arcs s))).card = 0
    apply Finset.card_eq_zero.mpr
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    have hs : ¬ s < (0 : Fin 2) := by omega
    simp [hs]
  have depthSecond (arcs : Fin 2 → Fin 4 × Fin 4) (i : Fin 3) :
      depth arcs 1 i = if i ∈ lines (arcs 0) then 1 else 0 := by
    change (Finset.univ.filter (fun s : Fin 2 => s < 1 ∧ i ∈ lines (arcs s))).card = _
    have filterEarlier :
        Finset.univ.filter (fun s : Fin 2 => s < 1 ∧ i ∈ lines (arcs s)) =
          ({0} : Finset (Fin 2)).filter (fun s => i ∈ lines (arcs s)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hs : s < (1 : Fin 2) ↔ s = 0 := by omega
      rw [hs]
    rw [filterEarlier]
    by_cases hi : i ∈ lines (arcs 0) <;> simp [Finset.filter_singleton, hi]

  have singletonFiber (arcs : Fin 2 → Fin 4 × Fin 4) (c : Fin 3 × Fin 3)
      (hc : c ∈ choices arcs)
      (unique : ∀ d ∈ choices arcs, word d = word c → d = c) : fiber arcs c = {c} := by
    ext d
    simp only [fiber, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun hd => unique d hd.1 hd.2
    · rintro rfl
      exact ⟨hc, rfl⟩

  have Tzero : T 0 = 1 := LaurentPolynomial.T_zero

  -- Item 7(a,b) first deletes the forced short row and then counts
  -- the unique remaining choice. Both factors are [1 choose 1]_t.
  -- The printed p. 88 factorial uses [y]! where [z]! is needed
  -- (at y=2, z=1 it gives 1 instead of 1+t). Here each y=z=1,
  -- and the single term of the rank sum has exponent 0.
  have phiOne (scale : Int) (arcs : Fin 2 → Fin 4 × Fin 4) (c : Fin 3 × Fin 3)
      (firstLine : lines (arcs 0) = {c.1}) (secondLine : c.2 ∈ lines (arcs 1)) :
      phi scale arcs c = 1 := by
    have firstRow :
        Finset.univ.filter (fun r : Fin 2 => r = 0 ∧ lines (arcs r) = {c.1}) = {0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨And.left, fun hr => ⟨hr, hr.symm ▸ firstLine⟩⟩
    have remainingRow :
        Finset.univ.filter (fun r : Fin 2 => r ≠ 0 ∧ c.2 ∈ lines (arcs r)) = {1} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hr : r ≠ 0 ↔ r = 1 := by omega
      rw [hr]
      exact ⟨And.left, fun hr => ⟨hr, hr.symm ▸ secondLine⟩⟩
    simp only [phi, firstRow, remainingRow, Finset.card_singleton, gaussianOne,
      Finset.sum_range_one]
    change T (scale * 0) * T (scale * 0) = 1
    simp only [mul_zero, Tzero, mul_one]

  have mixedThetaOne (scale : Int) : mixedTheta scale = 1 := by
    simp [mixedTheta, mul_zero, Tzero]
  have mixedValue (arcs : Fin 2 → Fin 4 × Fin 4) (c : Fin 3 × Fin 3) (v : Fock)
      (hc : c.1 ≠ c.2) (hf : fiber arcs c = {c})
      (hd : depth arcs 1 c.2 = 0) (hp : ∀ scale, phi scale arcs c = 1)
      (hv : completeWord c = v) : mixed arcs c v := by
    have hw : weight arcs c = 1 := by
      simp [weight, hp, depthFirst, hd, Tzero]
    have value (scale : Int) : contribution scale arcs c = v := by
      simp only [contribution, ite_eq_right hc, mixedThetaOne, hw, mul_one, one_smul, hv]
    exact ⟨hf, depthFirst arcs c.1, hd, hp 1, hp 2, hw, hv, value 1, value 2⟩

  -- Lemma 1, Step 1. Each short arc has only its bisecting line.
  have mixedA : mixed A (0, 2) (p 0 * p 2) := by
    apply mixedValue A (0, 2) _ (by decide)
    · apply singletonFiber A (0, 2)
      · rw [choicesA]
        exact Finset.mem_singleton_self _
      · intro d hd _
        simpa only [choicesA, Finset.mem_singleton] using hd
    · simp [depthSecond, linesA0, show (2 : Fin 3) ≠ 0 by decide]
    · intro scale
      exact phiOne scale A (0, 2) linesA0 (by rw [linesA1]; decide)
    · rfl

  -- Lemma 1, Steps 2–3. The inner arc of B is forced, and the outer
  -- line determines the sorted word, so every word fiber is a singleton.
  have fiberB (j : Fin 3) : fiber B (1, j) = {(1, j)} := by
    have sameWord (k j : Fin 3) : word (1, k) = word (1, j) → k = j := by
      dsimp only [word]
      fin_cases k <;> fin_cases j <;> decide
    have memB (j : Fin 3) : (1, j) ∈ choices B := by
      rw [choicesB]
      fin_cases j <;> decide
    apply singletonFiber B (1, j) (memB j)
    rintro ⟨i, k⟩ hd heq
    have hi : i = 1 := by
      simpa only [linesB0, Finset.mem_singleton] using ((memChoices B i k).mp hd).1
    subst i
    rw [sameWord k j heq]
  have phiB (scale : Int) (j : Fin 3) : phi scale B (1, j) = 1 := by
    apply phiOne scale B (1, j) linesB0
    rw [linesB1]
    fin_cases j <;> decide
  have mixedBLeft : mixed B (1, 0) (p 0 * p 1) := by
    apply mixedValue B (1, 0) _ (by decide) (fiberB 0)
    · simp [depthSecond, linesB0, show (0 : Fin 3) ≠ 1 by decide]
    · exact fun scale => phiB scale 0
    · rfl
  have mixedBRight : mixed B (1, 2) (p 1 * p 2) := by
    apply mixedValue B (1, 2) _ (by decide) (fiberB 2)
    · simp [depthSecond, linesB0, show (2 : Fin 3) ≠ 1 by decide]
    · exact fun scale => phiB scale 2
    · rfl

  -- Lemma 1, Step 3. The outer middle cross has depth 1. For the two
  -- standard two-box shapes the unique filling is 1,2. The column
  -- has the single descent at 1 and the row has no descent.
  have depthMiddle : depth B 1 1 = 1 := by simp [depthSecond, linesB0]
  have totalMiddle : depth B 0 1 + depth B 1 1 = 1 := by
    rw [depthFirst, depthMiddle, zero_add]
  have wordMiddle : completeWord (1, 1) = p 1 ^ 2 := by
    change p 1 * p 1 = p 1 ^ 2
    rw [pow_two]
  -- The registered Schur identity uses the same Fock creators at node 2
  -- and the same inverse of their complete power series.
  have schurMiddle : e 1 = p 1 ^ 2 - h 1 := TwoBoxCreationSchurIdentity
  have oneTableau : tableaux = {(0, 1)} := by
    ext f
    obtain ⟨i, j⟩ := f
    simp only [tableaux, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i <;> fin_cases j <;> decide
  have thetaRow (scale : Int) : theta scale false = 1 := by
    simp [theta, oneTableau, Tzero]
  have thetaColumn (scale : Int) : theta scale true = T scale := by
    simp [theta, oneTableau, show (0 : Fin 2) < 1 by decide]
  have weightMiddle : weight B (1, 1) = T (-1) := by
    change phi 2 B (1, 1) * T (-Int.ofNat (depth B 0 1 + depth B 1 1)) = T (-1)
    rw [phiB, one_mul, totalMiddle]
    rfl
  -- Nge p. 90 item 7(d) displays θ(t)φ(t²)t^(-ℓ). Its worked
  -- alternating example with θ=t, φ=1+2t+2t²+t³ and ℓ=4 prints
  -- t^(-2)+2+2t²+t⁴, which uses θ(t²). The single middle
  -- computation takes either theta scale with the same φ and ℓ.
  have spreadingRow (scale : Int) : spreading scale false B (1, 1) = T (-1) := by
    simp only [spreading, thetaRow, weightMiddle, one_mul]
  have spreadingColumn (scale : Int) : spreading scale true B (1, 1) = T (scale + (-1)) := by
    change theta scale true * weight B (1, 1) = T (scale + (-1))
    rw [thetaColumn, weightMiddle]
    exact (LaurentPolynomial.T_add scale (-1)).symm
  have spreadingLiteral : spreading 1 true B (1, 1) = 1 :=
    (spreadingColumn 1).trans (LaurentPolynomial.T_zero)
  have spreadingWorked : spreading 2 true B (1, 1) = T 1 := spreadingColumn 2
  have middleLiteral : contribution 1 B (1, 1) = T (-1) • h 1 + e 1 := by
    simp only [contribution, ite_eq_left rfl, spreadingRow, spreadingLiteral, one_smul]
  have middleWorked : contribution 2 B (1, 1) = T (-1) • h 1 + T 1 • e 1 := by
    simp only [contribution, ite_eq_left rfl, spreadingRow, spreadingWorked]

  -- Section 3.6.2 groups configurations by ordinary creation monomial.
  -- In the registered free creation model the sorted line pair records
  -- the two degree-one factors with all other generator exponents zero.
  -- Each fiber here is a singleton, so the choice sum counts each word
  -- once. The span assertion is the ActualPrescribedMatchingVectors endpoint.
  refine ⟨matching, ⟨linesA0, linesA1, choicesA, mixedA⟩,
    ⟨linesB0, linesB1, choicesB, mixedBLeft, mixedBRight⟩,
    ⟨fiberB 1, depthFirst B 1, depthMiddle, totalMiddle, wordMiddle, schurMiddle,
      phiB 1 1, phiB 2 1, thetaRow 1, thetaColumn 1, spreadingRow 1, spreadingLiteral,
      spreadingRow 2, spreadingWorked, middleLiteral, middleWorked⟩, ?_⟩
  rcases mixedA with ⟨_, _, _, _, _, _, _, aLiteral, aWorked⟩
  rcases mixedBLeft with ⟨_, _, _, _, _, _, _, bLeftLiteral, bLeftWorked⟩
  rcases mixedBRight with ⟨_, _, _, _, _, _, _, bRightLiteral, bRightWorked⟩
  have sumA (scale : Int) : prescribed scale A = contribution scale A (0, 2) := by
    simp only [prescribed, choicesA, Finset.sum_singleton]
  have sumB (scale : Int) : prescribed scale B =
      contribution scale B (1, 0) + contribution scale B (1, 1) + contribution scale B (1, 2) := by
    have neLeft : ((1, 0) : Fin 3 × Fin 3) ∉ ({(1, 1), (1, 2)} : Finset _) := by decide
    have neMiddle : ((1, 1) : Fin 3 × Fin 3) ∉ ({(1, 2)} : Finset _) := by decide
    simp only [prescribed, choicesB, Finset.sum_insert neLeft, Finset.sum_insert neMiddle,
      Finset.sum_singleton, add_assoc]
  refine ⟨(sumA 1).trans aLiteral, ?_, (sumA 2).trans aWorked, ?_⟩
  · rw [sumB, bLeftLiteral, middleLiteral, bRightLiteral]
    simp [vB, add_assoc, add_left_comm, add_comm]
  · rw [sumB, bLeftWorked, middleWorked, bRightWorked]
    simp [vB, add_assoc, add_left_comm, add_comm])

#print axioms FourEndpointMarkedCrossConfigurations

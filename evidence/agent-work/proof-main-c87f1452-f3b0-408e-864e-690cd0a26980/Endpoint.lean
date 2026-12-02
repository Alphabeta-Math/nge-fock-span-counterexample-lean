import FockCounterexample.ObstructionAtEveryNonzeroComplexSpecialization
import FockCounterexample.ActualPrescribedMatchingVectors
import FockCounterexample.ContractionsAndBraidImage

-- The next three regrouping lemmas are from the project's checked
-- translator connection (translator-98943ae0-89f8-4e77-867e-e1f46a4f4249).
private theorem unit_nested_vector {F : Type*} [CommRing F] [Algebra Complex F]
    (x y z H : F) :
    x * y + y * z + (1 : Complex)⁻¹ • H + (1 : Complex) • (y ^ 2 - H) =
      y * (x + y + z) := by
  simp only [inv_one, one_smul]
  ring

private theorem unit_braid_image {F : Type*} [CommRing F] [Algebra Complex F]
    (x y z H : F) :
    x * z - (1 : Complex)⁻¹ • (x * y + y * z) +
      ((1 : Complex)⁻¹) ^ 2 • H + (y ^ 2 - H) = (x - y) * (z - y) := by
  simp only [inv_one, one_pow, one_smul]
  ring

private theorem unit_matching_span {F : Type*} [CommRing F] [Algebra Complex F]
    (x y z H : F) :
    Submodule.span Complex ({x * z} : Set F) ⊔
      Submodule.span Complex
        ({x * y + y * z + (1 : Complex)⁻¹ • H + (1 : Complex) • (y ^ 2 - H)} : Set F) =
    Submodule.span Complex ({x * z} : Set F) ⊔
      Submodule.span Complex ({y * (x + y + z)} : Set F) := by
  rw [unit_nested_vector]

private theorem unit_full_coefficients :
    let I := Fin 3 × PNat
    let x : MvPolynomial I Complex := MvPolynomial.X (0, 1)
    let y : MvPolynomial I Complex := MvPolynomial.X (1, 1)
    let z : MvPolynomial I Complex := MvPolynomial.X (2, 1)
    let dyy : I →₀ Nat := Finsupp.single (1, 1) 2
    let dxy : I →₀ Nat := Finsupp.single (0, 1) 1 + Finsupp.single (1, 1) 1
    let yy := MvPolynomial.lcoeff Complex dyy
    let xy := MvPolynomial.lcoeff Complex dxy
    yy (x * z) = 0 ∧ xy (x * z) = 0 ∧
    yy (y * (x + y + z)) = 1 ∧ xy (y * (x + y + z)) = 1 ∧
    yy ((x - y) * (z - y)) = 1 ∧ xy ((x - y) * (z - y)) = -1 := by
  intro I x y z dyy dxy yy xy
  let dxz : I →₀ Nat := Finsupp.single (0, 1) 1 + Finsupp.single (2, 1) 1
  let dyz : I →₀ Nat := Finsupp.single (1, 1) 1 + Finsupp.single (2, 1) 1
  have xz : x * z = MvPolynomial.monomial dxz 1 := by
    simp only [dxz, MvPolynomial.monomial_add_single, ← MvPolynomial.X_pow_eq_monomial,
      pow_one, x, z]
  have xyMon : x * y = MvPolynomial.monomial dxy 1 := by
    simp only [dxy, MvPolynomial.monomial_add_single, ← MvPolynomial.X_pow_eq_monomial,
      pow_one, x, y]
  have yz : y * z = MvPolynomial.monomial dyz 1 := by
    simp only [dyz, MvPolynomial.monomial_add_single, ← MvPolynomial.X_pow_eq_monomial,
      pow_one, y, z]
  have yyMon : y ^ 2 = MvPolynomial.monomial dyy 1 :=
    MvPolynomial.X_pow_eq_monomial
  have evalMon (a b : I →₀ Nat) :
      MvPolynomial.lcoeff Complex a (MvPolynomial.monomial b 1) =
        if b = a then 1 else 0 := MvPolynomial.coeff_monomial a b 1
  have xz_ne_yy : dxz ≠ dyy := by
    intro heq
    have hcoord := DFunLike.congr_fun heq ((1, 1) : I)
    simp (disch := decide) [dxz, dyy, Finsupp.add_apply] at hcoord
  have xz_ne_xy : dxz ≠ dxy := by
    intro heq
    have hcoord := DFunLike.congr_fun heq ((1, 1) : I)
    simp (disch := decide) [dxz, dxy, Finsupp.add_apply] at hcoord
  have xy_ne_yy : dxy ≠ dyy := by
    intro heq
    have hcoord := DFunLike.congr_fun heq ((0, 1) : I)
    simp (disch := decide) [dxy, dyy, Finsupp.add_apply] at hcoord
  have yz_ne_yy : dyz ≠ dyy := by
    intro heq
    have hcoord := DFunLike.congr_fun heq ((2, 1) : I)
    simp (disch := decide) [dyz, dyy, Finsupp.add_apply] at hcoord
  have yz_ne_xy : dyz ≠ dxy := by
    intro heq
    have hcoord := DFunLike.congr_fun heq ((0, 1) : I)
    simp (disch := decide) [dyz, dxy, Finsupp.add_apply] at hcoord
  have expandB : y * (x + y + z) = x * y + y ^ 2 + y * z := by ring
  have expandImage : (x - y) * (z - y) = x * z - x * y - y * z + y ^ 2 := by ring
  simp [expandB, expandImage, xz, xyMon, yz, yyMon, yy, xy, evalMon,
    xz_ne_yy, xz_ne_xy, xy_ne_yy, Ne.symm xy_ne_yy, yz_ne_yy, yz_ne_xy]

theorem ObstructionAtUnitSpecialization : (
let R := _root_.LaurentPolynomial _root_.Complex
let I := _root_.Fin 3 × _root_.PNat
let Fock := _root_.MvPolynomial I R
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
let prescribed := fun (thetaScale : _root_.Int) arcs =>
  _root_.Finset.sum (choices arcs) (contribution thetaScale arcs)
let arcLength := fun arc : _root_.Fin 4 × _root_.Fin 4 => arc.2.val - arc.1.val
let ordered := fun arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4 =>
  (arcs 0).1 < (arcs 0).2 ∧ (arcs 1).1 < (arcs 1).2 ∧
  (arcLength (arcs 0) < arcLength (arcs 1) ∨
    (arcLength (arcs 0) = arcLength (arcs 1) ∧ (arcs 0).1 < (arcs 1).1))
let Matching := { M : _root_.SimpleGraph.Subgraph (⊤ : _root_.SimpleGraph (_root_.Fin 4)) //
  _root_.SimpleGraph.Subgraph.IsPerfectMatching M ∧
    (∀ a b c d : _root_.Fin 4, a < b → b < c → c < d →
      ¬ (_root_.SimpleGraph.Subgraph.Adj M a c ∧ _root_.SimpleGraph.Subgraph.Adj M b d)) }
let W₂ := fun thetaScale : _root_.Int =>
  _root_.Submodule.span R
    {v : Fock | ∃ (M : Matching) (arcs : _root_.Fin 2 → _root_.Fin 4 × _root_.Fin 4),
      edges arcs = _root_.SimpleGraph.Subgraph.edgeSet M.val ∧ ordered arcs ∧
        v = prescribed thetaScale arcs}
let x := p 0
let y := p 1
let z := p 2
let H := h 1
let E := y ^ 2 - H
let vB := fun c : R => x * y + y * z + T (-1) • H + c • E
let End := Fock →ₗ[R] Fock
let tPower := _root_.CreationPolynomialFockRealization.1
let middle : _root_.Fin 3 := 1
let completeAtNode (j : _root_.Fin 3) (m : _root_.Nat) : Fock :=
  if h : 0 < m then create (j, ⟨m, h⟩) else 1
let shift (j : _root_.Fin 3) (k : _root_.Nat) : R :=
  if j = middle then
    _root_.Finset.sum (_root_.Finset.range (k + 1)) (fun b => tPower (2 * (b : _root_.Int) - (k : _root_.Int)))
  else if k ≤ 1 then 1 else 0
let substitute (a : I) : _root_.Polynomial Fock :=
  _root_.Finset.sum (_root_.Finset.range (a.2.val + 1)) (fun k =>
    _root_.Polynomial.C (shift a.1 k • completeAtNode a.1 (a.2.val - k)) * _root_.Polynomial.X ^ k)
let q (k : _root_.Nat) : End :=
  _root_.LinearMap.comp (_root_.LinearMap.restrictScalars R (_root_.Polynomial.lcoeff Fock k))
    (_root_.AlgHom.toLinearMap (_root_.MvPolynomial.aeval substitute))
let qAlt : End := _root_.LinearMap.comp (q 1) (q 1) - q 2
let rows : _root_.Fin 4 → _root_.List _root_.Nat := ![[], [1], [2], [1, 1]]
let d (s : _root_.Fin 4) : _root_.Int :=
  let parts := rows s
  let r := _root_.List.length
    (_root_.List.filter (fun row => _root_.Decidable.decide (row.2 < row.1))
      (_root_.List.zipIdx parts))
  let horizontal := _root_.List.sum (_root_.List.map (fun n => n - r) (_root_.List.take r parts))
  let vertical := _root_.List.sum (_root_.List.drop r parts)
  (horizontal : _root_.Int) - (vertical : _root_.Int) + (r : _root_.Int)
let transpose : _root_.Equiv.Perm (_root_.Fin 4) := _root_.Equiv.swap 2 3
let pSchur : _root_.Fin 4 → Fock := ![1, y, H, y ^ 2 - H]
let qSchur : _root_.Fin 4 → End := ![_root_.LinearMap.id, q 1, q 2, qAlt]
let sigma : End :=
  _root_.Finset.sum (_root_.Finset.univ : _root_.Finset (_root_.Fin 4)) (fun s =>
    (((-1 : R) ^ (_root_.Int.natAbs (d s))) * tPower (-d s)) •
      _root_.LinearMap.comp (_root_.LinearMap.mulLeft R (pSchur s)) (qSchur (transpose s)))
let dyy : I →₀ _root_.Nat := _root_.Finsupp.single (1, 1) 2
let dxy : I →₀ _root_.Nat :=
  _root_.Finsupp.single (0, 1) 1 + _root_.Finsupp.single (1, 1) 1
let evalAt : R →+* _root_.Complex :=
  _root_.LaurentPolynomial.eval₂ (_root_.RingHom.id _root_.Complex) (_root_.Units.mk0 (1 : _root_.Complex) _root_.one_ne_zero)
letI : _root_.Algebra R _root_.Complex := _root_.RingHom.toAlgebra evalAt
let FockAt := _root_.MvPolynomial I _root_.Complex
let specialize : Fock →+* FockAt := _root_.MvPolynomial.map evalAt
let coords := _root_.AlgEquiv.toLinearEquiv
  (_root_.MvPolynomial.algebraTensorAlgEquiv (σ := I) R _root_.Complex)
let sigmaAt : FockAt →ₗ[_root_.Complex] FockAt :=
  _root_.LinearMap.comp (_root_.LinearEquiv.toLinearMap coords)
    (_root_.LinearMap.comp (_root_.LinearMap.baseChange _root_.Complex sigma)
      (_root_.LinearEquiv.toLinearMap (_root_.LinearEquiv.symm coords)))
let xAt := specialize x
let yAt := specialize y
let zAt := specialize z
let vAAt := xAt * zAt
let vBAt := yAt * (xAt + yAt + zAt)
let w := sigmaAt vAAt
let WAt := _root_.Submodule.span _root_.Complex ({vAAt} : _root_.Set FockAt) ⊔
  _root_.Submodule.span _root_.Complex ({vBAt} : _root_.Set FockAt)
let sourceSpanAt := fun thetaScale : _root_.Int =>
  _root_.Submodule.span _root_.Complex
    (_root_.Set.image (fun f : Fock => specialize f) (W₂ thetaScale : _root_.Set Fock))
let actualReading := fun (thetaScale : _root_.Int) (cLaurent : R) =>
  specialize (prescribed thetaScale A) = vAAt ∧
  specialize (prescribed thetaScale B) = specialize (vB cLaurent) ∧
  specialize (vB cLaurent) = vBAt ∧
  sourceSpanAt thetaScale = WAt
actualReading 1 1 ∧ actualReading 2 (T 1) ∧
w = (xAt - yAt) * (zAt - yAt) ∧
_root_.MvPolynomial.lcoeff _root_.Complex dyy w = 1 ∧
_root_.MvPolynomial.lcoeff _root_.Complex dxy w = -1 ∧
(∀ f ∈ WAt, _root_.MvPolynomial.lcoeff _root_.Complex dyy f =
  _root_.MvPolynomial.lcoeff _root_.Complex dxy f) ∧
w ∉ WAt
) :=
(by
  intro R I Fock T create p h complete e A B edges lines depth choices word
    gaussianOne phi tableaux theta mixedTheta weight spreading completeWord
    contribution prescribed arcLength ordered Matching W₂ x y z H E vB
    End tPower middle completeAtNode shift substitute q qAlt rows d transpose
    pSchur qSchur sigma dyy dxy evalAt FockAt specialize coords sigmaAt
    xAt yAt zAt vAAt vBAt w WAt sourceSpanAt actualReading

  -- Xiao, §5, unit illustration after Theorem 3. Use the registered nonzero
  -- specialization at 1 (a unit in ℂ), including its actual source spans and
  -- its image of the actual braid operator. This supplies the results of
  -- §§3–4 through a single specialization instead of repeating those steps.
  -- Nge §3.6.2 Step 7(d), printed p. 90 (arXiv:2302.09354v2, PDF p. 108):
  -- the display θ(t)φ(t²)t⁻ˡ with θ=t, φ=1+2t+2t²+t³ and ℓ=4 gives
  -- t⁻³+2t⁻¹+2t+t³, while the worked simplification prints t⁻²+2+2t²+t⁴.
  -- The repeated-middle configuration consequently has E coefficient 1
  -- under the display and t under the worked grading. At 1 both readings
  -- yield the same vector. The two projections below retain both readings.
  have atOne := ObstructionAtEveryNonzeroComplexSpecialization 1 one_ne_zero
  rcases atOne with ⟨_, _, hw, _, _, _,
    ⟨hA₁, hB₁, hC₁, hW₁, _⟩, ⟨hA₂, hB₂, hC₂, hW₂, _⟩⟩
  have reading₁ : actualReading 1 1 :=
    ⟨hA₁, hB₁, hC₁.trans (unit_nested_vector _ _ _ _),
      hW₁.trans (unit_matching_span _ _ _ _)⟩
  have reading₂ : actualReading 2 (T 1) :=
    ⟨hA₂, hB₂, hC₂.trans (unit_nested_vector _ _ _ _),
      hW₂.trans (unit_matching_span _ _ _ _)⟩
  have image_eq : w = (xAt - yAt) * (zAt - yAt) :=
    hw.trans (unit_braid_image _ _ _ _)

  -- As in §5 Step 1, the exponents have zero at every other creator.
  -- In the unit illustration [y²] − [xy] suffices, so compute those two
  -- coefficients directly in the full complex creation-polynomial ring.
  have hx : xAt = MvPolynomial.X (0, 1) := MvPolynomial.map_X evalAt _
  have hy : yAt = MvPolynomial.X (1, 1) := MvPolynomial.map_X evalAt _
  have hz : zAt = MvPolynomial.X (2, 1) := MvPolynomial.map_X evalAt _
  let yy := MvPolynomial.lcoeff Complex dyy
  let xy := MvPolynomial.lcoeff Complex dxy
  obtain ⟨hyyA, hxyA, hyyB, hxyB, hyyImage, hxyImage⟩ := unit_full_coefficients
  have onA : yy vAAt = xy vAAt := by
    change yy (xAt * zAt) = xy (xAt * zAt)
    rw [hx, hz]
    exact hyyA.trans hxyA.symm
  have onB : yy vBAt = xy vBAt := by
    change yy (yAt * (xAt + yAt + zAt)) = xy (yAt * (xAt + yAt + zAt))
    rw [hx, hy, hz]
    exact hyyB.trans hxyB.symm
  have image_yy : yy w = 1 := by
    rw [image_eq, hx, hy, hz]
    exact hyyImage
  have image_xy : xy w = -1 := by
    rw [image_eq, hx, hy, hz]
    exact hxyImage

  -- The kernel argument implements linearity in §5 Step 2. The
  -- unequal image coefficients give the explicit witness of Step 3.
  have span_ker : WAt ≤ LinearMap.ker (yy - xy) := by
    change Submodule.span Complex ({vAAt} : Set FockAt) ⊔
      Submodule.span Complex ({vBAt} : Set FockAt) ≤ _
    rw [← Submodule.span_union]
    apply Submodule.span_le.mpr
    intro f hf
    rcases hf with hf | hf
    · have heq : f = vAAt := Set.mem_singleton_iff.mp hf
      subst f
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr onA)
    · have heq : f = vBAt := Set.mem_singleton_iff.mp hf
      subst f
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr onB)
  have span_eq : ∀ f ∈ WAt, yy f = xy f := fun f hf =>
    sub_eq_zero.mp (LinearMap.mem_ker.mp (span_ker hf))
  refine ⟨reading₁, reading₂, image_eq, image_yy, image_xy, span_eq, ?_⟩
  intro hwMem
  have heq := span_eq w hwMem
  rw [image_yy, image_xy] at heq
  norm_num at heq)

#print axioms ObstructionAtEveryNonzeroComplexSpecialization
#print axioms ActualPrescribedMatchingVectors
#print axioms ContractionsAndBraidImage
#print axioms ObstructionAtUnitSpecialization

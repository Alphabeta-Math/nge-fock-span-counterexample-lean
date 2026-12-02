import Certificate

open FockCounterexample.AllSizeSource
set_option maxHeartbeats 2000000

theorem ngeAcceptedTypeConnection : (show Prop from by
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
 (∀ (K : Type*) [CommRing K] [Nontrivial K] [Algebra Complex K] (t A : Kˣ) (mode : Mode),
   ¬ FullInheritedTLClaim K t A mode) := rfl

theorem ngeOriginalConjectureRefuted : ¬ NgeOriginalConjecture := by
  rintro ⟨A, hA⟩
  exact Finite.uniformRefutation formalT A Mode.displayed hA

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
    ∀ (t A : Kˣ) (mode : Mode), ¬ FullInheritedTLClaim t A mode) := by
  rw [ngeAcceptedTypeConnection]
  intro K _ _ _ t A mode
  exact Finite.uniformRefutation t A mode
#print axioms OriginalAllSizeInheritedTemperleyLiebConjectureRefutation
#print axioms ngeAcceptedTypeConnection
#print axioms ngeOriginalConjectureRefuted

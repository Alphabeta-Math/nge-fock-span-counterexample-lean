import Assemble
import Matching

set_option maxHeartbeats 200000

set_option pp.maxSteps 800 in
theorem CanonicalPaidPostorderConfigurationSampling : (
∀ n : _root_.Nat, 0 < n →
  let Point := _root_.Fin (2 * n)
  let Column := _root_.Fin (2 * n - 1)
  ∀ M : _root_.SimpleGraph.Subgraph (⊤ : _root_.SimpleGraph Point),
    _root_.SimpleGraph.Subgraph.IsPerfectMatching M →
    (∀ a b c d : Point, a < b → b < c → c < d →
      ¬ (_root_.SimpleGraph.Subgraph.Adj M a c ∧
         _root_.SimpleGraph.Subgraph.Adj M b d)) →
    let arcs : _root_.Finset (Point × Point) :=
      @_root_.Finset.filter (Point × Point)
        (fun p => p.1 < p.2 ∧ _root_.SimpleGraph.Subgraph.Adj M p.1 p.2)
        (_root_.Classical.decPred _) _root_.Finset.univ
    let Arc := ↥arcs
    let interval := fun v : Arc =>
      _root_.Finset.filter
        (fun j : Column => v.val.1.val ≤ j.val ∧ j.val < v.val.2.val)
        _root_.Finset.univ
    let inside := fun w v : Arc => interval w ⊂ interval v
    let children := fun v : Arc =>
      @_root_.Finset.filter Arc
        (fun w => inside w v ∧ ¬ ∃ u : Arc, inside w u ∧ inside u v)
        (_root_.Classical.decPred _) _root_.Finset.univ
    let direct := fun v : Arc =>
      @_root_.Finset.filter Column
        (fun j => ¬ ∃ w : Arc, inside w v ∧ j ∈ interval w)
        (_root_.Classical.decPred _) (interval v)
    let subtreeSize := fun v : Arc =>
      _root_.Finset.card
        (@_root_.Finset.filter Arc (fun w => interval w ⊆ interval v)
          (_root_.Classical.decPred _) _root_.Finset.univ)
    let valid := fun α : Arc → Column => ∀ v : Arc, α v ∈ interval v
    let content := fun (α : Arc → Column) (j : Column) =>
      _root_.Finset.card (_root_.Finset.filter (fun v : Arc => α v = j) _root_.Finset.univ)
    ∀ k : Column → _root_.Nat,
      (∃ α : Arc → Column, valid α ∧ content α = k) →
      let Configuration := {α : Arc → Column // valid α ∧ content α = k}
      let surplus := fun v : Arc =>
        _root_.Int.toNat (_root_.Int.ofNat (_root_.Finset.sum (interval v) k) -
          _root_.Int.ofNat (subtreeSize v))
      let rowCount := fun v : Arc => surplus v + 1
      let roleStarts := fun v : Arc =>
        @_root_.Finset.filter Column
          (fun j => j ∈ direct v ∨ ∃ w ∈ children v, j.val = w.val.1.val)
          (_root_.Classical.decPred _) (interval v)
      let Origin := fun v : Arc => _root_.Fin (_root_.Finset.card (roleStarts v))
      let start := fun (v : Arc) (a : Origin v) =>
        ((_root_.Finset.orderIsoOfFin (roleStarts v) rfl) a).val
      let roleChildren := fun (v : Arc) (a : Origin v) =>
        _root_.Finset.filter (fun w => (start v a).val = w.val.1.val) (children v)
      let region := fun (v : Arc) (a : Origin v) =>
        @_root_.Finset.filter Column
          (fun j => (start v a ∈ direct v ∧ j = start v a) ∨
            ∃ w ∈ roleChildren v a, j ∈ interval w)
          (_root_.Classical.decPred _) (interval v)
      let multiplicity := fun (v : Arc) (a : Origin v) =>
        (if start v a ∈ direct v then k (start v a) else 0) +
          _root_.Finset.sum (roleChildren v a) surplus
      let q : _root_.Polynomial _root_.Int := _root_.Polynomial.X
      let positions {m h : _root_.Nat} (word : _root_.Fin m → _root_.Fin h) (a : _root_.Fin h) :=
        _root_.Finset.filter (fun i => word i = a) _root_.Finset.univ
      let originWords (m h : _root_.Nat) (sizes : _root_.Fin h → _root_.Nat) :=
        _root_.Finset.filter
          (fun word : _root_.Fin m → _root_.Fin h =>
            ∀ a : _root_.Fin h, _root_.Finset.card (positions word a) = sizes a)
          _root_.Finset.univ
      let invCount {m h : _root_.Nat} (word : _root_.Fin m → _root_.Fin h) :=
        _root_.Finset.card (_root_.Finset.filter
          (fun ij : _root_.Fin m × _root_.Fin m => ij.1 < ij.2 ∧ word ij.2 < word ij.1)
          _root_.Finset.univ)
      let localWords := fun v : Arc =>
        originWords (rowCount v) (_root_.Finset.card (roleStarts v)) (multiplicity v)
      let WordTuple := (v : Arc) → ↥(localWords v)
      let TupleSet : _root_.Finset WordTuple := _root_.Finset.univ
      let localWeight := fun v : Arc =>
        _root_.Finset.sum (localWords v) (fun word => q ^ invCount word)
      let phi :=
        _root_.Finset.prod (_root_.Finset.univ : _root_.Finset Arc) localWeight
      let gaussian (y z : _root_.Nat) :=
        _root_.Finset.sum
          (originWords y 2 (_root_.Fin.cases z (fun _ : _root_.Fin 1 => y - z)))
          (fun word => q ^ invCount word)
      let cumulativeSize := fun (v : Arc) (a : Origin v) =>
        _root_.Finset.sum (_root_.Finset.Iic a) (multiplicity v)
      let retained := fun (v r : Arc) => ¬ inside r v
      let rowLevel := fun r : Arc =>
        r.val.2.val - r.val.1.val
      let effectiveRows := fun (α : Configuration) (v : Arc) =>
        @_root_.Finset.filter Arc
          (fun r => retained v r ∧ α.val r ∈ interval v)
          (_root_.Classical.decPred _) _root_.Finset.univ
      let rowRank (α : Configuration) (v r : Arc) :=
        _root_.Finset.card (_root_.Finset.filter
          (fun s => rowLevel s < rowLevel r) (effectiveRows α v))
      let EffectiveRow := fun (α : Configuration) (v : Arc) => ↥(effectiveRows α v)
      let Allocation := fun (α : Configuration) (v : Arc) =>
        { place : EffectiveRow α v → Origin v //
          (∀ a : Origin v, _root_.Finset.card (_root_.Finset.filter
            (fun r : EffectiveRow α v => place r = a) _root_.Finset.univ) = multiplicity v a) ∧
          (∀ r : EffectiveRow α v, region v (place r) ⊆ interval r.val) }
      let QueueFamily := (v : Arc) → _root_.Fin (surplus v) → Column
      let queueOutput (α : Configuration) (queues : QueueFamily) (v : Arc) :
          _root_.Fin (rowCount v) → Column :=
        _root_.Fin.cases (α.val v) (queues v)
      let preceding := fun {m h : _root_.Nat} (word : _root_.Fin m → _root_.Fin h)
          (i : _root_.Fin m) =>
        _root_.Finset.card (_root_.Finset.filter (fun j => j < i) (positions word (word i)))
      let Box := (_root_.Nat × _root_.Nat) × (Column × Column)
      let rowInBox := fun (box : Box) (r : Arc) =>
        box.1.1 ≤ rowLevel r ∧ rowLevel r ≤ box.1.2
      let colInBox := fun (box : Box) (j : Column) =>
        box.2.1 ≤ j ∧ j ≤ box.2.2
      let boundsMarks := fun (α : Configuration) (rows : _root_.Finset Arc) (box : Box) =>
        (∀ r ∈ rows, rowInBox box r ∧ colInBox box (α.val r)) ∧
        (∃ r ∈ rows, rowLevel r = box.1.1) ∧
        (∃ r ∈ rows, rowLevel r = box.1.2) ∧
        (∃ r ∈ rows, α.val r = box.2.1) ∧
        (∃ r ∈ rows, α.val r = box.2.2)
      let compatible := fun (v : Arc) (box : Box) =>
        ∀ r : Arc, retained v r → rowInBox box r →
          (∀ j : Column, colInBox box j → j ∈ interval r) ∨
          (∀ j : Column, colInBox box j → j ∉ interval r)
      let compatibleMarkedBox := fun (α : Configuration) (v : Arc) (box : Box) =>
        compatible v box ∧
          ∃ rows : _root_.Finset Arc, (∀ r ∈ rows, retained v r) ∧ boundsMarks α rows box
      let contained := fun (small large : Box) =>
        large.1.1 ≤ small.1.1 ∧ small.1.2 ≤ large.1.2 ∧
        large.2.1 ≤ small.2.1 ∧ small.2.2 ≤ large.2.2
      (∃ sample : _root_.Equiv WordTuple Configuration,
        ∀ words : WordTuple,
          let α := sample words
          ∃! queues : QueueFamily, ∀ (v : Arc) (i : _root_.Fin (rowCount v)),
            let word := (words v).val
            let a := word i
            let color := queueOutput α queues v i
            color ∈ region v a ∧
            (start v a ∈ direct v → color = start v a) ∧
            (∀ w ∈ roleChildren v a, ∃ j : _root_.Fin (surplus w),
              j.val = preceding word i ∧ color = queues w j) ∧
            (∃ r ∈ effectiveRows α v,
              rowRank α v r = i.val ∧ color = α.val r)) ∧
      (∀ words : WordTuple,
        _root_.Finset.prod (_root_.Finset.univ : _root_.Finset Arc)
          (fun v => q ^ invCount (words v).val) =
        q ^ _root_.Finset.sum (_root_.Finset.univ : _root_.Finset Arc)
          (fun v => invCount (words v).val)) ∧
      (_root_.Finset.sum TupleSet
        (fun words => q ^ _root_.Finset.sum (_root_.Finset.univ : _root_.Finset Arc)
          (fun v => invCount (words v).val)) = phi) ∧
      (∀ (α : Configuration) (v : Arc),
        _root_.Finset.card (effectiveRows α v) = rowCount v ∧
        (∃ box : Box,
          boundsMarks α (effectiveRows α v) box ∧
          compatibleMarkedBox α v box ∧ rowInBox box v ∧ colInBox box (α.val v) ∧
          (∀ r : Arc, r ∈ effectiveRows α v ↔
            retained v r ∧ rowInBox box r ∧ colInBox box (α.val r)) ∧
          (∀ other : Box, compatibleMarkedBox α v other →
            rowInBox other v → colInBox other (α.val v) → contained other box)) ∧
        (∃ order : _root_.Equiv (_root_.Fin (rowCount v)) (EffectiveRow α v),
          (∀ i, rowRank α v (order i).val = i.val) ∧
          (∃ allocate : _root_.Equiv (↥(localWords v)) (Allocation α v),
            ∀ (word : ↥(localWords v)) i, (allocate word).val (order i) = word.val i))) ∧
      (∀ v : Arc,
        (∀ j : Column, (∃ a : Origin v, j ∈ region v a) ↔ j ∈ interval v) ∧
        (∀ (a b : Origin v) (j j' : Column), a < b →
          j ∈ region v a → j' ∈ region v b → j < j') ∧
        (∀ (a : Origin v) (j j' z : Column),
          j ∈ region v a → j' ∈ region v a → j ≤ z → z ≤ j' → z ∈ region v a) ∧
        (∀ (a : Origin v) (j : Column) (r : Arc), j ∈ region v a →
          (retained v r ∧ j ∈ interval r ↔ r = v ∨ inside v r)) ∧
        localWeight v =
          _root_.Finset.prod (_root_.Finset.univ : _root_.Finset (Origin v))
            (fun a => gaussian (cumulativeSize v a) (multiplicity v a)))
) :=
(by
  -- Alphabeta Math, English v3 Appendix A, Lemma 7 (PDF p. 8).
  -- The complete-slice boxes and paid postorder queues implement the
  -- deterministic batch refinement reviewed in
  -- docs/research/canonical-batch-source-faithfulness-verdict.md
  -- for Nge, arXiv:2302.09354v2, §3.6.2(7a–b), printed pp. 86–88.
  -- Each contiguous group has identical retained-row support. Preserve
  -- each original color and its order in the tail after recording the
  -- full local Gaussian allocation.
  -- The displayed factorial ratio on printed p. 88 has [y]! in the
  -- denominator where [z]! is needed: y = 2, z = 1 gives 1 instead of
  -- 1 + t in Nge's notation. Use Definition 4's inversion sum and the
  -- registered polynomial
  -- factorization in YoungParabolicGaussianSampling, via its declaration
  -- GaussianSamplingAux.successive. Its multiplicity-total hypothesis
  -- follows by counting the fibers of the word extracted from an attained
  -- marking. Use that count to connect the row count to the role sizes.
  -- Reuse GaussianSamplingAux.positionIso and sourceSlots from the same
  -- registered module to enumerate and reindex the word's occurrences.
  -- Use CanonicalAllSizeSurplusAndDepthIdentities for laminarity, integer
  -- surplus nonnegativity and vanishing root surplus at this same content.
  intro n hn Point Column M perfect crossingless arcs Arc interval inside children direct
    subtreeSize valid content k attained Configuration surplus rowCount roleStarts Origin start
    roleChildren region multiplicity q positions originWords invCount localWords WordTuple TupleSet
    localWeight phi gaussian cumulativeSize retained rowLevel effectiveRows rowRank EffectiveRow
    Allocation QueueFamily queueOutput preceding Box rowInBox colInBox boundsMarks compatible
    compatibleMarkedBox contained
  run_tac IO.eprintln "introduced endpoint binders"
  obtain ⟨lam, nonneg, root, _, _⟩ :=
    CanonicalAllSizeSurplusAndDepthIdentities n hn M perfect crossingless k attained
  run_tac IO.eprintln "instantiated supplier"
  let F := NgePaidQueue.matchingForest M lam
  run_tac IO.eprintln "constructed forest"
  have hneg : NgePaidQueue.Nonnegative F k := nonneg
  have hroot : NgePaidQueue.RootZero F k := fun v h =>
    congrArg Int.toNat (root v h)
  have hex : Nonempty (NgePaidQueue.Configuration F k) := by
    obtain ⟨α, hv, hc⟩ := attained
    exact ⟨⟨α, hv, hc⟩⟩
  run_tac IO.eprintln "proved forest facts"
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · run_tac IO.eprintln "queue clause"
    exact NgePaidQueue.queue_sample F k hneg hex hroot
  · run_tac IO.eprintln "weight clause"
    intro words
    exact Finset.prod_pow_eq_pow_sum _ _ _
  · run_tac IO.eprintln "total weight clause"
    exact NgePaidQueue.weight_sum F k
  · run_tac IO.eprintln "effective rows clause"
    intro α v
    exact ⟨NgePaidQueue.effective_card F k α v (hneg v),
      NgePaidQueue.effective_box F k α v, NgePaidQueue.paid_allocation F k hneg α v⟩
  · run_tac IO.eprintln "regions and Gaussian clause"
    intro v
    exact ⟨NgePaidQueue.region_cover F v, fun _ _ _ _ => NgePaidQueue.region_order F,
      NgePaidQueue.region_convex F v,
      fun _ _ _ hj => NgePaidQueue.compatible_row F ((NgePaidQueue.mem_region F).mp hj).1,
      NgePaidQueue.paid_gaussian F k hneg hex v⟩)

#print axioms CanonicalPaidPostorderConfigurationSampling

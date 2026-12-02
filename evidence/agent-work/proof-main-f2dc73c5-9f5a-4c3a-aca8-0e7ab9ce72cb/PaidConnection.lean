import WordConnection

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

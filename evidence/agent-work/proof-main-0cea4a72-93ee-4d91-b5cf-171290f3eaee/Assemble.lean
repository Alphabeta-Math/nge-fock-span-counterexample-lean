import Conservation
import Box

open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace NgePaidQueue
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [LinearOrder C]
variable (F : Forest V C) (k : C → Nat)

def queueOutput (α : Configuration F k) (queues : QueueFamily F k) : Output F k :=
  fun v => Fin.cases (α.val v) (queues v)

theorem queue_sample [Fintype C] (hn : Nonnegative F k) (attained : Nonempty (Configuration F k))
    (rootZero : RootZero F k) :
    ∃ sample : Tuple F k ≃ Configuration F k,
      ∀ words : Tuple F k, let α := sample words
        ∃! queues : QueueFamily F k, ∀ (v : V) (i : Fin (RowCount F k v)),
          let word := (words v).val
          let a := word i
          let color := queueOutput F k α queues v i
          color ∈ Region F v a ∧
          (start F v a ∈ Direct F v → color = start F v a) ∧
          (∀ w ∈ RoleChildren F v a, ∃ j : Fin (surplus F k w),
            j.val = preceding word i ∧ color = queues w j) ∧
          (∃ r ∈ effective F k α v, rowRank F k α v r = i.val ∧ color = α.val r) := by
  let d := decoded F k attained rootZero
  have hi : Function.Injective d := fun x y h =>
    follows_injective F k rootZero (decode_follows F k x) (decode_follows F k y) (fun v =>
      congrArg (fun a : Configuration F k => a.val v) h)
  have hs : Function.Surjective d := fun α => ⟨encode F k hn α, decoded_encode F k hn attained rootZero α⟩
  let e := Equiv.ofBijective d ⟨hi, hs⟩
  refine ⟨e, fun words => ?_⟩
  let α := e words
  have he : encode F k hn α = words := hi (decoded_encode F k hn attained rootZero α)
  let out := markedOutput F k hn α
  have hf : Follows F k words out := he ▸ encode_follows F k hn α
  let q : QueueFamily F k := fun v j => out v j.succ
  have hq : queueOutput F k α q = out := by
    funext v i
    exact Fin.cases (motive := fun i => queueOutput F k α q v i = out v i)
      (markedOutput_head F k hn α v).symm (fun _ => rfl) i
  refine ⟨q, ?_, ?_⟩
  · intro v i
    have hv := hf v i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hq]; exact hv.1
    · rw [hq]; exact hv.2.1
    · rw [hq]; exact hv.2.2
    · let r := order F k hn α v i
      refine ⟨r.val, r.property, rowOrder_rank F k α v (effective_card F k α v (hn v)) i, ?_⟩
      rw [hq]
      rfl
  · intro q' h
    have hfollow : Follows F k words (queueOutput F k α q') := fun v i =>
      let hv := h v i
      ⟨hv.1, hv.2.1, hv.2.2.1⟩
    have heq := follows_unique F k hfollow (hq.symm ▸ hf : Follows F k words (queueOutput F k α q))
    funext v j
    exact congrArg (fun output : Output F k => output v j.succ) heq

abbrev Allocation (α : Configuration F k) (v : V) :=
  { place : ↥(effective F k α v) → Origin F v //
    (∀ a : Origin F v, (univ.filter fun r => place r = a).card = size F k (surplus F k) v a) ∧
    (∀ r : ↥(effective F k α v), Region F v (place r) ⊆ F.I r.val) }

theorem paid_allocation (hn : Nonnegative F k) (α : Configuration F k) (v : V) :
    ∃ o : Fin (RowCount F k v) ≃ ↥(effective F k α v),
      (∀ i, rowRank F k α v (o i).val = i.val) ∧
      (∃ allocate : Words F k v ≃ Allocation F k α v,
        ∀ (word : Words F k v) i, (allocate word).val (o i) = word.val i) := by
  let o := order F k hn α v
  let transport := Equiv.arrowCongr o (Equiv.refl (Origin F v))
  have ht (f : Fin (RowCount F k v) → Origin F v) (r : ↥(effective F k α v)) :
      transport f r = f (o.symm r) := rfl
  have hc (f : Fin (RowCount F k v) → Origin F v) (a : Origin F v) :
      (GaussianSamplingAux.fiber f a).card = (univ.filter fun r => transport f r = a).card := by
    refine Finset.card_bij (fun i _ => o i) ?_ ?_ ?_
    · intro i hi
      simpa [ht] using (GaussianSamplingAux.mem_fiber f a i).mp hi
    · intro i _ j _ h
      exact o.injective h
    · intro r hr
      have h := (mem_filter_univ r).mp hr
      exact ⟨o.symm r, (GaussianSamplingAux.mem_fiber f a _).mpr (by simpa only [ht] using h),
        o.apply_symm_apply r⟩
  refine ⟨o, rowOrder_rank F k α v (effective_card F k α v (hn v)), ?_⟩
  let t : Words F k v ≃ Allocation F k α v := Equiv.subtypeEquiv transport (fun f => by
    simp only [GaussianSamplingAux.words, mem_filter_univ]
    constructor
    · intro hf
      refine ⟨fun a => (hc f a).symm.trans (hf a), fun r j hj => ?_⟩
      exact effective_subset F k r.property ((mem_region F).mp hj).1
    · intro hf a
      exact (hc f a).trans (hf.1 a))
  refine ⟨t, fun word i => ?_⟩
  change word.val (o.symm (o i)) = word.val i
  rw [Equiv.symm_apply_apply]

theorem weight_sum :
    (∑ words : Tuple F k, (Polynomial.X : Polynomial Int) ^
      ∑ v : V, GaussianSamplingAux.inv (words v).val) =
      ∏ v : V, GaussianSamplingAux.multi (RowCount F k v) (Starts F v).card
        (size F k (surplus F k) v) := by
  let W := fun (v : V) (w : Words F k v) => GaussianSamplingAux.weight w.val
  have h (v : V) : (∑ w : Words F k v, W v w) =
      GaussianSamplingAux.multi (RowCount F k v) (Starts F v).card (size F k (surplus F k) v) := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach
      (GaussianSamplingAux.words (RowCount F k v) (Starts F v).card (size F k (surplus F k) v))
      (fun w => GaussianSamplingAux.weight w)
  simp_rw [← Finset.prod_pow_eq_pow_sum, ← h]
  exact (Fintype.prod_sum W).symm

theorem paid_gaussian (hn : Nonnegative F k) (attained : Nonempty (Configuration F k)) (v : V) :
    GaussianSamplingAux.multi (RowCount F k v) (Starts F v).card (size F k (surplus F k) v) =
    ∏ a : Origin F v,
      GaussianSamplingAux.gauss (∑ z ∈ Iic a, size F k (surplus F k) v z) (size F k (surplus F k) v a) := by
  obtain ⟨α⟩ := attained
  let word := encode F k hn α v
  -- The attained marking gives an origin word with the listed counts.
  -- Counting its fibers verifies the total needed by the registered
  -- parabolic Gaussian factorization.
  have ht := GaussianSamplingAux.card_fibers word.val
  simp_rw [GaussianSamplingAux.card_fiber word] at ht
  exact GaussianSamplingAux.successive ht

end
end NgePaidQueue

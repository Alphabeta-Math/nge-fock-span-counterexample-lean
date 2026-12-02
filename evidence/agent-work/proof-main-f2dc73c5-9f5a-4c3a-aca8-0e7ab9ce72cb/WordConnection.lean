import Sampling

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

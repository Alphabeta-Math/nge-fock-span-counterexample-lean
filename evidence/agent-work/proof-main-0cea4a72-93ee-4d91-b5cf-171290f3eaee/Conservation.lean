import Decode

open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace NgePaidQueue
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [LinearOrder C]
variable (F : Forest V C) (k : C → Nat)

abbrev RootZero := ∀ v : V, (¬ ∃ w, F.I v ⊂ F.I w) → surplus F k v = 0

theorem follows_at_slot {words : Tuple F k} {out : Output F k} (h : Follows F k words out)
    (v : V) (a : Origin F v) (l : Fin (size F k (surplus F k) v a)) :
    let i := GaussianSamplingAux.sourceSlots (words v) ⟨a, l⟩
    (start F v a ∈ Direct F v → out v i = start F v a) ∧
    (∀ w (hw : w ∈ RoleChildren F v a), out v i = out w (Fin.cast (size_child F k hw) l).succ) := by
  dsimp only
  let i := GaussianSamplingAux.sourceSlots (words v) ⟨a, l⟩
  obtain ⟨hi, hl⟩ := slot_occurrence (words v) a l
  obtain ⟨_, hd, hc⟩ := h v i
  change (words v).val i = a at hi
  change preceding (words v).val i = l.val at hl
  change (start F v ((words v).val i) ∈ Direct F v → out v i =
    start F v ((words v).val i)) at hd
  change ∀ w ∈ RoleChildren F v ((words v).val i), ∃ j : Fin (surplus F k w),
    j.val = preceding (words v).val i ∧ out v i = out w j.succ at hc
  refine ⟨fun ha => hd (by simpa only [hi] using ha) |>.trans (congrArg (start F v) hi), ?_⟩
  intro w hw
  obtain ⟨j, hj, he⟩ := hc w (by simpa only [hi] using hw)
  have hji : j = Fin.cast (size_child F k hw) l := Fin.ext (hj.trans hl)
  exact he.trans (congrArg (fun p : Fin (surplus F k w) => out w p.succ) hji)

-- Count one original color at a time. Reindex positions by their origin and
-- occurrence number. The child contribution is exactly its ordered tail.
def tailCount (out : Output F k) (j : C) (v : V) : Nat :=
  ∑ i : Fin (surplus F k v), if out v i.succ = j then 1 else 0

theorem sum_partition {A B : Type} [Fintype A] [DecidableEq B] (parts : A → Finset B)
    (s : Finset B) (h : ∀ b, b ∈ s ↔ ∃ a, b ∈ parts a)
    (hu : ∀ a a' b, b ∈ parts a → b ∈ parts a' → a = a') (f : B → Nat) :
    (∑ a, (parts a).sum f) = s.sum f := by
  have hs : univ.biUnion parts = s := by
    ext b
    simp only [mem_biUnion, mem_univ, true_and, h b]
  rw [← hs, Finset.sum_biUnion]
  intro a _ a' _ hn
  exact Finset.disjoint_left.mpr (fun b hb hb' => hn (hu a a' b hb hb'))

theorem direct_sum (v : V) (j : C) :
    (∑ a : Origin F v, if start F v a ∈ Direct F v then
      (if start F v a = j then k (start F v a) else 0) else 0) =
      if j ∈ Direct F v then k j else 0 := by
  by_cases hd : j ∈ Direct F v
  · obtain ⟨a, ha⟩ := direct_start F hd
    rw [ite_eq_left hd, Finset.sum_eq_single a]
    · simp [ha, hd]
    · intro a' _ hn
      have hne : start F v a' ≠ j := fun h => hn ((start_lt F v).injective (h.trans ha.symm))
      simp [hne]
    · simp
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro a _
    by_cases he : start F v a = j
    · simp [he, hd]
    · simp [he]

theorem count_step {words : Tuple F k} {out : Output F k} (h : Follows F k words out)
    (v : V) (j : C) :
    (∑ i : Fin (RowCount F k v), if out v i = j then 1 else 0) =
      (if j ∈ Direct F v then k j else 0) + (Children F v).sum (tailCount F k out j) := by
  let term := fun i : Fin (RowCount F k v) => if out v i = j then (1 : Nat) else 0
  let s := size F k (surplus F k) v
  let p := GaussianSamplingAux.sourceSlots (words v)
  let d := fun a : Origin F v => if start F v a ∈ Direct F v then
    (if start F v a = j then k (start F v a) else 0) else 0
  have hslot (a : Origin F v) :
      (∑ l : Fin (s a), term (p ⟨a,l⟩)) =
        d a + (RoleChildren F v a).sum (tailCount F k out j) := by
    rcases role_cases F a with ⟨hd, hc, _⟩ | ⟨hd, w, hc, _, _, _⟩
    · have he (l : Fin (s a)) : term (p ⟨a,l⟩) =
          if start F v a = j then 1 else 0 :=
        if_congr (Iff.of_eq (congrArg (fun x => x = j) ((follows_at_slot F k h v a l).1 hd))) rfl rfl
      simp only [he, d, hd, ite_true, hc, sum_empty, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change size F k (surplus F k) v a * (if start F v a = j then 1 else 0) = _
      rw [size_direct F k hd]
      split <;> simp
    · have hw : w ∈ RoleChildren F v a := hc.symm ▸ mem_singleton_self w
      simp only [d, hd, ite_false, hc, Finset.sum_singleton, zero_add, tailCount]
      apply Fintype.sum_equiv (finCongr (size_child F k hw))
      intro l
      exact if_congr (Iff.of_eq (congrArg (fun x => x = j) ((follows_at_slot F k h v a l).2 w hw))) rfl rfl
  have hchildren : (∑ a : Origin F v, (RoleChildren F v a).sum (tailCount F k out j)) =
      (Children F v).sum (tailCount F k out j) := by
    apply sum_partition
    · intro w
      exact ⟨fun hw => ⟨(child_start F hw).choose, (child_start F hw).choose_spec.1⟩,
        fun ⟨_, hw⟩ => ((role_child_mem F).mp hw).1⟩
    · intro a a' w ha ha'
      exact (start_lt F v).injective (((role_child_mem F).mp ha).2.trans
        ((role_child_mem F).mp ha').2.symm)
  calc
    (∑ i, term i) = ∑ x : Σ a : Origin F v, Fin (s a), term (p x) :=
      (Fintype.sum_equiv p (fun x => term (p x)) term (fun _ => rfl)).symm
    _ = ∑ a : Origin F v, ∑ l : Fin (s a), term (p ⟨a,l⟩) := Fintype.sum_sigma _
    _ = (∑ a : Origin F v, d a) + (Children F v).sum (tailCount F k out j) := by
      simp only [hslot, Finset.sum_add_distrib, hchildren]
    _ = _ := congrArg (fun t => t + (Children F v).sum (tailCount F k out j)) (direct_sum F k v j)

theorem total_direct (attained : Nonempty (Configuration F k)) (j : C) :
    (∑ v : V, if j ∈ Direct F v then k j else 0) = k j := by
  by_cases h : ∃ v, j ∈ Direct F v
  · obtain ⟨v, hv⟩ := h
    rw [Finset.sum_eq_single v, ite_eq_left hv]
    · intro w _ hn
      exact ite_eq_right (fun hw => hn (direct_unique F hw hv))
    · simp
  · obtain ⟨α⟩ := attained
    have hn (r : V) : α.val r ≠ j := by
      intro he
      exact h (direct_exists F (he ▸ α.property.1 r))
    have hz := congrFun α.property.2 j
    change (univ.filter fun r => α.val r = j).card = k j at hz
    have hd (v : V) : j ∉ Direct F v := fun hv => h ⟨v, hv⟩
    simp [hn] at hz
    simp [hd, ← hz]

theorem total_tails (rootZero : RootZero F k) (out : Output F k) (j : C) :
    (∑ v : V, (Children F v).sum (tailCount F k out j)) = ∑ v : V, tailCount F k out j v := by
  classical
  let s : Finset V := univ.filter fun w => ∃ v, F.I w ⊂ F.I v
  have hs : (∑ v : V, (Children F v).sum (tailCount F k out j)) =
      s.sum (tailCount F k out j) := by
    apply sum_partition
    · intro w
      simp only [s, mem_filter_univ]
      exact ⟨fun h => ⟨(child_parent F h).choose, (child_parent F h).choose_spec.1⟩,
        fun ⟨v, hv⟩ => ⟨v, ((child_mem F).mp hv).1⟩⟩
    · intro v v' w hv hv'
      have h := (child_parent F ⟨v, ((child_mem F).mp hv).1⟩).choose_spec.2
      exact (h v hv).trans (h v' hv').symm
  rw [hs]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  have hr : ¬ ∃ w, F.I v ⊂ F.I w := by simpa [s] using hv
  have hz := rootZero v hr
  exact Finset.sum_eq_zero (fun i _ => (Nat.not_lt_zero _ (i.isLt.trans_le hz.le)).elim)

/-- Head plus tail equals the incoming allocation. Sum over all arcs, then
cancel every child tail against the same tail at its own vertex. Roots have
empty tails. This is the bottom-up conservation argument of Lemma 7
written as a single finite-sum identity for each original column. -/
theorem content_heads (attained : Nonempty (Configuration F k)) (rootZero : RootZero F k)
    {words : Tuple F k} {out : Output F k} (h : Follows F k words out) :
    Content (fun v => out v 0) = k := by
  funext j
  have hs (v : V) :
      (if out v 0 = j then 1 else 0) + tailCount F k out j v =
      (if j ∈ Direct F v then k j else 0) + (Children F v).sum (tailCount F k out j) := by
    rw [← count_step F k h v j, Fin.sum_univ_succ]
    rfl
  have H := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hs v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, total_direct F k attained,
    total_tails F k rootZero] at H
  exact (Finset.card_filter _ _).trans (Nat.add_right_cancel H)

def decoded (attained : Nonempty (Configuration F k)) (rootZero : RootZero F k)
    (words : Tuple F k) : Configuration F k :=
  let out := decodeOutput F k words
  ⟨fun v => out v 0, fun v => ((mem_region F).mp (decode_follows F k words v 0).1).1,
    content_heads F k attained rootZero (decode_follows F k words)⟩

theorem decoded_encode (hn : Nonnegative F k) (attained : Nonempty (Configuration F k))
    (rootZero : RootZero F k) (α : Configuration F k) :
    decoded F k attained rootZero (encode F k hn α) = α := by
  have he := follows_unique F k (decode_follows F k (encode F k hn α)) (encode_follows F k hn α)
  apply Subtype.ext
  funext v
  change decodeOutput F k (encode F k hn α) v 0 = α.val v
  rw [he, markedOutput_head]

-- Once the heads are fixed, the root outputs are fixed. A child's tail
-- is the corresponding ordered restriction of the known parent output.
theorem follows_injective [Fintype C] (rootZero : RootZero F k) {words words' : Tuple F k}
    {out out' : Output F k} (h : Follows F k words out) (h' : Follows F k words' out')
    (hh : ∀ v, out v 0 = out' v 0) : words = words' := by
  have equiv_word (v : V) (he : out v = out' v) : words v = words' v := by
    apply Subtype.ext
    funext i
    exact region_unique F ((h v i).1) (by rw [he]; exact (h' v i).1)
  have eq_out (v : V) : out v = out' v := by
    induction v using (measure fun v => Fintype.card C - (F.I v).card).wf.induction with
    | h v ih =>
      have ht (j : Fin (surplus F k v)) : out v j.succ = out' v j.succ := by
        by_cases hex : ∃ w, F.I v ⊂ F.I w
        · obtain ⟨p, hp, _⟩ := child_parent F hex
          have hlt := card_lt_card ((child_mem F).mp hp).1
          have hbound : (F.I p).card ≤ Fintype.card C := Finset.card_le_univ _
          have hm : Fintype.card C - (F.I p).card < Fintype.card C - (F.I v).card := by omega
          have he := ih p hm
          have hew := equiv_word p he
          obtain ⟨a, ha, _⟩ := child_start F hp
          let l := Fin.cast (size_child F k ha).symm j
          have hl : Fin.cast (size_child F k ha) l = j := Fin.ext rfl
          have h₁ := (follows_at_slot F k h p a l).2 v ha
          have h₂ := (follows_at_slot F k h' p a l).2 v ha
          rw [hew, he, hl] at h₁
          rw [hl] at h₂
          exact h₁.symm.trans h₂
        · have hz := rootZero v hex
          exact (Nat.not_lt_zero _ (j.isLt.trans_le hz.le)).elim
      funext i
      exact Fin.cases (hh v) ht i
  funext v
  exact equiv_word v (eq_out v)

end
end NgePaidQueue

import Encode

open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace NgePaidQueue
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [LinearOrder C]
variable (F : Forest V C) (k : C → Nat)

def occurrence {m h : Nat} {s : Fin h → Nat} (w : GaussianSamplingAux.Word m h s) (i : Fin m) :
    Fin (s (w.val i)) :=
  (GaussianSamplingAux.positionIso w (w.val i)).symm
    ⟨i, (GaussianSamplingAux.mem_fiber _ _ _).mpr rfl⟩

theorem occurrence_val {m h : Nat} {s : Fin h → Nat} (w : GaussianSamplingAux.Word m h s)
    (i : Fin m) : (occurrence w i).val = preceding w.val i := by
  let p := GaussianSamplingAux.positionIso w (w.val i)
  have hp : (p (occurrence w i)).val = i :=
    congrArg Subtype.val (p.apply_symm_apply _)
  have hh := rank_of_equiv _ p.toEquiv id
    (fun _ _ h => p.strictMono h) (occurrence w i)
  change ((GaussianSamplingAux.fiber w.val (w.val i)).filter fun l => l < (p (occurrence w i)).val).card =
    (occurrence w i).val at hh
  rw [hp] at hh
  exact hh.symm

theorem slot_occurrence {m h : Nat} {s : Fin h → Nat}
    (w : GaussianSamplingAux.Word m h s) (a : Fin h) (j : Fin (s a)) :
    let i := GaussianSamplingAux.sourceSlots w ⟨a,j⟩
    w.val i = a ∧ preceding w.val i = j.val := by
  dsimp only
  let p := GaussianSamplingAux.positionIso w a
  have he : GaussianSamplingAux.sourceSlots w ⟨a,j⟩ = (p j).val := rfl
  rw [he]
  have hv : w.val (p j).val = a := (GaussianSamplingAux.mem_fiber _ _ _).mp (p j).property
  refine ⟨hv, ?_⟩
  unfold preceding
  rw [hv]
  exact rank_of_equiv _ p.toEquiv id (fun _ _ h => p.strictMono h) j

theorem size_direct {v : V} {a : Origin F v} (hd : start F v a ∈ Direct F v) :
    size F k (surplus F k) v a = k (start F v a) := by
  rcases role_cases F a with ⟨_, h, _⟩ | ⟨h, _⟩
  · simp [size, hd, h]
  · exact (h hd).elim

theorem size_child {v : V} {a : Origin F v} {w : V} (hw : w ∈ RoleChildren F v a) :
    size F k (surplus F k) v a = surplus F k w := by
  rcases role_cases F a with ⟨_, h, _⟩ | ⟨hd, u, he, _, _, _⟩
  · simp [h] at hw
  · have hx : w = u := mem_singleton.mp (he ▸ hw)
    simp [size, hd, he, hx]

theorem role_child_exists {v : V} {a : Origin F v} (hd : start F v a ∉ Direct F v) :
    ∃ w, w ∈ RoleChildren F v a := by
  rcases role_cases F a with ⟨h, _⟩ | ⟨_, w, he, _, _, _⟩
  · exact (hd h).elim
  · exact ⟨w, he.symm ▸ mem_singleton_self w⟩

theorem role_child_unique {v : V} {a : Origin F v} {u w : V}
    (hu : u ∈ RoleChildren F v a) (hw : w ∈ RoleChildren F v a) : u = w := by
  obtain ⟨hu, hu'⟩ := (role_child_mem F).mp hu
  obtain ⟨hw, hw'⟩ := (role_child_mem F).mp hw
  exact child_of_start F hu hw (hu'.symm.trans hw')

def slotColor (v : V) (a : Origin F v) (j : Fin (size F k (surplus F k) v a))
    (get : ∀ w ∈ Children F v, Fin (surplus F k w) → C) : C :=
  if hd : start F v a ∈ Direct F v then start F v a
  else
    let w := (role_child_exists F hd).choose
    let hw := (role_child_exists F hd).choose_spec
    get w ((role_child_mem F).mp hw).1 (Fin.cast (size_child F k hw) j)

theorem slotColor_direct {v : V} {a : Origin F v} {j : Fin (size F k (surplus F k) v a)}
    (get : ∀ w ∈ Children F v, Fin (surplus F k w) → C) (hd : start F v a ∈ Direct F v) :
    slotColor F k v a j get = start F v a := by simp [slotColor, hd]

theorem slotColor_child {v : V} {a : Origin F v} {w : V} {j : Fin (size F k (surplus F k) v a)}
    (get : ∀ w ∈ Children F v, Fin (surplus F k w) → C) (hw : w ∈ RoleChildren F v a) :
    slotColor F k v a j get = get w ((role_child_mem F).mp hw).1 (Fin.cast (size_child F k hw) j) := by
  have hd : start F v a ∉ Direct F v := by
    rcases role_cases F a with ⟨_, h, _⟩ | ⟨hd, _⟩
    · simp [h] at hw
    · exact hd
  rw [slotColor, dite_eq_right hd]
  let u := (role_child_exists F hd).choose
  have hu : u ∈ RoleChildren F v a := (role_child_exists F hd).choose_spec
  change get u ((role_child_mem F).mp hu).1 (Fin.cast (size_child F k hu) j) = _
  have he := role_child_unique F hu hw
  subst w
  rfl

def decodeOutput (words : Tuple F k) : Output F k :=
  (measure fun v => (F.I v).card).wf.fix (fun v get i =>
    slotColor F k v ((words v).val i) (occurrence (words v) i)
      (fun w hw j => get w (card_lt_card ((child_mem F).mp hw).1) j.succ))

theorem decodeOutput_eq (words : Tuple F k) (v : V) (i : Fin (RowCount F k v)) :
    decodeOutput F k words v i = slotColor F k v ((words v).val i) (occurrence (words v) i)
      (fun w _ j => decodeOutput F k words w j.succ) := by
  unfold decodeOutput
  rw [WellFounded.fix_eq]

theorem decode_follows (words : Tuple F k) : Follows F k words (decodeOutput F k words) := by
  intro v
  induction v using (measure fun v => (F.I v).card).wf.induction with
  | h v ih =>
    intro i
    let a := (words v).val i
    let l := occurrence (words v) i
    let out := decodeOutput F k words
    have he : out v i = slotColor F k v a l (fun w _ j => out w j.succ) :=
      decodeOutput_eq F k words v i
    change out v i ∈ Region F v a ∧ (start F v a ∈ Direct F v → out v i = start F v a) ∧
      (∀ w ∈ RoleChildren F v a, ∃ j : Fin (surplus F k w),
        j.val = preceding (words v).val i ∧ out v i = out w j.succ)
    rcases role_cases F a with ⟨hd, hc, hr⟩ | ⟨hd, w, hc, hw, _, hr⟩
    · rw [he, slotColor_direct F k _ hd, hr, hc]
      exact ⟨mem_singleton_self _, fun _ => rfl, by simp⟩
    · have hmem : w ∈ RoleChildren F v a := hc.symm ▸ mem_singleton_self w
      let j := Fin.cast (size_child F k hmem) l
      have hout : out v i = out w j.succ := he.trans (slotColor_child F k _ hmem)
      obtain ⟨hj, _, _⟩ := ih w (card_lt_card ((child_mem F).mp hw).1) j.succ
      have hi : out w j.succ ∈ F.I w := (mem_region F).mp hj |>.1
      refine ⟨by rw [hout, hr]; exact hi, fun h => (hd h).elim, ?_⟩
      intro u hu
      have h : u = w := mem_singleton.mp (hc ▸ hu)
      subst u
      exact ⟨j, occurrence_val (words v) i, hout⟩

-- A fixed family of origin words determines every output uniquely by
-- well-founded induction on interval cardinality.
theorem follows_unique {words : Tuple F k} {out out' : Output F k}
    (h : Follows F k words out) (h' : Follows F k words out') : out = out' := by
  funext v
  induction v using (measure fun v => (F.I v).card).wf.induction with
  | h v ih =>
    funext i
    let a := (words v).val i
    have hl := h v i
    have hr := h' v i
    rcases role_cases F a with ⟨hd, _, _⟩ | ⟨_, w, he, hw, _, _⟩
    · exact (hl.2.1 hd).trans (hr.2.1 hd).symm
    · have hm : w ∈ RoleChildren F v a := he.symm ▸ mem_singleton_self w
      obtain ⟨j, hj, hcolor⟩ := hl.2.2 w hm
      obtain ⟨j', hj', hcolor'⟩ := hr.2.2 w hm
      have hindex : j = j' := Fin.ext (hj.trans hj'.symm)
      rw [hcolor, hcolor', hindex, ih w (card_lt_card ((child_mem F).mp hw).1)]

end
end NgePaidQueue

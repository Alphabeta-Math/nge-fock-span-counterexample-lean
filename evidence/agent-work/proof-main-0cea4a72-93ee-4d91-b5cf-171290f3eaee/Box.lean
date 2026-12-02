import Effective

open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

namespace NgePaidQueue
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] [LinearOrder C]
variable (F : Forest V C) (k : C → Nat)

abbrev Box (C : Type) := (Nat × Nat) × (C × C)
def rowInBox (B : Box C) (r : V) := B.1.1 ≤ F.level r ∧ F.level r ≤ B.1.2
def colInBox (B : Box C) (j : C) := B.2.1 ≤ j ∧ j ≤ B.2.2

def boundsMarks (α : Configuration F k) (rows : Finset V) (B : Box C) :=
  (∀ r ∈ rows, rowInBox F B r ∧ colInBox B (α.val r)) ∧
    (∃ r ∈ rows, F.level r = B.1.1) ∧
    (∃ r ∈ rows, F.level r = B.1.2) ∧
    (∃ r ∈ rows, α.val r = B.2.1) ∧
    (∃ r ∈ rows, α.val r = B.2.2)

def compatible (v : V) (B : Box C) :=
  ∀ r : V, ¬ F.I r ⊂ F.I v → rowInBox F B r →
    (∀ j : C, colInBox B j → j ∈ F.I r) ∨
    (∀ j : C, colInBox B j → j ∉ F.I r)

def compatibleMarkedBox (α : Configuration F k) (v : V) (B : Box C) :=
  compatible F v B ∧ ∃ rows : Finset V, (∀ r ∈ rows, ¬ F.I r ⊂ F.I v) ∧ boundsMarks F k α rows B

def contained (small large : Box C) :=
  large.1.1 ≤ small.1.1 ∧ small.1.2 ≤ large.1.2 ∧
    large.2.1 ≤ small.2.1 ∧ small.2.2 ≤ large.2.2

-- Use the complete-slice convention in Lemma 7. The visible hull is formed
-- after proper descendants are removed. Every retained row that meets its
-- horizontal slice contains the whole slice, including any unmarked row.
theorem effective_box (α : Configuration F k) (v : V) :
    ∃ B : Box C, boundsMarks F k α (effective F k α v) B ∧
      compatibleMarkedBox F k α v B ∧ rowInBox F B v ∧ colInBox B (α.val v) ∧
      (∀ r : V, r ∈ effective F k α v ↔
        ¬ F.I r ⊂ F.I v ∧ rowInBox F B r ∧ colInBox B (α.val r)) ∧
      (∀ B' : Box C, compatibleMarkedBox F k α v B' →
        rowInBox F B' v → colInBox B' (α.val v) → contained B' B) := by
  let rows := effective F k α v
  have hv : v ∈ rows := self_effective F k α v
  let levels := rows.image F.level
  let cols := rows.image α.val
  have hl : levels.Nonempty := ⟨F.level v, mem_image_of_mem _ hv⟩
  have hc : cols.Nonempty := ⟨α.val v, mem_image_of_mem _ hv⟩
  let B : Box C := ((levels.min' hl, levels.max' hl), (cols.min' hc, cols.max' hc))
  have hrow (r : V) (hr : r ∈ rows) : rowInBox F B r := by
    have he : F.level r ∈ levels := mem_image_of_mem _ hr
    exact ⟨min'_le _ _ he, le_max' _ _ he⟩
  have hcol (r : V) (hr : r ∈ rows) : colInBox B (α.val r) := by
    have he : α.val r ∈ cols := mem_image_of_mem _ hr
    exact ⟨min'_le _ _ he, le_max' _ _ he⟩
  have rowLo : ∃ r ∈ rows, F.level r = B.1.1 := mem_image.mp (min'_mem levels hl)
  have rowHi : ∃ r ∈ rows, F.level r = B.1.2 := mem_image.mp (max'_mem levels hl)
  have colLo : ∃ r ∈ rows, α.val r = B.2.1 := mem_image.mp (min'_mem cols hc)
  have colHi : ∃ r ∈ rows, α.val r = B.2.2 := mem_image.mp (max'_mem cols hc)
  have hbounds : boundsMarks F k α rows B :=
    ⟨fun r hr => ⟨hrow r hr, hcol r hr⟩, rowLo, rowHi, colLo, colHi⟩
  have hslice (j : C) (hj : colInBox B j) : j ∈ F.I v := by
    obtain ⟨r, hr, he⟩ := colLo
    obtain ⟨s, hs, he'⟩ := colHi
    exact F.convex v (α.val r) (α.val s) j ((mem_effective F k).mp hr).2
      ((mem_effective F k).mp hs).2 (he.symm ▸ hj.1) (he'.symm ▸ hj.2)
  have hret (r : V) (hr : r ∈ rows) : ¬ F.I r ⊂ F.I v := ((mem_effective F k).mp hr).1
  refine ⟨B, hbounds, ⟨?_, rows, hret, hbounds⟩, hrow v hv, hcol v hv, ?_, ?_⟩
  · intro r hr _
    by_cases h : ∃ j, colInBox B j ∧ j ∈ F.I r
    · obtain ⟨j, hj, hir⟩ := h
      rcases (compatible_row F (hslice j hj)).mp ⟨hr, hir⟩ with rfl | hh
      · exact Or.inl hslice
      · exact Or.inl fun z hz => hh.subset (hslice z hz)
    · exact Or.inr fun j hj he => h ⟨j, hj, he⟩
  · intro r
    exact ⟨fun hr => ⟨hret r hr, hrow r hr, hcol r hr⟩,
      fun ⟨hr, _, hj⟩ => (mem_effective F k).mpr ⟨hr, hslice _ hj⟩⟩
  · rintro B' ⟨hcompat, rs, hret', hmarks, ⟨r, hr, er⟩, ⟨s, hs, es⟩,
      ⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ hv' hm'
    have hslice' : ∀ j : C, colInBox B' j → j ∈ F.I v :=
      (hcompat v (fun h => lt_irrefl _ h) hv').resolve_right
        (fun he => he _ hm' (α.property.1 v))
    have hall (z : V) (hz : z ∈ rs) : z ∈ rows :=
      (mem_effective F k).mpr ⟨hret' z hz, hslice' _ (hmarks z hz).2⟩
    exact ⟨er ▸ (hrow r (hall r hr)).1, es ▸ (hrow s (hall s hs)).2,
      ex ▸ (hcol x (hall x hx)).1, ey ▸ (hcol y (hall y hy)).2⟩

end
end NgePaidQueue

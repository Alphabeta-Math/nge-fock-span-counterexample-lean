import AllSizeSource
open FockCounterexample.AllSizeSource
set_option linter.unusedVariables false
section
universe u
variable (K : Type u) [CommRing K] [Nontrivial K] [Algebra Complex K]
variable (n : Nat) (t A : Kˣ) (mode : Mode)
def old_Node := by
  classical
  exact
      let Point := _root_.Fin (2 * n)
      let Node := _root_.Fin (2 * n - 1)
      Node

example : old_Node n = Node n := rfl

def old_Match := by
  classical
  exact
      let Point := _root_.Fin (2 * n)
      let Node := _root_.Fin (2 * n - 1)
      let Match := {c : Point → Point //
        _root_.Function.Involutive c ∧ (∀ a, c a ≠ a) ∧
          ∀ a b, ¬ (a < b ∧ b < c a ∧ c a < c b)}
      Match

example : old_Match n = Matching n := rfl

def old_Arc := by
  classical
  exact
      let Point := _root_.Fin (2 * n)
      let Node := _root_.Fin (2 * n - 1)
      let Match := {c : Point → Point //
        _root_.Function.Involutive c ∧ (∀ a, c a ≠ a) ∧
          ∀ a b, ¬ (a < b ∧ b < c a ∧ c a < c b)}
      let Arc := fun c : Match => {a : Point // a < c.val a}
      Arc

example : old_Arc n = @FockCounterexample.AllSizeSource.Arc n := rfl

def old_covers := by
  classical
  exact
      let Point := _root_.Fin (2 * n)
      let Node := _root_.Fin (2 * n - 1)
      let Match := {c : Point → Point //
        _root_.Function.Involutive c ∧ (∀ a, c a ≠ a) ∧
          ∀ a b, ¬ (a < b ∧ b < c a ∧ c a < c b)}
      let Arc := fun c : Match => {a : Point // a < c.val a}
      let covers := fun (c : Match) (v : Arc c) (j : Node) =>
        v.val.val ≤ j.val ∧ j.val < (c.val v.val).val
      covers

example : old_covers n = FockCounterexample.AllSizeSource.covers (n := n) := rfl

def old_below := by
  classical
  exact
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
      below

example : old_below n = FockCounterexample.AllSizeSource.below (n := n) := rfl

def old_children := by
  classical
  exact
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
      children

example : old_children n = FockCounterexample.AllSizeSource.children (n := n) := rfl

def old_direct := by
  classical
  exact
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
      direct

example : old_direct n = FockCounterexample.AllSizeSource.direct (n := n) := rfl

def old_content := by
  classical
  exact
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
      content

example : old_content n = FockCounterexample.AllSizeSource.content (n := n) := rfl

def old_contents := by
  classical
  exact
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
      contents

example : old_contents n = FockCounterexample.AllSizeSource.contents (n := n) := rfl

end
set_option pp.all true
#print old_children
#print FockCounterexample.AllSizeSource.children
#print old_contents
#print FockCounterexample.AllSizeSource.contents

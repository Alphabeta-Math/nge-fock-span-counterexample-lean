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

def old_subtreeSize := by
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
      let subtreeSize := fun (c : Match) (v : Arc c) =>
        (_root_.Finset.filter (fun w : Arc c => w = v ∨ below c w v) _root_.Finset.univ).card
      subtreeSize

example : old_subtreeSize n = FockCounterexample.AllSizeSource.subtreeSize (n := n) := rfl

def old_surplus := by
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
      let subtreeSize := fun (c : Match) (v : Arc c) =>
        (_root_.Finset.filter (fun w : Arc c => w = v ∨ below c w v) _root_.Finset.univ).card
      let surplus := fun (c : Match) (k : Node → _root_.Nat) (v : Arc c) =>
        (_root_.Finset.sum (_root_.Finset.filter (covers c v) _root_.Finset.univ) k) - subtreeSize c v
      surplus

example : old_surplus n = FockCounterexample.AllSizeSource.surplus (n := n) := rfl

def old_height := by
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
      let subtreeSize := fun (c : Match) (v : Arc c) =>
        (_root_.Finset.filter (fun w : Arc c => w = v ∨ below c w v) _root_.Finset.univ).card
      let surplus := fun (c : Match) (k : Node → _root_.Nat) (v : Arc c) =>
        (_root_.Finset.sum (_root_.Finset.filter (covers c v) _root_.Finset.univ) k) - subtreeSize c v
      let height := fun (c : Match) (j : Node) =>
        (_root_.Finset.filter (fun v : Arc c => covers c v j) _root_.Finset.univ).card
      height

example : old_height n = FockCounterexample.AllSizeSource.height (n := n) := rfl

def old_strictPairs := by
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
      let subtreeSize := fun (c : Match) (v : Arc c) =>
        (_root_.Finset.filter (fun w : Arc c => w = v ∨ below c w v) _root_.Finset.univ).card
      let surplus := fun (c : Match) (k : Node → _root_.Nat) (v : Arc c) =>
        (_root_.Finset.sum (_root_.Finset.filter (covers c v) _root_.Finset.univ) k) - subtreeSize c v
      let height := fun (c : Match) (j : Node) =>
        (_root_.Finset.filter (fun v : Arc c => covers c v j) _root_.Finset.univ).card
      let strictPairs := fun c : Match =>
        (_root_.Finset.filter (fun p : Arc c × Arc c => below c p.2 p.1) _root_.Finset.univ).card
      strictPairs

example : old_strictPairs n = FockCounterexample.AllSizeSource.strictPairs (n := n) := rfl

def old_depth := by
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
      depth

example : old_depth n = FockCounterexample.AllSizeSource.depth (n := n) := rfl

def old_multiplicity := by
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
      multiplicity

example : old_multiplicity n = FockCounterexample.AllSizeSource.multiplicity (n := n) := rfl

def old_originWords := by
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
      originWords

example : old_originWords n = FockCounterexample.AllSizeSource.originWords (n := n) := rfl

def old_inv := by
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
      inv

example : old_inv n = (fun m => FockCounterexample.AllSizeSource.inversionCount (n := n) (m := m)) := rfl

def old_phi := by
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
      phi

example : old_phi K n = FockCounterexample.AllSizeSource.phi (K := K) (n := n) := rfl

def old_tableaux := by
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
      tableaux

example : old_tableaux  = FockCounterexample.AllSizeSource.tableaux := rfl

def old_maj := by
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
      maj

example : old_maj  = FockCounterexample.AllSizeSource.majorIndex := rfl

def old_theta := by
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
      theta

example : old_theta K = FockCounterexample.AllSizeSource.theta (K := K) := rfl

def old_deg := by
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
      deg

example : old_deg K n = FockCounterexample.AllSizeSource.degreeSlice K n := rfl

def old_h := by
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
      h

example : old_h K n = FockCounterexample.AllSizeSource.h (K := K) (n := n) := rfl

def old_cShift := by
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
      cShift

example : old_cShift K n t = FockCounterexample.AllSizeSource.cShift (n := n) t := rfl

def old_Q := by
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
      Q

example : old_Q K n t = FockCounterexample.AllSizeSource.Q (n := n) t := rfl

def old_q := by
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
      q

example : old_q K n t = FockCounterexample.AllSizeSource.q (n := n) t := rfl

def old_qInt := by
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
      qInt

example : old_qInt K n t = FockCounterexample.AllSizeSource.qInt (n := n) t := rfl

def old_jt := by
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
      jt

example : old_jt  = FockCounterexample.AllSizeSource.jt := rfl

def old_schur := by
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
      schur

example : old_schur K n = FockCounterexample.AllSizeSource.schur (K := K) (n := n) := rfl

def old_annihilate := by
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
      annihilate

example : old_annihilate K n t = FockCounterexample.AllSizeSource.annihilate (n := n) t := rfl

def old_durfee := by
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
      durfee

example : old_durfee  = FockCounterexample.AllSizeSource.durfee := rfl

def old_statistic := by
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
      statistic

example : old_statistic  = FockCounterexample.AllSizeSource.statistic := rfl

def old_sigma := by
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
      sigma

example : old_sigma K n t = FockCounterexample.AllSizeSource.sigma (n := n) t := rfl

def old_vector := by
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
      vector

example : old_vector K n t mode = FockCounterexample.AllSizeSource.vector (n := n) t mode := rfl

def old_F := by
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
      F

example : old_F K n = FockCounterexample.AllSizeSource.F K n := rfl

def old_W := by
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
      W

example : old_W K n t mode = FockCounterexample.AllSizeSource.W n t mode := rfl

def old_iota := by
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
      iota

example : old_iota K n t mode = FockCounterexample.AllSizeSource.iota (n := n) t mode := rfl

end

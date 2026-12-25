module

public import SameGame.Game

@[expose] public section

/-!
# Choosing commands in a repeated word

Section 5, selection and skipping. The implication used to justify a
deletion is contextual. For any left and right contexts, a winning residual
word gives a win of the original word. This respects the maximal-run rule
even at boundaries. The proofs below need no distinctness assumption on the
marker labels. Distinctness matters for the converse (ruling out short wins).
-/

namespace SameGame.Selector

variable {α : Type} {P : List α → Prop}

/-- Replacing the occurrence of v by u preserves acceptance in every context. -/
def Covers (P : List α → Prop) (u v : List α) : Prop :=
  ∀ l r : List α, P (l ++ v ++ r) → P (l ++ u ++ r)

/-- A block that can be discarded in any context. -/
abbrev Erase (P : List α → Prop) (u : List α) : Prop := Covers P u []

namespace Covers

variable {a b c d : List α}

theorem refl (P : List α → Prop) (u : List α) : Covers P u u :=
  fun _ _ h => h

theorem trans (hab : Covers P a b) (hbc : Covers P b c) : Covers P a c :=
  fun l r h => hab l r (hbc l r h)

theorem append (hab : Covers P a b) (hcd : Covers P c d) :
    Covers P (a ++ c) (b ++ d) := by
  intro l r h
  have hn := hcd (l ++ b) r (by simpa only [List.append_assoc] using h)
  simpa only [List.append_assoc] using hab l (c ++ r)
    (by simpa only [List.append_assoc] using hn)

theorem accept (hab : Covers P a b) (hb : P b) : P a := by
  simpa using hab [] [] (by simpa using hb)

end Covers

namespace Erase

variable {u v : List α}

theorem append (hu : Erase P u) (hv : Erase P v) : Erase P (u ++ v) :=
  Covers.append hu hv

theorem between (hw : Erase P (u ++ v)) {a : List α} (ha : Erase P a) :
    Erase P (u ++ a ++ v) := by
  have hs := ((Covers.refl P u).append ha).append (Covers.refl P v)
  rw [List.append_nil] at hs
  exact hs.trans hw

theorem left (hu : Erase P u) (v : List α) : Covers P (u ++ v) v :=
  Covers.append hu (Covers.refl P v)

theorem right (hu : Erase P u) (v : List α) : Covers P (v ++ u) v := by
  simpa only [List.append_nil] using (Covers.refl P v).append hu

end Erase

/-- Uniform insertion of a single pair. The language laws then also
give insertion of a triple by lengthening the leading run after a rotation. -/
def CanPair (P : List α → Prop) : Prop := ∀ x, Erase P [x, x]

theorem CanPair.three (pair : CanPair P) (h : Laws P) (x : α) :
    Erase P [x,x,x] := by
  intro l r hl
  have base := pair x l r hl
  rw [List.append_assoc] at base ⊢
  have rotated := h.rot base
  have longer : P (([x,x,x] ++ r) ++ l) := h.double rotated
  exact h.rot longer

/-- Double each letter in order. -/
def dup : List α → List α
  | [] => []
  | x :: xs => [x,x] ++ dup xs

@[simp] theorem dup_append (x y : List α) : dup (x ++ y) = dup x ++ dup y := by
  induction x with
  | nil => rfl
  | cons a x ih => simp only [List.cons_append, dup, ih, List.append_assoc]

@[simp] theorem length_dup (x : List α) : (dup x).length = 2 * x.length := by
  induction x with
  | nil => simp [dup]
  | cons a x ih => simp [dup, ih]; omega

theorem erase_dup (pair : CanPair P) (x : List α) : Erase P (dup x) := by
  induction x with
  | nil => exact Covers.refl P []
  | cons a x ih => exact Erase.append (pair a) ih

theorem erase_reverse (pair : CanPair P) (x : List α) :
    Erase P (x.reverse ++ x) := by
  induction x with
  | nil => exact Covers.refl P []
  | cons a x ih =>
    rw [List.reverse_cons, List.append_assoc]
    simpa only [List.append_assoc, List.cons_append, List.nil_append]
      using Erase.between (u := x.reverse) (v := x) ih (pair a)

theorem erase_bank (pair : CanPair P) (h : Laws P) (x : List α) :
    Erase P (dup x.reverse ++ x) := by
  induction x with
  | nil => exact Covers.refl P []
  | cons a x ih =>
    rw [List.reverse_cons, dup_append]
    simpa only [List.append_assoc, dup, List.cons_append, List.nil_append]
      using Erase.between (u := dup x.reverse) (v := x) ih (pair.three h a)

/-- The opening letters and doubled reverse, through the first xx. -/
def front (x y : α) (data : List α) :=
  [x,y] ++ dup data.reverse ++ [y,y,x,x]

/-- Equation (4), with A = data ++ kids. The child words occur only once. -/
def marker (x y : α) (data kids : List α) : List α :=
  front x y data ++ (data ++ kids) ++ [y,y,x,x]

private theorem erase_close (pair : CanPair P) (x y : α) :
    Erase P [y,y,x,x] :=
  Erase.append (pair y) (pair x)

private theorem surround (pair : CanPair P) (h : Laws P) (x y : α)
    {middle rest : List α} (hm : Erase P middle) (hr : Erase P ([x] ++ rest)) :
    Erase P ([x,y] ++ middle ++ ([y,y] ++ rest)) := by
  have inner := Erase.between (u := [y]) (v := [y,y]) (pair.three h y) hm
  have outer := Erase.between (u := [x]) (v := rest) hr inner
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using outer

theorem erase_front (pair : CanPair P) (h : Laws P) (x y : α) (data : List α) :
    Erase P (front x y data) :=
  surround pair h x y (rest := [x,x]) (erase_dup pair data.reverse) (pair.three h x)

theorem erase_front_short (pair : CanPair P) (h : Laws P) (x y : α) (data : List α) :
    Erase P ([x,y] ++ dup data.reverse ++ [y,y,x]) :=
  surround pair h x y (rest := [x]) (erase_dup pair data.reverse) (pair x)

private theorem erase_inner (pair : CanPair P) (h : Laws P) (x y : α)
    (data : List α) {kids : List α} (hk : Erase P kids) :
    Erase P (dup data.reverse ++ [y,y,x,x] ++ data ++ kids) :=
  Erase.append (Erase.between (erase_bank pair h data) (erase_close pair x y)) hk

theorem skip (pair : CanPair P) (h : Laws P) (x y : α)
    (data : List α) {kids : List α} (hk : Erase P kids) :
    Erase P (marker x y data kids) := by
  have hs := surround pair h x y (rest := [x,x]) (erase_inner pair h x y data hk)
    (pair.three h x)
  simpa only [marker, front, List.append_assoc, List.cons_append, List.nil_append] using hs

theorem skip_short (pair : CanPair P) (h : Laws P) (x y : α)
    (data : List α) {kids : List α} (hk : Erase P kids) :
    Erase P (front x y data ++ (data ++ kids) ++ [y,y,x]) := by
  have hs := surround pair h x y (rest := [x]) (erase_inner pair h x y data hk) (pair x)
  simpa only [front, List.append_assoc, List.cons_append, List.nil_append] using hs

theorem select (pair : CanPair P) (h : Laws P) (x y : α) (data kids : List α) :
    Covers P (marker x y data kids) (data ++ kids) :=
  (Erase.right (erase_close pair x y) _).trans (Erase.left (erase_front pair h x y data) _)

/-- Leaves store commands. An internal node stores its delimiter p,q and
opening letters for its two children, in left-to-right order. -/
inductive Tree (α : Type) where
  | leaf (cmd : List α)
  | node (p q xl yl xr yr : α) (left right : Tree α)

namespace Tree

def menu : Tree α → List (List α)
  | .leaf cmd => [cmd]
  | .node _ _ _ _ _ _ a b => a.menu ++ b.menu

def head : Tree α → List α
  | .leaf cmd => cmd
  | .node p q _ _ _ _ _ _ => [p,q]

def kids : Tree α → List α
  | .leaf _ => []
  | .node p q xl yl xr yr a b =>
      marker xl yl ([q,p] ++ a.head) a.kids ++
      marker xr yr ([q,p] ++ b.head) b.kids

/-- The word B at the vertex. In particular, B at the root gives the period V. -/
def word (t : Tree α) : List α := t.head ++ t.kids

/-- The marker Z of a nonroot vertex t with parent delimiter p,q. -/
def child (t : Tree α) (p q x y : α) : List α :=
  marker x y ([q,p] ++ t.head) t.kids

theorem erase_kids (pair : CanPair P) (h : Laws P) (t : Tree α) :
    Erase P t.kids := by
  induction t with
  | leaf _ => exact Covers.refl P []
  | node p q xl yl xr yr a b ha hb =>
    exact Erase.append
      (skip pair h xl yl ([q,p] ++ a.head) ha)
      (skip pair h xr yr ([q,p] ++ b.head) hb)

theorem skip_child (pair : CanPair P) (h : Laws P) (t : Tree α) (p q x y : α) :
    Erase P (t.child p q x y) :=
  skip pair h x y ([q,p] ++ t.head) (erase_kids pair h t)

theorem select_child (pair : CanPair P) (h : Laws P)
    (t : Tree α) (p q x y : α) :
    Covers P ([p,q] ++ t.child p q x y) t.word := by
  have hs := select pair h x y ([q,p] ++ t.head) t.kids
  apply ((Covers.refl P [p,q]).append hs).trans
  have hh : Erase P ([p,q] ++ [q,p]) := erase_reverse pair [q,p]
  simpa only [word, List.append_assoc] using Erase.left hh t.word

theorem choose_left (pair : CanPair P) (h : Laws P) (p q xl yl xr yr : α)
    (a b : Tree α) : Covers P (node p q xl yl xr yr a b).word a.word := by
  change Covers P ([p,q] ++ (a.child p q xl yl ++ b.child p q xr yr)) _
  rw [← List.append_assoc]
  exact (Erase.right (skip_child pair h b p q xr yr) _).trans
    (select_child pair h a p q xl yl)

theorem choose_right (pair : CanPair P) (h : Laws P) (p q xl yl xr yr : α)
    (a b : Tree α) : Covers P (node p q xl yl xr yr a b).word b.word := by
  change Covers P ([p,q] ++ (a.child p q xl yl ++ b.child p q xr yr)) _
  exact ((Covers.refl P [p,q]).append (Erase.left
    (skip_child pair h a p q xl yl) _)).trans (select_child pair h b p q xr yr)

/-- Any choice of a leaf is sound inside arbitrary contexts. -/
theorem choose (pair : CanPair P) (h : Laws P) (t : Tree α) {cmd : List α}
    (hm : cmd ∈ t.menu) : Covers P t.word cmd := by
  induction t with
  | leaf c =>
    simp only [menu, List.mem_singleton] at hm
    subst cmd
    simpa [word, head, kids] using Covers.refl P c
  | node p q xl yl xr yr a b ha hb =>
    rcases List.mem_append.mp hm with hu | hu
    · exact (choose_left pair h p q xl yl xr yr a b).trans (ha hu)
    · exact (choose_right pair h p q xl yl xr yr a b).trans (hb hu)

/-- Realize one independently chosen command per period. -/
theorem simulate (pair : CanPair P) (h : Laws P) (t : Tree α)
    (steps : List (List α)) (hs : ∀ cmd ∈ steps, cmd ∈ t.menu) :
    Covers P (power t.word steps.length) steps.flatten := by
  induction steps with
  | nil => exact Covers.refl P []
  | cons c cs ih =>
    simp only [List.length_cons, power, List.flatten_cons]
    exact (choose pair h t (hs c (by simp))).append
      (ih (fun u hu => hs u (List.mem_cons_of_mem _ hu)))

theorem win_power (pair : CanPair P) (h : Laws P) (t : Tree α)
    (steps : List (List α)) (hs : ∀ cmd ∈ steps, cmd ∈ t.menu)
    (hw : P steps.flatten) : P (power t.word steps.length) :=
  (simulate pair h t steps hs).accept hw

/-- Exact length identity for all full binary trees. Add 42 to the
period length when the root is internal. -/
theorem length_formula (t : Tree α) :
    t.word.length + 38 + 2 * t.head.length =
      38 * t.menu.length + 3 * t.menu.flatten.length := by
  induction t with
  | leaf c => simp [word, head, kids, menu]; omega
  | node p q xl yl xr yr a b ha hb =>
    simp only [word, kids, head, menu, marker, front, List.flatten_append, List.length_append,
      List.length_cons, List.length_nil, length_dup, List.length_reverse] at *
    omega

theorem length_node (p q xl yl xr yr : α) (a b : Tree α) :
    let t := node p q xl yl xr yr a b
    t.word.length + 42 = 38 * t.menu.length + 3 * t.menu.flatten.length := by
  have hl := length_formula (node p q xl yl xr yr a b)
  simp only [head, List.length_cons, List.length_nil] at hl
  dsimp only
  omega

theorem length_bound (t : Tree α) (J : Nat) (h : ∀ cmd ∈ t.menu, cmd.length ≤ J) :
    t.word.length ≤ (38+3*J)*t.menu.length := by
  have hf (m : List (List α)) (hm : ∀ cmd ∈ m, cmd.length ≤ J) :
      m.flatten.length ≤ J*m.length := by
    induction m with
    | nil => simp
    | cons a m ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ]
      have ht := ih (fun c hc => hm c (List.mem_cons_of_mem _ hc))
      have he := hm a (by simp)
      omega
  have hs := hf _ h
  have hl := length_formula t
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

end Tree

theorem canPairWin : CanPair (Win (α := α)) := by
  intro a l r h
  rw [List.append_nil] at h
  obtain ⟨n, hi⟩ := h.play
  exact (Play.step l r a 0 hi).win

/-- Section 5, upper bound. A winning concatenation gives a winning power
of the period under the original maximal-run rule. -/
theorem realizes (t : Tree α) (steps : List (List α))
    (hs : ∀ cmd ∈ steps, cmd ∈ t.menu) (hw : Win steps.flatten) :
    Win (power t.word steps.length) :=
  Tree.win_power canPairWin (win_laws α) t steps hs hw

end SameGame.Selector

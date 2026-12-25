module

public import SameGame.Substitution
public import SameGame.Selector
public import SameGame.Graph

@[expose] public section

/-! From balanced edge walks to actual winning powers. Slot labels may be
arbitrary for this implication. Only the lower bound uses their separation. -/
namespace SameGame.PathWords

open Graph Selector
variable {α : Type}

/-- Images of the positive state and parenthesis tokens. -/
structure Tokens (α : Type) where
  state : Vertex → List α
  mark : Mark → List α

def cmd (c : Tokens α) : Edge → List α
  | .epsilon s t => c.state s ++ (c.state t).reverse
  | .push s l t => c.state s ++ c.mark l ++ (c.state t).reverse
  | .pop s l t => c.state s ++ (c.mark l).reverse ++ (c.state t).reverse

variable (c : Tokens α)

private def Represents (s t : Vertex) (es : List Edge) : Prop :=
  (es = [] ∧ s = t) ∨
  Covers Win (es.flatMap (cmd c)) (c.state s ++ (c.state t).reverse)

private theorem erases {w : List α} (h : Win w) : Erase Win w := by
  intro l r hw
  exact h.insert l r (by simpa using hw)

private theorem seam (x : List α) : Erase Win (x.reverse ++ x) :=
  erases (by simpa using Win.mirror x.reverse)

private theorem remove_middle (l r w : List α) (hw : Erase Win w) :
    Covers Win (l ++ w ++ r) (l ++ r) := by
  simpa using ((Covers.refl Win l).append hw).append (Covers.refl Win r)

private theorem join {s t u : Vertex} {es fs : List Edge}
    (h : Represents c s u es) (g : Represents c u t fs) :
    Represents c s t (es ++ fs) := by
  rcases h with ⟨rfl,rfl⟩ | h
  · simpa using g
  rcases g with ⟨rfl,rfl⟩ | g
  · exact .inr (by simpa using h)
  right
  rw [List.flatMap_append]
  apply (h.append g).trans
  simpa only [List.append_assoc] using
    remove_middle (c.state s) (c.state t).reverse _ (seam (c.state u))

private theorem padded {s t : Vertex} {es : List Edge}
    (h : Represents c s t es) :
    Erase Win ((c.state s).reverse ++ es.flatMap (cmd c) ++ c.state t) := by
  rcases h with ⟨rfl,rfl⟩ | h
  · simpa using seam (c.state s)
  apply (((Covers.refl Win _).append h).append (Covers.refl Win _)).trans
  simpa only [List.append_assoc] using Erase.append (seam (c.state s)) (seam (c.state t))

private theorem wrap (s t : Vertex) (l : Mark) {u v : Vertex} {es : List Edge}
    (h : Represents c u v es) :
    Represents c s t (.push s l u :: es ++ [.pop v l t]) := by
  have inside := Erase.between (erases (Win.mirror (c.mark l))) (padded c h)
  right
  simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc, cmd, List.cons_append] using
    remove_middle (c.state s) (c.state t).reverse _ inside

variable {q : Axes} {b : Bool} {s t : Vertex} {es : List Edge}

private theorem represents (h : Path q b s es t) : Represents c s t es := by
  induction h with
  | empty => exact .inl ⟨rfl,rfl⟩
  | quiet i p => right; simp only [List.flatMap_cons, List.flatMap_nil,
      List.append_nil, cmd]; exact Covers.refl _ _
  | join _ _ ih jh => exact join c ih jh
  | wrap op _ cl ih => exact wrap c _ _ _ ih
  | reset _ _ ih => exact wrap c _ _ .reset ih

/-- Covers the cyclic seam as well as all linear seams. -/
theorem closed_wins (h : Path q b s es s) : Win (es.flatMap (cmd c)) := by
  rcases represents c h with ⟨rfl, _⟩ | hh
  · exact .nil
  · exact hh.accept (Win.mirror _)

theorem realizes_closed (t : Tree α) (h : Path q b s es s)
    (hm : ∀ e ∈ es, cmd c e ∈ t.menu) : Win (power t.word es.length) := by
  have hmem : ∀ w ∈ es.map (cmd c), w ∈ t.menu := by
    intro w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    exact hm e he
  simpa using Selector.realizes t (es.map (cmd c)) hmem
    (by simpa [List.flatMap_def] using closed_wins c h)

/-- Given a menu containing the edges of one balanced closed walk,
the coded period has a winning power of that exact exponent. -/
theorem realizes_coded (t : Tree α) (h : Path q b s es s)
    (hm : ∀ e ∈ es, cmd c e ∈ t.menu)
    (f : α → List (Fin 3)) (hf : ∀ x, ∃ u a, f x = u ++ [a] ++ u.reverse) :
    Win (power (t.word.flatMap f) es.length) :=
  Win.lift_power f hf _ _ (realizes_closed c t h hm)

end SameGame.PathWords

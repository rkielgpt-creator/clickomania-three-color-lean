module

public import SameGame.Game


@[expose] public section

/-!
# A stack machine for one-row clearability

`SR s w s'` : reading the word `w` from stack `s` the machine can reach stack `s'`.
On a letter `c` it may push `c` (the letter opens a block), or, when the top of the
stack is `c`, leave the stack unchanged (the letter is inside a block) or pop
(the letter closes the block). `SameGame.Win w ↔ SR [] w []` (`win_iff_sr`).

No Mathlib. Everything here is for an arbitrary alphabet.
-/
namespace Clickomania
open List SameGame

variable {α : Type}

inductive SR : List α → List α → List α → Prop where
  | nil (s : List α) : SR s [] s
  | opn {s w s' : List α} (c : α) : SR (c :: s) w s' → SR s (c :: w) s'
  | mid {s w s' : List α} (c : α) : SR (c :: s) w s' → SR (c :: s) (c :: w) s'
  | cls {s w s' : List α} (c : α) : SR s w s' → SR (c :: s) (c :: w) s'

theorem SR.append {s t r u v : List α} (h₁ : SR s u t) (h₂ : SR t v r) : SR s (u ++ v) r := by
  induction h₁ with
  | nil s => simpa using h₂
  | opn c _ ih => exact .opn c (ih h₂)
  | mid c _ ih => exact .mid c (ih h₂)
  | cls c _ ih => exact .cls c (ih h₂)

theorem SR.split {u v s r : List α} (h : SR s (u ++ v) r) : ∃ t, SR s u t ∧ SR t v r := by
  induction u generalizing s with
  | nil => exact ⟨s, .nil s, by simpa using h⟩
  | cons c u ih =>
    cases h with
    | opn _ h => obtain ⟨t, h₁, h₂⟩ := ih h; exact ⟨t, .opn c h₁, h₂⟩
    | mid _ h => obtain ⟨t, h₁, h₂⟩ := ih h; exact ⟨t, .mid c h₁, h₂⟩
    | cls _ h => obtain ⟨t, h₁, h₂⟩ := ih h; exact ⟨t, .cls c h₁, h₂⟩

theorem SR.split_iff {u v s r : List α} : SR s (u ++ v) r ↔ ∃ t, SR s u t ∧ SR t v r :=
  ⟨SR.split, fun ⟨_, h₁, h₂⟩ => h₁.append h₂⟩

theorem SR.nil_iff {s t : List α} : SR s [] t ↔ t = s :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil s⟩

/-- One letter: the three possible moves. -/
theorem SR.single {s t : List α} {c : α} :
    SR s [c] t ↔ t = c :: s ∨ (t = s ∧ ∃ r, s = c :: r) ∨ s = c :: t := by
  constructor
  · intro h
    cases h with
    | opn _ h => cases h; exact .inl rfl
    | mid _ h => cases h; exact .inr (.inl ⟨rfl, _, rfl⟩)
    | cls _ h => cases h; exact .inr (.inr rfl)
  · rintro (rfl | ⟨rfl, r, rfl⟩ | rfl)
    · exact .opn c (.nil _)
    · exact .mid c (.nil _)
    · exact .cls c (.nil _)

theorem SR.cons_iff {s t w : List α} {c : α} :
    SR s (c :: w) t ↔ ∃ r, SR s [c] r ∧ SR r w t := by
  have := SR.split_iff (u := [c]) (v := w) (s := s) (r := t)
  simpa using this

/-- A run of one colour. -/
theorem SR.mids (a : α) (t : List α) (k : Nat) : SR (a :: t) (replicate k a) (a :: t) := by
  induction k with
  | zero => exact .nil _
  | succ k ih => exact .mid a ih

theorem SR.run (a : α) (t : List α) (k : Nat) : SR t (replicate (k+2) a) t := by
  have h : SR (a :: t) (replicate k a ++ [a]) t := (SR.mids a t k).append (.cls a (.nil t))
  rw [← replicate_succ'] at h
  exact .opn a h

theorem sr_of_win {w : List α} (h : Win w) : SR [] w [] := by
  induction h with
  | nil => exact .nil []
  | step l r a k _ _ _ ih =>
    obtain ⟨t, h₁, h₂⟩ := ih.split
    exact (h₁.append (SR.run a t k)).append h₂

private theorem win_pair (c : α) : Win [c, c] := by
  have h := Win.step (α := α) [] [] c 0 (by simp) (by simp) (by simpa using Win.nil)
  simpa using h

theorem win_of_sr_aux {s w s' : List α} (h : SR s w s') : s' = [] → Win (s.reverse ++ w) := by
  induction h with
  | nil s => rintro rfl; simpa using Win.nil
  | opn c _ ih => intro e; simpa using ih e
  | @mid s w s' c _ ih =>
    intro e
    obtain ⟨n, hn⟩ := (ih e).play
    have := hn.duplicate s.reverse w c (by simp)
    simpa using this.win
  | @cls s w s' c _ ih =>
    intro e
    have := (win_pair c).insert s.reverse w (ih e)
    simpa using this

/-- The stack machine decides the game. -/
theorem win_iff_sr {w : List α} : Win w ↔ SR [] w [] :=
  ⟨sr_of_win, fun h => by simpa using win_of_sr_aux h rfl⟩

/-- Every letter left on the stack must still be closed by a letter of the word. -/
theorem SR.mem_of_stack {s w s' : List α} (h : SR s w s') :
    s' = [] → ∀ c ∈ s, c ∈ w := by
  induction h with
  | nil s => rintro rfl c hc; simp at hc
  | opn c _ ih => intro e d hd; exact mem_cons_of_mem _ (ih e d (mem_cons_of_mem _ hd))
  | mid c _ ih =>
    intro e d hd
    rcases mem_cons.mp hd with rfl | hd'
    · exact mem_cons_self
    · exact mem_cons_of_mem _ (ih e d (mem_cons_of_mem _ hd'))
  | cls c _ ih =>
    intro e d hd
    rcases mem_cons.mp hd with rfl | hd'
    · exact mem_cons_self
    · exact mem_cons_of_mem _ (ih e d hd')

/-- Letters on the final stack come from the initial stack or from the word. -/
theorem SR.stack_mem {s w s' : List α} (h : SR s w s') : ∀ c ∈ s', c ∈ s ∨ c ∈ w := by
  induction h with
  | nil s => intro c hc; exact .inl hc
  | opn c _ ih =>
    intro d hd
    rcases ih d hd with h | h
    · rcases mem_cons.mp h with rfl | h
      · exact .inr mem_cons_self
      · exact .inl h
    · exact .inr (mem_cons_of_mem _ h)
  | mid c _ ih =>
    intro d hd
    rcases ih d hd with h | h
    · exact .inl h
    · exact .inr (mem_cons_of_mem _ h)
  | cls c _ ih =>
    intro d hd
    rcases ih d hd with h | h
    · exact .inl (mem_cons_of_mem _ h)
    · exact .inr (mem_cons_of_mem _ h)

/-- Frame: a run never looks below a stack entry whose colour does not occur in the word. -/
theorem SR.frame {t s w s' : List α} {c : α} (h : SR (t ++ c :: s) w s') (hc : c ∉ w) :
    ∃ t', s' = t' ++ c :: s ∧ SR t w t' := by
  induction w generalizing t with
  | nil => have e := SR.nil_iff.mp h; subst e; exact ⟨t, rfl, .nil t⟩
  | cons x w ih =>
    have hx : x ≠ c := fun e => hc (e ▸ mem_cons_self)
    have hw : c ∉ w := fun e => hc (mem_cons_of_mem _ e)
    cases t with
    | nil =>
      generalize hs0 : ([] : List α) ++ c :: s = s0 at h
      cases h with
      | opn _ h =>
        subst hs0
        obtain ⟨t', e, h'⟩ := ih (t := [x]) h hw
        exact ⟨t', e, .opn x h'⟩
      | mid _ h => simp at hs0; exact absurd hs0.1.symm hx
      | cls _ h => simp at hs0; exact absurd hs0.1.symm hx
    | cons y t =>
      generalize hs0 : (y :: t) ++ c :: s = s0 at h
      cases h with
      | opn _ h =>
        subst hs0
        obtain ⟨t', e, h'⟩ := ih (t := x :: y :: t) h hw
        exact ⟨t', e, .opn x h'⟩
      | mid _ h =>
        simp at hs0
        obtain ⟨rfl, rfl⟩ := hs0
        obtain ⟨t', e, h'⟩ := ih (t := y :: t) h hw
        exact ⟨t', e, .mid y h'⟩
      | cls _ h =>
        simp at hs0
        obtain ⟨rfl, rfl⟩ := hs0
        obtain ⟨t', e, h'⟩ := ih (t := t) h hw
        exact ⟨t', e, .cls y h'⟩

/-- A run can be replayed on top of any stack. -/
theorem SR.lift {t w t' : List α} (h : SR t w t') (s : List α) : SR (t ++ s) w (t' ++ s) := by
  induction h with
  | nil t => exact .nil _
  | opn c _ ih => exact .opn c ih
  | mid c _ ih => exact .mid c ih
  | cls c _ ih => exact .cls c ih

/-- Restriction to a set of colours. -/
theorem SR.filter (P : α → Bool) {s w s' : List α} (h : SR s w s') :
    SR (s.filter P) (w.filter P) (s'.filter P) := by
  induction h with
  | nil s => exact .nil _
  | opn c _ ih =>
    by_cases hc : P c
    · simp only [filter_cons_of_pos hc] at ih ⊢; exact .opn c ih
    · simp only [filter_cons_of_neg hc] at ih ⊢; exact ih
  | mid c _ ih =>
    by_cases hc : P c
    · simp only [filter_cons_of_pos hc] at ih ⊢; exact .mid c ih
    · simp only [filter_cons_of_neg hc] at ih ⊢; exact ih
  | cls c _ ih =>
    by_cases hc : P c
    · simp only [filter_cons_of_pos hc] at ih ⊢; exact .cls c ih
    · simp only [filter_cons_of_neg hc] at ih ⊢; exact ih

/-- The first letter of a clearable word: it is matched after a clearable factor,
and then its block either ends or continues. -/
theorem SR.first {t s w : List α} {c : α} (h : SR (t ++ c :: s) w []) :
    ∃ a b, w = a ++ c :: b ∧ SR t a [] ∧ (SR s b [] ∨ SR (c :: s) b []) := by
  induction w generalizing t with
  | nil => have e := SR.nil_iff.mp h; simp at e
  | cons x w ih =>
    cases t with
    | nil =>
      generalize hs0 : ([] : List α) ++ c :: s = s0 at h
      cases h with
      | opn _ h =>
        subst hs0
        obtain ⟨a, b, rfl, h₁, h₂⟩ := ih (t := [x]) h
        exact ⟨x :: a, b, rfl, .opn x h₁, h₂⟩
      | mid _ h =>
        simp at hs0; obtain ⟨rfl, rfl⟩ := hs0
        exact ⟨[], w, rfl, .nil _, .inr h⟩
      | cls _ h =>
        simp at hs0; obtain ⟨rfl, rfl⟩ := hs0
        exact ⟨[], w, rfl, .nil _, .inl h⟩
    | cons y t =>
      generalize hs0 : (y :: t) ++ c :: s = s0 at h
      cases h with
      | opn _ h =>
        subst hs0
        obtain ⟨a, b, rfl, h₁, h₂⟩ := ih (t := x :: y :: t) h
        exact ⟨x :: a, b, rfl, .opn x h₁, h₂⟩
      | mid _ h =>
        simp at hs0; obtain ⟨rfl, rfl⟩ := hs0
        obtain ⟨a, b, rfl, h₁, h₂⟩ := ih (t := y :: t) h
        exact ⟨y :: a, b, rfl, .mid y h₁, h₂⟩
      | cls _ h =>
        simp at hs0; obtain ⟨rfl, rfl⟩ := hs0
        obtain ⟨a, b, rfl, h₁, h₂⟩ := ih (t := t) h
        exact ⟨y :: a, b, rfl, .cls y h₁, h₂⟩

/-- Clearable words, as runs of the stack machine. -/
abbrev Clr (w : List α) : Prop := SR [] w []

theorem clr_iff_win {w : List α} : Clr w ↔ Win w := win_iff_sr.symm

theorem Clr.cons_iff {c : α} {w : List α} : Clr (c :: w) ↔ SR [c] w [] :=
  ⟨fun h => by cases h with | opn _ h => exact h, fun h => .opn c h⟩

/-- First-letter decomposition of a clearable word. -/
theorem Clr.first {c : α} {w : List α} (h : Clr (c :: w)) :
    ∃ a b, w = a ++ c :: b ∧ Clr a ∧ (Clr b ∨ Clr (c :: b)) := by
  obtain ⟨a, b, e, h₁, h₂⟩ := SR.first (t := []) (s := []) (Clr.cons_iff.mp h)
  exact ⟨a, b, e, h₁, h₂.imp id Clr.cons_iff.mpr⟩

theorem Clr.append {u v : List α} (hu : Clr u) (hv : Clr v) : Clr (u ++ v) := SR.append hu hv

theorem Clr.frame {w : List α} (h : Clr w) (s : List α) : SR s w s := by
  simpa using h.lift s

end Clickomania

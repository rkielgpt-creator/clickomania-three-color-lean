module

public import SameGame.Basic

@[expose] public section

/-! Maximal runs and arbitrary parts of runs. The auxiliary predicate counts
deletions. Doubling a letter preserves that count under the relaxed rule. -/
namespace SameGame

variable {α : Type}
open List

/-- A legal play ending in the empty word. Neither endpoint of the deleted
run may extend into the neighboring words. -/
inductive Win : List α → Prop where
  | nil : Win []
  | step (l r : List α) (a : α) (k : Nat)
      (left : ¬ ∃ u, l = u ++ [a]) (right : ¬ ∃ v, r = a :: v)
      (rest : Win (l ++ r)) : Win (l ++ replicate (k+2) a ++ r)

/-- Relaxed play allows deletion of a constant factor of length at least two. -/
inductive Play : Nat → List α → Prop where
  | nil : Play 0 []
  | step {n : Nat} (l r : List α) (a : α) (k : Nat)
      (rest : Play n (l ++ r)) : Play (n+1) (l ++ replicate (k+2) a ++ r)

theorem Win.play {w : List α} (h : Win w) : ∃ n, Play n w := by
  induction h with
  | nil => exact ⟨0, .nil⟩
  | step l r a k _ _ _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, .step l r a k hn⟩

private theorem split_letter {u v l r : List α} {a : α}
    (e : u ++ a :: v = l ++ r) :
    (∃ t, l = u ++ a :: t ∧ v = t ++ r) ∨
    (∃ t, u = l ++ t ∧ r = t ++ a :: v) := by
  rcases append_eq_append_iff.mp e with ⟨t, ht, hx⟩ | h
  · rcases cons_eq_append_iff.mp hx with ⟨rfl, hr⟩ | ⟨t', he, hv⟩
    · exact .inr ⟨[], by simp [ht], by simpa using hr⟩
    · exact .inl ⟨t', by rw [ht, he], hv⟩
  · exact .inr h

private theorem dup_const {a b : α} {k : Nat} {u v : List α}
    (he : replicate k b = u ++ a :: v) :
    u ++ a :: a :: v = replicate (k+1) b := by
  obtain ⟨hlen, hall⟩ := eq_replicate_iff.mp he.symm
  apply eq_replicate_iff.mpr
  constructor
  · simp only [length_append, length_cons] at hlen ⊢
    omega
  · intro x hx
    exact hall x (by simpa using hx)

theorem Play.duplicate {n : Nat} {w : List α} (h : Play n w)
    (u v : List α) (a : α) (e : w = u ++ a :: v) :
    Play n (u ++ a :: a :: v) := by
  induction h generalizing u v with
  | nil => simp at e
  | @step n l r b k rest ih =>
    rw [append_assoc] at e
    rcases split_letter e.symm with ⟨t, hl, hv⟩ | ⟨t, hu, hr⟩
    · subst l v
      have hr' := ih u (t ++ r) (by simp)
      simpa using Play.step (u ++ a :: a :: t) r b k (by simpa using hr' : Play n _)
    · subst u
      rcases split_letter hr.symm with ⟨z, hc, hv⟩ | ⟨z, ht, hr'⟩
      · subst v
        have hd := dup_const hc
        have hs := Play.step l r b (k+1) rest
        rw [show k+1+2 = k+2+1 by omega, ← hd] at hs
        simpa using hs
      · subst t r
        have hr'' := ih (l ++ z) v (by simp)
        simpa using Play.step l (z ++ a :: a :: v) b k (by simpa using hr'' : Play n _)

theorem Play.more {n : Nat} (l r : List α) (a : α)
    (h : Play n (l ++ a :: r)) (k : Nat) :
    Play n (l ++ replicate (k+1) a ++ r) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h' := ih.duplicate l (replicate k a ++ r) a (by simp [replicate_succ])
    simpa [replicate_succ] using h'

theorem Play.win {n : Nat} {w : List α} (h : Play n w) : Win w := by
  induction n generalizing w with
  | zero => cases h; exact .nil
  | succ n ih =>
    cases h with
    | step l r a k rest =>
      by_cases hl : ∃ u, l = u ++ [a]
      · obtain ⟨u, rfl⟩ := hl
        have hm := Play.more u r a (by simpa using rest : Play n _) (k+2)
        exact ih (by simpa [replicate_succ] using hm)
      by_cases hr : ∃ v, r = a :: v
      · obtain ⟨v, rfl⟩ := hr
        have hm := Play.more l v a rest (k+2)
        rw [replicate_succ'] at hm
        exact ih (by simpa using hm)
      exact .step l r a k hl hr (ih rest)

/-- Play in the inserted interval before touching its surroundings. -/
theorem Play.insert {n m : Nat} {w : List α} (h : Play n w)
    (u v : List α) (hw : Play m (u ++ v)) : Play (m+n) (u ++ w ++ v) := by
  induction h with
  | nil => simpa using hw
  | @step n l r a k _ ih =>
    simpa [Nat.add_assoc] using
      Play.step (u ++ l) (r ++ v) a k (by simpa using ih : Play (m+n) _)

theorem Play.rotate_one {n : Nat} {w : List α} (h : Play n w)
    (a : α) (v : List α) (he : w = a :: v) : Play n (v ++ [a]) := by
  induction h generalizing v with
  | nil => cases he
  | @step n l r b k rest ih =>
    cases l with
    | nil =>
      simp [replicate_succ] at he
      obtain ⟨rfl, rfl⟩ := he
      have h1 : Play 1 (replicate (k+1) b ++ [b]) := by
        rw [← replicate_succ']
        simpa using Play.step [] [] b k Play.nil
      have hi := (show Play n r by simpa using rest).insert (replicate (k+1) b) [b] h1
      simpa [replicate_succ, Nat.add_comm] using hi
    | cons c l =>
      simp only [cons_append, cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hr := ih (l ++ r) (by simp)
      simpa using Play.step l (r ++ [c]) b k (by simpa using hr : Play n _)

theorem Play.rotate {n : Nat} (u v : List α) (h : Play n (u ++ v)) : Play n (v ++ u) := by
  induction u generalizing v with
  | nil => simpa using h
  | cons a u ih =>
    have h1 := h.rotate_one a (u ++ v) (by simp)
    have h2 := ih (v ++ [a]) (by simpa using h1)
    simpa using h2

theorem Win.insert {w : List α} (h : Win w) (u v : List α) (hw : Win (u ++ v)) :
    Win (u ++ w ++ v) := by
  obtain ⟨_, hn⟩ := h.play
  obtain ⟨_, hm⟩ := hw.play
  exact (hn.insert u v hm).win

theorem win_laws (α : Type) : Laws (Win (α := α)) where
  nil := .nil
  append := by
    intro u v hu hv
    simpa using hu.insert [] v (by simpa using hv)
  rot := by
    intro u v h
    obtain ⟨n, hn⟩ := h.play
    exact (Play.rotate u v hn).win
  double := by
    intro a u h
    obtain ⟨n, hn⟩ := h.play
    exact (hn.duplicate [] u a rfl).win

end SameGame

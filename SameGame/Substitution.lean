module

public import SameGame.Game

@[expose] public section

/-! Relabeling and the upper bound in the ternary substitution. -/
namespace SameGame

open List
variable {α β : Type}

theorem power_map (f : α → β) (w : List α) (n : Nat) :
    power (w.map f) n = (power w n).map f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [power, ih]

theorem Play.map_letters {n : Nat} {w : List α} (h : Play n w) (f : α → β) :
    Play n (w.map f) := by
  induction h with
  | nil => exact .nil
  | @step n l r a k _ ih =>
    simpa using Play.step (l.map f) (r.map f) (f a) k (by simpa using ih : Play n _)

theorem Win.map_letters {w : List α} (h : Win w) (f : α → β) : Win (w.map f) := by
  obtain ⟨n, hn⟩ := h.play
  exact (hn.map_letters f).win

theorem win_power_relabel {f : α → β} {g : β → α} (left : ∀ x, g (f x) = x)
    (w : List α) (n : Nat) :
    Win (power (w.map f) n) ↔ Win (power w n) := by
  rw [power_map]
  constructor
  · intro h
    simpa [map_map, Function.comp_def, left] using h.map_letters g
  · exact fun h => h.map_letters f

theorem Win.run (x : α) (k : Nat) : Win (replicate (k+2) x) := by
  simpa using (Play.step [] [] x k Play.nil).win

theorem Win.mirror (w : List α) : Win (w ++ w.reverse) := by
  induction w with
  | nil => exact .nil
  | cons x w ih =>
    have pair : Win ([x] ++ [x]) := Win.run x 0
    simpa using ih.insert [x] [x] pair

theorem power_flatMap (f : α → List β) (w : List α) (n : Nat) :
    power (w.flatMap f) n = (power w n).flatMap f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [power, ih]

private theorem expand_centers (u : List α) (a : α) (n : Nat) (l r : List α)
    (h : Win (l ++ u ++ replicate (n+1) a ++ u.reverse ++ r)) :
    Win (l ++ power (u ++ [a] ++ u.reverse) (n+1) ++ r) := by
  induction n generalizing l with
  | zero => simpa [power] using h
  | succ n ih =>
    have pair : Win (u.reverse ++ u) := by simpa using Win.mirror u.reverse
    have hs := pair.insert (l ++ u ++ [a]) (replicate (n+1) a ++ u.reverse ++ r)
      (by simpa [replicate_succ] using h)
    rw [power]
    simpa only [append_assoc] using
      ih (l ++ (u ++ [a] ++ u.reverse)) (by simpa only [append_assoc] using hs)

theorem Win.codeword_power (u : List α) (a : α) (k : Nat) :
    Win (power (u ++ [a] ++ u.reverse) (k+2)) := by
  have hm := (Win.run a k).insert u u.reverse (Win.mirror u)
  simpa using expand_centers u a (k+1) [] [] (by simpa using hm)

private theorem flatMap_repl (f : α → List β) (a : α) (n : Nat) :
    (replicate n a).flatMap f = power (f a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [replicate_succ, power, ih]

/-- Any substitution sending one-letter runs of every deletable length
to winners preserves all winning plays. -/
theorem Win.substitution (f : α → List β) (hf : ∀ x k, Win (power (f x) (k+2)))
    {w : List α} (h : Win w) : Win (w.flatMap f) := by
  induction h with
  | nil => exact .nil
  | step l r a k _ _ _ ih =>
    simpa only [flatMap_append, flatMap_repl] using
      (hf a k).insert (l.flatMap f) (r.flatMap f) (by simpa only [flatMap_append] using ih)

/-- In particular, the first winning exponent cannot increase under
substitution by odd palindromes. No separation hypothesis is needed here. -/
theorem Win.lift_power (f : α → List β)
    (hf : ∀ x, ∃ u a, f x = u ++ [a] ++ u.reverse)
    (w : List α) (n : Nat) (h : Win (power w n)) : Win (power (w.flatMap f) n) := by
  rw [power_flatMap]
  apply Win.substitution f _ h
  intro x k
  obtain ⟨u,a,eq⟩ := hf x
  rw [eq]
  exact Win.codeword_power u a k

theorem length_uniform {f : α → List β} {m : Nat}
    (hf : ∀ x, (f x).length = m) (w : List α) :
    (w.flatMap f).length = w.length * m := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [flatMap_cons, length_append, hf, ih, length_cons, Nat.succ_mul, Nat.add_comm]

end SameGame

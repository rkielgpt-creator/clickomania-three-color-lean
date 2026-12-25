module

public import SameGame.Game


@[expose] public section

/-!
# Chain bound, part 1: statements that do not depend on the gadget

19 December 2026.
Built with Lean 4.19.0 on top of `SameGame.Game` of the certified package
(no Mathlib needed). See Section 5 of the paper for the hand proof.

* `Win.adjacent`   : (F2) a nonempty winner has two equal adjacent letters.
* `Win.two_le`     : a nonempty winner has length at least two.
* `pieces_le_half` : (C) k nonempty winners in a row have total length at least 2k.
* `no_three_adjacent` : Corollary 3 in abstract form, from the four
  consequences (A)-(D) of Lemma 2' and (H2), which are HYPOTHESES here.
-/
namespace SameGame.Chain
open List

variable {α : Type}

/-- (F2) A nonempty winner contains two equal adjacent letters. -/
theorem Win.adjacent {w : List α} (h : Win w) (hne : w ≠ []) :
    ∃ u a v, w = u ++ a :: a :: v := by
  cases h with
  | nil => exact absurd rfl hne
  | step l r a k _ _ _ =>
    exact ⟨l, a, replicate k a ++ r, by simp [replicate_succ]⟩

/-- A nonempty winner has length at least two. -/
theorem Win.two_le {w : List α} (h : Win w) (hne : w ≠ []) : 2 ≤ w.length := by
  obtain ⟨u, a, v, rfl⟩ := Win.adjacent h hne
  simp only [length_append, length_cons]
  omega

/-- (C) A concatenation of `k` nonempty winners has length at least `2k`. -/
theorem pieces_le_half (ps : List (List α))
    (hp : ∀ z ∈ ps, 0 < z.length ∧ Win z) :
    2 * ps.length ≤ ps.flatten.length := by
  induction ps with
  | nil => simp
  | cons z ps ih =>
    have hz := hp z (by simp)
    have h2 : 2 ≤ z.length :=
      Win.two_le hz.2 (by intro e; rw [e] at hz; exact absurd hz.1 (by simp))
    have := ih (fun y hy => hp y (by simp [hy]))
    simp only [flatten_cons, length_append, length_cons]
    omega

/-- Every word satisfies the chain bound with K = |w| / 2 (the quadratic fallback). -/
theorem pieces_le_length (w : List α) (ps : List (List α))
    (hp : ∀ z ∈ ps, 0 < z.length ∧ Win z) (sub : ps.flatten <:+: w) :
    ps.length ≤ w.length / 2 := by
  have h1 := pieces_le_half ps hp
  have h2 := sub.length_le
  omega

/-- The four kinds of letters of a token word. -/
inductive Kind | push1 | push2 | pop1 | pop2
  deriving DecidableEq

/-- Corollary 5 of the paper in abstract form.
`W i j` says that the factor from cut `i` to cut `j` of a token word of
length `n` is a nonempty winner; `kind j` is the kind of the letter after
cut `j`; `afterPop j` says that the token starting at `j` directly follows a pop.
Hypotheses (A)-(D) are what Lemma 2' and (H2) give:
(A) no winner starts at a letter of a pop;
(B) a winner starting at the second letter of a push ends after the first letter of a pop;
(C) a winner starting at the first letter of a push ends at a token boundary after a pop;
(D) if moreover that push directly follows a pop, the winner is followed by a pop or by nothing.
Then no three winners are adjacent. -/
theorem no_three_adjacent (n : Nat) (W : Nat → Nat → Prop)
    (kind : Nat → Kind) (afterPop : Nat → Prop)
    (hW : ∀ {i j}, W i j → i < j ∧ j ≤ n)
    (hA : ∀ {i j}, W i j → kind i ≠ .pop1 ∧ kind i ≠ .pop2)
    (hB : ∀ {i j}, W i j → kind i = .push2 → kind j = .pop2)
    (hC : ∀ {i j}, W i j → kind i = .push1 →
      j = n ∨ kind j = .pop1 ∨ (kind j = .push1 ∧ afterPop j))
    (hD : ∀ {i j}, W i j → kind i = .push1 → afterPop i → j = n ∨ kind j = .pop1)
    {i j k l : Nat} (h1 : W i j) (h2 : W j k) (h3 : W k l) : False := by
  have b2 := hW h2
  have b3 := hW h3
  have a1 := hA h1
  have a2 := hA h2
  have a3 := hA h3
  cases hk : kind i with
  | pop1 => exact a1.1 hk
  | pop2 => exact a1.2 hk
  | push2 => exact a2.2 (hB h1 hk)
  | push1 =>
    rcases hC h1 hk with e | e | ⟨e, f⟩
    · omega
    · exact a2.1 e
    · rcases hD h2 e f with g | g
      · omega
      · exact a3.1 g

end SameGame.Chain

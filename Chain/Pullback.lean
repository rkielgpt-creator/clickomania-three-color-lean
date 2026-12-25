module

public import Chain.Closed


@[expose] public section

/-!
# Chain bound, part 3: two general tools on covers

19 December 2026. Mathlib-free.

* `Cover.pullback` : restriction of a valid partition to a set of positions
  that is a union of blocks, read through an increasing enumeration `ι`.
  (Used to pass from an infix of w(x) to the token word of the fired rules.)
* `adjacent_in_closed` : a nonempty closed interval contains two adjacent
  positions in one block; hence two equal adjacent letters.
-/
namespace SameGame.Chain

variable {α : Type}

theorem Cover.pullback {w w' : List α} {R : Nat → Nat → Prop} (g : Cover w R)
    (ι : Nat → Nat)
    (inc : ∀ k l, k < l → l < w'.length → ι k < ι l)
    (val : ∀ k, k < w'.length → w'[k]? = w[ι k]?)
    (closed : ∀ k, k < w'.length → ∀ y, R (ι k) y → ∃ l, l < w'.length ∧ ι l = y) :
    Cover w' (fun k l => k < w'.length ∧ l < w'.length ∧ R (ι k) (ι l)) := by
  have inj : ∀ k l, k < w'.length → l < w'.length → k ≠ l → ι k ≠ ι l := by
    intro k l hk hl hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := inc k l h hl; omega
    · have := inc l k h hk; omega
  constructor
  · intro x y ⟨hx, hy, h⟩
    refine ⟨hx, hy, ?_⟩
    intro e; subst e
    exact (g.bounds h).2.2 rfl
  · intro x y ⟨hx, hy, h⟩
    exact ⟨hy, hx, g.symm h⟩
  · intro i j k l ⟨_, hk, h1⟩ ⟨_, hl, h2⟩ a b c
    exact g.nc h1 h2 (inc i j a (by omega)) (inc j k b hk) (inc k l c hl)
  · intro i hi
    have hr : ι i < w.length := by
      have h1 := val i hi
      rw [List.getElem?_eq_getElem hi] at h1
      apply Classical.byContradiction
      intro h
      rw [List.getElem?_eq_none (by omega)] at h1
      cases h1
    obtain ⟨y, hy⟩ := g.total (ι i) hr
    obtain ⟨l, hl, e⟩ := closed i hi y hy
    exact ⟨l, hi, hl, by rw [e]; exact hy⟩
  · intro i j ⟨hi, hj, h⟩
    rw [val i hi, val j hj]
    exact g.mono h
  · intro i j k ⟨hi, hj, h1⟩ ⟨_, hk, h2⟩ ne
    exact ⟨hi, hk, g.block h1 h2 (inj i k hi hk ne)⟩

/-- A nonempty closed interval contains two adjacent positions of one block. -/
theorem adjacent_in_closed {w : List α} {R : Nat → Nat → Prop} (g : Cover w R)
    {lo hi : Nat} (cl : ClosedIn R lo hi) (ne : lo < hi) (le : hi ≤ w.length) :
    ∃ x, lo ≤ x ∧ x + 1 < hi ∧ R x (x+1) := by
  have key : ∀ d x y, lo ≤ x → x < y → y < hi → R x y → y - x ≤ d →
      ∃ x, lo ≤ x ∧ x + 1 < hi ∧ R x (x+1) := by
    intro d
    induction d with
    | zero => intro x y _ h1 _ _ h2; omega
    | succ d ih =>
      intro x y hx hxy hy hR hd
      by_cases e : y = x + 1
      · subst e; exact ⟨x, hx, hy, hR⟩
      obtain ⟨z', hz⟩ := g.total (x+1) (by omega)
      have hz' := cl (x+1) z' hz (by omega) (by omega)
      have nz := (g.bounds hz).2.2
      by_cases c1 : z' < x
      · exact (g.nc (g.symm hz) hR c1 (by omega) (by omega)).elim
      by_cases c2 : y < z'
      · exact (g.nc hR hz (by omega) (by omega) c2).elim
      by_cases c3 : z' = x
      · subst c3; exact ⟨z', hx, by omega, g.symm hz⟩
      by_cases c4 : z' = y
      · subst c4; exact ih (x+1) z' (by omega) (by omega) hy hz (by omega)
      · exact ih (x+1) z' (by omega) (by omega) (by omega) hz (by omega)
  obtain ⟨y, hy⟩ := g.total lo (by omega)
  have h := cl lo y hy (Nat.le_refl _) ne
  have := (g.bounds hy).2.2
  exact key (y - lo) lo y (Nat.le_refl _) (by omega) h.2 hy (Nat.le_refl _)

/-- The letters at two adjacent positions of one block are equal. -/
theorem adjacent_letters {w : List α} {R : Nat → Nat → Prop} (g : Cover w R)
    {lo hi : Nat} (cl : ClosedIn R lo hi) (ne : lo < hi) (le : hi ≤ w.length) :
    ∃ x, lo ≤ x ∧ x + 1 < hi ∧ w[x]? = w[x+1]? := by
  obtain ⟨x, a, b, h⟩ := adjacent_in_closed g cl ne le
  exact ⟨x, a, b, g.mono h⟩

/-- Inside a closed interval, the complement of closed subintervals is closed:
if every position of [lo, hi) outside [a, b) lies in a closed interval given by
`C`, then [a, b) is closed. -/
theorem closed_rest {R : Nat → Nat → Prop} (symm : ∀ {x y}, R x y → R y x)
    {lo hi a b : Nat} (cl : ClosedIn R lo hi)
    (C : Nat → Nat → Prop) (hC : ∀ c d, C c d → ClosedIn R c d)
    (cov : ∀ z, lo ≤ z → z < hi → (a ≤ z ∧ z < b) ∨ ∃ c d, C c d ∧ c ≤ z ∧ z < d ∧
      (d ≤ a ∨ b ≤ c))
    (sub : lo ≤ a ∧ b ≤ hi) : ClosedIn R a b := by
  intro x y hxy hx1 hx2
  have hy := cl x y hxy (by omega) (by omega)
  rcases cov y hy.1 hy.2 with h | ⟨c, d, hcd, h1, h2, h3⟩
  · exact h
  · have := hC c d hcd y x (symm hxy) h1 h2
    omega

end SameGame.Chain

module

public import SameGame.Plane


@[expose] public section

/-!
# Chain bound, part 2: closed intervals of a cover

19 December 2026. Mathlib-free, on `SameGame.Plane`.
`Cover w R` is the certified package's form of a valid partition:
`R` joins two positions exactly when they lie in the same block.

* `ClosedIn R lo hi` : the interval [lo, hi) is a union of blocks.
* `closed_span`      : (F1) the span of a block, from its first to its last
  element, is closed.
* `no_cut_inside`    : a cut point that no block crosses is not strictly
  inside the span of a block.
-/
namespace SameGame.Chain

variable {α : Type}

/-- The interval [lo, hi) is a union of blocks of `R`. -/
def ClosedIn (R : Nat → Nat → Prop) (lo hi : Nat) : Prop :=
  ∀ x y, R x y → lo ≤ x → x < hi → lo ≤ y ∧ y < hi

/-- (F1) If `i < j` lie in one block and no element of that block lies
outside [i, j], then [i, j] is closed. -/
theorem closed_span {w : List α} {R : Nat → Nat → Prop} (g : Cover w R)
    {i j : Nat} (hij : R i j) (lt : i < j)
    (first : ∀ y, R i y → i < y) (last : ∀ y, R j y → y < j) :
    ClosedIn R i (j+1) := by
  intro x y hxy hx1 hx2
  by_cases e1 : x = i
  · subst e1
    by_cases e : y = j
    · omega
    · have := first y hxy
      have := last y (g.block (g.symm hij) hxy (fun h => e h.symm))
      omega
  by_cases e2 : x = j
  · subst e2
    by_cases e : y = i
    · omega
    · have := last y hxy
      have := first y (g.block hij hxy (fun h => e h.symm))
      omega
  have ne := (g.bounds hxy).2.2
  refine ⟨?_, ?_⟩
  · apply Classical.byContradiction
    intro h
    exact g.nc (g.symm hxy) hij (by omega) (by omega) (by omega)
  · apply Classical.byContradiction
    intro h
    exact g.nc hij hxy (by omega) (by omega) (by omega)

/-- A cut point `c` is uncrossed if no block has elements on both sides. -/
def Uncrossed (R : Nat → Nat → Prop) (c : Nat) : Prop :=
  ∀ x y, R x y → x < c → y < c

/-- An uncrossed cut point is not strictly inside the span of a block. -/
theorem no_cut_inside {R : Nat → Nat → Prop} {i j c : Nat}
    (hij : R i j) (hc : Uncrossed R c) (h1 : i < c) : j < c :=
  hc i j hij h1

end SameGame.Chain

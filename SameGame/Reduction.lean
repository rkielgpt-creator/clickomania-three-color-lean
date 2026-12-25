module

public import SameGame.PathWords
public import SameGame.Count
public import SameGame.Sizes
public import SameGame.Recurrence
public import SameGame.Rows
public import SameGame.Exceptions
public import SameGame.Descent

@[expose] public section

namespace SameGame

open Arithmetic

/-- Distinct words under maximal-run play, including the empty word. -/
noncomputable def W (s : ℕ) : ℕ → ℕ := count (Win (α := Fin s))

/-- Words which win after taking at least one positive power. -/
noncomputable def T (s : ℕ) : ℕ → ℕ := count (eventual (Win (α := Fin s)))

theorem section_limit (s : ℕ) : Pointwise (W s) (T s) :=
  (win_laws (Fin s)).pointwise

theorem growth (s n : ℕ) : W s n ≤ s^n ∧ T s n ≤ s^n := by
  constructor
  · simpa only [W,Fintype.card_fin] using count_le (Win (α := Fin s)) n
  · simpa only [T,Fintype.card_fin] using count_le (eventual (Win (α := Fin s))) n

/-- An integer formulation of Theorem 4. -/
def Delayed : Prop :=
  ∃ C : ℕ, ∀ m : ℕ, 2 ≤ m → ∃ w : List (Fin 3),
    w.length ≤ C * m^2 * (Nat.log 2 m + 1)^2 ∧
    eventual Win w ∧ ∀ j : ℕ, 0 < j → j ≤ 2^(m^3) → ¬ Win (power w j)

/-- Map the three letters into any larger alphabet. Reflection of winning
uses an explicit left inverse, so extra colors introduce no new plays. -/
theorem transfer {s : ℕ} (hs : 3 ≤ s) (w : List (Fin 3)) :
    ∃ v : List (Fin s), v.length = w.length ∧
      ∀ k, Win (power v k) ↔ Win (power w k) := by
  let f : Fin 3 → Fin s := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hs⟩
  let g : Fin s → Fin 3 := fun i => ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  have hleft : ∀ x, g (f x) = x := fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact ⟨w.map f, List.length_map f, win_power_relabel hleft w⟩

theorem delayed_excludes_uniform (delay : Delayed) {s : ℕ} (hs : 3 ≤ s) :
    ¬ Uniform (W s) (T s) := by
  rintro ⟨K, _, good⟩
  obtain ⟨C, fam⟩ := delay
  obtain ⟨N, hn⟩ := choose_scale s K C
  obtain ⟨p, hp, prime, agree⟩ := good N
  obtain ⟨m, hm, hmp, sizes⟩ := hn p hp
  obtain ⟨w, width, ⟨d, hd, yes⟩, no⟩ := fam m hm
  obtain ⟨v, len, equiv⟩ := transfer hs w
  have pos : 0 < v.length := by
    rw [len]
    by_contra! hz
    have he : (power w p).length = 0 := by rw [length_power, Nat.eq_zero_of_le_zero hz, Nat.mul_zero]
    exact no p prime.pos hmp (by rw [List.length_eq_zero_iff.mp he]; exact .nil)
  obtain ⟨small, few⟩ := sizes v.length (len.le.trans width)
  apply (win_laws (Fin s)).obstruction prime v
    ⟨d, hd, (equiv d).mpr yes⟩ (fun win => no p prime.pos hmp ((equiv p).mp win))
    (by simpa only [Fintype.card_fin] using few)
  exact agree v.length pos small

end SameGame

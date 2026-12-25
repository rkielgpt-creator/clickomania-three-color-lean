module

public import Std

@[expose] public section

/-! Basic word operations used by the prime-section argument. -/
namespace SameGame

def power {α : Type} (w : List α) : Nat → List α
  | 0 => []
  | n + 1 => w ++ power w n

@[simp] theorem length_power {α : Type} (w : List α) (n : Nat) :
    (power w n).length = n * w.length := by
  induction n with
  | zero => simp [power]
  | succ n ih => simp [power, ih, Nat.succ_mul, Nat.add_comm]

structure Laws {α : Type} (P : List α → Prop) : Prop where
  nil : P []
  append : ∀ {x y}, P x → P y → P (x ++ y)
  rot : ∀ {x y}, P (x ++ y) → P (y ++ x)
  double : ∀ {a x}, P (a :: x) → P (a :: a :: x)

end SameGame

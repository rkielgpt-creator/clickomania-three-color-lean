module

public import SameGame.Game

@[expose] public section

/-! Certificates represented by undirected chords. Each connected component
is a clique of size two or three. Triangulation is unnecessary. -/

namespace SameGame

structure Cover {α : Type} (w : List α) (R : Nat → Nat → Prop) : Prop where
  bounds : ∀ {x y}, R x y → x < w.length ∧ y < w.length ∧ x ≠ y
  symm : ∀ {x y}, R x y → R y x
  nc : ∀ {i j k l}, R i k → R j l → i < j → j < k → k < l → False
  total : ∀ i, i < w.length → ∃ j, R i j
  mono : ∀ {i j}, R i j → w[i]? = w[j]?
  block : ∀ {i j k}, R i j → R j k → i ≠ k → R i k

end SameGame

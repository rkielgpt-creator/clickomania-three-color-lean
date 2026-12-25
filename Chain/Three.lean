module

public import Chain.Final
public import Clickomania.Three


@[expose] public section

/-!
# Three colours with a constant chain bound

19 December 2026. Puts `chain_bound` into `Clickomania.three_colour_chain`
from the reduction. For a grammar in the normal form whose groups have length at most `L`,
the ternary word built with the constant `K = 4 * L + 6` wins exactly when the
grammar accepts the input.
-/
namespace SameGame.Chain
open List

variable {T N : Type} [DecidableEq N]

theorem three_colour_const {G : Grammar T N} (hNF : G.NormalForm) (L : Nat)
    (hL : ∀ a i, (group G i a).length ≤ L) (x : List T) :
    Win (Clickomania.ternary G x (4 * L + 6)) ↔ Clickomania.Accepts G x :=
  Clickomania.three_colour_chain hNF (chain_bound hNF L hL) x

end SameGame.Chain

#print axioms SameGame.Chain.three_colour_const

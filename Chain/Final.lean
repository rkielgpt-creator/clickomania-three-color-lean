module

public import SameGame.Slices
public import Chain.Main
public import Chain.Tokens3


@[expose] public section

/-!
# Chain bound, part 15: the theorem

19 December 2026. Needs the Mathlib part of the package only for
`Cover.win` (`SameGame/Slices.lean`).

`chain_bound` : for a grammar in the normal form whose groups have length at most `L`,
at most `4 * L + 6` nonempty winners are adjacent in any infix of any `word G x`.
`chain_bound_Λ` : the same with the constant `Λ` of `Chain/Defs.lean`
(`Λ ≥ 2 + the length of every group`): `ChainBound G (4 * Λ + 6)`.

`chainBoundStatement` : `ChainBoundStatement G L` of `Chain/Defs.lean`.

The constant is weaker than the hand proof's `M + 6 μ + 5` (Section 5): the Lean
count of cut points with the same number of fired letters to the left uses their
spacing inside one group instead of the number of closed intervals.
-/
namespace SameGame.Chain
open List

variable {T N : Type}

theorem ChainBound.mono {G : Grammar T N} {K K' : Nat} (h : ChainBound G K) (le : K ≤ K') :
    ChainBound G K' := fun x ps hp hin => Nat.le_trans (h x ps hp hin) le

/-- **Chain bound.** -/
theorem chain_bound {G : Grammar T N} (hNF : G.NormalForm) (L : Nat)
    (hL : ∀ a i, (group G i a).length ≤ L) : ChainBound G (4 * L + 6) :=
  chain_bound_core G (tokenNoThree hNF) (ruleWordsReduced hNF) (fun _ _ c => c.win) L hL

theorem chain_bound_Λ {G : Grammar T N} (hNF : G.NormalForm) (Λ : Nat)
    (hΛ : ∀ a i, (group G i a).length + 2 ≤ Λ) : ChainBound G (4 * Λ + 6) :=
  chain_bound hNF Λ (fun a i => by have := hΛ a i; omega)

/-- `ChainBoundStatement` of `Chain/Defs.lean`. -/
theorem chainBoundStatement (G : Grammar T N) (L : Nat) : ChainBoundStatement G L :=
  fun hNF hL => chain_bound hNF L hL

/-- The three statements of `Chain/Defs.lean` used by the chain bound. -/
theorem hypotheses_hold {G : Grammar T N} (hNF : G.NormalForm) :
    SwitchInfix N ∧ TokenNoThree G ∧ RuleWordsReduced G :=
  ⟨switchInfix N, tokenNoThree hNF, ruleWordsReduced hNF⟩

end SameGame.Chain

#print axioms SameGame.Chain.chain_bound
#print axioms SameGame.Chain.chain_bound_Λ
#print axioms SameGame.Chain.hypotheses_hold
#print axioms SameGame.Chain.chainBoundStatement

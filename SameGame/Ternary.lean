module

public import SameGame.CodeContacts
public import SameGame.Contraction
public import SameGame.Fan
public import SameGame.Certificate

@[expose] public section

/-! The ternary substitution theorem, with the explicit substitution of the
paper. It suffices to bound chains in linear powers themselves, since the
fan argument works with the prescribed cut. -/
namespace SameGame
open List

def BoundedPieces {α : Type} (w : List α) (K : ℕ) : Prop :=
  ∀ ps : List (List α), (∀ z ∈ ps, 0 < z.length ∧ Win z) →
    ps.flatten <:+: w → ps.length ≤ K

theorem reflection {a K : ℕ} (w : List (Fin a))
    (b : BoundedPieces w K) (h : Win (w.flatMap (Code.word K))) : Win w := by
  obtain ⟨R, g⟩ := h.cover
  have hd := Contraction.degree g
    (fun _ hx _ hi _ hj => Code.no_inside g hx hi hj)
    (fun _ _ hx hy hne _ _ _ _ hi hj hi' hj' h₁ h₂ =>
      Code.contacts g hx hy (by
        rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy] at hne
        exact fun he => hne (congrArg some he)) hi hj hi' hj' h₁ h₂)
  rcases Fan.win_or_chain w K (Contraction.coded_plane g) hd with hw | ⟨ps,hk,hp,sub⟩
  · exact hw
  exact (Nat.not_le_of_lt hk (b ps hp sub)).elim

/-- Full equivalence at every exponent satisfying the chain bound. -/
theorem ternary_iff {a K : ℕ} (w : List (Fin a)) (n : ℕ)
    (b : BoundedPieces (power w n) K) :
    Win (power (w.flatMap (Code.word K)) n) ↔ Win (power w n) := by
  refine ⟨fun hw => ?_, Code.lift_power K w n⟩
  rw [power_flatMap] at hw
  exact reflection _ b hw

/-- The lower and upper implications of Lemma 11. -/
theorem ternary_delay {a K Q : ℕ} (w : List (Fin a))
    (pieces : ∀ j, 0 < j → j ≤ Q → BoundedPieces (power w j) K)
    (fails : ∀ j, 0 < j → j ≤ Q → ¬ Win (power w j)) :
    (∀ j, 0 < j → j ≤ Q → ¬ Win (power (w.flatMap (Code.word K)) j)) ∧
    (∀ j, Win (power w j) → Win (power (w.flatMap (Code.word K)) j)) := by
  refine ⟨?_, Code.lift_power K w⟩
  intro j hj hq win
  exact fails j hj hq ((ternary_iff w j (pieces j hj hq)).mp win)

end SameGame

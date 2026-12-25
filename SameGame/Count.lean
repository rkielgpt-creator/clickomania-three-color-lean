module

public import SameGame.Orbit
public import SameGame.Powers

@[expose] public section

/-!
# Pointwise congruences and obstruction at a short word

The comparison count includes every word with at least one winning power.
At fixed length, cofiniteness makes it agree with the number whose `p`-th power
wins for every sufficiently large prime. At a length depending on the prime,
one delayed word gives strict inequality, and small cardinalities then rule
out congruence.
-/

namespace SameGame

variable {α : Type} [Fintype α] {P : List α → Prop}

/-- Some positive power of the word is accepted. -/
def eventual (P : List α → Prop) (w : List α) : Prop :=
  ∃ d : ℕ, 0 < d ∧ P (power w d)

theorem count_le (P : List α → Prop) (n : ℕ) :
    count P n ≤ Fintype.card α ^ n := by
  let S := {w : Fin n → α // P (List.ofFn w)}
  have h := Nat.card_le_card_of_injective (fun v : S => v.val) Subtype.val_injective
  simpa only [S, count, Nat.card_eq_fintype_card (α := Fin n → α),
    Fintype.card_fun, Fintype.card_fin] using h

/-- One word in the set difference witnesses strict inequality. -/
theorem count_lt {Q : List α → Prop} (h : ∀ w, P w → Q w)
    {w : List α} (hP : ¬P w) (hQ : Q w) : count P w.length < count Q w.length := by
  classical
  let S := {v : Fin w.length → α // P (List.ofFn v)}
  let T := {v : Fin w.length → α // Q (List.ofFn v)}
  let f : S → T := fun v => ⟨v.val, h _ v.property⟩
  have hinj : Function.Injective f :=
    fun _ _ hxy => Subtype.ext (congrArg (fun v : T => v.val) hxy)
  have hn : ¬ Function.Surjective f := by
    intro hf
    obtain ⟨v,hv⟩ := hf ⟨w.get, by simpa using hQ⟩
    have eq : v.val = w.get := congrArg Subtype.val hv
    exact hP (by simpa [eq] using v.property)
  unfold count
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective f hinj hn

/-- The threshold may depend on the fixed length `n`. -/
theorem Laws.pointwise (h : Laws P) :
    ∀ n : ℕ, 0 < n → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Nat.Prime p →
      count P (p*n) ≡ count (eventual P) n [MOD p] := by
  classical
  intro n _
  have hfinal (v : Fin n → α) :
      ∃ N : ℕ, ∀ p ≥ N, eventual P (List.ofFn v) → P (power (List.ofFn v) p) := by
    by_cases hex : eventual P (List.ofFn v)
    · obtain ⟨d, hd, hw⟩ := hex
      exact ⟨_, fun k hk _ => h.cofinite_from _ d hd hw k hk⟩
    · exact ⟨0, fun _ _ hh => (hex hh).elim⟩
  choose N hN using hfinal
  obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
  refine ⟨M, fun p hp hprime => ?_⟩
  rw [show count (eventual P) n = count (fun w => P (power w p)) n by
    apply Nat.card_congr
    apply (Equiv.refl _).subtypeEquiv
    intro w
    exact ⟨hN w p ((hM (Set.mem_range_self w)).trans hp), fun hw => ⟨p, hprime.pos, hw⟩⟩]
  exact h.orbit hprime n

/-- A delayed word at a sufficiently short length prevents the congruence. -/
theorem Laws.obstruction (h : Laws P) {p : ℕ} (hp : Nat.Prime p)
    (w : List α) (hwin : eventual P w) (hlose : ¬ P (power w p))
    (hlt : Fintype.card α ^ w.length < p) :
    ¬ count P (p*w.length) ≡ count (eventual P) w.length [MOD p] := by
  intro heq
  have heq' := (h.orbit hp w.length).symm.trans heq
  have hstrict := count_lt (Q := eventual P) (P := fun v => P (power v p))
    (fun _ hv => ⟨p, hp.pos, hv⟩) hlose hwin
  have hupper := lt_of_le_of_lt (count_le (eventual P) w.length) hlt
  exact hstrict.ne (heq'.eq_of_lt_of_lt (lt_trans hstrict hupper) hupper)

end SameGame

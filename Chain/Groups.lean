module

public import Chain.Group
public import Chain.Core


@[expose] public section

/-!
# Chain bound, part 9: a row of full groups, and the bound on an explicit layout

19 December 2026. Mathlib-free.

`GroupsOK Q Λg lo gs hi` : the full groups `gs` follow one another from `lo`
to `hi` inside `I`; each has length at most `Λg`; the rule word of every gadget
satisfies `Q`.
`layout_bound` : the chain bound for a cover of `I` with such a layout.
-/
namespace SameGame.Chain
open List

variable {α : Type}

def GroupsOK (I : List α) (R : Nat → Nat → Prop) (Q : List α → Prop) (Λg : Nat) :
    Nat → List (List (Nat × Nat) × Nat × α) → Nat → Prop
  | lo, [], hi => lo = hi
  | lo, (gl, f, ec) :: r, hi =>
      GroupOK I R ec lo gl f ∧ (∀ p ∈ gl, Q ((I.drop (p.1 + 2)).take p.2)) ∧
      f + 1 - lo ≤ Λg ∧ GroupsOK I R Q Λg (f + 1) r hi

theorem groups_result {I : List α} {R : Nat → Nat → Prop} (g : Cover I R)
    {Q : List α → Prop} {Λg : Nat} {lo hi : Nat} {gs : List (List (Nat × Nat) × Nat × α)}
    (h : GroupsOK I R Q Λg lo gs hi) :
    ∃ L : Ivs, Lay (2 * Λg) Λg lo L hi ∧ (∀ p ∈ L, Q ((I.drop p.1).take p.2)) ∧
      ∀ z, lo ≤ z → z < hi → Fired L z ∨ ∃ c d, ClosedIn R c d ∧ c ≤ z ∧ z < d ∧
        lo ≤ c ∧ d ≤ hi ∧ ∀ p ∈ L, d ≤ p.1 ∨ p.1 + p.2 ≤ c := by
  induction gs generalizing lo with
  | nil =>
    have e : lo = hi := h
    exact ⟨[], ⟨by omega, by omega⟩, by simp, fun z z1 z2 => by omega⟩
  | cons a r ih =>
    obtain ⟨gl, f, ec⟩ := a
    obtain ⟨ok, hq, hlen, hr⟩ := h
    obtain ⟨L', lay', q', cov'⟩ := ih hr
    obtain ⟨o, m, hp, cov⟩ := group_result g ok
    have bp := gchain_mem ok.chain (o, m) hp
    have mp := ok.mpos (o, m) hp
    simp only at bp mp
    have hle := lay_le lay'
    refine ⟨(o + 2, m) :: L', ⟨by omega, by omega, mp, lay_weaken lay' (by omega) (by omega)⟩, ?_, ?_⟩
    · intro p hp'
      rcases mem_cons.mp hp' with e | e
      · subst e; exact hq (o, m) hp
      · exact q' p e
    · intro z z1 z2
      by_cases zf : z ≤ f
      · rcases cov z z1 zf with y | ⟨c, d, cl, c1, c2, c3, c4, c5⟩
        · exact .inl ⟨(o + 2, m), by simp, by simp; omega, by simp; omega⟩
        · refine .inr ⟨c, d, cl, c1, c2, c3, by omega, ?_⟩
          intro p hp'
          rcases mem_cons.mp hp' with e | e
          · subst e; simp only; omega
          · have := (lay_mem lay' p e).1; omega
      · rcases cov' z (by omega) z2 with ⟨p, hp', y⟩ | ⟨c, d, cl, c1, c2, c3, c4, c5⟩
        · exact .inl ⟨p, by simp [hp'], y⟩
        · refine .inr ⟨c, d, cl, c1, c2, by omega, c4, ?_⟩
          intro p hp'
          rcases mem_cons.mp hp' with e | e
          · subst e; simp only; omega
          · exact c5 p e

/-- The chain bound on an explicit layout. -/
theorem layout_bound {I : List α} {R : Nat → Nat → Prop} (g : Cover I R)
    {Q : List α → Prop} {Λg hE tS : Nat} {gs : List (List (Nat × Nat) × Nat × α)}
    (h : GroupsOK I R Q Λg hE gs tS) (tSle : tS ≤ I.length)
    (no3 : ∀ L : Ivs, (∀ p ∈ L, Q ((I.drop p.1).take p.2)) →
      ∀ s F₁ F₂ F₃ t : List α, tokens I L = s ++ F₁ ++ F₂ ++ F₃ ++ t →
      F₁ ≠ [] → F₂ ≠ [] → F₃ ≠ [] →
      (∃ S, Cover F₁ S) → (∃ S, Cover F₂ S) → (∃ S, Cover F₃ S) → False)
    (cuts : List Nat) (mem : ∀ c ∈ cuts, c ≤ I.length)
    (sp : cuts.Pairwise (fun a b => a + 2 ≤ b))
    (unc : ∀ c ∈ cuts, ∀ x y, R x y → (x < c ↔ y < c)) :
    2 * cuts.length ≤ (hE + 2) + (I.length - tS + 2) + 6 * (Λg + 1) := by
  obtain ⟨L, lay, q, cov⟩ := groups_result g h
  have := core g L (2 * Λg) hE tS (lay_weaken lay (Nat.le_refl _) (by omega)) tSle
    (fun z z1 z2 => by
      rcases cov z z1 z2 with y | ⟨c, d, cl, c1, c2, _, _, c5⟩
      · exact .inl y
      · exact .inr ⟨c, d, cl, c1, c2, c5⟩)
    (no3 L q) cuts mem sp unc
  omega

end SameGame.Chain

module

public import SameGame.Certificate
public import Chain.Basic


@[expose] public section

/-!
# Chain bound, part 10: the union cover of a chain

19 December 2026. Mathlib-free.

`chain_cover` : a concatenation of nonempty winners has a cover in which no
block crosses a cut point; the cut points are pairwise at distance at least two.
-/
namespace SameGame.Chain
open List

variable {α : Type}

theorem Cover.glue {u v : List α} {R₁ R₂ : Nat → Nat → Prop}
    (g₁ : Cover u R₁) (g₂ : Cover v R₂) :
    Cover (u ++ v) (fun x y => (x < u.length ∧ y < u.length ∧ R₁ x y) ∨
      (u.length ≤ x ∧ u.length ≤ y ∧ R₂ (x - u.length) (y - u.length))) := by
  constructor
  · intro x y h
    rcases h with ⟨a, b, h⟩ | ⟨a, b, h⟩
    · have := g₁.bounds h; simp only [length_append]; omega
    · have := g₂.bounds h; simp only [length_append]; omega
  · intro x y h
    rcases h with ⟨a, b, h⟩ | ⟨a, b, h⟩
    · exact .inl ⟨b, a, g₁.symm h⟩
    · exact .inr ⟨b, a, g₂.symm h⟩
  · intro i j k l h1 h2 a b c
    rcases h1 with ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ <;> rcases h2 with ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩
    · exact g₁.nc h1 h2 a b c
    · omega
    · omega
    · exact g₂.nc h1 h2 (by omega) (by omega) (by omega)
  · intro i hi
    simp only [length_append] at hi
    by_cases e : i < u.length
    · obtain ⟨j, hj⟩ := g₁.total i e
      exact ⟨j, .inl ⟨e, (g₁.bounds hj).2.1, hj⟩⟩
    · obtain ⟨j, hj⟩ := g₂.total (i - u.length) (by omega)
      exact ⟨j + u.length, .inr ⟨by omega, by omega, by rw [Nat.add_sub_cancel]; exact hj⟩⟩
  · intro i j h
    rcases h with ⟨a, b, h⟩ | ⟨a, b, h⟩
    · rw [getElem?_append_left a, getElem?_append_left b]; exact g₁.mono h
    · rw [getElem?_append_right a, getElem?_append_right b]; exact g₂.mono h
  · intro i j k h1 h2 ne
    rcases h1 with ⟨a1, b1, h1⟩ | ⟨a1, b1, h1⟩ <;> rcases h2 with ⟨a2, b2, h2⟩ | ⟨a2, b2, h2⟩
    · exact .inl ⟨a1, b2, g₁.block h1 h2 ne⟩
    · omega
    · omega
    · exact .inr ⟨a1, b2, g₂.block h1 h2 (by omega)⟩

/-- The cut points of a concatenation. -/
def cutsOf : List (List α) → List Nat
  | [] => [0]
  | z :: ps => 0 :: (cutsOf ps).map (· + z.length)

theorem cutsOf_length (ps : List (List α)) : (cutsOf ps).length = ps.length + 1 := by
  induction ps with
  | nil => rfl
  | cons z ps ih => simp [cutsOf, ih]

theorem chain_cover (ps : List (List α)) (hp : ∀ z ∈ ps, 0 < z.length ∧ Win z) :
    ∃ R, Cover ps.flatten R ∧
      (∀ c ∈ cutsOf ps, c ≤ ps.flatten.length ∧ ∀ x y, R x y → (x < c ↔ y < c)) ∧
      (cutsOf ps).Pairwise (fun a b => a + 2 ≤ b) := by
  induction ps with
  | nil =>
    refine ⟨fun _ _ => False, ?_, ?_, ?_⟩
    · constructor <;> simp
    · intro c hc; simp [cutsOf] at hc; subst hc; simp
    · simp [cutsOf]
  | cons z ps ih =>
    obtain ⟨R₂, g₂, cu, sp⟩ := ih (fun y hy => hp y (by simp [hy]))
    have hz := hp z (by simp)
    obtain ⟨R₁, g₁⟩ := hz.2.cover
    have h2 : 2 ≤ z.length :=
      Win.two_le hz.2 (by intro e; rw [e] at hz; exact absurd hz.1 (by simp))
    refine ⟨_, by simpa using Cover.glue g₁ g₂, ?_, ?_⟩
    · intro c hc
      simp only [cutsOf, mem_cons, mem_map] at hc
      rcases hc with e | ⟨c', hc', e⟩
      · subst e
        exact ⟨Nat.zero_le _, fun x y _ => by omega⟩
      · subst e
        have := cu c' hc'
        refine ⟨by simp only [flatten_cons, length_append]; omega, ?_⟩
        intro x y h
        rcases h with ⟨a, b, _⟩ | ⟨a, b, h⟩
        · omega
        · have := this.2 _ _ h; omega
    · simp only [cutsOf, pairwise_cons, mem_map]
      refine ⟨?_, ?_⟩
      · rintro b ⟨c', _, rfl⟩; omega
      · rw [pairwise_map]
        exact sp.imp (fun h => by omega)

end SameGame.Chain

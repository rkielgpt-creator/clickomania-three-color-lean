module

public import Chain.Basic


@[expose] public section

/-!
# Chain bound, part 5: the count (Section 5 of the paper, abstract form)

19 December 2026. Mathlib-free.

`cuts` is the list of cut points of a chain (distance at least two between
consecutive ones). `hE` is the end of the head part H, `tS` the start of the
tail part T. A cut point `c` is a middle cut point if `hE < c < tS`.
`φ c` is the number of fired-rule letters to the left of `c`.

* `spaced_count` : (C) cut points in an interval of length L number at most L/2 + 1.
* `three_values` : if no four elements have pairwise different `φ`, at most three values occur.
* `count`        : the final sum.
-/
namespace SameGame.Chain
open List

/-- (C) Points with pairwise distance at least two inside [lo, hi]. -/
theorem spaced_count (l : List Nat) (lo hi : Nat)
    (mem : ∀ x ∈ l, lo ≤ x ∧ x ≤ hi) (sp : l.Pairwise (fun a b => a + 2 ≤ b)) :
    2 * l.length ≤ hi - lo + 2 := by
  induction l generalizing lo with
  | nil => simp
  | cons a l ih =>
    have ha := mem a (by simp)
    rw [pairwise_cons] at sp
    have h := ih (a+2) (fun x hx => ⟨sp.1 x hx, (mem x (by simp [hx])).2⟩) sp.2
    cases l with
    | nil => simp
    | cons b l =>
      have hb := (mem b (by simp)).2
      have := sp.1 b (by simp)
      simp only [length_cons] at h ⊢
      omega

theorem filter_split {β : Type} (l : List β) (p : β → Bool) :
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [filter_cons, h] <;> omega

theorem filter_three {β : Type} (l : List β) (q1 q2 q3 : β → Bool)
    (h : ∀ x ∈ l, q1 x = true ∨ q2 x = true ∨ q3 x = true) :
    l.length ≤ (l.filter q1).length + (l.filter q2).length + (l.filter q3).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih (fun x hx => h x (by simp [hx]))
    have ha := h a (by simp)
    cases h1 : q1 a <;> cases h2 : q2 a <;> cases h3 : q3 a <;>
      simp [filter_cons, h1, h2, h3] at ha ⊢ <;> omega

/-- If no four elements have pairwise different values, at most three values occur. -/
theorem three_values {β : Type} (l : List β) (φ : β → Nat)
    (no4 : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, ∀ d ∈ l,
      φ a ≠ φ b → φ a ≠ φ c → φ a ≠ φ d → φ b ≠ φ c → φ b ≠ φ d → φ c ≠ φ d → False) :
    ∃ v1 v2 v3, ∀ x ∈ l, φ x = v1 ∨ φ x = v2 ∨ φ x = v3 := by
  cases l with
  | nil => exact ⟨0, 0, 0, by simp⟩
  | cons a l =>
    by_cases h1 : ∃ b ∈ a :: l, φ b ≠ φ a
    · obtain ⟨b, hb, nb⟩ := h1
      by_cases h2 : ∃ c ∈ a :: l, φ c ≠ φ a ∧ φ c ≠ φ b
      · obtain ⟨c, hc, nc1, nc2⟩ := h2
        refine ⟨φ a, φ b, φ c, fun x hx => ?_⟩
        apply Classical.byContradiction
        intro hn
        have n1 : φ x ≠ φ a := fun e => hn (.inl e)
        have n2 : φ x ≠ φ b := fun e => hn (.inr (.inl e))
        have n3 : φ x ≠ φ c := fun e => hn (.inr (.inr e))
        exact no4 a (by simp) b hb c hc x hx (fun e => nb e.symm) (fun e => nc1 e.symm)
          (fun e => n1 e.symm) (fun e => nc2 e.symm) (fun e => n2 e.symm) (fun e => n3 e.symm)
      · refine ⟨φ a, φ b, φ a, fun x hx => ?_⟩
        apply Classical.byContradiction
        intro hn
        exact h2 ⟨x, hx, fun e => hn (.inl e), fun e => hn (.inr (.inl e))⟩
    · refine ⟨φ a, φ a, φ a, fun x hx => ?_⟩
      apply Classical.byContradiction
      intro hn
      exact h1 ⟨x, hx, fun e => hn (.inl e)⟩

/-- The final count. `s`, `t` are the ends of the chain region. -/
theorem count (cuts : List Nat) (s hE tS t B : Nat) (φ : Nat → Nat)
    (mem : ∀ c ∈ cuts, s ≤ c ∧ c ≤ t)
    (sp : cuts.Pairwise (fun a b => a + 2 ≤ b))
    (no4 : ∀ a ∈ cuts, ∀ b ∈ cuts, ∀ c ∈ cuts, ∀ d ∈ cuts,
      hE < a → a < tS → hE < b → b < tS → hE < c → c < tS → hE < d → d < tS →
      φ a ≠ φ b → φ a ≠ φ c → φ a ≠ φ d → φ b ≠ φ c → φ b ≠ φ d → φ c ≠ φ d → False)
    (cls : ∀ v, (cuts.filter (fun c => decide (hE < c ∧ c < tS ∧ φ c = v))).length ≤ B) :
    2 * cuts.length ≤ (hE - s + 2) + (t - tS + 2) + 6 * B := by
  let head : Nat → Bool := fun c => decide (c ≤ hE)
  let tail : Nat → Bool := fun c => decide (tS ≤ c)
  have e1 := filter_split cuts head
  have e2 := filter_split (cuts.filter (fun x => !head x)) tail
  -- head part
  have c1 : 2 * (cuts.filter head).length ≤ hE - s + 2 :=
    spaced_count _ s hE (fun x hx => by
      have h := mem_filter.mp hx
      have := (mem x h.1).1
      have := of_decide_eq_true h.2
      omega) (sp.sublist filter_sublist)
  -- tail part
  have c2 : 2 * ((cuts.filter (fun x => !head x)).filter tail).length ≤ t - tS + 2 :=
    spaced_count _ tS t (fun x hx => by
      have h := mem_filter.mp hx
      have h' := mem_filter.mp h.1
      have := (mem x h'.1).2
      have := of_decide_eq_true h.2
      omega) ((sp.sublist filter_sublist).sublist filter_sublist)
  -- middle part
  let mid := (cuts.filter (fun x => !head x)).filter (fun x => !tail x)
  have midmem : ∀ x ∈ mid, x ∈ cuts ∧ hE < x ∧ x < tS := by
    intro x hx
    have h := mem_filter.mp hx
    have h' := mem_filter.mp h.1
    have a : ¬ x ≤ hE := by
      intro e; have := h'.2; simp [head, e] at this
    have b : ¬ tS ≤ x := by
      intro e; have := h.2; simp [tail, e] at this
    exact ⟨h'.1, by omega, by omega⟩
  obtain ⟨v1, v2, v3, hv⟩ := three_values mid φ (by
    intro a ha b hb c hc d hd
    have A := midmem a ha; have Bb := midmem b hb
    have C := midmem c hc; have D := midmem d hd
    exact no4 a A.1 b Bb.1 c C.1 d D.1 A.2.1 A.2.2 Bb.2.1 Bb.2.2 C.2.1 C.2.2 D.2.1 D.2.2)
  have c3 := filter_three mid (fun c => decide (φ c = v1)) (fun c => decide (φ c = v2))
    (fun c => decide (φ c = v3)) (fun x hx => by simpa using hv x hx)
  have cl : ∀ v, (mid.filter (fun c => decide (φ c = v))).length ≤ B := by
    intro v
    refine Nat.le_trans ?_ (cls v)
    have hsub : mid.Sublist cuts := (filter_sublist).trans filter_sublist
    have h1 := ((filter_sublist (l := mid) (p := fun c => decide (φ c = v))).trans hsub).filter
      (fun c => decide (hE < c ∧ c < tS ∧ φ c = v))
    have h2 : (mid.filter (fun c => decide (φ c = v))).filter
        (fun c => decide (hE < c ∧ c < tS ∧ φ c = v)) = mid.filter (fun c => decide (φ c = v)) := by
      apply filter_eq_self.mpr
      intro x hx
      have h := mem_filter.mp hx
      have m := midmem x h.1
      have := of_decide_eq_true h.2
      simp [m.2.1, m.2.2, this]
    rw [h2] at h1
    exact h1.length_le
  have := cl v1; have := cl v2; have := cl v3
  have e2' : (cuts.filter (fun x => !head x)).length =
      ((cuts.filter (fun x => !head x)).filter tail).length + mid.length := e2
  omega

end SameGame.Chain

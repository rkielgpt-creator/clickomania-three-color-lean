module

public import Clickomania.Stack


@[expose] public section

/-!
# Renaming colours

Clearability is invariant under a renaming of the colours that is injective on the
letters of the word (`win_map_iff`). No Mathlib.
-/
namespace Clickomania
open List SameGame

variable {α β : Type}

theorem SR.map (f : α → β) {s w t : List α} (h : SR s w t) :
    SR (s.map f) (w.map f) (t.map f) := by
  induction h with
  | nil s => exact .nil _
  | opn c _ ih => exact .opn (f c) ih
  | mid c _ ih => exact .mid (f c) ih
  | cls c _ ih => exact .cls (f c) ih

theorem SR.unmap {f : α → β} (L : List α) (hf : ∀ c ∈ L, ∀ d ∈ L, f c = f d → c = d) :
    ∀ (w s : List α), (∀ c ∈ w, c ∈ L) → (∀ c ∈ s, c ∈ L) → ∀ t' : List β,
      SR (s.map f) (w.map f) t' → ∃ t, t' = t.map f ∧ SR s w t := by
  intro w
  induction w with
  | nil =>
    intro s _ _ t' h
    exact ⟨s, SR.nil_iff.mp h, .nil s⟩
  | cons c w ih =>
    intro s hw hs t' h
    have hc : c ∈ L := hw c mem_cons_self
    have hw' : ∀ d ∈ w, d ∈ L := fun d hd => hw d (mem_cons_of_mem _ hd)
    rw [map_cons] at h
    obtain ⟨r, h1, h2⟩ := SR.cons_iff.mp h
    rcases SR.single.mp h1 with e | ⟨e, r₀, e₀⟩ | e
    · subst e
      have hs' : ∀ d ∈ c :: s, d ∈ L := by
        intro d hd
        rcases mem_cons.mp hd with rfl | hd
        · exact hc
        · exact hs d hd
      obtain ⟨t, et, h'⟩ := ih (c :: s) hw' hs' t' (by simpa using h2)
      exact ⟨t, et, .opn c h'⟩
    · subst e
      cases s with
      | nil => simp at e₀
      | cons d s₁ =>
        simp only [map_cons, cons.injEq] at e₀
        have hd : d = c := hf d (hs d mem_cons_self) c hc e₀.1
        subst hd
        obtain ⟨t, et, h'⟩ := ih (d :: s₁) hw' hs t' (by simpa using h2)
        exact ⟨t, et, .mid d h'⟩
    · cases s with
      | nil => simp at e
      | cons d s₁ =>
        simp only [map_cons, cons.injEq] at e
        obtain ⟨e1, e2⟩ := e
        have hd : d = c := hf d (hs d mem_cons_self) c hc e1
        subst hd e2
        obtain ⟨t, et, h'⟩ := ih s₁ hw' (fun x hx => hs x (mem_cons_of_mem _ hx)) t' h2
        exact ⟨t, et, .cls d h'⟩

/-- Renaming the colours injectively does not change who wins. -/
theorem win_map_iff {f : α → β} {w : List α} (hf : ∀ c ∈ w, ∀ d ∈ w, f c = f d → c = d) :
    Win (w.map f) ↔ Win w := by
  simp only [win_iff_sr]
  constructor
  · intro h
    obtain ⟨t, et, h'⟩ := SR.unmap w hf w [] (fun _ h => h) (by simp) [] (by simpa using h)
    have : t = [] := by simpa using et.symm
    subst this
    exact h'
  · intro h
    simpa using h.map f

end Clickomania

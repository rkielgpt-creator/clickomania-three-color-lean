module

public import SameGame.Plane

@[expose] public section

/-! Every maximal-run win gives a chord certificate. Insert the deleted run
one pair or triple at a time, transporting prior edges by an order embedding. -/
namespace SameGame
namespace Chords

variable {α : Type} {R : Nat → Nat → Prop}

def old (l k i : Nat) := min l i + (i - (l+k))

def enlarged (l k : Nat) (R : Nat → Nat → Prop) (i j : Nat) : Prop :=
  ((i < l ∨ l+k ≤ i) ∧ (j < l ∨ l+k ≤ j) ∧ R (old l k i) (old l k j)) ∨
    (l ≤ i ∧ i < l+k ∧ l ≤ j ∧ j < l+k ∧ i ≠ j)

private theorem at_old (l r : List α) (a : α) (k i : Nat)
    (hi : i < l.length ∨ l.length+k ≤ i) :
    (l ++ List.replicate k a ++ r)[i]? = (l ++ r)[old l.length k i]? := by
  unfold old
  rcases hi with hi|hi
  · rw [List.append_assoc, List.getElem?_append_left hi, List.getElem?_append_left (by omega),
      show min l.length i + (i - (l.length+k)) = i by omega]
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by omega),
      List.length_append, List.length_replicate]
    congr 1
    omega

private theorem at_new (l r : List α) (a : α) (k i : Nat)
    (lo : l.length ≤ i) (hi : i < l.length+k) :
    (l ++ List.replicate k a ++ r)[i]? = some a := by
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right lo,
    List.getElem?_replicate, if_pos (by omega)]

private theorem add_small (l r : List α) (a : α) (k : Nat) (hk : 2 ≤ k) (hk' : k ≤ 3)
    (h : Cover (l ++ r) R) :
    Cover (l ++ List.replicate k a ++ r) (enlarged l.length k R) where
  bounds := by
    intro x y hxy
    simp only [List.length_append, List.length_replicate]
    rcases hxy with ⟨hx,hy,he⟩|he
    · have hh := h.bounds he
      simp only [List.length_append, old] at hh
      omega
    · omega
  symm := by
    intro x y he
    rcases he with ⟨hx,hy,he⟩|he
    · exact .inl ⟨hy,hx,h.symm he⟩
    · exact .inr (by omega)
  nc := by
    intro i j m n he hf a b c
    rcases he with ⟨hi,hm,he⟩|he <;> rcases hf with ⟨hj,hn,hf⟩|hf
    · exact h.nc he hf (by unfold old; omega) (by unfold old; omega) (by unfold old; omega)
    all_goals omega
  total := by
    intro i hi
    simp only [List.length_append, List.length_replicate] at hi
    by_cases hn : i < l.length ∨ l.length+k ≤ i
    · obtain ⟨j,hj⟩ := h.total (old l.length k i) (by rw [List.length_append]; unfold old; omega)
      by_cases hj' : j < l.length
      · exact ⟨j,.inl ⟨hn,.inl hj',by rw [show old l.length k j = j by unfold old; omega]; exact hj⟩⟩
      · exact ⟨j+k,.inl ⟨hn,.inr (by omega),
          by rw [show old l.length k (j+k) = j by unfold old; omega]; exact hj⟩⟩
    · by_cases hz : i = l.length
      · exact ⟨l.length+1, .inr (by omega)⟩
      · exact ⟨l.length, .inr (by omega)⟩
  mono := by
    intro i j he
    rcases he with ⟨hi,hj,he⟩|⟨h₁,h₂,h₃,h₄,_⟩
    · rw [at_old l r a k i hi, at_old l r a k j hj, h.mono he]
    · rw [at_new l r a k i h₁ h₂, at_new l r a k j h₃ h₄]
  block := by
    intro i j m he hf hne
    rcases he with ⟨hi,hj,he⟩|he <;> rcases hf with ⟨hj',hm,hf⟩|hf
    · exact .inl ⟨hi,hm,h.block he hf (by unfold old; omega)⟩
    · omega
    · omega
    · exact .inr (by omega)

private theorem restore (l r : List α) (a : α) (k : Nat)
    (h : Cover (l ++ r) R) :
    ∃ S, Cover (l ++ List.replicate (k+2) a ++ r) S := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hs : k < 2
    · exact ⟨_, add_small l r a (k+2) (by omega) (by omega) h⟩
    obtain ⟨S,hS⟩ := ih (k-2) (by omega)
    rw [Nat.sub_add_cancel (Nat.le_of_not_lt hs)] at hS
    rw [List.append_assoc] at hS
    have hu := add_small l (List.replicate k a ++ r) a 2 (by decide) (by decide) hS
    exact ⟨_, by simpa [List.replicate_succ] using hu⟩

end Chords

theorem Win.cover {α : Type} {w : List α} (hw : Win w) :
    ∃ R, Cover w R := by
  induction hw with
  | nil =>
    refine ⟨fun _ _ => False, ?_⟩
    constructor <;> simp
  | step l r a k _ _ _ ih =>
    obtain ⟨R, h⟩ := ih
    exact Chords.restore l r a k h

end SameGame

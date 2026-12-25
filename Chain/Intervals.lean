module


@[expose] public section

/-!
# Chain bound, part 6: a list of disjoint increasing intervals

19 December 2026. Core Lean only.

`L` lists the intervals [a, a+m) of the fired rule words, in order.
`iota L k` is the position of the k-th fired letter, `cnt L c` the number of
fired letters to the left of `c` (the cut projection in Section 5),
`Lay D b lo L hi` says that the intervals lie in [lo, hi) in order, each
nonempty, with first gap at most `b`, the other gaps and the last at most `D`.
-/
namespace SameGame.Chain
open List

abbrev Ivs := List (Nat × Nat)

def tot : Ivs → Nat
  | [] => 0
  | (_, m) :: r => m + tot r

def iota : Ivs → Nat → Nat
  | [], _ => 0
  | (a, m) :: r, k => if k < m then a + k else iota r (k - m)

def cnt : Ivs → Nat → Nat
  | [], _ => 0
  | (a, m) :: r, c => min m (c - a) + cnt r c

def Fired (L : Ivs) (z : Nat) : Prop := ∃ p ∈ L, p.1 ≤ z ∧ z < p.1 + p.2

def Lay (D : Nat) : Nat → Nat → Ivs → Nat → Prop
  | b, lo, [], hi => lo ≤ hi ∧ hi - lo ≤ b
  | b, lo, (a, m) :: r, hi => lo ≤ a ∧ a - lo ≤ b ∧ 1 ≤ m ∧ Lay D D (a + m) r hi

theorem lay_le {D b lo hi : Nat} {L : Ivs} (h : Lay D b lo L hi) : lo ≤ hi := by
  induction L generalizing b lo with
  | nil => exact h.1
  | cons p r ih =>
    obtain ⟨a, m⟩ := p
    have := ih h.2.2.2
    have := h.1
    omega

theorem lay_mem {D b lo hi : Nat} {L : Ivs} (h : Lay D b lo L hi) :
    ∀ p ∈ L, lo ≤ p.1 ∧ p.1 + p.2 ≤ hi ∧ 1 ≤ p.2 := by
  induction L generalizing b lo with
  | nil => intro p hp; cases hp
  | cons q r ih =>
    obtain ⟨a, m⟩ := q
    intro p hp
    rcases mem_cons.mp hp with e | e
    · subst e
      have := lay_le h.2.2.2
      exact ⟨h.1, this, h.2.2.1⟩
    · have := ih h.2.2.2 p e
      have := h.1
      omega

theorem lay_weaken {D b b' lo lo' hi : Nat} {L : Ivs} (h : Lay D b lo L hi)
    (h1 : lo' ≤ lo) (h2 : b + (lo - lo') ≤ b') : Lay D b' lo' L hi := by
  cases L with
  | nil => exact ⟨by have := h.1; omega, by have := h.1; have := h.2; omega⟩
  | cons p r =>
    obtain ⟨a, m⟩ := p
    exact ⟨by have := h.1; omega, by have := h.1; have := h.2.1; omega, h.2.2.1, h.2.2.2⟩

theorem cnt_le_tot (L : Ivs) (c : Nat) : cnt L c ≤ tot L := by
  induction L with
  | nil => simp [cnt, tot]
  | cons p r ih => obtain ⟨a, m⟩ := p; simp only [cnt, tot]; omega

theorem cnt_mono (L : Ivs) {c c' : Nat} (h : c ≤ c') : cnt L c ≤ cnt L c' := by
  induction L with
  | nil => simp [cnt]
  | cons p r ih => obtain ⟨a, m⟩ := p; simp only [cnt]; omega

theorem cnt_pos {D b lo hi : Nat} {L : Ivs} (h : Lay D b lo L hi) {c : Nat}
    (hc : 0 < cnt L c) : lo < c := by
  induction L generalizing b lo with
  | nil => simp [cnt] at hc
  | cons p r ih =>
    obtain ⟨a, m⟩ := p
    simp only [cnt] at hc
    have := h.1
    by_cases e : 0 < cnt r c
    · have := ih h.2.2.2 e; omega
    · omega

theorem iota_range {D b lo hi : Nat} {L : Ivs} (h : Lay D b lo L hi) {k : Nat}
    (hk : k < tot L) : lo ≤ iota L k ∧ iota L k < hi ∧ Fired L (iota L k) := by
  induction L generalizing b lo k with
  | nil => simp [tot] at hk
  | cons p r ih =>
    obtain ⟨a, m⟩ := p
    simp only [tot] at hk
    have hle := lay_le h.2.2.2
    have := h.1
    by_cases e : k < m
    · simp only [iota, e, if_true]
      exact ⟨by omega, by omega, (a, m), by simp, by simp, by simp; omega⟩
    · simp only [iota, e, if_false]
      obtain ⟨h1, h2, q, hq, h3⟩ := ih h.2.2.2 (k := k - m) (by omega)
      exact ⟨by omega, h2, q, by simp [hq], h3⟩

theorem iota_lt_cnt {D b lo hi : Nat} {L : Ivs} (h : Lay D b lo L hi) {k : Nat}
    (hk : k < tot L) (c : Nat) : iota L k < c ↔ k < cnt L c := by
  induction L generalizing b lo k with
  | nil => simp [tot] at hk
  | cons p r ih =>
    obtain ⟨a, m⟩ := p
    simp only [tot] at hk
    by_cases e : k < m
    · simp only [iota, e, if_true, cnt]
      constructor
      · intro h1; omega
      · intro h1
        by_cases z : 0 < cnt r c
        · have := cnt_pos h.2.2.2 z; omega
        · omega
    · simp only [iota, e, if_false, cnt]
      have r1 := iota_range h.2.2.2 (k := k - m) (by omega)
      have i1 := ih h.2.2.2 (k := k - m) (by omega)
      constructor
      · intro h1
        have := i1.mp h1
        omega
      · intro h1
        exact i1.mpr (by omega)

theorem iota_strict {D b lo hi : Nat} {L : Ivs} (h : Lay D b lo L hi) {k l : Nat}
    (hkl : k < l) (hl : l < tot L) : iota L k < iota L l := by
  induction L generalizing b lo k l with
  | nil => simp [tot] at hl
  | cons p r ih =>
    obtain ⟨a, m⟩ := p
    simp only [tot] at hl
    by_cases e : l < m
    · have : k < m := by omega
      simp only [iota, e, this, if_true]; omega
    · by_cases e' : k < m
      · simp only [iota, e, e', if_true, if_false]
        have := (iota_range h.2.2.2 (k := l - m) (by omega)).1
        omega
      · simp only [iota, e, e', if_false]
        exact ih h.2.2.2 (by omega) (by omega)

theorem fired_iota {L : Ivs} {z : Nat} (h : Fired L z) : ∃ k, k < tot L ∧ iota L k = z := by
  induction L with
  | nil => obtain ⟨p, hp, _⟩ := h; cases hp
  | cons q r ih =>
    obtain ⟨a, m⟩ := q
    obtain ⟨p, hp, h1, h2⟩ := h
    rcases mem_cons.mp hp with e | e
    · subst e
      refine ⟨z - a, by simp only [tot]; simp at h1 h2; omega, ?_⟩
      simp at h1 h2
      have : z - a < m := by omega
      simp only [iota, this, if_true]; omega
    · obtain ⟨k, hk, e2⟩ := ih ⟨p, e, h1, h2⟩
      refine ⟨m + k, by simp only [tot]; omega, ?_⟩
      have : ¬ m + k < m := by omega
      simp only [iota, this, if_false]
      rw [show m + k - m = k by omega]; exact e2

/-- Two points with the same count are at distance at most `D`. -/
theorem same_cnt_gap {D b lo hi : Nat} {L : Ivs} (h : Lay D b lo L hi) (hb : b ≤ D)
    {c c' : Nat} (h1 : lo ≤ c) (h2 : c ≤ c') (h3 : c' ≤ hi) (e : cnt L c = cnt L c') :
    c' - c ≤ D := by
  induction L generalizing b lo with
  | nil => have := h.2; omega
  | cons p r ih =>
    obtain ⟨a, m⟩ := p
    simp only [cnt] at e
    have m1 := cnt_mono r h2
    have := h.1; have := h.2.1; have := h.2.2.1
    by_cases z : c' ≤ a
    · omega
    · by_cases z2 : c = c'
      · omega
      · have : a + m ≤ c := by omega
        exact ih h.2.2.2 (Nat.le_refl _) this (by omega)

/-- The word of the fired letters, read off the word `I`. -/
def tokens {α : Type} (I : List α) (L : Ivs) : List α :=
  L.flatMap fun p => (I.drop p.1).take p.2

theorem tokens_length {α : Type} (I : List α) (L : Ivs)
    (h : ∀ p ∈ L, p.1 + p.2 ≤ I.length) : (tokens I L).length = tot L := by
  induction L with
  | nil => simp [tokens, tot]
  | cons p r ih =>
    obtain ⟨a, m⟩ := p
    have := h (a, m) (by simp)
    have := ih (fun q hq => h q (by simp [hq]))
    simp only [tokens, flatMap_cons, length_append, length_take, length_drop, tot] at this ⊢
    simp at *
    omega

theorem tokens_get {α : Type} (I : List α) (L : Ivs)
    (h : ∀ p ∈ L, p.1 + p.2 ≤ I.length) {k : Nat} (hk : k < tot L) :
    (tokens I L)[k]? = I[iota L k]? := by
  induction L generalizing k with
  | nil => simp [tot] at hk
  | cons p r ih =>
    obtain ⟨a, m⟩ := p
    have ha := h (a, m) (by simp)
    simp only [tot] at hk
    have len : ((I.drop a).take m).length = m := by simp at ha ⊢; omega
    have ht : tokens I ((a, m) :: r) = (I.drop a).take m ++ tokens I r := by
      simp [tokens]
    rw [ht]
    by_cases e : k < m
    · rw [getElem?_append_left (by omega)]
      simp only [iota, e, if_true, getElem?_take, getElem?_drop]
    · rw [getElem?_append_right (by omega), len]
      simp only [iota, e, if_false]
      exact ih (fun q hq => h q (by simp [hq])) (by omega)

end SameGame.Chain

module

public import Chain.Count
public import Chain.Pullback
public import Chain.Intervals


@[expose] public section

/-!
# Chain bound, part 7: the core theorem on an abstract layout

19 December 2026. Mathlib-free.

`core`: let `R` be a cover of `I`, `L` the intervals of the fired rule words
inside the middle region [hE, tS), laid out with gaps at most `D`, such that
every middle position is fired or lies in a closed interval that contains no
fired position. If the word of fired letters has no three adjacent nonempty
factors with covers, then any list of uncrossed cut points with pairwise
distance at least two has at most (hE + (|I| - tS) + 3 D + 10) / 2 elements.
-/
namespace SameGame.Chain
open List

theorem sort4 (P : Nat → Prop) {a b c d : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (n1 : a ≠ b) (n2 : a ≠ c) (n3 : a ≠ d) (n4 : b ≠ c) (n5 : b ≠ d) (n6 : c ≠ d) :
    ∃ p q r s, P p ∧ P q ∧ P r ∧ P s ∧ p < q ∧ q < r ∧ r < s := by
  rcases Nat.lt_or_gt_of_ne n1 with o1 | o1 <;> rcases Nat.lt_or_gt_of_ne n2 with o2 | o2 <;>
  rcases Nat.lt_or_gt_of_ne n3 with o3 | o3 <;> rcases Nat.lt_or_gt_of_ne n4 with o4 | o4 <;>
  rcases Nat.lt_or_gt_of_ne n5 with o5 | o5 <;> rcases Nat.lt_or_gt_of_ne n6 with o6 | o6 <;>
  first | (exfalso; omega) | exact ⟨a, b, c, d, ha, hb, hc, hd, by omega, by omega, by omega⟩ | exact ⟨a, b, d, c, ha, hb, hd, hc, by omega, by omega, by omega⟩ | exact ⟨a, c, b, d, ha, hc, hb, hd, by omega, by omega, by omega⟩ | exact ⟨a, c, d, b, ha, hc, hd, hb, by omega, by omega, by omega⟩ | exact ⟨a, d, b, c, ha, hd, hb, hc, by omega, by omega, by omega⟩ | exact ⟨a, d, c, b, ha, hd, hc, hb, by omega, by omega, by omega⟩ | exact ⟨b, a, c, d, hb, ha, hc, hd, by omega, by omega, by omega⟩ | exact ⟨b, a, d, c, hb, ha, hd, hc, by omega, by omega, by omega⟩ | exact ⟨b, c, a, d, hb, hc, ha, hd, by omega, by omega, by omega⟩ | exact ⟨b, c, d, a, hb, hc, hd, ha, by omega, by omega, by omega⟩ | exact ⟨b, d, a, c, hb, hd, ha, hc, by omega, by omega, by omega⟩ | exact ⟨b, d, c, a, hb, hd, hc, ha, by omega, by omega, by omega⟩ | exact ⟨c, a, b, d, hc, ha, hb, hd, by omega, by omega, by omega⟩ | exact ⟨c, a, d, b, hc, ha, hd, hb, by omega, by omega, by omega⟩ | exact ⟨c, b, a, d, hc, hb, ha, hd, by omega, by omega, by omega⟩ | exact ⟨c, b, d, a, hc, hb, hd, ha, by omega, by omega, by omega⟩ | exact ⟨c, d, a, b, hc, hd, ha, hb, by omega, by omega, by omega⟩ | exact ⟨c, d, b, a, hc, hd, hb, ha, by omega, by omega, by omega⟩ | exact ⟨d, a, b, c, hd, ha, hb, hc, by omega, by omega, by omega⟩ | exact ⟨d, a, c, b, hd, ha, hc, hb, by omega, by omega, by omega⟩ | exact ⟨d, b, a, c, hd, hb, ha, hc, by omega, by omega, by omega⟩ | exact ⟨d, b, c, a, hd, hb, hc, ha, by omega, by omega, by omega⟩ | exact ⟨d, c, a, b, hd, hc, ha, hb, by omega, by omega, by omega⟩ | exact ⟨d, c, b, a, hd, hc, hb, ha, by omega, by omega, by omega⟩

theorem drop_take_split {α : Type} (U : List α) {p q : Nat} (h : p ≤ q) :
    (U.drop p).take (q - p) ++ U.drop q = U.drop p := by
  have := take_append_drop (q - p) (U.drop p)
  rw [drop_drop] at this
  rw [show p + (q - p) = q by omega] at this
  exact this

variable {α : Type}

/-- The factor of the token word between two uncrossed cut points has a cover. -/
theorem window_cover {I : List α} {R : Nat → Nat → Prop} (g : Cover I R)
    (L : Ivs) (D b hE tS : Nat) (lay : Lay D b hE L tS) (tSle : tS ≤ I.length)
    (cov : ∀ z, hE ≤ z → z < tS → Fired L z ∨ ∃ c d, ClosedIn R c d ∧ c ≤ z ∧ z < d ∧
      ∀ p ∈ L, d ≤ p.1 ∨ p.1 + p.2 ≤ c)
    {c c' : Nat} (h1 : hE ≤ c) (h3 : c' ≤ tS)
    (u1 : ∀ x y, R x y → (x < c ↔ y < c)) (u2 : ∀ x y, R x y → (x < c' ↔ y < c'))
    (lt : cnt L c < cnt L c') :
    ∃ S, Cover ((tokens I L).drop (cnt L c) |>.take (cnt L c' - cnt L c)) S := by
  have hin : ∀ p ∈ L, p.1 + p.2 ≤ I.length := fun p hp => by
    have := (lay_mem lay p hp).2.1; omega
  have hlen := tokens_length I L hin
  have hc' := cnt_le_tot L c'
  have flen : ((tokens I L).drop (cnt L c) |>.take (cnt L c' - cnt L c)).length
      = cnt L c' - cnt L c := by
    simp only [length_take, length_drop, hlen]; omega
  refine ⟨_, Cover.pullback g (fun n => iota L (cnt L c + n)) ?_ ?_ ?_⟩
  · intro k l hkl hl
    rw [flen] at hl
    exact iota_strict lay (by omega) (by omega)
  · intro k hk
    rw [flen] at hk
    rw [getElem?_take, if_pos hk, getElem?_drop]
    exact tokens_get I L hin (by omega)
  · intro k hk y hy
    rw [flen] at hk
    have hy : R (iota L (cnt L c + k)) y := hy
    have kt : cnt L c + k < tot L := by omega
    have r1 := iota_range lay kt
    have a1 : ¬ iota L (cnt L c + k) < c := fun h => by
      have := (iota_lt_cnt lay kt c).mp h; omega
    have a2 : iota L (cnt L c + k) < c' := (iota_lt_cnt lay kt c').mpr (by omega)
    have y1 : ¬ y < c := fun h => a1 ((u1 _ _ hy).mpr h)
    have y2 : y < c' := (u2 _ _ hy).mp a2
    have fy : Fired L y := by
      rcases cov y (by omega) (by omega) with f | ⟨c0, d0, cl, z1, z2, nf⟩
      · exact f
      · exfalso
        have := cl y _ (g.symm hy) z1 z2
        obtain ⟨p, hp, p1, p2⟩ := r1.2.2
        have := nf p hp
        omega
    obtain ⟨j, hj, ej⟩ := fired_iota fy
    have j1 : ¬ j < cnt L c := fun h => y1 (by rw [← ej]; exact (iota_lt_cnt lay hj c).mpr h)
    have j2 : j < cnt L c' := (iota_lt_cnt lay hj c').mp (by rw [ej]; exact y2)
    refine ⟨j - cnt L c, by rw [flen]; omega, ?_⟩
    show iota L (cnt L c + (j - cnt L c)) = y
    rw [show cnt L c + (j - cnt L c) = j by omega]; exact ej

theorem core {I : List α} {R : Nat → Nat → Prop} (g : Cover I R)
    (L : Ivs) (D hE tS : Nat) (lay : Lay D D hE L tS) (tSle : tS ≤ I.length)
    (cov : ∀ z, hE ≤ z → z < tS → Fired L z ∨ ∃ c d, ClosedIn R c d ∧ c ≤ z ∧ z < d ∧
      ∀ p ∈ L, d ≤ p.1 ∨ p.1 + p.2 ≤ c)
    (no3 : ∀ s F₁ F₂ F₃ t : List α, tokens I L = s ++ F₁ ++ F₂ ++ F₃ ++ t →
      F₁ ≠ [] → F₂ ≠ [] → F₃ ≠ [] →
      (∃ S, Cover F₁ S) → (∃ S, Cover F₂ S) → (∃ S, Cover F₃ S) → False)
    (cuts : List Nat) (mem : ∀ c ∈ cuts, c ≤ I.length)
    (sp : cuts.Pairwise (fun a b => a + 2 ≤ b))
    (unc : ∀ c ∈ cuts, ∀ x y, R x y → (x < c ↔ y < c)) :
    2 * cuts.length ≤ (hE + 2) + (I.length - tS + 2) + 6 * (D / 2 + 1) := by
  have hin : ∀ p ∈ L, p.1 + p.2 ≤ I.length := fun p hp => by
    have := (lay_mem lay p hp).2.1; omega
  have hlen := tokens_length I L hin
  have key := count cuts 0 hE tS I.length (D / 2 + 1) (cnt L)
    (fun c hc => ⟨Nat.zero_le _, mem c hc⟩) sp ?_ ?_
  · omega
  · -- no four cut points with different counts
    intro a ha b hb c hc d hd a1 a2 b1 b2 c1 c2 d1 d2 n1 n2 n3 n4 n5 n6
    let P : Nat → Prop := fun v => ∃ x ∈ cuts, hE < x ∧ x < tS ∧ cnt L x = v
    obtain ⟨p, q, r, s, ⟨xp, mp, p1, p2, rfl⟩, ⟨xq, mq, q1, q2, rfl⟩, ⟨xr, mr, r1, r2, rfl⟩,
        ⟨xs, ms, s1, s2, rfl⟩, pq, qr, rs⟩ :=
      sort4 P (a := cnt L a) (b := cnt L b) (c := cnt L c) (d := cnt L d)
        ⟨a, ha, a1, a2, rfl⟩ ⟨b, hb, b1, b2, rfl⟩ ⟨c, hc, c1, c2, rfl⟩ ⟨d, hd, d1, d2, rfl⟩
        n1 n2 n3 n4 n5 n6
    have w1 := window_cover g L D D hE tS lay tSle cov (c := xp) (c' := xq) (by omega) (by omega)
      (unc xp mp) (unc xq mq) pq
    have w2 := window_cover g L D D hE tS lay tSle cov (c := xq) (c' := xr) (by omega) (by omega)
      (unc xq mq) (unc xr mr) qr
    have w3 := window_cover g L D D hE tS lay tSle cov (c := xr) (c' := xs) (by omega) (by omega)
      (unc xr mr) (unc xs ms) rs
    have hs := cnt_le_tot L xs
    refine no3 ((tokens I L).take (cnt L xp)) _ _ _ ((tokens I L).drop (cnt L xs)) ?_ ?_ ?_ ?_
      w1 w2 w3
    · have e1 := drop_take_split (tokens I L) (Nat.le_of_lt pq)
      have e2 := drop_take_split (tokens I L) (Nat.le_of_lt qr)
      have e3 := drop_take_split (tokens I L) (Nat.le_of_lt rs)
      have e0 := take_append_drop (cnt L xp) (tokens I L)
      rw [← e1, ← e2, ← e3] at e0
      simp only [append_assoc] at e0 ⊢
      exact e0.symm
    · intro e
      have := congrArg length e
      simp only [length_take, length_drop, hlen, length_nil] at this; omega
    · intro e
      have := congrArg length e
      simp only [length_take, length_drop, hlen, length_nil] at this; omega
    · intro e
      have := congrArg length e
      simp only [length_take, length_drop, hlen, length_nil] at this; omega
  · -- cut points with the same count
    intro v
    have hsp := sp.sublist (filter_sublist (p := fun c => decide (hE < c ∧ c < tS ∧ cnt L c = v)))
    generalize hfl : cuts.filter (fun c => decide (hE < c ∧ c < tS ∧ cnt L c = v)) = fl at hsp
    have hm : ∀ x ∈ fl, hE < x ∧ x < tS ∧ cnt L x = v := by
      intro x hx
      rw [← hfl] at hx
      exact of_decide_eq_true (mem_filter.mp hx).2
    cases fl with
    | nil => simp
    | cons h t =>
      have hh := hm h (by simp)
      have := spaced_count (h :: t) h (h + D) (fun x hx => by
        have hxm := hm x hx
        rcases mem_cons.mp hx with e | e
        · omega
        · have := (pairwise_cons.mp hsp).1 x e
          have := same_cnt_gap lay (Nat.le_refl _) (c := h) (c' := x) (by omega) (by omega)
            (by omega) (by omega)
          omega) hsp
      omega

end SameGame.Chain

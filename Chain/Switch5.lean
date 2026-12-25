module

public import Chain.Defs


@[expose] public section

/-!
# Chain bound, part 11: Lemma 1 on covers (the five-point argument)

19 December 2026. Mathlib-free.

`five_points` : ten points q₁ q₂ p₁ p₂ q₃ p₃ p₄ q₄ q₅ p₅ in this order, the q's
and the p's each closed under a noncrossing relation whose classes are cliques
and in which every point has a partner. Then the state is Take or Skip.
`occ_*` : where a letter occurs in a concatenation.
`gadget_occ_q/p/e` : positions of the switch colours and of `e i` in a gadget.
`switchInfix` : the statement `SwitchInfix N` of `Chain/Defs.lean`.
-/
namespace SameGame.Chain
open List

theorem five_points {R : Nat → Nat → Prop}
    (symm : ∀ {x y}, R x y → R y x)
    (nc : ∀ {i j k l}, R i k → R j l → i < j → j < k → k < l → False)
    (block : ∀ {i j k}, R i j → R j k → i ≠ k → R i k)
    (irr : ∀ {x y}, R x y → x ≠ y)
    {q1 q2 q3 q4 q5 p1 p2 p3 p4 p5 : Nat}
    (ord : q1 < q2 ∧ q2 < p1 ∧ p1 < p2 ∧ p2 < q3 ∧ q3 < p3 ∧ p3 < p4 ∧ p4 < q4 ∧ q4 < q5 ∧ q5 < p5)
    (cq : ∀ x z, (x = q1 ∨ x = q2 ∨ x = q3 ∨ x = q4 ∨ x = q5) → R x z →
      (z = q1 ∨ z = q2 ∨ z = q3 ∨ z = q4 ∨ z = q5))
    (cp : ∀ x z, (x = p1 ∨ x = p2 ∨ x = p3 ∨ x = p4 ∨ x = p5) → R x z →
      (z = p1 ∨ z = p2 ∨ z = p3 ∨ z = p4 ∨ z = p5))
    (totq : ∀ x, (x = q1 ∨ x = q2 ∨ x = q3 ∨ x = q4 ∨ x = q5) → ∃ z, R x z)
    (totp : ∀ x, (x = p1 ∨ x = p2 ∨ x = p3 ∨ x = p4 ∨ x = p5) → ∃ z, R x z) :
    ((∀ z, R q1 z ↔ z = q2) ∧ (∀ z, R p1 z ↔ z = p2 ∨ z = p5)) ∨
    ((∀ z, R q1 z ↔ z = q2 ∨ z = q3) ∧ (∀ z, R p3 z ↔ z = p4 ∨ z = p5)) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := ord
  have btw : ∀ {a b x z}, R a b → R x z → a < x → x < b → a ≤ z ∧ z ≤ b := by
    intro a b x z hab hxz h1 h2
    constructor
    · apply Nat.le_of_not_lt; intro h; exact nc (symm hxz) hab h h1 h2
    · apply Nat.le_of_not_lt; intro h; exact nc hab hxz h1 h2 h
  have tri : ∀ {a b c}, a ≠ b → a ≠ c → (∃ z, R a z ∧ (z = b ∨ z = c)) →
      (∃ z, R b z ∧ (z = a ∨ z = c)) → (R c a ∨ R c b) → R a b ∧ R a c := by
    intro a b c hab hac ⟨z, hz, ez⟩ ⟨z', hz', ez'⟩ h
    rcases h with h | h
    · rcases ez' with e | e
      · rw [e] at hz'; exact ⟨symm hz', symm h⟩
      · rw [e] at hz'; exact ⟨symm (block hz' h (Ne.symm hab)), symm h⟩
    · rcases ez with e | e
      · rw [e] at hz; exact ⟨hz, block hz (symm h) hac⟩
      · rw [e] at hz; exact ⟨block hz h hab, hz⟩
  have Q : ∀ {x z}, (x = q1 ∨ x = q2 ∨ x = q3 ∨ x = q4 ∨ x = q5) → R x z →
      (z = q1 ∨ z = q2 ∨ z = q3 ∨ z = q4 ∨ z = q5) ∧ x ≠ z := fun hx h => ⟨cq _ _ hx h, irr h⟩
  have P : ∀ {x z}, (x = p1 ∨ x = p2 ∨ x = p3 ∨ x = p4 ∨ x = p5) → R x z →
      (z = p1 ∨ z = p2 ∨ z = p3 ∨ z = p4 ∨ z = p5) ∧ x ≠ z := fun hx h => ⟨cp _ _ hx h, irr h⟩
  obtain ⟨z5, h5⟩ := totp p5 (by omega)
  obtain ⟨m5, n5⟩ := P (by omega) h5
  have hcase : (z5 = p1 ∨ z5 = p2) ∨ (z5 = p3 ∨ z5 = p4) := by omega
  rcases hcase with e | e
  · -- Take
    have q1only : ∀ z, R q1 z → z = q2 := by
      intro z hz
      obtain ⟨m, ne⟩ := Q (by omega) hz
      by_cases hz3 : q3 ≤ z
      · exact (nc hz (symm h5) (by omega) (by omega) (by omega)).elim
      · omega
    obtain ⟨zq, hzq⟩ := totq q1 (by omega)
    have h12 : R q1 q2 := by have := q1only _ hzq; rw [this] at hzq; exact hzq
    obtain ⟨w, hw⟩ := totq q3 (by omega)
    obtain ⟨mw, nw⟩ := Q (by omega) hw
    have w4 : q4 ≤ w := by
      rcases mw with e | e | e | e | e
      · rw [e] at hw; have := q1only _ (symm hw); omega
      · rw [e] at hw; have := q1only _ (block h12 (symm hw) (by omega)); omega
      · omega
      · omega
      · omega
    have p3only : ∀ z, R p3 z → z = p4 := by
      intro z hz
      obtain ⟨m, ne⟩ := P (by omega) hz
      have b := btw hw hz (by omega) (by omega)
      omega
    obtain ⟨zp, hzp⟩ := totp p3 (by omega)
    have h34 : R p3 p4 := by have := p3only _ hzp; rw [this] at hzp; exact hzp
    have nop : ∀ x, (x = p1 ∨ x = p2) → ∀ z, R x z → (z = p1 ∨ z = p2 ∨ z = p5) ∧ x ≠ z := by
      intro x hx z hz
      obtain ⟨m, ne⟩ := P (by omega) hz
      refine ⟨?_, ne⟩
      rcases m with e | e | e | e | e
      · exact .inl e
      · exact .inr (.inl e)
      · rw [e] at hz; have := p3only _ (symm hz); omega
      · rw [e] at hz; have := p3only _ (block h34 (symm hz) (by omega)); omega
      · exact .inr (.inr e)
    obtain ⟨a, ha⟩ := totp p1 (by omega)
    obtain ⟨b, hb⟩ := totp p2 (by omega)
    have na := nop p1 (.inl rfl) a ha
    have nb := nop p2 (.inr rfl) b hb
    have h5' : R p5 p1 ∨ R p5 p2 := by
      rcases e with e | e
      · rw [e] at h5; exact .inl h5
      · rw [e] at h5; exact .inr h5
    obtain ⟨t12, t15⟩ := tri (a := p1) (b := p2) (c := p5) (by omega) (by omega)
      ⟨a, ha, by omega⟩ ⟨b, hb, by omega⟩ h5'
    refine .inl ⟨fun z => ⟨q1only z, fun e => by rw [e]; exact h12⟩, fun z => ⟨fun hz => ?_, fun e => ?_⟩⟩
    · have := nop p1 (.inl rfl) z hz; omega
    · rcases e with e | e <;> rw [e] <;> assumption
  · -- Skip
    have q45 : ∀ x, (x = q4 ∨ x = q5) → ∀ z, R x z → (z = q4 ∨ z = q5) := by
      intro x hx z hz
      obtain ⟨m, ne⟩ := Q (by omega) hz
      by_cases h3 : z ≤ q3
      · exact (nc (symm hz) (symm h5) (by omega) (by omega) (by omega)).elim
      · omega
    have q123 : ∀ x, (x = q1 ∨ x = q2 ∨ x = q3) → ∀ z, R x z →
        (z = q1 ∨ z = q2 ∨ z = q3) ∧ x ≠ z := by
      intro x hx z hz
      obtain ⟨m, ne⟩ := Q (by omega) hz
      refine ⟨?_, ne⟩
      by_cases h4 : q4 ≤ z
      · have := q45 z (by omega) x (symm hz); omega
      · omega
    obtain ⟨a, ha⟩ := totq q1 (by omega)
    obtain ⟨b, hb⟩ := totq q2 (by omega)
    obtain ⟨c, hc⟩ := totq q3 (by omega)
    have na := q123 q1 (by omega) a ha
    have nb := q123 q2 (by omega) b hb
    have ncc := q123 q3 (by omega) c hc
    have h3' : R q3 q1 ∨ R q3 q2 := by
      have : c = q1 ∨ c = q2 := by omega
      rcases this with e | e
      · rw [e] at hc; exact .inl hc
      · rw [e] at hc; exact .inr hc
    obtain ⟨h12, h13⟩ := tri (a := q1) (b := q2) (c := q3) (by omega) (by omega)
      ⟨a, ha, by omega⟩ ⟨b, hb, by omega⟩ h3'
    have h23 : R q2 q3 := block (symm h12) h13 (by omega)
    have p12 : ∀ x, (x = p1 ∨ x = p2) → ∀ z, R x z → (z = p1 ∨ z = p2) := by
      intro x hx z hz
      obtain ⟨m, ne⟩ := P (by omega) hz
      have b := btw h23 hz (by omega) (by omega)
      omega
    have p345 : ∀ x, (x = p3 ∨ x = p4 ∨ x = p5) → ∀ z, R x z →
        (z = p3 ∨ z = p4 ∨ z = p5) ∧ x ≠ z := by
      intro x hx z hz
      obtain ⟨m, ne⟩ := P (by omega) hz
      refine ⟨?_, ne⟩
      by_cases h2 : z ≤ p2
      · have := p12 z (by omega) x (symm hz); omega
      · omega
    obtain ⟨a', ha'⟩ := totp p3 (by omega)
    obtain ⟨b', hb'⟩ := totp p4 (by omega)
    have na' := p345 p3 (by omega) a' ha'
    have nb' := p345 p4 (by omega) b' hb'
    have h5' : R p5 p3 ∨ R p5 p4 := by
      rcases e with e | e
      · rw [e] at h5; exact .inl h5
      · rw [e] at h5; exact .inr h5
    obtain ⟨t34, t35⟩ := tri (a := p3) (b := p4) (c := p5) (by omega) (by omega)
      ⟨a', ha', by omega⟩ ⟨b', hb', by omega⟩ h5'
    refine .inr ⟨fun z => ⟨fun hz => ?_, fun e => ?_⟩, fun z => ⟨fun hz => ?_, fun e => ?_⟩⟩
    · have := q123 q1 (by omega) z hz; omega
    · rcases e with e | e <;> rw [e] <;> assumption
    · have := p345 p3 (by omega) z hz; omega
    · rcases e with e | e <;> rw [e] <;> assumption

/-! ### Occurrences of a letter -/

variable {α : Type}

theorem occ_append {a b : List α} {c : α} {z : Nat} :
    (a ++ b)[z]? = some c ↔ a[z]? = some c ∨ (a.length ≤ z ∧ b[z - a.length]? = some c) := by
  by_cases h : z < a.length
  · rw [getElem?_append_left h]
    exact ⟨.inl, fun h' => h'.elim id (fun h'' => by omega)⟩
  · rw [getElem?_append_right (by omega)]
    refine ⟨fun h' => .inr ⟨by omega, h'⟩, fun h' => h'.elim (fun h'' => ?_) (·.2)⟩
    have := (List.getElem?_eq_some_iff.mp h'').1
    omega

theorem occ_cons {d c : α} {l : List α} {z : Nat} :
    (d :: l)[z]? = some c ↔ (z = 0 ∧ d = c) ∨ (1 ≤ z ∧ l[z - 1]? = some c) := by
  cases z <;> simp

theorem occ_not_mem {l : List α} {c : α} (h : c ∉ l) (z : Nat) : l[z]? = some c ↔ False :=
  ⟨fun h' => h (mem_of_getElem? h'), False.elim⟩

theorem occ_lt {l : List α} {c : α} {z : Nat} (h : l[z]? = some c) : z < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- A letter that occurs neither in `u` nor in `v` occurs in `u ++ g ++ v` only inside `g`. -/
theorem occ_mid {u g v : List α} {c : α} (hu : c ∉ u) (hv : c ∉ v) (z : Nat) :
    (u ++ g ++ v)[z]? = some c ↔ u.length ≤ z ∧ g[z - u.length]? = some c := by
  rw [occ_append, occ_append, occ_not_mem hu, occ_not_mem hv]
  simp

variable {N : Type}

theorem gadget_nf (i j : Nat) (y : List (Col N)) :
    gadget i j y = [Col.q i j, Col.q i j] ++ (y ++ ([Col.e i, Col.p i j, Col.p i j, Col.e i] ++
      (y.reverse ++ ([Col.q i j, Col.p i j, Col.p i j, Col.q i j, Col.q i j] ++
        ((y.flatMap fun c => [c, c]) ++ [Col.e i, Col.e i, Col.p i j]))))) := by
  simp [gadget]

theorem length_dbl (y : List α) : (y.flatMap fun c => [c, c]).length = 2 * y.length := by
  induction y with
  | nil => rfl
  | cons a l ih => simp only [flatMap_cons, length_append, ih, length_cons, length_nil]; omega

theorem length_gadget (i j : Nat) (y : List (Col N)) : (gadget i j y).length = 4 * y.length + 14 := by
  rw [gadget_nf]
  simp only [length_append, length_cons, length_nil, length_reverse, length_dbl]
  omega

theorem not_mem_dbl {y : List α} {c : α} (h : c ∉ y) : c ∉ (y.flatMap fun c => [c, c]) := by
  intro h'
  obtain ⟨d, hd, hc⟩ := mem_flatMap.mp h'
  simp at hc; rw [hc] at h; exact h hd

theorem gadget_occ_q {i j : Nat} {y : List (Col N)} (hy : Col.q i j ∉ y) (z : Nat) :
    (gadget i j y)[z]? = some (Col.q i j) ↔
      z = 0 ∨ z = 1 ∨ z = 2 * y.length + 6 ∨ z = 2 * y.length + 9 ∨ z = 2 * y.length + 10 := by
  have hr : Col.q i j ∉ y.reverse := by simpa using hy
  have hd := not_mem_dbl hy
  rw [gadget_nf]
  simp only [occ_append, occ_cons, occ_not_mem hy, occ_not_mem hr, occ_not_mem hd,
    length_cons, length_nil, length_reverse, length_dbl, getElem?_nil, reduceCtorEq]
  simp
  omega

theorem gadget_occ_p {i j : Nat} {y : List (Col N)} (hy : Col.p i j ∉ y) (z : Nat) :
    (gadget i j y)[z]? = some (Col.p i j) ↔
      z = y.length + 3 ∨ z = y.length + 4 ∨ z = 2 * y.length + 7 ∨ z = 2 * y.length + 8 ∨
        z = 4 * y.length + 13 := by
  have hr : Col.p i j ∉ y.reverse := by simpa using hy
  have hd := not_mem_dbl hy
  rw [gadget_nf]
  simp only [occ_append, occ_cons, occ_not_mem hy, occ_not_mem hr, occ_not_mem hd,
    length_cons, length_nil, length_reverse, length_dbl, getElem?_nil, reduceCtorEq]
  simp
  omega

theorem gadget_occ_e {i j : Nat} {y : List (Col N)} (hy : Col.e i ∉ y) (z : Nat) :
    (gadget i j y)[z]? = some (Col.e i) ↔
      z = y.length + 2 ∨ z = y.length + 5 ∨ z = 4 * y.length + 11 ∨ z = 4 * y.length + 12 := by
  have hr : Col.e i ∉ y.reverse := by simpa using hy
  have hd := not_mem_dbl hy
  rw [gadget_nf]
  simp only [occ_append, occ_cons, occ_not_mem hy, occ_not_mem hr, occ_not_mem hd,
    length_cons, length_nil, length_reverse, length_dbl, getElem?_nil, reduceCtorEq]
  simp
  omega

/-- **Lemma 1 on covers.** -/
theorem switchInfix (N : Type) : SwitchInfix N := by
  intro u v y i j R g hpriv
  have hq : ∀ l : List (Col N), (∀ c ∈ l, c ∈ u ++ v ++ y) → Col.q i j ∉ l :=
    fun l hl h => (hpriv _ (hl _ h)).2 rfl
  have hp : ∀ l : List (Col N), (∀ c ∈ l, c ∈ u ++ v ++ y) → Col.p i j ∉ l :=
    fun l hl h => (hpriv _ (hl _ h)).1 rfl
  have su : ∀ c ∈ u, c ∈ u ++ v ++ y := fun c h => by simp [h]
  have sv : ∀ c ∈ v, c ∈ u ++ v ++ y := fun c h => by simp [h]
  have sy : ∀ c ∈ y, c ∈ u ++ v ++ y := fun c h => by simp [h]
  have oq : ∀ z, (u ++ gadget i j y ++ v)[z]? = some (Col.q i j) ↔
      (z = u.length ∨ z = u.length + 1 ∨ z = u.length + 2 * y.length + 6 ∨
        z = u.length + 2 * y.length + 9 ∨ z = u.length + 2 * y.length + 10) := by
    intro z
    rw [occ_mid (hq u su) (hq v sv), gadget_occ_q (hq y sy)]
    omega
  have op : ∀ z, (u ++ gadget i j y ++ v)[z]? = some (Col.p i j) ↔
      (z = u.length + y.length + 3 ∨ z = u.length + y.length + 4 ∨
        z = u.length + 2 * y.length + 7 ∨ z = u.length + 2 * y.length + 8 ∨
        z = u.length + 4 * y.length + 13) := by
    intro z
    rw [occ_mid (hp u su) (hp v sv), gadget_occ_p (hp y sy)]
    omega
  have := five_points (R := R) g.symm g.nc g.block (fun h => (g.bounds h).2.2)
    (q1 := u.length) (q2 := u.length + 1) (q3 := u.length + 2 * y.length + 6)
    (q4 := u.length + 2 * y.length + 9) (q5 := u.length + 2 * y.length + 10)
    (p1 := u.length + y.length + 3) (p2 := u.length + y.length + 4)
    (p3 := u.length + 2 * y.length + 7) (p4 := u.length + 2 * y.length + 8)
    (p5 := u.length + 4 * y.length + 13)
    (by omega)
    (fun x z hx h => (oq z).mp (by rw [← g.mono h]; exact (oq x).mpr hx))
    (fun x z hx h => (op z).mp (by rw [← g.mono h]; exact (op x).mpr hx))
    (fun x hx => g.total x (occ_lt ((oq x).mpr hx)))
    (fun x hx => g.total x (occ_lt ((op x).mpr hx)))
  exact this

end SameGame.Chain

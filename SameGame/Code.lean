module

public import SameGame.Substitution
public import SameGame.Sizes
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
# The ternary palindromes in Section 6

The symbols a, b, c in the paper are 0, 1, 2 here. First prove that a
single period, in either orientation, determines the label. For the palindrome,
one of three consecutive period-length intervals misses both centers of a
proposed match. This gives the common-factor bound with its explicit constant.
-/

namespace SameGame.Code

/-- The number of bits in a label from an alphabet of cardinality a. -/
def digits (a : ℕ) := Nat.clog 2 (a + 1)

/-- Length of the base period. -/
def f (a : ℕ) := 2 * (10 + 2 * digits a)

variable {a : ℕ}

theorem f_min (a : ℕ) : 20 ≤ f a := by unfold f; omega

/-- A base block is the binary marker 11110110, followed by the bits of
the label (most significant first), each preceded by 0, then two trailing
zeros. Encode 0 as ca and 1 as cb. The first payload bit is at offset 19. -/
def atPos (x : Fin a) (i : ℤ) : Fin 3 :=
  if i % 2 = 0 then 2
  else if i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 11 ∨ i = 13 ∨
      (19 ≤ i ∧ i + 4 < f a ∧ i % 4 = 3 ∧
         x.val.testBit (digits a - 1 - ((i.toNat - 19) / 4)) = true)
    then 1 else 0

/-- The bi-infinite periodic extension of the base block. -/
def base (x : Fin a) (i : ℤ) : Fin 3 := atPos x (i % (f a : ℤ))

private theorem reduced_index (a : ℕ) (i : ℤ) :
    i % (f a : ℤ) ≡ i [ZMOD ↑(f a)] := Int.emod_emod i _

private theorem base_congr (x : Fin a) {i j : ℤ}
    (h : i ≡ j [ZMOD ↑(f a)]) : base x i = base x j :=
  congrArg (atPos x) h

private theorem read_base (x : Fin a) {i : ℤ} (h₀ : 0 ≤ i) (h₁ : i < f a) :
    base x i = atPos x i := by
  simp only [base, Int.emod_eq_of_lt h₀ h₁]

private theorem one_at (x : Fin a) (i : ℤ) (h : atPos x i = 1) :
    i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 11 ∨ i = 13 ∨
      (19 ≤ i ∧ i + 4 < f a ∧ i % 4 = 3) := by
  unfold atPos at h
  split at h
  · contradiction
  split at h
  · rename_i h'
    rcases h' with h'|h'|h'|h'|h'|h'|⟨h₀,h₁,h₂,_⟩ <;> omega
  · contradiction

/-- Consecutive one bits occur only in the initial marker. The second
offset cannot wrap because the block ends in two zero bits. -/
private theorem consecutive (x : Fin a) (i : ℤ)
    (h : base x i = 1) (h' : base x (i+2) = 1) :
    (i % (f a : ℤ)) = 1 ∨ (i % (f a : ℤ)) = 3 ∨
    (i % (f a : ℤ)) = 5 ∨ (i % (f a : ℤ)) = 11 := by
  have hmin := f_min a
  let r := i % (f a : ℤ)
  have ht := one_at x r h
  have hb : base x (r + 2) = 1 :=
    (base_congr x ((reduced_index a i).add_right 2)).trans h'
  rw [read_base x (by omega) (by omega)] at hb
  have hu := one_at x (r+2) hb
  change r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 11
  omega

/-- Four consecutive one bits determine the phase of the period. -/
private theorem marker (x : Fin a) (i : ℤ)
    (h₁ : base x i = 1) (h₂ : base x (i+2) = 1)
    (h₃ : base x (i+4) = 1) (h₄ : base x (i+6) = 1) :
    i ≡ 1 [ZMOD ↑(f a)] := by
  have hmin := f_min a
  let r := i % (f a : ℤ)
  have ht := consecutive x i h₁ h₂
  have hsecond := consecutive x (r+4)
    ((base_congr x ((reduced_index a i).add_right 4)).trans h₃)
    (by rw [show r+4+2 = r+6 by omega]
        exact (base_congr x ((reduced_index a i).add_right 6)).trans h₄)
  rw [Int.emod_eq_of_lt (a := r + 4) (b := f a) (by omega) (by omega)] at hsecond
  change r = 1 % (f a : ℤ)
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem marker_bits (x : Fin a) :
    base x 1 = 1 ∧ base x 3 = 1 ∧ base x 5 = 1 ∧ base x 7 = 1 ∧
    base x 11 = 1 := by
  have hmin := f_min a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [read_base x (by omega) (by omega)] <;> simp [atPos]

private theorem payload (x : Fin a) (j : ℕ) (hj : j < digits a) :
    base x (19 + 4 * ((digits a : ℤ) - 1 - j)) = 1 ↔ x.val.testBit j = true := by
  let i := 19 + 4 * ((digits a : ℤ) - 1 - j)
  have hi : 19 ≤ i := by omega
  have hi' : i+4 < f a := by unfold f; omega
  have he : i % 2 ≠ 0 := by omega
  have hm : i % 4 = 3 := by omega
  have hj' : digits a - 1 - ((i.toNat - 19) / 4) = j := by omega
  change base x i = 1 ↔ _
  rw [read_base x (by omega) (by omega)]
  unfold atPos
  rw [if_neg he, hj']
  split
  · rename_i h
    exact iff_of_true rfl (by rcases h with h|h|h|h|h|h|h <;> first | omega | exact h.2.2.2)
  · rename_i h
    exact iff_of_false (by decide)
      (fun H => h (by right; right; right; right; right; right; exact ⟨hi, hi', hm, H⟩))

private theorem decode {x y : Fin a} (h : ∀ i, base x i = base y i) :
    x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < digits a
  · have hb := payload x j hj
    rw [h, payload y j hj] at hb
    exact Bool.eq_iff_iff.mpr hb.symm
  · have bound : a + 1 ≤ 2 ^ j :=
      (Nat.le_pow_clog (by decide : 1 < 2) (a+1)).trans
        (Nat.pow_le_pow_right (by decide) (by change digits a ≤ j; omega))
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

private theorem decode_shift {x y : Fin a} (c : ℤ)
    (h : ∀ i, base x i = base y (c + i)) : x = y := by
  obtain ⟨b₁,b₃,b₅,b₇,_⟩ := marker_bits x
  rw [h] at b₁ b₃ b₅ b₇
  have hm := marker y (c+1) b₁ (by rw [show c+1+2 = c+3 by omega]; exact b₃)
    (by rw [show c+1+4 = c+5 by omega]; exact b₅)
    (by rw [show c+1+6 = c+7 by omega]; exact b₇)
  apply decode
  intro i
  apply (h i).trans
  apply base_congr
  convert hm.add_right (i - 1) using 1 <;> omega

/-- Reversing the period is detected because the marker has a one bit
two bit-steps after its run of four and no such bit before it. -/
private theorem reverse_impossible {x y : Fin a} (c : ℤ)
    (h : ∀ i, base x i = base y (c - i)) : False := by
  obtain ⟨b₁,b₃,b₅,b₇,b₁₁⟩ := marker_bits x
  rw [h] at b₁ b₃ b₅ b₇ b₁₁
  have hm := marker y (c-7) b₇ (by rw [show c-7+2 = c-5 by omega]; exact b₅)
    (by rw [show c-7+4 = c-3 by omega]; exact b₃)
    (by rw [show c-7+6 = c-1 by omega]; exact b₁)
  have hmin := f_min a
  have hp : (f a : ℤ) - 3 ≡ c - 11 [ZMOD ↑(f a)] := by
    have hw : (f a : ℤ) ≡ 0 [ZMOD ↑(f a)] := by
      change _ % _ = _ % _
      simp
    convert hw.add (hm.symm.sub_right 4) using 1 <;> omega
  have hbad := (base_congr y hp).trans b₁₁
  rw [read_base y (by omega) (by omega)] at hbad
  have := one_at _ _ hbad
  omega

/-- Offset i in a period read from u. Setting rev to true reverses direction. -/
def index (rev : Bool) (u i : ℤ) : ℤ := if rev then u-i else u+i

private theorem periodic_index (x : Fin a) (rev : Bool) (u i : ℤ) :
    base x (index rev u (i % (f a : ℤ))) = base x (index rev u i) := by
  apply base_congr
  cases rev
  · exact (reduced_index a i).add_left u
  · exact (reduced_index a i).sub_left u

/-- A period-length coincidence determines both the label and orientation. -/
theorem determine {x y : Fin a} {r s : Bool} {u v : ℤ}
    (h : ∀ i : ℕ, i < f a → base x (index r u i) = base y (index s v i)) :
    x = y ∧ r = s := by
  have hmin := f_min a
  have he (i : ℤ) : base x (index r u i) = base y (index s v i) := by
    rw [← periodic_index x r u i, ← periodic_index y s v i]
    have hlo := Int.emod_nonneg i (show (f a : ℤ) ≠ 0 by omega)
    have hhi := Int.emod_lt_of_pos i (show (0:ℤ) < f a by omega)
    have hh := h (i % (f a : ℤ)).toNat (by omega)
    rwa [Int.toNat_of_nonneg hlo] at hh
  cases r <;> cases s <;> simp only [index, Bool.false_eq_true, ↓reduceIte] at he
  · refine ⟨decode_shift (v-u) (fun i => ?_), rfl⟩
    convert he (i-u) using 2 <;> omega
  · exfalso
    apply reverse_impossible (x := x) (y := y) (v+u)
    intro i
    convert he (i-u) using 2 <;> omega
  · exfalso
    apply reverse_impossible (x := x) (y := y) (v+u)
    intro i
    convert he (u-i) using 2 <;> omega
  · refine ⟨decode_shift (v-u) (fun i => ?_), rfl⟩
    convert he (u-i) using 2 <;> omega

/-- One half consists of 9K+13 copies of the base period. -/
def half (a K : ℕ) := (9*K + 13) * f a

def ell (a K : ℕ) := 2 * half a K + 1
def bound (a : ℕ) := 3 * f a - 1

def letter (K : ℕ) (x : Fin a) (i : ℕ) : Fin 3 :=
  if i < half a K then base x i
  else if i = half a K then 2
  else base x (2 * (half a K : ℤ) - i)

/-- The odd-length code Pₓ = Bₓ^A c reverse(Bₓ^A). -/
def word (K : ℕ) (x : Fin a) : List (Fin 3) :=
  List.ofFn fun i : Fin (ell a K) => letter K x i.val

@[simp] theorem length_word (K : ℕ) (x : Fin a) : (word K x).length = ell a K := by
  simp only [word, List.length_ofFn]

private theorem get_word (K : ℕ) (x : Fin a) (i : ℕ)
    (hi : i < (word K x).length) : (word K x)[i] = letter K x i := by
  simp only [word, List.getElem_ofFn]

theorem palindrome (K : ℕ) (x : Fin a) : (word K x).reverse = word K x := by
  apply List.ext_getElem (by simp)
  intro i hi h
  rw [List.getElem_reverse, get_word, get_word]
  rw [length_word] at h ⊢
  unfold ell at h ⊢
  unfold letter
  split_ifs <;> first | omega | (congr 1; omega)

private theorem base_two (x : Fin a) (i : ℤ) : base x i = 2 ↔ i % 2 = 0 := by
  have hdiv : (2:ℤ) ∣ f a := by exact ⟨↑(10 + 2 * digits a), by simp [f]⟩
  have hp : i % (f a : ℤ) % 2 = i % 2 := (reduced_index a i).of_dvd hdiv
  unfold base atPos
  rw [hp]
  split
  · exact iff_of_true rfl (by assumption)
  · split <;> exact iff_of_false (by decide) (by assumption)

private theorem letter_two (K : ℕ) (x : Fin a) (i : ℕ) :
    letter K x i = 2 ↔ (i : ℤ) % 2 = 0 := by
  have he : 2 ∣ half a K := dvd_mul_of_dvd_right (by unfold f; exact dvd_mul_right _ _) _
  unfold letter
  split
  · exact base_two _ _
  split
  · omega
  · rw [base_two]; omega

/-- No consecutive letters of a codeword are equal. -/
theorem reduced (K : ℕ) (x : Fin a) (i : ℕ) (hi : i+1 < (word K x).length) :
    (word K x)[i]'(by omega) ≠ (word K x)[i+1] := by
  rw [get_word, get_word]
  intro h
  have eq := letter_two K x i
  rw [h, letter_two] at eq
  omega

private def safe (a K t : ℕ) : Prop := t + f a ≤ half a K ∨ half a K < t

/-- A center-free window is entirely within one periodic half. -/
private theorem orient {K t : ℕ} (x : Fin a) (hs : safe a K t) :
    ∃ (r : Bool) (u : ℤ), ∀ i < f a, letter K x (t+i) = base x (index r u i) := by
  rcases hs with h|h
  · refine ⟨false, t, fun i hi => ?_⟩
    rw [letter, if_pos (by omega)]
    simp only [index, Bool.false_eq_true, ↓reduceIte, Nat.cast_add]
  · refine ⟨true, 2*(half a K : ℤ)-t, fun i hi => ?_⟩
    rw [letter, if_neg (by omega), if_neg (by omega)]
    simp only [index, ↓reduceIte, Nat.cast_add]
    congr 1
    omega

/-- In three consecutive windows at least one misses both centers. -/
private theorem common_window (a K i j : ℕ) :
    ∃ t, t + f a ≤ 3 * f a ∧ safe a K (i+t) ∧ safe a K (j+t) := by
  have h :
      (safe a K (i+0) ∧ safe a K (j+0)) ∨
      (safe a K (i+f a) ∧ safe a K (j+f a)) ∨
      (safe a K (i+2*f a) ∧ safe a K (j+2*f a)) := by
    unfold safe
    omega
  rcases h with h|h|h <;> exact ⟨_, by omega, h⟩

private theorem factor_start {K : ℕ} {x : Fin a} {z : List (Fin 3)}
    (h : z <:+: word K x) :
    ∃ i : ℕ, ∀ (t : ℕ) (ht : t < z.length), letter K x (i+t) = z[t] := by
  obtain ⟨s, u, eq⟩ := h
  refine ⟨s.length, fun t ht => ?_⟩
  have hlt : s.length + t < (word K x).length := by
    rw [← eq, List.length_append, List.length_append]
    omega
  rw [← get_word _ _ _ hlt]
  simp only [← eq]
  rw [List.getElem_append_left (by simp [ht]),
    List.getElem_append_right (by omega)]
  simp

/-- Two distinct labels share no contiguous factor longer than 3f−1. -/
theorem separation {K : ℕ} {x y : Fin a} (hxy : x ≠ y)
    {z : List (Fin 3)} (hx : z <:+: word K x) (hy : z <:+: word K y) :
    z.length ≤ bound a := by
  by_contra h
  have hlen : 3 * f a ≤ z.length := by unfold bound at h; omega
  obtain ⟨i, hi⟩ := factor_start hx
  obtain ⟨j, hj⟩ := factor_start hy
  obtain ⟨t, ht, ht₁, ht₂⟩ := common_window a K i j
  obtain ⟨r, u, hu⟩ := orient x ht₁
  obtain ⟨s, v, hv⟩ := orient y ht₂
  apply hxy
  apply (determine (x := x) (y := y) (r := r) (s := s) (u := u) (v := v) _).1
  intro k hk
  rw [← hu _ hk, ← hv _ hk, Nat.add_assoc, Nat.add_assoc,
      hi (t+k) (by omega), hj (t+k) (by omega)]

theorem separation_reversed {K : ℕ} {x y : Fin a} (hxy : x ≠ y)
    {z : List (Fin 3)} (hx : z <:+: word K x) (hy : z.reverse <:+: word K y) :
    z.length ≤ bound a := by
  have hu := hy.reverse
  rw [List.reverse_reverse, palindrome] at hu
  exact separation hxy hx hu

/-- Explicit length inequality used in the bad-vertex argument. -/
theorem length_inequality (a K : ℕ) : (6*K+8) * bound a < ell a K := by
  have hmin := f_min a
  have hle : (6*K+8) * bound a ≤ (6*K+8) * (3 * f a) :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  apply lt_of_le_of_lt hle
  unfold ell half
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm K 3, Nat.mul_left_comm (f a)]
  omega

/-- Code family suitable for the substitution argument. -/
theorem specification (a K : ℕ) :
    (6*K+8) * bound a < ell a K ∧
    (∀ x : Fin a, (word K x).length = ell a K ∧ (word K x).reverse = word K x ∧
      ∀ (i : ℕ) (hi : i+1 < (word K x).length),
        (word K x)[i]'(by omega) ≠ (word K x)[i+1]) ∧
    ∀ x y : Fin a, x ≠ y → ∀ z : List (Fin 3),
      z <:+: word K x → z <:+: word K y → z.length ≤ bound a :=
  ⟨length_inequality a K,
   fun x => ⟨length_word K x, palindrome K x, reduced K x⟩,
   fun _ _ h _ => separation h⟩

/-- Left half of the codeword. -/
def leftHalf (K : ℕ) (x : Fin a) := (word K x).take (half a K)

theorem shape (K : ℕ) (x : Fin a) :
    word K x = leftHalf K x ++ [2] ++ (leftHalf K x).reverse := by
  have hlen : (word K x).length = 2 * half a K + 1 := length_word K x
  have hi : half a K < (word K x).length := by omega
  have hcenter : (word K x)[half a K] = 2 := by rw [get_word]; simp [letter]
  unfold leftHalf
  rw [List.reverse_take, palindrome, show (word K x).length - half a K = half a K + 1 by omega,
      ← hcenter, ← List.take_succ_eq_append_getElem hi, List.take_append_drop]

/-- The image under the explicit ternary encoding wins at every exponent
where the source wins. -/
theorem lift_power (K : ℕ) (w : List (Fin a)) (n : ℕ) (h : Win (power w n)) :
    Win (power (w.flatMap (word K)) n) :=
  Win.lift_power (word K) (fun x => ⟨_, 2, shape K x⟩) w n h

/-- Every nonempty factor of one codeword loses. This local fact excludes
repeated visits to one codeword occurrence by a certificate block. -/
theorem no_winning_factor {K : ℕ} {x : Fin a} {z : List (Fin 3)}
    (hz : z <:+: word K x) (hw : Win z) : z = [] := by
  cases hw with
  | nil => rfl
  | step l r b k _ _ _ =>
    have hp : [b, b] <:+: l ++ List.replicate (k+2) b ++ r :=
      ⟨l, List.replicate k b ++ r, by simp [List.replicate_succ]⟩
    obtain ⟨i,hi⟩ := factor_start (hp.trans hz)
    have h₀ := hi 0 (by simp)
    have h₁ := hi 1 (by simp)
    have h₂ := letter_two K x (i+0)
    rw [h₀] at h₂
    change b = 2 ↔ _ at h₂
    change letter K x (i+1) = b at h₁
    rw [← h₁, letter_two] at h₂
    omega

theorem match_sizes (m : ℕ) : ell (Sizes.a m) (Sizes.K m) = Sizes.ell m := by
  unfold ell half f digits Sizes.ell Sizes.f Sizes.t
  rw [Nat.mul_assoc]

/-- The exact size formula of the appendix for words of the specified
intermediate length and alphabet. -/
theorem length_image {m : ℕ} (w : List (Fin (Sizes.a m))) (hw : w.length = Sizes.N m) :
    (w.flatMap (word (Sizes.K m))).length = Sizes.size m := by
  rw [length_uniform (length_word _), hw, match_sizes]
  rfl

/-- One whole base block (before the repetitions and central symbol). -/
def block (x : Fin a) := List.ofFn fun i : Fin (f a) => base x i.val

@[simp] theorem length_block (x : Fin a) : (block x).length = f a := by
  simp only [block, List.length_ofFn]

private theorem get_repetition (x : Fin a) (j i : ℕ)
    (hi : i < (power (block x) j).length) :
    (power (block x) j)[i] = base x i := by
  induction j generalizing i with
  | zero => simp [power] at hi
  | succ j ih =>
    simp only [power] at hi ⊢
    by_cases h : i < (block x).length
    · rw [List.getElem_append_left h]
      simp only [block, List.getElem_ofFn]
    · rw [List.getElem_append_right (Nat.le_of_not_lt h), ih]
      apply base_congr
      have hi' : (i : ℤ) = ↑(i - (block x).length) + (f a : ℤ) := by
        rw [length_block] at h ⊢
        omega
      unfold Int.ModEq
      conv => rhs; rw [hi']; simp [Int.add_emod]
      simp

theorem repetition (K : ℕ) (x : Fin a) :
    leftHalf K x = power (block x) (9*K + 13) := by
  have hlen : half a K ≤ (word K x).length := by
    rw [length_word, ell]
    omega
  apply List.ext_getElem
  · rw [leftHalf, List.length_take_of_le hlen, length_power, length_block, half]
  intro i hi _
  rw [leftHalf, List.length_take_of_le hlen] at hi
  simp only [leftHalf, List.getElem_take]
  rw [get_word, letter, if_pos hi, get_repetition]

theorem construction (K : ℕ) (x : Fin a) :
    word K x = power (block x) (9*K + 13) ++ [2] ++ (power (block x) (9*K + 13)).reverse :=
  by rw [shape, repetition]

end SameGame.Code

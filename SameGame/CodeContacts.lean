module

public import SameGame.Code
public import SameGame.Plane

@[expose] public section

/-!
# Contacts between codeword occurrences

The vertices of the given certificate are individual letters of the
ternary word. The main result bounds the span of the contact positions
in one occurrence for any fixed second occurrence of a different label.
-/
namespace SameGame.Code

variable {a K : ℕ} {w : List (Fin a)} {R : ℕ → ℕ → Prop}

private theorem get_flat (w : List (Fin a)) (K : ℕ) {x i : ℕ}
    (hx : x < w.length) (hi : i < ell a K) :
    (w.flatMap (word K))[x * ell a K + i]? =
      some ((word K w[x])[i]'(by simpa only [length_word] using hi)) := by
  have hl := length_uniform (length_word (a := a) K) (w.take x)
  rw [List.length_take_of_le hx.le] at hl
  have hpre : w.take x ++ w[x] :: w.drop (x+1) = w := by
    rw [← List.drop_eq_getElem_cons hx, List.take_append_drop]
  have he := congrArg (fun u => u.flatMap (word K)) hpre
  rw [← he, List.flatMap_append, List.flatMap_cons]
  rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa only [length_word] using hi),
    List.getElem?_eq_getElem (by simpa only [length_word] using hi)]

private theorem same_letter (g : Cover (w.flatMap (word K)) R) {x y i j : ℕ}
    (hx : x < w.length) (hy : y < w.length) (hi : i < ell a K) (hj : j < ell a K)
    (e : R (x * ell a K + i) (y * ell a K + j)) :
    (word K w[x])[i]'(by simpa only [length_word] using hi) =
      (word K w[y])[j]'(by simpa only [length_word] using hj) := by
  have hc := g.mono e
  rw [get_flat w K hx hi, get_flat w K hy hj] at hc
  exact Option.some.inj hc

private theorem confine {α : Type} {v : List α} (g : Cover v R) {i j k l : ℕ}
    (e : R i j) (e' : R k l) (h₁ : i < k) (h₂ : k < j) : i ≤ l ∧ l ≤ j := by
  constructor
  · exact Nat.le_of_not_gt (fun h => g.nc (g.symm e') e h h₁ h₂)
  · exact Nat.le_of_not_gt (fun h => g.nc e e' h₁ h₂ h)

/-- A shortest chord internal to a fixed interval has adjacent endpoints. -/
private theorem adjacent {α : Type} {v : List α} (g : Cover v R)
    (s t : ℕ) (h : ∃ i j, s ≤ i ∧ i < j ∧ j < t ∧ R i j) :
    ∃ i, s ≤ i ∧ i+1 < t ∧ R i (i+1) := by
  classical
  have avail : ∃ d, ∃ i j, s ≤ i ∧ i < j ∧ j < t ∧ R i j ∧ j-i = d := by
    obtain ⟨i,j,hl,hm,hr,he⟩ := h
    exact ⟨_,i,j,hl,hm,hr,he,rfl⟩
  obtain ⟨i,j,hl,hm,hr,e,hd⟩ := Nat.find_spec avail
  by_cases he : j = i+1
  · subst j
    exact ⟨i,hl,hr,e⟩
  have hj := (g.bounds e).2.1
  obtain ⟨k, hk⟩ := g.total (i+1) (by omega)
  obtain ⟨hk₁,hk₂⟩ := confine g e hk (by omega) (by omega)
  rcases Nat.lt_or_gt_of_ne (g.bounds hk).2.2 with hv | hv
  · have := Nat.find_min' avail ⟨i+1,k,by omega,hv,by omega,hk,rfl⟩
    omega
  · have := Nat.find_min' avail ⟨k,i+1,by omega,hv,by omega,g.symm hk,rfl⟩
    omega

/-- No certificate block meets the same reduced occurrence twice. -/
theorem no_inside (g : Cover (w.flatMap (word K)) R) {x : ℕ} (hx : x < w.length)
    {i j : ℕ} (hi : i < ell a K) (hj : j < ell a K) :
    ¬R (x * ell a K + i) (x * ell a K + j) := by
  intro he
  let u := x * ell a K
  have hav : ∃ s t, u ≤ s ∧ s < t ∧ t < u + ell a K ∧ R s t := by
    rcases Nat.lt_or_gt_of_ne (g.bounds he).2.2 with hv|hv
    · exact ⟨_,_,by omega,hv,by omega,he⟩
    · exact ⟨_,_,by omega,hv,by omega,g.symm he⟩
  obtain ⟨s,hs,ht,e⟩ := adjacent g _ _ hav
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_assoc] at e
  have hk : k+1 < ell a K := by omega
  have match₀ := same_letter g hx hx (i := k) (j := k+1) (by omega) hk e
  exact reduced K w[x] k (by simpa only [length_word] using hk) match₀

private def Clear (R : ℕ → ℕ → Prop) (u v : ℕ) : Prop :=
  ∀ i j, u ≤ i → i ≤ v → u ≤ j → j ≤ v → ¬R i j

private theorem clear_range (g : Cover (w.flatMap (word K)) R)
    {x i j : ℕ} (hx : x < w.length) (hj : j < ell a K) :
    Clear R (x * ell a K + i) (x * ell a K + j) := by
  intro u v h₁ h₂ h₃ h₄
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show x * ell a K ≤ u by omega)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show x * ell a K ≤ v by omega)
  exact no_inside g hx (by omega) (by omega)

/-- Two nested contacts between intervals with no internal edges force a
contact one step inside the outer one. In particular, a third member of
a block cannot connect a letter to either of the bounding contacts. -/
private theorem inward {α : Type} {v : List α} (g : Cover v R)
    {i j u t : ℕ} (h₁ : i < u) (h₂ : u < t) (h₃ : t < j)
    (e : R i j) (e' : R u t) (left : Clear R i u) (right : Clear R t j) :
    R (i+1) (j-1) := by
  have hj := (g.bounds e).2.1
  obtain ⟨b,hb⟩ := g.total (i+1) (by omega)
  obtain ⟨a',ha⟩ := g.total (j-1) (by omega)
  obtain ⟨hb₁,hb₂⟩ := confine g e hb (by omega) (by omega)
  obtain ⟨ha₁,ha₂⟩ := confine g e ha (by omega) (by omega)
  have hbu : u < b := Nat.lt_of_not_le (fun h =>
    left _ _ (by omega) h₁ hb₁ h hb)
  have hat : a' < t := Nat.lt_of_not_le (fun h =>
    right _ _ (by omega) (by omega) h ha₂ ha)
  have hbj : b ≠ j := by
    rintro rfl
    exact left _ _ (by omega) h₁ le_rfl h₁.le (g.block hb (g.symm e) (by omega))
  have hai : a' ≠ i := by
    rintro rfl
    exact right _ _ (by omega) (by omega) h₃.le le_rfl (g.block ha e (by omega))
  have hbt : i+1 < u → t ≤ b := by
    intro hu
    exact Nat.le_of_not_gt (fun h => (Nat.not_le_of_gt hu) (confine g e' (g.symm hb) hbu h).1)
  have hau : t < j-1 → a' ≤ u := by
    intro ht
    exact Nat.le_of_not_gt (fun h => (Nat.not_le_of_gt ht) (confine g e' (g.symm ha) h hat).2)
  by_cases h : i+1 = u ∧ t = j-1
  · rw [h.1, ← h.2]
    exact e'
  by_cases h₄ : b = j-1
  · rwa [← h₄]
  by_cases h₅ : a' = i+1
  · rw [← h₅]
    exact g.symm ha
  exfalso
  exact g.nc hb (g.symm ha) (by omega) (by omega) (by omega)

/-- The stretches of contacts on the two intervals have the same length,
with their positions matched in reverse order. -/
private theorem stretch {α : Type} {v : List α} (g : Cover v R)
    {i j u t : ℕ} (h₁ : i ≤ u) (h₂ : u < t) (h₃ : t ≤ j)
    (e : R i j) (e' : R u t) (left : Clear R i u) (right : Clear R t j) :
    u - i = j - t ∧ ∀ k ≤ u - i, R (i+k) (j-k) := by
  suffices ∀ d, u - i = d → u - i = j - t ∧ ∀ k ≤ u - i, R (i+k) (j-k) by
    exact this _ rfl
  intro d
  induction d generalizing i j with
  | zero =>
    intro hd
    have h : i = u := by omega
    subst i
    have ht : t = j := by
      by_contra hn
      exact right _ _ le_rfl h₃ h₃ le_rfl (g.block (g.symm e') e hn)
    refine ⟨by omega, ?_⟩
    intro k hk
    rwa [show k=0 by omega, Nat.add_zero, Nat.sub_zero]
  | succ d ih =>
    intro hd
    have ht : t < j := by
      by_contra hn
      have he : j = t := by omega
      subst j
      exact left _ _ le_rfl h₁ h₁ le_rfl (g.block e (g.symm e') (by omega))
    have hstep := inward g (by omega) h₂ ht e e' left right
    obtain ⟨eq, more⟩ := ih (i := i+1) (j := j-1) (by omega) (by omega) hstep
       (fun a b lo hi lo' hi' => left a b (by omega) hi (by omega) hi')
       (fun a b lo hi lo' hi' => right a b lo (by omega) lo' (by omega)) (by omega)
    refine ⟨by omega, ?_⟩
    rintro (_|k) hk
    · exact e
    · rw [show i+k.succ = i+1+k by omega, show j-k.succ = j-1-k by omega]
      exact more k (by omega)

private def slice (v : List (Fin 3)) (i n : ℕ) := (v.drop i).take n

private theorem slice_infix (v : List (Fin 3)) (i n : ℕ) :
    slice v i n <:+: v := by
  refine ⟨v.take i, (v.drop i).drop n, ?_⟩
  rw [slice, List.append_assoc, List.take_append_drop, List.take_append_drop]

private theorem len_slice (v : List (Fin 3)) {i n : ℕ} (hl : i+n ≤ v.length) :
    (slice v i n).length = n := by
  rw [slice, List.length_take_of_le]
  rw [List.length_drop]
  omega

private theorem ordered (g : Cover (w.flatMap (word K)) R)
    {x y : ℕ} (hx : x < w.length) (hy : y < w.length)
    (hxy : x < y) (h : w[x] ≠ w[y])
    {i j i' j' : ℕ}
    (hi : i < ell a K) (hj : j < ell a K)
    (hi' : i' < ell a K) (_hj' : j' < ell a K)
    (he : R (x * ell a K + i) (y * ell a K + j))
    (he' : R (x * ell a K + i') (y * ell a K + j'))
    (hl : i ≤ i') (hr : j' ≤ j) :
    i' - i = j - j' ∧ i' - i + 1 ≤ bound a := by
  have hsep : x * ell a K + ell a K ≤ y * ell a K := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hxy
  obtain ⟨heq, edge⟩ := stretch g (by omega) (by omega) (by omega) he he'
    (clear_range g hx hi') (clear_range g hy hj)
  have hd : i' - i = j - j' := by omega
  let n := i' - i + 1
  have hl₁ : (slice (word K w[x]) i n).length = n :=
    len_slice _ (by rw [length_word]; omega)
  have hl₂ : (slice (word K w[y]) j' n).length = n :=
    len_slice _ (by rw [length_word]; omega)
  have hw : (slice (word K w[x]) i n).reverse = slice (word K w[y]) j' n := by
    apply List.reverse_eq_iff.mpr
    apply List.ext_getElem (by rw [List.length_reverse, hl₁, hl₂])
    intro k hk _
    have hk' : k < n := by omega
    have e := edge k (by omega)
    rw [Nat.add_assoc, Nat.add_sub_assoc (by omega : k ≤ j)] at e
    have hh := same_letter g hx hy (by omega) (by omega) e
    simp only [List.getElem_reverse, hl₂]
    simp only [slice, List.getElem_take, List.getElem_drop]
    have hi₀ : j' + (n - 1 - k) = j - k := by omega
    simpa only [hi₀] using hh
  have hs := separation_reversed h (slice_infix (word K w[x]) i n)
    (by rw [hw]; exact slice_infix _ _ _)
  rw [hl₁] at hs
  exact ⟨hd,hs⟩

/-- For distinct labels, the contacts with a second fixed occurrence
are confined to a span of at most `bound a` positions of the first. -/
theorem contacts (g : Cover (w.flatMap (word K)) R)
    {x y : ℕ} (hx : x < w.length) (hy : y < w.length)
    (h : w[x] ≠ w[y]) {i j i' j' : ℕ}
    (hi : i < ell a K) (hj : j < ell a K)
    (hi' : i' < ell a K) (hj' : j' < ell a K)
    (he : R (x * ell a K + i) (y * ell a K + j))
    (he' : R (x * ell a K + i') (y * ell a K + j')) :
    i' < i + bound a := by
  have hb : 0 < bound a := by have := f_min a; unfold bound; omega
  by_cases hl : i < i'
  · have hn : x ≠ y := by rintro rfl; exact h rfl
    rcases Nat.lt_or_gt_of_ne hn with hxy | hyx
    · have hsep : x * ell a K + ell a K ≤ y * ell a K := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hxy
      have hr : j' ≤ j := Nat.le_of_not_gt (fun hr => g.nc he he'
        (by omega) (by omega) (by omega))
      have := ordered g hx hy hxy h hi hj hi' hj' he he' hl.le hr
      omega
    · have hsep : y * ell a K + ell a K ≤ x * ell a K := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hyx
      have hr : j' ≤ j := Nat.le_of_not_gt (fun hr => g.nc (g.symm he) (g.symm he')
        (by omega) (by omega) (by omega))
      have := ordered g hy hx hyx (Ne.symm h) hj' hi' hj hi (g.symm he') (g.symm he) hr hl.le
      omega
  · omega

end SameGame.Code

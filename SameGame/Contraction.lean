module

public import SameGame.Extract
public import SameGame.Plane
public import SameGame.Code

@[expose] public section

/-! Contract equal-width codewords, keeping every edge between two
distinct occurrences. Sampling offsets 0,b,2b,... gives the degree
bound directly, without counting overlapping contacts of triples. -/
namespace SameGame.Contraction

open Fan Code
variable {α : Type} {a K d : ℕ} {R : Edges} {w : List (Fin a)}

def contracted (d : ℕ) (R : Edges) (x y : ℕ) : Prop :=
  x ≠ y ∧ ∃ i < d, ∃ j < d, R (x*d+i) (y*d+j)

theorem index_lt {x y i j : ℕ} (h : x < y) (hi : i < d) :
    x*d + i < y*d + j := by
  have hh := Nat.mul_le_mul_right d (show x+1 ≤ y from h)
  rw [Nat.succ_mul] at hh
  omega

theorem plane {z : List α} {n : ℕ} (h : Cover z R) (hz : z.length = n * d) :
    Plane n (contracted d R) where
  bounds := by
    rintro x y ⟨hne, i, _, j, _, he⟩
    obtain ⟨hx, hy, _⟩ := h.bounds he
    rw [hz] at hx hy
    exact ⟨Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right _ _) hx),
      Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right _ _) hy), hne⟩
  symm := by
    rintro x y ⟨hne, i, hi, j, hj, he⟩
    exact ⟨hne.symm, j, hj, i, hi, h.symm he⟩
  nc := by
    rintro x y u v ⟨_, i, hi, j, hj, he⟩ ⟨_, k, hk, l, _, hf⟩ h₁ h₂ h₃
    exact h.nc he hf (index_lt h₁ hi) (index_lt h₂ hk) (index_lt h₃ hj)

theorem coded_plane (h : Cover (w.flatMap (word K)) R) :
    Plane w.length (contracted (ell a K) R) :=
  plane h (length_uniform (length_word K) w)

theorem partners (h : Cover (w.flatMap (word K)) R)
    {x i : ℕ} (hx : x < w.length) (hi : i < ell a K) :
    ∃ y < w.length, ∃ j < ell a K, R (x * ell a K + i) (y * ell a K + j) := by
  let d := ell a K
  have pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hz : (w.flatMap (word K)).length = w.length*d :=
    length_uniform (length_word K) w
  have hh := index_lt (j := 0) hx hi
  obtain ⟨j,hj⟩ := h.total (x*d+i) (by rw [hz]; exact hh)
  have hb := (h.bounds hj).2.1
  rw [hz] at hb
  refine ⟨j / d, (Nat.div_lt_iff_lt_mul pos).mpr hb, j % d, Nat.mod_lt _ pos, ?_⟩
  change R (x*d+i) (j/d*d+j%d)
  rw [Nat.mul_comm (j/d) d, Nat.div_add_mod]
  exact hj

theorem spaced_injection (D b d : ℕ) (len : D*b < d) (T : Finset ℕ)
    (r : ℕ → ℕ → Prop)
    (h : ∀ i < d, ∃ y ∈ T, r i y)
    (sep : ∀ i j y, r i y → r j y → j < i+b) :
    D+1 ≤ T.card := by
  have sel (i : Fin (D+1)) : ∃ y ∈ T, r (i.val*b) y :=
    h _ (lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_of_lt_succ i.isLt)) len)
  choose f hf hr using sel
  let F : Fin (D+1) → ↥T := fun i => ⟨f i,hf i⟩
  have hi : Function.Injective F := by
    intro i j he
    have he' : f i = f j := congrArg Subtype.val he
    have aux (p q : Fin (D+1)) (eq : f p = f q) : q.val ≤ p.val := by
      have se := sep _ _ _ (hr p) (by rw [eq]; exact hr q : r (q.val*b) (f p))
      by_contra hq
      have hh := Nat.mul_le_mul_right b (show p.val+1 ≤ q.val by omega)
      rw [Nat.succ_mul] at hh
      omega
    exact Fin.ext (Nat.le_antisymm (aux j i he'.symm) (aux i j he'))
  simpa using Fintype.card_le_of_injective F hi

/-- Contacts with a fixed partner of a different color have width at most b.
The two geometric facts are isolated here for the subsequent application. -/
theorem degree (g : Cover (w.flatMap (word K)) R)
    (inside : ∀ x, x < w.length → ∀ i < ell a K, ∀ j < ell a K,
      ¬ R (x * ell a K + i) (x * ell a K + j))
    (width : ∀ x y, x < w.length → y < w.length → w[x]? ≠ w[y]? →
      ∀ i j i' j', i < ell a K → j < ell a K → i' < ell a K → j' < ell a K →
      R (x * ell a K + i) (y * ell a K + j) →
      R (x * ell a K + i') (y * ell a K + j') → i' < i + bound a)
    (x : ℕ) (hx : x < w.length)
    (bad : ¬ Good (contracted (ell a K) R) (fun j => w[j]?) x) :
    6*K + 9 ≤ (neighbors w.length (contracted (ell a K) R) x).card := by
  let d := ell a K
  let T := neighbors w.length (contracted d R) x
  let r := fun i y => i < d ∧ y < w.length ∧ w[x]? ≠ w[y]? ∧
    ∃ j < d, R (x*d+i) (y*d+j)
  apply spaced_injection (6*K+8) (bound a) d (length_inequality a K) T r
  · intro i hi
    obtain ⟨y,hy,j,hj,e⟩ := partners g hx hi
    have hne : x ≠ y := by
      rintro rfl
      exact inside x hx i hi j hj e
    have he : contracted d R x y := ⟨hne,i,hi,j,hj,e⟩
    exact ⟨y,(mem_neighbors (coded_plane g)).mpr he,hi,hy,
      fun eq => bad ⟨y,he,eq⟩,j,hj,e⟩
  · rintro i i' y ⟨hi,hy,hne,j,hj,h⟩ ⟨hi',_,_,j',hj',h'⟩
    exact width x y hx hy hne i j i' j' hi hj hi' hj' h h'

end SameGame.Contraction

module
public import Clickomania.Stack
public import Mathlib.Tactic
@[expose] public section
namespace ClickomaniaInterval
open List SameGame Clickomania
variable {A : Type}

/-- Exact first-block recurrence in the manuscript. -/
theorem win_cons_decomp (c : A) (w : List A) :
    Win (c::w) ↔ ∃ a b, w=a++c::b ∧ Win a ∧ (Win b ∨ Win (c::b)) := by
  constructor
  · intro h
    obtain ⟨a,b,e,ha,hb⟩ := Clr.first (clr_iff_win.mpr h)
    exact ⟨a,b,e,clr_iff_win.mp ha,hb.imp clr_iff_win.mp clr_iff_win.mp⟩
  · rintro ⟨a,b,rfl,ha,hb⟩
    apply clr_iff_win.mp
    apply SR.opn
    apply (Clr.frame (clr_iff_win.mpr ha) [c]).append
    rcases hb with hb|hb
    · exact SR.cls c (clr_iff_win.mpr hb)
    · exact SR.mid c (Clr.cons_iff.mp (clr_iff_win.mpr hb))

theorem win_cons_index (c : A) (w : List A) :
    Win (c::w) ↔ ∃ k < w.length,
      w[k]?=some c ∧ Win (w.take k) ∧ (Win (w.drop (k+1)) ∨ Win (w.drop k)) := by
  rw [win_cons_decomp]
  constructor
  · rintro ⟨a,b,rfl,ha,hb⟩
    refine ⟨a.length,by simp,?_,?_,?_⟩
    · simp
    · simpa using ha
    · simpa using hb
  · rintro ⟨k,hk,hc,ha,hb⟩
    have hget : w[k]=c := Option.some.inj (by simpa [List.getElem?_eq_getElem hk] using hc)
    have hdrop : w.drop k=c::w.drop (k+1) := by rw [List.drop_eq_getElem_cons hk,hget]
    refine ⟨w.take k,w.drop (k+1),?_,ha,?_⟩
    · rw [←hdrop,List.take_append_drop]
    · simpa [hdrop] using hb


/-- A half-open indexed interval of the original word. -/
def slice (w : List A) (i n : ℕ) : List A := (w.drop i).take n

theorem slice_cons (w : List A) (i n : ℕ) (hi : i<w.length) :
    slice w i (n+1)=w[i]::slice w (i+1) n := by
  unfold slice
  rw [List.drop_eq_getElem_cons hi]
  rfl

theorem slice_length (w : List A) (i n : ℕ) (h : i+n≤w.length) :
    (slice w i n).length=n := by
  simp [slice,List.length_take,List.length_drop,Nat.min_eq_left (by omega : n≤w.length-i)]

theorem slice_take (w : List A) (i n k : ℕ) (h : k≤n) :
    (slice w i n).take k=slice w i k := by
  simp [slice,List.take_take,Nat.min_eq_left h]

theorem slice_drop (w : List A) (i n k : ℕ) :
    (slice w i n).drop k=slice w (i+k) (n-k) := by
  simp [slice,List.drop_take,List.drop_drop,Nat.add_comm]

theorem slice_get (w : List A) (i n k : ℕ) (hk:k<n) :
    (slice w i n)[k]?=w[i+k]? := by
  simp [slice,List.getElem?_take_of_lt hk,List.getElem?_drop,Nat.add_comm]

/-- Exact equation (5) on arbitrary literal half-open intervals. -/
theorem slice_recurrence (w : List A) (i l : ℕ) (h : i+l+1≤w.length) :
    Win (slice w i (l+1)) ↔ ∃ k < l, w[i]?=w[i+1+k]? ∧
      Win (slice w (i+1) k) ∧
      (Win (slice w (i+k+2) (l-k-1)) ∨ Win (slice w (i+k+1) (l-k))) := by
  have hi : i<w.length := by omega
  have hlen:=slice_length w (i+1) l (by omega)
  rw [slice_cons w i l hi,win_cons_index]
  constructor
  · rintro ⟨k,hk,he,ha,hb⟩
    rw [hlen] at hk
    have he' : w[i+1+k]? = some w[i] := by
      rwa [slice_get _ _ _ _ hk] at he
    refine ⟨k,hk,?_,?_,?_⟩
    · rw [List.getElem?_eq_getElem hi,he']
    · rw [slice_take _ _ _ _ (by omega)] at ha
      exact ha
    · rw [slice_drop,slice_drop] at hb
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.sub_sub] using hb
  · rintro ⟨k,hk,he,ha,hb⟩
    refine ⟨k,by omega,?_,?_,?_⟩
    · rw [slice_get _ _ _ _ hk,←he,List.getElem?_eq_getElem hi]
    · rwa [slice_take _ _ _ _ (by omega)]
    · rw [slice_drop,slice_drop]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.sub_sub] using hb

#print axioms win_cons_index
#print axioms slice_recurrence
end ClickomaniaInterval

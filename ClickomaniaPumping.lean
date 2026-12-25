module
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Tactic
@[expose] public section

namespace ClickomaniaPumping

inductive ABC where
  | a | b | c
  deriving DecidableEq
open ABC
open List

/-- The auxiliary language D in published Proposition 10. -/
def D (w : List ABC) : Prop :=
  ∃ j t : ℕ, t≤j+1 ∧ w=replicate (j+1) a ++ replicate j b ++ replicate (2*t) c

def benchmark (p : ℕ) : List ABC :=
  replicate (p+1) a ++ replicate p b ++ replicate (2*p+2) c

theorem benchmark_mem (p : ℕ) : D (benchmark p) := by
  refine ⟨p,p+1,by omega,?_⟩
  unfold benchmark
  congr 2 <;> omega

theorem counts_D {w : List ABC} (hw : D w) :
    w.count a=w.count b+1 ∧ w.count c≤2*w.count b+2 := by
  obtain ⟨j,t,ht,rfl⟩ := hw
  simp [List.count_append,List.count_replicate]
  omega

theorem counts_benchmark (p : ℕ) :
    (benchmark p).count a=p+1 ∧ (benchmark p).count b=p ∧
    (benchmark p).count c=2*p+2 := by
  simp [benchmark,List.count_append,List.count_replicate]

theorem countABC_sum (w : List ABC) : w.count a+w.count b+w.count c=w.length := by
  induction w with
  | nil => simp
  | cons x w ih => cases x <;> simp [List.count_cons] <;> omega

theorem benchmark_a_index {p i : ℕ}
    (ha : (benchmark p)[i]? = some a) : i < p+1 := by
  by_contra! hh
  simp only [benchmark,List.getElem?_append,List.length_replicate,List.getElem?_replicate] at ha
  split_ifs at ha <;> simp_all <;> omega

theorem benchmark_c_index {p i : ℕ}
    (hc : (benchmark p)[i]? = some c) : 2*p+1 ≤ i := by
  by_contra! hh
  simp only [benchmark,List.getElem?_append,List.length_replicate,List.getElem?_replicate] at hc
  split_ifs at hc <;> simp_all <;> omega

theorem window_no_both {p : ℕ} {u s z : List ABC}
    (he : benchmark p=u++s++z) (hs : s.length≤p) (ha : a∈s) : c∉s := by
  intro hc
  obtain ⟨i,hi,hia⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,hjc⟩ := List.mem_iff_getElem.mp hc
  have ha' : (benchmark p)[u.length+i]?=some a := by
    rw [he,List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by omega)]
    simp [List.getElem?_eq_getElem hi,hia]
  have hc' : (benchmark p)[u.length+j]?=some c := by
    rw [he,List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by omega)]
    simp [List.getElem?_eq_getElem hj,hjc]
  have hA := benchmark_a_index ha'
  have hC := benchmark_c_index hc'
  omega

/-- Explicit obstruction to the two pumping operations used in Proposition 10.
This is the combinatorial pumping contradiction, not yet a formal DCFL theorem. -/
theorem D_pumping_obstruction (p : ℕ) (u v x y z : List ABC)
    (he : benchmark p=u++v++x++y++z)
    (hne : 0 < v.length+y.length) (hlen : v.length+x.length+y.length≤p) :
    ¬ (D (u++x++z) ∧ D (u++v++v++x++y++y++z)) := by
  rintro ⟨hdown,hup⟩
  have ⟨hca,hcc⟩ := counts_benchmark p
  have hb := counts_benchmark p
  rw [he] at hb
  simp only [List.count_append] at hb
  have hd := counts_D hdown
  have hu := counts_D hup
  simp only [List.count_append] at hd hu
  have hbalance : v.count a+y.count a=v.count b+y.count b := by omega
  by_cases hpos : 0<v.count a+y.count a
  · have ha : a∈v++x++y := by
      rw [←List.count_pos_iff]
      simp only [List.count_append]
      omega
    have hzero := window_no_both (u:=u) (s:=v++x++y) (z:=z)
      (by simpa [List.append_assoc] using he) (by simpa [List.length_append,Nat.add_assoc] using hlen) ha
    rw [←List.count_eq_zero] at hzero
    simp only [List.count_append] at hzero
    omega
  · have hv := countABC_sum v
    have hy := countABC_sum y
    omega

end ClickomaniaPumping

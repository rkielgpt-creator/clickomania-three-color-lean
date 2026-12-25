module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Push

@[expose] public section

/-! A fan in any ordered noncrossing graph with high degree at bad vertices. -/
namespace SameGame.Fan

abbrev Edges := ℕ → ℕ → Prop

/-- Undirected simple graph on the positions 0 through n-1, with no
alternating endpoints of two edges. -/
structure Plane (n : ℕ) (R : Edges) : Prop where
  bounds : ∀ {x y}, R x y → x < n ∧ y < n ∧ x ≠ y
  symm : ∀ {x y}, R x y → R y x
  nc : ∀ {i j k l}, R i k → R j l → i < j → j < k → k < l → False

def Leaf (R : Edges) (x y : ℕ) : Prop := ∀ z, R x z → z = y
def Stars (R : Edges) : Prop := ∀ x y, R x y → Leaf R x y ∨ Leaf R y x

variable {α : Type} {n : ℕ} {R S : Edges} {c : ℕ → α}

theorem Plane.restrict (g : Plane n R) (sub : ∀ i j, S i j → R i j)
    (sym : ∀ i j, S i j → S j i) : Plane n S where
  bounds h := g.bounds (sub _ _ h)
  symm h := sym _ _ h
  nc h k := g.nc (sub _ _ h) (sub _ _ k)

/-- An edge across an interval prevents any strictly interior vertex
from having a neighbor outside the closed interval. -/
theorem Plane.confine (g : Plane n R) {a b x y : ℕ}
    (hab : R a b) (hxy : R x y) (ha : a < x) (hb : x < b) :
    a ≤ y ∧ y ≤ b := by
  constructor
  · by_contra! hy
    exact g.nc (g.symm hxy) hab hy ha hb
  · by_contra! hy
    exact g.nc hab hxy ha hb hy

noncomputable def neighbors (n : ℕ) (R : Edges) (x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (R x)

theorem mem_neighbors (g : Plane n R) {x y : ℕ} : y ∈ neighbors n R x ↔ R x y := by
  classical
  simp only [neighbors, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨(g.bounds h).2.1, h⟩⟩

def Good (R : Edges) (c : ℕ → α) (x : ℕ) : Prop := ∃ y, R x y ∧ c x = c y

private theorem interior_good (g : Plane n R) (good : ℕ → Prop)
    (hex : ∃ v < n, ¬good v) :
    ∃ v < n, ¬good v ∧ ∀ x y, R v x →
      (v < y ∧ y < x ∨ x < y ∧ y < v) → good y := by
  classical
  let bound (v d : ℕ) := ∀ z, R v z → v < z + d ∧ z < v + d
  have avail : ∃ d, ∃ v < n, ¬good v ∧ bound v d := by
    obtain ⟨v, hv, bad⟩ := hex
    refine ⟨n, v, hv, bad, ?_⟩
    intro z hz
    have := (g.bounds hz).2.1
    omega
  obtain ⟨v, hv, bad, hb⟩ := Nat.find_spec avail
  refine ⟨v, hv, bad, ?_⟩
  intro x y he hy
  by_contra hbad
  have h := hb x he
  have hx := (g.bounds he).2.1
  have smaller : bound y (Nat.find avail - 1) := by
    intro z hz
    rcases hy with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have := g.confine he hz h1 h2
      omega
    · have := g.confine (g.symm he) hz h1 h2
      omega
  have := Nat.find_min' avail ⟨y, by omega, hbad, smaller⟩
  omega

/-- In a noncrossing graph where each bad vertex has at least 2t+1
neighbors, one bad vertex has an incident edge spanning t or more of its
neighbors, with every vertex in the open interval good. -/
theorem extract (g : Plane n R) (good : ℕ → Prop) (t : ℕ)
    (hd : ∀ v < n, ¬good v → 2*t + 1 ≤ (neighbors n R v).card)
    (hex : ∃ v < n, ¬good v) :
    ∃ v a b, ¬good v ∧ (v = a ∨ v = b) ∧ a < b ∧ R a b ∧
      (∀ x, a < x → x < b → good x) ∧ ∃ l : List ℕ,
        t ≤ l.length ∧ l.Pairwise (· < ·) ∧ ∀ i ∈ l, a < i ∧ i < b ∧ R v i := by
  classical
  obtain ⟨v, hv, bad, inner⟩ := interior_good g good hex
  let L := (neighbors n R v).filter (· < v)
  let U := (neighbors n R v).filter (v < ·)
  have hdeg := hd v hv bad
  have split : neighbors n R v ⊆ L ∪ U := by
    intro i hi
    have hne := (g.bounds ((mem_neighbors g).mp hi)).2.2
    simp only [L, U, Finset.mem_union, Finset.mem_filter, hi, true_and]
    omega
  have htotal := (Finset.card_le_card split).trans (Finset.card_union_le L U)
  by_cases hL : t < L.card
  · have hl : L.Nonempty := Finset.card_pos.mp (by omega)
    let a := L.min' hl
    obtain ⟨ha,alt⟩ := Finset.mem_filter.mp (L.min'_mem hl)
    have he : R v a := (mem_neighbors g).mp ha
    refine ⟨v,a,v,bad,.inr rfl,alt,g.symm he,fun x h1 h2 => inner a x he (.inr ⟨h1,h2⟩),
      (L.erase a).sort (· ≤ ·), ?_, (Finset.sortedLT_sort _).pairwise, ?_⟩
    · rw [Finset.length_sort, Finset.card_erase_of_mem (L.min'_mem hl)]
      omega
    · intro i hi
      obtain ⟨hne,hi⟩ := Finset.mem_erase.mp ((Finset.mem_sort _).mp hi)
      obtain ⟨hvi,hil⟩ := Finset.mem_filter.mp hi
      exact ⟨lt_of_le_of_ne (L.min'_le i hi) hne.symm, hil, (mem_neighbors g).mp hvi⟩
  · have hu : U.Nonempty := Finset.card_pos.mp (by omega)
    let b := U.max' hu
    obtain ⟨hb,blt⟩ := Finset.mem_filter.mp (U.max'_mem hu)
    have he : R v b := (mem_neighbors g).mp hb
    refine ⟨v,v,b,bad,.inl rfl,blt,he,fun x h1 h2 => inner b x he (.inl ⟨h1,h2⟩),
      (U.erase b).sort (· ≤ ·), ?_, (Finset.sortedLT_sort _).pairwise, ?_⟩
    · rw [Finset.length_sort, Finset.card_erase_of_mem (U.max'_mem hu)]
      omega
    · intro i hi
      obtain ⟨hne,hi⟩ := Finset.mem_erase.mp ((Finset.mem_sort _).mp hi)
      obtain ⟨hvi,hil⟩ := Finset.mem_filter.mp hi
      exact ⟨hil, lt_of_le_of_ne (U.le_max' i hi) hne, (mem_neighbors g).mp hvi⟩

end SameGame.Fan

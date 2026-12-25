module

public import SameGame.Certificate
public import SameGame.Fan

@[expose] public section

/-! A certificate gives actual maximal-run wins, on the word and on
closed or open intervals between suitable members of a block. -/
namespace SameGame
open Fan
variable {α : Type} {R : Edges} {w : List α} {i j : ℕ}

theorem Cover.plane (g : Cover w R) : Plane w.length R :=
  ⟨g.bounds, g.symm, g.nc⟩

theorem Cover.slice (g : Cover w R) (lo hi : ℕ) (hb : hi ≤ w.length)
    (hs : ∀ x, lo ≤ x → x < hi → ∃ y, lo ≤ y ∧ y < hi ∧ R x y) :
    Win ((w.drop lo).take (hi-lo)) := by
  by_cases hem : lo < hi
  case neg =>
    rw [Nat.sub_eq_zero_of_le (by omega), List.take_zero]
    exact .nil
  let c : ℕ → α := fun x => (w[x]?).getD (w[lo]'(by omega))
  let H : Edges := fun x y => R x y ∧ lo ≤ x ∧ x < hi ∧ lo ≤ y ∧ y < hi
  have hp : Plane w.length H := g.plane.restrict (fun _ _ e => e.1)
    (fun _ _ e => ⟨g.symm e.1,e.2.2.2.1,e.2.2.2.2,e.2.1,e.2.2.1⟩)
  obtain ⟨S,sg,st,sub,full⟩ := star_cover hp
  have eq : ∀ x y, S x y → c x = c y := by
    intro x y h
    unfold c
    rw [g.mono (sub x y h).1]
  have he : (w.drop lo).take (hi-lo) = (List.range' lo (hi-lo)).map c := by
    apply List.ext_getElem
    · simp; omega
    · intro x hx hx'
      simp only [List.length_map,List.length_range'] at hx'
      rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range', one_mul]
      simp [c, List.getElem?_eq_getElem (show lo+x < w.length by omega)]
  rw [he]
  refine win_sorted sg st eq _ (List.pairwise_lt_range' 1) ?_
  intro x hx
  rw [List.mem_range'_1] at hx
  obtain ⟨y,hy,hy',he'⟩ := hs x hx.1 (by omega)
  obtain ⟨z,hz⟩ := full x y ⟨he', hx.1, by omega, hy, hy'⟩
  obtain ⟨_,_,_,hz₁,hz₂⟩ := sub x z hz
  exact ⟨z, List.mem_range'_1.mpr ⟨hz₁,by omega⟩,hz⟩

theorem Cover.win (g : Cover w R) : Win w := by
  have h := g.slice 0 w.length le_rfl (by
    intro x _ hx
    obtain ⟨y,hy⟩ := g.total x hx
    exact ⟨y,Nat.zero_le y,(g.bounds hy).2.1,hy⟩)
  simpa using h

theorem win_iff_cover (w : List α) : Win w ↔ ∃ R, Cover w R :=
  ⟨Win.cover, fun ⟨_,g⟩ => g.win⟩

theorem Cover.closed_interval (g : Cover w R) (hij : i < j) (h : R i j) :
    Win ((w.drop i).take (j+1-i)) := by
  apply g.slice _ _ (g.bounds h).2.1
  intro x hx hx'
  by_cases eq : i = x
  · subst x; exact ⟨j,hij.le,by omega,h⟩
  by_cases eq' : j = x
  · subst x; exact ⟨i,le_rfl,by omega,g.symm h⟩
  obtain ⟨y,hy⟩ := g.total x (lt_of_lt_of_le hx' (g.bounds h).2.1)
  obtain ⟨l,r⟩ := g.plane.confine h hy (by omega) (by omega)
  exact ⟨y,l,by omega,hy⟩

theorem Cover.gap (g : Cover w R) (_hij : i < j) (h : R i j)
    (next : ∀ k, i < k → k < j → ¬ R i k) :
    Win ((w.drop (i+1)).take (j-(i+1))) := by
  apply g.slice _ _ (g.bounds h).2.1.le
  intro x hx hx'
  obtain ⟨y,hy⟩ := g.total x (lt_trans hx' (g.bounds h).2.1)
  obtain ⟨l,r⟩ := g.plane.confine h hy hx hx'
  have ni : y ≠ i := by rintro rfl; exact next x hx hx' (g.symm hy)
  have nj : y ≠ j := by
    rintro rfl
    exact next x hx hx' (g.block h (g.symm hy) (by omega))
  exact ⟨y,by omega,by omega,hy⟩

end SameGame

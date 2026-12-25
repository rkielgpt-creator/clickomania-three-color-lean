module

public import SameGame.Game
public import SameGame.Extract

@[expose] public section

/-!
# Noncrossing graphs and adjacent winning pieces

This file proves the fan argument in Lemma 11 using a linear cut of the
circle. We use the actual maximal-run game. A shortest edge in a saturated
noncrossing graph joins adjacent letters. A minimal edge cover lets one
delete both letters or undo the doubling of a single letter.

For the fan, choose a bad vertex minimizing the greatest distance to a
neighbor. No edge incident to this vertex can straddle another bad vertex.
A large fan on one side then provides many cuts at which no selected edge
passes from one side to the other.
-/

namespace SameGame.Fan

variable {α : Type} {n : ℕ} {R S : Edges} {c : ℕ → α}

private noncomputable def edges (n : ℕ) (R : Edges) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range n) ×ˢ (Finset.range n)).filter (fun e => R e.1 e.2)

private theorem mem_edges (g : Plane n R) (x y : ℕ) :
    (x, y) ∈ edges n R ↔ R x y := by
  classical
  simp only [edges, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨⟨(g.bounds h).1, (g.bounds h).2.1⟩, h⟩⟩

/-- A minimal edge cover of all nonisolated vertices is a star forest. -/
theorem star_cover (g : Plane n R) :
    ∃ S : Edges, Plane n S ∧ Stars S ∧ (∀ i j, S i j → R i j) ∧
      ∀ i j, R i j → ∃ k, S i k := by
  classical
  let ok (S : Edges) := Plane n S ∧ (∀ i j, S i j → R i j) ∧
    ∀ i j, R i j → ∃ k, S i k
  have avail : ∃ d, ∃ S, ok S ∧ (edges n S).card = d :=
    ⟨_, R, ⟨g, fun _ _ h => h, fun _ j h => ⟨j, h⟩⟩, rfl⟩
  obtain ⟨S, ⟨gs, sub, keep⟩, hmin⟩ := Nat.find_spec avail
  refine ⟨S, gs, ?_, sub, keep⟩
  intro x y hxy
  by_contra! hh
  unfold Leaf at hh
  push_neg at hh
  obtain ⟨⟨a, hxa, hay⟩, ⟨b, hyb, hbx⟩⟩ := hh
  let T : Edges := fun i j => S i j ∧ ¬(i = x ∧ j = y) ∧ ¬(i = y ∧ j = x)
  have hne := (gs.bounds hxy).2.2
  have subT : ∀ i j, T i j → S i j := fun _ _ h => h.1
  have gt : Plane n T := gs.restrict subT (by
    rintro i j ⟨h,h1,h2⟩
    exact ⟨gs.symm h, fun e => h2 e.symm, fun e => h1 e.symm⟩)
  have okT : ok T := by
    refine ⟨gt, fun i j h => sub i j h.1, ?_⟩
    intro i j h
    by_cases h1 : i = x
    · subst i
      exact ⟨a, hxa, fun he => hay he.2, fun he => hne he.1⟩
    by_cases h2 : i = y
    · subst i
      exact ⟨b, hyb, fun he => hne he.1.symm, fun he => hbx he.2⟩
    obtain ⟨k, hk⟩ := keep i j h
    exact ⟨k, hk, fun he => h1 he.1, fun he => h2 he.1⟩
  have less : edges n T ⊂ edges n S := by
    apply Finset.ssubset_def.mpr
    constructor
    · rintro ⟨i,j⟩ h
      exact (mem_edges gs i j).2 (subT i j ((mem_edges gt i j).1 h))
    · intro hin
      have ht := (mem_edges gt x y).1 (hin ((mem_edges gs x y).2 hxy))
      exact ht.2.1 ⟨rfl, rfl⟩
  have low := Nat.find_min' avail ⟨T, okT, rfl⟩
  exact (Nat.not_le_of_gt (Finset.card_lt_card less)) (hmin ▸ low)

def Saturated (R : Edges) (l : List ℕ) : Prop := ∀ i ∈ l, ∃ j ∈ l, R i j

/-- Two endpoints of a shortest edge are consecutive in any sorted
saturated list. -/
private theorem shortest_edge (g : Plane n R) (l : List ℕ) (hne : l ≠ [])
    (hs : Saturated R l) :
    ∃ a ∈ l, ∃ b ∈ l, a < b ∧ R a b ∧ ∀ z ∈ l, a < z → z < b → False := by
  classical
  have avail : ∃ d, ∃ a ∈ l, ∃ b ∈ l, a < b ∧ R a b ∧ b - a = d := by
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil l hne
    obtain ⟨j, hj, he⟩ := hs i hi
    rcases Nat.lt_or_gt_of_ne (g.bounds he).2.2 with h | h
    · exact ⟨_, i, hi, j, hj, h, he, rfl⟩
    · exact ⟨_, j, hj, i, hi, h, g.symm he, rfl⟩
  obtain ⟨a, ha, b, hb, hab, he, hd⟩ := Nat.find_spec avail
  refine ⟨a, ha, b, hb, hab, he, ?_⟩
  intro z hz haz hzb
  obtain ⟨y, hy, hyz⟩ := hs z hz
  have bounds := g.confine he hyz haz hzb
  rcases Nat.lt_or_gt_of_ne (g.bounds hyz).2.2 with h | h
  · have := Nat.find_min' avail ⟨z, hz, y, hy, h, hyz, rfl⟩
    omega
  · have := Nat.find_min' avail ⟨y, hy, z, hz, h, g.symm hyz, rfl⟩
    omega

private theorem split_edge {l : List ℕ} (hl : l.Pairwise (· < ·))
    {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a < b)
    (hn : ∀ z ∈ l, a < z → z < b → False) :
    ∃ u v, l = u ++ a :: b :: v := by
  obtain ⟨u, t, rfl⟩ := List.mem_iff_append.mp ha
  have ht := List.pairwise_append.mp hl
  have htb : b ∈ t := by
    rcases List.mem_append.mp hb with hu | h
    · have := ht.2.2 b hu a (by simp)
      omega
    · exact (List.mem_cons.mp h).resolve_left (Nat.ne_of_gt hab)
  cases t with
  | nil => simp at htb
  | cons z t =>
    rcases List.mem_cons.mp htb with he | he
    · subst z
      exact ⟨u, t, rfl⟩
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp ht.2.1
    exact False.elim (hn z (by simp) (h1 z (by simp))
      ((List.pairwise_cons.mp h2).1 b he))

private theorem shrink {u v : List ℕ} {a b : ℕ} (g : Plane n R)
    (sg : Stars R) (he : R a b) (hl : (u ++ a :: b :: v).Pairwise (· < ·))
    (hs : Saturated R (u ++ a :: b :: v)) :
    Saturated R (u ++ v) ∨ Saturated R (u ++ a :: v) ∨ Saturated R (u ++ b :: v) := by
  obtain ⟨_, ht, hp⟩ := List.pairwise_append.mp hl
  obtain ⟨ha, ht⟩ := List.pairwise_cons.mp ht
  obtain ⟨hb, _⟩ := List.pairwise_cons.mp ht
  have hna : a ∉ u ++ v := by
    intro h
    rcases List.mem_append.mp h with hm | hm
    · exact (Nat.lt_irrefl a) (hp a hm a (by simp))
    · exact (Nat.lt_irrefl a) (ha a (by simp [hm]))
  have hnb : b ∉ u ++ v := by
    intro h
    rcases List.mem_append.mp h with hm | hm
    · exact (Nat.lt_irrefl b) (hp b hm b (by simp))
    · exact (Nat.lt_irrefl b) (hb b hm)
  have aux : ∀ i ∈ u ++ v, (∃ j ∈ u ++ v, R i j) ∨ R i a ∨ R i b := by
    intro i hi
    obtain ⟨j, hj, e⟩ := hs i (by simp at hi ⊢; tauto)
    simp only [List.mem_append, List.mem_cons] at hj
    rcases hj with h | rfl | rfl | h
    · exact .inl ⟨j, by simp [h], e⟩
    · exact .inr (.inl e)
    · exact .inr (.inr e)
    · exact .inl ⟨j, by simp [h], e⟩
  have keep {x y : ℕ} (hy : Leaf R y x) (ex : ∃ j ∈ u ++ v, R x j)
      (hrest : ∀ i ∈ u ++ v, (∃ j ∈ u ++ v, R i j) ∨ R i x ∨ R i y) :
      Saturated R (u ++ x :: v) := by
    intro i hi
    have insert (j) (hj : j ∈ u ++ v) : j ∈ u ++ x :: v := by
      simp at hj ⊢
      tauto
    by_cases hi' : i = x
    · subst i
      obtain ⟨j, hj, e⟩ := ex
      exact ⟨j, insert _ hj, e⟩
    rcases hrest i (by simp at hi ⊢; tauto) with ⟨j,hj,e⟩ | e | e
    · exact ⟨j, insert _ hj, e⟩
    · exact ⟨x, by simp, e⟩
    · exact False.elim (hi' (hy i (g.symm e)))
  by_cases e1 : ∃ j ∈ u ++ v, R a j
  · have leaf : Leaf R b a := by
      apply (sg a b he).resolve_left
      intro h
      obtain ⟨j,hj,e⟩ := e1
      exact hnb (h j e ▸ hj)
    exact .inr (.inl (keep leaf e1 aux))
  by_cases e2 : ∃ j ∈ u ++ v, R b j
  · have leaf : Leaf R a b := by
      apply (sg a b he).resolve_right
      intro h
      obtain ⟨j,hj,e⟩ := e2
      exact hna (h j e ▸ hj)
    exact .inr (.inr (keep leaf e2 (fun i hi => (aux i hi).imp_right Or.symm)))
  left
  intro i hi
  rcases aux i hi with h | h | h
  · exact h
  · exact False.elim (e1 ⟨i, hi, g.symm h⟩)
  · exact False.elim (e2 ⟨i, hi, g.symm h⟩)

/-- A saturated noncrossing star forest whose edges join equal colors
certifies a legal win. -/
theorem win_sorted (g : Plane n R) (sg : Stars R)
    (heq : ∀ i j, R i j → c i = c j) (l : List ℕ)
    (hl : l.Pairwise (· < ·)) (hs : Saturated R l) : Win (l.map c) := by
  generalize hn : l.length = k
  induction k using Nat.strong_induction_on generalizing l with
  | ind k ih =>
    by_cases hem : l = []
    · subst l
      exact .nil
    obtain ⟨a, ha, b, hb, hab, he, hgap⟩ := shortest_edge g l hem hs
    obtain ⟨u,v,rfl⟩ := split_edge hl ha hb hab hgap
    have hcolor := heq a b he
    have hup (x : ℕ) (h : Win ((u ++ x :: v).map c)) :
        Win (u.map c ++ c x :: c x :: v.map c) := by
      obtain ⟨_, ht⟩ := h.play
      exact (ht.duplicate (u.map c) (v.map c) (c x) (by simp)).win
    simp only [List.length_append, List.length_cons] at hn
    rcases shrink g sg he hl hs with h | h | h
    · have hw := ih (u ++ v).length (by simp; omega) (u ++ v)
        (hl.sublist (((List.Sublist.refl v).cons b |>.cons a).append_left u)) h rfl
      obtain ⟨m, hm⟩ := hw.play
      rw [List.map_append] at hm
      simpa [hcolor, List.replicate_succ] using
        (Play.step (u.map c) (v.map c) (c a) 0 hm).win
    · have hw := ih (u ++ a :: v).length (by simp; omega) (u ++ a :: v)
        (hl.sublist (((List.Sublist.refl v).cons b |>.cons₂ a).append_left u)) h rfl
      simpa [hcolor] using hup a hw
    · have hw := ih (u ++ b :: v).length (by simp; omega) (u ++ b :: v)
        (hl.sublist (((List.Sublist.refl (b :: v)).cons a).append_left u)) h rfl
      simpa [hcolor] using hup b hw

/-- No edge strictly straddles a particular vertex. -/
def Gap (R : Edges) (u : ℕ) : Prop :=
  ∀ x y, R x y → x < u → u < y → False

/-- A permitted cut is indexed by the first position to its right. -/
def Cut (R : Edges) (z : ℕ) : Prop :=
  ∀ x y, R x y → x < z → z ≤ y → False

/-- For any two fan neighbors u < w, a cut is possible somewhere
from just before u to just after w. If u itself has contacts both ways,
it is the center of a star and we cut just after its last leaf. -/
private theorem two_gaps (g : Plane n R) (sg : Stars R) {u w : ℕ}
    (hu : Gap R u) (hw : Gap R w) (huw : u < w) :
    ∃ z, u ≤ z ∧ z ≤ w + 1 ∧ Cut R z := by
  classical
  by_cases hl : Cut R u
  · exact ⟨u, le_rfl, by omega, hl⟩
  by_cases hr : Cut R (u + 1)
  · exact ⟨u + 1, by omega, by omega, hr⟩
  unfold Cut at hl hr
  push_neg at hl hr
  obtain ⟨x, x', e1, hx, hx', _⟩ := hl
  obtain ⟨y', y, e2, hy', hy, _⟩ := hr
  have hx'e : x' = u := by
    by_contra! h
    exact hu x x' e1 hx (by omega)
  have hy'e : y' = u := by
    by_contra! h
    exact hu y' y e2 (by omega) hy
  subst x' y'
  have hne : (neighbors n R u).Nonempty := ⟨y, (mem_neighbors g).mpr e2⟩
  let z := (neighbors n R u).max' hne
  have he : R u z := (mem_neighbors g).mp (Finset.max'_mem _ hne)
  have top (k) (h : R u k) : k ≤ z :=
    Finset.le_max' _ k ((mem_neighbors g).mpr h)
  have huz : u < z := Nat.lt_of_lt_of_le hy (top y e2)
  have hzw : z ≤ w := by
    by_contra! h
    exact hw u z he huw (by omega)
  have leaf : Leaf R z u := by
    apply (sg u z he).resolve_left
    intro h
    have := h x (g.symm e1)
    omega
  refine ⟨z+1, by omega, by omega, ?_⟩
  intro i j hij hi hj
  rcases Nat.lt_trichotomy i u with h | h | h
  · exact hu i j hij h (by omega)
  · subst i
    have := top j hij
    omega
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | h'
    · exact g.nc he hij h h' hj
    · subst i
      have := leaf j hij
      omega

/-- Three successive neighbors suffice for one cut. The third one
is reserved to separate that cut from all subsequent ones. -/
private theorem many_cuts (g : Plane n R) (sg : Stars R) (k : ℕ)
    (a b : ℕ) (l : List ℕ) (hs : l.Pairwise (· < ·))
    (hgap : ∀ i ∈ l, a ≤ i ∧ i < b ∧ Gap R i) (hlen : 3 * k ≤ l.length) :
    ∃ cuts : List ℕ, cuts.length = k ∧ cuts.Pairwise (· < ·) ∧
      ∀ i ∈ cuts, a ≤ i ∧ i < b ∧ Cut R i := by
  induction k generalizing a l with
  | zero => exact ⟨[], rfl, by simp, by simp⟩
  | succ k ih =>
    obtain _ | ⟨x, _ | ⟨y, _ | ⟨z,t⟩⟩⟩ := l <;>
      simp only [List.length_nil, List.length_cons] at hlen
    · omega
    · omega
    · omega
    obtain ⟨hxy, hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hyz, hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hz, hs⟩ := List.pairwise_cons.mp hs
    have hxy' := hxy y (by simp)
    have hyz' := hyz z (by simp)
    obtain ⟨ha, _, h1⟩ := hgap x (by simp)
    obtain ⟨_, _, h2⟩ := hgap y (by simp)
    obtain ⟨_, hb, _⟩ := hgap z (by simp)
    obtain ⟨q, hq1, hq2, hc⟩ := two_gaps g sg h1 h2 hxy'
    have hrest : ∀ i ∈ t, z + 1 ≤ i ∧ i < b ∧ Gap R i := by
      intro i hi
      exact ⟨hz i hi, (hgap i (by simp [hi])).2⟩
    obtain ⟨cs, hlen, hsorted, hc'⟩ := ih (z+1) t hs hrest (by omega)
    refine ⟨q :: cs, by simp [hlen], List.pairwise_cons.mpr ⟨?_, hsorted⟩, ?_⟩
    · intro i hi
      have := (hc' i hi).1
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨by omega, by omega, hc⟩
      · obtain ⟨hi1, hi2⟩ := hc' i hi
        exact ⟨by omega, hi2⟩

def interval (c : ℕ → α) (i j : ℕ) : List α :=
  (List.range' i (j - i)).map c

theorem interval_length (c : ℕ → α) (i j : ℕ) : (interval c i j).length = j - i := by
  simp [interval]

theorem split_interval (c : ℕ → α) {i j k : ℕ} (h1 : i ≤ j) (h2 : j ≤ k) :
    interval c i k = interval c i j ++ interval c j k := by
  have h := List.range'_append (s := i) (step := 1) (m := j-i) (n := k-j)
  rw [one_mul, Nat.add_sub_of_le h1, show j-i+(k-j)=k-i by omega] at h
  unfold interval
  rw [← List.map_append, h]

private theorem win_interval (g : Plane n R) (sg : Stars R)
    (heq : ∀ i j, R i j → c i = c j) {a b : ℕ}
    (hab : a ≤ b) (ha : Cut R a) (hb : Cut R b)
    (h : ∀ i, a ≤ i → i < b → ∃ j, R i j) : Win (interval c a b) := by
  refine win_sorted g sg heq _ ((List.sortedLT_range' _ _ (by decide)).pairwise) ?_
  intro i hi
  rw [List.mem_range'_1] at hi
  obtain ⟨j, e⟩ := h i hi.1 (by omega)
  refine ⟨j, List.mem_range'_1.mpr ?_, e⟩
  constructor
  · by_contra! hj
    exact ha j i (g.symm e) hj hi.1
  · by_contra! hj
    exact hb i j e (by omega) (by omega)

/-- A consecutive chain occurs in an ordinary linear substring of w. -/
def Chain (w : List α) (k : ℕ) : Prop :=
  ∃ (u v : List α) (ps : List (List α)), w = u ++ ps.flatten ++ v ∧
    ps.length = k ∧ ∀ x ∈ ps, x ≠ [] ∧ Win x

private theorem pieces (g : Plane n R) (sg : Stars R)
    (heq : ∀ i j, R i j → c i = c j) (a b : ℕ)
    (hs : ∀ i, a < i → i < b → ∃ j, R i j)
    (x : ℕ) (xs : List ℕ) (hl : (x :: xs).Pairwise (· < ·))
    (hc : ∀ i ∈ x :: xs, a < i ∧ i ≤ b ∧ Cut R i) :
    ∃ y, x ≤ y ∧ y ≤ b ∧ ∃ ps : List (List α),
      interval c x y = ps.flatten ∧ ps.length = xs.length ∧ ∀ u ∈ ps, u ≠ [] ∧ Win u := by
  induction xs generalizing x with
  | nil =>
    exact ⟨x, le_rfl, (hc x (by simp)).2.1, [], by simp [interval], rfl, by simp⟩
  | cons z zs ih =>
    obtain ⟨hlt, ht⟩ := List.pairwise_cons.mp hl
    obtain ⟨y, hzy, hyb, ps, hw, hlen, hwin⟩ :=
      ih z ht (fun i hi => hc i (List.mem_cons_of_mem x hi))
    have hlxz := hlt z (by simp)
    obtain ⟨hax, _, hcx⟩ := hc x (by simp)
    obtain ⟨_, hzb, hcz⟩ := hc z (by simp)
    have hp : Win (interval c x z) :=
      win_interval g sg heq hlxz.le hcx hcz
        (fun i hi hi' => hs i (hax.trans_le hi) (hi'.trans_le hzb))
    refine ⟨y, hlxz.le.trans hzy, hyb, interval c x z :: ps, ?_, ?_, ?_⟩
    · rw [split_interval c hlxz.le hzy, hw, List.flatten_cons]
    · simp [hlen]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · refine ⟨?_, hp⟩
        intro hh
        have := interval_length c x z
        rw [hh, List.length_nil] at this
        omega
      · exact hwin u hu

private theorem chain_of_cuts (g : Plane n R) (sg : Stars R)
    (heq : ∀ i j, R i j → c i = c j) {a b k : ℕ} (hb : b ≤ n)
    (hs : ∀ i, a < i → i < b → ∃ j, R i j)
    (cuts : List ℕ) (hlen : cuts.length = k + 1) (hl : cuts.Pairwise (· < ·))
    (hc : ∀ i ∈ cuts, a < i ∧ i ≤ b ∧ Cut R i) : Chain (interval c 0 n) k := by
  cases cuts with
  | nil => simp at hlen
  | cons x xs =>
    obtain ⟨y, hxy, hyb, ps, hw, hp, hwins⟩ := pieces g sg heq a b hs x xs hl hc
    refine ⟨interval c 0 x, interval c y n, ps, ?_, ?_, hwins⟩
    · rw [split_interval c (Nat.zero_le y) (hyb.trans hb),
          split_interval c (Nat.zero_le x) hxy, hw]
    · simpa [hp] using hlen

/-- If every occurrence has a neighbor of the same color, the
corresponding word wins. -/
theorem all_good_win (g : Plane n R) (hgood : ∀ i < n, Good R c i) :
    Win (interval c 0 n) := by
  let E : Edges := fun i j => R i j ∧ c i = c j
  have ge : Plane n E := g.restrict (fun _ _ h => h.1)
    (fun _ _ h => ⟨g.symm h.1, h.2.symm⟩)
  obtain ⟨S, gs, star, sub, keep⟩ := star_cover ge
  refine win_sorted gs star (fun i j h => (sub i j h).2) _
    ((List.sortedLT_range' _ _ (by decide)).pairwise) ?_
  intro i hi
  have him : i < n := by simpa [List.mem_range'_1] using hi
  obtain ⟨j, hij, hc⟩ := hgood i him
  obtain ⟨k, hk⟩ := keep i j ⟨hij,hc⟩
  exact ⟨k, by simpa [List.mem_range'_1] using (gs.bounds hk).2.1, hk⟩

/-- For a high-degree bad occurrence, find a consecutive chain of at
least K+1 nonempty winners. The chain lies strictly inside an edge of
the original graph. -/
theorem bad_chain (g : Plane n R) (K : ℕ)
    (hd : ∀ i < n, ¬Good R c i → 6 * K + 9 ≤ (neighbors n R i).card)
    (bad : ∃ i < n, ¬Good R c i) : Chain (interval c 0 n) (K + 1) := by
  obtain ⟨v,a,b,hbad,hv,hab,he,hgood,l,hlen,hl,hfan⟩ :=
    extract g (Good R c) (3*K+4) (by
      intro i hi h
      have := hd i hi h
      omega) bad
  -- Retain only equal-color edges in the closed interval. No interior
  -- vertex loses all its equal-color contacts, by noncrossing.
  let E : Edges := fun i j => R i j ∧ c i = c j ∧ a ≤ i ∧ i ≤ b ∧ a ≤ j ∧ j ≤ b
  have ge : Plane n E := g.restrict (fun _ _ h => h.1) (by
    rintro i j ⟨h,hc,h1,h2,h3,h4⟩
    exact ⟨g.symm h, hc.symm, h3,h4,h1,h2⟩)
  obtain ⟨S, gs, star, sub, keep⟩ := star_cover ge
  have eqc : ∀ i j, S i j → c i = c j := fun i j h => (sub i j h).2.1
  have hs : ∀ i, a < i → i < b → ∃ j, S i j := by
    intro i hi hi'
    obtain ⟨j,hij,hc⟩ := hgood i hi hi'
    exact keep i j ⟨hij,hc,hi.le,hi'.le,g.confine he hij hi hi'⟩
  have isolated (i) (hi : S v i) : False :=
    hbad ⟨i, (sub v i hi).1, eqc v i hi⟩
  have gaps : ∀ u ∈ l, a < u ∧ u < b ∧ Gap S u := by
    intro u hu
    obtain ⟨h1,h2,hvu⟩ := hfan u hu
    refine ⟨h1, h2, ?_⟩
    intro i j hij hi hj
    obtain ⟨hr, _, hi', _, _, hj'⟩ := sub i j hij
    rcases hv with rfl | rfl
    · rcases Nat.eq_or_lt_of_le hi' with rfl | h
      · exact isolated _ hij
      · exact g.nc hvu hr h hi hj
    · rcases Nat.eq_or_lt_of_le hj' with rfl | h
      · exact isolated _ (gs.symm hij)
      · exact g.nc hr (g.symm hvu) hi hj h
  -- Reserve the first neighbor and take triples from the remaining ones.
  obtain _ | ⟨u,l⟩ := l
  · simp at hlen
  obtain ⟨hul, hl⟩ := List.pairwise_cons.mp hl
  have hau := (gaps u (by simp)).1
  have tail : ∀ i ∈ l, a+2 ≤ i ∧ i < b ∧ Gap S i := by
    intro i hi
    have := hul i hi
    exact ⟨by omega, (gaps i (List.mem_cons_of_mem _ hi)).2⟩
  obtain ⟨cs, hcs, hsorted, hc⟩ :=
    many_cuts gs star (K+1) (a+2) b l hl tail
      (by rw [List.length_cons] at hlen; omega)
  have bound := (g.bounds he).2.1.le
  -- The isolated bad endpoint provides one further cut on its side.
  rcases hv with hv | hv
  · have cut : Cut S (a + 1) := by
      intro i j h h1 _
      have hi := (sub i j h).2.2.1
      have : i = v := by omega
      subst i
      exact isolated j h
    refine chain_of_cuts gs star eqc bound hs ((a+1) :: cs) (by simp [hcs]) ?_ ?_
    · exact List.pairwise_cons.mpr ⟨fun i hi => (hc i hi).1, hsorted⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨by omega, by omega, cut⟩
      · obtain ⟨h1,h2,h3⟩ := hc i hi
        exact ⟨by omega, h2.le, h3⟩
  · have cut : Cut S b := by
      intro i j h _ h2
      have hj := (sub i j h).2.2.2.2.2
      have : j = v := by omega
      subst j
      exact isolated i (gs.symm h)
    refine chain_of_cuts gs star eqc bound hs (cs ++ [b]) (by simp [hcs]) ?_ ?_
    · refine List.pairwise_append.mpr ⟨hsorted, by simp, ?_⟩
      intro i hi j hj
      obtain rfl := List.mem_singleton.mp hj
      exact (hc i hi).2.1
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨h1,h2,h3⟩ := hc i hi
        exact ⟨by omega, h2.le, h3⟩
      · obtain rfl := List.mem_singleton.mp hi
        exact ⟨hab, le_rfl, cut⟩

private theorem recover_word (w : List α) (x : α) :
    interval (fun i => w[i]?.getD x) 0 w.length = w := by
  apply List.ext_getElem
  · simp [interval]
  · intro i _ hi
    simp [interval, List.getElem_range', List.getElem?_eq_getElem hi]

private theorem lift_good (w : List α) (x : α) (g : Plane w.length R) (i : ℕ)
    (hi : Good R (fun j => w[j]?.getD x) i) :
    Good R (fun j => w[j]?) i := by
  obtain ⟨j, e, he⟩ := hi
  obtain ⟨h1, h2, _⟩ := g.bounds e
  refine ⟨j,e,?_⟩
  simp only [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some, Option.some.injEq] at he ⊢
  exact he

/-- Fan implication of Lemma 11. The alternative to a win is a literal
linear substring that splits into more than K adjacent nonempty winners.
The graph is on all positions of w. -/
theorem win_or_chain (w : List α) (K : ℕ) (g : Plane w.length R)
    (hd : ∀ x < w.length, ¬Good R (fun i => w[i]?) x →
      6*K + 9 ≤ (neighbors w.length R x).card) :
    Win w ∨ ∃ ps : List (List α), K < ps.length ∧
      (∀ z ∈ ps, 0 < z.length ∧ Win z) ∧ ps.flatten <:+: w := by
  classical
  by_cases h : w = []
  · subst w
    exact .inl .nil
  obtain ⟨x, _⟩ := List.exists_mem_of_ne_nil w h
  let col (i : ℕ) : α := w[i]?.getD x
  have heq : interval col 0 w.length = w := recover_word w x
  by_cases hgood : ∀ i < w.length, Good R col i
  · left
    have := all_good_win g hgood
    rwa [heq] at this
  push_neg at hgood
  have hdeg : ∀ i < w.length, ¬Good R col i → 6*K+9 ≤ (neighbors w.length R i).card := by
    intro i hi hbad
    apply hd i hi
    rintro ⟨j, e, hc⟩
    exact hbad ⟨j, e, congrArg (fun o : Option α => o.getD x) hc⟩
  have hch := bad_chain g K hdeg hgood
  rw [heq] at hch
  obtain ⟨u,v,ps,e,hlen,hw⟩ := hch
  right
  exact ⟨ps, by omega, fun z hz =>
    ⟨List.length_pos_iff.mpr (hw z hz).1, (hw z hz).2⟩, u, v, e.symm⟩

end SameGame.Fan

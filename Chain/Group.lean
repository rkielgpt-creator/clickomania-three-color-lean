module

public import Chain.Defs
public import Chain.OneFires


@[expose] public section

/-!
# Chain bound, part 8: one full group (Lemma 4 on explicit positions)

19 December 2026. Mathlib-free.

`GChain st gl f` : the gadgets `gl` (pairs (offset, |y|)) follow one another
from `st`, and `f` is the position after the last one.
`GroupOK` : what the concrete word provides for a full group inside `I`.
`group_result` : exactly one gadget fires; every position of the group is a
letter of its rule word or lies in a closed interval disjoint from that word.
-/
namespace SameGame.Chain
open List

def GChain : Nat → List (Nat × Nat) → Nat → Prop
  | st, [], f => st = f
  | st, (o, m) :: r, f => o = st ∧ GChain (o + 4 * m + 14) r f

theorem gchain_le {st f : Nat} {gl : List (Nat × Nat)} (h : GChain st gl f) : st ≤ f := by
  induction gl generalizing st with
  | nil => exact Nat.le_of_eq h
  | cons p r ih => obtain ⟨o, m⟩ := p; have := ih h.2; have := h.1; omega

theorem gchain_mem {st f : Nat} {gl : List (Nat × Nat)} (h : GChain st gl f) :
    ∀ p ∈ gl, st ≤ p.1 ∧ p.1 + 4 * p.2 + 14 ≤ f := by
  induction gl generalizing st with
  | nil => intro p hp; cases hp
  | cons q r ih =>
    obtain ⟨o, m⟩ := q
    intro p hp
    rcases mem_cons.mp hp with e | e
    · subst e; have := gchain_le h.2; have := h.1; exact ⟨by omega, by omega⟩
    · have := ih h.2 p e; have := h.1; omega

theorem gchain_cover {st f : Nat} {gl : List (Nat × Nat)} (h : GChain st gl f)
    {z : Nat} (h1 : st ≤ z) (h2 : z < f) : ∃ p ∈ gl, p.1 ≤ z ∧ z < p.1 + 4 * p.2 + 14 := by
  induction gl generalizing st with
  | nil => have : st = f := h; omega
  | cons q r ih =>
    obtain ⟨o, m⟩ := q
    have := h.1
    by_cases e : z < o + 4 * m + 14
    · exact ⟨(o, m), by simp, by simp; omega, e⟩
    · obtain ⟨p, hp, hz⟩ := ih h.2 (by omega)
      exact ⟨p, by simp [hp], hz⟩

theorem gchain_disj {st f : Nat} {gl : List (Nat × Nat)} (h : GChain st gl f) :
    ∀ p ∈ gl, ∀ q ∈ gl, p = q ∨ p.1 + 4 * p.2 + 14 ≤ q.1 ∨ q.1 + 4 * q.2 + 14 ≤ p.1 := by
  induction gl generalizing st with
  | nil => intro p hp; cases hp
  | cons a r ih =>
    obtain ⟨o, m⟩ := a
    intro p hp q hq
    rcases mem_cons.mp hp with e | e <;> rcases mem_cons.mp hq with e' | e'
    · exact .inl (e.trans e'.symm)
    · subst e; have := (gchain_mem h.2 q e').1; exact .inr (.inl (by simpa using this))
    · subst e'; have := (gchain_mem h.2 p e).1; exact .inr (.inr (by simpa using this))
    · exact ih h.2 p e q e'

variable {α : Type}

theorem closed_block2 {w : List α} {R : Nat → Nat → Prop} (g : Cover w R) {a b : Nat}
    (h : ∀ z, R a z ↔ z = b) (lt : a < b) : ClosedIn R a (b + 1) := by
  have hab : R a b := (h b).mpr rfl
  refine closed_span g hab lt (fun y hy => by have := (h y).mp hy; omega) (fun y hy => ?_)
  have ne := (g.bounds hy).2.2
  by_cases e : y = a
  · omega
  · have := (h y).mp (g.block hab hy (fun e' => e e'.symm)); omega

theorem closed_block3 {w : List α} {R : Nat → Nat → Prop} (g : Cover w R) {a b c : Nat}
    (h : ∀ z, R a z ↔ z = b ∨ z = c) (l1 : a < b) (l2 : b < c) : ClosedIn R a (c + 1) := by
  have hac : R a c := (h c).mpr (.inr rfl)
  refine closed_span g hac (by omega) (fun y hy => by have := (h y).mp hy; omega) (fun y hy => ?_)
  have ne := (g.bounds hy).2.2
  by_cases e : y = a
  · omega
  · have := (h y).mp (g.block hac hy (fun e' => e e'.symm)); omega

structure GroupOK (I : List α) (R : Nat → Nat → Prop) (ecol : α)
    (st : Nat) (gl : List (Nat × Nat)) (f : Nat) : Prop where
  chain : GChain st gl f
  flt : f < I.length
  state : ∀ p ∈ gl, Take R p.1 p.2 ∨ Skip R p.1 p.2
  mpos : ∀ p ∈ gl, 1 ≤ p.2
  red : ∀ p ∈ gl, ∀ z, p.1 + 2 ≤ z → z + 1 < p.1 + p.2 + 2 → I[z]? ≠ I[z+1]?
  ef : I[f]? = some ecol
  e1 : ∀ p ∈ gl, I[p.1 + p.2 + 2]? = some ecol
  eall : ∀ z, I[z]? = some ecol → z = f ∨ ∃ p ∈ gl,
    z = p.1 + p.2 + 2 ∨ z = p.1 + p.2 + 5 ∨ z = p.1 + 4 * p.2 + 11 ∨ z = p.1 + 4 * p.2 + 12

theorem take_closed {I : List α} {R : Nat → Nat → Prop} (g : Cover I R) {o m : Nat}
    (h : Take R o m) : ClosedIn R o (o + 2) ∧ ClosedIn R (o + m + 3) (o + 4 * m + 14) :=
  ⟨closed_block2 g h.1 (by omega), closed_block3 g h.2 (by omega) (by omega)⟩

theorem skip_closed {I : List α} {R : Nat → Nat → Prop} (g : Cover I R) {o m : Nat}
    (h : Skip R o m) :
    ClosedIn R o (o + 2 * m + 7) ∧ ClosedIn R (o + 2 * m + 7) (o + 4 * m + 14) :=
  ⟨closed_block3 g h.1 (by omega) (by omega), closed_block3 g h.2 (by omega) (by omega)⟩

theorem take_skip_false {R : Nat → Nat → Prop} {o m : Nat} (h1 : Take R o m) (h2 : Skip R o m) :
    False := by
  have := (h1.1 (o + 2 * m + 6)).mp ((h2.1 _).mpr (.inr rfl))
  omega

theorem group_result {I : List α} {R : Nat → Nat → Prop} (g : Cover I R) {ecol : α}
    {st f : Nat} {gl : List (Nat × Nat)} (ok : GroupOK I R ecol st gl f) :
    ∃ o m, (o, m) ∈ gl ∧ ∀ z, st ≤ z → z ≤ f → (o + 2 ≤ z ∧ z < o + m + 2) ∨
      ∃ c d, ClosedIn R c d ∧ c ≤ z ∧ z < d ∧ st ≤ c ∧ d ≤ f + 1 ∧ (d ≤ o + 2 ∨ o + m + 2 ≤ c) := by
  let P : Nat → Prop := fun z => z = f ∨ ∃ p ∈ gl, Take R p.1 p.2 ∧ z = p.1 + p.2 + 2
  have pcol : ∀ x, P x → I[x]? = some ecol := by
    intro x hx
    rcases hx with e | ⟨p, hp, _, e⟩
    · rw [e]; exact ok.ef
    · rw [e]; exact ok.e1 p hp
  -- a marked position is outside every closed interval inside a gadget, except Skip-left of its own
  have out : ∀ x, P x → ∀ p ∈ gl, ∀ c d, p.1 ≤ c → d ≤ p.1 + 4 * p.2 + 14 → c ≤ x → x < d →
      (Take R p.1 p.2 → p.1 + p.2 + 3 ≤ c ∨ d ≤ p.1 + p.2 + 2) →
      (Skip R p.1 p.2 → True) → (Take R p.1 p.2 ∨ (∀ q ∈ gl, Take R q.1 q.2 → q ≠ p)) → False := by
    intro x hx p hp c d h1 h2 h3 h4 ht _ hs
    rcases hx with e | ⟨q, hq, tq, e⟩
    · have := (gchain_mem ok.chain p hp).2; omega
    · rcases gchain_disj ok.chain q hq p hp with e' | e' | e'
      · subst e'
        rcases hs with t | t
        · have := ht t; omega
        · exact t q hq tq rfl
      · have := ok.mpos q hq; omega
      · omega
  have part : ∀ x y, P x → R x y → P y := by
    intro x y hx hxy
    have cy : I[y]? = some ecol := by rw [← g.mono hxy]; exact pcol x hx
    rcases ok.eall y cy with e | ⟨p, hp, e⟩
    · exact .inl e
    · have hm := ok.mpos p hp
      rcases ok.state p hp with t | s
      · have cl := take_closed g t
        rcases e with e | e | e | e
        · exact .inr ⟨p, hp, t, e⟩
        all_goals
          exfalso
          have := cl.2 y x (g.symm hxy) (by omega) (by omega)
          exact out x hx p hp _ _ (by omega) (Nat.le_refl _) this.1 this.2
            (fun _ => .inl (by omega)) (fun _ => trivial) (.inl t)
      · have cl := skip_closed g s
        have nt : ∀ q ∈ gl, Take R q.1 q.2 → q ≠ p := by
          intro q _ tq e'; subst e'; exact take_skip_false tq s
        rcases e with e | e | e | e
        · exfalso
          have := cl.1 y x (g.symm hxy) (by omega) (by omega)
          exact out x hx p hp _ _ (Nat.le_refl _) (by omega) this.1 this.2
            (fun t => (take_skip_false t s).elim) (fun _ => trivial) (.inr nt)
        · exfalso
          have := cl.1 y x (g.symm hxy) (by omega) (by omega)
          exact out x hx p hp _ _ (Nat.le_refl _) (by omega) this.1 this.2
            (fun t => (take_skip_false t s).elim) (fun _ => trivial) (.inr nt)
        all_goals
          exfalso
          have := cl.2 y x (g.symm hxy) (by omega) (by omega)
          exact out x hx p hp _ _ (by omega) (Nat.le_refl _) this.1 this.2
            (fun t => (take_skip_false t s).elim) (fun _ => trivial) (.inr nt)
  have top : ∀ x, P x → x ≤ f := by
    intro x hx
    rcases hx with e | ⟨p, hp, _, e⟩
    · omega
    · have := (gchain_mem ok.chain p hp).2; omega
  have gap : ∀ a b, P a → P b → a < b → b ≠ f → (∀ z, a < z → z < b → ¬ P z) →
      ¬ ClosedIn R (a+1) b := by
    intro a b ha hb hab bf none cl
    rcases hb with e | ⟨q, hq, tq, eb⟩
    · exact bf e
    have bq := gchain_mem ok.chain q hq
    rcases ha with e | ⟨p, hp, tp, ea⟩
    · omega
    have mp := ok.mpos p hp
    have mq := ok.mpos q hq
    have dpq : p.1 + 4 * p.2 + 14 ≤ q.1 := by
      rcases gchain_disj ok.chain p hp q hq with e | e | e
      · subst e; omega
      · exact e
      · omega
    have cq := take_closed g tq
    have cp := take_closed g tp
    have ycl : ClosedIn R (q.1 + 2) b := by
      refine closed_rest g.symm cl (fun c d => ClosedIn R c d) (fun _ _ h => h) ?_ ⟨by omega, Nat.le_refl _⟩
      intro z z1 z2
      obtain ⟨r, hr, r1, r2⟩ := gchain_cover ok.chain (z := z)
        (by have := (gchain_mem ok.chain p hp).1; omega) (by omega)
      by_cases zy : q.1 + 2 ≤ z
      · exact .inl ⟨zy, z2⟩
      refine .inr ?_
      rcases gchain_disj ok.chain r hr p hp with e | e | e
      · subst e
        exact ⟨_, _, cp.2, by omega, r2, .inl (by omega)⟩
      · omega
      · rcases gchain_disj ok.chain r hr q hq with e' | e' | e'
        · subst e'
          exact ⟨_, _, cq.1, r1, by omega, .inl (Nat.le_refl _)⟩
        · have mr := ok.mpos r hr
          rcases ok.state r hr with t | s
          · exact (none (r.1 + r.2 + 2) (by omega) (by omega) (.inr ⟨r, hr, t, rfl⟩)).elim
          · have cs := skip_closed g s
            by_cases zz : z < r.1 + 2 * r.2 + 7
            · exact ⟨_, _, cs.1, r1, zz, .inl (by omega)⟩
            · exact ⟨_, _, cs.2, by omega, r2, .inl (by omega)⟩
        · omega
    obtain ⟨z, z1, z2, z3⟩ := adjacent_letters g ycl (by omega) (by have := ok.flt; omega)
    exact ok.red q hq z z1 (by omega) z3
  obtain ⟨a, pa, af, haf, uniq⟩ := one_fires g P f (.inl rfl) ok.flt top part gap
  rcases pa with e | ⟨p, hp, tp, ea⟩
  · exact (af e).elim
  obtain ⟨o, m⟩ := p
  have bp := gchain_mem ok.chain (o, m) hp
  have mp := ok.mpos (o, m) hp
  have cp := take_closed g tp
  simp only at ea bp mp cp
  have ale : a < f := by omega
  have dcl : ClosedIn R a (f + 1) := by
    refine closed_span g haf ale (fun y hy => ?_) (fun y hy => ?_)
    · have ne := (g.bounds hy).2.2
      rcases uniq y (part a y (.inr ⟨(o, m), hp, tp, ea⟩) hy) with e | e <;> omega
    · have ne := (g.bounds hy).2.2
      rcases uniq y (part f y (.inl rfl) hy) with e | e <;> omega
  refine ⟨o, m, hp, fun z z1 z2 => ?_⟩
  by_cases zE : a ≤ z
  · exact .inr ⟨a, f + 1, dcl, zE, by omega, by omega, Nat.le_refl _, .inr (by omega)⟩
  obtain ⟨r, hr, r1, r2⟩ := gchain_cover ok.chain (z := z) z1 (by omega)
  have br := gchain_mem ok.chain r hr
  rcases gchain_disj ok.chain r hr (o, m) hp with e | e | e
  · subst e
    by_cases zy : o + 2 ≤ z
    · exact .inl ⟨zy, by omega⟩
    · exact .inr ⟨_, _, cp.1, r1, by simp only at r1; omega, by omega, by omega, .inl (Nat.le_refl _)⟩
  · simp only at e
    have mr := ok.mpos r hr
    rcases ok.state r hr with t | s
    · exfalso
      rcases uniq (r.1 + r.2 + 2) (.inr ⟨r, hr, t, rfl⟩) with e' | e' <;> omega
    · have cs := skip_closed g s
      by_cases zz : z < r.1 + 2 * r.2 + 7
      · exact .inr ⟨_, _, cs.1, r1, zz, by omega, by omega, .inl (by omega)⟩
      · exact .inr ⟨_, _, cs.2, by omega, r2, by omega, by omega, .inl (by omega)⟩
  · simp only at e; omega

end SameGame.Chain

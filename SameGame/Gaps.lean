module

public import SameGame.Selector
public import SameGame.Powers

@[expose] public section

/-!
# The forbidden gaps of a selector (Lemma 8)

The period is read starting at the positive x. All occurrences of the
marker letters inside one period are specified explicitly. The proof
works directly with winning gaps in deletion plays.
-/

namespace SameGame.Selector
open List

variable {α : Type} {x y : α} {u v w : List α}

theorem locate_letter {l r : List α}
    (h : l ++ r = u ++ x :: v) :
    (∃ t, l = u ++ x :: t ∧ v = t ++ r) ∨
    (∃ t, u = l ++ t ∧ r = t ++ x :: v) := by
  rcases append_eq_append_iff.mp h.symm with ⟨t, ht, hx⟩ | hp
  · rcases cons_eq_append_iff.mp hx with ⟨rfl, hr⟩ | ⟨t', he, hv⟩
    · exact .inr ⟨[], by simp [ht], by simpa using hr⟩
    · exact .inl ⟨t', by rw [ht, he], hv⟩
  · exact .inr hp

private theorem reverse_play {n : Nat} (h : Play n w) : Play n w.reverse := by
  induction h with
  | nil => exact .nil
  | step l r a k _ ih =>
    rw [reverse_append] at ih
    simpa using Play.step r.reverse l.reverse a k ih

private theorem reverse_win (h : Win w) : Win w.reverse := by
  obtain ⟨_, hu⟩ := h.play
  exact (reverse_play hu).win

private theorem insert_run (l r : List α) (a : α) (k : Nat) (h : Win (l ++ r)) :
    Win (l ++ replicate (k+2) a ++ r) := by
  obtain ⟨_, hu⟩ := h.play
  exact (Play.step l r a k hu).win

/-- There is a next member of the first block, with a winning gap. The
second member may also serve as the start of a longer block. -/
theorem next_partner (h : Win (x :: w)) :
    ∃ a b, w = a ++ x :: b ∧ Win a ∧ (Win b ∨ Win (x :: b)) := by
  obtain ⟨n, hp⟩ := h.play
  clear h
  generalize e : x :: w = s at hp
  induction hp generalizing w with
  | nil => contradiction
  | step l r c k rest ih =>
    cases l with
    | nil =>
      simp only [nil_append, replicate_succ, cons_append, cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨[], replicate k x ++ r, rfl, .nil, ?_⟩
      cases k with
      | zero => exact .inl rest.win
      | succ t => exact .inr (insert_run [] r x t rest.win)
    | cons z l =>
      simp only [cons_append, cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨a,b,eq,ha,hb⟩ := ih (w := l ++ r) rfl
      rcases locate_letter eq with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
      · refine ⟨a, t ++ replicate (k+2) c ++ r, by simp, ha, ?_⟩
        rcases hb with h | h
        · exact .inl (insert_run t r c k h)
        · exact .inr (insert_run (x :: t) r c k h)
      · exact ⟨l ++ replicate (k+2) c ++ t, b, by simp, insert_run l t c k ha, hb⟩

theorem previous_partner (h : Win (w ++ [x])) :
    ∃ a b, w = a ++ x :: b ∧ Win b ∧ (Win a ∨ Win (a ++ [x])) := by
  have hr := reverse_win h
  simp at hr
  obtain ⟨a,b,he,ha,hb⟩ := next_partner hr
  have he' := reverse_eq_iff.mp he
  refine ⟨b.reverse, a.reverse, by simpa using he', reverse_win ha, ?_⟩
  rcases hb with h | h
  · exact .inl (reverse_win h)
  · exact .inr (by simpa using reverse_win h)

/-- Shorten a run with at least three members by one. -/
theorem shorten_three (h : Win (x :: x :: x :: w)) : Win (x :: x :: w) := by
  generalize e : x :: x :: x :: w = s at h
  induction h generalizing w with
  | nil => contradiction
  | step l r c k left right rest ih =>
    cases l with
    | nil =>
      cases k with
      | zero =>
        simp only [nil_append, replicate_succ, replicate_zero, cons_append, cons.injEq] at e
        obtain ⟨rfl, _, he⟩ := e
        exact False.elim (right ⟨w, he.symm⟩)
      | succ t =>
        simp only [nil_append, replicate_succ, cons_append, cons.injEq] at e
        obtain ⟨rfl, _, _, rfl⟩ := e
        exact insert_run [] r x t rest
    | cons a l =>
      cases l with
      | nil =>
        simp only [nil_append, replicate_succ, cons_append, cons.injEq] at e
        obtain ⟨rfl,rfl,_⟩ := e
        exact False.elim (left ⟨[], rfl⟩)
      | cons b l =>
        cases l with
        | nil =>
          simp only [nil_append, replicate_succ, cons_append, cons.injEq] at e
          obtain ⟨rfl,rfl,rfl,_⟩ := e
          exact False.elim (left ⟨[x], rfl⟩)
        | cons d l =>
          simp only [cons_append, cons.injEq] at e
          obtain ⟨rfl,rfl,rfl,rfl⟩ := e
          exact insert_run (x :: x :: l) r c k (ih (w := l ++ r) rfl)

private def NoX (x : α) (w : List α) : Prop :=
  ∀ a b, w = a ++ x :: b → ¬Win b

private theorem noX_end (hn : NoX x w) : ¬Win (w ++ [x]) := by
  intro h
  obtain ⟨a,b,he,hb,_⟩ := previous_partner h
  exact hn a b he hb

private theorem noX_suffix (hn : NoX x (u ++ v)) : NoX x v := by
  intro a b e
  exact hn (u ++ a) b (by simp [e])

private def NoYBefore (y : α) (w : List α) : Prop :=
  ¬Win w ∧ ∀ a b, w = a ++ y :: b → ¬Win b

private theorem noYBefore_x (hne : x ≠ y) (hn : NoX x w) :
    NoYBefore y (w ++ [x]) := by
  refine ⟨noX_end hn, ?_⟩
  intro a b he
  rcases locate_letter he with ⟨t, rfl, rfl⟩ | ⟨t, ht, eq⟩
  · apply noX_end
    rw [append_cons] at hn
    exact noX_suffix hn
  · have hm := mem_iff_append.mpr ⟨t,b,eq⟩
    exact False.elim (hne (mem_singleton.mp hm).symm)

private theorem noYBefore_suffix (hy : NoYBefore y (u ++ y :: v)) :
    NoYBefore y v := by
  refine ⟨hy.2 u v rfl, ?_⟩
  intro a b he
  exact hy.2 (u ++ y :: a) b (by simp [he])

/-- A y following the current y is either preceded by a forbidden gap,
followed by a losing suffix, or starts a double followed by a losing suffix. -/
private def NoY (y : α) (w : List α) : Prop :=
  ∀ a b, w = a ++ y :: b →
    NoYBefore y a ∨ ¬Win b ∨ (∃ c, b = y :: c ∧ ¬Win c)

private theorem noY_suffix (hn : NoY y (u ++ y :: v)) : NoY y v := by
  intro a b he
  rcases hn (u ++ y :: a) b (by simp [he]) with hb | hb
  · exact .inl (noYBefore_suffix hb)
  · exact .inr hb

/-- A direct substitute for merging the two members of each double.
If the suffix still begins at y, peel a new first block. -/
private theorem noY_start (hn : NoY y w) : ¬Win (y :: w) := by
  generalize hnw : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    intro h
    obtain ⟨a,b,he,ha,hb⟩ := next_partner h
    have hs : NoY y b := noY_suffix (u := a) (by rw [← he]; exact hn)
    rcases hb with hwin | hwin
    · rcases hn a b he with hb | hb | ⟨c, rfl, hc⟩
      · exact hb.1 ha
      · exact hb hwin
      · have hh : NoY y c := noY_suffix (u := []) hs
        exact ih c.length (by simp [he] at hnw; omega) hh rfl hwin
    · exact ih b.length (by simp [he] at hnw; omega) hs rfl hwin

private theorem noX_before {t : List α} (hx : x ∉ t) (h : NoX x w) : NoX x (t ++ w) := by
  intro a b e
  rcases locate_letter e with ⟨z, he, _⟩ | ⟨z, _, he⟩
  · exact False.elim (hx (mem_iff_append.mpr ⟨a,z,he⟩))
  · exact h z b he

private theorem noX_cons (hn : ¬Win w) (h : NoX x w) : NoX x (x :: w) := by
  intro a b e
  cases a with
  | nil =>
    have he : w = b := (List.cons.inj e).2
    exact he ▸ hn
  | cons z a =>
    exact h a b (List.cons.inj e).2

private def NoYAt (y : α) (pre t : List α) : Prop :=
  ∀ a b, t = a ++ y :: b →
    NoYBefore y (pre ++ a) ∨ ¬Win b ∨ (∃ c, b = y :: c ∧ ¬Win c)

private theorem noYAt_before {pre t : List α} (hy : y ∉ t)
    (h : NoYAt y (pre ++ t) w) : NoYAt y pre (t ++ w) := by
  intro a b e
  rcases locate_letter e with ⟨z, he, _⟩ | ⟨z, rfl, he⟩
  · exact False.elim (hy (mem_iff_append.mpr ⟨a,z,he⟩))
  · rw [← List.append_assoc]
    exact h z b he

private theorem noYAt_pair {pre : List α} (hl : ¬Win w)
    (h : NoYAt y (pre ++ [y,y]) w) : NoYAt y pre (y :: y :: w) := by
  intro a b e
  cases a with
  | nil =>
    exact .inr (.inr ⟨w, (List.cons.inj e).2.symm, hl⟩)
  | cons z a =>
    have ez : y = z := (List.cons.inj e).1
    subst z
    cases a with
    | nil =>
      have he : w = b := (List.cons.inj (List.cons.inj e).2).2
      exact .inr (.inl (he ▸ hl))
    | cons z a =>
      have ez : y = z := (List.cons.inj (List.cons.inj e).2).1
      subst z
      have he := h a b (List.cons.inj (List.cons.inj e).2).2
      simpa only [List.append_assoc, cons_append, nil_append] using he

private theorem noYAt_pos {pre : List α} (hne : x ≠ y) (hn : NoX x pre)
    (h : NoYAt y (pre ++ [x,y]) w) : NoYAt y pre (x :: y :: w) := by
  intro a b e
  cases a with
  | nil => exact False.elim (hne (List.cons.inj e).1)
  | cons z a =>
    have ez : x = z := (List.cons.inj e).1
    subst z
    cases a with
    | nil => exact .inl (noYBefore_x hne hn)
    | cons z a =>
      have ez : y = z := (List.cons.inj (List.cons.inj e).2).1
      subst z
      have he := h a b (List.cons.inj (List.cons.inj e).2).2
      simpa only [List.append_assoc, cons_append, nil_append] using he

private theorem noYAt_nil (y : α) (pre : List α) : NoYAt y pre [] := by
  intro a b e
  simp at e

private theorem bad_double {a b : List α} {n : Nat}
    (e : w = a ++ [x,x] ++ b)
    (hf : Win (a ++ [x])) (hb : Win (a ++ [x,x]))
    (hn : ¬Win (power w (n+1))) :
    ¬Win (b ++ power w n) ∧ ¬Win (x :: (b ++ power w n)) ∧
      ¬Win (x :: x :: (b ++ power w n)) := by
  have hshort : ¬Win (x :: (b ++ power w n)) := by
    intro h
    apply hn
    rw [power]
    conv => arg 1; lhs; rw [e]
    simpa using (win_laws α).append hf h
  refine ⟨?_, hshort, ?_⟩
  · intro h
    apply hn
    rw [power]
    conv => arg 1; lhs; rw [e]
    simpa using (win_laws α).append hb h
  · intro h
    have h4 : Win (a ++ x :: x :: x :: (b ++ power w n)) := by
      simpa using (win_laws α).append hf h
    have h5 : Win (x :: x :: x :: ((b ++ power w n) ++ a)) :=
      (win_laws α).rot h4
    have h6 := (win_laws α).rot (x := x :: x :: (b ++ power w n))
      (y := a) (shorten_three h5)
    apply hn
    rw [power]
    conv => arg 1; lhs; rw [e]
    simpa using h6

/-- A private marker rotated to the beginning of its period.
The hypotheses are precisely freshness of its two letters and the
ability to erase the descendant markers. -/
structure Site (α : Type) where
  x : α
  y : α
  data : List α
  kids : List α
  other : List α
  hxy : x ≠ y
  freshX : x ∉ data ++ kids ++ other
  freshY : y ∉ data ++ kids ++ other
  eraseKids : Win kids

namespace Site

variable (s : Site α)

def bank := dup s.data.reverse
def body := s.data ++ s.kids
def first := [s.x,s.y] ++ s.bank ++ [s.y,s.y]
def second := s.first ++ [s.x,s.x] ++ s.body ++ [s.y,s.y]
def middle := s.body ++ [s.y,s.y,s.x,s.x] ++ s.other
def rest := s.bank ++ [s.y,s.y,s.x,s.x] ++ s.middle
def period := s.x :: s.y :: s.rest

theorem period_eq :
    s.period = marker s.x s.y s.data s.kids ++ s.other := by
  simp [period, rest, middle, bank, body, marker, front]

private theorem fresh (z : α) (hz : z ∉ s.data ++ s.kids ++ s.other) :
    z ∉ s.bank ∧ z ∉ s.body ∧ z ∉ s.other := by
  have mem_dup {u : List α} : z ∈ dup u ↔ z ∈ u := by
    induction u with
    | nil => simp [dup]
    | cons a u ih => simp [dup, ih, or_assoc]
  simpa [bank, body, mem_dup, and_assoc] using hz

private theorem winKids : Erase Win s.kids := by
  intro l r h
  exact s.eraseKids.insert l r (by simpa using h)

private theorem first_lose {n : Nat} (hn : ¬Win (power s.period (n+1))) :
    ¬Win (s.middle ++ power s.period n) ∧
      ¬Win (s.x :: (s.middle ++ power s.period n)) ∧
      ¬Win (s.x :: s.x :: (s.middle ++ power s.period n)) := by
  apply bad_double (a := s.first) _ _ _ hn
  · simp [period, first, rest]
  · simpa [first, bank] using Covers.accept
      (erase_front_short canPairWin (win_laws α) s.x s.y s.data) Win.nil
  · simpa [first, bank, front] using Covers.accept
      (erase_front canPairWin (win_laws α) s.x s.y s.data) Win.nil

private theorem second_lose {n : Nat} (hn : ¬Win (power s.period (n+1))) :
    ¬Win (s.other ++ power s.period n) ∧
      ¬Win (s.x :: (s.other ++ power s.period n)) ∧
      ¬Win (s.x :: s.x :: (s.other ++ power s.period n)) := by
  apply bad_double (a := s.second) _ _ _ hn
  · simp [period, second, first, rest, middle]
  · simpa [second, first, body, bank, front] using Covers.accept
      (skip_short canPairWin (win_laws α) s.x s.y s.data s.winKids) Win.nil
  · simpa [second, first, body, bank, front, marker] using Covers.accept
      (skip canPairWin (win_laws α) s.x s.y s.data s.winKids) Win.nil

private theorem noX_step {n : Nat} (hn : ¬Win (power s.period (n+1)))
    (h : NoX s.x (power s.period n)) :
    NoX s.x (s.rest ++ power s.period n) := by
  obtain ⟨h1,h2,h3⟩ := s.fresh s.x s.freshX
  have hY : s.x ∉ [s.y,s.y] := by simp [s.hxy]
  have ha := s.first_lose hn
  have hb := s.second_lose hn
  have hc := noX_before hY (noX_cons hb.2.1 (noX_cons hb.1 (noX_before h3 h)))
  have hd : NoX s.x (s.middle ++ power s.period n) := by
    simpa [middle] using noX_before h2 hc
  simpa [rest] using noX_before h1
    (noX_before hY (noX_cons ha.2.1 (noX_cons ha.1 hd)))

private theorem noYAt_step {n : Nat} (hn : ¬Win (power s.period (n+1)))
    (pre : List α) (h : NoYAt s.y (pre ++ s.rest) (power s.period n)) :
    NoYAt s.y pre (s.rest ++ power s.period n) := by
  obtain ⟨h1,h2,h3⟩ := s.fresh s.y s.freshY
  have hX : s.y ∉ [s.x,s.x] := by simp [Ne.symm s.hxy]
  have ha := s.first_lose hn
  have hb := s.second_lose hn
  rw [rest, append_assoc, append_assoc]
  apply noYAt_before h1
  apply noYAt_pair ha.2.2
  apply noYAt_before (w := s.middle ++ power s.period n) hX
  simp only [middle, append_assoc]
  apply noYAt_before h2
  apply noYAt_pair hb.2.2
  apply noYAt_before (w := s.other ++ power s.period n) hX
  apply noYAt_before h3
  simpa [rest, middle] using h

private theorem noYAt_all {n : Nat}
    (hn : ∀ i ≤ n, ¬Win (power s.period (i+1)))
    (pre : List α) (hx : ∀ i < n, NoX s.x (pre ++ s.rest ++ power s.period i)) :
    NoYAt s.y pre (s.rest ++ power s.period n) := by
  induction n generalizing pre with
  | zero =>
    exact s.noYAt_step (hn _ (Nat.le_refl _)) pre (noYAt_nil _ _)
  | succ n ih =>
    apply s.noYAt_step (hn _ (Nat.le_refl _))
    rw [power]
    have hpre : NoX s.x (pre ++ s.rest) := by
      simpa [power] using hx 0 (by omega)
    apply noYAt_pos (w := s.rest ++ power s.period n) s.hxy hpre
    apply ih (fun i hi => hn i (by omega))
    intro i hi
    have hxi := hx (i+1) (by omega)
    rw [power] at hxi
    simpa [period] using hxi

private theorem both {n : Nat}
    (hn : ∀ i ≤ n, ¬Win (power s.period (i+1))) :
    NoX s.x (s.rest ++ power s.period n) ∧
    ¬Win (s.y :: (s.rest ++ power s.period n)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · apply s.noX_step (hn _ (Nat.le_refl _))
      cases n with
      | zero =>
        intro l r e
        simp [power] at e
      | succ n =>
        have hs := ih n (by omega) (fun i hi => hn i (by omega))
        rw [power]
        apply noX_cons hs.2
        exact noX_before (t := [s.y]) (by simp [s.hxy]) hs.1
    · apply noY_start
      have hy := s.noYAt_all hn [] (fun i hi => by
        simpa using (ih i hi (fun j hj => hn j (by omega))).1)
      intro a b he
      simpa using hy a b he

/-- Open intervals from any negative x to the next positive x, followed by
n further periods, cannot win if none of the exponents 1 through n+1 wins.
Here a negative x means any occurrence inside rest. -/
theorem negative_gap {n : Nat}
    (hn : ∀ i ≤ n, ¬Win (power s.period (i+1)))
    {a b : List α} (e : s.rest = a ++ s.x :: b) :
    ¬Win (b ++ power s.period n) :=
  (s.both hn).1 a _ (by simp [e])

/-- The open interval from an opening to the opening n+1 periods later. -/
theorem positive_gap {n : Nat}
    (hn : ∀ i ≤ n, ¬Win (power s.period (i+1))) :
    ¬Win (s.y :: (s.rest ++ power s.period n)) :=
  (s.both hn).2

/-- Both forbidden gaps at once. Begin the period at the opening. No
winning suffix following any x in this period can extend all the way to
the opening n+1 periods later. -/
theorem gaps {n : Nat}
    (hn : ∀ i ≤ n, ¬Win (power s.period (i+1)))
    {a b : List α} (e : s.period = a ++ s.x :: b) :
    ¬Win (b ++ power s.period n) := by
  cases a with
  | nil =>
    have he : s.y :: s.rest = b := (List.cons.inj e).2
    rw [← he]
    exact s.positive_gap hn
  | cons z a =>
    have he : s.y :: s.rest = a ++ s.x :: b := (List.cons.inj e).2
    cases a with
    | nil => exact False.elim (s.hxy (List.cons.inj he).1.symm)
    | cons a l => exact s.negative_gap hn (List.cons.inj he).2

/-- No winning gap from an x in the exterior of this marker to its
opening when there are n complete intervening periods or fewer. -/
theorem exterior {n : Nat} (hn : ∀ i < n, ¬Win (power s.period (i+1)))
    {a b : List α} (e : s.other ++ power s.period n = a ++ s.x :: b) :
    ¬Win b := by
  have he : NoX s.x (power s.period n) := by
    cases n with
    | zero =>
      intro l r e
      simp [power] at e
    | succ n =>
      have hs := s.both (n := n) (fun i hi => hn i (by omega))
      rw [power]
      apply noX_cons hs.2
      exact noX_before (t := [s.y]) (by simp [s.hxy]) hs.1
  exact noX_before (s.fresh s.x s.freshX).2.2 he _ _ e

end Site

/-- The second word is obtained by discarding winning intervals from
the first. It suffices to track suffixes starting just after any
surviving letter. -/
structure Thin (full shorter : List α) : Prop where
  restore : Covers Win full shorter
  suffix : ∀ {a b x}, shorter = a ++ x :: b →
    ∃ l r, full = l ++ x :: r ∧ Covers Win r b

namespace Thin

theorem refl (u : List α) : Thin u u where
  restore := Covers.refl _ _
  suffix := by
    intro a b x h
    exact ⟨a,b,h,Covers.refl _ _⟩

theorem erase (hw : Win w) : Thin w [] where
  restore := by
    intro l r h
    exact hw.insert l r (by simpa using h)
  suffix := by
    intro a b x h
    simp at h

theorem append {s t : List α} (hu : Thin u s) (hv : Thin v t) :
    Thin (u ++ v) (s ++ t) where
  restore := hu.restore.append hv.restore
  suffix := by
    intro a b x e
    rcases locate_letter e with ⟨z,he,rfl⟩ | ⟨z,_,he⟩
    · obtain ⟨l,r,hl,hr⟩ := hu.suffix he
      exact ⟨l,r ++ v,by simp [hl],hr.append hv.restore⟩
    · obtain ⟨l,r,hl,hr⟩ := hv.suffix he
      exact ⟨u ++ l,r,by simp [hl],hr⟩

end Thin

namespace Site

variable (s : Site α)

def markerWord := marker s.x s.y s.data s.kids
def selectTail := s.body ++ [s.y,s.y,s.x,s.x]

/-- The four possible suffixes left after removing through any negative x. -/
def Residue (v : List α) : Prop :=
  v = s.x :: s.selectTail ∨ v = s.selectTail ∨ v = [s.x] ∨ v = []

theorem residue_of_suffix {a b : List α} (he : s.markerWord = s.x :: (a ++ s.x :: b)) :
    s.Residue b ∧ Thin s.markerWord b := by
  obtain ⟨h1,h2,_⟩ := s.fresh s.x s.freshX
  have hu : s.x ∉ [s.y] ++ s.bank ++ [s.y,s.y] := by simp [h1,s.hxy]
  have hv : s.x ∉ s.body ++ [s.y,s.y] := by simp [h2,s.hxy]
  have hsplit : ([s.y] ++ s.bank ++ [s.y,s.y]) ++
      (s.x :: s.x :: ((s.body ++ [s.y,s.y]) ++ [s.x,s.x])) = a ++ s.x :: b := by
    simpa [markerWord, marker, front, body, bank] using he
  rcases locate_letter hsplit with ⟨z,hz,_⟩ | ⟨z,_,hz⟩
  · exact False.elim (hu (mem_iff_append.mpr ⟨a,z,hz⟩))
  cases z with
  | nil =>
    have eq : b = s.x :: s.selectTail := by simpa [selectTail] using (cons.inj hz).2.symm
    refine ⟨.inl eq, ?_⟩
    have hp := Covers.accept
      (erase_front_short canPairWin (win_laws α) s.x s.y s.data) Win.nil
    simpa [eq, markerWord, marker, front, selectTail, body] using
      (Thin.erase hp).append (Thin.refl (s.x :: s.selectTail))
  | cons _ z =>
    have h1' := (cons.inj hz).2
    cases z with
    | nil =>
      have eq : b = s.selectTail := by simpa [selectTail] using (cons.inj h1').2.symm
      refine ⟨.inr (.inl eq), ?_⟩
      have hp := Covers.accept
        (erase_front canPairWin (win_laws α) s.x s.y s.data) Win.nil
      simpa [eq, markerWord, marker, selectTail, body] using
        (Thin.erase hp).append (Thin.refl s.selectTail)
    | cons _ z =>
      have h2' := (cons.inj h1').2
      rcases locate_letter h2' with ⟨t,ht,_⟩ | ⟨t,_,ht⟩
      · exact False.elim (hv (mem_iff_append.mpr ⟨z,t,ht⟩))
      cases t with
      | nil =>
        have eq : b = [s.x] := (cons.inj ht).2.symm
        refine ⟨.inr (.inr (.inl eq)), ?_⟩
        have hp := Covers.accept
          (skip_short canPairWin (win_laws α) s.x s.y s.data s.winKids) Win.nil
        simpa [eq, markerWord, marker] using (Thin.erase hp).append (Thin.refl [s.x])
      | cons _ t =>
        have h3' := (cons.inj ht).2
        cases t with
        | nil =>
          have eq : b = [] := (cons.inj h3').2.symm
          refine ⟨.inr (.inr (.inr eq)), ?_⟩
          rw [eq]
          exact Thin.erase (Covers.accept
            (skip canPairWin (win_laws α) s.x s.y s.data s.winKids) Win.nil)
        | cons _ t => simp at h3'

/-- Cyclic localization in Lemma 9. This remains true if earlier markers
have already been processed, possibly leaving partial doubles. The preceding
and following contexts are given in their initial linear order. -/
theorem localize {n : Nat} (hn : ∀ i < n, ¬Win (power s.period (i+1)))
    {pre post short : List α} (he : post ++ pre = s.other ++ power s.period n)
    (ht : Thin pre short) (hw : Win (short ++ s.markerWord ++ post)) :
    ∃ z, s.Residue z ∧ Thin s.markerWord z ∧ Win (short ++ z ++ post) := by
  let tail := [s.y] ++ s.bank ++ [s.y,s.y,s.x,s.x] ++ s.selectTail
  have hm : s.markerWord = s.x :: tail := by
    simp [markerWord, marker, front, tail, bank, selectTail, body]
  have hrot : Win (tail ++ (post ++ short) ++ [s.x]) := by
    rw [hm, append_assoc] at hw
    have hr := (win_laws α).rot hw
    exact (win_laws α).rot (x := [s.x]) (y := tail ++ (post ++ short)) (by simpa using hr)
  obtain ⟨a,b,eq,hb,_⟩ := previous_partner hrot
  rcases locate_letter eq with ⟨t,h1,h2⟩ | ⟨t,_,h2⟩
  · obtain ⟨hz,hz'⟩ := s.residue_of_suffix (hm.trans (congrArg (s.x :: ·) h1))
    refine ⟨t,hz,hz',?_⟩
    rw [h2, ← append_assoc] at hb
    simpa [append_assoc] using (win_laws α).rot (x := t ++ post) (y := short) hb
  · obtain ⟨l,r,eq',hr⟩ := ((Thin.refl post).append ht).suffix h2
    exact False.elim (s.exterior hn (he.symm.trans eq') (hr.accept hb))

end Site
end SameGame.Selector

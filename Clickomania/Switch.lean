module

public import Clickomania.Stack


@[expose] public section

/-!
# The switch gadget

`Opt p q y = q q · y · p p · rev y · q · p p · q q · y'' · p`, where `y''` is `y` with every
letter doubled. If `p ≠ q` occur nowhere else, a word containing `Opt p q y` is clearable
exactly when it is clearable with the gadget deleted or with the gadget replaced by `y`
(`switch`, `switch_mid`).

Proof of the hard direction: label every step of a run by its move, restrict the run to
the two private colours (ten letters, two possible labellings, `priv`), then follow the
run through the gadget with the frame lemma.
-/
namespace Clickomania
open List

variable {α : Type}

def dbl (y : List α) : List α := y.flatMap fun c => [c, c]

@[simp] theorem dbl_nil : dbl ([] : List α) = [] := rfl
@[simp] theorem dbl_cons (c : α) (y : List α) : dbl (c :: y) = c :: c :: dbl y := rfl
theorem mem_dbl {c : α} {y : List α} : c ∈ dbl y ↔ c ∈ y := by
  induction y with
  | nil => simp
  | cons d y ih => simp [ih]

/-- The switch gadget. -/
def Opt (p q : α) (y : List α) : List α :=
  q :: q :: (y ++ p :: p :: (y.reverse ++ q :: p :: p :: q :: q :: (dbl y ++ [p])))

theorem Opt_append (p q : α) (y v : List α) :
    Opt p q y ++ v =
      q :: q :: (y ++ p :: p :: (y.reverse ++ q :: p :: p :: q :: q :: (dbl y ++ p :: v))) := by
  simp [Opt]

theorem mem_Opt {p q c : α} {y : List α} : c ∈ Opt p q y ↔ c = p ∨ c = q ∨ c ∈ y := by
  by_cases h1 : c = p <;> by_cases h2 : c = q <;> by_cases h3 : c ∈ y <;>
    simp [Opt, mem_dbl, h1, h2, h3]

theorem length_dbl (y : List α) : (dbl y).length = 2 * y.length := by
  induction y with
  | nil => rfl
  | cons c y ih => simp [ih]; omega

theorem length_Opt (p q : α) (y : List α) : (Opt p q y).length = 10 + 4 * y.length := by
  simp [Opt, length_dbl]; omega

/-! ### Runs that exist -/

theorem sr_pal (y m : List α) (hm : ∀ t, SR t m t) : ∀ t, SR t (y ++ m ++ y.reverse) t := by
  induction y with
  | nil => simpa using hm
  | cons c y ih =>
    intro t
    have h := (ih (c :: t)).append (SR.cls c (SR.nil t))
    simpa using SR.opn c h

theorem sr_dbl (y : List α) : ∀ t, SR t (dbl y) t := by
  induction y with
  | nil => exact fun t => .nil t
  | cons c y ih => exact fun t => (SR.run c t 0).append (ih t)

theorem sr_revdbl (y : List α) : ∀ m : List α, (∀ t, SR t m t) →
    ∀ t, SR t (y.reverse ++ m ++ dbl y) t := by
  induction y with
  | nil => intro m hm; simpa using hm
  | cons c y ih =>
    intro m hm t
    have hm' : ∀ t, SR t ([c] ++ m ++ [c, c]) t := fun t =>
      SR.opn c ((hm (c :: t)).append (SR.mid c (SR.cls c (SR.nil t))))
    simpa using ih _ hm' t

private theorem sr_mid5 (p q : α) (t : List α) : SR t [q, p, p, q, q] t :=
  .opn q (.opn p (.cls p (.mid q (.cls q (.nil t)))))

/-- Take: the gadget can behave like `y`. -/
theorem sr_take (p q : α) {y s s' : List α} (h : SR s y s') : SR s (Opt p q y) s' := by
  have h₁ : SR (p :: s') (y.reverse ++ [q, p, p, q, q] ++ dbl y) (p :: s') :=
    sr_revdbl y _ (sr_mid5 p q) _
  have h₂ : SR s' (p :: p :: (y.reverse ++ [q, p, p, q, q] ++ dbl y ++ [p])) s' :=
    .opn p (.mid p (h₁.append (.cls p (.nil s'))))
  have h₃ := (SR.run q s 0).append (h.append h₂)
  simpa [Opt] using h₃

/-- Skip: the gadget can disappear. -/
theorem sr_skip (p q : α) (y s : List α) : SR s (Opt p q y) s := by
  have h₁ : SR (q :: s) (y ++ [p, p] ++ y.reverse) (q :: s) :=
    sr_pal y _ (fun t => SR.run p t 0) _
  have h₂ : SR (p :: s) ([q, q] ++ dbl y) (p :: s) := (SR.run q _ 0).append (sr_dbl y _)
  have h₃ : SR s (q :: q :: (y ++ [p, p] ++ y.reverse ++ q :: p :: p :: ([q, q] ++ dbl y ++ [p]))) s :=
    .opn q (.mid q (h₁.append (.cls q (.opn p (.mid p (h₂.append (.cls p (.nil s))))))))
  simpa [Opt] using h₃

/-! ### Labelled steps -/

inductive Act | o | m | c

variable [DecidableEq α]

/-- One labelled step of the stack machine. -/
def stp (s : List α) (x : α) : Act → Option (List α)
  | .o => some (x :: s)
  | .m => match s with
    | y :: _ => if y = x then some s else none
    | [] => none
  | .c => match s with
    | y :: t => if y = x then some t else none
    | [] => none

@[simp] theorem stp_o {s t : List α} {x : α} : stp s x .o = some t ↔ t = x :: s := by
  simp [stp, eq_comm]

@[simp] theorem stp_m {s t : List α} {x : α} : stp s x .m = some t ↔ t = s ∧ ∃ r, s = x :: r := by
  cases s with
  | nil => simp [stp]
  | cons y r =>
    by_cases h : y = x
    · subst h; simp [stp, eq_comm]
    · simp [stp, h]

@[simp] theorem stp_c {s t : List α} {x : α} : stp s x .c = some t ↔ s = x :: t := by
  cases s with
  | nil => simp [stp]
  | cons y r =>
    by_cases h : y = x
    · subst h; simp [stp]
    · simp [stp, h]

theorem SR.single_act {s t : List α} {x : α} : SR s [x] t ↔ ∃ a, stp s x a = some t := by
  rw [SR.single]
  constructor
  · rintro (h | h | h)
    · exact ⟨.o, stp_o.mpr h⟩
    · exact ⟨.m, stp_m.mpr h⟩
    · exact ⟨.c, stp_c.mpr h⟩
  · rintro ⟨a, h⟩
    cases a
    · exact .inl (stp_o.mp h)
    · exact .inr (.inl (stp_m.mp h))
    · exact .inr (.inr (stp_c.mp h))

theorem stp_filter (P : α → Bool) {s t : List α} {x : α} {a : Act} (hx : P x = true)
    (h : stp s x a = some t) : stp (s.filter P) x a = some (t.filter P) := by
  cases a
  · rw [stp_o] at h ⊢; subst h; simp [hx]
  · rw [stp_m] at h ⊢; obtain ⟨rfl, r, rfl⟩ := h; exact ⟨rfl, r.filter P, by simp [hx]⟩
  · rw [stp_c] at h ⊢; subst h; simp [hx]

omit [DecidableEq α] in
theorem SR.filter_eq (P : α → Bool) {s w t : List α} (h : SR s w t)
    (hw : ∀ c ∈ w, P c = false) : t.filter P = s.filter P := by
  have h' := h.filter P
  have e : w.filter P = [] := by
    rw [filter_eq_nil_iff]; intro c hc; simp [hw c hc]
  rw [e] at h'
  exact SR.nil_iff.mp h'

/-- The ten private letters `q q p p q p p q q p` have exactly two accepting labellings. -/
theorem priv {p q : α} (hpq : p ≠ q) {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Act}
    {π1 π2 π3 π4 π5 π6 π7 π8 π9 : List α}
    (h1 : stp [] q a1 = some π1) (h2 : stp π1 q a2 = some π2) (h3 : stp π2 p a3 = some π3)
    (h4 : stp π3 p a4 = some π4) (h5 : stp π4 q a5 = some π5) (h6 : stp π5 p a6 = some π6)
    (h7 : stp π6 p a7 = some π7) (h8 : stp π7 q a8 = some π8) (h9 : stp π8 q a9 = some π9)
    (h10 : stp π9 p a10 = some []) :
    (a1 = .o ∧ a2 = .c ∧ a3 = .o ∧ a4 = .m ∧ a5 = .o ∧ a6 = .o ∧ a7 = .c ∧ a8 = .m ∧ a9 = .c ∧ a10 = .c) ∨
    (a1 = .o ∧ a2 = .m ∧ a3 = .o ∧ a4 = .c ∧ a5 = .c ∧ a6 = .o ∧ a7 = .m ∧ a8 = .o ∧ a9 = .c ∧ a10 = .c) := by
  have hqp : q ≠ p := fun e => hpq e.symm
  cases a1 <;> simp at h1
  subst h1
  cases a2 <;> simp at h2 <;> subst h2
  all_goals (cases a3 <;> simp [hpq, hqp] at h3 <;> subst h3)
  all_goals (cases a4 <;> simp [hpq, hqp] at h4 <;> subst h4)
  all_goals (cases a5 <;> simp [hpq, hqp] at h5 <;> subst h5)
  all_goals (cases a6 <;> simp [hpq, hqp] at h6 <;> subst h6)
  all_goals (cases a7 <;> simp [hpq, hqp] at h7 <;> subst h7)
  all_goals (cases a8 <;> simp [hpq, hqp] at h8 <;> subst h8)
  all_goals (cases a9 <;> simp [hpq, hqp] at h9 <;> subst h9)
  all_goals (cases a10 <;> simp [hpq, hqp] at h10)
  all_goals simp

/-- Hard direction of the switch lemma. -/
theorem switch_hard {p q : α} (hpq : p ≠ q) {s y v : List α}
    (hs : p ∉ s ∧ q ∉ s) (hy : p ∉ y ∧ q ∉ y) (hv : p ∉ v ∧ q ∉ v)
    (h : SR s (Opt p q y ++ v) []) : SR s v [] ∨ SR s (y ++ v) [] := by
  rw [Opt_append] at h
  obtain ⟨s1, hq1, h⟩ := SR.cons_iff.mp h
  obtain ⟨s2, hq2, h⟩ := SR.cons_iff.mp h
  obtain ⟨s3, hy1, h⟩ := h.split
  obtain ⟨s4, hp1, h⟩ := SR.cons_iff.mp h
  obtain ⟨s5, hp2, h⟩ := SR.cons_iff.mp h
  obtain ⟨s6, hy2, h⟩ := h.split
  obtain ⟨s7, hq3, h⟩ := SR.cons_iff.mp h
  obtain ⟨s8, hp3, h⟩ := SR.cons_iff.mp h
  obtain ⟨s9, hp4, h⟩ := SR.cons_iff.mp h
  obtain ⟨s10, hq4, h⟩ := SR.cons_iff.mp h
  obtain ⟨s11, hq5, h⟩ := SR.cons_iff.mp h
  obtain ⟨s12, hy3, h⟩ := h.split
  obtain ⟨s13, hp5, hv'⟩ := SR.cons_iff.mp h
  obtain ⟨a1, e1⟩ := SR.single_act.mp hq1
  obtain ⟨a2, e2⟩ := SR.single_act.mp hq2
  obtain ⟨a3, e3⟩ := SR.single_act.mp hp1
  obtain ⟨a4, e4⟩ := SR.single_act.mp hp2
  obtain ⟨a5, e5⟩ := SR.single_act.mp hq3
  obtain ⟨a6, e6⟩ := SR.single_act.mp hp3
  obtain ⟨a7, e7⟩ := SR.single_act.mp hp4
  obtain ⟨a8, e8⟩ := SR.single_act.mp hq4
  obtain ⟨a9, e9⟩ := SR.single_act.mp hq5
  obtain ⟨a10, e10⟩ := SR.single_act.mp hp5
  have hyr : p ∉ y.reverse ∧ q ∉ y.reverse := by simpa using hy
  have hyd : p ∉ dbl y ∧ q ∉ dbl y := by simpa [mem_dbl] using hy
  -- restriction to the private colours
  let P : α → Bool := fun c => decide (c = p) || decide (c = q)
  have Pp : P p = true := by simp [P]
  have Pq : P q = true := by simp [P]
  have Pn : ∀ w : List α, p ∉ w ∧ q ∉ w → ∀ c ∈ w, P c = false := by
    intro w hw c hc
    have h1 : c ≠ p := fun e => hw.1 (e ▸ hc)
    have h2 : c ≠ q := fun e => hw.2 (e ▸ hc)
    simp [P, h1, h2]
  have Pnil : ∀ w : List α, p ∉ w ∧ q ∉ w → w.filter P = [] := by
    intro w hw; rw [filter_eq_nil_iff]; intro c hc; simp [Pn w hw c hc]
  have f0 : s.filter P = [] := Pnil s hs
  have f13 : s13.filter P = [] := by
    apply Pnil
    constructor
    · intro hc; exact hv.1 (hv'.mem_of_stack rfl p hc)
    · intro hc; exact hv.2 (hv'.mem_of_stack rfl q hc)
  have f23 := hy1.filter_eq P (Pn y hy)
  have f56 := hy2.filter_eq P (Pn _ hyr)
  have f1112 := hy3.filter_eq P (Pn _ hyd)
  have g1 := stp_filter P Pq e1; rw [f0] at g1
  have g2 := stp_filter P Pq e2
  have g3 := stp_filter P Pp e3; rw [f23] at g3
  have g4 := stp_filter P Pp e4
  have g5 := stp_filter P Pq e5; rw [f56] at g5
  have g6 := stp_filter P Pp e6
  have g7 := stp_filter P Pp e7
  have g8 := stp_filter P Pq e8
  have g9 := stp_filter P Pq e9
  have g10 := stp_filter P Pp e10; rw [f1112, f13] at g10
  rcases priv hpq g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- Take
    right
    rw [stp_o] at e1; subst e1
    rw [stp_c] at e2; injection e2 with _ e2; subst e2
    rw [stp_o] at e3; subst e3
    rw [stp_m] at e4; obtain ⟨rfl, -⟩ := e4
    obtain ⟨t6, rfl, ht6⟩ := SR.frame (t := []) hy2 hyr.1
    rw [stp_o] at e5; subst e5
    rw [stp_o] at e6; subst e6
    rw [stp_c] at e7; injection e7 with _ e7; subst e7
    rw [stp_m] at e8; obtain ⟨rfl, -⟩ := e8
    rw [stp_c] at e9; injection e9 with _ e9; subst e9
    obtain ⟨t12, rfl, ht12⟩ := SR.frame hy3 hyd.1
    rw [stp_c] at e10
    cases t12 with
    | nil =>
      simp at e10; subst e10
      exact hy1.append hv'
    | cons z t =>
      simp at e10
      obtain ⟨rfl, -⟩ := e10
      rcases ht12.stack_mem z mem_cons_self with h1 | h1
      · rcases ht6.stack_mem z h1 with h2 | h2
        · simp at h2
        · exact absurd h2 hyr.1
      · exact absurd h1 hyd.1
  · -- Skip
    left
    rw [stp_o] at e1; subst e1
    rw [stp_m] at e2; obtain ⟨rfl, -⟩ := e2
    obtain ⟨t3, rfl, ht3⟩ := SR.frame (t := []) hy1 hy.2
    rw [stp_o] at e3; subst e3
    rw [stp_c] at e4; injection e4 with _ e4; subst e4
    obtain ⟨t6, rfl, ht6⟩ := SR.frame hy2 hyr.2
    rw [stp_c] at e5
    cases t6 with
    | cons z t =>
      simp at e5
      obtain ⟨rfl, -⟩ := e5
      rcases ht6.stack_mem z mem_cons_self with h1 | h1
      · rcases ht3.stack_mem z h1 with h2 | h2
        · simp at h2
        · exact absurd h2 hy.2
      · exact absurd h1 hyr.2
    | nil =>
      simp at e5; subst e5
      rw [stp_o] at e6; subst e6
      rw [stp_m] at e7; obtain ⟨rfl, -⟩ := e7
      rw [stp_o] at e8; subst e8
      rw [stp_c] at e9; injection e9 with _ e9; subst e9
      obtain ⟨t12, rfl, ht12⟩ := SR.frame (t := []) hy3 hyd.1
      rw [stp_c] at e10
      cases t12 with
      | nil => simp at e10; subst e10; exact hv'
      | cons z t =>
        simp at e10
        obtain ⟨rfl, -⟩ := e10
        rcases ht12.stack_mem z mem_cons_self with h1 | h1
        · simp at h1
        · exact absurd h1 hyd.1

/-- **Switch lemma.** With private `p ≠ q`, the gadget either disappears or leaves `y`. -/
theorem switch {p q : α} (hpq : p ≠ q) {s y v : List α}
    (hs : p ∉ s ∧ q ∉ s) (hy : p ∉ y ∧ q ∉ y) (hv : p ∉ v ∧ q ∉ v) :
    SR s (Opt p q y ++ v) [] ↔ SR s v [] ∨ SR s (y ++ v) [] := by
  refine ⟨switch_hard hpq hs hy hv, ?_⟩
  rintro (h | h)
  · exact (sr_skip p q y s).append h
  · obtain ⟨t, h₁, h₂⟩ := h.split
    exact (sr_take p q h₁).append h₂

/-- The switch lemma inside a word. -/
theorem switch_mid {p q : α} (hpq : p ≠ q) {s u y v : List α}
    (hs : p ∉ s ∧ q ∉ s) (hu : p ∉ u ∧ q ∉ u) (hy : p ∉ y ∧ q ∉ y) (hv : p ∉ v ∧ q ∉ v) :
    SR s (u ++ (Opt p q y ++ v)) [] ↔ SR s (u ++ v) [] ∨ SR s (u ++ (y ++ v)) [] := by
  constructor
  · intro h
    obtain ⟨t, h₁, h₂⟩ := h.split
    have ht : p ∉ t ∧ q ∉ t := by
      constructor
      · intro hc; rcases h₁.stack_mem p hc with h | h
        · exact hs.1 h
        · exact hu.1 h
      · intro hc; rcases h₁.stack_mem q hc with h | h
        · exact hs.2 h
        · exact hu.2 h
    exact ((switch hpq ht hy hv).mp h₂).imp h₁.append h₁.append
  · rintro (h | h)
    · obtain ⟨t, h₁, h₂⟩ := h.split
      exact h₁.append ((sr_skip p q y t).append h₂)
    · obtain ⟨t, h₁, h₂⟩ := h.split
      obtain ⟨t', h₃, h₄⟩ := h₂.split
      exact h₁.append ((sr_take p q h₃).append h₄)

/-- The switch lemma for the game itself. -/
theorem switch_win {p q : α} (hpq : p ≠ q) {u y v : List α}
    (hu : p ∉ u ∧ q ∉ u) (hy : p ∉ y ∧ q ∉ y) (hv : p ∉ v ∧ q ∉ v) :
    SameGame.Win (u ++ (Opt p q y ++ v)) ↔ SameGame.Win (u ++ v) ∨ SameGame.Win (u ++ (y ++ v)) := by
  simp only [win_iff_sr]
  exact switch_mid hpq (by simp) hu hy hv

end Clickomania

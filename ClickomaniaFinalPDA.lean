module
public import ClickomaniaDeterministicPDA
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
@[expose] public section

namespace ClickomaniaPDA
open List
variable {T Q S : Type} {M : Machine T Q S}

/-- Fresh bottom symbol, retained during the original computation. -/
def bottom (s : List S) : List (Option S) := s.map some++[none]

@[simp] theorem bottom_nil : bottom ([] : List S)=[none] := rfl
@[simp] theorem bottom_cons (A : S) (s : List S) :
    bottom (A::s)=some A::bottom s := rfl

theorem bottom_append (l r : List S) :
    bottom (l++r)=l.map some++bottom r := by simp [bottom,List.append_assoc]

theorem bottom_nonempty (s : List S) : bottom s≠[] := by simp [bottom]

theorem bottom_top {s : List S} {A : S} {t : List (Option S)}
    (h : bottom s=some A::t) : ∃ v,s=A::v ∧ t=bottom v := by
  cases s with
  | nil => simp at h
  | cons B s =>
    simp only [bottom_cons,List.cons.injEq,Option.some.injEq] at h
    obtain ⟨rfl,rfl⟩:=h
    exact ⟨s,rfl,rfl⟩

abbrev NewQ (Q : Type) := Q ⊕ Bool
abbrev NewS (S : Type) := Option S

def liftRule (a : Rule T Q S) : Rule T (NewQ Q) (NewS S) :=
  ⟨.inl a.source,some a.top,a.letter,.inl a.target,a.push.map some⟩

def initRule (q : Q) (s : List S) : Rule T (NewQ Q) (NewS S) :=
  ⟨.inr false,none,none,.inl q,bottom s⟩

def enterRule (q : Q) (A : Option S) : Rule T (NewQ Q) (NewS S) :=
  ⟨.inl q,A,none,.inr true,[A]⟩

def drainRule (A : Option S) : Rule T (NewQ Q) (NewS S) :=
  ⟨.inr true,A,none,.inr true,[]⟩

/-- Simulation, nondeterministic acceptance checkpoint, and empty-stack
cleanup use only finitely many ordinary pushdown rules. -/
noncomputable def finalMachine [Fintype S] (M : Machine T Q S) (q : Q) (s : List S)
    (F : Finset Q) : Machine T (NewQ Q) (NewS S) :=
  [initRule q s] ++ M.map liftRule ++
    F.toList.flatMap (fun p => Finset.univ.toList.map (enterRule p)) ++
    Finset.univ.toList.map drainRule

theorem finalMachine_mem [Fintype S] {q : Q} {s : List S} {F : Finset Q}
    {a : Rule T (NewQ Q) (NewS S)} :
    a∈finalMachine M q s F ↔
    a=initRule q s ∨ (∃ b∈M,a=liftRule b) ∨
      (∃ p∈F,∃ A,a=enterRule p A) ∨ (∃ A,a=drainRule A) := by
  classical
  simp only [finalMachine,List.append_assoc,List.mem_append,List.mem_singleton,
    List.mem_map,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and]
  simp only [eq_comm]

theorem Run.liftFinal [Fintype S] {q p : Q} {s t : List S} {w : List T} {n}
    (h : Run M q s w p t n) (q0 : Q) (s0 : List S) (F : Finset Q) :
    Run (finalMachine M q0 s0 F) (.inl q) (bottom s) w (.inl p) (bottom t) n := by
  induction h with
  | nil => exact .nil _ _
  | @step a ha s w p t n tail ih =>
    have hh : liftRule a∈finalMachine M q0 s0 F :=
      finalMachine_mem.mpr (.inr (.inl ⟨a,ha,rfl⟩))
    exact .step (liftRule a) hh (by simpa [liftRule,bottom,List.append_assoc] using ih)

theorem drainRun [Fintype S] (q0 : Q) (s0 : List S) (F : Finset Q)
    (s : List (Option S)) :
    Run (finalMachine M q0 s0 F) (.inr true) s [] (.inr true) [] s.length := by
  induction s with
  | nil => exact .nil _ _
  | cons A s ih =>
    have h : drainRule A∈finalMachine M q0 s0 F :=
      finalMachine_mem.mpr (.inr (.inr (.inr ⟨A,rfl⟩)))
    exact .step (drainRule A) h ih

theorem enterDrain [Fintype S] (q0 : Q) (s0 : List S) (F : Finset Q)
    {p : Q} (hp : p∈F) (s : List S) :
    ∃ n,Run (finalMachine M q0 s0 F) (.inl p) (bottom s) [] (.inr true) [] n := by
  generalize he:bottom s=stk
  cases stk with
  | nil => exact False.elim (bottom_nonempty s he)
  | cons A t =>
    have h : enterRule p A∈finalMachine M q0 s0 F :=
      finalMachine_mem.mpr (.inr (.inr (.inl ⟨p,hp,A,rfl⟩)))
    exact ⟨_,.step (enterRule p A) h (drainRun q0 s0 F (A::t))⟩

theorem drain_only_aux [Fintype S] {q0 : Q} {s0 : List S} {F : Finset Q}
    {q p : NewQ Q} {s t : List (Option S)} {w : List T} {n}
    (h : Run (finalMachine M q0 s0 F) q s w p t n)
    (hq:q=.inr true) : w=[] := by
  induction h with
  | nil => rfl
  | step a ha tail ih =>
    rcases (finalMachine_mem.mp ha) with e | ⟨b,hb,e⟩ | ⟨p,hp,A,e⟩ | ⟨A,e⟩
    · subst a; simp [initRule] at hq
    · subst a; simp [liftRule] at hq
    · subst a; simp [enterRule] at hq
    · subst a; simpa [drainRule] using ih rfl

theorem simulate_sound [Fintype S] {q0 : Q} {s0 : List S} {F : Finset Q}
    {q : Q} {s : List S} {w : List T} {n}
    (h : Run (finalMachine M q0 s0 F) (.inl q) (bottom s) w (.inr true) [] n) :
    ∃ p t k,p∈F ∧ Run M q s w p t k := by
  induction n using Nat.strong_induction_on generalizing q s w with
  | ind n ih =>
    obtain hn | ⟨a,ha,u,v,k,hq,hs,hw,hn,hr⟩:=h.first
    · simp at hn
    rcases (finalMachine_mem.mp ha) with e | ⟨b,hb,e⟩ | ⟨p,hp,A,e⟩ | ⟨A,e⟩
    · subst a; simp [initRule] at hq
    · subst a
      simp only [liftRule,Sum.inl.injEq] at hq
      subst q
      obtain ⟨t,rfl,hu⟩:=bottom_top (by simpa [liftRule] using hs)
      subst u
      have ht : Run (finalMachine M q0 s0 F) (.inl b.target)
          (bottom (b.push++t)) v (.inr true) [] k := by
        simpa [liftRule,bottom_append] using hr
      obtain ⟨p',z,m,hp',hRun⟩:=ih k (by omega) ht
      exact ⟨p',z,m+1,hp',by rw [hw];exact .step b hb hRun⟩
    · subst a
      simp only [enterRule,Sum.inl.injEq] at hq
      subst p
      have hv := drain_only_aux hr (by rfl)
      have he : w = [] := by simp [hw,hv,enterRule]
      subst w
      exact ⟨q,s,0,hp,by simpa [enterRule,hv] using (Run.nil (M:=M) q s)⟩
    · subst a; simp [drainRule] at hq

theorem finalMachine_equiv [Fintype S] (M : Machine T Q S)
    (q : Q) (s : List S) (F : Finset Q) (w : List T) :
    (∃ p t n,p∈F ∧ Run M q s w p t n) ↔
    ∃ n,Run (finalMachine M q s F) (.inr false) [none] w (.inr true) [] n := by
  constructor
  · rintro ⟨p,t,n,hp,hr⟩
    obtain ⟨m,ht⟩:=enterDrain (M:=M) q s F hp t
    have hinit : initRule q s∈finalMachine M q s F :=
      finalMachine_mem.mpr (.inl rfl)
    exact ⟨_,.step (initRule q s) hinit (by simpa [initRule] using (hr.liftFinal q s F).append ht)⟩
  · rintro ⟨n,h⟩
    obtain hn | ⟨a,ha,u,v,k,hq,hs,hw,hn,hr⟩:=h.first
    · simp at hn
    rcases (finalMachine_mem.mp ha) with e | ⟨b,hb,e⟩ | ⟨p,hp,A,e⟩ | ⟨A,e⟩
    · subst a
      simp [initRule] at hs hw
      subst u w
      exact simulate_sound (by simpa [initRule] using hr)
    · subst a; simp [liftRule] at hq
    · subst a; simp [enterRule] at hq
    · subst a; simp [drainRule] at hq

def finalLanguage (M : Machine T Q S) (q : Q) (s : List S) (F : Finset Q) : Language T :=
  {w | ∃ p t n,p∈F ∧ Run M q s w p t n}

theorem final_language_cf [Fintype Q] [Fintype S] (M : Machine T Q S)
    (q : Q) (s : List S) (F : Finset Q) :
    (finalLanguage M q s F).IsContextFree := by
  refine ⟨cfg (finalMachine M q s F) (.inr false,none,.inr true),?_⟩
  ext w
  change w ∈ (cfg _ _).language ↔ ∃ p t n,p∈F ∧ Run M q s w p t n
  exact (cfg_equiv _ _ _ _ _).trans (finalMachine_equiv M q s F w).symm

end ClickomaniaPDA

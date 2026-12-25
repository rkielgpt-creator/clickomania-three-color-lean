module
public import ClickomaniaDeterministicPDA
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic
@[expose] public section

namespace ClickomaniaPDA
open List
variable {T Q S : Type}

/-- A run above a stack suffix either leaves that suffix untouched or
first empties the prefix and then continues on the suffix. This is
independent of determinism and the input alphabet. -/
theorem Run.splitStack {M : Machine T Q S} {q p : Q}
    {s t l r : List S} {w : List T} {n : ℕ}
    (h : Run M q s w p t n) (hs : l ++ r = s) :
    (∃ u, t = u ++ r ∧ Run M q l w p u n) ∨
    (∃ k a b n1 n2, w = a ++ b ∧ n = n1+n2 ∧
      Run M q l a k [] n1 ∧ Run M k r b p t n2) := by
  induction h generalizing l r with
  | nil q s =>
    exact .inl ⟨l, hs.symm, .nil _ _⟩
  | @step rule hr s w p t n tail ih =>
    cases l with
    | nil =>
      simp at hs
      subst r
      exact .inr ⟨rule.source, [], rule.letter.toList++w, 0, n+1,
         rfl, by omega, .nil _ _, .step rule hr tail⟩
    | cons A l =>
      simp only [List.cons_append,List.cons.injEq] at hs
      obtain ⟨rfl, hs⟩:=hs
      have hx : (rule.push++l)++r=rule.push++s := by rw [List.append_assoc,hs]
      rcases ih hx with ⟨v,ht,hv⟩ | ⟨k,a,b,n1,n2,hw,hn,h1,h2⟩
      · exact .inl ⟨v,ht,.step rule hr hv⟩
      · refine .inr ⟨k,rule.letter.toList++a,b,n1+1,n2,?_,?_,.step rule hr h1,h2⟩
        · rw [hw,List.append_assoc]
        · omega

/-- Split a finite run at a specified input boundary, keeping epsilon moves
in one of the two runs and preserving the exact total step count. -/
theorem Run.splitInput {M : Machine T Q S} {q p : Q} {s t : List S} {w u v : List T} {n : ℕ}
    (h : Run M q s w p t n) (hw : w=u++v) :
    ∃ r z n1 n2, Run M q s u r z n1 ∧ Run M r z v p t n2 ∧ n=n1+n2 := by
  induction h generalizing u v with
  | nil q s =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hw.symm
    exact ⟨q,s,0,0,.nil _ _,.nil _ _,rfl⟩
  | @step a ha s w p t n tail ih =>
    cases u with
    | nil =>
      simp only [List.nil_append] at hw
      exact ⟨a.source,a.top::s,0,n+1,.nil _ _,hw ▸ Run.step a ha tail,by omega⟩
    | cons c u =>
      cases ha' : a.letter with
      | none =>
        have he : w=c::u++v := by simpa [ha',List.cons_append] using hw
        obtain ⟨r,z,n1,n2,h1,h2,hn⟩:=ih he
        have hs := Run.step a ha h1
        exact ⟨r,z,n1+1,n2,by simpa [ha'] using hs,h2,by omega⟩
      | some d =>
        have he : d=c ∧ w=u++v := by simpa [ha',List.cons_append] using hw
        obtain ⟨r,z,n1,n2,h1,h2,hn⟩:=ih he.2
        have hs := Run.step a ha h1
        exact ⟨r,z,n1+1,n2,by simpa [ha',he.1] using hs,h2,by omega⟩

namespace Endmarker

theorem option_toList_map_some (b : Option T) : (b.map some).toList=b.toList.map some := by cases b <;> rfl

/-- The sentinel is none, distinct from every ordinary input symbol. -/
def marker (after : Bool) : List (Option T) := if after then [none] else []

theorem marker_split {after : Bool} {x y : List (Option T)}
    (h : marker after = x ++ y) :
    ∃ a b : Bool, marker a=x ∧ marker b=y ∧ marker (T:=T) after=marker a++marker b := by
  cases after with
  | false =>
    have hn : x++y=[] := by simpa [marker] using h.symm
    obtain ⟨rfl,rfl⟩:=List.append_eq_nil_iff.mp hn
    exact ⟨false,false,rfl,rfl,rfl⟩
  | true =>
    cases x with
    | nil =>
      exact ⟨false,true,rfl,by simpa [marker] using h,by simp [marker]⟩
    | cons a x =>
      have hh : [none]=(a::x)++y := by simpa [marker] using h
      simp only [List.cons_append,List.cons.injEq] at hh
      obtain ⟨ha,hs⟩:=hh
      obtain ⟨rfl,rfl⟩:=List.append_eq_nil_iff.mp hs.symm
      subst a
      exact ⟨true,false,rfl,rfl,by simp [marker]⟩

variable {M : Machine (Option T) Q S} (F : Finset Q)

/-- A configuration can finish by accepting after exactly zero or one
sentinels, and otherwise only epsilon transitions. -/
def Good (q : Q) (after : Bool) (s : List S) : Prop :=
  ∃ p t n, p∈F ∧ Run M q s (marker after) p t n

def Pop (q p : Q) (after : Bool) (A : S) : Prop :=
  ∃ n,Run M q [A] (marker after) p [] n

theorem good_nil [DecidableEq Q] {q : Q} {b : Bool} :
    Good (M:=M) F q b [] ↔ q∈F ∧ b=false := by
  constructor
  · rintro ⟨p,t,n,hp,h⟩
    obtain ⟨rfl,hm,_,_⟩:=h.nil_stack
    cases b <;> simp [marker] at hm
    exact ⟨hp,rfl⟩
  · rintro ⟨hq,rfl⟩
    exact ⟨q,[],0,hq,.nil _ _⟩

theorem good_cons {q : Q} {b : Bool} {A : S} {s : List S} :
    Good (M:=M) F q b (A::s) ↔
    Good (M:=M) F q b [A] ∨
    ∃ k b1 b2, marker (T:=T) b = marker b1++marker b2 ∧
      Pop (M:=M) q k b1 A ∧ Good (M:=M) F k b2 s := by
  constructor
  · rintro ⟨p,t,n,hp,h⟩
    rcases h.splitStack (l:=[A]) (r:=s) rfl with ⟨v,_,hr⟩ | ⟨k,a,c,n1,n2,he,_,h1,h2⟩
    · exact .inl ⟨p,v,n,hp,hr⟩
    · obtain ⟨b1,b2,rfl,rfl,hb⟩:=marker_split he
      exact .inr ⟨k,b1,b2,hb,⟨n1,h1⟩,p,t,n2,hp,h2⟩
  · rintro (⟨p,t,n,hp,h⟩ | ⟨k,b1,b2,he,⟨n1,h1⟩,p,t,n2,hp,h2⟩)
    · exact ⟨p,t++s,n,hp,h.suffix s⟩
    · exact ⟨p,t,n1+n2,hp,by rw [he]; exact (h1.suffix s).append h2⟩

section Finite
variable [Fintype Q]

abbrev Summary (Q : Type) := Finset (Q×Bool)

noncomputable def emptySummary (F : Finset Q) : Summary Q := by
  classical
  exact Finset.univ.filter fun qb => qb.1∈F ∧ qb.2=false

noncomputable def extendSummary (M : Machine (Option T) Q S) (F : Finset Q)
    (A : S) (g : Summary Q) : Summary Q := by
  classical
  exact Finset.univ.filter fun qb =>
    Good (M:=M) F qb.1 qb.2 [A] ∨
    ∃ k b1 b2, marker (T:=T) qb.2=marker b1++marker b2 ∧
      Pop (M:=M) qb.1 k b1 A ∧ (k,b2)∈g

noncomputable def summary (M : Machine (Option T) Q S) (F : Finset Q) : List S → Summary Q
  | [] => emptySummary F
  | A::s => extendSummary M F A (summary M F s)

theorem mem_summary {M : Machine (Option T) Q S} (F : Finset Q) (q : Q) (b : Bool)
    (s : List S) : (q,b)∈summary M F s ↔ Good (M:=M) F q b s := by
  classical
  induction s generalizing q b with
  | nil => simp [summary,emptySummary,good_nil F]
  | cons A s ih =>
    rw [summary,extendSummary,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    apply Iff.trans _ (good_cons (M:=M) F (q:=q) (b:=b) (A:=A) (s:=s)).symm
    constructor
    · rintro (h | ⟨k,b1,b2,he,hp,hg⟩)
      · exact .inl h
      · exact .inr ⟨k,b1,b2,he,hp,(ih k b2).mp hg⟩
    · rintro (h | ⟨k,b1,b2,he,hp,hg⟩)
      · exact .inl h
      · exact .inr ⟨k,b1,b2,he,hp,(ih k b2).mpr hg⟩

/-- Compute the finite summary after prepending an arbitrary stack word. -/
noncomputable def prependSummary (M : Machine (Option T) Q S) (F : Finset Q) :
    List S → Summary Q → Summary Q
  | [], g => g
  | A::s,g => extendSummary M F A (prependSummary M F s g)

theorem summary_append (M : Machine (Option T) Q S) (F : Finset Q) (u v : List S) :
    summary M F (u++v) = prependSummary M F u (summary M F v) := by
  induction u with
  | nil => rfl
  | cons A u ih => simp only [List.cons_append,summary,prependSummary,ih]

abbrev State (Q : Type) := Q×Summary Q
abbrev Ann (Q S : Type) := S×Summary Q

/-- Store the summary of the stack strictly below every symbol. -/
noncomputable def annotateOver (M : Machine (Option T) Q S) (F : Finset Q) :
    List S → Summary Q → List (Ann Q S)
  | [], _ => []
  | A::s,g => (A,prependSummary M F s g)::annotateOver M F s g

noncomputable def annotate (M : Machine (Option T) Q S) (F : Finset Q) (s : List S) :
    List (Ann Q S) := annotateOver M F s (emptySummary F)

theorem annotateOver_append (M : Machine (Option T) Q S) (F : Finset Q) (u v : List S)
    (g : Summary Q) :
    annotateOver M F (u++v) g =
      annotateOver M F u (prependSummary M F v g) ++ annotateOver M F v g := by
  have hpre : ∀ (a b : List S) (w : Summary Q),
      prependSummary M F (a++b) w=prependSummary M F a (prependSummary M F b w) := by
    intro a
    induction a with
    | nil => intro b w; rfl
    | cons A a ih => intro b w; simp only [List.cons_append,prependSummary,ih]
  induction u with
  | nil => rfl
  | cons A u ih => simp only [List.cons_append,annotateOver,hpre,ih]

theorem prependSummary_empty (M : Machine (Option T) Q S) (F : Finset Q) (s : List S) :
    prependSummary M F s (emptySummary F) = summary M F s := by
  induction s with
  | nil => rfl
  | cons A s ih => simp only [prependSummary,summary,ih]

theorem annotate_cons (M : Machine (Option T) Q S) (F : Finset Q) (A : S) (s : List S) :
    annotate M F (A::s) = (A,summary M F s)::annotate M F s := by
  simp only [annotate,annotateOver,prependSummary_empty]

theorem annotate_append (M : Machine (Option T) Q S) (F : Finset Q) (u v : List S) :
    annotate M F (u++v) = annotateOver M F u (summary M F v)++annotate M F v := by
  simp only [annotate,annotateOver_append,prependSummary_empty]

/-- The ordinary-input image of a source rule, with the new finite control
holding the summary of the complete current stack. -/
noncomputable def liftRule (M : Machine (Option T) Q S) (F : Finset Q)
    (a : Rule (Option T) Q S) (g : Summary Q) (letter : Option T) :
    Rule T (State Q) (Ann Q S) :=
  ⟨(a.source,extendSummary M F a.top g), (a.top,g), letter,
    (a.target,prependSummary M F a.push g), annotateOver M F a.push g⟩

noncomputable def liftRuleOpt (M : Machine (Option T) Q S) (F : Finset Q)
    (a : Rule (Option T) Q S) (g : Summary Q) :
    Option (Rule T (State Q) (Ann Q S)) :=
  match a.letter with
  | none => some (liftRule M F a g none)
  | some none => none
  | some (some t) => some (liftRule M F a g (some t))

noncomputable def machine (M : Machine (Option T) Q S) (F : Finset Q) :
    Machine T (State Q) (Ann Q S) := by
  classical
  exact M.flatMap fun a => (Finset.univ : Finset (Summary Q)).toList.filterMap
    fun g => liftRuleOpt M F a g

theorem liftRuleOpt_iff (M : Machine (Option T) Q S) (F : Finset Q)
    (a : Rule (Option T) Q S) (g : Summary Q) (r : Rule T (State Q) (Ann Q S)) :
    liftRuleOpt M F a g = some r ↔
    ∃ b : Option T, a.letter = b.map some ∧ r=liftRule M F a g b := by
  cases h : a.letter with
  | none =>
    simp only [liftRuleOpt,h,Option.some.injEq]
    constructor
    · intro he; exact ⟨none,rfl,he.symm⟩
    · rintro ⟨b,hb,rfl⟩
      cases b with
      | none => rfl
      | some t => cases hb
  | some o =>
    cases o with
    | none => simp [liftRuleOpt,h]
    | some t =>
      simp only [liftRuleOpt,h,Option.some.injEq]
      constructor
      · intro he; exact ⟨some t,rfl,he.symm⟩
      · rintro ⟨b,hb,rfl⟩
        cases b with
        | none => cases hb
        | some u =>
          obtain rfl : t=u := Option.some.inj (Option.some.inj hb)
          rfl

theorem mem_machine_iff {M : Machine (Option T) Q S} {F : Finset Q}
    {r : Rule T (State Q) (Ann Q S)} :
    r∈machine M F ↔ ∃ a∈M, ∃ g : Summary Q, ∃ b : Option T,
      a.letter=b.map some ∧ r=liftRule M F a g b := by
  classical
  simp only [machine,List.mem_flatMap,List.mem_filterMap,Finset.mem_toList,Finset.mem_univ,
    true_and,liftRuleOpt_iff]

theorem option_some_map_inj {a b : Option T} (h : a.map some=b.map some) : a=b := by
  cases a <;> cases b <;> simp_all

theorem machine_deterministic {M : Machine (Option T) Q S} {F : Finset Q}
    (det : Deterministic M) : Deterministic (machine M F) := by
  intro r hr s hs hq htop hlet
  obtain ⟨a,ha,g,b,hb,rfl⟩:=mem_machine_iff.mp hr
  obtain ⟨a',ha',g',b',hb',rfl⟩:=mem_machine_iff.mp hs
  have hsource : a.source=a'.source := congrArg Prod.fst hq
  have htop' : a.top=a'.top := congrArg Prod.fst htop
  have hg : g=g' := congrArg Prod.snd htop
  have hcomp : a.letter=none ∨ a'.letter=none ∨ a.letter=a'.letter := by
    change b=none ∨ b'=none ∨ b=b' at hlet
    rcases hlet with h|h|h
    · exact .inl (by simp [hb,h])
    · exact .inr (.inl (by simp [hb',h]))
    · exact .inr (.inr (by rw [hb,hb',h]))
  have e := det a ha a' ha' hsource htop' hcomp
  subst a' g'
  have hbb : b=b' := option_some_map_inj (hb.symm.trans hb')
  subst b'
  rfl

/-- Construct an annotated run for any original run reading ordinary letters only. -/
theorem lift_run {M : Machine (Option T) Q S} (F : Finset Q)
    {q p : Q} {s t : List S} {w : List (Option T)} {n : ℕ}
    (h : Run M q s w p t n) {u : List T} (he : w=u.map some) :
    Run (machine M F) (q,summary M F s) (annotate M F s) u
      (p,summary M F t) (annotate M F t) n := by
  induction h generalizing u with
  | nil q s =>
    have hu : u=[] := by simpa using he.symm
    subst u
    exact .nil _ _
  | @step a ha s w p t n tail ih =>
    have go : ∀ (b : Option T) (v : List T),
        a.letter=b.map some → w=v.map some → u=b.toList++v →
        Run (machine M F) (a.source,summary M F (a.top::s)) (annotate M F (a.top::s))
          u (p,summary M F t) (annotate M F t) (n+1) := by
      intro b v hb hv hu
      have hm : liftRule M F a (summary M F s) b ∈ machine M F :=
        mem_machine_iff.mpr ⟨a,ha,summary M F s,b,hb,rfl⟩
      have htail:=ih hv
      rw [summary_append,annotate_append] at htail
      have z:=Run.step (liftRule M F a (summary M F s) b) hm htail
      simpa [liftRule,summary,annotate_cons,hu] using z
    cases ha' : a.letter with
    | none =>
      have hw : w=u.map some := by simpa [ha'] using he
      exact go none u (by simp [ha']) hw rfl
    | some o =>
      cases o with
      | none =>
        cases u <;> simp [ha'] at he
      | some c =>
        cases u with
        | nil => simp [ha'] at he
        | cons d u =>
          have hpair : c=d ∧ w=u.map some := by simpa [ha'] using he
          exact go (some d) u (by simp [ha',hpair.1]) hpair.2 rfl

/-- Every annotated run from a correctly annotated initial configuration
projects to an ordinary run, and its final summary and stack remain correct. -/
theorem unlift_run {M : Machine (Option T) Q S} (F : Finset Q)
    {q0 p0 : State Q} {s0 t0 : List (Ann Q S)} {w : List T} {n : ℕ}
    (h : Run (machine M F) q0 s0 w p0 t0 n) {q : Q} {s : List S}
    (hq : q0=(q,summary M F s)) (hs : s0=annotate M F s) :
    ∃ p t, p0=(p,summary M F t) ∧ t0=annotate M F t ∧ Run M q s (w.map some) p t n := by
  induction h generalizing q s with
  | nil q0 s0 =>
    exact ⟨q,s,hq,hs,.nil _ _⟩
  | @step r hr s0 w p0 t0 n tail ih =>
    obtain ⟨a,ha,g,b,hb,rfl⟩:=mem_machine_iff.mp hr
    cases s with
    | nil => simp [annotate,annotateOver] at hs
    | cons A s =>
      rw [annotate_cons] at hs
      have hpair := List.cons.inj hs
      have hfst : a.top=A := congrArg Prod.fst hpair.1
      have hg : g=summary M F s := congrArg Prod.snd hpair.1
      have hsource : a.source=q := congrArg Prod.fst hq
      have hs0 := hpair.2
      subst A g q s0
      have hnextq : (liftRule M F a (summary M F s) b).target =
          (a.target,summary M F (a.push++s)) := by simp [liftRule,summary_append]
      have hnexts : (liftRule M F a (summary M F s) b).push++annotate M F s =
          annotate M F (a.push++s) := by simp [liftRule,annotate_append]
      obtain ⟨p,t,hpq,hts,hrun⟩:=ih hnextq hnexts
      refine ⟨p,t,hpq,hts,?_⟩
      have hn := Run.step a ha hrun
      simpa [liftRule,hb,option_toList_map_some,List.map_append] using hn

noncomputable def finals (F : Finset Q) : Finset (State Q) := by
  classical
  exact Finset.univ.filter fun qg => (qg.1,true)∈qg.2

/-- Deterministic PDA recognition with an explicit single final sentinel
admits an equivalent finite deterministic PDA with no sentinel. The state
annotation records regular stack summaries; the machine never guesses EOF. -/
theorem accepts_marker_iff (M : Machine (Option T) Q S) (F : Finset Q)
    (q : Q) (s : List S) (w : List T) :
    (∃ p t n,p∈F ∧ Run M q s (w.map some++[none]) p t n) ↔
    (∃ p t n,p∈finals F ∧ Run (machine M F) (q,summary M F s)
       (annotate M F s) w p t n) := by
  classical
  constructor
  · rintro ⟨p,t,n,hp,h⟩
    obtain ⟨r,z,a,b,ha,hb,_⟩:=h.splitInput (u:=w.map some) (v:=[none]) rfl
    have hg : Good (M:=M) F r true z := ⟨p,t,b,hp,hb⟩
    have hm : (r,true)∈summary M F z := (mem_summary F r true z).mpr hg
    refine ⟨(r,summary M F z),annotate M F z,a,?_,lift_run F ha rfl⟩
    simpa [finals] using hm
  · rintro ⟨p,t,n,hp,h⟩
    obtain ⟨r,z,rfl,rfl,hr⟩:=unlift_run F h rfl rfl
    have hm : (r,true)∈summary M F z := by simpa [finals] using hp
    obtain ⟨u,v,k,hu,hgood⟩:=(mem_summary F r true z).mp hm
    exact ⟨u,v,n+k,hu,hr.append hgood⟩

#print axioms machine_deterministic
#print axioms accepts_marker_iff

end Finite
end Endmarker
end ClickomaniaPDA

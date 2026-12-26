module
public import LRGrammar
public import LRViability
@[expose] public section
namespace ClickomaniaPDA.GrammarLR
open List Symbol
variable {T : Type} {g : ContextFreeGrammar T}
abbrev RTag (g : ContextFreeGrammar T) := {r : GrammarRule g // r∈g.rules}
abbrev StackSym (g : ContextFreeGrammar T) := Option (Symbol T g.NT)
noncomputable def rhsBuffer (r : RTag g) : LR.Buffer (Symbol T g.NT) (ClickomaniaPumping.branchBound g) :=
  ⟨r.val.output.reverse,by simpa using ClickomaniaPumping.branchBound_rule r.property⟩

inductive C (g : ContextFreeGrammar T) (l : ℕ) where
  | fill (b : LR.Buffer T l) (eof : Bool)
  | act (b : LR.Buffer T l) (eof : Bool)
  | pop (b : LR.Buffer T l) (eof : Bool) (r : RTag g)
      (rem : LR.Buffer (Symbol T g.NT) (ClickomaniaPumping.branchBound g))
  | checkEnd
  | done

noncomputable instance [Fintype T] [Fintype g.NT] (l : ℕ) : Fintype (C g l) := by
  classical
  let K := (LR.Buffer T l × Bool) ⊕ (LR.Buffer T l × Bool) ⊕
    (LR.Buffer T l × Bool × RTag g × LR.Buffer (Symbol T g.NT) (ClickomaniaPumping.branchBound g)) ⊕ Unit ⊕ Unit
  letI : Fintype K := inferInstance
  let f : C g l → K := fun c => match c with
    | .fill b e => .inl (b,e)
    | .act b e => .inr (.inl (b,e))
    | .pop b e r rem => .inr (.inr (.inl (b,e,r,rem)))
    | .checkEnd => .inr (.inr (.inr (.inl ())))
    | .done => .inr (.inr (.inr (.inr ())))
  let back : K → C g l := fun c => match c with
    | .inl (b,e) => .fill b e
    | .inr (.inl (b,e)) => .act b e
    | .inr (.inr (.inl (b,e,r,rem))) => .pop b e r rem
    | .inr (.inr (.inr (.inl ()))) => .checkEnd
    | .inr (.inr (.inr (.inr ()))) => .done
  exact Fintype.ofInjective f (Function.LeftInverse.injective (show Function.LeftInverse back f from by
    intro a; cases a <;> rfl))

/-- Stack words are reversed, with one permanent bottom symbol until acceptance. -/
def encode (s : Form g) : List (StackSym g) := s.reverse.map some ++ [none]

@[simp] theorem encode_nil : encode (g:=g) []=[none] := rfl

theorem encode_append (s v : Form g) : encode (s++v)=v.reverse.map some++encode s := by
  simp [encode,List.reverse_append,List.append_assoc]

theorem encode_one (s : Form g) (a : Symbol T g.NT) : encode (s++[a])=some a::encode s := by
  rw [encode_append]; rfl

theorem encode_injective : Function.Injective (encode (g:=g)) := by
  intro a b h
  have h' := List.append_cancel_right h
  have h'' : a.reverse=b.reverse := List.map_injective_iff.mpr (fun a b h=>Option.some.inj h) h'
  exact List.reverse_injective h''

/-- A physical continuation must have exactly one final endmarker, unless it has already
been prefetched. In either case the logical continuation includes the live buffer. -/
def Pending {l : ℕ} (b : LR.Buffer T l) (eof : Bool) (physical : List (Option T)) (logical : List T) : Prop :=
  if eof then physical=[] ∧ logical=b.val
  else ∃ v, physical=v.map some++[none] ∧ logical=b.val++v

theorem pending_take {l : ℕ} {b : LR.Buffer T l} {eof : Bool} {w : List (Option T)} {v : List T}
    (h : Pending b eof w v) (full : b.val.length=l ∨ eof=true) : v.take l=b.val := by
  cases eof with
  | true =>
    obtain ⟨rfl,rfl⟩:=h
    exact List.take_of_length_le b.property
  | false =>
    obtain ⟨z,_,rfl⟩:=h
    have he : b.val.length=l := by simpa using full
    calc
      (b.val++z).take l = (b.val++z).take b.val.length := congrArg (fun n=>(b.val++z).take n) he.symm
      _ = b.val := by simp

theorem pending_read {l : ℕ} {b : LR.Buffer T l} {a : T} {w : List (Option T)} {v : List T}
    (h : b.val.length<l) (p : Pending (b.appendOne a h) false w v) :
    Pending b false (some a::w) v := by
  obtain ⟨z,rfl,rfl⟩:=p
  exact ⟨a::z,by simp,by simp [LR.Buffer.appendOne,List.append_assoc]⟩

theorem pending_eof {l : ℕ} {b : LR.Buffer T l} {w : List (Option T)} {v : List T}
    (p : Pending b true w v) : Pending b false (none::w) v := by
  obtain ⟨rfl,rfl⟩:=p
  exact ⟨[],by simp,by simp⟩

theorem pending_shift {l : ℕ} {b : LR.Buffer T l} {eof : Bool} {a : T}
    {w : List (Option T)} {v : List T} (h : b.val.head?=some a) (p : Pending b.tail eof w v) :
    Pending b eof w (a::v) := by
  have hb : b.val=a::b.val.tail := by cases hb : b.val <;> simp_all
  cases eof with
  | false =>
    obtain ⟨z,rfl,rfl⟩:=p
    exact ⟨z,rfl,by
      change a::(b.val.tail++z)=b.val++z
      rw [←List.cons_append,←hb]⟩
  | true =>
    obtain ⟨rfl,rfl⟩:=p
    exact ⟨rfl,hb.symm⟩

/-- Literal primitive transitions. Only the act phase has a nondeterministic choice;
all candidate reductions are checked against every RHS symbol before completing. -/
inductive Prim (g : ContextFreeGrammar T) (l : ℕ) : Rule (Option T) (C g l) (StackSym g) → Prop where
  | readSome (b : LR.Buffer T l) (h : b.val.length<l) (a : T) (s : StackSym g) :
    Prim g l ⟨.fill b false,s,some (some a),.fill (b.appendOne a h) false,[s]⟩
  | readEOF (b : LR.Buffer T l) (h : b.val.length<l) (s : StackSym g) :
    Prim g l ⟨.fill b false,s,some none,.fill b true,[s]⟩
  | filled (b : LR.Buffer T l) (e : Bool) (h : b.val.length=l ∨ e=true) (s : StackSym g) :
    Prim g l ⟨.fill b e,s,none,.act b e,[s]⟩
  | shift (b : LR.Buffer T l) (e : Bool) (a : T) (h : b.val.head?=some a) (s : StackSym g) :
    Prim g l ⟨.act b e,s,none,.fill b.tail e,[some (terminal a),s]⟩
  | reduce (b : LR.Buffer T l) (e : Bool) (r : RTag g) (s : StackSym g) :
    Prim g l ⟨.act b e,s,none,.pop b e r (rhsBuffer r),[s]⟩
  | accept (b : LR.Buffer T l) (h : b.val=[]) :
    Prim g l ⟨.act b true,some (nonterminal g.initial),none,.checkEnd,[]⟩
  | popHead (b : LR.Buffer T l) (e : Bool) (r : RTag g)
      (rem : LR.Buffer (Symbol T g.NT) (ClickomaniaPumping.branchBound g))
      (a : Symbol T g.NT) (h : rem.val.head?=some a) :
    Prim g l ⟨.pop b e r rem,some a,none,.pop b e r rem.tail,[]⟩
  | popEnd (b : LR.Buffer T l) (e : Bool) (r : RTag g)
      (rem : LR.Buffer (Symbol T g.NT) (ClickomaniaPumping.branchBound g))
      (h : rem.val=[]) (s : StackSym g) :
    Prim g l ⟨.pop b e r rem,s,none,.act b e,[some (nonterminal r.val.input),s]⟩
  | checkEnd : Prim g l ⟨.checkEnd,none,none,.done,[]⟩

theorem Prim.bounded {l : ℕ} {r : Rule (Option T) (C g l) (StackSym g)} (h : Prim g l r) : r.push.length≤2 := by
  cases h <;> simp

section FiniteMachine
variable [Fintype T] [Fintype g.NT]

abbrev Candidate (g : ContextFreeGrammar T) (l : ℕ) :=
  C g l × StackSym g × Option (Option T) × C g l × LR.Buffer (StackSym g) 2

def toRule {l : ℕ} (c : Candidate g l) : Rule (Option T) (C g l) (StackSym g) :=
  ⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2.val⟩

noncomputable def parser (g : ContextFreeGrammar T) [Fintype g.NT] (l : ℕ) : Machine (Option T) (C g l) (StackSym g) := by
  classical
  exact ((Finset.univ : Finset (Candidate g l)).filter (fun c=>Prim g l (toRule c))).toList.map toRule

theorem mem_parser {l : ℕ} {r : Rule (Option T) (C g l) (StackSym g)} :
    r∈parser g l ↔ Prim g l r := by
  classical
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp h
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2
  · intro h
    let c : Candidate g l := ⟨r.source,r.top,r.letter,r.target,⟨r.push,h.bounded⟩⟩
    exact List.mem_map.mpr ⟨c,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),by cases r; rfl⟩

end FiniteMachine

/-- A parser can stop at the first bottom marker. Any stack below it is irrelevant
for an arbitrary configuration; from the actual initial stack there is no such suffix. -/
def Sem {l : ℕ} (c : C g l) (s : List (StackSym g)) (w : List (Option T)) : Prop :=
  match c with
  | .done => w=[]
  | .checkEnd => ∃ junk, s=none::junk ∧ w=[]
  | .fill b e | .act b e => ∃ p junk v, s=encode p++junk ∧ Pending b e w v ∧ Finish g p v
  | .pop b e r rem => ∃ p junk v, s=rem.val.map some++encode p++junk ∧ Pending b e w v ∧
      Finish g (p++[nonterminal r.val.input]) v

theorem encode_prefix_unique {p q : Form g} {junk : List (StackSym g)}
    (h : encode p++junk=encode q) : p=q := by
  have aux : ∀ (a b : Form g), a.map some++none::junk=b.map some++[none] → a=b := by
    intro a
    induction a with
    | nil => intro b hb; cases b <;> simp_all
    | cons x a ih =>
      intro b hb
      cases b with
      | nil => simp at hb
      | cons y b =>
        simp only [List.map_cons,List.cons_append,List.cons.injEq,Option.some.injEq] at hb
        obtain ⟨rfl,hb⟩:=hb
        rw [ih _ hb]
  apply List.reverse_injective
  exact aux _ _ (by simpa [encode,List.append_assoc] using h)

theorem Sem.back {l : ℕ} {r : Rule (Option T) (C g l) (StackSym g)} (h : Prim g l r)
    {s : List (StackSym g)} {w : List (Option T)} (tail : Sem r.target (r.push++s) w) :
    Sem r.source (r.top::s) (r.letter.toList++w) := by
  cases h with
  | readSome b h a q =>
    obtain ⟨p,junk,v,he,hp,hf⟩:=tail
    exact ⟨p,junk,v,he,pending_read h hp,hf⟩
  | readEOF b h q =>
    obtain ⟨p,junk,v,he,hp,hf⟩:=tail
    exact ⟨p,junk,v,he,pending_eof hp,hf⟩
  | filled b e h q => exact tail
  | shift b e a h q =>
    obtain ⟨p,junk,v,he,hp,hf⟩:=tail
    cases p using List.reverseRecOn with
    | nil => simp [encode] at he
    | append_singleton p x =>
      rw [encode_one] at he
      simp only [List.cons_append,List.nil_append,List.cons.injEq,Option.some.injEq] at he
      obtain ⟨rfl,he⟩:=he
      exact ⟨p,junk,a::v,he,pending_shift h hp,.shift a hf⟩
  | reduce b e r q =>
    obtain ⟨p,junk,v,he,hp,hf⟩:=tail
    exact ⟨p++r.val.output,junk,v,by simpa [rhsBuffer,encode_append,List.append_assoc] using he,hp,.reduce p r.val v r.property hf⟩
  | accept b h =>
    obtain ⟨junk,he,rfl⟩:=tail
    exact ⟨[nonterminal g.initial],junk,[],by simpa [encode,he],⟨rfl,h.symm⟩,.done⟩
  | popHead b e r rem a h =>
    obtain ⟨p,junk,v,he,hp,hf⟩:=tail
    have hb : rem.val=a::rem.val.tail := by cases hh : rem.val <;> simp_all
    exact ⟨p,junk,v,by
      change some a::s=rem.val.map some++encode p++junk
      rw [hb,List.map_cons,List.cons_append,List.cons_append]
      exact congrArg (List.cons _) he,hp,hf⟩
  | popEnd b e r rem h q =>
    obtain ⟨p,junk,v,he,hp,hf⟩:=tail
    cases p using List.reverseRecOn with
    | nil => simp [encode] at he
    | append_singleton p x =>
      rw [encode_one] at he
      simp only [List.cons_append,List.nil_append,List.cons.injEq,Option.some.injEq] at he
      obtain ⟨rfl,he⟩:=he
      exact ⟨p,junk,v,by simpa [h] using he,hp,hf⟩
  | checkEnd => exact ⟨s,rfl,tail⟩

section FiniteMachine
variable [Fintype T] [Fintype g.NT]

theorem Run.sem {l : ℕ} {c : C g l} {s t : List (StackSym g)} {w : List (Option T)} {n : ℕ}
    (h : ClickomaniaPDA.Run (parser g l) c s w .done t n) : Sem c s w := by
  generalize eq : C.done (g:=g) (l:=l) = d at h
  induction h with
  | nil c s => subst c; rfl
  | step r hr tail ih => exact Sem.back (mem_parser.mp hr) (ih eq)

end FiniteMachine
section FiniteMachine
variable [Fintype T] [Fintype g.NT]

def DoneFrom {l : ℕ} (c : C g l) (s : List (StackSym g)) (w : List (Option T)) : Prop :=
  ∃ t n, ClickomaniaPDA.Run (parser g l) c s w .done t n

theorem DoneFrom.back {l : ℕ} {r : Rule (Option T) (C g l) (StackSym g)} (h : Prim g l r)
    {s : List (StackSym g)} {w : List (Option T)} (tail : DoneFrom r.target (r.push++s) w) :
    DoneFrom r.source (r.top::s) (r.letter.toList++w) := by
  obtain ⟨t,n,ht⟩:=tail
  exact ⟨t,n+1,.step r (mem_parser.mpr h) ht⟩

theorem done_zero {l : ℕ} (s : List (StackSym g)) : DoneFrom (C.done (g:=g) (l:=l)) s [] :=
  ⟨s,0,.nil _ _⟩

theorem done_check {l : ℕ} : DoneFrom (C.checkEnd (g:=g) (l:=l)) [none] [] := by
  exact DoneFrom.back Prim.checkEnd (done_zero [])

theorem encode_nonempty (p : Form g) : encode p ≠ [] := by simp [encode]

theorem fill_complete {l : ℕ} (b : LR.Buffer T l) (e : Bool) (s : List (StackSym g))
    (hs : s≠[]) {w : List (Option T)} {v : List T} (hp : Pending b e w v)
    (cont : ∀ (b' : LR.Buffer T l) (e' : Bool) (w' : List (Option T)), Pending b' e' w' v →
      (b'.val.length=l ∨ e'=true) → DoneFrom (C.act (g:=g) b' e') s w') :
    DoneFrom (C.fill (g:=g) b e) s w := by
  cases s with
  | nil => contradiction
  | cons q s =>
    by_cases full : b.val.length=l ∨ e=true
    · exact DoneFrom.back (Prim.filled b e full q) (cont b e w hp full)
    have he : e=false := by cases e <;> simp_all
    subst e
    have hlt : b.val.length<l := by have h:=b.property; simp at full; omega
    obtain ⟨z,rfl,rfl⟩:=hp
    cases z with
    | nil =>
      have p : Pending b true [] (b.val++[]) := ⟨rfl,by simp⟩
      have htail := cont b true [] p (.inr rfl)
      have hact := DoneFrom.back (Prim.filled b true (.inr rfl) q) htail
      exact DoneFrom.back (Prim.readEOF b hlt q) hact
    | cons a z =>
      have p : Pending (b.appendOne a hlt) false (z.map some++[none]) (b.val++a::z) :=
        ⟨z,rfl,by simp [LR.Buffer.appendOne,List.append_assoc]⟩
      have htail := fill_complete (b.appendOne a hlt) false (q::s) (by simp) p cont
      exact DoneFrom.back (Prim.readSome b hlt a q) htail
termination_by l-b.val.length
decreasing_by simp [LR.Buffer.appendOne]; omega

theorem pop_complete {l : ℕ} (b : LR.Buffer T l) (e : Bool) (r : RTag g)
    (rem : LR.Buffer (Symbol T g.NT) (ClickomaniaPumping.branchBound g)) (p : Form g)
    (w : List (Option T)) (h : DoneFrom (C.act b e) (encode (p++[nonterminal r.val.input])) w) :
    DoneFrom (C.pop b e r rem) (rem.val.map some++encode p) w := by
  cases hrem : rem.val with
  | nil =>
    obtain ⟨q,s,he⟩:=List.exists_cons_of_ne_nil (encode_nonempty p)
    rw [encode_one,he] at h
    simpa [he,hrem] using DoneFrom.back (Prim.popEnd b e r rem hrem q) h
  | cons a tail =>
    have hnext := pop_complete b e r rem.tail p w h
    have hhead : rem.val.head?=some a := by simp [hrem]
    have hnext' : DoneFrom (C.pop b e r rem.tail) ([]++(tail.map some++encode p)) w := by
      simpa [LR.Buffer.tail,hrem] using hnext
    simpa [hrem] using DoneFrom.back (Prim.popHead b e r rem a hhead) hnext'
termination_by rem.val.length
decreasing_by simp [LR.Buffer.tail,hrem]

theorem pending_shift_inv {l : ℕ} {b : LR.Buffer T l} {e : Bool} {w : List (Option T)} {v : List T} {a : T}
    (h : b.val.head?=some a) (hp : Pending b e w (a::v)) : Pending b.tail e w v := by
  have hb : b.val=a::b.val.tail := by cases hh : b.val <;> simp_all
  cases e with
  | true =>
    obtain ⟨rfl,hv⟩:=hp
    exact ⟨rfl,by
      change v=b.val.tail
      rw [hb] at hv
      exact (List.cons.inj hv).2⟩
  | false =>
    obtain ⟨z,rfl,hv⟩:=hp
    exact ⟨z,rfl,by
      change v=b.val.tail++z
      rw [hb,List.cons_append] at hv
      exact (List.cons.inj hv).2⟩

theorem Finish.act_complete {l : ℕ} (hl : 0<l) {p : Form g} {v : List T}
    (h : Finish g p v) (b : LR.Buffer T l) (e : Bool) (w : List (Option T))
    (hp : Pending b e w v) (full : b.val.length=l ∨ e=true) : DoneFrom (C.act b e) (encode p) w := by
  induction h generalizing b e w with
  | done =>
    have hb : b.val=[] := by simpa using (pending_take hp full).symm
    have he : e=true := by
      rcases full with hf|he
      · simp [hb] at hf
        omega
      · exact he
    subst e
    obtain ⟨rfl,_⟩:=hp
    simpa [encode] using DoneFrom.back (Prim.accept b hb) (done_check (g:=g) (l:=l))
  | @shift s v a tail ih =>
    have hb : b.val.head?=some a := by
      rw [←pending_take hp full]
      cases l with
      | zero => omega
      | succ l => rfl
    have p : Pending b.tail e w v := pending_shift_inv hb hp
    have hfill := fill_complete b.tail e (encode (s++[terminal a])) (encode_nonempty _) p
      (fun b' e' w' hp' hf=>ih b' e' w' hp' hf)
    obtain ⟨q,rest,he⟩:=List.exists_cons_of_ne_nil (encode_nonempty s)
    rw [encode_one,he] at hfill
    simpa [he] using DoneFrom.back (Prim.shift b e a hb q) hfill
  | reduce p r v hr tail ih =>
    let tag : RTag g := ⟨r,hr⟩
    have hpop := pop_complete b e tag (rhsBuffer tag) p w (ih b e w hp full)
    have he : (rhsBuffer tag).val.map some++encode p=encode (p++r.output) := by simp [rhsBuffer,tag,encode_append]
    rw [he] at hpop
    obtain ⟨q,rest,hs⟩:=List.exists_cons_of_ne_nil (encode_nonempty (p++r.output))
    rw [hs] at hpop
    simpa [hs] using DoneFrom.back (Prim.reduce b e tag q) hpop

theorem parser_complete {l : ℕ} (hl : 0<l) (w : List T) (hw : w ∈ g.language) :
    DoneFrom (C.fill (g:=g) (LR.Buffer.empty l) false) [none] (w.map some++[none]) := by
  have hp : Pending (LR.Buffer.empty l) false (w.map some++[none]) w := ⟨w,rfl,rfl⟩
  have hf := (finish_start_iff w).mpr hw
  exact fill_complete (LR.Buffer.empty l) false [none] (by simp) hp
    (fun b e v p full=>hf.act_complete hl b e v p full)

theorem parser_sound {l : ℕ} (w : List T)
    (h : DoneFrom (C.fill (g:=g) (LR.Buffer.empty l) false) [none] (w.map some++[none])) : w ∈ g.language := by
  obtain ⟨t,n,hr⟩:=h
  obtain ⟨p,junk,v,he,hp,hf⟩:=Run.sem hr
  have hpe : p=[] := encode_prefix_unique (g:=g) (q:=[]) he.symm
  subst p
  obtain ⟨z,he,hv⟩:=hp
  have hz := List.append_cancel_right he
  have hz' : w=z := List.map_injective_iff.mpr (fun x y h=>Option.some.inj h) hz
  subst z
  have hv' : v=w := hv
  subst v
  exact (finish_start_iff w).mp hf

end FiniteMachine

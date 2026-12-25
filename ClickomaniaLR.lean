module
public import ClickomaniaEndmarkerNonDeterministic
public import Mathlib.Tactic

@[expose] public section
namespace ClickomaniaPDA.LR
noncomputable section
open List
variable {T Q N : Type}

/-- A finite local pushdown instruction either rejects, performs one forced
epsilon operation, or consumes one input symbol (possibly the sentinel).
There is no instruction that offers both an epsilon and a read operation. -/
inductive Instr (I C S : Type) where
  | halt
  | eps (target : C) (push : List S)
  | read (next : I → C × List S)

def emit [Fintype I] (q : C) (s : S) : Instr I C S → Machine I C S
  | .halt => []
  | .eps p t => [⟨q,s,none,p,t⟩]
  | .read f => (Finset.univ : Finset I).toList.map fun a =>
      ⟨q,s,some a,(f a).1,(f a).2⟩

def compile [Fintype I] [Fintype C] [Fintype S]
    (dispatch : C → S → Instr I C S) : Machine I C S :=
  (Finset.univ : Finset C).toList.flatMap fun q =>
    (Finset.univ : Finset S).toList.flatMap fun s => emit q s (dispatch q s)

theorem mem_emit_iff [Fintype I] (q : C) (s : S) (i : Instr I C S)
    (r : Rule I C S) : r∈emit q s i ↔
      r.source=q ∧ r.top=s ∧
      match i with
      | .halt => False
      | .eps p t => r.letter=none ∧ r.target=p ∧ r.push=t
      | .read f => ∃ a,r.letter=some a ∧ r.target=(f a).1 ∧ r.push=(f a).2 := by
  cases r
  cases i <;> simp [emit,Rule.mk.injEq] <;> aesop

theorem mem_compile_iff [Fintype I] [Fintype C] [Fintype S]
    (d : C→S→Instr I C S) (r : Rule I C S) :
    r∈compile d ↔ r∈emit r.source r.top (d r.source r.top) := by
  simp only [compile,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨q,s,h⟩
    have hh := (mem_emit_iff q s (d q s) r).mp h
    simpa [←hh.1,←hh.2.1] using h
  · exact fun h => ⟨r.source,r.top,h⟩

theorem compile_det [Fintype I] [Fintype C] [Fintype S]
    (d : C→S→Instr I C S) : Deterministic (compile d) := by
  intro a ha b hb hq hs hl
  have ha' := (mem_emit_iff a.source a.top _ a).mp ((mem_compile_iff d a).mp ha)
  have hb' := (mem_emit_iff b.source b.top _ b).mp ((mem_compile_iff d b).mp hb)
  rw [←hq,←hs] at hb'
  cases hd : d a.source a.top with
  | halt => simp [hd] at ha'
  | eps p t =>
    simp [hd] at ha' hb'
    cases a; cases b
    simp_all [Rule.mk.injEq]
  | read f =>
    simp only [hd] at ha' hb'
    obtain ⟨x,hx,ht,hu⟩:=ha'.2.2
    obtain ⟨y,hy,ht',hu'⟩:=hb'.2.2
    have he : x=y := by simpa [hx,hy] using hl
    subst y
    cases a; cases b
    simp_all [Rule.mk.injEq]

/-- A bounded live lookahead is a finite list of at most k terminals. -/
def Buffer (T : Type) (k : ℕ) := {w : List T // w.length≤k}

noncomputable instance bufferFinite [Finite T] (k : ℕ) : Finite (Buffer T k) := by
  apply Finite.of_injective (fun b : Buffer T k => fun i : Fin k => b.val[i.val]?)
  intro a b h
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i<k
  · exact congrFun h ⟨i,hi⟩
  · have ha : a.val.length ≤ i := le_trans a.property (by omega)
    have hb : b.val.length ≤ i := le_trans b.property (by omega)
    simp [List.getElem?_eq_none ha,List.getElem?_eq_none hb]

noncomputable instance [Finite T] (k : ℕ) : Fintype (Buffer T k) := Fintype.ofFinite _

def Buffer.empty (k : ℕ) : Buffer T k := ⟨[],Nat.zero_le k⟩
def Buffer.appendOne (b : Buffer T k) (a : T) (h : b.val.length<k) : Buffer T k :=
  ⟨b.val++[a],List.length_append.trans_le (Nat.succ_le_of_lt h)⟩
def Buffer.tail (b : Buffer T k) : Buffer T k :=
  ⟨b.val.tail,List.length_tail.trans_le ((Nat.sub_le _ _).trans b.property)⟩

/-- The finite LR action table has an explicit shift, fixed RHS pop count,
goto nonterminal, accept, and reject action. -/
inductive Action (Q N : Type) (m : ℕ) where
  | reject
  | shift (q : Q)
  | reduce (len : Fin (m+1)) (nt : N)
  | accept

structure Table (T Q N : Type) (k m : ℕ) where
  action : Q → Buffer T k → Bool → Action Q N m
  goto : Q → N → Option Q

/-- Buffer fill, table dispatch and bounded reduction counters all live
in finite control. The only unbounded memory is the LR state stack. -/
inductive Control (T N : Type) (k m : ℕ) where
  | fill (b : Buffer T k) (eof : Bool)
  | act (b : Buffer T k) (eof : Bool)
  | pop (b : Buffer T k) (eof : Bool) (n : Fin (m+1)) (nt : N)
  | done
  deriving Fintype

/-- Exact small-step implementation of the shift/reduce parser. EOF is
read once; thereafter buffered symbols are shifted until none remain.
A reduction pops one state per epsilon step, then uses the table's goto.
An empty stack cannot execute any further operation. -/
def dispatch (p : Table T Q N k m) (c : Control T N k m) (s : Q) :
    Instr (Option T) (Control T N k m) Q :=
  match c with
  | .done => .halt
  | .fill b eof =>
    if eof then .eps (.act b true) [s]
    else if h : b.val.length<k then
      .read (fun a => match a with
        | none => (.act b true, [s])
        | some x => (.fill (b.appendOne x h) false,[s]))
    else .eps (.act b false) [s]
  | .act b eof =>
    match p.action s b eof with
    | .reject => .halt
    | .accept => if eof && b.val.isEmpty then .eps .done [s] else .halt
    | .shift q => if b.val.isEmpty then .halt else .eps (.fill b.tail eof) [q,s]
    | .reduce n nt => .eps (.pop b eof n nt) [s]
  | .pop b eof n nt =>
    if n.val=0 then
      match p.goto s nt with
      | none => .halt
      | some q => .eps (.act b eof) [q,s]
    else .eps (.pop b eof ⟨n.val-1,lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ nt) []

/-- Independent operational semantics of the instruction interpreter:
epsilon instructions preserve the unread input, read instructions
consume exactly one symbol. -/
inductive Exec (d : C→S→Instr I C S) : C→List S→List I→C→List S→Prop where
  | stop (q : C) (s : List S) : Exec d q s [] q s
  | eps {q s p t u v w r} (h : d q s=.eps p t)
      (tail : Exec d p (t++u) w r v) : Exec d q (s::u) w r v
  | read {q s p t u v w r a f} (h : d q s=.read f)
      (he : f a=(p,t)) (tail : Exec d p (t++u) w r v) :
      Exec d q (s::u) (a::w) r v

theorem exec_compile_iff [Fintype I] [Fintype C] [Fintype S]
    (d : C→S→Instr I C S) (q : C) (s : List S) (w : List I) (p : C) (t : List S) :
    Exec d q s w p t ↔ ∃ n,Run (compile d) q s w p t n := by
  constructor
  · intro h
    induction h with
    | stop q s => exact ⟨0,.nil _ _⟩
    | @eps q s p t u v w r he tail ih =>
      obtain ⟨n,hr⟩:=ih
      let rule : Rule I C S := ⟨q,s,none,p,t⟩
      have hm : rule∈compile d := by
        rw [mem_compile_iff,mem_emit_iff]
        simp [rule,he]
      exact ⟨n+1,by simpa [rule] using Run.step rule hm hr⟩
    | @read q s p t u v w r a f he hf tail ih =>
      obtain ⟨n,hr⟩:=ih
      let rule : Rule I C S := ⟨q,s,some a,p,t⟩
      have hm : rule∈compile d := by
        rw [mem_compile_iff,mem_emit_iff]
        exact ⟨rfl,rfl,by simpa [rule,he,hf]⟩
      exact ⟨n+1,by simpa [rule] using Run.step rule hm hr⟩
  · rintro ⟨n,h⟩
    induction h with
    | nil q s => exact .stop _ _
    | @step rule hm s w q t n tail ih =>
      have he := (mem_emit_iff _ _ _ rule).mp ((mem_compile_iff d rule).mp hm)
      cases hd : d rule.source rule.top with
      | halt => simp [hd] at he
      | eps p v =>
        have hh : rule.letter=none ∧ rule.target=p ∧ rule.push=v := by simpa [hd] using he.2.2
        rcases hh with ⟨hl,ht,hv⟩
        have hh' : d rule.source rule.top=.eps rule.target rule.push := by simpa [ht,hv] using hd
        simpa [hl] using Exec.eps (u:=s) hh' ih
      | read f =>
        have hh : ∃ a,rule.letter=some a ∧ rule.target=(f a).1 ∧ rule.push=(f a).2 := by simpa [hd] using he.2.2
        rcases hh with ⟨a,hl,ht,hv⟩
        have hh' : f a=(rule.target,rule.push) := by rw [ht,hv]
        simpa [hl] using Exec.read (u:=s) (a:=a) hd hh' ih

def AcceptsTable (p : Table T Q N k m) (q : Q) (w : List T) : Prop :=
  ∃ s,Exec (dispatch p) (.fill (Buffer.empty k) false) [q]
    (w.map some++[none]) .done s

/-- No deterministic finite bounded lookahead shift/reduce table,
with arbitrary fixed lookahead and maximum RHS size, recognizes the
winner language over two or more colors. -/
theorem no_lr_table [Fintype Q] [Fintype N] {c : ℕ} (hc : 2≤c)
    (p : Table (Fin c) Q N k m) (q : Q) :
    ¬(∀ w,AcceptsTable p q w ↔ SameGame.Win w) := by
  classical
  intro h
  apply fin_winners_not_endmarker_dpda hc (compile (dispatch p))
    (.fill (Buffer.empty k) false) [q] {Control.done} (compile_det _)
  intro w
  rw [←h]
  unfold AcceptsTable
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨r,t,n,rfl,hr⟩
    exact ⟨t,(exec_compile_iff _ _ _ _ _ _).mpr ⟨n,hr⟩⟩
  · rintro ⟨t,ht⟩
    obtain ⟨n,hn⟩:=(exec_compile_iff _ _ _ _ _ _).mp ht
    exact ⟨.done,t,n,rfl,hn⟩

#print axioms no_lr_table
end
end ClickomaniaPDA.LR

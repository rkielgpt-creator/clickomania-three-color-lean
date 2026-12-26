module
public import ClickomaniaLR
@[expose] public section
namespace ClickomaniaPDA.GrammarLR
open List Symbol
variable {T : Type}
abbrev Form (g : ContextFreeGrammar T) := List (Symbol T g.NT)
abbrev GrammarRule (g : ContextFreeGrammar T) := ContextFreeRule T g.NT

/-- Rightmost derivations, using the standard distinguished initial production convention. -/
inductive Path (g : ContextFreeGrammar T) : Form g → Prop where
  | init : Path g [nonterminal g.initial]
  | step (p : Form g) (r : GrammarRule g) (w : List T) (hr : r ∈ g.rules)
      (prev : Path g (p ++ [nonterminal r.input] ++ w.map terminal)) :
      Path g (p ++ r.output ++ w.map terminal)

inductive Handle (g : ContextFreeGrammar T) : Form g → Form g → List T → Option (GrammarRule g) → Prop where
  | start : Handle g [] [nonterminal g.initial] [] none
  | rule (p : Form g) (r : GrammarRule g) (w : List T) (hr : r ∈ g.rules)
      (prev : Path g (p ++ [nonterminal r.input] ++ w.map terminal)) : Handle g p r.output w (some r)

def Completes (g : ContextFreeGrammar T) (s : Form g) : Prop :=
  ∃ w : List T, g.Derives s (w.map terminal)

/-- The Knuth rightmost-handle LR(k) condition: the right endpoint and the next k
terminals determine both the handle production and its position. -/
def LRk (g : ContextFreeGrammar T) (k : ℕ) : Prop :=
  ∀ (p β : Form g) (w : List T) (r : Option (GrammarRule g))
    (q δ : Form g) (x : List T) (s : Option (GrammarRule g)) (y : List T),
    Handle g p β w r → Handle g q δ x s →
    Completes g (p ++ β ++ w.map terminal) → Completes g (q ++ δ ++ x.map terminal) →
    p ++ β ++ y.map terminal = q ++ δ ++ x.map terminal →
    w.take k = y.take k → p=q ∧ r=s

variable {g : ContextFreeGrammar T}

theorem Path.derives {s : Form g} (h : Path g s) : g.Derives [nonterminal g.initial] s := by
  induction h with
  | init => rfl
  | step p r w hr prev ih => exact ih.trans_produces ⟨r,hr,ContextFreeRule.rewrites_of_exists_parts _ _ _⟩

/-- Exact successful bottom-up parser continuations. The stack is written from bottom to top. -/
inductive Finish (g : ContextFreeGrammar T) : Form g → List T → Prop where
  | done : Finish g [nonterminal g.initial] []
  | shift {s w} (a : T) (tail : Finish g (s++[terminal a]) w) : Finish g s (a::w)
  | reduce (p : Form g) (r : GrammarRule g) (w : List T) (hr : r∈g.rules)
      (tail : Finish g (p++[nonterminal r.input]) w) : Finish g (p++r.output) w

theorem Finish.path {s : Form g} {w : List T} (h : Finish g s w) : Path g (s++w.map terminal) := by
  induction h with
  | done => simpa using Path.init (g:=g)
  | shift a tail ih => simpa [List.append_assoc] using ih
  | reduce p r w hr tail ih => exact Path.step p r w hr ih

mutual
theorem feedTree {s : Symbol T g.NT} {w : List T} {h n : ℕ}
    (t : ClickomaniaPumping.PTree g s w h n) (p : Form g) (v : List T)
    (f : Finish g (p++[s]) v) : Finish g p (w++v) := by
  cases t with
  | leaf a => simpa using Finish.shift a f
  | branch r hr kids => exact feedForest kids p v (Finish.reduce p r v hr f)
termination_by 2*n
decreasing_by omega

theorem feedForest {s : Form g} {w : List T} {h n : ℕ}
    (t : ClickomaniaPumping.PForest g s w h n) (p : Form g) (v : List T)
    (f : Finish g (p++s) v) : Finish g p (w++v) := by
  cases t with
  | nil => simpa using f
  | @cons s ss w ws h hs n ns hd tl =>
    have hpos := hd.size_pos
    have f' := feedForest tl (p++[s]) v (by simpa [List.append_assoc] using f)
    simpa [List.append_assoc] using feedTree hd p (ws++v) f'
termination_by 2*n+1
decreasing_by all_goals omega
end

theorem finish_start_iff (w : List T) : Finish g [] w ↔ w∈g.language := by
  constructor
  · intro h; simpa using h.path.derives
  · intro h
    obtain ⟨d,n,t⟩:=ClickomaniaPumping.PTree.language.mp h
    simpa using feedTree t [] [] (by simpa using Finish.done (g:=g))

/-- A first successful action, distinguished from all subsequent shifts and reductions. -/
inductive Action (g : ContextFreeGrammar T) where
  | accept
  | shift (a : T)
  | reduce (r : GrammarRule g)

inductive First (g : ContextFreeGrammar T) : Form g → List T → Action g → Prop where
  | done : First g [nonterminal g.initial] [] .accept
  | shift {s w} (a : T) (tail : Finish g (s++[terminal a]) w) : First g s (a::w) (.shift a)
  | reduce (p : Form g) (r : GrammarRule g) (w : List T) (hr : r∈g.rules)
      (tail : Finish g (p++[nonterminal r.input]) w) : First g (p++r.output) w (.reduce r)

theorem First.finish {s : Form g} {w : List T} {a : Action g} (h : First g s w a) : Finish g s w := by
  cases h with
  | done => exact .done
  | shift a tail => exact .shift a tail
  | reduce p r w hr tail => exact .reduce p r w hr tail

/-- The first not-shift action supplies an actual rightmost handle. The endpoint
is at or beyond the current stack top, and is strictly beyond after a first shift. -/
theorem Finish.laterHandle {s : Form g} {w : List T} (h : Finish g s w) :
    ∃ p β x r, Handle g p β x r ∧ s++w.map terminal=p++β++x.map terminal ∧ s.length≤(p++β).length := by
  induction h with
  | done => exact ⟨[],[nonterminal g.initial],[],none,.start,by simp,by simp⟩
  | shift a tail ih =>
    obtain ⟨p,β,x,r,hh,he,hl⟩:=ih
    exact ⟨p,β,x,r,hh,by simpa [List.append_assoc] using he,by simp only [List.length_append,List.length_singleton] at hl ⊢; omega⟩
  | reduce p r w hr tail ih => exact ⟨p,r.output,w,some r,.rule p r w hr tail.path,rfl,le_rfl⟩

theorem First.laterHandle {s : Form g} {w : List T} {a : Action g} (h : First g s w a) :
    ∃ p β x r, Handle g p β x r ∧ s++w.map terminal=p++β++x.map terminal ∧
      match a with
      | .accept => r=none ∧ s=p++β
      | .reduce prod => r=some prod ∧ s=p++β
      | .shift _ => s.length<(p++β).length := by
  cases h with
  | done => exact ⟨[],[nonterminal g.initial],[],none,.start,by simp,rfl,by simp⟩
  | shift a tail =>
    obtain ⟨p,β,x,r,hh,he,hl⟩:=tail.laterHandle
    exact ⟨p,β,x,r,hh,by simpa [List.append_assoc] using he,by simp only [List.length_append,List.length_singleton] at hl ⊢; omega⟩
  | reduce p r w hr tail => exact ⟨p,r.output,w,some r,.rule p r w hr tail.path,rfl,rfl,rfl⟩

theorem Handle.rhs {p q β δ : Form g} {w v : List T} {r : Option (GrammarRule g)}
    (h1 : Handle g p β w r) (h2 : Handle g q δ v r) : β=δ := by
  cases h1 <;> cases h2 <;> rfl

theorem complete_append {s : Form g} (h : Completes g s) (w : List T) : Completes g (s++w.map terminal) := by
  obtain ⟨v,hv⟩:=h
  exact ⟨v++w,by simpa using hv.append_right (w.map terminal)⟩

theorem take_smaller {w v : List T} {k : ℕ} (h : w.take (k+1)=v.take (k+1)) : w.take k=v.take k := by
  have h' := congrArg (List.take k) h
  simpa [List.take_take,Nat.min_eq_left (Nat.le_succ k)] using h'

theorem First.shift_word {s : Form g} {w : List T} {a : T}
    (h : First g s w (.shift a)) : ∃ v, w=a::v := by
  cases h with
  | shift _ tail => exact ⟨_,rfl⟩

def actionRule (a : Action g) : Option (Option (GrammarRule g)) :=
  match a with
  | .accept => some none
  | .reduce r => some (some r)
  | .shift _ => none

/-- Comparing a successful immediate nonshift action to any successful first action. -/
theorem compare_nonshift {k : ℕ} (lr : LRk g k) {s : Form g} {w v : List T} {a b : Action g}
    (hs : Completes g s) (h1 : First g s w a) (h2 : First g s v b)
    (look : w.take (k+1)=v.take (k+1)) (ha : actionRule a ≠ none) : a=b := by
  obtain ⟨p,β,x,r,hp,he,hp'⟩:=h1.laterHandle
  obtain ⟨q,δ,y,z,hq,hf,hq'⟩:=h2.laterHandle
  have e : s=p++β ∧ actionRule a=some r := by
    cases a <;> simp_all [actionRule]
  have ex : w.map (terminal (N:=g.NT)) = x.map terminal := by
    rw [e.1] at he
    exact List.append_cancel_left he
  have ex' : w=x := List.map_injective_iff.mpr (fun a b h=>Symbol.terminal.inj h) ex
  subst x
  have h := lr p β w r q δ y z v hp hq
    (by rw [←e.1]; exact complete_append hs w)
    (hf ▸ complete_append hs v) (by rw [←e.1,hf]) (take_smaller look)
  obtain ⟨rfl,rfl⟩:=h
  have hrhs := Handle.rhs hp hq
  cases b with
  | shift b => rw [←hrhs,←e.1] at hq'; exact False.elim ((lt_irrefl _) hq')
  | accept => cases a <;> simp_all [actionRule]
  | reduce r' => cases a <;> simp_all [actionRule]

/-- A reachable (productive) parser stack has only one successful first action
when the compared remaining words agree on the next k+1 letters, including EOF. -/
theorem first_unique {k : ℕ} (lr : LRk g k) {s : Form g} {w v : List T} {a b : Action g}
    (hs : Completes g s) (h1 : First g s w a) (h2 : First g s v b)
    (look : w.take (k+1)=v.take (k+1)) : a=b := by
  by_cases ha : actionRule a ≠ none
  · exact compare_nonshift lr hs h1 h2 look ha
  by_cases hb : actionRule b ≠ none
  · exact (compare_nonshift lr hs h2 h1 look.symm hb).symm
  cases a <;> cases b <;> simp_all only [actionRule,ne_eq,not_not,Option.some_ne_none]
  rename_i a b
  obtain ⟨w',rfl⟩:=h1.shift_word
  obtain ⟨v',rfl⟩:=h2.shift_word
  have e := List.cons.inj (show a :: w'.take k = b :: v'.take k from look)
  rw [e.1]

#print axioms first_unique
#print axioms finish_start_iff
end ClickomaniaPDA.GrammarLR

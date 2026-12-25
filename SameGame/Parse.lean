module

public import SameGame.Ambiguity

@[expose] public section

/-!
# Leftmost parsing of useful nonterminals

A parse consumes a list of rules and produces a terminal word. For a fixed sentential
form its complete rule lists form a prefix code. Thus for an unambiguous sentential
form every concatenation of two subforms has unique terminal factorization. We use
only productive unambiguous nonterminals. Any rule at such a nonterminal whose
output is productive refers only to nonterminals in this same finite set.
-/

namespace SameGame.Parse
open Symbol List

variable {α : Type}

abbrev Form (g : ContextFreeGrammar α) := List (Symbol α g.NT)
abbrev Rules (g : ContextFreeGrammar α) := List (ContextFreeRule α g.NT)

inductive Run (g : ContextFreeGrammar α) : Form g → Rules g → List α → Prop where
  | nil : Run g [] [] []
  | emit (x : α) {s rs w} (h : Run g s rs w) : Run g (terminal x :: s) rs (x :: w)
  | useRule (r : ContextFreeRule α g.NT) (hr : r ∈ g.rules) {s rs w}
      (h : Run g (r.output ++ s) rs w) :
      Run g (nonterminal r.input :: s) (r :: rs) w

variable {g : ContextFreeGrammar α} {s t : Form g} {rs ts : Rules g} {w v : List α}

theorem Run.leftmost (h : Run g s rs w) (p : List α) :
    Leftmost g (p.map terminal ++ s) rs ((p ++ w).map terminal) := by
  induction h generalizing p with
  | nil => simpa using Leftmost.refl (g := g) (p.map terminal)
  | emit x _ ih => simpa using ih (p ++ [x])
  | @useRule r hr s rs w _ ih =>
    have hh := Leftmost.step r hr p s (show Leftmost g (p.map terminal ++ r.output ++ s) rs ((p ++ w).map terminal) by simpa using ih p)
    simpa using hh

theorem Run.print (g : ContextFreeGrammar α) (v : List α) :
    Run g (v.map terminal) [] v := by
  induction v with
  | nil => exact .nil
  | cons x _ ih => exact .emit x ih

theorem Run.append (h : Run g s rs w) (k : Run g t ts v) :
    Run g (s ++ t) (rs ++ ts) (w ++ v) := by
  induction h with
  | nil => exact k
  | emit x _ ih => exact .emit x ih
  | useRule r hr _ ih => exact .useRule r hr (by simpa using ih)

theorem Run.split (h : Run g (s ++ t) rs w) :
    ∃ a b u v, Run g s a u ∧ Run g t b v ∧ a ++ b = rs ∧ u ++ v = w := by
  generalize eq : s ++ t = z at h
  induction h generalizing s with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq
    exact ⟨[],[],[],[],.nil,.nil,rfl,rfl⟩
  | @emit x z rs w h ih =>
    cases s with
    | nil => simp at eq; subst t; exact ⟨[],_,[],_,.nil,.emit x h,rfl,rfl⟩
    | cons y s =>
      obtain ⟨rfl,he⟩ := List.cons.inj eq
      obtain ⟨a,b,u,v,ha,hb,rfl,rfl⟩ := ih he
      exact ⟨a,b,x :: u,v,.emit x ha,hb,rfl,rfl⟩
  | @useRule r hr z rs w h ih =>
    cases s with
    | nil => simp at eq; subst t; exact ⟨[],_,[],_,.nil,.useRule r hr h,rfl,rfl⟩
    | cons y s =>
      obtain ⟨rfl,he⟩ := List.cons.inj eq
      obtain ⟨a,b,u,v,ha,hb,rfl,rfl⟩ :=
        ih (s := r.output ++ s) (by rw [append_assoc]; exact congrArg (List.append _) he)
      exact ⟨r :: a,b,u,v,.useRule r hr ha,hb,rfl,rfl⟩

theorem Run.terminal_rules (h : Run g (v.map terminal) rs w) : rs = [] := by
  induction v generalizing rs w with
  | nil => cases h; rfl
  | cons x v ih =>
    rw [map_cons] at h
    cases h with
    | emit _ hh => exact ih hh

theorem Run.of_leftmost (h : Leftmost g s rs (w.map terminal)) : Run g s rs w := by
  generalize eq : w.map (terminal (N := g.NT)) = z at h
  induction h with
  | refl => rw [←eq]; exact Run.print g w
  | step r hr p q _ ih =>
    have k := ih eq
    rw [append_assoc] at k
    obtain ⟨a,b,u,v,ha,hb,rfl,rfl⟩ := k.split
    rw [append_assoc]
    obtain rfl := ha.terminal_rules
    exact ha.append (.useRule r hr hb)

theorem Run.deterministic (h : Run g s rs w) (k : Run g s ts v)
    {p q : Rules g} (eq : rs ++ p = ts ++ q) : w = v ∧ p = q := by
  induction h generalizing ts v with
  | nil => cases k; exact ⟨rfl,eq⟩
  | emit x _ ih =>
    cases k with
    | emit _ k =>
      obtain ⟨rfl,hpq⟩ := ih k eq
      exact ⟨rfl,hpq⟩
  | @useRule r hr s rs w h ih =>
    generalize ez : nonterminal r.input :: s = z at k
    cases k with
    | nil => cases ez
    | emit => cases ez
    | @useRule r' _ t ts v k =>
      obtain ⟨rfl,he⟩ := List.cons.inj eq
      obtain ⟨_,rfl⟩ := List.cons.inj ez
      exact ih k he

def Words (g : ContextFreeGrammar α) (s : Form g) (w : List α) : Prop := ∃ rs, Run g s rs w

def Good (g : ContextFreeGrammar α) (s : Form g) : Prop :=
  (∃ rs w, Run g s rs w) ∧
    ∀ {w rs ts}, Run g s rs w → Run g s ts w → rs = ts

theorem Words.initial (g : ContextFreeGrammar α) :
    Words g [nonterminal g.initial] = (fun w => w ∈ g.language) := by
  funext w
  apply propext
  rw [mem_language_iff_leftmost]
  exact ⟨fun ⟨rs,h⟩ => ⟨rs, by simpa using h.leftmost []⟩,
    fun ⟨rs,h⟩ => ⟨rs, Run.of_leftmost h⟩⟩

theorem Good.initial (h : ¬ Ambiguous g) (hp : ∃ w, w ∈ g.language) :
    Good g [nonterminal g.initial] := by
  obtain ⟨w,hw⟩ := hp
  have hp' : Words g [nonterminal g.initial] w := by rw [Words.initial]; exact hw
  obtain ⟨rs,hp⟩ := hp'
  refine ⟨⟨rs,w,hp⟩,?_⟩
  intro u xs ys hx hy
  by_contra hne
  exact h ⟨u,xs,ys,hne,by simpa using hx.leftmost [],by simpa using hy.leftmost []⟩

theorem Good.parts (hs : Good g (s ++ t)) : Good g s ∧ Good g t := by
  obtain ⟨⟨rs,w,h⟩,hu⟩ := hs
  obtain ⟨a,b,u,v,ha,hb,_,_⟩ := h.split
  refine ⟨⟨⟨a,u,ha⟩,?_⟩,⟨⟨b,v,hb⟩,?_⟩⟩
  · intro x r r' hx hx'
    exact List.append_cancel_right (hu (hx.append hb) (hx'.append hb))
  · intro x r r' hx hx'
    exact List.append_cancel_left (hu (ha.append hx) (ha.append hx'))

theorem Good.unique_split (hs : Good g (s ++ t)) (u v u' v' : List α)
    (h : Words g s u) (k : Words g t v) (h' : Words g s u') (k' : Words g t v')
    (eq : u ++ v = u' ++ v') : u = u' := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  obtain ⟨a',ha'⟩ := h'
  obtain ⟨b',hb'⟩ := k'
  have hx := ha.append hb
  rw [eq] at hx
  exact (ha.deterministic ha' (hs.2 hx (ha'.append hb'))).1

theorem Words.split (g : ContextFreeGrammar α) (s t : Form g) :
    Words g (s ++ t) = fun w => ∃ u v, Words g s u ∧ Words g t v ∧ u ++ v = w := by
  funext w
  apply propext
  constructor
  · rintro ⟨rs,h⟩
    obtain ⟨a,b,u,v,ha,hb,_,eq⟩ := h.split
    exact ⟨u,v,⟨a,ha⟩,⟨b,hb⟩,eq⟩
  · rintro ⟨u,v,⟨a,ha⟩,⟨b,hb⟩,rfl⟩
    exact ⟨_,ha.append hb⟩

theorem Run.input {i : g.NT} (h : Run g [nonterminal i] rs w) :
    ∃ r ∈ g.rules, r.input = i ∧ ∃ ts, Run g r.output ts w ∧ rs = r :: ts := by
  generalize he : [nonterminal i] = z at h
  cases h with
  | nil => cases he
  | emit => cases he
  | @useRule r hr s ts w hh =>
    simp only [List.cons.injEq,nonterminal.injEq] at he
    obtain ⟨rfl,hz⟩ := he
    subst s
    rw [append_nil] at hh
    exact ⟨r,hr,rfl,ts,hh,rfl⟩

theorem Run.one {i : g.NT} {r : ContextFreeRule α g.NT} (hr : r ∈ g.rules)
    (hi : r.input = i) (h : Run g r.output rs w) : Run g [nonterminal i] (r :: rs) w := by
  rw [← hi]
  exact .useRule r hr (by simpa using h)

end SameGame.Parse

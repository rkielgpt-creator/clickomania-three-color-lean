module

public import SameGame.Gaps
public import SameGame.Substitution
public import Mathlib.Computability.ContextFreeGrammar

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# A context-free grammar for the winning words

For each terminal x, use rules S → x S x S and S → x S x S x S.
The other rule is S → ε. We first prove the parse-tree characterization
for arbitrary alphabets. For finite alphabets we construct the grammar
and prove its language equal to the set of maximal-run winners using the
rewrite semantics of Mathlib.Computability.ContextFreeGrammar.
-/

namespace SameGame.Grammar

open List Symbol
variable {α : Type} {u v w : List α}

inductive Parse : List α → Prop where
  | empty : Parse []
  | pair (x : α) {a b : List α} (ha : Parse a) (hb : Parse b) :
      Parse (x :: (a ++ x :: b))
  | triple (x : α) {a b c : List α} (ha : Parse a) (hb : Parse b) (hc : Parse c) :
      Parse (x :: (a ++ x :: (b ++ x :: c)))

private theorem pair_win (x : α) (hu : Win u) (hv : Win v) : Win (x :: (u ++ x :: v)) := by
  have hx : Win (x :: x :: v) := (win_laws α).append (Win.run x 0) hv
  exact hu.insert [x] (x :: v) hx

private theorem triple_win (x : α) (hu : Win u) (hv : Win v) (hw : Win w) :
    Win (x :: (u ++ x :: (v ++ x :: w))) := by
  have hx : Win (x :: x :: x :: w) := (win_laws α).append (Win.run x 1) hw
  have h := hv.insert [x,x] (x :: w) hx
  exact hu.insert [x] (x :: (v ++ x :: w)) h

theorem Parse.win (h : Parse w) : Win w := by
  induction h with
  | empty => exact .nil
  | pair x _ _ a b => exact pair_win x a b
  | triple x _ _ _ a b c => exact triple_win x a b c

/-- If the first block extends past the second partner, split off a pair.
Otherwise the leading piece is exactly a pair or triple with winning gaps. -/
theorem parse (h : Win w) : Parse w := by
  generalize e : w.length = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    cases w with
    | nil => exact .empty
    | cons x xs =>
      obtain ⟨a,b,rfl,ha,hb⟩ := Selector.next_partner h
      simp only [length_append,length_cons] at e
      have pa := ih a.length (by omega) ha rfl
      rcases hb with hb | hb
      · exact .pair x pa (ih b.length (by omega) hb rfl)
      obtain ⟨c,d,rfl,hc,hd⟩ := Selector.next_partner hb
      rcases hd with hd | hd
      · simp only [length_append,length_cons] at e
        exact .triple x pa (ih c.length (by omega) hc rfl) (ih d.length (by omega) hd rfl)
      · exact .pair x pa (ih _ (by simp only [length_append,length_cons] at e ⊢; omega)
          ((win_laws α).append hc hd) rfl)

theorem win_iff_parse : Win w ↔ Parse w := ⟨parse,Parse.win⟩

def emptyRule (α : Type) : ContextFreeRule α Unit := ⟨(), []⟩

def pairRule (x : α) : ContextFreeRule α Unit :=
  ⟨(),[terminal x,nonterminal (),terminal x,nonterminal ()]⟩

def tripleRule (x : α) : ContextFreeRule α Unit :=
  ⟨(),[terminal x,nonterminal (),terminal x,nonterminal (),terminal x,nonterminal ()]⟩

variable [Fintype α]

noncomputable def cfg (α : Type) [Fintype α] : ContextFreeGrammar α := by
  classical
  exact ⟨Unit,(), insert (emptyRule α)
    ((Finset.univ.image pairRule) ∪ (Finset.univ.image tripleRule))⟩

theorem rules (r : ContextFreeRule α Unit) :
    r ∈ (cfg α).rules ↔ r = emptyRule α ∨ (∃ x, r = pairRule x) ∨ (∃ x, r = tripleRule x) := by
  classical
  simp [cfg,Finset.mem_insert,Finset.mem_union,Finset.mem_image,eq_comm]

/-- A mixed sentential form completes to a terminal word by substituting
one arbitrary winner at each remaining nonterminal. -/
private inductive Completes : List (Symbol α Unit) → List α → Prop where
  | nil : Completes [] []
  | letter (x : α) {s : List (Symbol α Unit)} {u : List α} :
      Completes s u → Completes (terminal x :: s) (x :: u)
  | fill {s : List (Symbol α Unit)} {a u : List α} :
      Win a → Completes s u → Completes (nonterminal () :: s) (a ++ u)

omit [Fintype α] in
private theorem terminals (w : List α) : Completes (w.map terminal) w := by
  induction w with
  | nil => exact .nil
  | cons x _ ih => exact .letter x ih

private theorem back {r : ContextFreeRule α Unit} {s t : List (Symbol α Unit)}
    (hr : r ∈ (cfg α).rules) (step : r.Rewrites s t) (out : Completes t w) :
    Completes s w := by
  induction step generalizing w with
  | cons x _ ih =>
    cases out with
    | letter y h => exact .letter y (ih h)
    | fill h e => exact .fill h (ih e)
  | head rest =>
    rcases (rules r).mp hr with rfl|⟨x,rfl⟩|⟨x,rfl⟩
    · exact .fill .nil out
    · cases out with
      | letter _ h =>
        cases h with
        | fill a h =>
          cases h with
          | letter _ h =>
            cases h with
            | fill b u =>
              change Completes rest _ at u
              simpa only [pairRule,cons_append,append_assoc,List.nil_append] using
                Completes.fill (pair_win x a b) u
    · cases out with
      | letter _ h =>
        cases h with
        | fill a h =>
          cases h with
          | letter _ h =>
            cases h with
            | fill b h =>
              cases h with
              | letter _ h =>
                cases h with
                | fill c u =>
                  change Completes rest _ at u
                  simpa only [tripleRule,cons_append,append_assoc,List.nil_append] using
                    Completes.fill (triple_win x a b c) u

private theorem complete {s : List (Symbol α Unit)}
    (h : (cfg α).Derives s (w.map terminal)) : Completes s w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact terminals w
  | head step _ ih =>
    obtain ⟨r,hr,h⟩ := step
    exact back hr h ih

theorem sound (h : w ∈ (cfg α).language) : Win w := by
  have e : Completes [nonterminal ()] w := complete h
  clear h
  cases e with
  | fill h u =>
    cases u
    simpa using h

private theorem derives_append {s t s' t' : List (Symbol α Unit)}
    (a : (cfg α).Derives s s') (b : (cfg α).Derives t t') :
    (cfg α).Derives (s ++ t) (s' ++ t') :=
  (a.append_right t).trans (b.append_left s')

private theorem expand (x : α) {s : List (Symbol α Unit)}
    (h : (cfg α).Derives [nonterminal ()] s) :
    (cfg α).Derives [terminal x,nonterminal ()] (terminal x :: s) :=
  h.append_left [terminal x]

private theorem apply_rule {r : ContextFreeRule α Unit} (h : r ∈ (cfg α).rules) :
    (cfg α).Derives [nonterminal ()] r.output :=
  ContextFreeGrammar.Produces.single ⟨r,h,ContextFreeRule.Rewrites.input_output⟩

theorem Parse.derives (h : Parse w) : (cfg α).Derives [nonterminal ()] (w.map terminal) := by
  induction h with
  | empty =>
    exact apply_rule (r := emptyRule α) ((rules _).mpr (.inl rfl))
  | pair x _ _ iu iv =>
    have h₁ := apply_rule (r := pairRule x) ((rules _).mpr (.inr (.inl ⟨x,rfl⟩)))
    apply h₁.trans
    simpa only [pairRule,cons_append,nil_append,map_cons,map_append] using
      derives_append (expand x iu) (expand x iv)
  | triple x _ _ _ iu iv iw =>
    have h₁ := apply_rule (r := tripleRule x) ((rules _).mpr (.inr (.inr ⟨x,rfl⟩)))
    apply h₁.trans
    simpa only [tripleRule,cons_append,nil_append,map_cons,map_append] using
      derives_append (expand x iu) (derives_append (expand x iv) (expand x iw))

theorem mem_iff_win (w : List α) : w ∈ (cfg α).language ↔ Win w :=
  ⟨sound,fun h => (parse h).derives⟩

def winners (α : Type) : Language α := {w : List α | Win w}

theorem language : (cfg α).language = winners α := Language.ext mem_iff_win

theorem context_free : (winners α).IsContextFree := ⟨cfg α,language⟩

end SameGame.Grammar

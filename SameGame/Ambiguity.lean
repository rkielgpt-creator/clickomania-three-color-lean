module

public import SameGame.Grammar
public import SameGame.Algebraic
public import SameGame.Reduction

@[expose] public section

/-!
# Inherent ambiguity from the length series

A leftmost derivation records its list of rules. The prefix to the left
of each rewritten symbol consists entirely of terminals, so a prescribed
rule and sentential form determine the next form uniquely. We prove that
these derivations generate exactly the language of the Mathlib grammar.
ParseFinal proves the Chomsky–Schützenberger statement below.
-/
namespace SameGame
open Symbol List Grammar

variable {α : Type}

/-- Rewriting only the leftmost nonterminal, with every rule recorded. -/
inductive Leftmost (g : ContextFreeGrammar α) :
    List (Symbol α g.NT) → List (ContextFreeRule α g.NT) → List (Symbol α g.NT) → Prop where
  | refl (s) : Leftmost g s [] s
  | step (r : ContextFreeRule α g.NT) (hr : r ∈ g.rules) (p : List α)
      (q : List (Symbol α g.NT)) {rs t}
      (rest : Leftmost g (p.map terminal ++ r.output ++ q) rs t) :
      Leftmost g (p.map terminal ++ [nonterminal r.input] ++ q) (r :: rs) t

variable {g : ContextFreeGrammar α} {s t u : List (Symbol α g.NT)}
    {rs ts : List (ContextFreeRule α g.NT)} {w : List α}

theorem Leftmost.derives (h : Leftmost g s rs t) : g.Derives s t := by
  induction h with
  | refl => exact .refl _
  | step r hr p q _ ih =>
    have prod : g.Produces (p.map terminal ++ [nonterminal r.input] ++ q)
        (p.map terminal ++ r.output ++ q) :=
      ⟨r,hr,ContextFreeRule.rewrites_of_exists_parts r _ _⟩
    exact prod.trans_derives ih

theorem Leftmost.trans (h : Leftmost g s rs t) (k : Leftmost g t ts u) :
    Leftmost g s (rs ++ ts) u := by
  induction h with
  | refl => exact k
  | step r hr p q _ ih => exact .step r hr p q (ih k)

private theorem unique_split {N : Type} {x : N} {p p' : List α} {q q' : List (Symbol α N)}
    (e : p.map terminal ++ [nonterminal x] ++ q = p'.map terminal ++ [nonterminal x] ++ q') :
    p = p' ∧ q = q' := by
  induction p generalizing p' with
  | nil => cases p' <;> simp_all
  | cons a p ih =>
    cases p' with
    | nil => simp at e
    | cons b p' =>
      simp only [map_cons,cons_append,cons.injEq,terminal.injEq] at e
      obtain ⟨rfl,rfl⟩ := ih e.2
      rw [e.1]
      exact ⟨rfl,rfl⟩

/-- The rule list is sufficient to distinguish leftmost derivations. -/
theorem Leftmost.unique (h : Leftmost g s rs t) (k : Leftmost g s rs u) : t = u := by
  induction h with
  | refl => cases k; rfl
  | step r hr p q rest ih =>
    generalize e : p.map terminal ++ [nonterminal r.input] ++ q = z at k
    cases k with
    | step _ _ p' q' k' =>
      obtain ⟨rfl,rfl⟩ := unique_split e
      exact ih k'

/-- Parse every symbol of a sentential form to a word of terminals. -/
private inductive Yield (g : ContextFreeGrammar α) :
    List (Symbol α g.NT) → List α → Prop where
  | nil : Yield g [] []
  | letter (x : α) {s v} (tail : Yield g s v) : Yield g (terminal x :: s) (x :: v)
  | expand (r : ContextFreeRule α g.NT) (hr : r ∈ g.rules) {s u v}
      (first : Yield g r.output u) (tail : Yield g s v) :
      Yield g (nonterminal r.input :: s) (u ++ v)

private theorem Yield.split (h : Yield g (s ++ t) w) :
    ∃ x y, Yield g s x ∧ Yield g t y ∧ w = x ++ y := by
  induction s generalizing w with
  | nil => exact ⟨[],w,.nil,h,rfl⟩
  | cons a s ih =>
    rw [cons_append] at h
    cases h with
    | letter x tail =>
      obtain ⟨b,c,hb,hc,rfl⟩ := ih tail
      exact ⟨x :: b,c,.letter x hb,hc,rfl⟩
    | @expand r hr _ x _ first tail =>
      obtain ⟨b,c,hb,hc,rfl⟩ := ih tail
      exact ⟨x ++ b,c,.expand r hr first hb,hc,(append_assoc _ _ _).symm⟩

private theorem Yield.back {r : ContextFreeRule α g.NT} (hr : r ∈ g.rules)
    (step : r.Rewrites s t) (e : Yield g t w) : Yield g s w := by
  induction step generalizing w with
  | head =>
    obtain ⟨x,y,hx,hy,rfl⟩ := e.split
    exact .expand r hr hx hy
  | cons _ _ ih =>
    cases e with
    | letter x tail => exact .letter x (ih tail)
    | expand s hs first tail => exact .expand s hs first (ih tail)

private theorem Yield.of_derives (h : g.Derives s (w.map terminal)) : Yield g s w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    induction w with
    | nil => exact .nil
    | cons x w ih => exact .letter x ih
  | head step _ ih =>
    obtain ⟨r,hr,h⟩ := step
    exact back hr h ih

private theorem Yield.leftmost (h : Yield g s w) (p : List α) (q : List (Symbol α g.NT)) :
    ∃ rs, Leftmost g (p.map terminal ++ s ++ q) rs ((p ++ w).map terminal ++ q) := by
  induction h generalizing p q with
  | nil => exact ⟨[],by simp; exact .refl _⟩
  | letter x tail ih =>
    obtain ⟨rs,hr⟩ := ih (p ++ [x]) q
    exact ⟨rs,by simpa using hr⟩
  | @expand r hr s u v first tail ih it =>
    obtain ⟨xs,hx⟩ := ih p (s ++ q)
    obtain ⟨ys,hy⟩ := it (p ++ u) q
    rw [append_assoc] at hy
    have joined := hx.trans hy
    refine ⟨r :: (xs ++ ys),?_⟩
    simpa only [append_assoc,cons_append,nil_append] using
      Leftmost.step r hr p (s ++ q) joined

theorem mem_language_iff_leftmost :
    w ∈ g.language ↔ ∃ rs, Leftmost g [nonterminal g.initial] rs (w.map terminal) := by
  constructor
  · intro hw
    have h : Yield g [nonterminal g.initial] w := Yield.of_derives hw
    simpa using h.leftmost [] []
  · rintro ⟨_,h⟩
    exact h.derives

/-- A single terminal word has two different leftmost rule lists. -/
def Ambiguous (g : ContextFreeGrammar α) : Prop :=
  ∃ (w : List α) (rs ts : List (ContextFreeRule α g.NT)), rs ≠ ts ∧
    Leftmost g [nonterminal g.initial] rs (w.map terminal) ∧
    Leftmost g [nonterminal g.initial] ts (w.map terminal)

/-- The Chomsky–Schützenberger theorem, for finite terminal
alphabets. Coefficients count distinct terminal words, including ε at
index zero precisely when it belongs to the language. -/
def ChomskySchuetzenberger : Prop :=
  ∀ (α : Type) [Fintype α] (g : ContextFreeGrammar α), ¬ Ambiguous g →
    IsAlgebraic (Polynomial ℂ) (series (SameGame.count (fun w => w ∈ g.language)))

theorem inherent_ambiguity (cs : ChomskySchuetzenberger) {s : ℕ} (h : ¬ DFinite (W s)) :
    (winners (Fin s)).IsContextFree ∧
      ∀ g : ContextFreeGrammar (Fin s), g.language = winners (Fin s) → Ambiguous g := by
  refine ⟨Grammar.context_free,?_⟩
  intro g eq
  by_contra ha
  have alg := cs (Fin s) g ha
  rw [eq] at alg
  exact h (Algebraic.dfinite alg)

end SameGame

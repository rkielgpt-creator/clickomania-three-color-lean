module

public import SameGame.Plane


@[expose] public section

/-!
# Shared definitions for the many-colour reduction and the chain bound

19 December 2026.
Mathlib-free, on `SameGame.Game` (`Win`) and `SameGame.Plane` (`Cover`).

The construction in Section 4 uses private position colours
`e i`, private switch colours `p i j`, `q i j` for gadget `j` of position `i`,
no fillers.

Contents: colours, grammar, normal form, tokens, rule words, gadget, group,
`word`; then the three statements used by the chain bound
(`SwitchInfix`, `TokenNoThree`, `RuleWordsReduced`, proved in `Chain/Switch5.lean` and
`Chain/Tokens3.lean`) and the target `ChainBound`.
Nothing is proved in this file.
-/
namespace SameGame.Chain
open List

/-- Colours. `nt X false` is X₁, `nt X true` is X₂. -/
inductive Col (N : Type) where
  | nt (X : N) (second : Bool)
  | e (i : Nat)
  | p (i j : Nat)
  | q (i j : Nat)
  deriving DecidableEq

/-- A grammar in Greibach form: `rules a` lists the rules A → a β as pairs (A, β). -/
structure Grammar (T N : Type) where
  start : N
  rules : T → List (N × List N)

variable {T N : Type}

/-- A T-symbol: all its rules have an empty tail. -/
def Grammar.IsT (G : Grammar T N) (X : N) : Prop :=
  ∀ a r, r ∈ G.rules a → r.1 = X → r.2 = []

/-- The normal form used for the reduction: every nonempty tail ends in a T-symbol. -/
def Grammar.NormalForm (G : Grammar T N) : Prop :=
  ∀ a r, r ∈ G.rules a → r.2 ≠ [] → ∃ X, r.2.getLast? = some X ∧ G.IsT X

/-- Push token ⟨X⟩ = X₁X₂ and pop token ⟨X̄⟩ = X₂X₁. -/
def push (X : N) : List (Col N) := [.nt X false, .nt X true]
def pop (X : N) : List (Col N) := [.nt X true, .nt X false]

/-- Rule word of A → a B₁…B_k : ⟨Ā⟩⟨B_k⟩…⟨B₁⟩. -/
def ruleWord (r : N × List N) : List (Col N) :=
  pop r.1 ++ r.2.reverse.flatMap push

/-- The switch gadget of position `i`, rule number `j`, for the rule word `y`:
q q · y e · p p · e rev(y) · q · p p · q q · Y″ e e · p. Length 4|y| + 14. -/
def gadget (i j : Nat) (y : List (Col N)) : List (Col N) :=
  let y' := y ++ [Col.e i]
  [Col.q i j, Col.q i j] ++ y' ++ [Col.p i j, Col.p i j] ++ y'.reverse ++
    [Col.q i j, Col.p i j, Col.p i j, Col.q i j, Col.q i j] ++
    y'.flatMap (fun c => [c, c]) ++ [Col.p i j]

/-- The group of position `i` for the input letter `a`: one gadget per rule, then `e i`. -/
def group (G : Grammar T N) (i : Nat) (a : T) : List (Col N) :=
  ((G.rules a).zipIdx.flatMap fun rj => gadget i rj.2 (ruleWord rj.1)) ++ [Col.e i]

/-- The many-colour word w(x). -/
def word (G : Grammar T N) (x : List T) : List (Col N) :=
  push G.start ++ x.zipIdx.flatMap fun ai => group G ai.2 ai.1

/-! ## Statements used by the chain bound (proved in Switch5.lean and Tokens3.lean) -/

/-- State Take of the gadget at offset `o` with |y| = m, in a cover `R`:
{q₁,q₂} and {p₁,p₂,p₅} are blocks. -/
def Take (R : Nat → Nat → Prop) (o m : Nat) : Prop :=
  (∀ z, R o z ↔ z = o + 1) ∧
  (∀ z, R (o + m + 3) z ↔ z = o + m + 4 ∨ z = o + 4 * m + 13)

/-- State Skip: {q₁,q₂,q₃} and {p₃,p₄,p₅} are blocks. -/
def Skip (R : Nat → Nat → Prop) (o m : Nat) : Prop :=
  (∀ z, R o z ↔ z = o + 1 ∨ z = o + 2 * m + 6) ∧
  (∀ z, R (o + 2 * m + 7) z ↔ z = o + 2 * m + 8 ∨ z = o + 4 * m + 13)

/-- Lemma 1 in infix form: in any cover of any word that contains a gadget
whose switch colours occur nowhere else, the gadget is in state Take or Skip.
Positions inside the gadget at offset o, m = |y|:
q₁ = o, q₂ = o+1, y = [o+2, o+m+2), E₁ = o+m+2, p₁ = o+m+3, p₂ = o+m+4,
E₂ rev(y) = [o+m+5, o+2m+6), q₃ = o+2m+6, p₃ = o+2m+7, p₄ = o+2m+8,
q₄ = o+2m+9, q₅ = o+2m+10, Y″ E₃ E₄ = [o+2m+11, o+4m+13), p₅ = o+4m+13. -/
def SwitchInfix (N : Type) : Prop :=
  ∀ (u v y : List (Col N)) (i j : Nat) (R : Nat → Nat → Prop),
    Cover (u ++ gadget i j y ++ v) R →
    (∀ c ∈ u ++ v ++ y, c ≠ Col.p i j ∧ c ≠ Col.q i j) →
    Take R u.length y.length ∨ Skip R u.length y.length

/-- Corollary 3: a concatenation of rule words of a normal-form grammar never
contains three adjacent nonempty winners. (Follows from Lemma 2 in the form
(A)-(D) by `no_three_adjacent` in `Chain/Basic.lean`.) -/
def TokenNoThree (G : Grammar T N) : Prop :=
  ∀ (rs : List (N × List N)), (∀ r ∈ rs, ∃ a, r ∈ G.rules a) →
    ∀ (s F₁ F₂ F₃ t : List (Col N)), rs.flatMap ruleWord = s ++ F₁ ++ F₂ ++ F₃ ++ t →
      F₁ ≠ [] → F₂ ≠ [] → F₃ ≠ [] → Win F₁ → Win F₂ → Win F₃ → False

/-- A rule word of a normal-form grammar has no two equal adjacent letters. -/
def RuleWordsReduced (G : Grammar T N) : Prop :=
  ∀ a r, r ∈ G.rules a → ∀ (u v : List (Col N)) (c : Col N),
    ruleWord r ≠ u ++ c :: c :: v

/-! ## Target -/

/-- The chain bound: `K` bounds the number of adjacent nonempty winners in
every infix of every w(x). Same shape as `BoundedPieces` in `SameGame.Ternary`. -/
def ChainBound (G : Grammar T N) (K : Nat) : Prop :=
  ∀ (x : List T) (ps : List (List (Col N))),
    (∀ z ∈ ps, 0 < z.length ∧ Win z) → ps.flatten <:+: word G x → ps.length ≤ K

/-- The chain bound as it is proved in Lean (`chain_bound` and `chainBoundStatement`
in `Chain/Final.lean`): if every group has length at most `L`, then
`ChainBound G (4 * L + 6)`. The three statements above are proved in
`Chain/Switch5.lean` and `Chain/Tokens3.lean` and are no longer hypotheses.
The hand proof in Section 5 also gives the sharper constant
M + 6 μ + 5, which is not machine-checked. -/
def ChainBoundStatement (G : Grammar T N) (L : Nat) : Prop :=
  G.NormalForm → (∀ a i, (group G i a).length ≤ L) → ChainBound G (4 * L + 6)

end SameGame.Chain

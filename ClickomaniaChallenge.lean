module
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Bits
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
/-!
# Independent Palomar statement specification

This Challenge states the thirty-one compared results independently. Its deliberate
`sorry` holes are statement-only, in accord with the registry's standard
format (https://palomar-registry.org/how-to-submit).
ClickomaniaSolution.lean and its proof imports supply the matching proved
declarations and do not import this Challenge. All thirty-one proof axiom reports
are standard-only. See VERIFICATION.md and PAPER-FIDELITY.md.
-/
@[expose] public section
namespace SameGame
open List
variable {α : Type}
inductive Win : List α → Prop where
  | nil : Win []
  | step (l r : List α) (a : α) (k : Nat)
      (left : ¬ ∃ u, l = u ++ [a]) (right : ¬ ∃ v, r = a :: v)
      (rest : Win (l ++ r)) : Win (l ++ replicate (k+2) a ++ r)
end SameGame
namespace SameGame.Code
def digits (a : ℕ) := Nat.clog 2 (a + 1)
def f (a : ℕ) := 2 * (10 + 2 * digits a)
variable {a : ℕ}
def atPos (x : Fin a) (i : ℤ) : Fin 3 :=
  if i % 2 = 0 then 2
  else if i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 11 ∨ i = 13 ∨
      (19 ≤ i ∧ i + 4 < f a ∧ i % 4 = 3 ∧
         x.val.testBit (digits a - 1 - ((i.toNat - 19) / 4)) = true)
    then 1 else 0
def base (x : Fin a) (i : ℤ) : Fin 3 := atPos x (i % (f a : ℤ))
def half (a K : ℕ) := (9*K + 13) * f a
def ell (a K : ℕ) := 2 * half a K + 1
def bound (a : ℕ) := 3 * f a - 1
def letter (K : ℕ) (x : Fin a) (i : ℕ) : Fin 3 :=
  if i < half a K then base x i
  else if i = half a K then 2
  else base x (2 * (half a K : ℤ) - i)
def word (K : ℕ) (x : Fin a) : List (Fin 3) :=
  List.ofFn fun i : Fin (ell a K) => letter K x i.val
end SameGame.Code
namespace SameGame.Chain
open List
inductive Col (N : Type) where
  | nt (X : N) (second : Bool)
  | e (i : Nat)
  | p (i j : Nat)
  | q (i j : Nat)
  deriving DecidableEq
structure Grammar (T N : Type) where
  start : N
  rules : T → List (N × List N)
variable {T N : Type}
def Grammar.IsT (G : Grammar T N) (X : N) : Prop :=
  ∀ a r, r ∈ G.rules a → r.1 = X → r.2 = []
def Grammar.NormalForm (G : Grammar T N) : Prop :=
  ∀ a r, r ∈ G.rules a → r.2 ≠ [] → ∃ X, r.2.getLast? = some X ∧ G.IsT X
def push (X : N) : List (Col N) := [.nt X false, .nt X true]
def pop (X : N) : List (Col N) := [.nt X true, .nt X false]
def ruleWord (r : N × List N) : List (Col N) :=
  pop r.1 ++ r.2.reverse.flatMap push
def gadget (i j : Nat) (y : List (Col N)) : List (Col N) :=
  let y' := y ++ [Col.e i]
  [Col.q i j, Col.q i j] ++ y' ++ [Col.p i j, Col.p i j] ++ y'.reverse ++
    [Col.q i j, Col.p i j, Col.p i j, Col.q i j, Col.q i j] ++
    y'.flatMap (fun c => [c, c]) ++ [Col.p i j]
def group (G : Grammar T N) (i : Nat) (a : T) : List (Col N) :=
  ((G.rules a).zipIdx.flatMap fun rj => gadget i rj.2 (ruleWord rj.1)) ++ [Col.e i]
def word (G : Grammar T N) (x : List T) : List (Col N) :=
  push G.start ++ x.zipIdx.flatMap fun ai => group G ai.2 ai.1
def ChainBound (G : Grammar T N) (K : Nat) : Prop :=
  ∀ (x : List T) (ps : List (List (Col N))),
    (∀ z ∈ ps, 0 < z.length ∧ Win z) → ps.flatten <:+: word G x → ps.length ≤ K
end SameGame.Chain
namespace Clickomania
open List SameGame SameGame.Chain
variable {T N : Type}
inductive Run (G : Grammar T N) : List N → List T → Prop where
  | nil : Run G [] []
  | step {A : N} {β σ : List N} {a : T} {x : List T} :
      (A, β) ∈ G.rules a → Run G (β ++ σ) x → Run G (A :: σ) (a :: x)
def Accepts (G : Grammar T N) (x : List T) : Prop := Run G [G.start] x
variable [DecidableEq N]
def colIdx (w : List (Col N)) (c : Col N) : Fin (w.length + 1) :=
  ⟨min (w.idxOf c) w.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
def ternary (G : Grammar T N) (x : List T) (K : ℕ) : List (Fin 3) :=
  ((word G x).map (colIdx (word G x))).flatMap (Code.word K)
end Clickomania
namespace ClickomaniaNormalConversion
open List Symbol
variable {T : Type}
def DoubleGreibach (g : ContextFreeGrammar T) : Prop :=
  ∀ r∈g.rules,
    (∃ a, r.output=[terminal a]) ∨
    (∃ (a : T) (s : List g.NT) (b : T), r.output=terminal a::(s.map nonterminal++[terminal b]))
end ClickomaniaNormalConversion
namespace ClickomaniaQuantitative
def lengthConstant (L K : ℕ) :=
  (L+2)*(2*(9*K+13)*(24+4*Nat.clog 2 (L+2))+1)
end ClickomaniaQuantitative
namespace ClickomaniaPumping
open List
inductive ABC where
  | a | b | c
  deriving DecidableEq
open ABC
def D (w : List ABC) : Prop :=
  ∃ j t : ℕ, t≤j+1 ∧ w=replicate (j+1) a ++ replicate j b ++ replicate (2*t) c
def DLanguage : Language ABC := {w | D w}
def pumpWord {α : Type} (v x y : List α) : ℕ → List α
  | 0 => x
  | i+1 => v++pumpWord v x y i++y
end ClickomaniaPumping
namespace ClickomaniaPDA
variable {T Q S : Type}
structure Rule (T Q S : Type) where
  source : Q
  top : S
  letter : Option T
  target : Q
  push : List S
abbrev Machine (T Q S : Type) := List (Rule T Q S)
inductive Run (M : Machine T Q S) : Q→List S→List T→Q→List S→ℕ→Prop where
  | nil (q : Q) (s : List S) : Run M q s [] q s 0
  | step (r : Rule T Q S) (hr : r∈M) {s w q t n}
      (tail : Run M r.target (r.push++s) w q t n) :
      Run M r.source (r.top::s) (r.letter.toList++w) q t (n+1)
def Deterministic (M : Machine T Q S) : Prop :=
  ∀ a∈M, ∀ b∈M, a.source=b.source → a.top=b.top →
    (a.letter=none ∨ b.letter=none ∨ a.letter=b.letter) → a=b
end ClickomaniaPDA
namespace ClickomaniaBinaryNames
open List
inductive Tok where
  | bit : Bool→Tok
  | hash
  | dollar
  deriving DecidableEq
def bits (u : List Bool) : List Tok := u.map Tok.bit
abbrev Tile := List Bool × List Bool
def rawTile (t : Tile) : List Tok := bits t.1++[Tok.hash]++bits t.2++[Tok.dollar]
def encodeTiles (ts : List Tile) : List Tok := ts.flatMap rawTile
def symmetricTile (u : List Bool) : Tile := (u.reverse,u)
def expand (w : List (List Bool)) : List Tok := encodeTiles (w.map symmetricTile)
def nameInputLength (w : List (List Bool)) : ℕ := (w.map (fun u=>u.length+1)).sum
end ClickomaniaBinaryNames
namespace ClickomaniaStreaming
open SameGame SameGame.Chain List
variable {T N : Type}
def rebase (i : ℕ) : Col N→Col N
  | .nt x b => .nt x b
  | .e _ => .e i
  | .p _ j => .p i j
  | .q _ j => .q i j
def position : Col N→Option ℕ
  | .nt _ _ => none
  | .e i => some i
  | .p i _ => some i
  | .q i _ => some i
noncomputable def keys [Fintype T] (G : Grammar T N) : List (Col N) :=
  push G.start ++ Finset.univ.toList.flatMap (group G 0)
variable [Fintype T] [DecidableEq N]
noncomputable def bank (c : Col N) : ℕ := (position c).map Nat.succ |>.getD 0
noncomputable def number (G : Grammar T N) (c : Col N) : ℕ :=
  bank c*(keys G).length+(keys G).idxOf (rebase 0 c)
noncomputable def alphabet (G : Grammar T N) (n : ℕ) : ℕ := (n+1)*(keys G).length+1
noncomputable def label (G : Grammar T N) (n : ℕ) (c : Col N) : Fin (alphabet G n) :=
  ⟨min (number G c) ((n+1)*(keys G).length),Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
structure Entry where
  privateColor : Bool
  key : ℕ
noncomputable def entry (G : Grammar T N) (c : Col N) : Entry :=
  ⟨(position c).isSome,(keys G).idxOf (rebase 0 c)⟩
noncomputable def table (G : Grammar T N) (a : T) : List Entry :=
  (group G 0 a).map (entry G)
noncomputable def initialTable (G : Grammar T N) : List Entry :=
  (push G.start).map (entry G)
def entryNumber (stride i : ℕ) (e : Entry) : ℕ :=
  (if e.privateColor then i+1 else 0)*stride+e.key
noncomputable def entryLabel (G : Grammar T N) (n i : ℕ) (e : Entry) :
    Fin (alphabet G n) :=
  ⟨min (entryNumber (keys G).length i e) ((n+1)*(keys G).length),
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
noncomputable def emit (G : Grammar T N) (K n i : ℕ) (e : Entry) : List (Fin 3) :=
  List.ofFn fun j : Fin (Code.ell (alphabet G n) K) => Code.letter K (entryLabel G n i e) j.val
noncomputable def emitPlan (G : Grammar T N) (K : ℕ) (x : List T) : List (Fin 3) :=
  (initialTable G).flatMap (emit G K x.length 0) ++
    x.zipIdx.flatMap (fun a=>(table G a.1).flatMap (emit G K x.length a.2))
noncomputable def planWork (G : Grammar T N) (K : ℕ) (x : List T) : ℕ :=
  2*x.length+(word G x).length+(emitPlan G K x).length
noncomputable def registers (G : Grammar T N) (K n i j r : ℕ) (e : Entry) : List ℕ :=
  [n,i,j,r,(keys G).length,e.key,entryNumber (keys G).length i e,
    (entryLabel G n i e).val,alphabet G n,Code.digits (alphabet G n),
    Code.f (alphabet G n),Code.half (alphabet G n) K,Code.ell (alphabet G n) K]
noncomputable def liveConstant (G : Grammar T N) (K L : ℕ) : ℕ :=
  L+2*(keys G).length+
    3*(2*(9*K+13)*(28+4*Nat.clog 2 ((keys G).length+2))+1)+10
end ClickomaniaStreaming
namespace ClickomaniaPalomar
open SameGame SameGame.Chain Clickomania
variable {T N : Type}
theorem three_colour_const [DecidableEq N] {G : Grammar T N}
    (hNF : G.NormalForm) (L : Nat)
    (hL : ∀ a i, (group G i a).length ≤ L) (x : List T) :
    Win (ternary G x (4 * L + 6)) ↔ Accepts G x := by
  sorry
theorem chain_bound {G : Grammar T N} (hNF : G.NormalForm) (L : Nat)
    (hL : ∀ a i, (group G i a).length ≤ L) :
    ChainBound G (4 * L + 6) := by
  sorry
theorem many_colour [DecidableEq N] {G : Grammar T N} (hNF : G.NormalForm) (x : List T) :
    Win (word G x) ↔ Accepts G x := by
  sorry
theorem length_ternary [DecidableEq N] (G : Grammar T N) (x : List T) (K : ℕ) :
    (ternary G x K).length = (word G x).length * SameGame.Code.ell ((word G x).length + 1) K := by
  sorry
theorem ternary_any {a : ℕ} (w : List (Fin a)) :
    Win (w.flatMap (SameGame.Code.word (w.length / 2))) ↔ Win w := by
  sorry
theorem double_greibach_nonempty [Fintype T] (g : ContextFreeGrammar T) :
    ∃ h : ContextFreeGrammar T,
      ClickomaniaNormalConversion.DoubleGreibach h ∧ ∀ w,
        w∈h.language ↔ w≠[] ∧ w∈g.language := by
  sorry
theorem complete_grammar_reduction [Fintype T] (g : ContextFreeGrammar T) :
    ∃ (N : Type) (G : Grammar T N) (dec : DecidableEq N) (L : ℕ),
      G.NormalForm ∧ (∀ a i,(group G i a).length≤L) ∧
      (∀ w, Clickomania.Accepts G w ↔ w≠[] ∧ w∈g.language) ∧
      ∀ w : List T, w≠[] →
        ((Win (@Clickomania.ternary T N dec G w (4*L+6)) ↔ w∈g.language) ∧
        (@Clickomania.ternary T N dec G w (4*L+6)).length ≤
          ClickomaniaQuantitative.lengthConstant L (4*L+6)*(w.length+1)*(Nat.clog 2 (w.length+2)+1)) := by
  sorry
theorem cfg_pumping (g : ContextFreeGrammar T) :
    ∃ p : ℕ, 0<p ∧ ∀ w∈g.language, p≤w.length →
      ∃ u v x y z : List T, w=u++v++x++y++z ∧
        0<v.length+y.length ∧ v.length+x.length+y.length≤p ∧
        ∀ i : ℕ,u++ClickomaniaPumping.pumpWord v x y i++z∈g.language := by
  sorry
theorem D_not_contextFree : ¬ClickomaniaPumping.DLanguage.IsContextFree := by
  sorry
theorem finite_winner_grammar (c : ℕ) :
    ∃ g : ContextFreeGrammar (Fin c), ∀ w, w∈g.language ↔ Win w := by
  sorry
theorem fin_winners_not_dpda {Q S : Type} [Fintype Q] [Fintype S]
    {c : ℕ} (hc : 2≤c) (M : ClickomaniaPDA.Machine (Fin c) Q S)
    (q : Q) (s : List S) (F : Finset Q) (det : ClickomaniaPDA.Deterministic M) :
    ¬(∀ w, (∃ p t n,p∈F ∧ ClickomaniaPDA.Run M q s w p t n) ↔ Win w) := by
  sorry
theorem binary_name_target :
    ∃ g : ContextFreeGrammar ClickomaniaBinaryNames.Tok, ∀ w : List (List Bool),
      (ClickomaniaBinaryNames.expand w∈g.language ↔ Win w) ∧
      (ClickomaniaBinaryNames.expand w).length=2*ClickomaniaBinaryNames.nameInputLength w := by
  sorry
theorem streaming_plan_reduction [Fintype T] (g : ContextFreeGrammar T) :
    ∃ (N : Type) (G : Grammar T N) (dec : DecidableEq N) (L : ℕ),
      G.NormalForm ∧ (∀ a i,(group G i a).length≤L) ∧
      ∀ w : List T, w≠[] →
        ((Win (@ClickomaniaStreaming.emitPlan T N _ dec G (4*L+6) w) ↔ w∈g.language) ∧
        @ClickomaniaStreaming.planWork T N _ dec G (4*L+6) w ≤
          4*(@ClickomaniaStreaming.emitPlan T N _ dec G (4*L+6) w).length ∧
        (@ClickomaniaStreaming.emitPlan T N _ dec G (4*L+6) w).length≤
          ((L+2)*(2*(9*(4*L+6)+13)*(28+4*Nat.clog 2 ((ClickomaniaStreaming.keys G).length+2))+1))*
            (w.length+1)*(Nat.clog 2 (w.length+2)+1)) := by
  sorry
theorem streaming_registers [Fintype T] [DecidableEq N] (G : Grammar T N)
    (K L n i j r : ℕ) (e : ClickomaniaStreaming.Entry)
    (hi : i≤n) (hj : j≤L)
    (hr : r≤Code.ell (ClickomaniaStreaming.alphabet G n) K)
    (he : e.key≤(ClickomaniaStreaming.keys G).length) :
    (ClickomaniaStreaming.registers G K n i j r e).length=13 ∧
    ∀ z∈ClickomaniaStreaming.registers G K n i j r e,
      Nat.clog 2 (z+1)≤Nat.clog 2 (n+2)+Nat.clog 2 (ClickomaniaStreaming.liveConstant G K L+1) := by
  sorry
end ClickomaniaPalomar
namespace Clickomania
open List
variable {α : Type}
def dbl (y : List α) : List α := y.flatMap fun c => [c, c]
def Opt (p q : α) (y : List α) : List α :=
  q :: q :: (y ++ p :: p :: (y.reverse ++ q :: p :: p :: q :: q :: (dbl y ++ [p])))
variable [DecidableEq α]
theorem switch_win {p q : α} (hpq : p ≠ q) {u y v : List α}
    (hu : p ∉ u ∧ q ∉ u) (hy : p ∉ y ∧ q ∉ y) (hv : p ∉ v ∧ q ∉ v) :
    SameGame.Win (u ++ (Opt p q y ++ v)) ↔ SameGame.Win (u ++ v) ∨ SameGame.Win (u ++ (y ++ v)) := by sorry
end Clickomania
namespace Clickomania
open List SameGame SameGame.Chain
variable {T N : Type}
def gadgetP (i j : Nat) (y : List (Col N)) : List (Col N) :=
  Opt (Col.p i j) (Col.q i j) (y ++ [Col.e (i % 2)])
def groupP (G : Grammar T N) (i : Nat) (a : T) : List (Col N) :=
  ((G.rules a).zipIdx.flatMap fun rj => gadgetP i rj.2 (ruleWord rj.1)) ++ [Col.e (i % 2)]
def wordP (G : Grammar T N) (x : List T) : List (Col N) :=
  push G.start ++ x.zipIdx.flatMap fun ai => groupP G ai.2 ai.1
variable [DecidableEq N]
theorem many_colourP {G : Grammar T N} (hNF : G.NormalForm) (x : List T) :
    Win (wordP G x) ↔ Accepts G x := by sorry
end Clickomania
namespace SameGame.Chain
open List
variable {T N : Type}
theorem chain_bound_sharp {G : Grammar T N} (hNF : G.NormalForm) (L : Nat)
    (hL : ∀ a i, (group G i a).length ≤ L) : ChainBound G (4 * L + 4) := by sorry
end SameGame.Chain
namespace SameGame.Grammar
def winners (α : Type) : Language α := {w : List α | Win w}
end SameGame.Grammar
namespace ClickomaniaInterval
open List SameGame
variable {A : Type}
def slice (w : List A) (i n : ℕ) : List A := (w.drop i).take n
theorem slice_recurrence (w : List A) (i l : ℕ) (h : i+l+1≤w.length) :
    Win (slice w i (l+1)) ↔ ∃ k < l, w[i]?=w[i+1+k]? ∧
      Win (slice w (i+1) k) ∧
      (Win (slice w (i+k+2) (l-k-1)) ∨ Win (slice w (i+k+1) (l-k))) := by sorry
variable [DecidableEq A]
abbrev Table := Array (Array Bool)
def cell (tab : Table) (n i : ℕ) : Bool :=
  ((tab[n]?.getD #[])[i]?).getD false
def evaluateCell (w : Array A) (tab : Table) (i l : ℕ) : Bool :=
  (List.range l).any fun k =>
    decide (w[i]? = w[i+1+k]?) && cell tab k (i+1) &&
      (cell tab (l-k-1) (i+k+2) || cell tab (l-k) (i+k+1))
def nextRow (w : Array A) (tab : Table) (l : ℕ) : Array Bool :=
  Array.ofFn fun i : Fin (w.size+1) =>
    if i.val+l+1≤w.size then evaluateCell w tab i.val l else false
def table (w : Array A) (n : ℕ) : Table :=
  Nat.rec (#[Array.replicate (w.size+1) true])
    (fun i tab => tab.push (nextRow w tab i)) n
def decideWinner (w : Array A) : Bool :=
  cell (table w w.size) w.size 0
def countedAny (p : ℕ → Bool) : List ℕ → Bool×ℕ
  | [] => (false,0)
  | k::ks => if p k then (true,1) else
      let r := countedAny p ks
      (r.1,r.2+1)
def candidate (w : Array A) (tab : Table) (i l k : ℕ) : Bool :=
    decide (w[i]? = w[i+1+k]?) && cell tab k (i+1) &&
      (cell tab (l-k-1) (i+k+2) || cell tab (l-k) (i+k+1))
def countedCell (w : Array A) (tab : Table) (i l : ℕ) : Bool×ℕ :=
    countedAny (candidate w tab i l) (List.range l)
def countedRow (w : Array A) (tab : Table) (l : ℕ) : Array Bool × ℕ :=
  let row := Array.ofFn fun i : Fin (w.size+1) =>
    if i.val+l+1≤w.size then countedCell w tab i.val l else (false,0)
  (row.map Prod.fst, (row.toList.map Prod.snd).sum + w.size+1)
def countedTable (w : Array A) (n : ℕ) : Table×ℕ :=
  Nat.rec (#[Array.replicate (w.size+1) true], w.size+1)
    (fun i prev =>
      let next:=countedRow w prev.1 i
      (prev.1.push next.1,prev.2+next.2)) n
theorem decideWinner_correct (w : Array A) :
    decideWinner w=true ↔ Win w.toList := by sorry
theorem direct_resource_bound (w : Array A) :
    (countedTable w w.size).1=table w w.size ∧
    (countedTable w w.size).2≤(w.size+1)^3 ∧
    (table w w.size).size=w.size+1 ∧
    ∀ r∈table w w.size,r.size=w.size+1 := by sorry
end ClickomaniaInterval
namespace ClickomaniaPDA
theorem fin_winners_not_endmarker_dpda [Fintype Q] [Fintype S] {c : ℕ} (hc : 2≤c)
    (M : Machine (Option (Fin c)) Q S) (q : Q) (s : List S) (F : Finset Q)
    (det : Deterministic M) :
    ¬(∀ w : List (Fin c),
      (∃ p t n,p∈F ∧ Run M q s (w.map some++[none]) p t n) ↔ SameGame.Win w) := by sorry
end ClickomaniaPDA
namespace ClickomaniaPDA.LR
open List
variable {T Q N : Type}
inductive Instr (I C S : Type) where
  | halt
  | eps (target : C) (push : List S)
  | read (next : I → C × List S)
def Buffer (T : Type) (k : ℕ) := {w : List T // w.length≤k}
def Buffer.empty (k : ℕ) : Buffer T k := ⟨[],Nat.zero_le k⟩
def Buffer.appendOne (b : Buffer T k) (a : T) (h : b.val.length<k) : Buffer T k :=
  ⟨b.val++[a],List.length_append.trans_le (Nat.succ_le_of_lt h)⟩
def Buffer.tail (b : Buffer T k) : Buffer T k :=
  ⟨b.val.tail,List.length_tail.trans_le ((Nat.sub_le _ _).trans b.property)⟩
inductive Action (Q N : Type) (m : ℕ) where
  | reject
  | shift (q : Q)
  | reduce (len : Fin (m+1)) (nt : N)
  | accept
structure Table (T Q N : Type) (k m : ℕ) where
  action : Q → Buffer T k → Bool → Action Q N m
  goto : Q → N → Option Q
inductive Control (T N : Type) (k m : ℕ) where
  | fill (b : Buffer T k) (eof : Bool)
  | act (b : Buffer T k) (eof : Bool)
  | pop (b : Buffer T k) (eof : Bool) (n : Fin (m+1)) (nt : N)
  | done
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
inductive Exec (d : C→S→Instr I C S) : C→List S→List I→C→List S→Prop where
  | stop (q : C) (s : List S) : Exec d q s [] q s
  | eps {q s p t u v w r} (h : d q s=.eps p t)
      (tail : Exec d p (t++u) w r v) : Exec d q (s::u) w r v
  | read {q s p t u v w r a f} (h : d q s=.read f)
      (he : f a=(p,t)) (tail : Exec d p (t++u) w r v) :
      Exec d q (s::u) (a::w) r v
def AcceptsTable (p : Table T Q N k m) (q : Q) (w : List T) : Prop :=
  ∃ s,Exec (dispatch p) (.fill (Buffer.empty k) false) [q]
    (w.map some++[none]) .done s
theorem no_lr_table [Fintype Q] [Fintype N] {c : ℕ} (hc : 2≤c)
    (p : Table (Fin c) Q N k m) (q : Q) :
    ¬(∀ w,AcceptsTable p q w ↔ SameGame.Win w) := by sorry
end ClickomaniaPDA.LR
namespace ClickomaniaWordRAM
open List Real SameGame
inductive Op where
  | add | sub | mul | quot | rem | less | equal | bit
  deriving DecidableEq, Inhabited
def Op.eval : Op → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .quot => (· / ·)
  | .rem => (· % ·)
  | .less => fun a b => if a < b then 1 else 0
  | .equal => fun a b => if a = b then 1 else 0
  | .bit => fun a b => if a.testBit b then 1 else 0
inductive Expr where
  | lit (v : ℕ)
  | reg (i : ℕ)
  | len
  | read (index : Expr)
  | table (values : List ℕ) (index : Expr)
  | op (o : Op) (left right : Expr)
  | choose (condition yes no : Expr)
  | width (value : Expr)
  deriving Inhabited
def Expr.eval (input regs : List ℕ) : Expr → ℕ
  | .lit v => v
  | .reg i => regs[i]?.getD 0
  | .len => input.length
  | .read e => input[(e.eval input regs)]?.getD 0
  | .table values e => values[(e.eval input regs)]?.getD 0
  | .op o a b => o.eval (a.eval input regs) (b.eval input regs)
  | .choose c a b => if c.eval input regs = 0 then b.eval input regs else a.eval input regs
  | .width e => Nat.clog 2 (e.eval input regs + 1)
def Expr.work (input regs : List ℕ) : Expr → ℕ
  | .lit _ | .reg _ | .len => 1
  | .read e => e.work input regs + 1
  | .table values e => e.work input regs + values.length * 3 + 1
  | .op _ a b => a.work input regs + b.work input regs + 1
  | .choose c a b => c.work input regs + a.work input regs + b.work input regs + 1
  | .width e => e.work input regs + 5 * (Nat.clog 2 (e.eval input regs + 1) + 1)
def Expr.peak (input regs : List ℕ) : Expr → ℕ
  | .lit v => v
  | .reg i => regs[i]?.getD 0
  | .len => input.length
  | .read e => max (e.peak input regs) (Expr.eval input regs (.read e))
  | .table values e => max (e.peak input regs) (Expr.eval input regs (.table values e))
  | .op o a b => max (max (a.peak input regs) (b.peak input regs))
                        (Expr.eval input regs (.op o a b))
  | .choose c a b => max (c.peak input regs) (max (a.peak input regs) (b.peak input regs))
  | .width e => max (e.peak input regs+1) (Expr.eval input regs (.width e))
inductive Stream where
  | skip
  | emit (e : Expr)
  | seq (left right : Stream)
  | bind (e : Expr) (body : Stream)
  | loop (count : Expr) (body : Stream)
  | choose (condition : Expr) (yes no : Stream)
  deriving Inhabited
def Stream.eval (input regs : List ℕ) : Stream → List ℕ
  | .skip => []
  | .emit e => [e.eval input regs]
  | .seq a b => a.eval input regs ++ b.eval input regs
  | .bind e b => b.eval input (e.eval input regs :: regs)
  | .loop e b => (List.range (e.eval input regs)).flatMap (fun i=>b.eval input (i::regs))
  | .choose c a b => if c.eval input regs = 0 then b.eval input regs else a.eval input regs
def Stream.work (input regs : List ℕ) : Stream → ℕ
  | .skip => 1
  | .emit e => e.work input regs + 1
  | .seq a b => a.work input regs+b.work input regs+1
  | .bind e b => e.work input regs+b.work input (e.eval input regs :: regs)+2
  | .loop e b => e.work input regs+2+
      ((List.range (e.eval input regs)).map (fun i=>b.work input (i::regs)+3)).sum
  | .choose c a b => c.work input regs+1+
      (if c.eval input regs=0 then b.work input regs else a.work input regs)
def Stream.peak (input regs : List ℕ) : Stream → ℕ
  | .skip => 0
  | .emit e => e.peak input regs
  | .seq a b => max (a.peak input regs) (b.peak input regs)
  | .bind e b => max (e.peak input regs) (b.peak input (e.eval input regs :: regs))
  | .loop e b => max (e.peak input regs)
     (((List.range (e.eval input regs)).map (fun i=>b.peak input (i::regs))).foldl max 0)
  | .choose c a b => max (c.peak input regs)
    (if c.eval input regs=0 then b.peak input regs else a.peak input regs)
def nameLength (xs : List ℕ) : ℕ :=
  List.rec 0 (fun x _ r => if x<2 then 1+r else 0) xs
def rawWork (xs : List ℕ) : ℕ :=
  if xs=[] then 1
  else let k:=nameLength xs
    if k=0 ∨ xs[k]?≠some 2 then 20*(k+1)+20
    else 20*(k+1)+20+rawWork (xs.drop (k+1))
termination_by xs.length
decreasing_by
  have hp:0<xs.length := List.length_pos_iff.mpr (by assumption)
  simp only [List.length_drop];omega
def rawBits (u : List Bool) : List ℕ := u.map (fun b=>if b then 1 else 0)
def rawNames (w : List (List Bool)) : List ℕ := w.flatMap (fun u=>rawBits u++[2])
def scanPointer (input : List ℕ) (p f : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun q => q)
    (fun _ rec q => Option.rec q (fun a => if a<2 then rec (q+1) else q) input[q]?) f p
def pointerExpand (input : List ℕ) (p fuel : ℕ) : List ℕ :=
  if fuel=0 then []
  else let e:=scanPointer input p fuel
    if e=p ∨ input[e]?≠some 2 then [3]
    else
      (List.range (e-p)).map (fun j=>input[e-1-j]?.getD 0)++[3]++
      (List.range (e-p)).map (fun j=>input[p+j]?.getD 0)++[2]++
      pointerExpand input (e+1) (fuel-(e-p+1))
termination_by fuel
decreasing_by omega
inductive Instr where
  | set (r : ℕ) (value : Expr)
  | load (r : ℕ) (address : Expr)
  | store (address value : Expr)
  | go (pc : ℕ)
  | branch (condition : Expr) (yes no : ℕ)
  | emit (value : Expr)
  | halt
  deriving Inhabited
structure RAMProgram where
  registers : ℕ
  fuelPower : ℕ
  code : List Instr
  deriving Inhabited
structure RunState where
  pc : ℕ
  regs : List ℕ
  memory : ℕ → ℕ
  output : List ℕ
  work : ℕ
  peak : ℕ
  cells : ℕ
  halted : Bool
def initial (r f : ℕ) : RunState :=
  ⟨0,List.replicate r 0,fun _=>0,[],f,0,r,false⟩
def charge (s : RunState) (w p : ℕ) : RunState :=
  {s with work:=s.work+w+1,peak:=max s.peak (max p s.pc)}
def step (program : RAMProgram) (input : List ℕ) (s : RunState) : RunState :=
  let val (e : Expr) := e.eval input s.regs
  let wk (e : Expr) := e.work input s.regs
  let pk (e : Expr) := e.peak input s.regs
  let next := s.pc+1
  if s.halted then s else
  match program.code[s.pc]? with
  | none => charge s 0 0
  | some (.halt) => {charge s 0 0 with halted:=true}
  | some (.set r e) =>
    {charge s (wk e) (pk e) with pc:=next,regs:=s.regs.set r (val e)}
  | some (.load r e) =>
    let a:=val e
    let v:=s.memory a
    {charge s (wk e+1) (max (pk e) v) with pc := next, regs := s.regs.set r v, cells := max s.cells (a+1+program.registers)}
  | some (.store a e) =>
    {charge s (wk a+wk e+1) (max (pk a) (pk e)) with pc := next, memory := Function.update s.memory (val a) (val e), cells := max s.cells (val a+1+program.registers)}
  | some (.go p) => {charge s 0 p with pc:=p}
  | some (.branch c y n) =>
    {charge s (wk c) (max (pk c) (max y n)) with pc:=if val c=0 then n else y}
  | some (.emit e) =>
    {charge s (wk e+1) (pk e) with pc:=next,output:=s.output++[val e]}
def ramRun (p : RAMProgram) (input : List ℕ) : ℕ→RunState→RunState
  | 0,s => s
  | fuel+1,s => if s.halted then s else ramRun p input fuel (step p input s)
structure Result where
  output : List ℕ
  time : ℕ
  peak : ℕ
  words : ℕ
  halted : Bool
def Expr.scratch : Expr→ℕ
  | .lit _ | .reg _ | .len => 2
  | .read e | .table _ e | .width e => 4+e.scratch
  | .op _ a b => 4+a.scratch+b.scratch
  | .choose c a b => 4+c.scratch+a.scratch+b.scratch
def Instr.scratch : Instr→ℕ
  | .set _ e | .load _ e | .emit e => e.scratch+4
  | .store e f => e.scratch+f.scratch+4
  | .branch e _ _ => e.scratch+4
  | .go _ | .halt => 4
def RAMProgram.run (p : RAMProgram) (input : List ℕ) : Result :=
  let fuel := (input.length+2)^p.fuelPower
  let s:=ramRun p input fuel (initial p.registers (p.fuelPower+3))
  ⟨s.output,s.work,max s.peak fuel,s.cells+(p.code.map Instr.scratch).sum+16,s.halted⟩
def Stream.scratch : Stream→ℕ
  | .skip => 2
  | .emit e => 2+e.scratch
  | .seq a b => 2+a.scratch+b.scratch
  | .bind e .skip => 5+e.scratch+2
  | .bind e b => 5+e.scratch+b.scratch
  | .loop e b => 5+e.scratch+b.scratch
  | .choose c a b => 3+c.scratch+a.scratch+b.scratch
inductive Program where
  | ram (p : RAMProgram)
  | stream (p : Stream)
  | binaryNames
  | intervalWinner
  | buffered (a b : Program)
  | replay (a b : Program)
def Program.run (p : Program) (input : List ℕ) : Result :=
  match p with
  | .ram m => m.run input
  | .stream s => ⟨s.eval input [],s.work input [],s.peak input [],s.scratch,true⟩
  | .binaryNames => ⟨pointerExpand input 0 input.length,rawWork input,input.length+4,20,true⟩
  | .intervalWinner =>
    let w:=input.toArray
    ⟨if ClickomaniaInterval.decideWinner w then [1] else [0],
      64*(ClickomaniaInterval.countedTable w w.size).2+64,
      (input.length+2)^2+4,(input.length+2)^2+32,true⟩
  | .buffered a b =>
    let r:=a.run input
    let s:=b.run r.output
    ⟨s.output,3*r.time+3+s.time,
      max (max r.peak s.peak) (max input.length r.output.length),
      r.words+s.words+r.output.length+8,r.halted && s.halted⟩
  | .replay a b =>
    let r:=a.run input
    let s:=b.run r.output
    ⟨s.output,(s.time+2)*(3*r.time+6)+s.time+3,
      max (max r.peak s.peak) (max input.length r.output.length),
      r.words+s.words+12,r.halted && s.halted⟩
def encode (x : List (Fin k)) : List ℕ := x.map Fin.val
def AtMostPoly {k : ℕ} (f : List (Fin k)→ℕ) : Prop :=
  ∃ p : ℕ,∀ x,f x≤(x.length+2)^p
structure Realizer (f : List (Fin k)→List (Fin l)) where
  code : Program
  correct : ∀ x,(code.run (encode x)).output=encode (f x) ∧
    (code.run (encode x)).halted=true
  width : AtMostPoly (fun x : List (Fin k)=>(code.run (encode x)).peak)
def Realizer.time {f : List (Fin k)→List (Fin l)} (r : Realizer f) (x : List (Fin k)) : ℕ :=
  (r.code.run (encode x)).time
def Realizer.words {f : List (Fin k)→List (Fin l)} (r : Realizer f) (x : List (Fin k)) : ℕ :=
  (r.code.run (encode x)).words
structure LogRealizer (f : List (Fin k)→List (Fin l)) extends Realizer f where
  timePoly : AtMostPoly toRealizer.time
  constantWords : ∃ C,∀ x,toRealizer.words x≤C
def LogReduction (L : Language (Fin k)) (K : Language (Fin l)) : Prop :=
  ∃ f : List (Fin k)→List (Fin l), Nonempty (LogRealizer f) ∧
    ∀ x,x∈L ↔ f x∈K
def LOGCFL (L : Language (Fin k)) : Prop :=
  ∃ l : ℕ, ∃ g : ContextFreeGrammar (Fin l),LogReduction L g.language
def winning (s : ℕ) : Language (Fin s) := Grammar.winners (Fin s)
noncomputable def decision (L : Language (Fin k)) (x : List (Fin k)) : List (Fin 2) := by
  classical
  exact if x∈L then [1] else [0]
def HasTime (L : Language (Fin k)) (c : ℝ) : Prop :=
  1≤c ∧ ∃ r : Realizer (decision L),∃ C>0,∀ x,
    (r.time x:ℝ)≤C*((x.length:ℝ)+2)^c
def TimeSet (L : Language (Fin k)) : Set ℝ := {c | HasTime L c}
noncomputable def timeExponent (L : Language (Fin k)) : ℝ := sInf (TimeSet L)
def CFLTimes : Set ℝ :=
  {c | 1≤c ∧ ∀ k (g : ContextFreeGrammar (Fin k)),HasTime g.language c}
noncomputable def gamma : ℝ := sInf CFLTimes
def natSymbol (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩
def expandRawWord (x : List (Fin 3)) : List (Fin 4) :=
  (pointerExpand (encode x) 0 x.length).map natSymbol
def binaryWinning : Language (Fin 3) :=
  {x | ∃ w : List (List Bool), (∀ u∈w,u≠[]) ∧ rawNames w=encode x ∧ Win w}
theorem LogRealizer.space_bits {f : List (Fin k)→List (Fin l)} (r:LogRealizer f) :
    ∃ C p,∀ x : List (Fin k),r.toRealizer.words x*Nat.clog 2 ((r.code.run (encode x)).peak+1)≤
      C*(p*Nat.clog 2 (x.length+2)+1) := by sorry
theorem binary_expansion_length_valid (x : List (Fin 3)) (w : List (List Bool))
    (hw:∀ u∈w,u≠[]) (he:rawNames w=encode x) :
    (expandRawWord x).length=2*x.length := by sorry
theorem theorem1_actual (g : ContextFreeGrammar (Fin k)) :
    ∃ f:List (Fin k)→List (Fin 3),∃ r:LogRealizer f,
      (∀ x,x∈g.language↔Win (f x)) ∧
      (∃ C:ℕ,∀ x,(f x).length≤C*(x.length+1)*(Nat.clog 2 (x.length+2)+1)) ∧
      (∃ D:ℕ,∀ x,r.toRealizer.time x≤D*((f x).length+1)) := by sorry
theorem theorem2 :
    (∀ s≥3,LOGCFL (winning s) ∧
      (∀ k (L : Language (Fin k)),LOGCFL L → LogReduction L (winning s)) ∧
      timeExponent (winning s)=gamma) ∧
    LOGCFL binaryWinning ∧
    (∀ k (L : Language (Fin k)),LOGCFL L → LogReduction L binaryWinning) ∧
    timeExponent binaryWinning=gamma ∧ 1≤gamma ∧ gamma≤3 := by sorry
end ClickomaniaWordRAM
namespace ClickomaniaBinaryRuns
open List SameGame
def collapse (l r : List Bool) : List Bool :=
  if l=[] then r else if r=[] then l else l.dropLast++[true]++r.drop 1
inductive AWin : List Bool→Prop where
  | nil : AWin []
  | step (l r : List Bool) (h : AWin (collapse l r)) : AWin (l++[true]++r)
def ZeroBound (w : List Bool) : Prop :=
  ∀ p z s,w=p++replicate z false++s → 0<z →
    2*z+1≤w.length ∧ (p≠[] → s≠[] → 2*z+2≤w.length)
def EvenSplit (w : List Bool) : Prop :=
  ∃ a b,w=a++b ∧ a.length%2=1 ∧ b.length%2=1 ∧ AWin a ∧ AWin b
theorem odd_criterion (w : List Bool) (m : ℕ) (hlen:w.length=2*m+1) :
    AWin w↔ZeroBound w := by sorry
theorem even_criterion (w : List Bool) (he:w.length%2=0) (hn:w≠[]) :
    AWin w ↔ EvenSplit w := by sorry
def visitFlag (target : ℕ) (s : ℕ×Bool) (b : Bool) : ℕ×Bool :=
  (s.1+1,if s.1=target then b else s.2)
def sameScan (input : List Bool) (a : Bool) (p f : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun q => q)
    (fun _ rec q => if input[q]?=some a then rec (q+1) else q) f p
theorem sameScan_succ (input : List Bool) (a : Bool) (p f : ℕ) :
    sameScan input a p (f+1) = (if input[p]?=some a then sameScan input a (p+1) f else p) := rfl

theorem sameScan_ge (input : List Bool) (a : Bool) (p f : ℕ) :
    p ≤ sameScan input a p f := by
  induction f generalizing p with
  | zero => exact le_rfl
  | succ f ih =>
    rw [sameScan_succ]
    split
    · exact (Nat.le_succ p).trans (ih _)
    · exact le_rfl
def pointerQuery (input : List Bool) (target p fuel : ℕ) (s : ℕ×Bool) : ℕ×Bool :=
  if fuel=0 then s
  else let a:=input[p]?.getD false
    let e:=sameScan input a p fuel
    if h:e=p then s
    else pointerQuery input target e (fuel-(e-p)) (visitFlag target s (decide (1< e-p)))
termination_by fuel
decreasing_by
  have he:=sameScan_ge input (input[p]?.getD false) p fuel
  dsimp [e,a] at h ⊢
  omega
def runQuery (input : List Bool) (target : ℕ) : ℕ×Bool :=
  pointerQuery input target 0 input.length (0,false)
def runCount (input : List Bool) : ℕ := (runQuery input 0).1
def flagQuery (input : List Bool) (i : ℕ) : Bool := (runQuery input i).2
def oddTest (input : List Bool) (start m : ℕ) : Bool :=
  (List.range (m+1)).any (fun i=>
    (List.range (m+1)).any (fun d=>
      decide (m+d-i ≤ m) && flagQuery input (start+i) && flagQuery input (start+m+d)))
def decideBinaryColor (input : List Bool) : Bool :=
  let n:=runCount input
  if n=0 then true
  else if n%2=1 then oddTest input 0 (n/2)
  else (List.range n).any (fun k=>
    decide (k%2=1) && oddTest input 0 (k/2) &&
      oddTest input k ((n-k)/2))
def sameScanWork (input : List Bool) (a : Bool) (p f : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ rec q => if input[q]?=some a then 5+rec (q+1) else 6) f p
def pointerQueryWork (input : List Bool) (p fuel : ℕ) : ℕ :=
  if fuel=0 then 1
  else let a:=input[p]?.getD false
    let e:=sameScan input a p fuel
    if h:e=p then 16+sameScanWork input a p fuel
    else 16+sameScanWork input a p fuel+pointerQueryWork input e (fuel-(e-p))
termination_by fuel
decreasing_by
  have he:=sameScan_ge input (input[p]?.getD false) p fuel
  dsimp [e,a] at h ⊢
  omega
def oddTestWork (input : List Bool) (m : ℕ) : ℕ :=
  12+(m+1)*(7+(m+1)*(2*pointerQueryWork input 0 input.length+12))
def binaryColorWork (input : List Bool) : ℕ :=
  let n:=runCount input
  let Q:=pointerQueryWork input 0 input.length
  Q+10+
    if n=0 then 1
    else if n%2=1 then oddTestWork input (n/2)
    else ((List.range n).map (fun k=>
      10+oddTestWork input (k/2)+oddTestWork input ((n-k)/2))).sum
def binaryColorRun (input : List Bool) : ClickomaniaWordRAM.Result :=
  ⟨if decideBinaryColor input then [1] else [0],binaryColorWork input,
    4*(input.length+2),32,true⟩
def binaryColorRegisters (input : List Bool) (s m i d target p fuel count : ℕ)
    (selected leftFlag rightFlag : Bool) : List ℕ :=
  let e:=sameScan input (input[p]?.getD false) p fuel
  [input.length,runCount input,s,m,
    i,d,s+i,s+m+d,
    m+1,i+1,d+1,target,
    p,fuel,count,e,
    e-p,fuel-(e-p),count+1,(if input[p]?.getD false then 1 else 0),
    (if selected then 1 else 0),(if leftFlag then 1 else 0),(if rightFlag then 1 else 0),0,
    1,2,3,4,
    0,0,0,0]
theorem binaryColor_live_word_bits (input : List Bool)
    (s m i d target p fuel count : ℕ) (selected leftFlag rightFlag : Bool)
    (hs:s ≤ runCount input) (hm:m ≤ runCount input) (hi:i ≤ m) (hd:d ≤ m)
    (ht:target ≤ 4*(input.length+2)) (hp:p+fuel=input.length) (hc:count ≤ p) :
    let regs:=binaryColorRegisters input s m i d target p fuel count selected leftFlag rightFlag
    regs.length=32 ∧ ∀ v∈regs,Nat.clog 2 (v+1) ≤ Nat.clog 2 (input.length+2)+3 := by sorry
theorem binary_color_logspace (input : List Bool) :
    ((binaryColorRun input).output=[1]↔Win input) ∧
    (binaryColorRun input).halted=true ∧
    (binaryColorRun input).time ≤ 320*(input.length+2)^4 ∧
    (binaryColorRun input).words*
      Nat.clog 2 ((binaryColorRun input).peak+1) ≤
      32*(Nat.clog 2 (input.length+2)+3) := by sorry
end ClickomaniaBinaryRuns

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


theorem no_lr_grammar {c : ℕ} (hc : 2≤c) (g : ContextFreeGrammar (Fin c)) [Fintype g.NT]
    (k : ℕ) (hg : ∀ w : List (Fin c), w∈g.language ↔ SameGame.Win w) : ¬ LRk g k := by sorry

end ClickomaniaPDA.GrammarLR

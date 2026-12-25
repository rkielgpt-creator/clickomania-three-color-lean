module

public import Clickomania.Stack
public import Chain.Defs


@[expose] public section

/-!
# Token words and Lemma 2

Colours are those of `Chain/Defs.lean` (shared with the chain bound): two per nonterminal
(`nt X false`, `nt X true`, written X₁, X₂), one per position (`e i`), two per gadget.

Tokens: `push X` = X₁X₂, `pop X` = X₂X₁, and two tokens for a position letter: `em i`
(the letter that ends a fired rule word) and `ef i` (the last letter of group `i`).
Both are the single letter `e i`.

`Chain isT τ` is a local condition on neighbouring tokens. `lemma2` says that under it the
only clearable factors that start at a token boundary are the balanced ones.
-/
namespace Clickomania
open List SameGame.Chain

variable {N : Type}

inductive Tok (N : Type) where
  | push (X : N)
  | pop (X : N)
  | em (i : Nat)
  | ef (i : Nat)
  deriving DecidableEq

/-- Letters of a token. -/
def ftok : Tok N → List (Col N)
  | .push X => [.nt X false, .nt X true]
  | .pop X => [.nt X true, .nt X false]
  | .em i => [.e i]
  | .ef i => [.e i]

def flat (τ : List (Tok N)) : List (Col N) := τ.flatMap ftok

@[simp] theorem flat_nil : flat ([] : List (Tok N)) = [] := rfl
@[simp] theorem flat_cons (t : Tok N) (τ : List (Tok N)) : flat (t :: τ) = ftok t ++ flat τ := rfl
@[simp] theorem flat_append (τ₁ τ₂ : List (Tok N)) : flat (τ₁ ++ τ₂) = flat τ₁ ++ flat τ₂ := by
  simp [flat]

/-- Which tokens may be neighbours. `isT` marks the T-symbols. -/
def Adj (isT : N → Prop) : Tok N → Tok N → Prop
  | .pop Z, .push X => isT X ∧ ¬ isT Z
  | .em i, t => t = .ef i ∨ ∃ X, t = .pop X
  | .ef i, t => (∃ X, t = .pop X) ∨ ∃ j, t = .ef j ∧ j ≠ i
  | _, _ => True

def Chain (isT : N → Prop) : List (Tok N) → Prop
  | a :: b :: l => Adj isT a b ∧ Chain isT (b :: l)
  | _ => True

variable {isT : N → Prop}

theorem Chain.tail {t : Tok N} {τ : List (Tok N)} (h : Chain isT (t :: τ)) : Chain isT τ := by
  cases τ with
  | nil => trivial
  | cons b l => exact h.2

theorem Chain.of_append {l r : List (Tok N)} (h : Chain isT (l ++ r)) : Chain isT r := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ih h.tail

theorem Chain.adj {l r : List (Tok N)} {a b : Tok N} (h : Chain isT (l ++ a :: b :: r)) :
    Adj isT a b := (Chain.of_append h).1

/-! ### The token machine and balanced token words -/

/-- State: a stack of nonterminals and a pending position letter. -/
def tstep [DecidableEq N] : List N × Option Nat → Tok N → Option (List N × Option Nat)
  | (σ, none), .push X => some (X :: σ, none)
  | (Y :: σ, none), .pop X => if Y = X then some (σ, none) else none
  | (σ, none), .em i => some (σ, some i)
  | (σ, some j), .ef i => if j = i then some (σ, none) else none
  | _, _ => none

def texec [DecidableEq N] (st : List N × Option Nat) : List (Tok N) → Option (List N × Option Nat)
  | [] => some st
  | t :: τ => (tstep st t).bind fun st' => texec st' τ

variable [DecidableEq N]

@[simp] theorem texec_nil (st : List N × Option Nat) : texec st ([] : List (Tok N)) = some st := rfl
theorem texec_cons (st : List N × Option Nat) (t : Tok N) (τ : List (Tok N)) :
    texec st (t :: τ) = (tstep st t).bind fun st' => texec st' τ := rfl

theorem texec_append (st : List N × Option Nat) (τ₁ τ₂ : List (Tok N)) :
    texec st (τ₁ ++ τ₂) = (texec st τ₁).bind fun st' => texec st' τ₂ := by
  induction τ₁ generalizing st with
  | nil => simp
  | cons t τ ih =>
    simp only [cons_append, texec_cons]
    cases tstep st t with
    | none => rfl
    | some st' => simpa using ih st'

theorem tstep_frame {σ σ' : List N} {p p' : Option Nat} {t : Tok N} (ρ : List N)
    (h : tstep (σ, p) t = some (σ', p')) : tstep (σ ++ ρ, p) t = some (σ' ++ ρ, p') := by
  cases t with
  | push X => cases p <;> simp [tstep] at h ⊢; obtain ⟨rfl, rfl⟩ := h; simp
  | pop X =>
    cases p with
    | some j => simp [tstep] at h
    | none =>
      cases σ with
      | nil => simp [tstep] at h
      | cons Y σ =>
        by_cases e : Y = X
        · simp [tstep, e] at h ⊢; obtain ⟨rfl, rfl⟩ := h; simp
        · simp [tstep, e] at h
  | em i => cases p <;> simp [tstep] at h ⊢; obtain ⟨rfl, rfl⟩ := h; simp
  | ef i =>
    cases p with
    | none => simp [tstep] at h
    | some j =>
      by_cases e : j = i
      · simp [tstep, e] at h ⊢; obtain ⟨rfl, rfl⟩ := h; simp
      · simp [tstep, e] at h

theorem texec_frame {τ : List (Tok N)} {σ σ' : List N} {p p' : Option Nat} (ρ : List N)
    (h : texec (σ, p) τ = some (σ', p')) : texec (σ ++ ρ, p) τ = some (σ' ++ ρ, p') := by
  induction τ generalizing σ p with
  | nil => simp at h ⊢; obtain ⟨rfl, rfl⟩ := h; simp
  | cons t τ ih =>
    rw [texec_cons] at h ⊢
    cases hst : tstep (σ, p) t with
    | none => simp [hst] at h
    | some st' =>
      obtain ⟨σ₁, p₁⟩ := st'
      rw [hst] at h
      rw [tstep_frame ρ hst]
      exact ih h

/-- Balanced token words: the token machine returns to the empty state. -/
def Bal (G : List (Tok N)) : Prop := G ≠ [] ∧ texec ([], none) G = some ([], none)

theorem Bal.frame {G : List (Tok N)} (h : Bal G) (σ : List N) :
    texec (σ, none) G = some (σ, none) := by
  simpa using texec_frame σ h.2

theorem bal_frame' {G : List (Tok N)} (h : G = [] ∨ Bal G) (σ : List N) :
    texec (σ, none) G = some (σ, none) := by
  rcases h with rfl | h
  · rfl
  · exact h.frame σ

theorem Bal.prim {X : N} {G R : List (Tok N)} (hG : G = [] ∨ Bal G) (hR : R = [] ∨ Bal R) :
    Bal (.push X :: G ++ .pop X :: R) := by
  refine ⟨by simp, ?_⟩
  have h1 : texec ([X], none) G = some ([X], none) := bal_frame' hG [X]
  have h2 : texec ([], none) R = some ([], none) := bal_frame' hR []
  rw [show Tok.push X :: G ++ Tok.pop X :: R = [Tok.push X] ++ (G ++ (Tok.pop X :: R)) by simp]
  simp [texec_append, texec_cons, tstep, h1, h2]

theorem Bal.pair (i : Nat) : Bal ([.em i, .ef i] : List (Tok N)) := by
  refine ⟨by simp, ?_⟩
  simp [texec_cons, tstep]

/-- A balanced word starts with a push or with `em`. -/
theorem Bal.head {G : List (Tok N)} (h : Bal G) :
    ∃ t G', G = t :: G' ∧ ((∃ X, t = .push X) ∨ ∃ i, t = .em i) := by
  obtain ⟨hne, he⟩ := h
  cases G with
  | nil => exact absurd rfl hne
  | cons t G' =>
    refine ⟨t, G', rfl, ?_⟩
    cases t with
    | push X => exact .inl ⟨X, rfl⟩
    | pop X => simp [texec_cons, tstep] at he
    | em i => exact .inr ⟨i, rfl⟩
    | ef i => simp [texec_cons, tstep] at he

/-- A balanced word that starts with `em i` continues with `ef i`. -/
theorem Bal.em_head {i : Nat} {G' : List (Tok N)} (h : Bal (.em i :: G')) :
    ∃ G'', G' = .ef i :: G'' ∧ (G'' = [] ∨ Bal G'') := by
  obtain ⟨_, he⟩ := h
  cases G' with
  | nil => simp [texec_cons, tstep] at he
  | cons t G'' =>
    cases t with
    | push X => simp [texec_cons, tstep] at he
    | pop X => simp [texec_cons, tstep] at he
    | em j => simp [texec_cons, tstep] at he
    | ef j =>
      by_cases e : i = j
      · subst e
        refine ⟨G'', rfl, ?_⟩
        by_cases hn : G'' = []
        · exact .inl hn
        · exact .inr ⟨hn, by simpa [texec_cons, tstep] using he⟩
      · simp [texec_cons, tstep, e] at he

/-- A balanced word ends with a pop or with `ef`. -/
theorem Bal.last {G₀ : List (Tok N)} {t : Tok N} (h : Bal (G₀ ++ [t])) :
    (∃ X, t = .pop X) ∨ ∃ i, t = .ef i := by
  obtain ⟨_, he⟩ := h
  rw [texec_append] at he
  cases hst : texec ([], none) G₀ with
  | none => simp [hst] at he
  | some st =>
    obtain ⟨σ, p⟩ := st
    rw [hst] at he
    cases t with
    | push X => cases p <;> simp [texec_cons, tstep] at he
    | pop X => exact .inl ⟨X, rfl⟩
    | em i => cases p <;> simp [texec_cons, tstep] at he
    | ef i => exact .inr ⟨i, rfl⟩

/-- No factor `pop X · R · push X` with `R` empty or balanced. -/
theorem star {X : N} {R rest : List (Tok N)}
    (hc : Chain isT (.pop X :: R ++ .push X :: rest)) (hR : R = [] ∨ Bal R) : False := by
  rcases hR with rfl | hR
  · exact hc.1.2 hc.1.1
  · -- last token of R
    obtain ⟨R₀, t, rfl⟩ : ∃ R₀ t, R = R₀ ++ [t] := by
      rcases eq_nil_or_concat R with e | ⟨R₀, t, e⟩
      · exact absurd e hR.1
      · exact ⟨R₀, t, by simpa using e⟩
    have hadj : Adj isT t (.push X) := by
      have : Chain isT ((Tok.pop X :: R₀) ++ t :: Tok.push X :: rest) := by simpa using hc
      exact this.adj
    rcases hR.last with ⟨Z, rfl⟩ | ⟨i, rfl⟩
    · -- t = pop Z, so X is a T-symbol
      have hX : isT X := hadj.1
      obtain ⟨t₁, G', e, ht₁⟩ := hR.head
      have hadj₁ : Adj isT (.pop X) t₁ := by
        have : Chain isT (Tok.pop X :: t₁ :: (G' ++ Tok.push X :: rest)) := by
          rw [e] at hc; simpa using hc
        exact this.1
      rcases ht₁ with ⟨Y, rfl⟩ | ⟨i, rfl⟩
      · exact hadj₁.2 hX
      · rw [e] at hR
        obtain ⟨G'', rfl, hG''⟩ := hR.em_head
        rcases hG'' with rfl | hG''
        · -- R = [em i, ef i], but its last token is a pop
          have : (R₀ ++ [Tok.pop Z]).getLast? = ([Tok.em i, Tok.ef i] : List (Tok N)).getLast? := by
            rw [e]
          simp at this
        · obtain ⟨t₂, G₃, rfl, ht₂⟩ := hG''.head
          have hadj₂ : Adj isT (.ef i) t₂ := by
            have : Chain isT ([Tok.pop X, Tok.em i] ++ Tok.ef i :: t₂ :: (G₃ ++ Tok.push X :: rest)) := by
              rw [e] at hc; simpa using hc
            exact this.adj
          rcases ht₂ with ⟨Y, rfl⟩ | ⟨j, rfl⟩
          · rcases hadj₂ with ⟨_, h⟩ | ⟨_, h, _⟩ <;> cases h
          · rcases hadj₂ with ⟨_, h⟩ | ⟨_, h, _⟩ <;> cases h
    · rcases hadj with ⟨_, h⟩ | ⟨_, h, _⟩ <;> cases h

end Clickomania

module

public import Clickomania.Reduction


@[expose] public section

/-!
# Chain bound, part 12: Corollary 3 (no three adjacent winners in a token word)
# and "rule words are reduced"

19 December 2026. Mathlib-free. Uses the token lemma
(`Clickomania.lemma2`, `lemma2_push`, `lemma2_pop`).

`tokenNoThree` : `G.NormalForm → TokenNoThree G`.
`ruleWordsReduced` : `G.NormalForm → RuleWordsReduced G`.
-/
namespace SameGame.Chain
open List Clickomania

variable {T N : Type}

/-- Only push and pop tokens. -/
def Pure (τ : List (Tok N)) : Prop := ∀ t ∈ τ, (∃ X, t = Tok.push X) ∨ ∃ X, t = Tok.pop X

theorem Pure.of_append_left {a b : List (Tok N)} (h : Pure (a ++ b)) : Pure a :=
  fun t ht => h t (mem_append_left _ ht)

theorem Pure.of_append_right {a b : List (Tok N)} (h : Pure (a ++ b)) : Pure b :=
  fun t ht => h t (mem_append_right _ ht)

theorem pure_rtok (r : N × List N) : Pure (rtok r) := by
  intro t ht
  simp only [rtok, mem_cons, mem_map] at ht
  rcases ht with e | ⟨X, _, e⟩
  · exact .inr ⟨_, e⟩
  · exact .inl ⟨X, e.symm⟩

theorem pure_rtoks (rs : List (N × List N)) : Pure (rs.flatMap rtok) := by
  intro t ht
  obtain ⟨r, _, h⟩ := mem_flatMap.mp ht
  exact pure_rtok r t h

theorem flat_rtoks (rs : List (N × List N)) : flat (rs.flatMap rtok) = rs.flatMap ruleWord := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [flatMap_cons, flat_append, ih, flat_rtok]

theorem chain_rtok' {G : Grammar T N} (hNF : G.NormalForm) {a : T} {r : N × List N}
    (hr : r ∈ G.rules a) {L : List (Tok N)} (h : Chain G.IsT L)
    (hL : L = [] ∨ ∃ X τ, L = Tok.pop X :: τ) : Chain G.IsT (rtok r ++ L) := by
  obtain ⟨A, β⟩ := r
  show Chain G.IsT (.pop A :: (β.reverse.map Tok.push ++ L))
  have hM := chain_pushes (isT := G.IsT) β.reverse h
  cases hβ : β.reverse with
  | nil =>
    rw [hβ] at hM
    rcases hL with rfl | ⟨X, τ, rfl⟩
    · trivial
    · exact ⟨trivial, hM⟩
  | cons X ps =>
    rw [hβ] at hM
    refine ⟨?_, hM⟩
    have hne : β ≠ [] := by intro e; rw [e] at hβ; cases hβ
    obtain ⟨X', hX', hT⟩ := hNF a (A, β) hr hne
    have e : β.getLast? = some X := by rw [← head?_reverse, hβ]; rfl
    have : X' = X := by
      have := hX'.symm.trans e
      exact Option.some.inj this
    subst this
    exact ⟨hT, fun hA => hne (hA a (A, β) hr rfl)⟩

theorem chain_rtoks {G : Grammar T N} (hNF : G.NormalForm) (rs : List (N × List N))
    (hrs : ∀ r ∈ rs, ∃ a, r ∈ G.rules a) : Chain G.IsT (rs.flatMap rtok) := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨a, ha⟩ := hrs r mem_cons_self
    rw [flatMap_cons]
    refine chain_rtok' hNF ha (ih fun r' h' => hrs r' (mem_cons_of_mem _ h')) ?_
    cases rs with
    | nil => exact .inl rfl
    | cons r' rs' => exact .inr ⟨r'.1, _, rfl⟩

variable [DecidableEq N]

/-- First return of the token machine below a stack letter. -/
theorem first_return {X : N} : ∀ (τ : List (Tok N)) (ρ : List N) (p : Option Nat),
    texec (ρ ++ [X], p) τ = some ([], none) →
    ∃ G1 G2, τ = G1 ++ Tok.pop X :: G2 ∧ texec (ρ, p) G1 = some ([], none) ∧
      texec ([], none) G2 = some ([], none) := by
  intro τ
  induction τ with
  | nil => intro ρ p h; simp at h
  | cons t τ ih =>
    intro ρ p h
    rw [texec_cons] at h
    cases t with
    | push Y =>
      cases p with
      | some j => simp [tstep] at h
      | none =>
        obtain ⟨G1, G2, e, h1, h2⟩ := ih (Y :: ρ) none (by simpa [tstep] using h)
        exact ⟨.push Y :: G1, G2, by simp [e], by simpa [texec_cons, tstep] using h1, h2⟩
    | pop Y =>
      cases p with
      | some j => cases ρ <;> simp [tstep] at h
      | none =>
        cases ρ with
        | nil =>
          by_cases e : X = Y
          · subst e
            exact ⟨[], τ, rfl, rfl, by simpa [tstep] using h⟩
          · simp [tstep, e] at h
        | cons Z ρ' =>
          by_cases e : Z = Y
          · subst e
            obtain ⟨G1, G2, e, h1, h2⟩ := ih ρ' none (by simpa [tstep] using h)
            exact ⟨.pop Z :: G1, G2, by simp [e], by simpa [texec_cons, tstep] using h1, h2⟩
          · simp [tstep, e] at h
    | em i =>
      cases p with
      | some j => simp [tstep] at h
      | none =>
        obtain ⟨G1, G2, e, h1, h2⟩ := ih ρ (some i) (by simpa [tstep] using h)
        exact ⟨.em i :: G1, G2, by simp [e], by simpa [texec_cons, tstep] using h1, h2⟩
    | ef i =>
      cases p with
      | none => simp [tstep] at h
      | some j =>
        by_cases e : j = i
        · subst e
          obtain ⟨G1, G2, e, h1, h2⟩ := ih ρ none (by simpa [tstep] using h)
          exact ⟨.ef j :: G1, G2, by simp [e], by simpa [texec_cons, tstep] using h1, h2⟩
        · simp [tstep, e] at h

theorem bal_push_split {X : N} {G' : List (Tok N)} (h : Bal (.push X :: G')) :
    ∃ G1 G2, G' = G1 ++ Tok.pop X :: G2 ∧ (G2 = [] ∨ Bal G2) := by
  have he := h.2
  rw [texec_cons] at he
  obtain ⟨G1, G2, e, _, h2⟩ := first_return G' [] none (by simpa [tstep] using he)
  refine ⟨G1, G2, e, ?_⟩
  by_cases hn : G2 = []
  · exact .inl hn
  · exact .inr ⟨hn, h2⟩

theorem bal_head_push {G : List (Tok N)} (hp : Pure G) (h : Bal G) :
    ∃ X G', G = Tok.push X :: G' := by
  obtain ⟨t, G', rfl, ht⟩ := h.head
  rcases ht with ⟨X, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨X, G', rfl⟩
  · rcases hp _ mem_cons_self with ⟨X, e⟩ | ⟨X, e⟩ <;> cases e

theorem bal_last_pop {G : List (Tok N)} (hp : Pure G) (h : Bal G) :
    ∃ G0 W, G = G0 ++ [Tok.pop W] := by
  obtain ⟨G0, t, rfl⟩ : ∃ G0 t, G = G0 ++ [t] := by
    rcases eq_nil_or_concat G with e | ⟨G0, t, e⟩
    · exact absurd e h.1
    · exact ⟨G0, t, by simpa using e⟩
  rcases h.last with ⟨W, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨G0, W, rfl⟩
  · rcases hp (Tok.ef i) (by simp) with ⟨X, e⟩ | ⟨X, e⟩ <;> cases e

omit [DecidableEq N] in
/-- A cut of a pure token word is at a token boundary or in the middle of a token. -/
theorem prefix_boundary : ∀ (τ : List (Tok N)), Pure τ → ∀ s r : List (Col N), flat τ = s ++ r →
    (∃ τ1 τ2, τ = τ1 ++ τ2 ∧ s = flat τ1 ∧ r = flat τ2) ∨
    (∃ τ1 τ2 X, τ = τ1 ++ Tok.push X :: τ2 ∧ s = flat τ1 ++ [Col.nt X false] ∧
      r = Col.nt X true :: flat τ2) ∨
    (∃ τ1 τ2 X, τ = τ1 ++ Tok.pop X :: τ2 ∧ s = flat τ1 ++ [Col.nt X true] ∧
      r = Col.nt X false :: flat τ2) := by
  intro τ
  induction τ with
  | nil =>
    intro _ s r e
    have e' : s ++ r = [] := e.symm
    simp at e'
    exact .inl ⟨[], [], rfl, e'.1, e'.2⟩
  | cons t τ ih =>
    intro hp s r e
    have hp' : Pure τ := fun t' h' => hp t' (mem_cons_of_mem _ h')
    cases s with
    | nil => exact .inl ⟨[], t :: τ, rfl, rfl, by simpa using e.symm⟩
    | cons c s' =>
      cases s' with
      | nil =>
        rcases hp t mem_cons_self with ⟨X, rfl⟩ | ⟨X, rfl⟩
        · simp [ftok] at e
          exact .inr (.inl ⟨[], τ, X, rfl, by simp [e.1], e.2.symm⟩)
        · simp [ftok] at e
          exact .inr (.inr ⟨[], τ, X, rfl, by simp [e.1], e.2.symm⟩)
      | cons c' s'' =>
        have key : ∃ l1 l2, ftok t = [l1, l2] := by
          rcases hp t mem_cons_self with ⟨X, rfl⟩ | ⟨X, rfl⟩ <;> exact ⟨_, _, rfl⟩
        obtain ⟨l1, l2, hl⟩ := key
        have e2 : flat τ = s'' ++ r ∧ c = l1 ∧ c' = l2 := by
          rw [flat_cons, hl] at e
          simp at e
          exact ⟨e.2.2, e.1.symm, e.2.1.symm⟩
        obtain ⟨e3, rfl, rfl⟩ := e2
        rcases ih hp' s'' r e3 with ⟨τ1, τ2, rfl, rfl, rfl⟩ | ⟨τ1, τ2, X, rfl, rfl, rfl⟩ |
          ⟨τ1, τ2, X, rfl, rfl, rfl⟩
        · exact .inl ⟨t :: τ1, τ2, rfl, by simp [hl], rfl⟩
        · exact .inr (.inl ⟨t :: τ1, τ2, X, rfl, by simp [hl], rfl⟩)
        · exact .inr (.inr ⟨t :: τ1, τ2, X, rfl, by simp [hl], rfl⟩)

/-- **Corollary 3** for pure token words with the local condition. -/
theorem tok3 {isT : N → Prop} {τ : List (Tok N)} (hc : Chain isT τ) (hp : Pure τ)
    {s F₁ F₂ F₃ t : List (Col N)} (e : flat τ = s ++ F₁ ++ F₂ ++ F₃ ++ t)
    (n1 : F₁ ≠ []) (n2 : F₂ ≠ []) (n3 : F₃ ≠ [])
    (w1 : Clr F₁) (w2 : Clr F₂) (w3 : Clr F₃) : False := by
  rcases prefix_boundary τ hp s (F₁ ++ (F₂ ++ (F₃ ++ t))) (by simpa [append_assoc] using e) with
    ⟨τ1, τ2, rfl, rfl, er⟩ | ⟨τ1, τ2, X, rfl, rfl, er⟩ | ⟨τ1, τ2, X, rfl, rfl, er⟩
  · -- F₁ starts at a token boundary
    have c2 : Chain isT τ2 := hc.of_append
    obtain ⟨G, τ', rfl, rfl, bG⟩ := lemma2 c2 n1 ⟨_, er⟩ w1
    have er2 : F₂ ++ (F₃ ++ t) = flat τ' := by
      rw [flat_append] at er; exact append_cancel_left er
    have c3 : Chain isT τ' := c2.of_append
    obtain ⟨G', τ'', rfl, rfl, bG'⟩ := lemma2 c3 n2 ⟨_, er2⟩ w2
    have er3 : F₃ ++ t = flat τ'' := by
      rw [flat_append] at er2; exact append_cancel_left er2
    have c4 : Chain isT τ'' := c3.of_append
    obtain ⟨G'', τ''', rfl, rfl, bG''⟩ := lemma2 c4 n3 ⟨_, er3⟩ w3
    have pG : Pure G := hp.of_append_right.of_append_left
    have pG' : Pure G' := hp.of_append_right.of_append_right.of_append_left
    have pG'' : Pure G'' := hp.of_append_right.of_append_right.of_append_right.of_append_left
    obtain ⟨G0, W, rfl⟩ := bal_last_pop pG bG
    obtain ⟨X, Gr, rfl⟩ := bal_head_push pG' bG'
    obtain ⟨Y, Gr'', rfl⟩ := bal_head_push pG'' bG''
    have a1 : Adj isT (.pop W) (.push X) := by
      have : Chain isT ((τ1 ++ G0) ++ Tok.pop W :: Tok.push X :: (Gr ++ (Tok.push Y :: Gr'' ++ τ'''))) := by
        simpa [append_assoc] using hc
      exact this.adj
    have hX : isT X := a1.1
    obtain ⟨G1, G2, rfl, hG2⟩ := bal_push_split bG'
    rcases hG2 with rfl | hG2
    · have a2 : Adj isT (.pop X) (.push Y) := by
        have : Chain isT ((τ1 ++ G0 ++ Tok.pop W :: Tok.push X :: G1) ++
            Tok.pop X :: Tok.push Y :: (Gr'' ++ τ''')) := by
          simpa [append_assoc] using hc
        exact this.adj
      exact a2.2 hX
    · have pG2 : Pure G2 := fun t' h' => pG' t' (by simp [h'])
      obtain ⟨Z, G2r, rfl⟩ := bal_head_push pG2 hG2
      have a2 : Adj isT (.pop X) (.push Z) := by
        have : Chain isT ((τ1 ++ G0 ++ Tok.pop W :: Tok.push X :: G1) ++
            Tok.pop X :: Tok.push Z :: (G2r ++ (Tok.push Y :: Gr'' ++ τ'''))) := by
          simpa [append_assoc] using hc
        exact this.adj
      exact a2.2 hX
  · -- F₁ starts at the second letter of a push
    have c2 : Chain isT (.push X :: τ2) := hc.of_append
    cases F₁ with
    | nil => exact n1 rfl
    | cons c F' =>
      simp only [cons_append, cons.injEq] at er
      obtain ⟨rfl, er⟩ := er
      obtain ⟨G, τ', rfl, rfl, _⟩ := lemma2_push c2 ⟨_, er⟩ w1
      have er2 : F₂ ++ (F₃ ++ t) = Col.nt X false :: flat τ' := by
        have : flat G ++ ([Col.nt X true] ++ (F₂ ++ (F₃ ++ t))) =
            flat G ++ ([Col.nt X true] ++ (Col.nt X false :: flat τ')) := by
          simpa [flat_append, ftok, append_assoc] using er
        exact append_cancel_left (append_cancel_left this)
      cases F₂ with
      | nil => exact n2 rfl
      | cons c F2' =>
        simp only [cons_append, cons.injEq] at er2
        obtain ⟨rfl, er2⟩ := er2
        have c3 : Chain isT (.pop X :: τ') := by
          have : Chain isT ((Tok.push X :: G) ++ Tok.pop X :: τ') := by simpa using c2
          exact this.of_append
        exact lemma2_pop c3 ⟨_, er2⟩ w2
  · -- F₁ starts at the second letter of a pop
    have c2 : Chain isT (.pop X :: τ2) := hc.of_append
    cases F₁ with
    | nil => exact n1 rfl
    | cons c F' =>
      simp only [cons_append, cons.injEq] at er
      obtain ⟨rfl, er⟩ := er
      exact lemma2_pop c2 ⟨_, er⟩ w1

omit [DecidableEq N] in
/-- **Corollary 3** as stated in `Chain/Defs.lean`. -/
theorem tokenNoThree {G : Grammar T N} (hNF : G.NormalForm) : TokenNoThree G := by
  classical
  intro rs hrs s F₁ F₂ F₃ t e n1 n2 n3 w1 w2 w3
  exact tok3 (chain_rtoks hNF rs hrs) (pure_rtoks rs) (by rw [flat_rtoks]; exact e) n1 n2 n3
    (win_iff_sr.mp w1) (win_iff_sr.mp w2) (win_iff_sr.mp w3)

/-! ### Rule words are reduced -/

omit [DecidableEq N] in
theorem no_adj_cons {α : Type} {d : α} {l : List α} (h1 : ∀ u v c, l ≠ u ++ c :: c :: v)
    (h2 : ∀ l', l ≠ d :: l') : ∀ u v c, d :: l ≠ u ++ c :: c :: v := by
  intro u v c e
  cases u with
  | nil => simp at e; exact h2 v (by rw [e.2, e.1])
  | cons x u' => simp at e; exact h1 u' v c e.2

omit [DecidableEq N] in
theorem pushes_reduced (L : List N) : ∀ u v (c : Col N), L.flatMap push ≠ u ++ c :: c :: v := by
  induction L with
  | nil => intro u v c e; simp at e
  | cons X L ih =>
    show ∀ u v c, Col.nt X false :: Col.nt X true :: L.flatMap push ≠ u ++ c :: c :: v
    refine no_adj_cons (no_adj_cons ih ?_) ?_
    · intro l' e
      cases L with
      | nil => simp at e
      | cons Y L' => simp [push] at e
    · intro l' e; simp at e

omit [DecidableEq N] in
theorem ruleWordsReduced {G : Grammar T N} (hNF : G.NormalForm) : RuleWordsReduced G := by
  intro a r hr
  obtain ⟨A, β⟩ := r
  show ∀ u v c, Col.nt A true :: Col.nt A false :: β.reverse.flatMap push ≠ u ++ c :: c :: v
  refine no_adj_cons (no_adj_cons (pushes_reduced _) ?_) ?_
  · intro l' e
    cases hβ : β.reverse with
    | nil => rw [hβ] at e; simp at e
    | cons X ps =>
      rw [hβ] at e
      simp [push] at e
      have hne : β ≠ [] := by intro e'; rw [e'] at hβ; cases hβ
      obtain ⟨X', hX', hT⟩ := hNF a (A, β) hr hne
      have e' : β.getLast? = some X := by rw [← head?_reverse, hβ]; rfl
      have : X' = X := Option.some.inj (hX'.symm.trans e')
      subst this
      rw [e.1] at hT
      exact hne (hT a (A, β) hr rfl)
  · intro l' e; simp at e

end SameGame.Chain

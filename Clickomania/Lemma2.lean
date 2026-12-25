module

public import Clickomania.Tokens


@[expose] public section

/-!
# Lemma 2: clearable factors of a token word

For a token list `τ` satisfying `Chain isT τ`:

* `lemma2` : a nonempty clearable prefix of `flat τ` is `flat G` for a balanced prefix `G` of `τ`;
* `lemma2_push` : after the first letter of `push X`, a clearable factor that starts with the
  second letter `X₂` ends with the first letter of a matching `pop X`, with a balanced word between;
* `lemma2_pop` : no clearable factor starts with the second letter of a pop.
  (None starts with its first letter either: that is `lemma2`, since a balanced word starts
  with a push or with `em`.)

Since `Chain` passes to suffixes, this describes every clearable factor of `flat τ`.
-/
namespace Clickomania
open List SameGame.Chain

variable {N : Type} {isT : N → Prop}

theorem pre_left {β : Type} {a b L : List β} (h : a ++ b <+: L) : a <+: L :=
  (prefix_append a b).trans h

theorem head_nt1 {X : N} {b : List (Col N)} {τ : List (Tok N)}
    (h : Col.nt X false :: b <+: flat τ) :
    ∃ τ', τ = .push X :: τ' ∧ b <+: Col.nt X true :: flat τ' := by
  cases τ with
  | nil => simp at h
  | cons t τ' =>
    cases t with
    | push Y =>
      simp only [flat_cons, ftok, cons_append, nil_append, cons_prefix_cons] at h
      obtain ⟨e, h'⟩ := h; cases e; exact ⟨τ', rfl, h'⟩
    | pop Y => simp [flat_cons, ftok, cons_prefix_cons] at h
    | em j => simp [flat_cons, ftok, cons_prefix_cons] at h
    | ef j => simp [flat_cons, ftok, cons_prefix_cons] at h

theorem head_nt2 {X : N} {b : List (Col N)} {τ : List (Tok N)}
    (h : Col.nt X true :: b <+: flat τ) :
    ∃ τ', τ = .pop X :: τ' ∧ b <+: Col.nt X false :: flat τ' := by
  cases τ with
  | nil => simp at h
  | cons t τ' =>
    cases t with
    | push Y => simp [flat_cons, ftok, cons_prefix_cons] at h
    | pop Y =>
      simp only [flat_cons, ftok, cons_append, nil_append, cons_prefix_cons] at h
      obtain ⟨e, h'⟩ := h; cases e; exact ⟨τ', rfl, h'⟩
    | em j => simp [flat_cons, ftok, cons_prefix_cons] at h
    | ef j => simp [flat_cons, ftok, cons_prefix_cons] at h

theorem head_pos {i : Nat} {b : List (Col N)} {τ : List (Tok N)}
    (h : Col.e i :: b <+: flat τ) :
    ∃ τ', (τ = .em i :: τ' ∨ τ = .ef i :: τ') ∧ b <+: flat τ' := by
  cases τ with
  | nil => simp at h
  | cons t τ' =>
    cases t with
    | push Y => simp [flat_cons, ftok, cons_prefix_cons] at h
    | pop Y => simp [flat_cons, ftok, cons_prefix_cons] at h
    | em j =>
      simp only [flat_cons, ftok, cons_append, nil_append, cons_prefix_cons] at h
      obtain ⟨e, h'⟩ := h; cases e; exact ⟨τ', .inl rfl, h'⟩
    | ef j =>
      simp only [flat_cons, ftok, cons_append, nil_append, cons_prefix_cons] at h
      obtain ⟨e, h'⟩ := h; cases e; exact ⟨τ', .inr rfl, h'⟩

variable [DecidableEq N]

theorem ef_next_not_bal {i : Nat} {G τ' : List (Tok N)}
    (hc : Chain isT (.ef i :: (G ++ τ'))) (hG : Bal G) : False := by
  obtain ⟨t, G', rfl, ht⟩ := hG.head
  have hadj : Adj isT (.ef i) t := hc.1
  rcases ht with ⟨Y, rfl⟩ | ⟨j, rfl⟩ <;> rcases hadj with ⟨_, h⟩ | ⟨_, h, _⟩ <;> cases h

theorem em_next_not_bal {i : Nat} {G τ' : List (Tok N)}
    (hc : Chain isT (.em i :: (G ++ τ'))) (hG : Bal G) : False := by
  obtain ⟨t, G', rfl, ht⟩ := hG.head
  have hadj : Adj isT (.em i) t := hc.1
  rcases ht with ⟨Y, rfl⟩ | ⟨j, rfl⟩ <;> rcases hadj with h | ⟨_, h⟩ <;> cases h

omit [DecidableEq N] in
theorem ef_next_not_pos {i : Nat} {τ τ' : List (Tok N)}
    (hc : Chain isT (.ef i :: τ)) (h : τ = .em i :: τ' ∨ τ = .ef i :: τ') : False := by
  rcases h with rfl | rfl
  · rcases hc.1 with ⟨_, h⟩ | ⟨_, h, _⟩ <;> cases h
  · rcases hc.1 with ⟨_, h⟩ | ⟨j, h, hj⟩
    · cases h
    · cases h; exact hj rfl

theorem lemma2_aux (n : Nat) :
    (∀ (τ : List (Tok N)) (F : List (Col N)), F.length ≤ n → Chain isT τ → F ≠ [] →
        F <+: flat τ → Clr F → ∃ G τ', τ = G ++ τ' ∧ F = flat G ∧ Bal G) ∧
    (∀ (X : N) (τ₁ : List (Tok N)) (F : List (Col N)), F.length + 1 ≤ n →
        Chain isT (.push X :: τ₁) → F <+: flat τ₁ → Clr (Col.nt X true :: F) →
        ∃ G τ', τ₁ = G ++ .pop X :: τ' ∧ F = flat G ++ [Col.nt X true] ∧ (G = [] ∨ Bal G)) ∧
    (∀ (X : N) (τ₁ : List (Tok N)) (F : List (Col N)), F.length + 1 ≤ n →
        Chain isT (.pop X :: τ₁) → F <+: flat τ₁ → ¬ Clr (Col.nt X false :: F)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro τ F hl _ hne
      cases F with
      | nil => exact absurd rfl hne
      | cons c w => simp at hl
    · intro X τ₁ F hl; omega
    · intro X τ₁ F hl; omega
  | succ n ih =>
    obtain ⟨hA, hB, hC⟩ := ih
    have hA' : ∀ (τ : List (Tok N)) (a : List (Col N)), a.length ≤ n → Chain isT τ →
        a <+: flat τ → Clr a → ∃ G τ', τ = G ++ τ' ∧ a = flat G ∧ (G = [] ∨ Bal G) := by
      intro τ a hl hc hp ha
      by_cases e : a = []
      · exact ⟨[], τ, rfl, by simp [e], .inl rfl⟩
      · obtain ⟨G, τ', h1, h2, h3⟩ := hA τ a hl hc e hp ha
        exact ⟨G, τ', h1, h2, .inr h3⟩
    refine ⟨?_, ?_, ?_⟩
    · -- (A) factors that start at a token boundary
      intro τ F hl hc hne hp hclr
      cases F with
      | nil => exact absurd rfl hne
      | cons c w =>
      obtain ⟨a, b, rfl, ha, hb⟩ := Clr.first hclr
      have hl' : a.length + b.length + 1 ≤ n := by
        simp only [length_cons, length_append] at hl; omega
      cases τ with
      | nil => simp at hp
      | cons t τ₁ =>
      cases t with
      | push X =>
        simp only [flat_cons, ftok, cons_append, nil_append, cons_prefix_cons] at hp
        obtain ⟨ec, hp1⟩ := hp
        subst ec
        cases a with
        | nil => simp [cons_prefix_cons] at hp1
        | cons d a' =>
          simp only [cons_append, cons_prefix_cons] at hp1
          obtain ⟨ed, hp2⟩ := hp1
          subst ed
          obtain ⟨G, τ', eτ, ea, hG⟩ :=
            hB X τ₁ a' (by simp only [length_cons] at hl'; omega) hc (pre_left hp2) ha
          subst eτ ea
          have hp' : b <+: flat τ' := by
            simpa [ftok, prefix_append_right_inj, cons_prefix_cons] using hp2
          have hc' : Chain isT (.pop X :: τ') :=
            Chain.of_append (l := .push X :: G) (by simpa using hc)
          rcases hb with hb | hb
          · obtain ⟨G₂, τ'', eτ, eb, hG₂⟩ := hA' τ' b (by omega) hc'.tail hp' hb
            subst eτ eb
            exact ⟨.push X :: G ++ .pop X :: G₂, τ'', by simp, by simp [ftok], Bal.prim hG hG₂⟩
          · obtain ⟨a₂, b₂, eb, ha₂, -⟩ := Clr.first hb
            subst eb
            obtain ⟨R, τ'', eτ, ea₂, hR⟩ := hA' τ' a₂
              (by simp only [length_append, length_cons] at hl'; omega) hc'.tail (pre_left hp') ha₂
            subst eτ ea₂
            have hp'' : Col.nt X false :: b₂ <+: flat τ'' := by
              simpa [prefix_append_right_inj] using hp'
            obtain ⟨τ₃, eτ, -⟩ := head_nt1 hp''
            subst eτ
            exact (star (by simpa using hc') hR).elim
      | pop X =>
        simp only [flat_cons, ftok, cons_append, nil_append, cons_prefix_cons] at hp
        obtain ⟨ec, hp1⟩ := hp
        subst ec
        cases a with
        | nil => simp [cons_prefix_cons] at hp1
        | cons d a' =>
          simp only [cons_append, cons_prefix_cons] at hp1
          obtain ⟨ed, hp2⟩ := hp1
          subst ed
          exact (hC X τ₁ a' (by simp only [length_cons] at hl'; omega) hc (pre_left hp2) ha).elim
      | em i =>
        simp only [flat_cons, ftok, cons_append, nil_append, cons_prefix_cons] at hp
        obtain ⟨ec, hp1⟩ := hp
        subst ec
        obtain ⟨G, τ', eτ, ea, hG⟩ := hA' τ₁ a (by omega) hc.tail (pre_left hp1) ha
        subst eτ ea
        rcases hG with eG | hG
        · subst eG
          have hp2 : Col.e i :: b <+: flat τ' := by simpa using hp1
          obtain ⟨τ₂, hτ, hp3⟩ := head_pos hp2
          rcases hτ with eτ | eτ
          · subst eτ
            rcases hc.1 with h | ⟨_, h⟩ <;> cases h
          · subst eτ
            have hc2 : Chain isT (.ef i :: τ₂) := hc.tail
            rcases hb with hb | hb
            · obtain ⟨G₂, τ'', eτ, eb, hG₂⟩ := hA' τ₂ b (by omega) hc2.tail hp3 hb
              subst eτ eb
              rcases hG₂ with eG | hG₂
              · subst eG
                exact ⟨[.em i, .ef i], τ'', by simp, by simp [ftok], Bal.pair i⟩
              · exact (ef_next_not_bal hc2 hG₂).elim
            · obtain ⟨a₃, b₃, eb, ha₃, -⟩ := Clr.first hb
              subst eb
              obtain ⟨G₃, τ'', eτ, ea₃, hG₃⟩ := hA' τ₂ a₃
                (by simp only [length_append, length_cons] at hl'; omega) hc2.tail (pre_left hp3) ha₃
              subst eτ ea₃
              rcases hG₃ with eG | hG₃
              · subst eG
                have hp4 : Col.e i :: b₃ <+: flat τ'' := by simpa using hp3
                obtain ⟨τ₃, hτ₃, -⟩ := head_pos hp4
                exact (ef_next_not_pos (by simpa using hc2) hτ₃).elim
              · exact (ef_next_not_bal hc2 hG₃).elim
        · exact (em_next_not_bal hc hG).elim
      | ef i =>
        simp only [flat_cons, ftok, cons_append, nil_append, cons_prefix_cons] at hp
        obtain ⟨ec, hp1⟩ := hp
        subst ec
        obtain ⟨G, τ', eτ, ea, hG⟩ := hA' τ₁ a (by omega) hc.tail (pre_left hp1) ha
        subst eτ ea
        rcases hG with eG | hG
        · subst eG
          have hp2 : Col.e i :: b <+: flat τ' := by simpa using hp1
          obtain ⟨τ₂, hτ, -⟩ := head_pos hp2
          exact (ef_next_not_pos (by simpa using hc) hτ).elim
        · exact (ef_next_not_bal hc hG).elim
    · -- (B) factors that start at the second letter of a push
      intro X τ₁ F hl hc hp hclr
      obtain ⟨a, b, eF, ha, hb⟩ := Clr.first hclr
      subst eF
      have hl' : a.length + b.length + 1 ≤ n := by
        simp only [length_cons, length_append] at hl; omega
      obtain ⟨G, τ', eτ, ea, hG⟩ := hA' τ₁ a (by omega) hc.tail (pre_left hp) ha
      subst eτ ea
      have hp1 : Col.nt X true :: b <+: flat τ' := by
        simpa [prefix_append_right_inj] using hp
      obtain ⟨τ'', eτ, hp2⟩ := head_nt2 hp1
      subst eτ
      have hc' : Chain isT (.pop X :: τ'') :=
        Chain.of_append (l := .push X :: G) (by simpa using hc)
      rcases hb with hb | hb
      · cases b with
        | nil => exact ⟨G, τ'', rfl, by simp, hG⟩
        | cons d b' =>
          simp only [cons_prefix_cons] at hp2
          obtain ⟨ed, hp3⟩ := hp2
          subst ed
          exact (hC X τ'' b' (by simp only [length_cons] at hl'; omega) hc' hp3 hb).elim
      · obtain ⟨a₄, b₄, eb, ha₄, -⟩ := Clr.first hb
        subst eb
        cases a₄ with
        | nil => simp [cons_prefix_cons] at hp2
        | cons d a' =>
          simp only [cons_append, cons_prefix_cons] at hp2
          obtain ⟨ed, hp3⟩ := hp2
          subst ed
          exact (hC X τ'' a'
            (by simp only [length_cons, length_append] at hl'; omega) hc' (pre_left hp3) ha₄).elim
    · -- (C) no factor starts at the second letter of a pop
      intro X τ₁ F hl hc hp hclr
      obtain ⟨a, b, eF, ha, -⟩ := Clr.first hclr
      subst eF
      have hl' : a.length + b.length + 1 ≤ n := by
        simp only [length_cons, length_append] at hl; omega
      obtain ⟨G, τ', eτ, ea, hG⟩ := hA' τ₁ a (by omega) hc.tail (pre_left hp) ha
      subst eτ ea
      have hp1 : Col.nt X false :: b <+: flat τ' := by
        simpa [prefix_append_right_inj] using hp
      obtain ⟨τ'', eτ, -⟩ := head_nt1 hp1
      subst eτ
      exact star (by simpa using hc) hG

/-- **Lemma 2 (i).** A nonempty clearable factor that starts at a token boundary is balanced. -/
theorem lemma2 {τ : List (Tok N)} {F : List (Col N)} (hc : Chain isT τ) (hne : F ≠ [])
    (hp : F <+: flat τ) (h : Clr F) : ∃ G τ', τ = G ++ τ' ∧ F = flat G ∧ Bal G :=
  (lemma2_aux F.length).1 τ F (Nat.le_refl _) hc hne hp h

/-- **Lemma 2 (ii).** A clearable factor that starts at the second letter of `push X`. -/
theorem lemma2_push {X : N} {τ₁ : List (Tok N)} {F : List (Col N)}
    (hc : Chain isT (.push X :: τ₁)) (hp : F <+: flat τ₁) (h : Clr (Col.nt X true :: F)) :
    ∃ G τ', τ₁ = G ++ .pop X :: τ' ∧ F = flat G ++ [Col.nt X true] ∧ (G = [] ∨ Bal G) :=
  (lemma2_aux (F.length + 1)).2.1 X τ₁ F (Nat.le_refl _) hc hp h

/-- **Lemma 2 (iii).** No clearable factor starts at the second letter of a pop. -/
theorem lemma2_pop {X : N} {τ₁ : List (Tok N)} {F : List (Col N)}
    (hc : Chain isT (.pop X :: τ₁)) (hp : F <+: flat τ₁) : ¬ Clr (Col.nt X false :: F) :=
  (lemma2_aux (F.length + 1)).2.2 X τ₁ F (Nat.le_refl _) hc hp

/-- A clearable token word is balanced. -/
theorem bal_of_clr {τ : List (Tok N)} (hc : Chain isT τ) (hne : τ ≠ []) (h : Clr (flat τ)) :
    Bal τ := by
  have hf : flat τ ≠ [] := by
    cases τ with
    | nil => exact absurd rfl hne
    | cons t τ' => cases t <;> simp [ftok]
  obtain ⟨G, τ', eτ, e, hG⟩ := lemma2 hc hf (prefix_refl _) h
  subst eτ
  have : flat τ' = [] := by simpa using e
  cases τ' with
  | nil => simpa using hG
  | cons t τ'' => cases t <;> simp [ftok] at this

end Clickomania

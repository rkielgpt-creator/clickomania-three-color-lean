module

public import Clickomania.Switch
public import Clickomania.Lemma2


@[expose] public section

/-!
# The many-colour reduction

`many_colour` : for a grammar `G` in the normal form of `Chain/Defs.lean`,
`Win (word G x) ↔ Accepts G x`, where `word G x` is the one-row puzzle of `Chain/Defs.lean`
and `Accepts` is acceptance by the pushdown (leftmost-derivation) semantics `Run`.

The normal form is a hypothesis: the theorem that every context-free language without the
empty word has such a grammar (double Greibach normal form) is not formalised here.
-/
namespace Clickomania
open List SameGame SameGame.Chain

variable {T N : Type}

/-- Leftmost derivations of a grammar in Greibach form, as runs of a pushdown automaton:
the stack holds the nonterminals still to be expanded. -/
inductive Run (G : Grammar T N) : List N → List T → Prop where
  | nil : Run G [] []
  | step {A : N} {β σ : List N} {a : T} {x : List T} :
      (A, β) ∈ G.rules a → Run G (β ++ σ) x → Run G (A :: σ) (a :: x)

/-- The language of `G`. -/
def Accepts (G : Grammar T N) (x : List T) : Prop := Run G [G.start] x

theorem gadget_eq (i j : Nat) (y : List (Col N)) :
    gadget i j y = Opt (Col.p i j) (Col.q i j) (y ++ [Col.e i]) := by
  simp [gadget, Opt, dbl]

/-- Stack of colours that stands for a stack of nonterminals (top first). -/
def enc (σ : List N) : List (Col N) := σ.flatMap fun X => [Col.nt X true, Col.nt X false]

@[simp] theorem enc_nil : enc ([] : List N) = [] := rfl
@[simp] theorem enc_cons (X : N) (σ : List N) :
    enc (X :: σ) = Col.nt X true :: Col.nt X false :: enc σ := rfl
theorem enc_append (σ ρ : List N) : enc (σ ++ ρ) = enc σ ++ enc ρ := by simp [enc]

/-! ### Completeness: a derivation gives a play -/

theorem sr_pushes (β : List N) (s : List (Col N)) :
    SR s (β.reverse.flatMap push) (enc β ++ s) := by
  induction β with
  | nil => exact .nil s
  | cons B β ih =>
    have h : SR (enc β ++ s) (push B) (enc (B :: β) ++ s) :=
      .opn _ (.opn _ (.nil _))
    simpa using ih.append h

theorem sr_rule (A : N) (β σ : List N) (i : Nat) :
    SR (enc (A :: σ)) (ruleWord (A, β) ++ [Col.e i]) (Col.e i :: enc (β ++ σ)) := by
  have h1 : SR (enc (A :: σ)) (pop A) (enc σ) := .cls _ (.cls _ (.nil _))
  have h2 := sr_pushes β (enc σ)
  have h3 : SR (enc β ++ enc σ) [Col.e i] (Col.e i :: (enc β ++ enc σ)) := .opn _ (.nil _)
  rw [enc_append]
  exact (h1.append h2).append h3

theorem sr_skips (i : Nat) (L : List ((N × List N) × Nat)) (s : List (Col N)) :
    SR s (L.flatMap fun rj => gadget i rj.2 (ruleWord rj.1)) s := by
  induction L with
  | nil => exact .nil s
  | cons rj L ih =>
    rw [flatMap_cons, gadget_eq]
    exact (sr_skip _ _ _ s).append ih

theorem mem_zipIdx_of_mem {β : Type} {r : β} {l : List β} (h : r ∈ l) (k : Nat) :
    ∃ j, (r, j) ∈ l.zipIdx k := by
  induction l generalizing k with
  | nil => cases h
  | cons a l ih =>
    rw [zipIdx_cons]
    rcases mem_cons.mp h with rfl | h
    · exact ⟨k, mem_cons_self⟩
    · obtain ⟨j, hj⟩ := ih h (k + 1)
      exact ⟨j, mem_cons_of_mem _ hj⟩

theorem sr_group (G : Grammar T N) {a : T} {A : N} {β : List N} (h : (A, β) ∈ G.rules a)
    (i : Nat) (σ : List N) : SR (enc (A :: σ)) (group G i a) (enc (β ++ σ)) := by
  obtain ⟨j, hj⟩ := mem_zipIdx_of_mem h 0
  obtain ⟨L₁, L₂, e⟩ := append_of_mem hj
  unfold group
  rw [e, flatMap_append, flatMap_cons]
  have h1 := sr_skips i L₁ (enc (A :: σ))
  have h2 : SR (enc (A :: σ)) (gadget i j (ruleWord (A, β))) (Col.e i :: enc (β ++ σ)) := by
    rw [gadget_eq]; exact sr_take _ _ (sr_rule A β σ i)
  have h3 := sr_skips i L₂ (Col.e i :: enc (β ++ σ))
  have h4 : SR (Col.e i :: enc (β ++ σ)) [Col.e i] (enc (β ++ σ)) := .cls _ (.nil _)
  exact ((h1.append (h2.append h3)).append h4)

theorem sr_of_run (G : Grammar T N) {σ : List N} {x : List T} (h : Run G σ x) :
    ∀ k, SR (enc σ) ((x.zipIdx k).flatMap fun ai => group G ai.2 ai.1) [] := by
  induction h with
  | nil => intro k; exact .nil _
  | step hr _ ih =>
    intro k
    rw [zipIdx_cons, flatMap_cons]
    exact (sr_group G hr k _).append (ih (k + 1))

theorem win_of_accepts (G : Grammar T N) {x : List T} (h : Accepts G x) : Win (word G x) := by
  rw [win_iff_sr]
  have h1 : SR [] (push G.start) (enc [G.start] : List (Col N)) := .opn _ (.opn _ (.nil _))
  exact h1.append (sr_of_run G h 0)

/-! ### Soundness, step 1: every gadget is skipped or fired -/

/-- The gadget a switch colour belongs to. -/
def swOf : Col N → Option (Nat × Nat)
  | .p i j => some (i, j)
  | .q i j => some (i, j)
  | _ => none

/-- A word without switch colours. -/
def SwFree (w : List (Col N)) : Prop := ∀ c ∈ w, swOf c = none

theorem SwFree.not_mem {w : List (Col N)} (h : SwFree w) (i j : Nat) :
    Col.p i j ∉ w ∧ Col.q i j ∉ w :=
  ⟨fun hc => by simpa [swOf] using h _ hc, fun hc => by simpa [swOf] using h _ hc⟩

theorem SwFree.append {u v : List (Col N)} (hu : SwFree u) (hv : SwFree v) : SwFree (u ++ v) := by
  intro c hc
  rcases mem_append.mp hc with h | h
  · exact hu c h
  · exact hv c h

theorem swFree_ruleWord (r : N × List N) : SwFree (ruleWord r) := by
  intro c hc
  simp only [ruleWord, pop, push, mem_append, mem_cons, mem_flatMap, mem_reverse] at hc
  rcases hc with (rfl | rfl | h) | ⟨_, _, (rfl | rfl | h)⟩
  all_goals first | rfl | simp at h

theorem swFree_rule_e (r : N × List N) (i : Nat) : SwFree (ruleWord r ++ [Col.e i]) :=
  (swFree_ruleWord r).append (by intro c hc; simp at hc; subst hc; rfl)

theorem sw_gadgets (i : Nat) (l : List (N × List N)) (k : Nat) :
    ∀ c ∈ (l.zipIdx k).flatMap (fun rj => gadget i rj.2 (ruleWord rj.1)),
      ∀ i' j', swOf c = some (i', j') → i' = i ∧ k ≤ j' := by
  induction l generalizing k with
  | nil => intro c hc; simp at hc
  | cons r l ih =>
    intro c hc i' j' hsw
    rw [zipIdx_cons, flatMap_cons, mem_append] at hc
    rcases hc with hc | hc
    · rw [gadget_eq, mem_Opt] at hc
      have hfree := swFree_rule_e r i
      rcases hc with rfl | rfl | h
      · simp [swOf] at hsw; omega
      · simp [swOf] at hsw; omega
      · rw [hfree c h] at hsw; cases hsw
    · obtain ⟨h1, h2⟩ := ih (k + 1) c hc i' j' hsw
      exact ⟨h1, by omega⟩

theorem sw_groups (G : Grammar T N) (x : List T) (k : Nat) :
    ∀ c ∈ (x.zipIdx k).flatMap (fun ai => group G ai.2 ai.1),
      ∀ i' j', swOf c = some (i', j') → k ≤ i' := by
  induction x generalizing k with
  | nil => intro c hc; simp at hc
  | cons a x ih =>
    intro c hc i' j' hsw
    rw [zipIdx_cons, flatMap_cons, mem_append] at hc
    rcases hc with hc | hc
    · unfold group at hc
      rcases mem_append.mp hc with hc | hc
      · exact (sw_gadgets k (G.rules a) 0 c hc i' j' hsw).1 ▸ Nat.le_refl _
      · simp at hc; subst hc; cases hsw
    · have := ih (k + 1) c hc i' j' hsw
      omega

variable [DecidableEq N]

/-- Inside one group: each gadget is skipped or replaced by its rule word. -/
theorem fire_group (i : Nat) (l : List (N × List N)) :
    ∀ (k : Nat) (s u v : List (Col N)), SwFree s → SwFree u →
      (∀ c ∈ v, ∀ i' j', swOf c = some (i', j') → i < i') →
      SR s (u ++ (((l.zipIdx k).flatMap fun rj => gadget i rj.2 (ruleWord rj.1)) ++ v)) [] →
      ∃ fs : List (N × List N), (∀ r ∈ fs, r ∈ l) ∧
        SR s (u ++ ((fs.flatMap fun r => ruleWord r ++ [Col.e i]) ++ v)) [] := by
  induction l with
  | nil => intro k s u v _ _ _ h; exact ⟨[], by simp, by simpa using h⟩
  | cons r l ih =>
    intro k s u v hs hu hv h
    rw [zipIdx_cons, flatMap_cons, gadget_eq, append_assoc] at h
    have hpq : (Col.p i k : Col N) ≠ Col.q i k := by intro e; cases e
    have hrest : (Col.p i k : Col N) ∉
          ((l.zipIdx (k + 1)).flatMap fun rj => gadget i rj.2 (ruleWord rj.1)) ++ v ∧
        (Col.q i k : Col N) ∉
          ((l.zipIdx (k + 1)).flatMap fun rj => gadget i rj.2 (ruleWord rj.1)) ++ v := by
      constructor
      · intro hc
        rcases mem_append.mp hc with hc | hc
        · have := (sw_gadgets i l (k + 1) _ hc i k rfl).2; omega
        · have := hv _ hc i k rfl; omega
      · intro hc
        rcases mem_append.mp hc with hc | hc
        · have := (sw_gadgets i l (k + 1) _ hc i k rfl).2; omega
        · have := hv _ hc i k rfl; omega
    rcases (switch_mid hpq (hs.not_mem i k) (hu.not_mem i k)
        ((swFree_rule_e r i).not_mem i k) hrest).mp h with h | h
    · obtain ⟨fs, hfs, h'⟩ := ih (k + 1) s u v hs hu hv h
      exact ⟨fs, fun r hr => mem_cons_of_mem _ (hfs r hr), h'⟩
    · rw [← append_assoc] at h
      obtain ⟨fs, hfs, h'⟩ := ih (k + 1) s (u ++ (ruleWord r ++ [Col.e i])) v hs
        (hu.append (swFree_rule_e r i)) hv h
      refine ⟨r :: fs, ?_, ?_⟩
      · intro r' hr'
        rcases mem_cons.mp hr' with rfl | hr'
        · exact mem_cons_self
        · exact mem_cons_of_mem _ (hfs r' hr')
      · simpa [append_assoc] using h'

/-! ### Token words of the fired rules -/

/-- Tokens of a rule word. -/
def rtok (r : N × List N) : List (Tok N) := .pop r.1 :: r.2.reverse.map .push

omit [DecidableEq N] in
theorem flat_map_push (l : List N) : flat (l.map Tok.push) = l.flatMap push := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ftok, push, ih]

omit [DecidableEq N] in
theorem flat_rtok (r : N × List N) : flat (rtok r) = ruleWord r := by
  show ftok (.pop r.1) ++ flat (r.2.reverse.map Tok.push) = pop r.1 ++ r.2.reverse.flatMap push
  rw [flat_map_push]; rfl

/-- Tokens of group `k` after firing the rules `fs`. -/
def vgroup (k : Nat) (fs : List (N × List N)) : List (Tok N) :=
  (fs.flatMap fun r => rtok r ++ [.em k]) ++ [.ef k]

omit [DecidableEq N] in
theorem flat_vgroup (k : Nat) (fs : List (N × List N)) :
    flat (vgroup k fs) = (fs.flatMap fun r => ruleWord r ++ [Col.e k]) ++ [Col.e k] := by
  induction fs with
  | nil => simp [vgroup, ftok]
  | cons r fs ih =>
    simp only [vgroup, flatMap_cons, flat_append, append_assoc] at ih ⊢
    rw [ih]
    simp [flat_rtok, ftok]

/-- The token words that remain after every gadget is skipped or fired. -/
inductive Fired (G : Grammar T N) : Nat → List T → List (Tok N) → Prop where
  | nil (k : Nat) : Fired G k [] []
  | cons {k : Nat} {a : T} {x : List T} {fs : List (N × List N)} {τ : List (Tok N)} :
      (∀ r ∈ fs, r ∈ G.rules a) → Fired G (k + 1) x τ → Fired G k (a :: x) (vgroup k fs ++ τ)

theorem swFree_vgroup (k : Nat) (fs : List (N × List N)) : SwFree (flat (vgroup k fs)) := by
  rw [flat_vgroup]
  refine SwFree.append ?_ (by intro c hc; simp at hc; subst hc; rfl)
  intro c hc
  obtain ⟨r, _, hr⟩ := mem_flatMap.mp hc
  exact swFree_rule_e r k c hr

theorem fire_all (G : Grammar T N) (x : List T) :
    ∀ (k : Nat) (s u : List (Col N)), SwFree s → SwFree u →
      SR s (u ++ (x.zipIdx k).flatMap fun ai => group G ai.2 ai.1) [] →
      ∃ τ, Fired G k x τ ∧ SR s (u ++ flat τ) [] := by
  induction x with
  | nil => intro k s u _ _ h; exact ⟨[], .nil k, by simpa using h⟩
  | cons a x ih =>
    intro k s u hs hu h
    rw [zipIdx_cons, flatMap_cons] at h
    unfold group at h
    rw [append_assoc] at h
    have hv : ∀ c ∈ [Col.e k] ++ (x.zipIdx (k + 1)).flatMap (fun ai => group G ai.2 ai.1),
        ∀ i' j', swOf c = some (i', j') → k < i' := by
      intro c hc i' j' hsw
      rcases mem_append.mp hc with hc | hc
      · simp at hc; subst hc; cases hsw
      · have := sw_groups G x (k + 1) c hc i' j' hsw; omega
    obtain ⟨fs, hfs, h'⟩ := fire_group k (G.rules a) 0 s u _ hs hu hv h
    have h'' : SR s ((u ++ flat (vgroup k fs)) ++
        (x.zipIdx (k + 1)).flatMap (fun ai => group G ai.2 ai.1)) [] := by
      rw [flat_vgroup]; simpa [append_assoc] using h'
    obtain ⟨τ, hτ, h3⟩ := ih (k + 1) s _ hs (hu.append (swFree_vgroup k fs)) h''
    exact ⟨vgroup k fs ++ τ, .cons hfs hτ, by simpa [append_assoc] using h3⟩

/-! ### Soundness, step 2: the token word satisfies the local conditions -/

omit [DecidableEq N] in
theorem adj_push (isT : N → Prop) (X : N) (t : Tok N) : Adj isT (.push X) t := by
  cases t <;> trivial

omit [DecidableEq N] in
theorem chain_cons_push {isT : N → Prop} {L : List (Tok N)} (X : N) (h : Chain isT L) :
    Chain isT (.push X :: L) := by
  cases L with
  | nil => trivial
  | cons b l => exact ⟨adj_push isT X b, h⟩

omit [DecidableEq N] in
theorem chain_pushes {isT : N → Prop} {L : List (Tok N)} (ps : List N) (h : Chain isT L) :
    Chain isT (ps.map Tok.push ++ L) := by
  induction ps with
  | nil => exact h
  | cons X ps ih => exact chain_cons_push X ih

omit [DecidableEq N] in
theorem chain_rtok {G : Grammar T N} (hNF : G.NormalForm) {a : T} {r : N × List N}
    (hr : r ∈ G.rules a) {k : Nat} {L : List (Tok N)} (h : Chain G.IsT (.em k :: L)) :
    Chain G.IsT (rtok r ++ .em k :: L) := by
  obtain ⟨A, β⟩ := r
  show Chain G.IsT (.pop A :: (β.reverse.map Tok.push ++ .em k :: L))
  have hM := chain_pushes (isT := G.IsT) β.reverse h
  cases hβ : β.reverse with
  | nil => rw [hβ] at hM; exact ⟨trivial, hM⟩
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

omit [DecidableEq N] in
theorem chain_vgroup_tail {G : Grammar T N} (hNF : G.NormalForm) {a : T} {k : Nat}
    {τ : List (Tok N)} (h : Chain G.IsT (.ef k :: τ)) :
    ∀ fs : List (N × List N), (∀ r ∈ fs, r ∈ G.rules a) →
      Chain G.IsT (.em k :: ((fs.flatMap fun r => rtok r ++ [.em k]) ++ .ef k :: τ)) := by
  intro fs
  induction fs with
  | nil => intro _; exact ⟨.inl rfl, h⟩
  | cons r fs ih =>
    intro hfs
    have h1 := ih (fun r' hr' => hfs r' (mem_cons_of_mem _ hr'))
    have h2 := chain_rtok hNF (hfs r mem_cons_self) h1
    have e : (Tok.em k : Tok N) :: (((r :: fs).flatMap fun r => rtok r ++ [.em k]) ++ .ef k :: τ) =
        .em k :: (rtok r ++ .em k :: ((fs.flatMap fun r => rtok r ++ [.em k]) ++ .ef k :: τ)) := by
      simp
    rw [e]
    exact ⟨.inr ⟨r.1, rfl⟩, h2⟩

omit [DecidableEq N] in
theorem chain_fired {G : Grammar T N} (hNF : G.NormalForm) {k : Nat} {x : List T}
    {τ : List (Tok N)} (h : Fired G k x τ) :
    ∀ t : Tok N, ((∃ X, t = .push X) ∨ ∃ i, i < k ∧ t = .ef i) → Chain G.IsT (t :: τ) := by
  induction h with
  | nil k => intro t _; trivial
  | @cons k a x fs τ hfs _ ih =>
    intro t ht
    have h0 : Chain G.IsT (.ef k :: τ) := ih _ (.inr ⟨k, Nat.lt_succ_self k, rfl⟩)
    cases fs with
    | nil =>
      show Chain G.IsT (t :: .ef k :: τ)
      refine ⟨?_, h0⟩
      rcases ht with ⟨X, rfl⟩ | ⟨i, hi, rfl⟩
      · trivial
      · exact .inr ⟨k, rfl, by omega⟩
    | cons r fs =>
      have h1 := chain_vgroup_tail hNF h0 fs (fun r' hr' => hfs r' (mem_cons_of_mem _ hr'))
      have h2 := chain_rtok hNF (hfs r mem_cons_self) h1
      have e : t :: (vgroup k (r :: fs) ++ τ) =
          t :: (rtok r ++ .em k :: ((fs.flatMap fun r => rtok r ++ [.em k]) ++ .ef k :: τ)) := by
        simp [vgroup]
      rw [e]
      obtain ⟨A, β⟩ := r
      refine ⟨?_, h2⟩
      rcases ht with ⟨X, rfl⟩ | ⟨i, hi, rfl⟩
      · trivial
      · exact .inl ⟨A, rfl⟩

/-! ### Soundness, step 3: a balanced token word is a derivation -/

theorem texec_pushes (β σ : List N) (L : List (Tok N)) :
    texec (σ, none) (β.reverse.map Tok.push ++ L) = texec (β ++ σ, none) L := by
  induction β generalizing L with
  | nil => rfl
  | cons B β ih =>
    have e : (B :: β).reverse.map Tok.push ++ L = β.reverse.map Tok.push ++ (.push B :: L) := by
      simp
    rw [e, ih]
    simp [texec_cons, tstep]

theorem texec_rtok_some {r : N × List N} {σ : List N} {L : List (Tok N)}
    {st : List N × Option Nat} (h : texec (σ, none) (rtok r ++ L) = some st) :
    ∃ σ', σ = r.1 :: σ' ∧ texec (r.2 ++ σ', none) L = some st := by
  obtain ⟨A, β⟩ := r
  change texec (σ, none) (.pop A :: (β.reverse.map Tok.push ++ L)) = some st at h
  cases σ with
  | nil => simp [texec_cons, tstep] at h
  | cons Y σ' =>
    by_cases e : Y = A
    · subst e
      refine ⟨σ', rfl, ?_⟩
      have h2 : texec (σ', none) (β.reverse.map Tok.push ++ L) = some st := by
        simpa [texec_cons, tstep] using h
      rwa [texec_pushes] at h2
    · simp [texec_cons, tstep, e] at h

theorem run_of_fired {G : Grammar T N} {k : Nat} {x : List T} {τ : List (Tok N)}
    (h : Fired G k x τ) : ∀ σ, texec (σ, none) τ = some ([], none) → Run G σ x := by
  induction h with
  | nil k =>
    intro σ h
    simp at h
    subst h
    exact .nil
  | @cons k a x fs τ hfs _ ih =>
    intro σ h
    cases fs with
    | nil => simp [vgroup, texec_cons, tstep] at h
    | cons r fs =>
      have e : vgroup k (r :: fs) ++ τ =
          rtok r ++ (.em k :: ((fs.flatMap fun r => rtok r ++ [.em k]) ++ .ef k :: τ)) := by
        simp [vgroup]
      rw [e] at h
      obtain ⟨σ', rfl, h'⟩ := texec_rtok_some h
      cases fs with
      | nil =>
        have h'' : texec (r.2 ++ σ', none) τ = some ([], none) := by
          simpa [texec_cons, tstep] using h'
        exact .step (hfs r mem_cons_self) (ih _ h'')
      | cons r' fs' =>
        obtain ⟨A', β'⟩ := r'
        simp [texec_cons, tstep, rtok] at h'

/-! ### The theorem -/

theorem accepts_of_win {G : Grammar T N} (hNF : G.NormalForm) {x : List T}
    (h : Win (word G x)) : Accepts G x := by
  rw [win_iff_sr] at h
  have hS : SwFree (push G.start : List (Col N)) := by
    intro c hc; simp [push] at hc; rcases hc with rfl | rfl <;> rfl
  obtain ⟨τ, hτ, h'⟩ := fire_all G x 0 [] (push G.start) (by intro c hc; cases hc) hS h
  have hclr : Clr (flat (.push G.start :: τ)) := h'
  have hch : Chain G.IsT (.push G.start :: τ) := chain_fired hNF hτ _ (.inl ⟨_, rfl⟩)
  have hbal := bal_of_clr hch (by simp) hclr
  have he : texec ([G.start], none) τ = some ([], none) := by
    simpa [texec_cons, tstep] using hbal.2
  exact run_of_fired hτ _ he

/-- **The many-colour reduction.** For a grammar in the normal form, the one-row puzzle
`word G x` can be cleared exactly when `G` generates `x`. -/
theorem many_colour {G : Grammar T N} (hNF : G.NormalForm) (x : List T) :
    Win (word G x) ↔ Accepts G x :=
  ⟨accepts_of_win hNF, win_of_accepts G⟩

end Clickomania

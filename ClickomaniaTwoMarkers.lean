module
public import Clickomania.Reduction
public import Mathlib.Tactic
@[expose] public section
namespace Clickomania
open List SameGame SameGame.Chain
variable {T N : Type}

def parityCol : Col N → Col N
  | .e i => .e (i % 2)
  | a => a

def gadgetP (i j : Nat) (y : List (Col N)) : List (Col N) :=
  Opt (Col.p i j) (Col.q i j) (y ++ [Col.e (i % 2)])

def groupP (G : Grammar T N) (i : Nat) (a : T) : List (Col N) :=
  ((G.rules a).zipIdx.flatMap fun rj => gadgetP i rj.2 (ruleWord rj.1)) ++ [Col.e (i % 2)]

def wordP (G : Grammar T N) (x : List T) : List (Col N) :=
  push G.start ++ x.zipIdx.flatMap fun ai => groupP G ai.2 ai.1

theorem gadgetP_eq (i j : Nat) (y : List (Col N)) :
    gadgetP i j y = Opt (Col.p i j) (Col.q i j) (y ++ [Col.e (i % 2)]) := rfl

theorem sr_skipsP (i : Nat) (L : List ((N × List N) × Nat)) (s : List (Col N)) :
    SR s (L.flatMap fun rj => gadgetP i rj.2 (ruleWord rj.1)) s := by
  induction L with
  | nil => exact .nil s
  | cons rj L ih =>
    rw [flatMap_cons, gadgetP_eq]
    exact (sr_skip _ _ _ s).append ih

theorem sr_groupP (G : Grammar T N) {a : T} {A : N} {β : List N} (h : (A, β) ∈ G.rules a)
    (i : Nat) (σ : List N) : SR (enc (A :: σ)) (groupP G i a) (enc (β ++ σ)) := by
  obtain ⟨j, hj⟩ := mem_zipIdx_of_mem h 0
  obtain ⟨L₁, L₂, e⟩ := append_of_mem hj
  unfold groupP
  rw [e, flatMap_append, flatMap_cons]
  have h1 := sr_skipsP i L₁ (enc (A :: σ))
  have h2 : SR (enc (A :: σ)) (gadgetP i j (ruleWord (A, β))) (Col.e (i % 2) :: enc (β ++ σ)) := by
    rw [gadgetP_eq]; exact sr_take _ _ (sr_rule A β σ (i % 2))
  have h3 := sr_skipsP i L₂ (Col.e (i % 2) :: enc (β ++ σ))
  have h4 : SR (Col.e (i % 2) :: enc (β ++ σ)) [Col.e (i % 2)] (enc (β ++ σ)) := .cls _ (.nil _)
  exact ((h1.append (h2.append h3)).append h4)

theorem sr_of_runP (G : Grammar T N) {σ : List N} {x : List T} (h : Run G σ x) :
    ∀ k, SR (enc σ) ((x.zipIdx k).flatMap fun ai => groupP G ai.2 ai.1) [] := by
  induction h with
  | nil => intro k; exact .nil _
  | step hr _ ih =>
    intro k
    rw [zipIdx_cons, flatMap_cons]
    exact (sr_groupP G hr k _).append (ih (k + 1))

theorem win_of_acceptsP (G : Grammar T N) {x : List T} (h : Accepts G x) : Win (wordP G x) := by
  rw [win_iff_sr]
  have h1 : SR [] (push G.start) (enc [G.start] : List (Col N)) := .opn _ (.opn _ (.nil _))
  exact h1.append (sr_of_runP G h 0)

theorem sw_gadgetsP (i : Nat) (l : List (N × List N)) (k : Nat) :
    ∀ c ∈ (l.zipIdx k).flatMap (fun rj => gadgetP i rj.2 (ruleWord rj.1)),
      ∀ i' j', swOf c = some (i', j') → i' = i ∧ k ≤ j' := by
  induction l generalizing k with
  | nil => intro c hc; simp at hc
  | cons r l ih =>
    intro c hc i' j' hsw
    rw [zipIdx_cons, flatMap_cons, mem_append] at hc
    rcases hc with hc | hc
    · rw [gadgetP_eq, mem_Opt] at hc
      have hfree := swFree_rule_e r (i % 2)
      rcases hc with rfl | rfl | h
      · simp [swOf] at hsw; omega
      · simp [swOf] at hsw; omega
      · rw [hfree c h] at hsw; cases hsw
    · obtain ⟨h1, h2⟩ := ih (k + 1) c hc i' j' hsw
      exact ⟨h1, by omega⟩

theorem sw_groupsP (G : Grammar T N) (x : List T) (k : Nat) :
    ∀ c ∈ (x.zipIdx k).flatMap (fun ai => groupP G ai.2 ai.1),
      ∀ i' j', swOf c = some (i', j') → k ≤ i' := by
  induction x generalizing k with
  | nil => intro c hc; simp at hc
  | cons a x ih =>
    intro c hc i' j' hsw
    rw [zipIdx_cons, flatMap_cons, mem_append] at hc
    rcases hc with hc | hc
    · unfold groupP at hc
      rcases mem_append.mp hc with hc | hc
      · exact (sw_gadgetsP k (G.rules a) 0 c hc i' j' hsw).1 ▸ Nat.le_refl _
      · simp at hc; subst hc; cases hsw
    · have := ih (k + 1) c hc i' j' hsw
      omega

variable [DecidableEq N]

/-- Inside one group: each gadgetP is skipped or replaced by its rule word. -/
theorem fire_groupP (i : Nat) (l : List (N × List N)) :
    ∀ (k : Nat) (s u v : List (Col N)), SwFree s → SwFree u →
      (∀ c ∈ v, ∀ i' j', swOf c = some (i', j') → i < i') →
      SR s (u ++ (((l.zipIdx k).flatMap fun rj => gadgetP i rj.2 (ruleWord rj.1)) ++ v)) [] →
      ∃ fs : List (N × List N), (∀ r ∈ fs, r ∈ l) ∧
        SR s (u ++ ((fs.flatMap fun r => ruleWord r ++ [Col.e (i % 2)]) ++ v)) [] := by
  induction l with
  | nil => intro k s u v _ _ _ h; exact ⟨[], by simp, by simpa using h⟩
  | cons r l ih =>
    intro k s u v hs hu hv h
    rw [zipIdx_cons, flatMap_cons, gadgetP_eq, append_assoc] at h
    have hpq : (Col.p i k : Col N) ≠ Col.q i k := by intro e; cases e
    have hrest : (Col.p i k : Col N) ∉
          ((l.zipIdx (k + 1)).flatMap fun rj => gadgetP i rj.2 (ruleWord rj.1)) ++ v ∧
        (Col.q i k : Col N) ∉
          ((l.zipIdx (k + 1)).flatMap fun rj => gadgetP i rj.2 (ruleWord rj.1)) ++ v := by
      constructor
      · intro hc
        rcases mem_append.mp hc with hc | hc
        · have := (sw_gadgetsP i l (k + 1) _ hc i k rfl).2; omega
        · have := hv _ hc i k rfl; omega
      · intro hc
        rcases mem_append.mp hc with hc | hc
        · have := (sw_gadgetsP i l (k + 1) _ hc i k rfl).2; omega
        · have := hv _ hc i k rfl; omega
    rcases (switch_mid hpq (hs.not_mem i k) (hu.not_mem i k)
        ((swFree_rule_e r (i % 2)).not_mem i k) hrest).mp h with h | h
    · obtain ⟨fs, hfs, h'⟩ := ih (k + 1) s u v hs hu hv h
      exact ⟨fs, fun r hr => mem_cons_of_mem _ (hfs r hr), h'⟩
    · rw [← append_assoc] at h
      obtain ⟨fs, hfs, h'⟩ := ih (k + 1) s (u ++ (ruleWord r ++ [Col.e (i % 2)])) v hs
        (hu.append (swFree_rule_e r (i % 2))) hv h
      refine ⟨r :: fs, ?_, ?_⟩
      · intro r' hr'
        rcases mem_cons.mp hr' with rfl | hr'
        · exact mem_cons_self
        · exact mem_cons_of_mem _ (hfs r' hr')
      · simpa [append_assoc] using h'

inductive FiredP (G : Grammar T N) : Nat → List T → List (Tok N) → Prop where
  | nil (k : Nat) : FiredP G k [] []
  | cons {k : Nat} {a : T} {x : List T} {fs : List (N × List N)} {τ : List (Tok N)} :
      (∀ r ∈ fs, r ∈ G.rules a) → FiredP G (k + 1) x τ → FiredP G k (a :: x) (vgroup (k % 2) fs ++ τ)

theorem fire_allP (G : Grammar T N) (x : List T) :
    ∀ (k : Nat) (s u : List (Col N)), SwFree s → SwFree u →
      SR s (u ++ (x.zipIdx k).flatMap fun ai => groupP G ai.2 ai.1) [] →
      ∃ τ, FiredP G k x τ ∧ SR s (u ++ flat τ) [] := by
  induction x with
  | nil => intro k s u _ _ h; exact ⟨[], .nil k, by simpa using h⟩
  | cons a x ih =>
    intro k s u hs hu h
    rw [zipIdx_cons, flatMap_cons] at h
    unfold groupP at h
    rw [append_assoc] at h
    have hv : ∀ c ∈ [Col.e (k % 2)] ++ (x.zipIdx (k + 1)).flatMap (fun ai => groupP G ai.2 ai.1),
        ∀ i' j', swOf c = some (i', j') → k < i' := by
      intro c hc i' j' hsw
      rcases mem_append.mp hc with hc | hc
      · simp at hc; subst hc; cases hsw
      · have := sw_groupsP G x (k + 1) c hc i' j' hsw; omega
    obtain ⟨fs, hfs, h'⟩ := fire_groupP k (G.rules a) 0 s u _ hs hu hv h
    have h'' : SR s ((u ++ flat (vgroup (k % 2) fs)) ++
        (x.zipIdx (k + 1)).flatMap (fun ai => groupP G ai.2 ai.1)) [] := by
      rw [flat_vgroup]; simpa [append_assoc] using h'
    obtain ⟨τ, hτ, h3⟩ := ih (k + 1) s _ hs (hu.append (swFree_vgroup (k % 2) fs)) h''
    exact ⟨vgroup (k % 2) fs ++ τ, .cons hfs hτ, by simpa [append_assoc] using h3⟩


omit [DecidableEq N] in
theorem chain_firedP {G : Grammar T N} (hNF : G.NormalForm) {k : Nat} {x : List T}
    {τ : List (Tok N)} (h : FiredP G k x τ) :
    ∀ t : Tok N, ((∃ X, t = .push X) ∨ ∃ i, i ≠ k % 2 ∧ t = .ef i) → Chain G.IsT (t :: τ) := by
  induction h with
  | nil k => intro t _; trivial
  | @cons k a x fs τ hfs _ ih =>
    intro t ht
    have h0 : Chain G.IsT (.ef (k % 2) :: τ) := ih _ (.inr ⟨k % 2, by omega, rfl⟩)
    cases fs with
    | nil =>
      show Chain G.IsT (t :: .ef (k % 2) :: τ)
      refine ⟨?_, h0⟩
      rcases ht with ⟨X, rfl⟩ | ⟨i, hi, rfl⟩
      · trivial
      · exact .inr ⟨k % 2, rfl, Ne.symm hi⟩
    | cons r fs =>
      have h1 := chain_vgroup_tail hNF h0 fs (fun r' hr' => hfs r' (mem_cons_of_mem _ hr'))
      have h2 := chain_rtok hNF (hfs r mem_cons_self) h1
      have e : t :: (vgroup (k % 2) (r :: fs) ++ τ) =
          t :: (rtok r ++ .em (k % 2) :: ((fs.flatMap fun r => rtok r ++ [.em (k % 2)]) ++ .ef (k % 2) :: τ)) := by
        simp [vgroup]
      rw [e]
      obtain ⟨A, β⟩ := r
      refine ⟨?_, h2⟩
      rcases ht with ⟨X, rfl⟩ | ⟨i, hi, rfl⟩
      · trivial
      · exact .inl ⟨A, rfl⟩

theorem run_of_firedP {G : Grammar T N} {k : Nat} {x : List T} {τ : List (Tok N)}
    (h : FiredP G k x τ) : ∀ σ, texec (σ, none) τ = some ([], none) → Run G σ x := by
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
      have e : vgroup (k % 2) (r :: fs) ++ τ =
          rtok r ++ (.em (k % 2) :: ((fs.flatMap fun r => rtok r ++ [.em (k % 2)]) ++ .ef (k % 2) :: τ)) := by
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

theorem accepts_of_winP {G : Grammar T N} (hNF : G.NormalForm) {x : List T}
    (h : Win (wordP G x)) : Accepts G x := by
  rw [win_iff_sr] at h
  have hS : SwFree (push G.start : List (Col N)) := by
    intro c hc; simp [push] at hc; rcases hc with rfl | rfl <;> rfl
  obtain ⟨τ, hτ, h'⟩ := fire_allP G x 0 [] (push G.start) (by intro c hc; cases hc) hS h
  have hclr : Clr (flat (.push G.start :: τ)) := h'
  have hch : Chain G.IsT (.push G.start :: τ) := chain_firedP hNF hτ _ (.inl ⟨_, rfl⟩)
  have hbal := bal_of_clr hch (by simp) hclr
  have he : texec ([G.start], none) τ = some ([], none) := by
    simpa [texec_cons, tstep] using hbal.2
  exact run_of_firedP hτ _ he

/-- **The many-colour reduction.** For a grammar in the normal form, the one-row puzzle
`wordP G x` can be cleared exactly when `G` generates `x`. -/
theorem many_colourP {G : Grammar T N} (hNF : G.NormalForm) (x : List T) :
    Win (wordP G x) ↔ Accepts G x :=
  ⟨accepts_of_winP hNF, win_of_acceptsP G⟩


#print axioms many_colourP
end Clickomania

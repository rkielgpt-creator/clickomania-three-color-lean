module

public import Chain.Layout
public import Chain.Glue


@[expose] public section

/-!
# Chain bound, part 14: the bound for the concrete word

19 December 2026. Mathlib-free.

`infix_flatten` : an infix of a concatenation of blocks is a piece of one block,
then whole blocks, then a piece of one block.
`chain_bound_core` : `ChainBound G (4 * L + 6)` when every group has length at most `L`,
from Corollary 3 (`TokenNoThree G`), `RuleWordsReduced G`, and the fact that a
word with a cover is a winner (`Cover.win`, which lives in the Mathlib part of
the package and is supplied in `Chain/Final.lean`).
-/
namespace SameGame.Chain
open List

variable {α : Type}

theorem prefix_flatten (Lmax : Nat) : ∀ (B : List (List α)) (I t : List α),
    B.flatten = I ++ t → (∀ b ∈ B, b.length ≤ Lmax) →
    ∃ M B2 T, B = M ++ B2 ∧ I = M.flatten ++ T ∧ T.length ≤ Lmax ∧ ∀ c ∈ T, ∃ b ∈ B2, c ∈ b
  | [], I, t, h, _ => by
      have h' : I ++ t = [] := h.symm
      have : I = [] := (append_eq_nil_iff.mp h').1
      subst this
      exact ⟨[], [], [], rfl, rfl, by simp, by simp⟩
  | b :: B, I, t, h, hL => by
      rw [flatten_cons] at h
      rcases append_eq_append_iff.mp h with ⟨a', e1, e2⟩ | ⟨c', e1, e2⟩
      · obtain ⟨M, B2, T, rfl, rfl, h3, h4⟩ :=
          prefix_flatten Lmax B a' t e2 (fun b' hb' => hL b' (mem_cons_of_mem _ hb'))
        exact ⟨b :: M, B2, T, rfl, by rw [e1]; simp, h3, h4⟩
      · refine ⟨[], b :: B, I, rfl, rfl, ?_,
          fun c hc => ⟨b, mem_cons_self, by rw [e1]; exact mem_append_left _ hc⟩⟩
        have := hL b mem_cons_self
        rw [e1] at this
        simp only [length_append] at this
        omega

theorem infix_flatten (Lmax : Nat) : ∀ (B : List (List α)) (s I t : List α),
    B.flatten = s ++ (I ++ t) → (∀ b ∈ B, b.length ≤ Lmax) →
    ∃ B1 M B2 H T, B = B1 ++ M ++ B2 ∧ I = H ++ M.flatten ++ T ∧
      H.length ≤ Lmax ∧ T.length ≤ Lmax ∧
      (∀ c ∈ H, ∃ b ∈ B1, c ∈ b) ∧ (∀ c ∈ T, ∃ b ∈ B2, c ∈ b)
  | [], s, I, t, h, _ => by
      have h' : s ++ (I ++ t) = [] := h.symm
      have : I = [] := (append_eq_nil_iff.mp (append_eq_nil_iff.mp h').2).1
      subst this
      exact ⟨[], [], [], [], [], rfl, rfl, by simp, by simp, by simp, by simp⟩
  | b :: B, s, I, t, h, hL => by
      rw [flatten_cons] at h
      have hL' : ∀ b' ∈ B, b'.length ≤ Lmax := fun b' hb' => hL b' (mem_cons_of_mem _ hb')
      have hb := hL b mem_cons_self
      rcases append_eq_append_iff.mp h with ⟨a', e1, e2⟩ | ⟨c', e1, e2⟩
      · obtain ⟨B1, M, B2, H, T, rfl, rfl, h1, h2, h3, h4⟩ := infix_flatten Lmax B a' I t e2 hL'
        exact ⟨b :: B1, M, B2, H, T, rfl, rfl, h1, h2, fun c hc => by
          obtain ⟨b', hb', hc'⟩ := h3 c hc
          exact ⟨b', mem_cons_of_mem _ hb', hc'⟩, h4⟩
      · rcases append_eq_append_iff.mp e2 with ⟨a'', f1, f2⟩ | ⟨c'', f1, f2⟩
        · refine ⟨[b], [], B, I, [], rfl, by simp, ?_, by simp,
            fun c hc => ⟨b, by simp, by rw [e1, f1]; simp [hc]⟩, by simp⟩
          rw [e1, f1] at hb
          simp only [length_append] at hb
          omega
        · obtain ⟨M, B2, T, rfl, rfl, h3, h4⟩ := prefix_flatten Lmax B c'' t f2 hL'
          refine ⟨[b], M, B2, c', T, rfl, by rw [f1]; simp, ?_, h3,
            fun c hc => ⟨b, by simp, by rw [e1]; exact mem_append_right _ hc⟩, h4⟩
          rw [e1] at hb
          simp only [length_append] at hb
          omega

variable {T N : Type}

theorem tokens_rules (G : Grammar T N) (I : List (Col N)) : ∀ L : Ivs,
    (∀ p ∈ L, RuleQ G ((I.drop p.1).take p.2)) →
    ∃ rs : List (N × List N), (∀ r ∈ rs, ∃ a, r ∈ G.rules a) ∧ tokens I L = rs.flatMap ruleWord
  | [], _ => ⟨[], by simp, rfl⟩
  | p :: L, h => by
      obtain ⟨a, r, hr, e⟩ := h p mem_cons_self
      obtain ⟨rs, h1, h2⟩ := tokens_rules G I L (fun q hq => h q (mem_cons_of_mem _ hq))
      refine ⟨r :: rs, ?_, ?_⟩
      · intro r' hr'
        rcases mem_cons.mp hr' with e' | e'
        · subst e'; exact ⟨a, hr⟩
        · exact h1 r' e'
      · show (I.drop p.1).take p.2 ++ tokens I L = ruleWord r ++ rs.flatMap ruleWord
        rw [e, h2]

theorem layout_cuts (G : Grammar T N) (tok : TokenNoThree G) (hred : RuleWordsReduced G)
    (cw : ∀ (F : List (Col N)) (S : Nat → Nat → Prop), Cover F S → Win F)
    (L : Nat) (hL : ∀ a i, (group G i a).length ≤ L)
    {H Tl : List (Col N)} {X1 : List (T × Nat)} {R : Nat → Nat → Prop}
    (g : Cover (H ++ X1.flatMap (grp G) ++ Tl) R)
    (pw : X1.Pairwise (fun a b => a.2 ≠ b.2))
    (priv : ∀ c ∈ H ++ Tl, ∀ ai ∈ X1, Foreign ai.2 c)
    (cuts : List Nat) (mem : ∀ c ∈ cuts, c ≤ (H ++ X1.flatMap (grp G) ++ Tl).length)
    (sp : cuts.Pairwise (fun a b => a + 2 ≤ b))
    (unc : ∀ c ∈ cuts, ∀ x y, R x y → (x < c ↔ y < c)) :
    2 * cuts.length ≤ (H.length + 2) + (Tl.length + 2) + 6 * (L + 1) := by
  obtain ⟨gs, hgs⟩ := groups_ok G hred L hL X1 H Tl R g pw priv
  have len : (H ++ X1.flatMap (grp G) ++ Tl).length =
      H.length + (X1.flatMap (grp G)).length + Tl.length := by
    simp only [length_append]
  have := layout_bound g hgs (by omega) (by
    intro Lv hq s F₁ F₂ F₃ t e n1 n2 n3 ⟨S1, c1⟩ ⟨S2, c2⟩ ⟨S3, c3⟩
    obtain ⟨rs, h1, h2⟩ := tokens_rules G _ Lv hq
    exact tok rs h1 s F₁ F₂ F₃ t (by rw [← h2]; exact e) n1 n2 n3
      (cw _ _ c1) (cw _ _ c2) (cw _ _ c3)) cuts mem sp unc
  omega

theorem flatten_map_grp (G : Grammar T N) (X : List (T × Nat)) :
    (X.map (grp G)).flatten = X.flatMap (grp G) := rfl

/-- The chain bound, from Corollary 3, reduced rule words and `Cover → Win`. -/
theorem chain_bound_core (G : Grammar T N) (tok : TokenNoThree G) (hred : RuleWordsReduced G)
    (cw : ∀ (F : List (Col N)) (S : Nat → Nat → Prop), Cover F S → Win F)
    (L : Nat) (hL : ∀ a i, (group G i a).length ≤ L) : ChainBound G (4 * L + 6) := by
  intro x ps hp hin
  obtain ⟨s, t, est⟩ := hin
  obtain ⟨R, g, hc, sp⟩ := chain_cover ps hp
  have eB : (push G.start :: x.zipIdx.map (grp G)).flatten = s ++ (ps.flatten ++ t) := by
    rw [← append_assoc, est]; rfl
  have hB : ∀ b ∈ push G.start :: x.zipIdx.map (grp G), b.length ≤ L + 2 := by
    intro b hb
    rcases mem_cons.mp hb with e | e
    · subst e; show 2 ≤ L + 2; omega
    · obtain ⟨ai, _, rfl⟩ := mem_map.mp e
      have := hL ai.1 ai.2
      show (group G ai.2 ai.1).length ≤ L + 2
      omega
  obtain ⟨B1, M, B2, H, Tl, eBB, eIH, hH, hT, mH, mT⟩ :=
    infix_flatten (L + 2) _ s ps.flatten t eB hB
  have conv : ∃ H' X0 X1 X2, x.zipIdx = X0 ++ X1 ++ X2 ∧
      ps.flatten = H' ++ X1.flatMap (grp G) ++ Tl ∧ H'.length ≤ L + 2 ∧
      (∀ c ∈ H', IsNt c ∨ ∃ ai ∈ X0, c ∈ grp G ai) ∧
      (∀ c ∈ Tl, IsNt c ∨ ∃ ai ∈ X2, c ∈ grp G ai) := by
    cases B1 with
    | nil =>
      have hH0 : H = [] := by
        cases H with
        | nil => rfl
        | cons c H'' => obtain ⟨b, hb, _⟩ := mH c mem_cons_self; cases hb
      subst hH0
      cases M with
      | nil =>
        have eB2 : B2 = push G.start :: x.zipIdx.map (grp G) := by simpa using eBB.symm
        refine ⟨[], [], [], x.zipIdx, by simp, by simpa using eIH, by simp, by simp, ?_⟩
        intro c hc
        obtain ⟨b, hb, hcb⟩ := mT c hc
        rw [eB2] at hb
        rcases mem_cons.mp hb with e | e
        · left; rw [e] at hcb; exact isNt_push hcb
        · right; obtain ⟨ai, hai, rfl⟩ := mem_map.mp e; exact ⟨ai, hai, hcb⟩
      | cons m0 M1 =>
        have e' : push G.start :: x.zipIdx.map (grp G) = m0 :: (M1 ++ B2) := by simpa using eBB
        obtain ⟨e0, e''⟩ := cons.inj e'
        subst e0
        obtain ⟨X1, X2, eX, rfl, rfl⟩ := map_eq_append_iff.mp e''
        refine ⟨push G.start, [], X1, X2, by simpa using eX, ?_, ?_, ?_, ?_⟩
        · rw [eIH]; simp [flatten_map_grp]
        · show 2 ≤ L + 2; omega
        · intro c hc; exact .inl (isNt_push hc)
        · intro c hc
          obtain ⟨b, hb, hcb⟩ := mT c hc
          obtain ⟨ai, hai, rfl⟩ := mem_map.mp hb
          exact .inr ⟨ai, hai, hcb⟩
    | cons b1 B1' =>
      have e' : push G.start :: x.zipIdx.map (grp G) = b1 :: (B1' ++ M ++ B2) := by
        simpa using eBB
      obtain ⟨e0, e''⟩ := cons.inj e'
      subst e0
      obtain ⟨X01, X2, eX, e3, rfl⟩ := map_eq_append_iff.mp e''
      obtain ⟨X0, X1, eX', rfl, rfl⟩ := map_eq_append_iff.mp e3
      refine ⟨H, X0, X1, X2, by rw [eX, eX'], ?_, hH, ?_, ?_⟩
      · rw [eIH, flatten_map_grp]
      · intro c hc
        obtain ⟨b, hb, hcb⟩ := mH c hc
        rcases mem_cons.mp hb with e | e
        · left; rw [e] at hcb; exact isNt_push hcb
        · right; obtain ⟨ai, hai, rfl⟩ := mem_map.mp e; exact ⟨ai, hai, hcb⟩
      · intro c hc
        obtain ⟨b, hb, hcb⟩ := mT c hc
        obtain ⟨ai, hai, rfl⟩ := mem_map.mp hb
        exact .inr ⟨ai, hai, hcb⟩
  obtain ⟨H', X0, X1, X2, eX, eI, hH', mH', mT'⟩ := conv
  have pz := (zipIdx_props x 0).2
  rw [eX] at pz
  obtain ⟨p01, _, c012⟩ := pairwise_append.mp pz
  obtain ⟨_, p1, c01⟩ := pairwise_append.mp p01
  have priv : ∀ c ∈ H' ++ Tl, ∀ ai ∈ X1, Foreign ai.2 c := by
    intro c hc ai hai
    rcases mem_append.mp hc with h | h
    · rcases mH' c h with h' | ⟨ai', hai', hc'⟩
      · exact foreign_of_isNt h' _
      · exact foreign_of_group hc' (Ne.symm (c01 ai' hai' ai hai))
    · rcases mT' c h with h' | ⟨ai', hai', hc'⟩
      · exact foreign_of_isNt h' _
      · exact foreign_of_group hc' (c012 ai (mem_append_right _ hai) ai' hai')
  have main : Cover ps.flatten R →
      (∀ c ∈ cutsOf ps, c ≤ ps.flatten.length ∧ ∀ x y, R x y → (x < c ↔ y < c)) →
      2 * (cutsOf ps).length ≤ (H'.length + 2) + (Tl.length + 2) + 6 * (L + 1) := by
    rw [eI]
    intro g' hc'
    exact layout_cuts G tok hred cw L hL g' p1 priv (cutsOf ps) (fun c h => (hc' c h).1) sp
      (fun c h => (hc' c h).2)
  have := main g hc
  rw [cutsOf_length] at this
  omega

end SameGame.Chain

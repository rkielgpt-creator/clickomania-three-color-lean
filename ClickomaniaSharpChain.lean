module
public import Chain.Final
public import Mathlib.Tactic
@[expose] public section

namespace SameGame.Chain
open List
variable {T N : Type}

/-- The paper's improved 4L+4 cut count when the initial push fits the group size. -/
theorem chain_bound_core_sharp (G : Grammar T N) (tok : TokenNoThree G) (hred : RuleWordsReduced G)
    (cw : ∀ (F : List (Col N)) (S : Nat → Nat → Prop), Cover F S → Win F)
    (L : Nat) (hL2 : 2 ≤ L) (hL : ∀ a i, (group G i a).length ≤ L) : ChainBound G (4 * L + 4) := by
  intro x ps hp hin
  obtain ⟨s, t, est⟩ := hin
  obtain ⟨R, g, hc, sp⟩ := chain_cover ps hp
  have eB : (push G.start :: x.zipIdx.map (grp G)).flatten = s ++ (ps.flatten ++ t) := by
    rw [← append_assoc, est]; rfl
  have hB : ∀ b ∈ push G.start :: x.zipIdx.map (grp G), b.length ≤ L := by
    intro b hb
    rcases mem_cons.mp hb with e | e
    · subst e; show 2 ≤ L; omega
    · obtain ⟨ai, _, rfl⟩ := mem_map.mp e
      have := hL ai.1 ai.2
      show (group G ai.2 ai.1).length ≤ L
      omega
  obtain ⟨B1, M, B2, H, Tl, eBB, eIH, hH, hT, mH, mT⟩ :=
    infix_flatten (L) _ s ps.flatten t eB hB
  have conv : ∃ H' X0 X1 X2, x.zipIdx = X0 ++ X1 ++ X2 ∧
      ps.flatten = H' ++ X1.flatMap (grp G) ++ Tl ∧ H'.length ≤ L ∧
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
        · show 2 ≤ L; omega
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

theorem chain_bound_sharp_of_two {G : Grammar T N} (hNF : G.NormalForm) (L : Nat)
    (hL2 : 2 ≤ L) (hL : ∀ a i, (group G i a).length ≤ L) :
    ChainBound G (4 * L + 4) :=
  chain_bound_core_sharp G (tokenNoThree hNF) (ruleWordsReduced hNF)
    (fun _ _ c => c.win) L hL2 hL


theorem small_group_no_rules (G : Grammar T N) (L : Nat) (hsmall : L < 2)
    (hL : ∀ a i, (group G i a).length ≤ L) : ∀ a, G.rules a = [] := by
  intro a
  cases hr : G.rules a with
  | nil => rfl
  | cons r rs =>
    have h := hL a 0
    simp [group, hr, gadget, List.zipIdx_cons, List.flatMap_cons] at h
    omega

theorem word_nodup_of_no_rules (G : Grammar T N) (h : ∀ a, G.rules a = []) (x : List T) :
    (word G x).Nodup := by
  have hg : ∀ i a, group G i a = [Col.e i] := by intro i a; simp [group,h a]
  have he : x.zipIdx.flatMap (fun ai => group G ai.2 ai.1) =
      x.zipIdx.map (fun ai => Col.e ai.2) := by
    induction x.zipIdx with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,List.map_cons,hg,ih]
      rfl
  rw [word,he,push]
  have hn : (x.zipIdx.map fun ai => (Col.e ai.2 : Col N)).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact (zipIdx_props x 0).2.imp (fun hne he => hne (Col.e.inj he))
  change (Col.nt G.start false :: Col.nt G.start true :: x.zipIdx.map (fun ai => Col.e ai.2)).Nodup
  simpa [List.nodup_cons,List.mem_map,hn]

theorem chain_bound_sharp {G : Grammar T N} (hNF : G.NormalForm) (L : Nat)
    (hL : ∀ a i, (group G i a).length ≤ L) : ChainBound G (4 * L + 4) := by
  by_cases ht : 2 ≤ L
  · exact chain_bound_sharp_of_two hNF L ht hL
  · have hr := small_group_no_rules G L (by omega) hL
    intro x ps hp hin
    cases ps with
    | nil => simp
    | cons p ps =>
      have hn := word_nodup_of_no_rules G hr x
      have hp' := hp p (by simp)
      have hne : p ≠ [] := by intro h; simp [h] at hp'
      obtain ⟨u,a,v,hp''⟩ := Win.adjacent hp'.2 hne
      obtain ⟨s,t,hw⟩ := hin
      exfalso
      rw [← hw] at hn
      simp [List.flatten_cons,hp'',List.nodup_append'] at hn

#print axioms chain_bound_sharp_of_two
#print axioms chain_bound_sharp
end SameGame.Chain

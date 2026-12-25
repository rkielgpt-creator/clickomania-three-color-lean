module

public import Chain.Groups
public import Chain.Switch5


@[expose] public section

/-!
# Chain bound, part 13: the concrete word has the layout

19 December 2026. Mathlib-free.

`row_ok`   : a row of gadgets inside a word: offsets, decomposition, places of `e i`.
`group_ok` : a full group inside a covered word satisfies `GroupOK`.
`groups_ok`: a row of full groups satisfies `GroupsOK`.
-/
namespace SameGame.Chain
open List

variable {α : Type}

theorem adj_split : ∀ (l : List α) (t : Nat), t + 1 < l.length → l[t]? = l[t+1]? →
    ∃ u v c, l = u ++ c :: c :: v
  | [], t, h, _ => by have : t + 1 < 0 := h; omega
  | [a], t, h, _ => by have : t + 1 < 1 := h; omega
  | a :: b :: l, 0, _, e => by
      have e' : a = b := by simpa using e
      exact ⟨[], l, a, by rw [e']; rfl⟩
  | a :: b :: l, t+1, h, e => by
      obtain ⟨u, v, c, e'⟩ := adj_split (b :: l) t (by simpa using h) (by simpa using e)
      exact ⟨a :: u, v, c, by rw [e']; rfl⟩

theorem drop_take_mid (a y b : List α) : ((a ++ y ++ b).drop a.length).take y.length = y := by
  simp

theorem seg_get {I y : List α} {k : Nat} (h : (I.drop k).take y.length = y) {t : Nat}
    (ht : t < y.length) : I[k + t]? = y[t]? := by
  have : ((I.drop k).take y.length)[t]? = y[t]? := by rw [h]
  rw [getElem?_take_of_lt ht, getElem?_drop] at this
  exact this

variable {T N : Type}

def IsNt (c : Col N) : Prop := ∃ X b, c = Col.nt X b

/-- `c` is none of the private colours of position `i`. -/
def Foreign (i : Nat) (c : Col N) : Prop := c ≠ Col.e i ∧ ∀ j, c ≠ Col.p i j ∧ c ≠ Col.q i j

theorem isNt_push {X : N} {c : Col N} (h : c ∈ push X) : IsNt c := by
  simp only [push, mem_cons, not_mem_nil, or_false] at h
  rcases h with e | e <;> exact ⟨_, _, e⟩

theorem isNt_ruleWord {r : N × List N} {c : Col N} (h : c ∈ ruleWord r) : IsNt c := by
  rcases mem_append.mp h with h | h
  · simp only [pop, mem_cons, not_mem_nil, or_false] at h
    rcases h with e | e <;> exact ⟨_, _, e⟩
  · obtain ⟨X, _, hX⟩ := mem_flatMap.mp h
    exact isNt_push hX

theorem length_ruleWord (r : N × List N) : 2 ≤ (ruleWord r).length := by
  have : (pop r.1).length = 2 := rfl
  rw [ruleWord, length_append]; omega

theorem foreign_of_isNt {c : Col N} (h : IsNt c) (i : Nat) : Foreign i c := by
  obtain ⟨X, b, rfl⟩ := h
  exact ⟨(by intro h; cases h), fun j => ⟨(by intro h; cases h), (by intro h; cases h)⟩⟩

theorem mem_dbl' {y : List α} {c : α} : c ∈ (y.flatMap fun c => [c, c]) ↔ c ∈ y := by
  constructor
  · intro h; obtain ⟨d, hd, hc⟩ := mem_flatMap.mp h; simp at hc; rw [hc]; exact hd
  · intro h; exact mem_flatMap.mpr ⟨c, h, by simp⟩

theorem mem_gadget {i j : Nat} {y : List (Col N)} {c : Col N} (h : c ∈ gadget i j y) :
    c = Col.q i j ∨ c = Col.p i j ∨ c = Col.e i ∨ c ∈ y := by
  by_cases h1 : c = Col.q i j
  · exact .inl h1
  by_cases h2 : c = Col.p i j
  · exact .inr (.inl h2)
  by_cases h3 : c = Col.e i
  · exact .inr (.inr (.inl h3))
  refine .inr (.inr (.inr ?_))
  simpa [gadget_nf, h1, h2, h3, mem_dbl'] using h

theorem gad_priv {c : Col N} {i j j' : Nat} {r : N × List N}
    (h : c ∈ gadget i j (ruleWord r)) (ne : j ≠ j') : c ≠ Col.p i j' ∧ c ≠ Col.q i j' := by
  rcases mem_gadget h with rfl | rfl | rfl | hy
  · exact ⟨(by intro e; cases e), fun e => ne (Col.q.inj e).2⟩
  · exact ⟨fun e => ne (Col.p.inj e).2, (by intro e; cases e)⟩
  · exact ⟨(by intro e; cases e), (by intro e; cases e)⟩
  · exact ((foreign_of_isNt (isNt_ruleWord hy) i).2 j')

theorem mem_group {G : Grammar T N} {i : Nat} {a : T} {c : Col N} (h : c ∈ group G i a) :
    c = Col.e i ∨ ∃ r ∈ (G.rules a).zipIdx, c ∈ gadget i r.2 (ruleWord r.1) := by
  unfold group at h
  rcases mem_append.mp h with h | h
  · obtain ⟨r, hr, hc⟩ := mem_flatMap.mp h; exact .inr ⟨r, hr, hc⟩
  · left; simpa using h

theorem foreign_of_group {G : Grammar T N} {c : Col N} {i i' : Nat} {a : T}
    (h : c ∈ group G i' a) (ne : i ≠ i') : Foreign i c := by
  rcases mem_group h with rfl | ⟨r, _, hc⟩
  · exact ⟨fun e => ne (Col.e.inj e).symm, fun j => ⟨(by intro e; cases e), (by intro e; cases e)⟩⟩
  · rcases mem_gadget hc with rfl | rfl | rfl | hy
    · exact ⟨(by intro e; cases e), fun j => ⟨(by intro e; cases e), fun e => ne (Col.q.inj e).1.symm⟩⟩
    · exact ⟨(by intro e; cases e), fun j => ⟨fun e => ne (Col.p.inj e).1.symm, (by intro e; cases e)⟩⟩
    · exact ⟨fun e => ne (Col.e.inj e).symm, fun j => ⟨(by intro e; cases e), (by intro e; cases e)⟩⟩
    · exact foreign_of_isNt (isNt_ruleWord hy) i

theorem zipIdx_props : ∀ (l : List α) (k : Nat),
    (∀ r ∈ l.zipIdx k, r.1 ∈ l ∧ k ≤ r.2) ∧ (l.zipIdx k).Pairwise (fun a b => a.2 ≠ b.2)
  | [], k => by simp
  | a :: l, k => by
      rw [zipIdx_cons]
      obtain ⟨h1, h2⟩ := zipIdx_props l (k + 1)
      refine ⟨?_, pairwise_cons.mpr ⟨fun b hb => ?_, h2⟩⟩
      · intro r hr
        rcases mem_cons.mp hr with e | e
        · subst e; exact ⟨mem_cons_self, Nat.le_refl _⟩
        · have := h1 r e; exact ⟨mem_cons_of_mem _ this.1, by omega⟩
      · have := (h1 b hb).2
        show k ≠ b.2
        omega

/-! ### A row of gadgets -/

/-- Offsets and rule-word lengths of the gadgets of a row that starts at `st`. -/
def gls : Nat → List ((N × List N) × Nat) → List (Nat × Nat)
  | _, [] => []
  | st, r :: rs => (st, (ruleWord r.1).length) :: gls (st + 4 * (ruleWord r.1).length + 14) rs

def row (i : Nat) (rjs : List ((N × List N) × Nat)) : List (Col N) :=
  rjs.flatMap fun rj => gadget i rj.2 (ruleWord rj.1)

theorem row_cons (i : Nat) (r : (N × List N) × Nat) (rs : List ((N × List N) × Nat)) :
    row i (r :: rs) = gadget i r.2 (ruleWord r.1) ++ row i rs := by
  simp [row]

theorem gadget_seg (u v y : List (Col N)) (i j : Nat) :
    ((u ++ gadget i j y ++ v).drop (u.length + 2)).take y.length = y := by
  have e : u ++ gadget i j y ++ v = (u ++ [Col.q i j, Col.q i j]) ++ y ++
      (([Col.e i, Col.p i j, Col.p i j, Col.e i] ++
      (y.reverse ++ ([Col.q i j, Col.p i j, Col.p i j, Col.q i j, Col.q i j] ++
        ((y.flatMap fun c => [c, c]) ++ [Col.e i, Col.e i, Col.p i j])))) ++ v) := by
    rw [gadget_nf]; simp
  rw [e]
  have := drop_take_mid (u ++ [Col.q i j, Col.q i j]) y
    (([Col.e i, Col.p i j, Col.p i j, Col.e i] ++
      (y.reverse ++ ([Col.q i j, Col.p i j, Col.p i j, Col.q i j, Col.q i j] ++
        ((y.flatMap fun c => [c, c]) ++ [Col.e i, Col.e i, Col.p i j])))) ++ v)
  have hl : (u ++ [Col.q i j, Col.q i j]).length = u.length + 2 := by simp
  rw [hl] at this
  exact this

theorem row_ok (i : Nat) : ∀ (rjs : List ((N × List N) × Nat)) (pre post : List (Col N)),
    rjs.Pairwise (fun a b => a.2 ≠ b.2) →
    (∀ c ∈ pre ++ post, ∀ r ∈ rjs, c ≠ Col.p i r.2 ∧ c ≠ Col.q i r.2) →
    GChain pre.length (gls pre.length rjs) (pre.length + (row i rjs).length) ∧
    (∀ p ∈ gls pre.length rjs, ∃ r ∈ rjs, ∃ u v,
      pre ++ row i rjs ++ post = u ++ gadget i r.2 (ruleWord r.1) ++ v ∧
      u.length = p.1 ∧ (ruleWord r.1).length = p.2 ∧
      ∀ c ∈ u ++ v, c ≠ Col.p i r.2 ∧ c ≠ Col.q i r.2) ∧
    (∀ z, pre.length ≤ z → z < pre.length + (row i rjs).length →
      (pre ++ row i rjs ++ post)[z]? = some (Col.e i) →
      ∃ p ∈ gls pre.length rjs, z = p.1 + p.2 + 2 ∨ z = p.1 + p.2 + 5 ∨
        z = p.1 + 4 * p.2 + 11 ∨ z = p.1 + 4 * p.2 + 12) := by
  intro rjs
  induction rjs with
  | nil =>
    intro pre post _ _
    refine ⟨?_, ?_, ?_⟩
    · show pre.length = pre.length + (row i []).length
      simp [row]
    · intro p hp; cases hp
    · intro z h1 h2
      have : (row i ([] : List ((N × List N) × Nat))).length = 0 := by simp [row]
      omega
  | cons r rs ih =>
    intro pre post pw priv
    have pw' := pairwise_cons.mp pw
    have eI : pre ++ row i (r :: rs) ++ post =
        (pre ++ gadget i r.2 (ruleWord r.1)) ++ row i rs ++ post := by
      rw [row_cons]; simp
    have priv' : ∀ c ∈ (pre ++ gadget i r.2 (ruleWord r.1)) ++ post, ∀ r' ∈ rs,
        c ≠ Col.p i r'.2 ∧ c ≠ Col.q i r'.2 := by
      intro c hc r' hr'
      rcases mem_append.mp hc with hc | hc
      · rcases mem_append.mp hc with hc | hc
        · exact priv c (mem_append_left _ hc) r' (mem_cons_of_mem _ hr')
        · exact gad_priv hc (pw'.1 r' hr')
      · exact priv c (mem_append_right _ hc) r' (mem_cons_of_mem _ hr')
    obtain ⟨c1, c2, c3⟩ := ih (pre ++ gadget i r.2 (ruleWord r.1)) post pw'.2 priv'
    have len : (pre ++ gadget i r.2 (ruleWord r.1)).length =
        pre.length + 4 * (ruleWord r.1).length + 14 := by
      rw [length_append, length_gadget]; omega
    have lrow : (row i (r :: rs)).length =
        4 * (ruleWord r.1).length + 14 + (row i rs).length := by
      rw [row_cons, length_append, length_gadget]
    rw [len] at c1 c2 c3
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨rfl, ?_⟩
      have : pre.length + (row i (r :: rs)).length =
          pre.length + 4 * (ruleWord r.1).length + 14 + (row i rs).length := by omega
      rw [this]; exact c1
    · intro p hp
      have hp : p ∈ (pre.length, (ruleWord r.1).length) ::
          gls (pre.length + 4 * (ruleWord r.1).length + 14) rs := hp
      rcases mem_cons.mp hp with e | hp'
      · subst e
        refine ⟨r, mem_cons_self, pre, row i rs ++ post, by rw [row_cons]; simp, rfl, rfl, ?_⟩
        intro c hc
        rcases mem_append.mp hc with hc | hc
        · exact priv c (mem_append_left _ hc) r mem_cons_self
        · rcases mem_append.mp hc with hc | hc
          · obtain ⟨r', hr', hc'⟩ := mem_flatMap.mp hc
            exact gad_priv hc' (Ne.symm (pw'.1 r' hr'))
          · exact priv c (mem_append_right _ hc) r mem_cons_self
      · obtain ⟨r0, hr0, u, v, e, h1, h2, h3⟩ := c2 p hp'
        exact ⟨r0, mem_cons_of_mem _ hr0, u, v, by rw [eI]; exact e, h1, h2, h3⟩
    · intro z z1 z2 hz
      by_cases hzz : z < pre.length + 4 * (ruleWord r.1).length + 14
      · have e2 : pre ++ row i (r :: rs) ++ post =
            pre ++ gadget i r.2 (ruleWord r.1) ++ (row i rs ++ post) := by
          rw [row_cons]; simp
        rw [e2, occ_append, occ_append] at hz
        rcases hz with (hz | ⟨_, hz⟩) | ⟨hz, _⟩
        · have := occ_lt hz; omega
        · have ne : Col.e i ∉ ruleWord r.1 := by
            intro h; obtain ⟨X, b, e⟩ := isNt_ruleWord h; cases e
          rw [gadget_occ_e ne] at hz
          exact ⟨(pre.length, (ruleWord r.1).length), mem_cons_self, by simp only; omega⟩
        · rw [len] at hz; omega
      · obtain ⟨p, hp, h⟩ := c3 z (by omega) (by omega) (by rw [← eI]; exact hz)
        exact ⟨p, mem_cons_of_mem _ hp, h⟩

/-! ### One full group -/

/-- "is a rule word of `G`". -/
def RuleQ (G : Grammar T N) (y : List (Col N)) : Prop := ∃ a r, r ∈ G.rules a ∧ y = ruleWord r

theorem group_eq (G : Grammar T N) (i : Nat) (a : T) :
    group G i a = row i (G.rules a).zipIdx ++ [Col.e i] := rfl

theorem group_ok (G : Grammar T N) (hred : RuleWordsReduced G) {i : Nat} {a : T}
    {pre post : List (Col N)} {R : Nat → Nat → Prop}
    (g : Cover (pre ++ group G i a ++ post) R) (priv : ∀ c ∈ pre ++ post, Foreign i c) :
    GroupOK (pre ++ group G i a ++ post) R (Col.e i) pre.length
      (gls pre.length (G.rules a).zipIdx) (pre.length + (group G i a).length - 1) ∧
    ∀ p ∈ gls pre.length (G.rules a).zipIdx,
      RuleQ G (((pre ++ group G i a ++ post).drop (p.1 + 2)).take p.2) := by
  have zp := zipIdx_props (G.rules a) 0
  have eI : pre ++ group G i a ++ post =
      pre ++ row i (G.rules a).zipIdx ++ ([Col.e i] ++ post) := by
    rw [group_eq]; simp
  have hf : pre.length + (group G i a).length - 1 =
      pre.length + (row i (G.rules a).zipIdx).length := by
    rw [group_eq, length_append]; simp only [length_cons, length_nil]; omega
  have privR : ∀ c ∈ pre ++ ([Col.e i] ++ post), ∀ r ∈ (G.rules a).zipIdx,
      c ≠ Col.p i r.2 ∧ c ≠ Col.q i r.2 := by
    intro c hc r _
    rcases mem_append.mp hc with h | h
    · exact (priv c (mem_append_left _ h)).2 r.2
    · rcases mem_append.mp h with h | h
      · have : c = Col.e i := by simpa using h
        subst this
        exact ⟨(by intro e; cases e), (by intro e; cases e)⟩
      · exact (priv c (mem_append_right _ h)).2 r.2
  obtain ⟨c1, c2, c3⟩ := row_ok i (G.rules a).zipIdx pre ([Col.e i] ++ post) zp.2 privR
  rw [eI] at g
  rw [eI, hf]
  have segp : ∀ p ∈ gls pre.length (G.rules a).zipIdx, ∃ r ∈ (G.rules a).zipIdx,
      (ruleWord r.1).length = p.2 ∧
      ((pre ++ row i (G.rules a).zipIdx ++ ([Col.e i] ++ post)).drop (p.1 + 2)).take
        (ruleWord r.1).length = ruleWord r.1 := by
    intro p hp
    obtain ⟨r, hr, u, v, e, h1, h2, _⟩ := c2 p hp
    refine ⟨r, hr, h2, ?_⟩
    rw [e, ← h1]
    exact gadget_seg u v (ruleWord r.1) i r.2
  have ePre : Col.e i ∉ pre := fun h => (priv _ (mem_append_left _ h)).1 rfl
  have ePost : Col.e i ∉ post := fun h => (priv _ (mem_append_right _ h)).1 rfl
  refine ⟨⟨c1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [length_append, length_cons, length_nil]; omega
  · intro p hp
    obtain ⟨r, hr, u, v, e, h1, h2, h3⟩ := c2 p hp
    have := switchInfix N u v (ruleWord r.1) i r.2 R (by rw [← e]; exact g) (by
      intro c hc
      rcases mem_append.mp hc with h | h
      · exact h3 c h
      · exact (foreign_of_isNt (isNt_ruleWord h) i).2 r.2)
    rw [h1, h2] at this
    exact this
  · intro p hp
    obtain ⟨r, _, h2, _⟩ := segp p hp
    have := length_ruleWord r.1
    omega
  · intro p hp z z1 z2 heq
    obtain ⟨r, hr, h2, seg⟩ := segp p hp
    have a1 := seg_get seg (t := z - (p.1 + 2)) (by omega)
    have a2 := seg_get seg (t := z - (p.1 + 2) + 1) (by omega)
    rw [show p.1 + 2 + (z - (p.1 + 2)) = z by omega] at a1
    rw [show p.1 + 2 + (z - (p.1 + 2) + 1) = z + 1 by omega] at a2
    obtain ⟨u', v', c, e'⟩ := adj_split (ruleWord r.1) (z - (p.1 + 2)) (by omega)
      (by rw [← a1, ← a2]; exact heq)
    exact hred a r.1 (zp.1 r hr).1 u' v' c e'
  · rw [getElem?_append_right (by simp)]
    simp
  · intro p hp
    obtain ⟨r, hr, u, v, e, h1, h2, h3⟩ := c2 p hp
    have ne : Col.e i ∉ ruleWord r.1 := by
      intro h; obtain ⟨X, b, e⟩ := isNt_ruleWord h; cases e
    rw [e, occ_append, occ_append]
    refine .inl (.inr ⟨by omega, ?_⟩)
    rw [gadget_occ_e ne]
    left; omega
  · intro z hz
    rw [occ_append] at hz
    rcases hz with hz | ⟨h1, hz⟩
    · rw [occ_append] at hz
      rcases hz with hz | ⟨h1, hz⟩
      · exact absurd (mem_of_getElem? hz) ePre
      · have := occ_lt hz
        obtain ⟨p, hp, h⟩ := c3 z h1 (by omega) (by
          rw [occ_append]; exact .inl (by rw [occ_append]; exact .inr ⟨h1, hz⟩))
        exact .inr ⟨p, hp, h⟩
    · rw [occ_append] at hz
      rcases hz with hz | ⟨h2, hz⟩
      · have := occ_lt hz
        simp only [length_append, length_cons, length_nil] at this h1
        left; omega
      · exact absurd (mem_of_getElem? hz) ePost
  · intro p hp
    obtain ⟨r, hr, h2, seg⟩ := segp p hp
    exact ⟨a, r.1, (zp.1 r hr).1, by rw [← h2]; exact seg⟩

/-! ### A row of full groups -/

def grp (G : Grammar T N) (ai : T × Nat) : List (Col N) := group G ai.2 ai.1

theorem group_pos (G : Grammar T N) (i : Nat) (a : T) : 1 ≤ (group G i a).length := by
  rw [group_eq, length_append]; simp

theorem groups_ok (G : Grammar T N) (hred : RuleWordsReduced G) (Λg : Nat)
    (hΛ : ∀ a i, (group G i a).length ≤ Λg) :
    ∀ (M : List (T × Nat)) (pre post : List (Col N)) (R : Nat → Nat → Prop),
      Cover (pre ++ M.flatMap (grp G) ++ post) R →
      M.Pairwise (fun a b => a.2 ≠ b.2) →
      (∀ c ∈ pre ++ post, ∀ ai ∈ M, Foreign ai.2 c) →
      ∃ gs, GroupsOK (pre ++ M.flatMap (grp G) ++ post) R (RuleQ G) Λg pre.length gs
        (pre.length + (M.flatMap (grp G)).length) := by
  intro M
  induction M with
  | nil =>
    intro pre post R _ _ _
    exact ⟨[], by show pre.length = pre.length + _; simp⟩
  | cons ai M ih =>
    intro pre post R g pw priv
    obtain ⟨a, i⟩ := ai
    have pw' := pairwise_cons.mp pw
    have eI : pre ++ ((a, i) :: M).flatMap (grp G) ++ post =
        pre ++ group G i a ++ (M.flatMap (grp G) ++ post) := by simp [grp]
    have eI2 : pre ++ group G i a ++ (M.flatMap (grp G) ++ post) =
        (pre ++ group G i a) ++ M.flatMap (grp G) ++ post := by simp
    rw [eI] at g
    have priv1 : ∀ c ∈ pre ++ (M.flatMap (grp G) ++ post), Foreign i c := by
      intro c hc
      rcases mem_append.mp hc with h | h
      · exact priv c (mem_append_left _ h) (a, i) mem_cons_self
      · rcases mem_append.mp h with h | h
        · obtain ⟨ai', hai', hc'⟩ := mem_flatMap.mp h
          exact foreign_of_group hc' (pw'.1 ai' hai')
        · exact priv c (mem_append_right _ h) (a, i) mem_cons_self
    obtain ⟨ok, hq⟩ := group_ok G hred g priv1
    have priv2 : ∀ c ∈ (pre ++ group G i a) ++ post, ∀ ai' ∈ M, Foreign ai'.2 c := by
      intro c hc ai' hai'
      rcases mem_append.mp hc with h | h
      · rcases mem_append.mp h with h | h
        · exact priv c (mem_append_left _ h) ai' (mem_cons_of_mem _ hai')
        · exact foreign_of_group h (Ne.symm (pw'.1 ai' hai'))
      · exact priv c (mem_append_right _ h) ai' (mem_cons_of_mem _ hai')
    obtain ⟨gs, hgs⟩ := ih (pre ++ group G i a) post R (by rw [← eI2]; exact g) pw'.2 priv2
    refine ⟨(gls pre.length (G.rules a).zipIdx, pre.length + (group G i a).length - 1, Col.e i) :: gs, ?_⟩
    rw [eI]
    refine ⟨ok, hq, ?_, ?_⟩
    · have := hΛ a i; have := group_pos G i a; omega
    · have gp := group_pos G i a
      have e1 : pre.length + (group G i a).length - 1 + 1 = (pre ++ group G i a).length := by
        rw [length_append]; omega
      have e2 : pre.length + (((a, i) :: M).flatMap (grp G)).length =
          (pre ++ group G i a).length + (M.flatMap (grp G)).length := by
        simp [grp]; omega
      rw [e1, e2, eI2]
      exact hgs

end SameGame.Chain

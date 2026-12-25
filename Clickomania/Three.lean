module

public import SameGame.Ternary
public import Mathlib.Data.List.Basic
public import Chain.Basic
public import Clickomania.Reduction
public import Clickomania.Relabel


@[expose] public section

/-!
# Three colours

Composition of the many-colour reduction with Lemma 11 of
R. Kielhorn, *Non-D-finiteness of the winning-word series for one-dimensional Same Game*
(Zenodo 10.5281/zenodo.25265688), here `SameGame.reflection` and `SameGame.Code.lift_power`.

* `ternary_of_bound`, `ternary_any` : every word over any finite alphabet has a ternary
  image that wins exactly when it wins (length factor `Code.ell a K`, with `K = |w|/2` always
  admissible).
* `three_colour_of_bound`, `three_colour`, `three_colour_chain` : for a grammar in the normal
  form, `ternary G x K` is a word over three letters that wins exactly when `G` generates `x`.
-/
namespace Clickomania
open List SameGame SameGame.Chain

/-! ### Lemma 11 for a single word -/

/-- Lemma 11 at exponent one, with any admissible chain bound `K`. -/
theorem ternary_of_bound {a K : ℕ} (w : List (Fin a)) (b : BoundedPieces w K) :
    Win (w.flatMap (Code.word K)) ↔ Win w := by
  refine ⟨reflection w b, fun h => ?_⟩
  have := Code.lift_power K w 1 (by simpa [power] using h)
  simpa [power] using this

/-- Every word satisfies the chain bound with `K = |w| / 2`. -/
theorem bounded_half {α : Type} (w : List α) : BoundedPieces w (w.length / 2) :=
  fun ps hp sub => pieces_le_length w ps hp sub

/-- **Any number of colours reduces to three.** -/
theorem ternary_any {a : ℕ} (w : List (Fin a)) :
    Win (w.flatMap (Code.word (w.length / 2))) ↔ Win w :=
  ternary_of_bound w (bounded_half w)

/-! ### Transport of the chain bound along a renaming -/

theorem split_map {α β : Type} (f : α → β) :
    ∀ (ps : List (List β)) (m : List α), m.map f = ps.flatten →
      ∃ ps' : List (List α), ps'.flatten = m ∧ ps'.map (List.map f) = ps := by
  intro ps
  induction ps with
  | nil => intro m h; exact ⟨[], by simpa using h.symm, rfl⟩
  | cons z ps ih =>
    intro m h
    rw [flatten_cons, map_eq_append_iff] at h
    obtain ⟨m₁, m₂, rfl, h₁, h₂⟩ := h
    obtain ⟨ps', e₁, e₂⟩ := ih m₂ h₂
    exact ⟨m₁ :: ps', by simp [e₁], by simp [h₁, e₂]⟩

theorem bounded_map {α β : Type} {f : α → β} {w : List α} {K : ℕ}
    (hf : ∀ c ∈ w, ∀ d ∈ w, f c = f d → c = d) (b : BoundedPieces w K) :
    BoundedPieces (w.map f) K := by
  intro ps hp sub
  obtain ⟨s, t, e⟩ := sub
  rw [eq_comm, map_eq_append_iff] at e
  obtain ⟨w₁, w₂, rfl, e₁, -⟩ := e
  rw [map_eq_append_iff] at e₁
  obtain ⟨w₀, m, rfl, -, hm⟩ := e₁
  obtain ⟨ps', e₁, e₂⟩ := split_map f ps m hm
  subst e₁ e₂
  have hsub : ps'.flatten <:+: w₀ ++ ps'.flatten ++ w₂ := ⟨w₀, w₂, rfl⟩
  have := b ps' (fun z hz => by
    have hz' := hp (z.map f) (mem_map.mpr ⟨z, hz, rfl⟩)
    have hzw : ∀ c ∈ z, c ∈ w₀ ++ ps'.flatten ++ w₂ := fun c hc =>
      hsub.subset (mem_flatten.mpr ⟨z, hz, hc⟩)
    exact ⟨by simpa using hz'.1,
      (win_map_iff (fun c hc d hd h => hf c (hzw c hc) d (hzw d hd) h)).mp hz'.2⟩) hsub
  simpa using this

/-! ### The three-colour word -/

variable {T N : Type} [DecidableEq N]

/-- Number the colours of a word by first occurrence. -/
def colIdx (w : List (Col N)) (c : Col N) : Fin (w.length + 1) :=
  ⟨min (w.idxOf c) w.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem colIdx_inj (w : List (Col N)) :
    ∀ c ∈ w, ∀ d ∈ w, colIdx w c = colIdx w d → c = d := by
  intro c hc d hd h
  have h1 : w.idxOf c < w.length := List.idxOf_lt_length_iff.mpr hc
  have h2 : w.idxOf d < w.length := List.idxOf_lt_length_iff.mpr hd
  have h3 : min (w.idxOf c) w.length = min (w.idxOf d) w.length := congrArg Fin.val h
  exact (List.idxOf_inj hc).mp (by omega)

/-- The three-colour puzzle for the input `x`, with code parameter `K`. -/
def ternary (G : Grammar T N) (x : List T) (K : ℕ) : List (Fin 3) :=
  ((word G x).map (colIdx (word G x))).flatMap (Code.word K)

theorem length_ternary (G : Grammar T N) (x : List T) (K : ℕ) :
    (ternary G x K).length = (word G x).length * Code.ell ((word G x).length + 1) K := by
  simp [ternary, length_flatMap, Function.comp_def, Code.length_word, Nat.mul_comm]

/-- Three colours, with any chain bound for the word `word G x`. -/
theorem three_colour_of_bound {G : Grammar T N} (hNF : G.NormalForm) (x : List T) (K : ℕ)
    (hK : BoundedPieces (word G x) K) : Win (ternary G x K) ↔ Accepts G x := by
  unfold ternary
  rw [ternary_of_bound _ (bounded_map (colIdx_inj _) hK), win_map_iff (colIdx_inj _)]
  exact many_colour hNF x

/-- **Three colours, unconditionally** (quadratic length: `K = |word G x| / 2`). -/
theorem three_colour {G : Grammar T N} (hNF : G.NormalForm) (x : List T) :
    Win (ternary G x ((word G x).length / 2)) ↔ Accepts G x :=
  three_colour_of_bound hNF x _ (bounded_half _)

/-- **Three colours, with the chain bound** (length `O(n log n)` once `K` is a constant). -/
theorem three_colour_chain {G : Grammar T N} (hNF : G.NormalForm) {K : ℕ}
    (hK : ChainBound G K) (x : List T) : Win (ternary G x K) ↔ Accepts G x :=
  three_colour_of_bound hNF x K (hK x)

end Clickomania

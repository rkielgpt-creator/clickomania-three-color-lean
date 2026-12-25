module

public import SameGame.Basic
public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.SetTheory.Cardinal.Finite

public import Mathlib.Data.Fin.Basic

@[expose] public section

open Fin.NatCast

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
/-!
# Prime rotation of winning words

Split the word into `p` consecutive chunks. Rotating chunks one place is an
endomorphism of order dividing `p`. Its fixed points are precisely the constant
tuples, including tuples whose common chunk has a shorter internal period.
The final cardinality congruence uses the prime-power fixed-point theorem in
Mathlib. This argument also covers chunks of length zero.
-/

namespace SameGame

/-- Distinct words of a given length satisfying `P`, counted without certificates. -/
noncomputable def count {α : Type} [Fintype α] (P : List α → Prop) (n : ℕ) : ℕ :=
  Nat.card { w : Fin n → α // P (List.ofFn w) }

namespace Chunk

variable {α : Type} {m n : ℕ} {P : List α → Prop}

/-- Concatenate a tuple of equal-length chunks in order. -/
def join (w : Fin m → Fin n → α) : List α :=
  (List.ofFn fun i => List.ofFn (w i)).flatten

def split (α : Type) (m n : ℕ) : (Fin (m*n) → α) ≃ (Fin m → Fin n → α) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl α)).trans (Equiv.curry _ _ _)

theorem join_split (w : Fin (m*n) → α) :
    join (split α m n w) = List.ofFn w := by
  rw [List.ofFn_mul w]
  unfold join
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  apply congrArg w
  apply Fin.ext
  change j.val + n * i.val = i.val * n + j.val
  rw [Nat.mul_comm n, Nat.add_comm]

theorem join_const (m : ℕ) (v : Fin n → α) :
    join (fun _ : Fin m => v) = power (List.ofFn v) m := by
  induction m with
  | zero => simp [join, power]
  | succ m ih =>
    unfold join at *
    rw [List.ofFn_succ, List.flatten_cons, power, ih]

/-- Accepted tuples of chunks. -/
abbrev Accepted (P : List α → Prop) (m n : ℕ) :=
  { w : Fin m → Fin n → α // P (join w) }

theorem card_accepted [Fintype α] (P : List α → Prop) (m n : ℕ) :
    count P (m*n) = Nat.card (Accepted P m n) := by
  apply Nat.card_congr
  apply (split α m n).subtypeEquiv
  intro w
  rw [join_split]

def rot (h : Laws P) : Function.End (Accepted P (m+1) n) := fun w =>
  ⟨fun i => w.val (i+1), by
    have hw := w.property
    unfold join at hw ⊢
    rw [List.ofFn_succ, List.flatten_cons] at hw
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    simp only [Fin.coeSucc_eq_succ, Fin.last_add_one, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    exact h.rot hw⟩

theorem rot_iterate (h : Laws P) (w : Accepted P (m+1) n) (k : ℕ) (i : Fin (m+1)) :
    ((rot h)^[k] w).val i = w.val (i + (k : Fin (m+1))) := by
  induction k generalizing w with
  | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, add_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, Nat.cast_succ, ← add_assoc]
    rfl

theorem rot_pow (h : Laws P) (m n : ℕ) :
    (rot h : Function.End (Accepted P (m+1) n)) ^ (m+1) = 1 := by
  funext w
  apply Subtype.ext
  funext i
  change ((rot h)^[m+1] w).val i = w.val i
  rw [rot_iterate, Fin.natCast_self, add_zero]

theorem constant (h : Laws P) (w : Accepted P (m+1) n)
    (hw : rot h w = w) : (fun _ : Fin (m+1) => w.val 0) = w.val := by
  funext i
  have hiter := rot_iterate h w i.val 0
  rw [Function.iterate_fixed hw, Fin.cast_val_eq_self, zero_add] at hiter
  exact hiter

/-- The common chunk identifies a fixed tuple uniquely. -/
def fixedEquiv (h : Laws P) (m n : ℕ) :
    Function.fixedPoints (rot h : Function.End (Accepted P (m+1) n)) ≃
      { v : Fin n → α // P (power (List.ofFn v) (m+1)) } where
  toFun w := ⟨w.val.val 0, by
    rw [← join_const, constant h w.val w.property]
    exact w.val.property⟩
  invFun v := ⟨⟨fun _ => v.val, by rw [join_const]; exact v.property⟩, rfl⟩
  left_inv w := Subtype.ext (Subtype.ext (constant h w.val w.property))
  right_inv v := rfl

end Chunk

/-- The prime rotation identity for accepted words of length `p*n`. -/
theorem Laws.orbit {α : Type} [Fintype α] {P : List α → Prop}
    (h : Laws P) {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    count P (p*n) ≡ count (fun w => P (power w p)) n [MOD p] := by
  classical
  cases p with
  | zero => exact (hp.ne_zero rfl).elim
  | succ m =>
    letI : Fact (Nat.Prime (m+1)) := ⟨hp⟩
    rw [Chunk.card_accepted]
    change Nat.card (Chunk.Accepted P (m+1) n) ≡
      Nat.card {v : Fin n → α // P (power (List.ofFn v) (m+1))} [MOD (m+1)]
    rw [← Nat.card_congr (Chunk.fixedEquiv h m n)]
    have hpow : (Chunk.rot h : Function.End (Chunk.Accepted P (m+1) n)) ^ ((m+1)^1) = 1 := by
      rw [pow_one]
      exact Chunk.rot_pow h m n
    simpa only [← Nat.card_eq_fintype_card] using Equiv.Perm.card_fixedPoints_modEq hpow

end SameGame

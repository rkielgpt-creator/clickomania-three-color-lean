module
public import ClickomaniaBinaryNormalization
@[expose] public section

namespace ClickomaniaQuantitative
open List SameGame SameGame.Chain
variable {T N : Type}

theorem flatMap_bound {β α : Type} (xs : List β) (f : β→List α) (L : ℕ)
    (h : ∀ a∈xs,(f a).length≤L) :
    (xs.flatMap f).length≤xs.length*L := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hs := ih (fun b hb=>h b (by simp [hb]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem word_length_bound (G : Grammar T N) (L : ℕ)
    (h : ∀ a i,(group G i a).length≤L) (w : List T) :
    (word G w).length≤2+w.length*L := by
  have hb := flatMap_bound w.zipIdx (fun ai=>group G ai.2 ai.1) L (fun ai _=>h ai.1 ai.2)
  rw [List.length_zipIdx] at hb
  unfold word push
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem ell_mono {a b K : ℕ} (h : a≤b) : Code.ell a K≤Code.ell b K := by
  have hd : Code.digits a≤Code.digits b := Nat.clog_mono_right 2 (by omega)
  have hf : Code.f a≤Code.f b := by unfold Code.f; omega
  unfold Code.ell Code.half
  have hh := Nat.mul_le_mul_left (9*K+13) hf
  omega

theorem ternary_length_bound [DecidableEq N] (G : Grammar T N) (L : ℕ)
    (h : ∀ a i,(group G i a).length≤L) (w : List T) (K : ℕ) :
    (Clickomania.ternary G w K).length≤(2+w.length*L)*Code.ell (3+w.length*L) K := by
  rw [Clickomania.length_ternary]
  have hw:=word_length_bound G L h w
  exact Nat.mul_le_mul hw (ell_mono (by omega))

theorem clog_linear_bound (n L : ℕ) :
    Nat.clog 2 (4+n*L)≤Nat.clog 2 (n+2)+Nat.clog 2 (L+2) := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have h1 := Nat.le_pow_clog (by omega : 1<2) (n+2)
  have h2 := Nat.le_pow_clog (by omega : 1<2) (L+2)
  have h := Nat.mul_le_mul h1 h2
  exact le_trans (by nlinarith) h

/-- An explicit grammar-dependent constant for the length bound. -/
def lengthConstant (L K : ℕ) :=
  (L+2)*(2*(9*K+13)*(24+4*Nat.clog 2 (L+2))+1)

theorem ternary_nlogn_bound [DecidableEq N] (G : Grammar T N) (L : ℕ)
    (h : ∀ a i,(group G i a).length≤L) (w : List T) (K : ℕ) :
    (Clickomania.ternary G w K).length≤
      lengthConstant L K*(w.length+1)*(Nat.clog 2 (w.length+2)+1) := by
  have h0:=ternary_length_bound G L h w K
  have hword : 2+w.length*L ≤ (L+2)*(w.length+1) := by nlinarith
  have hd := clog_linear_bound w.length L
  have hd' : Code.digits (3+w.length*L) ≤ Nat.clog 2 (w.length+2)+Nat.clog 2 (L+2) := by
    unfold Code.digits
    rw [show 3+w.length*L+1=4+w.length*L by omega]
    exact hd
  let u := Nat.clog 2 (w.length+2)
  let v := Nat.clog 2 (L+2)
  have hf : Code.f (3+w.length*L) ≤ (24+4*v)*(u+1) := by
    unfold Code.f
    have h1 : Code.digits (3+w.length*L)≤u+v:=hd'
    nlinarith
  have hhalf := Nat.mul_le_mul_left (9*K+13) hf
  have hell : Code.ell (3+w.length*L) K ≤ (2*(9*K+13)*(24+4*v)+1)*(u+1) := by
    unfold Code.ell Code.half
    calc
      _ ≤ 2*((9*K+13)*((24+4*v)*(u+1)))+1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hhalf) 1
      _ ≤ 2*((9*K+13)*((24+4*v)*(u+1)))+(u+1) := by omega
      _ = _ := by ring
  have ht := Nat.mul_le_mul hword hell
  apply le_trans h0
  apply le_trans ht
  unfold lengthConstant
  dsimp [u,v]
  apply le_of_eq
  ring

/-- The exact grammar-dependent length guarantee accompanying the explicit
recognition equivalence. The displayed arithmetic expression is O(n log n)
for fixed grammar, without relying on a machine model. -/
theorem every_CFG_quantitative [Fintype T] (g : ContextFreeGrammar T) :
    ∃ (h : ContextFreeGrammar T) (L : ℕ), ClickomaniaNormalConversion.DoubleGreibach h ∧
      ∀ w : List T, w≠[] →
        ((Win (@Clickomania.ternary T (Sum h.NT T) (Classical.decEq _)
          (ClickomaniaNormalConversion.convertGrammar h) w (4*L+6)) ↔ w∈g.language) ∧
        (@Clickomania.ternary T (Sum h.NT T) (Classical.decEq _)
          (ClickomaniaNormalConversion.convertGrammar h) w (4*L+6)).length ≤
          lengthConstant L (4*L+6)*(w.length+1)*(Nat.clog 2 (w.length+2)+1)) := by
  classical
  obtain ⟨h,hh,hl⟩:=ClickomaniaBinaryNormalization.doubleGreibach_exists_nonempty g
  obtain ⟨L,hL⟩:=ClickomaniaNormalConversion.finite_group_bound
    (ClickomaniaNormalConversion.convertGrammar h)
  refine ⟨h,L,hh,?_⟩
  intro w hw
  have hei : Classical.decEq (Sum h.NT T) = (inferInstance : DecidableEq (Sum h.NT T)) := Subsingleton.elim _ _
  rw [hei]
  constructor
  · exact (SameGame.Chain.three_colour_const (ClickomaniaNormalConversion.convert_normal hh) L hL w).trans
      ((ClickomaniaNormalConversion.convert_accepts hh w).trans ((hl w).trans (and_iff_right hw)))
  · exact ternary_nlogn_bound _ L hL w (4*L+6)


/-- The complete grammar witness is part of the statement. The puzzle
is the specific ternary substitution, not an arbitrary membership oracle. -/
theorem complete_grammar_reduction [Fintype T] (g : ContextFreeGrammar T) :
    ∃ (N : Type) (G : Grammar T N) (dec : DecidableEq N) (L : ℕ),
      G.NormalForm ∧ (∀ a i,(group G i a).length≤L) ∧
      (∀ w, Clickomania.Accepts G w ↔ w≠[] ∧ w∈g.language) ∧
      ∀ w : List T, w≠[] →
        ((Win (@Clickomania.ternary T N dec G w (4*L+6)) ↔ w∈g.language) ∧
        (@Clickomania.ternary T N dec G w (4*L+6)).length ≤
          lengthConstant L (4*L+6)*(w.length+1)*(Nat.clog 2 (w.length+2)+1)) := by
  classical
  obtain ⟨h,hh,hl⟩:=ClickomaniaBinaryNormalization.doubleGreibach_exists_nonempty g
  let G:=ClickomaniaNormalConversion.convertGrammar h
  obtain ⟨L,hL⟩:=ClickomaniaNormalConversion.finite_group_bound G
  have hNF:=ClickomaniaNormalConversion.convert_normal hh
  have haccept (w : List T) : Clickomania.Accepts G w↔w≠[]∧w∈g.language :=
    (ClickomaniaNormalConversion.convert_accepts hh w).trans (hl w)
  refine ⟨Sum h.NT T,G,inferInstance,L,hNF,hL,haccept,?_⟩
  intro w hw
  exact ⟨(SameGame.Chain.three_colour_const hNF L hL w).trans
    ((haccept w).trans (and_iff_right hw)),ternary_nlogn_bound G L hL w (4*L+6)⟩

end ClickomaniaQuantitative

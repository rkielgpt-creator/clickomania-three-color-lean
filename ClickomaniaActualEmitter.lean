module
public import ClickomaniaWordRAM
@[expose] public section

namespace ClickomaniaWordRAM
open List SameGame SameGame.Chain ClickomaniaStreaming
set_option maxHeartbeats 3000000

infixl:65 " ⊞ " => Expr.op Op.add
infixl:65 " ⊟ " => Expr.op Op.sub
infixl:70 " ⊠ " => Expr.op Op.mul
infixl:70 " ⊘ " => Expr.op Op.quot
infixl:70 " ◇ " => Expr.op Op.rem
infix:50 " ≺ " => Expr.op Op.less
infix:50 " ≐ " => Expr.op Op.equal

def lit := Expr.lit
def reg := Expr.reg
def eAnd (a b : Expr) : Expr := Expr.choose a b (lit 0)
def eOr (a b : Expr) : Expr := Expr.choose a (lit 1) b

def reflectIndex (r h : Expr) : Expr :=
  .choose (r ≺ h) r (lit 2 ⊠ h ⊟ r)

def basePosition (r h f : Expr) : Expr := reflectIndex r h ◇ f

def markerTest (p : Expr) : Expr :=
  eOr (p ≐ lit 1) (eOr (p ≐ lit 3) (eOr (p ≐ lit 5)
    (eOr (p ≐ lit 7) (eOr (p ≐ lit 11) (p ≐ lit 13)))))

def payloadTest (p f w x : Expr) : Expr :=
  eAnd (lit 18 ≺ p) (eAnd ((p ⊞ lit 4) ≺ f)
    (eAnd ((p ◇ lit 4) ≐ lit 3)
      (.op .bit x (w ⊟ lit 1 ⊟ ((p ⊟ lit 19) ⊘ lit 4)))))

/-- Direct constant-size arithmetic expression for the next ternary letter.
The code width and period have been computed once, before emission. -/
def letterExpr (r x h f w : Expr) : Expr :=
  let p := basePosition r h f
  .choose (r ≐ h) (lit 2)
    (.choose ((p ◇ lit 2) ≐ lit 0) (lit 2)
      (.choose (eOr (markerTest p) (payloadTest p f w x)) (lit 1) (lit 0)))

theorem selectorBits (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D] :
    (if (if A then 1 else 0 : ℕ)=0 then
      if (if B then 1 else 0 : ℕ)=0 then
        if (if (if C then 1 else 0 : ℕ)=0 then (if D then 1 else 0 : ℕ) else 1)=0
        then 0 else 1
      else 2
    else 2) = (if A∨B then 2 else if C∨D then 1 else 0) := by
  by_cases hA:A <;> by_cases hB:B <;> by_cases hC:C <;> by_cases hD:D <;> simp [*]

theorem atPos_nat {a : ℕ} (X : Fin a) (p : ℕ) :
    (Code.atPos X (p:ℤ)).val =
      if p%2=0 then 2 else
      if p=1 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨
        (19≤p ∧ p+4<Code.f a ∧ p%4=3 ∧
          X.val.testBit (Code.digits a-1-((p-19)/4)) = true)
      then 1 else 0 := by
  unfold Code.atPos
  have h2 : ((p:ℤ)%2=0) ↔ p%2=0 := by exact_mod_cast (Iff.rfl : p%2=0 ↔ p%2=0)
  have hm : ((p:ℤ)=1 ∨ (p:ℤ)=3 ∨ (p:ℤ)=5 ∨ (p:ℤ)=7 ∨ (p:ℤ)=11 ∨ (p:ℤ)=13 ∨
    (19≤(p:ℤ) ∧ (p:ℤ)+4<Code.f a ∧ (p:ℤ)%4=3 ∧
      X.val.testBit (Code.digits a-1-(((p:ℤ).toNat-19)/4))=true)) ↔
    (p=1 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨
      (19≤p ∧ p+4<Code.f a ∧ p%4=3 ∧
        X.val.testBit (Code.digits a-1-((p-19)/4))=true)) := by
    simp only [Int.toNat_natCast]
    norm_cast
  rw [if_congr h2 rfl (if_congr hm rfl rfl)]
  split_ifs <;> rfl

theorem letterExpr_eval (input regs : List ℕ) (r x h f w : Expr)
    {a K : ℕ} (X : Fin a)
    (hx : x.eval input regs = X.val)
    (hh : h.eval input regs = Code.half a K)
    (hf : f.eval input regs = Code.f a)
    (hw : w.eval input regs = Code.digits a)
    (hr : r.eval input regs < Code.ell a K) :
    (letterExpr r x h f w).eval input regs =
      (Code.letter K X (r.eval input regs)).val := by
  let j := r.eval input regs
  let H := Code.half a K
  let F := Code.f a
  let p := (if j < H then j else 2*H-j) % F
  have hnonneg : j ≤ 2*H := by simpa [j,H,Code.ell,Nat.lt_succ_iff] using hr
  have hp_eval : (basePosition r h f).eval input regs = p := by
    simp [basePosition,reflectIndex,Expr.eval,Op.eval,lit,hh,hf,j,H,F,p]
    split_ifs <;> omega
  have hm : (markerTest (basePosition r h f)).eval input regs =
      (if p=1 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 then 1 else 0) := by
    simp only [markerTest,eOr,Expr.eval,Op.eval,lit,hp_eval]
    split_ifs <;> omega
  have hpay : (payloadTest (basePosition r h f) f w x).eval input regs =
      (if 19≤p ∧ p+4<F ∧ p%4=3 ∧
         X.val.testBit (Code.digits a-1-((p-19)/4)) = true then 1 else 0) := by
    simp only [payloadTest,eAnd,Expr.eval,Op.eval,lit,hp_eval,hf,hw,hx,F]
    split_ifs <;> simp_all <;> omega
  have hp_cast : (if j < H then (j:ℤ) else 2*(H:ℤ)-j) % (F:ℤ) = (p:ℤ) := by
    unfold p
    push_cast [Nat.cast_sub hnonneg]
    split_ifs <;> rfl
  have hout : (Code.letter K X j).val =
      if j=H ∨ p%2=0 then 2 else
      if p=1 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨
         (19≤p ∧ p+4<F ∧ p%4=3 ∧
           X.val.testBit (Code.digits a-1-((p-19)/4)) = true)
      then 1 else 0 := by
    unfold Code.letter Code.base
    change (if j<H then Code.atPos X ((j:ℤ) % (F:ℤ)) else
      if j=H then (2:Fin 3) else Code.atPos X ((2*(H:ℤ)-j)%(F:ℤ))).val=_
    by_cases hj : j=H
    · have hz : j=Code.half a K := hj
      simp [hz,H]
    · by_cases hlt : j<H
      · have he : (j:ℤ)%(F:ℤ) = (p:ℤ) := by simpa [hlt] using hp_cast
        rw [if_pos hlt,he,atPos_nat]
        simp [hj,F]
      · have he : (2*(H:ℤ)-j)%(F:ℤ) = (p:ℤ) := by simpa [hlt] using hp_cast
        rw [if_neg hlt,if_neg hj,he,atPos_nat]
        simp [hj,F]
  rw [hout]
  simp only [letterExpr,eOr,Expr.eval,Op.eval,lit,hp_eval,hm,hpay,hh]
  simpa only [j,H,F,or_assoc] using selectorBits (j=H) (p%2=0) (p=1 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13)
    (19≤p ∧ p+4<F ∧ p%4=3 ∧ X.val.testBit (Code.digits a-1-((p-19)/4))=true)

def actualLetter : Expr := letterExpr (reg 0) (reg 1) (reg 4) (reg 5) (reg 6)

theorem actualLetter_noWidth : actualLetter.noWidth := by
  simp [actualLetter,letterExpr,basePosition,reflectIndex,markerTest,payloadTest,eOr,eAnd,lit,reg,Expr.noWidth]

/-- The register bank: [r,label,position,ell,half,f,digits,a,n]. -/
theorem actualLetter_eval (input : List ℕ) (a K n i r : ℕ)
    (X : Fin a) (hr:r<Code.ell a K) :
    actualLetter.eval input
      [r,X.val,i,Code.ell a K,Code.half a K,Code.f a,Code.digits a,a,n] =
      (Code.letter K X r).val := by
  apply letterExpr_eval <;> first | rfl | exact hr

/-- A complete code word: the loop counter is the only changing word.
This is a finite program, not a call to the mathematical Code.word. -/
def emitBoundLabel : Stream := .loop (reg 2) (.emit actualLetter)

theorem emitBoundLabel_eq (input : List ℕ) (a K n i : ℕ) (X : Fin a) :
    emitBoundLabel.eval input
      [X.val,i,Code.ell a K,Code.half a K,Code.f a,Code.digits a,a,n] =
      (Code.word K X).map Fin.val := by
  simp only [emitBoundLabel,Stream.eval,reg,Expr.eval,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  rw [←List.flatMap_map _ (fun x=>[x]),List.flatMap_singleton']
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_map,List.getElem_range,Code.word,List.getElem_ofFn]
    exact actualLetter_eval input a K n i j X (by simpa using hj')

theorem emitBoundLabel_work (input : List ℕ) (a K n i : ℕ) (X : Fin a) :
    emitBoundLabel.work input
      [X.val,i,Code.ell a K,Code.half a K,Code.f a,Code.digits a,a,n] =
      3+(actualLetter.unitWork+4)*Code.ell a K := by
  simp only [emitBoundLabel,Stream.work,reg,Expr.eval,Expr.work,List.getElem?_cons_succ,
    List.getElem?_cons_zero,Option.getD_some]
  simp only [Expr.work_eq_unit actualLetter actualLetter_noWidth]
  simp [List.map_const',Nat.mul_comm]

end ClickomaniaWordRAM

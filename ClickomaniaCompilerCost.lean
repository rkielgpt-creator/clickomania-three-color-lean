module
public import ClickomaniaCompiler
@[expose] public section
namespace ClickomaniaWordRAM
open List SameGame SameGame.Chain ClickomaniaStreaming
set_option maxHeartbeats 1400000

/-- Uniform fixed-template cost per word. The arithmetic label expression
has constant syntax size, independent of its literal stride/key values. -/
theorem entryLabelExpr_noWidth (stride : ℕ) (e : Entry) :
    (entryLabelExpr stride e).noWidth := by
  simp [entryLabelExpr,entryNumExpr,Expr.noWidth,lit,reg]

theorem entryLabelExpr_unit (stride : ℕ) (e : Entry) :
    (entryLabelExpr stride e).unitWork≤64 := by
  simp [entryLabelExpr,entryNumExpr,Expr.unitWork,lit,reg]

theorem emitEntry_work_le (stride : ℕ) (e : Entry) (input : List ℕ)
    (a K n i : ℕ) :
    (emitEntry stride e).work input (envOf a K n i) ≤
      (actualLetter.unitWork+74)*(Code.ell a K+1) := by
  have he:=entryLabelExpr_unit stride e
  have hw := Expr.work_eq_unit (entryLabelExpr stride e)
    (entryLabelExpr_noWidth stride e) input (envOf a K n i)
  rw [emitEntry,Stream.work,hw]
  simp only [emitBoundLabel,Stream.work,Expr.eval,reg,envOf,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Expr.work,
    Expr.work_eq_unit actualLetter actualLetter_noWidth,List.map_const',List.sum_replicate,List.length_range,nsmul_eq_mul]
  nlinarith

theorem emitEntries_work_le (stride : ℕ) (es : List Entry) (input : List ℕ)
    (a K n i : ℕ) :
    (emitEntries stride es).work input (envOf a K n i) ≤
      1+es.length*((actualLetter.unitWork+74)*(Code.ell a K+1)+1) := by
  induction es with
  | nil => simp [emitEntries,Stream.work]
  | cons e es ih =>
    have h:=emitEntry_work_le stride e input a K n i
    change (emitEntry stride e).work input (envOf a K n i)+
      (emitEntries stride es).work input (envOf a K n i)+1≤
      1+(es.length+1)*((actualLetter.unitWork+74)*(Code.ell a K+1)+1)
    rw [Nat.add_mul,one_mul];omega

def tableCost (tabs : List (List Entry)) : ℕ :=
  (tabs.map (fun es=>es.length+1)).sum

theorem dispatch_work_le (stride offset : ℕ) (tabs : List (List Entry)) (input : List ℕ)
    (a K n i : ℕ) :
    (dispatch stride offset tabs).work input (envOf a K n i) ≤
      1+tableCost tabs*((actualLetter.unitWork+74)*(Code.ell a K+1)+10) := by
  induction tabs generalizing offset with
  | nil => simp [dispatch,Stream.work,tableCost]
  | cons es rest ih =>
    let V:=(actualLetter.unitWork+74)*(Code.ell a K+1)
    have h:=emitEntries_work_le stride es input a K n i
    have hh:=ih (offset+1)
    change _≤1+es.length*(V+1) at h
    change _≤1+tableCost rest*(V+10) at hh
    have ht : tableCost (es::rest)=es.length+1+tableCost rest := by simp [tableCost]
    rw [ht]
    simp only [dispatch,Stream.work,Expr.work,reg,lit]
    change 5+(if _ then _ else _)≤1+(es.length+1+tableCost rest)*(V+10)
    rw [Nat.add_mul,Nat.add_mul,one_mul]
    split <;> nlinarith

/-- Precomputation is charged once; only the width loop depends on input
length. No other logarithm occurs in the output loop. -/
theorem setup_work (stride K : ℕ) (body : Stream) (input : List ℕ) :
    (setup stride K body).work input []≤
      100+5*(Code.digits ((input.length+1)*stride+1)+1)+
        body.work input
          [Code.ell ((input.length+1)*stride+1) K,
           Code.half ((input.length+1)*stride+1) K,Code.f ((input.length+1)*stride+1),
           Code.digits ((input.length+1)*stride+1),((input.length+1)*stride+1),input.length] := by
  simp [setup,Stream.work,Expr.work,Expr.eval,reg,lit,Op.eval,Code.digits,Code.f,Code.half,Code.ell]
  omega

theorem grammar_work_bound (G : Grammar (Fin k) N) [DecidableEq N] (K : ℕ) :
    ∃ C : ℕ,∀ x : List (Fin k),
      (compileGrammar G K).work (x.map Fin.val) [] ≤ C*(emitPlan G K x).length := by
  let tabs := List.ofFn fun a : Fin k=>table G a
  let D := actualLetter.unitWork+74
  let C := 4*(112+5+(initialTable G).length*(D+1)+tableCost tabs*(D+10)+4)
  refine ⟨C,fun x=>?_⟩
  let n:=x.length
  let a:=alphabet G n
  let E:=Code.ell a K
  let W:=(word G x).length
  have he : 1≤E := by simp [E,Code.ell]
  have hw : n≤W := word_length_lower G x
  have hW : 1≤W := by simp [W,word,push]
  have hwidth : Code.digits a≤E := by
    simp [E,Code.ell,Code.half,Code.f];nlinarith
  have ho : (emitPlan G K x).length=W*E := by rw [emitPlan_eq,streamed_length]
  have h1:=setup_work (keys G).length K
    (.seq (.bind (lit 0) (emitEntries (keys G).length (initialTable G)))
      (.loop (reg 5) (dispatch (keys G).length 0 tabs))) (x.map Fin.val)
  have h2:=emitEntries_work_le (keys G).length (initialTable G) (x.map Fin.val) a K n 0
  have h3 (i:ℕ):=(dispatch_work_le (keys G).length 0 tabs (x.map Fin.val) a K n i)
  have hs:=sum_map_bound (List.range n)
    (fun i=>(dispatch (keys G).length 0 tabs).work (x.map Fin.val) (envOf a K n i)+3)
    (4+tableCost tabs*(D*(E+1)+10)) (fun i _=>by have h:=h3 i; change _≤1+tableCost tabs*(D*(E+1)+10) at h;omega)
  simp only [List.length_range] at hs
  change (compileGrammar G K).work (x.map Fin.val) []≤C*(emitPlan G K x).length
  rw [compileGrammar,ho]
  apply le_trans h1
  simp only [List.length_map,Stream.work,Expr.work,Expr.eval,reg,lit,
    List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
  change 100+5*(Code.digits a+1)+(_+_+1)≤C*(W*E)
  have hU : (n+1)*(E+1)≤4*(W*E) := by
    have ha : n+1≤2*W := by omega
    have hb : E+1≤2*E := by omega
    have h:=Nat.mul_le_mul ha hb
    nlinarith
  let A := (initialTable G).length
  let B := tableCost tabs
  have h2' : (emitEntries (keys G).length (initialTable G)).work (x.map Fin.val)
      [0,E,Code.half a K,Code.f a,Code.digits a,a,n] ≤ 1+A*(D*(E+1)+1) := h2
  have hs' : ((List.range n).map (fun i=>(dispatch (keys G).length 0 tabs).work (x.map Fin.val)
      [i,E,Code.half a K,Code.f a,Code.digits a,a,n]+3)).sum ≤
      n*(4+B*(D*(E+1)+10)) := hs
  change 100+5*(Code.digits a+1)+
    (1+(emitEntries (keys G).length (initialTable G)).work (x.map Fin.val)
      [0,E,Code.half a K,Code.f a,Code.digits a,a,n]+2+
      (1+2+((List.range n).map (fun i=>(dispatch (keys G).length 0 tabs).work (x.map Fin.val)
      [i,E,Code.half a K,Code.f a,Code.digits a,a,n]+3)).sum)+1)≤C*(W*E)
  let R:=112+5+A*(D+1)+B*(D+10)+4
  have hC:C=4*R := rfl
  rw [hC]
  calc
    _ ≤ 100+5*(E+1)+(1+(1+A*(D*(E+1)+1))+2+
      (1+2+n*(4+B*(D*(E+1)+10)))+1) := by omega
    _ ≤ R*((n+1)*(E+1)) := by
      have hA: A*(D*(E+1)+1)≤(A*(D+1))*((n+1)*(E+1)) := by
        calc
          _ ≤ A*((D+1)*(E+1)) := Nat.mul_le_mul_left _ (by nlinarith)
          _ = (A*(D+1))*(E+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
      have hB: n*B*(D*(E+1)+10)≤(B*(D+10))*((n+1)*(E+1)) := by
        calc
          _ ≤ n*B*((D+10)*(E+1)) := Nat.mul_le_mul_left _ (by nlinarith)
          _ = (B*(D+10))*(n*(E+1)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)
      have hN : 4*n≤4*((n+1)*(E+1)) := Nat.mul_le_mul_left _ (by nlinarith)
      have hE : 5*(E+1)≤5*((n+1)*(E+1)) := Nat.mul_le_mul_left _ (by nlinarith)
      have hConst : 109≤112*((n+1)*(E+1)) := by nlinarith
      dsimp [R]
      ring_nf at hA hB hN hE hConst ⊢
      omega
    _ ≤ R*(4*(W*E)) := Nat.mul_le_mul_left _ hU
    _ = _ := by ring

end ClickomaniaWordRAM

module
public import ClickomaniaActualEmitter
public import ClickomaniaMachineBounds
@[expose] public section
namespace ClickomaniaWordRAM
open List SameGame SameGame.Chain ClickomaniaStreaming
set_option maxHeartbeats 900000

def envOf (a K n i : ℕ) : List ℕ :=
  [i,Code.ell a K,Code.half a K,Code.f a,Code.digits a,a,n]

/-- The grammar table stride and template key are compile-time constants.
Clamp matches the already verified finite label constructor. -/
def entryNumExpr (stride : ℕ) (e : Entry) : Expr :=
  (.choose (lit (if e.privateColor then 1 else 0)) (reg 0 ⊞ lit 1) (lit 0))
    ⊠ lit stride ⊞ lit e.key

def entryLabelExpr (stride : ℕ) (e : Entry) : Expr :=
  let num := entryNumExpr stride e
  let cap := reg 5 ⊟ lit 1
  .choose (num ≺ cap) num cap

theorem entryLabelExpr_eval (a K n i stride : ℕ) (e : Entry) (input : List ℕ) :
    (entryLabelExpr stride e).eval input (envOf a K n i) =
      min (entryNumber stride i e) (a-1) := by
  cases hc:e.privateColor <;>
    simp [entryLabelExpr,entryNumExpr,Expr.eval,Op.eval,envOf,reg,lit,entryNumber,hc,Nat.min_def] <;>
    split_ifs <;> omega

def emitEntry (stride : ℕ) (e : Entry) : Stream :=
  .bind (entryLabelExpr stride e) emitBoundLabel

theorem emitEntry_eq (G : Grammar (Fin k) N) [DecidableEq N]
    (K n i : ℕ) (e : Entry) (input : List ℕ) :
    (emitEntry (keys G).length e).eval input (envOf (alphabet G n) K n i) =
      (emit G K n i e).map Fin.val := by
  rw [emitEntry,Stream.eval,entryLabelExpr_eval]
  have h : min (entryNumber (keys G).length i e) (alphabet G n-1) =
      (entryLabel G n i e).val := by simp [alphabet,entryLabel]
  rw [h]
  exact emitBoundLabel_eq input (alphabet G n) K n i (entryLabel G n i e)

def emitEntries (stride : ℕ) : List Entry → Stream
  | [] => .skip
  | e::es => .seq (emitEntry stride e) (emitEntries stride es)

theorem emitEntries_eq (G : Grammar (Fin k) N) [DecidableEq N]
    (K n i : ℕ) (es : List Entry) (input : List ℕ) :
    (emitEntries (keys G).length es).eval input (envOf (alphabet G n) K n i) =
      (es.flatMap (emit G K n i)).map Fin.val := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [emitEntries,Stream.eval,List.flatMap_cons,List.map_append]
    rw [emitEntry_eq,ih]

/-- Finite if-then-else dispatch. No input-dependent table is materialized. -/
def dispatch (stride offset : ℕ) : List (List Entry)→Stream
  | [] => .skip
  | es::rest => .choose (.read (reg 0) ≐ lit offset) (emitEntries stride es)
    (dispatch stride (offset+1) rest)

theorem dispatch_eq (stride offset a K n i : ℕ) (input : List ℕ)
    (tabs : List (List Entry)) (z : ℕ) (hz:z<tabs.length)
    (hread:input[i]?.getD 0=offset+z) :
    (dispatch stride offset tabs).eval input (envOf a K n i) =
      (emitEntries stride tabs[z]).eval input (envOf a K n i) := by
  induction tabs generalizing offset z with
  | nil => simp at hz
  | cons es rest ih =>
    cases z with
    | zero => simp [dispatch,Stream.eval,Expr.eval,Op.eval,envOf,reg,lit,hread]
    | succ z =>
      have hs:z<rest.length := by simpa using hz
      have he:input[i]?.getD 0≠offset := by omega
      have hh:input[i]?.getD 0=offset+1+z := by omega
      simpa [dispatch,Stream.eval,Expr.eval,Op.eval,envOf,reg,lit,he] using ih (offset+1) z hs hh

/-- Width is computed once by the charged binary-width loop. All subsequent
code letters use precomputed half, period and width words. -/
def setup (stride K : ℕ) (body : Stream) : Stream :=
  .bind .len
    (.bind ((reg 0 ⊞ lit 1) ⊠ lit stride ⊞ lit 1)
      (.bind (.width (reg 0))
        (.bind (lit 2 ⊠ (lit 10 ⊞ lit 2 ⊠ reg 0))
          (.bind (lit (9*K+13) ⊠ reg 0)
            (.bind (lit 2 ⊠ reg 0 ⊞ lit 1) body)))))

theorem setup_eq (stride K : ℕ) (body : Stream) (input : List ℕ) :
    (setup stride K body).eval input [] =
      body.eval input
       [Code.ell ((input.length+1)*stride+1) K,
        Code.half ((input.length+1)*stride+1) K,Code.f ((input.length+1)*stride+1),
        Code.digits ((input.length+1)*stride+1),((input.length+1)*stride+1),input.length] := by
  simp only [setup,Stream.eval,Expr.eval,reg,lit,Op.eval,List.getElem?_cons_succ,
    List.getElem?_cons_zero,Option.getD_some,Code.ell,Code.half,Code.f,Code.digits]

noncomputable def compileGrammar (G : Grammar (Fin k) N) [DecidableEq N] (K : ℕ) : Stream :=
  setup (keys G).length K
    (.seq (.bind (lit 0) (emitEntries (keys G).length (initialTable G)))
      (.loop (reg 5) (dispatch (keys G).length 0 (List.ofFn fun a : Fin k=>table G a))))

theorem grammar_output (G : Grammar (Fin k) N) [DecidableEq N] (K : ℕ) (x : List (Fin k)) :
    (compileGrammar G K).eval (x.map Fin.val) []=(emitPlan G K x).map Fin.val := by
  rw [compileGrammar,setup_eq]
  simp only [List.length_map,Stream.eval,Expr.eval,reg,lit,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]
  change (emitEntries (keys G).length (initialTable G)).eval (x.map Fin.val)
      (envOf (alphabet G x.length) K x.length 0) ++
    (List.range x.length).flatMap (fun i=>
      (dispatch (keys G).length 0 (List.ofFn fun a : Fin k=>table G a)).eval
        (x.map Fin.val) (envOf (alphabet G x.length) K x.length i)) = _
  rw [emitEntries_eq]
  unfold emitPlan
  rw [List.map_append]
  congr 1
  rw [List.map_flatMap]
  have hrange : (List.finRange x.length).map Fin.val=List.range x.length := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    simp
  have hzip : x.zipIdx=(List.finRange x.length).map (fun i=>(x[i.val],i.val)) := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    simp
  rw [←hrange,List.flatMap_map,hzip,List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  have hread : (x.map Fin.val)[i.val]?.getD 0=0+(x[i.val]).val := by
    simp [List.getElem?_eq_getElem i.isLt]
  have hidx : (x[i.val]).val < (List.ofFn fun a : Fin k=>table G a).length := by
    simp
  rw [dispatch_eq _ _ _ _ _ _ _ _ _ hidx hread]
  simp only [List.getElem_ofFn,Fin.eta,emitEntries_eq]
  try rw [List.map_flatMap]

end ClickomaniaWordRAM

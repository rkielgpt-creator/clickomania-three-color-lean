module
public import ClickomaniaQuantitative
public import Mathlib.Data.List.Enum
@[expose] public section

namespace ClickomaniaStreaming
set_option maxHeartbeats 1000000
open SameGame SameGame.Chain List
variable {T N : Type}

/-- Reuse one fixed grammar template at every input position. -/
def rebase (i : ℕ) : Col N→Col N
  | .nt x b => .nt x b
  | .e _ => .e i
  | .p _ j => .p i j
  | .q _ j => .q i j

def position : Col N→Option ℕ
  | .nt _ _ => none
  | .e i => some i
  | .p i _ => some i
  | .q i _ => some i

@[simp] theorem rebase_rebase (i j : ℕ) (c : Col N) :
    rebase i (rebase j c)=rebase i c := by cases c <;> rfl

@[simp] theorem rebase_push (i : ℕ) (X : N) : (push X).map (rebase i)=push X := rfl
@[simp] theorem rebase_pop (i : ℕ) (X : N) : (pop X).map (rebase i)=pop X := rfl

theorem rebase_ruleWord (i : ℕ) (r : N×List N) :
    (ruleWord r).map (rebase i)=ruleWord r := by
  unfold ruleWord
  simp only [List.map_append,rebase_pop,List.map_flatMap]
  congr 1

theorem map_double {A B : Type} (f : A→B) (l : List A) :
    (l.flatMap (fun c=>[c,c])).map f=(l.map f).flatMap (fun c=>[c,c]) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [List.flatMap_cons,ih]

theorem rebase_gadget (i j k : ℕ) (r : N×List N) :
    (gadget j k (ruleWord r)).map (rebase i)=gadget i k (ruleWord r) := by
  have hr:=rebase_ruleWord i r
  unfold gadget
  simp only [List.map_append,List.map_cons,List.map_nil,rebase,List.map_reverse,hr,map_double]

theorem rebase_group (G : Grammar T N) (i j : ℕ) (a : T) :
    (group G j a).map (rebase i)=group G i a := by
  unfold group
  simp only [List.map_append,List.map_flatMap,List.map_cons,List.map_nil,rebase]
  congr 1
  apply List.flatMap_congr
  intro r hr
  exact rebase_gadget i j r.2 r.1

theorem group_position (G : Grammar T N) (i : ℕ) (a : T) (c : Col N)
    (hc:c∈group G i a) : position c=none ∨ position c=some i := by
  rw [←rebase_group G i 0 a] at hc
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hc
  cases d <;> simp [position,rebase]

/-- Constant-size table of grammar colors, including one template for
each input symbol. Repeated entries are harmless: idxOf uses first occurrence.
Private colors are stored only for template position zero. -/
noncomputable def keys [Fintype T] (G : Grammar T N) : List (Col N) :=
  push G.start ++ Finset.univ.toList.flatMap (group G 0)

theorem keys_positive [Fintype T] (G : Grammar T N) : 0<(keys G).length := by simp [keys,push]

theorem norm_in_keys [Fintype T] (G : Grammar T N) (x : List T)
    {c : Col N} (hc:c∈word G x) : rebase 0 c∈keys G := by
  simp only [word,List.mem_append,List.mem_flatMap] at hc
  rcases hc with h|⟨a,ha,h⟩
  · have hr : rebase 0 c ∈ (push G.start).map (rebase 0) := List.mem_map.mpr ⟨c,h,rfl⟩
    rw [rebase_push] at hr
    exact List.mem_append_left _ hr
  · have hr : rebase 0 c ∈ (group G a.2 a.1).map (rebase 0) := List.mem_map.mpr ⟨c,h,rfl⟩
    rw [rebase_group] at hr
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a.1,by simp,hr⟩)

theorem word_position (G : Grammar T N) (x : List T)
    {c : Col N} (hc:c∈word G x) :
    position c=none ∨ ∃ i<x.length,position c=some i := by
  simp only [word,List.mem_append,List.mem_flatMap] at hc
  rcases hc with h|⟨a,ha,h⟩
  · simp [push] at h
    rcases h with rfl|rfl <;> exact .inl rfl
  · obtain hnone|hi:=group_position G a.2 a.1 c h
    · exact .inl hnone
    · exact .inr ⟨a.2,by simpa using List.snd_lt_of_mem_zipIdx ha,hi⟩

variable [Fintype T] [DecidableEq N]

/-- The global template label and local position label are encoded in
base K, with K the grammar table length. Zero is the global-color bank. -/
noncomputable def bank (c : Col N) : ℕ := (position c).map Nat.succ |>.getD 0

noncomputable def number (G : Grammar T N) (c : Col N) : ℕ :=
  bank c*(keys G).length+(keys G).idxOf (rebase 0 c)

theorem number_bound (G : Grammar T N) (x : List T) {c : Col N}
    (hc:c∈word G x) :
    number G c < (x.length+1)*(keys G).length := by
  have hk : (keys G).idxOf (rebase 0 c)<(keys G).length :=
    List.idxOf_lt_length_iff.mpr (norm_in_keys G x hc)
  have hb : bank c≤x.length := by
    obtain hn|⟨i,hi,he⟩:=word_position G x hc
    · simp [bank,hn]
    · simp [bank,he];omega
  unfold number
  have h1:=Nat.mul_le_mul_right (keys G).length hb
  have h2: (x.length+1)*(keys G).length=x.length*(keys G).length+(keys G).length := by ring
  omega

theorem bank_norm_inj {c d : Col N} (hb : bank c=bank d) (hn : rebase 0 c=rebase 0 d) : c=d := by
  cases c <;> cases d <;> simp_all [bank,position,rebase]

theorem number_inj (G : Grammar T N) (x : List T) {c d : Col N}
    (hc:c∈word G x) (hd:d∈word G x) (he:number G c=number G d) : c=d := by
  have hk:=keys_positive G
  have hc' := List.idxOf_lt_length_iff.mpr (norm_in_keys G x hc)
  have hd' := List.idxOf_lt_length_iff.mpr (norm_in_keys G x hd)
  have hm := congrArg (· % (keys G).length) he
  have hb := congrArg (· / (keys G).length) he
  have hm' : (keys G).idxOf (rebase 0 c)=(keys G).idxOf (rebase 0 d) := by
    simpa [number,Nat.add_mod,Nat.mod_eq_of_lt hc',Nat.mod_eq_of_lt hd'] using hm
  have hb' : bank c=bank d := by
    simp only [number,Nat.mul_comm (bank c),Nat.mul_comm (bank d),Nat.mul_add_div hk,Nat.div_eq_of_lt hc',Nat.div_eq_of_lt hd',Nat.add_zero] at hb
    exact hb
  exact bank_norm_inj hb' ((List.idxOf_inj (norm_in_keys G x hc)).mp hm')

/-- A finite label alphabet of size linear in the input length. The clamp
is never active on colors occurring in the constructed row. -/
noncomputable def alphabet (G : Grammar T N) (n : ℕ) : ℕ := (n+1)*(keys G).length+1
noncomputable def label (G : Grammar T N) (n : ℕ) (c : Col N) : Fin (alphabet G n) :=
  ⟨min (number G c) ((n+1)*(keys G).length),Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem label_inj (G : Grammar T N) (x : List T) {c d : Col N}
    (hc:c∈word G x) (hd:d∈word G x) (he:label G x.length c=label G x.length d) : c=d := by
  have hc' := number_bound G x hc
  have hd' := number_bound G x hd
  have he' := congrArg Fin.val he
  simp only [label,Nat.min_eq_left (Nat.le_of_lt hc'),Nat.min_eq_left (Nat.le_of_lt hd')] at he'
  exact number_inj G x hc hd he'

/-- Emit the same valid ternary reduction by using fixed grammar tables and a
current position counter, rather than building or searching a growing word. -/
noncomputable def streamed (G : Grammar T N) (K : ℕ) (x : List T) : List (Fin 3) :=
  ((push G.start).flatMap fun c=>Code.word K (label G x.length c)) ++
    x.zipIdx.flatMap (fun a=>(group G 0 a.1).flatMap
      (fun c=>Code.word K (label G x.length (rebase a.2 c))))

theorem streamed_eq (G : Grammar T N) (K : ℕ) (x : List T) :
    streamed G K x=((word G x).map (label G x.length)).flatMap (Code.word K) := by
  unfold streamed word
  simp only [List.map_append,List.flatMap_append,List.flatMap_map,List.map_flatMap,List.flatMap_assoc,Function.comp_def]
  congr 1
  apply List.flatMap_congr
  intro a ha
  rw [←rebase_group G a.2 0 a.1,List.flatMap_map]

theorem streamed_win (G : Grammar T N) (hNF : G.NormalForm) (L : ℕ)
    (hL : ∀ a i,(group G i a).length≤L) (x : List T) :
    Win (streamed G (4*L+6) x) ↔ Clickomania.Accepts G x := by
  have hinj : ∀ c∈word G x,∀ d∈word G x,label G x.length c=label G x.length d→c=d := fun _ hc _ hd h=>label_inj G x hc hd h
  rw [streamed_eq,Clickomania.ternary_of_bound _ (Clickomania.bounded_map hinj (SameGame.Chain.chain_bound hNF L hL x))]
  exact (Clickomania.win_map_iff hinj).trans (Clickomania.many_colour hNF x)

/-- Every fixed template entry is just a tag and an index into the constant
grammar table; it contains no input-dependent run or word. -/
structure Entry where
  privateColor : Bool
  key : ℕ

noncomputable def entry (G : Grammar T N) (c : Col N) : Entry :=
  ⟨(position c).isSome,(keys G).idxOf (rebase 0 c)⟩

noncomputable def table (G : Grammar T N) (a : T) : List Entry :=
  (group G 0 a).map (entry G)

noncomputable def initialTable (G : Grammar T N) : List Entry :=
  (push G.start).map (entry G)

def entryNumber (stride i : ℕ) (e : Entry) : ℕ :=
  (if e.privateColor then i+1 else 0)*stride+e.key

noncomputable def entryLabel (G : Grammar T N) (n i : ℕ) (e : Entry) :
    Fin (alphabet G n) :=
  ⟨min (entryNumber (keys G).length i e) ((n+1)*(keys G).length),
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem entryLabel_eq (G : Grammar T N) (n i : ℕ) (c : Col N) :
    entryLabel G n i (entry G c)=label G n (rebase i c) := by
  cases c <;> rfl

/-- The machine's output at a code-position counter j. Its definition
is a constant arithmetic expression in the stored label, alphabet size,
and j; the code itself need never be stored. -/
noncomputable def emit (G : Grammar T N) (K n i : ℕ) (e : Entry) : List (Fin 3) :=
  List.ofFn fun j : Fin (Code.ell (alphabet G n) K) => Code.letter K (entryLabel G n i e) j.val

noncomputable def emitPlan (G : Grammar T N) (K : ℕ) (x : List T) : List (Fin 3) :=
  (initialTable G).flatMap (emit G K x.length 0) ++
    x.zipIdx.flatMap (fun a=>(table G a.1).flatMap (emit G K x.length a.2))

theorem emitPlan_eq (G : Grammar T N) (K : ℕ) (x : List T) :
    emitPlan G K x=streamed G K x := by
  unfold emitPlan streamed initialTable table emit Code.word
  simp only [List.flatMap_map,entryLabel_eq,Function.comp_def]
  rfl

theorem streamed_length (G : Grammar T N) (K : ℕ) (x : List T) :
    (streamed G K x).length=(word G x).length*Code.ell (alphabet G x.length) K := by
  rw [streamed_eq]
  simp [List.length_flatMap,Function.comp_def,Nat.mul_comm]

theorem alphabet_digits_bound (G : Grammar T N) (n : ℕ) :
    Code.digits (alphabet G n) ≤ Nat.clog 2 (n+2)+Nat.clog 2 ((keys G).length+2)+1 := by
  unfold Code.digits alphabet
  have h1 : (n+1)*(keys G).length+1+1≤4+(n+1)*(keys G).length := by omega
  have h2 := Nat.clog_mono_right 2 h1
  have h3:=ClickomaniaQuantitative.clog_linear_bound (n+1) (keys G).length
  have h4 : Nat.clog 2 (n+1+2)≤Nat.clog 2 (n+2)+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have hn:=Nat.le_pow_clog (by omega : 1<2) (n+2)
    omega
  omega

theorem ell_linear_log_bound (G : Grammar T N) (K n : ℕ) :
    Code.ell (alphabet G n) K≤
      (2*(9*K+13)*(28+4*Nat.clog 2 ((keys G).length+2))+1)*(Nat.clog 2 (n+2)+1) := by
  have h:=alphabet_digits_bound G n
  let u:=Nat.clog 2 (n+2)
  let v:=Nat.clog 2 ((keys G).length+2)
  have hf : Code.f (alphabet G n) ≤ (28+4*v)*(u+1) := by
    unfold Code.f
    change Code.digits (alphabet G n)≤u+v+1 at h
    nlinarith
  unfold Code.ell Code.half
  have hh:=Nat.mul_le_mul_left (9*K+13) hf
  calc
    _ ≤ 2*((9*K+13)*((28+4*v)*(u+1)))+1 := by omega
    _ ≤ 2*((9*K+13)*((28+4*v)*(u+1)))+(u+1) := by omega
    _ = _ := by ring

theorem streamed_length_bound (G : Grammar T N) (L K : ℕ)
    (hL : ∀ a i,(group G i a).length≤L) (x : List T) :
    (streamed G K x).length≤
      ((L+2)*(2*(9*K+13)*(28+4*Nat.clog 2 ((keys G).length+2))+1))*
        (x.length+1)*(Nat.clog 2 (x.length+2)+1) := by
  rw [streamed_length]
  have hw:=ClickomaniaQuantitative.word_length_bound G L hL x
  have h1 : (word G x).length ≤ (L+2)*(x.length+1) := by nlinarith
  have h2:=ell_linear_log_bound G K x.length
  exact le_trans (Nat.mul_le_mul h1 h2) (by ring_nf;exact le_rfl)

/-- Each group contains its own last marker, so there is at least one
output code word per input position. -/
theorem word_length_lower (G : Grammar T N) (x : List T) :
    x.length≤(word G x).length := by
  have h (xs : List (T×ℕ)) :
      xs.length≤(xs.flatMap fun ai=>group G ai.2 ai.1).length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have hpos : 1≤(group G a.2 a.1).length := by simp [group]
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have hh:=h x.zipIdx
  rw [List.length_zipIdx] at hh
  simp only [word,List.length_append]
  omega

/-- Counted emission schedule: one input-length scan, one read of each
input letter during emission, one fixed-table lookup per generated raw
color, and one constant-expression evaluation per emitted letter. This
counts abstract word operations, not individual Turing tape transitions. -/
noncomputable def planWork (G : Grammar T N) (K : ℕ) (x : List T) : ℕ :=
  2*x.length+(word G x).length+(emitPlan G K x).length

theorem plan_linear_work (G : Grammar T N) (K : ℕ) (x : List T) :
    planWork G K x≤4*(emitPlan G K x).length := by
  have hn:=word_length_lower G x
  have he : 1≤Code.ell (alphabet G x.length) K := by simp [Code.ell]
  have hh : (word G x).length≤(emitPlan G K x).length := by
    rw [emitPlan_eq,streamed_length]
    exact le_trans (by simp) (Nat.mul_le_mul_left _ he)
  unfold planWork
  omega

/-- Live integer registers of the table emitter: input counters, template
and output counters, the table stride and local key, the computed label and
alphabet size, and the three precomputed code constants. -/
noncomputable def registers (G : Grammar T N) (K n i j r : ℕ) (e : Entry) : List ℕ :=
  [n,i,j,r,(keys G).length,e.key,entryNumber (keys G).length i e,
    (entryLabel G n i e).val,alphabet G n,Code.digits (alphabet G n),
    Code.f (alphabet G n),Code.half (alphabet G n) K,Code.ell (alphabet G n) K]

noncomputable def liveConstant (G : Grammar T N) (K L : ℕ) : ℕ :=
  L+2*(keys G).length+
    3*(2*(9*K+13)*(28+4*Nat.clog 2 ((keys G).length+2))+1)+10

theorem register_count (G : Grammar T N) (K n i j r : ℕ) (e : Entry) :
    (registers G K n i j r e).length=13 := rfl

theorem entry_key_le (G : Grammar T N) (c : Col N) :
    (entry G c).key≤(keys G).length := List.idxOf_le_length

theorem registers_bounded (G : Grammar T N) (K L n i j r : ℕ) (e : Entry)
    (hi : i≤n) (hj : j≤L) (hr : r≤Code.ell (alphabet G n) K)
    (he : e.key≤(keys G).length) :
    ∀ z∈registers G K n i j r e,z≤liveConstant G K L*(n+2) := by
  let d := keys G |>.length
  let b := 2*(9*K+13)*(28+4*Nat.clog 2 (d+2))+1
  have hlog:Nat.clog 2 (n+2)≤n+2 := Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  have hell:=ell_linear_log_bound G K n
  change Code.ell (alphabet G n) K≤b*(Nat.clog 2 (n+2)+1) at hell
  have he':Code.ell (alphabet G n) K≤3*b*(n+2) := by nlinarith
  have hnum : entryNumber d i e≤d*(n+2) := by
    unfold entryNumber
    change e.key≤d at he
    split_ifs <;> nlinarith
  have ha : alphabet G n≤(d+1)*(n+2) := by unfold alphabet;change (n+1)*d+1≤_;nlinarith
  have hval : (entryLabel G n i e).val≤alphabet G n := Nat.le_of_lt (entryLabel G n i e).isLt
  have hd : Code.digits (alphabet G n) ≤ Code.f (alphabet G n) := by simp [Code.f];omega
  have hf : Code.f (alphabet G n)≤Code.half (alphabet G n) K := by
    unfold Code.half; nlinarith
  have hh : Code.half (alphabet G n) K≤Code.ell (alphabet G n) K := by unfold Code.ell;omega
  intro z hz
  change z∈[n,i,j,r,d,e.key,entryNumber d i e,(entryLabel G n i e).val,alphabet G n,
    Code.digits (alphabet G n),Code.f (alphabet G n),Code.half (alphabet G n) K,Code.ell (alphabet G n) K] at hz
  let C:=L+2*d+3*b+10
  change z≤C*(n+2)
  have hU1 : n+2≤C*(n+2) := by
    simpa using Nat.mul_le_mul_right (n+2) (show 1≤C from by dsimp [C];omega)
  have hUL : L≤C*(n+2) := by
    apply le_trans (b:=L*(n+2))
    · nlinarith
    · apply Nat.mul_le_mul_right
      dsimp [C];omega
  have hUd : d*(n+2)≤C*(n+2) := Nat.mul_le_mul_right _ (by dsimp [C];omega)
  have hUd0 : d≤d*(n+2) := by nlinarith
  have hUa : (d+1)*(n+2)≤C*(n+2) := Nat.mul_le_mul_right _ (by dsimp [C];omega)
  have hUb : 3*b*(n+2)≤C*(n+2) := Nat.mul_le_mul_right _ (by dsimp [C];omega)
  change e.key≤d at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem register_bits_bound (G : Grammar T N) (K L n i j r : ℕ) (e : Entry)
    (hi : i≤n) (hj : j≤L) (hr : r≤Code.ell (alphabet G n) K)
    (he : e.key≤(keys G).length) :
    ∀ z∈registers G K n i j r e,
      Nat.clog 2 (z+1)≤Nat.clog 2 (n+2)+Nat.clog 2 (liveConstant G K L+1) := by
  intro z hz
  have h:=registers_bounded G K L n i j r e hi hj hr he z hz
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have h1:=Nat.le_pow_clog (by decide : 1<2) (n+2)
  have h2:=Nat.le_pow_clog (by decide : 1<2) (liveConstant G K L+1)
  apply le_trans (b:=(n+2)*(liveConstant G K L+1))
  · nlinarith
  · exact Nat.mul_le_mul h1 h2

/-- Complete explicit machine-readable table representation and size/work
bounds of the streaming proof. This is an arithmetic word-operation model,
with constant-table access and the code-letter expression as primitive
operations; it does not assert a separate Turing machine implementation. -/
theorem streaming_package (G : Grammar T N) (hNF : G.NormalForm) (L : ℕ)
    (hL : ∀ a i,(group G i a).length≤L) (x : List T) :
    (Win (emitPlan G (4*L+6) x) ↔ Clickomania.Accepts G x) ∧
    planWork G (4*L+6) x≤4*(emitPlan G (4*L+6) x).length ∧
    (emitPlan G (4*L+6) x).length≤
      ((L+2)*(2*(9*(4*L+6)+13)*(28+4*Nat.clog 2 ((keys G).length+2))+1))*
        (x.length+1)*(Nat.clog 2 (x.length+2)+1) := by
  refine ⟨?_,plan_linear_work _ _ _,?_⟩
  · rw [emitPlan_eq];exact streamed_win G hNF L hL x
  · rw [emitPlan_eq];exact streamed_length_bound G L _ hL x

/-- Every finite-alphabet CFG admits the explicit fixed-table streaming
reduction, including the grammar-independent input length scan and the
grammar-dependent bounded template table. The empty input can be handled
once by a constant answer for the fixed grammar. -/
theorem every_CFG_streaming (g : ContextFreeGrammar T) :
    ∃ (N : Type) (G : Grammar T N) (dec : DecidableEq N) (L : ℕ),
      G.NormalForm ∧ (∀ a i,(group G i a).length≤L) ∧
      ∀ w : List T, w≠[] →
        ((Win (@emitPlan T N _ dec G (4*L+6) w) ↔ w∈g.language) ∧
        @planWork T N _ dec G (4*L+6) w ≤ 4*(@emitPlan T N _ dec G (4*L+6) w).length ∧
        (@emitPlan T N _ dec G (4*L+6) w).length≤
          ((L+2)*(2*(9*(4*L+6)+13)*(28+4*Nat.clog 2 ((keys G).length+2))+1))*
            (w.length+1)*(Nat.clog 2 (w.length+2)+1)) := by
  obtain ⟨N,G,dec,L,hNF,hL,ha,_⟩:=ClickomaniaQuantitative.complete_grammar_reduction g
  letI:=dec
  refine ⟨N,G,dec,L,hNF,hL,?_⟩
  intro w hw
  obtain ⟨hwin,hwk,hlen⟩:=streaming_package G hNF L hL w
  exact ⟨hwin.trans ((ha w).trans (and_iff_right hw)),hwk,hlen⟩

end ClickomaniaStreaming

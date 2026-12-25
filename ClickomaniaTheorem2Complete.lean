module
public import ClickomaniaCompilerCost
public import ClickomaniaComplexityModel
public import ClickomaniaExponent
public import ClickomaniaRawBinary
public import ClickomaniaTableDP
@[expose] public section

/- Section assembled verbatim from ClickomaniaLOGCFL. -/
namespace ClickomaniaWordRAM
open List SameGame SameGame.Chain ClickomaniaStreaming
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def identityStream : Stream := .loop .len (.emit (.read (reg 0)))

theorem identityStream_eq (input : List ℕ) :
    identityStream.eval input []=input := by
  simp only [identityStream,Stream.eval,Expr.eval,reg,List.getElem?_cons_zero,Option.getD_some]
  rw [←List.flatMap_map _ (fun x=>[x]),List.flatMap_singleton']
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp [List.getElem?_eq_getElem hi']

def identityRealizer (k : ℕ) : LogRealizer (fun x : List (Fin k)=>x) :=
  streamRealizer identityStream (fun x=>identityStream_eq _)

theorem identityRealizer_time (k : ℕ) (x : List (Fin k)) :
    (identityRealizer k).toRealizer.time x=3+6*x.length := by
  simp [identityRealizer,streamRealizer,Realizer.time,Program.run,identityStream,Stream.work,Expr.work,
    Expr.eval,reg,encode,List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.mul_comm]

def winning (s : ℕ) : Language (Fin s) := Grammar.winners (Fin s)

theorem winning_LOGCFL (s : ℕ) : LOGCFL (winning s) := by
  refine ⟨s,Grammar.cfg (Fin s),fun x=>x,⟨identityRealizer s⟩,?_⟩
  intro x
  exact (Grammar.mem_iff_win x).symm

theorem singleton_not_win {α : Type} (a : α) : ¬Win [a] := by
  intro h
  have p:=Grammar.parse h
  have hlen (w:List α) (q:Grammar.Parse w) : w.length≠1 := by
    cases q <;> simp <;> omega
  exact hlen [a] p rfl

/-- The empty input is decided once at grammar compilation. This does not
ask an oracle at execution time: the program contains a single fixed bit. -/
noncomputable def totalEncoding (g : ContextFreeGrammar (Fin k))
    (G : Grammar (Fin k) N) [DecidableEq N] (K : ℕ) (x : List (Fin k)) : List (Fin 3) := by
  classical
  exact if x=[] then (if ([] : List (Fin k))∈g.language then [] else [0]) else emitPlan G K x

noncomputable def totalCompile (g : ContextFreeGrammar (Fin k))
    (G : Grammar (Fin k) N) [DecidableEq N] (K : ℕ) : Stream := by
  classical
  exact .choose .len (compileGrammar G K)
    (if ([] : List (Fin k))∈g.language then .skip else .emit (lit 0))

theorem totalCompile_eq (g : ContextFreeGrammar (Fin k))
    (G : Grammar (Fin k) N) [DecidableEq N] (K : ℕ) (x : List (Fin k)) :
    (totalCompile g G K).eval (encode x) []=encode (totalEncoding g G K x) := by
  classical
  cases x with
  | nil =>
    by_cases h:([] : List (Fin k))∈g.language <;>
      simp [totalCompile,totalEncoding,Stream.eval,Expr.eval,lit,encode,h]
  | cons a x =>
    simp only [totalCompile,totalEncoding,List.cons_ne_nil,if_false,Stream.eval,Expr.eval,encode,
      List.length_map,List.length_cons,Nat.add_one_ne_zero]
    exact grammar_output _ _ _

theorem totalEncoding_correct (g : ContextFreeGrammar (Fin k))
    (G : Grammar (Fin k) N) [DecidableEq N] (L : ℕ)
    (hNF:G.NormalForm) (hL:∀ a i,(group G i a).length≤L)
    (haccept:∀ w,Clickomania.Accepts G w ↔ w≠[] ∧ w∈g.language)
    (x : List (Fin k)) :
    Win (totalEncoding g G (4*L+6) x) ↔ x∈g.language := by
  classical
  by_cases h:x=[]
  · subst x
    by_cases he:([] : List (Fin k))∈g.language
    · simp [totalEncoding,he];exact Win.nil
    · simp [totalEncoding,he,singleton_not_win]
  · rw [totalEncoding,if_neg h,emitPlan_eq,streamed_win G hNF L hL,haccept]
    simp [h]

theorem CFG_reduces_three (g : ContextFreeGrammar (Fin k)) :
    LogReduction g.language (winning 3) := by
  obtain ⟨N,G,dec,L,hNF,hL,hacc,_⟩:=ClickomaniaQuantitative.complete_grammar_reduction g
  letI:=dec
  refine ⟨totalEncoding g G (4*L+6),⟨streamRealizer (totalCompile g G (4*L+6))
      (totalCompile_eq g G (4*L+6))⟩,fun x=>?_⟩
  exact (totalEncoding_correct g G L hNF hL hacc x).symm

def embedColor {s : ℕ} (hs:3≤s) (a : Fin 3) : Fin s :=
  ⟨a.val,a.isLt.trans_le hs⟩

theorem embedColor_inj {s : ℕ} (hs:3≤s) : Function.Injective (embedColor hs) := by
  intro a b h
  apply Fin.ext
  exact congrArg (Fin.val : Fin s→ℕ) h

def embedWord {s : ℕ} (hs:3≤s) (w : List (Fin 3)) : List (Fin s) := w.map (embedColor hs)

theorem embedWord_win {s : ℕ} (hs:3≤s) (x : List (Fin 3)) :
    Win (embedWord hs x) ↔ Win x :=
  Clickomania.win_map_iff (fun a _ b _ he=>embedColor_inj hs he)

def embedRealizer {s : ℕ} (hs:3≤s) : LogRealizer (embedWord hs) :=
  streamRealizer identityStream (fun x=>by rw [identityStream_eq]; simp [embedWord,encode,embedColor,Function.comp_def])

theorem three_reduces_fixed {s : ℕ} (hs:3≤s) :
    LogReduction (winning 3) (winning s) :=
  ⟨embedWord hs,⟨embedRealizer hs⟩,fun x=>(embedWord_win hs x).symm⟩

/-- The fixed-alphabet part of Theorem 2, with explicit finite executable
machine witnesses for the reductions and deterministic replay composition. -/
theorem fixed_LOGCFL_complete {s : ℕ} (hs:3≤s) :
    LOGCFL (winning s) ∧ ∀ k (L : Language (Fin k)),
      LOGCFL L → LogReduction L (winning s) := by
  refine ⟨winning_LOGCFL s,?_⟩
  intro k L h
  obtain ⟨l,g,hg⟩:=h
  exact hg.trans ((CFG_reduces_three g).trans (three_reduces_fixed hs))

/-- Relabel a context-free grammar along any finite alphabet bijection. -/
def mapSym (e : A→B) : Symbol A N→Symbol B N
  | .terminal a => .terminal (e a)
  | .nonterminal n => .nonterminal n

def mapRule (e : A→B) (r : ContextFreeRule A N) : ContextFreeRule B N :=
  ⟨r.input,r.output.map (mapSym e)⟩

noncomputable def mapCFG (e : A→B) (g : ContextFreeGrammar A) : ContextFreeGrammar B := by
  classical
  exact ⟨g.NT,g.initial,g.rules.image (mapRule e)⟩

theorem map_rewrite (e:A→B) {r:ContextFreeRule A N} {u v:List (Symbol A N)}
    (h:r.Rewrites u v) : (mapRule e r).Rewrites (u.map (mapSym e)) (v.map (mapSym e)) := by
  induction h with
  | head s =>
    simpa [mapRule,mapSym,List.map_append] using
      (ContextFreeRule.Rewrites.head (r:=mapRule e r) (s.map (mapSym e)))
  | cons x _ ih => exact .cons (mapSym e x) ih

theorem map_derives (e:A→B) {g:ContextFreeGrammar A} {u v:List (Symbol A g.NT)}
    (h:g.Derives u v) : (mapCFG e g).Derives (u.map (mapSym e)) (v.map (mapSym e)) := by
  classical
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h h' ih =>
    obtain ⟨r,hr,hw⟩:=h'
    have hm : mapRule e r∈(mapCFG e g).rules := by
      change mapRule e r∈g.rules.image (mapRule e)
      exact Finset.mem_image.mpr ⟨r,hr,rfl⟩
    exact .tail ih ⟨mapRule e r,hm,map_rewrite e hw⟩

theorem map_language (e:A→B) {g:ContextFreeGrammar A} {w:List A}
    (h:w∈g.language) : w.map e∈(mapCFG e g).language := by
  rw [ContextFreeGrammar.mem_language_iff]
  have hh := map_derives e ((ContextFreeGrammar.mem_language_iff _ _).mp h)
  have hl : ([Symbol.nonterminal g.initial] : List (Symbol A g.NT)).map (mapSym e) =
      [Symbol.nonterminal (mapCFG e g).initial] := rfl
  have hr : (w.map (Symbol.terminal : A→Symbol A g.NT)).map (mapSym e)=
      (w.map e).map Symbol.terminal := by simp [List.map_map,Function.comp_def,mapSym]
  rw [hl,hr] at hh
  exact hh

theorem mapRule_inverse (e:A≃B) (r:ContextFreeRule A N) :
    mapRule e.symm (mapRule e r)=r := by
  cases r with
  | mk n out =>
    simp only [mapRule]
    congr 1
    rw [List.map_map]
    have he : (mapSym e.symm ∘ mapSym e : Symbol A N→Symbol A N)=id := by
      funext a
      cases a <;> simp [mapSym]
    rw [he,List.map_id]

theorem mapCFG_inverse (e:A≃B) (g:ContextFreeGrammar A) :
    mapCFG e.symm (mapCFG e g)=g := by
  classical
  cases g with
  | mk NT init rules =>
    simp only [mapCFG]
    congr 1
    change Finset.image (mapRule e.symm) (Finset.image (mapRule e) rules)=rules
    rw [Finset.image_image]
    have he : (mapRule e.symm ∘ mapRule e : ContextFreeRule A NT→ContextFreeRule A NT)=id := by
      funext r; exact mapRule_inverse e r
    rw [he,Finset.image_id]

theorem map_language_iff (e:A≃B) (g:ContextFreeGrammar A) (w:List A) :
    w.map e∈(mapCFG e g).language ↔ w∈g.language := by
  constructor
  · intro h
    have h1:=map_language e.symm h
    rw [mapCFG_inverse e g] at h1
    simpa [List.map_map,Function.comp_def] using h1
  · exact map_language e

end ClickomaniaWordRAM


/- Section assembled verbatim from ClickomaniaTimeExponent. -/
namespace ClickomaniaWordRAM
open List Real SameGame SameGame.Chain ClickomaniaStreaming
set_option maxHeartbeats 1200000

noncomputable def decision (L : Language (Fin k)) (x : List (Fin k)) : List (Fin 2) := by
  classical
  exact if x∈L then [1] else [0]

/-- The same word-RAM model is used for each language. Replacing n by n+2
only avoids the two finite small input lengths; the power exponent is
unchanged. The witness is an actual RAM program with proved correctness and
logarithmic word size, not an asserted time function. -/
def HasTime (L : Language (Fin k)) (c : ℝ) : Prop :=
  1≤c ∧ ∃ r : Realizer (decision L),∃ C>0,∀ x,
    (r.time x:ℝ)≤C*((x.length:ℝ)+2)^c

def TimeSet (L : Language (Fin k)) : Set ℝ := {c | HasTime L c}

noncomputable def timeExponent (L : Language (Fin k)) : ℝ := sInf (TimeSet L)

def CFLTimes : Set ℝ :=
  {c | 1≤c ∧ ∀ k (g : ContextFreeGrammar (Fin k)),HasTime g.language c}

noncomputable def gamma : ℝ := sInf CFLTimes

def QuasiLinear {f : List (Fin k)→List (Fin l)} (r : Realizer f) : Prop :=
  ∃ C>0,∀ x,(r.time x:ℝ)≤C*ClickomaniaExponent.envelope (x.length+2)

def LinearTime {f : List (Fin k)→List (Fin l)} (r : Realizer f) : Prop :=
  ∃ C>0,∀ x,(r.time x:ℝ)≤C*((x.length:ℝ)+2)

theorem decision_comp {L : Language (Fin k)} {K : Language (Fin l)}
    {f : List (Fin k)→List (Fin l)} (h:∀ x,x∈L ↔ f x∈K) :
    decision K ∘ f=decision L := by
  classical
  funext x
  simp [decision,Function.comp_def,h x]

theorem Realizer.congr_time {f g : List (Fin k)→List (Fin l)}
    (r:Realizer f) (h:f=g) (x : List (Fin k)) :
    (h ▸ r).time x=r.time x := by subst g;rfl

theorem envelope_ge_one (n : ℕ) : 1≤ClickomaniaExponent.envelope n := by
  unfold ClickomaniaExponent.envelope
  have hn : 0≤(n:ℝ) := by positivity
  have hh : 0≤(Nat.clog 2 (n+2):ℝ) := by positivity
  nlinarith

theorem rpow_ge_self (x c : ℝ) (hx:1≤x) (hc:1≤c) : x≤x^c := by
  simpa using Real.rpow_le_rpow_of_exponent_le hx hc

/-- A quasi-linear reduction changes a polynomial exponent by at most any
prescribed positive eta. Buffering is explicitly charged, rather than
charged as a unit-time composition oracle. -/
theorem quasi_transfer {L : Language (Fin k)} {K : Language (Fin l)}
    {f : List (Fin k)→List (Fin l)} (a:LogRealizer f)
    (hq:QuasiLinear a.toRealizer) (hf:∀ x,x∈L↔f x∈K)
    {c eta:ℝ} (he:0<eta) (hc:HasTime K c) : HasTime L (c+eta) := by
  obtain ⟨hc,b,D,hD,hb⟩:=hc
  obtain ⟨C,hC,ha⟩:=hq
  obtain ⟨E,hE,hpower⟩:=ClickomaniaExponent.quasilinear_power_bound c eta hc he
  let q:=bufferedRealizer a.toRealizer b a.timePoly
  have hq' : decision K ∘ f=decision L := decision_comp hf
  let r : Realizer (decision L) := hq' ▸ q
  refine ⟨by linarith,r,(3*C+3+D*(C+2)^c)*E,by positivity,?_⟩
  intro x
  let U:=ClickomaniaExponent.envelope (x.length+2)
  have hU:1≤U:=envelope_ge_one _
  have hUp:U≤U^c:=rpow_ge_self U c hU hc
  have hU1:1≤U^c:=hU.trans hUp
  have htime:(a.toRealizer.time x:ℝ)≤C*U:=ha x
  have hm:((f x).length:ℝ)+2≤(C+2)*U := by
    have hh:((f x).length:ℝ)≤a.toRealizer.time x := by
      exact_mod_cast a.toRealizer.length_le_time x
    nlinarith
  have htt:=hb (f x)
  have hpp : (((f x).length:ℝ)+2)^c≤((C+2)*U)^c :=
    Real.rpow_le_rpow (by positivity) hm (by linarith)
  rw [Real.mul_rpow (by positivity) (by linarith)] at hpp
  have hqp:(r.time x:ℝ)=3*(a.toRealizer.time x:ℝ)+3+b.time (f x) := by
    rw [Realizer.congr_time q hq',buffered_time]
    push_cast;rfl
  have hmain : (r.time x:ℝ) ≤ (3*C+3+D*(C+2)^c)*U^c := by
    rw [hqp]
    have h1 := mul_le_mul_of_nonneg_left hUp (by positivity : 0≤3*C)
    have h2 := mul_le_mul_of_nonneg_left hU1 (by norm_num : (0:ℝ)≤3)
    have h3 := mul_le_mul_of_nonneg_left hpp (le_of_lt hD)
    nlinarith
  have hpow := hpower (x.length+2) (by omega)
  push_cast at hpow
  exact hmain.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow (by positivity))

/-- Linear preprocessing preserves the exponent without any loss. -/
theorem linear_transfer {L : Language (Fin k)} {K : Language (Fin l)}
    {f : List (Fin k)→List (Fin l)} (a:LogRealizer f)
    (hq:LinearTime a.toRealizer) (hf:∀ x,x∈L↔f x∈K)
    {c:ℝ} (hc:HasTime K c) : HasTime L c := by
  obtain ⟨hc,b,D,hD,hb⟩:=hc
  obtain ⟨C,hC,ha⟩:=hq
  let q:=bufferedRealizer a.toRealizer b a.timePoly
  have hq' : decision K ∘ f=decision L := decision_comp hf
  let r : Realizer (decision L) := hq' ▸ q
  refine ⟨hc,r,3*C+3+D*(C+2)^c,by positivity,?_⟩
  intro x
  let U:ℝ:=(x.length:ℝ)+2
  have hU:1≤U:=by
    dsimp [U]
    have h:(0:ℝ)≤x.length:=by positivity
    linarith
  have hUp:U≤U^c:=rpow_ge_self U c hU hc
  have hU1:1≤U^c:=hU.trans hUp
  have htime:(a.toRealizer.time x:ℝ)≤C*U:=ha x
  have hm:((f x).length:ℝ)+2≤(C+2)*U := by
    have hh:((f x).length:ℝ)≤a.toRealizer.time x := by
      exact_mod_cast a.toRealizer.length_le_time x
    nlinarith
  have htt:=hb (f x)
  have hpp : (((f x).length:ℝ)+2)^c≤((C+2)*U)^c :=
    Real.rpow_le_rpow (by positivity) hm (by linarith)
  rw [Real.mul_rpow (by positivity) (by linarith)] at hpp
  have hqp:(r.time x:ℝ)=3*(a.toRealizer.time x:ℝ)+3+b.time (f x) := by
    rw [Realizer.congr_time q hq',buffered_time]
    push_cast;rfl
  change (r.time x:ℝ)≤(3*C+3+D*(C+2)^c)*U^c
  rw [hqp]
  have h1:=mul_le_mul_of_nonneg_left hUp (by positivity : 0≤3*C)
  have h2:=mul_le_mul_of_nonneg_left hU1 (by norm_num : (0:ℝ)≤3)
  have h3:=mul_le_mul_of_nonneg_left hpp (le_of_lt hD)
  nlinarith

theorem totalCompile_quasi (g : ContextFreeGrammar (Fin k))
    (G : Grammar (Fin k) N) [DecidableEq N] (L : ℕ)
    (hL:∀ a i,(group G i a).length≤L) :
    QuasiLinear (streamRealizer (totalCompile g G (4*L+6))
      (totalCompile_eq g G (4*L+6))).toRealizer := by
  classical
  obtain ⟨A,hA⟩:=grammar_work_bound G (4*L+6)
  let B:ℕ:=(L+2)*(2*(9*(4*L+6)+13)*(28+4*Nat.clog 2 ((keys G).length+2))+1)
  refine ⟨(A*B+4:ℕ),by positivity,fun x=>?_⟩
  have hlen : (emitPlan G (4*L+6) x).length≤B*(x.length+1)*(Nat.clog 2 (x.length+2)+1) := by
    rw [emitPlan_eq];exact streamed_length_bound G L _ hL x
  have hwork:=hA x
  let U:=ClickomaniaExponent.envelope (x.length+2)
  have hU:1≤U:=envelope_ge_one _
  have hNat : x.length+1≤x.length+2+1 := by omega
  have hlog:=Nat.clog_mono_right 2 (show x.length+2≤x.length+2+2 by omega)
  have henv : ((x.length+1:ℕ):ℝ)*((Nat.clog 2 (x.length+2)+1:ℕ):ℝ)≤U := by
    unfold U ClickomaniaExponent.envelope
    push_cast
    exact mul_le_mul (by linarith) (by exact_mod_cast Nat.add_le_add_right hlog 1) (by positivity) (by positivity)
  have bound : (compileGrammar G (4*L+6)).work (encode x) []≤
      A*(B*(x.length+1)*(Nat.clog 2 (x.length+2)+1)) :=
    hwork.trans (Nat.mul_le_mul_left _ hlen)
  change ((totalCompile g G (4*L+6)).work (encode x) []:ℝ)≤_
  by_cases h:x=[]
  · subst x
    by_cases he:([] : List (Fin k))∈g.language <;>
      simp [totalCompile,Stream.work,Expr.work,Expr.eval,encode,lit,he,U,ClickomaniaExponent.envelope] <;>
      nlinarith [show 0≤(A:ℝ)*B by positivity]
  · have hn:(encode x).length≠0 := by simp [encode,h]
    simp only [totalCompile,Stream.work,Expr.work,Expr.eval,hn,if_false]
    have hh : ((compileGrammar G (4*L+6)).work (encode x) []:ℝ)≤
        (A:ℝ)*B*(x.length+1)*(Nat.clog 2 (x.length+2)+1) := by
      exact_mod_cast (show _≤A*B*(x.length+1)*(Nat.clog 2 (x.length+2)+1) by simpa [Nat.mul_assoc] using bound)
    push_cast at hh ⊢
    change _≤((A:ℝ)*B+4)*U
    push_cast at henv
    have hp := mul_le_mul_of_nonneg_left henv (show 0≤(A:ℝ)*B by positivity)
    nlinarith

theorem CFG_quasi_fixed (g : ContextFreeGrammar (Fin k)) {s : ℕ} (hs:3≤s) :
    ∃ f : List (Fin k)→List (Fin s),∃ r:LogRealizer f,
      QuasiLinear r.toRealizer ∧ ∀ x,x∈g.language↔f x∈winning s := by
  obtain ⟨N,G,dec,L,hNF,hL,hacc,_⟩:=ClickomaniaQuantitative.complete_grammar_reduction g
  letI:=dec
  let f:=embedWord hs ∘ totalEncoding g G (4*L+6)
  have he : ∀ x,(totalCompile g G (4*L+6)).eval (encode x) []=encode (f x) := by
    intro x
    rw [totalCompile_eq]
    simp [f,embedWord,encode,embedColor,Function.comp_def]
  refine ⟨f,streamRealizer (totalCompile g G (4*L+6)) he,?_ ,?_⟩
  · exact totalCompile_quasi g G L hL
  · intro x
    exact (totalEncoding_correct g G L hNF hL hacc x).symm.trans (embedWord_win hs _).symm

theorem TimeSet_bdd (L : Language (Fin k)) : BddBelow (TimeSet L) :=
  ⟨1,fun _ h=>h.1⟩
theorem CFLTimes_bdd : BddBelow CFLTimes :=
  ⟨1,fun _ h=>h.1⟩

/-- Abstract infimum transfer does not silently assume the desired
time-exponent theorem. Even if both admissible sets are empty, their
(real-order) infima coincide. Otherwise use positive exponent loss. -/
theorem infimum_of_shift {A B : Set ℝ} (hA:BddBelow A) (hB:BddBelow B)
    (hsub:A⊆B) (hshift:∀ c∈B,∀ eta>0,c+eta∈A) : sInf A=sInf B := by
  by_cases hne:B.Nonempty
  · obtain ⟨b,hb⟩:=hne
    have ha:A.Nonempty := ⟨b+1,hshift b hb 1 (by norm_num)⟩
    apply le_antisymm
    · apply le_csInf ⟨b,hb⟩
      intro c hc
      by_contra hh
      let eta:ℝ:=(sInf A-c)/2
      have he:0<eta:=by dsimp [eta];linarith
      have ht:=csInf_le hA (hshift c hc eta he)
      dsimp [eta] at ht
      linarith
    · exact le_csInf ha (fun c hc=>csInf_le hB (hsub hc))
  · have hb:B=∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have ha:A=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun c hc=>by have hh:=hsub hc;simpa [hb] using hh)
    rw [ha,hb]

/-- Exact common infimum for every fixed alphabet with at least three
colors, in the explicitly defined deterministic logarithmic-word RAM. -/
theorem fixed_timeExponent {s : ℕ} (hs:3≤s) : timeExponent (winning s)=gamma := by
  unfold timeExponent gamma
  symm
  apply infimum_of_shift CFLTimes_bdd (TimeSet_bdd (winning s))
  · intro c hc
    have hh:=hc.2 s (Grammar.cfg (Fin s))
    simpa [TimeSet,winning,Grammar.language] using hh
  · intro c hc eta he
    refine ⟨by have h:=hc.1;linarith,?_⟩
    intro k g
    obtain ⟨f,r,hq,hf⟩:=CFG_quasi_fixed g hs
    exact quasi_transfer r hq hf he hc

end ClickomaniaWordRAM


/- Section assembled verbatim from ClickomaniaBinaryComplexity. -/
namespace ClickomaniaWordRAM
open List SameGame ClickomaniaBinaryNames
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def tokEquiv : Tok≃Fin 4 where
  toFun
    | .bit false => 0
    | .bit true => 1
    | .dollar => 2
    | .hash => 3
  invFun a := if a=0 then .bit false else if a=1 then .bit true else if a=2 then .dollar else .hash
  left_inv := by intro a;cases a with
    | bit b => cases b <;> rfl
    | hash => rfl
    | dollar => rfl
  right_inv := by intro a;fin_cases a <;> rfl

noncomputable def binaryTarget : ContextFreeGrammar (Fin 4) :=
  mapCFG tokEquiv ClickomaniaBinaryNames.cfg

def natSymbol (n : ℕ) : Fin 4 := ⟨n%4,Nat.mod_lt _ (by decide)⟩

def expandRawWord (x : List (Fin 3)) : List (Fin 4) :=
  (pointerExpand (encode x) 0 x.length).map natSymbol

theorem expandRawWord_output (x : List (Fin 3)) :
    encode (expandRawWord x)=rawExpand (encode x) := by
  unfold expandRawWord
  have he : x.length=(encode x).length := by simp [encode]
  rw [he,pointerExpand_start]
  unfold encode
  rw [List.map_map]
  symm
  calc
    rawExpand (x.map Fin.val) = (rawExpand (x.map Fin.val)).map id := (List.map_id _).symm
    _ = _ := by
      symm
      apply List.map_congr_left
      intro v hv
      have hh:=rawExpand_small (encode x) v hv
      simp [Function.comp_def,natSymbol,Nat.mod_eq_of_lt hh]

def binaryWinning : Language (Fin 3) :=
  {x | ∃ w : List (List Bool), (∀ u∈w,u≠[]) ∧ rawNames w=encode x ∧ Win w}

theorem tokBits_code (u : List Bool) :
    (bits u).map (fun t=>(tokEquiv t).val)=rawBits u := by
  unfold bits rawBits
  rw [List.map_map]
  apply List.map_congr_left
  intro b hb
  cases b <;> rfl

theorem expandedNames_code (w : List (List Bool)) :
    encode ((expand w).map tokEquiv)=expandedNames w := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    simp only [expand,List.map_cons,encode_cons,rawTile,symmetricTile,List.map_append,encode,
      List.map_map,Function.comp_def,expandedNames,List.flatMap_cons]
    have hu := tokBits_code u
    have hur : (bits u.reverse).map (fun t=>(tokEquiv t).val)=(rawBits u).reverse := by
      rw [tokBits_code]
      simp [rawBits,List.map_reverse]
    have hh:(tokEquiv Tok.hash).val=3 := rfl
    have hd:(tokEquiv Tok.dollar).val=2 := rfl
    simp only [List.map_nil,hh,hd] 
    rw [hur,hu]
    simp only [encode,expand,List.map_map,Function.comp_def,expandedNames] at ih
    rw [ih]


theorem encode_injective (k : ℕ) : Function.Injective (encode (k:=k)) :=
  List.map_injective_iff.mpr Fin.val_injective

theorem expansion_valid (x : List (Fin 3)) (w : List (List Bool))
    (hw:∀ u∈w,u≠[]) (he:rawNames w=encode x) :
    expandRawWord x=(expand w).map tokEquiv := by
  apply encode_injective 4
  rw [expandRawWord_output,←he,rawExpand_correct w hw,expandedNames_code]

theorem encodeTiles_end (ts : List Tile) :
    encodeTiles ts=[] ∨ (encodeTiles ts).getLast?=some Tok.dollar := by
  induction ts with
  | nil => exact .inl rfl
  | cons t ts ih =>
    right
    rw [encode_cons]
    rcases ih with he|hl
    · simp [he,rawTile,List.getLast?_append]
      rw [List.getLast?_cons]; simp [List.getLast?_append]
    · simp [List.getLast?_append,hl]

theorem cfg_end (w : List Tok) (hw:w∈ClickomaniaBinaryNames.cfg.language) :
    w=[] ∨ w.getLast?=some Tok.dollar := by
  rw [ClickomaniaPumping.PTree.language] at hw
  obtain ⟨i,n,t⟩:=hw
  have h:=treeSound t
  change ∃ ts,TileParse ts ∧ w=encodeTiles ts at h
  obtain ⟨ts,ht,rfl⟩:=h
  exact encodeTiles_end ts

theorem binaryTarget_end (w : List (Fin 4)) (hw:w∈binaryTarget.language) :
    encode w=[] ∨ (encode w).getLast?=some 2 := by
  let v:=w.map tokEquiv.symm
  have hv:v.map tokEquiv=w := by simp [v,List.map_map,Function.comp_def]
  have h:(v.map tokEquiv)∈(mapCFG tokEquiv ClickomaniaBinaryNames.cfg).language := by
    rw [hv];exact hw
  have h1: v∈ClickomaniaBinaryNames.cfg.language := (map_language_iff tokEquiv _ _).mp h
  have h2:=cfg_end v h1
  rw [←hv]
  rcases h2 with he|hl
  · simp [he,encode]
  · right
    simp [encode,List.map_map,List.getLast?_map,Function.comp_def,hl,tokEquiv]

theorem binaryExpansion_iff (x : List (Fin 3)) :
    expandRawWord x∈binaryTarget.language ↔ x∈binaryWinning := by
  constructor
  · intro hx
    rcases rawExpand_valid_or_hash (encode x) with ⟨w,hw,he⟩|⟨pre,hpre⟩
    · refine ⟨w,hw,he,?_⟩
      rw [expansion_valid x w hw he] at hx
      exact (cfg_equiv w).mp ((map_language_iff tokEquiv _ _).mp hx)
    · have he:=binaryTarget_end _ hx
      rw [expandRawWord_output,hpre] at he
      simp at he
  · rintro ⟨w,hw,he,hh⟩
    rw [expansion_valid x w hw he]
    exact (map_language_iff tokEquiv _ _).mpr ((cfg_equiv w).mpr hh)

/-- The pointer scanner operates on the raw bit-and-delimiter word and
emits the expanded four-token word. Both malformed and empty inputs have
specified behavior. -/
def binaryExpansionRealizer : LogRealizer expandRawWord where
  code:=.binaryNames
  correct:=by
    intro x
    refine ⟨?_,rfl⟩
    change pointerExpand (encode x) 0 (encode x).length = encode (expandRawWord x)
    rw [pointerExpand_start,expandRawWord_output]
  width:=by
    apply AtMostPoly.mono ((AtMostPoly.base 3).add (AtMostPoly.const 3 2))
    intro x
    simp [Program.run,encode]
  timePoly:=by
    apply AtMostPoly.mono ((AtMostPoly.const 3 60).mul (AtMostPoly.base 3))
    intro x
    change rawWork (encode x)≤60*(x.length+2)
    have h:=rawWork_linear (encode x)
    simp only [encode,List.length_map] at h ⊢
    omega
  constantWords:=⟨20,fun _=>le_rfl⟩

theorem binaryExpansion_linear : LinearTime binaryExpansionRealizer.toRealizer := by
  refine ⟨60,by norm_num,fun x=>?_⟩
  change (rawWork (encode x):ℝ)≤_
  have h:=rawWork_linear (encode x)
  simp [encode] at h
  have hh:(rawWork (encode x):ℝ)≤60*((x.length:ℝ)+1) := by exact_mod_cast h
  linarith

theorem binary_LOGCFL : LOGCFL binaryWinning :=
  ⟨4,binaryTarget,expandRawWord,⟨binaryExpansionRealizer⟩,fun x=>(binaryExpansion_iff x).symm⟩

/-- Three distinct nonempty fixed binary names for the three colors. -/
def nameCode (a : Fin 3) : List Bool :=
  if a=0 then [false] else if a=1 then [true] else [false,false]

theorem nameCode_inj : Function.Injective nameCode := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [nameCode] at h ⊢

def nameTokens (a : Fin 3) : List (Fin 3) :=
  if a=0 then [0,2] else if a=1 then [1,2] else [0,0,2]

def ternaryRaw (x : List (Fin 3)) : List (Fin 3) := x.flatMap nameTokens

theorem ternaryRaw_code (x : List (Fin 3)) :
    encode (ternaryRaw x)=rawNames (x.map nameCode) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [ternaryRaw,List.flatMap_cons,encode,List.map_append,rawNames,List.map_cons]
    have he : (nameTokens a).map Fin.val=rawBits (nameCode a)++[2] := by
      fin_cases a <;> rfl
    rw [he]
    exact congrArg (fun t=>(rawBits (nameCode a)++[2])++t) ih

theorem ternaryRaw_win (x : List (Fin 3)) :
    ternaryRaw x∈binaryWinning ↔ Win x := by
  have hw:∀ u∈x.map nameCode,u≠[] := by
    intro u hu;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hu
    fin_cases a <;> decide
  rw [←binaryExpansion_iff,expansion_valid _ _ hw (ternaryRaw_code x).symm]
  rw [show binaryTarget=mapCFG tokEquiv ClickomaniaBinaryNames.cfg from rfl,map_language_iff,cfg_equiv]
  exact Clickomania.win_map_iff (fun a _ b _ h=>nameCode_inj h)

def emitNameStream : Stream :=
  .choose (.read (reg 0) ≐ lit 0) (.seq (.emit (lit 0)) (.emit (lit 2)))
    (.choose (.read (reg 0) ≐ lit 1) (.seq (.emit (lit 1)) (.emit (lit 2)))
      (.seq (.emit (lit 0)) (.seq (.emit (lit 0)) (.emit (lit 2)))))

def nameStream : Stream := .loop .len emitNameStream

theorem emitNameStream_eval (input : List ℕ) (i : ℕ) :
    emitNameStream.eval input [i] =
      if input[i]?.getD 0=0 then [0,2] else
      if input[i]?.getD 0=1 then [1,2] else [0,0,2] := by
  simp [emitNameStream,Stream.eval,Expr.eval,Op.eval,lit,reg]

theorem nameStream_eval (x : List (Fin 3)) :
    nameStream.eval (encode x) []=encode (ternaryRaw x) := by
  simp only [nameStream,Stream.eval,Expr.eval,encode,List.length_map]
  have hread : (List.range x.length).map (fun i=>(x.map Fin.val)[i]?.getD 0)=x.map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have hix:i<x.length:=by simpa using hi'
    simp [List.getElem?_eq_getElem hix]
  have h1 : ((List.range x.length).flatMap (fun i=>emitNameStream.eval (x.map Fin.val) [i]))=
      ((List.range x.length).map (fun i=>(x.map Fin.val)[i]?.getD 0)).flatMap
        (fun a=>if a=0 then [0,2] else if a=1 then [1,2] else [0,0,2]) := by
    rw [List.flatMap_map]
    apply List.flatMap_congr
    intro i hi
    exact emitNameStream_eval (x.map Fin.val) i
  rw [h1,hread,List.flatMap_map]
  rw [ternaryRaw,List.map_flatMap]
  apply List.flatMap_congr
  intro a ha
  fin_cases a <;> rfl

def ternaryRawRealizer : LogRealizer ternaryRaw :=
  streamRealizer nameStream nameStream_eval

theorem emitNameStream_work (input : List ℕ) (i : ℕ) :
    emitNameStream.work input [i]≤20 := by
  simp [emitNameStream,Stream.work,Expr.work,lit,reg]
  split_ifs <;> decide

theorem ternaryRaw_linear : LinearTime ternaryRawRealizer.toRealizer := by
  refine ⟨24,by norm_num,fun x=>?_⟩
  change (nameStream.work (encode x) []:ℝ)≤_
  have hh:=sum_map_bound (List.range x.length)
    (fun i=>emitNameStream.work (encode x) [i]+3) 23
    (fun i hi=>Nat.add_le_add_right (emitNameStream_work (encode x) i) 3)
  simp only [List.length_range,encode] at hh
  have hbound : nameStream.work (encode x) []≤3+23*x.length := by
    simp only [nameStream,Stream.work,Expr.work,Expr.eval,encode,List.length_map]
    omega
  have he:(nameStream.work (encode x) []:ℝ)≤3+23*x.length := by exact_mod_cast hbound
  linarith

theorem three_reduces_binary : LogReduction (winning 3) binaryWinning :=
  ⟨ternaryRaw,⟨ternaryRawRealizer⟩,fun x=>(ternaryRaw_win x).symm⟩

/-- The unbounded binary-name part of Theorem 2, including malformed
encodings and actual bit-plus-delimiter input length. -/
theorem binary_LOGCFL_complete : LOGCFL binaryWinning ∧
    ∀ k (L : Language (Fin k)),LOGCFL L → LogReduction L binaryWinning := by
  refine ⟨binary_LOGCFL,fun k L h=>?_⟩
  exact ((fixed_LOGCFL_complete (by decide : 3≤3)).2 k L h).trans three_reduces_binary

theorem binary_timeExponent : timeExponent binaryWinning=gamma := by
  unfold timeExponent gamma
  symm
  apply infimum_of_shift CFLTimes_bdd (TimeSet_bdd binaryWinning)
  · intro c hc
    exact linear_transfer binaryExpansionRealizer binaryExpansion_linear
      (fun x=>(binaryExpansion_iff x).symm) (hc.2 4 binaryTarget)
  · intro c hc eta he
    have h3 : HasTime (winning 3) c := linear_transfer ternaryRawRealizer ternaryRaw_linear
      (fun x=>(ternaryRaw_win x).symm) hc
    refine ⟨by have h:=hc.1;linarith,?_⟩
    intro k g
    obtain ⟨f,r,hq,hf⟩:=CFG_quasi_fixed g (by decide : 3≤3)
    exact quasi_transfer r hq hf he h3

end ClickomaniaWordRAM


/- Section assembled verbatim from ClickomaniaComplexityFinite. -/
namespace ClickomaniaWordRAM
open List Real SameGame
set_option maxHeartbeats 1000000

/-- The paper's direct table algorithm, already separately proved correct
and resource-bounded in ClickomaniaTableDP, is an executable word-array
procedure in the same model used for the reductions. -/
noncomputable def intervalWinnerRealizer (k : ℕ) : Realizer (decision (winning k)) where
  code:=.intervalWinner
  correct:=by
    classical
    intro x
    have h:ClickomaniaInterval.decideWinner (encode x).toArray=true ↔ Win x :=
      (ClickomaniaInterval.decideWinner_correct _).trans (by
        simp only [List.toList_toArray,encode]
        exact Clickomania.win_map_iff (fun a _ b _ he=>Fin.val_injective he))
    refine ⟨?_,rfl⟩
    by_cases hx:Win x
    · have hh:=h.mpr hx
      have hc:x∈winning k:=hx
      change (if ClickomaniaInterval.decideWinner (encode x).toArray then [1] else [0])=
        encode (decision (winning k) x)
      rw [hh,decision,if_pos hc]
      rfl
    · have hh:ClickomaniaInterval.decideWinner (encode x).toArray=false := by
        have hn: ¬ClickomaniaInterval.decideWinner (encode x).toArray=true := fun he=>hx (h.mp he)
        cases hb:ClickomaniaInterval.decideWinner (encode x).toArray <;> simp_all
      have hc:x∉winning k:=hx
      change (if ClickomaniaInterval.decideWinner (encode x).toArray then [1] else [0])=
        encode (decision (winning k) x)
      rw [hh,decision,if_neg hc]
      rfl
  width:=by
    apply AtMostPoly.mono (((AtMostPoly.base k).mul (AtMostPoly.base k)).add (AtMostPoly.const k 4))
    intro x
    simp [Program.run,encode,pow_two]

theorem fixed_has_cubic (k : ℕ) : HasTime (winning k) 3 := by
  refine ⟨by norm_num,intervalWinnerRealizer k,128,by norm_num,fun x=>?_⟩
  let w:=(encode x).toArray
  have h: (ClickomaniaInterval.countedTable w w.size).2≤(w.size+1)^3 :=
    (ClickomaniaInterval.direct_resource_bound w).2.1
  have hw:w.size=x.length := by simp [w,encode]
  have hp:(w.size+1)^3≤(x.length+2)^3 := Nat.pow_le_pow_left (by omega) _
  have ht:(ClickomaniaInterval.countedTable w w.size).2≤(x.length+2)^3 := h.trans hp
  change (64*(ClickomaniaInterval.countedTable w w.size).2+64:ℕ)≤(128:ℝ)*((x.length:ℝ)+2)^ (3:ℝ)
  rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  have hu:64*(ClickomaniaInterval.countedTable w w.size).2+64≤128*(x.length+2)^3 := by
    have h1:1≤(x.length+2)^3 := by
      simpa using (Nat.pow_le_pow_left (show 1≤x.length+2 by omega) 3)
    omega
  exact_mod_cast hu

theorem CFLTimes_nonempty : CFLTimes.Nonempty := by
  refine ⟨4,by norm_num,?_⟩
  intro k g
  obtain ⟨f,r,hq,hf⟩:=CFG_quasi_fixed g (by decide : 3≤3)
  have h:=quasi_transfer r hq hf (by norm_num : (0:ℝ)<1) (fixed_has_cubic 3)
  norm_num at h
  exact h

theorem gamma_interval : 1≤gamma ∧ gamma≤3 := by
  constructor
  · exact le_csInf CFLTimes_nonempty (fun c hc=>hc.1)
  · rw [←fixed_timeExponent (by decide : 3≤3)]
    exact csInf_le (TimeSet_bdd (winning 3)) (fixed_has_cubic 3)

theorem binary_TimeSet_nonempty : (TimeSet binaryWinning).Nonempty := by
  obtain ⟨c,hc⟩:=CFLTimes_nonempty
  exact ⟨c,linear_transfer binaryExpansionRealizer binaryExpansion_linear
    (fun x=>(binaryExpansion_iff x).symm) (hc.2 4 binaryTarget)⟩

/-- Entire Theorem 2 with separate fixed-color and bit-plus-delimiter input
models and nonempty admissible exponent sets. -/
theorem theorem2 :
    (∀ s≥3,LOGCFL (winning s) ∧
      (∀ k (L : Language (Fin k)),LOGCFL L → LogReduction L (winning s)) ∧
      timeExponent (winning s)=gamma) ∧
    LOGCFL binaryWinning ∧
    (∀ k (L : Language (Fin k)),LOGCFL L → LogReduction L binaryWinning) ∧
    timeExponent binaryWinning=gamma ∧ 1≤gamma ∧ gamma≤3 := by
  refine ⟨fun s hs=>⟨(fixed_LOGCFL_complete hs).1,(fixed_LOGCFL_complete hs).2,
    fixed_timeExponent hs⟩,binary_LOGCFL_complete.1,binary_LOGCFL_complete.2,binary_timeExponent,
    gamma_interval⟩

end ClickomaniaWordRAM


/- Section assembled verbatim from ClickomaniaActualReductionFinal. -/
namespace ClickomaniaWordRAM
open List SameGame SameGame.Chain ClickomaniaStreaming
set_option maxHeartbeats 1000000

theorem rawNames_length (w : List (List Bool)) :
    (rawNames w).length=ClickomaniaBinaryNames.nameInputLength w := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    simp [rawNames,rawBits,ClickomaniaBinaryNames.nameInputLength] at ih ⊢
    omega

theorem binary_expansion_length_valid (x : List (Fin 3)) (w : List (List Bool))
    (hw:∀ u∈w,u≠[]) (he:rawNames w=encode x) :
    (expandRawWord x).length=2*x.length := by
  rw [expansion_valid x w hw he,List.length_map,ClickomaniaBinaryNames.expansion_length]
  have h:=congrArg List.length he
  rw [rawNames_length] at h
  simpa [encode] using h

/-- Full fixed-grammar streaming construction: all input lengths, actual
finite program, log-space and bit-width bounds, quasi-linear emitted length
and time linear in that emitted length (plus the constant empty case). -/
theorem theorem1_actual (g : ContextFreeGrammar (Fin k)) :
    ∃ f:List (Fin k)→List (Fin 3),∃ r:LogRealizer f,
      (∀ x,x∈g.language↔Win (f x)) ∧
      (∃ C:ℕ,∀ x,(f x).length≤C*(x.length+1)*(Nat.clog 2 (x.length+2)+1)) ∧
      (∃ D:ℕ,∀ x,r.toRealizer.time x≤D*((f x).length+1)) := by
  classical
  obtain ⟨N,G,dec,L,hNF,hL,hacc,_⟩:=ClickomaniaQuantitative.complete_grammar_reduction g
  letI:=dec
  let K:=4*L+6
  let f:=totalEncoding g G K
  let r:=streamRealizer (totalCompile g G K) (totalCompile_eq g G K)
  refine ⟨f,r,fun x=>(totalEncoding_correct g G L hNF hL hacc x).symm,?_ ,?_⟩
  · let C:ℕ:=(L+2)*(2*(9*K+13)*(28+4*Nat.clog 2 ((keys G).length+2))+1)
    refine ⟨C+1,fun x=>?_⟩
    by_cases h:x=[]
    · subst x
      by_cases he:([] : List (Fin k))∈g.language
      · simp [f,totalEncoding,he]
      · simp only [f,totalEncoding,if_true,he,if_false,List.length_nil,List.length_singleton,
          Nat.zero_add,Nat.mul_one]
        simpa using (Nat.mul_le_mul (show 1≤C+1 by omega) (show 1≤Nat.clog 2 2+1 by omega))
    · have hh : (emitPlan G K x).length≤C*(x.length+1)*(Nat.clog 2 (x.length+2)+1) := by
        rw [emitPlan_eq];exact streamed_length_bound G L K hL x
      simp only [f,totalEncoding,h,if_false]
      exact hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  · obtain ⟨D,hD⟩:=grammar_work_bound G K
    refine ⟨D+4,fun x=>?_⟩
    change (totalCompile g G K).work (encode x) []≤_
    by_cases h:x=[]
    · subst x
      by_cases he:([] : List (Fin k))∈g.language <;>
        simp [totalCompile,totalEncoding,Stream.work,Expr.work,Expr.eval,lit,encode,he,f] <;> omega
    · have hn:(encode x).length≠0 := by simp [encode,h]
      simp only [totalCompile,Stream.work,Expr.work,Expr.eval,hn,if_false,f,totalEncoding,h]
      have hh:=hD x
      change (compileGrammar G K).work (encode x) []≤D*(emitPlan G K x).length at hh
      nlinarith

#print axioms letterExpr_eval
#print axioms grammar_output
#print axioms grammar_work_bound
#print axioms Stream.poly_resources
#print axioms widthLoop_eq
#print axioms replay_read
#print axioms LogReduction.trans
#print axioms LogRealizer.space_bits
#print axioms fixed_LOGCFL_complete
#print axioms fixed_timeExponent
#print axioms scanPointer_correct
#print axioms pointerExpand_correct
#print axioms rawExpand_valid_or_hash
#print axioms binary_expansion_length_valid
#print axioms binary_LOGCFL_complete
#print axioms binary_timeExponent
#print axioms fixed_has_cubic
#print axioms gamma_interval
#print axioms theorem1_actual
#print axioms theorem2
end ClickomaniaWordRAM

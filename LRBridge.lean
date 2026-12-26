module
public import LRParserMachine
@[expose] public section
namespace ClickomaniaPDA.GrammarLR
open List Symbol
variable {T : Type} {g : ContextFreeGrammar T}

/-- Reachable stacks are productive. During a reduction the removed RHS prefix is
remembered only in this mathematical invariant, not in the finite parser control. -/
def Inv {l : ℕ} (c : C g l) (s : List (StackSym g)) : Prop :=
  match c with
  | .fill _ _ => ∃ p, s=encode p ∧ Completes g p
  | .act b e => (b.val.length=l ∨ e=true) ∧ ∃ p, s=encode p ∧ Completes g p
  | .pop b e r rem => (b.val.length=l ∨ e=true) ∧ ∃ p removed,
      s=encode p ∧ r.val.output.reverse=removed++rem.val ∧ Completes g (p++removed.reverse)
  | .checkEnd | .done => True

theorem complete_reduce {p : Form g} {r : GrammarRule g} (hr : r∈g.rules)
    (hc : Completes g (p++r.output)) : Completes g (p++[nonterminal r.input]) := by
  obtain ⟨v,hv⟩:=hc
  have h : g.Produces (p++[nonterminal r.input]) (p++r.output) := by
    simpa using (show g.Produces (p++[nonterminal r.input]++[]) (p++r.output++[]) from
      ⟨r,hr,ContextFreeRule.rewrites_of_exists_parts _ _ _⟩)
  exact ⟨v,h.trans_derives hv⟩

theorem Inv.step {l : ℕ} {r : Rule (Option T) (C g l) (StackSym g)} (h : Prim g l r)
    {s : List (StackSym g)} (pre : Inv r.source (r.top::s)) : Inv r.target (r.push++s) := by
  cases h with
  | readSome b h a q => exact pre
  | readEOF b h q => exact pre
  | filled b e h q => exact ⟨h,pre⟩
  | shift b e a h q =>
    obtain ⟨_,p,he,hc⟩:=pre
    exact ⟨p++[terminal a],by rw [encode_one,←he]; rfl,by simpa using complete_append hc [a]⟩
  | reduce b e r q =>
    obtain ⟨full,p,he,hc⟩:=pre
    exact ⟨full,p,[],he,by simp [rhsBuffer],by simpa using hc⟩
  | accept b h => trivial
  | popHead b e r rem a h =>
    obtain ⟨full,p,removed,he,hr,hc⟩:=pre
    have hb : rem.val=a::rem.val.tail := by cases hh : rem.val <;> simp_all
    cases p using List.reverseRecOn with
    | nil => simp [encode] at he
    | append_singleton p x =>
      rw [encode_one] at he
      simp only [List.cons.injEq,Option.some.injEq] at he
      obtain ⟨rfl,rfl⟩:=he
      exact ⟨full,p,removed++[a],rfl,by
        rw [List.append_assoc]
        change r.val.output.reverse=removed++a::rem.val.tail
        rw [←hb]; exact hr,
        by simpa [List.reverse_append,List.append_assoc] using hc⟩
  | popEnd b e r rem h q =>
    obtain ⟨full,p,removed,he,hr,hc⟩:=pre
    have hremoved : r.val.output=removed.reverse := by
      have hr' : r.val.output.reverse=removed := by simpa [h] using hr
      exact List.reverse_injective (by simpa using hr')
    exact ⟨full,p++[nonterminal r.val.input],by rw [encode_one,←he]; rfl,
      complete_reduce r.property (by rw [hremoved]; exact hc)⟩
  | checkEnd => trivial

section FiniteMachine
variable [Fintype T] [Fintype g.NT]

theorem Run.inv {l : ℕ} {c d : C g l} {s t : List (StackSym g)} {w : List (Option T)} {n : ℕ}
    (h : ClickomaniaPDA.Run (parser g l) c s w d t n) (hi : Inv c s) : Inv d t := by
  induction h with
  | nil => exact hi
  | step r hr tail ih => exact ih (Inv.step (mem_parser.mp hr) hi)

end FiniteMachine

/-- The only three primitive actions that leave an act phase. -/
inductive ActPrim (g : ContextFreeGrammar T) (l : ℕ) :
    Rule (Option T) (C g l) (StackSym g) → Action g → Prop where
  | shift (b : LR.Buffer T l) (e : Bool) (a : T) (h : b.val.head?=some a) (s : StackSym g) :
    ActPrim g l ⟨.act b e,s,none,.fill b.tail e,[some (terminal a),s]⟩ (.shift a)
  | reduce (b : LR.Buffer T l) (e : Bool) (r : RTag g) (s : StackSym g) :
    ActPrim g l ⟨.act b e,s,none,.pop b e r (rhsBuffer r),[s]⟩ (.reduce r.val)
  | accept (b : LR.Buffer T l) (h : b.val=[]) :
    ActPrim g l ⟨.act b true,some (nonterminal g.initial),none,.checkEnd,[]⟩ .accept

theorem Prim.actTag {l : ℕ} {r : Rule (Option T) (C g l) (StackSym g)} (h : Prim g l r)
    {b : LR.Buffer T l} {e : Bool} (he : r.source=.act b e) : ∃ a, ActPrim g l r a := by
  cases h <;> simp at he
  · exact ⟨_,.shift _ _ _ (by assumption) _⟩
  · exact ⟨_,.reduce _ _ _ _⟩
  · exact ⟨_,.accept _ (by assumption)⟩

theorem ActPrim.same {l : ℕ} {r s : Rule (Option T) (C g l) (StackSym g)} {a b : Action g}
    (h1 : ActPrim g l r a) (h2 : ActPrim g l s b) (hq : r.source=s.source) (ht : r.top=s.top) (ha : a=b) : r=s := by
  cases h1 <;> cases h2 <;> simp_all

theorem Prim.nonact_same {l : ℕ} {r s : Rule (Option T) (C g l) (StackSym g)}
    (h1 : Prim g l r) (h2 : Prim g l s) (hq : r.source=s.source) (ht : r.top=s.top)
    (hl : Viable.Compatible r s) (hn : ∀ b e, r.source≠C.act b e) : r=s := by
  cases h1 <;> cases h2 <;> simp_all [Viable.Compatible] <;> try omega <;> try aesop
  case readSome.filled => obtain ⟨rfl,rfl⟩:=hq; omega
  case popHead.popEnd => obtain ⟨rfl,rfl,rfl,rfl⟩:=hq; grind

/-- Each live primitive from an act state yields an actual successful first grammar action
with the exact prefetched lookahead, not a guessed reduction certificate. -/
theorem ActPrim.first {l : ℕ} {r : Rule (Option T) (C g l) (StackSym g)} {a : Action g}
    (h : ActPrim g l r a) {b : LR.Buffer T l} {e : Bool} (he : r.source=.act b e)
    {s : List (StackSym g)} {p : Form g} {w : List (Option T)}
    (hs : r.top::s=encode p) (tail : Sem r.target (r.push++s) w) :
    ∃ v, Pending b e w v ∧ First g p v a := by
  cases h with
  | shift b' e' a h q =>
    simp only [C.act.injEq] at he
    obtain ⟨rfl,rfl⟩:=he
    obtain ⟨p',junk,v,he,hp,hf⟩:=tail
    have he' : encode p'++junk=encode (p++[terminal a]) := by rw [encode_one,←hs]; exact he.symm
    obtain rfl : p'=p++[terminal a] := encode_prefix_unique he'
    exact ⟨a::v,pending_shift h hp,.shift a hf⟩
  | reduce b' e' r q =>
    simp only [C.act.injEq] at he
    obtain ⟨rfl,rfl⟩:=he
    obtain ⟨p',junk,v,he,hp,hf⟩:=tail
    have he' : encode (p'++r.val.output)++junk=encode p := by
      rw [encode_append,←hs]
      simpa [rhsBuffer,List.append_assoc] using he.symm
    have e := encode_prefix_unique he'
    rw [←e]
    exact ⟨v,hp,.reduce p' r.val v r.property hf⟩
  | accept b' h =>
    simp only [C.act.injEq] at he
    obtain ⟨rfl,rfl⟩:=he
    obtain ⟨junk,hj,rfl⟩:=tail
    have hj' : s=none::junk := by simpa using hj
    have he' : encode [nonterminal g.initial]++junk=encode p := by
      rw [hj'] at hs
      simpa [encode] using hs
    have eq := encode_prefix_unique he'
    subst p
    exact ⟨[],⟨rfl,h.symm⟩,.done⟩

section FiniteMachine
variable [Fintype T] [Fintype g.NT]
noncomputable def parserFinal (g : ContextFreeGrammar T) [Fintype g.NT] (l : ℕ) : Finset (C g l) := by
  classical
  exact {.done}

theorem mem_final {l : ℕ} {q : C g l} : q∈parserFinal g l ↔ q=.done := by
  classical
  simp [parserFinal]

theorem good_sem {l : ℕ} {c : C g l} {s : List (StackSym g)}
    (h : Viable.Good (parser g l) (parserFinal g l) c s) : ∃ w, Sem c s w := by
  obtain ⟨w,p,t,n,hp,hr⟩:=h
  have e := mem_final.mp hp
  subst p
  exact ⟨w,Run.sem hr⟩

/-- Knuth LR(k) gives live-transition uniqueness on the actual bounded-prefetch parser.
Using k+1 rather than k buffered terminals handles even k=0 without guessing the shift letter. -/
theorem parser_liveUnique {k : ℕ} (lr : LRk g k) :
    Viable.LiveUnique (parser g (k+1)) (C.fill (LR.Buffer.empty (k+1)) false) [none] (parserFinal g (k+1)) := by
  intro a b u w n ha hb hq ht hpre hcomp hgood1 hgood2
  have hpa := mem_parser.mp ha
  have hpb := mem_parser.mp hb
  by_cases hact : ∃ buf eof, a.source=C.act buf eof
  · obtain ⟨buf,eof,he⟩:=hact
    have hi : Inv a.source (a.top::u) := Run.inv hpre ⟨[],rfl,[],.refl _⟩
    rw [he] at hi
    obtain ⟨full,p,hs,hc⟩:=hi
    obtain ⟨aLabel,hA⟩:=hpa.actTag he
    have he' : b.source=C.act buf eof := hq.symm.trans he
    obtain ⟨bLabel,hB⟩:=hpb.actTag he'
    obtain ⟨v1,hs1⟩:=good_sem hgood1
    obtain ⟨v2,hs2⟩:=good_sem hgood2
    obtain ⟨t1,hpending1,hfirst1⟩:=hA.first he hs hs1
    obtain ⟨t2,hpending2,hfirst2⟩:=hB.first he' (by simpa [←ht] using hs) hs2
    have hlook := (pending_take hpending1 full).trans (pending_take hpending2 full).symm
    have hlabel := first_unique lr hc hfirst1 hfirst2 hlook
    exact hA.same hB hq ht hlabel
  · exact hpa.nonact_same hpb hq ht hcomp (fun buf eof he=>hact ⟨buf,eof,he⟩)

/-- The ordinary classical consequence: every finite grammar satisfying the rightmost-handle
LR(k) condition has a finite deterministic PDA with one explicit right endmarker.
The machine is obtained by finite stack viability summaries, not by assuming a parser theorem. -/
theorem lrk_to_endmarker_dpda {k : ℕ} (lr : LRk g k) :
    ∃ (Q S : Type) (_ : Fintype Q) (_ : Fintype S)
      (M : Machine (Option T) Q S) (q : Q) (s : List S) (F : Finset Q),
      Deterministic M ∧ ∀ w : List T,
        (∃ p t n,p∈F ∧ ClickomaniaPDA.Run M q s (w.map some++[none]) p t n) ↔ w∈g.language := by
  classical
  let M := parser g (k+1)
  let F := parserFinal g (k+1)
  let q : C g (k+1) := .fill (LR.Buffer.empty (k+1)) false
  let s : List (StackSym g) := [none]
  refine ⟨C g (k+1),StackSym g × Finset (C g (k+1)),inferInstance,inferInstance,
    Viable.machine M F,q,Viable.annotate M F s,F,Viable.deterministic M F,?_⟩
  intro w
  change Accepts (Viable.machine M F) q (Viable.annotate M F s) (↑F : Set (C g (k+1)))
    (w.map some++[none]) ↔ _
  rw [Viable.accepts_iff (parser_liveUnique lr)]
  constructor
  · rintro ⟨p,t,n,hp,hr⟩
    have e := mem_final.mp hp
    subst p
    exact parser_sound w ⟨t,n,hr⟩
  · intro hw
    obtain ⟨t,n,hr⟩:=parser_complete (Nat.zero_lt_succ k) w hw
    exact ⟨.done,t,n,mem_final.mpr rfl,hr⟩

end FiniteMachine

/-- Published Proposition 10 in the conventional grammar model, with no unproved bridge.
Every ordinary finite LR(k) grammar over two or more colors fails to generate the winner language. -/
theorem no_lr_grammar {c : ℕ} (hc : 2≤c) (g : ContextFreeGrammar (Fin c)) [Fintype g.NT]
    (k : ℕ) (hg : ∀ w : List (Fin c), w∈g.language ↔ SameGame.Win w) : ¬ LRk g k := by
  intro lr
  obtain ⟨Q,S,iQ,iS,M,q,s,F,det,spec⟩:=lrk_to_endmarker_dpda lr
  letI := iQ
  letI := iS
  exact fin_winners_not_endmarker_dpda hc M q s F det (fun w=>(spec w).trans (hg w))

#print axioms lrk_to_endmarker_dpda
#print axioms no_lr_grammar
end ClickomaniaPDA.GrammarLR

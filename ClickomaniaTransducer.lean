module
public import ClickomaniaFinalPDA
public import Mathlib.Data.Fintype.Prod
@[expose] public section

namespace ClickomaniaPDA
set_option maxHeartbeats 1000000
open List
variable {X T Q S K : Type}

/-- Each finite-control edge consumes zero or one source letters, supplies
zero or one PDA letters, or tests the current PDA final state. -/
structure Edge (X T K : Type) where
  source : K
  target : K
  input : Option X
  output : Option T
  check : Bool

abbrev Graph (X T K : Type) := List (Edge X T K)

def inputWord (es : List (Edge X T K)) : List X :=
  es.flatMap (fun e=>e.input.toList)
def outputWord (es : List (Edge X T K)) : List T :=
  es.flatMap (fun e=>e.output.toList)

@[simp] theorem inputWord_nil : inputWord ([] : List (Edge X T K))=[] := rfl
@[simp] theorem outputWord_nil : outputWord ([] : List (Edge X T K))=[] := rfl
@[simp] theorem inputWord_cons (e : Edge X T K) (es : List (Edge X T K)) :
    inputWord (e::es)=e.input.toList++inputWord es := rfl
@[simp] theorem outputWord_cons (e : Edge X T K) (es : List (Edge X T K)) :
    outputWord (e::es)=e.output.toList++outputWord es := rfl

theorem inputWord_append (es fs : List (Edge X T K)) :
    inputWord (es++fs)=inputWord es++inputWord fs := by simp [inputWord]
theorem outputWord_append (es fs : List (Edge X T K)) :
    outputWord (es++fs)=outputWord es++outputWord fs := by simp [outputWord]

def Allowed (F : Finset Q) (q : Q) (e : Edge X T K) : Prop :=
  e.check=true→q∈F

variable {M : Machine T Q S} {G : Graph X T K} {F : Finset Q}

inductive Path (G : Graph X T K) : K→List (Edge X T K)→K→Prop where
  | nil (k : K) : Path G k [] k
  | cons {e l k} (he : e∈G) (tail : Path G e.target l k) :
      Path G e.source (e::l) k

inductive Sync (M : Machine T Q S) (G : Graph X T K) (F : Finset Q) :
    Q→K→List S→List (Edge X T K)→Q→K→List S→Prop where
  | nil (q : Q) (k : K) (s : List S) : Sync M G F q k s [] q k s
  | eps (a : Rule T Q S) (ha : a∈M) (hletter : a.letter=none)
      {k s es p l t} (tail : Sync M G F a.target k (a.push++s) es p l t) :
      Sync M G F a.source k (a.top::s) es p l t
  | idle (e : Edge X T K) (he : e∈G) (hout : e.output=none)
      {q s es p l t} (guard : Allowed F q e)
      (tail : Sync M G F q e.target s es p l t) :
      Sync M G F q e.source s (e::es) p l t
  | read (a : Rule T Q S) (e : Edge X T K) (ha : a∈M) (he : e∈G)
      {c : T} (haout : a.letter=some c) (heout : e.output=some c)
      (guard : Allowed F a.source e)
      {s es p l t} (tail : Sync M G F a.target e.target (a.push++s) es p l t) :
      Sync M G F a.source e.source (a.top::s) (e::es) p l t

theorem Sync.path {q p : Q} {k l : K} {s t : List S} {es}
    (h : Sync M G F q k s es p l t) : Path G k es l := by
  induction h with
  | nil => exact .nil _
  | eps _ _ _ _ ih => exact ih
  | idle _ he _ _ _ ih => exact .cons he ih
  | read _ _ _ he _ _ _ _ ih => exact .cons he ih

theorem Sync.toRun {q p : Q} {k l : K} {s t : List S} {es}
    (h : Sync M G F q k s es p l t) :
    ∃ n,Run M q s (outputWord es) p t n := by
  induction h with
  | nil => exact ⟨0,.nil _ _⟩
  | eps a ha hn h ih =>
    obtain ⟨n,hh⟩:=ih
    exact ⟨n+1,by simpa [hn] using Run.step a ha hh⟩
  | idle e he hn guard h ih =>
    simpa [hn] using ih
  | read a e ha he haout heout guard h ih =>
    obtain ⟨n,hh⟩:=ih
    exact ⟨n+1,by simpa [haout,heout] using Run.step a ha hh⟩

theorem Sync.append {q p r : Q} {k l m : K} {s t u : List S} {es fs}
    (a : Sync M G F q k s es p l t) (b : Sync M G F p l t fs r m u) :
    Sync M G F q k s (es++fs) r m u := by
  induction a with
  | nil => exact b
  | eps a ha hn _ ih => exact .eps a ha hn (ih b)
  | idle e he hn guard _ ih => exact .idle e he hn guard (ih b)
  | read a e ha he haout heout guard _ ih => exact .read a e ha he haout heout guard (ih b)

/-- A checked edge of a sync path is a true visit to a final state,
not a separate independent computation on the prefix. -/
theorem Sync.splitCheckAux {q p : Q} {k l : K} {s t : List S}
    {es pre post : List (Edge X T K)} {e : Edge X T K}
    (h : Sync M G F q k s es p l t) (he : es=pre++e::post)
    (hc : e.check=true) (ho : e.output=none) :
    ∃ r u,r∈F ∧ Sync M G F q k s pre r e.source u ∧
      Sync M G F r e.target u post p l t := by
  induction h generalizing pre post with
  | nil => simp at he
  | eps a ha hn tail ih =>
    obtain ⟨r,u,hr,hpre,hpost⟩:=ih he
    exact ⟨r,u,hr,.eps a ha hn hpre,hpost⟩
  | idle a ha hn guard tail ih =>
    cases pre with
    | nil =>
      simp only [nil_append,List.cons.injEq] at he
      obtain ⟨rfl,rfl⟩:=he
      exact ⟨_,_,guard hc,.nil _ _ _,tail⟩
    | cons b pre =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,hh⟩:=he
      obtain ⟨r,u,hr,hpre,hpost⟩:=ih hh
      exact ⟨r,u,hr,.idle a ha hn guard hpre,hpost⟩
  | read a b ha hb haout hbout guard tail ih =>
    cases pre with
    | nil =>
      simp only [nil_append,List.cons.injEq] at he
      obtain ⟨rfl,_⟩:=he
      simp_all
    | cons c pre =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,hh⟩:=he
      obtain ⟨r,u,hr,hpre,hpost⟩:=ih hh
      exact ⟨r,u,hr,.read a b ha hb haout hbout guard hpre,hpost⟩

theorem Sync.splitCheck {q p : Q} {k l : K} {s t : List S}
    {pre post : List (Edge X T K)} {e : Edge X T K}
    (h : Sync M G F q k s (pre++e::post) p l t)
    (hc : e.check=true) (ho : e.output=none) :
    ∃ r u,r∈F ∧ Sync M G F q k s pre r e.source u ∧
      Sync M G F r e.target u post p l t := h.splitCheckAux rfl hc ho

/-- Any ordinary run can be synchronized with a compatible unchecked
finite-control path, including arbitrary interleaved epsilon moves. -/
theorem sync_of_run_aux {q p : Q} {k l : K} {s t : List S}
    {es : List (Edge X T K)} {w : List T} {n}
    (h : Run M q s w p t n) (path : Path G k es l)
    (eq : w=outputWord es) (unguarded : ∀ e∈es,e.check=false)
    (bound : ℕ) (hbound : n+es.length≤bound) :
    Sync M G F q k s es p l t := by
  induction bound using Nat.strong_induction_on generalizing q p k l s t es w n with
  | ind B ih =>
    cases path with
    | nil k =>
      induction h with
      | nil => exact .nil _ _ _
      | step a ha tail ih' =>
        simp only [outputWord_nil,List.append_eq_nil_iff] at eq
        have hn : a.letter=none := by cases h:a.letter <;> simp_all
        exact .eps a ha hn (ih' eq.2 (by omega))
    | @cons e es l he tail =>
      have hguard : ∀ q : Q,Allowed F q e := by
        intro q h; have := unguarded e (by simp); simp_all
      have hg : ∀ e'∈es,e'.check=false := by
        intro e' h'; exact unguarded e' (by simp [h'])
      cases heout:e.output with
      | none =>
        have eq' : w=outputWord es := by simpa [heout] using eq
        exact .idle e he heout (hguard q) (ih (n+es.length) (by simp at hbound;omega) h tail eq' hg (by omega))
      | some c =>
        obtain hn | ⟨a,ha,u,v,m,hq,hs,hw,hn,hr⟩:=h.first
        · simp [hn.2.2.1,heout] at eq
        · subst q s
          rw [hw] at eq
          cases haout:a.letter with
          | none =>
            have eq' : v=outputWord (e::es) := by simpa [haout] using eq
            exact .eps a ha haout (ih (m+(e::es).length) (by omega) hr (.cons he tail) eq' unguarded (by omega))
          | some d =>
            have heq : d=c ∧ v=outputWord es := by simpa [heout,haout] using eq
            obtain ⟨rfl,rfl⟩:=heq
            exact .read a e ha he haout heout (hguard _) (ih (m+es.length) (by simp at hbound;omega) hr tail rfl hg (by omega))

theorem sync_of_run {q p : Q} {k l : K} {s t : List S}
    {es : List (Edge X T K)} {w : List T} {n}
    (h : Run M q s w p t n) (path : Path G k es l)
    (eq : w=outputWord es) (unguarded : ∀ e∈es,e.check=false) :
    Sync M G F q k s es p l t :=
  sync_of_run_aux h path eq unguarded _ le_rfl

def epsRule (a : Rule T Q S) (k : K) : Rule X (Q×K) (Option S) :=
  ⟨(a.source,k),some a.top,none,(a.target,k),a.push.map some⟩

def readRule (a : Rule T Q S) (e : Edge X T K) : Rule X (Q×K) (Option S) :=
  ⟨(a.source,e.source),some a.top,e.input,(a.target,e.target),a.push.map some⟩

def idleRule (q : Q) (A : Option S) (e : Edge X T K) : Rule X (Q×K) (Option S) :=
  ⟨(q,e.source),A,e.input,(q,e.target),[A]⟩

noncomputable def productMachine [Fintype Q] [Fintype K] [Fintype S]
    (M : Machine T Q S) (G : Graph X T K) (F : Finset Q) :
    Machine X (Q×K) (Option S) := by
  classical
  exact (M.flatMap fun a => if a.letter=none then
      Finset.univ.toList.map (epsRule a) else []) ++
    (G.flatMap fun e => if e.output=none then
      Finset.univ.toList.flatMap fun q =>
        if Allowed F q e then Finset.univ.toList.map (fun A=>idleRule q A e) else []
      else []) ++
    (M.flatMap fun a => G.filterMap fun e =>
      if a.letter=e.output ∧ e.output≠none ∧ Allowed F a.source e
      then some (readRule a e) else none)

theorem product_mem [Fintype Q] [Fintype K] [Fintype S]
    {b : Rule X (Q×K) (Option S)} :
    b∈productMachine M G F ↔
      (∃ a∈M,a.letter=none ∧ ∃ k,b=epsRule a k) ∨
      (∃ e∈G,e.output=none ∧ ∃ q,Allowed F q e ∧ ∃ A,b=idleRule q A e) ∨
      (∃ a∈M,∃ e∈G,a.letter=e.output ∧ e.output≠none ∧
        Allowed F a.source e ∧ b=readRule a e) := by
  classical
  simp only [productMachine,List.append_assoc,List.mem_append,List.mem_flatMap,
    List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,List.mem_filterMap]
  have aux1 : ∀ a : Rule T Q S,
    b ∈ (if a.letter=none then Finset.univ.toList.map (epsRule a) else []) ↔
    a.letter=none ∧ ∃ k,b=epsRule a k := by
    intro a; split_ifs <;> simp_all [eq_comm]
  have aux2 : ∀ e : Edge X T K,
    b ∈ (if e.output=none then
      Finset.univ.toList.flatMap fun q => if Allowed F q e then
        Finset.univ.toList.map (fun A=>idleRule q A e) else []
      else []) ↔ e.output=none ∧ ∃ q,Allowed F q e ∧ ∃ A,b=idleRule q A e := by
    intro e; split_ifs with h
    · simp only [h,true_and,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and]
      apply exists_congr
      intro q
      split_ifs <;> simp_all [eq_comm]
    · simp_all
  have aux3 : ∀ a : Rule T Q S,∀ e : Edge X T K,
    (if a.letter=e.output ∧ e.output≠none ∧ Allowed F a.source e
      then some (readRule a e) else none)=some b ↔
    a.letter=e.output ∧ e.output≠none ∧ Allowed F a.source e ∧ b=readRule a e := by
    intro a e; split_ifs <;> simp_all [eq_comm]
  simp only [aux1,aux2,aux3]

theorem Sync.realize [Fintype Q] [Fintype K] [Fintype S]
    {q p : Q} {k l : K} {s t : List S} {es}
    (h : Sync M G F q k s es p l t) :
    ∃ n,Run (productMachine M G F) (q,k) (bottom s) (inputWord es) (p,l) (bottom t) n := by
  induction h with
  | nil => exact ⟨0,.nil _ _⟩
  | @eps a ha hn k s es p l t tail ih =>
    obtain ⟨n,hh⟩:=ih
    have hmem : epsRule (X:=X) a k ∈ productMachine M G F :=
      product_mem.mpr (.inl ⟨a,ha,hn,k,rfl⟩)
    exact ⟨n+1,Run.step (epsRule a k) hmem (by rw [bottom_append] at hh;exact hh)⟩
  | idle e he hn guard tail ih =>
    obtain ⟨n,hh⟩:=ih
    rename_i q s es p l t
    generalize eS : bottom s=stk at hh ⊢
    cases stk with
    | nil => exact False.elim (bottom_nonempty s eS)
    | cons A u =>
      have hmem : idleRule q A e ∈ productMachine M G F :=
        product_mem.mpr (.inr (.inl ⟨e,he,hn,q,guard,A,rfl⟩))
      exact ⟨n+1,Run.step _ hmem hh⟩
  | read a e ha he haout heout guard tail ih =>
    obtain ⟨n,hh⟩:=ih
    have hmem : readRule a e ∈ productMachine M G F :=
      product_mem.mpr (.inr (.inr ⟨a,ha,e,he,haout.trans heout.symm,by simp [heout],guard,rfl⟩))
    exact ⟨n+1,Run.step (readRule a e) hmem (by rw [bottom_append] at hh;exact hh)⟩

theorem product_sound [Fintype Q] [Fintype K] [Fintype S]
    {q p : Q} {k l : K} {s : List S} {t : List (Option S)} {w : List X} {n}
    (h : Run (productMachine M G F) (q,k) (bottom s) w (p,l) t n) :
    ∃ es u,t=bottom u ∧ w=inputWord es ∧ Sync M G F q k s es p l u := by
  induction n using Nat.strong_induction_on generalizing q k s w with
  | ind n ih =>
    obtain hh | ⟨b,hb,u,v,m,hq,hs,hw,hn,hr⟩:=h.first
    · obtain ⟨hq,ht,hw,hn⟩:=hh
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl,rfl⟩:=hq
      subst t w
      exact ⟨[],s,rfl,rfl,.nil _ _ _⟩
    rcases product_mem.mp hb with ⟨a,ha,haout,k',rfl⟩ | ⟨e,he,heout,q',guard,A,rfl⟩ |
        ⟨a,ha,e,he,heq,heout,guard,rfl⟩
    · simp only [epsRule,Prod.mk.injEq] at hq
      obtain ⟨rfl,rfl⟩:=hq
      obtain ⟨s',rfl,hu⟩:=bottom_top (by simpa [epsRule] using hs)
      subst u
      have ht : Run (productMachine M G F) (a.target,k) (bottom (a.push++s')) v (p,l) t m := by
        simpa [epsRule,bottom_append] using hr
      obtain ⟨es,z,hz,hev,hh⟩:=ih m (by omega) ht
      exact ⟨es,z,hz,by simpa [epsRule,hev] using hw,.eps a ha haout hh⟩
    · simp only [idleRule,Prod.mk.injEq] at hq
      obtain ⟨rfl,rfl⟩:=hq
      have ht : Run (productMachine M G F) (q,e.target) (bottom s) v (p,l) t m := by
        rw [hs]
        exact hr
      obtain ⟨es,z,hz,hev,hh⟩:=ih m (by omega) ht
      exact ⟨e::es,z,hz,by simpa [idleRule,hev] using hw,.idle e he heout guard hh⟩
    · simp only [readRule,Prod.mk.injEq] at hq
      obtain ⟨rfl,rfl⟩:=hq
      obtain ⟨s',rfl,hu⟩:=bottom_top (by simpa [readRule] using hs)
      subst u
      have ht : Run (productMachine M G F) (a.target,e.target) (bottom (a.push++s')) v (p,l) t m := by
        simpa [readRule,bottom_append] using hr
      obtain ⟨es,z,hz,hev,hh⟩:=ih m (by omega) ht
      cases eOut:e.output with
      | none => contradiction
      | some c =>
        have aOut : a.letter=some c:=heq.trans eOut
        exact ⟨e::es,z,hz,by simpa [readRule,hev] using hw,.read a e ha he aOut eOut guard hh⟩

end ClickomaniaPDA

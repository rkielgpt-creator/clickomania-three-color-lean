module
public import ClickomaniaParseTree
public import Mathlib.Data.Fintype.Basic
@[expose] public section

namespace ClickomaniaPDA
open List Symbol ClickomaniaPumping
variable {T Q S : Type}

/-- An ordinary pushdown transition reads zero or one input symbols and
replaces the top stack symbol with an arbitrary finite stack word. -/
structure Rule (T Q S : Type) where
  source : Q
  top : S
  letter : Option T
  target : Q
  push : List S

abbrev Machine (T Q S : Type) := List (Rule T Q S)

inductive Run (M : Machine T Q S) : Q→List S→List T→Q→List S→ℕ→Prop where
  | nil (q : Q) (s : List S) : Run M q s [] q s 0
  | step (r : Rule T Q S) (hr : r∈M) {s w q t n}
      (tail : Run M r.target (r.push++s) w q t n) :
      Run M r.source (r.top::s) (r.letter.toList++w) q t (n+1)

variable {M : Machine T Q S}

theorem Run.append {q p r : Q} {s t u : List S} {v w : List T} {n m}
    (a : Run M q s v p t n) (b : Run M p t w r u m) :
    Run M q s (v++w) r u (n+m) := by
  induction a with
  | nil => simpa using b
  | step rule hr tail ih =>
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Run.step rule hr (ih b)

theorem Run.suffix {q p : Q} {s t : List S} {w : List T} {n}
    (a : Run M q s w p t n) (u : List S) :
    Run M q (s++u) w p (t++u) n := by
  induction a with
  | nil => exact .nil _ _
  | step rule hr tail ih =>
    exact Run.step rule hr (by simpa [List.append_assoc] using ih)

theorem Run.nil_stack {q p : Q} {w : List T} {n} {s : List S}
    (a : Run M q [] w p s n) : q=p ∧ w=[] ∧ s=[] ∧ n=0 := by
  cases a
  simp

theorem Run.splitEmptyAux {q p : Q} {stack finish l r : List S} {w : List T} {n}
    (a : Run M q stack w p finish n) (hstack : l++r=stack) (hf : finish=[]) :
    ∃ k u v n1 n2, Run M q l u k [] n1 ∧ Run M k r v p [] n2 ∧
      w=u++v ∧ n=n1+n2 := by
  induction a generalizing l r with
  | nil q s =>
    have h := List.append_eq_nil_iff.mp (hstack.trans hf)
    subst s
    obtain ⟨rfl,rfl⟩:=h
    exact ⟨q,[],[],0,0,.nil _ _,.nil _ _,rfl,rfl⟩
  | @step rule hr s w p t n tail ih =>
    cases l with
    | nil =>
      simp at hstack
      subst r t
      exact ⟨rule.source,[],rule.letter.toList++w,0,n+1,.nil _ _,.step rule hr tail,by simp,by omega⟩
    | cons A l =>
      simp only [List.cons_append,List.cons.injEq] at hstack
      obtain ⟨rfl,hs⟩:=hstack
      obtain ⟨k,u,v,n1,n2,h1,h2,hw,hn⟩:=ih (l:=rule.push++l) (r:=r) (by rw [List.append_assoc,hs]) hf
      refine ⟨k,rule.letter.toList++u,v,n1+1,n2,Run.step rule hr h1,h2,?_,?_⟩
      · simp [hw,List.append_assoc]
      · omega

theorem Run.splitEmpty {q p : Q} {l r : List S} {w : List T} {n}
    (a : Run M q (l++r) w p [] n) :
    ∃ k u v n1 n2, Run M q l u k [] n1 ∧ Run M k r v p [] n2 ∧
      w=u++v ∧ n=n1+n2 := a.splitEmptyAux rfl rfl

theorem empty_run_cons {q p : Q} {A : S} {s : List S} {w : List T} {n}
    (h : Run M q (A::s) w p [] n) : 0<n := by cases h; omega

/-- A triple (q,A,p) means that a run can remove A and leave the stack
below it untouched, changing state q to p. -/
abbrev NT (Q S : Type) := Q × S × Q

inductive Chain : Q→List S→List (NT Q S)→Q→Prop where
  | nil (q : Q) : Chain q [] [] q
  | cons {q p r : Q} {A : S} {s l}
      (tail : Chain p s l r) : Chain q (A::s) ((q,A,p)::l) r

noncomputable def chains [Fintype Q] (q : Q) : List S → List (List (NT Q S) × Q)
  | [] => [([],q)]
  | A::s => Finset.univ.toList.flatMap fun p =>
    (chains p s).map fun (l,r) => ((q,A,p)::l,r)

theorem chains_iff [Fintype Q] {q p : Q} {s : List S} {l : List (NT Q S)} :
    (l,p) ∈ chains q s ↔ Chain q s l p := by
  classical
  induction s generalizing q l p with
  | nil =>
    constructor
    · intro h
      simp [chains] at h
      obtain ⟨rfl,rfl⟩:=h
      exact .nil _
    · intro h; cases h; simp [chains]
  | cons A s ih =>
    constructor
    · intro h
      simp only [chains,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and,List.mem_map] at h
      obtain ⟨p',⟨l',r⟩,h',he⟩:=h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩:=he
      exact .cons (ih.mp h')
    · intro h
      cases h with
      | @cons q p r A s l tail =>
        simp only [chains,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and,List.mem_map]
        exact ⟨_,(_, _),ih.mpr tail,rfl⟩

noncomputable def rules [Fintype Q] (M : Machine T Q S) :
    List (ContextFreeRule T (NT Q S)) :=
  M.flatMap fun a =>
    (chains a.target a.push).map fun (l,p) =>
      ⟨(a.source,a.top,p),a.letter.toList.map terminal++l.map nonterminal⟩

noncomputable def cfg [Fintype Q] (M : Machine T Q S) (start : NT Q S) :
    ContextFreeGrammar T := by
  classical
  exact ⟨NT Q S,start,(rules M).toFinset⟩

theorem rules_mem [Fintype Q] {start : NT Q S} {r : ContextFreeRule T (NT Q S)} :
    r∈(cfg M start).rules ↔
    ∃ a∈M, ∃ l p, Chain a.target a.push l p ∧
      r.input=(a.source,a.top,p) ∧
      r.output=a.letter.toList.map terminal++l.map nonterminal := by
  classical
  change r ∈ (rules M).toFinset ↔ _
  rw [List.mem_toFinset]
  simp only [rules,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨a,ha,⟨l,p⟩,hc,rfl⟩
    exact ⟨a,ha,l,p,chains_iff.mp hc,rfl,rfl⟩
  · rintro ⟨a,ha,l,p,hc,hi,ho⟩
    refine ⟨a,ha,(l,p),chains_iff.mpr hc,?_⟩
    cases r
    simp_all

theorem terminal_forest [Fintype Q] (start : NT Q S) (a : Option T) :
    ∃ h n, PForest (cfg M start) (a.toList.map terminal) a.toList h n := by
  cases a with
  | none => exact ⟨0,0,.nil⟩
  | some a => exact ⟨0,1,by simpa using PForest.cons (PTree.leaf a) PForest.nil⟩

theorem terminal_forest_exact [Fintype Q] {start : NT Q S} {a : Option T} {w h n}
    (t : PForest (cfg M start) (a.toList.map terminal) w h n) : w=a.toList := by
  cases a with
  | none => cases t; rfl
  | some a =>
    cases t with
    | cons hd tl => cases hd;cases tl;rfl

mutual
theorem Run.toPTree [Fintype Q] {q p : Q} {A : S} {w : List T} {n}
    (h : Run M q [A] w p [] n) (start : NT Q S) :
    ∃ i k, PTree (cfg M start) (nonterminal (q,A,p)) w i k := by
  cases h with
  | @step rule hr s w p t n tail =>
    have ht : Run M rule.target rule.push w p [] n := by simpa using tail
    obtain ⟨l,i,k,hc,hf⟩:=ht.toPForest start
    obtain ⟨j,m,head⟩:=terminal_forest (M:=M) start rule.letter
    let prod : ContextFreeRule T (NT Q S) :=
      ⟨(rule.source,rule.top,p),rule.letter.toList.map terminal++l.map nonterminal⟩
    have hp : prod ∈ (cfg M start).rules :=
      rules_mem.mpr ⟨rule,hr,l,p,hc,rfl,rfl⟩
    have hb:=PTree.branch (g:=cfg M start) prod hp (head.append hf)
    exact ⟨_,_,by simpa [prod] using hb⟩
termination_by 2*n
decreasing_by omega

theorem Run.toPForest [Fintype Q] {q p : Q} {s : List S} {w : List T} {n}
    (h : Run M q s w p [] n) (start : NT Q S) :
    ∃ l i k, Chain q s l p ∧ PForest (cfg M start) (l.map nonterminal) w i k := by
  cases s with
  | nil =>
    obtain ⟨rfl,rfl,_,rfl⟩:=h.nil_stack
    exact ⟨[],0,0,.nil _,.nil⟩
  | cons A s =>
    have hh : Run M q ([A]++s) w p [] n := h
    obtain ⟨r,u,v,n1,n2,hu,hv,rfl,hn⟩:=hh.splitEmpty
    have hn1:=empty_run_cons hu
    obtain ⟨i,k,hd⟩:=hu.toPTree start
    obtain ⟨l,j,m,hc,hf⟩:=hv.toPForest start
    exact ⟨_,_,_,.cons hc,.cons hd hf⟩
termination_by 2*n+1
decreasing_by all_goals omega
end

mutual
theorem ofPTree [Fintype Q] {start x : NT Q S}
    {w : List T} {i n}
    (h : PTree (cfg M start) (nonterminal x) w i n) :
    ∃ k, Run M x.1 [x.2.1] w x.2.2 [] k := by
  cases h with
  | @branch rule hr w i n kids =>
    obtain ⟨a,ha,l,r,hc,hi,ho⟩:=rules_mem.mp hr
    rw [hi]
    rw [ho] at kids
    obtain ⟨u,v,iu,iv,nu,nv,hu,hv,rfl,_,hn⟩:=kids.split
    have ee := terminal_forest_exact hu
    subst u
    obtain ⟨k,ht⟩:=ofPForest hc hv
    exact ⟨k+1,Run.step a ha (by simpa using ht)⟩
termination_by 2*n
decreasing_by omega

theorem ofPForest [Fintype Q] {start : NT Q S} {q p : Q} {s : List S} {l : List (NT Q S)}
    {w : List T} {i n} (hc : Chain q s l p)
    (h : PForest (cfg M start) (l.map nonterminal) w i n) :
    ∃ k,Run M q s w p [] k := by
  cases hc with
  | nil q => cases h; exact ⟨0,.nil _ _⟩
  | @cons q r p A s l ht =>
    cases h with
    | cons hd tl =>
      have hpos := hd.size_pos
      obtain ⟨k,hu⟩:=ofPTree hd
      obtain ⟨m,hv⟩:=ofPForest ht tl
      exact ⟨k+m,(hu.suffix s).append hv⟩
termination_by 2*n+1
decreasing_by all_goals omega
end

/-- Every ordinary finite pushdown machine accepting by empty stack
from a single initial symbol to a specified final state has an actual
finite Mathlib context-free grammar for its language. -/
theorem cfg_equiv [Fintype Q] (M : Machine T Q S) (q p : Q) (A : S) (w : List T) :
    w ∈ (cfg M (q,A,p)).language ↔ ∃ n,Run M q [A] w p [] n := by
  rw [PTree.language]
  constructor
  · rintro ⟨i,n,h⟩
    exact ofPTree h
  · rintro ⟨n,h⟩
    exact h.toPTree _

end ClickomaniaPDA

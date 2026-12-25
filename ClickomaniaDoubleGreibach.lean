module
public import ClickomaniaNormalConversion
@[expose] public section

namespace ClickomaniaDoubleGreibach
variable {T N : Type}

/-- A context-free grammar in the epsilon-free binary production form. -/
structure BinGrammar (T N : Type) where
  terminal : N → T → Prop
  binary : N → N → N → Prop

variable {G : BinGrammar T N}

/-- Exact derivation node counts are retained for subsequent well-founded
normal-form conversion. -/
inductive BTree (G : BinGrammar T N) : N → List T → ℕ → Prop where
  | leaf {A a} (hr : G.terminal A a) : BTree G A [a] 1
  | branch {A B C u v n m}
      (hr : G.binary A B C) (left : BTree G B u n) (right : BTree G C v m) :
      BTree G A (u++v) (n+m+1)

/-- Along a path of left children, right siblings are read from the deepest
node to the root. -/
inductive LCtx (G : BinGrammar T N) : N → N → List T → ℕ → Prop where
  | nil (A : N) : LCtx G A A [] 0
  | step {A B C D u v n m}
      (hr : G.binary A B C) (inner : LCtx G B D u n) (right : BTree G C v m) :
      LCtx G A D (u++v) (n+m+1)

/-- Along right children, left siblings are read from the root to the
deepest node. -/
inductive RCtx (G : BinGrammar T N) : N → N → List T → ℕ → Prop where
  | nil (A : N) : RCtx G A A [] 0
  | step {A B C D u v n m}
      (hr : G.binary A B C) (left : BTree G B u n) (inner : RCtx G C D v m) :
      RCtx G A D (u++v) (n+m+1)

theorem BTree.size_pos {A w n} (t : BTree G A w n) : 0<n := by
  cases t <;> omega

theorem BTree.word_ne_nil {A w n} (t : BTree G A w n) : w≠[] := by
  induction t with
  | leaf hr => simp
  | branch hr left right ihL ihR => simp [ihL]

theorem LCtx.zero {A B w} (c : LCtx G A B w 0) : A=B ∧ w=[] := by
  cases c
  exact ⟨rfl,rfl⟩

theorem RCtx.zero {A B w} (c : RCtx G A B w 0) : A=B ∧ w=[] := by
  cases c
  exact ⟨rfl,rfl⟩

theorem LCtx.fill {A B w n} (c : LCtx G A B w n) {v m}
    (t : BTree G B v m) : BTree G A (v++w) (m+n) := by
  induction c with
  | nil A => simpa using t
  | step hr inner right ih =>
    simpa [List.append_assoc,Nat.add_assoc] using BTree.branch hr (ih t) right

theorem RCtx.fill {A B w n} (c : RCtx G A B w n) {v m}
    (t : BTree G B v m) : BTree G A (w++v) (n+m) := by
  induction c with
  | nil A => simpa using t
  | step hr left inner ih =>
    have ht:=BTree.branch hr left (ih t)
    convert ht using 1 <;> (try simp [List.append_assoc]) <;> omega

theorem LCtx.compose {A B C u v n m}
    (outer : LCtx G A B u n) (inner : LCtx G B C v m) :
    LCtx G A C (v++u) (m+n) := by
  induction outer with
  | nil A => simpa using inner
  | step hr old right ih =>
    simpa [List.append_assoc,Nat.add_assoc] using LCtx.step hr (ih inner) right

theorem RCtx.compose {A B C u v n m}
    (outer : RCtx G A B u n) (inner : RCtx G B C v m) :
    RCtx G A C (u++v) (n+m) := by
  induction outer with
  | nil A => simpa using inner
  | step hr left old ih =>
    have h:=RCtx.step hr left (ih inner)
    convert h using 1 <;> (try simp [List.append_assoc]) <;> omega

theorem BTree.first {A w n} (t : BTree G A w n) :
    ∃ B a v k, G.terminal B a ∧ LCtx G A B v k ∧ w=a::v ∧ n=k+1 := by
  induction t with
  | @leaf A a hr => exact ⟨A,a,[],0,hr,.nil A,rfl,rfl⟩
  | @branch A B C u v n m hr left right ihL ihR =>
    obtain ⟨D,a,vs,k,hterm,ctx,hw,hn⟩:=ihL
    refine ⟨D,a,vs++v,k+m+1,hterm,.step hr ctx right,?_,?_⟩
    · rw [hw]; rfl
    · omega

theorem BTree.last {A w n} (t : BTree G A w n) :
    ∃ B a v k, G.terminal B a ∧ RCtx G A B v k ∧ w=v++[a] ∧ n=k+1 := by
  induction t with
  | @leaf A a hr => exact ⟨A,a,[],0,hr,.nil A,rfl,rfl⟩
  | @branch A B C u v n m hr left right ihL ihR =>
    obtain ⟨D,a,vs,k,hterm,ctx,hw,hn⟩:=ihR
    refine ⟨D,a,u++vs,n+k+1,hterm,.step hr left ctx,?_,?_⟩
    · rw [hw,List.append_assoc]
    · omega

theorem LCtx.lastEdge {A D w n} (c : LCtx G A D w n) (hn : 0<n) :
    ∃ E F u v k m, G.binary E D F ∧ BTree G F u m ∧ LCtx G A E v k ∧
      w=u++v ∧ n=m+k+1 := by
  induction c with
  | nil A => omega
  | @step A B C D u v n m hr inner right ih =>
    by_cases h:n=0
    · subst n
      obtain ⟨he,rfl⟩:=inner.zero
      subst D
      exact ⟨A,C,v,[],0,m,hr,right,.nil A,by simp,by omega⟩
    · obtain ⟨E,F,u',v',k,m',hbin,tf,ctx,hw,hs⟩:=ih (by omega)
      refine ⟨E,F,u',v'++v,k+m+1,m',hbin,tf,.step hr ctx right,?_,?_⟩
      · rw [hw,List.append_assoc]
      · omega

theorem RCtx.lastEdge {A D w n} (c : RCtx G A D w n) (hn : 0<n) :
    ∃ E F u v k m, G.binary E F D ∧ BTree G F u m ∧ RCtx G A E v k ∧
      w=v++u ∧ n=k+m+1 := by
  induction c with
  | nil A => omega
  | @step A B C D u v n m hr left inner ih =>
    by_cases h:m=0
    · subst m
      obtain ⟨he,rfl⟩:=inner.zero
      subst D
      exact ⟨A,B,u,[],0,n,hr,left,.nil A,by simp,by omega⟩
    · obtain ⟨E,F,u',v',k,m',hbin,tf,ctx,hw,hs⟩:=ih (by omega)
      refine ⟨E,F,u',u++v',n+k+1,m',hbin,tf,.step hr left ctx,?_,?_⟩
      · rw [hw,List.append_assoc]
      · omega


/-- Original tree symbols, and the two types of nonempty border context
symbols. -/
inductive GNT (N : Type) where
  | full : N→GNT N
  | left : N→N→GNT N
  | right : N→N→GNT N
  deriving DecidableEq, Fintype

inductive OptL (A B : N) : List (GNT N) → Prop where
  | empty (he : A=B) : OptL A B []
  | present : OptL A B [.left A B]

inductive OptR (A B : N) : List (GNT N) → Prop where
  | empty (he : A=B) : OptR A B []
  | present : OptR A B [.right A B]

inductive FullProd (G : BinGrammar T N) : N → T → List (GNT N) → Option T → Prop where
  | leaf {A a} (hr : G.terminal A a) : FullProd G A a [] none
  | branch {A B C D E a b l r}
      (hr : G.binary A B C) (ha : G.terminal D a) (hb : G.terminal E b)
      (left : OptL B D l) (right : OptR C E r) :
      FullProd G A a (l++r) (some b)

/-- All output rules have a leading terminal and, except for singleton
productions, a trailing terminal. At most three context symbols remain. -/
inductive DGProd (G : BinGrammar T N) : GNT N → T → List (GNT N) → Option T → Prop where
  | full {A a ls b} (p : FullProd G A a ls b) : DGProd G (.full A) a ls b
  | leftOne {A B C a ls b} (hr : G.binary A B C) (p : FullProd G C a ls b) :
      DGProd G (.left A B) a ls b
  | rightOne {A B C a ls b} (hr : G.binary A C B) (p : FullProd G C a ls b) :
      DGProd G (.right A B) a ls b
  | leftMany {A B C D E F I J a b l mid r}
      (h₁ : G.binary A D C) (h₂ : G.binary E B F)
      (ha : G.terminal I a) (hb : G.terminal J b)
      (left : OptL F I l) (center : OptL D E mid) (right : OptR C J r) :
      DGProd G (.left A B) a (l++mid++r) (some b)
  | rightMany {A B C D E F I J a b l mid r}
      (h₁ : G.binary A C D) (h₂ : G.binary E F B)
      (ha : G.terminal I a) (hb : G.terminal J b)
      (left : OptL C I l) (center : OptR D E mid) (right : OptR F J r) :
      DGProd G (.right A B) a (l++mid++r) (some b)

theorem OptL.length_le {A B : N} {l : List (GNT N)} (h : OptL A B l) :
    l.length≤1 := by cases h <;> simp

theorem OptR.length_le {A B : N} {l : List (GNT N)} (h : OptR A B l) :
    l.length≤1 := by cases h <;> simp

theorem FullProd.length_bound {A a l b} (p : FullProd G A a l b) :
    l.length≤2 ∧ (b=none→l=[]) := by
  cases p with
  | leaf hr => simp
  | branch h ha hb left right =>
    have hL:=left.length_le
    have hR:=right.length_le
    simp only [List.length_append]
    constructor
    · omega
    · simp

theorem DGProd.length_bound {A a l b} (p : DGProd G A a l b) :
    l.length≤3 ∧ (b=none→l=[]) := by
  cases p with
  | full p | leftOne _ p | rightOne _ p =>
    obtain ⟨h,hb⟩:=p.length_bound
    exact ⟨by omega,hb⟩
  | leftMany h₁ h₂ ha hb left center right =>
    have hL:=left.length_le
    have hC:=center.length_le
    have hR:=right.length_le
    simp only [List.length_append]
    exact ⟨by omega,by simp⟩
  | rightMany h₁ h₂ ha hb left center right =>
    have hL:=left.length_le
    have hC:=center.length_le
    have hR:=right.length_le
    simp only [List.length_append]
    exact ⟨by omega,by simp⟩

def Meaning (G : BinGrammar T N) : GNT N → List T → Prop
  | .full A, w => ∃ n, BTree G A w n
  | .left A B, w => ∃ n, 0<n ∧ LCtx G A B w n
  | .right A B, w => ∃ n, 0<n ∧ RCtx G A B w n

inductive MForest (G : BinGrammar T N) : List (GNT N)→List T→Prop where
  | nil : MForest G [] []
  | cons {s ss w ws} (hd : Meaning G s w) (tl : MForest G ss ws) :
    MForest G (s::ss) (w++ws)

theorem MForest.split {l r : List (GNT N)} {w} (h : MForest G (l++r) w) :
    ∃ u v, MForest G l u ∧ MForest G r v ∧ w=u++v := by
  induction l generalizing w with
  | nil => exact ⟨[],w,.nil,h,by simp⟩
  | cons a l ih =>
    cases h with
    | @cons _ _ w ws hd tl =>
      obtain ⟨u,v,hu,hv,he⟩:=ih tl
      exact ⟨w++u,v,.cons hd hu,hv,by simp [he,List.append_assoc]⟩

theorem MForest.optL {A B : N} {l w} (o : OptL A B l) (h : MForest G l w) :
    ∃ n, LCtx G A B w n := by
  cases o with
  | empty he =>
    subst B
    cases h
    exact ⟨0,.nil A⟩
  | present =>
    cases h with
    | cons hd tl =>
      cases tl
      obtain ⟨n,hn,ctx⟩:=hd
      exact ⟨n,by simpa using ctx⟩

theorem MForest.optR {A B : N} {l w} (o : OptR A B l) (h : MForest G l w) :
    ∃ n, RCtx G A B w n := by
  cases o with
  | empty he =>
    subst B
    cases h
    exact ⟨0,.nil A⟩
  | present =>
    cases h with
    | cons hd tl =>
      cases tl
      obtain ⟨n,hn,ctx⟩:=hd
      exact ⟨n,by simpa using ctx⟩

theorem FullProd.sound {A a l b w} (p : FullProd G A a l b) (h : MForest G l w) :
    Meaning G (.full A) (a::w++b.toList) := by
  cases p with
  | leaf hr =>
    cases h
    exact ⟨1,BTree.leaf hr⟩
  | branch hr ha hb left right =>
    obtain ⟨u,v,hu,hv,rfl⟩:=h.split
    obtain ⟨n,cl⟩:=hu.optL left
    obtain ⟨m,cr⟩:=hv.optR right
    have t:=BTree.branch hr (cl.fill (BTree.leaf ha)) (cr.fill (BTree.leaf hb))
    exact ⟨_,by simpa [List.append_assoc] using t⟩

theorem DGProd.sound {A a l b w} (p : DGProd G A a l b) (h : MForest G l w) :
    Meaning G A (a::w++b.toList) := by
  cases p with
  | full pr => exact pr.sound h
  | leftOne hr pr =>
    obtain ⟨n,t⟩:=pr.sound h
    exact ⟨n+1,by omega,by simpa using LCtx.step hr (LCtx.nil _) t⟩
  | rightOne hr pr =>
    obtain ⟨n,t⟩:=pr.sound h
    exact ⟨n+1,by omega,by simpa using RCtx.step hr t (RCtx.nil _)⟩
  | leftMany h₁ h₂ ha hb left center right =>
    obtain ⟨u,v,hL,hR,rfl⟩:=h.split
    obtain ⟨ul,um,hl,hm,rfl⟩:=hL.split
    obtain ⟨n,cl⟩:=hl.optL left
    obtain ⟨m,cm⟩:=hm.optL center
    obtain ⟨k,cr⟩:=hR.optR right
    have tL:=cl.fill (BTree.leaf ha)
    have tR:=cr.fill (BTree.leaf hb)
    have endC:=LCtx.step h₂ (LCtx.nil _) tL
    have midC:=cm.compose endC
    have result:=LCtx.step h₁ midC tR
    refine ⟨(0+(1+n)+1+m)+(k+1)+1,?_,?_⟩
    · omega
    · simpa [List.append_assoc] using result
  | rightMany h₁ h₂ ha hb left center right =>
    obtain ⟨u,v,hL,hR,rfl⟩:=h.split
    obtain ⟨ul,um,hl,hm,rfl⟩:=hL.split
    obtain ⟨n,cl⟩:=hl.optL left
    obtain ⟨m,cm⟩:=hm.optR center
    obtain ⟨k,cr⟩:=hR.optR right
    have tL:=cl.fill (BTree.leaf ha)
    have tR:=cr.fill (BTree.leaf hb)
    have endC:=RCtx.step h₂ tR (RCtx.nil _)
    have midC:=cm.compose endC
    have result:=RCtx.step h₁ tL midC
    refine ⟨(1+n)+(m+((k+1)+0+1))+1,?_,?_⟩
    · omega
    · simpa [List.append_assoc] using result


mutual
inductive DGTree (G : BinGrammar T N) : GNT N→List T→ℕ→Prop where
  | step {A a l b w n} (p : DGProd G A a l b) (children : DGForest G l w n) :
    DGTree G A (a::w++b.toList) (n+1)
inductive DGForest (G : BinGrammar T N) : List (GNT N)→List T→ℕ→Prop where
  | nil : DGForest G [] [] 0
  | cons {A As w ws n ns} (h : DGTree G A w n) (t : DGForest G As ws ns) :
    DGForest G (A::As) (w++ws) (n+ns)
end

theorem DGTree.size_pos {A w n} (t : DGTree G A w n) : 0<n := by cases t; omega

theorem DGForest.append {l r : List (GNT N)} {w v n m}
    (u : DGForest G l w n) (t : DGForest G r v m) :
    DGForest G (l++r) (w++v) (n+m) := by
  induction l generalizing w n with
  | nil => cases u; simpa using t
  | cons a l ih =>
    cases u with
    | cons h tail => simpa [List.append_assoc,Nat.add_assoc] using DGForest.cons h (ih tail)

mutual
theorem DGTree.sound {A w n} (t : DGTree G A w n) : Meaning G A w := by
  cases t with
  | step p kids => exact p.sound kids.sound
termination_by 2*n
decreasing_by omega
theorem DGForest.sound {s w n} (t : DGForest G s w n) : MForest G s w := by
  cases t with
  | nil => exact .nil
  | cons hd tl =>
    have hp:=hd.size_pos
    exact .cons hd.sound tl.sound
termination_by 2*n+1
decreasing_by all_goals omega
end

theorem optionalL_complete {A B w n} (ctx : LCtx G A B w n)
    (rec : 0<n → ∃ k,DGTree G (.left A B) w k) :
    ∃ l k, OptL A B l ∧ DGForest G l w k := by
  by_cases h:n=0
  · subst n
    obtain ⟨rfl,rfl⟩:=ctx.zero
    exact ⟨[],0,.empty rfl,.nil⟩
  · obtain ⟨k,t⟩:=rec (by omega)
    exact ⟨[.left A B],k,.present,by simpa using DGForest.cons t DGForest.nil⟩

theorem optionalR_complete {A B w n} (ctx : RCtx G A B w n)
    (rec : 0<n → ∃ k,DGTree G (.right A B) w k) :
    ∃ l k, OptR A B l ∧ DGForest G l w k := by
  by_cases h:n=0
  · subst n
    obtain ⟨rfl,rfl⟩:=ctx.zero
    exact ⟨[],0,.empty rfl,.nil⟩
  · obtain ⟨k,t⟩:=rec (by omega)
    exact ⟨[.right A B],k,.present,by simpa using DGForest.cons t DGForest.nil⟩

mutual
theorem BTree.complete {A w n} (t : BTree G A w n) :
    ∃ k,DGTree G (.full A) w k := by
  cases t with
  | leaf hr => exact ⟨1,.step (.full (.leaf hr)) .nil⟩
  | @branch A B C aud u n m hr left right =>
    obtain ⟨D,a,l,i,hterm,cl,hwl,hn⟩:=left.first
    obtain ⟨E,b,r,j,hb,cr,hwr,hm⟩:=right.last
    obtain ⟨ls,k,ol,fl⟩:=optionalL_complete cl (fun hp=>LCtx.complete cl hp)
    obtain ⟨rs,k',orr,fr⟩:=optionalR_complete cr (fun hp=>RCtx.complete cr hp)
    refine ⟨k+k'+1,?_⟩
    have res:=DGTree.step (.full (.branch hr hterm hb ol orr)) (fl.append fr)
    simpa [hwl,hwr,List.append_assoc] using res
termination_by n
decreasing_by all_goals omega

theorem LCtx.complete {A B w n} (c : LCtx G A B w n) (hp : 0<n) :
    ∃ k,DGTree G (.left A B) w k := by
  cases c with
  | nil A => omega
  | @step A D C B u v i j hr inner right =>
    by_cases he:i=0
    · subst i
      obtain ⟨rfl,rfl⟩:=inner.zero
      obtain ⟨k,t⟩:=BTree.complete right
      cases t with
      | step prod children =>
        cases prod with
        | full p =>
          exact ⟨_,by simpa using DGTree.step (.leftOne hr p) children⟩
    · obtain ⟨E,F,u',v',k,m,h₂,tf,cm,hwu,hi⟩:=inner.lastEdge (by omega)
      obtain ⟨I,a,l,t1,ha,cl,hwu',hm⟩:=tf.first
      obtain ⟨J,b,r,t2,hb,cr,hwv,hj⟩:=right.last
      obtain ⟨ls,kl,ol,fl⟩:=optionalL_complete cl (fun hp=>LCtx.complete cl hp)
      obtain ⟨ms,km,om,fm⟩:=optionalL_complete cm (fun hp=>LCtx.complete cm hp)
      obtain ⟨rs,kr,orr,fr⟩:=optionalR_complete cr (fun hp=>RCtx.complete cr hp)
      have res:=DGTree.step (.leftMany hr h₂ ha hb ol om orr) ((fl.append fm).append fr)
      exact ⟨kl+km+kr+1,by simpa [hwu,hwu',hwv,List.append_assoc] using res⟩
termination_by n
decreasing_by all_goals omega

theorem RCtx.complete {A B w n} (c : RCtx G A B w n) (hp : 0<n) :
    ∃ k,DGTree G (.right A B) w k := by
  cases c with
  | nil A => omega
  | @step A C D B u v i j hr left inner =>
    by_cases he:j=0
    · subst j
      obtain ⟨rfl,rfl⟩:=inner.zero
      obtain ⟨k,t⟩:=BTree.complete left
      cases t with
      | step prod children =>
        cases prod with
        | full p =>
          exact ⟨_,by simpa using DGTree.step (.rightOne hr p) children⟩
    · obtain ⟨E,F,u',v',k,m,h₂,tf,cm,hwv,hj⟩:=inner.lastEdge (by omega)
      obtain ⟨I,a,l,t1,ha,cl,hwu,hi⟩:=left.first
      obtain ⟨J,b,r,t2,hb,cr,hwu',hm⟩:=tf.last
      obtain ⟨ls,kl,ol,fl⟩:=optionalL_complete cl (fun hp=>LCtx.complete cl hp)
      obtain ⟨ms,km,om,fm⟩:=optionalR_complete cm (fun hp=>RCtx.complete cm hp)
      obtain ⟨rs,kr,orr,fr⟩:=optionalR_complete cr (fun hp=>RCtx.complete cr hp)
      have res:=DGTree.step (.rightMany hr h₂ ha hb ol om orr) ((fl.append fm).append fr)
      exact ⟨kl+km+kr+1,by simpa [hwv,hwu,hwu',List.append_assoc] using res⟩
termination_by n
decreasing_by all_goals omega
end

theorem DGTree.full_equiv {A w} :
    (∃ k,DGTree G (.full A) w k) ↔ ∃ n,BTree G A w n := by
  constructor
  · rintro ⟨k,t⟩; exact t.sound
  · rintro ⟨n,t⟩; exact t.complete


open Symbol
open ClickomaniaPumping

abbrev RuleEncoding (T N : Type) :=
  GNT N × T × Option (GNT N) × Option (GNT N) × Option (GNT N) × Option T

def encMid (e : RuleEncoding T N) : List (GNT N) :=
  [e.2.2.1,e.2.2.2.1,e.2.2.2.2.1].filterMap id

def encLast (e : RuleEncoding T N) : Option T := e.2.2.2.2.2

def encRule (e : RuleEncoding T N) : ContextFreeRule T (GNT N) :=
  ⟨e.1,terminal e.2.1::((encMid e).map nonterminal++(encLast e).toList.map terminal)⟩

theorem list_encode {l : List (GNT N)} (h : l.length≤3) :
    ∃ a b c : Option (GNT N), [a,b,c].filterMap id=l := by
  cases l with
  | nil => exact ⟨none,none,none,rfl⟩
  | cons a l =>
    cases l with
    | nil => exact ⟨some a,none,none,rfl⟩
    | cons b l =>
      cases l with
      | nil => exact ⟨some a,some b,none,rfl⟩
      | cons c l =>
        have hn : l=[] := List.length_eq_zero_iff.mp (by simp at h;omega)
        subst l
        exact ⟨some a,some b,some c,rfl⟩

noncomputable def dgRules [Fintype T] [Fintype N] (G : BinGrammar T N) :
    Finset (ContextFreeRule T (GNT N)) := by
  classical
  exact ((Finset.univ : Finset (RuleEncoding T N)).filter
    (fun e=>DGProd G e.1 e.2.1 (encMid e) (encLast e))).image encRule

theorem dgRules_mem [Fintype T] [Fintype N] {r : ContextFreeRule T (GNT N)} :
    r∈dgRules G ↔ ∃ A a l b, DGProd G A a l b ∧
      r.input=A ∧ r.output=terminal a::(l.map nonterminal++b.toList.map terminal) := by
  classical
  unfold dgRules
  constructor
  · intro h
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp h
    have hp:DGProd G e.1 e.2.1 (encMid e) (encLast e):=(Finset.mem_filter.mp he).2
    exact ⟨e.1,e.2.1,encMid e,encLast e,hp,rfl,rfl⟩
  · rintro ⟨A,a,l,b,hp,hi,ho⟩
    obtain ⟨e₁,e₂,e₃,he⟩:=list_encode hp.length_bound.1
    let e : RuleEncoding T N := (A,a,e₁,e₂,e₃,b)
    apply Finset.mem_image.mpr
    refine ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · change DGProd G A a ([e₁,e₂,e₃].filterMap id) b
      rw [he];exact hp
    · apply ContextFreeRule.ext
      · exact hi.symm
      · change terminal a :: (([e₁,e₂,e₃].filterMap id).map nonterminal++b.toList.map terminal)=r.output
        rw [he,ho]

noncomputable abbrev dgCfg [Fintype T] [Fintype N] (G : BinGrammar T N) (A : N) : ContextFreeGrammar T :=
  ⟨GNT N,.full A,dgRules G⟩

theorem dgCfg_DGNF [Fintype T] [Fintype N] (G : BinGrammar T N) (A : N) :
    ClickomaniaNormalConversion.DoubleGreibach (dgCfg G A) := by
  intro r hr
  obtain ⟨B,a,l,b,hp,hi,ho⟩:=dgRules_mem.mp hr
  cases b with
  | none =>
    left
    have hl := hp.length_bound.2 rfl
    exact ⟨a,by simpa [hl] using ho⟩
  | some b =>
    right
    exact ⟨a,l,b,by simpa using ho⟩

theorem dgCfg_terminal_tree [Fintype T] [Fintype N] (G : BinGrammar T N) (A : N) (b : Option T) :
    ∃ h n, PForest (dgCfg G A) (b.toList.map terminal) b.toList h n := by
  cases b with
  | none => exact ⟨0,0,.nil⟩
  | some b => exact ⟨0,1,by simpa using PForest.cons (PTree.leaf b) PForest.nil⟩

mutual
theorem DGTree.toPTree [Fintype T] [Fintype N] {A w n}
    (t : DGTree G A w n) (start : N) :
    ∃ h m, PTree (dgCfg G start) (nonterminal A) w h m := by
  cases t with
  | @step A a l b w n pr children =>
    let rule : ContextFreeRule T (GNT N) := ⟨A,terminal a::(l.map nonterminal++b.toList.map terminal)⟩
    have hr : rule ∈ (dgCfg G start).rules := dgRules_mem.mpr ⟨A,a,l,b,pr,rfl,rfl⟩
    obtain ⟨h,k,ps⟩:=children.toPForest start
    obtain ⟨h',k',last⟩:=dgCfg_terminal_tree G start b
    have kids:=PForest.cons (PTree.leaf a) (ps.append last)
    have result:=PTree.branch (g:=dgCfg G start) rule hr kids
    exact ⟨_,_,by simpa [rule] using result⟩
termination_by 2*n
decreasing_by omega

theorem DGForest.toPForest [Fintype T] [Fintype N] {s w n}
    (t : DGForest G s w n) (start : N) :
    ∃ h m, PForest (dgCfg G start) (s.map nonterminal) w h m := by
  cases t with
  | nil => exact ⟨0,0,.nil⟩
  | cons hd tl =>
    have hpos:=hd.size_pos
    obtain ⟨h,k,ph⟩:=hd.toPTree start
    obtain ⟨h',k',pt⟩:=tl.toPForest start
    exact ⟨_,_,.cons ph pt⟩
termination_by 2*n+1
decreasing_by all_goals omega
end

theorem terminal_forest_exact [Fintype T] [Fintype N] {start : N} {b : List T} {w h n}
    (t : PForest (dgCfg G start) (b.map terminal) w h n) : w=b := by
  induction b generalizing w h n with
  | nil => cases t; rfl
  | cons a l ih =>
    cases t with
    | cons hd tl =>
      cases hd
      simpa [ih tl]

mutual
theorem dgCfg_ofPTree [Fintype T] [Fintype N] {start : N} {A w h n}
    (t : PTree (dgCfg G start) (nonterminal A) w h n) :
    ∃ k,DGTree G A w k := by
  cases t with
  | @branch rule hr w h n kids =>
    obtain ⟨B,a,l,b,hp,hi,ho⟩:=dgRules_mem.mp hr
    change rule.input=B at hi
    subst B
    have he : rule.output=[terminal a]++(l.map nonterminal++b.toList.map terminal) := by rw [ho];rfl
    rw [he] at kids
    obtain ⟨u,v,hu,hv,nu,nv,lead,tail,hw,hh,hn⟩:=kids.split
    have hl : u=[a] := by
      exact terminal_forest_exact (b:=[a]) lead
    obtain ⟨x,y,hx,hy,nx,ny,middle,last,hv',hh',hn'⟩:=tail.split
    have ht : y=b.toList:=terminal_forest_exact last
    obtain ⟨k,dc⟩:=dgCfg_ofPForest middle
    have res:=DGTree.step hp dc
    refine ⟨k+1,?_⟩
    simpa [hw,hl,hv',ht] using res
termination_by 2*n
decreasing_by omega

theorem dgCfg_ofPForest [Fintype T] [Fintype N] {start : N} {s : List (GNT N)} {w h n}
    (t : PForest (dgCfg G start) (s.map nonterminal) w h n) :
    ∃ k,DGForest G s w k := by
  cases s with
  | nil => cases t; exact ⟨0,.nil⟩
  | cons A s =>
    cases t with
    | cons hd tl =>
      have hpos:=hd.size_pos
      obtain ⟨k,dh⟩:=dgCfg_ofPTree hd
      obtain ⟨k',dt⟩:=dgCfg_ofPForest tl
      exact ⟨k+k',.cons dh dt⟩
termination_by 2*n+1
decreasing_by all_goals omega
end

/-- Exact binary grammar to double Greibach conversion over finite
alphabets, with no empty-word or same-language hypothesis. -/
theorem dgCfg_language [Fintype T] [Fintype N] (G : BinGrammar T N) (A : N) (w : List T) :
    w∈(dgCfg G A).language ↔ ∃ n,BTree G A w n := by
  constructor
  · intro hw
    obtain ⟨h,n,t⟩:=PTree.language.mp hw
    obtain ⟨k,dt⟩:=dgCfg_ofPTree t
    exact dt.sound
  · rintro ⟨n,t⟩
    obtain ⟨k,dt⟩:=t.complete
    obtain ⟨h,m,pt⟩:=dt.toPTree A
    exact PTree.language.mpr ⟨h,m,pt⟩

end ClickomaniaDoubleGreibach

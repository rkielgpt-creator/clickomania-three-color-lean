module
public import ClickomaniaDoubleGreibach
@[expose] public section

namespace ClickomaniaBinaryNormalization
open ClickomaniaDoubleGreibach
variable {T N : Type}

/-- An intermediate grammar allows terminal, empty, unary and binary rules. -/
structure ExtGrammar (T N : Type) where
  terminal : N→T→Prop
  empty : N→Prop
  unary : N→N→Prop
  binary : N→N→N→Prop

variable {G : ExtGrammar T N}

inductive ETree (G : ExtGrammar T N) : N→List T→ℕ→Prop where
  | leaf {A a} (hr : G.terminal A a) : ETree G A [a] 1
  | empty {A} (hr : G.empty A) : ETree G A [] 1
  | unit {A B w n} (hr : G.unary A B) (sub : ETree G B w n) :
    ETree G A w (n+1)
  | branch {A B C w v n m} (hr : G.binary A B C)
    (left : ETree G B w n) (right : ETree G C v m) :
    ETree G A (w++v) (n+m+1)

def Nullable (G : ExtGrammar T N) (A : N) : Prop := ∃ n,ETree G A [] n

/-- A unary edge can be a direct unary rule or a binary rule whose
other child derives the empty word. -/
inductive UnitEdge (G : ExtGrammar T N) : N→N→Prop where
  | unit {A B} (hr : G.unary A B) : UnitEdge G A B
  | left {A B C} (hr : G.binary A B C) (hn : Nullable G C) : UnitEdge G A B
  | right {A B C} (hr : G.binary A C B) (hn : Nullable G C) : UnitEdge G A B

abbrev Reach (G : ExtGrammar T N) := Relation.ReflTransGen (UnitEdge G)

/-- Removing nullable/unary paths does not choose a finite depth cap:
the finite-support relation can contain cycles. -/
def compressed (G : ExtGrammar T N) : BinGrammar T N :=
  ⟨fun A a=>∃ B,Reach G A B ∧ G.terminal B a,
   fun A B C=>∃ D,Reach G A D ∧ G.binary D B C⟩

theorem UnitEdge.lift {A B w n} (e : UnitEdge G A B) (t : ETree G B w n) :
    ∃ m,ETree G A w m := by
  cases e with
  | unit hr => exact ⟨n+1,.unit hr t⟩
  | left hr hn =>
    obtain ⟨k,z⟩:=hn
    exact ⟨n+k+1,by simpa using ETree.branch hr t z⟩
  | right hr hn =>
    obtain ⟨k,z⟩:=hn
    exact ⟨k+n+1,by simpa using ETree.branch hr z t⟩

theorem reach_lift {A B w} (h : Reach G A B) :
    (∃ n,ETree G B w n) → ∃ m,ETree G A w m := by
  induction h with
  | refl => exact id
  | tail h e ih =>
    rintro ⟨n,t⟩
    exact ih (e.lift t)

theorem UnitEdge.compressed_lift {A B w n} (e : UnitEdge G A B)
    (t : BTree (compressed G) B w n) :
    BTree (compressed G) A w n := by
  cases t with
  | leaf hr =>
    obtain ⟨D,h,hd⟩:=hr
    exact .leaf ⟨D,h.head e,hd⟩
  | branch hr l r =>
    obtain ⟨D,h,hd⟩:=hr
    exact .branch ⟨D,h.head e,hd⟩ l r

theorem ETree.toCompressed {A w n} (t : ETree G A w n) (hw : w≠[]) :
    ∃ m,BTree (compressed G) A w m := by
  induction t with
  | leaf hr => exact ⟨1,.leaf ⟨_,.refl,hr⟩⟩
  | empty hr => contradiction
  | unit hr sub ih =>
    obtain ⟨m,t⟩:=ih hw
    exact ⟨m,(UnitEdge.unit hr).compressed_lift t⟩
  | @branch A B C u v n m hr l r ihL ihR =>
    by_cases hu:u=[]
    · subst u
      obtain ⟨m',t⟩:=ihR (by simpa using hw)
      exact ⟨m',by simpa using (UnitEdge.right hr ⟨n,l⟩).compressed_lift t⟩
    · by_cases hv:v=[]
      · subst v
        obtain ⟨n',t⟩:=ihL hu
        exact ⟨n',by simpa using (UnitEdge.left hr ⟨m,r⟩).compressed_lift t⟩
      · obtain ⟨n',tl⟩:=ihL hu
        obtain ⟨m',tr⟩:=ihR hv
        exact ⟨n'+m'+1,.branch ⟨A,.refl,hr⟩ tl tr⟩

theorem BTree.ofCompressed {A w n} (t : BTree (compressed G) A w n) :
    ∃ m,ETree G A w m := by
  induction t with
  | leaf hr =>
    obtain ⟨B,h,ht⟩:=hr
    exact reach_lift h ⟨1,.leaf ht⟩
  | branch hr l r ihL ihR =>
    obtain ⟨D,h,hb⟩:=hr
    obtain ⟨n',tl⟩:=ihL
    obtain ⟨m',tr⟩:=ihR
    exact reach_lift h ⟨n'+m'+1,.branch hb tl tr⟩

theorem compressed_equiv {A w} :
    (∃ n,BTree (compressed G) A w n) ↔
      (w≠[] ∧ ∃ n,ETree G A w n) := by
  constructor
  · rintro ⟨n,t⟩
    exact ⟨t.word_ne_nil,BTree.ofCompressed t⟩
  · rintro ⟨hw,n,t⟩
    exact t.toCompressed hw

structure ExtSupport (G : ExtGrammar T N) (S : Finset N) : Prop where
  terminal : ∀ A a,G.terminal A a→A∈S
  empty : ∀ A,G.empty A→A∈S
  unary : ∀ A B,G.unary A B→A∈S∧B∈S
  binary : ∀ A B C,G.binary A B C→A∈S∧B∈S∧C∈S

theorem UnitEdge.support {S} (hs : ExtSupport G S) {A B} (e : UnitEdge G A B) :
    A∈S∧B∈S := by
  cases e with
  | unit hr => exact hs.unary _ _ hr
  | left hr _ => exact ⟨(hs.binary _ _ _ hr).1,(hs.binary _ _ _ hr).2.1⟩
  | right hr _ => exact ⟨(hs.binary _ _ _ hr).1,(hs.binary _ _ _ hr).2.2⟩

theorem reach_source_mem {S} (hs : ExtSupport G S) {A B} (h : Reach G A B) :
    B∈S→A∈S := by
  induction h with
  | refl => exact id
  | tail h e ih => exact fun _=>ih (e.support hs).1

structure BinSupport (G : BinGrammar T N) (S : Finset N) : Prop where
  terminal : ∀ A a,G.terminal A a→A∈S
  binary : ∀ A B C,G.binary A B C→A∈S∧B∈S∧C∈S

theorem compressed_support {S} (hs : ExtSupport G S) :
    BinSupport (compressed G) S := by
  constructor
  · rintro A a ⟨B,h,hb⟩
    exact reach_source_mem hs h (hs.terminal B a hb)
  · rintro A B C ⟨D,h,hb⟩
    obtain ⟨hD,hB,hC⟩:=hs.binary D B C hb
    exact ⟨reach_source_mem hs h hD,hB,hC⟩

abbrev restrictBin (G : BinGrammar T N) (S : Finset N) : BinGrammar T {x // x∈S} :=
  ⟨fun a b=>G.terminal a.val b,fun a b c=>G.binary a.val b.val c.val⟩

theorem BTree.restrictTo {B : BinGrammar T N} {S} (sup : BinSupport B S) {A w n}
    (t : BTree B A w n) (ha : A∈S) : BTree (restrictBin B S) ⟨A,ha⟩ w n := by
  induction t with
  | leaf hr => exact .leaf hr
  | branch hr l r ihL ihR =>
    obtain ⟨hA,hB,hC⟩:=sup.binary _ _ _ hr
    exact BTree.branch (G:=restrictBin B S) hr (ihL hB) (ihR hC)

theorem BTree.forgetSubtype {B : BinGrammar T N} {S} {A : {x // x∈S}} {w n}
    (t : BTree (restrictBin B S) A w n) : BTree B A.val w n := by
  induction t with
  | leaf hr => exact .leaf hr
  | branch hr l r ihL ihR => exact .branch hr ihL ihR


open Symbol List ClickomaniaPumping

inductive AuxNT (T N : Type) where
  | orig : N→AuxNT T N
  | term : T→AuxNT T N
  | seq : List (Symbol T N)→AuxNT T N
  deriving DecidableEq

def symTag : Symbol T N→AuxNT T N
  | .terminal a => .term a
  | .nonterminal A => .orig A

def InTail (g : ContextFreeGrammar T) (l : List (Symbol T g.NT)) : Prop :=
  ∃ r∈g.rules,∃ pre,r.output=pre++l

theorem InTail.tail {g : ContextFreeGrammar T} {a l} (h : InTail g (a::l)) : InTail g l := by
  obtain ⟨r,hr,pre,hpre⟩:=h
  exact ⟨r,hr,pre++[a],by simpa [List.append_assoc] using hpre⟩

/-- Actual binary/unary expansion of a rule's suffix. There is a finite set
of possible auxiliary labels, because only rule suffixes are admitted. -/
def extended (g : ContextFreeGrammar T) : ExtGrammar T (AuxNT T g.NT) :=
  ⟨fun A a=>A=.term a,
   fun A=>A=.seq [],
   fun A B=>∃ r∈g.rules,A=.orig r.input ∧ B=.seq r.output,
   fun A B C=>∃ s l,InTail g (s::l) ∧ A=.seq (s::l) ∧ B=symTag s ∧ C=.seq l⟩

mutual
theorem PTree.toExtended {g : ContextFreeGrammar T} {s w h n} (t : PTree g s w h n) :
    ∃ k, ETree (extended g) (symTag s) w k := by
  cases t with
  | leaf a => exact ⟨1,.leaf rfl⟩
  | branch r hr kids =>
    have htail : InTail g r.output := ⟨r,hr,[],by simp⟩
    obtain ⟨k,e⟩:=PForest.toExtended kids htail
    exact ⟨k+1,.unit ⟨r,hr,rfl,rfl⟩ e⟩
termination_by 2*n
decreasing_by omega

theorem PForest.toExtended {g : ContextFreeGrammar T} {s w h n} (t : PForest g s w h n)
    (ht : InTail g s) :
    ∃ k, ETree (extended g) (.seq s) w k := by
  cases t with
  | nil => exact ⟨1,.empty rfl⟩
  | @cons s ss w ws h hs n ns hd tl =>
    have hpos:=hd.size_pos
    obtain ⟨k,e⟩:=PTree.toExtended hd
    obtain ⟨k',es⟩:=PForest.toExtended tl ht.tail
    exact ⟨k+k'+1,.branch ⟨s,ss,ht,rfl,rfl,rfl⟩ e es⟩
termination_by 2*n+1
decreasing_by all_goals omega
end

def ExtMeaning (g : ContextFreeGrammar T) : AuxNT T g.NT→List T→Prop
  | .orig A, w => ∃ h n,PTree g (nonterminal A) w h n
  | .term a, w => ∃ h n,PTree g (terminal a) w h n
  | .seq s, w => ∃ h n,PForest g s w h n

theorem meaning_tag {g : ContextFreeGrammar T} {s : Symbol T g.NT} {w} :
    ExtMeaning g (symTag s) w ↔ ∃ h n,PTree g s w h n := by cases s <;> rfl

theorem ETree.toParse {g : ContextFreeGrammar T} {A w n} (t : ETree (extended g) A w n) :
    ExtMeaning g A w := by
  induction t with
  | leaf hr =>
    change _ = AuxNT.term _ at hr
    subst_vars
    exact ⟨0,1,.leaf _⟩
  | empty hr =>
    change _ = AuxNT.seq [] at hr
    subst_vars
    exact ⟨0,0,.nil⟩
  | unit hr sub ih =>
    obtain ⟨r,hr,he₁,he₂⟩:=hr
    subst_vars
    obtain ⟨h,n,kids⟩:=ih
    exact ⟨h+1,n+1,.branch r hr kids⟩
  | branch hr left right ihL ihR =>
    obtain ⟨s,l,ht,hA,hB,hC⟩:=hr
    subst_vars
    obtain ⟨h,n,hd⟩:=meaning_tag.mp ihL
    obtain ⟨h',n',tl⟩:=ihR
    exact ⟨max h h',n+n',.cons hd tl⟩

theorem extended_language (g : ContextFreeGrammar T) (w : List T) :
    w∈g.language ↔ ∃ n,ETree (extended g) (.orig g.initial) w n := by
  constructor
  · intro h
    obtain ⟨k,n,t⟩:=PTree.language.mp h
    exact PTree.toExtended t
  · rintro ⟨n,t⟩
    exact PTree.language.mpr t.toParse

noncomputable def ruleLabels (r : ContextFreeRule T N) : Finset (AuxNT T N) := by
  classical
  exact (AuxNT.orig r.input::(r.output.map symTag++r.output.tails.map AuxNT.seq)).toFinset

noncomputable def extLabels [Fintype T] (g : ContextFreeGrammar T) : Finset (AuxNT T g.NT) := by
  classical
  exact {AuxNT.orig g.initial,AuxNT.seq []} ∪
    ((Finset.univ : Finset T).image AuxNT.term) ∪
    g.rules.biUnion ruleLabels

theorem orig_initial_mem [Fintype T] (g : ContextFreeGrammar T) :
    AuxNT.orig g.initial∈extLabels g := by
  classical
  simp [extLabels]

theorem ruleLabel_mem [Fintype T] {g : ContextFreeGrammar T} {r : ContextFreeRule T g.NT} {A}
    (hr : r∈g.rules) (ha : A∈ruleLabels r) : A∈extLabels g := by
  classical
  unfold extLabels
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨r,hr,ha⟩))

theorem tailLabel_mem [Fintype T] {g : ContextFreeGrammar T} {l} (hl : InTail g l) :
    AuxNT.seq l∈extLabels g := by
  classical
  obtain ⟨r,hr,pre,hpre⟩:=hl
  apply ruleLabel_mem hr
  have hs:l∈r.output.tails := (List.mem_tails _ _).mpr ⟨pre,hpre.symm⟩
  unfold ruleLabels
  have he : AuxNT.seq l∈r.output.tails.map AuxNT.seq := List.mem_map.mpr ⟨l,hs,rfl⟩
  simp [List.mem_toFinset,he]

theorem symTag_mem [Fintype T] {g : ContextFreeGrammar T} {s l} (hl : InTail g (s::l)) :
    symTag s∈extLabels g := by
  classical
  obtain ⟨r,hr,pre,hpre⟩:=hl
  apply ruleLabel_mem hr
  have hs:s∈r.output:=by simp [hpre]
  have he : symTag s∈r.output.map symTag := List.mem_map.mpr ⟨s,hs,rfl⟩
  simp [ruleLabels,he]

theorem extended_support [Fintype T] (g : ContextFreeGrammar T) :
    ExtSupport (extended g) (extLabels g) := by
  classical
  constructor
  · intro A a h
    change A=AuxNT.term a at h
    subst A
    simp [extLabels]
  · intro A h
    change A=AuxNT.seq [] at h
    subst A
    simp [extLabels]
  · intro A B h
    obtain ⟨r,hr,hA,hB⟩:=h
    subst A;subst B
    constructor
    · exact ruleLabel_mem hr (by simp [ruleLabels])
    · exact tailLabel_mem ⟨r,hr,[],by simp⟩
  · intro A B C h
    obtain ⟨s,l,ht,hA,hB,hC⟩:=h
    subst A;subst B;subst C
    exact ⟨tailLabel_mem ht,symTag_mem ht,tailLabel_mem ht.tail⟩

/-- Every finite-alphabet context-free language omitting epsilon has a
double Greibach grammar, with exact equality of the mathematical languages.
For a general grammar this constructs its nonempty-word fragment. -/
theorem doubleGreibach_exists_nonempty [Fintype T] (g : ContextFreeGrammar T) :
    ∃ h : ContextFreeGrammar T,
      ClickomaniaNormalConversion.DoubleGreibach h ∧ ∀ w,
        w∈h.language ↔ w≠[] ∧ w∈g.language := by
  classical
  let S:=extLabels g
  let B:=restrictBin (compressed (extended g)) S
  let A : {a // a∈S}:=⟨.orig g.initial,orig_initial_mem g⟩
  refine ⟨dgCfg B A,dgCfg_DGNF B A,?_⟩
  intro w
  rw [dgCfg_language]
  constructor
  · rintro ⟨n,t⟩
    obtain ⟨hw,he⟩:=compressed_equiv.mp ⟨n,BTree.forgetSubtype t⟩
    exact ⟨hw,(extended_language g w).mpr he⟩
  · rintro ⟨hw,hg⟩
    obtain ⟨n,t⟩:=compressed_equiv.mpr ⟨hw,(extended_language g w).mp hg⟩
    exact ⟨n,BTree.restrictTo (compressed_support (extended_support g)) t (orig_initial_mem g)⟩

theorem doubleGreibach_exists [Fintype T] (g : ContextFreeGrammar T)
    (he : []∉g.language) :
    ∃ h : ContextFreeGrammar T,
      ClickomaniaNormalConversion.DoubleGreibach h ∧ h.language=g.language := by
  obtain ⟨h,hshape,hl⟩:=doubleGreibach_exists_nonempty g
  refine ⟨h,hshape,?_⟩
  ext w
  rw [hl]
  constructor
  · exact And.right
  · intro hw
    exact ⟨by intro hnil;subst w;exact he hw,hw⟩


/-- The underlying grammar-to-three-color recognition equivalence of
published Theorem 1, for every context-free language over a finite alphabet.
The computable resource bounds are separate. The empty word is handled
directly by an empty winning board or one losing singleton. -/
theorem every_CFG_encoding [Fintype T] (g : ContextFreeGrammar T) :
    ∃ f : List T→List (Fin 3),∀ w,SameGame.Win (f w) ↔ w∈g.language := by
  classical
  obtain ⟨h,hshape,hl⟩:=doubleGreibach_exists_nonempty g
  obtain ⟨f,hf⟩:=ClickomaniaNormalConversion.encoding_of_doubleGreibach h hshape
  let out := fun w : List T => if w=[] then (if w∈g.language then [] else [0]) else f w
  refine ⟨out,?_⟩
  intro w
  by_cases he : w=[]
  · subst w
    by_cases hm : ([] : List T)∈g.language
    · have he : out []=[] := by change (if ([] : List T) = [] then (if ([] : List T)∈g.language then [] else [0]) else f []) = []; rw [if_pos rfl,if_pos hm]
      rw [he]
      exact ⟨fun _=>hm,fun _=>SameGame.Win.nil⟩
    · have he : out []=[0] := by change (if ([] : List T) = [] then (if ([] : List T)∈g.language then [] else [0]) else f []) = [0]; rw [if_pos rfl,if_neg hm]
      have hlen {xs : List (Fin 3)} (ht : SameGame.Win xs) : xs.length=0∨2≤xs.length := by
        cases ht with
        | nil => exact Or.inl rfl
        | step l r a k hl hr h =>
          right
          simp only [List.length_append,List.length_replicate]
          omega
      rw [he]
      constructor
      · intro ht
        have h:=hlen ht
        simp at h
      · intro h
        exact (hm h).elim
  · rw [show out w=f w by simp [out,he],hf,hl]
    simp [he]

theorem every_CFL_encoding [Fintype T] (L : Language T) (h : L.IsContextFree) :
    ∃ f : List T→List (Fin 3),∀ w,SameGame.Win (f w) ↔ w∈L := by
  obtain ⟨g,hg⟩:=h
  rw [←hg]
  exact every_CFG_encoding g


theorem every_CFG_explicit [Fintype T] (g : ContextFreeGrammar T) :
    ∃ (h : ContextFreeGrammar T) (L : ℕ), ClickomaniaNormalConversion.DoubleGreibach h ∧
      ∀ w : List T, w≠[] →
        (SameGame.Win (@Clickomania.ternary T (Sum h.NT T) (Classical.decEq _)
          (ClickomaniaNormalConversion.convertGrammar h) w (4*L+6)) ↔ w∈g.language) := by
  classical
  obtain ⟨h,hshape,hl⟩:=doubleGreibach_exists_nonempty g
  obtain ⟨L,hred⟩:=ClickomaniaNormalConversion.reduction_of_doubleGreibach h hshape
  refine ⟨h,L,hshape,?_⟩
  intro w hw
  have hei : Classical.decEq (Sum h.NT T) = (inferInstance : DecidableEq (Sum h.NT T)) := Subsingleton.elim _ _
  rw [hei,hred,hl]
  simp [hw]

end ClickomaniaBinaryNormalization

module
public import ClickomaniaParseTree
public import Chain.Three
@[expose] public section

namespace ClickomaniaNormalConversion
open List Symbol SameGame.Chain
variable {T : Type} {N : Type}

/-- The ordinary double Greibach rule shape: either one terminal,
or a terminal followed by a list of nonterminals and one final terminal. -/
def DoubleGreibach (g : ContextFreeGrammar T) : Prop :=
  ∀ r∈g.rules,
    (∃ a, r.output=[terminal a]) ∨
    (∃ (a : T) (s : List g.NT) (b : T), r.output=terminal a::(s.map nonterminal++[terminal b]))

def tag : Symbol T N → Sum N T
  | .terminal a => .inr a
  | .nonterminal n => .inl n

def untag : Sum N T → Symbol T N
  | .inr a => .terminal a
  | .inl n => .nonterminal n

@[simp] theorem untag_tag (s : Symbol T N) : untag (tag s)=s := by cases s <;> rfl
@[simp] theorem tag_untag (s : Sum N T) : tag (untag s)=s := by cases s <;> rfl
@[simp] theorem tag_terminal (a : T) : tag (terminal (N:=N) a)=Sum.inr a := rfl
@[simp] theorem tag_nonterminal (n : N) : tag (nonterminal (T:=T) n)=Sum.inl n := rfl
@[simp] theorem untag_inr (a : T) : untag (Sum.inr (α:=N) a)=terminal a := rfl
@[simp] theorem untag_inl (n : N) : untag (Sum.inl (β:=T) n)=nonterminal n := rfl

noncomputable def ruleFor (a : T) (r : ContextFreeRule T N) : Option (Sum N T × List (Sum N T)) := by
  classical
  exact match r.output with
    | terminal b::rest => if a=b then some (.inl r.input,rest.map tag) else none
    | _ => none

theorem ruleFor_eq_some {a:T} {r:ContextFreeRule T N} {v:Sum N T × List (Sum N T)} :
    ruleFor a r=some v ↔ ∃ rest,r.output=terminal a::rest ∧ v=(Sum.inl r.input,rest.map tag) := by
  classical
  unfold ruleFor
  cases he : r.output with
  | nil => simp
  | cons b rest =>
    cases b with
    | nonterminal b => simp
    | terminal b =>
      by_cases h:a=b
      · subst b
        simp [he,eq_comm]
      · simp [he,h,Ne.symm h]

noncomputable def convertGrammar (g : ContextFreeGrammar T) : Grammar T (Sum g.NT T) := by
  classical
  exact ⟨Sum.inl g.initial, fun a => (Sum.inr a,[]) :: g.rules.toList.filterMap (ruleFor a)⟩

theorem convert_mem {g : ContextFreeGrammar T} {a : T} {A : Sum g.NT T} {tail : List (Sum g.NT T)} :
    (A,tail)∈(convertGrammar g).rules a ↔
      (A=Sum.inr a ∧ tail=[]) ∨
      ∃ r∈g.rules, ∃ rest,r.output=terminal a::rest ∧
        A=Sum.inl r.input ∧ tail=rest.map tag := by
  classical
  simp only [convertGrammar,List.mem_cons,Prod.mk.injEq,List.mem_filterMap,Finset.mem_toList,ruleFor_eq_some]

theorem convert_isT (g : ContextFreeGrammar T) (a : T) : (convertGrammar g).IsT (Sum.inr a) := by
  intro b r hr he
  rcases convert_mem.mp hr with ⟨_,ht⟩|⟨r',hr',rest,ho,hA,ht⟩
  · exact ht
  · exfalso; rw [he] at hA; cases hA

theorem convert_normal {g : ContextFreeGrammar T} (h : DoubleGreibach g) :
    (convertGrammar g).NormalForm := by
  intro a r hr hne
  rcases convert_mem.mp hr with ⟨hA,ht⟩|⟨r',hr',rest,ho,hA,ht⟩
  · exact (hne ht).elim
  · rcases h r' hr' with ⟨b,hb⟩|⟨b,s,c,hb⟩
    · rw [ho] at hb
      simp at hb
      rcases hb with ⟨_,rfl⟩
      exact (hne (by simp [ht])).elim
    · rw [ho] at hb
      simp at hb
      have htail : rest=s.map nonterminal++[terminal c] := hb.2
      refine ⟨Sum.inr c,?_,convert_isT g c⟩
      simp [ht,htail,List.map_append]

theorem convert_run_terminal {g : ContextFreeGrammar T} {a : T} {s : List (Sum g.NT T)} {w : List T}
    (h : Clickomania.Run (convertGrammar g) (Sum.inr a::s) w) :
    ∃ v,w=a::v ∧ Clickomania.Run (convertGrammar g) s v := by
  cases h with
  | @step A β σ b x hr tail =>
    rcases convert_mem.mp hr with ⟨he,hβ⟩|⟨r,hrest,rest,hout,hA,ht⟩
    · obtain rfl := Sum.inr.inj he
      subst β
      exact ⟨x,rfl,by simpa using tail⟩
    · cases hA

theorem parseRun_to_convert {g : ContextFreeGrammar T} {s : List (Symbol T g.NT)} {rs} {w}
    (h : SameGame.Parse.Run g s rs w)
    (hg : DoubleGreibach g) : Clickomania.Run (convertGrammar g) (s.map tag) w := by
  induction h with
  | nil => exact .nil
  | emit a _ ih =>
    exact .step (convert_mem.mpr (Or.inl ⟨rfl,rfl⟩)) (by simpa using ih)
  | @useRule r hr s rs w p ih =>
    have he : ∃ a rest,r.output=terminal a::rest := by
      rcases hg r hr with ⟨a,ha⟩|⟨a,l,b,ha⟩
      · exact ⟨a,[],ha⟩
      · exact ⟨a,l.map nonterminal++[terminal b],ha⟩
    obtain ⟨a,rest,he⟩:=he
    simp only [he,List.cons_append,List.map_cons,List.map_append,tag_terminal] at ih
    obtain ⟨v,rfl,ht⟩:=convert_run_terminal ih
    exact .step (convert_mem.mpr (Or.inr ⟨r,hr,rest,he,rfl,rfl⟩)) (by simpa using ht)

theorem convert_to_parseRun {g : ContextFreeGrammar T} {s : List (Sum g.NT T)} {w}
    (h : Clickomania.Run (convertGrammar g) s w) :
    ∃ rs,SameGame.Parse.Run g (s.map untag) rs w := by
  induction h with
  | nil => exact ⟨[],.nil⟩
  | @step A β σ a x hr p ih =>
    obtain ⟨rs,hp⟩:=ih
    rcases convert_mem.mp hr with ⟨he,ht⟩|⟨r,hr',rest,hout,hA,hβ⟩
    · subst A; subst β
      exact ⟨rs,.emit a (by simpa using hp)⟩
    · subst A;subst β
      have hp' : SameGame.Parse.Run g (rest++σ.map untag) rs x := by
        simpa [List.map_append,List.map_map,Function.comp_def] using hp
      refine ⟨r::rs,SameGame.Parse.Run.useRule r hr' ?_⟩
      rw [hout,List.cons_append]
      exact .emit a hp'

theorem convert_accepts {g : ContextFreeGrammar T} (hg : DoubleGreibach g) (w : List T) :
    Clickomania.Accepts (convertGrammar g) w ↔ w∈g.language := by
  change _ ↔ (fun w=>w∈g.language) w
  rw [←SameGame.Parse.Words.initial]
  constructor
  · intro h
    obtain ⟨rs,p⟩:=convert_to_parseRun h
    exact ⟨rs,by simpa [convertGrammar] using p⟩
  · rintro ⟨rs,p⟩
    exact parseRun_to_convert p hg


theorem group_length_independent {G : Grammar T N} (i j : ℕ) (a : T) :
    (group G i a).length=(group G j a).length := by
  unfold group
  simp only [List.length_append,List.length_singleton,List.length_flatMap]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  rw [length_gadget,length_gadget]

theorem finite_group_bound [Fintype T] (G : Grammar T N) :
    ∃ L,∀ (a : T) i,(group G i a).length≤L := by
  classical
  refine ⟨∑ a : T,(group G 0 a).length,?_⟩
  intro a i
  rw [group_length_independent i 0]
  exact Finset.single_le_sum (f:=fun a : T=>(group G 0 a).length)
    (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)

/-- The exact reduction applies to every given finite-alphabet double-Greibach
grammar, with the required simple final symbol and uniform group bound
derived rather than assumed. The global DGNF existence theorem is separate. -/
theorem reduction_of_doubleGreibach [Fintype T] [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] (hg : DoubleGreibach g) :
    ∃ L : ℕ,∀ w : List T,
      SameGame.Win (Clickomania.ternary (convertGrammar g) w (4*L+6)) ↔ w∈g.language := by
  classical
  obtain ⟨L,hL⟩:=finite_group_bound (convertGrammar g)
  refine ⟨L,fun w=>?_⟩
  exact (SameGame.Chain.three_colour_const (convert_normal hg) L hL w).trans (convert_accepts hg w)


theorem encoding_of_doubleGreibach [Fintype T] (g : ContextFreeGrammar T) (hg : DoubleGreibach g) :
    ∃ f : List T→List (Fin 3),∀ w, SameGame.Win (f w) ↔ w∈g.language := by
  classical
  obtain ⟨L,hL⟩:=reduction_of_doubleGreibach g hg
  exact ⟨fun w=>Clickomania.ternary (convertGrammar g) w (4*L+6),hL⟩

end ClickomaniaNormalConversion

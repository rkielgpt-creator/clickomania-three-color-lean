module
public import ClickomaniaLR
@[expose] public section
namespace ClickomaniaPDA.Viable
open List
variable {T Q S : Type}

/-- A configuration is live when some (unconstrained) finite input admits a final-state run. -/
def Good (M : Machine T Q S) (F : Finset Q) (q : Q) (s : List S) : Prop :=
  ∃ w p t n, p ∈ F ∧ Run M q s w p t n

def Pop (M : Machine T Q S) (q p : Q) (A : S) : Prop :=
  ∃ w n, Run M q [A] w p [] n

theorem good_nil (M : Machine T Q S) (F : Finset Q) (q : Q) :
    Good M F q [] ↔ q ∈ F := by
  constructor
  · rintro ⟨w,p,t,n,hp,h⟩
    exact h.nil_stack.1 ▸ hp
  · intro h; exact ⟨[],q,[],0,h,.nil _ _⟩

theorem good_cons (M : Machine T Q S) (F : Finset Q) (q : Q) (A : S) (s : List S) :
    Good M F q (A::s) ↔ Good M F q [A] ∨ ∃ p, Pop M q p A ∧ Good M F p s := by
  constructor
  · rintro ⟨w,p,t,n,hp,h⟩
    rcases h.splitStack (l:=[A]) (r:=s) rfl with ⟨v,_,hr⟩ | ⟨k,a,b,n1,n2,_,_,h1,h2⟩
    · exact .inl ⟨w,p,v,n,hp,hr⟩
    · exact .inr ⟨k,⟨a,n1,h1⟩,b,p,t,n2,hp,h2⟩
  · rintro (⟨w,p,t,n,hp,h⟩ | ⟨k,⟨a,n1,h1⟩,b,p,t,n2,hp,h2⟩)
    · exact ⟨w,p,t++s,n,hp,h.suffix s⟩
    · exact ⟨a++b,p,t,n1+n2,hp,(h1.suffix s).append h2⟩

variable [Fintype Q]
noncomputable def extend (M : Machine T Q S) (F : Finset Q) (A : S) (g : Finset Q) : Finset Q := by
  classical
  exact Finset.univ.filter fun q => Good M F q [A] ∨ ∃ p, Pop M q p A ∧ p ∈ g

noncomputable def prepend (M : Machine T Q S) (F : Finset Q) : List S → Finset Q → Finset Q
  | [],g => g
  | A::s,g => extend M F A (prepend M F s g)

noncomputable def summary (M : Machine T Q S) (F : Finset Q) (s : List S) := prepend M F s F

theorem mem_summary (M : Machine T Q S) (F : Finset Q) (q : Q) (s : List S) :
    q ∈ summary M F s ↔ Good M F q s := by
  classical
  induction s generalizing q with
  | nil => exact (good_nil M F q).symm
  | cons A s ih =>
    change q ∈ extend M F A (summary M F s) ↔ _
    rw [extend,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,ih]
    exact (good_cons M F q A s).symm

theorem prepend_append (M : Machine T Q S) (F : Finset Q) (u v : List S) (g : Finset Q) :
    prepend M F (u++v) g = prepend M F u (prepend M F v g) := by
  induction u with
  | nil => rfl
  | cons A u ih => simp only [List.cons_append,prepend,ih]

noncomputable def annotateOver (M : Machine T Q S) (F : Finset Q) : List S → Finset Q → List (S × Finset Q)
  | [],_ => []
  | A::s,g => (A,prepend M F s g)::annotateOver M F s g

noncomputable def annotate (M : Machine T Q S) (F : Finset Q) (s : List S) := annotateOver M F s F

theorem annotateOver_append (M : Machine T Q S) (F : Finset Q) (u v : List S) (g : Finset Q) :
    annotateOver M F (u++v) g = annotateOver M F u (prepend M F v g) ++ annotateOver M F v g := by
  induction u with
  | nil => rfl
  | cons A u ih => simp only [List.cons_append,annotateOver,prepend_append,ih]

theorem annotate_append (M : Machine T Q S) (F : Finset Q) (u v : List S) :
    annotate M F (u++v) = annotateOver M F u (summary M F v) ++ annotate M F v :=
  annotateOver_append M F u v F

def Compatible (a b : Rule T Q S) := a.letter=none ∨ b.letter=none ∨ a.letter=b.letter

def LiveUnique (M : Machine T Q S) (q : Q) (s : List S) (F : Finset Q) : Prop :=
  ∀ {a b : Rule T Q S} {u : List S} {w : List T} {n : ℕ},
    a ∈ M → b ∈ M → a.source=b.source → a.top=b.top →
    Run M q s w a.source (a.top::u) n → Compatible a b →
    Good M F a.target (a.push++u) → Good M F b.target (b.push++u) → a=b

/-- Retain a live rule only if it has no different compatible live rule in this finite stack summary. -/
def Keep (M : Machine T Q S) (F : Finset Q) (a : Rule T Q S) (g : Finset Q) : Prop :=
  a.target ∈ prepend M F a.push g ∧
  ∀ b ∈ M, b.source=a.source → b.top=a.top → Compatible a b →
    b.target ∈ prepend M F b.push g → a=b

noncomputable def lift (M : Machine T Q S) (F : Finset Q) (a : Rule T Q S) (g : Finset Q) : Rule T Q (S × Finset Q) :=
  ⟨a.source,(a.top,g),a.letter,a.target,annotateOver M F a.push g⟩

noncomputable def machine (M : Machine T Q S) (F : Finset Q) : Machine T Q (S × Finset Q) := by
  classical
  exact M.flatMap fun a => ((Finset.univ : Finset (Finset Q)).filter (Keep M F a)).toList.map (lift M F a)

theorem mem_machine {M : Machine T Q S} {F : Finset Q} {r : Rule T Q (S × Finset Q)} :
  r ∈ machine M F ↔ ∃ a ∈ M, ∃ g, Keep M F a g ∧ r=lift M F a g := by
  classical
  simp only [machine,List.mem_flatMap,List.mem_map,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,g,hg,rfl⟩; exact ⟨a,ha,g,hg,rfl⟩
  · rintro ⟨a,ha,g,hg,rfl⟩; exact ⟨a,ha,g,hg,rfl⟩

theorem deterministic (M : Machine T Q S) (F : Finset Q) : Deterministic (machine M F) := by
  intro a ha b hb hq htop hl
  obtain ⟨a0,ha0,g,hg,rfl⟩:=mem_machine.mp ha
  obtain ⟨b0,hb0,h,hh,rfl⟩:=mem_machine.mp hb
  have top : a0.top=b0.top := congrArg Prod.fst htop
  have eq : g=h := congrArg Prod.snd htop
  subst h
  have he := hg.2 b0 hb0 hq.symm top.symm hl hh.1
  subst b0
  rfl

theorem keep_of_liveUnique {M : Machine T Q S} {F : Finset Q} {q : Q} {s : List S}
    (hu : LiveUnique M q s F) {a : Rule T Q S} {u : List S} {w : List T} {n : ℕ}
    (ha : a∈M) (hr : Run M q s w a.source (a.top::u) n)
    (hg : Good M F a.target (a.push++u)) : Keep M F a (summary M F u) := by
  constructor
  · change a.target ∈ prepend M F a.push (prepend M F u F)
    rw [←prepend_append,←summary]; exact (mem_summary M F _ _).mpr hg
  · intro b hb hq ht hc h
    apply hu ha hb hq.symm ht.symm hr hc hg
    change b.target ∈ prepend M F b.push (prepend M F u F) at h
    rw [←prepend_append,←summary] at h
    exact (mem_summary M F _ _).mp h

theorem lift_accepting {M : Machine T Q S} {F : Finset Q} {q p r : Q} {s t z : List S}
    {a w : List T} {m n : ℕ} (hu : LiveUnique M q s F)
    (pre : Run M q s a p t m) (tail : Run M p t w r z n) (hf : r ∈ F) :
    Run (machine M F) p (annotate M F t) w r (annotate M F z) n := by
  induction tail generalizing a m with
  | nil => exact .nil _ _
  | @step rule hr t w r z n tail ih =>
    have hg : Good M F rule.target (rule.push++t) := ⟨w,r,z,n,hf,tail⟩
    have hk := keep_of_liveUnique hu hr pre hg
    have next : Run M rule.source (rule.top::t) rule.letter.toList rule.target (rule.push++t) 1 := by
      simpa using Run.step rule hr (Run.nil rule.target (rule.push++t))
    have htail := ih (pre.append next) hf
    have he : lift M F rule (summary M F t) ∈ machine M F :=
      mem_machine.mpr ⟨rule,hr,_,hk,rfl⟩
    have htail' : Run (machine M F) rule.target
        (annotateOver M F rule.push (summary M F t) ++ annotate M F t) w r (annotate M F z) n := by
      rw [←annotate_append]; exact htail
    exact Run.step (lift M F rule (summary M F t)) he htail'

theorem unlift {M : Machine T Q S} {F : Finset Q} {q p : Q} {s t : List (S × Finset Q)}
    {w : List T} {n : ℕ} (h : Run (machine M F) q s w p t n) :
    Run M q (s.map Prod.fst) w p (t.map Prod.fst) n := by
  have map_ann : ∀ u g, (annotateOver M F u g).map Prod.fst = u := by
    intro u; induction u with
    | nil => intro g; rfl
    | cons A u ih => intro g; simp [annotateOver,ih]
  induction h with
  | nil => exact .nil _ _
  | @step rule hr s w p t n tail ih =>
    obtain ⟨a,ha,g,hg,rfl⟩:=mem_machine.mp hr
    simpa [lift,List.map_append,map_ann] using Run.step a ha (by simpa [lift,List.map_append,map_ann] using ih)

theorem accepts_iff {M : Machine T Q S} {F : Finset Q} {q : Q} {s : List S}
    (hu : LiveUnique M q s F) (w : List T) :
    Accepts (machine M F) q (annotate M F s) (↑F : Set Q) w ↔ Accepts M q s (↑F : Set Q) w := by
  have map_ann : ∀ u g, (annotateOver M F u g).map Prod.fst = u := by
    intro u; induction u with
    | nil => intro g; rfl
    | cons A u ih => intro g; simp [annotateOver,ih]
  constructor
  · rintro ⟨p,t,n,hp,h⟩
    exact ⟨p,t.map Prod.fst,n,hp,by simpa [annotate,map_ann] using unlift h⟩
  · rintro ⟨p,t,n,hp,h⟩
    exact ⟨p,annotate M F t,n,hp,lift_accepting hu (.nil _ _) h hp⟩

#print axioms accepts_iff
end ClickomaniaPDA.Viable

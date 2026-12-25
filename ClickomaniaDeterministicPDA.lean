module
public import ClickomaniaPDA
public import ClickomaniaBinaryRuns
@[expose] public section

namespace ClickomaniaPDA
open List
variable {T Q S : Type} {M : Machine T Q S}

/-- No right endmarker. Epsilon moves, if enabled, are uniquely determined
and preclude reading any input symbol at the same configuration. -/
def Deterministic (M : Machine T Q S) : Prop :=
  ∀ a∈M, ∀ b∈M, a.source=b.source → a.top=b.top →
    (a.letter=none ∨ b.letter=none ∨ a.letter=b.letter) → a=b

theorem Run.first {q p : Q} {s t : List S} {w : List T} {n}
    (h : Run M q s w p t n) :
    (q=p ∧ s=t ∧ w=[] ∧ n=0) ∨
    ∃ a∈M, ∃ u v k,
      q=a.source ∧ s=a.top::u ∧ w=a.letter.toList++v ∧ n=k+1 ∧
        Run M a.target (a.push++u) v p t k := by
  cases h with
  | nil => exact .inl ⟨rfl,rfl,rfl,rfl⟩
  | step a ha tail => exact .inr ⟨a,ha,_,_,_,rfl,rfl,rfl,rfl,tail⟩

theorem compatible_letters {a b : Option T} {u v t : List T}
    (h : b.toList++t=(a.toList++u)++v) :
    a=none ∨ b=none ∨ a=b := by
  cases a <;> cases b <;> simp_all

/-- When input v is nonempty, every prefix run on u can be continued
along every run on u++v. This includes any forced epsilon steps after u. -/
theorem Run.afterPrefixAux (det : Deterministic M)
    {q p r : Q} {s t z : List S} {u v w : List T} {n m}
    (a : Run M q s u p t n) (b : Run M q s w r z m)
    (he : w=u++v) (hv:v≠[]) :
    ∃ k,Run M p t v r z k := by
  induction a generalizing w m r z with
  | nil =>
    subst w
    exact ⟨m,by simpa using b⟩
  | @step rule hRule s u p t n tail ih =>
    obtain h | ⟨next,hNext,sg,vg,k,hs,ht,hw,hn,hrest⟩ := b.first
    · have hnil : w=[]:=h.2.2.1
      rw [hnil] at he
      have h' := List.append_eq_nil_iff.mp he.symm
      exact False.elim (hv h'.2)
    · have hp : rule.top=next.top := (List.cons.inj ht).1
      have hs' : s=sg := (List.cons.inj ht).2
      have hcomp:=compatible_letters (hw.symm.trans he)
      have eq:=det rule hRule next hNext hs hp hcomp
      subst next sg
      have he' : vg=u++v := by
        apply List.append_inj_right (by rw [List.append_assoc] at he;exact hw.symm.trans he) rfl
      exact ih hrest he'

theorem Run.afterPrefix (det : Deterministic M)
    {q p r : Q} {s t z : List S} {u v : List T} {n m}
    (a : Run M q s u p t n) (b : Run M q s (u++v) r z m) (hv:v≠[]) :
    ∃ k,Run M p t v r z k := a.afterPrefixAux det b rfl hv

def Accepts (M : Machine T Q S) (q : Q) (s : List S) (final : Set Q)
    (w : List T) : Prop :=
  ∃ p t n, p∈final ∧ Run M q s w p t n

/-- Exact simultaneous-prefix check. Determinism is used only to ensure
that the two separately accepting runs on u and u++v can be joined. -/
theorem accepts_prefix_iff (det : Deterministic M) (q : Q) (s : List S)
    (final : Set Q) (u v : List T) :
    Accepts M q s final u ∧ Accepts M q s final (u++v) ↔
    ∃ p t r z n m,p∈final ∧ r∈final ∧ Run M q s u p t n ∧
      Run M p t v r z m := by
  constructor
  · rintro ⟨⟨p,t,n,hp,hu⟩,⟨r,z,m,hr,hv⟩⟩
    by_cases h:v=[]
    · subst v
      exact ⟨p,t,p,t,n,0,hp,hp,hu,.nil _ _⟩
    · obtain ⟨k,hk⟩:=hu.afterPrefix det hv h
      exact ⟨p,t,r,z,n,k,hp,hr,hu,hk⟩
  · rintro ⟨p,t,r,z,n,m,hp,hr,hu,hv⟩
    exact ⟨⟨p,t,n,hp,hu⟩,⟨r,z,n+m,hr,hu.append hv⟩⟩

end ClickomaniaPDA

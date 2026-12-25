module
public import ClickomaniaBinaryGenerator
public import SameGame.Substitution
public import SameGame.Grammar
@[expose] public section

namespace ClickomaniaBinaryGenerator
open ClickomaniaPDA ClickomaniaPumping ClickomaniaBinaryRuns List
variable {Q S : Type}

/-- Product accepting states are exactly the PDA's accepting states at
the completed, even-parity final phase of the word generator. -/
noncomputable def productFinal (F : Finset Q) : Finset (Q×State) := by
  classical
  exact F.image (fun q=>(q,(5,true)))

theorem mem_productFinal {F : Finset Q} {q : Q} {k : State} :
    (q,k)∈productFinal F ↔ q∈F ∧ k=(5,true) := by
  classical
  simp [productFinal,eq_comm]

/-- The exact auxiliary language D is accepted by an ordinary finite
pushdown machine if a deterministic final-state machine accepts the
binary Same Game winners. The one checked edge tests the already-read
prefix on the actual run, and all later input continues from there. -/
theorem D_product_equiv [Fintype Q] [Fintype S]
    (M : Machine Bool Q S) (q : Q) (s : List S) (F : Finset Q)
    (det : Deterministic M)
    (spec : ∀ w, (∃ p t n,p∈F ∧ Run M q s w p t n) ↔ SameGame.Win w) :
    finalLanguage (productMachine M graph F) (q,(0,false)) (bottom s) (productFinal F)=
      DLanguage := by
  ext w
  change (∃ p t n,p∈productFinal F ∧
    Run (productMachine M graph F) (q,(0,false)) (bottom s) w p t n) ↔ D w
  constructor
  · rintro ⟨⟨p,l⟩,t,n,hp,hr⟩
    obtain ⟨hpf,rfl⟩:=mem_productFinal.mp hp
    obtain ⟨es,u,hu,hw,hs⟩:=product_sound hr
    obtain ⟨i,j,k,rfl,hi,hk⟩:=graph_accepting_paths.mp hs.path
    obtain ⟨r,v,hf,hleft,hright⟩:=hs.splitCheck (e:=checkpoint) rfl rfl
    obtain ⟨a,ha⟩:=hleft.toRun
    obtain ⟨b,hb⟩:=hright.toRun
    have hprefix : SameGame.Win (z i j 0) :=
      (spec _).mp ⟨r,v,a,hf,by simpa [generator_prefix] using ha⟩
    have hfull : SameGame.Win (z i j k) :=
      (spec _).mp ⟨p,u,a+b,hpf,by simpa [generator_full i j k hi] using ha.append hb⟩
    exact (D_iff_win w).mpr ⟨i,j,k,hi,hk,by simpa [generator_input] using hw,hprefix,hfull⟩
  · intro hd
    obtain ⟨i,j,k,hi,hk,rfl,hprefix,hfull⟩:=(D_iff_win w).mp hd
    have ha : Accepts M q s (↑F : Set Q) (outputWord (pre false i j)) :=
      (spec _).mpr (by rwa [generator_prefix])
    have hb : Accepts M q s (↑F : Set Q) (outputWord (pre false i j)++outputWord (post k)) :=
      (spec _).mpr (by rwa [generator_full i j k hi])
    obtain ⟨r,v,p,t,a,b,hr,hp,hleft,hright⟩:=(accepts_prefix_iff det q s (↑F : Set Q) _ _).mp ⟨ha,hb⟩
    have hprePath := pre_path false i j
    rw [(color_pre_true i j).mpr hi] at hprePath
    have hpostPath := singles_path (p:=5) (x:=.c) (by simp) true k
    rw [(color_post_true k).mpr hk] at hpostPath
    have sleft : Sync M graph F q (0,false) s (pre false i j) r (4,true) v :=
      sync_of_run hleft hprePath rfl (pre_plain false i j)
    have sright : Sync M graph F r (5,true) v (post k) p (5,true) t :=
      sync_of_run hright hpostPath rfl (post_plain k)
    have hcheck : checkpoint∈graph := by rw [mem_graph];simp [outgoing,checkpoint]
    have sc : Sync M graph F r (4,true) v (checkpoint::post k) p (5,true) t :=
      Sync.idle checkpoint hcheck rfl (fun _=>hr) sright
    obtain ⟨n,hRun⟩:=(sleft.append sc).realize
    exact ⟨(p,(5,true)),bottom t,n,mem_productFinal.mpr ⟨hp,rfl⟩,
      by simpa only [generator_input] using hRun⟩

/-- Published Proposition 10 for two colors, with the usual deterministic
final-state pushdown automaton model and no right endmarker. -/
theorem binary_winners_not_dpda [Fintype Q] [Fintype S]
    (M : Machine Bool Q S) (q : Q) (s : List S) (F : Finset Q)
    (det : Deterministic M) :
    ¬(∀ w, (∃ p t n,p∈F ∧ Run M q s w p t n) ↔ SameGame.Win w) := by
  intro spec
  have hc:= final_language_cf (productMachine M graph F) (q,(0,false)) (bottom s) (productFinal F)
  rw [D_product_equiv M q s F det spec] at hc
  exact D_not_contextFree hc

section AlphabetRestriction
variable {A : Type}

def pullbackRule (a : Rule A Q S) (b : Option Bool) : Rule Bool Q S :=
  ⟨a.source,a.top,b,a.target,a.push⟩

noncomputable def restrictMachine (f : Bool→A) (M : Machine A Q S) : Machine Bool Q S := by
  classical
  exact M.flatMap fun a =>
    [none,some false,some true].filterMap fun b =>
      if b.map f=a.letter then some (pullbackRule a b) else none

theorem restrict_mem {f : Bool→A} {M : Machine A Q S} {r : Rule Bool Q S} :
    r∈restrictMachine f M ↔ ∃ a∈M,∃ b : Option Bool,
      b.map f=a.letter ∧ r=pullbackRule a b := by
  classical
  simp only [restrictMachine,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨a,ha,b,hb,he⟩
    split_ifs at he with h
    exact ⟨a,ha,b,h,(Option.some.inj he).symm⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    have hh : b∈[none,some false,some true] := by cases b with
      | none => simp
      | some b => cases b <;> simp
    exact ⟨a,ha,b,hh,by simp [hb]⟩

theorem option_toList_map {X Y : Type} (f : X→Y) (b : Option X) :
    (b.map f).toList=b.toList.map f := by cases b <;> rfl

theorem Run.restrict_forward {f : Bool→A} {M : Machine A Q S}
    {q p : Q} {s t : List S} {w : List Bool} {n}
    (h : Run (restrictMachine f M) q s w p t n) :
    Run M q s (w.map f) p t n := by
  induction h with
  | nil => exact .nil _ _
  | step r hr ht ih =>
    obtain ⟨a,ha,b,hb,rfl⟩:=restrict_mem.mp hr
    have hs := Run.step a ha ih
    simpa [pullbackRule,←hb,option_toList_map] using hs

theorem Run.restrict_backward {f : Bool→A} {M : Machine A Q S}
    {q p : Q} {s t : List S} {v : List A} {n}
    (h : Run M q s v p t n) {w : List Bool} (he : v=w.map f) :
    Run (restrictMachine f M) q s w p t n := by
  induction h generalizing w with
  | nil =>
    have hw : w=[] := by simpa using he.symm
    subst w
    exact .nil _ _
  | @step a ha s v p t n ht ih =>
    cases hlet:a.letter with
    | none =>
      have hh : pullbackRule a none∈restrictMachine f M :=
        restrict_mem.mpr ⟨a,ha,none,by simp [hlet],rfl⟩
      have he' : v=w.map f := by simpa [hlet] using he
      simpa [pullbackRule] using Run.step (pullbackRule a none) hh (ih he')
    | some c =>
      cases w with
      | nil => simp [hlet] at he
      | cons b w =>
        have he' : c=f b ∧ v=w.map f := by simpa [hlet] using he
        have hh : pullbackRule a (some b)∈restrictMachine f M :=
          restrict_mem.mpr ⟨a,ha,some b,by simp [hlet,he'.1],rfl⟩
        exact Run.step (pullbackRule a (some b)) hh (ih he'.2)

theorem option_map_inj {f : Bool→A} (hf : Function.Injective f)
    {a b : Option Bool} (h : a.map f=b.map f) : a=b := by
  cases a <;> cases b <;> simp_all [hf.eq_iff]

theorem restrict_det {f : Bool→A} (hf : Function.Injective f) {M : Machine A Q S}
    (det : Deterministic M) : Deterministic (restrictMachine f M) := by
  intro r hr s hs hq htop hlet
  obtain ⟨a,ha,b,hb,rfl⟩:=restrict_mem.mp hr
  obtain ⟨a',ha',b',hb',rfl⟩:=restrict_mem.mp hs
  have hcomp : a.letter=none ∨ a'.letter=none ∨ a.letter=a'.letter := by
    rcases hlet with h|h|h
    · simp [pullbackRule] at h; simp [←hb,h]
    · simp [pullbackRule] at h; simp [←hb',h]
    · change b=b' at h
      exact .inr (.inr (by rw [←hb,←hb',h]))
  have e := det a ha a' ha' hq htop hcomp
  subst a'
  have he : b=b' := option_map_inj hf (hb.trans hb'.symm)
  subst b'
  rfl

theorem win_map_iff (f : Bool→A) (hf : Function.Injective f) (w : List Bool) :
    SameGame.Win (w.map f) ↔ SameGame.Win w := by
  classical
  let g : A→Bool := fun a => if a=f false then false else true
  have hg : ∀ b,g (f b)=b := by
    intro b;cases b <;> simp [g,hf.eq_iff]
  constructor
  · intro h
    have hm := h.map_letters g
    simpa [List.map_map,Function.comp_def,hg] using hm
  · intro h
    exact h.map_letters f

/-- Proposition 10 for any alphabet containing two different symbols. -/
theorem winners_not_dpda [Fintype Q] [Fintype S]
    (f : Bool→A) (hf : Function.Injective f)
    (M : Machine A Q S) (q : Q) (s : List S) (F : Finset Q)
    (det : Deterministic M) :
    ¬(∀ w, (∃ p t n,p∈F ∧ Run M q s w p t n) ↔ SameGame.Win w) := by
  intro spec
  apply binary_winners_not_dpda (restrictMachine f M) q s F (restrict_det hf det)
  intro w
  constructor
  · rintro ⟨p,t,n,hp,h⟩
    exact (win_map_iff f hf w).mp ((spec _).mp ⟨p,t,n,hp,Run.restrict_forward h⟩)
  · intro h
    obtain ⟨p,t,n,hp,hr⟩:=(spec _).mpr ((win_map_iff f hf w).mpr h)
    exact ⟨p,t,n,hp,Run.restrict_backward hr rfl⟩

end AlphabetRestriction

theorem fin_winners_not_dpda [Fintype Q] [Fintype S] {c : ℕ} (hc : 2≤c)
    (M : Machine (Fin c) Q S) (q : Q) (s : List S) (F : Finset Q)
    (det : Deterministic M) :
    ¬(∀ w, (∃ p t n,p∈F ∧ Run M q s w p t n) ↔ SameGame.Win w) := by
  let f : Bool→Fin c := fun b => if b then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hf : Function.Injective f := by
    intro a b h; cases a <;> cases b <;> simp_all [f,Fin.ext_iff]
  exact winners_not_dpda f hf M q s F det

end ClickomaniaBinaryGenerator

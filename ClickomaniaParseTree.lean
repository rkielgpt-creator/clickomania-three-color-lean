module
public import SameGame.Parse
public import ClickomaniaPumping
@[expose] public section

namespace ClickomaniaPumping
open SameGame.Parse Symbol List
variable {α : Type}
mutual
inductive PTree (g : ContextFreeGrammar α) : Symbol α g.NT → List α → ℕ → ℕ → Prop where
  | leaf (x : α) : PTree g (terminal x) [x] 0 1
  | branch (r : ContextFreeRule α g.NT) (hr : r∈g.rules) {w h n}
      (kids : PForest g r.output w h n) :
      PTree g (nonterminal r.input) w (h+1) (n+1)
inductive PForest (g : ContextFreeGrammar α) : List (Symbol α g.NT) → List α → ℕ → ℕ → Prop where
  | nil : PForest g [] [] 0 0
  | cons {s ss w ws h hs n ns}
      (head : PTree g s w h n) (tail : PForest g ss ws hs ns) :
      PForest g (s::ss) (w++ws) (max h hs) (n+ns)
end

variable {g : ContextFreeGrammar α}

theorem PForest.append {s t : List (Symbol α g.NT)} {w v : List α} {h k n m : ℕ}
    (a : PForest g s w h n) (b : PForest g t v k m) :
    PForest g (s++t) (w++v) (max h k) (n+m) := by
  induction s generalizing w h n with
  | nil => cases a; simpa using b
  | cons x s ih =>
    cases a with
    | cons hd tl =>
      simpa [List.cons_append,List.append_assoc,max_assoc,Nat.add_assoc] using PForest.cons hd (ih tl)

theorem PForest.split {s t : List (Symbol α g.NT)} {w : List α} {h n : ℕ}
    (a : PForest g (s++t) w h n) :
    ∃ u v hu hv nu nv, PForest g s u hu nu ∧ PForest g t v hv nv ∧
      w=u++v ∧ h=max hu hv ∧ n=nu+nv := by
  induction s generalizing w h n with
  | nil =>
    exact ⟨[],w,0,h,0,n,.nil,a,by simp,by simp,by simp⟩
  | cons x s ih =>
    rw [List.cons_append] at a
    cases a with
    | @cons _ _ a b i j c d hd tl =>
      obtain ⟨u,v,hu,hv,nu,nv,ha,hb,hw,hh,hn⟩:=ih tl
      refine ⟨a++u,v,max i hu,hv,c+nu,nv,.cons hd ha,hb,?_,?_,?_⟩
      · simp [hw,List.append_assoc]
      · simp [hh,max_assoc]
      · simp [hn,Nat.add_assoc]

theorem Run.toForest {s : List (Symbol α g.NT)} {rs : List (ContextFreeRule α g.NT)} {w : List α}
    (p : Run g s rs w) : ∃ h n, PForest g s w h n := by
  induction p with
  | nil => exact ⟨0,0,.nil⟩
  | emit x _ ih =>
    obtain ⟨h,n,k⟩:=ih
    exact ⟨max 0 h,1+n,.cons (.leaf x) k⟩
  | useRule r hr _ ih =>
    obtain ⟨h,n,k⟩:=ih
    obtain ⟨u,v,hu,hv,nu,nv,ha,hb,hw,_,_⟩:=PForest.split k
    rw [hw]
    exact ⟨max (hu+1) hv,(nu+1)+nv,.cons (.branch r hr ha) hb⟩

theorem PTree.size_pos {s w h n} (t : PTree g s w h n) : 0<n := by cases t <;> omega

mutual
theorem PTree.toRun {s w h n} (t : PTree g s w h n) :
    ∃ rs, Run g [s] rs w := by
  cases t with
  | leaf x => exact ⟨[],.emit x .nil⟩
  | branch r hr kids =>
    obtain ⟨rs,p⟩:=kids.toRun
    exact ⟨r::rs,.useRule r hr (by simpa using p)⟩
termination_by 2*n
decreasing_by omega

theorem PForest.toRun {s w h n} (t : PForest g s w h n) :
    ∃ rs, Run g s rs w := by
  cases t with
  | nil => exact ⟨[],.nil⟩
  | cons hd tl =>
    have hpos := hd.size_pos
    obtain ⟨r,p⟩:=hd.toRun
    obtain ⟨rs,q⟩:=tl.toRun
    simpa using ⟨r++rs,p.append q⟩
termination_by 2*n+1
decreasing_by all_goals omega
end

theorem PForest.single {s : Symbol α g.NT} {w : List α} {h n : ℕ}
    (t : PForest g [s] w h n) : PTree g s w h n := by
  cases t with
  | cons hd tl =>
    cases tl
    simpa using hd

theorem PTree.language {w : List α} :
    w∈g.language ↔ ∃ h n, PTree g (nonterminal g.initial) w h n := by
  change (fun w=>w∈g.language) w ↔ _
  rw [←Words.initial]
  constructor
  · intro ⟨rs,p⟩
    obtain ⟨h,n,t⟩:=Run.toForest p
    exact ⟨h,n,t.single⟩
  · intro ⟨h,n,t⟩
    exact t.toRun


noncomputable def branchBound (g : ContextFreeGrammar α) : ℕ := 1+∑ r ∈ g.rules,r.output.length

theorem branchBound_pos (g : ContextFreeGrammar α) : 0<branchBound g := by unfold branchBound; omega

theorem branchBound_rule {r : ContextFreeRule α g.NT} (hr : r∈g.rules) :
    r.output.length≤branchBound g := by
  unfold branchBound
  have h := Finset.single_le_sum (f:=fun r : ContextFreeRule α g.NT=>r.output.length)
    (fun _ _=>Nat.zero_le _) hr
  omega

mutual
theorem PTree.length_bound {s w h n} (t : PTree g s w h n) :
    w.length≤(branchBound g)^h := by
  cases t with
  | leaf x => simp
  | branch r hr kids =>
    have hk:=kids.length_bound
    rw [pow_succ]
    exact le_trans hk (by
      rw [Nat.mul_comm ((branchBound g)^_)]
      exact Nat.mul_le_mul_right _ (branchBound_rule hr))
termination_by 2*n
decreasing_by omega

theorem PForest.length_bound {s w h n} (t : PForest g s w h n) :
    w.length≤s.length*(branchBound g)^h := by
  cases t with
  | nil => simp
  | @cons s ss w ws h hs n ns hd tl =>
    have hp := hd.size_pos
    have hh:=hd.length_bound
    have ht:=tl.length_bound
    have hle : (branchBound g)^h≤(branchBound g)^(max h hs) :=
      Nat.pow_le_pow_right (branchBound_pos g) (le_max_left _ _)
    have hsle : (branchBound g)^hs≤(branchBound g)^(max h hs) :=
      Nat.pow_le_pow_right (branchBound_pos g) (le_max_right _ _)
    have ht' := le_trans ht (Nat.mul_le_mul_left ss.length hsle)
    have hh':=le_trans hh hle
    simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
termination_by 2*n+1
decreasing_by all_goals omega
end

theorem PForest.deepest {s : List (Symbol α g.NT)} {w : List α} {h n : ℕ}
    (a : PForest g s w h n) (hne : s≠[]) :
    ∃ pre x post u v z hu hz nu nv nz,
      s=pre++[x]++post ∧ w=u++v++z ∧
      PForest g pre u hu nu ∧ PTree g x v h nv ∧ PForest g post z hz nz ∧
      n=nu+nv+nz ∧ hu≤h ∧ hz≤h := by
  induction s generalizing w h n with
  | nil => contradiction
  | cons x s ih =>
    cases a with
    | @cons _ _ w ws h hs n ns hd tl =>
      by_cases h1 : hs≤h
      · rw [max_eq_left h1]
        exact ⟨[],x,s,[],w,ws,0,hs,0,n,ns,by simp,by simp,.nil,hd,tl,by simp,by omega,h1⟩
      · have hspos:0<hs:=by omega
        have hsne:s≠[]:=by intro he;subst s;cases tl;omega
        obtain ⟨pre,y,post,u,v,z,hu,hz,nu,nv,nz,heS,heW,ha,hb,hc,hn,hhu,hhz⟩:=ih tl hsne
        rw [max_eq_right (by omega)]
        exact ⟨x::pre,y,post,w++u,v,z,max h hu,hz,n+nu,nv,nz,
          by simp [heS],by simp [heW,List.append_assoc],.cons hd ha,hb,hc,
          by omega,max_le (by omega) hhu,hhz⟩


/-- A derivation context with one distinguished subtree slot. The size is
the exact number of nodes outside that slot. -/
inductive PContext (g : ContextFreeGrammar α) :
    Symbol α g.NT → Symbol α g.NT → List α → List α → ℕ → Prop where
  | hole (s) : PContext g s s [] [] 0
  | wrap (r : ContextFreeRule α g.NT) (hr : r∈g.rules)
      {pre x post hole u v l rr hu hv nu nv k}
      (hout : r.output=pre++[x]++post)
      (left : PForest g pre u hu nu)
      (right : PForest g post v hv nv)
      (ctx : PContext g x hole l rr k) :
      PContext g (nonterminal r.input) hole (u++l) (rr++v) (nu+k+nv+1)

theorem PContext.fill {s t l r k} (ctx : PContext g s t l r k)
    {w h n} (tree : PTree g t w h n) :
    ∃ h', PTree g s (l++w++r) h' (k+n) := by
  induction ctx with
  | hole x => exact ⟨h,by simpa using tree⟩
  | @wrap rule hr pre x post hole u v l rr hu hv nu nv k hout left right ctx ih =>
    obtain ⟨h',p⟩:=ih tree
    have kids:=left.append (PForest.cons p right)
    have kids' : PForest g rule.output (u++(l++w++rr)++v)
        (max hu (max h' hv)) (nu+(k+n+nv)) := by
      rw [hout]
      simpa [List.append_assoc] using kids
    refine ⟨max hu (max h' hv)+1,?_⟩
    have result:=PTree.branch rule hr kids'
    convert result using 1 <;> (try simp [List.append_assoc]) <;> omega

theorem PContext.compose {s t u l₁ r₁ k₁ l₂ r₂ k₂}
    (outer : PContext g s t l₁ r₁ k₁) (inner : PContext g t u l₂ r₂ k₂) :
    PContext g s u (l₁++l₂) (r₂++r₁) (k₁+k₂) := by
  induction outer with
  | hole x => simpa using inner
  | wrap r hr hout left right ctx ih =>
    convert PContext.wrap r hr hout left right (ih inner) using 1 <;>
      (try simp [List.append_assoc]) <;> omega

theorem PTree.extract {s w h n} (tree : PTree g s w h n) (i : ℕ)
    (hi : 0 < i) (hile : i≤h) :
    ∃ x l v r k m, PContext g s x l r k ∧ PTree g x v i m ∧
      w=l++v++r ∧ n=k+m := by
  by_cases he : i=h
  · subst i
    exact ⟨s,[],w,[],0,n,.hole s,tree,by simp,by simp⟩
  · cases tree with
    | leaf x => omega
    | @branch rule hr w h n kids =>
      have hlt : i ≤ h := by omega
      have hne:rule.output≠[]:=by intro hempty;rw [hempty] at kids;cases kids;omega
      obtain ⟨pre,x,post,u,v,z,hu,hz,nu,nv,nz,heS,heW,left,child,right,hn,hhu,hhz⟩:=
        kids.deepest hne
      obtain ⟨y,l,m,r,k,mn,ctx,sub,hw,hs⟩:=child.extract i hi hlt
      refine ⟨y,u++l,m,r++z,nu+k+nz+1,mn,.wrap rule hr heS left right ctx,sub,?_,?_⟩
      · simp [heW,hw,List.append_assoc]
      · omega
termination_by h
decreasing_by omega

noncomputable def inputLabels (g : ContextFreeGrammar α) : Finset g.NT := by
  classical
  exact g.rules.image ContextFreeRule.input

theorem inputLabels_mem {r : ContextFreeRule α g.NT} (hr : r∈g.rules) :
    r.input∈inputLabels g := by
  classical
  exact Finset.mem_image.mpr ⟨r,hr,rfl⟩

/-- The deepest nonterminal spine, storing the actual context between
successive nonterminal nodes and its exact deleted-node count. -/
inductive PSpine (g : ContextFreeGrammar α) : g.NT → List α → ℕ → List g.NT → Prop where
  | last {a w h n} (ha : a∈inputLabels g)
      (t : PTree g (nonterminal a) w h n) : PSpine g a w n [a]
  | step {a b w n ls l r k} (ha : a∈inputLabels g)
      (ctx : PContext g (nonterminal a) (nonterminal b) l r k) (hk : 0<k)
      (tail : PSpine g b w n ls) : PSpine g a (l++w++r) (k+n) (a::ls)

theorem PTree.spine {s w h n} (tree : PTree g s w h n) (hh : 0<h) :
    ∃ a labels, s=nonterminal a ∧ PSpine g a w n labels ∧ labels.length=h := by
  cases tree with
  | leaf x => omega
  | @branch rule hr w h n kids =>
    by_cases hz:h=0
    · subst h
      exact ⟨rule.input,[rule.input],rfl,.last (inputLabels_mem hr) (.branch rule hr kids),by simp⟩
    · have hne:rule.output≠[]:=by intro he;rw [he] at kids;cases kids;omega
      obtain ⟨pre,x,post,u,v,z,hu,hz,nu,nv,nz,heS,heW,left,child,right,hn,hhu,hhz⟩:=
        kids.deepest hne
      obtain ⟨b,labels,he,sp,hlen⟩:=child.spine (by omega)
      subst x
      have ctx:=PContext.wrap rule hr heS left right (PContext.hole (nonterminal b))
      rw [List.append_nil,List.nil_append,Nat.add_zero] at ctx
      have hs:=PSpine.step (inputLabels_mem hr) ctx (by omega) sp
      refine ⟨rule.input,rule.input::labels,rfl,?_,by simp [hlen]⟩
      rw [heW,hn]
      convert hs using 1 <;> omega
termination_by h
decreasing_by omega

theorem PSpine.labels_mem {a w n ls} (sp : PSpine g a w n ls) :
    ∀ b∈ls,b∈inputLabels g := by
  induction sp with
  | last ha t => simpa
  | step ha _ _ _ ih =>
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl|hb
    · exact ha
    · exact ih b hb

theorem PSpine.tree {a w n ls} (sp : PSpine g a w n ls) :
    ∃ h, PTree g (nonterminal a) w h n := by
  induction sp with
  | last ha t => exact ⟨_,t⟩
  | step ha ctx hk tail ih =>
    obtain ⟨_,t⟩:=ih
    exact ctx.fill t

theorem PSpine.find {a w n ls} (sp : PSpine g a w n ls) (b : g.NT) (hb : b∈ls) :
    ∃ l v r k h m, PContext g (nonterminal a) (nonterminal b) l r k ∧
      PTree g (nonterminal b) v h m ∧ w=l++v++r ∧ n=k+m := by
  induction sp with
  | last ha t =>
    simp only [List.mem_singleton] at hb
    subst b
    exact ⟨[],_,[],0,_,_,.hole _,t,by simp,by simp⟩
  | @step a b' w n ls l r k ha ctx hk tail ih =>
    simp only [List.mem_cons] at hb
    rcases hb with rfl|hb
    · obtain ⟨h,t⟩:=tail.tree
      obtain ⟨h',t'⟩:=ctx.fill t
      exact ⟨[],_,[],0,h',_,.hole _,t',by simp,by simp⟩
    · obtain ⟨l',v,r',k',h,m,ctx',t,hw,hn⟩:=ih hb
      exact ⟨l++l',v,r'++r,k+k',h,m,ctx.compose ctx',t,
        by simp [hw,List.append_assoc],by omega⟩


/-- A duplicate label on an actual derivation spine gives a positive-size
context from that nonterminal back to itself, together with the two outer
contexts and the exact total size. -/
theorem PSpine.duplicate {a w n ls} (sp : PSpine g a w n ls) (hnodup : ¬ls.Nodup) :
    ∃ b u v x y z ko kl h m,
      PContext g (nonterminal a) (nonterminal b) u z ko ∧
      PContext g (nonterminal b) (nonterminal b) v y kl ∧ 0<kl ∧
      PTree g (nonterminal b) x h m ∧
      w=u++v++x++y++z ∧ n=ko+kl+m := by
  induction sp with
  | last ha t => simp at hnodup
  | @step a b' w n ls l r k ha ctx hk tail ih =>
    by_cases hmem : a∈ls
    · obtain ⟨l',x,r',k',h,m,ctx',t,hw,hn⟩:=tail.find a hmem
      exact ⟨a,[],l++l',x,r'++r,[],0,k+k',h,m,.hole _,
        ctx.compose ctx',by omega,t,by simp [hw,List.append_assoc],by omega⟩
    · have hd : ¬ls.Nodup:=by intro h; exact hnodup (List.nodup_cons.mpr ⟨hmem,h⟩)
      obtain ⟨b,u,v,x,y,z,ko,kl,h,m,outer,loop,hkl,t,hw,hn⟩:=ih hd
      exact ⟨b,l++u,v,x,y,z++r,k+ko,kl,h,m,ctx.compose outer,loop,hkl,t,
        by simp [hw,List.append_assoc],by omega⟩

def pumpWord (v x y : List α) : ℕ → List α
  | 0 => x
  | i+1 => v++pumpWord v x y i++y

theorem PContext.repeatTree {b v y kl} (loop : PContext g (nonterminal b) (nonterminal b) v y kl)
    {x h m} (tree : PTree g (nonterminal b) x h m) (i : ℕ) :
    ∃ h', PTree g (nonterminal b) (pumpWord v x y i) h' (i*kl+m) := by
  induction i with
  | zero => exact ⟨h,by simpa [pumpWord] using tree⟩
  | succ i ih =>
    obtain ⟨h',t⟩:=ih
    obtain ⟨h'',u⟩:=loop.fill t
    refine ⟨h'',?_⟩
    simp only [pumpWord,Nat.succ_mul]
    convert u using 1 <;> omega

theorem PSpine.too_many_labels {a w n ls} (sp : PSpine g a w n ls)
    (h : (inputLabels g).card<ls.length) : ¬ls.Nodup := by
  classical
  intro hn
  have hs : ls.toFinset⊆inputLabels g := by
    intro b hb
    exact sp.labels_mem b (List.mem_toFinset.mp hb)
  have hc:=Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hn] at hc
  omega

/-- Standard CFL pumping conclusion for exact arbitrary grammar language,
including the nonempty repeated material and the bounded window. -/
theorem cfg_pumping (g : ContextFreeGrammar α) :
    ∃ p : ℕ, 0<p ∧ ∀ w∈g.language, p≤w.length →
      ∃ u v x y z : List α, w=u++v++x++y++z ∧
        0<v.length+y.length ∧ v.length+x.length+y.length≤p ∧
        ∀ i : ℕ,u++pumpWord v x y i++z∈g.language := by
  classical
  let q := (inputLabels g).card
  let p := (branchBound g)^(q+1)+1
  refine ⟨p,by dsimp [p];omega,?_⟩
  intro w hw hwlen
  obtain ⟨hh,nn,tt⟩:=PTree.language.mp hw
  have ex : ∃ n : ℕ, ∃ h, PTree g (nonterminal g.initial) w h n := ⟨nn,hh,tt⟩
  let n := Nat.find ex
  obtain ⟨h,t⟩:=Nat.find_spec ex
  have hmin : ∀ (m : ℕ), m < n → ¬∃ hh,PTree g (nonterminal g.initial) w hh m := by
    intro m hm
    exact Nat.find_min ex (by simpa [n] using hm)
  have hh : q+1 ≤ h := by
    by_contra! he
    have hl := t.length_bound
    have hpow : (branchBound g)^h≤(branchBound g)^(q+1) :=
      Nat.pow_le_pow_right (branchBound_pos g) (by omega)
    dsimp [p] at hwlen
    omega
  obtain ⟨a,l,ws,r,k,m,ctx,sub,hwhole,hn⟩:=t.extract (q+1) (by omega) hh
  obtain ⟨b,labels,he,sp,hl⟩:=sub.spine (by omega)
  subst a
  have hdup : ¬labels.Nodup:=sp.too_many_labels (by dsimp [q] at hl;omega)
  obtain ⟨c,u,v,x,y,z,ko,kl,j,nx,outer,loop,hkl,leaf,hwsub,hns⟩:=sp.duplicate hdup
  have rootCtx:=ctx.compose outer
  have hn' : n=(k+ko)+kl+nx := by omega
  have hvy : 0<v.length+y.length := by
    by_contra! he
    have hv:v=[]:=List.length_eq_zero_iff.mp (by omega)
    have hy:y=[]:=List.length_eq_zero_iff.mp (by omega)
    obtain ⟨hd,td⟩:=rootCtx.fill leaf
    have hw' : w=(l++u)++x++(z++r) := by simp [hwhole,hwsub,hv,hy,List.append_assoc]
    rw [←hw'] at td
    exact hmin ((k+ko)+nx) (by omega) ⟨hd,td⟩
  have hbounded : v.length+x.length+y.length≤p := by
    have ht:=sub.length_bound
    rw [hwsub] at ht
    simp only [List.length_append] at ht
    dsimp [p]
    omega
  refine ⟨l++u,v,x,y,z++r,by simp [hwhole,hwsub,List.append_assoc],hvy,hbounded,?_⟩
  intro i
  obtain ⟨hi,ti⟩:=loop.repeatTree leaf i
  obtain ⟨hi',ti'⟩:=rootCtx.fill ti
  exact PTree.language.mpr ⟨hi',_,ti'⟩


/-- The auxiliary language of published Proposition 10 is not
context-free, using the unconditional CFG pumping theorem above. -/
def DLanguage : Language ABC := {w | D w}

theorem D_not_contextFree : ¬DLanguage.IsContextFree := by
  rintro ⟨g,hg⟩
  obtain ⟨p,hp,hh⟩:=cfg_pumping g
  have hm : benchmark p∈g.language := by rw [hg]; exact benchmark_mem p
  have hlen : p≤(benchmark p).length := by simp [benchmark,List.length_replicate]; omega
  obtain ⟨u,v,x,y,z,he,hne,hwindow,hall⟩:=hh _ hm hlen
  have hd := hall 0
  have hu := hall 2
  rw [hg] at hd hu
  change D (u++pumpWord v x y 0++z) at hd
  change D (u++pumpWord v x y 2++z) at hu
  exact D_pumping_obstruction p u v x y z he hne hwindow
    ⟨by simpa [DLanguage,pumpWord] using hd,by simpa [DLanguage,pumpWord,List.append_assoc] using hu⟩

end ClickomaniaPumping

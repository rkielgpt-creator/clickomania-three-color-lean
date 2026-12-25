module
public import ClickomaniaBinaryRuns
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic
@[expose] public section

namespace ClickomaniaBinaryRuns
open List SameGame
set_option maxHeartbeats 1000000

/-!
Binary-color run criterion, formalization of the classical results of
Biedl, E. D. Demaine, M. L. Demaine, Fleischer, Jacobsen and Munro,
"The Complexity of Clickomania", More Games of No Chance (2002),
Theorems 10 and 12, doi:10.1017/9781316135167.029.
Author copy: https://martindemaine.org/papers/ClickomaniaGameTheory2000/
Preprint: https://arxiv.org/abs/cs/0107031
This is archival verification of the cited criterion, not a new result.
-/

/-- Every nonempty factor of singleton runs has the endpoint bound; a
strictly interior factor has the stronger bound. -/
def ZeroBound (w : List Bool) : Prop :=
  ∀ p z s,w=p++replicate z false++s → 0<z →
    2*z+1≤w.length ∧ (p≠[] → s≠[] → 2*z+2≤w.length)

theorem zeroBound_nil : ZeroBound [] := by
  intro p z s he hz
  have h:=congrArg List.length he
  simp at h
  omega

theorem ZeroBound.reverse {w : List Bool} (hw:ZeroBound w) :
    ZeroBound w.reverse := by
  intro p z s he hz
  have h : w=s.reverse++replicate z false++p.reverse := by
    have hh:=congrArg List.reverse he
    simpa [List.reverse_append,List.append_assoc] using hh
  obtain ⟨h1,h2⟩:=hw _ _ _ h hz
  constructor
  · simpa using h1
  · intro hp hs
    simpa using h2 (by simpa using hs) (by simpa using hp)

theorem collapse_reverse (l r : List Bool) :
    (collapse l r).reverse=collapse r.reverse l.reverse := by
  cases l with
  | nil => simp [collapse]
  | cons a l =>
    cases r with
    | nil => simp [collapse]
    | cons b r =>
      simp [collapse,List.reverse_append,List.append_assoc]
      simpa using (List.tail_reverse (l:=a::l)).symm

theorem collapse_len_interior {l r : List Bool} (hl:l≠[]) (hr:r≠[]) :
    (collapse l r).length+2=(l++[true]++r).length := by
  simp [collapse,hl,hr,List.length_dropLast,List.length_drop]
  have h1:=List.length_pos_iff.mpr hl
  have h2:=List.length_pos_iff.mpr hr
  omega

/-- Lift a zero-factor bound for a factor entirely on the left of a
deleted nonsingleton, including when it ends on the merged neighbor. -/
theorem zeroBound_left (p t r : List Bool) (z : ℕ) (hz:0<z)
    (h:ZeroBound (collapse (p++replicate z false++t) r)) :
    2*z+1≤(p++replicate z false++t++[true]++r).length ∧
    (p≠[] → 2*z+2≤(p++replicate z false++t++[true]++r).length) := by
  let l:=p++replicate z false++t
  have hln:l≠[] := by
    intro he;have hl:=congrArg List.length he
    simp [l] at hl;omega
  by_cases hr:r=[]
  · subst r
    have hh : collapse l []=l := by simp [collapse,hln]
    change ZeroBound (collapse l []) at h
    rw [hh] at h
    have h1:=(h p z t rfl hz).1
    simp [l] at h1
    simp;omega
  · have hn:=collapse_len_interior hln hr
    change ZeroBound (collapse l r) at h
    by_cases ht:t=[]
    · subst t
      have hd : l.dropLast=p++replicate (z-1) false := by
        dsimp [l]
        rw [List.append_nil,List.dropLast_append_of_ne_nil
          (show replicate z false≠[] by simp [show z≠0 by omega]),List.dropLast_replicate]
      have hc : collapse l r=p++replicate (z-1) false++([true]++r.drop 1) := by
        simp [collapse,hln,hr,hd,List.append_assoc]
      by_cases h1:z=1
      · subst z
        simp
        have hrp:=List.length_pos_iff.mpr hr
        constructor
        · omega
        · intro hp;have hpp:=List.length_pos_iff.mpr hp;omega
      · have hh:=h p (z-1) ([true]++r.drop 1) hc (by omega)
        have hlen : (collapse l r).length+2=(p++replicate z false++[true]++r).length := by
          simpa [l] using hn
        constructor
        · simp only [List.append_nil]
          omega
        · intro hp
          have h2:=hh.2 hp (by simp)
          simp only [List.append_nil]
          omega
    · have hd : l.dropLast=p++replicate z false++t.dropLast := by
        dsimp [l]
        rw [List.dropLast_append_of_ne_nil ht]
      have hc : collapse l r=p++replicate z false++(t.dropLast++[true]++r.drop 1) := by
        simp [collapse,hln,hr,hd,List.append_assoc]
      have hh:=h p z (t.dropLast++[true]++r.drop 1) hc hz
      constructor
      · change 2*z+1≤(l++[true]++r).length
        omega
      · intro hp
        have h2:=hh.2 hp (by simp)
        change 2*z+2≤(l++[true]++r).length
        omega

theorem zeroFactor_before (p s l r : List Bool) (z : ℕ)
    (he:p++replicate z false++s=l++[true]++r)
    (hle:p.length+z≤l.length) :
    ∃ t,l=p++replicate z false++t ∧ s=t++[true]++r := by
  have h: (p++replicate z false)++s=l++([true]++r) := by simpa [List.append_assoc] using he
  rcases List.append_eq_append_iff.mp h with ⟨t,hl,hs⟩|⟨t,hl,hs⟩
  · exact ⟨t,hl,by simpa [List.append_assoc] using hs⟩
  · have hlen:=congrArg List.length hl
    simp at hlen
    have ht : t=[] := List.length_eq_zero_iff.mp (by omega)
    subst t
    exact ⟨[],by simpa using hl.symm,by simpa using hs.symm⟩

theorem zeroFactor_not_cover (p s l r : List Bool) (z : ℕ)
    (he:p++replicate z false++s=l++[true]++r) :
    p.length+z≤l.length ∨ l.length<p.length := by
  by_contra hn
  have hl : p.length≤l.length := by omega
  have hu : l.length<p.length+z := by omega
  have h1 := split_true_index (l:=l) (r:=r)
  rw [←he] at h1
  simp only [List.getElem?_append,List.length_append,List.length_replicate,
    hu,hl,Nat.not_lt_of_ge hl,Nat.not_lt_of_ge (show p.length≤l.length by omega),
    ite_true,ite_false,List.getElem?_replicate] at h1
  have hz : l.length-p.length<z := by omega
  simp [hz] at h1

theorem zeroBound_step (l r : List Bool) (h:ZeroBound (collapse l r)) :
    ZeroBound (l++[true]++r) := by
  intro p z s he hz
  have hsplit:=zeroFactor_not_cover p s l r z he.symm
  rcases hsplit with hl|hr
  · obtain ⟨t,hl,hs⟩:=zeroFactor_before p s l r z he.symm hl
    subst l
    subst s
    have hh:=zeroBound_left p t r z hz h
    constructor
    · simpa [List.append_assoc] using hh.1
    · intro hp hs
      simpa [List.append_assoc] using hh.2 hp
  · have he' : s.reverse++replicate z false++p.reverse=r.reverse++[true]++l.reverse := by
      have hh:=congrArg List.reverse he
      simpa [List.reverse_append,List.append_assoc] using hh.symm
    have hlen:=congrArg List.length he
    simp at hlen
    have hle:s.reverse.length+z≤r.reverse.length := by simp;omega
    obtain ⟨t,hr',hp'⟩:=zeroFactor_before s.reverse p.reverse r.reverse l.reverse z he' hle
    have hrev : ZeroBound (collapse r.reverse l.reverse) := by rw [←collapse_reverse];exact h.reverse
    rw [hr'] at hrev
    have hh:=zeroBound_left s.reverse t l.reverse z hz hrev
    have hlen' : (s.reverse++replicate z false++t++[true]++l.reverse).length=
        (l++[true]++r).length := by rw [←hr'];simp;omega
    rw [hlen'] at hh
    constructor
    · exact hh.1
    · intro hp hs
      exact hh.2 (by simpa using hs)

theorem AWin.zeroBound {w : List Bool} (h:AWin w) : ZeroBound w := by
  induction h with
  | nil => exact zeroBound_nil
  | step l r h ih => exact zeroBound_step l r ih

/-- A literal zero interval is a consecutive singleton factor, not a
subsequence. -/
theorem zero_slice (w : List Bool) (i z : ℕ) (hi:i+z≤w.length)
    (h:∀ j<z,w[i+j]?=some false) :
    w=w.take i++replicate z false++w.drop (i+z) := by
  have hz:z≤(w.drop i).length := by simp;omega
  have htake:(w.drop i).take z=replicate z false := by
    apply List.ext_getElem (by simp [List.length_take];omega)
    intro j h1 h2
    have hj:j<z := by simpa using h2
    have hij:i+j<w.length := by omega
    have he:=h j hj
    rw [List.getElem?_eq_getElem hij] at he
    have hval : w[i+j]=false := Option.some.inj he
    simp [List.getElem_take,List.getElem_drop,hval]
  calc
    w = w.take i++w.drop i := (List.take_append_drop i w).symm
    _ = w.take i++((w.drop i).take z++(w.drop i).drop z) := by rw [List.take_append_drop z (w.drop i)]
    _ = _ := by rw [htake,List.drop_drop,List.append_assoc]

theorem get_false_of_no_true (w : List Bool) (i : ℕ) (hi:i<w.length)
    (h:w[i]?≠some true) : w[i]?=some false := by
  rw [List.getElem?_eq_getElem hi] at h ⊢
  cases he:w[i] <;> simp_all

/-- The median has a nonsingleton on each side (possibly itself), with
the two witness indices at distance at most half the odd length. -/
def OddWitness (w : List Bool) (m : ℕ) : Prop :=
  ∃ i j,i≤m ∧ m≤j ∧ w[i]?=some true ∧ w[j]?=some true ∧ j-i≤m

theorem zeroBound_witness (w : List Bool) (m : ℕ)
    (hlen:w.length=2*m+1) (h:ZeroBound w) : OddWitness w m := by
  classical
  have hL : ∃ i≤m,w[i]?=some true := by
    by_contra! hn
    have hf : ∀ j<m+1,w[0+j]?=some false := by
      intro j hj
      rw [zero_add]
      exact get_false_of_no_true w j (by omega) (hn j (by omega))
    have he:=zero_slice w 0 (m+1) (by omega) hf
    have hh:=(h (w.take 0) (m+1) (w.drop (m+1)) (by simpa using he) (by omega)).1
    omega
  have hR : ∃ j,m≤j ∧ j< w.length ∧ w[j]?=some true := by
    by_contra! hn
    have hf : ∀ j<m+1,w[m+j]?=some false := by
      intro j hj
      exact get_false_of_no_true w (m+j) (by omega) (hn (m+j) (by omega) (by omega))
    have he:=zero_slice w m (m+1) (by omega) hf
    have hh:=(h (w.take m) (m+1) (w.drop (m+(m+1))) he (by omega)).1
    omega
  by_cases hm:w[m]?=some true
  · exact ⟨m,m,le_rfl,le_rfl,hm,hm,by omega⟩
  · let PL (d : ℕ) : Prop := d≤m ∧ w[m-d]?=some true
    let PR (d : ℕ) : Prop := d≤m ∧ w[m+d]?=some true
    have heL : ∃ d,PL d := by
      obtain ⟨i,hi,ht⟩:=hL
      refine ⟨m-i,by omega,?_⟩
      rw [show m-(m-i)=i by omega];exact ht
    have heR : ∃ d,PR d := by
      obtain ⟨j,hj,hjw,ht⟩:=hR
      refine ⟨j-m,by omega,?_⟩
      rw [show m+(j-m)=j by omega];exact ht
    let a:=Nat.find heL
    let b:=Nat.find heR
    have ha : a≤m ∧ w[m-a]?=some true := Nat.find_spec heL
    have hb : b≤m ∧ w[m+b]?=some true := Nat.find_spec heR
    have hap:0<a := by
      by_contra! hn
      have hz:a=0 := by omega
      rw [hz,Nat.sub_zero] at ha
      exact hm ha.2
    have hbp:0<b := by
      by_contra! hn
      have hz:b=0 := by omega
      rw [hz,Nat.add_zero] at hb
      exact hm hb.2
    let i:=m-a
    let j:=m+b
    let z:=j-i-1
    have hif:i≤m := by dsimp [i];omega
    have hjf:m≤j := by dsimp [j];omega
    have hzp:0<z := by dsimp [z,i,j];omega
    have hjw:j<w.length := by dsimp [j];omega
    have hf (k : ℕ) (hk:k<z) : w[i+1+k]?=some false := by
      let t:=i+1+k
      have ht : i<t ∧ t<j := by dsimp [t,z] at *;omega
      have htw : t<w.length := by omega
      apply get_false_of_no_true w t htw
      intro htrue
      by_cases htm:t≤m
      · have hd:m-t<a := by dsimp [i] at ht;omega
        have hh : PL (m-t) := by
          dsimp [PL];rw [show m-(m-t)=t by omega]
          exact ⟨by omega,htrue⟩
        exact (Nat.find_min heL hd) hh
      · have hd:t-m<b := by dsimp [j] at ht;omega
        have hh : PR (t-m) := by
          dsimp [PR];rw [show m+(t-m)=t by omega]
          exact ⟨by omega,htrue⟩
        exact (Nat.find_min heR hd) hh
    have he:=zero_slice w (i+1) z (by dsimp [z];omega) hf
    have hp : w.take (i+1)≠[] := by
      intro he;have hlen':=congrArg List.length he
      simp [List.length_take,Nat.min_eq_left (by omega : i+1≤w.length)] at hlen' <;> omega
    have hs : w.drop (i+1+z)≠[] := by
      intro he;have hlen':=congrArg List.length he
      simp only [List.length_drop,List.length_nil] at hlen'
      dsimp [z] at hlen';omega
    have hh:=(h _ _ _ he hzp).2 hp hs
    exact ⟨i,j,hif,hjf,ha.2,hb.2,by dsimp [z] at hh;omega⟩

theorem split_at_true {w : List Bool} {i : ℕ} (h:w[i]?=some true) :
    w=w.take i++[true]++w.drop (i+1) := by
  have hi:i<w.length := List.getElem?_eq_some_iff.mp h |>.choose
  have he:w[i]=true := by
    rw [List.getElem?_eq_getElem hi] at h
    exact Option.some.inj h
  have hd:=List.drop_eq_getElem_cons hi
  rw [he] at hd
  have hh:=List.take_append_drop i w
  rw [hd] at hh
  simpa [List.append_assoc] using hh.symm

def delAt (w : List Bool) (i : ℕ) : List Bool :=
  collapse (w.take i) (w.drop (i+1))

theorem delAt_shape (w : List Bool) (i : ℕ) (hi:0 < i) (hir:i+1 < w.length) :
    delAt w i=(w.take i).dropLast++[true]++w.drop (i+2) := by
  have hl:(w.take i)≠[] := by
    intro h;have hh:=congrArg List.length h
    simp [List.length_take,Nat.min_eq_left (by omega : i≤w.length)] at hh
    omega
  have hr:(w.drop (i+1))≠[] := by
    intro h;have hh:=congrArg List.length h
    simp at hh;omega
  simp [delAt,collapse,hl,hr,List.drop_drop,Nat.add_assoc]

theorem delAt_length (w : List Bool) (i : ℕ) (hi:0 < i) (hir:i+1 < w.length) :
    (delAt w i).length=w.length-2 := by
  rw [delAt_shape w i hi hir]
  simp [List.length_take,Nat.min_eq_left (by omega : i≤w.length),List.length_dropLast]
  omega

theorem delAt_merged (w : List Bool) (i : ℕ) (hi:0 < i) (hir:i+1 < w.length) :
    (delAt w i)[i-1]?=some true := by
  rw [delAt_shape w i hi hir]
  have hl:((w.take i).dropLast).length=i-1 := by
    simp [List.length_dropLast,List.length_take,Nat.min_eq_left (by omega : i≤w.length)]
  rw [←hl]
  exact split_true_index

theorem delAt_right (w : List Bool) (i j : ℕ) (hi:0 < i) (hir:i+1 < w.length)
    (hij:i+2≤j) : (delAt w i)[j-2]?=w[j]? := by
  rw [delAt_shape w i hi hir,List.getElem?_append_right]
  · simp [List.getElem?_drop,List.length_dropLast,List.length_take,Nat.min_eq_left (by omega : i≤w.length)]
    congr 1
    omega
  · simp [List.length_dropLast,List.length_take,Nat.min_eq_left (by omega : i≤w.length)]
    omega

theorem delAt_win {w : List Bool} {i : ℕ} (ht:w[i]?=some true)
    (h:AWin (delAt w i)) : AWin w := by
  rw [split_at_true ht]
  exact AWin.step _ _ h

/-- Biedl et al.'s odd median strategy. If the median itself is a long
run, delete it. Otherwise delete the left witness; the merged run moves
one index left, the other witness moves two, and their distance decreases
by one along with the median index. -/
theorem witness_win (w : List Bool) (m : ℕ)
    (hlen:w.length=2*m+1) (hw:OddWitness w m) : AWin w := by
  induction m generalizing w with
  | zero =>
    obtain ⟨i,j,hi,hj,ht,ht',hd⟩:=hw
    have hi0:i=0 := by omega
    subst i
    cases w with
    | nil => simp at hlen
    | cons a xs =>
      have hx:xs=[] := by
        apply List.length_eq_zero_iff.mp
        change xs.length+1=1 at hlen
        omega
      subst xs
      simp at ht;subst a
      exact AWin.step [] [] .nil
  | succ m ih =>
    by_cases hm:w[m+1]?=some true
    · have hi:0<m+1 := by omega
      have hir:m+1+1<w.length := by omega
      have hn:=delAt_length w (m+1) hi hir
      have ht:=delAt_merged w (m+1) hi hir
      have hw' : OddWitness (delAt w (m+1)) m :=
        ⟨m,m,le_rfl,le_rfl,by simpa using ht,by simpa using ht,by omega⟩
      exact delAt_win hm (ih _ (by omega) hw')
    · obtain ⟨i,j,hi,hj,hti,htj,hgap⟩:=hw
      have hi':i<m+1 := by
        by_contra! h
        have he:i=m+1:=by omega
        subst i
        exact hm hti
      have hj':m+1<j := by
        by_contra! h
        have he:j=m+1:=by omega
        subst j
        exact hm htj
      have hip:0 < i := by omega
      have hir:i+1 < w.length := by omega
      have hij:i+2≤j := by omega
      have hn:=delAt_length w i hip hir
      have ht:=delAt_merged w i hip hir
      have htr:=(delAt_right w i j hip hir hij).trans htj
      have hw':OddWitness (delAt w i) m :=
        ⟨i-1,j-2,by omega,by omega,ht,htr,by omega⟩
      exact delAt_win hti (ih _ (by omega) hw')

theorem odd_criterion (w : List Bool) (m : ℕ) (hlen:w.length=2*m+1) :
    AWin w↔ZeroBound w :=
  ⟨AWin.zeroBound,fun h=>witness_win w m hlen (zeroBound_witness w m hlen h)⟩

def flagsLengths (w : List Bool) : List ℕ := w.map (fun b=>if b then 1 else 0)

theorem flagsLengths_flags (w : List Bool) : flags (flagsLengths w)=w := by
  unfold flags flagsLengths
  rw [List.map_map]
  calc
    _ = w.map id := by
      apply List.map_congr_left
      intro b hb
      cases b <;> rfl
    _ = _ := List.map_id _

/-- Concatenation is legal in the literal two-color game by choosing the
next run's initial color opposite to the preceding run's final color. -/
theorem AWin.append {a b : List Bool} (ha:AWin a) (hb:AWin b) : AWin (a++b) := by
  let A:=flagsLengths a
  let B:=flagsLengths b
  have h1 : Win (decode false A) := (win_decode_iff _ _).mpr (by simpa [A,flagsLengths_flags] using ha)
  have h2 : Win (decode (nextColor false A) B) := (win_decode_iff _ _).mpr (by simpa [B,flagsLengths_flags] using hb)
  have hh: Win (decode false (A++B)) := by
    rw [decode_append]
    exact (win_laws Bool).append h1 h2
  have h3: AWin (flags (A++B)) := (win_decode_iff _ _).mp hh
  have hf : flags (A++B)=a++b := by
    unfold flags
    rw [List.map_append]
    change flags A++flags B=_
    simp [A,B,flagsLengths_flags]
  rwa [hf] at h3

theorem liftTriple (p q : List Bool) (x y : Bool)
    (h:AWin (p++[true]++q)) : AWin (p++[x,true,y]++q) := by
  have hc : collapse (p++[x]) (y::q)=p++[true]++q := by
    simp [collapse]
  have hh:AWin (collapse (p++[x]) (y::q)) := by rwa [hc]
  simpa [List.append_assoc] using AWin.step (p++[x]) (y::q) hh

def EvenSplit (w : List Bool) : Prop :=
  ∃ a b,w=a++b ∧ a.length%2=1 ∧ b.length%2=1 ∧ AWin a ∧ AWin b

/-- A split of the contracted word lifts to the uncontracted word: assign
all three replaced flags to whichever side held the merged true flag. -/
theorem evenSplit_liftTriple (p q : List Bool) (x y : Bool)
    (h:EvenSplit (p++[true]++q)) : EvenSplit (p++[x,true,y]++q) := by
  obtain ⟨a,b,he,ha,hb,hwa,hwb⟩:=h
  have he' : p++(true::q)=a++b := by simpa [List.append_assoc] using he
  rcases List.append_eq_append_iff.mp he' with ⟨t,hat,hqb⟩|⟨t,hpt,hbt⟩
  · cases t with
    | nil =>
      simp at hat hqb
      subst a;subst b
      refine ⟨p,[x,true,y]++q,by simp [List.append_assoc],ha,?_,hwa,?_⟩
      · simp at hb ⊢;omega
      · exact liftTriple [] q x y hwb
    | cons c t =>
      simp at hqb
      obtain ⟨rfl,rfl⟩:=hqb
      subst a
      refine ⟨p++[x,true,y]++t,b,by simp [List.append_assoc],?_,hb,?_,hwb⟩
      · simp at ha ⊢;omega
      · exact liftTriple p t x y (by simpa [List.append_assoc] using hwa)
  · subst p;subst b
    refine ⟨a,t++[x,true,y]++q,by simp [List.append_assoc],ha,?_,hwa,?_⟩
    · simp at hb ⊢;omega
    · exact liftTriple t q x y (by simpa [List.append_assoc] using hwb)

theorem AWin.even_split {w : List Bool} (h:AWin w) :
    w.length%2=0 → w≠[] → EvenSplit w := by
  induction h with
  | nil => simp
  | step l r h ih =>
    intro he hn
    by_cases hl:l=[]
    · subst l
      have hh:AWin r := by simpa [collapse] using h
      refine ⟨[true],r,by simp,by decide,?_,AWin.step [] [] .nil,hh⟩
      simp at he ⊢;omega
    · by_cases hr:r=[]
      · subst r
        have hh:AWin l := by simpa [collapse,hl] using h
        refine ⟨l,[true],by simp,?_,by decide,hh,AWin.step [] [] .nil⟩
        simp at he ⊢;omega
      · obtain ⟨p,x,rfl⟩ : ∃ p x,l=p++[x] :=
          ⟨l.dropLast,l.getLast hl,(List.dropLast_append_getLast hl).symm⟩
        cases r with
        | nil => contradiction
        | cons y q =>
          have hc : collapse (p++[x]) (y::q)=p++[true]++q := by simp [collapse]
          have hp : (collapse (p++[x]) (y::q)).length%2=0 := by
            rw [hc];simp at he ⊢;omega
          have hh:=ih hp (by rw [hc];simp)
          rw [hc] at hh
          simpa [List.append_assoc] using evenSplit_liftTriple p q x y hh

/-- Biedl et al.'s even-run split theorem, for every positive even number
of runs. Empty input is recognized separately. -/
theorem even_criterion (w : List Bool) (he:w.length%2=0) (hn:w≠[]) :
    AWin w ↔ EvenSplit w := by
  constructor
  · exact fun h=>h.even_split he hn
  · rintro ⟨a,b,rfl,ha,hb,hwa,hwb⟩
    exact hwa.append hwb

#print axioms AWin.zeroBound
#print axioms zeroBound_witness
#print axioms witness_win
#print axioms odd_criterion
#print axioms even_criterion
end ClickomaniaBinaryRuns

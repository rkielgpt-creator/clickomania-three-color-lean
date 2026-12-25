module
public import Mathlib.Data.List.Basic
public import SameGame.Game
public import ClickomaniaPumping
public import Mathlib.Tactic
@[expose] public section

namespace ClickomaniaBinaryRuns
open List

/-- Boolean run description: true means length at least two. At an
interior deletion the two neighboring binary runs merge to a long run. -/
def collapse (l r : List Bool) : List Bool :=
  if l=[] then r else if r=[] then l else l.dropLast++[true]++r.drop 1

inductive AWin : List Bool→Prop where
  | nil : AWin []
  | step (l r : List Bool) (h : AWin (collapse l r)) : AWin (l++[true]++r)

theorem step_of_nonempty {w} (h : AWin w) (hne : w≠[]) :
    ∃ l r,w=l++[true]++r ∧ AWin (collapse l r) := by
  cases h with
  | nil => contradiction
  | step l r h => exact ⟨l,r,rfl,h⟩

def one (i k : ℕ) : List Bool := replicate i false++[true]++replicate k false
def two (i j k : ℕ) : List Bool :=
  replicate i false++[true]++replicate j false++[true]++replicate k false

theorem split_true_index {l r : List Bool} : (l++[true]++r)[l.length]?=some true := by
  rw [List.append_assoc,List.getElem?_append_right (by omega)]
  simp

theorem one_true_index {i k j : ℕ} (h : (one i k)[j]?=some true) : j=i := by
  simp only [one,List.getElem?_append,List.length_append,List.length_replicate,
    List.length_singleton,List.getElem?_replicate] at h
  split_ifs at h <;> simp_all <;> omega

theorem two_true_index {i j k s : ℕ} (h : (two i j k)[s]?=some true) :
    s=i ∨ s=i+j+1 := by
  simp only [two,List.getElem?_append,List.length_append,List.length_replicate,
    List.length_singleton,List.getElem?_replicate] at h
  split_ifs at h <;> simp_all <;> omega

theorem one_split {i k} {l r : List Bool} (he : one i k=l++[true]++r) :
    l=replicate i false ∧ r=replicate k false := by
  have hi : l.length=i := one_true_index (by rw [he];exact split_true_index)
  have h : l++(true::r)=replicate i false++(true::replicate k false) := by
    simpa [one,List.append_assoc] using he.symm
  obtain ⟨hl,hr⟩:=List.append_inj h (by simp [hi])
  exact ⟨hl,(List.cons.inj hr).2⟩

theorem two_split {i j k} {l r : List Bool} (he : two i j k=l++[true]++r) :
    (l=replicate i false ∧ r=one j k) ∨ (l=one i j ∧ r=replicate k false) := by
  have hi := two_true_index (i:=i) (j:=j) (k:=k) (s:=l.length) (by rw [he];exact split_true_index)
  rcases hi with hi|hi
  · left
    have h : l++(true::r)=replicate i false++(true::one j k) := by
      simpa [two,one,List.append_assoc] using he.symm
    obtain ⟨hl,hr⟩:=List.append_inj h (by simp [hi])
    exact ⟨hl,(List.cons.inj hr).2⟩
  · right
    have h : l++(true::r)=one i j++(true::replicate k false) := by
      simpa [two,one,List.append_assoc] using he.symm
    obtain ⟨hl,hr⟩:=List.append_inj h (by simp [hi,one];omega)
    exact ⟨hl,(List.cons.inj hr).2⟩

theorem all_single (n : ℕ) : AWin (replicate n false) ↔ n=0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨l,r,he,hw⟩:=step_of_nonempty h (by simp [hn])
    have ht : true∈replicate n false := by rw [he];simp
    simp at ht
  · rintro rfl; exact .nil

theorem one_collapse (i k : ℕ) :
    collapse (replicate i false) (replicate k false) =
      if i=0 then replicate k false else if k=0 then replicate i false else one (i-1) (k-1) := by
  cases i with
  | zero => simp [collapse]
  | succ i =>
    cases k with
    | zero => simp [collapse]
    | succ k => simp [collapse,one,List.replicate_succ]

theorem one_win (i k : ℕ) : AWin (one i k) ↔ i=k := by
  induction i generalizing k with
  | zero =>
    constructor
    · intro h
      obtain ⟨l,r,he,hw⟩:=step_of_nonempty h (by simp [one])
      obtain ⟨rfl,rfl⟩:=one_split he
      rw [one_collapse] at hw
      simp at hw
      exact (all_single k).mp hw |>.symm
    · intro hk
      subst k
      exact AWin.step [] [] .nil
  | succ i ih =>
    cases k with
    | zero =>
      constructor
      · intro h
        obtain ⟨l,r,he,hw⟩:=step_of_nonempty h (by simp [one])
        obtain ⟨rfl,rfl⟩:=one_split he
        rw [one_collapse] at hw
        simp only [Nat.succ_ne_zero,ite_false,ite_true] at hw
        exact (all_single (i+1)).mp hw
      · intro he; omega
    | succ k =>
      constructor
      · intro h
        obtain ⟨l,r,he,hw⟩:=step_of_nonempty h (by simp [one])
        obtain ⟨rfl,rfl⟩:=one_split he
        rw [one_collapse] at hw
        simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at hw
        exact congrArg Nat.succ ((ih k).mp hw)
      · intro he
        have hwin : AWin (one i k) := (ih k).mpr (by omega)
        have hc : AWin (collapse (replicate (i+1) false) (replicate (k+1) false)) := by
          rw [one_collapse]; simpa using hwin
        exact .step _ _ hc

theorem two_step_iff (i j k : ℕ) :
    AWin (two i j k) ↔
      AWin (collapse (replicate i false) (one j k)) ∨
      AWin (collapse (one i j) (replicate k false)) := by
  constructor
  · intro h
    obtain ⟨l,r,he,hw⟩:=step_of_nonempty h (by simp [two])
    obtain h|h:=two_split he
    · rcases h with ⟨rfl,rfl⟩; exact Or.inl hw
    · rcases h with ⟨rfl,rfl⟩; exact Or.inr hw
  · rintro (h|h)
    · simpa [two,one,List.append_assoc] using AWin.step _ _ h
    · simpa [two,one,List.append_assoc] using AWin.step _ _ h

theorem left_collapse (i j k : ℕ) :
    collapse (replicate i false) (one j k) =
      if i=0 then one j k else if j=0 then one (i-1) k else two (i-1) (j-1) k := by
  cases i with
  | zero => simp [collapse]
  | succ i =>
    cases j with
    | zero => simp [collapse,one,List.replicate_succ]
    | succ j => simp [collapse,one,two,List.replicate_succ,List.append_assoc]

theorem right_collapse (i j k : ℕ) :
    collapse (one i j) (replicate k false) =
      if k=0 then one i j else if j=0 then one i (k-1) else two i (j-1) (k-1) := by
  cases k with
  | zero => simp [collapse,one]
  | succ k =>
    cases j with
    | zero => simp [collapse,one,List.replicate_succ,List.append_assoc]
    | succ j =>
      have hl : (one i (j+1)).dropLast = one i j := by
        rw [one, List.replicate_succ', ← List.append_assoc, List.dropLast_concat]
        rfl
      have hln : one i (j+1) ≠ [] := by simp [one]
      have hrn : replicate (k+1) false ≠ [] := by simp
      simp only [collapse,hln,hrn,ite_false,Nat.succ_ne_zero,Nat.add_sub_cancel,hl]
      simp [one,two,List.replicate_succ,List.append_assoc]

/-- Exact classification of the odd-run two-long-run sector. -/
theorem two_win_odd (i j k : ℕ) (hodd : (i+j+k)%2=1) :
    AWin (two i j k) ↔ i ≤ j + k + 1 ∧ j + 1 ≤ i + k ∧ k ≤ i + j + 1 := by
  induction j generalizing i k with
  | zero =>
    rw [two_step_iff,left_collapse,right_collapse]
    simp only [ite_true]
    split_ifs <;> simp only [one_win] <;> omega
  | succ j ih =>
    rw [two_step_iff,left_collapse,right_collapse]
    by_cases hi:i=0 <;> by_cases hk:k=0
    · subst i;subst k
      simp [one_win]
    · subst i
      simp only [ite_true,hk,ite_false,Nat.succ_ne_zero,Nat.add_sub_cancel]
      rw [one_win,ih 0 (k-1) (by omega)]
      omega
    · subst k
      simp only [ite_true,hi,ite_false,Nat.succ_ne_zero,Nat.add_sub_cancel]
      rw [one_win,ih (i-1) 0 (by omega)]
      omega
    · simp only [hi,hk,ite_false,Nat.succ_ne_zero,Nat.add_sub_cancel]
      rw [ih (i-1) k (by omega),ih i (k-1) (by omega)]
      omega

/-- Each integer records the number of extra letters after the initial letter
of its run; even a zero therefore describes a nonempty run. -/
def decode (a : Bool) : List ℕ → List Bool
  | [] => []
  | n::r => replicate (n+1) a ++ decode (!a) r

def nextColor (a : Bool) : List ℕ → Bool
  | [] => a
  | _::r => nextColor (!a) r

def flags (r : List ℕ) : List Bool := r.map (fun n => decide (0<n))

@[simp] theorem decode_nil (a : Bool) : decode a [] = [] := rfl
@[simp] theorem decode_cons (a : Bool) (n : ℕ) (r : List ℕ) :
    decode a (n::r) = a :: (replicate n a ++ decode (!a) r) := by
  simp [decode, List.replicate_succ]

theorem decode_eq_nil_iff (a : Bool) (r : List ℕ) : decode a r=[] ↔ r=[] := by
  cases r <;> simp

theorem decode_append (a : Bool) (l r : List ℕ) :
    decode a (l++r) = decode a l ++ decode (nextColor a l) r := by
  induction l generalizing a with
  | nil => simp [nextColor]
  | cons n l ih => simp [decode,nextColor,ih,List.replicate_succ,List.append_assoc]

theorem nextColor_append (a : Bool) (l r : List ℕ) :
    nextColor a (l++r) = nextColor (nextColor a l) r := by
  induction l generalizing a with
  | nil => rfl
  | cons n l ih => exact ih (!a)

theorem decode_from_head (a : Bool) (r : List Bool) :
    ∃ L, decode a L=a::r := by
  induction r generalizing a with
  | nil => exact ⟨[0],by simp⟩
  | cons b r ih =>
    obtain ⟨L,hL⟩:=ih b
    cases L with
    | nil => simp at hL
    | cons n L =>
      by_cases h:a=b
      · subst b
        exact ⟨(n+1)::L,by rw [←hL];simp [List.replicate_succ]⟩
      · have h' : (!a)=b := by cases a <;> cases b <;> simp_all
        exact ⟨0::n::L,by rw [decode_cons]; simp only [replicate_zero,nil_append]; rw [h',hL]⟩

theorem decode_exists (w : List Bool) : ∃ a L,decode a L=w := by
  cases w with
  | nil => exact ⟨false,[],rfl⟩
  | cons a w =>
    obtain ⟨L,hL⟩:=decode_from_head a w
    exact ⟨a,L,hL⟩

theorem decode_takeWhile (a : Bool) (n : ℕ) (r : List ℕ) :
    (decode a (n::r)).takeWhile (· == a) = replicate (n+1) a := by
  rw [decode,List.takeWhile_append_of_pos]
  · have he : (decode (!a) r).takeWhile (· == a) = [] := by
      cases r <;> cases a <;> simp
    simp [he]
  · intro b hb
    obtain rfl := List.eq_of_mem_replicate hb
    simp

theorem decode_inj (a : Bool) {l r : List ℕ} (h:decode a l=decode a r) : l=r := by
  induction l generalizing a r with
  | nil => exact ((decode_eq_nil_iff a r).mp h.symm).symm
  | cons n l ih =>
    cases r with
    | nil => simp at h
    | cons m r =>
      have ht := congrArg (List.takeWhile (· == a)) h
      rw [decode_takeWhile,decode_takeWhile] at ht
      have hn:=congrArg List.length ht
      simp at hn
      subst m
      have he:decode (!a) l=decode (!a) r := by
        simp only [decode] at h
        exact List.append_inj_right h rfl
      rw [ih (!a) he]

theorem flags_invariant {a b : Bool} {l r : List ℕ} (h:decode a l=decode b r) :
    flags l=flags r := by
  cases l with
  | nil =>
    have hr := (decode_eq_nil_iff b r).mp h.symm
    simp [hr]
  | cons n l =>
    cases r with
    | nil => simp at h
    | cons m r =>
      have hab: a=b := by simpa using congrArg List.head? h
      subst b
      rw [decode_inj a h]

theorem decode_last {a : Bool} {l : List ℕ} (hl : l ≠ []) :
    ∃ u, decode a l = u ++ [!(nextColor a l)] := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l n ih =>
    rw [decode_append,nextColor_append]
    simp only [nextColor,Bool.not_not,decode_nil,decode_cons,append_nil]
    refine ⟨decode a l ++ replicate n (nextColor a l),?_⟩
    rw [List.append_assoc,← List.replicate_succ',List.replicate_succ]

theorem decode_left_boundary {a b : Bool} {l : List ℕ}
    (hl : ¬∃ u,decode b l=u++[a]) (hne:l≠[]) :
    nextColor b l=a := by
  obtain ⟨u,hu⟩:=decode_last (a:=b) hne
  by_contra h
  have hb : (!nextColor b l)=a := by
    cases h0:nextColor b l <;> cases a <;> simp_all
  exact hl ⟨u,by simpa [hb] using hu⟩

theorem decode_left_maximal (b : Bool) (l : List ℕ) :
    ¬∃ u,decode b l=u++[nextColor b l] := by
  rintro ⟨u,hu⟩
  by_cases h:l=[]
  · subst l; simp at hu
  obtain ⟨v,hv⟩:=decode_last (a:=b) h
  have e := hv.symm.trans hu
  have e' := congrArg List.getLast? e
  cases he:nextColor b l <;> simp_all

theorem decode_right_maximal (a : Bool) (r : List ℕ) :
    ¬∃ v,decode (!a) r=a::v := by
  cases r with
  | nil => simp
  | cons n r => cases a <;> simp

/-- The literal concatenation after deletion is represented by exactly the
Boolean collapse, without discarding the identities or lengths of any other
runs. The initial letter can change after deletion of the first run. -/
theorem decode_collapse (b : Bool) (l r : List ℕ) :
    ∃ c M,decode c M = decode b l ++ decode (!(nextColor b l)) r ∧
      flags M=collapse (flags l) (flags r) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨!b,r,by simp [nextColor],by simp [flags,collapse]⟩
  | append_singleton p n ih =>
    cases r with
    | nil => exact ⟨b,p++[n],by simp,by simp [flags,collapse]⟩
    | cons m t =>
      refine ⟨b,p++(n+m+1)::t,?_,?_⟩
      · rw [decode_append,decode_append,nextColor_append]
        simp only [nextColor,Bool.not_not]
        simp only [decode,List.append_assoc]
        rw [show n+m+1+1=(n+1)+(m+1) by omega]
        simp only [List.replicate_add,List.append_assoc,List.nil_append]
      · have hl : flags (p++[n]) ≠ [] := by simp [flags]
        have hr : flags (m::t) ≠ [] := by simp [flags]
        simp [collapse,flags]

theorem decode_move (b : Bool) (l : List ℕ) (n : ℕ) (r : List ℕ) :
    decode b (l++n::r) =
      decode b l ++ replicate (n+1) (nextColor b l) ++
        decode (!(nextColor b l)) r := by
  rw [decode_append,decode,List.append_assoc]

theorem raw_step_description (l r : List Bool) (a : Bool)
    (hl : ¬∃ u,l=u++[a]) (hr : ¬∃ v,r=a::v) :
    ∃ b L R, decode b L=l ∧ decode (!a) R=r ∧ nextColor b L=a := by
  have hleft : ∃ b L,decode b L=l ∧ nextColor b L=a := by
    by_cases he:l=[]
    · exact ⟨a,[],by simp [he],rfl⟩
    obtain ⟨b,L,hL⟩:=decode_exists l
    refine ⟨b,L,hL,decode_left_boundary (by simpa [hL] using hl) ?_⟩
    intro h;subst L;simp at hL;exact he hL
  have hright : ∃ R,decode (!a) R=r := by
    cases r with
    | nil => exact ⟨[],rfl⟩
    | cons x v =>
      have hx : x≠a := by intro h;subst x;exact hr ⟨v,rfl⟩
      have hxa:x=(!a) := by cases x <;> cases a <;> simp_all
      subst x
      exact decode_from_head _ _
  obtain ⟨b,L,hL,hn⟩:=hleft
  obtain ⟨R,hR⟩:=hright
  exact ⟨b,L,R,hL,hR,hn⟩

theorem win_flags_of_decode {w : List Bool} (h : SameGame.Win w) :
    ∀ b L,decode b L=w→AWin (flags L) := by
  induction h with
  | nil =>
    intro b L he
    have e:= (decode_eq_nil_iff b L).mp he
    subst L
    exact .nil
  | step l r a k hl hr rest ih =>
    intro b L he
    obtain ⟨c,P,Q,hP,hQ,hc⟩:=raw_step_description l r a hl hr
    have hd : decode c (P++(k+1)::Q)=l++replicate (k+2) a++r := by
      rw [decode_move,hP,hc,hQ]
    obtain ⟨v,M,hm,hflags⟩:=decode_collapse c P Q
    rw [hP,hc,hQ] at hm
    have hwin:=ih v M hm
    rw [hflags] at hwin
    have hf:=flags_invariant (he.trans hd.symm)
    rw [hf]
    simpa [flags] using AWin.step (flags P) (flags Q) hwin

theorem flags_split {L : List ℕ} {p q : List Bool}
    (h:flags L=p++[true]++q) :
    ∃ P n Q,L=P++n::Q ∧ flags P=p ∧ 0<n ∧ flags Q=q := by
  rw [List.append_assoc] at h
  obtain ⟨P,T,rfl,hp,ht⟩:=List.map_eq_append_iff.mp h
  obtain ⟨n,Q,rfl,hn,hq⟩:=List.map_eq_cons_iff.mp (by simpa using ht)
  exact ⟨P,n,Q,rfl,hp,by simpa using hn,hq⟩

theorem decode_win_of_flags {F : List Bool} (h : AWin F) :
    ∀ b L,flags L=F→SameGame.Win (decode b L) := by
  induction h with
  | nil =>
    intro b L he
    have e:L=[] := by simpa [flags] using he
    subst L
    exact .nil
  | step l r rest ih =>
    intro b L he
    obtain ⟨P,n,Q,rfl,rfl,hn,rfl⟩:=flags_split he
    obtain ⟨v,M,hm,hflags⟩:=decode_collapse b P Q
    have hw:=ih v M hflags
    rw [hm] at hw
    rw [decode_move]
    have e : n+1=(n-1)+2 := by omega
    rw [e]
    exact .step _ _ _ _ (decode_left_maximal b P) (decode_right_maximal _ Q) hw

/-- Exact correspondence with the original maximal-run deletion game. -/
theorem win_decode_iff (b : Bool) (L : List ℕ) :
    SameGame.Win (decode b L) ↔ AWin (flags L) :=
  ⟨fun h=>win_flags_of_decode h b L rfl,fun h=>decode_win_of_flags h b L rfl⟩

/-- Literal two-double-run test word from the paper. -/
def z (i j k : ℕ) : List Bool :=
  decode false (replicate i 0++[1]++replicate j 0++[1]++replicate k 0)

theorem z_win_iff (i j k : ℕ) (hodd : (i+j+k)%2=1) :
    SameGame.Win (z i j k) ↔ i ≤ j+k+1 ∧ j+1 ≤ i+k ∧ k ≤ i+j+1 := by
  rw [z,win_decode_iff]
  simpa [flags,two] using two_win_odd i j k hodd

theorem prefix_z (i j k : ℕ) : ∃ u,z i j k=z i j 0++u := by
  unfold z
  simp only [replicate_zero,append_nil]
  rw [decode_append]
  exact ⟨_,rfl⟩

theorem prefix_full_iff (i j k : ℕ) (hodd : (i+j)%2=1) (heven : k%2=0) :
    (SameGame.Win (z i j 0) ∧ SameGame.Win (z i j k)) ↔
      i=j+1 ∧ k≤2*j+2 := by
  rw [z_win_iff i j 0 (by omega),z_win_iff i j k (by omega)]
  omega

/-- Equality of the paper's simultaneous prefix/full winning condition and
the auxiliary language that violates the context-free pumping lemma. -/
theorem D_iff_win (w : List ClickomaniaPumping.ABC) :
    ClickomaniaPumping.D w ↔ ∃ i j k : ℕ,
      (i+j)%2=1 ∧ k%2=0 ∧
      w=replicate i .a++replicate j .b++replicate k .c ∧
      SameGame.Win (z i j 0) ∧ SameGame.Win (z i j k) := by
  constructor
  · rintro ⟨j,t,ht,rfl⟩
    refine ⟨j+1,j,2*t,by omega,by omega,rfl,?_⟩
    exact (prefix_full_iff _ _ _ (by omega) (by omega)).mpr ⟨rfl,by omega⟩
  · rintro ⟨i,j,k,ho,he,rfl,hw⟩
    obtain ⟨rfl,hk⟩:=(prefix_full_iff i j k ho he).mp hw
    exact ⟨j,k/2,by omega,by rw [show 2*(k/2)=k by omega]⟩

end ClickomaniaBinaryRuns

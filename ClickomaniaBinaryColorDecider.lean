module
public import ClickomaniaBinaryColorCriterion
public import ClickomaniaMachineBounds
public import ClickomaniaRAM
@[expose] public section
namespace ClickomaniaBinaryRuns
open List SameGame
set_option maxHeartbeats 1000000

/-- Mathematical length of the first monochromatic run. The pointer
implementation below does not construct the takeWhile prefix. -/
def firstRunLength (w : List Bool) : ℕ :=
  match w.head? with
  | none => 0
  | some a => (w.takeWhile (· == a)).length

theorem takeWhile_len (p : Bool→Bool) (w : List Bool) : (w.takeWhile p).length ≤ w.length := by
  induction w with
  | nil => simp
  | cons a xs ih =>
    rw [List.takeWhile_cons]
    split <;> simp_all <;> omega

theorem firstRunLength_le (w : List Bool) : firstRunLength w ≤ w.length := by
  cases w with
  | nil => simp [firstRunLength]
  | cons a xs =>
    simp [firstRunLength]
    exact takeWhile_len _ _

theorem firstRunLength_pos {w : List Bool} (h:w≠[]) : 0< firstRunLength w := by
  cases w with
  | nil => contradiction
  | cons a xs => simp [firstRunLength,List.takeWhile_cons]

theorem firstRunLength_decode (a : Bool) (n : ℕ) (L : List ℕ) :
    firstRunLength (decode a (n::L))=n+1 := by
  have hh:(decode a (n::L)).head?=some a := by simp [decode_cons]
  rw [firstRunLength,hh]
  change ((decode a (n::L)).takeWhile (·==a)).length=n+1
  rw [decode_takeWhile,List.length_replicate]

theorem decode_drop_run (a : Bool) (n : ℕ) (L : List ℕ) :
    (decode a (n::L)).drop (n+1)=decode (!a) L := by
  rw [decode]
  simpa using List.drop_left (l₁:=replicate (n+1) a) (l₂:=decode (!a) L)

theorem decode_run_count_le (a : Bool) (L : List ℕ) : L.length ≤ (decode a L).length := by
  induction L generalizing a with
  | nil => simp
  | cons n L ih =>
    simp only [decode,List.length_append,List.length_replicate,List.length_cons]
    have hh:=ih (!a);omega

/-- A query sink records the number of completed runs and the long flag of
one requested run. Each observed run updates at most two live words. -/
def visitFlag (target : ℕ) (s : ℕ×Bool) (b : Bool) : ℕ×Bool :=
  (s.1+1,if s.1=target then b else s.2)

def querySuffix (w : List Bool) (target : ℕ) (s : ℕ×Bool) : ℕ×Bool :=
  if h:w=[] then s
  else let k:=firstRunLength w
    querySuffix (w.drop k) target (visitFlag target s (decide (1< k)))
termination_by w.length
decreasing_by
  have hp:=firstRunLength_pos h
  have hl:=List.length_pos_iff.mpr h
  simp only [List.length_drop];omega

theorem querySuffix_decode (a : Bool) (L : List ℕ) (target : ℕ) (s : ℕ×Bool) :
    querySuffix (decode a L) target s=(flags L).foldl (visitFlag target) s := by
  induction L generalizing a s with
  | nil => rw [querySuffix];rfl
  | cons n L ih =>
    have hn : decode a (n::L)≠[] := by simp
    rw [querySuffix,dif_neg hn]
    dsimp
    rw [firstRunLength_decode,decode_drop_run,ih]
    simp [flags,visitFlag]

theorem visitFlag_count (F : List Bool) (target : ℕ) (s : ℕ×Bool) :
    (F.foldl (visitFlag target) s).1=s.1+F.length := by
  induction F generalizing s with
  | nil => simp
  | cons b F ih => simp [ih,visitFlag];omega

theorem visitFlag_select (F : List Bool) (target i : ℕ) (b : Bool) :
    (F.foldl (visitFlag target) (i,b)).2 =
      if i ≤ target then (F[target-i]?).getD b else b := by
  induction F generalizing i b with
  | nil => simp
  | cons c F ih =>
    simp only [List.foldl_cons,visitFlag,ih]
    rcases Nat.lt_trichotomy target i with h|rfl|h
    · simp [Nat.not_le_of_gt h,show i≠target by omega,show ¬i+1 ≤ target by omega]
    · simp [show ¬target+1 ≤ target by omega]
    · have he:target-i=(target-(i+1))+1 := by omega
      rw [if_pos (by omega : i ≤ target),if_pos (by omega : i+1 ≤ target),
        if_neg (by omega : i≠target),he,List.getElem?_cons_succ]

/-- Tail-recursive run-end finder, using a read-only input pointer and
one color bit. It never stores the intervening run. -/
def sameScan (input : List Bool) (a : Bool) (p f : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun q => q)
    (fun _ rec q => if input[q]?=some a then rec (q+1) else q) f p

theorem sameScan_succ (input : List Bool) (a : Bool) (p f : ℕ) :
    sameScan input a p (f+1) = (if input[p]?=some a then sameScan input a (p+1) f else p) := rfl

theorem sameScan_ge (input : List Bool) (a : Bool) (p f : ℕ) :
    p ≤ sameScan input a p f := by
  induction f generalizing p with
  | zero => exact le_rfl
  | succ f ih =>
    rw [sameScan_succ]
    split
    · exact (Nat.le_succ p).trans (ih _)
    · exact le_rfl

theorem sameScan_correct (input : List Bool) (a : Bool) (p f : ℕ)
    (hf:f=(input.drop p).length) :
    sameScan input a p f=p+((input.drop p).takeWhile (·==a)).length := by
  induction f generalizing p with
  | zero =>
    have he:input.drop p=[]:=List.length_eq_zero_iff.mp hf.symm
    simp [sameScan,he]
  | succ f ih =>
    cases h:input.drop p with
    | nil => simp [h] at hf
    | cons b xs =>
      have hr:input[p]?=some b := by
        have hh:=congrArg (fun w : List Bool=>w[0]?) h
        simpa [List.getElem?_drop] using hh
      have ht:input.drop (p+1)=xs := by
        have hh:=congrArg List.tail h
        simpa [List.tail_drop] using hh
      have hlen:f=(input.drop (p+1)).length := by simp [h,ht] at hf ⊢;omega
      rw [sameScan_succ,hr]
      by_cases hb:b=a
      · simp [hb,ih _ hlen,ht,List.takeWhile_cons];omega
      · simp [hb,List.takeWhile_cons]

/-- The actual pointer-only query procedure. The initial input is fixed,
and only the current position, remaining-letters word, run count and selected
flag are carried between scans. The scan's temporary color/end pointer are
discarded when the next run begins. -/
def pointerQuery (input : List Bool) (target p fuel : ℕ) (s : ℕ×Bool) : ℕ×Bool :=
  if fuel=0 then s
  else let a:=input[p]?.getD false
    let e:=sameScan input a p fuel
    if h:e=p then s
    else pointerQuery input target e (fuel-(e-p)) (visitFlag target s (decide (1< e-p)))
termination_by fuel
decreasing_by
  have he:=sameScan_ge input (input[p]?.getD false) p fuel
  dsimp [e,a] at h ⊢
  omega

theorem pointerQuery_correct (input : List Bool) (target p fuel : ℕ) (s : ℕ×Bool)
    (hf:fuel=(input.drop p).length) :
    pointerQuery input target p fuel s=querySuffix (input.drop p) target s := by
  induction fuel using Nat.strongRecOn generalizing p s with
  | ind fuel ih =>
    rw [pointerQuery,querySuffix]
    by_cases hz:fuel=0
    · have he:input.drop p=[]:=List.length_eq_zero_iff.mp (by omega)
      simp [hz,he]
    · have he:input.drop p≠[] := by intro hh;simp [hh] at hf;omega
      rw [if_neg hz,dif_neg he]
      dsimp
      let k:=firstRunLength (input.drop p)
      have hk:0< k := firstRunLength_pos he
      have hkl:k ≤ fuel := by
        have hh:=firstRunLength_le (input.drop p);omega
      have hscan : sameScan input (input[p]?.getD false) p fuel=p+k := by
        rw [sameScan_correct input _ p fuel hf]
        congr 1
        cases h:input.drop p with
        | nil => contradiction
        | cons a xs =>
          have hr:input[p]?=some a := by
            have hh:=congrArg (fun w : List Bool=>w[0]?) h
            simpa [List.getElem?_drop] using hh
          simp [hr,k,firstRunLength,h]
      rw [hscan,if_neg (by omega : p+k≠p)]
      have hsub:p+k-p=k:=by omega
      rw [hsub]
      have hlt:fuel-k< fuel := by omega
      have hlen:fuel-k=(input.drop (p+k)).length := by
        simp only [List.length_drop] at hf ⊢;omega
      rw [ih _ hlt _ _ hlen,List.drop_drop]

def runQuery (input : List Bool) (target : ℕ) : ℕ×Bool :=
  pointerQuery input target 0 input.length (0,false)

theorem runQuery_decode (a : Bool) (L : List ℕ) (target : ℕ) :
    runQuery (decode a L) target=(L.length,(flags L)[target]?.getD false) := by
  rw [runQuery,pointerQuery_correct _ _ _ _ _ (by simp),List.drop_zero,querySuffix_decode]
  apply Prod.ext
  · simpa [flags] using visitFlag_count (flags L) target (0,false)
  · simpa using visitFlag_select (flags L) target 0 false

def runCount (input : List Bool) : ℕ := (runQuery input 0).1

def flagQuery (input : List Bool) (i : ℕ) : Bool := (runQuery input i).2

theorem runCount_eq (a : Bool) (L : List ℕ) : runCount (decode a L)=L.length := by
  rw [runCount,runQuery_decode]

theorem flagQuery_eq (a : Bool) (L : List ℕ) (i : ℕ) :
    flagQuery (decode a L) i=(flags L)[i]?.getD false := by
  rw [flagQuery,runQuery_decode]

/-- For a requested odd segment of 2m+1 runs, enumerate two witness indices
around the median and query their long flags. The two bounded loops are
counter loops and never store the set of candidates. Replaying the input
scan per queried flag deliberately spends polynomial time, not more space. -/
def oddTest (input : List Bool) (start m : ℕ) : Bool :=
  (List.range (m+1)).any (fun i=>
    (List.range (m+1)).any (fun d=>
      decide (m+d-i ≤ m) && flagQuery input (start+i) && flagQuery input (start+m+d)))

def flagSlice (w : List Bool) (s len : ℕ) : List Bool := (w.drop s).take len

theorem oddTest_correct (a : Bool) (L : List ℕ) (s m : ℕ)
    (h:s+(2*m+1) ≤ L.length) :
    oddTest (decode a L) s m=true ↔ OddWitness (flagSlice (flags L) s (2*m+1)) m := by
  rw [oddTest,List.any_eq_true]
  constructor
  · rintro ⟨i,hi,ht⟩
    obtain ⟨d,hd,hc⟩:=List.any_eq_true.mp ht
    have hi':i ≤ m := by simpa [List.mem_range] using hi
    have hd':d ≤ m := by simpa [List.mem_range] using hd
    simp only [Bool.and_eq_true,decide_eq_true_eq,flagQuery_eq] at hc
    have hiw:s+i<(flags L).length := by simp [flags];omega
    have hjw:s+(m+d)<(flags L).length := by simp [flags];omega
    have hleft:(flags L)[s+i]?=some true := by
      rw [List.getElem?_eq_getElem hiw] at hc ⊢
      simpa using hc.1.2
    have hright:(flags L)[s+(m+d)]?=some true := by
      have hh:s+m+d=s+(m+d):=by omega
      rw [hh,List.getElem?_eq_getElem hjw] at hc
      simpa [List.getElem?_eq_getElem hjw] using hc.2
    refine ⟨i,m+d,hi',by omega,?_ ,?_ ,hc.1.1⟩
    · simp [flagSlice,List.getElem?_take,show i<2*m+1 by omega,List.getElem?_drop,hleft]
    · simp [flagSlice,List.getElem?_take,show m+d<2*m+1 by omega,List.getElem?_drop,hright]
  · rintro ⟨i,j,hi,hj,hleft,hright,hgap⟩
    have hjw:j<2*m+1 := by
      have hh:=List.getElem?_eq_some_iff.mp hright |>.choose
      have hlen:(flagSlice (flags L) s (2*m+1)).length ≤ 2*m+1 := by simp [flagSlice]
      omega
    have hiw:i<2*m+1:=by omega
    have hleft':(flags L)[s+i]?=some true := by simpa [flagSlice,List.getElem?_take,hiw,List.getElem?_drop] using hleft
    have hright':(flags L)[s+j]?=some true := by simpa [flagSlice,List.getElem?_take,hjw,List.getElem?_drop] using hright
    refine ⟨i,List.mem_range.mpr (by omega),List.any_eq_true.mpr ⟨j-m,List.mem_range.mpr (by omega),?_⟩⟩
    have he1:m+(j-m)=j := by omega
    have he2:s+m+(j-m)=s+j := by omega
    simp [he1,he2,hgap,flagQuery_eq,hleft',hright']

theorem oddTest_win (a : Bool) (L : List ℕ) (s m : ℕ)
    (h:s+(2*m+1) ≤ L.length) :
    oddTest (decode a L) s m=true ↔ AWin (flagSlice (flags L) s (2*m+1)) := by
  rw [oddTest_correct a L s m h]
  have hlen : (flagSlice (flags L) s (2*m+1)).length=2*m+1 := by
    simp [flagSlice,List.length_take,flags,Nat.min_eq_left (by omega : 2*m+1 ≤ L.length-s)]
  exact ⟨fun hh=>witness_win _ _ hlen hh,fun hh=>zeroBound_witness _ _ hlen hh.zeroBound⟩

/-- The binary-color (not arbitrary binary-name) decision procedure.
For an even run count, enumerate odd split positions and test both odd
parts. All loops and scans retain only a constant number of counters. -/
def decideBinaryColor (input : List Bool) : Bool :=
  let n:=runCount input
  if n=0 then true
  else if n%2=1 then oddTest input 0 (n/2)
  else (List.range n).any (fun k=>
    decide (k%2=1) && oddTest input 0 (k/2) &&
      oddTest input k ((n-k)/2))

theorem decideBinary_decode (a : Bool) (L : List ℕ) :
    decideBinaryColor (decode a L)=true ↔ Win (decode a L) := by
  rw [decideBinaryColor,runCount_eq,win_decode_iff]
  by_cases hn:L.length=0
  · have he:L=[]:=List.length_eq_zero_iff.mp hn
    subst L
    simp [flags,AWin.nil]
  · rw [if_neg hn]
    by_cases ho:L.length%2=1
    · rw [if_pos ho,oddTest_win _ _ _ _ (by omega)]
      have he:flagSlice (flags L) 0 (2*(L.length/2)+1)=flags L := by
        simp [flagSlice,flags,show 2*(L.length/2)+1=L.length by omega]
      rw [he]
    · rw [if_neg ho,List.any_eq_true]
      have he:L.length%2=0 := by omega
      have hflags:(flags L).length=L.length := by simp [flags]
      have hnflags:(flags L)≠[] := by
        intro hh
        have hz:(flags L).length=0 := by rw [hh];rfl
        omega
      rw [even_criterion _ (by omega) hnflags]
      constructor
      · rintro ⟨k,hk,hc⟩
        have hk':k< L.length:=List.mem_range.mp hk
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
        have hok:k%2=1:=hc.1.1
        have hko:(L.length-k)%2=1:=by omega
        have h1: AWin (flagSlice (flags L) 0 (2*(k/2)+1)) :=
          (oddTest_win _ _ _ _ (by omega)).mp hc.1.2
        have h2: AWin (flagSlice (flags L) k (2*((L.length-k)/2)+1)) :=
          (oddTest_win _ _ _ _ (by omega)).mp hc.2
        have hleft:flagSlice (flags L) 0 (2*(k/2)+1)=(flags L).take k := by
          simp [flagSlice,show 2*(k/2)+1=k by omega]
        have hright:flagSlice (flags L) k (2*((L.length-k)/2)+1)=(flags L).drop k := by
          rw [flagSlice,show 2*((L.length-k)/2)+1=L.length-k by omega]
          have hh:((flags L).drop k).length=L.length-k := by simp [hflags]
          rw [←hh,List.take_length]
        rw [hleft] at h1;rw [hright] at h2
        refine ⟨(flags L).take k,(flags L).drop k,(List.take_append_drop _ _).symm,?_ ,?_ ,h1,h2⟩
        · simp [List.length_take,Nat.min_eq_left (by omega : k ≤ (flags L).length),hok]
        · simp [List.length_drop,hflags,hko]
      · rintro ⟨p,q,hp,hpo,hqo,hwp,hwq⟩
        have hlen:=congrArg List.length hp
        simp only [List.length_append,hflags] at hlen
        let k:=p.length
        have hk:k< L.length := by
          have hq:0< q.length := by omega
          dsimp [k];omega
        have hleft:flagSlice (flags L) 0 (2*(k/2)+1)=p := by
          have he:2*(k/2)+1=p.length := by dsimp [k];omega
          simp [flagSlice,hp,he]
        have hright:flagSlice (flags L) k (2*((L.length-k)/2)+1)=q := by
          have eq:2*((L.length-k)/2)+1=q.length := by dsimp [k];omega
          simp [flagSlice,hp,k,eq]
        refine ⟨k,List.mem_range.mpr hk,?_⟩
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        refine ⟨⟨hpo,?_⟩,?_⟩
        · exact (oddTest_win _ _ _ _ (by dsimp [k];omega)).mpr (by rwa [hleft])
        · exact (oddTest_win _ _ _ _ (by dsimp [k];omega)).mpr (by rwa [hright])

theorem decideBinary_correct (input : List Bool) :
    decideBinaryColor input=true ↔ Win input := by
  obtain ⟨a,L,rfl⟩:=decode_exists input
  exact decideBinary_decode a L

/-- Exact pointer bounds for the primitive monochromatic scan. -/
theorem sameScan_le (input : List Bool) (a : Bool) (p f : ℕ) :
    sameScan input a p f ≤ p+f := by
  induction f generalizing p with
  | zero => simp [sameScan]
  | succ f ih =>
    rw [sameScan_succ]
    split
    · have h:=ih (p+1);omega
    · omega

/-- One scan iteration charges reading, comparing, branching, pointer
and fuel changes, and final termination. The actual work depends on how
far the scan travels, not the initially remaining input length. -/
def sameScanWork (input : List Bool) (a : Bool) (p f : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ rec q => if input[q]?=some a then 5+rec (q+1) else 6) f p

theorem sameScanWork_succ (input : List Bool) (a : Bool) (p f : ℕ) :
    sameScanWork input a p (f+1) = (if input[p]?=some a then 5+sameScanWork input a (p+1) f else 6) := rfl

theorem sameScanWork_bound (input : List Bool) (a : Bool) (p f : ℕ) :
    sameScanWork input a p f ≤ 8*(sameScan input a p f-p+1) := by
  induction f generalizing p with
  | zero => simp [sameScanWork,sameScan]
  | succ f ih =>
    rw [sameScanWork_succ,sameScan_succ]
    split
    · have h:=ih (p+1)
      have hge:=sameScan_ge input a (p+1) f
      omega
    · omega

/-- Charge each primitive scan plus fixed overhead for starting a run,
finalizing its flag, updating the count/select sink, and advancing the
two pointers. This recurrence follows the actual pointerQuery control. -/
def pointerQueryWork (input : List Bool) (p fuel : ℕ) : ℕ :=
  if fuel=0 then 1
  else let a:=input[p]?.getD false
    let e:=sameScan input a p fuel
    if h:e=p then 16+sameScanWork input a p fuel
    else 16+sameScanWork input a p fuel+pointerQueryWork input e (fuel-(e-p))
termination_by fuel
decreasing_by
  have he:=sameScan_ge input (input[p]?.getD false) p fuel
  dsimp [e,a] at h ⊢
  omega

theorem pointerQueryWork_bound (input : List Bool) (p fuel : ℕ) :
    pointerQueryWork input p fuel ≤ 40*(fuel+1) := by
  induction fuel using Nat.strongRecOn generalizing p with
  | ind fuel ih =>
    rw [pointerQueryWork]
    split
    · omega
    · rename_i hf
      dsimp
      let e:=sameScan input (input[p]?.getD false) p fuel
      have he1:p ≤ e:=sameScan_ge _ _ _ _
      have he2:e ≤ p+fuel:=sameScan_le _ _ _ _
      have hw:=sameScanWork_bound input (input[p]?.getD false) p fuel
      change sameScanWork input (input[p]?.getD false) p fuel ≤ 8*(e-p+1) at hw
      change (if h:e=p then 16+_ else 16+_+pointerQueryWork input e (fuel-(e-p))) ≤ _
      split
      · change e=p at *
        omega
      · have hlt:fuel-(e-p)< fuel := by omega
        have hh:=ih _ hlt e
        omega

theorem runCount_le (input : List Bool) : runCount input ≤ input.length := by
  obtain ⟨a,L,rfl⟩:=decode_exists input
  rw [runCount_eq]
  exact decode_run_count_le a L

/-- All per-query scan pointers and the run counter stay within the
original input length. The next state count grows by at most the number
of letters just consumed. -/
theorem query_step_words (input : List Bool) (p fuel count : ℕ)
    (hs:p+fuel=input.length) (hc:count ≤ p) :
    let e:=sameScan input (input[p]?.getD false) p fuel
    p ≤ e ∧ e ≤ input.length ∧ e-p ≤ input.length ∧
      (e≠p → count+1 ≤ e) ∧ fuel-(e-p) ≤ input.length := by
  let e:=sameScan input (input[p]?.getD false) p fuel
  have hge:p ≤ e := sameScan_ge _ _ _ _
  have hle:e ≤ p+fuel := sameScan_le _ _ _ _
  change p ≤ e ∧ e ≤ input.length ∧ e-p ≤ input.length ∧
    (e≠p → count+1 ≤ e) ∧ fuel-(e-p) ≤ input.length
  omega

/-- Upper bound on the charged operations of the two bounded witness loops.
There are at most (m+1)^2 tested pairs; for each, allow two full input
replays even if a Boolean short circuit could skip one. -/
def oddTestWork (input : List Bool) (m : ℕ) : ℕ :=
  12+(m+1)*(7+(m+1)*(2*pointerQueryWork input 0 input.length+12))

theorem oddTestWork_bound (input : List Bool) (m : ℕ) (hm:m ≤ input.length) :
    oddTestWork input m ≤ 120*(input.length+2)^3 := by
  let U:=input.length+2
  have hU:2 ≤ U := by dsimp [U];omega
  have hmU:m+1 ≤ U := by dsimp [U];omega
  have hq: pointerQueryWork input 0 input.length ≤ 40*U := by
    have hh:=pointerQueryWork_bound input 0 input.length
    dsimp [U];omega
  calc
    oddTestWork input m  ≤  12+U*(7+U*(80*U+12)) := by
      unfold oddTestWork
      have hQ:2*pointerQueryWork input 0 input.length+12 ≤ 80*U+12 := by omega
      exact Nat.add_le_add_left (Nat.mul_le_mul hmU
        (Nat.add_le_add_left (Nat.mul_le_mul hmU hQ) 7)) 12
    _  ≤  120*U^3 := by
      have h2:U ≤ U^2 := by nlinarith
      have h3:U^2 ≤ U^3 := by nlinarith [Nat.mul_le_mul_left (U^2) (show 1 ≤ U by omega)]
      have h4:1 ≤ U := by omega
      nlinarith [h2,h3,h4]

/-- Full charged work. The even case enumerates every potential split but
uses only a single pair of odd-test work areas, reused at each iteration. -/
def binaryColorWork (input : List Bool) : ℕ :=
  let n:=runCount input
  let Q:=pointerQueryWork input 0 input.length
  Q+10+
    if n=0 then 1
    else if n%2=1 then oddTestWork input (n/2)
    else ((List.range n).map (fun k=>
      10+oddTestWork input (k/2)+oddTestWork input ((n-k)/2))).sum

theorem binaryColorWork_bound (input : List Bool) :
    binaryColorWork input ≤ 320*(input.length+2)^4 := by
  let n:=runCount input
  let U:=input.length+2
  have hN:n ≤ input.length:=runCount_le input
  have hU:2 ≤ U:=by dsimp [U];omega
  have hq: pointerQueryWork input 0 input.length ≤ 40*U := by
    have hh:=pointerQueryWork_bound input 0 input.length
    dsimp [U];omega
  have hodd (m:ℕ) (hm:m ≤ n) : oddTestWork input m ≤ 120*U^3 :=
    oddTestWork_bound input m (hm.trans hN)
  have hsum:=ClickomaniaWordRAM.sum_map_bound (List.range n)
    (fun k=>10+oddTestWork input (k/2)+oddTestWork input ((n-k)/2))
    (10+240*U^3)
    (fun k hk=>by
      have hk':k< n:=List.mem_range.mp hk
      have h1:=hodd (k/2) (by omega)
      have h2:=hodd ((n-k)/2) (by omega)
      omega)
  simp only [List.length_range] at hsum
  have h1 : U ≤ U^4 := by
    calc
      U = U^1 := by simp
      _  ≤  U^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : U^3 ≤ U^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn: n ≤ U := by dsimp [U];omega
  unfold binaryColorWork
  change pointerQueryWork input 0 input.length+10+
    (if n=0 then 1 else if n%2=1 then oddTestWork input (n/2) else _) ≤ _
  have hoddN:=hodd (n/2) (by omega)
  split
  · change _ ≤ 320*U^4
    nlinarith
  · split
    · change _ ≤ 320*U^4
      nlinarith
    · have hm:=Nat.mul_le_mul_right (10+240*U^3) hn
      change _ ≤ 320*U^4
      nlinarith

/-- Split and witness indices, and queried run numbers, are all bounded
by a fixed multiple of the original input length. These counters are
not lists of runs or candidate pairs. -/
theorem outer_counter_bounds (input : List Bool) (s m i d : ℕ)
    (hs:s ≤ runCount input) (hm:m ≤ runCount input) (hi:i ≤ m) (hd:d ≤ m) :
    s+i ≤ 4*(input.length+2) ∧
      s+m+d ≤ 4*(input.length+2) ∧ m+1 ≤ 4*(input.length+2) := by
  have h:=runCount_le input;omega

/-- The actual binary-color procedure in the charged word-array model
used by the resource formalization. Its live words are a fixed bank:
input length, run count, split position, odd segment start and half length,
two witness counters and temporary witness index, requested run index,
current input pointer, remaining letters, current run index, selected flag,
temporary color and end pointer, run length, two saved queried flags,
and fixed finite-control/loop scratch. Thirty-two words conservatively
cover this finite bank, including a nested scan. The result list is the
single emitted decision bit, not retained work storage. -/
def binaryColorRun (input : List Bool) : ClickomaniaWordRAM.Result :=
  ⟨if decideBinaryColor input then [1] else [0],binaryColorWork input,
    4*(input.length+2),32,true⟩

/-- The exact fixed work-word bank of the outer query-loop procedure.
The list is a mathematical snapshot of individually named registers, not
an allocated list of input runs. Fixed constants and zero scratch slots
pay the finite control. During the inner scan the temporary pointer and
remaining fuel use the same bounded pointer slots. -/
def binaryColorRegisters (input : List Bool) (s m i d target p fuel count : ℕ)
    (selected leftFlag rightFlag : Bool) : List ℕ :=
  let e:=sameScan input (input[p]?.getD false) p fuel
  [input.length,runCount input,s,m,
    i,d,s+i,s+m+d,
    m+1,i+1,d+1,target,
    p,fuel,count,e,
    e-p,fuel-(e-p),count+1,(if input[p]?.getD false then 1 else 0),
    (if selected then 1 else 0),(if leftFlag then 1 else 0),(if rightFlag then 1 else 0),0,
    1,2,3,4,
    0,0,0,0]

theorem query_next_invariant (input : List Bool) (p fuel count : ℕ)
    (hs:p+fuel=input.length) (hc:count ≤ p)
    (he:sameScan input (input[p]?.getD false) p fuel≠p) :
    let e:=sameScan input (input[p]?.getD false) p fuel
    e+(fuel-(e-p))=input.length ∧ count+1 ≤ e := by
  let e:=sameScan input (input[p]?.getD false) p fuel
  have h1:p ≤ e := sameScan_ge _ _ _ _
  have h2:e ≤ p+fuel := sameScan_le _ _ _ _
  change e+(fuel-(e-p))=input.length ∧ count+1 ≤ e
  change e≠p at he
  omega

theorem binaryColor_registers_bound (input : List Bool)
    (s m i d target p fuel count : ℕ) (selected leftFlag rightFlag : Bool)
    (hs:s ≤ runCount input) (hm:m ≤ runCount input) (hi:i ≤ m) (hd:d ≤ m)
    (ht:target ≤ 4*(input.length+2)) (hp:p+fuel=input.length) (hc:count ≤ p) :
    let regs:=binaryColorRegisters input s m i d target p fuel count selected leftFlag rightFlag
    regs.length=32 ∧ ∀ v∈regs,v ≤ (binaryColorRun input).peak := by
  have hN:=runCount_le input
  let e:=sameScan input (input[p]?.getD false) p fuel
  have he1:p ≤ e:=sameScan_ge _ _ _ _
  have he2:e ≤ p+fuel:=sameScan_le _ _ _ _
  change (binaryColorRegisters input s m i d target p fuel count selected leftFlag rightFlag).length=32 ∧ _
  constructor
  · rfl
  · intro v hv
    change v∈[input.length,runCount input,s,m,
    i,d,s+i,s+m+d,
    m+1,i+1,d+1,target,
    p,fuel,count,e,
    e-p,fuel-(e-p),count+1,(if input[p]?.getD false then 1 else 0),
    (if selected then 1 else 0),(if leftFlag then 1 else 0),(if rightFlag then 1 else 0),0,
    1,2,3,4,
    0,0,0,0] at hv
    change v ≤ 4*(input.length+2)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | omega | (split <;> omega)

theorem binaryColor_word_bits (input : List Bool) :
    Nat.clog 2 ((binaryColorRun input).peak+1) ≤ Nat.clog 2 (input.length+2)+3 := by
  change Nat.clog 2 (4*(input.length+2)+1) ≤ _
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have hp:=Nat.le_pow_clog (by decide : 1<2) (input.length+2)
  norm_num
  omega

theorem binaryColor_live_word_bits (input : List Bool)
    (s m i d target p fuel count : ℕ) (selected leftFlag rightFlag : Bool)
    (hs:s ≤ runCount input) (hm:m ≤ runCount input) (hi:i ≤ m) (hd:d ≤ m)
    (ht:target ≤ 4*(input.length+2)) (hp:p+fuel=input.length) (hc:count ≤ p) :
    let regs:=binaryColorRegisters input s m i d target p fuel count selected leftFlag rightFlag
    regs.length=32 ∧ ∀ v∈regs,Nat.clog 2 (v+1) ≤ Nat.clog 2 (input.length+2)+3 := by
  have h:=binaryColor_registers_bound input s m i d target p fuel count selected leftFlag rightFlag hs hm hi hd ht hp hc
  exact ⟨h.1,fun v hv=>(Nat.clog_mono_right 2 (Nat.add_le_add_right (h.2 v hv) 1)).trans (binaryColor_word_bits input)⟩

/-- Section 8's binary-color logarithmic-space decision theorem, with
an explicit polynomial-time bound and the actual single-bit output. No
claim is made that this replay implementation attains the cited linear-time
two-color algorithm. Its working-bit bound is logarithmic in literal row
length, not in a precomputed list of runs. -/
theorem binary_color_logspace (input : List Bool) :
    ((binaryColorRun input).output=[1]↔Win input) ∧
    (binaryColorRun input).halted=true ∧
    (binaryColorRun input).time ≤ 320*(input.length+2)^4 ∧
    (binaryColorRun input).words*
      Nat.clog 2 ((binaryColorRun input).peak+1) ≤ 
      32*(Nat.clog 2 (input.length+2)+3) := by
  refine ⟨?_,rfl,binaryColorWork_bound input,?_⟩
  · rw [←decideBinary_correct input]
    change ((if decideBinaryColor input then [1] else [0]) = [1])↔decideBinaryColor input=true
    cases h:decideBinaryColor input <;> simp
  · exact Nat.mul_le_mul_left 32 (binaryColor_word_bits input)

#print axioms pointerQuery_correct
#print axioms runQuery_decode
#print axioms oddTest_win
#print axioms decideBinary_correct
#print axioms pointerQueryWork_bound
#print axioms binaryColorWork_bound
#print axioms query_next_invariant
#print axioms binaryColor_registers_bound
#print axioms binaryColor_live_word_bits
#print axioms binary_color_logspace
end ClickomaniaBinaryRuns

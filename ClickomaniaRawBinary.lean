module
public import ClickomaniaWordRAM
@[expose] public section
namespace ClickomaniaWordRAM
open List

/-- A name is scanned until its first non-bit token. On the read-only
input tape, this is implemented by incrementing one word pointer. -/
def nameLength (xs : List ℕ) : ℕ :=
  List.rec 0 (fun x _ r => if x<2 then 1+r else 0) xs

theorem nameLength_nil : nameLength [] = 0 := rfl

theorem nameLength_cons (x : ℕ) (xs : List ℕ) :
    nameLength (x::xs) = (if x<2 then 1+nameLength xs else 0) := rfl

theorem nameLength_le (xs : List ℕ) : nameLength xs≤xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [nameLength_cons];split <;> omega

theorem nameLength_take (xs : List ℕ) :
    ∀ a∈xs.take (nameLength xs),a<2 := by
  induction xs with
  | nil => simp [nameLength]
  | cons x xs ih =>
    by_cases h:x<2
    · simp only [nameLength_cons,h,if_true,Nat.one_add,List.take_succ_cons,List.mem_cons]
      intro a ha;rcases ha with rfl|ha
      · exact h
      · exact ih _ ha
    · simp [nameLength_cons,h]

theorem nameLength_dollar (u tail : List ℕ) (h:∀ a∈u,a<2) :
    nameLength (u++2::tail)=u.length := by
  induction u with
  | nil => simp [nameLength]
  | cons x xs ih =>
    have hx:=h x (by simp)
    have he:=ih (fun a ha=>h a (by simp [ha]))
    simp [nameLength_cons,hx,he];omega

/-- Numeric index iteration, as in a read-only RAM input array. -/
def forwardRead (xs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map (fun i=>xs[i]?.getD 0)

def reverseRead (xs : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map (fun i=>xs[k-1-i]?.getD 0)

theorem forwardRead_eq (xs : List ℕ) (k : ℕ) (hk:k≤xs.length) :
    forwardRead xs k=xs.take k := by
  apply List.ext_getElem (by simp [forwardRead,List.length_take,Nat.min_eq_left hk])
  intro i hi hi'
  have h : i<k := by simpa [forwardRead] using hi
  have hh : i<xs.length := by omega
  simp [forwardRead,List.getElem?_eq_getElem hh,List.getElem_take]

theorem reverseRead_eq (xs : List ℕ) (k : ℕ) (hk:k≤xs.length) :
    reverseRead xs k=(xs.take k).reverse := by
  apply List.ext_getElem (by simp [reverseRead,List.length_take,Nat.min_eq_left hk])
  intro i hi hi'
  have h : i<k := by simpa [reverseRead] using hi
  have hh : k-1-i<xs.length := by omega
  simp [reverseRead,List.getElem?_eq_getElem hh,List.getElem_reverse,List.length_take,Nat.min_eq_left hk,List.getElem_take]

/-- Emit the current name backward, then hash=3, then forward, then dollar=2.
If a malformed name occurs, emit a final hash and stop. This last-token
failure convention lets the machine remain write-only. The list operations
below specify output traces: the operational scan holds only the current
start/end and output pointer, and advances to the next suffix without
allocating or copying it. -/
def rawExpand (xs : List ℕ) : List ℕ :=
  if xs=[] then []
  else let k:=nameLength xs
    if k=0 ∨ xs[k]?≠some 2 then [3]
    else reverseRead xs k++[3]++forwardRead xs k++[2]++rawExpand (xs.drop (k+1))
termination_by xs.length
decreasing_by
  have hp:0<xs.length := List.length_pos_iff.mpr (by assumption)
  simp only [List.length_drop];omega

/-- Charged control/scan/output work. Twenty operations per scanned word
(including a reverse read, forward read, output and pointer updates), plus
twenty operations per name, safely pay every literal control transition.
The terminating empty suffix costs one. -/
def rawWork (xs : List ℕ) : ℕ :=
  if xs=[] then 1
  else let k:=nameLength xs
    if k=0 ∨ xs[k]?≠some 2 then 20*(k+1)+20
    else 20*(k+1)+20+rawWork (xs.drop (k+1))
termination_by xs.length
decreasing_by
  have hp:0<xs.length := List.length_pos_iff.mpr (by assumption)
  simp only [List.length_drop];omega

theorem rawWork_linear (xs : List ℕ) : rawWork xs≤60*(xs.length+1) := by
  generalize eq:xs.length=n
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    rw [rawWork]
    split
    · omega
    · rename_i hn
      dsimp
      have h:=nameLength_le xs
      split
      · omega
      · rename_i hcase
        have hp : 0<xs.length := List.length_pos_iff.mpr hn
        have hdrop: (xs.drop (nameLength xs+1)).length<n := by
          simp only [List.length_drop];omega
        have h1:=ih _ hdrop _ rfl
        simp only [List.length_drop] at h1
        omega

theorem rawExpand_output_work (xs : List ℕ) : (rawExpand xs).length≤rawWork xs := by
  generalize eq:xs.length=n
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    rw [rawExpand,rawWork]
    split
    · rename_i he; subst xs; simp
    · rename_i hn
      simp only [hn,if_false]
      dsimp
      have hk:=nameLength_le xs
      split
      · simp
      · rename_i hcase
        have hp:0<xs.length := List.length_pos_iff.mpr hn
        have ht : (xs.drop (nameLength xs+1)).length<n := by
          simp only [List.length_drop];omega
        have hh:=ih _ ht _ rfl
        simp [reverseRead,forwardRead];omega

def rawBits (u : List Bool) : List ℕ := u.map (fun b=>if b then 1 else 0)

def rawNames (w : List (List Bool)) : List ℕ := w.flatMap (fun u=>rawBits u++[2])

def expandedNames (w : List (List Bool)) : List ℕ :=
  w.flatMap (fun u=>(rawBits u).reverse++[3]++rawBits u++[2])

theorem rawBits_small (u : List Bool) : ∀ a∈rawBits u,a<2 := by
  intro a ha
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
  cases b <;> decide

theorem rawExpand_correct (w : List (List Bool)) (hw:∀ u∈w,u≠[]) :
    rawExpand (rawNames w)=expandedNames w := by
  induction w with
  | nil => rw [rawNames,expandedNames,rawExpand];rfl
  | cons u w ih =>
    have hu:=hw u (by simp)
    have hu':0<(rawBits u).length := by simpa [rawBits] using List.length_pos_iff.mpr hu
    have hn : rawNames (u::w)=rawBits u++2::rawNames w := by simp [rawNames,List.append_assoc]
    have hk : nameLength (rawNames (u::w))=(rawBits u).length := by rw [hn,nameLength_dollar _ _ (rawBits_small u)]
    have hget : (rawNames (u::w))[(rawBits u).length]?=some 2 := by rw [hn];simp
    have hdrop : (rawNames (u::w)).drop ((rawBits u).length+1)=rawNames w := by rw [hn];simp
    have htake : (rawNames (u::w)).take (rawBits u).length=rawBits u := by rw [hn];simp
    have hlen : (rawBits u).length≤(rawNames (u::w)).length := by rw [hn];simp
    have he : rawNames (u::w)≠[] := by rw [hn]; simp
    rw [rawExpand,if_neg he]
    dsimp
    rw [hk,if_neg (not_or.mpr ⟨by omega,not_not_intro hget⟩),
      reverseRead_eq _ _ hlen,forwardRead_eq _ _ hlen,htake,hdrop,ih (fun v hv=>hw v (by simp [hv]))]
    rfl

theorem rawBits_of_small (xs : List ℕ) (h:∀ a∈xs,a<2) :
    rawBits (xs.map (fun a=>a==1))=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx:=h x (by simp)
    have hh:=ih (fun a ha=>h a (by simp [ha]))
    rcases (show x=0∨x=1 by omega) with rfl|rfl <;> simp [rawBits] at hh ⊢ <;> exact hh

/-- The malformed-word branch cannot be accepted by an expansion grammar
whose nonempty words all end in a dollar: its output ends in hash. -/
theorem rawExpand_valid_or_hash (xs : List ℕ) :
    (∃ w : List (List Bool),(∀ u∈w,u≠[]) ∧ rawNames w=xs) ∨
      ∃ pre,rawExpand xs=pre++[3] := by
  generalize eq:xs.length=n
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    by_cases he:xs=[]
    · left;exact ⟨[],by simp,by simp [he,rawNames]⟩
    · rw [rawExpand,if_neg he]
      dsimp
      split
      · exact .inr ⟨[],rfl⟩
      · rename_i hc
        have hp:0<xs.length := List.length_pos_iff.mpr he
        have hz:nameLength xs≠0 := by tauto
        have hget:xs[nameLength xs]?=some 2 := by tauto
        let p:=xs.take (nameLength xs)
        let tail:=xs.drop (nameLength xs+1)
        have hlen:nameLength xs≤xs.length := nameLength_le xs
        have hpLen:p.length=nameLength xs := by simp [p,List.length_take,Nat.min_eq_left hlen]
        have htail:tail.length<n := by simp [tail,List.length_drop];omega
        have hsplit:xs=p++2::tail := by
          have hh:=List.take_append_drop (nameLength xs) xs
          have hd: xs.drop (nameLength xs)=2::tail := by
            cases hd:xs.drop (nameLength xs) with
            | nil =>
              have hc : (xs.drop (nameLength xs))[0]?=some 2 := by simp [List.getElem?_drop,hget]
              simp [hd] at hc
            | cons a ys =>
              have ha : a=2 := by
                have hc : (xs.drop (nameLength xs))[0]?=some 2 := by simp [List.getElem?_drop,hget]
                simpa [hd] using hc
              have hys:ys=tail := by
                have hh:=congrArg List.tail hd
                simpa [tail,List.tail_drop] using hh.symm
              simp [ha,hys]
          rw [hd] at hh
          exact hh.symm
        rcases ih _ htail tail rfl with ⟨w,hw,heq⟩|⟨pre,hpre⟩
        · left
          let u:=p.map (fun a=>a==1)
          have hu:u≠[] := by
            intro he
            have hl:=congrArg List.length he
            simp [u,hpLen] at hl
            omega
          refine ⟨u::w,?_ ,?_⟩
          · intro v hv; rcases List.mem_cons.mp hv with rfl|hv
            · exact hu
            · exact hw _ hv
          · have hbits:rawBits u=p := rawBits_of_small p (nameLength_take xs)
            simp [rawNames,List.append_assoc,hbits,←heq,hsplit]
        · right
          refine ⟨reverseRead xs (nameLength xs)++[3]++forwardRead xs (nameLength xs)++[2]++pre,?_⟩
          have hh : rawExpand (xs.drop (nameLength xs+1)) = pre++[3] := hpre
          rw [hh]
          simp only [List.append_assoc]

/-- Output alphabet check, including every malformed input. -/
theorem rawExpand_small (xs : List ℕ) : ∀ v∈rawExpand xs,v<4 := by
  generalize eq:xs.length=n
  induction n using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    rw [rawExpand]
    split
    · simp
    · rename_i he
      dsimp
      split
      · simp
      · have hlen := nameLength_le xs
        have hdrop:(xs.drop (nameLength xs+1)).length<n := by
          have hh:0<xs.length := List.length_pos_iff.mpr he
          simp only [List.length_drop];omega
        have hh:=ih _ hdrop _ rfl
        rw [reverseRead_eq _ _ hlen,forwardRead_eq _ _ hlen]
        intro v hv
        simp only [List.mem_append,List.mem_singleton,List.mem_reverse] at hv
        have hn (h:v∈xs.take (nameLength xs)) : v<4 :=
          (nameLength_take xs v h).trans (by decide)
        have h2 : v=2→v<4 := by omega
        have h3 : v=3→v<4 := by omega
        have ht : v∈rawExpand (xs.drop (nameLength xs+1)) → v<4 := hh v
        tauto

/-- Tail-recursive pointer scan over a fixed read-only input. It returns the
first non-bit pointer (or the end pointer) without constructing any prefix.
The fuel is the remaining number of input positions. -/
def scanPointer (input : List ℕ) (p f : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun q => q)
    (fun _ rec q => Option.rec q (fun a => if a<2 then rec (q+1) else q) input[q]?) f p

theorem scanPointer_succ (input : List ℕ) (p f : ℕ) :
    scanPointer input p (f+1) =
    Option.rec p (fun a => if a<2 then scanPointer input (p+1) f else p) input[p]? := rfl

theorem scanPointer_correct (input : List ℕ) (p f : ℕ)
    (hf:f=(input.drop p).length) :
    scanPointer input p f=p+nameLength (input.drop p) := by
  induction f generalizing p with
  | zero =>
    have h:(input.drop p)=[] := List.length_eq_zero_iff.mp hf.symm
    simp [scanPointer,h,nameLength]
  | succ f ih =>
    cases h:input.drop p with
    | nil => simp [h] at hf
    | cons a xs =>
      have hread:input[p]?=some a := by
        have h1:=congrArg (fun z : List ℕ=>z[0]?) h
        simpa [List.getElem?_drop] using h1
      have htail:input.drop (p+1)=xs := by
        have h1:=congrArg List.tail h
        simpa [List.tail_drop] using h1
      have hlen:f=(input.drop (p+1)).length := by simp [h,htail] at hf ⊢;omega
      simp only [scanPointer_succ,hread,nameLength_cons,h]
      by_cases ha:a<2
      · rw [if_pos ha,if_pos ha,ih _ hlen,htail];omega
      · simp [ha]

/-- Actual pointer-only outer scan. The input array stays fixed. Advancing
to another name changes a pointer and a remaining-word counter, not a
stored suffix. Reverse/forward maps denote the output stream of the indicated
bounded loops. -/
def pointerExpand (input : List ℕ) (p fuel : ℕ) : List ℕ :=
  if fuel=0 then []
  else let e:=scanPointer input p fuel
    if e=p ∨ input[e]?≠some 2 then [3]
    else
      (List.range (e-p)).map (fun j=>input[e-1-j]?.getD 0)++[3]++
      (List.range (e-p)).map (fun j=>input[p+j]?.getD 0)++[2]++
      pointerExpand input (e+1) (fuel-(e-p+1))
termination_by fuel
decreasing_by omega

theorem pointerExpand_correct (input : List ℕ) (p fuel : ℕ)
    (hf:fuel=(input.drop p).length) :
    pointerExpand input p fuel=rawExpand (input.drop p) := by
  induction fuel using Nat.strongRecOn generalizing p with
  | ind fuel ih =>
    rw [pointerExpand,rawExpand]
    by_cases hz:fuel=0
    · have he:input.drop p=[]:=List.length_eq_zero_iff.mp (by omega)
      simp [hz,he]
    · have he:input.drop p≠[] := by intro h;simp [h] at hf;omega
      rw [if_neg hz,if_neg he]
      dsimp
      rw [scanPointer_correct input p fuel hf]
      let k:=nameLength (input.drop p)
      change (if p+k=p ∨ input[p+k]?≠some 2 then [3] else _) =
        (if k=0 ∨ (input.drop p)[k]?≠some 2 then [3] else _)
      have hr:(input.drop p)[k]?=input[p+k]? := by simp [List.getElem?_drop,Nat.add_comm]
      rw [hr]
      have hcond : (p+k=p ∨ input[p+k]?≠some 2)↔(k=0 ∨ input[p+k]?≠some 2) := by
        have he : p+k=p ↔ k=0 := by omega
        rw [he]
      rw [if_congr hcond rfl rfl]
      split
      · rfl
      · have hk:k≤fuel := by
          have hh:=nameLength_le (input.drop p);omega
        have hlt:fuel-(p+k-p+1)<fuel := by omega
        have hlen:fuel-(p+k-p+1)=(input.drop (p+k+1)).length := by
          simp only [List.length_drop] at hf ⊢;omega
        rw [ih _ hlt _ hlen]
        have hdrop : input.drop (p+k+1)=(input.drop p).drop (k+1) := by
          rw [List.drop_drop,Nat.add_assoc]
        rw [hdrop]
        have hrev : (List.range (p+k-p)).map (fun j=>input[p+k-1-j]?.getD 0)=
            reverseRead (input.drop p) k := by
          have heq:p+k-p=k:=by omega
          rw [heq,reverseRead]
          apply List.map_congr_left
          intro j hj
          have hj':j<k:=List.mem_range.mp hj
          have he : p+k-1-j=p+(k-1-j) := by omega
          rw [he,List.getElem?_drop]
        have hfwd : (List.range (p+k-p)).map (fun j=>input[p+j]?.getD 0)=
            forwardRead (input.drop p) k := by
          have heq:p+k-p=k:=by omega
          rw [heq,forwardRead]
          simp [List.getElem?_drop,Nat.add_comm]
        rw [hrev,hfwd]

theorem pointerExpand_start (input : List ℕ) :
    pointerExpand input 0 input.length=rawExpand input := by
  simpa using pointerExpand_correct input 0 input.length (by simp)

end ClickomaniaWordRAM

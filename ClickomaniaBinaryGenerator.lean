module
public import ClickomaniaTransducer
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace ClickomaniaBinaryGenerator
open ClickomaniaPDA ClickomaniaPumping ClickomaniaBinaryRuns List
abbrev State := Fin 6 × Bool
abbrev E := Edge ABC Bool State

/-- States 0 and 2 read the first and second singleton blocks; states 1
and 3 finish the inserted double runs. State 4 performs the acceptance
test, state 5 reads the final singleton block. The bit is the next color. -/
def single (p : Fin 6) (x : ABC) (c : Bool) : E :=
  ⟨(p,c),(p,!c),some x,some c,false⟩
def firstDouble (p r : Fin 6) (c : Bool) : E :=
  ⟨(p,c),(r,c),none,some c,false⟩
def secondDouble (p r : Fin 6) (c : Bool) : E :=
  ⟨(p,c),(r,!c),none,some c,false⟩
def checkpoint : E :=
  ⟨(4,true),(5,true),none,none,true⟩

def outgoing (s : State) : List E :=
  if s.1=0 then [single 0 .a s.2, firstDouble 0 1 s.2]
  else if s.1=1 then [secondDouble 1 2 s.2]
  else if s.1=2 then [single 2 .b s.2, firstDouble 2 3 s.2]
  else if s.1=3 then [secondDouble 3 4 s.2]
  else if s.1=4 then if s.2 then [checkpoint] else []
  else [single 5 .c s.2]

noncomputable def graph : Graph ABC Bool State :=
  Finset.univ.toList.flatMap outgoing

theorem outgoing_source (s : State) (e : E) (h : e∈outgoing s) :
    e.source=s := by
  obtain ⟨p,c⟩:=s
  fin_cases p <;> cases c <;> simp_all [outgoing,single,firstDouble,secondDouble,checkpoint] <;>
    rcases h with rfl|rfl <;> rfl

theorem mem_graph (e : E) : e∈graph ↔ e∈outgoing e.source := by
  classical
  simp only [graph,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and]
  exact ⟨fun ⟨s,h⟩=>by simpa [outgoing_source s e h] using h,fun h=>⟨_,h⟩⟩

theorem Path.first {G : Graph ABC Bool State} {a b : State} {es : List E}
    (h : Path G a es b) :
    (a=b ∧ es=[]) ∨
    ∃ e∈G,∃ fs, a=e.source ∧ es=e::fs ∧ Path G e.target fs b := by
  cases h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons he tail => exact .inr ⟨_,he,_,rfl,rfl,tail⟩

theorem Path.append {G : Graph ABC Bool State} {a b c : State} {es fs : List E}
    (h : Path G a es b) (h' : Path G b fs c) :
    Path G a (es++fs) c := by
  induction h with
  | nil => exact h'
  | cons he tail ih => exact .cons he (ih h')

def colorAfter (c : Bool) : ℕ→Bool
  | 0 => c
  | n+1 => colorAfter (!c) n

def singles (p : Fin 6) (x : ABC) (c : Bool) : ℕ→List E
  | 0 => []
  | n+1 => single p x c::singles p x (!c) n

@[simp] theorem singles_input (p : Fin 6) (x : ABC) (c : Bool) (n : ℕ) :
    inputWord (singles p x c n)=replicate n x := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [singles,single,ih,replicate_succ]

theorem singles_output (p : Fin 6) (x : ABC) (c : Bool) (n : ℕ) :
    outputWord (singles p x c n)=decode c (replicate n 0) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [singles,single,ih,replicate_succ]

theorem colorAfter_eq (c : Bool) (n : ℕ) :
    colorAfter c n=if n%2=0 then c else !c := by
  induction n generalizing c with
  | zero => simp [colorAfter]
  | succ n ih =>
    rw [colorAfter,ih]
    by_cases h:n%2=0
    · have h':(n+1)%2≠0 := by omega
      simp [h,h']
    · have h':(n+1)%2=0 := by omega
      simp [h,h']

theorem next_replicate (c : Bool) (n : ℕ) :
    nextColor c (replicate n 0)=colorAfter c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [replicate_succ,nextColor,colorAfter,ih]

theorem singles_plain (p : Fin 6) (x : ABC) (c : Bool) (n : ℕ) :
    ∀ e∈singles p x c n,e.check=false := by
  induction n generalizing c with
  | zero => simp [singles]
  | succ n ih =>
    intro e he
    simp only [singles,List.mem_cons] at he
    obtain rfl|he:=he
    · rfl
    · exact ih (!c) e he

theorem single_mem {p : Fin 6} {x : ABC} (h : (p=0 ∧ x=.a) ∨ (p=2 ∧ x=.b) ∨ (p=5 ∧ x=.c))
    (c : Bool) : single p x c∈graph := by
  rw [mem_graph]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [outgoing,single]

theorem singles_path {p : Fin 6} {x : ABC} (h : (p=0 ∧ x=.a) ∨ (p=2 ∧ x=.b) ∨ (p=5 ∧ x=.c))
    (c : Bool) (n : ℕ) :
    Path graph (p,c) (singles p x c n) (p,colorAfter c n) := by
  induction n generalizing c with
  | zero => exact .nil _
  | succ n ih => exact .cons (single_mem h c) (ih (!c))

/-- Closed-form edge sequence before the checkpoint. -/
def pre (c : Bool) (i j : ℕ) : List E :=
  let a := colorAfter c i
  let b := colorAfter (!a) j
  singles 0 .a c i ++ [firstDouble 0 1 a,secondDouble 1 2 a] ++
    singles 2 .b (!a) j ++ [firstDouble 2 3 b,secondDouble 3 4 b]

def post (k : ℕ) : List E := singles 5 .c true k

theorem pre_plain (c : Bool) (i j : ℕ) : ∀ e∈pre c i j,e.check=false := by
  intro e he
  simp only [pre,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with (((h|rfl|rfl)|h)|rfl|rfl)
  · exact singles_plain _ _ _ _ _ h
  · rfl
  · rfl
  · exact singles_plain _ _ _ _ _ h
  · rfl
  · rfl

theorem pre_input (c : Bool) (i j : ℕ) :
    inputWord (pre c i j)=replicate i .a++replicate j .b := by
  simp [pre,inputWord_append,firstDouble,secondDouble]

theorem pre_output (c : Bool) (i j : ℕ) :
    outputWord (pre c i j)=decode c (replicate i 0++[1]++replicate j 0++[1]) := by
  simp [pre,inputWord_append,outputWord_append,firstDouble,secondDouble,singles_output,
    decode_append,next_replicate,nextColor_append,nextColor,decode,List.replicate_succ,List.append_assoc]

theorem pre_path (c : Bool) (i j : ℕ) :
    Path graph (0,c) (pre c i j) (4,!colorAfter (!colorAfter c i) j) := by
  let a:=colorAfter c i
  let b:=colorAfter (!a) j
  have h1:=singles_path (p:=0) (x:=.a) (by simp) c i
  have h2:Path graph (0,a) [firstDouble 0 1 a,secondDouble 1 2 a] (2,!a) := by
    exact Path.cons (e:=firstDouble 0 1 a) (by rw [mem_graph];simp [outgoing,firstDouble]) (Path.cons (e:=secondDouble 1 2 a)
      (by rw [mem_graph];simp [outgoing,secondDouble]) (.nil _))
  have h3:=singles_path (p:=2) (x:=.b) (by simp) (!a) j
  have h4:Path graph (2,b) [firstDouble 2 3 b,secondDouble 3 4 b] (4,!b) := by
    exact Path.cons (e:=firstDouble 2 3 b) (by rw [mem_graph];simp [outgoing,firstDouble]) (Path.cons (e:=secondDouble 3 4 b)
      (by rw [mem_graph];simp [outgoing,secondDouble]) (.nil _))
  exact Path.append (Path.append (Path.append h1 h2) h3) h4

theorem color_pre_true (i j : ℕ) :
    (!colorAfter (!colorAfter false i) j)=true ↔ (i+j)%2=1 := by
  rw [colorAfter_eq,colorAfter_eq]
  split_ifs <;> simp_all <;> omega

theorem color_post_true (k : ℕ) :
    colorAfter true k=true ↔ k%2=0 := by
  rw [colorAfter_eq]
  split_ifs <;> simp_all

theorem pathC {c : Bool} {es : List E}
    (h : Path graph (5,c) es (5,true)) :
    ∃ k,es=singles 5 .c c k ∧ colorAfter c k=true := by
  obtain ⟨hstate,rfl⟩ | ⟨e,he,fs,hsrc,hes,ht⟩ := Path.first h
  · have hc : c=true := (Prod.mk.inj hstate).2
    exact ⟨0,rfl,hc⟩
  · rw [mem_graph,←hsrc] at he
    simp [outgoing] at he
    subst e
    have ht' : Path graph (5,!c) fs (5,true) := ht
    obtain ⟨k,rfl,hk⟩:=pathC ht'
    exact ⟨k+1,by rw [hes];rfl,hk⟩
termination_by es.length
decreasing_by rw [hes]; simp

theorem pathCheck {c : Bool} {es : List E}
    (h : Path graph (4,c) es (5,true)) :
    c=true ∧ ∃ k,es=checkpoint::post k ∧ colorAfter true k=true := by
  obtain ⟨hstate,_⟩ | ⟨e,he,fs,hsrc,rfl,ht⟩:=Path.first h
  · simp at hstate
  · rw [mem_graph,←hsrc] at he
    cases c with
    | false => simp [outgoing] at he
    | true =>
      simp [outgoing] at he
      subst e
      obtain ⟨k,rfl,hk⟩:=pathC ht
      exact ⟨rfl,k,rfl,hk⟩

theorem pathB2 {c : Bool} {es : List E}
    (h : Path graph (3,c) es (5,true)) :
    (!c)=true ∧ ∃ k,es=secondDouble 3 4 c::checkpoint::post k ∧ colorAfter true k=true := by
  obtain ⟨hstate,_⟩ | ⟨e,he,fs,hsrc,rfl,ht⟩:=Path.first h
  · simp at hstate
  · rw [mem_graph,←hsrc] at he
    simp [outgoing] at he
    subst e
    obtain ⟨hc,k,rfl,hk⟩:=pathCheck ht
    exact ⟨hc,k,rfl,hk⟩

def suffixB (c : Bool) (j k : ℕ) : List E :=
  let b:=colorAfter c j
  singles 2 .b c j ++ [firstDouble 2 3 b,secondDouble 3 4 b] ++ checkpoint::post k

theorem pathB {c : Bool} {es : List E}
    (h : Path graph (2,c) es (5,true)) :
    ∃ j k,es=suffixB c j k ∧ (!colorAfter c j)=true ∧ colorAfter true k=true := by
  obtain ⟨hstate,_⟩ | ⟨e,he,fs,hsrc,hes,ht⟩:=Path.first h
  · simp at hstate
  · rw [mem_graph,←hsrc] at he
    simp [outgoing] at he
    obtain rfl|rfl:=he
    · have ht' : Path graph (2,!c) fs (5,true) := ht
      obtain ⟨j,k,rfl,hj,hk⟩:=pathB ht'
      exact ⟨j+1,k,by rw [hes];rfl,hj,hk⟩
    · obtain ⟨hc,k,rfl,hk⟩:=pathB2 ht
      exact ⟨0,k,by rw [hes];rfl,hc,hk⟩
termination_by es.length
decreasing_by rw [hes]; simp

theorem pathA2 {c : Bool} {es : List E}
    (h : Path graph (1,c) es (5,true)) :
    ∃ j k,es=secondDouble 1 2 c::suffixB (!c) j k ∧
      (!colorAfter (!c) j)=true ∧ colorAfter true k=true := by
  obtain ⟨hstate,_⟩ | ⟨e,he,fs,hsrc,rfl,ht⟩:=Path.first h
  · simp at hstate
  · rw [mem_graph,←hsrc] at he
    simp [outgoing] at he
    subst e
    obtain ⟨j,k,rfl,hj,hk⟩:=pathB ht
    exact ⟨j,k,rfl,hj,hk⟩

theorem pathA {c : Bool} {es : List E}
    (h : Path graph (0,c) es (5,true)) :
    ∃ i j k,es=pre c i j++checkpoint::post k ∧
      (!colorAfter (!colorAfter c i) j)=true ∧ colorAfter true k=true := by
  obtain ⟨hstate,_⟩ | ⟨e,he,fs,hsrc,hes,ht⟩:=Path.first h
  · simp at hstate
  · rw [mem_graph,←hsrc] at he
    simp [outgoing] at he
    obtain rfl|rfl:=he
    · have ht' : Path graph (0,!c) fs (5,true) := ht
      obtain ⟨i,j,k,rfl,hi,hk⟩:=pathA ht'
      exact ⟨i+1,j,k,by rw [hes];rfl,hi,hk⟩
    · obtain ⟨j,k,rfl,hj,hk⟩:=pathA2 ht
      exact ⟨0,j,k,by rw [hes]; simp [pre,suffixB,colorAfter,singles,List.append_assoc],hj,hk⟩
termination_by es.length
decreasing_by rw [hes]; simp

theorem graph_accepting_paths {es : List E} :
    Path graph (0,false) es (5,true) ↔
      ∃ i j k,es=pre false i j++checkpoint::post k ∧ (i+j)%2=1 ∧ k%2=0 := by
  constructor
  · intro h
    obtain ⟨i,j,k,rfl,hi,hk⟩:=pathA h
    exact ⟨i,j,k,rfl,(color_pre_true i j).mp hi,(color_post_true k).mp hk⟩
  · rintro ⟨i,j,k,rfl,hi,hk⟩
    have hp:=pre_path false i j
    rw [(color_pre_true i j).mpr hi] at hp
    have htail:=singles_path (p:=5) (x:=.c) (by simp) true k
    rw [(color_post_true k).mpr hk] at htail
    have hc:checkpoint∈graph := by rw [mem_graph];simp [outgoing,checkpoint]
    exact Path.append hp (Path.cons hc htail)

theorem post_plain (k : ℕ) : ∀ e∈post k,e.check=false := singles_plain _ _ _ _

theorem post_output (k : ℕ) : outputWord (post k)=decode true (replicate k 0) :=
  singles_output _ _ _ _

theorem generator_input (i j k : ℕ) :
    inputWord (pre false i j++checkpoint::post k)=
      replicate i .a++replicate j .b++replicate k .c := by
  simp [inputWord_append,pre_input,checkpoint,post,List.append_assoc]

theorem generator_prefix (i j : ℕ) :
    outputWord (pre false i j)=z i j 0 := by simp [pre_output,z]

theorem generator_full (i j k : ℕ) (hi : (i+j)%2=1) :
    outputWord (pre false i j)++outputWord (post k)=z i j k := by
  rw [pre_output,post_output,z]
  have hC : nextColor false (replicate i 0++[1]++replicate j 0++[1])=true := by
    simp only [nextColor_append,next_replicate,nextColor]
    exact (color_pre_true i j).mpr hi
  rw [decode_append false (replicate i 0++[1]++replicate j 0++[1]) (replicate k 0),hC]

end ClickomaniaBinaryGenerator

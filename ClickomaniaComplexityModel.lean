module
public import ClickomaniaRAM
@[expose] public section
namespace ClickomaniaWordRAM
open List
set_option maxHeartbeats 900000

def encode (x : List (Fin k)) : List ℕ := x.map Fin.val

def AtMostPoly {k : ℕ} (f : List (Fin k)→ℕ) : Prop :=
  ∃ p : ℕ,∀ x,f x≤(x.length+2)^p

theorem AtMostPoly.mono {f g : List (Fin k)→ℕ} (hf:AtMostPoly f)
    (h:∀ x,g x≤f x) : AtMostPoly g := by
  obtain ⟨p,hp⟩:=hf;exact ⟨p,fun x=>(h x).trans (hp x)⟩

theorem AtMostPoly.const (k c : ℕ) : AtMostPoly (fun _ : List (Fin k)=>c) :=
  ⟨c,fun x=>(Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem AtMostPoly.base (k : ℕ) : AtMostPoly (fun x : List (Fin k)=>x.length+2) :=
  ⟨1,fun x=>by simp⟩

theorem AtMostPoly.add {f g : List (Fin k)→ℕ} (hf:AtMostPoly f) (hg:AtMostPoly g) :
    AtMostPoly (fun x=>f x+g x) := by
  obtain ⟨p,hp⟩:=hf
  obtain ⟨q,hq⟩:=hg
  refine ⟨max p q+1,fun x=>?_⟩
  have h1: f x≤(x.length+2)^(max p q) :=
    (hp x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))
  have h2: g x≤(x.length+2)^(max p q) :=
    (hq x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
  rw [pow_succ];nlinarith

theorem AtMostPoly.mul {f g : List (Fin k)→ℕ} (hf:AtMostPoly f) (hg:AtMostPoly g) :
    AtMostPoly (fun x=>f x*g x) := by
  obtain ⟨p,hp⟩:=hf
  obtain ⟨q,hq⟩:=hg
  exact ⟨p+q,fun x=>by rw [pow_add];exact Nat.mul_le_mul (hp x) (hq x)⟩

theorem AtMostPoly.max {f g : List (Fin k)→ℕ} (hf:AtMostPoly f) (hg:AtMostPoly g) :
    AtMostPoly (fun x=>max (f x) (g x)) :=
  (hf.add hg).mono (fun x=>by omega)

theorem AtMostPoly.comp {f : List (Fin k)→List (Fin l)} {g : List (Fin l)→ℕ}
    (hf:AtMostPoly (fun x=>(f x).length)) (hg:AtMostPoly g) :
    AtMostPoly (g ∘ f) := by
  obtain ⟨a,ha⟩:=hf.add (AtMostPoly.const k 2)
  obtain ⟨b,hb⟩:=hg
  refine ⟨a*b,?_⟩
  intro x
  rw [pow_mul]
  exact (hb (f x)).trans (Nat.pow_le_pow_left (ha x) _)

/-- A realization uses the same deterministic RAM model on fixed, finitely
encoded alphabets. Correctness includes successful termination and exact
typed output. Word magnitudes are polynomial in input length. -/
structure Realizer (f : List (Fin k)→List (Fin l)) where
  code : Program
  correct : ∀ x,(code.run (encode x)).output=encode (f x) ∧
    (code.run (encode x)).halted=true
  width : AtMostPoly (fun x : List (Fin k)=>(code.run (encode x)).peak)

def Realizer.time {f : List (Fin k)→List (Fin l)} (r : Realizer f) (x : List (Fin k)) : ℕ :=
  (r.code.run (encode x)).time

def Realizer.words {f : List (Fin k)→List (Fin l)} (r : Realizer f) (x : List (Fin k)) : ℕ :=
  (r.code.run (encode x)).words

theorem Realizer.length_le_time {f : List (Fin k)→List (Fin l)} (r:Realizer f) (x : List (Fin k)) :
    (f x).length≤r.time x := by
  have h:=r.code.output_le_time (encode x)
  rw [(r.correct x).1] at h
  simpa [encode,Realizer.time] using h

theorem Realizer.poly_output {f : List (Fin k)→List (Fin l)} (r:Realizer f)
    (h:AtMostPoly r.time) : AtMostPoly (fun x=>(f x).length) :=
  h.mono r.length_le_time

structure LogRealizer (f : List (Fin k)→List (Fin l)) extends Realizer f where
  timePoly : AtMostPoly toRealizer.time
  constantWords : ∃ C,∀ x,toRealizer.words x≤C

theorem stream_typed_poly (s : Stream) (k : ℕ) :
    AtMostPoly (fun x : List (Fin k)=>s.work (encode x) []) ∧
    AtMostPoly (fun x : List (Fin k)=>s.peak (encode x) []) := by
  obtain ⟨p,hp⟩:=s.poly_resources
  have henv (x : List (Fin k)) :
      EnvBound ((x.length+2)*(k+1)) (encode x) [] := by
    constructor
    · simp [encode];nlinarith
    · intro z hz
      simp only [List.append_nil,encode,List.mem_map] at hz
      obtain ⟨i,hi,rfl⟩:=hz
      have hh:=i.isLt;nlinarith
  have hm (x : List (Fin k)) : (x.length+2)*(k+1)≤(x.length+2)^(k+2) := by
    have hk:k+1≤(2:ℕ)^(k+1) := Nat.le_of_lt Nat.lt_two_pow_self
    rw [show k+2=k+1+1 by omega,pow_succ,Nat.mul_comm (x.length+2)]
    exact Nat.mul_le_mul_right _ (hk.trans (Nat.pow_le_pow_left (by omega) _))
  have hcap (x : List (Fin k)) :=
    hp _ (by nlinarith : 2≤(x.length+2)*(k+1)) _ _ (henv x)
  have hpow (x : List (Fin k)) :=
    Nat.pow_le_pow_left (hm x) p
  constructor <;> refine ⟨(k+2)*p,fun x=>?_⟩ <;> rw [pow_mul]
  · exact (hcap x).1.trans (hpow x)
  · exact (hcap x).2.trans (hpow x)

def streamRealizer {f : List (Fin k)→List (Fin l)} (s : Stream)
    (hc:∀ x,s.eval (encode x) []=encode (f x)) : LogRealizer f where
  code:=.stream s
  correct:=fun x=>⟨hc x,rfl⟩
  width:=(stream_typed_poly s k).2
  timePoly:=(stream_typed_poly s k).1
  constantWords:=⟨s.scratch,fun _=>le_rfl⟩

/-- Actual buffered execution. The first time bound is needed only for
polynomial word width of the composed input; the time identity is explicit. -/
def bufferedRealizer {f : List (Fin k)→List (Fin l)} {g : List (Fin l)→List (Fin m)}
    (a:Realizer f) (b:Realizer g) (ha:AtMostPoly a.time) : Realizer (g ∘ f) where
  code:=.buffered a.code b.code
  correct:=by
    intro x
    have h:=a.correct x
    have h':=b.correct (f x)
    simp only [Program.run,h.1,h.2,h'.1,h'.2,Bool.and_self,Function.comp_apply]
    simp
  width:=by
    have h:=a.poly_output ha
    have hq:=AtMostPoly.comp h b.width
    apply AtMostPoly.mono ((a.width.max hq).max ((AtMostPoly.base k).max h))
    intro x
    change max (max (a.code.run (encode x)).peak
      (b.code.run (a.code.run (encode x)).output).peak)
      (max (encode x).length (a.code.run (encode x)).output.length) ≤ _
    rw [(a.correct x).1]
    simp only [encode,List.length_map,Function.comp_apply]
    omega

theorem buffered_time {f : List (Fin k)→List (Fin l)} {g : List (Fin l)→List (Fin m)}
    (a:Realizer f) (b:Realizer g) (ha:AtMostPoly a.time) (x : List (Fin k)) :
    (bufferedRealizer a b ha).time x=3*a.time x+3+b.time (f x) := by
  simp [bufferedRealizer,Realizer.time,Program.run,(a.correct x).1]

/-- Replay realizes composition without retaining the intermediate word.
The resource accounting uses the first machine's polynomial output bound
and the polynomial time of both finite procedures, and adds only their
constant work-register bounds and a fixed count/select scratch area. -/
def replayRealizer {f : List (Fin k)→List (Fin l)} {g : List (Fin l)→List (Fin m)}
    (a:LogRealizer f) (b:LogRealizer g) : LogRealizer (g ∘ f) where
  code:=.replay a.code b.code
  correct:=by
    intro x
    have h:=a.correct x
    have h':=b.correct (f x)
    simp only [Program.run,h.1,h.2,h'.1,h'.2,Bool.and_self,Function.comp_apply]
    simp
  width:=by
    have h:=a.toRealizer.poly_output a.timePoly
    have hq:=AtMostPoly.comp h b.width
    apply AtMostPoly.mono ((a.width.max hq).max ((AtMostPoly.base k).max h))
    intro x
    change max (max (a.code.run (encode x)).peak
      (b.code.run (a.code.run (encode x)).output).peak)
      (max (encode x).length (a.code.run (encode x)).output.length) ≤ _
    rw [(a.correct x).1]
    simp only [encode,List.length_map,Function.comp_apply]
    omega
  timePoly:=by
    have h:=a.toRealizer.poly_output a.timePoly
    have hb : AtMostPoly (fun x : List (Fin k)=>b.toRealizer.time (f x)) := AtMostPoly.comp h b.timePoly
    have ht:=((AtMostPoly.const k 3).mul a.timePoly).add (AtMostPoly.const k 6)
    have hp:=(((hb.add (AtMostPoly.const k 2)).mul ht).add hb).add (AtMostPoly.const k 3)
    apply hp.mono
    intro x
    change ((b.code.run (a.code.run (encode x)).output).time+2)*
      (3*(a.code.run (encode x)).time+6)+(b.code.run (a.code.run (encode x)).output).time+3≤_
    rw [(a.correct x).1]
    rfl
  constantWords:=by
    obtain ⟨A,hA⟩:=a.constantWords
    obtain ⟨B,hB⟩:=b.constantWords
    refine ⟨A+B+12,fun x=>?_⟩
    have h1:=hA x;have h2:=hB (f x)
    change (a.code.run (encode x)).words+
      (b.code.run (a.code.run (encode x)).output).words+12≤A+B+12
    rw [(a.correct x).1]
    exact Nat.add_le_add_right (Nat.add_le_add h1 h2) 12

def LogReduction (L : Language (Fin k)) (K : Language (Fin l)) : Prop :=
  ∃ f : List (Fin k)→List (Fin l), Nonempty (LogRealizer f) ∧
    ∀ x,x∈L ↔ f x∈K

theorem LogReduction.trans {L : Language (Fin k)} {K : Language (Fin l)}
    {J : Language (Fin m)} (h1:LogReduction L K) (h2:LogReduction K J) :
    LogReduction L J := by
  obtain ⟨f,⟨a⟩,hf⟩:=h1
  obtain ⟨g,⟨b⟩,hg⟩:=h2
  exact ⟨g ∘ f,⟨replayRealizer a b⟩,fun x=>(hf x).trans (hg (f x))⟩

/-- The finite alphabet version of the usual definition: deterministic
log-space many-one reductions to a fixed context-free language. -/
def LOGCFL (L : Language (Fin k)) : Prop :=
  ∃ l : ℕ, ∃ g : ContextFreeGrammar (Fin l),LogReduction L g.language

theorem LOGCFL.closed {L : Language (Fin k)} {K : Language (Fin l)}
    (h:LogReduction L K) (hK:LOGCFL K) : LOGCFL L := by
  obtain ⟨m,g,hg⟩:=hK
  exact ⟨m,g,h.trans hg⟩

/-- Explicit logarithmic word and total working-bit bounds from the proved
resource fields. Program constants and the finite control are fixed once. -/
theorem Realizer.word_bits {f : List (Fin k)→List (Fin l)} (r:Realizer f) :
    ∃ p,∀ x : List (Fin k),Nat.clog 2 ((r.code.run (encode x)).peak+1)≤p*Nat.clog 2 (x.length+2)+1 := by
  obtain ⟨p,hp⟩:=r.width
  exact ⟨p,fun x=>bits_of_poly (hp x)⟩

theorem LogRealizer.space_bits {f : List (Fin k)→List (Fin l)} (r:LogRealizer f) :
    ∃ C p,∀ x : List (Fin k),r.toRealizer.words x*Nat.clog 2 ((r.code.run (encode x)).peak+1)≤
      C*(p*Nat.clog 2 (x.length+2)+1) := by
  obtain ⟨C,hC⟩:=r.constantWords
  obtain ⟨p,hp⟩:=r.toRealizer.word_bits
  exact ⟨C,p,fun x=>Nat.mul_le_mul (hC x) (hp x)⟩

end ClickomaniaWordRAM

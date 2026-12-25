module
public import ClickomaniaBinaryNames
public import Mathlib.Data.Nat.Log
@[expose] public section

namespace ClickomaniaBinaryNames
open List

/-- The original input is a list of names with one delimiter per name. -/
def rawInput (w : List (List Bool)) : List Tok :=
  w.flatMap (fun u=>bits u++[Tok.dollar])

theorem rawInput_length (w : List (List Bool)) :
    (rawInput w).length=nameInputLength w := by
  induction w with
  | nil => rfl
  | cons u w ih => simp [rawInput,nameInputLength,bits];omega

/-- A forward scan yields the start and length of each name. This list is
a mathematical trace, not memory retained by the scanning machine. -/
def spansFrom (p : ℕ) : List (List Bool)→List (ℕ×ℕ)
  | [] => []
  | u::w => (p,u.length)::spansFrom (p+u.length+1) w

def readSpan (input : List Tok) (s : ℕ×ℕ) : List Tok :=
  (input.drop s.1).take s.2

def emitSpan (input : List Tok) (s : ℕ×ℕ) : List Tok :=
  (readSpan input s).reverse++[Tok.hash]++readSpan input s++[Tok.dollar]

theorem span_read_exact (pre : List Tok) (u : List Bool) (suffix : List Tok) :
    readSpan (pre++bits u++[Tok.dollar]++suffix) (pre.length,u.length)=bits u := by
  unfold readSpan
  rw [List.append_assoc,List.append_assoc,List.drop_left]
  simp [bits,List.take_left]

theorem span_trace (pre : List Tok) (w : List (List Bool)) :
    (spansFrom pre.length w).flatMap (emitSpan (pre++rawInput w))=expand w := by
  induction w generalizing pre with
  | nil => rfl
  | cons u w ih =>
    have er : pre++rawInput (u::w)=pre++bits u++[Tok.dollar]++rawInput w := by
      simp [rawInput,List.append_assoc]
    have hread := span_read_exact pre u (rawInput w)
    have hfirst : emitSpan (pre++rawInput (u::w)) (pre.length,u.length)=rawTile (symmetricTile u) := by
      rw [er,emitSpan,hread]
      simp [rawTile,symmetricTile,bits,List.map_reverse]
    have hlen : (pre++bits u++[Tok.dollar]).length=pre.length+u.length+1 := by simp [bits];omega
    rw [spansFrom,List.flatMap_cons,hfirst,←hlen]
    have htail:=ih (pre++bits u++[Tok.dollar])
    rw [←er] at htail
    rw [htail]
    rfl

theorem span_emitter (w : List (List Bool)) :
    (spansFrom 0 w).flatMap (emitSpan (rawInput w))=expand w := by
  simpa using span_trace [] w

theorem span_bounds (p : ℕ) (w : List (List Bool)) :
    ∀ s∈spansFrom p w,p≤s.1 ∧ s.1+s.2<p+nameInputLength w := by
  induction w generalizing p with
  | nil => simp [spansFrom]
  | cons u w ih =>
    intro s hs
    simp only [spansFrom,List.mem_cons] at hs
    simp only [nameInputLength,List.map_cons,List.sum_cons]
    obtain rfl|hs:=hs
    · simp;omega
    · obtain ⟨h1,h2⟩:=ih (p+u.length+1) s hs
      simp only [nameInputLength] at h2
      omega

/-- One delimiter scan and one output per expansion symbol. The trace can
be evaluated by walking each bounded span in reverse and forward order. -/
def binaryNameWork (w : List (List Bool)) : ℕ := (rawInput w).length+(expand w).length

theorem binary_name_work (w : List (List Bool)) :
    binaryNameWork w=3*nameInputLength w := by
  simp [binaryNameWork,rawInput_length,expansion_length];omega

theorem binary_name_register_bits (w : List (List Bool)) (s : ℕ×ℕ)
    (hs:s∈spansFrom 0 w) (i : ℕ) (hi:i≤s.2) :
    ∀ n∈[s.1,s.2,i,s.1+i],Nat.clog 2 (n+1)≤Nat.clog 2 (nameInputLength w+1) := by
  have hb:= (span_bounds 0 w s hs).2
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  apply Nat.clog_mono_right 2
  rcases hn with rfl|rfl|rfl|rfl <;> omega

end ClickomaniaBinaryNames

module
public import ClickomaniaMachineBounds
public import ClickomaniaRawBinary
public import ClickomaniaTableDP
@[expose] public section
namespace ClickomaniaWordRAM
open List
set_option maxHeartbeats 900000

/-- Ordinary finite-program RAM, with zero-initialized random-access memory.
The operational semantics uses mathematical finite words; bounding all
intermediate magnitudes verifies the permitted logarithmic word size. A
program halts explicitly; exhausting its declared polynomial fuel is not
successful termination. -/
inductive Instr where
  | set (r : ℕ) (value : Expr)
  | load (r : ℕ) (address : Expr)
  | store (address value : Expr)
  | go (pc : ℕ)
  | branch (condition : Expr) (yes no : ℕ)
  | emit (value : Expr)
  | halt
  deriving Inhabited

structure RAMProgram where
  registers : ℕ
  fuelPower : ℕ
  code : List Instr
  deriving Inhabited

structure RunState where
  pc : ℕ
  regs : List ℕ
  memory : ℕ → ℕ
  output : List ℕ
  work : ℕ
  peak : ℕ
  cells : ℕ
  halted : Bool

def initial (r f : ℕ) : RunState :=
  ⟨0,List.replicate r 0,fun _=>0,[],f,0,r,false⟩

def charge (s : RunState) (w p : ℕ) : RunState :=
  {s with work:=s.work+w+1,peak:=max s.peak (max p s.pc)}

def step (program : RAMProgram) (input : List ℕ) (s : RunState) : RunState :=
  let val (e : Expr) := e.eval input s.regs
  let wk (e : Expr) := e.work input s.regs
  let pk (e : Expr) := e.peak input s.regs
  let next := s.pc+1
  if s.halted then s else
  match program.code[s.pc]? with
  | none => charge s 0 0
  | some (.halt) => {charge s 0 0 with halted:=true}
  | some (.set r e) =>
    {charge s (wk e) (pk e) with pc:=next,regs:=s.regs.set r (val e)}
  | some (.load r e) =>
    let a:=val e
    let v:=s.memory a
    {charge s (wk e+1) (max (pk e) v) with pc := next, regs := s.regs.set r v, cells := max s.cells (a+1+program.registers)}
  | some (.store a e) =>
    {charge s (wk a+wk e+1) (max (pk a) (pk e)) with pc := next, memory := Function.update s.memory (val a) (val e), cells := max s.cells (val a+1+program.registers)}
  | some (.go p) => {charge s 0 p with pc:=p}
  | some (.branch c y n) =>
    {charge s (wk c) (max (pk c) (max y n)) with pc:=if val c=0 then n else y}
  | some (.emit e) =>
    {charge s (wk e+1) (pk e) with pc:=next,output:=s.output++[val e]}

def ramRun (p : RAMProgram) (input : List ℕ) : ℕ→RunState→RunState
  | 0,s => s
  | fuel+1,s => if s.halted then s else ramRun p input fuel (step p input s)

structure Result where
  output : List ℕ
  time : ℕ
  peak : ℕ
  words : ℕ
  halted : Bool

/-- A bound for the evaluation scratch words of the fixed expression tree.
Width requires a dividend and a counter. -/
def Expr.scratch : Expr→ℕ
  | .lit _ | .reg _ | .len => 2
  | .read e | .table _ e | .width e => 4+e.scratch
  | .op _ a b => 4+a.scratch+b.scratch
  | .choose c a b => 4+c.scratch+a.scratch+b.scratch

def Instr.scratch : Instr→ℕ
  | .set _ e | .load _ e | .emit e => e.scratch+4
  | .store e f => e.scratch+f.scratch+4
  | .branch e _ _ => e.scratch+4
  | .go _ | .halt => 4

def RAMProgram.run (p : RAMProgram) (input : List ℕ) : Result :=
  let fuel := (input.length+2)^p.fuelPower
  let s:=ramRun p input fuel (initial p.registers (p.fuelPower+3))
  ⟨s.output,s.work,max s.peak fuel,s.cells+(p.code.map Instr.scratch).sum+16,s.halted⟩

def Stream.scratch : Stream→ℕ
  | .skip => 2
  | .emit e => 2+e.scratch
  | .seq a b => 2+a.scratch+b.scratch
  | .bind e .skip => 5+e.scratch+2
  | .bind e b => 5+e.scratch+b.scratch
  | .loop e b => 5+e.scratch+b.scratch
  | .choose c a b => 3+c.scratch+a.scratch+b.scratch

theorem Stream.output_le_work (p : Stream) (input regs : List ℕ) :
    (p.eval input regs).length≤p.work input regs := by
  induction p generalizing regs with
  | skip => simp [Stream.eval,Stream.work]
  | emit e => simp [Stream.eval,Stream.work]
  | seq a b ha hb =>
    have h1:=ha regs; have h2:=hb regs
    simp only [Stream.eval,Stream.work,length_append];omega
  | bind e b hb =>
    simp only [Stream.eval,Stream.work]; have h:=hb (e.eval input regs::regs); omega
  | loop e b hb =>
    simp only [Stream.eval,Stream.work,List.length_flatMap]
    have hs (xs : List ℕ) :
        (xs.map (fun i=>(b.eval input (i::regs)).length)).sum ≤
        (xs.map (fun i=>b.work input (i::regs)+3)).sum := by
      induction xs with
      | nil => simp
      | cons i xs ih =>
        simp only [List.map_cons,List.sum_cons]
        have h:=hb (i::regs);omega
    exact (hs _).trans (by omega)
  | choose e a b ha hb =>
    simp only [Stream.eval,Stream.work]
    have h1:=ha regs; have h2:=hb regs
    split <;> omega

theorem step_output_work (p : RAMProgram) (input : List ℕ) (s : RunState)
    (h:s.output.length≤s.work) :
    (step p input s).output.length≤(step p input s).work := by
  unfold step
  split
  · exact h
  · split <;> simp [charge] <;> omega

theorem ramRun_output_work (p : RAMProgram) (input : List ℕ) (fuel : ℕ) (s : RunState)
    (h:s.output.length≤s.work) :
    (ramRun p input fuel s).output.length≤(ramRun p input fuel s).work := by
  induction fuel generalizing s with
  | zero => exact h
  | succ f ih =>
    rw [ramRun]
    split
    · exact h
    · exact ih _ (step_output_work p input s h)

theorem RAMProgram.output_le_time (p : RAMProgram) (input : List ℕ) :
    (p.run input).output.length≤(p.run input).time := by
  exact ramRun_output_work p input _ _ (by simp [initial])

/-- Count/select sink for replay. Output symbols are observed in order but
not retained. It uses only the output counter, selected symbol, and requested
index. Its result is mathematically the requested indexed symbol. -/
def sinkStep (j : ℕ) (c : ℕ×ℕ) (x : ℕ) : ℕ×ℕ :=
  (c.1+1,if c.1=j then x else c.2)

theorem sink_count (xs : List ℕ) (j : ℕ) (c : ℕ×ℕ) :
    (xs.foldl (sinkStep j) c).1=c.1+xs.length := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih => simp [ih,sinkStep];omega

theorem sink_select (xs : List ℕ) (j k v : ℕ) :
    (xs.foldl (sinkStep j) (k,v)).2=
      if k≤j then (xs[j-k]?).getD v else v := by
  induction xs generalizing k v with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,sinkStep,ih]
    rcases Nat.lt_trichotomy j k with h|rfl|h
    · simp [Nat.not_le_of_gt h,show k≠j by omega,show ¬k+1≤j by omega]
    · simp [show ¬j+1≤j by omega]
    · have hsub:j-k=(j-(k+1))+1 := by omega
      rw [if_pos (by omega : k≤j),if_pos (by omega : k+1≤j),
        if_neg (by omega : k≠j),hsub,List.getElem?_cons_succ]

theorem replay_read (xs : List ℕ) (j : ℕ) :
    (xs.foldl (sinkStep j) (0,0)).2=xs[j]?.getD 0 := by
  simpa using sink_select xs j 0 0

/-- Procedural machine. Buffered composition uses a written intermediate RAM
array. Replay composition uses a count pass and reruns the first machine into
a selecting sink at each input read by the second; it never stores that array.
These are executable control procedures for finite nested programs. In the
semantics the list passed to the second run denotes its read-only input oracle,
not allocated storage in replay mode. The recorded time is a conservative
charge: it allows replay for every charged operation of the second program. -/
inductive Program where
  | ram (p : RAMProgram)
  | stream (p : Stream)
  | binaryNames
  | intervalWinner
  | buffered (a b : Program)
  | replay (a b : Program)

def Program.run (p : Program) (input : List ℕ) : Result :=
  match p with
  | .ram m => m.run input
  | .stream s => ⟨s.eval input [],s.work input [],s.peak input [],s.scratch,true⟩
  | .binaryNames => ⟨pointerExpand input 0 input.length,rawWork input,input.length+4,20,true⟩
  | .intervalWinner =>
    let w:=input.toArray
    ⟨if ClickomaniaInterval.decideWinner w then [1] else [0],
      64*(ClickomaniaInterval.countedTable w w.size).2+64,
      (input.length+2)^2+4,(input.length+2)^2+32,true⟩
  | .buffered a b =>
    let r:=a.run input
    let s:=b.run r.output
    ⟨s.output,3*r.time+3+s.time,
      max (max r.peak s.peak) (max input.length r.output.length),
      r.words+s.words+r.output.length+8,r.halted && s.halted⟩
  | .replay a b =>
    let r:=a.run input
    let s:=b.run r.output
    ⟨s.output,(s.time+2)*(3*r.time+6)+s.time+3,
      max (max r.peak s.peak) (max input.length r.output.length),
      r.words+s.words+12,r.halted && s.halted⟩

theorem Program.output_le_time (p : Program) (input : List ℕ) :
    (p.run input).output.length≤(p.run input).time := by
  induction p generalizing input with
  | ram m => exact m.output_le_time input
  | stream s => exact s.output_le_work input []
  | binaryNames =>
    change (pointerExpand input 0 input.length).length≤rawWork input
    rw [pointerExpand_start]
    exact rawExpand_output_work input
  | intervalWinner =>
    simp only [Program.run]
    split <;> simp <;> omega
  | buffered a b ha hb =>
    have h:=hb (a.run input).output
    simp only [Program.run]
    omega
  | replay a b ha hb =>
    have h:=hb (a.run input).output
    simp only [Program.run]
    omega

end ClickomaniaWordRAM

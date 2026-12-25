module
public import ClickomaniaStreaming
public import ClickomaniaBinaryNamesResource
public import ClickomaniaExponent
@[expose] public section

namespace ClickomaniaWordRAM
open List

/-- Fixed finite expression syntax for natural-word arithmetic. A word shift
is used only as a bit test (thus does not construct an exponentially large
integer). Table entries are literal program constants. Input is read-only
random access. The capped arithmetic semantics is certified by word bounds
before interpreting the execution on a bounded-word machine. -/
inductive Op where
  | add | sub | mul | quot | rem | less | equal | bit
  deriving DecidableEq, Inhabited

def Op.eval : Op → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .quot => (· / ·)
  | .rem => (· % ·)
  | .less => fun a b => if a < b then 1 else 0
  | .equal => fun a b => if a = b then 1 else 0
  | .bit => fun a b => if a.testBit b then 1 else 0

inductive Expr where
  | lit (v : ℕ)
  | reg (i : ℕ)
  | len
  | read (index : Expr)
  | table (values : List ℕ) (index : Expr)
  | op (o : Op) (left right : Expr)
  | choose (condition yes no : Expr)
  | width (value : Expr)
  deriving Inhabited

/-- The width primitive denotes the explicit binary-width loop, with a charge
of one operation per binary digit plus a fixed termination overhead. It is
not treated as a unit time logarithm. -/
def Expr.eval (input regs : List ℕ) : Expr → ℕ
  | .lit v => v
  | .reg i => regs[i]?.getD 0
  | .len => input.length
  | .read e => input[(e.eval input regs)]?.getD 0
  | .table values e => values[(e.eval input regs)]?.getD 0
  | .op o a b => o.eval (a.eval input regs) (b.eval input regs)
  | .choose c a b => if c.eval input regs = 0 then b.eval input regs else a.eval input regs
  | .width e => Nat.clog 2 (e.eval input regs + 1)

/-- Worst-case number of charged elementary word operations for one
expression evaluation, including all executed intermediate arithmetic. -/
def Expr.work (input regs : List ℕ) : Expr → ℕ
  | .lit _ | .reg _ | .len => 1
  | .read e => e.work input regs + 1
  | .table values e => e.work input regs + values.length * 3 + 1
  | .op _ a b => a.work input regs + b.work input regs + 1
  | .choose c a b => c.work input regs + a.work input regs + b.work input regs + 1
  | .width e => e.work input regs + 5 * (Nat.clog 2 (e.eval input regs + 1) + 1)

/-- All the values of subexpressions are included, even untaken branches.
The width loop uses no integer larger than its argument plus one. -/
def Expr.peak (input regs : List ℕ) : Expr → ℕ
  | .lit v => v
  | .reg i => regs[i]?.getD 0
  | .len => input.length
  | .read e => max (e.peak input regs) (Expr.eval input regs (.read e))
  | .table values e => max (e.peak input regs) (Expr.eval input regs (.table values e))
  | .op o a b => max (max (a.peak input regs) (b.peak input regs))
                        (Expr.eval input regs (.op o a b))
  | .choose c a b => max (c.peak input regs) (max (a.peak input regs) (b.peak input regs))
  | .width e => max (e.peak input regs+1) (Expr.eval input regs (.width e))

theorem Expr.eval_le_peak (e : Expr) (input regs : List ℕ) :
    e.eval input regs ≤ e.peak input regs := by
  induction e <;> simp only [Expr.eval,Expr.peak]
  all_goals first | omega | (split <;> omega)

def Expr.unitWork : Expr→ℕ
  | .lit _ | .reg _ | .len => 1
  | .read e => e.unitWork+1
  | .table values e => e.unitWork+values.length*3+1
  | .op _ a b => a.unitWork+b.unitWork+1
  | .choose c a b => c.unitWork+a.unitWork+b.unitWork+1
  | .width e => e.unitWork+5

def Expr.noWidth : Expr → Prop
  | .lit _ | .reg _ | .len => True
  | .read e | .table _ e => e.noWidth
  | .op _ a b => a.noWidth ∧ b.noWidth
  | .choose c a b => c.noWidth ∧ a.noWidth ∧ b.noWidth
  | .width _ => False

theorem Expr.work_eq_unit (e : Expr) (hw:e.noWidth) (input regs : List ℕ) :
    e.work input regs=e.unitWork := by
  induction e <;> simp_all [Expr.work,Expr.unitWork,Expr.noWidth]

/-- Finite structured streaming program. A bind pushes one word register,
a bounded loop pushes its current counter, and both restore the old register
file on leaving their finite body. No output list is ever read by a program.
The lists in eval are only the mathematical emitted output. -/
inductive Stream where
  | skip
  | emit (e : Expr)
  | seq (left right : Stream)
  | bind (e : Expr) (body : Stream)
  | loop (count : Expr) (body : Stream)
  | choose (condition : Expr) (yes no : Stream)
  deriving Inhabited

def Stream.eval (input regs : List ℕ) : Stream → List ℕ
  | .skip => []
  | .emit e => [e.eval input regs]
  | .seq a b => a.eval input regs ++ b.eval input regs
  | .bind e b => b.eval input (e.eval input regs :: regs)
  | .loop e b => (List.range (e.eval input regs)).flatMap (fun i=>b.eval input (i::regs))
  | .choose c a b => if c.eval input regs = 0 then b.eval input regs else a.eval input regs

def Stream.work (input regs : List ℕ) : Stream → ℕ
  | .skip => 1
  | .emit e => e.work input regs + 1
  | .seq a b => a.work input regs+b.work input regs+1
  | .bind e b => e.work input regs+b.work input (e.eval input regs :: regs)+2
  | .loop e b => e.work input regs+2+
      ((List.range (e.eval input regs)).map (fun i=>b.work input (i::regs)+3)).sum
  | .choose c a b => c.work input regs+1+
      (if c.eval input regs=0 then b.work input regs else a.work input regs)

def Stream.depth : Stream → ℕ
  | .skip | .emit _ => 0
  | .seq a b | .choose _ a b => max a.depth b.depth
  | .bind _ b | .loop _ b => 1+b.depth

def Stream.peak (input regs : List ℕ) : Stream → ℕ
  | .skip => 0
  | .emit e => e.peak input regs
  | .seq a b => max (a.peak input regs) (b.peak input regs)
  | .bind e b => max (e.peak input regs) (b.peak input (e.eval input regs :: regs))
  | .loop e b => max (e.peak input regs)
     (((List.range (e.eval input regs)).map (fun i=>b.peak input (i::regs))).foldl max 0)
  | .choose c a b => max (c.peak input regs)
    (if c.eval input regs=0 then b.peak input regs else a.peak input regs)

theorem foldl_max_le {xs : List ℕ} {a b : ℕ} (ha:a≤b) (hx:∀ x∈xs,x≤b) :
    xs.foldl max a≤b := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max_le ha (hx x (by simp))) (fun y hy=>hx y (by simp [hy]))

theorem sum_map_bound {α : Type} (xs : List α) (f : α→ℕ) (b : ℕ)
    (h:∀ x∈xs,f x≤b) : (xs.map f).sum≤xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx:=h x (by simp)
    have hh:=ih (fun y hy=>h y (by simp [hy]))
    simp only [map_cons,sum_cons,length_cons,Nat.add_mul]
    omega

end ClickomaniaWordRAM

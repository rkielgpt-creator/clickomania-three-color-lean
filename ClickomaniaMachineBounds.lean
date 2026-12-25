module
public import ClickomaniaWordRAM
@[expose] public section
namespace ClickomaniaWordRAM
open List
set_option maxHeartbeats 800000

/-- A polynomial cap on time and magnitude, expressed as one fixed exponent
for all sufficiently large base parameters. -/
def PolyCap (f : ℕ→ℕ) : Prop := ∃ k : ℕ,∀ B≥2,f B≤B^k

theorem PolyCap.const (c : ℕ) : PolyCap (fun _=>c) := by
  refine ⟨c,fun B hB=>?_⟩
  exact (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hB _)

theorem PolyCap.ident : PolyCap (fun B=>B) :=
  ⟨1,fun B _=>by simp⟩

theorem PolyCap.add {f g : ℕ→ℕ} (hf:PolyCap f) (hg:PolyCap g) :
    PolyCap (fun B=>f B+g B) := by
  obtain ⟨p,hp⟩:=hf
  obtain ⟨q,hq⟩:=hg
  refine ⟨max p q + 1,fun B hB=>?_⟩
  have h1:= (hp B hB).trans (Nat.pow_le_pow_right (by omega : 0<B) (Nat.le_max_left p q))
  have h2:= (hq B hB).trans (Nat.pow_le_pow_right (by omega : 0<B) (Nat.le_max_right p q))
  rw [pow_succ]
  nlinarith

theorem PolyCap.mul {f g : ℕ→ℕ} (hf:PolyCap f) (hg:PolyCap g) :
    PolyCap (fun B=>f B*g B) := by
  obtain ⟨p,hp⟩:=hf
  obtain ⟨q,hq⟩:=hg
  refine ⟨p+q,fun B hB=>?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (hp B hB) (hq B hB)

theorem PolyCap.comp {f g : ℕ→ℕ} (hf:PolyCap f) (hg:PolyCap g)
    (h:∀ B≥2,2≤g B) : PolyCap (fun B=>f (g B)) := by
  obtain ⟨p,hp⟩:=hf
  obtain ⟨q,hq⟩:=hg
  refine ⟨q*p,fun B hB=>?_⟩
  rw [pow_mul]
  exact (hp _ (h B hB)).trans (Nat.pow_le_pow_left (hq B hB) _)

def EnvBound (B : ℕ) (input regs : List ℕ) : Prop :=
  input.length≤B ∧ ∀ x∈input++regs,x≤B

theorem EnvBound.mono {B C : ℕ} {input regs : List ℕ}
    (h:EnvBound B input regs) (hBC:B≤C) : EnvBound C input regs :=
  ⟨h.1.trans hBC,fun x hx=>(h.2 x hx).trans hBC⟩

theorem EnvBound.push {B : ℕ} {input regs : List ℕ} (h:EnvBound B input regs)
    {v : ℕ} (hv:v≤B) : EnvBound B input (v::regs) := by
  refine ⟨h.1,?_⟩
  intro x hx
  simp only [List.mem_append,List.mem_cons] at hx
  rcases hx with hx|rfl|hx
  · exact h.2 x (by simp [hx])
  · exact hv
  · exact h.2 x (by simp [hx])

theorem getD_le {xs : List ℕ} {B i : ℕ} (h:∀ x∈xs,x≤B) :
    xs[i]?.getD 0 ≤ B := by
  cases e:xs[i]? with
  | none => simp
  | some a => exact h a (List.mem_of_getElem? e)

theorem mem_le_sum (xs : List ℕ) (x : ℕ) (h:x∈xs) : x≤xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl|hh
    · omega
    · have he:=ih hh;omega

theorem getD_le_sum (xs : List ℕ) (i : ℕ) : xs[i]?.getD 0 ≤ xs.sum :=
  getD_le (mem_le_sum xs)

theorem op_bound (o : Op) (a b : ℕ) :
    o.eval a b ≤ (a+1)*(b+1) := by
  cases o <;> simp [Op.eval] <;> first
    | nlinarith
    | exact (Nat.div_le_self _ _).trans (by nlinarith)
    | exact (Nat.mod_le _ _).trans (by nlinarith)
    | (split <;> nlinarith)

/-- Work and the largest intermediate word are jointly bounded by this
directly computed polynomial. -/
def Expr.budget (e : Expr) (B : ℕ) : ℕ :=
  match e with
  | .lit v => v+1
  | .reg _ | .len => B+1
  | .read a => a.budget B+B+1
  | .table xs a => a.budget B+xs.sum+3*xs.length+1
  | .op _ a b => (a.budget B+1)*(b.budget B+1)+a.budget B+b.budget B+1
  | .choose c a b => c.budget B+a.budget B+b.budget B+1
  | .width a => 6*(a.budget B+2)

theorem Expr.budget_poly (e : Expr) : PolyCap e.budget := by
  induction e with
  | lit v => exact PolyCap.const _
  | reg i => exact PolyCap.ident.add (PolyCap.const 1)
  | len => exact PolyCap.ident.add (PolyCap.const 1)
  | read a ha => exact (ha.add PolyCap.ident).add (PolyCap.const 1)
  | table xs a ha => exact (((ha.add (PolyCap.const xs.sum)).add
      (PolyCap.const (3*xs.length))).add (PolyCap.const 1))
  | op o a b ha hb =>
    have hmul := (ha.add (PolyCap.const 1)).mul (hb.add (PolyCap.const 1))
    exact ((hmul.add ha).add hb).add (PolyCap.const 1)
  | choose c a b hc ha hb => exact ((hc.add ha).add hb).add (PolyCap.const 1)
  | width a ha => exact (PolyCap.const 6).mul (ha.add (PolyCap.const 2))

theorem clog_le_value (n : ℕ) : Nat.clog 2 (n+1)≤n+1 :=
  Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)

theorem Expr.budget_bounds (e : Expr) (B : ℕ) (input regs : List ℕ)
    (h:EnvBound B input regs) :
    e.peak input regs≤e.budget B ∧ e.work input regs≤e.budget B := by
  induction e with
  | lit v => simp [Expr.budget,Expr.peak,Expr.work]
  | reg i =>
    have hg:=getD_le (B:=B) (i:=i) (xs:=regs) (fun x hx=>h.2 x (by simp [hx]))
    simp [Expr.budget,Expr.peak,Expr.work];omega
  | len => simp [Expr.budget,Expr.peak,Expr.work]; exact h.1.trans (Nat.le_succ _)
  | read a ih =>
    have hg:=getD_le (B:=B) (i:=a.eval input regs) (xs:=input) (fun x hx=>h.2 x (by simp [hx]))
    simp only [Expr.budget,Expr.peak,Expr.work,Expr.eval]
    omega
  | table xs a ih =>
    have hg:=getD_le_sum xs (a.eval input regs)
    simp only [Expr.budget,Expr.peak,Expr.work,Expr.eval]
    omega
  | op o a b ha hb =>
    have h1: a.eval input regs ≤ a.budget B := (a.eval_le_peak input regs).trans ha.1
    have h2: b.eval input regs ≤ b.budget B := (b.eval_le_peak input regs).trans hb.1
    have hc: o.eval (a.eval input regs) (b.eval input regs)≤
        (a.budget B+1)*(b.budget B+1) :=
      (op_bound _ _ _).trans (Nat.mul_le_mul (by omega) (by omega))
    simp only [Expr.budget,Expr.peak,Expr.work,Expr.eval]
    omega
  | choose c a b hc ha hb =>
    simp only [Expr.budget,Expr.peak,Expr.work]
    omega
  | width a ha =>
    have hv: a.eval input regs ≤ a.budget B := (a.eval_le_peak input regs).trans ha.1
    have hl:=clog_le_value (a.eval input regs)
    simp only [Expr.budget,Expr.peak,Expr.work,Expr.eval]
    omega

def Stream.budget (p : Stream) (B : ℕ) : ℕ :=
  match p with
  | .skip => 1
  | .emit e => e.budget B+1
  | .seq a b => a.budget B+b.budget B+1
  | .bind e b => e.budget B+b.budget (B+e.budget B+1)+2
  | .loop e b => e.budget B+2+e.budget B*(b.budget (B+e.budget B+1)+3)
  | .choose e a b => e.budget B+a.budget B+b.budget B+1

theorem Stream.budget_poly (p : Stream) : PolyCap p.budget := by
  induction p with
  | skip => exact PolyCap.const 1
  | emit e => exact e.budget_poly.add (PolyCap.const 1)
  | seq a b ha hb => exact (ha.add hb).add (PolyCap.const 1)
  | bind e b hb =>
    have hc:= (PolyCap.ident.add e.budget_poly).add (PolyCap.const 1)
    exact (e.budget_poly.add (hb.comp hc (fun B hB=>by omega))).add (PolyCap.const 2)
  | loop e b hb =>
    have hc:= (PolyCap.ident.add e.budget_poly).add (PolyCap.const 1)
    have hd:= (hb.comp hc (fun B hB=>by omega)).add (PolyCap.const 3)
    exact (e.budget_poly.add (PolyCap.const 2)).add (e.budget_poly.mul hd)
  | choose e a b ha hb =>
    exact ((e.budget_poly.add ha).add hb).add (PolyCap.const 1)

theorem Stream.budget_bounds (p : Stream) (B : ℕ) (input regs : List ℕ)
    (h:EnvBound B input regs) :
    p.peak input regs≤p.budget B ∧ p.work input regs≤p.budget B := by
  induction p generalizing B regs with
  | skip => simp [Stream.budget,Stream.peak,Stream.work]
  | emit e =>
    have h1:=e.budget_bounds B input regs h
    simp [Stream.budget,Stream.peak,Stream.work];omega
  | seq a b ha hb =>
    have h1:=ha B regs h
    have h2:=hb B regs h
    simp [Stream.budget,Stream.peak,Stream.work];omega
  | bind e b hb =>
    have h1:=e.budget_bounds B input regs h
    have hv: e.eval input regs ≤ e.budget B := (e.eval_le_peak input regs).trans h1.1
    have hh: EnvBound (B+e.budget B+1) input (e.eval input regs::regs) :=
      (h.mono (by omega)).push (by omega)
    have h2:=hb _ _ hh
    simp only [Stream.budget,Stream.peak,Stream.work]
    omega
  | loop e b hb =>
    have h1:=e.budget_bounds B input regs h
    have hv: e.eval input regs ≤ e.budget B := (e.eval_le_peak input regs).trans h1.1
    have hh (i : ℕ) (hi:i∈List.range (e.eval input regs)) :
        EnvBound (B+e.budget B+1) input (i::regs) :=
      (h.mono (by omega)).push (by simp at hi;omega)
    have h2 (i : ℕ) (hi:i∈List.range (e.eval input regs)) :=
      hb _ _ (hh i hi)
    have hmax := foldl_max_le (xs:=(List.range (e.eval input regs)).map
      (fun i=>b.peak input (i::regs))) (a:=0)
      (b:=b.budget (B+e.budget B+1)) (by omega)
      (by intro x hx; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx;exact (h2 i hi).1)
    have hsum := sum_map_bound (List.range (e.eval input regs))
      (fun i=>b.work input (i::regs)+3) (b.budget (B+e.budget B+1)+3)
      (fun i hi=>Nat.add_le_add_right (h2 i hi).2 3)
    simp only [List.length_range] at hsum
    have hm: e.eval input regs*(b.budget (B+e.budget B+1)+3)≤
        e.budget B*(b.budget (B+e.budget B+1)+3) := Nat.mul_le_mul_right _ hv
    simp only [Stream.budget,Stream.peak,Stream.work]
    constructor
    · have hB : b.budget (B+e.budget B+1) ≤
          e.budget B*(b.budget (B+e.budget B+1)+3) ∨ e.eval input regs=0 := by
        by_cases he:e.budget B=0
        · exact .inr (by omega)
        · exact .inl (by
          have h := Nat.mul_le_mul_right (b.budget (B+e.budget B+1)+3) (show 1≤e.budget B by omega)
          simp only [Nat.one_mul] at h; omega)
      rcases hB with ht|ht
      · omega
      · simp [ht];omega
    · omega
  | choose e a b ha hb =>
    have h1:=e.budget_bounds B input regs h
    have h2:=ha B regs h
    have h3:=hb B regs h
    simp only [Stream.budget,Stream.peak,Stream.work]
    split <;> omega

theorem Stream.poly_resources (p : Stream) :
    ∃ k,∀ B≥2,∀ input regs,EnvBound B input regs →
      p.work input regs≤B^k ∧ p.peak input regs≤B^k := by
  obtain ⟨k,hk⟩:=p.budget_poly
  exact ⟨k,fun B hB input regs h=>⟨(p.budget_bounds B input regs h).2.trans (hk B hB),
    (p.budget_bounds B input regs h).1.trans (hk B hB)⟩⟩

/-- Actual bit-width loop: divide the live word by two until zero.
Its iteration count is exactly the required ceiling logarithm. -/
def widthLoop (a : ℕ) : ℕ :=
  if a=0 then 0 else 1+widthLoop (a/2)
termination_by a
decreasing_by omega

theorem widthLoop_eq (a : ℕ) : widthLoop a=Nat.clog 2 (a+1) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rw [widthLoop]
    split
    · rename_i h; subst a; simp
    · rename_i h
      rw [ih (a/2) (by omega), Nat.clog_of_one_lt (by decide : 1<2) (by omega : 1<a+1)]
      have harg : (a+1+2-1)/2=a/2+1 := by omega
      rw [harg]
      omega

/-- Polynomially bounded words have an explicit logarithmic bit-width cap. -/
theorem bits_of_poly {B k v : ℕ} (h:v≤B^k) :
    Nat.clog 2 (v+1)≤k*Nat.clog 2 B+1 := by
  apply Nat.clog_le_of_le_pow
  have hp:=Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1<2) B) k
  rw [←pow_mul] at hp
  rw [pow_succ,Nat.mul_comm k (Nat.clog 2 B)]
  have hpos : 0<2^(Nat.clog 2 B*k) := by positivity
  omega

end ClickomaniaWordRAM

module

public import Std

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# The graph of Section 3

This file is independent of any claims concerning word games or generating
functions. A balanced walk is defined by the empty walk, silent edges,
concatenation, and matching an opening and a closing around a balanced walk.
These rules generate balanced walks on the displayed directed graph and
count even silent edges. In particular they impose no recursion on ranks.

To avoid choosing an enumeration of six elements, the vertices are indexed by
*all* orders of positive moduli. Any walk starting at a given order visits only
permutations of that order. The lower bound therefore applies to the intended
component, and the optimal witnesses never leave it.
-/

namespace SameGame.Graph

structure Axes where
  a : Nat
  b : Nat
  c : Nat
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c

def Axes.left (q : Axes) : Axes := ⟨q.b, q.a, q.c, q.hb, q.ha, q.hc⟩
def Axes.right (q : Axes) : Axes := ⟨q.a, q.c, q.b, q.ha, q.hc, q.hb⟩
def Axes.period (q : Axes) := q.a * q.b * q.c

theorem Axes.period_pos (q : Axes) : 0 < q.period :=
  Nat.mul_pos (Nat.mul_pos q.ha q.hb) q.hc

theorem Axes.period_left (q : Axes) : q.left.period = q.period := by
  change q.b * q.a * q.c = q.a * q.b * q.c
  rw [Nat.mul_comm q.b q.a]

theorem Axes.period_right (q : Axes) : q.right.period = q.period :=
  Nat.mul_right_comm q.a q.c q.b

def moduli (m : Nat) (hm : 2 ≤ m) : Axes :=
  ⟨m, m+1, 2*m+1, by omega, by omega, by omega⟩

def residue {n : Nat} (hn : 0 < n) (t : Nat) : Fin n :=
  ⟨t % n, Nat.mod_lt _ hn⟩

def down {n : Nat} (x : Fin n) : Fin n :=
  residue (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt) (x.val + (n-1))

theorem down_injective {n : Nat} {x y : Fin n} (h : down x = down y) : x = y := by
  have undo (a : Fin n) : ((down a).val + 1) % n = a.val := by
    change ((a.val + (n-1)) % n + 1) % n = a.val
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel (by omega),
        Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  apply Fin.ext
  rw [← undo x, h, undo y]

theorem down_residue {n : Nat} (hn : 0 < n) (t : Nat) :
    down (residue hn (t+1)) = residue hn t := by
  apply Fin.ext
  change ((t+1) % n + (n-1)) % n = t % n
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hn,
      Nat.add_mod_right]

/-- A rank is an actual simultaneous representative in the fundamental interval. -/
structure Rank (q : Axes) (x : Fin q.a) (y : Fin q.b) (z : Fin q.c) (t : Nat) : Prop where
  small : t < q.period
  fst : x = residue q.ha t
  snd : y = residue q.hb t
  trd : z = residue q.hc t

/-- The CRT properties used below, invariant under permutations. -/
structure CRT (q : Axes) : Prop where
  common : ∀ t, q.a ∣ t → q.b ∣ t → q.c ∣ t → q.period ∣ t
  total : ∀ (x : Fin q.a) (y : Fin q.b) (z : Fin q.c), ∃ t, Rank q x y z t

theorem CRT.left {q : Axes} (h : CRT q) : CRT q.left where
  common t hb ha hc := by rw [q.period_left]; exact h.common t ha hb hc
  total x y z := by
    obtain ⟨t, r⟩ := h.total y x z
    exact ⟨t, by rw [q.period_left]; exact r.small, r.snd, r.fst, r.trd⟩

theorem CRT.right {q : Axes} (h : CRT q) : CRT q.right where
  common t ha hc hb := by rw [q.period_right]; exact h.common t ha hb hc
  total x y z := by
    obtain ⟨t, r⟩ := h.total x z y
    exact ⟨t, by rw [q.period_right]; exact r.small, r.fst, r.trd, r.snd⟩

private theorem product_dvd {a b k : Nat} (h : a.gcd b = 1) (ha : a ∣ k) (hb : b ∣ k) :
    a * b ∣ k := by
  rw [← Nat.gcd_mul_lcm, h, Nat.one_mul]
  exact Nat.lcm_dvd ha hb

private theorem common_dvd (m t : Nat)
    (ha : m ∣ t) (hb : m+1 ∣ t) (hc : 2*m+1 ∣ t) :
    m * (m+1) * (2*m+1) ∣ t := by
  have ab : m.gcd (m+1) = 1 := by simp
  have ac : m.gcd (2*m+1) = 1 := by simp
  have bc : (m+1).gcd (2*m+1) = 1 := by
    rw [show 2*m+1 = 2*(m+1)-1 by omega, Nat.gcd_mul_right_sub_right (by omega)]
    exact Nat.gcd_one_right _
  have habc : (m*(m+1)).gcd (2*m+1) = 1 := by
    rw [Nat.gcd_mul_left_left_of_gcd_eq_one bc, ac]
  exact product_dvd habc (product_dvd ab ha hb) hc

private theorem coeff_one {u k n : Nat} (eq : u = n*k+1) (hn : 1 < n) :
    u % n = 1 := by
  rw [eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hn]

private theorem mod_part {n x y z A B C : Nat}
    (ha : A % n = 1) (hb : B % n = 0) (hc : C % n = 0) (hx : x < n) :
    (x*A + y*B + z*C) % n = x := by
  rw [Nat.add_mod, Nat.add_mod (x*A), Nat.mul_mod x, Nat.mul_mod y,
      Nat.mul_mod z, ha, hb, hc, Nat.mod_eq_of_lt hx]
  simp [Nat.mod_eq_of_lt hx]

/-- Explicit CRT coefficients. With a = m, b = m+1, c = 2m+1 they are
bc, ac, and ab(c-4), reducing respectively to (1,0,0), (0,1,0), (0,0,1). -/
theorem moduli_crt (m : Nat) (hm : 2 ≤ m) : CRT (moduli m hm) where
  common := common_dvd m
  total x y z := by
    let a := m
    let b := m + 1
    let c := 2*m + 1
    let A := b*c
    let B := a*c
    let C := a*b*(c-4)
    have ha : A % a = 1 := by
      apply coeff_one (k := 2*m+3) _ hm
      simp only [A, b, c, a, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
        Nat.mul_comm m 2, ← Nat.mul_assoc]
      omega
    have hb : B % b = 1 := by
      apply coeff_one (k := 2*m-1) _ (by unfold b; omega)
      have h : b * (2*m-1) + b = b * (2*m) := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      simp only [B, a, b, c, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at *
      omega
    have hc : C % c = 1 := by
      have h1 : C + a*b*4 = a*b*c := by
        unfold C
        rw [← Nat.mul_add, Nat.sub_add_cancel (by unfold c; omega)]
      have h2 : a*b*4+1 = c*c := by
        simp only [a,b,c, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
          Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, show 2*2 = 4 from rfl]
        omega
      have h3 : C + c*c = a*b*c + 1 := by omega
      calc
        C % c = (C + c*c) % c := (Nat.add_mul_mod_self_left _ _ _).symm
        _ = (a*b*c + 1) % c := by rw [h3]
        _ = 1 := by
          rw [Nat.mul_comm (a*b) c, Nat.mul_add_mod, Nat.mod_eq_of_lt (by unfold c; omega)]
    have A₂ : A % b = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)
    have A₃ : A % c = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _)
    have B₁ : B % a = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _)
    have B₃ : B % c = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _)
    have C₁ : C % a = 0 := by unfold C; rw [Nat.mul_assoc]; simp
    have C₂ : C % b = 0 := by unfold C; rw [Nat.mul_right_comm]; simp
    let t := x.val*A + y.val*B + z.val*C
    let q := moduli m hm
    refine ⟨t % q.period, Nat.mod_lt _ q.period_pos, ?_, ?_, ?_⟩
    · apply Fin.ext
      change x.val = t % (a*b*c) % a
      rw [Nat.mul_assoc a b c, Nat.mod_mul_right_mod]
      exact (mod_part ha B₁ C₁ x.isLt).symm
    · apply Fin.ext
      change y.val = t % (a*b*c) % b
      rw [Nat.mul_right_comm a b c, Nat.mod_mul_left_mod]
      unfold t
      rw [Nat.add_comm (x.val*A)]
      exact (mod_part hb A₂ C₂ y.isLt).symm
    · apply Fin.ext
      change z.val = t % (a*b*c) % c
      rw [Nat.mod_mul_left_mod]
      unfold t
      rw [Nat.add_comm, ← Nat.add_assoc]
      exact (mod_part hc A₃ B₃ z.isLt).symm

/-! ## Exact directions and labels of the six families of non-silent edges -/

inductive State where
  | L (q : Axes) (x : Fin q.a) (y : Fin q.b)
  | P (q : Axes) (x : Fin q.a) (y : Fin q.b)
  | H (q : Axes) (x : Fin q.a) (z : Fin q.c)
  | T (q : Axes) (y : Fin q.b) (z : Fin q.c)
  | R (q : Axes) (y : Fin q.b) (z : Fin q.c)

def State.order : State → Axes
  | .L q _ _ | .P q _ _ | .H q _ _ | .T q _ _ | .R q _ _ => q

def State.phase : State → Nat
  | .L .. => 0
  | .P .. => 1
  | .H .. => 2
  | .T .. => 3
  | .R .. => 4

inductive Label where
  | A (q : Axes) (y : Fin q.b)
  | F (q : Axes)
  | G (q : Axes)

inductive Open : State → Label → State → Prop where
  | A (q : Axes) (x : Fin q.a) (y : Fin q.b) :
    Open (.L q x y) (.A q y) (.P q x y)
  | F (q : Axes) (x : Fin q.a) (y : Fin q.b) :
    Open (.P q x y) (.F q) (.L q.left (down y) (down x))
  | G (q : Axes) (x : Fin q.a) (z : Fin q.c) :
    Open (.H q x z) (.G q) (.L q.right (down x) (down z))

inductive Close : State → Label → State → Prop where
  | A (q : Axes) (y : Fin q.b) (z : Fin q.c) :
    Close (.T q y z) (.A q y) (.R q y z)
  | F (q : Axes) (x : Fin q.a) (z : Fin q.c) :
    Close (.R q.left (down x) (down z)) (.F q) (.H q x z)
  | G (q : Axes) (y : Fin q.b) (z : Fin q.c) :
    Close (.R q.right (down z) (down y)) (.G q) (.T q y z)

inductive Walk : State → State → Nat → Prop where
  | nil (s : State) : Walk s s 0
  | quiet (q : Axes) :
    Walk (.L q (residue q.ha 0) (residue q.hb 0))
         (.R q (residue q.hb 0) (residue q.hc 0)) 1
  | join {s u t : State} {j k : Nat} : Walk s u j → Walk u t k → Walk s t (j+k)
  | wrap {s u v t : State} {lab : Label} {j : Nat} :
    Open s lab u → Walk u v j → Close v lab t → Walk s t (j+2)

/-! ## Structure forced by the graph

The trees below are derived from arbitrary balanced walks, not part of the
definition of a walk. The intermediate shapes preserve only the coordinates
forced by the endpoints of the matched labels.
-/

private inductive Tree : (q : Axes) → Fin q.a → Fin q.b → Fin q.c → Nat → Prop where
  | base (q : Axes) :
    Tree q (residue q.ha 0) (residue q.hb 0) (residue q.hc 0) 1
  | step {q : Axes} {x : Fin q.a} {y : Fin q.b} {z : Fin q.c} {l r : Nat} :
    Tree q.left (down y) (down x) (down z) l →
    Tree q.right (down x) (down z) (down y) r →
    Tree q x y z ((l+2)+(r+2)+2)

private inductive Shape : State → State → Nat → Prop where
  | nil (s : State) : Shape s s 0
  | lr {q : Axes} {x : Fin q.a} {y : Fin q.b} {z : Fin q.c} {n : Nat} :
    Tree q x y z n → Shape (.L q x y) (.R q y z) n
  | ph {q : Axes} {x : Fin q.a} {y : Fin q.b} {z : Fin q.c} {n : Nat} :
    Tree q.left (down y) (down x) (down z) n →
    Shape (.P q x y) (.H q x z) (n+2)
  | ht {q : Axes} {x : Fin q.a} {y : Fin q.b} {z : Fin q.c} {n : Nat} :
    Tree q.right (down x) (down z) (down y) n →
    Shape (.H q x z) (.T q y z) (n+2)
  | pt {q : Axes} {x : Fin q.a} {a b : Fin q.b} {z : Fin q.c} {l r : Nat} :
    Tree q.left (down a) (down x) (down z) l →
    Tree q.right (down x) (down z) (down b) r →
    Shape (.P q x a) (.T q b z) ((l+2)+(r+2))

private theorem Shape.join {s u t : State} {j k : Nat}
    (first : Shape s u j) (next : Shape u t k) : Shape s t (j+k) := by
  cases first with
  | nil => rw [Nat.zero_add]; exact next
  | lr tr => cases next; exact .lr tr
  | ph tr =>
    cases next with
    | nil => exact .ph tr
    | ht tr' => exact .pt tr tr'
  | ht tr => cases next; exact .ht tr
  | pt lt rt => cases next; exact .pt lt rt

private theorem Shape.lr_inv {q : Axes} {x : Fin q.a} {a b : Fin q.b} {z : Fin q.c} {n : Nat}
    (w : Shape (.L q x a) (.R q b z) n) : a = b ∧ Tree q x a z n := by
  cases w with
  | lr h => exact ⟨rfl, h⟩

private theorem Shape.wrap {s u v t : State} {lab : Label} {j : Nat}
    (op : Open s lab u) (inside : Shape u v j) (cl : Close v lab t) :
    Shape s t (j+2) := by
  cases op with
  | A =>
    cases cl
    cases inside with
    | pt lt rt => exact .lr (.step lt rt)
  | F =>
    cases cl
    obtain ⟨h, tr⟩ := inside.lr_inv
    cases down_injective h
    exact .ph tr
  | G =>
    cases cl
    obtain ⟨h, tr⟩ := inside.lr_inv
    cases down_injective h
    exact .ht tr

private theorem Walk.shape {s t : State} {n : Nat} (w : Walk s t n) : Shape s t n := by
  induction w with
  | nil s => exact .nil s
  | quiet q => exact .lr (.base q)
  | join _ _ h g => exact .join h g
  | wrap op _ cl ih => exact .wrap op ih cl

theorem Walk.order_phase {s t : State} {n : Nat} (w : Walk s t n) (hn : 0 < n) :
    s.order = t.order ∧ s.phase < t.phase := by
  cases w.shape with
  | nil => omega
  | lr | ph | ht | pt => exact ⟨rfl, by simp [State.phase]⟩

/-! ## Sharp extremal result -/

def cost : Nat → Nat
  | 0 => 1
  | t+1 => (cost t + 2) + (cost t + 2) + 2

theorem cost_formula (t : Nat) : cost t + 6 = 7 * 2^t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [cost, Nat.pow_succ, ← Nat.mul_assoc, ← ih]
    omega

theorem cost_ge_pow (t : Nat) : 2^t ≤ cost t := by
  have h := cost_formula t
  have hp : 0 < 2^t := Nat.pow_pos (by omega)
  omega

private theorem Tree.cost_le {q : Axes} {x : Fin q.a} {y : Fin q.b}
    {z : Fin q.c} {n : Nat} (w : Tree q x y z n) (h : CRT q) {t : Nat}
    (rank : Rank q x y z t) : cost t ≤ n := by
  induction w generalizing t with
  | base q =>
    have div (d : Nat) (hd : 0 < d) (eq : residue hd 0 = residue hd t) : d ∣ t := by
      apply Nat.dvd_of_mod_eq_zero
      have e := congrArg Fin.val eq
      change 0 % d = t % d at e
      exact e.symm.trans (Nat.zero_mod d)
    have ht := h.common t (div _ _ rank.fst) (div _ _ rank.snd) (div _ _ rank.trd)
    have zz : t = 0 := by
      apply Classical.byContradiction
      intro hn
      exact Nat.not_le_of_gt rank.small (Nat.le_of_dvd (by omega) ht)
    rw [zz, cost]; exact Nat.le_refl _
  | @step q x y z l r _ _ ihl ihr =>
    cases t with
    | zero => rw [cost]; omega
    | succ t =>
      have hx : down x = residue q.ha t := by rw [rank.fst, down_residue]
      have hy : down y = residue q.hb t := by rw [rank.snd, down_residue]
      have hz : down z = residue q.hc t := by rw [rank.trd, down_residue]
      have ht : t < q.period := Nat.lt_trans (Nat.lt_succ_self t) rank.small
      have hl := ihl h.left (t := t) ⟨by rw [q.period_left]; exact ht, hy, hx, hz⟩
      have hr := ihr h.right (t := t) ⟨by rw [q.period_right]; exact ht, hx, hz, hy⟩
      rw [cost]
      omega

private theorem achieve (q : Axes) (t : Nat) :
    Walk (.L q (residue q.ha t) (residue q.hb t))
         (.R q (residue q.hb t) (residue q.hc t)) (cost t) := by
  induction t generalizing q with
  | zero => exact .quiet q
  | succ t ih =>
    let x := residue q.ha (t+1)
    let y := residue q.hb (t+1)
    let z := residue q.hc (t+1)
    have hl : Walk (.L q.left (down y) (down x))
        (.R q.left (down x) (down z)) (cost t) := by
      rw [show down y = residue q.hb t from down_residue q.hb t,
        show down x = residue q.ha t from down_residue q.ha t,
        show down z = residue q.hc t from down_residue q.hc t]
      exact ih q.left
    have hr : Walk (.L q.right (down x) (down z))
        (.R q.right (down z) (down y)) (cost t) := by
      rw [show down x = residue q.ha t from down_residue q.ha t,
        show down z = residue q.hc t from down_residue q.hc t,
        show down y = residue q.hb t from down_residue q.hb t]
      exact ih q.right
    exact .wrap (.A q x y)
      (.join (.wrap (.F q x y) hl (.F q x z)) (.wrap (.G q x z) hr (.G q y z)))
      (.A q y z)

theorem Rank.achieved {q : Axes} {x : Fin q.a} {y : Fin q.b} {z : Fin q.c} {t : Nat}
    (rank : Rank q x y z t) : Walk (.L q x y) (.R q y z) (cost t) := by
  rw [rank.fst, rank.snd, rank.trd]
  exact achieve q t

theorem Walk.lower {q : Axes} {x : Fin q.a} {y y' : Fin q.b} {z : Fin q.c}
    {n t : Nat} (w : Walk (.L q x y) (.R q y' z) n) (h : CRT q) (rank : Rank q x y z t) :
    y' = y ∧ cost t ≤ n := by
  obtain ⟨e, tr⟩ := w.shape.lr_inv
  exact ⟨e.symm, tr.cost_le h rank⟩

/-- The if-and-only-if and the sharp minimum in Lemma 5. -/
theorem graph_lemma {q : Axes} (h : CRT q) (x : Fin q.a) (y y' : Fin q.b) (z : Fin q.c) :
    ((∃ n, Walk (.L q x y) (.R q y' z) n) ↔ y' = y) ∧
    ∀ t, Rank q x y z t →
      Walk (.L q x y) (.R q y z) (7*2^t - 6) ∧
      ∀ n, Walk (.L q x y) (.R q y' z) n → 2^t ≤ 7*2^t - 6 ∧ 7*2^t - 6 ≤ n := by
  constructor
  · constructor
    · rintro ⟨n,w⟩
      exact w.shape.lr_inv.1.symm
    · intro e
      cases e
      obtain ⟨t, r⟩ := h.total x y z
      exact ⟨cost t, r.achieved⟩
  · intro t rank
    have hc : 7 * 2^t - 6 = cost t := by have := cost_formula t; omega
    rw [hc]
    exact ⟨rank.achieved, fun _ w => ⟨cost_ge_pow t, (w.lower h rank).2⟩⟩

theorem Rank.unique {q : Axes} (h : CRT q) {x : Fin q.a} {y : Fin q.b} {z : Fin q.c}
    {t u : Nat} (r : Rank q x y z t) (s : Rank q x y z u) : t = u := by
  have h₁ := (r.achieved.lower h s).2
  have h₂ := (s.achieved.lower h r).2
  have ht := cost_formula t
  have hu := cost_formula u
  have hpow : 2^t = 2^u := by omega
  by_cases hlt : t < u
  · have := Nat.pow_lt_pow_of_lt (a := 2) (by omega) hlt
    omega
  by_cases hgt : u < t
  · have := Nat.pow_lt_pow_of_lt (a := 2) (by omega) hgt
    omega
  omega

/-- The two phase classes used for the one-uncovered-end case in Section 4. -/
def State.outer : State → Bool
  | .L .. | .R .. => true
  | _ => false

theorem Walk.outer_eq {s t : State} {n : Nat} (w : Walk s t n) :
    s.outer = t.outer := by
  cases w.shape <;> rfl

/-- An entrance or exit coordinate is the residue of -1. -/
def last {n : Nat} (hn : 0 < n) : Fin n := ⟨n-1, by omega⟩

private theorem last_eq {n p : Nat} (hn : 0 < n) (hp : 0 < p) (h : n ∣ p) :
    last hn = residue hn (p-1) := by
  apply Fin.ext
  change n-1 = (p-1) % n
  have e : p-1 + n = n-1 + p := by omega
  obtain ⟨k, hk⟩ := h
  calc
    n-1 = (n-1) % n := (Nat.mod_eq_of_lt (by omega)).symm
    _ = (n-1 + p) % n := by rw [hk, Nat.add_mul_mod_self_left]
    _ = (p-1) % n := by rw [← e, Nat.add_mod_right]

theorem last_rank (q : Axes) :
    Rank q (last q.ha) (last q.hb) (last q.hc) (q.period-1) := by
  have hp := q.period_pos
  refine ⟨by omega, last_eq _ hp ?_, last_eq _ hp ?_, last_eq _ hp ?_⟩
  · unfold Axes.period
    rw [Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  · unfold Axes.period
    rw [Nat.mul_right_comm]
    exact Nat.dvd_mul_left _ _
  · exact Nat.dvd_mul_left _ _

def entry (q : Axes) : State := .L q (last q.ha) (last q.hb)
def exit (q : Axes) : State := .R q (last q.hb) (last q.hc)
def limit (q : Axes) : Nat := 2^(q.period-1)

theorem between_resets {q : Axes} (h : CRT q) {n : Nat}
    (w : Walk (entry q) (exit q) n) : limit q ≤ n :=
  Nat.le_trans (cost_ge_pow _) (w.lower h (last_rank q)).2

/-! ## Walks recording the list of edges, with both copies and both resets

For a fixed choice of axis order q, the two copies are indexed by false and
true. In a Path the Boolean parameter says whether resets are allowed.
Thus Path q false is the ordinary balanced relation on actual edge lists.
-/
abbrev Vertex := Bool × State

inductive Mark where
  | ordinary (copy : Bool) (lab : Label)
  | reset

inductive Edge where
  | epsilon (s t : Vertex)
  | push (s : Vertex) (lab : Mark) (t : Vertex)
  | pop (s : Vertex) (lab : Mark) (t : Vertex)

def zeroL (p : Axes) : State := .L p (residue p.ha 0) (residue p.hb 0)
def zeroR (p : Axes) : State := .R p (residue p.hb 0) (residue p.hc 0)

def plusZ (q : Axes) : Edge := .push (false, exit q) .reset (true, entry q)
def minusZ (q : Axes) : Edge := .pop (true, exit q) .reset (false, entry q)

inductive Path (q : Axes) (resets : Bool) : Vertex → List Edge → Vertex → Prop where
  | empty (s : Vertex) : Path q resets s [] s
  | quiet (i : Bool) (p : Axes) :
    Path q resets (i, zeroL p) [.epsilon (i, zeroL p) (i, zeroR p)] (i, zeroR p)
  | join {s u t : Vertex} {es fs : List Edge} :
    Path q resets s es u → Path q resets u fs t → Path q resets s (es++fs) t
  | wrap {i : Bool} {s u v t : State} {l : Label} {es : List Edge} :
    Open s l u → Path q resets (i,u) es (i,v) → Close v l t →
    Path q resets (i,s)
      (.push (i,s) (.ordinary i l) (i,u) :: es ++ [.pop (i,v) (.ordinary i l) (i,t)]) (i,t)
  | reset {es : List Edge} : resets = true →
    Path q resets (true, entry q) es (true, exit q) →
    Path q resets (false, exit q) (plusZ q :: es ++ [minusZ q]) (false, entry q)

theorem Walk.record {s t : State} {n : Nat} (w : Walk s t n) (q : Axes) (i resets : Bool) :
    ∃ es, Path q resets (i,s) es (i,t) ∧ es.length = n := by
  induction w with
  | nil => exact ⟨_, .empty _, rfl⟩
  | quiet p => exact ⟨_, .quiet i p, rfl⟩
  | join _ _ h₁ h₂ =>
    obtain ⟨_,ha,ea⟩ := h₁
    obtain ⟨_,hb,eb⟩ := h₂
    exact ⟨_, .join ha hb, by rw [List.length_append, ea, eb]⟩
  | wrap op _ cl ih =>
    obtain ⟨_,h,e⟩ := ih
    exact ⟨_, .wrap op h cl, by simp [e, Nat.add_assoc]⟩

theorem Path.erase {q : Axes} {s t : Vertex} {es : List Edge}
    (h : Path q false s es t) : s.1 = t.1 ∧ Walk s.2 t.2 es.length := by
  induction h with
  | empty => exact ⟨rfl, .nil _⟩
  | quiet => exact ⟨rfl, .quiet _⟩
  | join _ _ ih jh =>
    rw [List.length_append]
    exact ⟨ih.1.trans jh.1, .join ih.2 jh.2⟩
  | wrap op _ cl ih =>
    refine ⟨rfl, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    exact .wrap op ih.2 cl
  | reset he => contradiction

theorem Path.minimum {q : Axes} {i : Bool} {es : List Edge}
    (h : CRT q) (w : Path q false (i, entry q) es (i, exit q)) :
    limit q ≤ es.length := between_resets h w.erase.2

theorem closed_walk (q : Axes) :
    ∃ es, Path q true (false, entry q) es (false, entry q) ∧
      0 < es.length ∧ es.length = 7 * 2^q.period - 10 := by
  have w : Walk (entry q) (exit q) (cost (q.period-1)) := (last_rank q).achieved
  obtain ⟨es, a, he⟩ := w.record q false true
  obtain ⟨fs, b, hf⟩ := w.record q true true
  refine ⟨_, .join a (.reset rfl b), ?_⟩
  have hc := cost_formula (q.period-1)
  have hp : 2^q.period = 2^(q.period-1)*2 := by
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel q.period_pos]
  simp only [List.length_append, List.length_cons, List.length_nil, he, hf]
  omega

end SameGame.Graph

module
public import ClickomaniaInterval
public import Mathlib.Tactic
@[expose] public section
namespace ClickomaniaInterval
open List SameGame
variable {A : Type} [DecidableEq A]

abbrev Table := Array (Array Bool)

/-- Row n contains intervals of length n; column i is their start. -/
def cell (tab : Table) (n i : ℕ) : Bool :=
  ((tab[n]?.getD #[])[i]?).getD false

def evaluateCell (w : Array A) (tab : Table) (i l : ℕ) : Bool :=
  (List.range l).any fun k =>
    decide (w[i]? = w[i+1+k]?) && cell tab k (i+1) &&
      (cell tab (l-k-1) (i+k+2) || cell tab (l-k) (i+k+1))

/-- The row of intervals of length l+1, computed only from shorter rows. -/
def nextRow (w : Array A) (tab : Table) (l : ℕ) : Array Bool :=
  Array.ofFn fun i : Fin (w.size+1) =>
    if i.val+l+1≤w.size then evaluateCell w tab i.val l else false

/-- The actual array table. Every earlier row is shared, and each new row
is appended once. Out-of-range cells are false except the empty row. -/
def table (w : Array A) (n : ℕ) : Table :=
  Nat.rec (#[Array.replicate (w.size+1) true])
    (fun i tab => tab.push (nextRow w tab i)) n

theorem table_succ (w : Array A) (n : ℕ) :
    table w (n+1) = (table w n).push (nextRow w (table w n) n) := rfl

theorem table_size (w : Array A) (n : ℕ) : (table w n).size=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table_succ,ih]

theorem cell_push_old (tab : Table) (row : Array Bool) (l i : ℕ) (hl:l<tab.size) :
    cell (tab.push row) l i=cell tab l i := by
  unfold cell
  rw [Array.getElem?_push_lt hl,Array.getElem?_eq_getElem hl]

theorem cell_push_new (tab : Table) (row : Array Bool) (i : ℕ) :
    cell (tab.push row) tab.size i=row[i]?.getD false := by
  unfold cell
  rw [Array.getElem?_push_size]
  rfl

theorem nextRow_get (w : Array A) (tab : Table) (i l : ℕ) (hi:i+l+1≤w.size) :
    (nextRow w tab l)[i]?.getD false = evaluateCell w tab i l := by
  have hi' : i<w.size+1 := by omega
  rw [nextRow,Array.getElem?_ofFn]
  simp [hi',hi]

theorem evaluate_correct (w : Array A) (tab : Table) (i l : ℕ) (hi:i+l+1≤w.size)
    (hprev : ∀ n≤l, ∀ j, j+n≤w.size → (cell tab n j=true ↔ Win (slice w.toList j n))) :
    evaluateCell w tab i l=true ↔ Win (slice w.toList i (l+1)) := by
  have hi' : i+l+1≤w.toList.length := by simpa using hi
  rw [slice_recurrence _ _ _ hi',evaluateCell,List.any_eq_true]
  constructor
  · rintro ⟨k,hk,h⟩
    have hk':k<l := List.mem_range.mp hk
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    refine ⟨k,hk',?_,(hprev k (by omega) (i+1) (by omega)).mp h.1.2,?_⟩
    · simpa using h.1.1
    · rcases h.2 with h | h
      · exact .inl ((hprev (l-k-1) (by omega) (i+k+2) (by omega)).mp h)
      · exact .inr ((hprev (l-k) (by omega) (i+k+1) (by omega)).mp h)
  · rintro ⟨k,hk,he,ha,hb⟩
    refine ⟨k,List.mem_range.mpr hk,?_⟩
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨⟨by simpa using he,(hprev k (by omega) (i+1) (by omega)).mpr ha⟩,?_⟩
    rcases hb with h|h
    · exact .inl ((hprev (l-k-1) (by omega) (i+k+2) (by omega)).mpr h)
    · exact .inr ((hprev (l-k) (by omega) (i+k+1) (by omega)).mpr h)

theorem table_correct (w : Array A) (n : ℕ) :
    ∀ l≤n, ∀ i, i+l≤w.size →
      (cell (table w n) l i=true ↔ Win (slice w.toList i l)) := by
  induction n with
  | zero =>
    intro l hl i hi
    have e:l=0 := by omega
    subst l
    have hi' : i<w.size+1 := by omega
    simp [table,cell,Array.getElem?_replicate,hi',slice,Win.nil]
  | succ n ih =>
    intro l hl i hi
    by_cases h:l≤n
    · rw [table_succ,cell_push_old _ _ _ _ (by rw [table_size];omega)]
      exact ih l h i hi
    · have e:l=n+1 := by omega
      subst l
      rw [table_succ]
      have eq : n+1=(table w n).size := (table_size w n).symm
      rw [eq,cell_push_new]
      rw [nextRow_get _ _ _ _ (by omega)]
      simpa [table_size] using evaluate_correct w (table w n) i n (by omega) ih

/-- The executable array-table algorithm, with no decision oracle for Win. -/
def decideWinner (w : Array A) : Bool :=
  cell (table w w.size) w.size 0

theorem decideWinner_correct (w : Array A) :
    decideWinner w=true ↔ Win w.toList := by
  have h:=table_correct w w.size w.size (by omega) 0 (by omega)
  have he : slice w.toList 0 w.size=w.toList := by
    unfold slice
    rw [List.drop_zero, ← Array.length_toList]
    exact List.take_length
  simpa [decideWinner,he] using h


/-- A counted version of the actual short-circuit candidate loop. -/
def countedAny (p : ℕ → Bool) : List ℕ → Bool×ℕ
  | [] => (false,0)
  | k::ks => if p k then (true,1) else
      let r := countedAny p ks
      (r.1,r.2+1)

theorem countedAny_correct (p : ℕ→Bool) (ks : List ℕ) :
    (countedAny p ks).1 = ks.any p ∧ (countedAny p ks).2 ≤ ks.length := by
  induction ks with
  | nil => simp [countedAny]
  | cons k ks ih =>
    cases hp : p k <;> simp [countedAny,hp,ih.1,ih.2]

def candidate (w : Array A) (tab : Table) (i l k : ℕ) : Bool :=
    decide (w[i]? = w[i+1+k]?) && cell tab k (i+1) &&
      (cell tab (l-k-1) (i+k+2) || cell tab (l-k) (i+k+1))

def countedCell (w : Array A) (tab : Table) (i l : ℕ) : Bool×ℕ :=
    countedAny (candidate w tab i l) (List.range l)

theorem countedCell_correct (w : Array A) (tab : Table) (i l : ℕ) :
    (countedCell w tab i l).1=evaluateCell w tab i l ∧ (countedCell w tab i l).2≤l := by
  change (countedAny (candidate w tab i l) (List.range l)).1 =
    (List.range l).any (candidate w tab i l) ∧ (countedAny (candidate w tab i l) (List.range l)).2 ≤ l
  simpa only [List.length_range] using
    countedAny_correct (candidate w tab i l) (List.range l)

/-- The counted row produces identical values and an exact actual sum
of short-circuit candidate inspections, plus one entry per array slot. -/
def countedRow (w : Array A) (tab : Table) (l : ℕ) : Array Bool × ℕ :=
  let row := Array.ofFn fun i : Fin (w.size+1) =>
    if i.val+l+1≤w.size then countedCell w tab i.val l else (false,0)
  (row.map Prod.fst, (row.toList.map Prod.snd).sum + w.size+1)

theorem countedRow_correct (w : Array A) (tab : Table) (l : ℕ) :
    (countedRow w tab l).1=nextRow w tab l ∧
      (countedRow w tab l).2≤(w.size+1)*(l+1) := by
  let row := Array.ofFn fun i : Fin (w.size+1) =>
    if i.val+l+1≤w.size then countedCell w tab i.val l else (false,0)
  change row.map Prod.fst=nextRow w tab l ∧
      (row.toList.map Prod.snd).sum+w.size+1≤(w.size+1)*(l+1)
  constructor
  · apply Array.ext
    · simp [row,nextRow]
    · intro i hi hj
      simp only [Array.getElem_map,row,nextRow,Array.getElem_ofFn]
      split <;> simp_all [countedCell_correct]
  · have hbound : ∀ v∈row.toList.map Prod.snd, v≤l := by
      intro v hv
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
      have hxa : x∈row := by simpa using hx
      obtain ⟨i,hi,he⟩:=Array.mem_iff_getElem.mp hxa
      rw [←he]
      simp only [row,Array.getElem_ofFn]
      split
      · exact (countedCell_correct w tab i l).2
      · simp
    have hb := List.sum_le_length_nsmul _ l hbound
    have hlen : (row.toList.map Prod.snd).length = w.size+1 := by simp [row]
    rw [hlen] at hb
    change (row.toList.map Prod.snd).sum ≤ (w.size+1)*l at hb
    rw [Nat.mul_succ]
    omega

/-- Exact table result and counted array-entry writes/candidate checks. -/
def countedTable (w : Array A) (n : ℕ) : Table×ℕ :=
  Nat.rec (#[Array.replicate (w.size+1) true], w.size+1)
    (fun i prev =>
      let next:=countedRow w prev.1 i
      (prev.1.push next.1,prev.2+next.2)) n

theorem countedTable_correct (w : Array A) (n : ℕ) :
    (countedTable w n).1=table w n ∧
      (countedTable w n).2≤(w.size+1)*(n+1)^2 := by
  induction n with
  | zero => simp [countedTable,table]
  | succ n ih =>
    have hrow:=countedRow_correct w (countedTable w n).1 n
    constructor
    · change (countedTable w n).1.push (countedRow w (countedTable w n).1 n).1 =
          (table w n).push (nextRow w (table w n) n)
      rw [hrow.1,ih.1]
    · change (countedTable w n).2+(countedRow w (countedTable w n).1 n).2
        ≤ (w.size+1)*(n+1+1)^2
      calc
        _ ≤ (w.size+1)*(n+1)^2+(w.size+1)*(n+1) := Nat.add_le_add ih.2 hrow.2
        _ ≤ (w.size+1)*(n+1+1)^2 := by
          rw [←Nat.mul_add]
          exact Nat.mul_le_mul_left _ (by nlinarith)

theorem table_row_size (w : Array A) (n : ℕ) :
    ∀ r∈table w n,r.size=w.size+1 := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    intro r hr
    rw [table_succ,Array.mem_push] at hr
    rcases hr with h|rfl
    · exact ih r h
    · simp [nextRow]

/-- At most (N+1)^3 candidate checks and array-entry writes, and exactly
(N+1)^2 Boolean table cells. The candidate has a fixed number of indexed
array reads and Boolean operations. These are the paper's direct cubic
time, quadratic storage resources in the charged word-array model. -/
theorem direct_resource_bound (w : Array A) :
    (countedTable w w.size).1=table w w.size ∧
    (countedTable w w.size).2≤(w.size+1)^3 ∧
    (table w w.size).size=w.size+1 ∧
    ∀ r∈table w w.size,r.size=w.size+1 := by
  have h:=countedTable_correct w w.size
  refine ⟨h.1,?_,table_size w w.size,table_row_size w w.size⟩
  simpa [pow_succ,Nat.mul_comm] using h.2

#print axioms decideWinner_correct
#print axioms direct_resource_bound
end ClickomaniaInterval

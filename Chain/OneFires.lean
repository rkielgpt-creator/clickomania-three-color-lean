module

public import Chain.Pullback


@[expose] public section

/-!
# Chain bound, part 4: one gadget fires in a full group (Lemma 4, abstract form)

19 December 2026. Mathlib-free.

`P` marks the positions of the position letters that are not inside a closed
interval of their gadget: the letters E₁ of the gadgets in state Take, and the
final letter `f` of the group. Hypotheses:

* `part`  : a block that contains a marked position contains only marked positions
            (the colour e_i is private to the group, the other letters e_i are
            inside closed intervals);
* `gap`   : between two marked positions other than `f`, with no marked position
            between them, the open interval is not closed (it contains a whole
            rule word next to closed intervals; see `adjacent_letters`, `closed_rest`).

Conclusion: exactly one marked position `a ≠ f` exists, and `a`, `f` are in one block.
-/
namespace SameGame.Chain

variable {α : Type}

theorem one_fires {w : List α} {R : Nat → Nat → Prop} (g : Cover w R)
    (P : Nat → Prop) (f : Nat) (hf : P f) (flt : f < w.length)
    (top : ∀ x, P x → x ≤ f)
    (part : ∀ x y, P x → R x y → P y)
    (gap : ∀ a b, P a → P b → a < b → b ≠ f → (∀ z, a < z → z < b → ¬ P z) →
      ¬ ClosedIn R (a+1) b) :
    ∃ a, P a ∧ a ≠ f ∧ R a f ∧ ∀ b, P b → b = a ∨ b = f := by
  -- no block joins two marked positions x < y when a marked c ≠ f lies after x
  have key : ∀ d x y c, P x → P y → x < y → R x y → P c → c ≠ f → x < c →
      y - x ≤ d → False := by
    intro d
    induction d with
    | zero => intro x y c _ _ h _ _ _ _ h2; omega
    | succ d ih =>
      intro x y c px py hxy hR pc cf xc hd
      have yf := top y py
      by_cases hz : ∃ z, x < z ∧ z < y ∧ P z
      · obtain ⟨z, z1, z2, pz⟩ := hz
        have zf : z ≠ f := by omega
        obtain ⟨z', hzz⟩ := g.total z (by omega)
        have pz' := part z z' pz hzz
        have nz := (g.bounds hzz).2.2
        by_cases c1 : z' < x
        · exact g.nc (g.symm hzz) hR c1 z1 z2
        by_cases c2 : y < z'
        · exact g.nc hR hzz z1 z2 c2
        by_cases c3 : z' = x
        · subst c3
          exact ih z' z z px pz z1 (g.symm hzz) pz zf z1 (by omega)
        by_cases c4 : z' = y
        · subst c4
          have hxz : R x z := g.block hR (g.symm hzz) (by omega)
          exact ih x z z px pz z1 hxz pz zf z1 (by omega)
        by_cases c5 : z < z'
        · exact ih z z' z' pz pz' c5 hzz pz' (by omega) c5 (by omega)
        · exact ih z' z z pz' pz (by omega) (g.symm hzz) pz zf (by omega) (by omega)
      · have none : ∀ z, x < z → z < y → ¬ P z := fun z a b pz => hz ⟨z, a, b, pz⟩
        have cy : y ≤ c := by
          apply Classical.byContradiction
          intro h
          exact none c xc (by omega) pc
        have cf' := top c pc
        have ynf : y ≠ f := by omega
        apply gap x y px py hxy ynf none
        intro u v huv hu1 hu2
        by_cases c1 : v < x
        · exact (g.nc (g.symm huv) hR c1 (by omega) hu2).elim
        by_cases c2 : y < v
        · exact (g.nc hR huv (by omega) hu2 c2).elim
        by_cases c3 : v = x
        · subst c3
          exact (none u (by omega) hu2 (part v u px (g.symm huv))).elim
        by_cases c4 : v = y
        · subst c4
          exact (none u (by omega) hu2 (part v u py (g.symm huv))).elim
        · omega
  -- at most one marked position other than f
  have uniq : ∀ a b, P a → P b → a ≠ f → b ≠ f → a < b → False := by
    intro a b pa pb af bf hab
    have af' := top a pa
    obtain ⟨y, hy⟩ := g.total a (by omega)
    have py := part a y pa hy
    have ne := (g.bounds hy).2.2
    by_cases c : a < y
    · exact key (y - a) a y b pa py c hy pb bf hab (Nat.le_refl _)
    · exact key (a - y) y a a py pa (by omega) (g.symm hy) pa af (by omega) (Nat.le_refl _)
  obtain ⟨a, ha⟩ := g.total f flt
  have pa := part f a hf ha
  have ne := (g.bounds ha).2.2
  refine ⟨a, pa, fun e => ne e.symm, g.symm ha, ?_⟩
  intro b pb
  by_cases e1 : b = f
  · exact .inr e1
  by_cases e2 : b = a
  · exact .inl e2
  · exfalso
    have af : a ≠ f := fun e => ne e.symm
    rcases Nat.lt_or_gt_of_ne e2 with h | h
    · exact uniq b a pb pa e1 af h
    · exact uniq a b pa pb af e1 h

end SameGame.Chain

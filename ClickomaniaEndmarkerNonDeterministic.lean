module
public import ClickomaniaEndmarker
public import ClickomaniaNonDeterministic
@[expose] public section

namespace ClickomaniaPDA
open Endmarker

/-- Even a deterministic pushdown recognizer with an explicit right
endmarker cannot decide the winner language on any alphabet of size
at least two. The endmarker is eliminated by actual finite stack summaries. -/
theorem fin_winners_not_endmarker_dpda [Fintype Q] [Fintype S] {c : ℕ} (hc : 2≤c)
    (M : Machine (Option (Fin c)) Q S) (q : Q) (s : List S) (F : Finset Q)
    (det : Deterministic M) :
    ¬(∀ w : List (Fin c),
      (∃ p t n,p∈F ∧ Run M q s (w.map some++[none]) p t n) ↔ SameGame.Win w) := by
  intro spec
  apply ClickomaniaBinaryGenerator.fin_winners_not_dpda hc (machine M F) (q,summary M F s) (annotate M F s)
    (finals F) (machine_deterministic det)
  intro w
  rw [← accepts_marker_iff M F q s w]
  exact spec w

#print axioms fin_winners_not_endmarker_dpda
end ClickomaniaPDA

module

public import Chain.Three
public import ClickomaniaQuantitative
public import ClickomaniaNonDeterministic
public import ClickomaniaBinaryNames
public import ClickomaniaStreaming
public import ClickomaniaSharpChain
public import ClickomaniaTwoMarkers
public import ClickomaniaEndmarkerNonDeterministic
public import ClickomaniaLR
public import LRBridge
public import ClickomaniaTheorem2Complete
public import ClickomaniaBinaryColorDecider

@[expose] public section

namespace ClickomaniaPalomar
open SameGame SameGame.Chain Clickomania
variable {T N : Type}

theorem three_colour_const [DecidableEq N] {G : Grammar T N}
    (hNF : G.NormalForm) (L : Nat)
    (hL : ∀ a i, (group G i a).length ≤ L) (x : List T) :
    Win (ternary G x (4 * L + 6)) ↔ Accepts G x := by
  exact SameGame.Chain.three_colour_const hNF L hL x

theorem chain_bound {G : Grammar T N} (hNF : G.NormalForm) (L : Nat)
    (hL : ∀ a i, (group G i a).length ≤ L) :
    ChainBound G (4 * L + 6) := by
  exact SameGame.Chain.chain_bound hNF L hL

theorem many_colour [DecidableEq N] {G : Grammar T N} (hNF : G.NormalForm) (x : List T) :
    Win (word G x) ↔ Accepts G x := by
  exact Clickomania.many_colour hNF x

theorem length_ternary [DecidableEq N] (G : Grammar T N) (x : List T) (K : ℕ) :
    (ternary G x K).length = (word G x).length * SameGame.Code.ell ((word G x).length + 1) K := by
  exact Clickomania.length_ternary G x K

theorem ternary_any {a : ℕ} (w : List (Fin a)) :
    Win (w.flatMap (SameGame.Code.word (w.length / 2))) ↔ Win w := by
  exact Clickomania.ternary_any w

theorem double_greibach_nonempty [Fintype T] (g : ContextFreeGrammar T) :
    ∃ h : ContextFreeGrammar T,
      ClickomaniaNormalConversion.DoubleGreibach h ∧ ∀ w,
        w∈h.language ↔ w≠[] ∧ w∈g.language := by
  exact ClickomaniaBinaryNormalization.doubleGreibach_exists_nonempty g

theorem complete_grammar_reduction [Fintype T] (g : ContextFreeGrammar T) :
    ∃ (N : Type) (G : Grammar T N) (dec : DecidableEq N) (L : ℕ),
      G.NormalForm ∧ (∀ a i,(group G i a).length≤L) ∧
      (∀ w, Clickomania.Accepts G w ↔ w≠[] ∧ w∈g.language) ∧
      ∀ w : List T, w≠[] →
        ((Win (@Clickomania.ternary T N dec G w (4*L+6)) ↔ w∈g.language) ∧
        (@Clickomania.ternary T N dec G w (4*L+6)).length ≤
          ClickomaniaQuantitative.lengthConstant L (4*L+6)*(w.length+1)*(Nat.clog 2 (w.length+2)+1)) := by
  exact ClickomaniaQuantitative.complete_grammar_reduction g

theorem cfg_pumping (g : ContextFreeGrammar T) :
    ∃ p : ℕ, 0<p ∧ ∀ w∈g.language, p≤w.length →
      ∃ u v x y z : List T, w=u++v++x++y++z ∧
        0<v.length+y.length ∧ v.length+x.length+y.length≤p ∧
        ∀ i : ℕ,u++ClickomaniaPumping.pumpWord v x y i++z∈g.language := by
  exact ClickomaniaPumping.cfg_pumping g

theorem D_not_contextFree : ¬ClickomaniaPumping.DLanguage.IsContextFree := by
  exact ClickomaniaPumping.D_not_contextFree

/-- The actual winner language on every finite alphabet is context-free. -/
theorem finite_winner_grammar (c : ℕ) :
    ∃ g : ContextFreeGrammar (Fin c), ∀ w, w∈g.language ↔ Win w := by
  exact ⟨SameGame.Grammar.cfg _,SameGame.Grammar.mem_iff_win⟩

/-- Every finite alphabet with at least two colors has no deterministic
final-state pushdown recognizer without a right endmarker. -/
theorem fin_winners_not_dpda {Q S : Type} [Fintype Q] [Fintype S]
    {c : ℕ} (hc : 2≤c) (M : ClickomaniaPDA.Machine (Fin c) Q S)
    (q : Q) (s : List S) (F : Finset Q) (det : ClickomaniaPDA.Deterministic M) :
    ¬(∀ w, (∃ p t n,p∈F ∧ ClickomaniaPDA.Run M q s w p t n) ↔ Win w) := by
  exact ClickomaniaBinaryGenerator.fin_winners_not_dpda hc M q s F det

/-- A single context-free target for arbitrary binary-name rows and the
literal doubled bit-and-delimiter length. -/
theorem binary_name_target :
    ∃ g : ContextFreeGrammar ClickomaniaBinaryNames.Tok, ∀ w : List (List Bool),
      (ClickomaniaBinaryNames.expand w∈g.language ↔ Win w) ∧
      (ClickomaniaBinaryNames.expand w).length=2*ClickomaniaBinaryNames.nameInputLength w := by
  exact ClickomaniaBinaryNames.binary_name_target

/-- A literal table-based alternative label assignment provides the
arbitrary-grammar recognition map and a count of word-level emission work. -/
theorem streaming_plan_reduction [Fintype T] (g : ContextFreeGrammar T) :
    ∃ (N : Type) (G : Grammar T N) (dec : DecidableEq N) (L : ℕ),
      G.NormalForm ∧ (∀ a i,(group G i a).length≤L) ∧
      ∀ w : List T, w≠[] →
        ((Win (@ClickomaniaStreaming.emitPlan T N _ dec G (4*L+6) w) ↔ w∈g.language) ∧
        @ClickomaniaStreaming.planWork T N _ dec G (4*L+6) w ≤
          4*(@ClickomaniaStreaming.emitPlan T N _ dec G (4*L+6) w).length ∧
        (@ClickomaniaStreaming.emitPlan T N _ dec G (4*L+6) w).length≤
          ((L+2)*(2*(9*(4*L+6)+13)*(28+4*Nat.clog 2 ((ClickomaniaStreaming.keys G).length+2))+1))*
            (w.length+1)*(Nat.clog 2 (w.length+2)+1)) := by
  exact ClickomaniaStreaming.every_CFG_streaming g

/-- Thirteen live count and label registers suffice in the specified
arithmetic emitter, each of logarithmic bit length. -/
theorem streaming_registers [Fintype T] [DecidableEq N] (G : Grammar T N)
    (K L n i j r : ℕ) (e : ClickomaniaStreaming.Entry)
    (hi : i≤n) (hj : j≤L)
    (hr : r≤Code.ell (ClickomaniaStreaming.alphabet G n) K)
    (he : e.key≤(ClickomaniaStreaming.keys G).length) :
    (ClickomaniaStreaming.registers G K n i j r e).length=13 ∧
    ∀ z∈ClickomaniaStreaming.registers G K n i j r e,
      Nat.clog 2 (z+1)≤Nat.clog 2 (n+2)+Nat.clog 2 (ClickomaniaStreaming.liveConstant G K L+1) := by
  exact ⟨ClickomaniaStreaming.register_count G K n i j r e,
    ClickomaniaStreaming.register_bits_bound G K L n i j r e hi hj hr he⟩

end ClickomaniaPalomar

#print axioms ClickomaniaPalomar.three_colour_const
#print axioms ClickomaniaPalomar.chain_bound
#print axioms ClickomaniaPalomar.many_colour
#print axioms ClickomaniaPalomar.length_ternary
#print axioms ClickomaniaPalomar.ternary_any

#print axioms ClickomaniaPalomar.double_greibach_nonempty
#print axioms ClickomaniaPalomar.complete_grammar_reduction
#print axioms ClickomaniaPalomar.cfg_pumping
#print axioms ClickomaniaPalomar.D_not_contextFree

#print axioms ClickomaniaPalomar.finite_winner_grammar
#print axioms ClickomaniaPalomar.fin_winners_not_dpda

#print axioms ClickomaniaPalomar.binary_name_target

#print axioms ClickomaniaPalomar.streaming_plan_reduction
#print axioms ClickomaniaPalomar.streaming_registers

#print axioms Clickomania.switch_win
#print axioms Clickomania.many_colourP
#print axioms SameGame.Chain.chain_bound_sharp
#print axioms ClickomaniaInterval.slice_recurrence
#print axioms ClickomaniaInterval.decideWinner_correct
#print axioms ClickomaniaInterval.direct_resource_bound
#print axioms ClickomaniaPDA.fin_winners_not_endmarker_dpda
#print axioms ClickomaniaPDA.LR.no_lr_table
#print axioms ClickomaniaWordRAM.LogRealizer.space_bits
#print axioms ClickomaniaWordRAM.binary_expansion_length_valid
#print axioms ClickomaniaWordRAM.theorem1_actual
#print axioms ClickomaniaWordRAM.theorem2
#print axioms ClickomaniaBinaryRuns.odd_criterion
#print axioms ClickomaniaBinaryRuns.even_criterion
#print axioms ClickomaniaBinaryRuns.binaryColor_live_word_bits
#print axioms ClickomaniaBinaryRuns.binary_color_logspace

#print axioms ClickomaniaPDA.GrammarLR.no_lr_grammar

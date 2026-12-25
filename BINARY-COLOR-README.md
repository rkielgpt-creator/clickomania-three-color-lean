# Section 8 archival binary-color decision proof

This continuation verifies the earlier classical two-color result of T. C. Biedl, E. D. Demaine, M. L. Demaine, R. Fleischer, L. Jacobsen and J. I. Munro, "The Complexity of Clickomania", in *More Games of No Chance*, MSRI Publications 42 (2002), pp. 389–404, Theorems 10 and 12, doi:10.1017/9781316135167.029. Author copy: https://martindemaine.org/papers/ClickomaniaGameTheory2000/ ; arXiv:cs/0107031. It is a verification of the cited result and the paper's logarithmic-space corollary, not a new Clickomania research claim.

## The criterion

`ClickomaniaBinaryColorCriterion.lean` proves that every winning run-flag word satisfies both singleton-factor bounds. It proves necessity by lifting an arbitrary consecutive zero factor through the Boolean collapse, including endpoint deletion and either neighboring merged run. For an odd length it obtains a long-run witness on each side of the median (or the median itself), and verifies the recursive median strategy. For an even nonempty length it lifts a split of the contracted word by placing the entire original three-flag block on the side containing the merged true flag; the converse uses the already verified literal concatenation law and decoding correspondence.

The principal declarations are `ClickomaniaBinaryRuns.odd_criterion` and `ClickomaniaBinaryRuns.even_criterion`. The odd statement covers every positive odd run count, including the single-run case. Empty words are handled separately.

## Literal input and actual resources

`ClickomaniaBinaryColorDecider.lean` uses the original two-color letter list as read-only input. Its tail-recursive pointer scanner advances over a monochromatic run, retaining only the start/end counters and color bit. A run query retains a count and the requested nonsingleton flag; it is proved equivalent to the corresponding flag of the unique literal run encoding. No run-length or flag array is stored. The decision procedure enumerates witness pairs for an odd segment, and odd split positions for an even run count, recomputing queried flags by a fresh forward pass. The charged operation bound is deliberately conservative, at most 320(N+2)^4 for an input of N literal letters. This uses a polynomial-time, constant-word algorithm rather than claiming the cited sharper linear-time implementation.

A fixed 32-word bank is explicitly enumerated. The next-query invariant, scan pointer bounds, outer loop bounds, register-bank theorem and live-word bit theorem show that the bank is bounded throughout the procedure. The total working-bit bound is 32(clog₂(N+2)+3). The output is one decision bit. The resource counts are for the explicit counted arithmetic word-machine procedure, not for the host Lean evaluator's list-trace representation. The binary-color procedure is a separate executable finite-control procedure using the same word-array charges/result structure as the resource formalization; it does not alter the previously frozen Program syntax or its Theorem 2 proof.

Principal declarations: `ClickomaniaBinaryRuns.decideBinary_correct`, `ClickomaniaBinaryRuns.pointerQuery_correct`, `ClickomaniaBinaryRuns.binaryColorWork_bound`, `ClickomaniaBinaryRuns.binaryColor_registers_bound`, `ClickomaniaBinaryRuns.binaryColor_live_word_bits`, and `ClickomaniaBinaryRuns.binary_color_logspace`.

### Dependency order

After building the previously archived resource modules and original ClickomaniaBinaryRuns, build ClickomaniaBinaryColorCriterion, then ClickomaniaBinaryColorDecider. No new external dependencies are required.

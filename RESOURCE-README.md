# Clickomania resource and LOGCFL continuation

This is an archival formalization of the published paper, not new Clickomania research. It uses the restored Lean 4.36.0-rc2 toolchain and existing Mathlib revision 69552756cd8a2d2d48763cf7279fd814d6a1224d. The fixed grammar tables are compile-time constants. The reduction uses the previously verified bank-and-stride injective color labels, not an input-dependent dictionary. These labels implement the same many-color construction and ternary-palindrome substitution; there is no claim of byte-for-byte equality with a first-occurrence label numbering.

## Executable procedures and charges

* `ClickomaniaWordRAM`, `ClickomaniaMachineBounds`: a finite expression syntax and structured write-only streaming syntax, not arbitrary input-to-output functions. Addition, subtraction, multiplication, integer quotient/remainder, elementary comparisons, direct bit tests, finite constant table access, and read-only indexed input are charged. Width computation is charged by its binary-digit loop, and `widthLoop_eq` verifies the actual repeated-division loop. The polynomial magnitude bounds include subexpressions; fixed program constants and finite-control indices are absorbed once in the word-size constant. A `Stream` has fixed lexical nesting and fixed expression scratch depth. Its output lists denote the emitted trace, not work storage.
* `ClickomaniaActualEmitter`, `ClickomaniaCompiler`, `ClickomaniaCompilerCost`: actual constant-size word-arithmetic evaluation of each palindrome letter and literal fixed-table program compilation. The code width, period and half-length are computed once. The compiler emits precisely the existing verified `emitPlan` (encoded by color values). Its operation count is bounded by a fixed constant times the emitted length, without assuming that bound as a machine primitive.
* `ClickomaniaRawBinary`: pointer-only scans of the original input array. A name is traversed backward and then forward by indexed reads, with hash and dollar emission. There is no stored name dictionary, copied suffix or full intermediate string. The list maps/concatenations are the emitted trace. The exact pointer procedure agrees with the span expansion; the charge pays each bounded scan/read/counter/control/output operation. A malformed input emits a final hash and stops; all nonempty accepted target words end in dollar. Empty input is accepted as the empty row.
* `ClickomaniaRAM`, `ClickomaniaComplexityModel`: finite imperative register/RAM instruction interpreter, fixed structured streaming procedures, the literal pointer scanner, and the already independently verified direct interval-table procedure. Polynomial fuel for general RAM programs is an explicit bound, not a claim of successful termination; every realization separately proves its successful halt and exact output. The buffered and replay compositions are executable procedural control: buffer charges construction and storage of the first output; replay counts the first output length and regenerates it into the count/select sink for each requested input position of the second program. The sink keeps only the counter and selected symbol, and `replay_read` verifies indexed-read equivalence. The bound allows replay for every charged operation of the second program, not merely its actual reads. The semantics uses output lists as mathematical traces, with the stated streaming interpretation. The proof verifies polynomial time/magnitude, fixed work-register count for logspace realizations, and the explicit logarithmic working-bit bound.

The finite natural-word arithmetic model is the deterministic word RAM with a fixed instruction set and logarithmic word length. The resource counts are its charged word operations, not the host Lean evaluator's wall-clock execution time or allocations. The `intervalWinner` macro is the direct, mutable rectangular-array algorithm already verified in `ClickomaniaTableDP`: candidate checks use a fixed number of array reads, arithmetic and Boolean operations, with row writes and loop/control charges. Its semantic table is the same counted table; no second recomputation is required to account for the work.

## Conventional model correspondence

The Lean statements explicitly define LOGCFL using the proved deterministic log-space transducer model, and verify the reduction composition and language membership/hardness. This model has the conventional log-space reduction power by standard simulation: a bounded number of polynomially bounded natural words fits in O(log n) bits; each permitted arithmetic operation can be simulated by elementary binary arithmetic in that same bit-space bound. Read-only random access is simulated by scanning input with an O(log n)-bit index. Finite procedural nesting, including replay service, adds only a fixed number of such word banks. Conversely, a deterministic logarithmic-space Turing transducer's work tape can be packed in a fixed number of O(log n)-bit words; finite control, head positions and input positions are additional fixed words. Digit access/update is implemented by integer arithmetic and bounded loops. A total deterministic log-space write-only transducer has polynomially many configurations ignoring the output history, hence polynomial running time before halting, so fixed polynomial fuel suffices for the simulation. No unverified external theorem is used as a Lean axiom. This conventional machine-model correspondence is a mathematical explanation rather than a separate formal Turing-machine compiler. The word-RAM time-exponent statements use the exact same explicitly defined arithmetic RAM throughout.

## Exact theorem map

* `ClickomaniaWordRAM.theorem1_actual`: for every fixed finite-alphabet CFG, an actual log-space streaming reduction, accepting exactly the original language, with quasi-linear length and time linear in output length plus a constant.
* `ClickomaniaWordRAM.fixed_LOGCFL_complete`: fixed alphabet of size at least three.
* `ClickomaniaWordRAM.binary_LOGCFL_complete`: unbounded binary color names, including rejection of malformed raw bit-plus-delimiter input.
* `ClickomaniaWordRAM.binary_expansion_length_valid`: exact 2m expansion on valid encodings.
* `ClickomaniaWordRAM.fixed_timeExponent` and `ClickomaniaWordRAM.binary_timeExponent`: the same infimum as fixed context-free language recognition, using the verified logarithmic-loss transfer and linear preprocessing transfer.
* `ClickomaniaWordRAM.gamma_interval`: the admissible set is nonempty, with 1 <= gamma <= 3 from the already verified direct cubic table algorithm. No claim of the sharper matrix multiplication upper bound is made by this continuation.
* `ClickomaniaWordRAM.theorem2`: combined published Theorem 2.
* `ClickomaniaWordRAM.LogRealizer.space_bits`: explicit logarithmic working-bit bound.

## Local build

The source dependency order is:

1. ClickomaniaWordRAM
2. ClickomaniaMachineBounds
3. ClickomaniaActualEmitter
4. ClickomaniaCompiler
5. ClickomaniaCompilerCost
6. ClickomaniaRawBinary
7. ClickomaniaRAM (imports the parent's existing ClickomaniaTableDP)
8. ClickomaniaComplexityModel
9. ClickomaniaTheorem2Complete

The final target assembles the public-section bodies of the five earlier modular drafts (ClickomaniaLOGCFL, ClickomaniaTimeExponent, ClickomaniaBinaryComplexity, ClickomaniaComplexityFinite, ClickomaniaActualReductionFinal) in that order, retaining the exact theorem and definition names. They are not additional build targets. The assembly avoids repeated large cold imports in the shared environment. The assembly script and modular draft sources may be preserved privately for provenance, but only the assembled target is part of the final build.

All build and audit work is isolated from the source archive. There are no new external dependencies. The original paper's other sections and historical source records remain distinct.

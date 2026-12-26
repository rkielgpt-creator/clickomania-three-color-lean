# One-row Clickomania with three colors is as hard as context-free recognition

Lean formalization of Ryan Kielhorn's [19 December 2026 manuscript](https://doi.org/10.5281/zenodo.25407247), version 1. A legal move deletes an entire maximal constant run of length at least two. A word wins if a sequence of such moves empties it, including the empty word.

The package proves the grammar reduction and its resource bounds using actual finite-alphabet grammars, literal game semantics and an explicit deterministic word-register machine. For each fixed alphabet of at least three colors, it proves LOGCFL-completeness under the defined deterministic logarithmic-space reductions and equality of the recognition-time exponent with the corresponding infimum for all finite-alphabet context-free languages. It also proves that classification for delimiter-separated nonempty binary color names, with malformed raw strings rejected. The binary-name representation must not be confused with a game having only two colors.

The 31 independently stated comparison targets in `comparator.json` cover the main classification, grammar normalization, the original and two-marker constructions, both chain bounds, exact interval-table decision and resource bounds, pushdown, operational LR table and conventional finite LR(k) grammar nonrecognition, and binary-color recognition. See [PAPER-FIDELITY.md](PAPER-FIDELITY.md) for the precise crosswalk and qualifications. The cited classical optimized linear-time binary-color algorithm is not separately formalized. The conventional rightmost-handle LR(k) grammar exclusion is proved directly via an explicitly constructed deterministic pushdown automaton with bounded prefetch, verified reductions, and finite stack viability summaries. The previous 30-target version remains a valid, narrower comparison scope. The complexity theorems use the explicit deterministic word-RAM model in the source; its connection to conventional Turing-machine logspace is mathematical context, not an additional Lean axiom.

## Reproduction

```sh
lake exe cache get
lake build ClickomaniaSolution ClickomaniaChallenge
bash reproduce-exports.sh
```

The toolchain and Mathlib revision are pinned. The official full mechanical preflight workflow is configured at `.github/workflows/palomar-preflight.yml`; it verifies the exact final commit and Comparator configuration. `ClickomaniaChallenge.lean` states the comparison targets independently, importing only canonical Mathlib. The placeholders in that module are not part of the Solution. The original public supplement is the provenance of the migrated proofs; see [SOURCE-PROVENANCE.csv](SOURCE-PROVENANCE.csv). Its ZIP MD5 is `a65a8fb21bf123edf5a593c2fea90e43` and SHA-256 is `144e9dbd187712db533291d96f3f129278e867e6e37ddf19d51e52921b21002b`. Additional proofs close the paper's remaining formalization obligations. No unpublished collaborative research is part of this packet.

## Attribution and generative AI disclosure

The original manuscript credits Claude Fable 5.2 with the construction, proofs, original Lean formalization, computational checks and initial manuscript under Ryan Kielhorn's direction. ChatGPT revised the exposition and proofs, prepared figures and typesetting, and wrote additional example checks. ChatGPT Dot prepared the present Lean migration, extended the formalization and wrote the independent comparison statements. The original paper acknowledges Biedl et al., Holden, and the published Same Game companion. See the original manuscript and `formalization.yaml` for references and scope. Licensed CC BY 4.0; see [LICENSE](LICENSE).

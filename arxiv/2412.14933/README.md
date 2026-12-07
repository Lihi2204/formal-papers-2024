# Cirbo: A New Tool for Boolean Circuit Analysis and Synthesis (`arXiv:2412.14933`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, basis size-equivalence theorems,
SAT/miter/factorization reductions, circuit minimization transformations, symmetric-function
factorization, linear-size `SUM_n` circuits, and quadratic-size binary division and remainder
circuits (`DIV_n`, `MOD_n`) from *Cirbo: A New Tool for Boolean Circuit Analysis and Synthesis*
(`arXiv:2412.14933`).

**Scope:** All mathematical definitions, claims, circuit constructions, basis equivalences,
reductions, and asymptotic/concrete size bounds in the compiled source (`main.tex`) are proved
unconditionally under standard Lean axioms, including sharp repairs (with compiling counterexample
witnesses) for two minor formula slips noted in [Formalization Notes](#formalization-notes). The
paper's empirical IWLS 2024 programming competition benchmarks, Python implementation listings, and
SAT-solver runtime/database experiments are empirical software evaluations outside deductive proof
scope.

## Source & Attribution

- **Title**: *Cirbo: A New Tool for Boolean Circuit Analysis and Synthesis*
- **Author(s)**: Daniil Averkov, Tatiana Belova, Gregory Emdin, Mikhail Goncharov, Viktoriia Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov, Daniil Levtsov, Georgie Levtsov, Vsevolod Vaskin, Aleksey Vorobiev
- **Copyright**: Copyright © 2024 Daniil Averkov, Tatiana Belova, Gregory Emdin, Mikhail Goncharov, Viktoriia Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov, Daniil Levtsov, Georgie Levtsov, Vsevolod Vaskin, Aleksey Vorobiev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14933 (`arXiv:2412.14933v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

This formalization builds directly on canonical `Cslib` and `CslibFrontier` carriers without
duplicating their core circuit or bitstring definitions:

- `Cslib.Circuits.Signature`, `Cslib.Circuits.Interpretation`, `Cslib.Circuits.Line`,
  `Cslib.Circuits.Program`, `Cslib.Circuits.Circuit` (straight-line circuits, gate cost,
  composition, parallel append, input/output wiring, and simulation)
- `Cslib.BitString`, `Cslib.BitString.equivFin`, `Cslib.BitString.weight`, `Cslib.strictMajority`,
  `Cslib.majority`
- `Cslib.Circuits.Boolean.tseitinSatCNF` and
  `Cslib.Circuits.Boolean.satisfiable_tseitinSatCNF_circuit_iff` (Tseitin CNF encoding and
  equisatisfiability)

## Module Overview

All declarations live in `namespace Papers.arxiv_2412_14933` across the seven modules below:

- **`Papers/arxiv_2412_14933/Defs.lean`** (`main.tex:252-431`): Little-endian binary encoding
  `natOfBits` / `binOfNat`, partially defined Boolean functions (`PartialBooleanFunction`,
  `AgreesWithPartial`), multi-output symmetry (`IsSymmetricMulti`), benchmark functions
  (`majFun`, `sumFun`, `sortFun`, `multFun`, `sqrFun`, `sqrtFun`, `divFun`, `modFun`), the four
  bases (`fullBinSignature`, `xaigSignature`, `nonXorBinSignature`, `aigSignature`), binary-gate
  cost and minimum complexity (`binarySize`, `binaryComplexityOn`, `binaryComplexity`), and
  signed-edge AIG graphs (`AIGEdge`, `AIGNode`, `AIGProgram`, `AIGGraph`).
- **`Papers/arxiv_2412_14933/Bases.lean`** (`main.tex:292-431`): Basis completeness (`IsComplete`),
  classification of all 16 binary Boolean operations, exact basis size-equivalence theorems
  (`fullBinComplexity_eq_xaigComplexity`, `nonXorBinComplexity_eq_aigComplexity`), bidirectional
  signed-edge AIG graph correspondence (`aigComplexity_le_iff_exists_aigGraph`), Figure 1 size-5
  XAIG Full Adder (`fullAdderXAIG`) and size-2 Half Adder (`halfAdderXAIG`), and Figure 2 size-7
  AIG / `B₂ \ {⊕, ≡}` Full Adder (`fullAdderNonXor`, `fullAdderAIGGraph`, `fullAdderAIG`) and
  size-3 Half Adder (`halfAdderAIG`).
- **`Papers/arxiv_2412_14933/Analysis.lean`** (`main.tex:447-572, 679-731`): Computable `Decidable`
  instances for `Monotone` and `IsSymmetricMulti`, permutation characterization
  `isSymmetricMulti_iff_perm`, Tseitin CNF equisatisfiability for XAIG and AIG
  (`isCircuitSat_xaig_iff_tseitinSatCNF`, `isCircuitSat_aig_iff_tseitinSatCNF`), miter equivalence
  reduction (`isCircuitSat_miterCircuitXAIG_iff`) and Figure 3 size-15 unsatisfiable miter
  (`fullAdderMiter_unsat`), integer-factorization SAT reduction
  (`isCircuitSat_factorizationCircuitXAIG_iff_exists_mul`,
  `isCircuitSat_factorizationCircuitXAIG_iff_not_prime`, `factorizationCircuitXAIG_factors`),
  database function count (`database_function_count`, `2,797,112` functions), and NPNO equivalence
  invariance across all four bases (`xaigComplexity_eq_of_npnoEquiv`,
  `aigComplexity_eq_of_npnoEquiv`, `fullBinComplexity_eq_of_npnoEquiv`,
  `nonXorBinComplexity_eq_of_npnoEquiv`).
- **`Papers/arxiv_2412_14933/Minimization.lean`** (`main.tex:573-677`): Hybrid partial-function
  synthesis soundness (`hybrid_partial_synthesis_sound`), low-effort dangling-gate and
  duplicate-gate cleanup (`cleanupDangling`, `cleanupDuplicates`) with `MAJ₇` MSB identity and
  exact 20 → 18 gate reduction (`maj7_cleanup_removes_two_gates`), high-effort subcircuit
  replacement soundness (`subcircuit_replace_sound`), size-12 block and minimized size-11 `SUM₅`
  XAIG circuits (`sum5BlockXAIG`, `sum5MinXAIG`, `xaigComplexity_sumFun_five_le`), and the `MAJ₆`
  note theorems.
- **`Papers/arxiv_2412_14933/SymmetricSum.lean`** (`main.tex:735-778`): Symmetric-function
  factorization (`symmetric_factors_through_sumFun`, `xaigComplexity_symmetric_le`), column
  compression (`compressColumn`), and constructive linear-size `SUM_n` circuits (`sumCircuitXAIG`,
  `xaigComplexity_sumFun_le` proving `≤ 5n`; `sumCircuitAIG`, `aigComplexity_sumFun_le` proving
  `≤ 7n`; and exact Table 3 AIG sizes `aigComplexity_sumFun_table3`: `7, 17, 28, 41, 52, 77`).
- **`Papers/arxiv_2412_14933/DivisionBlocks.lean`** (`main.tex:856-900`): Bit-level division-step
  characterization (`div_step_ge_iff`), overflow DP counterexamples and repaired suffix-OR flag
  (`divOverflowFlag`, `divSuffixOrXAIG`), size-3 ITE blocks (`iteCircuitXAIG`, `iteCircuitAIG`,
  `iteVecXAIG`), and combined compare-and-subtract circuit (`compareSubCircuitXAIG`, size
  `5k - 3 ≤ 5k`).
- **`Papers/arxiv_2412_14933/Division.lean`** (`main.tex:856-900`): Constructive `DIV_n` circuit
  (`divCircuitXAIG`, `divCircuitXAIG_computesOn`, `binarySize_divCircuitXAIG_le`,
  `xaigComplexityOn_divFun_le` proving `size_XAIG(DIV_n) ≤ 4n²` for all `n`), simultaneous
  `(DIV_n, MOD_n)` circuit (`divModCircuitXAIG`, `divModCircuitXAIG_computesOn`,
  `binarySize_divModCircuitXAIG_le` proving `≤ 4n² + 3n`), and non-degenerate intended-domain
  joint non-vacuity witnesses (`divMod_witness_13_3`, `factorization_witness_15_and_7`,
  `npnoEquiv_witness_and_or`, `hybrid_partial_synthesis_witness_maj6`).

## Main Formalized Results

| Source location (`main.tex`) | Mathematical statement | Lean declaration(s) |
| :--- | :--- | :--- |
| Section 2 (`254–290`) | Little-endian `int`/`bin`, `MAJ_n`, `SUM_n`, `SORT_n`, `MULT_n`, `SQR_n`, `SQRT_{2k}`, `DIV_n`, `MOD_n` | `natOfBits`, `binOfNat`, `eq_sortFun_of_monotone_of_weight_eq`, `divFun_modFun_spec` |
| Section 2 (`351–357`) | Exact size equality `size_{B₁ ∪ B₂}(f) = size_XAIG(f)` | `fullBinComplexity_eq_xaigComplexity` |
| Section 2 (`364–376`) | Exact size equality `size_{B₂ \ {⊕, ≡}}(f) = size_AIG(f)` & signed-edge AIG correspondence | `nonXorBinComplexity_eq_aigComplexity`, `aigComplexity_le_iff_exists_aigGraph` |
| Figures 1–2 (`305–430`) | Size-5 XAIG & size-7 AIG / `B₂ \ {⊕, ≡}` Full Adders (`SUM₃`) and Half Adders | `fullAdderXAIG_computes`, `fullAdderNonXor_computes`, `fullAdderAIGGraph_computes`, `fullAdderAIG_computes` |
| Section 3.1 (`447–489`) | Monotonicity/symmetry checks, Tseitin CNF equisatisfiability, miter equivalence | `isSymmetricMulti_iff_perm`, `isCircuitSat_xaig_iff_tseitinSatCNF`, `isCircuitSat_aig_iff_tseitinSatCNF`, `isCircuitSat_miterCircuitXAIG_iff` |
| Figure 3 (`491–532`) | Size-15 XAIG miter comparing XAIG and AIG Full Adders is unsatisfiable | `fullAdderMiter_unsat`, `binarySize_fullAdderMiter` |
| Section 3.1 (`555–571`) | Integer factorization reduces to circuit SAT (`n`-bit multiplier + equality check) | `isCircuitSat_factorizationCircuitXAIG_iff_exists_mul`, `isCircuitSat_factorizationCircuitXAIG_iff_not_prime`, `factorizationCircuitXAIG_factors` |
| Section 3.2 (`582–620`) | Hybrid partial-function synthesis soundness and `MAJ₆` via `SUM₆` | `hybrid_partial_synthesis_sound`, `maj6_formula_eq_nonstrict_majority`, `maj6_strict_eq_msb`, `sumFun_six_ne_all_ones` |
| Section 3.3 (`632–640`) | Low-effort dangling & duplicate cleanup; `MAJ₇` 20 → 18 gate reduction | `eval_cleanupDangling`, `binarySize_cleanupDangling_le`, `eval_cleanupDuplicates`, `binarySize_cleanupDuplicates_le`, `maj7_cleanup_removes_two_gates` |
| Section 3.3 (`659–671`) | High-effort subcircuit replacement soundness and size-11 `SUM₅` XAIG circuit | `subcircuit_replace_sound`, `sum5MinXAIG_computes`, `xaigComplexity_sumFun_five_le` |
| Section 3.4 (`686–696`) | Small-circuit database count (`2,797,112`) and NPNO size invariance in all 4 bases | `database_function_count`, `xaigComplexity_eq_of_npnoEquiv`, `aigComplexity_eq_of_npnoEquiv`, `fullBinComplexity_eq_of_npnoEquiv`, `nonXorBinComplexity_eq_of_npnoEquiv` |
| Section 4.1.1 (`747–774`) | Symmetric factorization through `SUM_n`; `size_XAIG(SUM_n) ≤ 5n`, `size_AIG(SUM_n) ≤ 7n`, Table 3 AIG sizes | `symmetric_factors_through_sumFun`, `xaigComplexity_symmetric_le`, `xaigComplexity_sumFun_le`, `aigComplexity_sumFun_le`, `aigComplexity_sumFun_table3` |
| Section 4.1.4 (`856–900`) | Grade-school `DIV_n` (`size_XAIG ≤ 4n²`) and `(DIV_n, MOD_n)` (`size_XAIG ≤ 4n² + 3n`) circuits | `div_step_ge_iff`, `compareSubCircuitXAIG_borrow_eq_false_iff`, `divCircuitXAIG_computesOn`, `xaigComplexityOn_divFun_le`, `divModCircuitXAIG_computesOn` |

## Formalization Notes

During formalization of `arXiv:2412.14933` (`main.tex`), two minor
formula slips were identified and repaired with exact characterizations and compiling witnesses
under standard Lean axioms:

1. **Strict vs. non-strict majority for `MAJ₆` (`main.tex:272` vs. `main.tex:582-585`)**:
   Section 2 (`main.tex:272`) defines `MAJ_n(x) = [sum(x) > n / 2]` (strict majority,
   `Cslib.strictMajority`), whereas Section 3.2 (`main.tex:582-585`) illustrates hybrid synthesis on
   `MAJ₆` by computing `(b₀, b₁, b₂) = SUM₆(x)` and outputting `(b₀ ∧ b₁) ∨ b₂`. On an input of
   weight `3` such as `x = (1, 1, 1, 0, 0, 0)`, `(b₀ ∧ b₁) ∨ b₂` evaluates to `true` while strict
   `MAJ₆(x)` evaluates to `false` (witnessed by
   `Papers.arxiv_2412_14933.maj6_formula_strict_counterexample`). The formula `(b₀ ∧ b₁) ∨ b₂`
   computes the non-strict majority `[sum(x) ≥ 3]`
   (`Papers.arxiv_2412_14933.maj6_formula_eq_nonstrict_majority`), whereas the strict majority
   `[sum(x) > 3]` equals the most significant bit `b₂` of `SUM₆(x)` directly
   (`Papers.arxiv_2412_14933.maj6_strict_eq_msb`).

2. **Overflow check disjunction and DP index in `DIV_n` (`main.tex:884-890, 898`)**:
   In Section 4.1.4, `main.tex:881-883` correctly characterizes the `i`-th division step as
   `X' ≥ 2^i Y ↔ Y < 2^(n - i) ∧ int(x'_i, ..., x'_{n-1}) ≥ int(y_0, ..., y_{n-i-1})`
   (`Papers.arxiv_2412_14933.div_step_ge_iff`). However, `main.tex:884-885` writes the first
   condition `Y < 2^(n - i)` as `⋁_{j = n - i}^{n - 1} ¬y_j` rather than
   `⋀_{j = n - i}^{n - 1} ¬y_j = ¬(⋁_{j = n - i}^{n - 1} y_j)`: at `n = 4, i = 2, y = (0, 0, 1, 0)`
   (`Y = 4`), `Y < 2^2` is false while `¬y_2 ∨ ¬y_3 = true`
   (`Papers.arxiv_2412_14933.div_upper_bits_disjunction_counterexample`). Similarly, the DP
   recurrence `p_{n - 1} = ¬y_{n - 1}`, `p_i = p_{i + 1} ∨ ¬y_i` in `main.tex:888-890` paired with
   `z_i = ¬c_i ∧ ¬p_i` in `main.tex:898` negates `y_j` and indexes by `i` rather than `n - i`, so
   at `n = 2, i = 1, y = (1, 0)` (`Y = 1`), `Y < 2^1` holds while `¬p_1 = false`
   (`Papers.arxiv_2412_14933.div_dp_literal_counterexample`). Defining the suffix-OR overflow
   flag `q_n = false`, `q_k = q_{k + 1} ∨ y_k` (`Papers.arxiv_2412_14933.divOverflowFlag`,
   computed in `n - 2` binary gates by `divSuffixOrXAIG`) yields the exact equivalence
   `¬q_{n - i} ↔ Y < 2^(n - i)` (`Papers.arxiv_2412_14933.divOverflowFlag_eq_false_iff`) and
   completes the `DIV_n` circuit construction of size `≤ 4n²`
   (`Papers.arxiv_2412_14933.divCircuitXAIG_computesOn`,
   `Papers.arxiv_2412_14933.binarySize_divCircuitXAIG_le`).

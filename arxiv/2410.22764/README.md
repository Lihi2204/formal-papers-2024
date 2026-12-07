# An Evaluation of Massively Parallel Algorithms for DFA Minimization (`arXiv:2410.22764`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, massively parallel DFA minimization algorithms (Algorithms 1–5), correctness and iteration-complexity theorems, and benchmark automaton families from Jan Martens and Anton Wijs, *An Evaluation of Massively Parallel Algorithms for DFA Minimization* (`arXiv:2410.22764`, GandALF 2024 / EPTCS 409.13).

All definitions and proofs live inside `namespace Papers.arxiv_2410_22764`, build directly on canonical `Cslib` (`Cslib.Automata.DA.FinAcc`, `Cslib.Computability.Languages.MyhillNerode`, `Cslib.Foundations.Semantics.LTS`, `Cslib.Foundations.Semantics.FLTS`) and `Mathlib` carriers, and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Empirical CUDA GPU execution timings and hardware benchmark tables in Section 4.2 (Tables 1–3) are experimental measurements rather than mathematical theorems and are not formalized.

## Source & Attribution

- **Title**: *An Evaluation of Massively Parallel Algorithms for DFA Minimization*
- **Author(s)**: Jan Martens, Anton Wijs
- **Copyright**: Copyright © 2024 Jan Martens, Anton Wijs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22764 (`arXiv:2410.22764v1`); DOI: https://doi.org/10.4204/EPTCS.409.13
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

Entrypoint: [`Papers/arxiv_2410_22764.lean`](Papers/arxiv_2410_22764/) (re-exports all 6 modules below).

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2410_22764/Defs.lean) | Section 2 (`main.tex:195-248`) | DFA state equivalence, `k`-step equivalence, Moore's `n - 2` diameter bound, congruences, quotient DFAs, Myhill–Nerode minimality |
| [`TransitiveClosure.lean`](Papers/arxiv_2410_22764/TransitiveClosure.lean) | Section 3.1, Algorithm 1 (`main.tex:283-368`) | `trans` product-graph transitive closure, `n^2` vertices / `n^6` processors, `O(log n)` iteration bound, soundness, completeness, minimality |
| [`NaivePR.lean`](Papers/arxiv_2410_22764/NaivePR.lean) | Section 3.2, Algorithms 2–3 (`main.tex:371-516`) | `naivePR` CRCW leader-election partition refinement, invariant preservation, `n - 2` bound, atomic CAS step equivalence, minimality |
| [`SortPR.lean`](Papers/arxiv_2410_22764/SortPR.lean) | Section 3.3, Algorithm 4 (`main.tex:518-632`) | `sortPR` signature sorting (`COMPARE`/`ARE_NEQ`), adjacent difference, inclusive scan, exact Moore refinement, `num_blocks` termination, minimality |
| [`TransPR.lean`](Papers/arxiv_2410_22764/TransPR.lean) | Section 3.4, Algorithm 5 & Fig. 1 (`main.tex:675-778`) | `transPR` partial transitive closure `Σ^T`, word-expanded language & state-equivalence invariance, Fig. 1 analysis, `O(log n)` vs `Ω(n)` chain speedup |
| [`Benchmarks.lean`](Papers/arxiv_2410_22764/Benchmarks.lean) | Section 4.1 & Fig. 2 (`main.tex:789-974`) | Fibonacci DFAs `Fib_n`, bit-splitters `B_n`, VLTS powerset-and-sink LTS-to-DFA conversion, joint non-vacuity witness |

## Formalized Results

### Section 2 — Preliminaries (`Defs.lean`)

- **DFA & extended transition function** (`main.tex:204-226`): Directly reuses `Cslib.Automata.DA.FinAcc` (`tr`, `start`, `accept`, `mtr`, `Acceptor.language`), with unfolding lemmas `mtr_cons`, `mtr_singleton`, `mtr_replicate_succ`, `mtr_replicate_eq_iterate`, and `mem_language_iff`.
- **State equivalence, `k`-step equivalence & congruences** (`main.tex:228-238`):
  - `StateEquiv`, `stateEquivSetoid`, `KStepEquiv`, `kStepEquiv_zero_iff`, `kStepEquiv_succ_iff`, `stateEquiv_iff_forall_kStepEquiv`.
  - `IsCongruence`, `isCongruence_stateEquiv`, `isCongruence_le_stateEquiv`, `kStepEquiv_eq_stateEquiv_of_stable`.
  - `AllReachable`, `quotientBy`, `quotientDFA`, `quotientBy_language_eq`, `quotientDFA_language_eq`.
- **Moore's diameter bound**: `kStepEquiv_card_sub_two_iff_stateEquiv` and `exists_distinguishing_word_le_card_sub_two` (on any finite `n`-state DFA, `(n - 2)`-step equivalence coincides with `StateEquiv`).
- **Myhill–Nerode minimality** (`main.tex:228-238`): `quotientDFAEquivNerode`, `quotientDFA_isMinimal`, `quotientDFA_card_le`, `quotientBy_isMinimal_of_iff_stateEquiv`, `isMinimal_of_stateEquiv_eq`, and `block_quotient_isMinimal` connecting directly to `Cslib`'s `DA.FinAcc.IsMinimalAutomaton`, `Language.NerodeQuotient`, and `Language.dfa_num_state_min`.

### Section 3.1 — Transitive Closure `trans` (`TransitiveClosure.lean`)

- **Algorithm 1 (`\label{alg:fulltrans}`, `main.tex:336-368`)**: `apartInit`, `reachInit`, `reachStep`, `apartStep`, `reachIter`, `apartIter`, and termination predicate `transStable`.
- **Processor & graph size bounds** (`main.tex:296-298, 320-322`): `trans_vertex_card` (`|Q × Q| = n^2`) and `trans_processor_card` (`|(Q × Q)^3| = n^6`).
- **Exact characterization & correctness**:
  - `reachIter_iff_word`: `reachIter A k (q₁, q₂) (p₁, p₂)` iff a word of length `1 ≤ l ≤ 2^k` maps `(q₁, q₂)` to `(p₁, p₂)`.
  - `apartIter_iff_word` and `not_apartIter_iff_kStepEquiv`: `¬ apartIter A k (q₁, q₂) ↔ KStepEquiv A (2^(k + 1) - 2) q₁ q₂`.
  - `not_apartIter_iff_stateEquiv_of_stable`: soundness and completeness upon stabilization (`transStable A k`).
- **Logarithmic iteration bound & minimality** (`main.tex:284-298, 315-317`): `transStable_of_card_le_pow`, `transStable_log` (terminates within `⌊log₂ n⌋` iterations), `not_apartIter_log_iff_stateEquiv`, `trans_isCongruence_of_stable`, and `trans_quotient_isMinimal`.

### Section 3.2 — Naive Partition Refinement `naivePR` & Atomic CAS (`NaivePR.lean`)

- **Algorithm 2 (`\label{alg:partref}`, `main.tex:430-458`)**: `IsLeaderPartition`, `initLeaderBlock`, `initConstLeaderBlock`, `NaiveSplits`, `NaivePRStable`, `IsValidElection`, `exists_validElection`, `naivePRStep`, `NaivePRRun`, `NaivePRStrictRun`, and deterministic schedule `naivePRIter`.
- **Binary splitting & invariant preservation** (`main.tex:380-415`): `naivePRStep_refines`, `naivePRStep_leader_preserved`, `naivePRStep_splits_into_at_most_two`, `naivePRStep_isLeaderPartition`, `naivePRStep_coarser_kStepEquiv`, and `naivePRRun_coarser_kStepEquiv`.
- **Soundness, completeness, linear bound & minimality** (`main.tex:405-427`): `naivePR_correct_of_stable`, `leaderCount_lt_naivePRStep`, `naivePRStrictRun_length_le_card_sub_two` (at most `n - 2` strict splitting iterations from a 2-block start), `naivePRIter_terminates`, `naivePR_processor_card` (`|Q × Σ| = |Q| · |Σ|`), and `naivePR_quotient_isMinimal`.
- **Algorithm 3 — Atomic CAS variant (`\label{alg:partref-cas}`, `main.tex:460-516`)**: `casAtomicOp`, `casRunOrder`, `IsValidCasOutcome`, `casRunOrder_isValidCasOutcome`, `naivePRCasStep`, and `naivePRCasStep_iff_naivePRStep` (proving every atomic CAS execution order realizes a valid CRCW leader election and vice versa).

### Section 3.3 — Sorting-Based Partition Refinement `sortPR` (`SortPR.lean`)

- **Algorithm 4 (`\label{alg:sort}`, `main.tex:572-632`)**: `stateSig`, `extSig`, `compareList`, `compareStates` (`COMPARE`), `areNeqStates` (`ARE_NEQ`), `IsSortedBy`, `exists_sortedPerm`, `adjacentDiff`, `inclusiveScan`, `sortPRStep`, `initSortBlock`, and `SortPRRun`.
- **Strict weak order & pipeline correctness** (`main.tex:532-570`): `compareStates_irrefl`, `compareStates_asymm`, `compareStates_trans`, `compareStates_trichotomy`, `compareStates_not_trans`, `inclusiveScan_adjacentDiff_eq_iff`, `sortPRStep_eq_iff`, and `sortPRStep_numBlocks_eq` (`new_block[n - 1] + 1 = Nat.card (Set.range b')`).
- **Exact Moore refinement, termination & minimality** (`main.tex:544-570, 646-662`): `exists_sortPRRun`, `sortPRRun_iff_kStepEquiv` (after `t` iterations, `sortPR` computes exact `t`-step equivalence), `sortPRStep_stable_of_numBlocks_eq`, `sortPR_correct_of_numBlocks_eq`, `sortPRRun_card_sub_two_iff_stateEquiv`, `sortPR_refines_naivePR` (`sortPR` is at least as fine as any `naivePR` run at every step `t`), and `sortPR_quotient_isMinimal`.

### Section 3.4 — Partial Transitive Closure `transPR` & Figure 1 (`TransPR.lean`)

- **Algorithm 5 (`\label{alg:partref-trans}`, `main.tex:690-736`)**: `closureStep` (`δ^T` via iterative squaring), `closureStep_eq_mtr_replicate`, `partialClosureDFA`, `partialClosureLogDFA` (`Σ^T = Σ × Fin (⌊log₂ n⌋ + 1)`), `expandClosureWord`, and `embedClosureWord`.
- **Language & state-equivalence invariance & correctness** (`main.tex:727-736`): `partialClosureDFA_mtr`, `partialClosureDFA_mem_language_iff`, `partialClosureDFA_stateEquiv_iff`, `partialClosureDFA_allReachable`, `transPR_correct_of_stable`, `transPR_terminates`, and `transPR_quotient_isMinimal`.
- **Figure 1 (`\label{fig:dfalong}`, `main.tex:737-778`) & exponential speedup**:
  - `chainDFA`, `fig1DFA` (`n = 10` states `q_0, ..., q_9` accepting `a^j` with `j ≥ 9`, i.e. `j > 8`), `fig1DFA_mem_language_iff`, `chainDFA_isMinimal`.
  - Lower bounds without partial closure: `chainDFA_naivePR_lower_bound`, `chainDFA_sortPR_lower_bound`, and `fig1DFA_lower_bound` (at least `8` iterations needed on `fig1DFA` before separating `q_0` and `q_1`).
  - One-step separation with partial closure: `fig1DFA_closure_separates_step_one` and `fig1DFA_transPR_step_one_separates`.
  - General exponential speedup on `chainDFA (2^m + 1)`: `chainDFA_closure_kStepEquiv_log` and `dyadicChain_transPR_logarithmic` (explicit `m`-step `NaivePRRun` terminating at full state equivalence vs `2^m - 1` iterations required without partial closure).

### Section 4.1 — Benchmark Automaton Families & Figure 2 (`Benchmarks.lean`)

- **Fibonacci DFAs `Fib_n` (`main.tex:791-842`, Fig. 2 left)**:
  - `fibWord`, `fibWord_initial_values` (`w_0..w_5`), `fibWord_length` (`|w_n| = Nat.fib (n + 1)`), `fibWord_count_true_succ`, `fibWord_count_true_coprime_length` (`Nat.Coprime (count true) |w_n|`).
  - `fibDFA`, `fibDFA_five_fig2` (verifies `Fib_5` states, cyclic transitions, and accepting set `{q_1, q_4, q_6}` matching Figure 2), `fibDFA_allReachable`, `fibDFA_stateEquiv_iff`, and `fibDFA_isMinimal`.
  - Hard-pair & iteration lower-bound theorems (`main.tex:793-796`): `fibWord_almost_comm`, `fibDFA_hard_pair`, `fibDFA_naivePR_lower_bound`, and `fibDFA_sortPR_exact_iterations` (exact `|w_n| - 2` iterations for every `n ≥ 2`, proving linear `Ω(|Q|)` iteration count for every partition-refinement run).
- **Bit-splitters `B_n` (`main.tex:843-948`, Fig. 2 right)**:
  - `bitSplitterTr`, `bitSplitter`, `consBit`, `bitSplitter_cards` (`|Q_n| = 2^n`, `|Σ_n| = n - 1`), `bitSplitter_step_fresh`, `bitSplitter_step_old`, and `bitSplitter_three_fig2` (verifies all 16 transitions and accepting states of `B_3` in Figure 2).
  - Exact bisection & logarithmic iteration count (`main.tex:899-903, 942-948`): `bitSplitter_kStepEquiv_iff`, `bitSplitter_stateEquiv_iff`, `bitSplitter_block_card` (each block after `t` iterations has exact size `2^(n - 1 - t)`), and `bitSplitter_naivePR_exact_iterations` (every `naivePR` run splits every block in half and finishes in exactly `n - 1 = log₂ |Q_n| - 1` iterations).
  - Idempotence under partial closure: `bitSplitter_tr_idemp` and `bitSplitter_closureStep_eq_tr` (`δ^T(s, a^{2^i}) = δ(s, a)` for all `i`, explaining why `transPR` adds no new distinguishing transitions on `B_n`).
- **VLTS LTS-to-DFA conversion (`main.tex:952-969`)**:
  - Built directly on `Cslib.LTS` and `Cslib.LTS.toFLTS`: `detLTSToDFA`, `detLTSToDFA_language_eq`, `powersetDetLTS`, `powersetDetLTS_deterministic`, `ltsToDFA`, `ltsToDFA_language_eq`, and `powerset_then_sink_language_eq` (proving that powerset determinization followed by `Option`-sink completion accepts exactly `lts.traces q₀`).
- **Joint non-vacuity witness**: `redundantExampleDFA` (a concrete 4-state reachable reducible DFA with 3-state minimal quotient) and `all_algorithms_nonvacuity_witness`, witnessing simultaneous execution and correctness of `trans`, `naivePR`, `sortPR`, and `transPR` on a shared non-degenerate DFA.

## Upstream Declarations Reused

- **Cslib**:
  - `Cslib.Automata.DA.FinAcc` (`DA.FinAcc`, `Acceptor.language`, `FLTS.mtr`)
  - `Cslib.Computability.Languages.MyhillNerode` (`DA.FinAcc.IsMinimalAutomaton`, `Language.NerodeCongruence`, `Language.NerodeQuotient`, `Language.da_nerodeCongruence_iff`, `Language.dfa_num_state_min`)
  - `Cslib.Foundations.Semantics.LTS.Basic` (`LTS`, `LTS.MTr`, `LTS.traces`, `LTS.Deterministic`, `LTS.mem_traces_iff`)
  - `Cslib.Foundations.Semantics.FLTS.LTSToFLTS` (`LTS.toFLTS`, `LTS.toFLTS_mem_mtr`)
- **Mathlib**:
  - `Mathlib.Data.Nat.Fib.Basic`, `Mathlib.Data.Nat.Log`, `Mathlib.Data.List.Lex`, `Mathlib.Data.Fin.Tuple.Sort`, `Mathlib.SetTheory.Cardinal.Finite`, `Mathlib.Data.Fintype.Card`, `Mathlib.Data.Fintype.Pigeonhole`

## Modeling Conventions

- **Zero-based indexing**: Following the explicit modulo arithmetic and Figures 1–2 (`main.tex:746-778, 814, 820-891`), states of an `n`-state DFA are modeled on `Fin n` (`{0, ..., n - 1}`) and alphabet symbols on `Fin m` (or arbitrary `Fintype`). For `Fib_n`, the inductive definition of `w_n` (`main.tex:798-817`) and Figure 2 (`Fib_5` with `|w_5| = 8` states) are followed directly (`|Q(Fib_n)| = Nat.fib (n + 1)`).
- **Algorithm 3 & Algorithm 4 initialization**: Our step relations follow the mathematical loop semantics described in Sections 3.2 and 3.3 (`main.tex:460-516, 544-570`): `naivePRCasStep` captures one atomic-CAS refinement round under an arbitrary thread arrival order, and `sortPRStep` compares pre- and post-iteration block counts (`Nat.card (Set.range b)` vs `new_block[n - 1] + 1`).
- **Bit-splitter transition argument order**: `bitSplitterTr` uses the standard DFA argument order `δ(q, a)` (`main.tex:209, 932`) uniformly across both inherited and fresh symbols.

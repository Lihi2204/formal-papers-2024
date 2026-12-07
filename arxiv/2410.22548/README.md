# Fixed Point Homing Shuffles (`arXiv:2410.22548`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern the published DMTCS LaTeX source `main.tex` of *Fixed Point Homing Shuffles* (`arXiv:2410.22548`, DMTCS vol. 27:1, 2025, DOI `10.46298/dmtcs.14653`). Each entry includes an explicit amended statement or proof together with a compiling Lean verification on `Equiv.Perm (Fin n)` satisfying all standing assumptions of the paper.

### 1. Section 1.1: Introductory `S_5` Deck Label (`43215` vs `34215`)

- **Source location**: `arXiv:2410.22548`, Section 1.1 (`main.tex`, lines 104–113).
- **Note**: The opening paragraph introduces the 5-card example deck as `43215` (`[4, 3, 2, 1, 5]`), whereas both displayed computations immediately below it—topswops (`34215 -> 24315 -> 42315 -> 13245`) and McKinley's shuffle (`34215 -> 42315 -> 23145 -> 32145 -> 21345 -> 12345`)—start from `(3, 4, 2, 1, 5)` (`perm34215`). One step of topswops on `(4, 3, 2, 1, 5)` (`perm43215`) already sorts the deck immediately to `(1, 2, 3, 4, 5)`.
- **Lean verification**:
  - `Papers.arxiv_2410_22548.topswopsShuffle_perm43215` ([`Examples.lean`](Papers/arxiv_2410_22548/Examples.lean)): proves `oneLineList (topswopsShuffle perm43215) = [1, 2, 3, 4, 5]` and `topswopsShuffle perm43215 = 1`.
  - `Papers.arxiv_2410_22548.topswopsShuffle_intro_trajectory` and `Papers.arxiv_2410_22548.mckinleyShuffle_intro_trajectory` ([`Examples.lean`](Papers/arxiv_2410_22548/Examples.lean)): verify both displayed trajectories starting from `perm34215` (`[3, 4, 2, 1, 5]`).

### 2. Section 4, Proof of Theorem 4.7: Half-Integrality of `W(F^{2^{n-1}}(w))`

- **Source location**: `arXiv:2410.22548`, Section 4, proof of Theorem 4.7 (`main.tex`, lines 421–426).
- **Note**: The proof assumes for contradiction that `F^k(w)(1) ≠ 1` for all `k < 2^{n-1}` and deduces on line 425 that every Wilf number `W(F^0(w)), W(F^1(w)), ..., W(F^{2^{n-1}}(w))` belongs to `ℤ_{≥ 0}`. However, `k < 2^{n-1}` does not rule out `F^{2^{n-1}}(w)(1) = 1`, in which case the fixed point `1` contributes `2^{1 - 2} = 1/2` so `W(F^{2^{n-1}}(w)) ∉ ℤ`. In fact, because every homing shuffle terminates by step `2^{n-1} - 1`, `W(F^{2^{n-1}}(w))` is unconditionally a half-integer `k + 1/2` (`∉ ℤ`) for every `n ≥ 1`, every homing shuffle `F`, and every `w ∈ S_n`.
- **Lean verification and repair**:
  - `Papers.arxiv_2410_22548.wilfNumber_iterate_two_pow_not_int` ([`Termination.lean`](Papers/arxiv_2410_22548/Termination.lean)): proves `∀ z : ℤ, wilfNumber (F^[2 ^ (n - 1)] w) ≠ z` for all `n ≥ 1`, all `IsHomingShuffle F`, and all `w : Perm (Fin n)`.
  - `Papers.arxiv_2410_22548.wilfNumber_iterate_two_pow_witness_two` ([`Termination.lean`](Papers/arxiv_2410_22548/Termination.lean)): exhibits the concrete `n = 2` witness `Equiv.swap 0 1` (`w 0 ≠ 0`, `wilfNumber w = 0`) satisfying `wilfNumber (F^[2 ^ (2 - 1)] w) = 3 / 2 ∉ ℤ` for every homing shuffle `F`.
  - The theorem statement `tn F < 2^{n-1}` itself holds as stated and is proved directly via the `+1` lower bound per non-terminal step (`wilfNumber_add_one_le_of_apply_zero_ne`) together with `wilfNumber_lt_two_pow_sub_one` (`homingShuffle_terminationNumber_lt`).

### 3. Section 6.1, Lemma 6.3(c): Missing `k ≠ 1` (`w(1) ≠ 1`) Hypothesis

- **Source location**: `arXiv:2410.22548`, Section 6.1, Lemma 6.3(c) (`main.tex`, line 657).
- **Note**: Part (c) states "If `i_w = k` then `i_{M_w} = k - 1`", omitting the hypothesis `k > 1` (equivalently `w(1) ≠ 1`, i.e., `w 0 ≠ 0`). Whenever `w(1) = 1` (`k = 1`), the prefix `[1]` already maps to `[1]`, so `i_w = 1 = k`, `M(w) = w`, and `i_{M_w} = 1 ≠ 0 = k - 1` (moreover `0 ∉ [n]`).
- **Counterexamples and amended statement**:
  - `Papers.arxiv_2410_22548.imw_lem_c_counterexample_one` ([`MaxShuffle.lean`](Papers/arxiv_2410_22548/MaxShuffle.lean)): `w = 1` in `S_1` gives `w.prefixStabilizedSize = (w 0 : ℕ) + 1 = 1`, while `(M w).prefixStabilizedSize = 1 ≠ 0` for every max shuffle `M`.
  - `Papers.arxiv_2410_22548.imw_lem_c_counterexample_three` ([`MaxShuffle.lean`](Papers/arxiv_2410_22548/MaxShuffle.lean)): nontrivial `w = Equiv.swap 1 2` (`(1, 3, 2)` in `S_3`, `w ≠ 1`) satisfies `w.prefixStabilizedSize = 1 = (w 0 : ℕ) + 1`, while `(M w).prefixStabilizedSize = 1 ≠ 0` for every max shuffle `M`.
  - Amended theorem `Papers.arxiv_2410_22548.prefixStabilizedSize_eq_sub_one_of_eq` (and `prefixMinCut_eq_sub_one_of_eq`, [`MaxShuffle.lean`](Papers/arxiv_2410_22548/MaxShuffle.lean)): adding `hw0 : w 0 ≠ 0` gives `(M w).prefixStabilizedSize = (w 0 : ℕ) = w.prefixStabilizedSize - 1`. (Note that downstream Lemma 6.4 only invokes part (c) after checking `w(1) ≠ 1` in Theorem 6.2.)

### 4. Section 7, Question 2: Length Bound `m ≤ n` on Valid Topswops Tuples

- **Source location**: `arXiv:2410.22548`, Section 7, Question 2 (`main.tex`, line 964).
- **Note**: The discussion claims that if `Ts` sorts `w ∈ S_n`, then there exist `k_1, ..., k_m ∈ [n]` with **`m ≤ n`** such that `w = r_{k_1} ⋯ r_{k_m}` and `k_i` is fixed by `r_{k_1} ⋯ r_{k_{i-1}}` for `1 < i ≤ m`. However, any such valid tuple of length `m` makes `Ts` terminate on `w` in at most `m` steps (`isValidTopswopsTuple_iterate_eq_one`), so `m ≤ n` would force every `Ts`-sortable permutation in `S_n` to sort in at most `n` steps. In fact, `tn Ts` is not bounded by `n`; already on line 970, the paper's own `S_5` example `w = r_2 r_3 r_4 r_2 r_5 r_4 = (4, 1, 3, 5, 2)` requires 6 iterations of `Ts` to sort and admits no valid tuple of length `≤ 5`.
- **Counterexample and repaired characterization**:
  - `Papers.arxiv_2410_22548.permTopswopsSix_homingSorts`, `permTopswopsSix_not_terminates_five`, and `permTopswopsSix_no_short_tuple` ([`Topswops.lean`](Papers/arxiv_2410_22548/Topswops.lean)): verify on `permTopswopsSix : Perm (Fin 5)` (`oneLineList = [4, 1, 3, 5, 2]`) that `HomingSorts topswopsShuffle permTopswopsSix`, `(topswopsShuffle^[5] permTopswopsSix) 0 ≠ 0`, and `¬ ∃ ks : List (Fin 5), ks.length ≤ 5 ∧ IsValidTopswopsTuple ks ∧ permTopswopsSix = (ks.map prefixRevPerm).prod`.
  - Amended theorems `Papers.arxiv_2410_22548.homingSorts_topswopsShuffle_iff_exists_tuple_le_terminationNumber` and `Papers.arxiv_2410_22548.homingSorts_topswopsShuffle_iff_exists_tuple` ([`Topswops.lean`](Papers/arxiv_2410_22548/Topswops.lean)): replacing `m ≤ n` with `m ≤ terminationNumber topswopsShuffle` (and hence `m < 2 ^ (n - 1)` by Theorem 4.7) yields an exact equivalence for all `n ≥ 1` and `w ∈ S_n`.

## Source & Attribution

- **Title**: *Fixed Point Homing Shuffles*
- **Author(s)**: Jonathan Parlett
- **Copyright**: Copyright © 2025 Jonathan Parlett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22548 (`arXiv:2410.22548v3`, originally submitted October 2024); DOI: https://doi.org/10.46298/dmtcs.14653; Discrete Mathematics & Theoretical Computer Science, vol. 27:1, #9, Permutation Patterns 2024, Special issues (August 18, 2025) dmtcs:14653.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, propositions, lemmas, theorems, corollaries, and concrete permutation computations from Jonathan Parlett's *Fixed Point Homing Shuffles* (`arXiv:2410.22548`, DMTCS vol. 27:1, 2025, `main.tex`, Sections 1.1–7) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All results are proven inside `namespace Papers.arxiv_2410_22548` on `Equiv.Perm (Fin n)` (`S_n`, with 0-based indices `0, ..., n - 1` and explicit 1-based `oneLine` / `oneLineList` bridges to `[n]`), reusing `Equiv.Perm.prefixRevPerm`, `Dynamics.IsIrreduciblePerm`, `Combinatorics.indecomposablePerms`, and `ProbabilityTheory.prefixRevIdx`, and covering:

- Fixed-point homing shuffles (`IsHomingShuffle`), the transposition shuffle (`transpositionShuffle`), McKinley's shuffle (`mckinleyShuffle`), prefix reflections (`Equiv.Perm.prefixRevPerm`), and Conway's topswops (`topswopsShuffle`);
- Wilf's potential (`wilfNumber`), universal termination bound `terminationNumber F < 2 ^ (n - 1)`, and exact termination number `n - 1` and cycle-of-`1` sortables of `transpositionShuffle`;
- Prefix stabilization rank `Equiv.Perm.prefixStabilizedSize`, indecomposable permutation counts (`|I_n|` via `Combinatorics.indecomposablePerms` and `Dynamics.IsIrreduciblePerm`), universal homing-unsortables `homingUnsortables n` (`U_n`), and exact values of `|U_n|` for `n = 1..12` (Table 1);
- Max shuffles (`IsMaxShuffle`), small-front uniqueness for `w(1) ∈ {1, 2, 3}` (`n ≤ 3`) and explicit non-uniqueness for `n ≥ 4`, completeness on `S_n \ U_n`, minimality of `U_n`, front-and-tail quotient invariance (`|S_n / ~| ≤ (n - 1)! exp(1)`), and exact termination number `2n - 3` (`n ≥ 2`) with explicit `finRotate n` lower-bound trajectories;
- Valid-tuple characterization of topswops sortables (`m ≤ terminationNumber topswopsShuffle < 2 ^ (n - 1)`) and the `2 ^ (n - 1)` increasing-tuple lower bound (strict at `n = 5`).

For four minor statement/proof discrepancies found in the source paper (`arXiv:2410.22548`), see `## Formalization Notes` for amended theorems and compiling Lean counterexamples. Notice that external literature bounds referenced without proof in Sections 1.1, 4, and 7 (Knuth's Fibonacci upper bound and Morales–Sudborough's quadratic lower bound for topswops, plus McKinley's `2 ^ (n - 1) - 1` tight termination bound and `e / n` sortable-fraction bound) and the open counts in Questions 1–3 are background context rather than claims of this paper.

## Source-to-Module Mapping

| Source Section / Items | Formalization Module |
|:--- |:--- |
| Section 3 core predicates & operators (Definition 3.1, `T`, `M_ck`, `Ts`, `HomingTerminates`, `HomingSorts`) | [`Papers/arxiv_2410_22548/Core.lean`](Papers/arxiv_2410_22548/Core.lean) |
| Sections 1.1, 2, 3 (`oneLine`, `oneLineList`, `prefixRevPerm_val_eq_prefixRevIdx`, Proposition 3.6, `S_5` traces) | [`Papers/arxiv_2410_22548/Examples.lean`](Papers/arxiv_2410_22548/Examples.lean) |
| Section 4 (Proposition 4.2, Theorem 4.3, Wilf numbers, Proposition 4.5, Lemma 4.6, Theorem 4.7) | [`Papers/arxiv_2410_22548/Termination.lean`](Papers/arxiv_2410_22548/Termination.lean) |
| Section 5 (Proposition 5.2, Definition 5.3, Proposition 5.5, Definition 5.6, Lemmas 5.8–5.9, Theorems 5.10–5.11, Table 1) | [`Papers/arxiv_2410_22548/Unsortables.lean`](Papers/arxiv_2410_22548/Unsortables.lean) |
| Section 6 intro & 6.1 (Definition 6.1, `canonicalMaxShuffle`, `n ≤ 3` uniqueness, `n ≥ 4` non-uniqueness, Lemmas 6.3–6.4, Theorem 6.2, Corollary 6.5) | [`Papers/arxiv_2410_22548/MaxShuffle.lean`](Papers/arxiv_2410_22548/MaxShuffle.lean) |
| Section 6.2 (Definition 6.8, quotient count `≤ (n - 1)! e`, Lemma 6.9, Corollary 6.10, Theorems 6.6–6.7, Lemmas 6.11–6.12, Corollary 6.13, `finRotate` trajectories, `S_4` witnesses) | [`Papers/arxiv_2410_22548/MaxShuffleTermination.lean`](Papers/arxiv_2410_22548/MaxShuffleTermination.lean) |
| Section 7 (Question 2 valid-tuple characterization, `m ≤ n` counterexample, `2 ^ (n - 1)` bound, Question 3 `tn Ts` bound) | [`Papers/arxiv_2410_22548/Topswops.lean`](Papers/arxiv_2410_22548/Topswops.lean) |
| Top-level umbrella re-export | [`Papers/arxiv_2410_22548.lean`](Papers/arxiv_2410_22548/) |
| Reusable prefix-reversal permutations (`Equiv.Perm.prefixRevPerm`) | [`PaperLib/Combinatorics/PermCycle/PrefixReversal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Permutation/PermCycle/PrefixReversal.lean) |
| Reusable prefix cuts, `Dynamics.IsIrreduciblePerm` bridges, and King's 2006 indecomposable-permutation recurrence | [`PaperLib/Combinatorics/Enumerative/IndecomposablePerm.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/IndecomposablePerm.lean) |

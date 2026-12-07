# Formalization of `arXiv:2409.12936`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Sun-Kai Leung and Christian Táfula,
*"Multiplicative recurrence of Möbius transformations"*, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, including
minor non-degeneracy side-condition repairs (`a ≠ c ∨ b ≠ d` in Theorem 1.2 and `b ≠ d` in
Lemma 4.2; see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Multiplicative recurrence of Möbius transformations*
- **Author(s)**: Sun-Kai Leung, Christian Táfula
- **Copyright**: Copyright © 2025 Sun-Kai Leung, Christian Táfula (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.12936 (`arXiv:2409.12936v3`); `arXiv math.NT (2025)`,
  staged source dated 2025-06-29 (`ultimate.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

All declarations live in `namespace Papers.arxiv_2409_12936` and are re-exported by
`Papers/arxiv_2409_12936.lean`.

### `Papers/arxiv_2409_12936/Basic.lean`
- `IsMultRecurrent.{u}`, `IsTopMultRecurrent`: measurable and topological (partition)
  multiplicative recurrence for sets `S : Set ℚ`.
- `ratioGraph`, `isTopMultRecurrent_iff_chromaticNumber_eq_top`,
  `isTopMultRecurrent_of_ecliqueNum_eq_top`: reduction to infinite chromatic number and unbounded
  clique number of the multiplicative ratio graph on `ℕ+`.
- `mobiusSet`, `mobiusSet_nonempty_iff`, `mobiusGraph`, `mobiusGraph_swap_bd`,
  `mobiusGraph_mul_left`, `mobiusGraph_div_gcd`: the Möbius rational set
  `{(a * n + b) / (c * n + d) | n ∈ ℕ+}` and its ratio graph.
- `diophApproxSet`: the simultaneous Diophantine approximation set
  `{n ∈ ℕ+ | a * n + b > 0 ∧ c * n + d > 0 ∧ ∀ j, ‖f j (a * n + b) - f j (c * n + d)‖ < ε}`.
- `emultiplicity_int_of_ne_zero`, `enatPadicValRat`, `not_dvd_int_lcm_iff_exists_prime_lt`:
  `p`-adic valuation characterizations of `a ∣ lcm(b, d)`.
- `IsMultRecurrent.isTopMultRecurrent.{u}`: Furstenberg correspondence implication `(i) ⇒ (ii)`.

### `Papers/arxiv_2409_12936/ChromaticBounds.lean`
- `chromaticNumber_archimedeanGraph_le` (Proposition 2.1): finite coloring bound for the
  Archimedean ratio graph on `(β⁻¹, α⁻¹) ∪ (α, β)`.
- `chromaticNumber_nonArchimedeanGraph_le` (Proposition 2.2): finite coloring bound for the
  non-Archimedean valuation ratio graph `|r - 1|_p ≥ p^{-k}`.
- `chromaticNumber_nonArchimedeanShiftGraph_eq_two` (Proposition 2.3): bipartiteness
  (`chromaticNumber = 2`) for the valuation-shift ratio graph `|v_p(r)| = k ≥ 1`.
- `chromaticNumber_mobiusGraph_le_of_ne`, `chromaticNumber_mobiusGraph_le_of_eq_of_eq_val`,
  `chromaticNumber_mobiusGraph_eq_two_of_eq_of_ne_val` (Theorem 2.1): explicit chromatic
  number bounds for `mobiusGraph a b c d` in all non-recurrent regimes.
- `IsTopMultRecurrent.eq_and_dvd_lcm_of_mobiusSet`: necessity implication `(ii) ⇒ (iii)` of
  Theorem 1.1.

### `Papers/arxiv_2409_12936/CliqueRecurrence.lean`
- `isMultRecurrent_of_ecliqueNum_eq_top.{u}` (Lemma 3.1): unbounded clique number in
  `ratioGraph S` implies `IsMultRecurrent S`.
- `mobius_reduction` (Lemma 3.2): affine reduction from `d < b`, `gcd(a, b - d) = 1`,
  `a ∣ b * d` to the canonical family `A = B * (B - 1)`.
- `exists_isNClique_interval_of_eq_mul_pred` and `ecliqueNum_mobiusGraph_eq_top_of_eq_mul_pred`
  (Proposition 3.1): explicit `k`-cliques inside shifted bounded intervals
  `[M + 1, M + H]` when `a = b * (b - 1)`.
- `ecliqueNum_mobiusGraph_eq_top_of_dvd_lcm` (Theorem 3.1): unbounded clique number for
  `mobiusGraph a b a d` whenever `a ∣ lcm(b, d)` and `b ≠ d`.
- `isMultRecurrent_mobiusSet_of_eq_of_dvd_lcm.{u}`, `mobiusSet_recurrent_tfae.{u}`
  (Theorem 1.1): full three-way equivalence between `IsMultRecurrent`, `IsTopMultRecurrent`,
  and `a = c ∧ (a : ℤ) ∣ Int.lcm b d` for every non-empty `mobiusSet a b c d`.
- `mobiusSet_6_3_6_2_isMultRecurrent.{u}`: Section 1 introductory example
  `{(6 * n + 3) / (6 * n + 2) | n ∈ ℕ+}`.

### `Papers/arxiv_2409_12936/DiophantineNecessity.lean`
- `lowerAsymptoticDensity_eq_liminf_Icc_one_div`: equivalence between
  `ProbabilityTheory.lowerAsymptoticDensity` and the paper's `liminf_{x → ∞} |(S ∩ [1, x])| / x`.
- `exists_cmf_liminf_pos_of_ne`, `exists_diophApproxSet_density_zero_of_ne` (Lemma 4.1):
  Archimedean character `n ↦ n^{it}` witnessing zero density when `a ≠ c`.
- `exists_cmf_liminf_pos_of_eq_of_eq_val`, `exists_diophApproxSet_density_zero_of_eq_of_eq_val`
  (Lemma 4.2): Dirichlet characters witnessing zero density when `a = c`, `b ≠ d`,
  `v_p(a) > max(v_p(b), v_p(d))`, and `v_p(b) = v_p(d)`.
- `exists_cmf_liminf_pos_of_eq_of_ne_val` (Lemma 4.3): `p`-adic characters witnessing
  `liminf > 0` when `a = c`, `v_p(a) > max(v_p(b), v_p(d))`, and `v_p(b) ≠ v_p(d)`.
- `exists_diophApproxSet_density_zero_of_not_dvd_lcm`: combined necessity corollary.
- `lem_dio_2_1_2_1_counterexample`: counterexample for `(a, b, c, d) = (2, 1, 2, 1)` showing why
  `b ≠ d` is necessary in Lemma 4.2.

### `Papers/arxiv_2409_12936/DiophantineSufficiency.lean`
- `lowerAsymptoticDensity_diophApproxSet_pos_of_eq_mul_pred` and
  `lowerAsymptoticDensity_diophApproxSet_pos_of_dvd_lcm` (Section 5):
  pigeonhole coloring of bounded-interval cliques plus affine pushforward showing positive lower
  asymptotic density whenever `a ∣ lcm(b, d)`.
- `diophApproxSet_pos_lowerAsymptoticDensity_iff` (repaired Theorem 1.2 for fixed
  `r : ℕ+` under `a ≠ c ∨ b ≠ d`) and `diophApproxSet_pos_lowerAsymptoticDensity_iff_unconditional`:
  exact simultaneous Diophantine characterization.
- `diophApproxSet_2_1_2_1_counterexample`: counterexample for `(a, b, c, d) = (2, 1, 2, 1)` showing
  why `a ≠ c ∨ b ≠ d` is needed in Theorem 1.2.
- `liminf_sup_norm_sub_eq_zero_of_dvd_lcm`: Section 1 simultaneous Diophantine approximation
  corollary (Corollary 1.1).
- `lowerAsymptoticDensity_measurePreserving_inter_pos.{u}`: Section 1 remark proving positive lower
  asymptotic density of recurrence times `{n | μ (T (a*n+b) ⁻¹' B ∩ T (a*n+d) ⁻¹' B) > 0}` whenever
  `a ∣ lcm(b, d)`.

## Formalization Notes

This section documents the two missing non-degeneracy side conditions (`a ≠ c ∨ b ≠ d` in
Theorem 1.2 and `b ≠ d` in Lemma 4.2) and their verified counterexamples.

Source reference: Sun-Kai Leung and Christian Táfula, *"Multiplicative recurrence of Möbius
transformations"*, `ultimate.tex` (`arXiv:2409.12936v3`, source dated
2025-06-29, CC BY 4.0).

### 1. Missing non-degeneracy condition `a ≠ c ∨ b ≠ d` in Theorem 1.2

- **Location**: `ultimate.tex`, lines 311–319 (Theorem 1.2).
- **Source statement**: For `r, a, c ∈ ℕ` (positive integers) and `b, d ∈ ℤ`, the theorem states
  that for all `ε > 0` and all completely multiplicative functions `f₁, …, fᵣ : ℕ → S¹`, the set
  `{n ∈ ℕ | a * n + b, c * n + d > 0 and |f_j(a * n + b) - f_j(c * n + d)| < ε for all j}`
  has positive lower asymptotic density if and only if `a = c` and `a ∣ lcm(b, d)`.
- **Observation**: When `a = c` and `b = d`, the two linear forms coincide (`a * n + b = c * n + d`),
  so `|f_j(a * n + b) - f_j(c * n + d)| = 0 < ε` for every sufficiently large `n`. Thus the set is
  cofinite in `ℕ` and has asymptotic density `1 > 0` for all `f₁, …, fᵣ` and `ε > 0`, even when
  `a ∤ lcm(b, b) = |b|` (for example `a = c = 2`, `b = d = 1`, where `2 ∤ 1`).
- **Formalization**:
  - Counterexample verified in Lean: `diophApproxSet_2_1_2_1_counterexample` in
    `Papers/arxiv_2409_12936/DiophantineSufficiency.lean`.
  - Repaired equivalence for any fixed `r : ℕ+` under `a ≠ c ∨ b ≠ d`:
    `diophApproxSet_pos_lowerAsymptoticDensity_iff`.
  - Unconditional equivalence (`a = c ∧ (a ∣ lcm(b, d) ∨ b = d)`):
    `diophApproxSet_pos_lowerAsymptoticDensity_iff_unconditional`.

### 2. Missing condition `b ≠ d` in Lemma 4.2

- **Location**: `ultimate.tex`, lines 786–789 (Lemma 4.2).
- **Source statement**: Given `a ∈ ℕ`, `b, d ∈ ℤ`, and a prime `p` with
  `v_p(a) > max(v_p(b), v_p(d))` and `v_p(b) = v_p(d)`, the lemma states that there exists a
  completely multiplicative function `f : ℕ → S¹` such that
  `liminf_{n → ∞} |f(a * n + b) - f(a * n + d)| > 0`.
- **Observation**: When `b = d` (for example `a = 2`, `b = d = 1`, `p = 2`, which satisfies
  `v_2(2) = 1 > max(0, 0) = 0` and `v_2(1) = v_2(1) = 0`), `f(a * n + b) - f(a * n + d) = 0` for
  every `f` and every `n`, so the `liminf` is identically `0` (and in the proof, `B - D = 0` has no
  finite `p`-adic valuation `k = v_p(B - D)`).
- **Formalization**:
  - Counterexample verified in Lean: `lem_dio_2_1_2_1_counterexample` in
    `Papers/arxiv_2409_12936/DiophantineNecessity.lean`.
  - Repaired lemma: `exists_cmf_liminf_pos_of_eq_of_eq_val` (with explicit `hbd : b ≠ d`).

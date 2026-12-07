# General Mneimneh-type Binomial Sum involving Harmonic Numbers (`arXiv:2403.04107`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of *General Mneimneh-type Binomial Sum involving Harmonic Numbers* by Ende Pan and Ce Xu (`arXiv:2403.04107v2`, dated `2024-03-06`).

## Formalization Notes

This note documents three minor printed-statement discrepancies observed in the compiled manuscript `main.tex` (`arXiv:2403.04107v2`, dated `2024-03-06`), together with the counterexamples and amended formulations formalized in `Papers/arxiv_2403_04107/Errata.lean` and the main modules.

### 1. Lower summation index at $k = 0$ in the Stirling logarithmic power series (`main.tex:291`)

**Printed statement.** Subsection 2.1 writes
$$
\log^k(1 - x) = (-1)^k k! \sum_{n = 1}^{\infty} s(n, k) \frac{x^n}{n!} \qquad (x \in [-1, 1)).
$$

**Discrepancy.** Because $s(n, 0) = 0$ for all $n \ge 1$ while $s(0, 0) = 1$, starting the sum at $n = 1$ omits the constant term at $k = 0$ (which Subsection 2.2 explicitly pairs with $k = 0, 1, 2, \dots$), where $\log^0(1 - x) = 1$ while every summand for $n \ge 1$ vanishes. For $k \ge 1$, the $n = 0$ summand vanishes since $s(0, k) = 0$, so starting at $n = 1$ agrees for $k \ge 1$.

**Lean verification.**
- Counterexamples: `Papers.arxiv_2403_04107.not_tendsto_sum_stirlingFirst_log_pow_zero` (partial-sum limit) and `Papers.arxiv_2403_04107.not_hasSum_stirlingFirst_log_pow_zero` (`HasSum`) in `Errata.lean` refute the $n = 1$-starting series at $k = 0$ and the non-degenerate interior point $x = 1/2 \in [-1, 1)$.
- Amended forms: `Papers.arxiv_2403_04107.hasSum_stirlingFirst_log_pow` (`Defs.lean`, requiring $1 \le k$ and $\lvert x \rvert < 1$), `Papers.arxiv_2403_04107.tendsto_sum_stirlingFirst_log_pow` (`IntegralsAndSums.lean`, requiring $1 \le k$ on $x \in [-1, 1)$), `Papers.arxiv_2403_04107.hasSum_stirlingFirst_log_pow_from_zero` (`Errata.lean`, starting at $n = 0$ for all $k \in \mathbb{N}$ and $\lvert x \rvert < 1$), and `Papers.arxiv_2403_04107.tendsto_sum_stirlingFirst_log_pow_from_zero` (`IntegralsAndSums.lean`, starting at $n = 0$ for all $k \in \mathbb{N}$ on $x \in [-1, 1)$).

### 2. Variable typo `x^n` in equation (4.1) (`main.tex:467`)

**Printed statement.** In Section 4, setting $m = 1$ and replacing $x$ by $z$ in equation (2.10) (Lemma 2.2), the manuscript prints
$$
\int_0^z t^{n - 1} \log(1 - t)\,dt = \frac{1}{n} \left\{ x^n \log(1 - z) - \sum_{j=1}^n \frac{z^j}{j} - \log(1 - z) \right\}.
$$

**Discrepancy.** The printed term $x^n \log(1 - z)$ retains the un-substituted variable $x$ from Lemma 2.2 instead of $z^n \log(1 - z)$. (The next display at `main.tex:471` immediately writes $z^n$ as intended.)

**Lean verification.**
- Counterexample: `Papers.arxiv_2403_04107.not_integral_pow_mul_log_one_sub_printed_var` (`Errata.lean`) proves the literal printed formula is false at $x = 1, y = 1, z = 1/2, n = 1$ (satisfying Section 4's standing hypotheses $x / (x + y) > 0$ and $z < 1$).
- Amended form: `Papers.arxiv_2403_04107.integral_pow_mul_log_one_sub_one` (`PolylogMneimneh.lean`) formalizes the corrected identity with $z^n$.

### 3. Exponent typo $p^k (1 - p)^k$ in Genčev's identity (`main.tex:227, 516`)

**Printed statement.** At both `main.tex:227` and equation (5.2) (`main.tex:516`), Genčev's Mneimneh-type formula is written with the weight factor $p^k (1 - p)^k$ on the left-hand side:
$$
\sum_{k=0}^n \binom{n}{k} \left(\sum_{j=1}^k \frac{z^j}{j^r}\right) p^k (1 - p)^k
= \sum_{n \ge n_1 \ge \cdots \ge n_r \ge 1} \frac{(1 - p)^{n_1} \left(\left(1 + \frac{z p}{1 - p}\right)^{n_r} - 1\right)}{n_1 \cdots n_r}.
$$

**Discrepancy.** The binomial weight factor in the sum should be $p^k (1 - p)^{n - k}$ rather than $p^k (1 - p)^k$. In addition, the right-hand summation range in equation (5.2) drops one `≥` symbol (`n_1 ≥ ⋯ n_r ≥ 1`), meaning $n \ge n_1 \ge \cdots \ge n_r \ge 1$ (and at `main.tex:227` the inner denominator prints `j` rather than `j^r` while declaring `r ∈ ℕ` in the side condition).

**Lean verification.**
- Counterexamples: `Papers.arxiv_2403_04107.not_genchev_printed_exp` (inside $p \in (0, 1)$, at $n = 2, r = 1, p = 1/2, z = 1$, giving $19/32 \ne 7/8$) and `Papers.arxiv_2403_04107.not_genchev_printed_exp_p_two` (at $n = 1, r = 1, p = 2, z = 1$, giving $-2 \ne 2$) in `Errata.lean`.
- Amended forms: `Papers.arxiv_2403_04107.genchev_mneimneh_identity_poly` (for all $p, z \in \mathbb{R}$, $n \in \mathbb{N}$, $r \ge 1$) and `Papers.arxiv_2403_04107.genchev_mneimneh_identity` (for all $p \ne 1$, $z \in \mathbb{R}$, $n \in \mathbb{N}$, $r \ge 1$) in `HigherOrderMneimneh.lean`.

## Source & Attribution

- **Title**: *General Mneimneh-type Binomial Sum involving Harmonic Numbers*
- **Author(s)**: Ende Pan, Ce Xu
- **Copyright**: Copyright © 2024 Ende Pan, Ce Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04107 (`arXiv:2403.04107v2`, `main.tex`, dated `2024-03-06`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. Statements and proofs have been translated into Lean 4 and verified mechanically; minor statement discrepancies noted in [Formalization Notes](#formalization-notes) have been documented with counterexamples and repaired forms. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, theorem, corollary, identity, and open conjecture settlement in `main.tex` (lines 1–573) is formalized unconditionally inside `namespace Papers.arxiv_2403_04107` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems and no unproved conjecture assumptions.

Highlights:

- **Canonical objects and Section 2 preliminaries**: Exponential partial and complete Bell polynomials (`partialBellPoly`, `completeBellPoly`), harmonic Bell numbers (`harmonicBell`), alternating harmonic numbers (`altHarmonic`), multiple harmonic sums and star sums (`mhs`, `mhss`) together with convergence to classical multiple zeta values (`tendsto_mhs_multipleZeta`), weighted repeated-unit multiple harmonic star sums (`weightedMhssUnit`), unsigned Stirling numbers of the first kind (`Nat.stirlingFirst`), and all Section 2.1–2.3 generating functions, explicit evaluations, logarithmic integral formulas, and shifted antitone sum decompositions.
- **Theorem 1.1 and Conjecture 1.6 (Bell half)**: Proved under the source condition `x / (x + y) ≥ 0` (`theorem_mneimneh_bell_of_nonneg`) via the Section 3 logarithmic integral derivation, and then extended unconditionally via polynomial continuation to `theorem_mneimneh_bell_poly` (for all `x, y : ℝ`, `n : ℕ`, `p ≥ 1`, settling the `x + y = 0` boundary too) and `theorem_mneimneh_bell` (for all `x, y : ℝ` with `x + y ≠ 0`, `n : ℕ`, `p ≥ 1`), along with the `p = 1, 2` specializations (Mneimneh's identity, Campbell's identity, and the second-order harmonic Bell identity).
- **Theorem 1.3, Corollary 1.4, and Conjecture 1.6 (Power-sum half)**: Proved under `x / (x + y) ≥ 0` and `z < 1` (`theorem_mneimneh_pow_of_nonneg`) via Section 4 logarithmic integration, and extended unconditionally across all `x, y, z : ℝ` and `n : ℕ` (`theorem_mneimneh_pow`), yielding Corollary 1.4 (`corollary_mneimneh_altHarmonic`, `corollary_mneimneh_altHarmonic_case`) for arbitrary `x, y, p : ℝ`.
- **Corollary 1.5 and Section 5**: Both higher-order identities for $H_k^{(2)}$ and $H_k^2$ in denominator-free polynomial form (`corollary_mneimneh_genHarmonic_two_poly`, `corollary_mneimneh_harmonic_sq_poly`) and guarded rational form (`corollary_mneimneh_genHarmonic_two_eq`, `corollary_mneimneh_harmonic_sq_eq`), the Section 5 higher-order logarithmic integral identity (`sum_binom_mul_genHarmonic_succ_eq_integral`), and Genčev's generalization in both polynomial (`genchev_mneimneh_identity_poly`) and guarded (`genchev_mneimneh_identity`) forms.

## Module Overview

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_04107.lean` | Umbrella export | Publicly re-exports all six submodules |
| `Papers/arxiv_2403_04107/Defs.lean` | Section 1, Sections 2.1–2.2 | `partialBellPoly`, `completeBellPoly`, `harmonicBell`, `altHarmonic`, `mhs`, `mhss`, `tendsto_mhs_multipleZeta`, `weightedMhssUnit`, `hasSum_stirlingFirst_log_pow`, `mhss_replicate_one_eq_harmonicBell_div_factorial` |
| `Papers/arxiv_2403_04107/IntegralsAndSums.lean` | Section 2.3, Sections 3–5 helpers | `integral_zero_to_x_pow_mul_log_one_sub`, `integral_pow_mul_log_one_sub_eq_harmonicBell`, `sum_shifted_antitone_prod_eq`, `sum_Icc_alternating_choose_mul_choose`, `sum_Icc_harmonic_div_eq`, `integral_pow_mul_log_zero_one` |
| `Papers/arxiv_2403_04107/BellMneimneh.lean` | Section 1 (`p=1,2`), Section 3, Theorem 1.1, Conjecture 1.6 | `sum_binom_mul_harmonicBell_eq_integral`, `theorem_mneimneh_bell_of_nonneg`, `theorem_mneimneh_bell_poly`, `theorem_mneimneh_bell`, `mneimneh_identity`, `mneimneh_generalized_identity`, `mneimneh_bell_two_eq` |
| `Papers/arxiv_2403_04107/PolylogMneimneh.lean` | Section 4, Theorem 1.3, Corollary 1.4, Conjecture 1.6 | `integral_pow_mul_log_one_sub_one`, `sum_binom_mul_polylog_sum_eq_integral`, `theorem_mneimneh_pow_of_nonneg`, `theorem_mneimneh_pow`, `corollary_mneimneh_altHarmonic`, `corollary_mneimneh_altHarmonic_case` |
| `Papers/arxiv_2403_04107/HigherOrderMneimneh.lean` | Corollary 1.5, Section 5 (equations (5.1) and Genčev's (5.2)) | `sum_binom_mul_genHarmonic_succ_eq_integral`, `corollary_mneimneh_genHarmonic_two_poly`, `corollary_mneimneh_genHarmonic_two_eq`, `corollary_mneimneh_harmonic_sq_poly`, `corollary_mneimneh_harmonic_sq_eq`, `genchev_mneimneh_identity_poly`, `genchev_mneimneh_identity` |
| `Papers/arxiv_2403_04107/Errata.lean` | Source discrepancy counterexamples & repairs | `not_hasSum_stirlingFirst_log_pow_zero`, `hasSum_stirlingFirst_log_pow_from_zero`, `not_integral_pow_mul_log_one_sub_printed_var`, `not_genchev_printed_exp`, `not_genchev_printed_exp_p_two` |

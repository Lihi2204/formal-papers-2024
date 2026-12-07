# Goldbach Representations with Several Primes (`arXiv:2409.13368v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thi Thu Nguyen, *"Goldbach representations with several primes"*
(`arXiv:2409.13368v1`, `main.tex`; published in *Journal of Number
Theory*, 2026).

## Formalization Notes

All line citations below refer to the compiled LaTeX source `main.tex`
(`arXiv:2409.13368v1`). All Lean counterexamples and amended statements are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers/arxiv-2409.13368/OmegaBounds.lean`, `Papers/arxiv-2409.13368/PrimeProgressions.lean`, and
`Papers/arxiv-2409.13368/LandauPageProgressions.lean`.

### 1. Pointwise $\Omega(n^{k-1} \log \log n)$ Claim and `k ≥ 3` Scope of Theorem 3

- **Source location**: `main.tex`, Theorem 3
  (lines 633–636), lines 637–644, and Section 5 (line 1054).
- **Note**: Theorem 3 asserts
  $$S_k(X) = \frac{X^k}{k!} + H_k(X) + \Omega(X^{k-1} \log \log X)$$
  for every $k \ge 2$, and lines 637–644 and 1054 reduce this to proving the pointwise estimate
  $G_k(n) = \Omega(n^{k-1} \log \log n)$. While $G_2(n) = \Omega(n \log \log n)$ holds, for every
  $k \ge 3$ the Hardy–Littlewood singular series $\mathfrak{S}_k(n)$ is bounded above ($O_k(1)$)
  and unconditionally $G_k(n) \le C_k n^{k-1}$ for all $n \ge 1$. Consequently, for $k \ge 3$,
  $G_k(n) = o(n^{k-1} \log \log n)$, so the pointwise estimate asserted on lines 637 and 1054 does
  not hold and cannot deduce Theorem 3 when $k \ge 3$.
- **Lean counterexample**:
  - `Papers.arxiv_2409_13368.exists_goldbachWeight_le_of_three_le` (`PrimeProgressions.lean`,
    re-exported by `OmegaBounds.lean`): for all $k \ge 3$, there exists $C > 0$ such that
    $G_k(n) \le C n^{k-1}$ for all $n \ge 1$.
  - `Papers.arxiv_2409_13368.errata_k_ge_three_isLittleO` (`OmegaBounds.lean`): for all $k \ge 3$,
    `(fun n : ℕ ↦ goldbachWeight k n) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (k - 1) * Real.log (Real.log n))`.
- **Amended formalization**:
  - For $k = 2$, Theorem 3 is formalized unconditionally in
    `goldbachAverage_two_omega` and `goldbachAverage_two_omega_real` (`OmegaBounds.lean`).
  - For $k \ge 3$, the formalization proves both the sharp upper bound
    `exists_goldbachWeight_le_of_three_le` (`PrimeProgressions.lean`) and the
    Bhowmik–Schlage-Puchta lower bound $G_k(n) = \Omega_k(n^{k-1})$ (`exists_goldbachWeight_ge_pow`
    and `not_isLittleO_goldbachWeight_pow` in `OmegaBounds.lean`).

### 2. Primorial Modulus $q = \prod_{p < x,\, p \nmid q_1} p$ in Section 5

- **Source location**: `main.tex`, Section 5, lines
  1056–1059 and 1066–1077.
- **Note**: Line 1056 defines $q = \prod_{p < x,\, p \nmid q_1} p$ (the product over all
  primes up to $x$ rather than up to a polylogarithmic bound in $x$ as in Bhowmik–Schlage-Puchta,
  Nagoya Math. J. 200 (2010), Lemma 4) and applies the progression lower bound
  $\psi(2x, q, a) \ge x / (2 \varphi(q))$ for $(a, q) = 1$ (line 1058), followed by
  $\sum_{n \le 2kx,\, q \mid n} G_k(n) \ge x^k / (2^k \varphi(q))$ (line 1068). Because
  $\sum_{p < x} \log p \sim x$, when $q_1 = 1$ (no exceptional modulus, consistent with GRH), the
  modulus $q = \prod_{p < x} p = \exp((1 + o(1))x)$ exceeds $2kx + 1$ for all sufficiently large
  $x$. Hence:
  1. The progression $\psi(2x, q, q - 1)$ at the coprime residue $a = q - 1$ vanishes completely
     while $x / (2 \varphi(q)) > 0$.
  2. The sum $\sum_{1 \le n \le 2kx,\, q \mid n} G_k(n)$ is an empty sum equal to $0$ while
     $x^k / (2^k \varphi(q)) > 0$.
  (In addition, line 1056 defines $q_1$ as "the exceptional modulus up to $q$" while $q$ depends
  on $q_1$, and removing all prime divisors $p_1 \mid q_1$ in line 1076 rather than a single
  prime factor would reduce $q/\varphi(q)$ by $\varphi(q_1)/q_1$ unless $q_1$ is bounded.)
- **Lean counterexamples**:
  - `Papers.arxiv_2409_13368.errata_line_1058_empty_multiples` (`OmegaBounds.lean`): for every
    $k \ge 1$ and large $x$, with $q = \mathrm{primorial}(\lfloor x \rfloor)$, $2kx < q$ and
    $\sum_{1 \le n \le 2kx,\, q \mid n} G_k(n) = 0 < x^k / (2^k \varphi(q))$.
  - `Papers.arxiv_2409_13368.errata_line_1058_psiMod_zero` (`OmegaBounds.lean`): for large $x$,
    with $q = \mathrm{primorial}(\lfloor x \rfloor)$, $2x + 1 < q$, $\gcd(q - 1, q) = 1$, and
    $\psi(2x, q, q - 1) = 0 < x / (2 \varphi(q))$.
  - `Papers.arxiv_2409_13368.errata_line_1058_primesLT_empty` (`OmegaBounds.lean`): the same
    counterexamples verbatim for $q = \prod_{p < x} p$.
- **Amended formalization**: `LandauPageProgressions.lean`
  (`exists_page_primorial_psiMod_lower_bound`) constructs $q$ using primes below a subexponential
  Landau–Page cutoff (removing at most one prime divisor of any exceptional modulus $q_1$ below
  $\exp(c_1 \sqrt{\log x})$), yielding $q \le x$, $q / \varphi(q) \ge c \log \log x$, and
  $\psi(2x, q, a) \ge x / (2 \varphi(q))$ for all $(a, q) = 1$.

### 3. Parity Obstruction for Arbitrary $(b, q) = 1$ in Line 1062

- **Source location**: `main.tex`, Section 5, lines
  1060–1065.
- **Note**: For an arbitrary integer $b$ coprime to $q$, line 1062 asserts
  $$\sum_{\substack{n \le 4x \\ n \equiv b \pmod q}} G_2(n)
    \ge \sum_{(a, q) = 1} \psi(2x, q, a) \, \psi(2x, q, b - a)
    \ge \frac{x^2}{4 \varphi(q)},$$
  applying the lower bound from line 1058 to the residue $b - a$. Whenever $q$ is even ($2 \mid q$,
  which holds for the primorial modulus whenever $2 \nmid q_1$), $(a, q) = 1$ and $(b, q) = 1$
  both force $a$ and $b$ to be odd, so $b - a$ is even and never coprime to $q$. Moreover, the
  outer inequality itself fails for even $q$ and odd $b$: taking $q = 6$ and $b = 1$ ($\gcd(1, 6) = 1$),
  every $n \equiv 1 \pmod 6$ is odd, so every nonzero summand in $G_2(n)$ uses a power of $2$,
  giving $G_2(n) \le 6 (\log n)^3$ and $\sum_{1 \le n \le 4x,\, n \equiv 1 (6)} G_2(n) < x^2 / (4 \varphi(6))$
  for all large $x$.
- **Lean counterexamples**:
  - `Papers.arxiv_2409_13368.errata_line_1062_not_coprime_sub` and
    `errata_line_1062_not_coprime_mod_sub` (`OmegaBounds.lean`): whenever $2 \mid q$,
    $\gcd(b, q) = 1$, and $\gcd(a, q) = 1$, both $b - a$ (when $a \le b$) and the residue of
    $b - a$ modulo $q$ fail to be coprime to $q$.
  - `Papers.arxiv_2409_13368.errata_line_1062_parity_obstruction` (`OmegaBounds.lean`): for
    $q = 6$ and $b = 1$ (represented by $7$), no $a \in \{0, \dots, 5\}$ satisfies
    $\gcd(a, 6) = 1 \wedge \gcd(7 - a, 6) = 1$, so the coprime-paired sub-sum
    $\sum_{\gcd(a, 6) = 1,\, \gcd(7 - a, 6) = 1} \psi(2x, 6, a) \, \psi(2x, 6, 7 - a)$ vanishes
    for all $x \ge 2$ (showing the line-1058 lower bound for coprime residues cannot be applied
    to $b - a$) while $x^2 / (4 \varphi(6)) > 0$.
  - `Papers.arxiv_2409_13368.errata_line_1062_sum_G2_lt` (`OmegaBounds.lean`): refutes the
    literal outer inequality in line 1062 by proving for $q = 6$ and $b = 1$ that
    $\sum_{1 \le n \le 4x,\, n \equiv 1 (6)} G_2(n) < x^2 / (4 \varphi(6))$ for all $x \ge 2^{33}$.
- **Amended formalization**: `sum_goldbachWeight_two_dvd_ge` and
  `exists_goldbachWeight_two_ge_log_log` (`OmegaBounds.lean`) specialize directly to multiples of
  $q$ ($b = q \equiv 0 \pmod q$), pairing complementary coprime residue classes $a$ and $q - a$
  (where $\gcd(q - a, q) = 1$ whenever $\gcd(a, q) = 1$).

## Source & Attribution

- **Title**: *Goldbach representations with several primes*
- **Author(s)**: Thi Thu Nguyen
- **Copyright**: Copyright © 2026 Thi Thu Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.13368 (`arXiv:2409.13368v1`); DOI: https://doi.org/10.1016/j.jnt.2025.07.008; Journal of Number Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

- All declarations reside inside `namespace Papers.arxiv_2409_13368` and are proved under
  standard Lean axioms (with `RiemannHypothesis` passed explicitly as a `Prop` hypothesis where
  assumed in Section 2).
- **Formalized results**:
  - **Theorems 1 and 2** (Section 2): under `RiemannHypothesis`,
    `S_k(X) = X^k / k! + H_k(X) + O_k(X^{k - 1} (\log X)^3)` for all `k ≥ 2` and `X ≥ k`
    (`goldbachAverage_eq_asymptotic_rh`), and the `k = 2` specialization for `X ≥ 2`
    (`goldbachAverage_two_eq_asymptotic_rh`).
  - **Theorem 5 (Quasi-Riemann Hypothesis)** (Section 3): if `0 < δ < 1` and
    `S_k(X) = X^k / k! + O_k(X^{k - δ})`, then every nontrivial zero `ρ` of `ζ` satisfies
    `Re(ρ) < 1` (`quasi_riemann_hypothesis` and `quasi_riemann_hypothesis_nontrivial`), with
    explicit zero-free strip `Re(ρ) ≤ 1 - δ / (2 (k + 1))` when `0 < Re(ρ)`.
  - **Granville's formula (24) and Theorem 4** (Section 4): unconditional
    asymptotic formula for `S_k(X)` in terms of `B = sup {Re(ρ)}`
    (`exists_abs_goldbachAverage_sub_granville_le`) and the equivalence between
    `RiemannHypothesis` and `S_k(X) = X^k / k! + O_k(X^{k - 1/2 + ε})` for every `ε > 0`
    (`riemannHypothesis_iff_goldbachAverage`).
  - **Theorem 3 (`k = 2`) and sharp bounds (`k ≥ 3`)** (Section 5): unconditional
    proof of `G_2(n) = Ω(n \log\log n)` (`not_isLittleO_goldbachWeight_two`) and
    Theorem 3 for `k = 2` (`goldbachAverage_two_omega`,
    `goldbachAverage_two_omega_real`). For `k ≥ 3`, the Section 5 claim
    `G_k(n) = Ω(n^{k - 1} \log\log n)` does not hold (`errata_k_ge_three_isLittleO`), so the
    formalization proves the tight pointwise upper bound `G_k(n) ≤ C_k n^{k - 1}`
    (`exists_goldbachWeight_le_of_three_le`) and the Bhowmik–Schlage-Puchta lower bound
    `G_k(n) = Ω_k(n^{k - 1})` (`exists_goldbachWeight_ge_pow`); see `## Formalization Notes` for full
    details and counterexamples.

## Section-to-Module Map

| Source section | Module | Main declarations |
|:--- |:--- |:--- |
| §1 (Definitions) | `Defs.lean` | `goldbachWeight`, `singularSeries`, `goldbachAverage`, `goldbachError`, `goldbachZeroSum`, `psiIterated`, `goldbachIterated`, `expSumCentered`, `dirichletKernel`, `intervalMean`, `zetaZeroSup`, `zetaZeroCoeff`, `goldbachDirichletSeries`, `norm_expSumCentered_le` (Lemma 5), `half_le_zetaZeroSup`, `zetaZeroSup_le_one` |
| §2.3 (Short-interval variance) | `ShortIntervalPerronSq.lean`, `ShortIntervalGallagher.lean`, `ShortIntervalZeroMoments.lean`, `ShortIntervalDyadic.lean`, `ShortIntervalMean.lean` | `exists_psi_truncated_explicit_formula_interval`, `integral_norm_expSumCentered_sq_le`, `norm_dirichletKernel_le`, `exists_integral_shortIntervalCenteredSum_dyadic_le`, `exists_short_interval_psi_l2_rh`, `exists_intervalMean_expSumCentered_sq_le_rh` (Lemma 4), `exists_norm_intervalMean_circle_integral_le_rh` ((8)), `exists_norm_intervalMean_circle_integral_le_general` |
| §2 (Inclusion-exclusion & Cesàro) | `CesaroPerron.lean`, `CesaroDecomposition.lean`, `MainAsymptotic.lean` | `goldbachAverage_eq_circle_decomp` ((2)), `exists_abs_subGoldbachSum_sub_le` ((11)), `exists_abs_goldbachZeroSum_natCast_sub_le`, `goldbachAverage_eq_asymptotic_rh` (Theorem 2), `goldbachAverage_two_eq_asymptotic_rh` (Theorem 1), `goldbachAverage_sub_main_le_of_rh` |
| §3 (Quasi-Riemann Hypothesis) | `QuasiRiemannSeries.lean`, `QuasiRiemann.lean` | `vonMangoldtSeries`, `tsum_natCast_pow_mul_pow_sub` (Lemma 1), `vonMangoldtSeries_sub_inv_bound_on_majorArc` ((21)), `chebyshevPsi_sub_eq_circleIntegral` ((22)), `majorArc_integral_bound`, `minorArc_integral_bound`, `quasi_riemann_hypothesis` (Theorem 5) |
| §4 (RH equivalence) | `GranvilleFormula.lean`, `RiemannEquivalence.lean` | `exists_abs_goldbachAverage_sub_granville_le` (Granville (24)), `goldbachDirichletSeries_meromorphic_decomp`, `abscissa_analytic_eq_of_zetaZeroSup_lt_one` ((25)), `quasi_riemann_hypothesis_nontrivial` (Theorem 5), `riemannHypothesis_iff_goldbachAverage` (Theorem 4), `goldbachWeight_two_four`, `goldbachAverage_two_four_pos`, `goldbachAverage_three_six_pos` |
| §5 (Omega bounds & §5 formalization notes) | `PrimeProgressions.lean`, `LandauPageProgressions.lean`, `OmegaBounds.lean` | `exists_primorial_psiMod_lower_bound`, `exists_page_primorial_psiMod_lower_bound`, `exists_goldbachWeight_two_le`, `exists_goldbachWeight_three_le`, `exists_goldbachWeight_le_of_three_le`, `sum_goldbachWeight_two_dvd_ge`, `exists_goldbachWeight_two_ge_log_log`, `not_isLittleO_goldbachWeight_two`, `not_isLittleO_goldbachAverage_sub_of_not_isLittleO_weight`, `goldbachAverage_two_omega` (Theorem 3, `k = 2`), `exists_goldbachWeight_ge_pow`, `errata_k_ge_three_isLittleO`, `errata_line_1058_psiMod_zero`, `errata_line_1062_sum_G2_lt` |

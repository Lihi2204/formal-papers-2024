# Omega Theorems for Logarithmic Derivatives of Zeta and $L$-Functions Near the $1$-Line (`arXiv:2404.17250v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhonghua Li and Shengbo Zhao, *Omega Theorems for Logarithmic Derivatives
of Zeta and $L$-Functions Near the $1$-Line* (`arXiv:2404.17250v1`, `PNMLB.tex`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`PNMLB.tex` (`arXiv:2404.17250v1`) of Zhonghua Li and Shengbo Zhao,
*Omega Theorems for Logarithmic Derivatives of Zeta and $L$-Functions Near the $1$-Line*,
together with the corresponding Lean counterexamples and amended statements in
`Papers/arxiv_2404_17250/`.

### 1. Resonator Prime-Weight Asymptotic in Sections 3 and 5 (Eqs. (3.3), (3.13), and (5.10))

- **Compiled source location (`arXiv:2404.17250v1`)**:
  `PNMLB.tex`, Section 3 (Proof of Theorem 1.1), Eq. (3.3) (lines 336–343), lines 433–443, and
  Eq. (3.13) (line 446); and the parallel argument in Section 5 (Proof of Theorem 1.3), line 563
  and Eqs. (5.9)–(5.10) (lines 631–637).
- **Description of discrepancy**:
  In Eq. (3.3), the resonator prime weights are defined for primes $p \le X = \kappa \log T \log_2 T$
  at $\sigma_A = 1 - A / \log_2 T$ by the constant step weight
  $$r(p) = 1 - X^{\sigma_A - 1} = 1 - e^{-A} + O\!\left(\frac{\log_3 T}{\log_2 T}\right).$$
  On line 436, partial summation of $\sum_{p \le X} (\log p) p^{-\sigma_A}$ omits the lower-endpoint
  contribution $-(1 - \sigma_A)^{-1}$ from $\int_2^X t^{-\sigma_A}\,dt = (X^{1 - \sigma_A} - 2^{1 - \sigma_A}) / (1 - \sigma_A)$,
  writing $(1 - \sigma_A)^{-1} X^{1 - \sigma_A}$ in place of $(1 - \sigma_A)^{-1}(X^{1 - \sigma_A} - 1)$.
  Because
  $$\sum_{p \le X} \frac{\log p}{p^{\sigma_A}} = \frac{X^{1 - \sigma_A} - 1}{1 - \sigma_A} + O(\log_3 T) = \frac{e^A - 1}{A} \log_2 T + O(\log_3 T)$$
  already incorporates the $-1$ inside $e^A - 1$, multiplying by the constant factor
  $r(p) = 1 - X^{\sigma_A - 1}$ yields
  $$\sum_{p \le X} \frac{\log p}{p^{\sigma_A}} r(p) = \frac{(e^A - 1)(1 - e^{-A})}{A} \log_2 T + O(\log_3 T),$$
  whose leading coefficient $\frac{(e^A - 1)(1 - e^{-A})}{A}$ is strictly smaller than
  $\frac{e^A - 1}{A}$ for every $A > 0$.
- **Lean counterexample**:
  In `Papers/arxiv_2404_17250/Resonator.lean`, `paperStepResonatorPrimeWeight X σ p` defines the
  paper's unadjusted weight $1 - X^{\sigma - 1}$ for $p \le X$ ($0$ otherwise):
  - `exists_abs_sum_prime_paperStepResonatorPrimeWeight_sub_le` proves that for every $A > 0$ and
    $\kappa > 0$,
    $$\sum_{p \le X} \frac{\log p}{p^{\sigma_A}} r_{\mathrm{step}}(p) = \frac{(e^A - 1)(1 - e^{-A})}{A} \log_2 T + O(\log_3 T).$$
  - `not_eventually_sum_prime_paperStepResonatorPrimeWeight_ge` proves that for every $A > 0$,
    $\kappa > 0$, and $C \in \mathbb{R}$, the inequality
    $$\sum_{p \le X} \frac{\log p}{p^{\sigma_A}} r_{\mathrm{step}}(p) \ge \frac{e^A - 1}{A} \log_2 T - C \frac{\log_2 T}{\log_3 T}$$
    fails to hold eventually as $T \to \infty$.
- **Formalized statement**:
  Replacing the constant weight $1 - X^{\sigma_A - 1}$ on primes $p \le X$ with the standard smooth
  Dirichlet-resonator prime weight $r(p) = 1 - p / X$ (`nearOneResonatorCoeff` in
  `Papers/arxiv_2404_17250/Resonator.lean`) preserves both the finite Euler product upper bound
  $\log \sum_{n \ge 1} r(n) \le X / \log X + O(X / (\log X)^2)$ (`exists_log_tsum_nearOneResonatorCoeff_le`)
  and the full main term
  $$\sum_{p \le X} \frac{\log p}{p^{\sigma_A}} r(p) = \frac{e^A - 1}{A} \log_2 T + O(\log_3 T)$$
  (`exists_abs_sum_prime_nearOneResonatorCoeff_sub_le`), restoring Theorems 1.1, 1.2, 1.3, and 1.4
  with the exact constant $(e^A - 1) / A$.

### 2. Omitted $(|\xi| + 2)$ Factor / Height Restriction in Lemma 2.2 (Section 2)

- **Compiled source location (`arXiv:2404.17250v1`)**:
  `PNMLB.tex`, Section 2 (Preliminary Lemmas), Lemma 2.2 (lines 294–309; specifically line 297
  `Y \ge 3`, line 300, line 303, and line 307).
- **Description of discrepancy**:
  In line 307, the proof applies `[Koukoulopoulos2019, Lemma 11.4]` along $\sigma_A + i\xi$
  ($\xi \in [t - Y, t + Y]$, $|t| \le 3q$) and writes $O(\log q)$ in place of
  $O(\log(q(|\xi| + 2)))$ (hence $O(\log(q(Y + 4)))$). Without an upper bound on $Y$ relative to $q$
  (such as $Y \le 3q$ or $Y \le q^C$), the literal $O(\log q / (\sigma_A - \sigma_0))$ bound of Part 1
  fails as $Y \to \infty$: for fixed $q = 3$, nonprincipal $\chi \pmod 3$, $A = \frac{1}{4}\log_2 3$
  (so $\sigma_A(3) = 3/4$), $\sigma_0 = 1/2$, and $t = 0$, taking $Y = |\xi| + 3$ gives an unbounded
  logarithmic derivative $\|(L'/L)(3/4 + i\xi, \chi)\|$ as $|\xi| \to \infty$ whenever
  `IsZeroFreeRectDirichlet χ (1/2) 0 Y` holds for all $Y \ge 3$ (e.g., under $\chi.\mathrm{RiemannHypothesis}$
  or $\mathrm{GeneralizedRiemannHypothesis}$).
- **Joint non-vacuity and Lean counterexample**:
  - `exists_lemma2_2_nonvacuous` (`Papers/arxiv_2404_17250/ApproxLogDeriv.lean`) proves
    unconditionally (under standard Lean axioms only) that all standing and local hypotheses of
    Lemma 2.2 (including $Y \le 3q$ and `IsZeroFreeRectDirichlet`) are jointly inhabited.
  - `not_exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_riemannHypothesis` and
    `not_exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_generalizedRiemannHypothesis`
    (`Papers/arxiv_2404_17250/ApproxLogDerivErratum.lean`, using `DirichletLineResonator.lean`)
    formally refute the literal unrestricted $O(\log q / (\sigma_A(q) - \sigma_0))$ Part 1 bound of
    `PNMLB.tex:300` via a Gaussian-smoothed prime resonator and contour shift from $\mathrm{Re}(w) = 3/4$
    to $\mathrm{Re}(w) = 2$. Both disproofs run strictly under standard Lean axioms (`propext`,
    `Classical.choice`, `Quot.sound`) with zero conjecture/megatheorem axioms, taking
    `(hRH : χ.RiemannHypothesis)` (respectively `(hGRH : GeneralizedRiemannHypothesis)`) explicitly as
    a `Prop` hypothesis rather than claiming an unconditional disproof of the zero-free-rectangle
    quantification.
- **Formalized statement**:
  - Unrestricted height $Y \ge 3$: `exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect`
    (`ApproxLogDeriv.lean`) and `exists_norm_logDeriv_LFunction_add_truncVonMangoldtTwistSum_le`
    (`ApproxLogDerivDirichlet.lean`) keep all compiled hypotheses of Lemma 2.2 verbatim (without
    adding $Y \le 3q$) and prove the bound with $\log(q(Y + 4))$.
  - Polynomial-height specialization ($Y \le 3q$):
    `exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_le` (`ApproxLogDeriv.lean`) and
    `exists_norm_logDeriv_LFunction_add_truncVonMangoldtTwistSum_le_of_le`
    (`ApproxLogDerivDirichlet.lean`) recover the paper's exact $\log q$ bound when $Y \le 3q$.
    Sections 5 and 6 apply Lemma 2.2 only at $Y = (\log q)^{20/\varepsilon} \le 3q$, so Theorems 1.3
    and 1.4 hold unmodified.

### 3. Typographical Variable Names in Section 6 (Proof of Theorem 1.4)

- **Compiled source location (`arXiv:2404.17250v1`)**:
  `PNMLB.tex`, Section 6 (Proof of Theorem 1.4), lines 689 and 713.
- **Description**:
  - On line 689, the threshold in the definition of $Z_x$ is written
    $\widetilde{J_x} - (\log T)^{-E}$ instead of $\widetilde{J_x} - (\log q)^{-E}$ (matching line 676).
  - On line 713, the intermediate bound $\#W_x \ge q^{1 - (1 - \beta) e^{-x} + o(1)}$ retains the
    $(1 - \beta)$ factor from Section 4 (line 532), whereas $\kappa = \frac{1}{2A}\exp(-x + (\log q)^{-E} + f(q))$
    on line 669 has no $(1 - \beta)$ factor, giving $\#W_x \ge q^{1 - e^{-x} + o(1)}$ as stated in
    Theorem 1.4 (line 219).
- **Resolution in formalization**:
  Both expressions use the modulus $q$ and the exponent $1 - e^{-x} - \varepsilon$ in
  `largeLogDerivFinset` (`Papers/arxiv_2404_17250/Defs.lean`),
  `card_largeLogDerivFinset_ge_of_generalizedRiemannHypothesis`
  (`Papers/arxiv_2404_17250/DirichletExtremeCount.lean`), and
  `card_largeLogDerivFinset_ge` (`Papers/arxiv_2404_17250/DirichletExtremeHeadline.lean`).

## Source & Attribution

- **Title**: *Omega Theorems for Logarithmic Derivatives of Zeta and $L$-functions Near the 1-line*
- **Author(s)**: Zhonghua Li, Shengbo Zhao
- **Copyright**: Copyright © 2024 Zhonghua Li, Shengbo Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.17250 (`arXiv:2404.17250v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All unconditional results in this formalization—specifically Lemma 2.1, the amended Lemma 2.2,
Theorem 1.1, and Theorem 1.3, together with all zero-density, Perron-shift, contour-integration,
and resonator-moment arguments in Sections 2, 3, and 5—are proved in Lean 4 under standard Lean
axioms.

The conditional extreme-value bounds—Theorem 1.2 (Section 4) and Theorem 1.4 (Section 6)—as well
as the zero-free rectangle helpers (`isZeroFreeRectZeta_*`, `isZeroFreeRectDirichlet_*`) are
proved in two forms:
1. Conditional forms under standard Lean axioms with explicit `(hRH : RiemannHypothesis)` or
   `(hGRH : GeneralizedRiemannHypothesis)` hypotheses (`Defs`, `ZetaExtremeMeasure`,
   `DirichletExtremeCount`).
2. Headline forms (`ZetaExtremeHeadline`, `DirichletExtremeHeadline`) that discharge those
   hypotheses via classical `RH` (`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`) or Dirichlet `GRH`
   (`PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`); see
   `## Conditional Axiom Dependencies (RH / GRH)`.

Two mathematical discrepancies in the source preprint are formalized with explicit counterexamples
and amended statements under standard Lean axioms; see `## Formalization Notes`:
1. In Sections 3 and 5 (Eq. (3.3)), the constant resonator prime weight $r(p) = 1 - X^{\sigma_A - 1}$
   yields $(e^A - 1)(1 - e^{-A}) / A \cdot \log_2 T$ rather than $(e^A - 1) / A \cdot \log_2 T$;
   repaired via the smooth completely multiplicative weight $r(p) = 1 - p / X$ (`Resonator`).
2. In Section 2, Lemma 2.2 (`PNMLB.tex:307`) omits the $(|\xi| + 2)$ factor
   inside $\log(q(|\xi| + 2))$ when citing `[Koukoulopoulos2019, Lemma 11.4]`. We prove the
   unrestricted $\log(q(Y + 4))$ version (`ApproxLogDeriv`, `ApproxLogDerivDirichlet`), recover the
   exact $\log q$ version under $Y \le 3q$ (used in Sections 5 and 6), verify unconditional joint
   non-vacuity (`exists_lemma2_2_nonvacuous`), and disprove the literal unrestricted $\log q$ Part 1
   statement under explicit `(hRH : χ.RiemannHypothesis)` or `(hGRH : GeneralizedRiemannHypothesis)`
   under standard Lean axioms (`ApproxLogDerivErratum`).

## Conditional Axiom Dependencies (RH / GRH)

- `Papers.arxiv_2404_17250.volume_largeLogDerivSet_ge` (unconditionalized from `Papers.arxiv_2404_17250.volume_largeLogDerivSet_ge_of_riemannHypothesis` via `RH`) — Theorem 1.2 (`PNMLB.tex:199`): `"Assuming RH."`
- `Papers.arxiv_2404_17250.card_largeLogDerivFinset_ge` (unconditionalized from `Papers.arxiv_2404_17250.card_largeLogDerivFinset_ge_of_generalizedRiemannHypothesis` via `Dirichlet GRH`) — Theorem 1.4 (`PNMLB.tex:216`): `"Assuming GRH."`
- `Papers.arxiv_2404_17250.isZeroFreeRectZeta` (unconditionalized from `Papers.arxiv_2404_17250.isZeroFreeRectZeta_of_riemannHypothesis` via `RH`) — Section 4, Eq. (4.1) (`PNMLB.tex:478`): `"Assuming RH, we can neglect the contribution from $\mathcal{B} \left(T\right),$"`
- `Papers.arxiv_2404_17250.isZeroFreeRectDirichlet` (unconditionalized from `Papers.arxiv_2404_17250.isZeroFreeRectDirichlet_of_riemannHypothesis` via `Dirichlet GRH`) — Section 6, Eq. (6.1) (`PNMLB.tex:649`): `"Assuming GRH, we can neglect the contribution from $B_q,$"`

## Main Formalized Results

| Source Result | Lean Declaration(s) | Module | Hypotheses |
|:--- |:--- |:--- |:--- |
| Lemma 2.1, Part 1 | `exists_norm_logDeriv_riemannZeta_le_of_isZeroFreeRect` | `ApproxLogDeriv` | Unconditional (standard Lean axioms) |
| Lemma 2.1, Part 2 | `exists_norm_logDeriv_riemannZeta_add_truncVonMangoldtSum_le` | `ApproxLogDeriv` | Unconditional (standard Lean axioms) |
| Lemma 2.2, Part 1 (repaired + `Y ≤ 3q` + non-vacuity) | `exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect`, `exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_le`, `exists_lemma2_2_nonvacuous` | `ApproxLogDeriv` | Unconditional (standard Lean axioms) |
| Lemma 2.2, Part 1 literal disproof | `not_exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_riemannHypothesis`, `not_exists_norm_logDeriv_LFunction_le_of_isZeroFreeRect_of_generalizedRiemannHypothesis` | `ApproxLogDerivErratum` | Explicit `χ.RiemannHypothesis` / `GeneralizedRiemannHypothesis` (`0` conjecture axioms) |
| Lemma 2.2, Part 2 (repaired + `Y ≤ 3q`) | `exists_norm_logDeriv_LFunction_add_truncVonMangoldtTwistSum_le`, `exists_norm_logDeriv_LFunction_add_truncVonMangoldtTwistSum_le_of_le` | `ApproxLogDerivDirichlet` | Unconditional (standard Lean axioms) |
| Theorem 1.1 | `exists_neg_re_logDeriv_riemannZeta_ge_near_one`, `sSup_neg_re_logDeriv_riemannZeta_ge_near_one`, `exists_norm_logDeriv_riemannZeta_ge_near_one` | `ZetaNearOneOmega` | Unconditional (standard Lean axioms) |
| Theorem 1.2, conditional | `volume_largeLogDerivSet_ge_of_riemannHypothesis` | `ZetaExtremeMeasure` | Explicit `(hRH : RiemannHypothesis)` under standard Lean axioms |
| Theorem 1.2, headline | `volume_largeLogDerivSet_ge` | `ZetaExtremeHeadline` | Registered classical `RH` megatheorem (`PaperLib.RiemannZeta.re_eq_half_of_eq_zero`) |
| Theorem 1.3 | `exists_neg_re_logDeriv_LFunction_ge_near_one`, `sup'_neg_re_logDeriv_LFunction_ge_near_one`, `sup'_norm_logDeriv_LFunction_ge_near_one` | `DirichletNearOneOmega` | Unconditional (standard Lean axioms) |
| Theorem 1.4, conditional | `card_largeLogDerivFinset_ge_of_generalizedRiemannHypothesis` | `DirichletExtremeCount` | Explicit `(hGRH : GeneralizedRiemannHypothesis)` under standard Lean axioms |
| Theorem 1.4, headline | `card_largeLogDerivFinset_ge` | `DirichletExtremeHeadline` | Registered Dirichlet `GRH` megatheorem (`PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`) |

## Module Structure

All modules live under [`Papers/arxiv_2404_17250/`](Papers/arxiv_2404_17250/):

- [`Defs.lean`](Papers/arxiv_2404_17250/Defs.lean): Iterated logarithms (`iterLog2`, `iterLog3`), near-$1$-line abscissae (`sigmaNearOneZeta`, `sigmaNearOneDirichlet`), zero-free rectangle predicates (`IsZeroFreeRectZeta`, `IsZeroFreeRectDirichlet`), truncated von Mangoldt sums (`truncVonMangoldtSum`, `truncVonMangoldtTwistSum`), extreme-value sets (`largeLogDerivSet`, `largeLogDerivFinset`), and unconditional `BddAbove` regularity for $-\mathrm{Re}(\zeta'/\zeta(\sigma + it))$ on compact vertical intervals (`bddAbove_neg_re_logDeriv_riemannZeta_image_Icc`).
- [`Resonator.lean`](Papers/arxiv_2404_17250/Resonator.lean): Completely multiplicative near-$1$-line resonator coefficients (`nearOneResonatorCoeff`), complex resonators (`nearOneResonatorZeta`, `nearOneResonatorDirichlet`), finite Euler product upper bounds (`exists_log_tsum_nearOneResonatorCoeff_le`), prime-sum asymptotics (`exists_abs_sum_prime_nearOneResonatorCoeff_sub_le`), and analysis of the paper's unadjusted step weight (`paperStepResonatorPrimeWeight`, `not_eventually_sum_prime_paperStepResonatorPrimeWeight_ge`).
- [`DirichletPolylogZeroDensity.lean`](Papers/arxiv_2404_17250/DirichletPolylogZeroDensity.lean): Unconditional arbitrary-height and polylogarithmic zero-density bounds for primitive and fixed-modulus nonprincipal Dirichlet $L$-functions (`exists_card_exceptionalCharsMod_polylog_le`).
- [`ShiftedPerron.lean`](Papers/arxiv_2404_17250/ShiftedPerron.lean): Uniform shifted truncated Perron approximation for `-L'/L` and `-ζ'/ζ` (`exists_shifted_perron_vonMangoldt_le`).
- [`ContourShiftBounds.lean`](Papers/arxiv_2404_17250/ContourShiftBounds.lean): Rectangular Cauchy residue shift across $w = 0$ (`rect_contour_shift_simple_pole`) and contour-edge integral estimates (`norm_rect_contour_shift_edges_le`).
- [`ApproxLogDeriv.lean`](Papers/arxiv_2404_17250/ApproxLogDeriv.lean): Vertical-strip bounds and Perron approximation for `-ζ'/ζ` (Lemma 2.1), unrestricted $\log(q(Y + 4))$ and $Y \le 3q$ vertical-strip bounds for `-L'/L` (Lemma 2.2, Part 1), and unconditional joint non-vacuity (`exists_lemma2_2_nonvacuous`).
- [`ApproxLogDerivDirichlet.lean`](Papers/arxiv_2404_17250/ApproxLogDerivDirichlet.lean): Unrestricted $\log(q(Y + 4))$ and $Y \le 3q$ twisted truncated von Mangoldt Perron approximations for `-L'/L` (Lemma 2.2, Part 2).
- [`ZetaResonatorMoments.lean`](Papers/arxiv_2404_17250/ZetaResonatorMoments.lean): Gaussian window $\Phi(t) = e^{-t^2 / 2}$, Fourier transform (`integral_gaussianWindow_fourier`), resonator moments $M_1, M_2, I_1, I_2$, diagonal and prime-shift lower bounds, tail truncation, and interval averaging.
- [`DirichletLineResonator.lean`](Papers/arxiv_2404_17250/DirichletLineResonator.lean): Gaussian-smoothed prime resonator and rectangular contour shift from $\mathrm{Re}(w) = 3/4$ to $\mathrm{Re}(w) = 2$ for $-L'/L$ modulo $3$.
- [`ApproxLogDerivErratum.lean`](Papers/arxiv_2404_17250/ApproxLogDerivErratum.lean): Formal $0$-axiom counterexample (under explicit `χ.RiemannHypothesis` / `GeneralizedRiemannHypothesis`) refuting the literal unrestricted $O(\log q)$ conclusion of Lemma 2.2, Part 1.
- [`DirichletResonatorMoments.lean`](Papers/arxiv_2404_17250/DirichletResonatorMoments.lean): Character resonator moments $S_1, S_2, S_1^*, S_2^*$, character-orthogonality diagonal and prime-shift lower bounds, and subset averaging.
- [`ZetaNearOneOmega.lean`](Papers/arxiv_2404_17250/ZetaNearOneOmega.lean): Proof of Theorem 1.1 (Section 3).
- [`ZetaExtremeMeasure.lean`](Papers/arxiv_2404_17250/ZetaExtremeMeasure.lean): Proof of Theorem 1.2 (Section 4) under explicit `(hRH : RiemannHypothesis)`.
- [`ZetaExtremeHeadline.lean`](Papers/arxiv_2404_17250/ZetaExtremeHeadline.lean): Classical-RH headline bounds (`isZeroFreeRectZeta`, `volume_largeLogDerivSet_ge`) specializing `Defs` and `ZetaExtremeMeasure` via `PaperLib.RiemannZeta.riemannHypothesis`.
- [`DirichletNearOneOmega.lean`](Papers/arxiv_2404_17250/DirichletNearOneOmega.lean): Proof of Theorem 1.3 (Section 5).
- [`DirichletExtremeCount.lean`](Papers/arxiv_2404_17250/DirichletExtremeCount.lean): Proof of Theorem 1.4 (Section 6) under explicit `(hGRH : GeneralizedRiemannHypothesis)`.
- [`DirichletExtremeHeadline.lean`](Papers/arxiv_2404_17250/DirichletExtremeHeadline.lean): Dirichlet-GRH headline bounds (`isZeroFreeRectDirichlet`, `card_largeLogDerivFinset_ge`) specializing `Defs` and `DirichletExtremeCount` via `PaperLib.DirichletCharacter.riemannHypothesis` and `PaperLib.DirichletCharacter.generalizedRiemannHypothesis`.

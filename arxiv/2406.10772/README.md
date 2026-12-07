# On the Maximal $L^1$ Influence of Real-Valued Boolean Functions (`arXiv:2406.10772`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrew J. Young and Henry D. Pfister, *On the maximal $L^1$ influence of
real-valued boolean functions* (`arXiv:2406.10772`). Every theorem, corollary, lemma, equation,
and asymptotic tightness computation in the compiled source is proved from first principles under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and
zero `sorry`s.

## Source & Attribution

- **Title**: *On the maximal L1 influence of real-valued boolean functions*
- **Author(s)**: Andrew J. Young, Henry D. Pfister
- **Copyright**: Copyright © 2024 Andrew J. Young, Henry D. Pfister (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.10772 (`arXiv:2406.10772v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2406_10772` and are re-exported by
`Papers/arxiv_2406_10772.lean`:

- **`Papers/arxiv_2406_10772/Fourier.lean`** (Section 3): $p$-biased orthonormal basis
  `pBiasedChi`, Fourier expansion, Plancherel/Parseval identities, $L^q$ norms `pBiasedLpNorm`,
  noise operator `pBiasedNoiseOp`, $L^q$-contraction, and Lemma `lemma_expectation_spectrum`
  (`lemma_expectation_spectrum_i`, `lemma_expectation_spectrum_ii`, `pBiasedL1Influence_eq`).
- **`Papers/arxiv_2406_10772/Hypercontractivity.lean`** (Section 3): complete proof of Theorem
  `theorem_p-hypercontractivity` for all three smoothing parameters (`theorem_p_hypercontractivity_i`,
  `theorem_p_hypercontractivity_ii`, `theorem_p_hypercontractivity_iii`, and the $q = \infty$
  boundary case `theorem_p_hypercontractivity_infty`), including the full 2-point Latała–Oleszkiewicz
  inequality and Minkowski $L^{q/2}$ tensorization, plus Corollary `corollary_p-hypercontractivity`
  (`corollary_p_hypercontractivity`, `corollary_p_hypercontractivity_i`,
  `corollary_p_hypercontractivity_ii`, `corollary_p_hypercontractivity_iii`).
- **`Papers/arxiv_2406_10772/RealKKL.lean`** (Sections 2 & 4): Lemma `lemma_limsup_properties`
  (`lemma_limsup_properties_i`, `lemma_limsup_properties_i_counterexample`,
  `lemma_limsup_properties_i_ennreal`, `lemma_limsup_properties_ii`,
  `lemma_limsup_properties_iii`, `lemma_limsup_properties_iii_ennreal`), the main real-valued
  $p$-biased KKL theorem `theorem_real_kkl` (with instantiations `theorem_real_kkl_i`,
  `theorem_real_kkl_ii`, `theorem_real_kkl_iii`, and `theorem_real_kkl_of_M0_eq_zero`), the
  uniform Boolean corollary `theorem_kkl_boolean_one_half`, and the bounded-function bound
  `eventually_maxL1Influence_ge_of_bounded` / `equation_real_kkl_bounded`.
- **`Papers/arxiv_2406_10772/Derivatives.lean`** (Section 5): Rossignol's Lemma
  (`lemma_rossignol`, `deriv_bernoulliAverage_eq`), monotone derivative lower bound
  (`two_mul_sum_pBiasedL1Influence_le_deriv_of_monotone`), automorphism invariance
  (`pBiasedL1Influence_eq_of_isPretransitive`), asymptotic derivative lower bound for bounded
  monotone symmetric functions (`eventually_deriv_ge_of_monotone_symmetric`), Subsection 5.1
  heterogeneous product-measure characterization of nonnegativity and monotonicity
  (`prodMeasureAvg_nonneg_iff`, `hasDerivAt_prodMeasureAvg_update`,
  `monotone_iff_forall_partialDeriv_nonneg`, `monotone_fin_one_iff_deriv_nonneg`), and
  Subsection 5.2 weak monotonicity / weak symmetry conditions (`IsWeaklyMonotone`,
  `IsWeaklySymmetric`, `weak_monotone_symmetric_combined`,
  `eventually_deriv_ge_of_weak_condition`, `eventually_deriv_ge_of_weak_monotone_symmetric`).
- **`Papers/arxiv_2406_10772/Tribes.lean`** (Section 6 & Witnesses): signed Tribes exact
  influence, variance, and ratio (`pBiasedL1Influence_signedTribes`, `pBiasedVar_signedTribes`,
  `signedTribes_influence_div_var`), asymptotics along $n = m 2^m$
  (`tendsto_signedTribes_kklRatio_zero`) and $n = m 2^{m + k}$
  (`tendsto_signedTribes_kklRatio_shift`, `tribesSeq_liminf_le`), sharpness
  $\liminf \le \frac{1}{2} \log_2 e + \varepsilon$ (`exists_tribes_liminf_le`), and concrete
  intended-domain non-vacuity witnesses (`witness_monotone_symmetric_real_kkl`,
  `witness_real_kkl_M0_eq_zero`, `witness_tribes_kkl_boolean`).

## Upstream Reuse

The formalization directly reuses `CslibFrontier` Boolean-analysis definitions and theorems:

- `Cslib.BitString.bernoulliWeight`, `Cslib.BitString.bernoulliAverage` (and `bernoulliAverage_sumElim`, `bernoulliAverage_reindex`, `bernoulliAverage_one_half`, `bernoulliAverage_mono`) from `CslibFrontier.Foundations.BooleanAnalysis.Bernoulli`;
- `Cslib.BitString.noiseOp`, `Cslib.lpNorm`, and `Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two` from `CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity`;
- `Cslib.BitString.hasDerivAt_bernoulliAverage` from `CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso`;
- `Cslib.BitString.aut`, `Cslib.BitString.isPretransitive_aut_iff`, `Cslib.BitString.isPretransitive_aut_of_eq_top` from `CslibFrontier.Foundations.BooleanAnalysis.TransitiveSymmetric`;
- `Cslib.BitString.tribes`, `Cslib.BitString.expect_bitVal_tribes`, and `Cslib.BitString.influence_tribes` from `CslibFrontier.Foundations.BooleanAnalysis.Tribes` and `TribesInfluence`.

## Formalization Notes

1. **Lower-boundedness condition in Lemma `lemma_limsup_properties` part (i) (`main.tex:462-463`, `arXiv:2406.10772`)**:
   The statement in `main.tex:462-463` asserts that for any real sequence $\{x_n\}$ and $\varepsilon > 0$,
   eventually $x_n \le \limsup_{m \to \infty} x_m + \varepsilon$. For sequences diverging to
   $-\infty$ (such as $x_n = -n$), $\limsup x_m = -\infty$ and $-\infty + \varepsilon = -\infty < -n$
   for all $n$; this edge case is recorded by the compiling witness
   `Papers.arxiv_2406_10772.lemma_limsup_properties_i_counterexample`. Adding the hypothesis
   $\limsup_{m \to \infty} x_m \ne -\infty$ gives the sharp statement `lemma_limsup_properties_i`,
   and the nonnegative `ℝ≥0∞` version `lemma_limsup_properties_i_ennreal` used in the proof of
   Theorem `theorem_real_kkl` holds unconditionally. In part (ii) (`main.tex:464-465`), the
   conclusion also holds without assuming monotonicity or continuity of $f$ on $(0, b]$
   (`lemma_limsup_properties_ii`).
2. **Removable singularity at $p = 1/2$ and proof route for smoothing parameter `(iii)` in Theorem `theorem_p-hypercontractivity` (`main.tex:151-190`, `arXiv:2406.10772`)**:
   At $p = 1/2$ ($\lambda = 1/2$), the Latała–Oleszkiewicz expression in item `(ii)` evaluates to
   $0/0$ and extends continuously to $\rho(q) = 1$, which `rhoLatalaOleszkiewicz` implements and
   which agrees with classical Bonami–Beckner hypercontractivity (`Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two`).
   For item `(iii)`, the proof sketch in `main.tex:189-190` uses a Rademacher-symmetrization step
   that relies on symmetry of the single-bit law at $p = 1/2$; the theorem statement `(iii)` itself
   holds for all $0 < p < 1$ and is proved directly from `(ii)` via the elementary inequality
   $\sqrt{\lambda / (1 - \lambda)} \le \rho_{\mathrm{LO}}(p, q)$ (`rhoSimple_le_rhoLatalaOleszkiewicz`).
3. **Logarithm base convention in Section 6 (`main.tex:643-681`, `arXiv:2406.10772`)**:
   In Section 6, $\log$ denotes the base-2 logarithm $\log_2$ (so $\log e = \log_2 e = (\ln 2)^{-1}$,
   formalized via `Real.logb 2 (Real.exp 1)` and `logb_two_exp_one`) whereas $\ln$ denotes the
   natural logarithm.

# The Impact of the Limit $q$-Durrmeyer Operator on Continuous Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"The impact of the limit $q$-Durrmeyer operator on continuous functions"* by Övgü Gürel Yılmaz, Sofiya Ostrovska, and Mehmet Turan (`arXiv:2401.01109v1`).

## Formalization Notes

- **Title**: *The impact of the limit $q$-Durrmeyer operator on continuous functions*
- **Authors**: Övgü Gürel Yılmaz, Sofiya Ostrovska, Mehmet Turan
- **Source Version**: `arXiv:2401.01109v1` (`arXiv:2401.01109`, https://arxiv.org/abs/2401.01109)

None.

## Source & Attribution

- **Title**: *The impact of the limit $q$-Durrmeyer operator on continuous functions*
- **Author(s)**: Övgü Gürel Yılmaz, Sofiya Ostrovska, Mehmet Turan
- **Copyright**: Copyright © 2024 Övgü Gürel Yılmaz, Sofiya Ostrovska, Mehmet Turan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01109 (`arXiv:2401.01109`, `arXiv:2401.01109v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

All definitions, auxiliary lemmas, main theorems, corollaries, and cited classical prerequisites in `arXiv:2401.01109v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external unproved assumptions.

For $q \in (0, 1)$, Gupta's limit $q$-Durrmeyer operator $D_{\infty, q}$ acts on continuous functions $f \in C([0, 1], \mathbb{C})$ (subsuming real-valued continuous functions $C([0, 1], \mathbb{R})$ via `ofRealContinuousMap`, while existential sharpness witnesses are constructed directly in $C([0, 1], \mathbb{R})$ as well as $C([0, 1], \mathbb{C})$). The formalization establishes:

1. **Entire Analytic Continuation & Divided-Difference Series**: $D_{\infty, q} f$ extends uniquely from $[0, 1]$ to an entire function on $\mathbb{C}$ given both by the double $q$-Pochhammer series (Theorem 2.1) and by the global Newton divided-difference power series $(D_{\infty, q} f)(z) = \sum_{k=0}^\infty (-1)^k q^{k(k-1)/2} g[1; q; \dots; q^k] z^k$ for $g(z) = (q z; q)_\infty \rho(z)$ (Theorem 2.3), yielding the initial growth bound $M(r; D_{\infty, q} f) = O((-r; q)_\infty)$ (Corollary 2.2).
2. **Analyticity-Radius & Geometric-Node Growth Refinements**: When $\rho$ is analytic on a neighborhood of the closed disc $\Delta_R$ ($R > 1$), Cauchy contour integration bounds $\lVert g[1; q; \dots; q^k] \rVert \le C q^{\lambda k}$ (Lemma 3.2), which together with the two-sided Zeng–Zhang asymptotic estimate for $(-r; q)_\infty$ yields $M(r; D_{\infty, q} f) = o((-r; q)_\infty / r^\lambda)$ for all $\lambda < (\ln R) / \ln(1 / q)$ (Theorem 2.4), improving the universal bound to $o((-r; q)_\infty)$ for every $f \in C([0, 1], \mathbb{C})$ (Corollary 2.5) and refining the exponent under geometric-node decay $f(q^j) = O(q^{\alpha j})$ or $o(q^{\alpha j})$ (Corollaries 2.6 and 2.7).
3. **Sharpness on $C([0, 1])$**: For every $\lambda > 1$, an explicit strictly increasing bounded sequence $s_j$ and Tietze interpolation on the one-point compactification $\{q^j : j \in \mathbb{N}\} \cup \{0\} \subset [0, 1]$ produce a continuous function $f \in C([0, 1], \mathbb{R})$ satisfying $M(r; D_{\infty, q} f) = \mathrm{Re}((D_{\infty, q} f)(-r)) \ge C r^{-\lambda} (-r; q)_\infty$ for all sufficiently large $r$ (Theorem 2.8).
4. **Right-Hand Differentiability at the Origin**: Combining Peano's right-hand Taylor expansion on $[0, 1]$ with exact degree preservation of $D_{\infty, q}$ on polynomials establishes $M(r; D_{\infty, q} f) = o(r^{-\lambda} (-r; q)_\infty)$ for all $\lambda < 1 + m$ whenever $f$ is $m$ times differentiable at $0$ from the right (Theorem 2.9), and for all $\lambda > 0$ when $f$ is infinitely right-differentiable or analytic at $0$ (Corollary 2.10).

All declarations live in `namespace Papers.arxiv_2401_01109` and are re-exported by the umbrella module `Papers/arxiv_2401_01109.lean`.

## Section-to-Module Mapping

| Paper Section / Result | Module | Key Declarations (`Papers.arxiv_2401_01109`) |
|:--- |:--- |:--- |
| Section 1: Jackson $q$-integral, Definition 1.1, eqs. (1.3)–(1.6), $\Delta_r$, $M(r; f)$ | `Continuation.lean` | `qIntegralIcc`, `qDurrmeyerBasis`, `qDurrmeyerCoeff`, `qDurrmeyerCoeff_eq_tsum`, `limitQDurrmeyerIcc`, `closedDisc`, `maxModulus` |
| Section 2, Theorem 2.1 & Section 4 proof: entire analytic continuation | `Continuation.lean` | `limitQDurrmeyer`, `differentiable_limitQDurrmeyer`, `limitQDurrmeyer_ofReal_eq`, `existsUnique_entire_continuation_limitQDurrmeyerIcc` |
| Section 2, Corollary 2.2: $M(r; D_{\infty, q} f) = O((-r; q)_\infty)$ | `Continuation.lean` | `maxModulus_limitQDurrmeyer_le`, `isBigO_maxModulus_limitQDurrmeyer` |
| Section 2, eq. (2.3) & Theorem 2.3: $\rho$, $g$, and divided-difference Taylor series | `Continuation.lean` | `rhoSeries`, `auxGenFun`, `qDividedDiff`, `hasSum_limitQDurrmeyer_dividedDiff`, `limitQDurrmeyer_eq_tsum_dividedDiff` |
| Section 3, Lemma 3.1: entire continuation of $\tau(z)$ | `Continuation.lean` | `tauDisc`, `tauEntire`, `differentiable_tauEntire`, `tauEntire_eq_tauDisc_of_norm_lt_one`, `existsUnique_entire_continuation_tauDisc` |
| Section 3, Lemma 3.2: Cauchy integral & geometric-node divided-difference bound | `AsymptoticTools.lean`, `GrowthEstimates.lean` | `dividedDiff_eq_circleIntegral`, `exists_norm_dividedDiff_qPow_le`, `exists_norm_qDividedDiff_auxGenFun_le` |
| Section 4, eq. (4.2) & Zeng–Zhang $(-r; q)_\infty$ asymptotics | `AsymptoticTools.lean` | `isLittleO_rpow_qPochhammerInf_neg`, `exists_qPochhammerInf_neg_exp_bounds`, `exists_qPochhammerInf_neg_mul_rpow_bounds` |
| Section 2, Theorem 2.4 & Corollaries 2.5–2.7: growth estimates from $\rho$ and $f(q^j)$ | `GrowthEstimates.lean` | `isLittleO_maxModulus_of_analyticOnNhd_rhoSeries`, `isLittleO_maxModulus_limitQDurrmeyer`, `analyticOnNhd_rhoSeries_ball_of_isBigO_qPow`, `isLittleO_maxModulus_of_isBigO_qPow`, `isLittleO_maxModulus_of_forall_isLittleO_qPow` |
| Section 2, Theorem 2.8 & Section 4 proof: sharpness for $\lambda > 1$ | `Sharpness.lean` | `sharpnessSeq`, `exists_real_continuousMap_eq_at_qPow`, `maxModulus_eq_re_eval_neg_of_eq_sharpnessSeq`, `exists_real_continuousMap_maxModulus_ge`, `exists_continuousMap_maxModulus_ge`, `exists_continuousMap_not_isLittleO_maxModulus` |
| Section 2, Theorem 2.9, Corollary 2.10 & polynomial degree preservation | `AsymptoticTools.lean`, `GrowthEstimates.lean` | `IsRightDifferentiableAtZero`, `exists_poly_add_isLittleO_of_isRightDifferentiableAtZero`, `exists_polynomial_limitQDurrmeyer_of_polynomial`, `isLittleO_maxModulus_of_isRightDifferentiableAtZero`, `isLittleO_maxModulus_of_forall_isRightDifferentiableAtZero`, `isLittleO_maxModulus_of_analyticAt_zero_real`, `isLittleO_maxModulus_of_analyticAt_zero_complex` |

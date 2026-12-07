# Weighted $L_\infty$ Asymptotic Characterisation of Perturbed Autonomous Linear Ordinary and Stochastic Differential Equations: Part I -- ODEs (`arXiv:2410.16421v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the compiled mathematical definitions, lemmas, and theorems from John A. D. Appleby and Emmet Lawless (`arXiv:2410.16421v1`, dated 21 October 2024), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled source `main.tex` (`arXiv:2410.16421v1`, dated 21 October 2024).

### 1. Closed vs. Half-Open Lag Interval in Theorem 14

- **Source location**: `main.tex`, lines 993–1005 (Theorem 14), condition $(\text{C}')$.
- **Note**: Under the hypotheses that $\gamma$ is positive, continuous, non-decreasing, and satisfies $\lim_{t \to \infty} \gamma'(t)/\gamma(t) \in (0, \infty]$, Theorem 14 asserts that exact rate behaviour $\limsup_{t \to \infty} |y(t)|/\gamma(t) \in (0, \infty)$ is equivalent to condition $(\text{C}')$, which requires
  \[
    \limsup_{t \to \infty} \frac{\left|\int_{t-\theta}^t f(s)\,ds\right|}{\gamma(t)} > 0
    \qquad \text{for all } \theta \in [0, \Delta].
  \]
  At the left endpoint $\theta = 0 \in [0, \Delta]$, the integral $\int_{t-0}^t f(s)\,ds = \int_t^t f(s)\,ds = 0$ vanishes identically for every $f$ and every $t$, so the limit superior is always $0$ and never strictly positive. In the proof of Theorem 14 (`main.tex`, line 1007), the contradiction argument explicitly takes $\theta > 0$ ("Suppose by way of contradiction that there exists $\theta > 0$..."), confirming that $(0, \Delta]$ was intended.
- **Lean counterexample**: `Papers.arxiv_2410_16421.z_is_empty_literal_Icc_counterexample` in `Papers/arxiv-2410.16421/ScalarNullSet.lean` constructs the explicit witness $\gamma(t) = e^t$, $f(t) = 2 e^t$, and $y(t) = e^t - e^{-t}$ on $[0, \infty)$, proving all standing and local assumptions of Theorem 14 (continuity of $f$, `IsScalarUnitSol f y`, positivity, continuity, differentiability, and monotonicity of $\gamma$, $\lim_{t \to \infty} \gamma'(t)/\gamma(t) = 1 \in (0, \infty]$, and $\limsup_{t \to \infty} |y(t)|/\gamma(t) = 1 \in (0, \infty)$), while giving a counterexample to the literal $\forall \theta \in [0, \Delta]$ positivity claim for every $\Delta > 0$.
- **Amended formalization**: `Papers.arxiv_2410_16421.fthetay_exp_growth_zero_set_empty` (and `fthetay_exp_growth_zero_set_empty_iff`) in `Papers/arxiv-2410.16421/ScalarNullSet.lean` prove the sharp repaired equivalence replacing $\theta \in [0, \Delta]$ in the positivity clause of $(\text{C}')$ with $\theta \in (0, \Delta]$.

## Source & Attribution

- **Title**: *Weighted $L_\infty$ Asymptotic Characterisation of Perturbed Autonomous Linear Ordinary and Stochastic Differential Equations: Part I -- ODEs*
- **Author(s)**: John A. D. Appleby, Emmet Lawless
- **Copyright**: Copyright © 2024 John A. D. Appleby, Emmet Lawless (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.16421 (`arXiv:2410.16421`, formalized version `arXiv:2410.16421v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

- **Scope**: Formalizes all 26 compiled definitions, lemmas, and theorems in `main.tex` (`arXiv:2410.16421v1`; Section 3.3 points ahead to Section 5, and `%`-commented draft blocks in `main.tex` are excluded), together with the general library theory of finite-lag subexponential weights in `PaperLib.Analysis.Asymptotics.SubexponentialWeight`.
- **Axioms**: Every declaration across all modules compiles strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Generalizations & Discrepancy**:
  - Results for positive non-decreasing weights $\gamma$ (`IsNondecWeight`) omit the paper's redundant continuity hypothesis on $\gamma$, strictly generalizing the source statements while preserving every conclusion.
  - Theorem 14 literally asserts $\limsup_{t \to \infty} |f_\theta(t)| / \gamma(t) > 0$ for all $\theta \in [0, \Delta]$, which fails at $\theta = 0$ where $f_0 \equiv 0$; `z_is_empty_literal_Icc_counterexample` exhibits an explicit counterexample and `fthetay_exp_growth_zero_set_empty` proves the repaired equivalence for $\theta \in (0, \Delta]$. See `## Formalization Notes`.
- **Namespaces**: All paper declarations live inside `namespace Papers.arxiv_2410_16421`. Reusable finite-lag subexponential weight theory lives in `PaperLib.Analysis.Asymptotics.SubexponentialWeight` inside `namespace Asymptotics`.

## Module Map

| Module | Paper Section / Content | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib/Analysis/Asymptotics/SubexponentialWeight.lean` | §4.2 (Def. `eq.psisub` & properties) | `Asymptotics.IsFiniteLagSubexponential`, `movingAverageWeight`, `tendstoUniformlyOn_div_sub`, `isEquivalent_integral_exp_sub`, `isLittleO_integral_exp_sub`, `isBigO_integral_exp_sub` |
| `Papers/arxiv-2410.16421/Decomposition.lean` | §4.1 (`lemma.yintermsofftheta`, core defs) | `movingAvg`, `IsNondecWeight`, `HasExactLimsup`, `IsScalarSol`, `IsScalarUnitSol`, `decomposition_I_le`, `decomposition_I_ge`, `decomposition_y_rep_ave_general`, `decomposition_y_rep_ave` |
| `Papers/arxiv-2410.16421/ExponentialDecay.lean` | §3.2 Theorem (exponential decay) | `exponential_decay_equiv` |
| `Papers/arxiv-2410.16421/ScalarBigO.lean` | §4.2 (`lemma.fthetaymonotone`, `lemma.fthetaymonotonebdd`, `lemma.fthetaysubexponential`) | `fthetay_monotone`, `fthetay_monotone_bdd`, `fthetay_subexponential` |
| `Papers/arxiv-2410.16421/ScalarExact.lean` | §4.1 & §4.3 (`thm.detasymptoticstab`, `lemma.fthetaysubexponentiallittleo`, `lemma.fthetaymonotonelittleo`, `lemma.fthetaysubexponentialexact`, `lemma.fthetaymonotoneexact`, `lemma.fthetaymonotoneexactbddnotzero`) | `det_asymptotic_stab`, `fthetay_subexponential_littleO`, `fthetay_monotone_littleO`, `fthetay_subexponential_exact`, `fthetay_monotone_exact`, `fthetay_monotone_exact_bdd_not_zero` |
| `Papers/arxiv-2410.16421/ScalarNullSet.lean` | §2 & §4.4 (`lemma.fthetaymonotoneexactbettercondition`, Theorem 14) | `fthetay_monotone_exact_nullset`, `fthetay_subexponential_exact_nullset`, `intro_fthetay_monotone_exact_nullset`, `z_is_empty_literal_Icc_counterexample`, `fthetay_exp_growth_zero_set_empty` |
| `Papers/arxiv-2410.16421/VectorReps.lean` | §5.1 (`eq.xrepymultid`, `eq.yrepxmultid`, `eq.Fthetax`) | `IsVectorSol`, `IsVectorUnitSol`, `isVectorUnitSol_iff_forall_coord`, `decomposition_x_rep_y`, `decomposition_y_rep_x`, `IsVectorSol.movingAvg_eq`, `IsHurwitzStable.exists_exp_decay_toEuclideanCLM` |
| `Papers/arxiv-2410.16421/Perron.lean` | §5.4 (`thm.perronsubexponential`) | `exists_exp_spectralAbscissa_bound`, `perron_subexponential`, `perron_subexponential_clm` |
| `Papers/arxiv-2410.16421/LyapunovExponents.lean` | §5.6 (`lemma.liapunovexponent`, `thm.lepreservation`, `thm.lepreservationall`) | `erealLyapunovExp`, `lemma_liapunov_exponent`, `le_preservation`, `scalar_shifted_exp_lyapunov`, `le_preservation_all`, `exists_le_preservation_all_non_diag_neg_spectralAbscissa_witness` |
| `Papers/arxiv-2410.16421/Unstable.lean` | §5.5 (`eq.nA`, `thm.unstablelargepert`) | `maximalDominantMultiplicity`, `one_le_maximalDominantMultiplicity`, `unstable_large_pert`, `unstable_large_pert_forall`, `exists_unstable_large_pert_witness` |
| `Papers/arxiv-2410.16421/Multidimensional.lean` | §5.2 (`thm.multidbigO`, `thm.littleomultidimensional`, `thm.finitedimerateexact`, `lemma.fthetaxsubexponentialexact`) | `multid_bigO`, `multid_subexponential_bigO`, `multid_littleO`, `multid_subexponential_littleO`, `finite_dim_rate_exact`, `finite_dim_rate_exact_norm_iff`, `finite_dim_subexponential_exact` |
| `Papers/arxiv-2410.16421/DerivativeBounds.lean` | §5.3 (`thm.derivativebounds0`, `thm.derivativebounds`) | `derivative_bounds_zero`, `derivative_bounds_i`, `derivative_bounds_i_unit`, `derivative_bounds_ii`, `derivative_bounds_iii`, `exists_derivative_bounds_i_witness`, `exists_derivative_bounds_iii_witness` |
| `Papers/arxiv-2410.16421.lean` | Umbrella barrel module | Re-exports all 11 paper modules |

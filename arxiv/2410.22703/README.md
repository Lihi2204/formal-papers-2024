# Tail Inference in Scale-Free Inhomogeneous Random Graphs (`arXiv:2410.22703`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: Daniel Cirkovic, Tiandong Wang, and Daren B. H. Cline, *"On tail inference in scale-free inhomogeneous random graphs"*, `arXiv:2410.22703`, compiled TeX `InhomogeneousMRV2.tex`.

### 1. Threshold Factor in Lemma 3 (`lem:bounds`)

### Compiled Source Statement

In `InhomogeneousMRV2.tex`, Lemma 3 (`lem:bounds`, lines 454–463, with proof lines 465–474) states:

> Let $i \in [n]$ and fix $\epsilon > \frac{2i}{\alpha}\sum_{j=i}^n \frac{1}{j^2}$. Then,
> $$\mathbb{P}\!\left(W_{(i)}(n) > U\!\left(e^{\sum_{j=i}^n \frac{1}{j} + \epsilon}\right)\right) \leq 2 \exp\!\left\{-\frac{i}{4}\epsilon\right\}, \qquad \mathbb{P}\!\left(W_{(i)}(n) < U\!\left(e^{\sum_{j=i}^n \frac{1}{j} - \epsilon}\right)\right) \leq 2 \exp\!\left\{-\frac{i}{4}\epsilon\right\}.$$

### Note

In the proof of Lemma 3 (`InhomogeneousMRV2.tex`, lines 468–473), applying the Rényi representation (`eq:orddist`) and monotonicity of $U$ converts the event $\left\{W_{(i)}(n) > U\!\left(e^{\sum_{j=i}^n \frac{1}{j} + \epsilon}\right)\right\}$ directly into $\left\{\sum_{j=i}^n \frac{E_j - 1}{j} > \epsilon\right\}$, with no scaling of $\epsilon$ by $\alpha$. By Lemma 2 (`lem:conc_exp`, lines 405–415), the exponential-regime upper bound $2\exp\!\left\{-\frac{i}{4}\epsilon\right\}$ holds when
$$\epsilon > 2 i \sum_{j=i}^n \frac{1}{j^2},$$
rather than $\epsilon > \frac{2i}{\alpha} \sum_{j=i}^n \frac{1}{j^2}$. When $\alpha > 1$, the stated condition permits $\epsilon \in \left(\frac{2i}{\alpha}\sum_{j=i}^n \frac{1}{j^2},\, 2i\sum_{j=i}^n \frac{1}{j^2}\right)$, where the centered exponential sum lies in the sub-threshold Gaussian regime of Lemma 2 and the tail probability can strictly exceed $2\exp\!\left\{-\frac{i}{4}\epsilon\right\}$.

### Verified Counterexample

In `Papers/arxiv-2410.22703/RenyiOrderStats.lean`, `Papers.arxiv_2410_22703.lem_bounds_erratum_counterexample` proves that on the continuous positively supported Pareto weight distribution $\mu = \mathrm{Pareto}(1, \alpha)$ (`paretoMeasure 1 (10^10)`, satisfying `IsProbabilityMeasure μ`, `μ (Set.Iic 0) = 0`, `Continuous (cdf μ)`, and `HasRegularlyVaryingTailQuantile μ (10^10)`) with $n = 200000$, $i = 100000$ (0-indexed `⟨99999, _⟩`), and $\epsilon = 10^{-3}$:

- $\frac{2i}{\alpha} \sum_{j=i}^n \frac{1}{j^2} < \epsilon$ holds, yet
- $2\exp\!\left\{-\frac{i}{4}\epsilon\right\} = 2e^{-25} < \mathbb{P}\!\left(W_{(i)}(n) > U\!\left(e^{\sum_{j=i}^n \frac{1}{j} + \epsilon}\right)\right)$.

### Formal Repair and Downstream Impact

`Papers/arxiv-2410.22703/RenyiOrderStats.lean` formalizes the sharp corrected exponential-regime bounds (`lem_bounds_upper`, `lem_bounds_lower`) under the condition $\epsilon > 2 i \sum_{j=i}^n \frac{1}{j^2}$, together with the complementary sub-threshold Gaussian-regime bounds (`lem_bounds_upper_sub`, `lem_bounds_lower_sub`) for $0 < \epsilon \leq 2i \sum_{j=i}^n \frac{1}{j^2}$.

All downstream results in the paper (Theorems 1–5 and Lemmas 4–14) are unaffected: Lemma 4 (`lem:log`) is proved directly from Lemma 2 via `lem_conc_exp_of_pi_sq_div_three_lt` (requiring $\epsilon > \pi^2 / 3 > 2 i \sum_{j=i}^n \frac{1}{j^2}$).

## Source & Attribution

- **Title**: *On tail inference in scale-free inhomogeneous random graphs*
- **Author(s)**: Daniel Cirkovic, Tiandong Wang, Daren B. H. Cline
- **Copyright**: Copyright © 2024 Daniel Cirkovic, Tiandong Wang, Daren B. H. Cline (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22703 (`arXiv:2410.22703v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This folder contains a complete Lean 4 formalization of Daniel Cirkovic, Tiandong Wang, and Daren B. H. Cline, *"On tail inference in scale-free inhomogeneous random graphs"* (`arXiv:2410.22703`, compiled source `InhomogeneousMRV2.tex`).

All definitions, intermediate lemmas, propositions, and theorems verify unconditionally with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with all declarations housed inside `namespace Papers.arxiv_2410_22703` and exported via `Papers/arxiv-2410.22703.lean`.

- **Covered mathematical results**: All 19 compiled theoretical results (Theorems 1–5 and Lemmas 1–14), together with the Rényi order-statistic representation (`eq:orddist`), lower survival bound (`eq:Tlower`), asymptotic variance inequalities ($\tau^{\mathrm{Hill}} < \tau^{\mathrm{Pick}}$, $\tau^{\mathrm{Hill}} < \tau^{\mathrm{PWM}}$), i.i.d. weight-based estimator CLTs (`eq:asympnormHP`, `eq:pwms:norm`), both ordered and unordered Norros–Reittu ($\alpha > 0$) and Chung–Lu ($\alpha > 2$) network models, and a joint Burr XII ($\alpha = 3$, $\rho = -1$, $k(n) = \lfloor n^{1/15} \rfloor$) non-vacuity witness (`NonVacuityWitness.lean`).
- **Source statement discrepancy**: Lemma 3 (`lem:bounds`) in `arXiv:2410.22703` carries an extra $1/\alpha$ factor in its threshold condition $\epsilon > \frac{2i}{\alpha} \sum_{j=i}^n j^{-2}$. A compiling Pareto counterexample (`lem_bounds_erratum_counterexample`) and the sharp repaired exponential- and Gaussian-regime statements (`lem_bounds_upper`, `lem_bounds_lower`, `lem_bounds_upper_sub`, `lem_bounds_lower_sub`) are documented in `## Formalization Notes`. All downstream lemmas and theorems remain unaffected.
- **Empirical simulation section**: Section 5 (`sec:sim`, Figures 1–4: `Kplot.pdf`, `Hill.pdf`, `Pick.pdf`, `PWM.pdf`) reports Monte Carlo simulation experiments and log-log regressions rather than deductive theorems, and is outside the formal theorem inventory.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2410.22703.lean` | Root export | Re-exports all 16 paper modules |
| `Papers/arxiv-2410.22703/Defs.lean` | Sections 2.1–2.2, 3, 4 | `decreasingOrderStat`, `tailQuantile`, `HasRegularlyVaryingTailQuantile`, `HasSecondOrderRegularVariation`, `HasLowerQuantileSpacing`, `UpperTriIdx`, `adjDegree`, `{ordered,unordered}{NorrosReittu,ChungLu}Measure`, `IsAlignedUpperDegrees`, `hillEstimatorSeq`, `pickandsEstimatorSeq`, `pwmMomentSeq`, `pwmEstimatorSeq`, `{hill,pickands,pwm}AsympVar`, `pwmCovMatrix` |
| `Papers/arxiv-2410.22703/PermutationInvariance.lean` | Lemma 1 (`lem:perm`), Section 6.1 | `lem_perm_norrosReittu`, `lem_perm_chungLu` |
| `Papers/arxiv-2410.22703/RenyiOrderStats.lean` | Theorem 4 (`thm:renyi`), `eq:orddist`, Lemmas 2–4 (`lem:conc_exp`, `lem:bounds`, `lem:log`) | `thm_renyi`, `eq_orddist_law`, `lem_conc_exp`, `lem_bounds_upper`, `lem_bounds_lower`, `lem_bounds_erratum_counterexample`, `lem_log` |
| `Papers/arxiv-2410.22703/DegreeConcentration.lean` | Section 6.4 (`lem:Poi_conc`, `lem:maxbound`, `lem:d_upper`, `lem:Chernoff`) | `lem_Poi_conc`, `lem_d_conc_of_log`, `lem_maxbound`, `lem_CL_conc_of_log`, `lem_d_upper`, `lem_Chernoff` |
| `Papers/arxiv-2410.22703/SecondOrderRV.lean` | Section 2.2 (`eq:rv`, `eq:2rv`) & Potter bounds | `HasRegularlyVaryingTailQuantile.tendstoUniformlyOn_div`, `HasSecondOrderRegularVariation.tendstoUniformlyOn_Icc`, `HasSecondOrderRegularVariation.exists_potter_bound_Ici_one` |
| `Papers/arxiv-2410.22703/WeightSpacings.lean` | Lemmas 4, 5 (`lem:w_repel`), 7 (`lem:d_conc`), 9 (`lem:CL_conc`) | `lem_log_of_rate`, `lem_d_conc`, `lem_CL_conc`, `lem_w_repel` |
| `Papers/arxiv-2410.22703/OrderAlignment.lean` | Theorem 1 (`thm:order`), Theorem 5 (`thm:C&S`), Lemma 12 (`lem:M`) | `thm_CS_norrosReittu`, `thm_CS_chungLu`, `lem_M_norrosReittu`, `lem_M_chungLu`, `thm_order_norrosReittu`, `thm_order_chungLu` |
| `Papers/arxiv-2410.22703/WeightHillCLT.lean` | Section 4.1 (`eq:asympnormHP`, Hill) | `tendstoInDistribution_weightHill` |
| `Papers/arxiv-2410.22703/WeightPickandsCLT.lean` | Section 4.1 (`eq:asympnormHP`, Pickands) | `pickandsAsympVar_nonneg`, `tendstoInDistribution_weightPickands` |
| `Papers/arxiv-2410.22703/WeightPwmUniformCLT.lean` | Section 4.2 uniform U-statistic/score CLT | `posSemidef_pwmCovMatrix`, `tendstoInDistribution_pwmI21_uniform` |
| `Papers/arxiv-2410.22703/WeightPwmCLT.lean` | Section 4.2 (`eq:pwms:norm`, weight PWMs) | `tendstoInDistribution_weightPwm` |
| `Papers/arxiv-2410.22703/HillApprox.lean` | `eq:Tlower`, Sections 4.1–4.2, Lemma 13 (`lem:hill_approx`, Hill) | `tail_lower_of_hasLowerQuantileSpacing`, `hillAsympVar_lt_pickandsAsympVar`, `hillAsympVar_lt_pwmAsympVar`, `lem_hill_approx_norrosReittu`, `lem_hill_approx_chungLu` |
| `Papers/arxiv-2410.22703/PickandsApprox.lean` | Lemma 13 (`lem:hill_approx`, Pickands) | `lem_pickands_approx_norrosReittu`, `lem_pickands_approx_chungLu` |
| `Papers/arxiv-2410.22703/PwmApprox.lean` | Lemma 14 (`lem:pwm_approx`) | `lem_pwm_approx_norrosReittu`, `lem_pwm_approx_chungLu` |
| `Papers/arxiv-2410.22703/MainTheorems.lean` | Theorem 2 (`thm:hill`), Theorem 3 (`thm:pwm_norm`) | `thm_hill_{unordered_,}{norrosReittu,chungLu}`, `thm_pickands_{unordered_,}{norrosReittu,chungLu}`, `tendstoInDistribution_pwmMoments_{norrosReittu,chungLu}`, `thm_pwm_norm_{unordered_,}{norrosReittu,chungLu}` |
| `Papers/arxiv-2410.22703/NonVacuityWitness.lean` | Section 2.2 Burr XII example & joint instantiation | `burr3Measure`, `exists_joint_paper_theorems_witness`, `exists_joint_pwm_norm_witness` |

## Verification

To build and verify the root module:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2410_22703'
```

# Matrix-Free Stochastic Calculation of Operator Norms Without Using Adjoints (`arXiv:2410.08297v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithm, Markov-chain formulation, almost-sure convergence theory, convergence-rate analysis, orthogonal deflation, and analytical operator benchmarks from Jonas Bresch, Dirk A. Lorenz, Felix Schneppe, and Maximilian Winkler, *"Matrix-Free Stochastic Calculation of Operator Norms Without Using Adjoints"* (`arxiv_resubmission_revision1.tex`, `arXiv:2410.08297v3`), **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Matrix-Free Stochastic Calculation of Operator Norms Without Using Adjoints*
- **Author(s)**: Jonas Bresch, Dirk A. Lorenz, Felix Schneppe, Maximilian Winkler
- **Copyright**: Copyright © 2025 Jonas Bresch, Dirk A. Lorenz, Felix Schneppe, Maximilian Winkler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08297 (`arXiv:2410.08297v3`); DOI: https://doi.org/10.1137/25m1772277
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes every mathematical definition, construction, algorithm, assumption, lemma, proposition, corollary, theorem, and mathematical remark in Section 2 and Appendix A (Lemma A.1) of `arxiv_resubmission_revision1.tex` (`arXiv:2410.08297v3`), together with the analytical spectral properties of the planar coordinate rotation matrix $R_\alpha$ (Section 1.1) and the Section 3 analytical benchmark matrices and exact one-step two-dimensional convergence (`failImpOp`, `diag110Op`, `rowUnitOp`, and Figure 3). The infinite-dimensional disk-function composition operator $A_\alpha f(x) = f(R_\alpha x)$ (Section 1.1), the continuous Radon transform (Section 3.4), and empirical Python (`scipy`/`scikit-image`) numerical tables and Monte Carlo plots (Tables 1–3 and Figures 4–7) are empirical/infinite-dimensional illustrations outside the finite-dimensional $\mathbb{R}^d \to \mathbb{R}^m$ convergence theorem scope.
- **Polar-angle condition in Lemma 2.17**: Lemma 2.17 requires the polar-angle non-triviality condition $\cos\theta < 1$ (i.e. $\theta \notin 2\pi\mathbb{Z}_{>0}$) so that the target spherical cap does not collapse to singletons $\{\pm \tilde{v}\}$ (see [Formalization Notes](#formalization-notes)).
- **Additional convergence-rate and counterexample results**: Alongside Theorem 2.27, `ConvergenceRates.lean` proves the finite-horizon expectation bound, almost-sure asymptotic $o(1/n)$ residual decay, and an $O(n^{-1/2})$ stepsize rate across all $d \ge 1$ with simple leading singular values; `CanonicalAndBenchmarks.lean` provides explicit $n = 39$ counterexamples (`prob_gt_expectation_bound_min_eigenvectorResidual_sq_pos_det`, `prob_gt_expectation_bound_min_eigenvectorResidual_sq_pos_uniform`) illustrating why the Markov probability bound in Theorem 2.27 cannot be upgraded to a finite-horizon almost-sure bound $\min_{0 \le k \le n} \|A^* A v^k - \|A v^k\|^2 v^k\|^2 \le \frac{2(d+1)\|A\|^4}{n+1}$.

## Canonical Shared Carriers

- Finite-dimensional Euclidean spaces: `EuclideanSpace ℝ (Fin d)` and `EuclideanSpace ℝ (Fin m)` (`Mathlib.Analysis.InnerProductSpace.PiL2`)
- Bounded linear operators, operator norm, and adjoint: `A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)`, `‖A‖`, `A.adjoint`
- Singular values and Courant–Fischer / SVD characterization: `LinearMap.singularValues`, `LinearMap.rightSingularBasis` (`Mathlib.Analysis.InnerProductSpace.SingularValues`, `TauCeti.Analysis.InnerProductSpace.SingularValues`, `TauCeti.Analysis.InnerProductSpace.CourantFischer`)
- Hyperspherical caps and incomplete Beta bounds: `Metric.closedSphericalCap`, `TauCeti.regularizedIncompleteBeta`, `ProbabilityTheory.betaMeasure`
- Probability laws, Markov trajectories, conditional expectation, and asymptotics: `ProbabilityTheory.stdGaussian`, `TauCeti.Probability.uniformSphereMeasure`, `Measure.infinitePi`, `ProbabilityTheory.Kernel`, `ProbabilityTheory.Kernel.trajMeasure`, `ProbabilityTheory.Kernel.markovStepKernel`, `MeasureTheory.condExp`, `Asymptotics.IsBigO`, `Asymptotics.IsLittleO`

## Module Map

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2410_08297` | Root module re-exporting all submodules (`Papers/arxiv_2410_08297.lean`) |
| `Papers.arxiv_2410_08297.Defs` | Gram operator, leading/second singular spectrum, right singular vectors, `NoHighMultSingularValue`, step primitives, stochastic iterates, residual, superlevel set $B$, cap sets |
| `Papers.arxiv_2410_08297.StepSizeAndAscent` | Line-search calculus, global maximizers and supremum `‖A x‖ ^ 2` when $a_k = 0 < b_k$, ascent $\tau_k a_k$, monotonicity of $\|A v^k\|$, $a_k \to 0$, and $O(1/n)$ minimum rates for $a_k^2$ and $a_k \tau_k$ |
| `Papers.arxiv_2410_08297.SingularDirections` | Projected Gaussian law on tangent spheres, uniform-sphere law of normalized Gaussian `v^0`, a.s. avoidance of $a_k = 0$ and singular vectors along trajectories, Lemma 2.9 dichotomy + witnesses, multiplicity-$d$ equivalence |
| `Papers.arxiv_2410_08297.SphericalCapBound` | Openness/measurability of spherical caps, orthogonal invariance, uniform positive lower bound $p_{\theta,d}$ under $\cos\theta < 1$, $\theta = 2\pi$ counterexamples, Appendix Lemma A.1 regularized incomplete Beta lower bound, and Remark 2.18 sine-power bound |
| `Papers.arxiv_2410_08297.AlmostSureConvergence` | Stochastic projected-gradient direction, $\mathbb{E}[a_k^2 \mid v^k]$, stopping criterion, cluster-point singularity, trapping on $B$, geometric escape contraction, unconditional a.s. norm convergence under uniform initialization, and vector convergence for simple $\sigma_1$ |
| `Papers.arxiv_2410_08297.MarkovAndSubspaceConvergence` | Time-homogeneous Markov kernel and trajectory law on $\mathbb{S}^{d-1}$ (Remark 2.7), monotone singular-value limit and eigenspace distance convergence (Proposition 2.15), and general-multiplicity subspace convergence $\mathrm{dist}(E_{\sigma_1}, v^k) \to 0$ (Lemma 2.16 (ii), Theorem 2.19) |
| `Papers.arxiv_2410_08297.CanonicalAndBenchmarks` | `CanonicalSampleSpace` product measure, finite-step residual threshold counterexamples at $n = 39$, 2D one-step convergence, and Section 1.1 ($R_\alpha$) / Section 3 benchmark operators |
| `Papers.arxiv_2410_08297.ConvergenceRates` | Markov probability bounds for the eigenvector residual (Theorem 2.27), finite-horizon expectation and a.s. $o(1/n)$ residual rates, $O(n^{-1/2})$ stepsize rate, orthogonal deflation to $(\mathbb{R} \cdot v_1)^\perp$, and intended-domain joint pipeline witness `diag321Op` |

## Paper-to-Lean Correspondence

| Compiled Source Item (`arxiv_resubmission_revision1.tex`, `arXiv:2410.08297v3`) | Lean Declaration(s) |
| :--- | :--- |
| Sec 1.1 Planar coordinate rotation matrix $R_\alpha$ | `rotationOp`, `norm_rotationOp`, `adjoint_rotationOp`, `gramOp_rotationOp` |
| Rem 2.1 (`rem:norm_const`) & Alg 1 (`alg:mafno-orth-exact`) | `orthProjCompl`, `orthSearchDir`, `stepA`, `stepB`, `stepSize`, `stepUpdate`, `gaussUpdate`, `algV`, `algX`, `algA`, `algB`, `algTau`, `norm_algV`, `inner_algV_algX`, `inner_orthSearchDir_left`, `hasLaw_normalize_stdGaussian` |
| Rem 2.2 (Critical points / Rayleigh principle) | `IsRightSingularVector`, `leadingSingularSpace`, `eigenvectorResidual_eq_zero_iff`, `IsRightSingularVector.hasEigenvalue_norm_sq`, `norm_apply_eq_opNorm_iff_mem_leadingSingularSpace` |
| Rem 2.3 (`rem:distribution-x`) | `map_orthogonalProjectionOnto_stdGaussian`, `map_orthSearchDir_stdGaussian` |
| Prop 2.4 (`prop:stepsize-formula`) | `deriv_lineSearchObj_eq_zero_iff`, `isMaxOn_rayleigh_iff_eq_stepSize`, `isMaxOn_lineSearchObj_zero_of_stepB_neg`, `not_exists_isMaxOn_lineSearchObj_of_stepB_pos`, `sSup_range_lineSearchObj_of_stepB_pos`, `lineSearchObj_eq_const_of_stepB_eq_zero` |
| Rem 2.5 (`rem:conv-normAv`) | `monotone_norm_apply_algV`, `strictMono_norm_apply_algV`, `exists_tendsto_norm_apply_algV` |
| Rem 2.6 (Stochastic projected gradient) | `integral_sign_stepA_smul_uniformSphereMeasure`, `integral_sign_stepA_smul_stdGaussian` |
| Rem 2.7 (`rem:markov_chain`) | `algVSphere`, `algMarkovKernel`, `isMarkovKernel_algMarkovKernel`, `algMarkovKernel_apply`, `algTrajMeasure`, `isProbabilityMeasure_algTrajMeasure`, `hasLaw_algVSphere_algTrajMeasure`, `hasLaw_algVSphere_canonicalProbMeasure`, `map_algVSphere_pair_eq_compProd`, `condDistrib_algTrajMeasure` |
| Lem 2.8 (`lem:a=0-at-sing-vecs`) | `stepA_ne_zero_ae_stdGaussian`, `algA_ne_zero_ae_of_not_isRightSingularVector` |
| Lem 2.9 (`lem:dimension-directions`) | `eigenspaceOrthDirections`, `dimension_directions`, `dimension_directions_repaired`, `dimension_directions_counterexample`, `dimension_directions_nonempty_witness` |
| Cor 2.10 (`cor:no-sing-vectors-during-iteration`) | `not_isRightSingularVector_algV_succ_ae`, `no_sing_vectors_during_iteration` |
| Assump 2.11 (`ass:ass_sing_rang`) | `NoHighMultSingularValue` |
| Lem 2.12 (`lem:ascent-formula`) | `norm_stepUpdate_sq_sub`, `ascent_formula` |
| Lem 2.13 (`lem:a-to-0`) | `tendsto_algA_zero`, `ae_tendsto_algA_zero` |
| Lem 2.14 (`lem:E_a_k_sqr`) | `integral_stepA_orthSearchDir_sq_stdGaussian`, `condExp_algA_sq_eq`, `integral_algA_sq_eq` |
| Prop 2.15 (`prop:acc-point-sing-vec`) | `limitSingVal`, `measurable_limitSingVal`, `sum_integral_eigenvectorResidual_sq_le`, `tendsto_integral_eigenvectorResidual_sq_zero`, `ae_summable_eigenvectorResidual_sq`, `ae_tendsto_eigenvectorResidual_zero`, `ae_clusterPt_algV_isRightSingularVector`, `ae_exists_subseq_eigenspace_dist_tendsto_zero`, `ae_exists_subseq_eigenspace_dist_tendsto_zero_of_hasLaw_uniformSphere` |
| Lem 2.16 (`lem:B_Lemma`) | `superlevelSetB`, `algV_succ_mem_superlevelSetB`, `algV_mem_superlevelSetB_of_le`, `ae_tendsto_norm_apply_algV_of_mem_superlevelSetB`, `tendsto_infDist_leadingSingularSpace_zero_of_tendsto_norm`, `ae_tendsto_infDist_leadingSingularSpace_of_mem_superlevelSetB` |
| Lem 2.17 (`lem:inf_probability`) | `polarCapDirs`, `polarCapDirsSphere`, `regularizedIncompleteBeta_le_polarCapDirsSphere_of_lt_two_pi`, `inf_polarCapDirsSphere_eq_const`, `inf_polarCapDirsSphere_eq_const_of_lt_two_pi`, `inf_polarCapDirsSphere_eq_const_of_le_pi`, `polarCapDirsSphere_two_pi_eq_empty_of_inner_zero`, `not_inf_polarCapDirsSphere_eq_const_at_two_pi`, `inf_probability_capDirs`, `inf_probability_capDirs_iInf`, `modelCapProb_le_capDirsSphere`, `modelCapProb_pos` |
| Rem 2.18 (Explicit Beta lower bound) | `sin_rpow_le_reg_inc_Beta_le_inf_polarCapDirs` |
| Thm 2.19 (`thm:convergence_almost_surely`) | `prob_not_mem_superlevelSetB_succ_le`, `ae_exists_mem_superlevelSetB_of_noHighMult`, `ae_tendsto_norm_apply_algV_of_noHighMult`, `ae_tendsto_algV_of_noHighMult`, `ae_tendsto_infDist_leadingSingularSpace_of_noHighMult`, `ae_tendsto_norm_apply_algV_of_hasLaw_uniformSphere`, `ae_tendsto_algV_of_hasLaw_uniformSphere`, `ae_tendsto_infDist_leadingSingularSpace_of_hasLaw_uniformSphere` |
| Rem 2.20 (`rem:stop_criteria`) | `eigenvectorResidual_norm_sq_eq_mul_condExp`, `eigenvectorResidual_norm_sq_le_iff_integral_stepA_sq_le` |
| Rem 2.21 (`rem:multiplicity-d-1`) | `ae_norm_apply_algV_one_eq_opNorm_of_leading_mult_sub_one`, `ae_mem_superlevelSetB_zero_of_multiplicity_sub_one`, `ae_mem_superlevelSetB_one_of_multiplicity_sub_one` |
| Rem 2.22 (`rem:second_assump_gone`) | `leadingSingularSpace_eq_top_iff`, `prob_algA_zero_eq_zero_ne_zero_iff`, `prob_algA_zero_eq_zero_ne_zero_iff_pos` |
| Rem 2.23 (`rem:assumption-can-be-dropped`) | `ae_tendsto_norm_apply_algV_of_hasLaw_uniformSphere`, `ae_tendsto_algV_of_hasLaw_uniformSphere`, `ae_tendsto_infDist_leadingSingularSpace_of_hasLaw_uniformSphere` |
| Rem 2.24 (Deflation / further right singular vectors) | `opNorm_comp_subtypeL_orthogonal_eq_secondSingularValue`, `orthComplIsometry`, `deflatedOp`, `opNorm_deflatedOp`, `isRightSingularVector_coe_deflatedOp`, `ae_tendsto_norm_deflatedOp` |
| Prop 2.25 (`prop:ak-conv-rate`) | `sum_algA_sq_le_two_opNorm_pow_four`, `min_algA_sq_le`, `ae_min_algA_sq_le` |
| Rem 2.26 (`rem:pre_ak_min_O`) | `sum_algA_mul_algTau_le_opNorm_sq`, `min_algA_mul_algTau_le`, `ae_min_algA_mul_algTau_le` |
| Thm 2.27 (`thm:conv_rate_eigen_equation`) & follow-up bounds | `min_prob_eigenvectorResidual_sq_ge_le`, `exists_prob_eigenvectorResidual_sq_ge_le`, `min_prob_eigenvectorResidual_sq_ge_le_of_hasLaw_uniformSphere`, `exists_prob_eigenvectorResidual_sq_ge_le_of_hasLaw_uniformSphere`, `exists_prob_eigenvectorResidual_sq_ge_sqrt_le`, `exists_prob_eigenvectorResidual_sq_lt_sqrt_ge`, `exists_prob_eigenvectorResidual_sq_ge_sqrt_le_of_hasLaw_uniformSphere`, `exists_prob_eigenvectorResidual_sq_lt_sqrt_ge_of_hasLaw_uniformSphere`, `exists_prob_eigenvectorResidual_sq_lt_of_prob`, `exists_prob_eigenvectorResidual_sq_lt_of_prob_of_hasLaw_uniformSphere`, `inf_integral_eigenvectorResidual_sq_le`, `integral_min_eigenvectorResidual_sq_le`, `ae_isLittleO_min_eigenvectorResidual_sq`, `isBigO_min_abs_algTau_of_tendsto`, `ae_isBigO_min_abs_algTau_of_hasLaw_uniformSphere`, `prob_gt_expectation_bound_min_eigenvectorResidual_sq_pos_det`, `prob_gt_expectation_bound_min_eigenvectorResidual_sq_pos_uniform` |
| App Lem A.1 (`lem:lower-bound-reg-inc-Beta`) | `lower_bound_reg_inc_Beta` |
| Sec 3 Analytical benchmarks & Fig 3 (`fig:circle-convergence-algorithm`) | `failImpOp`, `opNorm_failImpOp`, `isBigO_failImpLambdaMax_div_failImpLambdaMin_sub_one`, `norm_gaussUpdate_eq_opNorm_of_fin_two`, `ae_norm_gaussUpdate_eq_opNorm_of_fin_two`, `diag110Op`, `finrank_leadingSingularSpace_diag110Op`, `rowUnitOp`, `opNorm_rowUnitOp`, `gramOp_rowUnitOp_apply`, `diag321Op`, `intended_domain_joint_pipeline` |

## Formalization Notes

This section records mathematical subtleties encountered when formalizing `arxiv_resubmission_revision1.tex` (`arXiv:2410.08297v3`, Jonas Bresch, Dirk A. Lorenz, Felix Schneppe, Maximilian Winkler, *"Matrix-Free Stochastic Calculation of Operator Norms Without Using Adjoints"*, DOI `https://doi.org/10.1137/25m1772277`).

---

### 1. Polar-angle condition in Lemma 2.17 (`arxiv_resubmission_revision1.tex:1086-1116`)

#### Source statement
Lemma 2.17 states that for any $\theta > 0$ and $v, \tilde{v} \in \mathbb{S}^{d-1}$, defining $B_{\theta}(\tilde{v}) := \{w \in \mathbb{S}^{d-1} \mid \langle w, \tilde{v} \rangle \ge \cos\theta\}$ and
$$D_v := \left\{x \in \{v\}^\perp \cap \mathbb{S}^{d-1} \;\middle|\; \frac{v + \tau x}{\|v + \tau x\|} \in B_\theta(\tilde{v}) \cup B_\theta(-\tilde{v}) \text{ for some } \tau \in \mathbb{R}\right\},$$
there exists a constant $p_{\theta, d} > 0$ independent of $v, \tilde{v}$ such that $\inf_{v \in \mathbb{S}^{d-1}} \mathcal{U}_v(D_v) = p_{\theta, d} > 0$, with the proof writing $p_{\theta, d} \ge \mathrm{I}_{\sin^2\theta}(\frac{d-2}{2}, \frac{1}{2}) > 0$.

#### Discrepancy at multiples of $2\pi$
Because $\cos\theta$ is $2\pi$-periodic, the literal hypothesis $\theta > 0$ allows $\theta = 2\pi k$ ($k \in \mathbb{Z}_{>0}$), where $\cos\theta = 1$ and $\sin\theta = 0$. At $\theta = 2\pi$, $B_{2\pi}(\tilde{v}) = \{\tilde{v}\}$; whenever $\langle v, \tilde{v} \rangle = 0$, every normalized combination $w = \frac{v + \tau x}{\|v + \tau x\|}$ with $x \in \{v\}^\perp$ satisfies $\langle v, w \rangle = \|v + \tau x\|^{-1} > 0$, so $w \neq \pm \tilde{v}$. Thus $D_v = \emptyset$ and $\mathcal{U}_v(D_v) = 0$. In particular, for all $d \ge 2$, $\inf_{v \in \mathbb{S}^{d-1}} \mathcal{U}_v(D_v) = 0$ at $\theta = 2\pi$ (and in dimension $d \ge 3$, where Appendix A defines $\mathrm{I}_x(\frac{d-2}{2}, \frac{1}{2})$ with positive parameters, $\mathrm{I}_{\sin^2(2\pi)}(\frac{d-2}{2}, \frac{1}{2}) = \mathrm{I}_0(\frac{d-2}{2}, \frac{1}{2}) = 0$, failing the strict $> 0$ assertion at `arxiv_resubmission_revision1.tex:1114`).

#### Compiling counterexamples (`SphericalCapBound.lean`)
- `Papers.arxiv_2410_08297.polarCapDirsSphere_two_pi_eq_empty_of_inner_zero`: whenever $\|v\| = \|\tilde{v}\| = 1$ and $\langle v, \tilde{v} \rangle = 0$, `polarCapDirsSphere (2 * Real.pi) v v_tilde = ∅`.
- `Papers.arxiv_2410_08297.not_inf_polarCapDirsSphere_eq_const_at_two_pi`: for every $d \ge 2$, there is no $p > 0$ equal to $\inf_{v \in \mathbb{S}^{d-1}} \mathcal{U}_v(D_v)$ at $\theta = 2\pi$.

#### Formalized repair (`SphericalCapBound.lean`)
- Adding the non-trivial polar-angle guard $\cos\theta < 1$ (equivalently $\theta \notin 2\pi\mathbb{Z}$, automatically satisfied whenever $\theta \in (0, 2\pi)$ or $\theta \in (0, \pi]$) makes both strict positivity of $p_{\theta, d}$ and the regularized incomplete Beta lower bound valid in all dimensions $d \ge 2$:
  - `Papers.arxiv_2410_08297.inf_polarCapDirsSphere_eq_const` (under `hd : 2 ≤ d` and `hθ_cos : Real.cos θ < 1`),
  - `Papers.arxiv_2410_08297.inf_polarCapDirsSphere_eq_const_of_lt_two_pi` ($\theta \in (0, 2\pi)$),
  - `Papers.arxiv_2410_08297.inf_polarCapDirsSphere_eq_const_of_le_pi` ($\theta \in (0, \pi]$), and
  - `Papers.arxiv_2410_08297.regularizedIncompleteBeta_le_polarCapDirsSphere_of_lt_two_pi`.
- In the proof of Theorem 2.19, Lemma 2.17 is applied at an angle $\theta \in (0, \pi/2)$, where $\cos\theta < 1$ holds, so all downstream convergence theorems hold verbatim.

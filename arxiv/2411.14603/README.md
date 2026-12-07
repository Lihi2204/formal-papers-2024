# Dynamics of an LPAA Model for *Tribolium* Growth: Insights into Population Chaos (`arXiv:2411.14603v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, standard Lean axioms Lean 4 formalization of:

> Samantha J. Brozak, Sophia Peralta, Tin Phan, John D. Nagy, and Yang Kuang,
> *Dynamics of an LPAA model for Tribolium growth: Insights into population chaos*,
> SIAM Journal on Applied Mathematics 84(6), 2300–2320 (2024; accepted 23 July 2024),
> `arXiv:2411.14603v1` (submitted 21 November 2024).

## Source & Attribution

- **Title**: *Dynamics of an LPAA model for Tribolium Growth: Insights into Population Chaos*
- **Author(s)**: Samantha J. Brozak, Sophia Peralta, Tin Phan, John D. Nagy, Yang Kuang
- **Copyright**: Copyright © 2024 Samantha J. Brozak, Sophia Peralta, Tin Phan, John D. Nagy, Yang Kuang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14603v1 (`arXiv:2411.14603v1`, submitted 21 November 2024); DOI: https://doi.org/10.1137/24M1633881; SIAM Journal on Applied Mathematics 84(6), 2300–2320 (2024; accepted 23 July 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Four-Layer Architecture

1. **Layer 1 (`Mathlib`)**: Real exponential/logarithmic calculus, Fréchet derivatives (`HasFDerivAt`, `fderiv`), matrix Frobenius norms, Gelfand spectral radius, and topological/filter `limsup` theory.
2. **Layer 2 (`TauCeti`)**: Nonnegative, irreducible, and primitive matrix Perron–Frobenius theory (`TauCeti.LinearAlgebra.Matrix.PerronFrobenius.{Nonnegative, Irreducible, Primitive}`).
3. **Layer 3 (`PaperLib`)**:
   - `PaperLib.Dynamics.DifferenceEquation.Stability` (+ `PaperLib/Dynamics/DifferenceEquation`): Topological and normed discrete-time Lyapunov, local asymptotic, and global asymptotic stability (`Dynamics.IsDiscreteLyapunovStableIn`, `Dynamics.IsDiscreteLocallyAsymptoticallyStable`, `Dynamics.IsDiscreteGloballyAsymptoticallyStableIn`), Cushing–Zhou irreducible strict subinvariance (`Matrix.perronRoot_lt_of_isIrreducible_mulVec_le_of_lt`), nonlinear Schur linearization via Stein's Lyapunov equation (`Dynamics.isDiscreteLocallyAsymptoticallyStable_of_isSchurStable`), nonnegative cone comparison, and supercritical Perron cone instability (`Dynamics.not_isDiscreteLyapunovStableIn_mulVec_of_continuousAt`).
   - `PaperLib.Dynamics.DifferenceEquation.MonotoneDelay`: Autonomous $m$-step delay difference equations (`Dynamics.IsDelaySolution`, `Dynamics.delayOrbit`), affine dissipative geometric and guarded `limsup` ceilings (`Dynamics.isBoundedUnder_and_limsup_le_of_nonneg_affine_rec`), and the Hautus–Bolis / Kuang–Cushing global convergence theorem for monotone delay operators with strict diagonal negative feedback (`Dynamics.tendsto_of_isDelaySolution_monotone`).
4. **Layer 4 (`Papers/arxiv_2411_14603/`, namespace `Papers.arxiv_2411_14603`)**:
   - `Model.lean`: Classical 3-stage LPA and 4-stage LPAA maps, state-dependent projection matrix, Ricker ceiling, compact positively invariant absorbing region $\Omega$, 3-step orbit absorption and global boundedness (with sharpness witness at $c_1 = c_2 = 0$), net reproductive threshold $R_0$, and full `↔` / `∃!` classifications of equilibria $E^0$ and $E^*$.
   - `LocalStability.lean`: Inherent projection matrix $P(E^0)$, sixth-power positivity and primitivity, Perron–Frobenius spectral properties and $R_0$ trichotomy, LPAA Jacobian and Fréchet derivative, Theorem 5.1 local/global stability and supercritical instability of $E^0$, Theorem 6.1 local asymptotic stability of $E^*$ (plus $c_2 = 0$ specialization), and Section 8 trajectory Jacobian cocycle and Dennis et al. rescaled finite-time Lyapunov exponents.
   - `GlobalStability.lean`: Finite-time strict positivity of nontrivial nonnegative trajectories, scalar 3-delay mature-adult reduction and diagonal negative feedback, guarded `limsup` ceiling, calculus-free monotonicity on $[0, 1/c_1]^4$ and $(0, 1/c_1)^4$, Theorem 7.1 global asymptotic stability on $\mathbb{R}_+^4 \setminus \{0\}$ (for $c_2 > 0$ and $c_2 = 0$) with exact `↔ x₀ ≠ 0` basin characterizations, and strict analytical containment of the global stability threshold inside the local stability threshold.
   - `StabilityRegimes.lean`: Unified supercritical global-and-local stability regime synthesis across $c_2 > 0$ and $c_2 = 0$, positive-interior global asymptotic stability, finite-time Jacobian cocycle Lyapunov upper bounds, fitted Table 2 median *Tribolium confusum* parameterization (`Papers.arxiv_2411_14603.lpaaFittedMedianStep` with $70 < R_0 < 71$), and representative supercritical and subcritical biological parameter slices.

## Source Correspondence

| Source location | Mathematical content | Lean module & main declarations (`Papers.arxiv_2411_14603.*`) |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1.1) | 3-stage LPA map and linear cannibalism-free matrix | `Model.lean`: `lpaStep`, `lpaLinearMatrix`, `lpaStep_zero_cannibalism_eq_mulVecLin` |
| Sec. 2, Eq. (2.1) | 4-stage LPAA map and nonnegativity | `Model.lean`: `lpaaStep`, `lpaaStep_nonneg`, `iterate_lpaaStep_nonneg` |
| Sec. 3, Table 2 | Fitted median *Tribolium confusum* LPAA parameterization ($70 < R_0 < 71$, absorbing box, extinction instability, unique positive steady state) | `StabilityRegimes.lean`: `lpaaFittedMedianStep`, `lpaaFittedMedian_reproductionNumber_bounds`, `lpaaFittedMedian_regime_summary` |
| Sec. 4 (projection matrix) | State-dependent projection matrix $\mathbf{P}(\mathbf{x})$ and domination by $\mathbf{P}(\mathbf{E}^0)$ | `Model.lean`: `lpaaProjMatrix`, `lpaaProjMatrix_mulVec`, `lpaaProjMatrix_le_zero`, `iterate_lpaaStep_le_pow_lpaaProjMatrix_zero_mulVec` |
| Sec. 4, Lemma 4.1 | Positive invariance of $\Omega$ and global orbit boundedness | `Model.lean`: `lpaaInvariantRegion`, `mapsTo_lpaaInvariantRegion`, `iterate_mem_lpaaInvariantRegion_of_three_le`, `isBounded_range_iterate_lpaaStep`, `not_isBounded_range_iterate_lpaaStep_of_c_eq_zero` |
| Sec. 4 (steady states) | Extinction state $\mathbf{E}^0$, positive state $\mathbf{E}^*$, and reproductive threshold $R_0 > 1$ | `Model.lean`: `lpaaReproductionNumber`, `lpaaExtinctionState`, `lpaaPositiveMature`, `lpaaPositiveState`, `isFixedPt_lpaaStep_iff`, `existsUnique_pos_isFixedPt_lpaaStep` |
| Sec. 5, Theorem 5.2 | Perron–Frobenius theorem, $(P(E^0))^6 > 0$, primitivity, and $r < 1 \iff R_0 < 1$ | `LocalStability.lean`: `pow_six_lpaaInherentMatrix_pos`, `isPrimitive_lpaaInherentMatrix`, `exists_pos_right_left_eigenvectors_lpaaInherentMatrix`, `norm_lt_perronRoot_lpaaInherentMatrix_of_mem_spectrum`, `perronRoot_lpaaInherentMatrix_lt_one_iff`, `witness_perronFrobenius_lpaaInherentMatrix` (via `TauCeti.LinearAlgebra.Matrix.PerronFrobenius`) |
| Sec. 5, Theorem 5.1 | Local & global asymptotic stability of $\mathbf{E}^0$ for $R_0 < 1$; instability for $R_0 > 1$ | `LocalStability.lean`: `isDiscreteLocallyAsymptoticallyStable_lpaaExtinctionState`, `isDiscreteGloballyAsymptoticallyStableIn_lpaaExtinctionState`, `not_isDiscreteLyapunovStableIn_lpaaExtinctionState`, `not_isDiscreteLyapunovStable_lpaaExtinctionState` |
| Sec. 6, Theorem 6.1 | Local asymptotic stability of $\mathbf{E}^*$ under `lpaaLocalStabilityBound` (and $c_2 = 0$) | `LocalStability.lean`: `lpaaLocalStabilityBound`, `pow_six_lpaaJacobian_lpaaPositiveState_pos`, `isSchurStable_lpaaJacobian_lpaaPositiveState`, `isDiscreteLocallyAsymptoticallyStable_lpaaPositiveState`, `isDiscreteLocallyAsymptoticallyStable_lpaaPositiveState_c₂_zero` |
| Sec. 7, Eq. (7.1), Eq. (7.2), and Theorem 7.1 | Scalar 3-delay recurrence Eq. (7.1), guarded `limsup` ceiling Eq. (7.2), monotonicity on $(0, 1/c_1)^4$, and global asymptotic stability of $\mathbf{E}^*$ (Theorem 7.1) | `GlobalStability.lean`: `lpaaDelayStep`, `isDelaySolution_lpaaStep_three`, `isBoundedUnder_and_limsup_iterate_lpaaStep_three_le`, `monotoneOn_lpaaDelayStep_Ioo`, `isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState`, `isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState_zero_c₂`, `lpaaGlobalStabilityBound_lt_local` |
| Sec. 7 (Fig. 4) & Sec. 8 | Trajectory Jacobian cocycle, Dennis et al. rescaled finite-time Lyapunov exponent, unified stability regimes, and biological parameter slices | `LocalStability.lean` & `StabilityRegimes.lean`: `lpaaJacobianCocycle`, `hasFDerivAt_iterate_lpaaStep`, `rescaledMatrixProduct`, `rescaledNormFactor`, `one_div_mul_sum_log_rescaledNormFactor_lpaaStep`, `exists_neg_lyapunov_bound_lpaaPositiveState`, `lpaa_global_stability_regime_summary`, `lpaaSupercriticalBio_global_stability_regime`, `lpaaSubcriticalBio_extinction_regime_summary` |

## Formalization Notes

- **Scalar delay recurrence (Section 7, Eq. (7.1))**: In the intermediate display immediately preceding Eq. (7.1), the source manuscript prints $(1 - \mu_l) A_2(t)$ before substituting $x_t = A_2(t+3)$, and immediately uses the intended adult survival factor $(1 - \mu_a) x_t$ in Eq. (7.1). The formalization (`iterate_add_four_lpaaStep_three`, `lpaaDelayStep`) uses $(1 - \mu_a)$.
- **Finite-step geometric comparison (Section 7, proof of Theorem 7.1)**: In the intermediate inequality leading to Eq. (7.2), the source manuscript omits the initial mature-adult factor $x_0 = A_2(3)$ multiplying $(1 - \mu_a)^{t+1}$ before taking $t \to \infty$. The formalization (`iterate_add_three_lpaaStep_three_le_geom`) retains the exact factor $A_2(3)$, leaving the asymptotic bound Eq. (7.2) unchanged.
- **Rescaled Jacobian product indexing (Section 8)**: In the prose display for Dennis et al.'s rescaling factor $s_t = \|\mathbf{J}_t \mathbf{S}_{t-1} \mathbf{S}_{t-2} \dots \mathbf{S}_t\|$, the trailing factor is printed as $\mathbf{S}_t$ instead of $\mathbf{S}_1$, while the same sentence gives the base case $s_1 = \|\mathbf{J}_1\|$ and $\mathbf{S}_1 = \mathbf{J}_1 / s_1$. The formalization (`rescaledMatrixProduct`, `rescaledNormFactor`) implements the intended telescoping recursion.
- **Parameter-domain generalizations**: Lemma 4.1 (`lpaaInvariantRegion`) generalizes the mature-adult slack $A_2(0)$ to any $M \ge 0$ and establishes finite-time absorption by $n = 3$ together with global orbit boundedness whenever $c_1 > 0$. Several stability theorems also relax the strict lower mortality bounds $0 < \mu_l, \mu_p < 1$ to $\mu_l < 1, \mu_p < 1$, covering the boundary case $\mu_p = 0$ used in Figure 4.

## Verification

- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s and zero custom axioms.

# Exact discretization, tight frames and recovery via D-optimal designs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: Felix Bartel, Lutz Kämmerer, Kateryna Pozharska, Martin Schäfer, and Tino Ullrich,
*"Exact discretization, tight frames and recovery via D-optimal designs"*, `arXiv:2412.02489v1`
(`paper_expand.tex`).

### 1. Non-Probability Measure Scaling in Proposition 2.1

- **Source location**: `arXiv:2412.02489v1`, Section 2 (Auxiliary tools),
  Proposition 2.1 (`paper_expand.tex` lines 241–320).
- **Note**: Proposition 2.1 assumes $(\psi_1, \dots, \psi_m)$ are orthonormal with respect to
  a general measure $\mu$ on $\Omega$, while in the Fubini evaluation (lines 302–318) only the $m$
  variables $x_{i_1}, \dots, x_{i_m}$ appearing in each Leibniz term are integrated against $\mu$ and
  the remaining $M - m$ coordinates $x_j$ are implicitly treated as having $\mu(\Omega) = 1$. For a
  general finite measure $\mu$, integrating out those $M - m$ uninvolved coordinates yields an
  extra factor $\mu(\Omega)^{M - m}$; Corollary 2.3 (line 325) subsequently
  states `[IsProbabilityMeasure μ]` explicitly.
- **Lean counterexample**: `Papers.arxiv_2412_02489.exists_counterexample_meandeterminant_nonprob`
  in `Papers/arxiv_2412_02489/AuxiliaryTools.lean`. On the compact interval $\Omega = [0, 2]$
  with subtype Lebesgue measure $\mu$ ($\mu([0, 2]) = 2$), taking $m = 1$, $M = 2$, and the
  constant continuous $L_2(\mu)$-orthonormal function $\psi_1(x) = 1 / \sqrt{2}$, the $M$-fold
  integral equals $2$ rather than $1$.
- **Amended statements**:
  - `Papers.arxiv_2412_02489.integral_det_empiricalGramian_finiteMeasure` establishes the identity
    with the factor $(\mu(\Omega))^{M - m}$ for any finite measure $\mu$.
  - `Papers.arxiv_2412_02489.integral_det_empiricalGramian` establishes the source formula when
    $\mu$ is a probability measure.

### 2. Uncentered Constant Extension in Proposition 3.1 Case 2

- **Source location**: `arXiv:2412.02489v1`, Section 3.0 (Discrete orthogonality and tight frames via $D$-optimal designs),
  lines 488–498 and Proposition 3.1 (`paper_expand.tex` lines 576–603).
- **Note**: When $\mathbf{1}_\Omega \notin V_n := \operatorname{span}_{\mathbb{C}}\{\varphi_1, \dots, \varphi_n\}$,
  Section 3 appends $\varphi_{n+1} := \mathbf{1}_\Omega$ ($m = n + 1$) and sets
  $\psi_k = \varphi_k / \sqrt{\eta_{n+1}}$. In Step 2 of Proposition 3.1 (lines 598–599), the proof
  sets $\gamma_{n+1} = 1$, $\gamma_1 = \dots = \gamma_n = 0$ and applies Corollary 2.3 to
  $(\psi_1, \dots, \psi_{n+1})$ with respect to $\mathrm{d}\nu = \eta_{n+1}\,\mathrm{d}\mu$.
  However, for $1 \le k \le n$ one has
  $\langle \psi_k, \psi_{n+1} \rangle_{L_2(\nu)} = \int_\Omega \varphi_k\,\mathrm{d}\mu$, so
  $(\psi_1, \dots, \psi_{n+1})$ is orthonormal in $L_2(\nu)$ if and only if
  $\int_\Omega \varphi_k\,\mathrm{d}\mu = 0$ for all $1 \le k \le n$ (that is, $\mathbf{1}_\Omega$ is
  $L_2(\mu)$-orthogonal to $V_n$). Likewise, condition (iv b) ($A_\alpha = I_{n+1}$) forces
  $\sum_i (\alpha_i / \eta_{n+1}(x_i)) \varphi_k(x_i) = 0$ for $1 \le k \le n$, which fails in
  general unless $\mathbf{1}_\Omega$ is first $L_2(\mu)$-orthogonalized against $V_n$.
- **Lean counterexample**: `Papers.arxiv_2412_02489.exists_counterexample_discr_orth_case_two`
  in `Papers/arxiv_2412_02489/RescaledDesigns.lean`. On the compact connected interval
  $\Omega = [0, 1]$ with Lebesgue probability measure $\mu$, taking $n = 1$ and
  $\varphi_1(x) = \sqrt{3}\,x$, $\varphi_1$ is continuous, linearly independent, and
  $L_2(\mu)$-orthonormal with $\mathbf{1}_{[0, 1]} \notin V_1$, so conditions (i), (ii a), (ii b),
  and (iii) of Proposition 3.1 all hold, yet every matrix $A$ in the convex hull of the rank-one
  rescaled extended Gramians satisfies $\det A \neq 1$ and $A \neq I_2$.
- **Amended statements**:
  - `Papers.arxiv_2412_02489.discr_orth_four_tfae` proves the unconditional four-way equivalence
    `(i) ↔ (ii a) ↔ (ii b) ↔ (iii)` by orthogonalizing $\mathbf{1}_\Omega$ against $V_n$ in
    $L_2(\mu)$.
  - `Papers.arxiv_2412_02489.discr_orth_tfae_of_one_mem` establishes the full six-way equivalence
    when $\mathbf{1}_\Omega \in V_n$.
  - `Papers.arxiv_2412_02489.discr_orth_tfae` establishes the full six-way equivalence
    characterizing $L_2(\mu)$-orthonormality of the extended system `extBasis φ`.

### 3. Node-Count Bound for Complex Subspaces in Corollary 4.4

- **Source location**: `arXiv:2412.02489v1`, Section 4 (Application: Exact Marcinkiewicz–Zygmund inequalities and quadrature),
  Corollary 4.4 (eq. (4.2), `paper_expand.tex` lines 961–991).
- **Note**: Corollary 4.4 states that for a complex-valued $n$-dimensional subspace
  $V_n \subset C(\Omega)$ and even $p$, there exist $N \le 2\binom{n + p - 1}{p}$ (with line 984 in
  the proof asserting $N \le \binom{n + p - 1}{p}$) and $N + 1$ nodes and nonnegative weights giving
  an exact $L_p$-MZ discretization on $V_n$. In the proof (line 977), the dimension bound is
  computed for $\operatorname{span}\{f \cdot g : f, g \in W_n\}$, whereas applying Theorem 4.1
  to $W_n$ requires $\dim \operatorname{span}\{f \cdot \overline{g} : f, g \in W_n\}$.
  Because conjugation is $\mathbb{R}$-linear rather than $\mathbb{C}$-linear, $f \cdot \overline{g}$
  contains mixed products of degree-$p/2$ monomials and their complex conjugates, whose span has
  dimension up to $\binom{n + p/2 - 1}{p/2}^2$; this exceeds $2\binom{n + p - 1}{p}$ whenever
  $n \ge 2$ and $p \ge 6$.
- **Lean counterexample**: `Papers.arxiv_2412_02489.exists_counterexample_even_mz_complex`
  in `Papers/arxiv_2412_02489/QuadratureAndMZ.lean`. On the compact space $\Omega = \mathrm{Fin}\,16$
  with uniform probability measure, for the $2$-dimensional complex subspace
  $V_2 = \operatorname{span}_{\mathbb{C}}\{1, z\}$ and even $p = 6$, the bound
  $2\binom{2 + 6 - 1}{6} = 14$ allows at most $N + 1 \le 15$ nodes, and a nonsingular
  $16 \times 16$ integer matrix modulo $5$ witnesses that no choice of $N + 1 \le 15$ nodes and no
  real weights can reproduce $\int |f|^6\,\mathrm{d}\mu$ on $V_2$.
- **Amended statements**:
  - `Papers.arxiv_2412_02489.exists_exact_even_mz_complex` proves exact even-$L_p$ discretization
    for arbitrary complex-valued subspaces $V_n \subset C(\Omega, \mathbb{C})$ with
    $N_0 \le \binom{n + p / 2 - 1}{p / 2}^2$ ($N_0 + 1$ nodes).
  - `Papers.arxiv_2412_02489.exists_exact_even_mz_real` proves the bound
    $N_0 \le \binom{n + p - 1}{p}$ ($N_0 + 1$ nodes) when $V_n \subset C(\Omega, \mathbb{R})$ is
    real-valued.

## Source & Attribution

- **Title**: *Exact discretization, tight frames and recovery via D-optimal designs*
- **Author(s)**: Felix Bartel, Lutz Kämmerer, Kateryna Pozharska, Martin Schäfer, Tino Ullrich
- **Copyright**: Copyright © 2024 Felix Bartel, Lutz Kämmerer, Kateryna Pozharska, Martin Schäfer, Tino Ullrich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.02489 (`arXiv:2412.02489v1`); DOI: https://doi.org/10.5802/smai-jcm.136; Centre Mersenne (Ann. Inst. Fourier / J. Éc. Polytech.)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes the mathematical definitions, constructions, propositions, theorems,
lemmas, and corollaries of Sections 2–5, the analytical results and concrete frequency-set
certifications of Section 6, and Section 7 of `arXiv:2412.02489v1` (`paper_expand.tex`) inside
`namespace Papers.arxiv_2412_02489`, **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero open-conjecture
assumptions.

Explicitly out of scope for formal Lean proof statements are the numerical optimization runs and
convergence plots in Section 6, together with the asymptotic floating-point operation-count
estimates ($\mathcal{O}(n \cdot N) \le c n^3$) in Theorem 7.1 and Section 7 remarks; the algebraic
double-sum formula (`samplingRecoveryContinuous_apply`) and sample-count bound $N \le n^2 + 1$
(`recoveryDesignNodeCount_le`) are formalized. Three mathematical statement discrepancies in
`arXiv:2412.02489v1` (Proposition 2.1, Proposition 3.1 Case 2, and Corollary 4.4) are documented
with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2412.02489v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root export | `Papers/arxiv_2412_02489.lean` | Imports and re-exports all 10 leaf modules |
| Section 2 (Auxiliary tools): Prop 2.1, Rem 2.2, Cor 2.3, Prop 2.4, Lem 2.5, Lem 2.6, Rem 2.7, Prop 2.8 | `Papers/arxiv_2412_02489/AuxiliaryTools.lean` | `integral_det_empiricalGramian_finiteMeasure`, `integral_det_empiricalGramian`, `exists_counterexample_meandeterminant_nonprob`, `exists_empiricalGramian_det_ge_one_sub`, `posSemidef_eq_one_of_det_eq_one_of_trace_eq_card`, `finrank_span_functions_eq_finrank_span_eval`, `finrank_pairConjSpan_eq_finrank_gramianRange`, `exists_conic_caratheodory_gramian`, `exists_convex_caratheodory_gramian` |
| Section 3.0 (Discrete orthogonality): Rescaled bases & Prop 3.1 | `Papers/arxiv_2412_02489/RescaledDesigns.lean` | `extDim`, `extBasis`, `christoffelEta`, `rescaledBasis`, `exists_isMaxOn_det_rescaledGramian`, `exists_discrete_orthonormal_of_measure`, `discr_orth_four_tfae`, `discr_orth_tfae_of_one_mem`, `discr_orth_tfae`, `exists_counterexample_discr_orth_case_two` |
| Section 3.0: Alg 1, Alg 2, Rem 3.2–3.4 | `Papers/arxiv_2412_02489/DiscreteOrthogonality.lean` | `dOptimalParsevalDesign`, `dOptimalRescaledDesign`, `frobeniusParsevalDesign`, `discr_orth_finite_four_tfae`, `discr_orth_finite_tfae`, `exists_discrete_parseval_frame_of_continuous_parseval`, `one_mem_convexHull_gramianRange_iff_mem_pointedCone_hull`, `exists_discrete_orthonormal_card_eq_finrank_of_one_mem` |
| Section 3.1 (Equal norm tight frames): Eq (3.8)–(3.9), `[KPUU24, Prop. 9]`, Thm 3.5, Alg 3, Rem 3.6–3.8 | `Papers/arxiv_2412_02489/EqualNormFrames.lean` | `det_one_add_smul_rankOneHermitian`, `norm_whitened_le_sqrt_of_isMaxOn_det`, `exists_dOptimal_equalNorm_parseval_frame`, `exists_pos_dOptimal_equalNorm_parseval_frame`, `exists_dOptimal_equalNorm_parseval_frame_of_finite`, `sup_le_sqrt_dim_mul_l2_of_whitened_frame`, `range_analysisMap_whitened_eq`, `exists_rowNormalized_range_analysisMap_ne` |
| Section 4 (MZ inequalities and quadrature): Thm 4.1, Cor 4.2, Thm 4.3, Cor 4.4 | `Papers/arxiv_2412_02489/QuadratureAndMZ.lean` | `finrank_span_mul_star_le_sq`, `exists_exact_l2_mz_of_subspace`, `exists_pos_exact_l2_mz_of_subspace`, `exists_exact_inner_discretization_of_subspace`, `exists_complex_tchakaloff_quadrature`, `exists_exact_even_mz_complex`, `exists_exact_even_mz_real`, `exists_counterexample_even_mz_complex` |
| Section 5.1 & Section 6: Torus trigonometric polynomials, difference sets, Thm 5.2, Cor 5.3, Frobenius objective & partial derivatives | `Papers/arxiv_2412_02489/TorusAliasing.lean` | `trigPolySubmodule`, `diffFinset`, `finrank_pairConjSpan_trigPolySubmodule`, `rectilinearGrid`, `IsCanonicalLatticeNodeSet`, `exists_card_two_violating_prob_exact_mz_on_rectilinearGrid`, `exists_card_eq_violating_exact_mz_for_latticeRules`, `exists_card_eq_violating_exact_lp_mz_for_addSubgroup`, `gramianFrobeniusObj`, `hasDerivAt_gramianFrobeniusObj_weight`, `hasDerivAt_gramianFrobeniusObj_mFourier_coord` |
| Section 5.1, Section 5.2 & Section 6: Cor 5.1, equidistant grids, benchmark frequency sets, Thm 5.5, Thm 5.6 | `Papers/arxiv_2412_02489/TorusAndSphere.lean` | `exists_pos_exact_l2_mz_torus`, `exists_exact_l2_mz_torus`, `equidistantGrid_exact_l2_mz_of_subset_freqCube`, `exp1L1Ball`, `exp1HyperbolicCross`, `exp1BadFreq2D`, `exp3BadFreq1D`, `finrank_unitSpherePolySubmodule`, `finrank_unitSpherePolySubmodule_le`, `exists_exact_even_mz_sphere`, `exists_exact_even_mz_sphere_complex`, `exists_exact_quadrature_sphere` |
| Section 7 (lines 1366–1386): Mercer Hilbert basis & sampling density $\omega_n$ | `Papers/arxiv_2412_02489/MercerBasis.lean` | `rkhsToContinuousMap`, `continuousToLpMap`, `mercerHilbertBasis`, `integral_norm_sq_rkhs`, `integral_kernel_diag`, `pos_sigma_of_lt_rank`, `recoveryDensity`, `recoveryDensity_eq_tail_series`, `one_half_le_recoveryDensity`, `orthonormal_rescaledEigenfunction` |
| Section 7 (lines 1382–1413): $D$-optimal design & factored recovery operator $S^{k,\mu}_{n,N}$ | `Papers/arxiv_2412_02489/SamplingRecovery.lean` | `recoveryDesignNodeCount`, `recoveryDesignNodeCount_le`, `recoveryDesign`, `recoverySystemMatrix`, `conjTranspose_mul_recoverySystemMatrix_eq_one`, `norm_adjointSystemMulMap_le`, `norm_eigenSynthesisMap`, `samplingRecoveryContinuous_apply`, `samplingRecoveryOp` |
| Section 7 (lines 1424–1456): Thm 7.1 & canonical `UnitAddCircle` witness | `Papers/arxiv_2412_02489/RKHSRecovery.lean` | `rkhs_sampling_recovery_bound`, `exists_mercer_rkhs_recovery_witness` |

## Verification

Every module builds under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2412_02489
lake exe axioms --module Papers.arxiv_2412_02489
```

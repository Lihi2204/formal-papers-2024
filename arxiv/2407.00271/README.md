# Minimum Reduced-Order Models via Causal Inference (`arXiv:2407.00271v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, identities, conservation laws, spectral and
Galerkin projection formulas, sparsity counts, parameter-estimation equivalences, and data
assimilation operators in Nan Chen and Honghu Liu, *"Minimum Reduced-Order Models via Causal
Inference"*, `arXiv:2407.00271v2`.

## Formalization Notes

The notes below record two statement discrepancies encountered when formalizing Nan Chen and Honghu Liu,
*"Minimum Reduced-Order Models via Causal Inference"* (`arXiv:2407.00271v2`,
`Chen_Liu24_manuscript_v2.tex`), together with machine-checked counterexamples on the paper's
actual carriers and sharp amended theorems.

---

### 1. Symmetrization of Nonlinear Triple-Product Coefficients in Equations (15)–(16) (`Sparse2`, `Sparse3`)

- **Compiled source location (`arXiv:2407.00271v2`)**: Section 3.1.1,
  Equations (13)–(16) (`\label{KSE_Galerkin_eig}`, `Chen_Liu24_manuscript_v2.tex` lines 253–279).
- **Note**: Equation (13) defines the bilinear
  advection operator as $B(u, v) = -\gamma u v_x$ (which differentiates only the second argument).
  Equations (15) and (16) then write
  \[
    \langle B(e_p^0, e_q^1), e_n^0 \rangle = \langle B(e_q^1, e_p^0), e_n^0 \rangle
    = \begin{cases}
      -\dfrac{\gamma \pi n}{\sqrt{2} L^{3/2}}, & n = p + q, \\[4pt]
      \dfrac{\gamma \pi (p - q)}{\sqrt{2} L^{3/2}}, & n = |p - q|, \\[4pt]
      0, & \text{otherwise},
    \end{cases}
  \]
  and similarly list symmetric expressions for $\langle B(e_p^\ell, e_q^\ell), e_n^1 \rangle$.
  Because $B(u, v) = -\gamma u v_x$ is not symmetric in $(u, v)$, the raw inner product
  $\langle B(e_p^0, e_q^1), e_n^0 \rangle$ is proportional to $2q$ rather than $p + q$ or $p - q$;
  for instance at $(p, q, n) = (1, 2, 1)$,
  $\langle B(e_1^0, e_2^1), e_1^0 \rangle = -4 \gamma \pi / (\sqrt{2} L^{3/2})$, whereas
  $\langle B(e_2^1, e_1^0), e_1^0 \rangle = +2 \gamma \pi / (\sqrt{2} L^{3/2})$, and their average
  is $\frac{1}{2}(-4 + 2)\gamma \pi / (\sqrt{2} L^{3/2}) = -\gamma \pi / (\sqrt{2} L^{3/2}) =
  \gamma \pi (1 - 2) / (\sqrt{2} L^{3/2})$. That is, the printed formulas in Equations (15) and
  (16) are the symmetrized coefficients
  $\langle B_{\mathrm{sym}}(e_p^{\ell_1}, e_q^{\ell_2}), e_n^\ell \rangle$ for
  $B_{\mathrm{sym}}(u, v) = \frac{1}{2}(B(u, v) + B(v, u))$ — which is the effective symmetric
  kernel contracting against $a_p^{\ell_1} a_q^{\ell_2}$ in the quadratic sum of Equation (13).
- **Lean counterexamples (valid for every `p : KSEParams`, including `paperKSEParams`)**:
  - `Dynamics.KSE.kseTripleCoeff_010_ne_100_swap` (`KSETripleProducts.lean`):
    $\langle B(e_1^0, e_2^1), e_1^0 \rangle \neq \langle B(e_2^1, e_1^0), e_1^0 \rangle$.
  - `Dynamics.KSE.kseTripleCoeff_010_ne_sparse2_formula` (`KSETripleProducts.lean`):
    $\langle B(e_1^0, e_2^1), e_1^0 \rangle \neq \gamma \pi (1 - 2) / (\sqrt{2} L^{3/2})$.
  - `Dynamics.KSE.kseTripleCoeff_010_ne_sparse2_sum_formula` (`KSETripleProducts.lean`):
    $\langle B(e_1^0, e_2^1), e_3^0 \rangle \neq -3 \gamma \pi / (\sqrt{2} L^{3/2})$.
  - `Dynamics.KSE.kseTripleCoeff_001_ne_sparse3_formula` (`KSETripleProducts.lean`):
    $\langle B(e_1^0, e_2^0), e_1^1 \rangle \neq \gamma \pi \cdot 1 / (\sqrt{2} L^{3/2})$.
- **Sharp amended statements**:
  - Raw coefficients for $B(u, v) = -\gamma u v_x$: `Dynamics.KSE.kseTripleCoeff_010`,
    `Dynamics.KSE.kseTripleCoeff_100`, `Dynamics.KSE.kseTripleCoeff_001`,
    `Dynamics.KSE.kseTripleCoeff_111` (`KSETripleProducts.lean`).
  - Symmetrized coefficients matching Equations (15)–(16) verbatim:
    `Dynamics.KSE.kseTripleCoeffSym_010`, `Dynamics.KSE.kseTripleCoeffSym_100`,
    `Dynamics.KSE.kseTripleCoeffSym_diag` (`KSETripleProducts.lean`).
  - Exact invariance of the Fourier-Galerkin ODE right-hand side (`KSE_Galerkin_eig`) and its
    295-term library sparsity count: `Dynamics.KSE.kseGalerkinQuad_eq_sym`,
    `Dynamics.KSE.kseGalerkinRHS_eq_sym`, `Dynamics.KSE.card_support_kseGalerkinLibCoeff`
    (`KSEFourierGalerkin.lean`).

---

### 2. Observed vs. Unobserved Subblocks in the EnKBF Gain Formula (`EnKBF_Variance`)

- **Compiled source location (`arXiv:2407.00271v2`)**: Section 3.4,
  Equation (24) and Equations (26)–(27) (`\label{EnKBF_Variance}`, `Chen_Liu24_manuscript_v2.tex` lines 497–528).
- **Note**: For an $n$-dimensional state partitioned into $r$ observed modes
  $\bm{y} \in \mathbb{R}^r$ (with drift $\bm{g}_1$ and noise amplitude $\boldsymbol{\sigma}_{11} \in
  \mathbb{R}^{r \times r}$) and $n - r$ unobserved modes $\bm{z} \in \mathbb{R}^{n - r}$ (with
  drift $\bm{g}_2$ and noise amplitude $\boldsymbol{\sigma}_{22} \in
  \mathbb{R}^{(n - r) \times (n - r)}$), Equation (26) writes
  \[
    \mathcal{N}(\bm{y}_{\mathrm{obs}}, \bm{Z})
    = \frac{1}{p - 1} \sum_{\ell = 1}^p
      (\bm{z}_\ell - \overline{\bm{Z}})
      \bigl(\bm{g}_2(\bm{y}_{\mathrm{obs}}, \bm{z}_\ell)
        - \overline{\bm{g}}_2(\bm{y}_{\mathrm{obs}}, \bm{Z})\bigr)^{\mathsf{T}} C^{-1},
    \qquad C = \boldsymbol{\sigma}_{22}\boldsymbol{\sigma}_{22}^{\mathsf{T}},
  \]
  and Equation (27) multiplies $\mathcal{N}(\bm{y}_{\mathrm{obs}}, \bm{Z})$
  against the $r$-dimensional observation innovation
  $[\bm{g}_1(\bm{y}_{\mathrm{obs}}, \bm{z}_i) - \dot{\bm{y}}_{\mathrm{obs}} +
  \boldsymbol{\sigma}_{11}\dot{\bm{W}}_{1,i}] \in \mathbb{R}^r$. As written,
  $\mathcal{N}(\bm{y}_{\mathrm{obs}}, \bm{Z})$ (`Dynamics.ROM.enkbfGainPaperWritten`) has type
  `Matrix (Fin (n - r)) (Fin (n - r)) ℝ` rather than `Matrix (Fin (n - r)) (Fin r) ℝ`, so the
  matrix-vector product in Equation (27) is rejected by dependent matrix typing whenever
  $n - r \neq r$ (in particular $20 - 3 = 17 \neq 3$ in the Section 3.4 KSE experiment). Moreover,
  even when $n - r = r = 1$ so the product is well-typed, an uncoupled unobserved drift
  $\bm{g}_2(\bm{y}, \bm{z}) = 0$ makes the written formula vanish identically regardless of a
  nonzero observation operator $\bm{g}_1(\bm{y}, \bm{z}) = H\bm{z}$, failing to recover the
  Kalman--Bucy filter gain $P_{zz} H^{\mathsf{T}}(\boldsymbol{\sigma}_{11}
  \boldsymbol{\sigma}_{11}^{\mathsf{T}})^{-1}$ (cf. Bergemann and Reich 2012, cited as `[10]`).
  Replacing $\bm{g}_2$ and $\boldsymbol{\sigma}_{22}\boldsymbol{\sigma}_{22}^{\mathsf{T}}$ in
  Equation (26) with the observed drift $\bm{g}_1$ and observed noise covariance
  $\boldsymbol{\sigma}_{11}\boldsymbol{\sigma}_{11}^{\mathsf{T}}$ yields an $(n - r) \times r$
  Kalman gain that matches Equation (27) for all $(n, r)$ and reduces to the exact Kalman--Bucy
  gain in the linear-Gaussian setting.
- **Lean counterexample (`PODAndEnKBF.lean`)**:
  - `Dynamics.ROM.enkbfGainPaperWritten_fails_linear_gaussian`: exhibits a concrete 2-member
    ensemble on $r = m = 1$ with invertible $\sigma_{11} = \sigma_{22} = I_1$, linear observation
    drift $g_1(y, z) = z$, and $g_2(y, z) = 0$, proving `enkbfGainPaperWritten` vanishes whereas the
    Kalman--Bucy gain `enkbfGain` is strictly positive ($2 \neq 0$).
- **Sharp amended statements (`PODAndEnKBF.lean`)**:
  - `Dynamics.ROM.enkbfGain` and `Dynamics.ROM.enkbfDrift`: well-typed $(n - r) \times r$ EnKBF
    gain using $g_1$ and $(\sigma_{11} \sigma_{11}^{\mathsf{T}})^{-1}$ and the resulting ensemble
    drift for arbitrary dimensions $(r, m)$ and ensemble size $p$.
  - `Dynamics.ROM.enkbfGain_affine`: proves that for any affine observation drift
    $g_1(y, z) = H z + c$, `enkbfGain` equals the exact sample Kalman--Bucy gain
    `ensembleSampleCov Z * Hᵀ * (σ₁₁ * σ₁₁ᵀ)⁻¹`.

## Source & Attribution

- **Title**: Minimum Reduced-Order Models via Causal Inference
- **Authors**: Nan Chen and Honghu Liu
- **Copyright**: Copyright © 2024 Nan Chen and Honghu Liu (retained under license)
- **Source**: https://arxiv.org/abs/2407.00271 (`arXiv:2407.00271v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind,
  as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2407_00271.lean` and
  `Papers/arxiv_2407_00271/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2407.00271v2` by translating its mathematical
  definitions, equations, and analytical derivations into machine-checked Lean 4 statements and
  proofs. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Mathematical Scope

All formalized results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external `megatheorem` axioms and zero open-conjecture hypotheses:

- **Included analytical content**:
  - Multivariate Lebesgue differential entropy, multivariate Gaussian differential entropy,
    covariance-constrained Gaussian maximum-entropy rigidity, logarithm base conversion, and
    Gaussian conditional mutual information (causation entropy) with chain-rule cancellation,
    Koteljanskii nonnegativity, symmetry, Schur-complement representation, conditional
    independence characterization, and confounded-correlation versus direct-causation witnesses
    (`PaperLib/InformationTheory/Entropy/MultivariateGaussian.lean`).
  - The `n × M` causation entropy matrix in nats, bits (`1 nat = log₂(e) bits`), and general
    logarithm base `b`, known-drift conditioning `C_{f_m → adot_i | ([F \ f_m], Q)}`, and monotone
    uniform and per-equation cutoff-threshold supports feeding the sparse ROM design matrix
    (`CausationEntropy.lean`).
  - Sparse ROM design matrix `M(a)`, constant-forcing augmentation `[M(a)  I_n]`, known-drift
    decomposition `M(a) Θ + Q(a)`, and exact equivalence between diagonal-noise Gaussian
    maximum-likelihood estimation and decoupled per-equation unweighted ordinary least squares
    (`PODAndEnKBF.lean`).
  - One-dimensional periodic Kuramoto--Sivashinsky differential operators, spatial-average and
    quadratic kinetic energy conservation, `L²([0, L])`-orthonormal sine/cosine Fourier eigenbasis,
    eigenvalue spectrum `β_n`, and the six unstable directions (`n ∈ {1, 2, 3}`, `ℓ ∈ Fin 2`) in
    the benchmark chaotic regime `(ν, D, L, γ) = (8, 1, 20π, 1)` (`KSEOperators.lean`).
  - Exact raw and symmetrized Fourier triple-product interaction integrals across all eight
    cosine/sine parity triples, invariance of the `2N`-dimensional Fourier-Galerkin ODE system
    under symmetrization, discrete Parseval and nonlinear kinetic energy conservation, canonical
    `d + d(d+1)/2`-element linear-plus-quadratic feature library (`230` for `d = 20`), and the
    closed-form nonzero support count `2N + 3N(N-1)/2 + 2⌊N²/4⌋ + N(N-1)` (`295` out of `4600` for
    `N = 10`) (`KSETripleProducts.lean`, `KSEFourierGalerkin.lean`).
  - POD-Galerkin `L²([0, L])` projection operators, Parseval identity, symmetry of the projected
    fourth-order linear KSE operator (`A_{nj} = A_{jn}`) via integration by parts, and nonlinear
    POD kinetic energy conservation (`∑_{n,i,j} B_{ij}^n a_i a_j a_n = 0`) (`PODAndEnKBF.lean`).
  - Continuous-time Ensemble Kalman--Bucy Filter (EnKBF) sample mean, sample covariance, sample
    cross-covariance, collapsed-ensemble behavior, exact linear-Gaussian reduction to the classical
    Kalman--Bucy gain `P_{zz} H^T (σ_{11} σ_{11}^T)⁻¹`, and counterexamples + amended formulation
    for the printed gain equation (`PODAndEnKBF.lean`).
- **Empirical simulations not formalized as theorems**: Numerical time-stepping experiments shown
  in Figures 1--9 (ETDRK4 pseudo-spectral KSE trajectories, RK4 / Euler--Maruyama sample paths,
  numerical Lyapunov exponents `0.0087, 0.0066, 0.0049`, and empirical chaotic-attractor PDFs and
  autocorrelation curves) are computational illustrations rather than analytical theorem
  statements; every analytical equation, conservation law, and exact combinatorial count underlying
  those experiments is formalized here.

## Section-to-Module Mapping

| Paper Section (`arXiv:2407.00271v2`) | Module | Key Formalized Objects & Theorems |
|:--- |:--- |:--- |
| §2.1--2.2 (`Sec_CEM_overview`, `Subsec:Causality`, Eqs. `Library`--`Entropy_Gaussians`) | `CausationEntropy.lean` (via `PaperLib.InformationTheory.Entropy.MultivariateGaussian`) | `romCausationEntropyNat`, `romCausationEntropyBit`, `romCausationEntropyBit_eq_logb_exp_mul_nat`, `romCausationEntropyNat_eq_diffEntropy_comb`, `romCausationEntropyBit_nonneg`, `romCausationEntropyNat_symm`, `romCausationEntropyBit_eq_zero_iff_schur_offdiag_zero`, `thresholdSupport`, `card_activeTerm_threshold_antitone`, `thresholdSupport_invariant_of_pos_scale` |
| §2.3 (`Subsec:ParameterEstimation`, Eqs. `Identified_Model`, `RHS_Model`) | `PODAndEnKBF.lean`, `CausationEntropy.lean` | `ActiveTerm`, `romDesignMatrix`, `augDesignMatrix`, `augDesignMatrix_mulVec_augParam`, `romDriftWithKnown`, `romCausationEntropyWithKnown`, `romDiagGaussianNLL_eq_sum_olsObjective`, `isMinOn_romDiagGaussianNLL_iff_of_diag_noise` |
| §3.1, §3.1.1, §3.1.3 (`Eq_KSE`--`Modes_KSE`, `Table_Regime`) | `KSEOperators.lean` | `KSEParams`, `paperKSEParams`, `kseLinearOp`, `kseQuadB`, `kse_mean_zero_conserved`, `kseQuadB_energy_conserved`, `kseMode`, `kseMode_orthonormal`, `kseMode_eigenfunction`, `kseEigenvalue_paperKSEParams_pos_iff` |
| §3.1.1 (Eqs. `Sparse1`--`Sparse3`) | `KSETripleProducts.lean` | `kseTripleCoeff`, `kseTripleCoeffSym`, `kseTripleCoeff_000`--`kseTripleCoeff_111`, `kseTripleCoeffSym_010`, `kseTripleCoeffSym_100`, `kseTripleCoeffSym_diag`, `kseTripleCoeff_010_ne_100_swap` |
| §3.1.1, §3.2, §3.3 (`Eq_uG_eigen`, `KSE_Galerkin_eig`, `Eq_library_order`) | `KSEFourierGalerkin.lean`, `CausationEntropy.lean` | `kseGalerkinField_energy`, `kseGalerkinRHS_eq_sym`, `kseGalerkinQuad_energy_conserved`, `QuadLibIdx`, `card_quadLibIdx_20`, `kseGalerkinRHS_eq_sum_libCoeff`, `card_support_kseGalerkinLibCoeff`, `card_support_kseGalerkinLibCoeff_paper`, `ksePaperMismatchRate_eq` |
| §3.1.2 (`Sec_Galerkin_POD`, Eqs. `KSE_Galerkin_POD`--`Eq_uG_POD`) | `PODAndEnKBF.lean` | `podLinearMatrix`, `podQuadTensor`, `podField_energy_eq_sum_sq`, `podLinearMatrix_isSymm`, `podQuadTensor_energy_conservation`, `podGalerkinRHS_energy_balance` |
| §3.4 (`Sec_DA_results`, Eqs. `Identified_Model_recall`--`Eq_EnKBF`) | `PODAndEnKBF.lean` | `ensembleMean`, `ensembleSampleCov_posSemidef`, `ensembleCrossCov`, `enkbfGain`, `enkbfDrift`, `enkbfGain_affine`, `enkbfGainPaperWritten`, `enkbfGainPaperWritten_fails_linear_gaussian` |

See `## Formalization Notes` for details on the two statement discrepancies in Equations `Sparse2`--`Sparse3`
and `EnKBF_Variance`.

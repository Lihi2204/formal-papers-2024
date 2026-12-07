# Formalization of *Graph Neural Preconditioners for Iterative Solutions of Sparse Linear Systems*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical theory in Jie Chen, *Graph Neural Preconditioners for Iterative Solutions of Sparse Linear Systems* (`arXiv:2406.00809v3`, submitted 2024-06-02, updated 2025-01-26, ICLR 2025 camera-ready).

## Formalization Notes

Source: Jie Chen, *Graph Neural Preconditioners for Iterative Solutions of Sparse Linear Systems*, `arXiv:2406.00809v3` (submitted 2024-06-02, updated 2025-01-26; ICLR 2025 camera-ready `iclr2025_conference.tex`).

---

### 1. Statement Discrepancy: Scale-Equivariance Under Negative Scalars (Section 2.3)

- **Source location**: `iclr2025_conference.tex`, Section 2.3 (*Scale-Equivariant Graph Neural Preconditioner*), lines 206–211, Equation (8).
- **Source statement**: For an $n$-dimensional input vector $\mathbf{b}$ with Euclidean norm $\tau = \|\mathbf{b}\|_2$, the paper defines the scaling and back-scaling operators
  $$s(\cdot) = \frac{\sqrt{n}}{\tau}\cdot \quad\text{and}\quad s^{-1}(\cdot) = \frac{\tau}{\sqrt{n}}\cdot,$$
  defines the preconditioner $\mathbf{M}(\mathbf{b}) = s^{-1}(F(s(\mathbf{b})))$ where $F : \mathbb{R}^n \to \mathbb{R}^n$ is the ReLU-activated graph neural network backbone, and states on line 211:
  > *"Clearly, $s$ guarantees scale-equivariance; i.e., $\mathbf{M}(\alpha \mathbf{b}) = \alpha \mathbf{M}(\mathbf{b})$ for any scalar $\alpha \ne 0$."*

- **Mathematical analysis**: Because $\tau = \|\mathbf{b}\|_2 \ge 0$ satisfies $\|\alpha \mathbf{b}\|_2 = |\alpha| \|\mathbf{b}\|_2$, for every $\mathbf{b} \ne \mathbf{0}$ and every scalar $\alpha \ne 0$ we have
  $$s(\alpha \mathbf{b}) = \frac{\sqrt{n}}{|\alpha| \|\mathbf{b}\|_2}(\alpha \mathbf{b}) = \operatorname{sgn}(\alpha)\, s(\mathbf{b}),$$
  and therefore
  $$\mathbf{M}(\alpha \mathbf{b}) = s^{-1}(F(s(\alpha \mathbf{b}))) = |\alpha| \frac{\|\mathbf{b}\|_2}{\sqrt{n}}\, F(\operatorname{sgn}(\alpha)\, s(\mathbf{b})).$$
  - **Positive scalars ($\alpha > 0$)**: Since $|\alpha| = \alpha$ and $\operatorname{sgn}(\alpha) = 1$, the identity $\mathbf{M}(\alpha \mathbf{b}) = \alpha \mathbf{M}(\mathbf{b})$ holds unconditionally for every backbone map $F : \mathbb{R}^n \to \mathbb{R}^n$ (`Papers.arxiv_2406_00809.scaleEquivariantOperator_smul_pos`).
  - **Negative scalars ($\alpha < 0$, such as $\alpha = -1$)**: Since $|\alpha| = -\alpha$ and $\operatorname{sgn}(\alpha) = -1$, equivariance $\mathbf{M}(\alpha \mathbf{b}) = \alpha \mathbf{M}(\mathbf{b})$ holds for all $\alpha \ne 0$ and $\mathbf{b} \in \mathbb{R}^n$ if and only if $F$ is odd on the sphere of radius $\sqrt{n}$:
    $$F(-\mathbf{u}) = -F(\mathbf{u}) \quad \text{for all } \mathbf{u} \in \mathbb{R}^n \text{ with } \|\mathbf{u}\|_2 = \sqrt{n}$$
    (`Papers.arxiv_2406_00809.scaleEquivariantOperator_smul_iff_odd_on_sphere`).
  - Because $\operatorname{ReLU}(z) = \max(0, z)$ is positively homogeneous ($\operatorname{ReLU}(\alpha z) = \alpha \operatorname{ReLU}(z)$ for $\alpha \ge 0$) rather than odd ($\operatorname{ReLU}(-z) \ne -\operatorname{ReLU}(z)$ for $z \ne 0$), a ReLU-activated GNN backbone $F$ is generally not odd on $\sqrt{n}\mathbb{S}^{n-1}$, and $\mathbf{M}(-\mathbf{b}) \ne -\mathbf{M}(\mathbf{b})$ in general.

- **Lean counterexample**: In `Papers/arxiv_2406_00809/GraphNeuralPreconditioner.lean`, the theorem `Papers.arxiv_2406_00809.exists_gnpPreconditioner_not_neg_equivariant` constructs an explicit counterexample consisting of the invertible non-symmetric matrix
  $$A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathbb{R}^{2 \times 2}$$
  (with Gershgorin scale factor $\gamma = 2$, so $\widehat{A} = A / 2$), a zero-bias ReLU `GNPArchitecture 1 1 1` with scalar weights $W_1 = W_2 = U^{(1)} = [1]$ and $W^{(1)} = [0]$, and the vector $\mathbf{b} = (1, 0)^{\top} \in \mathbb{R}^2$. Evaluating the preconditioner gives
  $$\mathbf{M}(\mathbf{b}) = \begin{pmatrix} 1 \\ 0 \end{pmatrix} \quad\text{and}\quad \mathbf{M}((-1)\mathbf{b}) = \begin{pmatrix} 0 \\ 0 \end{pmatrix} \ne (-1)\mathbf{M}(\mathbf{b}).$$

- **Sharp formulation**: With ReLU nonlinearities, $\mathbf{M}(\alpha \mathbf{b}) = \alpha \mathbf{M}(\mathbf{b})$ holds for all $\alpha > 0$ (which suffices for positive norm normalization of right-hand sides). Full nonzero scalar equivariance ($\alpha \ne 0$) holds if and only if $F$ is odd on $\sqrt{n}\mathbb{S}^{n-1}$—for example, when using an odd activation function such as $\tanh$ in zero-bias layers, or by antisymmetrizing $\widetilde{F}(\mathbf{u}) = \tfrac{1}{2}(F(\mathbf{u}) - F(-\mathbf{u}))$.

---

### 2. Minor Notational and Typographical Notes

1. **Matrix dimensions of $\mathbf{Z}_m$ (Section 2.1, line 104)**:
   Line 104 writes $\mathbf{Z}_m = [\mathbf{z}_1, \ldots, \mathbf{z}_m] \in \mathbb{R}^{n \times n}$ for the matrix of $m$ preconditioned search directions $\mathbf{z}_j = \mathbf{M}(\mathbf{v}_j)$. As noted immediately afterward in the same sentence ("contains $m$ columns") and as consistently typed in Equation (1) ($\mathbf{A}\mathbf{Z}_m = \mathbf{V}_{m+1}\overline{\mathbf{H}}_m$) and Appendix B Algorithm 1 (line 435), $\mathbf{Z}_m$ has dimensions $\mathbb{R}^{n \times m}$ (which equals $\mathbb{R}^{n \times n}$ only when $m = n$). The formalization types `nonlinearPrecondBasis` as `Matrix I (Fin m) ℝ`.

2. **Grouping parentheses in `Iter-AUC` (Section 3, line 241)**:
   Line 241 writes
   $$\text{Iter-AUC} = \sum_{i=0}^{\text{iters}} \log_{10} r_i - \log_{10} \texttt{rtol},$$
   without grouping brackets around the summand $\log_{10} r_i - \log_{10} \texttt{rtol}$ inside the sum. By comparison with the bracketed integrand and summand in `Time-AUC` on lines 248–249,
   $$\text{Time-AUC} = \int_0^T [\log_{10} r(t) - \log_{10} \texttt{rtol}] \, dt \approx \sum_{i=1}^{\text{iters}} [\log_{10} r_i - \log_{10} \texttt{rtol}] (t_i - t_{i-1}),$$
   the intended discrete metric is $\sum_{i=0}^{\text{iters}} (\log_{10} r_i - \log_{10} \texttt{rtol})$, which is formalized in `Papers.arxiv_2406_00809.iterAUC`.

3. **General complex focal-ellipse parameters (Appendix D, lines 466–482)**:
   Appendix D states the Chebyshev minimax bound $\epsilon^{(m)}(\Sigma) \le C_m(a/d) / C_m(c/d)$ and asymptotic convergence factor $(a + \sqrt{a^2 - d^2}) / (c + \sqrt{c^2 - d^2})$ for a focal ellipse $E(c, d, a)$ excluding the origin. For general complex parameters $c, d \in \mathbb{C}$ with $\|d\| \le a$ and $0 \notin E(c, d, a)$—covering $c < 0$, vertical-axis ellipses ($d \in i\mathbb{R}$), and circular disks ($d = 0$, $0 \le a < \|c\|$)—the formalization defines:
   - `chebyshevEllipseBound c d a m`: $T_m(a / \|d\|) / \|T_m(c / d)\|$ for $d \ne 0$, and its circular limit $(a / \|c\|)^m$ for $d = 0$;
   - `complexEllipseConvergenceRate c d a`: $(a + \sqrt{a^2 - \|d\|^2}) / (C_{\mathrm{eff}}(c, d) + \sqrt{C_{\mathrm{eff}}(c, d)^2 - \|d\|^2})$ where $C_{\mathrm{eff}}(c, d) = (\|c - d\| + \|c + d\|)/2$, which specializes to $(a + \sqrt{a^2 - d^2}) / (|c| + \sqrt{c^2 - d^2})$ for real $c, d$, to $(a + \sqrt{a^2 - d_0^2}) / (|c| + \sqrt{c^2 + d_0^2})$ for vertical-axis $d = i d_0$, and to $a / \|c\|$ for $d = 0$.
   Asymptotically ($\|d\| < a$), the ratio `chebyshevEllipseBound c d a m / (complexEllipseConvergenceRate c d a)^m` converges to $1$ for all $c, d \in \mathbb{C}$ (`tendsto_chebyshev_ratio_div_rate_pow`). Non-asymptotically, the sharp factor-$2$ bound holds for all collinear parameters $d = 0 \lor \operatorname{Im}(c / d) = 0$ (including all real $c, d$ with $|d| \le a < |c|$) and for even $m$ on vertical-axis ellipses, while general complex/vertical-axis parameters satisfy the explicit prefactor `chebyshevEllipseConst c d = 2 / (1 - \rho_c^{-2})` (`chebyshev_ratio_le_const_mul_rate_pow`).

## Source & Attribution

- **Title**: *Graph Neural Preconditioners for Iterative Solutions of Sparse Linear Systems*
- **Author(s)**: Jie Chen
- **Copyright**: Copyright © 2024 Jie Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00809 (`arXiv:2406.00809v3`, submitted 2024-06-02, updated 2025-01-26); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized scope**: All theoretical definitions, theorems, corollaries, and evaluation metrics in Sections 2.1–2.3, Section 3 (`Iter-AUC` and `Time-AUC`), and Appendices B–D of `arXiv:2406.00809v3` (submitted 2024-06-02, updated 2025-01-26) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Outside scope**: Empirical benchmarks on the SuiteSparse matrix collection, neural network training experiments, wall-clock timing comparisons, and PyAMG/AmgX evaluations (Sections 3–5 and Appendices E–F, as well as the external code repository link in Appendix A) are computational experiments outside the scope of this formalization.
- **Scale-equivariance refinement**: In Section 2.3, positive scale-equivariance $\mathbf{M}(\alpha \mathbf{b}) = \alpha \mathbf{M}(\mathbf{b})$ ($\alpha > 0$) is proved unconditionally, while full nonzero scalar equivariance ($\alpha \ne 0$, including $\alpha < 0$) is characterized by odd symmetry of the inner network on the sphere $\sqrt{n}\mathbb{S}^{n-1}$ and shown to fail for $\alpha = -1$ under ReLU activations; see `## Formalization Notes`.

## Module Overview & Source Correspondence

| File | Paper Reference | Contents & Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2406_00809/FlexibleGMRES.lean` | Section 2.1, Appendix B (Algorithm 1), Appendix C | Nonlinear-preconditioned Arnoldi basis (`nonlinearPrecondBasis`), unrestarted breakdown-free FGMRES runs (`IsUnrestartedFGMRESRun`), thin-$Q$ residual projector (`IsThinQFactor`, `fgmresResidual_eq_sub_thinQ_proj`, `norm_fgmresResidual_sub_le_thinQ_diff`), minimax polynomial error (`minimaxResidualPolyError`), Theorem 1 (`thm_fgmres`), Corollary 2 (`cor_fgmres`), and a `Fin 2` non-vacuity witness (`nonvacuity_fin_two`). |
| `Papers/arxiv_2406_00809/TrainingDistribution.lean` | Section 2.2 (*Training Data Generation*) | Isotropic Gaussian pushforwards (`law_mulVec_isotropic`, `law_inv_solution_isotropic`), thin-SVD pseudoinverse (`pinv_eq_of_thin_svd`), Arnoldi training samples $\mathbf{x} = \mathbf{V}_m \mathbf{Z}_m \mathbf{S}_m^{-1} \boldsymbol{\varepsilon}$ (`arnoldiTrainingSample`), subspace memberships (`arnoldiTrainingSample_mem_range`, `toEuclideanLin_arnoldiTrainingSample_mem_range`), Gaussian covariance laws (`law_arnoldiTrainingSample`, `law_mulVec_arnoldiTrainingSample`), orthogonal projector property of $\boldsymbol{\Sigma}_m^{\mathbf{b}}$ (`isOrthogonalProjector_arnoldiTrainingBCov`), balanced $\tfrac{1}{2}$-mixture measure (`gnpMixtureMeasure`, `isProbabilityMeasure_gnpMixtureMeasure`), and a two-dimensional non-vacuity witness (`exists_nontrivial_rankOne_arnoldiTrainingBCov`). |
| `Papers/arxiv_2406_00809/GraphNeuralPreconditioner.lean` | Section 2.3 (*Scale-Equivariant Graph Neural Preconditioner*), Section 3 (*Evaluation metrics*) | Gershgorin normalization $\widehat{\mathbf{A}} = \mathbf{A}/\gamma$ and spectral-radius bound (`gershgorinScaleFactor`, `normalizedAdjacency`, `norm_eigenvalue_le_gershgorinScaleFactor`, `norm_eigenvalue_normalizedAdjacency_le_one`), `GCONV` and `Res-GCONV` layers (`gcnLayer`, `resGConvLayer`), 2-layer MLP encoder/decoder and $L$-layer ReLU backbone (`MLP2Layer`, `GNPArchitecture`, `gnpBackbone`, `gnpBackbone_smul_nonneg_of_zero_bias`), sphere input scaling and back-scaling (`inputScale`, `outputBackScale`, `scaleEquivariantOperator`, `gnpPreconditioner`), positive scale-equivariance (`scaleEquivariantOperator_smul_pos`), odd-symmetry characterization on $\sqrt{n}\mathbb{S}^{n-1}$ (`scaleEquivariantOperator_smul_iff_odd_on_sphere`), negative-scalar counterexample (`exists_gnpPreconditioner_not_neg_equivariant`), and evaluation metrics (`relativeResidual`, `iterAUC`, `timeAUC`, `timeAUCApprox`, `iterAUC_nonneg`, `timeAUC_eq_timeAUCApprox_of_piecewiseConst`). |
| `Papers/arxiv_2406_00809/ChebyshevConvergence.lean` | Appendix D | General complex Chebyshev-polynomial upper bound on the minimax residual polynomial error over focal ellipses $E(c, d, a)$ excluding the origin (`chebyshevEllipseBound`, `minimaxResidualPolyError_le_chebyshev_ratio`), complex convergence factor (`complexEllipseConvergenceRate`, covering real $c > 0$, $c < 0$, vertical-axis $d \in i\mathbb{R}$, and circular $d = 0$), non-asymptotic and asymptotic exponential decay bounds (`chebyshev_ratio_le_const_mul_rate_pow`, `chebyshev_ratio_le_two_mul_rate_pow`, `tendsto_chebyshev_ratio_div_rate_pow`), combination with Corollary 2 for FGMRES (`fgmres_chebyshev_convergence_bound`, `fgmres_exponential_convergence_bound`, `fgmres_asymptotic_exponential_convergence_bound`), and `Fin 2` non-vacuity witnesses (`nonvacuity_chebyshev_fin_two`, `nonvacuity_chebyshev_complex_cases_fin_two`). |
| `## Formalization Notes` | Section 2.3 (Equation (8)), Section 2.1, Section 3, Appendix D | Analysis and counterexample for negative-scalar equivariance under ReLU activations, minor typographical notes on $\mathbf{Z}_m$ dimensions and `Iter-AUC` grouping parentheses, and complex focal-ellipse extension for Appendix D. |

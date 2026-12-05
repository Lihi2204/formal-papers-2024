# Estimates of the Kolmogorov $n$-width for nonlinear transformations with application to distributed-parameter control systems (`arXiv:2403.06029v1`)

## Formalization Notes

All citations below refer to the compiled source `Kolmogorov-width-preprint_1_.tex` of Alexander Zuyev, Lihong Feng, and Peter Benner, *Estimates of the Kolmogorov n-width for nonlinear transformations with application to distributed-parameter control systems*, `arXiv:2403.06029v1`.

### 1. Strict Open-Neighborhood Inclusion in Lemma 3.1 When $\pi_0 = 0$

- **Source location**: Section 3, Lemma 3.1 (lines 196–227 of `Kolmogorov-width-preprint_1_.tex`, `arXiv:2403.06029v1`).
- **Note**: For $\pi(x) = \ell_0 + \pi_0(x) + F(x)$ with bounded linear $\pi_0 : X \to Y$ and $F$ bounded on $X_0 \subseteq X$, Lemma 3.1 defines $W_y = \ell_0 + \pi_0(W)$ and
  $$r_2 = r_1 \|\pi_0\| + \sup_{x \in X_0} \|F(x)\|_Y,$$
  and asserts the strict open-neighborhood inclusion $\pi(B_{r_1}(W) \cap X_0) \subset B_{r_2}(W_y)$, where $B_\varepsilon(S) = \bigcup_{s \in S} \{\eta \in Y \mid \|s - \eta\|_Y < \varepsilon\}$. In the proof (line 223), the strict inequality $\|x - \xi\|_X < r_1$ is multiplied by $\|\pi_0\|$ to obtain $\|\pi_0\|\|x - \xi\|_X + \|F(x)\|_Y < r_2$. When $\pi_0 = 0$, $\|\pi_0\| = 0$, so multiplying $\|x - \xi\|_X < r_1$ by $\|\pi_0\|$ yields $0 \le 0$ rather than a strict inequality, and points $x \in B_{r_1}(W) \cap X_0$ achieving $\|F(x)\|_Y = \sup_{z \in X_0} \|F(z)\|_Y$ satisfy $\|\pi(x) - \ell_0\|_Y = r_2$ and hence lie on the boundary of $B_{r_2}(W_y)$ rather than inside the open neighborhood $B_{r_2}(W_y)$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2403_06029.lem4_strict_inclusion_false_of_pi0_zero` instantiates $X = Y = \mathbb{R}$, $\ell_0 = 0$, $\pi_0 = 0$, $F(x) = 1$, $X_0 = \mathbb{R}$, $W = \{0\} \in \mathrm{Aff}_0(\mathbb{R})$, and $r_1 = 1$, proving $r_2 = 1$, $W_y = \{0\}$, $0 \in B_1(W) \cap X_0$, and $\pi(0) = 1 \notin B_1(W_y)$.
- **Amended formalization (`NonlinearWidth.lean`)**:
  - `Papers.arxiv_2403_06029.infDist_image_le_of_mem_thickening` proves the unconditional point-to-subspace distance bound $\rho_Y(\pi(x), W_y) \le r_2$ for every $x \in B_{r_1}(W) \cap X_0$ (valid for all $\pi_0$, including $\pi_0 = 0$).
  - `Papers.arxiv_2403_06029.image_thickening_inter_subset_thickening` proves the strict open-neighborhood inclusion $\pi(B_{r_1}(W) \cap X_0) \subseteq B_{r_2}(W_y)$ under the hypothesis $\pi_0 \neq 0$ (equivalently $\|\pi_0\| > 0$).
  - Downstream results (Theorems 3.2 and 3.3) are unaffected and hold unconditionally without assuming $\pi_0 \neq 0$.

### 2. Operator Norm of Multiplication by $i\mu$ in Section 6 and Corollary 2

- **Source location**: Section 6, line 646 ($\|B\| = \|\mu\|_{L^2(0,1)}$), and Corollary 2 / Eq. (6.3) (lines 657–664 of `Kolmogorov-width-preprint_1_.tex`, `arXiv:2403.06029v1`).
- **Note**: On the state Hilbert space $H = L^2((0, 1); \mathbb{C})$, the control operator is defined by $(B\phi)(z) = i\mu(z)\phi(z)$, and line 646 states $\|B\| = \|\mu\|_{L^2(0, 1)}$, with $\|\mu\| = \|\mu\|_{L^2(0, 1)}$ then substituted for $\|B\|$ in Corollary 2 (Eq. (6.3)). In fact, multiplication by $i\mu$ defines a bounded linear operator on $L^2((0, 1); \mathbb{C})$ if and only if $\mu \in L^\infty((0, 1); \mathbb{C})$, and its exact operator norm is $\|B\| = \|\mu\|_{L^\infty(0, 1)}$ rather than $\|\mu\|_{L^2(0, 1)}$. When $\mu \in L^2(0, 1) \setminus L^\infty(0, 1)$, $B$ is unbounded on $H$; when $\mu \in L^\infty(0, 1)$ is non-constant, $\|\mu\|_{L^2(0, 1)} < \|\mu\|_{L^\infty(0, 1)} = \|B\|$, which can violate Corollary 2 (Eq. (6.3)) when stated with $\|\mu\|_{L^2(0, 1)}$.
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2403_06029.schrodinger_unbounded_mul_of_memLp_two`: For $\mu(z) = z^{-1/4}$, proves $\mu \in L^2(0, 1)$ while for every $C \ge 0$ there exists a unit vector $\phi \in L^2((0, 1); \mathbb{C})$ with $\|i\mu\phi\|_{L^2(0, 1)} > C$.
  - `Papers.arxiv_2403_06029.schrodinger_opNorm_gt_L2Norm`: For the smooth ground-state eigenfunction $\mu(z) = \sqrt{2}\sin(\pi z) \in C^\infty([0, 1]) \cap H^3_{(0)}(0, 1)$, proves $\|\mu\|_{L^2(0, 1)} = 1$ whereas $\|B\phi_1\|_{L^2(0, 1)} = \sqrt{3/2} > 1$, so $\|B\| > \|\mu\|_{L^2(0, 1)}$.
  - `Papers.arxiv_2403_06029.corollary2_dn_schrodinger_false_with_L2Norm`: With $\mu(z) = \sqrt{2}\sin(\pi z)$, $\phi_0 = \phi_1$, $r = 1$, $T = 10^{-4}$ (satisfying $T < 1/(\|\mu\|_{L^2}^2 r^2)$), and $K = \{u_+, u_-\}$ for constant controls $u_\pm(t) = \pm 1/\sqrt{T}$ ($\|u_\pm\|_{L^2(0, T)} = 1$), proves that $d_0(\mathcal{R}_T(\phi_0))_H > 108/10000 > 102/10000 > \|\mu\|_{L^2}\|\phi_0\|\sqrt{T}\,d_0(K)_{L^2(0, T)} + \frac{\|\mu\|_{L^2}^2 \|\phi_0\| T r^2}{1 - \|\mu\|_{L^2}\sqrt{T}\,r}$.
- **Amended formalization (`SchrodingerWell.lean`)**:
  - `Papers.arxiv_2403_06029.schrodingerControlOp` constructs $B\phi = i\mu\phi$ on $H = L^2((0, 1); \mathbb{C})$ for $\mu \in L^\infty((0, 1); \mathbb{C})$, and `Papers.arxiv_2403_06029.norm_schrodingerControlOp` proves $\|B\| = \|\mu\|_{L^\infty(0, 1)}$.
  - `Papers.arxiv_2403_06029.affineKolmogorovWidth_schrodingerReachableSet_le` proves Corollary 2 with $\|B\| = \|\mu\|_{L^\infty(0, 1)}$ in place of $\|\mu\|_{L^2(0, 1)}$ under $T < 1 / (\|B\|^2 r^2)$.

## Source & Attribution

- **Title**: *Estimates of the Kolmogorov n-width for nonlinear transformations with application to distributed-parameter control systems*
- **Author(s)**: Alexander Zuyev, Lihong Feng, Peter Benner
- **Copyright**: Copyright © 2024 Alexander Zuyev, Lihong Feng, Peter Benner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.06029 (`arXiv:2403.06029v1`); DOI: https://doi.org/10.1109/LCSYS.2024.3418314; IEEE Control Systems Letters, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, auxiliary lemmas, main theorems (Theorems 3.2, 3.3, and 4.1), and PDE control applications (Corollaries 1–2) in Sections 2–6 of `Kolmogorov-width-preprint_1_.tex` (`arXiv:2403.06029v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two localized statement refinements—concerning the strict vs. non-strict neighborhood inequality in Lemma 3.1 when $\pi_0 = 0$, and the $L^\infty(0, 1)$ vs. $L^2(0, 1)$ norm of the multiplicative potential control operator in Section 6 and Corollary 2 (Eq. (6.3))—are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Map

| Source Section (`arXiv:2403.06029v1`) | Lean Module (`Papers.arxiv_2403_06029`) | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (lines 78–172): Asymmetric & Hausdorff distances, linear/affine subspaces, Kolmogorov widths $D_n$ and $d_n$, Lemmas 2.1–2.3 | [`AffineWidth.lean`](Papers/arxiv_2403_06029/AffineWidth.lean) | `eWorstSetApproxError`, `worstSetApproxError`, `hausdorffDist_eq_max_worstSetApproxError`, `eAffineKolmogorovWidth`, `affineKolmogorovWidth`, `affineKolmogorovWidth_le_kolmogorovWidth`, `kolmogorovWidth_succ_le_affineKolmogorovWidth`, `exists_affineSubspace_subset_thickening`, `affineKolmogorovWidth_le_of_forall_subset_thickening`, `isAffineSubspaceOfRankLe_affineSpan_union`, `thickening_vadd_submodule_add_thickening_subset` |
| Section 3 (lines 173–310): Nonlinear operator $\pi(x) = \ell_0 + \pi_0(x) + F(x)$, Lemma 3.1, Theorems 3.2–3.3, Remarks | [`NonlinearWidth.lean`](Papers/arxiv_2403_06029/NonlinearWidth.lean) | `affineOperatorImage`, `infDist_image_le_of_mem_thickening`, `image_thickening_inter_subset_thickening`, `affineKolmogorovWidth_image_le_of_bounded`, `affineKolmogorovWidth_image_le_of_lipschitzOn`, `eAffineKolmogorovWidth_image_add_le`, `affineKolmogorovWidth_image_add_le`, `affineKolmogorovWidth_real_le_complex` |
| Section 4.1 (lines 312–342, 405–424): Bilinear Cauchy problem, Volterra series kernels & terms, simplex bounds, Duhamel equivalence | [`VolterraKernels.lean`](Papers/arxiv_2403_06029/VolterraKernels.lean) | `volterraKernel`, `norm_volterraKernel_le`, `simplexIntegral`, `volterraTerm`, `simplexIntegral_abs_eq`, `simplexIntegral_abs_le`, `norm_volterraTerm_le`, `norm_volterraTerm_le_pow`, `summable_volterraTerm`, `continuousOn_volterraTrajectory`, `volterraTrajectory_eq_duhamel`, `eqOn_of_eq_duhamel`, `isInhomogeneousMildSolution_volterraTrajectory` |
| Section 4.2 (lines 343–444): Endpoint map, reachable set $\mathcal{R}_T(x_0)$, Theorem 4.1, Remarks | [`BilinearReachable.lean`](Papers/arxiv_2403_06029/BilinearReachable.lean) | `bilinearEndpointMap`, `bilinearReachableSet`, `bilinearReachableSet_zero`, `bilinearLinearTermCLM`, `norm_bilinearLinearTermCLM_le`, `bilinearNonlinearPart`, `bilinearEndpointMap_eq_decomp`, `norm_bilinearNonlinearPart_le`, `affineKolmogorovWidth_bilinearReachableSet_le`, `affineKolmogorovWidth_bilinearReachableSet_add_le` |
| Section 5.1–5.2 (lines 446–560): Variational Hamilton principle, 4th-order operator $U$, orthonormal eigenbasis, Galerkin coefficients $b_{nj}$ | [`BeamOperators.lean`](Papers/arxiv_2403_06029/BeamOperators.lean) | `beamKineticEnergy`, `beamPotentialEnergy`, `beamVirtualWork`, `integral_mul_deriv2_eq_integral_deriv4_iff_natural_bc`, `beamHamiltonSpatialVariation_eq`, `IsBeamOperatorDomain`, `beamFourthDerivOp`, `beamEigVal`, `beamEigFun`, `beamHilbertBasis`, `beamFreq`, `beamCouplingCoeff`, `beamCouplingCoeff_of_ne`, `beamCouplingCoeff_diag`, `beamCouplingCoeff_fullSpan` |
| Section 5.3 (lines 562–606): Beam unitary group $\{e^{tA}\}_{t \in \mathbb{R}}$ on $\ell^2 \times \ell^2$, $\|B\| = 1/a$, Corollary 1 | [`EulerBernoulliBeam.lean`](Papers/arxiv_2403_06029/EulerBernoulliBeam.lean) | `BeamState`, `beamGroup`, `beamGroup_isometry`, `norm_beamGroup`, `IsBeamGeneratorDomain`, `beamGeneratorOp`, `hasDerivAt_beamGroup_apply`, `beamControlOp`, `norm_beamControlOp`, `affineKolmogorovWidth_beamReachableSet_le` |
| Section 6 (lines 607–665): Bilinear Schrödinger equation on $L^2((0, 1); \mathbb{C})$, unitary group, $L^\infty$ control operator, Corollary 2 (Eq. (6.3)) | [`SchrodingerWell.lean`](Papers/arxiv_2403_06029/SchrodingerWell.lean) | `SchrodingerState`, `schrodingerEigVal`, `schrodingerEigFun`, `schrodingerHilbertBasis`, `schrodingerGroup`, `schrodingerGroup_series`, `schrodingerGroup_isUnitary`, `norm_schrodingerGroup`, `IsSchrodingerDomain`, `schrodingerDiffOp`, `schrodingerControlOp`, `norm_schrodingerControlOp`, `affineKolmogorovWidth_schrodingerReachableSet_le` |
| Statement Discrepancies & Counterexamples | `## Formalization Notes`, [`Errata.lean`](Papers/arxiv_2403_06029/Errata.lean) | `lem4_strict_inclusion_false_of_pi0_zero`, `schrodinger_unbounded_mul_of_memLp_two`, `schrodinger_opNorm_gt_L2Norm`, `corollary2_dn_schrodinger_false_with_L2Norm` |

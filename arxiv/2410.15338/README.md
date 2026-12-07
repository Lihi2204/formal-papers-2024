# Global Topological Dirac Synchronization (`arXiv:2410.15338v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, analytical derivations, existence criteria, Master Stability Function (MSF) reductions, spectral theorems, and benchmark witnesses from Timoteo Carletti, Lorenzo Giambagli, Riccardo Muolo, and Ginestra Bianconi, *Global Topological Dirac Synchronization* (`arXiv:2410.15338v2`).

Every Lean theorem in this formalization is proved with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or conjecture axioms. All source statement and formula discrepancies found during formalization are repaired and accompanied by concrete compiling counterexamples in [`Papers/arxiv_2410_15338/Errata.lean`](Papers/arxiv_2410_15338/Errata.lean) and documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Global Topological Dirac Synchronization*
- **Author(s)**: Timoteo Carletti, Lorenzo Giambagli, Riccardo Muolo, Ginestra Bianconi
- **Copyright**: Copyright © 2025 Timoteo Carletti, Lorenzo Giambagli, Riccardo Muolo, Ginestra Bianconi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.15338 (`arXiv:2410.15338v2`); DOI: https://doi.org/10.1088/2632-072X/add0fe; Journal of Physics: Complexity, 2025, Volume 6(2)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Version pinned**: `arXiv:2410.15338v2`.
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical vs. numerical/prose sections**: All mathematical definitions, algebraic topology operators, dynamical systems, existence theorems, spectral derivations, Routh–Hurwitz and asymptotic stability analyses, parameter-plane region decompositions (Figure 3), torus constructions (Figure 9), and exact spectral/trajectory witnesses corresponding to Figures 2, 6, 7, and 8 are formalized in Lean. The paper's numerical ODE time-series integrations, machine-learning / grid-search parameter sweeps (Figures 2, 4, 5, 6, 7, 8), Supplementary Movie S1, external code repository references, and physical-application discussion in the Introduction and Conclusions are numerical simulations or qualitative prose rather than formal theorem statements.

## Module Map

| Module | Source Coverage | Summary |
| :--- | :--- | :--- |
| [`Papers/arxiv_2410_15338.lean`](Papers/arxiv_2410_15338/) | Whole paper | Root export module re-exporting all 10 leaf modules. |
| [`Papers/arxiv_2410_15338/DiracComplex.lean`](Papers/arxiv_2410_15338/DiracComplex.lean) | Sec. 2–5, Fig. 1 | Metric matrices $G_k$, weighted boundaries $B_k$, Hodge Laplacians $L_0, L_1^{\mathrm{up}}, L_1^{\mathrm{down}}, L_1, L_2$, repaired nonzero spectral duality, Topological Dirac operator $D = D_{[1]} + D_{[2]}$, symmetric pseudoinverse projectors, three-way orthogonal Dirac decomposition, and `AbstractSimplicialComplex` bridge. |
| [`Papers/arxiv_2410_15338/BlockMatrixSpectrum.lean`](Papers/arxiv_2410_15338/BlockMatrixSpectrum.lean) | Sec. 7.1 Prop. 1, App. B | Even/odd powers of block-perturbed matrices $M(w)$, repaired $(2,2)$ square block and degree upper bounds, conjugation invariance under $w \mapsto -w$, $w^2$-polynomiality of power traces and characteristic polynomial coefficients via Newton / Faddeev–Le Verrier identities, and linear-combination impossibility counterexamples. |
| [`Papers/arxiv_2410_15338/StuartLandau.lean`](Papers/arxiv_2410_15338/StuartLandau.lean) | Sec. 7.2, Fig. 2–3, App. C | Stuart–Landau limit cycle, polar linearization via Fréchet derivatives, $4 \times 4$ mode Jacobian $J_\alpha$, exact characteristic polynomial (repaired $a_4$), factored $H_3(w)$, exact Routh–Hurwitz $b^2$-interval criterion, small-$b$ stability/instability, and Figure 3 chessboard open-rectangle decomposition. |
| [`Papers/arxiv_2410_15338/StuartLandauAsymptotics.lean`](Papers/arxiv_2410_15338/StuartLandauAsymptotics.lean) | Sec. 7.2, App. D | Unperturbed $b = 0$ spectrum, perturbation ansatz matching equations, blow-up contraction-mapping fixed point for $O(\lvert b\rvert^3)$ root localization, four-root factorization, and asymptotic Hurwitz stability recovery. |
| [`Papers/arxiv_2410_15338/GTDSDynamics.lean`](Papers/arxiv_2410_15338/GTDSDynamics.lean) | Sec. 6.1–6.2 | Gamma matrices $\gamma_{[1]}, \gamma_{[2]}$, gamma-coupled Dirac operator, nonlinear GTDS ODE, isolated simplex limit, orientation-gauge equivariance, and GTDS ansatz $\hat{U} \otimes s(t)$ topological kernel equivalence. |
| [`Papers/arxiv_2410_15338/GTDSLinearization.lean`](Papers/arxiv_2410_15338/GTDSLinearization.lean) | Sec. 5, 6.3, 7.1, 7.3, App. A | Odd-map Fréchet linearization, three-way MSF Dirac projector decoupling, singular-mode projection onto $M(b_\alpha)$, `SimpleGraph` $1$-simplicial Eulerian equivalence, and unweighted $K \ge 2$ simplicial impossibility on `AbstractSimplicialComplex`. |
| [`Papers/arxiv_2410_15338/CubicalTorus.lean`](Papers/arxiv_2410_15338/CubicalTorus.lean) | Sec. 1, 4.1, 6.2, 7.3, Concl., App. E | Arbitrary-$K$ periodic cubical torus cell complex ($\partial^2 = 0$ and all-degree GTDS kernel annihilation) and orthonormal discrete $2$-torus Fourier eigenbasis machinery. |
| [`Papers/arxiv_2410_15338/TorusComplexes.lean`](Papers/arxiv_2410_15338/TorusComplexes.lean) | Sec. 7.3, App. E, Fig. 9 | Weighted Square Lattice Tessellation of the $2$-torus (SLTT) and Weighted Triangulated $2$-torus (WTT), $6$-regular WTT $1$-skeleton, WTT GTDS criterion $1/\sqrt{w_1} + 1/\sqrt{w_2} = 1/\sqrt{w_3}$, unweighted WTT impossibility, and complete $L_0, L_1^{\mathrm{down}}, L_1^{\mathrm{up}}, L_2$ Fourier–Bloch spectra. |
| [`Papers/arxiv_2410_15338/Errata.lean`](Papers/arxiv_2410_15338/Errata.lean) | Sec. 4.3, 5, 7.1–7.2, App. B, D, E | Concrete non-degenerate counterexamples and repaired identities for compiled-TeX discrepancies (`trianglePlusPendantComplex`, block-matrix degree/trace/square counterexamples, Stuart–Landau $a_4$, and WTT skeleton regularity). |
| [`Papers/arxiv_2410_15338/Witnesses.lean`](Papers/arxiv_2410_15338/Witnesses.lean) | Sec. 7.1–7.3, Fig. 2, 6–8, App. C | Stodola necessity vs. non-sufficiency, discrete-spectrum MSF sufficiency, periodic Stuart–Landau GTDS trajectory on $C_4$ vs. $P_4$ obstruction, Figure 2 intervals, $8 \times 8$ SLTT (Fig. 6), $5 \times 5$ WTT and Fig. 8 caption-vs.-plot witness, and $3$-torus all-degree trajectory. |

All declarations live strictly inside `namespace Papers.arxiv_2410_15338`.

## Key Declarations & Source Correspondence

- **Metric Exterior Calculus & Dirac Decomposition (Sections 2–5)**:
  - `metricMatrix`, `metricSqrt`, `metricInvSqrt`, `weightedBoundaryMatrix`, `weightedBoundary_comp_eq_zero`: weighted boundary operators $B_k = G_{k-1}^{1/2} B_k^{(U)} G_k^{-1/2}$ satisfying $B_k B_{k+1} = 0$.
  - `hodgeLaplacian₀`, `hodgeLaplacian₁Up`, `hodgeLaplacian₁Down`, `hodgeLaplacian₁`, `hodgeLaplacian₂`, `posSemidef_hodgeLaplacian*`, `hodgeLaplacian₁_orthog`: positive semidefinite Hodge Laplacians and Hodge decomposition $L_1^{\mathrm{up}} L_1^{\mathrm{down}} = 0$.
  - `eigenvalue_hodgeLaplacian₀_iff_hodgeLaplacian₁Down`, `eigenvalue_hodgeLaplacian₂_iff_hodgeLaplacian₁Up`: repaired nonzero spectral dualities.
  - `diracOp`, `diracOne`, `diracTwo`, `diracOp_sq`, `diracGrading_mul_diracOp_mul_diracGrading`, `eigenvalue_diracOp_iff_neg`, `eigenvalue_diracOp_iff_laplacian_sq`: Dirac squaring $D^2 = \mathcal{L}$ and symmetric $\pm\sqrt{\lambda}$ spectrum.
  - `diracProjectorOne`, `diracProjectorTwo`, `harmonicProjector`, `existsUnique_diracDecomposition`: unique three-way orthogonal Dirac decomposition $X = X_{[1]} + X_{[2]} + X^{\mathrm{harm}}$.
- **GTDS Dynamics, Gauge Equivariance & MSF Decoupling (Section 6, Appendix A)**:
  - `coupledDiracOp`, `gtdsRHS`, `IsGTDSTrajectory`, `isGTDSTrajectory_gauge_iff`: gamma-coupled Dirac nonlinear ODE and orientation-gauge equivariance for odd vector fields.
  - `gtdsDiracOp_spinorVec_eq_zero_iff_four_conditions`, `isGTDSTrajectory_tensorVec_iff`, `coupledDiracOp_mulVec_tensorVec_eq_zero_iff_diracOp_eq_zero`: GTDS ansatz $\hat{U} \otimes s(t)$ exists for arbitrary dynamics iff $D\hat{U} = 0$.
  - `gtdsHasFDerivAt_gtdsRHS`, `gtdsLinearizedODE_decoupling_iff`, `gtdsSingularMode_linearizedODE`: odd-map Fréchet linearization, three-way projector decoupling of $\delta X_{[1]}, \delta X_{[2]}, \delta X^{\mathrm{harm}}$, and singular-mode projection onto $M(b_\alpha)$.
- **Block-Perturbed Matrix Spectral Theory (Section 7.1 Proposition 1, Appendix B)**:
  - `blockPerturbMatrix_sq`, `exists_blockPerturbMatrix_pow_even`, `exists_blockPerturbMatrix_pow_odd`: repaired square block and degree upper bounds for $M(w)^m$.
  - `charpoly_blockPerturbMatrix_neg`, `exists_charpoly_blockPerturbMatrix_eq_map_eval_sq`, `exists_det_blockPerturbMatrix_eq_eval_sq`: exact $w^2$-polynomiality of every characteristic polynomial coefficient over any commutative ring.
  - `charpoly_coeff_mem_adjoin_trace_pow`, `det_mem_adjoin_trace_pow`, `coeff_charpoly_blockPerturbMatrix_X_mem_range_expand`: Faddeev–Le Verrier / Newton trace-polynomial derivation over $\mathbb{Q}$-algebras.
- **Stuart–Landau Synchronization, Routh–Hurwitz, and Small-`b` Asymptotics (Section 7.2, Appendices C–D)**:
  - `isDiracSLSolution_limitCycle`, `linearizedPolar_iff_fderiv_zero`, `hasDerivAt_slModeVec_of_linearizedPolar`: coupled Stuart–Landau limit cycle and exact polar Fréchet linearization.
  - `charpoly_slModeMatrix`, `det_slModeMatrix`, `slH3_eq_sq_poly`, `isHurwitzStable_slModeMatrix_iff_b2_interval`: exact $4 \times 4$ Jacobian characteristic polynomial (with repaired $a_4$) and exact Routh–Hurwitz characterization via `slB2Min` and `slB2Max`.
  - `slRoot_localization_small_b`, `slRoot_four_factor_small_b`, `slRoot_isHurwitzStable_of_slC1_neg_small_b`, `fig3_chessboard_rectangles`: rigorous $O(\lvert b\rvert^3)$ root asymptotics and Figure 3 parameter regions.
- **Graphs, Cubical $K$-Tori, Weighted SLTT/WTT & Witnesses (Section 7.3, Appendix E, Figures 2, 6–9)**:
  - `simpleGraph1Complex_exists_gtdsSignVec_iff_even_degree`: $1$-simplicial GTDS existence iff every vertex has even degree (Eulerian), instantiated on `cycleFourGraph` vs. `pathFourGraph`.
  - `unweightedSimplicial_not_exists_gtds`: impossibility of unweighted $K \ge 2$ simplicial GTDS on `AbstractSimplicialComplex`.
  - `cubicalTorusBoundary_mul_cubicalTorusBoundary`, `cubicalTorus_all_deg_dirac_mulVec_one`: arbitrary-$K$ cubical torus $\partial^2 = 0$ and all-degree homogeneous GTDS existence (witnessed in $K = 3, L = 4$ by `cubicalTorus_3d_gtds_witness`).
  - `sltt_diracOp_mulVec_one`, `sltt_eigenvalue_hodgeLaplacian₀_iff`, `sltt_eigenvalue_hodgeLaplacian₂_iff`, `fig6_sltt_eight_witness`: weighted and unweighted SLTT GTDS and complete Fourier spectra.
  - `wttSkeletonGraph_isRegularOfDegree_six`, `wtt_diracOp_mulVec_one_eq_zero_iff`, `wtt_equal_weight_diracOp_mulVec_ne_zero`, `wtt_eigenvalue_hodgeLaplacian₀_iff`, `wtt_eigenvalue_hodgeLaplacian₂_iff`, `fig7_fig8_wtt_five_witness`: WTT $6$-regularity, weight condition $1/\sqrt{w_1} + 1/\sqrt{w_2} = 1/\sqrt{w_3}$, unweighted obstruction, and complete Fourier–Bloch spectra.

## Formalization Notes

Formalization identified four mathematical, formula, and regularity discrepancies plus a figure-caption mismatch and minor typographical notation differences in the compiled LaTeX source `Global_Dirac_resubmission_final.tex` of Timoteo Carletti, Lorenzo Giambagli, Riccardo Muolo, and Ginestra Bianconi, *Global Topological Dirac Synchronization* (`arXiv:2410.15338v2`, DOI `10.1088/2632-072X/add0fe`). None blocks the main GTDS theory once repaired. The notes below record each discrepancy together with the exact repairs and compiling counterexamples verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Papers/arxiv_2410_15338/Errata.lean`](Papers/arxiv_2410_15338/Errata.lean), [`Papers/arxiv_2410_15338/DiracComplex.lean`](Papers/arxiv_2410_15338/DiracComplex.lean), [`Papers/arxiv_2410_15338/BlockMatrixSpectrum.lean`](Papers/arxiv_2410_15338/BlockMatrixSpectrum.lean), [`Papers/arxiv_2410_15338/StuartLandau.lean`](Papers/arxiv_2410_15338/StuartLandau.lean), [`Papers/arxiv_2410_15338/TorusComplexes.lean`](Papers/arxiv_2410_15338/TorusComplexes.lean), and [`Papers/arxiv_2410_15338/Witnesses.lean`](Papers/arxiv_2410_15338/Witnesses.lean).

---

### 1. Nonzero Spectra of the Hodge Laplacians (`Sec. 4.3` L190 and `Sec. 5` L218)

- **Source location (`arXiv:2410.15338v2`)**:
  - `Global_Dirac_resubmission_final.tex:190` (Section 4.3): states that *"the non-zero spectrum of $\mathbf{L}_{k}^{\textrm{down}}$ coincides with the non-zero spectrum of $\mathbf{L}_{k}^{\textrm{up}}$."*
  - `Global_Dirac_resubmission_final.tex:218` (Section 5): states that *"$\mathbf{L}_{[0]}$ and $\mathbf{L}_{[1]}$ have the same non-zero eigenvalues, and, similarly, also $\mathbf{L}_{[1]}^{down}$ and $\mathbf{L}_{[2]}^{down}$ share the same non-zero spectrum."*
- **Observation**:
  For general complexes ($k = 1$), $\mathbf{L}_1^{\mathrm{down}} = \mathbf{B}_1^\top \mathbf{B}_1$ and $\mathbf{L}_1^{\mathrm{up}} = \mathbf{B}_2 \mathbf{B}_2^\top$ need not share the same nonzero eigenvalues; rather, the nonzero spectral pairings from $M M^\top$ vs. $M^\top M$ match the two blocks of $\mathbf{D}_{[1]}^2$ and $\mathbf{D}_{[2]}^2$ (`L240–247`):
  $$\mathrm{spec}_{\neq 0}(\mathbf{L}_0) = \mathrm{spec}_{\neq 0}(\mathbf{L}_1^{\mathrm{down}}), \qquad \mathrm{spec}_{\neq 0}(\mathbf{L}_2^{\mathrm{down}}) = \mathrm{spec}_{\neq 0}(\mathbf{L}_1^{\mathrm{up}}).$$
- **Counterexamples & Repairs**:
  - On `trianglePlusPendantComplex` (the filled triangle `{0, 1, 2}` with pendant edge `{0, 3}`), $\mu = 4$ is a nonzero eigenvalue of `hodgeLaplacian₁Down` (paired with `hodgeLaplacian₀`) that is neither an eigenvalue of `hodgeLaplacian₁Up` nor an eigenvalue of `hodgeLaplacian₂` (`Papers.arxiv_2410_15338.hodgeLaplacian₁Down_up_nonzero_spectrum_counterexample`, `Papers.arxiv_2410_15338.hodgeLaplacian₁Down_hodgeLaplacian₂_nonzero_spectrum_counterexample`).
  - Repaired spectral dualities are proved in `Papers.arxiv_2410_15338.eigenvalue_hodgeLaplacian₀_iff_hodgeLaplacian₁Down` and `Papers.arxiv_2410_15338.eigenvalue_hodgeLaplacian₂_iff_hodgeLaplacian₁Up`.

---

### 2. Block-Perturbed Matrix Powers, $(2, 2)$ Square Block, and Determinant Trace Expressions (`Sec. 7.1` Prop. 1 L509–521 and `App. B` L811–881)

- **Source location (`arXiv:2410.15338v2`)**:
  - `Global_Dirac_resubmission_final.tex:509–521` (Section 7.1, Proposition 1 and following paragraph).
  - `Global_Dirac_resubmission_final.tex:811–881` (Appendix B, proof of Proposition 1).
- **Observations**:
  1. **$(2, 2)$ block of $\mathbf{M}^2(w)$ (`L830`)**: prints the bottom-right block as $w^2 \mathbf{A}_2 \mathbf{A}_2 + \mathbf{A}_4^2$, whereas block multiplication gives $w^2 \mathbf{A}_3 \mathbf{A}_2 + \mathbf{A}_4^2$.
  2. **Exponent range and polynomial degree equality vs. upper bounds (`L509, L518, L811, L821`)**: states *"for any integer $k$"* and asserts exact degrees $\deg p_1^{(k)} = \deg p_4^{(k)} = k$ and $\deg p_2^{(k)} = \deg p_3^{(k)} = k - 1$. The induction applies to nonnegative integers $k \in \mathbb{N}$ (at $k = 0$ the off-diagonal blocks vanish, and negative powers need not exist), and nilpotent block products can cause leading-term cancellation even when all four blocks $\mathbf{A}_1, \mathbf{A}_2, \mathbf{A}_3, \mathbf{A}_4$ are nonzero. Thus only the upper bounds $\deg p_1^{(k)}, \deg p_4^{(k)} \le k$ and $\deg p_2^{(k)}, \deg p_3^{(k)} \le k - 1$ ($k \ge 1$) hold unconditionally.
  3. **Determinant as polynomial vs. linear combination of power traces (`L521, L881`)**: writes that Cayley–Hamilton expresses $\det(\mathbf{M}(b_\alpha) - \lambda \mathbf{I})$ as a *"linear combination of the trace of the powers"* of the matrix. By Newton's identities / Faddeev–Le Verrier recursion, characteristic polynomial coefficients and $\det A$ are *polynomials* in the traces $\mathrm{tr}(A^r)$ ($1 \le r \le n$) over $\mathbb{Q}$, rather than linear combinations once the matrix dimension is at least $2$ (for example, for $2 \times 2$ matrices, $\det A = \frac{1}{2}((\mathrm{tr}\,A)^2 - \mathrm{tr}(A^2))$).
  4. **Typographical parameter name (`L509, L811`)**: writes *"$x$ a real parameter"* in prose where the formula uses $w$.
- **Counterexamples & Repairs**:
  - Square identity repair: `Papers.arxiv_2410_15338.blockPerturbMatrix_sq`; counterexample to the printed $(2, 2)$ block over any nontrivial commutative ring: `Papers.arxiv_2410_15338.blockPerturbMatrix_sq_source_typo_counterexample`.
  - Degree upper bounds: `Papers.arxiv_2410_15338.exists_blockPerturbMatrix_pow_even` and `exists_blockPerturbMatrix_pow_odd`; $k = 2$ counterexample to exact degree equality with all four $2 \times 2$ blocks nonzero: `Papers.arxiv_2410_15338.blockPerturbMatrix_pow_degree_equality_counterexample`.
  - Trace-polynomial containment vs. linear-combination impossibility: `Papers.arxiv_2410_15338.charpoly_coeff_mem_adjoin_trace_pow`, `det_mem_adjoin_trace_pow`, `coeff_charpoly_blockPerturbMatrix_X_mem_range_expand`, `not_exists_det_eq_linear_comb_trace_pow`, and `not_exists_charpoly_coeff_zero_eq_linear_comb_trace_pow` (summarized in `blockPerturbMatrix_errata_summary_witness`).

---

### 3. Stuart–Landau $4 \times 4$ Mode Jacobian Coefficient $a_4$ (`Sec. 7.2` L601 and `App. D` L930)

- **Source location (`arXiv:2410.15338v2`)**:
  - `Global_Dirac_resubmission_final.tex:601` (Section 7.2, Eq. (57), characteristic polynomial coefficients $a_0, \dots, a_4$).
  - `Global_Dirac_resubmission_final.tex:930` (Appendix D, perturbative root calculation).
- **Observation**:
  Both equations print the $b_\alpha^4$ term of $a_4 = \det(\mathbf{J}_\alpha)$ as $b_\alpha^4 |\mu_\Re^{(0)}|^2 |\mu^{(1)}|^2$. Because $\det \mathbf{M}^{(0)} = (\mu_\Re^{(0)})^2 + (\mu_\Im^{(0)})^2 = |\mu^{(0)}|^2$, the exact $b_\alpha^4$ coefficient is $b_\alpha^4 |\mu^{(0)}|^2 |\mu^{(1)}|^2$. When $\mu_\Im^{(0)} \neq 0$, the printed formula omits $b_\alpha^4 (\mu_\Im^{(0)})^2 |\mu^{(1)}|^2$. (Note that the numerical MSF stability boundaries in Section 7.2–7.3 rely on the true determinant.)
- **Counterexamples & Repairs**:
  - Exact difference: `Papers.arxiv_2410_15338.slA4_sub_slA4SourceFormula` shows `slA4 - slA4SourceFormula = b ^ 4 * μ₀.im ^ 2 * Complex.normSq μ₁`, with `slModeMatrix_det_eq_slA4SourceFormula_iff` characterizing equality as $b = 0 \lor \mu_\Im^{(0)} = 0 \lor \mu^{(1)} = 0$.
  - Non-degenerate counterexample satisfying all standing positivity assumptions: `Papers.arxiv_2410_15338.slModeMatrix_det_source_formula_counterexample`.
  - Repaired determinant and characteristic polynomial: `Papers.arxiv_2410_15338.det_slModeMatrix` and `Papers.arxiv_2410_15338.charpoly_slModeMatrix`.

---

### 4. Weighted Triangulated $2$-Torus (WTT) $1$-Skeleton Regularity (`App. E` L982)

- **Source location (`arXiv:2410.15338v2`)**:
  - `Global_Dirac_resubmission_final.tex:982` (Appendix E).
- **Observation**:
  The text states: *"Therefore the network skeleton of the WTT is a regular lattice in which some nodes have degree $6$ and others degree $4$."* A regular graph cannot possess vertices of two different degrees; moreover, under periodic boundary conditions on the $\hat{L} \times \hat{L}$ square grid with one diagonal per square ($\hat{L} \ge 3$), every vertex is incident to $2$ horizontal, $2$ vertical, and $2$ diagonal edges, so the $1$-skeleton is $6$-regular and has no degree-$4$ vertex.
- **Proofs**:
  - `Papers.arxiv_2410_15338.simpleGraph_regular_not_two_degrees` shows no regular finite simple graph can realize two distinct vertex degrees.
  - `Papers.arxiv_2410_15338.wttSkeletonGraph_isRegularOfDegree_six`, `wttSkeletonGraph_no_degree_four`, `wttSkeletonGraph_regular_erratum` (for all $L \ge 3$), and `wttSkeletonGraph_five_regular_erratum` ($L = 5$).

---

### 5. Figure 8 Caption Parameter vs. Plot and Minor Notational Notes (`Sec. 6.3`, `Sec. 7.3`, `App. A`)

- **Figure 8 caption vs. plotted MSF curve (`Global_Dirac_resubmission_final.tex:731`, `figure8.png`)**:
  - The caption of Figure 8 (`L731`) prints $\mu_\Im^{(0)} = \mu_\Im^{(2)} = -1.5$ alongside $(\mu_1^{(1)})_\Re = (\mu_1^{(2)})_\Re = -0.5$, $(\mu_1^{(1)})_\Im = (\mu_1^{(2)})_\Im = -0.24$, and $\mu_\Re^{(0)} = \mu_\Re^{(2)} = 1.0$. With $\mu_\Im^{(0)} = -1.5$ and $\mu^{(1)} = -0.5 - 0.24 i$, one has $C_1 > 0$ and `slB2Max < 5`, so the genuine $5 \times 5$ WTT $L_0$-eigenmode $(1, 0)$ (having $\Lambda_0 > 5$) is not Hurwitz-stable (`Papers.arxiv_2410_15338.fig8_caption_vs_plot_mode_witness`).
  - Conversely, the MSF curve shown in the top-right panel of `figure8.png` matches the Figure 2 left-column parameters with $\mu_\Im^{(0)} = \mu_\Im^{(2)} = -0.5$ (the same parameters printed in Figures 5, 6, and 7), yielding $C_1 < 0$ and stability threshold $\hat{b}^2 = 192$, under which all nonzero eigenvalues of the $(4, 4, 1)$-weighted $5 \times 5$ WTT ($\le 36 < 192$) are Hurwitz-stable (`Papers.arxiv_2410_15338.fig7_fig8_wtt_five_witness`).
- **Minor typographical notations**:
  - **Decoupled linearized dynamics equation in Section 6.3 (Eq. (35), `L412`) vs. Appendix A (`L782`)**: `L412` writes $\bm{\gamma}_{[k]}\boldsymbol{\mathcal{D}}_{[k]} \otimes \boldsymbol{\mathcal{J}}_{\mathbf{h}}^{[k]}$ with a stray tensor product symbol $\otimes$, whereas Appendix A (`L782`) writes the matrix product $\bm{\gamma}_{[k]}\boldsymbol{\mathcal{D}}_{[k]} \boldsymbol{\mathcal{J}}_{\mathbf{h}}^{[k]}$ (formalized in `gtdsLinearizedODE_decoupling_iff`).
  - **$2$-dimensional GTDS equations in Section 7.3 (`L665`)**: prints $\vec{h}_1^{(1)}$ and $\vec{h}_1^{(2)}$ in the middle equation in place of the homogeneous coupling map $\vec{h}$ (`L327–343`, `L664`, `L666`).
  - **Appendix A intermediate notation (`L761`, `L770`, `L778`)**: writes $\delta\bm{\Psi}$ for $\delta\mathbf{X}$ (`L761`), $\otimes \mathbf{I}_{N_k}$ for $\otimes \mathbf{I}_d$ (`L770`, cf. `L759`), and $\boldsymbol{\mathcal{J}}_{\mathbf{f}}\bm{\Pi}_{[k]}\mathbf{X}$ in the middle step for $\boldsymbol{\mathcal{J}}_{\mathbf{h}}\bm{\Pi}_{[k]}\mathbf{X}$ (`L778`).

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2410_15338
lake exe axioms --module Papers.arxiv_2410_15338
```

# Formalization of Hauck--Sheng--Xing (`arXiv:2404.10159v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cory D. Hauck, Qiwei Sheng, and Yulong Xing, *"New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport Equation with Isotropic Scattering and Diffusive Scaling"* (`arXiv:2404.10159v1`, April 15, 2024).

## Source & Attribution

- **Title**: *New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport Equation with Isotropic Scattering and Diffusive Scaling*
- **Author(s)**: Cory D. Hauck, Qiwei Sheng, Yulong Xing
- **Copyright**: Copyright © 2024 Cory D. Hauck, Qiwei Sheng, Yulong Xing (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.10159 (`arXiv:2404.10159`, version `arXiv:2404.10159v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Hygiene

- All declarations reside strictly inside `namespace Papers.arxiv_2404_10159` across 24 leaf modules under `Papers/arxiv_2404_10159/`, re-exported by `Papers/arxiv_2404_10159.lean`.
- Every definition, theorem, lemma, corollary, problem, table, and discrepancy witness is formalized with zero `sorry`s and proven strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom or external axioms.
- All compiled mathematical claims of `arXiv:2404.10159v1` are formalized, including Sections 2--4, the mathematical models and Table 1 of Section 5, and Appendices A--B:
  - In Section 3.3 (`sections/asymp.tex:238-240`), the Remark notes that an $\mathcal{O}(h^{1/2})$ convergence rate for heterogeneous $\mathbb{P}_1/\mathbb{P}_0$ elements follows `[SHX2023]` and explicitly omits the proof to save space; the well-posedness (`Problem 3.1`) and diffusion-limit behavior (`k₀ ≥ 1`) are formalized in full.
  - In Section 5 (`sections/results.tex`), Table 1 (per-cell degree-of-freedom counts across 1D/2D/3D) and the explicit 1D $P_1$ (Section 5.1) and $P_3$ (Section 5.2) PDE models are formalized; the numerical experiment plots are empirical simulation outputs.
  - Section 6 (`sections/conclusion.tex`) consists solely of prose concluding remarks.
- Minor sign, scaling, quantifier, and indexing discrepancies in `arXiv:2404.10159v1` are documented collegially alongside explicit counterexample witnesses and formal repairs under `## Formalization Notes` below.

## Source Correspondence

| Paper Item (`arXiv:2404.10159v1`) | Primary Lean Declarations (`Papers.arxiv_2404_10159`) | Module |
| :--- | :--- | :--- |
| §2.1 Scaled RTE, standing assumptions, Eqs. (2.1), (2.2) | `sigmaScattEps`, `RTEStandingAssumptions`, `IsSteadyRTESolution`, `IsTimeDepRTESolution` | `ContinuumBDF.lean` |
| §2.1 Diffusion limit Eq. (2.4) (repaired sign + counterexample) | `repairedDiffusionOp`, `repairedDiffusionOp_eq_zero_imp_eq_zero`, `literalDiffusionOp_nonunique_witness`, `literalDiffusionOp_neg_energy_witness` | `ReducedGeometryDiffusion.lean` |
| §2.2 Reduced 1D slab & 2D plane-parallel RTEs | `IsRepaired1DSlabRTESolution`, `isSteadyRTESolution_lift1DToT3_iff`, `literal1DSlabRTE_discrepancy`, `Is2DPlaneParallelRTESolution`, `isSteadyRTESolution_lift2DToT3_iff` | `ReducedGeometryDiffusion.lean` |
| §2.3 BDF discretization & steady-state equivalence | `IsBDFStepSolution`, `isBDFStepSolution_iff_steady_equiv`, `RTEStandingAssumptions.bdfEffective`, `isBDFStepSolution_bdf1_iff_steady`, `isBDFStepSolution_bdf2_iff_steady`, `isBDFStepSolution_bdf3_iff_steady` | `ContinuumBDF.lean` |
| §2.4 Real harmonics, `P_N` basis, `P`, `R`, `A^(i)`, `\|A^(i)\|` | `realHarmonic`, `pnBasis`, `pnExpansion`, `permMatP`, `matR`, `fluxMat`, `absFluxMat`, `dotProduct_absFluxMat_e0_pos` | `SphericalHarmonics.lean` |
| §2.4 **Theorem 2.1** ($P_N$ well-posedness) | `PeriodicFluxSpace`, `IsContinuumPNSolution`, `existsUnique_continuumPN_solution`, `exists_nondegenerate_continuumPN_witness` | `ContinuumPNResolvent.lean`, `ContinuumPNWellPosed.lean` |
| §2.5 Mesh $\mathcal{T}^h$, $\mathbb{P}_k$/$\mathbb{Q}_k$, traces, jumps, continuous subspace | `PeriodicPolyhedralPartition`, `BrokenPoly`, `IsContinuousPeriodic`, `continuousPeriodicSubmodule`, `uniformCubePartition` | `PeriodicDGMesh.lean`, `BrokenPolySpace.lean`, `BrokenPolyGluing.lean`, `UniformCubeMesh.lean` |
| §2.5 **Problem 2.1** (Eq. (2.28a)) & **Lemma 2.2** (Eq. (2.32)) | `upwindFlux`, `dgBilinear`, `dgRhs`, `dgEnergyNorm`, `dgBilinear_self_eq_dgEnergyNormSq`, `isCoercive_dgBilinear`, `existsUnique_SH_DG` | `DGStability.lean` |
| §3.1 **Theorem 3.1** (Eq. (3.5)) & **Corollary 3.2** | `scalarFluxDG`, `currentVecDG`, `uniform_l2_bound_dgSolution`, `IsDiffLimitSolution`, `existsUnique_asympLimit`, `existsUnique_diffLimitSolution`, `corollary_k0_ge_one` | `AsymptoticFluxBounds.lean`, `AsymptoticLimit.lean` |
| §3.2 Diffusion limit reductions Eqs. (3.20), (3.22), (3.23), $\mathcal{O}(h)$ Poincaré bound | `IsDiffusionCG1Solution`, `IsAvgDiffusionCG1Solution`, `IsSymmAvgDiffusionCG1Solution`, `cellAvgPartialDeriv`, `poincare_uniformCubePartition`, `sum_partialDerivBroken_sub_cellAvgPartialDeriv_sq_le`, `literalCellAvg_identity_false` | `DiffusionLimit.lean`, `PoincareDiffusionLimit.lean` |
| §3.3 **Problem 3.1** (Eq. (3.24)) | `heterDeg`, `existsUnique_SH_DG_heter`, `exists_nondegenerate_SH_DG_and_heter_witness`, `existsUnique_asympLimit_heter_one`, `exists_nondegenerate_diffusionLimit_witness` | `BrokenPNPolySpace.lean`, `DGStability.lean`, `PoincareDiffusionLimit.lean` |
| §4 1D Fromm Eq. (4.9) & **Problem 4.1** (Eq. (4.10)) | `Hybrid1DState`, `absSlabFluxMat`, `not_posDef_absSlabFluxMat_even`, `literalProblem4_1_nonunique`, `IsRepairedProblem4_1Solution`, `repairedProblem4_1_conservation`, `existsUnique_repairedProblem4_1_witness` | `HybridDGFV1D.lean` |
| §4 **Problem 4.2** (Eq. (4.11)) | `frommCubeRecon`, `hybridDGBilinear`, `IsHybrid3DProblem4_2Solution`, `hybridDGBilinear_two_eq_dgBilinear`, `exists_nondegenerate_hybrid3DProblem4_2_witness` | `HybridDGFV3D.lean` |
| §5 **Table 1**, §§5.1--5.2 ($P_1$ & $P_3$ 1D models) | `table1_1d_cell_finranks`, `table1_1d_examples`, `table1_2d_cell_finranks`, `table1_2d_p3_example`, `table1_3d_cell_finranks`, `finrank_brokenPNPoly_table1_3d`, `isTimeDep1DPNSolution_one_iff`, `isTimeDep1DPNSolution_three_iff` | `BrokenPNPolySpace.lean`, `SlabPNModel.lean` |
| App. A.1 1D slab $P_N$ system & discrepancy witnesses | `slabFluxMatB`, `slabMatR`, `isSteady1DPNGalerkin_iff`, `literalAppendixA_R_inverted`, `literalAppendixA_B_missing_mu` | `SlabPNModel.lean` |
| App. A.2 Complex recurrences, 2D parity, reduced $P_N$ system, Tables B₁, B₃ | `cos_mul_sphericalHarmonic_eq`, `sin_cos_mul_sphericalHarmonic_eq`, `complexSHMoment_neg_of_isAzimuthalEven`, `reducedMatB1`, `reducedMatB3`, `isReduced2DPNSolution_iff_scalar`, `reducedMatB1_three_table`, `reducedMatB3_three_table`, `literalAppendixA_Y11_norm_ne_one`, `literalAppendixA_mu_range_false`, `literalAppendixA_symm_sign_missing` | `ComplexHarmonicRecurrence.lean`, `ReducedPNModels.lean` |
| App. B 2D $\mathbb{Q}_1$+Fromm hybrid scheme (mixed system, traces, Fromm stencils) | `Hybrid2DState`, `evalCell2D_crossFlux_eq_zero`, `absReducedMatB1`, `absReducedMatB3`, `IsHybrid2DSolution`, `repairedHybrid2D_conservation`, `existsUnique_hybrid2D_twoByTwo`, `not_posDef_absReducedMatB1_one_and_B3`, `literalAppendixB_B2_discrepancy`, `literalAppendixB_D1_discrepancy`, `literalAppendixB_B3_zero_extract_false` | `HybridDGFV2DBasis.lean`, `HybridDGFV2DProjections.lean`, `HybridDGFV2D.lean`, `HybridDGFV2DAnalysis.lean` |

## Module Map

- `Papers/arxiv_2404_10159.lean`: Umbrella file publicly re-exporting all 24 modules below.
- `SphericalHarmonics.lean`: Orthonormal real harmonics on $\mathbb{S}^2$, $(N+1)^2$ $P_N$ indexing, $\mathbf{P}$, $\mathbf{R}$, $\mathbf{A}^{(i)}$, spectral $|\mathbf{A}^{(i)}|$, and $\mathbf{e}_0$ positivity.
- `ContinuumBDF.lean`: Scaled steady/time-dependent RTEs, `RTEStandingAssumptions`, and $s$-step BDF steady-state equivalences (`bdf1`--`bdf3`).
- `ReducedGeometryDiffusion.lean`: Periodic divergence theorem, repaired diffusion operator + sign witnesses, and 1D slab / 2D plane-parallel RTE equivalences.
- `PeriodicDGMesh.lean`: Unit cube, $\mathbb{T}^3$ quotient map, local $\mathbb{P}_k$/$\mathbb{Q}_k$ polynomial spaces, and `PeriodicPolyhedralPartition` with paired facets and Gauss--Green integration by parts.
- `BrokenPolySpace.lean`: Broken polynomial spaces `BrokenPoly`, bridge to `FiniteElement.brokenPolySubmodule` and $L^2((0,1)^3)$, broken derivatives, and facet traces/averages/jumps.
- `BrokenPolyGluing.lean`: Partner facet cancellations, `IsContinuousPeriodic` characterization via vanishing facet jumps, $k=0$ constancy on connected meshes, and continuous torus lift `evalContinuous`.
- `UniformCubeMesh.lean`: Uniform $M \times M \times M$ periodic cube mesh `uniformCubePartition`, aspect ratio, continuous $\mathbb{Q}_k$ hat element (`k ≥ 1`), and joint non-vacuity witness.
- `ComplexHarmonicRecurrence.lean`: Explicit polar and azimuthal recurrence identities for normalized complex spherical harmonics (`coeffA`--`coeffF`).
- `BrokenPNPolySpace.lean`: Product $P_N$ broken spaces `BrokenPNPoly` (homogeneous and heterogeneous degrees), multiplier `matQ`, source moments, and Section 5 Table 1 `finrank` theorems.
- `ContinuumPNResolvent.lean`: Toroidal Fourier calculus, weak flux-divergence space, symbol matrix `fluxSymbolMat`, and shifted hyperbolic resolvent bounds.
- `ContinuumPNWellPosed.lean`: Graph space `PeriodicFluxSpace` ($\mathbf{W}$), Theorem 2.1 (`existsUnique_continuumPN_solution`) via Banach contraction, and non-degenerate witness.
- `DGStability.lean`: Upwind DG bilinear form `dgBilinear`, Lemma 2.2 (`dgBilinear_self_eq_dgEnergyNormSq`), coercivity, Lax--Milgram well-posedness of Problems 2.1 and 3.1, and non-vacuity witness.
- `SlabPNModel.lean`: Appendix A.1 1D slab $P_N$ system, Sections 5.1--5.2 $P_1$/$P_3$ models, and 1D Appendix A discrepancy witnesses.
- `ReducedPNModels.lean`: Appendix A.2 azimuthal parity (`u_\ell^{-\kappa} = (-1)^\kappa u_\ell^\kappa`), reduced 2D $P_N$ matrices, Tables B₁/B₃, and Appendix A discrepancy witnesses.
- `AsymptoticFluxBounds.lean`: Discrete scalar flux $\phi^{\varepsilon,h}$ and scaled current $\mathbf{J}^{\varepsilon,h}$, $\varepsilon$-uniform energy bounds, and subsequential continuity.
- `AsymptoticLimit.lean`: Theorem 3.1 ($\varepsilon \to 0$ asymptotic limit `existsUnique_asympLimit` and uniqueness of `IsDiffLimitSolution`) and Corollary 3.2 (`k₀ ≥ 1`).
- `DiffusionLimit.lean`: Section 3.2 diffusion reductions (`IsDiffusionCG1Solution`, `IsAvgDiffusionCG1Solution`, `IsSymmAvgDiffusionCG1Solution`) with repaired $|K|^{-1}$ normalization and Lax--Milgram well-posedness.
- `PoincareDiffusionLimit.lean`: 1D equivalence of all three diffusion discretizations, multi-dimensional $\mathcal{O}(h)$ Poincaré bound, heterogeneous $k_0 \ge 1$ limit, and discrepancy/non-vacuity witnesses.
- `HybridDGFV1D.lean`: Section 4 1D Fromm reconstruction, weighted $|\mathbf{B}|$ and even-$N$ singularity refutation, non-uniqueness counterexample for literal summed Problem 4.1, cellwise repair, conservation, and unique nonzero witness.
- `HybridDGFV3D.lean`: Section 4 Problem 4.2 3D hybrid DG/FV scheme on `uniformCubePartition`, exact reduction on $2 \times 2 \times 2$, and non-degenerate witness.
- `HybridDGFV2DBasis.lean`: Appendix B 2D rectangular mesh coordinates, reference basis integrals, and $\mathbb{Q}_1$/$\mathbb{P}_0$ state `Hybrid2DState`.
- `HybridDGFV2DProjections.lean`: Exact rectangular moment projections of the 2D reduced $P_N$ system and vanishing of discrete cross-flux volume integrals.
- `HybridDGFV2D.lean`: 2D boundary traces, 6-point Fromm stencils, weighted $|\mathbf{B}^{(1)}|$ and $|\mathbf{B}^{(3)}|$, repaired `IsHybrid2DSolution`, and periodic conservation.
- `HybridDGFV2DAnalysis.lean`: Concrete $2 \times 2$ periodic $P_1$ unique-solvability witness and Appendix B discrepancy witnesses.

## Formalization Notes

All items below concern minor typographical, sign, scaling, normalization, definiteness, or indexing discrepancies in the compiled TeX source of `arXiv:2404.10159v1`. For every discrepancy affecting a mathematical statement or formula, the formalization proves a public counterexample witness refuting the literal printed expression under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) alongside the intended repaired formulation and all downstream results:

1. **Diffusion equation sign omission (`sections/prelim.tex:88,95`, `arXiv:2404.10159v1`)**:
   Steady-state diffusion Eq. (2.4) (`sections/prelim.tex:88`) and the unlabelled time-dependent diffusion Eq. (2.5a) (`sections/prelim.tex:95`) print $+\nabla\cdot\big(\frac{1}{3\sigma_{\mathrm{t}}}\nabla u\big)$ (respectively $+\nabla\cdot\big(\frac{1}{3\sigma_{\mathrm{t}}}\nabla \psi\big)$) without the leading minus sign on the diffusive term.
   - **Formal refutation**: `Papers.arxiv_2404_10159.literalDiffusionOp_nonunique_witness` exhibits positive cross-sections ($\sigma_{\mathrm{t}} = 1/3$, $\sigma_{\mathrm{a}} = 4\pi^2$) and a nonzero periodic cosine mode in the kernel of `literalDiffusionOp`, and `Papers.arxiv_2404_10159.literalDiffusionOp_neg_energy_witness` exhibits strictly negative quadratic energy (`ReducedGeometryDiffusion.lean`).
   - **Formal repair**: `Papers.arxiv_2404_10159.repairedDiffusionOp` restores the minus sign $-\nabla\cdot\big(\frac{1}{3\sigma_{\mathrm{t}}}\nabla u\big) + \sigma_{\mathrm{a}} u$, with energy coercivity and uniqueness proved in `ReducedGeometryDiffusion.lean`.

2. **1D slab RTE missing $\varepsilon$ scaling on source (`sections/prelim.tex:122`, `arXiv:2404.10159v1`)**:
   The 1D slab RTE (`sections/prelim.tex:122`) prints $+ f$ instead of $+ \varepsilon f$ on the right-hand side (cf. Eq. (2.1), the 2D plane-parallel RTE, Eq. (4.1), and Appendix A.1).
   - **Formal refutation**: `Papers.arxiv_2404_10159.literal1DSlabRTE_discrepancy` (`ReducedGeometryDiffusion.lean`) shows that for $\varepsilon = 1/2$, $\sigma_{\mathrm{t}} = \sigma_{\mathrm{a}} = f_1 = u_1 = 1$, the constant state satisfies both `IsSteadyRTESolution` and `IsRepaired1DSlabRTESolution` while violating `IsLiteral1DSlabRTESolution`.
   - **Formal repair**: `Papers.arxiv_2404_10159.IsRepaired1DSlabRTESolution` restores $\varepsilon f$, matching `IsSteadyRTESolution` via `isSteadyRTESolution_lift1DToT3_iff`.

3. **Broken polynomial space ambient $L^2$ domain typo (`sections/prelim.tex:461-462`, `arXiv:2404.10159v1`)**:
   The broken polynomial space definition (`sections/prelim.tex:461-462`) writes $v \in L^2(\mathbb{S})$ for the spatial ambient space $L^2(X)$.
   - **Formal repair**: `Papers.arxiv_2404_10159.BrokenPoly` (`BrokenPolySpace.lean`) defines piecewise polynomials on cells of the spatial partition `PeriodicPolyhedralPartition` of $X \cong \mathbb{T}^3$ and embeds into $L^2((0,1)^3)$ via `evalBroken_memLp_unitCubeOpen` (`FiniteElement.brokenPolySubmodule`).

4. **Missing $|K|^{-1}$ factor in cell-averaged gradient (`sections/asymp.tex:197`, `arXiv:2404.10159v1`)**:
   Section 3.2 defines $\overline{\nabla v_0}|_K = (\nabla v_0, 1)_K$ omitting the cell-volume normalization $1/|K|$, breaking both dimensional homogeneity and the $L^2$ projection identity $(\mathbf{J}, \nabla v_0)_K = (\mathbf{J}, \overline{\nabla v_0})_K$ (`sections/asymp.tex:200`).
   - **Formal refutation**: `Papers.arxiv_2404_10159.literalCellAvg_identity_false` (`PoincareDiffusionLimit.lean`) shows on cell $K_0 = (0,0,0)$ of the $2 \times 2 \times 2$ uniform cube mesh that $(\mathbf{J}, \nabla v_0)_{K_0} = 1/4 \neq 1/32 = (\mathbf{J}, (\nabla v_0, 1)_{K_0})_{K_0}$.
   - **Formal repair**: `Papers.arxiv_2404_10159.cellAvgPartialDeriv` (`DiffusionLimit.lean`) restores $|K|^{-1}$, establishing exact $L^2$ orthogonality (`setIntegral_cellOpen_const_mul_partialDerivBroken_eq`), the reductions in Section 3.2, and the $\mathcal{O}(h)$ Poincaré bound (`sum_partialDerivBroken_sub_cellAvgPartialDeriv_sq_le`).

5. **1D dissipation matrix $|\mathbf{B}|$ positive-definiteness claim (`sections/asymp.tex:468`, `arXiv:2404.10159v1`)**:
   Line 468 claims $\mathbf{D} = |\mathbf{B}|$ is a positive definite matrix, whereas for every even $N = 2k$ (including $N = 0$ and $N = 2$), $\mathbf{B}$ and $|\mathbf{B}|$ have a nontrivial kernel vector and fail positive definiteness.
   - **Formal refutation**: `Papers.arxiv_2404_10159.not_posDef_absSlabFluxMat_even` (`HybridDGFV1D.lean`) constructs a nonzero even-mode kernel vector for every $N = 2k$, proving `(absSlabFluxMat (2 * k)).mulVec v = 0`, `dotProduct v ((absSlabFluxMat (2 * k)).mulVec v) = 0`, and `¬ (absSlabFluxMat (2 * k)).PosDef`.

6. **Summed Problem 4.1 destroys uniqueness (`sections/asymp.tex:527-540`, `arXiv:2404.10159v1`)**:
   Equations (4.10a)–(4.10b) print $\sum_{i=1}^M (\cdots) = \sum_{i=1}^M (\cdots)$ summed across all cells instead of holding cellwise for every $i = 1, \dots, M$.
   - **Formal refutation**: `Papers.arxiv_2404_10159.literalProblem4_1_nonunique` (`HybridDGFV1D.lean`) shows for $M = 2$, $N = 1$, $\varepsilon = 1/2$, $\sigma_{\mathrm{t}} = 2$, $\sigma_{\mathrm{a}} = 1$, $f = 0$ that both $0$ and a nonzero alternating mode-0 state solve `IsLiteralProblem4_1Solution`, refuting unique solvability.
   - **Formal repair**: `Papers.arxiv_2404_10159.IsRepairedProblem4_1Solution` enforces the equations cellwise for each $i$, yielding global conservation (`repairedProblem4_1_conservation`) and unique nonzero solvability (`existsUnique_repairedProblem4_1_witness`).

7. **Appendix A spherical harmonic normalization & exponent (`sections/appendix.tex:8,13`, `arXiv:2404.10159v1`)**:
   Line 8 prints $\sqrt{\frac{2\ell+1}{4\pi}}\frac{(\ell-\kappa)!}{(\ell+\kappa)!} P_\ell^\kappa(\mu) e^{i\kappa\varphi}$ omitting the square root around the factorial ratio; line 13 prints $(1-\mu^2)^{m/2}$ instead of $(1-\mu^2)^{\kappa/2}$.
   - **Formal refutation**: `Papers.arxiv_2404_10159.literalAppendixA_Y11_norm_ne_one` (`ReducedPNModels.lean`) proves that `literalAppendixAY 1 1` has $L^2(\mathbb{S}^2)$ norm squared $1/2 \neq 1$.
   - **Formal repair**: `SphericalHarmonic.sphericalHarmonic` uses the normalized factor $\sqrt{\frac{2\ell+1}{4\pi}\frac{(\ell-\kappa)!}{(\ell+\kappa)!}}$ with $(1-\mu^2)^{|\kappa|/2}$.

8. **Appendix A.1 1D $R_\ell$ inversion and missing $\mu$ in $\mathbf{B}$ (`sections/appendix.tex:59,62`, `arXiv:2404.10159v1`)**:
   Line 59 defines $R_\ell = \delta_{\ell,0}$ instead of $1 - \delta_{\ell,0}$, and line 62 omits $\mu$ inside $\int_{-1}^1 P_\ell(\mu) P_{\ell'}(\mu)\,\mathrm{d}\mu$.
   - **Formal refutation**: `Papers.arxiv_2404_10159.literalAppendixA_R_inverted` (`SlabPNModel.lean`) shows `literalSlabMatR` disagrees with `slabMatR` for all $N \ge 1$ and breaks the $P_1$ equilibrium; `Papers.arxiv_2404_10159.literalAppendixA_B_missing_mu` proves that `literalSlabFluxMatB N` collapses to the identity matrix `1` for every $N$.
   - **Formal repair**: `Papers.arxiv_2404_10159.slabMatR` ($1 - \delta_{\ell,0}$) and `Papers.arxiv_2404_10159.slabFluxMatB` (including $\mu$) recover the 1D $P_1$ and $P_3$ PDE models (Sections 5.1–5.2) in `SlabPNModel.lean`.

9. **Appendix A.2 polar range $\mu \in [0, 1]$ (`sections/appendix.tex:191`, `arXiv:2404.10159v1`)**:
   Line 191 writes $\mu \in [0, 1]$ for $\mu = \cos\theta$ with $\theta \in [0, \pi]$.
   - **Formal witness**: `Papers.arxiv_2404_10159.literalAppendixA_mu_range_false` (`ReducedPNModels.lean`) witnesses $\cos\pi = -1 \notin [0, 1]$ while $\cos\theta \in [-1, 1]$ on $[0, \pi]$.

10. **Appendix A.2 missing $(-1)^\kappa$ sign in azimuthal parity (`sections/appendix.tex:262-264`, `arXiv:2404.10159v1`)**:
    Lines 262–264 state $\mathbf{u}^\kappa = \mathbf{u}^{-\kappa}$ (dropping $(-1)^\kappa$), whereas azimuthally even real fluxes obey $u_\ell^{-\kappa} = (-1)^\kappa u_\ell^\kappa$.
    - **Formal refutation**: `Papers.arxiv_2404_10159.literalAppendixA_symm_sign_missing` (`ReducedPNModels.lean`) verifies on $u(\boldsymbol{\omega}) = \omega_0$ that $u_1^{-1} = -u_1^1 \neq u_1^1$, and that imposing $u_\ell^{-1} = u_\ell^1$ annihilates the entire $\kappa = 0$ scalar $x$-flux operator `pn2DScalarXFlux`, contradicting the nonzero entries $(0,4) = -F_1^1$ and $(2,4) = E_1^1$ of Table B₁.
    - **Formal repair**: `Papers.arxiv_2404_10159.complexSHMoment_neg_of_isAzimuthalEven` and `Papers.arxiv_2404_10159.realSHMoment_neg_of_isAzimuthalEven` prove $u_\ell^{-\kappa} = (-1)^\kappa u_\ell^\kappa$, and `pn2DScalarXFlux_kappa_zero_of_symm` recovers the reduced 2D $P_N$ system (Appendix A.2) and Tables B₁, B₃.

11. **Appendix B 2D upwind dissipation matrices and mixed-scheme flux typos (`sections/appendix.tex:420,449,457,466,474,481`, `arXiv:2404.10159v1`)**:
    - Line 420 writes `D^1 = |B|^1`, `D^3 = |B|^3` and claims they are positive definite (whereas $|B^{(1)}|$ in $P_1$ and $|B^{(3)}|$ for all $N$ are singular, and $B^{(1)}$ requires diagonal-weight symmetrization $W^{-1}|W B^{(1)} W^{-1}|W$); refuted by `Papers.arxiv_2404_10159.not_posDef_absReducedMatB1_one_and_B3` (`HybridDGFV2DAnalysis.lean`).
    - Line 449 writes 1D-indexed moments $\widehat{\mathbf{u}}_{0,i}, \widecheck{\mathbf{u}}_{0,i}, \widetilde{\mathbf{u}}_{0,i}$ and test factors $\xi_i, \mu_i, \mu_i\xi_i$ instead of $\widehat{\mathbf{u}}_{0,i,j}, \widecheck{\mathbf{u}}_{0,i,j}, \widetilde{\mathbf{u}}_{0,i,j}$ and $\xi_i, \eta_j, \xi_i\eta_j$.
    - Lines 457 and 466 write $\mathbf{B}^{(2)}$ at $z_{j-1/2}$ where $\mathbf{B}^{(3)}$ is required; refuted by `Papers.arxiv_2404_10159.literalAppendixB_B2_discrepancy` (`HybridDGFV2DAnalysis.lean`).
    - Line 474 writes $\mathbf{D}^{(1)}$ at $z_{j+1/2}$ where $\mathbf{D}^{(3)} = |\mathbf{B}^{(3)}|$ is required; refuted at $N = 2$ by `Papers.arxiv_2404_10159.literalAppendixB_D1_discrepancy` (`HybridDGFV2DAnalysis.lean`).
    - Line 481 writes $(\mathbf{B}^{(3)}\overline{\mathbf{u}}_{i,j})_0 = \mathbf{B}^{(3)}\overline{\mathbf{u}}_{0,i,j}$; refuted by `Papers.arxiv_2404_10159.literalAppendixB_B3_zero_extract_false` (`HybridDGFV2DAnalysis.lean`).
    - **Formal repair**: `Papers.arxiv_2404_10159.absReducedMatB1`, `Papers.arxiv_2404_10159.absReducedMatB3`, and `Papers.arxiv_2404_10159.IsHybrid2DSolution` (`HybridDGFV2D.lean`) restore exact weighted spectral dissipation and $\mathbf{B}^{(3)}, \mathbf{D}^{(3)}$ fluxes, yielding `repairedHybrid2D_conservation` (`HybridDGFV2D.lean`) and `existsUnique_hybrid2D_twoByTwo` (`HybridDGFV2DAnalysis.lean`).

12. **Appendix B 2D Fromm edge and jump index typos (`sections/appendix.tex:523,540,550,553`, `arXiv:2404.10159v1`)**:
    Missing subscript $\ell$ in $\overline{\mathbf{u}}_{i,j+1}$ (line 523), $3\overline{\mathbf{u}}_{i+1,j} - 3\overline{\mathbf{u}}_{i,j}$ (line 540), $\overline{\mathbf{u}}_{i-1,j+1}$ (line 550), and $\overline{\mathbf{u}}_{i+1,j}$ (line 553).
    - **Formal repair**: `Papers.arxiv_2404_10159.frommXMinus2D`, `Papers.arxiv_2404_10159.frommXJumpRight2D_eq`, `Papers.arxiv_2404_10159.frommZJumpRight2D_eq`, and `Papers.arxiv_2404_10159.frommZJumpLeft2D_eq` (`HybridDGFV2D.lean`) supply the uniform $\ell$-indexed 6-point stencils.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2404_10159
lake exe axioms --module Papers.arxiv_2404_10159
```

# A Fast Offline/Online Forward Solver for Stationary Transport Equation (`arXiv:2401.03147v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Jingyi Fu and Min Tang, *A fast offline/online forward solver for stationary transport equation with multiple inflow boundary conditions and varying coefficients* (`arXiv:2401.03147v1`), organized across 17 submodules inside `namespace Papers.arxiv_2401_03147` and exported via `Papers/arxiv_2401_03147.lean`.

## Source & Attribution

- **Title**: *A fast offline/online forward solver for stationary transport equation with multiple inflow boundary conditions and varying coefficients*
- **Author(s)**: Jingyi Fu, Min Tang
- **Copyright**: Copyright © 2024 Jingyi Fu, Min Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03147 (`arXiv:2401.03147v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All modules in `Papers.arxiv_2401_03147` compile with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, external pillars, or open-conjecture assumptions.

Coverage and stated hypotheses match `arXiv:2401.03147v1`:
- **Discrete-ordinate quadratures & diffusion limits (Sec. 2.1, App. A.1–A.2)**: Proved for arbitrary order $M \ge 1$ (1D Gauss–Legendre with $2M$ symmetric ordinates) and $N \ge 1$ (2D $S_N$ product-quadrant quadrature with $\tilde{M} = 4M = 2N(N+1)$ ordinates), including full- and half-range moments, strict disk/interval bounds, symmetry, and formal Hilbert asymptotic equivalence with the 1D and 2D diffusion limits.
- **1D TFPM & fast solvers (Sec. 2.2, Sec. 3, App. B, Sec. 5.1 Ex. 1)**: Fundamental cell bases (`exists_gaussLegendre1D_cellBasis`), ODE satisfaction, and unconditional global, Case I PLU, and Case II matrix-form (`omegaCMatrix`) unique solvability are proved for every $M \ge 1$ ($2M$ ordinates) in the physical regime $\varepsilon_i^2 \sigma_{a,i} \le \sigma_{T,i}$ alongside exact QR/PLU equivalence, Remark 3.2 Householder QR flop formula, Remark 3.3–3.4 offline/online flop and storage entry counts, and the 4-cell continuous-profile multiscale Example 1 witness (`example1_caseII_nonvacuous`).
- **2D TFPM, domain decomposition & fast solvers (Sec. 2.3, Sec. 4, Sec. 5.2)**: General 2D `QRNullElim`/`PLUFactor`, Proposition 4.1, sparse layer matrices `B_s, D_s, A_s^\pm`, forward/backward 4-block QR sweeps (`ForwardSweep2D`, `BackwardSweep2D`, `CaseIIForwardSweep2D`), automatic local nonsingularity from trivial global/exterior kernel, annular Remark 4.2–4.3 QR/offline/online flop asymptotics and Remark 4.5 storage bound (`19 I^3 \tilde{M}^2`), and Case II `F_{s,s'}^\pm` / `H_s` online equivalence are proved for general balanced quadratures; unconditional 2D well-posedness and the explicit `sn2D_one_cellBasis` and Example 3 `10 × 10` four-inclusion benchmark are proved in the four-direction $S_1$ (`N = 1`, $\tilde{M} = 4$) regime with positive absorption (`0 < \sigma_{a,i,j}`), complemented by an explicit $\sigma_a = 0$ spurious midpoint kernel counterexample (`pureScatteringSnOne_spurious_globalSolution`). Example 2 (`\eqref{es}`) is proved both for arbitrary valid eigenpairs (`example2_exactSolution_solvesPDE`) and in full in the $S_1$ regime for all $0 < \varepsilon$ with $\varepsilon^2 < 2$ (`example2_sn2D_one_of_eps`) and explicitly at $\varepsilon = 1$ (`example2_sn2D_one_solvesPDE`), including unit sup-norm eigenvectors, smallest/second-smallest positive eigenvalue characterizations, and basis membership/non-membership contrast.
- **Non-theorem empirical content**: MATLAB runtime measurements, GMRES iteration comparisons, numerical error plots, and unstructured distorted quadrilateral mesh convergence tests in Section 5 are empirical observations outside the formal theorem scope (only exact analytical definitions, benchmark geometries/inflows, and analytical exact solutions such as Example 2 `\eqref{es}` are formalized).
- **Verified source discrepancies**: Minor sign/normalization/index/block-order discrepancies in compiled displays of `arXiv:2401.03147v1` are repaired in the formalization and accompanied by compiling counterexamples documented under `## Formalization Notes` below.

## Module Map

| Module | Source Coverage | Key Formalized Contents |
| :--- | :--- | :--- |
| `Quadrature1D.lean` | Sec. 2.1, 2.2, App. A.1 | `Quad1D`, `gaussLegendre1D`, moments, `transportEigMatrix`, `M = 1` witnesses |
| `Quadrature2D.lean` | Sec. 2.1, 2.3, App. A.2 | `Quad2D`, `BalancedQuad2D`, `sn2D`, `snBalanced2D`, moments, `N = 1` unnormalized weight counterexamples |
| `DiffusionLimit.lean` | Sec. 2.1, App. A.1–A.2 | `SolvesDiscreteOrdinate1D`/`2D`, `SolvesDiffusion1D`/`2D`, Hilbert asymptotics, discrete & continuum `\eqref{2deq}` `ε` witnesses |
| `Elimination.lean` | Sec. 3.1, 3.2, 4.1 | `QRNullElim`, `TwoBlockQRElim`, `FourBlockQRElim`, `PLUFactor`, `isUnit_of_mulVec_eq_zero` |
| `CellBasis1D.lean` | Sec. 2.2, 3.1 | `Cell1D`, `Mode1D`, `CellBasis1D`, `Partition1D`, secular spectral existence, `\eqref{psin0}`/`\eqref{psie0}` witnesses |
| `CellBasis2D.lean` | Sec. 2.3 | `Cell2D`, `Mode2D`, `CellBasis2D`, directional subblocks, `sn2D_one_cellBasis` |
| `Example2D.lean` | Sec. 5.2 Ex. 2 | `obliqueExpField`, `example2ExactSolution`, `example2_sn2D_one_of_eps`, `example2_sn2D_one_solvesPDE`, spectral ordering & basis contrast |
| `Solver1DCaseI.lean` | Sec. 3.1, 3.2 Case I, App. B | `globalMatrix1D`, unconditional 1D physical well-posedness, `ForwardSweep1D`/`BackwardSweep1D`, `Offline1DCache` |
| `Solver1DCaseII.lean` | Sec. 3.1–3.2 Case II | Remark 3.2 QR flops, `subPartition_invariant`, `SubintervalTransfer1D`, `CaseIIDecomp1D`, `existsUnique_caseII_of_physical` |
| `Solver1DCaseIIMatrix.lean` | Sec. 3.2 `\eqref{3.26}` | `omegaCEquiv`, `omegaCMatrix`, `omegaCMatrix_mulVec_eq_iff`, `isUnit_omegaCMatrix_of_physical` |
| `Example1D.lean` | Sec. 3.2 Rem. 3.3–3.4, Sec. 5.1 Ex. 1 | 1D Case I/II flops & storage (`caseI_offline_flops_1d`, `caseI_offline_storage_1d`, `caseII_offline_storage_1d`), Remark 3.4 typo witness, `example1_caseII_nonvacuous` |
| `DomainDecomp2D.lean` | Sec. 2.3, 4.1 | `Mesh2D`, `BoundaryInflow2D`, `LayerDecomp2D`, `bfsLayerDecomp2D`, `annularDecomp2D`, Proposition 4.1 |
| `LayerMatrices2D.lean` | Sec. 2.3, 4.1–4.2 | `dirOutMatrix`/`dirInMatrix`, `matB`, `matD`, `matAPlus`/`matAMinus`, `caseII_layerMatrices_invariant`, `IsExteriorSolution` |
| `LayerSweeps2D.lean` | Sec. 4.1–4.2 | `ForwardSweep2D`, `BackwardSweep2D`, `General2DCache`, automatic local nonsingularity & PLU equivalence |
| `WellPosed2D.lean` | Sec. 2.3, 4.1–4.2 | `cellMidFluxQuad`, unconditional `S_1` global & exterior well-posedness, `σ_a = 0` spurious mode, `4 × 4` witness |
| `Solver2DCaseI.lean` | Sec. 4.1–4.2 Case I | Annular layer counts, `annularHMinus`, `annularCaseI_plu_eq_iff_of_isAbsorbingSnOne`, Remark 4.2–4.3/4.5 bounds, Fig. 3(a) witness |
| `Solver2DCaseII.lean` | Sec. 4.2 Case II, Sec. 5.2 Ex. 3 | `matFPlus`, `CaseIIForwardSweep2D`, `CaseIICache2D`, `\eqref{bs}` swapped-block counterexample, `example3_caseII_nonvacuous` |

## Formalization Notes

All items below record minor typographical or notational discrepancies observed in the compiled LaTeX source (`main.tex`) of `arXiv:2401.03147v1`. Each discrepancy is formalized with a compiling standard-Lean-axioms counterexample inside `Papers.arxiv_2401_03147` alongside the repaired mathematical definition or statement.

### 1. Section 2.1: Missing $\varepsilon(x,y)$ Factor in 2D Continuum Equation `\eqref{2deq}` and Inflow Typo

- **Source location**: `main.tex:255` and `main.tex:276` (`arXiv:2401.03147v1`).
- **Printed statement**: Equation `\eqref{2deq}` writes the absorption coefficient inside the 2D continuum transport operator as $\frac{\tilde{\sigma}_S(x,y)}{\varepsilon(x,y)} + \tilde{\sigma}_a(x,y)$, omitting the rescaled mean free path factor $\varepsilon(x,y)$ multiplying $\tilde{\sigma}_a(x,y)$ that appears in the 3D equation `\eqref{3deq}` (`main.tex:223`), the 1D equation `\eqref{1deq}` (`main.tex:236`), and the 2D discrete-ordinate equation `\eqref{eqad2}` (`main.tex:270`). Additionally, `main.tex:276` repeats $\psi_m(x_l, y) = \psi_{l,m}(y)$ for $c_m < 0$ in place of $\psi_m(x_r, y) = \psi_{r,m}(y)$ (as in `\eqref{2dbc}` at `main.tex:261` and `\eqref{bc2d}` at `main.tex:534`).
- **Counterexamples (`DiffusionLimit.lean`)**:
  - `Papers.arxiv_2401_03147.printed2DEqResidual_sub_transportResidual2D` proves the exact pointwise discrete-ordinate difference $(1 - \varepsilon)\sigma_a(x,y)\psi_m(x,y)$, and `Papers.arxiv_2401_03147.printedContinuum2DEqResidual_sub_continuum2DEqResidual` proves the exact pointwise continuum difference $(1 - \varepsilon)\sigma_a(x,y)\psi(x,y,\zeta,\theta)$.
  - `Papers.arxiv_2401_03147.errata_2deq_missing_eps_hilbert` instantiates `expDiffusionSol2D` ($\phi(x,y) = e^{x+y}$) with $\tilde{\sigma}_S \equiv 1$, $\tilde{\sigma}_a \equiv 2/3$ under `sn2D (N := 1) le_rfl`, proving that `SolvesDiffusion2D` holds on $[0,1]^2$ and the weighted `transportResidual2D` of the truncated Hilbert ansatz vanishes identically for all $\varepsilon \neq 0$, whereas the weighted `printed2DEqResidual` equals $(1 - \varepsilon)\frac{2}{3}e^{x+y} > 1/3$ for $0 < \varepsilon < 1/2$, violating the $O(1)$ diffusion-limit balance `\eqref{2ddiff}`.
  - `Papers.arxiv_2401_03147.errata_2deq_continuum_missing_eps_hilbert` proves the analogous continuum spherical-integral counterexample over `continuumAvg2D` for the continuous truncated Hilbert ansatz $\phi(x,y) - \varepsilon(c(\zeta,\theta)\phi_x + s(\zeta,\theta)\phi_y)$ on $\phi(x,y) = e^{x+y}$: for all $\varepsilon \neq 0$, `continuumAvg2D (continuum2DEqResidual ...)` vanishes identically, whereas `continuumAvg2D (printedContinuum2DEqResidual ...)` equals $(1 - \varepsilon)\frac{2}{3}e^{x+y} > 1/3$ for $0 < \varepsilon < 1/2$.
- **Repaired formalization**: `continuum2DEqResidual`, `transportResidual2D`, and `SolvesDiscreteOrdinate2D` (`DiffusionLimit.lean`) include $\varepsilon\tilde{\sigma}_a$, and `BoundaryInflow2D` / `Mesh2D.IsGlobalSolution` (`DomainDecomp2D.lean`) impose $\psi_{r,m}$ on the right boundary $x_r$ for $c_m < 0$.

### 2. Section 2.2: Swapped Exponential Sign Anchors in `\eqref{psin0}`–`\eqref{psie0}` and Zero-Absorption Linear Mode Rescaling

- **Source location**: `main.tex:349` and `main.tex:353` (`\label{psie0}`, `arXiv:2401.03147v1`).
- **Printed statement**:
  1. Equations `\eqref{psin0}` and `\eqref{psie0}` swap the eigenvalue sign predicates $\lambda_i^{(k)} > 0$ and $\lambda_i^{(k)} < 0$ on the two exponential terms relative to `\eqref{defpsik}` (`main.tex:337–338`), pairing $\lambda_i^{(k)} > 0$ with $x - x_{i-1}$ and $\lambda_i^{(k)} < 0$ with $x - x_i$.
  2. Equation `\eqref{psie0}` also omits the `+` sign before $\alpha_{1,i}\mathbf{e}$ and writes $x\mathbf{e} - \frac{\varepsilon_i \boldsymbol{\mu}}{\sigma_{T,i}}$, whereas the basis definition at `main.tex:344` sets $\boldsymbol{\psi}_i^{(2)}(x) = \frac{\sigma_{T,i}}{\varepsilon_i}x\mathbf{e} - \boldsymbol{\mu}$.
- **Counterexamples (`CellBasis1D.lean`)**:
  - `Papers.arxiv_2401_03147.errata_1D_swapped_exp_blowup` constructs a physical two-ordinate (`M = 1`) cell $[0, 20]$ with $\sigma_T = 3$, $\sigma_a = 1$, $\varepsilon = 1/2$ and positive eigenpair $(\lambda = 3/2, \xi^+)$ of `matLambda`, proving that at the midpoint $x = 10$ the properly anchored mode `\eqref{defpsik}` equals $\exp(-30) < 1$ while the swapped factor in `\eqref{psin0}` equals $\exp(30) > 100$.
  - `Papers.arxiv_2401_03147.rescaled_linear_mode_relation` and `Papers.arxiv_2401_03147.correct_1D_zero_abs_linear_mode_solves_ode` verify that $x\mathbf{e} - (\varepsilon/\sigma_T)\boldsymbol{\mu} = (\varepsilon/\sigma_T)\bigl((\sigma_T/\varepsilon)x\mathbf{e} - \boldsymbol{\mu}\bigr)$ still satisfies `Cell1D.SolvesODE` when $\sigma_a = 0$, while differing pointwise from `Mode1D.linearMode.eval` at $x = 0$ whenever $\varepsilon \neq \sigma_T$.
- **Repaired formalization**: `Mode1D.eval` (`CellBasis1D.lean`) uses `(if lam < 0 then C.xL else C.xR)` in agreement with `\eqref{defpsik}` and uniform boundedness `Mode1D.expMode_abs_le_one_on_cell`, and `Mode1D.linearMode` uses `(C.sigmaT / C.eps) * x - Q.mu m` in agreement with `main.tex:344`.

### 3. Section 3.2: Remark 3.4 Storage Term `\frac KM^2` and Case II Summary Index Slips

- **Source location**: `main.tex:891` (Remark 3.4) and `main.tex:857–881` (`arXiv:2401.03147v1`).
- **Printed statement**:
  1. Remark 3.4 (`main.tex:891`) states the Case II offline storage requirement as $\frac{3}{2}(I - I_C)M^2 + \frac{K}{M^2}$ (`\frac KM^2`). However, the Case II offline inventory at `main.tex:853` stores $2K$ boundary/interface transfer matrices $W^l, W^r$ of shape $(M/2) \times M$, which contain $2K \cdot \frac{M}{2}M = K M^2$ entries, yielding total storage $\frac{3}{2}(I - I_C)M^2 + K M^2$.
  2. In the Case II online summary (`main.tex:857–881`), `main.tex:857` prints $W_{i_K+1}^r A_{i_K}(x_{i_K})$ for $W_{i_{2K}+1}^r A_{i_{2K}}(x_{i_{2K}})$; `main.tex:860` prints $i_{2k-1}/i_{2k-2}$ indices instead of the complement-interval indices $i_{2k}, i_{2k+1}$ matching `main.tex:792–797`; `main.tex:877, 881` omit the $l$/$r$ superscripts on $\hat{H}_{k,i-1}, \hat{H}_{k,i+1}$; and `main.tex:880–881` print $k = I$ and $k < I$ in place of $k = K$ and $k < K$.
- **Counterexamples (`Example1D.lean`)**:
  - `Papers.arxiv_2401_03147.caseII_offline_storage_1d` verifies the exact entry count $(I - I_C)M^2 + 2(I - I_C)(M/2)^2 + 2K(M/2)M = \frac{3}{2}(I - I_C)M^2 + K M^2$.
  - `Papers.arxiv_2401_03147.errata_caseII_storage_inv_M_sq_false` proves $K / M^2 < K M^2$ for all $1 \le K, 2 \le M$, and evaluates $(I, I_C, K, M) = (4, 2, 1, 2)$ to show that the printed formula equals $49/4$, which is non-integral and strictly smaller than the actual $16$ stored matrix entries.
- **Repaired formalization**: `CaseIIDecomp1D`, `omegaCMatrix`, `omegaCRhs` (`Solver1DCaseII.lean`, `Solver1DCaseIIMatrix.lean`), and `caseII_offline_storage_1d` (`Example1D.lean`) use corrected interval indexing and the $K M^2$ transfer-matrix entry count.

### 4. Section 4.1–4.2: Swapped Block Order in `\eqref{bs}` and Adjacent 2D Layer Notation Slips

- **Source location**: `main.tex:1367–1377`, plus `main.tex:1196, 1255, 1277, 1337, 1342, 1364, 1369, 1386` (`arXiv:2401.03147v1`).
- **Printed statement**:
  1. Equation `\eqref{ass2d}` (`main.tex:1256–1266`) assembles each local layer matrix and right-hand side in block order $M_s = (B_s;\ D_s;\ M_s^-;\ M_s^+)$ and $\mathbf{b}_s = (\mathbf{b}_s^B;\ \mathbf{0}_{l_s^D};\ \mathbf{b}_s^-;\ \mathbf{b}_s^+)$. In `\eqref{bs}` (`main.tex:1367–1377`), the third and fourth blocks on the right-hand side are swapped, placing $\sum_{s'=s+1}^S F_{s,s'}^+ \mathbf{b}_{s'}^B$ ($\mathbf{b}_s^+$) in block 3 (above) and $\sum_{s'=2}^{s-1} F_{s,s'}^- \mathbf{b}_{s'}^B + H_s \boldsymbol{\beta}_1$ ($\mathbf{b}_s^-$) in block 4 (below).
  2. Companion typographic slips in Section 4.1–4.2: `main.tex:1196` prints $M_{s-1}^-$ and $\mathbf{b}_{s-1}^-$ where `\eqref{RL2dr_annular}` produces $M_{s-1}^+$ and $\mathbf{b}_{s-1}^+$; `main.tex:1255` writes $l_0^{A,+}$ for $l_s^{A,+}$; `main.tex:1277` repeats $X_s^\pm$ where the second block is $Y_s^\pm$ (and omits $l_s^{A,\mp}$, $l_s^{A,\pm}$); `main.tex:1337` omits `$s=$` before `3,4,\cdots,S`; `main.tex:1342` prints $\mathbf{b}_s^+$ in $\mathbf{b}_1$ for $\mathbf{b}_1^+$; `main.tex:1364` prints $F_{s,s'}^+$ on the $F_{s,s'}^-$ definition; `main.tex:1369` prints $\mathbf{0}_{l_1^D}$ in $\mathbf{b}_s$ for $\mathbf{0}_{l_s^D}$; and `main.tex:1386` cites `\eqref{RL2dl}` instead of `\eqref{RL2dr}` for $M_s^+$.
- **Counterexamples (`Solver2DCaseII.lean`)**:
  - `Papers.arxiv_2401_03147.figure3bDecomp_lAMinus_ne_lAPlus` proves on the $6 \times 6$ decomposition of Figure 3(b) (`\label{mesh2}`, `main.tex:1132`) that `lAMinus / 2 ≠ lAPlus / 2` ($8 \neq 12$), so the swapped right-hand side is not dimensionally conformable with `M_1` in general.
  - Even on a symmetric $3 \times 3$ absorbing $S_1$ mesh (`errataBsMesh`, `errataBsDecomp`) where the two blocks have equal row count (`errataBsDecomp_half_eq`), `Papers.arxiv_2401_03147.errata_2D_caseII_swapped_bs_false` proves that `printedSwappedExtRhs` differs from `CaseIICache2D.onlineExtRhs`, fails to satisfy $M_1 \boldsymbol{\beta}_1 = \mathbf{b}_1$ for the exact unique global solution `errataBsExactCoeff`, and admits no vector $\beta$ whose block-1 equation holds under the swapped right-hand side while satisfying `errataBsMesh.IsGlobalSolution`.
- **Repaired formalization**: `LayerDecomp2D.assembleLocalVec`, `BackwardSweep2D.matFPlus`, `CaseIIForwardSweep2D.matFMinus`, `CaseIIForwardSweep2D.matH`, and `CaseIICache2D.onlineExtRhs` (`LayerSweeps2D.lean`, `Solver2DCaseII.lean`) place the forward (`F_{s,s'}^-`, `H_s`) block in row block 3 ($\mathbf{b}_s^-$) and the backward (`F_{s,s'}^+`) block in row block 4 ($\mathbf{b}_s^+$).

### 5. Appendix A.1 & A.2: Unnormalized Weight Formulas and Symmetry/Quadrant Index Slips

- **Source location**: `main.tex:1811, 1814` (Appendix A.1) and `main.tex:1820–1821, 1829–1831` (Appendix A.2, `arXiv:2401.03147v1`).
- **Printed statement**:
  1. Appendix A.1 (`main.tex:1811`) prints the Gauss–Legendre weights as $\omega_m = \frac{2}{(1 - \mu_m^2)[P_{2M}'(\mu_m)]^2}$ (the standard $[-1,1]$ weights summing to $2$), omitting the factor $\frac{1}{2}$ needed to satisfy `\eqref{cons1}` ($\sum \omega_k = 1$) and `\eqref{cons2}` ($\sum \omega_k \mu_k^2 = 1/3$). `main.tex:1814` also prints $\mu_m = \mu_{-m}$ instead of $\mu_m = -\mu_{-m}$.
  2. Appendix A.2 (`main.tex:1821`) prints $\boldsymbol{\omega}_n = \frac{1}{n(1 - \zeta_n^2)[P_{2N}'(\mu_i)]^2}$, omitting the factor $\frac{1}{2}$ needed for $\sum \boldsymbol{\omega}_k = 1$ and $\sum \boldsymbol{\omega}_k(c_k^2 + s_k^2) = 2/3$ (`main.tex:1837`), and writing $P_{2N}'(\mu_i)$ instead of $P_{2N}'(\zeta_n)$. Additionally, `main.tex:1820` writes $m$ for $n$ in the range of $\theta_{n,i}$, and `main.tex:1829–1831` print $m + 4M$ instead of $m + 3M$ for the fourth quadrant.
- **Counterexamples (`Quadrature1D.lean`, `Quadrature2D.lean`)**:
  - `Papers.arxiv_2401_03147.errata_unnormalized_gl1D_sum_weights_ne_one` and `Papers.arxiv_2401_03147.errata_unnormalized_gl1D_second_moment_ne` prove at $M = 1$ ($P_2(x) = \frac{1}{2}(3x^2 - 1)$, roots $\mu = \pm 1/\sqrt{3}$) that the printed formula gives weights summing to $2 \neq 1$ and second moment $2/3 \neq 1/3$.
  - `Papers.arxiv_2401_03147.errata_unnormalized_sn2D_sum_weights_ne_one` and `Papers.arxiv_2401_03147.errata_unnormalized_sn2D_second_moment_ne` prove at $N = 1$ that the printed formula gives weights summing to $2 \neq 1$ and isotropic second moment $\sum \boldsymbol{\omega}_k(c_k^2 + s_k^2) = 4/3 \neq 2/3$.
- **Repaired formalization**: `gaussLegendre1D` (`Quadrature1D.lean`) and `sn2D` / `snBalanced2D` (`Quadrature2D.lean`, `DiffusionLimit.lean`) include the $1/2$ weight normalization, antisymmetry $\mu_{-m} = -\mu_m$, and four-quadrant offset $m + 3M$, proving `\eqref{cons1}`, `\eqref{cons2}`, and all Appendix A.2 moment identities.

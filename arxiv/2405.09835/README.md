# `arXiv:2405.09835` — High-Order Eulerian–Lagrangian Runge–Kutta Finite Volume Methods

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Jiajie Chen, Joseph Nakao, Jing-Mei Qiu, and Yang Yang,
> *A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for scalar
> nonlinear conservation laws* (`arXiv:2405.09835`).

## Formalization Notes

Jiajie Chen, Joseph Nakao, Jing-Mei Qiu, and Yang Yang, *A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for scalar nonlinear conservation laws* (`arXiv:2405.09835`).

Each entry below follows the Formalization notes: (1) exact the source archive location, (2) mathematical counterexample, (3) compiling Lean 4 disproof satisfying all remaining original hypotheses, and (4) sharp amended theorem(s).

---

### Note 1 — Predecessor Classification in Influence-Region Case 1

1. **Source location**: `sec_ELRKFV_forward.tex`, Definition 3.2(1) (line 80):
   > *"If $I_j$ is a troubled cell of type IV, then $I_{j-1}$ is a troubled cell of type V."*
2. **Counterexample**: Let $b = -2$, $a = 2$, and $\lambda = \frac{4}{a - b} = 1$ (so $\frac{2}{\lambda} = 2$). Define the bounded cell-average profile $b \le \bar{u}_i^n \le a$ by
   $$(\bar{u}_0^n, \bar{u}_1^n, \bar{u}_2^n, \bar{u}_3^n, \bar{u}_4^n) = \left(2, -\frac{1}{2}, \frac{1}{2}, -2, 2\right), \qquad \bar{u}_i^n = 0 \text{ otherwise.}$$
   Left-to-right effective troubled-cell selection on $\{1, 2, 3, 4\}$ selects cell $1$ (since $\bar{u}_0^n - \bar{u}_1^n = \frac{5}{2} > 2$), skips cell $2$, and selects cell $3$ as an effective troubled cell of **Type IV** ($\bar{u}_2^n - \bar{u}_3^n = \frac{5}{2} > 2$, $\bar{u}_2^n - \bar{u}_4^n = -\frac{3}{2} \le 2$, and $\bar{u}_2^n < \bar{u}_4^n$). However, predecessor cell $2$ satisfies $\bar{u}_1^n - \bar{u}_3^n = \frac{3}{2} \le 2$, $\bar{u}_2^n - \bar{u}_3^n = \frac{5}{2} > 2$, and $\bar{u}_2^n \ge \bar{u}_1^n \ge \bar{u}_3^n$ ($\frac{1}{2} \ge -\frac{1}{2} \ge -2$), so $I_2$ is a troubled cell of **Type III**, not Type V. Similarly, on $[-3, 3]$ with $\lambda = 1$, $(3, \frac{1}{2}, \frac{1}{2}, -2, 2)$ yields an effective Type IV cell $3$ whose predecessor cell $2$ is of **Type I** ($\bar{u}_1^n - \bar{u}_3^n = \frac{5}{2} > 2$).
3. **Compiling Lean disproofs** (`Papers/arxiv_2405_09835/TroubledCells.lean`):
   - `Papers.arxiv_2405_09835.exists_effectiveTroubled_typeIV_pred_not_typeV`
   - `Papers.arxiv_2405_09835.exists_effectiveTroubled_typeIV_pred_typeI`
4. **Sharp amended theorems** (`Papers/arxiv_2405_09835/TroubledCells.lean`):
   - `Papers.arxiv_2405_09835.isTroubledTypeIVWith_pred_trichotomy` and `Papers.arxiv_2405_09835.isTroubledTypeIV_pred_trichotomy`: whenever $I_j$ is of Type IV, $I_{j-1}$ is troubled and belongs to Type I, Type III, or Type V.
   - `Papers.arxiv_2405_09835.isTroubledTypeIVWith_pred_typeV_iff` and `Papers.arxiv_2405_09835.isTroubledTypeIV_pred_typeV_iff`: for $\lambda > 0$ and $I_j$ of Type IV, $I_{j-1}$ is of Type V if and only if $\bar{u}_{j-2}^n < \bar{u}_j^n$.

---

### Note 2 — Two-Dimensional Cell-Average Denominator Typo

1. **Source location**: `sec_ELRKFV_forward.tex`, Section 3.3, Eq. (3.14) (line 369):
   $$\tilde{\bar{u}}_{i,j}(t) \coloneqq \frac{1}{\Delta x_i \Delta y_i}\iint_{I_{i,j}} u(x,y,t)\,dx\,dy.$$
2. **Counterexample**: The area denominator of $I_{i,j} = I_i \times I_j$ prints $\Delta x_i \Delta y_i$ instead of $\Delta x_i \Delta y_j$. On any strictly increasing 2D mesh over $[0, 2\pi]^2$ with $\Delta y_j \neq \Delta y_i$ — for instance $x_k = k\pi$ and $(y_0, y_1, y_2) = (0, \pi/2, 2\pi)$ at $(i, j) = (0, 1)$, where $\Delta y_0 = \pi/2 \neq 3\pi/2 = \Delta y_1$ — the literal formula evaluates on the constant function $u \equiv 1$ to $\Delta y_1 / \Delta y_0 = 3 \neq 1$, violating both constant reproduction and the iterated-average identity (line 397).
3. **Compiling Lean disproofs** (`Papers/arxiv_2405_09835/StrangSplitting2D.lean`):
   - `Papers.arxiv_2405_09835.paperLiteralCellAvg2D_const_ne_one_of_ne`
   - `Papers.arxiv_2405_09835.paperLiteralCellAvg2D_const_ne_one`
4. **Sharp amended theorems** (`Papers/arxiv_2405_09835/StrangSplitting2D.lean`):
   - `Papers.arxiv_2405_09835.cellAvg2D`, `Papers.arxiv_2405_09835.cellAvg2D_const`, `Papers.arxiv_2405_09835.cellAvg2D_eq_nonuniformCellAvg_intervalAvgX`, `Papers.arxiv_2405_09835.cellAvg2D_eq_nonuniformCellAvg_intervalAvgY`, and `Papers.arxiv_2405_09835.paperLiteralCellAvg2D_eq_cellAvg2D_of_uniform`.

---

### Note 3 — Modified Burgers Flux Along Exact Characteristics

1. **Source location**: `sec_numerics.tex`, Example 4.2, Eq. (4.4) (line 82):
   > *"Hence, $F_{j_{\text{new}}+\frac{1}{2}}(t)=0$ and we do not expect to see any temporal error."*
2. **Counterexample**: For Burgers' flux $f(u) = \frac{1}{2}u^2$ along an exact forward characteristic $\tilde{x}(t) = x_0 + u_0(t - t^n)$ with $u(\tilde{x}(t), t) = u_0$ and characteristic speed $\nu = u_0$, the modified flux is
   $$F(t) = f(u_0) - \nu u_0 = \frac{1}{2}u_0^2 - u_0^2 = -\frac{1}{2}u_0^2.$$
   For the benchmark initial condition $u_0(x) = \sin(x)$ at $x_0 = \pi/2$ ($u_0 = 1$), $F(t) = -\frac{1}{2} \neq 0$. What vanishes identically is the *time derivative* $\frac{\mathrm{d}}{\mathrm{d}t} F(t) = 0$, which explains why consistent Runge–Kutta time discretizations incur zero temporal truncation error along exact characteristics.
3. **Compiling Lean disproof** (`Papers/arxiv_2405_09835/SpaceTimeCharacteristic.lean`):
   - `Papers.arxiv_2405_09835.not_burgers_modifiedFlux_along_exactChar_eq_zero`
4. **Sharp amended theorems** (`Papers/arxiv_2405_09835/SpaceTimeCharacteristic.lean`):
   - `Papers.arxiv_2405_09835.burgers_modifiedFlux_along_exactChar_eq`
   - `Papers.arxiv_2405_09835.hasDerivAt_burgers_modifiedFlux_along_exactChar_zero`

---

### Note 4 — Nonuniform WENO-AO3 and ENO3 Appendix Formulas

1. **Source location**: `sec_appendix.tex` (Appendix), lines 21 ($a_c$), 53 ($a_l$), 64 ($a_r$), 73–74 ($\beta_c$), 88–90 & 101 ($w_c, w_l, w_r$), 121 (ENO3 left $a$), and 152 (ENO3 right $a$).
2. **Counterexamples**:
   - **Scaling convention & exponent/index typos**: The symbolic derivation of the rational polynomial-coefficient and smoothness-indicator formulas substituted the $s$-scaled cell integrals $\hat{u}_i = (\Delta x_i / \Delta x_j)\bar{u}_i$ while printing $\bar{u}_i$, and introduced five transcription typos:
     1. Line 21 ($a_c$ in WENO-AO3): prints $\Delta x_{j+1}^3$ instead of $\Delta x_j^3$ on the $\bar{u}_{j+1}$ term; on positive nonuniform widths $(3, 5, 7)$, `paperLiteralWenoAc` fails to vanish on both constant cell averages $(1, 1, 1)$ ($= 49/60 \neq 0$) and constant $s$-scaled integrals $(3/5, 1, 7/5)$ ($= 109/150 \neq 0$).
     2. Line 53 ($a_l$ in WENO-AO3): on positive nonuniform widths $(3, 5)$ and constant cell averages $(1, 1)$, `paperLiteralWenoAl` equals $-5/6 \neq 0$.
     3. Line 64 ($a_r$ in WENO-AO3): uses shifted stencil data $(\bar{u}_{j-1}, \bar{u}_j)$ instead of $(\bar{u}_j, \bar{u}_{j+1})$, failing even on uniform widths $(1, 1, 1)$ with right-constant data $(1, 0, 0)$.
     4. Lines 73–74 ($\beta_c$ in WENO-AO3): prints $\Delta x_{j+1}^2$ instead of $\Delta x_j^2$ in two places; on $(3, 5, 7)$, `paperLiteralWenoBetaC` is strictly positive on constant states under both conventions ($21575/7938 > 0$ and $49/625 > 0$).
     5. Line 121 (ENO3 left $a$) and line 152 (ENO3 right $a$): line 121 prints $(\Delta x_{j-2} + 2\Delta x_{j-1} + \Delta x_{j-1})$ instead of $(\Delta x_{j-2} + 2\Delta x_{j-1} + \Delta x_j)$ (giving $5/4 \neq 0$ and $3/8 \neq 0$ on $(2, 3, 5)$ for constant states), and line 152 omits subscript $j$ on $\bar{u}_j$.
   - **Omitted nonlinear weight normalization** (lines 88–90 & 101): $w_c, w_l, w_r$ are plugged directly into $P(s)$ without dividing by $w_c + w_l + w_r$; whenever $\varepsilon > 0$, $\beta_k \ge 0$, and $\tau \neq 0$, $w_c + w_l + w_r > 1$, breaking partition of unity, constant reproduction, and center cell-average conservation.
3. **Compiling Lean disproofs** (`Papers/arxiv_2405_09835/NonuniformReconstruction.lean`):
   - `Papers.arxiv_2405_09835.paperLiteralWenoAc_const_ne_zero`
   - `Papers.arxiv_2405_09835.paperLiteralWenoAl_const_ne_zero`
   - `Papers.arxiv_2405_09835.paperLiteralWenoAr_counterexamples`
   - `Papers.arxiv_2405_09835.paperLiteralWenoBetaC_const_pos`
   - `Papers.arxiv_2405_09835.paperLiteralWenoUnnormSum_gt_one`
   - `Papers.arxiv_2405_09835.paperLiteralEnoLeftA_const_ne_zero`
4. **Sharp amended theorems** (`Papers/arxiv_2405_09835/NonuniformReconstruction.lean`):
   - `Papers.arxiv_2405_09835.wenoAO3Stencils_eq_repairedScaled`, `Papers.arxiv_2405_09835.wenoAO3CenterPoly_reproduces_deg_le_two`, `Papers.arxiv_2405_09835.wenoAO3LeftPoly_reproduces_deg_le_one`, `Papers.arxiv_2405_09835.wenoAO3RightPoly_reproduces_deg_le_one`
   - `Papers.arxiv_2405_09835.wenoAO3Betas_eq_repairedScaled`, `Papers.arxiv_2405_09835.wenoAO3BetaC_eq_jiangShuSmoothness1D`, `Papers.arxiv_2405_09835.wenoAO3BetaL_eq_jiangShuSmoothness1D`, `Papers.arxiv_2405_09835.wenoAO3BetaR_eq_jiangShuSmoothness1D`
   - `Papers.arxiv_2405_09835.sum_wenoAO3Weight_eq_one`, `Papers.arxiv_2405_09835.wenoAO3ReconPoly_cellAvg_center`, `Papers.arxiv_2405_09835.wenoAO3ReconPoly_const`
   - `Papers.arxiv_2405_09835.eno3Stencils_eq_repairedScaled`, `Papers.arxiv_2405_09835.eno3ReconPoly_cellAvg_center`, `Papers.arxiv_2405_09835.eno3ReconPoly_reproduces_deg_le_two`

---

### Note 5 — Case-2-over-Case-3 Precedence in Influence Regions

In `sec_ELRKFV_forward.tex`, Definition 3.2(2)–(3), the conditions for Case 2 (`IsInfluenceCase2`) and Case 3 (`IsInfluenceCase3`) can hold simultaneously for a non-Type-IV effective troubled cell `j`. In `Papers/arxiv_2405_09835/TroubledCells.lean`, `Papers.arxiv_2405_09835.influenceLeftWith` and `Papers.arxiv_2405_09835.influenceRightWith` resolve this overlap deterministically by giving Case 2 precedence over Case 3 (yielding `[j - 2, j + 3]` whenever `IsInfluenceCase2` holds, rather than `[j - 3, j + 2]`). All downstream influence-region bounds, partition invariants, discrete mass conservation, and post-merging characteristic non-intersection theorems hold for this convention.

## Source & Attribution

- **Title**: *A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for scalar nonlinear conservation laws*
- **Author(s)**: Jiajie Chen, Joseph Nakao, Jing-Mei Qiu, Yang Yang
- **Copyright**: Copyright © 2024 Jiajie Chen, Joseph Nakao, Jing-Mei Qiu, Yang Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.09835 (`arXiv:2405.09835v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv-2405.09835/SpaceTimeCharacteristic.lean` | 1D classical/weak conservation laws, nonuniform cell averages, Rankine–Hugoniot speeds, Burgers' flux, modified Lax–Friedrichs flux, Leibniz space-time moving-cell conservation (backward & forward linear characteristics), characteristic intersection criteria, variable-coefficient exact PDE solution, exact-characteristic modified-flux constancy repair, and 1D Riemann shock/rarefaction benchmarks. |
| `Papers/arxiv-2405.09835/NonuniformReconstruction.lean` | Local cell coordinates, polynomial histopolation uniqueness, third-order nonuniform WENO-AO3 stencil polynomials, 1D Jiang–Shu $L^2$ smoothness indicators, normalized WENO-AO3 nonlinear weights bridged to Layer 3 `cwenoRecon`, third-order nonuniform ENO3 divided-difference reconstruction with quadratic reproduction and shock-avoidance witnesses, and compiling counterexamples to Appendix formula typos. |
| `Papers/arxiv-2405.09835/TroubledCells.lean` | Five-way first-order (`2 / λ`) and higher-order (`1 / λ`) Burgers troubled-cell classification, pairwise mutual exclusivity and unique `Fin 5` classification, left-to-right effective troubled-cell selection, four-case influence regions, and Case 1 predecessor disproofs + sharp trichotomy/iff repair. |
| `Papers/arxiv-2405.09835/MergingStability.lean` | Conservative cell-block merging, local vs global oscillation bounds, 2x 1D Eulerian–Lagrangian CFL gain over `cflTimeStep`, unconditional post-merging forward-characteristic non-intersection across `[t^n, t^n + Δt]` with time-step and stencil-radius (`m = 1` vs `m = 2`) sharpness witnesses, and `partitionByMergedInterfaces` with exact discrete mass conservation. |
| `Papers/arxiv-2405.09835/StrangSplitting2D.lean` | 2D classical/weak conservation laws, 2D cell & directional interval averages (with 2D area-denominator formalization note disproof & repair), Gauss–Legendre transverse quadrature coupling with exact recovery of WENO-AO3 and ENO3 reconstructions, 2D Strang-splitting sweeps, 4x/8x 2D CFL gain bounds, and all six 2D Burgers smooth & 4-quadrant Riemann benchmarks. |
| `Papers/arxiv-2405.09835/ForwardELRKFV.lean` | Backward characteristic non-intersection & smooth sinusoidal Burgers breaking times (`t_B = 1` and `t_B = 1/2`), optimal SSP-RK2 & SSP-RK3 Shu–Osher strong stability and equivalence with moving-cell Butcher integral updates, and guarded first- & high-order $L^2$ mesh projections with two-branch reductions, $L^2$-orthogonality, mass conservation, `[b, a]` maximum principle, and ENO3 quadratic reproduction. |
| `Papers/arxiv-2405.09835/PeriodicForwardELRKFV.lean` | End-to-end 1D periodic forward EL-RK-FV step operators (`RK1`, `SSP-RK2` + WENO-AO3/ENO3, `SSP-RK3` + WENO-AO3/ENO3), intended-domain post-merging exactness (`periodicPostMergingBlocks_eq_raw`), unconditional 1D & 2D Strang-splitting periodic mass conservation and constant-state preservation, and a 12-cell periodic Burgers shock–rarefaction joint non-vacuity witness. |
| `Papers/arxiv-2405.09835.lean` | Paper umbrella re-exporting all seven modules above. |

## Layer 3 (`PaperLib`) Reuse

Reuses existing Layer 3 infrastructure without duplication:
- `PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz`
- `PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs`
- `PaperLib.NumericalAnalysis.FiniteVolume.WeakConservation`
- `PaperLib.NumericalAnalysis.FiniteVolume.WENO`
- `PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto`
- `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`
- `PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun`
- `PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting`

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2405_09835'
```

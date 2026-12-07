# Formalization of *On the convection boundedness of numerical schemes across discontinuities*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` of version `arXiv:2411.06152v1` (*"On the convection boundedness of numerical schemes across discontinuities"* by Xi Deng, Zhen-hua Jiang, Omar K. Matar, and Chao Yan).

---

### 1. Section 3.2: Convection Boundedness Claims for TENO5 with Cut-Off $C_T = 10^{-5}$

#### Compiled Source Location
`main.tex` (`arXiv:2411.06152v1`), Section 3.2, lines 275–286:
- On lines 275–276, sampling the normalised variable diagram (NVD) of TENO5 at 100 uniform points $\bar{\phi}_i \in (0, 1)$ (with $\bar{\phi}_{i-2} = \bar{\phi}_{i-1} = 0$ and $\bar{\phi}_{i+1} = \bar{\phi}_{i+2} = 1$), the text reports that $C_T = 10^{-7}$ violates $\tilde{\phi}_{i+1/2} \le 1$, contrasting it with $C_T = 10^{-5}$.
- On line 285, the text states: *"It can be observed that TENO using $C_T=10^{-5}$ is convection bounded at CFL=0.5, while TENO using $C_T=10^{-7}$ produces over- and under-shoots at CFL=0.4."*

#### Note
Under the paper's own standing definitions (Definitions 1–3, Eqs. (2.4) and (3.6) with default parameters $C = 1, q = 6$, and Assumption 1), TENO5 with $C_T = 10^{-5}$ violates both necessary conditions of Proposition 1 ($\tilde{\phi}_{i+1/2} \le \frac{1}{c}\tilde{\phi}_i$ at $\mathrm{CFL} = 0.5$, and $\tilde{\phi}_{i+1/2} \le 1$) on concrete isolated discontinuity profiles, both in the scale-independent ($\varepsilon = 0$) NVD limit and in discrete forward Euler finite-volume steps with positive regularization $\varepsilon = 10^{-6}$:

1. **Violation of $\mathrm{CFL} = 0.5$ boundedness at $\tilde{\phi}_i = 1/5$**:
   When active stencil flags are $\delta = (1, 1, 0)$, the TENO5 NVD branch is $\tilde{\phi}_{i+1/2} = \frac{41\tilde{\phi}_i + 12}{42}$. At $\tilde{\phi}_i = 1/5$ and $C_T = 10^{-5}$, we have $\chi_0(1/5) \ge 10^{-5}$, $\chi_1(1/5) \ge 10^{-5}$, and $\chi_2(1/5) < 10^{-5}$, so $\delta = (1, 1, 0)$ and
   $$\tilde{\phi}_{i+1/2} = \frac{41(1/5) + 12}{42} = \frac{101}{210} > \frac{2}{5} = \frac{1}{1/2}\cdot\frac{1}{5}.$$
   With $\varepsilon = 10^{-6}$ on the isolated discontinuity profile $\bar{\phi}_k = 0$ ($k \le -1$), $\bar{\phi}_0 = 1/5$, $\bar{\phi}_k = 1$ ($k \ge 1$) at Courant number $c = 1/2$, a single forward Euler step produces a strict undershoot $\bar{\phi}_0^{n+1} = -\frac{17}{420} < 0$.

2. **Violation of $\tilde{\phi}_{i+1/2} \le 1$ at $\tilde{\phi}_i = 39/50$**:
   When all three stencils are active ($\delta = (1, 1, 1)$), TENO5 reduces to the fifth-order linear scheme $\tilde{\phi}_{i+1/2} = \frac{47\tilde{\phi}_i + 24}{60}$, which exceeds $1$ whenever $\tilde{\phi}_i > \frac{36}{47}$. At $\tilde{\phi}_i = 39/50 > \frac{36}{47}$ and $C_T = 10^{-5}$, $\chi_0(39/50) \ge 10^{-5}$, so $\delta = (1, 1, 1)$ remains active and
   $$\tilde{\phi}_{i+1/2} = \frac{47(39/50) + 24}{60} = \frac{1011}{1000} > 1.$$
   With $\varepsilon = 10^{-6}$ on the isolated discontinuity profile with $\bar{\phi}_0 = 39/50$, a single forward Euler step produces a strict overshoot $\bar{\phi}_1^{n+1} = 1 + \frac{11}{1000}c > 1$ for every Courant number $c \in (0, 1)$.

#### Formal Counterexamples and Amended Statement
In [`TENO.lean`](Papers/arxiv_2411_06152/TENO.lean):
- **Counterexamples**:
  - `Papers.arxiv_2411_06152.teno5_ct5_cfl05_nvd` and `Papers.arxiv_2411_06152.teno5_ct5_violates_cfl05` establish $\delta = (1, 1, 0)$, $\mathrm{teno5NVD}(10^{-5}, 1/5) = 101/210 > 2/5$, and $\bar{\phi}_0^{n+1} = -17/420 < 0$ at $c = 1/2$ and $\varepsilon = 10^{-6}$.
  - `Papers.arxiv_2411_06152.teno5_ct5_top_nvd` and `Papers.arxiv_2411_06152.teno5_ct5_violates_top` establish $\delta = (1, 1, 1)$, $\mathrm{teno5NVD}(10^{-5}, 39/50) = 1011/1000 > 1$, and $\bar{\phi}_1^{n+1} = 1 + (11/1000)c > 1$ for every $c \in (0, 1)$ at $\varepsilon = 10^{-6}$.
- **Formalized statement**:
  - `Papers.arxiv_2411_06152.teno5NVD_le_one_of_le_cutoff`, `Papers.arxiv_2411_06152.teno5NVD_ct4_le_one`, and `Papers.arxiv_2411_06152.teno5Recon_normalisedInterfaceVal_le_one` prove that for every cut-off parameter $10^{-4} \le C_T \le 1/3$ (strictly above the exact transition threshold $\chi_0(36/47) \approx 3.17 \times 10^{-5}$), TENO5 satisfies $\tilde{\phi}_{i+1/2} \le 1$ across the entire interval $\tilde{\phi}_i \in (0, 1)$.

---

### 2. Section 2: Implicit Flux-Consistency Guard and Proof Index Slips in Proposition 1

#### Compiled Source Location
`main.tex` (`arXiv:2411.06152v1`), Section 2, Proposition 1 and proof, lines 183–198.

#### Statement & Proof Notes
1. **Implicit far-field plateau flux-consistency condition**: In the proof of Proposition 1 (`main.tex`, lines 188–196), $\bar{\phi}_{j}^{n+1} = \bar{\phi}_{j}^{n}$ on the left and right plateaus only implies that consecutive fluxes agree ($\phi_{j+1/2}^n = \phi_{j-1/2}^n$), not that the fluxes equal the plateau cell averages $\bar{\phi}_{i-1}^n$ and $\bar{\phi}_{i+1}^n$ (adding any nonzero constant offset to all interface fluxes leaves conservative differences and `SatisfiesConvectionBoundedness` invariant while shifting $\tilde{\phi}_{i+1/2}$). Accordingly, `convectionBoundedness_necessary` in [`Criterion.lean`](Papers/arxiv_2411_06152/Criterion.lean) makes explicit the far-field plateau flux-consistency hypotheses `hexL : ∃ k ≤ i - 1, φHalf k = φ (i - 1)` and `hexR : ∃ k ≥ i + 1, φHalf k = φ (i + 1)`, which are automatically discharged for every finite-stencil, constant-consistent reconstruction scheme in `convectionBoundedness_necessary_of_finiteStencil`.
2. **Typographical index slips in the proof display (lines 191 and 193)**: Two minor index slips appear in the intermediate proof display while the proposition statement is unaffected:
   - **Line 191**: The numerator on the right-hand side of the third inequality is printed as $\bar{\phi}_{i+1}^n - \bar{\phi}_{i-1}^n$ rather than $\bar{\phi}_i^n - \bar{\phi}_{i-1}^n$. Rearranging the preceding inequality $\bar{\phi}_{i-1}^n \le c\bar{\phi}_{i-1}^n - c\phi_{i+1/2}^n + \bar{\phi}_i^n$ and dividing by $\bar{\phi}_{i+1}^n - \bar{\phi}_{i-1}^n > 0$ gives
     $$c\,\frac{\phi_{i+1/2}^n - \bar{\phi}_{i-1}^n}{\bar{\phi}_{i+1}^n - \bar{\phi}_{i-1}^n} \le \frac{\bar{\phi}_i^n - \bar{\phi}_{i-1}^n}{\bar{\phi}_{i+1}^n - \bar{\phi}_{i-1}^n},$$
     which yields the stated conclusion $\tilde{\phi}_{i+1/2}^n \le \frac{1}{c}\tilde{\phi}_i^n$.
   - **Line 193**: From $\bar{\phi}_{i+2}^{n+1} = \bar{\phi}_{i+3}^{n+1} = \bar{\phi}_{i+1}^n$ and Eq. (2.4), the plateau interface identity is $\phi_{i+5/2}^n = \phi_{i+3/2}^n = \bar{\phi}_{i+1}^n$ (printed as $\phi_{i+3/2}^n = \phi_{i+1/2}^n = \bar{\phi}_{i+1}^n$); line 195 immediately applies $\phi_{i+3/2}^n = \bar{\phi}_{i+1}^n$ while leaving $\phi_{i+1/2}^n$ arbitrary to obtain $\tilde{\phi}_{i+1/2}^n \le 1$.

## Source & Attribution

- **Title**: *On the convection boundedness of numerical schemes across discontinuities*
- **Author(s)**: Xi Deng, Zhen-hua Jiang, Omar K. Matar, Chao Yan
- **Copyright**: Copyright © 2024 Xi Deng, Zhen-hua Jiang, Omar K. Matar, Chao Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06152 (`arXiv:2411.06152v1`, formalized from `arXiv:2411.06152v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization is verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Covered mathematical results**: All formalizable definitions, propositions, normalised variable diagram (NVD) evaluations, counterexamples, and improved-scheme theorems across Sections 1–4 of `main.tex` (`arXiv:2411.06152v1`).
- **Modeling scope**: Following Section 2 of the preprint—which notes that first-order explicit Euler time stepping is the building block of high-order Runge–Kutta schemes—discrete time advancement is formalized via the conservative explicit Euler finite-volume step (`advectionStep` / `advectionSchemeStep`) and its iteration (`advectionIter`). Because the staged arXiv source contains `main.tex`, `main.bbl`, `reference.bib`, and `elsarticle-num-names.bst` without raw figure data files, the graphical NVD curves and 1D/2D benchmark figures in the paper are formalized via exact analytical/rational NVD characterizations, single-step cell-average profiles across isolated discontinuities (`squareWaveInitial`), 2D cell-averaged Zalesak slotted-disk profiles (`cellAverage2D`, `zalesakSlottedDisk`), and single-step 2D dimensionally split advection models (constant-CFL `advectionStep2DSplit` and `zalesakVelocity`-coupled `advectionStep2DSplitZalesak`) rather than multi-step numerical simulations.
- **Source discrepancies & repairs**: Two statement discrepancies in Section 3.2 regarding fifth-order TENO with cut-off $C_T = 10^{-5}$ (at $\mathrm{CFL} = 0.5$ and near $\tilde{\phi}_i \to 1$) are disproved by exact rational and discrete finite-volume counterexamples in `TENO.lean` and repaired for cut-offs $10^{-4} \le C_T \le 1/3$; see `## Formalization Notes`.

---

## Module & Section Mapping

| Paper Section | Lean Module | Key Formalized Objects & Theorems |
|:--- |:--- |:--- |
| Section 1 & Section 2 (Defs. 1–3, Prop. 1) | [`Criterion.lean`](Papers/arxiv_2411_06152/Criterion.lean) | Godunov barriers (`godunov_monotone_advection_barrier`, `godunov_tvd_advection_barrier`), semi-discrete advection (`semiDiscrete_advection_eq`), conservative Euler update (`advectionStep`, `advectionSchemeStep`, `advectionIter`), `IsPerfectIsolatedDiscontinuity`, `IsDecreasingIsolatedDiscontinuity`, `isolatedDiscontinuityProfile`, `SatisfiesConvectionBoundedness`, `SatisfiesConvectionBoundedness.no_overshoot_undershoot`, `normalisedCellAvg`, `normalisedInterfaceVal`, `convectionBoundedness_necessary`, `convectionBoundedness_necessary_of_finiteStencil`, `satisfiesConvectionBoundedness_of_nvd`, `satisfiesConvectionBoundedness_iff_nvd` |
| Section 3.1 & Section 4 (1D Theory & Square Wave) | [`THINC.lean`](Papers/arxiv_2411_06152/THINC.lean) | Original THINC (`thincNVD`, `thincRecon`), exact CFL limit `thincMaxCFL` and equivalence `thinc_satisfiesConvectionBoundedness_iff`, parameter anti-monotonicity (`thincMaxCFL_strictAnti`), concrete brackets and undershoots at $\beta = 1.1, 2.0$, improved THINC (`newThincNVD`, `newThincRecon`), unconditional boundedness for $0 < c \le 2/5$ (`newThinc_satisfiesConvectionBoundedness`, `newThinc_two_maxCFL_iff`), `newThinc_vs_thinc_beta20_cfl04`, and 1D square-wave cell averages (`squareWave_leftJump_newThinc_vs_thinc`) |
| Section 4 (2D Zalesak Slotted Disk) | [`Zalesak.lean`](Papers/arxiv_2411_06152/Zalesak.lean) | Zalesak rotation field (`zalesakVelocity`, `zalesakVelocity_div_free`), slotted-disk indicator (`zalesakSlottedDisk`, `zalesakSlottedDisk_mem_Icc`), constant-CFL 2D split steps (`advectionStep2DSplit_newThinc_bounded`, `advectionStep2DSplit_thinc_undershoot`), finite-window Zalesak-velocity-coupled 2D split steps (`advectionStep2DSplitZalesak_newThinc_bounded`, `advectionStep2DSplitZalesak_newThinc_bounded_witness`, `advectionStep2DSplitZalesak_thinc_undershoot`), and 2D cell-averaged slotted-disk advection (`cellAverage2D`, `zalesakSlottedDisk_advectionStep2DSplitZalesak_thinc_vs_newThinc`) |
| Section 3.2 — WENOJS5 & WENOZ5 | [`WENODefs.lean`](Papers/arxiv_2411_06152/WENODefs.lean), [`WENO.lean`](Papers/arxiv_2411_06152/WENO.lean) | Fifth-order candidate reconstructions (`weno5StencilRecon`), 5th-order polynomial exactness (`weno5_linear_exact_poly`), Jiang–Shu smoothness indicators (`weno5Smoothness`), `wenoJS5Weights`/`wenoJS5Recon`, `wenoZ5Weights`/`wenoZ5Recon`, proved scale independence (`wenoJS5_scale_independent`, `wenoZ5_scale_independent`), NVD bounds and positive-$\varepsilon$ ($\varepsilon = 10^{-6}$) discrete CFL violations (`wenoJS5_cfl05_violates_convectionBoundedness`, `wenoZ5_cfl05_violates_convectionBoundedness`, `wenoZ5_cfl049_violates_convectionBoundedness`, `wenoJS5_violates_convectionBoundedness_of_pos_eps`, `wenoZ5_violates_convectionBoundedness_of_pos_eps`), strict NVD ordering (`wenoJS5NVD_lt_wenoZ5NVD`), strict CFL comparison (`wenoZ5_stricter_cfl_than_wenoJS5`) |
| Section 3.2 — TENO5 | [`TENODefs.lean`](Papers/arxiv_2411_06152/TENODefs.lean), [`TENO.lean`](Papers/arxiv_2411_06152/TENO.lean) | Fifth-order TENO reconstructions and weights (`teno5Recon`, `teno5NVD`), scale independence (`teno5_scale_independent`), $C_T = 10^{-7}$ overshoot across all $c \in (0, 1)$ (`teno5_ct7_discrete_overshoot_all_cfl`), global NVD and CFL comparison against $C_T = 10^{-5}$ (`teno5NVD_ct5_le_ct7`, `teno5NVD_ct5_cfl03`, `teno5_ct7_stricter_cfl_than_ct5`), $C_T = 10^{-5}$ counterexamples (`teno5_ct5_violates_cfl05`, `teno5_ct5_violates_top`), and repaired cut-off upper bound for $10^{-4} \le C_T \le 1/3$ (`teno5NVD_le_one_of_le_cutoff`, `teno5Recon_normalisedInterfaceVal_le_one`) |

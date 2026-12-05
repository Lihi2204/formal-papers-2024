# Formalization of *On the convection boundedness of numerical schemes across discontinuities*

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` of version `arXiv:2411.06152v1` (*"On the convection boundedness of numerical schemes across discontinuities"* by Xi Deng, Zhen-hua Jiang, Omar K. Matar, and Chao Yan).

---

### 1. Section 3.2: Convection Boundedness Claims for TENO5 with Cut-Off $C_T = 10^{-5}$

#### Compiled Source Location
`main.tex` (`arXiv:2411.06152v1`), Section 3.2, lines 275–286:
- On lines 275–276, sampling the normalised variable diagram (NVD) of TENO5 at 100 uniform points $\bar{\phi}_i \in (0, 1)$ (with $\bar{\phi}_{i-2} = \bar{\phi}_{i-1} = 0$ and $\bar{\phi}_{i+1} = \bar{\phi}_{i+2} = 1$), the text reports that $C_T = 10^{-7}$ violates $\tilde{\phi}_{i+1/2} \le 1$, contrasting it with $C_T = 10^{-5}$.
- On line 285, the text states: *"It can be observed that TENO using $C_T=10^{-5}$ is convection bounded at CFL=0.5, while TENO using $C_T=10^{-7}$ produces over- and under-shoots at CFL=0.4."*

#### Note
Under the paper's own standing definitions (Definitions 1–3, Eqs. (2.4) and (3.5) with default parameters $C = 1, q = 6$, and Assumption 1), TENO5 with $C_T = 10^{-5}$ violates both necessary conditions of Proposition 1 ($\tilde{\phi}_{i+1/2} \le \frac{1}{c}\tilde{\phi}_i$ at $\mathrm{CFL} = 0.5$, and $\tilde{\phi}_{i+1/2} \le 1$) on concrete isolated discontinuity profiles, both in the scale-independent ($\varepsilon = 0$) NVD limit and in discrete forward Euler finite-volume steps with positive regularization $\varepsilon = 10^{-6}$:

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
  - `Papers.arxiv_2411_06152.teno5NVD_le_one_of_le_cutoff`, `Papers.arxiv_2411_06152.teno5NVD_ct4_le_one`, and `Papers.arxiv_2411_06152.teno5Recon_normalisedInterfaceVal_le_one` prove that for every cut-off parameter $C_T \ge 10^{-4}$ (strictly above the exact transition threshold $\chi_0(36/47) \approx 3.17 \times 10^{-5}$), TENO5 satisfies $\tilde{\phi}_{i+1/2} \le 1$ across the entire interval $\tilde{\phi}_i \in (0, 1)$.

---

### 2. Section 2: Typographical Index Slips in the Proof of Proposition 1

#### Compiled Source Location
`main.tex` (`arXiv:2411.06152v1`), Section 2, proof of Proposition 1, lines 191 and 193.

#### Statement & Proof Notes
The statement of Proposition 1 (`convectionBoundedness_necessary` and `convectionBoundedness_necessary_of_finiteStencil` in [`Criterion.lean`](Papers/arxiv_2411_06152/Criterion.lean)) is completely valid, and two minor typographical index slips appear in its intermediate proof display:
1. **Line 191**: The numerator on the right-hand side of the third inequality is printed as $\bar{\phi}_{i+1}^n - \bar{\phi}_{i-1}^n$ rather than $\bar{\phi}_i^n - \bar{\phi}_{i-1}^n$. Rearranging the preceding inequality $\bar{\phi}_{i-1}^n \le c\bar{\phi}_{i-1}^n - c\phi_{i+1/2}^n + \bar{\phi}_i^n$ and dividing by $\bar{\phi}_{i+1}^n - \bar{\phi}_{i-1}^n > 0$ gives
   $$c\,\frac{\phi_{i+1/2}^n - \bar{\phi}_{i-1}^n}{\bar{\phi}_{i+1}^n - \bar{\phi}_{i-1}^n} \le \frac{\bar{\phi}_i^n - \bar{\phi}_{i-1}^n}{\bar{\phi}_{i+1}^n - \bar{\phi}_{i-1}^n},$$
   which yields the stated conclusion $\tilde{\phi}_{i+1/2}^n \le \frac{1}{c}\tilde{\phi}_i^n$.
2. **Line 193**: From $\bar{\phi}_{i+2}^{n+1} = \bar{\phi}_{i+3}^{n+1} = \bar{\phi}_{i+1}^n$ and Eq. (2.4), the plateau interface identity is $\phi_{i+5/2}^n = \phi_{i+3/2}^n = \bar{\phi}_{i+1}^n$ (printed as $\phi_{i+3/2}^n = \phi_{i+1/2}^n = \bar{\phi}_{i+1}^n$); line 195 immediately applies $\phi_{i+3/2}^n = \bar{\phi}_{i+1}^n$ while leaving $\phi_{i+1/2}^n$ arbitrary to obtain $\tilde{\phi}_{i+1/2}^n \le 1$.

## Source & Attribution

- **Title**: *On the convection boundedness of numerical schemes across discontinuities*
- **Author(s)**: Xi Deng, Zhen-hua Jiang, Omar K. Matar, Chao Yan
- **Copyright**: Copyright © 2024 Xi Deng, Zhen-hua Jiang, Omar K. Matar, Chao Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06152 (`arXiv:2411.06152v1`, formalized from `arXiv:2411.06152v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization is verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Covered mathematical results**: All formalizable definitions, propositions, normalised variable diagram (NVD) evaluations, counterexamples, and improved-scheme theorems across Sections 1–4 of `main.tex` (`arXiv:2411.06152v1`).
- **Modeling scope**: Following Section 2 of the preprint—which notes that first-order explicit Euler time stepping is the building block of high-order Runge–Kutta schemes—discrete time advancement is formalized via the conservative explicit Euler finite-volume step (`advectionStep` / `advectionSchemeStep`) and its iteration (`advectionIter`). Because the staged arXiv source contains `main.tex`, `main.bbl`, `reference.bib`, and `elsarticle-num-names.bst` without raw figure data files, the graphical NVD curves and 1D/2D benchmark figures in the paper are formalized via exact analytical/rational NVD characterizations, uniform cell-average profiles across isolated discontinuities (`squareWaveInitial`), and 2D dimensionally split advection steps (`zalesakVelocity`, `zalesakSlottedDisk`, `advectionStep2DSplit`).
- **Source discrepancies & repairs**: Two statement discrepancies in Section 3.2 regarding fifth-order TENO with cut-off $C_T = 10^{-5}$ (at $\mathrm{CFL} = 0.5$ and near $\tilde{\phi}_i \to 1$) are disproved by exact rational and discrete finite-volume counterexamples in `TENO.lean` and repaired for cut-offs $C_T \ge 10^{-4}$; see `## Formalization Notes`.

---

## Module & Section Mapping

| Paper Section | Lean Module | Key Formalized Objects & Theorems |
|:--- |:--- |:--- |
| Section 1 & Section 2 (`\label{sec:CBC}`, Defs. 1–3, Prop. 1) | [`Criterion.lean`](Papers/arxiv_2411_06152/Criterion.lean) | Godunov barriers (`godunov_monotone_advection_barrier`, `godunov_tvd_advection_barrier`), semi-discrete advection (`semiDiscrete_advection_eq`), conservative Euler update (`advectionStep`, `advectionSchemeStep`, `advectionIter`), `IsPerfectIsolatedDiscontinuity`, `IsDecreasingIsolatedDiscontinuity`, `isolatedDiscontinuityProfile`, `SatisfiesConvectionBoundedness`, `SatisfiesConvectionBoundedness.no_overshoot_undershoot`, `normalisedCellAvg`, `normalisedInterfaceVal`, `convectionBoundedness_necessary`, `convectionBoundedness_necessary_of_finiteStencil`, `satisfiesConvectionBoundedness_of_nvd`, `satisfiesConvectionBoundedness_iff_nvd` |
| Section 3.1 & Section 4 | [`THINC.lean`](Papers/arxiv_2411_06152/THINC.lean) | Original THINC (`thincNVD`, `thincRecon`), exact CFL limit `thincMaxCFL` and equivalence `thinc_satisfiesConvectionBoundedness_iff`, parameter anti-monotonicity (`thincMaxCFL_strictAnti`), concrete brackets and undershoots at $\beta = 1.1, 2.0$, improved THINC (`newThincNVD`, `newThincRecon`), unconditional boundedness for $0 < c \le 2/5$ (`newThinc_satisfiesConvectionBoundedness`, `newThinc_two_maxCFL_iff`), 1D square-wave cell averages (`squareWave_leftJump_newThinc_vs_thinc`), and 2D Zalesak slotted-disk split advection (`zalesakVelocity_div_free`, `zalesakSlottedDisk`, `advectionStep2DSplit_newThinc_bounded`, `advectionStep2DSplit_thinc_undershoot`) |
| Section 3.2 — WENOJS5 & WENOZ5 | [`WENO.lean`](Papers/arxiv_2411_06152/WENO.lean) | Fifth-order candidate reconstructions (`weno5StencilRecon`), 5th-order polynomial exactness (`weno5_linear_exact_poly`), Jiang–Shu smoothness indicators (`weno5Smoothness`), `wenoJS5Weights`/`wenoJS5Recon`, `wenoZ5Weights`/`wenoZ5Recon`, proved scale independence (`wenoJS5_scale_independent`, `wenoZ5_scale_independent`), NVD bounds and discrete CFL violations (`wenoJS5_violates_convectionBoundedness_of_pos_eps`, `wenoZ5_violates_convectionBoundedness_of_pos_eps`), strict NVD ordering (`wenoJS5NVD_lt_wenoZ5NVD`), strict CFL comparison (`wenoZ5_stricter_cfl_than_wenoJS5`) |
| Section 3.2 — TENO5 | [`TENO.lean`](Papers/arxiv_2411_06152/TENO.lean) | Fifth-order TENO reconstructions and weights (`teno5Recon`, `teno5NVD`), scale independence (`teno5_scale_independent`), $C_T = 10^{-7}$ overshoot across all $c \in (0, 1)$ (`teno5_ct7_discrete_overshoot_all_cfl`), $C_T = 10^{-5}$ counterexamples (`teno5_ct5_violates_cfl05`, `teno5_ct5_violates_top`), and repaired cut-off upper bound for $C_T \ge 10^{-4}$ (`teno5NVD_le_one_of_le_cutoff`, `teno5Recon_normalisedInterfaceVal_le_one`) |
| Umbrella Re-export | [`../arxiv-2411.06152.lean`](Papers/arxiv_2411_06152/) | Re-exports all four modules under `Papers.arxiv_2411_06152` |

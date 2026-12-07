# Existence of All Wilton Ripples of the Kawahara Equation (`arXiv:2411.13508v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **Theorem 1**, **Lemma 1**, and the full Lyapunov–Schmidt proof and Appendix Taylor-coefficient hierarchy from Ryan P. Creedon, *Existence of All Wilton Ripples of the Kawahara Equation* (`arXiv:2411.13508v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference source: `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`, Ryan P. Creedon, *Existence of All Wilton Ripples of the Kawahara Equation*, DOI `10.1007/s00021-026-01014-9`).

All three printed-formula discrepancies below occur in intermediate rescaled displays of Section 2.3.1–2.3.2; none affects the invertibility / Analytic Implicit Function Theorem arguments or the statements of Theorem 1 and Lemma 1, which hold unconditionally under standard Lean axioms once the exact derived coefficients and Jacobians are used.

---

### 1. Leading Coefficient Omitted in Eq. (67) (`K = 3` Cubic)

- **Source location**: Section 2.3.2, Eq. (67) (`Kawahara_Wilton_Ripples_v2.tex`, line 465).
- **Note**: Substituting $\tilde{c}_r = \frac{7}{9} - \tilde{b} + \frac{34}{63}\tilde{b}^2$ from the first component of the $a = 0$ limit of $\tilde{\tilde{\mathcal{B}}}(a, \tilde{b}, \tilde{c}_r) = 0$ (Eq. (66), line 461) into the second component $\frac{1}{3} - \frac{34}{63}\tilde{b} + \tilde{b}\tilde{c}_r - \frac{211}{189}\tilde{b}^3 = 0$ yields
  $$\frac{109}{189}\tilde{b}^3 + \tilde{b}^2 - \frac{5}{21}\tilde{b} - \frac{1}{3} = 0$$
  (note $\frac{211}{189} - \frac{34}{63} = \frac{109}{189}$). Line 465 omits the leading factor $\frac{109}{189}$ and prints the monic cubic $\tilde{b}^3 + \tilde{b}^2 - \frac{5}{21}\tilde{b} - \frac{1}{3} = 0$. The numerical roots $\tilde{b}_0^{(1)} \approx -1.78374$, $\tilde{b}_0^{(2)} \approx -0.54488$, and $\tilde{b}_0^{(3)} \approx 0.59468$ reported in Eq. (68) (line 469) are the roots of the true cubic with leading coefficient $\frac{109}{189}$.
- **Lean witness (`Papers/arxiv_2411_13508/BifurcationThree.lean`)**:
  - `Papers.arxiv_2411_13508.printedK3Cubic`, `Papers.arxiv_2411_13508.printedK3Cubic_sub_trueK3Cubic`
  - `Papers.arxiv_2411_13508.exists_printedK3Cubic_root_not_limit_root` exhibits a root $b \in (1/3, 1)$ of `printedK3Cubic` satisfying `∀ c_r : ℝ, tildeTildeBK3 (0, b, c_r) ≠ 0`.
  - `Papers.arxiv_2411_13508.k3Root_not_printedK3Cubic_root` proves that every true solution `tildeTildeBK3 (0, b, c_r) = 0` satisfies `trueK3Cubic b = 0` and `printedK3Cubic b ≠ 0`.
- **Amended statement (`BifurcationThree.lean`)**: `Papers.arxiv_2411_13508.trueK3Cubic`, `Papers.arxiv_2411_13508.limitPK3_eq_zero_iff`, `Papers.arxiv_2411_13508.k3Root`, `Papers.arxiv_2411_13508.k3Root_bounds`, `Papers.arxiv_2411_13508.k3Cr0_bounds`, and `Papers.arxiv_2411_13508.k3Branch_solves_kawaharaOp`.

---

### 2. Truncated Entries in the `K = 3` Jacobian Display (Eq. (71))

- **Source location**: Section 2.3.2, Eq. (71) (`Kawahara_Wilton_Ripples_v2.tex`, line 481).
- **Note**: Differentiating the $a = 0$ limit of the rescaled $K = 3$ bifurcation map (Eq. (66), line 461) at $(\tilde{b}_0^{(\sigma)}, \tilde{c}_{r,0}^{(\sigma)})$ gives
  $$\frac{\partial \tilde{\tilde{\mathcal{B}}}}{\partial(\tilde{b}, \tilde{c}_r)}\bigl(0, \tilde{b}_0^{(\sigma)}, \tilde{c}_{r,0}^{(\sigma)}\bigr) = \begin{pmatrix} 1 - \frac{68}{63}\tilde{b}_0^{(\sigma)} & 1 \\ -\frac{34}{63} + \tilde{c}_{r,0}^{(\sigma)} - \frac{211}{63}\bigl(\tilde{b}_0^{(\sigma)}\bigr)^2 & \tilde{b}_0^{(\sigma)} \end{pmatrix}.$$
  Line 481 prints $\begin{pmatrix} 1 & 1 \\ -34/63 & \tilde{b}_0^{(\sigma)} \end{pmatrix}$, omitting $-\frac{68}{63}\tilde{b}_0^{(\sigma)}$ in the $(1, 1)$ entry and $\tilde{c}_{r,0}^{(\sigma)} - \frac{211}{63}(\tilde{b}_0^{(\sigma)})^2$ in the $(2, 1)$ entry. Both the true Jacobian and the simplified matrix are invertible at all three roots, so the Implicit Function Theorem argument remains valid once checked against the true Jacobian determinant.
- **Lean witness (`Papers/arxiv_2411_13508/BifurcationThree.lean`)**:
  - `Papers.arxiv_2411_13508.printedK3JacobianMatrix`, `Papers.arxiv_2411_13508.trueK3JacobianMatrix`
  - `Papers.arxiv_2411_13508.trueK3Jacobian_ne_printed` proves that at every true $a = 0$ root `(b₀, c₀)` (`tildeTildeBK3 (0, b₀, c₀) = 0`), both the true Jacobian matrix and its determinant differ from the printed display.
- **Amended statement (`BifurcationThree.lean`)**: `Papers.arxiv_2411_13508.k3Branch_analyticAt` and `Papers.arxiv_2411_13508.k3Branch_local_unique`.

---

### 3. Factor of `1/2` Omitted in the Bottom Row of the `K = 2` Jacobian Display (Eq. (57))

- **Source location**: Section 2.3.1, Eq. (57) (`Kawahara_Wilton_Ripples_v2.tex`, line 419).
- **Note**: The second component of $\tilde{\tilde{\mathcal{B}}}(0, \tilde{b}, \tilde{c}_r)$ in Eq. (56) (line 415) is $\frac{1}{2}(1 - \tilde{b}\tilde{c}_r)$, whose partial derivatives at $(0, \pm 1, \pm 1)$ are $(\mp \frac{1}{2}, \mp \frac{1}{2})$. Line 419 prints the bottom row as $(\mp 1, \mp 1)$, omitting the factor $\frac{1}{2}$. Both matrices are invertible ($\det = \mp 1/\sqrt{2}$ vs $\mp \sqrt{2}$), so the Implicit Function Theorem still applies.
- **Lean witness (`Papers/arxiv_2411_13508/BifurcationTwo.lean`)**:
  - `Papers.arxiv_2411_13508.printedK2JacobianMatrix`, `Papers.arxiv_2411_13508.trueK2JacobianMatrix`
  - `Papers.arxiv_2411_13508.trueK2Jacobian_ne_printed` proves that for both $s \in \{1, -1\}$, the true Jacobian matrix and its determinant differ from the printed display.
- **Amended statement (`BifurcationTwo.lean`)**: `Papers.arxiv_2411_13508.k2Branch_analyticAt` and `Papers.arxiv_2411_13508.k2Branch_local_unique`.

## Source & Attribution

- **Title**: *Existence of All Wilton Ripples of the Kawahara Equation*
- **Author(s)**: Ryan P. Creedon
- **Copyright**: Copyright © 2026 Ryan P. Creedon (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2411.13508> (`arXiv:2411.13508v2`); DOI: <https://doi.org/10.1007/s00021-026-01014-9>; *Journal of Mathematical Fluid Mechanics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers.arxiv_2411_13508.*`, `Papers/arxiv_2411_13508.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`). No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope

- **Scope**: Formalizes every mathematical definition, construction, lemma, theorem, and proof argument in `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`): the unrescaled fifth-order Kawahara PDE (Eq. (1), Section 1), the normalized $2\pi$-periodic even fourth-order ODE (Eq. (5), Section 1), the real even periodic Sobolev Hilbert-algebra setup ($H^4_{\mathrm{per,even}} \to L^2_{\mathrm{per,even}}$), the analytic Lyapunov–Schmidt reduction ($\mathcal{A}$, $\mathcal{B}$, $\tilde{\mathcal{B}}$), the quadratic Taylor expansion ($u_r^{(2)}$) in the Appendix, the $H^\infty_{\mathrm{per,even}}$ elliptic regularity bootstrap on a fixed neighborhood, all local real-analytic branches for $K = 2$ (two branches), $K = 3$ (three branches via interval root isolation), and $K \ge 4$ (one branch), and a first-principles strong-induction proof of **Lemma 1** (Section 2.3.3: $\tilde{b}(a) = \mathcal{O}(a^{K-3})$ and $\tilde{b}(a) \not\equiv 0$ near $a = 0$ for every $K \ge 4$). Figure 1 is an illustrative numerical plot comparing continuation profiles at $a = 0.01$ with the leading-order asymptotics of Theorem 1, and the computer-algebra checks referenced in Sections 2.3.1–2.3.2 and the Appendix are proved directly in Lean.

## Module Architecture

- **Reusable analytical foundations (`PaperLib/`)**:
  - `PaperLib.Analysis.Bifurcation.Analytic`: real- and complex-analytic Lyapunov–Schmidt reduction (`complementMap`, `reducedMap`, mixed second Fréchet derivative), `dividedPow` analytic division at degenerate parameter zero, Taylor big-$O$ estimates, and 1D Cauchy-product calculus.
  - `PaperLib.Analysis.Sobolev.CircleReal`: real even circle Sobolev spaces `AddCircle.EvenCircleSobolev s` ($\mathrm{H}^s_{\mathrm{per,even}}$), commutative Banach algebra structure for $s > 1/2$, cosine basis `cosMode` / `cosCoeffCLM`, differential/biharmonic operators (`shiftBiharmonicEquiv`), continuous $C^\infty$ representatives `toRealContinuousMap`, and $[-\pi, \pi]$ integral identities.
- **Paper formalization (`Papers/arxiv_2411_13508/`, `namespace Papers.arxiv_2411_13508`)**:
  - [`LinearOperator.lean`](Papers/arxiv_2411_13508/LinearOperator.lean) — Section 2.1: parameters `betaParam K`, `baseSpeed K`, linear differential operator `kawaharaLin`, shifted operator `shiftedLin`, symbol `shiftedLinSymbol`, self-adjointness (`inner_shiftedLin_symm`, `integral_shiftedLin_symm`), spectral projections `projP`/`projQ`, pseudoinverse `shiftedLinPseudoInv`, and kernel/range characterizations.
  - [`OperatorSetup.lean`](Papers/arxiv_2411_13508/OperatorSetup.lean) — Section 2.1: complementary subspaces `nullCompl` and `cokerSpan`, nonlinear operator `kawaharaOp`, Fredholm splitting `kawaharaSplitting`, and auxiliary/bifurcation maps `kawaharaAuxG`, `kawaharaAuxA`, `kawaharaBifB`.
  - [`ClassicalBridge.lean`](Papers/arxiv_2411_13508/ClassicalBridge.lean) — Section 1 & Section 2.3 calculus: `cosMode` product formula (`cosMode_mul_cosMode`), coefficient bounds, Banach-algebra Cauchy product (`iteratedDeriv_mul_zero_evenCircleSobolev`), and classical ODE/PDE equivalences (`classicalODE_iff_kawaharaOp`, `travelingWave_solves_kawaharaPDE`).
  - [`AuxiliaryEquation.lean`](Papers/arxiv_2411_13508/AuxiliaryEquation.lean) — Section 2.2 & Appendix: auxiliary solution `urAux`/`ur` on `auxOpen K hK`, vanishing first derivative `fderiv_ur_zero`, quadratic Taylor coefficients `ur200`, `ur110`, `ur020` (`K = 2` and $K \ge 3$), and remainder estimates (`isBigO_taylorRemainder2_ur`, `isBigO_ur_sq`).
  - [`BifurcationSetup.lean`](Papers/arxiv_2411_13508/BifurcationSetup.lean) — Section 2.3 setup: $H^\infty_{\mathrm{per,even}}$ bootstrap (`urLift`, `contDiff_toRealContinuousMap_ur`), reduced bifurcation map `tildeB`, expansion terms `termT1`/`termT2`/`termT3`, division bridge `dividedPow_analytic_of_sub_isBigO`, and shared implicit-branch helpers.
  - [`BifurcationTwo.lean`](Papers/arxiv_2411_13508/BifurcationTwo.lean) — Section 2.3.1: exact cubic expansion, rescaled map `tildeTildeBK2`, analytic branches `k2BranchB`/`k2BranchCr` (`uK2`, `cK2`), nonvanishing resonant cosine modes `k2Branch_cosCoeff_ne_zero`, and the $K = 2$ printed-Jacobian comparison (`trueK2Jacobian_ne_printed`; see `## Formalization Notes`).
  - [`BifurcationThree.lean`](Papers/arxiv_2411_13508/BifurcationThree.lean) — Section 2.3.2: exact cubic expansion, true limit cubic `trueK3Cubic`, interval root isolation (`k3Root_bounds`, `k3Cr0_bounds`, `k3Root_strictMono`), rescaled map `tildeTildeBK3`, analytic branches `k3BranchB`/`k3BranchCr` (`uK3`, `cK3`), nonvanishing resonant cosine modes `k3Branch_cosCoeff_ne_zero`, and compiling counterexamples for the $K = 3$ printed cubic and Jacobian displays (`exists_printedK3Cubic_root_not_limit_root`, `k3Root_not_printedK3Cubic_root`, `trueK3Jacobian_ne_printed`; see `## Formalization Notes`).
  - [`BifurcationHighK.lean`](Papers/arxiv_2411_13508/BifurcationHighK.lean) — Section 2.3.3: leading cubic coefficients `v300`, `w210`, `w030`, rescaled map `tildeTildeBK`, uniqueness of the real limit root, and unique real-analytic branch `kHighBranchB`/`kHighBranchCr` (`uKHigh`, `cKHigh`).
  - [`NonDegeneracy.lean`](Papers/arxiv_2411_13508/NonDegeneracy.lean) — Section 2.3.3, Lemma 1: strong-induction ODE-hierarchy proof of `kHighBranch_isBigO_and_ne_zero` and `kHighBranch_cosCoeff_K_ne_zero`.
  - [`MainTheorem.lean`](Papers/arxiv_2411_13508/MainTheorem.lean) — Section 1 main theorems: `ur_analytic_and_smooth`, `k2_branches_distinct`, `k2_wilton_ripples`, `k3_branches_distinct`, `k3_wilton_ripples`, `kHigh_wilton_ripples`, `wilton_ripples_solve_kawaharaPDE`, `wilton_ripples_nonconstant_kawaharaPDE`, and the unified Theorem 1 statement `kawahara_wilton_ripples_exist`.
  - [`../arxiv_2411_13508.lean`](Papers/arxiv_2411_13508/) — umbrella module exporting all ten paper modules.

## Verification

From repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2411_13508
lake exe axioms --module Papers.arxiv_2411_13508
```

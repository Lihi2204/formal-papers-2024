# Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear Convergence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source of Feng-Yi Liao, Lijun Ding, and Yang Zheng, *"Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear Convergence"* (`arXiv:2410.22683v1`, `main-SDP.tex`, submitted 2024-10-30). Every item below is accompanied by a compiling Lean counterexample satisfying all standing assumptions of the paper, together with the proved amended statement.

### 1. Local neighborhood in PPM quadratic growth (`eq:QG` & Lemma `prop:convergence-ppm`(b), `main-SDP.tex:207-222`)

- **Compiled source**: Equation `eq:QG` (`main-SDP.tex:209-212`) states quadratic growth on "a neighborhood $\mathcal{U}$ containing an optimal solution $x^\star \in S$", and Lemma `prop:convergence-ppm`(b) (`main-SDP.tex:217-221`) concludes eventual linear convergence $\mathrm{dist}(x_{k+1}, S) \le \hat{\theta}_k\,\mathrm{dist}(x_k, S)$ for iterates converging to $x_\infty \in S$ without requiring that $\mathcal{U}$ be a neighborhood of $x_\infty$ (or of the entire optimal set $S$).
- **Counterexample**: `Papers.arxiv_2410_22683.inexactPPM_printed_neighborhood_counterexample` (`ProximalPoint.lean`) constructs the proper closed convex function $\varphi(t) = \max(0, |t| - 1)^4$ on $\mathbb{R}$, with optimal set $S = [-1, 1]$. On $\mathcal{U} = (-1/2, 1/2) \in \mathcal{N}(0)$ around $0 \in S$, $\varphi$ vanishes identically and satisfies `HasQuadraticGrowthOn φ U 1`. Starting from $x_0 = 2$ with $c_k = 1$ and exact proximal updates ($\epsilon_k = \delta_k = 0$), the iterates converge monotonically to $x_\infty = 1 \in S$, yet satisfy $x_k - 1 = 4(x_{k+1} - 1)^3 + (x_{k+1} - 1)$ and therefore violate the linear contraction factor $1/\sqrt{2}$ for every $\hat{k}$.
- **Formalized statement**: `inexactPPM_linear_convergence_at_limit` (requiring $\mathcal{U} \in \mathcal{N}(x_\infty)$) and `inexactPPM_linear_convergence` (requiring $S \subseteq \mathrm{int}(\mathcal{U})$) in `ProximalPoint.lean`.

### 2. Affine constraint sign in the dual sublevel set (Theorem 2 `theorem:growth-error-bound-dual`, `main-SDP.tex:324-327`)

- **Compiled source**: The compactness specialization of Theorem 2 (`main-SDP.tex:326`) writes the dual sublevel set as $\{(y, Z) \in \mathbb{R}^m \times \mathbb{S}^n \mid f_{\mathrm{D}}(y, Z) \le \beta,\; C + Z = \mathcal{A}^*(y)\}$ instead of the dual affine constraint $C - \mathcal{A}^*(y) = Z$ (i.e., $\mathcal{A}^*(y) + Z = C$ as in `(D)` and `eq:conic-r-d`).
- **Counterexample**: `Papers.arxiv_2410_22683.theorem2_printed_sublevel_counterexample` (`QuadraticGrowth.lean`) constructs a $1 \times 1$ SDP ($A = \mathrm{id}$, $b = E_1$, $C = E_1$) satisfying surjectivity, primal and dual Slater conditions, strong duality, compact unique optimal sets, and strict complementarity. For $\beta = 0$ and $(y_t, Z_t) = ((1 + t)E_1, t E_1)$ with $t \ge 0$, every $(y_t, Z_t)$ satisfies $C + Z_t = \mathcal{A}^*(y_t)$ and $f_{\mathrm{D}}(y_t, Z_t) = -(1 + t) \le 0$ (for both indicator and exact penalty), so the printed sublevel set is unbounded and violates `eq:error-specific-dual` and `eq:error-bound-conic-dual` for every $\kappa, \gamma, \alpha > 0$.
- **Formalized statement**: `dual_growth_and_errorBound_sublevel` in `QuadraticGrowth.lean`, using the dual affine constraint $C - \mathcal{A}^*(y) = Z$.

### 3. Sign of the conic multiplier term in the primal ordinary Lagrangian (Section 4.1, `main-SDP.tex:422`)

- **Compiled source**: Section 4.1 (`main-SDP.tex:422`) prints $L_0(X, y, Z) = \langle C, X \rangle + \langle y, b - \mathcal{A}(X) \rangle + \langle Z, X \rangle$ with a plus sign on $\langle Z, X \rangle$ for $Z \in \mathbb{S}^n_+$, and then claims that $\max_{y, Z \succeq 0} \inf_X L_0(X, y, Z)$ equals the dual SDP `(D)`.
- **Counterexample**: `Papers.arxiv_2410_22683.primalLagrangian_printed_sign_counterexample` (`ALMPrimal.lean`) considers the $1 \times 1$ SDP $\min X_{00}$ subject to $X_{00} = 1$, $X \succeq 0$, which satisfies surjectivity, primal and dual Slater conditions, and strong duality ($p^\star = d^\star = 1$). Under the printed sign, $\sup_{Z \succeq 0} L_0^{\mathrm{print}}(E_1, 1, Z) = +\infty$ and $\sup_{y, Z \succeq 0} \inf_X L_0^{\mathrm{print}}(X, y, Z) = +\infty \ne 1$.
- **Formalized statement**: `primalLagrangian` uses $L_0(X, y, Z) = \langle C, X \rangle + \langle y, b - \mathcal{A}(X) \rangle - \langle Z, X \rangle$, matching `(D)` and the augmented Lagrangian `eq:aug-function-review` (`ALMPrimalBridge.lean`).

### 4. Cost-gap term in inequality-constrained ALM convergence (Lemma `prop:alm-inequility-convergence`(a), `main-SDP.tex:763-765`)

- **Compiled source**: Lemma `prop:alm-inequility-convergence`(a) (`main-SDP.tex:764-765`) prints $\langle c, x_{k+1} \rangle - p^\star \le (\epsilon_k^2 + \|z_k - z_{k+1}\|^2)/(2 c_k)$ (using linear-objective notation $\langle c, x_{k+1} \rangle$, parameter symbol $c_k$, and squared difference $\|z_k - z_{k+1}\|^2$ in place of $f(x_{k+1})$, $r_k$, and $\|z_k\|^2 - \|z_{k+1}\|^2$).
- **Counterexample**: `Papers.arxiv_2410_22683.ineqALM_printed_cost_gap_counterexample` (`InequalityALM.lean`) considers the 1D linear program $\min_{x \in \mathbb{R}} x$ subject to $-x \le 0$ ($p^\star = 0$, $S = \{1\}$) with $r_k = 1$, $\epsilon_k = 0$, $z_0 = 2$, $x_1 = 1$, $z_1 = 1$. Exact ALM updates hold, yet $f(x_1) - p^\star = 1 > 1/2 = (\epsilon_0^2 + \|z_0 - z_1\|^2)/(2 r_0)$, whereas the amended bound $(\epsilon_0^2 + \|z_0\|^2 - \|z_1\|^2)/(2 r_0) = 3/2 \ge 1$ holds.
- **Formalized statement**: `ineqALM_cost_gap_bound` and `ineqALM_asymptotic_convergence` in `InequalityALM.lean`, using $f(x_{k+1}) - p^\star \le (\epsilon_k^2 + \|z_k\|^2 - \|z_{k+1}\|^2)/(2 r_k)$ (matching Rockafellar 1976, Theorem 4).

### 5. Dual-ALM ordinary Lagrangian sign and stopping-criterion iterate index (Appendix E.3, `main-SDP.tex:1531` & `1555`)

- **Compiled source**: Appendix E.3 (`main-SDP.tex:1531`) prints the dual ordinary Lagrangian as $L_0(y, X) = -\langle b, y \rangle + \langle X, C - \mathcal{A}^*(y) \rangle$ with a plus sign on the multiplier term for $X \in \mathbb{S}^n_+$; and stopping criterion `(B'_D)` (`eq:stopping-alm-dual-conic-2`, `main-SDP.tex:1555`) prints $L_{r_k}(y_{k+1}, X_{k+1}) - \min_y L_{r_k}(y, X_k) \le \delta_k^2 \|X_{k+1} - X_k\|^2 / (2 r_k)$ with $X_{k+1}$ instead of $X_k$ in the first term.
- **Counterexample**: `Papers.arxiv_2410_22683.dualALM_printed_lagrangian_and_stopping_counterexample` (`ALMDual.lean`) shows on the $1 \times 1$ SDP ($A = \mathrm{id}$, $b = E_1$, $C = E_1$, satisfying surjectivity, both Slater conditions, and strong duality) that $\inf_y L_0^{\mathrm{print}}(y, E_1) = -\infty$ at the primal feasible point $X = E_1$, and that exact dual ALM iterates from $X_0 = 0$, $r_k = 1$ ($y_1 = 2 E_1$, $X_1 = E_1$, $\epsilon_k = \delta_k = 0$) violate printed `(B'_D)` at $k = 0$ because $L_1(y_1, X_1) - \inf_y L_1(y, X_0) = 1 > 0$.
- **Formalized statement**: `dualLagrangian` uses $L_0(y, X) = \langle -b, y \rangle - \langle X, C - \mathcal{A}^*(y) \rangle$ and `SatisfiesDualALMStoppingB` uses $L_{r_k}(y_{k+1}, X_k)$ (`ALMDual.lean`).

### 6. Swapped primal/dual solution sets in Theorem E.1(b) (`prop:KKT-residual-dual`(b), `main-SDP.tex:1633-1636`)

- **Compiled source**: Theorem E.1(b) (`main-SDP.tex:1635`) prints $\mathrm{dist}^2(y_{k+1}, \Omega_{\mathrm{P}}) \le \tau_k\,\mathrm{dist}(X_k, \Omega_{\mathrm{D}})$, swapping $\Omega_{\mathrm{P}}$ and $\Omega_{\mathrm{D}}$ and omitting the dual slack $Z_{k+1} = C - \mathcal{A}^*(y_{k+1})$.
- **Counterexample**: `Papers.arxiv_2410_22683.theorem4b_printed_dist_counterexample` (`ALMDual.lean`) constructs the $1 \times 1$ SDP ($A = \mathrm{id}$, $b = E_1$, $C = 3 E_1$) satisfying surjectivity, both Slater conditions, strong duality, and strict complementarity with $\Omega_{\mathrm{P}} = \{E_1\}$ and $\Omega_{\mathrm{D}} = \{(3 E_1, 0)\}$. Exact dual ALM from $X_0 = 3 E_1$ with $r_k = 2$ gives $y_1 = 2 E_1$, $X_1 = E_1$, so at $k = 0$, $\mathrm{dist}(y_1, \Omega_{\mathrm{P}})^2 = 1 > 0 = \tau_0\,\mathrm{dist}(X_0, \{y^\star\}) = \tau_0\,\mathrm{dist}((X_0, 0), \Omega_{\mathrm{D}})$ for every $\tau_0 \in \mathbb{R}$.
- **Formalized statement**: `dualALM_linear_convergence` (Part b) in `ALMDual.lean`, proving uniform $\tau > 0$ such that $\mathrm{dist}((y_{k+1}, Z_{k+1}), \Omega_{\mathrm{D}})^2 \le \tau\,\mathrm{dist}(X_k, \Omega_{\mathrm{P}})$ for all $k \ge \hat{k}$.

### 7. Infimum versus minimum attainment in the augmented dual Moreau-envelope identity (Proposition `prop:Moreau-envelope`, `main-SDP.tex:1378-1385`)

- **Compiled source**: Proposition `prop:Moreau-envelope` (`main-SDP.tex:1382`) asserts $g_r(w) = \min_{X \in \mathbb{S}^n} L_r(X, w) = \max_{u \in \mathbb{R}^m \times \mathbb{S}^n} g_0(u) - \frac{1}{2r}\|u - w\|^2$ for all $r > 0$ and $w$, writing $\min_X$ without dual Slater's condition.
- **Counterexample**: `Papers.arxiv_2410_22683.primalAugDual_unattained_witness` (`ALMPrimal.lean`) exhibits a $2 \times 2$ SDP ($A(X) = X_{01}$, $b = 1$, $C = E_{11}$) satisfying surjectivity, primal Slater's condition, and strong duality ($p^\star = d^\star = 0$) with dual optimal $w = (0, E_{11}) \in \Omega_{\mathrm{D}}$, for which $g_1(w) = \inf_X L_1(X, w) = 0$ while $L_1(X, w) > 0$ for every $X \in \mathbb{S}^2$.
- **Formalized statement**: `primalAugDualFun_eq_moreauEnvelope` proves the identity with $g_r(w) = \inf_X L_r(X, w)$ under dual feasibility alone, and `exists_isMinOn_primalAugLagrangian_of_hasDualSlater` proves attainment of $\min_X L_r(X, w)$ under dual Slater's condition (`ALMPrimalBridge.lean`).

## Source & Attribution

- **Title**: *Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear Convergence*
- **Author(s)**: Feng-Yi Liao, Lijun Ding, Yang Zheng
- **Copyright**: Copyright © 2024 Feng-Yi Liao, Lijun Ding, Yang Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22683 (`arXiv:2410.22683v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the compiled LaTeX source (`main-SDP.tex` and `Preabm.tex`, `arXiv:2410.22683v1`, submitted 2024-10-30) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

Every compiled mathematical definition, lemma, proposition, theorem, worked example, and problem reformulation in the paper is formalized on canonical shared carriers (`Matrix.SymmFrobenius n`, `ProperCone.psdCone n`, `ProperCone.nonnegOrthant`, `TauCeti.proximalMap`, `TauCeti.moreauEnvelope`, `VariationalAnalysis.convexNormalCone`, `intrinsicInterior`, `TauCeti.IsConvexPolyhedron`, and Fenchel–Rockafellar duality `TauCeti.fenchelPrimalVal_eq_fenchelDualVal`). Empirical benchmark plots from Section 5 and Appendix F (Mosek/Yalmip solver trajectories on Gset Max-Cut, synthetic SVM, and synthetic Lasso instances) are non-theorem experimental illustrations and are outside the scope of formal proof, while all mathematical optimization formulations and equivalence theorems from Section 5 and Appendix F are proved in `Applications.lean`.

Seven statement discrepancies in `arXiv:2410.22683v1` are documented with compiling counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

| Module | Paper Sections & Key Results |
|:--- |:--- |
| `Papers/arxiv_2410_22683.lean` | Public umbrella exporting all submodules |
| `BoundedLinearRegularity.lean` | Appendix A.4 (`def:blr`, `prop:blr-sufficient`): bounded linear regularity and Bauschke–Borwein–Li Corollary 3 |
| `ProblemSetup.lean` | Sections 1, 2.1, Appendix A.1 (`definition:strong-duality`, `def:dual-sc-conic`, `def:SC-sdp`, `eq:general-dual-sc`): primal `(P)` and dual `(D)` SDPs, strong duality, Slater compactness, polar normal cones, spectral compression, and strict complementarity equivalences |
| `ExactPenalty.lean` | Appendix B.1–B.2 (`eq:exact-penalty-function`, `prop:preimage-conek`, `Example B.1`, `eq:subdiff-snp`, `prop:inverse-g`): exact penalty `l(X) = ρ max(0, λ_max(-X))`, Overton subdifferential, subdifferential preimage identity, and scalar Example B.1 |
| `ExactPenaltyEquivalence.lean` | Section 3.1, Appendix B.1 (`eq:equivalence-penalty`, `prop:exact-penalty-fucntion`, `remark:exact-penalty`): exact penalty conic reformulations `(P_g)`, `(D_h)`, bounded-trace dual `(D_2)`, and strict dual inclusion witness |
| `QuadraticGrowthCone.lean` | Section 3.2, Appendix C.1–C.2 (`eq:trace-bound`, `eq:sdp-distance`, `lemma:GQ-indicator`, `lemma:general-growth-g(x)`): block PSD trace–operator inequality, indicator and exact-penalty cone quadratic growth, and sublevel/residual compactness characterizations |
| `QuadraticGrowth.lean` | Section 3.1–3.2, Appendix D.1–D.2 (`thm:QG-p`, `theorem:growth-error-bound`, repaired `theorem:growth-error-bound-dual`, `remark:contributions`, `Example D.1`): primal and dual quadratic growth and error bounds, non-sharp `2 × 2` SDP Example D.1, and Note 2 counterexample |
| `ProximalPoint.lean` | Section 2.2, Appendix E.2 (`prop:property-proximal`, `prop:convergence-ppm`): proximal step-length bound, inexact PPM asymptotic convergence, repaired local linear convergence, and Note 1 counterexample |
| `InequalityALM.lean` | Appendix A.2–A.3 (`appendix:ALM-inequality-formulation`, `prop:PPM-ALM`, repaired `prop:alm-inequility-convergence`): slack reformulation, Moreau-envelope PPM bridge, inequality-ALM asymptotic and linear convergence, and Note 4 counterexample |
| `ALMPrimalBridge.lean` | Sections 4.1–4.2, Appendix E.1 (`eq:dual-function-review`, `eq:aug-function-review`, `prop:Moreau-envelope`, `prop:PPM-ALM-review`): repaired primal ordinary Lagrangian, augmented Lagrangian, Fenchel–Rockafellar Moreau-envelope identification, dual-Slater attainment, PPM–ALM bridge, and stopping-criterion reductions |
| `ALMPrimal.lean` | Section 4.2, Appendix E.1–E.2 (`prop:asymptotic-conic-alm`, `prop:consequence-stopping-b`, Theorem 3 `prop:KKT-residual`): primal ALM asymptotic convergence, dual step-length bound, linear convergence of dual iterates, KKT residuals, and primal iterates, Note 3 witness, and Note 7 unattained infimum witness |
| `ALMDual.lean` | Appendix E.3 (`appendix:ALMs-dual`, `prop:asymptotic-conic-alm-dual`, Theorem E.1 `prop:KKT-residual-dual`): dual ALM with repaired Lagrangian and stopping criterion `(B'_D)`, Moreau-envelope bridge, asymptotic convergence, repaired linear convergence, and Formalization notes 5–6 counterexamples |
| `Applications.lean` | Section 5, Appendix F (`sec:numerical-experimetns`, `appendix:sec:numerical-experiment`): Max-Cut SDP relaxation (Slater conditions, strong duality, compact solution sets), Linear SVM and Lasso exact conic reformulations, and Yalmip ALM subproblem reformulation |

## Building & Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2410_22683'
```

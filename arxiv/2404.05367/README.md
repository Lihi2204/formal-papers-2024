# Finite Elements with Switch Detection for Numerical Optimal Control of Projected Dynamical Systems (`arXiv:2404.05367`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Finite Elements with Switch Detection for Numerical Optimal Control of Projected Dynamical Systems*
- **Author(s)**: Anton Pozharskiy, Armin Nurkanović, Moritz Diehl
- **Copyright**: Copyright © 2024 Anton Pozharskiy, Armin Nurkanović, Moritz Diehl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.05367 (`arXiv:2404.05367v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers every mathematical definition, proposition, example, table, and analytical calculation in `cdc2024_fesd_pds.tex` (`arXiv:2404.05367`), proved in Lean 4 entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`.

- **Section II (Constrained Dynamical Systems)**: Finitely defined feasible sets $\mathcal{C} = \{x \mid c(x) \ge 0\}$, LICQ, Bouligand tangent cones (`posTangentConeAt`), regular normal cones (`Optimization.polarCone`), Moreau's cone decomposition (`Optimization.metricProj`), equivalence of Projected Dynamical Systems (PDS), minimum-norm First-Order Sweeping Processes (FOSwP), and Dynamic Complementarity Systems (DCS), mode index partitions ($\mathcal{S}, \mathcal{W}, \mathcal{I}$), and switching continuity/discontinuity properties.
- **Section III (FESD Discretization)**: Runge–Kutta discretization on `ButcherTableau`, cross-complementarity, interior mode-disjointness, boundary switch identification, LP KKT characterization of $\max(x, y)$, step-equilibration, all four cases of Table I, and the discrete FESD optimal control formulation.
- **Section IV (Applications)**: Example 1 (`ex:simple-pds`), complete proof of the three-section analytical trajectory on $[0, \tfrac{11\pi}{12} + \sqrt{3}]$ with terminal state $(-1, 0)$ (Section IV-A), and smoothness, nonconvexity, and global LICQ for the 6D collaborative planar manipulation constraint set (Section IV-B). The empirical `nosnoc`/IPOPT numerical simulation plots (Figures 2–3) are numerical experiments rather than mathematical theorems and are not formalized.
- **Statement discrepancies**: Localized statement, sign, interval-endpoint, and index-range discrepancies in the source preprint (Example 1 normal-cone sign, single-active-constraint / interval / sign issues in Proposition 2, and the `n = 1` intra-element cross-complementarity range in Proposition 3) are documented in [Formalization Notes](#formalization-notes) together with formal counterexamples under standard Lean axioms and sharp repaired theorems.

## Module Structure

All declarations live in `namespace Papers.arxiv_2404_05367` and are exported by `Papers/arxiv_2404_05367.lean`:

| Module | Contents | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Core constrained-set, cone, system, mode-partition, switching, and continuous OCP definitions | `feasibleSet`, `HasLICQAt`, `regularNormalCone`, `linearizedTangentCone`, `IsPDSTrajectory`, `IsMinNormFOSwPTrajectory`, `IsDCSTrajectory`, `mode_sets_partition`, `BecomesActiveAt`, `BecomesInactiveAt`, `ContinuousOCPFeasible` |
| `Equivalence.lean` | Moreau minimum-norm cone characterization, LICQ tangent/normal cones, and Proposition 1 | `eq_metricProj_iff_minNorm_sub_polarCone`, `posTangentConeAt_feasibleSet_eq_linearized`, `mem_regularNormalCone_feasibleSet_iff`, `unique_multiplier_of_hasLICQAt`, `pds_minNormFOSwP_dcs_equiv`, `prop1_systems_tfae` |
| `Switches.lean` | Proposition 2 (Parts 1–3), repaired Eq. (5), left-limit consequence, and multi-constraint counterexamples | `constraint_continuousOn`, `single_active_multiplier_eq`, `multiplier_not_continuousAt_of_becomesActive`, `multiplier_continuousAt_of_becomesInactive`, `left_limits_zero_at_switch`, `not_becomesInactiveAtLiteral_of_continuous`, `counterexample_prop2_part2_multiConstraint`, `counterexample_prop2_part3_multiConstraint`, `counterexample_eq5_missing_minus` |
| `FESD.lean` | RK discretization, cross-complementarity, Proposition 3 (+ `n = 2` counterexamples), step-equilibration, LP KKT for `max`, Table I, discrete OCP | `DiscreteRKFeasible`, `CrossComplementarityFull`, `crossComplementarityFull_iff_stageComp_and_disjoint`, `switch_identification_full`, `switch_identification_literal_ge_three`, `counterexample_prop3_n_eq_two_8a`, `counterexample_prop3_n_eq_two_8b`, `maxLPKKT_iff_eq_max`, `table1_entering`, `table1_leaving`, `table1_no_switch_boundary`, `table1_no_switch_interior`, `DiscreteFESDOCPFeasible` |
| `Examples.lean` | Example 1, Section IV-A 3-section analytical solution, and Section IV-B 6D nonconvex LICQ system | `ex1_tangentCone_boundary`, `ex1_regularNormalCone_boundary`, `ex1_literal_normalCone_sign_counterexample`, `ex1Sol_terminal`, `ex1Sol_isDCSTrajectory`, `ex1Sol_isPDSTrajectory`, `ex1Sol_becomesActive_t1`, `ex1Sol_becomesInactive_t2`, `coop_hasLICQAt`, `coop_not_convex` |

## Formalization Notes

This document records localized statement, sign, and index-range discrepancies identified in the compiled LaTeX source `cdc2024_fesd_pds.tex` of *Finite Elements with Switch Detection for Numerical Optimal Control of Projected Dynamical Systems* (`arXiv:2404.05367`, 2024). Each item is accompanied by a compiling counterexample and a sharp repaired theorem proved under standard Lean axioms in `namespace Papers.arxiv_2404_05367`.

---

### 1. Normal Cone Sign in Example 1 (`cdc2024_fesd_pds.tex:281`)

- **Source statement**: In Example 1 (`\label{ex:simple-pds}`, `cdc2024_fesd_pds.tex:278-287`), with $x \in \mathbb{R}^2$ and $\mathcal{C} = \{x \mid x_2 + 1 \ge 0\}$, the boundary normal cone at $x_2 + 1 = 0$ is stated as $\mathcal{N}_{\mathcal{C}}(x) = \{v \in \mathbb{R}^2 \mid (0, \lambda),\ \lambda \ge 0\}$.
- **Discrepancy**: Under the paper's Notation definition (`cdc2024_fesd_pds.tex:210`), $\mathcal{N}_{\mathcal{C}}(x) = \{v \in \mathbb{R}^2 \mid \langle v, d \rangle \le 0,\ \forall d \in \mathcal{T}_{\mathcal{C}}(x)\}$ with $\mathcal{T}_{\mathcal{C}}(x) = \{d \mid d_2 \ge 0\}$, so boundary normals must satisfy $v_2 \le 0$ (pointing outward): $\mathcal{N}_{\mathcal{C}}(x) = \{(0, -\lambda) \mid \lambda \ge 0\}$. Note that $-\mathcal{N}_{\mathcal{C}}(x) = \{(0, \lambda) \mid \lambda \ge 0\}$, which matches the DCS $\dot{x} = (x_2, -x_1 + \lambda)$, $\lambda \ge 0$ written at `cdc2024_fesd_pds.tex:284`.
- **Counterexample**: `Papers.arxiv_2404_05367.ex1_literal_normalCone_sign_counterexample` (`Examples.lean`) proves that at $x = (0, -1) \in \partial\mathcal{C}$, $(0, 1) \notin \mathcal{N}_{\mathcal{C}}(x)$.
- **Repair**: `Papers.arxiv_2404_05367.ex1_regularNormalCone_boundary` proves $\mathcal{N}_{\mathcal{C}}(x) = \{v \in \mathbb{R}^2 \mid v_1 = 0 \land v_2 \le 0\}$ for $x \in \mathcal{C}$ with $x_2 + 1 = 0$.

---

### 2. Single-Active-Constraint Scope, Closed-Right Interval, and Sign in Proposition 2 (`cdc2024_fesd_pds.tex:318, 320-349`)

Proposition 2 analyzes switching behavior of a general $n_c$-constraint DCS (3). Its proof states *"We treat a single switch at index $k$"* (`cdc2024_fesd_pds.tex:332`), implicitly assuming that constraint $k$ is the sole active constraint at $\hat{t}$. Four localized issues arise in the literal text:

### 2a. Closed-right interval in the definition of becoming inactive (`cdc2024_fesd_pds.tex:318`)

- **Source statement**: Constraint $k$ becomes inactive at $\hat{t}$ if for some $\varepsilon > 0$, $k \notin \mathcal{I}(x(t), \lambda(t))$ for $t \in [\hat{t} - \varepsilon, \hat{t})$ and $k \in \mathcal{I}(x(t), \lambda(t))$ for $t \in [\hat{t}, \hat{t} + \varepsilon)$.
- **Discrepancy**: Complementarity on $[\hat{t} - \varepsilon, \hat{t})$ forces $c_k(x(t)) = 0$ on $[\hat{t} - \varepsilon, \hat{t})$, so continuity of $t \mapsto c_k(x(t))$ implies $c_k(x(\hat{t})) = 0$, contradicting $c_k(x(\hat{t})) > 0$ required by $k \in \mathcal{I}(x(\hat{t}), \lambda(\hat{t}))$.
- **Counterexample**: `Papers.arxiv_2404_05367.not_becomesInactiveAtLiteral_of_continuous` (`Switches.lean`) proves that `BecomesInactiveAtLiteral` never holds for continuous $c_k \circ x$.
- **Repair**: `Papers.arxiv_2404_05367.BecomesInactiveAt` (`Defs.lean`) uses the open right interval $(\hat{t}, \hat{t} + \varepsilon)$.

### 2b. Missing minus sign in the closed-form multiplier formula (`cdc2024_fesd_pds.tex:340`)

- **Source statement**: Eq. (`eq:lambda-closed-form`) writes $\lambda_k = \max(0, (\nabla c_k^\top \nabla c_k)^{-1} \nabla c_k^\top f(x, u))$.
- **Discrepancy**: Differentiating $c_k(x(t)) = 0$ along $\dot{x} = f(x) + \nabla c_k(x) \lambda_k$ gives $\nabla c_k^\top f(x) + \|\nabla c_k\|^2 \lambda_k = 0$, so the closed-form formula requires a minus sign: $\lambda_k = \max(0, -(\nabla c_k^\top \nabla c_k)^{-1} \nabla c_k^\top f(x))$.
- **Counterexample**: `Papers.arxiv_2404_05367.counterexample_eq5_missing_minus` (`Switches.lean`) evaluates both expressions on Example 1 at $x = (\sqrt{3}, -1)$, where the active multiplier is $\lambda = \sqrt{3}$ while the unsigned expression evaluates to $0$.
- **Repair**: `Papers.arxiv_2404_05367.single_active_multiplier_eq` and `single_active_multiplier_eq_max` (`Switches.lean`) prove the signed formula.

### 2c. Multi-constraint counterexample to Proposition 2, Part 2 (`cdc2024_fesd_pds.tex:325`)

- **Source statement**: $\lambda_k(t)$ is discontinuous at $\hat{t} \in [0, T]$ if constraint $k$ becomes active at $\hat{t}$ and $f(x(\hat{t})) \notin \mathcal{T}_{\mathcal{C}}(x(\hat{t}))$.
- **Discrepancy**: With $n_c \ge 2$, a distinct constraint $j \neq k$ can remain strongly active at $\hat{t}$ (making $f(x(\hat{t})) \notin \mathcal{T}_{\mathcal{C}}(x(\hat{t}))$) while constraint $k$ touches the boundary tangentially with continuous multiplier $\lambda_k$.
- **Counterexample**: `Papers.arxiv_2404_05367.counterexample_prop2_part2_multiConstraint` (`Switches.lean`) constructs a $C^\infty$, closed, convex, globally LICQ system in $\mathbb{R}^3$ with $c_1(x) = x_1$, $c_2(x) = x_2$, $f(x) = (-1, -3(x_3 - 1)^2, 1)$, and exact PDS/DCS trajectory $x(t) = (0, \max(0, (1-t)^3), t)$, $\lambda(t) = (1, \max(0, 3(t-1)^2)\mathbf{1}_{t \ge 1})$ on $[0, 2]$. At $\hat{t} = 1$, constraint $k = 2$ becomes active and $f(x(1)) = (-1, 0, 1) \notin \mathcal{T}_{\mathcal{C}}(x(1))$, yet $\lambda_2$ is continuous at $\hat{t} = 1$.
- **Repair**: `Papers.arxiv_2404_05367.multiplier_not_continuousAt_of_becomesActive` (`Switches.lean`) proves discontinuity of $\lambda_k$ at $\hat{t}$ under the single-active-constraint assumption $\forall j \neq k,\ c_j(x(\hat{t})) > 0$.

### 2d. Multi-constraint counterexample to Proposition 2, Part 3 (`cdc2024_fesd_pds.tex:326`)

- **Source statement**: $\lambda_k(t)$ is continuous at $\hat{t} \in [0, T]$ if constraint $k$ becomes inactive at $\hat{t}$.
- **Discrepancy**: With $n_c \ge 2$, if another constraint $j \neq k$ with $\langle \nabla c_j, \nabla c_k \rangle > 0$ becomes active simultaneously at $\hat{t}$, it can instantaneously take over the normal reaction so that $\lambda_k(t)$ jumps discontinuously from a positive left limit to $0$.
- **Counterexample**: `Papers.arxiv_2404_05367.counterexample_prop2_part3_multiConstraint` (`Switches.lean`) constructs a $C^\infty$, closed, convex, globally LICQ system in $\mathbb{R}^2$ with $c_1(x) = x_1$, $c_2(x) = x_1 + x_2$, constant $f(x) = (-2, 1)$, and exact PDS/DCS trajectory $x(t) = (\tfrac{3}{2}(1-t), -\tfrac{3}{2}(1-t))$ on $[0, 1]$, $x(t) = (0, t - 1)$ on $[1, 2]$, with $\lambda(t) = (0, \tfrac{1}{2})$ on $[0, 1)$ and $\lambda(t) = (2, 0)$ on $[1, 2]$. At $\hat{t} = 1$, constraint $k = 2$ becomes inactive (`BecomesInactiveAt`), yet $\lambda_2$ jumps from $\tfrac{1}{2}$ to $0$ and is discontinuous at $\hat{t} = 1$.
- **Repair**: `Papers.arxiv_2404_05367.multiplier_continuousAt_of_becomesInactive` (`Switches.lean`) proves `lam tHat k = 0`, $\lim_{t \to \hat{t}^\pm} \lambda_k(t) = 0$, and continuity of $\lambda_k$ at $\hat{t}$ directly from the local DCS ODE on an unpunctured neighborhood of $\hat{t}$ under the single-active-constraint assumption $\forall j \neq k,\ c_j(x(\hat{t})) > 0$ (no extra `lam tHat k = 0` hypothesis is needed).

---

### 3. Index Range of Intra-Element Cross-Complementarity in Proposition 3 (`cdc2024_fesd_pds.tex:398, 406-430`)

- **Source statement**: Equations (7a–c) (`\label{eq:cross-complementarity}`, `cdc2024_fesd_pds.tex:391-398`) quantify all three cross-complementarity families over $n = 2, \dots, N_{\mathrm{fe}}$, and Proposition 3 (`\label{prop:switch-identification}`, `cdc2024_fesd_pds.tex:404-418`) claims (8a) and (8b) for every $n \in \{2, \dots, N_{\mathrm{fe}}\}$.
- **Discrepancy**: For $n = 2$ (where $n - 1 = 1$), the proof invokes intra-element cross-complementarity (7a) on finite element $n - 1 = 1$, which is omitted when (7a) is restricted to $n \in \{2, \dots, N_{\mathrm{fe}}\}$. When $n_s \ge 2$, both (8a) and (8b) fail at $n = 2$ even on full RK-feasible, chained, step-equilibrated FESD solutions. (In addition, the English paraphrase of (8b) at `cdc2024_fesd_pds.tex:416` duplicates the text of (8a), and the proof paragraphs at `cdc2024_fesd_pds.tex:422-429` swap the labels of (8a) and (8b).)
- **Counterexamples**: `Papers.arxiv_2404_05367.counterexample_prop3_n_eq_two_8a` and `counterexample_prop3_n_eq_two_8b` (`FESD.lean`) construct explicit 2-element, 2-stage Lobatto-IIIA (`c_2 = 1`, $h_1 = h_2 = 1$) solutions satisfying the RK stage equations (6a), stage complementarity (6b), finite-element chaining, literal cross-complementarity (7a–c) for $n = 2$, and step-equilibration, where (8a) and (8b) respectively fail at $n = 2$.
- **Repair**:
  - Under the literal `n ≥ 2` range (`CrossComplementarityFromTwo`), both (8a) and (8b) hold for all $n \in \{3, \dots, N_{\mathrm{fe}}\}$ (`Papers.arxiv_2404_05367.switch_identification_literal_ge_three`).
  - Including intra-element cross-complementarity (7a) for all $n \in \{1, \dots, N_{\mathrm{fe}}\}$ (`CrossComplementarityFull`) yields both (8a) and (8b) for every $n \in \{2, \dots, N_{\mathrm{fe}}\}$ (`Papers.arxiv_2404_05367.switch_identification_full`).

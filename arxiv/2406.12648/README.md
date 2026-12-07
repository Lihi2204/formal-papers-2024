# Mitigating Information Asymmetry in Two-Stage Contracts with Non-Myopic Agents

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies between the compiled source text of `main.tex` (`arXiv:2406.12648v2`) and the mathematically sound statements formalized in `Papers/arxiv_2406_12648/`. Every entry below cites the exact compiled location in `arXiv:2406.12648v2`, states the mathematical issue, and points to both a compiling Lean counterexample on genuine carriers satisfying all standing assumptions and the corresponding repaired Lean theorem.

---

### 1. Bregman Divergence Sign Convention (Section 2.1)

- **Source location**: `main.tex` (`arXiv:2406.12648v2`), Section 2.1, line 288.
- **Note**: The display defining the Bregman divergence writes
  $$D_\phi(x, y) = \phi(x) - \phi(y) - \phi'(y) \cdot (y - x)$$
  with $(y - x)$ instead of $(x - y)$. With $(y - x)$, for $\phi(x) = x^2$ at $(x, y) = (0, 1)$, $0 - 1 - 2(1 - 0) = -3 < 0$, contradicting the immediately following statement (line 292) that $D_\phi$ is non-negative when $\phi$ is convex, as well as the inequalities in Proposition 1 (eq. (11)) and Proposition 3 (eq. (17)), which use the standard sign $D_\phi(x, y) = \phi(x) - \phi(y) - \phi'(y) \cdot (x - y)$.
- **Lean counterexample**: `counterexample_bregmanSign` in [`Preliminaries.lean`](Papers/arxiv_2406_12648/Preliminaries.lean).
- **Amended definitions and theorems**: `bregmanDiv`, `bregmanDiv_nonneg`, and `bregmanDiv_pos` in [`Preliminaries.lean`](Papers/arxiv_2406_12648/Preliminaries.lean).

---

### 2. Stackelberg Equilibrium Attainment When $U = (0, \infty)$ (Section 2.2, Remark 1)

- **Source location**: `main.tex` (`arXiv:2406.12648v2`), Section 2.2, Remark 1 (lines 456–461).
- **Note**: Remark 1 states under standing Assumption 1 ($U \in \{\mathbb{R}, \mathbb{R}_+^*\}$ and $A \subseteq \mathbb{R}$ open) that continuity of $\rho$ and boundedness of $a \mapsto \rho(a) / a$ suffice for attainment of the supremum in eq. (7). When $U = (0, \infty)$, attainment can fail because $a \mapsto \rho(a) - \theta a \phi'(a)$ need not attain its supremum on $A$:
  - On $A = U = \Theta = (0, \infty)$ with $\phi(a) = a^2 / 2$ and $\rho(a) = -a$, $\rho$ is continuous and $\rho(a)/a = -1$ is bounded, yet for every $\theta > 0$ the objective $-a - \theta a^2$ approaches $0$ as $a \to 0^+$ without attaining $0$ on $(0, \infty)$.
  - Similarly, on $A = \mathbb{R}$, $U = \Theta = (0, \infty)$ with $\phi(a) = e^a$ and $\rho(a) = -a$, $\rho(a)/a = -1$ is bounded, yet $-a - \theta a e^a \to +\infty$ as $a \to -\infty$.
- **Lean counterexample**: `counterexample_rem1_pos_domain` in [`SingleStage.lean`](Papers/arxiv_2406_12648/SingleStage.lean).
- **Amended theorems**: `exists_isStackelbergEquilibrium_of_isBounded_div` and `exists_isStackelbergEquilibrium_of_linear_growth` in [`SingleStage.lean`](Papers/arxiv_2406_12648/SingleStage.lean) (when $A = \mathbb{R}$ and $U = \mathbb{R}$).

---

### 3. Continuous-Type Impossibility When $0 \in A$ (Section 3.1, Proposition 1)

- **Source location**: `main.tex` (`arXiv:2406.12648v2`), Section 3.1, Proposition 1 (lines 610–613; proof lines 667–668).
- **Note**: Proposition 1 states that when $\Theta = \mathbb{R}_+^*$ and $U = \mathbb{R}_+^*$, an incentive schedule $u_2 : A \to U$ induces truthful play if and only if it is constant. When $0 \in A$ (so the open convex domain $A$ contains negative actions, and the real-valued convex conjugate $\phi^\star$ decreases on $(0, \phi'(0))$ and increases on $(\phi'(0), \infty)$), non-constant schedules can induce truthful play:
  1. A **continuous, non-monotone** schedule can flatten at $\phi'(0)$: taking $A = \mathbb{R}$, $U = \Theta = (0, \infty)$, $\phi(a) = e^a$, $u_1 = 1$, and $u_2(a) = \exp(-\min(\max(a, 1), 2))$ satisfies all standing assumptions (`isContractSetting_exp`) and induces truthful play for every $\theta > 0$, yet $u_2(1) = e^{-1} \neq e^{-2} = u_2(2)$.
  2. A **discontinuous, monotone** step schedule can jump across the minimum of $\phi^\star$: taking $A = \mathbb{R}$, $U = \Theta = (0, \infty)$, $\phi(a) = e^a$, $u_1 = 1$, and $u_2(a) = e^{-1}$ for $a \le 0$ and $u_2(a) = c_+$ for $a > 0$ (where $c_+ \in (1, e)$ solves $c_+(\ln c_+ - 1) = -2e^{-1}$) satisfies `MonotoneOn u₂ univ` and induces truthful play for every $\theta > 0$, yet $u_2(0) \neq u_2(1)$.
- **Lean counterexamples**: `counterexample_prop1_zero_mem` and `counterexample_prop1_monotoneOn_discont` in [`HiddenSecondStage.lean`](Papers/arxiv_2406_12648/HiddenSecondStage.lean).
- **Amended statements**:
  - `inducesTruthfulPlay_iff_const_of_zero_notMem` in [`HiddenSecondStage.lean`](Papers/arxiv_2406_12648/HiddenSecondStage.lean): restores the full equivalence when $0 \notin A$ (for instance $A \subseteq (0, \infty)$), without assuming continuity or monotonicity of $u_2$.
  - `inducesTruthfulPlay_iff_const_of_monotoneOn` in [`HiddenSecondStage.lean`](Papers/arxiv_2406_12648/HiddenSecondStage.lean): restores the full equivalence even when $0 \in A$, provided $u_2$ is both monotone (`MonotoneOn c.u₂ A`) and continuous (`ContinuousOn c.u₂ A`) on $A$.

---

### 4. Two-Type Step-Contract Characterization: Negative Actions and Lower Threshold Boundary (Section 3.2, Proposition 2)

- **Source location**: `main.tex` (`arXiv:2406.12648v2`), Section 3.2, Proposition 2 (lines 677–705).
- **Note**: For $\Theta = \{\theta_L, \theta_H\}$ with $\theta_L < \theta_H$, $u_2(a_1) = u_L$ if $a_1 \ge t$ and $u_H$ otherwise, and $u_1 / \theta_H \le \phi'(t) \le u_1 / \theta_L$, Proposition 2 claims that when $u_L > u_H$ truthfulness is equivalent to eq. (12) (and when $u_H > u_L$, to eq. (13)). Two additional hypotheses are required:
  1. **Non-negativity of actions ($A \subseteq [0, \infty)$)**: When $A$ contains negative actions, $\phi^\star$ is not monotone on $U$, so $u_L > u_H$ does not ensure $\phi^\star(u_H / \theta_L) \le \phi^\star(u_L / \theta_L)$. For $A = U = \mathbb{R}$, $\phi(a) = a^2 / 2$, $\Theta = \{1, 2\}$, $u_1 = 2$, $t = 3/2$, $u_L = -1$, and $u_H = -5$, we have $u_H < u_L$ and eq. (12) holds ($-3 \le 1/8$), yet eq. (13) fails ($12 > 1/8$) as type $\theta_L = 1$ profitably deviates to $a_1 = 0$ to obtain $u_H = -5$.
  2. **Strict lower threshold ($u_1 / \theta_H < \phi'(t)$)**: Even when $A = U = (0, \infty)$ and $\phi(a) = a^2 / 2$, at the lower boundary $\phi'(t) = u_1 / \theta_H$ (i.e., $t = a_{\theta_H}(u_1)$), right-continuity of $u_2$ at $t$ gives $u_2(a_{\theta_H}(u_1)) = u_L$. Thus, for $\Theta = \{1, 2\}$, $u_1 = 2$, $t = 1$:
     - When $u_L = 4 > 1 = u_H$, truthfulness holds even though eq. (12) fails ($\phi^\star(2) - \phi^\star(1/2) = 15/8 > 0$).
     - When $u_L = 1 < 11/10 = u_H$, eq. (13) holds ($21/200 \le 1/2$), yet truthfulness fails because type $\theta_H = 2$ profitably deviates to $a_1 \in (0, 1)$ to obtain $u_H$.
- **Lean counterexamples**: `counterexample_prop2_neg_actions`, `counterexample_prop2_boundary`, and `counterexample_prop2_boundary_lt` in [`HiddenSecondStage.lean`](Papers/arxiv_2406_12648/HiddenSecondStage.lean).
- **Amended statements**:
  - `inducesTruthfulPlay_stepContract_iff` and `inducesTruthfulPlay_stepContract_iff_of_eq_low` in [`HiddenSecondStage.lean`](Papers/arxiv_2406_12648/HiddenSecondStage.lean): exact two-sided characterizations on arbitrary open convex $A$.
  - `inducesTruthfulPlay_stepContract_iff_of_gt`, `inducesTruthfulPlay_stepContract_iff_of_lt`, `inducesTruthfulPlay_stepContract_of_eq_low_of_gt`, and `not_inducesTruthfulPlay_stepContract_of_eq_low_of_lt` in [`HiddenSecondStage.lean`](Papers/arxiv_2406_12648/HiddenSecondStage.lean): sharp repaired characterizations when $A \subseteq [0, \infty)$.

---

### 5. Curve-Supported Adjustment Mechanism When the Consistency Curve Decreases (Section 4.1, Proposition 3)

- **Source location**: `main.tex` (`arXiv:2406.12648v2`), Section 4.1, Proposition 3 (lines 929–971).
- **Note**: Proposition 3 states that for $\Theta = U = \mathbb{R}_+^*$, differentiable $u_2 : A \to U$, consistency curve $c(a_1) = (\phi')^{-1}(\frac{u_2(a_1)}{u_1}\phi'(a_1))$, and $\pi(a_1, a_2) = f(a_1)$ if $a_2 = c(a_1)$ and $+\infty$ otherwise, $(u_2, \pi)$ induces truthful play iff $f$ is differentiable with $f'(a_1) = g'(a_1) - u_1 (\phi \circ c)'(a_1) / \phi'(a_1)$. While necessity holds unconditionally whenever $u_2$ is differentiable on $A$ (alongside differentiability of $c$ for the right-hand expression in eq. (16)), sufficiency requires in addition that $0 \le u_1 + u_2(a_1) c'(a_1)$ on all of $A$. In the sufficiency proof (line 966), the bound $\phi'(z) \ge \phi'(a_1)$ for $z \ge a_1$ (misprinted as $\phi(a_1)$) yields $\frac{(\phi \circ c)'(z)}{\phi'(z)} \le \frac{(\phi \circ c)'(z)}{\phi'(a_1)}$ only when $(\phi \circ c)'(z) \ge 0$, i.e., when $c$ is non-decreasing; when $c$ decreases, the exact condition ensuring non-negative slope of the deviation objective on $[a_1, \hat{a}_1]$ is $0 \le u_1 + u_2(z) c'(z)$ (which is also necessary whenever $c$ is differentiable). For $A = U = \Theta = (0, \infty)$, $\phi(a) = a^2 / 2$, $u_1 = 1$, $u_2(a) = a^{-2}$ (so $c(a) = a^{-1}$ and $u_1 + u_2(a) c'(a) = 1 - a^{-4} < 0$ on $(0, 1)$), and $f(a) = \frac{2}{3} a^{-3}$, the differential equation (16) holds identically ($f'(a) = -2 a^{-4}$), yet for $\theta = 1$ the deviation $(a_1, a_2) = (1/2, 2)$ yields cumulative utility $25/24 > 1/3$. Conversely, non-monotone curves satisfying $0 \le u_1 + u_2(a_1) c'(a_1)$ (such as $u_2(a_1) = (a_1 + 1)^{-2}$ on $(0, \infty)$, where $c(a_1) = a_1 (a_1 + 1)^{-2}$ decreases on $(1, \infty)$) still induce truthful play.
- **Lean counterexample**: `counterexample_prop3_decreasing` in [`AdjustmentMechanism.lean`](Papers/arxiv_2406_12648/AdjustmentMechanism.lean).
- **Amended statements**:
  - `hasDerivAt_of_inducesTruthfulAdjustedPlay_curve` in [`AdjustmentMechanism.lean`](Papers/arxiv_2406_12648/AdjustmentMechanism.lean): unconditional necessity of $f'(a_1) = u_2'(a_1) c(a_1)$ (and eq. (16) when $c$ is differentiable).
  - `inducesTruthfulAdjustedPlay_curve_iff_deriv` in [`AdjustmentMechanism.lean`](Papers/arxiv_2406_12648/AdjustmentMechanism.lean): sharp necessary and sufficient characterization via differentiability of $f$, eq. (16), and $0 \le u_1 + u_2(a_1) c'(a_1)$ on $A$.
  - `inducesTruthfulAdjustedPlay_curve_iff_deriv_of_monotoneOn` and `inducesTruthfulAdjustedPlay_curve_iff_deriv_of_monotoneOn_u₂` in [`AdjustmentMechanism.lean`](Papers/arxiv_2406_12648/AdjustmentMechanism.lean): corollaries recovering the pure ODE equivalence when $c$ (respectively $u_2$) is non-decreasing on $A$.

---

### 6. Consistency-Inducing Penalties Without Symmetry (Section 4.2, Proposition 4)

- **Source location**: `main.tex` (`arXiv:2406.12648v2`), Section 4.2, Proposition 4 (lines 1148–1180).
- **Note**: Proposition 4 omits the standing assumption $\Theta = \mathbb{R}_+^*$ (used at line 1179) and claims that if $\pi$ penalizes inconsistency (Definition 2) and $a_1 = a_{\hat{\theta}}(u_1)$, then $a_2 = c(a_1)$ maximizes the agent's second-stage cumulative utility across all $\theta \in \mathbb{R}_+^*$ if and only if $\pi(a_1, \hat{a}_2) = +\infty$ for all $\hat{a}_2 \neq c(a_1)$. In line 1177, the optimality condition
  $$\pi(a_1, \hat{a}_2) \ge \theta [\phi(a_2) - \phi(\hat{a}_2)] - u_2(a_1)(a_2 - \hat{a}_2)$$
  forces $\pi(a_1, \hat{a}_2) = +\infty$ as $\theta \to +\infty$ only when $\phi(\hat{a}_2) < \phi(a_2)$; when $\phi(a_2) \le \phi(\hat{a}_2)$, the first term is non-positive for all $\theta > 0$, so any finite penalty satisfying $\pi(a_1, \hat{a}_2) \ge u_2(a_1)(\hat{a}_2 - a_2)$ suffices. For $A = U = \Theta = (0, \infty)$, $\phi(a) = a^2 / 2$, $u_1 = 1$, $u_2 \equiv 1$ ($c(a_1) = a_1$), the asymmetric penalty $\pi(a_1, a_2) = 0$ if $a_2 = a_1$, $a_2 - a_1$ if $a_1 < a_2$, and $+\infty$ if $a_2 < a_1$ penalizes inconsistency and ensures $a_2 = c(a_1)$ maximizes cumulative utility for all $\theta > 0$, yet $\pi(1, 2) = 1 \neq +\infty$.
- **Lean counterexample**: `counterexample_prop4_asymmetric` in [`AdjustmentMechanism.lean`](Papers/arxiv_2406_12648/AdjustmentMechanism.lean).
- **Amended statements**:
  - `secondStageMax_iff_asymmetric_bound` and `secondStageMax_bestResponse_iff_asymmetric_bound` in [`AdjustmentMechanism.lean`](Papers/arxiv_2406_12648/AdjustmentMechanism.lean): exact asymmetric characterization across all $\theta \in (0, \infty)$.
  - `secondStageMax_iff_extreme_of_symmetric` and `secondStageMax_bestResponse_iff_extreme_of_symmetric` in [`AdjustmentMechanism.lean`](Papers/arxiv_2406_12648/AdjustmentMechanism.lean): recovers the extreme $0 / +\infty$ characterization when $A = \mathbb{R}$, $U = \Theta = (0, \infty)$, and $\pi$ is symmetric around $c(a_1)$ ($\pi(a_1, c(a_1) + d) = \pi(a_1, c(a_1) - d)$).

## Source & Attribution

- **Title**: *Mitigating Information Asymmetry in Two-Stage Contracts with Non-Myopic Agents*
- **Author(s)**: Munther A. Dahleh, Thibaut Horel, M. Umar B. Niazi
- **Copyright**: Copyright © 2024 Munther A. Dahleh, Thibaut Horel, M. Umar B. Niazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12648 (`arXiv:2406.12648v2`); arXiv cs.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This formalization covers all definitions, structural assumptions, lemmas, propositions, and remarks in Sections 2–4 of `arXiv:2406.12648v2`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s:

- **Section 2 (Problem Definition)**: Legendre–Fenchel conjugates on open real domains, Bregman divergences, standing assumptions on action/type spaces and cost functions (`IsContractSetting`), unique agent best-response homeomorphisms `U ≃ₜ A` and conjugate valuations (Lemma 1), complete-information Stackelberg equilibrium reduction (Lemma 2), equilibrium attainment on `A = U = ℝ` under linear growth or bounded `ρ(a)/a` together with a non-attainment counterexample for `U = (0, ∞)` (Remark 1), ex-ante expected principal utility under a prior measure (Remark 2), and two-stage contracts under incomplete information with truthful play (Definition 1).
- **Section 3 (Two-Stage Contract with Moral Hazard in the Second Stage)**:
  - **Continuous types (`Θ = U = (0, ∞)`)**: Bregman divergence equivalence for truthful play, sharp repaired impossibility theorems showing that truthful second-stage schedules `u₂` are constant when `0 ∉ A` or when `u₂` is monotone and continuous on `A`, and explicit Lean counterexamples (both continuous decreasing and discontinuous monotone step schedules) when `0 ∈ A` (Proposition 1).
  - **Discrete types (`Θ = {θ_L, θ_H}`)**: General two-sided threshold characterization for step schedules `u₂`, exact one-sided characterizations when `A ⊆ [0, ∞)` and `u₁ / θ_H < φ'(t) ≤ u₁ / θ_L`, lower-boundary behavior at `φ'(t) = u₁ / θ_H`, compiling counterexamples for negative actions and boundary cases (Proposition 2), and nonnegativity, strict positivity, and monotonicity of the Fenchel–Young upper bounds (Remark 3).
- **Section 4 (Two-Stage Contract with Adjustment Mechanism)**:
  - **Curve-supported adjustment functions**: Consistency curve `c(a₁) = (φ')⁻¹((u₂(a₁) / u₁) * φ'(a₁))`, unconditional necessity of the differential equation `f'(a₁) = g'(a₁) - u₁ * (φ ∘ c)'(a₁) / φ'(a₁)` for truthful play, sharp characterization adding `0 ≤ u₁ + u₂(a₁) c'(a₁)` (covering non-monotone truthful curves), monotone corollaries when `c` or `u₂` is non-decreasing on `A`, and an explicit decreasing-curve counterexample (Proposition 3).
  - **Inconsistency-penalizing mechanisms**: Definition of inconsistency penalization (Definition 2), exact asymmetric characterization of second-stage optimality over `θ ∈ (0, ∞)`, repaired extreme `0 / +∞` penalty characterization under symmetry around `c(a₁)` on `A = ℝ, U = (0, ∞)`, and an asymmetric finite-penalty counterexample (Proposition 4).

See `## Formalization Notes` for mathematical discrepancies identified in `arXiv:2406.12648v2`, together with their Lean counterexamples and amended formulations.

## Module Structure & Source Correspondence

| Module | Source Location (`arXiv:2406.12648v2`) | Main Contents |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2406_12648/Preliminaries.lean) | Section 2.1–2.2 (eq. (1), Assumption 1) | `phiExt`, `convexConj`, `bregmanDiv`, `IsContractSetting`, `derivHomeomorph` |
| [`SingleStage.lean`](Papers/arxiv_2406_12648/SingleStage.lean) | Section 2.2–2.3 (Lemma 1, Lemma 2, Remarks 1–2, Definition 1) | `bestResponseHomeomorph`, `isStackelbergEquilibrium_iff`, `TwoStageContract`, `InducesTruthfulPlay` |
| [`HiddenSecondStage.lean`](Papers/arxiv_2406_12648/HiddenSecondStage.lean) | Section 3.1–3.2 (Proposition 1, Proposition 2, Remark 3) | Continuous-type impossibility & counterexamples; two-type step-contract characterizations |
| [`AdjustmentMechanism.lean`](Papers/arxiv_2406_12648/AdjustmentMechanism.lean) | Section 4.1–4.2 (Proposition 3, Definition 2, Proposition 4) | `consistencyCurve`, `curvePenalty`, `PenalizesInconsistency`, `extremePenalty`, repairs & counterexamples |
| [`Examples.lean`](Papers/arxiv_2406_12648/Examples.lean) | Sections 2–4 | Non-degenerate quadratic and exponential cost contract instantiations |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2406_12648.Preliminaries Papers.arxiv_2406_12648.SingleStage Papers.arxiv_2406_12648.HiddenSecondStage Papers.arxiv_2406_12648.AdjustmentMechanism Papers.arxiv_2406_12648.Examples
lake exe axioms --module Papers.arxiv_2406_12648.Examples
```

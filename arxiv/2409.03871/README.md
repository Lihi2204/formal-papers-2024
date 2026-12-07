# Inferring Global Exponential Stability Properties using Lie-bracket Approximations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2409.03871v1` (*Inferring Global Exponential Stability Properties
using Lie-bracket Approximations (Extended Version)*, Marc Weber, Bahman Gharesifard, and Christian
Ebenbauer, 2024).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing the compiled source
`es-gpues-extended.tex` of `arXiv:2409.03871v1` (*Inferring Global Exponential Stability Properties
using Lie-bracket Approximations (Extended Version)*, Marc Weber, Bahman Gharesifard, and Christian
Ebenbauer, 2024-09-05). Each item cites the compiled paper location, describes the mathematical
discrepancy and its repair, and references the corresponding Lean counterexample proved on
`EuclideanSpace ℝ (Fin n)` carriers satisfying all standing assumptions of the paper under standard
Lean axioms.

---

### 1. Upper summation index in $Q_{V_2}$ (Assumption 4, Lemma 4, Lemma 7)

- **Source location**: Assumption 4 (definition of $Q_{V_2}$ in `src/assumptions/mixed.tex`, lines
  154–179), used in Lemma 4 (`src/lemmata/new-functional-expansion.tex`, lines 1–33) and Lemma 7
  (`src/lemmata/auxiliary-bounds-QV2.tex`, lines 4–18), in `arXiv:2409.03871v1`.
- **Note**: The definition of $Q_{V_2}(t_s, t_e)$ in Assumption 4 sums over $1 \le i < l$ and
  $0 \le j \le l$. In the third-order Chen–Fliess expansion of $x_{\omega_1}(t_1; t_0, x_0)$,
  integrating $\mathcal{L}_{f_j} f_i(\tau, x_{\omega_1}(\tau))$ by parts on $[t_s, \theta]$
  produces the time-partial remainder
  $\int_{t_s}^\tau \partial_1 \mathcal{L}_{f_j} f_i(\sigma, x_{\omega_1}(\sigma)) \, d\sigma$ for
  every control channel $i \in \{1, \dots, l\}$, including $i = l$. Restricting the outer sum to
  $1 \le i < l$ omits the $i = l$ summand (in particular, $Q_{V_2}$ vanishes identically when
  $l = 1$), so the functional-expansion identity of Lemma 4 does not hold when $\partial_1
  \mathcal{L}_{f_j} f_l \neq 0$. Summing over $1 \le i \le l$ and $0 \le j \le l$ gives $l(l + 1)$
  summands and the bound $\frac{2}{3} \pi^2 l(l + 1) L \Lambda_1 \|x_0\| \omega_1^{p' - 1} T_1$.
- **Lean counterexample**:
  `Papers.arxiv_2409_03871.counterexample_functional_expansion_verbatim_QV2`
  (`Papers/arxiv_2409_03871/ExpansionErrata.lean`) constructs a system on `EuclideanSpace ℝ (Fin 3)`
  with $l = 1$, $p_1 = 1/2$, $u_1(s) = \sin s$, $f_0(x) = (0, x_0, 0)$, and
  $f_1(t, x) = (0, 0, \cos(t) x_1)$ satisfying `AssumptionUi`, `AssumptionFiWith` ($L = 1$),
  `AssumptionPi`, `HasSubQuadraticTriplePowers`, and `AssumptionFunctionalExpansion` on
  $[0, 2\pi]$ ($\omega_1 = 1$, $\Lambda_1 = 10$), for which the verbatim identity with
  `termRT1Verbatim` fails.
- **Formalized statement**: `Papers.arxiv_2409_03871.termQV2` and
  `Papers.arxiv_2409_03871.termRT1` (`Papers/arxiv_2409_03871/ExpansionDefs.lean`) sum over all
  $i \in \mathrm{Fin}\,l$ ($1 \le i \le l$), under which
  `Papers.arxiv_2409_03871.functional_expansion` (`Papers/arxiv_2409_03871/FunctionalExpansion.lean`)
  and `Papers.arxiv_2409_03871.norm_termQV2_le` (`Papers/arxiv_2409_03871/AuxiliaryBounds.lean`)
  hold (alongside `norm_termQV2Verbatim_le` for the truncated sum).

---

### 2. Third-order exponent triples with $p_i + p_j + p_m \ge 2$ (Lemma 14, Theorem 1, Theorem 2)

- **Source location**: Theorem 1 (definition of $p'''$ in `src/lemmata/trajectory-approximation.tex`,
  lines 1–49), Lemma 14 (`src/lemmata/auxiliary-bounds-R.tex`, lines 4–27), and Theorem 2
  (`src/lemmata/global-exponential-stability-result.tex`, lines 1–35), in `arXiv:2409.03871v1`.
- **Note**: Theorem 1 defines $p''' := \max_{(i, j, m) \in \mathcal{P}_2} (p_i + p_j + p_m)$ over
  the restricted set $\mathcal{P}_2 = \{(i, j, m) \in \{1, \dots, l\}^3 : p_i + p_j + p_m < 2\}$,
  so that $2 - p''' > 0$. However, the remainder $R(t_s, t_e)$ in Assumption 4 sums over all
  $1 \le i \le l$ and $0 \le j, m \le l$, and Assumptions 1–3 impose an interaction condition
  (Assumption 3) only on second-order pairs with $p_i + p_j > 1$, without a third-order condition
  on triples with $p_i + p_j + p_m \ge 2$ (compare Labar, *PhD Thesis*, 2019, Assumption 1.3).
  When $p_i \in [2/3, 1)$, triples with $p_i + p_j + p_m \ge 2$ can generate non-decaying or
  growing third-order Lie-bracket drift in `(S)` that is absent from `(LBS)`.
- **Lean counterexamples**: `Papers/arxiv_2409_03871/ExpansionErrata.lean` provides three
  counterexamples satisfying `AssumptionUi`, `AssumptionFiWith` ($L = 1$), and `AssumptionPi`:
  1. `Papers.arxiv_2409_03871.counterexample_thirdOrder_bounds_R`: on `EuclideanSpace ℝ (Fin 1)`
     with $l = 2$, $p = (3/4, 1/4)$ ($\mathcal{P}_2 \neq \emptyset$, $p''' = 7/4$), refutes the
     bound of Lemma 14.
  2. `Papers.arxiv_2409_03871.counterexample_thirdOrder_approximation`: on
     `EuclideanSpace ℝ (Fin 4)` with $l = 2$, $p = (3/4, 3/4)$, $u = (\cos, \cos(2\cdot))$, refutes
     finite-horizon trajectory approximation (Theorem 1).
  3. `Papers.arxiv_2409_03871.counterexample_thirdOrder_ges`: on `EuclideanSpace ℝ (Fin 4)` with
     Hurwitz drift $f_0(x) = -x$, where `(LBS)` is globally uniformly exponentially stable with
     $\bar{\alpha} = 1, \bar{\beta} = 1$, yet `(S)` has third-order drift growing as $\omega^{1/4}$
     and fails to be globally uniformly exponentially stable (Theorem 2).
- **Formalized statement**: `Papers.arxiv_2409_03871.ThirdOrderCondition`
  (`Papers/arxiv_2409_03871/Trajectories.lean`) requires $\mathcal{L}_{f_m} \mathcal{L}_{f_j} f_i =
  0$ whenever $p_i + p_j + p_m \ge 2$; it holds vacuously under
  `Papers.arxiv_2409_03871.HasSubQuadraticTriplePowers` ($p_i + p_j + p_m < 2$ for all $i, j, m$,
  including the standard choice $p_i = 1/2$). Both the general `ThirdOrderCondition` versions
  (`norm_termR_le_rpow_neg_pStar`, `trajectory_approximation`, `global_exponential_stability`) and
  the `HasSubQuadraticTriplePowers` specializations (`norm_termR_le`,
  `trajectory_approximation_subQuadratic`, `global_exponential_stability_subQuadratic`) are proved.

---

### 3. Channel-count scaling in the bound on $R_{L1}$ (Lemma 12)

- **Source location**: Lemma 12 (`src/lemmata/auxiliary-bounds-RL1.tex`, lines 3–15 and 95–125),
  in `arXiv:2409.03871v1`.
- **Note**: Two factors are dropped in Lemma 12:
  1. The penultimate inequality in the proof of Lemma 12 obtains
     $\pi (l + 1)^3 L^2 \Lambda_1 \|x_0\| \omega_1^{p'} (t_e - t_s)^2$ (summing $\binom{l}{2}$
     pairs against $(l + 1)$ trajectory-variation terms), and substituting
     $(t_e - t_s) \le T_1 = 2\pi \omega_1^{-1}$ into one factor of $(t_e - t_s)^2$ gives
     $2 \pi^2 (l + 1)^3 L^2 \Lambda_1 \|x_0\| \omega_1^{p' - 1} T_1$, whereas the final inequality
     writes $(l + 1)^2$ and the lemma statement drops an additional factor of $2$ to
     $\pi^2 (l + 1)^2$.
  2. For time-varying vector fields, $[f_i, f_j](t_s, x(t_s)) - [f_i, f_j](\theta, x(\theta))$ also
     includes the time variation $[f_i, f_j](t_s, x(t_s)) - [f_i, f_j](\theta, x(t_s))$, bounded
     via Assumption 2.4 by $2 L \|x(t_s)\| (\theta - t_s)$.
- **Lean counterexample**:
  `Papers.arxiv_2409_03871.counterexample_norm_termRL1_quadratic_in_l`
  (`Papers/arxiv_2409_03871/Errata.lean`) constructs an autonomous system on
  `EuclideanSpace ℝ (Fin 4)` with $L = 1$, $p_i = 1/2$, $l = 3 m$ ($m = 10000$), $\omega_1 = m^2$,
  $t_1 = \pi / \omega_1 \le T_1$, and $\Lambda_1 = 25$ satisfying all standing and
  functional-expansion assumptions, for which $\|R_{L1}(0, t_1)\|$ strictly exceeds
  $\pi^2 (l + 1)^2 L^2 \Lambda_1 \|x_0\| \omega_1^{p' - 1} T_1$.
- **Formalized statement**: `Papers.arxiv_2409_03871.norm_termRL1_le`
  (`Papers/arxiv_2409_03871/AuxiliaryBounds.lean`) establishes the cubic bound
  $\|R_{L1}(t_s, t_e)\| \le \pi^2 (l + 1)^3 \max(L, L^2) \Lambda_1 \|x_0\| \omega_1^{p' - 1} T_1$
  covering both time and state variation of $[f_i, f_j]$.

---

### 4. Small-Lipschitz regime $L \in (0, 1)$ and substitution in $R_{T1}$ and $\omega^\star$ (Lemma 13, Theorem 1)

- **Source location**: Lemma 13 (`src/lemmata/auxiliary-bounds-RT1.tex`, lines 3–20 and 73–89),
  Theorem 1 (definition of $\omega^\star$ in `src/lemmata/trajectory-approximation.tex`, lines
  38–47), and the proof of Theorem 1 (`src/sections/proofs/00--proofs.extended.tex`, lines
  154–179), in `arXiv:2409.03871v1`.
- **Note**: In the proofs of Lemma 13 and Theorem 1, bounds that are linear in $L$ (arising from
  $Q_{V_1}, Q_{V_2}, Q_1, I, Q_{1T}, H, R$) are majorized by $L^2$. When $L \in (0, 1)$, $L^2 < L$,
  so the $L^2$-scaled bounds underestimate the linear-$L$ terms. In addition, on $[t'_0, t_2]$ in
  the proof of Theorem 1, $\|x_{\omega_1}(t)\| \le \|\bar{x}(t)\| + \|x_{\omega_1}(t) - \bar{x}(t)\|
  \le (\bar{\Lambda} + D) \|x'_0\|$, so the trajectory growth factor in
  `AssumptionFunctionalExpansion` is $\Lambda_1 = \bar{\Lambda} + D$ (producing the ratio
  $(\bar{\Lambda} + D) / D$ rather than $\bar{\Lambda} / D$ in $\omega^\star$).
- **Lean counterexamples**: `Papers/arxiv_2409_03871/Errata.lean` provides two counterexamples on
  `EuclideanSpace ℝ (Fin 1)` with $l = 1$, $L = 10^{-5} \in (0, 1)$, $p_1 = 1/2$, $u_1(s) = \sin s$,
  $f_0 = 0$, and $f_1(x) = L x$:
  1. `Papers.arxiv_2409_03871.counterexample_small_L_termRT1`: refutes the $L^2$-scaled bound of
     Lemma 13 on $[0, \pi]$ at $\omega_1 = 1$.
  2. `Papers.arxiv_2409_03871.counterexample_small_L_omegaStarVerbatim`: shows
     `omegaStarVerbatim` evaluates to $1$ for $t_f = \pi$, $\bar{\Lambda} = 1$, $D = L$, while at
     $\omega = 2 > 1$ and $t = \pi / 2 \in [0, \pi]$,
     $\|x_2(\pi / 2) - \bar{x}(\pi / 2)\| > D \|x_0\|$.
- **Formalized statement**: `Papers.arxiv_2409_03871.norm_termRT1_le` uses $\max(L, L^2)$ and
  $(l + 1)^3$, and `Papers.arxiv_2409_03871.omegaStar`
  (`Papers/arxiv_2409_03871/Trajectories.lean`) uses $\max(L, 1)^2$, $(\bar{\Lambda} + D)/D$, and
  $10 t_f$, under which `trajectory_approximation_of_gt_omegaStar` holds for all $L > 0$.

---

### 5. Sub-unit pair residual $p_i + p_j < 1$ in the bound on $J_{ij}$ (Lemma 16)

- **Source location**: Lemma 16 (`src/lemmata/auxiliary-bounds-Jij.tex`, lines 4–14 and 49–65), in
  `arXiv:2409.03871v1`.
- **Note**: First, the displayed inequality on lines 8–13 omits the integral sign
  $\int_{t_s}^{t_e} \cdots \, d\theta$ on the right-hand side (leaving $\theta$ unbound). Second, in
  Case 3 ($p_i + p_j \in (0, 1)$), $\lim_{\omega \to \infty} \gamma_{ij}(\omega) = 0$, so the
  associated Lie-bracket term in `(LBS)` vanishes while the finite-frequency coefficient
  $\gamma_{ij}(\omega_1)$ can be nonzero of order $O(\omega_1^{p_i + p_j - 1})$. Consequently,
  $J_{ij}(\theta) = \gamma_{ij}(\omega_1) [f_i, f_j](\theta, x_{\omega_1}(\theta))$ scales with
  $\|x_{\omega_1}(\theta)\|$ rather than $\|x_{\omega_1}(\theta) - \bar{x}(\theta)\|$: in
  particular, at $\theta = t_0$ where $x_{\omega_1}(t_0) = \bar{x}(t_0) = x_0$, the trajectory
  difference vanishes whereas $J_{ij}(t_0)$ need not vanish.
- **Lean counterexample**: `Papers.arxiv_2409_03871.counterexample_termJij_sub_one`
  (`Papers/arxiv_2409_03871/Errata.lean`) constructs a system on `EuclideanSpace ℝ (Fin 2)` with
  $l = 2$, $p = (1/4, 1/4)$ ($p_1 + p_2 = 1/2 < 1$), $u = (\cos, \sin)$, $f_0 = 0$,
  $f_1(x) = (x_0, 0)$, and $f_2(x) = (0, x_0)$ satisfying all standing and functional-expansion
  assumptions ($L = 1$, $\omega_1 = 1$, $\Lambda_1 = 4$), giving a counterexample to both the
  pointwise inequality at $\theta = 0$ and the integrated inequality on $[0, 1/100]$.
- **Formalized statement**: `Papers.arxiv_2409_03871.norm_termJij_le_of_ge_one` and
  `Papers.arxiv_2409_03871.integral_norm_termJij_le_of_ge_one` prove the pure Lipschitz error
  bound when $p_i + p_j \ge 1$, while `Papers.arxiv_2409_03871.norm_termJij_le` and
  `Papers.arxiv_2409_03871.integral_norm_termJij_le`
  (`Papers/arxiv_2409_03871/AuxiliaryBounds.lean`) include the residual term
  $2\pi L \Lambda_1 \|x_0\| \omega_1^{p'' - 1}$ (absorbed into the $10 t_f$ coefficient of
  `omegaStar`).

---

### 6. Dither orientation and sign of $D$ in the adaptive-control example (Section III)

- **Source location**: Section III
  (`src/sections/simulation-example/00--simulation-example.extended.tex`, lines 35–60 and line 78),
  in `arXiv:2409.03871v1`.
- **Note**:
  1. For $f_1(x) = b k^{1/2} |x| \sin(\log(\frac{1}{2} x^2))$ and
     $f_2(x) = b k^{1/2} |x| \cos(\log(\frac{1}{2} x^2))$, the Lie bracket under the paper's
     convention $[f_1, f_2] = \mathcal{L}_{f_1} f_2 - \mathcal{L}_{f_2} f_1$ evaluates to
     $[f_1, f_2](x) = -2 b^2 k x$. With the printed dither assignment $u_1(s) = \sin s$ and
     $u_2(s) = \cos s$, the iterated integral defining $\gamma_{12}$ evaluates to
     $\gamma_{12} = \frac{1}{2\pi} \int_0^{2\pi} \cos\theta (1 - \cos\theta) \, d\theta = -\frac{1}{2}$,
     so the Lie-bracket drift is $\gamma_{12} [f_1, f_2](x) = +b^2 k x$ and `(LBS)` is
     $\dot{\bar{x}} = (a + b^2 k) \bar{x}$ rather than $\dot{\bar{x}} = (a - b^2 k) \bar{x}$ in the
     Section III `(LBS)` equation (which diverges for the numerical parameters $a = 2, b = -3,
     k = 1/2$, giving $(13/2) \bar{x}$). Swapping the dithers to $(u_1, u_2) = (\cos, \sin)$ flips
     $\gamma_{12}$ to $+\frac{1}{2}$ and yields $\dot{\bar{x}} = (a - b^2 k) \bar{x}$.
     (Note also that line 58 of `00--simulation-example.extended.tex` prints $\bar{x}(t) =
     (a - b^2 k)\bar{x}(t)$ with the overdot omitted on the left-hand side.)
  2. Line 78 writes $D = \frac{1}{2}(e^{-\bar{\beta} t_f} - 1)$ to satisfy
     $\bar{\alpha} e^{-\bar{\beta} t_f} + D \in (0, 1)$ with $\bar{\alpha} = 1$, $\bar{\beta} > 0$,
     and $t_f > 0$; since $e^{-\bar{\beta} t_f} < 1$, that expression is negative, whereas
     $D = \frac{1}{2}(1 - e^{-\bar{\beta} t_f}) > 0$ gives
     $e^{-\bar{\beta} t_f} + D = \frac{1}{2}(1 + e^{-\bar{\beta} t_f}) \in (0, 1)$.
- **Lean counterexample**:
  `Papers.arxiv_2409_03871.counterexample_simulation_example_verbatim_dithers`
  (`Papers/arxiv_2409_03871/Errata.lean`) verifies that `(exampleVectorField 2 (-3) (1/2),
  exampleInputVerbatim, examplePowers)` satisfies `AssumptionUi`, `AssumptionFiWith` ($L = 2838$),
  and `AssumptionPi`, yet its `lbsVectorField` equals $(13/2) x$, its `lbsTrajectory` grows by
  $e^{13/2} > 1$ over $[0, 1]$, and $\frac{1}{2}(e^{-(5/2)} - 1) < 0$.
- **Formalized statement**: `Papers.arxiv_2409_03871.exampleInputRepaired` sets
  $(u_1, u_2) = (\cos, \sin)$, for which `lbsVectorField_exampleRepaired` proves
  $\dot{\bar{x}} = (a - b^2 k) \bar{x}$ (`Papers/arxiv_2409_03871/SimulationExample.lean`), and
  `global_exponential_stability_exampleRepaired`, `frequency_adaptation_exampleRepaired`,
  `trajectory_approximation_example_numerical`, `global_exponential_stability_example_numerical`,
  and `frequency_adaptation_example_numerical` (`Papers/arxiv_2409_03871/FrequencyAdaptation.lean`)
  use $D = \frac{1}{2}(1 - e^{-\bar{\beta} t_f}) > 0$.

## Source & Attribution

- **Title**: *Inferring Global Exponential Stability Properties using Lie-bracket Approximations*
- **Author(s)**: Marc Weber, Bahman Gharesifard, Christian Ebenbauer
- **Copyright**: Copyright © 2024 Marc Weber, Bahman Gharesifard, Christian Ebenbauer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03871 (`arXiv:2409.03871v1`, `es-gpues-extended.tex`, submitted 2024-09-05); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2409_03871/` reside inside `namespace Papers.arxiv_2409_03871`
and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero custom axioms, zero megatheorems, and zero assumed open conjectures:

- Every compiled assumption (Assumptions 1–4), functional-expansion identity (Lemma 4), auxiliary
  bound (Lemmas 5–16), Lipschitz bound for the non-$C^1$ adaptive-control vector fields
  (Lemmas 17–19), and main stability/adaptation result (Theorems 1–2, Lemma 3) of
  `es-gpues-extended.tex` (`arXiv:2409.03871v1`) is formalized.
- Six statement discrepancies in `arXiv:2409.03871v1` — the upper summation limit $1 \le i \le l$ in
  $Q_{V_2}$, the third-order non-resonance condition (`ThirdOrderCondition`, automatic when
  $p_i + p_j + p_m < 2$ as in $p_i = 1/2$), the cubic $(l + 1)^3$ channel factor in $R_{L1}$, the
  $\max(L, 1)^2$ factor for $L \in (0, 1)$ and $\Lambda_1 = \bar{\Lambda} + D$ substitution in
  $R_{T1}$ and $\omega^\star$, the $O(\omega_1^{p'' - 1})$ sub-unit pair residual in $J_{ij}$, and
  the dither orientation $(u_1, u_2) = (\cos, \sin)$ and positive tolerance
  $D = \frac{1}{2}(1 - e^{-\bar{\beta} t_f})$ in the Section III example — are documented with
  compiling counterexamples on `EuclideanSpace ℝ (Fin n)` in `## Formalization Notes`.

## Shared Mathematical Carriers

- **Euclidean state space**: `EuclideanSpace ℝ (Fin n)` (`Mathlib.Analysis.InnerProductSpace.PiL2`).
- **Periodicity, Lipschitz regularity, and Rademacher differentiability**: `Function.Periodic`,
  `LipschitzWith`, `LipschitzWith.ae_differentiableAt`, and
  `LipschitzWith.integral_lineDeriv_mul_eq` (`Mathlib.Analysis.Calculus.Rademacher`), paired with
  spatial Friedrichs mollifiers via `ContDiffBump` (`Mathlib.Analysis.Calculus.BumpFunction.Convolution`).
- **Carathéodory ODEs, $L^1$ Grönwall inequalities, and piecewise Lipschitz gluing**:
  `ODE.IsCaratheodoryLipschitzOn`, `ODE.le_mul_exp_integral_of_le_add_integral_mul_l1`,
  `ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right`
  (`PaperLib.Analysis.ODE.Caratheodory`), and
  `ODE.lipschitzWith_of_locallyFinite_hasDerivAt_bound`
  (`PaperLib.Analysis.ODE.PiecewiseGluing`).

## Module Guide

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2409_03871/Defs.lean` | Dither period $T = 2\pi/\omega$, interaction coefficients $\gamma_{ij}(\omega)$, time partial $\partial_1 g$, essential spatial Lie derivative $\mathcal{L}_g h$ along `𝓝 x ⊓ ae volume`, Lie bracket $[g, h]$, system vector fields `(S)` and `(LBS)`, and standing assumptions `AssumptionUi`, `AssumptionFiWith`, `AssumptionFi`, `AssumptionPi`. |
| `Papers/arxiv_2409_03871/Trajectories.lean` | Global Carathéodory trajectories `esTrajectory` and `lbsTrajectory` on $\mathbb{R}$, existence/uniqueness (`existsUnique_esTrajectory`, `existsUnique_lbsTrajectory`), cocycle/equilibrium properties, exponent aggregations $p', p'', p''', p^\star$, `HasSubQuadraticTriplePowers`, `ThirdOrderCondition`, `omegaStar`, and `omegaStarVerbatim`. |
| `Papers/arxiv_2409_03871/ExpansionDefs.lean` | `AssumptionFunctionalExpansion`, period grid `periodCount` and `gridTime`, scaled inputs and iterated integrals `scaledInput`, `singleIntegral`, `doubleIntegral`, full-period identities, and functional-expansion terms `termR`, `termQV1`, `termQV2`, `termQV2Verbatim`, `termQ1`, `termQ1T`, `termH`, `termI`, `termRL1`, `termRT1`, `termRT1Verbatim`, `termJ0`, `termJij`. |
| `Papers/arxiv_2409_03871/FunctionalExpansion.lean` | Mollified Carathéodory chain rule along global `(S)` trajectories, iterated-integral product identity $V_{ij} + V_{ji} = V_i V_j$, single-step Chen–Fliess expansion, and multi-period `functional_expansion` (Lemma 4). |
| `Papers/arxiv_2409_03871/AuxiliaryBounds.lean` | Auxiliary bounds on $v_i, V_i, V_{ij}$ (Lemma 5), remainder bounds on $Q_{V_1}, Q_{V_2}, Q_{1T}, Q_1, H, I, R_{L1}, R_{T1}, R$ (Lemmas 6–14), and comparison bounds on $J_0, J_{ij}$ (Lemmas 15–16). |
| `Papers/arxiv_2409_03871/SimulationExample.lean` | Scalar non-$C^1$ vector fields $f_1(x) = b k^{1/2} \lvert x \rvert \sin(\log(\frac{1}{2} x^2))$, $f_2(x) = b k^{1/2} \lvert x \rvert \cos(\log(\frac{1}{2} x^2))$, global Lipschitz bounds up to third-order Lie derivatives (Lemmas 17–19), numerical bound $L \le 2838$ for $(a, b, k) = (2, -3, 1/2)$, and `(LBS)` trajectory synthesis. |
| `Papers/arxiv_2409_03871/MainResults.lean` | Finite-horizon trajectory approximation (`trajectory_approximation_of_gt_omegaStar`, `trajectory_approximation`, `trajectory_approximation_subQuadratic`, Theorem 1) and global uniform exponential stability transfer (`gesAlpha`, `gesBeta`, `global_exponential_stability_explicit`, `global_exponential_stability`, `global_exponential_stability_subQuadratic`, Theorem 2). |
| `Papers/arxiv_2409_03871/FrequencyAdaptation.lean` | Sampled-data coupled quadratic-integrator system `(adaptiveState, adaptiveFreq)`, global existence/uniqueness (`isAdaptiveSolution_adaptive`, `eqOn_adaptive_of_isAdaptiveSolution`), global state convergence and frequency convergence (`frequency_adaptation`, Lemma 3), and end-to-end instantiations on the Section III non-$C^1$ system. |
| `Papers/arxiv_2409_03871/ExpansionErrata.lean` | Counterexamples on `EuclideanSpace ℝ (Fin n)` for the truncated $Q_{V_2}$ summation and omitted third-order power condition (`counterexample_functional_expansion_verbatim_QV2`, `counterexample_thirdOrder_bounds_R`, `counterexample_thirdOrder_approximation`, `counterexample_thirdOrder_ges`). |
| `Papers/arxiv_2409_03871/Errata.lean` | Counterexamples on `EuclideanSpace ℝ (Fin n)` for quadratic $(l+1)^2$ scaling in $R_{L1}$, small-$L$ scaling in $R_{T1}$ and $\omega^\star$, sub-unit pair scaling in $J_{ij}$, and verbatim dither orientation / negative $D$ in Section III (`counterexample_norm_termRL1_quadratic_in_l`, `counterexample_small_L_termRT1`, `counterexample_small_L_omegaStarVerbatim`, `counterexample_termJij_sub_one`, `counterexample_simulation_example_verbatim_dithers`). |
| `Papers/arxiv_2409_03871.lean` | Top-level umbrella module re-exporting all modules of the formalization. |

## Source-to-Lean Correspondence

| Compiled Source Item | Paper Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Systems `(S)` and `(LBS)`, period $T$, $\gamma_{ij}(\omega)$ | Section I | `esVectorField`, `lbsVectorField`, `ditherPeriod`, `gammaCoeff`, `esTrajectory`, `lbsTrajectory` |
| Assumption 1 (Conditions on $u_i$) | Section II, Assumption 1 | `AssumptionUi` |
| Assumption 2 (Conditions on $f_i$) | Section II, Assumption 2 | `AssumptionFiWith`, `AssumptionFi` |
| Assumption 3 (Interaction condition) | Section II, Assumption 3 | `AssumptionPi` |
| Theorem 1 (Finite-horizon trajectory approximation) | Section II, Theorem 1 | `trajectory_approximation_of_gt_omegaStar`, `trajectory_approximation`, `trajectory_approximation_subQuadratic` |
| Theorem 2 (Global uniform exponential stability) | Section II, Theorem 2 | `global_exponential_stability_explicit`, `global_exponential_stability`, `global_exponential_stability_subQuadratic` |
| Lemma 3 (Global convergence with frequency adaptation) | Section II, Lemma 3 | `IsAdaptiveSolution`, `isAdaptiveSolution_adaptive`, `eqOn_adaptive_of_isAdaptiveSolution`, `hasDerivAt_adaptiveFreq`, `frequency_adaptation` |
| Section III adaptive-control example ($L \le 2838$) | Section III | `assumptionFiWith_example_numerical`, `lbsTrajectory_exampleRepaired`, `global_exponential_stability_exampleRepaired`, `frequency_adaptation_exampleRepaired` |
| Assumption 4 (Functional-expansion setup & terms) | Appendix A, Assumption 4 | `AssumptionFunctionalExpansion`, `scaledInput`, `singleIntegral`, `doubleIntegral`, `termR`, `termRT1`, `termQV1`, `termQV2`, `termQ1`, `termQ1T`, `termH`, `termI`, `termRL1` |
| Lemma 4 (Functional expansion of `(S)`) | Appendix A, Lemma 4 | `functional_expansion` |
| Lemma 5 (Auxiliary bounds on $v_i, V_i, V_{ij}$) | Appendix A, Lemma 5 | `abs_scaledInput_le`, `abs_singleIntegral_le`, `abs_doubleIntegral_le` |
| Lemmas 6–14 (Bounds on $Q_{V_1}, Q_{V_2}, Q_{1T}, Q_1, H, I, R_{L1}, R_{T1}, R$) | Appendix A, Lemmas 6–14 | `norm_termQV1_le`, `norm_termQV2_le`, `norm_termQ1T_le`, `norm_termQ1_le`, `norm_termH_le`, `norm_termI_le`, `norm_termRL1_le`, `norm_termRT1_le`, `norm_termR_le`, `norm_termR_le_rpow_neg_pStar` |
| Lemmas 15–16 (Bounds on $J_0$ and $J_{ij}$) | Appendix A, Lemmas 15–16 | `norm_termJ0_le`, `integral_norm_termJ0_le`, `norm_termJij_le_of_ge_one`, `integral_norm_termJij_le_of_ge_one`, `norm_termJij_le`, `integral_norm_termJij_le` |
| Lemmas 17–19 (Lipschitz properties I–III) | Appendix A, Lemmas 17–19 | `norm_exampleVectorField_sub_le`, `norm_lieDeriv_exampleVectorField_sub_le`, `norm_lieDeriv2_exampleVectorField_sub_le` |

# Formalization of `arXiv:2405.04301` — Classification of Solutions to the Isotropic Horospherical $p$-Minkowski Problem in Hyperbolic Plane

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haizhong Li and Yao Wan, *"Classification of solutions to the isotropic horospherical $p$-Minkowski problem in hyperbolic plane"* (`arXiv:2405.04301`, *Journal of Mathematical Physics*, DOI: `https://doi.org/10.1063/5.0264813`).

**Scope and Axioms**: Every compiled definition, problem, lemma, proposition, theorem, corollary, remark, and figure regime in `main.tex` is formalized in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero conjecture axioms. Two localized secondary statement discrepancies (Theorem 1.1(4) Equation `(1.3)` and Proposition 6.12) are witnessed by counterexamples proved under standard Lean axioms and sharply repaired in [Formalization Notes](#formalization-notes); all main results of the paper (Theorems 1.1(1)–(3), 1.2, 1.3, 1.4, and Figures 1–2) hold without modification.

---

## Source & Attribution

- **Title**: *Classification of solutions to the isotropic horospherical p-Minkowski problem in hyperbolic plane*
- **Author(s)**: Haizhong Li, Yao Wan
- **Copyright**: Copyright © 2024 Haizhong Li, Yao Wan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04301 (`arXiv:2405.04301v1`); DOI: https://doi.org/10.1063/5.0264813; Journal of Mathematical Physics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Canonical Geometry & Module Structure

Planar horospherical convex geometry in the hyperboloid model $\mathbb{H}^2$ is built on `TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` and `TauCeti.Hyperboloid.hyperboloid` (`IsHConvex`, `IsHConvexBody`, `horoExpSupport`, `ConvexBody.planarUnitVec`) via `PaperLib.Geometry.Hyperbolic.PlanarHorospherical` (`namespace Hyperboloid`):
- Differential operators `planarHoroCurvOp` ($A[\varphi]$) and `planarHoroRadCosh` ($\cosh r$), and the admissibility mixin `IsPlanarHoroSupportFun φ` ($C^2$, $2\pi$-periodic, $\varphi > 0$, $A[\varphi] > 0$).
- Curve and body reconstruction `planarHoroCurveVec`, `planarHoroCurve`, and `planarHoroBody φ`, with `isHConvexBody_planarHoroBody`, `horoExpSupport_planarHoroBody`, and `horoExpSupport_range_planarHoroCurve`.
- Geodesic ball profiles `planarGeodesicBallSupport` with `planarHoroBody_eq_closedBall_iff`, rotational symmetry `planarHyperboloidRot` with exact periodicity equivalences, and the planar hyperbolic Heintze–Karcher inequality and rigidity theorems.

All paper declarations live in `namespace Papers.arxiv_2405_04301` across 12 submodules and the umbrella module [Papers/arxiv_2405_04301.lean](Papers/arxiv_2405_04301/):

| Module | Mathematical Content |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2405_04301/Defs.lean) | `IsHoroMinkowskiSol`, `IsWeightedHoroMinkowskiSol`, $C^2 \leftrightarrow C^\infty$ bootstrap, constant-ODE roots, bifurcation thresholds $\gamma_0, \gamma_p, \gamma_{p,l}, \gamma_{p,q,l}$, Remark 1.5 |
| [EnergyWell.lean](Papers/arxiv_2405_04301/EnergyWell.lean) | Half-angle reduction $u(\tau) = \sqrt{\varphi(2\tau)}$, first integrals, strict convexity, critical point $u_\gamma$, turning points $u_- < u_\gamma < u_+$, Lemma 2.1 |
| [EuclideanPeriod.lean](Papers/arxiv_2405_04301/EuclideanPeriod.lean) | Euclidean period functions $\hat{\Theta}_p, \hat{\Theta}_{p,q}$ and kernels $\hat{J}_p, \hat{J}_{p,q}$, Propositions 4.5 and 6.11 |
| [PeriodFunction.lean](Papers/arxiv_2405_04301/PeriodFunction.lean) | Hyperbolic period domains ($D_1, \bar{D}_1, D_2$), $\Theta_p, \Theta_p[\cdot,\cdot], \Theta_p\{\cdot,\cdot\}, \Theta_{p,q}, \Theta_{p,q}\{\cdot,\cdot\}$, reparameterizations, Lemmas 3.2 and 6.4 |
| [AndrewsMonotonicity.lean](Papers/arxiv_2405_04301/AndrewsMonotonicity.lean) | Radial derivative sign analysis of $\hat{J}_p, \hat{J}_{p,q}$, Proposition 4.6, sign-swap symmetry $\hat{\Theta}_{p,q} = \hat{\Theta}_{-q,-p}$, counterexample & sharp repair of Proposition 6.12 |
| [Rigidity.lean](Papers/arxiv_2405_04301/Rigidity.lean) | Lemma 6.1 (Heintze–Karcher rigidity), Theorem 1.3(i), Theorem 1.1(1)–(3), counterexamples & sharp repair of Theorem 1.1(4) Eq. (1.3) |
| [Monotonicity.lean](Papers/arxiv_2405_04301/Monotonicity.lean) | Monotonicity in $p$, $q$, and $\alpha$ (Lemma 4.1, Theorems 4.2, 4.4, 6.6, 6.8, 6.10, Lemmas 6.7, 6.9, Corollaries 4.3, 4.7, 6.13) |
| [PeriodContinuity.lean](Papers/arxiv_2405_04301/PeriodContinuity.lean) | Joint continuity of $\Theta_{p,q}\{\cdot,\cdot\}$, $\Theta_{p,q}$, $\Theta_p\{\cdot,\cdot\}$, $\Theta_p$, and one-variable slices |
| [BraceAsymptotics.lean](Papers/arxiv_2405_04301/BraceAsymptotics.lean) | Asymptotic limits of $\Theta_{p,q}\{\alpha, r\}$ and $\Theta_p\{\alpha, r\}$ as $p \to -\infty$, $q \to +\infty$, $r \to 1^+$, and $r \to +\infty$ |
| [Asymptotics.lean](Papers/arxiv_2405_04301/Asymptotics.lean) | Asymptotic limits of $\Theta_{p,q}(\gamma, E)$ and $\Theta_p(\gamma, E)$ as $\gamma \to 0^+$, $E \to +\infty$, $E \to (\bar{E}_\gamma^*)^+$, bundled Theorems 3.1 and 6.3 |
| [PeriodicQuadrature.lean](Papers/arxiv_2405_04301/PeriodicQuadrature.lean) | Forward critical-point period quantization and inverse-quadrature periodic solution construction (Lemmas 2.2 and 6.2) |
| [Classification.lean](Papers/arxiv_2405_04301/Classification.lean) | Geometric reconstruction (Problems 1.1 and 1.2), Theorems 1.2, 1.3, 1.4 ($j$-fold symmetric $h$-convex curves/bodies), Figures 1 and 2, non-vacuity witnesses |

---

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2405_04301`) | Notes |
| :--- | :--- | :--- |
| Problem 1.1, Eq. `(1.1)` (`L154–176`) | `IsHoroMinkowskiSol`, `prob_1_1_isotropic_sol_iff` | Isotropic $n=1, f \equiv \gamma$ geometry & ODE equivalence |
| Theorem 1.1(1)–(3), Eq. `(1.2)` (`L179–190`) | `theorem_1_1_one`, `theorem_1_1_two`, `theorem_1_1_three` | Unconditional $p > -1$ classifications |
| Theorem 1.1(4), Eq. `(1.3)` (`L191–197`) | `not_isHoroMinkowskiSol_eq_1_3_of_ne_zero`, `theorem_1_1_four_repaired`, `infinite_isHoroMinkowskiSol_neg_one` | Disproved as written (`\beta = \sqrt{1+2\gamma-\alpha^2}`); repaired to `\beta = \sqrt{1+2\gamma+\alpha^2}` ([Formalization Notes](#formalization-notes)) |
| Theorem 1.2 (`L200–214`, `§5 L711–733`) | `theorem_1_2_i`, `theorem_1_2_ii`, `multiplicity_of_lt_neg_seven`, `theorem_1_2_iii`, `theorem_1_2` | Uniqueness ($-7 \le p < -1$) & $j$-fold symmetric multiplicity ($p < -7$) |
| Figure 1 (`L216–249`) | `fig_1_classification` | Full $(p, \gamma)$-plane solution-count partition for $\gamma > 0$ |
| Problem 1.2, Eq. `(1.4)` (`L259–276`) | `IsWeightedHoroMinkowskiSol`, `prob_1_3_isotropic_sol_iff`, `geom_reconstruction_of_weightedSol` | Isotropic $q$-weighted $n=1, f \equiv \gamma$ equivalence |
| Theorem 1.3 (`L278–288`, `§6.1 L741–770`, `§6.4 L1130–1140`) | `theorem_1_3_i`, `theorem_1_3_ii`, `theorem_1_3` | Uniqueness on $p \ge -1, q \le 1, (p,q)\ne(-1,1)$ and $p < -1, q \ge 1, q - p \le 8$ |
| Theorem 1.4, Eq. `(1.5)` (`L291–301`, `§6.4 L1144–1153`) | `gammaThresholdPQL`, `gammaThresholdPQL_eq_weightedConstLHS`, `theorem_1_4` | $\ge l+1$ solutions & $j$-fold symmetric $h$-convex curves and bodies |
| Figure 2 (`L303–325`) | `fig_2_weighted_dichotomy` | $(p, q)$-plane uniqueness vs. non-uniqueness dichotomy |
| Remark 1.5 (`L327–329`) | `remark_1_5`, `uThresholdPQL`, `uThresholdPQL_spec` | Well-posedness of $u_\gamma$ and $\gamma_{p,q,l}$ |
| Lemma 2.1 (`L382–386`) | `lemma_2_1`, `lemma_2_1_weighted` | Turning-point monotonicity and limits as $E \to \infty$ |
| Lemma 2.2 (`L405–411`) | `lemma_2_2_i`, `lemma_2_2_ii`, `lemma_2_2` | Period bounds & minimal-period solution correspondence |
| Theorem 3.1, Eqs. `(3.1)–(3.9)` (`L468–497`) | `theorem_3_1`, `continuousOn_periodThetaP`, `continuousOn_periodThetaPBrace`, `BraceAsymptotics`, `Asymptotics` | Continuity and all 9 boundary/asymptotic limits of $\Theta_p$ |
| Lemma 3.2 (`L500–505`) | `lemma_3_2`, `lemma_3_2_of_c2` | 1D degenerate turning-point period limit |
| Lemma 4.1 (`L630–632`), Thm 4.2 (`L646–648`), Cor 4.3 (`L652–654`) | `lemma_4_1`, `theorem_4_2`, `corollary_4_3` | Monotonicity of $\Theta_p\{\alpha, r\}$ in $p$ and upper bound $\pi / 2$ |
| Theorem 4.4 (`L670–672`), Prop 4.5 (`L687–695`), Prop 4.6 (`L697–700`), Cor 4.7 (`L703–705`) | `theorem_4_4`, `prop_4_5`, `prop_4_6`, `corollary_4_7` | Monotonicity in $\alpha$, Euclidean limit $\hat{\Theta}_p$, and lower bound $\pi / \sqrt{2 - 2p}$ |
| Lemma 6.1, Eqs. `(6.2)–(6.3)` (`L749–759`) | `lemma_hk_geom`, `lemma_hk_analytic`, `lemma_hk` | Planar hyperbolic Heintze–Karcher inequality and ball rigidity |
| Lemma 6.2 (`L831–837`) | `lemma_6_2_i`, `lemma_6_2_ii`, `lemma_6_2` | Weighted period bounds & $2\pi/m$-minimal-period construction |
| Theorem 6.3, Eqs. `(6.10)–(6.17)` (`L872–895`) | `theorem_6_3`, `continuousOn_periodThetaPQ`, `continuousOn_periodThetaPQBrace`, `BraceAsymptotics`, `Asymptotics` | Continuity and all weighted boundary/asymptotic limits |
| Lemma 6.4 (`L899–911`), Remark 6.5 (`L1003–1005`) | `lemma_6_4`, `lemma_6_4_of_c2`, `tendsto_periodThetaPQ_E_nhdsGT_minEnergy` | Two-variable turning-point period limit |
| Thm 6.6 (`L1013–1015`), Lem 6.7 (`L1026–1028`), Thm 6.8 (`L1041–1043`), Lem 6.9 (`L1056–1058`), Thm 6.10 (`L1085–1087`) | `theorem_6_5`, `lemma_6_6`, `theorem_6_7`, `lemma_6_8`, `theorem_6_9` | Weighted monotonicity in $p$, $q$, and $\alpha$ |
| Proposition 6.11 (`L1106–1114`) | `prop_6_10` | Continuity and limits of $\hat{\Theta}_{p,q}$ on $(1, \infty)$ |
| Proposition 6.12 (`L1116–1118`) | `deriv_hatJPQ_pos_counterexample`, `deriv_hatJPQ_neg_of_le_neg_p`, `hatThetaPQ_swap`, `prop_6_11_repaired` | Kernel sign restricted to $1 \le q \le -p$; $\hat{\Theta}_{p,q}$ monotone on $(1,\infty)$ unconditionally ([Formalization Notes](#formalization-notes)) |
| Corollary 6.13 (`L1121–1127`) | `corollary_6_12` | Two-sided weighted period bounds $\pi/\sqrt{2q-2p} < \hat{\Theta}_{p,q}(r) < \Theta_{p,q}\{\alpha,r\} < \pi/2$ |
| Joint non-vacuity witnesses | `nonvacuity_theorem_1_2_i`, `nonvacuity_theorem_1_2_iii`, `nonvacuity_theorem_1_3`, `nonvacuity_theorem_1_4` | Explicit non-degenerate parameter witnesses for uniqueness and multiplicity |

---

## Verification

On a clean checkout, verify the build, linters, module-system isolation, and standard Lean axioms via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib.Geometry.Hyperbolic.PlanarHorospherical Papers.arxiv_2405_04301
lake exe axioms --module Papers.arxiv_2405_04301
```

## Formalization Notes

This note documents two localized mathematical discrepancies identified during the Lean 4 formalization of Haizhong Li and Yao Wan, *"Classification of solutions to the isotropic horospherical $p$-Minkowski problem in hyperbolic plane"*, `arXiv:2405.04301` (DOI: `https://doi.org/10.1063/5.0264813`). Both items are localized to secondary statements cited from earlier preprints, are witnessed by explicit counterexamples proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and admit sharp repairs leaving every main classification theorem of `arXiv:2405.04301` intact.

---

### 1. Sign Discrepancy in Theorem 1.1(4), Equation (1.3) (`p = -1`)

- **Source location**: `main.tex:191-196` (Theorem 1.1(4), Equation `(1.3)`), with cross-reference in Lemma 6.1 (`main.tex:758`); citing `[LX]` (H. Li and B. Xu, *"Hyperbolic $p$-sum and horospherical $p$-Brunn-Minkowski theory in hyperbolic space"*, `arXiv:2211.06875`, `main.tex:1282-1290`).
- **Compiled statement**: For $p = -1$ and $\gamma > 0$, Equation `(1.3)` states that solutions to Equation `(1.1)` ($\varphi(\theta) A[\varphi](\theta) = \gamma$ on $\mathbb{S}^1$) are given by
  $$\varphi(\theta) = \alpha \cos(\theta - \theta_0) + \beta,$$
  with $\theta_0 \in \mathbb{R}$, $\alpha \in (-\sqrt{1 + 2\gamma}, \sqrt{1 + 2\gamma})$, and $\beta = \sqrt{1 + 2\gamma - \alpha^2}$.
- **Discrepancy**: Direct computation (`Hyperboloid.planarGeodesicBallSupport_mul_planarHoroCurvOp`) yields
  $$\varphi(\theta) A[\varphi](\theta) = \frac{\beta^2 - \alpha^2 - 1}{2}$$
  wherever $\varphi(\theta) \ne 0$. With $\beta = \sqrt{1 + 2\gamma - \alpha^2}$, this evaluates identically to $\gamma - \alpha^2$, which differs from $\gamma$ for every $\alpha \ne 0$. Moreover, when $|\alpha| \in [\sqrt{\gamma + 1/2}, \sqrt{1 + 2\gamma})$, $\varphi$ is not strictly positive (taking $\varphi(\theta_0 + \pi) \le 0$ when $\alpha > 0$, or $\varphi(\theta_0) \le 0$ when $\alpha < 0$).
- **Formalized counterexamples (under standard Lean axioms, `Papers/arxiv_2405_04301/Rigidity.lean`)**:
  - `Papers.arxiv_2405_04301.not_isHoroMinkowskiSol_eq_1_3_of_ne_zero`: proves that for every $\gamma > 0$, $\theta_0 \in \mathbb{R}$, and $\alpha \in (-\sqrt{1 + 2\gamma}, \sqrt{1 + 2\gamma})$ with $\alpha \ne 0$, `planarGeodesicBallSupport α θ₀ (Real.sqrt (1 + 2 * γ - α ^ 2))` fails `IsHoroMinkowskiSol (-1) γ`.
  - `Papers.arxiv_2405_04301.eq_1_3_counterexample_admissible_not_sol`: concrete admissible smooth uniformly $h$-convex counterexample at $\gamma = 1$, $\theta_0 = 0$, $\alpha = 1/2 \in (-\sqrt{3}, \sqrt{3})$, $\beta = \sqrt{11/4}$, showing `IsPlanarHoroSupportFun φ` holds while $\varphi(\theta) A[\varphi](\theta) = 3/4 \ne 1$ identically.
  - `Papers.arxiv_2405_04301.eq_1_3_counterexample_neg_at_pi`: sign-failure witness at $\gamma = 12$, $\theta_0 = 0$, $\alpha = 4 \in (-\sqrt{25}, \sqrt{25})$, where $\varphi(\pi) = -1 < 0$.
- **Sharp repair**: Replace $\beta = \sqrt{1 + 2\gamma - \alpha^2}$ by $\beta = \sqrt{1 + 2\gamma + \alpha^2}$ with unrestricted $\alpha, \theta_0 \in \mathbb{R}$ (`Papers.arxiv_2405_04301.isHoroMinkowskiSol_neg_one_iff`, `theorem_1_1_four_repaired`, `infinite_isHoroMinkowskiSol_neg_one`). Under this relation, $\sqrt{1 + \alpha^2} < \beta$ (admissibility) and $(\beta^2 - \alpha^2 - 1)/2 = \gamma$ hold for all $\alpha, \theta_0 \in \mathbb{R}$, matching the closed hyperbolic geodesic-ball characterization of Lemma 6.1 (`lemma_hk`, `Hyperboloid.planarHoroBody_eq_closedBall_iff`).

---

### 2. Kernel Derivative Sign Range in Proposition 6.12 (`\partial_r \hat{J}_{p,q}(r, z) < 0`)

- **Source location**: `main.tex:1116-1118` (Proposition 6.12); citing `[LW22]` (H. Li and Y. Wan, *"Classification of solutions for the planar isotropic $L_p$ dual Minkowski problem"*, `arXiv:2209.14630`, `main.tex:1246-1254`).
- **Compiled statement**: For $p < -1$, $q \ge 1$, and $r > 1$, Proposition 6.12 states: (1) $\frac{\partial}{\partial r} \hat{J}_{p,q}(r, z) < 0$ for all $z \in (-1, 1)$, and (2) $\hat{\Theta}_{p,q}(r)$ is strictly increasing in $r$.
- **Discrepancy**: Claim (1) holds pointwise throughout the sub-wedge $1 \le q \le -p$, whereas for $q > -p$ the radial kernel derivative $\partial_r \hat{J}_{p,q}(r, z)$ can become strictly positive near $z = -1$. Claim (2) (monotonicity of $\hat{\Theta}_{p,q}$ on $(1, \infty)$) remains unconditionally true for all $p < -1$ and $q \ge 1$.
- **Formalized counterexamples (under standard Lean axioms, `Papers/arxiv_2405_04301/AndrewsMonotonicity.lean`)**:
  - `Papers.arxiv_2405_04301.deriv_hatJPQ_pos_counterexample`: proves $0 < \partial_r \hat{J}_{p,q}(r, z)$ at the rational point $(p, q, r, z) = (-3/2, 3, 3, -779/3872)$, which satisfies $p < -1$, $1 \le q$, $1 < r$, and $z \in (-1, 1)$.
  - `Papers.arxiv_2405_04301.not_forall_deriv_hatJPQ_neg`: refutes the universally quantified claim $\forall p < -1,\, q \ge 1,\, r > 1,\, z \in (-1, 1),\, \partial_r \hat{J}_{p,q}(r, z) < 0$.
- **Sharp repair and preservation of downstream results**:
  - Pointwise negativity $\partial_r \hat{J}_{p,q}(r, z) < 0$ for all $r > 1$ and $z \in (-1, 1)$ is proved on the sharp domain $p < -1$, $1 \le q \le -p$ (`Papers.arxiv_2405_04301.deriv_hatJPQ_neg_of_le_neg_p`), implying strict increasing monotonicity of $\hat{\Theta}_{p,q}$ on $(1, \infty)$ for $1 \le q \le -p$ (`strictMonoOn_hatThetaPQ_of_le_neg_p`).
  - Applying the sign-swap duality $\hat{\Theta}_{p,q}(r) = \hat{\Theta}_{-q, -p}(r)$ for $p < 0 < q$ and $r > 1$ (`Papers.arxiv_2405_04301.hatThetaPQ_swap`) exchanges the regimes $q > -p$ and $q < -p$, establishing strict increasing monotonicity of $\hat{\Theta}_{p,q}$ on $(1, \infty)$ unconditionally for all $p < -1$ and $q \ge 1$ (`Papers.arxiv_2405_04301.strictMonoOn_hatThetaPQ`, `Papers.arxiv_2405_04301.prop_6_11_repaired`).
  - All downstream weighted results (`corollary_6_12`, `theorem_1_3_ii`, `theorem_1_3`, `theorem_1_4`, `fig_2_weighted_dichotomy`) follow without modification.

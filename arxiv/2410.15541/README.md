# A Proper Definition of Higher Order Rigidity (`arXiv:2410.15541v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomohiro Tachi's *A Proper Definition of Higher Order Rigidity* (`arXiv:2410.15541v1`). Every definition, construction, equation, theorem, and diagram-specified mechanism in the compiled preprint (`high-order-flexibility.tex` and Figures 1--2 in `cusp-mechanism.pdf`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with sharp repairs and explicit genuine-carrier counterexamples for the compiled-source statement discrepancies documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A Proper Definition of Higher Order Rigidity*
- **Author(s)**: Tomohiro Tachi
- **Copyright**: Copyright © 2024 Tomohiro Tachi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.15541 (`arXiv:2410.15541v1`, submitted 2024-10-20); arXiv math.AG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Frameworks are modeled on `SimpleGraph V` and `EuclideanSpace ℝ (Fin d)` (`Mathlib`), reusing `EuclideanGeometry.infinitesimalFlexSubmodule`, `EuclideanGeometry.IsInfinitesimalRigidMotion`, and `EuclideanGeometry.IsLocallyRigid` (`PaperLib`), together with `Asymptotics.IsLittleO`, `Asymptotics.IsTheta`, `iteratedDeriv`, and interval integration `∫`.
- **Statement notes**: Minor literal statement discrepancies in `arXiv:2410.15541v1` (such as omitting finite vanishing order / real-analyticity in the necessity direction of first- and second-order flexibility, `"if"` for `"if and only if"` at line 191, `\vec X^{(0)} \neq \vec 0` instead of `\vec X^{(1)} \neq \vec 0`, the second-order rescaling factor, and algebraic constants in Section 4) are logged in [Formalization Notes](#formalization-notes) with explicit counterexamples and sharp repaired theorems. Section 5 poses the existence of tightly non-integer order rigid systems (e.g., 3rd-order flexible but 3.5th-order rigid) as an open question; the definitions `IsPinnedRealOrderFlexible` / `IsPinnedRealOrderRigid` and their monotonicity properties are formalized directly.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv_2410_15541`](Papers/arxiv_2410_15541/) | Top-level umbrella re-exporting all modules below. |
| [`Defs.lean`](Papers/arxiv_2410_15541/Defs.lean) | Pinned frames (`IsPinnedFrame`), elongations `edgeSqElongation` / `edgeElongation`, arclength `arcLength`, finite / $n$-th order / real-order flexibility and rigidity, and classic flexes (`IsClassicOrderFlex`, bridged to `infinitesimalFlexSubmodule`). |
| [`OrderRigidity.lean`](Papers/arxiv_2410_15541/OrderRigidity.lean) | Theorem *Proper* (hierarchy and implication to finite rigidity), $D_e = \Theta(d_e)$, inner-product Leibniz rule & Taylor expansion of $D_e$, arclength scaling $s(t) = \Theta(t^m)$, and Theorem *Classic $n$-th Order Flexibility is Sufficient*. |
| [`Characterization.lean`](Papers/arxiv_2410_15541/Characterization.lean) | Theorem *First and Second Order* (`iff` characterizations for non-flat $C^\infty$ and real-analytic paths) and the Section 3 $t^{3m}$ cross-term equation (`thirdOrder_three_mul_coeff_eq_zero`). |
| [`Displacement.lean`](Papers/arxiv_2410_15541/Displacement.lean) | Section 5 real-order monotonicity, displacement bound $d(t) \le s(t)$ and $d(t) = \Theta(s(t))$ equivalence on non-flat paths, and bridge to `¬ EuclideanGeometry.IsLocallyRigid`. |
| [`RigidityErrata.lean`](Papers/arxiv_2410_15541/RigidityErrata.lean) | Explicit genuine-carrier counterexamples for Sections 2--3 statement discrepancies (`erratum_firstOrder_necessity_false`, `erratum_secondOrder_necessity_false`, `erratum_classicSufficient_zeroDeriv_counterexample`, etc.). |
| [`CuspAlgebra.lean`](Papers/arxiv_2410_15541/CuspAlgebra.lean) | Section 4 6th-order bar equations (6)--(11), Watt's mechanism jet algebra (`watts_left_point_flexes`, `watts_right_point_flexes`, `watts_coupler_constraints`, `watts_midpoint_flexes`), bifurcation equation `9 L a³ + (b̄ - b)² = 0`, and `erratum_cusp_bifurcation_factor_counterexample`. |
| [`CuspImplicitBranch.lean`](Papers/arxiv_2410_15541/CuspImplicitBranch.lean) | Smooth implicit Watt crank-rocker curve, 6-fold Hadamard division, bifurcated smooth branches `cuspPathMode1` / `cuspPathMode2`, and `erratum_watts_fifthOrder_counterexample`. |
| [`CuspMechanism.lean`](Papers/arxiv_2410_15541/CuspMechanism.lean) | Concrete 11-vertex cusp framework `(cuspGraph, cuspConfig, cuspPins)` (Figures 1--2), nonexistence of classic 3rd-order flexes, finite flexibility, 3rd-order flexibility, bifurcated modes, and failure of local rigidity. |
| [Formalization Notes](#formalization-notes) | Statement discrepancies and formalization notes relative to `arXiv:2410.15541v1`. |

## Formalization Notes

All notes below refer strictly to the compiled source of Tomohiro Tachi, *A Proper Definition of Higher Order Rigidity* (`arXiv:2410.15541v1`, `high-order-flexibility.tex` and Figures 1--2 in `cusp-mechanism.pdf`). Every discrepancy listed below is witnessed by an explicit Lean 4 theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and paired with a sharp repaired statement in the formalization.

### 1. Section 2: Sign in the Squared-vs.-Linear Elongation Identity (`high-order-flexibility.tex:139`)

- **Compiled text**: Line 139 writes $D_e = (\|\mathbf{x}_u + \mathbf{x}_v\| + \ell_{u,v}) d_e$.
- **Discrepancy and repair**: By the difference-of-squares factorization $\|\mathbf{x}_u - \mathbf{x}_v\|^2 - \ell_{u,v}^2$, the first factor is $\|\mathbf{x}_u - \mathbf{x}_v\| + \ell_{u,v}$ (with `-` instead of `+`).
- **Lean witness & repair**:
  - Counterexample: `Papers.arxiv_2410_15541.erratum_elongation_plus_counterexample` (`RigidityErrata.lean`).
  - Repaired identity and asymptotic equivalence: `Papers.arxiv_2410_15541.edgeSqElongation_eq_mul_edgeElongation` (`Defs.lean`) and `Papers.arxiv_2410_15541.edgeSqElongation_isTheta_edgeElongation` (`OrderRigidity.lean`).

### 2. Section 2: Derivative Placement in Path Arclength (`high-order-flexibility.tex:149`)

- **Compiled text**: Line 149 writes $s(t) = \int_0^t \frac{d|\mathbf{X}(t)|}{dt}\,dt$.
- **Discrepancy and repair**: For arclength along $\mathbf{X}$ in configuration space, the norm must be taken outside the derivative, i.e., $s(t) = \int_0^t \|\mathbf{X}'(\tau)\|\,d\tau$. Along a circular motion of constant norm $|\mathbf{X}(t)| = 1$, $\frac{d|\mathbf{X}(t)|}{dt} = 0$ whereas $\|\mathbf{X}'(t)\| = 1$.
- **Lean witness & definition**:
  - Counterexample: `Papers.arxiv_2410_15541.erratum_arclength_normDeriv_counterexample` (`RigidityErrata.lean`).
  - Formalized arclength: `Papers.arxiv_2410_15541.arcLength` (`Defs.lean`).

### 3. Section 2, Footnote 1: Reversed Inequalities in $O(\cdot)$ and $o(\cdot)$ (`high-order-flexibility.tex:150-151`)

- **Compiled text**: Footnote 1 defines $f(t) = O(g(t))$ by $|g(t)| \le k|f(t)|$ and $f(t) = o(g(t))$ by $|g(t)| \le k|f(t)|$ for all $k > 0$.
- **Discrepancy and repair**: The roles of $f$ and $g$ are reversed in the inequality; standard Landau notation requires $|f(t)| \le k|g(t)|$.
- **Lean witness & definition**:
  - Counterexample: `Papers.arxiv_2410_15541.erratum_littleO_bound_counterexample` (`RigidityErrata.lean`).
  - Formalized using Mathlib's `Asymptotics.IsLittleO` / `Asymptotics.IsTheta` (`Defs.lean`).

### 4. Section 3, Theorem *Classic $n$-th Order Flexibility is Sufficient*: Index Typo (`high-order-flexibility.tex:180`)

- **Compiled text**: Line 180 states sufficiency under the nontriviality condition $\mathbf{X}^{(0)} \neq \mathbf{0}$.
- **Discrepancy and repair**: The proof at line 185 uses $\|\mathbf{X}^{(1)}\| \neq 0$ (nontrivial first-order flex $\xi_1 \neq 0$). Any rigid pinned configuration with $\mathbf{X}^{(0)} \neq \mathbf{0}$ admits the zero classic flex $\xi_k = 0$ ($k \ge 1$) while remaining $n$-th order rigid for all $n \ge 1$.
- **Lean witness & repair**:
  - Counterexample (pinned $K_4$ in $\mathbb{R}^3$): `Papers.arxiv_2410_15541.erratum_classicSufficient_zeroDeriv_counterexample` (`RigidityErrata.lean`).
  - Repaired theorem: `Papers.arxiv_2410_15541.isPinnedOrderFlexible_of_isClassicOrderFlex` (`OrderRigidity.lean`, assuming `1 ≤ n` and `ξ 1 ≠ 0`).

### 5. Section 3, Theorem *First and Second Order*: Non-Flatness Hypothesis and Derivative Rescaling (`high-order-flexibility.tex:189-217`)

- **Compiled text**: Lines 189–192 state that first-order flexibility holds if and only if there exists a nontrivial classic first-order flex, and (omitting "and only" before "if" at line 191, although the abstract, introduction, and proof treat both cases as equivalences) that second-order flexibility holds if there exists a classic second-order flex with nontrivial first-order flex. Line 194 of the proof assumes $s = \Theta(t^n)$ for some finite order $n$, and line 216 writes the rescaling $\frac{1}{2}\binom{2n}{n}\rho_i^{(2n)} \to \rho_i^{(2)}$.
- **Discrepancies and repairs**:
  1. **Flat $C^\infty$ paths**: Under unrestricted $C^\infty$ paths (Definition 2), the necessity direction fails for both $n = 1$ and $n = 2$ along flat spiraling curves whose all derivatives at $t = 0$ vanish while $\mathbf{X}(t) \neq \mathbf{X}_0$ for $t > 0$. The paper's proof goes through verbatim once paths are restricted to non-flat $C^\infty$ paths (`HasFiniteOrderAt X m` for some $m \ge 1$) or real-analytic paths (`AnalyticAt ℝ X 0`), establishing the intended `↔` equivalence for both $n = 1$ and $n = 2$.
  2. **Second-order rescaling factor**: Matching Eq. (4) at lines 209–211 with the classic 2nd-order equation $2\langle \Delta_0, \rho^{(2)}\rangle + 2\langle \rho^{(1)}, \rho^{(1)}\rangle = 0$ requires $\rho^{(2)} = \frac{2}{\binom{2m}{m}} \Delta_{2m}$ rather than $\frac{1}{2}\binom{2m}{m} \Delta_{2m}$.
- **Lean witnesses & repairs**:
  - Flat $C^\infty$ counterexamples in $\mathbb{R}^3$: `Papers.arxiv_2410_15541.erratum_firstOrder_necessity_false` and `Papers.arxiv_2410_15541.erratum_secondOrder_necessity_false` (`RigidityErrata.lean`).
  - Rescaling counterexample (`m = 2`): `Papers.arxiv_2410_15541.erratum_secondOrder_rescaling_counterexample` (`RigidityErrata.lean`).
  - Sharp repaired equivalences: `Papers.arxiv_2410_15541.isPinnedNonflatOrderFlexible_one_iff`, `isPinnedNonflatOrderFlexible_two_iff`, `isPinnedAnalyticOrderFlexible_one_iff`, and `isPinnedAnalyticOrderFlexible_two_iff` (`Characterization.lean`), with `HasFiniteOrderAt.isClassicOrderFlex_two_of_isLittleO` using the corrected factor $2 / \binom{2m}{m}$.

### 6. Section 4: Watt 5th-Order Term and Cusp Bifurcation Factor (`high-order-flexibility.tex:293, 376-377`)

- **Compiled text**:
  - Line 293 writes $\mathbf{p}_1^{(5)}(0) = [-10 a_1 b_1^2, d_1]^\top$.
  - Line 373 states $9 a^3 + (\overline{b} - b)^2 = 0$ (for unit horizontal bar length $L = 1$ from $\mathbf{q} - \overline{\mathbf{q}} = [-1, 0]^\top$; in the shared-pin geometry of Figure 1, $L = 3$, giving $27 a^3 + (\overline{b} - b)^2 = 0$, and for general length $L$ the equation is $9 L a^3 + (\overline{b} - b)^2 = 0$); line 376 states this forces $a < 0$, and line 377 writes $\overline{b} - b = \pm \sqrt{-a^3}$ (while Figure 2 writes $b = \overline{b} \mp 1$ schematically at $a = -1$).
- **Discrepancies and repairs**:
  1. In Eq. (10) applied to $\mathbf{p}_1$, the $x$-coordinate of $\mathbf{p}_1^{(5)}(0)$ is $-10 a_1 b_1$ (without the square on $b_1$), matching the mirror point $\mathbf{p}_2^{(5)}(0) = [10 a_2 b_2, d_2]^\top$ at line 315 and the coupler condition $d_1 - d_2 = 20 a b$ at line 322.
  2. From $9 a^3 + (\overline{b} - b)^2 = 0$, one deduces $a \le 0$ in general and $a < 0$ whenever $\overline{b} \neq b$ (or $a \neq 0$, as under $s = \Theta(t^2)$), and $\overline{b} - b = \pm 3\sqrt{-a^3}$ (with factor $3$, or $\pm 3\sqrt{-L a^3}$ for bar length $L$).
- **Lean witnesses & repairs**:
  - Order-5 counterexample on exact circular motion: `Papers.arxiv_2410_15541.erratum_watts_fifthOrder_counterexample` (`CuspImplicitBranch.lean`).
  - Bifurcation factor counterexample (`a = -1, b = 0, b̄ = 3`): `Papers.arxiv_2410_15541.erratum_cusp_bifurcation_factor_counterexample` (`CuspAlgebra.lean`).
  - Sharp repaired formulas: `Papers.arxiv_2410_15541.watts_left_point_flexes`, `Papers.arxiv_2410_15541.cusp_horizontal_bar_iff`, and `Papers.arxiv_2410_15541.cusp_horizontal_bar_unit_iff` (`CuspAlgebra.lean`).

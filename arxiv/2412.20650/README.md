# Indefinite Linear Quadratic Control of Mean-Field BSDE (`arXiv:2412.20650v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all theorems, propositions, lemmas, corollaries, and illustrative
examples from Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of mean-field
backward stochastic differential equation* (`arXiv:2412.20650v1`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Statement discrepancies and minor typographical notes observed while formalizing Wencan Wang and
Huanjun Zhang, *Indefinite linear quadratic control of mean-field backward stochastic differential
equation* (`arXiv:2412.20650v1`, `main.tex`). All counterexamples
below are formally verified in Lean 4 under standard Lean axioms.

### 1. $\mathcal{F}_0$-Triviality in Proposition 3.1 (`lines 806–810`) and Theorem 3.3 (`lines 913–915`)

- **Source statement (`lines 205, 798–887, 913–1059`)**:
  In Section 2 (`line 205`), $\mathbb{F} = \{\mathcal{F}_t\}_{t \ge 0}$ is defined as the natural
  filtration of the standard Wiener process $W$ augmented by all $\mathbb{P}$-null sets
  (`IsStandardWienerFiltration`). In the proof of Proposition 3.1 (`lines 806–810`), to deduce
  $\Pi_\lambda(0) \ge 0$ from
  $$\mathcal{V}_\lambda(\xi) = \frac{1}{2}\mathbb{E}\Big[\langle \Pi_\lambda(0)(\xi - \mathbb{E}[\xi]), \xi - \mathbb{E}[\xi]\rangle + \langle \widetilde{\Pi}_\lambda(0)\mathbb{E}[\xi], \mathbb{E}[\xi]\rangle\Big] \ge 0,$$
  the paper chooses an arbitrary $\xi \neq 0$ in $L^2_{\mathcal{F}_0}$ satisfying
  $\mathbb{E}[\xi] = 0$.
- **Note**:
  Under the $\mathbb{P}$-null-augmented natural Wiener filtration (`line 205`), Blumenthal's 0–1 law
  implies that every $\mathcal{F}_0$-measurable random variable satisfies $\xi = \mathbb{E}[\xi]$
  $\mathbb{P}$-a.s. (`IsStandardWienerFiltration.ae_eq_integral_of_memAtTimeL2_zero`), so
  $\xi - \mathbb{E}[\xi] = 0$ a.s. and no nonzero zero-mean $\xi \in L^2_{\mathcal{F}_0}$ exists.
  While the nonnegativity $\widetilde{\Pi}_\lambda(t) \ge 0$ (`lines 811–815, 850`) and strict
  $\lambda$-monotonicity (`lines 800–801, 885–886`) follow unconditionally from deterministic
  initial states $\xi = \mathbb{E}[\xi]$, $\Pi_\lambda(0) \ge 0$ does not hold without an
  additional assumption or a non-trivial initial $\sigma$-algebra $\mathcal{F}_0$:
  - **`erratum1a_prop3_3_counterexample` (`BackwardRiccatiExistence.lean`)**:
    With $T = 1$, $c = 0$, $S_1 = 20 I$, $\widehat{S}_1 = -20 I$, $R_{11} = 100 I$, $R_{22} = I$ (and
    remaining weights $0$), Assumptions `A1`–`A3` and the simplified-coefficient condition `(13)` hold,
    the forward Riccati equations at $\lambda = 1$ admit global solutions
    $\Pi_1(t) = (\sqrt{9401 + 800 t} - 100) I$, $\widetilde{\Pi}_1(t) = I$, and
    $\mathcal{V}_1(\xi) \ge 0$ for every $\mathcal{F}_0$-measurable $L^2$ initial state $\xi$, yet
    $\Pi_1(0) = \sqrt{9401} - 100 < 0$.
  - **`erratum1b_prop3_3_all_lam_and_thm3_4_counterexample` (`BackwardRiccatiExistence.lean`)**:
    With $T = 2$, $c = (0, 0, I, -I, 0, 0)$, $S_2 = I$, $\widehat{S}_2 = -I$, $R_{11} = 2 I$,
    $R_{22} = I$ (and remaining weights $0$), Assumptions `A1`–`A3` and `(13)` hold, and for
    **every** $\lambda > 0$:
    1. forward Riccati equations `(7)`–`(8)` admit global solutions with
       $\mathcal{V}_\lambda(\xi) \ge 0$ for all $\xi \in L^2_{\mathcal{F}_0}$, yet
       $\Pi_\lambda(0) < -\frac{1}{2} < 0$; and
    2. backward Riccati equation `(16)` has no global solution on $[0, 2]$ (exhibiting
       finite-time blow-up at $t = 1$).
- **Resolution in formalization**:
  Proposition 3.1 (`proposition_forwardRiccati_posSemidef_and_mono`) proves
  $\widetilde{\Pi}_\lambda \ge 0$ (and $\widetilde{\Pi}_\lambda > 0$ for $\lambda > \lambda_0$),
  strict $\lambda$-monotonicity of both $(\Pi_\lambda, \widetilde{\Pi}_\lambda)$, and propagation
  of nonnegativity $\Pi_\lambda(0) \ge 0 \Rightarrow \Pi_\lambda(t) \ge 0$. Theorem 3.3
  (`theorem_backwardRiccati_solvability`) includes the minimal explicit hypothesis
  `∃ lam₁ > 0, ∃ PiMat₁, IsForwardRiccati1Sol T c w lam₁ PiMat₁ ∧ (PiMat₁ 0).PosSemidef`.
  In concrete applications (such as `example62_forward_initial_posSemidef`), this condition holds
  directly.

### 2. Mean-Component Inequality in Lemma 4.1 (`lines 1217, 1243–1263`)

- **Source statement (`lines 1201–1263`)**:
  For general bounded coefficients $(A, \widehat{A}, B, \widehat{B}, C, \widehat{C})$ under
  Assumptions `A1`–`A2` and any $\Theta, \widetilde{\Theta} \in \mathcal{L}^\infty(0, T; \mathbb{R}^{m \times n})$,
  Lemma 4.1 (`lines 1201–1263`) asserts both:
  1. $\mathbb{E}\!\left[\int_0^T |u - \Theta(y - \mathbb{E}[y])|^2\,dt\right] \ge \gamma \mathbb{E}\!\left[\int_0^T |u|^2\,dt\right]$, and
  2. $\int_0^T |\mathbb{E}[u] - \widetilde{\Theta}\mathbb{E}[y]|^2\,dt \ge \gamma \int_0^T |\mathbb{E}[u]|^2\,dt$.
- **Note**:
  In the proof of part 2 (`lines 1243–1254`), the operator
  $\widetilde{\mathcal{A}}u = u - \widetilde{\Theta}\mathbb{E}[y]$ is said to have inverse
  $\widetilde{\mathcal{A}}^{-1}u = u + \widetilde{\Theta}\mathbb{E}[\widehat{y}]$ where $d\widehat{y}$
  includes $\widetilde{B}\widetilde{\Theta}\mathbb{E}[\widehat{y}] + C\widehat{z} + \widehat{C}\mathbb{E}[\widehat{z}]$.
  Taking expectations produces $\widetilde{C}\mathbb{E}[\widehat{z}]$, which vanishes when
  $\widetilde{C} = C + \widehat{C} = 0$, but does not cancel when $\widetilde{C} \neq 0$:
  - **`erratum2_lemma4_2_mean_counterexample` (`Sufficiency.lean`)**:
    On $[0, 2]$ with $c = (0, 0, 1, 0, 1, 0)$ (so $dy = (u + z)\,dt + z\,dW$, $y(2) = 0$) and
    $\widetilde{\Theta} = 1$, an explicit admissible control $u \in \mathcal{U}[0, 2]$ satisfies
    $\int_0^2 |\mathbb{E}[u] - \widetilde{\Theta}\mathbb{E}[y]|^2\,dt = 0$ while
    $\int_0^2 |\mathbb{E}[u]|^2\,dt > 0$, giving a counterexample to inequality 2 when $\widetilde{C} \neq 0$.
- **Resolution in formalization**:
  - `lemma_uniform_convex_fluct` (`UniformConvexity.lean`) establishes inequality 1 unconditionally.
  - `lemma_uniform_convex_mean_of_zero_CTilde` (`UniformConvexity.lean`) establishes inequality 2
    when $\widetilde{C} = 0$ a.e. on $[0, T]$.
  - `lemma_uniform_convex_mean_with_z` (`UniformConvexity.lean`) establishes the joint estimate
    $$\int_0^T \big(|\mathbb{E}[z] - \widetilde{\Theta}_1\mathbb{E}[y]|^2 + |\mathbb{E}[u] - \widetilde{\Theta}_2\mathbb{E}[y]|^2\big)\,dt \ge \gamma \int_0^T |\mathbb{E}[u]|^2\,dt$$
    for arbitrary bounded coefficients `c`. Because the completed-square equivalent cost
    $J_{0, h}(0; u)$ in Theorem 4.1 (`lines 1365–1398`) preserves the strictly positive
    $\widetilde{N}_{1, h}$ quadratic term in $\mathbb{E}[z] + \widetilde{N}_{1,h}^{-1}\widetilde{S}_{1,h}^\top\mathbb{E}[y]$,
    Theorem 4.1 (`theorem_backwardRiccati_sufficiency` in `Sufficiency.lean`) holds with zero
    additional assumptions.

### 3. Equivalent Coefficient $\widetilde{N}_{1, h_0}$ in Example 6.2 (`line 1600`)

- **Source statement (`lines 1333, 1554–1555, 1595–1601`)**:
  In Example 6.2, $\widetilde{R}_{11} = R_{11} + \widehat{R}_{11} = -2 + 1 = -1$. The
  equivalent-coefficient definition (`line 1333`) defines $\widetilde{N}_{1, h} = \widetilde{R}_{11} + H$
  (using $H$, not $\widetilde{H}$). For $h_0 = (H_0, \widetilde{H}_0) = (3, 2)$, this gives
  $\widetilde{N}_{1, h_0} = -1 + 3 = 2$, whereas `line 1600` prints $\widetilde{N}_{1, h} = 1$
  (using $\widetilde{H}_0 = 2$ in place of $H_0 = 3$).
- **Impact and verification**:
  Since both $1$ and $2$ are positive, the uniform convexity conclusion (`lines 1603–1607`)
  remains completely valid. Theorem `example62_equivWeights_h0` (`Example62.lean`) proves both the
  exact identity `wh.R11Tilde t = (2 : ℝ) • 1` and `wh.R11Tilde t ≠ 1`.

### 4. Minor Formula and Typographical Notes

- **Theorem 2.1 proof (`lines 307, 337`)**: Displays the quadratic variation term in
  $J(\zeta; u^* + \varepsilon u) - J(\zeta; u^*)$ as $\frac{\varepsilon^2}{2} J_0(0; u)$, whereas
  $J_0$ (equation `(2)`, `line 231`) already carries the outer $\frac{1}{2}$ factor;
  the exact expansion proved in `costFirstVariation` / `costFunctional_add_smul` (`LQCost.lean`)
  has $\varepsilon^2 J_0(0; u)$.
- **Theorem 3.1 (`lines 409, 496`) and Corollary 3.1 (`line 506`)**: Theorem 3.1 states
  $-G \ge 0, -\widehat{G} \ge 0$ (`line 409`), while its proof (`line 496`) and Corollary 3.1
  (`line 506`) assume $-G \ge 0, -\widetilde{G} \ge 0$. Both versions are formalized in
  `ForwardConnection.lean` (`exists_forward_uniformConvex_of_isAssumptionA3` and
  `exists_forward_uniformConvex_of_isAssumptionA3_of_GHat`).
- **Minor notation slips**:
  - `lines 799–801`: writes $\widehat{\Pi}_\lambda$ for $\widetilde{\Pi}_\lambda$.
  - `line 878`: writes $S$ for $\widetilde{S}$ in the equation for $\widetilde{\Delta}$.
  - `line 1348`: writes $\widetilde{q}$ for $\widetilde{q}_h$.
  - `line 198`, `line 1400`, and `line 1402`: the Examples section (`\section{Examples}`,
    `line 1400`) is compiled as **Section 5** (consistent with `line 198` referring to
    "Section 5" and `line 1402` referring to "Example 5.2"), whereas the two example titles at
    `lines 1408` and `1544` are hardcoded as `\textbf{Example 6.1}` and `\textbf{Example 6.2}`.
  - `lines 1460–1496` and `line 1648`: write $T$ for the unit horizon $T = 1$ and $E[\beta]$ for
    $\mathbb{E}[\beta]$ at `lines 1494, 1648`.
  - `lines 58–63`: `main.tex` defines separate `[section]` counters for `theorem`, `lemma`,
    `proposition`, `corollary`, and `remark`, so the monotonicity result compiles as
    Proposition 3.1, backward Riccati solvability as Theorem 3.3, the optimal control
    representation as Theorem 3.4, and the uniform convexity lemma as Lemma 4.1 (the Lean
    counterexample declaration names `erratum1a_prop3_3_counterexample`,
    `erratum1b_prop3_3_all_lam_and_thm3_4_counterexample`, and
    `erratum2_lemma4_2_mean_counterexample` reflect sequential numbering).

## Source & Attribution

- **Title**: *Indefinite linear quadratic control of mean-field backward stochastic differential
  equation*
- **Author(s)**: Wencan Wang, Huanjun Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: <https://arxiv.org/abs/2412.20650> (`arXiv:2412.20650v1`); arXiv math.OC (2024).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>, legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2412_20650.lean`
  and `Papers/arxiv_2412_20650/*.lean`) and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint (licensed under
  Apache-2.0). No endorsement by or affiliation with the original authors is implied.

## Scope

- **Documented statement notes (`## Formalization Notes`)**: Every main result is proved faithfully as
  stated, except for two source-statement issues uncovered during formalization and accompanied by
  explicit Lean counterexamples (`erratum1a_prop3_3_counterexample`,
  `erratum1b_prop3_3_all_lam_and_thm3_4_counterexample`, and
  `erratum2_lemma4_2_mean_counterexample`), together with the minor coefficient misprint in
  Example 6.2 (coefficient discrepancy verified in `example62_equivWeights_h0`). Specifically:
  1. Under the paper's null-augmented natural Wiener filtration (`IsStandardWienerFiltration`),
     $\mathcal{F}_0$ is $\mathbb{P}$-trivial, so Proposition 3.1 holds unconditionally for
     $\widetilde{\Pi}_\lambda$ while $\Pi_\lambda \ge 0$ and global backward Riccati solvability
     (Theorem 3.3) require an additional initial-positivity hypothesis
     `∃ lam₁ > 0, ∃ PiMat₁, IsForwardRiccati1Sol T c w lam₁ PiMat₁ ∧ (PiMat₁ 0).PosSemidef`.
  2. Lemma 4.1 part 2 holds when $\widetilde{C} = 0$ (`lemma_uniform_convex_mean_of_zero_CTilde`)
     but admits a counterexample when $\widetilde{C} \neq 0$; Theorem 4.1 (`theorem_backwardRiccati_sufficiency`)
     still holds unconditionally via the completed-square mean inequality `lemma_uniform_convex_mean_with_z`.

See [Formalization Notes](#formalization-notes) for full mathematical details and compiled LaTeX line references.

## Main Results (`namespace Papers.arxiv_2412_20650`)

| Paper Item (`main.tex` lines) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 2 setup (`L202–265`) | `MeanFieldCoeffs`, `MeanFieldWeights`, `NonhomogTerms`, `IsAssumptionA1`–`A3`, `costFunctional`, `valueFunction` | `Defs.lean`, `LQCost.lean` |
| Theorem 2.1 (`L269–341`) | `isOptimalControl_iff_hamiltonian`, `isOptimalControl_of_hamiltonian_stationary` | `Hamiltonian.lean` |
| Uniqueness under `A3` (`L370–372`) | `ae_eq_of_isOptimalControl_of_isAssumptionA3` | `Hamiltonian.lean` |
| Theorem 3.1 (`L406–503`) | `exists_forward_uniformConvex_of_isAssumptionA3`, `exists_forward_uniformConvex_of_isAssumptionA3_of_GHat` | `ForwardConnection.lean` |
| Corollary 3.1 (`L504–508`) | `exists_unique_isForwardOptimalControl_of_isAssumptionA3` | `ForwardConnection.lean` |
| Corollary 3.2 (`L509–535`) | `corollary_forwardRiccati_solvability` | `ForwardRiccatiSolvability.lean` |
| Remark 3.1 (`L536–542`) | `isUniformlyPosDefOn_R22_of_isAssumptionA3`, `isUniformlyPosDefOn_R22Tilde_of_isAssumptionA3` | `ForwardRiccatiSolvability.lean` |
| Theorem 3.2 (`L629–729`) | `theorem_control_system_reduction`, `isAssumptionA3_nc_iff` | `Reduction.lean` |
| Proposition 3.1 (`L798–887`) | `proposition_forwardRiccati_posSemidef_and_mono`, `erratum1a_prop3_3_counterexample` | `BackwardRiccatiExistence.lean` |
| Theorem 3.3 (`L913–1059`) | `theorem_backwardRiccati_solvability`, `erratum1b_prop3_3_all_lam_and_thm3_4_counterexample` | `BackwardRiccatiExistence.lean` |
| Theorem 3.4 (`L1071–1179`) | `optimalControlOfAux`, `isOptimalControl_optimalControlOfAux`, `valueFunction_eq_optimalValueFormula`, `theorem_backward_optimalControl_and_valueFunction` | `OptimalControl.lean`, `OptimalValue.lean` |
| Theorem 4.1 (`L1188–1194, 1266–1399`) | `theorem_backwardRiccati_sufficiency` | `Sufficiency.lean` |
| Lemma 4.1 (`L1201–1263`) | `lemma_uniform_convex_fluct`, `lemma_uniform_convex_mean_of_zero_CTilde`, `lemma_uniform_convex_mean_with_z`, `erratum2_lemma4_2_mean_counterexample` | `UniformConvexity.lean`, `Sufficiency.lean` |
| Example 6.1 (`L1408–1498`) | `example61Coeffs`, `example61Weights`, `example61_isBackwardRiccati1Sol`, `example61_isBackwardRiccati2Sol`, `example61_isAssumptionA3`, `example61_optimalControl_and_value` | `Example61.lean` |
| Example 6.2 (`L1544–1652`) | `example62Coeffs`, `example62Weights`, `example62_equivWeights_h0`, `example62_isAssumptionA3`, `example62_forward_initial_posSemidef`, `example62_backwardRiccati_solvability`, `example62_optimalControl_and_value` | `Example62.lean` |

## Module Overview

- **Stochastic & Deterministic Foundations**: `ProcessSpaces.lean`, `Defs.lean`,
  `StochasticCalculus.lean`, `ACMatrixIto.lean`, `MeanFieldSDE.lean`, `MeanFieldBSDE.lean`,
  `LQCost.lean`.
- **ODE & Riccati Machinery**: `LyapunovODE.lean`, `MatrixRiccati.lean`,
  `ForwardRiccatiContinuation.lean`, `BackwardRiccatiUniqueness.lean`,
  `BackwardRiccatiLimit.lean`, `BackwardRiccatiPerturb.lean`, `BackwardRiccati.lean`.
- **Necessary Conditions & Forward Reductions (Sections 2 & 3.1)**: `Hamiltonian.lean`,
  `ForwardState.lean`, `ForwardConnection.lean`, `EquivCost.lean`, `Reduction.lean`.
- **Forward Riccati Solvability & A Priori Bounds**: `ForwardRiccatiSubinterval.lean`,
  `ForwardRiccatiSquare.lean`, `LebesgueLocalization.lean`, `BrownianVariations.lean`,
  `ForwardCoercivity.lean`, `ForwardRiccatiBounds1.lean`, `ForwardRiccatiApriori1.lean`,
  `ForwardRiccatiBounds.lean`, `ForwardRiccatiApriori2.lean`, `ForwardRiccatiSolvability.lean`.
- **Backward Riccati Existence, Optimal Control & Value Function (Sections 3.2–3.3)**:
  `BackwardRiccatiExistence.lean`, `BackwardRecovery.lean`, `OptimalControl.lean`,
  `OptimalValueDuality.lean`, `OptimalValue.lean`.
- **Uniform Convexity Sufficiency & Examples (Sections 4 & 5)**: `UniformConvexity.lean`,
  `Sufficiency.lean`, `Example61.lean`, `Example62.lean`, and the root barrel
  `Papers/arxiv_2412.20650.lean`.

# Formalization of `arXiv:2403.03637v1`

Lean 4 (`v4.36.0`) formalization of Mihailo Stojnic, *"Exact objectives of random linear programs and mean widths of random polyhedrons"*, `arXiv:2403.03637v1` (`randlppltwdth.tex`).

## Source & Attribution

- **Title**: *Exact objectives of random linear programs and mean widths of random polyhedrons*
- **Author(s)**: Mihailo Stojnic
- **Copyright**: Copyright © 2024 Mihailo Stojnic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03637 (`arXiv:2403.03637`, version `arXiv:2403.03637v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, and theorems in [`Papers/arxiv-2403.03637.lean`](Papers/arxiv_2403_03637/) and the supporting paper-independent Gaussian comparison infrastructure in `PaperLib/Probability/GaussianComparison/` are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero unproved conjecture or preprint hypotheses.

Scope notes matching the compiled source `randlppltwdth.tex`:

- All theoretical results from Sections 1–3 (`eq:linconsa0`, `eq:randlincons2`, `lemma:lemma1`, `thm:thm1`, `lemma:lemma2`, `thm:thm2` for general deterministic `a n`, `a = 1`, and random i.i.d. `aᵢ ~ ν`, plus mean-width concentration for Gaussian polyhedra) and Section 3.1 (`eq:alpjainf`) are formalized faithfully, using the explicit supercritical threshold `2 < α`, exact sign `-√(x² - F(x)²)` (`ξ_opt < 0`), relative concentration `|ξ - ξ_opt| ≤ ε * |ξ_opt|`, and exact mean-width factor `-2 * ξ_opt = 2 * |ξ_opt|` documented in [Formalization Notes](#formalization-notes).
- Section 3.1's `Table 1` (`tab:tab1`, L1350–1367) and `Figure 1` (`fig:fig1`, L1375–1386, `pltwdthxifunofalphaPAP.eps`, plotting the positive magnitude `|ξ_opt(α)|` labeled `ξ_opt(α)`, the limiting curve `1 / √(2 log α)`, and `[BakOstTik23]` simulation dots for `α` up to `450`) compare numerical evaluations of the theoretical formula at `n = 50` against simulation figures reported in `[BakOstTik23]`; those numerical/simulation comparisons are non-theorem empirical checks outside the mathematical theorem scope (while the analytical large-`α` limit `eq:alpjainf` from Section 3.1 is fully formalized).

## Module Map

| Module | Summary |
|---|---|
| [`Papers/arxiv-2403.03637.lean`](Papers/arxiv_2403_03637/) | Root module exporting all nine paper leaves |
| [`Papers/arxiv-2403.03637/RandomDual.lean`](Papers/arxiv_2403_03637/RandomDual.lean) | Gaussian positive-part second moment (`eq:ta18a4`), Mills' ratio tail bounds, Poincaré concentration for random-dual norms, and `L¹` truncation WLLN |
| [`Papers/arxiv-2403.03637/Setup.lean`](Papers/arxiv_2403_03637/Setup.lean) | RLP polyhedra, convex bodies, Lagrangian & unrestricted LP duality (`lemma:lemma1`), measurability, mean width, truncated Gordon/CGMT comparison (`thm:thm1`), and radial feasibility |
| [`Papers/arxiv-2403.03637/ScalarVariational.lean`](Papers/arxiv_2403_03637/ScalarVariational.lean) | 1D saddle calculus (`eq:ta18a5`–`eq:ta18a10`), truncation stabilization (`eq:lemma2ta16a0`), and empirical, unit (`a = 1`), and law (`aᵢ ~ ν`) profiles & optimal objectives |
| [`Papers/arxiv-2403.03637/DualEvaluation.lean`](Papers/arxiv_2403_03637/DualEvaluation.lean) | Deterministic sandwich, net concentration, expectation evaluation, and truncated CGMT transfer for Theorem 1 (`eq:ta16a0`, `eq:ta17`) and Lemma 2 (`eq:lemma2ta16a0`, `eq:lemma2ta17`) |
| [`Papers/arxiv-2403.03637/FeasibilityAndMeanWidth.lean`](Papers/arxiv_2403_03637/FeasibilityAndMeanWidth.lean) | Supercritical (`2 < α`) primal radial boundedness, transposed dual Slater truncation & LP multiplier norm bounds, and spherical mean-width concentration transfer |
| [`Papers/arxiv-2403.03637/OptimalObjective.lean`](Papers/arxiv_2403_03637/OptimalObjective.lean) | Theorem 2 (`eq:thm2a11a0`, `eq:thm2ta17`, `eq:thm2a11a1`) for deterministic `a n` and all-ones `a = 1`, bounded-Slater conditional expectation convergence, and mean-width concentration |
| [`Papers/arxiv-2403.03637/RandomLawHelpers.lean`](Papers/arxiv_2403_03637/RandomLawHelpers.lean) | Continuity, RHS-uniform dual-Slater concentration, Fubini-slice product bound, and uniform empirical-to-law profile approximation |
| [`Papers/arxiv-2403.03637/RandomLawObjective.lean`](Papers/arxiv_2403_03637/RandomLawObjective.lean) | Theorem 2 (`eq:thm2a11a1`, L1299–1303) for i.i.d. random constraint entries `aᵢ ~ ν`, conditional expectation convergence, and random-`a` polyhedron mean-width concentration |
| [`Papers/arxiv-2403.03637/AsymptoticsAndErrata.lean`](Papers/arxiv_2403_03637/AsymptoticsAndErrata.lean) | Sharp `α → ∞` asymptotics (`eq:alpjainf`) and genuine-carrier counterexamples & sharp repairs for the `arXiv:2403.03637v1` errata |

Supporting paper-independent probability modules added in `PaperLib/Probability/GaussianComparison/`:

- [`SmoothIndicator.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/GaussianComparison/SmoothIndicator.lean)
- [`FiniteGordon.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/GaussianComparison/FiniteGordon.lean)
- [`Gordon.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/GaussianComparison/Gordon.lean)
- [`CGMT.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/GaussianComparison/CGMT.lean)
- [`Concentration.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/GaussianComparison/Concentration.lean)

## Formalization Notes

This note records mathematical discrepancies verified in the compiled LaTeX source `randlppltwdth.tex` of Mihailo Stojnic, *"Exact objectives of random linear programs and mean widths of random polyhedrons"* (`arXiv:2403.03637v1`), together with genuine-carrier Lean 4 counterexamples and sharp repairs proved under standard Lean axioms.

### 1. Dropped minus sign in stationary evaluation and inverted relative-concentration / mean-width signs

* **Compiled source locations (`arXiv:2403.03637v1`)**:
  * Abstract (L860–876) and `eq:ex4` (L1020): states `(1 - ε) ξ_opt ≤ ξ ≤ (1 + ε) ξ_opt` and characterizes mean width as `2 ξ_opt`.
  * Section 3, `eq:ta18a10` (L1242–1254), `lemma:lemma2` (`eq:lemma2ta16a0`, `eq:lemma2ta17`, L1257–1271), and `thm:thm2` (`eq:thm2a11a0`, `eq:thm2ta17`, `eq:thm2a11a1`, L1279–1303): substitutes `\hat{\lambda}_f` from `eq:ta18a9` into `eq:ta18a5` and writes `+\sqrt{x^2 - (f^{(1)}(x; a))^2}` in `eq:ta18a10`, `eq:lemma2ta16a0`, `eq:thm2a11a0`, and `eq:thm2a11a1`, and writes `(1 - ε) ξ_rd ≤ f_rd ≤ (1 + ε) ξ_rd` (`eq:lemma2ta17`) and `(1 - ε) E_A ξ ≤ ξ ≤ (1 + ε) E_A ξ` (`eq:thm2ta17`).
* **Mathematical issue**:
  Substituting `\hat{\lambda}_f = F(x) / \sqrt{x^2 - F(x)^2}` into `-x \sqrt{1 + \lambda_f^2} + \lambda_f F(x)` gives `-x^2 / \sqrt{x^2 - F(x)^2} + F(x)^2 / \sqrt{x^2 - F(x)^2} = -\sqrt{x^2 - F(x)^2} < 0` whenever `0 ≤ F(x) < x`. Because minimizing `\c^T x / \sqrt{n}` over `{x | A x ≤ 1}` satisfies `0 ∈ {A x ≤ 1}`, the optimal primal objective `ξ` (for any nonzero `c`) and `rlpOptObjective α` (for `α > 2`) are strictly negative, while `polyhedronMeanWidth` (`2 * meanRadius`) is nonnegative. With `ξ_opt < 0` and `ε > 0`, `(1 + ε) ξ_opt < (1 - ε) ξ_opt`, making the two-sided interval `(1 - ε) ξ_opt ≤ ξ ≤ (1 + ε) ξ_opt` empty; and `2 ξ_opt < 0` has the opposite sign of the mean width (`-2 ξ_opt = 2 |ξ_opt|`).
* **Formalized witnesses and repairs**:
  * [`ScalarVariational.lean`](Papers/arxiv_2403_03637/ScalarVariational.lean): `rlpScalarSaddle_at_rlpOptDualScale` and `rlpScalarSaddle_at_rlpOptDualScale_lt_zero` establish the exact stationary identity `rlpScalarSaddle F x (rlpOptDualScale x (F x)) = -√(x^2 - F(x)^2) < 0` (`eq:ta18a10`).
  * [`AsymptoticsAndErrata.lean`](Papers/arxiv_2403_03637/AsymptoticsAndErrata.lean): `erratum_primal_allOnes_lt_zero` proves `rlpPrimalEReal A c (fun _ ↦ 1) < 0` for all `0 < n`, `A`, and `c ≠ 0`; `erratum_relative_interval_empty` proves `{r | (1 - ε) * rlpOptObjective α ≤ r ∧ r ≤ (1 + ε) * rlpOptObjective α} = ∅` for all `α > 2` and `ε > 0`.
  * [`FeasibilityAndMeanWidth.lean`](Papers/arxiv_2403_03637/FeasibilityAndMeanWidth.lean), [`OptimalObjective.lean`](Papers/arxiv_2403_03637/OptimalObjective.lean), and [`RandomLawObjective.lean`](Papers/arxiv_2403_03637/RandomLawObjective.lean): `rlpOptObjectiveOfProfile F < 0`, `rlpOptObjective α < 0`, `rlpOptObjectiveLaw α ν < 0`, relative concentration stated as `|ξ - ξ_opt| ≤ ε * |ξ_opt|`, and mean width converging to `-2 * ξ_opt = 2 * |ξ_opt|`.

### 2. Unrestricted sphere-norm replacement and pointwise minimax steps in the random dual

* **Compiled source locations (`arXiv:2403.03637v1`)**:
  * Section 3, `eq:ta18a0` (L1159–1165) and `eq:ta18a1` (L1167–1174), applied to `f_rd(g, h)` defined in `eq:ta16` (L1119–1121).
* **Mathematical issue**:
  1. In `eq:ta18a0`, solving `max_{λ ≥ 0} (‖x‖ λ^T g - λ^T a)` at fixed norm `‖λ‖_2` uses `\sup_{‖λ‖_2 = r, λ ≥ 0} λ^T v = r ‖max(v, 0)‖_2`, which holds over the nonnegative ball `‖λ‖_2 ≤ r` (`sSup_inner_nonnegClosedBall_eq_mul_norm_posPartVec` in [`Setup.lean`](Papers/arxiv_2403_03637/Setup.lean)) and fails on the nonnegative sphere `‖λ‖_2 = r > 0` whenever every coordinate `v_i < 0` (where the sphere supremum is strictly negative rather than `0`, e.g. `r = ‖x‖ = 1, g = 0, a = 1`).
  2. More fundamentally, `eq:ta18a0` writes `max_{‖λ‖_2}` without nonnegativity of `h^T x` or radial minimization compatibility in `eq:ta18a1`: collapsing `min_x` to `min_{‖x‖_2}` inside `min_x max_{‖λ‖_2} (c^T x + ‖λ‖_2 h^T x + ...)` replaces the convex `max_{‖λ‖_2}` before `min_x` by an asymmetric pointwise expression `min_{r ≥ 0} max_{l ≥ 0} (-r ‖c + l h‖_2 + l ‖max(r g - a, 0)‖_2)` that is not identically equal to `rlpUnrestrictedRandomDual c a g h`.
* **Formalized witnesses and repairs**:
  * [`Setup.lean`](Papers/arxiv_2403_03637/Setup.lean): `sSup_inner_nonnegSphere_lt_zero_of_neg` proves the sphere supremum is strictly negative whenever `∀ i, v i < 0` (`m > 0, r > 0`), whereas `sSup_inner_nonnegClosedBall_eq_mul_norm_posPartVec` proves exact equality on the nonnegative closed ball.
  * [`AsymptoticsAndErrata.lean`](Papers/arxiv_2403_03637/AsymptoticsAndErrata.lean): `erratum_pointwise_random_dual_step` and `erratum_pointwise_random_dual_ta18a0` exhibit an explicit `m = n = 1`, `‖c‖ = √1`, `a = 1`, `g = 0`, `h = -4` witness where `rlpUnrestrictedRandomDual c a g h = -1/4` while both the `eq:ta18a0` sphere-norm expression and the `eq:ta18a1` radial expression evaluate to `0`.
  * [`DualEvaluation.lean`](Papers/arxiv_2403_03637/DualEvaluation.lean): avoids pointwise `eq:ta18a0`–`eq:ta18a1` manipulation by establishing the exact deterministic sandwich `abs_rlpTruncAuxVal_sub_rlpTruncScalarVal_le` on the truncated compact programs `(R_x, R_y)` directly via `sSup_inner_nonnegClosedBall_eq_mul_norm_posPartVec` and high-probability Gaussian norm concentration.

### 3. Supercritical phase-transition threshold `2 < α` vs stated `α ∈ (0, ∞)`

* **Compiled source locations (`arXiv:2403.03637v1`)**:
  * Abstract (L859), `eq:ex4` (L1018), Section 1.2 (L971), Theorem 2 (`thm:thm2`, L1279–1305), and Section 4 (L1404): state the finite-objective characterization for arbitrary `α ∈ (0, ∞)`.
* **Mathematical issue**:
  Because `2 E[max(Z, 0)^2] = 1` for standard normal `Z ~ N(0, 1)`, at any `0 < α < 2` (and `a = 1`, for example) the scalar profile satisfies `rlpUnitProfile α x = √(α / 2) · x + o(x)` as `x → ∞` with `√(α / 2) < 1`, so `x > 0` stays strictly Slater feasible (`F(x) < x`) for all large `x` and the scalar variational infimum diverges to `-∞`: `-√(x^2 - F(x)^2) ≤ -√(1 - α/2) · x → -∞`. Likewise, in finite dimensions whenever `m < n` (`α < 1`), the feasible polyhedron `{A x ≤ a}` (`a ≥ 0`) contains nonzero rays in `ker A`, making `rlpPrimalEReal A c a = ⊥` deterministically for some unit-scaled cost vector `c` with `‖c‖ = √n`, and even for `m ≥ n` (before the phase transition `2 < α`) `x ↦ rlpPrimalEReal A c a` is `⊥` with positive probability (at least `2^(-m)` whenever `a ≥ 0`).
* **Formalized witnesses and repairs**:
  * [`AsymptoticsAndErrata.lean`](Papers/arxiv_2403_03637/AsymptoticsAndErrata.lean): `erratum_subcritical_unbounded_below` proves `rlpUnitProfile α x < x` eventually and `-√(x^2 - rlpUnitProfile α x ^ 2) → -∞` (so the variational image is not `BddBelow`) for every `α ∈ (0, 2)`; `rlpPrimalEReal_eq_bot_of_not_mem_range_transpose` and `exists_norm_eq_sqrt_rlpPrimalEReal_eq_bot_of_lt` prove `rlpPrimalEReal A c a = ⊥` deterministically for some `‖c‖ = √n` whenever `m < n` and `a ≥ 0`.
  * [`Setup.lean`](Papers/arxiv_2403_03637/Setup.lean): `measureReal_rlpPrimalEReal_eq_bot_ge` proves `stdGaussianMatrix.real {A | rlpPrimalEReal A c a = ⊥} ≥ (1/2)^m` for any `m, n > 0, c ≠ 0, a ≥ 0`, making explicit why the standing boundedness assumption at L1010 holds only with probability tending to `1` in the supercritical regime `2 < α` (which is proved via `tendsto_measureReal_rlpFeasVal_lt` in [`FeasibilityAndMeanWidth.lean`](Papers/arxiv_2403_03637/FeasibilityAndMeanWidth.lean)), and why expectation statements hold on the high-probability bounded-Slater event.

### 4. Inverted factor in the large-`α` limit `eq:alpjainf`

* **Compiled source locations (`arXiv:2403.03637v1`)**:
  * Section 3.1, `eq:alpjainf` (L1370–1372): writes `\lim_{α → ∞} ξ_opt(α) / √(2 log α) = 1` (immediately followed on L1373 and L1405 by prose referring to the limiting curve `1 / √(2 log α)`).
* **Mathematical issue**:
  Because `|rlpOptObjective α| = -rlpOptObjective α ~ 1 / √(2 log α)` as `α → ∞`, dividing by `√(2 log α)` instead of multiplying by `√(2 log α)` yields a ratio tending to `0` (`~(2 log α)⁻¹`), not `1`.
* **Formalized witnesses and repairs**:
  * [`AsymptoticsAndErrata.lean`](Papers/arxiv_2403_03637/AsymptoticsAndErrata.lean): `erratum_literal_display_eq_alpjainf_tendsto_zero` proves `Tendsto (fun α ↦ rlpOptObjective α / √(2 * log α)) atTop (nhds 0)`; `tendsto_neg_rlpOptObjective_mul_sqrt_two_log` and `tendsto_abs_rlpOptObjective_mul_sqrt_two_log` prove the sharp asymptotic limits `-rlpOptObjective α * √(2 * log α) → 1` and `|rlpOptObjective α| * √(2 * log α) → 1`.

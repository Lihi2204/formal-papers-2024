# Multifractal Level Sets and Metric Mean Dimension with Potential

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below document statements and proof inequalities in `main.tex` (`arXiv:2407.15027v1`) that require an additional standing hypothesis or corrected scale/oscillation term under the paper's standing assumptions. Each discrepancy is accompanied by a compiling Lean 4 counterexample on genuine dynamical systems satisfying all stated standing assumptions and an adjusted formulation.

---

### 1. Lemma 3.4 (`main.tex` lines 619–623, citing `[Shi22]`): Omitted Invertibility Hypothesis for `openCoverMeasureEntropy`

- **Compiled statement (`arXiv:2407.15027v1`)**: For an arbitrary continuous map `f : X → X` on a compact metric space `(X, d)`, an `f`-ergodic Borel probability measure `μ`, scales `0 < ε₂ < ε₁`, a finite open cover `𝒰` with `diam(𝒰) ≤ ε₁` and `Leb(𝒰) ≥ ε₂`, and `δ ∈ (0, 1)`, the lemma asserts:
  $$\overline{h}_\mu(f, \varepsilon_1, \delta) \le \inf_{\xi \succ \mathcal{U}} h_\mu(f, \xi) \le \overline{h}_\mu(f, \varepsilon_2, \delta), \qquad \underline{h}_\mu(f, \varepsilon_1, \delta) \le \inf_{\xi \succ \mathcal{U}} h_\mu(f, \xi) \le \underline{h}_\mu(f, \varepsilon_2, \delta).$$
- **Discrepancy under standing assumptions**: The standing definition of a topological dynamical system (`main.tex` line 156) only requires continuity of `f`, not invertibility. For non-invertible continuous `f` (even with the specification property), the partition entropy `openCoverMeasureEntropy` `inf_{ξ ≻ 𝒰} h_μ(f, ξ)` can strictly exceed `h̄_μ(f, ε₂, δ)`. (Moreover, with open Bowen balls, non-strict diameter `≤ ε₁` requires strict `< ε₁'` on the left unless `diam(U) < ε₁` or open covers are used directly.)
- **Compiling counterexample (`ScaleCounterexamples.lean`)**: `Papers.arxiv_2407_15027.exists_counterexample_cover_entropy_upper` (via `katokUpperScaleEntropy_lt_pentagon`) constructs the one-sided full `5`-shift `(PentagonShiftSpace, pentagonShift)` with an `8`-adically weighted cyclic pentagon metric, which satisfies `CompactSpace`, `BorelSpace`, `Nontrivial`, `Continuous`, `Dynamics.HasSpecification`, and ergodicity for the uniform Bernoulli measure `pentagonMeasure`. On the `5`-cylinder open cover `pentagonOpenCover` (`diam ≤ 5 / 2`, Lebesgue number `≥ 3 / 2` in both ball and subset-diameter senses), for every `δ ∈ (0, 1)`:
  $$\underline{h}_\mu(\text{pentagonShift}, 3/2, \delta) \le \overline{h}_\mu(\text{pentagonShift}, 3/2, \delta) < \text{openCoverMeasureEntropy}(\text{pentagonShift}, \mu, \text{pentagonOpenCover}).$$
- **Adjusted formulation (`MeasureEntropy.lean`, `MainTheorem.lean`)**:
  1. For arbitrary measurable/continuous `f : X → X`, replacing `openCoverMeasureEntropy` by Romagnoli's open-cover measure entropy `romagnoliOpenCoverEntropy` yields both the upper and lower scale sandwiches unconditionally (`romagnoliOpenCoverEntropy_le_katokLowerScaleEntropy`, `katok_romagnoliOpenCoverEntropy_sandwich`, `katok_romagnoliOpenCoverEntropy_sandwich_of_diam_lt`), giving the 4-way theorem `mainTheorem_continuous` using `hRomagnoliUpperMetricMeanDimPot` and `hRomagnoliLowerMetricMeanDimPot`.
  2. When `e : X ≃ₜ X` is a homeomorphism, the `openCoverMeasureEntropy` sandwiches hold (`openCoverMeasureEntropy_le_katokLowerScaleEntropy_homeomorph`, `katok_openCoverMeasureEntropy_sandwich_homeomorph`, `katok_openCoverMeasureEntropy_sandwich_homeomorph_of_diam_lt`), yielding the full 5-way theorems `mainTheorem_homeomorph_upper` and `mainTheorem_homeomorph_lower`.

---

### 2. Lemma 3.5 (`main.tex` lines 633–637, citing `[CL23, Proposition 1.3]`): Transposed `(δ, ε)` Arguments, Sign Hypothesis `ψ ≥ 0`, and Omitted Oscillation Term `- Var(ψ, ε) log(1 / ε)`

- **Compiled statement (`arXiv:2407.15027v1`)**: For any TDS `(X, f)`, `μ ∈ ℳ_f^e(X)`, `ε > 0`, `δ ∈ (0, 1)`, and `ψ ∈ C(X, ℝ)`, the lemma asserts:
  $$\lim_{\delta \to 0} \liminf_{n \to \infty} \frac{1}{n} \log N_n^\mu\left(\psi, \frac{\delta}{2}, \varepsilon\right) \ge \lim_{\delta \to 0} \underline{h}_\mu(f, \delta, \varepsilon) + \left(\log \frac{1}{4\varepsilon}\right) \int \psi \, d\mu$$
  and the corresponding `limsup` / `h̄_μ(f, δ, ε)` bound.
- **Discrepancies under standing assumptions**: Even for invertible homeomorphisms satisfying `Dynamics.HasSpecification`, three adjustments are required:
  1. **Argument transposition `(δ, ε)` vs `(ε, δ)`**: relative to the scale-entropy definition in `main.tex` line 617 (`h̄_μ(f, ε, δ)`, scale first, measure tolerance second), lines 635–636 place `δ` in the scale slot and `ε` in the measure-tolerance slot. Counterexample `counterexample_potential_span_swapped_args` (`ScaleCounterexamples.lean`) on the `(1 / 10)`-rescaled two-sided binary shift `(ScaledBitShiftSpace, scaledBitShift)` (a homeomorphism with `Dynamics.HasSpecification` and ergodic uniform Bernoulli measure `scaledBitMeasure` of KS entropy `log 2`) takes `ψ = 0 ≥ 0` and `ε = 1 / 2`: for all `δ ∈ (0, 1)` and `n`, `(1 / n) log N_n^μ(0, δ / 2, 1 / 2) = 0`, whereas `lim_{δ → 0⁺} h̲_μ(f, δ, 1 / 2) = lim_{δ → 0⁺} h̄_μ(f, δ, 1 / 2) = log 2 > 0`.
  2. **Nonnegativity `ψ ≥ 0` from the Section 2.2 reduction**: passing from `log(1 / ε)` in `N_n^μ` to `log(1 / (4ε))` on `∫ ψ dμ` uses `ψ ≥ 0` (`main.tex` line 214). Counterexample `counterexample_potential_span_neg_potential` (`ScaleCounterexamples.lean`) on `(ScaledBitShiftSpace, scaledBitShift)` with constant `ψ = -1` and `ε = 1 / 2` gives `(1 / n) log N_n^μ(-1, δ / 2, 1 / 2) = -log 2` while `0 + log(1 / 2) ∫ (-1) dμ = +log 2 > -log 2`.
  3. **Omitted `- Var(ψ, ε) log(1 / ε)` remainder**: comparing `S_n ψ(x)` against `S_n ψ(y)` across `(n, ε)`-balls for non-constant `ψ ≥ 0` subtracts `potentialOsc ψ ε * Real.log (1 / ε)`. Counterexample `counterexample_potential_span_nonconstant_nonneg` (`OscillationCounterexamples.lean`) on the `(1 / 1000)`-rescaled two-sided binary shift `(TinyBitShiftSpace, tinyBitShift)` with `tinyBitIndicator ≥ 0`, `ε = 1 / 80` (`4 ε < 1`), and `Var(tinyBitIndicator, 1 / 80) = 1` shows that `(1 / n) log N_n^μ(ψ, δ / 2, ε) = 0` and `h̲_μ = h̄_μ = 0`, while `0 + log(1 / (4ε)) ∫ ψ dμ > 0`.
- **Adjusted formulation (`MeasureEntropy.lean`)**: `katokLowerScaleEntropy_add_four_mul_le_liminf_katokScaledSpanSum` and `katokUpperScaleEntropy_add_four_mul_le_limsup_katokScaledSpanSum` assume `0 ≤ ψ`, restore the `(f, ε, δ)` argument order, and include `- potentialOsc ψ ε * Real.log (1 / ε)` (which vanishes after dividing by `log(1 / ε)` as `ε → 0⁺` by uniform continuity of `ψ`).

---

### 3. Lemma 3.21 (`main.tex` line 1076) and Proof Inequality (`main.tex` line 1108): Omitted `log(1 / (5 ε₀))` Factor on `Var(ψ, ε₀)`

- **Compiled statement (`arXiv:2407.15027v1`)**: With `C := inf_{diam ξ < 5 ε₀} h_μ(f, ξ) + log(1 / (5 ε₀)) ∫ ψ dμ`, Lemma 3.21 (`main.tex` line 1076) writes:
  $$\limsup_{k \to \infty} \mu_k\left(B_n\left(q, \frac{\varepsilon_0}{2}\right)\right) \le \exp\left\{-n\left(C - 6\gamma - \mathrm{Var}(\psi, \varepsilon_0)\right) + S_n\psi(q) \cdot \log\frac{1}{5\varepsilon_0}\right\},$$
  and `main.tex` line 1108 correspondingly concludes `C ≤ M_{ε₀/2}(f, K_α, d, ψ) + 6γ + Var(ψ, ε₀)` (note also `2 Var(ψ, ε₀)` on line 1085).
- **Discrepancy under standing assumptions**: In Lemma 3.18 (`main.tex` line 1006), the factor `log(1 / (5 ε₀))` multiplies the entire parenthesis including `2 n Var(ψ, ε₀)`. Dropping `log(1 / (5 ε₀))` from the oscillation term at line 1083 produces a strictly smaller bound whenever `log(1 / (5 ε₀)) > 1` (required at line 650) and `Var(ψ, ε₀) > 0`.
- **Compiling counterexample (`OscillationCounterexamples.lean`)**: `counterexample_riesz_ball_omitted_log_oscillation` on `(TinyBitShiftSpace, tinyBitShift)` with `φ = 0`, `α = 0`, `ψ = tinyBitIndicator ≥ 0`, `ε₀ = 1 / 160` (`log(1 / (5 ε₀)) = 5 log 2 > 1`), `μ = tinyBitMeasure ∈ invMeasureLevelSet`, `γ = 1 / 100`, and `q = tinyBitZero ∈ K₀` proves that `C = (5 / 2) log 2`, `Var(ψ, ε₀) = 1`, `C - 6γ - Var(ψ, ε₀) > 0`, and for **every** sequence of Borel probability measures `μs : ℕ → ProbabilityMeasure TinyBitShiftSpace` and every `n ≥ 1`, `bowenBall ⇑tinyBitShift n q (ε₀ / 2)` meets `K₀` while
  $$\exp\left(-n(C - 6\gamma - \mathrm{Var}(\psi, \varepsilon_0)) + S_n\psi(q)\log\frac{1}{5\varepsilon_0}\right) < 1 = \limsup_{k \to \infty} \mu_k\left(B_n\left(q, \frac{\varepsilon_0}{2}\right)\right),$$
  as well as `M_{ε₀/2}(f, K₀, d, ψ) + 6γ + Var(ψ, ε₀) = 6γ + 1 < C`.
- **Adjusted formulation (`MoranBallBounds.lean`, `MoranPressure.lean`)**: `limsup_moranTreeProbMeasure_bowenBall_le` retains the exact factor `potentialOsc ψ ε₀ * Real.log (1 / (5 * ε₀))` in the exponent (sharpening `main.tex` line 1085's `2 Var(ψ, ε₀)` to coefficient `1`), and `hRomagnoliScalePot_le_bowenPotCrit_add` / `hScalePot_le_bowenPotCrit_add_homeomorph` carry `potentialOsc ψ (10 * ε) * Real.log (1 / (10 * ε))` (with `5 * ε₀ = 10 * ε`), which vanishes relative to `Real.log (1 / (10 * ε))` as `ε → 0⁺`, leaving Proposition 3.6 intact.

## Source & Attribution

- **Title**: *Multifractal level sets and metric mean dimension with potential*
- **Author(s)**: Tianlong Zhang, Ercai Chen, Xiaoyao Zhou
- **Copyright**: Copyright © 2024 Tianlong Zhang, Ercai Chen, Xiaoyao Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.15027 (`arXiv:2407.15027`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

**Formalized Version**: `arXiv:2407.15027v1` (2024-07-20, `main.tex`).

## Scope

This formalization is proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems, zero `sorry`s, and 100% of declarations placed inside `namespace Papers.arxiv_2407_15027` built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

Every compiled definition, intermediate lemma, proposition, and theorem in `main.tex` is formalized in both upper and lower versions:

1. **General continuous transformations (`mainTheorem_continuous_upper`, `mainTheorem_continuous_lower`, `mainTheorem_continuous`)**: on a compact Borel metric space `(X, d)` with continuous `f : X → X` satisfying `Dynamics.HasSpecification f` and continuous observables `φ, ψ : X → ℝ`, the Bowen, packing, `Λ_φ`, and Romagnoli small-diameter open-cover variational metric mean dimensions with potential of `birkhoffLevelSet f φ α` coincide unconditionally for all `α : ℝ` (evaluating to `⊥` when `birkhoffLevelSet f φ α = ∅`, and collapsing to `⨆ μ ∈ invMeasureLevelSet f φ α, ((∫ x, ψ x ∂μ : ℝ) : EReal)` when `Dynamics.coverEntropy f Set.univ < ⊤` and `birkhoffLevelSet f φ α` is nonempty).
2. **Homeomorphisms (`mainTheorem_homeomorph_upper`, `mainTheorem_homeomorph_lower`)**: when `e : X ≃ₜ X` is a homeomorphism satisfying `Dynamics.HasSpecification ⇑e`, both the Romagnoli open-cover variational functionals (`hRomagnoliUpperMetricMeanDimPot`, `hRomagnoliLowerMetricMeanDimPot`) and the small-diameter measurable-partition variational functionals (`hUpperMetricMeanDimPot`, `hLowerMetricMeanDimPot`) agree with the Bowen, packing, and `Λ_φ` metric mean dimensions with potential. As documented in `## Formalization Notes`, using Romagnoli open-cover entropy for non-invertible maps accounts for the invertibility obstruction in Lemma 3.4.
3. **Concrete infinite-entropy intended-domain evaluation (`ShiftEvaluation.lean`, `MainTheorem.lean`)**: on the two-sided Hilbert-cube shift `([0, 1]^ℤ, unitCubeShift)` (`Dynamics.upperMetricMeanDim = 1`), all Theorem 1.1 hypotheses hold jointly for `φ(x) = x₀`, `α = 1 / 2` (proper nonempty `K_{1/2}`), and every affine potential `ψ(x) = a * x₀ + c`, evaluating all ten upper and lower quantities to `((1 + a / 2 + c : ℝ) : EReal)`.

## Module Map

| Module | Source Coverage (`main.tex`, `arXiv:2407.15027v1`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2407_15027.Defs` | §2, §2.1–2.2 (Propositions 2.1–2.2), Lemma 3.22 | `bowenUpperMetricMeanDimPot`, `bowenLowerMetricMeanDimPot`, `le_bowenPotCrit_of_limsup_measure_bowenBall_le_five` |
| `Papers.arxiv_2407_15027.Packing` | §2.3 (Propositions 2.3–2.4), §3 (`[YCZ22, Prop 3.4]`) | `packingUpperMetricMeanDimPot`, `packingLowerMetricMeanDimPot`, `bowenUpperMetricMeanDimPot_le_packingUpperMetricMeanDimPot` |
| `Papers.arxiv_2407_15027.LevelSets` | §2.4 (Proposition 2.5, (2.1)–(2.2)), Proposition 3.1 | `lambdaUpperMetricMeanDimPot`, `lambdaLowerMetricMeanDimPot`, `bowenUpperMetricMeanDimPot_le_lambdaUpperMetricMeanDimPot` |
| `Papers.arxiv_2407_15027.PackingLevelSet` | §2.5 (`H_φ` functionals), §3 Proposition 3.2 | `invMeasureLevelSet`, `hRomagnoliUpperMetricMeanDimPot`, `hUpperMetricMeanDimPot`, `packingUpperMetricMeanDimPot_le_lambdaUpperMetricMeanDimPot` |
| `Papers.arxiv_2407_15027.MisiurewiczLevelSet` | §2.5 comparison, §3 Proposition 3.3 | `romagnoliSmallDiamEntropy_five_mul_le_smallDiamPartitionEntropy`, `lambdaUpperMetricMeanDimPot_le_hRomagnoliUpperMetricMeanDimPot` |
| `Papers.arxiv_2407_15027.MeasureEntropy` | §3 Lemmas 3.4, 3.5, 3.7, 3.8 | `katok_romagnoliOpenCoverEntropy_sandwich`, `katok_openCoverMeasureEntropy_sandwich_homeomorph`, `katokUpperScaleEntropy_add_four_mul_le_limsup_katokScaledSpanSum`, `exists_ergodic_convex_comb_romagnoli_pot` |
| `Papers.arxiv_2407_15027.ScaleCounterexamples` | Standing-assumption counterexamples for Lemmas 3.4 and 3.5 | `exists_counterexample_cover_entropy_upper`, `counterexample_potential_span_swapped_args`, `counterexample_potential_span_neg_potential` |
| `Papers.arxiv_2407_15027.OscillationCounterexamples` | Standing-assumption counterexamples for Lemmas 3.5 and 3.21 | `counterexample_potential_span_nonconstant_nonneg`, `counterexample_riesz_ball_omitted_log_oscillation` |
| `Papers.arxiv_2407_15027.MoranGluing` | §3 lines 727–779 (single-stage gluing & Lemma 3.9) | `IsSpecGap`, `moranStagePartSum`, `exists_moran_stage_glued_finset` |
| `Papers.arxiv_2407_15027.MoranStages` | §3 lines 740–808 (Lemma 3.9 sequences, `{N_k}`, `c_k`, `t_k`) | `exists_moran_stage_seq_romagnoli`, `exists_moran_stage_seq_homeomorph`, `moranRepCount`, `moranTreeTime` |
| `Papers.arxiv_2407_15027.MoranTree` | §3 lines 783–942 (Lemmas 3.10–3.14) | `moranTreeMap`, `moranFractal`, `moranFractal_nonempty`, `moranFractal_subset_birkhoffLevelSet` |
| `Papers.arxiv_2407_15027.MoranBallBounds` | §3 lines 946–1089 (Lemmas 3.15–3.21) | `moranTreeProbMeasure`, `measure_moranFractal_eq_one_of_mapClusterPt`, `limsup_moranTreeProbMeasure_bowenBall_le` |
| `Papers.arxiv_2407_15027.MoranPressure` | §3 lines 1107–1121 (Proposition 3.6) | `invMeasureLevelSet_nonempty_iff_birkhoffLevelSet_nonempty`, `hRomagnoliUpperMetricMeanDimPot_le_bowenUpperMetricMeanDimPot`, `hUpperMetricMeanDimPot_le_bowenUpperMetricMeanDimPot` |
| `Papers.arxiv_2407_15027.ShiftEvaluation` | Intended-domain `[0, 1]^ℤ` verification & exact evaluation | `UnitCubeShiftSpace`, `unitCubeShift`, `hLowerMetricMeanDimPot_unitCubeLinearPot_eq`, `hUpperMetricMeanDimPot_unitCubeLinearPot_eq` |
| `Papers.arxiv_2407_15027.MainTheorem` | §1 Theorem 1.1, §4 empty & finite-entropy collapses | `mainTheorem_continuous`, `mainTheorem_homeomorph_upper`, `mainTheorem_homeomorph_lower`, `mainTheorem_finite_coverEntropy_upper`, `mainTheorem_unitCubeShift_upper` |

## Formalization & Source Typo Notes

In addition to the counterexample-backed statement discrepancies recorded in `## Formalization Notes`, the formalization resolves several minor proof-argument gaps and typographical slips in `main.tex` (`arXiv:2407.15027v1`):

- **Proposition 3.2 (`main.tex` lines 469–482)**: `packingPotPremeasure` takes a supremum over countable disjoint closed Bowen-ball packings with variable horizons `n_p ≥ N` rather than a common fixed horizon `n`. `PackingLevelSet.lean` handles variable horizons directly via `packingPotCrit_le_gammaUpperScale` (`limsup_{n → ∞}`) combined with specification block-gluing (`gammaUpperScale_two_mul_le_gammaScale_of_nonneg`).
- **Proposition 3.3 (`main.tex` lines 548–604)**: choosing a single `μ^{(j)}`-null-boundary partition `ξ(j)` lower-bounds `h_{μ^{(j)}}(f, ξ(j))` rather than the infimum over *all* measurable partitions of diameter `< ε_j`. `MisiurewiczLevelSet.lean` repairs this internally by approximating any measurable partition `ξ` of diameter `< ε` within arbitrary conditional-entropy tolerance `η > 0` by a `ν`-null-frontier partition (`gammaScale_le_hScalePot`, `lambdaUpperMetricMeanDimPot_le_hUpperMetricMeanDimPot`).
- **Glued vs. unglued `M_k` (`main.tex` lines 739, 961) & lookahead index (`line 781`)**: `MoranGluing.lean` and `MoranStages.lean` distinguish the unglued block product from the glued partition sum `moranStagePartSum` using uniform continuity of `ψ` across the shadowing gaps, and dominate both `(n_{k+1} + m_{k+1}) / N_k` and `(t_k + m_{k+1}) / N_{k+1}` via `moranRepCount`.
- **Minor LaTeX notation typos**: `main.tex` line 249 prints `P_ε(f, Z, s, d, ψ)` instead of `P_ε(f, Z_i, s, d, ψ)` in the cover sum; line 325 prints `\logf` (`\log(1/ε)`); line 478 prints `\Lambda_φ^ψ` instead of `\Gamma_φ^ψ`; lines 908 and 923 write `ε₀ / 2^{k+4}` where `< ε₀ / 2^{k+5}` holds (`moranFractal_subword_bowenDist_lt`), and line 922 includes a redundant `+ m_{k+1} |α|`.

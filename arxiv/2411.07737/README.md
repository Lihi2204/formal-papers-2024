# Extinction Moment Asymptotics of a Critical BBPRE

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled text of `paper.tex` (`arXiv:2411.07737v1`, A. P. Zhiyanov & A. V. Shklyaev).

### 1. Exponential weight in Lemmas 4 and 6 (`lemma:step-bound`, `lemma:residual-bound`)

- **Location (`arXiv:2411.07737v1`)**: Lemma 4 (`lemma:step-bound`, lines 391–435) and Lemma 6 (`lemma:residual-bound`, lines 497–518).
- **Note**: In the definitions of `ζ_n` and `ω_n^1, ω_n^2, ω_n^3` (lines 285–291),
  `e^{ζ_n} ≥ ω_n^1 + ω_n^2 + ω_n^3`. The upper bounds on lines 413 and 427 multiply `ρ^{1+δ}(η_n)` by `(E_η φ_n + E_η μ_n)` and `λ^{1+δ}(η_n)` by `(E_η |φ_n - E_η φ_n|^{1+δ} + E_η |μ_n - E_η μ_n|^{1+δ})`, which are products of `ω_n^1` with `ω_n^2` and `ω_n^3` bounded by `(ω_n^1 + ω_n^2 + ω_n^3)^2 ≤ e^{2 ζ_n}`, rather than `e^{ζ_n}` alone. Likewise, Lemma 6 inherits `e^{2 ζ_i}` in place of `e^{ζ_i}` inside the sum.
- **Lean 4 counterexample and formalization**: [`exists_counterexample_single_zeta_step_and_residual_bound`](Papers/arxiv_2411_07737/MonogamousModel.lean) constructs an explicit critical BBPRE satisfying C1–C7 (`α = 1 / 2`, `β = 3`, `1 < α⁻¹ < β`) for which, for every `c > 0`, both the `e^{ζ_n}` form of Lemma 4 and the `e^{ζ_i}` form of Lemma 6 fail on a set of environments of strictly positive probability. Replacing `e^{ζ_n}` by `e^{2 ζ_n}` restores both inequalities ([`integral_bbpreResidualEnv_rpow_le`](Papers/arxiv_2411_07737/QuenchedBounds.lean), [`integral_bbpreEnv_sub_mul_exp_rpow_le`](Papers/arxiv_2411_07737/QuenchedBounds.lean)), and downstream Lemmas 8–9 and Theorem 1 proceed identically using `E |2 ζ_n|^{1+β} < ∞`.

### 2. Moment exponent range `1 + δ ≤ 2` (`1 / 2 ≤ α`) in standalone Lemmas 4 and 6

- **Location (`arXiv:2411.07737v1`)**: Remark 1 (lines 269–272), Lemma 4 (`lemma:step-bound`, lines 391–435), and Lemma 6 (`lemma:residual-bound`, lines 497–518).
- **Note**: The proofs of Lemma 4 (line 425) and Lemma 5 invoke the Marcinkiewicz–Zygmund inequality (Lemma 3, `lemma:zygmund-marcinkiewicz`), which holds for exponent `p = 1 + δ = α⁻¹ ∈ [1, 2]`, i.e., `1 / 2 ≤ α < 1`. Remark 1 explicitly narrows `α` only so that `α⁻¹ < β`, without simultaneously requiring `1 / 2 ≤ α`. When `0 < α < 1 / 2` (`1 + δ > 2`), centered i.i.d. sums have `(1 + δ)`-th moments scaling as `m^{(1+δ)/2}` rather than `m` (e.g., `E_η |R_1|^{1+δ}` grows like `N_0^{(1+δ)/2}` rather than linearly in `N_0`), so Lemmas 4 and 6 as standalone statements for a fixed `α < 1 / 2` do not hold linearly in `N_0`, even with `e^{2 ζ_n}`.
- **Lean 4 counterexample and formalization**: [`exists_counterexample_small_alpha_step_and_residual_bound`](Papers/arxiv_2411_07737/MonogamousModel.lean) constructs a critical BBPRE on standard monogamous mating (`α = 1 / 3`, `β = 4`, `1 < α⁻¹ = 3 < β`) satisfying C1–C7 for which, for every `c > 0`, there exist `N ≥ 1` and a positive-probability environment event violating both Lemma 4 and Lemma 6 (even with `2 * ζ_n`). As noted in [`exists_wlog_alpha_exponent`](Papers/arxiv_2411_07737/Model.lean), increasing `α` to `α' ∈ [max α (1 / 2), 1)` with `(α')⁻¹ < β` preserves Condition C4 and all moment conditions C6, so Lemmas 8–9 and Theorem 1 remain valid without restriction for every `0 < α < 1` ([`tendsto_scaledExtinctionTime_levyMeasure`](Papers/arxiv_2411_07737/ExtinctionAsymptotics.lean)).

### 3. Implicit non-degeneracy hypothesis `σ² = Var(ξ_n) > 0` in C7, Lemma 7, and Theorem 1

- **Location (`arXiv:2411.07737v1`)**: Condition C7 (`cond:bbpre-criticality`, lines 311–316), Lemma 7 (`lemma:rw-descent-asymptotics`, lines 528–538), and Theorem 1 (`theorem:main`, lines 364–379).
- **Note**: Condition C7 states criticality solely as `E ξ_n = 0`, whereas the limiting density `p_χ(t)` in Lemma 7 and Theorem 1 divides by `σ² = Var(ξ_n)` and applies Donsker's invariance principle scaled by `σ √n`, implicitly requiring `σ² > 0`. When `σ² = 0` (for example, deterministic replacement `1` female and `1` male per couple under standard monogamous mating), `ξ_n ≡ 0`, `N_n = N` identically, and extinction never occurs.
- **Lean 4 counterexample and formalization**: [`exists_counterexample_zero_variance_critical_bbpre`](Papers/arxiv_2411_07737/MonogamousModel.lean) constructs a valid BBPRE on `stdMonogamousMating` satisfying C1–C6 and literal C7 (`E ξ_0 = 0`, `Var(ξ_0) = 0`) where `extinctionTime = ⊤` for all `N ≥ 1`, `rwHittingTime = ⊤` for all `N ≥ 3`, and neither scaled time admits any limiting probability distribution on `ℝ`. [`IsCriticalNonDegenerate`](Papers/arxiv_2411_07737/Model.lean) explicitly pairs `E[ξ_0] = 0` with `0 < Var[ξ_0]`, under which Lemma 7 and Theorem 1 hold verbatim.

## Source & Attribution

- **Title**: *On Asymptotic Behavior of Extinction Moment of Critical Bisexual Branching Process in Random Environment*
- **Author(s)**: A. P. Zhiyanov, A. V. Shklyaev
- **Copyright**: Copyright © 2024 A. P. Zhiyanov, A. V. Shklyaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07737 (`arXiv:2411.07737v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes every definition, technical condition (C1–C7, Remarks 1–2), auxiliary lemma (Lemmas 1–3), intermediate bound (Lemmas 4–9), and main theorem (Theorem 1) in `paper.tex` (`arXiv:2411.07737v1`), together with the standard mating schemes (monogamous, unbounded polygamous, controlled/simple branching), a joint non-degenerate two-sex monogamous critical BBPRE realization, and compiling counterexamples for three minor discrepancies noted in `## Formalization Notes`.

All declarations live strictly inside `namespace Papers.arxiv_2411_07737` and are verified with zero `sorry`s purely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Three statement discrepancies in `arXiv:2411.07737v1` — the `exp(2 * ζ_n)` factor and `1 + δ ≤ 2` (`1 / 2 ≤ α`) hypothesis in standalone Lemmas 4 and 6 (avoided in Lemmas 8–9 and Theorem 1 via Remark 1, so Theorem 1 holds for all `0 < α < 1`), and the standing non-degeneracy hypothesis `0 < Var[ξ_n]` (`σ² > 0`) in Condition C7 / Lemma 7 / Theorem 1 — are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2411_07737`](Papers/arxiv_2411_07737/) | Public entry re-exporting all seven formalization modules |
| [`Auxiliary`](Papers/arxiv_2411_07737/Auxiliary.lean) | Lemmas 1–3 (`tendsto_rpow_mul_measureReal_gt_zero`, convexity power-sum bound, Marcinkiewicz–Zygmund inequality) and Brownian infimum / Lévy CDF bridge via Donsker & reflection law |
| [`Model`](Papers/arxiv_2411_07737/Model.lean) | Mating conditions C1–C4 (`IsSuperadditiveMating`, `HasLipApproxMating`), BBPRE recursion & extinction time `τ`, conditional offspring product kernel `IsBBPRE`, `condExp`/`condDistrib` bridges, walk `S_n`, scales `ξ_n`/`ζ_n`, C5–C7, Remarks 1–2 (`exists_wlog_alpha_exponent`, `integrable_zeta_of_component_moments`) |
| [`RandomWalkHitting`](Papers/arxiv_2411_07737/RandomWalkHitting.lean) | Hitting time `θ`, almost-sure finiteness, Lemma 7 (`tendsto_rwScaledHittingTime_levyMeasure`), strong Markov shift invariance of post-`θ` walk increments, and `eq:extinction-upper-conv` |
| [`QuenchedStep`](Papers/arxiv_2411_07737/QuenchedStep.lean) | Environment/offspring shift operators, generation-wise product disintegration, superadditive homogenization, single-step residual & expectation bounds |
| [`QuenchedBounds`](Papers/arxiv_2411_07737/QuenchedBounds.lean) | Bochner, `condDistrib`, and `condExp` formulations of Lemmas 4–6 (`lemma:step-bound`, `lemma:bbpre-expectation`, `lemma:residual-bound`) and shifted-start bound (`measureReal_bbpreEnv_add_pos_and_le`) |
| [`ExtinctionAsymptotics`](Papers/arxiv_2411_07737/ExtinctionAsymptotics.lean) | Closed-form limiting density `extinctionLimitDensity`, `ae_extinctionTime_lt_top`, BBPRE Lemma 7, quenched deviation tails, Lemma 9 (`tendsto_measureReal_bbpre_hittingTime_pos`), Lemma 8 (`tendsto_measureReal_bbpre_hittingTime_add_pos_zero`), and Theorem 1 (`tendsto_scaledExtinctionTime_levyMeasure`) |
| [`MonogamousModel`](Papers/arxiv_2411_07737/MonogamousModel.lean) | Polygamous, generalized/standard monogamous, controlled/simple branching mating functions (`not_hasLipApproxMating_polygamousMating`), canonical `compProd` realization, joint two-sex witness `exists_nondegenerate_monogamous_bbpre`, and three formalization notes counterexamples |

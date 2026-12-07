# Stability of Long-Run Functionals with Respect to Stationary Markov Controls (`arXiv:2412.00587`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Every compiled discrepancy in `main.tex` is documented in `## Formalization Notes` and falls into the repairable / scope-clarification category:
1. **Lemma 1 (`main.tex:141–159`)**: requires uniform convergence on compact subsets (used at `main.tex:153`) rather than pointwise convergence alone (`feller_pointwise_convergence_counterexample` vs `tendsto_integral_invariant_of_feller_tight`).
2. **Theorem 2 (`main.tex:275–280`)**: under `(ME)` with `m ≥ 2`, uniform boundedness of span and global contraction hold for `(Ψ^{u, α})^m` and `(Ψ^{u, α})^{m+1}` rather than a single step `Ψ^{u, α}` (`twoStepMinorization_unbounded_single_step_span` vs `spanNorm_iterate_riskBellmanOp_le`, `spanNorm_iterate_riskBellmanOp_sub_le`).
3. **Proposition 5 (`main.tex:455–459`)**: `(EC)` provides second-moment bounds on `τ_R` only for `x ∈ R` (`prop5_out_of_R_counterexample` gives a counterexample at `x₀ = 3 ∉ R` under `(EC)`, `(ER)`, and `(m1)`), so convergence of expected cycle sums is proved for `x ∈ R`, which suffices for Theorem 4.
4. Minor notational and range remarks (Remark 1 vs Section 4 `R`, Proposition 3 `k ≥ 1`, Theorem 4 `\label{r1}` hypotheses, and Section 5 proof subscripts/absolute values) are recorded in `## Formalization Notes`.

This file records the mathematical discrepancies identified during the Lean 4 formalization of Lukasz Stettner, *Stability of long run functionals with respect to stationary Markov controls*, `arXiv:2412.00587` (`main.tex`), together with the corresponding counterexamples and amended statements. All counterexample theorems are verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 1: Pointwise vs. Uniform Convergence on Compact Sets (`main.tex:141–159`)

- **Source claim (`main.tex:141–142`)**: Assumes that the controlled Markov kernel `(x, a) ↦ P^a(x, ·)` is Feller, each continuous control `v` admits a unique invariant probability measure `π^v`, continuous controls `u_n, u : E → U` satisfy pointwise convergence `u_n(x) → u(x)` for each `x ∈ E`, and `{π^{u_n}}` is tight, concluding `π^{u_n}(f) → π^u(f)` for every `f ∈ C_b(E)`.
- **Note**: On a compact metric space, pointwise convergence of continuous functions `u_n → u` does not ensure uniform convergence on compact sets `K`,
  $$\sup_{x \in K} \left| \int_E f(y)\,P^{u_n(x)}(x, dy) - \int_E f(y)\,P^{u(x)}(x, dy) \right| \to 0,$$
  which is invoked in estimate `(153)` of the paper's proof (`main.tex:153`). Without uniform convergence on compact sets (or equicontinuity), the stated conclusion does not hold in general.
- **Lean counterexample**: `Papers.arxiv_2412_00587.feller_pointwise_convergence_counterexample` (`Papers/arxiv_2412_00587/ErrataExamples.lean`), on `E = U = [0, 1]`, with Feller kernel `P^a(x, ·) = (1/2) δ_0 + (1/2) δ_a`, limit control `u ≡ 0` (`π^u = δ_0`), and continuous tent controls
  $$u_n(x) = \max\bigl(0,\, 1 - (n + 2)\lvert x - 1/(n + 3)\rvert\bigr).$$
  Here `u_n(x) → 0` pointwise everywhere, every measurable control has a unique invariant probability measure (`(UE)` holds with `Δ = 1/2`), `{π^{u_n}}` is tight, and `π^{u_n} = (4/7) δ_0 + (2/7) δ_{1/(n+3)} + (1/7) δ_1`, so `∫ y π^{u_n}(dy) → 1/7 ≠ 0 = ∫ y π^u(dy)` for `f(y) = y`.
- **Formalization**: `Papers.arxiv_2412_00587.tendsto_integral_invariant_of_feller_tight` (`Papers/arxiv_2412_00587/AverageRewardUE.lean`), strengthening pointwise convergence `u_n(x) → u(x)` to uniform convergence on compact sets (`∀ K, IsCompact K → TendstoUniformlyOn u_n u atTop K`), matching the proof at `main.tex:153`.

---

### 2. Theorem 2: Single-Step vs. Iterated Bellman Bounds when `(ME)` Holds with `m ≥ 2` (`main.tex:275–296`)

- **Source claim (`main.tex:279`)**: States that under `(UE)` and `(ME)` (for integer `m ≥ 1`), the single-step risk-sensitive Bellman operator `Ψ^{u, α}` maps `B(E)` into a subset with span norm strictly below a `u`-independent constant `\tilde{K}` and is a global contraction in the span norm.
- **Note**: When the minorization-equivalence hypothesis `(ME)` holds for `m ≥ 2` steps rather than `m = 1`, a single application `Ψ^{u, α}` need neither map `B(E)` into a `u`-uniformly span-bounded set nor act as a global contraction in the span norm. (In addition, `main.tex:292` prints `+ \Psi^{u,\alpha} g_1(x_2)` in place of `+ \Psi^{u,\alpha} g_2(x_2)`.)
- **Lean counterexample**: `Papers.arxiv_2412_00587.twoStepMinorization_unbounded_single_step_span` (`Papers/arxiv_2412_00587/ErrataExamples.lean`), on `E = Bool`, `U = Unit`, with transition kernel `P(false, ·) = δ_true` and `P(true, ·) = (1/2) δ_false + (1/2) δ_true` (`f ≡ 0`, `α = 1`). This kernel satisfies `(UE)` with `Δ = 1/2 < 1` and `(ME)` with `m = 2, K = 2`, yet for `g_M(b) = if b then 0 else M`:
  1. `spanNorm (Ψ^{u, 1} g_M) ≥ M - log 2` is unbounded as `M → ∞`, and
  2. `spanNorm (Ψ^{u, 1} g_{M+1} - Ψ^{u, 1} g_M) = log((exp(M+1)+1)/(exp(M)+1)) → 1` while `spanNorm (g_{M+1} - g_M) = 1`.
- **Formalization**:
  - One-step local span contraction under `(UE)` holds as stated: `Papers.arxiv_2412_00587.spanNorm_riskBellmanOp_sub_le` (`Papers/arxiv_2412_00587/RiskSensitiveBellman.lean`).
  - Under `(ME)` for general `m ≥ 1`, the `m`-fold iterate `(Ψ^{u, α})^m` maps bounded measurable functions into `{h | spanNorm h ≤ 2 m M_f + (log K) / |α|}` (`spanNorm_iterate_riskBellmanOp_le`, reducing to one step when `m = 1` in `spanNorm_riskBellmanOp_le_of_minorization_one`), and the `(m + 1)`-fold iterate `(Ψ^{u, α})^{m+1}` is a global span contraction (`spanNorm_iterate_riskBellmanOp_sub_le` in `Papers/arxiv_2412_00587/RiskSensitiveSolution.lean`).
  - Applying Banach's fixed-point theorem to `(Ψ^{u, α})^{m+1}` gives Corollary 1 (`exists_riskBellman_solution`) and all subsequent Section 3 and Section 5 results without alteration.

---

### 3. Proposition 5: Domain of Starting States `x ∈ R` vs. `x ∈ E` (`main.tex:455–459`)

- **Source claim (`main.tex:455–459`)**: Under `(EC)` and `(m1)`, states convergence of `E_x^{u_n}[∑_{i=0}^{τ_R - 1} f_n(X_i^{u_n})] → E_x^u[∑_{i=0}^{τ_R - 1} f(X_i^u)]` for all `x ∈ E`.
- **Note**: Condition `(EC)` (`main.tex:381`) bounds `sup_{x ∈ R} sup_{u} E_x^u[(τ_R)^2] < ∞` only for initial states `x ∈ R` (and does not constrain `E_x^u[τ_R]` for `x ∉ R`; `(PR)` is not assumed in Proposition 5 and bounds `D_R` rather than `τ_R`). Thus the uniform tail bound `main.tex:462` holds directly for `x ∈ R`, whereas convergence at `x ∉ R` can fail under `(EC)` and `(m1)` even with `(ER)` and almost surely finite integrable `τ_R`.
- **Lean counterexample**: `Papers.arxiv_2412_00587.prop5_out_of_R_counterexample` (`Papers/arxiv_2412_00587/ErrataExamples.lean`), on `E = ℕ` (`PolishSpace`), `U = [0, 1]` (`CompactSpace`, `Nontrivial`), concentric open balls `R = Metric.ball 0 (1 / 2) = {0}` and `R₁ = Metric.ball 0 (3 / 2) = {0, 1}`, deterministic transitions `0, 1 ↦ δ_2`, `2, 4 ↦ δ_0`, `k + 5 ↦ δ_{k + 4}`, and action-dependent branching `3 ↦ (1 - a) δ_0 + a δ_{if a = 0 then 0 else ⌈1 / a⌉ + 3}`, with continuous controls `u_n(x) = 1 / (n + 2) → 0 = u(x)` and `f_n = f ≡ 1`. Here `(EC)` holds with `M₂ = 4`, `(ER)` holds with `Δ_R = 0`, `(m1)` holds, and `τ_R < ∞` a.s. (and integrable) from every state, yet at `x₀ = 3 ∉ R`,
  $$E_3^{u_n}\!\left[\sum_{i=0}^{\tau_R - 1} 1\right] = E_3^{u_n}[\tau_R] = 2 \not\to 1 = E_3^u[\tau_R] = E_3^u\!\left[\sum_{i=0}^{\tau_R - 1} 1\right].$$
- **Formalized scope**: `Papers.arxiv_2412_00587.tendsto_cycleSum_integral`, `tendsto_cycleSum_iSup_abs_indicator`, and `tendsto_cycleLength_integral` (`Papers/arxiv_2412_00587/EmbeddedStability.lean`) are formalized for `x ∈ R`, which is precisely what is integrated against `μ^{u_n}, μ^u ∈ \mathcal{P}(R)` in Khasminskii's formula and Theorem 4.

---

### 4. Minor Statement, Notation, and Proof Notes (`main.tex`)

- **Proposition 3 (`main.tex:325`)**: The statement writes `k > 1`, whereas the induction base at `main.tex:337` starts at `k = 1` and the conclusion holds for all positive integers `k ≥ 1` (`tendsto_integral_exp_sum`, `tendsto_iSup_log_event_exp_ratio` in `RiskSensitiveExpSum.lean`).
- **Overloaded notation `R` (`main.tex:252` vs. `main.tex:376`)**: Remark 1 denotes the weighted ergodicity constant by `R > 0`, whereas Section 4 denotes the inner return set by `R ⊂ R_1`. Lean separates these as `weightedErgodicityConst` (`WeightedAverageReward.lean`) and `(R R₁ : Set E)` (`Defs.lean`).
- **Theorem 4 (`main.tex:475–487`)**: `main.tex:478` omits the backslash in `sup_{B ∈ E}`; additionally, total-variation convergence `\label{r1}` (`tendsto_renewalInvariantMeasure_tvDist`) depends only on `(EC)`, `(ER)`, and `(m1)`, while `(PR)` enters `\label{r2}` (`tendsto_averageRewardFunctional_of_renewal`) through `averageRewardFunctional_eq_integral_renewalInvariantMeasure`.
- **Section 5 proof typography (`main.tex:517, 526, 542, 544, 547, 549`)**:
  - `main.tex:517` writes `sup_{|α| ≤ κ} w_f^{u,α} ≤ D` in place of span norm `‖w_f^{u,α}‖_{sp} ≤ D` (written correctly at `main.tex:555`), and specializes Theorem 5's proof to `0 ≤ f ≤ 1` (covering indicator functions `1_B` in the theorem statement).
  - `main.tex:526` and `main.tex:547` omit absolute-value signs around `α` and `α_n` in the upper Hoeffding bounds `n|α|/8` and `k|α_n|/8` (needed when `α < 0`).
  - `main.tex:542, 544, 549` write `X_i^u` inside expectations under `E_x^{u_n}` instead of `X_i^{u_n}`.

## Source & Attribution

- **Title**: *Stability of long run functionals with respect to stationary Markov controls*
- **Author(s)**: Lukasz Stettner
- **Copyright**: Copyright © 2024 Lukasz Stettner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.00587 (`arXiv:2412.00587v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Formalization Scope

This folder contains a Lean 4 formalization of Lukasz Stettner, *Stability of long run functionals with respect to stationary Markov controls*, `arXiv:2412.00587` (2024-11-30). Every theorem, construction, and counterexample is placed inside `namespace Papers.arxiv_2412_00587` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

The formalization builds directly on canonical shared types and theorems from `Mathlib`, `TauCeti`, and existing `PaperLib` modules:
- Transition kernels and invariance: `ProbabilityTheory.Kernel`, `ProbabilityTheory.IsMarkovKernel`, `ProbabilityTheory.Kernel.Invariant`, `ProbabilityTheory.dobrushinCoeff`.
- Controlled chain path laws, filtrations, and shifts: `TauCeti.Probability.markovChainLaw`, `TauCeti.Probability.Filtration.piLE`, `TauCeti.Probability.shift`.
- Total variation, Prokhorov compactness, hitting times, Doeblin/weighted ergodicity, and Hoeffding's lemma: `MeasureTheory.tvDist`, `MeasureTheory.hittingAfter`, `MeasureTheory.IsTightMeasureSet`, `MeasureTheory.isCompact_closure_of_isTightMeasureSet`, `PaperLib.Probability.Coupling.DoeblinMinorization`, `PaperLib.Probability.MarkovProcess.WeightedErgodicity`, `PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights`.

All main continuity and asymptotic results of the preprint (Problems 1–6: Theorem 1, Remark 1, Corollaries 1–2, Proposition 3, Theorem 3, Khasminskii's formula, Proposition 4, Corollaries 3–4, Theorem 4, Lemma 2, Theorem 5, and Theorem 6) are proved in full. Three intermediate statement discrepancies in `main.tex` are logged in `## Formalization Notes`, accompanied by explicit counterexamples (`ErrataExamples.lean`) and sharp amended statements (`AverageRewardUE.lean`, `RiskSensitiveSolution.lean`, `EmbeddedStability.lean`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2412_00587` (`../arxiv-2412.00587.lean`) | Root module re-exporting all 16 submodules |
| `Defs` | Controlled kernels, path laws, `(UE)`, `(m1)`, `(ME)`, `(EC)`, `(ER)`, `(PR)`, `J_x`, `λ_x^{u,α}`, `I_x^α`, `spanNorm`, `riskBellmanOp`, return times, `renewalInvariantMeasure` |
| `TotalVariation` | Proposition 1 (`tendsto_integral_of_tendsto_tvDist`), Doob `(UE)` ergodicity `(eq0)` (`invariantMeasureUE`), Proposition 2 (`tendsto_iter_controlledKernel_tvDist`) |
| `AverageRewardUE` | Amended Lemma 1 (`tendsto_integral_invariant_of_feller_tight`) and Theorem 1 (`tendsto_invariantMeasureUE_tvDist`, `tendsto_averageRewardFunctional_of_UE`) |
| `WeightedAverageReward` | Remark 1 weighted ergodicity (`integrable_of_weighted_tv`, `weightedInvariantMeasure`, `tendsto_averageRewardFunctional_of_weighted_UE`) and joint witness (`weightedStability_nonvacuous_nat`) |
| `RiskSensitiveBellman` | Theorem 2 local span contraction (`spanNorm_riskBellmanOp_sub_le`) and small-`α` uniform invariant ball (`spanNorm_riskBellmanOp_smallAlpha_le`) |
| `RiskSensitiveSolution` | Theorem 2 global contraction on iterates (`spanNorm_iterate_riskBellmanOp_le`, `spanNorm_iterate_riskBellmanOp_sub_le`, `spanNorm_riskBellmanOp_le_of_minorization_one`), Corollary 1 (`exists_riskBellman_solution`), Corollary 2 (`riskBellman_solution_iterate_eq`, `abs_riskBellman_eigenvalue_sub_le`) |
| `RiskSensitiveExpSum` | Proposition 3 (`tendsto_integral_exp_sum`, `tendsto_iSup_log_event_exp_ratio`, valid for all `k ≥ 1`) |
| `RiskSensitiveControl` | Theorem 3 (`tendsto_iSup_riskSensitiveEventRate`, `tendsto_riskSensitiveCostRate`) and joint witness on `Bool × [0, 1]` (`riskSensitiveControl_nonvacuous_bool`) |
| `RiskSensitiveAsymptotics` | Lemma 2 (`log_integral_exp_mul_sub_mul_integral_bounds`), Theorem 5 (`tendsto_iSup_riskSensitiveEventRate_sub_invariantMeasureUE`), Theorem 6 (`tendsto_inv_mul_riskSensitiveCostRate_of_tendsto_zero`), and joint witness (`riskSensitiveAsymptotics_nonvacuous_bool`) |
| `EmbeddedRenewal` | Stopping times, embedded kernel `Π^u` (`embeddedReturnKernel`), `μ^u` (`embeddedInvariantMeasure`), Khasminskii invariant probability measure `π^u` (`invariant_renewalInvariantMeasure`) |
| `IteratedReturnTimes` | Real-valued cycle integrals (`integral_renewalInvariantMeasure_eq`), iterated return times `iterReturnTime`, and stopped-state distributions (`integral_stoppedValue_iterReturnTime`) |
| `CycleBlockCovariance` | Cycle-block path sums `cycleBlockSum`, `L^2` bounds under `(EC)`, and geometric cross-cycle covariance decay under `(ER)` (`abs_integral_cycleBlockSum_sub_mean_mul_le`) |
| `RenewalCycleLLN` | `O(K)` variance bound (`integral_sum_cycleBlockSum_sub_mean_sq_le`) and Cesàro ergodic law from `R` (`tendsto_cesaro_integral_renewalInvariantMeasure_of_mem_R`) |
| `EmbeddedStability` | Prefix path-law stability (`tendsto_prefixLaw_tvDist`), Proposition 4 (`tendsto_embeddedReturnMeasure_tvDist`), Corollary 3 (`tendsto_iter_embeddedReturnKernel_tvDist`), Corollary 4 (`tendsto_embeddedInvariantMeasure_tvDist`), Proposition 5 on `R` (`tendsto_cycleSum_integral`, `tendsto_cycleLength_integral`) |
| `ErrataExamples` | Counterexamples for pointwise-only Lemma 1 (`feller_pointwise_convergence_counterexample`), `m = 2` single-step Theorem 2 (`twoStepMinorization_unbounded_single_step_span`), and `x ∉ R` Proposition 5 (`prop5_out_of_R_counterexample`) |
| `AverageRewardRenewal` | Global Cesàro convergence (`tendsto_cesaro_integral_renewalInvariantMeasure`), uniqueness of `π^u`, Theorem 4 (`tendsto_renewalInvariantMeasure_tvDist`, `tendsto_averageRewardFunctional_of_renewal`), joint non-vacuity (`renewalStability_nonvacuous_fin5`) |

## Source-to-Lean Correspondence (`main.tex`)

- **Section 1 — Setup & Problems 1–6 (`main.tex:94–138`)**:
  - `constControlKernel`, `controlledKernel`, `controlledChainLaw`, `UniformErgodicKernel` `(UE)`, `averageRewardFunctional` `J_x(u)`, `riskSensitiveEventRate` `λ_x^{u,α}(B)`, `riskSensitiveCostRate` `I_x^α(u)` (`Defs.lean`).
  - Doob's `(UE)` ergodicity `\label{eq0}` (`main.tex:99–103`): `invariantMeasureUE`, `invariant_invariantMeasureUE`, `abs_iter_controlledKernel_sub_invariantMeasureUE_le`, `unique_invariantMeasureUE` (`TotalVariation.lean`).
- **Section 1 — Lemma 1 (`main.tex:141–159`)**:
  - Counterexample to pointwise-only convergence: `feller_pointwise_convergence_counterexample` (`ErrataExamples.lean`).
  - Amended theorem under uniform convergence on compact sets (matching `main.tex:153`): `tendsto_integral_invariant_of_feller_tight` (`AverageRewardUE.lean`).
- **Section 2 — Uniformly Ergodic Average Reward (`main.tex:166–256`)**:
  - **Proposition 1 (`main.tex:171–189`)**: `abs_integral_sub_integral_le_bin`, `abs_integral_sub_integral_le_of_mem_Icc`, `abs_integral_sub_integral_le`, `tendsto_integral_of_tendsto_tvDist`, `tendsto_iSup_abs_integral_sub_integral` (`TotalVariation.lean`).
  - **Proposition 2 (`main.tex:194–219`)**: `ControlKernelConverges` (`Defs.lean`), `measurable_tvDist_kernel`, `tendsto_iter_controlledKernel_tvDist`, `tendsto_iter_controlledKernel_iSup_abs` (`TotalVariation.lean`).
  - **Theorem 1 (`main.tex:223–246`)**: `averageRewardFunctional_eq_integral_invariantMeasureUE`, `tendsto_invariantMeasureUE_tvDist`, `tendsto_invariantMeasureUE_iSup_abs`, `tendsto_averageRewardFunctional_of_UE` (`AverageRewardUE.lean`).
  - **Remark 1 (`main.tex:248–256`)**: `integrable_of_weighted_tv`, `weightedErgodicityConst`, `weightedTVDist_iter_controlledKernel_add_le`, `tvDist_iter_controlledKernel_add_le`, `weightedInvariantMeasure`, `invariant_weightedInvariantMeasure`, `unique_weightedInvariantMeasure`, `abs_iter_controlledKernel_sub_weightedInvariantMeasure_le`, `averageRewardFunctional_eq_integral_weightedInvariantMeasure`, `tendsto_weightedInvariantMeasure_tvDist`, `tendsto_weightedInvariantMeasure_iSup_abs`, `tendsto_averageRewardFunctional_of_weighted_UE`, and joint witness `weightedStability_nonvacuous_nat` (`WeightedAverageReward.lean`).
- **Section 3 — Risk-Sensitive Control (`main.tex:258–372`)**:
  - Definitions `(ME)` `MinorizationEquivKernel`, `spanNorm`, `riskBellmanOp` (`Defs.lean`).
  - **Theorem 2 (`main.tex:275–296`)**: local contraction `gammaSpanContract`, `spanNorm_riskBellmanOp_sub_le`, `spanNorm_riskBellmanOp_smallAlpha_le` (`RiskSensitiveBellman.lean`); global iterated contraction `spanNorm_iterate_riskBellmanOp_le`, `spanNorm_riskBellmanOp_le_of_minorization_one` (`m = 1`), `spanNorm_iterate_riskBellmanOp_sub_le` (`RiskSensitiveSolution.lean`); single-step `m = 2` counterexample `twoStepMinorization_unbounded_single_step_span` (`ErrataExamples.lean`).
  - **Corollary 1 (`main.tex:300–307`)**: `exists_riskBellman_solution` (`RiskSensitiveSolution.lean`).
  - **Corollary 2 (`main.tex:312–320`)**: `riskBellman_solution_iterate_eq`, `abs_eigenvalue_sub_finite_horizon_le`, `abs_riskBellman_eigenvalue_sub_le`, `tendsto_scaled_log_integral_exp`, `liminf_scaled_log_integral_exp_eq` (`RiskSensitiveSolution.lean`).
  - **Proposition 3 (`main.tex:325–347`)**: `tendsto_integral_exp_sum`, `tendsto_iSup_log_event_exp_ratio` (`RiskSensitiveExpSum.lean`).
  - **Theorem 3 (`main.tex:355–367`)**: `tendsto_iSup_riskSensitiveEventRate`, `tendsto_riskSensitiveCostRate`, and joint witness `riskSensitiveControl_nonvacuous_bool` (`RiskSensitiveControl.lean`).
  - **Remark 2 (`main.tex:370–372`)**: prose literature commentary on splitting, small risk, and Krein–Rutman / Lyapunov methods.
- **Section 4 — Average Reward via Embedded Renewal (`main.tex:375–487`)**:
  - Cycle stopping times `firstEntranceTime` `D_B`, `returnTimeAfterExit` `τ_R`, `(EC)` `EmbeddedCycleBound`, `(ER)` `EmbeddedUniformErgodic`, `(PR)` `PositiveRecurrenceBound`, `renewalInvariantMeasure` `π^u` (`Defs.lean`).
  - Embedded chain & Khasminskii invariance (`main.tex:376–410`): `embeddedReturnKernel`, `embeddedInvariantMeasure`, `abs_pow_sub_embeddedInvariantMeasure_le`, `isProbabilityMeasure_renewalInvariantMeasure`, `invariant_renewalInvariantMeasure` (`EmbeddedRenewal.lean`).
  - **Proposition 4 (`main.tex:414–434`)**: `tendsto_embeddedReturnMeasure_tvDist` (`EmbeddedStability.lean`).
  - **Corollary 3 (`main.tex:439–443`)**: `tendsto_iter_embeddedReturnKernel_tvDist` (`EmbeddedStability.lean`).
  - **Corollary 4 (`main.tex:448–452`)**: `tendsto_embeddedInvariantMeasure_tvDist` (`EmbeddedStability.lean`).
  - **Proposition 5 (`main.tex:455–470`)**: `tendsto_cycleSum_integral`, `tendsto_cycleSum_iSup_abs_indicator`, `tendsto_cycleLength_integral` for `x ∈ R` (`EmbeddedStability.lean`); counterexample at `x ∉ R`: `prop5_out_of_R_counterexample` (`ErrataExamples.lean`).
  - **Theorem 4 (`main.tex:475–487`)**: `tendsto_cesaro_integral_renewalInvariantMeasure`, `unique_renewalInvariantMeasure`, `averageRewardFunctional_eq_integral_renewalInvariantMeasure`, `tendsto_renewalInvariantMeasure_tvDist`, `tendsto_renewalInvariantMeasure_iSup_abs`, `tendsto_averageRewardFunctional_of_renewal`, and joint non-vacuity witness `renewalStability_nonvacuous_fin5` (`AverageRewardRenewal.lean`).
- **Section 5 — Risk-Sensitive Asymptotics (`main.tex:490–556`)**:
  - **Lemma 2 (`main.tex:495–505`)**: `log_integral_exp_mul_sub_mul_integral_bounds` (`RiskSensitiveAsymptotics.lean`).
  - **Theorem 5 (`main.tex:510–527`)**: `exists_delta_iSup_riskSensitiveEventRate_sub_invariantMeasureUE_lt`, `tendsto_iSup_riskSensitiveEventRate_sub_invariantMeasureUE` (`RiskSensitiveAsymptotics.lean`).
  - **Theorem 6 (`main.tex:531–555`)**: `tendsto_inv_mul_riskSensitiveCostRate_of_tendsto_zero` and joint witness `riskSensitiveAsymptotics_nonvacuous_bool` (`RiskSensitiveAsymptotics.lean`).
- **Section 6 — Conclusions (`main.tex:557–558`)**: prose summary motivating piecewise-constant Markov control approximations.

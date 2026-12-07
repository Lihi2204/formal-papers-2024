# Lean 4 Formalization of `arXiv:2410.15483v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Understanding Forgetting in LLM Supervised Fine-Tuning and Preference Learning -- A Convex Optimization Perspective*
- **Author(s)**: Heshan Fernando, Han Shen, Parikshit Ram, Yi Zhou, Horst Samulowitz, Nathalie Baracaldo, Tianyi Chen
- **Copyright**: Copyright © 2025 Heshan Fernando, Han Shen, Parikshit Ram, Yi Zhou, Horst Samulowitz, Nathalie Baracaldo, Tianyi Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.15483 (`arXiv:2410.15483v4`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all theoretical definitions, algorithms, propositions, lemmas, and
theorems in `main.tex` (`arXiv:2410.15483v4`), strictly inside
`namespace Papers.arxiv_2410_15483` and proved entirely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems, zero open-conjecture
hypotheses, and zero `sorry`s. Experimental benchmarks and empirical plots on Pythia-1B and
Llama3-8B (Section 6 and Appendices B, D) are empirical evaluations outside the scope of formal
proof.

Two non-asymptotic intermediate statements in Appendix A.3 (Lemma A.7 and the restated non-asymptotic
bound in Theorem A.8) have repairable statement discrepancies as literally written; we provide
explicit softmax counterexamples together with their sharp repairs, from which the main asymptotic
`O(log T / √T)` convergence guarantee (Theorem 4.1) follows unconditionally. Full details are
recorded in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage (`main.tex`, `arXiv:2410.15483v4`) | Key Declarations (`Papers.arxiv_2410_15483`) |
| :--- | :--- | :--- |
| `Papers/arxiv-2410.15483/Defs.lean` | Section 2 (`sec:prelim`), Section 3.1–3.2 (`algo:seq-rlhf-sft`, `ass:features`), Section 4.1 (`eq:f_alt`, `algo:alt-rlhf-sft`) | `dpoObj`, `dpoSampleGrad`, `sftObj`, `sftSampleGrad`, `mixObj`, `mixGap`, `mixGap_eq_zero_iff_isMinOn`, `isEfficient_of_isMinOn_mixObj`, `isEfficient_of_unique_isMinOn_mixObj`, `softmaxPolicy`, `BoundedFeature`, `seqOutput`, `seqMeasure`, `altObj`, `integral_altObj_eq_mixObj`, `alrightOutput`, `alrightMeasure` |
| `Papers/arxiv-2410.15483/Maxright.lean` | Section 4.2 (`sec:chebyshev-rlhf-sft`, `eq:f_cheb`, `algo:cheb-rlhf-sft`, Remark 4.3), Appendix C (`algo:mem-eff-chebyshev`) | `maxSuboptObj`, `isWeaklyEfficient_of_isMinOn_maxSuboptObj`, `isWeaklyEfficient_of_isMinOn_maxSuboptObj_optVal`, `isEfficient_of_unique_isMinOn_maxSuboptObj`, `exists_isEfficient_isMinOn_maxSuboptObj`, `maxrightMeasure`, `maxrightOutput`, `memEffMaxrightOutput`, `memEffMaxrightOutput_one_eq_maxrightOutput` |
| `Papers/arxiv-2410.15483/BasicClaims.lean` | Section 2 unbiased gradients & differentiability, Appendix A.1 (`prop:bounded-stoch-grad`, `prop:convex`) | `softmaxDpoGrad_eq`, `gradient_softmaxDpoObj`, `softmaxSftGrad_eq`, `gradient_softmaxSftObj`, `differentiable_mixGap`, `prop_bounded_stoch_grad_of_boundedFeature`, `prop_bounded_stoch_grad`, `hessianQuadForm_softmaxDpo_nonneg`, `hessianQuadForm_softmaxSft_nonneg`, `prop_convex` |
| `Papers/arxiv-2410.15483/SequentialLowerBound.lean` | Section 3.2 (`thm:seq-lower-bound`), Appendix A.2 (`tab:lower-bound-data-spec`, `eq:Gmix lower bound`, `lemma:sig sequence`, `eq:first difference`) | `table2Phi`, `boundedFeature_table2Phi`, `mixGap_table2_half_ge_of_nonneg`, `lemma_sig_sequence`, `eq_first_difference_seqOutput`, `thm_seq_lower_bound`, `thm_seq_lower_bound_exists`, `thm_seq_lower_bound_sqrt`, `thm_seq_lower_bound_seq`, `thm_seq_lower_bound_isBigO`, `seq_summable_stepsize_counterexample` |
| `Papers/arxiv-2410.15483/AlternatingUpperBound.lean` | Section 4.1 (`thm:alt-upper-bound`), Appendix A.3 (`lem:convex`, `lem:orabona`, `lem:one-step-sgd`, restated Theorem A.8) | `lemma_convex`, `lemma_orabona`, `lemma_one_step_sgd`, `lemma_one_step_sgd_prefix`, `lem_one_step_sgd_literal_counterexample`, `thm_alt_upper_bound_repaired`, `thm_alt_upper_bound_restated_literal_counterexample`, `thm_alt_upper_bound`, `thm_alt_upper_bound_tendsto_zero`, `thm_alt_upper_bound_nonvacuous` |
| `Papers/arxiv-2410.15483.lean` | Paper entry-point re-export | Re-exports all five modules above |

## Verification

Build and check under standard Lean axioms with:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2410_15483'
```

## Formalization Notes

All line numbers refer to `main.tex` (`arXiv:2410.15483v4`).
Every counterexample and repaired theorem below is proved in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### Statement Discrepancies (Repaired with Counterexamples)

### 1. Second-moment constant in Lemma A.7 (`main.tex:1036-1041`)

- **Compiled statement**: Lemma A.7 bounds the one-step `ALRIGHT` expected descent using
  `M_λ^2 = (λ M_1 + (1 - λ) M_2)^2` (line 1040, repeated in the restated Theorem A.8 at line 1069),
  where `M_1, M_2 > 0` are the stochastic gradient second-moment bounds from Proposition A.1.
- **Discrepancy**: Taking conditional expectation of the squared norm
  `𝕀_{i_t = 1} ‖g_{DPO, t}‖^2 + 𝕀_{i_t = 0} ‖g_{SFT, t}‖^2` under `i_t ~ Bern(λ)` (line 1049) yields
  `λ M_1^2 + (1 - λ) M_2^2`, which strictly exceeds `(λ M_1 + (1 - λ) M_2)^2` by Jensen's inequality
  whenever `λ ∈ (0, 1)` and `M_1 ≠ M_2`.
- **Counterexample**: `Papers.arxiv_2410_15483.lem_one_step_sgd_literal_counterexample` constructs
  a 1D softmax instance (`Θ = ℝ`, `β = 10`, `Φ = 1`, `θ_ref = 10`, `θ_init = θ' = 0`, `λ = 1/2`,
  `M_1 = 20`, `M_2 = 2`, `T = 2`, `t = 1`) satisfying all standing hypotheses and Proposition A.1
  where the literal bound with `(λ M_1 + (1 - λ) M_2)^2` fails strictly.
- **Repair**: Replacing `M_λ^2` by `λ M_1^2 + (1 - λ) M_2^2` makes the one-step inequality hold in
  full generality, proved as `Papers.arxiv_2410_15483.lemma_one_step_sgd` (deterministic `θ' ∈ Θ`)
  and `Papers.arxiv_2410_15483.lemma_one_step_sgd_prefix` (prefix-measurable `θ' ∈ Θ`).

### 2. Initial-distance coefficient in restated Theorem A.8 (`main.tex:1062-1070`, `1134`)

- **Compiled statement**: The restated theorem in Appendix A.3 writes
  `𝔼[G_{Mix, λ}(θ_T)] ≤ (α_0 / (2 √T)) ‖θ_1 - θ^*_{Mix, λ}‖^2 + ((2 + log(T - 1)) M_λ^2 α_0) / (2 √T)`.
- **Discrepancy**: Substituting `α = α_0 / √T` into `(1 / T) · (1 / (2 α)) ‖θ_1 - θ^*‖^2` from
  line 1117 yields `1 / (2 α_0 √T)`, placing `α_0` in the denominator rather than the numerator.
  (The restated bound also inherits `M_λ^2 = (λ M_1 + (1 - λ) M_2)^2` from Lemma A.7.)
- **Counterexample**: `Papers.arxiv_2410_15483.thm_alt_upper_bound_restated_literal_counterexample`
  constructs a 1D softmax instance (`Θ = ℝ`, `β = 1`, `θ_ref = -10`, `θ^* = -5`, `θ_init = 0`,
  `λ = 1/2`, `α_0 = 1/100`, `T = 2`, `M_1 = M_2 = 2`) where `M_1 = M_2` (so the `M_λ^2` discrepancy
  vanishes identically) and the literal bound with `α_0 / (2 √T)` still fails strictly.
- **Repair**: Replacing `α_0 / (2 √T)` by `1 / (2 α_0 √T)` and `M_λ^2` by
  `λ M_1^2 + (1 - λ) M_2^2` yields the sharp non-asymptotic bound for all `T ≥ 2`
  (`Papers.arxiv_2410_15483.thm_alt_upper_bound_repaired`), from which the main asymptotic
  `O(log T / √T)` convergence guarantee (`Papers.arxiv_2410_15483.thm_alt_upper_bound`, Theorem
  4.1) follows unchanged.

### 3. Implicit step-size assumption in Theorem 3.3 (`main.tex:426-436`, `915`)

- **Compiled statement**: Theorem 3.3 does not state a step-size hypothesis on `α_{1,t}, α_{2,t}` in
  the theorem environment, while the proof in Appendix A.2 (line 915) assumes proper non-summable
  step sizes (`∑_{t=1}^∞ α_t = ∞`).
- **Necessity witness**: `Papers.arxiv_2410_15483.seq_summable_stepsize_counterexample` proves that
  on the Table 2 instance initialized at a minimizer of `f_{Mix, λ}` with summable geometric step
  sizes `α_t = ε (1 / 2)^t`, the expected optimality gap stays strictly below any prescribed
  `δ > 0` for all `T ≥ 1`.
- **Formalization**: `Papers.arxiv_2410_15483.thm_seq_lower_bound` (and the `α_0 / √T` schedule
  corollary `Papers.arxiv_2410_15483.thm_seq_lower_bound_sqrt`) establishes the `Ω(1)` lower bound
  for every `λ ∈ (0, 1)`, arbitrary initialization `θ_init`, and every bounded step-size schedule
  whose cumulative sum `∑_{t=1}^{T-1} α_{T,t}` diverges.

### Minor Typographical Notes (Statements Unaffected)

- **Appendix A.1 (Proposition A.1, `main.tex:760, 781`)**: The proof displays
  `4 β^2 Φ^2 =: M_1` and `4 Φ^2 =: M_2`, whereas the proposition statement bounds squared norms by
  `M_1^2` and `M_2^2` (`M_1 = 2 |β| Φ`, `M_2 = 2 Φ`). The proposition statement holds as stated.
- **Appendix A.1 (Proposition A.2, `main.tex:793`)**: Differentiating `-(1 - σ(h_β))` omits
  the positive factor `1 - σ(h_β)`; positive semidefiniteness and convexity hold unchanged.
- **Appendix A.2 (Proof of Theorem 3.3, `main.tex:849, 853-856, 865, 871-881, 915`)**:
  Line 849 states `θ_ref = -5`, whereas Equations (19)–(21), lines 871–917, and Figure 2 evaluate at
  `θ_ref = -10` (`β = 1`, giving `c = (1 + e^5) / (1 + e^{-5}) = e^5` and `θ / 2 + 5`). Lines 871,
  875, and 881 omit the `1 / 2` gradient prefactor from `g_DPO` and `g_SFT` (equivalently rescaling
  `α_t ↦ α_t / 2`, so the Lemma A.3 stability condition on the exact gradient iterates is
  `α_t / 16 ≤ 1`), line 881 writes `α_t` outside the sum, and line 915 writes `-(θ_{t+1}^1 + 10)` in
  place of `-(θ_t^1 + 10)`. At line 865, `(1 / 2) log(2 (1 + e^5) / 173.78) ≈ 0.271036 > 0.256843`,
  so the stated `0.256843` lower bound holds strictly.
- **Appendix A.3 (Lemma A.6, `main.tex:1032`)**: Prints `n_T q_T` as a typographical
  slip for `η_T q_T`.
- **Appendix C (Algorithm 3, `main.tex:1197`)**: Prints
  `arg max_i f̄^{stale, t_0}_{1, λ}` with fixed subscript `1` instead of `i` (matching
  Equation (15) at line 580).

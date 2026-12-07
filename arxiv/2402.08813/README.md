# Formalization of `arXiv:2402.08813v1`: *Model approximation in MDPs with unbounded per-step cost*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This section documents two minor mathematical statement/proof discrepancies and explicit measurability/extended-real boundary guards found while formalizing `main.tex` (`arXiv:2402.08813v1`, Berk Bozkurt, Aditya Mahajan, Ashutosh Nayyar, Yi Ouyang, *Model approximation in MDPs with unbounded per-step cost*, submitted 2024-02-13). Both discrepancies admit adjusted formulations verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), allowing all downstream results in the paper to be proved cleanly.

---

### 1. Strictness of Stability Threshold in Assumption 8 and Lemma 7 (`main.tex:882-923`)

#### Source statement (`main.tex:882-904, 926-976`)

Assumption 8 (`main.tex:888, 897`) assumes the weak inequalities
$$
b_\Sigma \le \frac{1}{\gamma} \qquad \text{and} \qquad b_\sigma \le \frac{1}{\gamma},
$$
where
$b_\Sigma = \max\{1 + \ell \operatorname{Tr}(\Sigma_W),\, 1 + \ell \operatorname{Tr}(\hat \Sigma_W)\}$
and
$b_\sigma = \max\{\sigma_1^2(A_{K^\star}),\, \sigma_1^2(A_{\hat K^\star}),\, \sigma_1^2(\hat A_{\hat K^\star}),\, \sigma_1^2(A_{K_{\mu^\star}})\}$.
Lemma 7 (`main.tex:902-923`) concludes that Assumption 8 implies Assumptions 2 and 3 with $\kappa = \max\{b_\Sigma, b_\sigma\}$, and Proposition 1 divides by $1 - \gamma\kappa$ in Eqs. (22) and (27).

#### Discrepancy at equality $\kappa = 1/\gamma$

Definition 5 (`main.tex:254-269`) requires the strict condition $\gamma \kappa < 1$ (equivalently $\kappa < 1/\gamma$). At the boundary $b_\Sigma = 1/\gamma$ or $b_\sigma = 1/\gamma$, choosing $\kappa = \max\{b_\Sigma, b_\sigma\}$ yields $\gamma\kappa = 1$, and there need not exist any smaller $\kappa < 1/\gamma$ satisfying $(\kappa, w)$-policy stability—even when both models are DP-solvable and admit stabilizing DARE solutions.

#### Counterexample and Lean refutation (`Papers/arxiv_2402_08813/LQRBounds.lean`)

- `Papers.arxiv_2402_08813.erratum1L` constructs a 1D LQR model (`ns = na = 1`) with `A = 0`, `B = 1`, `Q = 1`, `R = 1`, `γ = 1 / 2`, weight parameter `ℓ = 1`, and symmetric Rademacher disturbance `erratum1Noise = 0.5 δ_1 + 0.5 δ_{-1}` (`Σ_W = 1`, `Tr(Σ_W) = 1`), taking `Lhat = erratum1L` and `P = Phat = 1`.
- `Papers.arxiv_2402_08813.isDPSolvable_erratum1`, `isStabilizingDARE_erratum1`, and `unstrictAssmLQ_erratum1` prove that `(erratum1L, erratum1L)` satisfies all standing hypotheses (`AssmDPSolvable`, stabilizing DARE, quadratic value functions, and `UnstrictAssmLQ` with `b_Σ = 2 = 1 / γ` and `b_σ = 0 ≤ 2`).
- `Papers.arxiv_2402_08813.not_isPolicyStable_erratum1` proves that no Markov policy `π` is `(κ, lqrWeight 1)`-stable (every action `a` produces `∫ (1 + (a + w)²) dν_W = 2 + a² ≥ 2`, forcing `2 ≤ κ`, contradicting `(1/2) * κ < 1`).
- `Papers.arxiv_2402_08813.not_unstrictAssmLQ_implies_assmStability` (for arbitrary `∃ κ`) and `not_unstrictAssmLQ_implies_assmStability_lqrKappa` (for `κ = lqrKappa`) formally refute the non-strict implication under standard Lean axioms.

#### Adjusted formulation and downstream verification

- `Papers.arxiv_2402_08813.AssmLQ` replaces the weak thresholds with strict inequalities $b_\Sigma < 1/\gamma$ and $b_\sigma < 1/\gamma$, and bundles the standing Section 4.4 prose hypotheses (`main.tex:866-881`) that $P, \hat P$ are stabilizing DARE solutions (`p_dare`, `phat_dare`) with quadratic optimal value functions `orig_opt_val_eq` and `hat_opt_val_eq` (which `lqrQuadFun_eq_optValueFun_of_isDetectable` in `LQRModel.lean` also derives from detectability).
- `Papers.arxiv_2402_08813.lem_LQ` proves `AssmLQ → AssmStability ∧ AssmN1`, `prop_LQR`, `prop_LQR_simple`, and `lqr_certainty_equivalence` prove all Section 4.4 results under `AssmLQ`, and `exists_assmLQ_nontrivial` establishes joint non-vacuity on a mismatched 2D LQR pair.

---

### 2. Infimum Attainment in Section 3.5 Prose and Theorem 4 Proof (`main.tex:585-586, 691`)

#### Source statement (`main.tex:585-586, 691`)

In Section 3.5 (`main.tex:585-586`), the text states that Assumptions 1, 2, and 5 pass from $(\mathcal{M}, \hat{\mathcal{M}})$ to $(\mathcal{M}_{(\alpha_1, \alpha_2)}, \hat{\mathcal{M}})$. The proof of Theorem 4 (`main.tex:691`) invokes *"the fact that Assumption 5 implies Assumptions 6 and 7 (using the same argument as Lemma 4)"*.

#### Discrepancy for infinite action spaces

Unlike Assumption 5 itself (which depends only on kernels and single-action cost finiteness and therefore is preserved under affine cost transformations), Assumptions 6 and 7 require nonemptiness of the one-step greedy sets $\mathcal{G}_{\boldsymbol{\alpha}}(\hat V^\star)$ and $\hat{\mathcal{G}}(V^\star_{\boldsymbol{\alpha}})$. When the action space $\mathcal{A}$ is infinite, multiplying $c(s, a)$ by $\alpha_1 \neq 1$ changes the trade-off between immediate cost and discounted next-state expectation relative to $\hat V^\star$ or $V^\star$, so the infimum over actions in $\mathscr{B}^\star_{\boldsymbol{\alpha}} \hat V^\star$ or $\hat{\mathscr{B}}^\star V^\star_{\boldsymbol{\alpha}}$ can fail to be attained even when $\mathcal{M}, \hat{\mathcal{M}}$ are DP-solvable and satisfy Assumption 5.

#### Counterexample and Lean refutation (`Papers/arxiv_2402_08813/AffineCounterexample.lean`)

- `Papers.arxiv_2402_08813.erratum2OrigMDP` and `erratum2HatMDP` define an identical two-state (`Bool`), countably infinite action (`ℕ`) MDP pair with `γ = 1/2`, `c(false, n) = 0`, `c(true, n) = 7/4 - 1/(n+1)`, `P(· | false, n) = δ_{false}`, and `P(· | true, n) = (1 - 1/(n+1)) δ_{false} + (1/(n+1)) δ_{true}`.
- `Papers.arxiv_2402_08813.erratum2_assmDPSolvable`, `erratum2_assmStability`, and `erratum2_assmOpenloop` prove all three standing hypotheses for `w ≡ 1` and `κ = 1` (with `V^\star(false) = \hat V^\star(false) = 0`, `V^\star(true) = \hat V^\star(true) = 3/2`, attained at `a = 0`).
- `Papers.arxiv_2402_08813.not_assmN1Alt_erratum2` and `not_assmOpenloop_implies_assmN1Alt` refute `AssmOpenloop → AssmN1Alt` at `(α₁, α₂) = (1/2, 0)` (action values at `true` simplify to `7/8 + 1/(4(n+1))`, whose infimum `7/8` is unattained, making `greedySet (affineMDP M (1/2) 0) hatOptVal = ∅`).
- `Papers.arxiv_2402_08813.not_assmN2Alt_erratum2` and `not_assmOpenloop_implies_assmN2Alt` refute `AssmOpenloop → AssmN2Alt` at `(α₁, α₂) = (2, 0)` (action values at `true` simplify to `7/4 + 1/(2(n+1))`, making `greedySet Mhat (2 • origOptVal) = ∅`).

#### Proof repair (`Papers/arxiv_2402_08813/AffineBounds.lean`)

The statement of Theorem 4 itself holds unconditionally under `AssmDPSolvable`, `AssmStability`, and `AssmOpenloop`, without assuming `AssmN1Alt` or `AssmN2Alt`. `Papers.arxiv_2402_08813.thm_alpha_beta_openloop_hat{,_of_ne_top}` and `thm_alpha_beta_openloop_orig{,_of_ne_top}` prove both bounds by transforming `M` to `affineMDP M α₁ α₂ hα₁`, applying the direct pointwise `ε`-greedy argument of `OpenLoopBounds.lean`, and pulling back via `affine_scale_norm_eq` and constant-shift invariance of `bellmanMaxMismatch`.

---

### 3. Explicit Measurability and Extended-Real Boundary Guards

- **Weight measurability in Borel spaces (`Defs.lean`, `OpenLoopBounds.lean`)**: The paper assumes Borel spaces and measurable weight functions as a standing convention (`main.tex:137-198`). In Lean, `IsModelStable.isPolicyStable`, `minPolicyKappa_le_minModelKappa` (`Defs.lean`), and Lemma 4 (`isPolicyStable_of_greedy_of_openLoop`, `assmOpenloop_implies_assmN1`, `assmOpenloop_implies_assmN2` in `OpenLoopBounds.lean`) take an explicit `(hw_m : Measurable w)` hypothesis because `Integrable w μ` alone does not imply `Measurable w` on general measurable spaces. By contrast, Theorems 2 and 4 (`thm_openloop_bound_*`, `thm_alpha_beta_openloop_*`) are proved directly via pointwise `ε`-greedy open-loop actions without assuming `Measurable w`.
- **Extended-real `0 * ⊤ = 0` guards in general IPM bounds (`IPMMetrics.lean`, `IPMBounds.lean`)**: Because Lean's `ℝ≥0∞` multiplication sets `0 * ⊤ = 0`, the general `ℝ≥0∞` IPM bounds (`eq_IPM_main_of_const_vanish`, Lemma 8 `ofReal_bellmanMismatchPairAlpha_le_ipm`, `bellmanOptMismatchERealAlpha_*_le_ipm`, `bellmanMaxMismatchAlpha_le_ipm`, and Theorem 5 `thm_weighted_IPM_part*`) carry `h_zero`/`h_top` boundary guards ruling out degenerate cases where `d_F = 0` (`F = {0}`) or `ρ_F(v) = 0` while `|∫ v dν₁ - ∫ v dν₂| > 0`. Every such bound also has an unguarded finite-`ℝ` companion theorem (`*_of_ne_top`) assuming finiteness (`≠ ⊤`), and Corollary 1 (`cor_AIS_sup_tv`, `cor_AIS_sup_was`, `cor_AIS_sup_wtv` in `CEAndAISBounds.lean`) discharges both guards unconditionally.
- **Polish/Borel metric and `edist` measurability in Wasserstein-1 bounds (`CEAndAISBounds.lean`)**: `cor_AIS_sup_was` assumes `[MetricSpace S] [PolishSpace S] [BorelSpace S]` so that Kantorovich–Rubinstein duality extends without assuming finite Lipschitz constant `lipSemi \hat V^\star ≠ ⊤` (whereas `cor_AIS_sup_was_of_lip_ne_top` requires only `[MetricSpace S]`). In Section 5.4, `thm_certainty_equivalence_was`, `thm_certainty_equivalence_was_of_ne_top`, and `remark_certainty_equivalence_one_add_optVal` take `(hd : Measurable fun z : E × E ↦ edist z.1 z.2)` alongside `Integrable (fun η : E ↦ ‖η‖) νN` since `E` carries arbitrary `[NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]` without a `BorelSpace E` instance.

## Source & Attribution

- **Title**: *Model approximation in MDPs with unbounded per-step cost*
- **Author(s)**: Berk Bozkurt, Aditya Mahajan, Ashutosh Nayyar, Yi Ouyang
- **Copyright**: Copyright © 2024 Berk Bozkurt, Aditya Mahajan, Ashutosh Nayyar, Yi Ouyang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.08813v1 (`arXiv:2402.08813v1`, submitted 2024-02-13); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the compiled mathematics of `main.tex` (`arXiv:2402.08813v1`, submitted 2024-02-13) inside `namespace Papers.arxiv_2402_08813`. All definitions, constructions, assumptions, lemmas, propositions, theorems, corollaries, and model instances are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Built on canonical shared mathematical carriers:

- Markov transition kernels and Markov chains: `ProbabilityTheory.Kernel`, `IsMarkovKernel`, and `TauCeti.Probability.markovChainLaw` (Ionescu–Tulcea path measure).
- Weighted supremum Banach spaces: `ProbabilityTheory.WeightedSupFun`, `MeasureTheory.IsPosWeight`, and `ProbabilityTheory.closedContractingFixedPoint`.
- Probability metrics: `MeasureTheory.tvDist` / `etvDist`, `ProbabilityTheory.weightedTVDist`, and `TauCeti.wassersteinEDist` (Kantorovich–Rubinstein duality).
- Linear quadratic control and matrix norms: `Matrix.riccatiStep`, `Matrix.lqrGain`, `Matrix.IsStabilizingDARE`, `Matrix.IsStabilizable`, `Matrix.IsDetectable`, `Matrix.spectralNorm`, `Matrix.singularValue`, `Matrix.realSpectralRadius`, and `vecMean` / `vecCov` / `vecSecondMoment`.
- Discrete distributions: `ProbabilityTheory.binomial`.

**Source discrepancy repairs (see [Formalization Notes](#formalization-notes))**:
1. Assumption 8 (`main.tex:882-900`) writes non-strict bounds `b_Σ ≤ 1 / γ` and `b_σ ≤ 1 / γ`, which fail `γ κ < 1` at the boundary `1 / γ` (refuted by `Papers.arxiv_2402_08813.not_unstrictAssmLQ_implies_assmStability` via 1D LQR model `erratum1L`). We prove `lem_LQ` (Lemma 7) and all Section 4.4 results (`prop_LQR`, `prop_LQR_simple`, `lqr_certainty_equivalence`) under the sharp strict repair `AssmLQ` (`b_Σ < 1 / γ` and `b_σ < 1 / γ`), together with a nontrivial 2D joint inhabitation witness (`exists_assmLQ_nontrivial`).
2. Section 3.5 prose and the proof of Theorem 4 (`main.tex:585-586, 691`) state that Assumption 5 implies Assumptions 6 and 7. This implication fails in infinite-action MDPs (refuted by `Papers.arxiv_2402_08813.not_assmOpenloop_implies_assmN1Alt` and `not_assmOpenloop_implies_assmN2Alt` via `Bool × ℕ` model `erratum2OrigMDP`). Theorem 4 itself holds unconditionally under `AssmDPSolvable`, `AssmStability`, and `AssmOpenloop` and is proved directly via a pointwise `ε`-greedy argument (`thm_alpha_beta_openloop_hat`, `thm_alpha_beta_openloop_orig`).

**Borel-space measurability and extended-real boundary guards**:
- Lemma 4 (`isPolicyStable_of_greedy_of_openLoop`, `assmOpenloop_implies_assmN1`, `assmOpenloop_implies_assmN2` in `OpenLoopBounds.lean`) takes `(hw_m : Measurable w)`, reflecting the paper's standing Borel-space convention (needed because an arbitrary Markov policy can induce a non-atomic transition measure for which integrability of `w` does not imply `w` is measurable). Both Theorem 2 (`thm_openloop_bound_*`) and Theorem 4 (`thm_alpha_beta_openloop_*`) are proved directly via pointwise `ε`-greedy open-loop actions without assuming `Measurable w`.
- General `ℝ≥0∞` IPM bounds (`IPMBounds.lean`) carry `h_zero` / `h_top` boundary guards against Lean's `0 * ⊤ = 0` convention when `d_F = 0` (`F = {0}`) or `ρ_F(v) = 0`; companion real-valued `*_of_ne_top` theorems omit these guards under finiteness (`≠ ⊤`), and Corollary 1 (`cor_AIS_sup_tv`, `cor_AIS_sup_was`, `cor_AIS_sup_wtv` in `CEAndAISBounds.lean`) discharges them completely.

**Note on Section 4 numerical figures and prose**:
The theoretical inventory model, concrete parameterizations (`invOrigParams`, `invHatParams`), weight family (`invWeightFamily`), finite-MDP DP solvability, and pointwise lower-bound inequalities (`eq_IM_bound_w`, `eq_Vw_bound`, `eq_alpha_beta_IM_bound_w`, plus the policy-vs-model stability separation witness `rem_pi_better_witness` and `not_isModelStable_lqrMDP`) are proved in full generality. Numerical value-iteration curves and plot figures in Sections 4.1–4.3 and 4.5 (`Figures/*.pdf`, omitted from the `arXiv:2402.08813v1` source tarball) are numerical visualizations of those proven inequalities, and Section 6 (`Conclusion`) consists of prose discussion.

## Module Inventory

| Module | Source Coverage (`main.tex`) | Key Declarations (`Papers.arxiv_2402_08813`) |
|:--- |:--- |:--- |
| `Defs.lean` | §2 (`136-304`) | `MDP`, `measurableWeightedSubmodule`, `valueSet`, `extIntegral`, `pathMeasure`, `valueFn`, `IsOptimalPolicy`, `bellmanOpEReal`, `bellmanOptOpEReal`, `greedySet`, `IsDPSolvable`, `IsPolicyStable`, `IsModelStable`, `minPolicyKappa`, `minModelKappa`, `minPolicyKappa_le_minModelKappa` |
| `BellmanContraction.lean` | §2–§3.2, App. A (`306-412`, `1281-1317`) | `bellmanOpSub`, `policyValueFun`, `valueFn_eq_coe_policyValueFun`, `isOptimalPolicy_of_greedy`, `AssmDPSolvable`, `AssmStability`, `AssmN1`, `AssmN2`, `bellmanMismatchPair`, `bellmanMismatchPolicy`, `bellmanMismatchOpt`, `bellmanOptMismatchEReal` |
| `ApproximationBounds.lean` | §2–§3.2, App. B–D (`318-498`, `1320-1564`) | `policyValueFun_existsUnique_valueSet`, `norm_policyValueFun_sub_le_min`, `norm_optVal_sub_hatOptVal_le_*`, `thm_bound_part1_hat`, `thm_bound_part1_orig`, `thm_bound_part2`, `thm_bound_part3`, `policyValueFun_sub_optValueFun_le_norm_mul` |
| `OpenLoopBounds.lean` | §3.4, App. E–F (`506-557`, `1565-1691`) | `AssmOpenloop`, `isPolicyStable_of_greedy_of_openLoop`, `assmOpenloop_implies_assmN1`, `assmOpenloop_implies_assmN2`, `bellmanMaxMismatch`, `bellmanOptMismatchEReal_le_bellmanMaxMismatch`, `thm_openloop_bound_hat`, `thm_openloop_bound_orig` |
| `AffineTransform.lean` | §3.5 (`559-626`, `699`) | `affineMDP`, `valueFn_affineMDP`, `policyValueFun_affineMDP`, `optValueFun_affineMDP`, `eWeightedNorm_valueFn_affineMDP_sub_opt`, `eWeightedNorm_valueFn_affineMDP_sub_optValueFun`, `norm_weightedSupFun_affineMDP_sub_optValueFun`, `norm_policyValueFun_affineMDP_sub_optValueFun`, `isDPSolvable_affineMDP`, `isPolicyStable_affineMDP_iff`, `AssmN1Alt`, `AssmN2Alt`, `bellmanMismatchPairAlpha`, `bellmanMismatchPolicyAlpha`, `bellmanOptMismatchERealAlpha`, `bellmanMaxMismatchAlpha` |
| `AffineBounds.lean` | §3.5, App. G (`630-701`, `1692-1731`) | `thm_alpha_beta_part1_hat`, `thm_alpha_beta_part1_orig`, `thm_alpha_beta_part2`, `thm_alpha_beta_part3`, `norm_policyValueFun_sub_optVal_eq_zero_of_hat_eq_affineMDP`, `thm_alpha_beta_openloop_hat`, `thm_alpha_beta_openloop_orig` |
| `AffineCounterexample.lean` | §3.5 (`585-586, 691`) | `erratum2OrigMDP`, `erratum2HatMDP`, `erratum2_assmDPSolvable`, `erratum2_assmStability`, `erratum2_assmOpenloop`, `not_assmN1Alt_erratum2`, `not_assmOpenloop_implies_assmN1Alt`, `not_assmN2Alt_erratum2`, `not_assmOpenloop_implies_assmN2Alt` |
| `IPMMetrics.lean` | §5.1–5.2 (`1024-1092`) | `ipmDist`, `minkowskiRel`, `eq_IPM_main_of_const_vanish`, `spanSemi`, `ipmDist_ipmSetTV_eq_etvDist`, `lipSemi`, `ipmDist_ipmSetWas_le_wassersteinEDist`, `oscWeightSemi`, `ipmDist_ipmSetWeightedTV_eq_weightedTVDist`, `modelCostDist*`, `modelKernelDist*`, `addNoiseKernel`, `wassersteinEDist_addNoiseKernel_dirac` |
| `IPMBounds.lean` | §5.3, App. I (`1093-1179`, `1848-1884`) | `ofReal_bellmanMismatchPairAlpha_le_ipm`, `bellmanMismatchPairAlpha_le_ipm`, `bellmanOptMismatchERealAlpha_*_le_ipm`, `bellmanMaxMismatchAlpha_le_ipm`, `thm_weighted_IPM_part{1_hat,1_orig,2,3,4_hat,4_orig}` |
| `CEAndAISBounds.lean` | §5.3–5.4 (`1184-1268`) | `cor_AIS_sup_{tv,was,wtv}`, `ceStochMDP`, `ceDetMDP`, `thm_certainty_equivalence_was`, `remark_certainty_equivalence_one_add_optVal` |
| `LQRModel.lean` | §4.4 (`853-880`) | `LQRModel`, `lqrNoiseCov`, `lqrMDP`, `lqrWeight`, `lqrQuadFun`, `lqrGainMat`, `lqrRiccatiStep_eq`, `lqrLinearPolicy`, `bellmanOptOpEReal_lqrQuadFun`, `greedySet_lqrQuadFun`, `valueFn_lqrGain_of_isStabilizingDARE`, `lqrQuadFun_eq_optValueFun_of_isDetectable` |
| `LQRBounds.lean` | §4.4–4.5, App. H (`881-991`, `1742-1844`) | `lqrLinearPolicy_isPolicyStable`, `UnstrictAssmLQ`, `erratum1L`, `not_unstrictAssmLQ_implies_assmStability`, `AssmLQ`, `lem_LQ`, `lqrDStar`, `lqrDHatPiStar`, `lqrDSigma`, `prop_LQR`, `prop_LQR_simple`, `lqr_certainty_equivalence`, `exists_assmLQ_nontrivial`, `not_isModelStable_lqrMDP` |
| `FiniteMDPAndExamples.lean` | §2, §4.1–4.3, §4.5 (`251`, `293-304`, `709-851`, `987-1011`) | `isDPSolvable_of_finite`, `InventoryState`, `InventoryParams`, `inventoryMDP`, `invOrigParams`, `invHatParams`, `inv_assmDPSolvable`, `eq_IM_bound_w`, `optValueFun_apply_eq_of_isDPSolvable`, `eq_Vw_bound`, `invWeightFamily`, `eq_alpha_beta_IM_bound_w`, `rem_pi_better_witness`, `joint_nonvacuity_witness` |

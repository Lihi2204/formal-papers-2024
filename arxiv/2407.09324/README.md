# Formalization of `arXiv:2407.09324v1`

Formalization in Lean 4 of the mathematical definitions, lemmas, propositions, theorems,
corollaries, remarks, and literal formula repairs for *Provable Privacy Advantages of
Decentralized Federated Learning via Distributed Optimization* (`arXiv:2407.09324v1`).

All formal claims are proved unconditionally in `namespace Papers.arxiv_2407_09324` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical upstream
carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Source & Attribution

- **Title**: *Provable Privacy Advantages of Decentralized Federated Learning via Distributed Optimization*
- **Author(s)**: Wenrui Yu, Qiongxiu Li, Milan Lopuhaä-Zwakenberg, Mads Græsbøll Christensen, Richard Heusdens
- **Copyright**: Copyright © 2024 Wenrui Yu, Qiongxiu Li, Milan Lopuhaä-Zwakenberg, Mads Græsbøll Christensen, Richard Heusdens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.09324 (`arXiv:2407.09324v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Focus |
| --- | --- |
| [Protocol.lean](Papers/arxiv_2407_09324/Protocol.lean) | Network topology, CFL (`FedAvg`), DFL (differential A/PDMM), `Ψ^⊥` subspace invariance, adversary observation maps |
| [LinearNoiseLemma.lean](Papers/arxiv_2407_09324/LinearNoiseLemma.lean) | Mutual/conditional mutual information invariance helpers, Lemma 1 (`lm.linear` / `app.lemma`), `ZMod 3` witness |
| [AdversaryKnowledge.lean](Papers/arxiv_2407_09324/AdversaryKnowledge.lean) | Remark 1 (`rm.secChannel`), Proposition 1 (`prop.inter` / `pf.prop`), `dflObs`/`dflInterObs`/`dflLowerObs` equivalences, factorization lemma |
| [ApplicationsAndErrata.lean](Papers/arxiv_2407_09324/ApplicationsAndErrata.lean) | Analytical label recovery (§3.2.1), Remark 4 (`rm.graDif`), logistic regression privacy gap (§6.1, App. E.1), literal typo counterexamples |
| [PrivacyBounds.lean](Papers/arxiv_2407_09324/PrivacyBounds.lean) | Theorem 1 (`thm_pas2`) intermediate equivalence, data-processing upper bound, zero-noise equality, lower bound, zero-leakage & component equalities |
| [GaussianAWGN.lean](Papers/arxiv_2407_09324/GaussianAWGN.lean) | Finite-variance multi-letter scalar AWGN mutual information upper bounds and `v → ∞` limit |
| [GraphGaussianSpace.lean](Papers/arxiv_2407_09324/GraphGaussianSpace.lean) | Honest-edge Hilbert space decomposition into antisymmetric/symmetric subspaces and component-sum projection |
| [PrivacyGap.lean](Papers/arxiv_2407_09324/PrivacyGap.lean) | Theorem 1(b) finite-variance Gaussian AWGN bound and large-variance limit `σ_Z² → ∞` (`thm_pas2_tendsto_lower_gaussian`) |
| [CorollaryAndRemarks.lean](Papers/arxiv_2407_09324/CorollaryAndRemarks.lean) | Corollary 1 (`cor.mi` / `pf.cor`), Remark 3 (`rm.dpcase`), Remark 5 (`rm.graVh1`), logistic regression zero-gap corollary |
| [JointWitnesses.lean](Papers/arxiv_2407_09324/JointWitnesses.lean) | Joint non-vacuity probability witnesses for Corollary 1, Remarks 3 & 5, Theorem 1 (finite & Gaussian), and logistic regression |

The root export module is [Papers/arxiv_2407_09324.lean](Papers/arxiv_2407_09324/).

## Source-to-Lean Correspondence

| Paper Location (`main.tex`) | Mathematical Content | Lean Declarations |
| --- | --- | --- |
| §2.1–2.2, §4.1 (`eq.w_ave`, `eq.pmFor`, `eq.xupNQ`, `eq.zupNQ`, `eq.partialZero`, `eq.dZ`, `alg:pdmm`) | Network partition, honest/corrupt edges, CFL FedAvg, DFL A/PDMM stationarity & auxiliary update | `SimpleGraph.Dart`, `edgeSign`, `IsCflFedAvg`, `dflLocalObj`, `IsDflLocalMin`, `IsDflAuxUpdate`, `IsDflStationary`, `deltaZ`, `isDflStationary_of_isDflLocalMin` |
| §4.2 (`subsec:subspace`, `eq:zupc`) | Subspace perturbation decomposition, `Ψ^⊥` invariance for trees/stars vs. graphs with cycles | `Ψ`, `starProjection_Ψ_orthogonal_eq`, `IsTree.orthogonalComplement_Ψ_eq_bot`, `orthogonalComplement_Ψ_ne_bot_of_card_le`, `SimpleGraph.starGraph`, `starGraph_orthogonalComplement_Ψ_eq_bot`, `triangleWitness` |
| §3.2.1 (`subsec.labelRecov`, `eq:ce`, `eq.label`) | Cross-entropy softmax gradients & analytical label recovery | `Finset.softmax`, `Finset.logSumExp`, `crossEntropyLoss`, `logitGrad`, `hasGradientAt_crossEntropyLoss`, `hasGradientAt_crossEntropy_outputWeight`, `analytical_label_recovery_unique` |
| §5.1 (`eq.miCFLp`, Remark 1 `rm.secChannel`) | CFL observation map and invariance under withholding initial weights | `cflObs`, `reconstructCflWeights`, `cflSecChannelObs`, `mutualInfoRV_cflSecChannelObs_eq` |
| §5.2, App. A (`eq.miDFLp`, Prop. 1 `prop.inter`, `pf.prop`, `eq:zt`, `eq:zdif`, `eq.parZeroPas`, `eq.graNoisyz`, `eq.graDif_i`, `eq.z0Partial`, `eq.graVh1`) | Honest subgraph & components, DFL observation equivalence, recovery of noisy gradients, gradient differences, and component gradient sums | `honestSubgraph`, `HonestComponent`, `dflObs`, `dflInterObs`, `dflLowerObs`, `reconstructDflWeights_eq`, `reconstructInitAuxDiff_eq`, `deltaZ_eq_sum_sub_add_initDiff_add`, `recoverNoisyLocalGrad`, `recoverGradDiff`, `recoverCompGradSum`, `prop_inter` |
| App. C (`lm.linear`, `eq:lnMap`, `app.lemma`) | Linear noise mutual-information identity via upper-triangular bijection & Markov chain | `upperTriSumEquiv`, `linearNoiseRow`, `indepFun_diff_pair_linearNoisePrefix`, `lm_linear_fin`, `lm_linear`, `lm_linear_common_of_iIndepFun`, `exists_lm_linear_nonvacuous` |
| §5.2, App. B (`thm_pas2`, `eq.miDFLp_inter`, `eq.miLower`, `pf.thm_pas2`, Remark 2 `rm.graNoisy`) | Theorem 1: intermediate equivalence, `(a)` upper bound & `σ_Z² = 0` equality, `(b)` lower bound, independent/component-noise equalities, & Gaussian `σ_Z² → ∞` limit | `thm_pas2_inter_eq`, `thm_pas2_upper_bound`, `thm_pas2_eq_of_zero_noise`, `thm_pas2_inter_ge_lower`, `thm_pas2_lower_bound`, `lm_linear_with_aux`, `lm_linear_components`, `thm_pas2_lower_eq_of_zero_leakage`, `thm_pas2_gaussian_upper_bound`, `thm_pas2_tendsto_lower_gaussian` |
| §5.3, App. D (`cor.mi`, `eq.miGap`, `pf.cor`, Remark 3 `rm.dpcase`) | Corollary 1 privacy gap `I(X_i; {∇f_j} | O_lower)` & Remark 3 zero-gap when all honest nodes are isolated | `dflLowerNoCorruptGradObs`, `cflObs_mi_eq_dflLower_add_gap`, `cor_mi_ennreal`, `cor_mi_toReal`, `cor_mi_ennreal_noCorruptGrad`, `cor_mi_toReal_noCorruptGrad`, `rm_dpcase_privacyGap_eq_zero`, `rm_dpcase_cfl_eq_dfl` |
| §6.1, App. E.1 (`sec:experimentI`, `eq:costlr`, `equ:bound1_lr`, `equ:bound2_lr`, `app.conv`) | Binary logistic regression gradient differences, `n_i = 1` sample recovery, and zero privacy gap | `Real.sigmoid`, `logisticLoss`, `logisticWeightGrad`, `logisticBiasGrad`, `hasGradientAt_logisticLoss_weights`, `hasDerivAt_logisticLoss_bias`, `logistic_weight_gradDiff_eq`, `logistic_bias_gradDiff_eq`, `logistic_weight_gradDiff_gd_eq`, `logistic_recover_sample_dfl_of_ne`, `logistic_sample_mutualInfo_eq_self`, `logistic_privacyGap_eq_zero_of_ne`, `logistic_cor_mi_gap_eq_zero` |
| §7.2 (Remarks 4 & 5 `rm.graDif`, `rm.graVh1`) | Label-recovery failure from gradient differences & privacy-gap monotonicity under adding honest edges | `gradDiff_label_sign_ambiguity`, `gradDiff_label_same_sign_fin3`, `honestComponent_sum_mi_le`, `dflLowerObs_mono_of_le`, `privacyGap_mono_of_le`, `privacyGap_noCorruptGrad_mono_of_le` |
| Joint Non-Vacuity | Explicit probability witnesses satisfying all theorem/remark hypotheses | `threeNode_path_nonvacuous`, `exists_privacyGap_pos_threeNode`, `exists_rm_dpcase_gap_zero_twoNode`, `exists_rm_graVh1_strict_mono_threeNode`, `exists_thm_pas2_upper_bound_nonvacuous`, `exists_thm_pas2_gaussian_nonvacuous`, `exists_logistic_cor_mi_gap_eq_zero_nonvacuous` |

## Minor Indexing and Notation Notes

The formalization adopts consistent conventions for several minor notation variations in the source:

- Equation `\label{eq:zupc}` (`main.tex:286`) writes `c` where `\label{eq.zupNQ}` writes `\rho`; `Protocol.lean` uses `ρ` uniformly.
- Equation `\label{eq.miDFLp}` (`main.tex:368`) omits corrupt nodes' final weights `{W_j^{(t_{\max})}}_{j \in \mathcal{V}_c}` that are explicitly used in the proof of Proposition 1 (`main.tex:706`); `dflObs` includes `W tMax j` for corrupt nodes `j ∉ honest` (`j ∈ \mathcal{V}_c`).
- Equation `\label{eq.miLower}` (`main.tex:408`) indexes honest gradient differences over `t < tMax` (`Fin tMax`) so every `t + 1` remains within `0 ≤ t ≤ tMax`.
- Appendix C (`\label{app.lemma}`, `main.tex:788`) writes `X_n` once for `g(X_n)` before using `g(X_n)` consistently at `main.tex:796`; `LinearNoiseLemma.lean` uses `g(X_n)` throughout.

## Empirical and Diagram Scope Note

Sections 6.2–6.3, Sections 7–9 (except Remarks 4 and 5 in §7.2), Appendix E.2, Appendix F, and
Figures 1–14 (`figure_new/*.png`; Figure 1 `fig:topo` illustrates centralized star vs.
decentralized mesh topologies) describe empirical training/attack experiments (`LeNet`, `VGG-11`,
`AlexNet`, and `MLP` evaluations on `MNIST`, `CIFAR-10`, `CIFAR-100`, `Tiny ImageNet`, and
`Purchase`) rather than mathematical theorems, and lie outside the deductive scope of this
formalization.

## Formalization Notes

Three literal formula discrepancies in `main.tex` are refuted by
explicit counterexamples under standard Lean axioms and repaired with full downstream proofs:
`\label{rm.graDif}` (`main.tex:534`), `\label{eq:zdif}` (`main.tex:710-712`), and
`\label{equ:bound1_lr}`, `\label{app.conv}` (`main.tex:477, 482,
824-826`). See [Formalization Notes](#formalization-notes) for exact details and theorem names.

This file records literal formula discrepancies identified while formalizing
`main.tex` (`arXiv:2407.09324v1`). Each discrepancy is
repaired cleanly so that all downstream results in the paper remain proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), and each literal misstatement is witnessed
by a standard-Lean-axioms counterexample in `namespace Papers.arxiv_2407_09324`.

### 1. Sign Condition in Remark 4 (`\label{rm.graDif}`, `main.tex:534`)

- **Literal statement in source**: Remark 4 (`main.tex:534`, `arXiv:2407.09324v1`) states that if
  `c ≠ \ell_i`, then both `g_c^{(t)} < 0` and `g_c^{(t+1)} < 0`, claiming this explains why the
  sign of `g_c` cannot recover the true label from gradient differences.
- **Discrepancy**: By the cross-entropy logit-gradient formula in Section 3.2.1 (`main.tex:239-241`),
  `g_c = \mathrm{softmax}(y)_c > 0` for every `c ≠ \ell_i`, whereas `g_{\ell_i} = \mathrm{softmax}(y)_{\ell_i} - 1 < 0`
  (whenever `|C| ≥ 2`). Thus `g_c^{(t)} < 0` holds for `c = \ell_i`, not `c ≠ \ell_i`.
- **Counterexample theorem**: `Papers.arxiv_2407_09324.rm_graDif_literal_counterexample`
  (`ApplicationsAndErrata.lean`) proves `¬ (∀ y₀ y₁ lbl c, c ≠ lbl → logitGrad y₀ lbl c < 0 ∧ logitGrad y₁ lbl c < 0)`.
- **Sharp repair and downstream preservation**: The intended mathematical conclusion—that output
  weight gradient differences `(g_c^{(t)} a_{L-1}^{(t)} - g_c^{(t+1)} a_{L-1}^{(t+1)})` lose the
  unique negative inner-product signature of Section 3.2.1 (`analytical_label_recovery_unique`)—is
  proved in `Papers.arxiv_2407_09324.gradDiff_label_sign_ambiguity` (two-class sign swap and
  label ambiguity) and `Papers.arxiv_2407_09324.gradDiff_label_same_sign_fin3` (three-class
  positive off-target inner product).

### 2. Missing Weight Term in Equation `\label{eq:zdif}` (`main.tex:710-712`)

- **Literal statement in source**: In Appendix A (`main.tex:709-712`, `arXiv:2407.09324v1`),
  line 710 equates `\Delta z_{j|i}^{(t+1)} = z_{i|j}^{(t)} - z_{j|i}^{(t)} + 2\rho B_{i|j} w_i^{(t)}`
  to `\sum_{\tau=1}^t (\Delta z_{i|j}^{(\tau)} - \Delta z_{j|i}^{(\tau)}) + z_{i|j}^{(0)} - z_{j|i}^{(0)}`.
- **Discrepancy**: Expanding `z_{i|j}^{(t)} - z_{j|i}^{(t)}` by telescoping from iteration `0`
  retains the `2 \rho B_{i|j} w_i^{(t)}` term from line 709; omitting it fails already at `t = 0`
  whenever `w_i^{(0)} ≠ 0`. In 0-indexed Lean notation (`deltaZ z τ i j = z (τ + 1) i j - z τ i j`),
  the sum ranges over `τ ∈ Finset.range t`.
- **Counterexample theorem**: `Papers.arxiv_2407_09324.eq_zdif_literal_counterexample`
  (`ApplicationsAndErrata.lean`) constructs a 2-node PDMM (`θ = 1`, `ρ = 1`) trajectory satisfying
  `IsDflAuxUpdate` everywhere with `w t i ≠ 0` such that `z 0 0 1 - z 0 1 0 ≠ deltaZ z 0 1 0`.
- **Sharp repair and downstream preservation**: `Papers.arxiv_2407_09324.repaired_eq_zdif`
  (`ApplicationsAndErrata.lean`) and `Papers.arxiv_2407_09324.deltaZ_eq_sum_sub_add_initDiff_add`
  (`AdversaryKnowledge.lean`) prove the sharp identity
  `deltaZ z t j i = ∑ τ ∈ Finset.range t, (deltaZ z τ i j - deltaZ z τ j i) + (z 0 i j - z 0 j i) + (2 * ρ * edgeSign i j) • w t i`.
  Moreover, `reconstructInitAuxDiff_eq` recovers `z 0 i j - z 0 j i` directly at `t = 0` from
  `(deltaZ z 0, w 0)`, preserving Proposition 1 (`prop_inter`) and Theorem 1 (`thm_pas2_inter_eq`).

### 3. Time-Index Shift in Logistic Gradient-Difference Identities (`main.tex:477, 482, 824-826`)

- **Literal statement in source**: Equations `\label{equ:bound1_lr}` (`main.tex:477`) and
  `\label{equ:bound2_lr}` (`main.tex:482`), together with the single-step gradient-descent
  display in Appendix E.1 (`\label{app.conv}`, `main.tex:824-826`, `arXiv:2407.09324v1`), write
  `-\sum_{j \in \mathcal{N}_i} B_{i|j} \Delta z_{w,i|j}^{(t)}` (and `\Delta z_{b,i|j}^{(t)}`) on the
  right-hand side of `\nabla f_i^{(t+1)} - \nabla f_i^{(t)}`, and `\label{app.conv}` shifts the
  gradient-descent weight differences to `w_i^{(t)} - w_i^{(t+1)}` and `w_i^{(t-1)} - w_i^{(t)}`.
- **Discrepancy**: Because the stationarity equations at steps `t + 1` and `t` contain
  `z_{i|j}^{(t+1)}` and `z_{i|j}^{(t)}`, their difference involves
  `\Delta z_{i|j}^{(t+1)} = z_{i|j}^{(t+1)} - z_{i|j}^{(t)}` (`deltaZ z t i j` in Lean), not
  `\Delta z_{i|j}^{(t)}` (`deltaZ z (t - 1) i j`). Likewise, under forward gradient-descent steps
  `w_i^{(s+1)} - w_i^{(s)} = -\mu (\nabla_w f_i(w_i^{(s)}, b_i^{(s)}) + \sum_j B_{i|j} z_{w,i|j}^{(s)} + \rho d_i w_i^{(s)})`,
  evaluating at `s = t + 1` and `s = t` produces `(1/\mu)(w_i^{(t+1)} - w_i^{(t+2)})` and
  `(\rho d_i - 1/\mu)(w_i^{(t)} - w_i^{(t+1)})` alongside `\Delta z_{w,i|j}^{(t+1)}`.
- **Counterexample theorem**: `Papers.arxiv_2407_09324.equ_bound1_lr_literal_counterexample`
  (`ApplicationsAndErrata.lean`) exhibits a 2-node (`n = 1`, `ρ = 1`, `θ = 1`) logistic regression
  trajectory satisfying `IsDflStationary` and `IsDflAuxUpdate` at every iteration where at `t = 1`
  the literal `deltaZ zw 0` and `deltaZ zb 0` formulas fail while the repaired `deltaZ zw 1` and
  `deltaZ zb 1` identities hold.
- **Sharp repair and downstream preservation**: `Papers.arxiv_2407_09324.logistic_weight_gradDiff_eq`,
  `Papers.arxiv_2407_09324.logistic_bias_gradDiff_eq`, and
  `Papers.arxiv_2407_09324.logistic_weight_gradDiff_gd_eq` (`ApplicationsAndErrata.lean`) prove
  the exact identities, and `logistic_recover_sample_of_ne`, `logistic_recover_sample_dfl_of_ne`,
  `logistic_sample_mutualInfo_eq_self`, `logistic_privacyGap_eq_zero_of_ne`,
  `logistic_cor_mi_gap_eq_zero`, and `exists_logistic_cor_mi_gap_eq_zero_nonvacuous` carry through
  the full `n_i = 1` sample-recovery and zero-privacy-gap conclusions.

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2407_09324'
```

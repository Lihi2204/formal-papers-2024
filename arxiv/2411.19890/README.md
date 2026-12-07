# Formalization of `arXiv:2411.19890v3`: *Reverse-Type Data Processing Inequality*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Reverse-Type Data Processing Inequality*
- **Author(s)**: Paula Belzig, Li Gao, Graeme Smith, Peixue Wu
- **Copyright**: Copyright © 2025 Paula Belzig, Li Gao, Graeme Smith, Peixue Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19890 (`arXiv:2411.19890v3`); DOI: https://doi.org/10.1007/s00220-025-05474-4; Communications in Mathematical Physics (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory contains a complete Lean 4 formalization of *Reverse-Type Data Processing Inequality* (`arXiv:2411.19890v3`, `Final.tex`) built on canonical quantum-information carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

- **Axioms**: Every theorem in `Papers.arxiv_2411_19890` and in the supporting `PaperLib.InformationTheory.QuantumChannel.*` modules is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
- **Formalization Notes**: Five repairable discrepancies and three minor typographical/convention clarifications in the source text are documented below under `## Formalization Notes`, with each discrepancy paired with a formal counterexample and a verified sharp repair.
- **Section 7 numerical remarks**: The paper's Section 7 includes MATLAB numerical optimization experiments (`fminunc`) and plots (`thefunction.pdf`, `ampdampetacheck.pdf`, `RegionPlot.pdf`, `Rainbow2.pdf`), together with two open conjectures for closed-form amplitude-damping coefficients. All analytical statements in Section 7—including Definition 7.1, the complete depolarizing contraction bound $\eta_{\mathcal{D}_p, \mathrm{id}}^{cb} \le 1 - p$, the informational-degradability criterion for flagged mixtures, and the two explicit boundary ratio limits (`tendsto_relEntropy_ratio_ampDamp_ket_one`, `tendsto_relEntropy_ratio_ampDamp_pauliX`)—are formally proved.

---

## Module Map

All paper-specific declarations are defined under [`Papers/arxiv_2411_19890/`](Papers/arxiv_2411_19890/) inside `namespace Papers.arxiv_2411_19890`.

| Module | Paper Section(s) | Main Formalized Results |
| :--- | :--- | :--- |
| `Defs.lean` | Sec. 1, 2, 7 | `relExpansionCoeff`, `relContractionCoeff`, `expansionCoeff`, `contractionCoeff`, `cqState`, `IsDegradable`, `IsAntiDegradable`, `IsLessNoisy`, `IsInfoDegradable`, `coherentInfo`, `completeRelContractionCoeff`, `completeRelExpansionCoeff` |
| `Channels.lean` | Sec. 2, 3, 4.3, 5, 6 | `blochState`, `qubitAuxF`, `depolarizingChannel`, `dephasingChannel`, `qubitDephasingChannel`, `ampDampChannel`, `ampDampIsometry`, `flaggedAmpDamp`, `erasureChannel` |
| `PureStateChannels.lean` | Sec. 3 (Lemma 3.2) | `isIsometry_or_replacer_of_preserves_pureState`, `preserves_pureState_iff` |
| `Impossibility.lean` | Sec. 1, 3 (Thm. 1.1, Thm. 3.1) | `expansionCoeff_impossibility_cases`, `expansionCoeff_eq_one_iff_isUnitary`, `expansionCoeff_eq_zero_iff_not_isUnitary`, `expansionCoeff_erasureChannel` |
| `ComparisonCriteria.lean` | Sec. 4.1–4.2, App. A.1 | `relativeEntropy_comparison_iff_bkmMetric` (Lemma 4.1), `bkmMetric_le_of_le_smul` (Lemma 4.2), `exists_isCompletelyPositive_not_hsPosSemidef`, `bkmMetric_comparison_dephasing` (Lemma 4.3) |
| `QubitBkm.lean` | Sec. 4.3 (Lemma 4.4) | `bkmMetric_blochState_eq`, `bkmMetric_blochState_eq_trig`, `bkmMetric_blochState_pure_eq_top`, monotonicity and limits of `qubitAuxF` |
| `QubitChannelBkm.lean` | Sec. 4.3 (Lemma 4.5, Rem. 4.6) | `qubitChannelMatrix`, `qubitChannelShift`, `qubit_relContractionCoeff_le`, `qubit_le_relExpansionCoeff`, `qubit_relContraction_and_le_relExpansion` |
| `Depolarizing.lean` | Sec. 5.1 (Props. 5.1, 5.2, 5.4, Rem. 5.3) | `le_relExpansionCoeff_depolarizing`, `relContractionCoeff_depolarizing_le`, `relExpansionCoeff_depolarizing_fin_two`, `relContractionCoeff_depolarizing_fin_two`, `contractionCoeff_depolarizing_fin_two`, `depolarizing_fin_two_fixed_maxMixed_pos` (Rem. 3.4), `prop_five_three_repaired`, `prop_five_three_counterexample` |
| `Dephasing.lean` | Sec. 5.2 (Props. 5.5, 5.7, Ex. 5.6) | `contractionCoeff_dephasing`, `relContractionCoeff_dephasing_eq_one_of_comp`, `relContractionCoeff_dephasing_counterexample`, `prop_five_four_repaired`, `prop_five_four_counterexample`, `example_five_five_repaired`, `example_five_five_counterexample_zero`, `example_five_five_counterexample_not_psd`, `relExpansionCoeff_qubitDephasing_pos` |
| `TraceContraction.lean` | Sec. 6.2, App. A.2 (Lemma 6.2) | `contractionCoeff_between_traceContractCoeff` ($\eta_{\mathrm{Tr}}(\mathcal{N})^2 \le \eta_{\mathcal{N}} \le \eta_{\mathrm{Tr}}(\mathcal{N})$) |
| `AmplitudeDamping.lean` | Sec. 5.3, 6.2, 7 (Prop. 5.8, Lemma 6.3, Thm. 1.2) | `traceContractCoeff_ampDampChannel`, `contractionCoeff_ampDampChannel_bounds`, `relExpansionCoeff_ampDamp_pos`, `relContractionCoeff_ampDamp_le_of_le`, `table1_row5_counterexample`, `two_thirds_le_relExpansionCoeff_ampDamp_point`, `tendsto_relEntropy_ratio_ampDamp_ket_one`, `tendsto_relEntropy_ratio_ampDamp_pauliX` |
| `FlaggedChannels.lean` | Sec. 6.1–6.2 | `flaggedSumChannel`, `flaggedSumIsometry`, `flaggedMixtureIsometry`, `complementary_flaggedMixtureIsometry`, `isDegradable_iff_isDegradableFor` |
| `MutualInfoIdentities.lean` | Sec. 6.1 | `quantumMutualInfo_cqState_eq_sum_relativeEntropy`, `quantumMutualInfo_flaggedSum_tensorId`, `quantumMutualInfo_flaggedMixture_tensorId`, `quantumMutualInfo_cqState_le_of_relExpansion`, `quantumMutualInfo_cqState_le_of_contraction` |
| `LessNoisyApplication.lean` | Sec. 1, 6 (Thm. 1.3, Props. 6.1, 6.4, Cor. 6.5) | `isLessNoisy_flaggedSum`, `isLessNoisy_flaggedMixture`, `not_isDegradable_flaggedAmpDamp`, `isLessNoisy_flaggedAmpDamp_case1`, `isLessNoisy_flaggedAmpDamp_case2`, `corollary_six_five`, `flaggedAmpDamp_concrete_lessNoisy_not_degradable`, `pmin_literal_counterexample` |
| `CompleteCoefficients.lean` | Sec. 7 (Def. 7.1) | `quantumMutualInfo_depolarizing_tensorId_le`, `completeRelContractionCoeff_depolarizing_le`, `isInfoDegradable_flaggedSum`, `isInfoDegradable_flaggedMixture` |

---

## Supporting Shared Modules (`PaperLib`)

Reusable quantum-channel theory used by this formalization lives in `PaperLib/InformationTheory/QuantumChannel/`:

- `MatrixChannel.lean`: density matrices, pure states, Choi matrices, complete positivity, Kraus and Stinespring representations, `QuantumChannel`, `cpLE`, `complementaryOfIsometry`, `flaggedMixture`, `tensorId`.
- `BkmMetric.lean`: Bogoliubov–Kubo–Mori (BKM) metric, integral representations of Umegaki relative entropy, and operator-order monotonicity.
- `HilbertSchmidt.lean`: matrix positive part, trace norm, Hockey-Stick divergence, Schatten norms, and trace-norm contraction coefficients.
- `HockeyStickIntegral.lean` & `DataProcessing.lean`: Frenkel integral representation of relative entropy via Hockey-Stick divergences, joint convexity of relative entropy, and quantum data processing inequalities for relative entropy and the BKM metric.

---

## Formalization Notes

Source version: `arXiv:2411.19890v3` (`Final.tex`, published in *Communications in Mathematical Physics*, 2025, DOI: `10.1007/s00220-025-05474-4`). All five mathematical discrepancies noted below are minor and repairable; each is accompanied by a formally verified counterexample to the literal statement under standard Lean axioms together with a verified sharp repair and all downstream results.

### 1. Missing Factor of `1/2` in Proposition 5.4 (`Final.tex:919-924`, `arXiv:2411.19890v3`)

- **Literal statement**: If $0 < \lambda_{\min} < \lambda_{\max} < \infty$ satisfy $\lambda_{\min} I \le \mathcal{M}(\tau) \le \lambda_{\max} I$ for every density operator $\tau$, then
  $$\frac{1}{\lambda_{\max}} \|\mathcal{M}(\rho - \sigma)\|_2^2 \le D(\mathcal{M}(\rho) \| \mathcal{M}(\sigma)) \le \frac{1}{\lambda_{\min}} \|\mathcal{M}(\rho - \sigma)\|_2^2.$$
- **Cause**: Integrating the constant bound in the double-integral representation $D(\rho \| \sigma) = \int_0^1 \int_0^s g_{\rho_t}(\rho - \sigma)\,dt\,ds$ yields $\int_0^1 \int_0^s 1\,dt\,ds = \frac{1}{2}$, which was omitted from both outer factors. (In Proposition 5.1 the factors of $\frac{1}{2}$ cancel when taking ratios of relative entropies.)
- **Formal counterexample**: `Papers.arxiv_2411_19890.prop_five_three_counterexample` (`Papers/arxiv_2411_19890/Depolarizing.lean`) takes the qubit depolarizing channel $\mathcal{M} = \mathcal{D}_{1/2}$, $\lambda_{\min} = \frac{1}{4}$, $\lambda_{\max} = \frac{3}{4}$, $\rho = \mathrm{diag}(3/5, 2/5)$, and $\sigma = \frac{1}{2} I_2$, and proves $D(\mathcal{M}(\rho) \| \mathcal{M}(\sigma)) < \frac{1}{3/4} \|\mathcal{M}(\rho - \sigma)\|_2^2$.
- **Repaired statement**: `Papers.arxiv_2411_19890.prop_five_three_repaired` proves
  $$\frac{1}{2 \lambda_{\max}} \|\mathcal{M}(\rho - \sigma)\|_2^2 \le D(\mathcal{M}(\rho) \| \mathcal{M}(\sigma)) \le \frac{1}{2 \lambda_{\min}} \|\mathcal{M}(\rho - \sigma)\|_2^2.$$

### 2. Unqualified $\eta_{\Phi, \Phi'} = 1$ for Pairs of Dephasing Channels (`Final.tex:206, 208, 987-990`, `arXiv:2411.19890v3`)

- **Literal statement**: Table 1 (Rows 3–4, `Final.tex:206, 208`) and Section 5.2 (`Final.tex:987-990`) state $\eta_{\Phi, \Phi'} = 1$ for pairs of generalized or qubit dephasing channels without stating a degradation/ordering assumption between $\Phi$ and $\Phi'$ in those statements (although `Final.tex:189` immediately preceding Table 1 informally frames the section around channels related by a degrading condition $\mathcal{D} \circ \mathcal{M} = \mathcal{N}$).
- **Cause**: Restricting to diagonal states proves the lower bound $\eta_{\Phi, \Phi'} \ge 1$, but the upper bound $\eta_{\Phi, \Phi'} \le 1$ requires $\Phi$ to be a degradation of $\Phi'$ (so that $D(\Phi(\rho) \| \Phi(\sigma)) \le D(\Phi'(\rho) \| \Phi'(\sigma))$ by the data processing inequality).
- **Formal counterexample**: `Papers.arxiv_2411_19890.relContractionCoeff_dephasing_counterexample` and `Papers.arxiv_2411_19890.relContractionCoeff_qubitDephasing_gt_one` (`Papers/arxiv_2411_19890/Dephasing.lean`) prove that for qubit dephasing channels $\Phi_{1/4}$ and $\Phi_{1/2}$, $\eta_{\Phi_{1/4}, \Phi_{1/2}} \ge \left(\frac{3/4}{1/2}\right)^2 = \frac{9}{4} > 1$.
- **Repaired statements**: `Papers.arxiv_2411_19890.one_le_relContractionCoeff_dephasing`, `Papers.arxiv_2411_19890.relContractionCoeff_dephasing_eq_one_of_comp`, `Papers.arxiv_2411_19890.relContractionCoeff_dephasing_eq_one_of_hadamard`, and `Papers.arxiv_2411_19890.relContractionCoeff_qubitDephasing_eq_one` establish $\eta_{\Phi_\Gamma, \Phi_{\Gamma'}} \ge 1$ unconditionally and $\eta_{\Phi_\Gamma, \Phi_{\Gamma'}} = 1$ whenever $\Phi_\Gamma$ degrades $\Phi_{\Gamma'}$ (in particular, whenever $|1 - p_1| \le |1 - p_2|$ for qubit dephasing channels).

### 3. Missing Support Hypothesis in Proposition 5.5 (`Final.tex:992-1009`) and PSD Condition in Example 5.6 (`Final.tex:1045-1056`, `arXiv:2411.19890v3`)

- **Literal statements**:
  1. Proposition 5.5 (`Final.tex:992-1009`) defines $\widehat{\Gamma}_{ij} = 0$ when $\Gamma'_{ij} = 0$ and $\frac{\Gamma'_{ij} - (1 - \varepsilon)\Gamma_{ij}}{\varepsilon \Gamma'_{ij}}$ when $\Gamma'_{ij} > 0$, assumes $(1 - \varepsilon)\Gamma \le \Gamma' \le (1 + \varepsilon)\Gamma$ and $\widehat{\Gamma} \ge 0$, and asserts $\Phi_{\widehat{\Gamma}} \circ \Phi_{\Gamma'} = \Phi_{\widetilde{\Gamma}}$ and $\widecheck{\eta}_{\Phi_{\Gamma'}, \Phi_\Gamma} \ge \frac{(1 - 2\varepsilon)(1 - \varepsilon)}{(1 + 2\varepsilon)(1 + \varepsilon)}$.
  2. Example 5.6 (`Final.tex:1045-1056`) states that for qubit dephasing channels $\Phi_{p'}, \Phi_p$, the condition $0 < p < p' \le (1 + \varepsilon)p$ with $\varepsilon \in (0, 1/2)$ implies both assumptions of Proposition 5.5 and the same lower bound.
- **Cause**: When $\Gamma'_{ij} = 0$ while $\Gamma_{ij} \ne 0$, $(\widehat{\Gamma} \odot \Gamma')_{ij} = 0 \ne -\frac{1 - \varepsilon}{\varepsilon} \Gamma_{ij} = \widetilde{\Gamma}_{ij}$, so $\Phi_{\widehat{\Gamma}} \circ \Phi_{\Gamma'} \ne \Phi_{\widetilde{\Gamma}}$. In Example 5.6, $0 < p < p' \le (1 + \varepsilon)p$ allows $p' = 1$ (where $\Gamma'_{01} = 0$ and $\Phi_{p'}$ destroys all coherence) and, even when $p' < 1$, allows $\widehat{\Gamma}_{01} < -1$ so $\widehat{\Gamma}$ fails to be positive semidefinite.
- **Formal counterexamples**:
  - `Papers.arxiv_2411_19890.prop_five_four_counterexample` (`Papers/arxiv_2411_19890/Dephasing.lean`): $\Gamma = \bigl(\begin{smallmatrix} 1 & 1/5 \\ 1/5 & 1 \end{smallmatrix}\bigr)$, $\Gamma' = I_2$, $\varepsilon = 1/4$ satisfies every literal hypothesis of Proposition 5.5 (with $\widehat{\Gamma} = I_2 \ge 0$), yet $\widecheck{\eta}_{\Phi_{\Gamma'}, \Phi_\Gamma} = 0$.
  - `Papers.arxiv_2411_19890.example_five_five_counterexample_zero`: $p = 4/5$, $p' = 1$, $\varepsilon = 1/4$ satisfies $0 < p < p' \le (1 + \varepsilon)p$ with $p' \le 1$, yet $\widecheck{\eta}_{\Phi_{p'}, \Phi_p} = 0$.
  - `Papers.arxiv_2411_19890.example_five_five_counterexample_not_psd`: $p = 3/4$, $p' = 15/16$, $\varepsilon = 1/4$ satisfies $0 < p < p' \le (1 + \varepsilon)p$ with $p' < 1$, yet $\widehat{\Gamma}$ is not positive semidefinite ($\widehat{\Gamma}_{01} = -8$).
- **Repaired statements**:
  - `Papers.arxiv_2411_19890.prop_five_four_repaired` adds the entrywise support condition $\forall i, j,\; \Gamma'_{ij} = 0 \implies \Gamma_{ij} = 0$ and proves $\widecheck{\eta}_{\Phi_{\Gamma'}, \Phi_\Gamma} \ge \frac{(1 - 2\varepsilon)(1 - \varepsilon)}{(1 + 2\varepsilon)(1 + \varepsilon)}$.
  - `Papers.arxiv_2411_19890.example_five_five_repaired` adds $p' - p \le \frac{2\varepsilon}{1 + \varepsilon}(1 - p)$, which ensures $p' < 1$ and $\widehat{\Gamma} \ge 0$, and proves the stated lower bound.

### 4. Missing Parameter Order in Theorem 1.2 / Table 1 Row 5 (`Final.tex:210`, `arXiv:2411.19890v3`)

- **Literal statement**: Table 1 Row 5 (`Final.tex:210`) lists $\eta_{\mathcal{A}_{\gamma_1}, \mathcal{A}_{\gamma_2}} \le \sqrt{\frac{1 - \gamma_1}{1 - \gamma_2}}$ for qubit amplitude damping channels without stating $\gamma_2 \le \gamma_1$ in the table entry (although `Final.tex:189` immediately preceding Table 1 informally frames the section around a degrading relation $\mathcal{D} \circ \mathcal{M} = \mathcal{N}$).
- **Cause**: The composition $\mathcal{A}_{\gamma_1} = \mathcal{A}_{\frac{\gamma_1 - \gamma_2}{1 - \gamma_2}} \circ \mathcal{A}_{\gamma_2}$ used to apply Lemma 6.3 requires $\gamma_2 \le \gamma_1$. When $\gamma_1 < \gamma_2$, the ratio $D(\mathcal{A}_{\gamma_1}(\rho) \| \mathcal{A}_{\gamma_1}(\sigma)) / D(\mathcal{A}_{\gamma_2}(\rho) \| \mathcal{A}_{\gamma_2}(\sigma))$ can exceed $\sqrt{(1 - \gamma_1)/(1 - \gamma_2)}$.
- **Formal counterexample**: `Papers.arxiv_2411_19890.table1_row5_counterexample` (`Papers/arxiv_2411_19890/AmplitudeDamping.lean`) takes $\gamma_1 = 1/5$, $\gamma_2 = 4/5$, $\rho = \mathrm{diag}(1, 0)$, and $\sigma = \mathrm{diag}(9/10, 1/10)$ and proves $\eta_{\mathcal{A}_{1/5}, \mathcal{A}_{4/5}} > 2 = \sqrt{(1 - 1/5)/(1 - 4/5)}$.
- **Repaired statement**: `Papers.arxiv_2411_19890.relContractionCoeff_ampDamp_le_of_le` proves $\eta_{\mathcal{A}_{\gamma_1}, \mathcal{A}_{\gamma_2}} \le \sqrt{\frac{1 - \gamma_1}{1 - \gamma_2}}$ whenever $0 \le \gamma_2 \le \gamma_1 < 1$.

### 5. Sign Typo in the Auxiliary Formula for $p_{\min}(\gamma_1, \gamma_2)$ (`Final.tex:1670`, `arXiv:2411.19890v3`)

- **Literal statement**: In the paragraph following Corollary 6.5 (`Final.tex:1670`), the printed formula
  $$p_{\min}(\gamma_1, \gamma_2) := \frac{1}{1 - \bigl(1 - \sqrt{1 - \frac{1 - 2\gamma_1}{1 - \gamma_1}}\bigr)\frac{(1 - \gamma_1)(1 - \gamma_2)}{\gamma_1 \gamma_2}}$$
  has a minus sign in the denominator instead of a plus sign (and the preceding prose writes swapped indices in $\widecheck{\eta}_{\mathcal{A}_{\gamma_2}, \mathcal{A}_{1-\gamma_1}}$).
- **Formal counterexample**: `Papers.arxiv_2411_19890.pmin_literal_counterexample` (`Papers/arxiv_2411_19890/LessNoisyApplication.lean`) evaluates the literal expression at $(\gamma_1, \gamma_2) = (1/5, 81/100)$ to $81/43 > 1$, so it cannot lie in the interval $\bigl[\frac{1}{1 + \widecheck{\eta}_{\mathcal{A}_{\gamma_1}, \mathcal{A}_{1-\gamma_2}}(1 - \eta_{\mathcal{A}_{\widetilde{\gamma}_1}})}, 1\bigr]$.
- **Repaired statement**: The actual theorem statements in Theorem 1.3 (`Final.tex:223`) and Proposition 6.4 (`Final.tex:1657`) contain the correct plus sign in the denominator and are formalized verbatim in `Papers.arxiv_2411_19890.isLessNoisy_flaggedAmpDamp_case1`, `Papers.arxiv_2411_19890.isLessNoisy_flaggedAmpDamp_case2`, `Papers.arxiv_2411_19890.corollary_six_five`, and the concrete witness `Papers.arxiv_2411_19890.flaggedAmpDamp_concrete_lessNoisy_not_degradable` at $(p, \gamma_1, \gamma_2) = (3/4, 1/5, 81/100)$.

### 6. Minor Typographical and Convention Clarifications (`arXiv:2411.19890v3`)

- **Lemma 4.3 codomain and `ENNReal.ofReal` clamping (`Final.tex:575`, `Papers/arxiv_2411_19890/ComparisonCriteria.lean`)**: `Final.tex:575` writes $\mathcal{D} \in \mathcal{L}(\mathbb{B}(\mathcal{H}_A), \mathbb{B}(\mathcal{H}_A))$, whereas $\mathcal{D} \circ \mathcal{N} = \Phi$ with $\mathcal{N}, \Phi : \mathbb{B}(\mathcal{H}_A) \to \mathbb{B}(\mathcal{H}_B)$ and $\mathcal{D}(\omega) \le c\,\omega$ on $\mathcal{H}_B$ requires $\mathcal{D} \in \mathcal{L}(\mathbb{B}(\mathcal{H}_B), \mathbb{B}(\mathcal{H}_B))$ (`D : QuantumChannel n n`). In `bkmMetric_comparison_dephasing`, the scalar factor is wrapped in `ENNReal.ofReal`, which agrees with $\frac{(1 - 2\varepsilon)(1 - \varepsilon)}{1 + c\varepsilon(1 - \varepsilon)}$ on $\varepsilon \in (0, 1/2)$ and clamps to `0` on $[1/2, 1)$.
- **Proposition 5.2 parameter order (`Final.tex:858-866`, `Papers/arxiv_2411_19890/Depolarizing.lean`)**: `Final.tex:858-866` inherits Section 5.1's standing order $0 < p_2 < p_1 < 1$ (`Final.tex:827`); `relExpansionCoeff_depolarizing_fin_two` and `relContractionCoeff_depolarizing_fin_two` state $0 < p_2 < p_1 < 1$ explicitly, while `relExpansionCoeff_depolarizing_fin_two_of_lt` and `relContractionCoeff_depolarizing_fin_two_of_lt` record the swapped regime $0 < p_1 < p_2 < 1$.
- **Definition 7.1 output space (`Final.tex:1712`, `Papers/arxiv_2411_19890/Defs.lean`)**: `Final.tex:1712` prints $\mathcal{M} : \mathbb{B}(\mathcal{H}_A) \to \mathbb{B}(\mathcal{H}_{B_1})$ instead of $\mathbb{B}(\mathcal{H}_{B_2})$; `completeRelContractionCoeff` and `completeRelExpansionCoeff` allow distinct output Hilbert spaces `n₁` and `n₂`.

---

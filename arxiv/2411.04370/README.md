# Non-Reciprocal Beyond Diagonal RIS: Multiport Network Models and Performance Benefits in Full-Duplex Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hongyu Li and Bruno Clerckx, *Non-Reciprocal Beyond Diagonal RIS: Multiport Network Models and Performance Benefits in Full-Duplex Systems* (`arXiv:2411.04370v2`, `FINAL_VERSION.tex`).

## Source & Attribution

- **Title**: *Non-Reciprocal Beyond Diagonal RIS: Multiport Network Models and Performance Benefits in Full-Duplex Systems*
- **Author(s)**: Hongyu Li, Bruno Clerckx
- **Copyright**: Copyright © 2025 Hongyu Li, Bruno Clerckx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.04370 (`arXiv:2411.04370v2`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate derivations, analytical bounds, structural propositions, and explicit witnesses from Sections II–V and the Appendix of `FINAL_VERSION.tex` (pinned to `arXiv:2411.04370v2`, English source) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix/Procrustes/singular-value foundations inside `namespace Papers.arxiv_2411_04370`.

Three local statement discrepancies in `FINAL_VERSION.tex` (lines 190, 293–294, and 799) are formally witnessed by counterexamples and replaced by their exact repaired forms (see [Formalization Notes](#formalization-notes)). In addition, three minor typographical notations in the source text are handled cleanly in the formalization: line 610 writes `diag(σ_{X,1}, σ_{X,1})` and `diag(σ_{Y,1}, σ_{Y,1})` where `diag(σ_{X,1}, σ_{X,2})` and `diag(σ_{Y,1}, σ_{Y,2})` are intended; line 727 writes `\tilde{\Theta}^R` for Eq. (47) where `\Theta^R` is intended; and the Fig. 4 caption (line 415) writes "two full-duplex users" where Section IV.A (line 409) specifies two half-duplex users. Numerical/Monte-Carlo plots (Figs. 4–10) contain no additional theorems beyond the formalized analytical formulas in Sections IV–V.

## Module Overview

- Root export: [Papers/arxiv_2411_04370.lean](Papers/arxiv_2411_04370/)
- [`MultiportModel.lean`](Papers/arxiv_2411_04370/MultiportModel.lean): Impedance–scattering law Eq. (1) (`scatteringOfImpedance`), port wave relations Eqs. (2)–(6), RIS classification (`Principles 1–2`, `Remark 1`), skew-Hermitian unitary equivalence (`scatteringOfImpedance_mem_unitaryGroup_iff`), and general 3-block multiport full-duplex channel Eqs. (7)–(10b) (`generalChannel`, `generalChannel_mulVec_eq`).
- [`ChannelReduction.lean`](Papers/arxiv_2411_04370/ChannelReduction.lean): `Assumptions 1–3` (Eq. (11)), `Result 1` Eqs. (12)–(14b) (repaired `result1STT`, `result1STI`, `scatteringOfImpedance_simplifiedImpedance_blocks`, `result1_generalChannel`), `Assumption 4` & `Result 2` Eqs. (15)–(21d) (`ssChannel`, `result2_generalChannel_zero_ZTR`, `ssChannel_fromBlocks`), `Remark 2` Eq. (22) (`noSSChannel`, `ssChannel_eq_noSSChannel_sub`), and Section IV.A `Assumptions 5–6`, `Result 3` Eqs. (23)–(24), channel strengths, achievable rates Eqs. (27a)–(29b), and upper-bound quantities Eqs. (30)–(37).
- [`ReciprocalDesign.lean`](Papers/arxiv_2411_04370/ReciprocalDesign.lean): Section IV.B power upper bounds Eqs. (30), (32), (34), (36) (`strengthSS_D_le_maxStrengthSS_D`, `strengthSS_U_le_maxStrengthSS_U`, `strengthNoSS_D_le_maxStrengthNoSS_D`, `strengthNoSS_U_le_maxStrengthNoSS_U`) and sharp equality conditions Eqs. (31), (33), (35), (37) (including phase-invariant equivalences), plus Section IV.C transpose equivalences Eqs. (33)↔(38) and (37)↔(39), symmetric unitary two-vector attainment via Takagi factorization (`exists_symm_unitary_mulVec_eq`), simultaneous reciprocal achievement IFFs, and a `Fin 3` misalignment counterexample (`exists_misaligned_not_symm_unitary_maxStrength`).
- [`NonReciprocalProcrustes.lean`](Papers/arxiv_2411_04370/NonReciprocalProcrustes.lean): Section IV.D unitary Procrustes problem Eqs. (40)–(41b), `IsAlignedSVD`, `Proposition 1` Properties 1–4 Eqs. (42)–(45) and Appendix Eqs. (56)–(61) (`prop1_property1_isLeast` through `prop1_property4_lower_eq_iff`), `Corollary 1` (`corollary1_ss`, `corollary1_noSS`), `Remark 3` (`remark3_eq_map_star_mul_swap_ss`, `remark3_alignedSVD_of_eq_map_star_mul_swap`), and the `Fin 3` strict non-reciprocal advantage witness (`remark3_strict_advantage_witness`).
- [`LoSAnalysis.lean`](Papers/arxiv_2411_04370/LoSAnalysis.lean): Section V ULA steering vectors Eq. (46) (`ulaSteering`, `losFading`, `losChannel`), closed-form reciprocal matrices Eqs. (47) & (49) (`optRecipThetaSS`, `optRecipThetaNoSS`), uplink power bounds & 4× structural-scattering gain Eqs. (48), (50), and `Remark 4` (`maxStrengthSS_U_los_le_four_mul`, `maxStrengthSS_U_los_eq_four_mul_iff`, `remark4_four_times_los_gain`), repaired Eq. (55) mismatch cancellation (`normalizedStrengthSS_U_optRecipThetaNoSS_eq`, `normalizedStrengthSS_U_optRecipThetaNoSS_eq_zero`), beam patterns Eqs. (51a)–(52d), aligned LoS singular values (`aligned_los_incidentMatrix_singularValues`), and interference maxima (`los_structural_scattering_interference_max`).
- [`Errata.lean`](Papers/arxiv_2411_04370/Errata.lean): Counterexamples (`erratum_lossless_re_zero_not_equiv_unitary`, `erratum_result1_eq13a_missing_ARI_ZIT`, `erratum_eq55_missing_abs_display`) and joint non-vacuity witnesses (`nonvacuity_generalChannel_result1`, `nonvacuity_result2_caseStudy_rates`).

## Formalization Notes

This note documents statement discrepancies identified in `FINAL_VERSION.tex` (`arXiv:2411.04370v2`) when translating the mathematical claims into Lean 4 under standard Lean axioms, together with formal counterexamples in [`Errata.lean`](Papers/arxiv_2411_04370/Errata.lean) and exact repaired versions used in the remaining modules.

### 1. Lossless RIS Condition for Non-Reciprocal Impedance Networks (`FINAL_VERSION.tex:190`)

- **Source statement**: Section II.B (`FINAL_VERSION.tex:190`, `arXiv:2411.04370v2`) states that assuming a lossless reconfigurable impedance network means $\Re\{\mathbf{Z}_I\} = \mathbf{0}_{N_I \times N_I}$, yielding a unitary scattering matrix $\mathbf{\Theta}^\mathsf{H}\mathbf{\Theta} = \mathbf{I}_{N_I}$ via Eq. (1).
- **Discrepancy**: For non-reciprocal (non-symmetric) networks, neither direction holds in general: real skew-symmetric impedances have nonzero real parts yet produce unitary scattering matrices, while purely imaginary non-Hermitian impedances ($\Re\{\mathbf{Z}_I\} = \mathbf{0}$) need not produce unitary scattering matrices. The exact equivalence is skew-Hermiticity $\mathbf{Z}_I^\mathsf{H} = -\mathbf{Z}_I$, which reduces to $\Re\{\mathbf{Z}_I\} = \mathbf{0}$ under reciprocity ($\mathbf{Z}_I = \mathbf{Z}_I^\mathsf{T}$).
- **Formal counterexample & repair**:
  - Counterexample: `Papers.arxiv_2411_04370.erratum_lossless_re_zero_not_equiv_unitary` and `Papers.arxiv_2411_04370.not_forall_unitary_iff_re_zero` in [`Errata.lean`](Papers/arxiv_2411_04370/Errata.lean) exhibit $2 \times 2$ matrices $\mathbf{Z}_1 = \begin{bsmallmatrix} 0 & 1 \\ -1 & 0 \end{bsmallmatrix}$ (unitary scattering at $Z_0 = 1$, nonzero real part) and $\mathbf{Z}_2 = \begin{bsmallmatrix} 0 & 2\jmath \\ -2\jmath & 0 \end{bsmallmatrix}$ ($\Re\{\mathbf{Z}_2\} = \mathbf{0}$, invertible $\mathbf{Z}_2 + \mathbf{I}_2$, non-unitary scattering).
  - Repaired statements: `Papers.arxiv_2411_04370.scatteringOfImpedance_mem_unitaryGroup_iff` and `Papers.arxiv_2411_04370.scatteringOfImpedance_mem_unitaryGroup_of_isSymm_iff` in [`MultiportModel.lean`](Papers/arxiv_2411_04370/MultiportModel.lean).

### 2. Missing $\mathbf{A}_{RI}\mathbf{Z}_{IT}$ Term and Matrix Dimensions in Result 1, Eq. (13a) (`FINAL_VERSION.tex:293-294`)

- **Source statement**: Section III.B, Result 1, Eq. (13a) (`FINAL_VERSION.tex:293-294`, `arXiv:2411.04370v2`) writes $\mathbf{S}_{TT} = -\frac{1}{2Z_0}\mathbf{Z}_{TR}\mathbf{A}\mathbf{Z}_{RT}$ and $\mathbf{S}_{TI} = -\frac{1}{2Z_0}\mathbf{Z}_{TR}\mathbf{A}\mathbf{Z}_{RI}$.
- **Discrepancy**: Here $\mathbf{Z}_{TR} \in \mathbb{C}^{N_T \times N_R}$, $\mathbf{A} \in \mathbb{C}^{(N_I + N_R) \times (N_I + N_R)}$, $\mathbf{Z}_{RT} \in \mathbb{C}^{N_R \times N_T}$, and $\mathbf{Z}_{RI} \in \mathbb{C}^{N_R \times N_I}$, so $\mathbf{Z}_{TR}\mathbf{A}\mathbf{Z}_{RT}$ and $\mathbf{Z}_{TR}\mathbf{A}\mathbf{Z}_{RI}$ are non-conformable whenever $N_I > 0$. Moreover, restricting $\mathbf{A}$ to its bottom-right block $\mathbf{A}_{RR}$ omits the nonzero indirect term $\mathbf{A}_{RI}\mathbf{Z}_{IT}$ in $\mathbf{S}_{TT}$; the exact block formulas from $(\mathbf{Z} + Z_0\mathbf{I})^{-1}(\mathbf{Z} - Z_0\mathbf{I})$ are
  $$\mathbf{S}_{TT} = -\frac{1}{2Z_0}\mathbf{Z}_{TR}(\mathbf{A}_{RI}\mathbf{Z}_{IT} + \mathbf{A}_{RR}\mathbf{Z}_{RT}), \qquad \mathbf{S}_{TI} = -\frac{1}{2Z_0}\mathbf{Z}_{TR}\mathbf{A}_{RR}\mathbf{Z}_{RI}.$$
- **Formal counterexample & repair**:
  - Counterexample: `Papers.arxiv_2411_04370.erratum_result1_eq13a_missing_ARI_ZIT` in [`Errata.lean`](Papers/arxiv_2411_04370/Errata.lean) exhibits a $1 \times 1$ full-duplex network ($Z_0 = 1$, $Z_{TR} = Z_{IT} = Z_{RI} = 1$, $Z_{RT} = 0$) where $-\frac{1}{2Z_0}\mathbf{Z}_{TR}\mathbf{A}_{RR}\mathbf{Z}_{RT} = 0$, yet the true $(T, T)$ block of $\mathbf{S}$ equals $\mathbf{S}_{TT} = \frac{1}{9} \ne 0$.
  - Repaired statements: `Papers.arxiv_2411_04370.result1STT`, `Papers.arxiv_2411_04370.result1STI`, `Papers.arxiv_2411_04370.scatteringOfImpedance_simplifiedImpedance_blocks`, and `Papers.arxiv_2411_04370.result1_generalChannel` in [`ChannelReduction.lean`](Papers/arxiv_2411_04370/ChannelReduction.lean) (together with downstream `Result 2` and Sections IV–V).

### 3. Omitted Complex Modulus in Section V.B.3 Mismatch Display Eq. (55) (`FINAL_VERSION.tex:799`)

- **Source statement**: Section V.B.3, Eq. (55) (`FINAL_VERSION.tex:799`, `arXiv:2411.04370v2`) displays the intermediate equality
  $$\bar{\bar{P}}_U = \Bigl(1 - \frac{1}{N_I}\Bigl(\sum_{n=1}^{N_I} e^{\jmath\pi(n-1)(\cos\phi_{BI} + \cos\phi_{IT_U})}\Bigr)\Bigr)^2.$$
- **Discrepancy**: Away from the specular locus $\phi_{BI} + \phi_{IT_U} = \pi$, the parenthesized complex sum is generally non-real, so squaring without the complex modulus $|\cdot|$ yields a non-real number rather than the real channel strength $|\bar{\mathbf{h}}_{BI}^\mathsf{T}(\tilde{\mathbf{\Theta}}^\mathsf{R} - \mathbf{I}_{N_I})\bar{\mathbf{h}}_{IT_U}|^2$.
- **Formal counterexample & repair**:
  - Counterexample: `Papers.arxiv_2411_04370.erratum_eq55_missing_abs_display` in [`Errata.lean`](Papers/arxiv_2411_04370/Errata.lean) evaluates $N_I = 2$, $\phi_{BI} = \pi/3$, $\phi_{IT_U} = \pi/2$, where the literal complex square equals $-\jmath / 2$ ($\Im = -1/2 \ne 0$) while the actual normalized channel strength equals $1/2$.
  - Repaired statements: `Papers.arxiv_2411_04370.normalizedStrengthSS_U_optRecipThetaNoSS_eq` and `Papers.arxiv_2411_04370.normalizedStrengthSS_U_optRecipThetaNoSS_eq_zero` in [`LoSAnalysis.lean`](Papers/arxiv_2411_04370/LoSAnalysis.lean).

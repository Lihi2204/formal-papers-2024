# Circulating Currents in Electric Machines: Positive Impact of The End Windings Length on Losses

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing El Hajji, Lehikoinen, and Belahcen (*Circulating Currents in Electric Machines: Positive Impact of The End Windings Length on Losses*, `arXiv:2411.07235v1`, `Doc_CC_EW.tex`), together with compiling Lean 4 counterexamples on genuine model configurations and the amended statements proved in the formalization.

---

### 1. Algebraic Complex Squaring Instead of Squared Modulus in Parseval's Identity and Loss Expansion

#### Source Location
`arXiv:2411.07235v1` (`Doc_CC_EW.tex`), Section 4, Equations (43)–(50) (`\label{P_CC_1}`, lines 544–616).

#### Note
In Equations (40)–(41) (`\label{I_strand}`, lines 519–528), the harmonic strand current phasors $I_{j,k}$ and circulating-current phasors $I_{\delta,j,k}$ are complex quantities in $\mathbb{C}$ (involving $j = \sqrt{-1}$ and the complex impedance $Z_{strd,act,k} = R_{strd,act} + j k \omega L_{strd,act}$). However, Equations (43)–(48) write the strand RMS current and harmonic Joule loss using the algebraic square $I_{j,k}^2$ rather than the squared modulus $\lvert I_{j,k} \rvert^2$:
$$I_{RMS,j} = \sqrt{\sum_{k=1}^{N_h} I_{j,k}^2}, \qquad P_{CC,j} = R_{strd} \sum_{k=1}^{N_h} I_{j,k}^2,$$
expand $(I_{bundle,k}/N_{sh} + \alpha_w^{-1} I_{\delta,j,k})^2$ algebraically in Equation (46), and conclude in Equation (50) that $P_{CC} \ge P_{CC=0}$.

For complex phasors with nonzero imaginary part, $I_{j,k}^2 \in \mathbb{C}$ need not be real or nonnegative, so the literal algebraic sum $R_{strd} \sum_{k=1}^{N_h} \sum_{j=1}^{N_{sh}} I_{j,k}^2$ can have negative real part and violate $P_{CC} \ge P_{CC=0}$.

#### Compiling Lean Counterexample
`Papers.arxiv_2411_07235.erratum_complex_square_counterexample` in [`CaseStudyAndErrata.lean`](Papers/arxiv_2411_07235/CaseStudyAndErrata.lean) constructs a 2-strand, 1-harmonic no-load machine configuration satisfying all standing and local hypotheses of the hybrid system:
- $N_{sh} = 2$, $l_{active} = 1 > 0$, $l_{EW} = 1 \ge 0$, $\alpha_w = 2$, $R_{strd,act} = 1 > 0$, $L_{strd,act} = 0 \ge 0$, $R_{strd} = 2 > 0$, $\omega = 1 > 0$;
- no-load bundle current $I_{bundle,1} = 0$ (hence $P_{CC=0} = 0$) and external flux vector $\mathbf{\phi}_{A,1} = (1, -1)$.

The unique solution of $\mathbf{A}_1 \mathbf{X}_1 = \mathbf{B}_1$ has strand phasors $I_{1,1} = -j/2$ and $I_{2,1} = j/2$, yielding
$$\mathrm{Re}\!\left(R_{strd} \sum_{j=1}^{2} I_{j,1}^2\right) = 2 \cdot \left(-\frac{1}{4} - \frac{1}{4}\right) = -1 < 0 = P_{CC=0},$$
whereas using the squared modulus $\lvert I_{j,1} \rvert^2$ (`Complex.normSq`) gives
$$R_{strd} \sum_{j=1}^{2} \lvert I_{j,1} \rvert^2 = 2 \cdot \left(\frac{1}{4} + \frac{1}{4}\right) = 1 > 0.$$

#### Repaired Formalization
In [`Losses.lean`](Papers/arxiv_2411_07235/Losses.lean), Parseval's identity on $[0, T]$ (`sq_rmsCurrent_eq_sum_normSq_rmsHarmonicPhasor`) and the harmonic Joule loss definitions (`strandLossHarmonic`, `bundleLossHarmonic`) use `Complex.normSq`. Zero-mean cross-term cancellation holds via Hermitian inner-product orthogonality (`sum_normSq_add_eq_of_sum_eq_zero`), yielding the nonnegative decomposition (`bundleLossHarmonic_diag_eq`) and the sharp inequality $P_{CC} \ge P_{CC=0}$ (`uniformSharingLossHarmonic_le_bundleLossHarmonic_diag`).

---

### 2. End-Winding Resistance Scaling $R_{strd} = \alpha_w R_{strd,act}$ in $P_{\delta CC,active}$ and Unnormalized $P_{CC}$

#### Source Location
`arXiv:2411.07235v1` (`Doc_CC_EW.tex`), Section 2 (line 167 and Equation 10 on lines 190–192) and Section 4 (Main Property `\label{property}` on lines 400–408, and Equations 48–49, on lines 595–610).

#### Note
Section 2 defines $P_{\delta CC,active}$ as the additional circulating-current losses when only the active part of the machine is considered and end windings are neglected ($l_{EW} = 0$, so $\alpha_w = 1$ and $R_{strd} = R_{strd,act}$), and Equation (10) states $Z_{strd,act,k} = \alpha_w^{-1} Z_{strd,k}$, so $R_{strd} = \alpha_w R_{strd,act}$ scales linearly with $\alpha_w$.

In Equation (48) (line 598), the underbraced factor
$$R_{strd} \sum_{k=1}^{N_h} \sum_{j=1}^{N_{sh}} \lvert I_{\delta,j,k} \rvert^2$$
is identified with $P_{\delta CC,active}$ (which has $R_{strd,act}$ in place of $R_{strd}$), leading to Equation (49):
$$P_{CC} = P_{CC=0} + \frac{1}{\alpha_w^2} P_{\delta CC,active},$$
and the statement in Main Property (`\label{property}`, lines 400–408) that unnormalized $P_{CC}$ decreases at rate $1/\alpha_w^2$ with lower limit $P_{CC=0}$.

Because $R_{strd} = \alpha_w R_{strd,act}$, the underbraced factor actually equals $\alpha_w P_{\delta CC,active}$. Consequently, under physical length scaling $R_{strd}(\alpha_w) = \alpha_w R_{strd,act}$:
1. The additional circulating-current loss is $P_{\delta CC}(\alpha_w) = \alpha_w^{-1} P_{\delta CC,active}$ (scaling as $\alpha_w^{-1}$ rather than $\alpha_w^{-2}$).
2. The unnormalized total loss $P_{CC}(\alpha_w) = \alpha_w P_{CC=0,active} + \alpha_w^{-1} P_{\delta CC,active}$ grows linearly for large $\alpha_w$ (specifically, whenever $\alpha_w > \sqrt{P_{\delta CC,active} / P_{CC=0,active}}$), rather than decreasing monotonically toward $P_{CC=0}$ (consistent with the qualitative remark in Section 1, line 104, that longer end windings increase DC Joule losses).
3. By contrast, dividing by $P_{CC=0}(\alpha_w) = \alpha_w P_{CC=0,active}$ cancels the common $\alpha_w$ factor and yields the normalized loss ratio plotted in Section 5 (Figures `\ref{CCLoss_alpha}` and `\ref{CCLoss_invalpha}`):
   $$\frac{P_{CC}}{P_{CC=0}} = 1 + \frac{1}{\alpha_w^2} \frac{P_{\delta CC,active}}{P_{CC=0,active}},$$
   which decreases strictly toward $1$ at rate $1/\alpha_w^2$. Alternatively, if strand resistance $R_{strd}$ is held fixed while $\alpha_w$ varies, unnormalized $P_{CC}$ decreases strictly toward $P_{CC=0}$ at rate $1/\alpha_w^2$.

#### Compiling Lean Counterexample
`Papers.arxiv_2411_07235.erratum_resistance_scaling_counterexample` in [`CaseStudyAndErrata.lean`](Papers/arxiv_2411_07235/CaseStudyAndErrata.lean) constructs a 2-strand, 1-harmonic on-load configuration ($N_{sh} = 2$, $l_{active} = 1$, $R_{strd,act} = 1$, $L_{strd,act} = 0$, $\omega = 1$, $I_{bundle,1} = 2$, $\mathbf{\phi}_{A,1} = (2, -2)$) with length-scaled strand resistance $R_{strd}(l_{EW}) = \alpha_w(l_{EW}) R_{strd,act}$:
- At $l_{EW} = 1$ ($\alpha_w = 2$), $R_{strd}(1) \sum_{j=1}^2 \lvert I_{\delta,j,1} \rvert^2 = 16 \neq 8 = P_{\delta CC,active}$ and $P_{CC}(1) - P_{CC=0}(1) = 4 \neq \frac{1}{2^2} \cdot 8$.
- Comparing $l_{EW} = 1$ ($\alpha_w = 2$) and $l_{EW} = 3$ ($\alpha_w = 4$), the unnormalized total loss increases ($P_{CC}(1) = 8 < 10 = P_{CC}(3)$).
- Meanwhile, the normalized loss ratio $P_{CC}(l_{EW}) / P_{CC=0}(l_{EW}) = 1 + 4 \alpha_w(l_{EW})^{-2}$ strictly decreases across $l_{EW} = 0, 1, 3$ ($5 > 2 > 5/4 > 1$).

#### Repaired Formalization
In [`Losses.lean`](Papers/arxiv_2411_07235/Losses.lean), both exact regimes are formalized:
- Under physical resistance scaling $R_{strd} = \alpha_w R_{strd,act}$: `bundleLossHarmonic_lengthScaled_eq` gives $P_{CC} = P_{CC=0} + \alpha_w^{-1} P_{\delta CC,active}$, `normalizedBundleLoss_diag_eq` gives $P_{CC} / P_{CC=0} = 1 + \alpha_w^{-2} (P_{\delta CC,active} / P_{CC=0,active})$, and `endWinding_positive_impact_normalized` / `endWinding_positive_impact_by_length` establish strict $\alpha_w^{-2}$ decrease toward $1$.
- Under fixed strand resistance $R_{strd}$: `bundleLossHarmonic_diag_eq` and `endWinding_positive_impact_fixed_resistance` establish $P_{CC} = P_{CC=0} + \alpha_w^{-2} P_{\delta CC,active}$ and strict $\alpha_w^{-2}$ decrease toward $P_{CC=0}$.

---

### 3. Routine Notation Clarifications

In addition to the two mathematical discrepancies above, the source text contains minor typographical domain annotations in Sections 2 and 4 that are resolved cleanly by the types in [`Defs.lean`](Papers/arxiv_2411_07235/Defs.lean) and [`DiagonalSystem.lean`](Papers/arxiv_2411_07235/DiagonalSystem.lean):

1. **External flux vector dimensions (Section 2, Eqs. 15 and 18, and line 278)**: $\mathbf{\phi}_{A-i}$, $\mathbf{\phi}_A$, and $\mathbf{\phi}_{A,k}$ are annotated as $\mathbb{R}^{Nsh \times Nsh}$ even though $\mathbf{M}_{A-i}^T \in \mathbb{R}^{Nsh \times N_c}$ multiplies the $N_c \times 1$ column vector $\mathbf{\phi}_i$. In [`Defs.lean`](Papers/arxiv_2411_07235/Defs.lean), `slotPhaseFlux` and `phaseExternalFlux` are typed as length-`Nsh` vectors (`Fin Nsh → ℂ`).
2. **Real vs. complex scalar field annotations (Section 2, Eqs. 19–25, lines 279–330; Section 4, Eq. 33, line 462)**: $\mathbf{Z}_{A,k}$, $\mathbf{A}_k$, $\mathbf{X}_k$, $\mathbf{B}_k$, $\mathbf{A}$, $\mathbf{X}$, $\mathbf{B}$, and $\mathbf{P}_k$ are annotated over $\mathbb{R}$ despite containing $j = \sqrt{-1}$ and complex strand impedances $Z_{strd,act,k}$. In [`Defs.lean`](Papers/arxiv_2411_07235/Defs.lean) and [`DiagonalSystem.lean`](Papers/arxiv_2411_07235/DiagonalSystem.lean), these matrices and vectors take entries in `ℂ`.

## Source & Attribution

- **Title**: *Circulating Currents in Electric Machines: Positive Impact of The End Windings Length on Losses*
- **Author(s)**: Taha El Hajji, Antti Lehikoinen, Anouar Belahcen
- **Copyright**: Copyright © 2024 Taha El Hajji, Antti Lehikoinen, Anouar Belahcen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07235 (`arXiv:2411.07235v1`); arXiv `eess.SY` (submitted 2024-11-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2411.07235v1` (`Doc_CC_EW.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no extra axioms.

The formalization covers the complete analytical theory of circulating currents in parallel-connected stator strands and their mitigation via end-winding overhang length:

1. **Time-domain RMS currents, coil geometry, and hybrid circuit–FEM model (Sections 2–3)**: periodic RMS currents on $[0, T]$, Kirchhoff current sharing, circulating-current occurrence predicates (Definitions 1 and 2), coil turn length $l_{coil} = 2(l_{active} + l_{EW})$, end-winding ratio $\alpha_w = l_{coil} / (2 l_{active}) = 1 + l_{EW} / l_{active}$, stator winding counts ($N_{sh}$, $SPP$), strand impedance scaling $Z_{strd,k} = \alpha_w Z_{strd,act,k}$, two-dimensional conductor placement in $\mathbb{R}^2$, slot/phase resistance and inductance matrices $\mathbf{R}_A, \mathbf{L}_A$, and the multi-harmonic block-bordered linear system $\mathbf{A} \cdot \mathbf{X} = \mathbf{B}$.
2. **Diagonal phase-impedance specialization and closed-form strand currents (Section 4, Eqs. 29–42)**: explicit inversion of the $(N_{sh}+1) \times (N_{sh}+1)$ bordered harmonic matrix $\mathbf{A}_k$ and the multi-harmonic block-diagonal system $\mathbf{A}$, closed-form decomposition $I_{j,k} = I_{bundle,k}/N_{sh} + \alpha_w^{-1} I_{\delta,j,k}$ into uniform bundle sharing plus a zero-mean circulating component, and uniform-sharing convergence $I_{j,k} \to I_{bundle,k}/N_{sh}$ as $\alpha_w \to \infty$.
3. **General non-diagonal bordered inverse and perturbation continuity (Section 2 & Section 4 Summary)**: invertibility and Schur-complement inverse formula for general non-diagonal complex phase impedance matrices $\mathbf{Z}_{A,k}$, continuity of matrix inversion on invertible matrices, and convergence of harmonic/multi-harmonic strand currents and terminal potential differences as off-diagonal phase impedances tend to zero.
4. **Parseval identity, loss decomposition, and inverse-square end-winding scaling (Section 4, Eqs. 43–50 & Main Property)**: $[0, T]$ Parseval RMS identity for periodic waveforms, harmonic strand and bundle Joule losses $P_{CC}$, zero-mean cross-term cancellation, the fundamental lower bound $P_{CC} \ge P_{CC=0}$, strict $\alpha_w^{-2}$ (and $(1 + l_{EW}/l_{active})^{-2}$) reduction of circulating-current losses in both the normalized ratio $P_{CC}/P_{CC=0}$ (under physical resistance scaling $R_{strd} = \alpha_w R_{strd,act}$) and the fixed-$R_{strd}$ regime, and continuity of bundle losses under small off-diagonal impedance perturbations.
5. **Surface Permanent Magnet Synchronous Machine (S-PMSM) benchmark instantiation (Section 5)**: exact combinatorial and geometric parameterization of the 36-slot, 6-pole, 3-phase, 30-strand S-PMSM ($SPP = 2$, 3 turns per slot, 90 conductors per slot), joint intended-domain inhabitation of all standing model hypotheses, analytical verification of the end-winding ratio sweep $\alpha_w \in \{2, 2.5, 3\}$, and compiling counterexamples for the Section 4 source discrepancies.

**Scope boundary**: Section 5 also presents numerical co-simulation plots generated by the external 2D finite-element field solver `EMDTool`; those external numerical FEM simulations lie outside the scope of this analytical Lean formalization.

## Module Structure and Section Mapping

All modules export declarations inside `namespace Papers.arxiv_2411_07235` and are re-exported by the top-level module [`Papers/arxiv_2411_07235.lean`](Papers/arxiv_2411_07235/):

| Module | Source Sections & Labels | Key Formalized Contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2411_07235/Defs.lean) | Sections 2–3 | `rmsCurrent`, `bundleRmsCurrent`, `strandRmsCurrent`, `circulatingComponent`, `IsKirchhoffCurrentSharing`, `bundleRmsCurrent_sq_div_le_sum_strandRmsCurrent_sq`, `HasCirculatingCurrents`, `NoCirculatingCurrents`, `coilTurnLength`, `endWindingRatio`, `strandImpedance`, `activeStrandImpedance`, `IsWindingMatrix`, `slotResistanceMatrix`, `slotInductanceMatrix`, `phaseResistanceMatrix`, `phaseInductanceMatrix`, `phaseImpedanceMatrix`, `harmonicSystemMatrix`, `hybridSystemMatrix` |
| [`DiagonalSystem.lean`](Papers/arxiv_2411_07235/DiagonalSystem.lean) | Section 4, Eqs. (29)–(42) | `diagImpedanceMatrix`, `centeringProjectionMatrix`, `diagHarmonicSystemInv`, `inv_diagHarmonicSystemMatrix`, `inv_blockDiagonal_of_isUnit_det`, `inv_hybridSystemMatrix_diag`, `circulatingCurrentPhasor`, `strandCurrentPhasor`, `potentialDiffPhasor`, `harmonicSystem_diag_strand_mulVec_eq_iff`, `sum_circulatingCurrentPhasor_eq_zero`, `tendsto_strandCurrentPhasor_atTop` |
| [`Perturbation.lean`](Papers/arxiv_2411_07235/Perturbation.lean) | Section 2 & Section 4 Summary | `totalAdmittance`, `det_harmonicSystemMatrix`, `generalHarmonicSystemInv`, `inv_harmonicSystemMatrix_eq_generalHarmonicSystemInv`, `continuousAt_matrix_inv`, `continuousAt_harmonicSystemMatrix_inv`, `tendsto_multiHarmonic_solution_of_tendsto_impedance`, `tendsto_hybridSystem_solution_of_tendsto_impedance`, `tendsto_multiHarmonic_solution_of_tendsto_diagonal` |
| [`Losses.lean`](Papers/arxiv_2411_07235/Losses.lean) | Section 4, Main Property & Eqs. (43)–(50) | `rmsHarmonicPhasor`, `sq_rmsCurrent_eq_sum_normSq_rmsHarmonicPhasor`, `multiHarmonicWaveform`, `strandLossHarmonic`, `bundleLossHarmonic`, `uniformSharingLossHarmonic`, `activeAdditionalLossHarmonic`, `sum_normSq_add_eq_of_sum_eq_zero`, `bundleLossHarmonic_diag_eq`, `bundleLossHarmonic_lengthScaled_eq`, `normalizedBundleLoss_diag_eq`, `uniformSharingLossHarmonic_le_bundleLossHarmonic_diag`, `endWinding_positive_impact_fixed_resistance`, `endWinding_positive_impact_normalized`, `endWinding_positive_impact_by_length`, `tendsto_bundleLossHarmonic_of_tendsto_diagonal` |
| [`CaseStudyAndErrata.lean`](Papers/arxiv_2411_07235/CaseStudyAndErrata.lean) | Section 5 (Figs. `\ref{EM}`, `\ref{SL}`, `\ref{CCLoss_alpha}`, `\ref{CCLoss_invalpha}`, `\ref{fig:test}`) & Section 4 discrepancies | `spmsSlots`, `spmsPoles`, `spmsStrands`, `spms_spp_eq_two`, `spms_strandsInHand_eq_thirty`, `spmsSlotPositions`, `spmsWindingMatrix`, `spms_phaseResistanceMatrix_posDef`, `spms_joint_intended_domain_inhabitation`, `spms_endWindingRatio_cases`, `spms_normalized_loss_collinear`, `spms_circulating_deviation_ratios`, `erratum_complex_square_counterexample`, `erratum_resistance_scaling_counterexample` |

## Formalization Notes and Notation Notes

Two mathematical statement discrepancies in Section 4 (Eqs. 43–50) of `arXiv:2411.07235v1`—using algebraic squares $I_{j,k}^2$ of complex phasors instead of $\lvert I_{j,k} \rvert^2$, and identifying $R_{strd} \sum_{k,j} \lvert I_{\delta,j,k} \rvert^2$ with $P_{\delta CC,active}$ under linear length scaling $R_{strd} = \alpha_w R_{strd,act}$—are documented in `## Formalization Notes` alongside compiling Lean counterexamples and amended statements. Routine scalar-field and vector-dimension notation clarifications in Sections 2 and 4 are also recorded there.

## Building

From the repository root, build the formalization and all submodules with:

```bash
lake build
```

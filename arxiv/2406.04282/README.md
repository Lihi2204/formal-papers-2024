# A Statistical Characterization of Wireless Channels Conditioned on Side Information

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Benedikt Böck, Michael Baur, Nurettin Turan, Dominik Semmler, and Wolfgang Utschick
- **Title**: *"A Statistical Characterization of Wireless Channels Conditioned on Side Information"*
- **Source**: [`arXiv:2406.04282v1`](https://arxiv.org/abs/2406.04282) (June 2024)
- **Root Module**: [`Papers/arxiv_2406_04282.lean`](Papers/arxiv_2406_04282/)
- **Namespace**: `Papers.arxiv_2406_04282`
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` declarations and zero custom axioms or megatheorems.

---

## Overview & Scope

This directory provides a complete, self-contained Lean 4 formalization of `arXiv:2406.04282v1`
under standard Lean axioms. The paper investigates the conditional first- and second-order
statistics of multi-path wireless channel tensors
$\bm{H} \in \mathbb{C}^{M_{\mathrm{SC}} \times M_{\mathrm{SN}} \times M_{\mathrm{R}} \times M_{\mathrm{T}}}$
across four signal domains (frequency subcarriers, time snapshots, receive uniform linear array
antennas, and transmit uniform linear array antennas) when conditioned on arbitrary side information
$\bm{z}$:

1. **Section II.A (, `letter_arxiv.tex:146–187`) — Multi-Path Four-Domain Channel Model**:
   - The $L$-path channel superposition
     $$\bm{H} = \sum_{\ell=1}^L \sqrt{p_\ell}\,\mathrm{e}^{-j\beta_\ell}\,
     \bm{a}_f(\tau_\ell) \otimes \bm{a}_t(\nu_\ell) \otimes
     \bm{a}_{\mathrm{R}}(\theta_\ell^{(\mathrm{R})}) \otimes
     \bm{a}_{\mathrm{T}}(\theta_\ell^{(\mathrm{T})})$$
     (`channelVec`, equation (1), ).
   - Assumption 1 (, equation (2) : `HasUniformPhases`) and
     Assumption 2 (, equations (3)–(4)
     –: `HasIndependentPhases`).
   - The four equidistant steering vectors $\bm{a}_f(\tau_\ell)$ (`freqSteeringVec`, equation (5)
     ), $\bm{a}_t(\nu_\ell)$ (`timeSteeringVec`, equation (6) ),
     $\bm{a}_{\mathrm{R}}(\theta_\ell^{(\mathrm{R})})$ (`rxSteeringVec`, equation (7)
     ), and $\bm{a}_{\mathrm{T}}(\theta_\ell^{(\mathrm{T})})$ (`txSteeringVec`,
     equation (8) ), together with their four-domain Kronecker product
     (`fourDomainVec`, `fourDomainKronecker`, `pathSteeringVec`).
2. **Section II.B (, `letter_arxiv.tex:188–197`) & Figure 1 — Bayesian Networks & $d$-Separation**:
   Pearl's $d$-separation criterion on directed acyclic graphs (`Digraph`, `Digraph.IsAcyclic`,
   `Digraph.IsDSeparated`, `Digraph.DSeparated`, and `ProbabilityTheory.IsDirectedGlobalMarkov` /
   `ProbabilityTheory.blockCondIndep` from `PaperLib.Statistics.Causal.DSeparation` and
   `PaperLib.Probability.GraphicalModel.BayesianNetwork`), applied to:
   - the 4-node exemplary Bayesian network $\{A, B, C, D\}$ of Figure 1 a) (`exemplaryBN`) with
     edges $A \to C$, $B \to C$, and $C \to D$, proving both the v-structure equivalence on
     $(A, C, B)$ (`isDSeparated_exemplaryBN_A_B_iff`) and the chain equivalence on $(A, C, D)$
     (`isDSeparated_exemplaryBN_A_D_iff`);
   - the 4-node sensing and channel modeling setup $\{\bm{\Xi}, \bm{\beta}, \bm{H}, \bm{z}\}$ of
     Figure 1 b) (`sensingModelingBN`) with edges $\bm{z} \to \bm{\Xi}$, $\bm{z} \to \bm{H}$,
     $\bm{\Xi} \to \bm{H}$, and $\bm{\beta} \to \bm{H}$, bridging graphical $d$-separation
     (`dSeparated_sensingModelingBN_beta_Xi_z_empty`) and the directed global Markov property
     (`indepFun_of_blockCondIndep_empty`, `sensing_modeling_of_isDirectedGlobalMarkov`) to
     Theorem 1 (`sensing_modeling_preserves_zero_mean_and_toeplitz`);
   - the 4-node direct inference setup of Figure 1 c) (`directInferenceBN`) with edges
     $\bm{\Xi} \to \bm{H}$, $\bm{\beta} \to \bm{H}$, and $\bm{H} \to \bm{z}$.
3. **Section III (, `letter_arxiv.tex:199–229`) & Appendix A (, `letter_arxiv.tex:288–293`) — Theorem 1 & Setup Characterizations**:
   - Single-domain Toeplitz matrices using canonical `Matrix.IsToeplitz` and `Matrix.toeplitz` from
     `PaperLib.Analysis.Toeplitz.Basic` (bridged to `TauCeti.toeplitzMatrix` via
     `toeplitzMatrix_eq_toeplitz` and `isToeplitz_toeplitzMatrix`), Toeplitz covariance matrices
     (`IsToeplitzCovMatrix`, `toeplitzCovSet`), four-domain block-Toeplitz matrices
     (`IsFourDomainToeplitz`), their Kronecker-product linear-span characterization
     (`isFourDomainToeplitz_iff_mem_span_fourDomainKronecker`), the four-domain Toeplitz covariance
     cone $\bar{\mathcal{C}}_{\mathcal{T}}$ (`IsFourDomainToeplitzCov`,
     `fourDomainToeplitzCovSet`), and 1D domain slices (`freqSlice`, `timeSlice`, `rxSlice`,
     `txSlice`).
   - Marginal conditional phase uniformity (`HasMarginalCondUniformPhases`, equation (9)
     ) and joint conditional phase uniformity
     (`HasJointCondUniformPhases`).
   - **Theorem 1** (`beta_main`, `beta_main_eventCov`, , equation (10)
     ) and its proof in Appendix A (, equations
     (11)–(12) –) via the tower law
     (`condExp_channelVec_eq_tower`), trigonometric phase integral cancellation
     (`integral_exp_neg_I_mul_uniformTwoPiMeasure`,
     `integral_exp_phase_pair_uniformPhaseVecMeasure`), conditional-expectation disintegration
     (`condExp_mul_of_hasCondDistrib_const`), and conditional-expectation / Bochner preservation of
     positive semidefiniteness (`posSemidef_condExp_matrix_ae`, `posSemidef_matrix_integral`).
   - Formal single-probability-space counterexample
     ([`PhaseCounterexample.lean`](Papers/arxiv_2406_04282/PhaseCounterexample.lean),
     `errata_marginal_uniform_not_fourDomainToeplitz`, documented in `## Formalization Notes`)
     demonstrating that under one joint probability measure (`errataJointMeasure`), prior
     Assumptions 1–2 and marginal conditional phase uniformity suffice for
     $\mathbb{E}[\bm{H} \mid \bm{z}] = \bm{0}$ (`condChannelMean_ae_eq_zero`,
     `eventChannelMean_eq_zero`) whereas off-diagonal cross-path cancellation in
     $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}]$ requires joint conditional phase uniformity
     (`HasJointCondUniformPhases`).
4. **Section IV (`\section{Applications}`, `letter_arxiv.tex:230–283`) — Applications to Channel Modeling, Clustering & Estimation**:
   - **Section IV.A (, `letter_arxiv.tex:244–246`)**:
     Using the canonical Frobenius norm `‖·‖` and inner product `⟪·, ·⟫_ℂ` from
     `TauCeti.Analysis.Matrix.Frobenius` (`Matrix.frobeniusInnerProductSpace`), diagonal-averaging
     Toeplitz projection $\bm{C}^{(\mathrm{P})}$ (`toeplitzProjection`), fixed-point equivalence
     (`toeplitzProjection_eq_self_iff`), complex Frobenius orthogonal-projection optimality and
     uniqueness (`frobenius_inner_sub_toeplitzProjection_eq_zero`,
     `frobenius_norm_sub_toeplitzProjection_le`, `frobenius_norm_sub_toeplitzProjection_eq_iff`),
     sample mean MSE (`sampleMeanMSE`), sample Toeplitz projection nMSE (`sampleToeplitzNMSE`),
     guarded zero-error validation of generative models satisfying Theorem 1
     (`vae_validation_zero_mse_and_nmse`, guarded by `[Nonempty ι]`, `P (z ⁻¹' A s) ≠ 0`, and
     `rxSlice ... ≠ 0`), and its joint non-vacuity witness (`vae_validation_nonvacuity`). (The
     empirical QuaDRiGa simulation plots in Figures 2–4 are numerical experiments rather than
     mathematical theorems.)
   - **Section IV.B (`letter_arxiv.tex:248–261`)**: Conditioned probability-measure verification
     ($P(\bm{z}^{-1}(A_k)) \neq 0 \Rightarrow \mathrm{IsProbabilityMeasure}\ P[|\bm{z}^{-1}(A_k)]$),
     zero cluster mean, four-domain Toeplitz cluster covariance, and 1D Toeplitz domain-slice
     covariances for measurable side-information clusterings (`cluster_mean_zero_and_cov_toeplitz`).
   - **Section IV.C (`letter_arxiv.tex:280–283`)**: Scalar and full four-domain `PiLp 2`
     vector-valued MMSE optimality of the zero estimator under sensing-only side information
     (`mmse_sensing_zero_estimator_optimal`, `mmse_sensing_zero_estimator_optimal_vec`), scalar and
     vector conditional MMSE reduction from joint pilot and sensing side information
     (`mmse_joint_pilot_sensing_le`, `mmse_joint_pilot_sensing_le_vec`), non-zero conditional mean
     under noiseless direct-inference pilot observations (`direct_inference_noiseless_pilot_condMean_eq`),
     and a concrete noisy-pilot direct-inference witness proving strict MMSE reduction with
     non-vanishing conditional mean (`direct_inference_noisy_pilot_strict_mmse_reduction`).
   - **Joint Intended-Domain Non-Vacuity**: `intended_domain_nonvacuity_beta_main` instantiates a
     concrete 2-path four-domain ($2 \times 2 \times 2 \times 2$) wireless channel satisfying all
     hypotheses of Theorem 1 with a strictly non-zero four-domain Toeplitz covariance matrix, and
     `vae_validation_nonvacuity` instantiates all guarded hypotheses of
     `vae_validation_zero_mse_and_nmse`.

---

## Section-to-Module Mapping

| Paper Section / Figure | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section II.A, Eqs. (5)–(8) & Section III 1D Toeplitz matrices | [`ToeplitzSteering.lean`](Papers/arxiv_2406_04282/ToeplitzSteering.lean) | `toeplitzMatrix_eq_toeplitz`, `isToeplitz_toeplitzMatrix`, `isToeplitz_diag_eq`, `IsToeplitzCovMatrix`, `toeplitzCovSet`, `vecOuter`, `ulaSteeringVec`, `freqSteeringVec`, `timeSteeringVec`, `rxSteeringVec`, `txSteeringVec` |
| Section II.A, Eq. (1) & Section III four-domain Toeplitz cone $\bar{\mathcal{C}}_{\mathcal{T}}$ | [`ChannelModel.lean`](Papers/arxiv_2406_04282/ChannelModel.lean) | `ChannelIndex`, `fourDomainVec`, `fourDomainKronecker`, `IsFourDomainToeplitz`, `isFourDomainToeplitz_iff_mem_span_fourDomainKronecker`, `IsFourDomainToeplitzCov`, `fourDomainToeplitzCovSet`, `freqSlice`, `timeSlice`, `rxSlice`, `txSlice`, `PathParams`, `ChannelParams`, `channelVec`, `vecOuter_channelVec_self`, `diagonalChannelCov` |
| Section II.A, Assumptions 1–2, Eqs. (2)–(4) & Section III, Eq. (9) | [`PhaseStatistics.lean`](Papers/arxiv_2406_04282/PhaseStatistics.lean) | `uniformTwoPiMeasure`, `uniformPhaseVecMeasure`, `integral_exp_neg_I_mul_uniformTwoPiMeasure`, `integral_exp_phase_pair_uniformPhaseVecMeasure`, `HasUniformPhases`, `HasIndependentPhases`, `HasMarginalCondUniformPhases`, `HasJointCondUniformPhases`, `hasJointCondUniformPhases_of_indepFun`, `condExp_mul_of_hasCondDistrib_const` |
| Section III, Theorem 1, Eq. (10) & Appendix A, Eqs. (11)–(12) | [`MainTheorem.lean`](Papers/arxiv_2406_04282/MainTheorem.lean) | `condChannelMean`, `condChannelCov`, `eventChannelMean`, `eventChannelCov`, `condExp_channelVec_eq_tower`, `condChannelMean_ae_eq_zero`, `eventChannelMean_eq_zero`, `condChannelCov_ae_eq_condExp_diagonalChannelCov`, `posSemidef_condExp_matrix_ae`, `isFourDomainToeplitz_condChannelCov_ae`, `mem_fourDomainToeplitzCovSet_condChannelCov_ae`, `posSemidef_matrix_integral`, `mem_fourDomainToeplitzCovSet_eventChannelCov`, `beta_main`, `beta_main_eventCov` |
| Section III & `## Formalization Notes` item 1 counterexample | [`PhaseCounterexample.lean`](Papers/arxiv_2406_04282/PhaseCounterexample.lean) | `errataParams`, `unitIntervalMeasure`, `errataJointMeasure`, `errataJointPhaseVec`, `errataJointXi`, `errataJointZ`, `hasLaw_errataJointPhaseVec`, `hasUniformPhases_errataJoint`, `hasIndependentPhases_errataJoint`, `hasMarginalCondUniformPhases_errataJoint`, `condChannelMean_errataJoint_eq_zero`, `vecOuter_channelVec_errataJoint_diag`, `condChannelCov_errataJoint_ae_not_fourDomainToeplitz`, `eventChannelCov_errataJoint_not_fourDomainToeplitz`, `not_hasJointCondUniformPhases_errataJoint`, `errata_marginal_uniform_not_fourDomainToeplitz` |
| Section II.B, Section III.A, Section III.B, & Figure 1 a, b, c | [`BayesianNetworks.lean`](Papers/arxiv_2406_04282/BayesianNetworks.lean) | `ExemplaryNode`, `exemplaryBN`, `isAcyclic_exemplaryBN`, `isDSeparated_exemplaryBN_A_B_empty`, `not_isDSeparated_exemplaryBN_A_B_C`, `not_isDSeparated_exemplaryBN_A_B_D`, `isDSeparated_exemplaryBN_A_B_iff`, `not_isDSeparated_exemplaryBN_A_D_empty`, `isDSeparated_exemplaryBN_A_D_C`, `isDSeparated_exemplaryBN_A_D_iff`, `ChannelNode`, `sensingModelingBN`, `isDSeparated_sensingModelingBN_beta_Xi_z_empty`, `dSeparated_sensingModelingBN_beta_Xi_z_empty`, `indepFun_of_blockCondIndep_empty`, `sensing_modeling_of_isDirectedGlobalMarkov`, `sensing_modeling_preserves_zero_mean_and_toeplitz`, `directInferenceBN`, `not_isDSeparated_directInferenceBN_beta_z_empty`, `not_isDSeparated_directInferenceBN_beta_Xi_given_z` |
| Section IV.A, Section IV.B, Section IV.C & Intended-Domain Non-Vacuity | [`Applications.lean`](Papers/arxiv_2406_04282/Applications.lean) | `toeplitzProjection`, `toeplitzProjection_eq_self_iff`, `frobenius_inner_sub_toeplitzProjection_eq_zero`, `frobenius_norm_sub_toeplitzProjection_le`, `frobenius_norm_sub_toeplitzProjection_eq_iff`, `sampleMeanMSE`, `sampleToeplitzNMSE`, `vae_validation_zero_mse_and_nmse`, `vae_validation_nonvacuity`, `cluster_mean_zero_and_cov_toeplitz`, `mmse_sensing_zero_estimator_optimal`, `mmse_sensing_zero_estimator_optimal_vec`, `mmse_joint_pilot_sensing_le`, `mmse_joint_pilot_sensing_le_vec`, `direct_inference_noiseless_pilot_condMean_eq`, `direct_inference_noisy_pilot_strict_mmse_reduction`, `intended_domain_nonvacuity_beta_main` |

---

## Statement-by-Statement Fidelity Table

| Paper Reference (`arXiv:2406.04282v1`) | Informal Statement / Object | Lean 4 Declaration (`Papers.arxiv_2406_04282`) | Module | Carrier & Hypothesis Match | Proof Fidelity | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section II.A, Eq. (1) (, `letter_arxiv.tex:150–153`) | Multi-path four-domain wireless channel $\bm{H} = \sum_{\ell=1}^L \sqrt{p_\ell}\,\mathrm{e}^{-j\beta_\ell}\,\bm{a}_f(\tau_\ell) \otimes \bm{a}_t(\nu_\ell) \otimes \bm{a}_{\mathrm{R}}(\theta_\ell^{(\mathrm{R})}) \otimes \bm{a}_{\mathrm{T}}(\theta_\ell^{(\mathrm{T})})$ | `channelVec`, `pathSteeringVec`, `vecOuter_channelVec_self` | `ChannelModel.lean` | Exact on `ChannelIndex M_SC M_SN M_R M_T → ℂ` | Complete proof of double-sum outer-product expansion | — |
| Section II.A, Assumption 1 (, Eq. (2) , `letter_arxiv.tex:156–163`) | Prior uniform phase distribution $\beta_\ell \sim \mathcal{U}(0, 2\pi)$ for all $\ell$ | `HasUniformPhases`, `uniformTwoPiMeasure`, `integral_exp_neg_I_mul_uniformTwoPiMeasure` | `PhaseStatistics.lean` | Exact on `MeasureTheory.pdf.IsUniform` | Complete proof | — |
| Section II.A, Assumption 2 (, Eqs. (3)–(4) –, `letter_arxiv.tex:165–173`) | Statistical independence of phases $\beta_\ell$ from all channel parameters $\kappa_{\ell'}$ and across paths $\ell \neq \ell'$ | `HasIndependentPhases`, `HasIndependentPhases.indepFun_p`, `HasIndependentPhases.indepFun_τ`, `HasIndependentPhases.indepFun_ν`, `HasIndependentPhases.indepFun_θ_R`, `HasIndependentPhases.indepFun_θ_T`, `HasIndependentPhases.indepFun_phase_ne` | `PhaseStatistics.lean` | Exact on `ProbabilityTheory.IndepFun` and `iIndepFun` | Complete proof | — |
| Section II.A, Eqs. (5)–(8) (–, `letter_arxiv.tex:176–185`) | Frequency, time, RX, and TX steering vectors $\bm{a}_f(\tau_\ell)$, $\bm{a}_t(\nu_\ell)$, $\bm{a}_{\mathrm{R}}(\theta_\ell^{(\mathrm{R})})$, $\bm{a}_{\mathrm{T}}(\theta_\ell^{(\mathrm{T})})$ and Toeplitz outer products $\bm{a}_{(\cdot)}\bm{a}_{(\cdot)}^{\mathrm{H}} \in \mathcal{C}_{\mathcal{T}}$ | `freqSteeringVec`, `timeSteeringVec`, `rxSteeringVec`, `txSteeringVec`, `isToeplitzCovMatrix_vecOuter_freqSteeringVec_self`, `isToeplitzCovMatrix_vecOuter_timeSteeringVec_self`, `isToeplitzCovMatrix_vecOuter_rxSteeringVec_self`, `isToeplitzCovMatrix_vecOuter_txSteeringVec_self` | `ToeplitzSteering.lean` | Exact on `Fin M → ℂ`, `Matrix.IsToeplitz`, `Matrix.toeplitz`, and `TauCeti.toeplitzMatrix` | Complete proof from complex exponential laws and `posSemidef_vecOuter_self` | — |
| Section II.B (, `letter_arxiv.tex:188–197`) & Fig. 1 a) | Exemplary 4-node Bayesian network $A \to C, B \to C, C \to D$: v-structure $(A, C, B)$ ($d$-separated iff neither $C$ nor descendant $D$ is observed) and chain $(A, C, D)$ ($d$-separated iff $C$ is observed) | `exemplaryBN`, `isAcyclic_exemplaryBN`, `descendantSet_C_exemplaryBN`, `isDSeparated_exemplaryBN_A_B_empty`, `not_isDSeparated_exemplaryBN_A_B_C`, `not_isDSeparated_exemplaryBN_A_B_D`, `isDSeparated_exemplaryBN_A_B_iff`, `not_isDSeparated_exemplaryBN_A_D_empty`, `isDSeparated_exemplaryBN_A_D_C`, `isDSeparated_exemplaryBN_A_D_iff` | `BayesianNetworks.lean` | Exact on `Digraph ExemplaryNode` and `Digraph.IsDSeparated` | Complete proof | — |
| Section III (, `letter_arxiv.tex:212–214`) | Four-domain Toeplitz covariance set $\bar{\mathcal{C}}_{\mathcal{T}} = \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SC}})} \otimes \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{SN}})} \otimes \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{R}})} \otimes \mathcal{C}_{\mathcal{T}}^{(M_{\mathrm{T}})}$ and 1D domain slices | `IsFourDomainToeplitz`, `isFourDomainToeplitz_iff_mem_span_fourDomainKronecker`, `IsFourDomainToeplitzCov`, `fourDomainToeplitzCovSet`, `isToeplitzCovMatrix_freqSlice`, `isToeplitzCovMatrix_timeSlice`, `isToeplitzCovMatrix_rxSlice`, `isToeplitzCovMatrix_txSlice` | `ChannelModel.lean` | Exact on `Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ` | Complete proof of lag characterization, Kronecker span equivalence, and slice closure | — |
| Section III, Theorem 1, Eqs. (9)–(10) & Appendix A, Eqs. (11)–(12) (`letter_arxiv.tex:202–218, 270–276, 288–293`) | Under conditional phase uniformity given $(\bm{\Xi}, \bm{z})$, $\mathbb{E}[\bm{H} \mid \bm{z}] = \bm{0}$ and $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}] \in \bar{\mathcal{C}}_{\mathcal{T}}$ | `condChannelMean_ae_eq_zero`, `eventChannelMean_eq_zero`, `condChannelCov_ae_eq_condExp_diagonalChannelCov`, `isFourDomainToeplitz_condChannelCov_ae`, `mem_fourDomainToeplitzCovSet_condChannelCov_ae`, `mem_fourDomainToeplitzCovSet_eventChannelCov`, `beta_main`, `beta_main_eventCov` | `MainTheorem.lean`, `PhaseCounterexample.lean` | Exact on `MeasureTheory.condExp`, `ProbabilityTheory.cond`, and `fourDomainToeplitzCovSet` | Complete proof via tower law, `HasCondDistrib` disintegration, trigonometric integral cancellation, and conditional/Bochner PSD preservation | Mean vanishing proved under `HasMarginalCondUniformPhases`; covariance Toeplitz structure proved under `HasJointCondUniformPhases`; `errata_marginal_uniform_not_fourDomainToeplitz` in `PhaseCounterexample.lean` refutes covariance preservation under marginal Eq. (9) alone (see `## Formalization Notes`) |
| Section III.A (, `letter_arxiv.tex:221–225`) & Fig. 1 b) | Sensing & channel modeling Bayesian network ($\bm{z} \to \bm{\Xi}, \bm{z} \to \bm{H}, \bm{\Xi} \to \bm{H}, \bm{\beta} \to \bm{H}$): $d$-separation of $\bm{\beta}$ from $\{\bm{\Xi}, \bm{z}\}$, directed global Markov bridge, and preservation of zero mean and Toeplitz covariance | `sensingModelingBN`, `isAcyclic_sensingModelingBN`, `isDSeparated_sensingModelingBN_beta_Xi_z_empty`, `dSeparated_sensingModelingBN_beta_Xi_z_empty`, `isDSeparated_sensingModelingBN_beta_z_empty`, `isDSeparated_sensingModelingBN_beta_z_given_Xi`, `isDSeparated_sensingModelingBN_beta_Xi_empty`, `isDSeparated_sensingModelingBN_beta_Xi_given_z`, `indepFun_of_blockCondIndep_empty`, `sensing_modeling_of_isDirectedGlobalMarkov`, `sensing_modeling_preserves_zero_mean_and_toeplitz` | `BayesianNetworks.lean` | Exact on `Digraph ChannelNode`, `Digraph.DSeparated`, `IsDirectedGlobalMarkov`, `blockCondIndep`, and `MeasureTheory.Measure` | Complete proof combining DAG $d$-separation, global Markov independence extraction, and Theorem 1 | — |
| Section III.B (, `letter_arxiv.tex:226–229`) & Fig. 1 c) | Direct inference Bayesian network ($\bm{\Xi} \to \bm{H}, \bm{\beta} \to \bm{H}, \bm{H} \to \bm{z}$): failure of $d$-separation of $\bm{\beta}$ from $\bm{z}$ and collider activation of $\bm{\beta} \to \bm{H} \leftarrow \bm{\Xi}$ given $\bm{z}$ | `directInferenceBN`, `isAcyclic_directInferenceBN`, `not_isDSeparated_directInferenceBN_beta_z_empty`, `not_isDSeparated_directInferenceBN_beta_z_given_Xi`, `isDSeparated_directInferenceBN_beta_Xi_empty`, `not_isDSeparated_directInferenceBN_beta_Xi_given_z`, `direct_inference_noiseless_pilot_condMean_eq`, `direct_inference_noisy_pilot_strict_mmse_reduction` | `BayesianNetworks.lean`, `Applications.lean` | Exact on `Digraph ChannelNode` and `MeasureTheory.condExp` | Complete proof | — |
| Section IV.A (, `letter_arxiv.tex:244–246`) | Diagonal-averaging Toeplitz projection $\bm{C}^{(\mathrm{P})}$, Frobenius projection optimality/uniqueness, sample mean MSE, sample Toeplitz projection nMSE, and zero-error generative model validation | `toeplitzProjection`, `toeplitzProjection_eq_self_iff`, `frobenius_inner_sub_toeplitzProjection_eq_zero`, `frobenius_norm_sub_toeplitzProjection_le`, `frobenius_norm_sub_toeplitzProjection_eq_iff`, `sampleMeanMSE`, `sampleToeplitzNMSE`, `vae_validation_zero_mse_and_nmse`, `vae_validation_nonvacuity` | `Applications.lean` | Exact on `Matrix (Fin F) (Fin F) ℂ`, `Matrix.IsToeplitz`, and `TauCeti.Analysis.Matrix.Frobenius` (`Matrix.frobeniusInnerProductSpace`) | Complete proof | `vae_validation_zero_mse_and_nmse` explicitly guards non-empty sample size, non-zero event probabilities, and non-zero slice norms, jointly inhabited by `vae_validation_nonvacuity` |
| Section IV.B (`letter_arxiv.tex:248–261`) | Channel clustering: every measurable side-information cluster $A_k \subseteq \mathcal{Z}$ with $P(\bm{z}^{-1}(A_k)) \neq 0$ in a sensing/clustering setup yields a conditional probability measure with zero cluster mean and four-domain Toeplitz cluster covariance | `cluster_mean_zero_and_cov_toeplitz` | `Applications.lean` | Exact on `eventChannelMean`, `eventChannelCov`, `fourDomainToeplitzCovSet`, and 1D domain slices | Complete proof | — |
| Section IV.C (`letter_arxiv.tex:280–283`) | Channel estimation: scalar and `PiLp 2` vector sensing-only MMSE optimality of the zero estimator and conditional MMSE reduction under joint pilot and sensing observations | `mmse_sensing_zero_estimator_optimal`, `mmse_sensing_zero_estimator_optimal_vec`, `mmse_joint_pilot_sensing_le`, `mmse_joint_pilot_sensing_le_vec`, `direct_inference_noisy_pilot_strict_mmse_reduction` | `Applications.lean` | Exact on `MemLp _ 2 P`, `PiLp 2`, and `MeasureTheory.condExp` | Complete proof from `ProbabilityTheory.integral_norm_sub_condExp_sq_le` and `condChannelMean_ae_eq_zero` | — |

---

## Formalization Notes

**Paper**: Benedikt Böck, Michael Baur, Nurettin Turan, Dominik Semmler, and Wolfgang Utschick,
*"A Statistical Characterization of Wireless Channels Conditioned on Side Information"*,
`arXiv:2406.04282v1` (June 2024).

---

### 1. Marginal vs. Joint Conditional Phase Uniformity in Theorem 1 (, Equation (9) )

#### Source Location
- **Theorem 1** (, `letter_arxiv.tex:202–215`), equation (9)
  (, `letter_arxiv.tex:206–208`):
  $$\beta_\ell \mid (\bm{\Xi}, \bm{z}) \sim \mathcal{U}([0, 2\pi]) \quad \text{for all } \ell = 1, \ldots, L$$
- **Appendix A — Proof of Theorem 1** (, `letter_arxiv.tex:290–293`) and
  equation (12) (, `letter_arxiv.tex:274–276`):
  $$\mathbb{E}_{\bm{\beta}\mid(\bm{z},\bm{\Xi})}\!\left[\mathrm{e}^{-j\beta_\ell}\mathrm{e}^{j\beta_{\ell'}}\right]
  = \begin{cases} 1, & \text{if } \ell = \ell', \\ 0, & \text{if } \ell \neq \ell'. \end{cases}$$

#### Note
In `arXiv:2406.04282v1`, Theorem 1 states its hypothesis in equation (9)
(, `letter_arxiv.tex:206–208`) as marginal conditional uniformity of each
individual path phase $\beta_\ell$ given $(\bm{\Xi}, \bm{z})$:
$$\beta_\ell \mid (\bm{\Xi}, \bm{z}) \sim \mathcal{U}([0, 2\pi]) \quad \text{for all } \ell = 1, \ldots, L.$$
This marginal condition suffices for the first conclusion of Theorem 1,
$\mathbb{E}[\bm{H} \mid \bm{z}] = \bm{0}$ (equation (11), ,
`letter_arxiv.tex:271–273`), by linearity of conditional expectation.

However, in evaluating the off-diagonal cross-path terms ($\ell \neq \ell'$) of the conditional
second-moment matrix $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}]$ in equation (12)
(, `letter_arxiv.tex:274–276`), Appendix A (,
`letter_arxiv.tex:292`) invokes the prior pairwise independence of the phases (Assumption 2,
equation (4) , `letter_arxiv.tex:170–171`) to deduce that the inner
conditional expectation
$\mathbb{E}_{\bm{\beta}\mid(\bm{z},\bm{\Xi})}[\mathrm{e}^{-j\beta_\ell}\mathrm{e}^{j\beta_{\ell'}}]$
equals $0$ for $\ell \neq \ell'$. Unconditional mutual independence of $(\beta_1, \ldots, \beta_L)$
under the prior does not imply conditional independence of $(\beta_1, \ldots, \beta_L)$ given
$(\bm{\Xi}, \bm{z})$, even when every individual marginal $\beta_\ell \mid (\bm{\Xi}, \bm{z})$
remains uniformly distributed on $[0, 2\pi]$. If the side information $\bm{z}$ couples phase
differences $\beta_\ell - \beta_{\ell'} \pmod{2\pi}$ without biasing any individual phase
$\beta_\ell$, the cross-path terms $\ell \neq \ell'$ do not vanish and
$\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}]$ need not be Toeplitz.

#### Formal Counterexample and Sharp Amended Statement
In [`Papers/arxiv_2406_04282/PhaseStatistics.lean`](Papers/arxiv_2406_04282/PhaseStatistics.lean),
[`Papers/arxiv_2406_04282/MainTheorem.lean`](Papers/arxiv_2406_04282/MainTheorem.lean),
[`Papers/arxiv_2406_04282/PhaseCounterexample.lean`](Papers/arxiv_2406_04282/PhaseCounterexample.lean), and
[`Papers/arxiv_2406_04282/BayesianNetworks.lean`](Papers/arxiv_2406_04282/BayesianNetworks.lean):

1. **Both formulations are formalized**:
   - `Papers.arxiv_2406_04282.HasMarginalCondUniformPhases`: the literal marginal condition
     $\beta_\ell \mid (\bm{\Xi}, \bm{z}) \sim \mathcal{U}([0, 2\pi])$ for each $\ell$.
   - `Papers.arxiv_2406_04282.HasJointCondUniformPhases`: the joint conditional product condition
     $\bm{\beta} \mid (\bm{\Xi}, \bm{z}) \sim \mathcal{U}([0, 2\pi]^L)$ (equivalently, marginal
     conditional uniformity on $[0, 2\pi]$ together with conditional mutual independence of
     $\{\beta_\ell\}_{\ell=1}^L$ given $(\bm{\Xi}, \bm{z})$).
2. **Mean vanishing holds under marginal conditional uniformity**:
   `Papers.arxiv_2406_04282.condChannelMean_ae_eq_zero` and
   `Papers.arxiv_2406_04282.eventChannelMean_eq_zero` prove $\mathbb{E}[\bm{H} \mid \bm{z}] =
   \bm{0}$ assuming only `HasMarginalCondUniformPhases`.
3. **Single-probability-space counterexample to covariance Toeplitz structure under marginal
   conditional uniformity alone**:
   On the single probability space $(\mathbb{R} \times \mathbb{R}, \texttt{errataJointMeasure})$
   with $P = \mu_{\mathcal{U}([0, 1))} \times \mu_{\mathcal{U}([0, 1))}$ (`unitIntervalMeasure`),
   `Papers.arxiv_2406_04282.errata_marginal_uniform_not_fourDomainToeplitz` constructs a concrete
   2-path ($L = 2$) channel with $M_{\mathrm{SC}} = 2$, $M_{\mathrm{SN}} = M_{\mathrm{R}} =
   M_{\mathrm{T}} = 1$, $\Delta f = \Delta T = 1$, unit path powers $p_0 = p_1 = 1$, distinct
   delays $\tau_0 = 0, \tau_1 = 1/2$ (`errataParams`, `errataJointXi`), phases
   $\beta_0(\omega) = 2\pi\omega_1$ and $\beta_1(\omega) = 2\pi\,\mathrm{fract}(\omega_1 + \omega_2)$
   (`errataJointPhaseVec`), and side information $z(\omega) = \omega_2$ (`errataJointZ`). Under
   this single probability measure `errataJointMeasure`:
   - `hasLaw_errataJointPhaseVec` and `hasUniformPhases_errataJoint` verify Assumption 1
     (`HasUniformPhases`);
   - `hasIndependentPhases_errataJoint` verifies Assumption 2 (`HasIndependentPhases`: prior mutual
     independence of $(\beta_0, \beta_1)$ and independence from $\bm{\Xi}$);
   - `hasMarginalCondUniformPhases_errataJoint` verifies Equation (9)
     (`HasMarginalCondUniformPhases`);
   - `condChannelMean_errataJoint_eq_zero` proves $\mathbb{E}[\bm{H} \mid z] = \bm{0}$ a.e. and
     $\mathbb{E}[\bm{H} \mid z \in A] = \bm{0}$ for every measurable $A \subseteq \mathbb{R}$;
   - yet constructive/destructive interference at subcarriers `errataIdx0` and `errataIdx1` yields
     $|H(\omega)_{i_0}|^2 = 2 + 2\cos(2\pi z(\omega))$ and
     $|H(\omega)_{i_1}|^2 = 2 - 2\cos(2\pi z(\omega))$ (`vecOuter_channelVec_errataJoint_diag`),
     so `condChannelCov_errataJoint_ae_not_fourDomainToeplitz` proves
     $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid z](\omega) \notin \bar{\mathcal{C}}_{\mathcal{T}}$
     almost everywhere, `eventChannelCov_errataJoint_not_fourDomainToeplitz` proves
     $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid z \in A] \notin \bar{\mathcal{C}}_{\mathcal{T}}$ on
     the positive-probability event $A = [0, 1/6]$ ($P(z^{-1}(A)) = 1/6 > 0$), and
     `not_hasJointCondUniformPhases_errataJoint` refutes `HasJointCondUniformPhases`.
4. **Sharp amended Theorem 1**:
   `Papers.arxiv_2406_04282.beta_main` and `Papers.arxiv_2406_04282.beta_main_eventCov` prove
   the full conclusion of Theorem 1 under `HasJointCondUniformPhases`. Moreover,
   `Papers.arxiv_2406_04282.hasJointCondUniformPhases_of_indepFun`,
   `Papers.arxiv_2406_04282.sensing_modeling_preserves_zero_mean_and_toeplitz`, and
   `Papers.arxiv_2406_04282.sensing_modeling_of_isDirectedGlobalMarkov` prove that in the
   sensing and channel modeling Bayesian network of Section III.A (Figure 1 b), where $\bm{\beta}$
   is $d$-separated from $\{\bm{\Xi}, \bm{z}\}$), prior phase uniformity and prior mutual
   independence automatically imply `HasJointCondUniformPhases`.

## Source & Attribution

- **Title**: *"A Statistical Characterization of Wireless Channels Conditioned on Side Information"*
- **Authors**: Benedikt Böck, Michael Baur, Nurettin Turan, Dominik Semmler, and Wolfgang Utschick
- **Source**: [`https://arxiv.org/abs/2406.04282`](https://arxiv.org/abs/2406.04282) (`arXiv:2406.04282v1`)
- **Copyright**: Copyright © 2024 Benedikt Böck, Michael Baur, Nurettin Turan, Dominik Semmler,
  and Wolfgang Utschick (retained under CC BY 4.0)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  (Full legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is licensed "AS IS" without warranty of any kind;
  express or implied; see Section 5 of the CC BY 4.0 Legal Code.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2406_04282/`,
  `Papers/arxiv_2406_04282.lean`, `Papers/arxiv_2406_04282/README.md`, and
  `## Formalization Notes` constitute an AI-generated formal mathematical adaptation of
  `arXiv:2406.04282v1` translating the paper's definitions, graphical models, theorem statements,
  and proofs into Lean 4.
- **Non-Endorsement**: Neither the original authors nor any designated attribution parties endorse
  this formalization or its use.

# Formalization of `arXiv:2402.00465v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Milad Abolpour, MohammadJavad Salehi, Soheil Mohajer, Seyed Pooya Shariatpanahi,
and Antti Tölli, *Coded Multi-User Information Retrieval with a Multi-Antenna Helper Node*
(`arXiv:2402.00465v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

1. **Aggregated Uplink Noise in Codeword Set $\mathcal{B}$** (`main.tex`, line 440; Appendix B,
   `\label{eq: Ysl code def}`–`\label{eq: Ysl code final}`, lines 709–799; Appendix C, line 858; and Appendix D, `ExampleAppendx.tex`, lines 105–125):
   - **Preprint formulation**: For $\mathcal{R} \subseteq [2 : t + L]$ with $|\mathcal{R}| = t + 1$,
     the BS forms the codeword in $\mathcal{B}$ by summing $\mathbf{v}_{\mathcal{R}} \mathbf{y}_{\mathrm{BS}}(\mathcal{R} \cup \{1\} \setminus \{j\})$
     over the $t + 1$ distinct uplink transmission slots $j \in \mathcal{R}$ (`main.tex`, line 762).
     The resulting expressions in `\eqref{eq: set B ref}`, `\eqref{eq: set B def}`,
     `\eqref{eq: Ysl code final}`, `\eqref{eq: f k Q def}`, and `ExampleAppendx.tex` write the
     post-beamforming noise as the unsummed term $\mathbf{v}_{\mathcal{R}} \mathbf{n}_{\mathrm{BS}}$
     (matching a single slot noise rather than the sum over $j \in \mathcal{R}$ of the slot noises
     $\mathbf{v}_{\mathcal{R}} \mathbf{n}_{\mathrm{BS}}(\mathcal{R} \cup \{1\} \setminus \{j\})$).
   - **Counterexample (`ul_setB_single_noise_disproof` in `Papers/arxiv_2402_00465/Uplink.lean`)**:
     On the concrete general-position Vandermonde channel `vandermondeChannel 3 2` ($K = 3$,
     $t = 1$, $L = 2$), for $\mathcal{R} = \{1, 2\}$ (1-indexed $\{2, 3\}$), receive zero-forcing
     vector `vR`, and constant nonzero BS slot noise `nBS = fun _ ↦ h 1` (with `vR ⬝ᵥ h 1 ≠ 0`),
     the summed beamformed signal carries $(t + 1)(\mathbf{v}_{\mathcal{R}} \cdot \mathbf{n}_0) =
     2(\mathbf{v}_{\mathcal{R}} \cdot \mathbf{n}_0)$, which is provably unequal to the single-term
     noise formula $\mathbf{v}_{\mathcal{R}} \cdot \mathbf{n}_0$ for every encoded subpacket table
     `enc`. (Even when slot noise vectors are i.i.d. across slots, the summed noise has variance
     scaled by $t + 1$ relative to a single slot.)
   - **Amended formalization**: `ulCodewordNoise` in `Papers/arxiv_2402_00465/Defs.lean` carries
     `v Q ⬝ᵥ nBS Q` when the stage minimum user belongs to `Q` (Set $\mathcal{A}$) and
     `∑ j ∈ Q, v Q ⬝ᵥ nBS ((insert (U.min' hU) Q).erase j)` when the stage minimum user is outside
     `Q` (Set $\mathcal{B}$). This exact noise term makes `ul_setB_eq_ulNoisyCodeword`,
     `theorem_ul_stageOne`, `theorem_ul_allStages`, and `dl_file_retrieval_and_ndt` exact under
     arbitrary slot-dependent BS noise `nBS` without affecting the high-SNR NDT `(K - t) / (t + L)`.

## Source & Attribution

- **Title**: *Coded Multi-User Information Retrieval with a Multi-Antenna Helper Node*
- **Author(s)**: Milad Abolpour, MohammadJavad Salehi, Soheil Mohajer, Seyed Pooya Shariatpanahi,
  Antti Tölli
- **Copyright**: Copyright © 2024 Milad Abolpour, MohammadJavad Salehi, Soheil Mohajer, Seyed
  Pooya Shariatpanahi, Antti Tölli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.00465 (`arXiv:2402.00465v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Module Organization

All Lean declarations reside in `namespace Papers.arxiv_2402_00465` and are exported via the
root umbrella `Papers/arxiv_2402_00465.lean`:

- `Papers/arxiv_2402_00465/CyclicShift.lean`: Circular shift operator (`cyclicNext`, `cyclicPrev`)
  from Section IV-B (`\eqref{eq: shift def}`), binomial identities (`SysModel-MJ.tex`,
  `\eqref{eq: sum sets A B}`, Appendix A, and NDT accounting), and the stage-to-subpacket schedule
  bijection (`stageSupersetEquivExt`, `qScheduleEquiv`, `qSchedule`).
- `Papers/arxiv_2402_00465/ZeroForcing.lean`: Uplink receive zero-forcing predicates (`IsZFReceiveVec`,
  Definition 2), downlink transmit zero-forcing predicates (`IsZFTransmitVec`), hyperplane avoidance
  over infinite fields, existence of ZF vectors from `TauCeti.InGeneralPosition`, the deterministic
  Vandermonde downlink combining codebook (`dlCombiningCodebook`), and the canonical Vandermonde
  channel family (`vandermondeChannel`).
- `Papers/arxiv_2402_00465/Defs.lean`: Library splitting, packet/subpacket counts, cache placement
  (`IsCachedBy`, `userCachedPackets`, `userCacheView`), Definition 1 (`codeword`, `IsCodewordOfSize`),
  UL/DL channel signal models (`ulReceivedSignal`, `dlReceivedSignal`), normalized delivery time
  (`ndt`, `totalTransmissions`), stage transmission families (`allStages`, `stageOneUsers`,
  `stageTransmissions`), UL transmitted stage signals (`ulStageSignal`), and BS noisy codewords
  (`ulNoisyCodeword`, `ulCodewordNoise`).
- `Papers/arxiv_2402_00465/ReferenceStrategies.lean`: High-SNR asymptotic NDT limit derivation
  (`tendsto_highSNR_ndt`) and closed-form analysis and comparisons for Reference Strategies A and B
  (`strategyAUlNdt`, `strategyBUlNdt`, `ndt_lt_strategyAUlNdt`, `ndt_le_strategyBUlNdt`,
  `ndt_lt_strategyBUlNdt`, including the `K = 10`, `L = 4` regime).
- `Papers/arxiv_2402_00465/PowerAllocation.lean`: Subpacket power allocation (`\eqref{eq: power allocation A}`),
  zero-mean unit-energy binary PAM constellations, pairwise-independent second-moment proofs over
  `ProbabilityTheory.IsIIDSample` and `ProbabilityTheory.uniformOn`, Lemma 1 and Appendix A user
  energy equality (`totalUlUserEnergy_eq`, `totalUlUserEnergy_eq_totalUlUserEnergy`), canonical
  `Fin f → ZMod 2` realizations, and the Appendix D (`K = 5, t = 2, L = 3`) specialization.
- `Papers/arxiv_2402_00465/Uplink.lean`: Theorem 1 (`theorem_ul_stageOne`, `theorem_ul_allStages`)
  and Appendix B proof: Set `A` receive beamforming, Set `B` indexing equivalence and telescoping
  `ulDeltaSum` cancellation, codeword-size verification, achievable uplink NDT `(K - t) / (t + L)`,
  Section IV-A (`K = 3, t = 1, L = 2`) and Appendix D (`K = 5, t = 2, L = 3`) concrete checks, and
  the noise-aggregation counterexample `ul_setB_single_noise_disproof`.
- `Papers/arxiv_2402_00465/Downlink.lean`: Theorem 2 (`dl_file_retrieval_and_ndt`) and Appendix C
  proof: downlink transmit-ZF observation reduction, circular-predecessor decomposition and
  local-cache interference cancellation (`userCacheView`), invertible `N_T × N_T` Vandermonde
  combining system (`dlCombiningMatrix`), nonzero effective gain (`dlEffectiveGain_ne_zero`),
  multi-stage subpacket accounting and end-to-end decoder (`reconstructUserSubpacket`,
  `reconstructUserFile_noiseless`), and concrete Vandermonde-channel instantiations for
  Section IV-A (`K = 3, t = 1, L = 2`) and Appendix D (`K = 5, t = 2, L = 3`).

## Scope & Formalization Notes

- Every mathematical definition, lemma, and theorem from the compiled preprint
  (`main.tex` and its `\input` files) is formalized and proved under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or
  open conjectures.
- In Theorem 1 (Set `B`), the aggregated post-beamforming uplink noise from summing `t + 1`
  distinct uplink slots carries `t + 1` independent BS noise terms rather than a single unsummed
  noise vector (see `## Formalization Notes`).
- In Theorem 2, downlink combining matrix invertibility is established deterministically via the real
  Vandermonde codebook `dlCombiningCodebook` (which produces unit determinants for all injective
  subset selections and all `K`, `t`, `L`), yielding exact symbol recovery in the high-SNR noiseless
  limit (`nBS = 0`, `nk = 0`) and explicit post-processing noise formulas under general finite SNR.
- Figure 2 (`communload.tex`) contains numerical plot tables rather
  than mathematical theorems; the underlying NDT formulas and inequalities across `1 ≤ t ≤ 6` for
  `K = 10`, `L = 4` are formally proved in `ndt_comparison_fig2_example`.

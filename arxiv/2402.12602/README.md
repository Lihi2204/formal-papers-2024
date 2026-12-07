# Physically Consistent Modeling of Stacked Intelligent Metasurfaces Implemented with Beyond Diagonal RIS

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, multiport cascade theorems, channel simplifications, and D-RIS / BD-RIS optimization bounds from `arXiv:2402.12602v2`, verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Physically Consistent Modeling of Stacked Intelligent Metasurfaces Implemented with Beyond Diagonal RIS*
- **Author(s)**: Matteo Nerini, Bruno Clerckx
- **Copyright**: Copyright © 2024 Matteo Nerini, Bruno Clerckx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.12602 (`arXiv:2402.12602v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`), matching `formalization.yaml`.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All declarations live in `namespace Papers.arxiv_2402_12602` and build on reusable block-matrix Redheffer star product foundations in `PaperLib.LinearAlgebra.Matrix.RedhefferStar`. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **`Papers/arxiv_2402_12602/NetworkModel.lean` (Section II & Proposition 1)**:
  - Impedance reflection coefficient matrices (`reflectionCoeffMatrix`), source wave vectors (`sourceWaveVector`), matched-impedance vanishing (`reflectionCoeffMatrix_eq_zero_of_matched`), and terminal port wave/voltage relations.
  - Reciprocity (`IsReciprocalRis`) and lossless unitarity (`IsLosslessBdRis`, `IsReciprocalBdRis`) for beyond diagonal RIS (BD-RIS), together with proofs that transmissive lossless diagonal RIS (`diagonalRisScattering`) is both reciprocal and unitary (`diagonalRisScattering_isReciprocalBdRis`).
  - Multiport `L`-layer SIM architecture (`SimSystem`) and Proposition 1 (`cascade_scattering_proposition`), establishing internal junction-wave elimination and exterior scattering composition for cascaded multiport networks.
- **`Papers/arxiv_2402_12602/ChannelModels.lean` (Sections III & IV)**:
  - Single-block (`SimSystem.blockScattering`), cumulative recursive (`SimSystem.cumulScattering`), and end-to-end (`SimSystem.totalScattering`) scattering matrices of an `L`-layer SIM.
  - Derivation of the general SIM-aided channel matrix `generalChannelMatrix S = S₂₁ (I + S₁₁)⁻¹` from the matched-termination boundary system (`terminal_voltage_relation_matched`).
  - Reduction under the unilateral approximation and zero mutual coupling (`SimSystem.IsUnilateralDecoupled`) to the multiplicative cascade model `H = \bar{H}^R \bar{\Theta}^{(L)} \bar{H}^{(L)} \cdots \bar{\Theta}^{(1)} \bar{H}^{(1)}` (`generalChannelMatrix_of_isUnilateralDecoupled`).
- **`Papers/arxiv_2402_12602/RisOptimization.lean` (Sections V & VI)**:
  - Spectral-norm upper bound on `L`-layer D-RIS SISO channel gain (`dris_channelGain_le`) and global single-layer optimality of the closed-form alternating phase update $\theta_n^{(\ell)} = -\arg([\mathbf{u}^{(\ell)}]_n [\mathbf{v}^{(\ell)}]_n)$ (`dris_singleLayer_phase_optimal`).
  - Block-matrix reformulation of 1-layer BD-RIS (`bdris_oneLayer_block_eq`), upper bound `|h|^2 ≤ ‖\bar{h}^R‖^2 ‖\bar{h}^{(1)}‖^2` (`bdris_oneLayer_channelGain_le`), and constructive existence of a reciprocal lossless BD-RIS scattering matrix achieving equality (`exists_bdris_oneLayer_achieving_bound`).
  - Multi-layer BD-RIS upper bound (`bdris_multilayer_channelGain_le`), strict optimality of `L = 1` when inter-layer channel norms satisfy `‖\bar{H}^{(\ell)}‖ < 1` (`bdris_multilayer_channelGain_lt`), dominance over any `L`-layer D-RIS (`dris_le_bdris_channelGain`, `dris_strictly_lt_bdris_channelGain`), circuit complexity comparison `4N - 1 < 3NL` (`treeBdrisCircuitComplexity_lt_dris`), and the Rayleigh–Sommerfeld diffraction channel entry formula (`rayleighSommerfeldEntry`).
- **`Papers/arxiv_2402_12602.lean`**: Root module re-exporting all formalization components.

## Formalization Notes

- **Explicit invertibility hypotheses**: In `cascade_scattering_proposition` (Proposition 1) and `terminal_voltage_relation_matched` (equation `(35)`), the matrix inverses `(I - Q₁₁ P₂₂)⁻¹`, `(I - P₂₂ Q₁₁)⁻¹`, and `(I + S₁₁)⁻¹` are accompanied by explicit invertibility hypotheses (`IsUnit (1 - Q₁₁ * P₂₂)` and `IsUnit (1 + S.toBlocks₁₁)`) matching the implicit well-posedness conditions of the paper.
- **Numerical simulations**: Monte Carlo simulations and numerical plots in Section VI (Fig. 3) are outside formal proof scope; the analytical normalized channel gain definition $G = |h|^2 / (\|\bar{\mathbf{h}}^R\|^2 \|\bar{\mathbf{h}}^{(1)}\|^2)$ and Rayleigh–Sommerfeld diffraction kernel formula (equation `(44)`) are formalized in `RisOptimization.lean`.
- **Manuscript version**: All section, proposition, and equation references correspond to `arXiv:2402.12602v2`.

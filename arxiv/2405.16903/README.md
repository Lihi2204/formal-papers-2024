# Kaczmarz Projection Algorithms in Moving Window: Performance Improvement via Extended Orthogonality & Forgetting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Alexander Stotsky
- **Source**: `arXiv:2405.16903v1` (2024)
- **Umbrella Module**: `Papers.arxiv_2405_16903` (`Papers/arxiv_2405_16903.lean`)
- **Axiom Footprint**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero custom axioms or unproven assumptions.

## Source & Attribution

- **Title**: *Kaczmarz Projection Algorithms in Moving Window: Performance Improvement via Extended Orthogonality & Forgetting*
- **Author(s)**: Alexander Stotsky
- **Copyright**: Copyright © 2024 Alexander Stotsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16903 (`arXiv:2405.16903v1`); DOI: https://doi.org/10.1007/s11265-024-01915-w
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete formalization under standard Lean axioms of every mathematical definition, matrix identity, projection update law, and orthogonality claim in `arXiv:2405.16903v1` (`Kacz_Arxiv.tex`):

1. **Multi-frequency harmonic regressor and classical Kaczmarz projections (Section 1, and Section 2 signal model, lines 176–179)**:
   For frequencies $q_0, \dots, q_h \in \mathbb{R}$ and discrete step $k \in \mathbb{N}$, the interleaved harmonic regressor $\varphi_k = [\cos(q_0 k), \sin(q_0 k), \dots, \cos(q_h k), \sin(q_h k)]^{\top} \in \mathbb{R}^{2(h+1)}$ (`Papers.arxiv_2405_16903.harmonicRegressor`) has constant squared Euclidean length $\varphi_k^{\top} \varphi_k = h + 1$ (`Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_self`), depending solely on the number of frequencies $h + 1$. Under the classical Kaczmarz update (`Matrix.kaczmarzStep`), the model output matches $y_k$ at every step (`Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_kaczmarzStep`), the parameter mismatch $\tilde{\theta}_k = \theta_k - \theta_*$ for $y_k = \varphi_k^{\top} \theta_*$ (`Papers.arxiv_2405_16903.oscillatingSignal`) is orthogonal to $\varphi_k$ (`Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_kaczmarzStep_sub_eq_zero`), and the Euclidean mismatch norm satisfies the exact single-step and multi-step Pythagorean identities (`Papers.arxiv_2405_16903.harmonicRegressor_mismatch_norm_sq_eq`, `Papers.arxiv_2405_16903.harmonicRegressor_classicalKaczmarzSeq_mismatch_energy_eq`).

2. **Exponentially weighted moving-window information matrix, rank-two Woodbury gain update, and extended orthogonality (Section 2)**:
   For window length $w \ge 1$, step $k \ge w + 1$, forgetting factor $0 < \lambda \le 1$, downdated regressor $\tilde{\varphi}_{k-w} = \sqrt{\lambda^w}\,\varphi_{k-w}$ (`Papers.arxiv_2405_16903.downdatedRegressor`), two-column endpoint matrix $Q_k = [\varphi_k \ \ \tilde{\varphi}_{k-w}]$ (`Papers.arxiv_2405_16903.windowEndpointMatrix`), and hyperbolic signature $D = \mathrm{diag}[1, -1]$ (`Papers.arxiv_2405_16903.windowSignatureMatrix`), the moving-window information matrix
   $$A_k = \sum_{j = k - (w - 1)}^{k} \lambda^{k - j} \varphi_j \varphi_j^{\top}$$
   (`Papers.arxiv_2405_16903.windowInfoMatrix`) satisfies the exact rank-two updating/downdating recurrence $A_k = \lambda A_{k-1} + Q_k D Q_k^{\top}$ (`Papers.arxiv_2405_16903.windowInfoMatrix_eq_smul_add_rank_two`, Equation (1)). Applying the Sherman–Morrison–Woodbury matrix inversion identity (`PaperLib.LinearAlgebra.Matrix.Woodbury`) yields the bidirectional invertibility characterization $A_k \text{ invertible} \iff S = \lambda D + Q_k^{\top} \Gamma_{k-1} Q_k \text{ invertible}$ (`Papers.arxiv_2405_16903.isUnit_windowInfoMatrix_iff_capacitance`) and the recursive rank-two inverse update
   $$\Gamma_k = \frac{1}{\lambda}\bigl[\Gamma_{k-1} - \Gamma_{k-1} Q_k S^{-1} Q_k^{\top} \Gamma_{k-1}\bigr]$$
   (`Papers.arxiv_2405_16903.rankTwoGainUpdate`, `Papers.arxiv_2405_16903.inv_windowInfoMatrix_eq_rankTwoGainUpdate`, Equation (2)). Whenever $Q_k^{\top} \Gamma_{k-1} Q_k$ is invertible, the moving-window Kaczmarz parameter update (`Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate`, Equation (3)) with synthetic output $\tilde{y}_k = [y_k, \sqrt{\lambda^w} y_{k-w}]^{\top}$ (`Papers.arxiv_2405_16903.syntheticOutput`) achieves exact synthetic output matching $Q_k^{\top} \theta_k = \tilde{y}_k$ (`Papers.arxiv_2405_16903.mulVec_transpose_movingWindowKaczmarzUpdate`), simultaneous endpoint matching at steps $k$ and $k - w$ (`Papers.arxiv_2405_16903.dotProduct_curr_movingWindowKaczmarzUpdate`, `Papers.arxiv_2405_16903.dotProduct_prev_movingWindowKaczmarzUpdate`), and extended mismatch orthogonality $Q_k^{\top}(\theta_k - \theta_*) = 0$ (`Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate_extended_orthogonality`), while minimizing the $A_{k-1}$-weighted step norm (`Papers.arxiv_2405_16903.windowInfoNormSq_sub_eq_movingWindowKaczmarzUpdate_add`).

3. **Rank-one reduction, asymptotic forgetting limit, and multi-frequency synthesis (Sections 3–4)**:
   Without downdating, the endpoint matrix takes the form $Q_k = [\varphi_k \ \ 0]$ (`Papers.arxiv_2405_16903.noDowndateEndpointMatrix`). Direct substitution into Equation (2) yields the rank-one Sherman–Morrison gain update (`Papers.arxiv_2405_16903.rankOneGainUpdate`, `Papers.arxiv_2405_16903.rankTwoGainUpdate_noDowndate_eq_rankOneGainUpdate`, Equation (4)), and for $0 < \lambda < 1$ with bounded trailing regressors (in particular for `Papers.arxiv_2405_16903.harmonicRegressor`) the rank-two gain update converges to `Papers.arxiv_2405_16903.rankOneGainUpdate` as $w \to \infty$ (`Papers.arxiv_2405_16903.tendsto_rankTwoGainUpdate_rankOneGainUpdate`, `Papers.arxiv_2405_16903.tendsto_harmonicRegressor_rankTwoGainUpdate_rankOneGainUpdate`). Section 4 (line 234) remarks more generally that the moving-window algorithm depends on invertibility of the $2 \times 2$ Gram matrix $Q_k^{\top} \Gamma_{k-1} Q_k$ (noting this as a potential drawback motivating robustification); in particular, at the zero-downdating limit $Q_k = [\varphi_k \ \ 0]$ this Gram matrix is always singular (`Papers.arxiv_2405_16903.not_isUnit_gram_noDowndateEndpointMatrix`), while both active single-column restriction and Moore–Penrose pseudoinversion (`Papers.arxiv_2405_16903.blockKaczmarzStep_transpose_replicateCol`, `Papers.arxiv_2405_16903.blockKaczmarzStepPinv_noDowndateEndpointMatrix`) recover the rank-one Kaczmarz parameter update (`Papers.arxiv_2405_16903.rankOneKaczmarzUpdate`, Equation (5)) satisfying $\varphi_k^{\top}(\theta_k - \theta_*) = 0$ (`Papers.arxiv_2405_16903.dotProduct_rankOneKaczmarzUpdate_sub_eq_zero`) and specializing at $\Gamma_{k-1} = I$ to classical Kaczmarz (`Papers.arxiv_2405_16903.rankOneKaczmarzUpdate_one`). Joint satisfiability of all moving-window and rank-one hypotheses on a non-degenerate two-frequency ($h = 1$, ambient dimension $4$) harmonic regressor is established in `Papers.arxiv_2405_16903.harmonicRegressor_movingWindow_fin_four_witness`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2405.16903v1`) | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2 signal model (lines 176–179) | `Papers/arxiv_2405_16903/HarmonicRegressor.lean` | `Papers.arxiv_2405_16903.harmonicRegressor`, `Papers.arxiv_2405_16903.oscillatingSignal`, `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_self`, `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_kaczmarzStep`, `Papers.arxiv_2405_16903.harmonicRegressor_dotProduct_kaczmarzStep_sub_eq_zero`, `Papers.arxiv_2405_16903.classicalKaczmarzSeq` |
| Section 2 (Equations (1)–(3)) | `Papers/arxiv_2405_16903/MovingWindow.lean` | `Papers.arxiv_2405_16903.downdatedRegressor`, `Papers.arxiv_2405_16903.windowEndpointMatrix`, `Papers.arxiv_2405_16903.windowSignatureMatrix`, `Papers.arxiv_2405_16903.windowInfoMatrix`, `Papers.arxiv_2405_16903.windowInfoMatrix_eq_smul_add_rank_two`, `Papers.arxiv_2405_16903.windowCapacitanceMatrix`, `Papers.arxiv_2405_16903.rankTwoGainUpdate`, `Papers.arxiv_2405_16903.inv_windowInfoMatrix_eq_rankTwoGainUpdate`, `Papers.arxiv_2405_16903.syntheticOutput`, `Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate`, `Papers.arxiv_2405_16903.movingWindowKaczmarzUpdate_extended_orthogonality` |
| Section 3 (Equations (4)–(5)), Section 4, & harmonic synthesis | `Papers/arxiv_2405_16903/RankOneReduction.lean` | `Papers.arxiv_2405_16903.noDowndateEndpointMatrix`, `Papers.arxiv_2405_16903.rankOneGainUpdate`, `Papers.arxiv_2405_16903.rankTwoGainUpdate_noDowndate_eq_rankOneGainUpdate`, `Papers.arxiv_2405_16903.tendsto_harmonicRegressor_rankTwoGainUpdate_rankOneGainUpdate`, `Papers.arxiv_2405_16903.rankOneKaczmarzUpdate`, `Papers.arxiv_2405_16903.blockKaczmarzStepPinv_noDowndateEndpointMatrix`, `Papers.arxiv_2405_16903.dotProduct_rankOneKaczmarzUpdate_sub_eq_zero`, `Papers.arxiv_2405_16903.harmonicRegressor_movingWindow_fin_four_witness` |
| Reusable Kaczmarz affine-projection theory | `PaperLib/NumericalAnalysis/LinearAlgebra/Kaczmarz.lean` | `Matrix.kaczmarzStep`, `Matrix.weightedKaczmarzStep`, `Matrix.blockKaczmarzStep`, `Matrix.kaczmarzErrorProj`, `Matrix.blockKaczmarzStepPinv` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2405_16903
```

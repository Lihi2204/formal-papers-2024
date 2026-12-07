# Detailed Error Analysis of the HHL Algorithm (`arXiv:2401.17182v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Xinbo Li and Christopher Phillips**, *Detailed Error Analysis of the HHL
Algorithm*, `arXiv:2401.17182v1` (https://arxiv.org/abs/2401.17182).

## Scope

All mathematical definitions, quantum circuit unitaries, intermediate lemmas, main error bounds,
and formalization note counterexamples in `Papers/arxiv_2401_17182/` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero
unproved conjecture hypotheses. All declarations reside inside `namespace Papers.arxiv_2401_17182`
and are exported via [`Papers/arxiv_2401_17182.lean`](Papers/arxiv_2401_17182/).

Figures 2 and 3 in Section 3 of `manuscript.tex` are numerical plots illustrating the `2\pi T`-
periodic behavior and `8\pi / \delta^2` envelope of the Quantum Phase Estimation amplitude
`|\alpha_{k|j}|`; their underlying analytical properties, clock-register parameter bounds, and
boundary violation at `t_0 = 2\pi T` are formalized in `AmplitudeBounds.lean` and
`ErrataCounterexamples.lean`. Mathematical discrepancies in `arXiv:2401.17182v1` are documented
with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2401_17182/Defs.lean) | Three-register Hilbert space `HHLState N T` (`EuclideanSpace ℂ (Fin N × Fin T × FlagQutrit)`), product kets `ketProd`, unit-ket distance-fidelity identities, sine-weighted initial clock state `initClockState` and unitary `clockPrepUnitary`, Hermitian Hamiltonian simulation `hamSimMatrix` (`NormedSpace.exp`) and `controlledHamSim`, Quantum Fourier Transform `qftOp` (`QuantumQuery.qftUnitary`), and multi-register unitary lifts. |
| [`Circuit.lean`](Papers/arxiv_2401_17182/Circuit.lean) | Circuit instance `HHLCircuit` (`2^n × 2^n` Hermitian `A`, unit input `b`, condition numbers `κ, κTilde ≥ 1`, `2^{n_t}`-dimensional clock register, duration `t₀ > 0`), QPE unitaries `qpeOp` and `qpeFullOp`, intermediate states `|Φ₀⟩` through `|Φ₄⟩`, filter functions `filterF`, `filterG`, `filterW`, qutrit flag kets `flagState` and `flagStateCutoff`, unitary flag rotations `flagRotOp` and `flagRotCutoffOp`, complete circuit unitaries `invertOp` and `invertCutoffOp`, practical and ideal final states, and Appendix A inner-product formulas. |
| [`FilterLipschitz.lean`](Papers/arxiv_2401_17182/FilterLipschitz.lean) | Piecewise Mean Value Theorem bounds, filter continuity and derivative bounds, Lemma 2 (`norm_flagState_sub_le`: `‖|h(λ₁)⟩ - |h(λ₂)⟩‖ ≤ √((6π² + 1)/12) κ̃ |λ₁ - λ₂|`), Lemma 3 (`filterF_sub_sq_add_filterG_sub_sq_le`), and Appendix E inverse-square phase-error tail bounds (`< 1/12` two-sided and `< 1/24` wrapped one-sided). |
| [`AmplitudeBounds.lean`](Papers/arxiv_2401_17182/AmplitudeBounds.lean) | Symmetry and `2πT`-periodicity of `qpeAmpOfPhase`, Appendix C closed-form expression `qpeAmpOfPhase_eq`, Appendix D poor-phase bound `norm_qpeAmpOfPhase_lt` (`‖α(δ)‖ < 8π / δ²` for `2π < |δ| ≤ π T`), wrapped-phase amplitude bound `norm_qpeAmp_wrapped_lt`, and Section 3 clock-size bounds (`T ≥ κ + 1`, `T ≥ 2κ + 1`, `T ≥ κ / γ + 1`). |
| [`FinalStateError.lean`](Papers/arxiv_2401_17182/FinalStateError.lean) | Section 4.1 good/poor and unwrapped/wrapped phase partitions, Theorem 1(1) final-state bound `norm_practicalFinalState_sub_idealFinalState_le`, and clock-cutoff circuit bounds in the full-range (`T - 1 ≤ K`) and strict half-spectrum (`0 < γ < 1/2`, `t₀ ≤ 2π γ T`, `T ≤ 2 K`) regimes. |
| [`PostSelectionWellIll.lean`](Papers/arxiv_2401_17182/PostSelectionWellIll.lean) | Section 4.2 orthogonal projection `projWellIll` onto `span{|well⟩, |ill⟩}`, probabilities `idealProbWellIll` and `practicalProbWellIll`, expectation operators `expectEig` and `expectQPE`, relative probability error bounds `abs_practicalProbWellIll_sub_div_le`, and Theorem 1(2) post-selected state bound `norm_practicalPostSelectWellIll_sub_idealPostSelectWellIll_le`. |
| [`PostSelectionWell.lean`](Papers/arxiv_2401_17182/PostSelectionWell.lean) | Section 4.3 orthogonal projection `projWell` onto `span{|well⟩}`, matrix invertibility and normalized exact solution `normalizedInvB`, unconditional positivity of `practicalProbWell` and `secondStageProbWell` under well-conditioned support and `t₀ ≤ π T`, Theorem 1(3) `norm_practicalPostSelectWell_sub_idealPostSelectWell_le`, pure register-`I` solution bound `norm_practicalSolutionI_sub_normalizedInvB_le`, unified `hhl_error_bound`, and `4 × 4` non-diagonal Hermitian joint non-vacuity `intended_domain_nonvacuity`. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2401_17182/ErrataCounterexamples.lean) | Explicit counterexamples on `HHLCircuit` instances and real parameters corresponding to the four items in `## Formalization Notes`. |

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`manuscript.tex` of Xinbo Li and Christopher Phillips, *Detailed Error Analysis of the HHL
Algorithm*, `arXiv:2401.17182v1` (https://arxiv.org/abs/2401.17182), together with their formal
counterexamples in `Papers/arxiv_2401_17182/ErrataCounterexamples.lean` and the repaired
statements proved under standard Lean axioms across `Papers/arxiv_2401_17182/`.

### 1. Phase-Wrap Condition on the QPE Amplitude Bound (`|δ| ≤ π T`)

- **Source location**: `manuscript.tex` (`arXiv:2401.17182v1`), Section 4.1, equation (37)
  (lines 482–484): `|\alpha_{k|j}| < 8\pi / \delta^2` stated solely under `|\delta| > 2\pi`
  (with `t_0 \le 2\pi T` from Section 3, equation (19), lines 310–314).
- **Note**: Because `|\alpha(\delta)|` is `2\pi T`-periodic in `\delta` (as discussed in
  Section 3, lines 324–333, and Appendix D, lines 903–906), when `t_0 = 2\pi T` and `\lambda_j` is
  small while `k = T - 1`, the phase residual `\delta_{k|j} = \lambda_j t_0 - 2\pi k` satisfies
  `|\delta_{k|j}| \approx 2\pi (T - 1) > \pi T`, wrapping near a period multiple where
  `|\alpha_{k|j}|` is `O(1)` while `8\pi / \delta_{k|j}^2 = O(1 / T^2)`. Consequently,
  `|\alpha_{k|j}| < 8\pi / \delta_{k|j}^2` does not hold without bounding `|\delta|` away from
  `2\pi T` (specifically `t_0 \le \pi T`, ensuring `|\delta_{k|j}| \le \pi T` on unwrapped indices
  and `|\delta_{k|j} + 2\pi T| \le \pi T` on wrapped indices).
- **Formal counterexample**: `Papers.arxiv_2401_17182.erratum_unbounded_phase_amp_counterexample`
  (`ErrataCounterexamples.lean`) constructs an `HHLCircuit` with `T = 8`, `\kappa = 7`,
  `t_0 = 2\pi T`, `2\pi / t_0 \le ((T - 1) / T) / \kappa`, and eigenvalues in `[1/\kappa, 1] \cap
  ((T - 1) / T)[1/\kappa, 1]` (`1/7` and `7/8`) for which `|\delta_{0|i_0}| = 14\pi > 2\pi` yet
  `8\pi / \delta_{0|i_0}^2 < \lVert \alpha_{0|i_0} \rVert`.
- **Amended statements**: `Papers.arxiv_2401_17182.norm_qpeAmpOfPhase_lt` proves
  `\lVert \alpha(\delta) \rVert < 8\pi / \delta^2` on `2\pi < |\delta| \le \pi T` for `T \ge 3`,
  `Papers.arxiv_2401_17182.poorPhaseFinset_eq_empty_of_dimC_eq_two` handles `T = 2`, and
  `Papers.arxiv_2401_17182.HHLCircuit.norm_qpeAmp_wrapped_lt` proves
  `\lVert \alpha_{k|j} \rVert < 8\pi / (\delta_{k|j} + 2\pi T)^2` on the wrapped branch
  `\delta_{k|j} < -\pi T` when `t_0 \le \pi T` (`AmplitudeBounds.lean`, `FinalStateError.lean`).

### 2. Two-Sided Poor-Approximation Tail Sum (`1 / 12` vs. `1 / 24`) and Wrapped Indices

- **Source location**: `manuscript.tex` (`arXiv:2401.17182v1`), Section 4.1, equation (42)
  (lines 499–501), and Appendix E (lines 937–970).
- **Note**: Appendix E (lines 942–948) asserts that `|k - \lambda_j t_0 / (2\pi)| \ge 1`
  requires `k = \lceil \lambda_j t_0 / (2\pi) \rceil + m` (`m \ge 1`), omitting the lower branch
  `0 \le k \le \lfloor \lambda_j t_0 / (2\pi) \rfloor - 1`. Including both branches doubles the
  sharp two-sided series upper bound from `\pi^2 / (24\pi^2) = 1 / 24` to `1 / 12`; when
  `\lambda_j t_0 / (2\pi) \ge 2`, the finite sum over `{k : |\delta_{k|j}| > 2\pi}` already
  exceeds `1 / 24`. In addition, when `t_0 \le \pi T`, poor-phase indices with
  `\delta_{k|j} < -\pi T` wrap around `2\pi T` and are controlled via the shifted residual
  `\delta'_{k|j} = \delta_{k|j} + 2\pi T \in (2\pi, \pi T]`, whose one-sided tail sum is bounded
  by `< 1 / 24` (and causes a bounded `O(1)` flag/filter discrepancy weighted by
  `\lVert \alpha_{k|j} \rVert^2 = O((\kappa / t_0)^2 / (\delta'_{k|j})^2)` in both Section 4.1 and
  Section 4.2).
- **Formal counterexample**: `Papers.arxiv_2401_17182.erratum_tail_sum_one_div_24_counterexample`
  (`ErrataCounterexamples.lean`) constructs an `HHLCircuit` with `T = 16`, `\kappa = 2`,
  `t_0 = (201/25)\pi \le \pi T`, `2\pi / t_0 \le ((T - 1) / T) / \kappa`, and eigenvalues in
  `[1/\kappa, 1] \cap ((T - 1) / T)[1/\kappa, 1]` (`1/2` and `15/16`) exhibiting both a
  poor-phase index `k < \lceil \lambda_{i_0} t_0 / (2\pi) \rceil` and
  `1 / 24 < \sum_j |\beta_j|^2 \sum_{|\delta_{k'|j}| > 2\pi} 1 / \delta_{k'|j}^2`.
- **Amended statements**: `Papers.arxiv_2401_17182.sum_inv_sq_phaseError_filter_lt` (`< 1 / 12`
  two-sided tail bound) and `Papers.arxiv_2401_17182.sum_inv_sq_wrappedPhaseError_filter_lt`
  (`< 1 / 24` wrapped one-sided tail bound) in `FilterLipschitz.lean`, propagated into explicit
  `O(\kappa / t_0)` constants `finalStateErrorConst` (`FinalStateError.lean`) and
  `postSelectErrorConst` (`PostSelectionWellIll.lean`).

### 3. Denominator Exponent in the Appendix D Degree-6 Polynomial Inequality (`\sqrt{2} / T^2` vs. `\sqrt{2} / T`)

- **Source location**: `manuscript.tex` (`arXiv:2401.17182v1`), Appendix D, equation (121)
  (lines 926–929): `\sqrt{2} / T \le -(\pi^4 / 384) a^6 + (1/8 - \sqrt{2}/12) \pi^2 a^4 +
  (\sqrt{2} - 1) a^2` for `a = \delta / (\pi T) \in (2/T, 1]`.
- **Note**: Rearranging equation (119) (line 918) with `\delta = a \pi T` places
  `\sqrt{2} (1 - \pi^2 / (12 T^2)) / T^2 \le \sqrt{2} / T^2` on the left-hand side rather than
  `\sqrt{2} / T`. Writing `\sqrt{2} / T` makes the inequality false near `a = 2 / T`, where the
  right-hand side is `O(1 / T^2)` while `\sqrt{2} / T = \Omega(1 / T)`.
- **Formal counterexample**: `Papers.arxiv_2401_17182.erratum_poly_missing_sq_counterexample`
  (`ErrataCounterexamples.lean`) exhibits `T = 4` and interior `a = 3 / 5 \in (2/T, 1)` where the
  right-hand side of equation (121) is strictly less than `\sqrt{2} / T`.
- **Formalized statement**: `Papers.arxiv_2401_17182.sqrt_two_div_sq_le_poly_of_phase`
  (`AmplitudeBounds.lean`) proves the inequality with `\sqrt{2} / T^2` on the left-hand side for
  all `T \ge 3` and `2\pi < \delta \le \pi T` (while `T = 2` is handled directly in
  `poorPhaseFinset_eq_empty_of_dimC_eq_two` in `FinalStateError.lean`).

### 4. Normalization and Pre-Post-Selection Form of the Ideal Well-Conditioned Solution State

- **Source location**: `manuscript.tex` (`arXiv:2401.17182v1`), Section 4.3, lines 668–682,
  including equations (73) (line 674) and (75) (line 681):
  `|\bar{\Phi}_f\rangle = A^{-1} |b\rangle |\mathrm{well}\rangle`,
  `|\bar{x}_1\rangle = |\bar{x}_2\rangle = A^{-1} |b\rangle |\mathrm{well}\rangle`, and
  `|\bar{x}\rangle = A^{-1} |b\rangle`.
- **Note**: Even when `|b\rangle` lies in the well-conditioned subspace (`\lambda_j \in
  [1/\tilde{\kappa}, 1]` whenever `\beta_j \ne 0`), `A^{-1} |b\rangle` has Euclidean norm
  `\lVert A^{-1} b \rVert = (\sum_j |\beta_j|^2 / \lambda_j^2)^{1/2}`, which need not equal `1`
  (whereas `|\bar{\Phi}_f\rangle`, `|\bar{x}_1\rangle`, `|\bar{x}_2\rangle`, and the distance-to-
  inner-product identity `\lVert u - v \rVert = \sqrt{2(1 - \mathrm{Re}\langle u, v\rangle)}` used
  on line 723 require unit-norm quantum states). Moreover, prior to the first post-selection `PS_1`
  onto `\mathrm{span}\{|\mathrm{well}\rangle, |\mathrm{ill}\rangle\}`, `|\bar{\Phi}_f\rangle`
  retains a nonzero `|\mathrm{nothing}\rangle` amplitude `\sqrt{1 - 1 / (4 \tilde{\kappa}^2
  \lambda_j^2)} \ge \sqrt{3} / 2` and `PS_1` succeeds with probability
  `\bar{p}_1 = \lVert A^{-1} b \rVert^2 / (4 \tilde{\kappa}^2)`, after which `|\bar{x}_1\rangle`
  has zero `|\mathrm{ill}\rangle` and `|\mathrm{nothing}\rangle` components, `PS_2` succeeds with
  probability `1`, and `|\bar{x}_1\rangle = |\bar{x}_2\rangle = (\lVert A^{-1} b \rVert^{-1}
  A^{-1} |b\rangle) \otimes |0\rangle_C \otimes |\mathrm{well}\rangle_S`.
- **Formal counterexample**:
  `Papers.arxiv_2401_17182.erratum_ideal_well_normalization_counterexample`
  (`ErrataCounterexamples.lean`) constructs an `HHLCircuit` with invertible `A`, eigenvalues in
  `[1/\kappa, 1]`, and `|b\rangle` supported on `[1/\tilde{\kappa}, 1]` where
  `\lVert A^{-1} b \rVert = 2 \ne \lVert |\bar{\Phi}_f\rangle \rVert = 1`.
- **Amended statements**: `Papers.arxiv_2401_17182.HHLCircuit.idealProbWell_eq_invB`,
  `Papers.arxiv_2401_17182.HHLCircuit.norm_sq_projWell_idealPostSelectWellIll`,
  `Papers.arxiv_2401_17182.HHLCircuit.idealPostSelectWell_eq_normalizedInvB`,
  `Papers.arxiv_2401_17182.HHLCircuit.norm_practicalPostSelectWell_sub_idealPostSelectWell_le`,
  and `Papers.arxiv_2401_17182.HHLCircuit.norm_practicalSolutionI_sub_normalizedInvB_le`
  (`PostSelectionWell.lean`).

## Source & Attribution

- **Title**: *Detailed Error Analysis of the HHL Algorithm*
- **Author(s)**: Xinbo Li and Christopher Phillips
- **Copyright**: Copyright © 2024 Xinbo Li and Christopher Phillips (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17182 (`arXiv:2401.17182v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

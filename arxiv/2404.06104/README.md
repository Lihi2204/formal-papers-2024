# Formalization of `arXiv:2404.06104v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable Layers and Random Walks on $n$-dimensional Classes*
- **Author(s)**: Alessandro Benfenati, Alessio Marta
- **Copyright**: Copyright © 2024 Alessandro Benfenati, Alessio Marta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06104 (`arXiv:2404.06104v1`, submitted 2024-04-09); arXiv math.DG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the mathematical definitions, constructions,
propositions, corollaries, and concrete geometric witnesses in `manuscript.tex`
(`arXiv:2404.06104v1`), built inside `namespace Papers.arxiv_2404_06104` on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Formalized results cover:
- Section 2: singular Riemannian metrics, curve energy and pseudolength, null curves,
  pseudodistance and metric equivalence, regular level sets as embedded submanifolds, and smooth
  neural network pullbacks.
- Section 3: deterministic differential and combinatorial foundations (integral null curves,
  non-null step departure, Euler-step `o(δ)` asymptotics, polygonal walks, and the `2^(n*k)`
  MNIST mesh bound).
- Section 4: 2D flattening, strided convolution, average/max pooling, softmax, residual blocks,
  U-Net skip connections, recurrent networks, and LSTM cells.
- Sections 5.1–5.3 and 5.5: Dirichlet and `ae-C^1` regularity, single-neuron/monotone/piecewise-affine
  layers, `3 × 2` and generic ReLU hyperplane partitions, multi-layer ReLU ANN pieces, leaky ReLU
  hyperplanes, and jump-discontinuous activations.
- `ErrataCounterexamples.lean` and repaired theorems across the domain modules: compiling
  counterexamples and sharp repairs for seven source statement discrepancies documented under
  `## Formalization Notes` below.

Note on non-theorem material in the source: `Algorithms 1–4` in Sections 3 and 5.4 are imperative
stochastic pseudocode loops, `Montroll56` and `Regnier22` in Section 3 are literature-cited Bessel
revisit estimates, and Section 6 presents empirical PyTorch training experiments on synthetic data,
MNIST, and the Combined Cycle Power Plant dataset. In addition, `ex:relu_1` (`manuscript.tex:558`)
prints domain `ℝ^2` before using a `1 × 3` matrix on `ℝ^3 → ℝ`, which is typed naturally on `ℝ^3`.

## Section-to-Module Map

| Source section / labels | Module | Main formalizations |
| :--- | :--- | :--- |
| Root package export | [`Papers/arxiv_2404_06104.lean`](Papers/arxiv_2404_06104/) | Re-exports all 14 package modules |
| Shared architecture structures | [`Defs.lean`](Papers/arxiv_2404_06104/Defs.lean) | `IsSubmersionOnOpen`, `SmoothNet`, `SmoothLayer`, `ResidualBlock`, `RecurrentSpec`, `ReLUPiece` |
| Sec. 2.1 (`def:simplified_singular_metric`, `eq:pullback`, `def:submersion`) | [`SingularMetric.lean`](Papers/arxiv_2404_06104/SingularMetric.lean) | `ofEuclidean`, `ofMatrixFun`, `toMatrix`, `pullbackFromAmbient`, `pullbackOpens`, `isSubmersionOnOpen_iff_matrixRank` |
| Sec. 2.1 (`def:pseudolength`, `def:energy`) | [`CurvesAndEnergy.lean`](Papers/arxiv_2404_06104/CurvesAndEnergy.lean) | `reverseCurve`, `lineCurve`, `isPiecewiseContMDiffOn_reverse`, `curveEnergy_reverse`, `curveEnergy_eq_two_mul_tauCeti_energy`, `norm_sub_le_pseudoLength_ofEuclidean` |
| Sec. 2.1 (`def:pseudodistance`) | [`NullCurvesAndDistance.lean`](Papers/arxiv_2404_06104/NullCurvesAndDistance.lean) | `IsNullCurve`, `isNullCurve_iff_pseudoLength_eq_zero`, `isNullCurve_iff_curveEnergy_eq_zero`, `NullCurveEquiv`, `MetricEquiv`, `NullCurveEquiv.to_metricEquiv` |
| Sec. 2.2 (`sec:c_k`, `prop:smooth`, `prop:c_1`), Sec. 2.3 (`def:neural_netowork`, `def_layer`), Sec. 3 | [`LevelSetsAndNetworks.lean`](Papers/arxiv_2404_06104/LevelSetsAndNetworks.lean) | `critSet`, `LevelCurveEquiv`, `levelCurveEquiv_iff_nullCurveEquiv`, `isEmbeddedSubmanifold_connectedComponentIn_levelSet_of_isSubmersionOnOpen`, `SmoothNet.ofLayers`, `twoLayerWitness`, `SmoothNet.eval_eq_of_integralNullCurve`, `SmoothNet.isLittleO_eval_eulerStep_of_mem_ker`, `mnist_meshPointCount_gt` |
| Sec. 4.1 (2D flattening, strided & zero-padded conv) | [`ConvLayers.lean`](Papers/arxiv_2404_06104/ConvLayers.lean) | `flattenMatrixEquiv`, `rgbFlattenEquiv`, `conv2DEuclid`, `convLayerEuclid`, `zeroPadConvLayerEuclid`, `convLayerRGBEuclid`, `convFig_eval`, `convFig_isSubmersionOnOpen` |
| Sec. 4.1 (average/max pooling, softmax) | [`PoolingLayers.lean`](Papers/arxiv_2404_06104/PoolingLayers.lean) | `avgPool2DEuclid`, `isSubmersionOnOpen_avgPool2DEuclid`, `maxPool2D`, `maxPool2DEuclid`, `continuous_maxPool2D`, `lipschitzWith_maxPool2D`, `logSumExp`, `softmax`, `softmaxPullbackMetric` |
| Sec. 4.2 (`eq:residual_block`, `fig:residual`) | [`ResidualBlocks.lean`](Papers/arxiv_2404_06104/ResidualBlocks.lean) | `SmoothBranchChain.eval`, `dupDiag`, `prodAdd`, `ResidualBlock.eval_eq_prodDiagram`, `ResidualBlock.isSubmersionOnOpen_iff`, `ResidualBlock.isSubmersionOnOpen_of_opNorm_lt_one`, `uNetSkipConcat`, `uNetSkipAdd`, `resBlockWitness` |
| Sec. 4.3 (`def:recurrent_network`, `def:recurrent_layer`, `fig:lstm`) | [`ArchitecturesAndLSTM.lean`](Papers/arxiv_2404_06104/ArchitecturesAndLSTM.lean) | `RecurrentSpec.ofEndo`, `constEval`, `seqEval`, `recurrent_equivClasses_time_dependent`, `lstmStepEuclid`, `lstmEvalFinalEuclid`, `lstmWitness` |
| Sec. 5.1 (`subsec:continuous_1`, `ex:relu_1`, `ex:relu_2`), Sec. 5.2 (`prop:1d-monotone-funct`, `cor:same_class`, `prop:null_continuous_1`, `example:leaky_pullback`, `prop:null_continuous_2`, `prop:one_dimensional_non_smooth_layer`) | [`MonotoneNonSmooth.lean`](Papers/arxiv_2404_06104/MonotoneNonSmooth.lean) | `dirichletFun`, `IsAeC1On`, `reluExMap`, `monotone_layer_fiber_dichotomy`, `IsAdmissibleNullCurveOn`, `halfZeroAct`, `eq_of_null_halfZeroAct`, `piecewiseAffine`, `fiber_iff_isAdmissibleNullCurveOn_halfZeroAct`, `fiber_iff_isAdmissibleNullCurveOn_piecewiseAffine` |
| Sec. 5.5 (`sec:jump`) | [`JumpDiscontinuity.lean`](Papers/arxiv_2404_06104/JumpDiscontinuity.lean) | `heavisideExMap`, `heavisideExPullback_toMatrix_eq_zero`, `jumpAct`, `monotone_jumpAct`, `jumpAct_layer_fiber_classification`, `not_null_between_jumpAct_const_regions`, `jumpActLayer_partition_and_jump` |
| Sec. 5.3 (`subsec:relu_layers`, `fig:regions`, `prop:relu_equivalence_classes`) | [`ReLUNetworks.lean`](Papers/arxiv_2404_06104/ReLUNetworks.lean) | `relu32Map`, `relu32Region1`..`relu32Region7`, `relu32Pullback_toMatrix_regions`, `relu32Witness_all_regions_nonempty`, `layerArrangement`, `card_faceOfDim_layerArrangement_le`, `volume_layerNonDiffLocus`, `finrank_ker_pullback_chamber_le` |
| Sec. 5.3 (`prop:relu_network_equivalence_classes`, leaky ReLU hyperplanes) | [`MultiLayerReLUNetworks.lean`](Papers/arxiv_2404_06104/MultiLayerReLUNetworks.lean) | `reluANNPieces`, `reluANN_piece_eq_iff_nullCurveEquiv`, `reluANN_pullback_partition_and_dim`, `relu_adjacent_chambers_metricJump_threshold`, `leakyRelu`, `strictMono_leakyRelu`, `eq_of_coordwise_isAdmissibleNullCurveOn_leakyRelu` |
| Statement discrepancy counterexamples | [`ErrataCounterexamples.lean`](Papers/arxiv_2404_06104/ErrataCounterexamples.lean) | `erratum_relu_equivalence_classes_dim`, `erratum_relu_adjacent_chambers_equal_pullback_degenerate`, `erratum_monotone_prop_proof_cubic`, `erratum_leaky_relu_nonmonotone`, `erratum_residual_block_assumptions`, `erratum_relu32_pullback_V2_V6`, `erratum_jump_branch_condition`, `erratum_maxPool2D_continuous` |

## Formalization Notes

All citations below refer to `manuscript.tex` (`arXiv:2404.06104v1`,
compiled source before `\end{document}`). Every discrepancy below has a compiling Lean 4
counterexample on canonical carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2404_06104/ErrataCounterexamples.lean)
and a sharp repaired theorem in the corresponding module, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

1. **Index transposition (`m` vs. `n`) and degenerate-metric claim in `prop:relu_equivalence_classes`
   and Remark 1 item 3 (`manuscript.tex:846, 848, 851, 857`)**
   - *Note*: Proposition `prop:relu_equivalence_classes` states that for an `m × n` matrix `A`
     (intended `n × m` mapping `ℝ^m → ℝ^n`), the pullback of a (possibly degenerate) Riemannian
     metric `g` induces equivalence classes in `ℝ^m` of dimension at most `n`, and its proof writes
     that the `n` rows of `A` define at most `m` hyperplanes forming at most
     `\sum_{i=0}^m \binom{n}{i}` polytopes. In fact, a map `ℝ^m → ℝ^n` corresponds to an `n × m`
     matrix whose `n` rows determine at most `n` hyperplanes in `ℝ^m` and at most
     `\sum_{k=0}^m \binom{n}{k}` full-dimensional regions (Buck's theorem), and the equivalence
     classes (e.g. the all-inactive open chamber where `Λ ≡ 0`) can have dimension up to `m`, which
     exceeds `n` whenever `m > n`. Separately, lines 846 and 857 state that no weight matrix can
     give the same pullback metric in two adjacent polytopes; when `g` is allowed to be degenerate
     on `ℝ^n`, a degenerate metric such as `diag(0, 1)` on `ℝ²` yields identical pullback matrices
     across adjacent chambers even for `L = I₂`.
   - *Counterexamples*: `erratum_relu_equivalence_classes_dim` (constructing the full-rank
     surjective `1 × 3` layer `erratumRelu31Layer` on `ℝ³ → ℝ¹` whose inactive open chamber has
     pullback kernel dimension `3 > 1 = n`, and noting that `relu32WitnessA` from `fig:regions` has
     `3 > 2` rows) and `erratum_relu_adjacent_chambers_equal_pullback_degenerate` (constructing
     `degenerateDiag01Metric` on `ℝ²` with `L = I₂`, giving identical pullback matrices `diag(0, 1)`
     in adjacent chambers sharing `(0, 1)`).
   - *Repaired statements*: `card_faceOfDim_layerArrangement_le` and
     `finrank_ker_pullback_chamber_le` in [`ReLUNetworks.lean`](Papers/arxiv_2404_06104/ReLUNetworks.lean), and
     `relu_adjacent_chambers_metricJump_threshold` and `reluANN_pullback_partition_and_dim` in
     [`MultiLayerReLUNetworks.lean`](Papers/arxiv_2404_06104/MultiLayerReLUNetworks.lean).

2. **Isolated zero-derivative point in the proof of `prop:1d-monotone-funct`
   (`manuscript.tex:588–593`)**
   - *Note*: The proof of `prop:1d-monotone-funct` argues that if `σ'(Ap) = 0`, monotonicity and
     continuity of `σ` entail a neighborhood of `y = Ap` on which `σ'` vanishes identically, making
     the equivalence class `n`-dimensional. An isolated inflection point with zero derivative violates
     this deduction: `σ(x) = x^3` is smooth and strictly monotone, satisfies `σ'(0) = 0`, yet has
     `σ'(y) ≠ 0` on every punctured neighborhood of `0`, and its fiber for `A(x) = x₀` on `ℝ²` is
     the `(n - 1)`-dimensional hyperplane `Ker(A)` rather than an `n`-dimensional open set. Moreover,
     `A ≠ 0` is required for `(n - 1)`-dimensional fibers.
   - *Counterexample*: `erratum_monotone_prop_proof_cubic`.
   - *Repaired statements*: `monotone_fiber_structure` and `monotone_layer_fiber_dichotomy` in
     [`MonotoneNonSmooth.lean`](Papers/arxiv_2404_06104/MonotoneNonSmooth.lean) (establishing, for `A ≠ 0` and continuous
     monotone/antitone `σ`, the closed dichotomy between `(n - 1)`-dimensional affine translates
     `p +ᵥ Ker(A)` and fibers containing a nonempty `n`-dimensional open ball).

3. **Sign of the negative slope in `example:leaky_pullback` and Section 6.1
   (`manuscript.tex:634–638, 1031–1035, 1060–1065`)**
   - *Note*: Both `example:leaky_pullback` (`σ(x) = -0.1x` for `x < 0`) and the leaky ReLU
     examples in Section 6.1 (`σ(x) = -0.01x` for `x < 0`) write a negative slope on `x < 0`. With
     a negative slope, `σ` is neither monotone nor antitone, so it violates the hypotheses of
     `prop:1d-monotone-funct` and `prop:null_continuous_2`: distinct points in opposite halfspaces
     can share the same output value while belonging to disconnected components of the level set
     and having distinct pullback matrices.
   - *Counterexample*: `erratum_leaky_relu_nonmonotone` (showing `leakyReluEx` and
     `leakyRelu (-0.01)` are neither monotone nor antitone, that `(-10, 0, 0)` and `(1, 0, 0)` both
     map to `1` under `leakyReluEx ∘ leakyExLinear` with no continuous path in the fiber `f = 1`
     joining them, and that `toMatrix leakyExPullbackNeg` and `toMatrix leakyExPullbackPos` differ).
   - *Repaired statements*: `strictMono_leakyRelu` (requiring positive negative-branch slope `0 < c`)
     and `eq_of_coordwise_isAdmissibleNullCurveOn_leakyRelu` (requiring only `c ≠ 0` to block
     admissible null curves crossing `0`) in
     [`MultiLayerReLUNetworks.lean`](Papers/arxiv_2404_06104/MultiLayerReLUNetworks.lean), together with
     `fiber_iff_isAdmissibleNullCurveOn_piecewiseAffine` in
     [`MonotoneNonSmooth.lean`](Papers/arxiv_2404_06104/MonotoneNonSmooth.lean).

4. **Residual-block submersion and surjectivity assumptions in Section 4.2 (`eq:residual_block`,
   `manuscript.tex:461–470`)**
   - *Note*: Line 470 states that `C^1` residual blocks `M₀ → M₀ × M₀ → ... → M₀` satisfy all
     assumptions of Section 2 (including Assumption 2: each arrow is a `C^1` submersion and
     surjective). However, the duplication map `(Id, Id) : E₀ → E₀ × E₀` is neither a submersion
     nor surjective whenever `dim E₀ > 0`; furthermore, even if the branch maps `Λ_j` are `C^∞`
     surjective submersions (e.g. `Λ(x) = -x` on `ℝ`), the residual sum `x ↦ Λ(x) + x` can be
     identically zero and fail both submersion and surjectivity.
   - *Counterexample*: `erratum_residual_block_assumptions` (proving `dupDiag : ℝ → ℝ × ℝ` is
     neither a submersion nor surjective, and `erratumNegIdResBlock` with branch `x ↦ -x`
     satisfies Assumptions 1–2 on the branch yet yields `eval = 0`, which is neither a submersion
     nor surjective).
   - *Repaired statements*: `ResidualBlock.prodAdd_prodChain_dupDiag`,
     `ResidualBlock.eval_eq_prodDiagram`, `ResidualBlock.isSubmersionOnOpen_iff`, and
     `ResidualBlock.isSubmersionOnOpen_of_opNorm_lt_one` (`‖Df_x‖ < 1` in finite dimensions) in
     [`ResidualBlocks.lean`](Papers/arxiv_2404_06104/ResidualBlocks.lean).

5. **Pullback metric matrices `h(V₂)` and `h(V₆)` in Section 5.3 (`manuscript.tex:808–812,
   834–838`)**
   - *Note*: Using the correct chamber Jacobians `JΛ(V₂)` and `JΛ(V₆)` printed at lines
     754–759 and 783–788, the Gram matrices `h(V_k) = JΛ(V_k)ᵀ JΛ(V_k)` have column-wise dot
     products and sums of squares. Lines 808–812 and 834–838 print the true column-dot-product
     off-diagonal entries (`a₂₁ a₂₂ + a₃₁ a₃₂` in `h(V₂)` and `a₁₁ a₁₂ + a₂₁ a₂₂` in `h(V₆)`),
     but print row-wise sums of squares on the diagonal:
     `h(V₂)` has `a₂₁² + a₂₂²` and `a₃₁² + a₃₂²` on the diagonal (instead of `a₂₁² + a₃₁²` and
     `a₂₂² + a₃₂²`), and `h(V₆)` has `a₁₁² + a₁₂²` and `a₂₁² + a₂₂²` on the diagonal (instead of
     `a₁₁² + a₂₁²` and `a₁₂² + a₂₂²`).
   - *Counterexample*: `erratum_relu32_pullback_V2_V6` (with full-rank `3 × 2` matrix `A₀` and bias
     `b₀` witnessing nonempty chambers `V₂` and `V₆` whose true pullback matrices disagree with
     `paperPrintedHV2` and `paperPrintedHV6`).
   - *Repaired statements*: `relu32Pullback_toMatrix` and `relu32Pullback_toMatrix_regions` in
     [`ReLUNetworks.lean`](Papers/arxiv_2404_06104/ReLUNetworks.lean).

6. **Repeated third branch condition (`x < a`) in `sec:jump` (`manuscript.tex:949–956`)**
   - *Note*: In the three-piece jump-discontinuous activation formula on line 953, the third branch
     (`β`) repeats `x < a` instead of `x > b` (contradicting the first branch `α` when `α ≠ β` and
     leaving `x > b` unspecified).
   - *Counterexample*: `erratum_jump_branch_condition` (proving no function `σ : ℝ → ℝ` satisfies
     the literal specification for `α = 0, β = 1`, while the repaired `jumpAct 0 1 0 1 id` is
     monotone and assumes `0`, `1/2`, and `1` on the three regions).
   - *Repaired statements*: `jumpAct`, `monotone_jumpAct`, `jumpAct_layer_fiber_classification`,
     and `not_null_between_jumpAct_const_regions` in
     [`JumpDiscontinuity.lean`](Papers/arxiv_2404_06104/JumpDiscontinuity.lean).

7. **Continuity of 2D max pooling in `remark:pooling` (`manuscript.tex:441`)**
   - *Note*: Remark `remark:pooling` asserts that max pooling layers *"are not even continuous"*. In
     fact, 2D max pooling over finite non-empty windows is globally Lipschitz continuous (hence
     continuous everywhere), although it fails Fréchet differentiability along tie loci such as at
     `0`.
   - *Counterexample*: `erratum_maxPool2D_continuous` (instantiating `2 × 2 → 1 × 1` `maxPool2D`
     and `maxPool2DEuclid`, proving continuity and `LipschitzWith 1` alongside non-differentiability
     at `0`).
   - *Repaired statements*: `continuous_maxPool2D`, `lipschitzWith_maxPool2D`,
     `lipschitzWith_maxPool2DEuclid`, and `continuous_maxPool2DEuclid` in
     [`PoolingLayers.lean`](Papers/arxiv_2404_06104/PoolingLayers.lean).

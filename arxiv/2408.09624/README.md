# Attention is a smoothed cubic spline (`arXiv:2408.09624v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zehua Lai, Lek-Heng Lim, and Yucong Liu, *"Attention is a smoothed cubic spline"* (`arXiv:2408.09624v1`).

## Source & Attribution

- **Title**: *Attention is a smoothed cubic spline*
- **Author(s)**: Zehua Lai, Lek-Heng Lim, Yucong Liu
- **Copyright**: Copyright © 2024 Zehua Lai, Lek-Heng Lim, Yucong Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09624 (`arXiv:2408.09624v1`); arXiv cs.AI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries in Sections 2–4 of `arXiv:2408.09624v1` are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Unconditional results**:
  - Columnwise `SoftMax`, masked `SoftMax`, `ReLU`, masked `ReLU`, affine `Q, K, V` projections, single- and multi-head attention, masked attention, encoder–decoder attention, ReLU encoders, ReLU decoders, ReLU encoder–decoder stacks, residual connections, and autoregressivity / partial autoregressivity properties (Section 2).
  - Semialgebraic partitions and degree-`k` semialgebraic splines, algebraic and composition closure, the Henriksen–Isbell max-definable polynomial normal form, and unconditional realization of degree-`1` semialgebraic splines as max-min affine polynomials (Section 3).
  - Equivalence between ReLU feed-forward neural networks and degree-`1` semialgebraic splines with logarithmic depth bound `⌈log₂(n + 1)⌉ + 1`, proved via Ovchinnikov's lattice representation theorem and `(n + 1)`-ary lattice reduction (`thm:relulinear`, Section 4.1).
  - Spline degree bounds under composition and matrix multiplication (`lem:comp`) and exact spline degree bounds for all ReLU transformer components (`thm:main1` `(i)`–`(ix)`, Section 4.1): attention, masked attention, encoder–decoder attention, encoder blocks, and decoder blocks are cubic splines (degree `3`); encoder–decoder blocks are quintic splines (degree `5`); `t`-layer encoders and decoders have degree `3^t`; `(s + t)`-layer encoder–decoder stacks have degree `3^(t + s) + 3^t - 3^s`; and residual connections preserve spline degrees.
  - Veronese map composition containment (`lem:comp1`) and equivalence between the Pierce–Birkhoff conjecture and linear-spline-over-Veronese representation (`lem:PB`, Section 4.2).
  - Explicit architectural constructions realizing the quadratic and `t`-fold iterated quadratic Veronese maps as `(2t)`-layer ReLU encoders and decoders (`lem:main2`) and one-hidden-layer (and multi-layer) ReLU neural networks as ReLU encoder and decoder blocks (`lem:1layer`), yielding unconditional realization of all max-definable (and autoregressive max-definable) matrix functions by finite-depth ReLU encoders (and decoders) with one-hidden-layer feed-forward networks (`thm:main2`, `cor:auto`, Section 4.3).
- **Conditional results (assuming the open Pierce–Birkhoff conjecture)**:
  - Realization of arbitrary degree-`k` matrix splines (`thm:main2`) and autoregressive degree-`k` matrix splines (`cor:auto`) by finite-depth ReLU encoders and decoders with one-hidden-layer feed-forward networks, as well as the four-way equivalence corollary (`(i)`–`(iv)`), are proved conditionally on the open Pierce–Birkhoff conjecture (`NumericalAnalysis.PierceBirkhoffConjecture`, `conj:PB`), matching the source paper.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| §2 Transformer architecture & autoregressivity | `Papers/arxiv_2408_09624/TransformerDefs.lean` | `softMaxVec`, `softMaxMat`, `maskedSoftMaxMat`, `reluMat`, `maskedReluMat`, `AttentionHead`, `MultiHeadAttention`, `EncDecAttentionHead`, `MultiHeadEncDecAttention`, `ReluEncoder`, `ReluDecoder`, `ReluEncDecStack`, `ReluTransformer`, `IsAutoregressive`, `IsPartiallyAutoregressive` |
| §3 Semialgebraic partitions & splines (`def:par`, `def:spline`) | `PaperLib/NumericalAnalysis/Approximation/SemialgebraicSpline.lean` | `NumericalAnalysis.semialgSignCell`, `NumericalAnalysis.IsSemialgebraicSpline`, `IsSemialgebraicSpline.{add, mul, max, min, comp, of_totalDegree_le}` |
| §3 Pierce–Birkhoff conjecture & max-definable polynomials | `PaperLib/NumericalAnalysis/Approximation/PierceBirkhoff.lean` | `NumericalAnalysis.IsMaxDefinablePoly`, `NumericalAnalysis.IsMaxMinPoly`, `NumericalAnalysis.PierceBirkhoffConjecture`, `NumericalAnalysis.isSemialgebraicSpline_one_exists_max_min_linear` |
| §4.1 Lattice reduction & ReLU networks as degree-`1` splines | `Papers/arxiv_2408_09624/LatticeReduction.lean`, `Papers/arxiv_2408_09624/ReluLinearSplines.lean` | `IsLinCombSmallMax`, `isSemialgebraicSpline_one_isLinCombSmallMax`, `reluANN_isSemialgebraicSpline`, `isSemialgebraicSpline_one_exists_reluANN`, `isSemialgebraicSpline_one_iff_exists_reluANN` |
| §4.1 Transformer components as splines | `Papers/arxiv_2408_09624/TransformersAreSplines.lean` | `IsMatrixSpline`, `IsBiMatrixSpline`, `IsParamMatrixSpline`, `IsMatrixSpline.{comp, mul}`, `thm1_attention`, `thm1_maskedAttention`, `thm1_encDecAttention`, `thm1_encoderBlock`, `thm1_decoderBlock`, `thm1_encDecBlock`, `thm1_encoder`, `thm1_decoder`, `thm1_transformer` |
| §4.2 Veronese map & Pierce–Birkhoff | `Papers/arxiv_2408_09624/VeroneseAndPB.lean` | `MonomialExp`, `veroneseOn`, `veronese`, `veroneseMat`, `iterQuadVeronese`, `veronese_comp_coord`, `pierceBirkhoff_iff_veronese`, `pierceBirkhoff_matrix_iff_veronese` |
| §4.3 One-layer & multi-layer networks as encoder/decoder blocks | `Papers/arxiv_2408_09624/OneLayerBlocks.lean` | `oneLayerLinearNN`, `entrySelectorHead`, `constOneSelectorHead`, `quadReluSelectorHead`, `oneLayerNN_is_encoderBlock`, `oneLayerNN_is_decoderBlock`, `ann_is_encoder`, `ann_is_decoder` |
| §4.3 Quadratic & iterated Veronese encoders/decoders | `Papers/arxiv_2408_09624/TransformerConstructions.lean` | `quadVeroneseMat`, `causalQuadVeroneseMat`, `quadVeronese_is_twoLayerEncoder`, `quadVeronese_is_twoLayerDecoder`, `iterQuadVeroneseMat`, `causalIterQuadVeroneseMat`, `iterQuadVeronese_is_encoder`, `iterQuadVeronese_is_decoder` |
| §4.3 Splines as transformers & 4-way equivalence | `Papers/arxiv_2408_09624/SplinesAreTransformers.lean` | `IsMatrixMaxDefinable`, `thm2_maxDefinable_is_encoder`, `thm2_spline_is_encoder_of_pierceBirkhoff`, `cor_equivalence_of_pierceBirkhoff`, `cor_auto_maxDefinable_is_decoder`, `cor_auto_spline_is_decoder_of_pierceBirkhoff` |

## Module Overview

- **`Papers/arxiv_2408_09624.lean`**: Root entry point re-exporting all paper modules in `namespace Papers.arxiv_2408_09624`.
- **`Papers/arxiv_2408_09624/TransformerDefs.lean`**: Formalizes Section 2: columnwise `SoftMax`, causal masked `SoftMax`, `ReLU`, masked `ReLU`, affine `Q, K, V` projections, single- and multi-head attention, masked attention, encoder–decoder attention, ReLU encoder/decoder/encoder–decoder blocks and multi-layer architectures, residual connections, and autoregressivity / partial autoregressivity theorems.
- **`Papers/arxiv_2408_09624/LatticeReduction.lean`**: Proves the finite-set infimum/supremum alternating-sum identities and Carathéodory/Radon `(n + 1)`-ary lattice reduction showing every piecewise affine function on `ℝ^n` is a linear combination of maxima of at most `n + 1` affine functions.
- **`Papers/arxiv_2408_09624/ReluLinearSplines.lean`**: Formalizes Theorem `thm:relulinear` (Arora–Basu–Mianjy–Mukherjee), proving both directions of the equivalence between ReLU neural networks and degree-`1` semialgebraic splines along with the explicit depth bound `Nat.clog 2 (n + 1) + 1`.
- **`Papers/arxiv_2408_09624/TransformersAreSplines.lean`**: Formalizes Lemma `lem:comp` (matrix spline composition and product degree rules) and all nine items `(i)`–`(ix)` of Theorem `thm:main1`, together with residual-connection variants.
- **`Papers/arxiv_2408_09624/VeroneseAndPB.lean`**: Formalizes the degree-`k` Veronese map `v_k`, iterated quadratic Veronese maps `v_2^[t]`, composition containment (`lem:comp1`), and the equivalence between `PierceBirkhoffConjecture` and `ℓ ∘ v_k` representation (`lem:PB`).
- **`Papers/arxiv_2408_09624/OneLayerBlocks.lean`**: Constructs explicit multi-head ReLU attention selector heads and one-hidden-layer feed-forward networks realizing arbitrary one-hidden-layer (and multi-layer) neural networks (`lem:1layer`) as ReLU encoders and decoders.
- **`Papers/arxiv_2408_09624/TransformerConstructions.lean`**: Realizes quadratic and `t`-fold iterated quadratic Veronese maps (`lem:main2`) as `(2t)`-layer ReLU encoders and decoders with one-hidden-layer feed-forward networks.
- **`Papers/arxiv_2408_09624/SplinesAreTransformers.lean`**: Combines the Veronese factorization with the architectural constructions to prove Theorem `thm:main2`, the four-way equivalence Corollary `(i)`–`(iv)`, and Corollary `cor:auto`.

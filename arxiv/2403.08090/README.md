# Controllability on Landmark Manifolds for Shapes and Neural ODEs (`arXiv:2403.08090`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Erlend Grong and Sylvie Vega-Molino, *Controllability on landmark manifolds
for shapes and neural ODEs* (`arXiv:2403.08090`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Source checked: `main.tex` (`arXiv:2403.08090`, DOI
`10.1007/s00498-026-00435-1`, published 2026).

All theorem and lemma statements in `arXiv:2403.08090` hold verbatim as stated. Four intermediate
steps in the proofs contain computational or construction discrepancies; each is documented below
together with a compiling counterexample and the corrected derivation used in the formalization.

### 1. Coefficient in the Holomorphic Bracket `[iz ∂, iz^3 ∂]` (Proof of Theorem 3.3)

- **Source location**: `main.tex`, line 383 (proof of `\label{th:main2}`).
- **Note**: The proof displays `[i z ∂, i z^3 ∂] = -z^3 ∂`. Computing directly gives
  $$(i z)(3 i z^2) - (i z^3)(i) = -3 z^3 + z^3 = -2 z^3,$$
  so the exact bracket is `-2 z^3 ∂`, differing from the displayed expression by a factor of `2`.
- **Compiling counterexample**: `Papers.arxiv_2403_08090.erratum_dimTwo_holoBracket_ne` (at
  `z = 1`, yielding `-2 ≠ -1`) and `Papers.arxiv_2403_08090.erratum_dimTwo_mlieBracket_ne`
  (`VectorField.mlieBracket ... (vfTwoX1 1) (vfTwoX1 3) ≠ (-1 : ℝ) • vfTwoX0 3` on
  `EuclideanSpace ℝ (Fin 2)`).
- **Corrected derivation**: `Papers.arxiv_2403_08090.holoBracket_iz_iz3` proves
  `[i z ∂, i z^3 ∂] = -2 z^3 ∂`, and `inBracketClosure_vfTwo_pair` rescales by `-1 / 2` to obtain
  `z^3 ∂` and complete the proof of Theorem 3.3 unchanged.

### 2. Homogeneity and Vector-Product Construction in the Separating Polynomial (Proof of Lemma 4.2)

- **Source location**: `main.tex`, lines 463–464 (proof of
  `\label{lemma:polynomials}`).
- **Note**: The proof defines `p_{i, \mathbf{y}}(x) = \prod_{i_2 \neq i} (x - y_{i_2})` for
  `x, y_{i_2} \in \mathbb{R}^d` and describes `p_{i, \mathbf{y}}` as a homogeneous polynomial of
  degree `n - 1`. In dimension `d \ge 2`, `x - y_{i_2}` is a vector rather than a real scalar, and
  moreover no homogeneous polynomial of degree `n - 1` can separate collinear distinct landmarks
  (for instance, `x_0 = (1, 0)` and `x_1 = (2, 0)` in `\mathbb{R}^2` satisfy `p(x_1) = 2 p(x_0)` for
  every homogeneous degree-1 polynomial `p`). The statement of Lemma 4.2 itself (line 437) only
  requires polynomials of degree `n - 1` without homogeneity and holds verbatim.
- **Compiling counterexample**:
  `Papers.arxiv_2403_08090.erratum_polynomials_proof_homogeneous_impossible` exhibits the distinct
  configuration `x_0 = (1, 0), x_1 = (2, 0)` in `LM^2(\mathbb{R}^2)` and proves that every
  homogeneous degree-1 polynomial vanishing at `x_1` also vanishes at `x_0`.
- **Corrected derivation**: `Papers.arxiv_2403_08090.isBracketGeneratingFamily_of_poly_degree_eq`
  chooses for each `i_2 \neq i` a coordinate `k(i_2) \in \mathrm{Fin}\, d` with
  `x_i^{k(i_2)} \neq x_{i_2}^{k(i_2)}` and forms the scalar inhomogeneous polynomial
  `p(x) = \prod_{i_2 \neq i} (x^{k(i_2)} - x_{i_2}^{k(i_2)})` of exact total degree `n - 1`, which
  vanishes at every `x_{i_2}` (`i_2 \neq i`) and is nonzero at `x_i`.

### 3. Extra Term at `d = 3` in the Degree-One Bracket Identity (Proof of Theorem 4.1)

- **Source location**: `main.tex`, line 489 (proof of `\label{th:Higher}`).
- **Note**: Assuming `d > 2`, the proof writes
  $$[x^{j+1} \partial_{j+1} + x^j \partial_{j+2},\; x^{j+2} \partial_{j+1} + x^j \partial_{j+3}]
    = (x^j - x^{j+2}) \partial_{j+1}.$$
  While this identity holds for `d \ge 4`, in dimension `d = 3` the cyclic index satisfies
  `j + 3 \equiv j \pmod{3}`, so the cross term `[x^j \partial_{j+2}, x^j \partial_j]` contributes an
  additional nonzero term `-x^j \partial_{j+2}`.
- **Compiling counterexample**: `Papers.arxiv_2403_08090.erratum_higherDim_deg1_d3_eq` computes
  the exact bracket for `d = 3`, `j = 0` as `(x^0 - x^2) \partial_1 - x^0 \partial_2`, and
  `Papers.arxiv_2403_08090.erratum_higherDim_deg1_d3_ne` refutes the displayed equality on
  `EuclideanSpace ℝ (Fin 3)` by evaluating at `e_0`.
- **Corrected derivation**: `Papers.arxiv_2403_08090.HigherDim` (`inAlg_deg1_succ`) extracts
  `x^j \partial_{j+1}` uniformly for all `d \ge 3` directly from the identity
  `[\partial_r, [\partial_r, Y]] = 2 \sum_k x^k \partial_{k+1} + 4 x^r \partial_{r+1}` by taking
  the linear combination `T_j - \frac{2}{2d + 4} \sum_{r=1}^d T_r = 4 x^j \partial_{j+1}`.

### 4. Triple-Adjoint and Cancellation Coefficients (Proof of Theorem 4.1)

- **Source location**: `main.tex`, lines 531 and 535 (proof of
  `\label{th:Higher}`).
- **Note**: The proof states
  $$[x^{j+1}\partial_j, [x^{j+1}\partial_j, [x^{j+1}\partial_j, Y]]]
    = 6(x^{j+1})^3 \partial_{j+1} - 16(x^{j+1})^2 x^j \partial_j$$
  and cancels the second term by adding `8 [(x^{j+1})^2 \partial_j, (x^j)^2 \partial_j]`. Expanding
  the three nested brackets exactly yields `-18 (x^{j+1})^2 x^j \partial_j` rather than `-16`
  (every `d \ge 3`), so cancelling it with `[(x^{j+1})^2 \partial_j, (x^j)^2 \partial_j] = 2 (x^{j+1})^2 x^j \partial_j`
  requires coefficient `+9` rather than `+8`.
- **Compiling counterexamples**: `Papers.arxiv_2403_08090.erratum_higherDim_ad3_coeff_ne` and
  `Papers.arxiv_2403_08090.erratum_higherDim_ad3_cancel_ne` refute lines 531 and 535 for every
  `d \ge 3` and every `j \in \mathrm{Fin}\, d`.
- **Corrected derivation**: `Papers.arxiv_2403_08090.polyBracket_ad3_higherY` proves the exact
  triple-adjoint identity with coefficient `-18`, and `inAlg_deg3` cancels the error term using
  `+9 [(x^{j+1})^2 \partial_j, (x^j)^2 \partial_j]` to obtain `6 (x^{j+1})^3 \partial_{j+1}` and
  complete the proof of Theorem 4.1 unchanged.

## Source & Attribution

- **Title**: *Controllability on landmark manifolds for shapes and neural ODEs*
- **Author(s)**: Erlend Grong, Sylvie Vega-Molino
- **Copyright**: Copyright © 2026 Erlend Grong, Sylvie Vega-Molino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08090 (`arXiv:2403.08090v3`); DOI: https://doi.org/10.1007/s00498-026-00435-1; Mathematics of Control, Signals, and Systems
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical results in `main.tex` are formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or
unproved pillars. In particular, the Chow–Rashevsky controllability theorem and Sussmann /
Agrachev–Sachkov flow-orbit accessibility theorem are proved in full from smooth
manifold ODE flows in `PaperLib.Geometry.SubRiemannian.ChowRashevsky` (without assuming
completeness of the generating flows, since cubic polynomial vector fields on $\mathbb{R}^d$ can
blow up in finite time).

All theorem and lemma statements in `main.tex` hold as stated. Four minor discrepancies in
intermediate proof computations are documented with compiling counterexamples and corrected
derivations in `## Formalization Notes`.

## Section-to-Module Mapping

All paper-specific declarations live in `namespace Papers.arxiv_2403_08090` and are re-exported
from `Papers.arxiv_2403_08090`.

| Paper section / result | Module | Key declarations |
|:--- |:--- |:--- |
| Section 2.1: Chow–Rashevsky & flow orbits (Theorem 2.1) | `PaperLib.Geometry.SubRiemannian.ChowRashevsky` | `Manifold.InBracketClosure`, `Manifold.IsBracketGenerating`, `Manifold.chow_rashevsky`, `Manifold.horizontalOrbit_eq_flowOrbit_of_span`, `Manifold.flowOrbit_eq_connectedComponent`, `Manifold.exists_alternatingFlowValid_evalAlternatingFlow_eq` |
| Section 2.1–2.2: Landmark manifold, diagonal lift, Lie homomorphism (Lemma 2.2), simultaneous flows | `Papers.arxiv_2403_08090.Landmark` | `LandmarkManifold`, `connectedSpace_landmarkManifold`, `orderedLandmarkManifold`, `SameRelativeOrder`, `mem_connectedComponent_landmarkManifold_real_iff`, `liftVectorField`, `mlieBracket_liftVectorField`, `landmarkPartial`, `flowOf_liftVectorFieldOn_apply`, `PaperAlternatingFlowValid`, `evalPaperAlternatingFlow`, `mlieBracket_evalPolyVF` |
| Section 3.1: Dimension $d = 1$ controllability (Theorem 3.1) and bounded `tanh` generators (Remark 3.2) | `Papers.arxiv_2403_08090.LowDim` | `vfOneX₀`, `vfOneX₃`, `inBracketClosure_vfOneMonomial`, `controllability_dimOne_ordered`, `flowOrbit_dimOne_ordered`, `controllability_dimOne_sameRelativeOrder`, `alternatingFlow_dimOne_sameRelativeOrder`, `vfOneTanh`, `abs_vfOneTanh_lt_one`, `controllability_dimOne_tanh_ordered` |
| Section 3.2: Dimension $d = 2$ controllability (Theorem 3.3) and holomorphic isomorphism $\mathscr{F}$ (Lemma 3.4, unlabelled) | `Papers.arxiv_2403_08090.LowDim` | `planeToComplex`, `scrF`, `holoBracket`, `scrF_mlieBracket`, `vfTwoX0`, `vfTwoX1`, `polyTwoX13`, `isHomogeneous_polyTwoX13`, `complexMatToRealBlock`, `isBracketGeneratingFamily_dimTwo`, `controllability_dimTwo`, `flowOrbit_dimTwo`, `alternatingFlow_dimTwo` |
| Section 4: Polynomial spanning criterion (Lemma 4.2) and dimension $d \ge 3$ controllability (Theorem 4.1) | `Papers.arxiv_2403_08090.HigherDim` | `polyCoordVF`, `isBracketGeneratingFamily_of_poly_degree_eq`, `isBracketGenerating_of_poly_degree_eq`, `polyHigherX`, `polyHigherY`, `vfHigherX`, `vfHigherY`, `isHomogeneous_polyHigherY`, `polyBracket_ad3_higherY`, `inPolyBracketClosure_polyCoordVF`, `isBracketGeneratingFamily_higherDim`, `controllability_higherDim`, `flowOrbit_higherDim`, `alternatingFlow_higherDim` |
| Section 1: Main theorem (Theorem 1.1), local open-set controllability, $d = 1$ sharpness, proof-step counterexamples, non-vacuity | `Papers.arxiv_2403_08090.MainTheorem` | `mainPolyX`, `mainPolyY`, `mainVFX`, `mainVFY`, `main_theorem_of_one_lt`, `main_theorem_dimOne`, `controllability_mainVF_of_one_lt`, `controllability_mainVF_open`, `not_alternatingFlow_dimOne_of_not_sameRelativeOrder`, `nonVacuity_dimOne_ordered_pair`, `nonVacuity_dimTwo_three_landmarks`, `nonVacuity_dimThree_three_landmarks` |

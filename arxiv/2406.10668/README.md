# Boundedness of Hausdorff-Type Operators on Sobolev Spaces (`arXiv:2406.10668v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Omitted Transpose Jacobian Matrix in the Gradient Formula of Theorem 5

- **Location**: `arXiv:2406.10668v1`, Section 2, Theorem 5, unnumbered vector gradient display immediately following the partial-derivative chain-rule identity:
  $$\nabla \mathcal{H}_{\mu,\Phi,A}f(x) = \int_T \Phi(u) \nabla f(A(u)(x))\,d\mu(u).$$
- **Note**: In the displayed chain-rule equation of Theorem 5(ii), the author states the identity for partial derivatives
  $$\frac{\partial}{\partial x_j} \mathcal{H}_{\mu,\Phi,A}f(x) = \int_T \Phi(u) \sum_{k=1}^n \frac{\partial f(A(u)(x))}{\partial y_k} \frac{\partial a_k(u)}{\partial x_j}\,d\mu(u),$$
  which is accurate (and used in the proof of Theorem 5(ii)). However, the unnumbered vector display immediately following it omits the transpose Jacobian matrix $(dA(u)(x))^{\mathsf{T}} = (\partial a_k(u)/\partial x_j)_{j,k=1}^n$. Whenever $A(u)(x) = V_u x + b_u$ has $V_u \neq I$, the right-hand side $\int_T \Phi(u) \nabla f(A(u)(x))\,d\mu(u)$ lacks the orthogonal factor $V_u^{\mathsf{T}}$.
- **Counterexample**: Formalized in [`Papers.arxiv_2406_10668.erratum_gradient_counterexample`](Papers/arxiv_2406_10668/ApplicationsAndNecessity.lean). Take $n = 1$, $\Omega = \mathbb{R}$, $T = \{*\}$, $\mu = \delta_*$, $\Phi(*) = 1$, $A(*)(x) = -x$, and $f(y) = e^{-y^2} \in W^{1,2}(\mathbb{R})$. At $x = 1$,
  $$\frac{d}{dx}(f \circ A)(1) = \left.\frac{d}{dx} e^{-x^2}\right|_{x=1} = -2e^{-1},$$
  whereas
  $$f'(A(1)) = f'(-1) = 2e^{-1} \neq -2e^{-1}.$$
- **Formalization**: Retain the transpose Jacobian $(dA(u)(x))^{\mathsf{T}}$ in the gradient formula, i.e.
  $$\left(\nabla \mathcal{H}_{\mu,\Phi,A}f(x)\right)_j = \int_T \Phi(u) \sum_{k=1}^n \frac{\partial f}{\partial y_k}(A(u)(x))\,\frac{\partial a_k(u)}{\partial x_j}\,d\mu(u),$$
  formalized in [`Papers.arxiv_2406_10668.partialDeriv_hausdorffW1pOp_ae`](Papers/arxiv_2406_10668/SobolevBoundedness.lean) and [`Papers.arxiv_2406_10668.gradient_hausdorffW1pOp_ae`](Papers/arxiv_2406_10668/SobolevBoundedness.lean).

### 2. Sharp Hypotheses for Pointwise Bochner Evaluation in Lemma 2

- **Location**: `arXiv:2406.10668v1`, Section 2, Lemma 2 (citing `[JMAA, Lemma 2]`).
- **Note**: The abstract statement of Lemma 2 assumes only that $\mathcal{F}(\Omega)$ is a Banach space of $\nu$-measurable functions satisfying the Riesz-subsequence property (a), without joint measurability of $F$ or a local integrability / continuous-evaluation compatibility. Without joint measurability of $F$, even $\mathcal{F} = L^2([0,1])$ is subject to non-measurable pathologies (under CH, the indicator $F = \mathbf{1}_S$ of a Sierpiński set satisfies $F(u, \cdot) = 0$ a.e. for every $u$, giving $(B)\int F = 0$, whereas $\int F(u, x)\,d\mu(u) = 1$ everywhere). Moreover, even when $F$ is jointly measurable—for instance on $T = \mathbb{N}_{\ge 2}$ with counting measure and $\Omega = [0,1]$ with Lebesgue measure $\nu$—taking $\mathcal{F}$ to be the $\ell^1$-normed space $\{\sum_{k\ge 2} c_k X_k : (c_k) \in \ell^1\}$ of i.i.d. symmetric Cauchy random variables $(X_k)$ satisfies (a) (convergence in $\ell^1$ implies convergence in $\nu$-measure and hence $\nu$-a.e. along a subsequence), yet $F(k, x) = (k \log^2 k)^{-1} X_k(x)$ is Bochner integrable in $\mathcal{F}$ while $\sum_{k\ge 2} |F(k, x)| = +\infty$ for $\nu$-a.e. $x$, so $F(\cdot, x)$ is not Lebesgue integrable $\nu$-a.e.
- **Formalization**: [`Papers/arxiv_2406_10668/BochnerAndLp.lean`](Papers/arxiv_2406_10668/BochnerAndLp.lean) formalizes Lemma 2 under the sharp concrete hypotheses covering all applications in the paper and standard analysis: [`bochner_integral_Lp_apply_ae`](Papers/arxiv_2406_10668/BochnerAndLp.lean) ($L^p(\Omega', \nu)$ for $1 \le p < \infty$), [`bochner_integral_banach_function_space_ae`](Papers/arxiv_2406_10668/BochnerAndLp.lean) (Banach spaces continuously embedded into $L^p(\Omega', \nu)$), [`bochner_integral_banach_function_space_loc_ae`](Papers/arxiv_2406_10668/BochnerAndLp.lean) (Banach spaces continuously embedded locally into $L^{p_k}(E_k, \nu)$ along a countable measurable cover), and [`bochner_integral_pointwise_banach_space_ae`](Papers/arxiv_2406_10668/BochnerAndLp.lean) (Banach spaces with continuous point evaluations).

## Source & Attribution

- **Title**: *On boundedness of Hausdorff-type operators on Sobolev spaces*
- **Author(s)**: A. R. Mirotin
- **Copyright**: Copyright © 2024 A. R. Mirotin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.10668v1 (`arXiv:2406.10668v1`, submitted 2024-06-15); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes all definitions, intermediate lemmas, main theorems, remarks, examples, and corollaries of A. R. Mirotin's paper *On boundedness of Hausdorff-type operators on Sobolev spaces* (`arXiv:2406.10668v1`) inside `namespace Papers.arxiv_2406_10668`.

Every theorem in this formalization is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `TauCeti` (`TauCeti.W1p`), and `PaperLib` (`PaperLib.Analysis.Sobolev.Duality.Basic`), without additional axioms.

## Module Map

- [`Papers/arxiv_2406_10668/Defs.lean`](Papers/arxiv_2406_10668/Defs.lean): Euclidean domains `Ω ⊆ ℝⁿ`, compact-open measurability of isometry families `(A(u))_{u ∈ T}`, the Hausdorff-type operator `ℋ_{μ, Φ, A}`, complex Sobolev spaces `ComplexW1p Ω p` built over `TauCeti.W1p`, and `W^{1,p}`-extension domains.
- [`Papers/arxiv_2406_10668/IsometryRigidity.lean`](Papers/arxiv_2406_10668/IsometryRigidity.lean): Global affine extension of surjective isometries between connected open subsets of `ℝⁿ`, Lebesgue measure preservation (Lemma 3), uniform Jacobian entry bounds `|∂a_k(u)/∂x_j| ≤ 1`, and composition on `Lᵖ(Ω; ℂ)` and `ComplexW1p Ω p`.
- [`Papers/arxiv_2406_10668/BochnerAndLp.lean`](Papers/arxiv_2406_10668/BochnerAndLp.lean): Riesz a.e.-convergent subsequence extraction, Bochner integration in `Lᵖ(Ω; ℂ)`, `Lᵖ_{loc}`, and pointwise Banach spaces (Lemma 2), and boundedness of `ℋ_{μ, Φ, A}` on `Lᵖ(Ω; ℂ)` (Corollary 4).
- [`Papers/arxiv_2406_10668/SobolevBoundedness.lean`](Papers/arxiv_2406_10668/SobolevBoundedness.lean): Weak partial derivative formula, corrected gradient formula with transpose Jacobian, and boundedness of `ℋ_{μ, Φ, A}` on `ComplexW1p Ω p` (`1 < p < ∞`) and `ComplexW1p Ω 1` (Theorem 5).
- [`Papers/arxiv_2406_10668/ApplicationsAndNecessity.lean`](Papers/arxiv_2406_10668/ApplicationsAndNecessity.lean): Necessity of `Φ ∈ L¹(μ)` on bounded domains (Remark 2), concrete `O(n)` Haar-measure and Euclidean-ball averaging operators as well as parametric forms (Example 1), Euclidean motion boundedness and Gaussian necessity criterion on `W^{1,p}(ℝⁿ)` (Corollary 6), and a counterexample to the omitted Jacobian transpose in Theorem 5.

## Source-to-Lean Correspondence

| Source Item (`arXiv:2406.10668v1`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 1 (Section 1: measurable isometry family) | `IsMeasurableIsoFamily` |
| Eq. (2) (Section 1: Hausdorff-type operator `ℋ_{μ, Φ, A}`) | `hausdorffOp` |
| Lemma 2 (Section 2: Bochner integral evaluation in function spaces) | `tendsto_subseq_ae_of_tendsto_lp`, `bochner_integral_Lp_apply_ae`, `bochner_integral_banach_function_space_ae`, `bochner_integral_banach_function_space_loc_ae`, `bochner_integral_pointwise_banach_space_ae` |
| Lemma 3 (Section 2: Lebesgue measure preservation of isometries) | `exists_affineIsometryEquiv_of_isometryEquiv`, `measurePreserving_extendAffineIsometry`, `measurePreserving_domainIsometry` |
| Corollary 4 (Section 2: boundedness on `Lᵖ(Ω)`) | `hausdorffLpOp`, `norm_hausdorffLpOp_le`, `hausdorffLpOp_apply_ae` |
| Sobolev space `W^{1,p}(Ω)` & extension domains (Section 2) | `ComplexW1p`, `IsW1pExtensionDomain` |
| Theorem 5 (Section 2: boundedness and derivatives on `W^{1,p}(Ω)`) | `hausdorffW1pOp`, `norm_hausdorffW1pOp_le`, `norm_hausdorffW1pOp_le_of_jacobian_bound`, `partialDeriv_hausdorffW1pOp_ae`, `distributional_partialDeriv_hausdorffW1pOp`, `gradient_hausdorffW1pOp_ae`, `theorem_2_4_i`, `theorem_2_4_ii`, `erratum_gradient_counterexample` |
| Remark 2 (Section 2: bounded domains and necessity of `Φ ∈ L¹(μ)`) | `constOneComplexW1p`, `remark_2_5_bounded_domain_necessity` |
| Example 1 (Section 2: averaging over `O(n)` and subsets) | `euclidBall`, `orthogonalGroupBallIso`, `orthogonalGroupTopIso`, `MvPolynomial.orthogonalGroupProbMeasure`, `example_1_orthogonalGroup_ball_W1p`, `example_1_orthogonalGroup_top_W1p`, `example_1_orthogonalGroup_ball_partialDeriv_ae`, `example_1_orthogonalGroup_top_partialDeriv_ae`, `example_1_orthogonalGroup_subset_ball_W11`, `example_1_orthogonalGroup_subset_top_W11`, `example_2_6_orthogonal_averaging_Lp`, `example_2_6_orthogonal_averaging_W11`, `example_2_6_orthogonal_averaging_partialDeriv_ae`, `example_2_6_subset_averaging_W11` |
| Corollary 6 (Section 2: Hausdorff operators on `W^{1,p}(ℝⁿ)`) | `euclidMotionIso`, `corollary_2_7_i_Lp`, `corollary_2_7_i_W11`, `gaussianComplexW1p`, `corollary_2_7_ii` |

*(Note: Several Lean declaration names—such as `theorem_2_4_i`, `theorem_2_4_ii`, `remark_2_5_bounded_domain_necessity`, `example_2_6_*`, and `corollary_2_7_*`—retain section-indexed identifier suffixes; the correspondence table above aligns every item with the paper's compiled numbering: Definition 1, Eq. (2), Remark 1, Lemma 2, Lemma 3, Corollary 4, Theorem 5, Remarks 2–3, Example 1, and Corollary 6.)*

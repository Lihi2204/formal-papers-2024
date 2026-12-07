# Generalized Aliasing Decomposition (`arXiv:2408.08294`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the definitions, lemmas, propositions, theorems,
corollaries, and concrete model-class applications from:

> Mark K. Transtrum, Gus L. W. Hart, Tyler J. Jarvis, and Jared P. Whitehead,
> *"eGAD! double descent is explained by Generalized Aliasing Decomposition"*,
> `arXiv:2408.08294` (`math.ST`, 2025).

All results are proved unconditionally **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

## Formalization Notes

The notes below record four minor mathematical discrepancies between the compiled source text
(`main.tex`, `arXiv:2408.08294`, 2025) and the exact Lean 4
formalization. Each item is accompanied by a compiling counterexample in the formalization.

---

### 1. Weak vs. Strict Inequality in Column-Addition Singular Value Comparison

- **Source location**: Section 2.3.4 (`sec:math:A`), proof of Theorem `thm:add-column-inverse-norm`
  (`main.tex`, lines 632–633).
- **Source statement**: While the theorem statement (`main.tex`, line 606) correctly states the
  non-strict inequality `0 < σ̃_min ≤ σ_r` when `rank([X | φ]) = r + 1`, the proof (`main.tex`,
  line 633) writes the strict inequality `σ_r > σ̃_{r+1} = σ̃_min > 0`.
- **Formalization resolution**: Whenever the adjoined column `φ` is orthogonal to the column space
  of `X` and satisfies `‖φ‖ = σ_r`, the new smallest singular value equals `σ_r` (`σ̃_{r+1} = σ_r`).
  We formalize the exact statement `0 < σ̃_min ≤ σ_r` in
  `Papers.arxiv_2408_08294.smallest_singularValue_appendCol_le_of_rank_lt`
  (`InterlacingAndMain.lean`) and verify equality in
  `Papers.arxiv_2408_08294.erratum_add_column_strict_ineq_counterexample` for `X = [1, 0]ᵀ` and
  `φ = [0, 1]ᵀ`, where `rank(X) = 1 < 2 = rank([X | φ])` and `σ̃_min([X | φ]) = 1 = σ_1(X)`.

### 2. Nonincreasing vs. Strictly Decreasing Random-Feature Total Insufficiency

- **Source location**: Section 2.3.5 (`sec:overmodeling`), `main.tex`, line 716.
- **Source statement**: After deriving `𝔼_θ[‖E_I θ‖²] = σ² (dim N + dim U)`, the text states:
  *"At each step dim(U) decreases by one, while dim(N) increases by either zero or one; so, for
  the random feature model, the expected total insufficiency error is a strictly nonincreasing
  function of m."*
- **Formalization resolution**: Because `dim N(m + 1) - dim N(m) ∈ {0, 1}` while
  `dim U(m + 1) - dim U(m) = -1`, the sum `dim N(m) + dim U(m)` changes by `0` or `-1` at each
  step and is therefore nonincreasing (`≤`) rather than strictly decreasing (`<`); in fact, once
  `M_TM(n)` achieves full row rank `n`, `dim N(m) + (N - m) = N - n` is constant for every
  `m ∈ [n, N]` (`Papers.arxiv_2408_08294.expectedInsufficiency_const_above_threshold`). We prove
  nonincreasingness (`≤`) in `Papers.arxiv_2408_08294.expectedInsufficiency_step_le` and
  `Papers.arxiv_2408_08294.expectedInsufficiency_antitone` (`OvermodelingAndBasis.lean`), and
  exhibit a concrete overparameterized step with nonzero columns (`n = 2`, `N = 3`,
  `φ₀ = (1, 0)ᵀ`, `φ₁ = (0, 1)ᵀ`, `φ₂ = (1, 1)ᵀ`, stepping `m = 2 ↦ 3`) where
  `dim N(m) + (N - m) = 1` stays constant in
  `Papers.arxiv_2408_08294.exists_expectedInsufficiency_constant_step_witness`.

### 3. `ℓ²` Operator Norm of the Multi-Block Discrete Fourier Aliasing Matrix

- **Source location**: Section 3.2 (`sec:Fourier`), `main.tex`, lines 820–827, and Section 4.1.1
  ("Choosing the Basis"), `main.tex`, line 1010.
- **Source statement**: For `m = n` uniform samples on `[0, T]`, the aliasing operator has the
  block structure `A = (⋯ I_n  I_n  I_n ⋯)`, and Section 4.1.1 (`main.tex`, line 1010) states that
  *"the norm of A is always 1"*.
- **Formalization resolution**: Under the induced `ℓ²` operator norm specified in Section 2.2–2.3
  (`main.tex`, lines 430 and 482), an `n × (K n)` matrix consisting of `K` copies of `I_n`
  satisfies `A Aᴴ = K I_n`, so `‖A‖ = √K` (`Papers.arxiv_2408_08294.l2_opNorm_fourierAliasingMatrix`
  in `Applications.lean`). Thus `‖A‖ = 1` holds for `K = 1` unmodeled frequency block
  (`l2_opNorm_fourierAliasingMatrix_one`), whereas for every `K ≥ 2` unmodeled blocks
  `‖A‖ = √K > 1` (`Papers.arxiv_2408_08294.erratum_fourier_biinfinite_norm_gt_one`), growing as
  `O(√K)` (for instance, `‖A‖ = √2` at `n = 2, K = 2` in
  `fourier_aliasing_modeFolding_witness_two_two`).

### 4. Gram Matrix, Singular-Value Shift, and Pseudoinverse Norm under L² Regularization

- **Source location**: Section 4.2 ("Regularization"), `main.tex`, lines 1051 and 1058–1064.
- **Source statement**: For the augmented ridge matrix `M̃_TM = [M_TM; √(nλ) I_m]`:
  1. Line 1051 writes `-\tMTM^+ \MTM` for the top-right aliasing block of `Ẽ_θ` (the unmodeled
     block is `-\tMTM^+ \MTU`, as stated in prose at line 1055).
  2. Line 1058 writes `M̃_TM M̃_TMᵀ = M_TM M_TMᵀ + nλ I_m`.
  3. Lines 1060–1064 deduce that all singular values of `M_TM` increase by `√(nλ)` and that
     `‖M̃_TM⁺‖ = (‖M_TM⁺‖⁻¹ + √(nλ))⁻¹`.
- **Formalization resolution**:
  1. Because `M̃_TM` has shape `(n + m) × m`, `M̃_TM M̃_TMᵀ` is `(n + m) × (n + m)` while `M_TM M_TMᵀ`
     is `n × n` and `I_m` is `m × m`. The true Gram identity holds on the `m × m` product
     `M̃_TMᵀ M̃_TM = M_TMᵀ M_TM + nλ I_m` (`Papers.arxiv_2408_08294.ridgeDesignMatrix_transpose_mul_self`
     in `Regularization.lean`), whereas the top-left `n × n` block of `M̃_TM M̃_TMᵀ` equals
     `M_TM M_TMᵀ` without an `nλ I_n` shift (`erratum_ridge_gram_shape_counterexample` on a
     `2 × 1` design matrix with `λ = 1 / 2`).
  2. Shifting the eigenvalues of `M_TMᵀ M_TM` from `σ_i²` to `σ_i² + nλ` yields singular values
     `σ̃_i = √(σ_i² + nλ)` rather than `σ_i + √(nλ)`
     (`Papers.arxiv_2408_08294.singularValues_ridgeDesignMatrix_eq`).
  3. Consequently, for `m ≥ 1` and `nλ > 0`, `‖M̃_TM⁺‖ = (√(σ_{m-1}(M_TM)² + nλ))⁻¹`
     (`Papers.arxiv_2408_08294.l2_opNorm_pinv_ridgeDesignMatrix_eq`), which equals `(√(nλ))⁻¹`
     whenever `rank(M_TM) < m` (since `σ_{m-1}(M_TM) = 0`), while the inequality
     `‖M̃_TM⁺‖ ≤ (√(nλ))⁻¹` (`l2_opNorm_pinv_ridgeDesignMatrix_le`) holds unconditionally. Both
     exact formulas and refutations of the linear shift are verified for `n = 2, λ = 1 / 2` in
     `Papers.arxiv_2408_08294.erratum_ridge_singularValue_shift_counterexample` (`M = I₂`) and
     `Papers.arxiv_2408_08294.erratum_ridge_pinvNorm_formula_counterexample` (`M = [I₂ | 0]`).

## Source & Attribution

- **Title**: *eGAD! double descent is explained by Generalized Aliasing Decomposition*
- **Author(s)**: Mark K. Transtrum, Gus L. W. Hart, Tyler J. Jarvis, Jared P. Whitehead
- **Copyright**: Copyright © 2025 Mark K. Transtrum, Gus L. W. Hart, Tyler J. Jarvis, Jared P. Whitehead (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08294 (`arXiv:2408.08294v4`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical definitions, identities, inequalities, probabilistic
asymptotics, regularization analysis, and analytical applications in `main.tex`:

- **Included**:
  - Hilbert-space block decomposition (`WithLp 2 (M × U) →L[𝕜] WithLp 2 (T × V)`), GAD operators
    (`aliasingOp`, `modelRecoveryOp`, `dataInsufficiencyOp`, `gadErrorOp`, `inferredParam`),
    error decomposition, risk upper bound, three-way parameter-space orthogonality, orthogonal
    projection characterization (`prop:DI-is-projection`), and operator-norm dichotomy (`‖P_N‖ ∈ {0, 1}`).
  - Prefix and tail design matrix slices (`prefixMatrix`, `tailMatrix`) plus infinite-dimensional
    `ℓ²` tail operators (`tailOp`), kernel nesting `N(m) ⊆ N(m + 1)`, monotonicity of data
    insufficiency `‖P_{N(m)} θ_{M(m)}‖`, stepwise and global antitone decay of model insufficiency
    `‖θ_{U(m)}‖²` (both finite-dimensional and `ℓ²`), and nonincreasingness of `‖M_TU(m)‖`.
  - Rank-one positive-semidefinite Hermitian eigenvalue interlacing (`thm:interlaced-eigenvalues`
    and its subtraction corollary), singular-value characterizations of `‖A‖` and `‖A⁺‖`, the
    column-addition smallest singular value comparison (`thm:add-column-inverse-norm`), the
    generic double-descent peak of `‖M_TM(m)⁺‖` at the interpolation threshold `m = n`, and the
    complete main theorem (`thm:main`, `gad_main_theorem`).
  - Strong Law of Large Numbers convergence `m⁻¹ M_TM(m) M_TM(m)ᵀ → Σ₀` a.s., `O(m^{-1/2})`
    almost-sure decay of `‖M_TM(m)⁺‖` and `‖A(m)‖` (for antitone, `ℓ²`-tail, and uniformly bounded
    unmodeled blocks), and standard real Gaussian `O(m^{-1/2})` second-moment, first-moment, and
    `=O[atTop]` bounds via Wishart spectral tails.
  - Random-feature expected total insufficiency error `σ² (dim N(m) + (N - m))`, its monotonicity
    (`≤`) in `m` and constancy at `σ² (N - n)` above full row rank, ReLU early rank deficiency on
    nonpositive half-spaces, and orthonormal-column basis design (`‖M_TM(m)⁺‖ = 1` for
    `1 ≤ m ≤ n` and antitone for `m ≥ 1`).
  - L²-regularized (ridge) augmented least-squares equivalence, normal equations, strict unique
    minimizer, Gram matrix identity, exact singular values `√(σ_i² + nλ)`, sharp upper bounds on
    `‖M̃_TM⁺‖`, `‖Ã‖`, and `‖P̃_N‖`, and `λ → ∞` convergence `P̃_N → I_m`.
  - Analytical applications: Vandermonde monomial design matrices, unit-circle spectral
    conditioning (`κ₂ = 1`), finite-block and bi-infinite discrete Fourier series aliasing
    (`A = (⋯ I_n I_n ⋯)`, mode-folding, and `‖A‖ = √K`), materials cluster-expansion product basis
    orthonormality (`eq:CE`), general linear-operator collocation (`eq:collocation`), exact
    solution and uniqueness for `u''(x) = x` on `[0, π]`, discrete orthogonality of the
    Sturm–Liouville sine basis at uniform collocation nodes, Legendre polynomial orthogonality,
    and invertibility of Legendre design matrices at Gauss–Legendre nodes in `(-1, 1)`.
- **Not formalized (empirical plots & informal discussion)**:
  - Numerical experiments and figures on MNIST, CIFAR-10, spline collocation plots, and DFT
    cluster-expansion enthalpy data for Pt–Cu alloys (Section 3.1 figure plots, Section 3.3 spline
    plots, Section 3.4 alloy data plots), as well as the heuristic nonlinear/renormalization
    discussion in Sections 3.3 (end) and 4.3–4.4.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2408.08294.lean`](Papers/arxiv_2408_08294/) | Root module re-exporting all submodules |
| [`Decomposition.lean`](Papers/arxiv_2408_08294/Decomposition.lean) | Block operators, GAD operators, three-way orthogonality, `prop:DI-is-projection`, `‖P_N‖` dichotomy |
| [`DimensionMonotonicity.lean`](Papers/arxiv_2408_08294/DimensionMonotonicity.lean) | Prefix/tail design slices & `ℓ²` `tailOp`, `N(m) ⊆ N(m+1)`, data/model insufficiency monotonicity, `‖M_TU(m)‖` antitone |
| [`InterlacingAndMain.lean`](Papers/arxiv_2408_08294/InterlacingAndMain.lean) | Rank-one PSD interlacing (`thm:interlaced-eigenvalues`), `thm:add-column-inverse-norm`, deterministic `thm:main` |
| [`Asymptotics.lean`](Papers/arxiv_2408_08294/Asymptotics.lean) | SLLN convergence, a.s. `O(m^{-1/2})` rate, standard Gaussian Wishart `L²`, expectation & `=O[atTop]` rates |
| [`MainTheorem.lean`](Papers/arxiv_2408_08294/MainTheorem.lean) | Bundled `gad_main_theorem` (`thm:main`), `ℓ²`-tail aliasing decay, interpolation peak at `m = n`, ReLU half-space rank loss |
| [`OvermodelingAndBasis.lean`](Papers/arxiv_2408_08294/OvermodelingAndBasis.lean) | Random-feature expected insufficiency `σ² (dim N(m) + (N - m))`, monotonicity & overparameterized constancy, orthonormal basis design |
| [`Regularization.lean`](Papers/arxiv_2408_08294/Regularization.lean) | Ridge least-squares equivalence, unique minimizer, Gram identity, singular values `√(σ_i² + nλ)`, `λ → ∞` limit |
| [`Applications.lean`](Papers/arxiv_2408_08294/Applications.lean) | Vandermonde design, unit-circle conditioning, finite & bi-infinite Fourier aliasing, cluster-expansion basis |
| [`CollocationAndLegendre.lean`](Papers/arxiv_2408_08294/CollocationAndLegendre.lean) | General collocation matrix, BVP `u''(x) = x` uniqueness, Sturm–Liouville sine orthogonality, Legendre & Gauss–Legendre nodes |

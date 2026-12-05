# Simple Quantum Gradient Descent Without Coherent Oracle Access (`arXiv:2412.18309`)

Formalization in Lean 4 of Nhat A. Nghiem, *"Simple Quantum Gradient Descent Without Coherent Oracle Access"* (`arXiv:2412.18309`). All definitions, preliminary lemmas (block-encoding primitives, sparse block encoding, diagonal and single-entry block encodings, Quantum Signal Processing, Quantum Singular Value Transformation, and uniform singular value amplification), algorithms (Algorithms 1, 2, and 3), and discussion results (initial-condition trajectory bounds, post-selection state extraction and success probability, and homogeneous tensor-form gradient structure) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero megatheorem axioms.

All declarations live inside `namespace Papers.arxiv_2412_18309` and are exported via `Papers/arxiv_2412_18309.lean`.

## Source & Attribution

- **Title**: *Simple Quantum Gradient Descent Without Coherent Oracle Access*
- **Author(s)**: Nhat A. Nghiem
- **Copyright**: Copyright © 2024 Nhat A. Nghiem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.18309 (`arXiv:2412.18309v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `BlockEncoding.lean` | Definition 1 (`IsBlockEncoding`, `IsExactBlockEncoding`), block-encoding action (`eqn: action`), density-matrix encoding (Lemma 5), product (Lemma 6), tensor product (Lemma 7), LCU (Lemma 9), real/reciprocal scaling (Lemma 10), and half-difference encoding |
| `SparseEncoding.lean` | Sparse-access oracle structure (`SparseAccess`) and exact/approximate sparse block encoding (Lemma 8, GSLW19 Lemma 48) |
| `DiagonalEncoding.lean` | Diagonal block encoding (Lemma 1, Rattew–Rebentrost Theorem 2), single-entry block encoding (Lemma 2), and `q`-qubit Hadamard initialization (`hadamardLayer`) |
| `FejerRiesz.lean` | Real Fejér–Riesz spectral factorization (`fejer_riesz_real`) used to construct QSP complementary polynomials |
| `QSP.lean` | Quantum Signal Processing in the `W` and reflection `R` conventions (`exists_qsp_phases_complex`, `exists_qsp_complement`, `exists_qsp_phases_real_R`) |
| `HalmosDilation.lean` | Matrix square root (`matSqrt`), Powers–Størmer inequality (`l2_opNorm_matSqrt_sub_le`), and Halmos unitary dilation robustness (`halmosDilation`, `l2_opNorm_halmosDilation_sub_le`) |
| `QSVT.lean` | Alternating phase modulation, Jordan-subspace action, GSLW19 Lemma 22 robustness, Lemma 4 / GSLW19 Theorem 56 (`lemma_theorem56_qsvt`), and exact diagonal QSVT |
| `ErfApprox.lean` | Gaussian error function `errFn`, Gaussian tail bound, and Chebyshev–Gaussian polynomial approximation (`erfApproxPoly`) |
| `Amplification.lean` | Odd linear-approximation polynomial (`exists_odd_poly_approx_linear`), Lemma 11 / GSLW19 Theorem 30 uniform singular value amplification (`lemma_amp_amp`), and diagonal-preserving amplification (`blockEncoding_amplify_diagonal`) |
| `GenericQGD.lean` | Multivariate monomial-sum objectives (`Monomial`, `MonomialSum`) bridged to `MvPolynomial` and `HasDerivAt`, unconditional counterexample `counterexample_monomial_partial_bound`, Algorithm 1 (`algo_firstderivative`), Lemma 3 (`lemma_constructiongradient`), and Algorithm 2 (`method_quantumgradientdescent`) |
| `SeparableQGD.lean` | Separable objectives (`separableEval`), Algorithm 3 (`method_anotherquantumalgorithm`, `method_anotherquantumalgorithm_analytic`), Section 4 trajectory bounds and post-selection (`gdIter_l2_norm_le`, `gdIter_linfty_le`, `hadamardInit_satisfies_bound`, `postSelect_exact_solution`, `postSelect_approx_solution`), Section 2/4 homogeneous tensor-form identities (`tensorForm_hasDerivAt`, `tensorForm_nonzero_count_le`), and unconditional non-degenerate joint-hypothesis witnesses |

## Coverage Index

Every compiled definition, lemma, algorithm, and discussion claim in `main.tex` (`arXiv:2412.18309v1`) is mapped 1:1 to declarations in `namespace Papers.arxiv_2412_18309`:

| Source item (`main.tex` lines) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Section 2, Equation (1) (`143–145`) | `gdIter`, `gdIter_zero`, `gdIter_succ` | Classical gradient descent recursion |
| Section 2, Equation (2) (`148–155`) | `tensorFormEval`, `tensorGradMat`, `tensorForm_hasDerivAt` | `f(x) = (1/2) (x^T)^{⊗ p} A x^{⊗ p}` and `∇f(x) = D(x) x` |
| Lemma 1 (`lemma: diagonal`, `174–189`, Rattew–Rebentrost Thm 2) | `diagonalBlockEncoding`, `lemma_diagonal`, `lemma_diagonal_padded`, `lemma_diagonal_fin` | Exact diagonal block encoding from state-preparation unitary |
| Lemma 2 (`lemma: singleentry`, `196–294`) | `singleEntryBlockEncoding`, `lemma_singleentry_exact`, `lemma_singleentry_approx` | Exact and approximate single-entry encoding `x_j \|k⟩⟨k\|` |
| Section 3.1, partial derivative formula (`316–322`) | `Monomial.hasDerivAt_partialDeriv`, `MonomialSum.hasDerivAt_partialDeriv`, `MonomialSum.partialDeriv_eq_pderiv` | Analytic (`HasDerivAt`) and algebraic (`MvPolynomial.pderiv`) partial derivatives |
| Algorithm 1 (`algo: firstderivative`, `369–378`) | `algo_firstderivative` | Exact block encoding of `(1 / M) (∂(a_i f_i)/∂x_p) \|p⟩⟨p\|` under repaired bound `\|a_i e_{i,p}\| ≤ M` |
| Intermediate step (`429–433`) | `counterexample_monomial_partial_bound` | Public counterexample showing `‖∇f(x)‖₂ ≤ M` does not bound individual monomial partials; see Formalization Notes |
| Lemma 3 (`lemma: constructiongradient`, `450–454`) | `lemma_constructiongradient_of_diag`, `lemma_constructiongradient` | `ε`-approximate and exact real-diagonal block encoding of `(1 / (2 M K)) diag(∇f(x))` |
| Algorithm 2 (`method: quantumgradientdescent`, `461–530`) | `method_quantumgradientdescent_step`, `method_quantumgradientdescent` | `T`-step generic quantum gradient descent with `η = 1 / (2 M K)` |
| Separable gradient (`539–547`) | `separableEval`, `separable_hasDerivAt` | Separable objective `f(x) = ∑_i F(x_i)` and `∂f/∂x_p = F'(x_p)` |
| Lemma 4 (`lemma: qsvt` / `lemma: theorem56`, `550–561`, GSLW19 Thm 56) | `lemma_theorem56_qsvt`, `qsvt_diagonal_exact`, `qsvt_diagonal_definite_parity_exact` | `(1, a+2, 4 d √(ε / α))`-block encoding of `P(A / α)` with explicit contraction hypothesis `‖A‖ ≤ α` |
| Algorithm 3 (`method: anotherquantumalgorithm`, `563–642`) | `method_anotherquantumalgorithm_step`, `method_anotherquantumalgorithm`, `method_anotherquantumalgorithm_analytic` | `T`-step separable QGD for both polynomial and analytic `F'` |
| Section 4 trajectory & Hadamard initialization (`648–680`) | `gdIter_l2_norm_le`, `gdIter_linfty_le`, `hadamardInit_satisfies_bound`, `hadamardLayer_ket_zero`, `diagonalBlockEncoding_hadamardLayer` | Norm growth, coordinatewise `ℓ_∞` bound, and `H^{⊗ q} \|0^q⟩` initialization |
| Section 4 post-selection (`683–696`) | `uniformSuperposition`, `solutionState`, `postSelect_exact_solution`, `postSelect_approx_solution` | Unnormalized branch, success probability `(1 / 2^q) ∑ x_{i,T}^2`, and normalized post-measurement state |
| Section 4 sparsity count (`701–706`) | `tensorForm_nonzero_count_le` | Monomial count bound `K ≤ s S ≤ s n^p` |
| Definition 1 (`def: blockencode`) & action (`eqn: action`, `732–754`) | `IsBlockEncoding`, `IsExactBlockEncoding`, `exactBlockEncoding_self`, `IsBlockEncoding.padAncilla`, `blockEncoding_action_orthogonal_garbage` | Definition 1, natural corollaries, and orthogonal-garbage action |
| Lemma 5 (`lemma: improveddme`, `758–764`) | `densityMatrixBlockEncoding`, `lemma_improveddme` | Exact block encoding of reduced density matrix `ρ = Tr_A(\|ψ⟩⟨ψ\|)` |
| Lemma 6 (`lemma: product`, `773–776`) | `prodBlockEncoding`, `lemma_product_exact`, `lemma_product_approx` | Exact and approximate block encoding of matrix product `A₁ A₂` |
| Lemma 7 (`lemma: tensorproduct`, `778–783`) | `tensorProdBlockEncoding`, `lemma_tensorproduct_two`, `piTensorProdBlockEncoding`, `lemma_tensorproduct` | Exact block encoding of 2-fold and arbitrary finite tensor products |
| Lemma 8 (`lemma: As`, `785–789`, GSLW19 Lem 48) | `SparseAccess`, `sparseBlockEncoding`, `lemma_As_exact`, `lemma_As_approx` | Exact and approximate `(s, ε)`-block encoding of an `s`-sparse matrix |
| Lemma 9 (`lemma: sumencoding`, `791–794`) | `lcuBlockEncoding`, `lemma_sumencoding_exact`, `lemma_sumencoding_approx` | Exact and approximate linear combination of unitaries |
| Lemma 10 (`lemma: scale`, `796–807`) | `ryGate`, `scaleBlockEncoding`, `lemma_scale_real_exact`, `lemma_scale_real_approx`, `lemma_scale_exact`, `lemma_scale_approx` | Exact and approximate scaling by `c ∈ [-1, 1]` and `1 / p` (`p ≥ 1`) |
| Lemma 11 (`lemma: amp_amp`, `810–826`, GSLW19 Thm 30) | `svThresholdProj`, `lemma_amp_amp`, `blockEncoding_amplify_diagonal` | Uniform singular value amplification and diagonal-preserving specialization |
| Joint non-vacuity witnesses | `nonvacuity_generic_qgd`, `nonvacuity_separable_qgd`, `nonvacuity_lemma_amp_amp` | Unconditional non-degenerate intended-domain witnesses (`q = 3` / `n = 8`, `K = 2`, `T = 2`; and 2-qubit distinct singular values `1/4, 1/8`) |

## Formalization Notes

1. **Per-monomial partial derivative bound (`main.tex:429-433`, `arXiv:2412.18309v1`)**:
   In the derivation of Lemma 3 (`lemma: constructiongradient`), the source text assumes a bound on the total gradient `‖∇f(x)‖₂ ≤ M` on `[-1/2, 1/2]^n` and deduces `|∂(a_i f_i)/∂x_j| ≤ M` for each individual monomial `a_i f_i`. Because distinct monomials can cancel in `∇f(x)`, a bound on the total gradient does not bound individual monomial partial derivatives in general. The theorem `Papers.arxiv_2412_18309.counterexample_monomial_partial_bound` establishes this unconditionally under standard Lean axioms using `n = 1`, `K = 2`, `f(x) = 2 x³ - (1/2) x`, and `M = 1`, where `|f(x)| ≤ 1/4 ≤ 1/2` and `|f'(x)| = |6 x² - 1/2| ≤ 1 = M` everywhere on `[-1/2, 1/2]`, yet `|∂(2 x³)/∂x (1/2)| = 3/2 > 1 = M`. Strengthening the hypothesis to the sharp per-monomial derivative bound `∀ i p, |a_i e_{i,p}| ≤ M` restores the exact scaling step in `algo_firstderivative`, `lemma_constructiongradient`, and `method_quantumgradientdescent` (and directly handles the small-support cases `v(f_i) ∈ {0, 1, 2}` without requiring amplification factor `γ > 1`).

2. **Contraction condition in QSVT (`main.tex:550-561`, `arXiv:2412.18309v1`)**:
   Lemma 4 (`lemma: qsvt` / `lemma: theorem56`, Gilyén et al. 2019, Theorem 56) evaluates a polynomial `P` bounded on `[-1, 1]` at `A / α`. As in Definition 1 (`def: blockencode`, `main.tex:734`), this requires `0 < α` and `‖A‖ ≤ α` so that the spectrum of `A / α` lies in `[-1, 1]`. Both hypotheses are stated explicitly in `Papers.arxiv_2412_18309.lemma_theorem56_qsvt`.

3. **Minor notation and precision adjustments**:
   - In Lemma 2 (`lemma: singleentry`, `main.tex:197`), the proof (`main.tex:283-294`) uses one query to `U_X` and one each to `U(j → k)` and `U†(j → k)`, matching `singleEntryBlockEncoding`.
   - At `main.tex:388`, an extra factor of `1/M` appears in the intermediate display and is already corrected in the subsequent formula at `main.tex:392`.
   - In Lemma 3 (`lemma: constructiongradient`, `main.tex:453`), the final sum runs over the `K` monomials (as in `main.tex:442`) rather than `n`.
   - At `main.tex:667`, the prose refers to the squared norm increasing by `η M`, while the equations at `main.tex:663-665` bound the norm `‖x_t‖` itself (`gdIter_l2_norm_le`). The coordinatewise `ℓ_∞` bound `gdIter_linfty_le` directly justifies the Hadamard initialization condition `1 / √(2^q) ≤ 1/2 - η M T` at `main.tex:671` (`hadamardInit_satisfies_bound`).

4. **Asymptotic circuit-depth and gate-count complexity**:
   The asymptotic circuit-depth, gate-count, and ancilla-scaling assertions in Lemmas 1–4, 8–10 and Algorithms 2–3 (such as `O(log n)` depth, `O((a+1) d)` gates, `O(log n + log^{2.5}(s^2/ε))` gate complexity, and `O(log(n) (K^2 d v^2 log(1/ε))^T)` or `O(log(n) (deg(P) log(1/ε))^T)` total depth) are not formalized as a circuit cost model. The Lean formalization proves the explicit block-encoding unitary constructions and their exact or `ε`-approximate correctness, together with the explicit query-count bound `Φ.length ≤ 64 * (γ/δ) * log(16 γ / ε) + 5` (with `Odd Φ.length`) in Lemma 11 (`lemma_amp_amp`).

5. **Explicit boundedness hypotheses in `method_anotherquantumalgorithm` and `SparseAccess`**:
   - In Algorithm 3 (`method_anotherquantumalgorithm`, `method_anotherquantumalgorithm_step`, and `method_anotherquantumalgorithm_analytic`), the formalization explicitly assumes `|η P(t)| ≤ 3/4` for all `t ∈ [-1, 1]` so that the QSVT polynomial transformation step applies cleanly on the unit interval.
   - In Lemma 8 (`SparseAccess`, `lemma_As_exact`, `lemma_As_approx`), the sparse-access oracle structure explicitly requires the entrywise bound `‖A i j‖ ≤ 1` (as in Gilyén et al. 2019, Lemma 48) so that the sparse block-encoding amplitudes are well-defined and Schur's test applies.

## Upstream Libraries Reused

- **Mathlib**: `Matrix.Norms.L2Operator` (`Matrix.l2_opNorm_def`), `Matrix.IsHermitian.cfc`, `Matrix.PosSemidef`, `Polynomial.Chebyshev`, `MvPolynomial.pderiv`, `HasDerivAt`, Gaussian integral bounds (`Real.integral_exp_neg_sq`).
- **Cslib / CslibFrontier**: `Cslib.Quantum.{ket, pureState, prodState, condState, postMeasure, measureProb}`, `Cslib.Quantum.Gate.hadamardMatrix`, `Cslib.Quantum.{pauliX, pauliZ}`, and unitary group lemmas (`CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup`).

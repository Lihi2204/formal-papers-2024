# Barren Plateaus Are Swamped with Traps (`arXiv:2405.05332`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Barren plateaus are swamped with traps* by Nikita A. Nemkov, Evgeniy O. Kiktenko, and Aleksey K. Fedorov (`arXiv:2405.05332`, DOI `10.1103/PhysRevA.111.012441`).

All definitions, lemmas, theorems, counterexamples, sharp repairs, and non-vacuity witnesses are formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All formalizable theoretical claims in `main.tex` are covered: Lemma 1, Appendices A.1–A.4 and B.1–B.3, and the Section 3.1, 3.4, and 4 identities hold as stated, while multi-term Theorem 1, variance-only Theorem 2, and the Section 3.5 exact local minimum criterion require sharpened hypotheses; for each of these, we provide both a compiling counterexample/clarification and a fully proved sharp version (see `## Formalization Notes`). Empirical numerical experiments in Section 4 (`main.tex:274–335`) and Appendix C (`main.tex:434–455`) are outside the scope of deductive proof, while the mathematical claims embedded in Section 4 (observable family cardinalities and stabilizer product closure) are proved.

## Source & Attribution

- **Title**: *Barren plateaus are swamped with traps*
- **Author(s)**: Nikita A. Nemkov, Evgeniy O. Kiktenko, Aleksey K. Fedorov
- **Copyright**: Copyright © 2024 Nikita A. Nemkov, Evgeniy O. Kiktenko, Aleksey K. Fedorov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.05332 (`arXiv:2405.05332v1`); DOI: https://doi.org/10.1103/PhysRevA.111.012441
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All public declarations live in `namespace Papers.arxiv_2405_05332` and are re-exported by `Papers/arxiv_2405_05332.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2405_05332.TrigPoly` | Clifford angle grids, uniform angle product measure, degree-1/degree-2 multivariable trigonometric polynomials, Chebyshev concentration (Eq. (3)), and Lemma 1 (`lemma_avg_clifford`, Eq. (4), App. A.1). |
| `Papers.arxiv_2405_05332.VariationalCalculus` | Partial derivatives, Hessians, parameter-shift rules (Eq. (9)), local-minimum derivative conditions, Hermitian eigenvalue bounds, and quadratic Taylor remainder bounds. |
| `Papers.arxiv_2405_05332.PauliClifford` | `n`-qubit Pauli strings (`Cslib.Quantum.pauliString`), symplectic inner product, commutation fraction `1/2`, matrix-exponential Pauli rotations, Clifford unitaries, stabilizer states, and expectation values. |
| `Papers.arxiv_2405_05332.CliffordVQA` | Clifford VQA circuits and Pauli observables, degree-1/degree-2 proofs (App. A.2), null-direction criterion (Eq. (11)), zero-mean dichotomy (App. A.3), and Fourier expansion bound `2^m` (App. A.4). |
| `Papers.arxiv_2405_05332.Concentration` | Single-Pauli exact Clifford concentration (Eqs. (5)–(8)), sharp multi-term Theorem 1 bounds (`thm_zero_sum_variance_bound`, `thm_zero_sum_variance_asymptotic`, `thm_zero_gap_bound`), and random-Pauli variance `2^{-n}` (Eq. (12), App. B.3). |
| `Papers.arxiv_2405_05332.Examples` | Two-Pauli counterexample to literal Theorem 1 (`thm_zero_counterexample_two_paulis`), Appendix B.1 (`app_null_example`), Appendix B.2 (`app_bp_der_example`), and Section 4 observable counts. |
| `Papers.arxiv_2405_05332.Traps` | `IsApproxCriticalPoint`, `IsApproxLocalMin`, shifted second-moment derivative bounds, and sharp Theorem 2 bounds (`thm_minima_uniform`, `thm_minima_clifford`, `thm_minima_asymptotic`). |
| `Papers.arxiv_2405_05332.ExactMinima` | Variance-only counterexample to literal Theorem 2 (`thm_minima_counterexample`), Section 3.4 random-Pauli shift union bound, Section 3.5 exact local minimum criterion (Eq. (13)), and non-vacuity witnesses. |

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2405_05332` |
| :--- | :--- |
| Sec. 2.1, Eqs. (1)–(3) (`L`, `Var[L]`, Chebyshev, `main.tex:89–106`) | `CliffordVQA.loss`, `chebyshev_uniformAnglePiMeasure`, `markov_sq_uniformAnglePiMeasure` |
| Sec. 2.2, Clifford VQA & grid (`main.tex:119–125`) | `cliffordAngle`, `cliffordPoint`, `cliffordProb`, `IsCliffordUnitary`, `IsStabilizerState`, `CliffordCircuit`, `PauliObservable`, `CliffordVQA` |
| **Lemma 1** (Eq. (4), App. A.1, `main.tex:126–133, 355–366`) | `IsTrigPolyDegTwo`, `isTrigPolyDegTwo1D_iff_quad`, `lemma_avg_clifford_1D`, `lemma_avg_clifford`, `variance_eq_clifford_avg` |
| App. A.2, loss is deg-1 / `L^2` is deg-2 (`main.tex:135, 367–373`) | `pauliRotation_conj_general`, `CliffordCircuit.expectVal_isTrigPolyDegOne`, `CliffordVQA.loss_isTrigPolyDegOne`, `CliffordVQA.loss_sq_isTrigPolyDegTwo` |
| App. A.3, single-Pauli zero-mean dichotomy (`main.tex:153, 375–390`) | `singlePauli_const_or_mean_zero`, `singlePauli_mean_eq_zero_of_variance_ne_zero` |
| App. A.4, `≤ 2^m` Fourier terms (`main.tex:393–396`) | `trigFactor`, `singlePauli_fourier_term_count_le_two_pow` |
| Sec. 2.2, Eq. (9), parameter-shift rule (`main.tex:158–161`) | `partialDeriv_eq_paramShift`, `hessianMatrix_eq_paramShift`, `variance_partialDeriv_le`, `variance_hessianEntry_le` |
| **Theorem 1** (Eqs. (5)–(8), single Pauli, `main.tex:143–161`) | `singlePauli_clifford_nonzero_prob_eq_variance`, `singlePauli_clifford_grad_nonzero_prob_le`, `singlePauli_clifford_hessian_nonzero_prob_le` |
| **Theorem 1** (Eqs. (5)–(8), multi-term disproof & sharp repairs) | `thm_zero_counterexample_two_paulis`, `thm_zero_sum_variance_bound`, `thm_zero_sum_variance_asymptotic`, `thm_zero_gap_bound`, `thm_zero_nonvacuity_witness` |
| Sec. 3.1, Eqs. (10)–(11), null directions & commutation fraction (`main.tex:174–185`) | `CliffordVQA.termLoss_ge_neg_abs_coeff`, `null_direction_of_commute`, `commuting_pauli_card` |
| Sec. 3.2, `ε`-approximate critical point & local minimum (`main.tex:198`) | `IsApproxCriticalPoint`, `IsApproxLocalMin`, `isApproxLocalMin_iff_eigenvalues`, `isApproxLocalMin_zero_iff` |
| **Theorem 2** (Sec. 3.2, disproof & sharp repairs, `main.tex:202–230`) | `thm_minima_counterexample`, `thm_minima_uniform`, `thm_minima_clifford`, `thm_minima_asymptotic`, `thm_minima_nonvacuity_witness` |
| Sec. 3.4 & App. B.3, Eq. (12), random Pauli variance (`main.tex:247–258, 423–432`) | `sum_sq_expectVal_hermitianPauli_eq_two_pow`, `avg_second_moment_pauli_eq_two_pow_neg`, `avg_variance_pauli_le_two_pow_neg`, `random_pauli_second_moment_markov`, `thm_minima_random_pauli_shift_bound` |
| Sec. 3.5, Eq. (13), exact local minima (`main.tex:261–270`) | `exact_local_min_of_vanishing_remainder` |
| Sec. 4, observable counts & stabilizer product closure (`main.tex:320, 332`) | `card_weight_two_pauli`, `card_nearest_neighbor_weight_two_pauli`, `stabilizer_nonzero_pauli_mul` |
| App. B.1, no null directions (`main.tex:398–418`) | `app_null_example` |
| App. B.2, single gate removes non-locality (`main.tex:420–422`) | `app_bp_der_example` |

## Formalization Notes

1. **Multi-term hypotheses in Theorem 1 (Sec. 2.2, Eqs. (5)–(8), `main.tex:143–161`, `arXiv:2405.05332`):**
   For a single unweighted Pauli observable, the Clifford nonzero probability equals the exact variance (`singlePauli_clifford_nonzero_prob_eq_variance`, matching Eq. (8)), and the gradient and Hessian nonzero probabilities are bounded by `2 Var[L]` and `4 Var[L]` (`singlePauli_clifford_grad_nonzero_prob_le`, `singlePauli_clifford_hessian_nonzero_prob_le`). For a multi-term Pauli sum `O = ∑_i c_i P_i`, however, requiring only total variance `Var[L] = O(b^{-n})` does not prevent near-cancellation between terms with `O(1)` coefficients. In `Papers.arxiv_2405_05332.thm_zero_counterexample_two_paulis`, we construct for every `n ≥ 2` an explicit `n`-qubit Clifford VQA with two distinct non-identity Pauli strings (`Z_0` and `Z_0 Z_1`) and `O(1)` coefficients `1` and `-(1 - 2^{-n})` such that `E[L] = 0` and `Var[L] = (1/2) 4^{-n}`, yet `Pr(|L(φ_c)| > 0) = Pr(|∂_0 L(φ_c)| > 0) = Pr(|∂_0 ∂_0 L(φ_c)| > 0) = 1/2`.
   We prove two sharp multi-term formulations that match the paper's proof ideas:
   - *Per-term variance control* (`thm_zero_sum_variance_bound`, `thm_zero_sum_variance_asymptotic`): controlling the sum of unweighted single-Pauli variances `∑_i Var[L_{P_i}]` (which recovers `O(M · b^{-n})` and hence `O((b')^{-n})` for `M = poly(n)`).
   - *Uniform Clifford-value gap* (`thm_zero_gap_bound`): assuming `|L(φ_c) - E[L]| ≥ δ > 0` whenever `L(φ_c) ≠ E[L]`, yielding `Pr(|L(φ_c) - E[L]| > 0) ≤ Var[L] / δ^2` (and analogous bounds for gradient and Hessian entries).
   Joint satisfiability on non-degenerate `n`-qubit multi-term instances is verified by `thm_zero_nonvacuity_witness`.

2. **Second-moment control on shifted slices in Theorem 2 (Sec. 3.2, `main.tex:202–230`, `arXiv:2405.05332`):**
   The parameter-shift identities (Eq. (9)) relate derivatives with respect to fixed coordinates `θ_i` to differences of `R_i(θ', φ)` across shifted slices `θ'`, so bounding `E_φ[(∂_k R_i(θ_i, φ))^2]` and `E_φ[(∂_k ∂_l R_i(θ_i, φ))^2]` requires controlling the *second moments* `E_φ[R_i(θ', φ)^2]` (equivalently, both variance and mean) rather than the variance `Var_φ[R_i(θ', φ)]` alone: a nonzero constant mean along a shifted slice has zero variance yet contributes directly to `∂_k R_i`. In `Papers.arxiv_2405_05332.thm_minima_counterexample`, we construct for every `n ≥ 1` a `2n`-qubit three-term Clifford VQA with unit coefficients where `L_0(θ_0, φ) = -1` for all `φ` and `Var_φ[R_0(θ', φ)] = 2^{-n}` for every shift `θ'`, while `∂_0 L(θ_0, φ) = 1` identically, so `IsApproxLocalMin` fails with probability `1` for every `0 ≤ ε < 1`.
   We prove sharp versions replacing variance bounds with second-moment bounds on shifted slices (`ShiftedWithinTwo` / `CliffordShiftedWithinTwo`): `thm_minima_uniform` for part (i), `thm_minima_clifford` (using per-term unweighted second moments, matching Note 1) for part (ii), and the combined asymptotic scaling `thm_minima_asymptotic`. In the random-Pauli model of Section 3.4 (Eq. (12)), `thm_minima_random_pauli_shift_bound` shows that this exact shifted second-moment condition holds with exponentially high probability. Joint satisfiability on non-degenerate `2n`-qubit instances is verified by `thm_minima_nonvacuity_witness`.

3. **Fixed-coordinate Hessian positive definiteness in Section 3.5 (`main.tex:266–270`, Eq. (13), `arXiv:2405.05332`):**
   If `L_I(θ_I, φ') = -∑_{i ∈ I} |c_i|` and `R_I`, `∇_{θ_I} R_I`, `∇²_{θ_I} R_I` vanish identically along `{θ_I} × ℝ^{free}`, a degenerate direction in the fixed coordinates of `L_I` (zero second derivative) can still be destabilized by cubic terms of `R_I` (as in `L_I = const`, `R_I = sin θ_1 sin θ_2 sin θ_3`). Requiring strict positive definiteness (`Matrix.PosDef`) of the fixed-coordinate Hessian block `∇²_{θ_I} L_I(θ_I, φ)` makes the quadratic term strictly dominate the `O(‖δθ‖^3)` remainder in a neighborhood of `(θ_I, φ)`, as proved in `Papers.arxiv_2405_05332.exact_local_min_of_vanishing_remainder`.

4. **Conjugation convention in Appendix A.2 (`main.tex:371`, `arXiv:2405.05332`):**
   The intermediate displayed identity at `main.tex:371` writes `U_0 O U_0^\dagger` in place of `U_0^\dagger O U_0` (contrasting with Eq. (1) at `main.tex:91`, `L(\phi) = \mathrm{Tr}[\rho\, U^\dagger(\phi) O U(\phi)]`). The formalization consistently follows Eq. (1) throughout (`pauliRotation_conj_general`, `CliffordCircuit.expectVal_isTrigPolyDegOne`).

## Upstream Libraries Reused

- **Mathlib**: measure theory, Bochner integration, Chebyshev/Markov inequalities, smooth calculus (`ContDiff`, `HasDerivAt`, `IsLocalMin`), finite-dimensional Hermitian spectral theory (`Matrix.IsHermitian.spectral_theorem`, `Matrix.PosDef`), matrix exponentials (`NormedSpace.exp`).
- **TauCeti**: `TauCeti.Analysis.Calculus.Taylor.Basic` (`TauCeti.taylorWithinEval_univ_two`).
- **CSLib / cslib-frontier**: `Cslib.Quantum` (`pauliXPow`, `pauliZPow`, `pauliString`, `IsDensityMatrix`, `pureState`, `ket`), `Cslib.BitString` (`signVal`, `signVal_xor`, `sum_signVal_dotProduct_mul_signVal_dotProduct`), `MeasureTheory.abs_integral_pi_sub_le_sum` / `integral_integral_update`, and `Matrix.PosSemidef.trace_mul_nonneg` / `Matrix.IsHermitian.mem_unitaryGroup_of_mul_self`.

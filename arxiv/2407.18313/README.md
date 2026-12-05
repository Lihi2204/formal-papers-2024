# Majorizing Stress Formula Two (`arXiv:2407.18313`)

Lean 4 formalization of Jan de Leeuw, *"Majorizing Stress Formula Two"* (`arXiv:2407.18313`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `stress2.tex` of Jan de Leeuw, *"Majorizing Stress Formula Two"* (`arXiv:2407.18313v1`, 2024-07-25). Each item documents a discrepancy between the literal formula or statement in `stress2.tex` and the mathematically valid statement used in the paper's derivations and Appendix R implementation (`stress2.R`), together with a compiling Lean counterexample on genuine MDS instances (`IsMDSWeights`, `IsMDSDissim`) in `Papers/arxiv-2407.18313/Counterexamples.lean`.

### 1. Parenthesis placement in Equations `(1)` and `(2)` (`stress2.tex`, lines 233 and 242)

- **Source text**: Equations `(1)` and `(2)` write the numerator as `\sum\sum w_{ij}(\delta_{ij}- d_{ij}(X)^2)` rather than `\sum\sum w_{ij}(\delta_{ij}- d_{ij}(X))^2` (unlike Equation `(4a)` on line 292 and `stress2.R` lines 692 and 703, which square the residual).
- **Note**: With `(\delta_{ij} - d_{ij}(X)^2)`, the numerator can be strictly negative while `\eta_1^2(X) > 0` and `\eta_2^2(X) > 0`, yielding negative values for `\sigma_1` and `\sigma_2`.
- **Counterexample and formalization**: `counterexample_stress_numerator_sign` (`Counterexamples.lean`) exhibits `n = 3, p = 1`, uniform weights `equalWeights 3`, `\delta_{ij} = 2` (`i \ne j`), and `X = (0, 2, 4)^T`, where `\eta_2^2(X) = 8/9 > 0` and `\sigma_R(X) = 4/3 > 0`, while `\sum_{i > j} w_{ij}(\delta_{ij} - d_{ij}(X)^2) = -6`. `rawStress`, `sigma1`, and `sigma2` (`Basic.lean`) use `(\delta_{ij} - d_{ij}(X))^2`.

### 2. Attainment of the minimum for constant dissimilarities in `n - 1` dimensions (`stress2.tex`, lines 330–331)

- **Source text**: Section 2 states: *"If `X` is a regular simplex in `n-1` dimensions then `\sigma_2` is not even defined. Or, to put it differently, if all `\delta_{ij}` are equal the minimum of `\sigma_2` in `n-1` dimensions does not exist."*
- **Note**: While `\sigma_2` is undefined on the regular-simplex locus `\{\eta_2^2(X) = 0\}` (`eta2Sq_eq_zero_of_equidistant`), whenever `n \ge 3`, `p \ge 1`, and `\delta_{ij} = \delta > 0` (`i \ne j`), the identity `\sigma_2(X) = 1 + (\overline{d}(X) - \delta)^2 / \eta_2^2(X)` holds on `\{\eta_2^2(X) > 0\}` and the global minimum `1` IS attained in `n - 1` dimensions by any non-equidistant configuration scaled so that `\overline{d}(X) = \delta`.
- **Counterexample and formalization**: `counterexample_const_dissim_min_attained` (`Counterexamples.lean`) constructs an explicit configuration in `p = n - 1 = 2` dimensions for `n = 3`, uniform weights `equalWeights 3`, and `\delta_{ij} = 1` (`i \ne j`) with `\eta_2^2(X) > 0` and `\sigma_2(X) = 1`, and verifies `1 \le \sigma_2(Y)` for every `Y` with `\eta_2^2(Y) > 0`. General statements are proved in `sigma2_eq_one_add_of_const_dissim` and `exists_sigma2_eq_one_of_const_dissim` (`DeLeeuwStoop.lean`).

### 3. Omitted factor `\sigma_2(Y)` in Equation `(14)` (`stress2.tex`, line 421)

- **Source text**: Equation `(14)` writes `\omega(X,Y)=\eta^2(\Delta)+(1-\sigma(Y))\text{tr}\ X'VX-2\ \text{tr}\ X'B(X)X+\text{tr}\ X'M(X)X`, omitting the factor `\sigma_2(Y)` in front of `\text{tr}\ X'M(X)X` (which is restored in Equation `(21)` on line 480).
- **Note**: Without `\sigma_2(Y)`, the identity fails whenever `\sigma_2(Y) \ne 1` and `\overline{d}(X) > 0`, even at `X = Y`.
- **Counterexample and formalization**: `counterexample_omega_missing_sigma2_factor` (`Counterexamples.lean`) evaluates both sides at `X = Y = (0, 1, 2)^T` for `n = 3, p = 1`, `equalWeights 3`, and `\delta_{ij} = 1` (`i \ne j`), where `\omega(X, X) = 0` while the literal right-hand side of `(14)` equals `-8/9`. `omega_eq_trace_form` (`Majorization.lean`) includes `\sigma_2(Y) * (Xᵀ * matM W X * X).trace`.

### 4. Non-degeneracy condition `d_{ij}(Y) > 0` in Lemma 4.3 (`stress2.tex`, lines 444–464)

- **Source text**: Lemma 4.3 (Equation `(17)`) states `\text{tr}\ X'M(X)X\leq\text{tr}\ X'M(Y)X` for all `X` and `Y`, and its proof divides by `d_{ij}(Y)` in Equations `(18)` and `(19)`.
- **Note**: Because `M(Y)` sums only over pairs with `d_{ij}(Y) > 0` (Equation `(11)`, line 371), setting `Y = 0` gives `M(0) = 0` and `\text{tr}\ X'M(0)X = 0`, whereas `\text{tr}\ X'M(X)X = \overline{d}(X)^2 > 0` whenever `\overline{d}(X) > 0`.
- **Counterexample and formalization**: `counterexample_matM_ineq_at_zero` (`Counterexamples.lean`) verifies `\text{tr}(X^T M(0) X) = 0 < 16/9 = \text{tr}(X^T M(X) X)` at `Y = 0` and `X = (0, 1, 2)^T` with `equalWeights 3`. `trace_matM_self_le` (`Majorization.lean`) adds the support hypothesis `∀ i j, j < i → 0 < W i j → 0 < pairDist i j X → 0 < pairDist i j Y`.

### 5. Regular-domain invariance in Theorem 4.1 (`stress2.tex`, lines 469–498)

- **Source text**: Theorem 4.1 states that if `\sigma_2(X^{(0)}) \le 1`, the update `X^{(k+1)} = U(X^{(k)})^+ B(X^{(k)}) X^{(k)}` (Equation `(20)`) defines a convergent majorization algorithm, without assuming `\eta_2^2(X^{(k)}) > 0`, `U(X^{(k)}) U(X^{(k)})^+ B(X^{(k)}) X^{(k)} = B(X^{(k)}) X^{(k)}`, or `d_{ij}(X^{(k)}) > 0` on active weights `w_{ij} > 0`.
- **Note**: In Lemma 4.1 (Equation `(13)`, line 399), dividing by `\eta_2^2(X^{(k+1)})` requires `\eta_2^2(X^{(k+1)}) > 0`; Lemma 4.3 (Equation `(17)`) requires `d_{ij}(X^{(k)}) > 0` whenever `w_{ij} > 0` and `d_{ij}(X^{(k+1)}) > 0`; and the stationary equation `U(X^{(k)}) X^{(k+1)} = B(X^{(k)}) X^{(k)}` requires `B(X^{(k)}) X^{(k)} \in \mathrm{range}(U(X^{(k)}))` (automatic when `\sigma_2(X^{(k)}) < 1`, since `\ker U(X^{(k)}) = \ker V \subseteq \ker B(X^{(k)})`). Without `d_{ij}(X^{(k)}) > 0`, iterates starting on a tie hyperplane `d_{10}(X^{(0)}) = 0` with `\sigma_2(X^{(0)}) < 1` can remain trapped on `d_{10}(X^{(k)}) = 0`, where `\sigma_2` is not differentiable.
- **Counterexample and formalization**: `counterexample_thm_main_without_regularity` (`Counterexamples.lean`) exhibits `n = 3, p = 1`, `equalWeights 3`, `\delta_{10} = 1/2`, `\delta_{20} = \delta_{21} = 1`, and `X^{(0)} = (0, 0, 1)^T`, where `\eta_2^2(X^{(0)}) = 2/9 > 0` and `\sigma_2(X^{(0)}) = 3/8 < 1`, yet `d_{10}(X^{(k)}) = 0` for every `k \ge 0`. `sigma2_smacof2Step_le`, `antitone_sigma2_smacof2Iter`, and `tendsto_sigma2_smacof2Iter` (`Majorization.lean`) state the exact regularity hypotheses (`IsAdmissibleSMACOF2State`). Specifically, `antitone_sigma2_smacof2Iter` and `tendsto_sigma2_smacof2Iter` assume `IsAdmissibleSMACOF2State` at every iterate `k` (rather than deriving trajectory-wide invariance from `X^{(0)}`) and establish monotone descent and convergence of the stress-two values `\sigma_2(X^{(k)})` (not convergence of the configuration iterates `X^{(k)}` themselves).

### 6. Strict curvature `\mathrm{tr}(Y^T U(X) Y) > 0` in Equation `(24)` (`stress2.tex`, lines 521–526)

- **Source text**: Equation `(24)` states that when `U(X^{(k)})` is not positive semi-definite (`\sigma_2(X^{(k)}) > 1`), one may choose any `Y` with `\text{tr}\ Y' U(X^{(k)}) Y \ge 0` and minimize `\xi(X^{(k)} + \alpha Y, X^{(k)})` over `\alpha \in \mathbb{R}`.
- **Note**: Along `\alpha \mapsto \xi(X + \alpha Y, X) = \xi(X, X) + 2\alpha\,\mathrm{tr}(Y^T(U(X)X - B(X)X)) + \alpha^2\,\mathrm{tr}(Y^T U(X) Y)`, if `\mathrm{tr}(Y^T U(X) Y) = 0` while `\mathrm{tr}(Y^T(U(X)X - B(X)X)) \ne 0`, the function is non-constant affine in `\alpha` and has no minimum on `\mathbb{R}`.
- **Counterexample and formalization**: `counterexample_emergency_non_strict_curvature` (`Counterexamples.lean`) exhibits `n = 3, p = 1`, `equalWeights 3`, `\delta_{ij} = 1` (`i \ne j`), `X = (-3/8, 0, 3/8)^T` (`\sigma_2(X) = 9 > 1`), and `Y = (-1, 0, 1)^T`, where `\mathrm{tr}(Y^T U(X) Y) = 0` and `\xi(X + \alpha Y, X) = \xi(X, X) - (8/3)\alpha`. `xi_add_emergencyStepScale_le_zero` (`Majorization.lean`) requires `0 < (Yᵀ * matU W Delta X * Y).trace`.

### 7. Leading factor of `2` in Equation `(26b)` (`stress2.tex`, line 540)

- **Source text**: Equation `(26b)` writes `\mathcal{D}\eta_2^2(X)=2\sum\sum w_{ij}\mathcal{D}d_{ij}^2(X) -2\overline{d}(X)\sum\sum w_{ij}\mathcal{D}d_{ij}(X)`.
- **Note**: Since `\eta_2^2(X) = \eta_1^2(X) - \overline{d}(X)^2` and `\mathcal{D}\eta_1^2(X) = \sum\sum w_{ij}\mathcal{D}d_{ij}^2(X) = 2 V X` (`(28a)`), the leading factor `2` in `(26b)` would produce `4 V X` rather than the `2 V X` written in Equation `(28b)` (`\mathcal{D}\eta_2^2(X) = 2(V - M(X))X`, line 552).
- **Counterexample and formalization**: `counterexample_eta2Sq_grad_factor_two` (`Counterexamples.lean`) shows at `X = (0, 1, 2)^T` with `equalWeights 3` that `(4 V X - 2 M(X) X)_{0,0} = -20/9 \ne -2/9 = (2(V - M(X))X)_{0,0}`. `hasFrobeniusGrad_eta2Sq` (`Derivatives.lean`) proves `\mathcal{D}\eta_2^2(X) = 2(V - M(X))X`.

### 8. Column centering and kernel condition in Equation `(29)` and the Section 5 Theorem (`stress2.tex`, lines 556–565)

- **Source text**: Equation `(29)` and the Section 5 Theorem state that `X = U(X)^+ B(X) X` if and only if `\mathcal{D}\sigma_2(X) = 0`, without stating column centering of `X` or `\ker(U(X)) = \mathrm{span}\{\mathbf{1}\}`.
- **Note**: Because `U(X) \mathbf{1} = 0` and `B(X) \mathbf{1} = 0`, `\mathcal{D}\sigma_2(X) = 0` is equivalent on `\{\eta_2^2(X) > 0, d_{ij}(X) > 0\}` to `U(X) X = B(X) X`. Since `U(X)^+ U(X)` is the orthogonal projection onto `\ker(U(X))^\perp`, `U(X)^+ B(X) X = U(X)^+ U(X) X` equals `X` if and only if every column of `X` is orthogonal to `\ker(U(X))`. When `X` has nonzero column mean (`\mathbf{1}^T X \ne 0`), or when `\sigma_2(X) > 1` or a disconnected weight graph enlarges `\ker(U(X))` beyond `\mathrm{span}\{\mathbf{1}\}`, a stationary point `X` need not be a fixed point of `U(X)^+ B(X) X`.
- **Counterexample and formalization**: `counterexample_stationary_not_fixed_uncentered` (`X = (1/4, 1, 7/4)^T`, `\sigma_2(X) = 1`) and `counterexample_stationary_not_fixed_centered` (centered `X = (-1, 0, 1)^T`, `\Delta = 0`, `\sigma_2(X) = 9`) in `Counterexamples.lean` construct explicit regular stationary points that are not fixed points of `smacof2Step`. `fderiv_sigma2_eq_zero_iff_smacof2Step_eq_self` and `fderiv_sigma2_eq_zero_iff_smacof2Step_eq_self_of_connected` (`Derivatives.lean`) formalize the sharp equivalence under column centering and `\ker(U(X)) = \mathrm{span}\{\mathbf{1}\}` (which holds automatically when `W` is connected and `\sigma_2(X) < 1`).

## Source & Attribution

- **Title**: Majorizing Stress Formula Two
- **Author**: Jan de Leeuw
- **e-Print**: [arXiv:2407.18313v1](https://arxiv.org/abs/2407.18313) (`math.NA`, 2024-07-25)
- **Source file**: `stress2.tex`
- **License**: Public domain dedication under [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/) ([legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)), provided without warranties (Section 4(b) of CC0 1.0).
- **Adaptation notice**: Adapted into an AI-generated Lean 4 formalization; no endorsement by the original author is implied.

## Scope

This formalization proves all mathematical definitions, matrix identities, majorization inequalities, descent and convergence theorems, Fréchet derivative formulas, stationary-point characterizations, and Appendix R algebraic identities from Sections 1–5 and the Appendix of `stress2.tex` (`arXiv:2407.18313v1`) under standard Lean axioms. Numerical floating-point runs on the empirical Ekman (1954) and De Gruijter (1967) datasets in Section 6 are omitted; every theoretical statement and amended hypothesis is illustrated by exact rational witnesses and counterexamples in `Counterexamples.lean`.

## Module Map

| Source Section / Equations | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`(1)`–`(3)`), Section 3 (`(7)`–`(11)`), Appendix (`stress2`, `torgerson`) | `Papers/arxiv-2407.18313/Basic.lean` | `IsMDSWeights`, `IsMDSDissim`, `pairDist`, `dbar`, `rawStress`, `eta1Sq`, `eta2Sq`, `sigma1`, `sigma2`, `basisLaplacian`, `matV`, `matB`, `etaDeltaSq`, `matM`, `rayOptScale`, `pinv_eq_add_consensus_inv_sub`, `torgersonDoubleCentering_eq` |
| Section 2 (`(5)`–`(6)`, regular simplex & constant dissimilarities) | `Papers/arxiv-2407.18313/DeLeeuwStoop.lean` | `sigma1_div_sigma2_eq_eta2Sq_div_eta1Sq`, `equalWeights`, `deLeeuwStoop_oneDim_eta2Sq_bound`, `deLeeuwStoop_oneDim_sigma1_ge`, `deLeeuwStoop_oneDim_eq_attained`, `eta2Sq_eq_zero_of_equidistant`, `sigma2_eq_one_add_of_const_dissim`, `exists_sigma2_eq_one_of_const_dissim` |
| Section 4 (`(12)`–`(24)`, Dinkelbach, Lemma 4.2, Lemma 4.3, Theorem 4.1, emergency step) | `Papers/arxiv-2407.18313/Majorization.lean` | `omega`, `dinkelbach_lt_of_omega_lt`, `dinkelbach_le_of_omega_le`, `rayleighQuotient_lt_of_dinkelbachRayleigh_lt`, `omega_eq_trace_form`, `trace_matB_self_ge`, `trace_matM_self_le`, `xi`, `omega_le_xi`, `matU`, `posSemidef_matU_of_sigma2_le_one`, `matU_mul_pinv_mul_matB_eq_of_sigma2_lt_one`, `smacof2Step`, `sigma2_smacof2Step_le`, `smacof2Iter`, `antitone_sigma2_smacof2Iter`, `tendsto_sigma2_smacof2Iter`, `emergencyStepScale`, `xi_add_emergencyStepScale_le_zero` |
| Section 5 (`(25)`–`(29)`, Section 5 Theorem) | `Papers/arxiv-2407.18313/Derivatives.lean` | `IsOpenRegularMDS`, `isOpen_isOpenRegularMDS`, `HasFrobeniusGrad`, `hasFrobeniusGrad_pairDist_sq`, `hasFrobeniusGrad_pairDist`, `hasFrobeniusGrad_rawStress`, `hasFrobeniusGrad_eta2Sq`, `hasFrobeniusGrad_sigma2`, `fderiv_sigma2_eq_zero_iff`, `smacof2Step_eq_self_implies_fderiv_zero`, `fderiv_sigma2_eq_zero_iff_smacof2Step_eq_self`, `ker_matU_eq_const_of_connected`, `fderiv_sigma2_eq_zero_iff_smacof2Step_eq_self_of_connected` |
| Formalization notes disproofs & joint non-vacuity witnesses | `Papers/arxiv-2407.18313/Counterexamples.lean` | `counterexample_stress_numerator_sign`, `counterexample_const_dissim_min_attained`, `counterexample_omega_missing_sigma2_factor`, `counterexample_matM_ineq_at_zero`, `counterexample_thm_main_without_regularity`, `counterexample_emergency_non_strict_curvature`, `counterexample_eta2Sq_grad_factor_two`, `counterexample_stationary_not_fixed_uncentered`, `counterexample_stationary_not_fixed_centered`, `exists_joint_regular_smacof2_witness` |
| Top-level export | `Papers/arxiv-2407.18313.lean` | Re-exports all five modules in `namespace Papers.arxiv_2407_18313` |

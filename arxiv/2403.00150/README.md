# Exact Closed Forms for the Transmittance of Electromagnetic Waves in One-Dimensional Anisotropic Periodic Media (`arXiv:2403.00150v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Exact closed forms for the transmittance of electromagnetic waves in
one-dimensional anisotropic periodic media* by José Concepción Torres-Guzmán, Alfredo
Díaz-de-Anda, and Jesús Arriaga.

## Source & Attribution

- **Title**: *Exact closed forms for the transmittance of electromagnetic waves in one-dimensional anisotropic periodic media*
- **Author(s)**: José Concepción Torres-Guzmán, Alfredo Díaz-de-Anda, Jesús Arriaga
- **Copyright**: Copyright © 2024 José Concepción Torres-Guzmán, Alfredo Díaz-de-Anda, Jesús Arriaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00150 (`arXiv:2403.00150v1`); arXiv physics.optics (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, analytical derivation, transfer-matrix power-reduction theorem
(Method A and Method B), dispersion regime, `2 × 2` block-symmetry theorem, reflection/transmission
formula, and Appendix C media specialization in `periodic-optic-rev2.tex`
(`arXiv:2403.00150v1`, Sections 2–6 and Appendices A–C) is formalized inside
`namespace Papers.arxiv_2403_00150` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

Five localized statement discrepancies in the preprint—Eq. (39), Eq. (47), Section 5 line 555,
Appendix A lines 1041–1049, and Appendix B lines 1343–1347—are formally witnessed by concrete
counterexample theorems under standard Lean axioms and cleanly repaired in [Formalization Notes](#formalization-notes).
In addition, Eq. (107) (`periodic-optic-rev2.tex:1578`) prints `\tilde\epsilon\mu_v - \tilde\rho\tilde\rho'`
in its 1-based `(4, 3)` (0-based `(3, 2)`) entry while using `\tilde\epsilon\mu_v - \tilde\alpha^2` in its other three
$k_x^2$-dependent entries; since $\rho = i\tilde\alpha I$ and $\rho' = -i\tilde\alpha I$ satisfy
$\rho_{33}\rho'_{33} = \tilde\alpha^2$, `chiralDelta` uses `ε_tilde * μ_v - α_tilde ^ 2` uniformly.

Two non-theorem aspects of the source are reflected faithfully:
- The narrative remark in Section 4 (`periodic-optic-rev2.tex:489-497`) mentioning the Lie product
  formula and Baker–Campbell–Hausdorff series for non-commuting matrices is expository background and
  not proved as a theorem.
- The multi-frequency numerical plots in Figures 1–6 are graphical illustrations across frequency
  sweeps rather than finite sampled arrays; the exact symbolic optical systems underlying Figure 1
  (coupled uniaxial layers) and Figure 2 (Faraday-active layers) are instantiated end-to-end and
  verified for all nonzero frequencies $\omega$ and cell counts $N \ge 5$ via
  `fig1_pipeline_instantiation` and `fig2_pipeline_instantiation`.

## Shared Mathematical Carriers

Statements and proofs build on canonical upstream carriers across `Mathlib`, `TauCeti`, and
`PaperLib`:

- Characteristic polynomials and Cayley–Hamilton: `Matrix.charpoly`, `Matrix.aeval_self_charpoly`
  (`Mathlib.LinearAlgebra.Matrix.Charpoly.Basic`) and `Matrix.principalMinorSum`,
  `Matrix.charpoly_fin_four` (`PaperLib.LinearAlgebra.Charpoly.PrincipalMinor`,
  `PaperLib.Analysis.ODE.QuarticRouthHurwitz`).
- Quartic Newton trace invariants and power reduction: `Matrix.quarticEta`, `Matrix.quarticZeta`,
  `Matrix.quarticTau`, `Matrix.quarticDelta0`, `Matrix.charpoly_fin_four_eq_newton`,
  `Matrix.cayleyHamilton_fin_four`, `Matrix.inv_charpoly_fin_four_of_det_eq_one`,
  `Matrix.even_charpoly_fin_four_iff`, `LinearRecurrence.tetranacciAlpha`–`tetranacciDelta`, and
  `LinearRecurrence.matrix_pow_eq_tetranacci_linearComb`
  (`PaperLib.LinearAlgebra.Matrix.QuarticPowerReduction`).
- Symmetric tetranacci recurrences and Leumer closed forms: `Polynomial.symmFibPoly` (via
  `Polynomial.Chebyshev.S` / `U` from `Mathlib.RingTheory.Polynomial.Chebyshev`),
  `LinearRecurrence.IsSymmTetranacciSeq`, `LinearRecurrence.symmTetranacciSeq`, closed forms for
  distinct, degenerate non-parabolic, and parabolic parameters, and Binet uniqueness
  (`PaperLib.Algebra.LinearRecurrence.SymmetricTetranacci`).
- Matrix exponential, determinant, and Pauli matrices: `NormedSpace.exp`, `Matrix.exp_conj`,
  `Matrix.exp_diagonal`, `Matrix.exp_neg`, `Matrix.exp_add_of_commute`
  (`Mathlib.Analysis.Normed.Algebra.MatrixExponential`), `Matrix.det_exp`
  (`TauCeti.Analysis.Normed.Algebra.MatrixExponential`), `hasDerivAt_exp_smul_const`
  (`Mathlib.Analysis.SpecialFunctions.Exponential`), and `TauCeti.pauli`
  (`TauCeti.LinearAlgebra.Matrix.Pauli`).

## Module Map

- `Papers/arxiv_2403_00150.lean`: top-level umbrella module re-exporting all five paper modules.
- `Papers/arxiv_2403_00150/Defs.lean`: `OpticalMatrix`, `quadrivector`, Berreman coefficients
  `berremanDenom`, `berremanF1`–`berremanF8`, `berremanDeltaOfRatio`, `berremanDelta`, transfer
  matrices `layerTransfer`, `unitCellTransfer`, `2 × 2` block decompositions `block11`–`block22`,
  `from2x2Blocks`, `pauliZ`, `LayerSymmType`, `IsLayerType`, `blockSymmJ`, and Section 6 field/matrix
  definitions (`incidentField`, `reflectedField`, `transmittedField`, `paperTransmittedFieldLiteral`,
  `auxPp`–`auxQs`, `reflectionDenom`, `reflectionMatrix`, `reflectance`, `transmissionMatrix`,
  `paperTransmissionMatrixLiteral`, `transmittance`).
- `Papers/arxiv_2403_00150/TransferRecurrence.lean`: constant-layer ODE differentiability and
  uniqueness (`hasDerivAt_layerTransfer_mulVec`, `eq_layerTransfer_mulVec_of_hasDerivAt_real`,
  `eq_layerTransfer_mulVec_of_hasDerivAt_complex`, `eq_layerTransfer_mulVec_of_hasDerivAt_Icc`),
  `N`-cell propagation (`unitCell_solution_of_hasDerivAt`, `nCell_ode_solution_eq_pow`), Method A
  (`methodACoeffs`, `unitCell_cayleyHamilton`, `unitCell_pow_methodA`, `methodA_coupled_recurrence`,
  `methodA_alpha_recurrence`), Section 5 dispersion (`symmCharPoly`, `dispersionS1`, `dispersionS2`,
  `isRoot_charpoly_exp_I_mul`, `exists_real_cos_eq_half_of_abs_le_two`,
  `exists_pureImag_re_zero_cos_eq_half_iff`, `exists_pi_add_pureImag_cos_eq_half_of_le_neg_two`,
  `erratum_line555_pureImaginary_counterexample`, `dispersionS2_eq_star_dispersionS1_of_lt`), and
  Method B closed forms and equivalence with Method A (`symmAlphaExt`, `existsUnique_symmAlphaExt_binet`,
  `methodBXiDistinct`, `methodBXiDeg`, `methodBXiParabolic`, `unitCell_pow_methodB_distinct`,
  `unitCell_pow_methodB_deg_nonparabolic`, `unitCell_pow_methodB_parabolic`, `methodB_eq_methodA`).
- `Papers/arxiv_2403_00150/BlockSymmetry.lean`: Section 4 even quartic criteria and diagonalization
  (`even_charpoly_trace_conditions`, `charpoly_of_even_traces`, `cayleyHamilton_of_even_traces`,
  `even_quartic_roots_nondeg`, `layerTransfer_eq_conj_diagonal`, `det_layerTransfer_of_even`),
  Appendix A block traces and eigenvector block reductions (`trace_cube_of_block_trace_zero`,
  `det_of_offDiagBlock_zero`, `nondeg_of_offDiagBlock_zero_iff`, `pauliZ_conj_neg_iff`,
  `pauliZ_conj_pos_iff`, `isLayerType_iff_blockSymmJ_conj`, `eigenBlock_eqs_of_diag`,
  `eigenvectorBlock_eq`, `invEigenvectorBlock_eq`), Appendix B interchange matrix
  `layerInterchangeW`, four-term trace expansion, unconditional `same_type_unitCellTransfer_trace_inv`,
  `same_type_quarticEta_eq_tau`, `inv_unitCellTransfer_charpoly`, and converse counterexamples
  (`erratum_appendixA_diag_product_converse_counterexample`,
  `erratum_appendixB_converse_counterexample`).
- `Papers/arxiv_2403_00150/ReflectanceTransmittance.lean`: Section 6 boundary elimination
  (`elim_etp_eq`, `elim_ets_eq`), forward and converse characterizations of `reflectionMatrix` and
  `transmissionMatrix` (`eq_reflectionMatrix_mulVec`, `transmittedField_eq_mulVec_of_reflectionMatrix`,
  `eq_transmissionMatrix_of_eq`, `eq_transmissionMatrix_mulVec`,
  `boundary_eq_iff_reflection_transmission`), normal-incidence energy conservation
  (`reflectance_add_transmittance_one_normal_p`, `reflectance_add_transmittance_one_normal_s`), and
  counterexamples (`erratum_eq39_transmittedField_counterexample`,
  `erratum_eq47_paperTransmissionMatrix_counterexample`).
- `Papers/arxiv_2403_00150/OpticalMediaExamples.lean`: Appendix C `Tr(Δ) = 0` criteria
  (`berremanDeltaOfRatio_diag_eq`, `berremanDelta_hasZeroDiag_of_eqs`), uniaxial, Faraday,
  anisotropic magnetic, and chiral examples (`berremanDelta_*OpticalMatrix`, `isLayerType_*Delta`,
  `*_mul_inv`, `*_eq_conj_diagonal`), Poynting flux unitarity, and Figure 1 / Figure 2 end-to-end
  instantiations (`fig1_pipeline_instantiation`, `fig2_pipeline_instantiation`).

## Formalization Notes

Source: José Concepción Torres-Guzmán, Alfredo Díaz-de-Anda, Jesús Arriaga, *Exact closed forms for
the transmittance of electromagnetic waves in one-dimensional anisotropic periodic media*,
`arXiv:2403.00150v1` (`arXiv:2403.00150v1`),
`periodic-optic-rev2.tex`.

Five localized statement discrepancies identified during formalization are documented below. Each
entry cites the exact compiled location in `periodic-optic-rev2.tex`, is witnessed by a public
counterexample theorem verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2403_00150`, and is accompanied by the repaired
definition or theorem used throughout the downstream formalization.

### 1. Section 6, Eq. (39) (, `periodic-optic-rev2.tex:697`): angle factor in the transmitted quadrivector

- **Source statement**: Defines the transmitted quadrivector as
  $$\Psi_t = \left(E_{tp}\cos\theta_2,\, \frac{E_{tp}}{Z_2},\, E_{ts},\, \frac{E_{ts}}{Z_2}\cos\theta_0\right)^T,$$
  writing $\cos\theta_0$ (the incident angle) rather than $\cos\theta_2$ (the substrate transmission
  angle) in the fourth entry, whereas the subsequent elimination coefficients in Eq. (43)
  (, lines 741–745) already use $\cos\theta_2 / Z_2$.
- **Discrepancy**: For oblique refraction with $\cos\theta_0 \neq \cos\theta_2$, substituting the
  literal expression into $\Psi_t = \mathbf{T}_c^N (\Psi_i + \Psi_r)$ is inconsistent with the
  reflection matrix $\mathbf{r}$ in Eqs. (42)–(43).
- **Counterexample in Lean**: `Papers.arxiv_2403_00150.erratum_eq39_transmittedField_counterexample`
  (`Papers/arxiv_2403_00150/ReflectanceTransmittance.lean`), using `T = 1`, `Z₀ = Z₂ = 1`,
  `cosθ₀ = 1`, `cosθ₂ = 1 / 2`, and `s`-polarized unit incidence (`Eip = 0`, `Eis = 1`), shows
  `reflectionDenom T 1 1 1 (1 / 2) ≠ 0`, `Er = ![0, 1 / 3]`, `Etp = 0`, `Ets = 4 / 3`, and proves
  that `transmittedField` satisfies Eq. (38) while `paperTransmittedFieldLiteral` fails it in the
  fourth coordinate.
- **Formalized repair**: `Papers.arxiv_2403_00150.transmittedField` uses `Ets / Z₂ * cosθ₂`,
  yielding exact equivalence with the reflection/transmission matrix system in
  `Papers.arxiv_2403_00150.transmittedField_eq_mulVec_of_reflectionMatrix` and
  `Papers.arxiv_2403_00150.boundary_eq_iff_reflection_transmission`.

### 2. Section 6, Eq. (47) (, `periodic-optic-rev2.tex:776`): sign of `r_{pp}` in `t_{pp}`

- **Source statement**: Prints the `(1, 1)` entry of the `2 × 2` transmission matrix $\mathbf{t}$ as
  $$t_{pp} = Z_2\left[\left(T_{21}\cos\theta_0 + \frac{T_{22}}{Z_0}\right)(1 - r_{pp}) + r_{sp}\left(T_{23} - T_{24}\frac{\cos\theta_0}{Z_0}\right)\right],$$
  multiplying $T_{22}/Z_0$ by $(1 - r_{pp})$ instead of $(1 + r_{pp})$.
- **Discrepancy**: From the second row of $\Psi_t = \mathbf{T}_c^N (\Psi_i + \Psi_r)$ and Eq. (39),
  the second component of $\Psi_i + \Psi_r$ is $(E_{ip} + E_{rp})/Z_0$. Eliminating $\mathbf{E}_r =
  \mathbf{r}\mathbf{E}_i$ gives $(1 + r_{pp})$ on $T_{22}/Z_0$, while the literal $(1 - r_{pp})$
  violates both $\mathbf{E}_t = \mathbf{t}\mathbf{E}_i$ and energy conservation $R_p + T_p \le 1$.
- **Counterexample in Lean**:
  `Papers.arxiv_2403_00150.erratum_eq47_paperTransmissionMatrix_counterexample`
  (`Papers/arxiv_2403_00150/ReflectanceTransmittance.lean`), at a normal-incidence single interface
  (`T = 1`, `cosθ₀ = cosθ₂ = 1`, `Z₀ = 1`, `Z₂ = 2`, `Eip = 1`, `Eis = 0`), proves `r 0 0 = -1 / 3`,
  true transmitted amplitude `Etp = 4 / 3`, and `R_p + T_p = 1` for `transmissionMatrix`, whereas
  `paperTransmissionMatrixLiteral` produces `(tLiteral *ᵥ ![1, 0]) 0 = 8 / 3 ≠ Etp` and
  `1 < reflectance r 0 + transmittance tLiteral 1 2 1 1 0` (evaluating to `11 / 3`).
- **Formalized repair**: `Papers.arxiv_2403_00150.transmissionMatrix` uses
  `T 1 0 * cosθ₀ * (1 - rpp) + (T 1 1 / Z₀) * (1 + rpp)`, proved in
  `Papers.arxiv_2403_00150.eq_transmissionMatrix_of_eq`,
  `Papers.arxiv_2403_00150.eq_transmissionMatrix_mulVec`, and
  `Papers.arxiv_2403_00150.reflectance_add_transmittance_one_normal_p`.

### 3. Section 5 (`periodic-optic-rev2.tex:555`): Bloch phases when `s_ν < -2`

- **Source statement**: States in the regime of real trace parameters $s_\nu \in \mathbb{R}$ that
  "if $|s_\nu| > 2$, then $\phi_\nu$ is pure imaginary and describes exponentially decaying or
  increasing oscillations."
- **Discrepancy**: Under $\cos(\phi_\nu) = s_\nu / 2$ (Eq. (32), ), a pure
  imaginary $\phi_\nu = i y$ ($y \in \mathbb{R}$) yields $\cos(i y) = \cosh(y) \ge 1$, so solutions
  with $\operatorname{Re}(\phi_\nu) = 0$ exist if and only if $s_\nu \ge 2$. When $s_\nu < -2$
  (such as in the first photonic band gap), $s_\nu / 2 < -1$, so no pure imaginary $\phi_\nu$
  satisfies $\cos(\phi_\nu) = s_\nu / 2$; instead, solutions satisfy $\operatorname{Re}(\phi_\nu)
  \equiv \pi \pmod{2\pi}$, e.g. $\phi_\nu = \pi + i \operatorname{arcosh}(-s_\nu / 2)$.
- **Counterexample in Lean**: `Papers.arxiv_2403_00150.erratum_line555_pureImaginary_counterexample`
  (`Papers/arxiv_2403_00150/TransferRecurrence.lean`), together with
  `Papers.arxiv_2403_00150.not_exists_pureImag_cos_eq_half_of_lt_neg_two`, constructs an explicit
  unimodular symmetric $4 \times 4$ matrix `T_c` with real invariants `η = -7`, `ζ = 14` and
  `s₁ = -3 < -2`, `s₂ = -4 < -2`, proving no `φ : ℂ` with `φ.re = 0` satisfies `cos φ = s_ν / 2`.
- **Formalized repair**: `Papers.arxiv_2403_00150.exists_pureImag_re_zero_cos_eq_half_iff`
  characterizes pure imaginary phases by `2 ≤ s`, and
  `Papers.arxiv_2403_00150.exists_pi_add_pureImag_cos_eq_half_of_le_neg_two` constructs the sharp
  solution `φ = π + i * arcosh (-s / 2)` for all `s ≤ -2` (giving eigenvalues `exp (± i φ)` in
  `erratum_line555_pureImaginary_counterexample`).

### 4. Appendix A (`periodic-optic-rev2.tex:1041–1049`): diagonal products vs. Type I / II block symmetry

- **Source statement**: Considers the condition that $\Delta_{12}\Delta_{21}$ and
  $\Delta_{21}\Delta_{12}$ both have zero off-diagonal entries when $\operatorname{Tr}\Delta_{11}
  = \operatorname{Tr}\Delta_{22} = 0$, and states: "This option in turn implies that both matrices,
  $\mathbb\Delta_{12}$ and $\mathbb\Delta_{21}$, either have zero diagonal elements or both have
  zero off-diagonal elements."
- **Discrepancy**: The forward implication holds (every Type I or Type II matrix satisfies
  $\operatorname{Tr}\Delta = \operatorname{Tr}\Delta^3 = 0$), and the product condition
  guarantees $\operatorname{Tr}(\Delta^3) = 0$ when $\Delta_{11}, \Delta_{22}$ have zero diagonal,
  but the converse stated above does not hold: an invertible pair of off-diagonal blocks $\Delta_{12},
  \Delta_{21}$ can satisfy $\Delta_{12}\Delta_{21} = \Delta_{21}\Delta_{12} = I_2$ while neither
  block has zero diagonal or zero off-diagonal entries.
- **Counterexample in Lean**:
  `Papers.arxiv_2403_00150.erratum_appendixA_diag_product_converse_counterexample`
  (`Papers/arxiv_2403_00150/BlockSymmetry.lean`) constructs a concrete non-degenerate $4 \times 4$
  matrix `Δ` with all four `2 × 2` blocks nonzero, zero-diagonal blocks `Δ₁₁`, `Δ₂₂`, diagonal
  products `Δ₁₂ Δ₂₁ = I₂` and `Δ₂₁ Δ₁₂ = I₂`, `(Δ ^ 3).trace = 0`, `Δ.det ≠ 0`, and
  `((Δ ^ 2).trace)^2 ≠ 16 * Δ.det`, which satisfies neither `IsLayerType Δ .typeI` nor
  `IsLayerType Δ .typeII`.
- **Formalized scope**: The sufficient criteria (`IsLayerType.trace_zero`,
  `IsLayerType.trace_cube_zero`, and `trace_cube_of_block_trace_zero`) are proved unconditionally.

### 5. Appendix B (`periodic-optic-rev2.tex:1343–1347`): necessity of matching layer types for `Tr(T_c) = Tr(T_c⁻¹)`

- **Source statement**: After expanding $\operatorname{Tr}\mathbf{T}_c$ and
  $\operatorname{Tr}\mathbf{T}_c^{-1}$ in Eqs. (86) and (88) (–),
  states that exchanging $\mathbb{K}_j$ and $\mathbb{K}_j^{-1}$ leaves the trace invariant "only if
  $\iota_1$ and $\iota_2$ have the same sign, i.e. if the off-diagonal matrices $\mathbb\Delta_{12}$
  and $\mathbb\Delta_{21}$ in both layers are of the same type. Only in this case we have Tr
  $\mathbf{T}_c$ = Tr $\mathbf{T}_c^{-1}$."
- **Discrepancy**: While matching symmetry types ($\iota_1 = \iota_2$) is sufficient for
  $\operatorname{Tr}(T_c) = \operatorname{Tr}(T_c^{-1})$ and $\eta(T_c) = \tau(T_c)$ identically
  across all parameters, the converse ("only if / only in this case") fails when mixed-type layers
  and thicknesses produce matching trace invariants (for instance, when $\mathbb{K}_j = \mathbb{K}_j^{-1}$).
- **Counterexample in Lean**:
  `Papers.arxiv_2403_00150.erratum_appendixB_converse_counterexample`
  (`Papers/arxiv_2403_00150/BlockSymmetry.lean`) constructs non-degenerate diagonalizable layers
  `Δ₁` (strictly Type I, `¬ IsLayerType Δ₁ .typeII`) and `Δ₂` (strictly Type II,
  `¬ IsLayerType Δ₂ .typeI`) with positive thicknesses `ℓ₁ = ℓ₂ = π` at `ω = 1` such that
  `(unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂).trace = (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂)⁻¹.trace` and
  `Matrix.quarticEta (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂) = Matrix.quarticTau (unitCellTransfer ω Δ₁ Δ₂ ℓ₁ ℓ₂)`.
- **Formalized scope**: The forward theorem (`same_type_unitCellTransfer_trace_inv` and
  `same_type_quarticEta_eq_tau`) is proved unconditionally for any two layers sharing a symmetry type.

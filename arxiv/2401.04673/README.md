# Formalization of `arXiv:2401.04673v2`: *Algebraic curves as a source of separable multi-Hamiltonian systems*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maciej Błaszak and Krzysztof Marciniak, *Algebraic curves as a source of
separable multi-Hamiltonian systems*, `arXiv:2401.04673v2` (DOI `10.46298/ocnmp.12861`,
*Open Communications in Nonlinear Mathematical Physics*, Proceedings of OCNMP-2024, Bad Ems).

## Source & Attribution

- **Title**: *Algebraic curves as a source of separable multi-Hamiltonian systems*
- **Author(s)**: Maciej Błaszak, Krzysztof Marciniak
- **Copyright**: Copyright © 2024 The author(s). Distributed under a Creative Commons Attribution 4.0 International License.
- **Source**: https://arxiv.org/abs/2401.04673 (`arXiv:2401.04673v2`); DOI: https://doi.org/10.46298/ocnmp.12861; *Open Communications in Nonlinear Mathematical Physics*, Proceedings: OCNMP Conference, Bad Ems (Germany), 23–29 June 2024 (March 5, 2024), `ocnmp:12861`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations reside in `namespace Papers.arxiv_2401_04673` and are built on canonical
Poisson operators and finite-dimensional differential calculus from
`PaperLib.Dynamics.NoncanonicalPoisson.Basic` (`Dynamics.partialDeriv`, `Dynamics.grad`,
`Dynamics.coordJacobianMatrix`, `Dynamics.noncanonicalHamiltonianVec`,
`Dynamics.noncanonicalBracket`, `Dynamics.IsSkewSymmetricOperatorField`, `Dynamics.jacobiator`,
`Dynamics.SatisfiesJacobiIdentity`, `Dynamics.IsPoissonOperatorField`, `Dynamics.IsCasimirInvariant`,
`Dynamics.stdSymplecticMatrix2D`) together with `Mathlib`.

Every result across Sections 2–6 and the Appendix—Lemmas 1–3, Theorem 4, Example 5,
Definition 6, Theorem 7, Definition 8, Remark 9, Example 10, Theorems 11–12, Corollary 13, and
Examples 14–15—is proved with **zero `sorry`s** under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`). Five formula discrepancies in the source preprint are
accompanied by compiling counterexamples and verified sharp repairs in
[Formalization Notes](#formalization-notes) below.

## Module Map

| Module | Source Coverage (`main.tex`) | Key Formalized Declarations |
| :--- | :--- | :--- |
| [`PlanarPoisson.lean`](Papers/arxiv_2401_04673/PlanarPoisson.lean) | Section 2, Lemmas 1–3, eqs. (4)–(18), log & canonical Darboux cases | `planarPoissonMatrix`, `skewSymmetric_eq_planarPoissonMatrix`, `isPoissonOperatorField_planarPoissonMatrix`, `IsPlanarDarbouxChart`, `monomialDarboux1`, `monomialDarboux2`, `not_exists_monomialDarboux_one_one`, `isPlanarDarbouxChart_log_one_one`, `isPlanarDarbouxChart_log_abs_one_one`, `canonicalMonomialTransform`, `monomialDarboux1_transition`, `monomialDarboux2_transition` |
| [`IntegrableCurves.lean`](Papers/arxiv_2401_04673/IntegrableCurves.lean) | Section 3, Theorem 4, Subsection 3.2, eqs. (19)–(35) | `productPoissonMatrix`, `canonicalPoissonMatrix`, `paramJacobian`, `involution_of_separation_curve`, `hamiltonianLieDeriv_eq_zero_of_separation_curve`, `additiveGeneratingFunction`, `additive_hj_separation`, `hj_linearized_hamiltonianVec`, `benenti_orthogonality_row`, `benenti_orthogonality_col`, `benentiHamiltonian`, `benentiHamiltonian_solves_curve`, `benentiHamiltonian_involution`, `companionMatrix`, `companionMatrixInv`, `companionMatrix_mul_inv`, `benentiElementaryPotential_eq_pow_mulVec`, `benentiPotential_poly_eq_sum` |
| [`CurveEquivalence.lean`](Papers/arxiv_2401_04673/CurveEquivalence.lean) | Section 4, eqs. (36)–(39), Example 5, eqs. (40)–(45) | `diagCoordTransform`, `diagCoordTransform_pushes_forward_poisson`, `noncanonicalBracket_comp_diagCoordTransform`, `monomialDarbouxMap`, `monomialDarbouxInv`, `monomialDarboux_transition`, `hyperellipticCurve`, `monomialPowerDarbouxMap`, `hyperellipticCurve_shear_transform`, `hyperellipticCurve_shear_hamiltonian`, `hyperellipticCurve_dual_transform` |
| [`StackelTransform.lean`](Papers/arxiv_2401_04673/StackelTransform.lean) | Section 5, Definition 6, Theorem 7, Definition 8, Remark 9, eqs. (46)–(66) | `AreStackelConjugate`, `invariantLeaf`, `stackelMatrix`, `stackelTransform_grad`, `stackelTransform_hamiltonianVec`, `stackelTransform_hamiltonianVec_inv`, `IsReciprocalTimeChange`, `reciprocal_transform_solutions`, `affineHamiltonian`, `hyperellipticBiparamCurve`, `benentiBiparamHamiltonian`, `stackelMatrix_benenti`, `remark1_dual_to_benenti`, `witness_benenti_stackelConjugate`, `witness_reciprocal_transform_solutions` |
| [`HenonHeilesExample.lean`](Papers/arxiv_2401_04673/HenonHeilesExample.lean) | Section 5, Example 10, eqs. (67)–(69) | `henonHeilesCurve`, `sepToViete`, `vieteToFlat`, `henonHeilesVieteHam`, `henonHeilesHam`, `henonHeilesDualHam`, `henonHeilesStackelMatrix`, `henonHeiles_mem_invariantLeaf_iff`, `henonHeiles_flat_solves_curve`, `henonHeiles_hamiltonianVec_transform`, `henonHeiles_hamiltonianVec_inv_transform`, `henonHeiles_reciprocal_timeChange`, `witness_henonHeiles_example2` |
| [`ExtendedPhaseSpace.lean`](Papers/arxiv_2401_04673/ExtendedPhaseSpace.lean) | Section 6, eq. (74), $(2n + m\alpha)$-dim phase space and $\pi_0$ | `extLamIdx`, `extMuIdx`, `extCasimirIdx`, `extLamCoord`, `extMuCoord`, `extCasimirCoord`, `extPhaseCoord`, `piZeroMatrix`, `isPoissonOperatorField_piZeroMatrix`, `noncanonicalBracket_piZeroMatrix_apply`, `isCasimirInvariant_piZeroMatrix_casimir` |
| [`MiuraMaps.lean`](Papers/arxiv_2401_04673/MiuraMaps.lean) | Section 6, eqs. (71)–(72), (77)–(83) | `blockPoly`, `blockSeparationCurve`, `shiftedBlockPoly`, `shiftedBlockSeparationCurve`, `miuraParamForward`, `miuraParamInverse`, `blockSepMatrix`, `eq_of_blockSeparationCurve_eq_zero`, `miuraMap`, `miuraInv`, `hbar_comp_miuraMap_eq_miuraParamForward`, `miuraInv_left_inv`, `h_comp_miuraInv_eq_miuraParamInverse`, `miuraInv_right_inv` |
| [`MiuraDerivatives.lean`](Papers/arxiv_2401_04673/MiuraDerivatives.lean) | Appendix (Jacobian and implicit-differentiation identities for Theorem 11) | `partialDeriv_pow_coord`, `shift_coeff_mul_inv_pow`, `coordJacobianMatrix_miuraInv_mulVec_extLam`, `coordJacobianMatrix_miuraInv_mulVec_extMu`, `coordJacobianMatrix_miuraInv_mulVec_extCasimir_lt`, `coordJacobianMatrix_miuraInv_mulVec_extCasimir_ge`, `partialDeriv_muBar_shifted_separation_eq`, `partialDeriv_mu_separation_eq`, `partialDeriv_lamBar_shifted_separation_eq`, `partialDeriv_lam_separation_eq` |
| [`MiuraTheoremSix.lean`](Papers/arxiv_2401_04673/MiuraTheoremSix.lean) | Section 6 & Appendix, Theorem 11 | `partialDeriv_hbar_mu`, `partialDeriv_hbar_lam`, `shiftedBlock_involution`, `miura_preserves_hamiltonianVec`, `miura_preserves_hamiltonianVec_nondegenerate_witness` |
| [`MultiHamiltonian.lean`](Papers/arxiv_2401_04673/MultiHamiltonian.lean) | Section 6, Theorem 12, eqs. (84)–(87) | `multiHamiltonianPoissonMatrix`, `multiHamiltonianPoissonMatrix_eq_pushforward`, `differentiableAt_miuraMap`, `differentiableAt_miuraInv`, `miuraMap_comp_miuraInv_eventuallyEq`, `h_comp_miuraInv_eventuallyEq_hbar`, `jacobiator_pushforward_eq_zero`, `multiHamiltonianPoissonMatrix_jacobiator_eq_zero`, `multiHamiltonian_representation_casimir`, `multiHamiltonian_representation_ham`, `extendedHam`, `multiHamiltonian_representation_unified` |
| [`BiHamiltonianChains.lean`](Papers/arxiv_2401_04673/BiHamiltonianChains.lean) | Section 6, Corollary 13, eq. (88), and limit cases $m = n$, $m = 1$ | `multiHamiltonianPoissonMatrix_mulVec_grad_casimir_eq_zero`, `multiHamiltonianPoissonMatrix_mulVec_grad_topHam_eq_zero`, `biHamiltonian_chains`, `biHamiltonian_chain_count`, `multiHamiltonian_limit_m_eq_n`, `multiHamiltonian_limit_m_eq_one` |
| [`ExampleThree.lean`](Papers/arxiv_2401_04673/ExampleThree.lean) | Section 6, Example 14, eqs. (89)–(91) | `ex3Curve0`, `ex3Curve1`, `ex3Curve2`, `ex3_miura1_curve`, `ex3_miura2_curve`, `ex3Ham1`, `ex3Ham2`, `ex3Vec1`, `ex3Vec2`, `ex3Pi0`, `ex3Pi1`, `ex3Pi2`, `ex3_bihamiltonian_chain_01`, `ex3_bihamiltonian_chain_02`, `ex3_bihamiltonian_chain_12`, `ex3_involution` |
| [`ExampleFour.lean`](Papers/arxiv_2401_04673/ExampleFour.lean) | Section 6, Example 15 (two-block bi-Hamiltonian curves and chains) | `ex4Curve0`, `ex4Curve1`, `ex4_miura1_curve`, `ex4Ham1`, `ex4Ham2`, `ex4Vec1`, `ex4Vec2`, `ex4Pi0`, `ex4Pi1`, `ex4_bihamiltonian_chain_1`, `ex4_bihamiltonian_chain_2`, `ex4_involution` |
| [`ExamplesPoissonPencil.lean`](Papers/arxiv_2401_04673/ExamplesPoissonPencil.lean) | Section 6, Poisson compatibility and Jacobi identity for Examples 14–15 | `ex3_pencil_isPoissonOperatorField`, `ex3Pi1_isPoissonOperatorField`, `ex3Pi2_isPoissonOperatorField`, `ex4_pencil_jacobiator_eq_zero`, `ex4Pi1_jacobiator_eq_zero` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2401_04673/ErrataCounterexamples.lean) | Block-curve links for Examples 14–15 and counterexamples for source discrepancies | `ex3Curve0_iff_blockSeparationCurve`, `ex3Curve1_iff_shiftedBlockSeparationCurve`, `ex3Curve2_iff_shiftedBlockSeparationCurve`, `ex4Curve0_iff_blockSeparationCurve`, `ex4Curve1_iff_shiftedBlockSeparationCurve`, and the five `erratum_*` theorems |
| [`../arxiv_2401_04673.lean`](Papers/arxiv_2401_04673/) | Root package export | Re-exports all 15 leaf modules |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2401.04673v2`), five
substantive formula discrepancies were identified in compiled displays. Each discrepancy is
accompanied by an explicit counterexample theorem under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in [`ErrataCounterexamples.lean`](Papers/arxiv_2401_04673/ErrataCounterexamples.lean)
together with the verified sharp repair used to prove all downstream results.

### 1. Inverse Miura parameter index in eq. (81) (`main.tex:1305`)

- **Printed statement (`arXiv:2401.04673v2`, `main.tex:1305`)**: Inverting the forward Miura
  parameter relation in eq. (80) (`main.tex:1291-1295`), the fourth line of eq. (81) prints
  $h_i^{(k)} = \bar{c}_{n - i + 1}^{(k)}$ for $i = n_k - s + 1, \ldots, n_k$.
- **Analysis and repair**: Under the standing multi-block hypotheses ($m \ge 2$,
  $1 \le \alpha \le \min_l n_l$, and $n = n_1 + \dots + n_m$), every block satisfies
  $n - n_k \ge \alpha$, so for all $i \le n_k$ the index $n - i + 1$ strictly exceeds $\alpha$ and
  falls outside the Casimir index range $\{1, \ldots, \alpha\}$ of
  $\bar{c}_1^{(k)}, \ldots, \bar{c}_\alpha^{(k)}$. Inverting $\bar{c}_j^{(k)} = h_{n_k - j + 1}^{(k)}$
  ($1 \le j \le s$) in eq. (80) yields $j = n_k - i + 1$, giving the sharp repair
  $h_i^{(k)} = \bar{c}_{n_k - i + 1}^{(k)}$ for $i = n_k - s + 1, \ldots, n_k$.
- **Formalized counterexamples and repair**:
  - `Papers.arxiv_2401_04673.erratum_mapinv_always_out_of_bounds` and
    `Papers.arxiv_2401_04673.erratum_mapinv_index_counterexample`
    ([`ErrataCounterexamples.lean`](Papers/arxiv_2401_04673/ErrataCounterexamples.lean)).
  - Sharp repair in [`MiuraMaps.lean`](Papers/arxiv_2401_04673/MiuraMaps.lean): `miuraParamInverse`,
    `miuraParamInverse_miuraParamForward`, `h_comp_miuraInv_eq_miuraParamInverse`, and
    `miuraInv_right_inv`.

### 2. Potential sign convention between eqs. (32)/(63) and eqs. (33)/(34) (`main.tex:671,706,716,1041`)

- **Printed statements (`arXiv:2401.04673v2`)**: Equation (32) (`main.tex:671`) writes
  $h_k = \frac{1}{2}\bm{\mu} A_k G_f \bm{\mu}^T + V_k^{(\sigma)}$ (and eq. (63) at
  `main.tex:1041` likewise writes $+ V_k^{(\sigma)}$), whereas eq. (33) (`main.tex:706`) defines
  $V_k = (-1)^{k+1} \sum_{i=1}^n \frac{\partial s_k}{\partial \lambda_i}
  \frac{\sigma(\lambda_i)}{\Delta_i}$ and eq. (34) (`main.tex:716`) states
  $\mathcal{V}^{(0)} = (0, \ldots, 0, -1)^T$.
- **Analysis and repair**: Solving the Benenti separation curve in eq. (31) (`main.tex:664-665`),
  $\sigma(\lambda) + \sum_{k=1}^n h_k \lambda^{n-k} - \frac{1}{2} f(\lambda)\mu^2 = 0$, via
  Lagrange–Vandermonde orthogonality gives $h_k = \frac{1}{2}\bm{\mu}^T A_k G_f \bm{\mu} - V_k$
  for literal eq. (33), and for $\sigma(\lambda) = 1$ gives $\mathcal{V}_k^{(0)} = +\delta_{kn}$.
  Equating eq. (32) (`+ V_k^{(\sigma)}`) with eq. (31) corresponds to the signed potential
  $V_k^{(\sigma)} = -V_k = (-1)^k \sum_{i=1}^n \frac{\partial s_k}{\partial \lambda_i}
  \frac{\sigma(\lambda_i)}{\Delta_i}$, which simultaneously restores
  $\mathcal{V}^{(0)} = (0, \ldots, 0, -1)^T$ in eq. (34).
- **Formalized counterexamples and repair**:
  - `Papers.arxiv_2401_04673.erratum_elementary_potential_sign_counterexample` and
    `Papers.arxiv_2401_04673.erratum_benenti_S3_plus_sign_counterexample`
    ([`ErrataCounterexamples.lean`](Papers/arxiv_2401_04673/ErrataCounterexamples.lean)).
  - Sharp repair in [`IntegrableCurves.lean`](Papers/arxiv_2401_04673/IntegrableCurves.lean): `benentiPotential`,
    `benentiPotentialSigned`, `benentiHamiltonian`, `benentiHamiltonian_solves_curve`,
    `benentiElementaryPotential_zero`, and `benentiPotential_poly_eq_sum`.

### 3. Right-hand side exponent in eq. (91) of Example 14 (`main.tex:1530-1531`)

- **Printed statement (`arXiv:2401.04673v2`, `main.tex:1528-1531`)**: In Example 14,
  the $s = 2$ Miura-transformed curve in eq. (91) prints
  $\widetilde{h}_1 \widetilde{\lambda} + \widetilde{h}_2 + \widetilde{c}_2 \widetilde{\lambda}^{-1}
  + \widetilde{c}_1 \widetilde{\lambda}^{-2} = \frac{1}{2}\widetilde{\lambda}^3 \widetilde{\mu}^2
  + \widetilde{\lambda}$.
- **Analysis and repair**: Dividing eq. (89) (`main.tex:1495-1496`),
  $c_2 \lambda^3 + c_1 \lambda^2 + h_1 \lambda + h_2 = \frac{1}{2}\lambda\mu^2 + \lambda^4$, by
  $\lambda^2$ under $\widetilde{\lambda} = \lambda$, $\widetilde{\mu} = \lambda^{-2}\mu$, and
  $(\widetilde{c}_1, \widetilde{c}_2, \widetilde{h}_1, \widetilde{h}_2) = (h_2, h_1, c_2, c_1)$
  transforms $\lambda^4$ to $\widetilde{\lambda}^2$, not $\widetilde{\lambda}$.
- **Formalized counterexample and repair**:
  - `Papers.arxiv_2401_04673.erratum_example3_jola2_rhs_counterexample`
    ([`ErrataCounterexamples.lean`](Papers/arxiv_2401_04673/ErrataCounterexamples.lean)).
  - Sharp repair in [`ExampleThree.lean`](Papers/arxiv_2401_04673/ExampleThree.lean): `ex3Curve2`, `ex3_miura2_curve`,
    and `ex3Curve2_iff_shiftedBlockSeparationCurve`.

### 4. Coefficient in the fourth component of $X_2$ in Example 14 (`main.tex:1653-1654`)

- **Printed statement (`arXiv:2401.04673v2`, `main.tex:1650-1655`)**: In Example 14,
  the fourth component of $X_2$ prints $-\frac{1}{8} x_2^3$.
- **Analysis and repair**: From $h_2 = \frac{1}{2} x_2 y_1 y_2 - \frac{1}{2} x_1 y_2^2 +
  \frac{1}{4} x_1^2 x_2^2 + \frac{1}{16} x_2^4 - \frac{1}{4} c_2 x_1 x_2^2 - \frac{1}{4} c_1 x_2^2$
  (`main.tex:1587-1589`) and $(\pi_0 d h_2)_4 = -\frac{\partial h_2}{\partial x_2}$, the
  derivative of $+\frac{1}{16} x_2^4$ contributes $-\frac{1}{4} x_2^3$, not $-\frac{1}{8} x_2^3$.
- **Formalized counterexample and repair**:
  - `Papers.arxiv_2401_04673.erratum_example3_X2_coeff_counterexample`
    ([`ErrataCounterexamples.lean`](Papers/arxiv_2401_04673/ErrataCounterexamples.lean)).
  - Sharp repair in [`ExampleThree.lean`](Papers/arxiv_2401_04673/ExampleThree.lean) and
    [`ExamplesPoissonPencil.lean`](Papers/arxiv_2401_04673/ExamplesPoissonPencil.lean): `ex3Vec2`,
    `noncanonicalHamiltonianVec_ex3Pi0_ex3Ham2`, `ex3_bihamiltonian_chain_01`,
    `ex3_bihamiltonian_chain_02`, `ex3_bihamiltonian_chain_12`, and
    `ex3Pi2_isPoissonOperatorField`.

### 5. Two expression discrepancies in $X_1$ and $X_2$ in Example 15 (`main.tex:1797-1803`)

- **Printed statements (`arXiv:2401.04673v2`, `main.tex:1797-1803`)**: In Example 15:
  (1) the third component of $X_1$ (`main.tex:1797-1799`) omits the term $-c_2 / x_1^2$; and
  (2) the second component of $X_2$ (`main.tex:1802`) prints
  $-\bigl(x_1 + \frac{x_2^2}{4 x_1^2}\bigr) y_2 + \frac{1}{2} x_2 y_1$.
- **Analysis and repair**: Since $h_1$ contains $-c_2 / x_1$ (`main.tex:1757`),
  $(\pi_0 d h_1)_3 = -\frac{\partial h_1}{\partial x_1}$ includes $-c_2 / x_1^2$. Since $h_2$
  contains $\bigl(-\frac{1}{2} x_1 - \frac{1}{8} \frac{x_2^2}{x_1}\bigr) y_2^2$
  (`main.tex:1758-1759`), $(\pi_0 d h_2)_2 = \frac{\partial h_2}{\partial y_2} =
  -\bigl(x_1 + \frac{1}{4}\frac{x_2^2}{x_1}\bigr) y_2 + \frac{1}{2} x_2 y_1$ has denominator
  $4 x_1$ rather than $4 x_1^2$. Using the printed expressions violates both $X_i = \pi_0 d h_i$
  and $\pi_1 d h_i = 0$.
- **Formalized counterexamples and repairs**:
  - `Papers.arxiv_2401_04673.erratum_example4_X1_c2_counterexample` and
    `Papers.arxiv_2401_04673.erratum_example4_X2_denom_counterexample`
    ([`ErrataCounterexamples.lean`](Papers/arxiv_2401_04673/ErrataCounterexamples.lean)).
  - Sharp repairs in [`ExampleFour.lean`](Papers/arxiv_2401_04673/ExampleFour.lean) and
    [`ExamplesPoissonPencil.lean`](Papers/arxiv_2401_04673/ExamplesPoissonPencil.lean): `ex4Vec1`, `ex4Vec2`,
    `noncanonicalHamiltonianVec_ex4Pi0_ex4Ham1`, `noncanonicalHamiltonianVec_ex4Pi0_ex4Ham2`,
    `ex4_bihamiltonian_chain_1`, `ex4_bihamiltonian_chain_2`, and
    `ex4_pencil_jacobiator_eq_zero`.

### Minor Notation and Prose Clarifications

In addition to the five substantive discrepancies above, `main.tex`
(`arXiv:2401.04673v2`) contains several purely notational or label slips in display text that the
formalization resolves directly to the intended formulas:

- **Eq. (18) (`main.tex:505,511`) and eq. (39) (`main.tex:793-795`)**: the second
  inverse component writes $\bar{\mu} = \bar{\lambda}^{\alpha_1 - 1}\bar{\mu}^{\alpha_1}$ (and
  similarly for $\alpha_2$ and $\bar{\mu}_i$) where the left-hand side is $\tilde{\mu}$ (or
  $\tilde{\mu}_i$), and `main.tex:793` omits the subscript on $\tilde{\mu}^{2-\alpha_1}$; formalized
  with the true inverse variables in `monomialDarboux1_transition_inv`,
  `monomialDarboux2_transition_inv`, and `monomialDarboux_transition`.
- **Theorem 4 proof (`main.tex:582-585`)**: the matrix product writes $\sum_{s=1}^n A_s^r \frac{\partial \varphi_k}{\partial \lambda_i}$
  with index $s$ on $A_s^r$ instead of $k$; formalized cleanly in `involution_of_separation_curve`.
- **Eq. (28) (`main.tex:640`)**: writes $\beta_j(\bm{\lambda}, \bm{\alpha}) = \frac{\partial W}{\partial \lambda_j}$
  instead of $\frac{\partial W}{\partial \alpha_j}$ (compare eq. (26) at `main.tex:628`); formalized
  in `additive_hj_separation`.
- **Eq. (57) (`main.tex:983`)**: writes $M_{b,a}$ in prose while eq. (54) and Definition 8
  (`main.tex:996`) write $M_{a,b}$; formalized via `invariantLeaf`.
- **Eq. (75) (`main.tex:1245`)**: writes $\bar{\pi}\, d\bar{h}_r^{(k)}$ with subscript $r$ instead
  of $i$ (`i = 1, ..., n_k`).
- **Eq. (89) (`main.tex:1495`)**: writes $h_1 \lambda_1$ with subscripted $\lambda_1$ on the planar
  curve instead of $h_1 \lambda$; formalized in `ex3Curve0`.
- **Example 15 (`main.tex:1724`)**: introduces $\pi_0$ in $(\bm{\lambda}, \bm{\mu}, \bm{c})$
  coordinates (`main.tex:1722`) while printing $\pi_0(\bm{x}, \bm{y}, \bm{c})$ (`main.tex:1724`);
  the matrix has the same constant canonical form in both charts.
- **Appendix (`main.tex:1977, 2098`)**: line 1977 prints $\bar{\mu}_p = \lambda_i^{-p}\mu_i$
  inline above the Jacobian pushforward display (which at `main.tex:1979-1981` uses $\lambda_p^{-s}$
  and $\lambda_p^{-s-1}$), and the block-derivative identity at `main.tex:2098` prints
  $\bar{\lambda}_i^{n_{k+s-j}}$ (subscripting $k+s-j$) instead of $\bar{\lambda}_i^{n_k + s - j}$.

## Building

From the repository root:

```bash
lake build
```

# Formalization of `arXiv:2410.11678v3` ("Strings as Hyper-Fractons")

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified while formalizing Erica Bertolini and Hyungrok Kim,
*"Strings as Hyper-Fractons"*, `arXiv:2410.11678v3` (`forme-frattoniche2.tex`).

### 1. Degree Condition in Proposition 2 (Section 2, Eq. (20), line 209)

- **Source location**: `arXiv:2410.11678v3`, `forme-frattoniche2.tex`, Section 2, Proposition 2
  (Eqs. (17)–(20), lines 191–210), and Appendix A (Eq. (77), lines 488–554).
- **Note**: In Proposition 2 (line 209), for a Gauss law of total derivative order $k$
  containing $m$ powers of the Laplacian (Eq. (18), line 198),
  $$\tilde{Y}^{i_1 \dots i_{k-2m} a}_A \Delta^m \partial_{i_1} \dots \partial_{i_{k-2m}} E^A = \rho^a,$$
  the statement asserts that moments of the form
  $\int_U d^d x \, |x|^{2n} x^{\langle j_1} \dots x^{j_l\rangle} \rho^a$
  are conserved whenever $n < m$ or $l + n < k + m$. In Appendix A (lines 488–554), the proof
  relabels the number of non-Laplacian derivatives as $k_{\mathrm{App}} = k - 2m$ and establishes
  the sharp bound $m > n$ or $k_{\mathrm{App}} + m > l + n$ (Eq. (77), line 552), i.e.,
  $$n < m \quad \text{or} \quad l + n < k - m$$
  (equivalently $n < m$ or $l + n < r + m$ where $r = k - 2m$). When $m \ge 1$, the printed
  condition $l + n < k + m$ is strictly weaker than $l + n < k - m$ and admits non-conserved
  moments.
- **Counterexample**: Consider the Poisson Gauss law ($m = 1$, $r = k - 2m = 0$, $k = 2$,
  $\Delta E = \rho$) in any dimension $d \ge 1$, with $l = 0$, $n = 1$, and harmonic polynomial
  $H(x) = 1 \in \mathcal{H}_0(\mathbb{R}^d)$. Then $l + n = 1 < 3 = k + m$, so the printed
  inequality holds, whereas $n = 1 \not< 1 = m$ and $l + n = 1 \not< 1 = r + m$. Because
  $\Delta(|x|^2) = 2d \neq 0$, integrating by parts yields
  $$\int_{\mathbb{R}^d} |x|^2 \Delta E(x) \, dx = 2d \int_{\mathbb{R}^d} E(x) \, dx,$$
  which is nonzero for every $E \in C^2_c(\mathbb{R}^d)$ with $\int_{\mathbb{R}^d} E(x)\,dx \neq 0$
  (consistent with Section 4.1, Eq. (41), line 327, which restricts $n \in \{0, \dots, m - 1\}$).
  Formalized in `Papers/arxiv_2410_11678/PolyharmonicCriterion.lean` as
  `prop_type_A_criterion_literal_counterexample`.
- **Amended formalization**: `prop_type_A_criterion` in
  `Papers/arxiv_2410_11678/PolyharmonicCriterion.lean` proves conservation under the exact
  Appendix A condition $n < m \lor l + n < r + m$ ($r = k - 2m$).

### 2. Relative Sign in Table 1, Row 4 (Section 1, line 61)

- **Source location**: `arXiv:2410.11678v3`, `forme-frattoniche2.tex`, Section 1, Table 1
  (line 61), compared with Section 3.2 (Eq. (34), line 295).
- **Note**: In Table 1, Row 4 (traceless vector-charge theory, $\partial_i E^{ij} = \rho^j$
  with $E^{ij} = E^{\langle ij\rangle}$), the degree-2 conserved vector moment is printed with a `+`
  sign as
  $$(\vec{x} \cdot \vec{\rho}) \vec{x} + \frac{1}{2} x^2 \vec{\rho},$$
  whereas Section 3.2 (Eq. (34), line 295) writes the conserved moment $Q^{(2)i}$ with a relative `-` sign:
  $$Q^{(2)i} = \int_U d^d x \, \left[ |x|^2 \rho^i - 2 (\rho \cdot x) x^i \right] = -2 \int_U d^d x \, \left[ (\vec{x} \cdot \vec{\rho}) x^i - \frac{1}{2} |x|^2 \rho^i \right].$$
  Only the relative `-` sign yields a conformal Killing polynomial $M_j(x) = |x|^2 \delta_{ij} - 2 x^i x^j$
  (`IsConformalKillingPoly`); the `+`-sign combination fails to vanish in general.
- **Counterexample**: Formalized in `Papers/arxiv_2410_11678/VectorChargeFractons.lean` as
  `table1_tracelessVector_plus_sign_counterexample`, which constructs for every spatial dimension
  $d \ge 2$ a smooth ($C^\infty$) compactly supported traceless symmetric rank-2 electric field
  $E : \mathbb{R}^d \to \square^{\vee 2}$ such that
  $\int_{\mathbb{R}^d} [(\vec{x} \cdot \vec{\rho}) x^i + \frac{1}{2} |x|^2 \rho^i] \, dx \neq 0$.
- **Amended formalization**: `tracelessSym2_vectorCharge_conserved` in
  `Papers/arxiv_2410_11678/VectorChargeFractons.lean` proves conservation of all four moments of
  Section 3.2 (Eqs. (33)–(34), lines 290–296), including $Q^{(2)i}$ with the relative `-` sign.

### 3. Radial Weight Exponent in Section 4.1 (Eq. (41), line 327)

- **Source location**: `arXiv:2410.11678v3`, `forme-frattoniche2.tex`, Section 4.1
  (Eq. (41), lines 325–328).
- **Note**: For the polyharmonic Gauss law $\Delta^m E = \rho$, the conserved moments are
  printed as
  $$Q^{(l,n)i_1\dotso i_l} = \int_U \mathrm{d}^d x \, |x|^n x^{\langle i_1}\dotsm x^{i_l\rangle}\rho \qquad (l \in \mathbb{Z}_{\ge 0},\; n \in \{0, \dotsc, m-1\}),$$
  with radial exponent $|x|^n$ rather than $|x|^{2n}$ (compare Proposition 2, Eq. (20), at line 207
  and the harmonic decomposition of $\square^{\odot l}$ in Eqs. (38)–(40), lines 318–323). Only
  the even-power polynomial weight $|x|^{2n}$ satisfies $\Delta^m(|x|^{2n} H_l) = 0$ for all
  $0 \le n < m$; for odd $n$, $\Delta^m(|x|^n H_l)$ is nonzero even away from the origin.
- **Counterexample**: For $d = 2$, $m = 2$ ($\Delta^2 E = \rho$), $l = 0$
  ($H = 1 \in \mathcal{H}_0(\mathbb{R}^2)$), and $n = 1 < m$, the radial factor $|x|^1 = \|x\|$
  satisfies $\Delta\|x\| = \|x\|^{-1}$ and $\Delta^2\|x\| = \|x\|^{-3} > 0$ on
  $\mathbb{R}^2 \setminus \{0\}$. Integrating by parts against any smooth ($C^\infty$)
  compactly supported scalar field $E \ge 0$ supported inside $B(x_0, 1/2)$ with $\|x_0\| = 2$ and
  $E(x_0) = 1$ yields
  $$\int_{\mathbb{R}^2} \|x\| \Delta^2 E(x)\,dx = \int_{\mathbb{R}^2} \|x\|^{-3} E(x)\,dx > 0.$$
  Formalized in `Papers/arxiv_2410_11678/PFormElectrodynamics.lean` as
  `polyharmonic_literal_norm_pow_counterexample`.
- **Amended formalization**: `polyharmonic_conserved_moments` in
  `Papers/arxiv_2410_11678/PFormElectrodynamics.lean` proves conservation under the true
  polynomial radial weight $|x|^{2n}$ (`MvPolynomial.normSq (Fin d) ℝ ^ n`) for all
  $d, m, l \ge 0$ and $n < m$.

### 4. Minor Typographic Slips in `arXiv:2410.11678v3`

- **Section 2 (Eq. (20), line 207)**: The volume element is printed as `\mathrm d^{d-1}x` instead of
  `\mathrm d^d x`, and the first index is printed as `x^{\langle l_1}` instead of `x^{\langle j_1}`.
- **Section 3.1 (Eq. (23), line 231)**: The codomain branching is printed as
  $\square^{\vee k} \otimes \square^{\dot k} \to \mathbf{1}$ rather than
  $\square^{\vee k} \otimes \square^{\odot k} \to \mathbf{1}$.
- **Section 3.1 (Eq. (24), line 235)**: The domain of $Z$ is printed as
  $\square^{\vee k} \otimes \square^{\odot(l+2n-k)}$ rather than
  $\square^{\vee k} \otimes \square^{\odot(l-k)}$ (matching line 238).
- **Section 3.1 (Eq. (24), line 240)**: The codomain of $Z$ is printed as $\mathbf{1} \otimes \square^{\vee l}$
  rather than $\mathbf{1} \otimes \square^{\odot l}$ (compare Eq. (25), line 244).
- **Appendix A (Eq. (68), line 495)**: The right-hand monomial is printed as
  `x^{j_1}\dotsm x^{j_{1+2n}}` rather than `x^{j_1}\dotsm x^{j_{l+2n}}`.
- **Appendix A (Eq. (70), line 509)**: The subscript on $\tilde{P}$ is printed as
  `j'_1\dotso j'_{l+2m}` rather than `j'_1\dotso j'_{l+2n}`.
- **Appendix A (Eq. (72), line 520)**: The combinatorial prefactor for
  $\partial_{i_1}\dots\partial_{i_{k+2m}}(x^{j_1}\dots x^{j_{l+2n}})$ is printed as $\binom{l}{k}$
  rather than $\binom{l+2n}{k+2m}$.
- **Appendix A (line 526)**: The prose writes $\operatorname{diag}_{\square^{\wedge k}}$ instead of
  $\operatorname{diag}_{\square^{\vee k}}$ (compare Eq. (73), line 533).

## Source & Attribution

- **Title**: *Strings as Hyper-Fractons*
- **Author(s)**: Erica Bertolini, Hyungrok Kim
- **Copyright**: Copyright © 2025 Erica Bertolini, Hyungrok Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11678 (`arXiv:2410.11678v3`); DOI: https://doi.org/10.1007/JHEP10(2025)058; JHEP 2025, 58 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, and theorems in this formalization are proved in Lean 4
(`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry` placeholders and zero custom axioms.

The formalization covers all mathematical statements and derivations in `arXiv:2410.11678v3`
(`forme-frattoniche2.tex`, Sections 1.1–5 and Appendix A):

- **Section 1.1 (Eqs. (3a)–(3f), lines 84–98)**: Symmetrization, antisymmetrization, and
  traceless symmetrization on rank-$k$ tensors over $\mathbb{R}^d$, canonical $\mathrm{SO}(d)$
  representations ($\mathbf{1}$, $\square$, $\square^{\odot k}$, $\square^{\wedge k}$,
  $\square^{\vee k}$), and the $\mathrm{SO}(d)$-equivariant isomorphism
  `tracelessSymHarmonicEquiv` between $\square^{\vee k}$ and homogeneous harmonic polynomials
  $\mathcal{H}_k(\mathbb{R}^d)$.
- **Section 2 (Eqs. (4)–(20), lines 100–213) & Appendix A (Eqs. (67)–(77), lines 488–554)**:
  General $\mathrm{SO}(d)$-covariant Gauss laws (Eq. (4)), multipole charge moments (Eq. (7)),
  bounded-domain $k$-fold integration by parts and boundary surface-flux integrals
  (`domainBoundaryFlux`, `ibpFluxVectorField`, `setIntegral_domain_mul_iteratedPartial_eq`,
  `gaussLawMomentFluxField`, `chargeMoment_domain_gaussLawOp_eq_bulk_add_boundaryFlux`),
  Proposition 1 (Eqs. (8)–(16), formalized both on bounded Lipschitz domains $U \subseteq
  \mathbb{R}^d$ without compact support via `prop_type_B_criterion_lt_domain`,
  `prop_type_B_criterion_ge_domain`, `prop_type_B_criterion_of_annihilatesImageZ_domain`,
  `prop_type_B_criterion_domain_iff`, `IsLocallyConservedMomentProjector`, and
  `isLocallyConservedMomentProjector_iff_isConservedMomentProjector`, and on compactly supported
  $C^k$ fields via `prop_type_B_criterion_lt`, `prop_type_B_criterion_ge`,
  `prop_type_B_criterion_of_annihilatesImageZ`, and `prop_type_B_criterion_iff`), the threefold
  classification (`IsNonFractonic`, `IsFractonic`, `IsHyperFractonic`,
  `gaussLaw_classification_trichotomy`), and Proposition 2 (Eqs. (17)–(20), formalized as
  `prop_type_A_criterion` and `isHyperFractonic_of_laplacian_factor`) under the sharp Appendix A
  degree condition $n < m \lor l + n < r + m$ ($r = k - 2m$), accompanied by the compiling
  counterexample `prop_type_A_criterion_literal_counterexample` to the printed condition
  $l + n < k + m$ (see `## Formalization Notes`).
- **Section 3 (Eqs. (21)–(34), lines 214–298) & Table 1 (lines 46–67)**:
  - Section 3.1 totally traceless symmetric rank-$k$ scalar-charge theory
    (`tracelessSymScalarCharge_conserved_moment`, `tracelessSymScalarCharge_degree_bound`,
    `tracelessSymScalarCharge_poly_mem_iff`, `isFractonic_tracelessSymScalarKernel`) together with
    Pretko's rank-2 scalar-charge theory without trace constraint (`sym2_scalarCharge_conserved`,
    `isFractonic_sym2ScalarKernel`).
  - Section 3.2 traceless symmetric 2-tensor vector-charge theory (`tracelessSym2VectorChargeOp`,
    `tracelessSym2_vectorCharge_conserved`, `isConformalKillingPoly_deg0_iff`,
    `isConformalKillingPoly_deg1_iff`, `isConformalKillingPoly_deg2_iff`,
    `conformalKilling_poly_eq_zero_of_ge_three`, `isFractonic_tracelessSym2VectorKernel`), Pretko's
    vector-charge model without trace constraint (`sym2_vectorCharge_conserved`,
    `killing_poly_eq_zero_of_ge_two`, `isFractonic_sym2VectorKernel`), and the compiling
    counterexample `table1_tracelessVector_plus_sign_counterexample` to the `+` sign printed in
    Table 1, Row 4 (see `## Formalization Notes`).
- **Section 4 (Eqs. (35)–(65), lines 299–468)**:
  - Section 4.1 (Eqs. (35)–(42)) polyharmonic Gauss law $\Delta^m E = \rho$
    (`polyharmonic_poly_mem_iff`, `polyharmonic_conserved_moments`, `polyharmonic_harmonic_tower`,
    `poisson_harmonic_conserved`, `isHyperFractonic_polyharmonicKernel`), repairing the printed
    $|x|^n$ weight in Eq. (41) (line 327) to $|x|^{2n}$ and providing the compiling counterexample
    `polyharmonic_literal_norm_pow_counterexample` (see `## Formalization Notes`).
  - Section 4.2 (Eqs. (43)–(63)) $p$-form electrodynamics: action variation and Euler–Lagrange
    equations (`pFormLagrangianDensity`, `IsPFormEOM`, `pForm_gaussLaw_of_eom`), symmetric and
    traceless moment conservation (`pForm_conserved_sym_moments`, `pForm_conserved_traceless_moments`),
    Cartan highest-weight hook moments and hyper-fractonicity for $2 \le p \le d$
    (`cartanHookSubmodule`, `pForm_conserved_cartanHook_moments`, `isHyperFractonic_pFormKernel`),
    closed-string charge vanishing (`closed_string_charge_eq_zero`,
    `integral_mollifiedStringChargeDensity_eq_zero`), and the explicit Kalb–Ramond ($p = 2$)
    polynomial Poincaré-lemma cokernel equivalence and conserved multipole moments
    (`kalbRamondCokernelEquiv`, `kalbRamond_conserved_l0`, `kalbRamond_conserved_l1`,
    `kalbRamond_conserved_l2`, `kalbRamond_conserved_l3`, `kalbRamond_conserved_traceless`,
    `isHyperFractonic_kalbRamondKernel`).
  - Section 4.3 (Table 2, Eqs. (64)–(65)): exhaustive enumeration of all ten low-rank
    $\mathrm{SO}(d)$-irreducible operators (`lowRankOp*`), the $(2,1)$ hook projector and
    dimension threshold $d \le 2$ (`hookProjector`, `irrepHookTensor`,
    `irrepHookTensor_eq_bot_of_le_two`, `not_isHyperFractonic_table2Kernel_vectorHook_of_le_two`),
    classification (`isNonFractonic_maxwellKernel`, `table2_all_hyperFractonic`), and reducible
    double-divergence decomposition (`reducible_double_div_decomp`).
- **Section 5 (Eq. (66), lines 471–483)**: Instantaneous, bounded-domain surface-flux, and
  time-integrated multipole conservation from generalized matter-source continuity equations
  (`IsDipoleContinuity`, `continuity_charge_and_dipole_conserved`,
  `dipole_continuity_domain_conserved`, `IsSpacetimeDipoleContinuity`,
  `spacetime_continuity_charge_and_dipole_const`, `IsGeneralGaussContinuity`,
  `general_continuity_conserved_moment_rate`, `general_continuity_domain_moment_rate`,
  `general_continuity_domain_moment_rate_of_conserved`,
  `general_continuity_conserved_moment_const`).

## Section-to-Module Mapping

| Paper Section / Results | Lean Module | Key Declarations |
|---|---|---|
| Section 1.1 (Eqs. (3a)–(3f)) | `Papers/arxiv_2410_11678/TensorsAndReps.lean` | `symmetrize`, `antisymmetrize`, `tracelessSym2`, `tracelessSym3`, `tracelessSymTensor`, `trivialRep`, `definingRep`, `symPowerRep`, `extPowerRep`, `tracelessSymHarmonicEquiv` |
| Spatial calculus prerequisites | `Papers/arxiv_2410_11678/SpatialCalculus.lean` | `partialDeriv`, `iteratedPartial`, `laplacianField`, `polyharmonicOp`, `polyToField`, `coordMonomial`, `domainBoundaryFlux`, `ibpFluxVectorField`, `setIntegral_domain_mul_iteratedPartial_eq`, `integral_mul_iteratedPartial_eq` |
| Section 2 (Eqs. (4)–(16), Proposition 1) | `Papers/arxiv_2410_11678/GeneralGaussLaw.lean` | `gaussLawOp`, `chargeMoment`, `gaussLawMomentFluxField`, `contractionMapZ`, `AnnihilatesImageZ`, `chargeMoment_domain_gaussLawOp_eq_bulk_add_boundaryFlux`, `prop_type_B_criterion_lt_domain`, `prop_type_B_criterion_domain_iff`, `IsLocallyConservedMomentProjector`, `prop_type_B_criterion_lt`, `prop_type_B_criterion_ge`, `prop_type_B_criterion_iff`, `IsNonFractonic`, `IsFractonic`, `IsHyperFractonic`, `gaussLaw_classification_trichotomy` |
| Section 2 (Proposition 2, Eqs. (17)–(20)), Appendix A (Eqs. (67)–(77)) | `Papers/arxiv_2410_11678/PolyharmonicCriterion.lean` | `polyharmonic_traceless_annihilates_radial_harmonic`, `prop_type_A_criterion`, `isHyperFractonic_of_laplacian_factor`, `prop_type_A_criterion_literal_counterexample` |
| Intrinsic coordinate-frame bridges | `Papers/arxiv_2410_11678/SubrepKernels.lean` | `subrepCoordEquiv`, `dualCoordVec`, `chargeMoment_eq_univ_of_tsupport_subset`, `isConservedMomentProjector_of_lt` |
| Section 3.1 (Eqs. (21)–(28)), Table 1 Models 1–2 | `Papers/arxiv_2410_11678/FractonicExamples.lean` | `tracelessSymScalarCharge_conserved_moment`, `tracelessSymScalarCharge_degree_bound`, `tracelessSymScalarCharge_poly_mem_iff`, `sym2_scalarCharge_conserved`, `isFractonic_tracelessSymScalarKernel`, `isFractonic_sym2ScalarKernel` |
| Section 3.2 (Eqs. (29)–(34)) conformal Killing cokernel | `Papers/arxiv_2410_11678/ConformalKillingPolys.lean` | `IsConformalKillingPoly`, `annihilates_tracelessSym2_iff_isConformalKillingPoly`, `isConformalKillingPoly_deg0_iff`, `isConformalKillingPoly_deg1_iff`, `isConformalKillingPoly_deg2_iff` |
| Section 3.2 (Eqs. (29)–(34)), Table 1 Models 3–4 | `Papers/arxiv_2410_11678/VectorChargeFractons.lean` | `conformalKilling_poly_eq_zero_of_ge_three`, `tracelessSym2_vectorCharge_conserved`, `table1_tracelessVector_plus_sign_counterexample`, `sym2_vectorCharge_conserved`, `killing_poly_eq_zero_of_ge_two` |
| Section 3.2 intrinsic `GaussKernel` realizations | `Papers/arxiv_2410_11678/VectorChargeKernels.lean` | `tracelessSym2VectorKernel`, `isFractonic_tracelessSym2VectorKernel`, `sym2VectorKernel`, `isFractonic_sym2VectorKernel` |
| Section 4.1 (Eqs. (35)–(42)), Section 4.2 (Eqs. (43)–(49)) | `Papers/arxiv_2410_11678/PFormElectrodynamics.lean` | `polyharmonic_poly_mem_iff`, `polyharmonic_conserved_moments`, `polyharmonic_literal_norm_pow_counterexample`, `isHyperFractonic_polyharmonicKernel`, `pFormLagrangianDensity`, `pForm_gaussLaw_of_eom`, `pForm_conserved_traceless_moments`, `closed_string_charge_eq_zero` |
| Section 4.2 (Eq. (48)) Cartan hook tower | `Papers/arxiv_2410_11678/PFormCartanHooks.lean` | `cartanHookSubmodule`, `pForm_conserved_cartanHook_moments`, `exists_ne_zero_mem_cartanHookSubmodule`, `pFormKernel`, `isHyperFractonic_pFormKernel` |
| Section 4.2 (Eqs. (50)–(63)) Kalb–Ramond ($p = 2$) | `Papers/arxiv_2410_11678/KalbRamondMoments.lean` | `kalbRamondGaussLawOp`, `exists_potential_of_curl_zero`, `kalbRamondCokernelEquiv`, `kalbRamond_conserved_l0`, `kalbRamond_conserved_l1`, `kalbRamond_conserved_l2`, `kalbRamond_conserved_l3`, `kalbRamond_conserved_traceless`, `isHyperFractonic_kalbRamondKernel` |
| Section 4.3 (Table 2) operators & hook | `Papers/arxiv_2410_11678/LowRankOps.lean` | `lowRankOp*`, `hookProjector`, `irrepHookTensor`, `irrepHookTensor_eq_bot_of_le_two`, `lowRankOp_*_mem` |
| Section 4.3 non-fractonic & tower proofs | `Papers/arxiv_2410_11678/LowRankTowers.lean` | `lowRank_table2_vectorDiv_nonFractonic`, `isNonFractonic_maxwellKernel`, `lowRank_table2_hyperFractonic_towers` |
| Section 4.3 Table 2 classification & Eqs. (64)–(65) decomposition | `Papers/arxiv_2410_11678/LowRankScan.lean` | `table2Kernel*`, `gaussLawOp_table2Kernel_*`, `not_isHyperFractonic_table2Kernel_vectorHook_of_le_two`, `table2_all_hyperFractonic`, `reducible_double_div_decomp` |
| Section 5 (Eq. (66)) | `Papers/arxiv_2410_11678/ContinuityMoments.lean` | `IsDipoleContinuity`, `continuity_charge_and_dipole_conserved`, `dipole_continuity_domain_conserved`, `IsSpacetimeDipoleContinuity`, `spacetime_continuity_charge_and_dipole_const`, `IsGeneralGaussContinuity`, `general_continuity_domain_moment_rate`, `general_continuity_domain_moment_rate_of_conserved`, `general_continuity_conserved_moment_const` |

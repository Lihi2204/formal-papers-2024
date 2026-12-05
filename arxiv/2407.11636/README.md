# T-Duality and $T\overline{T}$-like Deformations of Sigma Models (`arXiv:2407.11636`)

Lean 4 formalization of *T-Duality and $T \overline{T}$-like Deformations of Sigma Models* by
Daniele Bielli, Christian Ferko, Liam Smith, and Gabriele Tartaglino-Mazzucchelli
(`arXiv:2407.11636v2`, compiled source `arxiv_v2.tex`, initial `v1`
submitted `2024-07-16`, updated `v2` `2024-08-13`).

## Source & Attribution

- **Title:** T-Duality and $T \overline{T}$-like Deformations of Sigma Models
- **Authors:** Daniele Bielli, Christian Ferko, Liam Smith, Gabriele Tartaglino-Mazzucchelli
- **Source:** https://arxiv.org/abs/2407.11636 (`arXiv:2407.11636v2`; compiled TeX `arxiv_v2.tex`)
- **Copyright:** Copyright © 2024 the author(s).
- **License:** Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer (§ 5):** Provided on an "as-is" basis without warranties or representations of any
  kind, either express or implied.
- **Adaptation Notice:** This repository contains an AI-generated Lean 4 formalization and
  adaptation of the mathematical definitions, equations, and proofs of the source paper, licensed
  under Apache-2.0. No endorsement by the original authors is implied.

## Formalization Notes

Three printed formulas in `arxiv_v2.tex` (`arXiv:2407.11636v2`)
exhibit minor typographical discrepancies under the paper's standing definitions and normalization;
each is explicitly disproved as literally printed under standard Lean axioms and proved in its
repaired form:

1. **Literal Eq. (3c), third Buscher rule (`arxiv_v2.tex:760-766`, `arXiv:2407.11636v2`):**
   The printed expression for $\tilde{B}_{\hat{i}\hat{j}}$ writes $G_{\hat{i}\hat{j}}$ in place
   of $B_{\hat{i}\hat{j}}$ and $G_{\varphi\hat{i}}G_{\varphi\hat{j}}$ in place of
   $B_{\varphi\hat{i}}G_{\varphi\hat{j}}$, which breaks both skew-symmetry and involutivity of
   $\tilde{B}$.
   - Literal disproofs: `Papers.arxiv_2407_11636.literalBuscherKalbRamond_not_skew` and
     `Papers.arxiv_2407_11636.literalBuscherKalbRamond_not_involutive`.
   - Sharp repair: `Papers.arxiv_2407_11636.buscherKalbRamond`, with skew-symmetry,
     involutivity, and the $U(1)$ gauging derivation proved in `buscherKalbRamond_skew`,
     `buscherKalbRamond_involutive`, and `abelianGauging_eq_buscher`.

2. **Literal Eq. (24), undeformed T-dual PCM stress-tensor square (`arxiv_v2.tex:943-945`, `arXiv:2407.11636v2`):**
   Under the paper's lightcone normalization $\eta_{+-} = \eta_{-+} = -2$,
   $\eta^{+-} = \eta^{-+} = -1/2$, the quadratic Hilbert stress-tensor invariant
   $T^{\alpha\beta}T_{\alpha\beta}$ of the undeformed T-dual PCM carries an overall factor of
   $1/2$ on the right-hand side.
   - Literal disproof on `SO(3)`: `Papers.arxiv_2407_11636.literalEq22_false`.
   - Sharp repair: `Papers.arxiv_2407_11636.tdualStressSq_zero_eq`.

3. **Literal Eq. (25b), deformed T-dual AFSM stress-tensor square (`arxiv_v2.tex:951`, `arXiv:2407.11636v2`):**
   The printed formula for $T^{\alpha\beta}T_{\alpha\beta}$ omits the exponent $2$ on both
   $(E - 2\tilde{\nu} E')^2$ and $(1 - 4\tilde{\nu}(E')^2)^2$.
   - Literal disproof on `SO(3)` for $E(\nu) = \nu$: `Papers.arxiv_2407_11636.literalEq23b_false`.
   - Sharp repair: `Papers.arxiv_2407_11636.tdualStressSq_eq`.

## Scope and Module Overview

All declarations in `Papers/arxiv_2407_11636/` live in `namespace Papers.arxiv_2407_11636` and
build on canonical Lie-group, differential-form, and symplectic carriers from `Mathlib`, `TauCeti`,
and `PaperLib`.

- **Reusable Lie-group prerequisite (`PaperLib/Geometry/Lie/MaurerCartan.lean`):**
  Vector-valued left Maurer–Cartan $1$-form `GroupLieAlgebra.maurerCartanForm`, continuous
  Lie bracket `GroupLieAlgebra.lieContinuousBilin`, curvature two-form
  `GroupLieAlgebra.maurerCartanCurvature`, Maurer–Cartan structural equation
  `maurerCartanCurvature_maurerCartanForm`, smooth pullbacks `pullbackMaurerCartan`, minimal
  coupling `gaugeCouple`, left gauge invariance `gaugeCouple_left_mul`, and curvature
  transformation `maurerCartanCurvature_gaugeCouple`.
- **Umbrella export (`Papers/arxiv_2407_11636.lean`):** Publicly re-exports all seven paper modules.
- **Section II (`Papers/arxiv_2407_11636/AbelianTDuality.lean`, `arxiv_v2.tex:703-821`):**
  - 2D worldsheet sigma model (`sigmaModelLagrangian`, Eqs. (1)–(2)), topological term invariance
    (`fderiv_sigmaModelFieldLagrangian_eq_zero_topological`), repaired Buscher rules
    (`buscherMetric`, `buscherKalbRamond`, Eqs. (3a)–(3c)) with involution and $U(1)$ gauging derivation
    (`abelianGauging_eq_buscher`, `abelianGauging_field_eq_buscher`), and disproofs of
    literal Eq. (3c).
  - Gravitational dressing (`gravDressingLagrangian`, `dressedSigmaLagrangian`, Eqs. (5)–(6)),
    exact zweibein EOM solution (`gravDressingSol`, Eq. (8),
    `fderiv_dressedSigmaLagrangian_gravDressingSol`), Hilbert stress tensor and $T\overline{T}$ flow
    equation Eq. (7) (`hasDerivAt_dressedOnShellLagrangian_eq_neg_det_stress`).
  - Commutativity of Abelian T-duality with general gravitational dressing and $T\overline{T}$
    (`generalDressed_commutes_with_abelianTDuality`, `generalDressed_eom_commutes`,
    `ttbar_commutes_with_abelianTDuality`), with a concrete non-degenerate 3D witness
    (`exists_nondegenerate_abelianTDuality_ttbar_witness`).
- **Section III, part 1 (`Papers/arxiv_2407_11636/LightconeAFSM.lean`, `arxiv_v2.tex:826-862`):**
  - Worldsheet lightcone calculus (`lcDerivPlus`, `lcDerivMinus`, `lcPlusComp`, `lcMinusComp`),
    adjoint-invariant trace class `IsInvariantTrace`, PCM and AFSM Lagrangians
    (`pcmLagrangian`, `afsmLagrangian`, Eqs. (9)–(10)), auxiliary EOM and $E = 0$ PCM recovery, and
    group-valued variational derivation of Eq. (11) (`afsm_action_variation_eq_zero_iff_eom`).
- **Section III, part 2 (`Papers/arxiv_2407_11636/AFSMAndGauging.lean`, `arxiv_v2.tex:862-908`):**
  - Minimal coupling `gaugedCurrent` (Eq. (12)), global $G_R$ and local $H_{\mathrm{loc}}$ gauge
    invariance, Lagrange multiplier identity (Eqs. (14)–(16)), Master Lagrangian integration by
    parts (`masterLagrangian_ibp`), gauge-field elimination (Eqs. (17)–(18)), T-dual AFSM
    Lagrangian (`tdualAFSMLagrangian`, Eq. (19)), and non-abelian `SO(3)` witness
    (`exists_nonabelian_soThree_tdual_witness`).
- **Section IV (`Papers/arxiv_2407_11636/TdualDeformation.lean`, `arxiv_v2.tex:909-970`):**
  - Auxiliary field redefinitions (`fieldRedefPlus`, `fieldRedefMinus`, Eq. (20)), operator
    identities, transformed T-dual AFSM (`redefinedTDualLagrangian`, `redefinedNu`,
    Eqs. (21)–(22)), $E = 0$ recovery (`redefinedTDualLagrangian_zero_onShell_eq_undeformedTDual`,
    Eq. (23)), covariant Hilbert stress-tensor invariants (`tdualStressTrace_eq`, `tdualStressSq_eq`),
    disproofs of literal Eqs. (24) and (25b), non-Abelian commutativity square
    (`nonAbelian_ttbar_commutes_up_to_fieldRedef`), and concrete `SO(3)` witness
    (`exists_nondegenerate_tdual_deformation_witness`).
- **Section V, part 1 (`Papers/arxiv_2407_11636/Integrability.lean`, `arxiv_v2.tex:972-1038`):**
  - On-shell auxiliary bracket identities, initial AFSM Lax connection (`afsmLaxPlus`,
    `afsmLaxMinus`, Eq. (26)) and flatness/conservation equivalence (`afsmLax_field_flat_iff`),
    T-dual $X$-EOM (Eq. (27), `tdualAction_variation_X_eq_zero_iff`), differentiated gauge EOMs
    and conservation of $\tilde{\mathfrak{J}}$ (Eqs. (28)–(30),
    `tdualCurrent_conserved_of_flatness`), T-dual auxiliary EOM (Eq. (31)), T-dual Lax flatness
    (Eqs. (32)–(33), `tdualLaxCurvature_eq_zero_of_eom`), and non-degenerate `SO(3)` Lax witness
    (`exists_nondegenerate_tdual_lax_witness`).
- **Section V, part 2 (`Papers/arxiv_2407_11636/CanonicalTransform.lean`, `arxiv_v2.tex:1039-1047`):**
  - Legendre Hamiltonians (`afsmHamiltonian`, `tdualAFSMHamiltonian`) and $E = 0$ recovery,
    Type-1 generating functional (`typeOneGeneratingFunctional`, Eq. (34)) and first-variation
    identity (`hasDerivAt_typeOneGeneratingFunctional`), exact Hamiltonian equivalence
    (`tdualAFSMHamiltonian_eq_afsmHamiltonian`), and exact spatial Lax invariance
    (`tdualSpatialLax_eq_afsmSpatialLax`).
- **Section V, part 3 (`Papers/arxiv_2407_11636/MonodromyAndSymplectic.lean`, `arxiv_v2.tex:982-984, 1039-1047`):**
  - Zero-curvature Lax monodromy evolution (`monodromy_eq_leftInvariantFlow`,
    `monodromy_hasDerivAt`) and isospectral conservation of trace powers
    (`trace_pow_hasDerivAt_zero`, `monodromy_trace_pow_conserved`).
  - Symplectomorphism and Poisson-bracket preservation (`poissonBracket_comp_isSymplectomorphism`,
    `cotangentGenerating_symplectomorphism_transfer`), transfer of infinite families of
    Poisson-commuting conserved charges (`involutiveCharges_transfer_of_isSymplectomorphism`,
    `sectionV_tdual_integrability_transfer`), and concrete `SO(3)` and `Fin 3` witnesses
    (`soThree_lax_monodromy_witness`, `finThree_cotangentGenerating_and_charges_witness`).

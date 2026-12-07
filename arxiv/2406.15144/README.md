# Conformal Bootstrap and Heterotic String Gepner Models (`arXiv:2406.15144v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Belavin and Sergej Parkhomenko, *"Conformal bootstrap and
Heterotic string Gepner models"* (`arXiv:2406.15144v2`, compiled source
`version_14.tex`), **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All declarations for this paper live inside `namespace Papers.arxiv_2406_15144` on canonical
shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`. Narrative physics motivation, 2D CFT
operator-product contour integrals, oscillator polynomials ($P_{\mathrm{gh}}, P_{\mathrm{st}},
P_{\mathrm{int}}$), BRST charges ($Q_{\mathrm{BRST}}, \bar{Q}_{\mathrm{BRST}}$), modular-invariance
framing (`version_14.tex:122–124, 226–286, 506–535`), and Section 9 (`Conclusion`) are represented through their exact algebraic,
representation-theoretic, conformal-weight, charge, lattice, and mutual-locality invariants
(`LeftVec`, `RightVec`, `ghostPictureWeight`, `leftWeight`, `rightWeight`, `NSUnitaryRepresentation`,
and `MutuallyLocalFull`); three mathematical discrepancies in `version_14.tex`
(`version_14.tex:720, 741, 863`) are formally disproved and repaired in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Conformal bootstrap and Heterotic string Gepner models*
- **Author(s)**: Alexander Belavin, Sergej Parkhomenko
- **Copyright**: Copyright © 2024 Alexander Belavin, Sergej Parkhomenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15144 (`arXiv:2406.15144v2`); arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Defs.lean`](Papers/arxiv_2406_15144/Defs.lean): critical central charges (`IsCriticalModel`,
  `leftTotalMatterCentralCharge_eq_fifteen_iff`, `rightTotalMatterCentralCharge_eq_twentySix_iff`),
  conformal weights, `D_2 = SO(1,3)` / `D_5 = SO(10)` conjugacy classes (`d2_dual_partition`,
  `d5_dual_partition`), `e8Lattice`, `LeftVec`, `RightVec`, and `MutuallyLocalFull`.
- [`LeftSector.lean`](Papers/arxiv_2406_15144/LeftSector.lean): diagonal `N = 1` Virasoro constraints (`beta1`, `beta2`,
  `betaCompact`, `betaConstraint`, `SatisfiesLeftN1Consistency`), spacetime SUSY anchor `beta0`,
  chiral/anti-chiral Weyl spinor supercurrents (`susyCurrentVec`, `sigmaChiral`, `sigmaAntiChiral`),
  `LeftGSO` equivalences, `D_2` charge-class bijections, admissible twists (`twistLeftShift`,
  `IsAdmissibleTwist`), and massless left states.
- [`RightSector.lean`](Papers/arxiv_2406_15144/RightSector.lean): exact root counts of `E_8` (`240`) and `SO(10)` (`40`),
  `U(1)^4` currents (`u1FourCurrentVec`), `E_6` simple roots matching `CartanMatrix.E 6`
  (`e6SimpleRootReal_gram`), `16 + 16` spinor/cospinor currents (`rightSpinorVec`),
  `SatisfiesRightGaugeConsistency`, `RightGSO`, equivalence with `typeE₆GluedLattice.dualCarrier`
  (`rightGSO_iff_mem_typeE₆GluedLattice_dual`), and `D_5` charge-class bijections.
- [`MutualLocality.lean`](Papers/arxiv_2406_15144/MutualLocality.lean): quasi-diagonal vertices (`IsQuasiDiagonalSeed`),
  `QuasiDiagonalClass` and `InQuasiDiagonalClass`, disproof of the `q = +1/2` `[S]` typo
  (`modinv_spinor_q_pos_half_false`), 16-pair mutual locality (`mutuallyLocalFull_of_inQuasiDiagonalClass`),
  `β₀, …, β₇` shift invariance (`betaSpan`, `mutuallyLocalFull_add_betaSpan`), admissible orbifold
  groups (`IsAdmissibleGroup`, `minAdmissibleGroup`, `maxAdmissibleGroup`), and `(7.6)` stability
  (`SatisfiesOrbifoldLocality`, `mutuallyLocalFull_twistLeftShift_add_betaSpan_of_loc`).
- [`QuinticMassless.lean`](Papers/arxiv_2406_15144/QuinticMassless.lean): `D_n` coset norm lower bounds, unitarity bounds
  (`left_unitarity_bound`, `right_unitarity_bound`), general critical massless NS classifications
  (`left_massless_ns_classification`, `right_massless_ns_classification`,
  `right_massless_ns_classification_quintic`), `E_6` fundamental weight embeddings
  (`e6Weight_of_27_highestWeight`, `e6Weight_of_27bar_highestWeight`, `e6Weight_of_27_spinor`,
  `e6Weight_of_27bar_spinor`), and the `\bar{27}` and shift-pairing disproofs
  (`bar27_deltaR_int_eq_one_false`, `shift_rightInner_self_identity_false`).
- [`QuinticSpectrum.lean`](Papers/arxiv_2406_15144/QuinticSpectrum.lean): exact combinatorics of the quintic model `(3)^5`
  (`card_quinticChiralFinset` = `101`, `card_quinticSinglet305Finset` = `305`,
  `card_quinticTwentiesFinset` = `20`, `quintic_total_singlets_eq_330` = `330`) and twisted-sector
  uniqueness (`quintic_chiral_chiral_uniqueness`, `quintic_descendant_singlet_iff`,
  `quintic_twisted_descendant_singlet_uniqueness`, `quintic_twisted_primary_singlet_uniqueness`).
- [`QuinticLocality.lean`](Papers/arxiv_2406_15144/QuinticLocality.lean): full vertex constructions (`QuinticMatterIndex`,
  `quinticMatterLeft`, `quinticMatterRight`, `quinticMatterTwist`, `quinticMatterBetaShift`),
  physicality (`quinticMatter_physical`), orbifold locality (`quinticMatter_loc`), pairwise mutual
  locality (`quintic_spectrum_mutuallyLocalFull`), `E_6` `16`-spinor partners
  (`right_27_spinorPartner_physical`), and joint non-vacuity (`quintic_spectrum_joint_nonvacuity`).

### Supporting General Library Modules

- [`PaperLib/Algebra/Virasoro/MinimalModelExt.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Virasoro/MinimalModelExt.lean):
  `N = 2` minimal-model label arithmetic, spectral flow, field identification, and unitarity sum
  bounds.
- [`PaperLib/Algebra/Virasoro/N2Superconformal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Virasoro/N2Superconformal.lean):
  unitary NS `N = 2` Virasoro representation unitarity bound and chiral-primary saturation.
- [`PaperLib/LinearAlgebra/IntegralLattice/Gluing/TypeE6.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/IntegralLattice/Gluing/TypeE6.lean):
  the `E_6` glued lattice `D_5 ⊥_γ ⟨12⟩`, its dual characterization, and coset-charge bijections.

## Source Correspondence

| Source section / equations | Main Lean declarations |
| :--- | :--- |
| Section 2, eqs. (2.2), (2.4), (2.9), (2.11)–(2.13) | `IsCriticalModel`, `leftTotalMatterCentralCharge_eq_fifteen_iff`, `LeftVec`, `beta1`, `beta2`, `betaCompact`, `betaConstraint`, `SatisfiesLeftN1Consistency` |
| Section 3, eqs. (3.1)–(3.5) | `leftVectorVec`, `leftChiralScalarVec`, `leftAntiChiralScalarVec`, `susyCurrentVec`, `mutuallyLocal_susyCurrentVec_pos_neg_dot`, `mutuallyLocal_susyCurrentVec_neg_pos_dot` |
| Section 3, eqs. (3.6)–(3.12) | `LeftGSO`, `leftGSO_iff_sum_sigmaChiral`, `leftGSO_iff_susyCurrentPos`, `ns_sector_d2_and_even_sL`, `r_sector_d2_and_odd_sL`, `isD2Zero_iff_leftQ_of_leftGSO`, `IsAdmissibleTwist` |
| Section 4, eqs. (4.5)–(4.14) | `card_e8RootsFinset`, `card_d5RootsFinset`, `u1FourCurrentVec`, `e6SimpleRootReal_gram`, `card_d5SpinorSignFinset`, `card_d5CospinorSignFinset`, `mutuallyLocal_rightSpinorVec_pos_neg_dot` |
| Section 5, eqs. (5.1)–(5.2) | `SatisfiesRightGaugeConsistency`, `satisfiesRightGaugeConsistency_iff_roots`, `RightGSO`, `rightGSO_iff_mem_typeE₆GluedLattice_dual`, `isD5Zero_iff_rightQ_of_rightGSO` |
| Section 6, eqs. (6.1)–(6.6) | `IsQuasiDiagonalSeed`, `InQuasiDiagonalClass`, `modinv_spinor_q_pos_half_false`, `inQuasiDiagonalClass_classification`, `mutuallyLocalFull_of_inQuasiDiagonalClass`, `shift_rightInner_self_identity_false`, `mutuallyLocalFull_add_betaSpan` |
| Section 7, eqs. (7.2), (7.6) | `IsAdmissibleGroup`, `minAdmissibleGroup`, `maxAdmissibleGroup`, `isAdmissibleGroup_bounds`, `SatisfiesOrbifoldLocality`, `mutuallyLocalFull_twistLeftShift_add_betaSpan_of_loc` |
| Section 8.1, eqs. (8.1)–(8.9) | `left_massless_ns_classification`, `right_massless_ns_classification`, `e6Weight_of_27_highestWeight`, `e6Weight_of_27bar_highestWeight`, `bar27_deltaR_int_eq_one_false` |
| Section 8.1–8.2, eqs. (8.10)–(8.16) | `card_quinticChiralFinset`, `card_quinticSinglet305Finset`, `card_quinticTwentiesFinset`, `quintic_chiral_chiral_uniqueness`, `quintic_descendant_singlet_iff`, `quintic_twisted_descendant_singlet_uniqueness`, `quintic_twisted_primary_singlet_uniqueness`, `quintic_total_singlets_eq_330`, `quinticMatter_physical`, `quinticMatter_loc`, `quintic_spectrum_mutuallyLocalFull`, `right_27_spinorPartner_physical`, `quintic_spectrum_joint_nonvacuity` |

## Formalization Notes

- **Algebraic-invariant representation (`version_14.tex:122–124, 226–286, 506–535`)**:
  The paper's 2D CFT framing—bosonized ghost/matter OPEs, oscillator prefactors
  $P_{\mathrm{gh}}, P_{\mathrm{st}}, P_{\mathrm{int}}$, contour-integral BRST operators
  $Q_{\mathrm{BRST}}, \bar{Q}_{\mathrm{BRST}}$, and modular-invariance background—is formalized
  through the exact finite-dimensional algebraic, conformal-weight, lattice, representation-theoretic,
  and monodromy invariants that `version_14.tex` computes: `LeftVec` and `RightVec`
  (`Defs.lean`), `ghostPictureWeight`, `leftWeight`, `rightWeight`, `N2MinimalModelLabel`,
  `LieSuperalgebra.N2Superconformal.NSUnitaryRepresentation`, `e8Lattice`, `typeE₆GluedLattice`,
  and `MutuallyLocalFull`.
- **Convention notes**:
  - In `RightSector.lean`, `e6SimpleRootReal` follows eq. (4.10) (`version_14.tex:605–607`)
    verbatim, while `RightGSO` and `typeE₆GluedLattice` (`PaperLib`) follow eqs. (5.1)–(5.2)
    (`version_14.tex:644–666`); the two `E_6` root-lattice realizations are isometric via the $D_5$
    outer automorphism $e_5 \mapsto -e_5$ exchanging `[S]` and `[C]`.
  - In `QuinticSpectrum.lean` and `QuinticLocality.lean`, both the `(7.5)` (`singlet5`, $Q_L = -1$,
    net $Q_R = 0$, with pre-descendant right chiral primary charge $Q_{R,\mathrm{prim}} = +1$
    before $\bar{G}^-_{j,-1/2}$ shifts $s_R^j$ from $0$ to $2$) and `(7.20)` (`singlet20`,
    $Q_L = +1$, net $Q_R = 0$ on both `quintic20PhysLabel` and `quintic20SeedLabel`, where $-1$ is
    only the seed's coordinate sum $\sum_i q_{R,\mathrm{seed}}^i / 5 = -1$) twisted
    $E_8 \times E_6$ singlets carry opposite left-moving twist signs (`+quinticGen` / $n = 4$ vs.
    `-quinticGen` / $n = 1$ in $\mathbb{Z}/5\mathbb{Z}$), matching `version_14.tex:911, 916, 934–974`
    up to left- vs. right-moving spectral-flow convention.
- Three local discrepancies in `version_14.tex` are formally disproved under standard Lean
  axioms and repaired below:
  1. `version_14.tex:720` (eq. (6.5), `[S]` row): ghost picture $q = 1/2$ repaired to $q = -1/2$
     (`modinv_spinor_q_pos_half_false`, `mutuallyLocalFull_of_inQuasiDiagonalClass`).
  2. `version_14.tex:741` (eq. (6.6)): shift monodromy pairing $\vec{\mu}_R \cdot \vec{\mu}_R$
     repaired to $\vec{\mu}_R \cdot \tilde{\vec{\mu}}_R$ (`shift_rightInner_self_identity_false`,
     `fullInner_sub_shift_eq`).
  3. `version_14.tex:863` (prose preceding eq. (8.9)): $\bar{27}$ internal conformal weight
     $\Delta_{R,\mathrm{int}} = 1$ repaired to $\Delta_{R,\mathrm{int}} = 1/2$
     (`bar27_deltaR_int_eq_one_false`, `right_massless_ns_classification`).
- Three minor typographical slips in `version_14.tex` do not affect any mathematical result:
  `version_14.tex:377` prints $S^+_\sigma, S^+_\sigma$ where the second current is $S^-_\sigma$;
  `version_14.tex:617` prints $\bar{\partial}\bar{\phi}_i$ inside $\bar{H}_6(\bar{z})$ (already
  differentiated via $\bar{\partial}\vec{\bar{H}}$ in `version_14.tex:613`, eq. (4.13)); and
  `version_14.tex:665` prints $Q_L^i$ for $Q_R^i$ in row `[C]` of eq. (5.2).

Below we record the three mathematical discrepancies encountered while formalizing Alexander
Belavin and Sergej Parkhomenko, *"Conformal bootstrap and Heterotic string Gepner models"*
(`arXiv:2406.15144v2`, compiled source `version_14.tex`). Every disproof is formally proved in
Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical
carriers.

---

### 1. Spinor ghost picture in eq. (6.5) (`version_14.tex:720`)

* **Compiled source statement (`version_14.tex:720`, `arXiv:2406.15144v2`)**:
  For the `[S]/[S]` row of the quasi-diagonal classification eq. (6.5), the source states
  $\sum_i Q^i \in 2\mathbb{Z} - \frac{1}{2} \Rightarrow q = \frac{1}{2}, \lambda \in [S],
  \Lambda \in [S]$.
* **Discrepancy**: Taking $q = +1/2$ in `[S]` universally violates the left GSO equation
  ($\beta_0 \cdot \mu_L \in \mathbb{Z} + 1/2$) and universally fails full mutual locality against
  every `[C]/[C]` quasi-diagonal vertex ($\mu_L \cdot \mu'_L - \mu_R \cdot \mu'_R \in \mathbb{Z} -
  1/2$).
* **Formal disproof and repair (`Papers/arxiv_2406_15144/MutualLocality.lean`)**:
  * Disproofs: `Papers.arxiv_2406_15144.not_leftGSO_of_spinor_q_pos_half`,
    `Papers.arxiv_2406_15144.not_mutuallyLocalFull_spinor_q_pos_half_cospinor`, and
    `Papers.arxiv_2406_15144.modinv_spinor_q_pos_half_false` (including an explicit
    `quinticLevels` witness satisfying `SatisfiesLeftN1Consistency`, `SatisfiesRightGaugeConsistency`,
    `RightGSO`, and `IsQuasiDiagonalSeed`).
  * Sharp repair: replacing $q = +1/2$ with the canonical Ramond ghost picture $q = -1/2$ in
    `InQuasiDiagonalClass .ss` restores `LeftGSO`, and
    `Papers.arxiv_2406_15144.mutuallyLocalFull_of_inQuasiDiagonalClass` proves mutual locality
    across all $16$ pairs of repaired quasi-diagonal classes.

---

### 2. Missing tilde on $\tilde{\vec{\mu}}_R$ in shift monodromy (`version_14.tex:741`)

* **Compiled source statement (`version_14.tex:741`, `arXiv:2406.15144v2`)**:
  In eq. (6.6), the monodromy identity for shifted left vertices is written as
  $(\vec{\mu}_L - m^i\vec{\beta}_i) \cdot (\tilde{\vec{\mu}}_L - \tilde{m}^j\vec{\beta}_j) -
  \vec{\mu}_R \cdot \vec{\mu}_R = \tilde{m}^i m^j \vec{\beta}_i \cdot \vec{\beta}_j -
  \tilde{m}^j \vec{\beta}_j \cdot \vec{\mu}_L - m^i \vec{\beta}_i \cdot \tilde{\vec{\mu}}_L \in
  \mathbb{Z}$, with $\vec{\mu}_R \cdot \vec{\mu}_R$ in place of $\vec{\mu}_R \cdot
  \tilde{\vec{\mu}}_R$.
* **Discrepancy**: Even for unshifted mutually local quasi-diagonal pairs ($m = \tilde{m} = 0$),
  replacing $\vec{\mu}_R \cdot \tilde{\vec{\mu}}_R$ by $\vec{\mu}_R \cdot \vec{\mu}_R$ fails
  both the stated algebraic identity and integrality (yielding $-5/2 \notin \mathbb{Z}$ on a
  valid `[S]/[S]`–`[V]/[0]` pair).
* **Formal disproof and repair (`Papers/arxiv_2406_15144/QuinticMassless.lean`,
  `Papers/arxiv_2406_15144/MutualLocality.lean`)**:
  * Disproof: `Papers.arxiv_2406_15144.shift_rightInner_self_identity_false`.
  * Sharp repair: `Papers.arxiv_2406_15144.fullInner_sub_shift_eq` and
    `Papers.arxiv_2406_15144.mutuallyLocalFull_sub_betaSpan` using the genuine cross pairing
    `RightVec.rightInner k μR μR'`.

---

### 3. Internal conformal weight of the $\bar{27}$ multiplet (`version_14.tex:863`)

* **Compiled source statement (`version_14.tex:863`, `arXiv:2406.15144v2`)**:
  For the $\bar{27}$ weight $e_1 + \frac{1}{\sqrt{3}} e_6$ with $\Lambda \in [V]$, $\Lambda^2 / 2 =
  1/2$, and total right conformal weight $\Delta_R = 1$, the prose preceding eq. (8.9) writes
  $\Delta_{R,\mathrm{int}} = 1$ before concluding $\sum_i \frac{q_R^i}{k_i + 2} = 1$ in eq. (8.9).
* **Discrepancy**: From $\Delta_R = \Lambda^2 / 2 + \Delta_{R,\mathrm{int}} = 1$ and $\Lambda^2 / 2
  = 1/2$, the internal conformal weight is necessarily $\Delta_{R,\mathrm{int}} = 1/2$ (chiral
  primary with $Q_R = 1 = 2 \Delta_{R,\mathrm{int}}$); setting $\Delta_{R,\mathrm{int}} = 1$
  gives $\Delta_R \ge 3/2 \ne 1$.
* **Formal disproof and repair (`Papers/arxiv_2406_15144/QuinticMassless.lean`)**:
  * Disproof: `Papers.arxiv_2406_15144.bar27_deltaR_int_eq_one_false`.
  * Sharp repair: `Papers.arxiv_2406_15144.right_massless_ns_classification` and
    `Papers.arxiv_2406_15144.right_massless_ns_classification_quintic` establish
    $\Delta_{R,\mathrm{int}} = 1/2$ and $Q_R = 1$ for the $\bar{27}$ `10`-weight family.

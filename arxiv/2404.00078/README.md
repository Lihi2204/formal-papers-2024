# Irreversible and Dissipative Systems (`arXiv:2404.00078v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. Beck, W. W. L. Chen, and Y. Yang, *"Irreversible and dissipative
systems"*, `arXiv:2404.00078v2` (`math.DS`), developed in `namespace Papers.arxiv_2404_00078` on
shared `Mathlib`, `TauCeti`, and `PaperLib` dynamical and measure-theoretic carriers.

## Formalization Notes

### Section 4, Equation `(4.1)`: Missing Lower Bound `3α - 2 ≤ b` on the Modified L-Surface

This note documents a repairable parameter-bound oversight identified while formalizing
J. Beck, W. W. L. Chen, and Y. Yang, *"Irreversible and dissipative systems"*, `arXiv:2404.00078v2`
(`https://arxiv.org/abs/2404.00078`) in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

#### Source Statement

In Section 4 (`paper-ids-bcy.tex:1581–1816`, `arXiv:2404.00078v2`), the authors study the modified
3-square L-surface (`Dynamics.lShapeRegion`, consisting of bottom-left `(0, 0)`, bottom-right
`(1, 0)`, and top-left `(0, 1)`) equipped with the vertical barrier `B = [0, b)` on the common
vertical edge between `(0, 0)` and `(1, 0)` jumping back to the left vertical edge of `(0, 0)`.
Equation `(4.1)` (`paper-ids-bcy.tex:1637`) specifies the parameter regime

```text
2 / 3 < α < 3 / 4  (irrational)    and    0 < b < 2α - 1,
```

and under `(4.1)` the text asserts:

1. Equation `(4.2)` (`paper-ids-bcy.tex:1722`), whose fifth identity states `T_α(L_{2,3}) = L_{1,1}`
   for `L_{2,3} = {(0, 1)} × [1 - α, 2α - 1)` and `L_{1,1} = {(0, 0)} × [0, 3α - 2)`; and
2. Area assertions (`paper-ids-bcy.tex:1656` and `paper-ids-bcy.tex:1799`) that the recurrent set
   `R(P; α)` has area `2` and the transient set `W(P; α)` has area `1`.

#### Why the Literal Lower Bound `0 < b` Is Too Permissive

When `2 / 3 < α < 3 / 4`, we have `0 < 3α - 2 < 2α - 1`, so the subinterval `0 < b < 3α - 2` is
nonempty and lies strictly inside `(0, 2α - 1)`. Starting from `(modLSq2, y) ∈ L_{2,3}` with
`y ∈ [1 - α, 2α - 1)`, a geodesic ray of slope `α` crosses the horizontal edge between `(0, 1)` and
`(0, 0)` and reaches the right vertical edge of `(0, 0)` at height `y + α - 1 ∈ [0, 3α - 2)`.

- Whenever `0 < b < 3α - 2`, every point `(modLSq2, y)` with `y ∈ [1 - α + b, 2α - 1)` arrives at
  height `z = y + α - 1 ∈ [b, 3α - 2)`, strictly above the barrier `B = [0, b)`, and therefore
  passes unblocked into `(1, 0)` rather than jumping back to `L_{1,1}` on `(0, 0)`. Hence
  `T_α(L_{2,3}) ≠ L_{1,1}`.
- Moreover, for small `b ∈ (0, 3α - 2)` — for example `b = 1 / 20` at the paper's benchmark slope
  `α = 1 / √2` (`paper-ids-bcy.tex:1811`, where `3α - 2 ≈ 0.1213`) — the Kakutani first-return
  strip swept from `B` has area strictly greater than `1`, forcing `|R(P; α)| = 1 ≠ 2` and
  `|W(P; α)| = 2 ≠ 1` by the integer-area bound `|R(P; α)| ∈ {1, 2}`.

#### Sharp Repair and Formalized Declarations

Replacing `0 < b < 2α - 1` in `(4.1)` with the sharp condition

```text
3α - 2 ≤ b < 2α - 1
```

ensures `[0, 3α - 2) ⊆ [0, b)` (while keeping `b < 2α - 1` so `L_{4,1}` and `L_3` pass above `B`),
making every subsequent identity, interval-exchange conjugacy, ergodicity claim, and area formula
in Section 4 hold as stated. Both the disproofs under literal `(4.1)` and the sharp repaired
results are proved in `Papers/arxiv_2404_00078/ModifiedLSurface.lean` and
`Papers/arxiv_2404_00078/ModifiedLSurfaceIET.lean`:

- **Joint non-vacuity of literal `(4.1)`**:
  `Papers.arxiv_2404_00078.modLSystem_eq41_nonvacuous`
- **Disproof of `T_α(L_{2,3}) = L_{1,1}` for all `2 / 3 < α < 3 / 4` and `0 < b < 3 * α - 2`**:
  `Papers.arxiv_2404_00078.modLSystem_eq41_disproof_eq42`
- **Disproof of `|R| = 2` and `|W| = 1` under literal `(4.1)` (`α = 1 / √2`, `b = 1 / 20`)**:
  `Papers.arxiv_2404_00078.modLSystem_eq41_disproof_areas`
- **Sharp repaired Equations `(4.2)` and `(4.3)` under `3 * α - 2 ≤ b < 2 * α - 1`**:
  `Papers.arxiv_2404_00078.modLSystem_eq42_and_eq43`
- **Sharp repaired areas `|R| = 2`, `|W| = 1`, and polygon identification**:
  `Papers.arxiv_2404_00078.modLSystem_repaired_areas`
- **Sharp repaired Remark per-square recurrent areas `2 - 2α`, `2 - α⁻¹`, `2α + α⁻¹ - 2`**:
  `Papers.arxiv_2404_00078.modLSystem_remark_square_areas`
- **Sharp repaired 10-interval exchange conjugacy and unique ergodicity via Lemma 4.1**:
  `Papers.arxiv_2404_00078.modLSystem_iet_ergodic`

## Source & Attribution

- **Title**: *Irreversible and dissipative systems*
- **Author(s)**: J. Beck, W. W. L. Chen, Y. Yang
- **Copyright**: Copyright © 2024 J. Beck, W. W. L. Chen, Y. Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00078 (`arXiv:2404.00078v2`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

All declarations in the 35 Lean 4 modules under `Papers/arxiv_2404_00078/` are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over `PaperLib.Dynamics.Surface`
origami, polysquare, and interval-exchange carriers and `Mathlib` Lebesgue/product measures.

- **General finite connected polysquare translation surfaces**: `DissipativeSystem Sq` is
  parameterized by an arbitrary finite connected `Dynamics.Origami Sq`, covering both planar
  perpendicular-translation regions (via `DissipativeSystem.ofPolysquareRegion`) and
  non-perpendicular edge identifications as in Figures 27–28 (`fig27System`, `fig28System` with
  non-commuting `σa`, `σb`). Slope-`α` polygons (`slopeStrip`, `IsSlopePolygonUnion`,
  `IsExactSlopePolygonUnion`) are horizontal-seam-glued via `origamiBackwardStep` (with sharpness
  witness `not_isSlopePolygonUnion_single_square`).
- **Section 4 Equation `(4.1)` parameter-bound correction (`## Formalization Notes`)**: In
  `paper-ids-bcy.tex:1637`, the modified L-surface barrier condition `0 < b < 2α - 1` (with
  `2/3 < α < 3/4` irrational) omits the lower bound `3α - 2 ≤ b` needed for `L_{2,3}` to hit the
  barrier `B = [0, b)`. Module `ModifiedLSurface` proves non-vacuity of literal `(4.1)`
  (`modLSystem_eq41_nonvacuous`), disproves Equation `(4.2)` for all `0 < b < 3α - 2`
  (`modLSystem_eq41_disproof_eq42`), and disproves the `|R| = 2, |W| = 1` area claim at
  `α = 1 / √2, b = 1 / 20` (`modLSystem_eq41_disproof_areas`), then proves the sharp repaired
  subsegment/segment identities, areas, per-square Remark formulas, and 10-interval exchange
  ergodicity (`ModifiedLSurfaceIET`) under `3α - 2 ≤ b < 2α - 1`.

## Paper-to-Lean Correspondence

| Paper Result (`paper-ids-bcy.tex`) | Lean Declaration(s) in `Papers.arxiv_2404_00078` | Module |
| :--- | :--- | :--- |
| Section 1–2 polysquare/origami ergodicity & equidistribution | `ergodic_flowWithHoriz`, `ergodic_flowWithTime`, `isUniquelyErgodic_origamiEdgeMap`, `tendsto_cesaro_interval_origamiEdgeMap` | `OrigamiErgodicity`, `OrigamiEquidistribution` |
| Equations `(2.1)`–`(2.4)`, `(2.7)` & Irrational Rotation Lemma (Section 2) | `noGoZone_subset_transientSet`, `reverseFlowZone_subset_transientSet`, `recurrentSet_subset_reverseFlowComplement`, `irl_covering`, `eq2_7_inv_convDen_lt` | `Defs`, `TwoSquare` |
| **Theorem 1** (modified 2-square torus) | `thm1`, `uniformDistribution_jordanMeasurable`, `uniformDistribution_continuous` | `TwoSquareSplit`, `TwoSquareInvariance`, `TwoSquareTheorem` |
| **Theorem 2** (weak area theorem, single-barrier `n`-square torus) | `thmIDS_2`, `phaseMeasure_recurrentSet_singleBarrierNSquare_le` | `UnitTorusBarrier`, `NSquare` |
| **Theorem 3** (small attractor theorem, irrational slopes with unbounded partial quotients) | `thmIDS_3`, `exists_smallAttractor_rationalBarrier` | `SmallAttractor` |
| Section 3 (cyclic `n`-square barrier system, Figure 11) | `cyclicBarrier_thm`, `cyclicUniformDistribution_jordanMeasurable` | `PolysquareExamples`, `CyclicBarrierTheorem` |
| Examples 4.1 & 4.2 (reversed-L towers) | `ex21_top_squares_subset_transientSet`, `ex21_transient_fraction_tendsto_one`, `ex22_bottom_squares_subset_recurrentSet`, `ex22_transient_fraction_tendsto_zero` | `ReversedLExamples` |
| Example 4.3 (two-copy reversed-L non-ergodic invariant split) | `ex23_two_invariant_components_and_non_ergodic` | `TwoCopyRevLExample` |
| **Lemma 4.1** (overlapping-graph ergodicity & unique ergodicity of `{α}`-shift IETs) | `lem41`, `uniqueErgodicMeasure_lem41`, `lem41_sheet`, `lem41_flat` | `SheetIETErgodicity` |
| Section 4 modified L-surface (`(4.1)`–`(4.3)`, Remark, and `b = 4/5` strict inclusion) | `modLSystem_eq41_nonvacuous`, `modLSystem_eq41_disproof_eq42`, `modLSystem_eq41_disproof_areas`, `modLSystem_eq42_and_eq43`, `modLSystem_repaired_areas`, `modLSystem_remark_square_areas`, `modLSystem_iet_ergodic`, `modLSystem_four_fifths_strict_inclusion` | `ModifiedLSurface`, `ModifiedLSurfaceIET` |
| **Lemmas 5.1 & 5.2** (Kakutani–Kac skyscraper & return integral) | `lem51_inducedProb`, `lem52`, `iUnion_skyscraperPiece_ae_eq_univ` | `KakutaniKac` |
| **Theorem 4** (general extension process, Case 1 finite termination, 3-square & L-surface corollaries, seam-gluing witness) | `thm4`, `thm4_case1`, `threeSquare_extension_finite`, `lSurface_extension_finite`, `not_isSlopePolygonUnion_single_square` | `ExtensionProcess`, `ExtensionFibers`, `ExtensionInvariant`, `ExtensionTheorem4` |
| **Theorem 5** (rational barrier endpoints, conjugated `Q`-magnified IET, Figures 27–28 witnesses) | `thm5`, `thm5_covering_degree`, `thm5_minimal_iet_equidistribution`, `exists_conjugated_magnified_iet`, `fig27System`, `fig28System`, `twoSquareSystem_half_minimal_iet_connected` | `RationalTerminationGrid`, `RationalTerminationIET`, `RationalTerminationThm5` |
| **Lemmas 6.1 & 6.2** (4-color component count bound, singularity elimination, & convergent rational gap bound) | `lem61`, `exists_eventually_splittingFreeImages`, `lem61_bound`, `lem62`, `lem62_fract_shift_gap`, `lem62_rational_endpoint_gap` | `ClearIntervals`, `RationalTermination`, `RationalTerminationThm5` |
| **Lemma 6.3** and **Theorem 6** (finite component bound for all irrational barriers) | `lem63_assertionA`, `lem63_assertionB`, `thm6` | `FiniteComponents`, `FiniteComponentsLift`, `FiniteComponentsTheorem6` |
| **Lemma 6.4** and **Theorem 7** (integer recurrent-region areas & finite extension termination) | `lem64`, `thm7`, `recurrentSet_phaseMeasure_card_bounds` | `GeneralTermination` |
| **Section 7** (Boshernitzan–Kornfeld ITM at `x³ - x² - 3x + 1 = 0`, Equations `(7.1)`–`(7.5)`, Figure 39) | `existsUnique_bkAlpha`, `irrational_bkAlpha`, `bkBarrierReturn_eq_bkMap`, `inducedMap_bkMap_I1_eq`, `semiconj_bkRescale1`, `inducedMap_bkMap_I2_eq`, `semiconj_bkRescale2` | `BoshernitzanKornfeld` |

## Module Map (`Papers/arxiv_2404_00078/`)

- `Defs.lean` — Core `DissipativeSystem Sq` carrier (arbitrary finite connected `Dynamics.Origami Sq`), left-edge return maps, geodesic/dissipative flows, flat-surface topology, wandering/transient/recurrent sets, and horizontal-seam-glued slope-`α` polygon algebra.
- `EuclideanTower.lean`, `SkewConcentration.lean`, `SkewErgodicity.lean` — Multiplicative Euclidean renormalization tower and absence of non-trivial invariant measurable sets for 2-interval skew extensions.
- `OrigamiErgodicity.lean`, `OrigamiEquidistribution.lean` — Ergodicity, unique ergodicity, dense orbits, uniform hitting bounds, and Birkhoff/Weyl Cesàro equidistribution for connected polysquare geodesic flows.
- `TwoSquare.lean`, `TwoSquareSplit.lean`, `TwoSquareInvariance.lean`, `TwoSquareTheorem.lean` — Irrational Rotation Lemma, synchronization, involution area split, forward invariance, and Theorem 1.
- `UnitTorusBarrier.lean`, `NSquare.lean`, `SmallAttractor.lean` — Unit-torus vertical barrier dynamics, `n`-square horizontal torus rescaling, Theorem 2, and Theorem 3.
- `PolysquareExamples.lean`, `CyclicBarrierTheorem.lean` — Section 3 cyclic `n`-square barrier synchronization, area `1` attractor, and continuous/Jordan-measurable time equidistribution.
- `ReversedLExamples.lean`, `TwoCopyRevLExample.lean` — Examples 4.1–4.2 (`(m + 3)`-square reversed-L towers with asymptotic transient fractions `→ 1` and `→ 0`) and Example 4.3 (`6`-square two-copy reversed-L surface with two disjoint area-`1` invariant recurrent components).
- `SheetIETErgodicity.lean` — Lemma 4.1 (`{α}`-shift interval exchange ergodicity and unique ergodicity from overlapping-graph connectivity).
- `ModifiedLSurface.lean`, `ModifiedLSurfaceIET.lean` — Section 4 modified L-surface: literal `(4.1)` non-vacuity and disproofs, sharp repaired `(4.2)`–`(4.3)` identities, recurrent/transient and per-square areas, 10-IET conjugacy and unique ergodicity, and the `b = 4/5` strict-inclusion example.
- `KakutaniKac.lean`, `ExtensionProcess.lean`, `ExtensionFibers.lean`, `ExtensionInvariant.lean`, `ExtensionTheorem4.lean` — Lemmas 5.1–5.2, induced map `T*` on `A ∪ B`, extension sequence `A = E₁, E₂, ...`, skyscraper invariance, Theorem 4, 3-square/L-surface termination, and seam-gluing negative witness.
- `ClearIntervals.lean`, `RationalTermination.lean`, `RationalTerminationGrid.lean`, `RationalTerminationIET.lean`, `RationalTerminationThm5.lean` — `K`-clear interval mechanism, singularity elimination and unconditional essential-component bound (Lemma 6.1), rational gap bound (Lemma 6.2), rational shift-grid skyscraper, constructed & conjugated `Q`-magnified interval exchange `T_Q`, Theorem 5, Figures 27–28 non-perpendicular origami witnesses, and minimal-attractor equidistribution.
- `FiniteComponents.lean`, `FiniteComponentsLift.lean`, `FiniteComponentsTheorem6.lean` — Circle-rotation lifting sets `Ψ_k, Φ_k`, Lemma 6.3, and Theorem 6.
- `GeneralTermination.lean` — Recurrent-region integer-area theorem (Lemma 6.4) and general finite termination of the extension process (Theorem 7).
- `BoshernitzanKornfeld.lean` — Section 7 Boshernitzan–Kornfeld interval translation mapping at the unique root `α ∈ (0, 1)` of `x³ - x² - 3x + 1 = 0`, barrier first-return equivalence `(7.1)`, and induced self-similarities on `[1 - α, 1)` (`(7.2)`–`(7.3)`) and `[0, α²)` (`(7.4)`–`(7.5)`).

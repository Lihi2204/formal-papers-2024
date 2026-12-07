# Nash Equilibria in Traffic Networks with Multiple Populations and Origins-Destinations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2411.12416v1` in `namespace Papers.arxiv_2411_12416`.

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing the compiled source
`ColomboGiuzziMarcellini_revised.tex` (`arXiv:2411.12416v1`),
together with the corresponding Lean 4 counterexamples and amended statements in
`namespace Papers.arxiv_2411_12416`.

1. **Global mean-travel-time minimizers and Nash equilibria — Proposition 2.6 (items `(NE1)` and `(NE2)`, lines 678–701; proof lines 2182–2269)**
   - **Item `(NE1)`**: When `n ≥ 3` routes share congested roads, shifting mass from route `j` to
     route `i` along `\theta_\epsilon` can decrease travel times on a third active route `k ∉ {i, j}`
     sharing roads with `j`, so global optimality of `\theta^*` for `\widehat T_M` does not force
     `\widehat T_i(\theta^*) \ge \widehat T_j(\theta^*)` at an equilibrium state. The theorem
     `exists_counterexample_globNash_ne1` (`Equilibria.lean`) constructs a three-route network
     satisfying Condition `(IR)`, `(C1)`, and `(C2)` with finite costs where an equilibrium state
     globally minimizes both `\widehat T_M` and `\widecheck T_M` on `S^3 × S^3` yet is not a Nash
     equilibrium. The proof goes through when either `n ≤ 2` or every route outside `{i, j}` is
     road-disjoint from `{i, j}` (and mean travel time is finite at `\theta^*`), formalized in
     `TrafficNetwork.IsEquilibriumState.isNashEquilibrium_of_isMinOn`.
   - **Item `(NE2)` (and infinite mean travel time)**: When road costs take the value `+\infty`
     (`⊤ : ℝ≥0∞`), an extreme-point profile `\theta^*` with `\widehat T_M(\theta^*) = +\infty`
     trivially satisfies `\widehat T_M(\theta^*) \le +\infty` when all states have infinite mean
     travel time even if an unused route has finite travel time; `exists_counterexample_globNash_ne2`
     (`Equilibria.lean`) exhibits a two-route `(IR)` network with `(C1)` road costs where an extreme
     point minimizes both `\widehat T_M` and `\widecheck T_M` (`= ⊤`) without being an equilibrium
     state or Nash equilibrium. Adding finiteness of the equilibrium mean travel time yields
     `TrafficNetwork.isNashEquilibrium_of_mem_extremePoints_of_isMinOn`.

2. **Compactification formula in the proof of Theorem 2.7 (Eq. (4.6), line 2287)**
   - Equation (4.6) prints `\bar\phi(\xi) = \xi / (1 - \xi)` for finite `\xi \in \mathbb{R}_+`,
     which is undefined at `\xi = 1` and negative for `\xi > 1`
     (`exists_not_mem_Icc_barPhi_printed` in `Existence.lean`). Defining
     `barPhi ξ = ξ.toReal / (1 + ξ.toReal)` for `ξ ≠ ⊤` and `barPhi ⊤ = 1` maps `ℝ≥0∞` strictly
     monotonically and continuously onto `[0, 1]`, matching Claims 1–3 of the proof of
     `TrafficNetwork.exists_isNashEquilibrium`.

3. **Coupled Nash equilibrium inner-product identity — Proposition 2.8 (Eq. (2.9), lines 725–741; proof lines 2759–2772)**
   - In the second case of the proof of Proposition 2.8 (lines 2759–2772), multiplying
     `\widehat T_j(\theta'') > \widehat T_M(\theta'')` by `-\widehat\theta'_j \le 0` reverses the
     inequality direction, giving `(\widehat\theta'' - \widehat\theta')^\intercal \widehat T(\theta'') \le 0`
     and `(\widehat\theta' - \widehat\theta'')^\intercal \widehat T(\theta') \le 0`, so their
     difference has nonpositive sign (`≤ 0`) rather than vanishing in general when the two
     populations interact. Indeed, `exists_counterexample_prop_unique0` (`Difference.lean`) exhibits
     a two-road network satisfying `(IR)` and `(C1)` with two Nash equilibria `\theta', \theta''`
     for which `(\widehat\theta'' - \widehat\theta')^\intercal (\widehat T(\theta'') - \widehat T(\theta')) = -6 < 0`.
     We formalize both the general coupled inequalities `≤ 0`
     (`TrafficNetwork.IsNashEquilibrium.dotProduct_hatTravelTime_sub_nonpos` and
     `dotProduct_checkTravelTime_sub_nonpos`) and the exact equalities `= 0` when road travel times
     are uncoupled across populations (`dotProduct_hatTravelTime_sub_eq_zero_of_uncoupled` and
     `dotProduct_checkTravelTime_sub_eq_zero_of_uncoupled`). Note that Theorem A.2
     uses only the valid `≤ 0` direction (Eq. (A.4), lines 3051–3073) and is unaffected.

4. **Parameter regime in Section 3.1 (lines 903–956)**
   - The interior equilibrium expression `\theta_\Delta = ((1/2 + 3\Delta/8, 1/2 - 3\Delta/8), (1/2 - \Delta/8, 1/2 + \Delta/8))`
     on lines 947–948 belongs to `S^2 × S^2` for `\Delta \ge 0` precisely when `\Delta \le 4/3`
     (`delayLowState_mem_prod_iff` and `delayLowState_two_not_mem` in `Examples.lean`), where it is
     the unique Nash equilibrium (`isNashEquilibrium_delayCosts_of_mem_Icc_iff`). For
     `\Delta \ge 4/3`, the `hat` population saturates on route `r_1` and the unique Nash equilibrium
     is `delayHighState = ((1, 0), (1/3, 2/3))` (`isNashEquilibrium_delayCosts_of_four_thirds_le_iff`).
     (Line 905 also prints `\widehat T_i(\theta^*) = \widehat T_j(\theta^*) = 7/2` for
     `\widehat T_i(\theta^*) = \widecheck T_j(\theta^*) = 7/2`.)

5. **Unbounded congestion example in Section 3.2 (Eq. (3.1), lines 1033–1147)**
   - Line 1101 states `\Delta \in [0, 3/2)` for Eq. (3.1), whereas the printed `check` weight
     `(5 + \Delta - \sqrt{\Delta^2 + 26\Delta + 17}) / 4` is nonnegative only for `\Delta \le 1/2`
     (`unboundedPrintedState_one_not_mem`, `unboundedPrintedState_mem_prod_iff` in
     `UnboundedCosts.lean`), matching the boundary transition at `\Delta = 1/2` noted on lines
     1144–1145. Moreover, solving `\widehat T_1 = \widehat T_2` and `\widecheck T_1 = \widecheck T_2`
     for `\Delta \in [0, 1/2]` yields discriminant `\Delta^2 + 6\Delta + 17` (`unboundedLowState Δ`)
     with equilibrium travel time `(7 + \Delta + \sqrt{\Delta^2 + 6\Delta + 17}) / 4`
     (`isNashEquilibrium_unboundedCosts_of_mem_Icc_iff`, `unboundedNet_travelTime_unboundedLowState`),
     whereas Eq. (3.1) is not an equilibrium state at `\Delta = 1/4`
     (`not_isEquilibriumState_unboundedPrintedState_quarter`). For `\Delta \ge 1/2`, the unique Nash
     equilibrium is `unboundedHighState Δ` (`isNashEquilibrium_unboundedCosts_of_half_le_iff`).
     (Row 3 of `\widehat\Gamma` on line 1043 also prints `1` in column 1, whereas `\widehat\gamma_1 = (r_2, r_5, r_7)`
     on lines 1015 and 1091 and `\widehat T_1` on line 1024 exclude `r_3`.)

6. **Unused-route travel time in Section 3.3.1 (Eq. (3.3), lines 1431–1435)**
   - At `\theta^* = ((0, 0, 1), (0, 0, 1))`, Eq. (3.3) (lines 1391–1397) evaluates to
     `\widehat T_1(\theta^*) = \widehat T_2(\theta^*) = 45 + 40 = 85` rather than the printed `95`
     (`braessPostNet_hatTravelTime_postState_zero`, `braessPostNet_hatTravelTime_postState_one`,
     `braessPostNet_hatTravelTime_postState_zero_ne_95`,
     `braessPostNet_hatTravelTime_postState_one_ne_95` in `BraessParadox.lean`). Because `80 < 85`,
     `\theta^*` remains the unique post-addition Nash equilibrium
     (`isNashEquilibrium_braessPostCosts_iff`) and both populations experience strict mean
     travel-time increases (`65 < 80` and `44 < 56`).

7. **Pre-addition Nash equilibrium in Section 3.3.2 (Eqs. (3.4), (3.5), and (3.7), lines 1571–1603, 1754–1759)**
   - For the pre-addition cost system Eq. (3.4) (lines 1550–1567), evaluating at the printed
     profile `\theta^* = ((0, 1), (5/6, 1/6))` of Eq. (3.5) gives `\widehat T_1 = 4`,
     `\widehat T_2 = 29/6`, `\widecheck T_1 = 11/3`, and `\widecheck T_2 = 5/6` (rather than
     `\widehat T_2 = 19/6` and `\widecheck T_1 = 5/6`), so `((0, 1), (5/6, 1/6))` is not an
     equilibrium state (`not_isEquilibriumState_inducedPrintedState`,
     `not_isNashEquilibrium_inducedPrintedState` in `InducedBraess.lean`). The unique Nash
     equilibrium of Eq. (3.4) is `inducedPreState = ((3/13, 10/13), (6/13, 7/13))` with mean
     travel times `\widehat T_M = 4` and `\widecheck T_M = 35/13`
     (`isNashEquilibrium_inducedPreCosts_iff`). Comparing with the unique post-addition Nash
     equilibrium `inducedPostState = ((1/15, 2/3, 4/15), (2/3, 1/3))` (Eq. (3.7), mean travel
     times `4` and `3`), adding road `r_6` for the `hat` population leaves `\widehat T_M = 4`
     unchanged (`inducedPreNet_hatMeanTravelTime_eq_post`) while strictly worsening `\widecheck T_M`
     from `35/13` to `3` (`inducedPreNet_checkMeanTravelTime_lt_post`), preserving the
     cross-population induced Braess phenomenon.

8. **Bottom-right block in Lemma A.1 (lines 2837, 2888, 2909)**
   - In Appendix A, Lemma A.1 prints `\widehat Q` instead of `\widecheck Q` in the bottom-right
     entry of the `2N × 2N` block matrix, whereas the quadratic-form expansion Eq. (A.1) and
     the four roadwise disjuncts use `\widecheck Q`. With `\widehat Q` in the bottom-right block,
     `exists_counterexample_lem_defPos_typo` (`Uniqueness.lean`) shows that `(N = 1, \widehat Q = [1],
     \widecheck Q = [0], \widehat P = [1], \widecheck P = [1])` has nonnegative quadratic form while
     failing all four disjuncts; replacing the bottom-right block by `\widecheck Q` gives the exact
     characterization `posSemidef_fromBlocks_diagonal_iff`.

## Source & Attribution

- **Title**: *Nash Equilibria in Traffic Networks with Multiple Populations and Origins-Destinations*
- **Author(s)**: Rinaldo M. Colombo, Luca Giuzzi, Francesca Marcellini
- **Copyright**: Copyright © 2024 Rinaldo M. Colombo, Luca Giuzzi, Francesca Marcellini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12416 (`arXiv:2411.12416`, `arXiv:2411.12416v1`); DOI: https://doi.org/10.1007/s10957-025-02706-4; Journal of Optimization Theory and Applications (2025) 206:31
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, remark, and worked network example in
`ColomboGiuzziMarcellini_revised.tex` (`arXiv:2411.12416v1`, up to
`\end{document}` at line 3354; trailing post-`\end{document}` lines are uncompiled) is formalized in
`namespace Papers.arxiv_2411_12416` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems or open-conjecture hypotheses.

Where a printed statement or worked calculation in `arXiv:2411.12416v1` admits a mathematical
counterexample under the standing hypotheses, we formalize both a concrete counterexample on the
canonical network carriers and the amended theorem; see `## Formalization Notes` for details.

## Module Overview

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_12416/Defs.lean` | Sections 2 & 4 (Definitions 2.1, 2.2, and 2.4) | Standard simplex `simplex`, directed routes `RoadRoute`, two-population networks `TrafficNetwork`, `0/1` incidence matrices `hatIncidence`/`checkIncidence`, Condition `(IR)` (`ConditionIR`), `[0, +∞]`-valued road cost classes `IsRoadCost`, `IsC1RoadCost`, `IsC2RoadCost`, route and mean travel times, `IsEquilibriumState`, `IsNashEquilibrium`, and `IsEpsNashEquilibrium`. |
| `Papers/arxiv_2411_12416/Existence.lean` | Sections 2 & 4 (Theorem 2.7) | Order-preserving compactification `barPhi : ℝ≥0∞ → ℝ`, simplex projection step `projStep`, `nashFixedPointMap`, fixed-point characterization `isFixedPt_nashFixedPointMap_iff`, and existence theorem `TrafficNetwork.exists_isNashEquilibrium` via `TauCeti.brouwerFixedPoint_compactConvex`. |
| `Papers/arxiv_2411_12416/Equilibria.lean` | Sections 2 & 4 (Lemmas 2.3, 4.3, and 4.4; Theorem 2.5; Proposition 2.6) | Diagonal-weighted `0/1` matrix inequality `transpose_diagonal_mul_self_le_diag`, route-shift and segment monotonicity of travel times, equivalence between Nash and `ε`-Nash equilibria (`isNashEquilibrium_iff_isEpsNashEquilibrium_of_isC1OrC2`), and global mean-travel-time minimization criteria (`IsEquilibriumState.isNashEquilibrium_of_isMinOn`, `isNashEquilibrium_of_mem_extremePoints_of_isMinOn`) with sharpness counterexamples. |
| `Papers/arxiv_2411_12416/Difference.lean` | Sections 2 & 4 (Proposition 2.8; Lemma 4.1; Remark 4.2) | Integral mean-value partial-derivative matrices `hatQMatrix`, `hatPMatrix`, `checkPMatrix`, `checkQMatrix`, vector travel-time difference identities, road/route permutation equivariance (`matrix_submatrix_perm_eq`, `matrix_submatrix_routes_eq`), and Nash equilibrium inner-product inequalities (`dotProduct_hatTravelTime_sub_nonpos`, `dotProduct_checkTravelTime_sub_nonpos`, uncoupled `= 0` specializations, and coupled counterexample). |
| `Papers/arxiv_2411_12416/Uniqueness.lean` | Appendix A (Lemma A.1; Theorem A.2) | Road-by-road positive semidefiniteness characterization `posSemidef_fromBlocks_diagonal_iff` for `2N × 2N` block-diagonal matrices, Conditions `RoadH0`–`RoadH4` and `ConditionH`, general uniqueness theorem `TrafficNetwork.IsNashEquilibrium.eq_of_conditionH`, and joint non-vacuity witness `exists_nondegenerate_witness_thm_uniqueness`. |
| `Papers/arxiv_2411_12416/Examples.lean` | Section 3 Intro & Section 3.1 | Non-monotone parallel network `pathologicalNet` separating equilibrium states, Nash equilibria, and `ε`-Nash equilibria (`not_isEpsNashEquilibrium_pathologicalNet`), and five-road highway-delay network `delayNet` across interior (`Δ ∈ [0, 4/3]`) and boundary (`Δ ≥ 4/3`) regimes. |
| `Papers/arxiv_2411_12416/UnboundedCosts.lean` | Section 3.2 | Seven-road network `unboundedNet` with `[0, +∞]` blow-up cost on a shared central road, characterizing the unique interior (`Δ ∈ [0, 1/2]`) and boundary (`Δ ≥ 1/2`) Nash equilibria. |
| `Papers/arxiv_2411_12416/BraessParadox.lean` | Section 3.3.1 | Same-network Braess paradox for trucks and cars (`braessPreNet`, `braessPostNet`), proving uniqueness of pre- and post-shortcut Nash equilibria and strict mean travel-time increases `65 < 80` and `44 < 56`. |
| `Papers/arxiv_2411_12416/InducedBraess.lean` | Section 3.3.2 | Cross-population induced Braess paradox (`inducedPreNet`, `inducedPostNet`), proving uniqueness of pre- and post-addition Nash equilibria, invariance of the `hat` mean travel time (`4 = 4`), and strict degradation of the `check` mean travel time (`35/13 < 3`). |

# Formalization of *Equivalent Environments and Covering Spaces for Robots* (`arXiv:2402.18323v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of every mathematical definition,
construction, lemma, proposition, theorem, corollary, and worked example in Vadim K. Weinstein
and Steven M. LaValle, *Equivalent Environments and Covering Spaces for Robots*
(`arXiv:2402.18323v1`, original LaTeX source in `arXiv:2402.18323`), verified
completely with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) and zero megatheorems. All declarations live strictly in
`namespace Papers.arxiv_2402_18323`.

## Source & Attribution

- **Title**: *Equivalent Environments and Covering Spaces for Robots*
- **Author(s)**: Vadim K. Weinstein, Steven M. LaValle
- **Copyright**: Copyright © 2024 Vadim K. Weinstein, Steven M. LaValle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.18323 (`arXiv:2402.18323v1`); arXiv cs.RO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Complete coverage**: All definitions, propositions, lemmas, theorems, corollaries, and
  mathematical examples (`ex:CircleAdvanced`, `ex:Toppo`, `ex:InducedF`, `ex:Sensorimotor`,
  `ex:ApplicationToTop` / `fig:AppToT`, Section `sec:Bisim` examples `S¹` vs. `S¹ × [0, 1]` and
  kite `Δ ∨ I`, `ex:GapNavTrees` / `fig:GNTCov`, `ex:WallFollowing`, `ex:GraphExplo`, and
  `ex:Beams2` / `fig:Beam2`) are formalized with full proofs under standard Lean axioms. Open
  research questions (`Q:Ispaces`, `Q:Complexity`, `Q:Conditions`, `Q:Pebble`, and the unlabelled
  open problems in `sec:Bisim` and `sec:Revisiting`) and non-mathematical SLAM background figures
  (`fig:Loop`) are outside theorem proving. In `ssec:Strongly` (`fig:Indistinguishable`,
  `csr12.png`), `StrongIndistinguishable`, its quasiorder properties, covering-map implication,
  and strict non-symmetry (`PUnit` vs. `[0, 1]`) are proved, while the six illustrative caption
  diagrams `(a)`–`(f)` in `csr12.png` motivate the ordering without separate instantiations.
- **Explicit Borel selection in `thm:IsometryInvariant` (`main.tex:2075–2078`)**: Rather than
  axiomatizing the Arsenin–Kunugui Borel uniformization theorem, `thm:IsometryInvariant` and
  `cor:IsometryInvariant` (`IsometryInvariance.lean`) take the Borel measurability hypothesis
  `hh : Measurable (g ∘ xiMap w)` for the base space's radius-witness selection explicitly (and
  derive measurability on the covering space via `isometryInvariant_sensor_comp`).
- **Source discrepancies, counterexamples, and sharp repairs (`arXiv:2402.18323v1`, `main.tex`)**:
  1. **Unweighted duration term in $\varrho_{\mathcal{U}_M}$ (Definition 3.2, `main.tex:635–641`) and boundedness alone for Polishness (Proposition 3.2, `main.tex:666–668`)**: Definition 3.2 sets $\varrho_{\mathcal{U}_M}(\bar u_1, \bar u_2) = \int_0^{\min\{T_1, T_2\}} d_U(\bar u_1(t), \bar u_2(t))\,dt + |T_1 - T_2|$, which violates the triangle inequality whenever $\mathrm{diam}(U) > 2$ (disproved on $U = [0, 3]$ in `not_triangle_paperRawSignalDist`). Weighting the duration term by `MeasurableSignal.durationWeight` $= \max(1, \mathrm{diam}(U)/2)$ gives a genuine metric (`MeasurableSignal.instMetricSpaceMeasurableSignal`) agreeing with `paperRawSignalDist` when $\mathrm{diam}(U) \le 2$ (`MeasurableSignal.dist_eq_paperRawSignalDist_of_diam_le_two`). Proposition 3.2 states only that $d_U$ is bounded; without completeness and separability of $U$, completeness fails for $[0, 1] \cap \mathbb{Q}$ (`not_completeSpace_measurableSignal_rationalUnitInterval`) and separability fails for $\mathbb{R}$ with the discrete $\{0, 1\}$ metric (`not_separableSpace_measurableSignal_discreteReal`). Adding `[PolishSpace U]` yields `MeasurableSignal.polishSpace_measurableSignal`.
  2. **Inequality in continuity proof of $\tau_2$ (Proposition 3.3, `main.tex:721`)**: Line 721 writes $|\min\{|\bar u|, t\} - \min\{|\bar v|, s\}| \le ||\bar u| - |\bar v| + t - s|$, which fails e.g. at $|\bar u| = 5, t = 1, |\bar v| = 4, s = 2$ ($1 \le 0$). Using $|\min(a, t) - \min(b, s)| \le \max(|a - b|, |t - s|) \le |a - b| + |t - s|$ yields `MeasurableSignal.dist_take_take_le`, `MeasurableSignal.dist_take_take_le_of_diam_le_two`, and `MeasurableSignal.continuous_take`.
  3. **Stopped-path interval in $\varrho_{\mathcal{X}}$ (Equation (3.2), `main.tex:779–782`)**: Taking the supremum over $t \in [0, \min\{T_1, T_2\}]$ violates the triangle inequality on $X = \mathbb{R}$ (`not_triangle_minDurationDist_real`). Extending each trajectory constantly by its terminal value (`Trajectory.eval`) and taking the supremum over $[0, \max\{T_1, T_2\}]$ gives the genuine Polish metric (`Trajectory.dist_eq_sSup_Icc`, `Trajectory.polishSpace`). (Likewise, the proof of Proposition 3.7 at `main.tex:1009–1024` requires restricting to the open neighborhood $\{|\bar u| < |\bar u_0| + 1\}$ with $T = |\bar u_0| + 1$.)
  4. **Hypotheses for ODE uniqueness, global existence, and flow continuity (Proposition 3.5, `main.tex:758–767, 817–820`)**: Uniform continuity and boundedness of $f$ on $X \subseteq \mathbb{R}^n$ do not suffice for uniqueness (`exists_two_solutions_sqrtTwoMin` for $x' = \sqrt{2|x|}$) or global existence on non-complete open domains (`no_trajectory_Ioo_unitVecField` on $(-1, 1)$ for $f \equiv 1$). The sharp global Lipschitz + completeness formulation yields `existsUnique_caratheodorySol`, `continuous_odeFlowTrajectory`, and `continuous_odeFlow`. (Also `main.tex:764` swaps arguments as $f(\bar u, x(t))$.)
  5. **Covering-map definition (Section 6.2, `main.tex:1623–1624`) and homomorphism/cover composition typos (Definition 6.1, `main.tex:1551`; Theorem 6.8, `main.tex:1729, 1749`)**: Lines 1623–1624 define a covering map solely as a surjective local homeomorphism; `erratumCoverMap` proves $(0, 2) \to \mathbb{R}/\mathbb{Z}$ is a surjective local homeomorphism (`erratumCoverMap_surjective`, `erratumCoverMap_isLocalHomeomorph`) yet fails path lifting (`erratumCoverMap_no_path_lift`) and is not a covering map (`erratumCoverMap_not_isCoveringMap`). Theorem 6.4 and Lemma 6.3 are formalized using `IsCoveringMap` (and omit the redundant `IsFullyReachable` hypothesis). Typographical corrections formalized: `main.tex:1551` $h'(x) \mapsto h'(x')$ in `EnvHomomorphism`, `main.tex:1729` $h' \circ f \mapsto h' \circ f'$ and `main.tex:1749` $f \circ p' \mapsto f' \circ p'$ in `histEquiv_of_common_covering` / `histEquiv_of_common_quotient`.
  6. **Kite continuous surjection claim (Section 7, `main.tex:1829–1830`) and bisimulation definition typos (`main.tex:1848–1849, 1873`)**: Lines 1829–1830 state that any continuous $f : \Delta \lor I \to \Delta \lor I$ commuting with $h$ and $h' = -h$ is not surjective. Because $\Delta$ is a 2-simplex, a Peano-style continuous surjection from the 1-simplex $I$ onto $\Delta$ yields a continuous surjection $f$ with $h' \circ f = h$ (`exists_surjective_continuous_kite_commuting`). The sharp repair holds for continuous bijections / homeomorphisms (`not_continuous_bijection_kite_commuting`, `not_homeomorph_kite_commuting`). Lines 1848–1849 and 1873 write $h(x) = h(x')$ and $p(\bar u, x')$ instead of $h(x) = h'(x')$ and $p'(\bar u, x')$; `IsBisimulation` formalizes the intended conditions.
  7. **Star-visible openness, covering commutation, and 4-gap nonexistence (Example 8.1, `main.tex:1929–1961`, `csr14.png`)**: Lines 1929–1930 state that $\xi(x) = \{x' \in X \mid [x, x'] \subseteq X\}$ is open in a closed subset $X \subseteq \mathbb{R}^2$. On the closed L-shaped region `lShapeSet`, `lShape_starVisible_not_isOpen` disproves openness; `starVisible_isClosed_of_isClosed` shows $\xi(x)$ is always closed when $X$ is closed, and `starVisible_isOpen_of_isOpen` shows it is open when $X$ is open in $\mathbb{R}^2$. Lines 1950–1952 state that the planar covering `gapCoverBA : gapB → gapA` commutes with $\xi$ up to homeomorphism; on the planar models `gapA`, `gapB`, `gapCoverBA xDiagB = xTopMidA` (`(5/2, 5/2) ↦ (0, 19/4)`) has `starGapCount gapB xDiagB = 3` (`starGapCount_gapB_xDiagB`) versus `starGapCount gapA xTopMidA = 2` (`starGapCount_gapA_xTopMidA`), giving `gapCoverBA_not_commute_starGapCount`, `not_exists_homeomorph_starVisible_gapB_xDiagB`, and `gapCoverBA_not_commute_starVisible`. Lines 1957–1958 claim that the 4-discontinuity neighborhood in `fig:GNTCov(d)` occurs `"nowhere ... in A, B or C"` (both misprinting `C` and failing for any straight-walled planar right alcove facing an inner wall). At `(7/2, 0)`, `starGapCount_gapA_alcove_four` and `starGapCount_gapB_alcove_four` prove `starGapCount = 4` in both `gapA` and `gapB` (`not_all_starGapCount_ne_four_gapA`, `not_all_starGapCount_ne_four_gapB`). The repaired environment-equivalence theorem holds for the topological zone gap-count sensor (`gapATopEnv`, `gapBTopEnv`, `histEquiv_gapATopEnv_gapBTopEnv`), while `gapC_not_histEquiv_of_gapCount`, `not_histEquiv_gapCTopEnv_gapATopEnv`, `not_histEquiv_gapCTopEnv_gapBTopEnv`, and `exists_gapC_sensor_histEquiv_gapATopEnv` establish distinguishability of `gapC` from `gapA`/`gapB` and its covering-lift repair.
  8. **Local metric uniformity and local topological uniformity (Example 8.2, `main.tex:1977–1980`; Example 8.3, `main.tex:1997–2000`)**: Unscaled closed-ball isometries $\bar B_X(x, \varepsilon_x) \cong \bar B_X(x, \delta)$ for all $0 < \delta < \varepsilon_x$ force $X$ to be discrete (`discreteTopology_of_isUnscaledLocalMetricUniform`), failing on $\mathbb{R}$ and $S^1$ (`not_isUnscaledLocalMetricUniform_real`, `not_isUnscaledLocalMetricUniform_addCircle`); rescaling each ball metric by $r^{-1}$ (`ScaledClosedBall`, `IsLocalMetricUniform`) holds on $\mathbb{R}$, $S^1$, and `Unit ⊕ ℝ`, `Unit ⊕ AddCircle 1`. Unpointed basis inclusion $O_1 \subset O_x$ without requiring $x \in O_1$ fails on `ThreeStar` (`not_isLiteralLocalTopUniform_threeStar`); adding $x \in O_1$ (`IsLocalTopUniform`) holds on `ThreeStar` and `TruncatedMetric ThreeStar` (`isLocalTopUniform_threeStar`, `isLocalTopUniform_truncatedMetric_threeStar`).
  9. **Window-sensor argument slip in Example 5.4 (`main.tex:1479, 1481`)**: Lines 1476–1477 define $g$ on unit-duration information histories $\{(\bar u, \bar y) \in \mathcal{I} : |\bar y| = 1\}$, whereas lines 1479 and 1481 write $g(\mathbf{u}|_{[n,n+1)}) = g(\mathbf{y}|_{[n,n+1)})$ and $g(\mathbf{u}|_{[t,t+1)}) = g(\mathbf{y}|_{[t,t+1)})$, omitting the paired history argument $(\mathbf{u}|_{[t,t+1)}, \mathbf{y}|_{[t,t+1)})$ compared across two histories $(\mathbf{u}, \mathbf{y})$ and $(\mathbf{u}', \mathbf{y}')$. Formalized with paired `windowHistory` in `fixedWindowFilter` and `movingWindowFilter`.

## Module Map (`Papers/arxiv-2402.18323.lean`)

1. **`Papers.arxiv_2402_18323.TrajectorySpace`** (`TrajectorySpace.lean`): Continuous
   finite-duration trajectory space `Trajectory X` (`eq:defofXX`), stopped-path Polish metric over
   `[0, max T₁ T₂]` (`eq:RhoXX`, `prop:XPolish`), `min`-interval counterexample
   `not_triangle_minDurationDist_real`, homeomorphism with `TauCeti.MoorePath X`, and variable-limit
   supremum continuity (`lemma:supCont`).
2. **`Papers.arxiv_2402_18323.ControlSpace`** (`ControlSpace.lean`): Raw finite-duration signals
   `RawSignal U` (`def:PathSpaceBasics`, `prop:UU_Mclosedunder`, `rem:Basics`), general topological
   control-space classes `ControlSpace` / `ClosedUnderAppend` (`def:TopoU`), infinite-horizon
   branches `ControlBranch` (`def:Branches`), and contractibility via strong deformation retraction
   (`lemma:StrongDeformationRetract`).
3. **`Papers.arxiv_2402_18323.PathActions`** (`PathActions.lean`): Full and initialized path
   actions `PathAction` and `InitPathAction` (`def:path-action`, `def:initialized_path-action`,
   `rem:FromPathTOInitPath`), concatenation equivalence (`remark:ClosedUnderOplus`), non-closure of
   continuous signals `continuousSignalCarrier` under concatenation, and continuity of induced
   trajectory maps (`prop:ContinuousGen`, `cor:ContinuousPathAction`, `prop:ContinuousInitPA`).
4. **`Papers.arxiv_2402_18323.MeasurableSignals`** (`MeasurableSignals.lean`): Lebesgue-a.e.
   measurable control signals `MeasurableSignal U`, equivalence with Borel-measurable raw signals,
   segmentation (`take`, `drop`, `append`), uniqueness, and strict-prefix tree order (`def:PathSpaceBasics`,
   `prop:UU_Mclosedunder`, `rem:Basics`).
5. **`Papers.arxiv_2402_18323.EnvironmentDefs`** (`EnvironmentDefs.lean`): Pointwise Borel sensory
   signals `SensorySignal Y` (`ssec:Life-paths`), `SensorimotorStructure`, `Environment`,
   `FullEnvironment` (`def:Environment`), induced sensory trajectories (`eq:defofx_baru`–
   `eq:ybar_in_terms_of_barhbarp`), and history information spaces `HistoryInfoState` / `historySet`
   (`def:IIsupE`).
6. **`Papers.arxiv_2402_18323.HistoryEquivalence`** (`HistoryEquivalence.lean`): `IEquiv`
   (`def:I-equiv`, `lemma:TFAE`, `cor:ER`), pointwise-Borel necessity counterexample
   `not_tfae_of_aeSensorySignal`, branch spaces (`def:Branches`, `def:fulllife`), general filter and
   historical equivalence `FilterEquiv` / `HistEquiv` (`def:LifePathEq`, `lemma:TFAE2`), examples
   `ex:Toppo`, `ex:InducedF`, `ex:Sensorimotor`, and `equivEquiv` (`thm:EquivEquiv`).
7. **`Papers.arxiv_2402_18323.MeasurableSignalMetric`** (`MeasurableSignalMetric.lean`):
   $L^1$-type metric on `MeasurableSignal U` (`def:MetricOnU`, `durationWeight`), unweighted
   counterexample `not_triangle_paperRawSignalDist`, Polishness (`prop:UPolish`), and sharpness
   counterexamples (`RationalUnitInterval`, `DiscreteReal`).
8. **`Papers.arxiv_2402_18323.LocalUniformity`** (`LocalUniformity.lean`): Neighborhood functions
   `NeighborhoodFn`, metric and topological invariants (`sec:Revisiting`), unscaled uniformity
   disproof (`ex:WallFollowing`), scaled ball isometries (`ScaledClosedBall`, `IsLocalMetricUniform`),
   `ThreeStar` / `TruncatedMetric` topological uniformity (`ex:GraphExplo`), Effros-type
   `PolishMetricCode` on `Closeds ℓ^∞(ℕ, ℝ)`, `xiMap`, and `IsMetricCoveringMap`.
9. **`Papers.arxiv_2402_18323.CoveringEnvironments`** (`CoveringEnvironments.lean`):
   `EnvHomomorphism`, `FullEnvHomomorphism` (`def:Homomorphism`, `thm:Homomorphism`),
   `(0, 2) → ℝ / ℤ` surjective-local-homeomorphism counterexample `erratumCoverMap`, unique
   lifting (`lemma:Unique`, `thm:Lift`, `thm:CoveringEquiv`), and strong indistinguishability
   quasiorder (`ssec:Strongly`).
10. **`Papers.arxiv_2402_18323.LocalBranchingDegree`** (`LocalBranchingDegree.lean`): Local
    branching degree `HasLocalDegree` and invariance under local homeomorphisms, explicit degree
    computations on $\mathbb{R}$, circles, segments, and `StarVec d`, plus `LocallyInjectiveUnitPath`
    and `eVariationOn` arc length (`planeBranchLength`).
11. **`Papers.arxiv_2402_18323.FigureEightObstruction`** (`FigureEightObstruction.lean`): Exact
    formalization of `LeftFig8Bridge` and `RightFig8Bridges` (`ex:ApplicationToTop`, `fig:AppToT`),
    local degree dichotomy (`hasLocalDegree_leftOrigin`, `rightFig8Bridges_hasLocalDegree_four_iff`),
    arc-length threshold ($> 2\pi$), and obstruction to any common covering space or common covered
    quotient (`no_common_covering_appToT`, `no_common_quotient_appToT`).
12. **`Papers.arxiv_2402_18323.MeasurableSignalSpace`** (`MeasurableSignalSpace.lean`): Continuity
    of `duration` and `take` (`lemma:ProjectionsContinuous`), `ControlSpace` and `ClosedUnderAppend`
    instances on `MeasurableSignal U`, piecewise measurable geodesics (`prop:UUMpclpc`),
    `cor_lift_measurableSignal` (`cor:Lift`), and the `TwoSignControl` circle/line example
    (`ex:CircleAdvanced`).
13. **`Papers.arxiv_2402_18323.DifferentialFlow`** (`DifferentialFlow.lean`): Carathéodory ODE
    solutions `IsCaratheodorySol`, non-uniqueness (`exists_two_solutions_sqrtTwoMin`) and
    boundary-exit (`no_trajectory_Ioo_unitVecField`) counterexamples, global Picard–Lindelöf
    (`existsUnique_caratheodorySol`), `(PA1)`/`(PA2)`/`(PA2')`, and joint continuity of
    `odeFlowTrajectory` and `odeFlow` (`prop:pCont`).
14. **`Papers.arxiv_2402_18323.Bisimulation`** (`Bisimulation.lean`): Section `sec:Bisim`
    examples (`S¹` vs. `S¹ × [0, 1]` and `KiteSpace` $\Delta \lor I$), Peano surjection disproof
    `exists_surjective_continuous_kite_commuting`, bijection/homeomorphism obstruction, `IsBisimulation`,
    equivalence with `HistEquiv` and `IEquiv` (`thm:Bisimulation`), and bisimulation without
    homomorphism (`exists_bisimulation_without_homomorphism`).
15. **`Papers.arxiv_2402_18323.IsometryInvariance`** (`IsometryInvariance.lean`):
    `isometryInvariant_histEquiv` / `isometryInvariant_iEquiv` (`thm:IsometryInvariant`),
    `cor_isometryInvariant` (`cor:IsometryInvariant`), explicit non-vacuity on `ℝ → AddCircle 1`
    and `Unit ⊕ ℝ → Unit ⊕ AddCircle 1` with non-constant sensor `subsingletonIndicator`,
    `isLocalTopUniform_truncatedMetric_threeStar` (`ex:GraphExplo`), and ODE flow path action bridge
    (`odeFlowPathAction`, `odeFullEnvironment`, `cor_isometryInvariant_odeEnvironment`).
16. **`Papers.arxiv_2402_18323.GapNavigationExample`** (`GapNavigationExample.lean`):
    `starVisible`, closedness and open-domain theorem, L-shape counterexample
    `lShape_starVisible_not_isOpen`, star-annular planar regions `gapA`, `gapB`, `gapC` ≃ₜ `Circle × I`
    with 2-sheeted covering maps `gapCoverBA` and `gapCoverCA`, topological gap counts
    `starGapCount_gapC_xTopC` (`4`), `starGapCount_gapB_xTopB` (`2`), `starGapCount_gapA_xLeftA`
    (`2`), non-commutativity of `gapCoverCA`, and lifted equivalence `cor_lift_gapC_to_gapA`
    (`ex:GapNavTrees`, `fig:GNTCov`).
17. **`Papers.arxiv_2402_18323.GapNavigationObstructions`** (`GapNavigationObstructions.lean`):
    Case-1 Euclidean obstructions and repaired gap-navigation environments (`ex:GapNavTrees`,
    `fig:GNTCov`), proving `gapCoverBA xDiagB = xTopMidA`, `starGapCount gapB xDiagB = 3`,
    `starGapCount gapA xTopMidA = 2`, `gapCoverBA_not_commute_starGapCount`,
    `not_exists_homeomorph_starVisible_gapB_xDiagB`, `gapCoverBA_not_commute_starVisible`,
    alcove 4-gap obstructions (`starGapCount_gapA_alcove_four`, `starGapCount_gapB_alcove_four`),
    the general `gapC_not_histEquiv_of_gapCount` distinguishability theorem, concrete environments
    `gapATopEnv`, `gapBTopEnv` (`histEquiv_gapATopEnv_gapBTopEnv`), `gapCTopEnv`
    (`not_histEquiv_gapCTopEnv_gapATopEnv`, `not_histEquiv_gapCTopEnv_gapBTopEnv`), and lifted
    VR-glasses repair `exists_gapC_sensor_histEquiv_gapATopEnv`.
18. **`Papers.arxiv_2402_18323.PlanarBeamExamples`** (`PlanarBeamExamples.lean`): Compact planar
    multi-holed regions `beamBaseSet` (2 holes), `beamCover3Set` (4 holes), `beamCover4Set`
    (5 holes) (`ex:Beams2`, `fig:Beam2`), 3- and 4-sheeted coverings `beamMap3` / `beamMap4`,
    Van Kampen fundamental group `FreeGroup (Fin 2)` and Schreier ranks 4 and 5, mutual non-covering
    and non-homeomorphism theorems (`no_covering_beamCover3_to_beamCover4`,
    `no_covering_beamCover4_to_beamCover3`), green/blue beam sensors, covering lift, non-existence
    of environment homomorphisms, and explicit pullback bisimulation `z ^ 3 = w ^ 4`.

## Source Label Correspondence

| Paper Label / Location | Main Lean 4 Declaration(s) |
|---|---|
| `def:PathSpaceBasics`, `prop:UU_Mclosedunder`, `rem:Basics` | `RawSignal`, `MeasurableSignal`, `MeasurableSignal.take_append_drop`, `isStrictPrefix_tree` |
| `def:MetricOnU`, `prop:UPolish` | `MeasurableSignal.durationWeight`, `instMetricSpaceMeasurableSignal`, `polishSpace_measurableSignal`, `not_triangle_paperRawSignalDist` |
| `lemma:ProjectionsContinuous` | `MeasurableSignal.continuous_duration`, `MeasurableSignal.continuous_take` |
| `ssec:SpaceOfTrajectories`, `eq:defofXX`, `eq:RhoXX`, `prop:XPolish` | `Trajectory`, `Trajectory.dist_eq_sSup_Icc`, `Trajectory.polishSpace`, `not_triangle_minDurationDist_real` |
| `eq:defofbarp`, `prop:pCont` | `IsCaratheodorySol`, `existsUnique_caratheodorySol`, `odeFlow`, `continuous_odeFlow` |
| `def:TopoU`, `def:path-action`, `remark:ClosedUnderOplus` | `ControlSpace`, `ClosedUnderAppend`, `PathAction`, `PathAction.ofConcatLaw`, `not_closedUnderAppend_continuousSignalCarrier` |
| `lemma:supCont`, `prop:ContinuousGen`, `cor:ContinuousPathAction` | `continuous_sSup_Icc_le`, `continuous_generalTrajectoryMap`, `PathAction.continuous_trajectoryMap` |
| `def:initialized_path-action`, `rem:FromPathTOInitPath`, `prop:ContinuousInitPA` | `InitPathAction`, `PathAction.toInitPathAction`, `InitPathAction.continuous_trajectoryMap` |
| `ssec:Life-paths`, `def:Environment`, `ssec:ContHIS`, `def:IIsupE` | `SensorySignal`, `SensorimotorStructure`, `Environment`, `FullEnvironment`, `Environment.historySet` |
| `def:I-equiv`, `lemma:TFAE`, `cor:ER`, `ex:CircleAdvanced` | `IEquiv`, `iEquiv_tfae`, `equivalence_iEquiv`, `TwoSignControl`, `circleEnv`, `lineEnv` |
| `def:Branches`, `def:fulllife`, `def:LifePathEq`, `lemma:TFAE2` | `ControlBranch`, `TrajectoryBranch`, `SensoryBranch`, `FilterEquiv`, `HistEquiv`, `histEquiv_tfae` |
| `ex:Toppo`, `ex:InducedF`, `ex:Sensorimotor`, `thm:EquivEquiv` | `chronoSensoryFilter`, `inducedPointwiseFilter`, `fixedWindowFilter`, `movingWindowFilter`, `equivEquiv` |
| `def:Homomorphism`, `thm:Homomorphism` | `EnvHomomorphism`, `FullEnvHomomorphism`, `EnvHomomorphism.histEquiv`, `FullEnvHomomorphism.histEquiv` |
| `lemma:StrongDeformationRetract`, `lemma:Unique`, `thm:Lift` | `ControlSpace.strongDeformationRetraction`, `existsUnique_lift_initPathAction`, `liftEnvironment_histEquiv` |
| `prop:UUMpclpc`, `cor:Lift`, `thm:CoveringEquiv` | `MeasurableSignal.instLocallyPathConnectedSpace`, `cor_lift_measurableSignal`, `histEquiv_of_common_covering`, `histEquiv_of_common_quotient` |
| `ex:ApplicationToTop`, `fig:AppToT`, `ssec:Strongly` | `HasLocalDegree`, `LeftFig8Bridge`, `RightFig8Bridges`, `no_common_covering_appToT`, `StrongIndistinguishable` |
| `sec:Bisim`, `def:Bisimulation`, `thm:Bisimulation` | `cylProj_histEquiv`, `KiteSpace`, `exists_surjective_continuous_kite_commuting`, `IsBisimulation`, `histEquiv_iff_exists_bisimulation` |
| `ex:GapNavTrees`, `fig:GNTCov` | `starVisible`, `lShape_starVisible_not_isOpen`, `gapCoverBA_not_commute_starGapCount`, `starGapCount_gapA_alcove_four`, `gapC_not_histEquiv_of_gapCount`, `gapATopEnv`, `gapBTopEnv`, `gapCTopEnv`, `exists_gapC_sensor_histEquiv_gapATopEnv` |
| `ex:WallFollowing`, `ex:GraphExplo` | `IsLocalMetricUniform`, `IsLocalTopUniform`, `TruncatedMetric`, `isLocalTopUniform_truncatedMetric_threeStar`, `odeFlowPathAction` |
| `ex:Beams2`, `fig:Beam2` | `beamBaseSet`, `beamCover3Set`, `beamCover4Set`, `no_covering_beamCover3_to_beamCover4`, `isBisimulation_beamPullback` |
| `thm:IsometryInvariant`, `cor:IsometryInvariant` | `isometryInvariant_histEquiv`, `cor_isometryInvariant`, `real_addCircle_isometryInvariant`, `sumEnv_histEquiv_and_nonconstant` |

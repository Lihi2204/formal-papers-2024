# Weak* Solutions III: A Convergent Front Tracking Scheme

Lean 4 formalization of *Weak\* solutions III: A convergent front tracking scheme* (archive title: *A Convergent Front Tracking Scheme*, `arXiv:2411.09086v4`) by Manas Bhatnagar and Robin Young.

## Source & Attribution

- **Title:** *A Convergent Front Tracking Scheme* (LaTeX title: *Weak\* solutions III: A convergent front tracking scheme*)
- **Authors:** Manas Bhatnagar, Robin Young
- **Original work:** Copyright (c) 2026 Manas Bhatnagar and Robin Young, `arXiv:2411.09086v4` (<https://arxiv.org/abs/2411.09086>)
- **Source license:** Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal text: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty disclaimer:** As provided under CC BY 4.0 Section 5, the licensed source work is provided without warranties, offered as-is and as-available without representations of any kind.
- **Modifications:** AI-generated Lean 4 adaptation (`Papers/arxiv_2411_09086/`) translating and formalizing the mathematical definitions, statements, and proofs in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with explicit counterexamples and sharp hypothesis refinements noted under `## Formalization Notes`.
- **Non-endorsement:** No endorsement of this formalization by the original authors is implied.

## Scope & Diagrams

All declarations live in `namespace Papers.arxiv_2411_09086` and are exported through [Papers/arxiv_2411_09086.lean](Papers/arxiv_2411_09086/). The compiled source `scheme-1.6.tex` (`arXiv:2411.09086v4`) contains all 32 proved theorem-like items (including 4 preview theorems in Section 1 restated in full in Sections 6–9) across conservation-law foundations, centered waves, the generalized Riemann problem, discretized Riemann solutions, modified front tracking bookkeeping and least-squares wave speeds, multi-rarefactions, composite waves, initialization and reconstruction, continuation and alpha-ray continuation criteria, BV-weak* and Sobolev `H^{-b}` (`b > 1/2`) convergence, Lagrangian/Eulerian gas dynamics, isentropic interaction estimates, non-accumulation of interactions, and breakdown of periodic wave patterns. Open Conjecture 7.6 in Section 7 is unproved in the source paper and is intentionally not formalized.

Simulation figures `fronts.pdf` and `zoom.pdf` (`scheme-1.6.tex:12121-12127`) are numerical simulation plots only. Mathematical diagrams (`Geng-chars.pdf`, `scheme-1.6.tex:9379-9952`, and inline TikZ figures across `scheme-1.6.tex`) are captured formally in the corresponding definitions and theorems (`CompositeWave`, `MultiRarefaction`, `Continuation`, `PeriodicCycle`, `PeriodicBreakdown`).

## Modules

- [Papers/arxiv_2411_09086.lean](Papers/arxiv_2411_09086/) — root export importing all 37 modules below.
- `ConservationLaw.lean` — strictly hyperbolic systems, wave-curve families, Rankine–Hugoniot and Lax shock loci, linear/diagonal test systems.
- `PiecewiseBV.lean` — midpoint-normalized BV step functions, total variation, and Dirac-sum vector measures.
- `BVPartition.lean` — BV oscillation partitions and integrability on compact intervals.
- `HellySelection.lean` — BV Helly selection theorem (`bv_exists_subseq_tendsto_univ`) and countable-family diagonalization on `EuclideanSpace ℝ (Fin N)`.
- `WeakStar.lean` — Gelfand time derivatives (`HasGelfandTimeDeriv`), `MemBVWeakStarSpace`, and `IsBVWeakStarSolution` (Definitions 2.1–2.2).
- `MovingJump.lean` — time-varying moving-jump calculus (Lemma 2.3), Sobolev `H^{-b}` embeddings (`b > 1/2`), and `IsSobolevWeakStarSolution`.
- `CenteredWave.lean` — characteristic focusing maps, centered simple waves, and compression collapse (Lemma 3.1).
- `GeneralizedRiemann.lean` — generalized Riemann problem (`gRP`, Definition 3.2, Assumption 3.3), uniqueness counterexample (`grp_chord_independence_not_unique`), and geometric Lipschitz frame-deflection uniqueness (`existsUnique_grpSolution_of_frame_deflection`, Lemma 3.4).
- `DiscretizedRiemann.lean` — discretized generalized Riemann solutions (`dgRS`) and bracketed wave speeds (Lemma 3.5).
- `JumpResidual.lean` — jump-residual vector, preconditioned residual bounds, and $O(\eta^2)$ discretized Riemann estimates.
- `WaveBookkeeping.lean` — `WaveFront`, `WaveSequence`, pairwise interaction geometry, accelerated collapse, and overlap avoidance.
- `WaveSpeed.lean` — orthogonal least-squares wave speed, angle characterization, and $O(|\zeta|^3)$ residual bounds (Lemma 4.1).
- `MultiRarefaction.lean` — multi-rarefaction fans, speeds, and residual bounds (Lemma 4.2).
- `CompositeChain.lean` — carrier assignments, balanced/unbalanced composites, and composite wave chains.
- `CompositeWave.lean` — composite least-squares speeds and Cholesky-orthonormal residual estimates (Lemma 4.3).
- `Initialization.lean` — piecewise-constant initialization `initWaveSeq` and BV-difference counterexample (Lemma 5.1).
- `InitBounds.lean` — uniform consistency and positive first-interaction time bounds for `initWaveSeq` (Lemma 5.1).
- `InitErrorBounds.lean` — total variation equivalence and sharp $L^1$ initialization error bounds directly linking `u₀`, `initPiecewiseCont`, and `initPiecewiseConst` (Lemma 5.1).
- `Reconstruction.lean` — wave-front profile reconstruction and uniform BV equivalence under separated, coercive, or compact-ball conditions (Lemma 5.2).
- `ReconstructionWitnesses.lean` — local zero-residual profile extension (`reconProfile_local_zero_residual_extension`), support witnesses (`reconstructWaveSeq_nonvacuity_burgers2`, `reconstructWaveSeq_bv_equiv_compact_witness_burgers2`), and overlapping-cancellation counterexample (`reconstructWaveSeq_overlap_bv_counterexample`) on `burgers2Law` (Lemma 5.2).
- `Continuation.lean` — `mftApprox`, `waveSeqTimeDeriv`, interval-glued Gelfand time derivatives (`hasGelfandTimeDeriv_mftApprox`, `hasGelfandTimeDeriv_comp_mftApprox`), and weak* regularity (Theorem 6.1).
- `AlphaRayContinuation.lean` — `AlphaRayConditionAt` (Definition 6.2), backward cone geometry $D_\Delta$, `IsAccumulatingConeTrajectory`, bounded-accumulation non-vacuity (`bounded_accumulating_cone_witness`), and blowup/non-accumulation at `sSup (Set.range t)` (Theorem 6.3, Corollary 6.4).
- `Convergence.lean` — global group and measure residual estimates (Lemma 7.1, Lemma 7.2), active balanced-composite witness (`balancedComposite_residual_bound_witness`), $L^1_{\mathrm{loc}}$ Lipschitz stability, BV-continuity counterexamples, and Helly compactness convergence (Theorem 7.3).
- `SobolevConvergence.lean` — `mftApprox` convergence with $L^1_{\mathrm{loc}}$-converging initial data to BV-weak* and Sobolev $H^{-b}$ weak* solutions (Theorem 7.3, Corollary 7.4).
- `Witnesses.lean` — unconditional non-degenerate joint-hypothesis witnesses (`twoWaveTraveling_witness_converges`, `balancedComposite_mftApprox_witness_converges`, `no_finite_accumulation_twoWave_witness`, `continuation_alphaRay_witness`).
- `EulerLagrangian.lean` — $3 \times 3$ Lagrangian gas dynamics, `ThermodynamicEnthalpy`, polytropic gas laws, simple waves, and Hugoniot branches.
- `EulerRiemann.lean` — global unique solvability of the full-width Euler gRP (rarefactions, positive-width compressive simple waves, and shocks) outside vacuum (Lemma 8.1).
- `LagrangianEulerian.lean` — spatial Euler system, BV/$L^\infty$ Wagner coordinate bi-Lipschitzness and inversion, full Lagrangian/Eulerian mFT wave-sequence residual equivalence, and BV-weak* limit equivalence (Lemma 8.2, Lemma 8.3).
- `EulerResidual.lean` — Lagrangian gas dynamics preconditioner, impedance ratio $\beta$, and cubic residual bounds (Lemma 8.4).
- `IsentropicLaw.lean` — $2 \times 2$ Lagrangian $p$-system, impedance convexity, isothermal and $\gamma$-law gases.
- `IsentropicWave.lean` — Riemann invariants, shock velocity jumps, and strict submodularity along Hugoniot curves.
- `IsentropicResidual.lean` — boundary/large-amplitude counterexamples (Lemma 9.1) and strict subadditivity of simple-wave residuals (Lemma 9.2).
- `IsentropicInteraction.lean` — sharp positive interaction estimates for crossing, merging, and collapsing waves (Lemma 9.1).
- `GlimmPotential.lean` — Glimm potential framework (Assumption 9.3), $p$-system mFT step semantics (`IsPSystemMFTStep`) with concrete `IsentropicPressureLaw` producers, uniform wave-count bound (Lemma 9.4), two-in-two-out regime (Corollary 9.5), and time-scoped no finite accumulation (Theorem 9.6).
- `PSystemConvergence.lean` — end-to-end $p$-system mFT continuation, uniform $O(\varepsilon^{2 e_s})$ residual convergence rate, convergence to a $BV$-weak* solution of `isentropicConservationLaw P`, and isothermal crossing-shock witness (Corollary 9.7).
- `PeriodicCycle.lean` — cycle-admissible pressure laws, five-point wave cycle, and closure threshold (Lemma 9.8).
- `PeriodicBreakdown.lean` — critical strength `cycleCriticalStrength` and front-count blowup for closed periodic cycles (Lemma 9.8, Corollary 9.9).

## Source Correspondence

| Compiled TeX Item | Source (`scheme-1.6.tex`) | Formalized Declarations (`Papers.arxiv_2411_09086.*`) |
|---|---|---|
| Theorem 1.1 / Theorem 6.1 | L338–355, L7398–7420 | `mftApprox_memBVWeakStarSpace`, `hasGelfandTimeDeriv_mftApprox`, `hasGelfandTimeDeriv_comp_mftApprox`, `hasGelfandTimeDeriv_waveSeqRealization`, `waveSeqTimeDeriv_variation_le`, `continuation_alphaRay_witness` |
| Theorem 1.2 / Theorem 6.3 | L373–379, L7594–7601 | `IsAccumulatingConeTrajectory`, `no_finite_accumulation_of_alphaRayCondition`, `no_finite_accumulation_of_alphaRayCondition_at_sup`, `exists_not_alphaRayConditionAt_of_finite_accumulation`, `bounded_accumulating_cone_witness`, `continuation_alphaRay_witness` |
| Theorem 1.3 / Theorem 7.3 | L391–401, L7949–7967 | `mft_subsequence_bvWeakStarSolution`, `mft_subsequence_bvWeakStarSolution_of_hasGelfandTimeDeriv`, `mftApprox_subsequence_bvWeakStarSolution`, `twoWaveTraveling_witness_converges`, `balancedComposite_mftApprox_witness_converges` |
| Theorem 1.4 / Theorem 9.6 | L426–435, L9237–9243 | `no_finite_accumulation_of_interactions`, `no_finite_accumulation_twoWave_witness` |
| Definition 2.1 | L582–594 | `HasGelfandTimeDeriv`, `MemBVWeakStarSpace`, `IsBVWeakStarSolution`, `isBVWeakStarSolution_iff_forall_contDiff_one` |
| Definition 2.2 | L630–641 | `weakStarResidual`, `weakStarResidual_def`, `isBVWeakStarSolution_iff_residual_ae_zero` |
| Lemma 2.3 | L687–704 | `integral_sub_piecewiseFromLevels_timeVarying`, `hasGelfandTimeDeriv_piecewiseFromLevels`, `weakStarResidual_piecewiseFromLevels`, `variation_weakStarResidual_piecewiseFromLevels` |
| Lemma 3.1 | L1025–1052 | `charFocusMap`, `bijOn_charFocusMap`, `centeredWaveInitial`, `existsUnique_centeredWaveInitial`, `monotone_eigenval_centeredWaveInitial`, `antitone_eigenval_centeredWaveInitial`, `centeredSimpleWave` |
| Definition 3.2 | L1125–1139 | `IsAdmissibleGRPWidths`, `grpBranch`, `grpChain`, `IsGRPSolution`, `grpInitial` |
| Assumption 3.3 | L1167–1173 | `IsGloballyUniquelySolvableGRP`, `isGloballyUniquelySolvableGRP_linearWaveCurveFamily`, `isGloballyUniquelySolvableGRP_burgers2WaveFamily` |
| Lemma 3.4 | L1186–1208 | `grp_chord_independence_not_unique`, `existsUnique_grpSolution_of_frame_deflection`, `existsUnique_grpSolution_of_frame_deflection_on_range`, `grpSolution_frame_deflection_witness` |
| Lemma 3.5 | L1564–1606 | `IsDiscretizedGRPSolution`, `exists_discretizedGRPSolution`, `exists_characteristic_bracketed_dgRSSpeeds`, `dgRSPreconditionedResidual_variation_le_cubic` |
| Lemma 4.1 | L1805–1862 | `leastSquaresSpeedVec_unique_min`, `norm_precondResidual_angle_eq`, `simpleWave_leastSquares_bounds`, `simpleWave_residual_of_speed_power_bound`, `elemCurve_shock_leastSquares_bounds` |
| Lemma 4.2 | L2999–3023 | `multiRarefactionSpeed`, `strictMono_multiRarefactionSpeed`, `multiRarefactionResidual`, `multiRarefaction_residual_bound`, `multiRarefaction_residual_bound_simplified` |
| Lemma 4.3 | L4342–4360 | `composite_leastSquares_speed_and_residual`, `cholesky_precond_orthonormal`, `composite_cholesky_weights_and_speed`, `composite_cholesky_diagonalConservationLaw` |
| Lemma 5.1 | L4820–4847 | `initWaveSeq`, `initPiecewiseConst`, `init_bv_difference_counterexample`, `initWaveSeq_consistent`, `initWaveSeq_firstInteractTime_pos`, `initWaveSeq_variation_equiv`, `initPiecewiseCont_L1_sub_le`, `initPiecewiseConst_L1_sub_le`, `initPiecewiseConst_total_L1_sub_le` |
| Lemma 5.2 | L7310–7324 | `reconstructWaveSeq`, `reconstructWaveSeq_overlap_bv_counterexample`, `eVariationOn_reconstructWaveSeq_le`, `reconFamilyComponent_bv_equiv`, `reconstructWaveSeq_bv_equiv_of_separated`, `reconstructWaveSeq_bv_equiv_of_coercive`, `reconstructWaveSeq_bv_equiv_of_compact`, `reconProfile_local_zero_residual_extension` |
| Definition 6.2 | L7581–7589 | `rayTrace`, `AlphaRayConditionAt`, `alphaRayConditionAt_iff_metric` |
| Corollary 6.4 | L7662–7670 | `exists_not_alphaRayConditionAt_of_bv_blowup` |
| Lemma 7.1 | L7723–7733 | `initial_residual_bound` |
| Lemma 7.2 | L7804–7816 | `waveSequence_group_vectorResidual_bound`, `waveSequence_residual_bound`, `balancedComposite_residual_bound_witness` |
| Corollary 7.4 | L8091–8096 | `IsSobolevWeakStarSolution`, `IsBVWeakStarSolution.isSobolevWeakStarSolution`, `mft_subsequence_sobolevWeakStarSolution`, `mftApprox_subsequence_sobolevWeakStarSolution` |
| Conjecture 7.6 | Section 7 | *(unproved open conjecture; intentionally not formalized)* |
| Lemma 8.1 | L8222–8233 | `IsEulerGRPSolution`, `eulerVacuumCondition`, `existsUnique_eulerGRPSolution_iff_not_vacuum`, `existsUnique_eulerGRPSolution_of_not_integrable`, `eulerGRPSolution_polytropic_iff`, `eulerGRPSolution_positiveWidth_compressive_witness`, `eulerVacuum_rarefaction_gap` |
| Lemma 8.2 | L8398–8409 | `eulerSpatialLaw`, `eigenval_eulerSpatialLaw_eq`, `eigenvec_eulerSpatialLaw_eq`, `eulerSpeedOfLagrangian`, `hasRankineHugoniot_eulerSpatialLaw_iff` |
| Lemma 8.3 | L8580–8585 | `spatialToMaterial`, `materialToSpatial`, `wagnerCoord_biLipschitz`, `wagnerCoord_biLipschitz_of_boundedVariationOn`, `trajectory_eulerSpeed_eq`, `eulerJumpResidual_transfer_eq`, `eulerJumpResidual_equiv_on_compact`, `eulerianWaveSeq`, `eulerianWaveSeq_residual_equiv_on_compact`, `wagner_bv_and_limit_equiv`, `eulerian_mft_limit_isBVWeakStarSolution` |
| Lemma 8.4 | L8720–8734 | `eulerBeta`, `eulerPreconditioner`, `eulerPreconditionedResidual`, `eulerPreconditionedResidual_simpleWave_eq`, `eulerLeastSquaresSpeed_isMin`, `eulerSimpleWave_leastSquares_bounds` |
| Lemma 9.1 | L8876–8890 | `IsentropicPressureLaw.forwardSimpleWave_crossing_backwardShock_abs_strength_lt`, `IsentropicPressureLaw.merge_rarefaction_reflected_waveStrength_neg`, `isothermal_crossing_shock_strength_unchanged`, `monatomic_crossing_shocks_strength_strict_decrease`, `monatomic_merge_rarefaction_reflected_strength_const` |
| Lemma 9.2 | L8938–8943 | `IsentropicPressureLaw.norm_precondResidualVec_add_lt`, `IsentropicPressureLaw.sum_norm_precondJumpResidual_lt_of_isSimpleWave` |
| Assumption 9.3 | L9042–9059 | `IsGlimmPotentialStep`, `IsDecreasingGlimmPotential`, `IsDecreasingGlimmPotentialBefore` |
| Lemma 9.4 | L9088–9097 | `IsPSystemMFTStep`, `uniform_wave_count_bound` |
| Corollary 9.5 | L9194–9207 | `IsTwoInTwoOutStep`, `exists_twoInTwoOut_after` |
| Corollary 9.7 | L9327–9332 | `heavyPassengerWeight`, `residual_uniform_convergence_rate`, `psystem_mft_convergence_rate_witness` |
| Lemma 9.8 | L10609–10627 | `IsentropicPressureLaw.IsCycleAdmissible`, `isCycleAdmissible_gammaPressureLaw`, `IsentropicPressureLaw.cycleZ5`, `IsentropicPressureLaw.cycle_closure_iff`, `IsentropicPressureLaw.cycleCriticalStrength_spec`, `IsentropicPressureLaw.cycle_no_closure_of_lt_cycleCriticalStrength` |
| Corollary 9.9 | L12103–12108 | `IsentropicPressureLaw.cycleMinResidual_pos`, `IsentropicPressureLaw.unsplit_closed_cycle_residual_ge_cycleMinResidual`, `IsentropicPressureLaw.closed_cycle_simpleWave_partition_count_gt`, `IsentropicPressureLaw.closed_cycle_mft_breakdown` |

## Formalization Notes

During formalization of `arXiv:2411.09086v4`, seven minor technical refinements relative to the source presentation were identified, accompanied by explicit counterexamples on genuine carriers and sharp repaired statements proving all downstream consequences:

1. **Generalized Riemann uniqueness hypothesis (Lemma 3.4, `scheme-1.6.tex:1186-1208`):** Pairwise linear independence of individual wave-curve chords alone does not imply global uniqueness of gRP solutions; `GeneralizedRiemann.lean` proves a counterexample (`grp_chord_independence_not_unique`) on a $3 \times 3$ linearly degenerate system (`chordCounterexampleLaw`) and proves uniqueness under a geometric Lipschitz frame-deflection contraction bound (`existsUnique_grpSolution_of_frame_deflection`, `grpSolution_frame_deflection_witness`).
2. **Initialization BV-difference bound (Lemma 5.1, `scheme-1.6.tex:4820-4847`):** Because discontinuous shift differences need not shrink in the $BV$ norm, `Initialization.lean` proves an explicit $2 \times 2$ counterexample (`init_bv_difference_counterexample`) on `burgers2Law`, while `InitBounds.lean` and `InitErrorBounds.lean` establish the sharp $BV$ equivalence (`initWaveSeq_variation_equiv`) and $L^1$ approximation bounds (`initPiecewiseCont_L1_sub_le`, `initPiecewiseConst_L1_sub_le`, `initPiecewiseConst_total_L1_sub_le`).
3. **Reconstruction lower $BV$ bound (Lemma 5.2, `scheme-1.6.tex:7310-7324`):** Overlapping wave supports or canceling opposite-family eigenvectors can reduce `eVariationOn (reconstructWaveSeq ...)` arbitrarily below the sum of strengths (`reconstructWaveSeq_overlap_bv_counterexample` in `ReconstructionWitnesses.lean` on `burgers2Law` / `burgers2WaveFamily`); `Reconstruction.lean` proves the uniform sharp lower bound under separated supports (`reconstructWaveSeq_bv_equiv_of_separated`), uniform cross-family coercivity (`reconstructWaveSeq_bv_equiv_of_coercive`), or compact-ball eigenvector proximity (`reconstructWaveSeq_bv_equiv_of_compact`), and `ReconstructionWitnesses.lean` establishes the local zero-residual profile extension (`reconProfile_local_zero_residual_extension`).
4. **Backward cone time factor (Theorem 6.3, `scheme-1.6.tex:7594-7640`):** The definition of the backward cone $D_\Delta$ in the proof of Theorem 6.3 omits the apex time $t_\infty$ inside $(t_\infty - t)$ (`backwardConeFormula_without_tInf_not_collapse`); `AlphaRayContinuation.lean` formalizes the exact cone `backwardConeTriangle` (`mem_backwardConeTriangle_iff`, `backwardConeTriangle_slice_at_apex`) and proves `no_finite_accumulation_of_alphaRayCondition` and `exists_not_alphaRayConditionAt_of_bv_blowup` at $t_* = \sup_i t_i \le t_{\mathrm{blowup}}$.
5. **$BV$ continuity and quadratic Nemytskii composition in Theorem 7.3 (`scheme-1.6.tex:7949-8090`):** Pointwise a.e. convergence with uniform $BV$ bounds does not imply convergence in the $BV$ norm (`heavisideShift_bv_norm_gap`) or strong $BV$ continuity under nonlinear maps (`quadratic_nemytskii_bv_counterexample`); `Convergence.lean` establishes convergence directly using Helly compactness (`bv_exists_subseq_tendsto_univ`) and $L^1_{\mathrm{loc}}$ time equicontinuity (`l1Loc_lipschitz_of_hasGelfandTimeDeriv`, `continuousOn_fluxDerivPair_of_l1Loc_cont`, `mft_subsequence_bvWeakStarSolution`).
6. **Preconditioned simple-wave residual component sign (Lemma 8.4, `scheme-1.6.tex:8698-8715, 8749`):** The third component of the preconditioned simple-wave residual carries a sign slip in the expansion of $A R$ and $R_*$; `EulerResidual.lean` proves the exact componentwise identity (`eulerPreconditionedResidual_simpleWave_eq`), leaving the least-squares norm objective (`eulerLeastSquaresSpeed_isMin`) and cubic bounds (`eulerSimpleWave_leastSquares_bounds`) unaffected.
7. **Isentropic interaction monotonicity cases (Lemma 9.1, `scheme-1.6.tex:8876-8890`):** Three boundary or large-amplitude regimes differ from the simplified inequality summary: for isothermal flow ($\gamma = 1$, $c'' = 0$), crossing a simple wave and a shock leaves absolute strength unchanged (`isothermal_crossing_shock_strength_unchanged`); for monatomic gas ($\gamma = 5/3$), crossing shocks can strictly decrease opposite shock strength (`monatomic_crossing_shocks_strength_strict_decrease`); and merging a shock with a rarefaction can preserve reflected strength (`monatomic_merge_rarefaction_reflected_strength_const`). `IsentropicInteraction.lean` establishes the sharp non-strict and strict interaction theorems under the exact pressure-law convexity (`deriv (deriv P.impedance)`) and sub-cancellation hypotheses.

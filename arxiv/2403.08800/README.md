# Accurate and Warm-Startable Linear Cutting-Plane Relaxations for ACOPF

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, second-order cone relaxations, cut
separation theorems, cutting-plane algorithm invariants, and warm-start validity results from
Daniel Bienstock and Matías Villagra, *Accurate and Warm-Startable Linear Cutting-Plane
Relaxations for ACOPF* (`arXiv:2403.08800`).

## Formalization Notes

The notes below record mathematical discrepancies observed while formalizing the compiled source
`paper_cdc.tex` of Daniel Bienstock and Matías Villagra,
*Accurate and Warm-Startable Linear Cutting-Plane Relaxations for ACOPF* (`arXiv:2403.08800`).
Each entry includes a compiling Lean 4 counterexample satisfying all standing and local
assumptions of the paper, together with the amended formulation proved in the formalization.

---

### 1. Off-Diagonal Signs in Reactive Power Flow Equations (`(1f)`–`(1g)` and `(4c)`–`(4d)`)

- **Location**: `paper_cdc.tex`, Section II.A (`AC:def_from_reactivepower`, line 141;
  `AC:def_to_reactivepower`, line 143) and Section II.C.1 (`SOCP:def_to_reactivepower`, line 215;
  `SOCP:def_from_reactivepower`, line 216). (In addition, the unnumbered admittance matrix display
  at line 160 prints $G_{mm} + j B_{mk}$ in the $(2,2)$ entry in place of $G_{mm} + j B_{mm}$.)
- **Note**: With complex power $S_{km} = V_k I_{km}^* = P_{km} + j Q_{km}$ (line 226) and
  admittance matrix $Y = G + j B$ (Appendix B, line 1038), expanding
  $V_k (Y_{kk} V_k + Y_{km} V_m)^*$ yields
  $$Q_{km} = -B_{kk} v_k^{(2)} - B_{km} c_{km} + G_{km} s_{km}, \qquad
    Q_{mk} = -B_{mm} v_m^{(2)} - B_{mk} c_{km} - G_{mk} s_{km}.$$
  Equations `(1f)`–`(1g)` and `(4c)`–`(4d)` print the opposite signs on the off-diagonal terms
  ($+B_{km} c_{km} - G_{km} s_{km}$ and $+B_{mk} c_{km} + G_{mk} s_{km}$). Under the printed signs,
  neither the complex power identity $P_{km}^2 + Q_{km}^2 = v_k^{(2)} i_{km}^{(2)}$ (`(5)`) nor
  the Jabr/$i^{(2)}$ equivalence (Proposition 1) holds.
- **Counterexample (`Acopf.lean`)**: `Papers.arxiv_2403_08800.paper_reactive_flow_violates_fundamental_eq`
  evaluates a lossless simple transmission line ($r = 0, x = 1$, so $g = 0, b = -1, \tau = 1,
  \sigma = 0, y^{\mathrm{sh}} = 0$) at flat polar voltages $V_k = V_m = 1$ ($\theta_k = \theta_m = 0$,
  so $v_k^{(2)} = v_m^{(2)} = c_{km} = 1, s_{km} = 0$ and $i_{km}^{(2)} = 0$). The printed formula
  gives $Q_{km}^{\mathrm{paper}} = 2$, yielding $P_{km}^2 + (Q_{km}^{\mathrm{paper}})^2 = 4 > 0 =
  v_k^{(2)} i_{km}^{(2)}$ despite $c_{km}^2 + s_{km}^2 = v_k^{(2)} v_m^{(2)}$.
- **Formalization**: `PiBranch.flowQFrom` and `PiBranch.flowQTo` use the signs derived directly from
  $S_{km} = V_k I_{km}^*$ and $S_{mk} = V_m I_{mk}^*$ (`PiBranch.complexPowerFrom_polar`,
  `PiBranch.complexPowerTo_polar`), under which the exact identity
  $P_{km}^2 + Q_{km}^2 - v_k^{(2)} i_{km}^{(2)} = \beta_{km}(c_{km}^2 + s_{km}^2 - v_k^{(2)}
  v_m^{(2)})$ holds for all $\pi$-model branches (`PiBranch.flow_normSq_sub_mul_i2Expr`).

---

### 2. Missing $G_{mm}$ Bound in Proposition 2 (`prop:jabrouter`) and Proof Step in Appendix C (`appendix:jabrouter`)

- **Location**: `paper_cdc.tex`, Section III.A.1 (Proposition 2, `prop:jabrouter`, lines 288–290)
  and Appendix C (`appendix:jabrouter`, line 1061).
- **Note**:
  1. Proposition 2 states that for a branch with $G_{kk} > 0 > G_{km} = G_{mk} \ge -G_{kk}$ and
     $B_{km} = B_{mk}$, the Jabr inequality $c_{km}^2 + s_{km}^2 \le v_k^{(2)} v_m^{(2)}$ implies
     $P_{km} + P_{mk} \ge 0$ as an outer-envelope approximation inequality. Because $G_{mm}$ is not
     bounded in the statement (even though Appendix C invokes $\min\{G_{kk}, G_{mm}\}$), the claim
     can fail when $-G_{km} > \sqrt{G_{kk} G_{mm}}$.
  2. In Appendix C (line 1061), the intermediate lower bound
     $G_{kk} v_k^{(2)} + G_{mm} v_m^{(2)} + 2 G_{km} c_{km} \ge \min\{G_{kk}, G_{mm}\}
     (v_k^{(2)} + v_m^{(2)} - 2 c_{km})$ does not hold when $c_{km} < 0$ and
     $-G_{km} < \min\{G_{kk}, G_{mm}\}$.
- **Counterexamples (`Relaxations.lean`)**:
  1. `Papers.arxiv_2403_08800.prop_jabrouter_verbatim_counterexample`: on the $\pi$-model branch
     with $g = 3/2, b = 0, g^{\mathrm{sh}} = -1, b^{\mathrm{sh}} = 0, \tau = 1/2, \sigma = 0$, we
     have $G_{kk} = 4 > 0 > G_{km} = G_{mk} = -3 \ge -4 = -G_{kk}$, $G_{mm} = 1$, and
     $B_{km} = B_{mk} = 0$, yet at flat voltages $v_k^{(2)} = v_m^{(2)} = c_{km} = 1, s_{km} = 0$
     (satisfying $c_{km}^2 + s_{km}^2 = v_k^{(2)} v_m^{(2)}$), $P_{km} + P_{mk} = -1 < 0$.
  2. `Papers.arxiv_2403_08800.prop_jabrouter_appendixC_step_counterexample`: on the symmetric
     branch $g = 1, b = 0, g^{\mathrm{sh}} = 2, b^{\mathrm{sh}} = 0, \tau = 1, \sigma = 0$
     ($G_{kk} = G_{mm} = 2, G_{km} = G_{mk} = -1$) at $v_k^{(2)} = v_m^{(2)} = 1, c_{km} = -1,
     s_{km} = 0$, we have $P_{km} + P_{mk} = 6 < 8 = \min\{G_{kk}, G_{mm}\}(v_k^{(2)} + v_m^{(2)}
     - 2 c_{km})$.
- **Formalization**: Adding the matching $G_{mm}$ hypothesis $-\min\{G_{kk}, G_{mm}\} \le G_{km} \le 0$
  (matching lines with no transformer and nonnegative shunt conductance, where $G_{kk} = G_{mm}$),
  `prop_jabr_outer_active_loss_nonneg` proves $P_{km} + P_{mk} \ge 0$ for all signs of $c_{km}$
  via the exact conic decomposition `active_loss_conic_combination`:
  $$P_{km} + P_{mk} = (G_{kk} + G_{km}) v_k^{(2)} + (G_{mm} + G_{km}) v_m^{(2)}
    + (-G_{km})(v_k^{(2)} + v_m^{(2)} - 2 c_{km}).$$
  Furthermore, `prop_jabrouter_iff_sqrt` establishes the sharp necessary and sufficient condition
  $-G_{km} \le \sqrt{G_{kk} G_{mm}}$ (for $G_{kk}, G_{mm} > 0 > G_{km}$) realized by a single
  tilted rotated-cone outer-envelope cut `(12)`.

---

### 3. Norm Normalization for Maximum Violation in Corollary 1 (`cor:cuts`)

- **Location**: `paper_cdc.tex`, Section III.A.2 (Corollary 1, `cor:cuts`, lines 318–328).
- **Note**: Corollary 1 pulls back the Proposition 3 deepest cut through the linear map
  $L(x, y, w, z) = (2x, 2y, w - z, w + z)$ from `(11)`, obtaining
  $$4\bar{x}\, x + 4\bar{y}\, y + ((\bar{w} - \bar{z}) - n_0)\, w + (-(\bar{w} - \bar{z}) - n_0)\, z \le 0,
    \qquad n_0 = \|(2\bar{x}, 2\bar{y}, \bar{w} - \bar{z})^\top\|_2,$$
  and states that this cut achieves the maximum violation by $(\bar{x}, \bar{y}, \bar{w}, \bar{z})$.
  Because $L^\top L = \mathrm{diag}(4, 4, 2, 2)$ is not a scalar multiple of the identity on
  $\mathbb{R}^4$, the pullback cut is valid and strictly violated and uniquely maximizes the
  violation normalized in the SOC-transformed dual norm
  $\|(L^\top)^{-1} a\|_2 = \sqrt{(a_0^2 + a_1^2)/4 + (a_2^2 + a_3^2)/2}$, but it does not in
  general maximize the standard Euclidean-normalized violation $(a^\top \bar{p} - d)/\|a\|_2$ in
  $\mathbb{R}^4$.
- **Counterexample (`CutSeparation.lean`)**:
  `Papers.arxiv_2403_08800.cor_cuts_not_euclidean_optimal_counterexample` takes
  $\bar{p} = (2, 0, 3, 0) \notin C$ (with $\bar{w} + \bar{z} = 3 > 0$ and $n_0 = 5$). Corollary 1
  yields the cut $8x - 2w - 8z \le 0$ with squared Euclidean-normalized violation $25/33$, whereas
  the valid rotated-cone cut $42x - 9w - 49z \le 0$ achieves strictly greater squared
  Euclidean-normalized violation $3249/4246 > 25/33$.
- **Formalization**: `cor_cuts_valid` and `cor_cuts_strictly_violated` establish validity and strict
  separation for all $(\bar{x}, \bar{y}, \bar{w}, \bar{z}) \notin C$ with $\bar{w} + \bar{z} > 0$,
  and `cor_cuts_max_violation_transformed` proves unique maximum violation in the transformed
  dual norm induced by $L$, matching the proof via `(11)` and Proposition 3.

## Source & Attribution

- **Title**: *Accurate and Warm-Startable Linear Cutting-Plane Relaxations for ACOPF*
- **Author(s)**: Daniel Bienstock, Matias Villagra
- **Copyright**: Copyright © 2024 Daniel Bienstock, Matias Villagra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08800 (`arXiv:2403.08800v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope

- **Formalized mathematical content**: All mathematical formulations, propositions, corollaries,
  algorithmic invariants, warm-start soundness arguments, and appendix derivations in the compiled
  source (`paper_cdc.tex`) are formalized inside
  `namespace Papers.arxiv_2403_08800`, building on canonical `Mathlib` types (`ℂ`, `Matrix`,
  `EuclideanSpace`, `Metric.closedBall`) and `ProperCone.secondOrderCone` from
  `PaperLib.Optimization.Conic.SecondOrderCone`.
- **Empirical boundary**: The commercial solver benchmark tables in Section III.C (Gurobi,
  Knitro, and Mosek runtimes and numerical bounds on PEGASE, ACTIVSg, and PGLib test grids) are
  empirical computational measurements outside formal proof scope. Both the mathematical
  warm-start justification in Section III.C.3 and the inconsistency of the Appendix A
  `case1354pegase` Irreducible Inconsistent Subsystem (IIS) are formally proved.
- **Source discrepancies**: Three mathematical discrepancies in `arXiv:2403.08800` (reactive power
  off-diagonal signs in `(1f)`–`(1g)`/`(4c)`–`(4d)`, missing $G_{mm}$ bound in Proposition 2 and
  an intermediate bound in Appendix C, and norm choice for maximum violation in Corollary 1) are
  documented with compiling counterexamples and adjusted formulations in
  `## Formalization Notes`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2403_08800.lean`](Papers/arxiv_2403_08800/) | Umbrella module re-exporting the four submodules. |
| [`Acopf.lean`](Papers/arxiv_2403_08800/Acopf.lean) | Physical $\pi$-model `PiBranch`, complex admittance matrix, Ohm's law, Appendix B $i^{(2)}$ expansion, master algebraic identity `flow_normSq_sub_mul_i2Expr`, simple-line identities `(17)`–`(18)`, polar ACOPF / base LP $M_0$ / Jabr SOCP / $i^{(2)}$ SOCP formulations, lifting theorems, and Note 1 counterexample. |
| [`CutSeparation.lean`](Papers/arxiv_2403_08800/CutSeparation.lean) | Valid linear cuts, deepest-cut projection duality (`deepest_cut_of_nearest_point`), Proposition 3 / Appendix D (`prop_projection_max_violation`, `prop_projection_euclidean`), Corollary 1 (`cor_cuts_valid`, `cor_cuts_strictly_violated`, `cor_cuts_max_violation_transformed`) + Note 3 counterexample, and Proposition 4 / Appendix E (`prop_thermalcuts_max_violation`, `prop_thermalcuts_fin2`). |
| [`Relaxations.lean`](Papers/arxiv_2403_08800/Relaxations.lean) | Proposition 1 (`prop_jabr_iff_i2_of_unbounded`, `jabrOptVal_eq_i2OptVal_of_unbounded`, 2-bus strict separation `prop_i2_strictly_stronger_witness`, Appendix A IIS `appendixA_iis_inconsistent`), rotated-cone rewrite `(11)` and outer-envelope cuts `(12)`, and Proposition 2 / Appendix C (`prop_jabr_outer_active_loss_nonneg`, sharp `prop_jabrouter_iff_sqrt`, and Note 2 counterexamples). |
| [`CuttingPlane.lean`](Papers/arxiv_2403_08800/CuttingPlane.lean) | Cut families and violation measures, sparse branch linear cuts (`jabrCutOf`, `i2CutOf`, `thermalFromCutOf`, `thermalToCutOf`), $\epsilon_{\mathrm{par}}$-parallel rejection, cut age and $\epsilon$-slack cleanup, Algorithm 1 (`Cutplane`) soundness and stalling termination, and warm-start validity under load/operational-limit perturbations and branch shut-off contingencies. |

## Paper-to-Lean Correspondence

| Paper item (`paper_cdc.tex`) | Lean declaration(s) (`Papers.arxiv_2403_08800`) |
|:--- |:--- |
| Sec. II.A (`AC:firstformulation`) | `PowerNetwork`, `PolarPoint`, `PowerNetwork.IsAcopfFeasible` |
| Sec. II.C.1 (`JABR:flows`, `jabrineq`) | `LiftedPoint`, `PowerNetwork.IsJabrFeasible`, `PowerNetwork.isJabrFeasible_liftPolar` |
| Sec. II.C.2 (`fundamentalpowereq`, `i2ineq`) | `PiBranch.fundamental_power_eq`, `PowerNetwork.IsI2Feasible`, `PowerNetwork.isI2Feasible_liftPolar` |
| Prop. 1 (`prop:i2_stronger_than_jabr`) | `prop_jabr_iff_i2_of_unbounded`, `jabrOptVal_eq_i2OptVal_of_unbounded`, `prop_i2_strictly_stronger_witness` |
| App. A (`appendix:i2strongerjabr`) | `appendixA_iis_inconsistent` |
| App. B (`appendix:i2def`, `appendix:i2def_eq`) | `PiBranch.admittanceMatrix`, `PiBranch.branchCurrent_eq_ohm`, `PiBranch.normSq_branchCurrent_eq_i2Expr`, `PiBranch.flow_normSq_sub_mul_i2Expr` |
| Sec. III.A.1 (`eq:rotatedrewrite`, `eq:genericouter`) | `rotated_cone_iff_norm_le`, `rotated_cone_iff_mem_secondOrderCone`, `rotated_cone_generic_outer_cut`, `jabr_outer_envelope_nonneg` |
| Prop. 2 (`prop:jabrouter`) & App. C | `prop_jabr_outer_active_loss_nonneg`, `prop_jabrouter_branch`, `prop_jabrouter_iff_sqrt`, `prop_jabrouter_verbatim_counterexample`, `prop_jabrouter_appendixC_step_counterexample` |
| Sec. III.A.1 (L295) & III.A.3 (`i2simpleline`, `surfacejabrcone`) | `PiBranch.simpleLine_i2Expr`, `PiBranch.simpleLine_i2_implies_nonneg_loss`, `PiBranch.simpleLine_i2_upper_bound_surface` |
| Prop. 3 (`proposition:projection`) & App. D | `socProjPoint_eq_proj`, `socProj_normal_eq`, `prop_projection_valid`, `prop_projection_max_violation`, `prop_projection_euclidean` |
| Cor. 1 (`cor:cuts`) | `cor_cuts_valid`, `cor_cuts_strictly_violated`, `cor_cuts_max_violation_transformed`, `cor_cuts_not_euclidean_optimal_counterexample` |
| Prop. 4 (`prop:thermalcuts`) & App. E | `ball_projection_nearest`, `prop_thermalcuts_valid`, `prop_thermalcuts_max_violation`, `prop_thermalcuts_fin2` |
| Sec. III.B (`basemodel`, Alg. 1 `thealgorithm`) | `PowerNetwork.IsBaseFeasible`, `BranchLinearCut`, `IsEpsParallel`, `ShouldDropCut`, `updateCutPool`, `cutPoolAfterRounds`, `cuttingPlane_round_sound`, `stall_terminates` |
| Sec. III.C.3 (`subsubsection:experiments_warmstarts`) | `warmstart_rotatedCone_arbitrary_limits`, `warmstart_valid_load_gen_perturbation`, `warmstart_infeasible_certificate`, `warmstart_valid_branch_outage_i2`, `warmstart_valid_branch_outage_acopf` |

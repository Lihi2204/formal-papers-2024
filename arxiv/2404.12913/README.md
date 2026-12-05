# Influential Billboard Slot Selection under Zonal Influence Constraint

Lean 4 (`v4.36.0`) formalization of Dildar Ali, Suman Banerjee, and Yamuna Prasad,
*Influential Billboard Slot Selection under Zonal Influence Constraint* (`arXiv:2404.12913`),
in `namespace Papers.arxiv_2404_12913`.

## Scope Overview

All formalizable definitions, hardness theorems, algorithms, and illustrative examples from
`main.tex` are addressed under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Proved in full**: Definitions 1–3 (`BillboardSlot`, `BillboardInfluenceModel`,
  `ZonalBillboardProblem`), submodularity and monotonicity (bridged to
  `Cslib.Algorithms.Lean.Submodular` and `TauCeti.IsSubmodular`), **Theorem 1**
  (`\label{Theorem1}`, `main.tex:92-94`: NP-hardness and inapproximability within any constant
  factor `c > 0`, reduced from `Cslib.Complexity.VertexCover_npHard` via `SetCover`), the
  unconstrained unit-cost `(1 - e⁻¹)` greedy benchmark, a **sound Branch-and-Bound framework
  theorem** (`branchAndBound_submodular_approx`), and **Illustrative Example Table 1**
  (`\label{ETable:1}`, `main.tex:344-365`).
- **Refuted under all standing hypotheses**: **Theorem 2** (`\label{Th: Analysis}`,
  `main.tex:337-342`), the prose constant-approximation remark for Algorithm 1 (`Algo:Greedy`,
  `main.tex:99, 181`), and the Algorithm 3 (`Algo:FastBoundEstimation`, `main.tex:226, 263`)
  subtree upper-bound claim. See [Refuted Key Results](#refuted-key-results) and
  [Formalization Notes](#formalization-notes) below.
- **Empirical section (not formalized)**: Section 4 (`\label{Sec:EE}`, `main.tex:368-458`)
  reports empirical experiments on NYC and LA datasets and contains no formal mathematical claims.

## Source & Attribution

- **Title**: *Influential Billboard Slot Selection under Zonal Influence Constraint*
- **Author(s)**: Dildar Ali, Suman Banerjee, Yamuna Prasad
- **Copyright**: Copyright © 2024 Dildar Ali, Suman Banerjee, Yamuna Prasad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.12913 (`arXiv:2404.12913`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Every counterexample below satisfies all standing and local hypotheses of the paper (finite
`{0, 1}`-valued influence model, positive integer costs, non-negative zonal demands, zone-disjoint
trajectory coverage `IsZoneDisjoint`, and a non-empty feasible set `HasFeasible`), witnessed jointly
on a non-degenerate intended-domain instance by
`Papers.arxiv_2404_12913.standing_hypotheses_nonvacuous`:

- **Theorem 2 (`\label{Th: Analysis}`, `main.tex:337-342`, `arXiv:2404.12913`) — literal
  Algorithms 2 & 4**: refuted by `Papers.arxiv_2404_12913.theorem2_literal_infeasible`, which
  proves that on the feasible, zone-disjoint, `{0, 1}`-valued 2-slot instance
  `literalInfeasProblem`, literal Algorithm 2 (`Algo:BB`) invoking literal Algorithm 4
  (`Algo:BoundEstimation`) returns an infeasible slot set violating Definition 3 for every
  `θ ∈ (0, 1]`, every `ε ∈ (0, 1 - e⁻¹)`, and every permutation of the slot list.
- **Theorem 2 (`\label{Th: Analysis}`, `main.tex:337-342`, `arXiv:2404.12913`) — charitably
  repaired Algorithms 2 & 4**: even after repairing every pseudocode discrepancy in Algorithms 2
  and 4 (`boundEstimationCleaned` with zone-restricted Phase 1, standard marginal gains, no
  premature `break`, no double budget subtraction, and feasibility-gated incumbent updates in
  `branchAndBound`), the paper's defining upper-bound formula (`main.tex:324`) is refuted as a
  valid subtree upper bound by
  `Papers.arxiv_2404_12913.boundEstimationCleaned_upperBound_not_valid`, and Theorem 2's
  `(θ / 2)(1 - e⁻¹ - ε) · I(OPT)` guarantee is refuted for every `θ ∈ (0, 1]` and
  `ε ∈ (0, 1 - e⁻¹)` by
  `Papers.arxiv_2404_12913.theorem2_refuted_for_cleaned_boundEstimation`.
- **Algorithm 1 (`Algo:Greedy`) prose constant-approximation claim (`main.tex:99, 181`,
  `arXiv:2404.12913`)**: refuted under zonal constraints for every permutation of the slot list
  and every constant `c > 0` by `Papers.arxiv_2404_12913.simpleGreedy_may_be_infeasible` and
  `Papers.arxiv_2404_12913.simpleGreedy_not_const_approx`.
- **Algorithm 3 (`Algo:FastBoundEstimation`) subtree upper-bound claim (`main.tex:226, 263`,
  `arXiv:2404.12913`)**: refuted by
  `Papers.arxiv_2404_12913.fastBoundEstimation_upperBound_not_valid`, showing that the
  fractional upper-bound expression in Algorithm 3 strictly underestimates the influence of a
  feasible branch completion (`10 < 18`).

Downstream results not formalized (depend on refuted Theorem 2): None.

## Formalization Notes

1. **Zonal decomposition `I(S) = ∑_z I_z(S)` (`main.tex:77`, `arXiv:2404.12913`)**:
   Under Definition 2 (`main.tex:70-75`) and Definition 3 (`main.tex:79-81`), subadditivity gives
   `I(S) ≤ ∑_z I_z(S)` in full generality (`ZonalBillboardProblem.influence_le_sum_zonalInfluence`).
   Equality `I(S) = ∑_z I_z(S)` holds whenever each trajectory is influenced by slots from at most
   one zone (`ZonalBillboardProblem.IsZoneDisjoint`, proved in
   `ZonalBillboardProblem.influence_eq_sum_zonalInfluence_of_zoneDisjoint`), whereas when a
   trajectory passes through billboards in two distinct zones, strict inequality
   `I(S) < ∑_z I_z(S)` holds (`ZonalBillboardProblem.exists_influence_lt_sum_zonalInfluence`). Every counterexample and
   reduction in this formalization explicitly satisfies `IsZoneDisjoint`.

2. **Algorithm 1 (`Algo:Greedy`, `main.tex:99-174, 181`, `arXiv:2404.12913`)**:
   - In the pseudocode (`main.tex:116-120, 128-132, 144-148, 158-162`), removing the selected slot
     `s*` / `k*` from the candidate pool appears inside the budget `if`-branch, which would not
     terminate if the argmax slot exceeds the remaining budget. Our formalization (`greedyLoop`)
     always removes the inspected slot from the candidate list so the algorithm terminates cleanly
     and respects the budget (`simpleGreedy_totalCost_le`).
   - Although the prose at `main.tex:99` and `main.tex:181` states that Algorithm 1 achieves a
     constant approximation guarantee (motivated by the unconstrained budget-only setting of
     Zhang et al.), under zonal influence constraints the greedy selection can fail to find any
     feasible solution even when a feasible solution exists (`simpleGreedy_may_be_infeasible`),
     and thus cannot achieve any constant factor `c > 0` (`simpleGreedy_not_const_approx`).
   - For the unconstrained unit-cost special case, `unconstrained_unitCost_submodularGreedy_approx`
     verifies the classical `(1 - e⁻¹)` approximation via
     `Cslib.Algorithms.Lean.Submodular.one_sub_exp_neg_one_mul_le_submodularGreedy`.

3. **Algorithms 2–4 and Theorem 2 (`\label{Th: Analysis}`, `main.tex:180-342`, `arXiv:2404.12913`)**:
   - **Standing hypotheses**: All standing and local hypotheses of Theorem 2 are jointly
     inhabited on a non-degenerate intended-domain instance (`table1Problem`), witnessed by
     `Papers.arxiv_2404_12913.standing_hypotheses_nonvacuous`.
   - **Algorithm 3 upper bound (`main.tex:226, 263`)**: The fractional upper-bound expression in
     `fastBoundEstimation` fails subtree upper-bound soundness on `fastTrapProblem` (`10 < 18`,
     `Papers.arxiv_2404_12913.fastBoundEstimation_upperBound_not_valid`).
   - **Literal pseudocode**: In literal Algorithm 2 (`main.tex:203-212`), incumbent updates compare
     `L^a > L_G` without verifying that the candidate set `P^c` satisfies the zonal demands of
     Definition 3; in literal Algorithm 4 (`main.tex:288-321`), Phase 1 scans all unexplored slots
     regardless of zone, computes `m = I(P^a ∪ {b} | P^a) - I(p* | P^a)` (ignoring previously
     accumulated elements of `p*` and breaking on the first slot below `τ`), and subtracts
     `C(P^c)` from `B` before checking `C(P^c) + C(p*) ≤ B`. Together these cause literal
     Algorithm 2 + Algorithm 4 to return an infeasible set on `literalInfeasProblem`
     (`theorem2_literal_infeasible`).
   - **Structural failure of the upper-bound formula**: Even after repairing all of the above
     pseudocode details (`boundEstimationCleaned` together with feasibility-gated `branchAndBound`),
     the paper's defining upper-bound formula
     `U^a = I(P^c) + (B - C(P^c)) · (I(P^c ∪ {b^extra}) - I(P^c)) / C(b^extra)` (`main.tex:324`)
     computes `P^c` via a two-phase heuristic (first meeting zonal demands per zone, then filling
     remaining budget). A low-cost decoy slot in a constrained zone can have higher marginal
     density than a needed slot while saturating the budget (`C(P^c) = B`), leaving
     `B - C(P^c) = 0` so `U^a = I(P^c)` strictly underestimates the true subtree optimum
     (`boundEstimationCleaned_upperBound_not_valid`). Consequently, Algorithm 2 prunes the optimal
     branch and violates `(θ / 2)(1 - e⁻¹ - ε) · I(OPT)` for every `θ ∈ (0, 1]` and
     `ε ∈ (0, 1 - e⁻¹)` (`theorem2_refuted_for_cleaned_boundEstimation`).
   - **Positive Branch-and-Bound framework theorem**: When feasibility-gated Algorithm 2 is paired
     with any sound, monotone subtree upper-bound estimator (`IsSoundSubtreeUpperBound`,
     `IsMonotoneSubtreeUpperBound`), `branchAndBound_approx_of_sound` proves that the returned
     set `P_hat` is feasible and satisfies `θ · I(OPT) ≤ I(P_hat)` (hence also the weaker factor
     `(θ / 2)(1 - e⁻¹ - ε)` in `branchAndBound_approx_of_sound_paper_factor`). Using the
     submodular linear-relaxation upper bound `submodularUpperBound` (proved sound via
     `Cslib.Algorithms.Lean.Submodular.IsSubmodular.sub_le_sum_marginalGain_of_monotone`),
     `branchAndBound_submodular_approx` instantiates this guarantee unconditionally.

## Modules & Upstream Reuse

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2404_12913.lean` | Root re-export module |
| `Papers/arxiv_2404_12913/Defs.lean` | Definitions 1–3, influence submodularity/monotonicity, zonal decomposition |
| `Papers/arxiv_2404_12913/SetCoverHardness.lean` | Polynomial-time reduction `VertexCover ≤_p SetCover` (`setCover_npHard`) |
| `Papers/arxiv_2404_12913/Hardness.lean` | Theorem 1: NP-hardness and constant-factor inapproximability of IBSSP |
| `Papers/arxiv_2404_12913/Greedy.lean` | Algorithm 1 (`Algo:Greedy`), zonal refutation, unconstrained `(1 - e⁻¹)` bridge |
| `Papers/arxiv_2404_12913/BranchAndBound.lean` | Algorithm 2 (`Algo:BB`) and sound B&B approximation framework |
| `Papers/arxiv_2404_12913/BoundEstimation.lean` | Algorithms 3 and 4 (literal and charitably repaired forms) |
| `Papers/arxiv_2404_12913/Refutation.lean` | Table 1 verification, standing non-vacuity witness, Algorithm 3 & Theorem 2 refutations |

**Upstream `Cslib` / `CslibFrontier` / `TauCeti` declarations reused**:
- `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `marginalGain`,
  `IsSubmodular.sub_le_sum_marginalGain_of_monotone`, `IsSubmodular.marginalGain_le_of_monotone`,
  `submodularGreedy`, `one_sub_exp_neg_one_mul_le_submodularGreedy`
  (`CslibFrontier.Algorithms.Lean.Submodular.{Basic,Greedy}`)
- `TauCeti.IsSubmodular` (`TauCeti.Order.Lattice.Submodular`)
- `Cslib.Complexity.VertexCover_npHard`, `SetCover`, `SetSystem`, `encSetCover`, `NPHard`,
  `PolyTimeReducible`, `InP`, `P_ne_NP`, `PromiseProblem`, `PolyTimePromiseReducible`,
  `ComputableInPolyTime`
  (`CslibFrontier.Computability.Complexity.*`, `CslibFrontier.Computability.Machines.Turing.MultiTape.*`)

## Source-to-Lean Fidelity Map

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 1 (`main.tex:66-69`) | `BillboardSlot`, `slotStartTime`, `billboardSlotSet`, `card_billboardSlotSet` | Finite billboard set `m`, duration `Δ > 0`, slot count `q = T / Δ` matching `main.tex:65-69` | Exact tuple `(bs_i, [t, t + Δ])` with slot-count identity `card (billboardSlotSet m q) = m * q` | `Fin`, `Finset.univ`, `Fintype.card` | Universe-polymorphic/canonical `Fin`/`Finset` carriers; non-empty slot count verified | `FAITHFUL` |
| Definition 2 & Eq. (1) (`main.tex:70-76`) | `BillboardInfluenceModel`, `influence`, `influence_empty`, `influence_nonneg`, `influence_monotone`, `influence_isSubmodular`, `influence_tauCeti_isSubmodular` | Finite `Slot`, `Traj`, `prob s u ∈ [0, 1]` | `I(S) = ∑_u (1 - ∏_{s ∈ S} (1 - Pr(s, u)))`, `I(∅) = 0`, `I ≥ 0`, monotone, submodular in `Cslib` & `TauCeti` | `Finset.sum`, `Finset.prod`, `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `TauCeti.IsSubmodular` | Exact formula (1); zero proxy structs; bridged directly to upstream submodularity | `FAITHFUL` |
| Zonal decomposition (`main.tex:77`) | `ZonalBillboardProblem.influence_le_sum_zonalInfluence`, `ZonalBillboardProblem.influence_eq_sum_zonalInfluence_of_zoneDisjoint`, `ZonalBillboardProblem.exists_influence_lt_sum_zonalInfluence` | General model for `≤`; `IsZoneDisjoint` (each trajectory covered by at most one zone) for `=` | `I(S) ≤ ∑_z I_z(S)` always; `I(S) = ∑_z I_z(S)` under `IsZoneDisjoint`; strict `<` witnessed without it | `ZonalBillboardProblem`, `zoneSlots`, `zonalInfluence`, `IsZoneDisjoint` | Exact compiled claim audited; counterexample under all standing hyps + sharp condition proved | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Definition 3 & IBSSP box (`main.tex:79-89`) | `ZonalBillboardProblem`, `SatisfiesZonalConstraint`, `IsFeasible`, `HasFeasible`, `optInfluence`, `exists_isFeasible_eq_optInfluence` | Finite `Slot`, `Traj`, `Zone`, positive costs `cost s > 0`, budget `budget : ℕ`, demands `demand z ≥ 0` | `C(S) ≤ B` and `∀ z, I(S_z) ≥ σ_z`; maximization of `I(S)` over feasible sets | `BillboardInfluenceModel`, `Finset.filter`, `Finset.sup'` | Genuine finite combinatorial optimization carrier; exact feasibility and optimum attained | `FAITHFUL` |
| Theorem 1 (`\label{Theorem1}`, `main.tex:92-94`) | `theorem1_ibsspDecision_npHard`, `theorem1_gapIBSSP_npHard`, `theorem1_P_eq_NP_of_const_approx`, `theorem1_no_const_approx_of_P_ne_NP` | Decision & gap promise encodings (`EncodedIBSSP`, `WellFormed`); `c > 0` for constant-factor inapproximability; `P_ne_NP` for impossibility | IBSSP decision and any constant-ratio gap problem are `NPHard`; no poly-time `c`-approximation unless `P = NP` | `Cslib.Complexity.NPHard`, `SetCover`, `VertexCover_npHard`, `ComputableInPolyTime`, `ZonalBillboardProblem` | True multi-tape Turing-machine poly-time reduction; reduced instances are well-formed, feasible, zone-disjoint, `{0,1}`-valued | `FAITHFUL` |
| Algorithm 1 (`\label{Algo:Greedy}`, `main.tex:99-174, 181`) | `simpleGreedy`, `simpleGreedy_totalCost_le`, `simpleGreedy_may_be_infeasible`, `simpleGreedy_not_const_approx`, `unconstrained_unitCost_submodularGreedy_approx` | `ZonalBillboardProblem`, arbitrary slot permutation `slots` (`Nodup`, full coverage), zone list `zones`, any `c > 0` | Budget respected; under zonal constraints, output can be infeasible and fails every constant factor `c > 0`; recovers `(1 - e⁻¹)` without zonal constraints under unit costs | `argmaxBy`, `greedyLoop`, `Cslib.Algorithms.Lean.Submodular.submodularGreedy` | Termination repaired; prose constant-approx claim refuted for all slot permutations on feasible zone-disjoint instance | `SOURCE_REFUTED (disproved by Papers.arxiv_2404_12913.simpleGreedy_not_const_approx; logged in README.md ## Formalization Notes)` |
| Algorithm 2 (`\label{Algo:BB}`, `main.tex:180-220`) | `branchAndBound`, `branchAndBound_approx_of_sound`, `branchAndBound_approx_of_sound_paper_factor`, `branchAndBound_submodular_approx` | `ZonalBillboardProblem`, `0 < θ ≤ 1`, full-coverage `slots`, `P.HasFeasible`; sound monotone estimator (`submodularUpperBound`) | Structural termination without fuel; with `checkFeasible = true` and sound monotone estimator, output is feasible and satisfies `θ · I(OPT) ≤ I(P_hat)` | `BBNode`, `BBState`, `heapPotential`, `IsSoundSubtreeUpperBound`, `submodularUpperBound` | Genuine well-founded recursion on `heapPotential`; soundness proved via `Cslib` submodularity | `FAITHFUL` |
| Algorithm 3 (`\label{Algo:FastBoundEstimation}`, `main.tex:225-268`) | `fastBoundEstimation`, `fastBoundEstimation_singleZone_cost_le`, `fastBoundEstimation_upperBound_not_valid` | `ZonalBillboardProblem`, `zones`, branch `(incl, rem)` | Single-zone budget respected; fractional upper bound `U^a` is not a valid subtree upper bound on feasible zone-disjoint `fastTrapProblem` (`10 < 18`) | `paperUpperBoundBy`, `IsSoundSubtreeUpperBound`, `fastTrapProblem` | Exact pseudocode modeled; counterexample satisfies `IsZoneDisjoint` and `HasFeasible` | `SOURCE_REFUTED (disproved by Papers.arxiv_2404_12913.fastBoundEstimation_upperBound_not_valid; logged in README.md ## Formalization Notes)` |
| Algorithm 4 & Theorem 2 (`\label{Algo:BoundEstimation}`, `main.tex:274-342`) | `boundEstimationLiteral`, `boundEstimationCleaned`, `standing_hypotheses_nonvacuous`, `theorem2_literal_infeasible`, `boundEstimationCleaned_upperBound_not_valid`, `theorem2_refuted_for_cleaned_boundEstimation` | All standing & local hyps: `0 < θ ≤ 1`, `0 < ε < 1 - e⁻¹`, `IsZoneDisjoint`, `HasFeasible`, `{0,1}` probabilities, positive costs, `Nodup` full-coverage lists | Literal Alg. 2 + Alg. 4 returns an infeasible set for every slot permutation; charitably repaired Alg. 2 + Alg. 4 fails upper-bound validity and violates `I(S) ≥ (θ / 2)(1 - e⁻¹ - ε) · I(OPT)` for all `θ, ε` | `dropToThreshold`, `paperUpperBoundBy`, `branchAndBound`, `literalInfeasProblem`, `bbTrapProblem` | Standing hypotheses witnessed non-vacuous (`standing_hypotheses_nonvacuous`); both literal and repaired disproofs proved under standard Lean axioms; zero downstream dependents | `SOURCE_REFUTED (disproved by Papers.arxiv_2404_12913.theorem2_refuted_for_cleaned_boundEstimation; logged in README.md ## Formalization Notes)` |
| Illustrative Example Table 1 (`\label{ETable:1}`, `main.tex:344-365`) | `table1Problem`, `table1Problem_isZoneDisjoint`, `table1Problem_univ_feasible`, `table1Problem_optInfluence`, `table1Problem_infeasible_bs4`, `table1Problem_soundBB_exact` | 4 slots (`bs₁..bs₄`), influences `(2, 3, 7, 5)`, costs `(100, 200, 400, 300)`, zones `(z₁, z₁, z₂, z₃)`, `B = 1000`, demands `(5, 7, 0)` | Zone-disjoint, feasible, `optInfluence = 17`, `{bs₄}` alone infeasible, sound B&B at `θ = 1` finds optimal feasible set with influence `17` | `table1Problem`, `branchAndBound_submodular_approx` | Exact numeric parameters from Table 1 verified unconditionally | `FAITHFUL` |

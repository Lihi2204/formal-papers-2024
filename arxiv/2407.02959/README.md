# Orienteering Interdiction Game (`arXiv:2407.02959v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Eduardo Álvarez-Miranda, Markus Sinnl, and Kübra Tanınmış, *"Competing for the most profitable tour: The orienteering interdiction game"* (`arXiv:2407.02959v1`, submitted 2024-07-03, `IOG.tex`).

## Formalization Notes

Source checked: `IOG.tex` (`arXiv:2407.02959`, submitted 2024-07-03). All discrepancies below were verified by constructing compiling Lean 4 counterexamples on genuine metric instances satisfying every standing assumption of Definition 1 (`OIG`) and proving the amended statements.

### 1. `FollowerPreprocessing` (`Algorithm 2`, Section 2.3, `IOG.tex` lines 469–505)

#### Note

In the literal description and pseudocode of `Algorithm 2` (`FollowerPreprocessing`), for every vertex $i \in V$ with $\bar{z}_i = 1$:

1. Line 492 writes $x_i \le 0$ for the fixed-variable inequality when $\mathcal{W}_i = \emptyset$, whereas edge variables $x_e$ are indexed by edges $e \in E$ and vertex variables $y_i$ are indexed by vertices $i \in V$ (the surrounding prose at line 475 correctly specifies $y_{i'} = 0$).
2. Lines 470–481 and 490–504 omit the **depot exemption** ($i \ne \rho_f$). Because every feasible tour must visit the depot $\rho_f$ ($y_{\rho_f} = 1$ by `(SEC.3)`), if the leader interdicts the depot ($\bar{z}_{\rho_f} = 1$) in a graph where $\mathcal{W}_{\rho_f} = \emptyset$ (for instance under the triangle inequality), adding the preprocessing constraints forces $y_{\rho_f} = 0$, rendering `(SEP)` infeasible even when $\Phi(\bar{\mathbf{z}}) > 0$.
3. Lines 472–475 and 491–493 also omit the **3-cycle exception** ($\sum_{v \in V} y_v \le 3$, i.e., $|V_\gamma| = 3$). Shortcutting a non-depot vertex out of a 3-cycle produces a 2-edge multigraph traversal rather than a simple cycle tour of length at least $3$. Consequently, on a metric instance where $\mathcal{W}_i = \emptyset$ for a non-depot interdicted vertex $i \ne \rho_f$ that lies on every optimal (or every feasible) follower 3-cycle, fixing $y_i = 0$ excludes optimal follower tours and can render `(SEP)` completely infeasible.

#### Lean counterexamples and repaired specification

- **Counterexamples (`Papers/arxiv_2407_02959/ErrataAndWitnesses.lean`)**:
  - `alg2_depot_counterexample` constructs the 4-vertex uniform metric instance `depotPreprocInst` (diagonal $0$, off-diagonal distances $1$, positive prizes $[1, 2, 3, 4]$, $Q_\ell = 1$, $B_f = 3$) and interdicts the depot $\bar{\mathbf{z}} = \mathbf{e}_0$. Here `alg2WSet depotPreprocInst 0 = ∅` and $\Phi(\bar{\mathbf{z}}) = 7$, yet `PreprocOriginalSpec` (which already interprets $x_i \le 0$ as $y_i \le 0$) makes `(SEP)` unsatisfiable across both `SatisfiesSEPBinary` and `FeasibleTour`.
  - `alg2_nondepot_threeCycle_counterexample` constructs the 4-vertex metric instance `threeCycleInst` (distances $1$ inside $\{0, 1, 2\}$ and $5$ on edges incident to $3$, satisfying zero diagonal, strict off-diagonal positivity, and the triangle inequality everywhere; $Q_\ell = 1$, $B_f = 3$) and interdicts non-depot vertex $i = 1 \ne \rho_f = 0$. Here `alg2WSet threeCycleInst 1 = ∅` and `cyc4012` is feasible with $\Phi(\bar{\mathbf{z}}) = 4$, yet every feasible tour must visit $\{0, 1, 2\}$, so `PreprocOriginalSpec` again renders `(SEP)` infeasible.
- **Amended specification and soundness (`Papers/arxiv_2407_02959/Algorithms.lean`)**:
  - `PreprocRepairedSpec` restricts preprocessing to non-depot interdicted vertices $i \ne \rho_f$ and adds the 3-cycle branch $\sum_{v \in V} y_v \le 3$.
  - `preprocRepairedSpec_iff_exists_binarySelectors` proves the MILP binary-selector linearization equivalence using selectors $(b_0, b_{\mathrm{tri}}, \{b_W\})$ summing to $1$.
  - `exists_isOptimalSEP_preprocRepaired` proves that whenever a feasible follower tour exists, a minimum-length optimal `(SEP)` tour satisfies `PreprocRepairedSpec` (and `exists_isOptimalSEP_zero_of_no_threeCycle` recovers $y_i = 0$ when $i \ne \rho_f$, $\mathcal{W}_i = \emptyset$, and $i$ lies on no feasible 3-cycle).

---

### 2. `FindHeuristicFolSoln` (`Algorithm 1`, Section 2.3, `IOG.tex` lines 439–466)

#### Note

In the literal pseudocode of `Algorithm 1` (`FindHeuristicFolSoln`):

1. Line 454 initializes $\pi' = \sum_{i \in V_{c'}} p_i$ using the unmasked vertex prizes $p_i$ rather than the interdicted follower profit $\sum_{i \in V_{c'}} p_i (1 - \bar{z}_i)$, and line 461 tests $\pi' > \bar{t}$ against the threshold $\bar{t}$.
2. Meanwhile, line 449 removes vertex $i \in V_{c'}$ only when $\bar{z}_i = 1$ and removing $i$ does not increase tour length. Because an interdicted depot cannot be removed, a 3-cycle cannot be shortened, non-metric chords can increase length, and fractional leader coordinates $\bar{z}_i \in (0, 1)$ (explicitly targeted at line 435) never trigger $\bar{z}_i = 1$, a repaired tour $c'$ can retain interdicted prize weight so that $\sum_{i \in V_{c'}} p_i > \bar{t}$ while $\sum_{i \in V_{c'}} p_i (1 - \bar{z}_i) \le \bar{t}$. Returning $c'$ when $\pi' > \bar{t}$ therefore does not guarantee a violated interdiction cut `(ICUT)` (and the improvement-loop condition $\pi'' < \pi' \le \bar{t}$ similarly uses unmasked prizes).

#### Lean counterexamples and repaired specification

- **Counterexamples (`Papers/arxiv_2407_02959/ErrataAndWitnesses.lean`)**:
  - `alg1_integer_threeCycle_counterexample` uses the metric instance `threeCycleInst`, integer $\bar{\mathbf{z}} = \mathbf{e}_1$, and $\bar{t} = 4 = \Phi(\bar{\mathbf{z}})$ (so `(4, zBar)` satisfies every `(ICUT)` constraint and `IsFeasibleOIGS 4 zBar` holds). On `pool = [cyc4012]`, `findHeuristicFolSolnRaw` returns `some cyc4012` because `rawTourPrize = 6 > 4`, whereas repaired `findHeuristicFolSoln` returns `none`.
  - `alg1_fractional_fourCycle_counterexample` uses the uniform metric instance `alg1MetricInst` ($B_f = 4$), fractional LP vector $\bar{\mathbf{z}} = (0, 0, \tfrac{1}{2}, \tfrac{1}{2})$ ($\sum_v \bar{z}_v = 1 \le Q_\ell$), and $\bar{t} = \tfrac{13}{2}$ (so `SatisfiesICUT (13 / 2) zFrac` holds). On `pool = [cyc40123]`, `findHeuristicFolSolnRaw` returns `some cyc40123` because `rawTourPrize = 10 > 13 / 2`, whereas repaired `findHeuristicFolSoln` returns `none`.
- **Amended specification and soundness (`Papers/arxiv_2407_02959/Algorithms.lean`)**:
  - `findHeuristicFolSoln` evaluates objective thresholds and improvement bounds using `inst.tourProfit zBar` ($\sum_{i \in V_{c'}} p_i (1 - \bar{z}_i)$) and exempts the depot and 3-cycles in `heuristicRepairStep`.
  - `findHeuristicFolSoln_feasibleTour` and `findHeuristicFolSoln_violates_icut` prove that every tour returned by `findHeuristicFolSoln` from a feasible pool is a feasible tour witnessing a genuine `(ICUT)` violation ($\bar{t} < \mathrm{tourProfit}(\bar{\mathbf{z}}, \gamma)$ and $\neg\,\mathrm{SatisfiesICUT}(\bar{t}, \bar{\mathbf{z}})$).

---

### 3. `GeneticAlgorithm` (`Algorithm 3`, Section 3, `IOG.tex` lines 511–561)

#### Note

`IOG.tex` describes `GeneticAlgorithm` using randomized sampling (skipping probability $p_s$, $K$-way tournament selection, crossover cut, $0/1/2$-bit mutation flips), lazy marginal-gain greedy initialization via `EstimateObjective`, dynamic updates to the follower solution pool $\mathcal{C}$ with periodic re-evaluation of the $k$ fittest individuals every $10$ iterations, bit-clearing repair ordered by smallest prize, final re-evaluation of all individuals, and an exact `(SEP)` post-processing solve to obtain $\Phi(z^\ast)$. In [`GeneticAlgorithm.lean`](Papers/arxiv_2407_02959/GeneticAlgorithm.lean):

- Randomized choices are parameterized explicitly via deterministic trace inputs (`GreedySpec.skips` for skipping probability $p_s$ in `greedyLeader`, and `GAStepSpec` for tournament index lists, crossover permutation/cutpoint, and `flipSet` with `flipSet.card ≤ 2` in `mutateFlip`).
- `greedyLeader` computes initial `EstimateObjective` marginal gains, sorts candidates in decreasing order, and runs the lazy recomputation/skipping loop `greedyLoop` until `leaderBudget` is reached or the queue empties.
- `repairLeader` clears `1`-bits along `prizeDropOrder` (nondecreasing `inst.prize`), proved in `repairLeader_drops_smallest_prize`.
- `estimateObjectiveUpdatePool` dynamically inserts repaired/improved tours into `pool` up to `poolMax`, `gaStep` re-evaluates the `kReeval` fittest individuals when `iter % 10 == 0` via `reevalTopK`, and `geneticAlgorithm` re-evaluates all individuals via `reevalAll` on the final pool before selecting `zBest`.
- `geneticAlgorithm_bilevel_feasible_and_upper_bound` proves `LeaderFeasible`, `optValOIGB ≤ valueFn zBest`, and `estVal ≤ valueFn zBest`, while `geneticAlgorithm_postprocess_optimalSEP` proves exact `(SEP)` post-processing returning $\Phi(z^\ast)$.

---

### 4. Empty-Tour Boundary Convention (`OIGInstance.valueFn`, `Tours.lean` & `Model.lean`)

In `Tours.lean`, `OIGInstance.valueFn z` is defined via `Real.sSup` over feasible tours, so when `inst.feasibleTourFinset = ∅` (no tour visits `depot` within `distBudget`), `inst.valueFn z = 0` (`Real.sSup ∅ = 0`) and `inst.optValOIGB = 0`. Proposition 1 (`oigs_models_oig`), `exists_isOptimalSEP_preprocRepaired`, `bcExactness_of_integer_separated`, `estimateObjective_le_valueFn`, `geneticAlgorithm_bilevel_feasible_and_upper_bound`, and `geneticAlgorithm_postprocess_optimalSEP` all explicitly require `inst.feasibleTourFinset.Nonempty`, while `isFeasibleOIGS_forall_of_feasibleTourFinset_eq_empty` and `not_exists_isOptimalOIGS_of_feasibleTourFinset_eq_empty` explicitly characterize the empty-tour `(OIGS)` degeneracy (`(OIGS)` is unbounded below). Under this `0`-valued empty-`sSup` convention and `optValOIGB_nonneg`, `optValOIGB_mono_distBudget` holds even when `inst₁.feasibleTourFinset = ∅`.

## Source & Attribution

- **Title**: *Competing for the most profitable tour: The orienteering interdiction game*
- **Author(s)**: Eduardo Álvarez-Miranda, Markus Sinnl, Kübra Tanınmış
- **Copyright**: Copyright © 2024 Eduardo Álvarez-Miranda, Markus Sinnl, Kübra Tanınmış (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.02959 (`arXiv:2407.02959`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders or external axioms across the modules in [`Papers/arxiv_2407_02959/`](Papers/arxiv_2407_02959/).

- **Deductive coverage**: The formalization covers all mathematical definitions, formulations, valid inequalities, separation characterizations, exactness results, algorithmic invariants, and benchmark prize models in Sections 1, 2.1–2.3, 3, and 4.1 of `IOG.tex`.
- **Empirical and data boundary**: Sections 4.2–4.3 report empirical C++ / IBM ILOG CPLEX runtime benchmarks, root optimality gaps, and heuristic comparisons over 38 external TSPLIB instances (`Table 1`–`Table 3`, plus four `.png` plots referenced in `IOG.tex` that are absent from the source bundle). Those experimental runtime tables and external TSPLIB coordinate/matrix datasets lie outside the scope of formal deductive proof.
- **Algorithmic formalization notes and repairs**: Two statements in Section 2.3 (`FollowerPreprocessing` in Algorithm 2 and `FindHeuristicFolSoln` in Algorithm 1) admit counterexamples under their literal pseudocode specifications. Both discrepancies are documented with compiling metric `Fin 4` counterexamples in `## Formalization Notes` and [`ErrataAndWitnesses.lean`](Papers/arxiv_2407_02959/ErrataAndWitnesses.lean), alongside verified repaired specifications and soundness proofs in [`Algorithms.lean`](Papers/arxiv_2407_02959/Algorithms.lean). The Section 3 `GeneticAlgorithm` deterministic trace parameterization (`GreedySpec`, `GAStepSpec`) and the empty-tour `Real.sSup ∅ = 0` convention are also documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section | Mathematical content | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| §1 (Def. 1), §2.1 | Unoriented simple cycles, `(SEC.1)`–`(SEC.3)` equivalence, `OIGInstance`, `(IBUDGET)`, `(DBUDGET)`, $\Phi(\mathbf{z})$ | [`Tours.lean`](Papers/arxiv_2407_02959/Tours.lean) | `tourVertSet`, `tourEdgeInd`, `tourVertInd`, `SatisfiesSEC`, `existsUnique_simpleCycle_of_satisfiesSEC`, `OIGInstance`, `OIGInstance.FeasibleTour`, `OIGInstance.LeaderFeasible`, `OIGInstance.valueFn` |
| §1 ($Q_\ell = 0$), §2 (BOP & §2.1 Prop. 1) | Bilevel `(OIGB)`, single-level `(OIGS)`, `(ICUT)`, Proposition 1 (`OIGS` models `OIG`), budget monotonicity, convexity of $\Phi$, `(SEP)` | [`Model.lean`](Papers/arxiv_2407_02959/Model.lean) | `OIGInstance.IsOptimalOIGB`, `OIGInstance.IsFeasibleOIGS`, `OIGInstance.IsOptimalOIGS`, `OIGInstance.oigs_models_oig`, `OIGInstance.convexOn_valueFn`, `OIGInstance.IsOptimalSEP`, `exists_oig_model_witnesses` |
| §2.2–§2.3 | `(Logical)` inequalities & $O(\lvert E\rvert)$ enumeration, `(CC)` cycle cover inequalities, max-flow `(SEC.2)` separation & integer exactness, Kruskal `(CC)` heuristic, B&C relaxation, lower cutoff, cut/solution pools, finite exactness | [`BranchAndCut.lean`](Papers/arxiv_2407_02959/BranchAndCut.lean) | `LogicalValid`, `logicalViolations`, `CycleCoverValid`, `cycleCoverValid_tourInd_of_feasibleTour`, `supportGraph`, `not_satisfiesSEC2_iff_exists_flow_lt`, `satisfiesSEPBinary_iff_sec1_sec3_no_sec2_violation`, `maxWeightSpanningTree`, `fundamentalCycle`, `ccSeparationCheck_sound`, `BCRelaxFeasible`, `lowerCutoff_le_valueFn`, `solutionPool_icut_valid_forall_z`, `cutPool_valid_forall_z`, `bcExactness_of_integer_separated`, `bcSeparation_sequence_bounds` |
| §2.3 (Algs. 1–2), §4.1 | Simple-cycle `shortcutVertex`, `insertVertex`, `twoOptSwap`, `FindHeuristicFolSoln` (repaired & raw), `FollowerPreprocessing` (original & repaired), unit & FST random prizes, TSPLIB constructor | [`Algorithms.lean`](Papers/arxiv_2407_02959/Algorithms.lean) | `shortcutVertex`, `insertVertex`, `twoOptSwap`, `findHeuristicFolSoln`, `findHeuristicFolSoln_violates_icut`, `PreprocOriginalSpec`, `PreprocRepairedSpec`, `preprocRepairedSpec_iff_exists_binarySelectors`, `exists_isOptimalSEP_preprocRepaired`, `unitPrize`, `fstRandomPrize`, `tsplibOIGInstance` |
| §3 (Alg. 3) | `EstimateObjective`, dynamic pool insertion, lazy marginal-gain `Greedy`, `K-Tournament`, `Crossover`, `Mutation` ($\le 2$ bits), smallest-prize `Repair`, periodic `10`-iteration re-evaluation, `GeneticAlgorithm`, `(SEP)` post-processing | [`GeneticAlgorithm.lean`](Papers/arxiv_2407_02959/GeneticAlgorithm.lean) | `estimateObjective_le_valueFn`, `estimateObjectiveUpdatePool`, `repairLeader_leaderFeasible`, `repairLeader_drops_smallest_prize`, `greedyLeader_leaderFeasible`, `reevalTopK`, `geneticAlgorithm_bilevel_feasible_and_upper_bound`, `geneticAlgorithm_postprocess_optimalSEP` |
| §2.2–§2.3, §3, §4.1 | Metric `Fin 4` counterexamples for Algorithms 1 and 2, fractional `(CC)` witness beyond `(SEC)` + `(Logical)`, depot-membership `Fin 6` sharpness, end-to-end local search, GA, and TSPLIB/FST witnesses | [`ErrataAndWitnesses.lean`](Papers/arxiv_2407_02959/ErrataAndWitnesses.lean) | `alg2_depot_counterexample`, `alg2_nondepot_threeCycle_counterexample`, `alg1_integer_threeCycle_counterexample`, `alg1_fractional_fourCycle_counterexample`, `exists_sec_logical_not_cc_witness`, `cc_requires_depot_mem_witness`, `exists_localSearch_and_ga_witness`, `exists_tsplib_fst_witness` |

## Highlights of Formalized Results

1. **Exactness of Subtour Elimination Constraints (`Tours.lean`)**: `existsUnique_simpleCycle_of_satisfiesSEC` and `satisfiesSEC_iff_existsUnique_simpleCycle` establish a bijective correspondence between binary `(x, y)` solutions of `(SEC.1)`–`(SEC.3)` with zero diagonal on `x` and unoriented simple cycles of `⊤` visiting `depot`.
2. **Exactness of the Single-Level Reformulation (`Model.lean`)**: `OIGInstance.oigs_models_oig` proves Proposition 1 under nonemptiness of `feasibleTourFinset`: `optValOIGS = optValOIGB`, optimal solutions correspond with `t = valueFn z`, and `valueFn z` is the least feasible `(OIGS)` epigraph level for every leader-feasible `z`. The empty-tour boundary (`isFeasibleOIGS_forall_of_feasibleTourFinset_eq_empty`) is also characterized explicitly.
3. **Branch-and-Cut Separation and Termination (`BranchAndCut.lean`)**:
   - `satisfiesSEPBinary_iff_sec1_sec3_no_sec2_violation` proves exact separation of integer follower candidates via `TauCeti` max-flow/min-cut on `supportGraph x`.
   - `cycleCoverValid_tourInd_of_feasibleTour` and `ccSeparationCheck_sound` verify validity of `(CC)` inequalities from over-budget cycles passing through `depot`, including fundamental cycles of Kruskal maximum-weight spanning trees (`fundamentalCycle_weight_le_of_mem`).
   - `bcExactness_of_integer_separated` and `bcSeparation_sequence_bounds` prove exact convergence and explicit finiteness bounds along separated leader/tour sequences.
4. **Algorithmic Correctness and Preprocessing Repair (`Algorithms.lean`, `GeneticAlgorithm.lean`, `ErrataAndWitnesses.lean`)**:
   - `exists_isOptimalSEP_preprocRepaired` proves that whenever a feasible follower tour exists, a minimum-length optimal `(SEP)` tour satisfies the repaired preprocessing disjunction `PreprocRepairedSpec` (and `preprocRepairedSpec_iff_exists_binarySelectors` translates it to the binary-selector MILP formulation).
   - `geneticAlgorithm_bilevel_feasible_and_upper_bound` proves that `GeneticAlgorithm` (with lazy marginal-gain `Greedy`, `0/1/2`-bit mutation, smallest-prize `Repair`, dynamic pool updates, and periodic $10$-iteration re-evaluation) always outputs a leader-feasible strategy yielding a valid upper bound on `optValOIGB` while `estimateObjective` lower-bounds `valueFn`.

# Formalization of `arXiv:2407.10144v1`

Formalization in Lean 4 of Fernando Genis Mendoza, Pablo R. Baldivieso-Monasterios, Dario Bauso,
and George Konstantopoulos, *"A Coalitional Game for Demand-Side Management in a Low-Voltage
Resistive Micro-Grid with Multiple Electricity Retailers"* (`arXiv:2407.10144v1`, submitted
2024-07-14), including a formal refutation of `Theorem 5` under standard Lean axioms (see
`## Refuted Key Results` and `## Formalization Notes`).

## Source & Attribution

- **Title**: *A Coalitional Game for Demand-Side Management in a Low-Voltage Resistive Micro-Grid with Multiple Electricity Retailers*
- **Author(s)**: Fernando Genis Mendoza, Pablo R. Baldivieso-Monasterios, Dario Bauso, George Konstantopoulos
- **Copyright**: Copyright © 2024 Fernando Genis Mendoza, Pablo R. Baldivieso-Monasterios, Dario Bauso, George Konstantopoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10144 (`arXiv:2407.10144v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

All formalized definitions, constructions, counterexamples, repairs, and theorems compile with zero
`sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all mathematical definitions, examples, algorithms, lemmas, propositions,
and theorems in Sections I–V of `root.tex` (`arXiv:2407.10144v1`):

- **Analytical and cooperative game results (Sections I–III)**: player partitions, retailer
  coalitions, Stackelberg best-response and equilibrium model, conductance-derived edge weights,
  `Example 1` (`c(S_{r₁}) = 150` and enumeration of all `8` spanning trees), `Algorithm 1`
  consumer rejection loop, permutational convexity (`Theorem 1`), core nonemptiness (`Theorem 2`),
  coalition savings (`Assumption 4`), Shapley subsidies, subadditivity (`Theorem 3`), concavity
  (`Theorem 4`), formal refutation of balancedness (`Theorem 5`), and `D_{hp}`-stability
  (`Definition 2`, `Theorem 6`).
- **Risk sharing and dispersion reduction (Section IV)**: stochastic coalition demand, instantaneous
  and time-averaged CDFs, `Proposition 1` (pointwise, almost-sure, and expectation forms), CVaR
  deviation, and nonnegativity of `Δ_{S_r}`.
- **Physical micro-grid dynamics (Section V)**: conductance matrix `G`, bounded-integrator droop and
  demand-response ODEs, `Lemma 2` voltage invariance, coupled Fréchet Jacobian, and sharp local
  exponential stability repair for `Proposition 2`.
- **Simulation figures (Section VI)**: `p4sec:simulations` reports numerical plots
  (`PricePower.eps`, `IndConsumptions.eps`, `BuyerProfits.eps`, `SellerProfits.eps`,
  `CoalitionEvo.eps`, `physpowers.eps`, `voltages.eps`) and illustration diagrams (`p4fig:resdorf`,
  `p4fig:CostNetworks`) containing no theorem statements, while the analytical `Example 1` network
  (`p4fig:examplegraph`) is fully verified.

## Refuted Key Results

- **Theorem 5** (`root.tex:435-440`, `arXiv:2407.10144v1`): Claims that the multiple-retailer
  cooperative game `(N, v)` is balanced, citing Theorem 1 of Rosen (1965). Formally refuted under
  standard Lean axioms by `Papers.arxiv_2407_10144.theorem5_not_isBalanced_of_pos_savings`
  (general refutation whenever `2 ≤ |R|` and at least one coalition has positive savings, proving
  both `¬ IsBalanced` and `core = ∅`),
  `Papers.arxiv_2407_10144.theorem5_isBalanced_iff_forall_zero` (characterizing balancedness for
  `2 ≤ |R|` as `∀ X, ν X = 0`), and
  `Papers.arxiv_2407_10144.theorem5_counterexample_witness` (concrete 5-player joint witness). See
  `## Formalization Notes` below. Every downstream result (`Theorem 6` and `D_{hp}`-stability)
  explicitly bypasses `ν(N) = 0` at `root.tex:458` and is formalized unconditionally; zero
  downstream results depend on `Theorem 5`.

## Formalization Notes

1. **Theorem 5 (`root.tex:435-440`, `arXiv:2407.10144v1`) — Formal refutation**:
   Rosen's theorem (1965) establishes Nash equilibrium existence for continuous-strategy concave
   games rather than Bondareva–Shapley balancedness for transferable-utility cooperative games. By
   Eq. (3) and Assumption 2, any coalition containing two or more retailers receives worth `0`.
   Whenever `2 ≤ |R|`, the grand coalition satisfies `ν(N) = 0`, whereas the partition
   `{S_r}_{r ∈ R}` yields balanced weights summing to `∑_{r ∈ R} ν(S_r) > 0` whenever any
   single-retailer coalition has strictly positive savings, so the game is unbalanced with empty
   core. Formalized in `Papers.arxiv_2407_10144.theorem5_not_isBalanced_of_pos_savings`,
   `Papers.arxiv_2407_10144.theorem5_isBalanced_iff_forall_zero`, and
   `Papers.arxiv_2407_10144.theorem5_counterexample_witness`.
2. **Assumption 2 (`p4ass:coalcond`, `root.tex:169-175`, `arXiv:2407.10144v1`) — Index
   repair**: Since `r ∈ S_r` by Definition 1 (`p4def:coal`, `root.tex:158`), literal Part 1
   (`S_r ∩ (R \ {s}) = ∅` for `s ∈ R \ {r}`) fails for `2 ≤ |R|`, and literal Part 2
   (`S_r ∩ S_s = ∅` without `r ≠ s`) fails at `s = r` whenever `R` is nonempty. Disproved by
   `Papers.arxiv_2407_10144.literalAssumption2Part1_absurd` and
   `Papers.arxiv_2407_10144.literalAssumption2Part2_absurd`, and repaired by
   `Papers.arxiv_2407_10144.IsViableCoalitions` (`∀ r ∈ R, S r ∩ R = {r}` and
   `∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (S r) (S s)`), proved consistent in
   `Papers.arxiv_2407_10144.exists_viableCoalition_partition`.
3. **Example 1 (`p4fig:examplegraph`, `root.tex:267-270`, `arXiv:2407.10144v1`) — Spanning
   tree count**: On the 4-vertex, 5-edge graph on `{r₁, b₁, b₂, b₃}`, removing two triangles from
   `C(5, 3) = 10` edge triples leaves `8` spanning trees rather than the prose count `"seven"`.
   Formalized in `Papers.arxiv_2407_10144.example1_spanningTrees_card_eq_eight` and
   `Papers.arxiv_2407_10144.example1_isSpanningTree_iff`; the MST cost `c(S_{r₁}) = 150` is
   verified in `Papers.arxiv_2407_10144.example1_mcstCost_eq_150`.
4. **Lemma 1 (`lem:cost_util`, `root.tex:322-325`, `arXiv:2407.10144v1`) — Domain
   restriction**: For `α_r > 0` and `λ ≠ 0`, `P ↦ α_r (λ P)^2 + ν(S_r)` is not monotone on
   `(-∞, 0]` (proved without any totalization in
   `Papers.arxiv_2407_10144.not_monotone_retailerQuadCost` and
   `Papers.arxiv_2407_10144.not_isAdmissibleCost_retailerQuadCost`), and the power utility
   `ζ ↦ α_b ζ^{1/6} + κ_r δ_b^r - ω(r, b)` is real-valued on the physical nonnegative power domain
   `[0, ∞)`. Restricted to `[0, ∞)`, both functions are sharply proved admissible under
   `IsAdmissibleCostOn` and `IsAdmissibleUtilityOn` in
   `Papers.arxiv_2407_10144.retailerQuadCost_admissibleOn_Ici` and
   `Papers.arxiv_2407_10144.consumerPowerUtil_admissibleOn_Ici`.
5. **Assumption 5 & Proposition 2 (`p4ass:eqprelax`, `p4eq:conddiscq`, `root.tex:708-755`,
   `arXiv:2407.10144v1`) — Stability repair**: Boundary equilibria `|Vbar_i - V^*| = ΔV`
   make `1 - (Vbar_i - V^*)^2 / ΔV^2` vanish while allowing positive Jacobian diagonal entries;
   when `V^* < ΔV`, undervoltage interior equilibria `Vbar_i < 0` reverse `-2 k_i G_{ii} Vbar_i`
   and allow positive saddle eigenvalues; and negativity of `-τ^{-1}` requires `0 < τ_b b`.
   Disproved by `Papers.arxiv_2407_10144.boundaryEquilibrium_counterexample`,
   `Papers.arxiv_2407_10144.boundaryEquilibrium_coupled_counterexample`,
   `Papers.arxiv_2407_10144.undervoltageInterior_counterexample`, and
   `Papers.arxiv_2407_10144.undervoltageInterior_coupled_counterexample`, and sharply repaired
   under `|Vbar_i - V^*| < ΔV`, `ΔV ≤ V^*`, and `0 < τ_b b` in
   `Papers.arxiv_2407_10144.voltageJacobian_isHurwitzStable`,
   `Papers.arxiv_2407_10144.coupledMicrogridJacobian_isHurwitzStable`,
   `Papers.arxiv_2407_10144.coupledMicrogrid_localExpStability`,
   `Papers.arxiv_2407_10144.coupledMicrogrid_asymptoticStability`, and joint witness
   `Papers.arxiv_2407_10144.exists_repairedProp2_joint_witness`.

## Module Map

### Paper Modules
- `Papers/arxiv_2407_10144.lean` — Top-level entry module re-exporting all eight paper submodules.
- `Papers/arxiv_2407_10144/Defs.lean` — Coalitional setting (`Definition 1`, `Assumption 1`,
  `Assumption 2` predicates), profits/costs/utilities (`Assumption 3`, Eq. (4a)–(4b)), and
  Stackelberg equilibrium and choice predicates (Eq. (1a)–(2)).
- `Papers/arxiv_2407_10144/CoalitionAndStackelberg.lean` — Coalitional identities, `Assumption 2`
  counterexamples and repair, `Lemma 1` cost counterexample and `[0, ∞)` admissibility repair,
  `Algorithm 1` rejection loop, and Stackelberg equilibrium characterization and witnesses.
- `Papers/arxiv_2407_10144/CostNetworkAndExample.lean` — Conductance-derived edge weights, shortest
  positive walk order (`firstPathOrder_eq_dist`), `retailerDerivedGraph`, and `Example 1`
  (`mcstCost = 150` and enumeration of all `8` spanning trees).
- `Papers/arxiv_2407_10144/PermConvexCore.lean` — Micro-grid cooperative game `ν` (Eq. (3)),
  induced cost networks, permutational convexity (`Theorem 1`), cost-core and savings-game core
  nonemptiness (`Theorem 2`), coalition savings (`Assumption 4`), Shapley subsidies, derived-network
  bridges, and `Example 1` joint verification (`ν = 120`).
- `Papers/arxiv_2407_10144/CoalitionStability.lean` — Coalition subadditivity (`Theorem 3`),
  coalition concavity (`Theorem 4`), formal refutation and exact characterization of balancedness
  (`Theorem 5`), `D_{hp}`-stability (`Definition 2`), and `D_{hp}`-stability of `{S_r}_{r ∈ R}`
  (`Theorem 6`).
- `Papers/arxiv_2407_10144/RiskSharing.lean` — Stochastic demand, joint, instantaneous, and
  time-averaged CDFs, lifted Shapley subsidies, pointwise/almost-sure/expectation `Proposition 1`,
  CVaR deviation (with conditional-expectation identification), nonnegativity of dispersion
  reduction (`Δ_{S_r} ≥ 0`), and a strict `Fin 2` witness.
- `Papers/arxiv_2407_10144/PhysicalDynamics.lean` — Conductance matrix `G`, bounded-integrator
  droop and demand-response ODEs (Eq. (15)–(16)), voltage constraint invariance (`Lemma 2`), and
  coupled Jacobian (`p4eq:jacobianBIC`) with Fréchet derivative.
- `Papers/arxiv_2407_10144/PhysicalStability.lean` — Boundary and undervoltage counterexamples
  for `Assumption 5` / `Proposition 2`, sharp Hurwitz and local exponential stability repair, and
  a `Fin 2` joint witness.

### Supporting Library Modules (`PaperLib`)
- `PaperLib/Optimization/GameTheory/SpanningTreeGame.lean` — Rooted minimum cost spanning tree
  games (`mcstCost`), permutational convexity, and core nonemptiness.
- `PaperLib/Optimization/GameTheory/PermutationallyConvex.lean` — Granot–Huberman
  permutationally convex cost/worth games, `costCore`, marginal cost vectors, and cost-savings
  game balancedness.
- `PaperLib/Optimization/GameTheory/ShapleyValue.lean` — Shapley value, efficiency,
  null-player, and marginal-average identities.
- `PaperLib/Probability/Decision/RiskMeasure.lean` — Coherent risk measures, VaR, CVaR /
  expected shortfall, and Rockafellar–Uryasev variational identities.
- `PaperLib/Combinatorics/SimpleGraph/WeightedLaplacian.lean` — Weighted graph Laplacian
  (`edgeWeightLapMatrix`) and symmetry properties.
- `PaperLib/Analysis/ODE/LocalStability.lean` — Gershgorin stability and Lyapunov exponential
  decay from Hurwitz Jacobian matrices.
- `PaperLib/Analysis/Matrix/BlockTriangularHurwitz.lean` — Block-triangular Hurwitz stability
  decomposition.
- `PaperLib/Analysis/ODE/RouthHurwitz.lean` — Hurwitz stability criteria for diagonal and low-
  dimensional matrices.

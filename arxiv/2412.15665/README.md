# Quantum Subroutines in Branch-Price-and-Cut for Vehicle Routing

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, optimization models, and theorems
from Friedrich Wagner and Frauke Liers, *Quantum Subroutines in Branch-Price-and-Cut for Vehicle
Routing* (`arXiv:2412.15665`, DOI `10.1109/TQE.2026.3688001`).

All definitions and theorems in Sections 2–4, together with the mathematical definition of the LP
integrality gap in Section 5 (`main.tex:965`), are formalized under standard Lean axioms with zero
`sorry`s. The empirical hardware and runtime benchmarks in Section 5 (D-Wave quantum annealing,
simulated annealing, and Gurobi numerical tables and plots) are computational experiments outside
the scope of formal proof. Two mathematical nuances in Section 4—the penalty-factor threshold in
Lemma 4.1 (`eq:PenaltyRatio`) and the implicit `m = Ω(n)` regime in the QUBO density bound
(`eq:dens_improved`)—are documented with compiling counterexamples and sharp repaired theorems in
[Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Quantum Subroutines in Branch-Price-and-Cut for Vehicle Routing*
- **Author(s)**: Friedrich Wagner, Frauke Liers
- **Copyright**: Copyright © 2024 Friedrich Wagner, Frauke Liers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.15665 (`arXiv:2412.15665`); DOI: https://doi.org/10.1109/TQE.2026.3688001
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2412_15665` and are re-exported by
[`Papers/arxiv_2412_15665.lean`](Papers/arxiv_2412_15665/):

- [`Qubo.lean`](Papers/arxiv_2412_15665/Qubo.lean): QUBO objective (`eq:qubo`), upper-triangular reduction
  (`quboEval_upperTriangularize`), quadratic density `ρ(Q) ∈ [0, 1]` (`eq:def_density`), and
  generic penalized QUBO exactness (`exists_penalty_exact`, `eq:qubo_costfunction`).
- [`Cvrp.lean`](Papers/arxiv_2412_15665/Cvrp.lean): Capacitated Vehicle Routing Problem (`CvrpInstance`, `def:cvrp`),
  route length and demand, elementary-route shortcutting via the triangle inequality
  (`CvrpInstance.exists_elementary_solution_le`), finite elementary route enumeration, and reduced
  costs.
- [`BranchPriceCut.lean`](Papers/arxiv_2412_15665/BranchPriceCut.lean): generic MIP/LP lower bound, column-generation
  basic-solution sparsity (`exists_sparse_nonneg_optimal`), set-cover IP (`eq:mip`), master and
  dual master LP weak/strong duality (`mp_dmp_weak_duality`, `mp_dmp_strong_duality`, `eq:mp_cvrp`,
  `eq:cvrp_dmp`), basic optimal support bound `|R⁺| ≤ n` (`exists_basic_optimal_mp`), pricing
  optimality (`rdmp_pricing_optimality`, `eq:pricing`), fractional and rounded capacity cut
  validity (`fcc_valid`, `rcc_valid`, `rcc_valid_for_solution`, `eq:fcc`, `eq:rcc`), RCC-augmented
  modified pricing (`rcc_augmented_weak_duality`, `rcc_augmented_pricing_optimality`,
  `eq:pricing_mod`), and LP integrality gap `g_LP ∈ [0, 1]` (`integralityGap_mem_Icc`).
- [`PricingModel.lean`](Papers/arxiv_2412_15665/PricingModel.lean): TSP QUBO cost function and penalty sufficiency
  (`tspCost`, `tsp_penalty_sufficient`, `eq:TSP`), integer-demand CVRP GCD scaling
  (`IntCvrpInstance.scaled_feasible_iff`), bounded binary capacity encoding (`capEncode_le`,
  `exists_capEncode_eq`, `capNumBits_le_clog`), modified distances `modDist`, and the CPCTSP
  pricing QUBO model (`cpctspC1`, `cpctspC2`, `cpctspCost`, `cpctspC1_eq_padded_sum`,
  `cpctspC2_eq_zero_iff`, `eq:qubo_costfunction_cpctsp`).
- [`PricingQubo.lean`](Papers/arxiv_2412_15665/PricingQubo.lean): CPCTSP route encoding and triangle-inequality decoding
  (`cpctsp_encode_route`, `cpctsp_decode_route`), counterexample to the literal Lemma 4.1 bound
  (`lemma_4_1_counterexample`), sharp repaired penalty theorem (`cpctsp_penalty_sufficient`,
  `cpctsp_penalty_sufficient_of_le_n`), exact pricing QUBO correspondence (`cpctsp_qubo_exact`),
  and concrete non-vacuity witness (`cpctsp_repaired_witness`).
- [`PricingSparsity.lean`](Papers/arxiv_2412_15665/PricingSparsity.lean): explicit upper-triangular CPCTSP QUBO matrix
  (`cpctspQuboMatrix`, `quboEval_cpctspQuboMatrix`), variable count (`cpctsp_numVars_le`,
  `eq:nvar_improved`), quadratic monomial count (`cpctsp_numQuad_le`, `cpctsp_numQuad_le_cubic`,
  `eq:nquad_improved`), `O(m⁻¹)` and `O(n⁻¹)` density bounds (`cpctsp_density_le`,
  `cpctsp_density_le_inv_n`, `eq:dens_improved`), and `m = 1` density sharpness counterexample
  (`cpctsp_density_counterexample_m_eq_one`).
- [`TspQubo.lean`](Papers/arxiv_2412_15665/TspQubo.lean): explicit `n² × n²` upper-triangular TSP QUBO matrix
  (`tspQuboMatrix`, `quboEval_tspQuboMatrix`), quadratic monomial count (`tsp_numQuad_le`), and
  `O(n⁻¹)` density bound (`tsp_density_le`, `main.tex:683`).
- [`SeparationQubo.lean`](Papers/arxiv_2412_15665/SeparationQubo.lean): FCC/RCC separation QUBO model (`fccSepObjective`,
  `rccCost`, `eq:fcc_sep`, `eq:rcc_qubo`), explicit upper-triangular matrix (`rccQuboMatrix`,
  `quboEval_rccQuboMatrix`), `#Var ≤ 2n` (`rcc_numVars_le`, `eq:nvar_rcc`), `#Quad ≤ n²`
  (`rcc_numQuad_le_sq`, `eq:nquad_rcc`), `ρ ≤ 1` (`rcc_density_le_one`, `eq:dens_rcc`), Lemma 4.2
  (`rcc_infeasible_not_optimal`, `main.tex:770-780`), optimality corollary
  (`rcc_qubo_optimal_encodes_fcc_sep`), and a 3-customer fractional separation witness
  (`rcc_separation_witness`).

## Formalization Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2412_15665` | Notes |
| :--- | :--- | :--- |
| QUBO & density (`eq:qubo`, `eq:def_density`, `eq:qubo_costfunction`, L299–332) | `quboEval`, `quboEval_upperTriangularize`, `quboDensity`, `quboDensity_le_one`, `exists_penalty_exact` | Faithful |
| Definition 2.1 (`def:cvrp`, L427–449) & elementary shortcutting | `CvrpInstance`, `CvrpInstance.IsFeasibleRoute`, `CvrpInstance.IsFeasibleSolution`, `CvrpInstance.exists_elementary_solution_le` | Faithful |
| Set-cover IP, MP, DMP & pricing (`eq:mip`, `eq:mp_cvrp`, `eq:cvrp_dmp`, `eq:pricing`, L456–543) | `isSetCoverIpFeasible_iff_solution`, `mp_cap_one`, `mp_dmp_weak_duality`, `mp_dmp_strong_duality`, `exists_basic_optimal_mp`, `rdmp_pricing_optimality` | Strong duality via `CslibFrontier` LP duality |
| FCC, RCC & modified pricing (`eq:fcc`, `eq:rcc`, `eq:pricing_mod`, L545–585) | `fcc_valid`, `rcc_valid`, `rcc_valid_for_solution`, `rcc_augmented_weak_duality`, `rcc_augmented_pricing_optimality` | Faithful |
| TSP QUBO & `O(n⁻¹)` density (`eq:TSP`, L596–611, L683) | `tspCost`, `tsp_penalty_sufficient`, `tspQuboMatrix`, `quboEval_tspQuboMatrix`, `tsp_numQuad_le`, `tsp_density_le` | Faithful |
| GCD scaling & binary capacity encoding (L615–651) | `IntCvrpInstance`, `IntCvrpInstance.scaled_feasible_iff`, `capEncode_le`, `exists_capEncode_eq`, `capNumBits_le_clog` | Faithful |
| CPCTSP pricing QUBO (`eq:qubo_costfunction_cpctsp`, L642–663) | `cpctspCost`, `cpctspC1_eq_padded_sum`, `cpctspC2_eq_zero_iff`, `cpctsp_encode_route`, `cpctsp_decode_route` | Faithful (see notes on Eq. (17) indices) |
| Variable & quadratic counts (`eq:nvar_improved`, `eq:nquad_improved`, L664–676) | `cpctspQuboMatrix`, `quboEval_cpctspQuboMatrix`, `cpctsp_numVars_le`, `cpctsp_numQuad_le`, `cpctsp_numQuad_le_cubic` | Faithful |
| CPCTSP QUBO density (`eq:dens_improved`, L677–681) | `cpctsp_density_le`, `cpctsp_density_le_inv_n`, `cpctsp_density_counterexample_m_eq_one` | Sharp `O(m⁻¹)`; `O(n⁻¹)` requires `m = Ω(n)` |
| Lemma 4.1 (`eq:PenaltyRatio`, L691–724) | `lemma_4_1_counterexample`, `cpctsp_penalty_sufficient`, `cpctsp_penalty_sufficient_of_le_n`, `cpctsp_qubo_exact` | Repaired with `2 · ∑ π_v` (see Formalization Notes) |
| RCC separation QUBO & sparsity (`eq:fcc_sep`, `eq:rcc_qubo`, `eq:nvar_rcc`, `eq:nquad_rcc`, `eq:dens_rcc`, L735–769) | `fccSepObjective`, `rccCost`, `rccQuboMatrix`, `quboEval_rccQuboMatrix`, `rcc_numVars_le`, `rcc_numQuad_le_sq`, `rcc_density_le_one`, `rcc_basic_optimal_bounds` | Faithful |
| Lemma 4.2 (L770–780) & optimality corollary | `rcc_infeasible_not_optimal`, `rcc_qubo_optimal_encodes_fcc_sep`, `rcc_separation_witness` | Faithful |
| LP integrality gap (L965) | `integralityGap`, `integralityGap_mem_Icc` | Faithful |

## Upstream Declarations Reused

- `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming.exists_isGreatest_isLeast_dotProduct_of_nonneg`
  is reused directly in `BranchPriceCut.lean` to prove strong LP duality between the CVRP Master
  Problem and Dual Master Problem (`mp_dmp_strong_duality`).
- Standard `Mathlib` libraries for linear algebra (`Module.finrank_pi`), finite sets, `Matrix`,
  integer GCD (`Nat.gcd`), and ceiling logarithms (`Nat.clog`).

## Formalization Notes

1. **Penalty threshold in Lemma 4.1 (`eq:PenaltyRatio`, `main.tex:691-724`, `arXiv:2412.15665`)**:
   The stated sufficient penalty condition in `eq:PenaltyRatio` is
   `P > (n + 1) · max_{u,v} t_{uv} + ∑_{v ∈ V} π_v`. The proof sketch at `main.tex:718-722` bounds
   `C₁(x, y, w) - C₁(x', y', w')` by assuming that an infeasible binary assignment `(x', y', w')`
   can subtract each customer price `π_v` at most once. However, because the modified distances
   `t̃_{uv} = t_{uv} - (π_u + π_v)/2` can be negative, an infeasible assignment with `C₂(x', y', w') = 1`
   can visit a customer twice at depot-separated steps (`0 → v → 0 → v → 0`, setting `y'_v = 1` and
   `∑_j x'_{v,j} = 2`), collecting `2 π_v` while incurring only a penalty of `P`.
   - **Compiling counterexample**: `lemma_4_1_counterexample` on `counterexampleCvrp3` (`n = m = 3`,
     unit demands `d_i = 1`, capacity `K = 3`, GCD `g = 1`, unit metric distances `t = 1`,
     prices `π = (100, 0, 0)`, and `P = 105 > 4 + 100 = 104`) exhibits a feasible vector `(x, y, w)`
     with `C(x, y, w) = 2` and an infeasible vector `(x', y', w')` with `C₂ = 1` and
     `C(x', y', w') = -196 + 105 = -91 < 2`.
   - **Sharp repair**: Increasing the dual-price term by a factor of 2 to
     `P > (m + 1) · max_{u,v} t_{uv} + 2 ∑_{v ∈ V} π_v` (and, since `m ≤ n`,
     `P > (n + 1) · max_{u,v} t_{uv} + 2 ∑_{v ∈ V} π_v`) is both sufficient and sharp: for every
     infeasible `(x', y', w')`, the visit count `k_v = ∑_j x'_{v,j}` satisfies
     `k_v ≤ 1 + (y'_v - k_v)²` (with equality at `y'_v = 1, k_v = 2`), and the step multiplicities
     `s_j = 1 + a_j` bound the extra transitions by `∑ a_j² ≤ C₂`. This sharp repaired theorem is
     proved unconditionally in `cpctsp_penalty_sufficient` and `cpctsp_penalty_sufficient_of_le_n`,
     giving full QUBO exactness in `cpctsp_qubo_exact` and a concrete witness in
     `cpctsp_repaired_witness`.

2. **Asymptotic CPCTSP QUBO density (`eq:dens_improved`, `main.tex:677-681`, `arXiv:2412.15665`)**:
   Under `M = O(n)`, the number of variables is `N = (n + 1)m + n + M = Θ(nm)` and the number of
   quadratic monomials is `O(n²m)` (`cpctsp_numQuad_le`), yielding the sharp general density bound
   `ρ(C^CPCTSP) = O(m⁻¹)` (`cpctsp_density_le`). This implies `ρ(C^CPCTSP) ∈ O(n⁻¹)` whenever the
   route-length bound satisfies `m = Ω(n)` (`cpctsp_density_le_inv_n`). When `m` is bounded while
   `n → ∞`, the density remains bounded away from zero: `cpctsp_density_counterexample_m_eq_one`
   proves that for `m = 1` (`d_i = K = 1`, `B = M = 0`, `P > 0`), the exact upper-triangular QUBO
   matrix `cpctspQuboMatrix` has `N = 2n + 1` variables and at least
   `C(n + 1, 2) + C(n, 2) = n²` nonzero off-diagonal entries, giving `ρ(C^CPCTSP) ≥ 2/5` for all
   `n ≥ 2`.

3. **Notational clarifications in Equations (14) and (17) (`main.tex:603, 646-651, 667, 731, 744`)**:
   - In Eq. (14) (`main.tex:603`), `\sum_{i=1}^n 1 - x_{v,i}` and `\sum_{v=1}^n 1 - x_{v,i}` are
     formalized with the grouping `(1 - ∑_i x_{v,i})²` and `(1 - ∑_v x_{v,i})²` described in the
     immediately following text (`main.tex:607-609`).
   - In Eq. (17) (`main.tex:646-651`), the transition sum is indexed over `j = 1, …, m - 1` (with
     depot departure at `j = 1` and depot return at `j = m` written separately, using `x_{v,m}`
     where `main.tex:648` writes `x_{v,n}`), and the capacity constraint uses the GCD-scaled
     demands `d̃_v y_v` (where `main.tex:651` writes `d_v y_v`) and vehicle capacity `K` (where
     `main.tex:667, 731, 744` write `C`). Note that the counterexample in `lemma_4_1_counterexample`
     uses `m = n = 3` and `g = 1` (`d̃_v = d_v`), so it is unaffected by these notational slips.

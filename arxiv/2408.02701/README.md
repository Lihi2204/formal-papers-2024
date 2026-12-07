# Randomized Transport Plans via Hierarchical Fully Probabilistic Design (`arXiv:2408.02701v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical statement discrepancies found when formalizing
Sarah Boufelja Y., Anthony Quinn, and Robert Shorten, *Randomized Transport Plans via
Hierarchical Fully Probabilistic Design* (`arXiv:2408.02701v2`, `main.tex`).
Each item below is witnessed in Lean 4 by an explicit genuine-carrier counterexample in
`Papers/arxiv_2408_02701/Errata.lean` and paired with its amended statement across the main modules.

1. **Factorized target vs. consistent hierarchical model in the main primal problem (Theorem 1, eq. (15); eqs. (21)–(22))**
   - *Source statement*: Equation (15) writes the Step-2 primal minimization over
     `M ∈ M_H` with target `π̂_{S̃}(x, y) S̃(π | K)`, while eq. (21) states that
     `M̃ = π̂_{S̃} S̃` is the optimal model in `M_H` for `D_KL(M || M_I)`.
   - *Mathematical discrepancy*: Unless the expected plan `π̂_{S̃}` happens to coincide with `π_I`,
     the chain-rule decomposition of `D_KL(M || M_I)` produces the hierarchical model
     `hierarchicalModel S̃` (`π(x, y) S̃(π)`), not the factorized product
     `jointIdealModel (expectedPlan S̃) S̃` (`π̂_{S̃}(x, y) S̃(π)`). Against the literal factorized
     target, `D_KL(hierarchicalModel S || jointIdealModel (expectedPlan S̃) S̃)` picks up the extra
     nonnegative integral `E_S[D_KL(π || expectedPlan S̃)]` and is strictly positive at `S = S̃`.
   - *Counterexample & repair*: [`errata_factorized_vs_hierarchical_primal_target`](Papers/arxiv_2408_02701/Errata.lean)
     constructs an explicit `Fin 2 × Fin 2` instance (`π_I = unif × unif`,
     `S_I = 2⁻¹ δ_{δ_{(0,0)}} + 2⁻¹ δ_{δ_{(1,1)}}`) where `S̃ = S_I`, `expectedPlan S̃ ≠ π_I`, and
     the divergences differ strictly. Amended identities appear in
     `Papers/arxiv_2408_02701/HierarchicalModel.lean`.

2. **Spurious `+ 1` dual shift from `exp(-1)` inside `N(λ)` (Theorem 1, eqs. (18)–(19))**
   - *Source statement*: Equation (19) defines
     `N(λ) = (∫ S̃(π | K) exp(-⟨λ, R(π)⟩ - 1) dL(π))⁻¹`, and Theorem 1 (eq. (18)) claims
     `max (D) = min (P)` with `(D)` given by `sup_{λ ⪰ 0} (log N(λ) - λᵀ θ)`.
   - *Mathematical discrepancy*: Retaining `- 1` in the exponent multiplies the partition integral
     by `e⁻¹`, shifting `log N(λ)` upward by `+ 1`, so `paperDualObjective` attains `(P) + 1 > (P)`
     rather than `(P)`. Removing `- 1` from the exponent (matching the three-multiplier maximization
     in `λ₃` of the Appendix) yields exact zero-gap strong duality.
   - *Counterexample & repair*: [`errata_paperDualObjective_strict_gap`](Papers/arxiv_2408_02701/Errata.lean) exhibits a
     Slater-feasible `Fin 2 × Fin 2` instance where `paperDualObjective` attains `(P) + 1 > (P)`
     while `repairedDualObjective` attains `(P)`. Both the literal offset formula and the
     repaired strong duality theorem are proved in `Papers/arxiv_2408_02701/HierarchicalModel.lean`,
     `Papers/arxiv_2408_02701/GibbsDuality.lean`, and `Papers/arxiv_2408_02701/StrongDuality.lean`.

3. **Boundary dual non-attainment without Slater strict feasibility (Theorem 1, eq. (20))**
   - *Source statement*: Equation (20) and the closing line of Theorem 1
     state unconditionally that the maximum of the dual problem `(D)` is attained (`min_M (P) = max_λ (D)`).
   - *Mathematical discrepancy*: For boundary uncertainty radii `(η, ζ) = (0, 0)`, the primal
     infimum and dual supremum can match at a finite value while `repairedDualObjective` (and
     `paperDualObjective`) fails to attain its supremum on `ℝ≥0²` as `λ → ∞` along a coordinate ray.
     Dual attainment holds under Slater strict feasibility (`IsStrictlyFeasibleHyperprior`).
   - *Counterexample & repair*: [`errata_boundary_dual_unattained`](Papers/arxiv_2408_02701/Errata.lean) gives an explicit
     `Fin 2 × Fin 2` boundary instance (`η = ζ = 0`, `μ₀ = ν₀ = unif`, `π_I = μ₀ ⊗ ν₀`,
     `S_I = 2⁻¹ δ_{π_I} + 2⁻¹ δ_{δ_{(0,0)}}`) where `S_opt = δ_{π_I}` is uniquely feasible with
     finite value `log 2`, `sup_λ repairedDualObjective = log 2`, and `repairedDualObjective λ < log 2`
     for all `λ : Fin 2 → ℝ≥0`. Repaired Slater attainment (`hfpd_strong_duality`) and general
     supremum duality (`hfpd_primal_attainment_and_sup_duality`) are proved in
     `Papers/arxiv_2408_02701/GibbsDuality.lean`.

4. **Product indexing in the finite parametric hyperprior density (Definition 2)**
   - *Source statement*: The finite parametric hyperprior density in Definition 2 places the row factor
     `(μ_i / μ_{0,i})^{-(λ_{I,1} + λ_1^o) μ_i}` and column factor
     `(ν_j / ν_{0,j})^{-(λ_{I,2} + λ_2^o) ν_j}` inside the double product `∏_{i=1}^m ∏_{j=1}^n`.
   - *Mathematical discrepancy*: Because the row factor depends only on `i` and the column factor
     depends only on `j`, taking the double product `∏_i ∏_j` raises the row factor to the power `n`
     and the column factor to the power `m`, inflating `λ_{I,1} + λ_1^o` by `n` and `λ_{I,2} + λ_2^o`
     by `m` relative to the Gibbs density in eq. (17). Separating the three factors (or
     replacing `μ_i`, `ν_j` in the double-product exponent by `π_{i,j}`) restores exact equality with
     the Gibbs hyperprior.
   - *Counterexample & repair*: [`errata_literalParametricHyperpriorKernel_ne`](Papers/arxiv_2408_02701/Errata.lean) exhibits
     a `2 × 2` open-simplex witness where `literalParametricHyperpriorKernel ≠ parametricHyperpriorKernel`.
     Both kernels and their exact algebraic relationship are formalized in
     `Papers/arxiv_2408_02701/ParametricSimplex.lean`.

5. **Equal-value line-search condition vs. ray stationarity (Section 3.2, line-search derivation)**
   - *Source statement*: In the line-search derivation of Section 3.2, the paper states that
     minimizing `ϱ(λ_t + ρ d)` along the ray for a locally quadratic function reduces to solving
     `ϱ(λ_t + ρ d) = ϱ(λ_t)`, yielding `ρ* = -dᵀ ∇ϱ(λ_t) / (dᵀ ∇²ϱ(λ_t) d)`.
   - *Mathematical discrepancy*: The equal-value equation `q(λ_t + ρ d) = q(λ_t)` has roots
     `ρ = 0` and `ρ = 2 ρ*`, both giving zero decrease (`q = q(λ_t)`), whereas the optimal
     step-size formula in Section 3.2 solves ray stationarity `d/dρ q(λ_t + ρ d) = 0` (and
     minimization over `[0, 1]` clamps it to `min(1, ρ*)` when `0 < ρ*`).
   - *Counterexample & repair*: [`errata_quadratic_line_search_equal_value_root`](Papers/arxiv_2408_02701/Errata.lean)
     verifies on `ℝ²` that `ρ* = 1` strictly lowers `q` from `1/2` to `0` while the nonzero root
     `ρ = 2` returns `1/2`. Exact root/stationarity/constrained-minimum characterizations appear in
     `Papers/arxiv_2408_02701/DualOptimization.lean`.

6. **Individual contract cost bound in deterministic OT (Remark 7)**
   - *Source statement*: Remark 7 contemplates a contract
     `(i₀, j₀)` of the deterministic OT solution `π^o ∈ Π(μ₀, ν₀)` satisfying
     `c_{i₀, j₀} > KD₂²(μ₀, ν₀)`.
   - *Mathematical discrepancy*: Since `C_{i,j} ≥ 0` and `π^o` is a probability measure with total
     cost `∑_{i,j} C_{i,j} π^o_{i,j} = KD₂²(μ₀, ν₀)`, every individual contract satisfies
     `c_{i,j}(π^o) = C_{i,j} π^o_{i,j} ≤ KD₂²(μ₀, ν₀)`. By contrast, under randomized HFPD-OT draws
     with relaxed marginals, `c_{i₀, j₀} > KD₂²(μ₀, ν₀)` can occur with positive probability bounded
     by Markov's inequality in Remark 7.
   - *Counterexample & repair*: [`errata_deterministic_ot_contract_cost_le`](Papers/arxiv_2408_02701/Errata.lean) proves the
     universal negation for every deterministic optimal coupling, while `FairnessDiversity.lean`
     also witnesses strict exceedance for randomized plans and formalizes the Markov bound.

7. **Unattained Fenchel–Rockafellar dual infimum and box conjugate off the nonnegative orthant (Appendix, Theorem 2)**
   - *Source statement*: In the Appendix, Theorem 2 writes
     `max_{x ∈ E} -f(-x) - g(O x) = min_{y* ∈ F*} (f*(O* y*) + g*(y*))` assuming only continuity
     of `f*` at `O* y₀*`; subsequently in the Appendix derivation, the paper writes
     `g₀*(λ₁, λ₂, λ₃) = λ₁ η + λ₂ ζ + λ₃` for `g₀ = ι_{[0, η]} + ι_{[0, ζ]} + ι_{{1}}` on `ℝ³`.
   - *Mathematical discrepancies*:
     1. Continuity of `f*` at a point `O* y₀* ∈ O* dom(g*)` guarantees primal attainment equal to the
        dual infimum `inf_{y*} (f*(O* y*) + g*(y*))`, whereas the dual infimum itself need not be
        attained on `F*` without an asymmetric qualification on `f` and `g`.
     2. For `0 ≤ η, ζ`, the exact Fenchel conjugate of `1_{[0, η]} + 1_{[0, ζ]} + 1_{{1}}` on `ℝ³`
        is `max(λ₁ η, 0) + max(λ₂ ζ, 0) + λ₃`, agreeing with `λ₁ η + λ₂ ζ + λ₃` only on
        `λ₁, λ₂ ≥ 0` (or, equivalently, for the cone `(-∞, η] × (-∞, ζ] × {1}` on `λ₁, λ₂ ≥ 0`,
        which yields `+∞` when `λ₁ < 0` or `λ₂ < 0`).
   - *Counterexamples & repairs*: [`errata_fenchel_rockafellar_dual_unattained`](Papers/arxiv_2408_02701/Errata.lean) and
     [`errata_box_conjugate_negative_orthant`](Papers/arxiv_2408_02701/Errata.lean) witness both discrepancies explicitly;
     `fenchel_rockafellar_weakDual_max_eq_iInf`, `fenchelConjugate_boxConstraintIndicator`, and
     `three_multiplier_strong_duality_nonneg` in `Papers/arxiv_2408_02701/StrongDuality.lean`
     formalize the sharp amended statements.

## Source & Attribution

- **Title**: *Randomized Transport Plans via Hierarchical Fully Probabilistic Design*
- **Author(s)**: Sarah Boufelja Y., Anthony Quinn, Robert Shorten
- **Copyright**: Copyright © 2025 Sarah Boufelja Y., Anthony Quinn, Robert Shorten (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02701 (`arXiv:2408.02701v2`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, theorems, derivations, algorithmic recursions, and fairness/diversity results in `main.tex` (`arXiv:2408.02701v2`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). It builds on canonical measure-theoretic, information-theoretic, optimal-transport, convex-analytic, and optimization foundations (`MeasureTheory.Measure`, `MeasureTheory.ProbabilityMeasure`, `ProbabilityTheory.Kernel`, `InformationTheory.klDiv`, `InformationTheory.shannonEntropyReal`, `TauCeti.IsCoupling`, `TauCeti.IsOptimalCoupling`, `Convexity.StdSimplex`, `TauCeti.fenchelConjugate`, `RadonSignedMeasure`, and `Optimization.bfgsInvUpdate`), together with concrete genuine-carrier `Fin 2 × Fin 2` joint-feasibility witnesses and formal counterexamples for the statement discrepancies cataloged in `## Formalization Notes`.

Empirical Hamiltonian Monte Carlo (NUTS/XLA) simulations and empirical figures are outside the mathematical theorem scope, whereas every analytical claim in the simulation, algorithm, fairness, and Appendix sections (parametric hyperprior formulas, BFGS inverse-Hessian equivalence, two-gradient quadratic line search, Monte Carlo estimator moments, binary KL non-Lipschitz gradient, perplexity/diversity bounds, eligible contract limits, ergodic empirical frequencies, and Markov contract-cost bounds) is proved formally.

## Module Map

- [`../arxiv_2408_02701.lean`](Papers/arxiv_2408_02701/): Root umbrella importing all nine modules below.
- [`Defs.lean`](Papers/arxiv_2408_02701/Defs.lean): Extended Gibbs base ideal, base-level FPD-OT optimality, hierarchical Bayesian model, expected transport plan, moment-ball feasibility, adapted/Gibbs hyperpriors, and literal/repaired dual objectives.
- [`BaseFpdOt.lean`](Papers/arxiv_2408_02701/BaseFpdOt.lean): Base-level FPD-OT uniqueness and EOT equivalence, zero-temperature Monge–Kantorovich convergence, Dirac product-coupling feasibility, extremal marginal-uncertainty limits, and conjugate ideal annealing.
- [`ParametricSimplex.lean`](Papers/arxiv_2408_02701/ParametricSimplex.lean): Finite-dimensional parametric hyperprior on `openStdSimplex` and `openCornerSimplex`, parameter-count comparison, marginal and full-conditional densities, and `2 × 2` specialization.
- [`HierarchicalModel.lean`](Papers/arxiv_2408_02701/HierarchicalModel.lean): Conditional chain-rule decomposition of the hierarchical primal objective, two-step KL reduction, strict-convexity primal uniqueness, and weak duality.
- [`GibbsDuality.lean`](Papers/arxiv_2408_02701/GibbsDuality.lean): Slater strong duality, dual attainment, complementary slackness, general supremum duality, and non-degenerate `Fin 2 × Fin 2` joint-feasibility witness.
- [`StrongDuality.lean`](Papers/arxiv_2408_02701/StrongDuality.lean): Infinite-dimensional Fenchel–Rockafellar duality, weak-`*` compactness and Riesz–Markov–Kakutani representation, Rockafellar integral functional conjugacy, three-multiplier strong duality, scalar multiplier elimination, and normal-cone extremality.
- [`DualOptimization.lean`](Papers/arxiv_2408_02701/DualOptimization.lean): Dual minimization objective, Gibbs expectation gradient and variance Hessian, BFGS inverse-Hessian recursion equivalence with `Optimization.bfgsInvUpdate`, two-gradient quadratic line search, Monte Carlo moments, Newton decrement, stochastic BFGS step transition, and binary KL non-Lipschitz gradient.
- [`FairnessDiversity.lean`](Papers/arxiv_2408_02701/FairnessDiversity.lean): Plan perplexity and 1-diversity index bounds, conditional source perplexity, eligible contracts and asymptotic regimes, uniform-hyperprior symmetry, deterministic sparsity, ergodic empirical frequency convergence, and contract-cost Markov bounds.
- [`Errata.lean`](Papers/arxiv_2408_02701/Errata.lean) & `## Formalization Notes`: Formal counterexamples and collegial documentation for the seven statement discrepancies between literal equations in `arXiv:2408.02701v2` and their sharp repaired counterparts.

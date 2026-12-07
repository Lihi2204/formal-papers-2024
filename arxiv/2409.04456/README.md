# `arxiv-2409.04456`: Pattern Based Learning and Optimisation Through Pricing for Bin Packing Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Huayan Zhang, Ruibin Bai, Tie-Yan Liu,
Jiawei Li, Bingchen Lin, and Jianfeng Ren, *Pattern based learning and optimisation through pricing
for bin packing problem*, in **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s.

## Formalization Notes

All items below document verified mathematical or numerical discrepancies against the compiled
source `main.tex` (`arXiv:2409.04456v1`, submitted 2024-08-27). Commented-out draft material in
`main.tex` is excluded.

---

### Discrepancy 1: Unconstrained Lagrangian Minimization Does Not Suffice Without Feasibility and Complementary Slackness

1. **Source location & statement**: Section 2.3 (`main.tex`,
   lines 413–417):
   > *"We can then write the associated Lagrange function
   > $L(\mathbf{x}, \mathbf{\lambda}, \mathbf{\eta}) = f(\mathbf{x}) + \sum_{i=1}^m \lambda_i u_i(\mathbf{x}) + \sum_{j=1}^n \eta_j v_j(\mathbf{x})$,
   > where $\lambda_i$ and $\eta_j$ are Lagrange multipliers. It is clear that finding an
   > $\mathbf{x}^*$ that minimises $L(\mathbf{x}, \mathbf{\lambda}, \mathbf{\eta})$ with proper
   > $(\mathbf{\lambda}, \mathbf{\eta})$ set can also get the optimal solution of primal problem."*

2. **Mathematical explanation**: Even when $(\lambda^*, \eta^*)$ is an optimal dual multiplier
   pair with $\lambda^* \ge 0$ achieving zero duality gap, a minimizer $\mathbf{x}^*$ of
   $L(\cdot, \lambda^*, \eta^*)$ over the ambient domain need not be primal feasible (or, even if
   feasible, need not satisfy complementary slackness $\lambda^*_i u_i(\mathbf{x}^*) = 0$ and
   hence need not be primal optimal). For instance, on the 1D linear program
   $\min_{x \ge 0} x$ subject to $1 - x \le 0$, the unique primal optimum is $x = 1$ (value $1$)
   and the unique dual optimum is $\lambda^* = 1 \ge 0$ (giving $L(x, 1) \equiv 1$). Thus every
   $x^* \ge 0$ minimizes $L(\cdot, \lambda^*)$, including $x^* = 0$ (infeasible) and $x^* = 2$
   (feasible but strictly suboptimal). The exact same phenomenon occurs on the paper's own
   pattern-based LP relaxation (Eqs. 8–9) for $B = 10$, $s_1 = 5$, $q_1 = 2$, where at the
   optimal shadow price $\delta^* = 1/2$, $z^* = 0$ minimizes $L(z, \delta^*)$ over $z \ge 0$
   yet violates the demand constraint.

3. **Compiling Lean counterexamples**:
   - `Papers.«arxiv_2409_04456».erratum1_lagrangian_min_not_optimal`
     (`Papers/arxiv_2409_04456/LagrangianDuality.lean`): shows `x* = 0 ∈ primalEx.domain`
     minimizes `L(·, 1)` at dual-optimal `λ* = 1`, yet `¬ primalEx.IsFeasible 0` and
     `¬ primalEx.IsOptimal 0`.
   - `Papers.«arxiv_2409_04456».erratum1_feasible_lagrangian_min_not_optimal`
     (`Papers/arxiv_2409_04456/LagrangianDuality.lean`): shows `x* = 2` is feasible and
     minimizes `L(·, 1)`, yet fails complementary slackness (`1 * (-1) ≠ 0`) and is not optimal.
   - `Papers.«arxiv_2409_04456».erratum1_patternLP_lagrangian_min_infeasible`
     (`Papers/arxiv_2409_04456/ColumnGeneration.lean`): shows `z* = 0` minimizes the pattern-LP
     Lagrangian at dual-optimal `δ* = ![1/2]` while violating demand feasibility.

4. **Compiling Lean amended theorem**:
   - `Papers.«arxiv_2409_04456».ConstrainedProgram.isOptimal_of_lagrangian_min_feasible_compl` and
     `Papers.«arxiv_2409_04456».ConstrainedProgram.lagrangian_min_feasible_compl_duality`
     (`Papers/arxiv_2409_04456/LagrangianDuality.lean`): adding dual nonnegativity
     (`∀ i, 0 ≤ lam i`), primal feasibility (`P.IsFeasible xStar`), and complementary slackness
     (`∀ i, lam i * P.ineqCon i xStar = 0`) ensures `P.IsOptimal xStar`, zero duality gap, and
     dual optimality of `(lam, eta)`.

---

### Discrepancy 2: Burke 4–11 Percentage Reduction Upper Bounds in Section 5.4 Exceed Reported Values

1. **Source location & claim**: Section 5.4 (`main.tex`,
   line 858) vs. Table 4 (lines 833–840):
   > *"Compared with `BestFit`, the reduction in the gap to L2 ranges from 21.5% to 50.1%.
   > Compared with `PatternPack`, the reduction is between 35.2% and 52.2%."*

2. **Arithmetic comparison**: Evaluating $(b - c) / b$ directly from the Table 4 entries for rows
   15–22 (`Burke-4` through `Burke-11`):
   - **Relative to `BestFit`**:
     - `16. Burke-5`: $(167.50 - 82.35) / 167.50 = 1703 / 3350 \approx 50.8358\% > 50.1\%$.
     - The minimum occurs at `22. Burke-11`: $(54.55 - 42.75) / 54.55 = 236 / 1091 \approx 21.6315\%$
       (satisfying the lower bound `21.5%`).
   - **Relative to `PatternPack`**:
     - `17. Burke-6`: $(115.45 - 53.50) / 115.45 = 1239 / 2309 \approx 53.6596\% > 52.2\%$.
     - `18. Burke-7`: $(78.90 - 37.70) / 78.90 = 412 / 789 \approx 52.2180\% > 52.2\%$ (this
       appears to be the unrounded value corresponding to `52.2%`).
     - The minimum occurs at `15. Burke-4`: $(178.65 - 115.75) / 178.65 = 1258 / 3573 \approx 35.2085\%$
       (satisfying `35.2%`).

3. **Compiling Lean counterexamples** (`Papers/arxiv_2409_04456/ExperimentalResults.lean`):
   - `Papers.«arxiv_2409_04456».erratum2_burke5_vs_bestfit` (`1703 / 3350 > 501 / 1000`)
   - `Papers.«arxiv_2409_04456».erratum2_burke6_vs_patternpack` (`1239 / 2309 > 522 / 1000`)
   - `Papers.«arxiv_2409_04456».erratum2_burke7_vs_patternpack` (`412 / 789 > 522 / 1000`)

4. **Compiling Lean amended theorems** (`Papers/arxiv_2409_04456/ExperimentalResults.lean`):
   - `Papers.«arxiv_2409_04456».burke_reduction_vs_bestfit_bounds`: exact sharp interval
     `[236 / 1091, 1703 / 3350]` (`≈ 21.6%` to `50.8%`) across all 8 `Burke` rows.
   - `Papers.«arxiv_2409_04456».burke_reduction_vs_patternpack_bounds`: exact sharp interval
     `[1258 / 3573, 1239 / 2309]` (`≈ 35.2%` to `53.7%`) across all 8 `Burke` rows.

## Source & Attribution

- **Title**: *Pattern based learning and optimisation through pricing for bin packing problem*
- **Authors / Creators**: Huayan Zhang, Ruibin Bai, Tie-Yan Liu, Jiawei Li, Bingchen Lin, and
  Jianfeng Ren
- **Copyright**: Copyright © 2024 the authors (Huayan Zhang, Ruibin Bai, Tie-Yan Liu, Jiawei Li,
  Bingchen Lin, and Jianfeng Ren), retained under CC BY 4.0.
- **Source**: [https://arxiv.org/abs/2409.04456](https://arxiv.org/abs/2409.04456)
  (`arXiv:2409.04456v1`, category `math.OC`, submitted 2024-08-27).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legalcode:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2409.04456.lean`,
  `Papers/arxiv-2409.04456/*.lean`, and `README.md`) is an AI-generated adaptation
  translating the mathematical formulations, algorithms, properties, and benchmark tables of the
  preprint into formal Lean 4 code. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Umbrella Target & Scope

- **Umbrella module**: `Papers.«arxiv-2409.04456»` (`Papers/arxiv-2409.04456.lean`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only; zero
  external axioms or `sorry`s.
- **Scope boundary**: Formalizes all compiled mathematical models, duality and column-generation
  pricing theory, Gaussian-mixture KDE and uncertainty triggers, `CGPP` Algorithms 1–2 with
  safety/conservation/exactness theorems, Martello–Toth $L_1$/$L_2$ lower bounds, Table 1 worked
  examples, measure-theoretic benchmark distributions, and exact rational Tables 2–5 with
  consistency/winner/reduction proofs. Empirical simulation runs of external heuristic/RL baselines
  (`ORL`, `ProfilePack`, `PatternPack`, `FPP`) and plotted trajectory figures (Figures 1–4) are
  not re-executed; instead, their published numerical benchmark tables and summary claims are
  verified directly in exact rational arithmetic.

## Module Breakdown & Source Correspondence

| Module (`Papers.«arxiv-2409.04456».*`) | Source Coverage (`main.tex`) | Key Formalized Results |
|---|---|---|
| `Formulation` | Sec. 2.1 (Eqs. 1–3), Sec. 2.2 (Table 1), Sec. 4.1 (Eqs. 7–9), Sec. 5.1 ($L_2$), Sec. 6.1–6.2 | `ILPAssignment`, `minBinsILP`, `feasiblePatternFinset`, `minBinsILP_eq_minBinsPattern`, executable `bestFitNatRun` + soundness, exact Table 1 Cases 1–2 (`2 < 3` and `4 < 5`), `l1Bound` / `l2BoundAt` lower bound proofs (`l2BoundAt_le_binCount`, `l1Bound_le_l2BoundAt_zero`), `patternFillRate` / `binFillRate` |
| `LagrangianDuality` | Sec. 2.3 (Eqs. 4–6) | `ConstrainedProgram`, `lagrangian`, `dualObj`, weak duality, bridge to `TauCeti.IsLagrangianSaddleOn`, repaired Lagrange sufficiency (`isOptimal_of_lagrangian_min_feasible_compl`), concrete `Fin 2` LPs, and Note 1 counterexamples (`primalEx`) |
| `UncertaintyAndKDE` | Sec. 4.3 (L560, L580), Sec. 4.4 (L627–629), Sec. 4.5 (L646–676) | `stdGaussianKernel`, `windowGaussianKDE` / `gaussianMixtureDensity` via `parzenRosenblattKDE`, `kdeItemPMF`, `pmfKL` drift trigger (`klTrigger`) with Pinsker total-variation bounds, `expectedRemainingDemand`, `expectedRemainingSize`, `underestimateTriggered`, guarded `overestimateTriggered` |
| `ColumnGeneration` | Sec. 4.3 (Eqs. 10–11, Alg. 1 L583–595) | Restricted Master LP on `P ⊆ ℙ`, unconditional RMP strong duality (`exists_rmp_primal_dual_optimal`), `reducedCost`, `IsPricingOptimal`, global LP optimality criterion (`rmp_optimal_on_full_of_pricing_nonneg`), well-founded finite termination (`columnGenRun_terminates_optimal`), pattern-LP Note 1 witness, and LP-vs-IP integrality gap witness |
| `CGPPAlgorithm` | Sec. 4.2–4.5, Alg. 1 (`algo:planning`), Alg. 2 (`algo:packing`) | `OpenBin`, `PackingPlan`, `CGPPState`, `planningStep`, `packingStep`, `cgppRun`, `BinStateInvariant`, item conservation, `packingRun_ideal_exact`, `cgppRun_ideal_exact`, and Table 1 Case 1 full `cgppRun` execution witness (`2` bins with fill rate `1`) |
| `ExperimentalResults` | Sec. 5.1–5.5, Tables 2–5 | `CgppConfig`, measure-theoretic benchmark distributions (Uniform, Normal, Dual-Normal, Binomial, Poisson, Weibull), exact rational Tables 2–5, Table 2 1-decimal mean check, `[17%, 62%]` Uniform gain check, bold-winner checks, and Note 2 Burke 4–11 counterexamples + sharp bounds |

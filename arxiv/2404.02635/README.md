# Inexact Regularized Proximal Newton Method without Line Search (`arXiv:2404.02635`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Simeon vom Dahl and Christian Kanzow, *An Inexact Regularized Proximal
Newton Method without Line Search* (`arXiv:2404.02635v2`), built on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers over `EuclideanSpace ℝ (Fin d)` and `EReal` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source checked: `RegProxNewton_PP.tex` (`arXiv:2404.02635v2`, 2024-04-08,
Simeon vom Dahl and Christian Kanzow, *An Inexact Regularized Proximal Newton Method without
Line Search*).

---

### Note 1 — Omitted `r(x^k) = 0` Stopping Condition in Algorithm 1

**Compiled source locations** (`RegProxNewton_PP.tex`, `arXiv:2404.02635v2`):
- `Algorithm 1`, lines 410–437
- `Remark 2`, lines 394–405
- `Lemma 3(b)`, lines 476–484
- `Lemma 4(b)`, lines 514–524
- `Lemma 5(c)–(d)`, lines 571–581
- `Lemma 6`, implication `(iii) ⇒ (i)`, lines 591–599
- `Lemma 7`, lines 620–623
- `Theorem 11`, lines 849–853
- `Theorem 12` (uniform continuity of `∇f`), lines 919–921

**Summary of discrepancy.**
`Algorithm 1` does not include a stopping test when `r(x^k) = 0`. If `r(x^j) = 0` occurs at some
iteration `j` (for example, at initialization `j = 0`), then:
1. By `\overline r_0 = ‖r(x^0)‖` and the update `\overline r_{k+1} = ‖r(x^{k+1})‖` when
   `‖r(x^{k+1})‖ ≤ η \overline r_k`, one obtains `\overline r_k = 0` and `μ_k = ν_k \overline r_k^δ = 0`
   for all `k ≥ j`.
2. At `j = 0`, the strict inequality `‖r(x^0)‖ > η \overline r_0` in `Lemma 3(b)` reduces to
   `0 > 0` (`false`).
3. With `μ_k = 0`, the inexactness condition (13) has right-hand sides `0`
   on the subproblem residual and `(1/2) α μ_k ‖d^k‖² = 0` on the quadratic decrease. If `H_0`
   is singular or indefinite (`A` non-injective or nonconvex `ψ` with a flat direction in `H_0`),
   the step `k = 0` can jump from stationary `x^0` to a non-stationary point `x^1` with `ρ_0 > c_2`.
   At `x^1`, `μ_1 = 0` can fail to enforce `pred_1 > 0` (`Remark 2`) or subproblem coercivity
   (`Lemma 7`), and every step `k ≥ 1` can be unsuccessful, yielding `x^k = x^1` forever with
   `liminf_{k → ∞} ‖r(x^k)‖ = ‖r(x^1)‖ > 0` (`Theorem 11`, `Theorem 12`)
   and `μ_{k+1} = σ_2 μ_k = 0` (`Lemma 4(b)`).
4. Similarly, along a constant stationary sequence `x^k = x^0` with `r(x^0) = 0`, every step `k`
   is unsuccessful with `‖r(x^{k+1})‖ = 0 ≤ η \overline r_k = 0`, so `1 ∈ \mathcal K \setminus \{0\}`
   even though step `0` was unsuccessful (`Lemma 5(c)`) and `ν_1 = σ_2 ν_0` can exceed
   `\overline ν` (`Lemma 5(d)`). Conversely, if step `0` leaves `x^0` (with `r(x^0) = 0`) and the
   subsequent iterates converge quadratically to another stationary point `x^*` without ever
   hitting `0` again, then `‖r(x^k)‖ ≤ 0 = η \overline r_{k-1}` never triggers for `k ≥ 1`, so
   `liminf_{k → ∞} ‖r(x^k)‖ = 0` while `\mathcal K = \{0\}` is finite (`Lemma 6`, `(iii) ⇒ (i)`).

**Counterexamples in Lean 4.**
- `Papers/arxiv_2404_02635/Counterexamples1.lean`: `erratum1Problem` (`ψ(y) = (y₀² - 9)²/36 + y₁⁴ - (11/6)y₁³ - (1/2)y₁²`, `φ = 0`, `A = I`, `b = 0`) with `erratum1Params` and `erratum1Run` starting at stationary `x^0 = (0, 0)`, stepping at `k = 0` to non-stationary `x^1 = (2, 1)`, and stalling at `(2, 1)` with `pred_k = 0`, `μ_k = 0` for all `k ≥ 1`. Proved under `erratum1_assumptionGeneral`, `erratum1_admissible`, and `erratum1_follows`:
  - `erratum1_remark2_pred_not_pos` (counterexample to unguarded `Remark 2`)
  - `erratum1_lemma3b_false` (counterexample to unguarded `Lemma 3(b)`)
  - `erratum1_lemma4b_false` (counterexample to unguarded `Lemma 4(b)`)
  - `erratum1_lemma7_unboundedBelow`, `erratum1_lemma7_no_min` (disprove unguarded `Lemma 7`)
  - `erratum1_theorem11_liminf_ne_zero` (counterexample to unguarded `Theorem 11`)
  - `erratum1_sec4_unifCont_cluster_not_stationary` (counterexample to unguarded `Theorem 12`)
- `Papers/arxiv_2404_02635/CounterexamplesAlg.lean`:
  - `lemma5Problem`, `lemma5Run`, `lemma5_counterexample` (`ψ(y) = y₀²/2`, `φ = 0`, `x^k = 0`): disproves unguarded `Lemma 5(c)–(d)`.
  - `lemma6Problem`, `lemma6Run`, `lemma6_counterexample` (`ψ(y) = (y₀² - 1)²/4`, `φ = 0`, `x^0 = 0`, `x^k = 1 + (1/8)^{2^{k-1}}` for `k ≥ 1`): disproves unguarded `Lemma 6`, `(iii) ⇒ (i)`.

**Repair in the formalization.**
The formalized statements explicitly add the non-stationarity guard (which matches terminating
`Algorithm 1` upon encountering `r(x^k) = 0`, the convention already used in `Theorem 10`):
- `CompositeProblem.pred_pos_of_not_isStationary` explicitly requires `0 < μ`.
- `AlgorithmRun.Follows.eta_mul_rBar_lt_norm_proxRes` (`Lemma 3(b)`),
  `AlgorithmRun.Follows.mu_lt_mu_succ_of_unsuccessful` (`Lemma 4(b)`), and
  `AlgorithmRun.Follows.eventually_nhdsWithin_inexactCriterion` (`Lemma 7`) include the finite
  prefix hypothesis `∀ j ≤ k, P.proxRes (run.x j) ≠ 0`.
- `AlgorithmRun.Follows.mem_KSet_props` (`Lemma 5`) includes the conditional guard
  `(∀ j < k, P.proxRes (run.x j) ≠ 0) → ¬ IsUnsuccessful ... ∧ run.nu k ≤ p.nuBar`.
- `AlgorithmRun.Follows.tfae_KSet_infinite` (`Lemma 6`),
  `AlgorithmRun.Follows.liminf_norm_proxRes_eq_zero` (`Theorem 11`), and
  `AlgorithmRun.Follows.tendsto_norm_proxRes_of_uniformContinuousOn` (`Theorem 12`)
  include the trajectory non-stationarity hypothesis `∀ k, P.proxRes (run.x k) ≠ 0`.

---

### Note 2 — Singular Subproblem Hessian at Stationary Iterates under Assumption 2

**Compiled source locations** (`RegProxNewton_PP.tex`, `arXiv:2404.02635v2`):
- `Lemma 14`, lines 1040–1043
- `Lemma 16`, lines 1099–1106
- `Lemma 17`, lines 1158–1175

**Summary of discrepancy.**
Under `Assumption 2`, `Lemmas 14`, `16`, and `17` are stated
for all `k ∈ \mathcal K` (respectively within `B_{ε₁}(x^*)` and `B_{ε₂}(x^*)`) without excluding
the case `r(x^k) = 0`. When `k ∈ \mathcal K` hits a stationary point `x^k ∈ X^*` (`r(x^k) = 0`,
`\mathrm{dist}(x^k, X^*) = 0`) at which `H_k = \nabla^2 f(x^k) + \Lambda_k A^\top A` is
singular, we have `μ_k = 0` and hence `G_k = H_k` is singular positive semidefinite rather than
positive definite. In this situation:
- The regularized subproblem (12) admits non-unique minimizers along
  `\ker(G_k)` (whereas `Lemma 14`'s proof divides by `μ_k` and refers to `\overline x^k` as the
  unique solution).
- Any `\hat x^k = x^k + v` with `v ∈ \ker(G_k) \setminus \{0\}` satisfies the inexactness
  criterion (13) with `R_k(\hat x^k) = 0` and `\hat q_k(\hat x^k) = F(x^k)`.
  This yields `‖d^k‖ = ‖v‖ > 0` while `\mathrm{dist}(x^k, X^*) = 0` (`Lemma 16`), and can place
  `\hat x^k` off `X^*` with `‖r(\hat x^k)‖ > 0` and `\mathrm{dist}(\hat x^k, X^*) > 0` while
  `‖r(x^k)‖ = 0` and `\mathrm{dist}(x^k, X^*) = 0` (`Lemma 17`).

Note that `Lemma 13`, `Lemma 15`,
`Theorem 18`, and `Corollary 19` (`q > 1 / (1 + δ)`) all
hold unconditionally under `Assumption 2` without needing `r(x^k) ≠ 0`. In `Theorem 18` and
`Corollary 19`, if some iterate reaches `r(x^{j₀}) = 0`, `Assumption 2` still implies that an index
`k₀ ∈ \mathcal K` (`k₀ ≥ j₀ + 1`) lands on `X^*`, after which every step stays at `x^*` and the
asymptotic limits and superlinear bounds hold trivially.

**Counterexample in Lean 4.**
- `Papers/arxiv_2404_02635/CounterexamplesLocal.lean`: `erratum2Problem` (`ψ(y) = (y₀ + y₁²)²`,
  `φ = 0`, `A = I`, `b = 0`) with `erratum2Params`, `x^* = (0, 0) ∈ X^* = \{(y₀, y₁) \mid y₀ + y₁² = 0\}`,
  and constant trajectory `erratum2Run` (`x^k = (0, 0)`, `\hat x^k = (0, 1)`). Proved under
  `erratum2_assumptionGeneral`, `erratum2_admissible`, `erratum2_follows`, and
  `erratum2_assumptionLocal`:
  - `erratum2_lemma13_false` (counterexample to unguarded `Lemma 14`: multiple subproblem minimizers and
    `‖\hat x^0 - (0,0)‖ = 1 > 0`)
  - `erratum2_lemma15_false` (counterexample to unguarded `Lemma 16`: `‖d^0‖ = 1 > 0` while `dist(x^0, X^*) = 0`)
  - `erratum2_lemma16_false` (counterexample to unguarded `Lemma 17`: `‖r(\hat x^0)‖ = \sqrt{20} > 0` and
    `dist(\hat x^0, X^*) ≥ 1/4 > 0` while `r(x^0) = 0` and `dist(x^0, X^*) = 0`)

**Repair in the formalization.**
The formalized local lemmas add the hypothesis `P.proxRes (run.x k) ≠ 0` to
`AlgorithmRun.Follows.norm_xHat_sub_exactSubproblemSol_le` (`Lemma 14`),
`AlgorithmRun.Follows.norm_d_le_lemma15Const` (`Lemma 16`), and
`AlgorithmRun.Follows.superlinear_one_step` (`Lemma 17`). `Theorem 18`
(`AlgorithmRun.Follows.tendsto_xStar_and_superlinear_proxRes`) and `Corollary 19`
(`AlgorithmRun.Follows.tendsto_infDist_superlinear_of_inv_add_delta_lt`) require no extra guard.

## Source & Attribution

- **Title**: *An Inexact Regularized Proximal Newton Method without Line Search*
- **Author(s)**: Simeon vom Dahl, Christian Kanzow
- **Copyright**: Copyright © 2024 Simeon vom Dahl, Christian Kanzow (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02635 (`arXiv:2404.02635v2`, submitted 2024-04-03, updated 2024-04-08); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code Authors & License**: Google DeepMind; Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all definitions, assumptions, lemmas, theorems, and corollaries
  in Sections 1–5 of `RegProxNewton_PP.tex` (`arXiv:2404.02635v2`):
  - Composite optimization setup (`CompositeProblem`), standing regularity and boundedness
    assumptions (`AssumptionGeneral`), gradient/Hessian chain rules, stationarity and strong
    stationarity (`S*`, `X*`), proximal mapping, and proximal residual `r(x)`.
  - Regularized subproblem (`regG`, `exactSubproblemSol`), inexactness criteria (`InexactCriterion`),
    predicted and actual reductions (`pred`, `ared`, `rho`), Algorithm 1 (`AlgorithmParams`,
    `AlgorithmRun`, `AlgorithmRun.Follows`), index set `\mathcal K`, and Section 3 monotonicity
    and equivalence properties.
  - Section 4 global convergence theory: feasibility of the inexactness criterion near the exact
    subproblem minimizer, two-sided residual-to-step bounds, Taylor decrease inequality, infinitude
    of accepted steps, vanishing residual `liminf_{k → ∞} ‖r(x^k)‖ = 0`, and full residual
    convergence and accumulation-point stationarity under uniform continuity of `∇f`.
  - Section 5 local superlinear convergence theory under `AssumptionLocal` (strong stationarity of
    an accumulation point of `{x^k}_{\mathcal K}`, local Hessian Lipschitz continuity, and local
    Hölderian error bound): residual bound, local inexactness bound, Weyl regularization bound,
    linear step-to-distance bound, one-step superlinear decrease estimates, full-sequence
    convergence `x^k → x*` with residual rate `min {1 + τ, δ + q} > 1`, and distance convergence
    `dist(x^k, X*) → 0` at rate `(1 + δ) q > 1` when `q > 1 / (1 + δ)`.
- **Formalization notes & non-vacuity**: Two source discrepancies concerning unhandled stationary
  iterates (`r(x^k) = 0`) in Algorithm 1 and singular regularized Hessians at `r(x^k) = 0` under
  `Assumption 2` are amended via explicit non-stationarity guards (`P.proxRes (run.x j) ≠ 0`)
  and accompanied by compiling counterexamples in `Counterexamples1.lean`, `CounterexamplesAlg.lean`,
  and `CounterexamplesLocal.lean` (see `## Formalization Notes`). Joint satisfiability of the full
  algorithm and Section 5 superlinear convergence results is verified on a 2D nonconvex, nonsmooth
  witness (`jointWitness_*`), together with Section 2 stationarity separation witnesses in
  `Witness.lean`.
- **Out of scope**: Section 6 (*Numerical Results*: Matlab benchmarks, Tables 1–9, and empirical
  image-restoration illustrations) contains numerical experiments rather than mathematical
  theorems and is not formalized.

## Module Structure

- [`Papers/arxiv_2404_02635.lean`](Papers/arxiv_2404_02635/) — root module re-exporting all submodules.
- [`Papers/arxiv_2404_02635/Prelims.lean`](Papers/arxiv_2404_02635/Prelims.lean) — Section 1–2 problem setup, standing assumptions, stationarity,
  proximal operator, and proximal residual.
- [`Papers/arxiv_2404_02635/Algorithm.lean`](Papers/arxiv_2404_02635/Algorithm.lean) — Section 3 subproblem definitions, Algorithm 1 specification,
  and Section 3 invariants (`Remark 2`, `Lemmas 3–6`).
- [`Papers/arxiv_2404_02635/GlobalConvergence.lean`](Papers/arxiv_2404_02635/GlobalConvergence.lean) — Section 4 global convergence (`Lemmas 7–9`,
  `Theorems 10–12`).
- [`Papers/arxiv_2404_02635/LocalConvergence.lean`](Papers/arxiv_2404_02635/LocalConvergence.lean) — Section 5 local assumptions (`AssumptionLocal`)
  and `Lemmas 13–17`.
- [`Papers/arxiv_2404_02635/LocalConvergenceRate.lean`](Papers/arxiv_2404_02635/LocalConvergenceRate.lean) — `Theorem 18` and `Corollary 19`
  (local trapping induction and superlinear convergence rates).
- [`Papers/arxiv_2404_02635/ExampleHelpers.lean`](Papers/arxiv_2404_02635/ExampleHelpers.lean) — Euclidean coordinate helpers and identity-problem
  (`A = I`, `b = 0`) reductions for concrete witnesses and counterexamples.
- [`Papers/arxiv_2404_02635/Witness.lean`](Papers/arxiv_2404_02635/Witness.lean) — 2D nonconvex/nonsmooth joint witness (`Theorem 18` + `Corollary 19`)
  and Section 2 stationarity separation witnesses.
- [`Papers/arxiv_2404_02635/Counterexamples1.lean`](Papers/arxiv_2404_02635/Counterexamples1.lean) — 2D stationary-start stalling counterexamples
  for `Remark 2`, `Lemma 3(b)`, `Lemma 4(b)`, `Lemma 7`, `Theorem 11`, and `Theorem 12`.
- [`Papers/arxiv_2404_02635/CounterexamplesAlg.lean`](Papers/arxiv_2404_02635/CounterexamplesAlg.lean) — 1D index-set counterexamples for `Lemma 5`
  and `Lemma 6`.
- [`Papers/arxiv_2404_02635/CounterexamplesLocal.lean`](Papers/arxiv_2404_02635/CounterexamplesLocal.lean) — 2D singular-Hessian counterexamples
  for `Lemmas 14, 16, 17` under `AssumptionLocal`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2404_02635
lake exe axioms --module Papers.arxiv_2404_02635
```

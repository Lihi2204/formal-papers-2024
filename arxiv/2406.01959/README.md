# Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions (`arXiv:2406.01959v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the algorithms, variance-reduction recursions, adaptive step-size absorption bounds, convergence theorems, and concrete non-convex witnesses from Wei Jiang, Sifan Yang, Yibo Wang, and Lijun Zhang, *"Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions"* (`arXiv:2406.01959v2`).

## Formalization Notes

**Source**: Wei Jiang, Sifan Yang, Yibo Wang, and Lijun Zhang, *"Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions"*, `arXiv:2406.01959v2` (submitted 2024-06-04, updated 2024-10-23; compiled source `neurips_2024.tex`).

The notes below record three mathematical discrepancies identified in the compiled manuscript during Lean 4 formalization together with one minor `T = 1` indexing edge case in the doubling trick, each paired with compiling Lean witnesses on canonical carriers satisfying the paper's standing assumptions and the proved formalization under standard Lean axioms.

---

### 1. Non-Concavity in the Jensen Step of Appendix A (Proof of Theorem 1)

- **Compiled location**: Appendix A, Proof of Theorem 1, derivation of Eq. (16) in `neurips_2024.tex` (`arXiv:2406.01959v2`).
- **Source step**: After establishing the pathwise bound
  `(1 / T) ∑_{t=1}^T ‖v_t‖ ≤ ((M⁻¹ S_1)^{1/2} + max(Γ^{1/2}, Γ^{1/(2(1-α))})) T^{-1/3}`
  with `𝔼[Γ] ≤ 4 C_0` and `0 < α < 1 / 3`, the proof applies concave Jensen's inequality to pass expectation inside `t ↦ max(t^{1/2}, t^{1/(2(1-α))})`, claiming
  `𝔼[max(Γ^{1/2}, Γ^{1/(2(1-α))})] ≤ max((𝔼[Γ])^{1/2}, (𝔼[Γ])^{1/(2(1-α))})`.
- **Mathematical analysis and counterexample**: Because `1 / 2 < 1 / (2(1 - α)) < 1` for `0 < α < 1 / 3`, the two concave fractional powers cross at `t = 1` with strictly increasing derivative from the left (`1 / 2`) to the right (`1 / (2(1 - α))`), so their pointwise maximum is not concave on `[0, ∞)` and reverses Jensen's inequality around `t = 1`. This is formalized in `Papers.arxiv_2406_01959.erratum3_max_rpow_not_concave` (and strictly inside the parameter interval at `α = 1 / 4 ∈ (0, 1 / 3)` in `Papers.arxiv_2406_01959.erratum3_max_rpow_jensen_quarter`) in `Papers/arxiv_2406_01959/Convergence.lean`.
- **Formalization**: Replacing `max(Γ^{1/2}, Γ^{1/(2(1-α))})` by the nonnegative upper bound `Γ^{1/2} + Γ^{1/(2(1-α))}` (`Optimization.sqrt_le_rpow_min_add_rpow_min`) allows concave Jensen's inequality to be applied separately to the two genuinely concave powers `t ↦ t^{1/2}` and `t ↦ t^{1/(2(1-α))}`, yielding `3 C_0^{1/2} + (4 C_0)^{1/(2(1-α))}` and preserving the exact `O((Δ_f^{1/(2(1-α))} + σ^{1/(1-α)} + L^{1/(2α)}) T^{-1/3})` rate in `Papers.arxiv_2406_01959.adaStorm_rate_explicit` and `Papers.arxiv_2406_01959.adaStorm_rate`.

---

### 2. Stage-Count Edge Case at `T = 1` and Necessity of Stage-Boundary Resets in the Doubling Trick (Section 3.3 & Appendix B)

- **Compiled location**: Section 3.3 (Eq. (4)) and Appendix B, Proof of Theorem 2 in `neurips_2024.tex` (`arXiv:2406.01959v2`).
- **Source step**:
  1. Appendix B states that running for `T` iterations guarantees at least `K = ⌊log_2(T)⌋` complete stages of lengths `2^0, 2^1, ..., 2^{K-1}` and applies Theorem 1's single-stage guarantee (with the initial suboptimality bound `Δ_f` of Assumption 3) to stage `K` of length `2^{K-1} ≥ T / 4`.
  2. Section 3.3 of `arXiv:2406.01959v2` explicitly specifies resetting the iterate at each stage boundary ("At the beginning of each new stage, we reset `x_t = x_0`").
- **Mathematical analysis and witnesses**:
  1. Because `∑_{j=0}^{K-1} 2^j = 2^K - 1 ≤ T` holds if and only if `2^K ≤ T + 1`, the exact number of complete stages in `T ≥ 1` iterations is `⌊log_2(T + 1)⌋` rather than `⌊log_2(T)⌋`; at `T = 1`, `⌊log_2(1)⌋ = 0` whereas one stage (`2^0 = 1`) has completed (`Papers.arxiv_2406_01959.doubling_log2_T_eq_zero_at_one` in `Papers/arxiv_2406_01959/Doubling.lean`).
  2. The stage-boundary reset `x_t = x_0` in Section 3.3 of `arXiv:2406.01959v2` is mathematically required to apply Theorem 1 with the initial suboptimality bound `Δ_f` on later stages: without resetting `x` to `x_0`, `f(x_{\mathrm{start}}) - f_* ≤ Δ_f` need not hold at later stage boundaries, as shown on `ℝ` with `f(x) = x^2 / 2`, `x_0 = 0`, `f_* = 0`, `Δ_f = 0`, `L = 1`, and Rademacher oracle `x ± 1` (`σ = 1`), where the terminal iterate `x_1` of the first stage satisfies `f(x_1) = 1 / 2 > 0 = Δ_f` with probability `1` (`Papers.arxiv_2406_01959.doubling_warmStart_suboptimality_counterexample` in `Papers/arxiv_2406_01959/Doubling.lean`).
- **Formalization**: Using `doublingNumStages T = Nat.log 2 (T + 1) ≥ 1`, `doublingLastCompleteStage T = doublingNumStages T - 1` (of length `2^{K_0} > T / 4`), and following Section 3.3 by resetting each doubling stage to `x_0` at `doublingStageStart k` (`doublingStormX_reset`) preserves `f(x_{\mathrm{start}}) - f_* ≤ Δ_f` on every stage and establishes the `O(T^{-1/3})` anytime rate in `Papers.arxiv_2406_01959.doublingStorm_rate_explicit` and `Papers.arxiv_2406_01959.doublingStorm_rate`.

---

### 3. Unbatched Inner Sample `ζ_1` in the Initial Estimator `v_1` of Compositional STORM (Section 4 & Appendix C)

- **Compiled location**: Section 4 (paragraph preceding Algorithm 2) and Appendix C, Proof of Theorem 3 in `neurips_2024.tex` (`arXiv:2406.01959v2`).
- **Source step**: Section 4 specifies the initial gradient estimator of Compositional STORM as
  `v_1 = ∑_{i=1}^{B_0} (1 / B_0) ∇f(u_1; ξ_1^i) ∇g(x_1; ζ_1)`
  with a single inner sample `ζ_1` shared across all `B_0 = T^{1/3}` summands, and Appendix C bounds `𝔼[(η_1 / β) ‖v_1 - G_1‖^2] + 4 C^2 σ^2 β 𝔼[∑_{t=1}^T η_t] ≤ (1 + 4 C^2) σ^2` via initial mini-batch variance reduction.
- **Mathematical analysis and counterexample**: When `∇g(x_1; ζ_1)` uses a single draw `ζ_1`, averaging over `i = 1, ..., B_0` does not reduce the variance of `∇g(x_1; ζ_1)`, leaving `𝔼[‖v_1 - G_1‖^2] = Ω(σ^2)` rather than `O(σ^2 / B_0)` and causing `𝔼[(η_1 / β) ‖v_1 - G_1‖^2]` to grow as `T^{1/3}`. Theorem `Papers.arxiv_2406_01959.compositional_unbatched_v0_counterexample` in `Papers/arxiv_2406_01959/Compositional.lean` constructs a `CompositionalStormProblem` on `ℝ` (`C = L = σ = 1`) for which `(η_1 / β) ‖v_1 - G_1‖^2 = 10 > 5 = (1 + 4 C^2) σ^2` at `T = 1000`.
- **Formalization**: Drawing an independent inner Jacobian mini-batch `ζ_{v,0}^1, ..., ζ_{v,0}^{B_0}` in `v_0` (`compositionalStormV_zero`) yields `𝔼[‖v_0 - G_0‖^2] ≤ 2 C^2 σ^2 / B_0` and `𝔼[(η_0 / β) ‖v_0 - G_0‖^2] ≤ 2 C^2 σ^2`, restoring the `O(C^2 σ^2)` initial error bound in `compositionalStorm_v_weighted_error_sum_le`.

---

### 4. Shared Inner Sample `ζ_{t+1}` Between `u_{t+1}` and `v_{t+1}` in Compositional STORM (Section 4 & Appendix C)

- **Compiled location**: Section 4, Eqs. (6)–(7), and Appendix C, Proof of Theorem 3 in `neurips_2024.tex` (`arXiv:2406.01959v2`).
- **Source step**: Eqs. (6) and (7) update both `u_{t+1}` and `v_{t+1}` using the same inner oracle sample `ζ_{t+1}`, and Appendix C applies the STORM conditional variance-reduction expansion to deduce
  `𝔼_{ξ_{t+1}, ζ_{t+1}}[‖v_{t+1} - G_{t+1}‖^2] ≤ (1 - β) ‖v_t - G_t‖^2 + 4 C^2 σ^2 β^2 + 4 C^2 L^2 η_t^2 ‖v_t‖^2 + 4 C^2 L^2 𝔼[‖u_{t+1} - u_t‖^2]`.
- **Mathematical analysis and counterexample**: Because `u_{t+1}` depends on `ζ_{t+1}`, the outer gradient factor `∇f(u_{t+1}; ξ_{t+1})` and the inner Jacobian factor `∇g(x_{t+1}; ζ_{t+1})` are statistically coupled given `ℱ_t`, so `𝔼_{ξ_{t+1}, ζ_{t+1}}[∇f(u_{t+1}; ξ_{t+1}) ∇g(x_{t+1}; ζ_{t+1}) | ℱ_t]` need not equal `G_{t+1} = 𝔼_{ζ_{t+1}}[∇f(u_{t+1}) ∇g(x_{t+1}) | ℱ_t]`, creating an `O(β)` cross-term bias that overwhelms the `O(β^2)` noise budget. Theorem `Papers.arxiv_2406_01959.compositional_shared_zeta_counterexample` in `Papers/arxiv_2406_01959/Compositional.lean` exhibits a `CompositionalStormProblem` on `ℝ` (`C = 1`, `L = 1 / 2`, `σ = 1`) and a reachable `t = 0` initial mini-batch outcome at `T = 512` (`B_0 = 8`, `β = 1 / 64`, `α = 1 / 4`) where the Appendix C conditional expectation inequality strictly fails.
- **Formalization**: Drawing independent inner oracle samples `ζ_{u,t}` (for `u_{t+1}`) and `ζ_{v,t}` (for `v_{t+1}`) at each step (`compositionalStormU_succ`, `compositionalStormV_succ`) renders `(ξ_t, ζ_{v,t})` conditionally independent of the extended inner filtration `𝒢_t = ℱ_t ⊔ σ(ζ_{u,t})` (`compositionalInnerFiltration`), restoring exact conditional centering and proving Theorem 3 in `Papers.arxiv_2406_01959.compositionalStorm_rate_explicit` and `Papers.arxiv_2406_01959.compositionalStorm_rate`.

## Source & Attribution

- **Title**: *Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions*
- **Author(s)**: Wei Jiang, Sifan Yang, Yibo Wang, Lijun Zhang
- **Copyright**: Copyright © 2024 Wei Jiang, Sifan Yang, Yibo Wang, Lijun Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.01959 (`arXiv:2406.01959v2`, submitted 2024-06-04, updated 2024-10-23); arXiv math.OC / cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled coverage**: Formalizes 100% of the mathematical assumptions, algorithms, lemmas, and theorems in `neurips_2024.tex` (`arXiv:2406.01959v2`), spanning non-convex stochastic optimization (Section 3.1–3.2 & Appendix A, Theorem 1), anytime doubling-trick optimization (Section 3.3 & Appendix B, Theorem 2), stochastic compositional optimization (Section 4 & Appendix C, Theorem 3), finite-sum SAG-STORM optimization (Section 5 & Appendix D, Theorem 4), and finite-sum SVRG-STORM optimization (Section 5 & Appendix E, Theorem 5). Section 6 consists exclusively of empirical CIFAR-10, CIFAR-100, and WikiText-2 benchmark curves and contains no mathematical propositions.
- **Carrier generality**: All algorithms and convergence theorems are formulated over separable complete real inner product spaces (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`), specializing directly to `EuclideanSpace ℝ (Fin d)`. Every main theorem is accompanied by an explicit non-convex witness verifying joint satisfiability of all hypotheses.

## Module Map & Source Correspondence

- [`Papers/arxiv_2406_01959.lean`](Papers/arxiv_2406_01959/): Top-level umbrella re-exporting all modules of `Papers.arxiv_2406_01959`.
- [`Basic.lean`](Papers/arxiv_2406_01959/Basic.lean): Assumptions 1–3 (`AdaStormProblem`), derived deterministic `L`-smoothness (`AdaStormProblem.hasLipschitzGrad` on `TauCeti.HasLipschitzGrad`), Algorithm 1 (Eqs. (2)–(3)), filtration/adaptedness, and Appendix A Lemmas 1–3 and Eq. (13).
- [`Convergence.lean`](Papers/arxiv_2406_01959/Convergence.lean): Two-stage adaptive clipped step-size absorption (`adaStorm_absorption`), explicit and asymptotic `O((Δ_f^{1/(2(1-α))} + σ^{1/(1-α)} + L^{1/(2α)}) T^{-1/3})` convergence guarantees for Theorem 1 (`adaStorm_rate_explicit`, `adaStorm_rate`), non-concavity counterexamples (`erratum3_max_rpow_not_concave`, `erratum3_max_rpow_jensen_quarter`), and 2D non-convex Euclidean witness (`exists_euclidean_fin2_nonconvex_adaStorm_witness`).
- [`Doubling.lean`](Papers/arxiv_2406_01959/Doubling.lean): Anytime doubling-trick indexing and restarted trajectory (Section 3.3, Eq. (4)), Theorem 2 (`doublingStorm_rate_explicit`, `doublingStorm_rate`), stage-count and warm-start witnesses (`doubling_log2_T_eq_zero_at_one`, `doubling_warmStart_suboptimality_counterexample`), and 2D non-convex Euclidean witness (`exists_euclidean_fin2_nonconvex_doublingStorm_witness`).
- [`Compositional/`](Papers/arxiv_2406_01959/Compositional/) & [`Compositional.lean`](Papers/arxiv_2406_01959/Compositional.lean):
  - `Compositional/Algorithm.lean`: Section 4 problem formulation (Assumptions 4–6, `CompositionalStormProblem`), internal moment bridge (`CompositionalStormMomentProblem`, `CompositionalStormProblem.toMomentProblem`), derived `(L C^2 + C L)`-smoothness of `f ∘ g`, and repaired independent-`ζ` Compositional STORM (Algorithm 2, Eqs. (6)–(7)).
  - `Compositional/Filtration.lean` & `Compositional/Adaptedness.lean`: Six-stream oracle indexing, two-stage filtrations (`compositionalFiltration`, `compositionalInnerFiltration`), Carathéodory adjoint-product unbiasedness, and `L²` adaptedness tower.
  - `Compositional/InnerRecursion.lean`, `Compositional/ProductBounds.lean`, `Compositional/Recursion.lean`, `Compositional/Descent.lean`, `Compositional/Absorption.lean`: Appendix C inner/outer STORM error recursions, combined smooth descent, and two-stage adaptive absorption.
  - `Compositional.lean`: Theorem 3 (`compositionalStorm_rate_explicit`, `compositionalStorm_rate`), unbatched-`v_1` and shared-`ζ` counterexamples (`compositional_unbatched_v0_counterexample`, `compositional_shared_zeta_counterexample`), and 2D non-convex Euclidean compositional witness (`exists_euclidean_fin2_nonconvex_compositionalStorm_witness`).
- [`FiniteSum/`](Papers/arxiv_2406_01959/FiniteSum/) & [`FiniteSum.lean`](Papers/arxiv_2406_01959/FiniteSum.lean):
  - `FiniteSum/Algorithm.lean` & `FiniteSum/Recursion.lean`: Algorithm 3 (Eqs. (8)–(9)), Assumptions 7 and 8 on `TauCeti.finiteSumObj`/`TauCeti.finiteSumGrad`, and Appendix D Lemmas 4–5 (`sagStorm_weighted_error_le`, `sagStorm_sag_lemma`).
  - `FiniteSum.lean`: Appendix D Lemmas 6–8 (cubic/quadratic/error adaptive power-sum absorptions), Theorem 4 (`sagStorm_rate_explicit`, `sagStorm_rate`) achieving `O(n^{1/4} T^{-1/2} (Δ_F^{1/(2(1-α))} + L^{1/(2α)}))`, and concrete non-convex `n = 2` witness (`sagStorm_nonconvex_witness`).
- [`SVRG/`](Papers/arxiv_2406_01959/SVRG/) & [`SVRG.lean`](Papers/arxiv_2406_01959/SVRG.lean):
  - `SVRG/Recursion.lean`: Section 5 Algorithm 4 (Eq. (10)) and Appendix E Lemma 9 (`svrgStorm_epoch_weighted_error_sum_le`).
  - `SVRG.lean`: Section 5 Theorem 5 (proof in Appendix E, `svrgStorm_rate_explicit`, `svrgStorm_rate`) achieving `O(n^{1/4} T^{-1/2} (Δ_F^{1/(2(1-α))} + L^{1/(2α)}))`, and concrete non-convex `n = 2` witness (`exists_nontrivial_svrgStorm_witness`).
- Supporting reusable `PaperLib` modules:
  - `PaperLib.Optimization.FirstOrder.AdaptivePowerSum`: Cumulative fractional-power sum inequalities (McMahan–Streeter / Levy), Young decoupling, and clipped/unclipped adaptive step-size envelopes.
  - `PaperLib.Probability.StochasticApproximation.Storm`: Carathéodory conditional-expectation identities, mini-batch variance reduction, concave fractional-power Jensen inequalities, abstract STORM error recursions, and independent uniform randomized stopping.

## Formalization Conventions

- **Initial mini-batch rounding**: Where the manuscript writes `B_0 = T^{1/3}`, `adaStormB₀ T` is defined as `Nat.ceil ((T : ℝ) ^ (1 / 3 : ℝ))`, ensuring `1 ≤ adaStormB₀ T` and `(adaStormB₀ T : ℝ)⁻¹ ≤ (T : ℝ) ^ (-1 / 3 : ℝ)` for every integer horizon `T ≥ 1`.
- **Squared Lipschitz/smoothness constants and second moments in Section 4**: Following Appendix C and Assumption 1, `CompositionalStormProblem` directly encodes literal Assumptions 4–6 (`L²` mean-square smoothness/Lipschitzness of `gradfEst`/`dgEst`, `C²` mean-square Lipschitzness of `gEst`, `C`-Lipschitzness of `f` via `hF_lip`, and `σ²` variances). Deterministic bounds `‖∇f‖ ≤ C`, `‖Dg‖ ≤ C`, and second-moment bounds `𝔼[‖∇f(y; ξ)‖²] ≤ 2 C² + 2 σ²`, `𝔼[‖Dg(x; ζ)‖²] ≤ 2 C² + 2 σ²` are derived automatically via `CompositionalStormProblem.toMomentProblem` with effective constant `√(2 C² + 2 σ²)`.
- **Stage-1 constant accounting in Appendix A**: In `Convergence.lean`, `adaStormErrConst` retains the Stage-1 contribution `2 L² T^{1/3}` from the bound on `(2 L² / β) ∑_{t=1}^{s-1} η_t² ‖v_t‖²` following Lemma 3 alongside the Stage-2 Young-absorption terms, preserving the asymptotic `L^{1/(2α)}` dependence.
- **Discrepancies and edge cases**: See `## Formalization Notes` for details on the three mathematical discrepancies and one minor `T = 1` indexing edge case in `arXiv:2406.01959v2` and their compiling Lean witnesses.

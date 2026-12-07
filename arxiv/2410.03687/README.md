# Perturbation Analysis of Error Bounds for Convex Functions on Banach Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhou Wei, Michel Théra, and Jen-Chih Yao, *Perturbation Analysis of Error Bounds for Convex Functions on Banach Spaces* (`arXiv:2410.03687v1`).

## Source & Attribution

- **Title**: *Perturbation Analysis of Error Bounds for Convex Functions on Banach Spaces*
- **Author(s)**: Zhou Wei, Michel Théra, Jen-Chih Yao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2410.03687 (`arXiv:2410.03687v1`); `Perturbation_Version1-1.tex`
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, theorem, corollary, claim, remark, and planar example in `Perturbation_Version1-1.tex` is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with concrete joint-hypothesis non-vacuity witnesses (`nonvacuity_*`) and shared-carrier counterexamples/repairs for all statement discrepancies (see [Formalization Notes](#formalization-notes)).

## Module Inventory

- [`Papers/arxiv_2410_03687.lean`](Papers/arxiv_2410_03687/) — Umbrella re-export module for all six submodules.
- [`Defs.lean`](Papers/arxiv_2410_03687/Defs.lean) — Effective domains, zero lower level sets `S_f`, positive parts `[f(x)]_+`, local/global error bound predicates and moduli (`Er(f)`, `Er(f, x̄)`), extended-real directional derivatives `d^+ f(x̄, h)`, unit-sphere infima `minSphereDirDeriv`, `Ptb(f, x̄, ε)` (Definition 3.1, Eq. (3.7)), `HasDiffLipschitzLT`, `linearPerturb`, difference-quotient monotonicity, extended-real subdifferential and Moreau–Rockafellar calculus (Eqs. (2.1)–(2.4)), segment-boundary geometry, and `nonvacuity_errorBound_and_perturbation_defs`.
- [`LocalStability.lean`](Papers/arxiv_2410_03687/LocalStability.lean) — Ekeland variational proofs of the primal global and local modulus representations (Theorem 3.1, Eqs. (3.4)–(3.5)), directional-derivative and subdifferential lower bounds (Corollary 3.1, Eq. (3.6), Remark 3.1, and strictness witness `f ≡ 0`), the three-way local stability characterization (Theorem 3.2), Corollary 3.2, and `nonvacuity_local_stability`.
- [`GlobalStability.lean`](Papers/arxiv_2410_03687/GlobalStability.lean) — Global error-bound stability for sublevel-preserving perturbations (Theorem 3.3, Eqs. (3.11)–(3.13), and `counterexample_thm_3_3_i_empty_sublevel`), exponential counterexample `exp(x) - 1` (Remark 3.2), repaired uniform boundary-zone slope lemma (unnumbered Claim, Eq. (3.24)), three-way global stability equivalence (Theorem 3.4, Eq. (3.23)), Euclidean counterexample `counterexample_claim_3_21_at_tau`, failure of asymptotic qualification Eq. (3.23) for `exp(x) - 1` (Remark 3.3), and `nonvacuity_global_stability`.
- [`HoffmanConstant.lean`](Papers/arxiv_2410_03687/HoffmanConstant.lean) — Semi-infinite linear inequality systems (Eqs. (4.1)–(4.3)), Hoffman's constant `σ(a*, b)` and global error-bound equivalence, active sets `J_{a*, b}(x)`, Danskin's directional-derivative identity, boundary characterizations (Eq. (4.4)), and `counterexample_eq_3_31`.
- [`HoffmanSensitivity.lean`](Papers/arxiv_2410_03687/HoffmanSensitivity.lean) — Banach-space error-bound engine, lower bound Eq. (4.7), repaired primal Hoffman-constant stability characterization for Theorem 4.1 (`hoffmanConst_uniform_bound_iff`, Eqs. (4.5)–(4.6)), and compact feasible-set sufficiency (`hoffmanConst_uniform_bound_of_isCompact_solSet`).
- [`HoffmanExamples.lean`](Papers/arxiv_2410_03687/HoffmanExamples.lean) — Counterexamples `counterexample_thm_4_1_forward`, `counterexample_thm_4_1_reverse_empty_frontier`, and `counterexample_eq_4_8a_infeasible`, planar benchmark Examples 4.1 (Eq. (4.8)) and 4.2 on `EuclideanSpace ℝ (Fin 2)` (including `counterexample_ex42_large_eps`), and `nonvacuity_hoffman_sensitivity`.

## Source-to-Lean Map

| Compiled source (`Perturbation_Version1-1.tex`) | Lean declarations |
| :--- | :--- |
| Preliminaries (Eqs. (2.1)–(2.4), `Lip(φ)`, Section 2) | `erealDirDeriv`, `secant_ereal_mono`, `tendsto_secant_erealDirDeriv`, `subdifferential_and_erealDirDeriv_of_continuousAt`, `subdifferential_and_dirDeriv_of_continuousAt`, `HasDiffLipschitzLT`, `hasDiffLipschitzLT_coe_iff` (`Defs.lean`) |
| Error bound moduli (Eqs. (3.1)–(3.3), Section 3) | `HasGlobalErrorBound`, `globalErrorModulus`, `HasLocalErrorBound`, `localErrorModulus`, `hasGlobalErrorBound_iff_pos_globalErrorModulus`, `hasLocalErrorBound_iff_pos_localErrorModulus`, `nonvacuity_errorBound_and_perturbation_defs` (`Defs.lean`) |
| Theorem 3.1 (Eqs. (3.4)–(3.5)) | `globalErrorModulus_eq`, `globalErrorModulus_eq_biInf_dirDeriv`, `localErrorModulus_eq` (`LocalStability.lean`) |
| Corollary 3.1 (Eq. (3.6)) & Remark 3.1 | `localErrorModulus_ge_abs_minSphereDirDeriv`, `hasLocalErrorBound_of_minSphereDirDeriv_ne_zero`, `dist_zero_subdifferential_ge`, `const_zero_localErrorModulus_and_minSphereDirDeriv` (`LocalStability.lean`) |
| Definition 3.1 (Eq. (3.7)) | `IsEpsPerturbationAt`, `isEpsPerturbationAt_symm` (`Defs.lean`) |
| Theorem 3.2 | `minSphereDirDeriv_ne_zero_tfae`, `minSphereDirDeriv_ne_zero_iff_exists_ptb_le_localErrorModulus`, `minSphereDirDeriv_ne_zero_iff_linearPerturb_le_localErrorModulus`, `nonvacuity_local_stability` (`LocalStability.lean`) |
| Corollary 3.2 | `minSphereDirDeriv_ne_zero_iff_exists_pos_iInf_ptb`, `minSphereDirDeriv_eq_zero_iff_forall_iInf_ptb_eq_zero` (`LocalStability.lean`) |
| Theorem 3.3 (Eqs. (3.11)–(3.13)) | `hasGlobalErrorBound_of_boundary_slope_le_neg`, `globalStability_sublevel_of_boundary_slope`, `boundary_slope_of_globalStability_frontier_zero`, `counterexample_thm_3_3_i_empty_sublevel` (`GlobalStability.lean`) |
| Remark 3.2 | `expMinusOne_boundary_slope_and_not_frontier_stability` (`GlobalStability.lean`) |
| Theorem 3.4 (Eq. (3.23)), unnumbered Claim (Eq. (3.24)) & Remark 3.3 | `exists_eps_minSphereDirDeriv_ge_of_lt_tau`, `globalStability_frontier_zero_tfae`, `counterexample_claim_3_21_at_tau`, `expMinusOne_not_asymptotic_qualification`, `nonvacuity_global_stability` (`GlobalStability.lean`) |
| Semi-infinite setup (Eqs. (4.1)–(4.3)), Danskin & boundary identity (Eq. (4.4)) | `semiInfFun`, `semiInfSolSet`, `hoffmanConst`, `hasGlobalErrorBound_semiInfEReal_iff_pos_hoffmanConst`, `erealDirDeriv_semiInfEReal`, `minSphereDirDeriv_semiInfEReal`, `frontier_semiInfSolSet_eq_zeroSet_of_minimax_pos`, `counterexample_eq_3_31` (`HoffmanConstant.lean`) |
| Theorem 4.1 (Eqs. (4.5)–(4.7)) | `hoffmanConst_ge_iInf_activeMinimax`, `hoffmanConst_uniform_bound_iff`, `hoffmanConst_uniform_bound_of_isCompact_solSet` (`HoffmanSensitivity.lean`); `counterexample_thm_4_1_forward`, `counterexample_thm_4_1_reverse_empty_frontier`, `counterexample_eq_4_8a_infeasible`, `nonvacuity_hoffman_sensitivity` (`HoffmanExamples.lean`) |
| Examples 4.1 (Eq. (4.8)) & 4.2 | `activeZeroFamily_ex41`, `iInf_activeMinimax_ex41`, `ex41_hasGlobalErrorBound`, `ex41_hoffmanConst_uniform_bound`, `semiInfSolSet_ex42`, `activeMinimaxEReal_ex42_zero`, `ex42_not_minimax_condition`, `semiInfFun_ex42_perturbed`, `semiInfSolSet_ex42_perturbed`, `ex42_perturbed_ratio_of_le_one`, `ex42_not_hoffmanConst_uniform_bound`, `counterexample_ex42_large_eps` (`HoffmanExamples.lean`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2410_03687
lake exe axioms --module Papers.arxiv_2410_03687
```

## Formalization Notes

All equation, theorem, corollary, remark, and example numbers below refer to the compiled LaTeX numbering of `Perturbation_Version1-1.tex` (`arXiv:2410.03687v1`).

### 1. Intermediate Claim (Eq. (3.24)) inside the Proof of Theorem 3.4

* **Compiled statement (Eq. (3.24))**: Inside the proof of `(i) ⇒ (ii)` of Theorem 3.4, the unnumbered intermediate claim asserts that there exists `ε₀ > 0` such that
  `inf { |inf_{‖h‖ = 1} d^+ f(z₀, h)| : z₀ ∈ X, f(z₀) ≥ -ε₀ ‖z₀ - x₀‖ } ≥ τ`
  holds at the exact same threshold `τ` appearing in Eq. (3.13) and Eq. (3.23) (and the contradiction step in the proof writes strict `>` in `liminf |inf d^+ f(z_k, h)| > τ`).
* **Counterexample**: `Papers.arxiv_2410_03687.counterexample_claim_3_21_at_tau` (`GlobalStability.lean`). On `X = EuclideanSpace ℝ (Fin 2)` with `f(x) = (‖x‖² - 1) / 2 ∈ Γ₀(X)`, we have `S_f = closedBall 0 1`, `bdry(S_f) = sphere 0 1 = f⁻¹(0)`, and `|inf_{‖h‖ = 1} d^+ f(x, h)| = ‖x‖`, so both Eq. (3.13) and Eq. (3.23) hold with `τ = 1`. However, for every `ε₀ > 0`, choosing `t = min (1 / 2) ε₀`, `x₀ = (1, 0) ∈ bdry(S_f)`, and `z₀ = (1 - t², t)` gives `‖z₀‖² = 1 - t² + t⁴ < 1`, `‖z₀ - x₀‖ ≥ t`, and `f(z₀) = (-t² + t⁴)/2 ≥ -ε₀ ‖z₀ - x₀‖`, while `|inf_{‖h‖ = 1} d^+ f(z₀, h)| = ‖z₀‖ < 1 = τ`.
* **Repaired formulation**: `Papers.arxiv_2410_03687.exists_eps_minSphereDirDeriv_ge_of_lt_tau` (`GlobalStability.lean`). Replacing `τ` in the conclusion of Eq. (3.24) by any `τ' < τ` yields a valid uniform slope bound, and applying it with `τ' = τ / 2` completes the proof of Theorem 3.4 (`Papers.arxiv_2410_03687.globalStability_frontier_zero_tfae`) without modifying the theorem statement.

### 2. Boundary Characterization Eq. (4.4)

* **Compiled statement (Eq. (4.4))**: Section 4 states that continuity of `f_{a*, b}` implies `bdry(S_{a*, b}) = f_{a*, b}⁻¹(0)`.
* **Counterexample**: `Papers.arxiv_2410_03687.counterexample_eq_3_31` (`HoffmanConstant.lean`). On `X = ℝ` with compact index space `T = [0, 1]`, `a*(t) = t • id`, and `b(t) = 0`, we have `f_{a*, b}(x) = max(0, x)` and `S_{a*, b} = (-∞, 0]` (nonempty and proper). Here `bdry(S_{a*, b}) = {0}` whereas `f_{a*, b}⁻¹(0) = (-∞, 0]`, because `0 = a*(0) ∈ a*(J_{a*, b}(x))` for `x < 0`.
* **Repaired formulation**: `Papers.arxiv_2410_03687.frontier_semiInfSolSet_subset_zeroSet` establishes the unconditional inclusion `bdry(S_{a*, b}) ⊆ f_{a*, b}⁻¹(0)`. Equality holds whenever every zero-level active index set contains a nonzero dual functional (`Papers.arxiv_2410_03687.frontier_semiInfSolSet_eq_zeroSet_of_active_ne_zero`), and in particular automatically under condition Eq. (4.5) on nontrivial normed spaces (`Papers.arxiv_2410_03687.frontier_semiInfSolSet_eq_zeroSet_of_minimax_pos`).

### 3. Forward Direction of Theorem 4.1

* **Compiled statement (Theorem 4.1)**: Theorem 4.1 asserts that condition Eq. (4.5) alone is equivalent to uniform boundedness below of Hoffman's constants `σ(ã*, b̃) ≥ c` under the rank-one perturbations Eq. (4.6). In the proof, the authors invoke Theorem 3.4 and state that it suffices to check Eq. (3.23), yet only verify the boundary bound at points `x ∈ bdry(S_{a*, b})` (moreover, the final display writes `inf_{‖h‖ = 1} d^+ f_{a*, b}(x, h) ≥ τ` rather than `|inf_{‖h‖ = 1} d^+ f_{a*, b}(x, h)| ≥ τ` or `≤ -τ`). On unbounded feasible sets, Eq. (4.5) at boundary points does not prevent interior sequences `(z_k, x_k) ∈ int(S_{a*, b}) × bdry(S_{a*, b})` with `(f(z_k) - f(x_k)) / ‖z_k - x_k‖ → 0` from having vanishing minimax slope.
* **Counterexample**: `Papers.arxiv_2410_03687.counterexample_thm_4_1_forward` (`HoffmanExamples.lean`). On `X = ℝ` with `T = [0, 1]`, `a*(t) = t • id`, and `b(t) = 1 - t`, we have `f_{a*, b}(x) = max(-1, x)` and `S_{a*, b} = (-∞, 0]`. Both Eq. (4.4) (`bdry(S_{a*, b}) = {0} = f_{a*, b}⁻¹(0)`) and Eq. (4.5) hold with `τ = 1`. Yet for any `c, ε > 0`, taking small `δ > 0` and `u* = -δ • id` gives perturbed Hoffman constant `σ(ã*, b̃) ≤ r = ε δ < c`.
* **Repaired formulations**:
  1. `Papers.arxiv_2410_03687.hoffmanConst_uniform_bound_iff` (`HoffmanSensitivity.lean`) restores the full equivalence on Banach spaces by adding the asymptotic qualification condition Eq. (3.23) alongside Eq. (4.5).
  2. `Papers.arxiv_2410_03687.hoffmanConst_uniform_bound_of_isCompact_solSet` (`HoffmanSensitivity.lean`) proves that Eq. (4.5) alone suffices and is equivalent to Eq. (4.6) whenever `S_{a*, b}` is compact (which applies directly to Example 4.1).

### 4. Distance Formula Range in Example 4.2

* **Compiled statement**: Example 4.2 considers `X = ℝ²`, `T = {1, 2}`, `a*(1) = (1, 1)`, `a*(2) = (-1, -1)`, `b = 0`, and for arbitrary `ε > 0` defines `u_ε* = (0, ε)`, `u_ε = (-ε, ε)`, stating that `f_{a_ε*, b_ε}(u_ε) / d(u_ε, S(a_ε*, b_ε)) = ε² / (√2 ε) = ε / √2` for any `ε > 0`.
* **Counterexample**: `Papers.arxiv_2410_03687.counterexample_ex42_large_eps` (`HoffmanExamples.lean`). For `ε > 1`, the perturbed cone `S(a_ε*, b_ε)` opens past the negative vertical axis, so the nearest feasible point to `u_ε = (-ε, ε)` is no longer the origin `(0, 0)` at distance `√2 ε`: at `ε = 4`, the feasible point `(-4, -4/3)` lies at distance `16/3 < 4√2` from `u_4 = (-4, 4)`, refuting both `d(u_4, S(a_4*, b_4)) = 4√2` and `f_{a_4*, b_4}(u_4) / d(u_4, S(a_4*, b_4)) = 4 / √2`.
* **Preserved conclusion and sharp range**: `Papers.arxiv_2410_03687.ex42_perturbed_ratio_of_le_one` (`HoffmanExamples.lean`) verifies the exact ratio `ε / √2` whenever `0 < ε ≤ 1`, and `Papers.arxiv_2410_03687.ex42_not_hoffmanConst_uniform_bound` confirms unconditionally that Hoffman's constant is not uniformly bounded below under perturbations.

### 5. Standing Nonemptiness Assumptions and Typographical Conventions

* **Theorem 3.3(i) (`S_f` nonempty)**: `Papers.arxiv_2410_03687.globalStability_sublevel_of_boundary_slope` states `(sublevelZero f).Nonempty` explicitly. When `S_f = ∅` (`f ≡ 1` on `ℝ`), `bdry(S_f) = ∅` makes Eq. (3.13) vacuous while `g = f` gives `Er(g) = 0`, as verified in `Papers.arxiv_2410_03687.counterexample_thm_3_3_i_empty_sublevel` (`GlobalStability.lean`).
* **Inequality Eq. (4.7) (`S_{a*, b}` nonempty)**: `Papers.arxiv_2410_03687.hoffmanConst_ge_iInf_activeMinimax` states `(semiInfSolSet aStar b).Nonempty` explicitly; `Papers.arxiv_2410_03687.counterexample_eq_4_8a_infeasible` (`HoffmanExamples.lean`) verifies that when `S_{a*, b} = ∅`, `σ(a*, b) = 0` while `activeZeroFamily = ∅` has infimum `+∞`.
* **Theorem 4.1 (`bdry(S_{a*, b})` nonempty)**: `Papers.arxiv_2410_03687.hoffmanConst_uniform_bound_iff` states `(frontier (semiInfSolSet aStar b)).Nonempty` explicitly; `Papers.arxiv_2410_03687.counterexample_thm_4_1_reverse_empty_frontier` (`HoffmanExamples.lean`) verifies that when `a* = 0, b = 0` on `ℝ` (`S_{a*, b} = ℝ`, `bdry(S_{a*, b}) = ∅`), Eq. (4.6) holds vacuously while `activeZeroFamily = {T}` has minimax value `0`, violating Eq. (4.5).
* **Notation in Theorem 3.4(ii)–(iii)**: `\Gamma(X)` (undefined in Section 2) denotes `\Gamma_0(X)` (`VariationalAnalysis.InGamma0`), matching Theorem 3.3 and the proof of Theorem 3.4.
* **Extended-real perturbation conventions (Definition 3.1, Theorem 3.2, Theorem 3.3, Theorem 3.4)**: In Definition 3.1 (Eq. (3.7)), `IsEpsPerturbationAt` formalizes `g(x̄) < +∞` and interprets `f(x) - g(x)` via `erealDiff` (canceling identical `+∞` values). In Theorems 3.3 and 3.4, `Lip(f - g) < ε` for extended-real-valued functions is formalized via `HasDiffLipschitzLT`, and the quantifier scope for `u* ∈ B_{X*}` in Theorem 3.2(iii) and Theorem 3.4(iii) is placed outside the perturbation definition.

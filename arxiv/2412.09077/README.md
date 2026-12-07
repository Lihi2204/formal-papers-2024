# A Symplectic Discretization Based Proximal Point Algorithm for Convex Minimization (`arXiv:2412.09077v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ya-xiang Yuan and Yi Zhang, *"A Symplectic Discretization Based Proximal Point Algorithm for Convex Minimization"*, `arXiv:2412.09077v1`, using the Lean 4 `module` system (`v4.36.0`).

## Formalization Notes

All entries below apply to the compiled source `Manuscript.tex` (`arXiv:2412.09077v1`). Every statement discrepancy is accompanied by a compiling counterexample (or discrepancy proof) on genuine `Mathlib`/`TauCeti` carriers satisfying all stated assumptions, together with the amended theorem in `Papers.arxiv_2412_09077`.

### Verified Statement Discrepancies

#### 1. Missing `L⁻¹` subscript in continuous gradient-norm integral bound (Eq. (12))
- **Source location**: Section 2, Theorem 1, Eq. (12).
- **Note**: The theorem statement displays the unweighted norm squared `‖∇ f(X(t))‖²` in Eq. (12), whereas Eq. (14) in the proof bounds `‖∇ f(X(t))‖_{L⁻¹}²`.
- **Counterexample**: `Papers.arxiv_2412_09077.counterexample_continuous_integral_unweighted_norm` ([ContinuousRate.lean](Papers/arxiv_2412_09077/ContinuousRate.lean)): on `H = ℝ` with `L = 8 I`, `f(x) = 4 x²`, `x₀ = 1`, `a_t = b_t = c_t = 1`, and `X(t) = Z(t) = exp(-t)`, all hypotheses hold while `∫₀^∞ a_t c_t ‖∇ f(X(t))‖² dt = 32 > 8 = A₀ (f(x₀) - f*) + (1/2) dist_L(x₀, Ω)²`.
- **Formalized statement**: `integrableOn_and_integral_normL_grad_sq_le` (using `normL (posDefInv L hL) (gradient f (X t)) ^ 2`) and `integral_norm_grad_sq_le_of_id` (when `L = id`).

#### 2. Omitted lower bound `c_t ≥ γ₁ a_t` in continuous `o(1 / A_t)` rate (Theorem 2)
- **Source location**: Section 2, Theorem 2.
- **Note**: The proof jumps from `a_t (f(X(t)) - f*) ∈ L¹([0, ∞))` to `lim_{t → ∞} a_t (f(X(t)) - f*) = 0` without controlling the derivative of `a_t (f(X(t)) - f*)` or bounding `c_t` below in terms of `a_t`.
- **Counterexample**: `Papers.arxiv_2412_09077.counterexample_thm2_omitted_c_lower_bound` ([ContinuousCounterexample.lean](Papers/arxiv_2412_09077/ContinuousCounterexample.lean)): on `H = ℝ`, `L = id`, `f(x) = x² / 2`, `x₀ = 1`, `a_t = 2 exp t`, `b_t = 1 / 2` (`A_t = exp t`), and an explicit continuous positive coefficient `c_t ≥ 1 / 4`, all stated hypotheses of Theorem 2 hold while `A_t (f(X(t)) - f*)` repeatedly attains `r_∞² / 2 > 0` at arbitrarily large times and fails to converge to `0`.
- **Formalized statement**: `continuous_tendsto_zero_of_linear_growth` ([ContinuousLittleOLinear.lean](Papers/arxiv_2412_09077/ContinuousLittleOLinear.lean)), adding `∃ γ₁ > 0, ∀ t ≥ t₀, γ₁ * a t ≤ c t`.

#### 3. Parameter interval in Lemma 1 and global supremum in Assumption 2 (inherited by Lemma 1 and Theorem 3)
- **Source location**: Section 2, Assumption 2 and Lemma 1 (with Assumption 2 also invoked as a hypothesis of Theorem 3).
- **Discrepancy (a) (`α > 1` in Lemma 1 when `sup c'/a < 0`)**: Choosing `α ∈ (0, (1 - d) / (1 + sup_{t>0} c'_t / a_t))` allows `α ≥ 1` whenever `sup_{t>0} c'_t / a_t < 0`, violating the condition `α < 1` used for nonnegativity of `E_α` in the proof of Lemma 1.
  - **Counterexample**: `Papers.arxiv_2412_09077.counterexample_continuousLyapunovAlpha_neg` ([ContinuousLyapunovAlpha.lean](Papers/arxiv_2412_09077/ContinuousLyapunovAlpha.lean)): explicit 1D trajectory with `M = sup c'/a = -1/2 < 0`, `d = 1/20`, and `α = 3/2 ∈ (0, 19/10)` satisfies all stated hypotheses of Lemma 1 while `E_{3/2}(0) = -7 / 162 < 0`.
- **Discrepancy (b) (Global `sup_{t>0} c'_t / a_t < ∞` in Assumption 2 fails for polynomial schedules `p > 1`)**: For `a_t = c_t = p t^{p-1}` (Example 3), `c'_t / a_t = (p - 1) / t` blows up as `t → 0⁺`, so Assumption 2 (and hence Lemma 1 and Theorem 3 as literally stated) does not hold globally on `(0, ∞)`.
  - **Witness**: `Papers.arxiv_2412_09077.counterexample_polyODEC_deriv_div_a_unbounded` ([ContinuousLyapunovAlpha.lean](Papers/arxiv_2412_09077/ContinuousLyapunovAlpha.lean)) proves `¬ BddAbove ((fun t ↦ deriv (polyODEC p) t / polyODEA p t) '' Ioi 0)` for `p > 1`, whereas an upper bound holds on every `[t₁, ∞)` with `t₁ > 0`.
- **Amended theorems**: `antitoneOn_continuousLyapunovAlpha`, `bounded_normL_X_sub_sq`, `integrableOn_b_mul_normL_deriv_X_sq` ([ContinuousLyapunovAlpha.lean](Papers/arxiv_2412_09077/ContinuousLyapunovAlpha.lean)), and `continuous_tendsto_zero_of_sublinear_b` ([ContinuousLittleOSublinear.lean](Papers/arxiv_2412_09077/ContinuousLittleOSublinear.lean)), formulated with `c'_t ≤ M a_t` on `[t₁, ∞)` for some `t₁ > 0` and `0 < α`, `α * (1 + max 0 M) ≤ 1 - d`.

#### 4. Missing `L⁻¹` subscript in discrete subgradient-norm sum bound (Eq. (21))
- **Source location**: Section 3, Theorem 4, Eq. (21).
- **Note**: Eq. (21) displays `‖∇̃f(x_{k+1})‖²` instead of `‖∇̃f(x_{k+1})‖_{L⁻¹}²` from Eq. (23) in the proof.
- **Counterexample**: `Papers.arxiv_2412_09077.counterexample_sppa_tsum_unweighted_norm` ([DiscreteSPPA.lean](Papers/arxiv_2412_09077/DiscreteSPPA.lean)): on `H = ℝ`, `L = 8 I`, `f(x) = 4 x²`, `x₀ = 1`, `a_k = c_k = 1`, `b₀ = 0`, and `b_k = 1` for `k ≥ 1`, all hypotheses hold while `∑ (a_k c_k - a_k²/2) ‖∇̃f(x_{k+1})‖² ≥ 8 > 4 = A₀ (f(x₀) - f*) + (1/2) dist_L(x₀, Ω)²` (already at `k = 0`, `8 > 4`).
- **Formalized statement**: `summable_and_tsum_sppa_subgrad_normL_sq_le` (and `L = id` case `summable_and_tsum_sppa_subgrad_norm_sq_le_id`).

#### 5. Omitted condition `c_k ≥ a_k / 2` in discrete linear-growth `o(1 / A_k)` theorem (Theorem 5)
- **Source location**: Section 3, Theorem 5.
- **Note**: The explicit hypothesis bullets omit `c_k ≥ a_k / 2` from Eq. (18), even though the proof invokes Eq. (20).
- **Counterexample**: `Papers.arxiv_2412_09077.counterexample_sppa_littleO_without_c_ge_half_a` ([DiscreteLittleO.lean](Papers/arxiv_2412_09077/DiscreteLittleO.lean)): on `H = ℝ`, `L = id`, `f(x) = x² / 2`, `x₀ = 1`, `a_k = 10`, `b_k = 1`, `c_k = 1`, `A_k = 10`, `d = 1 / 2`, `γ = 1`, all bullet hypotheses hold while `A_k (f(x_k) - f*) ≥ 20 / 9` for all `k ≥ 1`.
- **Formalized statement**: `sppa_tendsto_zero_of_linear_growth` ([DiscreteLittleO.lean](Papers/arxiv_2412_09077/DiscreteLittleO.lean)), including `∀ k, a k / 2 ≤ c k`.

#### 6. Factor-of-`1/2` discrepancy in constant-ratio SPPA schedule (Example 6)
- **Source location**: Section 3, Example 6.
- **Note**: Example 6 defines `A_k = c k (k + r) / (2 r²)` alongside `a_k = c (k + r) / r` and `b_k = k / r`, whereas `a_k b_k = c k (k + r) / r²` (matching the subsequent display `A_{k+1} - A_k = c(2k + r + 1) / r²`).
- **Discrepancy theorem**: `Papers.arxiv_2412_09077.constStepBigA_discrepancy` ([DiscreteSchedules.lean](Papers/arxiv_2412_09077/DiscreteSchedules.lean)) verifies `constStepA c r k * constStepB r k = 2 * (c * k * (k + r) / (2 * r ^ 2)) ≠ c * k * (k + r) / (2 * r ^ 2)` for `c > 0`, `r > 0`, `k ≥ 1`.
- **Amended formalization**: `constStepBigA`, `constStep_rate_bound`, and `constStep_tendsto_zero_sq` use `A_k = a_k b_k = c k (k + r) / r²`.

#### 7. `dist_{L⁻¹}(x₀, Ω)` vs. `dist_{L⁻¹}(λ₀, Ω)` and `k ≥ 1` in Section 4, Corollary 1
- **Source location**: Section 4, Corollary 1.
- **Note**: Both displayed inequalities write `dist_{L⁻¹}(x₀, Ω)²` instead of `dist_{L⁻¹}(λ₀, Ω)²`, and the first bound is written for `k` without requiring `k ≥ 1` (since `A₀ = 0` when `b₀ = 0`) or `(⨅ x, L(x, λ₀)) ≠ ⊥` when `A₀ ≠ 0`. Note that Algorithm 3 initializes `λ₀` (not `x₀`), and `x ∈ H` while `Ω ⊆ H'`, so `x₀ - λ*` is not even type-compatible in general.
- **Counterexample**: `Papers.arxiv_2412_09077.counterexample_salm_dist_x0_vs_lam0` ([SALMExamples.lean](Papers/arxiv_2412_09077/SALMExamples.lean)): for `H = H' = ℝ`, `L = id`, `φ(x, u) = x² / 2` if `x = u` else `⊤`, `a_k = 1`, `b₀ = 0`, `b_k = 1` (`k ≥ 1`), `c_k = 1`, `λ₀ = 2`, saddle point `(0, 0)` with `Ω = {0}`, and `x₀ = 0 ∈ Ω`, both literal inequalities fail (`L(0,0) - L(x₁, λ₁) = 1/2 > 0` and `(a₀ c₀ - a₀²/2) ‖u₁‖_L² = 1/2 > 0`).
- **Amended theorems**: `salm_rate_bound`, `salm_rate_bound_of_A_zero`, `summable_and_tsum_salm_normL_sq_le`, and `summable_and_tsum_salm_normL_sq_le_of_A_zero` ([SymplecticALM.lean](Papers/arxiv_2412_09077/SymplecticALM.lean)).

### Minor Typographical & Formalization Notes

- **Section 1.2 & Algorithm 2**: The summary paragraph after Algorithm 2 prints `c_k ≥ c_k / 2` in place of `c_k ≥ a_k / 2`, and step `k = 0` of Algorithm 2 divides by `c₀`, so well-posedness requires `c₀ > 0` (`IsSPPAParamSeq` requires `0 < c k` for all `k` and `0 < a k, 0 < b k` for `k ≥ 1`).
- **Section 2, Examples 3 and 4**: Example 3 prints `b̃_t = d b̃_t` for `b̃_t = d b_t`; Example 4 restricts to `λ > 1`, whereas the exponential rate holds for all `λ > 0` (`continuous_tendsto_zero_exponential`).
- **Section 3, Example 5 (APPA embedding) & Theorem 6 proof (Eq. (24))**: Example 5 prints `a_k ≤ c_k / 2` and omits a factor of `2` in the denominator of `c_k` (the derivation establishes `a_k ≤ c_k`, and `appaSppa_half_a_le_c` proves `a_k / 2 ≤ c_k`); Eq. (24) in the proof of Theorem 6 prints `A_t + α c_t` for `A_k + α c_k`.
- **Section 4, dual SPPA derivation (Eqs. (31) and (33))**: Prints `x_k` and `x̃_{k+1}` in place of `λ_k` and `λ̃_{k+1}` in the dual variable updates.
- **Appendix A (Lemmas 3, 4, and 5)**: Formalized in [Auxiliary.lean](Papers/arxiv_2412_09077/Auxiliary.lean) in generalized form (arbitrary `ε : ℝ`, normed-space differentiability with `L¹` remainder, and `a > 0` deriving boundedness rather than assuming it).

## Source & Attribution

- **Title**: *A Symplectic Discretization Based Proximal Point Algorithm for Convex Minimization*
- **Author(s)**: Ya-xiang Yuan, Yi Zhang
- **Copyright**: Copyright © 2024 Ya-xiang Yuan, Yi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.09077 (`arXiv:2412.09077`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Target source**: `Manuscript.tex` (`arXiv:2412.09077v1`, compiled body lines 1–835 through `\end{document}`).
- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2412_09077`.
- **Canonical carriers & library reuse**:
  - Hilbert spaces and Euclidean examples use Mathlib's `InnerProductSpace ℝ H` and `EuclideanSpace ℝ (Fin 2)` (`Mathlib.Analysis.InnerProductSpace.PiL2`, `Positive`, `gradient`, `ContDiff ℝ 1`).
  - Extended-real convex analysis, subdifferentials, Fenchel conjugates, and proximal resolvents build directly on `TauCeti.IsProper`, `TauCeti.subdifferential`, `TauCeti.fenchelConjugate`, `TauCeti.moreauYosidaResolvent`, `CFC.sqrt`, `TauCeti.Analysis.InnerProductSpace.Coercive`, and `TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun`.
  - Quasi-Fejér convergence, Kronecker's integral lemma, Moreau decomposition, and smooth convex gradient inequalities reuse `PaperLib.Analysis.ODE.QuasiFejer`, `PaperLib.Analysis.SpecificLimits.IntegralKronecker`, `PaperLib.Analysis.Variational.MoreauDecomposition`, and `PaperLib.Analysis.Optimization.ConvexGradient`.
  - Preconditioners `L : H →L[ℝ] H` are modeled via `IsPosDefOp L` (symmetric and uniformly coercive), reducing `precondProx` directly to `TauCeti.moreauYosidaResolvent` via `CFC.sqrt L` on any complete real Hilbert space.
- **Formalization notes & formalization repairs**: Several displayed inequalities and hypothesis lists in `arXiv:2412.09077v1` contain missing preconditioner subscripts, omitted side conditions, or parameter discrepancies; each is shown not to hold as stated via counterexample and proved in amended form (see `## Formalization Notes`).

## Module Architecture

Umbrella import: [Papers/arxiv_2412_09077.lean](Papers/arxiv_2412_09077/) (`Papers.arxiv_2412_09077`).

1. **Appendix A & Lyapunov/Asymptotic Helpers**
   - [Auxiliary.lean](Papers/arxiv_2412_09077/Auxiliary.lean): locally absolutely continuous quasi-Fejér limits (Lemma 3), continuous/perturbed Euler asymptotic limits (Lemma 4), discrete Euler limits (Lemma 5), and Lyapunov dissipation/telescoping lemmas.
2. **Preconditioned Hilbert Geometry, Proximal Operators & Algorithms (Sec. 1)**
   - [PosDefOps.lean](Papers/arxiv_2412_09077/PosDefOps.lean): `IsPosDefOp`, `innerL`, `normL`, `distL`, invertibility (`posDefInv`), and dual Cauchy–Schwarz.
   - [PrecondProx.lean](Papers/arxiv_2412_09077/PrecondProx.lean): `minimizerSet`, `minValue`, `IsClosedProperConvex`, `precondProx`, subdifferential/Moreau–Yosida characterization, and 2D non-scalar operator witnesses (`diagPosDefOp2`, `rankOnePosSemidefOp2`).
   - [Algorithms.lean](Papers/arxiv_2412_09077/Algorithms.lean): `ppaSeq`, Güler's APPA (`gulerState`/`gulerX`/`gulerV`/`gulerA`), `IsSymplecticODESol`, SPPA (`sppaState`/`sppaX`/`sppaZ`/`sppaXtilde`/`sppaSubgrad`), and smooth/nonsmooth equivalence (`IsSmoothSPPASeq`).
   - [SymplecticEuler.lean](Papers/arxiv_2412_09077/SymplecticEuler.lean): Symplectic, explicit, and implicit Euler methods (Eqs. (5)–(6)) and Figure 1 harmonic oscillator invariants.
3. **Continuous-Time Symplectic ODE Rates & Counterexample (Sec. 2)**
   - [ContinuousLyapunov.lean](Papers/arxiv_2412_09077/ContinuousLyapunov.lean): `realMinimizerSet`, `realMinValue`, `continuousLyapunov`, derivative, and measurability estimates.
   - [ContinuousRate.lean](Papers/arxiv_2412_09077/ContinuousRate.lean): Theorem 1, repaired `L⁻¹`-weighted integral bound, and unweighted-norm counterexample.
   - [ContinuousSchedules.lean](Papers/arxiv_2412_09077/ContinuousSchedules.lean): Polynomial (Example 1) and exponential (Example 2) $O(1/A_t)$ rates and 2D witnesses.
   - [ContinuousLittleOLinear.lean](Papers/arxiv_2412_09077/ContinuousLittleOLinear.lean): Amended Theorem 2, `continuous_tendsto_zero_of_linear_growth`.
   - [ContinuousLyapunovAlpha.lean](Papers/arxiv_2412_09077/ContinuousLyapunovAlpha.lean): Amended Lemma 1 and boundary counterexamples for `α > 1` and polynomial blow-up near `t = 0`.
   - [ContinuousLittleOSublinear.lean](Papers/arxiv_2412_09077/ContinuousLittleOSublinear.lean): Amended Theorem 3 (`continuous_tendsto_zero_of_sublinear_b`), polynomial & exponential $o(1/A_t)$ examples (Examples 3–4), and 2D witness.
   - [CounterexampleRampODE.lean](Papers/arxiv_2412_09077/CounterexampleRampODE.lean), [CounterexampleBounds.lean](Papers/arxiv_2412_09077/CounterexampleBounds.lean), [ContinuousCounterexample.lean](Papers/arxiv_2412_09077/ContinuousCounterexample.lean): Picard–Lindelöf construction, Gronwall/phase estimates, and `counterexample_thm2_omitted_c_lower_bound`.
4. **Discrete-Time Convergence Rates for PPA, APPA & SPPA (Sec. 1.1 & Sec. 3)**
   - [ExistingPPARates.lean](Papers/arxiv_2412_09077/ExistingPPARates.lean): $O(1/\sum \rho_i)$ rate for PPA (`ppaSeq_rate_bound`) and $O(1/(A(\sum \sqrt{\rho_i})^2))$ rate for Güler's APPA (`gulerX_rate_bound`).
   - [DiscreteSPPA.lean](Papers/arxiv_2412_09077/DiscreteSPPA.lean): `IsSPPAParamSeq`, `discreteLyapunov`, Theorem 4, and unweighted-norm counterexample.
   - [DiscreteAPPAEmbedding.lean](Papers/arxiv_2412_09077/DiscreteAPPAEmbedding.lean): Embedding APPA into SPPA (Example 5) and strict rate improvement (`sppa_appa_rate_le_guler`, `sppa_appa_rate_lt_guler`).
   - [DiscreteLittleO.lean](Papers/arxiv_2412_09077/DiscreteLittleO.lean): Amended Theorem 5 (plus counterexample) and Theorem 6.
   - [DiscreteSchedules.lean](Papers/arxiv_2412_09077/DiscreteSchedules.lean): Constant-ratio (Example 6, with factor-of-2 discrepancy), rising-factorial (Example 7), and exponential (Example 8) SPPA schedules, plus 2D nonsmooth witness `nonsmoothEuclideanNorm_sppa_witness`.
5. **Symplectic Augmented Lagrangian Method (Sec. 4)**
   - [SALMDual.lean](Papers/arxiv_2412_09077/SALMDual.lean): Perturbation Lagrangian `salmLagrangian`, dual objective `salmDualObj`, `IsClosedProperConvexProd`, and dual proximal subproblem equivalence.
   - [SymplecticALM.lean](Papers/arxiv_2412_09077/SymplecticALM.lean): Algorithm 3 (`IsSALMSeq`), Lemma 2 (`salm_lagrangian_eq_of_isSALMSeq`), `salm_eq_sppa`, and repaired Corollary 1 (`salm_rate_bound`, `salm_rate_bound_of_A_zero`, `summable_and_tsum_salm_normL_sq_le`, `summable_and_tsum_salm_normL_sq_le_of_A_zero`).
   - [SALMExamples.lean](Papers/arxiv_2412_09077/SALMExamples.lean): Counterexample `counterexample_salm_dist_x0_vs_lam0`, linear equality constraints (Example 9, Eq. (38)), and 2D non-scalar witness `salm_linearConstraint_witness_2d`.

## Source-to-Lean Correspondence

| Source Reference (`Manuscript.tex`) | Formalized Declarations (`Papers.arxiv_2412_09077.*`) | Module |
|:--- |:--- |:--- |
| Sec. 1.1, Eqs. (1)–(2) | `IsPosDefOp`, `precondProx`, `ppaSeq_rate_bound`, `ppaSeq_id_rate_bound` | `PosDefOps`, `PrecondProx`, `ExistingPPARates` |
| Sec. 1.1, Algorithm 1, Eq. (3) | `gulerState`, `gulerX`, `gulerX_rate_bound` | `Algorithms`, `ExistingPPARates` |
| Sec. 1.2, Eq. (4) | `IsSymplecticODESol` | `Algorithms` |
| Sec. 1.2, Eqs. (5)–(6), Fig. 1 | `IsSymplecticEuler*`, `harmonicOscHam`, `harmonicSympSeq_invariant`, `harmonicExplicitEuler_norm_sq`, `harmonicImplicitEuler_norm_sq` | `SymplecticEuler` |
| Sec. 1.2, Eq. (7), Algorithm 2 | `sppaX`, `sppaZ`, `sppaXtilde`, `IsSmoothSPPASeq`, `isSmoothSPPASeq_sppa`, `eq_sppa_of_isSmoothSPPASeq` | `Algorithms` |
| Sec. 2, Eq. (8), Theorem 1 (Eqs. (9)–(12)) | `continuousLyapunov`, `antitoneOn_continuousLyapunov`, `continuous_rate_bound`, `integrableOn_and_integral_inner_grad_le`, `integrableOn_and_integral_normL_grad_sq_le` | `ContinuousLyapunov`, `ContinuousRate` |
| Sec. 2, Examples 1–2 | `continuous_rate_bound_polynomial`, `continuous_rate_bound_exponential` | `ContinuousSchedules` |
| Sec. 2, Assumption 1, Theorem 2 | `continuous_tendsto_zero_of_linear_growth`, `counterexample_thm2_omitted_c_lower_bound` | `ContinuousLittleOLinear`, `ContinuousCounterexample` |
| Sec. 2, Assumption 2, Lemma 1 (Eqs. (15)–(16)) | `continuousAuxG`, `continuousLyapunovAlpha`, `antitoneOn_continuousLyapunovAlpha`, `bounded_normL_X_sub_sq`, `integrableOn_b_mul_normL_deriv_X_sq` | `ContinuousLyapunovAlpha` |
| Sec. 2, Theorem 3 & Examples 3–4 | `continuous_tendsto_zero_of_sublinear_b`, `continuous_tendsto_zero_polynomial`, `continuous_tendsto_zero_exponential` | `ContinuousLittleOSublinear` |
| Sec. 3, Eq. (17), Theorem 4 (Eqs. (18)–(21)) | `discreteLyapunov`, `antitone_discreteLyapunov`, `sppa_rate_bound`, `summable_and_tsum_sppa_inner_le`, `summable_and_tsum_sppa_subgrad_normL_sq_le` | `DiscreteSPPA` |
| Sec. 3, Example 5 (APPA embedding) | `appaSppaA`/`B`/`C`, `sppa_appa_rate_bound`, `sppa_appa_rate_le_guler`, `sppa_appa_rate_lt_guler` | `DiscreteAPPAEmbedding` |
| Sec. 3, Theorems 5–6 | `sppa_tendsto_zero_of_linear_growth`, `counterexample_sppa_littleO_without_c_ge_half_a`, `sppa_tendsto_zero_of_sublinear_b` | `DiscreteLittleO` |
| Sec. 3, Examples 6–8 (constant-ratio, rising-factorial, exponential) | `constStep_rate_bound`, `constStep_tendsto_zero_sq`, `risingFact_rate_bound`, `risingFact_tendsto_zero`, `expStep_rate_bound`, `expStep_tendsto_zero` | `DiscreteSchedules` |
| Sec. 4, Eqs. (P_u), (30), (LD), (31)–(37), Algorithm 3 | `salmLagrangian`, `salmDualObj`, `IsSALMSeq`, `salm_eq_sppa` | `SALMDual`, `SymplecticALM` |
| Sec. 4, Example 9, Eq. (38) | `linearConstraintPerturb`, `salmLagrangian_linearConstraintPerturb`, `isMinOn_salmSubproblemObj_linearConstraintPerturb_iff` | `SALMExamples` |
| Sec. 4, Lemma 2 & Corollary 1 | `salm_lagrangian_eq_of_isSALMSeq`, `salm_rate_bound`, `salm_rate_bound_of_A_zero`, `summable_and_tsum_salm_normL_sq_le`, `summable_and_tsum_salm_normL_sq_le_of_A_zero` | `SymplecticALM` |
| App. A, Lemma 3 | `exists_tendsto_of_locallyAC_ae_deriv_le`, `tendsto_zero_of_hasDerivAt_integrableOn_Ioi` | `Auxiliary` |
| App. A, Lemmas 4–5 | `tendsto_of_tendsto_add_div_smul_deriv`, `tendsto_of_add_div_smul_deriv_eq_add_integrable`, `tendsto_of_tendsto_add_div_sub_succ` | `Auxiliary` |

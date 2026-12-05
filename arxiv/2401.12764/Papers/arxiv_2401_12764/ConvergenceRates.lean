module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh T. Doan, "Fast Nonlinear
   Two-Time-Scale Stochastic Approximation: Achieving $O(1/k)$ Finite-Sample Complexity",
   arXiv:2401.12764, https://arxiv.org/abs/2401.12764. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12764.OneStepBounds
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Finite-Time Convergence Rates for Fast Two-Time-Scale Stochastic Approximation

This module establishes adaptedness and `L²` propagation for the fast two-time-scale stochastic
approximation iterates, proves the one-step Lyapunov contraction in conditional and unconditional
expectation (`thm:rate`), derives the explicit `O(1/k)` finite-time bound under the harmonic
step-size schedule (`lem:rate:Ineq`), and deduces `O(1/k)` mean-squared error convergence for both
iterates `x_k → xStar` and `y_k → yStar` for Thinh T. Doan's `arXiv:2401.12764` (2024).

All theorems are proved on a general real Hilbert space `E` under martingale-difference `L²`
noise (`MeasureTheory.IsMartingaleDifference`) and standard Lean axioms.

## Main declarations

- `stronglyAdapted_and_memLp_two_fastTSAIter`: adaptedness and `L²` integrability propagation for
  all four iterate components `(f_k, g_k, x_k, y_k)`.
- `residuals_and_lyapunov_integrable`: `L²` integrability of the four residuals and
  `μ`-integrability of the candidate Lyapunov process `V_k`.
- `condExp_lyapunov_succ_le_tight`, `condExp_lyapunov_succ_le`: one-step conditional expectation
  contraction bounds (unit and factor-2 noise coefficients).
- `expected_lyapunov_succ_le_tight`, `expected_lyapunov_succ_le`: one-step expected Lyapunov
  contraction bounds (repaired `thm:rate:Ineq` with squared noise norm `‖ξ_k‖²`).
- `harmonic_stepSize_satisfies_rate_conditions`: verification that the repaired harmonic schedule
  (`4 * Cλ ≤ h`) satisfies all step-size inequalities of `thm:rate:stepsizes` for every `k : ℕ`.
- `expected_lyapunov_harmonic_rate`, `expected_lyapunov_harmonic_rate_of_integral_le`: explicit
  `O(1/k)` finite-time Lyapunov convergence rate (repaired `lem:rate:Ineq`).
- `expected_y_sub_star_sq_rate`, `expected_x_sub_star_sq_rate`, `tendsto_expected_mse_zero`:
  `O(1/k)` mean-squared error bounds and asymptotic convergence to zero.

## Source correspondence

- `assump:noise` (`AccTSA.tex:113-124`): `MeasureTheory.IsMartingaleDifference` and conditional
  second-moment identities `μ[‖ξ k‖² | ℱ k] =ᵐ[μ] fun _ ↦ Γ₁₁`,
  `μ[‖ψ k‖² | ℱ k] =ᵐ[μ] fun _ ↦ Γ₂₂`.
- `thm:rate`, `thm:rate:stepsizes`, `thm:rate:Ineq`, `thm:rate:Eq1` (`prelim.tex:265-301`):
  `condExp_lyapunov_succ_le`, `expected_lyapunov_succ_le`, `expected_lyapunov_succ_le_tight`.
- `lem:rate:stepsizes`, `lem:rate:Ineq` (`prelim.tex:304-335`):
  `harmonic_stepSize_satisfies_rate_conditions`, `expected_lyapunov_harmonic_rate`.
- MSE convergence claims (`results.tex:4,16`, `intro.tex:24`):
  `expected_x_sub_star_sq_rate`, `expected_y_sub_star_sq_rate`, `tendsto_expected_mse_zero`.

## Formalization Notes

Two statement discrepancies in the compiled source are repaired here and verified with compiling
counterexamples in `Papers/arxiv_2401_12764/Errata.lean` (see `README.md#formalization-notes`):
1. `thm:rate:Ineq` (`prelim.tex:277`) omits the square on `‖ε_k‖` (present in `prelim.tex:285`);
   `expected_lyapunov_succ_le` states the repaired squared form `‖ξ k ω‖ ^ 2 + ‖ψ k ω‖ ^ 2`.
2. `lem:rate:stepsizes` (`prelim.tex:310`) bounds `h` using `Cα` rather than `4 * Cλ`, failing to
   ensure `λ_k ≤ 1 / 4`; `expected_lyapunov_harmonic_rate` imposes `4 * Cλ ≤ h`, which implies
   both `λ_k ≤ 1 / 4` and the original `prelim.tex:310` lower bound, and achieves the exact
   unit-coefficient noise bound of `lem:rate:Ineq` via `expected_lyapunov_succ_le_tight`.
-/

public section

open Filter MeasureTheory Topology
open scoped InnerProductSpace MeasureTheory

namespace Papers.arxiv_2401_12764

section AdaptedMemLp

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}

omit [NormedSpace ℝ E] in
private lemma memLp_two_comp_bin_lip {T : E → E → E} {L : ℝ}
    (hT_lip : ∀ x₁ x₂ y₁ y₂, ‖T x₁ y₁ - T x₂ y₂‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    {X Y : Ω → E} (hT_meas : AEStronglyMeasurable (fun ω ↦ T (X ω) (Y ω)) μ)
    (hX_L2 : MemLp X 2 μ) (hY_L2 : MemLp Y 2 μ) :
    MemLp (fun ω ↦ T (X ω) (Y ω)) 2 μ := by
  have hdom : MemLp (fun ω ↦ L * ‖X ω‖ + L * ‖Y ω‖ + ‖T 0 0‖) 2 μ :=
    (((hX_L2.norm.const_mul L).add (hY_L2.norm.const_mul L)).add (memLp_const ‖T 0 0‖))
  refine hdom.mono' hT_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 : ‖T (X ω) (Y ω) - T 0 0‖ ≤ L * (‖X ω‖ + ‖Y ω‖) := by
    simpa only [sub_zero] using hT_lip (X ω) 0 (Y ω) 0
  have h2 : ‖T (X ω) (Y ω)‖ ≤ ‖T (X ω) (Y ω) - T 0 0‖ + ‖T 0 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (T (X ω) (Y ω) - T 0 0) (T 0 0)
  linarith

omit [NormedSpace ℝ E] in
private lemma memLp_two_comp_un_lip {H : E → E} {L : ℝ}
    (hH_lip : ∀ y₁ y₂, ‖H y₁ - H y₂‖ ≤ L * ‖y₁ - y₂‖)
    {Y : Ω → E} (hH_meas : AEStronglyMeasurable (fun ω ↦ H (Y ω)) μ)
    (hY_L2 : MemLp Y 2 μ) :
    MemLp (fun ω ↦ H (Y ω)) 2 μ := by
  have hdom : MemLp (fun ω ↦ L * ‖Y ω‖ + ‖H 0‖) 2 μ :=
    (hY_L2.norm.const_mul L).add (memLp_const ‖H 0‖)
  refine hdom.mono' hH_meas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h1 : ‖H (Y ω) - H 0‖ ≤ L * ‖Y ω‖ := by
    simpa only [sub_zero] using hH_lip (Y ω) 0
  have h2 : ‖H (Y ω)‖ ≤ ‖H (Y ω) - H 0‖ + ‖H 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (H (Y ω) - H 0) (H 0)
  linarith

/-- Adaptedness and `L²` propagation for the fast two-time-scale stochastic approximation
trajectory: if `F, G, H` satisfy `IsCoupledLipschitz`, the initial iterate `s₀` is strongly
`ℱ 0`-measurable and in `L²(μ)`, and the noise processes `ξ, ψ` are `L²` martingale differences,
then at every step `k` all four iterate components `(f_k, g_k, x_k, y_k)` are strongly
`ℱ k`-measurable and belong to `L²(μ)`. -/
theorem stronglyAdapted_and_memLp_two_fastTSAIter
    {F G : E → E → E} {H : E → E} {L : ℝ}
    (hlip : IsCoupledLipschitz F G H L)
    (lam gam alp bet : ℕ → ℝ) {ξ ψ : ℕ → Ω → E} {s₀ : Ω → Iterate E}
    (hf₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).f))
    (hg₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).g))
    (hx₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).x))
    (hy₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).y))
    (hf₀_L2 : MemLp (fun ω ↦ (s₀ ω).f) 2 μ)
    (hg₀_L2 : MemLp (fun ω ↦ (s₀ ω).g) 2 μ)
    (hx₀_L2 : MemLp (fun ω ↦ (s₀ ω).x) 2 μ)
    (hy₀_L2 : MemLp (fun ω ↦ (s₀ ω).y) 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hψ : IsMartingaleDifference ψ ℱ μ)
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ) (hψ_L2 : ∀ k, MemLp (ψ k) 2 μ) :
    ∀ k,
      let S := fun ω ↦ fastTSAIter F G lam gam alp bet (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) k
      StronglyMeasurable[ℱ k] (fun ω ↦ (S ω).f) ∧
      StronglyMeasurable[ℱ k] (fun ω ↦ (S ω).g) ∧
      StronglyMeasurable[ℱ k] (fun ω ↦ (S ω).x) ∧
      StronglyMeasurable[ℱ k] (fun ω ↦ (S ω).y) ∧
      MemLp (fun ω ↦ (S ω).f) 2 μ ∧
      MemLp (fun ω ↦ (S ω).g) 2 μ ∧
      MemLp (fun ω ↦ (S ω).x) 2 μ ∧
      MemLp (fun ω ↦ (S ω).y) 2 μ := by
  intro k
  induction k with
  | zero =>
    simpa only [fastTSAIter_zero] using
      ⟨hf₀_meas, hg₀_meas, hx₀_meas, hy₀_meas, hf₀_L2, hg₀_L2, hx₀_L2, hy₀_L2⟩
  | succ n ih =>
    rcases ih with ⟨hfm, hgm, hxm, hym, hf2, hg2, hx2, hy2⟩
    let Sn : Ω → Iterate E :=
      fun ω ↦ fastTSAIter F G lam gam alp bet (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
    have hFm : StronglyMeasurable[ℱ n] (fun ω ↦ F (Sn ω).x (Sn ω).y) :=
      hlip.continuous_F.comp_stronglyMeasurable (hxm.prodMk hym)
    have hGm : StronglyMeasurable[ℱ n] (fun ω ↦ G (Sn ω).x (Sn ω).y) :=
      hlip.continuous_G.comp_stronglyMeasurable (hxm.prodMk hym)
    have hF2 : MemLp (fun ω ↦ F (Sn ω).x (Sn ω).y) 2 μ :=
      memLp_two_comp_bin_lip hlip.F_lip
        (hFm.mono (ℱ.le n)).aestronglyMeasurable hx2 hy2
    have hG2 : MemLp (fun ω ↦ G (Sn ω).x (Sn ω).y) 2 μ :=
      memLp_two_comp_bin_lip hlip.G_lip
        (hGm.mono (ℱ.le n)).aestronglyMeasurable hx2 hy2
    have hle := ℱ.mono (Nat.le_succ n)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [fastTSAIter_succ, fastTSAStep_f]
      exact ((hfm.mono hle).const_smul (1 - lam n)).add
        (((hFm.mono hle).add (hξ.stronglyMeasurable_succ n)).const_smul (lam n))
    · simp only [fastTSAIter_succ, fastTSAStep_g]
      exact ((hgm.mono hle).const_smul (1 - gam n)).add
        (((hGm.mono hle).add (hψ.stronglyMeasurable_succ n)).const_smul (gam n))
    · simp only [fastTSAIter_succ, fastTSAStep_x]
      exact (hxm.mono hle).sub ((hfm.mono hle).const_smul (alp n))
    · simp only [fastTSAIter_succ, fastTSAStep_y]
      exact (hym.mono hle).sub ((hgm.mono hle).const_smul (bet n))
    · simp only [fastTSAIter_succ, fastTSAStep_f]
      exact (hf2.const_smul (1 - lam n)).add ((hF2.add (hξ_L2 n)).const_smul (lam n))
    · simp only [fastTSAIter_succ, fastTSAStep_g]
      exact (hg2.const_smul (1 - gam n)).add ((hG2.add (hψ_L2 n)).const_smul (gam n))
    · simp only [fastTSAIter_succ, fastTSAStep_x]
      exact hx2.sub (hf2.const_smul (alp n))
    · simp only [fastTSAIter_succ, fastTSAStep_y]
      exact hy2.sub (hg2.const_smul (bet n))

/-- Strong `ℱ k`-measurability and `L²` integrability of the four residuals `Δf_k`, `Δg_k`,
`x̂_k`, `ŷ_k`, together with `μ`-integrability of the candidate Lyapunov function `V_k`. -/
theorem residuals_and_lyapunov_integrable
    {F G : E → E → E} {H : E → E} {yStar : E} {L : ℝ}
    (hlip : IsCoupledLipschitz F G H L)
    (lam gam alp bet : ℕ → ℝ) {ξ ψ : ℕ → Ω → E} {s₀ : Ω → Iterate E}
    (hf₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).f))
    (hg₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).g))
    (hx₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).x))
    (hy₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).y))
    (hf₀_L2 : MemLp (fun ω ↦ (s₀ ω).f) 2 μ)
    (hg₀_L2 : MemLp (fun ω ↦ (s₀ ω).g) 2 μ)
    (hx₀_L2 : MemLp (fun ω ↦ (s₀ ω).x) 2 μ)
    (hy₀_L2 : MemLp (fun ω ↦ (s₀ ω).y) 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hψ : IsMartingaleDifference ψ ℱ μ)
    (hξ_L2 : ∀ k, MemLp (ξ k) 2 μ) (hψ_L2 : ∀ k, MemLp (ψ k) 2 μ) (k : ℕ) :
    let S := fun ω ↦ fastTSAIter F G lam gam alp bet (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) k
    StronglyMeasurable[ℱ k] (fun ω ↦ deltaF F (S ω)) ∧
    StronglyMeasurable[ℱ k] (fun ω ↦ deltaG G (S ω)) ∧
    StronglyMeasurable[ℱ k] (fun ω ↦ xHat H (S ω)) ∧
    StronglyMeasurable[ℱ k] (fun ω ↦ yHat yStar (S ω)) ∧
    MemLp (fun ω ↦ deltaF F (S ω)) 2 μ ∧
    MemLp (fun ω ↦ deltaG G (S ω)) 2 μ ∧
    MemLp (fun ω ↦ xHat H (S ω)) 2 μ ∧
    MemLp (fun ω ↦ yHat yStar (S ω)) 2 μ ∧
    StronglyMeasurable[ℱ k] (fun ω ↦ lyapunov F G H yStar (S ω)) ∧
    Integrable (fun ω ↦ lyapunov F G H yStar (S ω)) μ := by
  let S : Ω → Iterate E :=
    fun ω ↦ fastTSAIter F G lam gam alp bet (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) k
  rcases stronglyAdapted_and_memLp_two_fastTSAIter hlip lam gam alp bet
      hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
      hξ hψ hξ_L2 hψ_L2 k with ⟨hfm, hgm, hxm, hym, hf2, hg2, hx2, hy2⟩
  have hFm : StronglyMeasurable[ℱ k] (fun ω ↦ F (S ω).x (S ω).y) :=
    hlip.continuous_F.comp_stronglyMeasurable (hxm.prodMk hym)
  have hGm : StronglyMeasurable[ℱ k] (fun ω ↦ G (S ω).x (S ω).y) :=
    hlip.continuous_G.comp_stronglyMeasurable (hxm.prodMk hym)
  have hHm : StronglyMeasurable[ℱ k] (fun ω ↦ H (S ω).y) :=
    hlip.continuous_H.comp_stronglyMeasurable hym
  have hF2 : MemLp (fun ω ↦ F (S ω).x (S ω).y) 2 μ :=
    memLp_two_comp_bin_lip hlip.F_lip
      (hFm.mono (ℱ.le k)).aestronglyMeasurable hx2 hy2
  have hG2 : MemLp (fun ω ↦ G (S ω).x (S ω).y) 2 μ :=
    memLp_two_comp_bin_lip hlip.G_lip
      (hGm.mono (ℱ.le k)).aestronglyMeasurable hx2 hy2
  have hH2 : MemLp (fun ω ↦ H (S ω).y) 2 μ :=
    memLp_two_comp_un_lip hlip.H_lip
      (hHm.mono (ℱ.le k)).aestronglyMeasurable hy2
  have hdfm : StronglyMeasurable[ℱ k] (fun ω ↦ deltaF F (S ω)) := by
    simp only [deltaF_apply]; exact hfm.sub hFm
  have hdgm : StronglyMeasurable[ℱ k] (fun ω ↦ deltaG G (S ω)) := by
    simp only [deltaG_apply]; exact hgm.sub hGm
  have hxhm : StronglyMeasurable[ℱ k] (fun ω ↦ xHat H (S ω)) := by
    simp only [xHat_apply]; exact hxm.sub hHm
  have hyhm : StronglyMeasurable[ℱ k] (fun ω ↦ yHat yStar (S ω)) := by
    simp only [yHat_apply]; exact hym.sub stronglyMeasurable_const
  have hdf2 : MemLp (fun ω ↦ deltaF F (S ω)) 2 μ := by
    simp only [deltaF_apply]; exact hf2.sub hF2
  have hdg2 : MemLp (fun ω ↦ deltaG G (S ω)) 2 μ := by
    simp only [deltaG_apply]; exact hg2.sub hG2
  have hxh2 : MemLp (fun ω ↦ xHat H (S ω)) 2 μ := by
    simp only [xHat_apply]; exact hx2.sub hH2
  have hyh2 : MemLp (fun ω ↦ yHat yStar (S ω)) 2 μ := by
    simp only [yHat_apply]; exact hy2.sub (memLp_const yStar)
  have hVm : StronglyMeasurable[ℱ k] (fun ω ↦ lyapunov F G H yStar (S ω)) := by
    simp only [lyapunov_apply]
    exact (((hdfm.norm.pow 2).add (hdgm.norm.pow 2)).add (hxhm.norm.pow 2)).add (hyhm.norm.pow 2)
  have hVi : Integrable (fun ω ↦ lyapunov F G H yStar (S ω)) μ := by
    simp only [lyapunov_apply]
    exact (((hdf2.integrable_norm_pow (by norm_num)).add
      (hdg2.integrable_norm_pow (by norm_num))).add
      (hxh2.integrable_norm_pow (by norm_num))).add
      (hyh2.integrable_norm_pow (by norm_num))
  exact ⟨hdfm, hdgm, hxhm, hyhm, hdf2, hdg2, hxh2, hyh2, hVm, hVi⟩

end AdaptedMemLp

section OneStepRateTheorem

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- One-step conditional expectation Lyapunov contraction with sharp unit noise factor:
`E[V_{k+1} | ℱ_k] ≤ (1 - μG * β_k) V_k + λ_k^2 E[‖ξ_k‖^2 + ‖ψ_k‖^2 | ℱ_k]` a.e. -/
theorem condExp_lyapunov_succ_le_tight
    {F G : E → E → E} {H : E → E} {xStar yStar : E} {L μF μG : ℝ}
    (hroot : IsCoupledRoot F G xStar yStar)
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    {lam alp bet : ℕ → ℝ} {ξ ψ : ℕ → Ω → E} {s₀ : Ω → Iterate E}
    (hf₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).f))
    (hg₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).g))
    (hx₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).x))
    (hy₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).y))
    (hf₀_L2 : MemLp (fun ω ↦ (s₀ ω).f) 2 μ)
    (hg₀_L2 : MemLp (fun ω ↦ (s₀ ω).g) 2 μ)
    (hx₀_L2 : MemLp (fun ω ↦ (s₀ ω).x) 2 μ)
    (hy₀_L2 : MemLp (fun ω ↦ (s₀ ω).y) 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hψ : IsMartingaleDifference ψ ℱ μ)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hψ_L2 : ∀ n, MemLp (ψ n) 2 μ)
    {k : ℕ}
    (hlam0 : 0 < lam k) (hlam : lam k ≤ 1 / 4) (halp0 : 0 < alp k) (hbet0 : 0 < bet k)
    (hba : bet k / alp k ≤ μF * μG / (32 * L ^ 2 * (1 + L) ^ 4))
    (ha : alp k ≤ min (μF / (32 * L ^ 2 * (L + 1) ^ 2)) (μG / (L ^ 4 * (1 + L) ^ 2)))
    (hal : alp k / lam k ≤
      min (1 / (24 * L)) (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2)))) :
    let S := fun n ω ↦
      fastTSAIter F G lam lam alp bet (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
    μ[fun ω ↦ lyapunov F G H yStar (S (k + 1) ω) | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 - μG * bet k) * lyapunov F G H yStar (S k ω)
        + (lam k) ^ 2 * μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 + ‖ψ k ω'‖ ^ 2 | ℱ k] ω := by
  let S : ℕ → Ω → Iterate E := fun n ω ↦
    fastTSAIter F G lam lam alp bet (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
  have hG0 : G (H yStar) yStar = 0 := hroot.G_H_eq_zero hlip hsm
  rcases stronglyAdapted_and_memLp_two_fastTSAIter hlip lam lam alp bet
      hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
      hξ hψ hξ_L2 hψ_L2 k with ⟨hfm, hgm, hxm, hym, hf2, hg2, hx2, hy2⟩
  rcases residuals_and_lyapunov_integrable hlip lam lam alp bet
      hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
      hξ hψ hξ_L2 hψ_L2 k with ⟨hdfm, hdgm, _, _, hdf2, hdg2, _, _, hVm, hVi⟩
  rcases residuals_and_lyapunov_integrable hlip lam lam alp bet
      hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
      hξ hψ hξ_L2 hψ_L2 (k + 1) with ⟨_, _, _, _, _, _, _, _, _, hV1i⟩
  let Uf : Ω → E := fun ω ↦ (1 - lam k) • deltaF F (S k ω) +
    (F (S k ω).x (S k ω).y - F ((S k ω).x - alp k • (S k ω).f) ((S k ω).y - bet k • (S k ω).g))
  let Ug : Ω → E := fun ω ↦ (1 - lam k) • deltaG G (S k ω) +
    (G (S k ω).x (S k ω).y - G ((S k ω).x - alp k • (S k ω).f) ((S k ω).y - bet k • (S k ω).g))
  have hx1m : StronglyMeasurable[ℱ k] (fun ω ↦ (S k ω).x - alp k • (S k ω).f) :=
    hxm.sub (hfm.const_smul (alp k))
  have hy1m : StronglyMeasurable[ℱ k] (fun ω ↦ (S k ω).y - bet k • (S k ω).g) :=
    hym.sub (hgm.const_smul (bet k))
  have hx12 : MemLp (fun ω ↦ (S k ω).x - alp k • (S k ω).f) 2 μ :=
    hx2.sub (hf2.const_smul (alp k))
  have hy12 : MemLp (fun ω ↦ (S k ω).y - bet k • (S k ω).g) 2 μ :=
    hy2.sub (hg2.const_smul (bet k))
  have hF0m : StronglyMeasurable[ℱ k] (fun ω ↦ F (S k ω).x (S k ω).y) :=
    hlip.continuous_F.comp_stronglyMeasurable (hxm.prodMk hym)
  have hF1m : StronglyMeasurable[ℱ k]
      (fun ω ↦ F ((S k ω).x - alp k • (S k ω).f) ((S k ω).y - bet k • (S k ω).g)) :=
    hlip.continuous_F.comp_stronglyMeasurable (hx1m.prodMk hy1m)
  have hG0m : StronglyMeasurable[ℱ k] (fun ω ↦ G (S k ω).x (S k ω).y) :=
    hlip.continuous_G.comp_stronglyMeasurable (hxm.prodMk hym)
  have hG1m : StronglyMeasurable[ℱ k]
      (fun ω ↦ G ((S k ω).x - alp k • (S k ω).f) ((S k ω).y - bet k • (S k ω).g)) :=
    hlip.continuous_G.comp_stronglyMeasurable (hx1m.prodMk hy1m)
  have hUfm : StronglyMeasurable[ℱ k] Uf :=
    (hdfm.const_smul (1 - lam k)).add (hF0m.sub hF1m)
  have hUgm : StronglyMeasurable[ℱ k] Ug :=
    (hdgm.const_smul (1 - lam k)).add (hG0m.sub hG1m)
  have hF02 : MemLp (fun ω ↦ F (S k ω).x (S k ω).y) 2 μ :=
    memLp_two_comp_bin_lip hlip.F_lip
      (hF0m.mono (ℱ.le k)).aestronglyMeasurable hx2 hy2
  have hF12 : MemLp
      (fun ω ↦ F ((S k ω).x - alp k • (S k ω).f) ((S k ω).y - bet k • (S k ω).g)) 2 μ :=
    memLp_two_comp_bin_lip hlip.F_lip
      (hF1m.mono (ℱ.le k)).aestronglyMeasurable hx12 hy12
  have hG02 : MemLp (fun ω ↦ G (S k ω).x (S k ω).y) 2 μ :=
    memLp_two_comp_bin_lip hlip.G_lip
      (hG0m.mono (ℱ.le k)).aestronglyMeasurable hx2 hy2
  have hG12 : MemLp
      (fun ω ↦ G ((S k ω).x - alp k • (S k ω).f) ((S k ω).y - bet k • (S k ω).g)) 2 μ :=
    memLp_two_comp_bin_lip hlip.G_lip
      (hG1m.mono (ℱ.le k)).aestronglyMeasurable hx12 hy12
  have hUf2 : MemLp Uf 2 μ := (hdf2.const_smul (1 - lam k)).add (hF02.sub hF12)
  have hUg2 : MemLp Ug 2 μ := (hdg2.const_smul (1 - lam k)).add (hG02.sub hG12)
  have hnoise_int : Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2 + ‖ψ k ω‖ ^ 2) μ :=
    ((hξ_L2 k).integrable_norm_pow (by norm_num)).add ((hψ_L2 k).integrable_norm_pow (by norm_num))
  have hcross1_int : Integrable (fun ω ↦ ⟪Uf ω, ξ k ω⟫_ℝ) μ :=
    hξ.integrable_inner_left hUf2 (hξ_L2 k)
  have hcross2_int : Integrable (fun ω ↦ ⟪Ug ω, ψ k ω⟫_ℝ) μ :=
    hψ.integrable_inner_left hUg2 (hψ_L2 k)
  have hR1_int : Integrable (fun ω ↦ (1 - μG * bet k) * lyapunov F G H yStar (S k ω)) μ :=
    hVi.const_mul (1 - μG * bet k)
  have hR2_int : Integrable (fun ω ↦ (lam k) ^ 2 * (‖ξ k ω‖ ^ 2 + ‖ψ k ω‖ ^ 2)) μ :=
    hnoise_int.const_mul ((lam k) ^ 2)
  have hR3_int : Integrable (fun ω ↦ 2 * lam k * (⟪Uf ω, ξ k ω⟫_ℝ + ⟪Ug ω, ψ k ω⟫_ℝ)) μ :=
    (hcross1_int.add hcross2_int).const_mul (2 * lam k)
  have hpt : (fun ω ↦ lyapunov F G H yStar (S (k + 1) ω)) ≤ᵐ[μ]
      fun ω ↦ (1 - μG * bet k) * lyapunov F G H yStar (S k ω)
        + (lam k) ^ 2 * (‖ξ k ω‖ ^ 2 + ‖ψ k ω‖ ^ 2)
        + 2 * lam k * (⟪Uf ω, ξ k ω⟫_ℝ + ⟪Ug ω, ψ k ω⟫_ℝ) :=
    Filter.Eventually.of_forall fun ω ↦ by
      simpa only [S, fastTSAIter_succ] using
        lyapunov_one_step_pointwise_orthog hlip hsm hG0 hlam0 hlam halp0 hbet0 hba ha hal
          (ξ k ω) (ψ k ω) (S k ω)
  have hmono := condExp_mono (m := ℱ k) hV1i ((hR1_int.add hR2_int).add hR3_int) hpt
  have hadd1 := condExp_add (hR1_int.add hR2_int) hR3_int (ℱ k)
  have hadd2 := condExp_add hR1_int hR2_int (ℱ k)
  have hR1_eq : μ[fun ω ↦ (1 - μG * bet k) * lyapunov F G H yStar (S k ω) | ℱ k] =
      fun ω ↦ (1 - μG * bet k) * lyapunov F G H yStar (S k ω) :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hVm.const_mul (1 - μG * bet k)) hR1_int
  have hR2_eq : μ[fun ω ↦ (lam k) ^ 2 * (‖ξ k ω‖ ^ 2 + ‖ψ k ω‖ ^ 2) | ℱ k] =ᵐ[μ]
      fun ω ↦ (lam k) ^ 2 * μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 + ‖ψ k ω'‖ ^ 2 | ℱ k] ω :=
    condExp_smul (lam k ^ 2) (fun ω ↦ ‖ξ k ω‖ ^ 2 + ‖ψ k ω‖ ^ 2) (ℱ k)
  have hR3_eq1 : μ[fun ω ↦ 2 * lam k * (⟪Uf ω, ξ k ω⟫_ℝ + ⟪Ug ω, ψ k ω⟫_ℝ) | ℱ k] =ᵐ[μ]
      fun ω ↦ 2 * lam k * μ[fun ω' ↦ ⟪Uf ω', ξ k ω'⟫_ℝ + ⟪Ug ω', ψ k ω'⟫_ℝ | ℱ k] ω :=
    condExp_smul (2 * lam k) (fun ω ↦ ⟪Uf ω, ξ k ω⟫_ℝ + ⟪Ug ω, ψ k ω⟫_ℝ) (ℱ k)
  have hR3_eq2 := condExp_add hcross1_int hcross2_int (ℱ k)
  have hzero1 := hξ.condExp_inner_left_ae_eq_zero hUfm hUf2 (hξ_L2 k)
  have hzero2 := hψ.condExp_inner_left_ae_eq_zero hUgm hUg2 (hψ_L2 k)
  filter_upwards [hmono, hadd1, hadd2, hR2_eq, hR3_eq1, hR3_eq2, hzero1, hzero2] with
    ω hm ha1 ha2 hr2 hr3a hr3b hz1 hz2
  have hR1_val : μ[fun ω ↦ (1 - μG * bet k) * lyapunov F G H yStar (S k ω) | ℱ k] ω =
      (1 - μG * bet k) * lyapunov F G H yStar (S k ω) := congrFun hR1_eq ω
  simp only [Pi.add_apply, Pi.zero_apply] at ha1 ha2 hr3b hz1 hz2
  have hr3b' : μ[fun ω' ↦ ⟪Uf ω', ξ k ω'⟫_ℝ + ⟪Ug ω', ψ k ω'⟫_ℝ | ℱ k] ω = 0 := by
    change μ[(fun ω' ↦ ⟪Uf ω', ξ k ω'⟫_ℝ) + (fun ω' ↦ ⟪Ug ω', ψ k ω'⟫_ℝ) | ℱ k] ω = 0
    rw [hr3b, hz1, hz2, add_zero]
  rw [hr3b', mul_zero] at hr3a
  change _ ≤ (1 - μG * bet k) * lyapunov F G H yStar (S k ω) +
    lam k ^ 2 * μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 + ‖ψ k ω'‖ ^ 2 | ℱ k] ω
  linarith [hm, ha1, ha2, hR1_val, hr2, hr3a]

/-- One-step conditional expectation Lyapunov contraction with factor `2` on the noise variance:
`E[V_{k+1} | ℱ_k] ≤ (1 - μG * β_k) V_k + 2 λ_k^2 E[‖ξ_k‖^2 + ‖ψ_k‖^2 | ℱ_k]` a.e. -/
theorem condExp_lyapunov_succ_le
    {F G : E → E → E} {H : E → E} {xStar yStar : E} {L μF μG : ℝ}
    (hroot : IsCoupledRoot F G xStar yStar)
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    {lam alp bet : ℕ → ℝ} {ξ ψ : ℕ → Ω → E} {s₀ : Ω → Iterate E}
    (hf₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).f))
    (hg₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).g))
    (hx₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).x))
    (hy₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).y))
    (hf₀_L2 : MemLp (fun ω ↦ (s₀ ω).f) 2 μ)
    (hg₀_L2 : MemLp (fun ω ↦ (s₀ ω).g) 2 μ)
    (hx₀_L2 : MemLp (fun ω ↦ (s₀ ω).x) 2 μ)
    (hy₀_L2 : MemLp (fun ω ↦ (s₀ ω).y) 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hψ : IsMartingaleDifference ψ ℱ μ)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hψ_L2 : ∀ n, MemLp (ψ n) 2 μ)
    {k : ℕ}
    (hlam0 : 0 < lam k) (hlam : lam k ≤ 1 / 4) (halp0 : 0 < alp k) (hbet0 : 0 < bet k)
    (hba : bet k / alp k ≤ μF * μG / (32 * L ^ 2 * (1 + L) ^ 4))
    (ha : alp k ≤ min (μF / (32 * L ^ 2 * (L + 1) ^ 2)) (μG / (L ^ 4 * (1 + L) ^ 2)))
    (hal : alp k / lam k ≤
      min (1 / (24 * L)) (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2)))) :
    let S := fun n ω ↦
      fastTSAIter F G lam lam alp bet (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
    μ[fun ω ↦ lyapunov F G H yStar (S (k + 1) ω) | ℱ k] ≤ᵐ[μ]
      fun ω ↦ (1 - μG * bet k) * lyapunov F G H yStar (S k ω)
        + 2 * (lam k) ^ 2 * μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 + ‖ψ k ω'‖ ^ 2 | ℱ k] ω := by
  have htight := condExp_lyapunov_succ_le_tight hroot hlip hsm
    hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
    hξ hψ hξ_L2 hψ_L2 hlam0 hlam halp0 hbet0 hba ha hal
  have hnn : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 + ‖ψ k ω'‖ ^ 2 | ℱ k] :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦ by positivity)
  filter_upwards [htight, hnn] with ω ht hn
  simp only [Pi.zero_apply] at hn
  nlinarith [sq_nonneg (lam k)]

/-- One-step unconditional expectation Lyapunov contraction with sharp unit noise factor:
`E[V_{k+1}] ≤ (1 - μG * β_k) E[V_k] + λ_k^2 E[‖ξ_k‖^2 + ‖ψ_k‖^2]`. -/
theorem expected_lyapunov_succ_le_tight
    {F G : E → E → E} {H : E → E} {xStar yStar : E} {L μF μG : ℝ}
    (hroot : IsCoupledRoot F G xStar yStar)
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    {lam alp bet : ℕ → ℝ} {ξ ψ : ℕ → Ω → E} {s₀ : Ω → Iterate E}
    (hf₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).f))
    (hg₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).g))
    (hx₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).x))
    (hy₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).y))
    (hf₀_L2 : MemLp (fun ω ↦ (s₀ ω).f) 2 μ)
    (hg₀_L2 : MemLp (fun ω ↦ (s₀ ω).g) 2 μ)
    (hx₀_L2 : MemLp (fun ω ↦ (s₀ ω).x) 2 μ)
    (hy₀_L2 : MemLp (fun ω ↦ (s₀ ω).y) 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hψ : IsMartingaleDifference ψ ℱ μ)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hψ_L2 : ∀ n, MemLp (ψ n) 2 μ)
    {k : ℕ}
    (hlam0 : 0 < lam k) (hlam : lam k ≤ 1 / 4) (halp0 : 0 < alp k) (hbet0 : 0 < bet k)
    (hba : bet k / alp k ≤ μF * μG / (32 * L ^ 2 * (1 + L) ^ 4))
    (ha : alp k ≤ min (μF / (32 * L ^ 2 * (L + 1) ^ 2)) (μG / (L ^ 4 * (1 + L) ^ 2)))
    (hal : alp k / lam k ≤
      min (1 / (24 * L)) (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2)))) :
    let S := fun n ω ↦
      fastTSAIter F G lam lam alp bet (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
    ∫ ω, lyapunov F G H yStar (S (k + 1) ω) ∂μ ≤
      (1 - μG * bet k) * (∫ ω, lyapunov F G H yStar (S k ω) ∂μ)
        + (lam k) ^ 2 * (∫ ω, (‖ξ k ω‖ ^ 2 + ‖ψ k ω‖ ^ 2) ∂μ) := by
  let S : ℕ → Ω → Iterate E := fun n ω ↦
    fastTSAIter F G lam lam alp bet (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
  have hcond := condExp_lyapunov_succ_le_tight hroot hlip hsm
    hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
    hξ hψ hξ_L2 hψ_L2 hlam0 hlam halp0 hbet0 hba ha hal
  rcases residuals_and_lyapunov_integrable hlip lam lam alp bet
      hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
      hξ hψ hξ_L2 hψ_L2 k with ⟨_, _, _, _, _, _, _, _, _, hVi⟩
  have hnoise_int : Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2 + ‖ψ k ω‖ ^ 2) μ :=
    ((hξ_L2 k).integrable_norm_pow (by norm_num)).add ((hψ_L2 k).integrable_norm_pow (by norm_num))
  have hR_int : Integrable (fun ω ↦ (1 - μG * bet k) * lyapunov F G H yStar (S k ω)
      + (lam k) ^ 2 * μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 + ‖ψ k ω'‖ ^ 2 | ℱ k] ω) μ :=
    (hVi.const_mul _).add (integrable_condExp.const_mul _)
  have hint := integral_mono_ae integrable_condExp hR_int hcond
  rw [integral_condExp (ℱ.le k), integral_add (hVi.const_mul _) (integrable_condExp.const_mul _),
    integral_const_mul, integral_const_mul, integral_condExp (ℱ.le k)] at hint
  exact hint

/-- **One-step Lyapunov contraction in expectation** with squared fast-noise norm `‖ξ_k‖^2`:
under the step-size ratio bounds,
`E[V_{k+1}] ≤ (1 - μG * β_k) E[V_k] + 2 λ_k^2 E[‖ξ_k‖^2 + ‖ψ_k‖^2]`. -/
theorem expected_lyapunov_succ_le
    {F G : E → E → E} {H : E → E} {xStar yStar : E} {L μF μG : ℝ}
    (hroot : IsCoupledRoot F G xStar yStar)
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    {lam alp bet : ℕ → ℝ} {ξ ψ : ℕ → Ω → E} {s₀ : Ω → Iterate E}
    (hf₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).f))
    (hg₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).g))
    (hx₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).x))
    (hy₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).y))
    (hf₀_L2 : MemLp (fun ω ↦ (s₀ ω).f) 2 μ)
    (hg₀_L2 : MemLp (fun ω ↦ (s₀ ω).g) 2 μ)
    (hx₀_L2 : MemLp (fun ω ↦ (s₀ ω).x) 2 μ)
    (hy₀_L2 : MemLp (fun ω ↦ (s₀ ω).y) 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hψ : IsMartingaleDifference ψ ℱ μ)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hψ_L2 : ∀ n, MemLp (ψ n) 2 μ)
    {k : ℕ}
    (hlam0 : 0 < lam k) (hlam : lam k ≤ 1 / 4) (halp0 : 0 < alp k) (hbet0 : 0 < bet k)
    (hba : bet k / alp k ≤ μF * μG / (32 * L ^ 2 * (1 + L) ^ 4))
    (ha : alp k ≤ min (μF / (32 * L ^ 2 * (L + 1) ^ 2)) (μG / (L ^ 4 * (1 + L) ^ 2)))
    (hal : alp k / lam k ≤
      min (1 / (24 * L)) (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2)))) :
    let S := fun n ω ↦
      fastTSAIter F G lam lam alp bet (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
    ∫ ω, lyapunov F G H yStar (S (k + 1) ω) ∂μ ≤
      (1 - μG * bet k) * (∫ ω, lyapunov F G H yStar (S k ω) ∂μ)
        + 2 * (lam k) ^ 2 * (∫ ω, (‖ξ k ω‖ ^ 2 + ‖ψ k ω‖ ^ 2) ∂μ) := by
  have htight := expected_lyapunov_succ_le_tight hroot hlip hsm
    hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
    hξ hψ hξ_L2 hψ_L2 hlam0 hlam halp0 hbet0 hba ha hal
  have hnn : 0 ≤ ∫ ω, (‖ξ k ω‖ ^ 2 + ‖ψ k ω‖ ^ 2) ∂μ :=
    integral_nonneg fun ω ↦ by positivity
  nlinarith [sq_nonneg (lam k)]

end OneStepRateTheorem

section HarmonicRate

/-- Under `0 < μG ≤ μF ≤ L`, the harmonic step-size parameters with shift `4 * Clam ≤ h` imply the
corresponding `Cα`-based lower bound on `h` and satisfy every step-size ratio inequality needed by
`expected_lyapunov_succ_le` for all `k : ℕ`. -/
theorem harmonic_stepSize_satisfies_rate_conditions
    {L μF μG Cβ Cα Clam h : ℝ}
    (hμG0 : 0 < μG) (hμGF : μG ≤ μF) (hμFL : μF ≤ L)
    (hCβ : Cβ = 2 / μG)
    (hCα : Cα = 64 * L ^ 2 * (1 + L) ^ 4 / (μF * μG ^ 2))
    (hClam : Cα / min (1 / (24 * L))
        (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2))) ≤ Clam)
    (hh : 4 * Clam ≤ h) :
    0 < h ∧
    Cα / min (1 / 4)
        (min (μF / (32 * L ^ 2 * (1 + L) ^ 2)) (μG / (L ^ 4 * (1 + L) ^ 2))) ≤ h ∧
    ∀ k : ℕ,
      0 < harmonicStep Clam h k ∧
      harmonicStep Clam h k ≤ 1 / 4 ∧
      0 < harmonicStep Cα h k ∧
      0 < harmonicStep Cβ h k ∧
      harmonicStep Cβ h k / harmonicStep Cα h k ≤ μF * μG / (32 * L ^ 2 * (1 + L) ^ 4) ∧
      harmonicStep Cα h k ≤
        min (μF / (32 * L ^ 2 * (L + 1) ^ 2)) (μG / (L ^ 4 * (1 + L) ^ 2)) ∧
      harmonicStep Cα h k / harmonicStep Clam h k ≤
        min (1 / (24 * L))
          (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2))) := by
  have hμF0 : 0 < μF := lt_of_lt_of_le hμG0 hμGF
  have hL0 : 0 < L := lt_of_lt_of_le hμF0 hμFL
  set m₁ : ℝ := min (1 / (24 * L))
    (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2)))
  set m₂ : ℝ := min (1 / 4)
    (min (μF / (32 * L ^ 2 * (1 + L) ^ 2)) (μG / (L ^ 4 * (1 + L) ^ 2)))
  have hm₁_pos : 0 < m₁ := by
    apply lt_min (by positivity)
    exact lt_min (by positivity) (by positivity)
  have hm₂_pos : 0 < m₂ := by
    apply lt_min (by norm_num)
    exact lt_min (by positivity) (by positivity)
  have hCβ_pos : 0 < Cβ := by rw [hCβ]; positivity
  have hCα_pos : 0 < Cα := by rw [hCα]; positivity
  have hClam_pos : 0 < Clam := lt_of_lt_of_le (div_pos hCα_pos hm₁_pos) hClam
  have hh_pos : 0 < h := by linarith
  have hh_gt : -1 < h := by linarith
  have hm₁_div4_le_m₂ : m₁ / 4 ≤ m₂ := by
    have h1 : m₁ / 4 ≤ 1 / 4 := by
      have hm1_lt1 : m₁ ≤ μG / (144 * (1 + μG)) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hfrac : μG / (144 * (1 + μG)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have h2 : m₁ / 4 ≤ μG / (L ^ 4 * (1 + L) ^ 2) := by
      have hm1_b : m₁ ≤ μG / (192 * L ^ 4 * (1 + L) ^ 2) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      refine le_trans (by linarith : m₁ / 4 ≤ μG / (192 * L ^ 4 * (1 + L) ^ 2) / 4) ?_
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show 0 ≤ μG * (L ^ 4 * (1 + L) ^ 2) by positivity]
    have h3 : m₁ / 4 ≤ μF / (32 * L ^ 2 * (1 + L) ^ 2) := by
      by_cases hL1 : 1 ≤ L
      · have hm1_b : m₁ ≤ μG / (192 * L ^ 4 * (1 + L) ^ 2) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        refine le_trans (by linarith : m₁ / 4 ≤ μG / (192 * L ^ 4 * (1 + L) ^ 2) / 4) ?_
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hL2 : L ^ 2 ≤ L ^ 4 := by
          have h1L : (1 : ℝ) ≤ L ^ 2 := by nlinarith
          have h := mul_le_mul_of_nonneg_left h1L (sq_nonneg L)
          linarith [show L ^ 2 * L ^ 2 = L ^ 4 by ring]
        have hL2' : 32 * L ^ 2 * (1 + L) ^ 2 ≤ 192 * L ^ 4 * (1 + L) ^ 2 * 4 := by
          have h := mul_le_mul_of_nonneg_right hL2 (sq_nonneg (1 + L))
          nlinarith [sq_nonneg L, sq_nonneg (1 + L)]
        exact mul_le_mul hμGF hL2' (by positivity) hμF0.le
      · push Not at hL1
        have hm1_a : m₁ ≤ μG / (144 * (1 + μG)) :=
          le_trans (min_le_right _ _) (min_le_left _ _)
        refine le_trans (by linarith : m₁ / 4 ≤ μG / (144 * (1 + μG)) / 4) ?_
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hLsq : L ^ 2 * (1 + L) ^ 2 ≤ 4 := by
          have hLsq1 : L ^ 2 ≤ 1 := by nlinarith
          have h1Lsq : (1 + L) ^ 2 ≤ 4 := by nlinarith
          have h := mul_le_mul hLsq1 h1Lsq (sq_nonneg (1 + L)) zero_le_one
          linarith
        have hμG1 : μG ≤ 1 := le_trans (le_trans hμGF hμFL) hL1.le
        have hden : 32 * L ^ 2 * (1 + L) ^ 2 ≤ 144 * (1 + μG) * 4 := by nlinarith
        exact mul_le_mul hμGF hden (by positivity) hμF0.le
    exact le_min h1 (le_min h3 h2)
  have hh_orig : Cα / m₂ ≤ h := by
    have h4C : Cα / (m₁ / 4) ≤ 4 * Clam := by
      have h1 : 4 * (Cα / m₁) ≤ 4 * Clam := by linarith
      linarith [show Cα / (m₁ / 4) = 4 * (Cα / m₁) by field_simp [hm₁_pos.ne']]
    exact le_trans (div_le_div_of_nonneg_left hCα_pos.le (by positivity) hm₁_div4_le_m₂)
      (le_trans h4C hh)
  refine ⟨hh_pos, hh_orig, fun k ↦ ?_⟩
  have hlam_pos : 0 < harmonicStep Clam h k := harmonicStep_pos hClam_pos hh_gt k
  have halp_pos : 0 < harmonicStep Cα h k := harmonicStep_pos hCα_pos hh_gt k
  have hbet_pos : 0 < harmonicStep Cβ h k := harmonicStep_pos hCβ_pos hh_gt k
  have hlam_le : harmonicStep Clam h k ≤ 1 / 4 := by
    refine le_trans (harmonicStep_le_init hClam_pos.le hh_gt k) ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hba_eq : harmonicStep Cβ h k / harmonicStep Cα h k =
      μF * μG / (32 * L ^ 2 * (1 + L) ^ 4) := by
    rw [harmonicStep_div hh_gt, hCβ, hCα]
    field_simp [hμG0.ne', hμF0.ne', hL0.ne', (show (1 + L) ≠ 0 by linarith)]
    ring
  have hal_le : harmonicStep Cα h k / harmonicStep Clam h k ≤ m₁ := by
    rw [harmonicStep_div hh_gt]
    exact (div_le_iff₀ hClam_pos).mpr ((div_le_iff₀ hm₁_pos).mp hClam |>.trans_eq (mul_comm _ _)
      |>.trans_eq (mul_comm _ _) |> fun h' ↦ by
        have := (div_le_iff₀ hm₁_pos).mp hClam; linarith)
  have halp_le_m2 : harmonicStep Cα h k ≤ m₂ := by
    refine le_trans (harmonicStep_le_init hCα_pos.le hh_gt k) ?_
    have hh_div : Cα / (h + 1) ≤ Cα / h :=
      div_le_div_of_nonneg_left hCα_pos.le hh_pos (by linarith)
    have hCα_h : Cα / h ≤ m₂ :=
      (div_le_iff₀ hh_pos).mpr (by
        have := (div_le_iff₀ hm₂_pos).mp hh_orig; linarith)
    exact le_trans hh_div hCα_h
  have halp_le : harmonicStep Cα h k ≤
      min (μF / (32 * L ^ 2 * (L + 1) ^ 2)) (μG / (L ^ 4 * (1 + L) ^ 2)) := by
    have h1 : m₂ ≤ μF / (32 * L ^ 2 * (L + 1) ^ 2) := by
      rw [add_comm L 1]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : m₂ ≤ μG / (L ^ 4 * (1 + L) ^ 2) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    exact le_trans halp_le_m2 (le_min h1 h2)
  exact ⟨hlam_pos, hlam_le, halp_pos, hbet_pos, hba_eq.le, halp_le, hal_le⟩

/-- Deterministic scalar recurrence giving `O(1/k)` decay for a nonnegative sequence `u`
satisfying `u (k + 1) ≤ (1 - 2 / (k + h + 1)) * u k + B / (k + h + 1)^2`. -/
theorem harmonic_lyapunov_recurrence {u : ℕ → ℝ} {h B : ℝ}
    (hu : ∀ k, 0 ≤ u k) (hh : 0 < h) (hB : 0 ≤ B)
    (hrec : ∀ k : ℕ,
      u (k + 1) ≤ (1 - 2 / ((k : ℝ) + h + 1)) * u k + B / ((k : ℝ) + h + 1) ^ 2) (k : ℕ) :
    u (k + 1) ≤ h ^ 2 * u 0 / ((k : ℝ) + h + 1) ^ 2 + B / ((k : ℝ) + h + 1) := by
  have hind : ∀ n : ℕ,
      ((n : ℝ) + h) ^ 2 * u n ≤ h ^ 2 * u 0 + (n : ℝ) * B := by
    intro n
    induction n with
    | zero => simp only [Nat.cast_zero, zero_add, zero_mul, add_zero, le_refl]
    | succ m ih =>
      have hden : 0 < (m : ℝ) + h + 1 := by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hstep := hrec m
      have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg ((m : ℝ) + h + 1))
      have hsimp1 : ((m : ℝ) + h + 1) ^ 2 *
          ((1 - 2 / ((m : ℝ) + h + 1)) * u m + B / ((m : ℝ) + h + 1) ^ 2) =
          (((m : ℝ) + h) ^ 2 - 1) * u m + B := by
        field_simp [hden.ne']; ring
      have hquad : (((m : ℝ) + h) ^ 2 - 1) * u m ≤ ((m : ℝ) + h) ^ 2 * u m := by
        nlinarith [hu m]
      push_cast
      linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hden : 0 < (k : ℝ) + h + 1 := by linarith
  have hk1 : (((k + 1 : ℕ) : ℝ) + h) ^ 2 * u (k + 1) ≤ h ^ 2 * u 0 + ((k + 1 : ℕ) : ℝ) * B :=
    hind (k + 1)
  have hk1' : ((k : ℝ) + h + 1) ^ 2 * u (k + 1) ≤ h ^ 2 * u 0 + ((k : ℝ) + 1) * B := by
    push_cast at hk1
    linarith
  have hdiv : u (k + 1) ≤
      h ^ 2 * u 0 / ((k : ℝ) + h + 1) ^ 2 + ((k : ℝ) + 1) * B / ((k : ℝ) + h + 1) ^ 2 := by
    rw [← add_div, le_div_iff₀ (sq_pos_of_pos hden)]
    linarith
  have htail : ((k : ℝ) + 1) * B / ((k : ℝ) + h + 1) ^ 2 ≤ B / ((k : ℝ) + h + 1) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hden) hden]
    nlinarith [mul_nonneg hB hden.le]
  linarith

section HarmonicConvergenceFinite

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- **Finite-time `O(1/k)` convergence rate of `E[V_k]`** under harmonic step sizes with shift
`4 * Clam ≤ h` and integral second-moment bounds `E[‖ξ_k‖^2] ≤ Γ₁₁`, `E[‖ψ_k‖^2] ≤ Γ₂₂`. -/
theorem expected_lyapunov_harmonic_rate_of_integral_le
    {F G : E → E → E} {H : E → E} {xStar yStar : E} {L μF μG Γ₁₁ Γ₂₂ Cβ Cα Clam h : ℝ}
    (hroot : IsCoupledRoot F G xStar yStar)
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    {ξ ψ : ℕ → Ω → E} {s₀ : Ω → Iterate E}
    (hf₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).f))
    (hg₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).g))
    (hx₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).x))
    (hy₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).y))
    (hf₀_L2 : MemLp (fun ω ↦ (s₀ ω).f) 2 μ)
    (hg₀_L2 : MemLp (fun ω ↦ (s₀ ω).g) 2 μ)
    (hx₀_L2 : MemLp (fun ω ↦ (s₀ ω).x) 2 μ)
    (hy₀_L2 : MemLp (fun ω ↦ (s₀ ω).y) 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hψ : IsMartingaleDifference ψ ℱ μ)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hψ_L2 : ∀ n, MemLp (ψ n) 2 μ)
    (hξ_var : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ Γ₁₁)
    (hψ_var : ∀ n, ∫ ω, ‖ψ n ω‖ ^ 2 ∂μ ≤ Γ₂₂)
    (hCβ : Cβ = 2 / μG)
    (hCα : Cα = 64 * L ^ 2 * (1 + L) ^ 4 / (μF * μG ^ 2))
    (hClam : Cα / min (1 / (24 * L))
        (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2))) ≤ Clam)
    (hh : 4 * Clam ≤ h) (k : ℕ) :
    let S := fun n ω ↦
      fastTSAIter F G (harmonicStep Clam h) (harmonicStep Clam h)
        (harmonicStep Cα h) (harmonicStep Cβ h) (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
    ∫ ω, lyapunov F G H yStar (S (k + 1) ω) ∂μ ≤
      h ^ 2 * (∫ ω, lyapunov F G H yStar (S 0 ω) ∂μ) / ((k : ℝ) + h + 1) ^ 2
        + Clam ^ 2 * (Γ₁₁ + Γ₂₂) / ((k : ℝ) + h + 1) := by
  have hΓ₁₁ : 0 ≤ Γ₁₁ := le_trans (integral_nonneg fun ω ↦ sq_nonneg _) (hξ_var 0)
  have hΓ₂₂ : 0 ≤ Γ₂₂ := le_trans (integral_nonneg fun ω ↦ sq_nonneg _) (hψ_var 0)
  have hh_pos : 0 < h := by
    have hμF0 : 0 < μF := hsm.muF_pos
    have hμG0 : 0 < μG := hsm.muG_pos
    have hL0 : 0 < L := hlip.L_pos
    have hCα_pos : 0 < Cα := by rw [hCα]; positivity
    have hm₁_pos : 0 < min (1 / (24 * L))
        (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2))) := by
      apply lt_min (by positivity)
      exact lt_min (by positivity) (by positivity)
    have hClam_pos : 0 < Clam := lt_of_lt_of_le (div_pos hCα_pos hm₁_pos) hClam
    linarith
  by_cases hE : Nontrivial E
  · rcases harmonic_stepSize_satisfies_rate_conditions hsm.muG_pos hsm.muG_le_muF
        (hsm.muF_le_lip hlip) hCβ hCα hClam hh with ⟨_, _, hsteps⟩
    let S : ℕ → Ω → Iterate E := fun n ω ↦
      fastTSAIter F G (harmonicStep Clam h) (harmonicStep Clam h)
        (harmonicStep Cα h) (harmonicStep Cβ h) (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
    let u : ℕ → ℝ := fun n ↦ ∫ ω, lyapunov F G H yStar (S n ω) ∂μ
    have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ integral_nonneg fun ω ↦ lyapunov_nonneg _ _ _ _ _
    have hrec : ∀ n : ℕ,
        u (n + 1) ≤ (1 - 2 / ((n : ℝ) + h + 1)) * u n
          + Clam ^ 2 * (Γ₁₁ + Γ₂₂) / ((n : ℝ) + h + 1) ^ 2 := by
      intro n
      rcases hsteps n with ⟨hlam0, hlam, halp0, hbet0, hba, ha, hal⟩
      have hone := expected_lyapunov_succ_le_tight hroot hlip hsm
        hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
        hξ hψ hξ_L2 hψ_L2 hlam0 hlam halp0 hbet0 hba ha hal
      have hbet_eq : μG * harmonicStep Cβ h n = 2 / ((n : ℝ) + h + 1) := by
        rw [harmonicStep_apply, hCβ]
        field_simp [hsm.muG_pos.ne']
      have hnoise_eq : ∫ ω, (‖ξ n ω‖ ^ 2 + ‖ψ n ω‖ ^ 2) ∂μ ≤ Γ₁₁ + Γ₂₂ := by
        rw [integral_add ((hξ_L2 n).integrable_norm_pow (by norm_num))
          ((hψ_L2 n).integrable_norm_pow (by norm_num))]
        exact add_le_add (hξ_var n) (hψ_var n)
      have hlam_sq : (harmonicStep Clam h n) ^ 2 * (Γ₁₁ + Γ₂₂) =
          Clam ^ 2 * (Γ₁₁ + Γ₂₂) / ((n : ℝ) + h + 1) ^ 2 := by
        rw [harmonicStep_apply, div_pow, div_mul_eq_mul_div]
      have hmul := mul_le_mul_of_nonneg_left hnoise_eq (sq_nonneg (harmonicStep Clam h n))
      change u (n + 1) ≤ (1 - μG * harmonicStep Cβ h n) * u n +
        (harmonicStep Clam h n) ^ 2 * ∫ ω, (‖ξ n ω‖ ^ 2 + ‖ψ n ω‖ ^ 2) ∂μ at hone
      rw [hbet_eq] at hone
      linarith
    exact harmonic_lyapunov_recurrence hu_nn hh_pos (by positivity) hrec k
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    have hVz (s : Iterate E) : lyapunov F G H yStar s = 0 := by
      have hz (v : E) : ‖v‖ = 0 := by rw [Subsingleton.elim v 0, norm_zero]
      simp only [lyapunov_apply, hz]; norm_num
    simp only [hVz, integral_zero, mul_zero, zero_div, zero_add]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    positivity

end HarmonicConvergenceFinite

section HarmonicConvergenceProb

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}

/-- **Finite-time `O(1/k)` convergence rate of `E[V_k]`** on a probability space
(`IsProbabilityMeasure μ`) under constant conditional second-moment identities
`μ[‖ξ_n‖^2 | ℱ_n] =ᵐ[μ] Γ₁₁`, `μ[‖ψ_n‖^2 | ℱ_n] =ᵐ[μ] Γ₂₂` and shift condition `4 * Clam ≤ h`. -/
theorem expected_lyapunov_harmonic_rate
    {F G : E → E → E} {H : E → E} {xStar yStar : E} {L μF μG Γ₁₁ Γ₂₂ Cβ Cα Clam h : ℝ}
    (hroot : IsCoupledRoot F G xStar yStar)
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    {ξ ψ : ℕ → Ω → E} {s₀ : Ω → Iterate E}
    (hf₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).f))
    (hg₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).g))
    (hx₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).x))
    (hy₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).y))
    (hf₀_L2 : MemLp (fun ω ↦ (s₀ ω).f) 2 μ)
    (hg₀_L2 : MemLp (fun ω ↦ (s₀ ω).g) 2 μ)
    (hx₀_L2 : MemLp (fun ω ↦ (s₀ ω).x) 2 μ)
    (hy₀_L2 : MemLp (fun ω ↦ (s₀ ω).y) 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hψ : IsMartingaleDifference ψ ℱ μ)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hψ_L2 : ∀ n, MemLp (ψ n) 2 μ)
    (hξ_cvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] =ᵐ[μ] fun _ ↦ Γ₁₁)
    (hψ_cvar : ∀ n, μ[fun ω ↦ ‖ψ n ω‖ ^ 2 | ℱ n] =ᵐ[μ] fun _ ↦ Γ₂₂)
    (hCβ : Cβ = 2 / μG)
    (hCα : Cα = 64 * L ^ 2 * (1 + L) ^ 4 / (μF * μG ^ 2))
    (hClam : Cα / min (1 / (24 * L))
        (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2))) ≤ Clam)
    (hh : 4 * Clam ≤ h) (k : ℕ) :
    let S := fun n ω ↦
      fastTSAIter F G (harmonicStep Clam h) (harmonicStep Clam h)
        (harmonicStep Cα h) (harmonicStep Cβ h) (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
    ∫ ω, lyapunov F G H yStar (S (k + 1) ω) ∂μ ≤
      h ^ 2 * (∫ ω, lyapunov F G H yStar (S 0 ω) ∂μ) / ((k : ℝ) + h + 1) ^ 2
        + Clam ^ 2 * (Γ₁₁ + Γ₂₂) / ((k : ℝ) + h + 1) := by
  have hξ_var : ∀ n, ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ ≤ Γ₁₁ := by
    intro n
    rw [← integral_condExp (ℱ.le n), integral_congr_ae (hξ_cvar n), integral_const,
      probReal_univ, one_smul]
  have hψ_var : ∀ n, ∫ ω, ‖ψ n ω‖ ^ 2 ∂μ ≤ Γ₂₂ := by
    intro n
    rw [← integral_condExp (ℱ.le n), integral_congr_ae (hψ_cvar n), integral_const,
      probReal_univ, one_smul]
  exact expected_lyapunov_harmonic_rate_of_integral_le hroot hlip hsm
    hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
    hξ hψ hξ_L2 hψ_L2 hξ_var hψ_var hCβ hCα hClam hh k

/-- Explicit `O(1/k)` mean-squared error bound for the slow iterate `y_k`. -/
theorem expected_y_sub_star_sq_rate
    {F G : E → E → E} {H : E → E} {xStar yStar : E} {L μF μG Γ₁₁ Γ₂₂ Cβ Cα Clam h : ℝ}
    (hroot : IsCoupledRoot F G xStar yStar)
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    {ξ ψ : ℕ → Ω → E} {s₀ : Ω → Iterate E}
    (hf₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).f))
    (hg₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).g))
    (hx₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).x))
    (hy₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).y))
    (hf₀_L2 : MemLp (fun ω ↦ (s₀ ω).f) 2 μ)
    (hg₀_L2 : MemLp (fun ω ↦ (s₀ ω).g) 2 μ)
    (hx₀_L2 : MemLp (fun ω ↦ (s₀ ω).x) 2 μ)
    (hy₀_L2 : MemLp (fun ω ↦ (s₀ ω).y) 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hψ : IsMartingaleDifference ψ ℱ μ)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hψ_L2 : ∀ n, MemLp (ψ n) 2 μ)
    (hξ_cvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] =ᵐ[μ] fun _ ↦ Γ₁₁)
    (hψ_cvar : ∀ n, μ[fun ω ↦ ‖ψ n ω‖ ^ 2 | ℱ n] =ᵐ[μ] fun _ ↦ Γ₂₂)
    (hCβ : Cβ = 2 / μG)
    (hCα : Cα = 64 * L ^ 2 * (1 + L) ^ 4 / (μF * μG ^ 2))
    (hClam : Cα / min (1 / (24 * L))
        (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2))) ≤ Clam)
    (hh : 4 * Clam ≤ h) (k : ℕ) :
    let S := fun n ω ↦
      fastTSAIter F G (harmonicStep Clam h) (harmonicStep Clam h)
        (harmonicStep Cα h) (harmonicStep Cβ h) (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
    ∫ ω, ‖(S (k + 1) ω).y - yStar‖ ^ 2 ∂μ ≤
      h ^ 2 * (∫ ω, lyapunov F G H yStar (S 0 ω) ∂μ) / ((k : ℝ) + h + 1) ^ 2
        + Clam ^ 2 * (Γ₁₁ + Γ₂₂) / ((k : ℝ) + h + 1) := by
  let S : ℕ → Ω → Iterate E := fun n ω ↦
    fastTSAIter F G (harmonicStep Clam h) (harmonicStep Clam h)
      (harmonicStep Cα h) (harmonicStep Cβ h) (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
  rcases residuals_and_lyapunov_integrable hlip
      (harmonicStep Clam h) (harmonicStep Clam h) (harmonicStep Cα h) (harmonicStep Cβ h)
      hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
      hξ hψ hξ_L2 hψ_L2 (k + 1) with ⟨_, _, _, _, _, _, _, hyh2, _, hVi⟩
  have hy_int : Integrable (fun ω ↦ ‖(S (k + 1) ω).y - yStar‖ ^ 2) μ := by
    simpa only [yHat_apply] using hyh2.integrable_norm_pow (by norm_num)
  refine le_trans (integral_mono hy_int hVi fun ω ↦ norm_y_sub_star_sq_le_lyapunov _ _ _ _ _) ?_
  exact expected_lyapunov_harmonic_rate hroot hlip hsm
    hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
    hξ hψ hξ_L2 hψ_L2 hξ_cvar hψ_cvar hCβ hCα hClam hh k

/-- Explicit `O(1/k)` mean-squared error bound for the fast iterate `x_k`. -/
theorem expected_x_sub_star_sq_rate
    {F G : E → E → E} {H : E → E} {xStar yStar : E} {L μF μG Γ₁₁ Γ₂₂ Cβ Cα Clam h : ℝ}
    (hroot : IsCoupledRoot F G xStar yStar)
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    {ξ ψ : ℕ → Ω → E} {s₀ : Ω → Iterate E}
    (hf₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).f))
    (hg₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).g))
    (hx₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).x))
    (hy₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).y))
    (hf₀_L2 : MemLp (fun ω ↦ (s₀ ω).f) 2 μ)
    (hg₀_L2 : MemLp (fun ω ↦ (s₀ ω).g) 2 μ)
    (hx₀_L2 : MemLp (fun ω ↦ (s₀ ω).x) 2 μ)
    (hy₀_L2 : MemLp (fun ω ↦ (s₀ ω).y) 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hψ : IsMartingaleDifference ψ ℱ μ)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hψ_L2 : ∀ n, MemLp (ψ n) 2 μ)
    (hξ_cvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] =ᵐ[μ] fun _ ↦ Γ₁₁)
    (hψ_cvar : ∀ n, μ[fun ω ↦ ‖ψ n ω‖ ^ 2 | ℱ n] =ᵐ[μ] fun _ ↦ Γ₂₂)
    (hCβ : Cβ = 2 / μG)
    (hCα : Cα = 64 * L ^ 2 * (1 + L) ^ 4 / (μF * μG ^ 2))
    (hClam : Cα / min (1 / (24 * L))
        (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2))) ≤ Clam)
    (hh : 4 * Clam ≤ h) (k : ℕ) :
    let S := fun n ω ↦
      fastTSAIter F G (harmonicStep Clam h) (harmonicStep Clam h)
        (harmonicStep Cα h) (harmonicStep Cβ h) (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
    ∫ ω, ‖(S (k + 1) ω).x - xStar‖ ^ 2 ∂μ ≤
      2 * max 1 (L ^ 2) *
        (h ^ 2 * (∫ ω, lyapunov F G H yStar (S 0 ω) ∂μ) / ((k : ℝ) + h + 1) ^ 2
          + Clam ^ 2 * (Γ₁₁ + Γ₂₂) / ((k : ℝ) + h + 1)) := by
  let S : ℕ → Ω → Iterate E := fun n ω ↦
    fastTSAIter F G (harmonicStep Clam h) (harmonicStep Clam h)
      (harmonicStep Cα h) (harmonicStep Cβ h) (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
  rcases stronglyAdapted_and_memLp_two_fastTSAIter hlip
      (harmonicStep Clam h) (harmonicStep Clam h) (harmonicStep Cα h) (harmonicStep Cβ h)
      hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
      hξ hψ hξ_L2 hψ_L2 (k + 1) with ⟨_, _, _, _, _, _, hx2, _⟩
  rcases residuals_and_lyapunov_integrable hlip
      (harmonicStep Clam h) (harmonicStep Clam h) (harmonicStep Cα h) (harmonicStep Cβ h)
      hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
      hξ hψ hξ_L2 hψ_L2 (k + 1) with ⟨_, _, _, _, _, _, _, _, _, hVi⟩
  have hx_int : Integrable (fun ω ↦ ‖(S (k + 1) ω).x - xStar‖ ^ 2) μ :=
    (hx2.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
  have h1 : ∫ ω, ‖(S (k + 1) ω).x - xStar‖ ^ 2 ∂μ ≤
      2 * max 1 (L ^ 2) * ∫ ω, lyapunov F G H yStar (S (k + 1) ω) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hx_int (hVi.const_mul _) fun ω ↦
      norm_x_sub_star_sq_le_lyapunov hlip (hroot.eq_H hlip hsm) (S (k + 1) ω)
  have hfac : 0 ≤ 2 * max 1 (L ^ 2) := by
    have : (1 : ℝ) ≤ max 1 (L ^ 2) := le_max_left _ _
    linarith
  exact le_trans h1 (mul_le_mul_of_nonneg_left
    (expected_lyapunov_harmonic_rate hroot hlip hsm
      hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
      hξ hψ hξ_L2 hψ_L2 hξ_cvar hψ_cvar hCβ hCα hClam hh k) hfac)

/-- Mean-squared convergence to zero of the Lyapunov process and both iterates `(x_k, y_k)` under
the harmonic step-size schedule. -/
theorem tendsto_expected_mse_zero
    {F G : E → E → E} {H : E → E} {xStar yStar : E} {L μF μG Γ₁₁ Γ₂₂ Cβ Cα Clam h : ℝ}
    (hroot : IsCoupledRoot F G xStar yStar)
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    {ξ ψ : ℕ → Ω → E} {s₀ : Ω → Iterate E}
    (hf₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).f))
    (hg₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).g))
    (hx₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).x))
    (hy₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ (s₀ ω).y))
    (hf₀_L2 : MemLp (fun ω ↦ (s₀ ω).f) 2 μ)
    (hg₀_L2 : MemLp (fun ω ↦ (s₀ ω).g) 2 μ)
    (hx₀_L2 : MemLp (fun ω ↦ (s₀ ω).x) 2 μ)
    (hy₀_L2 : MemLp (fun ω ↦ (s₀ ω).y) 2 μ)
    (hξ : IsMartingaleDifference ξ ℱ μ) (hψ : IsMartingaleDifference ψ ℱ μ)
    (hξ_L2 : ∀ n, MemLp (ξ n) 2 μ) (hψ_L2 : ∀ n, MemLp (ψ n) 2 μ)
    (hξ_cvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] =ᵐ[μ] fun _ ↦ Γ₁₁)
    (hψ_cvar : ∀ n, μ[fun ω ↦ ‖ψ n ω‖ ^ 2 | ℱ n] =ᵐ[μ] fun _ ↦ Γ₂₂)
    (hCβ : Cβ = 2 / μG)
    (hCα : Cα = 64 * L ^ 2 * (1 + L) ^ 4 / (μF * μG ^ 2))
    (hClam : Cα / min (1 / (24 * L))
        (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2))) ≤ Clam)
    (hh : 4 * Clam ≤ h) :
    let S := fun n ω ↦
      fastTSAIter F G (harmonicStep Clam h) (harmonicStep Clam h)
        (harmonicStep Cα h) (harmonicStep Cβ h) (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
    Tendsto (fun k ↦ ∫ ω, lyapunov F G H yStar (S k ω) ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ ω, ‖(S k ω).x - xStar‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ∫ ω, ‖(S k ω).y - yStar‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let S : ℕ → Ω → Iterate E := fun n ω ↦
    fastTSAIter F G (harmonicStep Clam h) (harmonicStep Clam h)
      (harmonicStep Cα h) (harmonicStep Cβ h) (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
  let a : ℝ := h ^ 2 * ∫ ω, lyapunov F G H yStar (S 0 ω) ∂μ
  let b : ℝ := Clam ^ 2 * (Γ₁₁ + Γ₂₂)
  have hden_top : Tendsto (fun k : ℕ ↦ (k : ℝ) + h + 1) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
  have hinv_zero : Tendsto (fun k : ℕ ↦ ((k : ℝ) + h + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden_top
  have hinv_sq_zero : Tendsto (fun k : ℕ ↦ (((k : ℝ) + h + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow, zero_pow (by norm_num : 2 ≠ 0)] using hinv_zero.pow 2
  have hbound_zero : Tendsto
      (fun k : ℕ ↦ a / ((k : ℝ) + h + 1) ^ 2 + b / ((k : ℝ) + h + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ a / ((k : ℝ) + h + 1) ^ 2) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hinv_sq_zero.const_mul a
    have h2 : Tendsto (fun k : ℕ ↦ b / ((k : ℝ) + h + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hinv_zero.const_mul b
    simpa only [add_zero] using h1.add h2
  have hV_shift : Tendsto (fun k ↦ ∫ ω, lyapunov F G H yStar (S (k + 1) ω) ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ integral_nonneg fun ω ↦ lyapunov_nonneg _ _ _ _ _)
      (expected_lyapunov_harmonic_rate hroot hlip hsm
        hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
        hξ hψ hξ_L2 hψ_L2 hξ_cvar hψ_cvar hCβ hCα hClam hh)
      hbound_zero
  have hy_shift : Tendsto (fun k ↦ ∫ ω, ‖(S (k + 1) ω).y - yStar‖ ^ 2 ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _)
      (expected_y_sub_star_sq_rate hroot hlip hsm
        hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
        hξ hψ hξ_L2 hψ_L2 hξ_cvar hψ_cvar hCβ hCα hClam hh)
      hbound_zero
  have hx_shift : Tendsto (fun k ↦ ∫ ω, ‖(S (k + 1) ω).x - xStar‖ ^ 2 ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ integral_nonneg fun ω ↦ sq_nonneg _)
      (expected_x_sub_star_sq_rate hroot hlip hsm
        hf₀_meas hg₀_meas hx₀_meas hy₀_meas hf₀_L2 hg₀_L2 hx₀_L2 hy₀_L2
        hξ hψ hξ_L2 hψ_L2 hξ_cvar hψ_cvar hCβ hCα hClam hh)
      (by simpa only [mul_zero] using hbound_zero.const_mul (2 * max 1 (L ^ 2)))
  exact ⟨(tendsto_add_atTop_iff_nat 1).mp hV_shift,
    (tendsto_add_atTop_iff_nat 1).mp hx_shift,
    (tendsto_add_atTop_iff_nat 1).mp hy_shift⟩

end HarmonicConvergenceProb

end HarmonicRate

end Papers.arxiv_2401_12764

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Sifan Yang, Yibo Wang, Lijun
   Zhang, "Adaptive Variance Reduction for Stochastic Optimization under Weaker Assumptions",
   arXiv:2406.01959 (arXiv:2406.01959v1), https://arxiv.org/abs/2406.01959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.AdaptivePowerSum
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2406_01959.SVRG.Recursion

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Adaptive SVRG-STORM for Finite-Sum Non-Convex Optimization

This module completes the formalization of the SVRG-type adaptive STORM method (`Algorithm 4` /
`alg:fs+`) from Appendix D.1 of Jiang, Yang, Wang, and Zhang, *Adaptive Variance Reduction for
Stochastic Optimization under Weaker Assumptions* (`arXiv:2406.01959v1`), building on
`Papers.arxiv_2406_01959.SVRG.Recursion`:

1. **Self-bounding step-sum and `L^{1-α}` absorption (`svrgStorm_step_sum_le`,
   `svrgStorm_absorb_le`)**: combines smooth descent with error, the weighted STORM recursion, and
   `Lemma SVRG+++` to absorb `𝔼[((√n)⁻¹ ∑_{t < T} ‖v_t‖^2)^{1-α}]`.
2. **Convergence guarantees (`svrgStorm_avg_rate_explicit`, `svrgStorm_rate_explicit`,
   `svrgStorm_rate`)**: explicit and scaling
   `O(n^{1/4} T^{-1/2} (Δ_F^{1/(2(1-α))} + L^{1/(2α)}))` convergence bounds for randomized uniform
   stopping, valid for all `Δ_F, L ≥ 0` and `0 < α < 1/3`.
3. **Nontrivial two-component witness (`exists_nontrivial_svrgStorm_witness`)**: a concrete
   non-interpolating finite sum on `ℝ` (`n = 2`) with explicit product probability space over
   arbitrary finite horizon `T ≥ 1`.

## Main declarations

* `Papers.arxiv_2406_01959.svrgStormAbsorbConst`, `Papers.arxiv_2406_01959.svrgStormErrCoeff`,
  `Papers.arxiv_2406_01959.svrgStormExplicitConst`,
  `Papers.arxiv_2406_01959.svrgStormAsympConst`:
  explicit and asymptotic absorption/rate constants.
* `Papers.arxiv_2406_01959.svrgStorm_step_sum_le`,
  `Papers.arxiv_2406_01959.svrgStorm_absorb_le`,
  `Papers.arxiv_2406_01959.svrgStorm_avg_rate_explicit`,
  `Papers.arxiv_2406_01959.svrgStorm_rate_explicit`,
  `Papers.arxiv_2406_01959.svrgStorm_rate`:
  step-sum absorption and `O(n^{1/4} T^{-1/2} (Δ_F^{1/(2(1-α))} + L^{1/(2α)}))` convergence rates.
* `Papers.arxiv_2406_01959.exists_nontrivial_svrgStorm_witness`:
  concrete non-interpolating `n = 2` witness on `ℝ` for every horizon `T ≥ 1`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2406.01959v1`, Section 5,
Appendix D, and Appendix D.1 `\label{SVRG}`):

* Algorithm `\label{alg:fs+}`, error recursion, and `Lemma SVRG+++`:
  re-exported from `Papers.arxiv_2406_01959.SVRG.Recursion`.
* Appendix D.1 convergence theorem:
  `svrgStorm_rate_explicit`, `svrgStorm_rate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_01959

section ConvergenceRates

/-- Combined absorption constant `C₃` for SVRG-STORM (`M = √n`, `q = n`, `β = n⁻¹`, `0 < α < 1/3`):
`adaptivePowerAbsorbConst α (2 * Δ_F) (4 * L^2) L`. -/
noncomputable def svrgStormAbsorbConst (α L Δ_F : ℝ) : ℝ :=
  Optimization.adaptivePowerAbsorbConst α (2 * Δ_F) (4 * L ^ 2) L

/-- Definitional formula for `svrgStormAbsorbConst`. -/
theorem svrgStormAbsorbConst_def (α L Δ_F : ℝ) :
    svrgStormAbsorbConst α L Δ_F =
      Optimization.adaptivePowerAbsorbConst α (2 * Δ_F) (4 * L ^ 2) L := rfl

private lemma svrgStormAbsorbConst_nonneg {α L Δ_F : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hL : 0 ≤ L) (hΔ : 0 ≤ Δ_F) : 0 ≤ svrgStormAbsorbConst α L Δ_F :=
  Optimization.adaptivePowerAbsorbConst_nonneg hα0 hα1 (by positivity) (by positivity) hL

/-- Explicit `α`-dependent error-absorption coefficient for SVRG-STORM. -/
noncomputable def svrgStormErrCoeff (α : ℝ) : ℝ :=
  (α / (1 - α)) * ((2 * (1 - 2 * α)) / (1 - α)) ^ ((1 - 2 * α) / α) *
    (4 / (1 - 2 * α)) ^ ((1 - α) / α)

/-- Definitional formula for `svrgStormErrCoeff`. -/
theorem svrgStormErrCoeff_def (α : ℝ) : svrgStormErrCoeff α =
    (α / (1 - α)) * ((2 * (1 - 2 * α)) / (1 - α)) ^ ((1 - 2 * α) / α) *
      (4 / (1 - 2 * α)) ^ ((1 - α) / α) := rfl

private lemma svrgStormErrCoeff_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    0 ≤ svrgStormErrCoeff α := by
  have : 0 < 1 - α := by linarith
  have : 0 < 1 - 2 * α := by linarith
  rw [svrgStormErrCoeff_def]; positivity

/-- Explicit `(L, Δ_F, α)` prefactor in the non-asymptotic SVRG-STORM convergence bound. -/
noncomputable def svrgStormExplicitConst (α L Δ_F : ℝ) : ℝ :=
  (2 * svrgStormAbsorbConst α L Δ_F) ^ (1 / (2 * (1 - α))) +
    Real.sqrt (svrgStormErrCoeff α * L ^ (1 / α) + L * svrgStormAbsorbConst α L Δ_F)

/-- Definitional formula for `svrgStormExplicitConst`. -/
theorem svrgStormExplicitConst_def (α L Δ_F : ℝ) : svrgStormExplicitConst α L Δ_F =
    (2 * svrgStormAbsorbConst α L Δ_F) ^ (1 / (2 * (1 - α))) +
      Real.sqrt (svrgStormErrCoeff α * L ^ (1 / α) + L * svrgStormAbsorbConst α L Δ_F) := rfl

/-- Purely `α`-dependent asymptotic constant in the SVRG-STORM convergence rate. -/
noncomputable def svrgStormAsympConst (α : ℝ) : ℝ :=
  (4 + 2 * Optimization.adaptivePowerAbsorbConst α 0 4 1) ^ (1 / (2 * (1 - α))) +
    Real.sqrt (svrgStormErrCoeff α + 2 + Optimization.adaptivePowerAbsorbConst α 0 4 1)

/-- Definitional formula for `svrgStormAsympConst`. -/
theorem svrgStormAsympConst_def (α : ℝ) : svrgStormAsympConst α =
    (4 + 2 * Optimization.adaptivePowerAbsorbConst α 0 4 1) ^ (1 / (2 * (1 - α))) +
      Real.sqrt (svrgStormErrCoeff α + 2 + Optimization.adaptivePowerAbsorbConst α 0 4 1) := rfl

/-- **SVRG-STORM step-sum descent bound**: with `M = √n`, `q = n`, and `β = n⁻¹`,
`∑ t < T, 𝔼[η_t ‖v_t‖^2] ≤ 2 Δ_F + 4 L^2 ∑ t < T, 𝔼[(η_t^3 / β) ‖v_t‖^2] +
L ∑ t < T, 𝔼[η_t^2 ‖v_t‖^2]`. -/
theorem svrgStorm_step_sum_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} (hn : 0 < n) {L α f_star Δ_F : ℝ} (hα : 0 < α)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (hf_min : ∀ y, f_star ≤ TauCeti.finiteSumObj f y)
    {x₀ : H} (hinit : TauCeti.finiteSumObj f x₀ - f_star ≤ Δ_F)
    {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P) {T : ℕ}
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) :
    let M : ℝ := Real.sqrt (n : ℝ)
    let β : ℝ := (n : ℝ)⁻¹
    let v := fun k ω ↦ svrgStormV gradf n M α β x₀ (fun j ↦ idx j ω) k
    let η := fun k ω ↦ svrgStormStepSize gradf n M α β x₀ (fun j ↦ idx j ω) k
    ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖v t ω‖ ^ 2 ∂P ≤
      2 * Δ_F + 4 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, (η t ω ^ 3 / β) * ‖v t ω‖ ^ 2 ∂P +
        L * ∑ t ∈ Finset.range T, ∫ ω, η t ω ^ 2 * ‖v t ω‖ ^ 2 ∂P := by
  let M : ℝ := Real.sqrt (n : ℝ); let β : ℝ := (n : ℝ)⁻¹
  let x := fun k ω ↦ svrgStormX gradf n M α β x₀ (fun j ↦ idx j ω) k
  let v := fun k ω ↦ svrgStormV gradf n M α β x₀ (fun j ↦ idx j ω) k
  let η := fun k ω ↦ svrgStormStepSize gradf n M α β x₀ (fun j ↦ idx j ω) k
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hi1 : ∀ t, Integrable (fun ω ↦ η t ω * ‖v t ω‖ ^ 2) P := fun t ↦ by
    simpa only [pow_one] using svrgStorm_step_sq_integrable (q := n) hn hsmooth hM_nn hα x₀ idx
      hidx_meas t 1 (β := β)
  have hi2 : ∀ t, Integrable (fun ω ↦ η t ω ^ 2 * ‖v t ω‖ ^ 2) P := fun t ↦
    svrgStorm_step_sq_integrable (q := n) hn hsmooth hM_nn hα x₀ idx hidx_meas t 2 (β := β)
  have hie : ∀ t, Integrable (fun ω ↦ η t ω * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2)
      P := fun t ↦ by
    simpa only [pow_one, svrgStormErr_def] using svrgStorm_pow_mul_integrable (q := n) hsmooth
      hM_nn hα x₀ idx hidx_meas t 1 ((svrgStorm_memLp (q := n) hn hsmooth hM_nn hα x₀ idx
        hidx_meas t).2.2.integrable_norm_pow (by norm_num)) (β := β)
  have hdesc : ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖v t ω‖ ^ 2 ∂P ≤
      2 * Δ_F + ∑ t ∈ Finset.range T,
          ∫ ω, η t ω * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2 ∂P +
        L * ∑ t ∈ Finset.range T, ∫ ω, η t ω ^ 2 * ‖v t ω‖ ^ 2 ∂P := by
    have hpt : ∀ ω, ∑ t ∈ Finset.range T, η t ω * ‖v t ω‖ ^ 2 ≤
        2 * Δ_F + ∑ t ∈ Finset.range T, η t ω * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2 +
          L * ∑ t ∈ Finset.range T, η t ω ^ 2 * ‖v t ω‖ ^ 2 := fun ω ↦ by
      have hsd := ProbabilityTheory.smooth_descent_with_error_sum_le
        (TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth)
        (fun t _ ↦ svrgStormX_succ gradf n M α β x₀ (fun j ↦ idx j ω) t)
        (fun t _ ↦ svrgStormStepSize_nonneg gradf n hM_nn α β x₀ (fun j ↦ idx j ω) t)
        hf_min (T := T)
      rw [svrgStormX_zero] at hsd; linarith [hsd, hinit]
    have hs1 := integrable_finsetSum (Finset.range T) fun t _ ↦ hi1 t
    have hs2 := integrable_finsetSum (Finset.range T) fun t _ ↦ hi2 t
    have hse := integrable_finsetSum (Finset.range T) fun t _ ↦ hie t
    have hsum_e : ∫ ω, (2 * Δ_F + ∑ t ∈ Finset.range T,
          η t ω * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2) ∂P =
        2 * Δ_F + ∑ t ∈ Finset.range T,
          ∫ ω, η t ω * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2 ∂P :=
      (integral_add (integrable_const _) hse).trans
        (by rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ fun t _ ↦ hie t])
    have hsum_all : ∫ ω, ((2 * Δ_F + ∑ t ∈ Finset.range T,
            η t ω * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2) +
          L * ∑ t ∈ Finset.range T, η t ω ^ 2 * ‖v t ω‖ ^ 2) ∂P =
        ∫ ω, (2 * Δ_F + ∑ t ∈ Finset.range T,
            η t ω * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2) ∂P +
          ∫ ω, L * ∑ t ∈ Finset.range T, η t ω ^ 2 * ‖v t ω‖ ^ 2 ∂P :=
      integral_add ((integrable_const _).add hse) (hs2.const_mul L)
    rw [← integral_finsetSum _ fun t _ ↦ hi1 t]
    refine (integral_mono hs1 (((integrable_const _).add hse).add (hs2.const_mul L)) hpt).trans_eq
      ?_
    change ∫ ω, ((2 * Δ_F + ∑ t ∈ Finset.range T,
          η t ω * ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2) +
        L * ∑ t ∈ Finset.range T, η t ω ^ 2 * ‖v t ω‖ ^ 2) ∂P = _
    rw [hsum_all, hsum_e, integral_const_mul, integral_finsetSum _ fun t _ ↦ hi2 t]
  have hwe := svrgStorm_weighted_error_sum_le (q := n) hn hM_nn hα (inv_pos.mpr hn_pos)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hn)) hsmooth x₀ hidx_meas hidx_indep hidx_unif
  have hep := svrgStorm_epoch_weighted_error_sum_le_sharp hn hM_nn hα hsmooth x₀ hidx_meas
    hidx_indep hidx_unif
  linarith


/-- **SVRG-STORM expectation absorption lemma**: for `0 < α < 1/3`, `M = √n`, `q = n`, `β = n⁻¹`,
`𝔼[((√n)⁻¹ ∑ t < T, ‖v_t‖^2)^{1-α}] ≤ 2 * svrgStormAbsorbConst α L Δ_F`. -/
theorem svrgStorm_absorb_le {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} (hn : 0 < n) {L α f_star Δ_F : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (hf_min : ∀ y, f_star ≤ TauCeti.finiteSumObj f y)
    {x₀ : H} (hinit : TauCeti.finiteSumObj f x₀ - f_star ≤ Δ_F)
    {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P) {T : ℕ}
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) :
    let M : ℝ := Real.sqrt (n : ℝ)
    let β : ℝ := (n : ℝ)⁻¹
    let v := fun k ω ↦ svrgStormV gradf n M α β x₀ (fun j ↦ idx j ω) k
    ∫ ω, (M⁻¹ * ∑ t ∈ Finset.range T, ‖v t ω‖ ^ 2) ^ (1 - α) ∂P ≤
      2 * svrgStormAbsorbConst α L Δ_F := by
  let M : ℝ := Real.sqrt (n : ℝ); let β : ℝ := (n : ℝ)⁻¹
  let v := fun k ω ↦ svrgStormV gradf n M α β x₀ (fun j ↦ idx j ω) k
  let η := fun k ω ↦ svrgStormStepSize gradf n M α β x₀ (fun j ↦ idx j ω) k
  let B : Ω → ℝ := fun ω ↦ M⁻¹ * ∑ t ∈ Finset.range T, ‖v t ω‖ ^ 2
  have hL : 0 ≤ L := (hsmooth ⟨0, hn⟩).nonneg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_ge : 1 ≤ M := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have h13α : 0 < 1 - 3 * α := by linarith
  obtain ⟨hY_int, _⟩ := svrgStorm_B_rpow_le (P := P) hn hα0 (by linarith) hsmooth x₀ hidx_meas
    T h1α le_rfl
  obtain ⟨hB3_int, hB3_jen⟩ := svrgStorm_B_rpow_le (P := P) hn hα0 (by linarith) hsmooth x₀
    hidx_meas T h13α (by linarith)
  obtain ⟨hB2_int, hB2_jen⟩ := svrgStorm_B_rpow_le (P := P) hn hα0 (by linarith) hsmooth x₀
    hidx_meas T h12α (by linarith)
  have hY_nn : 0 ≤ ∫ ω, B ω ^ (1 - α) ∂P := integral_nonneg fun _ ↦ Real.rpow_nonneg
    (mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) _
  have hlow : ∫ ω, B ω ^ (1 - α) ∂P ≤ ∑ t ∈ Finset.range T, ∫ ω, η t ω * ‖v t ω‖ ^ 2 ∂P := by
    have hi1 : ∀ t, Integrable (fun ω ↦ η t ω * ‖v t ω‖ ^ 2) P := fun t ↦ by
      simpa only [pow_one] using svrgStorm_step_sq_integrable (q := n) hn hsmooth hM_pos.le hα0 x₀
        idx hidx_meas t 1 (β := β)
    rw [← integral_finsetSum (Finset.range T) fun t _ ↦ hi1 t]
    exact integral_mono hY_int (integrable_finsetSum _ fun t _ ↦ hi1 t) fun ω ↦
      Optimization.sum_range_adaptivePowerStep_mul_ge hM_pos hα0 (by linarith)
        (fun _ ↦ sq_nonneg _) T
  have hcub_step : 4 * L ^ 2 * ∑ t ∈ Finset.range T, ∫ ω, (η t ω ^ 3 / β) * ‖v t ω‖ ^ 2 ∂P ≤
      (4 * L ^ 2 / (1 - 3 * α)) * (∫ ω, B ω ^ (1 - α) ∂P) ^ ((1 - 3 * α) / (1 - α)) := by
    have hi4 : ∀ t, Integrable (fun ω ↦ (η t ω ^ 3 / β) * ‖v t ω‖ ^ 2) P := fun t ↦ by
      simpa only [div_eq_mul_inv, mul_assoc, mul_comm β⁻¹] using
        (svrgStorm_step_sq_integrable (q := n) hn hsmooth hM_pos.le hα0 x₀ idx hidx_meas t 3
          (β := β)).const_mul β⁻¹
    have hcancel : (n : ℝ) * M ^ (1 - (3 : ℝ)) = 1 := by
      rw [show (1 - (3 : ℝ)) = -(2 : ℝ) by norm_num, Real.rpow_neg hM_pos.le, Real.rpow_two]
      dsimp only [M]; rw [Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne']
    have hpt : ∀ ω, 4 * L ^ 2 * ∑ t ∈ Finset.range T, (η t ω ^ 3 / β) * ‖v t ω‖ ^ 2 ≤
        (4 * L ^ 2 / (1 - 3 * α)) * B ω ^ (1 - 3 * α) := fun ω ↦ by
      have hk3 := Optimization.sum_range_adaptivePowerStep_pow_mul_le (k := 3) (by omega) hM_pos hα0
        (by norm_num; linarith) (a := fun k ↦ ‖v k ω‖ ^ 2) (fun _ ↦ sq_nonneg _) T
      push_cast at hk3
      have hrew : 4 * L ^ 2 * ∑ t ∈ Finset.range T, (η t ω ^ 3 / β) * ‖v t ω‖ ^ 2 =
          (4 * L ^ 2 * (n : ℝ)) * ∑ t ∈ Finset.range T, η t ω ^ 3 * ‖v t ω‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        dsimp only [β]; rw [div_eq_mul_inv, inv_inv]; ring
      rw [hrew]; refine (mul_le_mul_of_nonneg_left hk3 (by positivity)).trans_eq ?_
      calc (4 * L ^ 2 * (n : ℝ)) * ((1 / (1 - 3 * α)) * M ^ (1 - (3 : ℝ)) * B ω ^ (1 - 3 * α))
          = (4 * L ^ 2 / (1 - 3 * α)) * ((n : ℝ) * M ^ (1 - (3 : ℝ))) * B ω ^ (1 - 3 * α) := by
              ring
        _ = (4 * L ^ 2 / (1 - 3 * α)) * B ω ^ (1 - 3 * α) := by rw [hcancel, mul_one]
    have hm := integral_mono ((integrable_finsetSum (Finset.range T) fun t _ ↦ hi4 t).const_mul _)
      (hB3_int.const_mul _) hpt
    rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ hi4 t, integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hB3_jen (by positivity))
  have hquad_step : L * ∑ t ∈ Finset.range T, ∫ ω, η t ω ^ 2 * ‖v t ω‖ ^ 2 ∂P ≤
      (L / (1 - 2 * α)) * (∫ ω, B ω ^ (1 - α) ∂P) ^ ((1 - 2 * α) / (1 - α)) := by
    have hi2 : ∀ t, Integrable (fun ω ↦ η t ω ^ 2 * ‖v t ω‖ ^ 2) P := fun t ↦
      svrgStorm_step_sq_integrable (q := n) hn hsmooth hM_pos.le hα0 x₀ idx hidx_meas t 2
        (β := β)
    have hM_inv : M ^ (1 - (2 : ℝ)) ≤ 1 := by
      rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      exact inv_le_one_of_one_le₀ hM_ge
    have hpt : ∀ ω, L * ∑ t ∈ Finset.range T, η t ω ^ 2 * ‖v t ω‖ ^ 2 ≤
        (L / (1 - 2 * α)) * B ω ^ (1 - 2 * α) := fun ω ↦ by
      have hk2 := Optimization.sum_range_adaptivePowerStep_pow_mul_le (k := 2) (by omega) hM_pos hα0
        (by norm_num; linarith) (a := fun k ↦ ‖v k ω‖ ^ 2) (fun _ ↦ sq_nonneg _) T
      push_cast at hk2
      have h1 := mul_le_mul_of_nonneg_right hM_inv (by positivity :
        0 ≤ (1 / (1 - 2 * α)) * B ω ^ (1 - 2 * α))
      exact (mul_le_mul_of_nonneg_left hk2 hL).trans
        (((mul_le_mul_of_nonneg_left h1 hL).trans_eq' (by ring)).trans_eq (by ring))
    have hm := integral_mono ((integrable_finsetSum (Finset.range T) fun t _ ↦ hi2 t).const_mul L)
      (hB2_int.const_mul _) hpt
    rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ hi2 t, integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hB2_jen (by positivity))
  have hy3 := Optimization.mul_rpow_le_young (p := (1 - 3 * α) / (1 - α)) (q := 1) (ε := 1 / 4)
    (K := 4 * L ^ 2 / (1 - 3 * α)) (div_pos h13α h1α) ((div_lt_one h1α).mpr (by linarith))
    (by norm_num) (div_nonneg (by positivity) h13α.le) hY_nn
  have hy2 := Optimization.mul_rpow_le_young (p := (1 - 2 * α) / (1 - α)) (q := 1) (ε := 1 / 4)
    (K := L / (1 - 2 * α)) (div_pos h12α h1α) ((div_lt_one h1α).mpr (by linarith)) (by norm_num)
    (div_nonneg hL h12α.le) hY_nn
  have heq3 : 1 - (1 - 3 * α) / (1 - α) = (2 * α) / (1 - α) := by field_simp [h1α.ne']; ring
  have heq2 : 1 - (1 - 2 * α) / (1 - α) = α / (1 - α) := by field_simp [h1α.ne']; ring
  rw [heq3, div_one, one_mul, Real.rpow_one,
    show (1 - 3 * α) / (1 - α) / ((2 * α) / (1 - α)) = (1 - 3 * α) / (2 * α) by
      field_simp [h1α.ne', hα0.ne'],
    show (1 - 3 * α) / (1 - α) / (1 / 4 : ℝ) = 4 * (1 - 3 * α) / (1 - α) by
      field_simp [h1α.ne'],
    show (1 : ℝ) / ((2 * α) / (1 - α)) = (1 - α) / (2 * α) by field_simp [h1α.ne', hα0.ne']]
    at hy3
  rw [heq2, div_one, one_mul, Real.rpow_one,
    show (1 - 2 * α) / (1 - α) / (α / (1 - α)) = (1 - 2 * α) / α by
      field_simp [h1α.ne', hα0.ne'],
    show (1 - 2 * α) / (1 - α) / (1 / 4 : ℝ) = 4 * (1 - 2 * α) / (1 - α) by
      field_simp [h1α.ne'],
    show (1 : ℝ) / (α / (1 - α)) = (1 - α) / α by field_simp [h1α.ne', hα0.ne']] at hy2
  have hstep := svrgStorm_step_sum_le hn hα0 hsmooth hf_min hinit hidx_meas hidx_indep hidx_unif
    (T := T)
  rw [svrgStormAbsorbConst_def, Optimization.adaptivePowerAbsorbConst_def]
  linarith


private lemma svrgStorm_pow_scale_quarter {T n : ℕ} (hn : 0 < n) (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * Real.sqrt (T : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) =
      (n : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le,
    ← Real.rpow_neg_one (T : ℝ), ← Real.rpow_add hT_pos,
    show (-1 : ℝ) + 1 / 2 = -(1 / 2 : ℝ) by norm_num,
    show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num, Real.rpow_neg hT_pos.le,
    mul_comm, ← div_eq_mul_inv]

/-- **Explicit finite-horizon average convergence rate for SVRG-STORM**: for `0 < n`, `1 ≤ T`,
`0 < α < 1/3`, `M = √n`, `q = n`, `β = n⁻¹`,
`T⁻¹ ∑ t < T, 𝔼[‖∇F(x_t)‖] ≤ svrgStormExplicitConst α L Δ_F * (n^{1/4} / T^{1/2})`. -/
theorem svrgStorm_avg_rate_explicit {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n T : ℕ} (hn : 0 < n) (hT : 1 ≤ T) {L α f_star Δ_F : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (hf_min : ∀ y, f_star ≤ TauCeti.finiteSumObj f y)
    {x₀ : H} (hinit : TauCeti.finiteSumObj f x₀ - f_star ≤ Δ_F)
    {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P)
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹) :
    let M : ℝ := Real.sqrt (n : ℝ)
    let β : ℝ := (n : ℝ)⁻¹
    let x := fun k ω ↦ svrgStormX gradf n M α β x₀ (fun j ↦ idx j ω) k
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖TauCeti.finiteSumGrad gradf (x t ω)‖ ∂P ≤
      svrgStormExplicitConst α L Δ_F * ((n : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) := by
  let M : ℝ := Real.sqrt (n : ℝ); let β : ℝ := (n : ℝ)⁻¹
  let x := fun k ω ↦ svrgStormX gradf n M α β x₀ (fun j ↦ idx j ω) k
  let v := fun k ω ↦ svrgStormV gradf n M α β x₀ (fun j ↦ idx j ω) k
  let η := fun k ω ↦ svrgStormStepSize gradf n M α β x₀ (fun j ↦ idx j ω) k
  let B : Ω → ℝ := fun ω ↦ M⁻¹ * ∑ t ∈ Finset.range T, ‖v t ω‖ ^ 2
  have hL : 0 ≤ L := (hsmooth ⟨0, hn⟩).nonneg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hM_ge : 1 ≤ M := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have hmem := fun k ↦ svrgStorm_memLp (M := M) (P := P) (q := n) hn hsmooth hM_pos.le hα0
    (β := β) x₀ idx hidx_meas k
  have habs := svrgStorm_absorb_le hn hα0 hα1 hsmooth hf_min hinit hidx_meas hidx_indep
    hidx_unif (T := T)
  have hB_nn : ∀ ω, 0 ≤ B ω := fun ω ↦
    mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hv_int : ∀ t, Integrable (fun ω ↦ ‖v t ω‖) P := fun t ↦
    ((hmem t).2.1).norm.integrable one_le_two
  have he_int : ∀ t, Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖) P :=
    fun t ↦ ((hmem t).2.2).norm.integrable one_le_two
  have hF_int : ∀ t, Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad gradf (x t ω)‖) P := fun t ↦
    ((hmem t).2.1.add (hmem t).2.2).norm.integrable one_le_two |>.congr
      (Eventually.of_forall fun ω ↦ by
        dsimp only [x]; simp only [Pi.add_apply, svrgStormErr_def, add_sub_cancel])
  have htri_sum : ∑ t ∈ Finset.range T, ∫ ω, ‖TauCeti.finiteSumGrad gradf (x t ω)‖ ∂P ≤
      ∑ t ∈ Finset.range T, ∫ ω, ‖v t ω‖ ∂P +
        ∑ t ∈ Finset.range T, ∫ ω, ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ∂P := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [← integral_add (hv_int t) (he_int t)]
    exact integral_mono (hF_int t) ((hv_int t).add (he_int t)) fun ω ↦ by
      simpa [add_sub_cancel] using norm_add_le (v t ω) (TauCeti.finiteSumGrad gradf (x t ω) - v t ω)
  have hpieceA : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖v t ω‖ ∂P ≤
      (2 * svrgStormAbsorbConst α L Δ_F) ^ (1 / (2 * (1 - α))) *
        ((n : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) := by
    obtain ⟨hBh_int, hBh_jen⟩ := svrgStorm_B_rpow_le (P := P) hn hα0 (by linarith) hsmooth x₀
      hidx_meas T (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)
    have hm := integral_mono (integrable_finsetSum _ fun t _ ↦ hv_int t)
      (hBh_int.const_mul (Real.sqrt T * Real.sqrt M)) fun ω ↦ by
        have hS_eq : ∑ t ∈ Finset.range T, ‖v t ω‖ ^ 2 = M * B ω := by
          dsimp only [B]; field_simp [hM_pos.ne']
        exact (ProbabilityTheory.sum_range_norm_le_sqrt_mul_sum_sq (fun t ↦ v t ω) T).trans_eq
          (by rw [hS_eq, Real.sqrt_mul hM_pos.le, Real.sqrt_eq_rpow (B ω)]; dsimp only [B]; ring)
    rw [integral_finsetSum _ fun t _ ↦ hv_int t, integral_const_mul] at hm
    have hpow := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (hB_nn _) _) habs
      (by positivity : 0 ≤ 1 / (2 * (1 - α)))
    have hpow_eq : (1 / 2 : ℝ) / (1 - α) = 1 / (2 * (1 - α)) := by field_simp [h1α.ne']
    rw [hpow_eq] at hBh_jen
    calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖v t ω‖ ∂P
        ≤ (T : ℝ)⁻¹ * (Real.sqrt T * Real.sqrt M *
            (2 * svrgStormAbsorbConst α L Δ_F) ^ (1 / (2 * (1 - α)))) := by
          gcongr; exact hm.trans (mul_le_mul_of_nonneg_left (hBh_jen.trans hpow) (by positivity))
      _ = _ := by rw [← svrgStorm_pow_scale_quarter hn hT]; ring
  have hpieceB : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ω, ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ∂P ≤
      Real.sqrt (svrgStormErrCoeff α * L ^ (1 / α) + L * svrgStormAbsorbConst α L Δ_F) *
        ((n : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) := by
    have he2_int : ∀ t, Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2) P :=
      fun t ↦ ((hmem t).2.2).integrable_norm_pow (by norm_num)
    have hjen := ProbabilityTheory.integrable_and_integral_sqrt_le_sqrt_integral
      (X := fun ω ↦ ∑ t ∈ Finset.range T, ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2)
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (integrable_finsetSum (Finset.range T) fun t _ ↦ he2_int t)
    have hm := integral_mono (integrable_finsetSum _ fun t _ ↦ he_int t)
      (hjen.1.const_mul (Real.sqrt T)) fun ω ↦
        ProbabilityTheory.sum_range_norm_le_sqrt_mul_sum_sq
          (fun t ↦ TauCeti.finiteSumGrad gradf (x t ω) - v t ω) T
    rw [integral_finsetSum _ fun t _ ↦ he_int t, integral_const_mul] at hm
    rw [integral_finsetSum (Finset.range T) fun t _ ↦ he2_int t] at hjen
    have hcs_e := hm.trans (mul_le_mul_of_nonneg_left hjen.2 (Real.sqrt_nonneg _))
    have herr_sum_bd : ∑ t ∈ Finset.range T,
          ∫ ω, ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2 ∂P ≤
        M * (svrgStormErrCoeff α * L ^ (1 / α) + L * svrgStormAbsorbConst α L Δ_F) := by
      have hunw := svrgStorm_unweighted_error_sum_le hn hα0 hsmooth x₀ hidx_meas hidx_indep
        hidx_unif (T := T)
      rcases hL.eq_or_lt with rfl | hL_pos
      · have h0 : ∑ t ∈ Finset.range T,
            ∫ ω, ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ^ 2 ∂P ≤ 0 := by simpa using hunw
        simpa [one_div, Real.zero_rpow (inv_ne_zero hα0.ne')] using h0
      · obtain ⟨hB2_int, hB2_jen⟩ := svrgStorm_B_rpow_le (P := P) hn hα0 (by linarith) hsmooth x₀
          hidx_meas T h12α (by linarith)
        have hi2 : ∀ t, Integrable (fun ω ↦ η t ω ^ 2 * ‖v t ω‖ ^ 2) P := fun t ↦
          svrgStorm_step_sq_integrable (q := n) hn hsmooth hM_pos.le hα0 x₀ idx hidx_meas t 2
            (β := β)
        have hnsqrt : (n : ℝ) * M ^ (1 - (2 : ℝ)) = M := by
          rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one,
            ← Real.mul_self_sqrt hn_pos.le]; dsimp only [M]; field_simp [hM_pos.ne']
        have hpt : ∀ ω, 4 * (n : ℝ) * L ^ 2 * ∑ t ∈ Finset.range T, η t ω ^ 2 * ‖v t ω‖ ^ 2 ≤
            M * (L * ((4 * L / (1 - 2 * α)) * B ω ^ (1 - 2 * α))) := fun ω ↦ by
          have hk2 := Optimization.sum_range_adaptivePowerStep_pow_mul_le (k := 2) (by omega) hM_pos
            hα0 (by norm_num; linarith) (a := fun k ↦ ‖v k ω‖ ^ 2) (fun _ ↦ sq_nonneg _) T
          push_cast at hk2
          refine (mul_le_mul_of_nonneg_left hk2 (by positivity)).trans_eq ?_
          calc 4 * (n : ℝ) * L ^ 2 * ((1 / (1 - 2 * α)) * M ^ (1 - (2 : ℝ)) * B ω ^ (1 - 2 * α))
              = ((n : ℝ) * M ^ (1 - (2 : ℝ))) *
                  (L * ((4 * L / (1 - 2 * α)) * B ω ^ (1 - 2 * α))) := by ring
            _ = _ := by rw [hnsqrt]
        have hm2 := integral_mono ((integrable_finsetSum _ fun t _ ↦ hi2 t).const_mul _)
          ((hB2_int.const_mul _).const_mul _ |>.const_mul _) hpt
        rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun t _ ↦ hi2 t] at hm2
        have hY_nn : 0 ≤ ∫ ω, B ω ^ (1 - α) ∂P := integral_nonneg fun _ ↦
          Real.rpow_nonneg (hB_nn _) _
        have hy := Optimization.mul_rpow_le_young (p := (1 - 2 * α) / (1 - α)) (q := 1)
          (ε := 1 / 2) (K := 4 * L / (1 - 2 * α)) (div_pos h12α h1α)
          ((div_lt_one h1α).mpr (by linarith)) (by norm_num) (div_nonneg (by positivity) h12α.le)
          hY_nn
        have heq2 : 1 - (1 - 2 * α) / (1 - α) = α / (1 - α) := by field_simp [h1α.ne']; ring
        rw [heq2, div_one, one_mul, Real.rpow_one,
          show (1 - 2 * α) / (1 - α) / (α / (1 - α)) = (1 - 2 * α) / α by
            field_simp [h1α.ne', hα0.ne'],
          show (1 - 2 * α) / (1 - α) / (1 / 2 : ℝ) = 2 * (1 - 2 * α) / (1 - α) by
            field_simp [h1α.ne'],
          show (1 : ℝ) / (α / (1 - α)) = (1 - α) / α by field_simp [h1α.ne', hα0.ne']] at hy
        have hpowL : L * (4 * L / (1 - 2 * α)) ^ ((1 - α) / α) =
            (4 / (1 - 2 * α)) ^ ((1 - α) / α) * L ^ (1 / α) := by
          rw [show 4 * L / (1 - 2 * α) = (4 / (1 - 2 * α)) * L by ring,
            Real.mul_rpow (by positivity) hL_pos.le,
            show L * ((4 / (1 - 2 * α)) ^ ((1 - α) / α) * L ^ ((1 - α) / α)) =
              (4 / (1 - 2 * α)) ^ ((1 - α) / α) * (L * L ^ ((1 - α) / α)) by ring]
          congr 1; conv_lhs => lhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos]; congr 1; field_simp [hα0.ne']; ring
        have hscaled : L * ((4 * L / (1 - 2 * α)) * (∫ ω, B ω ^ (1 - α) ∂P) ^ ((1 - 2 * α) /
              (1 - α))) ≤
            svrgStormErrCoeff α * L ^ (1 / α) + L * svrgStormAbsorbConst α L Δ_F := by
          have h1 := mul_le_mul_of_nonneg_left hy hL_pos.le
          have h2 : L * ((α / (1 - α)) * (2 * (1 - 2 * α) / (1 - α)) ^ ((1 - 2 * α) / α) *
                (4 * L / (1 - 2 * α)) ^ ((1 - α) / α) +
                (1 / 2 : ℝ) * ∫ ω, B ω ^ (1 - α) ∂P) =
              svrgStormErrCoeff α * L ^ (1 / α) + (L / 2) * ∫ ω, B ω ^ (1 - α) ∂P := by
            rw [mul_add, svrgStormErrCoeff_def]; congr 1
            · calc L * ((α / (1 - α)) * (2 * (1 - 2 * α) / (1 - α)) ^ ((1 - 2 * α) / α) *
                      (4 * L / (1 - 2 * α)) ^ ((1 - α) / α))
                  = (α / (1 - α) * (2 * (1 - 2 * α) / (1 - α)) ^ ((1 - 2 * α) / α)) *
                      (L * (4 * L / (1 - 2 * α)) ^ ((1 - α) / α)) := by ring
                _ = _ := by rw [hpowL]; ring
            · ring
          rw [h2] at h1; nlinarith [mul_le_mul_of_nonneg_left habs hL_pos.le]
        exact hunw.trans (hm2.trans (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB2_jen (by positivity))
            hL_pos.le).trans hscaled) hM_pos.le))
    have hsqrt_e := (Real.sqrt_le_sqrt herr_sum_bd).trans_eq (Real.sqrt_mul hM_pos.le _)
    calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖TauCeti.finiteSumGrad gradf (x t ω) - v t ω‖ ∂P
        ≤ (T : ℝ)⁻¹ * (Real.sqrt T * (Real.sqrt M *
            Real.sqrt (svrgStormErrCoeff α * L ^ (1 / α) + L * svrgStormAbsorbConst α L Δ_F))) :=
          mul_le_mul_of_nonneg_left (hcs_e.trans (mul_le_mul_of_nonneg_left hsqrt_e
            (Real.sqrt_nonneg _))) (inv_nonneg.mpr hT_pos.le)
      _ = _ := by rw [← svrgStorm_pow_scale_quarter hn hT]; ring
  rw [svrgStormExplicitConst_def]
  have hcomb := (mul_le_mul_of_nonneg_left htri_sum (inv_nonneg.mpr hT_pos.le)).trans_eq
    (mul_add _ _ _)
  linarith [hcomb, hpieceA, hpieceB]

/-- **Explicit non-asymptotic SVRG-STORM convergence bound** with randomized uniform stopping
index `τ`. -/
theorem svrgStorm_rate_explicit {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n T : ℕ} (hn : 0 < n) (hT : 1 ≤ T) {L α f_star Δ_F : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (hf_min : ∀ y, f_star ≤ TauCeti.finiteSumObj f y)
    {x₀ : H} (hinit : TauCeti.finiteSumObj f x₀ - f_star ≤ Δ_F)
    {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P)
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹)
    {τ : Ω → Fin T} (hτ_meas : Measurable τ)
    (hτ_law : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹)
    (hτ_indep : IndepFun τ (fun ω k ↦ idx k ω) P) :
    let M : ℝ := Real.sqrt (n : ℝ)
    let β : ℝ := (n : ℝ)⁻¹
    let x := fun k ω ↦ svrgStormX gradf n M α β x₀ (fun j ↦ idx j ω) k
    ∫ ω, ‖TauCeti.finiteSumGrad gradf (x (τ ω).1 ω)‖ ∂P ≤
      svrgStormExplicitConst α L Δ_F * ((n : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) := by
  let M : ℝ := Real.sqrt (n : ℝ); let β : ℝ := (n : ℝ)⁻¹
  let x := fun k ω ↦ svrgStormX gradf n M α β x₀ (fun j ↦ idx j ω) k
  have hmem := fun k ↦ svrgStorm_memLp (M := M) (P := P) (q := n) hn hsmooth
    (Real.sqrt_nonneg _) hα0 (β := β) x₀ idx hidx_meas k
  have hF_int : ∀ t < T, Integrable (fun ω ↦ ‖TauCeti.finiteSumGrad gradf (x t ω)‖) P :=
    fun t _ ↦ ((hmem t).2.1.add (hmem t).2.2).norm.integrable one_le_two |>.congr
      (Eventually.of_forall fun ω ↦ by
        dsimp only [x]; simp only [Pi.add_apply, svrgStormErr_def, add_sub_cancel])
  have hFsmooth := TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  have hind : ∀ k : Fin T, IndepFun τ (fun ω ↦ ‖TauCeti.finiteSumGrad gradf (x k.1 ω)‖) P := by
    intro k
    have hx_sm := (svrgStorm_adapted (M := M) (α := α) (β := β) (q := n) hsmooth x₀
      (fun t (seq : ℕ → Fin n) ↦ seq t) measurable_pi_apply k.1).1.mono
      ((svrgFiltration (fun t (seq : ℕ → Fin n) ↦ seq t) measurable_pi_apply).le k.1)
    exact hτ_indep.comp measurable_id
      (hFsmooth.continuous_grad.comp_stronglyMeasurable hx_sm).norm.measurable
  dsimp only
  rw [ProbabilityTheory.integral_norm_grad_stopping_eq (gradf := TauCeti.finiteSumGrad gradf)
    (x := x) hτ_meas hτ_law hF_int hind]
  exact svrgStorm_avg_rate_explicit hn hT hα0 hα1 hsmooth hf_min hinit hidx_meas hidx_indep
    hidx_unif

private lemma svrgStormExplicitConst_le_asymp {α L Δ_F : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hL : 0 ≤ L) (hΔ : 0 ≤ Δ_F) :
    svrgStormExplicitConst α L Δ_F ≤
      svrgStormAsympConst α * (Δ_F ^ (1 / (2 * (1 - α))) + L ^ (1 / (2 * α))) := by
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have h13α : 0 < 1 - 3 * α := by linarith
  set A : ℝ := Δ_F ^ (1 / (2 * (1 - α))); set B : ℝ := L ^ (1 / (2 * α)); set M : ℝ := A + B
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hΔ _; have hB_nn : 0 ≤ B := Real.rpow_nonneg hL _
  have hM_nn : 0 ≤ M := add_nonneg hA_nn hB_nn
  have hΔ_eq : Δ_F = A ^ (2 * (1 - α)) := by
    dsimp only [A]; rw [← Real.rpow_mul hΔ, one_div_mul_cancel (by positivity), Real.rpow_one]
  have hL_eq : L = B ^ (2 * α) := by
    dsimp only [B]; rw [← Real.rpow_mul hL, one_div_mul_cancel (by positivity), Real.rpow_one]
  have hL_pow1 : L ^ ((1 - α) / α) = B ^ (2 * (1 - α)) := by
    rw [hL_eq, ← Real.rpow_mul hB_nn, show 2 * α * ((1 - α) / α) = 2 * (1 - α) by
      field_simp [hα0.ne']]
  have hL_pow2 : L ^ (1 / α) = B ^ 2 := by
    rw [hL_eq, ← Real.rpow_mul hB_nn, show 2 * α * (1 / α) = (2 : ℝ) by field_simp [hα0.ne'],
      Real.rpow_two]
  have hC0_nn : 0 ≤ Optimization.adaptivePowerAbsorbConst α 0 4 1 :=
    Optimization.adaptivePowerAbsorbConst_nonneg hα0 hα1 le_rfl (by norm_num) zero_le_one
  have hC3_le : svrgStormAbsorbConst α L Δ_F ≤
      (2 + Optimization.adaptivePowerAbsorbConst α 0 4 1) * M ^ (2 * (1 - α)) := by
    have hAM := Real.rpow_le_rpow hA_nn (le_add_of_nonneg_right hB_nn)
      (by positivity : 0 ≤ 2 * (1 - α))
    have hBM := Real.rpow_le_rpow hB_nn (le_add_of_nonneg_left hA_nn)
      (by positivity : 0 ≤ 2 * (1 - α))
    have hscale : Optimization.adaptivePowerAbsorbConst α 0 (4 * L ^ 2) L =
        Optimization.adaptivePowerAbsorbConst α 0 4 1 * L ^ ((1 - α) / α) := by
      rw [Optimization.adaptivePowerAbsorbConst_def, Optimization.adaptivePowerAbsorbConst_def,
        zero_add, zero_add]
      have h1 : (4 * L ^ 2 / (1 - 3 * α)) ^ ((1 - α) / (2 * α)) =
          (4 / (1 - 3 * α)) ^ ((1 - α) / (2 * α)) * L ^ ((1 - α) / α) := by
        rw [show 4 * L ^ 2 / (1 - 3 * α) = (4 / (1 - 3 * α)) * L ^ 2 by ring,
          Real.mul_rpow (by positivity) (sq_nonneg L), ← Real.rpow_two L, ← Real.rpow_mul hL,
          show (2 : ℝ) * ((1 - α) / (2 * α)) = (1 - α) / α by field_simp [hα0.ne']]
      have h2 : (L / (1 - 2 * α)) ^ ((1 - α) / α) =
          (1 / (1 - 2 * α)) ^ ((1 - α) / α) * L ^ ((1 - α) / α) := by
        rw [show L / (1 - 2 * α) = (1 / (1 - 2 * α)) * L by ring,
          Real.mul_rpow (by positivity) hL]
      rw [h1, h2]; ring
    have hsplit : svrgStormAbsorbConst α L Δ_F =
        2 * Δ_F + Optimization.adaptivePowerAbsorbConst α 0 (4 * L ^ 2) L := by
      rw [svrgStormAbsorbConst_def, Optimization.adaptivePowerAbsorbConst_def,
        Optimization.adaptivePowerAbsorbConst_def, zero_add]; ring
    rw [hsplit, hscale, hΔ_eq, hL_pow1]
    linarith [add_le_add (mul_le_mul_of_nonneg_left hAM zero_le_two)
      (mul_le_mul_of_nonneg_left hBM hC0_nn)]
  have hterm1 : (2 * svrgStormAbsorbConst α L Δ_F) ^ (1 / (2 * (1 - α))) ≤
      (4 + 2 * Optimization.adaptivePowerAbsorbConst α 0 4 1) ^ (1 / (2 * (1 - α))) * M := by
    have hpow := Real.rpow_le_rpow (mul_nonneg zero_le_two (svrgStormAbsorbConst_nonneg hα0 hα1 hL
      hΔ)) (by linarith : 2 * svrgStormAbsorbConst α L Δ_F ≤
        (4 + 2 * Optimization.adaptivePowerAbsorbConst α 0 4 1) * M ^ (2 * (1 - α)))
      (by positivity : (0 : ℝ) ≤ 1 / (2 * (1 - α)))
    refine hpow.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hM_nn _), ← Real.rpow_mul hM_nn,
      mul_one_div_cancel (by positivity : 2 * (1 - α) ≠ 0), Real.rpow_one]
  have hterm2 : Real.sqrt (svrgStormErrCoeff α * L ^ (1 / α) + L * svrgStormAbsorbConst α L Δ_F) ≤
      Real.sqrt (svrgStormErrCoeff α + 2 + Optimization.adaptivePowerAbsorbConst α 0 4 1) * M := by
    have hB2α := Real.rpow_le_rpow hB_nn (le_add_of_nonneg_left hA_nn) (by positivity : 0 ≤ 2 * α)
    have hLC3 : L * svrgStormAbsorbConst α L Δ_F ≤
        (2 + Optimization.adaptivePowerAbsorbConst α 0 4 1) * M ^ 2 := by
      calc L * svrgStormAbsorbConst α L Δ_F
          ≤ B ^ (2 * α) * ((2 + Optimization.adaptivePowerAbsorbConst α 0 4 1) *
              M ^ (2 * (1 - α))) := by rw [← hL_eq]; exact mul_le_mul_of_nonneg_left hC3_le hL
        _ ≤ M ^ (2 * α) * ((2 + Optimization.adaptivePowerAbsorbConst α 0 4 1) *
              M ^ (2 * (1 - α))) := mul_le_mul_of_nonneg_right hB2α (by positivity)
        _ = (2 + Optimization.adaptivePowerAbsorbConst α 0 4 1) * M ^ 2 := by
            rw [show M ^ (2 * α) * ((2 + Optimization.adaptivePowerAbsorbConst α 0 4 1) *
                  M ^ (2 * (1 - α))) =
                (2 + Optimization.adaptivePowerAbsorbConst α 0 4 1) *
                  (M ^ (2 * α) * M ^ (2 * (1 - α))) by ring,
              ← Real.rpow_add_of_nonneg hM_nn (by positivity) (by positivity),
              show 2 * α + 2 * (1 - α) = (2 : ℝ) by ring, Real.rpow_two]
    have hBM2 : B ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hB_nn (le_add_of_nonneg_left hA_nn) 2
    have herr_nn := svrgStormErrCoeff_nonneg hα0 (by linarith)
    have hrad : svrgStormErrCoeff α * L ^ (1 / α) + L * svrgStormAbsorbConst α L Δ_F ≤
        (svrgStormErrCoeff α + 2 + Optimization.adaptivePowerAbsorbConst α 0 4 1) * M ^ 2 := by
      rw [hL_pow2]; nlinarith [mul_le_mul_of_nonneg_left hBM2 herr_nn]
    exact (Real.sqrt_le_sqrt hrad).trans_eq
      (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM_nn])
  rw [svrgStormExplicitConst_def, svrgStormAsympConst_def]
  exact (add_le_add hterm1 hterm2).trans_eq (by ring)

/-- **SVRG-STORM finite-horizon convergence rate**: under `0 < n`, `1 ≤ T`, `0 < α < 1/3`,
`M = √n`, `q = n`, `β = n⁻¹`, `L`-smooth `f_i`, `f_star ≤ F`, `F(x₀) - f_star ≤ Δ_F`, i.i.d. uniform
`idx`, and independent uniform `τ : Ω → Fin T`,
`𝔼[‖∇F(x_τ)‖] ≤ svrgStormAsympConst α * (n^{1/4} / T^{1/2}) * (Δ_F^{1/(2(1-α))} + L^{1/(2α)})`. -/
theorem svrgStorm_rate {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n T : ℕ} (hn : 0 < n) (hT : 1 ≤ T) {L α f_star Δ_F : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (hf_min : ∀ y, f_star ≤ TauCeti.finiteSumObj f y)
    {x₀ : H} (hinit : TauCeti.finiteSumObj f x₀ - f_star ≤ Δ_F)
    {idx : ℕ → Ω → Fin n} (hidx_meas : ∀ t, Measurable (idx t))
    (hidx_indep : iIndepFun idx P)
    (hidx_unif : ∀ t < T, ∀ i : Fin n, P {ω | idx t ω = i} = ENNReal.ofReal (n : ℝ)⁻¹)
    {τ : Ω → Fin T} (hτ_meas : Measurable τ)
    (hτ_law : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal (T : ℝ)⁻¹)
    (hτ_indep : IndepFun τ (fun ω k ↦ idx k ω) P) :
    let M : ℝ := Real.sqrt (n : ℝ)
    let β : ℝ := (n : ℝ)⁻¹
    let x := fun k ω ↦ svrgStormX gradf n M α β x₀ (fun j ↦ idx j ω) k
    ∫ ω, ‖TauCeti.finiteSumGrad gradf (x (τ ω).1 ω)‖ ∂P ≤
      svrgStormAsympConst α * ((n : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) *
        (Δ_F ^ (1 / (2 * (1 - α))) + L ^ (1 / (2 * α))) := by
  have hΔ : 0 ≤ Δ_F := le_trans (sub_nonneg.mpr (hf_min x₀)) hinit
  have hexp := svrgStorm_rate_explicit hn hT hα0 hα1 hsmooth hf_min hinit hidx_meas hidx_indep
    hidx_unif hτ_meas hτ_law hτ_indep
  have hsc := svrgStormExplicitConst_le_asymp hα0 hα1 (hsmooth ⟨0, hn⟩).nonneg hΔ
  have hrate_nn : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) := by positivity
  exact hexp.trans ((mul_le_mul_of_nonneg_right hsc hrate_nn).trans_eq (by ring))

end ConvergenceRates

/-! ### 5. Nontrivial two-component finite-sum witness (`n = 2`) -/

section NonVacuityWitness

private noncomputable def svrgWitnessF : Fin 2 → ℝ → ℝ :=
  fun i x ↦ if i = 0 then 1 + Real.sin x else 1 - Real.cos x

private noncomputable def svrgWitnessGrad : Fin 2 → ℝ → ℝ :=
  fun i x ↦ if i = 0 then Real.cos x else Real.sin x

private lemma svrgWitness_smooth :
    ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (svrgWitnessF i) (svrgWitnessGrad i) := by
  have hf0 : svrgWitnessF 0 = fun x ↦ 1 + Real.sin x := rfl
  have hf1 : svrgWitnessF 1 = fun x ↦ 1 - Real.cos x :=
    funext fun x ↦ by simp [svrgWitnessF]
  intro i; fin_cases i
  · dsimp only
    refine ⟨zero_le_one, fun x ↦ ?_,
      fun x y ↦ by simpa [svrgWitnessGrad, dist_eq_norm, one_mul] using
        Real.lipschitzWith_cos.dist_le_mul x y⟩
    change HasFDerivAt (svrgWitnessF 0) (innerSL ℝ (svrgWitnessGrad 0 x)) x
    rw [hf0]
    refine ((hasDerivAt_const x 1).fun_add (Real.hasDerivAt_sin x)).hasFDerivAt.congr_fderiv ?_
    ext; simp [svrgWitnessGrad]
  · dsimp only
    refine ⟨zero_le_one, fun x ↦ ?_,
      fun x y ↦ by simpa [svrgWitnessGrad, dist_eq_norm, one_mul] using
        Real.lipschitzWith_sin.dist_le_mul x y⟩
    change HasFDerivAt (svrgWitnessF 1) (innerSL ℝ (svrgWitnessGrad 1 x)) x
    rw [hf1]
    refine ((hasDerivAt_const x 1).fun_sub (Real.hasDerivAt_cos x)).hasFDerivAt.congr_fderiv ?_
    ext; simp [svrgWitnessGrad]

/-- **Nontrivial two-component witness (`n = 2`)**: for every horizon `T ≥ 1`, there exist a
probability space, a genuinely non-convex, non-interpolating `1`-smooth finite sum `(f, gradf)` on
`ℝ` (`∇F(0) ≠ 0`), an i.i.d. uniform index stream, and an independent uniform stopping index `τ`
satisfying all hypotheses and the rate bound of `svrgStorm_rate`. -/
theorem exists_nontrivial_svrgStorm_witness (T : ℕ) (hT : 1 ≤ T) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (f : Fin 2 → ℝ → ℝ) (gradf : Fin 2 → ℝ → ℝ) (idx : ℕ → Ω → Fin 2) (τ : Ω → Fin T),
      ¬ ConvexOn ℝ Set.univ (TauCeti.finiteSumObj f) ∧
      TauCeti.finiteSumGrad gradf 0 ≠ 0 ∧
      (∀ x : ℝ, gradf 0 x ≠ 0 ∨ gradf 1 x ≠ 0) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (gradf i)) ∧
      (∀ y, (0 : ℝ) ≤ TauCeti.finiteSumObj f y) ∧
      TauCeti.finiteSumObj f 0 - 0 ≤ (1 / 2 : ℝ) ∧
      (∀ t, Measurable (idx t)) ∧ iIndepFun idx P ∧
      (∀ t < T, ∀ i : Fin 2, P {ω | idx t ω = i} = ENNReal.ofReal ((2 : ℝ)⁻¹)) ∧
      Measurable τ ∧ (∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal ((T : ℝ)⁻¹)) ∧
      IndepFun τ (fun ω k ↦ idx k ω) P ∧
      ∫ ω, ‖TauCeti.finiteSumGrad gradf
          (svrgStormX gradf 2 (Real.sqrt 2) (1 / 4) (2 : ℝ)⁻¹ 0
            (fun k ↦ idx k ω) (τ ω).1)‖ ∂P ≤
        svrgStormAsympConst (1 / 4) * ((2 : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ)) *
          ((1 / 2 : ℝ) ^ (1 / (2 * (1 - (1 / 4 : ℝ)))) +
            (1 : ℝ) ^ (1 / (2 * (1 / 4 : ℝ)))) := by
  let P₀ : Measure (ℕ → Fin 2) :=
    Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.uniformFinMeasure 2 (by omega))
  let ν : Measure (Fin T) := ProbabilityTheory.uniformFinMeasure T hT
  let Ω := (ℕ → Fin 2) × Fin T; let P : Measure Ω := P₀.prod ν
  let idx : ℕ → Ω → Fin 2 := fun t p ↦ p.1 t; let τ : Ω → Fin T := fun p ↦ p.2
  have hnonconv : ¬ ConvexOn ℝ Set.univ (TauCeti.finiteSumObj svrgWitnessF) := fun hc ↦ by
    have hmid := hc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * Real.pi))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, svrgWitnessF, Fin.isValue, ↓reduceIte,
      one_ne_zero, Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi,
      smul_eq_mul] at hmid
    rw [show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring,
      Real.sin_pi, Real.cos_pi] at hmid; norm_num at hmid
  have hgrad0 : TauCeti.finiteSumGrad svrgWitnessGrad 0 ≠ 0 := by
    simp [TauCeti.finiteSumGrad_def, svrgWitnessGrad]
  have hnonint : ∀ x : ℝ, svrgWitnessGrad 0 x ≠ 0 ∨ svrgWitnessGrad 1 x ≠ 0 := fun x ↦ by
    by_contra h; push Not at h
    have hsq := Real.cos_sq_add_sin_sq x
    simp only [svrgWitnessGrad, Fin.isValue, ↓reduceIte, one_ne_zero] at h
    rw [h.1, h.2] at hsq; norm_num at hsq
  have hmin : ∀ y, (0 : ℝ) ≤ TauCeti.finiteSumObj svrgWitnessF y := fun y ↦ by
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, svrgWitnessF, Fin.isValue, ↓reduceIte,
      one_ne_zero]; linarith [Real.neg_one_le_sin y, Real.cos_le_one y]
  have hinit : TauCeti.finiteSumObj svrgWitnessF 0 - 0 ≤ (1 / 2 : ℝ) := by
    simp [TauCeti.finiteSumObj_def, svrgWitnessF]
  have hidx_meas : ∀ t, Measurable (idx t) := fun t ↦ (measurable_pi_apply t).comp measurable_fst
  have hfst_mp : P.map Prod.fst = P₀ := by simp [P, Measure.map_fst_prod, measure_univ]
  have hidx_indep : iIndepFun idx P := by
    have h0 := TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.uniformFinMeasure 2 (by omega))
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h0 ⊢; intro S sets hsets
    have hinter : (⋂ i ∈ S, idx i ⁻¹' sets i) =
        Prod.fst ⁻¹' (⋂ i ∈ S, (fun x : ℕ → Fin 2 ↦ x i) ⁻¹' sets i) := by ext p; simp [idx]
    have hmeas_inter : MeasurableSet (⋂ i ∈ S, (fun x : ℕ → Fin 2 ↦ x i) ⁻¹' sets i) :=
      MeasurableSet.biInter (Finset.countable_toSet S) fun i hi ↦
        (measurable_pi_apply i) (hsets i hi)
    rw [hinter, ← Measure.map_apply measurable_fst hmeas_inter, hfst_mp, h0 S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [show idx i ⁻¹' sets i = Prod.fst ⁻¹' ((fun x : ℕ → Fin 2 ↦ x i) ⁻¹' sets i) from rfl,
      ← Measure.map_apply measurable_fst ((measurable_pi_apply i) (hsets i hi)), hfst_mp]
  have hidx_law : ∀ t < T, ∀ i : Fin 2, P {ω | idx t ω = i} = ENNReal.ofReal ((2 : ℝ)⁻¹) :=
    fun t _ i ↦ by
      rw [show {ω : Ω | idx t ω = i} = Prod.fst ⁻¹' ((fun x : ℕ → Fin 2 ↦ x t) ⁻¹' {i}) from rfl,
        ← Measure.map_apply measurable_fst ((measurable_pi_apply t) (measurableSet_singleton i)),
        hfst_mp, ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton i),
        Measure.infinitePi_map_eval, ProbabilityTheory.uniformFinMeasure_apply_singleton]
      simp [ENNReal.ofReal_inv_of_pos]
  have hτ_law : ∀ k : Fin T, P {ω | τ ω = k} = ENNReal.ofReal ((T : ℝ)⁻¹) := fun k ↦ by
    rw [show {ω : Ω | τ ω = k} = Prod.snd ⁻¹' {k} from rfl,
      ← Measure.map_apply measurable_snd (measurableSet_singleton k)]
    simp [P, ν, Measure.map_snd_prod, measure_univ,
      ProbabilityTheory.uniformFinMeasure_apply_singleton,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hT)]
  have hτ_indep : IndepFun τ (fun ω k ↦ idx k ω) P :=
    (indepFun_prod measurable_id measurable_id).symm
  refine ⟨Ω, inferInstance, P, inferInstance, svrgWitnessF, svrgWitnessGrad, idx, τ, hnonconv,
    hgrad0, hnonint, svrgWitness_smooth, hmin, hinit, hidx_meas, hidx_indep, hidx_law,
    measurable_snd, hτ_law, hτ_indep, ?_⟩
  simpa using svrgStorm_rate (α := 1 / 4) (by omega) hT (by norm_num) (by norm_num)
    svrgWitness_smooth hmin hinit hidx_meas hidx_indep hidx_law measurable_snd hτ_law hτ_indep

end NonVacuityWitness

end Papers.arxiv_2406_01959

end

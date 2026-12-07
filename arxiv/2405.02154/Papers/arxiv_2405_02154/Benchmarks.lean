module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roussel Desmond Nzoyem, David A. W. Barton,
   Tom Deakin, "Neural Context Flows for Meta-Learning of Dynamical Systems", arXiv:2405.02154
   (v6), https://arxiv.org/abs/2405.02154v6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2405_02154.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gen-Dynamics Uncertainty Metrics and Benchmark Dynamical Systems (`arXiv:2405.02154v6`)

Properties of the `Gen-Dynamics` trajectory and ensemble uncertainty metrics and formalizations of
the benchmark dynamical systems in Roussel Desmond Nzoyem, David A. W. Barton, and Tom Deakin,
*"Neural Context Flows for Meta-Learning of Dynamical Systems"* (`arXiv:2405.02154v6`), under
standard Lean axioms.

## Main declarations
- Metrics & UQ: `trajMSE_eq_zero_iff`, `innerLoss_eq_trajMSE_add_reg`, `trajMAPE_eq_zero_iff`,
  `ensembleMean_const`, `ensembleStdPop_eq_zero_iff`,
  `ensembleStdPaper_eq_sqrt_div_mul_ensembleStdPop`, `exists_ensembleStdPaper_ne_ensembleStdPop`,
  `coverageLevel_le_hundred`, `coverageLevel_mono_sigma`, `coverageLevel_eq_hundred_iff`,
  `relMSE_eq_zero_iff`, `uqMAPE_eq_zero_iff`.
- Benchmarks: `simplePendulumField`, `pendulumEnergy`, `hasDerivAt_pendulumEnergy`,
  `lotkaVolterraField`, `lotkaVolterraEquilibrium`, `lotkaVolterraIntegral`,
  `hasDerivAt_lotkaVolterraIntegral`, `glycolyticOscillatorField`,
  `contDiffAt_glycolyticOscillatorField_snd`, `glycolyticOscillatorField_hill_cancel_one_five`,
  `selkovField`, `selkovEquilibrium`, `selkov_det_fderiv_equilibrium`,
  `selkov_trace_fderiv_equilibrium`, `brusselatorReaction`, `brusselatorEquilibrium`,
  `brusselatorField`, `brusselatorField_const`, `sum_brusselatorField_total`,
  `brusselator_trace_fderiv_equilibrium`, `grayScottReaction`, `grayScottEquilibrium`,
  `grayScottField`, `grayScottField_const`, `sum_grayScottField`.

## Source correspondence
- `subsec:gen-dyn`, `subsec:uncertainty`, `eq:uqmse`, `eq:uqmape`, `eq:conflevel`, `eq:meanstd`,
  `tab:uq_metrics`, `fig:std_devs`: trajectory MSE/MAPE and ensemble UQ theorems.
- `subsec:sp`, `eq:simple_pendulum`: `simplePendulumField`, `pendulumEnergy`,
  `hasDerivAt_pendulumEnergy`, `pendulumEnergy_const_of_hasDerivAt`.
- `subsec:lv`, `eq:lotka_volterra`: `lotkaVolterraField`, `lotkaVolterraEquilibrium`,
  `lotkaVolterraIntegral`, `hasDerivAt_lotkaVolterraIntegral`.
- `tab:parameters`, `fig:gs_clusters`: `glycolyticOscillatorField`,
  `contDiffAt_glycolyticOscillatorField_snd`, `glycolyticOscillatorField_hill_cancel_one_five`.
- `fig:attractors`, `fig:selkov`, `fig:selkov_train_adapt_vis`: `selkovField`, `selkovEquilibrium`,
  `selkov_det_fderiv_equilibrium`, `selkov_trace_fderiv_equilibrium`,
  `selkov_trace_neg_at_regime_E`, `selkov_trace_pos_at_regime_L2`.
- `fig:sampleeffbt`, `tab:sota_results`: `brusselatorReaction`, `brusselatorEquilibrium`,
  `brusselatorField`, `brusselatorField_const`, `sum_brusselatorField_total`,
  `brusselator_trace_pos_iff`, `exists_brusselator_sq_gt_and_trace_neg`, `grayScottReaction`,
  `grayScottEquilibrium`, `grayScottField`, `grayScottField_const`, `sum_grayScottField`.

## Formalization Notes
- In `eq:meanstd`, dividing by `N` rather than `p` scales `ensembleStdPop` by
  `Real.sqrt ((p : ℝ) / N)` (`ensembleStdPaper_eq_sqrt_div_mul_ensembleStdPop`,
  `exists_ensembleStdPaper_ne_ensembleStdPop`).
- In `main.tex` (line 1846), the Brusselator oscillatory regime is
  written `B^2 > 1 + A^2`, whereas linear Hopf instability of `(A, B / A)` occurs at `B > 1 + A^2`
  (`brusselator_trace_pos_iff`, `exists_brusselator_sq_gt_and_trace_neg`).
-/

public section
namespace Papers.arxiv_2405_02154
open scoped BigOperators Matrix
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

private lemma sum_eq_zero_at {ι : Type*} [Fintype ι] {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i)
    (h : ∑ i, g i = 0) (i : ι) : g i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hg j).mp h i (Finset.mem_univ i)
section SumHelpers
variable {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
private lemma sum4_nonneg {f : ι₁ → ι₂ → ι₃ → ι₄ → ℝ} (hf : ∀ a b c d, 0 ≤ f a b c d) :
    0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := Finset.sum_nonneg fun _ _ ↦
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _ _ _ _
private lemma sum4_le {f g : ι₁ → ι₂ → ι₃ → ι₄ → ℝ} (h : ∀ a b c d, f a b c d ≤ g a b c d) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) ≤ ∑ a, ∑ b, ∑ c, ∑ d, g a b c d := Finset.sum_le_sum fun _ _ ↦
  Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ h _ _ _ _
private lemma sum4_const_one : (∑ _ : ι₁, ∑ _ : ι₂, ∑ _ : ι₃, ∑ _ : ι₄, (1 : ℝ)) =
    (Fintype.card ι₁ : ℝ) * Fintype.card ι₂ * Fintype.card ι₃ * Fintype.card ι₄ := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; ring
private lemma sum4_eq_zero_of_nonneg {f : ι₁ → ι₂ → ι₃ → ι₄ → ℝ} (hf : ∀ a b c d, 0 ≤ f a b c d)
    (hsum : (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = 0) (a : ι₁) (b : ι₂) (c : ι₃) (d : ι₄) :
    f a b c d = 0 := by
  have h1 := sum_eq_zero_at (fun a' ↦ Finset.sum_nonneg fun b' _ ↦ Finset.sum_nonneg fun c' _ ↦
    Finset.sum_nonneg fun d' _ ↦ hf a' b' c' d') hsum a
  have h2 := sum_eq_zero_at (fun b' ↦ Finset.sum_nonneg fun c' _ ↦
    Finset.sum_nonneg fun d' _ ↦ hf a b' c' d') h1 b
  exact sum_eq_zero_at (hf a b c)
    (sum_eq_zero_at (fun c' ↦ Finset.sum_nonneg fun d' _ ↦ hf a b c' d') h2 c) d
private lemma sum4_eq_card_iff_of_le_one {f : ι₁ → ι₂ → ι₃ → ι₄ → ℝ}
    (hf : ∀ a b c d, f a b c d ≤ 1) : (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) =
      (Fintype.card ι₁ : ℝ) * Fintype.card ι₂ * Fintype.card ι₃ * Fintype.card ι₄ ↔
      ∀ a b c d, f a b c d = 1 := by
  rw [← sum4_const_one]; refine ⟨fun h a b c d ↦ ?_, fun h ↦ by simp_rw [h]⟩
  have h0 : (∑ a', ∑ b', ∑ c', ∑ d', (1 - f a' b' c' d')) = 0 := by
    simp only [Finset.sum_sub_distrib]; linarith
  linarith [sum4_eq_zero_of_nonneg (fun a' b' c' d' ↦ sub_nonneg.mpr (hf a' b' c' d')) h0 a b c d]
end SumHelpers

/-! ### Gen-Dynamics trajectory metrics -/

section TrajectoryMetrics
variable {N d d_ξ d_θ : ℕ}
/-- Nonnegativity of trajectory Mean Squared Error `trajMSE`. -/
theorem trajMSE_nonneg (x x_hat : Fin N → Euc d) : 0 ≤ trajMSE x x_hat := by
  rw [trajMSE_apply]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- `trajMSE` vanishes on identical discrete trajectories. -/
@[grind =] theorem trajMSE_self (x : Fin N → Euc d) : trajMSE x x = 0 := by simp [trajMSE_apply]
/-- Symmetry of trajectory Mean Squared Error `trajMSE`. -/
theorem trajMSE_symm (x x_hat : Fin N → Euc d) : trajMSE x x_hat = trajMSE x_hat x := by
  rw [trajMSE_apply, trajMSE_apply]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev]
/-- For `0 < N` and `0 < d`, `trajMSE x x_hat = 0` if and only if `x = x_hat`. -/
theorem trajMSE_eq_zero_iff (hN : 0 < N) (hd : 0 < d) (x x_hat : Fin N → Euc d) :
    trajMSE x x_hat = 0 ↔ x = x_hat := by
  have hNd : (0 : ℝ) < (N : ℝ) * d := by positivity
  refine ⟨fun h ↦ funext fun n ↦ ?_, fun h ↦ h ▸ trajMSE_self x⟩; rw [trajMSE_apply] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (sum_eq_zero_at (fun _ ↦ sq_nonneg _)
    ((mul_eq_zero.mp h).resolve_left (inv_ne_zero hNd.ne')) n)))
/-- Decomposition of `innerLoss` along `t_grid` into `trajMSE` plus regularization terms. -/
theorem innerLoss_eq_trajMSE_add_reg (lam1 lam2 : ℝ) (t_grid : Fin N → ℝ)
    (x_hat x_true : ℝ → Euc d) (ξ_e : Euc d_ξ) (θ : Euc d_θ) :
    innerLoss N d d_ξ d_θ lam1 lam2 t_grid x_hat x_true ξ_e θ =
      trajMSE (x_true ∘ t_grid) (x_hat ∘ t_grid) + (lam1 / d_ξ) * EuclideanSpace.l1Norm ξ_e +
        (lam2 / d_θ) * ‖θ‖ ^ 2 := by rw [innerLoss_apply, trajMSE_symm, trajMSE_apply]; rfl
/-- Nonnegativity of trajectory Mean Absolute Percentage Error `trajMAPE`. -/
theorem trajMAPE_nonneg (x x_hat : Fin N → Euc d) : 0 ≤ trajMAPE x x_hat := by
  rw [trajMAPE_apply]; exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
/-- `trajMAPE` vanishes on identical discrete trajectories. -/
@[grind =] theorem trajMAPE_self (x : Fin N → Euc d) : trajMAPE x x = 0 := by simp [trajMAPE_apply]
/-- For `0 < N`, `0 < d`, and `∀ n k, x n k ≠ 0`, `trajMAPE x x_hat = 0` iff `x = x_hat`. -/
theorem trajMAPE_eq_zero_iff (hN : 0 < N) (hd : 0 < d) {x x_hat : Fin N → Euc d}
    (hx : ∀ n : Fin N, ∀ k : Fin d, x n k ≠ 0) : trajMAPE x x_hat = 0 ↔ x = x_hat := by
  have hNd : (0 : ℝ) < (N : ℝ) * d := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ trajMAPE_self x⟩; rw [trajMAPE_apply] at h; ext n k
  have hk := sum_eq_zero_at (fun _ ↦ abs_nonneg _) (sum_eq_zero_at
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    ((mul_eq_zero.mp h).resolve_left (div_ne_zero (by norm_num) hNd.ne')) n) k
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (abs_eq_zero.mp hk)).resolve_right (hx n k))
end TrajectoryMetrics
/-! ### Ensemble uncertainty estimation metrics -/
section UncertaintyMetrics
variable {m S p N d : ℕ}
/-- When `0 < p`, the empirical ensemble mean of a constant prediction family equals that vector. -/
theorem ensembleMean_const (hp : 0 < p) (v : Euc d) : ensembleMean (fun _ : Fin p ↦ v) = v := by
  ext k; rw [ensembleMean_coord]; simp [Nat.cast_ne_zero.mpr hp.ne']
/-- Coordinatewise nonnegativity of `ensembleStdPaper`. -/
theorem ensembleStdPaper_nonneg (N : ℕ) (preds : Fin p → Euc d) (k : Fin d) :
    0 ≤ ensembleStdPaper N preds k := by rw [ensembleStdPaper_apply]; exact Real.sqrt_nonneg _
/-- Coordinatewise nonnegativity of `ensembleStdPop`. -/
theorem ensembleStdPop_nonneg (preds : Fin p → Euc d) (k : Fin d) :
    0 ≤ ensembleStdPop preds k := by rw [ensembleStdPop_apply]; exact Real.sqrt_nonneg _
/-- For `0 < p`, `ensembleStdPop preds = 0` iff all `p` candidate predictions coincide. -/
theorem ensembleStdPop_eq_zero_iff (hp : 0 < p) (preds : Fin p → Euc d) :
    ensembleStdPop preds = 0 ↔ ∀ j₁ j₂ : Fin p, preds j₁ = preds j₂ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  refine ⟨fun h j₁ j₂ ↦ ?_, fun h ↦ ?_⟩
  · ext k; have hk : ensembleStdPop preds k = 0 := by simpa using congr_arg (fun w : Euc d ↦ w k) h
    rw [ensembleStdPop_apply] at hk
    have hnn : 0 ≤ (p : ℝ)⁻¹ * ∑ j : Fin p, (preds j k - ensembleMean preds k) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hp_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum := (mul_eq_zero.mp ((Real.sqrt_eq_zero hnn).mp hk)).resolve_left
      (inv_ne_zero hp_pos.ne')
    have hj := fun j ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
      (sum_eq_zero_at (fun _ ↦ sq_nonneg _) hsum j))
    exact (hj j₁).trans (hj j₂).symm
  · rw [show preds = fun _ : Fin p ↦ preds ⟨0, hp⟩ from funext fun j ↦ h j ⟨0, hp⟩]
    ext k; rw [ensembleStdPop_apply, ensembleMean_const hp]; simp
/-- Exact scaling relation between `ensembleStdPaper` (`1 / N`) and `ensembleStdPop` (`1 / p`). -/
theorem ensembleStdPaper_eq_sqrt_div_mul_ensembleStdPop (hN : 0 < N) (hp : 0 < p)
    (preds : Fin p → Euc d) (k : Fin d) :
    ensembleStdPaper N preds k = Real.sqrt ((p : ℝ) / N) * ensembleStdPop preds k := by
  have hNp : 0 ≤ (p : ℝ) / N := (div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hN)).le
  rw [ensembleStdPaper_apply, ensembleStdPop_apply, ← Real.sqrt_mul hNp]
  congr 1; have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'; field_simp [hp_ne]
/-- Counterexample (`p = 2`, `N = 8`, `d = 1`) where `ensembleStdPaper ≠ ensembleStdPop`. -/
theorem exists_ensembleStdPaper_ne_ensembleStdPop :
    ∃ preds : Fin 2 → Euc 1,
      preds 0 ≠ preds 1 ∧ ensembleStdPaper 8 preds ≠ ensembleStdPop preds := by
  let preds : Fin 2 → Euc 1 := fun j ↦ if j = 0 then 0 else WithLp.toLp 2 ![2]
  refine ⟨preds, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congr_arg (fun w : Euc 1 ↦ w 0) h; simp [preds] at h0
  · have hk := congr_arg (fun w : Euc 1 ↦ w 0) h
    rw [ensembleStdPaper_eq_sqrt_div_mul_ensembleStdPop (by decide) (by decide) preds 0,
      show ((2 : ℕ) : ℝ) / (8 : ℕ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hk
    have hpop_ne : ensembleStdPop preds 0 ≠ 0 := fun hz ↦ by
      have hall : ensembleStdPop preds = 0 := by ext i; fin_cases i; exact hz
      have h0 := congr_arg (fun w : Euc 1 ↦ w 0)
        ((ensembleStdPop_eq_zero_iff (by decide) preds).mp hall 0 1)
      simp [preds] at h0
    exact hpop_ne (by linarith)
/-- For `0 ≤ σ`, the center `μ` lies in `confidenceInterval μ σ`. -/
theorem mem_confidenceInterval_self {μ σ : ℝ} (hσ : 0 ≤ σ) : μ ∈ confidenceInterval μ σ := by
  rw [mem_confidenceInterval_iff]; constructor <;> linarith
/-- Monotonicity of the `3σ` confidence interval with respect to `σ`. -/
theorem confidenceInterval_mono_sigma {μ σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    confidenceInterval μ σ₁ ⊆ confidenceInterval μ σ₂ := fun _ hx ↦ by
  rw [mem_confidenceInterval_iff] at hx ⊢; constructor <;> linarith
/-- Nonnegativity of the empirical `3σ` coverage level `coverageLevel`. -/
theorem coverageLevel_nonneg (x μ_hat σ_hat : Fin m → Fin S → Fin N → Euc d) :
    0 ≤ coverageLevel x μ_hat σ_hat := by
  rw [coverageLevel_apply]; exact mul_nonneg (by positivity)
    (sum4_nonneg fun _ _ _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
/-- For `0 < m, S, N, d`, the empirical `3σ` coverage level is at most `100`. -/
theorem coverageLevel_le_hundred (hm : 0 < m) (hS : 0 < S) (hN : 0 < N) (hd : 0 < d)
    (x μ_hat σ_hat : Fin m → Fin S → Fin N → Euc d) : coverageLevel x μ_hat σ_hat ≤ 100 := by
  have hpos : (0 : ℝ) < (m : ℝ) * S * N * d := by positivity
  have hle := (sum4_le fun e : Fin m ↦ fun i : Fin S ↦ fun n : Fin N ↦ fun k : Fin d ↦
    Set.indicator_apply_le' (s := confidenceInterval (μ_hat e i n k) (σ_hat e i n k))
      (f := (1 : ℝ → ℝ)) (a := x e i n k) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)).trans_eq
    sum4_const_one
  simp only [Fintype.card_fin] at hle; rw [coverageLevel_apply]
  exact (mul_le_mul_of_nonneg_left hle (div_pos (by norm_num) hpos).le).trans_eq
    (div_mul_cancel₀ 100 hpos.ne')
/-- Pointwise larger standard deviations `σ₁ ≤ σ₂` yield at least as large a `3σ` coverage level. -/
theorem coverageLevel_mono_sigma (x μ_hat σ₁ σ₂ : Fin m → Fin S → Fin N → Euc d)
    (hσ : ∀ e i n k, σ₁ e i n k ≤ σ₂ e i n k) :
    coverageLevel x μ_hat σ₁ ≤ coverageLevel x μ_hat σ₂ := by
  rw [coverageLevel_apply, coverageLevel_apply]; exact mul_le_mul_of_nonneg_left (sum4_le
    fun e i n k ↦ Set.indicator_le_indicator_of_subset (confidenceInterval_mono_sigma (hσ e i n k))
      (fun _ ↦ zero_le_one) (x e i n k)) (by positivity)
/-- For `0 < m, S, N, d`, `coverageLevel = 100` iff every state coordinate lies in its `3σ` CI. -/
theorem coverageLevel_eq_hundred_iff (hm : 0 < m) (hS : 0 < S) (hN : 0 < N) (hd : 0 < d)
    (x μ_hat σ_hat : Fin m → Fin S → Fin N → Euc d) : coverageLevel x μ_hat σ_hat = 100 ↔
      ∀ e i n k, x e i n k ∈ confidenceInterval (μ_hat e i n k) (σ_hat e i n k) := by
  have hpos : (0 : ℝ) < (m : ℝ) * S * N * d := by positivity
  have h100 : (100 / ((m : ℝ) * S * N * d)) * ((m : ℝ) * S * N * d) = 100 :=
    div_mul_cancel₀ 100 hpos.ne'
  have hiff := sum4_eq_card_iff_of_le_one (ι₁ := Fin m) (ι₂ := Fin S) (ι₃ := Fin N) (ι₄ := Fin d)
    (f := fun e i n k ↦ (confidenceInterval (μ_hat e i n k) (σ_hat e i n k)).indicator
      (1 : ℝ → ℝ) (x e i n k))
    (fun _ _ _ _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
  simp only [Fintype.card_fin] at hiff; rw [coverageLevel_apply]
  refine ⟨fun h e i n k ↦ ?_, fun h ↦ by
    rw [hiff.mpr fun e i n k ↦ Set.indicator_of_mem (h e i n k) _, h100]⟩
  have hone := hiff.mp (mul_left_cancel₀ (div_ne_zero (by norm_num) hpos.ne')
    (h.trans h100.symm)) e i n k
  by_contra hmem; rw [Set.indicator_of_notMem hmem] at hone; norm_num at hone
/-- Nonnegativity of Relative Mean Squared Error `relMSE`. -/
theorem relMSE_nonneg (x μ_hat : Fin m → Fin S → Fin N → Euc d) : 0 ≤ relMSE x μ_hat := by
  rw [relMSE_apply]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
/-- `relMSE` vanishes when `μ_hat = x`. -/
@[grind =] theorem relMSE_self (x : Fin m → Fin S → Fin N → Euc d) : relMSE x x = 0 := by
  simp [relMSE_apply]
/-- For `0 < m, S, N, d` and `∀ e i n, x e i n ≠ 0`, `relMSE x μ_hat = 0` iff `x = μ_hat`. -/
theorem relMSE_eq_zero_iff (hm : 0 < m) (hS : 0 < S) (hN : 0 < N) (hd : 0 < d)
    {x μ_hat : Fin m → Fin S → Fin N → Euc d} (hx : ∀ e i n, x e i n ≠ 0) :
    relMSE x μ_hat = 0 ↔ x = μ_hat := by
  have hpos : (0 : ℝ) < (m : ℝ) * S * N * d := by positivity
  refine ⟨fun h ↦ funext fun e ↦ funext fun i ↦ funext fun n ↦ ?_, fun h ↦ h ▸ relMSE_self x⟩
  rw [relMSE_apply] at h
  have hnn : ∀ e' i' n', 0 ≤ ‖x e' i' n' - μ_hat e' i' n'‖ ^ 2 / ‖x e' i' n'‖ ^ 2 :=
    fun _ _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi := sum_eq_zero_at (fun i' ↦ Finset.sum_nonneg fun n' _ ↦ hnn e i' n')
    (sum_eq_zero_at (fun e' ↦ Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun n' _ ↦
      hnn e' i' n') ((mul_eq_zero.mp h).resolve_left (div_ne_zero (by norm_num) hpos.ne')) e) i
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp
    (sum_eq_zero_at (hnn e i) hi n)).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (hx e i n))))))
/-- Nonnegativity of ensemble uncertainty Mean Absolute Percentage Error `uqMAPE`. -/
theorem uqMAPE_nonneg (x μ_hat : Fin m → Fin S → Fin N → Euc d) : 0 ≤ uqMAPE x μ_hat := by
  rw [uqMAPE_apply]; exact mul_nonneg (by positivity) (sum4_nonneg fun _ _ _ _ ↦ abs_nonneg _)
/-- `uqMAPE` vanishes when `μ_hat = x`. -/
@[grind =] theorem uqMAPE_self (x : Fin m → Fin S → Fin N → Euc d) : uqMAPE x x = 0 := by
  simp [uqMAPE_apply]
/-- For `0 < m, S, N, d` and `∀ e i n k, x e i n k ≠ 0`, `uqMAPE x μ_hat = 0` iff `x = μ_hat`. -/
theorem uqMAPE_eq_zero_iff (hm : 0 < m) (hS : 0 < S) (hN : 0 < N) (hd : 0 < d)
    {x μ_hat : Fin m → Fin S → Fin N → Euc d} (hx : ∀ e i n k, x e i n k ≠ 0) :
    uqMAPE x μ_hat = 0 ↔ x = μ_hat := by
  have hpos : (0 : ℝ) < (m : ℝ) * S * N * d := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ uqMAPE_self x⟩; rw [uqMAPE_apply] at h; ext e i n k
  have hk := sum4_eq_zero_of_nonneg (fun _ _ _ _ ↦ abs_nonneg _)
    ((mul_eq_zero.mp h).resolve_left (div_ne_zero (by norm_num) hpos.ne')) e i n k
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (abs_eq_zero.mp hk)).resolve_right (hx e i n k))
end UncertaintyMetrics

/-! ### Internal Euclidean calculus and planar Jacobian helpers -/

private noncomputable abbrev proj2 (i : Fin 2) : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
private lemma ext_fin2 {u v : Euc 2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption
private lemma eq_zero_fin2_iff {v : Euc 2} : v = 0 ↔ v 0 = 0 ∧ v 1 = 0 :=
  ⟨fun h ↦ ⟨by simp [h], by simp [h]⟩, fun ⟨h0, h1⟩ ↦ ext_fin2 (by simpa) (by simpa)⟩
private lemma contDiff_euclideanSpace_iff {m d : ℕ} {n : WithTop ℕ∞} {f : Euc m → Euc d} :
    ContDiff ℝ n f ↔ ∀ i : Fin d, ContDiff ℝ n (fun x ↦ f x i) := by
  rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_contDiff_iff, contDiff_pi]; rfl
private lemma contDiffAt_euclideanSpace_iff {m d : ℕ} {n : WithTop ℕ∞} {f : Euc m → Euc d}
    {x : Euc m} : ContDiffAt ℝ n f x ↔ ∀ i : Fin d, ContDiffAt ℝ n (fun y ↦ f y i) x := by
  rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_contDiffAt_iff, contDiffAt_pi]; rfl
private lemma contDiff_coord {m : ℕ} {n : WithTop ℕ∞} (i : Fin m) :
    ContDiff ℝ n (fun x : Euc m ↦ x i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
private lemma hasFDerivAt_coord {m : ℕ} (i : Fin m) (x : Euc m) :
    HasFDerivAt (fun y : Euc m ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
private lemma hasFDerivAt_sq_coord0 (x : Euc 2) :
    HasFDerivAt (fun y : Euc 2 ↦ y 0 ^ 2) ((2 * x 0) • proj2 0) x :=
  ((hasFDerivAt_coord (0 : Fin 2) x).pow 2).congr_fderiv <| by
    ext v; simp only [smul_apply, proj2, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]; ring
private lemma hasDerivAt_coord {d : ℕ} {γ : ℝ → Euc d} {v : Euc d} {t : ℝ}
    (hγ : HasDerivAt γ v t) (i : Fin d) : HasDerivAt (fun s ↦ γ s i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ
private lemma taylor1Field_of_affine {d d_ξ : ℕ} {f : Euc d → Euc d_ξ → Euc d} {x : Euc d}
    (c : Euc d) (L : Euc d_ξ →L[ℝ] Euc d) (hf : ∀ ξ, f x ξ = c + L ξ) (ξ_e ξ_j : Euc d_ξ) :
    taylor1Field f x ξ_e ξ_j = f x ξ_e := by
  have hderiv : HasFDerivAt (f x) L ξ_j := by
    rw [funext hf]; have h0 := (hasFDerivAt_const c ξ_j).add L.hasFDerivAt; rwa [zero_add] at h0
  rw [taylor1Field_apply, hderiv.fderiv, hf ξ_j, hf ξ_e, map_sub]; abel
private lemma hasFDerivAt_fin2_of_coords {f : Euc 2 → Euc 2} {x : Euc 2} {L₀ L₁ : Euc 2 →L[ℝ] ℝ}
    (h₀ : HasFDerivAt (fun y ↦ f y 0) L₀ x) (h₁ : HasFDerivAt (fun y ↦ f y 1) L₁ x) :
    HasFDerivAt f
      (L₀.smulRight (EuclideanSpace.single 0 1) + L₁.smulRight (EuclideanSpace.single 1 1)) x := by
  rw [show f = fun y ↦ (f y 0) • (EuclideanSpace.single 0 (1 : ℝ) : Euc 2) +
      (f y 1) • EuclideanSpace.single 1 1 by ext y i; fin_cases i <;> simp [EuclideanSpace.single]]
  exact (h₀.smul_const (EuclideanSpace.single 0 1)).add (h₁.smul_const (EuclideanSpace.single 1 1))
private lemma det_trace_fderiv_fin2 {f : Euc 2 → Euc 2} {x : Euc 2} {a₀₀ a₀₁ a₁₀ a₁₁ : ℝ}
    (h₀ : HasFDerivAt (fun y ↦ f y 0) (a₀₀ • proj2 0 + a₀₁ • proj2 1) x)
    (h₁ : HasFDerivAt (fun y ↦ f y 1) (a₁₀ • proj2 0 + a₁₁ • proj2 1) x) :
    LinearMap.det (fderiv ℝ f x).toLinearMap = a₀₀ * a₁₁ - a₀₁ * a₁₀ ∧
      LinearMap.trace ℝ (Euc 2) (fderiv ℝ f x).toLinearMap = a₀₀ + a₁₁ := by
  rw [(hasFDerivAt_fin2_of_coords h₀ h₁).fderiv]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, LinearMap.trace_eq_matrix_trace ℝ b,
    Matrix.trace_fin_two]
  simp [b, proj2, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.single]

/-! ### Simple Pendulum (SP) -/

/-- Frictionless simple pendulum vector field `(ω, -(g / L) sin α)` on `ℝ²`. -/
noncomputable def simplePendulumField (L : ℝ) (x : Euc 2) (g : Euc 1) : Euc 2 :=
  WithLp.toLp 2 ![x 1, -(g 0 / L) * Real.sin (x 0)]
theorem simplePendulumField_def (L : ℝ) : simplePendulumField L =
    fun x g ↦ WithLp.toLp 2 ![x 1, -(g 0 / L) * Real.sin (x 0)] := by rfl
@[simp, grind =] theorem simplePendulumField_apply_zero (L : ℝ) (x : Euc 2) (g : Euc 1) :
    simplePendulumField L x g 0 = x 1 := by rfl
@[simp, grind =] theorem simplePendulumField_apply_one (L : ℝ) (x : Euc 2) (g : Euc 1) :
    simplePendulumField L x g 1 = -(g 0 / L) * Real.sin (x 0) := by rfl
/-- Smoothness (`C^∞`) of `simplePendulumField L · g` in the state `x`. -/
theorem contDiff_simplePendulumField_fst (L : ℝ) (g : Euc 1) :
    ContDiff ℝ ⊤ (fun x ↦ simplePendulumField L x g) := by
  rw [contDiff_euclideanSpace_iff]; intro i; fin_cases i
  exacts [contDiff_coord (1 : Fin 2),
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_coord (0 : Fin 2)))]
/-- Smoothness (`C^∞`) of `simplePendulumField L x` in the gravity parameter `g`. -/
theorem contDiff_simplePendulumField_snd (L : ℝ) (x : Euc 2) :
    ContDiff ℝ ⊤ (simplePendulumField L x) := by
  rw [contDiff_euclideanSpace_iff]; intro i; fin_cases i
  exacts [contDiff_const, ((contDiff_coord (0 : Fin 1)).div_const L).neg.mul contDiff_const]
/-- Exactness of `taylor1Field` on `simplePendulumField` due to affinity in gravity `g`. -/
@[simp, grind =] theorem taylor1Field_simplePendulumField (L : ℝ) (x : Euc 2) (g₁ g₂ : Euc 1) :
    taylor1Field (simplePendulumField L) x g₁ g₂ = simplePendulumField L x g₁ := by
  refine taylor1Field_of_affine (WithLp.toLp 2 ![x 1, 0])
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (WithLp.toLp 2 ![0, -Real.sin (x 0) / L]))
    (fun g ↦ ext_fin2 (by simp [EuclideanSpace.proj]) ?_) g₁ g₂
  simp only [simplePendulumField_apply_one, PiLp.add_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, EuclideanSpace.proj,
    PiLp.proj_apply, smul_eq_mul]; ring
/-- The downward hanging state `x = 0` is an equilibrium of `simplePendulumField`. -/
@[simp, grind =] theorem simplePendulumField_zero_fst (L : ℝ) (g : Euc 1) :
    simplePendulumField L 0 g = 0 := ext_fin2 (by simp) (by simp)
/-- For `0 < L` and `g 0 ≠ 0`, `simplePendulumField L x g = 0` iff `x 1 = 0 ∧ sin (x 0) = 0`. -/
theorem simplePendulumField_eq_zero_iff {L : ℝ} (hL : 0 < L) {g : Euc 1} (hg : g 0 ≠ 0)
    (x : Euc 2) : simplePendulumField L x g = 0 ↔ x 1 = 0 ∧ Real.sin (x 0) = 0 := by
  rw [eq_zero_fin2_iff, simplePendulumField_apply_zero, simplePendulumField_apply_one]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, (mul_eq_zero.mp h1).resolve_left
    (neg_ne_zero.mpr (div_ne_zero hg hL.ne'))⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by simp [h1]⟩⟩
/-- Specific mechanical energy `(1 / 2) ω² + (g / L) (1 - cos α)` of the simple pendulum. -/
noncomputable def pendulumEnergy (L : ℝ) (g : Euc 1) (x : Euc 2) : ℝ :=
  (1 / 2) * x 1 ^ 2 + (g 0 / L) * (1 - Real.cos (x 0))
theorem pendulumEnergy_def (L : ℝ) : pendulumEnergy L =
    fun g x ↦ (1 / 2) * x 1 ^ 2 + (g 0 / L) * (1 - Real.cos (x 0)) := by rfl
@[grind =] theorem pendulumEnergy_apply (L : ℝ) (g : Euc 1) (x : Euc 2) :
    pendulumEnergy L g x = (1 / 2) * x 1 ^ 2 + (g 0 / L) * (1 - Real.cos (x 0)) := by rfl
@[simp, grind =] theorem pendulumEnergy_zero (L : ℝ) (g : Euc 1) :
    pendulumEnergy L g 0 = 0 := by simp [pendulumEnergy_apply]
/-- Nonnegativity of `pendulumEnergy` for `0 < L` and `0 ≤ g 0`. -/
theorem pendulumEnergy_nonneg {L : ℝ} (hL : 0 < L) {g : Euc 1} (hg : 0 ≤ g 0) (x : Euc 2) :
    0 ≤ pendulumEnergy L g x := by
  rw [pendulumEnergy_apply]; exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (div_nonneg hg hL.le) (sub_nonneg.mpr (Real.cos_le_one (x 0))))
/-- Instantaneous conservation of `pendulumEnergy` along any trajectory of `simplePendulumField`. -/
theorem hasDerivAt_pendulumEnergy (L : ℝ) (g : Euc 1) {γ : ℝ → Euc 2} {t : ℝ}
    (hγ : HasDerivAt γ (simplePendulumField L (γ t) g) t) :
    HasDerivAt (fun s ↦ pendulumEnergy L g (γ s)) 0 t := by
  have h0 : HasDerivAt (fun s ↦ γ s 0) (γ t 1) t := by simpa using hasDerivAt_coord hγ 0
  have h1 : HasDerivAt (fun s ↦ γ s 1) (-(g 0 / L) * Real.sin (γ t 0)) t := by
    simpa using hasDerivAt_coord hγ 1
  rw [pendulumEnergy_def]; exact (((h1.pow 2).const_mul (1 / 2 : ℝ)).add (((hasDerivAt_const t
    (1 : ℝ)).sub ((Real.hasDerivAt_cos (γ t 0)).comp t h0)).const_mul (g 0 / L))).congr_deriv
    (by ring)
/-- Global conservation of `pendulumEnergy` along any global solution of `simplePendulumField`. -/
theorem pendulumEnergy_const_of_hasDerivAt (L : ℝ) (g : Euc 1) {γ : ℝ → Euc 2}
    (hγ : ∀ t : ℝ, HasDerivAt γ (simplePendulumField L (γ t) g) t) (t : ℝ) :
    pendulumEnergy L g (γ t) = pendulumEnergy L g (γ 0) :=
  is_const_of_deriv_eq_zero (fun s ↦ (hasDerivAt_pendulumEnergy L g (hγ s)).differentiableAt)
    (fun s ↦ (hasDerivAt_pendulumEnergy L g (hγ s)).deriv) t 0

/-! ### Lotka–Volterra (LV) -/

/-- Lotka–Volterra predator–prey vector field `(α x - β x y, δ x y - γ y)` on `ℝ²`. -/
def lotkaVolterraField (α γ : ℝ) (x c : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![α * x 0 - c 0 * x 0 * x 1, c 1 * x 0 * x 1 - γ * x 1]
theorem lotkaVolterraField_def (α γ : ℝ) : lotkaVolterraField α γ =
    fun x c ↦ WithLp.toLp 2 ![α * x 0 - c 0 * x 0 * x 1, c 1 * x 0 * x 1 - γ * x 1] := by rfl
@[simp, grind =] theorem lotkaVolterraField_apply_zero (α γ : ℝ) (x c : Euc 2) :
    lotkaVolterraField α γ x c 0 = α * x 0 - c 0 * x 0 * x 1 := by rfl
@[simp, grind =] theorem lotkaVolterraField_apply_one (α γ : ℝ) (x c : Euc 2) :
    lotkaVolterraField α γ x c 1 = c 1 * x 0 * x 1 - γ * x 1 := by rfl
@[simp, grind =] theorem lotkaVolterraField_zero_fst (α γ : ℝ) (c : Euc 2) :
    lotkaVolterraField α γ 0 c = 0 := ext_fin2 (by simp) (by simp)
/-- Smoothness (`C^∞`) of `lotkaVolterraField α γ · c` in the state `x`. -/
theorem contDiff_lotkaVolterraField_fst (α γ : ℝ) (c : Euc 2) :
    ContDiff ℝ ⊤ (fun x ↦ lotkaVolterraField α γ x c) := by
  rw [contDiff_euclideanSpace_iff]; intro i; fin_cases i
  exacts [(contDiff_const.mul (contDiff_coord (0 : Fin 2))).sub
      ((contDiff_const.mul (contDiff_coord (0 : Fin 2))).mul (contDiff_coord (1 : Fin 2))),
    ((contDiff_const.mul (contDiff_coord (0 : Fin 2))).mul
      (contDiff_coord (1 : Fin 2))).sub (contDiff_const.mul (contDiff_coord (1 : Fin 2)))]
/-- Smoothness (`C^∞`) of `lotkaVolterraField α γ x` in the parameter `c = (β, δ)`. -/
theorem contDiff_lotkaVolterraField_snd (α γ : ℝ) (x : Euc 2) :
    ContDiff ℝ ⊤ (lotkaVolterraField α γ x) := by
  rw [contDiff_euclideanSpace_iff]; intro i; fin_cases i
  exacts [contDiff_const.sub (((contDiff_coord (0 : Fin 2)).mul contDiff_const).mul contDiff_const),
    (((contDiff_coord (1 : Fin 2)).mul contDiff_const).mul contDiff_const).sub contDiff_const]
/-- Exactness of `taylor1Field` on `lotkaVolterraField` due to affinity in `c = (β, δ)`. -/
@[simp, grind =] theorem taylor1Field_lotkaVolterraField (α γ : ℝ) (x c₁ c₂ : Euc 2) :
    taylor1Field (lotkaVolterraField α γ) x c₁ c₂ = lotkaVolterraField α γ x c₁ := by
  refine taylor1Field_of_affine (WithLp.toLp 2 ![α * x 0, -γ * x 1])
    ((proj2 0).smulRight (WithLp.toLp 2 ![-x 0 * x 1, 0]) +
      (proj2 1).smulRight (WithLp.toLp 2 ![0, x 0 * x 1])) (fun c ↦ ext_fin2 ?_ ?_) c₁ c₂ <;>
    (simp only [lotkaVolterraField_apply_zero, lotkaVolterraField_apply_one, PiLp.add_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, add_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.smul_apply, proj2, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]; ring)
/-- Interior coexistence equilibrium `(γ / δ, α / β)` of `lotkaVolterraField` for `c = (β, δ)`. -/
noncomputable def lotkaVolterraEquilibrium (α γ : ℝ) (c : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![γ / c 1, α / c 0]
theorem lotkaVolterraEquilibrium_def (α γ : ℝ) :
    lotkaVolterraEquilibrium α γ = fun c ↦ WithLp.toLp 2 ![γ / c 1, α / c 0] := by rfl
@[simp, grind =] theorem lotkaVolterraEquilibrium_apply_zero (α γ : ℝ) (c : Euc 2) :
    lotkaVolterraEquilibrium α γ c 0 = γ / c 1 := by rfl
@[simp, grind =] theorem lotkaVolterraEquilibrium_apply_one (α γ : ℝ) (c : Euc 2) :
    lotkaVolterraEquilibrium α γ c 1 = α / c 0 := by rfl
/-- Unique positive-orthant equilibrium `(γ / δ, α / β)` of `lotkaVolterraField`. -/
theorem lotkaVolterraField_eq_zero_iff_of_pos {α γ : ℝ} {x c : Euc 2}
    (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hc0 : 0 < c 0) (hc1 : 0 < c 1) :
    lotkaVolterraField α γ x c = 0 ↔ x = lotkaVolterraEquilibrium α γ c := by
  have hc0' : c 0 ≠ 0 := hc0.ne'; have hc1' : c 1 ≠ 0 := hc1.ne'
  rw [eq_zero_fin2_iff, lotkaVolterraField_apply_zero, lotkaVolterraField_apply_one]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ by
    subst h; simp only [lotkaVolterraEquilibrium_apply_zero, lotkaVolterraEquilibrium_apply_one]
    exact ⟨by field_simp [hc0', hc1']; ring, by field_simp [hc0', hc1']; ring⟩⟩
  have hy := (mul_eq_zero.mp (by linear_combination h0 :
    x 0 * (α - c 0 * x 1) = 0)).resolve_left hx0.ne'
  have hx := (mul_eq_zero.mp (by linear_combination h1 :
    x 1 * (c 1 * x 0 - γ) = 0)).resolve_left hx1.ne'
  exact ext_fin2 (eq_div_of_mul_eq hc1' (by linarith)) (eq_div_of_mul_eq hc0' (by linarith))
/-- Logarithmic first integral `δ x - γ log x + β y - α log y` of the Lotka–Volterra system. -/
noncomputable def lotkaVolterraIntegral (α γ : ℝ) (c x : Euc 2) : ℝ :=
  c 1 * x 0 - γ * Real.log (x 0) + c 0 * x 1 - α * Real.log (x 1)
theorem lotkaVolterraIntegral_def (α γ : ℝ) : lotkaVolterraIntegral α γ =
    fun c x ↦ c 1 * x 0 - γ * Real.log (x 0) + c 0 * x 1 - α * Real.log (x 1) := by rfl
@[simp, grind =] theorem lotkaVolterraIntegral_apply (α γ : ℝ) (c x : Euc 2) :
    lotkaVolterraIntegral α γ c x =
      c 1 * x 0 - γ * Real.log (x 0) + c 0 * x 1 - α * Real.log (x 1) := by rfl
/-- Instantaneous conservation of `lotkaVolterraIntegral` along positive-orthant trajectories. -/
theorem hasDerivAt_lotkaVolterraIntegral (α γ : ℝ) (c : Euc 2) {q : ℝ → Euc 2} {t : ℝ}
    (hq0 : 0 < q t 0) (hq1 : 0 < q t 1) (hq : HasDerivAt q (lotkaVolterraField α γ (q t) c) t) :
    HasDerivAt (fun s ↦ lotkaVolterraIntegral α γ c (q s)) 0 t := by
  have hd0 : HasDerivAt (fun s ↦ q s 0) (α * q t 0 - c 0 * q t 0 * q t 1) t := by
    simpa using hasDerivAt_coord hq 0
  have hd1 : HasDerivAt (fun s ↦ q s 1) (c 1 * q t 0 * q t 1 - γ * q t 1) t := by
    simpa using hasDerivAt_coord hq 1
  rw [lotkaVolterraIntegral_def]; refine ((((hd0.const_mul (c 1)).sub (((Real.hasDerivAt_log
    hq0.ne').comp t hd0).const_mul γ)).add (hd1.const_mul (c 0))).sub (((Real.hasDerivAt_log
    hq1.ne').comp t hd1).const_mul α)).congr_deriv ?_
  have hx0 : q t 0 ≠ 0 := hq0.ne'; have hx1 : q t 1 ≠ 0 := hq1.ne'; field_simp [hx0, hx1]; ring
/-- Global conservation of `lotkaVolterraIntegral` along positive-orthant global trajectories. -/
theorem lotkaVolterraIntegral_const_of_hasDerivAt (α γ : ℝ) (c : Euc 2) {q : ℝ → Euc 2}
    (hq0 : ∀ t : ℝ, 0 < q t 0) (hq1 : ∀ t : ℝ, 0 < q t 1)
    (hq : ∀ t : ℝ, HasDerivAt q (lotkaVolterraField α γ (q t) c) t) (t : ℝ) :
    lotkaVolterraIntegral α γ c (q t) = lotkaVolterraIntegral α γ c (q 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_lotkaVolterraIntegral α γ c (hq0 s) (hq1 s) (hq s)).differentiableAt)
    (fun s ↦ (hasDerivAt_lotkaVolterraIntegral α γ c (hq0 s) (hq1 s) (hq s)).deriv) t 0

/-! ### Glycolytic Oscillator (GO) -/

section GlycolyticOscillator
variable (J₀ k₂ k₃ k₄ k₅ k₆ N_tot A_tot κ ψ k_deg : ℝ)
/-- Seven-species Glycolytic Oscillator vector field on `ℝ⁷` (`q = 4`, `c = (k₁, K₁) ∈ ℝ²`). -/
noncomputable def glycolyticOscillatorField (s : Euc 7) (c : Euc 2) : Euc 7 :=
  let h := c 0 * (s 0 * s 5) / (1 + (s 5 / c 1) ^ 4)
  WithLp.toLp 2 ![J₀ - h, 2 * h - k₂ * s 1 * (N_tot - s 4) - k₆ * s 1 * s 4,
    k₂ * s 1 * (N_tot - s 4) - k₃ * s 2 * (A_tot - s 5),
    k₃ * s 2 * (A_tot - s 5) - k₄ * s 3 * s 4 - κ * (s 3 - s 6),
    k₂ * s 1 * (N_tot - s 4) - k₄ * s 3 * s 4 - k₆ * s 1 * s 4,
    -2 * h + 2 * k₃ * s 2 * (A_tot - s 5) - k₅ * s 5, ψ * κ * (s 3 - s 6) - k_deg * s 6]
theorem glycolyticOscillatorField_def :
    glycolyticOscillatorField J₀ k₂ k₃ k₄ k₅ k₆ N_tot A_tot κ ψ k_deg = fun s c ↦
      let h := c 0 * (s 0 * s 5) / (1 + (s 5 / c 1) ^ 4)
      WithLp.toLp 2 ![J₀ - h, 2 * h - k₂ * s 1 * (N_tot - s 4) - k₆ * s 1 * s 4,
        k₂ * s 1 * (N_tot - s 4) - k₃ * s 2 * (A_tot - s 5),
        k₃ * s 2 * (A_tot - s 5) - k₄ * s 3 * s 4 - κ * (s 3 - s 6),
        k₂ * s 1 * (N_tot - s 4) - k₄ * s 3 * s 4 - k₆ * s 1 * s 4,
        -2 * h + 2 * k₃ * s 2 * (A_tot - s 5) - k₅ * s 5,
        ψ * κ * (s 3 - s 6) - k_deg * s 6] := by rfl
@[simp, grind =] theorem glycolyticOscillatorField_apply (s : Euc 7) (c : Euc 2) :
    glycolyticOscillatorField J₀ k₂ k₃ k₄ k₅ k₆ N_tot A_tot κ ψ k_deg s c =
      let h := c 0 * (s 0 * s 5) / (1 + (s 5 / c 1) ^ 4)
      WithLp.toLp 2 ![J₀ - h, 2 * h - k₂ * s 1 * (N_tot - s 4) - k₆ * s 1 * s 4,
        k₂ * s 1 * (N_tot - s 4) - k₃ * s 2 * (A_tot - s 5),
        k₃ * s 2 * (A_tot - s 5) - k₄ * s 3 * s 4 - κ * (s 3 - s 6),
        k₂ * s 1 * (N_tot - s 4) - k₄ * s 3 * s 4 - k₆ * s 1 * s 4,
        -2 * h + 2 * k₃ * s 2 * (A_tot - s 5) - k₅ * s 5,
        ψ * κ * (s 3 - s 6) - k_deg * s 6] := by rfl
/-- Smoothness (`C^∞`) of `glycolyticOscillatorField` in `c = (k₁, K₁)` whenever `c 1 ≠ 0`. -/
theorem contDiffAt_glycolyticOscillatorField_snd (s : Euc 7) {c : Euc 2} (hc1 : c 1 ≠ 0) :
    ContDiffAt ℝ ⊤ (glycolyticOscillatorField J₀ k₂ k₃ k₄ k₅ k₆ N_tot A_tot κ ψ k_deg s) c := by
  have hden : (0 : ℝ) < 1 + (s 5 / c 1) ^ 4 := by positivity
  have hhill : ContDiffAt ℝ ⊤ (fun c' : Euc 2 ↦ c' 0 * (s 0 * s 5) / (1 + (s 5 / c' 1) ^ 4)) c :=
    ((contDiff_coord (0 : Fin 2)).contDiffAt.mul contDiffAt_const).div (contDiffAt_const.add
      ((contDiffAt_const.div (contDiff_coord (1 : Fin 2)).contDiffAt hc1).pow 4)) hden.ne'
  rw [contDiffAt_euclideanSpace_iff]; intro i; fin_cases i
  exacts [contDiffAt_const.sub hhill,
    ((contDiffAt_const.mul hhill).sub contDiffAt_const).sub contDiffAt_const, contDiffAt_const,
    contDiffAt_const, contDiffAt_const,
    ((contDiffAt_const.mul hhill).add contDiffAt_const).sub contDiffAt_const, contDiffAt_const]
/-- Exact linear combination of species rates cancelling the nonlinear `(k₁, K₁)` Hill flux. -/
theorem glycolyticOscillatorField_hill_cancel_one_five (s : Euc 7) (c : Euc 2) :
    glycolyticOscillatorField J₀ k₂ k₃ k₄ k₅ k₆ N_tot A_tot κ ψ k_deg s c 1 +
      glycolyticOscillatorField J₀ k₂ k₃ k₄ k₅ k₆ N_tot A_tot κ ψ k_deg s c 5 =
      2 * k₃ * s 2 * (A_tot - s 5) - k₂ * s 1 * (N_tot - s 4) - k₆ * s 1 * s 4 - k₅ * s 5 := by
  simp only [glycolyticOscillatorField_apply, PiLp.toLp_apply, Matrix.cons_val]; ring
end GlycolyticOscillator

/-! ### Sel'kov Model (SM) -/

/-- Dimensionless Sel'kov glycolysis vector field `(-x + a y + x² y, b - a y - x² y)` on `ℝ²`. -/
def selkovField (a : ℝ) (x : Euc 2) (b : Euc 1) : Euc 2 :=
  WithLp.toLp 2 ![-x 0 + a * x 1 + x 0 ^ 2 * x 1, b 0 - a * x 1 - x 0 ^ 2 * x 1]
theorem selkovField_def (a : ℝ) : selkovField a = fun x b ↦
    WithLp.toLp 2 ![-x 0 + a * x 1 + x 0 ^ 2 * x 1, b 0 - a * x 1 - x 0 ^ 2 * x 1] := by rfl
@[simp, grind =] theorem selkovField_apply_zero (a : ℝ) (x : Euc 2) (b : Euc 1) :
    selkovField a x b 0 = -x 0 + a * x 1 + x 0 ^ 2 * x 1 := by rfl
@[simp, grind =] theorem selkovField_apply_one (a : ℝ) (x : Euc 2) (b : Euc 1) :
    selkovField a x b 1 = b 0 - a * x 1 - x 0 ^ 2 * x 1 := by rfl
/-- Smoothness (`C^∞`) of `selkovField a · b` in the state `x`. -/
theorem contDiff_selkovField_fst (a : ℝ) (b : Euc 1) :
    ContDiff ℝ ⊤ (fun x ↦ selkovField a x b) := by
  rw [contDiff_euclideanSpace_iff]; intro i; fin_cases i
  exacts [((contDiff_coord (0 : Fin 2)).neg.add
      (contDiff_const.mul (contDiff_coord (1 : Fin 2)))).add
      (((contDiff_coord (0 : Fin 2)).pow 2).mul (contDiff_coord (1 : Fin 2))),
    (contDiff_const.sub (contDiff_const.mul (contDiff_coord (1 : Fin 2)))).sub
      (((contDiff_coord (0 : Fin 2)).pow 2).mul (contDiff_coord (1 : Fin 2)))]
/-- Smoothness (`C^∞`) of `selkovField a x` in the environment parameter `b`. -/
theorem contDiff_selkovField_snd (a : ℝ) (x : Euc 2) : ContDiff ℝ ⊤ (selkovField a x) := by
  rw [contDiff_euclideanSpace_iff]; intro i; fin_cases i
  exacts [contDiff_const, ((contDiff_coord (0 : Fin 1)).sub contDiff_const).sub contDiff_const]
/-- Unique equilibrium `(b, b / (a + b²))` of the Sel'kov model for `a > 0`. -/
noncomputable def selkovEquilibrium (a : ℝ) (b : Euc 1) : Euc 2 :=
  WithLp.toLp 2 ![b 0, b 0 / (a + b 0 ^ 2)]
theorem selkovEquilibrium_def (a : ℝ) :
    selkovEquilibrium a = fun b ↦ WithLp.toLp 2 ![b 0, b 0 / (a + b 0 ^ 2)] := by rfl
@[simp, grind =] theorem selkovEquilibrium_apply_zero (a : ℝ) (b : Euc 1) :
    selkovEquilibrium a b 0 = b 0 := by rfl
@[simp, grind =] theorem selkovEquilibrium_apply_one (a : ℝ) (b : Euc 1) :
    selkovEquilibrium a b 1 = b 0 / (a + b 0 ^ 2) := by rfl
/-- For `0 < a`, `selkovField a x b = 0` if and only if `x = selkovEquilibrium a b`. -/
theorem selkovField_eq_zero_iff {a : ℝ} (ha : 0 < a) (x : Euc 2) (b : Euc 1) :
    selkovField a x b = 0 ↔ x = selkovEquilibrium a b := by
  have hne : a + b 0 ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < a + b 0 ^ 2).ne'
  rw [eq_zero_fin2_iff, selkovField_apply_zero, selkovField_apply_one]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ by
    subst h; simp only [selkovEquilibrium_apply_zero, selkovEquilibrium_apply_one]
    exact ⟨by field_simp [hne]; ring, by field_simp [hne]; ring⟩⟩
  have hx0 : x 0 = b 0 := by linarith
  rw [hx0] at h1; exact ext_fin2 hx0 (eq_div_of_mul_eq hne (by linear_combination -h1))
private lemma hasFDerivAt_selkov_coords (a : ℝ) (b : Euc 1) (x : Euc 2) :
    HasFDerivAt (fun y ↦ selkovField a y b 0)
      ((-1 + 2 * x 0 * x 1) • proj2 0 + (a + x 0 ^ 2) • proj2 1) x ∧
    HasFDerivAt (fun y ↦ selkovField a y b 1)
      ((-2 * x 0 * x 1) • proj2 0 + (-(a + x 0 ^ 2)) • proj2 1) x := by
  have p0 := hasFDerivAt_coord (0 : Fin 2) x; have p1 := hasFDerivAt_coord (1 : Fin 2) x
  have hc := (hasFDerivAt_sq_coord0 x).mul p1
  refine ⟨((p0.neg.add (p1.const_mul a)).add hc).congr_fderiv ?_,
    (((hasFDerivAt_const (b 0) x).sub (p1.const_mul a)).sub hc).congr_fderiv ?_⟩ <;>
    (ext v; simp only [add_apply, sub_apply, neg_apply, zero_apply, smul_apply, proj2,
      EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]; ring)
/-- State Jacobian determinant `a + b²` of `selkovField` at `selkovEquilibrium a b`. -/
theorem selkov_det_fderiv_equilibrium (a : ℝ) (b : Euc 1) : LinearMap.det
    (fderiv ℝ (fun y ↦ selkovField a y b) (selkovEquilibrium a b)).toLinearMap = a + b 0 ^ 2 := by
  obtain ⟨h0, h1⟩ := hasFDerivAt_selkov_coords a b (selkovEquilibrium a b)
  rw [(det_trace_fderiv_fin2 h0 h1).1, selkovEquilibrium_apply_zero,
    selkovEquilibrium_apply_one]; ring
/-- Strict positivity `0 < a + b²` of the Sel'kov equilibrium Jacobian determinant for `0 < a`. -/
theorem selkov_det_fderiv_equilibrium_pos {a : ℝ} (ha : 0 < a) (b : Euc 1) : 0 < LinearMap.det
    (fderiv ℝ (fun y ↦ selkovField a y b) (selkovEquilibrium a b)).toLinearMap := by
  rw [selkov_det_fderiv_equilibrium]; positivity
/-- State Jacobian trace `(b² - a - (a + b²)²) / (a + b²)` at `selkovEquilibrium a b`. -/
theorem selkov_trace_fderiv_equilibrium {a : ℝ} (ha : 0 < a) (b : Euc 1) :
    LinearMap.trace ℝ (Euc 2)
      (fderiv ℝ (fun y ↦ selkovField a y b) (selkovEquilibrium a b)).toLinearMap =
      (b 0 ^ 2 - a - (a + b 0 ^ 2) ^ 2) / (a + b 0 ^ 2) := by
  have hden : a + b 0 ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < a + b 0 ^ 2).ne'
  obtain ⟨h0, h1⟩ := hasFDerivAt_selkov_coords a b (selkovEquilibrium a b)
  rw [(det_trace_fderiv_fin2 h0 h1).2, selkovEquilibrium_apply_zero, selkovEquilibrium_apply_one]
  field_simp [hden]; ring
/-- Negative equilibrium Jacobian trace at `(a, b) = (1 / 10, 0)` (stable regime `E`). -/
theorem selkov_trace_neg_at_regime_E : LinearMap.trace ℝ (Euc 2)
    (fderiv ℝ (fun y ↦ selkovField (1 / 10) y 0) (selkovEquilibrium (1 / 10) 0)).toLinearMap <
      0 := by rw [selkov_trace_fderiv_equilibrium (by norm_num) 0]; norm_num
/-- Positive equilibrium Jacobian trace at `(a, b) = (1 / 10, 3 / 5)` (oscillatory regime `L2`). -/
theorem selkov_trace_pos_at_regime_L2 : 0 < LinearMap.trace ℝ (Euc 2)
    (fderiv ℝ (fun y ↦ selkovField (1 / 10) y (WithLp.toLp 2 ![3 / 5]))
      (selkovEquilibrium (1 / 10) (WithLp.toLp 2 ![3 / 5]))).toLinearMap := by
  rw [selkov_trace_fderiv_equilibrium (by norm_num)]; norm_num

/-! ### Brusselator (BT) and Gray–Scott (GS) reaction–diffusion PDEs -/

/-- Brusselator reaction kinetics `(A - (B + 1) U + U² V, B U - U² V)` for `c = (A, B)`. -/
def brusselatorReaction (x c : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![c 0 - (c 1 + 1) * x 0 + x 0 ^ 2 * x 1, c 1 * x 0 - x 0 ^ 2 * x 1]
theorem brusselatorReaction_def : brusselatorReaction = fun x c ↦
    WithLp.toLp 2 ![c 0 - (c 1 + 1) * x 0 + x 0 ^ 2 * x 1, c 1 * x 0 - x 0 ^ 2 * x 1] := by rfl
@[simp, grind =] theorem brusselatorReaction_apply_zero (x c : Euc 2) :
    brusselatorReaction x c 0 = c 0 - (c 1 + 1) * x 0 + x 0 ^ 2 * x 1 := by rfl
@[simp, grind =] theorem brusselatorReaction_apply_one (x c : Euc 2) :
    brusselatorReaction x c 1 = c 1 * x 0 - x 0 ^ 2 * x 1 := by rfl
/-- Semi-discretized 2D Brusselator reaction–diffusion PDE vector field on `ZMod G × ZMod G`,
combining periodic 5-point diffusion `D_u Δ U, D_v Δ V` via `-(Matrix.periodicLaplacian2D G *ᵥ ·)`
with `brusselatorReaction`. -/
def brusselatorField (G : ℕ) [NeZero G] (D_u D_v : ℝ)
    (X : ZMod G × ZMod G → Euc 2) (c : Euc 2) (p : ZMod G × ZMod G) : Euc 2 :=
  WithLp.toLp 2
    ![D_u * (-(Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 0)) p,
      D_v * (-(Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 1)) p] +
    brusselatorReaction (X p) c
theorem brusselatorField_def (G : ℕ) [NeZero G] (D_u D_v : ℝ) :
    brusselatorField G D_u D_v = fun X c p ↦ WithLp.toLp 2
      ![D_u * (-(Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 0)) p,
        D_v * (-(Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 1)) p] +
      brusselatorReaction (X p) c := by rfl
@[simp, grind =] theorem brusselatorField_apply_zero (G : ℕ) [NeZero G] (D_u D_v : ℝ)
    (X : ZMod G × ZMod G → Euc 2) (c : Euc 2) (p : ZMod G × ZMod G) :
    brusselatorField G D_u D_v X c p 0 =
      -(D_u * (Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 0) p) +
        brusselatorReaction (X p) c 0 := by simp [brusselatorField]
@[simp, grind =] theorem brusselatorField_apply_one (G : ℕ) [NeZero G] (D_u D_v : ℝ)
    (X : ZMod G × ZMod G → Euc 2) (c : Euc 2) (p : ZMod G × ZMod G) :
    brusselatorField G D_u D_v X c p 1 =
      -(D_v * (Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 1) p) +
        brusselatorReaction (X p) c 1 := by simp [brusselatorField]
/-- On spatially homogeneous grid fields `fun _ ↦ x`, `brusselatorField` reduces to
`brusselatorReaction x c`. -/
@[simp] theorem brusselatorField_const (G : ℕ) [NeZero G] (D_u D_v : ℝ)
    (x c : Euc 2) (p : ZMod G × ZMod G) :
    brusselatorField G D_u D_v (fun _ ↦ x) c p = brusselatorReaction x c := by
  ext k; fin_cases k <;> simp
/-- Five-point stencil expansion of `brusselatorField` at `(i, j)`. -/
theorem brusselatorField_stencil (G : ℕ) [NeZero G] (D_u D_v : ℝ)
    (X : ZMod G × ZMod G → Euc 2) (c : Euc 2) (i j : ZMod G) :
    brusselatorField G D_u D_v X c (i, j) 0 = D_u * (X (i, j + 1) 0 + X (i, j - 1) 0 +
        X (i + 1, j) 0 + X (i - 1, j) 0 - 4 * X (i, j) 0) +
        brusselatorReaction (X (i, j)) c 0 ∧
      brusselatorField G D_u D_v X c (i, j) 1 = D_v * (X (i, j + 1) 1 + X (i, j - 1) 1 +
        X (i + 1, j) 1 + X (i - 1, j) 1 - 4 * X (i, j) 1) +
        brusselatorReaction (X (i, j)) c 1 := by
  simp only [brusselatorField_apply_zero, brusselatorField_apply_one,
    Matrix.periodicLaplacian2D_mulVec]
  constructor <;> ring
/-- Spatial conservation of diffusion and cancellation of quadratic reaction terms in the
2D Brusselator PDE: `∑ p, (U_t(p) + V_t(p)) = ∑ p, (A - U(p))`. -/
theorem sum_brusselatorField_total (G : ℕ) [NeZero G] (D_u D_v : ℝ)
    (X : ZMod G × ZMod G → Euc 2) (c : Euc 2) :
    (∑ p : ZMod G × ZMod G, (brusselatorField G D_u D_v X c p 0 +
      brusselatorField G D_u D_v X c p 1)) = ∑ p : ZMod G × ZMod G, (c 0 - X p 0) := by
  have hpt : ∀ p : ZMod G × ZMod G,
      brusselatorField G D_u D_v X c p 0 + brusselatorField G D_u D_v X c p 1 =
        -(D_u * (Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 0) p) +
          (-(D_v * (Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 1) p)) + (c 0 - X p 0) :=
    fun p ↦ by simp; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Matrix.sum_periodicLaplacian2D_mulVec, mul_zero, neg_zero, zero_add]
/-- Homogeneous Brusselator equilibrium `(A, B / A)` for `c = (A, B)`. -/
noncomputable def brusselatorEquilibrium (c : Euc 2) : Euc 2 := WithLp.toLp 2 ![c 0, c 1 / c 0]
theorem brusselatorEquilibrium_def :
    brusselatorEquilibrium = fun c ↦ WithLp.toLp 2 ![c 0, c 1 / c 0] := by rfl
@[simp, grind =] theorem brusselatorEquilibrium_apply_zero (c : Euc 2) :
    brusselatorEquilibrium c 0 = c 0 := by rfl
@[simp, grind =] theorem brusselatorEquilibrium_apply_one (c : Euc 2) :
    brusselatorEquilibrium c 1 = c 1 / c 0 := by rfl
/-- For `c 0 ≠ 0` (`A ≠ 0`), `brusselatorReaction x c = 0` iff `x = brusselatorEquilibrium c`. -/
theorem brusselatorReaction_eq_zero_iff {c : Euc 2} (hc : c 0 ≠ 0) (x : Euc 2) :
    brusselatorReaction x c = 0 ↔ x = brusselatorEquilibrium c := by
  rw [eq_zero_fin2_iff, brusselatorReaction_apply_zero, brusselatorReaction_apply_one]
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun h ↦ by
    subst h; simp only [brusselatorEquilibrium_apply_zero, brusselatorEquilibrium_apply_one]
    exact ⟨by field_simp [hc]; ring, by field_simp [hc]; ring⟩⟩
  have hx0 : x 0 = c 0 := by linarith
  rw [hx0] at h1; have hmul : c 0 * (c 1 - x 1 * c 0) = 0 := by linear_combination h1
  exact ext_fin2 hx0 (eq_div_of_mul_eq hc (by linarith [(mul_eq_zero.mp hmul).resolve_left hc]))
/-- For `c 0 ≠ 0`, a spatially homogeneous field `fun _ ↦ x` is a steady state of
`brusselatorField` iff `x = brusselatorEquilibrium c`. -/
theorem brusselatorField_const_eq_zero_iff (G : ℕ) [NeZero G] (D_u D_v : ℝ) {c : Euc 2}
    (hc : c 0 ≠ 0) (x : Euc 2) :
    brusselatorField G D_u D_v (fun _ ↦ x) c = 0 ↔ x = brusselatorEquilibrium c := by
  rw [funext_iff]
  simp only [brusselatorField_const, Pi.zero_apply, forall_const,
    brusselatorReaction_eq_zero_iff hc]
private lemma hasFDerivAt_brusselator_coords (c x : Euc 2) :
    HasFDerivAt (fun y ↦ brusselatorReaction y c 0)
      ((-(c 1 + 1) + 2 * x 0 * x 1) • proj2 0 + x 0 ^ 2 • proj2 1) x ∧
    HasFDerivAt (fun y ↦ brusselatorReaction y c 1)
      ((c 1 - 2 * x 0 * x 1) • proj2 0 + (-x 0 ^ 2) • proj2 1) x := by
  have p0 := hasFDerivAt_coord (0 : Fin 2) x; have p1 := hasFDerivAt_coord (1 : Fin 2) x
  have hc := (hasFDerivAt_sq_coord0 x).mul p1
  refine ⟨(((hasFDerivAt_const (c 0) x).sub (p0.const_mul (c 1 + 1))).add hc).congr_fderiv ?_,
    ((p0.const_mul (c 1)).sub hc).congr_fderiv ?_⟩ <;>
    (ext v; simp only [add_apply, sub_apply, zero_apply, smul_apply, proj2, EuclideanSpace.proj,
      PiLp.proj_apply, smul_eq_mul]; ring)
/-- State Jacobian determinant `A²` of `brusselatorReaction` at `brusselatorEquilibrium c`. -/
theorem brusselator_det_fderiv_equilibrium {c : Euc 2} (hc : c 0 ≠ 0) : LinearMap.det
    (fderiv ℝ (fun y ↦ brusselatorReaction y c) (brusselatorEquilibrium c)).toLinearMap =
      c 0 ^ 2 := by
  obtain ⟨h0, h1⟩ := hasFDerivAt_brusselator_coords c (brusselatorEquilibrium c)
  rw [(det_trace_fderiv_fin2 h0 h1).1, brusselatorEquilibrium_apply_zero,
    brusselatorEquilibrium_apply_one]; field_simp [hc]; ring
/-- Strict positivity `0 < A²` of the Brusselator equilibrium Jacobian determinant for `c 0 ≠ 0`. -/
theorem brusselator_det_fderiv_equilibrium_pos {c : Euc 2} (hc : c 0 ≠ 0) : 0 < LinearMap.det
    (fderiv ℝ (fun y ↦ brusselatorReaction y c) (brusselatorEquilibrium c)).toLinearMap := by
  rw [brusselator_det_fderiv_equilibrium hc]; positivity
/-- State Jacobian trace `B - 1 - A²` of `brusselatorReaction` at `brusselatorEquilibrium c`. -/
theorem brusselator_trace_fderiv_equilibrium {c : Euc 2} (hc : c 0 ≠ 0) : LinearMap.trace ℝ (Euc 2)
    (fderiv ℝ (fun y ↦ brusselatorReaction y c) (brusselatorEquilibrium c)).toLinearMap =
      c 1 - 1 - c 0 ^ 2 := by
  obtain ⟨h0, h1⟩ := hasFDerivAt_brusselator_coords c (brusselatorEquilibrium c)
  rw [(det_trace_fderiv_fin2 h0 h1).2, brusselatorEquilibrium_apply_zero,
    brusselatorEquilibrium_apply_one]; field_simp [hc]; ring
/-- Exact Hopf instability criterion `B > 1 + A²` for the homogeneous Brusselator equilibrium. -/
theorem brusselator_trace_pos_iff {c : Euc 2} (hc : c 0 ≠ 0) : 0 < LinearMap.trace ℝ (Euc 2)
    (fderiv ℝ (fun y ↦ brusselatorReaction y c) (brusselatorEquilibrium c)).toLinearMap ↔
      1 + c 0 ^ 2 < c 1 := by
  rw [brusselator_trace_fderiv_equilibrium hc]; constructor <;> intro h <;> linarith
/-- Explicit parameter `(A, B) = (1, 3 / 2)` satisfying `B² > 1 + A²` with negative trace. -/
theorem exists_brusselator_sq_gt_and_trace_neg :
    ∃ c : Euc 2, c 0 ≠ 0 ∧ 1 + c 0 ^ 2 < c 1 ^ 2 ∧ LinearMap.trace ℝ (Euc 2)
      (fderiv ℝ (fun y ↦ brusselatorReaction y c) (brusselatorEquilibrium c)).toLinearMap < 0 := by
  refine ⟨WithLp.toLp 2 ![1, 3 / 2], by simp, by norm_num, ?_⟩
  rw [brusselator_trace_fderiv_equilibrium (by simp)]; norm_num
/-- Gray–Scott reaction kinetics `(-U V² + F (1 - U), U V² - (F + k) V)` for `c = (F, k)`. -/
def grayScottReaction (x c : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![-x 0 * x 1 ^ 2 + c 0 * (1 - x 0), x 0 * x 1 ^ 2 - (c 0 + c 1) * x 1]
theorem grayScottReaction_def : grayScottReaction = fun x c ↦
    WithLp.toLp 2 ![-x 0 * x 1 ^ 2 + c 0 * (1 - x 0), x 0 * x 1 ^ 2 - (c 0 + c 1) * x 1] := by rfl
@[simp, grind =] theorem grayScottReaction_apply_zero (x c : Euc 2) :
    grayScottReaction x c 0 = -x 0 * x 1 ^ 2 + c 0 * (1 - x 0) := by rfl
@[simp, grind =] theorem grayScottReaction_apply_one (x c : Euc 2) :
    grayScottReaction x c 1 = x 0 * x 1 ^ 2 - (c 0 + c 1) * x 1 := by rfl
/-- Semi-discretized 2D Gray–Scott reaction–diffusion PDE vector field on `ZMod G × ZMod G`,
combining periodic 5-point diffusion `D_u Δ U, D_v Δ V` via `-(Matrix.periodicLaplacian2D G *ᵥ ·)`
with `grayScottReaction`. -/
def grayScottField (G : ℕ) [NeZero G] (D_u D_v : ℝ)
    (X : ZMod G × ZMod G → Euc 2) (c : Euc 2) (p : ZMod G × ZMod G) : Euc 2 :=
  WithLp.toLp 2
    ![D_u * (-(Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 0)) p,
      D_v * (-(Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 1)) p] +
    grayScottReaction (X p) c
theorem grayScottField_def (G : ℕ) [NeZero G] (D_u D_v : ℝ) :
    grayScottField G D_u D_v = fun X c p ↦ WithLp.toLp 2
      ![D_u * (-(Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 0)) p,
        D_v * (-(Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 1)) p] +
      grayScottReaction (X p) c := by rfl
@[simp, grind =] theorem grayScottField_apply_zero (G : ℕ) [NeZero G] (D_u D_v : ℝ)
    (X : ZMod G × ZMod G → Euc 2) (c : Euc 2) (p : ZMod G × ZMod G) :
    grayScottField G D_u D_v X c p 0 =
      -(D_u * (Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 0) p) +
        grayScottReaction (X p) c 0 := by simp [grayScottField]
@[simp, grind =] theorem grayScottField_apply_one (G : ℕ) [NeZero G] (D_u D_v : ℝ)
    (X : ZMod G × ZMod G → Euc 2) (c : Euc 2) (p : ZMod G × ZMod G) :
    grayScottField G D_u D_v X c p 1 =
      -(D_v * (Matrix.periodicLaplacian2D G *ᵥ fun q ↦ X q 1) p) +
        grayScottReaction (X p) c 1 := by simp [grayScottField]
/-- On spatially homogeneous grid fields `fun _ ↦ x`, `grayScottField` reduces to
`grayScottReaction x c`. -/
@[simp] theorem grayScottField_const (G : ℕ) [NeZero G] (D_u D_v : ℝ)
    (x c : Euc 2) (p : ZMod G × ZMod G) :
    grayScottField G D_u D_v (fun _ ↦ x) c p = grayScottReaction x c := by
  ext k; fin_cases k <;> simp
/-- Spatial sum of `grayScottField` equals the spatial sum of `grayScottReaction` (diffusion terms
sum to zero by periodic discrete conservation). -/
theorem sum_grayScottField (G : ℕ) [NeZero G] (D_u D_v : ℝ)
    (X : ZMod G × ZMod G → Euc 2) (c : Euc 2) (k : Fin 2) :
    (∑ p : ZMod G × ZMod G, grayScottField G D_u D_v X c p k) =
      ∑ p : ZMod G × ZMod G, grayScottReaction (X p) c k := by
  revert k; rw [Fin.forall_fin_two]; constructor
  · simp only [grayScottField_apply_zero, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Matrix.sum_periodicLaplacian2D_mulVec, mul_zero, neg_zero, zero_add]
  · simp only [grayScottField_apply_one, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Matrix.sum_periodicLaplacian2D_mulVec, mul_zero, neg_zero, zero_add]
/-- Trivial homogeneous feed equilibrium `(1, 0)` of the Gray–Scott system. -/
def grayScottEquilibrium : Euc 2 := WithLp.toLp 2 ![1, 0]
theorem grayScottEquilibrium_def : grayScottEquilibrium = WithLp.toLp 2 ![1, 0] := by rfl
@[simp, grind =] theorem grayScottEquilibrium_apply_zero : grayScottEquilibrium 0 = 1 := by rfl
@[simp, grind =] theorem grayScottEquilibrium_apply_one : grayScottEquilibrium 1 = 0 := by rfl
/-- `(1, 0)` is an equilibrium of `grayScottReaction` for all `(F, k)`. -/
@[simp, grind =] theorem grayScottReaction_equilibrium (c : Euc 2) :
    grayScottReaction grayScottEquilibrium c = 0 := ext_fin2 (by simp) (by simp)
/-- The homogeneous feed state `fun _ ↦ grayScottEquilibrium` is a steady state of
`grayScottField`. -/
@[simp, grind =] theorem grayScottField_equilibrium (G : ℕ) [NeZero G] (D_u D_v : ℝ) (c : Euc 2) :
    grayScottField G D_u D_v (fun _ ↦ grayScottEquilibrium) c = 0 := by ext p k; simp
/-- On `V = 0` (`x 1 = 0`) with `F ≠ 0` (`c 0 ≠ 0`), `(1, 0)` is the unique equilibrium. -/
theorem grayScottReaction_eq_zero_iff_of_snd_eq_zero {x c : Euc 2} (hc0 : c 0 ≠ 0) (hx1 : x 1 = 0) :
    grayScottReaction x c = 0 ↔ x = grayScottEquilibrium := by
  rw [eq_zero_fin2_iff, grayScottReaction_apply_zero, grayScottReaction_apply_one, hx1]
  refine ⟨fun ⟨h0, _⟩ ↦ ext_fin2 ?_ (by rw [grayScottEquilibrium_apply_one]; exact hx1), fun h ↦ by
    subst h; simp⟩
  have h1x := (mul_eq_zero.mp (by linear_combination h0 : c 0 * (1 - x 0) = 0)).resolve_left hc0
  rw [grayScottEquilibrium_apply_zero]; linarith
end Papers.arxiv_2405_02154
end

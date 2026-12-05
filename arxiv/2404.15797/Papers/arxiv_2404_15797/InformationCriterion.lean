module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Petrocchi, Matthias K. Scharrer,
   Franz Pichler, and Stefan Volkwein, "Optimal Experimental Design for Large-Scale Inverse
   Problems via Multi-PDE-constrained Optimization", arXiv:2404.15797,
   https://arxiv.org/abs/2404.15797. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and properties translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.Statistics.OptimalDesign.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Analysis.Matrix.LoewnerOrder
import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Optimal Input Design Information Criterion, Sensitivity Approximation, and Optimization

Formalization of Sections 2.2 and 2.3 of Andrea Petrocchi, Matthias K. Scharrer, Franz Pichler,
and Stefan Volkwein, *Optimal Experimental Design for Large-Scale Inverse Problems via
Multi-PDE-constrained Optimization* (`arXiv:2404.15797`, `main.tex`,
lines 292–408), in `namespace Papers.«arxiv-2404.15797»`.

## Main declarations

- **Step current & $L^2$ stopping criterion**: `Papers.«arxiv-2404.15797».stepDuration`,
  `Papers.«arxiv-2404.15797».stepInterval`,
  `Papers.«arxiv-2404.15797».stepCurrent`, `Papers.«arxiv-2404.15797».l2StoppingCriterion`,
  `Papers.«arxiv-2404.15797».sq_integral_stepCurrent_sub`,
  `Papers.«arxiv-2404.15797».eLpNorm_stepCurrent_sub_eq`,
  `Papers.«arxiv-2404.15797».l2StoppingCriterion_stepCurrent_iff`.
- **D-criterion & Loewner monotonicity**: `Papers.«arxiv-2404.15797».dCriterion`,
  `Papers.«arxiv-2404.15797».dCriterionEig`,
  `Papers.«arxiv-2404.15797».dCriterionLog10`,
  `Papers.«arxiv-2404.15797».dCriterion_eq_dCriterionEig`,
  `Papers.«arxiv-2404.15797».dCriterion_antitone_loewner`,
  `Papers.«arxiv-2404.15797».dCriterionLog10_antitone_loewner`,
  `Papers.«arxiv-2404.15797».dCriterion_le_of_eigenvalues₀_last_pos`.
- **Finite-difference sensitivities & trapezoidal information matrix**:
  `Papers.«arxiv-2404.15797».fdSensitivity`, `Papers.«arxiv-2404.15797».tendsto_fdSensitivity`,
  `Papers.«arxiv-2404.15797».trapInfoMatrix`,
  `Papers.«arxiv-2404.15797».trapInfoMatrix_apply`,
  `Papers.«arxiv-2404.15797».trapInfoMatrix_isHermitian`,
  `Papers.«arxiv-2404.15797».trapInfoMatrix_posSemidef`, `Papers.«arxiv-2404.15797».uniformGrid`,
  `Papers.«arxiv-2404.15797».trapInfoMatrix_uniformGrid_eq_compositeTrapezoidal`,
  `Papers.«arxiv-2404.15797».abs_trapInfoMatrix_sub_integral_le`,
  `Papers.«arxiv-2404.15797».tendsto_trapInfoMatrix_uniformGrid`.
- **Admissible input box, design objectives, existence & witnesses**:
  `Papers.«arxiv-2404.15797».admissibleInputBox`,
  `Papers.«arxiv-2404.15797».isCompact_admissibleInputBox`,
  `Papers.«arxiv-2404.15797».nonempty_admissibleInputBox`,
  `Papers.«arxiv-2404.15797».convex_admissibleInputBox`,
  `Papers.«arxiv-2404.15797».designObj`, `Papers.«arxiv-2404.15797».penalizedDesignObj`,
  `Papers.«arxiv-2404.15797».designObj_le_penalizedDesignObj`,
  `Papers.«arxiv-2404.15797».penalizedDesignObj_le_add_card`,
  `Papers.«arxiv-2404.15797».exists_isMinOn_designObj`,
  `Papers.«arxiv-2404.15797».exists_isMinOn_penalizedDesignObj`,
  `Papers.«arxiv-2404.15797».exists_repeated_global_minimizer_of_penalizedDesignObj`,
  `Papers.«arxiv-2404.15797».witness_trapInfoMatrix_posDef`.

## Source correspondence

- `main.tex` (`\label{Section:2.2}`, `\label{Section:2.3}`):
  - Eq. `\eqref{4.2:OID_stopping_criterion_tol}` (lines 306–309):
    `Papers.«arxiv-2404.15797».l2StoppingCriterion`,
    `Papers.«arxiv-2404.15797».l2StoppingCriterion_stepCurrent_iff`.
  - D-criterion $\phi(M)$ (lines 317–328): `Papers.«arxiv-2404.15797».dCriterion`,
    `Papers.«arxiv-2404.15797».dCriterionEig`,
    `Papers.«arxiv-2404.15797».dCriterion_eq_dCriterionEig`,
    `Papers.«arxiv-2404.15797».dCriterion_antitone_loewner`.
  - Step-current parametrization (lines 336–356): `Papers.«arxiv-2404.15797».stepDuration`,
    `Papers.«arxiv-2404.15797».stepCurrent`,
    `Papers.«arxiv-2404.15797».sq_integral_stepCurrent_sub`,
    `Papers.«arxiv-2404.15797».eLpNorm_stepCurrent_sub_eq`.
  - Finite-difference sensitivities (lines 358–364): `Papers.«arxiv-2404.15797».fdSensitivity`,
    `Papers.«arxiv-2404.15797».tendsto_fdSensitivity`.
  - Trapezoidal information matrix (lines 366–372): `Papers.«arxiv-2404.15797».trapInfoMatrix`,
    `Papers.«arxiv-2404.15797».uniformGrid`,
    `Papers.«arxiv-2404.15797».trapInfoMatrix_uniformGrid_eq_compositeTrapezoidal`,
    `Papers.«arxiv-2404.15797».abs_trapInfoMatrix_sub_integral_le`,
    `Papers.«arxiv-2404.15797».tendsto_trapInfoMatrix_uniformGrid`.
  - Design optimization `\eqref{3.1:design_optimization_problem}` and penalized objective
    `\eqref{3.1:uncertainty_with_penalization}` (lines 374–408):
    `Papers.«arxiv-2404.15797».admissibleInputBox`,
    `Papers.«arxiv-2404.15797».designObj`, `Papers.«arxiv-2404.15797».penalizedDesignObj`,
    `Papers.«arxiv-2404.15797».exists_isMinOn_designObj`,
    `Papers.«arxiv-2404.15797».exists_isMinOn_penalizedDesignObj`,
    `Papers.«arxiv-2404.15797».exists_repeated_global_minimizer_of_penalizedDesignObj`.

## Formalization notes

We record formally (`exists_repeated_global_minimizer_of_penalizedDesignObj`) that the
bounded $\ell^\infty$ penalty in `\eqref{3.1:uncertainty_with_penalization}` does not by itself
exclude repeated global minimizers without an additional lower bound on the information gain.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2404_15797

/-! ### 1. Step Current Parametrization and $L^2$ Stopping Criterion -/

section StepCurrent

/-- Duration `τ_u = tf / nu` of each constant-current subinterval on `[0, tf]` (`0` if `nu = 0`). -/
noncomputable def stepDuration (tf : ℝ) (nu : ℕ) : ℝ := tf / nu
theorem stepDuration_def (tf : ℝ) (nu : ℕ) : stepDuration tf nu = tf / nu := rfl
@[simp, grind =] theorem stepDuration_zero (tf : ℝ) : stepDuration tf 0 = 0 := by
  simp [stepDuration]
@[simp, grind =] theorem stepDuration_one (tf : ℝ) : stepDuration tf 1 = tf := by
  simp [stepDuration]
/-- Nonnegativity of `stepDuration` when `0 ≤ tf`. -/
theorem stepDuration_nonneg {tf : ℝ} (htf : 0 ≤ tf) (nu : ℕ) : 0 ≤ stepDuration tf nu :=
  div_nonneg htf (Nat.cast_nonneg nu)
/-- Strict positivity of `stepDuration` when `0 < tf` and `0 < nu`. -/
theorem stepDuration_pos {tf : ℝ} (htf : 0 < tf) {nu : ℕ} (hnu : 0 < nu) :
    0 < stepDuration tf nu := div_pos htf (Nat.cast_pos.mpr hnu)
/-- The `k`-th current subinterval: `[k * τ_u, (k + 1) * τ_u)` for `k + 1 < nu`, and
`[(nu - 1) * τ_u, tf]` for `k + 1 = nu`. -/
noncomputable def stepInterval (tf : ℝ) (nu k : ℕ) : Set ℝ :=
  if k + 1 < nu then
    Set.Ico ((k : ℝ) * stepDuration tf nu) (((k + 1 : ℕ) : ℝ) * stepDuration tf nu)
  else Set.Icc ((k : ℝ) * stepDuration tf nu) tf
theorem stepInterval_def (tf : ℝ) (nu k : ℕ) : stepInterval tf nu k = if k + 1 < nu then
    Set.Ico ((k : ℝ) * stepDuration tf nu) (((k + 1 : ℕ) : ℝ) * stepDuration tf nu)
  else Set.Icc ((k : ℝ) * stepDuration tf nu) tf := rfl

private lemma measurableSet_stepInterval (tf : ℝ) (nu k : ℕ) :
    MeasurableSet (stepInterval tf nu k) := by
  rw [stepInterval_def]
  split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]

private lemma stepInterval_disjoint {tf : ℝ} (htf : 0 < tf) {nu : ℕ} {j k : Fin nu}
    (hjk : j ≠ k) : Disjoint (stepInterval tf nu j) (stepInterval tf nu k) := by
  wlog hlt : (j : ℕ) < (k : ℕ) generalizing j k
  · have hklt : (k : ℕ) < (j : ℕ) := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hjk).symm
    exact (this hjk.symm hklt).symm
  have hj_lt : (j : ℕ) + 1 < nu := by omega
  have hτ : 0 < stepDuration tf nu := stepDuration_pos htf (by omega)
  rw [Set.disjoint_left]
  intro t htj htk
  rw [stepInterval_def] at htj htk
  simp only [hj_lt, ↓reduceIte] at htj
  have hjk1 : ((j : ℕ) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt
  have hmul : (((j : ℕ) + 1 : ℕ) : ℝ) * stepDuration tf nu ≤ (k : ℝ) * stepDuration tf nu := by
    simpa only [Nat.cast_add, Nat.cast_one] using mul_le_mul_of_nonneg_right hjk1 hτ.le
  split_ifs at htk <;> linarith [htj.2, htk.1]

private lemma stepInterval_subset_Icc {tf : ℝ} (htf : 0 ≤ tf) {nu : ℕ} (hnu : 0 < nu)
    (k : Fin nu) : stepInterval tf nu k ⊆ Set.Icc 0 tf := by
  have hτ : 0 ≤ stepDuration tf nu := stepDuration_nonneg htf nu
  have hnu_ne : (nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnu.ne'
  rw [stepInterval_def]
  split_ifs with hk
  · intro t ht
    refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hτ) ht.1, ht.2.le.trans ?_⟩
    have hle : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (nu : ℝ) := by exact_mod_cast hk.le
    calc (((k : ℕ) + 1 : ℕ) : ℝ) * stepDuration tf nu
        ≤ (nu : ℝ) * stepDuration tf nu := mul_le_mul_of_nonneg_right hle hτ
      _ = tf := by rw [stepDuration_def, mul_div_cancel₀ _ hnu_ne]
  · intro t ht; exact ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) hτ) ht.1, ht.2⟩

/-- Piecewise-constant battery current function `i_u : ℝ → ℝ` encoded by the input vector
`u = [u_0, ..., u_{nu-1}, v_0] : Fin (nu + 1) → ℝ` on `[0, tf]`, vanishing outside `[0, tf]` and
when `nu = 0`. -/
noncomputable def stepCurrent (tf : ℝ) {nu : ℕ} (u : Fin (nu + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin nu, (stepInterval tf nu k).indicator (fun _ ↦ u k.castSucc) t

/-- Definitional unfolding of `Papers.«arxiv-2404.15797».stepCurrent`. -/
theorem stepCurrent_def (tf : ℝ) {nu : ℕ} (u : Fin (nu + 1) → ℝ) (t : ℝ) :
    stepCurrent tf u t =
      ∑ k : Fin nu, (stepInterval tf nu k).indicator (fun _ ↦ u k.castSucc) t := rfl

@[simp, grind =]
theorem stepCurrent_zero_nu (tf : ℝ) (u : Fin 1 → ℝ) (t : ℝ) : stepCurrent tf u t = 0 := by
  simp [stepCurrent]

/-- Subtraction of two step-current functions equals the step-current function of the difference
array. -/
theorem stepCurrent_sub (tf : ℝ) {nu : ℕ} (u w : Fin (nu + 1) → ℝ) (t : ℝ) :
    stepCurrent tf u t - stepCurrent tf w t = stepCurrent tf (u - w) t := by
  simp only [stepCurrent_def, ← Finset.sum_sub_distrib, Pi.sub_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases ht : t ∈ stepInterval tf nu k <;> simp [ht]

private lemma stepCurrent_eq_of_mem_stepInterval {tf : ℝ} (htf : 0 < tf) {nu : ℕ}
    (u : Fin (nu + 1) → ℝ) {k : Fin nu} {t : ℝ} (ht : t ∈ stepInterval tf nu k) :
    stepCurrent tf u t = u k.castSucc := by
  rw [stepCurrent_def, Finset.sum_eq_single k]
  · simp [ht]
  · intro j _ hjk; simp [Set.disjoint_left.mp (stepInterval_disjoint htf hjk.symm) ht]
  · intro hbot; exact absurd (Finset.mem_univ k) hbot

/-- Evaluation of `stepCurrent` on any interior subinterval `[k * τ_u, (k + 1) * τ_u)` with
`k + 1 < nu`. -/
theorem stepCurrent_eq_of_mem_Ico {tf : ℝ} (htf : 0 < tf) {nu : ℕ} (u : Fin (nu + 1) → ℝ)
    {k : Fin nu} (hk : (k : ℕ) + 1 < nu) {t : ℝ}
    (ht : t ∈ Set.Ico ((k : ℝ) * stepDuration tf nu) (((k : ℕ) + 1 : ℝ) * stepDuration tf nu)) :
    stepCurrent tf u t = u k.castSucc := by
  refine stepCurrent_eq_of_mem_stepInterval htf u ?_
  rw [stepInterval_def]
  simp only [hk, ↓reduceIte, Nat.cast_add, Nat.cast_one] at ht ⊢
  exact ht

/-- Evaluation of `stepCurrent` on the final subinterval `[(nu - 1) * τ_u, tf]`. -/
theorem stepCurrent_eq_last {tf : ℝ} (htf : 0 < tf) {nu : ℕ} (hnu : 0 < nu)
    (u : Fin (nu + 1) → ℝ) {t : ℝ}
    (ht : t ∈ Set.Icc (((nu - 1 : ℕ) : ℝ) * stepDuration tf nu) tf) :
    stepCurrent tf u t = u ⟨nu - 1, Nat.lt_succ_of_lt (Nat.sub_lt hnu Nat.one_pos)⟩ := by
  let klast : Fin nu := ⟨nu - 1, Nat.sub_lt hnu Nat.one_pos⟩
  have hnot_lt : ¬ ((klast : ℕ) + 1 < nu) := by dsimp [klast]; omega
  refine (stepCurrent_eq_of_mem_stepInterval (k := klast) htf u ?_).trans rfl
  rw [stepInterval_def]
  simp only [hnot_lt, ↓reduceIte]
  exact ht

/-- `stepCurrent` vanishes outside `[0, tf]` when `0 ≤ tf`. -/
theorem stepCurrent_eq_zero_of_notMem_Icc {tf : ℝ} (htf : 0 ≤ tf) {nu : ℕ}
    (u : Fin (nu + 1) → ℝ) {t : ℝ} (ht : t ∉ Set.Icc 0 tf) : stepCurrent tf u t = 0 := by
  cases nu with
  | zero => exact stepCurrent_zero_nu tf u t
  | succ m =>
    rw [stepCurrent_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    exact Set.indicator_of_notMem
      (fun hmem ↦ ht (stepInterval_subset_Icc htf (Nat.succ_pos m) k hmem)) _

/-- Measurability of `stepCurrent tf u`. -/
theorem measurable_stepCurrent (tf : ℝ) {nu : ℕ} (u : Fin (nu + 1) → ℝ) :
    Measurable (stepCurrent tf u) := by
  have heq : stepCurrent tf u =
      fun t ↦ ∑ k : Fin nu, (stepInterval tf nu k).indicator (fun _ ↦ u k.castSucc) t :=
    funext (stepCurrent_def tf u)
  rw [heq]
  exact Finset.measurable_sum _ fun k _ ↦
    measurable_const.indicator (measurableSet_stepInterval tf nu k)

/-- The $L^2(0, t_\mathsf{f})$ stopping criterion: there exists an earlier current `prev k` whose
$L^2(0, t_\mathsf{f})$ distance to `curr` on `Set.Ioo 0 tf` is strictly less than `ε`. -/
def l2StoppingCriterion (tf : ℝ) {n : ℕ} (prev : Fin n → ℝ → ℝ) (curr : ℝ → ℝ) (ε : ℝ) :
    Prop :=
  ∃ k : Fin n,
    MeasureTheory.eLpNorm (fun t ↦ curr t - prev k t) 2
      (MeasureTheory.volume.restrict (Set.Ioo 0 tf)) < ENNReal.ofReal ε
theorem l2StoppingCriterion_def (tf : ℝ) {n : ℕ} (prev : Fin n → ℝ → ℝ) (curr : ℝ → ℝ)
    (ε : ℝ) : l2StoppingCriterion tf prev curr ε ↔ ∃ k : Fin n,
      MeasureTheory.eLpNorm (fun t ↦ curr t - prev k t) 2
        (MeasureTheory.volume.restrict (Set.Ioo 0 tf)) < ENNReal.ofReal ε := Iff.rfl
@[simp, grind =] theorem l2StoppingCriterion_iff (tf : ℝ) {n : ℕ} (prev : Fin n → ℝ → ℝ)
    (curr : ℝ → ℝ) (ε : ℝ) : l2StoppingCriterion tf prev curr ε ↔ ∃ k : Fin n,
      MeasureTheory.eLpNorm (fun t ↦ curr t - prev k t) 2
        (MeasureTheory.volume.restrict (Set.Ioo 0 tf)) < ENNReal.ofReal ε := Iff.rfl

private lemma stepCurrent_sq_eq_sum_indicator {tf : ℝ} (htf : 0 < tf) {nu : ℕ}
    (d : Fin (nu + 1) → ℝ) (t : ℝ) :
    (stepCurrent tf d t) ^ 2 =
      ∑ k : Fin nu, (stepInterval tf nu k).indicator (fun _ ↦ (d k.castSucc) ^ 2) t := by
  by_cases hex : ∃ k : Fin nu, t ∈ stepInterval tf nu k
  · obtain ⟨k, hk⟩ := hex
    rw [stepCurrent_eq_of_mem_stepInterval htf d hk, Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hjk; simp [Set.disjoint_left.mp (stepInterval_disjoint htf hjk.symm) hk]
    · intro hbot; exact absurd (Finset.mem_univ k) hbot
  · push Not at hex
    have h0 : stepCurrent tf d t = 0 := by
      rw [stepCurrent_def]; exact Finset.sum_eq_zero fun k _ ↦ by simp [hex k]
    rw [h0, zero_pow two_ne_zero]
    exact (Finset.sum_eq_zero fun k _ ↦ by simp [hex k]).symm

private lemma integrable_stepInterval_indicator {tf : ℝ} (htf : 0 < tf) {nu : ℕ}
    (hnu : 0 < nu) (k : Fin nu) (c : ℝ) :
    Integrable (fun t ↦ (stepInterval tf nu k).indicator (fun _ ↦ c) t) volume := by
  have hfin : volume (stepInterval tf nu k) < ⊤ :=
    lt_of_le_of_lt (measure_mono (stepInterval_subset_Icc htf.le hnu k))
      (by rw [Real.volume_Icc, sub_zero]; exact ENNReal.ofReal_lt_top)
  exact (integrableOn_const hfin.ne).integrable_indicator (measurableSet_stepInterval tf nu k)

private lemma integral_stepInterval_indicator {tf : ℝ} (htf : 0 < tf) {nu : ℕ} (hnu : 0 < nu)
    (k : Fin nu) (c : ℝ) :
    ∫ t in (0 : ℝ)..tf, (stepInterval tf nu k).indicator (fun _ ↦ c) t =
      stepDuration tf nu * c := by
  have hτ : 0 < stepDuration tf nu := stepDuration_pos htf hnu
  have hnu_ne : (nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnu.ne'
  rw [intervalIntegral.integral_of_le htf.le]
  have hsub := stepInterval_subset_Icc htf.le hnu k
  have hIoc : ∫ t in Set.Ioc 0 tf, (stepInterval tf nu k).indicator (fun _ ↦ c) t =
      ∫ t, (stepInterval tf nu k).indicator (fun _ ↦ c) t := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have h0 : ({0} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp)
    filter_upwards [h0] with t ht0
    change t ≠ 0 at ht0
    by_cases hmem : t ∈ stepInterval tf nu k
    · have ht_Icc := hsub hmem
      simp [show t ∈ Set.Ioc 0 tf from ⟨lt_of_le_of_ne ht_Icc.1 ht0.symm, ht_Icc.2⟩, hmem]
    · by_cases ht_Ioc : t ∈ Set.Ioc 0 tf <;> simp [ht_Ioc, hmem]
  rw [hIoc, integral_indicator_const c (measurableSet_stepInterval tf nu k), Measure.real_def]
  have hvol : (volume (stepInterval tf nu k)).toReal = stepDuration tf nu := by
    rw [stepInterval_def]
    split_ifs with h
    · rw [Real.volume_Ico, ENNReal.toReal_ofReal]
      · simp only [Nat.cast_add, Nat.cast_one]; ring
      · have hle : (k : ℝ) * stepDuration tf nu ≤ (((k : ℕ) + 1 : ℕ) : ℝ) * stepDuration tf nu :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (k : ℕ)) hτ.le
        linarith
    · have hkeq : (k : ℕ) + 1 = nu := by omega
      have hlast : (k : ℝ) * stepDuration tf nu + stepDuration tf nu = tf := by
        have h1 : (((k : ℕ) + 1 : ℕ) : ℝ) * stepDuration tf nu = tf := by
          rw [hkeq, stepDuration_def, mul_div_cancel₀ _ hnu_ne]
        simp only [Nat.cast_add, Nat.cast_one] at h1; linarith
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; linarith
  rw [hvol, smul_eq_mul]

/-- Exact $L^2(0, t_\mathsf{f})$ squared integral of the difference of two step currents:
`∫ t in 0..tf, (stepCurrent tf u t - stepCurrent tf w t)^2 = τ_u * ∑ k, (u_k - w_k)^2`. -/
theorem sq_integral_stepCurrent_sub {tf : ℝ} (htf : 0 < tf) {nu : ℕ} (hnu : 0 < nu)
    (u w : Fin (nu + 1) → ℝ) :
    ∫ t in (0 : ℝ)..tf, (stepCurrent tf u t - stepCurrent tf w t) ^ 2 =
      stepDuration tf nu * ∑ k : Fin nu, (u k.castSucc - w k.castSucc) ^ 2 := by
  have hfun : (fun t ↦ (stepCurrent tf u t - stepCurrent tf w t) ^ 2) =
      fun t ↦ ∑ k : Fin nu,
        (stepInterval tf nu k).indicator (fun _ ↦ (u k.castSucc - w k.castSucc) ^ 2) t := by
    ext t; rw [stepCurrent_sub, stepCurrent_sq_eq_sum_indicator htf (u - w) t]; rfl
  rw [hfun, intervalIntegral.integral_finsetSum (fun k _ ↦
    (integrable_stepInterval_indicator htf hnu k _).intervalIntegrable), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ integral_stepInterval_indicator htf hnu k _

/-- Exact $L^2(0, t_\mathsf{f})$ norm (`MeasureTheory.eLpNorm`) of the difference of two step
currents on `volume.restrict (Set.Ioo 0 tf)`. -/
theorem eLpNorm_stepCurrent_sub_eq {tf : ℝ} (htf : 0 < tf) {nu : ℕ} (hnu : 0 < nu)
    (u w : Fin (nu + 1) → ℝ) :
    MeasureTheory.eLpNorm (fun t ↦ stepCurrent tf u t - stepCurrent tf w t) 2
        (MeasureTheory.volume.restrict (Set.Ioo 0 tf)) =
      ENNReal.ofReal
        (Real.sqrt (stepDuration tf nu * ∑ k : Fin nu, (u k.castSucc - w k.castSucc) ^ 2)) := by
  let f : ℝ → ℝ := fun t ↦ stepCurrent tf u t - stepCurrent tf w t
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 tf)) :=
    ((measurable_stepCurrent tf u).sub (measurable_stepCurrent tf w)).aestronglyMeasurable.restrict
  have hp0 : (2 : ENNReal) ≠ 0 := by norm_num
  have hpt : (2 : ENNReal) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf_meas]
  simp only [ENNReal.toReal_ofNat]
  have hf_sq_int : IntegrableOn (fun t ↦ (f t) ^ 2) (Set.Ioc 0 tf) volume := by
    have hsum_int : Integrable (fun t ↦ ∑ k : Fin nu,
        (stepInterval tf nu k).indicator (fun _ ↦ (u k.castSucc - w k.castSucc) ^ 2) t) volume :=
      integrable_finsetSum Finset.univ fun k _ ↦ integrable_stepInterval_indicator htf hnu k _
    exact (hsum_int.congr (ae_of_all _ fun t ↦ by
      dsimp only [f]
      rw [stepCurrent_sub, stepCurrent_sq_eq_sum_indicator htf (u - w) t]; rfl)).integrableOn
  have hfn : (fun t ↦ ‖f t‖ₑ ^ (2 : ℝ)) = fun t ↦ ENNReal.ofReal ((f t) ^ 2) := by
    ext t
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hlin : ∫⁻ t in Set.Ioo 0 tf, ‖f t‖ₑ ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal (∫ t in (0 : ℝ)..tf, (f t) ^ 2) := by
    rw [hfn, intervalIntegral.integral_of_le htf.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hf_sq_int (ae_of_all _ fun t ↦ sq_nonneg (f t))]
  rw [hlin, sq_integral_stepCurrent_sub htf hnu u w]
  have hS_nn : 0 ≤ stepDuration tf nu * ∑ k : Fin nu, (u k.castSucc - w k.castSucc) ^ 2 :=
    mul_nonneg (stepDuration_nonneg htf.le nu) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hS_nn (by norm_num)]

/-- Equivalence between the $L^2(0, t_\mathsf{f})$ stopping criterion on step currents and the
Euclidean norm threshold on the `nu` piecewise-constant current levels. -/
theorem l2StoppingCriterion_stepCurrent_iff {tf : ℝ} (htf : 0 < tf) {nu : ℕ} (hnu : 0 < nu)
    {n : ℕ} (prev : Fin n → Fin (nu + 1) → ℝ) (curr : Fin (nu + 1) → ℝ) (ε : ℝ) :
    l2StoppingCriterion tf (fun k ↦ stepCurrent tf (prev k)) (stepCurrent tf curr) ε ↔
      ∃ k : Fin n,
        Real.sqrt (stepDuration tf nu * ∑ j : Fin nu, (curr j.castSucc - prev k j.castSucc) ^ 2) <
          ε := by
  simp only [l2StoppingCriterion_iff, eLpNorm_stepCurrent_sub_eq htf hnu]
  refine exists_congr fun k ↦ ?_
  by_cases hε : 0 < ε
  · exact ENNReal.ofReal_lt_ofReal_iff hε
  · have hε_le : ε ≤ 0 := not_lt.mp hε
    rw [ENNReal.ofReal_of_nonpos hε_le]
    exact iff_of_false not_lt_zero (not_lt.mpr (le_trans hε_le (Real.sqrt_nonneg _)))

end StepCurrent

/-! ### 2. D-Criterion and Loewner Monotonicity -/

section DCriterion

/-- The D-optimal design uncertainty criterion $\phi(M) = -\log(\det M)$ for a `d × d` real
information matrix `M`. -/
noncomputable def dCriterion {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ := -Real.log M.det
theorem dCriterion_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    dCriterion M = -Real.log M.det := rfl
@[simp] theorem dCriterion_one (d : ℕ) : dCriterion (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [dCriterion]
/-- Eigenvalue form of the D-criterion: $\phi(M) = \log(\prod_{j} \lambda_j^{-1})$ for a real
symmetric (`IsHermitian`) matrix `M`. -/
noncomputable def dCriterionEig {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) : ℝ :=
  Real.log (∏ j : Fin d, (hM.eigenvalues j)⁻¹)
theorem dCriterionEig_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian) :
    dCriterionEig M hM = Real.log (∏ j : Fin d, (hM.eigenvalues j)⁻¹) := rfl
/-- Base-10 logarithmic D-criterion $-\log_{10}(\det M)$ for a `d × d` real information matrix
`M`. -/
noncomputable def dCriterionLog10 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  -Real.logb 10 M.det
theorem dCriterionLog10_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    dCriterionLog10 M = -Real.logb 10 M.det := rfl
@[simp]
theorem dCriterionLog10_one (d : ℕ) : dCriterionLog10 (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [dCriterionLog10]
/-- Relation between base-10 and natural-logarithm D-criteria:
`dCriterionLog10 M = dCriterion M / Real.log 10`. -/
theorem dCriterionLog10_eq_dCriterion_div {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    dCriterionLog10 M = dCriterion M / Real.log 10 := by
  rw [dCriterionLog10_def, dCriterion_def, Real.logb, neg_div]

/-- Equivalence of determinant and eigenvalue forms of the D-criterion for any positive-definite
matrix `M`: `dCriterion M = dCriterionEig M hM.isHermitian`. -/
theorem dCriterion_eq_dCriterionEig {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    dCriterion M = dCriterionEig M hM.isHermitian := by
  have hdet : M.det = ∏ j : Fin d, hM.isHermitian.eigenvalues j := by
    simpa using hM.isHermitian.det_eq_prod_eigenvalues
  rw [dCriterion_def, dCriterionEig_def, hdet, ← Real.log_inv, Finset.prod_inv_distrib]

/-- **Loewner antitonicity of the D-criterion**: if `A` is positive definite and `B - A` is
positive semidefinite, then `B` is positive definite and `dCriterion B ≤ dCriterion A`. -/
theorem dCriterion_antitone_loewner {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    B.PosDef ∧ dCriterion B ≤ dCriterion A := by
  have hB : B.PosDef := by simpa only [add_sub_cancel] using hA.add_posSemidef hBA
  have htan := Matrix.log_det_le_add_trace_mul_sub hB hA
  have htr : (B⁻¹ * (A - B)).trace ≤ 0 := by
    have hnn : 0 ≤ (B⁻¹ * (B - A)).trace := hB.inv.posSemidef.trace_mul_nonneg hBA
    have hneg : B⁻¹ * (A - B) = -(B⁻¹ * (B - A)) := by rw [← Matrix.mul_neg, neg_sub]
    rw [hneg, Matrix.trace_neg]
    linarith
  refine ⟨hB, ?_⟩
  rw [dCriterion_def, dCriterion_def]
  linarith

/-- **Loewner antitonicity of the base-10 D-criterion**: if `A.PosDef` and `(B - A).PosSemidef`,
then `B.PosDef` and `dCriterionLog10 B ≤ dCriterionLog10 A`. -/
theorem dCriterionLog10_antitone_loewner {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    B.PosDef ∧ dCriterionLog10 B ≤ dCriterionLog10 A := by
  obtain ⟨hB, hle⟩ := dCriterion_antitone_loewner hA hBA
  refine ⟨hB, ?_⟩
  rw [dCriterionLog10_eq_dCriterion_div, dCriterionLog10_eq_dCriterion_div]
  exact div_le_div_of_nonneg_right hle (Real.log_pos (by norm_num : (1 : ℝ) < 10)).le

/-- **Smallest-eigenvalue upper bound for the D-criterion**: for `0 < d`, if `M` is Hermitian with
strictly positive smallest eigenvalue `λ_min = hM.eigenvalues₀ ⟨d - 1, _⟩ > 0`, then `M` is
positive definite and `dCriterion M ≤ (d : ℝ) * (-Real.log λ_min)`. -/
theorem dCriterion_le_of_eigenvalues₀_last_pos {d : ℕ} (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian)
    (hmin : 0 < hM.eigenvalues₀
      ⟨Fintype.card (Fin d) - 1, Nat.sub_lt (by simpa using hd) Nat.one_pos⟩) :
    M.PosDef ∧
      dCriterion M ≤ (d : ℝ) * (-Real.log (hM.eigenvalues₀
        ⟨Fintype.card (Fin d) - 1, Nat.sub_lt (by simpa using hd) Nat.one_pos⟩)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hMpd : M.PosDef := hM.posDef_of_eigenvalues₀_last_pos hmin
  refine ⟨hMpd, ?_⟩
  rw [dCriterion_eq_dCriterionEig hMpd, dCriterionEig_def]
  set idx : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  rw [Finset.prod_inv_distrib, Real.log_inv, ← e.prod_comp]
  have hprod_le : ∏ k : Fin (Fintype.card (Fin d)), hM.eigenvalues₀ idx ≤
      ∏ k : Fin (Fintype.card (Fin d)), hM.eigenvalues (e k) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hmin.le) fun k _ ↦ ?_
    rw [hM.eigenvalues_apply_equivOfCardEq k]
    exact hM.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp [idx]; have hlt := k.isLt; omega)
  have hprod_pos : 0 < ∏ k : Fin (Fintype.card (Fin d)), hM.eigenvalues₀ idx :=
    Finset.prod_pos fun _ _ ↦ hmin
  have hlog := Real.log_le_log hprod_pos hprod_le
  conv_lhs at hlog =>
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Real.log_pow]
  linarith

end DCriterion

/-! ### 3. Finite-Difference Sensitivities and Trapezoidal Information Matrix -/

section SensitivitiesAndTrapInfo

/-- Forward finite-difference approximation of the `j`-th parameter sensitivity of the discretized
voltage at time `t k` with step `ν`. -/
noncomputable def fdSensitivity {d nu K : ℕ}
    (v : (Fin d → ℝ) → (Fin (nu + 1) → ℝ) → ℝ → ℝ)
    (ν : ℝ) (μ : Fin d → ℝ) (u : Fin (nu + 1) → ℝ) (t : Fin (K + 1) → ℝ)
    (j : Fin d) (k : Fin (K + 1)) : ℝ := (v (μ + ν • Pi.single j 1) u (t k) - v μ u (t k)) / ν
theorem fdSensitivity_def {d nu K : ℕ} (v : (Fin d → ℝ) → (Fin (nu + 1) → ℝ) → ℝ → ℝ)
    (ν : ℝ) (μ : Fin d → ℝ) (u : Fin (nu + 1) → ℝ) (t : Fin (K + 1) → ℝ)
    (j : Fin d) (k : Fin (K + 1)) :
    fdSensitivity v ν μ u t j k = (v (μ + ν • Pi.single j 1) u (t k) - v μ u (t k)) / ν := rfl
/-- Convergence of the forward finite-difference sensitivity `fdSensitivity v ν μ u t j k` to the
exact partial derivative `s'` as `ν → 0` (`ν ≠ 0`). -/
theorem tendsto_fdSensitivity {d nu K : ℕ}
    {v : (Fin d → ℝ) → (Fin (nu + 1) → ℝ) → ℝ → ℝ}
    {μ : Fin d → ℝ} {u : Fin (nu + 1) → ℝ} {t : Fin (K + 1) → ℝ}
    {j : Fin d} {k : Fin (K + 1)} {s' : ℝ}
    (hv : HasDerivAt (fun h : ℝ ↦ v (μ + h • Pi.single j 1) u (t k)) s' 0) :
    Filter.Tendsto (fun ν ↦ fdSensitivity v ν μ u t j k) (nhdsWithin 0 {0}ᶜ) (nhds s') := by
  refine (hasDerivAt_iff_tendsto_slope.mp hv).congr fun ν ↦ ?_
  simp [slope_def_field, fdSensitivity_def, sub_zero]
/-- Trapezoidal approximation of the `d × d` Fisher information matrix from discrete time nodes
`t : Fin (K + 1) → ℝ` and sensitivity samples `s : Fin d → Fin (K + 1) → ℝ`. -/
noncomputable def trapInfoMatrix {d K : ℕ} (t : Fin (K + 1) → ℝ) (s : Fin d → Fin (K + 1) → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ k : Fin K, ((t k.succ - t k.castSucc) / 2) •
    (ProbabilityTheory.elemInfoMatrix (fun j ↦ s j k.castSucc) +
      ProbabilityTheory.elemInfoMatrix (fun j ↦ s j k.succ))
theorem trapInfoMatrix_def {d K : ℕ} (t : Fin (K + 1) → ℝ) (s : Fin d → Fin (K + 1) → ℝ) :
    trapInfoMatrix t s = ∑ k : Fin K, ((t k.succ - t k.castSucc) / 2) •
      (ProbabilityTheory.elemInfoMatrix (fun j ↦ s j k.castSucc) +
        ProbabilityTheory.elemInfoMatrix (fun j ↦ s j k.succ)) := rfl
/-- Entrywise trapezoidal quadrature formula for `trapInfoMatrix`:
`∑ k, (s_j(k) s_l(k) + s_j(k+1) s_l(k+1)) / 2 * (t_{k+1} - t_k)`. -/
@[simp, grind =]
theorem trapInfoMatrix_apply {d K : ℕ} (t : Fin (K + 1) → ℝ) (s : Fin d → Fin (K + 1) → ℝ)
    (j l : Fin d) :
    trapInfoMatrix t s j l =
      ∑ k : Fin K, (s j k.castSucc * s l k.castSucc + s j k.succ * s l k.succ) / 2 *
        (t k.succ - t k.castSucc) := by
  simp only [trapInfoMatrix_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
    ProbabilityTheory.elemInfoMatrix_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring
/-- Symmetry (`IsHermitian`) of `trapInfoMatrix t s`. -/
theorem trapInfoMatrix_isHermitian {d K : ℕ} (t : Fin (K + 1) → ℝ)
    (s : Fin d → Fin (K + 1) → ℝ) : (trapInfoMatrix t s).IsHermitian := by
  ext j l
  simp only [Matrix.conjTranspose_apply, star_trivial, trapInfoMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ by ring
/-- Positive semidefiniteness of `trapInfoMatrix t s` whenever the time grid `t` is monotone. -/
theorem trapInfoMatrix_posSemidef {d K : ℕ} {t : Fin (K + 1) → ℝ} (ht : Monotone t)
    (s : Fin d → Fin (K + 1) → ℝ) : (trapInfoMatrix t s).PosSemidef := by
  rw [trapInfoMatrix_def]
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  have hdt : 0 ≤ (t k.succ - t k.castSucc) / 2 :=
    div_nonneg (sub_nonneg.mpr (ht k.castSucc_le_succ)) zero_le_two
  exact ((ProbabilityTheory.elemInfoMatrix_posSemidef _).add
    (ProbabilityTheory.elemInfoMatrix_posSemidef _)).smul hdt
/-- Uniform time grid `t_k = k * (tf / K)` on `[0, tf]` with `K` subintervals (`K + 1` nodes). -/
noncomputable def uniformGrid (tf : ℝ) (K : ℕ) : Fin (K + 1) → ℝ := fun k ↦ (k : ℝ) * (tf / K)
theorem uniformGrid_def (tf : ℝ) (K : ℕ) :
    uniformGrid tf K = fun k : Fin (K + 1) ↦ (k : ℝ) * (tf / K) := rfl
@[simp, grind =] theorem uniformGrid_apply (tf : ℝ) (K : ℕ) (k : Fin (K + 1)) :
    uniformGrid tf K k = (k : ℝ) * (tf / K) := rfl
/-- Initial node `0` of `uniformGrid tf K` equals `0`. -/
theorem uniformGrid_zero (tf : ℝ) (K : ℕ) : uniformGrid tf K 0 = 0 := by simp [uniformGrid]
/-- Final node `Fin.last K` of `uniformGrid tf K` equals `tf` whenever `0 < K`. -/
theorem uniformGrid_last (tf : ℝ) {K : ℕ} (hK : 0 < K) :
    uniformGrid tf K (Fin.last K) = tf := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp [uniformGrid_apply, mul_div_cancel₀ _ hK0]
/-- Monotonicity of `uniformGrid tf K` when `0 ≤ tf`. -/
theorem uniformGrid_monotone {tf : ℝ} (htf : 0 ≤ tf) (K : ℕ) :
    Monotone (uniformGrid tf K) := fun _ _ hjk ↦
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fin.le_def.mp hjk))
    (div_nonneg htf (Nat.cast_nonneg K))
/-- Agreement of `uniformGrid tf K k` with `intervalIntegral.trapezoidalNode 0 tf K k`. -/
theorem uniformGrid_eq_trapezoidalNode (tf : ℝ) (K : ℕ) (k : Fin (K + 1)) :
    uniformGrid tf K k = intervalIntegral.trapezoidalNode 0 tf K k := by
  rw [uniformGrid_apply, intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
  ring

/-- Bridge between the `(j, l)` entry of `trapInfoMatrix` on a uniform grid and
`intervalIntegral.compositeTrapezoidal` applied to the sensitivity product `x ↦ s j x * s l x`. -/
theorem trapInfoMatrix_uniformGrid_eq_compositeTrapezoidal {d : ℕ} (tf : ℝ) (K : ℕ)
    (s : Fin d → ℝ → ℝ) (j l : Fin d) :
    trapInfoMatrix (uniformGrid tf K) (fun i k ↦ s i (uniformGrid tf K k)) j l =
      intervalIntegral.compositeTrapezoidal (fun x ↦ s j x * s l x) 0 tf K := by
  rw [trapInfoMatrix_apply, intervalIntegral.compositeTrapezoidal_def]
  simp only [uniformGrid_apply, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    (s j ((k : ℝ) * (tf / K)) * s l ((k : ℝ) * (tf / K)) +
      s j (((k : ℝ) + 1) * (tf / K)) * s l (((k : ℝ) + 1) * (tf / K))) / 2 *
      (((k : ℝ) + 1) * (tf / K) - (k : ℝ) * (tf / K)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalNode_def,
    intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def]
  simp only [Nat.cast_add, Nat.cast_one, sub_zero, zero_add]
  ring

private lemma composite_prod_derivs {f₁ f₁' f₁'' f₂ f₂' f₂'' : ℝ → ℝ} {a b : ℝ}
    (hf₁ : ∀ x ∈ Icc a b, HasDerivAt f₁ (f₁' x) x)
    (hf₁' : ∀ x ∈ Icc a b, HasDerivAt f₁' (f₁'' x) x)
    (hf₁'' : ContinuousOn f₁'' (Icc a b))
    (hf₂ : ∀ x ∈ Icc a b, HasDerivAt f₂ (f₂' x) x)
    (hf₂' : ∀ x ∈ Icc a b, HasDerivAt f₂' (f₂'' x) x)
    (hf₂'' : ContinuousOn f₂'' (Icc a b)) :
    (∀ x ∈ Icc a b, HasDerivAt (fun x ↦ f₁ x * f₂ x) (f₁' x * f₂ x + f₁ x * f₂' x) x) ∧
      (∀ x ∈ Icc a b,
        HasDerivAt (fun x ↦ f₁' x * f₂ x + f₁ x * f₂' x)
          (f₁'' x * f₂ x + 2 * (f₁' x * f₂' x) + f₁ x * f₂'' x) x) ∧
      ContinuousOn (fun x ↦ f₁'' x * f₂ x + 2 * (f₁' x * f₂' x) + f₁ x * f₂'' x) (Icc a b) := by
  refine ⟨fun x hx ↦ (hf₁ x hx).mul (hf₂ x hx), fun x hx ↦ ?_, ?_⟩
  · convert ((hf₁' x hx).mul (hf₂ x hx)).add ((hf₁ x hx).mul (hf₂' x hx)) using 1; ring
  · have hf₁_c : ContinuousOn f₁ (Icc a b) :=
      fun x hx ↦ (hf₁ x hx).continuousAt.continuousWithinAt
    have hf₂_c : ContinuousOn f₂ (Icc a b) :=
      fun x hx ↦ (hf₂ x hx).continuousAt.continuousWithinAt
    have hf₁'_c : ContinuousOn f₁' (Icc a b) :=
      fun x hx ↦ (hf₁' x hx).continuousAt.continuousWithinAt
    have hf₂'_c : ContinuousOn f₂' (Icc a b) :=
      fun x hx ↦ (hf₂' x hx).continuousAt.continuousWithinAt
    exact ((hf₁''.mul hf₂_c).add (continuousOn_const.mul (hf₁'_c.mul hf₂'_c))).add
      (hf₁_c.mul hf₂'')

/-- $O(K^{-2})$ trapezoidal quadrature error bound for the uniform-grid `trapInfoMatrix` entries
of $C^2$ continuous-time sensitivities on `[0, tf]`. -/
theorem abs_trapInfoMatrix_sub_integral_le {d K : ℕ} (hK : 0 < K) {tf M : ℝ} (htf : 0 ≤ tf)
    {s s' s'' : Fin d → ℝ → ℝ} (j l : Fin d)
    (hsj : ∀ x ∈ Icc 0 tf, HasDerivAt (s j) (s' j x) x)
    (hsj' : ∀ x ∈ Icc 0 tf, HasDerivAt (s' j) (s'' j x) x)
    (hsj'' : ContinuousOn (s'' j) (Icc 0 tf))
    (hsl : ∀ x ∈ Icc 0 tf, HasDerivAt (s l) (s' l x) x)
    (hsl' : ∀ x ∈ Icc 0 tf, HasDerivAt (s' l) (s'' l x) x)
    (hsl'' : ContinuousOn (s'' l) (Icc 0 tf))
    (hM : ∀ x ∈ Icc 0 tf, |s'' j x * s l x + 2 * (s' j x * s' l x) + s j x * s'' l x| ≤ M) :
    |(∫ x in (0 : ℝ)..tf, s j x * s l x) -
        trapInfoMatrix (uniformGrid tf K) (fun i k ↦ s i (uniformGrid tf K k)) j l| ≤
      M * tf ^ 3 / (12 * (K : ℝ) ^ 2) := by
  obtain ⟨hd1, hd2, hc2⟩ := composite_prod_derivs hsj hsj' hsj'' hsl hsl' hsl''
  rw [trapInfoMatrix_uniformGrid_eq_compositeTrapezoidal tf K s j l]
  simpa only [sub_zero] using intervalIntegral.abs_integral_sub_compositeTrapezoidal_le
    htf hK hd1 hd2 (hc2.intervalIntegrable_of_Icc htf) hM

/-- Asymptotic convergence of the uniform-grid trapezoidal information matrix entries to the
continuous $L^2(0, t_\mathsf{f})$ sensitivity Gram matrix as `K → ∞`. -/
theorem tendsto_trapInfoMatrix_uniformGrid {d : ℕ} {tf : ℝ} (htf : 0 ≤ tf)
    {s s' s'' : Fin d → ℝ → ℝ} (j l : Fin d)
    (hsj : ∀ x ∈ Icc 0 tf, HasDerivAt (s j) (s' j x) x)
    (hsj' : ∀ x ∈ Icc 0 tf, HasDerivAt (s' j) (s'' j x) x)
    (hsj'' : ContinuousOn (s'' j) (Icc 0 tf))
    (hsl : ∀ x ∈ Icc 0 tf, HasDerivAt (s l) (s' l x) x)
    (hsl' : ∀ x ∈ Icc 0 tf, HasDerivAt (s' l) (s'' l x) x)
    (hsl'' : ContinuousOn (s'' l) (Icc 0 tf)) :
    Tendsto
      (fun K ↦ trapInfoMatrix (uniformGrid tf K) (fun i k ↦ s i (uniformGrid tf K k)) j l)
      atTop (nhds (∫ x in (0 : ℝ)..tf, s j x * s l x)) := by
  obtain ⟨hd1, hd2, hc2⟩ := composite_prod_derivs hsj hsj' hsj'' hsl hsl' hsl''
  exact (intervalIntegral.tendsto_compositeTrapezoidal htf hd1 hd2 hc2).congr fun K ↦
    (trapInfoMatrix_uniformGrid_eq_compositeTrapezoidal tf K s j l).symm

end SensitivitiesAndTrapInfo

/-! ### 4. Admissible Input Box, Optimal Design Objectives, and Global Minimizers -/

section DesignOptimization

/-- Box-constrained admissible input set in `Fin (nu + 1) → ℝ`: current levels
`u_j ∈ [-44 / 5, 44 / 5]` (`[-8.8, 8.8]`) for `j < nu` and initial voltage
`v_0 ∈ [33 / 10, 41 / 10]` (`[3.3, 4.1]`) at `Fin.last nu`. -/
noncomputable def admissibleInputBox (nu : ℕ) : Set (Fin (nu + 1) → ℝ) :=
  Set.univ.pi fun j : Fin (nu + 1) ↦
    if (j : ℕ) < nu then Set.Icc (-44 / 5 : ℝ) (44 / 5) else Set.Icc (33 / 10 : ℝ) (41 / 10)
theorem admissibleInputBox_def (nu : ℕ) : admissibleInputBox nu = Set.univ.pi fun j : Fin (nu + 1) ↦
    if (j : ℕ) < nu then Set.Icc (-44 / 5 : ℝ) (44 / 5) else Set.Icc (33 / 10 : ℝ) (41 / 10) := rfl
@[simp, grind =]
theorem mem_admissibleInputBox_iff (nu : ℕ) (u : Fin (nu + 1) → ℝ) :
    u ∈ admissibleInputBox nu ↔
      (∀ j : Fin nu, u j.castSucc ∈ Set.Icc (-44 / 5 : ℝ) (44 / 5)) ∧
        u (Fin.last nu) ∈ Set.Icc (33 / 10 : ℝ) (41 / 10) := by
  rw [admissibleInputBox_def, Set.mem_univ_pi]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, ?_⟩
    · simpa only [Fin.val_castSucc, j.isLt, ↓reduceIte] using h j.castSucc
    · simpa only [Fin.val_last, lt_self_iff_false, ↓reduceIte] using h (Fin.last nu)
  · rintro ⟨hu, hv⟩ j
    by_cases hj : (j : ℕ) < nu
    · simp only [hj, ↓reduceIte]; exact hu ⟨j, hj⟩
    · have hjeq : j = Fin.last nu := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
      rw [hjeq]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte]; exact hv
/-- Compactness of `admissibleInputBox nu`. -/
theorem isCompact_admissibleInputBox (nu : ℕ) : IsCompact (admissibleInputBox nu) := by
  rw [admissibleInputBox_def]; exact isCompact_univ_pi fun j ↦ by split_ifs <;> exact isCompact_Icc
/-- Nonemptiness of `admissibleInputBox nu`. -/
theorem nonempty_admissibleInputBox (nu : ℕ) : (admissibleInputBox nu).Nonempty := by
  refine ⟨fun j ↦ if (j : ℕ) < nu then 0 else 37 / 10, ?_⟩
  rw [mem_admissibleInputBox_iff]; refine ⟨fun j ↦ ?_, ?_⟩ <;> simp <;> norm_num
/-- Convexity of `admissibleInputBox nu`. -/
theorem convex_admissibleInputBox (nu : ℕ) : Convex ℝ (admissibleInputBox nu) := by
  rw [admissibleInputBox_def]; exact convex_pi fun j _ ↦ by split_ifs <;> exact convex_Icc _ _
/-- Optimal design objective function `Φ(u) = -log₁₀ det (Mprev + Mu u) + γ * ∑ j, (u j)^2`. -/
noncomputable def designObj {d nu : ℕ} (γ : ℝ) (Mprev : Matrix (Fin d) (Fin d) ℝ)
    (Mu : (Fin (nu + 1) → ℝ) → Matrix (Fin d) (Fin d) ℝ) (u : Fin (nu + 1) → ℝ) : ℝ :=
  -Real.logb 10 (Mprev + Mu u).det + γ * ∑ j : Fin (nu + 1), (u j) ^ 2
theorem designObj_def {d nu : ℕ} (γ : ℝ) (Mprev : Matrix (Fin d) (Fin d) ℝ)
    (Mu : (Fin (nu + 1) → ℝ) → Matrix (Fin d) (Fin d) ℝ) (u : Fin (nu + 1) → ℝ) :
    designObj γ Mprev Mu u =
      -Real.logb 10 (Mprev + Mu u).det + γ * ∑ j : Fin (nu + 1), (u j) ^ 2 := rfl
/-- Penalized optimal design objective function adding the repulsive penalty
`∑ r, 1 / (1 + 100 * ‖u - prevU r‖)` in the supremum (`ℓ^∞`) norm to `designObj γ Mprev Mu u`. -/
noncomputable def penalizedDesignObj {d nu : ℕ} (γ : ℝ) (Mprev : Matrix (Fin d) (Fin d) ℝ)
    (Mu : (Fin (nu + 1) → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {m : ℕ} (prevU : Fin m → Fin (nu + 1) → ℝ) (u : Fin (nu + 1) → ℝ) : ℝ :=
  designObj γ Mprev Mu u + ∑ r : Fin m, 1 / (1 + 100 * ‖u - prevU r‖)
theorem penalizedDesignObj_def {d nu : ℕ} (γ : ℝ) (Mprev : Matrix (Fin d) (Fin d) ℝ)
    (Mu : (Fin (nu + 1) → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {m : ℕ} (prevU : Fin m → Fin (nu + 1) → ℝ) (u : Fin (nu + 1) → ℝ) :
    penalizedDesignObj γ Mprev Mu prevU u =
      designObj γ Mprev Mu u + ∑ r : Fin m, 1 / (1 + 100 * ‖u - prevU r‖) := rfl
/-- Lower bound on the penalized design objective: `designObj ≤ penalizedDesignObj`. -/
theorem designObj_le_penalizedDesignObj {d nu : ℕ} (γ : ℝ) (Mprev : Matrix (Fin d) (Fin d) ℝ)
    (Mu : (Fin (nu + 1) → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {m : ℕ} (prevU : Fin m → Fin (nu + 1) → ℝ) (u : Fin (nu + 1) → ℝ) :
    designObj γ Mprev Mu u ≤ penalizedDesignObj γ Mprev Mu prevU u := by
  rw [penalizedDesignObj_def]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun r _ ↦ one_div_nonneg.mpr (by positivity))
/-- Upper bound on the penalized design objective: each of the `m` penalty terms is at most `1`, so
`penalizedDesignObj ≤ designObj + m`. -/
theorem penalizedDesignObj_le_add_card {d nu : ℕ} (γ : ℝ) (Mprev : Matrix (Fin d) (Fin d) ℝ)
    (Mu : (Fin (nu + 1) → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {m : ℕ} (prevU : Fin m → Fin (nu + 1) → ℝ) (u : Fin (nu + 1) → ℝ) :
    penalizedDesignObj γ Mprev Mu prevU u ≤ designObj γ Mprev Mu u + (m : ℝ) := by
  rw [penalizedDesignObj_def]
  refine add_le_add le_rfl ?_
  calc ∑ r : Fin m, 1 / (1 + 100 * ‖u - prevU r‖)
      ≤ ∑ _r : Fin m, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦
        div_le_one_of_le₀ (by linarith [norm_nonneg (u - prevU r)]) (by positivity)
    _ = (m : ℝ) := by simp
private lemma continuousOn_designObj {d nu : ℕ} (γ : ℝ) (Mprev : Matrix (Fin d) (Fin d) ℝ)
    (hMprev : Mprev.PosDef) {Mu : (Fin (nu + 1) → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hMu_psd : ∀ u ∈ admissibleInputBox nu, (Mu u).PosSemidef)
    (hMu_cont : ContinuousOn Mu (admissibleInputBox nu)) :
    ContinuousOn (designObj γ Mprev Mu) (admissibleInputBox nu) := by
  have hdet_cont : ContinuousOn (fun u ↦ (Mprev + Mu u).det) (admissibleInputBox nu) :=
    continuous_id.matrix_det.comp_continuousOn (continuousOn_const.add hMu_cont)
  have hlog_cont : ContinuousOn (fun u ↦ -Real.logb 10 (Mprev + Mu u).det)
      (admissibleInputBox nu) := by
    intro u hu
    have hpd : (Mprev + Mu u).PosDef := hMprev.add_posSemidef (hMu_psd u hu)
    have hlog := ContinuousWithinAt.comp (g := Real.log) (f := fun u ↦ (Mprev + Mu u).det)
      (Real.continuousAt_log hpd.det_pos.ne').continuousWithinAt (hdet_cont u hu)
      (Set.mapsTo_univ _ _)
    have hlog' : ContinuousWithinAt (fun u ↦ -(Real.log (Mprev + Mu u).det / Real.log 10))
        (admissibleInputBox nu) u := (hlog.div_const (Real.log 10)).neg
    simpa only [Real.logb] using hlog'
  have hreg_cont : ContinuousOn (fun u : Fin (nu + 1) → ℝ ↦ γ * ∑ j, (u j) ^ 2)
      (admissibleInputBox nu) :=
    (continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).pow 2)).continuousOn
  exact hlog_cont.add hreg_cont

private lemma continuousOn_penalizedDesignObj {d nu : ℕ} (γ : ℝ)
    (Mprev : Matrix (Fin d) (Fin d) ℝ) (hMprev : Mprev.PosDef)
    {Mu : (Fin (nu + 1) → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hMu_psd : ∀ u ∈ admissibleInputBox nu, (Mu u).PosSemidef)
    (hMu_cont : ContinuousOn Mu (admissibleInputBox nu))
    {m : ℕ} (prevU : Fin m → Fin (nu + 1) → ℝ) :
    ContinuousOn (penalizedDesignObj γ Mprev Mu prevU) (admissibleInputBox nu) := by
  have hpen : Continuous (fun u : Fin (nu + 1) → ℝ ↦
      ∑ r : Fin m, 1 / (1 + 100 * ‖u - prevU r‖)) := by
    refine continuous_finsetSum _ fun r _ ↦ Continuous.div continuous_const ?_ fun u ↦ ?_
    · exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).norm)
    · positivity [norm_nonneg (u - prevU r)]
  exact (continuousOn_designObj γ Mprev hMprev hMu_psd hMu_cont).add hpen.continuousOn

/-- **Existence of a global minimizer** of `designObj γ Mprev Mu` over `admissibleInputBox nu`
when `Mprev` is positive definite and `Mu` is continuous and positive semidefinite on
`admissibleInputBox nu`. -/
theorem exists_isMinOn_designObj {d nu : ℕ} (γ : ℝ) (Mprev : Matrix (Fin d) (Fin d) ℝ)
    (hMprev : Mprev.PosDef) {Mu : (Fin (nu + 1) → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hMu_psd : ∀ u ∈ admissibleInputBox nu, (Mu u).PosSemidef)
    (hMu_cont : ContinuousOn Mu (admissibleInputBox nu)) :
    ∃ ustar ∈ admissibleInputBox nu, IsMinOn (designObj γ Mprev Mu) (admissibleInputBox nu) ustar :=
  (isCompact_admissibleInputBox nu).exists_isMinOn (nonempty_admissibleInputBox nu)
    (continuousOn_designObj γ Mprev hMprev hMu_psd hMu_cont)

/-- **Existence of a global minimizer** of `penalizedDesignObj γ Mprev Mu prevU` over
`admissibleInputBox nu` when `Mprev` is positive definite and `Mu` is continuous and positive
semidefinite on `admissibleInputBox nu`. -/
theorem exists_isMinOn_penalizedDesignObj {d nu : ℕ} (γ : ℝ) (Mprev : Matrix (Fin d) (Fin d) ℝ)
    (hMprev : Mprev.PosDef) {Mu : (Fin (nu + 1) → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hMu_psd : ∀ u ∈ admissibleInputBox nu, (Mu u).PosSemidef)
    (hMu_cont : ContinuousOn Mu (admissibleInputBox nu))
    {m : ℕ} (prevU : Fin m → Fin (nu + 1) → ℝ) :
    ∃ ustar ∈ admissibleInputBox nu,
      IsMinOn (penalizedDesignObj γ Mprev Mu prevU) (admissibleInputBox nu) ustar :=
  (isCompact_admissibleInputBox nu).exists_isMinOn (nonempty_admissibleInputBox nu)
    (continuousOn_penalizedDesignObj γ Mprev hMprev hMu_psd hMu_cont prevU)

private lemma log_ten_lt_three : Real.log 10 < 3 := by
  have hexp : (10 : ℝ) < Real.exp 3 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc (10 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp

private lemma logb_gap_gt_penalty {r : ℝ} (hr : 0 < r) :
    100 * r / (1 + 100 * r) <
      Real.logb 10 ((1 + (10 ^ 6 : ℝ)) ^ 2) -
        Real.logb 10 ((1 + (10 ^ 6 : ℝ) / (1 + 10 ^ 4 * r)) ^ 2) := by
  set A : ℝ := 10 ^ 6
  set B : ℝ := 10 ^ 4
  have hc1 : 0 < 1 + A := by positivity
  have hc2 : 0 < 1 + A / (1 + B * r) := by positivity
  have hX_def : (1 + A) / (1 + A / (1 + B * r)) = (1 + A) * (1 + B * r) / (1 + A + B * r) := by
    have hd1 : 1 + B * r ≠ 0 := by positivity
    field_simp; ring
  rw [Real.logb_pow, Real.logb_pow, Nat.cast_ofNat, ← mul_sub,
    ← Real.logb_div hc1.ne' hc2.ne', hX_def]
  set X : ℝ := (1 + A) * (1 + B * r) / (1 + A + B * r)
  have hX_pos : 0 < X := by dsimp [X]; positivity
  by_cases hsmall : r ≤ 1 / 1000
  · have hlog_lb : 1 - 1 / X ≤ Real.log X := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hX_pos)
      rw [Real.log_inv, ← one_div] at h; linarith
    have h1sub : 1 - 1 / X = (A / (1 + A)) * (B * r / (1 + B * r)) := by
      dsimp [X]
      have hd1 : 1 + A ≠ 0 := by positivity
      have hd2 : 1 + B * r ≠ 0 := by positivity
      have hd3 : 1 + A + B * r ≠ 0 := by positivity
      field_simp; ring
    have hBr_le : 1 + B * r ≤ 11 := by dsimp [B]; linarith
    have hBr_lb : (10000 / 11 : ℝ) * r ≤ B * r / (1 + B * r) := by
      rw [le_div_iff₀ (by positivity)]
      calc (10000 / 11 : ℝ) * r * (1 + B * r)
          ≤ (10000 / 11 : ℝ) * r * 11 := mul_le_mul_of_nonneg_left hBr_le (by positivity)
        _ = B * r := by dsimp [B]; ring
    have hrate : (5000 / 11 : ℝ) * r ≤ 1 - 1 / X := by
      rw [h1sub]
      have hA_lb : (1 / 2 : ℝ) ≤ A / (1 + A) := by norm_num [A]
      have hmul := mul_le_mul hA_lb hBr_lb (by positivity) (by positivity)
      linarith
    have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have hlog10_lt := mul_lt_mul_of_pos_left log_ten_lt_three (by positivity : 0 < 100 * r)
    have hpen_le : 100 * r / (1 + 100 * r) ≤ 100 * r := div_le_self (by positivity) (by linarith)
    have hfinal : 100 * r < 2 * Real.log X / Real.log 10 := by
      rw [lt_div_iff₀ hlog10_pos]; linarith
    rw [Real.logb, ← mul_div_assoc]; linarith
  · have hr_ge : 1 / 1000 < r := lt_of_not_ge hsmall
    have hBr_gt : 10 < B * r := by dsimp [B]; linarith
    have hX_ge : 10 ≤ X := by
      dsimp [X]
      rw [le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hBr_gt.le (by norm_num : (0 : ℝ) ≤ 10 ^ 6 - 9)
      dsimp [A, B]; linarith
    have hlogb_ge : 1 ≤ Real.logb 10 X := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 10), Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) hX_ge)
        (Real.log_pos (by norm_num)).le
    have hpen_lt : 100 * r / (1 + 100 * r) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith

/-- **Bounded-penalty non-uniqueness witness**: there exists a continuous `d = 2` PSD information
matrix family `Mu` on `admissibleInputBox 1` (with `Mprev = 1` positive definite and `γ = 10⁻⁴`)
for which every global minimizer of `penalizedDesignObj` still repeats `prevU 0`. -/
theorem exists_repeated_global_minimizer_of_penalizedDesignObj :
    let u₀ : Fin 2 → ℝ := ![0, 33 / 10]
    let Mprev : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Mu : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun u ↦ ((10 ^ 6 : ℝ) / (1 + 10 ^ 4 * ‖u - u₀‖)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let prevU : Fin 1 → Fin 2 → ℝ := fun _ ↦ u₀
    Mprev.PosDef ∧ (∀ u ∈ admissibleInputBox 1, (Mu u).PosSemidef) ∧
      ContinuousOn Mu (admissibleInputBox 1) ∧ u₀ ∈ admissibleInputBox 1 ∧
      ∀ ustar ∈ admissibleInputBox 1,
        IsMinOn (penalizedDesignObj (10 ^ (-4 : ℝ)) Mprev Mu prevU) (admissibleInputBox 1) ustar →
          ustar = prevU 0 := by
  dsimp only
  set u₀ : Fin 2 → ℝ := ![0, 33 / 10]
  set Mprev : Matrix (Fin 2) (Fin 2) ℝ := 1
  set Mu : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun u ↦ ((10 ^ 6 : ℝ) / (1 + 10 ^ 4 * ‖u - u₀‖)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  set prevU : Fin 1 → Fin 2 → ℝ := fun _ ↦ u₀
  have hc_pos : ∀ u : Fin 2 → ℝ, 0 < (10 ^ 6 : ℝ) / (1 + 10 ^ 4 * ‖u - u₀‖) := fun u ↦
    div_pos (by norm_num) (by positivity [norm_nonneg (u - u₀)])
  have hMu_psd : ∀ u ∈ admissibleInputBox 1, (Mu u).PosSemidef := fun u _ ↦
    Matrix.PosSemidef.one.smul (hc_pos u).le
  have hMu_cont : ContinuousOn Mu (admissibleInputBox 1) := by
    have hden : Continuous (fun u : Fin 2 → ℝ ↦ 1 + 10 ^ 4 * ‖u - u₀‖) :=
      continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).norm)
    exact ((continuous_const.div hden fun u ↦ by positivity [norm_nonneg (u - u₀)]).smul
      continuous_const).continuousOn
  have hu₀_mem : u₀ ∈ admissibleInputBox 1 := by
    rw [mem_admissibleInputBox_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · fin_cases j; simp [u₀]; norm_num
    · simp [u₀]; norm_num
  refine ⟨Matrix.PosDef.one, hMu_psd, hMu_cont, hu₀_mem, fun ustar hustar_mem hmin ↦ ?_⟩
  by_contra hne
  have hmin_le : penalizedDesignObj (10 ^ (-4 : ℝ)) Mprev Mu prevU ustar ≤
      penalizedDesignObj (10 ^ (-4 : ℝ)) Mprev Mu prevU u₀ := hmin hu₀_mem
  set r : ℝ := ‖ustar - u₀‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hreg_le : ∑ j : Fin 2, (u₀ j) ^ 2 ≤ ∑ j : Fin 2, (ustar j) ^ 2 := by
    rw [mem_admissibleInputBox_iff] at hustar_mem
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h1sq : (u₀ 1) ^ 2 ≤ (ustar 1) ^ 2 := by
      simp only [u₀, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact pow_le_pow_left₀ (by norm_num) hustar_mem.2.1 2
    linarith [show (u₀ 0) ^ 2 ≤ (ustar 0) ^ 2 by simp [u₀, sq_nonneg]]
  have hdet_u₀ : (Mprev + Mu u₀).det = (1 + (10 ^ 6 : ℝ)) ^ 2 := by
    have hmat : Mprev + Mu u₀ = (1 + (10 ^ 6 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [Mprev, Mu, add_smul]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hdet_ustar :
      (Mprev + Mu ustar).det = (1 + (10 ^ 6 : ℝ) / (1 + 10 ^ 4 * r)) ^ 2 := by
    have hmat : Mprev + Mu ustar =
        (1 + (10 ^ 6 : ℝ) / (1 + 10 ^ 4 * r)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simp [Mprev, Mu, r, add_smul]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hlog_gap := logb_gap_gt_penalty hr_pos
  rw [← hdet_u₀, ← hdet_ustar] at hlog_gap
  have hstrict : penalizedDesignObj (10 ^ (-4 : ℝ)) Mprev Mu prevU u₀ <
      penalizedDesignObj (10 ^ (-4 : ℝ)) Mprev Mu prevU ustar := by
    simp only [penalizedDesignObj_def, designObj_def, Fin.sum_univ_one, prevU, sub_self, norm_zero,
      mul_zero, add_zero, div_one]
    have hreg : (10 ^ (-4 : ℝ) : ℝ) * ∑ j : Fin 2, (u₀ j) ^ 2 ≤
        (10 ^ (-4 : ℝ) : ℝ) * ∑ j : Fin 2, (ustar j) ^ 2 :=
      mul_le_mul_of_nonneg_left hreg_le (by positivity)
    have hpen_eq : 1 - 1 / (1 + 100 * r) = 100 * r / (1 + 100 * r) := by
      have hd : 1 + 100 * r ≠ 0 := by positivity
      field_simp; ring
    change _ < -Real.logb 10 (Mprev + Mu ustar).det + _ + 1 / (1 + 100 * r)
    linarith
  linarith

/-- **Concrete `d = 2` non-degenerate witness**: on `[0, 2]` with `K = 2` uniform steps and
sensitivity functions `s 0 t = 1` and `s 1 t = t`, the trapezoidal information matrix
`M = !![2, 2; 2, 3]` is strictly positive definite, satisfies `dCriterion M = dCriterionEig M ...`,
and matches exact integrals on `(s 0)^2` and `(s 0)(s 1)` as well as `M 1 1 = 3`. -/
theorem witness_trapInfoMatrix_posDef :
    let s : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun t ↦ t]
    let t : Fin 3 → ℝ := uniformGrid 2 2
    let M : Matrix (Fin 2) (Fin 2) ℝ := trapInfoMatrix t (fun j k ↦ s j (t k))
    ∃ hM : M.PosDef,
      M 0 0 = ∫ x in (0 : ℝ)..2, s 0 x * s 0 x ∧
      M 0 1 = ∫ x in (0 : ℝ)..2, s 0 x * s 1 x ∧
      M 1 1 = 3 ∧ M.det = 2 ∧ dCriterion M = dCriterionEig M hM.isHermitian := by
  dsimp only
  set s : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun t ↦ t]
  set t : Fin 3 → ℝ := uniformGrid 2 2
  set M : Matrix (Fin 2) (Fin 2) ℝ := trapInfoMatrix t (fun j k ↦ s j (t k))
  have hM_entry (j l : Fin 2) :
      M j l = (s j 0 * s l 0 + s j 1 * s l 1) / 2 + (s j 1 * s l 1 + s j 2 * s l 2) / 2 := by
    dsimp [M, t]; rw [trapInfoMatrix_apply, Fin.sum_univ_two]
    have hcs0 : (0 : Fin 2).castSucc = 0 := rfl
    have hsc0 : (0 : Fin 2).succ = 1 := rfl
    have hcs1 : (1 : Fin 2).castSucc = 1 := rfl
    have hsc1 : (1 : Fin 2).succ = 2 := rfl
    rw [hcs0, hsc0, hcs1, hsc1]
    simp only [uniformGrid_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have hM00 : M 0 0 = 2 := by rw [hM_entry]; dsimp [s]; norm_num
  have hM01 : M 0 1 = 2 := by rw [hM_entry]; dsimp [s]; norm_num
  have hM10 : M 1 0 = 2 := by rw [hM_entry]; dsimp [s]; norm_num
  have hM11 : M 1 1 = 3 := by rw [hM_entry]; dsimp [s]; norm_num
  have hM_pd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨trapInfoMatrix_isHermitian t (fun j k ↦ s j (t k)), fun {x} hx ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hM00, hM01, hM10, hM11]
    have hquad :
        x 0 * (2 * x 0 + 2 * x 1) + x 1 * (2 * x 0 + 3 * x 1) =
          2 * (x 0 + x 1) ^ 2 + x 1 ^ 2 := by ring
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      rw [hx1, add_zero, zero_pow two_ne_zero, add_zero]; positivity
    · positivity
  have hint00 : (∫ x in (0 : ℝ)..2, s 0 x * s 0 x) = 2 := by dsimp [s]; simp
  have hint01 : (∫ x in (0 : ℝ)..2, s 0 x * s 1 x) = 2 := by dsimp [s]; simp [integral_id]; norm_num
  have hdet : M.det = 2 := by rw [Matrix.det_fin_two, hM00, hM01, hM10, hM11]; norm_num
  exact ⟨hM_pd, hM00.trans hint00.symm, hM01.trans hint01.symm, hM11, hdet,
    dCriterion_eq_dCriterionEig hM_pd⟩

end DesignOptimization

end Papers.arxiv_2404_15797

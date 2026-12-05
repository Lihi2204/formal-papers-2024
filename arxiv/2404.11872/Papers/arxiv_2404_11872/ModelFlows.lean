module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunlong Yang, Yanwen Zhao, Jianbo Fang,
   Yanlong Zhang, "On length-preserving and area-preserving inverse curvature flow of planar
   curves with singularities", arXiv:2404.11872, https://arxiv.org/abs/2404.11872, DOI:
   https://doi.org/10.1016/j.jde.2025.113517. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PlanarCurve.LegendreCircle
public import PaperLib.Geometry.PlanarCurve.LegendreSupport
public import Papers.arxiv_2404_11872.Defs
public import Papers.arxiv_2404_11872.HeatSolver
public import Papers.arxiv_2404_11872.TangentialFlow

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2404_11872.AreaPreserving
import Papers.arxiv_2404_11872.HeatModes
import Papers.arxiv_2404_11872.LengthPreserving
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Gauge-Invariant Model Flows and `C^∞` Convergence (`arXiv:2404.11872`)

Global existence and `C^∞` convergence of the gauge-invariant length-preserving and
area-preserving inverse curvature flows (`\eqref{model}`), lifted from the Fourier-heat
unit-`ℓ` solutions of `HeatSolver.lean` via `tangentialReparam`, together with the main
convergence theorems (Theorems 1.1 and 1.2), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `tendstoInCInfty_comp_of_periodic`: composition preserves `C^∞` convergence for `2π`-periodic
  curves and equivariant diffeomorphisms.
* `exists_isLengthPreservingModelFlow`: global existence and `C^∞` convergence for the
  gauge-invariant length-preserving model flow (`\eqref{model}`, Theorem 1.2).
* `exists_isAreaPreservingModelFlow`: global existence and `C^∞` convergence for the
  gauge-invariant area-preserving model flow (`\eqref{model}`, Theorem 1.1).
* `thm1_1`, `thm1_1_unit`, `thm1_2`, `thm1_2_unit`: headline Theorems 1.1 and 1.2 in both
  gauge-invariant (`\eqref{model}`) and unit-`ℓ` (`\eqref{jh2}`, `\eqref{jh1}`) formulations.

## Source correspondence (`l-convex-2.tex`)

* Section 1.2 Theorems `\label{thm1.1}` and `\label{thm1.2}` (with proofs in Sections 3–4):
  `exists_isAreaPreservingModelFlow`, `exists_isLengthPreservingModelFlow`, `thm1_1`,
  `thm1_1_unit`, `thm1_2`, `thm1_2_unit`.
-/

public section

namespace Papers.arxiv_2404_11872

open Geometry MeasureTheory Set Filter intervalIntegral
open scoped ContDiff InnerProductSpace NNReal Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 5. Gauge-invariant model flows (`\eqref{model}`) and `C^∞` convergence -/

private lemma iteratedDeriv_space_eq_iteratedFDeriv {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (k : ℕ) (t θ : ℝ) :
    iteratedDeriv k (F t) θ =
      iteratedFDeriv ℝ k (Function.uncurry F) (t, θ) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) := by
  induction k generalizing θ with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (F t) = fun u ↦
        iteratedFDeriv ℝ k (Function.uncurry F) (t, u) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) from
      funext ih]
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
      (fun _ ↦ ((0 : ℝ), (1 : ℝ)))
    have hfd := ((hF.iteratedFDeriv_right (i := k) (m := ∞) (by simp)).differentiable
      (by simp) (t, θ)).hasFDerivAt
    have hpath : HasDerivAt (fun u : ℝ ↦ (t, u)) ((0 : ℝ), (1 : ℝ)) θ :=
      ((hasDerivAt_const θ t).hasFDerivAt.prodMk
        (hasDerivAt_id' θ).hasFDerivAt).hasDerivAt.congr_deriv (by simp)
    have hcomp := (L.hasFDerivAt.comp (t, θ) hfd).comp_hasDerivAt θ hpath
    change deriv ((⇑L ∘ iteratedFDeriv ℝ k (Function.uncurry F)) ∘ Prod.mk t) θ = _
    have heq : (L ∘SL fderiv ℝ (iteratedFDeriv ℝ k (Function.uncurry F)) (t, θ))
        ((0 : ℝ), (1 : ℝ)) =
        iteratedFDeriv ℝ (k + 1) (Function.uncurry F) (t, θ)
          (Fin.cons ((0 : ℝ), (1 : ℝ)) (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) := by
      rw [ContinuousLinearMap.comp_apply]; simp [L, iteratedFDeriv_succ_apply_left]
    rw [hcomp.deriv, heq]; congr 1; funext i; cases i using Fin.cases <;> rfl

private lemma abs_iteratedDeriv_space_le_iteratedFDeriv {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (k : ℕ) (t θ : ℝ) :
    |iteratedDeriv k (F t) θ| ≤ ‖iteratedFDeriv ℝ k (Function.uncurry F) (t, θ)‖ := by
  rw [iteratedDeriv_space_eq_iteratedFDeriv hF k t θ, ← Real.norm_eq_abs]
  calc ‖iteratedFDeriv ℝ k (Function.uncurry F) (t, θ) (fun _ ↦ ((0 : ℝ), (1 : ℝ)))‖
      ≤ ‖iteratedFDeriv ℝ k (Function.uncurry F) (t, θ)‖ *
          ∏ _ : Fin k, ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ k (Function.uncurry F) (t, θ)‖ := by simp [Prod.norm_def]

private lemma abs_deriv_time_iteratedDeriv_space_le_iteratedFDeriv {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (k : ℕ) (t θ : ℝ) :
    |deriv (fun s ↦ iteratedDeriv k (F s) θ) t| ≤
      ‖iteratedFDeriv ℝ (k + 1) (Function.uncurry F) (t, θ)‖ := by
  rw [show (fun s ↦ iteratedDeriv k (F s) θ) = fun s ↦
      iteratedFDeriv ℝ k (Function.uncurry F) (s, θ) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) from
    funext fun s ↦ iteratedDeriv_space_eq_iteratedFDeriv hF k s θ]
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ
    (fun _ ↦ ((0 : ℝ), (1 : ℝ)))
  have hfd := ((hF.iteratedFDeriv_right (i := k) (m := ∞) (by simp)).differentiable
    (by simp) (t, θ)).hasFDerivAt
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, θ)) ((1 : ℝ), (0 : ℝ)) t :=
    ((hasDerivAt_id' t).hasFDerivAt.prodMk
      (hasDerivAt_const t θ).hasFDerivAt).hasDerivAt.congr_deriv (by simp)
  have hcomp := (L.hasFDerivAt.comp (t, θ) hfd).comp_hasDerivAt t hpath
  change |deriv ((⇑L ∘ iteratedFDeriv ℝ k (Function.uncurry F)) ∘ fun s ↦ (s, θ)) t| ≤ _
  rw [hcomp.deriv, ← Real.norm_eq_abs]
  let v : Fin (k + 1) → ℝ × ℝ := Fin.cons ((1 : ℝ), (0 : ℝ)) (fun _ ↦ ((0 : ℝ), (1 : ℝ)))
  have heq : (L ∘SL fderiv ℝ (iteratedFDeriv ℝ k (Function.uncurry F)) (t, θ))
      ((1 : ℝ), (0 : ℝ)) = iteratedFDeriv ℝ (k + 1) (Function.uncurry F) (t, θ) v := by
    rw [ContinuousLinearMap.comp_apply]; simp [L, v, iteratedFDeriv_succ_apply_left]
  rw [heq]
  calc ‖iteratedFDeriv ℝ (k + 1) (Function.uncurry F) (t, θ) v‖
      ≤ ‖iteratedFDeriv ℝ (k + 1) (Function.uncurry F) (t, θ)‖ *
          ∏ i : Fin (k + 1), ‖v i‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ (k + 1) (Function.uncurry F) (t, θ)‖ := by
        have h1 : ∀ i : Fin (k + 1), ‖v i‖ = 1 := fun i ↦ by
          cases i using Fin.cases <;> simp [v, Prod.norm_def]
        simp [h1]

private lemma areaMeanTraj_bdd {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀)
    (hA₀ : 0 < algebraicArea γ₀) :
    (∃ M₀ ≥ 0, ∀ t : ℝ, |areaMeanTraj γ₀ t| ≤ M₀) ∧
      (∃ M₁ ≥ 0, ∀ t : ℝ, |deriv (areaMeanTraj γ₀) t| ≤ M₁) := by
  let p₀ := legendreSupportFun γ₀
  have hp0_cd := contDiff_legendreSupportFun hγ₀
  have hp0_per := periodic_legendreSupportFun hγ₀
  obtain ⟨hu_cd, hu_bd⟩ := contDiff_and_bound_fourierHeatTail hp0_cd hp0_per
  obtain ⟨C₀, hC₀, h0⟩ := hu_bd 0; obtain ⟨C₁, hC₁, h1⟩ := hu_bd 1
  obtain ⟨C₂, hC₂, h2⟩ := hu_bd 2; obtain ⟨C₃, hC₃, h3⟩ := hu_bd 3
  have hb0 : ∀ t θ, |fourierHeatTail p₀ t θ| ≤ C₀ := fun t θ ↦ by
    simpa only [iteratedDeriv_zero] using
      (abs_iteratedDeriv_space_le_iteratedFDeriv hu_cd 0 t θ).trans (h0 (t, θ))
  have hb2 : ∀ t θ, |deriv (deriv (fourierHeatTail p₀ t)) θ| ≤ C₂ := fun t θ ↦ by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      (abs_iteratedDeriv_space_le_iteratedFDeriv hu_cd 2 t θ).trans (h2 (t, θ))
  have hbt0 : ∀ t θ, |deriv (fun s ↦ fourierHeatTail p₀ s θ) t| ≤ C₁ := fun t θ ↦ by
    simpa only [iteratedDeriv_zero] using
      (abs_deriv_time_iteratedDeriv_space_le_iteratedFDeriv hu_cd 0 t θ).trans (h1 (t, θ))
  have hbt2 : ∀ t θ, |deriv (fun s ↦ deriv (deriv (fourierHeatTail p₀ s)) θ) t| ≤ C₃ :=
    fun t θ ↦ by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        (abs_deriv_time_iteratedDeriv_space_le_iteratedFDeriv hu_cd 2 t θ).trans (h3 (t, θ))
  have hTA_bd : ∀ t, |tailArea p₀ t| ≤ Real.pi * (C₀ * (C₀ + C₂)) := fun t ↦ by
    rw [tailArea_apply, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (C := C₀ * (C₀ + C₂)) fun θ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hb0 t θ) ((abs_add_le _ _).trans (add_le_add (hb0 t θ) (hb2 t θ)))
          (abs_nonneg _) hC₀
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hint
    calc (1 / 2 : ℝ) * |∫ θ in (0 : ℝ)..(2 * Real.pi), _|
        ≤ (1 / 2 : ℝ) * (C₀ * (C₀ + C₂) * (2 * Real.pi)) := by gcongr
      _ = Real.pi * (C₀ * (C₀ + C₂)) := by ring
  have hTA'_bd : ∀ t, |deriv (tailArea p₀) t| ≤
      Real.pi * (C₁ * (C₀ + C₂) + C₀ * (C₁ + C₃)) := fun t ↦ by
    have hu2 := contDiff_uncurry_deriv (contDiff_uncurry_deriv hu_cd)
    have hH : ContDiff ℝ ∞ (Function.uncurry fun s θ ↦ fourierHeatTail p₀ s θ *
        (fourierHeatTail p₀ s θ + deriv (deriv (fourierHeatTail p₀ s)) θ)) :=
      hu_cd.mul (hu_cd.add hu2)
    have hdt : HasDerivAt (tailArea p₀) ((1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (fun s ↦ fourierHeatTail p₀ s θ *
          (fourierHeatTail p₀ s θ + deriv (deriv (fourierHeatTail p₀ s)) θ)) t) t := by
      rw [tailArea_def]
      exact (hasDerivAt_integral_two_pi_of_contDiff hH t).const_mul (1 / 2 : ℝ)
    rw [hdt.deriv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖deriv (fun s ↦ fourierHeatTail p₀ s θ *
            (fourierHeatTail p₀ s θ + deriv (deriv (fourierHeatTail p₀ s)) θ)) t‖ ≤
          C₁ * (C₀ + C₂) + C₀ * (C₁ + C₃) := fun θ _ ↦ by
      have hd1 : DifferentiableAt ℝ (fun s ↦ fourierHeatTail p₀ s θ) t :=
        (hu_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
      have hd2 : DifferentiableAt ℝ (fun s ↦ deriv (deriv (fourierHeatTail p₀ s)) θ) t :=
        (hu2.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t
      have hmul := (hd1.hasDerivAt.mul (hd1.hasDerivAt.add hd2.hasDerivAt)).deriv
      change deriv (fun s ↦ fourierHeatTail p₀ s θ *
          (fourierHeatTail p₀ s θ + deriv (deriv (fourierHeatTail p₀ s)) θ)) t = _ at hmul
      rw [Real.norm_eq_abs, hmul]
      simp only [Pi.add_apply]
      calc |deriv (fun s ↦ fourierHeatTail p₀ s θ) t *
              (fourierHeatTail p₀ t θ + deriv (deriv (fourierHeatTail p₀ t)) θ) +
            fourierHeatTail p₀ t θ *
              (deriv (fun s ↦ fourierHeatTail p₀ s θ) t +
                deriv (fun s ↦ deriv (deriv (fourierHeatTail p₀ s)) θ) t)|
          ≤ |deriv (fun s ↦ fourierHeatTail p₀ s θ) t| *
              |fourierHeatTail p₀ t θ + deriv (deriv (fourierHeatTail p₀ t)) θ| +
            |fourierHeatTail p₀ t θ| *
              |deriv (fun s ↦ fourierHeatTail p₀ s θ) t +
                deriv (fun s ↦ deriv (deriv (fourierHeatTail p₀ s)) θ) t| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ C₁ * (C₀ + C₂) + C₀ * (C₁ + C₃) := add_le_add
            (mul_le_mul (hbt0 t θ)
              ((abs_add_le _ _).trans (add_le_add (hb0 t θ) (hb2 t θ))) (abs_nonneg _) hC₁)
            (mul_le_mul (hb0 t θ)
              ((abs_add_le _ _).trans (add_le_add (hbt0 t θ) (hbt2 t θ))) (abs_nonneg _) hC₀)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hint
    calc (1 / 2 : ℝ) * |∫ θ in (0 : ℝ)..(2 * Real.pi), _|
        ≤ (1 / 2 : ℝ) * ((C₁ * (C₀ + C₂) + C₀ * (C₁ + C₃)) * (2 * Real.pi)) := by gcongr
      _ = Real.pi * (C₁ * (C₀ + C₂) + C₀ * (C₁ + C₃)) := by ring
  let MA := Real.pi * (C₀ * (C₀ + C₂))
  let MA' := Real.pi * (C₁ * (C₀ + C₂) + C₀ * (C₁ + C₃))
  have hs_abs : |if 0 ≤ algebraicLength γ₀ unitOuterNormal then (1 : ℝ) else -1| = 1 := by
    split_ifs <;> norm_num
  refine ⟨⟨Real.sqrt ((algebraicArea γ₀ + MA) / Real.pi), Real.sqrt_nonneg _, fun t ↦ ?_⟩,
    ⟨MA' / (2 * Real.pi * Real.sqrt (algebraicArea γ₀ / Real.pi)), by positivity, fun t ↦ ?_⟩⟩
  · rw [areaMeanTraj_apply, abs_mul, hs_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ Real.pi_pos.le)
    linarith [(abs_le.mp (hTA_bd t)).1]
  · have hrad_ge : algebraicArea γ₀ / Real.pi ≤ (algebraicArea γ₀ - tailArea p₀ t) / Real.pi :=
      div_le_div_of_nonneg_right (by linarith [tailArea_nonpos hp0_cd hp0_per t]) Real.pi_pos.le
    have hrad_pos : 0 < (algebraicArea γ₀ - tailArea p₀ t) / Real.pi :=
      lt_of_lt_of_le (div_pos hA₀ Real.pi_pos) hrad_ge
    have hd_ta : HasDerivAt (tailArea p₀) (deriv (tailArea p₀) t) t :=
      ((contDiff_tailArea hp0_cd hp0_per).differentiable (by simp) t).hasDerivAt
    have hd_rad : HasDerivAt (fun s ↦ (algebraicArea γ₀ - tailArea p₀ s) / Real.pi)
        ((-deriv (tailArea p₀) t) / Real.pi) t :=
      (((hasDerivAt_const t (algebraicArea γ₀)).sub hd_ta).div_const Real.pi).congr_deriv
        (by simp)
    have hd_a : HasDerivAt (areaMeanTraj γ₀)
        ((if 0 ≤ algebraicLength γ₀ unitOuterNormal then (1 : ℝ) else -1) *
          ((2 * Real.sqrt ((algebraicArea γ₀ - tailArea p₀ t) / Real.pi))⁻¹ *
            ((-deriv (tailArea p₀) t) / Real.pi))) t := by
      rw [areaMeanTraj_def]
      exact (((Real.hasDerivAt_sqrt hrad_pos.ne').comp t hd_rad).const_mul
        (if 0 ≤ algebraicLength γ₀ unitOuterNormal then (1 : ℝ) else -1)).congr_deriv
        (by simp [div_eq_inv_mul])
    rw [hd_a.deriv, abs_mul, hs_abs, one_mul, abs_mul, abs_inv, abs_div,
      abs_of_pos (by positivity :
        0 < 2 * Real.sqrt ((algebraicArea γ₀ - tailArea p₀ t) / Real.pi)),
      abs_of_pos Real.pi_pos, abs_neg, inv_eq_one_div]
    have hsq_le : Real.sqrt (algebraicArea γ₀ / Real.pi) ≤
        Real.sqrt ((algebraicArea γ₀ - tailArea p₀ t) / Real.pi) := Real.sqrt_le_sqrt hrad_ge
    calc 1 / (2 * Real.sqrt ((algebraicArea γ₀ - tailArea p₀ t) / Real.pi)) *
            (|deriv (tailArea p₀) t| / Real.pi)
        ≤ 1 / (2 * Real.sqrt (algebraicArea γ₀ / Real.pi)) * (MA' / Real.pi) := mul_le_mul
            (one_div_le_one_div_of_le (by positivity) (by linarith [hsq_le]))
            (div_le_div_of_nonneg_right (hTA'_bd t) Real.pi_pos.le)
            (by positivity) (by positivity)
      _ = MA' / (2 * Real.pi * Real.sqrt (algebraicArea γ₀ / Real.pi)) := by ring

private lemma contDiff_iteratedDeriv_self {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n g) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ n ih => simpa only [iteratedDeriv_succ] using (contDiff_infty_iff_deriv.mp ih).2

private lemma contDiff_uncurry_iteratedDeriv {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry fun t θ ↦ iteratedDeriv n (F t) θ) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hF
  | succ n ih => simpa only [iteratedDeriv_succ] using contDiff_uncurry_deriv ih

private lemma integral_exp_neg_three_le {t : ℝ} :
    ∫ s in (0 : ℝ)..t, Real.exp (-3 * s) ≤ 1 / 3 := by
  have hanti : ∀ s, HasDerivAt (fun τ ↦ -(1 / 3 : ℝ) * Real.exp (-3 * τ))
      (Real.exp (-3 * s)) s := fun s ↦
    (((Real.hasDerivAt_exp (-3 * s)).comp s ((hasDerivAt_id s).const_mul (-3))).const_mul
      (-(1 / 3 : ℝ))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hanti s)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
    mul_zero, Real.exp_zero]
  linarith [Real.exp_pos (-3 * t)]

private lemma abs_le_of_linear_ode_exp3 {w a r : ℝ → ℝ} {D₁ Rk : ℝ}
    (hRk : 0 ≤ Rk) (ha_cont : Continuous a) (hr_cont : Continuous r)
    (hw0 : w 0 = 0) (hw_deriv : ∀ s, HasDerivAt w (a s * w s + r s) s)
    (hint_a : ∀ t ≥ 0, |∫ s in (0 : ℝ)..t, a s| ≤ D₁ / 3)
    (hr_bd : ∀ s ≥ 0, |r s| ≤ Rk * Real.exp (-3 * s)) {t : ℝ} (ht : 0 ≤ t) :
    |w t| ≤ (Rk / 3) * Real.exp (2 * (D₁ / 3)) := by
  let E : ℝ → ℝ := fun s ↦ Real.exp (-∫ τ in (0 : ℝ)..s, a τ)
  have hE_deriv : ∀ s, HasDerivAt E (-a s * E s) s := fun s ↦
    ((intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable 0 s)
      (ha_cont.stronglyMeasurableAtFilter _ _) ha_cont.continuousAt).neg.exp).congr_deriv
      (by simp only [E, Pi.neg_apply]; ring)
  have hprod : ∀ s, HasDerivAt (fun τ ↦ w τ * E τ) (r s * E s) s := fun s ↦
    ((hw_deriv s).mul (hE_deriv s)).congr_deriv (by ring)
  have hE_cont : Continuous E := Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive (fun s u ↦ ha_cont.intervalIntegrable s u) 0).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprod s)
    ((hr_cont.mul hE_cont).intervalIntegrable 0 t)
  rw [hw0, zero_mul, sub_zero] at hFTC
  have hE_bd : ∀ s ≥ 0, E s ≤ Real.exp (D₁ / 3) := fun s hs ↦
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hint_a s hs)).1])
  have hnorm_wE : |w t * E t| ≤ (Rk / 3) * Real.exp (D₁ / 3) := by
    rw [← hFTC]
    have hle : ‖∫ s in (0 : ℝ)..t, r s * E s‖ ≤
        ∫ s in (0 : ℝ)..t, (Rk * Real.exp (D₁ / 3)) * Real.exp (-3 * s) :=
      intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc |r s| * E s ≤ (Rk * Real.exp (-3 * s)) * Real.exp (D₁ / 3) :=
              mul_le_mul (hr_bd s hs.1.le) (hE_bd s hs.1.le) (Real.exp_pos _).le (by positivity)
          _ = (Rk * Real.exp (D₁ / 3)) * Real.exp (-3 * s) := by ring)
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hle
    calc |∫ s in (0 : ℝ)..t, r s * E s|
        ≤ (Rk * Real.exp (D₁ / 3)) * (1 / 3) :=
          hle.trans (mul_le_mul_of_nonneg_left integral_exp_neg_three_le (by positivity))
      _ = (Rk / 3) * Real.exp (D₁ / 3) := by ring
  have hE_inv : (E t)⁻¹ ≤ Real.exp (D₁ / 3) := by
    dsimp only [E]; rw [← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.mpr (abs_le.mp (hint_a t ht)).2
  calc |w t| = |w t * E t| * (E t)⁻¹ := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_inv_cancel_right₀ (Real.exp_pos _).ne']
    _ ≤ ((Rk / 3) * Real.exp (D₁ / 3)) * Real.exp (D₁ / 3) :=
        mul_le_mul hnorm_wE hE_inv (inv_nonneg.mpr (Real.exp_pos _).le) (by positivity)
    _ = (Rk / 3) * Real.exp (2 * (D₁ / 3)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma reparam_deriv_bound_step {V φ : ℝ → ℝ → ℝ}
    (hV_cd : ContDiff ℝ ∞ (Function.uncurry V))
    (hφ_cd : ContDiff ℝ ∞ (Function.uncurry φ))
    (hφ0 : ∀ θ, φ 0 θ = θ)
    (hφ_ode : ∀ s θ, HasDerivAt (fun τ ↦ φ τ θ) (V s (φ s θ)) s)
    (m : ℕ) (Mprev : ℕ → ℝ) (hMprev0 : ∀ i, 0 ≤ Mprev i)
    (hMprev : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ t ≥ 0, ∀ θ : ℝ, |iteratedDeriv i (φ t) θ| ≤ Mprev i)
    (Dv : ℕ → ℝ) (hDv0 : ∀ j, 0 ≤ Dv j)
    (hDv : ∀ j, ∀ t ≥ 0, ∀ u : ℝ, |iteratedDeriv j (V t) u| ≤ Dv j * Real.exp (-3 * t))
    (hint_a : ∀ t ≥ 0, ∀ θ, |∫ s in (0 : ℝ)..t, deriv (V s) (φ s θ)| ≤ Dv 1 / 3) :
    ∃ M ≥ 0, ∀ t ≥ 0, ∀ θ : ℝ, |iteratedDeriv (m + 2) (φ t) θ| ≤ M := by
  let Mmax : ℝ := ∑ i ∈ Finset.range (m + 2), Mprev i
  let Dmax : ℕ → ℝ := fun r ↦ ∑ i ∈ Finset.range (r + 1), Dv (i + 1)
  let Rk : ℝ := ∑ j ∈ Finset.range (m + 1), ((m + 1).choose (j + 1) : ℝ) *
    ((Nat.factorial (j + 1) : ℝ) * Dmax (j + 1) * (max Mmax 1) ^ (j + 1)) *
      Mprev (m + 1 - j)
  have hRk0 : 0 ≤ Rk := Finset.sum_nonneg fun j _ ↦ by
    have : 0 ≤ Dmax (j + 1) := Finset.sum_nonneg fun i _ ↦ hDv0 (i + 1)
    have := hMprev0 (m + 1 - j); positivity
  refine ⟨(Rk / 3) * Real.exp (2 * (Dv 1 / 3)), by positivity, fun t ht θ ↦ ?_⟩
  let w : ℝ → ℝ := fun s ↦ iteratedDeriv (m + 2) (φ s) θ
  let a : ℝ → ℝ := fun s ↦ deriv (V s) (φ s θ)
  let r : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.range (m + 1), ((m + 1).choose (j + 1) : ℝ) *
    iteratedDeriv (j + 1) (deriv (V s) ∘ φ s) θ * iteratedDeriv (m - j) (deriv (φ s)) θ
  have hw_deriv : ∀ s, HasDerivAt w (a s * w s + r s) s := fun s ↦ by
    have hdt := hasDerivAt_iteratedDeriv_of_contDiff hφ_cd hφ_ode (m + 2) s θ
    refine hdt.congr_deriv ?_
    have hVt : ContDiff ℝ ∞ (V s) := hV_cd.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    have hφt : ContDiff ℝ ∞ (φ s) := hφ_cd.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    have hdcomp : deriv (fun u ↦ V s (φ s u)) = (deriv (V s) ∘ φ s) * deriv (φ s) :=
      funext fun u ↦ (((contDiff_infty_iff_deriv.mp hVt).1 (φ s u)).hasDerivAt.comp u
        ((contDiff_infty_iff_deriv.mp hφt).1 u).hasDerivAt).deriv
    rw [iteratedDeriv_succ', hdcomp,
      iteratedDeriv_mul (((contDiff_infty_iff_deriv.mp hVt).2.comp hφt).contDiffAt.of_le
        (by simp)) ((contDiff_infty_iff_deriv.mp hφt).2.contDiffAt.of_le (by simp)),
      Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
      Function.comp_apply, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [← iteratedDeriv_succ' (n := m + 1) (f := φ s), add_comm]
  have hr_bd : ∀ s ≥ 0, |r s| ≤ Rk * Real.exp (-3 * s) := fun s hs ↦ by
    have hVt : ContDiff ℝ ∞ (V s) := hV_cd.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    have hφt : ContDiff ℝ ∞ (φ s) := hφ_cd.comp ((contDiff_const (c := s)).prodMk contDiff_id)
    calc |r s| ≤ ∑ j ∈ Finset.range (m + 1), |((m + 1).choose (j + 1) : ℝ) *
            iteratedDeriv (j + 1) (deriv (V s) ∘ φ s) θ *
            iteratedDeriv (m - j) (deriv (φ s)) θ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (m + 1), ((m + 1).choose (j + 1) : ℝ) *
            ((Nat.factorial (j + 1) : ℝ) * (Dmax (j + 1) * Real.exp (-3 * s)) *
              (max Mmax 1) ^ (j + 1)) * Mprev (m + 1 - j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjm : j < m + 1 := Finset.mem_range.mp hj
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hcomp := norm_iteratedDeriv_comp_le (contDiff_infty_iff_deriv.mp hVt).2 hφt
            (j + 1) θ (C := Dmax (j + 1) * Real.exp (-3 * s)) (M := Mmax)
            (fun i hi1 hij ↦ (hMprev i hi1 (by omega) s hs θ).trans
              (Finset.single_le_sum (f := Mprev) (fun l _ ↦ hMprev0 l)
                (Finset.mem_range.mpr (by omega))))
            (fun i hij ↦ by
              rw [Real.norm_eq_abs, ← iteratedDeriv_succ']
              exact (hDv (i + 1) s hs (φ s θ)).trans (mul_le_mul_of_nonneg_right
                (Finset.single_le_sum (f := fun l ↦ Dv (l + 1)) (fun l _ ↦ hDv0 (l + 1))
                  (Finset.mem_range.mpr (by omega))) (Real.exp_pos _).le))
          rw [Real.norm_eq_abs] at hcomp
          have hfac2 : |iteratedDeriv (m - j) (deriv (φ s)) θ| ≤ Mprev (m + 1 - j) := by
            rw [← iteratedDeriv_succ', show m - j + 1 = m + 1 - j by omega]
            exact hMprev (m + 1 - j) (by omega) (by omega) s hs θ
          have : 0 ≤ Dmax (j + 1) := Finset.sum_nonneg fun i _ ↦ hDv0 (i + 1)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg _)) hfac2
            (abs_nonneg _) (by positivity)
      _ = Rk * Real.exp (-3 * s) := by
          dsimp only [Rk]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have ha_cont : Continuous a := (contDiff_uncurry_deriv hV_cd).continuous.comp
    (continuous_id.prodMk (hφ_cd.continuous.comp (continuous_id.prodMk continuous_const)))
  have hw_cd : ContDiff ℝ ∞ w := by
    have hcd := (contDiff_uncurry_iteratedDeriv hφ_cd (m + 2)).comp
      (contDiff_id.prodMk (contDiff_const (c := θ)))
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using hcd
  have hr_cont : Continuous r := by
    have heq : r = fun s ↦ deriv w s - a s * w s := funext fun s ↦ by
      linarith [(hw_deriv s).deriv]
    rw [heq]
    exact (contDiff_infty_iff_deriv.mp hw_cd).2.continuous.sub (ha_cont.mul hw_cd.continuous)
  have hw0 : w 0 = 0 := by
    dsimp only [w]
    rw [show φ 0 = (fun x ↦ x) from funext hφ0, iteratedDeriv_succ', iteratedDeriv_succ',
      deriv_id'', deriv_const']
    change iteratedDeriv m (0 : ℝ → ℝ) θ = 0; simp
  exact abs_le_of_linear_ode_exp3 (w := w) (a := a) (r := r) hRk0 ha_cont hr_cont hw0
    hw_deriv (fun s hs ↦ hint_a s hs θ) hr_bd ht

private lemma reparam_iteratedDeriv_bounds {V : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hV_cd : ContDiff ℝ ∞ (Function.uncurry V))
    (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2)))
    (hV_per : ∀ t, Function.Periodic (V t) (2 * Real.pi))
    (hV_dec : ∀ j : ℕ, ∃ D ≥ 0, ∀ t ≥ 0, ∀ u : ℝ,
      |iteratedDeriv j (V t) u| ≤ D * Real.exp (-3 * t)) :
    ∃ φInf : ℝ → ℝ, ContDiff ℝ ∞ φInf ∧
      (∀ θ, φInf (θ + 2 * Real.pi) = φInf θ + 2 * Real.pi) ∧
      (∀ θ, 0 < deriv φInf θ) ∧ Function.Surjective φInf ∧
      TendstoInCInfty (tangentialReparam V hLip) φInf := by
  let φ := tangentialReparam V hLip
  have hφ_cd : ContDiff ℝ ∞ (Function.uncurry φ) := contDiff_tangentialReparam hV_cd hLip
  choose Dv hDv0 hDv using hV_dec
  have hint_a : ∀ t ≥ 0, ∀ θ, |∫ s in (0 : ℝ)..t, deriv (V s) (φ s θ)| ≤ Dv 1 / 3 :=
    fun t ht θ ↦ by
      have hle : ‖∫ s in (0 : ℝ)..t, deriv (V s) (φ s θ)‖ ≤
          ∫ s in (0 : ℝ)..t, Dv 1 * Real.exp (-3 * s) :=
        intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun s hs ↦ by
          rw [Real.norm_eq_abs, ← iteratedDeriv_one]; exact hDv 1 s hs.1.le (φ s θ))
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable _ _)
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_left integral_exp_neg_three_le (hDv0 1)).trans_eq
        (by ring))
  have hφ1_low : ∀ t ≥ 0, ∀ θ, Real.exp (-(Dv 1 / 3)) ≤ deriv (φ t) θ := fun t ht θ ↦ by
    rw [deriv_tangentialReparam_eq_exp hV_cd hLip t θ]
    exact Real.exp_le_exp.mpr (abs_le.mp (hint_a t ht θ)).1
  have hφ1_hi : ∀ t ≥ 0, ∀ θ, |deriv (φ t) θ| ≤ Real.exp (Dv 1 / 3) := fun t ht θ ↦ by
    rw [deriv_tangentialReparam_eq_exp hV_cd hLip t θ, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hint_a t ht θ)).2
  have hφ_bd : ∀ k : ℕ, 1 ≤ k → ∃ M ≥ 0, ∀ t ≥ 0, ∀ θ : ℝ, |iteratedDeriv k (φ t) θ| ≤ M := by
    intro k
    refine Nat.strongRecOn k fun k ih hk1 ↦ ?_
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
    · exact ⟨Real.exp (Dv 1 / 3), (Real.exp_pos _).le, fun t ht θ ↦ by
        simpa only [iteratedDeriv_one] using hφ1_hi t ht θ⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hprev' : ∀ i : ℕ, ∃ M ≥ 0,
          1 ≤ i → i ≤ m + 1 → ∀ t ≥ 0, ∀ θ : ℝ, |iteratedDeriv i (φ t) θ| ≤ M := fun i ↦ by
        by_cases hi : 1 ≤ i ∧ i ≤ m + 1
        · obtain ⟨M, hM0, hM⟩ := ih i (by omega) hi.1
          exact ⟨M, hM0, fun _ _ ↦ hM⟩
        · exact ⟨0, le_rfl, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hi⟩
      choose Mprev hMprev0 hMprev using hprev'
      exact reparam_deriv_bound_step hV_cd hφ_cd (tangentialReparam_zero hLip)
        (hasDerivAt_tangentialReparam hLip) m Mprev hMprev0 hMprev Dv hDv0 hDv hint_a
  have hF_dec : ∀ k : ℕ, ∃ D ≥ 0, ∀ t ≥ 0, ∀ θ : ℝ,
      |deriv (fun s ↦ iteratedDeriv k (φ s) θ) t| ≤ D * Real.exp (-3 * t) := fun k ↦ by
    have hbd' : ∀ i : ℕ, ∃ M ≥ 0,
        1 ≤ i → ∀ t ≥ 0, ∀ θ : ℝ, |iteratedDeriv i (φ t) θ| ≤ M := fun i ↦ by
      by_cases hi : 1 ≤ i
      · obtain ⟨M, hM0, hM⟩ := hφ_bd i hi; exact ⟨M, hM0, fun _ ↦ hM⟩
      · exact ⟨0, le_rfl, fun h1 ↦ absurd h1 hi⟩
    choose Mk hMk0 hMk using hbd'
    let Mmax : ℝ := ∑ i ∈ Finset.range (k + 1), Mk i
    let Dmax : ℝ := ∑ i ∈ Finset.range (k + 1), Dv i
    have hDmax0 : 0 ≤ Dmax := Finset.sum_nonneg fun i _ ↦ hDv0 i
    refine ⟨(Nat.factorial k : ℝ) * Dmax * (max Mmax 1) ^ k, by positivity, fun t ht θ ↦ ?_⟩
    have hdt := hasDerivAt_iteratedDeriv_of_contDiff
      hφ_cd (hasDerivAt_tangentialReparam hLip) k t θ
    rw [hdt.deriv]
    have hVt : ContDiff ℝ ∞ (V t) := hV_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have hφt : ContDiff ℝ ∞ (φ t) := hφ_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have hcomp := norm_iteratedDeriv_comp_le hVt hφt k θ
      (C := Dmax * Real.exp (-3 * t)) (M := Mmax)
      (fun i hi1 hik ↦ (hMk i hi1 t ht θ).trans (Finset.single_le_sum (f := Mk)
        (fun l _ ↦ hMk0 l) (Finset.mem_range.mpr (by omega))))
      (fun i hik ↦ by
        rw [Real.norm_eq_abs]
        exact (hDv i t ht (φ t θ)).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
          (f := Dv) (fun l _ ↦ hDv0 l) (Finset.mem_range.mpr (by omega)))
          (Real.exp_pos _).le))
    rw [Real.norm_eq_abs] at hcomp
    exact hcomp.trans_eq (by ring)
  obtain ⟨φInf, hφInf_cd, hφInf_tend⟩ := tendstoInCInfty_of_uniform_exp_deriv
    (c := 3) (by norm_num) (F := fun t k θ ↦ iteratedDeriv k (φ t) θ)
    (fun t k ↦ (contDiff_uncurry_iteratedDeriv hφ_cd k).comp
      ((contDiff_const (c := t)).prodMk contDiff_id))
    (fun t k θ ↦ (congrFun iteratedDeriv_succ θ).symm)
    (fun k θ ↦ ((contDiff_uncurry_iteratedDeriv hφ_cd k).comp
      (contDiff_id.prodMk (contDiff_const (c := θ)))).of_le (by simp))
    hF_dec
  have hφInf_eq : ∀ θ, φInf (θ + 2 * Real.pi) = φInf θ + 2 * Real.pi := fun θ ↦ by
    have h1 := hφInf_tend.tendsto_at (θ + 2 * Real.pi)
    have h0 := hφInf_tend.tendsto_at θ
    simp only [iteratedDeriv_zero] at h1 h0
    rw [show (fun t ↦ φ t (θ + 2 * Real.pi)) = fun t ↦ φ t θ + 2 * Real.pi from
      funext fun t ↦ tangentialReparam_add_two_pi hLip hV_per t θ] at h1
    exact tendsto_nhds_unique h1 (h0.add tendsto_const_nhds)
  have hφInf_pos : ∀ θ, 0 < deriv φInf θ := fun θ ↦
    lt_of_lt_of_le (Real.exp_pos (-(Dv 1 / 3)))
      (ge_of_tendsto (hφInf_tend.deriv.tendsto_at θ)
        (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; exact hφ1_low t ht θ))
  have hφInf_surj : Function.Surjective φInf := fun u ↦
    ⟨Function.invFun φInf u, (invFun_smooth_of_deriv_pos_equivariant hφInf_cd hφInf_pos
      hφInf_eq).2.1 u⟩
  exact ⟨φInf, hφInf_cd, hφInf_eq, hφInf_pos, hφInf_surj,
    by simpa only [iteratedDeriv_zero] using hφInf_tend⟩

private lemma tangential_lift_of_heatCurve {γ₀ : ℝ → ℝ²} {a₀ : ℝ → ℝ} {fu : ℝ → ℝ → ℝ}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀) (ha₀_cd : ContDiff ℝ ∞ a₀)
    (ha₀_bd : ∃ M₀ ≥ 0, ∀ t : ℝ, |a₀ t| ≤ M₀) (ha₀'_bd : ∃ M₁ ≥ 0, ∀ t : ℝ, |deriv a₀ t| ≤ M₁)
    (hfu_deriv : ∀ t u, deriv (fu t) u =
      deriv (legendreCurvatureBeta (heatCurve γ₀ a₀ t) unitOuterNormal) u) :
    let V := tangentialVectorField (heatCurve γ₀ a₀) fu
    (∃ K : ℝ≥0, LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2))) ∧
    ∀ (K : ℝ≥0) (hLip : LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2))),
      ∃ φInf : ℝ → ℝ, ContDiff ℝ ∞ φInf ∧
        (∀ θ, φInf (θ + 2 * Real.pi) = φInf θ + 2 * Real.pi) ∧
        (∀ θ, 0 < deriv φInf θ) ∧ Function.Surjective φInf ∧
        TendstoInCInfty (tangentialReparam V hLip) φInf := by
  intro V
  let p₀ := legendreSupportFun γ₀
  have hp0_cd := contDiff_legendreSupportFun hγ₀
  have hp0_per := periodic_legendreSupportFun hγ₀
  obtain ⟨hu_cd, hu_bd⟩ := contDiff_and_bound_fourierHeatTail hp0_cd hp0_per
  let q : ℝ → ℝ → ℝ := fun t u ↦ fourierHeatTail p₀ t u + deriv (deriv (fourierHeatTail p₀ t)) u
  let β : ℝ → ℝ → ℝ := fun t u ↦ a₀ t + q t u
  let g : ℝ → ℝ := fun x ↦ -x / (1 + x ^ 2)
  have hq_cd : ContDiff ℝ ∞ (Function.uncurry q) :=
    hu_cd.add (contDiff_uncurry_deriv (contDiff_uncurry_deriv hu_cd))
  have hq1_cd : ContDiff ℝ ∞ (Function.uncurry fun t u ↦ deriv (q t) u) :=
    contDiff_uncurry_deriv hq_cd
  have hβ_cd : ContDiff ℝ ∞ (Function.uncurry β) := (ha₀_cd.comp contDiff_fst).add hq_cd
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_id.neg.div ((contDiff_const (c := (1 : ℝ))).add (contDiff_id.pow 2))
      (fun _ ↦ by positivity)
  have hβ_eq : ∀ t u, legendreCurvatureBeta (heatCurve γ₀ a₀ t) unitOuterNormal u = β t u :=
    fun t u ↦ by
      rw [legendreCurvatureBeta_heatCurve hγ₀ a₀ t u]; dsimp only [β, q, p₀]; ring
  have hβ'_eq : ∀ t u,
      deriv (legendreCurvatureBeta (heatCurve γ₀ a₀ t) unitOuterNormal) u = deriv (q t) u :=
    fun t u ↦ by
      rw [show legendreCurvatureBeta (heatCurve γ₀ a₀ t) unitOuterNormal = fun x ↦ a₀ t + q t x from
        funext (hβ_eq t), deriv_const_add]
  have hV_eq : ∀ t u, V t u = g (β t u) * deriv (q t) u := fun t u ↦ by
    dsimp only [V, g]
    rw [tangentialVectorField_apply, hfu_deriv t u, hβ_eq t u, hβ'_eq t u]; ring
  have hV_cd : ContDiff ℝ ∞ (Function.uncurry V) := by
    rw [show Function.uncurry V = fun p : ℝ × ℝ ↦ g (β p.1 p.2) * deriv (q p.1) p.2 from
      funext fun p ↦ hV_eq p.1 p.2]
    exact (hg_cd.comp hβ_cd).mul hq1_cd
  have hV_per : ∀ t, Function.Periodic (V t) (2 * Real.pi) := fun t u ↦ by
    have hqp : Function.Periodic (q t) (2 * Real.pi) := fun x ↦ by
      simp only [q, periodic_fourierHeatTail p₀ t x,
        (periodic_fourierHeatTail p₀ t).deriv.deriv x]
    rw [hV_eq, hV_eq]; dsimp only [β]; rw [hqp u, hqp.deriv u]
  have hg_abs : ∀ x : ℝ, |g x| ≤ 1 := fun x ↦ by
    dsimp only [g]; rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 1 + x ^ 2),
      div_le_one (by positivity)]
    nlinarith [sq_abs x]
  have hg_deriv : ∀ x : ℝ, HasDerivAt g ((x ^ 2 - 1) / (1 + x ^ 2) ^ 2) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x :=
      (((hasDerivAt_id x).pow 2).const_add 1).congr_deriv (by simp)
    exact (h1.div h2 (by positivity)).congr_deriv (by ring)
  have hg'_abs : ∀ x : ℝ, |(x ^ 2 - 1) / (1 + x ^ 2) ^ 2| ≤ 1 := fun x ↦ by
    rw [abs_div, abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 2), div_le_one (by positivity),
      abs_le]
    constructor <;> nlinarith [sq_nonneg x]
  have hLip_ex : ∃ K : ℝ≥0, LipschitzWith K (fun p : ℝ × ℝ ↦ ((1 : ℝ), V p.1 p.2)) := by
    obtain ⟨M₁, hM₁, hM₁_bd⟩ := ha₀'_bd
    obtain ⟨B₁, hB₁, h1⟩ := hu_bd 1; obtain ⟨B₂, hB₂, h2⟩ := hu_bd 2
    obtain ⟨B₃, hB₃, h3⟩ := hu_bd 3; obtain ⟨B₄, hB₄, h4⟩ := hu_bd 4
    have hq1_eq : ∀ s x, deriv (q s) x =
        iteratedDeriv 1 (fourierHeatTail p₀ s) x + iteratedDeriv 3 (fourierHeatTail p₀ s) x :=
      fun s x ↦ by
        have hd0 := ((hu_cd.comp ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable
          (by simp) x).hasDerivAt
        have hd2 := (((contDiff_uncurry_deriv (contDiff_uncurry_deriv hu_cd)).comp
          ((contDiff_const (c := s)).prodMk contDiff_id)).differentiable (by simp) x).hasDerivAt
        have hdx : HasDerivAt (q s)
            (deriv (fourierHeatTail p₀ s) x +
              deriv (deriv (deriv (fourierHeatTail p₀ s))) x) x := hd0.add hd2
        rw [hdx.deriv, ← iteratedDeriv_one, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    have hqt : ∀ t u, |deriv (fun s ↦ q s u) t| ≤ B₁ + B₃ := fun t u ↦ by
      have hd0 := ((hu_cd.comp (contDiff_id.prodMk (contDiff_const (c := u)))).differentiable
        (by simp) t).hasDerivAt
      have hd2 := (((contDiff_uncurry_deriv (contDiff_uncurry_deriv hu_cd)).comp
        (contDiff_id.prodMk (contDiff_const (c := u)))).differentiable (by simp) t).hasDerivAt
      have hdt : HasDerivAt (fun s ↦ q s u)
          (deriv (fun s ↦ fourierHeatTail p₀ s u) t +
            deriv (fun s ↦ deriv (deriv (fourierHeatTail p₀ s)) u) t) t := hd0.add hd2
      rw [hdt.deriv, show (fun s ↦ deriv (deriv (fourierHeatTail p₀ s)) u) =
          fun s ↦ iteratedDeriv 2 (fourierHeatTail p₀ s) u from
        funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (abs_add_le _ _).trans (add_le_add
        (by simpa only [iteratedDeriv_zero] using
          (abs_deriv_time_iteratedDeriv_space_le_iteratedFDeriv hu_cd 0 t u).trans (h1 (t, u)))
        ((abs_deriv_time_iteratedDeriv_space_le_iteratedFDeriv hu_cd 2 t u).trans (h3 (t, u))))
    have hqu : ∀ t u, |deriv (q t) u| ≤ B₁ + B₃ := fun t u ↦ by
      rw [hq1_eq t u]
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_iteratedDeriv_space_le_iteratedFDeriv hu_cd 1 t u).trans (h1 (t, u)))
        ((abs_iteratedDeriv_space_le_iteratedFDeriv hu_cd 3 t u).trans (h3 (t, u))))
    have hqut : ∀ t u, |deriv (fun s ↦ deriv (q s) u) t| ≤ B₂ + B₄ := fun t u ↦ by
      rw [show (fun s ↦ deriv (q s) u) = fun s ↦
          iteratedDeriv 1 (fourierHeatTail p₀ s) u + iteratedDeriv 3 (fourierHeatTail p₀ s) u from
        funext fun s ↦ hq1_eq s u]
      have hd1 := ((contDiff_uncurry_iteratedDeriv hu_cd 1).comp
        (contDiff_id.prodMk (contDiff_const (c := u)))).differentiable (by simp) t
      have hd3 := ((contDiff_uncurry_iteratedDeriv hu_cd 3).comp
        (contDiff_id.prodMk (contDiff_const (c := u)))).differentiable (by simp) t
      have hdt : HasDerivAt (fun s ↦
          iteratedDeriv 1 (fourierHeatTail p₀ s) u + iteratedDeriv 3 (fourierHeatTail p₀ s) u)
          (deriv (fun s ↦ iteratedDeriv 1 (fourierHeatTail p₀ s) u) t +
            deriv (fun s ↦ iteratedDeriv 3 (fourierHeatTail p₀ s) u) t) t :=
        hd1.hasDerivAt.add hd3.hasDerivAt
      rw [hdt.deriv]
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_deriv_time_iteratedDeriv_space_le_iteratedFDeriv hu_cd 1 t u).trans (h2 (t, u)))
        ((abs_deriv_time_iteratedDeriv_space_le_iteratedFDeriv hu_cd 3 t u).trans (h4 (t, u))))
    have hquu : ∀ t u, |deriv (deriv (q t)) u| ≤ B₂ + B₄ := fun t u ↦ by
      rw [show deriv (q t) = fun x ↦
          iteratedDeriv 1 (fourierHeatTail p₀ t) x + iteratedDeriv 3 (fourierHeatTail p₀ t) x from
        funext (hq1_eq t)]
      have hut := hu_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id)
      have hd1 := ((contDiff_iteratedDeriv_self hut 1).differentiable (by simp) u).hasDerivAt
      have hd3 := ((contDiff_iteratedDeriv_self hut 3).differentiable (by simp) u).hasDerivAt
      have hdu : HasDerivAt (fun x ↦
          iteratedDeriv 1 (fourierHeatTail p₀ t) x + iteratedDeriv 3 (fourierHeatTail p₀ t) x)
          (deriv (iteratedDeriv 1 (fourierHeatTail p₀ t)) u +
            deriv (iteratedDeriv 3 (fourierHeatTail p₀ t)) u) u := hd1.add hd3
      rw [hdu.deriv, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_iteratedDeriv_space_le_iteratedFDeriv hu_cd 2 t u).trans (h2 (t, u)))
        ((abs_iteratedDeriv_space_le_iteratedFDeriv hu_cd 4 t u).trans (h4 (t, u))))
    let K₁ : ℝ≥0 := ⟨(M₁ + (B₁ + B₃)) * (B₁ + B₃) + (B₂ + B₄), by positivity⟩
    let K₂ : ℝ≥0 := ⟨(B₁ + B₃) * (B₁ + B₃) + (B₂ + B₄), by positivity⟩
    refine ⟨K₁ + K₂, lipschitzWith_one_prod_of_partials_le (hV_cd.differentiable (by simp))
      (fun t u ↦ ?_) (fun t u ↦ ?_)⟩
    · rw [show (fun s ↦ V s u) = fun s ↦ g (β s u) * deriv (q s) u from funext fun s ↦ hV_eq s u]
      have hdq_t : HasDerivAt (fun s ↦ q s u) (deriv (fun s ↦ q s u) t) t :=
        ((hq_cd.comp (contDiff_id.prodMk (contDiff_const (c := u)))).differentiable
          (by simp) t).hasDerivAt
      have hdβ : HasDerivAt (fun s ↦ β s u) (deriv a₀ t + deriv (fun s ↦ q s u) t) t :=
        ((ha₀_cd.differentiable (by simp) t).hasDerivAt).add hdq_t
      have hdq1 : HasDerivAt (fun s ↦ deriv (q s) u) (deriv (fun s ↦ deriv (q s) u) t) t :=
        ((hq1_cd.comp (contDiff_id.prodMk (contDiff_const (c := u)))).differentiable
          (by simp) t).hasDerivAt
      have hprod := (((hg_deriv (β t u)).comp t hdβ).mul hdq1).deriv
      change deriv (fun s ↦ g (β s u) * deriv (q s) u) t = _ at hprod
      rw [hprod]
      calc |((β t u ^ 2 - 1) / (1 + β t u ^ 2) ^ 2 * (deriv a₀ t + deriv (fun s ↦ q s u) t)) *
              deriv (q t) u + g (β t u) * deriv (fun s ↦ deriv (q s) u) t|
          ≤ |((β t u ^ 2 - 1) / (1 + β t u ^ 2) ^ 2)| *
              |deriv a₀ t + deriv (fun s ↦ q s u) t| * |deriv (q t) u| +
            |g (β t u)| * |deriv (fun s ↦ deriv (q s) u) t| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul]))
            rw [abs_mul, abs_mul]
        _ ≤ 1 * (M₁ + (B₁ + B₃)) * (B₁ + B₃) + 1 * (B₂ + B₄) := add_le_add
            (mul_le_mul (mul_le_mul (hg'_abs _) ((abs_add_le _ _).trans
                (add_le_add (hM₁_bd t) (hqt t u))) (abs_nonneg _) zero_le_one)
              (hqu t u) (abs_nonneg _) (by positivity))
            (mul_le_mul (hg_abs _) (hqut t u) (abs_nonneg _) zero_le_one)
        _ = K₁ := by change _ = (M₁ + (B₁ + B₃)) * (B₁ + B₃) + (B₂ + B₄); ring
    · rw [show V t = fun x ↦ g (β t x) * deriv (q t) x from funext (hV_eq t)]
      have hqt_cd : ContDiff ℝ ∞ (q t) :=
        hq_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id)
      have hdβ : HasDerivAt (β t) (deriv (q t) u) u :=
        ((hqt_cd.differentiable (by simp) u).hasDerivAt).const_add (a₀ t)
      have hdq1 : HasDerivAt (fun x ↦ deriv (q t) x) (deriv (deriv (q t)) u) u :=
        ((hq1_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable
          (by simp) u).hasDerivAt
      have hprod : HasDerivAt (fun x ↦ g (β t x) * deriv (q t) x)
          ((β t u ^ 2 - 1) / (1 + β t u ^ 2) ^ 2 * deriv (q t) u * deriv (q t) u +
            g (β t u) * deriv (deriv (q t)) u) u :=
        ((hg_deriv (β t u)).comp u hdβ).mul hdq1
      rw [hprod.deriv]
      calc |((β t u ^ 2 - 1) / (1 + β t u ^ 2) ^ 2 * deriv (q t) u) * deriv (q t) u +
              g (β t u) * deriv (deriv (q t)) u|
          ≤ |((β t u ^ 2 - 1) / (1 + β t u ^ 2) ^ 2)| * |deriv (q t) u| * |deriv (q t) u| +
            |g (β t u)| * |deriv (deriv (q t)) u| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ (by rw [abs_mul]))
            rw [abs_mul, abs_mul]
        _ ≤ 1 * (B₁ + B₃) * (B₁ + B₃) + 1 * (B₂ + B₄) := add_le_add
            (mul_le_mul (mul_le_mul (hg'_abs _) (hqu t u) (abs_nonneg _) zero_le_one)
              (hqu t u) (abs_nonneg _) (by positivity))
            (mul_le_mul (hg_abs _) (hquu t u) (abs_nonneg _) zero_le_one)
        _ = K₂ := by change _ = (B₁ + B₃) * (B₁ + B₃) + (B₂ + B₄); ring
  refine ⟨hLip_ex, fun K hLip ↦ ?_⟩
  choose C hC0 hC using abs_iteratedDeriv_fourierHeatTail_le hp0_cd hp0_per
  have hq_dec : ∀ j : ℕ, ∀ t ≥ 0, ∀ u : ℝ,
      |iteratedDeriv j (q t) u| ≤ (C j + C (j + 2)) * Real.exp (-3 * t) := fun j t ht u ↦ by
    have hut : ContDiff ℝ ∞ (fourierHeatTail p₀ t) :=
      hu_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have hq_eq : q t =
        fun x ↦ fourierHeatTail p₀ t x + iteratedDeriv 2 (fourierHeatTail p₀ t) x :=
      funext fun x ↦ by dsimp only [q]; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hq_eq, iteratedDeriv_fun_add (hut.contDiffAt.of_le (by simp))
        ((contDiff_iteratedDeriv_self hut 2).contDiffAt.of_le (by simp))]
    simp_rw [iteratedDeriv_eq_iterate]
    rw [← Function.iterate_add_apply]
    simp_rw [← iteratedDeriv_eq_iterate]
    refine (abs_add_le _ _).trans ((add_le_add (hC j t ht u) (hC (j + 2) t ht u)).trans ?_)
    exact le_of_eq (by ring)
  obtain ⟨M₀, _, hM₀_bd⟩ := ha₀_bd
  have hV_dec : ∀ j : ℕ, ∃ D ≥ 0, ∀ t ≥ 0, ∀ u : ℝ,
      |iteratedDeriv j (V t) u| ≤ D * Real.exp (-3 * t) := fun j ↦ by
    let R : ℝ := M₀ + (C 0 + C 2)
    have hg_bd : ∀ i : ℕ, ∃ G ≥ 0, ∀ x ∈ Set.Icc (-R) R, |iteratedDeriv i g x| ≤ G := fun i ↦ by
      obtain ⟨G, hG⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
        (hg_cd.continuous_iteratedDeriv i (by simp)).continuousOn
      exact ⟨max G 0, le_max_right _ _, fun x hx ↦
        (by simpa only [Real.norm_eq_abs] using hG x hx : |iteratedDeriv i g x| ≤ G).trans
          (le_max_left _ _)⟩
    choose G hG0 hG using hg_bd
    let Gmax : ℕ → ℝ := fun i ↦ ∑ m ∈ Finset.range (i + 1), G m
    let Qmax : ℕ → ℝ := fun i ↦ ∑ m ∈ Finset.range (i + 1), (C m + C (m + 2))
    let D : ℝ := ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ((Nat.factorial i : ℝ) * Gmax i * (max (Qmax i) 1) ^ i) *
        (C (j - i + 1) + C (j - i + 3))
    refine ⟨D, Finset.sum_nonneg fun i _ ↦ by
      have : 0 ≤ Gmax i := Finset.sum_nonneg fun m _ ↦ hG0 m
      have : 0 ≤ C (j - i + 1) + C (j - i + 3) := add_nonneg (hC0 _) (hC0 _)
      positivity, fun t ht u ↦ ?_⟩
    have hexp1 : Real.exp (-3 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hβt_cd : ContDiff ℝ ∞ (β t) := hβ_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have hq1t_cd : ContDiff ℝ ∞ (deriv (q t)) :=
      hq1_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    rw [show V t = (g ∘ β t) * deriv (q t) from funext (hV_eq t),
      iteratedDeriv_mul ((hg_cd.comp hβt_cd).contDiffAt.of_le (by simp))
        (hq1t_cd.contDiffAt.of_le (by simp))]
    calc |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i (g ∘ β t) u *
            iteratedDeriv (j - i) (deriv (q t)) u|
        ≤ ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) * iteratedDeriv i (g ∘ β t) u *
            iteratedDeriv (j - i) (deriv (q t)) u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ((Nat.factorial i : ℝ) * Gmax i * (max (Qmax i) 1) ^ i) *
            ((C (j - i + 1) + C (j - i + 3)) * Real.exp (-3 * t)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hβ_mem : β t u ∈ Set.Icc (-R) R := by
            have hq0 : |q t u| ≤ C 0 + C 2 := by
              have h := hq_dec 0 t ht u; simp only [iteratedDeriv_zero] at h
              exact h.trans (mul_le_of_le_one_right (add_nonneg (hC0 0) (hC0 2)) hexp1)
            have habs : |β t u| ≤ R := (abs_add_le (a₀ t) (q t u)).trans
              (add_le_add (hM₀_bd t) hq0)
            exact abs_le.mp habs
          have hcomp := norm_iteratedDeriv_comp_le hg_cd hβt_cd i u (C := Gmax i) (M := Qmax i)
            (fun m hm1 hmi ↦ by
              have hdm : iteratedDeriv m (β t) u = iteratedDeriv m (q t) u := by
                cases m with
                | zero => omega
                | succ m =>
                  rw [iteratedDeriv_succ', iteratedDeriv_succ',
                    show deriv (β t) = deriv (q t) from funext fun x ↦ deriv_const_add (a₀ t)]
              rw [hdm]
              have hm_le := (hq_dec m t ht u).trans
                (mul_le_of_le_one_right (add_nonneg (hC0 m) (hC0 (m + 2))) hexp1)
              exact hm_le.trans (Finset.single_le_sum (f := fun r ↦ C r + C (r + 2))
                (fun r _ ↦ add_nonneg (hC0 r) (hC0 (r + 2))) (Finset.mem_range.mpr (by omega))))
            (fun m hmi ↦ by
              rw [Real.norm_eq_abs]
              exact (hG m (β t u) hβ_mem).trans (Finset.single_le_sum (f := G)
                (fun r _ ↦ hG0 r) (Finset.mem_range.mpr (by omega))))
          rw [Real.norm_eq_abs] at hcomp
          have hq_fac : |iteratedDeriv (j - i) (deriv (q t)) u| ≤
              (C (j - i + 1) + C (j - i + 3)) * Real.exp (-3 * t) := by
            rw [← iteratedDeriv_succ']; exact hq_dec (j - i + 1) t ht u
          have hGmax0 : 0 ≤ Gmax i := Finset.sum_nonneg fun m _ ↦ hG0 m
          exact mul_le_mul (mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg _)) hq_fac
            (abs_nonneg _) (by positivity)
      _ = D * Real.exp (-3 * t) := by
          dsimp only [D]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact reparam_iteratedDeriv_bounds hV_cd hLip hV_per hV_dec

private lemma periodic_contDiff_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ContDiff ℝ ∞ g) (hper : Function.Periodic g (2 * Real.pi)) :
    UniformContinuous g ∧ ∀ j : ℕ, ∃ M ≥ 0, ∀ θ : ℝ, ‖iteratedDeriv j g θ‖ ≤ M := by
  have hbd : ∀ j : ℕ, ∃ M ≥ 0, ∀ θ : ℝ, ‖iteratedDeriv j g θ‖ ≤ M := fun j ↦ by
    have hper_j : Function.Periodic (iteratedDeriv j g) (2 * Real.pi) := by
      induction j with
      | zero => simpa only [iteratedDeriv_zero] using hper
      | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ))
      (b := 2 * Real.pi)).exists_bound_of_continuousOn
      (hg.continuous_iteratedDeriv j (by simp)).continuousOn
    refine ⟨max M 0, le_max_right _ _, fun θ ↦ ?_⟩
    let m : ℤ := ⌊θ / (2 * Real.pi)⌋
    have hmem : θ - m • (2 * Real.pi) ∈ Set.Icc 0 (2 * Real.pi) := by
      rw [zsmul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi))) Real.two_pi_pos.le
      have h2 := mul_lt_mul_of_pos_right
        (Int.lt_floor_add_one (θ / (2 * Real.pi))) Real.two_pi_pos
      rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h1 h2
      exact ⟨by linarith, by linarith⟩
    rw [← hper_j.sub_zsmul_eq (x := θ) m]
    exact (hM _ hmem).trans (le_max_left _ _)
  obtain ⟨M₁, hM₁0, hM₁⟩ := hbd 1
  have hLip : LipschitzWith ⟨M₁, hM₁0⟩ g :=
    lipschitzWith_of_nnNorm_deriv_le (hg.differentiable (by simp)) fun θ ↦ by
      change (‖deriv g θ‖₊ : ℝ) ≤ M₁
      simpa only [iteratedDeriv_one, coe_nnNorm] using hM₁ θ
  exact ⟨hLip.uniformContinuous, hbd⟩

/-- Composition preserves `TendstoInCInfty` when the limit curve is smooth and `2π`-periodic and
the limit reparametrization is smooth and `2π`-equivariant. -/
theorem tendstoInCInfty_comp_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γu : ℝ → ℝ → E} {γInf : ℝ → E} {φ : ℝ → ℝ → ℝ} {φInf : ℝ → ℝ}
    (hγu_cd : ∀ᶠ t in atTop, ContDiff ℝ ∞ (γu t)) (hγInf_cd : ContDiff ℝ ∞ γInf)
    (hγInf_per : Function.Periodic γInf (2 * Real.pi)) (hγ_t : TendstoInCInfty γu γInf)
    (hφ_cd : ∀ᶠ t in atTop, ContDiff ℝ ∞ (φ t)) (hφInf_cd : ContDiff ℝ ∞ φInf)
    (hφInf_eq : ∀ θ, φInf (θ + 2 * Real.pi) = φInf θ + 2 * Real.pi)
    (hφ_t : TendstoInCInfty φ φInf) :
    TendstoInCInfty (fun t θ ↦ γu t (φ t θ)) (γInf ∘ φInf) ∧
      (Function.Surjective φInf → Set.range (γInf ∘ φInf) = Set.range γInf) := by
  have hφInf'_per : Function.Periodic (deriv φInf) (2 * Real.pi) := fun θ ↦ by
    have hd := ((((contDiff_infty_iff_deriv.mp hφInf_cd).1 (θ + 2 * Real.pi)).hasDerivAt).comp θ
      ((hasDerivAt_id θ).add_const (2 * Real.pi))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (hφInf_eq u).symm)
    simpa using (((contDiff_infty_iff_deriv.mp hφInf_cd).1 θ).hasDerivAt.add_const
      (2 * Real.pi)).unique hd |>.symm
  have hφInf'_bd :=
    (periodic_contDiff_bounds (contDiff_infty_iff_deriv.mp hφInf_cd).2 hφInf'_per).2
  have hmain : ∀ k : ℕ, ∀ (g : ℝ → ℝ → E) (gInf : ℝ → E),
      (∀ᶠ t in atTop, ContDiff ℝ ∞ (g t)) → ContDiff ℝ ∞ gInf →
      Function.Periodic gInf (2 * Real.pi) → TendstoInCInfty g gInf →
      ∀ j ≤ k, TendstoUniformly (fun t θ ↦ iteratedDeriv j (fun u ↦ g t (φ t u)) θ)
        (iteratedDeriv j (gInf ∘ φInf)) atTop := by
    intro k
    induction k with
    | zero =>
      intro g gInf _ hgInf_cd hgInf_per hg_t j hj
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
        (periodic_contDiff_bounds hgInf_cd hgInf_per).1 (ε / 2) (half_pos hε)
      have h1 := Metric.tendstoUniformly_iff.mp
        (tendstoInCInfty_iff.mp hg_t 0) (ε / 2) (half_pos hε)
      have h2 := Metric.tendstoUniformly_iff.mp (tendstoInCInfty_iff.mp hφ_t 0) δ hδ
      filter_upwards [h1, h2] with t ht1 ht2 θ
      simp only [iteratedDeriv_zero, Function.comp_apply] at ht1 ht2 ⊢
      exact (dist_triangle _ (gInf (φ t θ)) _).trans_lt (by
        linarith [huc (ht2 θ), ht1 (φ t θ)])
    | succ k ih =>
      intro g gInf hg_cd hgInf_cd hgInf_per hg_t j hj
      cases j with
      | zero =>
        exact ih g gInf hg_cd hgInf_cd hgInf_per hg_t 0 (Nat.zero_le k)
      | succ j =>
        have hjk : j ≤ k := Nat.le_of_succ_le_succ hj
        have hcomp_t : ∀ i ≤ j, TendstoUniformly
            (fun t θ ↦ iteratedDeriv i (fun u ↦ deriv (g t) (φ t u)) θ)
            (iteratedDeriv i (deriv gInf ∘ φInf)) atTop := fun i hi ↦
          ih (fun t ↦ deriv (g t)) (deriv gInf)
            (hg_cd.mono fun _ h ↦ (contDiff_infty_iff_deriv.mp h).2)
            (contDiff_infty_iff_deriv.mp hgInf_cd).2 hgInf_per.deriv hg_t.deriv i (hi.trans hjk)
        have hdgInf_comp_per : Function.Periodic (deriv gInf ∘ φInf) (2 * Real.pi) := fun θ ↦ by
          simp only [Function.comp_apply, hφInf_eq θ, hgInf_per.deriv (φInf θ)]
        have hsm := tendstoUniformly_iteratedDeriv_smul_upto j
          (fun i _ ↦ tendstoInCInfty_iff.mp hφ_t.deriv i) hcomp_t
          (hφ_cd.mono fun _ h ↦ (contDiff_infty_iff_deriv.mp h).2)
          (contDiff_infty_iff_deriv.mp hφInf_cd).2
          (by filter_upwards [hg_cd, hφ_cd] with t hgt hφt
              exact (contDiff_infty_iff_deriv.mp hgt).2.comp hφt)
          ((contDiff_infty_iff_deriv.mp hgInf_cd).2.comp hφInf_cd)
          (fun i _ ↦ by simpa only [Real.norm_eq_abs] using hφInf'_bd i)
          (fun i _ ↦ (periodic_contDiff_bounds
            ((contDiff_infty_iff_deriv.mp hgInf_cd).2.comp hφInf_cd) hdgInf_comp_per).2 i)
        have heq_Inf : iteratedDeriv (j + 1) (gInf ∘ φInf) =
            iteratedDeriv j (fun u ↦ deriv φInf u • (deriv gInf ∘ φInf) u) := by
          rw [iteratedDeriv_succ']
          congr 1; funext u
          exact ((((contDiff_infty_iff_deriv.mp hgInf_cd).1 (φInf u)).hasDerivAt).scomp u
            ((contDiff_infty_iff_deriv.mp hφInf_cd).1 u).hasDerivAt).deriv
        rw [Metric.tendstoUniformly_iff] at hsm ⊢
        rw [heq_Inf]
        intro ε hε
        filter_upwards [hsm ε hε, hg_cd, hφ_cd] with t ht hgt hφt θ
        have heq_t : iteratedDeriv (j + 1) (fun u ↦ g t (φ t u)) θ =
            iteratedDeriv j (fun u ↦ deriv (φ t) u • deriv (g t) (φ t u)) θ := by
          rw [iteratedDeriv_succ']
          have hd : deriv (fun u ↦ g t (φ t u)) = fun u ↦ deriv (φ t) u • deriv (g t) (φ t u) :=
            funext fun u ↦ ((((contDiff_infty_iff_deriv.mp hgt).1 (φ t u)).hasDerivAt).scomp u
              ((contDiff_infty_iff_deriv.mp hφt).1 u).hasDerivAt).deriv
          rw [hd]
        rw [heq_t]; exact ht θ
  exact ⟨tendstoInCInfty_iff.mpr fun k ↦
    hmain k γu γInf hγu_cd hγInf_cd hγInf_per hγ_t k le_rfl, fun hsurj ↦ hsurj.range_comp γInf⟩

private lemma contDiff_tangentialVectorField {γu : ℝ → ℝ → ℝ²} {fu : ℝ → ℝ → ℝ}
    (hγu_cd : ContDiff ℝ ∞ (Function.uncurry γu)) (hfu_cd : ContDiff ℝ ∞ (Function.uncurry fu)) :
    ContDiff ℝ ∞ (Function.uncurry (tangentialVectorField γu fu)) := by
  have hβ : ContDiff ℝ ∞
      (Function.uncurry fun t u ↦ legendreCurvatureBeta (γu t) unitOuterNormal u) := by
    simp_rw [legendreCurvatureBeta_def, legendreMovingNormal_unitOuterNormal]
    exact (contDiff_uncurry_deriv hγu_cd).inner ℝ
      ((contDiff_unitTangent (n := ∞)).comp contDiff_snd)
  rw [show Function.uncurry (tangentialVectorField γu fu) = fun p : ℝ × ℝ ↦
      -(legendreCurvatureBeta (γu p.1) unitOuterNormal p.2 * deriv (fu p.1) p.2) /
        (1 + legendreCurvatureBeta (γu p.1) unitOuterNormal p.2 ^ 2) from funext fun ⟨t, u⟩ ↦ by
    simp only [Function.uncurry_apply_pair, tangentialVectorField_apply]]
  exact ((hβ.mul (contDiff_uncurry_deriv hfu_cd)).neg).div
    ((contDiff_const (c := (1 : ℝ))).add (hβ.pow 2)) (fun _ ↦ by positivity)

/-- Global existence and `C^∞` convergence of the gauge-invariant length-preserving model flow
`\eqref{model}` (`\eqref{jh1}` lifted via `tangentialReparam`). -/
theorem exists_isLengthPreservingModelFlow {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀) :
    ∃ (γ ν : ℝ → ℝ → ℝ²) (φInf : ℝ → ℝ),
      IsLengthPreservingModelFlow γ₀ γ ν ∧
        ContDiff ℝ ∞ φInf ∧ Function.Surjective φInf ∧
        (∀ θ, 0 < deriv φInf θ) ∧ (∀ θ, φInf (θ + 2 * Real.pi) = φInf θ + 2 * Real.pi) ∧
        TendstoInCInfty γ (fun θ ↦ steinerPoint γ₀ +
          lengthNonlocalTerm γ₀ unitOuterNormal • unitOuterNormal (φInf θ)) := by
  let a₀ : ℝ → ℝ := fun _ ↦ supportMean (legendreSupportFun γ₀)
  let γu := heatCurve γ₀ a₀
  let fu : ℝ → ℝ → ℝ := fun t θ ↦
    legendreCurvatureBeta (γu t) unitOuterNormal θ - lengthNonlocalTerm (γu t) unitOuterNormal
  have hnl := isNonlocalUnitFlow_heatCurve (lam := a₀) hγ₀ contDiffOn_const rfl contDiffOn_const
    (fun t _ ↦ by simpa [a₀] using hasDerivWithinAt_const t (Set.Ici 0) (a₀ t))
  have hlen : ∀ t, lengthNonlocalTerm (γu t) unitOuterNormal = a₀ t :=
    fun t ↦ lengthNonlocalTerm_heatCurve hγ₀ a₀ t
  have hLP : IsLengthPreservingUnitFlow γ₀ γu (fun _ ↦ unitOuterNormal) := by
    rw [isLengthPreservingUnitFlow_iff]; simpa only [hlen] using (isNonlocalUnitFlow_iff.mp hnl).2
  have hγu_cd := contDiff_heatCurve hγ₀
    (contDiff_const (c := supportMean (legendreSupportFun γ₀)))
  have hfu_cd : ContDiff ℝ ∞ (Function.uncurry fu) := by
    have hu := contDiff_fourierHeatTail (contDiff_legendreSupportFun hγ₀)
      (periodic_legendreSupportFun hγ₀)
    rw [show Function.uncurry fu = fun p : ℝ × ℝ ↦
        fourierHeatTail (legendreSupportFun γ₀) p.1 p.2 +
          deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) p.1)) p.2 from
      funext fun ⟨t, θ⟩ ↦ by
        dsimp only [Function.uncurry_apply_pair, fu, γu]
        rw [hlen, legendreCurvatureBeta_heatCurve hγ₀ a₀ t θ]; ring]
    exact hu.add (contDiff_uncurry_deriv (contDiff_uncurry_deriv hu))
  obtain ⟨⟨K, hLip⟩, hconv⟩ := tangential_lift_of_heatCurve hγ₀
    (contDiff_const (c := supportMean (legendreSupportFun γ₀)))
    ⟨|a₀ 0|, abs_nonneg _, fun _ ↦ le_rfl⟩
    ⟨0, le_rfl, fun t ↦ by rw [deriv_const']; simp⟩
    (fun t u ↦ deriv_sub_const _)
  obtain ⟨φInf, hφInf_cd, hφInf_eq, hφInf_pos, hφInf_surj, hφ_t⟩ := hconv K hLip
  let φ := tangentialReparam (tangentialVectorField γu fu) hLip
  have hM := isLengthPreservingModelFlow_of_isLengthPreservingUnitFlow hLP hγu_cd hfu_cd
    (periodic_heatCurve γ₀ a₀) hLip
  have ha₀_eq : supportMean (legendreSupportFun γ₀) = lengthNonlocalTerm γ₀ unitOuterNormal := by
    rw [lengthNonlocalTerm_def, algebraicLength_eq_two_pi_mul_supportMean hγ₀,
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  have hγu_t := tendstoInCInfty_heatCurve hγ₀ (a₀ := a₀)
    (r := lengthNonlocalTerm γ₀ unitOuterNormal) (by rw [← ha₀_eq]; exact tendsto_const_nhds)
  have hV_cd := contDiff_tangentialVectorField hγu_cd hfu_cd
  have hφ_cd := contDiff_tangentialReparam hV_cd hLip
  have hcomp := (tendstoInCInfty_comp_of_periodic
    (Eventually.of_forall fun t ↦ hγu_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id))
    ((contDiff_const (c := steinerPoint γ₀)).add ((contDiff_unitOuterNormal (n := ∞)).const_smul _))
    (fun θ ↦ by simp only [unitOuterNormal_add_two_pi]) hγu_t
    (Eventually.of_forall fun t ↦ hφ_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id))
    hφInf_cd hφInf_eq hφ_t).1
  exact ⟨fun t θ ↦ γu t (φ t θ), fun t θ ↦ unitOuterNormal (φ t θ), φInf, hM, hφInf_cd, hφInf_surj,
    hφInf_pos, hφInf_eq, hcomp⟩

/-- Global existence and `C^∞` convergence of the gauge-invariant area-preserving model flow
`\eqref{model}` (`\eqref{jh2}` lifted via `tangentialReparam`) when `A(γ₀) > 0`. -/
theorem exists_isAreaPreservingModelFlow {γ₀ : ℝ → ℝ²}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀) (hA₀ : 0 < algebraicArea γ₀) :
    ∃ (γ ν : ℝ → ℝ → ℝ²) (φInf : ℝ → ℝ),
      IsAreaPreservingModelFlow γ₀ γ ν ∧
        ContDiff ℝ ∞ φInf ∧ Function.Surjective φInf ∧
        (∀ θ, 0 < deriv φInf θ) ∧ (∀ θ, φInf (θ + 2 * Real.pi) = φInf θ + 2 * Real.pi) ∧
        TendstoInCInfty γ (fun θ ↦ steinerPoint γ₀ +
          ((if 0 ≤ algebraicLength γ₀ unitOuterNormal then 1 else -1) *
            Real.sqrt (algebraicArea γ₀ / Real.pi)) • unitOuterNormal (φInf θ)) := by
  let a₀ := areaMeanTraj γ₀
  let γu := heatCurve γ₀ a₀
  let fu : ℝ → ℝ → ℝ := fun t θ ↦
    legendreCurvatureBeta (γu t) unitOuterNormal θ - areaNonlocalTerm (γu t) unitOuterNormal
  obtain ⟨ha₀_cd, ha₀0, hpos, ha₀_deriv, ha₀_tend⟩ := areaMeanTraj_props hγ₀ hA₀
  obtain ⟨ha₀_bd, ha₀'_bd⟩ := areaMeanTraj_bdd hγ₀ hA₀
  have hu := contDiff_fourierHeatTail (contDiff_legendreSupportFun hγ₀)
    (periodic_legendreSupportFun hγ₀)
  have hlam_cd : ContDiff ℝ ∞ (fun t ↦ areaNonlocalTerm (γu t) unitOuterNormal) := by
    have hq_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        (fourierHeatTail (legendreSupportFun γ₀) p.1 p.2 +
          deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) p.1)) p.2) ^ 2) :=
      (hu.add (contDiff_uncurry_deriv (contDiff_uncurry_deriv hu))).pow 2
    have hlam_eq : (fun t ↦ areaNonlocalTerm (γu t) unitOuterNormal) = fun t ↦
        (2 * Real.pi * a₀ t)⁻¹ * (2 * Real.pi * a₀ t ^ 2 + ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (fourierHeatTail (legendreSupportFun γ₀) t θ +
            deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) t)) θ) ^ 2) := funext fun t ↦ by
      dsimp only [γu]; rw [areaNonlocalTerm_def, algebraicLength_heatCurve hγ₀ a₀ t,
        integral_sq_legendreCurvatureBeta_heatCurve hγ₀ a₀ t]
    rw [hlam_eq]
    have ha_ne : ∀ t, 2 * Real.pi * a₀ t ≠ 0 := fun t ↦ by
      dsimp only [a₀]; rw [areaMeanTraj_apply]
      exact mul_ne_zero Real.two_pi_pos.ne'
        (mul_ne_zero (by split_ifs <;> norm_num) (Real.sqrt_pos.mpr (hpos t)).ne')
    exact (((contDiff_const (c := 2 * Real.pi)).mul ha₀_cd).inv ha_ne).mul
      (((contDiff_const (c := 2 * Real.pi)).mul (ha₀_cd.pow 2)).add
        (hq_cd.parametric_intervalIntegral (a := 0) (b := 2 * Real.pi)))
  have hnl := isNonlocalUnitFlow_heatCurve hγ₀ ha₀_cd.contDiffOn ha₀0 hlam_cd.contDiffOn ha₀_deriv
  have hAP : IsAreaPreservingUnitFlow γ₀ γu (fun _ ↦ unitOuterNormal) :=
    isAreaPreservingUnitFlow_iff.mpr (isNonlocalUnitFlow_iff.mp hnl).2
  have hγu_cd := contDiff_heatCurve hγ₀ ha₀_cd
  have hfu_cd : ContDiff ℝ ∞ (Function.uncurry fu) := by
    rw [show Function.uncurry fu = fun p : ℝ × ℝ ↦
        (a₀ p.1 + fourierHeatTail (legendreSupportFun γ₀) p.1 p.2 +
          deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) p.1)) p.2) -
          areaNonlocalTerm (γu p.1) unitOuterNormal from funext fun ⟨t, θ⟩ ↦ by
      dsimp only [Function.uncurry_apply_pair, fu, γu]
      rw [legendreCurvatureBeta_heatCurve hγ₀ a₀ t θ]]
    exact (((ha₀_cd.comp contDiff_fst).add hu).add
      (contDiff_uncurry_deriv (contDiff_uncurry_deriv hu))).sub (hlam_cd.comp contDiff_fst)
  obtain ⟨⟨K, hLip⟩, hconv⟩ := tangential_lift_of_heatCurve hγ₀ ha₀_cd ha₀_bd ha₀'_bd
    (fun t u ↦ deriv_sub_const _)
  obtain ⟨φInf, hφInf_cd, hφInf_eq, hφInf_pos, hφInf_surj, hφ_t⟩ := hconv K hLip
  let φ := tangentialReparam (tangentialVectorField γu fu) hLip
  have hM := isAreaPreservingModelFlow_of_isAreaPreservingUnitFlow hAP hγu_cd hfu_cd
    (periodic_heatCurve γ₀ a₀) hLip
  have hV_cd := contDiff_tangentialVectorField hγu_cd hfu_cd
  have hφ_cd := contDiff_tangentialReparam hV_cd hLip
  have hcomp := (tendstoInCInfty_comp_of_periodic
    (Eventually.of_forall fun t ↦ hγu_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id))
    ((contDiff_const (c := steinerPoint γ₀)).add ((contDiff_unitOuterNormal (n := ∞)).const_smul _))
    (fun θ ↦ by simp only [unitOuterNormal_add_two_pi]) (tendstoInCInfty_heatCurve hγ₀ ha₀_tend)
    (Eventually.of_forall fun t ↦ hφ_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id))
    hφInf_cd hφInf_eq hφ_t).1
  exact ⟨fun t θ ↦ γu t (φ t θ), fun t θ ↦ unitOuterNormal (φ t θ), φInf, hM, hφInf_cd, hφInf_surj,
    hφInf_pos, hφInf_eq, hcomp⟩

private lemma area_const_of_isAreaPreservingModelFlow {γ₀ : ℝ → ℝ²} {γ ν : ℝ → ℝ → ℝ²}
    (hflow : IsAreaPreservingModelFlow γ₀ γ ν) (hA₀ : 0 < algebraicArea γ₀) :
    ∀ t ≥ 0, algebraicArea (γ t) = algebraicArea γ₀ := by
  by_cases hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal
  · exact (hflow.area_const_and_length_antitone hA₀ hL₀).2.1
  · push Not at hL₀
    obtain ⟨hℓ, hgen⟩ := isAreaPreservingModelFlow_iff.mp hflow
    obtain ⟨hγ, hν, hf, hγ0, hν0, hper, hev⟩ := isGeneralLegendreFlow_iff.mp hgen
    let f : ℝ → ℝ → ℝ := fun t θ ↦
      legendreCurvatureBeta (γ t) (ν t) θ / legendreCurvatureL (ν t) θ -
        invariantAreaNonlocalTerm (γ t) (ν t)
    let fn : ℝ → ℝ → ℝ := fun t θ ↦
      legendreCurvatureBeta ((-γ) t) (ν t) θ / legendreCurvatureL (ν t) θ -
        invariantAreaNonlocalTerm ((-γ) t) (ν t)
    have hfn_eq : fn = -f := by
      funext t θ
      dsimp only [fn, f, Pi.neg_apply]
      rw [legendreCurvatureBeta_neg, invariantAreaNonlocalTerm_neg]
      ring
    have hneg : IsAreaPreservingModelFlow (-γ₀) (-γ) ν := by
      rw [isAreaPreservingModelFlow_iff, isGeneralLegendreFlow_iff]
      have hfn_cd : ContDiffOn ℝ ∞ (Function.uncurry fn) (Set.Ici 0 ×ˢ Set.univ) := by
        rw [show Function.uncurry fn = -Function.uncurry f from funext fun ⟨t, θ⟩ ↦
          congrFun (congrFun hfn_eq t) θ]
        exact hf.neg
      refine ⟨hℓ, hγ.neg, hν, hfn_cd, congrArg Neg.neg hγ0, hν0, fun t ht ↦ ?_,
        fun t ht θ ↦ ?_⟩
      · refine ⟨fun θ ↦ by simp only [Pi.neg_apply]; rw [(hper t ht).1 θ], (hper t ht).2.1,
          fun θ ↦ ?_, ((hper t ht).2.2.2.neg_curve uniqueDiffOn_univ).1⟩
        change fn t (θ + 2 * Real.pi) = fn t θ
        rw [hfn_eq]; exact congrArg Neg.neg ((hper t ht).2.2.1 θ)
      · have hd1 : HasDerivWithinAt (fun s ↦ (-γ) s θ)
            (-(((legendreCurvatureL (ν t) θ * deriv (f t) θ) /
                (legendreCurvatureL (ν t) θ ^ 2 + legendreCurvatureBeta (γ t) (ν t) θ ^ 2)) •
                legendreMovingNormal (ν t) θ + f t θ • ν t θ))
            (Set.Ici 0) t := (hev t ht θ).1.neg
        have hfn_t : fn t = -(f t) := by rw [hfn_eq]; rfl
        have hdf_neg : deriv (fn t) θ = -deriv (f t) θ := by rw [hfn_t, deriv.neg]
        have hb_val :
            legendreCurvatureBeta ((-γ) t) (ν t) θ = -legendreCurvatureBeta (γ t) (ν t) θ := by
          rw [Pi.neg_apply, legendreCurvatureBeta_neg]
        refine ⟨hd1.congr_deriv ?_, (hev t ht θ).2.congr_deriv ?_⟩
        · have hf_val : legendreCurvatureBeta ((-γ) t) (ν t) θ / legendreCurvatureL (ν t) θ -
              invariantAreaNonlocalTerm ((-γ) t) (ν t) = -f t θ := by
            rw [Pi.neg_apply, legendreCurvatureBeta_neg, invariantAreaNonlocalTerm_neg]
            dsimp only [f]; ring
          have hc_val : (legendreCurvatureL (ν t) θ * deriv (fn t) θ) /
              (legendreCurvatureL (ν t) θ ^ 2 + legendreCurvatureBeta ((-γ) t) (ν t) θ ^ 2) =
              -((legendreCurvatureL (ν t) θ * deriv (f t) θ) /
                (legendreCurvatureL (ν t) θ ^ 2 + legendreCurvatureBeta (γ t) (ν t) θ ^ 2)) := by
            rw [hb_val, hdf_neg]; ring
          change _ = _
          rw [hc_val, hf_val, neg_smul, neg_smul, neg_add]
        · change -((legendreCurvatureBeta (γ t) (ν t) θ * deriv (f t) θ) /
                (legendreCurvatureL (ν t) θ ^ 2 + legendreCurvatureBeta (γ t) (ν t) θ ^ 2)) •
                legendreMovingNormal (ν t) θ =
              -((legendreCurvatureBeta ((-γ) t) (ν t) θ * deriv (fn t) θ) /
                (legendreCurvatureL (ν t) θ ^ 2 + legendreCurvatureBeta ((-γ) t) (ν t) θ ^ 2)) •
                legendreMovingNormal (ν t) θ
          rw [hb_val, hdf_neg]; congr 1; ring
    have hA_neg := (hneg.area_const_and_length_antitone
      (by simpa only [algebraicArea_neg] using hA₀) (by rw [algebraicLength_neg]; linarith)).2.1
    exact fun t ht ↦ by simpa only [Pi.neg_apply, algebraicArea_neg] using hA_neg t ht

/-- **Theorem 1.1** (`\label{thm1.1}`, gauge-invariant `\eqref{model}`): for any closed unit-`ℓ`
Legendre curve `γ₀` with `algebraicArea γ₀ > 0`, the area-preserving model flow exists on
`[0, +∞)`, remains `ℓ`-convex, preserves algebraic area, and converges in `C^∞` to a circle of
radius `√(A₀ / π)`. -/
theorem thm1_1 {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀)
    (hA₀ : 0 < algebraicArea γ₀) :
    ∃ (γ ν : ℝ → ℝ → ℝ²) (γInf : ℝ → ℝ²),
      IsAreaPreservingModelFlow γ₀ γ ν ∧
        (∀ t ≥ 0, IsEllConvexLegendreCurve (γ t) (ν t)) ∧
        (∀ t ≥ 0, algebraicArea (γ t) = algebraicArea γ₀) ∧
        Set.range γInf =
          Metric.sphere (steinerPoint γ₀) (Real.sqrt (algebraicArea γ₀ / Real.pi)) ∧
        TendstoInCInfty γ γInf := by
  obtain ⟨γ, ν, φInf, hM, _, hφInf_surj, _, _, hconv⟩ := exists_isAreaPreservingModelFlow hγ₀ hA₀
  let s : ℝ := (if 0 ≤ algebraicLength γ₀ unitOuterNormal then 1 else -1) *
    Real.sqrt (algebraicArea γ₀ / Real.pi)
  let γInf : ℝ → ℝ² := fun θ ↦ steinerPoint γ₀ + s • unitOuterNormal (φInf θ)
  have hrange : Set.range γInf =
      Metric.sphere (steinerPoint γ₀) (Real.sqrt (algebraicArea γ₀ / Real.pi)) := by
    have hcomp : γInf = (fun u ↦ steinerPoint γ₀ + s • unitOuterNormal u) ∘ φInf := rfl
    rw [hcomp, hφInf_surj.range_comp _, range_add_smul_unitOuterNormal]
    have hs_abs : |s| = Real.sqrt (algebraicArea γ₀ / Real.pi) := by
      dsimp only [s]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; split_ifs <;> simp
    rw [hs_abs]
  exact ⟨γ, ν, γInf, hM, fun t ht ↦ isEllConvexLegendreCurve_iff.mpr
      ⟨(isAreaPreservingModelFlow_iff.mp hM).2.isLegendreCurveOn_univ ht,
        (isAreaPreservingModelFlow_iff.mp hM).1 t ht⟩,
    area_const_of_isAreaPreservingModelFlow hM hA₀, hrange, hconv⟩

/-- **Theorem 1.1** (`\label{thm1.1}`, gauge-fixed unit-`ℓ` `\eqref{jh2}`): when `A₀ > 0` and
`L₀ ≥ 0`, the area-preserving unit-`ℓ` flow exists on `[0, +∞)`, preserves closed unit-`ℓ`
Legendre structure and algebraic area, and converges in `C^∞` to the circle centered at
`steinerPoint γ₀` of radius `√(A₀ / π)`. -/
theorem thm1_1_unit {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀)
    (hA₀ : 0 < algebraicArea γ₀) (hL₀ : 0 ≤ algebraicLength γ₀ unitOuterNormal) :
    ∃ γ ν : ℝ → ℝ → ℝ²,
      IsAreaPreservingUnitFlow γ₀ γ ν ∧
        (∀ t ≥ 0, IsClosedUnitLegendreCurve (γ t)) ∧
        (∀ t ≥ 0, algebraicArea (γ t) = algebraicArea γ₀) ∧
        TendstoInCInfty γ (fun θ ↦ steinerPoint γ₀ +
          Real.sqrt (algebraicArea γ₀ / Real.pi) • unitOuterNormal θ) := by
  obtain ⟨γu, νu, hAP, _, _, _, _⟩ := exists_isAreaPreservingUnitFlow hγ₀ hA₀
  exact ⟨γu, νu, hAP, fun t ht ↦
      (isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow
        (isAreaPreservingUnitFlow_iff.mp hAP) ht).2,
    (jx_2 hAP hA₀ hL₀).1, (pro4_2 hAP hA₀ hL₀).2.2.2.2⟩

/-- **Theorem 1.2** (`\label{thm1.2}`, gauge-invariant `\eqref{model}`): for any closed unit-`ℓ`
Legendre curve `γ₀`, the length-preserving model flow exists on `[0, +∞)`, remains `ℓ`-convex,
preserves algebraic length, and converges in `C^∞` to a circle of radius `|L₀ / (2π)|` (reducing
to a point when `L₀ = 0`). -/
theorem thm1_2 {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀) :
    ∃ (γ ν : ℝ → ℝ → ℝ²) (γInf : ℝ → ℝ²),
      IsLengthPreservingModelFlow γ₀ γ ν ∧
        (∀ t ≥ 0, IsEllConvexLegendreCurve (γ t) (ν t)) ∧
        (∀ t ≥ 0, algebraicLength (γ t) (ν t) = algebraicLength γ₀ unitOuterNormal) ∧
        Set.range γInf =
          Metric.sphere (steinerPoint γ₀) |algebraicLength γ₀ unitOuterNormal / (2 * Real.pi)| ∧
        (algebraicLength γ₀ unitOuterNormal = 0 → IsLegendrePoint γInf) ∧
        TendstoInCInfty γ γInf := by
  obtain ⟨γ, ν, φInf, hM, _, hφInf_surj, _, _, hconv⟩ := exists_isLengthPreservingModelFlow hγ₀
  let γInf : ℝ → ℝ² := fun θ ↦
    steinerPoint γ₀ + lengthNonlocalTerm γ₀ unitOuterNormal • unitOuterNormal (φInf θ)
  have hrange : Set.range γInf =
      Metric.sphere (steinerPoint γ₀) |algebraicLength γ₀ unitOuterNormal / (2 * Real.pi)| := by
    rw [show γInf = (fun u ↦ steinerPoint γ₀ +
          lengthNonlocalTerm γ₀ unitOuterNormal • unitOuterNormal u) ∘ φInf from rfl,
      hφInf_surj.range_comp _, range_add_smul_unitOuterNormal, lengthNonlocalTerm_def]
  have hpt : algebraicLength γ₀ unitOuterNormal = 0 → IsLegendrePoint γInf := fun hL0 ↦
    isLegendrePoint_iff.mpr ⟨steinerPoint γ₀, fun θ ↦ by simp [γInf, lengthNonlocalTerm_def, hL0]⟩
  exact ⟨γ, ν, γInf, hM, fun t ht ↦ isEllConvexLegendreCurve_iff.mpr
      ⟨(isLengthPreservingModelFlow_iff.mp hM).2.isLegendreCurveOn_univ ht,
        (isLengthPreservingModelFlow_iff.mp hM).1 t ht⟩,
    hM.length_const_and_area_monotone.1, hrange, hpt, hconv⟩

/-- **Theorem 1.2** (`\label{thm1.2}`, gauge-fixed unit-`ℓ` `\eqref{jh1}`): for any closed
unit-`ℓ` Legendre curve `γ₀`, the length-preserving unit-`ℓ` flow exists on `[0, +∞)`, preserves
closed unit-`ℓ` Legendre structure and algebraic length, and converges in `C^∞` to the circle
centered at `steinerPoint γ₀` of radius `L₀ / (2π)` (or the point `steinerPoint γ₀` when
`L₀ = 0`). -/
theorem thm1_2_unit {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀) :
    ∃ γ ν : ℝ → ℝ → ℝ²,
      IsLengthPreservingUnitFlow γ₀ γ ν ∧
        (∀ t ≥ 0, IsClosedUnitLegendreCurve (γ t)) ∧
        (∀ t ≥ 0, algebraicLength (γ t) (ν t) = algebraicLength γ₀ unitOuterNormal) ∧
        TendstoInCInfty γ
          (fun θ ↦ steinerPoint γ₀ +
            (algebraicLength γ₀ unitOuterNormal / (2 * Real.pi)) • unitOuterNormal θ) ∧
        (algebraicLength γ₀ unitOuterNormal = 0 →
          TendstoInCInfty γ (fun _ ↦ steinerPoint γ₀)) := by
  obtain ⟨γu, hLP, _, _, htend⟩ := exists_isLengthPreservingUnitFlow hγ₀
  refine ⟨γu, (fun _ ↦ unitOuterNormal), hLP, fun t ht ↦
      (isClosedUnitLegendreCurve_of_isGaugeFixedLegendreFlow
        (isLengthPreservingUnitFlow_iff.mp hLP) ht).2,
    fun t ht ↦ algebraicLength_eq_of_isLengthPreservingUnitFlow hLP ht, ?_,
    (pro3_2 hLP).2.2.2.2⟩
  simpa only [lengthNonlocalTerm_def] using htend

end Papers.arxiv_2404_11872

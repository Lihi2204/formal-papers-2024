module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v2,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_12343.GreenKernel

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fredholm Integral Operators for Green's Function Kernels

This module defines and studies the compact Fredholm integral operators associated with a $C^0$
Green's function type kernel `(κ₁, κ₂)` on `[0, 1]`, corresponding to Section 1 of the paper:

1. **Bounded Fredholm operators**: `Papers.arxiv_2406_12343.greenFredholmFromLpCLM` from
$L^\infty([0, 1])$
   to $C([0, 1], \mathbb{R})$, `Papers.arxiv_2406_12343.greenFredholmCLM` on $C([0, 1],
   \mathbb{R})$, and
   `Papers.arxiv_2406_12343.greenFredholmLpEndCLM` on $L^\infty([0, 1])$, together with
   split-integral
   formulas over $[0, s]$ and $[s, 1]$ and basic $L^\infty$ integral bounds.
2. **Compactness and Fredholm alternative**: Arzelà–Ascoli compactness of all three operators and
   invertibility of $I - K$ (`Papers.arxiv_2406_12343.existsUnique_greenFredholm_eq`) whenever $1$
   is not
   an eigenvalue of $K$.

## Main declarations

* `Papers.arxiv_2406_12343.greenFredholmFromLpCLM`, `Papers.arxiv_2406_12343.greenFredholmCLM`,
  `Papers.arxiv_2406_12343.greenFredholmLpEndCLM`.
* `Papers.arxiv_2406_12343.greenFredholmFromLpCLM_apply_eq_split`,
  `Papers.arxiv_2406_12343.greenFredholmCLM_apply_eq_split`.
* `Papers.arxiv_2406_12343.isCompactOperator_greenFredholmFromLpCLM`,
  `Papers.arxiv_2406_12343.isCompactOperator_greenFredholmCLM`,
  `Papers.arxiv_2406_12343.isCompactOperator_greenFredholmLpEndCLM`.
* `Papers.arxiv_2406_12343.isUnit_one_sub_greenFredholmCLM`,
  `Papers.arxiv_2406_12343.existsUnique_greenFredholm_eq`.

## Source correspondence

* Section 1: Fredholm integral operator $K$ on $C[0, 1]$,
  compactness, and unique solvability of $x - K x = f$ when $1$ is not an eigenvalue of $K$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2406_12343


/-! ### 1. Integrability and $L^\infty$ integral bounds -/

/-- Any element of `L^∞([0, 1])` is integrable on `[0, 1]` with respect to Lebesgue measure. -/
theorem integrableOn_icc_of_memLp
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    IntegrableOn (y : ℝ → ℝ) (Set.Icc (0 : ℝ) 1) volume := by
  refine ⟨(Lp.aestronglyMeasurable y).mono_measure le_rfl, ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  refine HasFiniteIntegral.of_bounded (C := ‖y‖) ?_
  filter_upwards [Lp.ae_norm_le_norm_top y] with t ht
  exact ht

/-- For `s ∈ [0, 1]`, the product `t ↦ greenGlue κ₁ κ₂ (s, t) * y t` is integrable on `[0, 1]`. -/
theorem integrableOn_greenGlue_mul_lp {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel 0 κ₁ κ₂)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IntegrableOn (fun t ↦ greenGlue κ₁ κ₂ (s, t) * y t) (Set.Icc (0 : ℝ) 1) volume := by
  have hcont : ContinuousOn (fun t ↦ greenGlue κ₁ κ₂ (s, t)) (Set.Icc (0 : ℝ) 1) :=
    hκ.continuousOn_greenGlue.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hs, ht⟩
  exact (integrableOn_icc_of_memLp y).continuousOn_mul hcont isCompact_Icc

/-- Set-integral bound on `[a, b] ⊆ [0, 1]` for `f * y` when `|f| ≤ C` on `[a, b]` and
`y ∈ L^∞([0, 1])`. -/
theorem norm_setIntegral_Icc_le_of_ae_lp_le {a b C : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {f : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc a b, |f t| ≤ C) (hC : 0 ≤ C) :
    ‖∫ t in Set.Icc a b, f t * y t‖ ≤ (C * ‖y‖) * (b - a) := by
  have hvol : (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Icc a b) = b - a := by
    rw [Measure.real_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb), Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hset : volume.restrict (Set.Icc a b) =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).restrict (Set.Icc a b) := by
    rw [Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb)]
  rw [hset, ← hvol]
  refine norm_setIntegral_le_of_norm_le_const_ae' (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) ?_ ?_
  · rw [Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb), Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [Lp.ae_norm_le_norm_top y] with t hyt ht
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hf t ht) hyt (norm_nonneg _) hC

/-- Split a Lebesgue set integral on `[a, c]` at an intermediate point `b ∈ [a, c]`. -/
theorem split_setIntegral_Icc_left {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hf : IntegrableOn f (Set.Icc a c) volume) :
    (∫ t in Set.Icc a c, f t) = (∫ t in Set.Icc a b, f t) + ∫ t in Set.Icc b c, f t := by
  have hint1 : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hf.mono_set (Set.Icc_subset_Icc_right hbc))
  have hint2 : IntervalIntegrable f volume b c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hbc).mpr
      (hf.mono_set (Set.Icc_subset_Icc_left hab))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hab.trans hbc),
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hbc, ← integral_Icc_eq_integral_Ioc]

/-! ### 2. Fredholm integral operators and split formulas (`Eq: 1`) -/

/-- Continuity of the Fredholm integral on `[0, 1]` for a `C^0` Green kernel and `y ∈ L^∞`. -/
theorem continuous_greenFredholm_from_lp {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel 0 κ₁ κ₂)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    Continuous (fun s : Set.Icc (0 : ℝ) 1 ↦
      ∫ t in Set.Icc (0 : ℝ) 1, greenGlue κ₁ κ₂ (s.1, t) * y t) := by
  let w : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) := greenContinuousKernel κ₁ κ₂ hκ
  have hunif : UniformContinuous w := CompactSpace.uniformContinuous_of_continuous w.continuous
  rw [Metric.continuous_iff]
  intro s₀ ε hε
  let M : ℝ := ‖y‖ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg y) zero_lt_one
  obtain ⟨δ, hδ, hb⟩ := Metric.uniformContinuous_iff.mp hunif (ε / M) (div_pos hε hM)
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (integrableOn_greenGlue_mul_lp hκ y s.2).integrable
    (integrableOn_greenGlue_mul_lp hκ y s₀.2).integrable]
  have hsub : (fun t ↦ greenGlue κ₁ κ₂ (s.1, t) * y t - greenGlue κ₁ κ₂ (s₀.1, t) * y t) =
      fun t ↦ (greenGlue κ₁ κ₂ (s.1, t) - greenGlue κ₁ κ₂ (s₀.1, t)) * y t :=
    funext fun t ↦ (sub_mul _ _ _).symm
  rw [hsub, ← Real.norm_eq_abs]
  have hle := norm_setIntegral_Icc_le_of_ae_lp_le zero_le_one le_rfl le_rfl y
    (f := fun t ↦ greenGlue κ₁ κ₂ (s.1, t) - greenGlue κ₁ κ₂ (s₀.1, t)) (fun t ht ↦ by
      have hdist : dist (s, (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1))
          (s₀, (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1)) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hs
      simpa [w, greenContinuousKernel_apply, Real.dist_eq] using (hb hdist).le)
    (div_pos hε hM).le
  rw [sub_zero, mul_one] at hle
  calc ‖∫ t in Set.Icc (0 : ℝ) 1,
        (greenGlue κ₁ κ₂ (s.1, t) - greenGlue κ₁ κ₂ (s₀.1, t)) * y t‖
      ≤ (ε / M) * ‖y‖ := hle
    _ < (ε / M) * M := mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hM)
    _ = ε := div_mul_cancel₀ ε hM.ne'

/-- Fredholm integral operator `Lp ℝ ⊤ (volume.restrict (Set.Icc 0 1)) →L[ℝ] C(Set.Icc 0 1, ℝ)`
associated with a Green kernel `(κ₁, κ₂)`. -/
def greenFredholmFromLpCLM (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) :
    Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦
        ⟨fun s ↦ ∫ t in Set.Icc (0 : ℝ) 1, greenGlue κ₁ κ₂ (s.1, t) * y t,
          continuous_greenFredholm_from_lp hκ y⟩
      map_add' := fun y₁ y₂ ↦ by
        ext s
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        have hcongr : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
            greenGlue κ₁ κ₂ (s.1, t) * (y₁ + y₂) t =
              greenGlue κ₁ κ₂ (s.1, t) * y₁ t + greenGlue κ₁ κ₂ (s.1, t) * y₂ t := by
          filter_upwards [Lp.coeFn_add y₁ y₂] with t ht
          rw [ht, Pi.add_apply, mul_add]
        rw [integral_congr_ae hcongr,
          integral_add (integrableOn_greenGlue_mul_lp hκ y₁ s.2).integrable
            (integrableOn_greenGlue_mul_lp hκ y₂ s.2).integrable]
      map_smul' := fun c y ↦ by
        ext s
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hcongr : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
            greenGlue κ₁ κ₂ (s.1, t) * (c • y) t = c * (greenGlue κ₁ κ₂ (s.1, t) * y t) := by
          filter_upwards [Lp.coeFn_smul c y] with t ht
          rw [ht, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul] }
    ‖greenContinuousKernel κ₁ κ₂ hκ‖
    (fun y ↦ (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg y))).mpr fun s ↦ by
      change ‖∫ t in Set.Icc (0 : ℝ) 1, greenGlue κ₁ κ₂ (s.1, t) * y t‖ ≤
        ‖greenContinuousKernel κ₁ κ₂ hκ‖ * ‖y‖
      have hle := norm_setIntegral_Icc_le_of_ae_lp_le zero_le_one le_rfl le_rfl y
        (f := fun t ↦ greenGlue κ₁ κ₂ (s.1, t)) (fun t ht ↦ by
          simpa [greenContinuousKernel_apply, Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm (greenContinuousKernel κ₁ κ₂ hκ) (s, ⟨t, ht⟩))
        (norm_nonneg _)
      rwa [sub_zero, mul_one] at hle)

/-- Definitional formula for `Papers.arxiv_2406_12343.greenFredholmFromLpCLM`. -/
theorem greenFredholmFromLpCLM_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (greenFredholmFromLpCLM κ₁ κ₂ hκ y : Set.Icc (0 : ℝ) 1 → ℝ) =
      fun s ↦ ∫ t in Set.Icc (0 : ℝ) 1, greenGlue κ₁ κ₂ (s.1, t) * y t :=
  rfl

@[simp, grind =]
theorem greenFredholmFromLpCLM_apply (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) (s : Set.Icc (0 : ℝ) 1) :
    greenFredholmFromLpCLM κ₁ κ₂ hκ y s =
      ∫ t in Set.Icc (0 : ℝ) 1, greenGlue κ₁ κ₂ (s.1, t) * y t :=
  rfl

/-- Fredholm integral operator `K : C([0, 1], ℝ) →L[ℝ] C([0, 1], ℝ)` (`Eq: 1`) induced by a
Green's function type kernel `(κ₁, κ₂)`. -/
def greenFredholmCLM (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (greenFredholmFromLpCLM κ₁ κ₂ hκ).comp continuousToLpInftyIcc.toContinuousLinearMap

/-- Definitional formula for `Papers.arxiv_2406_12343.greenFredholmCLM`. -/
theorem greenFredholmCLM_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) :
    greenFredholmCLM κ₁ κ₂ hκ =
      (greenFredholmFromLpCLM κ₁ κ₂ hκ).comp continuousToLpInftyIcc.toContinuousLinearMap :=
  rfl

@[simp, grind =]
theorem greenFredholmCLM_apply (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) (s : Set.Icc (0 : ℝ) 1) :
    greenFredholmCLM κ₁ κ₂ hκ x s =
      ∫ t in (0 : ℝ)..1, greenGlue κ₁ κ₂ (s.1, t) * Set.IccExtend zero_le_one x t := by
  change greenFredholmFromLpCLM κ₁ κ₂ hκ (continuousToLpInftyIcc x) s = _
  rw [greenFredholmFromLpCLM_apply, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  have hae : (continuousToLpInftyIcc x : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Set.IccExtend zero_le_one x :=
    coeFn_continuousToLpInftyIcc x
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae
  filter_upwards [hae] with t ht hmem
  rw [ht hmem]

/-- Endomorphism on `Lp ℝ ⊤ (volume.restrict (Set.Icc 0 1))` factoring through
`greenFredholmFromLpCLM` and `continuousToLpInftyIcc`. -/
def greenFredholmLpEndCLM (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) :
    Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  continuousToLpInftyIcc.toContinuousLinearMap.comp (greenFredholmFromLpCLM κ₁ κ₂ hκ)

/-- Definitional formula for `Papers.arxiv_2406_12343.greenFredholmLpEndCLM`. -/
theorem greenFredholmLpEndCLM_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) :
    greenFredholmLpEndCLM κ₁ κ₂ hκ =
      continuousToLpInftyIcc.toContinuousLinearMap.comp (greenFredholmFromLpCLM κ₁ κ₂ hκ) :=
  rfl

@[simp, grind =]
theorem greenFredholmLpEndCLM_apply (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    greenFredholmLpEndCLM κ₁ κ₂ hκ y =
      continuousToLpInftyIcc (greenFredholmFromLpCLM κ₁ κ₂ hκ y) :=
  rfl

/-- Split integral representation of `greenFredholmFromLpCLM` over `[0, s]` and `[s, 1]`. -/
theorem greenFredholmFromLpCLM_apply_eq_split {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel 0 κ₁ κ₂)
    (y : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    greenFredholmFromLpCLM κ₁ κ₂ hκ y ⟨s, hs⟩ =
      (∫ t in Set.Icc (0 : ℝ) s, κ₁ (s, t) * y t) +
        ∫ t in Set.Icc s 1, κ₂ (s, t) * y t := by
  rw [greenFredholmFromLpCLM_apply, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hint : IntervalIntegrable (fun t ↦ greenGlue κ₁ κ₂ (s, t) * y t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (integrableOn_greenGlue_mul_lp hκ y hs)
  have hs_u : s ∈ Set.uIcc (0 : ℝ) 1 := Set.Icc_subset_uIcc hs
  have hint1 : IntervalIntegrable (fun t ↦ greenGlue κ₁ κ₂ (s, t) * y t) volume 0 s :=
    hint.mono_set (Set.uIcc_subset_uIcc_left hs_u)
  have hint2 : IntervalIntegrable (fun t ↦ greenGlue κ₁ κ₂ (s, t) * y t) volume s 1 :=
    hint.mono_set (Set.uIcc_subset_uIcc_right hs_u)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hs.2, ← integral_Icc_eq_integral_Ioc]
  congr 1
  · refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards with t ht
    rw [greenGlue_of_snd_le_fst ht.2]
  · refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards with t ht
    rw [hκ.greenGlue_of_mem_upperTriangle ⟨hs.1, ht.1, ht.2⟩]

/-- Split integral representation of `greenFredholmCLM` (`K x`) over `0..s` and `s..1`. -/
theorem greenFredholmCLM_apply_eq_split {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreenKernel 0 κ₁ κ₂)
    (x : C(Set.Icc (0 : ℝ) 1, ℝ)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    greenFredholmCLM κ₁ κ₂ hκ x ⟨s, hs⟩ =
      (∫ t in (0 : ℝ)..s, κ₁ (s, t) * Set.IccExtend zero_le_one x t) +
        ∫ t in s..1, κ₂ (s, t) * Set.IccExtend zero_le_one x t := by
  change greenFredholmFromLpCLM κ₁ κ₂ hκ (continuousToLpInftyIcc x) ⟨s, hs⟩ = _
  rw [greenFredholmFromLpCLM_apply_eq_split hκ _ hs]
  have hae : (continuousToLpInftyIcc x : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      Set.IccExtend zero_le_one x :=
    coeFn_continuousToLpInftyIcc x
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae
  congr 1
  · rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [hae] with t ht hmem
    rw [ht ⟨hmem.1, hmem.2.trans hs.2⟩]
  · rw [intervalIntegral.integral_of_le hs.2, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [hae] with t ht hmem
    rw [ht ⟨hs.1.trans hmem.1, hmem.2⟩]

/-! ### 3. Compactness and Fredholm-alternative unique solvability (`Eq: 2`) -/

/-- Compactness of `greenFredholmFromLpCLM` from `Lp ℝ ⊤` to `C([0, 1], ℝ)` via Arzelà–Ascoli. -/
theorem isCompactOperator_greenFredholmFromLpCLM (κ₁ κ₂ : ℝ × ℝ → ℝ)
    (hκ : IsGreenKernel 0 κ₁ κ₂) :
    IsCompactOperator (greenFredholmFromLpCLM κ₁ κ₂ hκ) := by
  let T : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
    greenFredholmFromLpCLM κ₁ κ₂ hκ
  change IsCompactOperator (T : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ]
    C(Set.Icc (0 : ℝ) 1, ℝ))
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ))
    zero_lt_one]
  let e : C(Set.Icc (0 : ℝ) 1, ℝ) ≃ₜ BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
    (ContinuousMap.linearIsometryBoundedOfCompact (Set.Icc (0 : ℝ) 1) ℝ ℝ).toHomeomorph
  rw [← e.isCompact_image, e.image_closure]
  let w := greenContinuousKernel κ₁ κ₂ hκ
  let M : ℝ := ‖w‖
  refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc _ ?_ ?_
  · rintro _ s ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hnorm : ‖T y s‖ ≤ M * ‖y‖ := by
      dsimp [T]
      rw [← Real.norm_eq_abs]
      have hle := norm_setIntegral_Icc_le_of_ae_lp_le zero_le_one le_rfl le_rfl y
        (f := fun t ↦ greenGlue κ₁ κ₂ (s.1, t)) (fun t ht ↦ by
          simpa [greenContinuousKernel_apply, Real.norm_eq_abs] using
            ContinuousMap.norm_coe_le_norm (greenContinuousKernel κ₁ κ₂ hκ) (s, ⟨t, ht⟩))
        (norm_nonneg _)
      rwa [sub_zero, mul_one] at hle
    exact abs_le.mp <| (Real.norm_eq_abs _ ▸ hnorm).trans
      ((mul_le_mul_of_nonneg_left hy_norm (norm_nonneg w)).trans_eq (mul_one M))
  · intro s₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hunif : UniformContinuous w := CompactSpace.uniformContinuous_of_continuous w.continuous
    obtain ⟨δ, hδ, hb⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
    refine ⟨δ, hδ, fun s hs ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩ ↦ ?_⟩
    have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hdist : dist (e (T y) s₀) (e (T y) s) = |T y s - T y s₀| := by
      rw [dist_comm]; simp [e, Real.dist_eq]
    change dist (e (T y) s₀) (e (T y) s) < ε
    rw [hdist, greenFredholmFromLpCLM_apply, greenFredholmFromLpCLM_apply,
      ← integral_sub (integrableOn_greenGlue_mul_lp hκ y s.2).integrable
        (integrableOn_greenGlue_mul_lp hκ y s₀.2).integrable]
    have hsub : (fun t ↦ greenGlue κ₁ κ₂ (s.1, t) * y t - greenGlue κ₁ κ₂ (s₀.1, t) * y t) =
        fun t ↦ (greenGlue κ₁ κ₂ (s.1, t) - greenGlue κ₁ κ₂ (s₀.1, t)) * y t :=
      funext fun t ↦ (sub_mul _ _ _).symm
    rw [hsub, ← Real.norm_eq_abs]
    obtain ⟨ε', hε'lt, hε'pos, hε'bd⟩ : ∃ ε' < ε, 0 < ε' ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |greenGlue κ₁ κ₂ (s.1, t) - greenGlue κ₁ κ₂ (s₀.1, t)| ≤ ε' := by
      let g : C(Set.Icc (0 : ℝ) 1, ℝ) :=
        ⟨fun t ↦ |w (s, t) - w (s₀, t)|, by fun_prop⟩
      have hne : (Set.univ : Set (Set.Icc (0 : ℝ) 1)).Nonempty :=
        ⟨⟨0, le_rfl, zero_le_one⟩, Set.mem_univ _⟩
      obtain ⟨t_max, _, ht_max⟩ := isCompact_univ.exists_isMaxOn hne g.continuous.continuousOn
      have hlt : g t_max < ε := by
        have hd : dist (s, t_max) (s₀, t_max) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hs
        simpa [g, Real.dist_eq] using hb hd
      refine ⟨max (g t_max) (ε / 2), max_lt hlt (half_lt_self hε),
        lt_of_lt_of_le (half_pos hε) (le_max_right _ _), fun t ht ↦ ?_⟩
      have hle := ht_max (Set.mem_univ ⟨t, ht⟩)
      simpa [g, w, greenContinuousKernel_apply] using hle.trans (le_max_left _ _)
    have hbound := norm_setIntegral_Icc_le_of_ae_lp_le zero_le_one le_rfl le_rfl y
      (f := fun t ↦ greenGlue κ₁ κ₂ (s.1, t) - greenGlue κ₁ κ₂ (s₀.1, t))
      hε'bd hε'pos.le
    rw [sub_zero, mul_one] at hbound
    exact (hbound.trans ((mul_le_mul_of_nonneg_left hy_norm hε'pos.le).trans_eq
      (mul_one _))).trans_lt hε'lt

/-- Compactness of `greenFredholmCLM : C([0, 1], ℝ) →L[ℝ] C([0, 1], ℝ)` (`Section 1`). -/
theorem isCompactOperator_greenFredholmCLM (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) :
    IsCompactOperator (greenFredholmCLM κ₁ κ₂ hκ) :=
  (isCompactOperator_greenFredholmFromLpCLM κ₁ κ₂ hκ).comp_clm
    continuousToLpInftyIcc.toContinuousLinearMap

/-- Compactness of `greenFredholmLpEndCLM : L^∞([0, 1]) →L[ℝ] L^∞([0, 1])`. -/
theorem isCompactOperator_greenFredholmLpEndCLM (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂) :
    IsCompactOperator (greenFredholmLpEndCLM κ₁ κ₂ hκ) :=
  (isCompactOperator_greenFredholmFromLpCLM κ₁ κ₂ hκ).clm_comp
    continuousToLpInftyIcc.toContinuousLinearMap

/-- Invertibility of `I - K` (`Eq: 2`) when `1` is not an eigenvalue of
`greenFredholmCLM κ₁ κ₂ hκ`. -/
theorem isUnit_one_sub_greenFredholmCLM (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1) :
    IsUnit (ContinuousLinearMap.id ℝ (C(Set.Icc (0 : ℝ) 1, ℝ)) - greenFredholmCLM κ₁ κ₂ hκ) := by
  have hres : (1 : ℝ) ∈ resolventSet ℝ (greenFredholmCLM κ₁ κ₂ hκ) :=
    ((isCompactOperator_greenFredholmCLM κ₁ κ₂ hκ).hasEigenvalue_or_mem_resolventSet
      one_ne_zero).resolve_left heig
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one, one_smul] at hres
  exact hres

/-- Unique solvability of the second-kind Fredholm equation `φ - K φ = f` (`Eq: 2`) whenever `1`
is not an eigenvalue of `greenFredholmCLM κ₁ κ₂ hκ`. -/
theorem existsUnique_greenFredholm_eq (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 0 κ₁ κ₂)
    (heig : ¬ Module.End.HasEigenvalue
      (greenFredholmCLM κ₁ κ₂ hκ : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∃! φ : C(Set.Icc (0 : ℝ) 1, ℝ), φ - greenFredholmCLM κ₁ κ₂ hκ φ = f := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_greenFredholmCLM κ₁ κ₂ hκ heig
  refine ⟨u⁻¹.1 f, ?_, fun φ hφ ↦ ?_⟩
  · have h1 : u.1 (u⁻¹.1 f) = f := by
      change (u.1.comp u⁻¹.1) f = f
      have hmul : u.1 * u⁻¹.1 = 1 := by
        change (u * u⁻¹).1 = 1
        simp
      rw [← ContinuousLinearMap.mul_def, hmul]
      rfl
    simpa [hu] using h1
  · have h2 : u.1 φ = f := by
      simpa [hu] using hφ
    have hmul : u⁻¹.1 * u.1 = 1 := by
      change (u⁻¹ * u).1 = 1
      simp
    calc φ = (1 : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ)) φ := rfl
      _ = (u⁻¹.1 * u.1) φ := by rw [hmul]
      _ = u⁻¹.1 (u.1 φ) := rfl
      _ = u⁻¹.1 f := by rw [h2]

end Papers.arxiv_2406_12343

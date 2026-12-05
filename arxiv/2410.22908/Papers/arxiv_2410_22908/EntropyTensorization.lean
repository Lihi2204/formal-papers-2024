module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safwan Labbi, Daniil Tiapkin, Lorenzo
   Mancini, Paul Mangold, Eric Moulines, "Federated UCBVI: Communication-Efficient Federated
   Regret Minimization with Heterogeneous Agents", arXiv:2410.22908,
   https://arxiv.org/abs/2410.22908. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Integral.Entropy

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Tensorization on Finite Product Probability Spaces

This module proves the variational upper bound and subadditivity (tensorization) of
`MeasureTheory.Measure.entropy` on finite product probability spaces `Measure.pi ν`,
used in the self-bounding Herbst proof of Maurer & Pontil (2009) (**Lemma E.7** of
`arXiv:2410.22908`).

## Main results

* `integrable_of_bdd`: integrability of bounded measurable functions on probability spaces.
* `entropy_le_integral_sub`: variational inequality
  `Ent_μ(f) ≤ ∫ (f log(f / u) - (f - u)) ∂μ` for bounded positive `f` and `u > 0`.
* `entropy_prod_le`: two-variable entropy tensorization on `μ₁.prod μ₂`.
* `entropy_pi_le`: `n`-variable entropy tensorization on `Measure.pi ν`.
-/

public section

namespace Papers.arxiv_2410_22908

open scoped BigOperators
open MeasureTheory

theorem mul_log_div_ge_sub {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    t - u ≤ t * Real.log (t / u) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu ht)
  have hneg : Real.log (t / u) = -Real.log (u / t) := by
    rw [← Real.log_inv, inv_div]
  have hm := mul_le_mul_of_nonneg_left h ht.le
  rw [mul_sub, mul_div_cancel₀ _ ht.ne', mul_one] at hm
  rw [hneg]
  linarith

theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hbdd : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hbdd x)

theorem integral_mem_Icc_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) {c C : ℝ}
    (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C) :
    c ≤ ∫ x, f x ∂μ ∧ ∫ x, f x ∂μ ≤ C := by
  constructor
  · calc
      c = ∫ _x, c ∂μ := by simp
      _ ≤ ∫ x, f x ∂μ := integral_mono (integrable_const c) hf hc
  · calc
      ∫ x, f x ∂μ ≤ ∫ _x, C ∂μ := integral_mono hf (integrable_const C) hC
      _ = C := by simp

private theorem abs_log_le_of_Icc {c C t : ℝ} (hc0 : 0 < c) (ht1 : c ≤ t) (ht2 : t ≤ C) :
    |Real.log t| ≤ max |Real.log c| |Real.log C| := by
  rw [abs_le]
  have h1 := Real.log_le_log hc0 ht1
  have h2 := Real.log_le_log (lt_of_lt_of_le hc0 ht1) ht2
  constructor <;> linarith [neg_abs_le (Real.log c), le_abs_self (Real.log C),
    le_max_left |Real.log c| |Real.log C|, le_max_right |Real.log c| |Real.log C|]

private theorem nonempty_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra hemp
  have h0 : μ Set.univ = 0 := by
    have : (Set.univ : Set α) = ∅ := by ext x; exact False.elim (hemp ⟨x⟩)
    rw [this, measure_empty]
  have h1 : μ Set.univ = 1 := measure_univ
  rw [h0] at h1
  exact zero_ne_one h1

theorem abs_entropy_le_of_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {c C : ℝ}
    (hc0 : 0 < c) (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C) :
    |μ.entropy f| ≤ 2 * C * max |Real.log c| |Real.log C| := by
  obtain ⟨x₀⟩ := nonempty_of_prob μ
  have hC0 : 0 < C := lt_of_lt_of_le hc0 ((hc x₀).trans (hC x₀))
  let L : ℝ := max |Real.log c| |Real.log C|
  have hf_int : Integrable f μ := integrable_of_bdd hf (C := C) fun x ↦ by
    rw [abs_of_pos (lt_of_lt_of_le hc0 (hc x))]; exact hC x
  have hm_b := integral_mem_Icc_of_prob hf_int hc hC
  have hfl_bdd : ∀ x, |f x * Real.log (f x)| ≤ C * L := fun x ↦ by
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc0 (hc x))]
    exact mul_le_mul (hC x) (abs_log_le_of_Icc hc0 (hc x) (hC x)) (abs_nonneg _) hC0.le
  have h1 : |∫ x, f x * Real.log (f x) ∂μ| ≤ C * L := by
    calc
      |∫ x, f x * Real.log (f x) ∂μ| ≤ ∫ x, |f x * Real.log (f x)| ∂μ :=
        abs_integral_le_integral_abs
      _ ≤ ∫ _x, C * L ∂μ :=
        integral_mono (integrable_of_bdd (hf.mul (Real.measurable_log.comp hf)) hfl_bdd).abs
          (integrable_const _) hfl_bdd
      _ = C * L := by simp
  have h2 : |(∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ)| ≤ C * L := by
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc0 hm_b.1)]
    exact mul_le_mul hm_b.2 (abs_log_le_of_Icc hc0 hm_b.1 hm_b.2) (abs_nonneg _) hC0.le
  rw [μ.entropy_def]
  linarith [abs_sub (∫ x, f x * Real.log (f x) ∂μ) ((∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ))]

/-- Variational upper bound on `μ.entropy f`: for any constant `u > 0`,
`Ent_μ(f) ≤ ∫ (f log(f / u) - (f - u)) ∂μ`. -/
theorem entropy_le_integral_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {c C u : ℝ}
    (hc0 : 0 < c) (hc : ∀ x, c ≤ f x) (hC : ∀ x, f x ≤ C) (hu : 0 < u) :
    μ.entropy f ≤ ∫ x, (f x * Real.log (f x / u) - (f x - u)) ∂μ := by
  obtain ⟨x₀⟩ := nonempty_of_prob μ
  have hC0 : 0 < C := lt_of_lt_of_le hc0 ((hc x₀).trans (hC x₀))
  have hf_int : Integrable f μ := integrable_of_bdd hf (C := C) fun x ↦ by
    rw [abs_of_pos (lt_of_lt_of_le hc0 (hc x))]; exact hC x
  have hm_bounds := integral_mem_Icc_of_prob hf_int hc hC
  have hm_pos : 0 < ∫ x, f x ∂μ := lt_of_lt_of_le hc0 hm_bounds.1
  have hflog_int : Integrable (fun x ↦ f x * Real.log (f x)) μ :=
    integrable_of_bdd (hf.mul (Real.measurable_log.comp hf))
      (C := C * max |Real.log c| |Real.log C|) fun x ↦ by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc0 (hc x))]
        exact mul_le_mul (hC x) (abs_log_le_of_Icc hc0 (hc x) (hC x)) (abs_nonneg _) hC0.le
  have heq : (fun x ↦ f x * Real.log (f x / u) - (f x - u)) =
      fun x ↦ f x * Real.log (f x) - (Real.log u + 1) * f x + u := by
    ext x
    have hfx0 : 0 < f x := lt_of_lt_of_le hc0 (hc x)
    rw [Real.log_div hfx0.ne' hu.ne']; ring
  have hsub_int : Integrable (fun x ↦ f x * Real.log (f x) - (Real.log u + 1) * f x) μ :=
    hflog_int.sub (hf_int.const_mul _)
  rw [heq, integral_add hsub_int (integrable_const u),
    integral_sub hflog_int (hf_int.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul, μ.entropy_def]
  have hsub := mul_log_div_ge_sub hm_pos hu
  rw [Real.log_div hm_pos.ne' hu.ne'] at hsub
  linarith

private lemma measurable_integral_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₂ : Measure β} [SFinite μ₂] {f : α × β → ℝ} (hf : Measurable f) :
    Measurable (fun x : α ↦ ∫ y : β, f (x, y) ∂μ₂) :=
  (show StronglyMeasurable (Function.uncurry fun x y ↦ f (x, y)) from
    hf.stronglyMeasurable).integral_prod_right.measurable

private lemma measurable_integral_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} [SFinite μ₁] {f : α × β → ℝ} (hf : Measurable f) :
    Measurable (fun y : β ↦ ∫ x : α, f (x, y) ∂μ₁) :=
  (show StronglyMeasurable (Function.uncurry fun x y ↦ f (x, y)) from
    hf.stronglyMeasurable).integral_prod_left.measurable

/-- Two-variable tensorization of entropy on a product of probability spaces. -/
theorem entropy_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : α × β → ℝ} (hf : Measurable f) {c C : ℝ}
    (hc0 : 0 < c) (hc : ∀ z, c ≤ f z) (hC : ∀ z, f z ≤ C) :
    (μ₁.prod μ₂).entropy f ≤
      (∫ x, μ₂.entropy (fun y ↦ f (x, y)) ∂μ₁) + ∫ y, μ₁.entropy (fun x ↦ f (x, y)) ∂μ₂ := by
  obtain ⟨z₀⟩ := nonempty_of_prob (μ₁.prod μ₂)
  have hC0 : 0 < C := lt_of_lt_of_le hc0 ((hc z₀).trans (hC z₀))
  have hf_int : Integrable f (μ₁.prod μ₂) := integrable_of_bdd hf (C := C) fun z ↦ by
    rw [abs_of_pos (lt_of_lt_of_le hc0 (hc z))]; exact hC z
  let f₁ : α → ℝ := fun x ↦ ∫ y, f (x, y) ∂μ₂
  let f₂ : β → ℝ := fun y ↦ ∫ x, f (x, y) ∂μ₁
  let m : ℝ := ∫ z, f z ∂(μ₁.prod μ₂)
  have hf₁_meas : Measurable f₁ := measurable_integral_prod_right hf
  have hf₂_meas : Measurable f₂ := measurable_integral_prod_left hf
  have hf₁_bounds : ∀ x, c ≤ f₁ x ∧ f₁ x ≤ C := fun x ↦
    integral_mem_Icc_of_prob
      (integrable_of_bdd (hf.comp (measurable_const.prodMk measurable_id)) (C := C) fun y ↦ by
        dsimp only [Function.comp, id]
        rw [abs_of_pos (lt_of_lt_of_le hc0 (hc (x, y)))]; exact hC (x, y))
      (fun y ↦ hc (x, y)) (fun y ↦ hC (x, y))
  have hf₂_bounds : ∀ y, c ≤ f₂ y ∧ f₂ y ≤ C := fun y ↦
    integral_mem_Icc_of_prob
      (integrable_of_bdd (hf.comp (measurable_id.prodMk measurable_const)) (C := C) fun x ↦ by
        dsimp only [Function.comp, id]
        rw [abs_of_pos (lt_of_lt_of_le hc0 (hc (x, y)))]; exact hC (x, y))
      (fun x ↦ hc (x, y)) (fun x ↦ hC (x, y))
  have hm_bounds : c ≤ m ∧ m ≤ C := integral_mem_Icc_of_prob hf_int hc hC
  have hm_pos : 0 < m := lt_of_lt_of_le hc0 hm_bounds.1
  have hm_eq1 : ∫ x, f₁ x ∂μ₁ = m := (integral_prod f hf_int).symm
  have hm_eq2 : ∫ y, f₂ y ∂μ₂ = m := (integral_prod_symm f hf_int).symm
  let L : ℝ := max |Real.log c| |Real.log C|
  have hflog_int : Integrable (fun z ↦ f z * Real.log (f z)) (μ₁.prod μ₂) :=
    integrable_of_bdd (hf.mul (Real.measurable_log.comp hf)) (C := C * L) fun z ↦ by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc0 (hc z))]
      exact mul_le_mul (hC z) (abs_log_le_of_Icc hc0 (hc z) (hC z)) (abs_nonneg _) hC0.le
  have hff1_int : Integrable (fun z : α × β ↦ f z * Real.log (f₁ z.1)) (μ₁.prod μ₂) :=
    integrable_of_bdd (hf.mul ((Real.measurable_log.comp hf₁_meas).comp measurable_fst))
      (C := C * L) fun z ↦ by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc0 (hc z))]
        exact mul_le_mul (hC z)
          (abs_log_le_of_Icc hc0 (hf₁_bounds z.1).1 (hf₁_bounds z.1).2) (abs_nonneg _) hC0.le
  have hff2_int : Integrable (fun z : α × β ↦ f z * Real.log (f₂ z.2)) (μ₁.prod μ₂) :=
    integrable_of_bdd (hf.mul ((Real.measurable_log.comp hf₂_meas).comp measurable_snd))
      (C := C * L) fun z ↦ by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc0 (hc z))]
        exact mul_le_mul (hC z)
          (abs_log_le_of_Icc hc0 (hf₂_bounds z.2).1 (hf₂_bounds z.2).2) (abs_nonneg _) hC0.le
  have hf12_int : Integrable (fun z : α × β ↦ f₁ z.1 * f₂ z.2 / m) (μ₁.prod μ₂) :=
    integrable_of_bdd
      (((hf₁_meas.comp measurable_fst).mul (hf₂_meas.comp measurable_snd)).div_const m)
      (C := C * C / m) fun z ↦ by
        have hpos : 0 < f₁ z.1 * f₂ z.2 / m :=
          div_pos (mul_pos (lt_of_lt_of_le hc0 (hf₁_bounds z.1).1)
            (lt_of_lt_of_le hc0 (hf₂_bounds z.2).1)) hm_pos
        rw [abs_of_pos hpos]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hf₁_bounds z.1).2 (hf₂_bounds z.2).2
            (lt_of_lt_of_le hc0 (hf₂_bounds z.2).1).le hC0.le) hm_pos.le
  have hpt : ∀ z : α × β,
      f z - f₁ z.1 * f₂ z.2 / m ≤
        f z * Real.log (f z) - f z * Real.log (f₁ z.1) - f z * Real.log (f₂ z.2) +
          f z * Real.log m := by
    intro z
    have hfz : 0 < f z := lt_of_lt_of_le hc0 (hc z)
    have hf1z : 0 < f₁ z.1 := lt_of_lt_of_le hc0 (hf₁_bounds z.1).1
    have hf2z : 0 < f₂ z.2 := lt_of_lt_of_le hc0 (hf₂_bounds z.2).1
    have hu : 0 < f₁ z.1 * f₂ z.2 / m := div_pos (mul_pos hf1z hf2z) hm_pos
    have h1 := mul_log_div_ge_sub hfz hu
    rw [Real.log_div hfz.ne' hu.ne', Real.log_div (mul_pos hf1z hf2z).ne' hm_pos.ne',
      Real.log_mul hf1z.ne' hf2z.ne'] at h1
    linarith
  have hlhs_int : Integrable (fun z : α × β ↦ f z - f₁ z.1 * f₂ z.2 / m) (μ₁.prod μ₂) :=
    hf_int.sub hf12_int
  have hrhs1_int : Integrable (fun z : α × β ↦
      f z * Real.log (f z) - f z * Real.log (f₁ z.1)) (μ₁.prod μ₂) :=
    hflog_int.sub hff1_int
  have hrhs2_int : Integrable (fun z : α × β ↦
      f z * Real.log (f z) - f z * Real.log (f₁ z.1) - f z * Real.log (f₂ z.2)) (μ₁.prod μ₂) :=
    hrhs1_int.sub hff2_int
  have hrhs_int : Integrable (fun z : α × β ↦
      f z * Real.log (f z) - f z * Real.log (f₁ z.1) -
        f z * Real.log (f₂ z.2) + f z * Real.log m) (μ₁.prod μ₂) :=
    hrhs2_int.add (hf_int.mul_const (Real.log m))
  have hint_le := integral_mono hlhs_int hrhs_int hpt
  have hlhs : ∫ z, (f z - f₁ z.1 * f₂ z.2 / m) ∂(μ₁.prod μ₂) = 0 := by
    rw [integral_sub hf_int hf12_int, integral_div, integral_prod_mul, hm_eq1, hm_eq2]
    have : m * m / m = m := by field_simp [hm_pos.ne']
    rw [this, sub_self]
  have h1_int : ∫ z : α × β, f z * Real.log (f₁ z.1) ∂(μ₁.prod μ₂) =
      ∫ x, f₁ x * Real.log (f₁ x) ∂μ₁ := by
    rw [integral_prod _ hff1_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [integral_mul_const]
  have h2_int : ∫ z : α × β, f z * Real.log (f₂ z.2) ∂(μ₁.prod μ₂) =
      ∫ y, f₂ y * Real.log (f₂ y) ∂μ₂ := by
    rw [integral_prod_symm _ hff2_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [integral_mul_const]
  have hrhs_eval :
      ∫ z : α × β, (f z * Real.log (f z) - f z * Real.log (f₁ z.1) -
        f z * Real.log (f₂ z.2) + f z * Real.log m) ∂(μ₁.prod μ₂) =
      (∫ z, f z * Real.log (f z) ∂(μ₁.prod μ₂)) - (∫ x, f₁ x * Real.log (f₁ x) ∂μ₁) -
        (∫ y, f₂ y * Real.log (f₂ y) ∂μ₂) + m * Real.log m := by
    rw [integral_add hrhs2_int (hf_int.mul_const (Real.log m)),
      integral_sub hrhs1_int hff2_int, integral_sub hflog_int hff1_int,
      h1_int, h2_int, integral_mul_const]
  have hf1log_int : Integrable (fun x ↦ f₁ x * Real.log (f₁ x)) μ₁ :=
    integrable_of_bdd (hf₁_meas.mul (Real.measurable_log.comp hf₁_meas)) (C := C * L) fun x ↦ by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc0 (hf₁_bounds x).1)]
      exact mul_le_mul (hf₁_bounds x).2
        (abs_log_le_of_Icc hc0 (hf₁_bounds x).1 (hf₁_bounds x).2) (abs_nonneg _) hC0.le
  have hf2log_int : Integrable (fun y ↦ f₂ y * Real.log (f₂ y)) μ₂ :=
    integrable_of_bdd (hf₂_meas.mul (Real.measurable_log.comp hf₂_meas)) (C := C * L) fun y ↦ by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc0 (hf₂_bounds y).1)]
      exact mul_le_mul (hf₂_bounds y).2
        (abs_log_le_of_Icc hc0 (hf₂_bounds y).1 (hf₂_bounds y).2) (abs_nonneg _) hC0.le
  have hent1 : ∫ x, μ₂.entropy (fun y ↦ f (x, y)) ∂μ₁ =
      (∫ z, f z * Real.log (f z) ∂(μ₁.prod μ₂)) - ∫ x, f₁ x * Real.log (f₁ x) ∂μ₁ := by
    have hrew : (fun x ↦ μ₂.entropy (fun y ↦ f (x, y))) =
        fun x ↦ (∫ y, f (x, y) * Real.log (f (x, y)) ∂μ₂) - f₁ x * Real.log (f₁ x) := by
      ext x; exact μ₂.entropy_def _
    rw [hrew, integral_sub hflog_int.integral_prod_left hf1log_int, ← integral_prod _ hflog_int]
  have hent2 : ∫ y, μ₁.entropy (fun x ↦ f (x, y)) ∂μ₂ =
      (∫ z, f z * Real.log (f z) ∂(μ₁.prod μ₂)) - ∫ y, f₂ y * Real.log (f₂ y) ∂μ₂ := by
    have hrew : (fun y ↦ μ₁.entropy (fun x ↦ f (x, y))) =
        fun y ↦ (∫ x, f (x, y) * Real.log (f (x, y)) ∂μ₁) - f₂ y * Real.log (f₂ y) := by
      ext y; exact μ₁.entropy_def _
    rw [hrew, integral_sub hflog_int.integral_prod_right hf2log_int,
      ← integral_prod_symm _ hflog_int]
  rw [hlhs, hrhs_eval] at hint_le
  rw [(μ₁.prod μ₂).entropy_def, hent1, hent2]
  linarith

/-- `n`-variable tensorization (subadditivity) of entropy on a finite product probability space. -/
theorem entropy_pi_le {α : Type*} [MeasurableSpace α] :
    ∀ (n : ℕ) (ν : Fin n → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
      (f : (Fin n → α) → ℝ) (_hf : Measurable f) {c C : ℝ} (_hc0 : 0 < c)
      (_hc : ∀ x, c ≤ f x) (_hC : ∀ x, f x ≤ C),
      (Measure.pi ν).entropy f ≤
        ∑ i : Fin n, ∫ x, (ν i).entropy (fun y ↦ f (Function.update x i y)) ∂(Measure.pi ν)
  | 0, ν, _, f, _, _, _, _, _, _ => by
    have heq : f = fun _ ↦ f Fin.elim0 := funext fun x ↦ congrArg f (Subsingleton.elim x _)
    rw [heq, (Measure.pi ν).entropy_def]
    simp
  | n + 1, ν, _, f, hf, c, C, hc0, hc, hC => by
    let e : (Fin (n + 1) → α) ≃ᵐ α × (Fin n → α) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0
    let P := Measure.pi ν
    let Q := Measure.pi (fun j : Fin n ↦ ν j.succ)
    have hmp : MeasurePreserving e P ((ν 0).prod Q) := measurePreserving_piFinSuccAbove ν 0
    have hmp_symm : MeasurePreserving e.symm ((ν 0).prod Q) P := hmp.symm e
    let g : α × (Fin n → α) → ℝ := f ∘ e.symm
    have hg : Measurable g := hf.comp e.symm.measurable
    have hent_eq : P.entropy f = ((ν 0).prod Q).entropy g := by
      have h1 := hmp_symm.map_eq
      have := Measure.entropy_map (μ := (ν 0).prod Q) e.symm.measurableEmbedding f
      rwa [h1] at this
    have hprod := entropy_prod_le (μ₁ := ν 0) (μ₂ := Q) hg hc0
      (fun z ↦ hc (e.symm z)) (fun z ↦ hC (e.symm z))
    have hterm0 : ∫ y, (ν 0).entropy (fun x ↦ g (x, y)) ∂Q =
        ∫ x, (ν 0).entropy (fun y ↦ f (Function.update x 0 y)) ∂P := by
      have h1 : ∫ y, (ν 0).entropy (fun x ↦ g (x, y)) ∂Q =
          ∫ z : α × (Fin n → α), (ν 0).entropy (fun a ↦ g (a, z.2)) ∂((ν 0).prod Q) := by
        rw [integral_prod_symm]
        · simp
        · refine integrable_of_bdd ?_ (C := 2 * C * max |Real.log c| |Real.log C|) fun z ↦
            abs_entropy_le_of_Icc (hg.comp (measurable_id.prodMk measurable_const)) hc0
              (fun a ↦ hc (e.symm (a, z.2))) (fun a ↦ hC (e.symm (a, z.2)))
          have hrew : (fun z : α × (Fin n → α) ↦ (ν 0).entropy (fun a ↦ g (a, z.2))) =
              fun z ↦ (∫ a, g (a, z.2) * Real.log (g (a, z.2)) ∂(ν 0)) -
                (∫ a, g (a, z.2) ∂(ν 0)) * Real.log (∫ a, g (a, z.2) ∂(ν 0)) := by
            ext z; exact (ν 0).entropy_def _
          rw [hrew]
          have h1' := measurable_integral_prod_left (μ₁ := ν 0)
            (hg.mul (Real.measurable_log.comp hg))
          have h2' := measurable_integral_prod_left (μ₁ := ν 0) hg
          exact (h1'.comp measurable_snd).sub
            ((h2'.comp measurable_snd).mul (Real.measurable_log.comp (h2'.comp measurable_snd)))
      rw [h1, ← hmp.integral_comp' (g := fun z ↦ (ν 0).entropy (fun a ↦ g (a, z.2)))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; congr 1; ext a; dsimp [g, e]; congr 1; funext i
      refine Fin.cases ?_ ?_ i
      · simp [MeasurableEquiv.piFinSuccAbove]
      · intro j; simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
    have hterm_tail : ∫ a, Q.entropy (fun y ↦ g (a, y)) ∂(ν 0) ≤
        ∑ j : Fin n, ∫ x, (ν j.succ).entropy (fun y ↦ f (Function.update x j.succ y)) ∂P := by
      have hih : ∀ a : α, Q.entropy (fun y ↦ g (a, y)) ≤
          ∑ j : Fin n, ∫ y, (ν j.succ).entropy (fun b ↦ g (a, Function.update y j b)) ∂Q :=
        fun a ↦ entropy_pi_le n (fun j ↦ ν j.succ) (fun y ↦ g (a, y))
          (hg.comp (measurable_const.prodMk measurable_id)) hc0
          (fun y ↦ hc (e.symm (a, y))) (fun y ↦ hC (e.symm (a, y)))
      have hent_int_j : ∀ j : Fin n, Integrable (fun z : α × (Fin n → α) ↦
          (ν j.succ).entropy (fun b ↦ g (z.1, Function.update z.2 j b))) ((ν 0).prod Q) := by
        intro j
        have hupd : Measurable (fun p : (α × (Fin n → α)) × α ↦
            g (p.1.1, Function.update p.1.2 j p.2)) := by
          refine hg.comp ((measurable_fst.comp measurable_fst).prodMk ?_)
          refine Measurable.of_eval fun k ↦ ?_
          by_cases hkj : k = j
          · subst hkj; simpa using measurable_snd
          · simp only [Function.update_of_ne hkj]
            exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)
        refine integrable_of_bdd ?_ (C := 2 * C * max |Real.log c| |Real.log C|) fun z ↦
          abs_entropy_le_of_Icc (hupd.comp (measurable_const.prodMk measurable_id)) hc0
            (fun b ↦ hc (e.symm (z.1, Function.update z.2 j b)))
            (fun b ↦ hC (e.symm (z.1, Function.update z.2 j b)))
        have hrew : (fun z : α × (Fin n → α) ↦
            (ν j.succ).entropy (fun b ↦ g (z.1, Function.update z.2 j b))) =
            fun z ↦ (∫ b, g (z.1, Function.update z.2 j b) *
                Real.log (g (z.1, Function.update z.2 j b)) ∂(ν j.succ)) -
              (∫ b, g (z.1, Function.update z.2 j b) ∂(ν j.succ)) *
                Real.log (∫ b, g (z.1, Function.update z.2 j b) ∂(ν j.succ)) := by
          ext z; exact (ν j.succ).entropy_def _
        rw [hrew]
        have h1' := measurable_integral_prod_right (μ₂ := ν j.succ)
          (hupd.mul (Real.measurable_log.comp hupd))
        have h2' := measurable_integral_prod_right (μ₂ := ν j.succ) hupd
        exact h1'.sub (h2'.mul (Real.measurable_log.comp h2'))
      have hlhs_int : Integrable (fun a ↦ Q.entropy (fun y ↦ g (a, y))) (ν 0) := by
        refine integrable_of_bdd ?_ (C := 2 * C * max |Real.log c| |Real.log C|) fun a ↦
          abs_entropy_le_of_Icc (hg.comp (measurable_const.prodMk measurable_id)) hc0
            (fun y ↦ hc (e.symm (a, y))) (fun y ↦ hC (e.symm (a, y)))
        have hrew : (fun a ↦ Q.entropy (fun y ↦ g (a, y))) =
            fun a ↦ (∫ y, g (a, y) * Real.log (g (a, y)) ∂Q) -
              (∫ y, g (a, y) ∂Q) * Real.log (∫ y, g (a, y) ∂Q) := by
          ext a; exact Q.entropy_def _
        rw [hrew]
        have h1' := measurable_integral_prod_right (μ₂ := Q)
          (hg.mul (Real.measurable_log.comp hg))
        have h2' := measurable_integral_prod_right (μ₂ := Q) hg
        exact h1'.sub (h2'.mul (Real.measurable_log.comp h2'))
      calc
        ∫ a, Q.entropy (fun y ↦ g (a, y)) ∂(ν 0)
            ≤ ∫ a, (∑ j : Fin n, ∫ y, (ν j.succ).entropy
                (fun b ↦ g (a, Function.update y j b)) ∂Q) ∂(ν 0) :=
          integral_mono hlhs_int
            (integrable_finsetSum _ fun j _ ↦ (hent_int_j j).integral_prod_left) hih
        _ = ∑ j : Fin n, ∫ a, ∫ y, (ν j.succ).entropy
              (fun b ↦ g (a, Function.update y j b)) ∂Q ∂(ν 0) :=
          integral_finsetSum _ fun j _ ↦ (hent_int_j j).integral_prod_left
        _ = ∑ j : Fin n, ∫ z : α × (Fin n → α), (ν j.succ).entropy
              (fun b ↦ g (z.1, Function.update z.2 j b)) ∂((ν 0).prod Q) :=
          Finset.sum_congr rfl fun j _ ↦ (integral_prod _ (hent_int_j j)).symm
        _ = ∑ j : Fin n, ∫ x, (ν j.succ).entropy (fun b ↦ f (Function.update x j.succ b)) ∂P := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hmp.integral_comp' (g := fun z ↦ (ν j.succ).entropy
            (fun b ↦ g (z.1, Function.update z.2 j b)))]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only; congr 1; ext b; dsimp [g, e]; congr 1; funext i
          refine Fin.cases ?_ ?_ i
          · simp [MeasurableEquiv.piFinSuccAbove, (Fin.succ_ne_zero j).symm]
          · intro k
            by_cases hkj : k = j
            · subst hkj; simp [MeasurableEquiv.piFinSuccAbove]
            · simp [MeasurableEquiv.piFinSuccAbove, hkj, Fin.tail]
    rw [Fin.sum_univ_succ, hent_eq]
    linarith [hprod, hterm0, hterm_tail]

end Papers.arxiv_2410_22908

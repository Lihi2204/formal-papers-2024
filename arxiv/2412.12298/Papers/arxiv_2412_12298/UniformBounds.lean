module

/- Source paper attribution (adapted work):
Adapted from Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova,
"A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation: Unfolding the
Separatrix Loop Between a Saddle-Node and a Saddle", arXiv:2412.12298
(https://arxiv.org/abs/2412.12298; SIAM J. Appl. Dyn. Syst., DOI: 10.1137/24m1719438).
Copyright © 2024–2026 Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
This Lean 4 formalization is an AI-generated adapted work, provided without warranties
(see Section 5 of CC BY 4.0), and does not imply endorsement by the original authors. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2412_12298.LocalMaps

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Uniform-in-`μ₁` Analytic Estimates and Three-Parameter Radii

Uniform-in-`μ₁` Lipschitz bounds for `t12 μ₁ ρ δ` across `μ₁ < 0`, `μ₁ = 0`, and `0 < μ₁`,
Euclidean parameter vectors `vec3`, and the uniform three-parameter contraction neighborhood
construction used in the Section 4.4 spherical-boundary unfolding of Nechyporenko, Ashwin, and
Tsaneva-Atanasova, *A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation:
Unfolding the Separatrix Loop Between a Saddle-Node and a Saddle* (arXiv:2412.12298).

## Main declarations

- **Three-dimensional parameter space**: `vec3`, `norm_vec3_sq`.
- **Uniform `t12` bounds**: `lipschitzOnWith_t12_neg_uniform`, `t12Neg_zero_le_bound`,
  `lipschitzOnWith_t12_pos_uniform`, `exists_uniform_unfolding_radii`.

## Source correspondence

Corresponds to `main-rev.tex`, Section 3.3 and Section 4.4
(uniform control across `μ₁ < 0`, `μ₁ = 0`, and `0 < μ₁` on small spherical neighborhoods).

-/

@[expose] public section

namespace Papers.arxiv_2412_12298

open Filter Metric Set Topology
open scoped NNReal Real

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- Construct a three-parameter unfolding vector `(μ₁, μ₂, μ₃)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def vec3 (μ₁ μ₂ μ₃ : ℝ) : E₃ := !₂[μ₁, μ₂, μ₃]

lemma vec3_def (μ₁ μ₂ μ₃ : ℝ) : vec3 μ₁ μ₂ μ₃ = !₂[μ₁, μ₂, μ₃] := rfl
@[simp] theorem vec3_apply_zero (μ₁ μ₂ μ₃ : ℝ) : vec3 μ₁ μ₂ μ₃ 0 = μ₁ := rfl
@[simp] theorem vec3_apply_one (μ₁ μ₂ μ₃ : ℝ) : vec3 μ₁ μ₂ μ₃ 1 = μ₂ := rfl
@[simp] theorem vec3_apply_two (μ₁ μ₂ μ₃ : ℝ) : vec3 μ₁ μ₂ μ₃ 2 = μ₃ := rfl
@[simp] theorem vec3_zero : vec3 0 0 0 = (0 : E₃) := by ext i; fin_cases i <;> simp

/-- Exact squared Euclidean norm `‖vec3 μ₁ μ₂ μ₃‖² = μ₁² + μ₂² + μ₃²`. -/
theorem norm_vec3_sq (μ₁ μ₂ μ₃ : ℝ) : ‖vec3 μ₁ μ₂ μ₃‖ ^ 2 = μ₁ ^ 2 + μ₂ ^ 2 + μ₃ ^ 2 := by
  rw [vec3_def, PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_three]

private lemma lipschitzOnWith_of_deriv_Icc {f f' : ℝ → ℝ} {a b : ℝ} {L : ℝ≥0}
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Ioo a b, |f' x| ≤ (L : ℝ)) : LipschitzOnWith L f (Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  have hle : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → x < y →
      dist (f x) (f y) ≤ (L : ℝ) * dist x y := by
    intro x y hx hy hxy
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (hcont.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz ↦ hderiv z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩)
    have hc_in : c ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
    have hdiv : |f y - f x| = |f' c| * |y - x| := by
      rw [hslope, abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hxy.ne'))]
    rw [dist_comm (f x) (f y), dist_comm x y, Real.dist_eq, Real.dist_eq, hdiv]
    exact mul_le_mul_of_nonneg_right (hbound c hc_in) (abs_nonneg _)
  intro x hx y hy
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hle hx hy hxy
  · simp
  · rw [dist_comm (f x) (f y), dist_comm x y]; exact hle hy hx hyx

private lemma hasDerivAt_t12Neg_eval {μ₁ ρ δ x : ℝ} (hμ : μ₁ < 0) :
    HasDerivAt (t12 μ₁ ρ δ) (δ * (-ρ) / (x ^ 2 - μ₁) * Real.exp (ρ * tau12Neg μ₁ δ x)) x := by
  have heq : t12 μ₁ ρ δ = fun y ↦ δ * Real.exp (ρ * tau12Neg μ₁ δ y) := by
    ext y; rw [t12_of_neg hμ, t12Neg_def]
  rw [heq]
  set a := Real.sqrt (-μ₁)
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have hmu : μ₁ = -(a ^ 2) := by rw [Real.sq_sqrt (neg_pos.mpr hμ).le]; ring
  have harc : HasDerivAt (fun y ↦ Real.arctan (y / a)) (1 / (1 + (x / a) ^ 2) * a⁻¹) x := by
    refine ((Real.hasDerivAt_arctan (x / a)).comp x ((hasDerivAt_id' x).div_const a)).congr_deriv
      ?_
    ring
  have htau : HasDerivAt (tau12Neg μ₁ δ) (-(x ^ 2 - μ₁)⁻¹) x := by
    change HasDerivAt (fun y ↦ a⁻¹ * (Real.arctan (δ / a) - Real.arctan (y / a)))
      (-(x ^ 2 - μ₁)⁻¹) x
    refine ((harc.const_sub (Real.arctan (δ / a))).const_mul a⁻¹).congr_deriv ?_
    have hden : a ^ 2 + x ^ 2 ≠ 0 := by positivity
    rw [hmu, show x ^ 2 - -(a ^ 2) = a ^ 2 + x ^ 2 by ring,
      show 1 + (x / a) ^ 2 = (a ^ 2 + x ^ 2) / a ^ 2 by field_simp [ha.ne']]
    field_simp [ha.ne', hden]
  exact (((htau.const_mul ρ).exp).const_mul δ).congr_deriv (by ring)

private lemma hasDerivAt_t12Pos_eval {μ₁ ρ δ x : ℝ} (hμ : 0 < μ₁) (hx : Real.sqrt μ₁ < x) :
    HasDerivAt (t12 μ₁ ρ δ)
      (δ * (-ρ) / ((x - Real.sqrt μ₁) * (x + Real.sqrt μ₁)) * Real.exp (ρ * tau12Pos μ₁ δ x))
      x := by
  set s := Real.sqrt μ₁
  have hs : 0 < s := Real.sqrt_pos.mpr hμ
  have hev : t12 μ₁ ρ δ =ᶠ[𝓝 x] t12Pos μ₁ ρ δ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ t12_of_pos_of_gt hμ hy
  have hx_add : x + s ≠ 0 := by linarith
  have hq_pos : 0 < (x - s) / (x + s) := div_pos (sub_pos.mpr hx) (by linarith)
  have hquo : HasDerivAt (fun y ↦ (y - s) / (y + s)) (2 * s / (x + s) ^ 2) x := by
    refine (((hasDerivAt_id' x).sub_const s).fun_div ((hasDerivAt_id' x).add_const s)
      hx_add).congr_deriv ?_
    field_simp [hx_add]; ring
  have hlog : HasDerivAt (fun y ↦ Real.log ((y - s) / (y + s)))
      (2 * s / ((x - s) * (x + s))) x := by
    refine (hquo.log hq_pos.ne').congr_deriv ?_
    field_simp [hx_add, (sub_pos.mpr hx).ne']
  have htau : HasDerivAt (tau12Pos μ₁ δ) (-((x - s) * (x + s))⁻¹) x := by
    change HasDerivAt (fun y ↦ (2 * s)⁻¹ *
        (Real.log ((δ - s) / (δ + s)) - Real.log ((y - s) / (y + s)))) (-((x - s) * (x + s))⁻¹) x
    refine ((hlog.const_sub (Real.log ((δ - s) / (δ + s)))).const_mul (2 * s)⁻¹).congr_deriv ?_
    field_simp [hs.ne', hx_add, (sub_pos.mpr hx).ne']
  exact ((((htau.const_mul ρ).exp).const_mul δ).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma arctan_sub_arctan_ge_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (b - a) / (1 + b ^ 2) ≤ Real.arctan b - Real.arctan a := by
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun t ↦ 1 / (1 + t ^ 2)) hab
    Real.continuous_arctan.continuousOn (fun t _ ↦ Real.hasDerivAt_arctan t)
  have hc_le : 1 + c ^ 2 ≤ 1 + b ^ 2 := by nlinarith [ha, hc.1, hc.2]
  have hinv : (1 + b ^ 2)⁻¹ ≤ 1 / (1 + c ^ 2) := by
    rw [one_div]; exact inv_anti₀ (by positivity) hc_le
  have hmul := mul_le_mul_of_nonneg_right (hsl ▸ hinv) (sub_nonneg.mpr hab.le)
  rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'), inv_eq_one_div, one_div_mul_eq_div] at hmul

private lemma exp_neg_le_two_div_sq {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 2 / u ^ 2 := by
  have hquad : u ^ 2 / 2 ≤ Real.exp u := by linarith [Real.quadratic_le_exp_of_nonneg hu.le]
  have he : 0 < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg]
  have hmul : (Real.exp u)⁻¹ * (u ^ 2 / 2) ≤ 1 := by
    rw [inv_mul_le_iff₀ he]; linarith
  have hdiv : (Real.exp u)⁻¹ ≤ 1 / (u ^ 2 / 2) := (le_div_iff₀ (by positivity)).mpr hmul
  linarith [show 1 / (u ^ 2 / 2) = 2 / u ^ 2 by field_simp [hu.ne']]

private lemma tau12Neg_ge_of_nonpos {μ₁ δ x : ℝ}
    (hμ : μ₁ < 0) (hbd : Real.sqrt (-μ₁) ≤ δ / 2) (hx : x ≤ 0) :
    (2 * Real.sqrt (-μ₁))⁻¹ ≤ tau12Neg μ₁ δ x := by
  set a := Real.sqrt (-μ₁)
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have h2 : (2 : ℝ) ≤ δ / a := (le_div_iff₀ ha).mpr (by linarith)
  have hx0 : x / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx ha.le
  have h10 : (1 / 2 : ℝ) ≤ Real.arctan 1 - Real.arctan 0 := by
    have h := arctan_sub_arctan_ge_of_nonneg le_rfl (by norm_num : (0 : ℝ) < 1)
    linarith
  have h12 : (1 / 2 : ℝ) ≤ Real.arctan (δ / a) - Real.arctan (x / a) := by
    have h1 : Real.arctan 1 ≤ Real.arctan (δ / a) := Real.arctan_strictMono.monotone (by linarith)
    have h2' : Real.arctan (x / a) ≤ Real.arctan 0 := Real.arctan_strictMono.monotone hx0
    linarith
  rw [tau12Neg_def]
  calc (2 * a)⁻¹ = a⁻¹ * (1 / 2) := by ring
    _ ≤ a⁻¹ * (Real.arctan (δ / a) - Real.arctan (x / a)) :=
        mul_le_mul_of_nonneg_left h12 (inv_pos.mpr ha).le

private lemma tau12Neg_ge_of_le_sqrt {μ₁ δ x : ℝ}
    (hμ : μ₁ < 0) (hbd : Real.sqrt (-μ₁) ≤ δ / 2) (hx : x ≤ Real.sqrt (-μ₁)) :
    (5 * Real.sqrt (-μ₁))⁻¹ ≤ tau12Neg μ₁ δ x := by
  set a := Real.sqrt (-μ₁)
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have h2 : (2 : ℝ) ≤ δ / a := (le_div_iff₀ ha).mpr (by linarith)
  have hx1 : x / a ≤ 1 := (div_le_one ha).mpr hx
  have h21 : (1 / 5 : ℝ) ≤ Real.arctan 2 - Real.arctan 1 := by
    have h := arctan_sub_arctan_ge_of_nonneg zero_le_one (by norm_num : (1 : ℝ) < 2)
    linarith
  have hdiff : (1 / 5 : ℝ) ≤ Real.arctan (δ / a) - Real.arctan (x / a) :=
    h21.trans (sub_le_sub (Real.arctan_strictMono.monotone h2)
      (Real.arctan_strictMono.monotone hx1))
  rw [tau12Neg_def]
  calc (5 * a)⁻¹ = a⁻¹ * (1 / 5) := by ring
    _ ≤ a⁻¹ * (Real.arctan (δ / a) - Real.arctan (x / a)) :=
        mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr ha).le

private lemma tau12Neg_ge_of_gt_sqrt {μ₁ δ x : ℝ}
    (hμ : μ₁ < 0) (ha_lt : Real.sqrt (-μ₁) < x) (hx_lt : x < δ) :
    (1 / 2 : ℝ) * (x⁻¹ - δ⁻¹) ≤ tau12Neg μ₁ δ x := by
  set a := Real.sqrt (-μ₁)
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have hx : 0 < x := ha.trans ha_lt
  let h : ℝ → ℝ := fun t ↦ a⁻¹ * Real.arctan (t / a) + (2 * t)⁻¹
  have hcont : ContinuousOn h (Icc x δ) := by
    refine (continuousOn_const.mul (Real.continuous_arctan.continuousOn.comp
      (continuousOn_id.div_const a) (mapsTo_univ _ _))).add ?_
    exact (continuousOn_id.const_mul (2 : ℝ)).inv₀ fun t ht ↦ by simp only [id_eq]; linarith [ht.1]
  have hderiv : ∀ t ∈ Ioo x δ, HasDerivAt h ((t ^ 2 - a ^ 2) / (2 * t ^ 2 * (t ^ 2 + a ^ 2))) t :=
    fun t ht ↦ by
      have ht_pos : 0 < t := hx.trans ht.1
      have h1 : HasDerivAt (fun s ↦ a⁻¹ * Real.arctan (s / a)) ((t ^ 2 + a ^ 2)⁻¹) t := by
        have harc := ((Real.hasDerivAt_arctan (t / a)).comp t
          ((hasDerivAt_id' t).div_const a)).const_mul a⁻¹
        refine harc.congr_deriv ?_
        have hden : a ^ 2 + t ^ 2 ≠ 0 := by positivity
        rw [show 1 + (t / a) ^ 2 = (a ^ 2 + t ^ 2) / a ^ 2 by field_simp [ha.ne']]
        field_simp [ha.ne', hden]; ring
      have h2 : HasDerivAt (fun s ↦ (2 * s)⁻¹) (-(2 * t ^ 2)⁻¹) t := by
        refine (((hasDerivAt_id' t).const_mul 2).inv (by positivity)).congr_deriv ?_; ring
      refine (h1.add h2).congr_deriv ?_
      have hden1 : t ^ 2 + a ^ 2 ≠ 0 := by positivity
      have hden2 : t ^ 2 ≠ 0 := by positivity
      field_simp [hden1, hden2]; ring
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope h _ hx_lt hcont hderiv
  have hnonneg : 0 ≤ (c ^ 2 - a ^ 2) / (2 * c ^ 2 * (c ^ 2 + a ^ 2)) :=
    div_nonneg (by nlinarith [hc.1]) (by positivity)
  have hdiff : 0 ≤ h δ - h x := by
    have hmul := mul_nonneg (hsl ▸ hnonneg) (sub_pos.mpr hx_lt).le
    rwa [div_mul_cancel₀ _ (sub_pos.mpr hx_lt).ne'] at hmul
  rw [tau12Neg_def]
  change (1 / 2 : ℝ) * (x⁻¹ - δ⁻¹) ≤ a⁻¹ * (Real.arctan (δ / a) - Real.arctan (x / a))
  dsimp only [h] at hdiff
  rw [mul_inv, mul_inv] at hdiff
  linarith

private lemma tau12Pos_ge_zero_tau {μ₁ δ x : ℝ}
    (hμ : 0 < μ₁) (hx_gt : Real.sqrt μ₁ < x) (hx_lt : x < δ) :
    x⁻¹ - δ⁻¹ ≤ tau12Pos μ₁ δ x := by
  set s := Real.sqrt μ₁
  have hs : 0 < s := Real.sqrt_pos.mpr hμ
  let k : ℝ → ℝ := fun t ↦ (2 * s)⁻¹ * Real.log ((t - s) / (t + s)) + t⁻¹
  have hcont : ContinuousOn k (Icc x δ) := by
    refine (continuousOn_const.mul (ContinuousOn.log ?_ fun t ht ↦ ?_)).add
      (continuousOn_id.inv₀ fun t ht ↦ by simp only [id_eq]; linarith [ht.1])
    · exact (continuousOn_id.sub continuousOn_const).div
        (continuousOn_id.add continuousOn_const) fun t ht ↦ by linarith [ht.1]
    · exact (div_pos (by linarith [ht.1]) (by linarith [ht.1])).ne'
  have hderiv : ∀ t ∈ Ioo x δ, HasDerivAt k (s ^ 2 / (t ^ 2 * (t ^ 2 - s ^ 2))) t :=
    fun t ht ↦ by
      have ht_gt : s < t := hx_gt.trans ht.1
      have ht_add : t + s ≠ 0 := by linarith
      have hq_pos : 0 < (t - s) / (t + s) := div_pos (sub_pos.mpr ht_gt) (by linarith)
      have hquo : HasDerivAt (fun y ↦ (y - s) / (y + s)) (2 * s / (t + s) ^ 2) t := by
        refine (((hasDerivAt_id' t).sub_const s).fun_div ((hasDerivAt_id' t).add_const s)
          ht_add).congr_deriv ?_
        field_simp [ht_add]; ring
      have hlog : HasDerivAt (fun y ↦ (2 * s)⁻¹ * Real.log ((y - s) / (y + s)))
          ((t ^ 2 - s ^ 2)⁻¹) t := by
        refine ((hquo.log hq_pos.ne').const_mul (2 * s)⁻¹).congr_deriv ?_
        rw [show t ^ 2 - s ^ 2 = (t - s) * (t + s) by ring]
        field_simp [hs.ne', ht_add, (sub_pos.mpr ht_gt).ne']
      have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(t ^ 2)⁻¹) t := by
        simpa [pow_two] using hasDerivAt_inv (by linarith : t ≠ 0)
      refine (hlog.add hinv).congr_deriv ?_
      have hden : t ^ 2 - s ^ 2 ≠ 0 := by nlinarith
      field_simp [hden, (by linarith : t ≠ 0)]; ring
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope k _ hx_lt hcont hderiv
  have hnonneg : 0 ≤ s ^ 2 / (c ^ 2 * (c ^ 2 - s ^ 2)) :=
    div_nonneg (sq_nonneg s) (mul_nonneg (sq_nonneg c) (by nlinarith [hc.1]))
  have hdiff : 0 ≤ k δ - k x := by
    have hmul := mul_nonneg (hsl ▸ hnonneg) (sub_pos.mpr hx_lt).le
    rwa [div_mul_cancel₀ _ (sub_pos.mpr hx_lt).ne'] at hmul
  rw [tau12Pos_def]; dsimp only [k] at hdiff; linarith

/-- Uniform-in-`μ₁` Lipschitz constant `50 * δ * exp (-ρ / δ) / (-ρ)` for `t12 μ₁ ρ δ` on
`[-δ, δ]` whenever `μ₁ < 0`, `0 < δ`, `ρ < 0`, and `√(-μ₁) ≤ δ / 2`. -/
theorem lipschitzOnWith_t12_neg_uniform {μ₁ ρ δ : ℝ}
    (hμ : μ₁ < 0) (hδ : 0 < δ) (hρ : ρ < 0) (hbd : Real.sqrt (-μ₁) ≤ δ / 2) :
    LipschitzOnWith
      ⟨50 * δ * Real.exp (-ρ / δ) / (-ρ),
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ.le) (Real.exp_pos _).le)
          (neg_pos.mpr hρ).le⟩
      (t12 μ₁ ρ δ) (Icc (-δ) δ) := by
  set a := Real.sqrt (-μ₁)
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have ha_sq : a ^ 2 = -μ₁ := Real.sq_sqrt (neg_pos.mpr hμ).le
  have hρ_pos : 0 < -ρ := neg_pos.mpr hρ
  have hexp_ge1 : 1 ≤ Real.exp (-ρ / δ) := Real.one_le_exp (div_nonneg hρ_pos.le hδ.le)
  refine lipschitzOnWith_of_deriv_Icc (t12_continuousOn hρ _) (fun x _ ↦ hasDerivAt_t12Neg_eval hμ)
    fun x hx ↦ ?_
  have hden_pos : 0 < x ^ 2 - μ₁ := by rw [sub_eq_add_neg, ← ha_sq]; positivity
  rw [abs_of_nonneg (by positivity)]
  rcases le_or_gt x a with hxa | hax
  · have htau := tau12Neg_ge_of_le_sqrt hμ hbd hxa
    set u : ℝ := (-ρ) / (5 * a)
    have hu : 0 < u := by positivity
    have hexp_u : Real.exp (-u) ≤ 50 * a ^ 2 / (-ρ) ^ 2 := by
      have h1 := exp_neg_le_two_div_sq hu
      have h50 : 2 / u ^ 2 = 50 * a ^ 2 / (-ρ) ^ 2 := by
        dsimp only [u]; field_simp [hρ_pos.ne', ha.ne']; ring
      linarith
    have hexp_t : Real.exp (ρ * tau12Neg μ₁ δ x) ≤ Real.exp (-u) :=
      Real.exp_le_exp.mpr (by
        have h1 : ρ * tau12Neg μ₁ δ x ≤ ρ * (5 * a)⁻¹ := mul_le_mul_of_nonpos_left htau hρ.le
        simpa [u, div_eq_mul_inv, neg_mul] using h1)
    have hinv_den : (x ^ 2 - μ₁)⁻¹ ≤ (a ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos ha) (by rw [sub_eq_add_neg, ← ha_sq]; linarith [sq_nonneg x])
    calc δ * (-ρ) / (x ^ 2 - μ₁) * Real.exp (ρ * tau12Neg μ₁ δ x)
        ≤ δ * (-ρ) / a ^ 2 * Real.exp (-u) := by
          refine mul_le_mul (by rw [div_eq_mul_inv, div_eq_mul_inv]; exact
            mul_le_mul_of_nonneg_left hinv_den (by positivity)) hexp_t (Real.exp_pos _).le
            (by positivity)
      _ ≤ δ * (-ρ) / a ^ 2 * (50 * a ^ 2 / (-ρ) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_u (by positivity)
      _ = 50 * δ / (-ρ) := by field_simp [ha.ne', hρ_pos.ne']
      _ ≤ 50 * δ * Real.exp (-ρ / δ) / (-ρ) :=
          div_le_div_of_nonneg_right
            (by simpa using mul_le_mul_of_nonneg_left hexp_ge1 (by positivity : 0 ≤ 50 * δ))
            hρ_pos.le
  · have hx_pos : 0 < x := ha.trans hax
    have htau := tau12Neg_ge_of_gt_sqrt hμ hax hx.2
    set u : ℝ := (-ρ / 2) * x⁻¹
    have hu : 0 < u := by positivity
    have hexp_u := exp_neg_le_two_div_sq hu
    have hsplit : (ρ / 2) * (x⁻¹ - δ⁻¹) = -u + (-ρ / (2 * δ)) := by dsimp only [u]; ring
    have hexp_t : Real.exp (ρ * tau12Neg μ₁ δ x) ≤ Real.exp (-u) * Real.exp (-ρ / (2 * δ)) := by
      calc Real.exp (ρ * tau12Neg μ₁ δ x)
          ≤ Real.exp (ρ * ((1 / 2) * (x⁻¹ - δ⁻¹))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htau hρ.le)
        _ = Real.exp (-u) * Real.exp (-ρ / (2 * δ)) := by
            rw [← Real.exp_add]; congr 1; linarith [hsplit]
    have hexp_half : Real.exp (-ρ / (2 * δ)) ≤ Real.exp (-ρ / δ) :=
      Real.exp_le_exp.mpr (by
        have hpos : 0 ≤ (-ρ) / δ := div_nonneg hρ_pos.le hδ.le
        linarith [show -ρ / (2 * δ) = (-ρ / δ) / 2 by ring])
    have hinv_den : (x ^ 2 - μ₁)⁻¹ ≤ x⁻¹ ^ 2 := by
      rw [inv_pow]; exact inv_anti₀ (sq_pos_of_pos hx_pos)
        (by rw [sub_eq_add_neg, ← ha_sq]; linarith [sq_nonneg a])
    calc δ * (-ρ) / (x ^ 2 - μ₁) * Real.exp (ρ * tau12Neg μ₁ δ x)
        ≤ δ * (-ρ) * x⁻¹ ^ 2 * (Real.exp (-u) * Real.exp (-ρ / (2 * δ))) := by
          refine mul_le_mul ?_ hexp_t (Real.exp_pos _).le (by positivity)
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_den (by positivity)
      _ ≤ δ * (-ρ) * x⁻¹ ^ 2 * ((2 / u ^ 2) * Real.exp (-ρ / δ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hexp_u hexp_half (Real.exp_pos _).le (by positivity)) (by positivity)
      _ = 8 * δ * Real.exp (-ρ / δ) / (-ρ) := by
          dsimp only [u]; field_simp [hx_pos.ne', hρ_pos.ne']; ring
      _ ≤ 50 * δ * Real.exp (-ρ / δ) / (-ρ) :=
          div_le_div_of_nonneg_right (by linarith [mul_pos hδ (Real.exp_pos (-ρ / δ))]) hρ_pos.le

/-- Uniform upper bound at `x = 0` for `μ₁ < 0` when `0 < δ`, `ρ < 0`, and `√(-μ₁) ≤ δ / 2`:
`t12 μ₁ ρ δ 0 ≤ 2 * δ * √(-μ₁) / (-ρ)`. -/
theorem t12Neg_zero_le_bound {μ₁ ρ δ : ℝ}
    (hμ : μ₁ < 0) (hδ : 0 < δ) (hρ : ρ < 0) (hbd : Real.sqrt (-μ₁) ≤ δ / 2) :
    t12 μ₁ ρ δ 0 ≤ 2 * δ * Real.sqrt (-μ₁) / (-ρ) := by
  set a := Real.sqrt (-μ₁)
  have ha : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hμ)
  have hρ_pos : 0 < -ρ := neg_pos.mpr hρ
  have htau := tau12Neg_ge_of_nonpos hμ hbd le_rfl
  set u : ℝ := (-ρ) / (2 * a)
  have hu : 0 < u := by positivity
  have hexp_le : Real.exp (-u) ≤ 2 * a / (-ρ) := by
    have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have h2 : u * (2 * a / (-ρ)) = 1 := by dsimp only [u]; field_simp [hρ.ne, ha.ne']
    rw [Real.exp_neg]
    have h3 : (Real.exp u)⁻¹ * Real.exp u = 1 := inv_mul_cancel₀ (Real.exp_pos u).ne'
    nlinarith [Real.exp_pos u, div_pos (mul_pos two_pos ha) hρ_pos]
  rw [t12_of_neg hμ, t12Neg_def]
  calc δ * Real.exp (ρ * tau12Neg μ₁ δ 0)
      ≤ δ * Real.exp (-u) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          have h1 := mul_le_mul_of_nonpos_left htau hρ.le
          simpa [u, div_eq_mul_inv, neg_mul] using h1)) hδ.le
    _ ≤ δ * (2 * a / (-ρ)) := mul_le_mul_of_nonneg_left hexp_le hδ.le
    _ = 2 * δ * a / (-ρ) := by ring

/-- Uniform-in-`μ₁` Lipschitz constant `50 * δ * exp (-ρ / δ) / (-ρ)` for `t12 μ₁ ρ δ` on
`[√μ₁, δ]` whenever `0 < μ₁`, `√μ₁ ≤ δ / 2`, `ρ < 0`, and `4 * √μ₁ ≤ -ρ`. -/
theorem lipschitzOnWith_t12_pos_uniform {μ₁ ρ δ : ℝ}
    (hμ : 0 < μ₁) (hδ : Real.sqrt μ₁ ≤ δ / 2) (hρ : ρ < 0) (hcond : 4 * Real.sqrt μ₁ ≤ -ρ) :
    LipschitzOnWith
      ⟨50 * δ * Real.exp (-ρ / δ) / (-ρ),
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
            (by linarith [Real.sqrt_pos.mpr hμ, hδ] : 0 ≤ δ))
            (Real.exp_pos _).le) (neg_pos.mpr hρ).le⟩
      (t12 μ₁ ρ δ) (Icc (Real.sqrt μ₁) δ) := by
  set s := Real.sqrt μ₁
  have hs : 0 < s := Real.sqrt_pos.mpr hμ
  have hs_lt : s < δ := by linarith
  have hδ_pos : 0 < δ := hs.trans hs_lt
  have hρ_pos : 0 < -ρ := neg_pos.mpr hρ
  refine lipschitzOnWith_of_deriv_Icc (t12_continuousOn hρ _)
    (fun x hx ↦ hasDerivAt_t12Pos_eval hμ hx.1) fun x hx ↦ ?_
  have hx_gt : s < x := hx.1
  have hx_lt : x < δ := hx.2
  have hx_pos : 0 < x := hs.trans hx_gt
  rw [abs_of_nonneg (by positivity)]
  have hexp_1 : Real.exp ((-2 * s) * tau12Pos μ₁ δ x) =
      ((x - s) * (δ + s)) / ((x + s) * (δ - s)) := by
    have hpow : (-2 * s) * tau12Pos μ₁ δ x =
        Real.log ((x - s) / (x + s)) - Real.log ((δ - s) / (δ + s)) := by
      rw [tau12Pos_def]; dsimp only [s]; field_simp [hs.ne']; ring
    rw [hpow, Real.exp_sub, Real.exp_log (div_pos (sub_pos.mpr hx_gt) (by linarith)),
      Real.exp_log (div_pos (sub_pos.mpr hs_lt) (by linarith))]
    field_simp [(by linarith : x + s ≠ 0), (by linarith : δ - s ≠ 0)]
  have htau_ge : x⁻¹ - δ⁻¹ ≤ tau12Pos μ₁ δ x := tau12Pos_ge_zero_tau hμ hx_gt hx_lt
  have hr2_le : ρ + 2 * s ≤ ρ / 2 := by linarith
  set u : ℝ := (-ρ / 2) * x⁻¹
  have hu : 0 < u := by positivity
  have hexp_u := exp_neg_le_two_div_sq hu
  have hexp_2 : Real.exp ((ρ + 2 * s) * tau12Pos μ₁ δ x) ≤
      Real.exp (-u) * Real.exp (-ρ / δ) := by
    have htau_nn : 0 ≤ tau12Pos μ₁ δ x := (sub_nonneg.mpr (inv_anti₀ hx_pos hx_lt.le)).trans htau_ge
    have hsplit : (ρ / 2) * (x⁻¹ - δ⁻¹) = -u + (-ρ / (2 * δ)) := by dsimp only [u]; ring
    have hexp_half : Real.exp (-ρ / (2 * δ)) ≤ Real.exp (-ρ / δ) :=
      Real.exp_le_exp.mpr (by
        have hpos : 0 ≤ (-ρ) / δ := div_nonneg hρ_pos.le hδ_pos.le
        linarith [show -ρ / (2 * δ) = (-ρ / δ) / 2 by ring])
    calc Real.exp ((ρ + 2 * s) * tau12Pos μ₁ δ x)
        ≤ Real.exp ((ρ / 2) * tau12Pos μ₁ δ x) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr2_le htau_nn)
      _ ≤ Real.exp ((ρ / 2) * (x⁻¹ - δ⁻¹)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left htau_ge (by linarith))
      _ = Real.exp (-u) * Real.exp (-ρ / (2 * δ)) := by
          rw [← Real.exp_add, hsplit]
      _ ≤ Real.exp (-u) * Real.exp (-ρ / δ) :=
          mul_le_mul_of_nonneg_left hexp_half (Real.exp_pos _).le
  have hprod_exp : Real.exp (ρ * tau12Pos μ₁ δ x) =
      Real.exp ((-2 * s) * tau12Pos μ₁ δ x) * Real.exp ((ρ + 2 * s) * tau12Pos μ₁ δ x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hratio : (δ + s) / (δ - s) ≤ 3 := by
    rw [div_le_iff₀ (sub_pos.mpr hs_lt)]; linarith
  have hxs_ge : x ^ 2 ≤ (x + s) ^ 2 := by nlinarith
  calc δ * (-ρ) / ((x - s) * (x + s)) * Real.exp (ρ * tau12Pos μ₁ δ x)
      = (δ * (-ρ) / (x + s) ^ 2) * ((δ + s) / (δ - s)) *
          Real.exp ((ρ + 2 * s) * tau12Pos μ₁ δ x) := by
        rw [hprod_exp, hexp_1]
        field_simp [(sub_pos.mpr hx_gt).ne', (by linarith : x + s ≠ 0),
          (sub_pos.mpr hs_lt).ne']
    _ ≤ (δ * (-ρ) * x⁻¹ ^ 2) * 3 * (Real.exp (-u) * Real.exp (-ρ / δ)) := by
        refine mul_le_mul (mul_le_mul ?_ hratio (by positivity) (by positivity)) hexp_2
          (Real.exp_pos _).le (by positivity)
        rw [div_eq_mul_inv, inv_pow]; exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (sq_pos_of_pos hx_pos) hxs_ge) (by positivity)
    _ ≤ (δ * (-ρ) * x⁻¹ ^ 2) * 3 * ((2 / u ^ 2) * Real.exp (-ρ / δ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hexp_u (Real.exp_pos _).le) (by positivity)
    _ = 24 * δ * Real.exp (-ρ / δ) / (-ρ) := by
        dsimp only [u]; field_simp [hx_pos.ne', hρ_pos.ne']; ring
    _ ≤ 50 * δ * Real.exp (-ρ / δ) / (-ρ) :=
        div_le_div_of_nonneg_right (by linarith [mul_pos hδ_pos (Real.exp_pos (-ρ / δ))])
          hρ_pos.le

/-- Uniform three-parameter contraction setup: given Type I parameters (`0 < δ`, `0 < ε`, `ρ < 0`,
`0 < lamU`, `lamS < 0`, `|lamU| < |lamS|`), produces a uniform Lipschitz constant `L_unif`,
a saddle contraction constant `M₃₄`, uniform intervals `[-η₃, 0]` and `[0, η₁]`, and a single
ball radius `r₀ > 0` valid simultaneously for `μ₁ < 0`, `μ₁ = 0`, and `0 < μ₁`. -/
theorem exists_uniform_unfolding_radii {ρ δ ε lamU lamS : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hdom : |lamU| < |lamS|) :
    ∃ (r₀ η₃ η₁ : ℝ) (L_unif M₃₄ : ℝ≥0),
      0 < r₀ ∧ η₃ ∈ Ioo 0 ε ∧ η₃ ≤ δ / 2 ∧ η₁ ∈ Ioo 0 (δ / 2) ∧
      0 < (L_unif : ℝ) ∧ 0 < M₃₄ ∧ M₃₄ ≤ 1 / 4 ∧ M₃₄ * L_unif ≤ 1 / 4 ∧
      (L_unif : ℝ) * η₁ ≤ η₃ / 2 ∧ (M₃₄ : ℝ) * η₃ = η₁ / 2 ∧
      r₀ ≤ δ ^ 2 / 16 ∧ r₀ ≤ ρ ^ 2 / 16 ∧ r₀ ≤ η₁ / 8 ∧
      r₀ ≤ η₃ / (16 * ((L_unif : ℝ) + 1)) ∧
      (2 * δ * Real.sqrt r₀ / (-ρ) ≤ η₃ / 8) ∧
      LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η₃) 0) ∧
      (∀ μ₁ : ℝ, μ₁ < 0 → -r₀ ≤ μ₁ →
        LipschitzOnWith L_unif (t12 μ₁ ρ δ) (Icc (-δ) δ) ∧
        t12 μ₁ ρ δ 0 ≤ η₃ / 8) ∧
      LipschitzOnWith L_unif (t12 0 ρ δ) (Icc 0 δ) ∧
      (∀ μ₁ : ℝ, 0 < μ₁ → μ₁ ≤ r₀ →
        Real.sqrt μ₁ ≤ δ / 4 ∧ 4 * Real.sqrt μ₁ ≤ -ρ ∧
        LipschitzOnWith L_unif (t12 μ₁ ρ δ) (Icc (Real.sqrt μ₁) δ)) := by
  have hρ_pos : 0 < -ρ := neg_pos.mpr hρ
  let L_unif : ℝ≥0 := ⟨50 * δ * Real.exp (-ρ / δ) / (-ρ),
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ.le) (Real.exp_pos _).le) hρ_pos.le⟩
  have hL_pos : 0 < (L_unif : ℝ) := by change 0 < 50 * δ * Real.exp (-ρ / δ) / (-ρ); positivity
  let M₃₄ : ℝ≥0 := (1 / 4 : ℝ≥0) / (L_unif + 1)
  have hM_pos : 0 < M₃₄ :=
    div_pos (by norm_num) (add_pos_of_nonneg_of_pos L_unif.coe_nonneg one_pos)
  have hM_le : M₃₄ ≤ 1 / 4 := div_le_self (by norm_num) le_add_self
  have hprod : M₃₄ * L_unif ≤ 1 / 4 := by
    rw [← NNReal.coe_le_coe]; dsimp only [M₃₄]; push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [L_unif.coe_nonneg]
  obtain ⟨η₃₀, hη₃₀, hlip34₀⟩ := exists_eta_lipschitzOnWith_t34 hε hU hS hdom M₃₄ hM_pos
  let η₃ : ℝ := min η₃₀ (δ / 2)
  have hη₃_pos : 0 < η₃ := lt_min hη₃₀.1 (half_pos hδ)
  have hη₃_mem : η₃ ∈ Ioo 0 ε := ⟨hη₃_pos, (min_le_left _ _).trans_lt hη₃₀.2⟩
  have hη₃_le : η₃ ≤ δ / 2 := min_le_right _ _
  have hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η₃) 0) :=
    hlip34₀.mono (Icc_subset_Icc_left (neg_le_neg (min_le_left _ _)))
  let η₁ : ℝ := η₃ / (2 * ((L_unif : ℝ) + 1))
  have hden_pos : 0 < (L_unif : ℝ) + 1 := by linarith
  have hη₁_pos : 0 < η₁ := div_pos hη₃_pos (by positivity)
  have hη₁_le_half : η₁ ≤ η₃ / 2 := by
    dsimp only [η₁]; rw [div_le_iff₀ (by positivity)]; nlinarith [L_unif.coe_nonneg]
  have hη₁_mem : η₁ ∈ Ioo 0 (δ / 2) :=
    ⟨hη₁_pos, hη₁_le_half.trans_lt (by linarith [hη₃_le, hδ])⟩
  have hLη : (L_unif : ℝ) * η₁ ≤ η₃ / 2 := by
    dsimp only [η₁]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [L_unif.coe_nonneg]
  have hMη : (M₃₄ : ℝ) * η₃ = η₁ / 2 := by
    dsimp only [M₃₄, η₁]; push_cast; field_simp [hden_pos.ne']; ring
  let r_sq : ℝ := ((-ρ) * η₃ / (16 * δ)) ^ 2
  let r₀ : ℝ := min (δ ^ 2 / 16) (min ((-ρ) ^ 2 / 16)
    (min (η₁ / 8) (min (η₃ / (16 * ((L_unif : ℝ) + 1))) r_sq)))
  have hr_sq : 0 < r_sq := by dsimp only [r_sq]; positivity
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) hr_sq)))
  have hr₀_d : r₀ ≤ δ ^ 2 / 16 := min_le_left _ _
  have hr₀_r : r₀ ≤ ρ ^ 2 / 16 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (by ring)
  have hr₀_1 : r₀ ≤ η₁ / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀_3 : r₀ ≤ η₃ / (16 * ((L_unif : ℝ) + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hr₀_s : r₀ ≤ r_sq :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hsqrt_r₀ : 2 * δ * Real.sqrt r₀ / (-ρ) ≤ η₃ / 8 := by
    have hsqrt_le : Real.sqrt r₀ ≤ (-ρ) * η₃ / (16 * δ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (-ρ) * η₃ / (16 * δ))]
      exact Real.sqrt_le_sqrt hr₀_s
    calc 2 * δ * Real.sqrt r₀ / (-ρ)
        ≤ 2 * δ * ((-ρ) * η₃ / (16 * δ)) / (-ρ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hρ_pos.le
      _ = η₃ / 8 := by field_simp [hδ.ne', hρ.ne]; ring
  have hlip_zero : LipschitzOnWith L_unif (t12 0 ρ δ) (Icc 0 δ) := by
    refine (lipschitzOnWith_t12_zero hρ hδ).weaken ?_
    change 2 * δ * Real.exp (-ρ / δ) / (-ρ) ≤ 50 * δ * Real.exp (-ρ / δ) / (-ρ)
    exact div_le_div_of_nonneg_right (by linarith [mul_pos hδ (Real.exp_pos (-ρ / δ))]) hρ_pos.le
  refine ⟨r₀, η₃, η₁, L_unif, M₃₄, hr₀_pos, hη₃_mem, hη₃_le, hη₁_mem, hL_pos, hM_pos, hM_le,
    hprod, hLη, hMη, hr₀_d, hr₀_r, hr₀_1, hr₀_3, hsqrt_r₀, hlip34, ?_, hlip_zero, ?_⟩
  · intro μ₁ hμ₁_neg hμ₁_ge
    have hsqrt_le : Real.sqrt (-μ₁) ≤ δ / 4 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ δ / 4)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hbd2 : Real.sqrt (-μ₁) ≤ δ / 2 := hsqrt_le.trans (by linarith)
    refine ⟨lipschitzOnWith_t12_neg_uniform hμ₁_neg hδ hρ hbd2, ?_⟩
    have h1 := t12Neg_zero_le_bound hμ₁_neg hδ hρ hbd2
    have h2 : Real.sqrt (-μ₁) ≤ Real.sqrt r₀ := Real.sqrt_le_sqrt (by linarith)
    have h3 : 2 * δ * Real.sqrt (-μ₁) / (-ρ) ≤ 2 * δ * Real.sqrt r₀ / (-ρ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hρ_pos.le
    exact h1.trans (h3.trans hsqrt_r₀)
  · intro μ₁ hμ₁_pos hμ₁_le
    have hsqrt_d : Real.sqrt μ₁ ≤ δ / 4 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ δ / 4)]
      exact Real.sqrt_le_sqrt ((hμ₁_le.trans hr₀_d).trans_eq (by ring))
    have hsqrt_r : 4 * Real.sqrt μ₁ ≤ -ρ := by
      have h1 : Real.sqrt μ₁ ≤ (-ρ) / 4 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (-ρ) / 4)]
        exact Real.sqrt_le_sqrt ((hμ₁_le.trans hr₀_r).trans_eq (by ring))
      linarith
    exact ⟨hsqrt_d, hsqrt_r, lipschitzOnWith_t12_pos_uniform hμ₁_pos (hsqrt_d.trans (by linarith))
      hρ hsqrt_r⟩

end Papers.arxiv_2412_12298

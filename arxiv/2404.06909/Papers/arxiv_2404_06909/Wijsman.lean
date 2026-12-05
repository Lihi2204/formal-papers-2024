module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarna Bhattacharjee, S. M. Sunoj, Sabana
   Anwar, "On weighted failure rate, its means and associated quantile version",
   arXiv:2404.06909v1, https://arxiv.org/abs/2404.06909v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.Monotone.Monovary

/-!
# Wijsman's Inequality and Cross-Product Integral Identity

Formalization of Wijsman's ratio inequality (Wijsman 1985) for `arXiv:2404.06909v1` (2024-04-10),
its cross-product integral identity, its almost-everywhere constancy equality characterization, and
specializations to interval integrals on `0..x`, finite sums, and counting measure on countable
discrete sets.

## Main declarations

* `Papers.arxiv_2404_06909.integrable_wijsmanCrossProd`,
  `Papers.arxiv_2404_06909.two_mul_integral_mul_sub_eq_integral_prod`: cross-product integral
  identity on `SFinite` measure spaces.
* `Papers.arxiv_2404_06909.wijsman_mul_le_mul_of_ae_nonneg`,
  `Papers.arxiv_2404_06909.wijsman_div_le_div_of_ae_nonneg`,
  `Papers.arxiv_2404_06909.wijsman_mul_le_mul_of_monovaryOn`,
  `Papers.arxiv_2404_06909.wijsman_div_le_div_of_monovaryOn`,
  `Papers.arxiv_2404_06909.wijsman_mul_le_mul_of_monotoneOn`: general Wijsman inequalities.
* `Papers.arxiv_2404_06909.wijsman_mul_eq_iff_of_ae_nonneg`,
  `Papers.arxiv_2404_06909.wijsman_mul_eq_iff_of_monovaryOn`: equality characterization.
* `Papers.arxiv_2404_06909.intervalIntegral_wijsman_mul_le_mul_of_monotoneOn`,
  `Papers.arxiv_2404_06909.intervalIntegral_wijsman_div_le_div_of_monovaryOn`,
  `Papers.arxiv_2404_06909.intervalIntegral_wijsman_mul_eq_iff_of_monovaryOn`: `0..x` forms.
* `Papers.arxiv_2404_06909.two_mul_sum_mul_sub_eq_sum_sum`,
  `Papers.arxiv_2404_06909.wijsman_sum_mul_le_sum_mul_of_monovaryOn`,
  `Papers.arxiv_2404_06909.wijsman_sum_mul_eq_iff_of_monovaryOn`,
  `Papers.arxiv_2404_06909.count_wijsman_mul_le_mul_of_monovaryOn`: finite-sum & `count` forms.

## Source correspondence

* Lemma 2.1 in `main.tex` (`arXiv:2404.06909v1`,
  2024-04-10; Wijsman 1985).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2404_06909

/-! ### 1. Pointwise helpers and cross-product integral identity -/

section Pointwise

private lemma crossProd_eq_mul_sub_div {a₁ a₂ b₁ b₂ : ℝ} (ha : a₂ ≠ 0) (hb : b₂ ≠ 0) :
    a₁ * b₂ - a₂ * b₁ = a₂ * b₂ * (a₁ / a₂ - b₁ / b₂) := by field_simp

private lemma monovaryOn_prod_nonneg {α : Type*} {u v : α → ℝ} {s : Set α}
    (h : MonovaryOn u v s) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    0 ≤ (u x - u y) * (v x - v y) := by
  rcases lt_trichotomy (v x) (v y) with hlt | heq | hgt
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h hx hy hlt)) (sub_nonpos.mpr hlt.le)
  · simp [heq]
  · exact mul_nonneg (sub_nonneg.mpr (h hy hx hgt)) (sub_nonneg.mpr hgt.le)

private lemma crossProd_nonneg_of_monovaryOn {α : Type*} {f₁ f₂ g₁ g₂ : α → ℝ} {s : Set α}
    (h : MonovaryOn (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) s) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hfx : 0 < f₂ x) (hfy : 0 < f₂ y)
    (hgx : 0 < g₂ x) (hgy : 0 < g₂ y) :
    0 ≤ (f₁ x * f₂ y - f₂ x * f₁ y) * (g₁ x * g₂ y - g₂ x * g₁ y) := by
  rw [crossProd_eq_mul_sub_div hfx.ne' hfy.ne', crossProd_eq_mul_sub_div hgx.ne' hgy.ne']
  have huv := monovaryOn_prod_nonneg h hx hy
  have hden : 0 ≤ f₂ x * f₂ y * (g₂ x * g₂ y) := by positivity
  calc 0 ≤ (f₂ x * f₂ y * (g₂ x * g₂ y)) *
        ((f₁ x / f₂ x - f₁ y / f₂ y) * (g₁ x / g₂ x - g₁ y / g₂ y)) := mul_nonneg hden huv
    _ = _ := by ring

private lemma crossProd_nonpos_of_antivaryOn {α : Type*} {f₁ f₂ g₁ g₂ : α → ℝ} {s : Set α}
    (h : AntivaryOn (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) s) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hfx : 0 < f₂ x) (hfy : 0 < f₂ y)
    (hgx : 0 < g₂ x) (hgy : 0 < g₂ y) :
    (f₁ x * f₂ y - f₂ x * f₁ y) * (g₁ x * g₂ y - g₂ x * g₁ y) ≤ 0 := by
  have hmono : MonovaryOn (fun x ↦ f₁ x / f₂ x) (fun x ↦ (-g₁ x) / g₂ x) s := by
    intro a ha b hb hab; dsimp only at hab; rw [neg_div, neg_div, neg_lt_neg_iff] at hab
    exact h hb ha hab
  linarith [crossProd_nonneg_of_monovaryOn hmono hx hy hfx hfy hgx hgy]

end Pointwise

section MeasureSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ g₁ g₂ : α → ℝ} {s : Set α}

private lemma ae_prod_of_ae {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ z ∂(μ.prod μ), p z.1 ∧ p z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae hp).and (Measure.quasiMeasurePreserving_snd.ae hp)

/-- Product-space integrability of the Wijsman cross-product kernel. -/
theorem integrable_wijsmanCrossProd
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ) :
    Integrable (fun p : α × α ↦
      (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) * (g₁ p.1 * g₂ p.2 - g₂ p.1 * g₁ p.2))
      (μ.prod μ) := by
  have h_eq : (fun p : α × α ↦
        (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) * (g₁ p.1 * g₂ p.2 - g₂ p.1 * g₁ p.2)) =
      fun p ↦ ((f₁ p.1 * g₁ p.1) * (f₂ p.2 * g₂ p.2) - (f₁ p.1 * g₂ p.1) * (f₂ p.2 * g₁ p.2)) -
        (f₂ p.1 * g₁ p.1) * (f₁ p.2 * g₂ p.2) + (f₂ p.1 * g₂ p.1) * (f₁ p.2 * g₁ p.2) :=
    funext fun p ↦ by ring
  rw [h_eq]
  exact (((h₁₁.mul_prod h₂₂).sub (h₁₂.mul_prod h₂₁)).sub (h₂₁.mul_prod h₁₂)).add
    (h₂₂.mul_prod h₁₁)

/-- Cross-product integral identity on any `SFinite` measure space `(α, μ)`. -/
theorem two_mul_integral_mul_sub_eq_integral_prod [SFinite μ]
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ) :
    2 * ((∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) -
        (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ)) =
      ∫ p : α × α,
        (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) * (g₁ p.1 * g₂ p.2 - g₂ p.1 * g₁ p.2)
        ∂(μ.prod μ) := by
  let k₁ : α × α → ℝ := fun p ↦ (f₁ p.1 * g₁ p.1) * (f₂ p.2 * g₂ p.2)
  let k₂ : α × α → ℝ := fun p ↦ (f₁ p.1 * g₂ p.1) * (f₂ p.2 * g₁ p.2)
  let k₃ : α × α → ℝ := fun p ↦ (f₂ p.1 * g₁ p.1) * (f₁ p.2 * g₂ p.2)
  let k₄ : α × α → ℝ := fun p ↦ (f₂ p.1 * g₂ p.1) * (f₁ p.2 * g₁ p.2)
  have h_eq : (fun p : α × α ↦
        (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) * (g₁ p.1 * g₂ p.2 - g₂ p.1 * g₁ p.2)) =
      fun p ↦ ((k₁ p - k₂ p) - k₃ p) + k₄ p := funext fun p ↦ by dsimp only [k₁, k₂, k₃, k₄]; ring
  rw [h_eq]
  have i₁ : Integrable k₁ (μ.prod μ) := h₁₁.mul_prod h₂₂
  have i₂ : Integrable k₂ (μ.prod μ) := h₁₂.mul_prod h₂₁
  have i₃ : Integrable k₃ (μ.prod μ) := h₂₁.mul_prod h₁₂
  have i₄ : Integrable k₄ (μ.prod μ) := h₂₂.mul_prod h₁₁
  have i₁₂ : Integrable (fun p ↦ k₁ p - k₂ p) (μ.prod μ) := i₁.sub i₂
  have i₁₂₃ : Integrable (fun p ↦ (k₁ p - k₂ p) - k₃ p) (μ.prod μ) := i₁₂.sub i₃
  rw [integral_add i₁₂₃ i₄, integral_sub i₁₂ i₃, integral_sub i₁ i₂]
  have p₁ : ∫ p : α × α, k₁ p ∂(μ.prod μ) = (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) :=
    integral_prod_mul (fun x ↦ f₁ x * g₁ x) (fun x ↦ f₂ x * g₂ x)
  have p₂ : ∫ p : α × α, k₂ p ∂(μ.prod μ) = (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) :=
    integral_prod_mul (fun x ↦ f₁ x * g₂ x) (fun x ↦ f₂ x * g₁ x)
  have p₃ : ∫ p : α × α, k₃ p ∂(μ.prod μ) = (∫ x, f₂ x * g₁ x ∂μ) * (∫ x, f₁ x * g₂ x ∂μ) :=
    integral_prod_mul (fun x ↦ f₂ x * g₁ x) (fun x ↦ f₁ x * g₂ x)
  have p₄ : ∫ p : α × α, k₄ p ∂(μ.prod μ) = (∫ x, f₂ x * g₂ x ∂μ) * (∫ x, f₁ x * g₁ x ∂μ) :=
    integral_prod_mul (fun x ↦ f₂ x * g₂ x) (fun x ↦ f₁ x * g₁ x)
  rw [p₁, p₂, p₃, p₄]; ring

/-! ### 2. Wijsman's inequality on general measure spaces -/

private lemma ae_nonneg_of_monovaryOn
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (hmono : MonovaryOn (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) s) :
    ∀ᵐ p ∂(μ.prod μ),
      0 ≤ (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) * (g₁ p.1 * g₂ p.2 - g₂ p.1 * g₁ p.2) := by
  filter_upwards [ae_prod_of_ae hs, ae_prod_of_ae hf₂, ae_prod_of_ae hg₂] with p hp hf hg
  exact crossProd_nonneg_of_monovaryOn hmono hp.1 hp.2 hf.1 hf.2 hg.1 hg.2

private lemma ae_nonpos_of_antivaryOn
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (hanti : AntivaryOn (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) s) :
    ∀ᵐ p ∂(μ.prod μ),
      (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) * (g₁ p.1 * g₂ p.2 - g₂ p.1 * g₁ p.2) ≤ 0 := by
  filter_upwards [ae_prod_of_ae hs, ae_prod_of_ae hf₂, ae_prod_of_ae hg₂] with p hp hf hg
  exact crossProd_nonpos_of_antivaryOn hanti hp.1 hp.2 hf.1 hf.2 hg.1 hg.2

section SFinite

variable [SFinite μ]

/-- Division-free Wijsman inequality for `μ.prod μ`-a.e. nonnegative cross-product kernel. -/
theorem wijsman_mul_le_mul_of_ae_nonneg
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (h_nonneg : ∀ᵐ p ∂(μ.prod μ),
      0 ≤ (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) * (g₁ p.1 * g₂ p.2 - g₂ p.1 * g₁ p.2)) :
    (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) ≤
      (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) := by
  have hid := two_mul_integral_mul_sub_eq_integral_prod h₁₁ h₁₂ h₂₁ h₂₂
  linarith [integral_nonneg_of_ae h_nonneg]

/-- Division-free Wijsman inequality for `μ.prod μ`-a.e. nonpositive cross-product kernel. -/
theorem wijsman_mul_le_mul_of_ae_nonpos
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (h_nonpos : ∀ᵐ p ∂(μ.prod μ),
      (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) * (g₁ p.1 * g₂ p.2 - g₂ p.1 * g₁ p.2) ≤ 0) :
    (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) ≤
      (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) := by
  have hid := two_mul_integral_mul_sub_eq_integral_prod h₁₁ h₁₂ h₂₁ h₂₂
  linarith [integral_nonpos_of_ae h_nonpos]

/-- Ratio-form Wijsman inequality for `μ.prod μ`-a.e. nonnegative cross-product kernel. -/
theorem wijsman_div_le_div_of_ae_nonneg
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (h₁₂_pos : 0 < ∫ x, f₁ x * g₂ x ∂μ) (h₂₂_pos : 0 < ∫ x, f₂ x * g₂ x ∂μ)
    (h_nonneg : ∀ᵐ p ∂(μ.prod μ),
      0 ≤ (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) * (g₁ p.1 * g₂ p.2 - g₂ p.1 * g₁ p.2)) :
    (∫ x, f₂ x * g₁ x ∂μ) / (∫ x, f₂ x * g₂ x ∂μ) ≤
      (∫ x, f₁ x * g₁ x ∂μ) / (∫ x, f₁ x * g₂ x ∂μ) := by
  rw [div_le_div_iff₀ h₂₂_pos h₁₂_pos]
  linarith [wijsman_mul_le_mul_of_ae_nonneg h₁₁ h₁₂ h₂₁ h₂₂ h_nonneg]

/-- Ratio-form Wijsman inequality for `μ.prod μ`-a.e. nonpositive cross-product kernel. -/
theorem wijsman_div_le_div_of_ae_nonpos
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (h₁₂_pos : 0 < ∫ x, f₁ x * g₂ x ∂μ) (h₂₂_pos : 0 < ∫ x, f₂ x * g₂ x ∂μ)
    (h_nonpos : ∀ᵐ p ∂(μ.prod μ),
      (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) * (g₁ p.1 * g₂ p.2 - g₂ p.1 * g₁ p.2) ≤ 0) :
    (∫ x, f₁ x * g₁ x ∂μ) / (∫ x, f₁ x * g₂ x ∂μ) ≤
      (∫ x, f₂ x * g₁ x ∂μ) / (∫ x, f₂ x * g₂ x ∂μ) := by
  rw [div_le_div_iff₀ h₁₂_pos h₂₂_pos]
  linarith [wijsman_mul_le_mul_of_ae_nonpos h₁₁ h₁₂ h₂₁ h₂₂ h_nonpos]

/-- Division-free Wijsman inequality for `MonovaryOn` ratios on a full-measure set `s`. -/
theorem wijsman_mul_le_mul_of_monovaryOn
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (hmono : MonovaryOn (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) s) :
    (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) ≤
      (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) :=
  wijsman_mul_le_mul_of_ae_nonneg h₁₁ h₁₂ h₂₁ h₂₂ (ae_nonneg_of_monovaryOn hs hf₂ hg₂ hmono)

/-- Division-free Wijsman inequality for `AntivaryOn` ratios on a full-measure set `s`. -/
theorem wijsman_mul_le_mul_of_antivaryOn
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (hanti : AntivaryOn (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) s) :
    (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) ≤
      (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) :=
  wijsman_mul_le_mul_of_ae_nonpos h₁₁ h₁₂ h₂₁ h₂₂ (ae_nonpos_of_antivaryOn hs hf₂ hg₂ hanti)

/-- Ratio-form Wijsman inequality for `MonovaryOn` ratios on a full-measure set `s`. -/
theorem wijsman_div_le_div_of_monovaryOn
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (h₁₂_pos : 0 < ∫ x, f₁ x * g₂ x ∂μ) (h₂₂_pos : 0 < ∫ x, f₂ x * g₂ x ∂μ)
    (hmono : MonovaryOn (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) s) :
    (∫ x, f₂ x * g₁ x ∂μ) / (∫ x, f₂ x * g₂ x ∂μ) ≤
      (∫ x, f₁ x * g₁ x ∂μ) / (∫ x, f₁ x * g₂ x ∂μ) :=
  wijsman_div_le_div_of_ae_nonneg h₁₁ h₁₂ h₂₁ h₂₂ h₁₂_pos h₂₂_pos
    (ae_nonneg_of_monovaryOn hs hf₂ hg₂ hmono)

/-- Ratio-form Wijsman inequality for `AntivaryOn` ratios on a full-measure set `s`. -/
theorem wijsman_div_le_div_of_antivaryOn
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (h₁₂_pos : 0 < ∫ x, f₁ x * g₂ x ∂μ) (h₂₂_pos : 0 < ∫ x, f₂ x * g₂ x ∂μ)
    (hanti : AntivaryOn (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) s) :
    (∫ x, f₁ x * g₁ x ∂μ) / (∫ x, f₁ x * g₂ x ∂μ) ≤
      (∫ x, f₂ x * g₁ x ∂μ) / (∫ x, f₂ x * g₂ x ∂μ) :=
  wijsman_div_le_div_of_ae_nonpos h₁₁ h₁₂ h₂₁ h₂₂ h₁₂_pos h₂₂_pos
    (ae_nonpos_of_antivaryOn hs hf₂ hg₂ hanti)

/-- Division-free Wijsman inequality when both `f₁ / f₂` and `g₁ / g₂` are `MonotoneOn` `s`. -/
theorem wijsman_mul_le_mul_of_monotoneOn [LinearOrder α]
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (hf : MonotoneOn (fun x ↦ f₁ x / f₂ x) s) (hg : MonotoneOn (fun x ↦ g₁ x / g₂ x) s) :
    (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) ≤
      (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) :=
  wijsman_mul_le_mul_of_monovaryOn hs hf₂ hg₂ h₁₁ h₁₂ h₂₁ h₂₂ (hf.monovaryOn hg)

/-- Division-free Wijsman inequality when both `f₁ / f₂` and `g₁ / g₂` are `AntitoneOn` `s`. -/
theorem wijsman_mul_le_mul_of_antitoneOn [LinearOrder α]
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (hf : AntitoneOn (fun x ↦ f₁ x / f₂ x) s) (hg : AntitoneOn (fun x ↦ g₁ x / g₂ x) s) :
    (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) ≤
      (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) :=
  wijsman_mul_le_mul_of_monovaryOn hs hf₂ hg₂ h₁₁ h₁₂ h₂₁ h₂₂ (hf.monovaryOn hg)

/-- Division-free Wijsman inequality (`MonotoneOn` vs `AntitoneOn` on `s`). -/
theorem wijsman_mul_le_mul_of_monotoneOn_antitoneOn [LinearOrder α]
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (hf : MonotoneOn (fun x ↦ f₁ x / f₂ x) s) (hg : AntitoneOn (fun x ↦ g₁ x / g₂ x) s) :
    (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) ≤
      (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) :=
  wijsman_mul_le_mul_of_antivaryOn hs hf₂ hg₂ h₁₁ h₁₂ h₂₁ h₂₂ (hf.antivaryOn hg)

/-- Division-free Wijsman inequality (`AntitoneOn` vs `MonotoneOn` on `s`). -/
theorem wijsman_mul_le_mul_of_antitoneOn_monotoneOn [LinearOrder α]
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (hf : AntitoneOn (fun x ↦ f₁ x / f₂ x) s) (hg : MonotoneOn (fun x ↦ g₁ x / g₂ x) s) :
    (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) ≤
      (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) :=
  wijsman_mul_le_mul_of_antivaryOn hs hf₂ hg₂ h₁₁ h₁₂ h₂₁ h₂₂ (hf.antivaryOn hg)

end SFinite

/-! ### 3. Equality characterization on measure spaces -/

private lemma ae_const_or_ae_const_of_ae_prod_eq_zero {u v : α → ℝ}
    (h_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, u x = u y ∨ v x = v y) :
    (∃ c, u =ᵐ[μ] fun _ ↦ c) ∨ (∃ d, v =ᵐ[μ] fun _ ↦ d) := by
  by_cases hu : ∃ c, u =ᵐ[μ] fun _ ↦ c
  · exact Or.inl hu
  · refine Or.inr ?_
    have hμ : μ ≠ 0 := by
      rintro rfl; exact hu ⟨0, by rw [Filter.EventuallyEq, ae_zero]; exact Filter.eventually_bot⟩
    have : NeZero μ := ⟨hμ⟩
    obtain ⟨x₁, hx₁⟩ := h_ae.exists
    have h_not_const : ¬ ∀ᵐ y ∂μ, u x₁ = u y :=
      fun h_eq ↦ hu ⟨u x₁, h_eq.mono fun _ hy ↦ hy.symm⟩
    have h_exists_x₂ : ∃ x₂, u x₁ ≠ u x₂ ∧ (u x₁ = u x₂ ∨ v x₁ = v x₂) ∧
        (∀ᵐ z ∂μ, u x₂ = u z ∨ v x₂ = v z) := by
      by_contra h_none; apply h_not_const
      filter_upwards [hx₁.and h_ae] with y ⟨hy₁, hy₂⟩
      by_contra hne; exact h_none ⟨y, hne, hy₁, hy₂⟩
    obtain ⟨x₂, hne, hor, hx₂⟩ := h_exists_x₂
    have hv₁₂ : v x₁ = v x₂ := hor.resolve_left hne
    refine ⟨v x₁, ?_⟩
    filter_upwards [hx₁, hx₂] with z hz₁ hz₂
    by_cases hv : v x₁ = v z
    · exact hv.symm
    · exact (hne ((hz₁.resolve_right hv).trans (hz₂.resolve_right (hv₁₂ ▸ hv)).symm)).elim

private lemma wijsman_mul_eq_of_fst_div_ae_const (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x)
    (hc : ∃ c, (fun x ↦ f₁ x / f₂ x) =ᵐ[μ] fun _ ↦ c) :
    (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) =
      (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) := by
  obtain ⟨c, hc⟩ := hc
  have hf₁ : ∀ᵐ x ∂μ, f₁ x = c * f₂ x :=
    (hf₂.and hc).mono fun _ ⟨hpos, hdiv⟩ ↦ (div_eq_iff hpos.ne').mp hdiv
  have h₁₁ : ∫ x, f₁ x * g₁ x ∂μ = c * ∫ x, f₂ x * g₁ x ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hf₁.mono fun x hx ↦ by dsimp only; rw [hx, mul_assoc])
  have h₁₂ : ∫ x, f₁ x * g₂ x ∂μ = c * ∫ x, f₂ x * g₂ x ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hf₁.mono fun x hx ↦ by dsimp only; rw [hx, mul_assoc])
  rw [h₁₁, h₁₂]; ring

private lemma wijsman_mul_eq_of_div_ae_const
    (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (hconst : (∃ c, (fun x ↦ f₁ x / f₂ x) =ᵐ[μ] fun _ ↦ c) ∨
      (∃ d, (fun x ↦ g₁ x / g₂ x) =ᵐ[μ] fun _ ↦ d)) :
    (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) =
      (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) := by
  rcases hconst with hc | hd
  · exact wijsman_mul_eq_of_fst_div_ae_const hf₂ hc
  · have hswap := wijsman_mul_eq_of_fst_div_ae_const (g₁ := f₁) (g₂ := f₂) hg₂ hd
    simp_rw [mul_comm (g₁ _) _, mul_comm (g₂ _) _] at hswap
    linarith

private lemma div_ae_const_of_ae_prod_kernel_eq_zero [SFinite μ]
    (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h_zero : ∀ᵐ p ∂(μ.prod μ),
      (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) * (g₁ p.1 * g₂ p.2 - g₂ p.1 * g₁ p.2) = 0) :
    (∃ c, (fun x ↦ f₁ x / f₂ x) =ᵐ[μ] fun _ ↦ c) ∨
      (∃ d, (fun x ↦ g₁ x / g₂ x) =ᵐ[μ] fun _ ↦ d) := by
  have h_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, f₁ x / f₂ x = f₁ y / f₂ y ∨ g₁ x / g₂ x = g₁ y / g₂ y := by
    filter_upwards [Measure.ae_ae_of_ae_prod h_zero, hf₂, hg₂] with x hx hfx hgx
    filter_upwards [hx, hf₂, hg₂] with y hy hfy hgy
    rw [crossProd_eq_mul_sub_div hfx.ne' hfy.ne', crossProd_eq_mul_sub_div hgx.ne' hgy.ne'] at hy
    have hmul : (f₂ x * f₂ y * (g₂ x * g₂ y)) *
        ((f₁ x / f₂ x - f₁ y / f₂ y) * (g₁ x / g₂ x - g₁ y / g₂ y)) = 0 := by
      linear_combination hy
    have hden : f₂ x * f₂ y * (g₂ x * g₂ y) ≠ 0 := by positivity
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hden) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  exact ae_const_or_ae_const_of_ae_prod_eq_zero h_ae

section SFiniteEq

variable [SFinite μ]

/-- Equality characterization for `μ.prod μ`-a.e. nonnegative cross-product kernel. -/
theorem wijsman_mul_eq_iff_of_ae_nonneg (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (h_nonneg : ∀ᵐ p ∂(μ.prod μ),
      0 ≤ (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) * (g₁ p.1 * g₂ p.2 - g₂ p.1 * g₁ p.2)) :
    (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) =
      (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) ↔
      (∃ c, (fun x ↦ f₁ x / f₂ x) =ᵐ[μ] fun _ ↦ c) ∨
        (∃ d, (fun x ↦ g₁ x / g₂ x) =ᵐ[μ] fun _ ↦ d) := by
  refine ⟨fun heq ↦ ?_, wijsman_mul_eq_of_div_ae_const hf₂ hg₂⟩
  have hid := two_mul_integral_mul_sub_eq_integral_prod h₁₁ h₁₂ h₂₁ h₂₂
  rw [heq, sub_self, mul_zero] at hid
  exact div_ae_const_of_ae_prod_kernel_eq_zero hf₂ hg₂
    ((integral_eq_zero_iff_of_nonneg_ae h_nonneg
      (integrable_wijsmanCrossProd h₁₁ h₁₂ h₂₁ h₂₂)).mp hid.symm)

/-- Equality characterization for `μ.prod μ`-a.e. nonpositive cross-product kernel. -/
theorem wijsman_mul_eq_iff_of_ae_nonpos (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (h_nonpos : ∀ᵐ p ∂(μ.prod μ),
      (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) * (g₁ p.1 * g₂ p.2 - g₂ p.1 * g₁ p.2) ≤ 0) :
    (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) =
      (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) ↔
      (∃ c, (fun x ↦ f₁ x / f₂ x) =ᵐ[μ] fun _ ↦ c) ∨
        (∃ d, (fun x ↦ g₁ x / g₂ x) =ᵐ[μ] fun _ ↦ d) := by
  have h_nn : ∀ᵐ p ∂(μ.prod μ), 0 ≤ (f₁ p.1 * f₂ p.2 - f₂ p.1 * f₁ p.2) *
      ((-g₁ p.1) * g₂ p.2 - g₂ p.1 * (-g₁ p.2)) := h_nonpos.mono fun _ _ ↦ by linarith
  have heq := wijsman_mul_eq_iff_of_ae_nonneg (g₁ := fun x ↦ -g₁ x) hf₂ hg₂
    (by simpa [mul_neg] using h₁₁.neg) h₁₂ (by simpa [mul_neg] using h₂₁.neg) h₂₂ h_nn
  simp only [mul_neg, integral_neg, neg_mul, neg_inj, neg_div] at heq
  refine heq.trans (or_congr Iff.rfl ⟨fun ⟨d, hd⟩ ↦ ⟨-d, hd.mono fun _ hx ↦ by linarith⟩,
    fun ⟨d, hd⟩ ↦ ⟨-d, hd.mono fun _ hx ↦ by linarith⟩⟩)

/-- Equality characterization in Wijsman's inequality for `MonovaryOn` ratios on `s`. -/
theorem wijsman_mul_eq_iff_of_monovaryOn
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (hmono : MonovaryOn (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) s) :
    (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) =
      (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) ↔
      (∃ c, (fun x ↦ f₁ x / f₂ x) =ᵐ[μ] fun _ ↦ c) ∨
        (∃ d, (fun x ↦ g₁ x / g₂ x) =ᵐ[μ] fun _ ↦ d) :=
  wijsman_mul_eq_iff_of_ae_nonneg hf₂ hg₂ h₁₁ h₁₂ h₂₁ h₂₂
    (ae_nonneg_of_monovaryOn hs hf₂ hg₂ hmono)

/-- Equality characterization in Wijsman's inequality for `AntivaryOn` ratios on `s`. -/
theorem wijsman_mul_eq_iff_of_antivaryOn
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (hanti : AntivaryOn (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) s) :
    (∫ x, f₁ x * g₁ x ∂μ) * (∫ x, f₂ x * g₂ x ∂μ) =
      (∫ x, f₁ x * g₂ x ∂μ) * (∫ x, f₂ x * g₁ x ∂μ) ↔
      (∃ c, (fun x ↦ f₁ x / f₂ x) =ᵐ[μ] fun _ ↦ c) ∨
        (∃ d, (fun x ↦ g₁ x / g₂ x) =ᵐ[μ] fun _ ↦ d) :=
  wijsman_mul_eq_iff_of_ae_nonpos hf₂ hg₂ h₁₁ h₁₂ h₂₁ h₂₂
    (ae_nonpos_of_antivaryOn hs hf₂ hg₂ hanti)

/-- Ratio-form equality characterization for `MonovaryOn` ratios on `s`. -/
theorem wijsman_div_eq_iff_of_monovaryOn
    (hs : ∀ᵐ x ∂μ, x ∈ s) (hf₂ : ∀ᵐ x ∂μ, 0 < f₂ x) (hg₂ : ∀ᵐ x ∂μ, 0 < g₂ x)
    (h₁₁ : Integrable (fun x ↦ f₁ x * g₁ x) μ) (h₁₂ : Integrable (fun x ↦ f₁ x * g₂ x) μ)
    (h₂₁ : Integrable (fun x ↦ f₂ x * g₁ x) μ) (h₂₂ : Integrable (fun x ↦ f₂ x * g₂ x) μ)
    (h₁₂_pos : 0 < ∫ x, f₁ x * g₂ x ∂μ) (h₂₂_pos : 0 < ∫ x, f₂ x * g₂ x ∂μ)
    (hmono : MonovaryOn (fun x ↦ f₁ x / f₂ x) (fun x ↦ g₁ x / g₂ x) s) :
    (∫ x, f₁ x * g₁ x ∂μ) / (∫ x, f₁ x * g₂ x ∂μ) =
      (∫ x, f₂ x * g₁ x ∂μ) / (∫ x, f₂ x * g₂ x ∂μ) ↔
      (∃ c, (fun x ↦ f₁ x / f₂ x) =ᵐ[μ] fun _ ↦ c) ∨
        (∃ d, (fun x ↦ g₁ x / g₂ x) =ᵐ[μ] fun _ ↦ d) := by
  rw [div_eq_div_iff h₁₂_pos.ne' h₂₂_pos.ne', mul_comm (∫ x, f₂ x * g₁ x ∂μ)]
  exact wijsman_mul_eq_iff_of_monovaryOn hs hf₂ hg₂ h₁₁ h₁₂ h₂₁ h₂₂ hmono

end SFiniteEq

end MeasureSpace

/-! ### 4. Interval-integral specializations on `0..x` -/

section IntervalIntegral

variable {x : ℝ} {f₁ f₂ g₁ g₂ : ℝ → ℝ}

/-- Division-free Wijsman inequality for interval integrals on `0..x` under `MonovaryOn`. -/
theorem intervalIntegral_wijsman_mul_le_mul_of_monovaryOn (hx : 0 ≤ x)
    (hf₂ : ∀ u ∈ Ioc 0 x, 0 < f₂ u) (hg₂ : ∀ u ∈ Ioc 0 x, 0 < g₂ u)
    (h₁₁ : IntervalIntegrable (fun u ↦ f₁ u * g₁ u) volume 0 x)
    (h₁₂ : IntervalIntegrable (fun u ↦ f₁ u * g₂ u) volume 0 x)
    (h₂₁ : IntervalIntegrable (fun u ↦ f₂ u * g₁ u) volume 0 x)
    (h₂₂ : IntervalIntegrable (fun u ↦ f₂ u * g₂ u) volume 0 x)
    (hmono : MonovaryOn (fun u ↦ f₁ u / f₂ u) (fun u ↦ g₁ u / g₂ u) (Ioc 0 x)) :
    (∫ u in (0 : ℝ)..x, f₁ u * g₂ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₁ u) ≤
      (∫ u in (0 : ℝ)..x, f₁ u * g₁ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₂ u) := by
  simp_rw [intervalIntegral.integral_of_le hx]
  exact wijsman_mul_le_mul_of_monovaryOn (ae_restrict_mem measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono hf₂)
    ((ae_restrict_mem measurableSet_Ioc).mono hg₂) h₁₁.1 h₁₂.1 h₂₁.1 h₂₂.1 hmono

/-- Division-free Wijsman inequality for interval integrals on `0..x` under `AntivaryOn`. -/
theorem intervalIntegral_wijsman_mul_le_mul_of_antivaryOn (hx : 0 ≤ x)
    (hf₂ : ∀ u ∈ Ioc 0 x, 0 < f₂ u) (hg₂ : ∀ u ∈ Ioc 0 x, 0 < g₂ u)
    (h₁₁ : IntervalIntegrable (fun u ↦ f₁ u * g₁ u) volume 0 x)
    (h₁₂ : IntervalIntegrable (fun u ↦ f₁ u * g₂ u) volume 0 x)
    (h₂₁ : IntervalIntegrable (fun u ↦ f₂ u * g₁ u) volume 0 x)
    (h₂₂ : IntervalIntegrable (fun u ↦ f₂ u * g₂ u) volume 0 x)
    (hanti : AntivaryOn (fun u ↦ f₁ u / f₂ u) (fun u ↦ g₁ u / g₂ u) (Ioc 0 x)) :
    (∫ u in (0 : ℝ)..x, f₁ u * g₁ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₂ u) ≤
      (∫ u in (0 : ℝ)..x, f₁ u * g₂ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₁ u) := by
  simp_rw [intervalIntegral.integral_of_le hx]
  exact wijsman_mul_le_mul_of_antivaryOn (ae_restrict_mem measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono hf₂)
    ((ae_restrict_mem measurableSet_Ioc).mono hg₂) h₁₁.1 h₁₂.1 h₂₁.1 h₂₂.1 hanti

/-- Ratio-form Wijsman inequality for interval integrals on `0..x` under `MonovaryOn`. -/
theorem intervalIntegral_wijsman_div_le_div_of_monovaryOn (hx : 0 ≤ x)
    (hf₂ : ∀ u ∈ Ioc 0 x, 0 < f₂ u) (hg₂ : ∀ u ∈ Ioc 0 x, 0 < g₂ u)
    (h₁₁ : IntervalIntegrable (fun u ↦ f₁ u * g₁ u) volume 0 x)
    (h₁₂ : IntervalIntegrable (fun u ↦ f₁ u * g₂ u) volume 0 x)
    (h₂₁ : IntervalIntegrable (fun u ↦ f₂ u * g₁ u) volume 0 x)
    (h₂₂ : IntervalIntegrable (fun u ↦ f₂ u * g₂ u) volume 0 x)
    (h₁₂_pos : 0 < ∫ u in (0 : ℝ)..x, f₁ u * g₂ u)
    (h₂₂_pos : 0 < ∫ u in (0 : ℝ)..x, f₂ u * g₂ u)
    (hmono : MonovaryOn (fun u ↦ f₁ u / f₂ u) (fun u ↦ g₁ u / g₂ u) (Ioc 0 x)) :
    (∫ u in (0 : ℝ)..x, f₂ u * g₁ u) / (∫ u in (0 : ℝ)..x, f₂ u * g₂ u) ≤
      (∫ u in (0 : ℝ)..x, f₁ u * g₁ u) / (∫ u in (0 : ℝ)..x, f₁ u * g₂ u) := by
  rw [div_le_div_iff₀ h₂₂_pos h₁₂_pos]
  linarith [intervalIntegral_wijsman_mul_le_mul_of_monovaryOn hx hf₂ hg₂ h₁₁ h₁₂ h₂₁ h₂₂ hmono]

/-- Ratio-form Wijsman inequality for interval integrals on `0..x` under `AntivaryOn`. -/
theorem intervalIntegral_wijsman_div_le_div_of_antivaryOn (hx : 0 ≤ x)
    (hf₂ : ∀ u ∈ Ioc 0 x, 0 < f₂ u) (hg₂ : ∀ u ∈ Ioc 0 x, 0 < g₂ u)
    (h₁₁ : IntervalIntegrable (fun u ↦ f₁ u * g₁ u) volume 0 x)
    (h₁₂ : IntervalIntegrable (fun u ↦ f₁ u * g₂ u) volume 0 x)
    (h₂₁ : IntervalIntegrable (fun u ↦ f₂ u * g₁ u) volume 0 x)
    (h₂₂ : IntervalIntegrable (fun u ↦ f₂ u * g₂ u) volume 0 x)
    (h₁₂_pos : 0 < ∫ u in (0 : ℝ)..x, f₁ u * g₂ u)
    (h₂₂_pos : 0 < ∫ u in (0 : ℝ)..x, f₂ u * g₂ u)
    (hanti : AntivaryOn (fun u ↦ f₁ u / f₂ u) (fun u ↦ g₁ u / g₂ u) (Ioc 0 x)) :
    (∫ u in (0 : ℝ)..x, f₁ u * g₁ u) / (∫ u in (0 : ℝ)..x, f₁ u * g₂ u) ≤
      (∫ u in (0 : ℝ)..x, f₂ u * g₁ u) / (∫ u in (0 : ℝ)..x, f₂ u * g₂ u) := by
  rw [div_le_div_iff₀ h₁₂_pos h₂₂_pos]
  linarith [intervalIntegral_wijsman_mul_le_mul_of_antivaryOn hx hf₂ hg₂ h₁₁ h₁₂ h₂₁ h₂₂ hanti]

/-- Division-free interval-integral Wijsman inequality when both ratios are `MonotoneOn`. -/
theorem intervalIntegral_wijsman_mul_le_mul_of_monotoneOn (hx : 0 ≤ x)
    (hf₂ : ∀ u ∈ Ioc 0 x, 0 < f₂ u) (hg₂ : ∀ u ∈ Ioc 0 x, 0 < g₂ u)
    (h₁₁ : IntervalIntegrable (fun u ↦ f₁ u * g₁ u) volume 0 x)
    (h₁₂ : IntervalIntegrable (fun u ↦ f₁ u * g₂ u) volume 0 x)
    (h₂₁ : IntervalIntegrable (fun u ↦ f₂ u * g₁ u) volume 0 x)
    (h₂₂ : IntervalIntegrable (fun u ↦ f₂ u * g₂ u) volume 0 x)
    (hf : MonotoneOn (fun u ↦ f₁ u / f₂ u) (Ioc 0 x))
    (hg : MonotoneOn (fun u ↦ g₁ u / g₂ u) (Ioc 0 x)) :
    (∫ u in (0 : ℝ)..x, f₁ u * g₂ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₁ u) ≤
      (∫ u in (0 : ℝ)..x, f₁ u * g₁ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₂ u) :=
  intervalIntegral_wijsman_mul_le_mul_of_monovaryOn hx hf₂ hg₂ h₁₁ h₁₂ h₂₁ h₂₂ (hf.monovaryOn hg)

/-- Division-free interval-integral Wijsman inequality when both ratios are `AntitoneOn`. -/
theorem intervalIntegral_wijsman_mul_le_mul_of_antitoneOn (hx : 0 ≤ x)
    (hf₂ : ∀ u ∈ Ioc 0 x, 0 < f₂ u) (hg₂ : ∀ u ∈ Ioc 0 x, 0 < g₂ u)
    (h₁₁ : IntervalIntegrable (fun u ↦ f₁ u * g₁ u) volume 0 x)
    (h₁₂ : IntervalIntegrable (fun u ↦ f₁ u * g₂ u) volume 0 x)
    (h₂₁ : IntervalIntegrable (fun u ↦ f₂ u * g₁ u) volume 0 x)
    (h₂₂ : IntervalIntegrable (fun u ↦ f₂ u * g₂ u) volume 0 x)
    (hf : AntitoneOn (fun u ↦ f₁ u / f₂ u) (Ioc 0 x))
    (hg : AntitoneOn (fun u ↦ g₁ u / g₂ u) (Ioc 0 x)) :
    (∫ u in (0 : ℝ)..x, f₁ u * g₂ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₁ u) ≤
      (∫ u in (0 : ℝ)..x, f₁ u * g₁ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₂ u) :=
  intervalIntegral_wijsman_mul_le_mul_of_monovaryOn hx hf₂ hg₂ h₁₁ h₁₂ h₂₁ h₂₂ (hf.monovaryOn hg)

/-- Division-free interval-integral Wijsman inequality (`MonotoneOn` vs `AntitoneOn`). -/
theorem intervalIntegral_wijsman_mul_le_mul_of_monotoneOn_antitoneOn (hx : 0 ≤ x)
    (hf₂ : ∀ u ∈ Ioc 0 x, 0 < f₂ u) (hg₂ : ∀ u ∈ Ioc 0 x, 0 < g₂ u)
    (h₁₁ : IntervalIntegrable (fun u ↦ f₁ u * g₁ u) volume 0 x)
    (h₁₂ : IntervalIntegrable (fun u ↦ f₁ u * g₂ u) volume 0 x)
    (h₂₁ : IntervalIntegrable (fun u ↦ f₂ u * g₁ u) volume 0 x)
    (h₂₂ : IntervalIntegrable (fun u ↦ f₂ u * g₂ u) volume 0 x)
    (hf : MonotoneOn (fun u ↦ f₁ u / f₂ u) (Ioc 0 x))
    (hg : AntitoneOn (fun u ↦ g₁ u / g₂ u) (Ioc 0 x)) :
    (∫ u in (0 : ℝ)..x, f₁ u * g₁ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₂ u) ≤
      (∫ u in (0 : ℝ)..x, f₁ u * g₂ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₁ u) :=
  intervalIntegral_wijsman_mul_le_mul_of_antivaryOn hx hf₂ hg₂ h₁₁ h₁₂ h₂₁ h₂₂ (hf.antivaryOn hg)

/-- Division-free interval-integral Wijsman inequality (`AntitoneOn` vs `MonotoneOn`). -/
theorem intervalIntegral_wijsman_mul_le_mul_of_antitoneOn_monotoneOn (hx : 0 ≤ x)
    (hf₂ : ∀ u ∈ Ioc 0 x, 0 < f₂ u) (hg₂ : ∀ u ∈ Ioc 0 x, 0 < g₂ u)
    (h₁₁ : IntervalIntegrable (fun u ↦ f₁ u * g₁ u) volume 0 x)
    (h₁₂ : IntervalIntegrable (fun u ↦ f₁ u * g₂ u) volume 0 x)
    (h₂₁ : IntervalIntegrable (fun u ↦ f₂ u * g₁ u) volume 0 x)
    (h₂₂ : IntervalIntegrable (fun u ↦ f₂ u * g₂ u) volume 0 x)
    (hf : AntitoneOn (fun u ↦ f₁ u / f₂ u) (Ioc 0 x))
    (hg : MonotoneOn (fun u ↦ g₁ u / g₂ u) (Ioc 0 x)) :
    (∫ u in (0 : ℝ)..x, f₁ u * g₁ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₂ u) ≤
      (∫ u in (0 : ℝ)..x, f₁ u * g₂ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₁ u) :=
  intervalIntegral_wijsman_mul_le_mul_of_antivaryOn hx hf₂ hg₂ h₁₁ h₁₂ h₂₁ h₂₂ (hf.antivaryOn hg)

/-- Equality characterization for interval integrals on `0..x` under `MonovaryOn`. -/
theorem intervalIntegral_wijsman_mul_eq_iff_of_monovaryOn (hx : 0 ≤ x)
    (hf₂ : ∀ u ∈ Ioc 0 x, 0 < f₂ u) (hg₂ : ∀ u ∈ Ioc 0 x, 0 < g₂ u)
    (h₁₁ : IntervalIntegrable (fun u ↦ f₁ u * g₁ u) volume 0 x)
    (h₁₂ : IntervalIntegrable (fun u ↦ f₁ u * g₂ u) volume 0 x)
    (h₂₁ : IntervalIntegrable (fun u ↦ f₂ u * g₁ u) volume 0 x)
    (h₂₂ : IntervalIntegrable (fun u ↦ f₂ u * g₂ u) volume 0 x)
    (hmono : MonovaryOn (fun u ↦ f₁ u / f₂ u) (fun u ↦ g₁ u / g₂ u) (Ioc 0 x)) :
    (∫ u in (0 : ℝ)..x, f₁ u * g₁ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₂ u) =
      (∫ u in (0 : ℝ)..x, f₁ u * g₂ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₁ u) ↔
      (∃ c, (fun u ↦ f₁ u / f₂ u) =ᵐ[volume.restrict (Ioc 0 x)] fun _ ↦ c) ∨
        (∃ d, (fun u ↦ g₁ u / g₂ u) =ᵐ[volume.restrict (Ioc 0 x)] fun _ ↦ d) := by
  simp_rw [intervalIntegral.integral_of_le hx]
  exact wijsman_mul_eq_iff_of_monovaryOn (ae_restrict_mem measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono hf₂)
    ((ae_restrict_mem measurableSet_Ioc).mono hg₂) h₁₁.1 h₁₂.1 h₂₁.1 h₂₂.1 hmono

/-- Equality characterization for interval integrals on `0..x` under `AntivaryOn`. -/
theorem intervalIntegral_wijsman_mul_eq_iff_of_antivaryOn (hx : 0 ≤ x)
    (hf₂ : ∀ u ∈ Ioc 0 x, 0 < f₂ u) (hg₂ : ∀ u ∈ Ioc 0 x, 0 < g₂ u)
    (h₁₁ : IntervalIntegrable (fun u ↦ f₁ u * g₁ u) volume 0 x)
    (h₁₂ : IntervalIntegrable (fun u ↦ f₁ u * g₂ u) volume 0 x)
    (h₂₁ : IntervalIntegrable (fun u ↦ f₂ u * g₁ u) volume 0 x)
    (h₂₂ : IntervalIntegrable (fun u ↦ f₂ u * g₂ u) volume 0 x)
    (hanti : AntivaryOn (fun u ↦ f₁ u / f₂ u) (fun u ↦ g₁ u / g₂ u) (Ioc 0 x)) :
    (∫ u in (0 : ℝ)..x, f₁ u * g₁ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₂ u) =
      (∫ u in (0 : ℝ)..x, f₁ u * g₂ u) * (∫ u in (0 : ℝ)..x, f₂ u * g₁ u) ↔
      (∃ c, (fun u ↦ f₁ u / f₂ u) =ᵐ[volume.restrict (Ioc 0 x)] fun _ ↦ c) ∨
        (∃ d, (fun u ↦ g₁ u / g₂ u) =ᵐ[volume.restrict (Ioc 0 x)] fun _ ↦ d) := by
  simp_rw [intervalIntegral.integral_of_le hx]
  exact wijsman_mul_eq_iff_of_antivaryOn (ae_restrict_mem measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono hf₂)
    ((ae_restrict_mem measurableSet_Ioc).mono hg₂) h₁₁.1 h₁₂.1 h₂₁.1 h₂₂.1 hanti

end IntervalIntegral

/-! ### 5. Finite-sum and counting-measure versions -/

section FinsetAndCount

variable {ι : Type*} {s : Finset ι} {f₁ f₂ g₁ g₂ : ι → ℝ}

/-- Cross-product double-sum identity for finite sums over `s : Finset ι`. -/
theorem two_mul_sum_mul_sub_eq_sum_sum (s : Finset ι) (f₁ f₂ g₁ g₂ : ι → ℝ) :
    2 * ((∑ i ∈ s, f₁ i * g₁ i) * (∑ i ∈ s, f₂ i * g₂ i) -
        (∑ i ∈ s, f₁ i * g₂ i) * (∑ i ∈ s, f₂ i * g₁ i)) =
      ∑ i ∈ s, ∑ j ∈ s, (f₁ i * f₂ j - f₂ i * f₁ j) * (g₁ i * g₂ j - g₂ i * g₁ j) := by
  have h_eq : (∑ i ∈ s, ∑ j ∈ s, (f₁ i * f₂ j - f₂ i * f₁ j) * (g₁ i * g₂ j - g₂ i * g₁ j)) =
      ∑ i ∈ s, ∑ j ∈ s, ((f₁ i * g₁ i) * (f₂ j * g₂ j) - (f₁ i * g₂ i) * (f₂ j * g₁ j) -
        (f₂ i * g₁ i) * (f₁ j * g₂ j) + (f₂ i * g₂ i) * (f₁ j * g₁ j)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h_eq]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]; ring

/-- Finite-sum division-free Wijsman inequality for `MonovaryOn` ratios on `s`. -/
theorem wijsman_sum_mul_le_sum_mul_of_monovaryOn
    (hf₂ : ∀ i ∈ s, 0 < f₂ i) (hg₂ : ∀ i ∈ s, 0 < g₂ i)
    (hmono : MonovaryOn (fun i ↦ f₁ i / f₂ i) (fun i ↦ g₁ i / g₂ i) (s : Set ι)) :
    (∑ i ∈ s, f₁ i * g₂ i) * (∑ i ∈ s, f₂ i * g₁ i) ≤
      (∑ i ∈ s, f₁ i * g₁ i) * (∑ i ∈ s, f₂ i * g₂ i) := by
  have hid := two_mul_sum_mul_sub_eq_sum_sum s f₁ f₂ g₁ g₂
  have h_nn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f₁ i * f₂ j - f₂ i * f₁ j) * (g₁ i * g₂ j - g₂ i * g₁ j) :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
      crossProd_nonneg_of_monovaryOn hmono hi hj (hf₂ i hi) (hf₂ j hj) (hg₂ i hi) (hg₂ j hj)
  linarith

/-- Finite-sum division-free Wijsman inequality for `AntivaryOn` ratios on `s`. -/
theorem wijsman_sum_mul_le_sum_mul_of_antivaryOn
    (hf₂ : ∀ i ∈ s, 0 < f₂ i) (hg₂ : ∀ i ∈ s, 0 < g₂ i)
    (hanti : AntivaryOn (fun i ↦ f₁ i / f₂ i) (fun i ↦ g₁ i / g₂ i) (s : Set ι)) :
    (∑ i ∈ s, f₁ i * g₁ i) * (∑ i ∈ s, f₂ i * g₂ i) ≤
      (∑ i ∈ s, f₁ i * g₂ i) * (∑ i ∈ s, f₂ i * g₁ i) := by
  have hid := two_mul_sum_mul_sub_eq_sum_sum s f₁ f₂ g₁ g₂
  have h_np : ∑ i ∈ s, ∑ j ∈ s, (f₁ i * f₂ j - f₂ i * f₁ j) * (g₁ i * g₂ j - g₂ i * g₁ j) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ Finset.sum_nonpos fun j hj ↦
      crossProd_nonpos_of_antivaryOn hanti hi hj (hf₂ i hi) (hf₂ j hj) (hg₂ i hi) (hg₂ j hj)
  linarith

/-- Finite-sum ratio-form Wijsman inequality for `MonovaryOn` ratios on `s`. -/
theorem wijsman_sum_div_le_sum_div_of_monovaryOn
    (hf₂ : ∀ i ∈ s, 0 < f₂ i) (hg₂ : ∀ i ∈ s, 0 < g₂ i)
    (h₁₂_pos : 0 < ∑ i ∈ s, f₁ i * g₂ i) (h₂₂_pos : 0 < ∑ i ∈ s, f₂ i * g₂ i)
    (hmono : MonovaryOn (fun i ↦ f₁ i / f₂ i) (fun i ↦ g₁ i / g₂ i) (s : Set ι)) :
    (∑ i ∈ s, f₂ i * g₁ i) / (∑ i ∈ s, f₂ i * g₂ i) ≤
      (∑ i ∈ s, f₁ i * g₁ i) / (∑ i ∈ s, f₁ i * g₂ i) := by
  rw [div_le_div_iff₀ h₂₂_pos h₁₂_pos]
  linarith [wijsman_sum_mul_le_sum_mul_of_monovaryOn hf₂ hg₂ hmono]

/-- Finite-sum ratio-form Wijsman inequality for `AntivaryOn` ratios on `s`. -/
theorem wijsman_sum_div_le_sum_div_of_antivaryOn
    (hf₂ : ∀ i ∈ s, 0 < f₂ i) (hg₂ : ∀ i ∈ s, 0 < g₂ i)
    (h₁₂_pos : 0 < ∑ i ∈ s, f₁ i * g₂ i) (h₂₂_pos : 0 < ∑ i ∈ s, f₂ i * g₂ i)
    (hanti : AntivaryOn (fun i ↦ f₁ i / f₂ i) (fun i ↦ g₁ i / g₂ i) (s : Set ι)) :
    (∑ i ∈ s, f₁ i * g₁ i) / (∑ i ∈ s, f₁ i * g₂ i) ≤
      (∑ i ∈ s, f₂ i * g₁ i) / (∑ i ∈ s, f₂ i * g₂ i) := by
  rw [div_le_div_iff₀ h₁₂_pos h₂₂_pos]
  linarith [wijsman_sum_mul_le_sum_mul_of_antivaryOn hf₂ hg₂ hanti]

/-- Finite-sum Wijsman inequality when both `f₁ / f₂` and `g₁ / g₂` are `MonotoneOn` `s`. -/
theorem wijsman_sum_mul_le_sum_mul_of_monotoneOn [LinearOrder ι]
    (hf₂ : ∀ i ∈ s, 0 < f₂ i) (hg₂ : ∀ i ∈ s, 0 < g₂ i)
    (hf : MonotoneOn (fun i ↦ f₁ i / f₂ i) (s : Set ι))
    (hg : MonotoneOn (fun i ↦ g₁ i / g₂ i) (s : Set ι)) :
    (∑ i ∈ s, f₁ i * g₂ i) * (∑ i ∈ s, f₂ i * g₁ i) ≤
      (∑ i ∈ s, f₁ i * g₁ i) * (∑ i ∈ s, f₂ i * g₂ i) :=
  wijsman_sum_mul_le_sum_mul_of_monovaryOn hf₂ hg₂ (hf.monovaryOn hg)

/-- Finite-sum Wijsman inequality (`MonotoneOn` vs `AntitoneOn` on `s`). -/
theorem wijsman_sum_mul_le_sum_mul_of_monotoneOn_antitoneOn [LinearOrder ι]
    (hf₂ : ∀ i ∈ s, 0 < f₂ i) (hg₂ : ∀ i ∈ s, 0 < g₂ i)
    (hf : MonotoneOn (fun i ↦ f₁ i / f₂ i) (s : Set ι))
    (hg : AntitoneOn (fun i ↦ g₁ i / g₂ i) (s : Set ι)) :
    (∑ i ∈ s, f₁ i * g₁ i) * (∑ i ∈ s, f₂ i * g₂ i) ≤
      (∑ i ∈ s, f₁ i * g₂ i) * (∑ i ∈ s, f₂ i * g₁ i) :=
  wijsman_sum_mul_le_sum_mul_of_antivaryOn hf₂ hg₂ (hf.antivaryOn hg)

private lemma wijsman_sum_mul_eq_of_fst_div_const
    (hf₂ : ∀ i ∈ s, 0 < f₂ i) (hc : ∃ c, ∀ i ∈ s, f₁ i / f₂ i = c) :
    (∑ i ∈ s, f₁ i * g₁ i) * (∑ i ∈ s, f₂ i * g₂ i) =
      (∑ i ∈ s, f₁ i * g₂ i) * (∑ i ∈ s, f₂ i * g₁ i) := by
  obtain ⟨c, hc⟩ := hc
  have h₁₁ : ∑ i ∈ s, f₁ i * g₁ i = c * ∑ i ∈ s, f₂ i * g₁ i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [(div_eq_iff (hf₂ i hi).ne').mp (hc i hi), mul_assoc]
  have h₁₂ : ∑ i ∈ s, f₁ i * g₂ i = c * ∑ i ∈ s, f₂ i * g₂ i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
      rw [(div_eq_iff (hf₂ i hi).ne').mp (hc i hi), mul_assoc]
  rw [h₁₁, h₁₂]; ring

private lemma const_or_const_of_finset_pair_eq {u v : ι → ℝ}
    (hpair : ∀ i ∈ s, ∀ j ∈ s, u i = u j ∨ v i = v j) :
    (∃ c, ∀ i ∈ s, u i = c) ∨ (∃ d, ∀ i ∈ s, v i = d) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · exact Or.inl ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  · by_cases hu : ∀ j ∈ s, u j = u i₀
    · exact Or.inl ⟨u i₀, hu⟩
    · push Not at hu; obtain ⟨j₀, hj₀, hne⟩ := hu
      have hv₀ : v j₀ = v i₀ := (hpair j₀ hj₀ i₀ hi₀).resolve_left hne
      refine Or.inr ⟨v i₀, fun k hk ↦ ?_⟩
      by_cases huk : u k = u i₀
      · exact ((hpair k hk j₀ hj₀).resolve_left fun h ↦ hne (huk.symm.trans h).symm).trans hv₀
      · exact (hpair k hk i₀ hi₀).resolve_left huk

/-- Equality characterization in the finite-sum Wijsman inequality for `MonovaryOn` ratios. -/
theorem wijsman_sum_mul_eq_iff_of_monovaryOn
    (hf₂ : ∀ i ∈ s, 0 < f₂ i) (hg₂ : ∀ i ∈ s, 0 < g₂ i)
    (hmono : MonovaryOn (fun i ↦ f₁ i / f₂ i) (fun i ↦ g₁ i / g₂ i) (s : Set ι)) :
    (∑ i ∈ s, f₁ i * g₁ i) * (∑ i ∈ s, f₂ i * g₂ i) =
      (∑ i ∈ s, f₁ i * g₂ i) * (∑ i ∈ s, f₂ i * g₁ i) ↔
      (∃ c, ∀ i ∈ s, f₁ i / f₂ i = c) ∨ (∃ d, ∀ i ∈ s, g₁ i / g₂ i = d) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · have hid := two_mul_sum_mul_sub_eq_sum_sum s f₁ f₂ g₁ g₂
    rw [heq, sub_self, mul_zero] at hid
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
      crossProd_nonneg_of_monovaryOn hmono hi hj (hf₂ i hi) (hf₂ j hj) (hg₂ i hi) (hg₂ j hj)).mp
      hid.symm
    refine const_or_const_of_finset_pair_eq fun i hi j hj ↦ ?_
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
      crossProd_nonneg_of_monovaryOn hmono hi hk (hf₂ i hi) (hf₂ k hk) (hg₂ i hi) (hg₂ k hk)).mp
      (houter i hi) j hj
    rw [crossProd_eq_mul_sub_div (hf₂ i hi).ne' (hf₂ j hj).ne',
      crossProd_eq_mul_sub_div (hg₂ i hi).ne' (hg₂ j hj).ne'] at hterm
    have hmul : (f₂ i * f₂ j * (g₂ i * g₂ j)) *
        ((f₁ i / f₂ i - f₁ j / f₂ j) * (g₁ i / g₂ i - g₁ j / g₂ j)) = 0 := by
      linear_combination hterm
    have hden : f₂ i * f₂ j * (g₂ i * g₂ j) ≠ 0 := by
      have := hf₂ i hi; have := hf₂ j hj; have := hg₂ i hi; have := hg₂ j hj; positivity
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hden) with h₀ | h₀
    · exact Or.inl (sub_eq_zero.mp h₀)
    · exact Or.inr (sub_eq_zero.mp h₀)
  · rcases h with hc | hd
    · exact wijsman_sum_mul_eq_of_fst_div_const hf₂ hc
    · have hswap := wijsman_sum_mul_eq_of_fst_div_const (g₁ := f₁) (g₂ := f₂) hg₂ hd
      simp_rw [mul_comm (g₁ _) _, mul_comm (g₂ _) _] at hswap; linarith

/-- Equality characterization in the finite-sum Wijsman inequality for `AntivaryOn` ratios. -/
theorem wijsman_sum_mul_eq_iff_of_antivaryOn
    (hf₂ : ∀ i ∈ s, 0 < f₂ i) (hg₂ : ∀ i ∈ s, 0 < g₂ i)
    (hanti : AntivaryOn (fun i ↦ f₁ i / f₂ i) (fun i ↦ g₁ i / g₂ i) (s : Set ι)) :
    (∑ i ∈ s, f₁ i * g₁ i) * (∑ i ∈ s, f₂ i * g₂ i) =
      (∑ i ∈ s, f₁ i * g₂ i) * (∑ i ∈ s, f₂ i * g₁ i) ↔
      (∃ c, ∀ i ∈ s, f₁ i / f₂ i = c) ∨ (∃ d, ∀ i ∈ s, g₁ i / g₂ i = d) := by
  have hmono : MonovaryOn (fun i ↦ f₁ i / f₂ i) (fun i ↦ (-g₁ i) / g₂ i) (s : Set ι) := by
    intro i hi j hj hij; dsimp only at hij; rw [neg_div, neg_div, neg_lt_neg_iff] at hij
    exact hanti hj hi hij
  have heq := wijsman_sum_mul_eq_iff_of_monovaryOn hf₂ hg₂ hmono
  simp only [mul_neg, Finset.sum_neg_distrib, neg_mul, neg_inj, neg_div] at heq
  exact heq.trans (or_congr Iff.rfl ⟨fun ⟨d, hd⟩ ↦ ⟨-d, fun i hi ↦ by linarith [hd i hi]⟩,
    fun ⟨d, hd⟩ ↦ ⟨-d, fun i hi ↦ by linarith [hd i hi]⟩⟩)

/-- Counting-measure Wijsman inequality on a subset `t` of a countable discrete space. -/
theorem count_wijsman_mul_le_mul_of_monovaryOn [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {t : Set ι}
    (hf₂ : ∀ i ∈ t, 0 < f₂ i) (hg₂ : ∀ i ∈ t, 0 < g₂ i)
    (h₁₁ : IntegrableOn (fun i ↦ f₁ i * g₁ i) t Measure.count)
    (h₁₂ : IntegrableOn (fun i ↦ f₁ i * g₂ i) t Measure.count)
    (h₂₁ : IntegrableOn (fun i ↦ f₂ i * g₁ i) t Measure.count)
    (h₂₂ : IntegrableOn (fun i ↦ f₂ i * g₂ i) t Measure.count)
    (hmono : MonovaryOn (fun i ↦ f₁ i / f₂ i) (fun i ↦ g₁ i / g₂ i) t) :
    (∫ i in t, f₁ i * g₂ i ∂Measure.count) * (∫ i in t, f₂ i * g₁ i ∂Measure.count) ≤
      (∫ i in t, f₁ i * g₁ i ∂Measure.count) * (∫ i in t, f₂ i * g₂ i ∂Measure.count) :=
  wijsman_mul_le_mul_of_monovaryOn (ae_restrict_mem t.to_countable.measurableSet)
    ((ae_restrict_mem t.to_countable.measurableSet).mono hf₂)
    ((ae_restrict_mem t.to_countable.measurableSet).mono hg₂) h₁₁ h₁₂ h₂₁ h₂₂ hmono

end FinsetAndCount

end Papers.arxiv_2404_06909

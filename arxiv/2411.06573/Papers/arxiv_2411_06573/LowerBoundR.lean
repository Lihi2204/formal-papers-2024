module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahao Zhang, Christian Moya, Guang Lin,
   "An Energy-Based Self-Adaptive Learning Rate for Stochastic Gradient Descent: Enhancing
   Unconstrained Optimization with VAV method", arXiv:2411.06573 (v1),
   https://arxiv.org/abs/2411.06573. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2411_06573.EnergyDissipation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothness of the Square-Root Objective and Positive Lower Bound for `𝔼[r_T]`

Formalization of the `L_F`-smoothness of the shifted square-root objective `F(x) = √(f(x) + c)`
and the positive lower bound `𝔼[r_T] ≥ √a / 2 > 0` for the SG-SAV scalar auxiliary variable from
Zhang, Moya, and Lin (`arXiv:2411.06573v1`).

## Main declarations

* `Papers.«arxiv-2411.06573».sqrtObj`, `Papers.«arxiv-2411.06573».sqrtObjGrad`,
  `Papers.«arxiv-2411.06573».sqrtObjSmoothConst`,
  `Papers.«arxiv-2411.06573».hasLipschitzGrad_sqrtObj`:
  the shifted square-root objective `F(x) = √(f(x) + c)`, its gradient `∇F(x) = ∇f(x) / (2 F(x))`,
  and its global gradient Lipschitz constant `L_F = (1 / (2 √(f* + c))) * (L + γ^2 / (2 (f* + c)))`.
* `Papers.«arxiv-2411.06573».sgSavLowerBoundC1`, `Papers.«arxiv-2411.06573».sgSavLowerBoundC2`,
  `Papers.«arxiv-2411.06573».sgSavLowerBoundC3`:
  step-size condition coefficients `C_1`, `C_2`, `C_3` in Theorem 4.3 / Theorem A.4.
* `Papers.«arxiv-2411.06573».sgSav_lowerBound_termA_le`,
  `Papers.«arxiv-2411.06573».sgSav_lowerBound_termB_eq`,
  `Papers.«arxiv-2411.06573».sgSav_lowerBound_termC_le`,
  `Papers.«arxiv-2411.06573».sgSav_r_expectation_ge`,
  `Papers.«arxiv-2411.06573».sgSav_r_expectation_lower_bound`:
  intermediate bounds `A`, `B`, `C` of Appendix A.3 and the lower bound `𝔼[r_T] ≥ √a / 2 > 0`.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2411.06573v1`):

* `thm:r-strictly-positive-main` (Sec. 4, lines 265–276) and `thm:r-strictly-positive`
  (App. A.3, lines 580–660): `hasLipschitzGrad_sqrtObj`, `sgSav_lowerBound_termA_le`,
  `sgSav_lowerBound_termB_eq`, `sgSav_lowerBound_termC_le`, `sgSav_r_expectation_ge`,
  `sgSav_r_expectation_lower_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2411_06573

open MeasureTheory
open scoped RealInnerProductSpace

/-! ### Smoothness of the shifted square-root objective `F(x) = √(f(x) + c)` -/

section SqrtObjective

/-- Shifted square-root objective `F(x) = √(f(x) + c)` from Appendix A.3 of
`arXiv:2411.06573v1`. -/
noncomputable def sqrtObj {E : Type*} (f : E → ℝ) (c : ℝ) (x : E) : ℝ :=
  Real.sqrt (f x + c)

/-- Definitional unfolding of `sqrtObj`. -/
theorem sqrtObj_def {E : Type*} (f : E → ℝ) (c : ℝ) (x : E) :
    sqrtObj f c x = Real.sqrt (f x + c) :=
  rfl

/-- Gradient field `∇F(x) = (1 / (2 √(f(x) + c))) • ∇f(x)` of `sqrtObj f c`. -/
noncomputable def sqrtObjGrad {E : Type*} [SMul ℝ E] (f : E → ℝ) (gradF : E → E) (c : ℝ)
    (x : E) : E :=
  (1 / (2 * Real.sqrt (f x + c))) • gradF x

/-- Definitional unfolding of `sqrtObjGrad`. -/
theorem sqrtObjGrad_def {E : Type*} [SMul ℝ E] (f : E → ℝ) (gradF : E → E) (c : ℝ) (x : E) :
    sqrtObjGrad f gradF c x = (1 / (2 * Real.sqrt (f x + c))) • gradF x :=
  rfl

/-- Gradient Lipschitz constant `L_F = (1 / (2 √(fStar + c))) * (L + γ ^ 2 / (2 * (fStar + c)))`
of `F(x) = √(f(x) + c)` (correcting the omitted factor `L` on line 595 of `arXiv:2411.06573v1`). -/
noncomputable def sqrtObjSmoothConst (L γ fStar c : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (fStar + c))) * (L + γ ^ 2 / (2 * (fStar + c)))

/-- Definitional unfolding of `sqrtObjSmoothConst`. -/
theorem sqrtObjSmoothConst_def (L γ fStar c : ℝ) :
    sqrtObjSmoothConst L γ fStar c =
      (1 / (2 * Real.sqrt (fStar + c))) * (L + γ ^ 2 / (2 * (fStar + c))) :=
  rfl

private theorem norm_grad_le_of_sq_le {E : Type*} [NormedAddCommGroup E] {v : E} {γ : ℝ}
    (hγ : 0 ≤ γ) (hsq : ‖v‖ ^ 2 ≤ γ ^ 2) : ‖v‖ ≤ γ := by
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  nlinarith

section SmoothnessProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem abs_sub_le_of_hasLipschitzGrad {L γ : ℝ} {f : E → ℝ} {gradF : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hγ : 0 ≤ γ)
    (hgrad : ∀ x : E, ‖gradF x‖ ^ 2 ≤ γ ^ 2) (x y : E) :
    |f y - f x| ≤ γ * ‖x - y‖ := by
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := f) (f' := fun z ↦ innerSL ℝ (gradF z))
    (fun z _ ↦ (hf.hasFDerivAt z).hasFDerivWithinAt)
    (fun z _ ↦ by
      rw [innerSL_apply_norm]
      exact norm_grad_le_of_sq_le hγ (hgrad z))
    (Set.mem_univ x) (Set.mem_univ y)
  simpa only [Real.norm_eq_abs, norm_sub_rev y x] using hmv

private theorem abs_sqrtObj_sub_le {L γ fStar c a : ℝ} {f : E → ℝ} {gradF : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradF) (ha : 0 < a) (ha_star : a ≤ fStar + c)
    (hγ : 0 ≤ γ) (hfStar : ∀ x : E, fStar ≤ f x)
    (hgrad : ∀ x : E, ‖gradF x‖ ^ 2 ≤ γ ^ 2) (x y : E) :
    |sqrtObj f c y - sqrtObj f c x| ≤ (γ / (2 * Real.sqrt (fStar + c))) * ‖x - y‖ := by
  set fx := sqrtObj f c x
  set fy := sqrtObj f c y
  set fS := Real.sqrt (fStar + c)
  have hfS_pos : 0 < fS := Real.sqrt_pos.2 (ha.trans_le ha_star)
  have hfx_ge : fS ≤ fx := Real.sqrt_le_sqrt (add_le_add_left (hfStar x) c)
  have hfy_ge : fS ≤ fy := Real.sqrt_le_sqrt (add_le_add_left (hfStar y) c)
  have hfx_nn : 0 ≤ f x + c := (ha.trans_le (ha_star.trans (add_le_add_left (hfStar x) c))).le
  have hfy_nn : 0 ≤ f y + c := (ha.trans_le (ha_star.trans (add_le_add_left (hfStar y) c))).le
  have hdiff_sq : fy ^ 2 - fx ^ 2 = f y - f x := by
    simp only [fy, fx, sqrtObj_def, Real.sq_sqrt hfy_nn, Real.sq_sqrt hfx_nn]
    ring
  have hsum_ge : 2 * fS ≤ fy + fx := by linarith
  have hprod : |fy - fx| * (2 * fS) ≤ |fy - fx| * (fy + fx) :=
    mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
  have habs_prod : |fy - fx| * (fy + fx) = |f y - f x| := by
    have hnonneg : 0 ≤ fy + fx := by linarith
    calc
      |fy - fx| * (fy + fx) = |fy - fx| * |fy + fx| := by rw [abs_of_nonneg hnonneg]
      _ = |(fy - fx) * (fy + fx)| := (abs_mul _ _).symm
      _ = |fy ^ 2 - fx ^ 2| := by ring_nf
      _ = |f y - f x| := by rw [hdiff_sq]
  have hf_lip := abs_sub_le_of_hasLipschitzGrad hf hγ hgrad x y
  have hmul_le : |fy - fx| * (2 * fS) ≤ γ * ‖x - y‖ := hprod.trans (habs_prod.trans_le hf_lip)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact hmul_le

/-- **Smoothness of `F(x) = √(f(x) + c)`** (Appendix A.3, lines 593–597 of `arXiv:2411.06573v1`):
under `TauCeti.HasLipschitzGrad L f gradF`, `0 < a ≤ fStar + c ≤ f x + c`, and
`‖gradF x‖ ^ 2 ≤ γ ^ 2`, `sqrtObj f c` has `sqrtObjSmoothConst L γ fStar c`-Lipschitz gradient
`sqrtObjGrad f gradF c`. -/
theorem hasLipschitzGrad_sqrtObj {L γ fStar c a : ℝ} {f : E → ℝ} {gradF : E → E}
    (hf : TauCeti.HasLipschitzGrad L f gradF) (ha : 0 < a) (ha_star : a ≤ fStar + c)
    (hγ : 0 ≤ γ) (hfc : ∀ x : E, a ≤ f x + c) (hfStar : ∀ x : E, fStar ≤ f x)
    (hgrad : ∀ x : E, ‖gradF x‖ ^ 2 ≤ γ ^ 2) :
    TauCeti.HasLipschitzGrad (sqrtObjSmoothConst L γ fStar c) (sqrtObj f c)
      (sqrtObjGrad f gradF c) := by
  have hfS_pos : 0 < fStar + c := ha.trans_le ha_star
  have hsqrtS_pos : 0 < Real.sqrt (fStar + c) := Real.sqrt_pos.2 hfS_pos
  have hL_nn : 0 ≤ L := hf.nonneg
  refine ⟨by rw [sqrtObjSmoothConst_def]; positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfx_pos : 0 < f x + c := ha.trans_le (hfc x)
    have hcomp := (Real.hasDerivAt_sqrt hfx_pos.ne').comp_hasFDerivAt x
      ((hf.hasFDerivAt x).add_const c)
    refine hcomp.congr_fderiv ?_
    ext v
    simp [sqrtObjGrad_def, innerSL_apply_apply]
  · set fx := Real.sqrt (f x + c)
    set fy := Real.sqrt (f y + c)
    set fS := Real.sqrt (fStar + c)
    have hfx_ge : fS ≤ fx := Real.sqrt_le_sqrt (add_le_add_left (hfStar x) c)
    have hfy_ge : fS ≤ fy := Real.sqrt_le_sqrt (add_le_add_left (hfStar y) c)
    have hfx_pos : 0 < fx := hsqrtS_pos.trans_le hfx_ge
    have hfy_pos : 0 < fy := hsqrtS_pos.trans_le hfy_ge
    have hdecomp : sqrtObjGrad f gradF c x - sqrtObjGrad f gradF c y =
        ((fy - fx) / (2 * fx * fy)) • gradF x + (1 / (2 * fy)) • (gradF x - gradF y) := by
      simp only [sqrtObjGrad_def]
      change (1 / (2 * fx)) • gradF x - (1 / (2 * fy)) • gradF y =
        ((fy - fx) / (2 * fx * fy)) • gradF x + (1 / (2 * fy)) • (gradF x - gradF y)
      rw [smul_sub, ← add_sub_assoc, ← add_smul]
      have hscalar : 1 / (2 * fx) = (fy - fx) / (2 * fx * fy) + 1 / (2 * fy) := by
        field_simp [hfx_pos.ne', hfy_pos.ne']
        rw [sub_add_cancel]
      rw [hscalar]
    rw [hdecomp]
    have htri : ‖((fy - fx) / (2 * fx * fy)) • gradF x +
          (1 / (2 * fy)) • (gradF x - gradF y)‖ ≤
        (|fy - fx| / (2 * fx * fy)) * ‖gradF x‖ +
          (1 / (2 * fy)) * ‖gradF x - gradF y‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : 0 < 2 * fx * fy),
        Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * fy))]
    have h1 : (|fy - fx| / (2 * fx * fy)) * ‖gradF x‖ ≤
        (γ ^ 2 / (4 * fS ^ 3)) * ‖x - y‖ := by
      have habs := abs_sqrtObj_sub_le hf ha ha_star hγ hfStar hgrad x y
      simp only [sqrtObj_def] at habs
      have hden : 2 * fS ^ 2 ≤ 2 * fx * fy := by nlinarith
      have hdiv : |fy - fx| / (2 * fx * fy) ≤ |fy - fx| / (2 * fS ^ 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
      have hg := norm_grad_le_of_sq_le hγ (hgrad x)
      have hmul1 : (|fy - fx| / (2 * fx * fy)) * ‖gradF x‖ ≤
          (|fy - fx| / (2 * fS ^ 2)) * γ :=
        mul_le_mul hdiv hg (norm_nonneg _) (div_nonneg (abs_nonneg _) (by positivity))
      have hmul2 : (|fy - fx| / (2 * fS ^ 2)) * γ ≤
          (((γ / (2 * fS)) * ‖x - y‖) / (2 * fS ^ 2)) * γ :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right habs (by positivity)) hγ
      have halg : (((γ / (2 * fS)) * ‖x - y‖) / (2 * fS ^ 2)) * γ =
          (γ ^ 2 / (4 * fS ^ 3)) * ‖x - y‖ := by
        field_simp [hsqrtS_pos.ne']
        ring
      linarith
    have h2 : (1 / (2 * fy)) * ‖gradF x - gradF y‖ ≤ (L / (2 * fS)) * ‖x - y‖ := by
      have hdiv : 1 / (2 * fy) ≤ 1 / (2 * fS) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hmul := mul_le_mul hdiv (hf.lipschitz x y) (norm_nonneg _) (by positivity)
      have halg : (1 / (2 * fS)) * (L * ‖x - y‖) = (L / (2 * fS)) * ‖x - y‖ := by ring
      linarith
    have hsum_alg : (γ ^ 2 / (4 * fS ^ 3)) * ‖x - y‖ + (L / (2 * fS)) * ‖x - y‖ =
        sqrtObjSmoothConst L γ fStar c * ‖x - y‖ := by
      rw [sqrtObjSmoothConst_def]
      change (γ ^ 2 / (4 * fS ^ 3)) * ‖x - y‖ + (L / (2 * fS)) * ‖x - y‖ =
        (1 / (2 * fS)) * (L + γ ^ 2 / (2 * (fStar + c))) * ‖x - y‖
      have hsq : fS ^ 2 = fStar + c := Real.sq_sqrt hfS_pos.le
      field_simp [hsqrtS_pos.ne', hfS_pos.ne']
      rw [hsq]
      ring
    linarith

end SmoothnessProof

end SqrtObjective

/-! ### Step-size condition coefficients `C_1`, `C_2`, `C_3` -/

section LowerBoundCoeffs

/-- Coefficient `C_1 = √(f₀ + c) * √(T * (γ^2 / (8 a^3) * σ_f^2 + 1 / (2 a) * σ_0^2))`
in Theorem 4.3 / Theorem A.4 (`arXiv:2411.06573v1`, lines 272 and 587). -/
noncomputable def sgSavLowerBoundC1 (f₀ c a γ σf σ₀ : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt (f₀ + c) *
    Real.sqrt ((T : ℝ) * (γ ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σ₀ ^ 2))

/-- Definitional unfolding of `sgSavLowerBoundC1`. -/
theorem sgSavLowerBoundC1_def (f₀ c a γ σf σ₀ : ℝ) (T : ℕ) :
    sgSavLowerBoundC1 f₀ c a γ σf σ₀ T =
      Real.sqrt (f₀ + c) *
        Real.sqrt ((T : ℝ) * (γ ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σ₀ ^ 2)) :=
  rfl

/-- Coefficient `C_2 = L_F * (f₀ + c) / 2` in Theorem 4.3 / Theorem A.4
(`arXiv:2411.06573v1`, lines 272 and 587). -/
noncomputable def sgSavLowerBoundC2 (L γ fStar c f₀ : ℝ) : ℝ :=
  sqrtObjSmoothConst L γ fStar c * (f₀ + c) / 2

/-- Definitional unfolding of `sgSavLowerBoundC2`. -/
theorem sgSavLowerBoundC2_def (L γ fStar c f₀ : ℝ) :
    sgSavLowerBoundC2 L γ fStar c f₀ =
      sqrtObjSmoothConst L γ fStar c * (f₀ + c) / 2 :=
  rfl

/-- Coefficient `C_3 = 1 / (2 √a) * σ_f - √a / 2` in Theorem 4.3 / Theorem A.4
(`arXiv:2411.06573v1`, lines 272 and 587). -/
noncomputable def sgSavLowerBoundC3 (a σf : ℝ) : ℝ :=
  1 / (2 * Real.sqrt a) * σf - Real.sqrt a / 2

/-- Definitional unfolding of `sgSavLowerBoundC3`. -/
theorem sgSavLowerBoundC3_def (a σf : ℝ) :
    sgSavLowerBoundC3 a σf = 1 / (2 * Real.sqrt a) * σf - Real.sqrt a / 2 :=
  rfl

end LowerBoundCoeffs

/-! ### Elementary Cauchy–Schwarz helper for nonnegative integrable functions -/

section IntegralCauchySchwarz

private theorem integral_mul_le_sqrt_mul_sqrt_of_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h U V : Ω → ℝ}
    (hh : Integrable h μ) (hU : Integrable U μ) (hV : Integrable V μ)
    (hU_nn : ∀ ω, 0 ≤ U ω) (hV_nn : ∀ ω, 0 ≤ V ω)
    (hpt : ∀ ω, h ω ≤ Real.sqrt (U ω) * Real.sqrt (V ω)) :
    ∫ ω, h ω ∂μ ≤ Real.sqrt (∫ ω, U ω ∂μ) * Real.sqrt (∫ ω, V ω ∂μ) := by
  set IU := ∫ ω, U ω ∂μ
  set IV := ∫ ω, V ω ∂μ
  have hIU_nn : 0 ≤ IU := integral_nonneg hU_nn
  have hIV_nn : 0 ≤ IV := integral_nonneg hV_nn
  have hscale : ∀ {s : ℝ}, 0 < s →
      ∫ ω, h ω ∂μ ≤ (1 / 2) * (s ^ 2 * IU + s⁻¹ ^ 2 * IV) := by
    intro s hs
    have hpt_s : ∀ ω, h ω ≤ (1 / 2) * (s ^ 2 * U ω + s⁻¹ ^ 2 * V ω) := by
      intro ω
      have hsqU : Real.sqrt (U ω) ^ 2 = U ω := Real.sq_sqrt (hU_nn ω)
      have hsqV : Real.sqrt (V ω) ^ 2 = V ω := Real.sq_sqrt (hV_nn ω)
      have ham : 2 * (s * Real.sqrt (U ω)) * (s⁻¹ * Real.sqrt (V ω)) ≤
          (s * Real.sqrt (U ω)) ^ 2 + (s⁻¹ * Real.sqrt (V ω)) ^ 2 := two_mul_le_add_sq _ _
      have hcancel : 2 * (s * Real.sqrt (U ω)) * (s⁻¹ * Real.sqrt (V ω)) =
          2 * (Real.sqrt (U ω) * Real.sqrt (V ω)) := by
        calc
          2 * (s * Real.sqrt (U ω)) * (s⁻¹ * Real.sqrt (V ω)) =
              2 * ((s * s⁻¹) * (Real.sqrt (U ω) * Real.sqrt (V ω))) := by ring
          _ = 2 * (Real.sqrt (U ω) * Real.sqrt (V ω)) := by rw [mul_inv_cancel₀ hs.ne', one_mul]
      have hsq_eq : (s * Real.sqrt (U ω)) ^ 2 + (s⁻¹ * Real.sqrt (V ω)) ^ 2 =
          s ^ 2 * U ω + s⁻¹ ^ 2 * V ω := by
        rw [mul_pow, mul_pow, hsqU, hsqV]
      linarith [hpt ω]
    have hint_rhs : Integrable (fun ω ↦ (1 / 2) * (s ^ 2 * U ω + s⁻¹ ^ 2 * V ω)) μ :=
      ((hU.const_mul (s ^ 2)).add (hV.const_mul (s⁻¹ ^ 2))).const_mul (1 / 2)
    have hmono := integral_mono hh hint_rhs hpt_s
    have hrhs_eq : ∫ ω, (1 / 2) * (s ^ 2 * U ω + s⁻¹ ^ 2 * V ω) ∂μ =
        (1 / 2) * (s ^ 2 * IU + s⁻¹ ^ 2 * IV) := by
      rw [integral_const_mul, integral_add (hU.const_mul _) (hV.const_mul _),
        integral_const_mul, integral_const_mul]
    linarith
  rcases hIU_nn.eq_or_lt with hIU0 | hIU_pos
  · rw [← hIU0, Real.sqrt_zero, zero_mul]
    by_contra! hgt
    obtain ⟨n, hn⟩ := exists_nat_gt (IV / (2 * ∫ ω, h ω ∂μ))
    have hs_pos : 0 < (n : ℝ) + 1 := by positivity
    have hsc := hscale hs_pos
    rw [← hIU0, mul_zero, zero_add] at hsc
    have hdiv : IV < 2 * (∫ ω, h ω ∂μ) * ((n : ℝ) + 1) := by
      rw [div_lt_iff₀ (by positivity)] at hn
      linarith
    have hsq_ge : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hinv_le : (((n : ℝ) + 1)⁻¹) ^ 2 * IV ≤ IV / ((n : ℝ) + 1) := by
      rw [inv_pow, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ hIV_nn
      exact inv_anti₀ hs_pos hsq_ge
    have hlt2 : IV / ((n : ℝ) + 1) < 2 * ∫ ω, h ω ∂μ := by
      rw [div_lt_iff₀ hs_pos]
      exact hdiv
    linarith
  · rcases hIV_nn.eq_or_lt with hIV0 | hIV_pos
    · rw [← hIV0, Real.sqrt_zero, mul_zero]
      by_contra! hgt
      obtain ⟨n, hn⟩ := exists_nat_gt (IU / (2 * ∫ ω, h ω ∂μ))
      have hk_pos : 0 < (n : ℝ) + 1 := by positivity
      have hs_pos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.2 hk_pos
      have hsc := hscale hs_pos
      rw [← hIV0, mul_zero, add_zero] at hsc
      have hdiv : IU < 2 * (∫ ω, h ω ∂μ) * ((n : ℝ) + 1) := by
        rw [div_lt_iff₀ (by positivity)] at hn
        linarith
      have hsq_ge : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      have hinv_le : (((n : ℝ) + 1)⁻¹) ^ 2 * IU ≤ IU / ((n : ℝ) + 1) := by
        rw [inv_pow, div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_right ?_ hIU_nn
        exact inv_anti₀ hk_pos hsq_ge
      have hlt2 : IU / ((n : ℝ) + 1) < 2 * ∫ ω, h ω ∂μ := by
        rw [div_lt_iff₀ hk_pos]
        exact hdiv
      linarith
    · set rIU := Real.sqrt IU
      set rIV := Real.sqrt IV
      have hrIU_pos : 0 < rIU := Real.sqrt_pos.2 hIU_pos
      have hrIV_pos : 0 < rIV := Real.sqrt_pos.2 hIV_pos
      set s := Real.sqrt (rIV / rIU)
      have hs_pos : 0 < s := Real.sqrt_pos.2 (div_pos hrIV_pos hrIU_pos)
      have hs_sq : s ^ 2 = rIV / rIU := Real.sq_sqrt (div_nonneg hrIV_pos.le hrIU_pos.le)
      have hsc := hscale hs_pos
      have hterm1 : s ^ 2 * IU = rIU * rIV := by
        calc
          s ^ 2 * IU = (rIV / rIU) * rIU ^ 2 := by rw [hs_sq, Real.sq_sqrt hIU_pos.le]
          _ = rIU * rIV := by field_simp [hrIU_pos.ne']
      have hterm2 : s⁻¹ ^ 2 * IV = rIU * rIV := by
        calc
          s⁻¹ ^ 2 * IV = (rIV / rIU)⁻¹ * rIV ^ 2 := by
            rw [inv_pow, hs_sq, Real.sq_sqrt hIV_pos.le]
          _ = rIU * rIV := by field_simp [hrIU_pos.ne', hrIV_pos.ne']
      linarith

private theorem integrable_range_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {T : ℕ} (hf : ∀ t < T, Integrable (f t) μ) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range T, f t ω) μ := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)).add (hf T (Nat.lt_succ_self T))

private theorem integral_range_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {T : ℕ} (hf : ∀ t < T, Integrable (f t) μ) :
    (∫ ω, ∑ t ∈ Finset.range T, f t ω ∂μ) = ∑ t ∈ Finset.range T, ∫ ω, f t ω ∂μ := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_range_sum fun t ht ↦ hf t (Nat.lt_succ_of_lt ht))
      (hf T (Nat.lt_succ_self T)), ih fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)]

end IntegralCauchySchwarz

/-! ### Appendix A.3 intermediate bounds (`A`, `B`, `C`) and positive lower bound for `𝔼[r_T]` -/

section PositiveLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem gradDiff_norm_sq_le {a γ c : ℝ} {f : E → ℝ} {gradF : E → E}
    (ha : 0 < a) (hfc : ∀ x : E, a ≤ f x + c)
    (hgrad : ∀ x : E, ‖gradF x‖ ^ 2 ≤ γ ^ 2) (x : E) {fVal : ℝ} (hfVal : a ≤ fVal + c)
    (g : E) :
    ‖sqrtObjGrad f gradF c x - (1 / (2 * Real.sqrt (fVal + c))) • g‖ ^ 2 ≤
      (γ ^ 2 / (8 * a ^ 3)) * (fVal - f x) ^ 2 + (1 / (2 * a)) * ‖gradF x - g‖ ^ 2 := by
  set fx := Real.sqrt (f x + c)
  set fT := Real.sqrt (fVal + c)
  set ra := Real.sqrt a
  have hra_pos : 0 < ra := Real.sqrt_pos.2 ha
  have hfx_ge : ra ≤ fx := Real.sqrt_le_sqrt (hfc x)
  have hfT_ge : ra ≤ fT := Real.sqrt_le_sqrt hfVal
  have hfx_pos : 0 < fx := hra_pos.trans_le hfx_ge
  have hfT_pos : 0 < fT := hra_pos.trans_le hfT_ge
  have hdecomp : sqrtObjGrad f gradF c x - (1 / (2 * fT)) • g =
      ((fT - fx) / (2 * fx * fT)) • gradF x + (1 / (2 * fT)) • (gradF x - g) := by
    simp only [sqrtObjGrad_def]
    change (1 / (2 * fx)) • gradF x - (1 / (2 * fT)) • g =
      ((fT - fx) / (2 * fx * fT)) • gradF x + (1 / (2 * fT)) • (gradF x - g)
    rw [smul_sub, ← add_sub_assoc, ← add_smul]
    have hscalar : 1 / (2 * fx) = (fT - fx) / (2 * fx * fT) + 1 / (2 * fT) := by
      field_simp [hfx_pos.ne', hfT_pos.ne']
      rw [sub_add_cancel]
    rw [hscalar]
  have hnorm : ‖sqrtObjGrad f gradF c x - (1 / (2 * fT)) • g‖ ≤
      (|fT - fx| / (2 * fx * fT)) * ‖gradF x‖ + (1 / (2 * fT)) * ‖gradF x - g‖ := by
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 2 * fx * fT),
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * fT))]
  have hsq1 : ‖sqrtObjGrad f gradF c x - (1 / (2 * fT)) • g‖ ^ 2 ≤
      2 * ((|fT - fx| / (2 * fx * fT)) * ‖gradF x‖) ^ 2 +
        2 * ((1 / (2 * fT)) * ‖gradF x - g‖) ^ 2 := by
    have hnn : 0 ≤ ‖sqrtObjGrad f gradF c x - (1 / (2 * fT)) • g‖ := norm_nonneg _
    have hsq_le : ‖sqrtObjGrad f gradF c x - (1 / (2 * fT)) • g‖ ^ 2 ≤
        ((|fT - fx| / (2 * fx * fT)) * ‖gradF x‖ + (1 / (2 * fT)) * ‖gradF x - g‖) ^ 2 :=
      pow_le_pow_left₀ hnn hnorm 2
    have htwo : ((|fT - fx| / (2 * fx * fT)) * ‖gradF x‖ +
          (1 / (2 * fT)) * ‖gradF x - g‖) ^ 2 ≤
        2 * ((|fT - fx| / (2 * fx * fT)) * ‖gradF x‖) ^ 2 +
          2 * ((1 / (2 * fT)) * ‖gradF x - g‖) ^ 2 := by
      nlinarith [sq_nonneg ((|fT - fx| / (2 * fx * fT)) * ‖gradF x‖ -
        (1 / (2 * fT)) * ‖gradF x - g‖)]
    linarith
  have hsqrt_diff_sq : (fT - fx) ^ 2 ≤ (1 / (4 * a)) * (fVal - f x) ^ 2 := by
    have hfx_nn : 0 ≤ f x + c := (ha.trans_le (hfc x)).le
    have hfT_nn : 0 ≤ fVal + c := (ha.trans_le hfVal).le
    have hdiff_eq : (fT - fx) * (fT + fx) = fVal - f x := by
      have hsqx : fx ^ 2 = f x + c := Real.sq_sqrt hfx_nn
      have hsqT : fT ^ 2 = fVal + c := Real.sq_sqrt hfT_nn
      linarith [show (fT - fx) * (fT + fx) = fT ^ 2 - fx ^ 2 by ring]
    have hsum_ge : 2 * ra ≤ fT + fx := by linarith
    have habs_le : |fT - fx| * (2 * ra) ≤ |fVal - f x| := by
      have hp := mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg (fT - fx))
      have habs : |fT - fx| * (fT + fx) = |fVal - f x| := by
        rw [← abs_of_nonneg (by linarith : 0 ≤ fT + fx), ← abs_mul, hdiff_eq]
      linarith
    have hsq_prod : (fT - fx) ^ 2 * (4 * a) ≤ (fVal - f x) ^ 2 := by
      have hsq_abs : (|fT - fx| * (2 * ra)) ^ 2 ≤ |fVal - f x| ^ 2 :=
        pow_le_pow_left₀ (by positivity) habs_le 2
      have hra_sq : ra ^ 2 = a := Real.sq_sqrt ha.le
      rw [sq_abs] at hsq_abs
      have hlhs_eq : (|fT - fx| * (2 * ra)) ^ 2 = (fT - fx) ^ 2 * (4 * a) := by
        rw [mul_pow, sq_abs]
        calc
          (fT - fx) ^ 2 * (2 * ra) ^ 2 = (fT - fx) ^ 2 * (4 * ra ^ 2) := by ring
          _ = (fT - fx) ^ 2 * (4 * a) := by rw [hra_sq]
      linarith
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact hsq_prod
  have hterm1 : 2 * ((|fT - fx| / (2 * fx * fT)) * ‖gradF x‖) ^ 2 ≤
      (γ ^ 2 / (8 * a ^ 3)) * (fVal - f x) ^ 2 := by
    have hden_ge : 4 * a ^ 2 ≤ (2 * fx * fT) ^ 2 := by
      have hra_sq : ra ^ 2 = a := Real.sq_sqrt ha.le
      have h1 : 2 * a ≤ 2 * fx * fT := by nlinarith
      nlinarith
    have hfrac_le : |fT - fx| ^ 2 / (2 * fx * fT) ^ 2 ≤ (fT - fx) ^ 2 / (4 * a ^ 2) := by
      rw [sq_abs]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_ge
    calc
      2 * ((|fT - fx| / (2 * fx * fT)) * ‖gradF x‖) ^ 2 =
          2 * (|fT - fx| ^ 2 / (2 * fx * fT) ^ 2) * ‖gradF x‖ ^ 2 := by
        rw [mul_pow, div_pow]; ring
      _ ≤ 2 * ((fT - fx) ^ 2 / (4 * a ^ 2)) * γ ^ 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hfrac_le zero_le_two) (hgrad x)
          (sq_nonneg _) (by positivity)
      _ ≤ 2 * (((1 / (4 * a)) * (fVal - f x) ^ 2) / (4 * a ^ 2)) * γ ^ 2 := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hsqrt_diff_sq (by positivity)) zero_le_two)
          (sq_nonneg _)
      _ = (γ ^ 2 / (8 * a ^ 3)) * (fVal - f x) ^ 2 := by
        field_simp [ha.ne']
        ring
  have hterm2 : 2 * ((1 / (2 * fT)) * ‖gradF x - g‖) ^ 2 ≤ (1 / (2 * a)) * ‖gradF x - g‖ ^ 2 := by
    have hden_ge : 4 * a ≤ (2 * fT) ^ 2 := by
      have hra_sq : ra ^ 2 = a := Real.sq_sqrt ha.le
      nlinarith
    have hdiv_le : 1 / (2 * fT) ^ 2 ≤ 1 / (4 * a) :=
      one_div_le_one_div_of_le (by positivity) hden_ge
    calc
      2 * ((1 / (2 * fT)) * ‖gradF x - g‖) ^ 2 = 2 * (1 / (2 * fT) ^ 2) * ‖gradF x - g‖ ^ 2 := by
        rw [mul_pow, div_pow, one_pow]; ring
      _ ≤ 2 * (1 / (4 * a)) * ‖gradF x - g‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le zero_le_two) (sq_nonneg _)
      _ = (1 / (2 * a)) * ‖gradF x - g‖ ^ 2 := by
        field_simp [ha.ne']
        ring
  linarith

/-- **Term `B` identity in Appendix A.3** (`arXiv:2411.06573v1`, lines 630–632):
`𝔼[∑_{t=0}^{T-1} ⟪(1 / (2 √(f(x_t; ξ_t) + c))) • G_t, x_{t+1} - x_t⟫] = 𝔼[r_T] - 𝔼[r_0]`. -/
theorem sgSav_lowerBound_termB_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Ξ : Type*} {η c a : ℝ} (hη : 0 < η) (ha : 0 < a)
    {x₀ : E} {ξ : ℕ → Ω → Ξ} {fEval : E → Ξ → ℝ} {gEval : E → Ξ → E} (T : ℕ)
    (hfEval : ∀ x : E, ∀ z : Ξ, a ≤ fEval x z + c)
    (hintRT : Integrable (fun ω ↦
      sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) T) μ)
    (hintR₀ : Integrable (fun ω ↦
      sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) 0) μ) :
    (∫ ω, ∑ t ∈ Finset.range T,
        ⟪(1 / (2 * Real.sqrt (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) + c))) •
            gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω),
          sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
            sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) t⟫ ∂μ) =
      (∫ ω, sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) T ∂μ) -
      (∫ ω, sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) 0 ∂μ) := by
  have hpt : ∀ ω, (∑ t ∈ Finset.range T,
        ⟪(1 / (2 * Real.sqrt (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) + c))) •
            gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω),
          sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
            sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) t⟫) =
      sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) T -
        sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) 0 := by
    intro ω
    have hterm : ∀ t : ℕ,
        ⟪(1 / (2 * Real.sqrt (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) + c))) •
            gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω),
          sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
            sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) t⟫ =
          sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
            sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) t := by
      intro t
      have hstep := (sgSavTraj_isSgSavStep hη x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) t (ha.trans_le (hfEval _ _))).2
      rw [real_inner_smul_left, one_div_mul_eq_div]
      linarith
    simp_rw [hterm]
    exact Finset.sum_range_sub
      (fun t ↦ sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) t) T
  simp_rw [hpt]
  exact integral_sub hintRT hintR₀

/-- **Term `C` bound in Appendix A.3** (`arXiv:2411.06573v1`, lines 628–629 and 633–635):
`(L_F / 2) * 𝔼[∑_{t=0}^{T-1} ‖x_{t+1} - x_t‖ ^ 2] ≤ C_2 * η`. -/
theorem sgSav_lowerBound_termC_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Ξ : Type*} {η c a L γ fStar : ℝ}
    (hη : 0 < η) (ha : 0 < a) (ha_star : a ≤ fStar + c)
    {x₀ : E} {f : E → ℝ} {gradF : E → E}
    {ξ : ℕ → Ω → Ξ} {fEval : E → Ξ → ℝ} {gEval : E → Ξ → E} (T : ℕ)
    (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hfEval : ∀ x : E, ∀ z : Ξ, a ≤ fEval x z + c)
    (hunbiased₀ : ∫ ω, fEval x₀ (ξ 0 ω) ∂μ = f x₀)
    (hintf₀ : Integrable (fun ω ↦ fEval x₀ (ξ 0 ω)) μ)
    (hintStep : ∀ t < T, Integrable (fun ω ↦
      ‖sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
        sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) t‖ ^ 2) μ) :
    (sqrtObjSmoothConst L γ fStar c / 2) *
        (∫ ω, ∑ t ∈ Finset.range T,
          ‖sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
            sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) t‖ ^ 2 ∂μ) ≤
      sgSavLowerBoundC2 L γ fStar c (f x₀) * η := by
  have hLF_nn : 0 ≤ sqrtObjSmoothConst L γ fStar c := by
    have hfS_pos : 0 < fStar + c := ha.trans_le ha_star
    have hL_nn : 0 ≤ L := hf.nonneg
    rw [sqrtObjSmoothConst_def]
    positivity
  have hpt : ∀ ω, (∑ t ∈ Finset.range T,
        ‖sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
          sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) t‖ ^ 2) ≤
      η * (fEval x₀ (ξ 0 ω) + c) := by
    intro ω
    have hdrop := sum_sgSav_step_norm_sq_le hη x₀ (fun s y ↦ fEval y (ξ s ω))
      (fun s y ↦ gEval y (ξ s ω)) (fun _ x ↦ ha.trans_le (hfEval x _)) T
    have hrT_nn : 0 ≤ sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) T ^ 2 := sq_nonneg _
    have hr0_sq : sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) 0 ^ 2 = fEval x₀ (ξ 0 ω) + c := by
      simp only [sgSavTrajR_zero]
      exact Real.sq_sqrt (ha.trans_le (hfEval x₀ (ξ 0 ω))).le
    nlinarith
  have hint_sum : Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      ‖sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
        sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) t‖ ^ 2) μ :=
    integrable_range_sum hintStep
  have hint_rhs : Integrable (fun ω ↦ η * (fEval x₀ (ξ 0 ω) + c)) μ :=
    (hintf₀.add (integrable_const c)).const_mul η
  have hmono := integral_mono hint_sum hint_rhs hpt
  have hrhs_eq : ∫ ω, η * (fEval x₀ (ξ 0 ω) + c) ∂μ = η * (f x₀ + c) := by
    rw [integral_const_mul, integral_add hintf₀ (integrable_const c), hunbiased₀,
      integral_const, probReal_univ, one_smul]
  have hstep_exp : (∫ ω, ∑ t ∈ Finset.range T,
        ‖sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
          sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) t‖ ^ 2 ∂μ) ≤
      η * (f x₀ + c) := by
    linarith
  calc
    (sqrtObjSmoothConst L γ fStar c / 2) *
        (∫ ω, ∑ t ∈ Finset.range T,
          ‖sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
            sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) t‖ ^ 2 ∂μ)
      ≤ (sqrtObjSmoothConst L γ fStar c / 2) * (η * (f x₀ + c)) :=
        mul_le_mul_of_nonneg_left hstep_exp (by positivity)
    _ = sgSavLowerBoundC2 L γ fStar c (f x₀) * η := by
        rw [sgSavLowerBoundC2_def]
        ring

/-- **Term `A` bound in Appendix A.3** (`arXiv:2411.06573v1`, lines 608–629):
`𝔼[∑_{t=0}^{T-1} ⟪∇F(x_t) - (1 / (2 √(f(x_t; ξ_t) + c))) • G_t, x_{t+1} - x_t⟫] ≤ C_1 * √η`. -/
theorem sgSav_lowerBound_termA_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Ξ : Type*} {η c a γ σ₀ σf : ℝ}
    (hη : 0 < η) (ha : 0 < a)
    {x₀ : E} {f : E → ℝ} {gradF : E → E}
    {ξ : ℕ → Ω → Ξ} {fEval : E → Ξ → ℝ} {gEval : E → Ξ → E} (T : ℕ)
    (hfc : ∀ x : E, a ≤ f x + c)
    (hfEval : ∀ x : E, ∀ z : Ξ, a ≤ fEval x z + c)
    (hgrad : ∀ x : E, ‖gradF x‖ ^ 2 ≤ γ ^ 2)
    (hunbiased₀ : ∫ ω, fEval x₀ (ξ 0 ω) ∂μ = f x₀)
    (hvarG : ∀ t < T,
      ∫ ω, ‖gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) -
        gradF (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t)‖ ^ 2 ∂μ ≤ σ₀ ^ 2)
    (hvarF : ∀ t < T,
      ∫ ω, (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) -
        f (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t)) ^ 2 ∂μ ≤ σf ^ 2)
    (hintf₀ : Integrable (fun ω ↦ fEval x₀ (ξ 0 ω)) μ)
    (hintA : ∀ t < T, Integrable (fun ω ↦
      ⟪sqrtObjGrad f gradF c (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t) -
        (1 / (2 * Real.sqrt (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) + c))) •
          gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω),
        sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
        sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t⟫) μ)
    (hintStep : ∀ t < T, Integrable (fun ω ↦
      ‖sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
        sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t‖ ^ 2) μ)
    (hintDiffSq : ∀ t < T, Integrable (fun ω ↦
      ‖sqrtObjGrad f gradF c (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t) -
        (1 / (2 * Real.sqrt (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) + c))) •
          gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω)‖ ^ 2) μ)
    (hintVarF : ∀ t < T, Integrable (fun ω ↦
      (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) -
        f (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t)) ^ 2) μ)
    (hintVarG : ∀ t < T, Integrable (fun ω ↦
      ‖gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) -
        gradF (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t)‖ ^ 2) μ) :
    (∫ ω, ∑ t ∈ Finset.range T,
        ⟪sqrtObjGrad f gradF c (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t) -
          (1 / (2 * Real.sqrt (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) + c))) •
            gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
              (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω),
          sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
          sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t⟫ ∂μ) ≤
      sgSavLowerBoundC1 (f x₀) c a γ σf σ₀ T * Real.sqrt η := by
  let xTraj : ℕ → Ω → E := fun t ω ↦
    sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) t
  let dVec : ℕ → Ω → E := fun t ω ↦
    sqrtObjGrad f gradF c (xTraj t ω) -
      (1 / (2 * Real.sqrt (fEval (xTraj t ω) (ξ t ω) + c))) • gEval (xTraj t ω) (ξ t ω)
  let dxVec : ℕ → Ω → E := fun t ω ↦ xTraj (t + 1) ω - xTraj t ω
  have hpt_cs : ∀ ω, (∑ t ∈ Finset.range T, ⟪dVec t ω, dxVec t ω⟫) ≤
      Real.sqrt (∑ t ∈ Finset.range T, ‖dVec t ω‖ ^ 2) *
        Real.sqrt (∑ t ∈ Finset.range T, ‖dxVec t ω‖ ^ 2) := by
    intro ω
    calc
      (∑ t ∈ Finset.range T, ⟪dVec t ω, dxVec t ω⟫) ≤
          ∑ t ∈ Finset.range T, ‖dVec t ω‖ * ‖dxVec t ω‖ :=
        Finset.sum_le_sum fun t _ ↦ real_inner_le_norm _ _
      _ ≤ Real.sqrt (∑ t ∈ Finset.range T, ‖dVec t ω‖ ^ 2) *
            Real.sqrt (∑ t ∈ Finset.range T, ‖dxVec t ω‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hint_sumA : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ⟪dVec t ω, dxVec t ω⟫) μ :=
    integrable_range_sum hintA
  have hint_U : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ‖dVec t ω‖ ^ 2) μ :=
    integrable_range_sum hintDiffSq
  have hint_V : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ‖dxVec t ω‖ ^ 2) μ :=
    integrable_range_sum hintStep
  have hcs := integral_mul_le_sqrt_mul_sqrt_of_le hint_sumA hint_U hint_V
    (fun ω ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
    (fun ω ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _) hpt_cs
  have hIU_bound : (∫ ω, ∑ t ∈ Finset.range T, ‖dVec t ω‖ ^ 2 ∂μ) ≤
      (T : ℝ) * (γ ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σ₀ ^ 2) := by
    rw [integral_range_sum hintDiffSq]
    have hterm_le : ∀ t ∈ Finset.range T, (∫ ω, ‖dVec t ω‖ ^ 2 ∂μ) ≤
        γ ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σ₀ ^ 2 := by
      intro t ht
      have htT : t < T := Finset.mem_range.1 ht
      have hpt_t : ∀ ω, ‖dVec t ω‖ ^ 2 ≤
          (γ ^ 2 / (8 * a ^ 3)) * (fEval (xTraj t ω) (ξ t ω) - f (xTraj t ω)) ^ 2 +
            (1 / (2 * a)) * ‖gEval (xTraj t ω) (ξ t ω) - gradF (xTraj t ω)‖ ^ 2 := by
        intro ω
        have hb := gradDiff_norm_sq_le ha hfc hgrad (xTraj t ω)
          (hfEval (xTraj t ω) (ξ t ω)) (gEval (xTraj t ω) (ξ t ω))
        rw [norm_sub_rev (gradF (xTraj t ω))] at hb
        exact hb
      have hint_rhs_t : Integrable (fun ω ↦
          (γ ^ 2 / (8 * a ^ 3)) * (fEval (xTraj t ω) (ξ t ω) - f (xTraj t ω)) ^ 2 +
            (1 / (2 * a)) * ‖gEval (xTraj t ω) (ξ t ω) - gradF (xTraj t ω)‖ ^ 2) μ :=
        ((hintVarF t htT).const_mul _).add ((hintVarG t htT).const_mul _)
      have hmono := integral_mono (hintDiffSq t htT) hint_rhs_t hpt_t
      have hrhs_t : ∫ ω,
            ((γ ^ 2 / (8 * a ^ 3)) * (fEval (xTraj t ω) (ξ t ω) - f (xTraj t ω)) ^ 2 +
              (1 / (2 * a)) * ‖gEval (xTraj t ω) (ξ t ω) - gradF (xTraj t ω)‖ ^ 2) ∂μ =
          (γ ^ 2 / (8 * a ^ 3)) *
              (∫ ω, (fEval (xTraj t ω) (ξ t ω) - f (xTraj t ω)) ^ 2 ∂μ) +
            (1 / (2 * a)) *
              (∫ ω, ‖gEval (xTraj t ω) (ξ t ω) - gradF (xTraj t ω)‖ ^ 2 ∂μ) := by
        rw [integral_add ((hintVarF t htT).const_mul _) ((hintVarG t htT).const_mul _),
          integral_const_mul, integral_const_mul]
      have h1 := mul_le_mul_of_nonneg_left (hvarF t htT) (by positivity : 0 ≤ γ ^ 2 / (8 * a ^ 3))
      have h2 := mul_le_mul_of_nonneg_left (hvarG t htT) (by positivity : 0 ≤ 1 / (2 * a))
      linarith
    calc
      (∑ t ∈ Finset.range T, ∫ ω, ‖dVec t ω‖ ^ 2 ∂μ) ≤
          ∑ _t ∈ Finset.range T, (γ ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σ₀ ^ 2) :=
        Finset.sum_le_sum hterm_le
      _ = (T : ℝ) * (γ ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σ₀ ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hIV_bound : (∫ ω, ∑ t ∈ Finset.range T, ‖dxVec t ω‖ ^ 2 ∂μ) ≤ η * (f x₀ + c) := by
    have hpt_V : ∀ ω, (∑ t ∈ Finset.range T, ‖dxVec t ω‖ ^ 2) ≤ η * (fEval x₀ (ξ 0 ω) + c) := by
      intro ω
      have hdrop := sum_sgSav_step_norm_sq_le hη x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) (fun _ x ↦ ha.trans_le (hfEval x _)) T
      have hrT_nn : 0 ≤ sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) T ^ 2 := sq_nonneg _
      have hr0_sq : sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) 0 ^ 2 = fEval x₀ (ξ 0 ω) + c := by
        simp only [sgSavTrajR_zero]
        exact Real.sq_sqrt (ha.trans_le (hfEval x₀ (ξ 0 ω))).le
      nlinarith
    have hint_rhs : Integrable (fun ω ↦ η * (fEval x₀ (ξ 0 ω) + c)) μ :=
      (hintf₀.add (integrable_const c)).const_mul η
    have hmono := integral_mono hint_V hint_rhs hpt_V
    have hrhs_eq : ∫ ω, η * (fEval x₀ (ξ 0 ω) + c) ∂μ = η * (f x₀ + c) := by
      rw [integral_const_mul, integral_add hintf₀ (integrable_const c), hunbiased₀,
        integral_const, probReal_univ, one_smul]
    linarith
  have hsqrt_U : Real.sqrt (∫ ω, ∑ t ∈ Finset.range T, ‖dVec t ω‖ ^ 2 ∂μ) ≤
      Real.sqrt ((T : ℝ) * (γ ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σ₀ ^ 2)) :=
    Real.sqrt_le_sqrt hIU_bound
  have hsqrt_V : Real.sqrt (∫ ω, ∑ t ∈ Finset.range T, ‖dxVec t ω‖ ^ 2 ∂μ) ≤
      Real.sqrt η * Real.sqrt (f x₀ + c) := by
    calc
      Real.sqrt (∫ ω, ∑ t ∈ Finset.range T, ‖dxVec t ω‖ ^ 2 ∂μ) ≤ Real.sqrt (η * (f x₀ + c)) :=
        Real.sqrt_le_sqrt hIV_bound
      _ = Real.sqrt η * Real.sqrt (f x₀ + c) := Real.sqrt_mul hη.le _
  have hmul_sqrt := mul_le_mul hsqrt_U hsqrt_V (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have halg : Real.sqrt ((T : ℝ) * (γ ^ 2 / (8 * a ^ 3) * σf ^ 2 + 1 / (2 * a) * σ₀ ^ 2)) *
        (Real.sqrt η * Real.sqrt (f x₀ + c)) =
      sgSavLowerBoundC1 (f x₀) c a γ σf σ₀ T * Real.sqrt η := by
    rw [sgSavLowerBoundC1_def]
    ring
  exact hcs.trans (hmul_sqrt.trans_eq halg)

private theorem exp_sqrtObj_sub_r0_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Ξ : Type*} {η c a σf : ℝ}
    (ha : 0 < a) (hσf : 0 ≤ σf)
    {x₀ : E} {f : E → ℝ} {ξ : ℕ → Ω → Ξ} {fEval : E → Ξ → ℝ} {gEval : E → Ξ → E}
    (hfc : ∀ x : E, a ≤ f x + c)
    (hfEval : ∀ x : E, ∀ z : Ξ, a ≤ fEval x z + c)
    (hvarF0 : ∫ ω, (fEval x₀ (ξ 0 ω) - f x₀) ^ 2 ∂μ ≤ σf ^ 2)
    (hintR₀ : Integrable (fun ω ↦
      sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) 0) μ)
    (hintVarF0 : Integrable (fun ω ↦ (fEval x₀ (ξ 0 ω) - f x₀) ^ 2) μ) :
    (∫ ω, (sqrtObj f c x₀ -
        sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) 0) ∂μ) ≤
      1 / (2 * Real.sqrt a) * σf := by
  set ra := Real.sqrt a
  have hra_pos : 0 < ra := Real.sqrt_pos.2 ha
  have hpt_sq : ∀ ω, (sqrtObj f c x₀ -
        sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) 0) ^ 2 ≤
      (1 / (4 * a)) * (fEval x₀ (ξ 0 ω) - f x₀) ^ 2 := by
    intro ω
    set fx0 := sqrtObj f c x₀
    set fT0 := Real.sqrt (fEval x₀ (ξ 0 ω) + c)
    have hfx0_ge : ra ≤ fx0 := Real.sqrt_le_sqrt (hfc x₀)
    have hfT0_ge : ra ≤ fT0 := Real.sqrt_le_sqrt (hfEval x₀ (ξ 0 ω))
    have hfx0_nn : 0 ≤ f x₀ + c := (ha.trans_le (hfc x₀)).le
    have hfT0_nn : 0 ≤ fEval x₀ (ξ 0 ω) + c := (ha.trans_le (hfEval x₀ (ξ 0 ω))).le
    have hdiff_eq : (fx0 - fT0) * (fx0 + fT0) = f x₀ - fEval x₀ (ξ 0 ω) := by
      have hsqx : fx0 ^ 2 = f x₀ + c := Real.sq_sqrt hfx0_nn
      have hsqT : fT0 ^ 2 = fEval x₀ (ξ 0 ω) + c := Real.sq_sqrt hfT0_nn
      linarith [show (fx0 - fT0) * (fx0 + fT0) = fx0 ^ 2 - fT0 ^ 2 by ring]
    have hsum_ge : 2 * ra ≤ fx0 + fT0 := by linarith
    have habs_le : |fx0 - fT0| * (2 * ra) ≤ |fEval x₀ (ξ 0 ω) - f x₀| := by
      have hp := mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg (fx0 - fT0))
      have habs : |fx0 - fT0| * (fx0 + fT0) = |fEval x₀ (ξ 0 ω) - f x₀| := by
        rw [← abs_of_nonneg (by linarith : 0 ≤ fx0 + fT0), ← abs_mul, hdiff_eq, abs_sub_comm]
      linarith
    have hsq_prod : (fx0 - fT0) ^ 2 * (4 * a) ≤ (fEval x₀ (ξ 0 ω) - f x₀) ^ 2 := by
      have hsq_abs : (|fx0 - fT0| * (2 * ra)) ^ 2 ≤ |fEval x₀ (ξ 0 ω) - f x₀| ^ 2 :=
        pow_le_pow_left₀ (by positivity) habs_le 2
      have hra_sq : ra ^ 2 = a := Real.sq_sqrt ha.le
      rw [sq_abs] at hsq_abs
      have hlhs_eq : (|fx0 - fT0| * (2 * ra)) ^ 2 = (fx0 - fT0) ^ 2 * (4 * a) := by
        rw [mul_pow, sq_abs]
        calc
          (fx0 - fT0) ^ 2 * (2 * ra) ^ 2 = (fx0 - fT0) ^ 2 * (4 * ra ^ 2) := by ring
          _ = (fx0 - fT0) ^ 2 * (4 * a) := by rw [hra_sq]
      linarith
    have hgoal : (fx0 - fT0) ^ 2 ≤ (1 / (4 * a)) * (fEval x₀ (ξ 0 ω) - f x₀) ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      exact hsq_prod
    simpa only [sgSavTrajR_zero] using hgoal
  have hpt : ∀ ω, (sqrtObj f c x₀ -
        sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) 0) ≤
      Real.sqrt 1 * Real.sqrt ((1 / (4 * a)) * (fEval x₀ (ξ 0 ω) - f x₀) ^ 2) := by
    intro ω
    rw [Real.sqrt_one, one_mul]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (hpt_sq ω))
  have hcs := integral_mul_le_sqrt_mul_sqrt_of_le
    ((integrable_const _).sub hintR₀) (integrable_const (1 : ℝ)) (hintVarF0.const_mul (1 / (4 * a)))
    (fun _ ↦ zero_le_one) (fun _ ↦ by positivity) hpt
  have h1 : ∫ _ : Ω, (1 : ℝ) ∂μ = 1 := by simp
  have h2 : ∫ ω, (1 / (4 * a)) * (fEval x₀ (ξ 0 ω) - f x₀) ^ 2 ∂μ ≤ (1 / (4 * a)) * σf ^ 2 := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hvarF0 (by positivity)
  have hsqrt2 : Real.sqrt (∫ ω, (1 / (4 * a)) * (fEval x₀ (ξ 0 ω) - f x₀) ^ 2 ∂μ) ≤
      1 / (2 * Real.sqrt a) * σf := by
    calc
      Real.sqrt (∫ ω, (1 / (4 * a)) * (fEval x₀ (ξ 0 ω) - f x₀) ^ 2 ∂μ) ≤
          Real.sqrt ((1 / (4 * a)) * σf ^ 2) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt (1 / (4 * a)) * Real.sqrt (σf ^ 2) := Real.sqrt_mul (by positivity) _
      _ = (1 / (2 * Real.sqrt a)) * σf := by
        rw [Real.sqrt_sq hσf, one_div, Real.sqrt_inv,
          show (4 * a : ℝ) = 2 ^ 2 * a by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, one_div]
  rw [h1, Real.sqrt_one, one_mul] at hcs
  exact hcs.trans hsqrt2

/-- **Expectation lower bound formula in Appendix A.3** (`arXiv:2411.06573v1`, line 650):
for `T ≥ 1`,
`𝔼[r_T] ≥ √(f* + c) - C_1 √η - C_2 η - (1 / (2 √a)) σ_f`. -/
theorem sgSav_r_expectation_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Ξ : Type*} {η c a γ σ₀ σf L fStar : ℝ}
    (hη : 0 < η) (ha : 0 < a) (ha_star : a ≤ fStar + c) (hγ : 0 ≤ γ) (hσf : 0 ≤ σf)
    {x₀ : E} {f : E → ℝ} {gradF : E → E}
    {ξ : ℕ → Ω → Ξ} {fEval : E → Ξ → ℝ} {gEval : E → Ξ → E} {T : ℕ} (hT : 0 < T)
    (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hfStar : ∀ x : E, fStar ≤ f x)
    (hfc : ∀ x : E, a ≤ f x + c)
    (hfEval : ∀ x : E, ∀ z : Ξ, a ≤ fEval x z + c)
    (hgrad : ∀ x : E, ‖gradF x‖ ^ 2 ≤ γ ^ 2)
    (hunbiased₀ : ∫ ω, fEval x₀ (ξ 0 ω) ∂μ = f x₀)
    (hvarG : ∀ t < T,
      ∫ ω, ‖gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) -
        gradF (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t)‖ ^ 2 ∂μ ≤ σ₀ ^ 2)
    (hvarF : ∀ t < T,
      ∫ ω, (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) -
        f (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t)) ^ 2 ∂μ ≤ σf ^ 2)
    (hintFT : Integrable (fun ω ↦
      sqrtObj f c (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) T)) μ)
    (hintRT : Integrable (fun ω ↦
      sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) T) μ)
    (hintR₀ : Integrable (fun ω ↦
      sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) 0) μ)
    (hintf₀ : Integrable (fun ω ↦ fEval x₀ (ξ 0 ω)) μ)
    (hintA : ∀ t < T, Integrable (fun ω ↦
      ⟪sqrtObjGrad f gradF c (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t) -
        (1 / (2 * Real.sqrt (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) + c))) •
          gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω),
        sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
        sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t⟫) μ)
    (hintStep : ∀ t < T, Integrable (fun ω ↦
      ‖sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
        sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t‖ ^ 2) μ)
    (hintDiffSq : ∀ t < T, Integrable (fun ω ↦
      ‖sqrtObjGrad f gradF c (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t) -
        (1 / (2 * Real.sqrt (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) + c))) •
          gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω)‖ ^ 2) μ)
    (hintVarF : ∀ t < T, Integrable (fun ω ↦
      (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) -
        f (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t)) ^ 2) μ)
    (hintVarG : ∀ t < T, Integrable (fun ω ↦
      ‖gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) -
        gradF (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t)‖ ^ 2) μ) :
    Real.sqrt (fStar + c) -
        sgSavLowerBoundC1 (f x₀) c a γ σf σ₀ T * Real.sqrt η -
        sgSavLowerBoundC2 L γ fStar c (f x₀) * η -
        1 / (2 * Real.sqrt a) * σf ≤
      ∫ ω, sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) T ∂μ := by
  have hF_smooth := hasLipschitzGrad_sqrtObj hf ha ha_star hγ hfc hfStar hgrad
  let xTraj : ℕ → Ω → E := fun t ω ↦
    sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) t
  let rTraj : ℕ → Ω → ℝ := fun t ω ↦
    sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω)) (fun s y ↦ gEval y (ξ s ω)) t
  let termA : ℕ → Ω → ℝ := fun t ω ↦
    ⟪sqrtObjGrad f gradF c (xTraj t ω) -
        (1 / (2 * Real.sqrt (fEval (xTraj t ω) (ξ t ω) + c))) • gEval (xTraj t ω) (ξ t ω),
      xTraj (t + 1) ω - xTraj t ω⟫
  let termB : ℕ → Ω → ℝ := fun t ω ↦
    ⟪(1 / (2 * Real.sqrt (fEval (xTraj t ω) (ξ t ω) + c))) • gEval (xTraj t ω) (ξ t ω),
      xTraj (t + 1) ω - xTraj t ω⟫
  let termC : ℕ → Ω → ℝ := fun t ω ↦ ‖xTraj (t + 1) ω - xTraj t ω‖ ^ 2
  have hpt_decomp : ∀ ω, sqrtObj f c (xTraj T ω) - sqrtObj f c x₀ ≤
      (∑ t ∈ Finset.range T, termA t ω) + (∑ t ∈ Finset.range T, termB t ω) +
        (sqrtObjSmoothConst L γ fStar c / 2) * (∑ t ∈ Finset.range T, termC t ω) := by
    intro ω
    have htele : (∑ t ∈ Finset.range T, (sqrtObj f c (xTraj (t + 1) ω) - sqrtObj f c (xTraj t ω))) =
        sqrtObj f c (xTraj T ω) - sqrtObj f c x₀ := by
      simpa only [xTraj, sgSavTrajX_zero] using
        Finset.sum_range_sub (fun t ↦ sqrtObj f c (xTraj t ω)) T
    have hstep_le : ∀ t ∈ Finset.range T,
        sqrtObj f c (xTraj (t + 1) ω) - sqrtObj f c (xTraj t ω) ≤
          termA t ω + termB t ω + (sqrtObjSmoothConst L γ fStar c / 2) * termC t ω := by
      intro t _
      have hdesc := hF_smooth.apply_le_add_inner_add_div_norm_sq (xTraj t ω) (xTraj (t + 1) ω)
      have hsplit : ⟪sqrtObjGrad f gradF c (xTraj t ω), xTraj (t + 1) ω - xTraj t ω⟫ =
          termA t ω + termB t ω := by
        simp only [termA, termB, ← inner_add_left, sub_add_cancel]
      linarith
    rw [← htele, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hstep_le
  have hint_sumA : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, termA t ω) μ :=
    integrable_range_sum hintA
  have hsumB_eq : (fun ω ↦ ∑ t ∈ Finset.range T, termB t ω) =
      (fun ω ↦ rTraj T ω - rTraj 0 ω) := by
    ext ω
    have hterm : ∀ t : ℕ, termB t ω = rTraj (t + 1) ω - rTraj t ω := by
      intro t
      have hstep := (sgSavTraj_isSgSavStep hη x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) t (ha.trans_le (hfEval _ _))).2
      simp only [termB, rTraj, xTraj]
      rw [real_inner_smul_left, one_div_mul_eq_div]
      linarith
    simp_rw [hterm]
    exact Finset.sum_range_sub (fun t ↦ rTraj t ω) T
  have hint_sumB : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, termB t ω) μ := by
    rw [hsumB_eq]
    exact hintRT.sub hintR₀
  have hint_sumC : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, termC t ω) μ :=
    integrable_range_sum hintStep
  have hmono := integral_mono (hintFT.sub (integrable_const (sqrtObj f c x₀)))
    ((hint_sumA.add hint_sumB).add (hint_sumC.const_mul _)) hpt_decomp
  have hlhs_eq : ∫ ω, (sqrtObj f c (xTraj T ω) - sqrtObj f c x₀) ∂μ =
      (∫ ω, sqrtObj f c (xTraj T ω) ∂μ) - sqrtObj f c x₀ := by
    rw [integral_sub hintFT (integrable_const _), integral_const, probReal_univ, one_smul]
  have hrhs_eq : ∫ ω, ((∑ t ∈ Finset.range T, termA t ω) +
        (∑ t ∈ Finset.range T, termB t ω) +
        (sqrtObjSmoothConst L γ fStar c / 2) * (∑ t ∈ Finset.range T, termC t ω)) ∂μ =
      (∫ ω, ∑ t ∈ Finset.range T, termA t ω ∂μ) +
        (∫ ω, ∑ t ∈ Finset.range T, termB t ω ∂μ) +
        (sqrtObjSmoothConst L γ fStar c / 2) * (∫ ω, ∑ t ∈ Finset.range T, termC t ω ∂μ) := by
    have h1 := integral_add (hint_sumA.add hint_sumB) (hint_sumC.const_mul
      (sqrtObjSmoothConst L γ fStar c / 2))
    have h2 := integral_add hint_sumA hint_sumB
    have h3 : (∫ ω, (sqrtObjSmoothConst L γ fStar c / 2) * (∑ t ∈ Finset.range T, termC t ω) ∂μ) =
        (sqrtObjSmoothConst L γ fStar c / 2) * (∫ ω, ∑ t ∈ Finset.range T, termC t ω ∂μ) :=
      integral_const_mul _ _
    dsimp only [Pi.add_apply] at h1 h2
    linarith
  have hA := sgSav_lowerBound_termA_le hη ha T hfc hfEval hgrad
    hunbiased₀ hvarG hvarF hintf₀ hintA hintStep hintDiffSq hintVarF hintVarG
  have hB := sgSav_lowerBound_termB_eq hη ha T hfEval hintRT hintR₀
  have hC := sgSav_lowerBound_termC_le (γ := γ) hη ha ha_star T hf hfEval hunbiased₀ hintf₀ hintStep
  have hFT_ge : Real.sqrt (fStar + c) ≤ ∫ ω, sqrtObj f c (xTraj T ω) ∂μ := by
    have hpt_FT : ∀ ω, Real.sqrt (fStar + c) ≤ sqrtObj f c (xTraj T ω) := fun ω ↦
      Real.sqrt_le_sqrt (add_le_add_left (hfStar (xTraj T ω)) c)
    have h1 := integral_mono (integrable_const _) hintFT hpt_FT
    simpa only [integral_const, probReal_univ, one_smul] using h1
  have hdiff0 := exp_sqrtObj_sub_r0_le ha hσf hfc hfEval
    (by simpa only [sgSavTrajX_zero] using hvarF 0 hT)
    hintR₀ (by simpa only [sgSavTrajX_zero] using hintVarF 0 hT)
  have hdiff0_eq : ∫ ω, (sqrtObj f c x₀ - rTraj 0 ω) ∂μ =
      sqrtObj f c x₀ - ∫ ω, rTraj 0 ω ∂μ := by
    rw [integral_sub (integrable_const _) hintR₀, integral_const, probReal_univ, one_smul]
  change (∫ ω, (sqrtObj f c (xTraj T ω) - sqrtObj f c x₀) ∂μ) ≤
    ∫ ω, ((∑ t ∈ Finset.range T, termA t ω) +
      (∑ t ∈ Finset.range T, termB t ω) +
      (sqrtObjSmoothConst L γ fStar c / 2) * (∑ t ∈ Finset.range T, termC t ω)) ∂μ at hmono
  change (∫ ω, (sqrtObj f c x₀ - rTraj 0 ω) ∂μ) ≤ 1 / (2 * Real.sqrt a) * σf at hdiff0
  change (∫ ω, ∑ t ∈ Finset.range T, termA t ω ∂μ) ≤
    sgSavLowerBoundC1 (f x₀) c a γ σf σ₀ T * Real.sqrt η at hA
  change (∫ ω, ∑ t ∈ Finset.range T, termB t ω ∂μ) =
    (∫ ω, rTraj T ω ∂μ) - (∫ ω, rTraj 0 ω ∂μ) at hB
  change (sqrtObjSmoothConst L γ fStar c / 2) * (∫ ω, ∑ t ∈ Finset.range T, termC t ω ∂μ) ≤
    sgSavLowerBoundC2 L γ fStar c (f x₀) * η at hC
  linarith

/-- **Positive lower bound for `𝔼[r_T]`** (Theorem 4.3 `\label{thm:r-strictly-positive-main}`
and Theorem A.4 `\label{thm:r-strictly-positive}` of `arXiv:2411.06573v1`):
under the step-size condition `C_1 √η + C_2 η + C_3 ≤ 0`, the expected SG-SAV auxiliary variable
satisfies `𝔼[r_T] ≥ √a / 2 > 0`. -/
theorem sgSav_r_expectation_lower_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Ξ : Type*} {η c a γ σ₀ σf L fStar : ℝ}
    (hη : 0 < η) (ha : 0 < a) (ha_star : a ≤ fStar + c) (hγ : 0 ≤ γ) (hσf : 0 ≤ σf)
    {x₀ : E} {f : E → ℝ} {gradF : E → E}
    {ξ : ℕ → Ω → Ξ} {fEval : E → Ξ → ℝ} {gEval : E → Ξ → E} {T : ℕ}
    (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hfStar : ∀ x : E, fStar ≤ f x)
    (hfc : ∀ x : E, a ≤ f x + c)
    (hfEval : ∀ x : E, ∀ z : Ξ, a ≤ fEval x z + c)
    (hgrad : ∀ x : E, ‖gradF x‖ ^ 2 ≤ γ ^ 2)
    (hunbiased₀ : ∫ ω, fEval x₀ (ξ 0 ω) ∂μ = f x₀)
    (hvarG : ∀ t < T,
      ∫ ω, ‖gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) -
        gradF (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t)‖ ^ 2 ∂μ ≤ σ₀ ^ 2)
    (hvarF : ∀ t < T,
      ∫ ω, (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) -
        f (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t)) ^ 2 ∂μ ≤ σf ^ 2)
    (hintFT : Integrable (fun ω ↦
      sqrtObj f c (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) T)) μ)
    (hintRT : Integrable (fun ω ↦
      sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) T) μ)
    (hintR₀ : Integrable (fun ω ↦
      sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) 0) μ)
    (hintf₀ : Integrable (fun ω ↦ fEval x₀ (ξ 0 ω)) μ)
    (hintA : ∀ t < T, Integrable (fun ω ↦
      ⟪sqrtObjGrad f gradF c (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t) -
        (1 / (2 * Real.sqrt (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) + c))) •
          gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω),
        sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
        sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t⟫) μ)
    (hintStep : ∀ t < T, Integrable (fun ω ↦
      ‖sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) (t + 1) -
        sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t‖ ^ 2) μ)
    (hintDiffSq : ∀ t < T, Integrable (fun ω ↦
      ‖sqrtObjGrad f gradF c (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t) -
        (1 / (2 * Real.sqrt (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) + c))) •
          gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω)‖ ^ 2) μ)
    (hintVarF : ∀ t < T, Integrable (fun ω ↦
      (fEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) -
        f (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t)) ^ 2) μ)
    (hintVarG : ∀ t < T, Integrable (fun ω ↦
      ‖gEval (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t) (ξ t ω) -
        gradF (sgSavTrajX η c x₀ (fun s y ↦ fEval y (ξ s ω))
          (fun s y ↦ gEval y (ξ s ω)) t)‖ ^ 2) μ)
    (hlr : sgSavLowerBoundC1 (f x₀) c a γ σf σ₀ T * Real.sqrt η +
      sgSavLowerBoundC2 L γ fStar c (f x₀) * η + sgSavLowerBoundC3 a σf ≤ 0) :
    Real.sqrt a / 2 ≤
      ∫ ω, sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) T ∂μ ∧
    0 <
      ∫ ω, sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) T ∂μ := by
  have hsqrt_a_pos : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hge_half : Real.sqrt a / 2 ≤
      ∫ ω, sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
        (fun s y ↦ gEval y (ξ s ω)) T ∂μ := by
    rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · have hpt : ∀ ω, Real.sqrt a / 2 ≤
          sgSavTrajR η c x₀ (fun s y ↦ fEval y (ξ s ω))
            (fun s y ↦ gEval y (ξ s ω)) 0 := by
        intro ω
        simp only [sgSavTrajR_zero]
        have hle : Real.sqrt a ≤ Real.sqrt (fEval x₀ (ξ 0 ω) + c) :=
          Real.sqrt_le_sqrt (hfEval x₀ (ξ 0 ω))
        linarith
      have h1 := integral_mono (integrable_const _) hintR₀ hpt
      simpa only [integral_const, probReal_univ, one_smul] using h1
    · have hge := sgSav_r_expectation_ge hη ha ha_star hγ hσf hTpos
        hf hfStar hfc hfEval hgrad hunbiased₀ hvarG hvarF
        hintFT hintRT hintR₀ hintf₀ hintA hintStep hintDiffSq hintVarF hintVarG
      have hfS_ge : Real.sqrt a ≤ Real.sqrt (fStar + c) := Real.sqrt_le_sqrt ha_star
      rw [sgSavLowerBoundC3_def] at hlr
      linarith
  exact ⟨hge_half, lt_of_lt_of_le (half_pos hsqrt_a_pos) hge_half⟩

end PositiveLowerBound

end Papers.arxiv_2411_06573

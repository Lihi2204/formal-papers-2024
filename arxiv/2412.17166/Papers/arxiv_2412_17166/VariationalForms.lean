module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W. Hager, "Second-order sufficient
   optimality conditions in the calculus of variations", arXiv:2412.17166,
   https://arxiv.org/abs/2412.17166, DOI: https://doi.org/10.1007/s10957-025-02639-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Riccati
public import Papers.arxiv_2412_17166.FunctionSpaces
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Second-Variation Quadratic Forms, Sobolev `H₀¹` Bridges, Legendre Necessity, and Riccati

Second-variation quadratic forms `Ω` and `Γ` on `[0, 1]`, Sobolev `W^{1,2}(0, 1)` and `H₀¹(0, 1)`
bridges, Legendre's necessary condition `P ≥ 0`, and Riccati completion of the square for
William W. Hager, *Second-order sufficient optimality conditions in the calculus of variations*
(`arXiv:2412.17166`).

## Main declarations

* `Papers.«arxiv-2412.17166».hessianQuadForm`,
  `Papers.«arxiv-2412.17166».hessianQuadForm_def`,
  `Papers.«arxiv-2412.17166».hessianQuadForm_congr`,
  `Papers.«arxiv-2412.17166».reducedQuadForm`,
  `Papers.«arxiv-2412.17166».reducedQuadForm_def`,
  `Papers.«arxiv-2412.17166».reducedQuadForm_congr`,
  `Papers.«arxiv-2412.17166».reducedQuadForm_eq_integral_deriv`,
  `Papers.«arxiv-2412.17166».sobolevQuadForm`,
  `Papers.«arxiv-2412.17166».sobolevQuadForm_def`,
  `Papers.«arxiv-2412.17166».continuous_sobolevQuadForm`: quadratic forms `Ω` and `Γ` on `C¹` and
  `W^{1,2}(0, 1)`.
* `Papers.«arxiv-2412.17166».w1pRep`, `Papers.«arxiv-2412.17166».w1pRep_def`,
  `Papers.«arxiv-2412.17166».absolutelyContinuousOnInterval_w1pRep`,
  `Papers.«arxiv-2412.17166».value_ae_eq_w1pRep`,
  `Papers.«arxiv-2412.17166».gradient_ae_eq_deriv_w1pRep`,
  `Papers.«arxiv-2412.17166».memLp_deriv_w1pRep`,
  `Papers.«arxiv-2412.17166».w1pRep_endpoints_of_mem_w1p0Submodule`,
  `Papers.«arxiv-2412.17166».sobolevQuadForm_eq_integral_w1pRep`,
  `Papers.«arxiv-2412.17166».sobolevNormSq_eq_integral`,
  `Papers.«arxiv-2412.17166».sobolevNormSq_eq_integral_w1pRep`,
  `Papers.«arxiv-2412.17166».w1pOfAC`, `Papers.«arxiv-2412.17166».w1pOfAC_mem_w1p0Submodule`,
  `Papers.«arxiv-2412.17166».sobolevQuadForm_w1pOfAC`,
  `Papers.«arxiv-2412.17166».norm_sq_w1pOfAC`,
  `Papers.«arxiv-2412.17166».absolutelyContinuousOnInterval_of_contDiffOn`,
  `Papers.«arxiv-2412.17166».memLp_deriv_of_contDiffOn`,
  `Papers.«arxiv-2412.17166».w1pOfC1`, `Papers.«arxiv-2412.17166».w1pOfC1_mem_w1p0Submodule`,
  `Papers.«arxiv-2412.17166».sobolevQuadForm_w1pOfC1`,
  `Papers.«arxiv-2412.17166».norm_sq_w1pOfC1`: `H₀¹(0, 1)` representatives and lifts.
* `Papers.«arxiv-2412.17166».hessianQuadForm_eq_reducedQuadForm`,
  `Papers.«arxiv-2412.17166».legendre_nonneg_of_hessianQuadForm_nonneg`,
  `Papers.«arxiv-2412.17166».legendre_nonneg_of_reducedQuadForm_nonneg`,
  `Papers.«arxiv-2412.17166».IsPaperRiccatiSol`,
  `Papers.«arxiv-2412.17166».isPaperRiccatiSol_def`,
  `Papers.«arxiv-2412.17166».isPaperRiccatiSol_iff`,
  `Papers.«arxiv-2412.17166».isPaperRiccatiSol_iff_isRiccatiSolOn`,
  `Papers.«arxiv-2412.17166».reducedQuadForm_eq_integral_sq_of_riccati`,
  `Papers.«arxiv-2412.17166».reducedQuadForm_nonneg_of_riccati`,
  `Papers.«arxiv-2412.17166».reducedQuadForm_eq_zero_iff_of_riccati`,
  `Papers.«arxiv-2412.17166».sobolevQuadForm_eq_integral_sq_of_riccati`: integration-by-parts
  reduction, Legendre necessity, and Riccati completion of the square.

## Source correspondence

Read against `main.tex` (`arXiv:2412.17166`):

* `\label{compressedOmega}` and `\label{Gamma-def}` (lines 172–208):
  `Papers.«arxiv-2412.17166».hessianQuadForm`, `Papers.«arxiv-2412.17166».reducedQuadForm`,
  `Papers.«arxiv-2412.17166».sobolevQuadForm`,
  `Papers.«arxiv-2412.17166».hessianQuadForm_eq_reducedQuadForm`.
* Legendre necessary condition (lines 210–211):
  `Papers.«arxiv-2412.17166».legendre_nonneg_of_hessianQuadForm_nonneg`,
  `Papers.«arxiv-2412.17166».legendre_nonneg_of_reducedQuadForm_nonneg`.
* `\label{R}` and `\label{S}` (lines 212–235):
  `Papers.«arxiv-2412.17166».IsPaperRiccatiSol`,
  `Papers.«arxiv-2412.17166».reducedQuadForm_eq_integral_sq_of_riccati`,
  `Papers.«arxiv-2412.17166».reducedQuadForm_nonneg_of_riccati`,
  `Papers.«arxiv-2412.17166».reducedQuadForm_eq_zero_iff_of_riccati`,
  `Papers.«arxiv-2412.17166».sobolevQuadForm_eq_integral_sq_of_riccati`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_17166

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Topology

private theorem h01_le : (0 : ℝ) ≤ 1 := zero_le_one
private theorem h01_lt : (0 : ℝ) < 1 := zero_lt_one

/-! ### 1. Quadratic forms `Ω` and `Γ`, Sobolev `H₀¹` bridges, Legendre necessity, and Riccati -/

/-- The full second-variation Hessian quadratic form `Ω(h)`. -/
def hessianQuadForm (P R Q₀ : ℝ → ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    (P x * derivWithin h (Icc 0 1) x ^ 2 +
      2 * R x * derivWithin h (Icc 0 1) x * h x + Q₀ x * h x ^ 2)
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».hessianQuadForm`. -/
theorem hessianQuadForm_def (P R Q₀ : ℝ → ℝ) (h : ℝ → ℝ) :
    hessianQuadForm P R Q₀ h =
      ∫ x in (0 : ℝ)..1,
        (P x * derivWithin h (Icc 0 1) x ^ 2 +
          2 * R x * derivWithin h (Icc 0 1) x * h x + Q₀ x * h x ^ 2) := by rfl

/-- `Papers.«arxiv-2412.17166».hessianQuadForm` depends only on the values of `h` on `[0, 1]`. -/
theorem hessianQuadForm_congr {P R Q₀ h₁ h₂ : ℝ → ℝ} (heq : EqOn h₁ h₂ (Icc 0 1)) :
    hessianQuadForm P R Q₀ h₁ = hessianQuadForm P R Q₀ h₂ := by
  rw [hessianQuadForm_def, hessianQuadForm_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le h01_le] at hx; rw [derivWithin_congr heq (heq hx), heq hx]

/-- The reduced quadratic form `Γ(h) = ∫ x in 0..1, (P x * h'(x)² + Q x * h(x)²)`. -/
def reducedQuadForm (P Q : ℝ → ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (P x * derivWithin h (Icc 0 1) x ^ 2 + Q x * h x ^ 2)
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».reducedQuadForm`. -/
theorem reducedQuadForm_def (P Q : ℝ → ℝ) (h : ℝ → ℝ) :
    reducedQuadForm P Q h =
      ∫ x in (0 : ℝ)..1, (P x * derivWithin h (Icc 0 1) x ^ 2 + Q x * h x ^ 2) := by rfl

/-- `Papers.«arxiv-2412.17166».reducedQuadForm` depends only on the values of `h` on `[0, 1]`. -/
theorem reducedQuadForm_congr {P Q h₁ h₂ : ℝ → ℝ} (heq : EqOn h₁ h₂ (Icc 0 1)) :
    reducedQuadForm P Q h₁ = reducedQuadForm P Q h₂ := by
  rw [reducedQuadForm_def, reducedQuadForm_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le h01_le] at hx; rw [derivWithin_congr heq (heq hx), heq hx]

/-- `Papers.«arxiv-2412.17166».reducedQuadForm` agrees with the ordinary-derivative integral on
`[0, 1]`. -/
theorem reducedQuadForm_eq_integral_deriv (P Q h : ℝ → ℝ) :
    reducedQuadForm P Q h = ∫ x in (0 : ℝ)..1, (P x * deriv h x ^ 2 + Q x * h x ^ 2) := by
  rw [reducedQuadForm_def]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(Ioo_ae_eq_Ioc : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc 0 1).mem_iff]
    with x hx hxIoc
  have hxIoo : x ∈ Ioo (0 : ℝ) 1 := hx.2 (uIoc_of_le h01_le ▸ hxIoc)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hxIoo.1 hxIoo.2)]

/-- The Sobolev quadratic form `Γ(u)` on `W^{1,2}(0, 1)`. -/
def sobolevQuadForm (P Q : ℝ → ℝ) (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) : ℝ :=
  ∫ x in (0 : ℝ)..1, (P x * TauCeti.W1p.gradient u x ^ 2 + Q x * TauCeti.W1p.value u x ^ 2)
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».sobolevQuadForm`. -/
theorem sobolevQuadForm_def (P Q : ℝ → ℝ) (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    sobolevQuadForm P Q u =
      ∫ x in (0 : ℝ)..1,
        (P x * TauCeti.W1p.gradient u x ^ 2 + Q x * TauCeti.W1p.value u x ^ 2) := by rfl

private theorem integral_lp_sq_eq_norm_sq {μ : Measure ℝ} (f : Lp ℝ 2 μ) :
    ∫ x, f x ^ 2 ∂μ = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])

private theorem integrableOn_mul_lp_sq {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1))
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun x ↦ c x * f x ^ 2) (Ioo (0 : ℝ) 1) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hf_sq : Integrable (fun x ↦ f x ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp f).norm.integrable_sq
  refine hf_sq.bdd_mul (c := M)
    ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hM x (Ioo_subset_Icc_self hx)

private theorem continuous_integral_mul_sq {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) :
    Continuous (fun f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) ↦
      ∫ x in (0 : ℝ)..1, c x * f x ^ 2) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  set B : ℝ := max M 0 + 1; have hB_pos : 0 < B := by positivity
  refine continuous_iff_continuousAt.mpr fun g ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  set η : ℝ := ε / (4 * B * (‖g‖ ^ 2 + 1)); have hη_pos : 0 < η := div_pos hε (by positivity)
  set C : ℝ := B * (η⁻¹ + 1); have hC_pos : 0 < C := mul_pos hB_pos (by positivity)
  refine ⟨min 1 (ε / (2 * C)), lt_min zero_lt_one (div_pos hε (by positivity)), fun f hf_dist ↦ ?_⟩
  have hf_lt1 : ‖f - g‖ < 1 := (dist_eq_norm f g ▸ hf_dist).trans_le (min_le_left _ _)
  have hf_ltε : ‖f - g‖ < ε / (2 * C) := (dist_eq_norm f g ▸ hf_dist).trans_le (min_le_right _ _)
  have hint_f : IntervalIntegrable (fun x ↦ c x * f x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h01_le).2 (integrableOn_mul_lp_sq hc f)
  have hint_g : IntervalIntegrable (fun x ↦ c x * g x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h01_le).2 (integrableOn_mul_lp_sq hc g)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_f hint_g,
    intervalIntegral.integral_of_le h01_le, integral_Ioc_eq_integral_Ioo]
  let d : Lp ℝ 2 μ := f - g
  have hg_sq : Integrable (fun x ↦ g x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp g).norm.integrable_sq
  have hd_sq : Integrable (fun x ↦ d x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp d).norm.integrable_sq
  have hdom_int : Integrable (fun x ↦ B * η * g x ^ 2 + C * d x ^ 2) μ :=
    (hg_sq.const_mul (B * η)).add (hd_sq.const_mul C)
  have hdiff_int : Integrable (fun x ↦ c x * f x ^ 2 - c x * g x ^ 2) μ :=
    (integrableOn_mul_lp_sq hc f).sub (integrableOn_mul_lp_sq hc g)
  have hae_bound : ∀ᵐ x ∂μ,
      ‖c x * f x ^ 2 - c x * g x ^ 2‖ ≤ B * η * g x ^ 2 + C * d x ^ 2 := by
    filter_upwards [Lp.coeFn_sub f g, ae_restrict_mem measurableSet_Ioo] with x hsub hx
    have hcx : |c x| ≤ B := (Real.norm_eq_abs _ ▸ hM x (Ioo_subset_Icc_self hx)).trans
      ((le_max_left M 0).trans (by linarith))
    have hfx : f x = g x + d x := by have hdx : d x = f x - g x := hsub; linarith
    have hquad : |f x ^ 2 - g x ^ 2| ≤ η * g x ^ 2 + (η⁻¹ + 1) * d x ^ 2 := by
      rw [hfx]
      have hmul : 2 * η * |g x * d x| ≤ η ^ 2 * g x ^ 2 + d x ^ 2 := by
        rcases le_total 0 (g x * d x) with hp | hn
        · rw [abs_of_nonneg hp]; nlinarith [sq_nonneg (η * g x - d x)]
        · rw [abs_of_nonpos hn]; nlinarith [sq_nonneg (η * g x + d x)]
      have hscaled := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hη_pos.le)
      have hs1 : η⁻¹ * (2 * η * |g x * d x|) = 2 * |g x * d x| := by field_simp [hη_pos.ne']
      have hs2 : η⁻¹ * (η ^ 2 * g x ^ 2 + d x ^ 2) = η * g x ^ 2 + η⁻¹ * d x ^ 2 := by
        field_simp [hη_pos.ne']
      have htri : |(g x + d x) ^ 2 - g x ^ 2| ≤ 2 * |g x * d x| + d x ^ 2 := by
        rw [show (g x + d x) ^ 2 - g x ^ 2 = 2 * (g x * d x) + d x ^ 2 by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg (d x))]
      linarith
    rw [show c x * f x ^ 2 - c x * g x ^ 2 = c x * (f x ^ 2 - g x ^ 2) by ring,
      Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hcx hquad (abs_nonneg _) hB_pos.le).trans_eq (by dsimp [C]; ring)
  have hnorm_int := (MeasureTheory.norm_integral_le_integral_norm _).trans
    (integral_mono_ae hdiff_int.norm hdom_int hae_bound)
  rw [Real.norm_eq_abs, integral_add (hg_sq.const_mul (B * η)) (hd_sq.const_mul C),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_lp_sq_eq_norm_sq g, integral_lp_sq_eq_norm_sq d] at hnorm_int
  have hterm1 : B * η * ‖g‖ ^ 2 < ε / 2 := by
    have hbη : 0 ≤ B * η := by positivity
    have heq : B * η * (‖g‖ ^ 2 + 1) = ε / 4 := by
      dsimp [η]; field_simp [hB_pos.ne', (by positivity : (‖g‖ ^ 2 + 1 : ℝ) ≠ 0)]
    nlinarith
  have hd_sq_le : ‖d‖ ^ 2 ≤ ‖d‖ := by nlinarith [norm_nonneg d, hf_lt1]
  have hterm2 : C * ‖d‖ ^ 2 < ε / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hd_sq_le hC_pos.le,
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp hf_ltε]
  linarith

/-- Continuity of `sobolevQuadForm P Q` on `W^{1,2}(0, 1)` for continuous `P` and `Q`. -/
theorem continuous_sobolevQuadForm {P Q : ℝ → ℝ}
    (hP : ContinuousOn P (Icc 0 1)) (hQ : ContinuousOn Q (Icc 0 1)) :
    Continuous (sobolevQuadForm P Q) := by
  let Ω : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  have heq : sobolevQuadForm P Q =
      fun u : TauCeti.W1p volume Ω 2 ↦
        (∫ x in (0 : ℝ)..1, P x * (TauCeti.W1p.gradientL u) x ^ 2) +
          (∫ x in (0 : ℝ)..1, Q x * (TauCeti.W1p.valueL u) x ^ 2) := by
    ext u; rw [sobolevQuadForm_def, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]
    exact intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le h01_le).2
        (integrableOn_mul_lp_sq hP (TauCeti.W1p.gradient u)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le h01_le).2
        (integrableOn_mul_lp_sq hQ (TauCeti.W1p.value u)))
  rw [heq]
  exact ((continuous_integral_mul_sq hP).comp TauCeti.W1p.gradientL.continuous).add
    ((continuous_integral_mul_sq hQ).comp TauCeti.W1p.valueL.continuous)

/-- Canonical absolutely continuous representative on `[0, 1]` of `u ∈ W^{1,2}(0, 1)`. -/
def w1pRep (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (x : ℝ) : ℝ :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one x)
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».w1pRep`. -/
theorem w1pRep_def (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) (x : ℝ) :
    w1pRep u x =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one x) := by rfl

/-- The representative `w1pRep u` is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_w1pRep
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    AbsolutelyContinuousOnInterval (w1pRep u) 0 1 :=
  TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL h01_lt u

/-- On `(0, 1)`, `TauCeti.W1p.value u` agrees almost everywhere with `w1pRep u`. -/
theorem value_ae_eq_w1pRep (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] w1pRep u :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL h01_lt u

/-- On `(0, 1)`, `TauCeti.W1p.gradient u` agrees almost everywhere with `deriv (w1pRep u)`. -/
theorem gradient_ae_eq_deriv_w1pRep (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    TauCeti.W1p.gradient u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv (w1pRep u) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL h01_lt u] with t ht htIoo
  exact (ht (uIoc_of_le h01_le ▸ Ioo_subset_Ioc_self htIoo)).deriv.symm

/-- The classical derivative `deriv (w1pRep u)` belongs to `L²(0, 1)`. -/
theorem memLp_deriv_w1pRep (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    MemLp (deriv (w1pRep u)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (Lp.memLp (TauCeti.W1p.gradient u)).ae_eq (gradient_ae_eq_deriv_w1pRep u)

/-- For `u ∈ H₀¹(0, 1)`, the continuous representative `w1pRep u` vanishes at `0` and `1`. -/
theorem w1pRep_endpoints_of_mem_w1p0Submodule
    {u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hu : u ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    w1pRep u 0 = 0 ∧ w1pRep u 1 = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule h01_lt hu
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  exact ⟨by simpa only [w1pRep_def, projIcc_of_mem h01_le (left_mem_Icc.mpr h01_le)] using
      (congrArg Prod.fst htr).trans Prod.fst_zero,
    by simpa only [w1pRep_def, projIcc_of_mem h01_le (right_mem_Icc.mpr h01_le)] using
      (congrArg Prod.snd htr).trans Prod.snd_zero⟩

/-- Evaluating `sobolevQuadForm P Q u` via `w1pRep u`. -/
theorem sobolevQuadForm_eq_integral_w1pRep (P Q : ℝ → ℝ)
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    sobolevQuadForm P Q u =
      ∫ x in (0 : ℝ)..1, (P x * deriv (w1pRep u) x ^ 2 + Q x * w1pRep u x ^ 2) := by
  rw [sobolevQuadForm_def, intervalIntegral.integral_of_le h01_le,
    intervalIntegral.integral_of_le h01_le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [value_ae_eq_w1pRep u, gradient_ae_eq_deriv_w1pRep u] with x hv hg
  rw [hv, hg]

/-- Squared `W^{1,2}` norm identity `∫ x in 0..1, (gradient u x ^ 2 + value u x ^ 2) = ‖u‖ ^ 2`. -/
theorem sobolevNormSq_eq_integral (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient u x ^ 2 + TauCeti.W1p.value u x ^ 2) = ‖u‖ ^ 2 := by
  let Ω : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  have hg_int : Integrable (fun x ↦ TauCeti.W1p.gradient u x ^ 2) (volume.restrict Ω) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
  have hv_int : Integrable (fun x ↦ TauCeti.W1p.value u x ^ 2) (volume.restrict Ω) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (TauCeti.W1p.value u)).norm.integrable_sq
  rw [intervalIntegral.integral_of_le h01_le, integral_Ioc_eq_integral_Ioo]
  change ∫ x, (TauCeti.W1p.gradient u x ^ 2 + TauCeti.W1p.value u x ^ 2) ∂volume.restrict Ω =
    ‖u‖ ^ 2
  rw [integral_add hg_int hv_int, integral_lp_sq_eq_norm_sq (TauCeti.W1p.gradient u),
    integral_lp_sq_eq_norm_sq (TauCeti.W1p.value u),
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u, add_comm]

/-- Squared `W^{1,2}` norm of `u` expressed via `w1pRep u` and `deriv (w1pRep u)`. -/
theorem sobolevNormSq_eq_integral_w1pRep (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    ∫ x in (0 : ℝ)..1, (deriv (w1pRep u) x ^ 2 + w1pRep u x ^ 2) = ‖u‖ ^ 2 := by
  have h1 := sobolevQuadForm_eq_integral_w1pRep 1 1 u
  simp only [sobolevQuadForm_def, Pi.one_apply, one_mul] at h1
  rw [← h1, sobolevNormSq_eq_integral u]

/-- Sobolev lift of an absolutely continuous `h` on `[0, 1]` with `L²` derivative. -/
def w1pOfAC {h : ℝ → ℝ} (hh : AbsolutelyContinuousOnInterval h 0 1)
    (hdh : MemLp (deriv h) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  (hh.exists_w1p_value_gradient_ae_eq hdh).choose
/-- Almost-everywhere agreement of `W1p.value (w1pOfAC hh hdh)` with `h` on `(0, 1)`. -/
theorem value_w1pOfAC_ae {h : ℝ → ℝ} (hh : AbsolutelyContinuousOnInterval h 0 1)
    (hdh : MemLp (deriv h) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    TauCeti.W1p.value (w1pOfAC hh hdh) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] h :=
  (hh.exists_w1p_value_gradient_ae_eq hdh).choose_spec.1
/-- Almost-everywhere agreement of `W1p.gradient (w1pOfAC hh hdh)` with `deriv h` on `(0, 1)`. -/
theorem gradient_w1pOfAC_ae {h : ℝ → ℝ} (hh : AbsolutelyContinuousOnInterval h 0 1)
    (hdh : MemLp (deriv h) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    TauCeti.W1p.gradient (w1pOfAC hh hdh) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv h :=
  (hh.exists_w1p_value_gradient_ae_eq hdh).choose_spec.2

/-- If `h` is absolutely continuous on `[0, 1]` with `h 0 = 0`, `h 1 = 0`, and `deriv h ∈ L²(0, 1)`,
then `w1pOfAC hh hdh ∈ H₀¹(0, 1)`. -/
theorem w1pOfAC_mem_w1p0Submodule {h : ℝ → ℝ} (hh : AbsolutelyContinuousOnInterval h 0 1)
    (hdh : MemLp (deriv h) 2 (volume.restrict (Ioo (0 : ℝ) 1))) (hh0 : h 0 = 0) (hh1 : h 1 = 0) :
    w1pOfAC hh hdh ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
  let wMap : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ h t.val, (uIcc_of_le h01_le ▸ hh.continuousOn).domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL h01_lt (w1pOfAC hh hdh) = wMap := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff h01_lt _ wMap).2
    filter_upwards [value_w1pOfAC_ae hh hdh, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [projIcc_of_mem h01_le (Ioo_subset_Icc_self hmem)]; exact ht
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) h01_lt,
    TauCeti.W1p.intervalTraceL_apply, hrep]
  exact Prod.ext hh0 hh1

/-- On `w1pOfAC hh hdh`, `sobolevQuadForm P Q` agrees with the classical quadratic integral. -/
theorem sobolevQuadForm_w1pOfAC (P Q : ℝ → ℝ) {h : ℝ → ℝ}
    (hh : AbsolutelyContinuousOnInterval h 0 1)
    (hdh : MemLp (deriv h) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    sobolevQuadForm P Q (w1pOfAC hh hdh) =
      ∫ x in (0 : ℝ)..1, (P x * deriv h x ^ 2 + Q x * h x ^ 2) := by
  rw [sobolevQuadForm_def, intervalIntegral.integral_of_le h01_le,
    intervalIntegral.integral_of_le h01_le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [value_w1pOfAC_ae hh hdh, gradient_w1pOfAC_ae hh hdh] with x hv hg
  rw [hv, hg]

/-- Squared `W^{1,2}` norm of `w1pOfAC hh hdh`. -/
theorem norm_sq_w1pOfAC {h : ℝ → ℝ} (hh : AbsolutelyContinuousOnInterval h 0 1)
    (hdh : MemLp (deriv h) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖w1pOfAC hh hdh‖ ^ 2 = ∫ x in (0 : ℝ)..1, (deriv h x ^ 2 + h x ^ 2) := by
  rw [← sobolevNormSq_eq_integral]
  simpa only [sobolevQuadForm_def, Pi.one_apply, one_mul] using sobolevQuadForm_w1pOfAC 1 1 hh hdh

/-- Every `C¹` function on `[0, 1]` is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_of_contDiffOn {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 1 h (Icc 0 1)) : AbsolutelyContinuousOnInterval h 0 1 := by
  refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (f' := derivWithin h (Icc 0 1)) (s := ∅)
    (uIcc_of_le h01_le ▸ hh.continuousOn) countable_empty (fun t ht ↦ ?_)
    ((hh.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl).intervalIntegrable_of_Icc
      (μ := volume) h01_le)
  have htIoo : t ∈ Ioo (0 : ℝ) 1 := by
    simpa only [min_eq_left h01_le, max_eq_right h01_le, sdiff_empty] using ht
  exact (hh.differentiableOn one_ne_zero t (Ioo_subset_Icc_self htIoo)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds htIoo.1 htIoo.2)

/-- For any `C¹` function `h` on `[0, 1]`, `deriv h` belongs to `L²(0, 1)`. -/
theorem memLp_deriv_of_contDiffOn {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 1)) :
    MemLp (deriv h) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hc := hh.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hdw : MemLp (derivWithin h (Icc 0 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine MemLp.of_bound ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hM t (Ioo_subset_Icc_self ht)
  refine hdw.ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

/-- Sobolev lift of a `C¹` function `h` on `[0, 1]` to `W^{1,2}(0, 1)`. -/
def w1pOfC1 {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 1)) :
    TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  w1pOfAC (absolutelyContinuousOnInterval_of_contDiffOn hh) (memLp_deriv_of_contDiffOn hh)
/-- If `h ∈ C¹([0, 1])` with `h 0 = 0` and `h 1 = 0`, then `w1pOfC1 hh ∈ H₀¹(0, 1)`. -/
theorem w1pOfC1_mem_w1p0Submodule {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 1))
    (hh0 : h 0 = 0) (hh1 : h 1 = 0) :
    w1pOfC1 hh ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  w1pOfAC_mem_w1p0Submodule (absolutelyContinuousOnInterval_of_contDiffOn hh)
    (memLp_deriv_of_contDiffOn hh) hh0 hh1
/-- On `w1pOfC1 hh`, `sobolevQuadForm P Q` equals `reducedQuadForm P Q h`. -/
theorem sobolevQuadForm_w1pOfC1 (P Q : ℝ → ℝ) {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 1)) :
    sobolevQuadForm P Q (w1pOfC1 hh) = reducedQuadForm P Q h := by
  rw [w1pOfC1, sobolevQuadForm_w1pOfAC, reducedQuadForm_eq_integral_deriv]
/-- Squared `W^{1,2}` norm of `w1pOfC1 hh`. -/
theorem norm_sq_w1pOfC1 {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Icc 0 1)) :
    ‖w1pOfC1 hh‖ ^ 2 = ∫ x in (0 : ℝ)..1, (derivWithin h (Icc 0 1) x ^ 2 + h x ^ 2) := by
  rw [w1pOfC1, norm_sq_w1pOfAC]
  simpa only [reducedQuadForm_def, Pi.one_apply, one_mul] using
    (reducedQuadForm_eq_integral_deriv 1 1 h).symm

private theorem integral_deriv_mul_sq_eq_zero {A A' h : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hA' : ContinuousOn A' (Icc 0 1))
    (hdA : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt A (A' x) (Icc 0 1) x)
    (hh : ContDiffOn ℝ 1 h (Icc 0 1)) (hh0 : h 0 = 0) (hh1 : h 1 = 0) :
    ∫ x in (0 : ℝ)..1, (A' x * h x ^ 2 + 2 * A x * derivWithin h (Icc 0 1) x * h x) = 0 := by
  have hh' := hh.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl
  have h2 : ContinuousOn (fun x ↦ 2 * A x * derivWithin h (Icc 0 1) x * h x) (Icc 0 1) :=
    (((continuousOn_const.mul hA).mul hh').mul hh.continuousOn)
  have hint : IntervalIntegrable
      (fun x ↦ A' x * h x ^ 2 + 2 * A x * derivWithin h (Icc 0 1) x * h x) volume 0 1 :=
    ((hA'.mul (hh.continuousOn.pow 2)).add h2).intervalIntegrable_of_Icc h01_le
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ A t * (h t * h t))
      (A' x * h x ^ 2 + 2 * A x * derivWithin h (Icc 0 1) x * h x) x := fun x hx ↦ by
    have hxIcc := Ioo_subset_Icc_self hx
    have hdh := (hh.differentiableOn one_ne_zero x hxIcc).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
    exact (((hdA x hxIcc).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).fun_mul
      (hdh.fun_mul hdh)).congr_deriv (by ring)
  have hcont : ContinuousOn (fun t ↦ A t * (h t * h t)) (Icc 0 1) :=
    hA.mul (hh.continuousOn.mul hh.continuousOn)
  simpa only [hh0, hh1, mul_zero, sub_self] using
    integral_eq_sub_of_hasDerivAt_of_le h01_le hcont hderiv hint

/-- **Integration-by-parts reduction of `Ω` to `Γ`**. -/
theorem hessianQuadForm_eq_reducedQuadForm {P R Q₀ h : ℝ → ℝ}
    (hP : ContinuousOn P (Icc 0 1)) (hR : ContDiffOn ℝ 1 R (Icc 0 1))
    (hQ₀ : ContinuousOn Q₀ (Icc 0 1)) (hh : ContDiffOn ℝ 1 h (Icc 0 1))
    (hh0 : h 0 = 0) (hh1 : h 1 = 0) :
    hessianQuadForm P R Q₀ h =
      reducedQuadForm P (fun x ↦ Q₀ x - derivWithin R (Icc 0 1) x) h := by
  have hh' := hh.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl
  have hR' := hR.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl
  have h2R : ContinuousOn (fun x ↦ 2 * R x * derivWithin h (Icc 0 1) x * h x) (Icc 0 1) :=
    (((continuousOn_const.mul hR.continuousOn).mul hh').mul hh.continuousOn)
  have hintP : IntervalIntegrable (fun x ↦ P x * derivWithin h (Icc 0 1) x ^ 2) volume 0 1 :=
    (hP.mul (hh'.pow 2)).intervalIntegrable_of_Icc h01_le
  have hintR := h2R.intervalIntegrable_of_Icc (μ := volume) h01_le
  have hintQ : IntervalIntegrable (fun x ↦ Q₀ x * h x ^ 2) volume 0 1 :=
    (hQ₀.mul (hh.continuousOn.pow 2)).intervalIntegrable_of_Icc h01_le
  have hintR' : IntervalIntegrable (fun x ↦ derivWithin R (Icc 0 1) x * h x ^ 2) volume 0 1 :=
    (hR'.mul (hh.continuousOn.pow 2)).intervalIntegrable_of_Icc h01_le
  have hibp := integral_deriv_mul_sq_eq_zero hR.continuousOn hR'
    (fun x hx ↦ (hR.differentiableOn one_ne_zero x hx).hasDerivWithinAt) hh hh0 hh1
  rw [intervalIntegral.integral_add hintR' hintR] at hibp
  have hrhs_congr : reducedQuadForm P (fun x ↦ Q₀ x - derivWithin R (Icc 0 1) x) h =
      ∫ x in (0 : ℝ)..1, ((P x * derivWithin h (Icc 0 1) x ^ 2 + Q₀ x * h x ^ 2) -
        derivWithin R (Icc 0 1) x * h x ^ 2) := by
    rw [reducedQuadForm_def]; exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hessianQuadForm_def, hrhs_congr, intervalIntegral.integral_add (hintP.add hintR) hintQ,
    intervalIntegral.integral_add hintP hintR,
    intervalIntegral.integral_sub (hintP.add hintQ) hintR',
    intervalIntegral.integral_add hintP hintQ]; linarith

private def bumpUnit (t : ℝ) : ℝ :=
  (projIcc 0 1 zero_le_one t : ℝ) ^ 2 * (1 - (projIcc 0 1 zero_le_one t : ℝ)) ^ 2
private def bumpUnitDeriv (t : ℝ) : ℝ :=
  2 * (projIcc 0 1 zero_le_one t : ℝ) * (1 - (projIcc 0 1 zero_le_one t : ℝ)) *
    (1 - 2 * (projIcc 0 1 zero_le_one t : ℝ))
private theorem bumpUnit_of_le_zero {t : ℝ} (ht : t ≤ 0) : bumpUnit t = 0 := by
  simp [bumpUnit, coe_projIcc, min_eq_right (ht.trans h01_le), max_eq_left ht]
private theorem bumpUnit_of_one_le {t : ℝ} (ht : 1 ≤ t) : bumpUnit t = 0 := by
  simp [bumpUnit, coe_projIcc, min_eq_left ht]
private theorem bumpUnit_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bumpUnit t = t ^ 2 * (1 - t) ^ 2 := by
  simp [bumpUnit, coe_projIcc, min_eq_right ht.2, max_eq_right ht.1]
private theorem bumpUnitDeriv_of_le_zero {t : ℝ} (ht : t ≤ 0) : bumpUnitDeriv t = 0 := by
  simp [bumpUnitDeriv, coe_projIcc, min_eq_right (ht.trans h01_le), max_eq_left ht]
private theorem bumpUnitDeriv_of_one_le {t : ℝ} (ht : 1 ≤ t) : bumpUnitDeriv t = 0 := by
  simp [bumpUnitDeriv, coe_projIcc, min_eq_left ht]
private theorem bumpUnitDeriv_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bumpUnitDeriv t = 2 * t * (1 - t) * (1 - 2 * t) := by
  simp [bumpUnitDeriv, coe_projIcc, min_eq_right ht.2, max_eq_right ht.1]

private theorem hasDerivAt_bumpUnit (t : ℝ) : HasDerivAt bumpUnit (bumpUnitDeriv t) t := by
  have hpoly : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ u ^ 2 * (1 - u) ^ 2) (2 * s * (1 - s) * (1 - 2 * s)) s := fun s ↦ by
    have hu2 : HasDerivAt (fun u : ℝ ↦ u * u) (2 * s) s :=
      ((hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)).congr_deriv (by ring)
    have hv : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s :=
      ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
    have hv2 : HasDerivAt (fun u : ℝ ↦ (1 - u) * (1 - u)) (-2 * (1 - s)) s :=
      (hv.fun_mul hv).congr_deriv (by ring)
    exact ((hu2.fun_mul hv2).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by dsimp only; ring)).congr_deriv (by ring)
  rcases lt_trichotomy t 0 with ht0 | rfl | ht_pos
  · rw [bumpUnitDeriv_of_le_zero ht0.le]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds ht0] with s hs using bumpUnit_of_le_zero (le_of_lt hs)
  · rw [bumpUnitDeriv_of_le_zero le_rfl, ← hasDerivWithinAt_univ, ← @Iic_union_Ici ℝ _ 0]
    have hleft : HasDerivWithinAt bumpUnit 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun _ hs ↦ bumpUnit_of_le_zero hs) (bumpUnit_of_le_zero le_rfl)
    have hIcc : HasDerivWithinAt bumpUnit 0 (Icc 0 1) 0 :=
      (((hpoly 0).hasDerivWithinAt (s := Icc 0 1)).congr
        (fun _ hs ↦ bumpUnit_of_mem hs) (bumpUnit_of_mem ⟨le_rfl, h01_le⟩)).congr_deriv (by ring)
    exact hleft.union (hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE h01_lt))
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht_gt1
    · rw [bumpUnitDeriv_of_mem ⟨ht_pos.le, ht1.le⟩]
      refine (hpoly t).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht_pos, ht1⟩] with s hs using
        bumpUnit_of_mem (Ioo_subset_Icc_self hs)
    · rw [bumpUnitDeriv_of_one_le le_rfl, ← hasDerivWithinAt_univ, ← @Iic_union_Ici ℝ _ 1]
      have hIcc : HasDerivWithinAt bumpUnit 0 (Icc 0 1) 1 :=
        (((hpoly 1).hasDerivWithinAt (s := Icc 0 1)).congr
          (fun _ hs ↦ bumpUnit_of_mem hs) (bumpUnit_of_mem ⟨h01_le, le_rfl⟩)).congr_deriv (by ring)
      have hright : HasDerivWithinAt bumpUnit 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ)) (0 : ℝ)).congr
          (fun _ hs ↦ bumpUnit_of_one_le hs) (bumpUnit_of_one_le le_rfl)
      exact (hIcc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE h01_lt)).union hright
    · rw [bumpUnitDeriv_of_one_le ht_gt1.le]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht_gt1] with s hs using bumpUnit_of_one_le (le_of_lt hs)

private theorem contDiff_bumpUnit : ContDiff ℝ 1 bumpUnit := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_bumpUnit t).differentiableAt, ?_⟩
  rw [show deriv bumpUnit = bumpUnitDeriv from funext fun t ↦ (hasDerivAt_bumpUnit t).deriv]
  have hp : Continuous (fun t : ℝ ↦ (projIcc 0 1 zero_le_one t : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  unfold bumpUnitDeriv; fun_prop

private theorem bumpUnit_bounds (t : ℝ) :
    0 ≤ bumpUnit t ∧ bumpUnit t ≤ 1 ∧ |bumpUnitDeriv t| ≤ 2 := by
  set u : ℝ := (projIcc 0 1 zero_le_one t : ℝ)
  have hu0 : 0 ≤ u := (projIcc 0 1 zero_le_one t).2.1
  have hu1 : u ≤ 1 := (projIcc 0 1 zero_le_one t).2.2
  have hprod0 : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  have hprod1 : u * (1 - u) ≤ 1 := by nlinarith
  refine ⟨mul_nonneg (sq_nonneg u) (sq_nonneg (1 - u)), ?_, ?_⟩
  · change u ^ 2 * (1 - u) ^ 2 ≤ 1
    rw [show u ^ 2 * (1 - u) ^ 2 = (u * (1 - u)) ^ 2 by ring]; nlinarith
  · change |2 * u * (1 - u) * (1 - 2 * u)| ≤ 2; rw [abs_le]; constructor <;> nlinarith

/-- **Legendre necessary condition (`Ω` form)**: if `0 ≤ hessianQuadForm P R Q₀ h` on `C₀¹([0, 1])`,
then `0 ≤ P x` for all `x ∈ [0, 1]`. -/
theorem legendre_nonneg_of_hessianQuadForm_nonneg {P R Q₀ : ℝ → ℝ}
    (hP : ContinuousOn P (Icc 0 1)) (hR : ContinuousOn R (Icc 0 1))
    (hQ₀ : ContinuousOn Q₀ (Icc 0 1))
    (hnonneg : ∀ h : ℝ → ℝ, ContDiffOn ℝ 1 h (Icc 0 1) → h 0 = 0 → h 1 = 0 →
      0 ≤ hessianQuadForm P R Q₀ h) : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ P x := by
  intro x₀ hx₀; by_contra! hneg
  set α : ℝ := -P x₀ / 2; have hα_pos : 0 < α := by dsimp [α]; linarith
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp (hP x₀ hx₀) α hα_pos
  obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  obtain ⟨MQ, hMQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ₀
  set BR : ℝ := max MR 0; set BQ : ℝ := max MQ 0
  have hBR_nonneg : 0 ≤ BR := le_max_right _ _; have hBQ_nonneg : 0 ≤ BQ := le_max_right _ _
  set δ : ℝ := min (min (r / 2) (1 / 4)) (α / (105 * (4 * BR + BQ + 1)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by linarith) (by norm_num)) (div_pos hα_pos (by positivity))
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hδ_le_quarter : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_small : δ ≤ α / (105 * (4 * BR + BQ + 1)) := min_le_right _ _
  set c : ℝ := if x₀ ≤ 1 / 2 then x₀ else x₀ - δ
  have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> linarith [hx₀.1]
  have hc_le : c ≤ c + δ := by linarith
  have hcδ1 : c + δ ≤ 1 := by dsimp [c]; split_ifs <;> linarith [hx₀.2]
  have hP_le : ∀ x ∈ Icc c (c + δ), P x ≤ -α := fun x hx ↦ by
    have hdist : dist x x₀ < r := by
      rw [Real.dist_eq, abs_lt]; dsimp [c] at hx
      split_ifs at hx <;> constructor <;> linarith [hx.1, hx.2]
    have hclose := hr ⟨hc0.trans hx.1, hx.2.trans hcδ1⟩ hdist
    rw [Real.dist_eq, abs_lt] at hclose; dsimp [α] at hclose ⊢; linarith [hclose.2]
  let h : ℝ → ℝ := fun x ↦ bumpUnit ((x - c) / δ)
  have hh_c1 : ContDiff ℝ 1 h :=
    contDiff_bumpUnit.comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hh0 : h 0 = 0 := bumpUnit_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)
  have hh1 : h 1 = 0 := bumpUnit_of_one_le ((le_div_iff₀ hδ_pos).mpr (by linarith))
  have hh_deriv_eq : ∀ x : ℝ, deriv h x = bumpUnitDeriv ((x - c) / δ) / δ := fun x ↦ by
    have hd_aff : HasDerivAt (fun s : ℝ ↦ (s - c) / δ) (1 / δ) x :=
      ((hasDerivAt_id' x).sub_const c).div_const δ
    have hd_h : HasDerivAt h (bumpUnitDeriv ((x - c) / δ) / δ) x :=
      ((hasDerivAt_bumpUnit ((x - c) / δ)).comp x hd_aff).congr_deriv
        (mul_one_div (bumpUnitDeriv ((x - c) / δ)) δ)
    exact hd_h.deriv
  let Ig : ℝ → ℝ := fun x ↦ P x * deriv h x ^ 2 + 2 * R x * deriv h x * h x + Q₀ x * h x ^ 2
  have hd_cont : Continuous (deriv h) := hh_c1.continuous_deriv le_rfl
  have hIg_cont : ContinuousOn Ig (Icc 0 1) := ((hP.mul (hd_cont.continuousOn.pow 2)).add
    (((continuousOn_const.mul hR).mul hd_cont.continuousOn).mul
      hh_c1.continuous.continuousOn)).add (hQ₀.mul (hh_c1.continuous.continuousOn.pow 2))
  have hOmega_eq : hessianQuadForm P R Q₀ h = ∫ x in (0 : ℝ)..1, Ig x := by
    rw [hessianQuadForm_def]; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(Ioo_ae_eq_Ioc : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc 0 1).mem_iff]
      with x hx hxIoc
    have hxIoo := hx.2 (uIoc_of_le h01_le ▸ hxIoc)
    simp only [Ig, derivWithin_of_mem_nhds (Icc_mem_nhds hxIoo.1 hxIoo.2)]
  have hleft_zero : ∫ x in (0 : ℝ)..c, Ig x = 0 := by
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hc0] at hx
    have hle : (x - c) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hδ_pos.le
    simp [Ig, h, hh_deriv_eq, bumpUnit_of_le_zero hle, bumpUnitDeriv_of_le_zero hle]
  have hright_zero : ∫ x in (c + δ)..1, Ig x = 0 := by
    refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hcδ1] at hx
    have hge : 1 ≤ (x - c) / δ := (le_div_iff₀ hδ_pos).mpr (by linarith [hx.1])
    simp [Ig, h, hh_deriv_eq, bumpUnit_of_one_le hge, bumpUnitDeriv_of_one_le hge]
  have hIg_int {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable Ig volume a b :=
    (hIg_cont.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hIg_int le_rfl hc0 (by linarith)) (hIg_int hc0 (by linarith) le_rfl)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hIg_int hc0 hc_le hcδ1) (hIg_int (by linarith) hcδ1 le_rfl)
  have hOmega_mid : hessianQuadForm P R Q₀ h = ∫ x in c..(c + δ), Ig x := by
    rw [hOmega_eq, ← hsplit1, hleft_zero, zero_add, ← hsplit2, hright_zero, add_zero]
  have hsq_int : ∫ x in c..(c + δ), deriv h x ^ 2 = 2 / (105 * δ) := by
    let G : ℝ → ℝ := fun u ↦
      (4 / 3 : ℝ) * u ^ 3 - 6 * u ^ 4 + (52 / 5 : ℝ) * u ^ 5 - 8 * u ^ 6 + (16 / 7 : ℝ) * u ^ 7
    have hG_deriv : ∀ x ∈ Ioo c (c + δ),
        HasDerivAt (fun s ↦ (1 / δ) * G ((s - c) / δ)) (deriv h x ^ 2) x := fun x hx ↦ by
      set u : ℝ := (x - c) / δ
      have huIcc : u ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hx.1]) hδ_pos.le, (div_le_one hδ_pos).mpr (by linarith [hx.2])⟩
      have hd_u : HasDerivAt (fun s : ℝ ↦ (s - c) / δ) (1 / δ) x :=
        ((hasDerivAt_id' x).sub_const c).div_const δ
      have hdG : HasDerivAt G ((2 * u * (1 - u) * (1 - 2 * u)) ^ 2) u := by
        have hid := hasDerivAt_id' u
        exact ((((((hid.pow 3).const_mul (4 / 3 : ℝ)).fun_sub
          ((hid.pow 4).const_mul 6)).fun_add ((hid.pow 5).const_mul (52 / 5 : ℝ))).fun_sub
          ((hid.pow 6).const_mul 8)).fun_add ((hid.pow 7).const_mul (16 / 7 : ℝ))).congr_deriv
          (by ring)
      have hdh_val : deriv h x = (2 * u * (1 - u) * (1 - 2 * u)) / δ := by
        rw [hh_deriv_eq, bumpUnitDeriv_of_mem huIcc]
      exact ((hdG.comp x hd_u).const_mul (1 / δ)).congr_deriv
        (by rw [hdh_val]; field_simp [hδ_pos.ne'])
    have hG_cont : Continuous (fun s ↦ (1 / δ) * G ((s - c) / δ)) := by dsimp [G]; fun_prop
    rw [integral_eq_sub_of_hasDerivAt_of_le hc_le hG_cont.continuousOn hG_deriv
      ((hd_cont.pow 2).intervalIntegrable (μ := volume) c (c + δ)),
      show (c + δ - c) / δ = 1 by field_simp [hδ_pos.ne']; ring,
      show (c - c) / δ = 0 by rw [sub_self, zero_div]]
    dsimp [G]; field_simp [hδ_pos.ne']; norm_num
  have hpt_upper : ∀ x ∈ Icc c (c + δ), Ig x ≤ -α * deriv h x ^ 2 + (4 * BR / δ + BQ) :=
    fun x hx ↦ by
      have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨hc0.trans hx.1, hx.2.trans hcδ1⟩
      have hbnd := bumpUnit_bounds ((x - c) / δ)
      have hRx : |R x| ≤ BR := (Real.norm_eq_abs _ ▸ hMR x hxIcc).trans (le_max_left _ _)
      have hQx : |Q₀ x| ≤ BQ := (Real.norm_eq_abs _ ▸ hMQ x hxIcc).trans (le_max_left _ _)
      have hP_term := mul_le_mul_of_nonneg_right (hP_le x hx) (sq_nonneg (deriv h x))
      have hdh_abs : |deriv h x| ≤ 2 / δ := by
        rw [hh_deriv_eq, abs_div, abs_of_pos hδ_pos]
        exact div_le_div_of_nonneg_right hbnd.2.2 hδ_pos.le
      have hh_abs : |h x| ≤ 1 := (abs_of_nonneg hbnd.1).symm ▸ hbnd.2.1
      have hR_term : 2 * R x * deriv h x * h x ≤ 4 * BR / δ := by
        have h1 : 2 * R x * deriv h x * h x ≤ |2 * R x * deriv h x * h x| := le_abs_self _
        have h2 : |2 * R x * deriv h x * h x| = 2 * |R x| * |deriv h x| * |h x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have ha := mul_le_mul hRx hdh_abs (abs_nonneg _) hBR_nonneg
        have hb := mul_le_mul (by linarith : 2 * (|R x| * |deriv h x|) ≤ 2 * (BR * (2 / δ)))
          hh_abs (abs_nonneg _) (by positivity)
        have h4 : 2 * BR * (2 / δ) * 1 = 4 * BR / δ := by ring
        linarith
      have hQ_term : Q₀ x * h x ^ 2 ≤ BQ := by
        have hsq : h x ^ 2 ≤ 1 := by dsimp only [h]; nlinarith [hbnd.1, hbnd.2.1]
        nlinarith [hsq, sq_nonneg (h x), (le_abs_self (Q₀ x)).trans hQx]
      dsimp [Ig]; linarith
  have hint_Ig := (hIg_cont.mono (Icc_subset_Icc hc0 hcδ1)).intervalIntegrable_of_Icc
    (μ := volume) hc_le
  have hint_sq : IntervalIntegrable (fun x ↦ -α * deriv h x ^ 2) volume c (c + δ) :=
    ((hd_cont.pow 2).const_mul (-α)).intervalIntegrable c (c + δ)
  have hint_mono := intervalIntegral.integral_mono_on hc_le hint_Ig
    (hint_sq.add intervalIntegrable_const) hpt_upper
  rw [intervalIntegral.integral_add hint_sq intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hsq_int, intervalIntegral.integral_const, smul_eq_mul,
    show c + δ - c = δ by ring,
    show δ * (4 * BR / δ + BQ) = 4 * BR + δ * BQ by field_simp [hδ_pos.ne']] at hint_mono
  have hlead : 4 * BR + BQ + 1 ≤ α / (105 * δ) := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 105 * (4 * BR + BQ + 1))).mp hδ_small
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 105 * δ)]; linarith
  have hδBQ : δ * BQ ≤ BQ := by nlinarith [hδ_le_quarter, hBQ_nonneg]
  have hcalc : -α * (2 / (105 * δ)) = -2 * (α / (105 * δ)) := by ring
  have hpos_omega := hnonneg h hh_c1.contDiffOn hh0 hh1; rw [hOmega_mid] at hpos_omega; linarith

/-- **Legendre necessary condition (`Γ` form)**: if `0 ≤ reducedQuadForm P Q h` on `C₀¹([0, 1])`,
then `0 ≤ P x` for all `x ∈ [0, 1]`. -/
theorem legendre_nonneg_of_reducedQuadForm_nonneg {P Q : ℝ → ℝ}
    (hP : ContinuousOn P (Icc 0 1)) (hQ : ContinuousOn Q (Icc 0 1))
    (hnonneg : ∀ h : ℝ → ℝ, ContDiffOn ℝ 1 h (Icc 0 1) → h 0 = 0 → h 1 = 0 →
      0 ≤ reducedQuadForm P Q h) : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ P x := by
  refine legendre_nonneg_of_hessianQuadForm_nonneg hP (R := 0) continuousOn_const hQ
    fun h hh hh0 hh1 ↦ ?_
  have heq : hessianQuadForm P 0 Q h = reducedQuadForm P Q h := by
    simp [hessianQuadForm_def, reducedQuadForm_def]
  exact heq ▸ hnonneg h hh hh0 hh1

/-- A function `w : ℝ → ℝ` solves the Riccati equation `w'(x) = w(x)² / P(x) - Q(x)` on `[0, 1]`. -/
def IsPaperRiccatiSol (P Q w : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (w x ^ 2 / P x - Q x) (Icc 0 1) x
/-- Explicit defining formula for `Papers.«arxiv-2412.17166».IsPaperRiccatiSol`. -/
theorem isPaperRiccatiSol_def (P Q w : ℝ → ℝ) :
    IsPaperRiccatiSol P Q w =
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (w x ^ 2 / P x - Q x) (Icc 0 1) x) := by rfl
@[grind =] theorem isPaperRiccatiSol_iff {P Q w : ℝ → ℝ} :
    IsPaperRiccatiSol P Q w ↔
      ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (w x ^ 2 / P x - Q x) (Icc 0 1) x := by rfl

/-- Equivalence between `Papers.«arxiv-2412.17166».IsPaperRiccatiSol` and `ODE.IsRiccatiSolOn`
on `[0, 1]`. -/
theorem isPaperRiccatiSol_iff_isRiccatiSolOn {P Q w : ℝ → ℝ} :
    IsPaperRiccatiSol P Q w ↔ ODE.IsRiccatiSolOn (-Q) 0 (fun x ↦ (P x)⁻¹) w (Icc 0 1) := by
  rw [isPaperRiccatiSol_iff, ODE.isRiccatiSolOn_iff]; refine forall₂_congr fun x _ ↦ ?_
  rw [show w x ^ 2 / P x - Q x = (-Q) x + (0 : ℝ → ℝ) x * w x + (P x)⁻¹ * w x ^ 2 by
    simp only [Pi.neg_apply, Pi.zero_apply, zero_mul, add_zero, div_eq_inv_mul]; ring]

/-- Every solution of `IsPaperRiccatiSol P Q w` is continuous on `[0, 1]`. -/
theorem IsPaperRiccatiSol.continuousOn {P Q w : ℝ → ℝ} (hw : IsPaperRiccatiSol P Q w) :
    ContinuousOn w (Icc 0 1) := (isPaperRiccatiSol_iff_isRiccatiSolOn.mp hw).continuousOn

/-- Any solution `w` of `IsPaperRiccatiSol P Q w` with continuous `P ≠ 0` and `Q` is `C¹`. -/
theorem IsPaperRiccatiSol.contDiffOn_one {P Q w : ℝ → ℝ} (hw : IsPaperRiccatiSol P Q w)
    (hP : ContinuousOn P (Icc 0 1)) (hQ : ContinuousOn Q (Icc 0 1))
    (hP0 : ∀ x ∈ Icc (0 : ℝ) 1, P x ≠ 0) : ContDiffOn ℝ 1 w (Icc 0 1) :=
  (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc h01_lt)).2
    ⟨fun x hx ↦ (hw x hx).differentiableWithinAt,
      (((hw.continuousOn.pow 2).div hP hP0).sub hQ).congr fun x hx ↦
        (hw x hx).derivWithin (uniqueDiffOn_Icc h01_lt x hx)⟩

/-- **Riccati perfect-square identity (`C₀¹` form)**. -/
theorem reducedQuadForm_eq_integral_sq_of_riccati {P Q w h : ℝ → ℝ}
    (hP : ContinuousOn P (Icc 0 1)) (hQ : ContinuousOn Q (Icc 0 1))
    (hPpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x) (hw : IsPaperRiccatiSol P Q w)
    (hh : ContDiffOn ℝ 1 h (Icc 0 1)) (hh0 : h 0 = 0) (hh1 : h 1 = 0) :
    reducedQuadForm P Q h =
      ∫ x in (0 : ℝ)..1, P x * (derivWithin h (Icc 0 1) x + w x / P x * h x) ^ 2 := by
  have hP0 : ∀ x ∈ Icc (0 : ℝ) 1, P x ≠ 0 := fun x hx ↦ (hPpos x hx).ne'
  have hh' := hh.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl
  have hw' : ContinuousOn (fun x ↦ w x ^ 2 / P x - Q x) (Icc 0 1) :=
    ((hw.continuousOn.pow 2).div hP hP0).sub hQ
  have h2w : ContinuousOn (fun x ↦ 2 * w x * derivWithin h (Icc 0 1) x * h x) (Icc 0 1) :=
    (((continuousOn_const.mul hw.continuousOn).mul hh').mul hh.continuousOn)
  have hint_gamma : IntervalIntegrable
      (fun x ↦ P x * derivWithin h (Icc 0 1) x ^ 2 + Q x * h x ^ 2) volume 0 1 :=
    ((hP.mul (hh'.pow 2)).add (hQ.mul (hh.continuousOn.pow 2))).intervalIntegrable_of_Icc h01_le
  have hint_aux : IntervalIntegrable
      (fun x ↦ (w x ^ 2 / P x - Q x) * h x ^ 2 +
        2 * w x * derivWithin h (Icc 0 1) x * h x) volume 0 1 :=
    ((hw'.mul (hh.continuousOn.pow 2)).add h2w).intervalIntegrable_of_Icc h01_le
  have haux_zero := integral_deriv_mul_sq_eq_zero hw.continuousOn hw' hw hh hh0 hh1
  have hcongr : ∫ x in (0 : ℝ)..1, P x * (derivWithin h (Icc 0 1) x + w x / P x * h x) ^ 2 =
      ∫ x in (0 : ℝ)..1,
        ((P x * derivWithin h (Icc 0 1) x ^ 2 + Q x * h x ^ 2) +
          ((w x ^ 2 / P x - Q x) * h x ^ 2 + 2 * w x * derivWithin h (Icc 0 1) x * h x)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hPx := hP0 x (uIcc_of_le h01_le ▸ hx); field_simp [hPx]; ring
  rw [hcongr, intervalIntegral.integral_add hint_gamma hint_aux, haux_zero, add_zero,
    reducedQuadForm_def]

/-- Nonnegativity of `reducedQuadForm P Q h` on `C₀¹([0, 1])` under a Riccati solution. -/
theorem reducedQuadForm_nonneg_of_riccati {P Q w h : ℝ → ℝ}
    (hP : ContinuousOn P (Icc 0 1)) (hQ : ContinuousOn Q (Icc 0 1))
    (hPpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x) (hw : IsPaperRiccatiSol P Q w)
    (hh : ContDiffOn ℝ 1 h (Icc 0 1)) (hh0 : h 0 = 0) (hh1 : h 1 = 0) :
    0 ≤ reducedQuadForm P Q h := by
  rw [reducedQuadForm_eq_integral_sq_of_riccati hP hQ hPpos hw hh hh0 hh1]
  exact intervalIntegral.integral_nonneg h01_le fun x hx ↦
    mul_nonneg (hPpos x hx).le (sq_nonneg _)

/-- Positive definiteness of `reducedQuadForm P Q` on `C₀¹([0, 1])` under a Riccati solution. -/
theorem reducedQuadForm_eq_zero_iff_of_riccati {P Q w h : ℝ → ℝ}
    (hP : ContinuousOn P (Icc 0 1)) (hQ : ContinuousOn Q (Icc 0 1))
    (hPpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x) (hw : IsPaperRiccatiSol P Q w)
    (hh : ContDiffOn ℝ 1 h (Icc 0 1)) (hh0 : h 0 = 0) (hh1 : h 1 = 0) :
    reducedQuadForm P Q h = 0 ↔ EqOn h 0 (Icc 0 1) := by
  refine ⟨fun hzero ↦ ?_, fun heq0 ↦ by rw [reducedQuadForm_congr heq0, reducedQuadForm_def]; simp⟩
  rw [reducedQuadForm_eq_integral_sq_of_riccati hP hQ hPpos hw hh hh0 hh1] at hzero
  have hP0 : ∀ x ∈ Icc (0 : ℝ) 1, P x ≠ 0 := fun x hx ↦ (hPpos x hx).ne'
  have hh' := hh.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl
  let ψ : ℝ → ℝ := fun x ↦ P x * (derivWithin h (Icc 0 1) x + w x / P x * h x) ^ 2
  have hψ_cont : ContinuousOn ψ (Icc 0 1) :=
    hP.mul ((hh'.add ((hw.continuousOn.div hP hP0).mul hh.continuousOn)).pow 2)
  have hψ_zero : ∀ x ∈ Icc (0 : ℝ) 1, ψ x = 0 := fun x hx ↦ by
    by_contra hne
    have hpos_x := lt_of_le_of_ne (mul_nonneg (hPpos x hx).le (sq_nonneg _)) (Ne.symm hne)
    linarith [intervalIntegral.integral_pos h01_lt hψ_cont
      (fun t ht ↦ mul_nonneg (hPpos t (Ioc_subset_Icc_self ht)).le (sq_nonneg _)) ⟨x, hx, hpos_x⟩]
  have hlin_ode : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin h (Icc 0 1) x = -(w x / P x) * h x :=
    fun x hx ↦ by
      rcases mul_eq_zero.mp (hψ_zero x hx) with hPx0 | hsq0
      · exact absurd hPx0 (hPpos x hx).ne'
      · linarith [sq_eq_zero_iff.mp hsq0]
  have hratio_cont : ContinuousOn (fun s ↦ w s / P s) (Icc 0 1) := hw.continuousOn.div hP hP0
  let E : ℝ → ℝ := fun x ↦ Real.exp (∫ s in (0 : ℝ)..x, w s / P s) * h x
  have hE_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt E 0 (Icc 0 1) x := fun x hx ↦ by
    have _ : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
    have hd_int : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, w s / P s) (w x / P x) (Icc 0 1) x :=
      integral_hasDerivWithinAt_right
        ((hratio_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc
          (μ := volume) hx.1)
        (hratio_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hratio_cont x hx)
    exact (hd_int.exp.fun_mul (hh.differentiableOn one_ne_zero x hx).hasDerivWithinAt).congr_deriv
      (by rw [hlin_ode x hx]; ring)
  intro x hx; have hconst := (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le hE_deriv
    (C := 0) (fun _ _ ↦ norm_zero.le) (left_mem_Icc.mpr h01_le) hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, show E 0 = 0 by simp [E, hh0]] at hconst
  exact (mul_eq_zero.mp hconst).resolve_left (Real.exp_ne_zero _)

/-- **Riccati perfect-square identity (`H₀¹` form)**. -/
theorem sobolevQuadForm_eq_integral_sq_of_riccati {P Q w : ℝ → ℝ}
    (hP : ContinuousOn P (Icc 0 1)) (hQ : ContinuousOn Q (Icc 0 1))
    (hPpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x) (hw : IsPaperRiccatiSol P Q w)
    {u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hu : u ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    sobolevQuadForm P Q u =
      ∫ x in (0 : ℝ)..1,
        P x * (TauCeti.W1p.gradient u x + w x / P x * TauCeti.W1p.value u x) ^ 2 := by
  let Ω : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  have hP0 : ∀ x ∈ Icc (0 : ℝ) 1, P x ≠ 0 := fun x hx ↦ (hPpos x hx).ne'
  have hw2P : ContinuousOn (fun x ↦ w x ^ 2 / P x) (Icc 0 1) := (hw.continuousOn.pow 2).div hP hP0
  let gMap : TauCeti.W1p volume Ω 2 → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)
  let vMap : TauCeti.W1p volume Ω 2 → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
  have hg_cont : Continuous gMap := TauCeti.W1p.gradientL.continuous
  have hv_cont : Continuous vMap := TauCeti.W1p.valueL.continuous
  let rhs : TauCeti.W1p volume Ω 2 → ℝ := fun v ↦
    ∫ x in (0 : ℝ)..1, P x * (TauCeti.W1p.gradient v x + w x / P x * TauCeti.W1p.value v x) ^ 2
  have hrhs_decomp : rhs = fun v ↦
      (∫ x in (0 : ℝ)..1, P x * (gMap v) x ^ 2) +
        (∫ x in (0 : ℝ)..1, (w x ^ 2 / P x) * (vMap v) x ^ 2) +
        (∫ x in (0 : ℝ)..1, w x * (gMap v + vMap v) x ^ 2) -
        (∫ x in (0 : ℝ)..1, w x * (gMap v) x ^ 2) -
        (∫ x in (0 : ℝ)..1, w x * (vMap v) x ^ 2) := by
    ext v
    have hi {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1)) (f : Lp ℝ 2 (volume.restrict (Ioo 0 1))) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le h01_le).2 (integrableOn_mul_lp_sq hc f)
    have hi1 := hi hP (gMap v); have hi2 := hi hw2P (vMap v)
    have hi3 := hi hw.continuousOn (gMap v + vMap v)
    have hi4 := hi hw.continuousOn (gMap v); have hi5 := hi hw.continuousOn (vMap v)
    dsimp only [rhs]; rw [← intervalIntegral.integral_add hi1 hi2,
      ← intervalIntegral.integral_add (hi1.add hi2) hi3,
      ← intervalIntegral.integral_sub ((hi1.add hi2).add hi3) hi4,
      ← intervalIntegral.integral_sub (((hi1.add hi2).add hi3).sub hi4) hi5,
      intervalIntegral.integral_of_le h01_le, intervalIntegral.integral_of_le h01_le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient v) (TauCeti.W1p.value v),
      ae_restrict_mem measurableSet_Ioo] with x hadd hx
    have hPx : P x ≠ 0 := hP0 x (Ioo_subset_Icc_self hx)
    have hgx : (TauCeti.W1p.gradient v + TauCeti.W1p.value v) x =
        TauCeti.W1p.gradient v x + TauCeti.W1p.value v x := hadd
    simp only [gMap, vMap, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]
    rw [hgx]; field_simp [hPx]; ring
  have hrhs_cont : Continuous rhs := by
    rw [hrhs_decomp]; exact (((((continuous_integral_mul_sq hP).comp hg_cont).add
      ((continuous_integral_mul_sq hw2P).comp hv_cont)).add
      ((continuous_integral_mul_sq hw.continuousOn).comp (hg_cont.add hv_cont))).sub
      ((continuous_integral_mul_sq hw.continuousOn).comp hg_cont)).sub
      ((continuous_integral_mul_sq hw.continuousOn).comp hv_cont)
  refine TauCeti.w1p0Submodule_subset_of_isClosed
    (isClosed_eq (continuous_sobolevQuadForm hP hQ) hrhs_cont) (fun phi ↦ ?_) hu
  have hphi_c1 : ContDiffOn ℝ 1 (phi : ℝ → ℝ) (Icc 0 1) :=
    (phi.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffOn
  have hphi0 : (phi : ℝ → ℝ) 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h0 ↦ (lt_irrefl (0 : ℝ)) (phi.tsupport_subset h0).1
  have hphi1 : (phi : ℝ → ℝ) 1 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h1 ↦ (lt_irrefl (1 : ℝ)) (phi.tsupport_subset h1).2
  have heq_elem : TauCeti.W1p.ofTestFunctionₗ volume Ω 2 phi = w1pOfC1 hphi_c1 :=
    TauCeti.W1p.ext_value (Lp.ext ((TauCeti.W1p.value_ofTestFunctionₗ_ae phi).trans
      (value_w1pOfAC_ae (absolutelyContinuousOnInterval_of_contDiffOn hphi_c1)
        (memLp_deriv_of_contDiffOn hphi_c1)).symm))
  change sobolevQuadForm P Q (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 phi) =
    rhs (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 phi)
  rw [heq_elem, sobolevQuadForm_w1pOfC1 P Q hphi_c1,
    reducedQuadForm_eq_integral_sq_of_riccati hP hQ hPpos hw hphi_c1 hphi0 hphi1]
  dsimp only [rhs, w1pOfC1]
  rw [intervalIntegral.integral_of_le h01_le, intervalIntegral.integral_of_le h01_le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [value_w1pOfAC_ae (absolutelyContinuousOnInterval_of_contDiffOn hphi_c1)
      (memLp_deriv_of_contDiffOn hphi_c1),
    gradient_w1pOfAC_ae (absolutelyContinuousOnInterval_of_contDiffOn hphi_c1)
      (memLp_deriv_of_contDiffOn hphi_c1),
    ae_restrict_mem measurableSet_Ioo] with x hv hg hx
  rw [hv, hg, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

end Papers.arxiv_2412_17166

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyasse Lamrani, Hanaa Zitane, Delfim F. M.
   Torres, "Controllability and observability of tempered fractional differential systems",
   arXiv:2412.05349, https://arxiv.org/abs/2412.05349, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108501. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Papers.arxiv_2412_05349.TemperedDerivative

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Laplace Transforms of Tempered Fractional Operators

Formalizes the unilateral Bochner Laplace transform on $(0, \infty)$ at real frequency `s : ℝ` and
its action on tempered fractional integrals and Caputo tempered fractional derivatives from
Section 2 (`\label{Sec:2}`, `\label{transf:laplace:tempered}`) of Ilyasse Lamrani, Hanaa Zitane,
and Delfim F. M. Torres, *Controllability and observability of tempered fractional differential
systems* (`arXiv:2412.05349`), bridging to `LaplaceTransform.realLaplaceTransform` and
`LaplaceTransform.laplaceTransform`. For arbitrary complex frequencies $s \in \mathbb{C}$ with
$\mathrm{Re}(s) + \rho > 0$, see `TemperedComplexLaplace.lean`.

## Main declarations

- `Papers.«arxiv-2412.05349».bochnerLaplaceTransform`: unilateral Bochner Laplace transform on
  $(0, \infty)$ at real frequency `s : ℝ` over any real normed space `E`, bridged to
  `LaplaceTransform.realLaplaceTransform` and `LaplaceTransform.laplaceTransform`.
- `Papers.«arxiv-2412.05349».bochnerLaplaceTransform_temperedIntegral`,
  `Papers.«arxiv-2412.05349».bochnerLaplaceTransform_caputoTemperedDeriv` (and real-valued
  counterparts): real-frequency Laplace transform identities for ${}^T I_0^{\alpha, \rho}$ and
  ${}^T D_0^{\alpha, \rho}$.

## Source correspondence

* `Lamrani-Zitane-Torres-rv.tex` (`\label{Sec:2}`):
  - Laplace transform lemma (`L252–261`): `bochnerLaplaceTransform`,
    `bochnerLaplaceTransform_real_eq`, `bochnerLaplaceTransform_ofReal_eq` (and
    `bochnerLaplaceTransformℂ` in `TemperedComplexLaplace.lean` for general $s \in \mathbb{C}$).
  - `\label{transf:laplace:tempered}` (`L263–273`): `integrableOn_exp_neg_mul_temperedIntegral`,
    `bochnerLaplaceTransform_temperedIntegral`, `realLaplaceTransform_temperedIntegral`,
    `integrableOn_exp_neg_mul_caputoTemperedDeriv`,
    `bochnerLaplaceTransform_caputoTemperedDeriv`, `realLaplaceTransform_caputoTemperedDeriv`
    (and `bochnerLaplaceTransformℂ_*` / `laplaceTransform_*` in `TemperedComplexLaplace.lean`).
-/

public section

namespace Papers.arxiv_2412_05349

open Filter MeasureTheory Set
open scoped Topology

section BochnerLaplace

section BasicLaplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unilateral Bochner Laplace transform on $(0, \infty)$:
$(\mathcal{L} \varphi)(s) = \int_{(0, \infty)} e^{-s t} \varphi(t)\,\mathrm{d}t$. -/
noncomputable def bochnerLaplaceTransform (φ : ℝ → E) (s : ℝ) : E :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • φ t

/-- Definitional unfolding of `bochnerLaplaceTransform`. -/
theorem bochnerLaplaceTransform_def (φ : ℝ → E) (s : ℝ) :
    bochnerLaplaceTransform φ s = ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • φ t := by rfl

/-- The unilateral Bochner Laplace transform of the zero function vanishes. -/
@[simp, grind =]
theorem bochnerLaplaceTransform_zero (s : ℝ) :
    bochnerLaplaceTransform (0 : ℝ → E) s = 0 := by
  simp [bochnerLaplaceTransform_def]

/-- `bochnerLaplaceTransform` commutes with negation. -/
@[simp, grind =]
theorem bochnerLaplaceTransform_neg (φ : ℝ → E) (s : ℝ) :
    bochnerLaplaceTransform (-φ) s = -bochnerLaplaceTransform φ s := by
  simp [bochnerLaplaceTransform_def, integral_neg]

/-- `bochnerLaplaceTransform` commutes with real scalar multiplication. -/
@[simp, grind =]
theorem bochnerLaplaceTransform_smul (c : ℝ) (φ : ℝ → E) (s : ℝ) :
    bochnerLaplaceTransform (c • φ) s = c • bochnerLaplaceTransform φ s := by
  rw [bochnerLaplaceTransform_def, bochnerLaplaceTransform_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  exact smul_comm _ c (φ t)

/-- Additivity of `bochnerLaplaceTransform` on Laplace-integrable functions. -/
theorem bochnerLaplaceTransform_add {φ ψ : ℝ → E} {s : ℝ}
    (hφ : IntegrableOn (fun t ↦ Real.exp (-s * t) • φ t) (Ioi 0))
    (hψ : IntegrableOn (fun t ↦ Real.exp (-s * t) • ψ t) (Ioi 0)) :
    bochnerLaplaceTransform (φ + ψ) s =
      bochnerLaplaceTransform φ s + bochnerLaplaceTransform ψ s := by
  simp only [bochnerLaplaceTransform_def, Pi.add_apply, smul_add]
  exact integral_add hφ hψ

/-- Subtractivity of `bochnerLaplaceTransform` on Laplace-integrable functions. -/
theorem bochnerLaplaceTransform_sub {φ ψ : ℝ → E} {s : ℝ}
    (hφ : IntegrableOn (fun t ↦ Real.exp (-s * t) • φ t) (Ioi 0))
    (hψ : IntegrableOn (fun t ↦ Real.exp (-s * t) • ψ t) (Ioi 0)) :
    bochnerLaplaceTransform (φ - ψ) s =
      bochnerLaplaceTransform φ s - bochnerLaplaceTransform ψ s := by
  simp only [bochnerLaplaceTransform_def, Pi.sub_apply, smul_sub]
  exact integral_sub hφ hψ

/-- `bochnerLaplaceTransform φ s` depends only on the values of `φ` on `Set.Ioi 0`. -/
theorem bochnerLaplaceTransform_congr {φ ψ : ℝ → E} {s : ℝ} (h : EqOn φ ψ (Ioi 0)) :
    bochnerLaplaceTransform φ s = bochnerLaplaceTransform ψ s :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [h ht]

/-- On real-valued functions, `bochnerLaplaceTransform` agrees with
`LaplaceTransform.realLaplaceTransform`. -/
theorem bochnerLaplaceTransform_real_eq (φ : ℝ → ℝ) (s : ℝ) :
    bochnerLaplaceTransform φ s = LaplaceTransform.realLaplaceTransform φ s := by
  rw [bochnerLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def]
  simp_rw [smul_eq_mul]

/-- Complex cast bridge from `bochnerLaplaceTransform` on real-valued functions to
`LaplaceTransform.laplaceTransform` at real `s : ℂ`. -/
theorem bochnerLaplaceTransform_ofReal_eq (φ : ℝ → ℝ) (s : ℝ) :
    (Complex.ofReal (bochnerLaplaceTransform φ s) : ℂ) =
      LaplaceTransform.laplaceTransform φ (s : ℂ) := by
  rw [bochnerLaplaceTransform_real_eq, LaplaceTransform.laplaceTransform_ofReal]

end BasicLaplace

section LaplaceCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Unilateral Bochner Laplace transform of an exponentially weighted constant profile: for
$s + a > 0$ and $c \in E$, $\mathcal{L}(t \mapsto e^{-a t} c)(s) = (s + a)^{-1} c$. -/
theorem bochnerLaplaceTransform_exp_neg_mul {a s : ℝ} (hsa : 0 < s + a) (c : E) :
    bochnerLaplaceTransform (fun t ↦ Real.exp (-a * t) • c) s = (s + a)⁻¹ • c := by
  have heq : (fun t : ℝ ↦ Real.exp (-s * t) • (Real.exp (-a * t) • c)) =
      fun t ↦ Real.exp (-(s + a) * t) • c := by
    ext t; rw [smul_smul, ← Real.exp_add]; congr 2; ring
  rw [bochnerLaplaceTransform_def, heq, integral_smul_const,
    integral_exp_mul_Ioi (by linarith : -(s + a) < 0) 0]
  simp only [mul_zero, Real.exp_zero]
  rw [neg_div, div_neg, neg_neg, one_div]

/-- Unilateral Bochner Laplace transform of a derivative: if $h : \mathbb{R} \to E$ is
differentiable on $(0, \infty)$ with right limit $h(0)$ at $0^+$, and both
$t \mapsto e^{-s t} h(t)$ and $t \mapsto e^{-s t} h'(t)$ are integrable on $(0, \infty)$,
then $(\mathcal{L} h')(s) = s (\mathcal{L} h)(s) - h(0)$. -/
theorem bochnerLaplaceTransform_deriv_of_tendsto {s : ℝ} {h : ℝ → E}
    (hdiff : ∀ t > 0, DifferentiableAt ℝ h t)
    (htend : Tendsto h (𝓝[>] 0) (𝓝 (h 0)))
    (hint : IntegrableOn (fun t ↦ Real.exp (-s * t) • h t) (Ioi 0))
    (hderiv_int : IntegrableOn (fun t ↦ Real.exp (-s * t) • deriv h t) (Ioi 0)) :
    bochnerLaplaceTransform (deriv h) s = s • bochnerLaplaceTransform h s - h 0 := by
  let F : ℝ → E := Function.update (fun t ↦ Real.exp (-s * t) • h t) 0 (h 0)
  have hF_eq : ∀ t : ℝ, F t = Real.exp (-s * t) • h t := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [F]
    · simp [F, Function.update_of_ne ht0]
  let F' : ℝ → E := fun t ↦ (-s) • (Real.exp (-s * t) • h t) + Real.exp (-s * t) • deriv h t
  have hF_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t ht
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) (Real.exp (-s * t) * (-s)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-s)).exp
    have hprod := (hexp.smul (hdiff t ht).hasDerivAt).congr_deriv (add_comm _ _)
    refine (hprod.congr_of_eventuallyEq (Eventually.of_forall hF_eq)).congr_deriv ?_
    dsimp only [F']
    rw [smul_smul, mul_comm]
  have hF_int : IntegrableOn F (Ioi 0) :=
    hint.congr_fun (fun t _ ↦ (hF_eq t).symm) measurableSet_Ioi
  have hF'_int : IntegrableOn F' (Ioi 0) := (hint.smul (-s)).add hderiv_int
  have hF_top : Tendsto F atTop (𝓝 0) :=
    MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hF_deriv hF'_int hF_int
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have htend_exp : Tendsto (fun t : ℝ ↦ Real.exp (-s * t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (-s * t)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have htend_F : Tendsto (fun t ↦ Real.exp (-s * t) • h t) (𝓝[>] 0) (𝓝 ((1 : ℝ) • h 0)) :=
      htend_exp.smul htend
    rw [one_smul, show h 0 = F 0 by simp [F]] at htend_F
    exact htend_F.congr fun t ↦ (hF_eq t).symm
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF'_int hF_top
  rw [show F 0 = h 0 by simp [F], zero_sub] at hibp
  have hsplit : (∫ t in Ioi (0 : ℝ), F' t) =
      -(s • bochnerLaplaceTransform h s) + bochnerLaplaceTransform (deriv h) s := by
    change (∫ t in Ioi (0 : ℝ),
        (-s • (fun t ↦ Real.exp (-s * t) • h t)) t + Real.exp (-s * t) • deriv h t) = _
    rw [integral_add (hint.smul (-s)) hderiv_int]
    simp only [Pi.smul_apply, neg_smul, integral_neg, integral_smul, bochnerLaplaceTransform_def]
  rw [hsplit] at hibp
  calc bochnerLaplaceTransform (deriv h) s
      = (-(s • bochnerLaplaceTransform h s) + bochnerLaplaceTransform (deriv h) s) +
          s • bochnerLaplaceTransform h s := by abel
    _ = -h 0 + s • bochnerLaplaceTransform h s := by rw [hibp]
    _ = s • bochnerLaplaceTransform h s - h 0 := by abel

private lemma temperedIntegral_laplace_fubini {α ρ s : ℝ} {v : ℝ → E}
    (hα : 0 < α) (hsρ : 0 < s + ρ)
    (hv : IntegrableOn (fun t ↦ Real.exp (-s * t) • v t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) • temperedIntegral α ρ 0 v t) (Ioi 0) ∧
      bochnerLaplaceTransform (temperedIntegral α ρ 0 v) s =
        (s + ρ) ^ (-α) • bochnerLaplaceTransform v s := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let g : ℝ → E := fun u ↦ Real.exp (-s * u) • v u
  have hg : Integrable g μ := hv
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let κ : ℝ × ℝ → ℝ := fun p ↦
    (Real.Gamma α)⁻¹ * Real.exp (-(s + ρ) * (p.1 - p.2)) * (p.1 - p.2) ^ (α - 1)
  let K : ℝ × ℝ → E := S.indicator fun p ↦ κ p • g p.2
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let φ : ℝ → ℝ := fun w ↦ Real.exp (-(s + ρ) * w) * w ^ (α - 1)
  have hφ_int : IntegrableOn φ (Ioi 0) := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α - 1)
      (by linarith) one_pos hsρ
    refine h0.congr_fun (fun w (hw : 0 < w) ↦ ?_) measurableSet_Ioi
    dsimp only [φ]
    rw [Real.rpow_one, mul_comm]
  have hφ_val : (∫ w in Ioi (0 : ℝ), φ w) = Real.Gamma α * (s + ρ) ^ (-α) := by
    have hrew : (∫ w in Ioi (0 : ℝ), φ w) =
        ∫ w in Ioi (0 : ℝ), w ^ (α - 1) * Real.exp (-((s + ρ) * w)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      dsimp only [φ]
      rw [mul_comm (Real.exp _), neg_mul]
    rw [hrew, Real.integral_rpow_mul_exp_neg_mul_Ioi hα hsρ, one_div,
      Real.inv_rpow hsρ.le, ← Real.rpow_neg hsρ.le, mul_comm]
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    have hm : Measurable κ :=
      (measurable_const.mul ((measurable_const.mul (measurable_fst.sub measurable_snd)).exp)).mul
        ((measurable_fst.sub measurable_snd).pow_const _)
    exact hm.aestronglyMeasurable.smul hg.aestronglyMeasurable.comp_snd
  have hκ_ind_eq : ∀ u : ℝ,
      (Ioi u).indicator (fun t ↦ κ (t, u)) =
        fun t ↦ (Real.Gamma α)⁻¹ * (Ioi 0).indicator φ (t - u) := by
    intro u
    ext t
    by_cases hut : u < t
    · have htu0 : 0 < t - u := sub_pos.mpr hut
      simp [κ, φ, indicator_of_mem (show t ∈ Ioi u from hut),
        indicator_of_mem (show t - u ∈ Ioi 0 from htu0), mul_assoc]
    · have htu0 : ¬ (t - u ∈ Ioi 0) := fun h ↦ hut (sub_pos.mp h)
      simp [indicator_of_notMem (show ¬ (t ∈ Ioi u) from hut), indicator_of_notMem htu0]
  have hκ_int_slice : ∀ u : ℝ, IntegrableOn (fun t ↦ κ (t, u)) (Ioi u) := by
    intro u
    rw [← integrable_indicator_iff measurableSet_Ioi, hκ_ind_eq u]
    exact (((integrable_indicator_iff measurableSet_Ioi).mpr hφ_int).comp_sub_right u).const_mul _
  have hκ_val_slice : ∀ u : ℝ, (∫ t in Ioi u, κ (t, u)) = (s + ρ) ^ (-α) := by
    intro u
    calc (∫ t in Ioi u, κ (t, u))
        = ∫ t : ℝ, (Ioi u).indicator (fun t ↦ κ (t, u)) t :=
          (integral_indicator measurableSet_Ioi).symm
      _ = ∫ t : ℝ, (Real.Gamma α)⁻¹ * (Ioi 0).indicator φ (t - u) := by
          rw [hκ_ind_eq u]
      _ = (Real.Gamma α)⁻¹ * ∫ t : ℝ, (Ioi 0).indicator φ (t - u) := integral_const_mul _ _
      _ = (Real.Gamma α)⁻¹ * ∫ w : ℝ, (Ioi 0).indicator φ w := by
          rw [integral_sub_right_eq_self (fun w ↦ (Ioi 0).indicator φ w) u]
      _ = (Real.Gamma α)⁻¹ * ∫ w in Ioi (0 : ℝ), φ w := by
          rw [integral_indicator measurableSet_Ioi]
      _ = (s + ρ) ^ (-α) := by
          rw [hφ_val, ← mul_assoc, inv_mul_cancel₀ hGα.ne', one_mul]
  have hK_slice_u : ∀ u ∈ Ioi (0 : ℝ), ∀ t ∈ Ioi (0 : ℝ),
      K (t, u) = (Ioi u).indicator (fun t ↦ κ (t, u) • g u) t := by
    intro u _ t _
    by_cases hut : u < t
    · simp [K, S, hut]
    · simp [K, S, hut]
  have hK_int : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hsub : Ioi u ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hu.le
      have hint : Integrable ((Ioi u).indicator fun t ↦ κ (t, u) • g u) μ := by
        rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact (hκ_int_slice u).smul_const (g u)
      exact hint.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (hK_slice_u u hu t ht).symm)
    · refine (hg.norm.const_mul ((s + ρ) ^ (-α))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hsub : Ioi u ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hu.le
      have heq_norm : (∫ t, ‖K (t, u)‖ ∂μ) = ∫ t in Ioi u, κ (t, u) * ‖g u‖ := by
        calc (∫ t, ‖K (t, u)‖ ∂μ)
            = ∫ t, (Ioi u).indicator (fun t ↦ κ (t, u) * ‖g u‖) t ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              rw [hK_slice_u u hu t ht, norm_indicator_eq_indicator_norm]
              by_cases hut : t ∈ Ioi u
              · have htu : 0 < t - u := sub_pos.mpr hut
                have hκ_nn : 0 ≤ κ (t, u) := by dsimp only [κ]; positivity
                rw [indicator_of_mem hut, indicator_of_mem hut, norm_smul,
                  Real.norm_of_nonneg hκ_nn]
              · simp [indicator_of_notMem hut]
          _ = ∫ t in Ioi u, κ (t, u) * ‖g u‖ := by
              rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset hsub]
      rw [heq_norm, integral_mul_const, hκ_val_slice u, mul_comm]
  have hK_left : ∀ t ∈ Ioi (0 : ℝ),
      (∫ u, K (t, u) ∂μ) = Real.exp (-s * t) • temperedIntegral α ρ 0 v t := by
    intro t _
    have hsub : Ioo 0 t ⊆ Ioi (0 : ℝ) := Ioo_subset_Ioi_self
    have hpt : (∫ u, K (t, u) ∂μ) = ∫ u in Ioo 0 t, κ (t, u) • g u := by
      have h1 : (∫ u, K (t, u) ∂μ) =
          ∫ u in Ioi (0 : ℝ), (Ioo 0 t).indicator (fun u ↦ κ (t, u) • g u) u := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        by_cases hut : u < t
        · simp [K, S, hut, indicator_of_mem (show u ∈ Ioo 0 t from ⟨hu, hut⟩)]
        · simp [K, S, hut]
      rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    rw [hpt, temperedIntegral_eq_integral, ← integral_smul, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    dsimp only [κ, g]
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    have hexp : Real.exp (-(s + ρ) * (t - u)) * Real.exp (-s * u) =
        Real.exp (-s * t) * Real.exp (-ρ * (t - u)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc (Real.Gamma α)⁻¹ * Real.exp (-(s + ρ) * (t - u)) * (t - u) ^ (α - 1) *
          Real.exp (-s * u)
        = (Real.Gamma α)⁻¹ * (Real.exp (-(s + ρ) * (t - u)) * Real.exp (-s * u)) *
            (t - u) ^ (α - 1) := by ring
      _ = Real.exp (-s * t) * (Real.Gamma α)⁻¹ *
            (Real.exp (-ρ * (t - u)) * (t - u) ^ (α - 1)) := by
          rw [hexp]; ring
  have hK_right : ∀ u ∈ Ioi (0 : ℝ), (∫ t, K (t, u) ∂μ) = (s + ρ) ^ (-α) • g u := by
    intro u hu
    have hsub : Ioi u ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hu.le
    have h1 : (∫ t, K (t, u) ∂μ) = ∫ t in Ioi u, κ (t, u) • g u := by
      have hpt : (∫ t, K (t, u) ∂μ) =
          ∫ t in Ioi (0 : ℝ), (Ioi u).indicator (fun t ↦ κ (t, u) • g u) t :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hK_slice_u u hu t ht
      rw [hpt, integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset hsub]
    rw [h1, integral_smul_const, hκ_val_slice u]
  have hint_out : IntegrableOn (fun t ↦ Real.exp (-s * t) • temperedIntegral α ρ 0 v t) (Ioi 0) :=
    hK_int.integral_prod_left.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hK_left t ht)
  refine ⟨hint_out, ?_⟩
  rw [bochnerLaplaceTransform_def, bochnerLaplaceTransform_def, ← integral_smul]
  calc (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • temperedIntegral α ρ 0 v t)
      = ∫ t, ∫ u, K (t, u) ∂μ ∂μ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hK_left t ht).symm
    _ = ∫ u, ∫ t, K (t, u) ∂μ ∂μ :=
        integral_integral_swap (f := fun t u ↦ K (t, u)) hK_int
    _ = ∫ u in Ioi (0 : ℝ), (s + ρ) ^ (-α) • g u :=
        setIntegral_congr_fun measurableSet_Ioi hK_right

/-- Half-line Laplace integrability of the tempered fractional integral: for $\alpha > 0$ and
$s + \rho > 0$, if $t \mapsto e^{-s t} v(t)$ is integrable on $(0, \infty)$, then so is
$t \mapsto e^{-s t} ({}^T I_0^{\alpha, \rho} v)(t)$. -/
theorem integrableOn_exp_neg_mul_temperedIntegral {α ρ s : ℝ} {v : ℝ → E}
    (hα : 0 < α) (hsρ : 0 < s + ρ)
    (hv : IntegrableOn (fun t ↦ Real.exp (-s * t) • v t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) • temperedIntegral α ρ 0 v t) (Ioi 0) :=
  (temperedIntegral_laplace_fubini hα hsρ hv).1

/-- **Laplace transform of the tempered fractional integral**: for $\alpha > 0$ and $s + \rho > 0$,
if $t \mapsto e^{-s t} v(t)$ is integrable on $(0, \infty)$, then
$\mathcal{L}[{}^T I_0^{\alpha, \rho} v](s) = (s + \rho)^{-\alpha} \mathcal{L}[v](s)$. -/
theorem bochnerLaplaceTransform_temperedIntegral {α ρ s : ℝ} {v : ℝ → E}
    (hα : 0 < α) (hsρ : 0 < s + ρ)
    (hv : IntegrableOn (fun t ↦ Real.exp (-s * t) • v t) (Ioi 0)) :
    bochnerLaplaceTransform (temperedIntegral α ρ 0 v) s =
      (s + ρ) ^ (-α) • bochnerLaplaceTransform v s :=
  (temperedIntegral_laplace_fubini hα hsρ hv).2

omit [CompleteSpace E] in
private lemma integrableOn_exp_neg_mul_firstTemperedDeriv {ρ s : ℝ} {v : ℝ → E}
    (hv_int : IntegrableOn (fun t ↦ Real.exp (-s * t) • v t) (Ioi 0))
    (hv'_int : IntegrableOn (fun t ↦ Real.exp (-s * t) • deriv v t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) • firstTemperedDeriv ρ v t) (Ioi 0) := by
  have hsum : IntegrableOn
      (fun t ↦ ρ • (Real.exp (-s * t) • v t) + Real.exp (-s * t) • deriv v t) (Ioi 0) :=
    (hv_int.smul ρ).add hv'_int
  refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [firstTemperedDeriv_def, smul_add, smul_comm _ ρ]

/-- Half-line Laplace integrability of the Caputo tempered fractional derivative: for $\alpha < 1$
and $s + \rho > 0$, if $t \mapsto e^{-s t} v(t)$ and $t \mapsto e^{-s t} v'(t)$ are integrable
on $(0, \infty)$, then so is $t \mapsto e^{-s t} ({}^T D_0^{\alpha, \rho} v)(t)$. -/
theorem integrableOn_exp_neg_mul_caputoTemperedDeriv {α ρ s : ℝ} {v : ℝ → E}
    (hα1 : α < 1) (hsρ : 0 < s + ρ)
    (hv_int : IntegrableOn (fun t ↦ Real.exp (-s * t) • v t) (Ioi 0))
    (hv'_int : IntegrableOn (fun t ↦ Real.exp (-s * t) • deriv v t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) • caputoTemperedDeriv α ρ 0 v t) (Ioi 0) := by
  simpa only [caputoTemperedDeriv_def] using
    integrableOn_exp_neg_mul_temperedIntegral (by linarith) hsρ
      (integrableOn_exp_neg_mul_firstTemperedDeriv hv_int hv'_int)

/-- **Laplace transform of the Caputo tempered fractional derivative**: for $\alpha < 1$ and
$s + \rho > 0$, if $v$ is differentiable on $(0, \infty)$ with right limit $v(0)$ at $0^+$, and
both $t \mapsto e^{-s t} v(t)$ and $t \mapsto e^{-s t} v'(t)$ are integrable on $(0, \infty)$,
then
$\mathcal{L}[{}^T D_0^{\alpha, \rho} v](s) =
(s + \rho)^\alpha \mathcal{L}[v](s) - (s + \rho)^{\alpha - 1} v(0)$. -/
theorem bochnerLaplaceTransform_caputoTemperedDeriv {α ρ s : ℝ} {v : ℝ → E}
    (hα1 : α < 1) (hsρ : 0 < s + ρ)
    (hv_diff : ∀ t > 0, DifferentiableAt ℝ v t)
    (hv_tend : Tendsto v (𝓝[>] 0) (𝓝 (v 0)))
    (hv_int : IntegrableOn (fun t ↦ Real.exp (-s * t) • v t) (Ioi 0))
    (hv'_int : IntegrableOn (fun t ↦ Real.exp (-s * t) • deriv v t) (Ioi 0)) :
    bochnerLaplaceTransform (caputoTemperedDeriv α ρ 0 v) s =
      (s + ρ) ^ α • bochnerLaplaceTransform v s - (s + ρ) ^ (α - 1) • v 0 := by
  have h1α : 0 < 1 - α := by linarith
  have hf_int := integrableOn_exp_neg_mul_firstTemperedDeriv (ρ := ρ) hv_int hv'_int
  have hL := bochnerLaplaceTransform_temperedIntegral h1α hsρ hf_int
  have hcap : caputoTemperedDeriv α ρ 0 v =
      temperedIntegral (1 - α) ρ 0 (firstTemperedDeriv ρ v) :=
    funext (caputoTemperedDeriv_def α ρ 0 v)
  have hf_eq : firstTemperedDeriv ρ v = ρ • v + deriv v := by
    ext t; simp [firstTemperedDeriv_def]
  have hv_smul_int : IntegrableOn (fun t ↦ Real.exp (-s * t) • (ρ • v) t) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hv_int.smul ρ) (fun t _ ↦ ?_) measurableSet_Ioi
    exact smul_comm ρ (Real.exp (-s * t)) (v t)
  rw [hcap, hL, hf_eq, bochnerLaplaceTransform_add hv_smul_int hv'_int,
    bochnerLaplaceTransform_smul, bochnerLaplaceTransform_deriv_of_tendsto hv_diff hv_tend
      hv_int hv'_int,
    show -(1 - α) = α - 1 by ring, ← add_sub_assoc, smul_sub, smul_add, smul_smul, smul_smul]
  have hpow : (s + ρ) ^ (α - 1) * (ρ + s) = (s + ρ) ^ α := by
    rw [add_comm ρ s, ← Real.rpow_add_one hsρ.ne', sub_add_cancel]
  rw [← add_smul, ← mul_add, hpow]

end LaplaceCalculus

section RealLaplace

/-- Scalar real Laplace transform of the tempered fractional integral: for $\alpha > 0$,
$s + \rho > 0$, and $t \mapsto e^{-s t} v(t)$ integrable on $(0, \infty)$,
$\mathcal{L}_{\mathbb{R}}[{}^T I_0^{\alpha, \rho} v](s) =
(s + \rho)^{-\alpha} \mathcal{L}_{\mathbb{R}}[v](s)$. -/
theorem realLaplaceTransform_temperedIntegral {α ρ s : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hsρ : 0 < s + ρ)
    (hv : IntegrableOn (fun t ↦ Real.exp (-s * t) * v t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (temperedIntegral α ρ 0 v) s =
      (s + ρ) ^ (-α) * LaplaceTransform.realLaplaceTransform v s := by
  rw [← bochnerLaplaceTransform_real_eq, ← bochnerLaplaceTransform_real_eq, ← smul_eq_mul]
  exact bochnerLaplaceTransform_temperedIntegral hα hsρ hv

/-- Scalar real Laplace transform of the Caputo tempered fractional derivative: for $\alpha < 1$
and $s + \rho > 0$, if $v$ is differentiable on $(0, \infty)$ with right limit $v(0)$ at $0^+$, and
both $t \mapsto e^{-s t} v(t)$ and $t \mapsto e^{-s t} v'(t)$ are integrable on $(0, \infty)$,
then
$\mathcal{L}_{\mathbb{R}}[{}^T D_0^{\alpha, \rho} v](s) =
(s + \rho)^\alpha \mathcal{L}_{\mathbb{R}}[v](s) - (s + \rho)^{\alpha - 1} v(0)$. -/
theorem realLaplaceTransform_caputoTemperedDeriv {α ρ s : ℝ} {v : ℝ → ℝ}
    (hα1 : α < 1) (hsρ : 0 < s + ρ)
    (hv_diff : ∀ t > 0, DifferentiableAt ℝ v t)
    (hv_tend : Tendsto v (𝓝[>] 0) (𝓝 (v 0)))
    (hv_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * v t) (Ioi 0))
    (hv'_int : IntegrableOn (fun t ↦ Real.exp (-s * t) * deriv v t) (Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (caputoTemperedDeriv α ρ 0 v) s =
      (s + ρ) ^ α * LaplaceTransform.realLaplaceTransform v s - (s + ρ) ^ (α - 1) * v 0 := by
  rw [← bochnerLaplaceTransform_real_eq, ← bochnerLaplaceTransform_real_eq,
    ← smul_eq_mul, ← smul_eq_mul]
  exact bochnerLaplaceTransform_caputoTemperedDeriv hα1 hsρ hv_diff hv_tend hv_int hv'_int

end RealLaplace

end BochnerLaplace

end Papers.arxiv_2412_05349

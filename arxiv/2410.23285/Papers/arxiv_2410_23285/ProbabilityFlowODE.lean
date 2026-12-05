module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.ScoreDerivatives

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Probability.Density

/-!
# Heat-Time Probability Flow ODE and Spatial Jacobian Regularity

Formalizes drift growth and joint smoothness of `gradLogHeatConv`, global existence, uniqueness,
cocycle, inversion, `C^∞` regularity, initial-time differentiation, compact spatial derivative
bounds, and the spatial Jacobian ODE for `probFlowHeat` in `arXiv:2410.23285v3`.

## Main declarations

* `exists_norm_gradLogHeatConv_le`, `continuousOn_iteratedFDeriv_gradLogHeatConv`
* `probFlowHeat`, `probFlowHeat_def`, `probFlowHeat_init`, `eq_probFlowHeat_of_hasDerivAt`,
  `hasDerivAt_probFlowHeat`, `hasDerivAt_probFlowHeat_init`, `probFlowHeat_comp`,
  `probFlowHeat_inv`, `contDiff_probFlowHeat`, `continuousOn_probFlowHeat`,
  `exists_norm_fderiv_probFlowHeat_le_of_isCompact`, `hasDerivAt_fderiv_probFlowHeat`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory Real

/-! ### 1. Linear Growth and Smooth Regularity of `gradLogHeatConv` -/

section DriftRegularity

/-- Linear-in-`‖y‖` growth bound for `gradLogHeatConv P₀ s y` on compact heat-time intervals
`[a, b] ⊆ (0, ∞)`, holding for arbitrary probability measures `P₀` without moment assumptions. -/
theorem exists_norm_gradLogHeatConv_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ s ∈ Set.Icc a b,
      ∀ y : EuclideanSpace ℝ (Fin d), ‖gradLogHeatConv P₀ s y‖ ≤ A + B * ‖y‖ := by
  let E := EuclideanSpace ℝ (Fin d); have hb : 0 < b := lt_of_lt_of_le ha hab
  have htend : Filter.Tendsto (fun n : ℕ ↦ P₀ (Metric.closedBall (0 : E) n))
      Filter.atTop (𝓝 1) := by
    rw [← measure_univ (μ := P₀), ← Metric.iUnion_closedBall_nat (0 : E)]
    exact tendsto_measure_iUnion_atTop fun _ _ h ↦ Metric.closedBall_subset_closedBall (mod_cast h)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    (htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1)))
  have hR₀_half : (1 / 2 : ℝ) ≤ P₀.real (Metric.closedBall (0 : E) R₀) := by
    simpa [Measure.real] using ENNReal.toReal_mono (measure_ne_top P₀ _) (hR₀ R₀ le_rfl).le
  refine ⟨((R₀ : ℝ) + 1 + 8 * b) / a, 1 / a, by positivity, by positivity, fun s hs y ↦ ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
  let w : E → ℝ := fun x₀ ↦ Real.exp (-‖y - x₀‖ ^ 2 / (4 * s))
  let Z : ℝ := ∫ x₀, w x₀ ∂P₀; let r : ℝ := ‖y‖ + (R₀ : ℝ)
  have hw_nn (x₀ : E) : 0 ≤ w x₀ := (Real.exp_pos _).le
  have hw_le1 (x₀ : E) : w x₀ ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hw_int : Integrable w P₀ := Integrable.of_bound
    (by simp only [w]; fun_prop : Continuous w).aestronglyMeasurable 1
    (ae_of_all _ fun x₀ ↦ by rw [Real.norm_of_nonneg (hw_nn x₀)]; exact hw_le1 x₀)
  have hZ_lb : (1 / 2 : ℝ) * Real.exp (-r ^ 2 / (4 * s)) ≤ Z := by
    have hm := integral_mono ((integrable_const (Real.exp (-r ^ 2 / (4 * s)))).indicator
      measurableSet_closedBall) hw_int fun x₀ ↦ by
        by_cases hx₀ : x₀ ∈ Metric.closedBall (0 : E) R₀
        · rw [Set.indicator_of_mem hx₀]
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀
            (norm_nonneg _) ((norm_sub_le y x₀).trans (by
              dsimp [r]; linarith [dist_zero_right x₀ ▸ Metric.mem_closedBall.mp hx₀])) 2))
            (by positivity))
        · rw [Set.indicator_of_notMem hx₀]; exact hw_nn x₀
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul] at hm
    exact (mul_le_mul_of_nonneg_right hR₀_half (Real.exp_pos _).le).trans hm
  have hZ_pos : 0 < Z := lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hZ_lb
  have hc_pos : 0 < (4 * π * s) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hheat (x₀ : E) : TauCeti.heatKernel s (y - x₀) = (4 * π * s) ^ (-(d : ℝ) / 2) * w x₀ := by
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  have hconv_eq : heatConv P₀ s y = (4 * π * s) ^ (-(d : ℝ) / 2) * Z := by
    rw [heatConv_def]; simp_rw [hheat, integral_const_mul]; rfl
  have hpost_eq : ∫ x₀, (y - x₀) ∂(heatPosterior P₀ s y) = Z⁻¹ • ∫ x₀, w x₀ • (y - x₀) ∂P₀ := by
    have hker_cont : Continuous fun x₀ ↦ TauCeti.heatKernel s (y - x₀) :=
      (TauCeti.contDiff_heatKernel (k := 0) s).continuous.comp (continuous_const.sub continuous_id)
    rw [heatPosterior_def, TauCeti.Probability.integral_withDensity_ofReal
      (hker_cont.div_const _).aemeasurable (ae_of_all _ fun _ ↦
        div_nonneg (TauCeti.heatKernel_pos hs0 _).le (heatConv_pos P₀ hs0 y).le), ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x₀ ↦ ?_)
    dsimp only; rw [hheat, hconv_eq, show (4 * π * s) ^ (-(d : ℝ) / 2) * w x₀ /
      ((4 * π * s) ^ (-(d : ℝ) / 2) * Z) = Z⁻¹ * w x₀ by field_simp [hc_pos.ne', hZ_pos.ne'],
      smul_smul]
  have hnum_pt (x₀ : E) : w x₀ * ‖y - x₀‖ ≤ 2 * r * w x₀ + 2 * Z * (1 + 8 * b) := by
    by_cases hle : ‖y - x₀‖ ≤ 2 * r
    · exact le_add_of_le_of_nonneg
        ((mul_le_mul_of_nonneg_left hle (hw_nn x₀)).trans_eq (mul_comm _ _)) (by positivity)
    · push Not at hle
      have hexp1 : Real.exp (-‖y - x₀‖ ^ 2 / (8 * s)) ≤ Real.exp (-r ^ 2 / (4 * s)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by dsimp [r]; positivity) hle.le 2) hs0.le,
          mul_nonneg (sq_nonneg ‖y - x₀‖) hs0.le]
      have hpoly : ‖y - x₀‖ * Real.exp (-‖y - x₀‖ ^ 2 / (8 * s)) ≤ 1 + 8 * b := by
        have h := norm_pow_mul_exp_neg_sq_le (τ := 4 * s) (by positivity) 1 (y - x₀)
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
        exact (le_of_eq_of_le (by congr 2; ring) h).trans (by linarith [hs.2])
      have hws : w x₀ * ‖y - x₀‖ = Real.exp (-‖y - x₀‖ ^ 2 / (8 * s)) *
          (‖y - x₀‖ * Real.exp (-‖y - x₀‖ ^ 2 / (8 * s))) := by
        simp only [w]; rw [show (-‖y - x₀‖ ^ 2 / (4 * s)) = -‖y - x₀‖ ^ 2 / (8 * s) +
          -‖y - x₀‖ ^ 2 / (8 * s) by field_simp; ring, Real.exp_add]; ring
      exact le_add_of_nonneg_of_le (by positivity)
        ((hws ▸ mul_le_mul hexp1 hpoly (by positivity) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have hnum_int : Integrable (fun x₀ ↦ w x₀ * ‖y - x₀‖) P₀ := Integrable.of_bound
    (by simp only [w]; fun_prop : Continuous fun x₀ ↦ w x₀ * ‖y - x₀‖).aestronglyMeasurable
    (2 * r + 2 * Z * (1 + 8 * b)) (ae_of_all _ fun x₀ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nn x₀) (norm_nonneg _))]
      linarith [hnum_pt x₀, mul_le_of_le_one_right (by positivity : 0 ≤ 2 * r) (hw_le1 x₀)])
  have hnum_le : ∫ x₀, w x₀ * ‖y - x₀‖ ∂P₀ ≤ Z * (2 * r + 2 * (1 + 8 * b)) := by
    have hm := integral_mono hnum_int ((hw_int.const_mul (2 * r)).add (integrable_const _)) hnum_pt
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (hw_int.const_mul (2 * r)) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hm
    exact hm.trans_eq (by ring)
  rw [gradLogHeatConv_eq_tweedie P₀ hs0 y, hpost_eq, smul_smul, norm_smul, Real.norm_eq_abs,
    neg_mul, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hZ_pos),
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * s))]
  have hnorm_int : ‖∫ x₀, w x₀ • (y - x₀) ∂P₀‖ ≤ ∫ x₀, w x₀ * ‖y - x₀‖ ∂P₀ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x₀ ↦ by
      dsimp only; rw [norm_smul, Real.norm_of_nonneg (hw_nn x₀)]))
  calc (2 * s)⁻¹ * Z⁻¹ * ‖∫ x₀, w x₀ • (y - x₀) ∂P₀‖
      ≤ (2 * s)⁻¹ * Z⁻¹ * (Z * (2 * r + 2 * (1 + 8 * b))) := by
        gcongr; exact hnorm_int.trans hnum_le
    _ ≤ (2 * a)⁻¹ * (2 * r + 2 * (1 + 8 * b)) := by
        rw [mul_assoc, ← mul_assoc Z⁻¹, inv_mul_cancel₀ hZ_pos.ne', one_mul]; gcongr; exact hs.1
    _ = ((R₀ : ℝ) + 1 + 8 * b) / a + 1 / a * ‖y‖ := by simp only [r]; field_simp [ha.ne']; ring

private lemma continuousOn_iteratedFDeriv_comp {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {S : Set ℝ} {U : Set F} (hU : IsOpen U) {g : F → G}
    (hg : ContDiffOn ℝ (∞ : ℕ∞ω) g U) {f : ℝ → E → F}
    (hf_smooth : ∀ s ∈ S, ContDiff ℝ (∞ : ℕ∞ω) (f s))
    (hmap : ∀ p ∈ S ×ˢ (Set.univ : Set E), f p.1 p.2 ∈ U) (hf_cont : ∀ j : ℕ,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (f p.1) p.2) (S ×ˢ Set.univ)) (k : ℕ) :
    ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (g ∘ f p.1) p.2) (S ×ˢ Set.univ) :=
  (continuousOn_finsetSum Finset.univ fun c _ ↦
    (c.compAlongOrderedFinpartitionL ℝ E F G).continuous_uncurry_of_multilinear.comp_continuousOn
      (((ContinuousOn.continuousOn_iteratedFDeriv hg hU (by simp)).comp (by
        simpa [Function.comp_def, iteratedFDeriv_zero_apply] using
          (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn (hf_cont 0))
        hmap).prodMk (continuousOn_pi.2 fun i ↦ hf_cont (c.partSize i)))).congr fun p hp ↦
    iteratedFDeriv_comp (hg.contDiffAt (hU.mem_nhds (hmap p hp)))
      (hf_smooth p.1 hp.1).contDiffAt (by simp)

/-- Joint continuity on `(s, y) ∈ (0, ∞) × E` of `iteratedFDeriv ℝ k (gradLogHeatConv P₀ s) y`
for every derivative order `k : ℕ`. -/
theorem continuousOn_iteratedFDeriv_gradLogHeatConv {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀] (k : ℕ) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ k (gradLogHeatConv P₀ p.1) p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let L : StrongDual ℝ E →L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  have hlog := continuousOn_iteratedFDeriv_comp (S := Set.Ioi 0) isOpen_compl_singleton
    (Real.contDiffOn_log (n := (∞ : ℕ∞ω))) (fun s hs ↦ contDiff_heatConv P₀ hs)
    (fun p hp ↦ Set.mem_compl_singleton_iff.mpr (heatConv_pos P₀ hp.1 p.2).ne')
    (continuousOn_iteratedFDeriv_heatConv P₀) (k + 1)
  refine (((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ E)
      (StrongDual ℝ E) E L).continuous.comp
    (continuousMultilinearCurryRightEquiv' ℝ k E ℝ).continuous).comp_continuousOn hlog).congr
    fun p hp ↦ ?_
  have hlog_sm : ContDiff ℝ (∞ : ℕ∞ω) (fun u ↦ Real.log (heatConv P₀ p.1 u)) :=
    contDiff_iff_contDiffAt.2 fun y ↦ (Real.contDiffAt_log.2 (heatConv_pos P₀ hp.1 y).ne').comp y
      (contDiff_heatConv P₀ hp.1).contDiffAt
  have hk_le : ((k : ℕ) : WithTop ℕ∞) + 1 ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  rw [show gradLogHeatConv P₀ p.1 = L ∘ fderiv ℝ (fun u ↦ Real.log (heatConv P₀ p.1 u)) from
      funext (gradLogHeatConv_def P₀ p.1),
    L.iteratedFDeriv_comp_left (hlog_sm.fderiv_right hk_le).contDiffAt le_rfl]
  congr 1; simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  dsimp only [E]; rw [LinearIsometryEquiv.apply_symm_apply]; rfl

end DriftRegularity

/-! ### 2. Heat-Time Probability Flow ODE and Regularity -/

section HeatFlow

private lemma mem_Ioo_half_add_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < min x y / 2 ∧ min x y / 2 ≤ max x y + 1 ∧
      x ∈ Set.Ioo (min x y / 2) (max x y + 1) ∧ y ∈ Set.Ioo (min x y / 2) (max x y + 1) := by
  have hmin : 0 < min x y := lt_min hx hy
  refine ⟨half_pos hmin, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [half_lt_self hmin,
    min_le_left x y, min_le_right x y, le_max_left x y, le_max_right x y]

private lemma mem_closedBall_zero_of_ball {d : ℕ} {y₀ y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ Metric.ball y₀ 1) :
    y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖y₀‖ + 1) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith [norm_sub_norm_le y y₀, dist_eq_norm y y₀ ▸ Metric.mem_ball.mp hy]

private def bumpFn (d : ℕ) (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨R, R + 1, hR, by linarith⟩

private def cutoffField {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (R : ℝ) (hR : 0 < R)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  bumpFn d R hR y • (-gradLogHeatConv P₀ t y)

private lemma cutoffField_eq_of_norm_le {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    {R : ℝ} (hR : 0 < R) (t : ℝ) {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ R) :
    cutoffField P₀ R hR t y = -gradLogHeatConv P₀ t y := by
  have hm : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (bumpFn d R hR).rIn := by
    simpa [bumpFn, Metric.mem_closedBall, dist_zero_right] using hy
  rw [cutoffField, (bumpFn d R hR).one_of_mem_closedBall hm, one_smul]

private lemma cutoffField_regular {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {a b R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    (∀ t ∈ Set.Icc a b, ContDiff ℝ (∞ : ℕ∞ω) (cutoffField P₀ R hR t)) ∧
    (∀ k : ℕ, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ k (cutoffField P₀ R hR p.1) p.2) (Set.Icc a b ×ˢ Set.univ)) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc a b, ∀ y : EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (cutoffField P₀ R hR t) y‖ ≤ K) := by
  let E := EuclideanSpace ℝ (Fin d); let χ : E → ℝ := ⇑(bumpFn d R hR)
  have hχ : ContDiff ℝ (∞ : ℕ∞ω) χ := (bumpFn d R hR).contDiff
  have hsm : ∀ t ∈ Set.Icc a b, ContDiff ℝ (∞ : ℕ∞ω) (cutoffField P₀ R hR t) := fun t ht ↦
    hχ.smul (contDiff_gradLogHeatConv P₀ (lt_of_lt_of_le ha ht.1)).neg
  have hpair_iter : ∀ j : ℕ, ContinuousOn (fun p : ℝ × E ↦
      iteratedFDeriv ℝ j (fun u ↦ (χ u, -gradLogHeatConv P₀ p.1 u)) p.2)
      (Set.Icc a b ×ˢ Set.univ) := fun j ↦
    ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j ↦ E) ℝ E).continuous.comp_continuousOn
      ((((hχ.continuous_iteratedFDeriv (by simp)).comp continuous_snd).continuousOn).prodMk
        (((continuousOn_iteratedFDeriv_gradLogHeatConv P₀ j).mono
          (Set.prod_mono_left fun (t : ℝ) (ht : t ∈ Set.Icc a b) ↦
            lt_of_lt_of_le ha ht.1)).neg))).congr fun p hp ↦ by
      have ht0 : 0 < p.1 := lt_of_lt_of_le ha hp.1.1
      rw [iteratedFDeriv_prodMk hχ.contDiffAt (contDiff_gradLogHeatConv P₀ ht0).neg.contDiffAt
        (by simp)]
      congr 1; change iteratedFDeriv ℝ j ((-ContinuousLinearMap.id ℝ E) ∘
        gradLogHeatConv P₀ p.1) p.2 = -iteratedFDeriv ℝ j (gradLogHeatConv P₀ p.1) p.2
      rw [(-ContinuousLinearMap.id ℝ E).iteratedFDeriv_comp_left
        (contDiff_gradLogHeatConv P₀ ht0).contDiffAt (by simp)]
      ext v; simp
  have hcut_iter : ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦
      iteratedFDeriv ℝ k (cutoffField P₀ R hR p.1) p.2) (Set.Icc a b ×ˢ Set.univ) := fun k ↦
    continuousOn_iteratedFDeriv_comp (S := Set.Icc a b) isOpen_univ
      (contDiff_smul (𝕜 := ℝ) (𝕜' := ℝ) (F := E) (n := (∞ : ℕ∞ω))).contDiffOn
      (fun s hs ↦ hχ.prodMk (contDiff_gradLogHeatConv P₀ (lt_of_lt_of_le ha hs.1)).neg)
      (fun _ _ ↦ Set.mem_univ _) hpair_iter k
  have hfderiv_cont : ContinuousOn (fun p : ℝ × E ↦ ‖fderiv ℝ (cutoffField P₀ R hR p.1) p.2‖)
      (Set.Icc a b ×ˢ Set.univ) :=
    (((continuousMultilinearCurryFin1 ℝ E E).continuous.norm).comp_continuousOn (hcut_iter 1)).congr
      fun p _ ↦ by simp
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E) (R + 1))
    ).exists_bound_of_continuousOn
      (hfderiv_cont.mono (Set.prod_mono_right fun _ _ ↦ Set.mem_univ _))
  refine ⟨hsm, hcut_iter, max K₀ 0, le_max_right _ _, fun t ht y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : E) (R + 1)
  · have h := hK₀ (t, y) ⟨ht, hy⟩; rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  · have hev : cutoffField P₀ R hR t =ᶠ[𝓝 y] Function.const E (0 : E) := by
      filter_upwards [(Metric.isClosed_closedBall (x := (0 : E))
        (ε := R + 1)).isOpen_compl.mem_nhds hy] with z hz
      simp [cutoffField, (bumpFn d R hR).zero_of_le_dist
        (le_of_not_ge (Metric.mem_closedBall.not.mp hz))]
    rw [hev.fderiv_eq, fderiv_const, Pi.zero_apply, norm_zero]; exact le_max_right _ _

private lemma cutoffField_cont_lip {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {a b R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧
      ContinuousOn (Function.uncurry (cutoffField P₀ R hR)) (Set.Icc a b ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Icc a b, ∀ x y,
        ‖cutoffField P₀ R hR t x - cutoffField P₀ R hR t y‖ ≤ K * ‖x - y‖) ∧
      (∀ t ∈ Set.Icc a b, ∀ y, ‖fderiv ℝ (cutoffField P₀ R hR t) y‖ ≤ K) := by
  obtain ⟨hsm, hiter, K, hK0, hK⟩ := cutoffField_regular P₀ ha hR (b := b)
  have hcont : ContinuousOn (Function.uncurry (cutoffField P₀ R hR)) (Set.Icc a b ×ˢ Set.univ) :=
    ((continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).continuous.comp_continuousOn (hiter 0)).congr fun p _ ↦ by
        dsimp only [Function.comp_def, Function.uncurry]; simp [iteratedFDeriv_zero_apply]
  exact ⟨K, hK0, hcont, fun t ht x y ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hsm t ht).differentiable (by simp) z) (fun z _ ↦ hK t ht z) (Set.mem_univ y)
    (Set.mem_univ x), hK⟩

/-- Canonical global probability flow ODE solution in heat-kernel time `s`, starting from
`(s₀, y₀)` and evolving according to `dy/ds = -gradLogHeatConv P₀ s y`. -/
def probFlowHeat {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (s₀ s : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  @dite _ (∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn γ (Set.Icc (min s₀ s) (max s₀ s)) ∧ γ s₀ = y₀ ∧
      ∀ t ∈ Set.Ioo (min s₀ s) (max s₀ s), HasDerivAt γ (-gradLogHeatConv P₀ t (γ t)) t)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h s) (fun _ ↦ y₀)

/-- Unfolding formula for `probFlowHeat`. -/
theorem probFlowHeat_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (s₀ s : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    probFlowHeat P₀ s₀ s y₀ =
      @dite _ (∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
          ContinuousOn γ (Set.Icc (min s₀ s) (max s₀ s)) ∧ γ s₀ = y₀ ∧
          ∀ t ∈ Set.Ioo (min s₀ s) (max s₀ s), HasDerivAt γ (-gradLogHeatConv P₀ t (γ t)) t)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h s) (fun _ ↦ y₀) := by
  rw [probFlowHeat]

/-- Initial condition `probFlowHeat P₀ s₀ s₀ y₀ = y₀`. -/
@[simp]
theorem probFlowHeat_init {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (s₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin d)) : probFlowHeat P₀ s₀ s₀ y₀ = y₀ := by
  rw [probFlowHeat_def]; split_ifs with h
  · exact (Classical.choose_spec h).2.1
  · rfl

private lemma eq_cutoffFlow_of_hasDerivAt {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {a b t₀ R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (ht₀ : t₀ ∈ Set.Icc a b) {y₀ : EuclideanSpace ℝ (Fin d)}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_init : γ t₀ = y₀)
    (hγ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (-gradLogHeatConv P₀ t (γ t)) t)
    (hγ_bnd : ∀ t ∈ Set.Icc a b, ‖γ t‖ ≤ R) :
    Set.EqOn γ (ODE.nonautFlow (cutoffField P₀ R hR) a b t₀ y₀) (Set.Icc a b) := by
  obtain ⟨_, _, hcont, hlip, _⟩ := cutoffField_cont_lip P₀ ha hR (b := b)
  exact ODE.eq_nonautFlow_of_hasDerivAt ht₀ hcont hlip hγ_cont hγ_init fun t ht ↦ by
    rw [cutoffField_eq_of_norm_le P₀ hR t (hγ_bnd t (Set.Ioo_subset_Icc_self ht))]
    exact hγ_deriv t ht

/-- **Uniqueness of trajectories for `probFlowHeat`**: any continuous curve on `[a, b] ⊆ (0, ∞)`
starting from `y₀` at `s₀ ∈ [a, b]` and solving `γ'(t) = -gradLogHeatConv P₀ t (γ t)` on `(a, b)`
coincides with `probFlowHeat P₀ s₀ · y₀` on `[a, b]`. -/
theorem eq_probFlowHeat_of_hasDerivAt {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {a b s₀ : ℝ} (ha : 0 < a) (hs₀ : s₀ ∈ Set.Icc a b)
    {y₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ_cont : ContinuousOn γ (Set.Icc a b)) (hγ_init : γ s₀ = y₀)
    (hγ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (-gradLogHeatConv P₀ t (γ t)) t) :
    Set.EqOn γ (probFlowHeat P₀ s₀ · y₀) (Set.Icc a b) := by
  intro s hs
  have hsub : Set.Icc (min s₀ s) (max s₀ s) ⊆ Set.Icc a b := fun t ht ↦
    ⟨(le_min hs₀.1 hs.1).trans ht.1, ht.2.trans (max_le hs₀.2 hs.2)⟩
  have hγ_dsub : ∀ t ∈ Set.Ioo (min s₀ s) (max s₀ s),
      HasDerivAt γ (-gradLogHeatConv P₀ t (γ t)) t := fun t ht ↦ hγ_deriv t
    ⟨lt_of_le_of_lt (le_min hs₀.1 hs.1) ht.1, lt_of_lt_of_le ht.2 (max_le hs₀.2 hs.2)⟩
  have hex : ∃ η : ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn η (Set.Icc (min s₀ s) (max s₀ s)) ∧ η s₀ = y₀ ∧
      ∀ t ∈ Set.Ioo (min s₀ s) (max s₀ s),
        HasDerivAt η (-gradLogHeatConv P₀ t (η t)) t := ⟨γ, hγ_cont.mono hsub, hγ_init, hγ_dsub⟩
  obtain ⟨hη_cont, hη_init, hη_deriv⟩ := Classical.choose_spec hex
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hγ_cont.mono hsub)
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hη_cont
  set R : ℝ := max (max B₁ B₂) 0 + 1
  have hmin_pos : 0 < min s₀ s := lt_of_lt_of_le ha (le_min hs₀.1 hs.1)
  have hs₀_m : s₀ ∈ Set.Icc (min s₀ s) (max s₀ s) := ⟨min_le_left _ _, le_max_left _ _⟩
  have hs_m : s ∈ Set.Icc (min s₀ s) (max s₀ s) := ⟨min_le_right _ _, le_max_right _ _⟩
  have hγ_cut := eq_cutoffFlow_of_hasDerivAt P₀ hmin_pos (by positivity : 0 < R) hs₀_m
    (hγ_cont.mono hsub) hγ_init hγ_dsub (fun t ht ↦ (hB₁ t ht).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (by linarith)))) hs_m
  have hη_cut := eq_cutoffFlow_of_hasDerivAt P₀ hmin_pos (by positivity : 0 < R) hs₀_m
    hη_cont hη_init hη_deriv (fun t ht ↦ (hB₂ t ht).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (by linarith)))) hs_m
  dsimp only; rw [probFlowHeat_def, dite_eq_left hex]; exact hγ_cut.trans hη_cut.symm

private lemma exists_probFlowHeat_cutoff {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b) (_hM : 0 ≤ M) :
    ∃ (R : ℝ) (hR : 0 < R) (K : ℝ), 0 ≤ K ∧
      (∀ t ∈ Set.Icc a b, ∀ y : EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (cutoffField P₀ R hR t) y‖ ≤ K) ∧
      (∀ s₀ ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
        ∀ y₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) M,
          (∀ r ∈ Set.Icc a b, ‖ODE.nonautFlow (cutoffField P₀ R hR) a b s₀ y₀ r‖ < R) ∧
          ODE.nonautFlow (cutoffField P₀ R hR) a b s₀ y₀ s = probFlowHeat P₀ s₀ s y₀) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_norm_gradLogHeatConv_le P₀ ha hab
  set R : ℝ := max M 1 * Real.exp ((A + B) * (b - a)) + 1; have hR : 0 < R := by positivity
  obtain ⟨K, hK0, hcont, hlip, hK⟩ := cutoffField_cont_lip P₀ ha hR (b := b)
  refine ⟨R, hR, K, hK0, hK, fun s₀ hs₀ s hs y₀ hy₀ ↦ ?_⟩
  set γ : ℝ → EuclideanSpace ℝ (Fin d) := ODE.nonautFlow (cutoffField P₀ R hR) a b s₀ y₀
  have hγ_cont := ODE.continuousOn_nonautFlow hs₀ hcont hlip y₀
  have hγ_deriv : ∀ r ∈ Set.Ioo a b, HasDerivAt γ (cutoffField P₀ R hR r (γ r)) r :=
    fun r hr ↦ ODE.hasDerivAt_nonautFlow hs₀ hcont hlip y₀ hr
  have hgr := TauCeti.norm_le_exp_of_affine_deriv_bound hs₀ hγ_cont
    (fun r hr ↦ (hγ_deriv r hr).differentiableAt) hA hB
    (by simpa [γ, ODE.nonautFlow_init _ hs₀ y₀, Metric.mem_closedBall, dist_zero_right] using hy₀)
    fun r hr ↦ by
      rw [(hγ_deriv r hr).deriv, cutoffField, norm_smul, norm_neg,
        Real.norm_of_nonneg (bumpFn d R hR).nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) (bumpFn d R hR).le_one).trans
        (hAB r (Set.Ioo_subset_Icc_self hr) (γ r))
  have hstrict : ∀ r ∈ Set.Icc a b, ‖γ r‖ < R := fun r hr ↦ by
    have habs : |r - s₀| ≤ b - a :=
      abs_le.mpr ⟨by linarith [hr.1, hs₀.2], by linarith [hr.2, hs₀.1]⟩
    have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left habs (add_nonneg hA hB))) (by positivity : 0 ≤ max M 1)
    linarith [hgr r hr]
  refine ⟨hstrict, eq_probFlowHeat_of_hasDerivAt P₀ ha hs₀ hγ_cont (ODE.nonautFlow_init _ hs₀ y₀)
    (fun r hr ↦ by
      simpa [cutoffField_eq_of_norm_le P₀ hR r (hstrict r (Set.Ioo_subset_Icc_self hr)).le]
        using hγ_deriv r hr) hs⟩

/-- Time derivative of `probFlowHeat P₀ s₀ · y₀` (`0 < s₀`, `0 < s`). -/
theorem hasDerivAt_probFlowHeat {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ probFlowHeat P₀ s₀ r y₀)
      (-gradLogHeatConv P₀ s (probFlowHeat P₀ s₀ s y₀)) s := by
  set a := min s₀ s / 2; set b := max s₀ s + 1
  obtain ⟨ha, hab, hs₀_ioo, hs_ioo⟩ := mem_Ioo_half_add_one hs₀ hs
  obtain ⟨R, hR, _, _, _, heq⟩ := exists_probFlowHeat_cutoff P₀ ha hab (norm_nonneg y₀)
  obtain ⟨_, _, hcont, hlip, _⟩ := cutoffField_cont_lip P₀ ha hR (b := b)
  have hs₀_m : s₀ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs₀_ioo
  have hy₀_m : y₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ‖y₀‖ := by
    simp [Metric.mem_closedBall, dist_zero_right]
  have hd := ODE.hasDerivAt_nonautFlow hs₀_m hcont hlip y₀ hs_ioo
  have hev : (fun r ↦ ODE.nonautFlow (cutoffField P₀ R hR) a b s₀ y₀ r) =ᶠ[𝓝 s]
      fun r ↦ probFlowHeat P₀ s₀ r y₀ :=
    Filter.eventually_of_mem (Icc_mem_nhds hs_ioo.1 hs_ioo.2) fun r hr ↦ by
      dsimp only; exact (heq s₀ hs₀_m r hr y₀ hy₀_m).2
  obtain ⟨hstrict_s, hval⟩ := heq s₀ hs₀_m s (Set.Ioo_subset_Icc_self hs_ioo) y₀ hy₀_m
  rw [hval, cutoffField_eq_of_norm_le P₀ hR s
    (by rw [← hval]; exact (hstrict_s s (Set.Ioo_subset_Icc_self hs_ioo)).le)] at hd
  exact hd.congr_of_eventuallyEq hev.symm

/-- Cocycle (groupoid) law for `probFlowHeat` on `(0, ∞)`. -/
theorem probFlowHeat_comp {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s₀ s₁ s₂ : ℝ} (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    probFlowHeat P₀ s₁ s₂ (probFlowHeat P₀ s₀ s₁ y₀) = probFlowHeat P₀ s₀ s₂ y₀ := by
  set a := min (min s₀ s₁) s₂; set b := max (max s₀ s₁) s₂
  have ha : 0 < a := lt_min (lt_min hs₀ hs₁) hs₂
  have hs₀_m : s₀ ∈ Set.Icc a b :=
    ⟨(min_le_left _ s₂).trans (min_le_left s₀ s₁), (le_max_left s₀ s₁).trans (le_max_left _ s₂)⟩
  have hs₁_m : s₁ ∈ Set.Icc a b :=
    ⟨(min_le_left _ s₂).trans (min_le_right s₀ s₁), (le_max_right s₀ s₁).trans (le_max_left _ s₂)⟩
  have hs₂_m : s₂ ∈ Set.Icc a b := ⟨min_le_right _ s₂, le_max_right _ s₂⟩
  have hcont : ContinuousOn (fun t ↦ probFlowHeat P₀ s₀ t y₀) (Set.Icc a b) := by
    obtain ⟨R, hR, _, _, _, heq⟩ :=
      exists_probFlowHeat_cutoff P₀ ha (hs₀_m.1.trans hs₀_m.2) (norm_nonneg y₀)
    obtain ⟨_, _, hc, hlip, _⟩ := cutoffField_cont_lip P₀ ha hR (b := b)
    exact (ODE.continuousOn_nonautFlow hs₀_m hc hlip y₀).congr fun t ht ↦
      (heq s₀ hs₀_m t ht y₀ (by simp [Metric.mem_closedBall, dist_zero_right])).2.symm
  exact (eq_probFlowHeat_of_hasDerivAt P₀ ha hs₁_m hcont rfl
    (fun t ht ↦ hasDerivAt_probFlowHeat P₀ hs₀ (lt_of_lt_of_le ha ht.1.le) y₀) hs₂_m).symm

/-- Inverse flow law for `probFlowHeat` on `(0, ∞)`. -/
theorem probFlowHeat_inv {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs₁ : 0 < s₁)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    probFlowHeat P₀ s₁ s₀ (probFlowHeat P₀ s₀ s₁ y₀) = y₀ := by
  rw [probFlowHeat_comp P₀ hs₀ hs₁ hs₀ y₀, probFlowHeat_init]

/-- Smoothness (`C^∞`) of the flow map `y ↦ probFlowHeat P₀ s₀ s y` for `s₀, s > 0`. -/
theorem contDiff_probFlowHeat {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s) :
    ContDiff ℝ (∞ : ℕ∞ω) (probFlowHeat P₀ s₀ s) := by
  rw [contDiff_iff_contDiffAt]; intro y₀
  set a := min s₀ s; set b := max s₀ s
  obtain ⟨R, hR, _, _, hK, heq⟩ :=
    exists_probFlowHeat_cutoff P₀ (lt_min hs₀ hs) min_le_max (by positivity : 0 ≤ ‖y₀‖ + 1)
  obtain ⟨hsm, hiter, _⟩ := cutoffField_regular P₀ (lt_min hs₀ hs) hR (b := b)
  refine ((ODE.contDiff_infty_nonautFlow (F := cutoffField P₀ R hR)
    (⟨min_le_left _ _, le_max_left _ _⟩ : s₀ ∈ Set.Icc a b)
    (⟨min_le_right _ _, le_max_right _ _⟩ : s ∈ Set.Icc a b)
    hsm hiter hK).contDiffAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds y₀ zero_lt_one) fun y hy ↦
        (heq s₀ ⟨min_le_left _ _, le_max_left _ _⟩ s ⟨min_le_right _ _, le_max_right _ _⟩
          y (mem_closedBall_zero_of_ball hy)).2.symm)

/-- Joint continuity of `(s₀, s, y) ↦ probFlowHeat P₀ s₀ s y` on `(0, ∞) × (0, ∞) × E`. -/
theorem continuousOn_probFlowHeat {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] :
    ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ probFlowHeat P₀ p.1 p.2.1 p.2.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0 ×ˢ Set.univ) := by
  set E := EuclideanSpace ℝ (Fin d)
  intro ⟨s₀, s, y₀⟩ ⟨hs₀, hs, _⟩
  have hs₀ : 0 < s₀ := hs₀
  have hs : 0 < s := hs
  set a := min s₀ s / 2; set b := max s₀ s + 1
  obtain ⟨ha, hab, hs₀_ioo, hs_ioo⟩ := mem_Ioo_half_add_one hs₀ hs
  have hs₀_icc : s₀ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs₀_ioo
  obtain ⟨R, hR, _, _, _, heq⟩ :=
    exists_probFlowHeat_cutoff P₀ ha hab (by positivity : 0 ≤ ‖y₀‖ + 1)
  obtain ⟨K, hK_nn, hcont, hlip, _⟩ := cutoffField_cont_lip P₀ ha hR (b := b)
  set F := cutoffField P₀ R hR
  set Cexp : ℝ := Real.exp (K * (b - a))
  have hflow_cont : ContinuousAt (fun p : ℝ × ℝ × E ↦ ODE.nonautFlow F a b p.1 p.2.2 p.2.1)
      (s₀, s, y₀) := by
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hcont_s : ContinuousAt (ODE.nonautFlow F a b s₀ y₀) s :=
      (ODE.continuousOn_nonautFlow hs₀_icc hcont hlip y₀).continuousAt
        (Icc_mem_nhds hs_ioo.1 hs_ioo.2)
    have hcont_0 : ContinuousAt (ODE.nonautFlow F a b s₀ y₀) s₀ :=
      (ODE.continuousOn_nonautFlow hs₀_icc hcont hlip y₀).continuousAt
        (Icc_mem_nhds hs₀_ioo.1 hs₀_ioo.2)
    have ht_s : Filter.Tendsto (fun p : ℝ × ℝ × E ↦
        dist (ODE.nonautFlow F a b s₀ y₀ p.2.1) (ODE.nonautFlow F a b s₀ y₀ s))
        (𝓝 (s₀, s, y₀)) (𝓝 0) :=
      ((hcont_s.comp (continuous_fst.continuousAt.comp
        (continuous_snd.continuousAt : ContinuousAt (Prod.snd : ℝ × ℝ × E → ℝ × E) (s₀, s, y₀)))
        ).tendsto.dist tendsto_const_nhds).trans_eq (congrArg 𝓝 (dist_self _))
    have ht_init : Filter.Tendsto (fun p : ℝ × ℝ × E ↦
        (dist p.2.2 y₀ + dist (ODE.nonautFlow F a b s₀ y₀ p.1) y₀) * Cexp)
        (𝓝 (s₀, s, y₀)) (𝓝 0) := by
      have hy_t : Filter.Tendsto (fun p : ℝ × ℝ × E ↦ dist p.2.2 y₀) (𝓝 (s₀, s, y₀)) (𝓝 0) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ × E ↦ dist p.2.2 y₀).continuousAt.tendsto.trans_eq
          (congrArg 𝓝 (dist_self _))
      have h0_t : Filter.Tendsto (fun p : ℝ × ℝ × E ↦
          dist (ODE.nonautFlow F a b s₀ y₀ p.1) y₀) (𝓝 (s₀, s, y₀)) (𝓝 0) :=
        ((hcont_0.comp (continuous_fst.continuousAt :
          ContinuousAt (Prod.fst : ℝ × ℝ × E → ℝ) (s₀, s, y₀))).tendsto.dist
          tendsto_const_nhds).trans_eq (congrArg 𝓝 (by
            change dist (ODE.nonautFlow F a b s₀ y₀ s₀) y₀ = 0
            rw [ODE.nonautFlow_init F hs₀_icc y₀, dist_self]))
      exact ((hy_t.add h0_t).mul_const Cexp).trans_eq (by rw [add_zero, zero_mul])
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
      ((ht_init.add ht_s).trans_eq (by rw [add_zero]))
    have hopen : IsOpen (Set.Ioo a b ×ˢ (Set.Ioo a b ×ˢ (Set.univ : Set E))) :=
      isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)
    filter_upwards [hopen.mem_nhds ⟨hs₀_ioo, hs_ioo, Set.mem_univ _⟩] with p ⟨hp1, hp21, _⟩
    have hp1' := Set.Ioo_subset_Icc_self hp1
    have hp21' := Set.Ioo_subset_Icc_self hp21
    have hexp : Real.exp (K * |p.2.1 - p.1|) ≤ Cexp := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hK_nn)
      rw [abs_le]; constructor <;> linarith [hp1'.1, hp1'.2, hp21'.1, hp21'.2]
    have hd1 : dist (ODE.nonautFlow F a b p.1 p.2.2 p.2.1) (ODE.nonautFlow F a b s₀ y₀ p.2.1) ≤
        (dist p.2.2 y₀ + dist (ODE.nonautFlow F a b s₀ y₀ p.1) y₀) * Cexp := by
      rw [← ODE.nonautFlow_comp hs₀_icc hp1' hp21' hcont hlip y₀]
      exact (ODE.dist_nonautFlow_self_le hp1' hp21' hcont hlip p.2.2 _).trans
        (mul_le_mul (dist_triangle_right _ _ _) hexp (Real.exp_pos _).le
          (add_nonneg dist_nonneg dist_nonneg))
    exact (dist_triangle (ODE.nonautFlow F a b p.1 p.2.2 p.2.1)
      (ODE.nonautFlow F a b s₀ y₀ p.2.1) (ODE.nonautFlow F a b s₀ y₀ s)).trans
      (add_le_add hd1 le_rfl)
  refine (hflow_cont.congr_of_eventuallyEq ?_).continuousWithinAt
  have hopen : IsOpen (Set.Ioo a b ×ˢ (Set.Ioo a b ×ˢ Metric.ball y₀ 1)) :=
    isOpen_Ioo.prod (isOpen_Ioo.prod Metric.isOpen_ball)
  filter_upwards [hopen.mem_nhds ⟨hs₀_ioo, hs_ioo, Metric.mem_ball_self one_pos⟩]
    with p ⟨hp1, hp21, hpy⟩
  exact (heq p.1 (Set.Ioo_subset_Icc_self hp1) p.2.1 (Set.Ioo_subset_Icc_self hp21)
    p.2.2 (mem_closedBall_zero_of_ball hpy)).2.symm

/-- Initial-time derivative of `u ↦ probFlowHeat P₀ u s₁ y` (`t, s₁ > 0`). -/
theorem hasDerivAt_probFlowHeat_init {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {t s₁ : ℝ} (ht : 0 < t) (hs₁ : 0 < s₁)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun u ↦ probFlowHeat P₀ u s₁ y)
      (fderiv ℝ (probFlowHeat P₀ t s₁) y (gradLogHeatConv P₀ t y)) t := by
  set a := min t s₁ / 2; set b := max t s₁ + 1
  obtain ⟨ha, hab, ht_ioo, hs₁_ioo⟩ := mem_Ioo_half_add_one ht hs₁
  obtain ⟨R, hR, _, _, _, heq⟩ := exists_probFlowHeat_cutoff P₀ ha hab (by positivity : 0 ≤ ‖y‖ + 1)
  obtain ⟨_, _, hcont, hlip, _⟩ := cutoffField_cont_lip P₀ ha hR (b := b)
  have ht_icc := Set.Ioo_subset_Icc_self ht_ioo; have hs₁_icc := Set.Ioo_subset_Icc_self hs₁_ioo
  have hy_cb := mem_closedBall_zero_of_ball (Metric.mem_ball_self (x := y) one_pos)
  have hev_z : (fun z ↦ ODE.nonautFlow (cutoffField P₀ R hR) a b t z s₁) =ᶠ[𝓝 y]
      probFlowHeat P₀ t s₁ :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds y one_pos) fun z hz ↦
      (heq t ht_icc s₁ hs₁_icc z (mem_closedBall_zero_of_ball hz)).2
  have hd := (ODE.hasDerivWithinAt_nonautFlow_initTime ht_icc hs₁_icc hcont hlip
    (((contDiff_probFlowHeat P₀ ht hs₁).differentiable (by simp) y).congr_of_eventuallyEq
      hev_z)).hasDerivAt (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
  have hev_u : (fun u ↦ ODE.nonautFlow (cutoffField P₀ R hR) a b u y s₁) =ᶠ[𝓝 t]
      fun u ↦ probFlowHeat P₀ u s₁ y :=
    Filter.eventually_of_mem (Icc_mem_nhds ht_ioo.1 ht_ioo.2) fun u hu ↦ by
      dsimp only; exact (heq u hu s₁ hs₁_icc y hy_cb).2
  have hy_norm_lt : ‖y‖ < R := by
    simpa [ODE.nonautFlow_init _ ht_icc y] using (heq t ht_icc s₁ hs₁_icc y hy_cb).1 t ht_icc
  rw [show -cutoffField P₀ R hR t y = gradLogHeatConv P₀ t y by
    rw [cutoffField_eq_of_norm_le P₀ hR t hy_norm_lt.le, neg_neg], hev_z.fderiv_eq] at hd
  exact hd.congr_of_eventuallyEq hev_u.symm

/-- Uniform operator-norm bound for `fderiv ℝ (probFlowHeat P₀ r s₁) y` across `r ∈ [a, b]` and
`y ∈ K` for compact `K` and `[a, b] ⊆ (0, ∞)`. -/
theorem exists_norm_fderiv_probFlowHeat_le_of_isCompact {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {a b s₁ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs₁ : s₁ ∈ Set.Icc a b)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc a b, ∀ y ∈ K,
      ‖fderiv ℝ (probFlowHeat P₀ r s₁) y‖ ≤ C := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨MK, hMK⟩ := hK.isBounded.subset_closedBall (0 : E); set MK' : ℝ := max MK 0 + 1
  obtain ⟨R, hR, _, _, _, heq⟩ := exists_probFlowHeat_cutoff P₀ ha hab (by positivity : 0 ≤ MK')
  obtain ⟨Kcut, hKcut_nn, hcont_cut, hlip_cut, _⟩ := cutoffField_cont_lip P₀ ha hR (b := b)
  refine ⟨Real.exp (Kcut * (b - a)), (Real.exp_pos _).le, fun r hr y hyK ↦ ?_⟩
  have hy_ball : y ∈ Metric.ball (0 : E) MK' := by
    rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp (hMK hyK), le_max_left MK 0]
  have hev : (fun z ↦ ODE.nonautFlow (cutoffField P₀ R hR) a b r z s₁) =ᶠ[𝓝 y]
      probFlowHeat P₀ r s₁ :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_ball) fun z hz ↦
      (heq r hr s₁ hs₁ z (Metric.ball_subset_closedBall hz)).2
  rw [← hev.fderiv_eq]
  refine (ODE.norm_fderiv_nonautFlow_le hr hs₁ hcont_cut hlip_cut y).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hKcut_nn))
  rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hs₁.1, hs₁.2]

/-- Time derivative of the spatial Jacobian `r ↦ fderiv ℝ (probFlowHeat P₀ s₀ r) y₀` for
`s₀, s > 0`. -/
theorem hasDerivAt_fderiv_probFlowHeat {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r ↦ fderiv ℝ (probFlowHeat P₀ s₀ r) y₀)
      (-(fderiv ℝ (gradLogHeatConv P₀ s) (probFlowHeat P₀ s₀ s y₀)).comp
        (fderiv ℝ (probFlowHeat P₀ s₀ s) y₀)) s := by
  let E := EuclideanSpace ℝ (Fin d); set a := min s₀ s / 2; set b := max s₀ s + 1
  obtain ⟨ha, hab, hs₀_ioo, hs_ioo⟩ := mem_Ioo_half_add_one hs₀ hs
  have hs₀_icc := Set.Ioo_subset_Icc_self hs₀_ioo; have hs_icc := Set.Ioo_subset_Icc_self hs_ioo
  obtain ⟨R, hR, _, _, _, heq⟩ :=
    exists_probFlowHeat_cutoff P₀ ha hab (by positivity : 0 ≤ ‖y₀‖ + 1)
  obtain ⟨hsm, hiter, K, _, hK⟩ := cutoffField_regular P₀ ha hR (b := b)
  obtain ⟨_, _, hcont_F, hlip_F, _⟩ := cutoffField_cont_lip P₀ ha hR (b := b)
  let F := cutoffField P₀ R hR
  let Φ : E → C(Set.Icc a b, E) := fun y ↦ ⟨fun t ↦ ODE.nonautFlow F a b s₀ y t,
    (ODE.continuousOn_nonautFlow hs₀_icc hcont_F hlip_F y).comp_continuous
      continuous_subtype_val fun t ↦ t.2⟩
  have hΦ : ContDiff ℝ 1 Φ := by
    simpa using ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) hs₀_icc hcont_F
      (fun t ht ↦ (hsm t ht).of_le (by simp)) (fun k _ ↦ hiter k) hlip_F
  let bE := EuclideanSpace.basisFun (Fin d) ℝ
  let J : E → ℝ → E →L[ℝ] E := fun y t ↦ ∑ i : Fin d,
    (ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ (bE i)))
      (fderiv ℝ Φ y (bE i) (Set.projIcc a b hab t))
  have hJ_cont : Continuous (Function.uncurry J) := continuous_finsetSum Finset.univ fun i _ ↦
    (ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ (bE i))).continuous.comp
      (continuous_eval.comp (((((ContinuousLinearMap.apply ℝ C(Set.Icc a b, E)
        (bE i)).continuous.comp (hΦ.continuous_fderiv one_ne_zero)).comp continuous_fst)).prodMk
        ((continuous_projIcc (h := hab)).comp continuous_snd)))
  have hJ_eq : ∀ y : E, ∀ t ∈ Set.Icc a b,
      J y t = fderiv ℝ (fun z ↦ ODE.nonautFlow F a b s₀ z t) y := fun y t ht ↦ by
    have hcomp := (ContinuousMap.evalCLM (R := ℝ) (⟨t, ht⟩ : Set.Icc a b)).hasFDerivAt.comp y
      (hΦ.differentiable one_ne_zero y).hasFDerivAt
    change HasFDerivAt (fun z ↦ ODE.nonautFlow F a b s₀ z t) _ y at hcomp
    rw [hcomp.fderiv]; refine ContinuousLinearMap.ext fun v ↦ ?_
    have hsum : (∑ i : Fin d, ⟪bE i, v⟫_ℝ • fderiv ℝ Φ y (bE i)) = fderiv ℝ Φ y v := by
      simp_rw [← map_smul]; rw [← map_sum, bE.sum_repr']
    have hj : J y t v =
        ∑ i : Fin d, ⟪bE i, v⟫_ℝ • fderiv ℝ Φ y (bE i) (Set.projIcc a b hab t) := by simp [J]
    rw [hj, Set.projIcc_of_mem (h := hab) ht]
    simpa [ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply] using
      congrArg (fun g : C(Set.Icc a b, E) ↦ g ⟨t, ht⟩) hsum
  let DF : ℝ × E → E →L[ℝ] E := fun p ↦ fderiv ℝ (F p.1) p.2
  have hDF_cont : ContinuousOn DF (Set.Icc a b ×ˢ Set.univ) :=
    ((continuousMultilinearCurryFin1 ℝ E E).continuous.comp_continuousOn (hiter 1)).congr
      fun p _ ↦ ContinuousLinearMap.ext fun v ↦ by simp [DF, F]
  let H : ℝ → E →L[ℝ] E := fun t ↦
    (DF (Set.projIcc a b hab t, ODE.nonautFlow F a b s₀ y₀ (Set.projIcc a b hab t))).comp (J y₀ t)
  have hH_cont : Continuous H :=
    (ContinuousLinearMap.compL ℝ E E E).isBoundedBilinearMap.continuous.comp
      ((hDF_cont.comp_continuous
        ((continuous_subtype_val.comp (continuous_projIcc (h := hab))).prodMk
          ((ODE.continuousOn_nonautFlow hs₀_icc hcont_F hlip_F y₀).comp_continuous
            (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
            fun t ↦ (Set.projIcc a b hab t).2))
        fun t ↦ ⟨(Set.projIcc a b hab t).2, Set.mem_univ _⟩).prodMk
        (hJ_cont.comp (continuous_const.prodMk continuous_id)))
  have hfd_int : ∀ r ∈ Set.Ioo a b, fderiv ℝ (fun y ↦ ODE.nonautFlow F a b s₀ y r) y₀ =
      ContinuousLinearMap.id ℝ E + ∫ t in s₀..r, H t := fun r hr ↦ by
    have huIcc : Set.uIcc s₀ r ⊆ Set.Icc a b :=
      Set.uIcc_subset_Icc hs₀_icc (Set.Ioo_subset_Icc_self hr)
    have hΦ_eval : Continuous fun p : E × ℝ ↦ Φ p.1 (Set.projIcc a b hab p.2) :=
      continuous_eval.comp ((hΦ.continuous.comp continuous_fst).prodMk
        ((continuous_projIcc (h := hab)).comp continuous_snd))
    have hF1 : ContinuousOn (Function.uncurry fun y t ↦ F t (ODE.nonautFlow F a b s₀ y t))
        (Set.univ ×ˢ Set.uIcc s₀ r) :=
      (hcont_F.comp (continuousOn_snd.prodMk hΦ_eval.continuousOn)
        fun p (hp : p ∈ Set.univ ×ˢ Set.uIcc s₀ r) ↦ ⟨huIcc hp.2, Set.mem_univ _⟩).congr
        fun p (hp : p ∈ Set.univ ×ˢ Set.uIcc s₀ r) ↦ by
          dsimp only [Function.comp_def, Function.uncurry, Φ]
          rw [Set.projIcc_of_mem (h := hab) (huIcc hp.2)]; rfl
    have hF2 : ∀ t ∈ Set.uIcc s₀ r,
        DifferentiableOn ℝ (fun y ↦ F t (ODE.nonautFlow F a b s₀ y t)) Set.univ := fun t ht ↦
      (((hsm t (huIcc ht)).differentiable (by simp)).comp ((ODE.contDiff_infty_nonautFlow hs₀_icc
        (huIcc ht) hsm hiter hK).differentiable (by simp))).differentiableOn
    have hF3_all : Continuous fun p : E × ℝ ↦
        (DF (Set.projIcc a b hab p.2, Φ p.1 (Set.projIcc a b hab p.2))).comp (J p.1 p.2) :=
      (ContinuousLinearMap.compL ℝ E E E).isBoundedBilinearMap.continuous.comp
        ((hDF_cont.comp_continuous ((continuous_subtype_val.comp
          ((continuous_projIcc (h := hab)).comp continuous_snd)).prodMk hΦ_eval)
          fun p ↦ ⟨(Set.projIcc a b hab p.2).2, Set.mem_univ _⟩).prodMk hJ_cont)
    have hF3 : ContinuousOn (fun p : E × ℝ ↦
        fderiv ℝ (fun y ↦ F p.2 (ODE.nonautFlow F a b s₀ y p.2)) p.1)
        (Set.univ ×ˢ Set.uIcc s₀ r) :=
      hF3_all.continuousOn.congr fun p (hp : p ∈ Set.univ ×ˢ Set.uIcc s₀ r) ↦ by
        have hp2 : p.2 ∈ Set.Icc a b := huIcc hp.2
        rw [show (fun y ↦ F p.2 (ODE.nonautFlow F a b s₀ y p.2)) =
            F p.2 ∘ (fun y ↦ ODE.nonautFlow F a b s₀ y p.2) from rfl,
          fderiv_comp p.1 ((hsm p.2 hp2).differentiable (by simp) _)
            ((ODE.contDiff_infty_nonautFlow hs₀_icc hp2 hsm hiter hK).differentiable (by simp) _)]
        dsimp only [DF, F, Φ]; rw [Set.projIcc_of_mem (h := hab) hp2, hJ_eq p.1 p.2 hp2]; rfl
    have hid_add : HasFDerivAt (fun y ↦ y + ∫ t in s₀..r, F t (ODE.nonautFlow F a b s₀ y t)) _ y₀ :=
      (hasFDerivAt_id y₀).add (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
        (μ := volume) (x₀ := y₀) Filter.univ_mem hF1 hF2 hF3)
    rw [show (fun y ↦ ODE.nonautFlow F a b s₀ y r) = fun y ↦ y + ∫ t in s₀..r,
        F t (ODE.nonautFlow F a b s₀ y t) from funext fun y ↦
          ODE.nonautFlow_eq_integral hs₀_icc hcont_F hlip_F y (Set.Ioo_subset_Icc_self hr),
      hid_add.fderiv]
    congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc a b := huIcc ht
    rw [show (fun y ↦ F t (ODE.nonautFlow F a b s₀ y t)) =
        F t ∘ (fun y ↦ ODE.nonautFlow F a b s₀ y t) from rfl,
      fderiv_comp y₀ ((hsm t ht').differentiable (by simp) _)
        ((ODE.contDiff_infty_nonautFlow hs₀_icc ht' hsm hiter hK).differentiable (by simp) _)]
    dsimp only [H, DF, F]; rw [Set.projIcc_of_mem (h := hab) ht', hJ_eq y₀ t ht']
  have hev_y : ∀ r ∈ Set.Ioo a b,
      (fun y ↦ ODE.nonautFlow F a b s₀ y r) =ᶠ[𝓝 y₀] probFlowHeat P₀ s₀ r := fun r hr ↦
    Filter.eventually_of_mem (Metric.ball_mem_nhds y₀ one_pos) fun y hy ↦
      (heq s₀ hs₀_icc r (Set.Ioo_subset_Icc_self hr) y (mem_closedBall_zero_of_ball hy)).2
  have hd_int : HasDerivAt (fun r ↦ ContinuousLinearMap.id ℝ E + ∫ t in s₀..r, H t) (H s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hH_cont.intervalIntegrable s₀ s)
      hH_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hH_cont.continuousAt).const_add (ContinuousLinearMap.id ℝ E)
  have hev_r : (fun r ↦ ContinuousLinearMap.id ℝ E + ∫ t in s₀..r, H t) =ᶠ[𝓝 s]
      fun r ↦ fderiv ℝ (probFlowHeat P₀ s₀ r) y₀ :=
    Filter.eventually_of_mem (Ioo_mem_nhds hs_ioo.1 hs_ioo.2) fun r hr ↦ by
      dsimp only; rw [← hfd_int r hr, (hev_y r hr).fderiv_eq]
  have hHs : H s = -(fderiv ℝ (gradLogHeatConv P₀ s) (probFlowHeat P₀ s₀ s y₀)).comp
      (fderiv ℝ (probFlowHeat P₀ s₀ s) y₀) := by
    obtain ⟨hstrict, hval⟩ :=
      heq s₀ hs₀_icc s hs_icc y₀ (mem_closedBall_zero_of_ball (Metric.mem_ball_self one_pos))
    have hev_F : F s =ᶠ[𝓝 (probFlowHeat P₀ s₀ s y₀)] fun z ↦ -gradLogHeatConv P₀ s z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr
        (by rw [dist_zero_right, ← hval]; exact hstrict s hs_icc))] with z hz
      exact cutoffField_eq_of_norm_le P₀ hR s
        (by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le)
    dsimp only [H, DF]
    rw [Set.projIcc_of_mem (h := hab) hs_icc, hval, hJ_eq y₀ s hs_icc, (hev_y s hs_ioo).fderiv_eq,
      hev_F.fderiv_eq, show fderiv ℝ (fun z ↦ -gradLogHeatConv P₀ s z) (probFlowHeat P₀ s₀ s y₀) =
        -fderiv ℝ (gradLogHeatConv P₀ s) (probFlowHeat P₀ s₀ s y₀) from fderiv_neg,
      ContinuousLinearMap.neg_comp]
  exact (hd_int.congr_of_eventuallyEq hev_r.symm).congr_deriv hHs

end HeatFlow

end

end Papers.arxiv_2410_23285

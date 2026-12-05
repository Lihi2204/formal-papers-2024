module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3ConstRobinPDE
public import Papers.arxiv_2408_08748.Section3ParabolicBounds
public import Papers.arxiv_2408_08748.Section3RobinSolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Section 3 (Part III-C2): Joint Continuity & One-Step Comparison for `constRobinSol`

Establishes joint continuity of `constRobinSol` on `[0, ∞) × [0, ∞)` and proves nonnegativity
and one-step constant-Robin sandwich comparison for `robinHeatSolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory ProbabilityTheory

private lemma constRobinSol_continuousWithinAt_zero {ε β C₀ A₀ x₀ : ℝ} {φ : ℝ → ℝ}
    (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀) (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_bd : ∀ y ≥ 0, |φ y| ≤ C₀ * Real.exp (A₀ * y)) (hx₀ : 0 ≤ x₀) :
    ContinuousWithinAt (Function.uncurry (constRobinSol ε β φ)) (Ici 0 ×ˢ Ici 0) (x₀, 0) := by
  let φe : ℝ → ℝ := fun y ↦ φ |y|
  have hφe_cont : Continuous φe := hφ_cont.comp_continuous continuous_abs (fun y ↦ abs_nonneg y)
  let Ge : ℝ × ℝ → ℝ := fun p ↦
    ∫ z : ℝ, (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) * φe (p.1 + Real.sqrt (4 * ε * p.2) * z)
  let S := Ioo (x₀ - 1) (x₀ + 1) ×ˢ Ico (0 : ℝ) 1
  have hS_nhds : S ∈ 𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (x₀, (0 : ℝ)) :=
    mem_nhdsWithin.mpr ⟨Ioo (x₀ - 1) (x₀ + 1) ×ˢ Iio 1, isOpen_Ioo.prod isOpen_Iio,
      ⟨⟨by linarith, by linarith⟩, by norm_num⟩,
      fun ⟨_, _⟩ ⟨⟨hx, ht_lt⟩, ⟨_, ht0⟩⟩ ↦ ⟨hx, ⟨ht0, ht_lt⟩⟩⟩
  let R := |x₀| + 1; let σ_max := Real.sqrt (4 * ε)
  let bound : ℝ → ℝ := fun z ↦
    (Real.sqrt Real.pi)⁻¹ * C₀ * Real.exp (A₀ * R) * Real.exp (-1 * z ^ 2 + (A₀ * σ_max) * |z|)
  have hbound_int : Integrable bound volume := by
    have hi := integrable_pow_abs_mul_exp_neg one_pos (mul_nonneg hA₀ (Real.sqrt_nonneg (4 * ε))) 0
    simpa only [pow_zero, one_mul] using
      hi.const_mul ((Real.sqrt Real.pi)⁻¹ * C₀ * Real.exp (A₀ * R))
  have hGe_cont : Continuous (fun p : S ↦ Ge p.1) := by
    refine continuous_of_dominated
      (fun p ↦ ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.pow 2).neg)).mul (hφe_cont.comp
        (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      (fun ⟨⟨x, t⟩, ⟨hx1, hx2⟩, ⟨ht0, ht1⟩⟩ ↦ ae_of_all _ fun z ↦ ?_) hbound_int
      (ae_of_all _ fun z ↦ (continuous_const.mul (hφe_cont.comp (continuous_fst.add
        (((continuous_const.mul continuous_snd).sqrt).mul continuous_const)))).comp
        continuous_subtype_val)
    have hxR : |x| ≤ R := abs_le.mpr ⟨by linarith [neg_abs_le x₀], by linarith [le_abs_self x₀]⟩
    have hσ_le : Real.sqrt (4 * ε * t) ≤ σ_max := Real.sqrt_le_sqrt (by nlinarith)
    have harg : |x + Real.sqrt (4 * ε * t) * z| ≤ R + σ_max * |z| :=
      (abs_add_le _ _).trans (add_le_add hxR
        (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; gcongr))
    have hφ_z : |φe (x + Real.sqrt (4 * ε * t) * z)| ≤
        C₀ * Real.exp (A₀ * (R + σ_max * |z|)) :=
      (hφ_bd _ (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left harg hA₀)) hC₀)
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hφ_z (by positivity)).trans_eq
      (by dsimp only [bound]; rw [mul_add, Real.exp_add, Real.exp_add]; ring_nf)
  have hGe_cwa : ContinuousWithinAt Ge (Ici 0 ×ˢ Ici 0) (x₀, 0) :=
    ((continuousWithinAt_iff_continuousAt_domRestrict Ge (⟨⟨by linarith, by linarith⟩,
      ⟨le_rfl, zero_lt_one⟩⟩ : (x₀, (0 : ℝ)) ∈ S)).mpr
      hGe_cont.continuousAt).mono_of_mem_nhdsWithin hS_nhds
  have hGe_at : ∀ x : ℝ, Ge (x, 0) = φ |x| := fun x ↦ by
    dsimp only [Ge]; simp only [mul_zero, Real.sqrt_zero, zero_mul, add_zero]
    rw [show (fun z : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) * φe x) =
        fun z ↦ ((Real.sqrt Real.pi)⁻¹ * φe x) * Real.exp (-(1 : ℝ) * z ^ 2) from
        funext fun _ ↦ by rw [neg_mul, one_mul]; ring,
      integral_const_mul, integral_gaussian (1 : ℝ), div_one]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']; rfl
  have hGe_pos : ∀ {x t : ℝ}, 0 < t →
      Ge (x, t) = ∫ y in Ioi (0 : ℝ),
        (halfLineHeatKernel ε (x - y) t + halfLineHeatKernel ε (x + y) t) * φ y := by
    intro x t ht
    have hsub : Ge (x, t) = ∫ y : ℝ, halfLineHeatKernel ε (x - y) t * φe y := by
      set σ := Real.sqrt (4 * ε * t); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
      have hscale := Measure.integral_comp_mul_left
        (fun u : ℝ ↦ halfLineHeatKernel ε (-u) t * φe (x + u)) σ
      rw [abs_of_pos (inv_pos.mpr hσ_pos), smul_eq_mul] at hscale
      have h1 : (∫ u : ℝ, halfLineHeatKernel ε (-u) t * φe (x + u)) = Ge (x, t) := by
        rw [show (∫ u : ℝ, halfLineHeatKernel ε (-u) t * φe (x + u)) =
            ∫ z : ℝ, σ * (halfLineHeatKernel ε (-(σ * z)) t * φe (x + σ * z)) from by
            symm; rw [integral_const_mul, hscale]; field_simp [hσ_pos.ne']]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [halfLineHeatKernel_neg_x, halfLineHeatKernel_def]
        have hsqrt_eq : Real.sqrt (4 * Real.pi * ε * t) = Real.sqrt Real.pi * σ := by
          dsimp only [σ]; rw [← Real.sqrt_mul Real.pi_pos.le]; congr 1; ring
        have hexp_eq : -((σ * z) ^ 2) / (4 * ε * t) = -z ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hε.ne', ht.ne']
        rw [hsqrt_eq, hexp_eq, mul_inv_rev,
          show σ * (σ⁻¹ * (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2) * φe (x + σ * z)) =
            (σ * σ⁻¹) * ((Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2)) * φe (x + σ * z) by ring,
          mul_inv_cancel₀ hσ_pos.ne', one_mul]
      rw [← h1, ← integral_add_left_eq_self (fun y ↦ halfLineHeatKernel ε (x - y) t * φe y) x]
      exact integral_congr_ae (ae_of_all _ fun u ↦ by dsimp only; rw [show x - (x + u) =
        -u by ring])
    rw [hsub]
    let f₁ := fun y ↦ halfLineHeatKernel ε (x - y) t * φ y
    let f₂ := fun y ↦ halfLineHeatKernel ε (x + y) t * φ y
    have hf₁_int : IntegrableOn f₁ (Ioi 0) volume := by
      refine ((halfLineHeatKernel_mul_exp_bound hε ht hA₀ x ht le_rfl).1.const_mul
        C₀).integrableOn.mono' (((continuous_halfKer_y ε x t).continuousOn.mul
          (hφ_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfLineHeatKernel_nonneg hε.le ht.le _),
        abs_of_pos hy]
      exact (mul_le_mul_of_nonneg_left (hφ_bd y hy.le)
        (halfLineHeatKernel_nonneg hε.le ht.le _)).trans_eq (by ring)
    have hf₂_int : IntegrableOn f₂ (Ioi 0) volume := by
      refine ((halfLineHeatKernel_mul_exp_bound hε ht hA₀ (-x) ht le_rfl).1.const_mul
        C₀).integrableOn.mono' (((continuous_halfKerAdd_y ε x t).continuousOn.mul
          (hφ_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (halfLineHeatKernel_nonneg hε.le ht.le _),
        halfKerAdd_eq_sub_neg, abs_of_pos hy]
      exact (mul_le_mul_of_nonneg_left (hφ_bd y hy.le)
        (halfLineHeatKernel_nonneg hε.le ht.le _)).trans_eq (by ring)
    rw [show (∫ y in Ioi (0 : ℝ), (halfLineHeatKernel ε (x - y) t + halfLineHeatKernel ε (x +
      y) t) *
        φ y) = (∫ y in Ioi (0 : ℝ), f₁ y) + ∫ y in Ioi (0 : ℝ), f₂ y from by
      rw [← integral_add hf₁_int hf₂_int]; exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp [f₁, f₂]; ring)]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self (fun y ↦ (Ioi (0 : ℝ)).indicator f₂ y),
      ← integral_add ((integrable_indicator_iff measurableSet_Ioi).mpr hf₁_int)
        (((integrable_indicator_iff measurableSet_Ioi).mpr hf₂_int).comp_neg)]
    refine integral_congr_ae ?_
    have hne0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
      rw [ae_iff, show {y : ℝ | ¬y ≠ 0} = {0} from by ext y; simp]; exact measure_singleton 0
    filter_upwards [hne0] with y hy0
    rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
    · rw [indicator_of_notMem (not_lt.mpr hy_neg.le), indicator_of_mem (neg_pos.mpr hy_neg),
        zero_add]; dsimp only [f₂, φe]; rw [abs_of_neg hy_neg]; ring_nf
    · rw [indicator_of_mem hy_pos, indicator_of_notMem (not_lt.mpr (neg_nonpos.mpr hy_pos.le)),
        add_zero]; dsimp only [f₁, φe]; rw [abs_of_pos hy_pos]
  let R_rem : ℝ × ℝ → ℝ := fun p ↦
    if p.2 ≤ 0 then 0
    else ∫ y in Ioi (0 : ℝ), (β / ε) * halfLineHeatMode ε (-β) (-(p.1 + y)) p.2 * φ y
  have hmode_int : ∀ {x t : ℝ}, 0 ≤ x → 0 < t → t ≤ 1 →
      IntegrableOn (fun y ↦ (β / ε) * halfLineHeatMode ε (-β) (-(x + y)) t * φ y) (Ioi 0) volume ∧
      |∫ y in Ioi (0 : ℝ), (β / ε) * halfLineHeatMode ε (-β) (-(x + y)) t * φ y| ≤
        (|β| / ε * (Real.sqrt (4 * Real.pi * ε) * Real.exp (β ^ 2 / (2 * ε))) * C₀ *
          (Real.sqrt 2 * Real.exp (2 * ε * A₀ ^ 2) * Real.exp (A₀ * x))) * Real.sqrt t := by
    intro x t hx ht ht1
    have hb2 := halfLineHeatKernel_mul_exp_bound hε zero_lt_one hA₀ (-x) ht ht1
    let K_e := |β| / ε * (Real.sqrt (4 * Real.pi * ε) * Real.exp (β ^ 2 / (2 * ε))) * C₀ *
      Real.sqrt t
    have hdom_e : IntegrableOn (fun y : ℝ ↦
        K_e * (halfLineHeatKernel ε ((-x) - y) t * Real.exp (A₀ * |y|))) (Ioi 0) volume :=
      (hb2.1.const_mul K_e).integrableOn
    have hpt : ∀ y ∈ Ioi (0 : ℝ), ‖(β / ε) * halfLineHeatMode ε (-β) (-(x + y)) t * φ y‖ ≤
        K_e * (halfLineHeatKernel ε ((-x) - y) t * Real.exp (A₀ * |y|)) := fun y hy ↦ by
      have hmode := halfLineHeatMode_neg_bound_nonneg hε ht β (add_nonneg hx (mem_Ioi.mp hy).le)
      have hsqrt_eq : Real.sqrt (4 * Real.pi * ε * t) =
          Real.sqrt (4 * Real.pi * ε) * Real.sqrt t := by rw [← Real.sqrt_mul (by positivity)]
      have hexp_t : Real.exp (β ^ 2 * t / (2 * ε)) ≤ Real.exp (β ^ 2 / (2 * ε)) :=
        Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg β]) (by positivity))
      have hmode_le : halfLineHeatMode ε (-β) (-(x + y)) t ≤
          Real.sqrt (4 * Real.pi * ε) * Real.exp (β ^ 2 / (2 * ε)) * Real.sqrt t *
            halfLineHeatKernel ε ((-x) - y) t := by
        calc _ ≤ Real.sqrt (4 * Real.pi * ε * t) * Real.exp (β ^ 2 * t / (2 * ε)) *
              halfLineHeatKernel ε (x + y) t := hmode
          _ ≤ Real.sqrt (4 * Real.pi * ε) * Real.sqrt t * Real.exp (β ^ 2 / (2 * ε)) *
              halfLineHeatKernel ε (x + y) t := by
              rw [hsqrt_eq]; exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_t (by positivity))
                (halfLineHeatKernel_nonneg hε.le ht.le _)
          _ = _ := by rw [halfKerAdd_eq_sub_neg]; ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos hε,
        abs_of_nonneg (halfLineHeatMode_nonneg _ _ _ _)]
      have hnn : 0 ≤ (|β| / ε) * (Real.sqrt (4 * Real.pi * ε) * Real.exp (β ^ 2 / (2 * ε)) *
          Real.sqrt t * halfLineHeatKernel ε ((-x) - y) t) :=
        mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (halfLineHeatKernel_nonneg hε.le ht.le _))
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hmode_le (div_nonneg (abs_nonneg β) hε.le))
        (hφ_bd y hy.le) (abs_nonneg _) hnn
      rw [abs_of_pos hy]; exact hm.trans_eq (by dsimp [K_e]; ring)
    have hint_e : IntegrableOn (fun y ↦
        (β / ε) * halfLineHeatMode ε (-β) (-(x + y)) t * φ y) (Ioi 0) volume := by
      refine hdom_e.mono' (((continuous_const.mul (continuous_halfMode_y ε β x t)).continuousOn.mul
        (hφ_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; exact hpt y hy
    refine ⟨hint_e, ?_⟩
    have hnorm := (norm_integral_le_integral_norm _).trans (integral_mono_ae hint_e.norm hdom_e
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          exact hpt y hy))
    have hset : (∫ y in Ioi (0 : ℝ), K_e * (halfLineHeatKernel ε ((-x) - y) t *
          Real.exp (A₀ * |y|))) ≤
        K_e * ∫ y : ℝ, halfLineHeatKernel ε ((-x) - y) t * Real.exp (A₀ * |y|) := by
      rw [← integral_const_mul]
      exact setIntegral_le_integral (s := Ioi (0 : ℝ)) (hb2.1.const_mul K_e)
        (ae_of_all _ fun y ↦ mul_nonneg (by positivity)
          (mul_nonneg (halfLineHeatKernel_nonneg hε.le ht.le _) (Real.exp_pos _).le))
    have hbd := hb2.2; rw [mul_one, abs_neg, abs_of_nonneg hx] at hbd
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (hset.trans ((mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq
      (by dsimp [K_e]; ring)))
  let M_rem := |β| / ε * (Real.sqrt (4 * Real.pi * ε) * Real.exp (β ^ 2 / (2 * ε))) * C₀ *
    (Real.sqrt 2 * Real.exp (2 * ε * A₀ ^ 2) * Real.exp (A₀ * (x₀ + 1)))
  have hS₀_nhds : Icc (0 : ℝ) (x₀ + 1) ×ˢ Ico (0 : ℝ) 1 ∈
      𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (x₀, (0 : ℝ)) :=
    mem_nhdsWithin.mpr ⟨Iio (x₀ + 1) ×ˢ Iio 1, isOpen_Iio.prod isOpen_Iio,
      ⟨lt_add_one x₀, zero_lt_one⟩,
      fun ⟨_, _⟩ ⟨⟨hx, ht⟩, ⟨hx0, ht0⟩⟩ ↦ ⟨⟨hx0, hx.le⟩, ⟨ht0, ht⟩⟩⟩
  have hM_tendsto : Tendsto (fun p : ℝ × ℝ ↦ M_rem * Real.sqrt p.2)
      (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (x₀, (0 : ℝ))) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ M_rem * Real.sqrt p.2) :=
      continuous_const.mul continuous_snd.sqrt
    simpa [Real.sqrt_zero, mul_zero] using
      (hc.continuousAt (x := (x₀, (0 : ℝ)))).tendsto.mono_left nhdsWithin_le_nhds
  have hR_rem_tendsto : Tendsto R_rem (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (x₀, (0 : ℝ))) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun p ↦ norm_nonneg (R_rem p))
      (Filter.eventually_of_mem hS₀_nhds fun ⟨x, t⟩ ⟨⟨hx0, hx1⟩, ⟨_, ht1⟩⟩ ↦ ?_)
      hM_tendsto)
    rw [Real.norm_eq_abs]; dsimp only [R_rem]; split_ifs with ht0
    · rw [abs_zero]; exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    · exact (hmode_int hx0 (not_le.mp ht0) ht1.le).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx1 hA₀)) (by positivity))
          (by positivity)) (Real.sqrt_nonneg _))
  have h_eq : ∀ p ∈ Icc (0 : ℝ) (x₀ + 1) ×ˢ Ico (0 : ℝ) 1,
      Function.uncurry (constRobinSol ε β φ) p = Ge p + R_rem p := by
    intro ⟨x, t⟩ ⟨⟨hx0, _⟩, ⟨ht0, ht1⟩⟩; dsimp only [Function.uncurry, R_rem]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [constRobinSol_of_nonpos le_rfl, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, add_zero,
        hGe_at x, abs_of_nonneg hx0]
    · rw [constRobinSol_of_pos ht_pos, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_pos),
        hGe_pos ht_pos]
      have hint_all := constRobinSol_integrableOn (β := β) hε hC₀ hA₀ hφ_cont hφ_bd x ht_pos
      have hint_3 := (hmode_int hx0 ht_pos ht1.le).1
      have hint_12 : IntegrableOn (fun y : ℝ ↦
            (halfLineHeatKernel ε (x - y) t + halfLineHeatKernel ε (x + y) t) * φ y)
          (Ioi 0) volume := (hint_all.sub hint_3).congr_fun
        (fun y _ ↦ by dsimp only [Pi.sub_apply]; rw [constRobinHeatKernel_def]; ring)
        measurableSet_Ioi
      rw [← integral_add hint_12 hint_3]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [constRobinHeatKernel_def]; ring)
  have hGe_t : Tendsto Ge (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (x₀, (0 : ℝ))) (𝓝 (φ x₀)) := by
    simpa [hGe_at x₀, abs_of_nonneg hx₀] using hGe_cwa.tendsto
  have hsum : Tendsto (fun p : ℝ × ℝ ↦ Ge p + R_rem p)
      (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (x₀, (0 : ℝ))) (𝓝 (φ x₀ + 0)) :=
    hGe_t.add hR_rem_tendsto
  rw [add_zero] at hsum
  dsimp only [ContinuousWithinAt, Function.uncurry]
  rw [constRobinSol_of_nonpos le_rfl]
  exact hsum.congr' (Filter.eventually_of_mem hS₀_nhds fun p hp ↦ (h_eq p hp).symm)

/-- Joint continuity of `constRobinSol ε β φ` on `[0, ∞) × [0, ∞)` for exponentially bounded
continuous initial data `φ` on `[0, ∞)`. -/
theorem constRobinSol_continuousOn {ε β C₀ A₀ : ℝ} {φ : ℝ → ℝ}
    (hε : 0 < ε) (hC₀ : 0 ≤ C₀) (hA₀ : 0 ≤ A₀)
    (hφ_cont : ContinuousOn φ (Ici 0))
    (hφ_bd : ∀ y ≥ 0, |φ y| ≤ C₀ * Real.exp (A₀ * y)) :
    ContinuousOn (Function.uncurry (constRobinSol ε β φ)) (Ici 0 ×ˢ Ici 0) := by
  intro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_pos
  · exact constRobinSol_continuousWithinAt_zero hε hC₀ hA₀ hφ_cont hφ_bd hx₀
  · obtain ⟨hp1, _⟩ := constRobinSol_hasFDerivAt_on_box (β := β) hε hC₀ hA₀ hφ_cont hφ_bd
      (by positivity : 0 < |x₀| + 1) (by positivity : 0 < t₀ / 2)
      (by linarith : t₀ / 2 < t₀ + 1)
    exact (hp1 (x₀, t₀) ⟨⟨by linarith [neg_abs_le x₀], by linarith [le_abs_self x₀]⟩,
      ⟨by linarith, by linarith⟩⟩).continuousAt.continuousWithinAt

/-- Nonnegativity of `robinHeatSolution` on `[0, ∞) × [0, ∞)` via the Phragmén–Lindelöf
comparison principle. -/
theorem robinHeatSolution_nonneg_of_comparison {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε : ℝ} (hε : 0 < ε)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ robinHeatSolution k j u₀ u_b ε x t := by
  set T := max 1 t; have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
  have hβ_cont : Continuous (fun s ↦ |shiftedBurgersVel k j (u_b s)|) :=
    continuous_abs.comp (by simp_rw [shiftedBurgersVel_def]; exact hub.sub continuous_const)
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) hβ_cont.continuousOn
  obtain ⟨C, A, hC, hA, hbd⟩ := robinHeatSolution_exp_growth hu₀ hub hε hT
  refine robin_comparison_nonneg hε hT (abs_nonneg _) (fun s hs ↦ hs₀ ⟨hs.1.le, hs.2⟩)
    ((continuousOn_robinHeatSolution hu₀ hub hε).mono (prod_mono_right Icc_subset_Ici_self))
    (fun z hz s hs ↦ (robinHeatSolution_smooth_heat hu₀ hub hε).2 z hz s hs.1)
    ⟨C, A, hC.le, hA.le, fun z hz s hs ↦ (neg_le_abs _).trans (hbd z hz s hs)⟩
    (fun z hz ↦ by
      rw [robinHeatSolution_initial k j u₀ u_b ε z hz]
      exact (initialHeatExtension_pos k j u₀ ε z).le)
    (fun s hs ↦ by
      refine ⟨-(shiftedBurgersVel k j (u_b s) / (2 * ε)) * robinHeatSolution k j u₀ u_b ε 0 s,
        (robinHeatSolution_hasDerivWithinAt_zero hu₀ hub hε s hs.1).1, ?_⟩
      field_simp [hε.ne']; ring_nf; exact le_rfl)
    x hx t ⟨ht, le_max_right 1 t⟩

private lemma robin_comparison_sub {ε Δt β₀ : ℝ} (hε : 0 < ε) (hΔt : 0 < Δt) {f g : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ Icc 0 Δt))
    (hg_cont : ContinuousOn (Function.uncurry g) (Ici 0 ×ˢ Icc 0 Δt))
    (hf_pde : ∀ x > 0, ∀ τ ∈ Ioc 0 Δt,
      HasDerivAt (fun s ↦ f x s) (deriv (fun s ↦ f x s) τ) τ ∧
      HasDerivAt (fun z ↦ f z τ) (deriv (fun z ↦ f z τ) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun w ↦ f w τ) z)
        (deriv (fun z ↦ deriv (fun w ↦ f w τ) z) x) x ∧
      deriv (fun s ↦ f x s) τ = ε * deriv (fun z ↦ deriv (fun w ↦ f w τ) z) x)
    (hg_pde : ∀ x > 0, ∀ τ ∈ Ioc 0 Δt,
      HasDerivAt (fun s ↦ g x s) (deriv (fun s ↦ g x s) τ) τ ∧
      HasDerivAt (fun z ↦ g z τ) (deriv (fun z ↦ g z τ) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun w ↦ g w τ) z)
        (deriv (fun z ↦ deriv (fun w ↦ g w τ) z) x) x ∧
      deriv (fun s ↦ g x s) τ = ε * deriv (fun z ↦ deriv (fun w ↦ g w τ) z) x)
    (hf_bd : ∃ C₁ A₁ : ℝ, 0 ≤ C₁ ∧ 0 ≤ A₁ ∧
      ∀ x ≥ 0, ∀ τ ∈ Icc 0 Δt, |f x τ| ≤ C₁ * Real.exp (A₁ * x))
    (hg_bd : ∃ C₂ A₂ : ℝ, 0 ≤ C₂ ∧ 0 ≤ A₂ ∧
      ∀ x ≥ 0, ∀ τ ∈ Icc 0 Δt, |g x τ| ≤ C₂ * Real.exp (A₂ * x))
    (hinit : ∀ x ≥ 0, g x 0 ≤ f x 0)
    (hbc : ∀ τ ∈ Ioc 0 Δt, ∃ df dg : ℝ,
      HasDerivWithinAt (fun z ↦ f z τ) df (Ici 0) 0 ∧
      HasDerivWithinAt (fun z ↦ g z τ) dg (Ici 0) 0 ∧
      2 * ε * (df - dg) + β₀ * (f 0 τ - g 0 τ) ≤ 0) :
    ∀ x ≥ 0, ∀ τ ∈ Icc 0 Δt, g x τ ≤ f x τ := by
  let D : ℝ → ℝ → ℝ := fun x τ ↦ f x τ - g x τ
  obtain ⟨C₁, A₁, hC₁, hA₁, hf_le⟩ := hf_bd; obtain ⟨C₂, A₂, hC₂, hA₂, hg_le⟩ := hg_bd
  have hcmp := robin_comparison_nonneg hε hΔt (abs_nonneg β₀) (fun _ _ ↦ le_rfl)
    (β := fun _ ↦ β₀) (D := D) (hf_cont.sub hg_cont)
    (fun x hx τ hτ ↦ by
      obtain ⟨hft, hfx, hfxx, hfeq⟩ := hf_pde x hx τ hτ
      obtain ⟨hgt, hgx, hgxx, hgeq⟩ := hg_pde x hx τ hτ
      have hDt : HasDerivAt (fun s ↦ D x s)
          (deriv (fun s ↦ f x s) τ - deriv (fun s ↦ g x s) τ) τ := hft.sub hgt
      have hDx : HasDerivAt (fun z ↦ D z τ)
          (deriv (fun z ↦ f z τ) x - deriv (fun z ↦ g z τ) x) x := hfx.sub hgx
      have hDxx : HasDerivAt (fun z ↦ deriv (fun w ↦ D w τ) z)
          (deriv (fun z ↦ deriv (fun w ↦ f w τ) z) x -
            deriv (fun z ↦ deriv (fun w ↦ g w τ) z) x) x :=
        (hfxx.sub hgxx).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun z hz ↦ by
            dsimp only
            exact deriv_sub (hf_pde z hz τ hτ).2.1.differentiableAt
              (hg_pde z hz τ hτ).2.1.differentiableAt)
      refine ⟨hDt.deriv ▸ hDt, hDx.deriv ▸ hDx, hDxx.deriv ▸ hDxx, ?_⟩
      rw [hDt.deriv, hDxx.deriv, hfeq, hgeq]; ring)
    ⟨C₁ + C₂, max A₁ A₂, add_nonneg hC₁ hC₂, le_trans hA₁ (le_max_left _ _), fun x hx τ hτ ↦ by
      have h1 := (hf_le x hx τ hτ).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) hx)) hC₁)
      have h2 := (hg_le x hx τ hτ).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) hx)) hC₂)
      have hsum : C₁ * Real.exp (max A₁ A₂ * x) + C₂ * Real.exp (max A₁ A₂ * x) =
          (C₁ + C₂) * Real.exp (max A₁ A₂ * x) := by ring
      dsimp only [D]; linarith [le_abs_self (g x τ), neg_le_abs (f x τ)]⟩
    (fun x hx ↦ sub_nonneg.mpr (hinit x hx))
    (fun τ hτ ↦ by obtain ⟨df, dg, hdf, hdg, hle⟩ := hbc τ hτ; exact ⟨df - dg, hdf.sub hdg, hle⟩)
  exact fun x hx τ hτ ↦ sub_nonneg.mp (hcmp x hx τ hτ)

/-- One-step constant-Robin sandwich comparison for `robinHeatSolution`:
on `[t₁, t₁ + Δt]`, constant-coefficient Robin evolutions with `βlo ≤ β(s) ≤ βhi` bracket
`robinHeatSolution`. -/
theorem robinHeatSolution_one_step_sandwich {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {ε t₁ Δt : ℝ} (hε : 0 < ε) (ht₁ : 0 ≤ t₁) (hΔt : 0 < Δt) {βlo βhi : ℝ}
    (hβ : ∀ s ∈ Icc t₁ (t₁ + Δt),
      βlo ≤ shiftedBurgersVel k j (u_b s) ∧ shiftedBurgersVel k j (u_b s) ≤ βhi) :
    ∀ x ≥ 0, ∀ τ ∈ Icc 0 Δt,
      constRobinSol ε βlo (fun y ↦ robinHeatSolution k j u₀ u_b ε y t₁) x τ ≤
        robinHeatSolution k j u₀ u_b ε x (t₁ + τ) ∧
      robinHeatSolution k j u₀ u_b ε x (t₁ + τ) ≤
        constRobinSol ε βhi (fun y ↦ robinHeatSolution k j u₀ u_b ε y t₁) x τ := by
  let φ : ℝ → ℝ := fun y ↦ robinHeatSolution k j u₀ u_b ε y t₁
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    (continuousOn_robinHeatSolution (k := k) (j := j) hu₀ hub hε).comp
      (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht₁⟩
  obtain ⟨C₀, A₀, hC₀, hA₀, hφ_bd'⟩ := robinHeatSolution_exp_growth (k := k) (j := j) hu₀ hub hε
    (T := max 1 t₁) (lt_of_lt_of_le zero_lt_one (le_max_left 1 t₁))
  have hφ_bd : ∀ y ≥ 0, |φ y| ≤ C₀ * Real.exp (A₀ * y) := fun y hy ↦
    hφ_bd' y hy t₁ ⟨ht₁, le_max_right 1 t₁⟩
  let w₁ : ℝ → ℝ → ℝ := fun x τ ↦ robinHeatSolution k j u₀ u_b ε x (t₁ + τ)
  have hw₁_cont : ContinuousOn (Function.uncurry w₁) (Ici 0 ×ˢ Icc 0 Δt) :=
    (continuousOn_robinHeatSolution (k := k) (j := j) hu₀ hub hε).comp
      (continuousOn_fst.prodMk (continuousOn_const.add continuousOn_snd))
      fun ⟨x, τ⟩ ⟨hx, hτ⟩ ↦ ⟨hx, add_nonneg ht₁ hτ.1⟩
  have hw₁_pde : ∀ x > 0, ∀ τ ∈ Ioc 0 Δt,
      HasDerivAt (fun s ↦ w₁ x s) (deriv (fun s ↦ w₁ x s) τ) τ ∧
      HasDerivAt (fun z ↦ w₁ z τ) (deriv (fun z ↦ w₁ z τ) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun w ↦ w₁ w τ) z)
        (deriv (fun z ↦ deriv (fun w ↦ w₁ w τ) z) x) x ∧
      deriv (fun s ↦ w₁ x s) τ = ε * deriv (fun z ↦ deriv (fun w ↦ w₁ w τ) z) x := by
    intro x hx τ hτ
    have hpde := (robinHeatSolution_smooth_heat (k := k) (j := j) hu₀ hub hε).2 x hx (t₁ + τ)
      (by linarith [hτ.1])
    have hdt : HasDerivAt (fun s ↦ w₁ x s)
        (deriv (fun s ↦ robinHeatSolution k j u₀ u_b ε x s) (t₁ + τ)) τ := by
      simpa [Function.comp_def, w₁] using hpde.1.comp τ ((hasDerivAt_id' τ).const_add t₁)
    refine ⟨hdt.deriv ▸ hdt, hpde.2.1, hpde.2.2.1, ?_⟩; rw [hdt.deriv]; exact hpde.2.2.2
  obtain ⟨C₁, A₁, hC₁, hA₁, hw₁_bd'⟩ := robinHeatSolution_exp_growth (k := k) (j := j) hu₀ hub hε
    (T := t₁ + Δt) (by linarith)
  have hw₁_bd : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ x ≥ 0, ∀ τ ∈ Icc 0 Δt,
      |w₁ x τ| ≤ C * Real.exp (A * x) :=
    ⟨C₁, A₁, hC₁.le, hA₁.le, fun x hx τ hτ ↦
      hw₁_bd' x hx (t₁ + τ) ⟨add_nonneg ht₁ hτ.1, by linarith [hτ.2]⟩⟩
  have hlo : ∀ x ≥ 0, ∀ τ ∈ Icc 0 Δt, constRobinSol ε βlo φ x τ ≤ w₁ x τ := by
    obtain ⟨C_lo, A_lo, hC_lo, hA_lo, hbd_lo⟩ := constRobinSol_exp_growth (β := βlo) hε hΔt
      hC₀.le hA₀.le hφ_cont hφ_bd
    have hsm := constRobinSol_smooth_heat_robin (β := βlo) hε hC₀.le hA₀.le hφ_cont hφ_bd
    refine robin_comparison_sub hε hΔt hw₁_cont
      ((constRobinSol_continuousOn hε hC₀.le hA₀.le hφ_cont hφ_bd).mono
        (prod_mono_right Icc_subset_Ici_self))
      hw₁_pde (fun x hx τ hτ ↦ hsm.1 x τ hτ.1) hw₁_bd ⟨C_lo, A_lo, hC_lo, hA_lo, hbd_lo⟩
      (fun x _ ↦ by dsimp [w₁, φ]; rw [add_zero, constRobinSol_of_nonpos le_rfl])
      (fun τ hτ ↦ by
        have ht_pos : 0 < t₁ + τ := by linarith [hτ.1]
        refine ⟨_, _, (robinHeatSolution_hasDerivWithinAt_zero hu₀ hub hε (t₁ + τ) ht_pos).1,
          (hsm.2 τ hτ.1).1, ?_⟩
        have hid : 2 * ε * (-(shiftedBurgersVel k j (u_b (t₁ + τ)) / (2 * ε)) * w₁ 0 τ -
              (-(βlo / (2 * ε)) * constRobinSol ε βlo φ 0 τ)) +
            βlo * (w₁ 0 τ - constRobinSol ε βlo φ 0 τ) =
            (βlo - shiftedBurgersVel k j (u_b (t₁ + τ))) * w₁ 0 τ := by
          dsimp [w₁]; field_simp [hε.ne']; ring
        rw [hid]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (hβ (t₁ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1)
          (robinHeatSolution_nonneg_of_comparison hu₀ hub hε le_rfl ht_pos.le))
  have hup : ∀ x ≥ 0, ∀ τ ∈ Icc 0 Δt, w₁ x τ ≤ constRobinSol ε βhi φ x τ := by
    obtain ⟨C_hi, A_hi, hC_hi, hA_hi, hbd_hi⟩ := constRobinSol_exp_growth (β := βhi) hε hΔt
      hC₀.le hA₀.le hφ_cont hφ_bd
    have hsm := constRobinSol_smooth_heat_robin (β := βhi) hε hC₀.le hA₀.le hφ_cont hφ_bd
    refine robin_comparison_sub hε hΔt
      ((constRobinSol_continuousOn hε hC₀.le hA₀.le hφ_cont hφ_bd).mono
        (prod_mono_right Icc_subset_Ici_self))
      hw₁_cont (fun x hx τ hτ ↦ hsm.1 x τ hτ.1) hw₁_pde ⟨C_hi, A_hi, hC_hi, hA_hi, hbd_hi⟩ hw₁_bd
      (fun x _ ↦ by dsimp [w₁, φ]; rw [add_zero, constRobinSol_of_nonpos le_rfl])
      (fun τ hτ ↦ by
        have ht_pos : 0 < t₁ + τ := by linarith [hτ.1]
        refine ⟨_, _, (hsm.2 τ hτ.1).1,
          (robinHeatSolution_hasDerivWithinAt_zero hu₀ hub hε (t₁ + τ) ht_pos).1, ?_⟩
        have hid : 2 * ε * (-(βhi / (2 * ε)) * constRobinSol ε βhi φ 0 τ -
              (-(shiftedBurgersVel k j (u_b (t₁ + τ)) / (2 * ε)) * w₁ 0 τ)) +
            βhi * (constRobinSol ε βhi φ 0 τ - w₁ 0 τ) =
            (shiftedBurgersVel k j (u_b (t₁ + τ)) - βhi) * w₁ 0 τ := by
          dsimp [w₁]; field_simp [hε.ne']; ring
        rw [hid]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (hβ (t₁ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).2)
          (robinHeatSolution_nonneg_of_comparison hu₀ hub hε le_rfl ht_pos.le))
  exact fun x hx τ hτ ↦ ⟨hlo x hx τ hτ, hup x hx τ hτ⟩

end Papers.arxiv_2408_08748

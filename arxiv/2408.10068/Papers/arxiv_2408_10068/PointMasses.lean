module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Li, "Analysis of The Limiting
   Spectral Distribution of Large Random Matrices of The Marčenko-Pastur Type",
   arXiv:2408.10068, https://arxiv.org/abs/2408.10068, DOI:
   https://doi.org/10.1142/S2010326325500078. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10068.Defs
import Papers.arxiv_2408_10068.TechnicalLemmas
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Atomic Point Masses of Deformed Marčenko–Pastur Distributions

Necessary and sufficient condition and exact formula for atomic point masses of the limiting
spectral distribution `limitingMeasure γ A B` (`arXiv:2408.10068`), proved under standard Lean
axioms.

## Main declarations

* `limitingMeasure_real_singleton_eq_of_pos`: whenever `limitingMeasure γ A B` places positive
  mass at `b`, that mass equals `B.real {b} - γ * (1 - A.real {0})`.
* `limitingMeasure_real_singleton_pos_iff`: `0 < (limitingMeasure γ A B).real {b}` if and only if
  `0 < B.real {b} - γ * (1 - A.real {0})`.
* `limitingMeasure_real_singleton_eq_max`: unconditional formula
  `(limitingMeasure γ A B).real {b} = max 0 (B.real {b} - γ * (1 - A.real {0}))`.
* `limitingMeasure_singleton_pos_iff_and_eq`: combined characterization matching Theorem 3.2.

## Source correspondence

* `\label{thm:existence_of_masses}` (`draft.tex:360-363, 493-523, 962-983`):
  `limitingMeasure_real_singleton_eq_of_pos`, `limitingMeasure_real_singleton_pos_iff`,
  `limitingMeasure_real_singleton_eq_max`, `limitingMeasure_singleton_pos_iff_and_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_10068

open Filter MeasureTheory ProbabilityTheory Complex Set
open scoped Topology ComplexConjugate ENNReal

/-! ### Auxiliary integrability helpers -/

private theorem one_add_ofReal_mul_ne_zero {m : ℂ} (hm : m.im ≠ 0) (u : ℝ) :
    1 + (u : ℂ) * m ≠ 0 := by
  rcases eq_or_ne u 0 with rfl | hu; · simp
  · exact fun h0 ↦ mul_ne_zero hu hm (by simpa using congrArg Complex.im h0)

private theorem norm_div_one_add_le {m : ℂ} (hm : m.im ≠ 0) (u : ℝ) :
    ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ≤ |m.im|⁻¹ := by
  have hpos := norm_pos_iff.mpr (one_add_ofReal_mul_ne_zero hm u); have him_pos := abs_pos.mpr hm
  have him_le : |u| * |m.im| ≤ ‖1 + (u : ℂ) * m‖ :=
    (by simp [abs_mul] : |u| * |m.im| = |(1 + (u : ℂ) * m).im|).trans_le
      (Complex.abs_im_le_norm _)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hpos, mul_comm]
  calc |u| = |u| * |m.im| * |m.im|⁻¹ := by rw [mul_inv_cancel_right₀ him_pos.ne']
    _ ≤ ‖1 + (u : ℂ) * m‖ * |m.im|⁻¹ := mul_le_mul_of_nonneg_right him_le (by positivity)

private theorem sq_div_norm_sq_one_add_le {m : ℂ} (hm : m.im ≠ 0) (u : ℝ) :
    u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2 ≤ (|m.im|⁻¹) ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_div_one_add_le hm u) 2
  rwa [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs] at h

private theorem continuous_div_one_add {m : ℂ} (hm : m.im ≠ 0) :
    Continuous (fun u : ℝ ↦ (u : ℂ) / (1 + (u : ℂ) * m)) :=
  Complex.continuous_ofReal.div
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    (one_add_ofReal_mul_ne_zero hm)

private theorem integrable_div_one_add {A : Measure ℝ} [IsFiniteMeasure A] {m : ℂ}
    (hm : m.im ≠ 0) : Integrable (fun u : ℝ ↦ (u : ℂ) / (1 + (u : ℂ) * m)) A :=
  Integrable.of_bound (continuous_div_one_add hm).aestronglyMeasurable |m.im|⁻¹
    (ae_of_all _ (norm_div_one_add_le hm))


private theorem integrable_inv_norm_sub_sq {B : Measure ℝ} [IsFiniteMeasure B] {w : ℂ}
    (hw : w.im ≠ 0) : Integrable (fun τ : ℝ ↦ (‖(τ : ℂ) - w‖ ^ 2)⁻¹) B := by
  have hcont : Continuous (fun τ : ℝ ↦ (‖(τ : ℂ) - w‖ ^ 2)⁻¹) :=
    ((continuous_norm.comp (Complex.continuous_ofReal.sub continuous_const)).pow 2).inv₀
      fun τ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦
        hw (by simpa using (congrArg Complex.im h).symm))
  refine Integrable.of_bound hcont.aestronglyMeasurable ((|w.im|⁻¹) ^ 2) (ae_of_all _ fun τ ↦ ?_)
  have hres := Complex.norm_resolvent_real_le w τ hw
  rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, norm_inv] at hres
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) hres 2


/-! ### Atomic point masses of `limitingMeasure` -/

private theorem measureReal_compl_singleton_zero (A : Measure ℝ) [IsProbabilityMeasure A] :
    A.real ({0}ᶜ) = 1 - A.real {0} := by
  have hu := measureReal_union (μ := A) disjoint_compl_right
    (measurableSet_singleton (0 : ℝ)).compl
  rw [union_compl_self, probReal_univ] at hu; linarith

/-- Whenever `limitingMeasure γ A B` assigns positive mass to `{b}`, that mass equals
`B.real {b} - γ * (1 - A.real {0})`. -/
theorem limitingMeasure_real_singleton_eq_of_pos {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) {b : ℝ}
    (hpos : 0 < (limitingMeasure γ A B).real {b}) :
    (limitingMeasure γ A B).real {b} = B.real {b} - γ * (1 - A.real {0}) := by
  let F := limitingMeasure γ A B
  have : IsProbabilityMeasure F := isProbabilityMeasure_limitingMeasure hγ.le
  let z (y : ℝ) : ℂ := (b : ℂ) + (y : ℂ) * I; let m (y : ℝ) : ℂ := stieltjesM γ A B (z y)
  have hm_lim : Tendsto (fun y : ℝ ↦ I * (y : ℂ) * m y) (𝓝[>] 0)
      (𝓝 (-((F.real {b} : ℝ) : ℂ))) := by
    simpa [m, z, F, stieltjesM_apply] using tendsto_I_mul_stieltjes_neg_singleton_mass (μ := F) b
  have hre_lim : Tendsto (fun y : ℝ ↦ (I * (y : ℂ) * m y).re) (𝓝[>] 0) (𝓝 (-F.real {b})) := by
    simpa only [Function.comp_def, Complex.neg_re, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto (-((F.real {b} : ℝ) : ℂ))).comp hm_lim
  have hev_re : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ∧ (I * (y : ℂ) * m y).re < -(F.real {b} / 2) :=
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((tendsto_order.mp hre_lim).2 (-(F.real {b} / 2)) (by linarith))
  have hy0 : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hIy0 : Tendsto (fun y : ℝ ↦ I * (y : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto 0).comp hy0)
  have hc_lim : Tendsto (fun y : ℝ ↦ (γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * m y) ∂A)
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hy0.const_mul (2 * γ / F.real {b}))
    filter_upwards [hev_re] with y ⟨hy_pos, hy_re⟩
    have hm_im : 0 < (m y).im := im_stieltjesM_pos hγ.le (by dsimp [z]; simp [hy_pos])
    rw [show (I * (y : ℂ) * m y).re = -y * (m y).im by simp [mul_assoc]] at hy_re
    have him_lb : F.real {b} / (2 * y) ≤ (m y).im := by rw [div_le_iff₀ (by positivity)]; linarith
    have hc_le : ‖(γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * m y) ∂A‖ ≤ γ * (m y).im⁻¹ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ, ← abs_of_pos hm_im]
      refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) hγ.le
      simpa using integral_mono (integrable_div_one_add (A := A) hm_im.ne').norm
        (integrable_const (μ := A) |(m y).im|⁻¹) (norm_div_one_add_le hm_im.ne')
    exact (hc_le.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) him_lb)
      hγ.le)).trans_eq (by field_simp [hpos.ne', hy_pos.ne'])
  have hcompl_lim : Tendsto (fun y : ℝ ↦ ∫ τ in ({b}ᶜ : Set ℝ),
      (I * (y : ℂ)) / ((τ : ℂ) - shiftedArg γ A B (z y)) ∂B) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := B.restrict ({b}ᶜ))
      (F := fun (y : ℝ) (τ : ℝ) ↦ (I * (y : ℂ)) / ((τ : ℂ) - shiftedArg γ A B (z y)))
      (fun _ : ℝ ↦ (1 : ℝ))
      (by filter_upwards [eventually_mem_nhdsWithin] with y hy
          have hy' : 0 < y := Set.mem_Ioi.mp hy
          have hw_ne : (shiftedArg γ A B (z y)).im ≠ 0 :=
            (im_shiftedArg_pos hγ.le (by dsimp [z]; simp [hy'] : 0 < (z y).im)).ne'
          exact (continuous_const.div (Complex.continuous_ofReal.sub continuous_const)
            fun τ h ↦ hw_ne (by simpa using (congrArg Complex.im h).symm)).aestronglyMeasurable)
      (by filter_upwards [eventually_mem_nhdsWithin] with y hy; refine ae_of_all _ fun τ ↦ ?_
          have hy' : 0 < y := Set.mem_Ioi.mp hy
          have hge : y ≤ ‖(τ : ℂ) - shiftedArg γ A B (z y)‖ := by
            simpa [z] using norm_sub_shiftedArg_ge_im (A := A) (B := B) hγ.le
              (by dsimp [z]; simp [hy'] : 0 < (z y).im) τ
          rw [norm_div, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hy']
          exact (div_le_one (hy'.trans_le hge)).mpr hge)
      (integrable_const 1)
      (by filter_upwards [ae_restrict_mem (measurableSet_singleton b).compl] with τ hτ
          have hz_t : Tendsto z (𝓝[>] 0) (𝓝 (b : ℂ)) := by
            simpa [z] using tendsto_const_nhds.add
              (((Complex.continuous_ofReal.tendsto 0).comp hy0).mul_const I)
          have hden_t : Tendsto (fun y : ℝ ↦ (τ : ℂ) - shiftedArg γ A B (z y)) (𝓝[>] 0)
              (𝓝 ((τ : ℂ) - (b : ℂ))) := by
            simpa [shiftedArg_apply] using tendsto_const_nhds.sub (hz_t.sub hc_lim)
          simpa only [Pi.div_def, zero_div] using
            hIy0.div hden_t (fun h0 ↦ hτ (Complex.ofReal_injective (sub_eq_zero.mp h0))))
    simpa [integral_zero] using h
  have hJ_lim : Tendsto (fun y : ℝ ↦ ∫ u : ℝ,
      (u : ℂ) / (I * (y : ℂ) + (u : ℂ) * (I * (y : ℂ) * m y)) ∂A) (𝓝[>] 0)
      (𝓝 (((1 - A.real {0} : ℝ) : ℂ) / (-((F.real {b} : ℝ) : ℂ)))) := by
    let g_lim : ℝ → ℂ := ({0}ᶜ : Set ℝ).indicator fun _ ↦ (-((F.real {b} : ℝ) : ℂ))⁻¹
    have hg_int : ∫ u : ℝ, g_lim u ∂A =
        ((1 - A.real {0} : ℝ) : ℂ) / (-((F.real {b} : ℝ) : ℂ)) := by
      dsimp [g_lim]; rw [integral_indicator_const _ (measurableSet_singleton (0 : ℝ)).compl,
        Complex.real_smul, measureReal_compl_singleton_zero, div_eq_mul_inv]
    have hre_den : ∀ y u : ℝ,
        (I * (y : ℂ) + (u : ℂ) * (I * (y : ℂ) * m y)).re = u * (I * (y : ℂ) * m y).re :=
      fun y u ↦ by rw [add_re, Complex.re_ofReal_mul]; simp
    rw [← hg_int]; refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ 2 / F.real {b}) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hev_re] with y ⟨hy_pos, hy_re⟩
      refine (Complex.continuous_ofReal.div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun u h0 ↦ ?_)
        |>.aestronglyMeasurable
      change I * (y : ℂ) + (u : ℂ) * (I * (y : ℂ) * m y) = 0 at h0
      rcases eq_or_ne u 0 with rfl | hu; · simp [hy_pos.ne'] at h0
      · have hre0 := congrArg Complex.re h0; rw [hre_den, zero_re] at hre0
        exact mul_ne_zero hu (by linarith) hre0
    · filter_upwards [hev_re] with y ⟨hy_pos, hy_re⟩; refine ae_of_all _ fun u ↦ ?_
      rcases eq_or_ne u 0 with rfl | hu
      · simp only [ofReal_zero, zero_mul, add_zero, zero_div, norm_zero]; positivity
      · have hden_lb : |u| * (F.real {b} / 2) ≤ ‖I * (y : ℂ) + (u : ℂ) * (I * (y : ℂ) * m y)‖ :=
          (mul_le_mul_of_nonneg_left (by
            have hneg : -(I * (y : ℂ) * m y).re = |(I * (y : ℂ) * m y).re| :=
              (abs_of_neg (by linarith)).symm
            linarith) (abs_nonneg u)).trans ((by rw [hre_den, abs_mul] :
              |u| * |(I * (y : ℂ) * m y).re| =
                |(I * (y : ℂ) + (u : ℂ) * (I * (y : ℂ) * m y)).re|).trans_le
            (Complex.abs_re_le_norm _))
        have hden_pos : 0 < ‖I * (y : ℂ) + (u : ℂ) * (I * (y : ℂ) * m y)‖ :=
          lt_of_lt_of_le (mul_pos (abs_pos.mpr hu) (half_pos hpos)) hden_lb
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hden_pos]
        exact (show |u| = (2 / F.real {b}) * (|u| * (F.real {b} / 2)) by
          have hb : F.real {b} ≠ 0 := hpos.ne'
          field_simp [hb]).trans_le
          (mul_le_mul_of_nonneg_left hden_lb (by positivity))
    · refine ae_of_all _ fun u ↦ ?_; rcases eq_or_ne u 0 with rfl | hu; · simp [g_lim]
      · have hu_c : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
        have hf_c : -((F.real {b} : ℝ) : ℂ) ≠ 0 :=
          neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hpos.ne')
        rw [show g_lim u = (u : ℂ) / (0 + (u : ℂ) * (-((F.real {b} : ℝ) : ℂ))) by
          simp only [g_lim, mem_compl_iff, mem_singleton_iff, hu, not_false_eq_true,
            indicator_of_mem, zero_add]; field_simp [hu_c, hf_c]]
        exact tendsto_const_nhds.div (hIy0.add (tendsto_const_nhds.mul hm_lim))
          (by rw [zero_add]; exact mul_ne_zero hu_c hf_c)
  have hA0_nn : 0 ≤ 1 - A.real {0} := by
    rw [← measureReal_compl_singleton_zero]; exact measureReal_nonneg
  have hden_lim_ne : (-1 : ℂ) + (γ : ℂ) *
      (((1 - A.real {0} : ℝ) : ℂ) / (-((F.real {b} : ℝ) : ℂ))) ≠ 0 := by
    rw [show (-1 : ℂ) + (γ : ℂ) * (((1 - A.real {0} : ℝ) : ℂ) / (-((F.real {b} : ℝ) : ℂ))) =
        (-((1 + γ * (1 - A.real {0}) / F.real {b} : ℝ) : ℂ)) by push_cast; ring,
      neg_ne_zero, Complex.ofReal_ne_zero]; positivity
  have hrhs_lim := ((tendsto_const_nhds (x := ((B.real {b} : ℝ) : ℂ))).div
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hJ_lim)) hden_lim_ne).add hcompl_lim
  have hev_decomp : (fun y : ℝ ↦ I * (y : ℂ) * m y) =ᶠ[𝓝[>] 0] fun y : ℝ ↦
      ((B.real {b} : ℝ) : ℂ) /
        (-1 + (γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (I * (y : ℂ) + (u : ℂ) * (I * (y : ℂ) * m y)) ∂A) +
      ∫ τ in ({b}ᶜ : Set ℝ), (I * (y : ℂ)) / ((τ : ℂ) - shiftedArg γ A B (z y)) ∂B := by
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    have hy' : 0 < y := Set.mem_Ioi.mp hy
    have hz_im : 0 < (z y).im := by dsimp [z]; simp [hy']
    have hint_B : Integrable
        (fun τ : ℝ ↦ (I * (y : ℂ)) / ((τ : ℂ) - shiftedArg γ A B (z y))) B := by
      rw [show (fun τ : ℝ ↦ (I * (y : ℂ)) / ((τ : ℂ) - shiftedArg γ A B (z y))) =
          fun τ : ℝ ↦ (I * (y : ℂ)) * resolvent (R := ℝ) (shiftedArg γ A B (z y)) τ from
        funext fun τ ↦ by
          simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, div_eq_mul_inv]]
      exact (MeasureTheory.integrable_resolvent_of_im_ne_zero
        (im_shiftedArg_pos hγ.le hz_im).ne').const_mul _
    have hm_int : I * (y : ℂ) * m y =
        ∫ τ : ℝ, (I * (y : ℂ)) / ((τ : ℂ) - shiftedArg γ A B (z y)) ∂B := by
      dsimp [m]
      rw [stieltjesM_master_eq hγ.le hz_im, resolventTransform_apply, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun τ ↦ by
        simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, div_eq_mul_inv])
    have hIy_ne : I * (y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hy'.ne')
    have hdiv_int : (∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * m y) ∂A) / (I * (y : ℂ)) =
        ∫ u : ℝ, (u : ℂ) / (I * (y : ℂ) + (u : ℂ) * (I * (y : ℂ) * m y)) ∂A := by
      rw [← integral_div]; exact integral_congr_ae (ae_of_all _ fun u ↦ by
        dsimp only; rw [div_div]; congr 1; ring)
    have harg_b : (b : ℂ) - shiftedArg γ A B (z y) = (I * (y : ℂ)) * (-1 + (γ : ℂ) *
        ∫ u : ℝ, (u : ℂ) / (I * (y : ℂ) + (u : ℂ) * (I * (y : ℂ) * m y)) ∂A) := by
      rw [← hdiv_int, shiftedArg_apply]; dsimp [z, m]
      rw [mul_add, mul_neg_one, mul_left_comm (I * (y : ℂ)) (γ : ℂ), mul_div_cancel₀ _ hIy_ne]
      ring
    have hterm_b : (B.real {b} : ℂ) * ((I * (y : ℂ)) / ((b : ℂ) - shiftedArg γ A B (z y))) =
        ((B.real {b} : ℝ) : ℂ) / (-1 + (γ : ℂ) *
          ∫ u : ℝ, (u : ℂ) / (I * (y : ℂ) + (u : ℂ) * (I * (y : ℂ) * m y)) ∂A) := by
      rw [harg_b, ← mul_div_assoc, mul_comm (B.real {b} : ℂ) _, mul_div_mul_left _ _ hIy_ne]
    calc I * (y : ℂ) * m y
        = ∫ τ : ℝ, (I * (y : ℂ)) / ((τ : ℂ) - shiftedArg γ A B (z y)) ∂B := hm_int
      _ = (B.real {b} : ℂ) * ((I * (y : ℂ)) / ((b : ℂ) - shiftedArg γ A B (z y))) +
            ∫ τ in ({b}ᶜ : Set ℝ), (I * (y : ℂ)) / ((τ : ℂ) - shiftedArg γ A B (z y)) ∂B := by
          rw [← integral_add_compl (measurableSet_singleton b) hint_B, integral_singleton,
            Complex.real_smul]
      _ = _ := by rw [hterm_b]
  have heq_lim := tendsto_nhds_unique hm_lim (hrhs_lim.congr' hev_decomp.symm)
  have heq_re : -F.real {b} = B.real {b} / (-1 - γ * (1 - A.real {0}) / F.real {b}) := by
    rw [show ((B.real {b} : ℝ) : ℂ) /
        (-1 + (γ : ℂ) * (((1 - A.real {0} : ℝ) : ℂ) / (-((F.real {b} : ℝ) : ℂ)))) + 0 =
        ((B.real {b} / (-1 - γ * (1 - A.real {0}) / F.real {b}) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_neg] at heq_lim
    exact Complex.ofReal_injective heq_lim
  have hden_ne : -1 - γ * (1 - A.real {0}) / F.real {b} ≠ 0 := by
    have : 0 ≤ γ * (1 - A.real {0}) / F.real {b} := by positivity
    linarith
  rw [eq_div_iff hden_ne] at heq_re
  have hprod : -F.real {b} * (-1 - γ * (1 - A.real {0}) / F.real {b}) =
      F.real {b} + γ * (1 - A.real {0}) :=
    (show -F.real {b} * (-1 - γ * (1 - A.real {0}) / F.real {b}) =
      F.real {b} + F.real {b} * (γ * (1 - A.real {0}) / F.real {b}) by ring).trans
      (by rw [mul_div_cancel₀ _ hpos.ne'])
  linarith

private theorem limitingMeasure_real_singleton_pos_of_sub_pos {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) {b : ℝ}
    (hsub : 0 < B.real {b} - γ * (1 - A.real {0})) :
    0 < (limitingMeasure γ A B).real {b} := by
  let F := limitingMeasure γ A B
  have : IsProbabilityMeasure F := isProbabilityMeasure_limitingMeasure hγ.le
  have hA0_nn : 0 ≤ 1 - A.real {0} := by
    rw [← measureReal_compl_singleton_zero]; exact measureReal_nonneg
  have hBb_pos : 0 < B.real {b} := by nlinarith
  let θ : ℝ := Real.sqrt (γ * (1 - A.real {0}) / B.real {b})
  have hθ_sq : θ ^ 2 = γ * (1 - A.real {0}) / B.real {b} := Real.sq_sqrt (by positivity)
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr (by
    have hθ_nn : 0 ≤ θ := Real.sqrt_nonneg _
    have : θ ^ 2 < 1 := by rw [hθ_sq, div_lt_one hBb_pos]; linarith
    nlinarith)
  have hlb_ev : ∀ᶠ y : ℝ in 𝓝[>] 0,
      B.real {b} * (1 - θ) ^ 2 ≤ y * (resolventTransform F ((b : ℂ) + (y : ℂ) * I)).im := by
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    have hy' : 0 < y := Set.mem_Ioi.mp hy
    let z : ℂ := (b : ℂ) + (y : ℂ) * I
    have hz_im : 0 < z.im := by dsimp [z]; simp [hy']
    let w : ℂ := shiftedArg γ A B z - (b : ℂ)
    have hw_im_pos : 0 < w.im := hy'.trans_le (by
      simpa [w, z] using im_shiftedArg_ge_im (A := A) (B := B) hγ.le hz_im)
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦
      hw_im_pos.ne' (by simpa using congrArg Complex.im h0)
    let m : ℂ := stieltjesM γ A B z
    have hm_ne : m.im ≠ 0 := (im_stieltjesM_pos hγ.le hz_im).ne'
    have hwy_sq : ‖w - (y : ℂ) * I‖ ^ 2 ≤ γ * (1 - A.real {0}) * betaDiag γ A B z := by
      let f₁ : ℝ → ℝ := ({0}ᶜ : Set ℝ).indicator fun _ ↦ (1 : ℝ)
      let f₂ (u : ℝ) : ℝ := ‖(u : ℂ) / (1 + (u : ℂ) * m)‖
      have hm_compl : MeasurableSet ({0}ᶜ : Set ℝ) := (measurableSet_singleton (0 : ℝ)).compl
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (MemLp.of_bound (f := f₁) (measurable_const.indicator hm_compl).aestronglyMeasurable 1
          (ae_of_all _ fun u ↦ by dsimp [f₁]; by_cases hu : u = 0 <;> simp [hu]))
        (MemLp.of_bound (f := f₂)
          (integrable_div_one_add (A := A) hm_ne).norm.aestronglyMeasurable |m.im|⁻¹
          (ae_of_all _ fun u ↦ by simpa [f₂, Real.norm_eq_abs] using norm_div_one_add_le hm_ne u))
      rw [show ∫ u : ℝ, f₁ u ^ 2 ∂A = 1 - A.real {0} by
          rw [show (fun u : ℝ ↦ f₁ u ^ 2) = f₁ from funext fun u ↦ by
              dsimp [f₁]; by_cases hu : u = 0 <;> simp [hu],
            integral_indicator_const (1 : ℝ) hm_compl, smul_eq_mul, mul_one,
            measureReal_compl_singleton_zero],
        show ∫ u : ℝ, f₁ u * f₂ u ∂A = ∫ u : ℝ, f₂ u ∂A from integral_congr_ae
          (ae_of_all _ fun u ↦ by dsimp [f₁, f₂]; by_cases hu : u = 0 <;> simp [hu])] at hcs
      have hf₂_sq : γ * ∫ u : ℝ, f₂ u ^ 2 ∂A = betaDiag γ A B z := by
        rw [betaDiag_apply]; congr 1; exact integral_congr_ae (ae_of_all _ fun u ↦ by
          dsimp [f₂]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs])
      have hn_le : ‖w - (y : ℂ) * I‖ ≤ γ * ∫ u : ℝ, f₂ u ∂A := by
        rw [show w - (y : ℂ) * I = -(γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * m) ∂A by
          dsimp [w, z, m]; rw [shiftedArg_apply]; ring,
          norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hγ.le
      calc ‖w - (y : ℂ) * I‖ ^ 2 ≤ γ ^ 2 * (∫ u : ℝ, f₂ u ∂A) ^ 2 := by
            nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn_le 2]
        _ ≤ γ ^ 2 * ((1 - A.real {0}) * ∫ u : ℝ, f₂ u ^ 2 ∂A) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg γ)
        _ = γ * (1 - A.real {0}) * betaDiag γ A B z := by rw [← hf₂_sq]; ring
    have hα_lb : B.real {b} / ‖w‖ ^ 2 ≤ alphaDiag γ A B z := by
      have hle := setIntegral_le_integral (μ := B) (s := {b})
        (f := fun τ : ℝ ↦ (‖(τ : ℂ) - shiftedArg γ A B z‖ ^ 2)⁻¹)
        (integrable_inv_norm_sub_sq (B := B)
          (im_shiftedArg_pos (A := A) (B := B) hγ.le hz_im).ne')
        (ae_of_all _ fun _ ↦ by positivity)
      rw [integral_singleton, smul_eq_mul, ← alphaDiag_apply] at hle
      rwa [show (b : ℂ) - shiftedArg γ A B z = -w by dsimp [w]; ring, norm_neg,
        ← div_eq_mul_inv] at hle
    have hwy_le : ‖w - (y : ℂ) * I‖ ≤ θ * ‖w‖ := by
      have hprod_le : (B.real {b} / ‖w‖ ^ 2) * ‖w - (y : ℂ) * I‖ ^ 2 ≤ γ * (1 - A.real {0}) :=
        ((mul_le_mul hα_lb hwy_sq (sq_nonneg _) (alphaDiag_pos hγ.le hz_im).le).trans_eq
          (by ring)).trans ((mul_le_mul_of_nonneg_left
            (alphaDiag_mul_betaDiag_lt_one (A := A) (B := B) hγ.le hz_im).le
            (mul_nonneg hγ.le hA0_nn)).trans_eq (mul_one _))
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hw_norm_pos)] at hprod_le
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hθ_sq, div_mul_eq_mul_div, le_div_iff₀' hBb_pos]; exact hprod_le
    have hw_ub : ‖w‖ ≤ y / (1 - θ) := by
      have htri := norm_sub_norm_le w ((y : ℂ) * I)
      rw [norm_mul, Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hy'] at htri
      rw [le_div_iff₀ h1mθ_pos]; nlinarith
    have him_ge : y * alphaDiag γ A B z ≤ (resolventTransform F z).im := by
      rw [← stieltjesM_apply (γ := γ) (A := A) (B := B),
        im_stieltjesM_eq_add_mul_alphaDiag (A := A) (B := B) hγ.le hz_im]
      have hz_y : z.im = y := by dsimp [z]; simp
      nlinarith [alphaDiag_pos (A := A) (B := B) hγ.le hz_im,
        mul_nonneg (betaDiag_nonneg (A := A) (B := B) (z := z) hγ.le)
          (im_stieltjesM_pos (A := A) (B := B) hγ.le hz_im).le]
    have hα_ge_y : B.real {b} * (1 - θ) ^ 2 / y ^ 2 ≤ alphaDiag γ A B z := by
      have hdiv := div_le_div_of_nonneg_left hBb_pos.le (sq_pos_of_pos hw_norm_pos)
        (pow_le_pow_left₀ (norm_nonneg _) hw_ub 2)
      rw [show B.real {b} / (y / (1 - θ)) ^ 2 = B.real {b} * (1 - θ) ^ 2 / y ^ 2 by
        field_simp [hy'.ne', h1mθ_pos.ne']] at hdiv
      exact hdiv.trans hα_lb
    calc B.real {b} * (1 - θ) ^ 2 = y * (y * (B.real {b} * (1 - θ) ^ 2 / y ^ 2)) := by
          field_simp [hy'.ne']
      _ ≤ y * (y * alphaDiag γ A B z) := by gcongr
      _ ≤ y * (resolventTransform F z).im := mul_le_mul_of_nonneg_left him_ge hy'.le
  exact lt_of_lt_of_le (by positivity)
    (ge_of_tendsto (MeasureTheory.tendsto_mul_im_resolventTransform (μ := F) b) hlb_ev)

/-- Necessary and sufficient condition for `limitingMeasure γ A B` to assign positive mass to
`{b}`. -/
theorem limitingMeasure_real_singleton_pos_iff {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) (b : ℝ) :
    0 < (limitingMeasure γ A B).real {b} ↔ 0 < B.real {b} - γ * (1 - A.real {0}) :=
  ⟨fun hpos ↦ (limitingMeasure_real_singleton_eq_of_pos hγ hpos) ▸ hpos,
    limitingMeasure_real_singleton_pos_of_sub_pos hγ⟩

/-- Unconditional formula for the point mass of `limitingMeasure γ A B` at any `b : ℝ`. -/
theorem limitingMeasure_real_singleton_eq_max {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) (b : ℝ) :
    (limitingMeasure γ A B).real {b} = max 0 (B.real {b} - γ * (1 - A.real {0})) := by
  by_cases h : 0 < B.real {b} - γ * (1 - A.real {0})
  · rw [max_eq_right h.le]
    exact limitingMeasure_real_singleton_eq_of_pos hγ
      ((limitingMeasure_real_singleton_pos_iff hγ b).mpr h)
  · push Not at h; rw [max_eq_left h]
    have hnot : ¬ 0 < (limitingMeasure γ A B).real {b} :=
      mt (limitingMeasure_real_singleton_pos_iff hγ b).mp (not_lt.mpr h)
    linarith [measureReal_nonneg (μ := limitingMeasure γ A B) (s := {b})]

/-- Complete characterization and exact formula for atomic point masses of `limitingMeasure`. -/
theorem limitingMeasure_singleton_pos_iff_and_eq {γ : ℝ} {A B : Measure ℝ}
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] (hγ : 0 < γ) (b : ℝ) :
    (0 < (limitingMeasure γ A B).real {b} ↔ 0 < B.real {b} - γ * (1 - A.real {0})) ∧
      (0 < B.real {b} - γ * (1 - A.real {0}) →
        (limitingMeasure γ A B).real {b} = B.real {b} - γ * (1 - A.real {0})) ∧
      (limitingMeasure γ A B).real {b} = max 0 (B.real {b} - γ * (1 - A.real {0})) :=
  ⟨limitingMeasure_real_singleton_pos_iff hγ b,
    fun h ↦ limitingMeasure_real_singleton_eq_of_pos hγ
      ((limitingMeasure_real_singleton_pos_iff hγ b).mpr h),
    limitingMeasure_real_singleton_eq_max hγ b⟩

end Papers.arxiv_2408_10068

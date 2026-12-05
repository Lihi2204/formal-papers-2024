module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anis Allagui, Ahmed Elwakil, "Generalized
   Distribution Function of Relaxation Times with the Davidson-Cole Model as a Kernel",
   arXiv:2401.06490 (v1), https://arxiv.org/abs/2401.06490v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Plancherel
public import PaperLib.Analysis.MellinTransform.Strip
public import Papers.arxiv_2401_06490.FoxH

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Probability.Distributions.Beta
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Fox $H$-Function Mellin Inversion, $L^2$ Plancherel Bounds & Symmetries

Formalizes the analytic continuation, Mellin transform, $L^2(\mu_\sigma)$ Plancherel membership,
and Mellin scaling/inversion/shift symmetries for `foxHReal` (`eq:H`, `man-v0.tex:382-394`) of
Allagui and Elwakil (`arXiv:2401.06490v1`), together with the Mellin transform and weighted
$L^2(\mu_\sigma)$ membership of $(1 + a x)^{-p}$.

## Main declarations

- `Papers.arxiv_2401_06490.verticalIntegrable_foxHKernelGeneral`, `foxHReal_abscissa_eq`,
  `continuousOn_foxHReal`, `analyticOnNhd_foxHComplex`, `analyticOnNhd_foxHReal`,
  `hasMellin_foxHReal`, `memLp_two_mellinMeasure_foxHReal`
- `Papers.arxiv_2401_06490.hasMellin_comp_mul_rpow`, `memLp_two_mellinMeasure_comp_mul_rpow`
- `Papers.arxiv_2401_06490.foxHReal_congr_kernel`, `foxHKernelGeneral_inv_swap`,
  `foxHReal_inv`, `foxHReal_rpow_mul`
- `Papers.arxiv_2401_06490.hasMellin_one_add_rpow_neg`,
  `hasMellin_one_add_mul_rpow_neg`, `memLp_two_mellinMeasure_one_add_mul_rpow_neg`

## Source correspondence

- `man-v0.tex`: Section 3.3, `eq:H` (`man-v0.tex:382-394`).

## Formalization Notes

None for the Mellin inversion, $L^2$ Plancherel, and Fox $H$ symmetry results.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2401_06490

/-! ### 1. Vertical Integrability, Contour Shifting, Analyticity, Mellin & $L^2$ -/

private lemma integrable_exp_neg_abs_mul {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma exists_foxHKernelGeneral_vertical_exp_bound
    {m n : ℕ} {aParams bParams : List (ℂ × ℝ)} {a b c θ₀ : ℝ}
    (hv : FoxHStripValid m n aParams bParams a b) (hc : c ∈ Ioo a b)
    (hθ : θ₀ < Real.pi * foxHDeltaStar m n aParams bParams / 2) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ foxHKernelGeneral m n aParams bParams ((c : ℂ) + (t : ℂ) * I)) volume ∧
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ,
      ‖foxHKernelGeneral m n aParams bParams ((c : ℂ) + (t : ℂ) * I)‖ ≤
        M * Real.exp (-θ₀ * |t|) := by
  refine ⟨((differentiableOn_foxHKernelGeneral hv).continuousOn.comp_continuous (by fun_prop)
    fun _ ↦ by simpa using hc).aestronglyMeasurable, ?_⟩
  obtain ⟨M, hM, hbd⟩ := exists_norm_foxHKernelGeneral_le_exp hv hc.1 le_rfl hc.2 hθ
  exact ⟨M, hM, fun t ↦ hbd c ⟨le_rfl, le_rfl⟩ t⟩

/-- Vertical integrability of `foxHKernelGeneral` along any line $c \in (a, b)$ when
`FoxHStripValid` and `0 < foxHDeltaStar` hold. -/
theorem verticalIntegrable_foxHKernelGeneral {m n : ℕ} {aParams bParams : List (ℂ × ℝ)}
    {a b c : ℝ} (hv : FoxHStripValid m n aParams bParams a b)
    (hΔ : 0 < foxHDeltaStar m n aParams bParams) (hc : c ∈ Ioo a b) :
    Complex.VerticalIntegrable (foxHKernelGeneral m n aParams bParams) c := by
  let θ₀ : ℝ := Real.pi * foxHDeltaStar m n aParams bParams / 4
  have hθ₀ : 0 < θ₀ := by dsimp [θ₀]; positivity [Real.pi_pos]
  have hθ : θ₀ < Real.pi * foxHDeltaStar m n aParams bParams / 2 := by
    dsimp [θ₀]; linarith [mul_pos Real.pi_pos hΔ]
  obtain ⟨hmeas, M, _, hbd⟩ := exists_foxHKernelGeneral_vertical_exp_bound hv hc hθ
  exact ((integrable_exp_neg_abs_mul hθ₀).const_mul M).mono' hmeas (.of_forall hbd)

/-- Continuity of `foxHReal m n c aParams bParams` on $(0, \infty)$ under vertical integrability
along $\mathrm{Re}(s) = c$. -/
theorem continuousOn_foxHReal {m n : ℕ} {aParams bParams : List (ℂ × ℝ)} {c : ℝ}
    (hvert : Complex.VerticalIntegrable (foxHKernelGeneral m n aParams bParams) c) :
    ContinuousOn (foxHReal m n c aParams bParams) (Ioi 0) := by
  have hc := Complex.continuous_re.comp_continuousOn (MeasureTheory.continuousOn_mellinInv hvert)
  exact hc.congr fun x hx ↦ foxHReal_of_pos (mem_Ioi.mp hx)

/-- Contour invariance of `foxHReal`: shifting $c_1 \to c_2$ within $(a, b)$ leaves
`foxHReal m n c aParams bParams x` invariant for all $x > 0$. -/
theorem foxHReal_abscissa_eq {m n : ℕ} {aParams bParams : List (ℂ × ℝ)} {a b c₁ c₂ x : ℝ}
    (hv : FoxHStripValid m n aParams bParams a b) (hΔ : 0 < foxHDeltaStar m n aParams bParams)
    (hc₁ : c₁ ∈ Ioo a b) (hc₂ : c₂ ∈ Ioo a b) (hx : 0 < x) :
    foxHReal m n c₁ aParams bParams x = foxHReal m n c₂ aParams bParams x := by
  rw [foxHReal_of_pos hx, foxHReal_of_pos hx]
  congr 1
  refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip hc₁ hc₂ hx
    (differentiableOn_foxHKernelGeneral hv)
    (verticalIntegrable_foxHKernelGeneral hv hΔ hc₁)
    (verticalIntegrable_foxHKernelGeneral hv hΔ hc₂) fun ε hε ↦ ?_
  let θ₀ : ℝ := Real.pi * foxHDeltaStar m n aParams bParams / 4
  have hθ₀ : 0 < θ₀ := by dsimp [θ₀]; positivity [Real.pi_pos]
  have hθ : θ₀ < Real.pi * foxHDeltaStar m n aParams bParams / 2 := by
    dsimp [θ₀]; linarith [mul_pos Real.pi_pos hΔ]
  obtain ⟨M, _, hbd⟩ := exists_norm_foxHKernelGeneral_le_exp hv (lt_min hc₁.1 hc₂.1)
    (min_le_max : min c₁ c₂ ≤ max c₁ c₂) (max_lt hc₁.2 hc₂.2) hθ
  have hlim : Tendsto (fun t : ℝ ↦ M * Real.exp (-θ₀ * t)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hθ₀))).const_mul M
    simpa using h
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max T₀ 0, fun t ht σ hσ ↦ ?_⟩
  have hdist := hT₀ |t| ((le_max_left T₀ 0).trans ht)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
  exact (hbd σ hσ t).trans hdist.le

/-- Sectorial complex analyticity of `foxHComplex m n c aParams bParams` on
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀}` when `θ₀ < π * foxHDeltaStar / 2`. -/
theorem analyticOnNhd_foxHComplex {m n : ℕ} {aParams bParams : List (ℂ × ℝ)}
    {a b c θ₀ : ℝ} (hv : FoxHStripValid m n aParams bParams a b) (hc : c ∈ Ioo a b)
    (hθ : θ₀ < Real.pi * foxHDeltaStar m n aParams bParams / 2) :
    AnalyticOnNhd ℂ (foxHComplex m n c aParams bParams)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < θ₀} := by
  obtain ⟨hmeas, M, _, hbd⟩ := exists_foxHKernelGeneral_vertical_exp_bound hv hc hθ
  rw [foxHComplex_def]
  exact MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay hmeas hbd

/-- Real analyticity of `foxHReal m n c aParams bParams` on $(0, \infty)$. -/
theorem analyticOnNhd_foxHReal {m n : ℕ} {aParams bParams : List (ℂ × ℝ)} {a b c : ℝ}
    (hv : FoxHStripValid m n aParams bParams a b) (hΔ : 0 < foxHDeltaStar m n aParams bParams)
    (hc : c ∈ Ioo a b) :
    AnalyticOnNhd ℝ (foxHReal m n c aParams bParams) (Ioi 0) := by
  let θ₀ : ℝ := Real.pi * foxHDeltaStar m n aParams bParams / 4
  have hθ₀ : 0 < θ₀ := by dsimp [θ₀]; positivity [Real.pi_pos]
  have hθ : θ₀ < Real.pi * foxHDeltaStar m n aParams bParams / 2 := by
    dsimp [θ₀]; linarith [mul_pos Real.pi_pos hΔ]
  obtain ⟨hmeas, M, _, hbd⟩ := exists_foxHKernelGeneral_vertical_exp_bound hv hc hθ
  have ha := MeasureTheory.analyticOnNhd_real_mellinInv_of_exp_decay hθ₀ hmeas hbd
  intro x hx
  refine ((Complex.reCLM.analyticAt _).comp (ha x hx)).congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact (foxHReal_of_pos (mem_Ioi.mp hy)).symm

/-- Forward Mellin transform of `foxHReal m n c aParams bParams` on the strip
$a < \mathrm{Re}(s) < b$ when $a_j, b_j \in \mathbb{R}$, `FoxHStripValid`, and `0 < foxHDeltaStar`:
$$\mathcal{M}[x \mapsto H^{m,n}_{p,q}[x]](s) = h(s).$$ -/
theorem hasMellin_foxHReal {m n : ℕ} {aParams bParams : List (ℂ × ℝ)} {a b c : ℝ}
    (hv : FoxHStripValid m n aParams bParams a b) (hΔ : 0 < foxHDeltaStar m n aParams bParams)
    (hc : c ∈ Ioo a b) (ha_re : ∀ p ∈ aParams, p.1.im = 0)
    (hb_re : ∀ p ∈ bParams, p.1.im = 0) {s : ℂ} (hs_lo : a < s.re) (hs_hi : s.re < b) :
    HasMellin (fun x : ℝ ↦ (foxHReal m n c aParams bParams x : ℂ)) s
      (foxHKernelGeneral m n aParams bParams s) := by
  let θ₀ : ℝ := Real.pi * foxHDeltaStar m n aParams bParams / 4
  have hθ₀ : 0 < θ₀ := by dsimp [θ₀]; positivity [Real.pi_pos]
  have hθ : θ₀ < Real.pi * foxHDeltaStar m n aParams bParams / 2 := by
    dsimp [θ₀]; linarith [mul_pos Real.pi_pos hΔ]
  have hm := MeasureTheory.hasMellin_mellinInv_of_strip hc hs_lo hs_hi
    (differentiableOn_foxHKernelGeneral hv)
    (fun σ hσ ↦ verticalIntegrable_foxHKernelGeneral hv hΔ hσ)
    fun σ₁ σ₂ hσ₁ hσ₂ ε hε ↦ by
      rcases le_or_gt σ₁ σ₂ with hle | hlt
      · obtain ⟨M, _, hbd⟩ := exists_norm_foxHKernelGeneral_le_exp hv hσ₁ hle hσ₂ hθ
        have hlim : Tendsto (fun t : ℝ ↦ M * Real.exp (-θ₀ * t)) atTop (𝓝 0) := by
          have h := (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hθ₀))).const_mul M
          simpa using h
        obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
        refine ⟨max T₀ 0, fun t ht σ hσ ↦ ?_⟩
        have hdist := hT₀ |t| ((le_max_left T₀ 0).trans ht)
        rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
        exact (hbd σ hσ t).trans hdist.le
      · exact ⟨0, fun _ _ σ hσ ↦ (hlt.not_ge (hσ.1.trans hσ.2)).elim⟩
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      mellinInv c (foxHKernelGeneral m n aParams bParams) x =
        (foxHReal m n c aParams bParams x : ℂ) := fun _ hx ↦
    (ofReal_foxHReal_eq_mellinInv ha_re hb_re hx).symm
  refine ⟨hm.1.congr_fun (fun x hx ↦ congr_arg _ (hcongr x hx)) measurableSet_Ioi, ?_⟩
  rw [← hm.2, mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ congr_arg _ (hcongr x hx).symm

/-- Weighted $L^2(\mathrm{mellinMeasure}\,\sigma)$ membership for `foxHReal` when
$\sigma \in (a, b)$ with `FoxHStripValid` and `0 < foxHDeltaStar`. -/
theorem memLp_two_mellinMeasure_foxHReal {m n : ℕ} {aParams bParams : List (ℂ × ℝ)}
    {a b c σ : ℝ} (hv : FoxHStripValid m n aParams bParams a b)
    (hΔ : 0 < foxHDeltaStar m n aParams bParams) (hc : c ∈ Ioo a b)
    (ha_re : ∀ p ∈ aParams, p.1.im = 0) (hb_re : ∀ p ∈ bParams, p.1.im = 0)
    (hσ : σ ∈ Ioo a b) :
    MemLp (fun x : ℝ ↦ (foxHReal m n c aParams bParams x : ℂ)) 2
      (MeasureTheory.mellinMeasure σ) := by
  obtain ⟨c₁, hac₁, hc₁σ⟩ := exists_between hσ.1
  obtain ⟨c₂, hσc₂, hc₂b⟩ := exists_between hσ.2
  have hc₁ : c₁ ∈ Ioo a b := ⟨hac₁, hc₁σ.trans hσ.2⟩
  have hc₂ : c₂ ∈ Ioo a b := ⟨hσ.1.trans hσc₂, hc₂b⟩
  let φ := foxHKernelGeneral m n aParams bParams
  let C₁ : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖φ ((c₁ : ℂ) + (t : ℂ) * I)‖
  let C₂ : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖φ ((c₂ : ℂ) + (t : ℂ) * I)‖
  have hint : IntegrableOn
      (fun x : ℝ ↦ x ^ (2 * σ - 1) * ‖(foxHReal m n c aParams bParams x : ℂ)‖ ^ 2) (Ioi 0) := by
    have hcont : ContinuousOn
        (fun x : ℝ ↦ x ^ (2 * σ - 1) * ‖(foxHReal m n c aParams bParams x : ℂ)‖ ^ 2) (Ioi 0) :=
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx)).mul
        (((Complex.continuous_ofReal.comp_continuousOn
          (analyticOnNhd_foxHReal hv hΔ hc).continuousOn).norm).pow 2)
    have hIoc : IntegrableOn
        (fun x : ℝ ↦ x ^ (2 * σ - 1) * ‖(foxHReal m n c aParams bParams x : ℂ)‖ ^ 2)
        (Ioc 0 1) := by
      have hdom : IntegrableOn (fun x : ℝ ↦ C₁ ^ 2 * x ^ (2 * (σ - c₁) - 1)) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow'
          (show (-1 : ℝ) < 2 * (σ - c₁) - 1 by linarith)).1.const_mul (C₁ ^ 2)
      refine hdom.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
      have hx0 : 0 < x := hx.1
      have hbd : ‖(foxHReal m n c aParams bParams x : ℂ)‖ ≤ C₁ * x ^ (-c₁) := by
        rw [foxHReal_abscissa_eq hv hΔ hc hc₁ hx0, ofReal_foxHReal_eq_mellinInv ha_re hb_re hx0]
        simpa [C₁, mul_comm, mul_left_comm, mul_assoc] using
          MeasureTheory.norm_mellinInv_le c₁ φ hx0
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (sq_nonneg _))]
      have hpow : x ^ (2 * σ - 1) * (x ^ (-c₁)) ^ 2 = x ^ (2 * (σ - c₁) - 1) := by
        rw [← Real.rpow_natCast (x ^ (-c₁)) 2, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
        congr 1; ring
      calc x ^ (2 * σ - 1) * ‖(foxHReal m n c aParams bParams x : ℂ)‖ ^ 2
          ≤ x ^ (2 * σ - 1) * (C₁ * x ^ (-c₁)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2)
              (Real.rpow_nonneg hx0.le _)
        _ = C₁ ^ 2 * (x ^ (2 * σ - 1) * (x ^ (-c₁)) ^ 2) := by ring
        _ = C₁ ^ 2 * x ^ (2 * (σ - c₁) - 1) := by rw [hpow]
    have hIoi1 : IntegrableOn
        (fun x : ℝ ↦ x ^ (2 * σ - 1) * ‖(foxHReal m n c aParams bParams x : ℂ)‖ ^ 2) (Ioi 1) := by
      have hdom : IntegrableOn (fun x : ℝ ↦ C₂ ^ 2 * x ^ (2 * (σ - c₂) - 1)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (show 2 * (σ - c₂) - 1 < -1 by linarith)
          zero_lt_one).const_mul (C₂ ^ 2)
      refine hdom.mono'
        ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      have hbd : ‖(foxHReal m n c aParams bParams x : ℂ)‖ ≤ C₂ * x ^ (-c₂) := by
        rw [foxHReal_abscissa_eq hv hΔ hc hc₂ hx0, ofReal_foxHReal_eq_mellinInv ha_re hb_re hx0]
        simpa [C₂, mul_comm, mul_left_comm, mul_assoc] using
          MeasureTheory.norm_mellinInv_le c₂ φ hx0
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (sq_nonneg _))]
      have hpow : x ^ (2 * σ - 1) * (x ^ (-c₂)) ^ 2 = x ^ (2 * (σ - c₂) - 1) := by
        rw [← Real.rpow_natCast (x ^ (-c₂)) 2, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
        congr 1; ring
      calc x ^ (2 * σ - 1) * ‖(foxHReal m n c aParams bParams x : ℂ)‖ ^ 2
          ≤ x ^ (2 * σ - 1) * (C₂ * x ^ (-c₂)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2)
              (Real.rpow_nonneg hx0.le _)
        _ = C₂ ^ 2 * (x ^ (2 * σ - 1) * (x ^ (-c₂)) ^ 2) := by ring
        _ = C₂ ^ 2 * x ^ (2 * (σ - c₂) - 1) := by rw [hpow]
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hIoc.union hIoi1
  rw [MeasureTheory.memLp_two_mellinMeasure_iff_rpow_smul]
  have haes : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (σ - 1 / 2) • (foxHReal m n c aParams bParams t : ℂ))
      (volume.restrict (Ioi 0)) :=
    ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht)).smul
      (Complex.continuous_ofReal.comp_continuousOn
        (analyticOnNhd_foxHReal hv hΔ hc).continuousOn)).aestronglyMeasurable measurableSet_Ioi
  refine (MeasureTheory.memLp_two_iff_integrable_sq_norm haes).mpr ?_
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), mul_pow,
    ← Real.rpow_natCast (t ^ (σ - 1 / 2)) 2, ← Real.rpow_mul ht0.le]
  exact congr_arg (· * _) (congr_arg (t ^ ·) (by ring))

/-! ### 2. Mellin & $L^2(\mu_\sigma)$ Scaling and Symmetries -/

/-- Mellin transform scaling under $x \mapsto a x^\sigma$ ($a > 0, \sigma > 0$):
$\mathcal{M}[x \mapsto f(a x^\sigma)](s) =
\frac{a^{-s / \sigma}}{\sigma} \mathcal{M}[f](s / \sigma)$. -/
theorem hasMellin_comp_mul_rpow {f : ℝ → ℂ} {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    {s : ℂ} {F : ℂ} (hf : HasMellin f (s / (σ : ℂ)) F) :
    HasMellin (fun x : ℝ ↦ f (a * x ^ σ)) s
      ((a : ℂ) ^ (-(s / (σ : ℂ))) / (σ : ℂ) * F) := by
  let L : ℝ := Real.log a
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  let h : ℝ → ℂ := fun t ↦ (t : ℂ) ^ s * f (a * t ^ σ)
  let k : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s / (σ : ℂ)) * f t
  have hrel : ∀ u : ℝ, h (Real.exp (-u)) =
      (a : ℂ) ^ (-(s / (σ : ℂ))) * k (Real.exp (-(σ * u - L))) := by
    intro u
    dsimp only [h, k]
    have harg : a * (Real.exp (-u)) ^ σ = Real.exp (-(σ * u - L)) := by
      rw [← Real.exp_mul, show a = Real.exp L from (Real.exp_log ha).symm, ← Real.exp_add]
      congr 1; ring
    have hpow : ((Real.exp (-u) : ℝ) : ℂ) ^ s =
        (a : ℂ) ^ (-(s / (σ : ℂ))) * ((Real.exp (-(σ * u - L)) : ℝ) : ℂ) ^ (s / (σ : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        Complex.cpow_def_of_ne_zero ha0, ← Complex.ofReal_log (Real.exp_pos _).le,
        ← Complex.ofReal_log (Real.exp_pos _).le, ← Complex.ofReal_log ha.le,
        Real.log_exp, Real.log_exp, ← Complex.exp_add]
      congr 1
      push_cast [L]
      field_simp [hσ0]
      ring
    rw [harg, hpow, mul_assoc]
  have h1 : Integrable (fun u : ℝ ↦ k (Real.exp (-u))) volume := by
    rw [← MeasureTheory.integrableOn_Ioi_inv_smul_iff_integrable_exp_neg]
    refine hf.1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    dsimp only [k]
    rw [Complex.real_smul, Complex.ofReal_inv, smul_eq_mul, ← Complex.cpow_neg_one, ← mul_assoc,
      ← Complex.cpow_add _ _ htc, add_comm, sub_eq_add_neg]
  have h2 : Integrable (fun u : ℝ ↦ (a : ℂ) ^ (-(s / (σ : ℂ))) * k (Real.exp (-(σ * u - L))))
      volume := by
    refine Integrable.const_mul ?_ _
    have hshift : Integrable (fun v : ℝ ↦ k (Real.exp (-(v - L)))) volume :=
      h1.comp_sub_right L
    exact hshift.comp_mul_left' hσ.ne'
  have hconv : MellinConvergent (fun x : ℝ ↦ f (a * x ^ σ)) s := by
    have hint_h : IntegrableOn (fun t : ℝ ↦ t⁻¹ • h t) (Ioi 0) := by
      rw [MeasureTheory.integrableOn_Ioi_inv_smul_iff_integrable_exp_neg]
      exact h2.congr (.of_forall fun u ↦ (hrel u).symm)
    refine hint_h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    dsimp only [h]
    rw [Complex.real_smul, Complex.ofReal_inv, smul_eq_mul, ← Complex.cpow_neg_one, ← mul_assoc,
      ← Complex.cpow_add _ _ htc, add_comm, sub_eq_add_neg]
  refine ⟨hconv, ?_⟩
  rw [mellin]
  have heq_Ioi : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • f (a * t ^ σ)) =
      ∫ t in Ioi (0 : ℝ), t⁻¹ • h t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    dsimp only [h]
    rw [smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, ← Complex.cpow_neg_one, ← mul_assoc,
      ← Complex.cpow_add _ _ htc, add_comm, sub_eq_add_neg]
  rw [heq_Ioi, MeasureTheory.integral_Ioi_inv_smul_eq_integral_exp_neg,
    integral_congr_ae (.of_forall hrel), integral_const_mul,
    Measure.integral_comp_mul_left (fun v : ℝ ↦ k (Real.exp (-(v - L)))) σ,
    abs_of_pos (inv_pos.mpr hσ), integral_sub_right_eq_self (fun v : ℝ ↦ k (Real.exp (-v))) L,
    ← MeasureTheory.integral_Ioi_inv_smul_eq_integral_exp_neg]
  have hk_eq : (∫ t in Ioi (0 : ℝ), t⁻¹ • k t) = F := by
    rw [← hf.2, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    dsimp only [k]
    rw [smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, ← Complex.cpow_neg_one, ← mul_assoc,
      ← Complex.cpow_add _ _ htc, add_comm, sub_eq_add_neg]
  rw [hk_eq, Complex.real_smul]
  push_cast
  ring

/-- Weighted $L^2(\mathrm{mellinMeasure}\,c)$ inheritance under $x \mapsto a x^\sigma$
($a > 0, \sigma > 0$). -/
theorem memLp_two_mellinMeasure_comp_mul_rpow {f : ℝ → ℂ} {a σ c : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hf : MemLp f 2 (MeasureTheory.mellinMeasure (c / σ))) :
    MemLp (fun x : ℝ ↦ f (a * x ^ σ)) 2 (MeasureTheory.mellinMeasure c) := by
  rw [MeasureTheory.memLp_two_mellinMeasure_iff_mellinLogPullback] at hf ⊢
  let L : ℝ := Real.log a
  let g := MeasureTheory.mellinLogPullback (c / σ) f
  have hrel : ∀ u : ℝ,
      MeasureTheory.mellinLogPullback c (fun x ↦ f (a * x ^ σ)) u =
        a ^ (-c / σ) • g (σ * u - L) := by
    intro u
    have harg : a * (Real.exp (-u)) ^ σ = Real.exp (-(σ * u - L)) := by
      rw [← Real.exp_mul, show a = Real.exp L from (Real.exp_log ha).symm, ← Real.exp_add]
      congr 1; ring
    have hpow : Real.exp (-c * u) = a ^ (-c / σ) * Real.exp (-(c / σ) * (σ * u - L)) := by
      rw [Real.rpow_def_of_pos ha]
      change Real.exp (-c * u) = Real.exp (L * (-c / σ)) * Real.exp (-(c / σ) * (σ * u - L))
      rw [← Real.exp_add]
      congr 1
      field_simp [hσ.ne']
      ring
    simp only [MeasureTheory.mellinLogPullback_apply, g, harg, hpow, Complex.real_smul,
      Complex.ofReal_mul]
    ring
  obtain ⟨g₀, hg₀_strong, hfg₀⟩ := hf.aestronglyMeasurable
  have hg_int : Integrable (fun v : ℝ ↦ ‖g v‖ ^ 2) volume :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hsub_int : Integrable (fun u : ℝ ↦ ‖g (σ * u - L)‖ ^ 2) volume :=
    (hg_int.comp_sub_right L).comp_mul_left' hσ.ne'
  have hcomp_int : Integrable (fun u : ℝ ↦ ‖a ^ (-c / σ) • g (σ * u - L)‖ ^ 2) volume := by
    have hconst : Integrable (fun u : ℝ ↦ (a ^ (-c / σ)) ^ 2 * ‖g (σ * u - L)‖ ^ 2) volume :=
      hsub_int.const_mul _
    refine hconst.congr (.of_forall fun u ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), mul_pow]
  have haes : AEStronglyMeasurable
      (MeasureTheory.mellinLogPullback c (fun x ↦ f (a * x ^ σ))) volume := by
    refine ⟨fun u ↦ a ^ (-c / σ) • g₀ (σ * u - L), ?_, ?_⟩
    · exact ((hg₀_strong.measurable.comp
        ((measurable_const.mul measurable_id).sub measurable_const)).const_smul
        (a ^ (-c / σ))).stronglyMeasurable
    · let N : Set ℝ := {v : ℝ | g v ≠ g₀ v}
      have hN : volume N = 0 := ae_iff.mp hfg₀
      obtain ⟨S, hNS, hS_meas, hS0⟩ := exists_measurable_superset_of_null hN
      let T : Set ℝ := (fun u : ℝ ↦ σ * u - L) ⁻¹' S
      have hintS : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) volume := by
        have hzero : Integrable (fun _ : ℝ ↦ (0 : ℝ)) volume := integrable_zero _ _ _
        have hind : S.indicator (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[volume] 0 :=
          indicator_ae_eq_zero.mpr (measure_mono_null Set.inter_subset_left hS0)
        refine hzero.congr ?_
        filter_upwards [hind] with v hv
        exact hv.symm
      have hintT : Integrable (T.indicator (fun _ ↦ (1 : ℝ))) volume :=
        (hintS.comp_sub_right L).comp_mul_left' hσ.ne'
      have hintT_zero : (∫ u : ℝ, T.indicator (fun _ ↦ (1 : ℝ)) u) = 0 := by
        have heq : (fun u : ℝ ↦ T.indicator (fun _ ↦ (1 : ℝ)) u) =
            fun u ↦ S.indicator (fun _ ↦ (1 : ℝ)) (σ * u - L) := by
          ext u; rfl
        rw [heq, Measure.integral_comp_mul_left (fun v : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (v - L))
          σ, integral_sub_right_eq_self (S.indicator (fun _ ↦ (1 : ℝ))) L]
        have hz : (∫ v : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) v) = 0 :=
          integral_eq_zero_of_ae
            (indicator_ae_eq_zero.mpr (measure_mono_null Set.inter_subset_left hS0))
        rw [hz, smul_zero]
      have hT_ae : ∀ᵐ u ∂volume, u ∉ T := by
        have hz := (integral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun u ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u) hintT).mp hintT_zero
        filter_upwards [hz] with u hu hmem
        simp [hmem] at hu
      filter_upwards [hT_ae] with u hu
      rw [hrel u]
      have hnotN : σ * u - L ∉ N := fun hmem ↦ hu (hNS hmem)
      have heq_g : g (σ * u - L) = g₀ (σ * u - L) := by_contradiction fun hne ↦ hnotN hne
      rw [heq_g]
  exact (MeasureTheory.memLp_two_iff_integrable_sq_norm haes).mpr
    (hcomp_int.congr (.of_forall fun u ↦ by dsimp only; rw [hrel u]))

/-! ### 3. Kernel Congruence, Inversion & Power-Shift Symmetries -/

/-- If two Fox $H$ kernels agree along the vertical line $\mathrm{Re}(s) = c$, their real Fox $H$
functions coincide identically. -/
theorem foxHReal_congr_kernel {m₁ n₁ m₂ n₂ : ℕ} {c : ℝ}
    {a₁ b₁ a₂ b₂ : List (ℂ × ℝ)}
    (hker : ∀ t : ℝ,
      foxHKernelGeneral m₁ n₁ a₁ b₁ ((c : ℂ) + (t : ℂ) * I) =
        foxHKernelGeneral m₂ n₂ a₂ b₂ ((c : ℂ) + (t : ℂ) * I)) (x : ℝ) :
    foxHReal m₁ n₁ c a₁ b₁ x = foxHReal m₂ n₂ c a₂ b₂ x := by
  by_cases hx : 0 < x
  · rw [foxHReal_of_pos hx, foxHReal_of_pos hx, mellinInv, mellinInv]
    congr 2
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [hker t]
  · have hx' : x ≤ 0 := not_lt.mp hx
    rw [foxHReal_of_nonpos m₁ n₁ c a₁ b₁ hx', foxHReal_of_nonpos m₂ n₂ c a₂ b₂ hx']

/-- Argument inversion identity for the Mellin–Barnes integrand of $H^{m,n}_{p,q}$:
$$h^{m,n}_{p,q}(-s \mid (a_j, A_j); (b_j, B_j)) =
h^{n,m}_{q,p}(s \mid (1 - b_j, B_j); (1 - a_j, A_j)).$$ -/
theorem foxHKernelGeneral_inv_swap (m n : ℕ) (aParams bParams : List (ℂ × ℝ)) (s : ℂ) :
    foxHKernelGeneral m n aParams bParams (-s) =
      foxHKernelGeneral n m (bParams.map fun p ↦ (1 - p.1, p.2))
        (aParams.map fun p ↦ (1 - p.1, p.2)) s := by
  simp only [foxHKernelGeneral_apply, ← List.map_take, ← List.map_drop, List.map_map]
  have hmap1 : ∀ L : List (ℂ × ℝ),
      (L.map fun p ↦ Complex.Gamma (p.1 + (p.2 : ℂ) * (-s))) =
      (L.map fun p ↦ Complex.Gamma (1 - (1 - p.1) - (p.2 : ℂ) * s)) := fun L ↦
    List.map_congr_left fun p _ ↦ congrArg Complex.Gamma (by ring)
  have hmap2 : ∀ L : List (ℂ × ℝ),
      (L.map fun p ↦ Complex.Gamma (1 - p.1 - (p.2 : ℂ) * (-s))) =
      (L.map fun p ↦ Complex.Gamma ((1 - p.1) + (p.2 : ℂ) * s)) := fun L ↦
    List.map_congr_left fun p _ ↦ congrArg Complex.Gamma (by ring)
  simp only [Function.comp_def, hmap1, hmap2]
  ring

/-- Argument inversion symmetry of the Fox $H$-function:
$$H^{m,n}_{p,q}[x^{-1} \mid (a_j, A_j); (b_j, B_j)] =
H^{n,m}_{q,p}[x \mid (1 - b_j, B_j); (1 - a_j, A_j)]$$
for $x > 0$ (via $s \mapsto -s$). -/
theorem foxHReal_inv (m n : ℕ) (c : ℝ) (aParams bParams : List (ℂ × ℝ)) {x : ℝ} (hx : 0 < x) :
    foxHReal m n c aParams bParams x⁻¹ =
      foxHReal n m (-c) (bParams.map fun p ↦ (1 - p.1, p.2))
        (aParams.map fun p ↦ (1 - p.1, p.2)) x := by
  rw [foxHReal_of_pos (inv_pos.mpr hx), foxHReal_of_pos hx, mellinInv, mellinInv, one_div]
  have hneg := integral_neg_eq_self (fun t : ℝ ↦
    ((x⁻¹ : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) •
      foxHKernelGeneral m n aParams bParams ((c : ℂ) + (t : ℂ) * I)) volume
  rw [← hneg]
  congr 2
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hpow : ((x⁻¹ : ℝ) : ℂ) ^ (-((c : ℂ) + ((-t : ℝ) : ℂ) * I)) =
      (x : ℂ) ^ (-(((-c : ℝ) : ℂ) + (t : ℂ) * I)) := by
    rw [← Real.rpow_neg_one x, ← Complex.cpow_mul_ofReal_nonneg hx.le]
    congr 1; push_cast; ring
  have hs : (c : ℂ) + ((-t : ℝ) : ℂ) * I = -(((-c : ℝ) : ℂ) + (t : ℂ) * I) := by
    push_cast; ring
  have hker : foxHKernelGeneral m n aParams bParams ((c : ℂ) + ((-t : ℝ) : ℂ) * I) =
      foxHKernelGeneral n m (bParams.map fun p ↦ (1 - p.1, p.2))
        (aParams.map fun p ↦ (1 - p.1, p.2)) (((-c : ℝ) : ℂ) + (t : ℂ) * I) := by
    rw [hs, foxHKernelGeneral_inv_swap]
  simp only [smul_eq_mul, hpow, hker]

/-- Power-factor shift of the Fox $H$-function:
$$x^r H^{m,n}_{p,q}[x \mid (a_j, A_j); (b_j, B_j)] =
H^{m,n}_{p,q}[x \mid (a_j + r A_j, A_j); (b_j + r B_j, B_j)]$$
(along shifted contour $c - r$). -/
theorem foxHReal_rpow_mul (m n : ℕ) (c r : ℝ) (aParams bParams : List (ℂ × ℝ)) {x : ℝ}
    (hx : 0 < x) :
    x ^ r * foxHReal m n c aParams bParams x =
      foxHReal m n (c - r) (aParams.map fun p ↦ (p.1 + (r : ℂ) * p.2, p.2))
        (bParams.map fun p ↦ (p.1 + (r : ℂ) * p.2, p.2)) x := by
  rw [foxHReal_of_pos hx, foxHReal_of_pos hx, mellinInv, mellinInv, one_div,
    ← Complex.re_ofReal_mul]
  congr 1
  rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, mul_comm ((x ^ r : ℝ) : ℂ), mul_assoc,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hpow : (x : ℂ) ^ (r : ℂ) * (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) =
      (x : ℂ) ^ (-(((c - r : ℝ) : ℂ) + (t : ℂ) * I)) := by
    rw [← Complex.cpow_add _ _ hx0]
    congr 1; push_cast; ring
  have hker : foxHKernelGeneral m n aParams bParams ((c : ℂ) + (t : ℂ) * I) =
      foxHKernelGeneral m n (aParams.map fun p ↦ (p.1 + (r : ℂ) * p.2, p.2))
        (bParams.map fun p ↦ (p.1 + (r : ℂ) * p.2, p.2))
        (((c - r : ℝ) : ℂ) + (t : ℂ) * I) := by
    simp only [foxHKernelGeneral_apply, ← List.map_take, ← List.map_drop, List.map_map]
    have hmap1 : ∀ L : List (ℂ × ℝ),
        (L.map fun p ↦ Complex.Gamma (p.1 + (p.2 : ℂ) * ((c : ℂ) + (t : ℂ) * I))) =
        (L.map fun p ↦ Complex.Gamma ((p.1 + (r : ℂ) * p.2) +
          (p.2 : ℂ) * (((c - r : ℝ) : ℂ) + (t : ℂ) * I))) := fun L ↦
      List.map_congr_left fun p _ ↦ congrArg Complex.Gamma (by push_cast; ring)
    have hmap2 : ∀ L : List (ℂ × ℝ),
        (L.map fun p ↦ Complex.Gamma (1 - p.1 - (p.2 : ℂ) * ((c : ℂ) + (t : ℂ) * I))) =
        (L.map fun p ↦ Complex.Gamma (1 - (p.1 + (r : ℂ) * p.2) -
          (p.2 : ℂ) * (((c - r : ℝ) : ℂ) + (t : ℂ) * I))) := fun L ↦
      List.map_congr_left fun p _ ↦ congrArg Complex.Gamma (by push_cast; ring)
    simp only [Function.comp_def, hmap1, hmap2]
  simp only [smul_eq_mul, Complex.ofReal_cpow hx.le, ← mul_assoc, hpow, hker]

/-! ### 4. Mellin Transform & $L^2(\mu_\sigma)$ Membership of $(1 + a x)^{-p}$ -/

/-- Mellin transform of $x \mapsto (1 + x)^{-p}$ on $0 < \mathrm{Re}(s) < p$:
$$\mathcal{M}[x \mapsto (1 + x)^{-p}](s) = \frac{\Gamma(s)\,\Gamma(p - s)}{\Gamma(p)}.$$ -/
theorem hasMellin_one_add_rpow_neg {p : ℝ} (hp : 0 < p) {s : ℂ} (hs0 : 0 < s.re)
    (hsp : s.re < p) :
    HasMellin (fun x : ℝ ↦ (((1 + x) ^ (-p) : ℝ) : ℂ)) s
      (Complex.Gamma s * Complex.Gamma ((p : ℂ) - s) / Complex.Gamma (p : ℂ)) := by
  let f : ℝ → ℂ := fun x ↦ (((1 + x) ^ (-p) : ℝ) : ℂ)
  have hcont_r : ContinuousOn (fun x : ℝ ↦ (1 + x) ^ (-p)) (Ioi 0) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
      Or.inl (by dsimp; linarith [mem_Ioi.mp hx])
  have hfc : LocallyIntegrableOn f (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn hcont_r).locallyIntegrableOn measurableSet_Ioi
  have hf_top : f =O[atTop] (· ^ (-p)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)]
    exact Real.rpow_le_rpow_of_nonpos hx (by linarith) (neg_nonpos.mpr hp.le)
  have hf_bot : f =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      neg_zero, Real.rpow_zero, norm_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr hp.le)
  have hconv : MellinConvergent f s := by
    simpa using MeasureTheory.mellinConvergent_log_pow_smul_of_isBigO_rpow hfc hf_top hf_bot 0
      ⟨hs0, hsp⟩
  refine ⟨hconv, ?_⟩
  let U : Set ℂ := Complex.HadamardThreeLines.verticalStrip 0 p
  let R : ℂ → ℂ := fun z ↦ Complex.Gamma z * Complex.Gamma ((p : ℂ) - z) / Complex.Gamma (p : ℂ)
  have haL : AnalyticOnNhd ℂ (mellin f) U :=
    MeasureTheory.analyticOnNhd_mellin_verticalStrip hfc hf_top hf_bot
  have haR : AnalyticOnNhd ℂ R U := by
    have hdiff : DifferentiableOn ℂ R U := fun z hz ↦ by
      have hz1 : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre
        linarith [hz.1, Nat.cast_nonneg (α := ℝ) m]
      have hz2 : ∀ m : ℕ, (p : ℂ) - z ≠ -(m : ℂ) := fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [hz.2, Nat.cast_nonneg (α := ℝ) m]
      have hg1 : DifferentiableAt ℂ Complex.Gamma z := Complex.differentiableAt_Gamma z hz1
      have hg2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((p : ℂ) - w)) z :=
        (Complex.differentiableAt_Gamma ((p : ℂ) - z) hz2).comp z
          (differentiableAt_const (p : ℂ) |>.sub differentiableAt_id)
      exact ((hg1.mul hg2).div_const _).differentiableWithinAt
    exact hdiff.analyticOnNhd (TauCeti.Complex.HadamardThreeLines.isOpen_verticalStrip 0 p)
  have hU_conn : IsPreconnected U := by
    have hconvU : Convex ℝ U :=
      (convex_Ioo (0 : ℝ) p).linear_preimage Complex.reCLM.toLinearMap
    exact hconvU.isPreconnected
  let z₀ : ℂ := ((p / 2 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ U := ⟨by change 0 < p / 2; positivity, by change p / 2 < p; linarith⟩
  have hreal : ∀ r ∈ Ioo (0 : ℝ) p, mellin f (r : ℂ) = R (r : ℂ) := by
    intro r hr
    rw [mellin]
    have hcongr : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((r : ℂ) - 1) • f t) =
        ∫ t in Ioi (0 : ℝ), ((t ^ (r - 1) * (1 + t) ^ (-p) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      simp only [f, smul_eq_mul, Complex.ofReal_mul]
      rw [show (r : ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow ht0.le]
    have hofReal : ((∫ t in Ioi (0 : ℝ), t ^ (r - 1) * (1 + t) ^ (-p) : ℝ) : ℂ) =
        ∫ t in Ioi (0 : ℝ), ((t ^ (r - 1) * (1 + t) ^ (-p) : ℝ) : ℂ) :=
      integral_ofReal.symm
    have hint : ∫ t in Ioi (0 : ℝ), t ^ (r - 1) * (1 + t) ^ (-p) =
        ProbabilityTheory.beta r (p - r) := by
      simpa [add_sub_cancel] using
        TauCeti.integral_rpow_mul_one_add_rpow hr.1 (sub_pos.mpr hr.2)
    have hbeta : ((ProbabilityTheory.beta r (p - r) : ℝ) : ℂ) = R (r : ℂ) := by
      rw [ProbabilityTheory.beta_eq_betaIntegralReal r (p - r) hr.1 (sub_pos.mpr hr.2),
        Complex.betaIntegral_eq_Gamma_mul_div (r : ℂ) ((p - r : ℝ) : ℂ)
          (by simpa using hr.1) (by simpa using sub_pos.mpr hr.2)]
      have hrealC : Complex.Gamma (r : ℂ) * Complex.Gamma ((p - r : ℝ) : ℂ) /
          Complex.Gamma ((r : ℂ) + ((p - r : ℝ) : ℂ)) =
          ((Real.Gamma r * Real.Gamma (p - r) / Real.Gamma p : ℝ) : ℂ) := by
        simp only [← Complex.Gamma_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_sub]
        congr 2; ring
      rw [hrealC, Complex.ofReal_re]
      simp only [R, ← Complex.Gamma_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_sub]
    rw [hcongr, ← hofReal, hint, hbeta]
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, mellin f z = R z := by
    let seq : ℕ → ℂ := fun n ↦ ((p / 2 + p / (2 * ((n : ℝ) + 2)) : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] z₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, .of_forall fun n ↦ ?_⟩
      · have hre : Tendsto (fun n : ℕ ↦ p / 2 + p / (2 * ((n : ℝ) + 2))) atTop (𝓝 (p / 2)) := by
          have h0 : Tendsto (fun n : ℕ ↦ p / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
            have hinv : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 2)) atTop atTop :=
              tendsto_const_nhds.pos_mul_atTop two_pos
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
              tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hinv)
          simpa using tendsto_const_nhds.add h0
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hre
      · simp only [seq, z₀, mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
        have hpos : 0 < p / (2 * ((n : ℝ) + 2)) := by positivity
        linarith
    refine htend.frequently (.of_forall fun n ↦ ?_)
    have hn_mem : p / 2 + p / (2 * ((n : ℝ) + 2)) ∈ Ioo (0 : ℝ) p := by
      have h1 : 0 < p / (2 * ((n : ℝ) + 2)) := by positivity
      have h2 : p / (2 * ((n : ℝ) + 2)) ≤ p / 4 := by
        gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨by linarith, by linarith⟩
    exact hreal _ hn_mem
  exact haL.eqOn_of_preconnected_of_frequently_eq haR hU_conn hz₀ hfreq ⟨hs0, hsp⟩

/-- Mellin transform of $x \mapsto (1 + a x)^{-p}$ for $a > 0$, $p > 0$, and
$0 < \mathrm{Re}(s) < p$:
$$\mathcal{M}[x \mapsto (1 + a x)^{-p}](s) =
a^{-s} \frac{\Gamma(s)\,\Gamma(p - s)}{\Gamma(p)}.$$ -/
theorem hasMellin_one_add_mul_rpow_neg {p a : ℝ} (hp : 0 < p) (ha : 0 < a) {s : ℂ}
    (hs0 : 0 < s.re) (hsp : s.re < p) :
    HasMellin (fun x : ℝ ↦ (((1 + a * x) ^ (-p) : ℝ) : ℂ)) s
      ((a : ℂ) ^ (-s) *
        (Complex.Gamma s * Complex.Gamma ((p : ℂ) - s) / Complex.Gamma (p : ℂ))) := by
  have h := hasMellin_comp_mul_rpow ha one_pos
    (by simpa using hasMellin_one_add_rpow_neg hp hs0 hsp)
  simpa only [Real.rpow_one, Complex.ofReal_one, div_one] using h

/-- Weighted $L^2(\mathrm{mellinMeasure}\,\sigma)$ membership of $x \mapsto (1 + a x)^{-p}$
for $a > 0$, $p > 0$, and $\sigma \in (0, p)$. -/
theorem memLp_two_mellinMeasure_one_add_mul_rpow_neg {p a σ : ℝ} (hp : 0 < p) (ha : 0 < a)
    (hσ0 : 0 < σ) (hσp : σ < p) :
    MemLp (fun x : ℝ ↦ (((1 + a * x) ^ (-p) : ℝ) : ℂ)) 2 (MeasureTheory.mellinMeasure σ) := by
  have hcont_r : ContinuousOn (fun x : ℝ ↦ (1 + a * x) ^ (-p)) (Ioi 0) :=
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).rpow_const fun x hx ↦
      Or.inl (by dsimp; linarith [mul_pos ha (mem_Ioi.mp hx)])
  have hcont_c : ContinuousOn (fun x : ℝ ↦ (((1 + a * x) ^ (-p) : ℝ) : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn hcont_r
  have hcont : ContinuousOn
      (fun x : ℝ ↦ x ^ (2 * σ - 1) * ‖(((1 + a * x) ^ (-p) : ℝ) : ℂ)‖ ^ 2) (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ne_of_gt hx)).mul
      (hcont_c.norm.pow 2)
  have hIoc : IntegrableOn
      (fun x : ℝ ↦ x ^ (2 * σ - 1) * ‖(((1 + a * x) ^ (-p) : ℝ) : ℂ)‖ ^ 2) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (2 * σ - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (show (-1 : ℝ) < 2 * σ - 1 by linarith)).1
    refine hdom.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    have hx0 : 0 < x := hx.1
    have h1 : 1 ≤ 1 + a * x := by linarith [mul_pos ha hx0]
    have hle : (1 + a * x) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hp.le)
    have hnn : 0 ≤ (1 + a * x) ^ (-p) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (sq_nonneg _)),
      Complex.norm_real, Real.norm_of_nonneg hnn]
    calc x ^ (2 * σ - 1) * ((1 + a * x) ^ (-p)) ^ 2
        ≤ x ^ (2 * σ - 1) * 1 ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle 2) (Real.rpow_nonneg hx0.le _)
      _ = x ^ (2 * σ - 1) := by ring
  have hIoi1 : IntegrableOn
      (fun x : ℝ ↦ x ^ (2 * σ - 1) * ‖(((1 + a * x) ^ (-p) : ℝ) : ℂ)‖ ^ 2) (Ioi 1) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ a ^ (-2 * p) * x ^ (2 * (σ - p) - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (show 2 * (σ - p) - 1 < -1 by linarith)
        zero_lt_one).const_mul (a ^ (-2 * p))
    refine hdom.mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hle : (1 + a * x) ^ (-p) ≤ a ^ (-p) * x ^ (-p) := by
      rw [← Real.mul_rpow ha.le hx0.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos ha hx0) (by linarith) (neg_nonpos.mpr hp.le)
    have hnn : 0 ≤ (1 + a * x) ^ (-p) := Real.rpow_nonneg (by linarith [mul_pos ha hx0]) _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (sq_nonneg _)),
      Complex.norm_real, Real.norm_of_nonneg hnn]
    have ha_sq : (a ^ (-p)) ^ 2 = a ^ (-2 * p) := by
      rw [← Real.rpow_natCast (a ^ (-p)) 2, ← Real.rpow_mul ha.le]; congr 1; ring
    have hx_pow : x ^ (2 * σ - 1) * (x ^ (-p)) ^ 2 = x ^ (2 * (σ - p) - 1) := by
      rw [← Real.rpow_natCast (x ^ (-p)) 2, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 1; ring
    calc x ^ (2 * σ - 1) * ((1 + a * x) ^ (-p)) ^ 2
        ≤ x ^ (2 * σ - 1) * (a ^ (-p) * x ^ (-p)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle 2) (Real.rpow_nonneg hx0.le _)
      _ = (a ^ (-p)) ^ 2 * (x ^ (2 * σ - 1) * (x ^ (-p)) ^ 2) := by ring
      _ = a ^ (-2 * p) * x ^ (2 * (σ - p) - 1) := by rw [ha_sq, hx_pow]
  have hint : IntegrableOn
      (fun x : ℝ ↦ x ^ (2 * σ - 1) * ‖(((1 + a * x) ^ (-p) : ℝ) : ℂ)‖ ^ 2) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hIoc.union hIoi1
  rw [MeasureTheory.memLp_two_mellinMeasure_iff_rpow_smul]
  have haes : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (σ - 1 / 2) • (((1 + a * t) ^ (-p) : ℝ) : ℂ))
      (volume.restrict (Ioi 0)) :=
    ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht)).smul
      hcont_c).aestronglyMeasurable measurableSet_Ioi
  refine (MeasureTheory.memLp_two_iff_integrable_sq_norm haes).mpr ?_
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), mul_pow,
    ← Real.rpow_natCast (t ^ (σ - 1 / 2)) 2, ← Real.rpow_mul ht0.le]
  exact congr_arg (· * _) (congr_arg (t ^ ·) (by ring))

end Papers.arxiv_2401_06490

end

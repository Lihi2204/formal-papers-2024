module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_09584.Defs
public import Papers.arxiv_2403_09584.OscillatoryIntegrals
public import Papers.arxiv_2403_09584.PotentialCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2403_09584.Fourier2D
import Papers.arxiv_2403_09584.FourierSlices3D

/-!
# Three-Dimensional Fubini, Tail, and Boundary Oscillatory Bounds

Analytic helper estimates for Lemmas `normal5` (`\label{normal5}`) and `normal5quasi`
(`\label{normal5quasi}`) of Tristram de Piro, *Functions Analytic at Infinity and Normality*
(`arXiv:2403.09584v1`), proved under standard Lean axioms:

* Two-dimensional Bochner integrability and Fubini identities for continuous functions of moderate
  decrease `3` (`integrable_and_fubini_of_md3`),
* Improper tail bounds for cubic-decay 2D integrands (`tail_Ioi_md3_le`) and quartic-decay 3D
  integrands (`tail_Ioi_md4_le`),
* Double interval-integral bounds for $(t^2 + y^2 + z^2)^{-3/2}$
  (`double_intervalIntegral_inv_rpow32_le`), and
* Uniform $O(1/|x|)$ bounds on 2D $(y, z)$ oscillatory boundary integrals
  (`norm_double_yz_boundary_x_le`).
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

public section

namespace Papers.arxiv_2403_09584

/-! ### 1. 2D Fubini for Cubic-Decay Functions and Tail Decay Integral Bounds -/

private noncomputable def equivProdEuclid2' : ℝ × ℝ ≃ᵐ Euclid2 :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

@[simp]
private lemma equivProdEuclid2'_apply (xy : ℝ × ℝ) :
    equivProdEuclid2' xy = vec2 xy.1 xy.2 := by
  ext i; fin_cases i <;> rfl

private lemma measurePreserving_equivProdEuclid2' :
    MeasurePreserving equivProdEuclid2' volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (volume_preserving_finTwoArrow ℝ).symm

/-- Bochner integrability and Fubini identities on $\mathbb{R}^2$ for a continuous function
$\Phi$ of moderate decrease `3` multiplied by `oscKernel k_a (q 0) * oscKernel k_b (q 1)`. -/
lemma integrable_and_fubini_of_md3 {Φ : Euclid2 → ℂ}
    (hcont : Continuous Φ) (hmd : IsModerateDecreaseN2DC 3 ∅ Φ) (k_a k_b : ℝ) :
    Integrable (fun q : Euclid2 ↦ Φ q * oscKernel k_a (q 0) * oscKernel k_b (q 1)) ∧
    ∫ q : Euclid2, Φ q * oscKernel k_a (q 0) * oscKernel k_b (q 1) =
      ∫ v : ℝ, (∫ u : ℝ, Φ (vec2 u v) * oscKernel k_a u) * oscKernel k_b v ∧
    ∫ q : Euclid2, Φ q * oscKernel k_a (q 0) * oscKernel k_b (q 1) =
      ∫ u : ℝ, (∫ v : ℝ, Φ (vec2 u v) * oscKernel k_b v) * oscKernel k_a u := by
  let Ψ : ℝ × ℝ → ℂ := fun uv ↦ Φ (vec2 uv.1 uv.2) * oscKernel k_a uv.1 * oscKernel k_b uv.2
  have hΨ_cont : Continuous Ψ :=
    ((hcont.comp continuous_vec2_prod).mul ((continuous_oscKernel k_a).comp continuous_fst)).mul
      ((continuous_oscKernel k_b).comp continuous_snd)
  have hΦ_abs_cont : Continuous (fun q : Euclid2 ↦ (‖Φ q‖ : ℂ)) :=
    Complex.continuous_ofReal.comp hcont.norm
  obtain ⟨C, hC, hb⟩ := hmd
  have hΦ_abs_md : IsModerateDecreaseN2DC 3 ∅ (fun q : Euclid2 ↦ (‖Φ q‖ : ℂ)) :=
    ⟨C, hC, fun q _ hq1 ↦ by simpa using hb q (notMem_empty _) hq1⟩
  obtain ⟨_, ⟨hc_x, hmd_x⟩⟩ :=
    continuous_and_isModerateDecrease1DC_of_md3 hΦ_abs_cont hΦ_abs_md 0
  have hΨ_int_prod : Integrable Ψ (volume.prod volume) := by
    rw [integrable_prod_iff hΨ_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun u ↦ ?_, ?_⟩
    · obtain ⟨M₀, hM₀⟩ :=
        (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
          (hcont.comp (contDiff_vec2_right u).continuous).continuousOn
      let M : ℝ := max (2 * max M₀ 0) (2 * C) + 1
      refine (Integrable.const_mul integrable_inv_one_add_sq M).mono'
        (hΨ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp [Ψ]; rw [norm_mul, norm_mul, norm_oscKernel, norm_oscKernel, mul_one, mul_one]
      by_cases hv1 : |v| ≤ 1
      · have h1 : ‖Φ (vec2 u v)‖ ≤ max M₀ 0 := (hM₀ v (abs_le.mp hv1)).trans (le_max_left _ _)
        have hinv : (1 : ℝ) / 2 ≤ (1 + v ^ 2)⁻¹ := by
          rw [one_div]
          exact inv_anti₀ (by positivity) (by nlinarith [(abs_le.mp hv1).1, (abs_le.mp hv1).2])
        calc ‖Φ (vec2 u v)‖ ≤ 2 * max M₀ 0 * (1 / 2) := by linarith
          _ ≤ 2 * max M₀ 0 * (1 + v ^ 2)⁻¹ := by gcongr
          _ ≤ M * (1 + v ^ 2)⁻¹ := by
              gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      · push Not at hv1
        have h1v : 1 + v ^ 2 ≤ 2 * v ^ 2 := by nlinarith [one_lt_pow₀ hv1 two_ne_zero, sq_abs v]
        have hn : 1 < ‖vec2 u v‖ := hv1.trans_le (abs_snd_le_norm_vec2 u v)
        have hpow : v ^ 2 ≤ ‖vec2 u v‖ ^ 3 := by
          calc v ^ 2 ≤ ‖vec2 u v‖ ^ 2 := by rw [norm_vec2_sq]; linarith [sq_nonneg u]
            _ ≤ ‖vec2 u v‖ ^ 3 := by nlinarith
        calc ‖Φ (vec2 u v)‖ ≤ C / ‖vec2 u v‖ ^ 3 := hb _ (notMem_empty _) hn
          _ ≤ C / v ^ 2 := div_le_div_of_nonneg_left hC.le (by nlinarith [sq_abs v]) hpow
          _ = 2 * C * (2 * v ^ 2)⁻¹ := by field_simp
          _ ≤ 2 * C * (1 + v ^ 2)⁻¹ := by gcongr
          _ ≤ M * (1 + v ^ 2)⁻¹ := by
              gcongr; exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    · have hint_c := integrable_of_continuous_isModerateDecrease1DC hc_x hmd_x
      have hΨ_norm_eq : ∀ u v : ℝ, ‖Ψ (u, v)‖ = ‖Φ (vec2 u v)‖ := fun u v ↦ by
        simp [Ψ, norm_oscKernel]
      have heq : ∀ x : ℝ, (∫ y : ℝ, (‖Φ (vec2 x y)‖ : ℂ) * oscKernel 0 y) =
          ↑(∫ y : ℝ, ‖Ψ (x, y)‖) := fun x ↦ by
        simp_rw [oscKernel_zero_left, mul_one, hΨ_norm_eq]
        exact integral_ofReal
      have hint_eq_fn : (fun x : ℝ ↦ ∫ y : ℝ, ‖Ψ (x, y)‖) =
          fun x : ℝ ↦ Complex.re (∫ y : ℝ, (‖Φ (vec2 x y)‖ : ℂ) * oscKernel 0 y) :=
        funext fun x ↦ by rw [heq x, Complex.ofReal_re]
      refine hint_c.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
      · rw [hint_eq_fn]; exact (Complex.continuous_re.comp hc_x).aestronglyMeasurable
      · rw [Real.norm_eq_abs, heq x, Complex.norm_real, Real.norm_eq_abs]
  have hΨ_int_vol : Integrable Ψ := by rwa [Measure.volume_eq_prod]
  let G : Euclid2 → ℂ := fun q ↦ Φ q * oscKernel k_a (q 0) * oscKernel k_b (q 1)
  have hcomp : G ∘ equivProdEuclid2' = Ψ := funext fun uv ↦ by simp [G, Ψ]
  have hG_int : Integrable G := by
    have h := (measurePreserving_equivProdEuclid2'.integrable_comp_emb
      equivProdEuclid2'.measurableEmbedding (g := G)).mp
    exact h (by rwa [hcomp])
  have hint_eq : ∫ q : Euclid2, G q = ∫ uv : ℝ × ℝ, Ψ uv := by
    rw [← measurePreserving_equivProdEuclid2'.integral_comp
      equivProdEuclid2'.measurableEmbedding G]
    exact integral_congr_ae (ae_of_all _ fun uv ↦ by simp [G, Ψ])
  refine ⟨hG_int, ?_, ?_⟩
  · rw [hint_eq, Measure.volume_eq_prod, integral_prod_symm _ hΨ_int_prod]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by
      dsimp [Ψ]; rw [← integral_mul_const])
  · rw [hint_eq, Measure.volume_eq_prod, integral_prod _ hΨ_int_prod]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by dsimp [Ψ]; ring)

/-- Symmetric interval integral of $(z^2 + c^2)^{-1}$ is bounded by $\pi / c$. -/
lemma intervalIntegral_inv_sq_add_sq_le {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    ∫ z in (-r)..r, (z ^ 2 + c ^ 2)⁻¹ ≤ Real.pi / c := by
  calc ∫ z in (-r)..r, (z ^ 2 + c ^ 2)⁻¹
      = ∫ z in Ioc (-r) r, (z ^ 2 + c ^ 2)⁻¹ := intervalIntegral.integral_of_le (by linarith)
    _ ≤ ∫ z : ℝ, (z ^ 2 + c ^ 2)⁻¹ :=
        setIntegral_le_integral (integrable_inv_sq_add_sq hc)
          (Filter.Eventually.of_forall fun _ ↦ by positivity)
    _ ≤ Real.pi / c := integral_inv_sq_add_sq_le hc

private lemma one_le_pi : 1 ≤ Real.pi := by
  have h1 : (1 : ℝ) ≤ ∫ x in (-1 : ℝ)..1, (x ^ 2 + 1 ^ 2)⁻¹ := by
    calc (1 : ℝ) = ∫ _ in (-1 : ℝ)..1, (1 / 2 : ℝ) := by simp; norm_num
      _ ≤ ∫ x in (-1 : ℝ)..1, (x ^ 2 + 1 ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            (integrable_inv_sq_add_sq zero_lt_one).intervalIntegrable fun x hx ↦ by
              rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith [hx.1, hx.2])
  have h2 := intervalIntegral_inv_sq_add_sq_le zero_lt_one (r := 1) zero_le_one
  linarith [div_one Real.pi]

/-- Tail integral bound for a cubic-decay 2D function: both $\int_s^\infty$ and
$\int_{-\infty}^{-s}$ are bounded by $(2 \pi C) (z^2 + s^2)^{-1}$ for $s > 1$. -/
lemma tail_Ioi_md3_le {Φ : Euclid2 → ℂ} {C s z : ℝ}
    (hcont : Continuous Φ) (hC : 0 < C)
    (hb : ∀ q : Euclid2, 1 < ‖q‖ → ‖Φ q‖ ≤ C / ‖q‖ ^ 3) (hs : 1 < s) (k : ℝ) :
    ‖∫ y in Ioi s, Φ (vec2 y z) * oscKernel k y‖ ≤ (2 * Real.pi * C) * (z ^ 2 + s ^ 2)⁻¹ ∧
    ‖∫ y in Iic (-s), Φ (vec2 y z) * oscKernel k y‖ ≤ (2 * Real.pi * C) * (z ^ 2 + s ^ 2)⁻¹ := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hpi_ge1 : 1 ≤ Real.pi := one_le_pi
  have hpt : ∀ y : ℝ, s ≤ |y| → ‖Φ (vec2 y z) * oscKernel k y‖ ≤
      C / (y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := fun y hy ↦ by
    rw [norm_mul, norm_oscKernel, mul_one]
    have hn : 1 < ‖vec2 y z‖ := hs.trans_le (hy.trans (abs_fst_le_norm_vec2 y z))
    have hpow : ‖vec2 y z‖ ^ 3 = (y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
      have h2 : y ^ 2 + z ^ 2 = ‖vec2 y z‖ ^ 2 := (norm_vec2_sq y z).symm
      rw [h2, ← Real.rpow_natCast ‖vec2 y z‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← hpow]; exact hb _ hn
  have hbound_tail : ∀ (T : Set ℝ) (hTm : MeasurableSet T) (hsub : ∀ y ∈ T, s ≤ |y|)
      (hint_inv : IntegrableOn (fun y : ℝ ↦ (y ^ 2)⁻¹) T)
      (hi_le : ∫ y in T, (y ^ 2)⁻¹ ≤ 1 / s),
      ‖∫ y in T, Φ (vec2 y z) * oscKernel k y‖ ≤ (2 * Real.pi * C) * (z ^ 2 + s ^ 2)⁻¹ := by
    intro T hTm hsub hint_inv hi_le
    by_cases hzs : |z| ≤ s
    · have hdom : ∀ y ∈ T, ‖Φ (vec2 y z) * oscKernel k y‖ ≤ (C / s) * (y ^ 2)⁻¹ := fun y hy ↦ by
        have hsy : s ≤ |y| := hsub y hy
        have hden : s * y ^ 2 ≤ (y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
          have h1 : |y| ^ 3 ≤ (y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
            calc |y| ^ 3 = (y ^ 2) ^ (3 / 2 : ℝ) := by
                  rw [← sq_abs y, ← Real.rpow_natCast |y| 2, ← Real.rpow_mul (abs_nonneg _),
                    show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                    Real.rpow_natCast]
              _ ≤ (y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) :=
                  Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
                    (by norm_num)
          calc s * y ^ 2 = s * |y| ^ 2 := by rw [sq_abs]
            _ ≤ |y| * |y| ^ 2 := mul_le_mul_of_nonneg_right hsy (sq_nonneg _)
            _ = |y| ^ 3 := by ring
            _ ≤ (y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := h1
        have hy_pos : 0 < y ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos (hs0.trans_le hsy)
        exact (hpt y hsy).trans
          ((div_le_div_of_nonneg_left hC.le (mul_pos hs0 hy_pos) hden).trans_eq
            (by rw [div_mul_eq_div_div, div_eq_mul_inv]))
      have hint_f : IntegrableOn (fun y ↦ Φ (vec2 y z) * oscKernel k y) T :=
        (hint_inv.const_mul (C / s)).mono'
          ((hcont.comp (contDiff_vec2_left z).continuous).mul
            (continuous_oscKernel k)).aestronglyMeasurable
          (ae_restrict_mem hTm |>.mono hdom)
      have hz2 : z ^ 2 + s ^ 2 ≤ 2 * s ^ 2 := by
        rw [← sq_abs z]; nlinarith [pow_le_pow_left₀ (abs_nonneg z) hzs 2]
      calc ‖∫ y in T, Φ (vec2 y z) * oscKernel k y‖
          ≤ ∫ y in T, ‖Φ (vec2 y z) * oscKernel k y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in T, (C / s) * (y ^ 2)⁻¹ :=
            setIntegral_mono_on hint_f.norm (hint_inv.const_mul _) hTm hdom
        _ = (C / s) * ∫ y in T, (y ^ 2)⁻¹ := integral_const_mul _ _
        _ ≤ (C / s) * (1 / s) := mul_le_mul_of_nonneg_left hi_le (by positivity)
        _ = 2 * C * (2 * s ^ 2)⁻¹ := by field_simp
        _ ≤ 2 * C * (z ^ 2 + s ^ 2)⁻¹ := by gcongr
        _ ≤ (2 * Real.pi * C) * (z ^ 2 + s ^ 2)⁻¹ := by gcongr; nlinarith
    · push Not at hzs
      have hz_pos : 0 < |z| := hs0.trans hzs
      have hdom : ∀ y ∈ T, ‖Φ (vec2 y z) * oscKernel k y‖ ≤ (C / |z|) * (y ^ 2 + |z| ^ 2)⁻¹ :=
        fun y hy ↦ by
          have hden : |z| * (y ^ 2 + |z| ^ 2) ≤ (y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
            have h1 : |z| ≤ (y ^ 2 + z ^ 2) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (abs_nonneg z), sq_abs]
              exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
            calc |z| * (y ^ 2 + |z| ^ 2) = |z| * (y ^ 2 + z ^ 2) ^ (1 : ℝ) := by
                  rw [sq_abs, Real.rpow_one]
              _ ≤ (y ^ 2 + z ^ 2) ^ (1 / 2 : ℝ) * (y ^ 2 + z ^ 2) ^ (1 : ℝ) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
                  rw [← Real.rpow_add (by nlinarith [sq_abs z])]; norm_num
          exact (hpt y (hsub y hy)).trans
            ((div_le_div_of_nonneg_left hC.le (by positivity) hden).trans_eq
              (by rw [div_mul_eq_div_div, div_eq_mul_inv]))
      have hint_all : Integrable (fun y : ℝ ↦ (C / |z|) * (y ^ 2 + |z| ^ 2)⁻¹) :=
        (integrable_inv_sq_add_sq hz_pos).const_mul (C / |z|)
      have hint_f : IntegrableOn (fun y ↦ Φ (vec2 y z) * oscKernel k y) T :=
        hint_all.integrableOn.mono'
          ((hcont.comp (contDiff_vec2_left z).continuous).mul
            (continuous_oscKernel k)).aestronglyMeasurable
          (ae_restrict_mem hTm |>.mono hdom)
      have hz2 : z ^ 2 + s ^ 2 ≤ 2 * |z| ^ 2 := by
        have hsz2 : s ^ 2 ≤ |z| ^ 2 := pow_le_pow_left₀ hs0.le hzs.le 2
        linarith [sq_abs z]
      calc ‖∫ y in T, Φ (vec2 y z) * oscKernel k y‖
          ≤ ∫ y in T, ‖Φ (vec2 y z) * oscKernel k y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in T, (C / |z|) * (y ^ 2 + |z| ^ 2)⁻¹ :=
            setIntegral_mono_on hint_f.norm hint_all.integrableOn hTm hdom
        _ ≤ ∫ y : ℝ, (C / |z|) * (y ^ 2 + |z| ^ 2)⁻¹ :=
            setIntegral_le_integral hint_all (Filter.Eventually.of_forall fun _ ↦ by positivity)
        _ = (C / |z|) * ∫ y : ℝ, (y ^ 2 + |z| ^ 2)⁻¹ := integral_const_mul _ _
        _ ≤ (C / |z|) * (Real.pi / |z|) :=
            mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_le hz_pos) (by positivity)
        _ = (2 * Real.pi * C) * (2 * |z| ^ 2)⁻¹ := by field_simp
        _ ≤ (2 * Real.pi * C) * (z ^ 2 + s ^ 2)⁻¹ := by gcongr
  exact ⟨hbound_tail (Ioi s) measurableSet_Ioi (fun y hy ↦ hy.le.trans (le_abs_self y))
      (integrableOn_Ioi_inv_sq hs0) (integral_Ioi_inv_sq_le hs0),
    hbound_tail (Iic (-s)) measurableSet_Iic (fun y hy ↦ by linarith [neg_le_abs y, mem_Iic.mp hy])
      (integrableOn_Iic_inv_sq hs0) (integral_Iic_inv_sq_le hs0)⟩

private lemma tail_set_md4_le_of_le {g : ℝ → ℂ} {C t y z c : ℝ} {T : Set ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict T))
    (hC : 0 < C) (ht0 : 0 < t) (hc_nn : 0 ≤ c) (hc_sq : c ^ 2 = y ^ 2 + z ^ 2) (hct : c ≤ t)
    (hTm : MeasurableSet T) (hsub : ∀ x ∈ T, t ≤ |x|)
    (hpt : ∀ x : ℝ, t ≤ |x| → ‖g x‖ ≤ C / (x ^ 2 + (y ^ 2 + z ^ 2)) ^ 2)
    (hint_inv : IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹) T volume)
    (hi_le : ∫ x in T, (x ^ 2)⁻¹ ≤ 1 / t) :
    ‖∫ x in T, g x‖ ≤ (8 * Real.pi * C) / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
  have hpi_ge1 : 1 ≤ Real.pi := one_le_pi
  have hdom : ∀ x ∈ T, ‖g x‖ ≤ (C / t ^ 2) * (x ^ 2)⁻¹ := fun x hx ↦ by
    have htx : t ≤ |x| := hsub x hx
    have hx2 : t ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ ht0.le htx 2
    have hden : t ^ 2 * x ^ 2 ≤ (x ^ 2 + (y ^ 2 + z ^ 2)) ^ 2 := by
      calc t ^ 2 * x ^ 2 ≤ x ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg x)
        _ = (x ^ 2) ^ 2 := (sq _).symm
        _ ≤ (x ^ 2 + (y ^ 2 + z ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg x) (le_add_of_nonneg_right (by positivity)) 2
    have hx_pos : 0 < x ^ 2 := lt_of_lt_of_le (sq_pos_of_pos ht0) hx2
    exact (hpt x htx).trans ((div_le_div_of_nonneg_left hC.le (by positivity) hden).trans_eq
      (by rw [div_mul_eq_div_div, div_eq_mul_inv]))
  have hint_f : IntegrableOn g T volume :=
    (hint_inv.const_mul (C / t ^ 2)).mono' hg_meas (ae_restrict_mem hTm |>.mono hdom)
  have hrpow_le : (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) ≤ 8 * t ^ 3 := by
    have h2t : t ^ 2 + y ^ 2 + z ^ 2 ≤ (2 * t) ^ 2 := by
      have hct2 : c ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hc_nn hct 2
      have h4 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
      linarith [sq_nonneg t]
    calc (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)
        ≤ ((2 * t) ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h2t (by norm_num)
      _ = 8 * t ^ 3 := by
          rw [← Real.rpow_natCast (2 * t) 2, ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
  calc ‖∫ x in T, g x‖
      ≤ ∫ x in T, ‖g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in T, (C / t ^ 2) * (x ^ 2)⁻¹ :=
        setIntegral_mono_on hint_f.norm (hint_inv.const_mul _) hTm hdom
    _ = (C / t ^ 2) * ∫ x in T, (x ^ 2)⁻¹ := integral_const_mul _ _
    _ ≤ (C / t ^ 2) * (1 / t) := mul_le_mul_of_nonneg_left hi_le (by positivity)
    _ = (8 * C) / (8 * t ^ 3) := by field_simp
    _ ≤ (8 * Real.pi * C) / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hC.le)
          (by positivity) hrpow_le

private lemma tail_set_md4_le_of_lt {g : ℝ → ℂ} {C t y z c : ℝ} {T : Set ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict T))
    (hC : 0 < C) (ht0 : 0 < t) (hc_sq : c ^ 2 = y ^ 2 + z ^ 2) (hct : t < c)
    (hTm : MeasurableSet T) (hsub : ∀ x ∈ T, t ≤ |x|)
    (hpt : ∀ x : ℝ, t ≤ |x| → ‖g x‖ ≤ C / (x ^ 2 + (y ^ 2 + z ^ 2)) ^ 2) :
    ‖∫ x in T, g x‖ ≤ (8 * Real.pi * C) / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
  have hc_pos : 0 < c := ht0.trans hct
  have hdom : ∀ x ∈ T, ‖g x‖ ≤ (C / c ^ 2) * (x ^ 2 + c ^ 2)⁻¹ := fun x hx ↦ by
    have htx : t ≤ |x| := hsub x hx
    have hden : c ^ 2 * (x ^ 2 + c ^ 2) ≤ (x ^ 2 + (y ^ 2 + z ^ 2)) ^ 2 := by
      rw [← hc_sq]
      calc c ^ 2 * (x ^ 2 + c ^ 2)
          ≤ (x ^ 2 + c ^ 2) * (x ^ 2 + c ^ 2) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg x)) (by positivity)
        _ = (x ^ 2 + c ^ 2) ^ 2 := (sq _).symm
    exact (hpt x htx).trans ((div_le_div_of_nonneg_left hC.le (by positivity) hden).trans_eq
      (by rw [div_mul_eq_div_div, div_eq_mul_inv]))
  have hint_all : Integrable (fun x : ℝ ↦ (C / c ^ 2) * (x ^ 2 + c ^ 2)⁻¹) volume :=
    (integrable_inv_sq_add_sq hc_pos).const_mul (C / c ^ 2)
  have hint_f : IntegrableOn g T volume :=
    hint_all.integrableOn.mono' hg_meas (ae_restrict_mem hTm |>.mono hdom)
  have hrpow_le : (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) ≤ 8 * c ^ 3 := by
    have h2c : t ^ 2 + y ^ 2 + z ^ 2 ≤ (2 * c) ^ 2 := by
      have htc2 : t ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ ht0.le hct.le 2
      have h4 : (2 * c) ^ 2 = 4 * c ^ 2 := by ring
      linarith [sq_nonneg c]
    calc (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)
        ≤ ((2 * c) ^ 2) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h2c (by norm_num)
      _ = 8 * c ^ 3 := by
          rw [← Real.rpow_natCast (2 * c) 2, ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
  calc ‖∫ x in T, g x‖
      ≤ ∫ x in T, ‖g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in T, (C / c ^ 2) * (x ^ 2 + c ^ 2)⁻¹ :=
        setIntegral_mono_on hint_f.norm hint_all.integrableOn hTm hdom
    _ ≤ ∫ x : ℝ, (C / c ^ 2) * (x ^ 2 + c ^ 2)⁻¹ :=
        setIntegral_le_integral hint_all (Filter.Eventually.of_forall fun _ ↦ by positivity)
    _ = (C / c ^ 2) * ∫ x : ℝ, (x ^ 2 + c ^ 2)⁻¹ := integral_const_mul _ _
    _ ≤ (C / c ^ 2) * (Real.pi / c) :=
        mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_le hc_pos) (by positivity)
    _ = (8 * Real.pi * C) / (8 * c ^ 3) := by field_simp
    _ ≤ (8 * Real.pi * C) / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) :=
        div_le_div₀ (by positivity) le_rfl (by positivity) hrpow_le

/-- Tail integral bound for a quartic-decay 3D function: both $\int_t^\infty$ and
$\int_{-\infty}^{-t}$ are bounded by $(8 \pi C) / (t^2 + y^2 + z^2)^{3/2}$ for $t > 1$. -/
lemma tail_Ioi_md4_le {h : Euclid3 → ℝ} {C t y z : ℝ}
    (hcont : Continuous h) (hC : 0 < C)
    (hb : ∀ p : Euclid3, 1 < ‖p‖ → |h p| ≤ C / ‖p‖ ^ 4) (ht : 1 < t) (k₁ : ℝ) :
    ‖∫ x in Ioi t, (h (vec3 x y z) : ℂ) * oscKernel k₁ x‖ ≤
      (8 * Real.pi * C) / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) ∧
    ‖∫ x in Iic (-t), (h (vec3 x y z) : ℂ) * oscKernel k₁ x‖ ≤
      (8 * Real.pi * C) / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hvec3_cont : Continuous (fun x : ℝ ↦ vec3 x y z) := by
    rw [show (fun x : ℝ ↦ vec3 x y z) = fun x ↦ x • e30 + (y • e31 + z • e32) from
      funext fun x ↦ by ext i; fin_cases i <;> simp [vec3_def, e30_def, e31_def, e32_def]]
    exact (continuous_id.smul continuous_const).add continuous_const
  have hg_cont : Continuous (fun x : ℝ ↦ (h (vec3 x y z) : ℂ) * oscKernel k₁ x) :=
    (Complex.continuous_ofReal.comp (hcont.comp hvec3_cont)).mul (continuous_oscKernel k₁)
  have hpt : ∀ x : ℝ, t ≤ |x| → ‖(h (vec3 x y z) : ℂ) * oscKernel k₁ x‖ ≤
      C / (x ^ 2 + (y ^ 2 + z ^ 2)) ^ 2 := fun x hx ↦ by
    rw [norm_mul, norm_oscKernel, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hn : 1 < ‖vec3 x y z‖ :=
      ht.trans_le (hx.trans (by simpa using abs_coord3_le_norm (vec3 x y z) 0))
    have hpow : ‖vec3 x y z‖ ^ 4 = (x ^ 2 + (y ^ 2 + z ^ 2)) ^ 2 := by
      calc ‖vec3 x y z‖ ^ 4 = (‖vec3 x y z‖ ^ 2) ^ 2 := by ring
        _ = (x ^ 2 + (y ^ 2 + z ^ 2)) ^ 2 := by rw [norm_vec3_sq, add_assoc]
    rw [← hpow]; exact hb _ hn
  obtain ⟨c, hc_nn, hc_sq⟩ : ∃ c ≥ 0, c ^ 2 = y ^ 2 + z ^ 2 :=
    ⟨‖vec2 y z‖, norm_nonneg _, norm_vec2_sq y z⟩
  by_cases hct : c ≤ t
  · exact ⟨tail_set_md4_le_of_le hg_cont.aestronglyMeasurable hC ht0 hc_nn hc_sq hct
        measurableSet_Ioi (fun x hx ↦ hx.le.trans (le_abs_self x)) hpt
        (integrableOn_Ioi_inv_sq ht0) (integral_Ioi_inv_sq_le ht0),
      tail_set_md4_le_of_le hg_cont.aestronglyMeasurable hC ht0 hc_nn hc_sq hct
        measurableSet_Iic (fun x hx ↦ by linarith [neg_le_abs x, mem_Iic.mp hx]) hpt
        (integrableOn_Iic_inv_sq ht0) (integral_Iic_inv_sq_le ht0)⟩
  · push Not at hct
    exact ⟨tail_set_md4_le_of_lt hg_cont.aestronglyMeasurable hC ht0 hc_sq hct
        measurableSet_Ioi (fun x hx ↦ hx.le.trans (le_abs_self x)) hpt,
      tail_set_md4_le_of_lt hg_cont.aestronglyMeasurable hC ht0 hc_sq hct
        measurableSet_Iic (fun x hx ↦ by linarith [neg_le_abs x, mem_Iic.mp hx]) hpt⟩

/-! ### 2. Smooth Coordinate Embedding and Boundary $(y, z)$ Oscillatory Bounds -/

/-- Smoothness of `(x, (y, z)) ↦ vec3 x y z` on `ℝ × ℝ × ℝ`. -/
lemma vec3_smooth_all : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ vec3 p.1 p.2.1 p.2.2) := by
  have h : (fun p : ℝ × ℝ × ℝ ↦ vec3 p.1 p.2.1 p.2.2) =
      fun p ↦ p.1 • e30 + p.2.1 • e31 + p.2.2 • e32 :=
    funext fun p ↦ by ext i; fin_cases i <;> simp [vec3_def, e30_def, e31_def, e32_def]
  rw [h]
  exact ((contDiff_fst.smul contDiff_const).add
    ((contDiff_fst.comp contDiff_snd).smul contDiff_const)).add
    ((contDiff_snd.comp contDiff_snd).smul contDiff_const)

/-- Continuity of a parametric interval integral `z ↦ ∫ y in a..b, (g y z : ℂ) * oscKernel k y`
for jointly continuous `g : ℝ → ℝ → ℝ`. -/
lemma continuous_intervalIntegral_prod {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) (k a b : ℝ) :
    Continuous (fun z : ℝ ↦ ∫ y in a..b, (g y z : ℂ) * oscKernel k y) := by
  have aux : ∀ u v : ℝ, u ≤ v →
      Continuous (fun z : ℝ ↦ ∫ y in u..v, (g y z : ℂ) * oscKernel k y) := by
    intro u v huv; simp_rw [intervalIntegral.integral_of_le huv]
    rw [continuous_iff_continuousAt]; intro z₀
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc u v ×ˢ Icc (z₀ - 1) (z₀ + 1))).exists_bound_of_continuousOn
      ((Complex.continuous_ofReal.comp hg).mul
        ((continuous_oscKernel k).comp continuous_fst)).continuousOn
    exact (continuousOn_of_dominated (bound := fun _ : ℝ ↦ max M 0)
      (fun z _ ↦ (((Complex.continuous_ofReal.comp
        (hg.comp (continuous_id.prodMk continuous_const))).mul
        (continuous_oscKernel k)).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).aestronglyMeasurable)
      (fun z hz ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact (hM (y, z) ⟨Ioc_subset_Icc_self hy, hz⟩).trans (le_max_left M 0))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (Filter.Eventually.of_forall fun y ↦ ((Complex.continuous_ofReal.comp
        (hg.comp (continuous_const.prodMk continuous_id))).mul
        continuous_const).continuousOn)).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  rcases le_total a b with hab | hba
  · exact aux a b hab
  · simp_rw [intervalIntegral.integral_symm b a]; exact (aux b a hba).neg

/-- Continuity of a real-valued parametric interval integral `z ↦ ∫ y in a..b, g y z` for jointly
continuous `g : ℝ → ℝ → ℝ`. -/
lemma continuous_intervalIntegral_real_prod {g : ℝ → ℝ → ℝ}
    (hg : Continuous (Function.uncurry g)) (a b : ℝ) :
    Continuous (fun z : ℝ ↦ ∫ y in a..b, g y z) := by
  have aux : ∀ u v : ℝ, u ≤ v → Continuous (fun z : ℝ ↦ ∫ y in u..v, g y z) := by
    intro u v huv; simp_rw [intervalIntegral.integral_of_le huv]
    rw [continuous_iff_continuousAt]; intro z₀
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc u v ×ˢ Icc (z₀ - 1) (z₀ + 1))).exists_bound_of_continuousOn hg.continuousOn
    exact (continuousOn_of_dominated (bound := fun _ : ℝ ↦ max M 0)
      (fun z _ ↦ ((hg.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_Icc
        |>.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
      (fun z hz ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        exact (hM (y, z) ⟨Ioc_subset_Icc_self hy, hz⟩).trans (le_max_left M 0))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (Filter.Eventually.of_forall fun y ↦
        (hg.comp (continuous_const.prodMk continuous_id)).continuousOn)).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  rcases le_total a b with hab | hba
  · exact aux a b hab
  · simp_rw [intervalIntegral.integral_symm b a]; exact (aux b a hba).neg

/-- Double symmetric interval integral of $K / (t^2 + y^2 + z^2)^{3/2}$ is bounded by
$K \pi^2 / t$. -/
lemma double_intervalIntegral_inv_rpow32_le {K t s r : ℝ}
    (hK : 0 ≤ K) (ht : 0 < t) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    ∫ z in (-r)..r, ∫ y in (-s)..s, K / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) ≤
      K * Real.pi ^ 2 / t := by
  have hinner : ∀ z : ℝ, ∫ y in (-s)..s, K / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) ≤
      (K * Real.pi) * (z ^ 2 + t ^ 2)⁻¹ := fun z ↦ by
    let c : ℝ := Real.sqrt (z ^ 2 + t ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hc_sq : c ^ 2 = z ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
    have hpt : ∀ y : ℝ, K / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) ≤
        (K / c) * (y ^ 2 + c ^ 2)⁻¹ := fun y ↦ by
      have hden : c * (y ^ 2 + c ^ 2) ≤ (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
        have h1 : c ≤ (t ^ 2 + y ^ 2 + z ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
        have h2 : y ^ 2 + c ^ 2 = (t ^ 2 + y ^ 2 + z ^ 2) ^ (1 : ℝ) := by
          rw [hc_sq, Real.rpow_one]; ring
        calc c * (y ^ 2 + c ^ 2) ≤ (t ^ 2 + y ^ 2 + z ^ 2) ^ (1 / 2 : ℝ) *
              (t ^ 2 + y ^ 2 + z ^ 2) ^ (1 : ℝ) := by rw [← h2]; gcongr
          _ = (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add (by positivity)]; norm_num
      exact (div_le_div_of_nonneg_left hK (by positivity) hden).trans_eq
        (by rw [div_mul_eq_div_div, div_eq_mul_inv])
    have hc_f : Continuous (fun y : ℝ ↦ K / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) :=
      continuous_const.div (Continuous.rpow_const (by fun_prop)
        fun _ ↦ Or.inl (by positivity)) fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'
    calc ∫ y in (-s)..s, K / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)
        ≤ ∫ y in (-s)..s, (K / c) * (y ^ 2 + c ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on (by linarith) (hc_f.intervalIntegrable _ _)
            ((integrable_inv_sq_add_sq hc_pos).const_mul _).intervalIntegrable fun y _ ↦ hpt y
      _ = (K / c) * ∫ y in (-s)..s, (y ^ 2 + c ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ (K / c) * (Real.pi / c) :=
          mul_le_mul_of_nonneg_left (intervalIntegral_inv_sq_add_sq_le hc_pos hs) (by positivity)
      _ = (K * Real.pi) * (c ^ 2)⁻¹ := by field_simp
      _ = (K * Real.pi) * (z ^ 2 + t ^ 2)⁻¹ := by rw [hc_sq]
  have hc_outer : Continuous (fun z : ℝ ↦
      ∫ y in (-s)..s, K / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) :=
    continuous_intervalIntegral_real_prod
      (g := fun y z ↦ K / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ))
      (continuous_const.div (Continuous.rpow_const
        ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
        fun yz ↦ Or.inl (by linarith [pow_pos ht 2, sq_nonneg yz.1, sq_nonneg yz.2]))
        fun yz ↦ (Real.rpow_pos_of_pos
          (by linarith [pow_pos ht 2, sq_nonneg yz.1, sq_nonneg yz.2]) _).ne')
      (-s) s
  calc ∫ z in (-r)..r, ∫ y in (-s)..s, K / (t ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)
      ≤ ∫ z in (-r)..r, (K * Real.pi) * (z ^ 2 + t ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on (by linarith) (hc_outer.intervalIntegrable _ _)
          ((integrable_inv_sq_add_sq ht).const_mul _).intervalIntegrable fun z _ ↦ hinner z
    _ = (K * Real.pi) * ∫ z in (-r)..r, (z ^ 2 + t ^ 2)⁻¹ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (K * Real.pi) * (Real.pi / t) :=
        mul_le_mul_of_nonneg_left (intervalIntegral_inv_sq_add_sq_le ht hr) (by positivity)
    _ = K * Real.pi ^ 2 / t := by ring

/-- Uniform $O(1/|x|)$ bound on the 2D $(y, z)$ symmetric rectangle oscillatory integrals of $f$
and $\partial_x f$ for $|x| > 1$ and arbitrary $s, r \ge 0$. -/
lemma norm_double_yz_boundary_x_le {f : Euclid3 → ℝ} {k₂ k₃ : ℝ}
    (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hf_sm : ContDiff ℝ ∞ f)
    (hf_vmd : IsVeryModerateDecrease3D ∅ f)
    (hpderiv : ∀ i j k : ℕ, 1 ≤ i + j + k →
      IsModerateDecreaseN3D (i + j + k + 1) ∅ (partialDeriv3 i j k f)) :
    ∃ B > 0, ∀ (x : ℝ), 1 < |x| → ∀ (s r : ℝ), 0 ≤ s → 0 ≤ r →
      ‖∫ z in (-r)..r, (∫ y in (-s)..s, (f (vec3 x y z) : ℂ) * oscKernel k₂ y) * oscKernel k₃ z‖ ≤
        B / |x| ∧
      ‖∫ z in (-r)..r,
          (∫ y in (-s)..s, (partialDeriv3 1 0 0 f (vec3 x y z) : ℂ) * oscKernel k₂ y) *
          oscKernel k₃ z‖ ≤ B / |x| := by
  obtain ⟨C0, hC0, hb0⟩ := hf_vmd
  obtain ⟨C010, hC010, hb010⟩ := hpderiv 0 1 0 (by omega)
  obtain ⟨C020, hC020, hb020⟩ := hpderiv 0 2 0 (by omega)
  obtain ⟨C001, hC001, hb001⟩ := hpderiv 0 0 1 (by omega)
  obtain ⟨C100, hC100, hb100⟩ := hpderiv 1 0 0 (by omega)
  obtain ⟨C110, hC110, hb110⟩ := hpderiv 1 1 0 (by omega)
  have hsm_pd : ∀ i j k : ℕ, ContDiff ℝ ∞ (partialDeriv3 i j k f) := fun i j k ↦
    contDiffOn_univ.mp (contDiffOn_partialDeriv3 isOpen_univ hf_sm.contDiffOn i j k)
  have hcorner_z : ∀ (x y r : ℝ), 1 < |x| → 0 ≤ r →
      ‖∫ z in (-r)..r, (f (vec3 x y z) : ℂ) * oscKernel k₃ z‖ ≤
        ((2 * C0 + C001 * Real.pi) / |k₃|) / |x| := fun x y r hx1 hr ↦ by
    have hx0 : 0 < |x| := zero_lt_one.trans hx1
    have hd_z : ∀ z : ℝ, HasDerivAt (fun w ↦ f (vec3 x y w))
        (partialDeriv3 0 0 1 f (vec3 x y z)) z := fun z ↦ by
      have hd := (hf_sm.differentiable (by simp) (vec3 x y z)).hasFDerivAt
      have hv : HasDerivAt (fun w : ℝ ↦ vec3 x y w) e32 z := by
        rw [show (fun w : ℝ ↦ vec3 x y w) = fun w ↦ (x • e30 + y • e31) + w • e32 from
          funext fun w ↦ by
            ext i; fin_cases i <;> simp [vec3_def, e30_def, e31_def, e32_def, add_assoc]]
        have hd' := ((hasDerivAt_id z).smul_const e32).const_add (x • e30 + y • e31)
        rwa [one_smul] at hd'
      rw [partialDeriv3_zero_zero_succ_z_eq, partialDeriv3_zero_eq]
      exact hd.comp_hasDerivAt z hv
    have hc_dz : Continuous (fun w : ℝ ↦ partialDeriv3 0 0 1 f (vec3 x y w)) :=
      (hsm_pd 0 0 1).continuous.comp
        (vec3_smooth_all.continuous.comp (continuous_const.prodMk
          (continuous_const.prodMk continuous_id)))
    rw [integral_oscKernel_ibp hk₃ (by linarith : -r ≤ r) (fun z _ ↦ hd_z z) hc_dz.continuousOn]
    have hpt0 : ∀ z : ℝ, |f (vec3 x y z)| ≤ C0 / |x| := fun z ↦ by
      have hge : |x| ≤ ‖vec3 x y z‖ := by simpa using abs_coord3_le_norm (vec3 x y z) 0
      exact (hb0 _ (notMem_empty _) (hx1.trans_le hge)).trans
        (div_le_div_of_nonneg_left hC0.le hx0 hge)
    have hpt1 : ∀ z : ℝ, ‖(partialDeriv3 0 0 1 f (vec3 x y z) : ℂ) * oscKernel k₃ z‖ ≤
        C001 * (z ^ 2 + |x| ^ 2)⁻¹ := fun z ↦ by
      rw [norm_mul, norm_oscKernel, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hge : |x| ≤ ‖vec3 x y z‖ := by simpa using abs_coord3_le_norm (vec3 x y z) 0
      have hsq : z ^ 2 + |x| ^ 2 ≤ ‖vec3 x y z‖ ^ 2 := by
        rw [sq_abs, norm_vec3_sq]; linarith [sq_nonneg y]
      exact (hb001 _ (notMem_empty _) (hx1.trans_le hge)).trans
        ((div_le_div_of_nonneg_left hC001.le (by positivity) hsq).trans_eq (div_eq_mul_inv _ _))
    have hint_z : ‖∫ z in (-r)..r, (partialDeriv3 0 0 1 f (vec3 x y z) : ℂ) * oscKernel k₃ z‖ ≤
        C001 * Real.pi / |x| := calc
      _ ≤ ∫ z in (-r)..r, ‖(partialDeriv3 0 0 1 f (vec3 x y z) : ℂ) * oscKernel k₃ z‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ z in (-r)..r, C001 * (z ^ 2 + |x| ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on (by linarith)
            (((Complex.continuous_ofReal.comp hc_dz).mul
              (continuous_oscKernel k₃)).norm.intervalIntegrable _ _)
            ((integrable_inv_sq_add_sq hx0).const_mul _).intervalIntegrable fun z _ ↦ hpt1 z
      _ = C001 * ∫ z in (-r)..r, (z ^ 2 + |x| ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
      _ ≤ C001 * (Real.pi / |x|) :=
          mul_le_mul_of_nonneg_left (intervalIntegral_inv_sq_add_sq_le hx0 hr) hC001.le
      _ = C001 * Real.pi / |x| := by ring
    have hb_ends : ‖(f (vec3 x y r) : ℂ) * oscKernel k₃ r -
        (f (vec3 x y (-r)) : ℂ) * oscKernel k₃ (-r)‖ ≤ 2 * C0 / |x| :=
      (norm_sub_le _ _).trans (by
        simpa [norm_oscKernel, Real.norm_eq_abs] using
          (add_le_add (hpt0 r) (hpt0 (-r))).trans_eq (by ring))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul_of_nonneg_left hb_ends (by positivity))
      (mul_le_mul_of_nonneg_left hint_z (by positivity))).trans_eq (by ring)
  have hedge_md2 : ∀ (g : Euclid3 → ℝ) (Cg : ℝ), ContDiff ℝ ∞ g → 0 < Cg →
      (∀ p, 1 < ‖p‖ → |g p| ≤ Cg / ‖p‖ ^ 2) → ∀ (x y r : ℝ), 1 < |x| → 0 ≤ r →
      ‖∫ z in (-r)..r, (g (vec3 x y z) : ℂ) * oscKernel k₃ z‖ ≤ (Cg * Real.pi) / |x| :=
    fun g Cg hg hCg hbg x y r hx1 hr ↦ by
      have hx0 : 0 < |x| := zero_lt_one.trans hx1
      have hc_gz : Continuous (fun z : ℝ ↦ (g (vec3 x y z) : ℂ) * oscKernel k₃ z) :=
        (Complex.continuous_ofReal.comp (hg.continuous.comp
          (vec3_smooth_all.continuous.comp (continuous_const.prodMk
            (continuous_const.prodMk continuous_id))))).mul (continuous_oscKernel k₃)
      calc ‖∫ z in (-r)..r, (g (vec3 x y z) : ℂ) * oscKernel k₃ z‖
          ≤ ∫ z in (-r)..r, ‖(g (vec3 x y z) : ℂ) * oscKernel k₃ z‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ z in (-r)..r, Cg * (z ^ 2 + |x| ^ 2)⁻¹ :=
            intervalIntegral.integral_mono_on (by linarith) (hc_gz.norm.intervalIntegrable _ _)
              ((integrable_inv_sq_add_sq hx0).const_mul _).intervalIntegrable fun z _ ↦ by
                rw [norm_mul, norm_oscKernel, mul_one, Complex.norm_real, Real.norm_eq_abs]
                have hge : |x| ≤ ‖vec3 x y z‖ := by simpa using abs_coord3_le_norm (vec3 x y z) 0
                have hsq : z ^ 2 + |x| ^ 2 ≤ ‖vec3 x y z‖ ^ 2 := by
                  rw [sq_abs, norm_vec3_sq]; linarith [sq_nonneg y]
                exact (hbg _ (hx1.trans_le hge)).trans
                  ((div_le_div_of_nonneg_left hCg.le (by positivity) hsq).trans_eq
                    (div_eq_mul_inv _ _))
        _ = Cg * ∫ z in (-r)..r, (z ^ 2 + |x| ^ 2)⁻¹ := intervalIntegral.integral_const_mul _ _
        _ ≤ Cg * (Real.pi / |x|) :=
            mul_le_mul_of_nonneg_left (intervalIntegral_inv_sq_add_sq_le hx0 hr) hCg.le
        _ = (Cg * Real.pi) / |x| := by ring
  have hbulk_md3 : ∀ (g : Euclid3 → ℝ) (Cg : ℝ), ContDiff ℝ ∞ g → 0 < Cg →
      (∀ p, 1 < ‖p‖ → |g p| ≤ Cg / ‖p‖ ^ 3) → ∀ (x s r : ℝ), 1 < |x| → 0 ≤ s → 0 ≤ r →
      ‖∫ z in (-r)..r, (∫ y in (-s)..s, (g (vec3 x y z) : ℂ) * oscKernel k₂ y) * oscKernel k₃ z‖ ≤
        (Cg * Real.pi ^ 2) / |x| :=
    fun g Cg hg hCg hbg x s r hx1 hs hr ↦ by
      have hx0 : 0 < |x| := zero_lt_one.trans hx1
      have hpt_g : ∀ y z : ℝ, ‖(g (vec3 x y z) : ℂ) * oscKernel k₂ y‖ ≤
          Cg / (|x| ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := fun y z ↦ by
        rw [norm_mul, norm_oscKernel, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have hge : |x| ≤ ‖vec3 x y z‖ := by simpa using abs_coord3_le_norm (vec3 x y z) 0
        have hpow : ‖vec3 x y z‖ ^ 3 = (|x| ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) := by
          have h2 : |x| ^ 2 + y ^ 2 + z ^ 2 = ‖vec3 x y z‖ ^ 2 := by rw [sq_abs, norm_vec3_sq]
          rw [h2, ← Real.rpow_natCast ‖vec3 x y z‖ 2, ← Real.rpow_mul (norm_nonneg _),
            show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [← hpow]; exact hbg _ (hx1.trans_le hge)
      have hc_inner : Continuous (fun z : ℝ ↦
          ‖∫ y in (-s)..s, (g (vec3 x y z) : ℂ) * oscKernel k₂ y‖) :=
        (continuous_intervalIntegral_prod (g := fun y z ↦ g (vec3 x y z))
          (hg.continuous.comp (vec3_smooth_all.continuous.comp
            (continuous_const.prodMk continuous_id))) k₂ (-s) s).norm
      have hc_dom : Continuous (fun z : ℝ ↦
          ∫ y in (-s)..s, Cg / (|x| ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ)) :=
        continuous_intervalIntegral_real_prod
          (g := fun y z ↦ Cg / (|x| ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ))
          (continuous_const.div (Continuous.rpow_const
            ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
            fun yz ↦ Or.inl (by linarith [pow_pos hx0 2, sq_nonneg yz.1, sq_nonneg yz.2]))
            fun yz ↦ (Real.rpow_pos_of_pos
              (by linarith [pow_pos hx0 2, sq_nonneg yz.1, sq_nonneg yz.2]) _).ne')
          (-s) s
      calc ‖∫ z in (-r)..r,
            (∫ y in (-s)..s, (g (vec3 x y z) : ℂ) * oscKernel k₂ y) * oscKernel k₃ z‖
          ≤ ∫ z in (-r)..r, ‖∫ y in (-s)..s, (g (vec3 x y z) : ℂ) * oscKernel k₂ y‖ :=
            (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq
              (intervalIntegral.integral_congr fun _ _ ↦ by simp [norm_oscKernel])
        _ ≤ ∫ z in (-r)..r, ∫ y in (-s)..s, Cg / (|x| ^ 2 + y ^ 2 + z ^ 2) ^ (3 / 2 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) (hc_inner.intervalIntegrable _ _)
              (hc_dom.intervalIntegrable _ _) fun z _ ↦
                (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
                  (intervalIntegral.integral_mono_on (by linarith)
                    (((Complex.continuous_ofReal.comp (hg.continuous.comp
                      (vec3_smooth_all.continuous.comp (continuous_const.prodMk
                        (continuous_id.prodMk continuous_const))))).mul
                      (continuous_oscKernel k₂)).norm.intervalIntegrable _ _)
                    ((continuous_const.div (Continuous.rpow_const (by fun_prop)
                      fun _ ↦ Or.inl (by positivity))
                      fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne').intervalIntegrable _ _)
                    fun y _ ↦ hpt_g y z)
        _ ≤ Cg * Real.pi ^ 2 / |x| := double_intervalIntegral_inv_rpow32_le hCg.le hx0 hs hr
  have hibp_y_step : ∀ (g g' : Euclid3 → ℝ), ContDiff ℝ ∞ g → ContDiff ℝ ∞ g' →
      (∀ p, fderiv ℝ g p e31 = g' p) → ∀ (x s r : ℝ), 0 ≤ s → 0 ≤ r →
      ‖∫ z in (-r)..r, (∫ y in (-s)..s, (g (vec3 x y z) : ℂ) * oscKernel k₂ y) * oscKernel k₃ z‖ ≤
        (1 / |k₂|) * ‖∫ z in (-r)..r, (g (vec3 x s z) : ℂ) * oscKernel k₃ z‖ +
        (1 / |k₂|) * ‖∫ z in (-r)..r, (g (vec3 x (-s) z) : ℂ) * oscKernel k₃ z‖ +
        (1 / |k₂|) * ‖∫ z in (-r)..r,
          (∫ y in (-s)..s, (g' (vec3 x y z) : ℂ) * oscKernel k₂ y) * oscKernel k₃ z‖ := by
    intro g g' hg hg' hderiv x s r hs hr
    have hpt_z : ∀ z : ℝ,
        (∫ y in (-s)..s, (g (vec3 x y z) : ℂ) * oscKernel k₂ y) * oscKernel k₃ z =
          ((Complex.I / (k₂ : ℂ)) * oscKernel k₂ s) * ((g (vec3 x s z) : ℂ) * oscKernel k₃ z) -
          ((Complex.I / (k₂ : ℂ)) * oscKernel k₂ (-s)) *
            ((g (vec3 x (-s) z) : ℂ) * oscKernel k₃ z) -
          (Complex.I / (k₂ : ℂ)) *
            ((∫ y in (-s)..s, (g' (vec3 x y z) : ℂ) * oscKernel k₂ y) * oscKernel k₃ z) :=
      fun z ↦ by
        have hd : ∀ y : ℝ, HasDerivAt (fun w ↦ g (vec3 x w z)) (g' (vec3 x y z)) y := fun y ↦ by
          have h1 := (hg.differentiable (by simp) (vec3 x y z)).hasFDerivAt
          have hv : HasDerivAt (fun w : ℝ ↦ vec3 x w z) e31 y := by
            rw [show (fun w : ℝ ↦ vec3 x w z) = fun w ↦ w • e31 + (x • e30 + z • e32) from
              funext fun w ↦ by ext i; fin_cases i <;> simp [vec3_def, e30_def, e31_def, e32_def]]
            have hd' := ((hasDerivAt_id y).smul_const e31).add_const (x • e30 + z • e32)
            rwa [one_smul] at hd'
          rw [← hderiv]; exact h1.comp_hasDerivAt y hv
        have hc_g' : Continuous (fun w : ℝ ↦ g' (vec3 x w z)) :=
          hg'.continuous.comp (vec3_smooth_all.continuous.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
        rw [integral_oscKernel_ibp hk₂ (by linarith : -s ≤ s) (fun y _ ↦ hd y) hc_g'.continuousOn]
        ring
    let c_p : ℂ := (Complex.I / (k₂ : ℂ)) * oscKernel k₂ s
    let c_m : ℂ := (Complex.I / (k₂ : ℂ)) * oscKernel k₂ (-s)
    let c_b : ℂ := Complex.I / (k₂ : ℂ)
    have hci_p : Continuous (fun z : ℝ ↦ (g (vec3 x s z) : ℂ) * oscKernel k₃ z) :=
      (Complex.continuous_ofReal.comp (hg.continuous.comp (vec3_smooth_all.continuous.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).mul
        (continuous_oscKernel k₃)
    have hci_m : Continuous (fun z : ℝ ↦ (g (vec3 x (-s) z) : ℂ) * oscKernel k₃ z) :=
      (Complex.continuous_ofReal.comp (hg.continuous.comp (vec3_smooth_all.continuous.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).mul
        (continuous_oscKernel k₃)
    have hci_b : Continuous (fun z : ℝ ↦
        (∫ y in (-s)..s, (g' (vec3 x y z) : ℂ) * oscKernel k₂ y) * oscKernel k₃ z) :=
      (continuous_intervalIntegral_prod (g := fun y z ↦ g' (vec3 x y z))
        (hg'.continuous.comp (vec3_smooth_all.continuous.comp
          (continuous_const.prodMk continuous_id))) k₂ (-s) s).mul (continuous_oscKernel k₃)
    have hc12 : Continuous (fun z : ℝ ↦
        c_p * ((g (vec3 x s z) : ℂ) * oscKernel k₃ z) -
        c_m * ((g (vec3 x (-s) z) : ℂ) * oscKernel k₃ z)) :=
      (hci_p.const_mul c_p).sub (hci_m.const_mul c_m)
    rw [intervalIntegral.integral_congr fun z _ ↦ hpt_z z,
      intervalIntegral.integral_sub (hc12.intervalIntegrable _ _)
        ((hci_b.const_mul c_b).intervalIntegrable _ _),
      intervalIntegral.integral_sub ((hci_p.const_mul c_p).intervalIntegrable _ _)
        ((hci_m.const_mul c_m).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hcp : ‖c_p‖ = 1 / |k₂| := by simp [c_p, Complex.norm_I, Complex.norm_real, norm_oscKernel]
    have hcm : ‖c_m‖ = 1 / |k₂| := by simp [c_m, Complex.norm_I, Complex.norm_real, norm_oscKernel]
    have hcb : ‖c_b‖ = 1 / |k₂| := by simp [c_b, Complex.norm_I, Complex.norm_real]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
    simp only [norm_mul, hcp, hcm, hcb]; exact le_rfl
  let B1 : ℝ := (2 / |k₂|) * ((2 * C0 + C001 * Real.pi) / |k₃|) +
    (1 / |k₂|) * ((2 / |k₂|) * (C010 * Real.pi) + (1 / |k₂|) * (C020 * Real.pi ^ 2))
  let B2 : ℝ := (2 / |k₂|) * (C100 * Real.pi) + (1 / |k₂|) * (C110 * Real.pi ^ 2)
  refine ⟨max B1 B2 + 1, by positivity, fun x hx1 s r hs hr ↦ ⟨?_, ?_⟩⟩
  · have h1 := hibp_y_step f (partialDeriv3 0 1 0 f) hf_sm (hsm_pd 0 1 0)
      (fun _ ↦ by simp) x s r hs hr
    have h2 := hibp_y_step (partialDeriv3 0 1 0 f) (partialDeriv3 0 2 0 f)
      (hsm_pd 0 1 0) (hsm_pd 0 2 0) (fun _ ↦ by simp) x s r hs hr
    have hc1 := hcorner_z x s r hx1 hr
    have hc2 := hcorner_z x (-s) r hx1 hr
    have he1 := hedge_md2 (partialDeriv3 0 1 0 f) C010 (hsm_pd 0 1 0) hC010
      (fun p hp ↦ hb010 p (notMem_empty _) hp) x s r hx1 hr
    have he2 := hedge_md2 (partialDeriv3 0 1 0 f) C010 (hsm_pd 0 1 0) hC010
      (fun p hp ↦ hb010 p (notMem_empty _) hp) x (-s) r hx1 hr
    have hb_bulk := hbulk_md3 (partialDeriv3 0 2 0 f) C020 (hsm_pd 0 2 0) hC020
      (fun p hp ↦ hb020 p (notMem_empty _) hp) x s r hx1 hs hr
    have hk2 : 0 ≤ 1 / |k₂| := by positivity
    have htot : ‖∫ z in (-r)..r,
        (∫ y in (-s)..s, (f (vec3 x y z) : ℂ) * oscKernel k₂ y) * oscKernel k₃ z‖ ≤ B1 / |x| :=
      (h1.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc1 hk2)
        (mul_le_mul_of_nonneg_left hc2 hk2))
        (mul_le_mul_of_nonneg_left (h2.trans (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left he1 hk2) (mul_le_mul_of_nonneg_left he2 hk2))
          (mul_le_mul_of_nonneg_left hb_bulk hk2))) hk2))).trans_eq (by dsimp [B1]; ring)
    exact htot.trans (div_le_div_of_nonneg_right
      ((le_max_left B1 B2).trans (le_add_of_nonneg_right zero_le_one))
      (zero_lt_one.trans hx1).le)
  · have h1 := hibp_y_step (partialDeriv3 1 0 0 f) (partialDeriv3 1 1 0 f)
      (hsm_pd 1 0 0) (hsm_pd 1 1 0) (fun _ ↦ by simp) x s r hs hr
    have he1 := hedge_md2 (partialDeriv3 1 0 0 f) C100 (hsm_pd 1 0 0) hC100
      (fun p hp ↦ hb100 p (notMem_empty _) hp) x s r hx1 hr
    have he2 := hedge_md2 (partialDeriv3 1 0 0 f) C100 (hsm_pd 1 0 0) hC100
      (fun p hp ↦ hb100 p (notMem_empty _) hp) x (-s) r hx1 hr
    have hb_bulk := hbulk_md3 (partialDeriv3 1 1 0 f) C110 (hsm_pd 1 1 0) hC110
      (fun p hp ↦ hb110 p (notMem_empty _) hp) x s r hx1 hs hr
    have hk2 : 0 ≤ 1 / |k₂| := by positivity
    have htot : ‖∫ z in (-r)..r,
        (∫ y in (-s)..s, (partialDeriv3 1 0 0 f (vec3 x y z) : ℂ) * oscKernel k₂ y) *
          oscKernel k₃ z‖ ≤ B2 / |x| :=
      (h1.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left he1 hk2)
        (mul_le_mul_of_nonneg_left he2 hk2))
        (mul_le_mul_of_nonneg_left hb_bulk hk2))).trans_eq (by dsimp [B2]; ring)
    exact htot.trans (div_le_div_of_nonneg_right
      ((le_max_right B1 B2).trans (le_add_of_nonneg_right zero_le_one))
      (zero_lt_one.trans hx1).le)

end Papers.arxiv_2403_09584

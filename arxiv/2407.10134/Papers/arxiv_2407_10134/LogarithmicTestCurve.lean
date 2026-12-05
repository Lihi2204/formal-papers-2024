module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C Berselli, Stefanos Georgiadis,
   Athanasios E Tzavaras, "Absence of anomalous dissipation for weak solutions of the
   Maxwell–Stefan system", arXiv:2407.10134, https://arxiv.org/abs/2407.10134, DOI:
   https://doi.org/10.1088/1361-6544/ada7b8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10134.TimeCutoff
public import Papers.arxiv_2407_10134.TimeMollification
public import Papers.arxiv_2407_10134.WeakSolution
public import TauCeti.Analysis.Sobolev.W1p.ChainRule

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2407_10134.TimeMollificationDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Regularized Logarithmic Test Curves in `W^{1,2}(Ω)` and `L²(Ω)`

Provides `W^{1,2}(Ω)` continuity of `TauCeti.W1p.contDiffComp`, weak-derivative product rule for
scalar cutoffs times `C¹` Hilbert-space curves, and the smooth regularized logarithm
`ℓ(t) = ln(c^ε(t) + δ)` in `C¹(ℝ; L²(Ω)) ∩ C(ℝ; W^{1,2}(Ω))`
(`main.tex`, `arXiv:2407.10134`).

## Main declarations

* `Papers.«arxiv-2407.10134».continuous_w1p_contDiffComp`:
  continuity of `u ↦ F ∘ u` in `W^{1,2}(Ω)` for bounded-derivative `C¹` maps with `F 0 = 0`.
* `Papers.«arxiv-2407.10134».hasWeakLineDerivOn_smul_of_hasDerivAt`:
  weak time derivative product rule for `(η t) • (g t)` on `(0, T)`.
* `Papers.«arxiv-2407.10134».exists_log_test_curve`:
  construction of the regularized logarithmic trajectory `ℓ(t) = ln(c^ε(t) + δ)` in
  `C(ℝ; W^{1,2}(Ω))` together with its `L²(Ω)` time derivative `(c^ε + δ)⁻¹ ∂_t c^ε`.

## Source correspondence (`main.tex`)

* Regularized test function `(η_σ(t) ln(cᵢ^ε + δ))^ε` (lines 286--333) —
  `continuous_w1p_contDiffComp`, `hasWeakLineDerivOn_smul_of_hasDerivAt`,
  `exists_log_test_curve`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_10134

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

/-! ### Continuity of `W1p.contDiffComp` and smooth regularized logarithm -/

section LogarithmicTestCurve

private lemma isFiniteMeasure_of_isBounded_log {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

private lemma lp_norm_le_add_of_ae_norm_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g h : Lp E 2 μ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h_ae : ∀ᵐ x ∂μ, ‖f x‖ ≤ a * ‖g x‖ + b * ‖h x‖) :
    ‖f‖ ≤ a * ‖g‖ + b * ‖h‖ := by
  let f₁ : α → ℝ := fun x ↦ a * ‖g x‖
  let f₂ : α → ℝ := fun x ↦ b * ‖h x‖
  have hf₁_meas : AEStronglyMeasurable f₁ μ := (Lp.aestronglyMeasurable g).norm.const_mul a
  have hf₂_meas : AEStronglyMeasurable f₂ μ := (Lp.aestronglyMeasurable h).norm.const_mul b
  have he1 : eLpNorm f 2 μ ≤ eLpNorm (f₁ + f₂) 2 μ := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable f) ?_
    filter_upwards [h_ae] with x hx
    rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (mul_nonneg ha (norm_nonneg _))
      (mul_nonneg hb (norm_nonneg _)))]
    exact hx
  have he2 : eLpNorm (f₁ + f₂) 2 μ ≤ eLpNorm f₁ 2 μ + eLpNorm f₂ 2 μ :=
    eLpNorm_add_le one_le_two
  have hf₁_le : eLpNorm f₁ 2 μ ≤ eLpNorm (a • g) 2 μ := by
    refine eLpNorm_mono_ae hf₁_meas ?_
    filter_upwards [Lp.coeFn_smul a g] with x hx
    rw [hx, Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha]
    exact (Real.norm_of_nonneg (mul_nonneg ha (norm_nonneg _))).le
  have hf₂_le : eLpNorm f₂ 2 μ ≤ eLpNorm (b • h) 2 μ := by
    refine eLpNorm_mono_ae hf₂_meas ?_
    filter_upwards [Lp.coeFn_smul b h] with x hx
    rw [hx, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hb]
    exact (Real.norm_of_nonneg (mul_nonneg hb (norm_nonneg _))).le
  have he : eLpNorm f 2 μ ≤ eLpNorm (a • g) 2 μ + eLpNorm (b • h) 2 μ :=
    he1.trans (he2.trans (add_le_add hf₁_le hf₂_le))
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨(Lp.eLpNorm_lt_top (a • g)).ne, (Lp.eLpNorm_lt_top (b • h)).ne⟩) he
  rw [ENNReal.toReal_add (Lp.eLpNorm_lt_top (a • g)).ne (Lp.eLpNorm_lt_top (b • h)).ne,
    ← Lp.norm_def, ← Lp.norm_def, ← Lp.norm_def, norm_smul, norm_smul,
    Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hle
  exact hle

/-- Nemytskii composition `u ↦ TauCeti.W1p.contDiffComp ... u` is continuous on `W^{1,2}(Ω)` for
any `C¹` map `F : ℝ → ℝ` with globally bounded derivative and `F 0 = 0`. -/
theorem continuous_w1p_contDiffComp {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {K : ℝ≥0} (hK : ∀ t, ‖deriv F t‖₊ ≤ K)
    (hF0 : F 0 = 0) :
    Continuous (fun u : TauCeti.W1p volume Ω 2 ↦
      TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top hF hK hF0 u) := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  let Φ : TauCeti.W1p volume Ω 2 → TauCeti.W1p volume Ω 2 :=
    TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top hF hK hF0
  have hlip : LipschitzWith K F :=
    lipschitzWith_of_nnNorm_deriv_le (hF.differentiable one_ne_zero) hK
  have hcont_dF : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  rw [continuous_iff_seqContinuous]
  intro u u₀ hu
  obtain ⟨hu_val, hu_grad⟩ := TauCeti.W1p.tendsto_iff_value_gradient.mp hu
  rw [TauCeti.W1p.tendsto_iff_value_gradient]
  refine ⟨?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hu_val).const_mul (K : ℝ))
    have he : eLpNorm (TauCeti.W1p.value (Φ (u k)) - TauCeti.W1p.value (Φ u₀)) 2 μΩ ≤
        eLpNorm ((K : ℝ) • (TauCeti.W1p.value (u k) - TauCeti.W1p.value u₀)) 2 μΩ := by
      refine (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_).trans_eq
        (eLpNorm_congr_ae (Lp.coeFn_smul (K : ℝ) _).symm)
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (Φ (u k))) (TauCeti.W1p.value (Φ u₀)),
        Lp.coeFn_sub (TauCeti.W1p.value (u k)) (TauCeti.W1p.value u₀),
        TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hF hK hF0 (u k),
        TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hF hK hF0 u₀] with
          x hs1 hs2 hv1 hv2
      rw [hs1, Pi.sub_apply, hv1, hv2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg K.coe_nonneg, ← Real.dist_eq, hs2,
        Pi.sub_apply, ← Real.dist_eq]
      exact hlip.dist_le_mul _ _
    have hle : ‖TauCeti.W1p.value (Φ (u k)) - TauCeti.W1p.value (Φ u₀)‖ ≤
        ‖(K : ℝ) • (TauCeti.W1p.value (u k) - TauCeti.W1p.value u₀)‖ := by
      simpa only [Lp.norm_def] using ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne he
    dsimp only [Φ, Function.comp_def]
    simpa only [norm_smul, Real.norm_of_nonneg K.coe_nonneg] using hle
  · have hmem_mid : ∀ k, MemLp (fun x ↦
        deriv F (TauCeti.W1p.value (u k) x) • TauCeti.W1p.gradient u₀ x) 2 μΩ := fun k ↦ by
      refine (Lp.memLp (TauCeti.W1p.gradient u₀)).const_smul (K : ℝ) |>.of_le ?_ ?_
      · exact (hcont_dF.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _)).smul (Lp.aestronglyMeasurable _)
      · filter_upwards with x
        have hbd : ‖deriv F (TauCeti.W1p.value (u k) x)‖ ≤ (K : ℝ) := by
          simpa only [← NNReal.coe_le_coe, coe_nnNorm] using hK (TauCeti.W1p.value (u k) x)
        rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_of_nonneg K.coe_nonneg]
        exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
    let mid : ℕ → Lp (EuclideanSpace ℝ (Fin N)) 2 μΩ := fun k ↦ (hmem_mid k).toLp _
    have h1 : Tendsto (fun k ↦ ‖TauCeti.W1p.gradient (Φ (u k)) - mid k‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa only [mul_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hu_grad).const_mul (K : ℝ))
      have he : eLpNorm (TauCeti.W1p.gradient (Φ (u k)) - mid k) 2 μΩ ≤
          eLpNorm ((K : ℝ) • (TauCeti.W1p.gradient (u k) - TauCeti.W1p.gradient u₀)) 2 μΩ := by
        refine (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_).trans_eq
          (eLpNorm_congr_ae (Lp.coeFn_smul (K : ℝ) _).symm)
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (Φ (u k))) (mid k),
          Lp.coeFn_sub (TauCeti.W1p.gradient (u k)) (TauCeti.W1p.gradient u₀),
          TauCeti.W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hF hK hF0 (u k),
          (hmem_mid k).coeFn_toLp] with x hs1 hs2 hg1 hm1
        have hbd : |deriv F (TauCeti.W1p.value (u k) x)| ≤ (K : ℝ) := by
          simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using
            hK (TauCeti.W1p.value (u k) x)
        rw [hs1, Pi.sub_apply, hg1, hm1, ← smul_sub, norm_smul, Real.norm_eq_abs,
          Pi.smul_apply, norm_smul, Real.norm_of_nonneg K.coe_nonneg, hs2, Pi.sub_apply]
        exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
      have hle : ‖TauCeti.W1p.gradient (Φ (u k)) - mid k‖ ≤
          ‖(K : ℝ) • (TauCeti.W1p.gradient (u k) - TauCeti.W1p.gradient u₀)‖ := by
        simpa only [Lp.norm_def] using ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne he
      simpa only [norm_smul, Real.norm_of_nonneg K.coe_nonneg] using hle
    have h2 : Tendsto (fun k ↦ ‖mid k - TauCeti.W1p.gradient (Φ u₀)‖) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k ↦ ‖mid k - TauCeti.W1p.gradient (Φ u₀)‖ ^ 2) atTop (𝓝 0) := by
        refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
        obtain ⟨ms, _, hae⟩ :=
          (tendstoInMeasure_of_tendsto_Lp (hu_val.comp hns)).exists_seq_tendsto_ae
        refine ⟨ms, ?_⟩
        have hconv : Tendsto (fun j ↦ ∫ x, ‖(mid (ns (ms j)) -
            TauCeti.W1p.gradient (Φ u₀) : Lp (EuclideanSpace ℝ (Fin N)) 2 μΩ) x‖ ^ 2 ∂μΩ)
            atTop (𝓝 0) := by
          refine (tendsto_integral_of_dominated_convergence
            (F := fun j x ↦ ‖(mid (ns (ms j)) -
              TauCeti.W1p.gradient (Φ u₀) : Lp (EuclideanSpace ℝ (Fin N)) 2 μΩ) x‖ ^ 2)
            (f := fun _ ↦ (0 : ℝ))
            (fun x ↦ (2 * (K : ℝ)) ^ 2 * ‖TauCeti.W1p.gradient u₀ x‖ ^ 2)
            (fun _ ↦ (Lp.aestronglyMeasurable _).norm.pow 2)
            (((Lp.memLp (TauCeti.W1p.gradient u₀)).integrable_norm_pow
              two_ne_zero).const_mul ((2 * (K : ℝ)) ^ 2))
            (fun j ↦ ?_) ?_).trans_eq (by rw [integral_zero])
          · filter_upwards [Lp.coeFn_sub (mid (ns (ms j))) (TauCeti.W1p.gradient (Φ u₀)),
              (hmem_mid (ns (ms j))).coeFn_toLp,
              TauCeti.W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hF hK hF0 u₀] with
                x hsub hmj hg0
            rw [Real.norm_of_nonneg (sq_nonneg _), hsub, Pi.sub_apply, hmj, hg0, ← sub_smul,
              norm_smul, Real.norm_eq_abs, mul_pow]
            have hbd : |deriv F (TauCeti.W1p.value (u (ns (ms j))) x) -
                deriv F (TauCeti.W1p.value u₀ x)| ≤ 2 * (K : ℝ) := by
              have ha : |deriv F (TauCeti.W1p.value (u (ns (ms j))) x)| ≤ (K : ℝ) := by
                simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hK _
              have hb : |deriv F (TauCeti.W1p.value u₀ x)| ≤ (K : ℝ) := by
                simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hK _
              rw [abs_le]
              constructor <;> linarith [abs_le.mp ha, abs_le.mp hb]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbd 2) (sq_nonneg _)
          · filter_upwards [hae,
              ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (mid (ns (ms j))) (TauCeti.W1p.gradient (Φ u₀)),
              ae_all_iff.mpr fun j ↦ (hmem_mid (ns (ms j))).coeFn_toLp,
              TauCeti.W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hF hK hF0 u₀] with
                x hx hsub hmj hg0
            have h0 : Tendsto (fun j ↦ deriv F (TauCeti.W1p.value (u (ns (ms j))) x) -
                deriv F (TauCeti.W1p.value u₀ x)) atTop (𝓝 0) := by
              simpa [sub_self] using (hcont_dF.continuousAt.tendsto.comp hx).sub_const
                (deriv F (TauCeti.W1p.value u₀ x))
            have hlim : Tendsto (fun j ↦ (deriv F (TauCeti.W1p.value (u (ns (ms j))) x) -
                deriv F (TauCeti.W1p.value u₀ x)) ^ 2 * ‖TauCeti.W1p.gradient u₀ x‖ ^ 2)
                atTop (𝓝 0) := by
              simpa only [zero_pow two_ne_zero, zero_mul] using
                (h0.pow 2).mul_const (‖TauCeti.W1p.gradient u₀ x‖ ^ 2)
            exact hlim.congr fun j ↦ by
              rw [hsub j, Pi.sub_apply, hmj j, hg0, ← sub_smul, norm_smul, Real.norm_eq_abs,
                mul_pow, sq_abs]
        exact hconv.congr fun j ↦ Lp.integral_norm_sq_eq_norm_sq _
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ (Real.sqrt_sq (norm_nonneg _)).symm.le) ?_
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_sub_le_norm_sub_add_norm_sub _ (mid k) _) (by simpa using h1.add h2)

private def logBump (δ t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t / δ + 3) * (1 - Real.smoothTransition (t - 2)) *
    (Real.log (t + δ) - Real.log δ)

private lemma logBump_eq_zero_of_le {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : t ≤ -3 * δ / 4) :
    logBump δ t = 0 := by
  have hle : 4 * t / δ + 3 ≤ 0 := by
    rw [show 4 * t / δ + 3 = (4 * t + 3 * δ) / δ by field_simp]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [logBump, Real.smoothTransition.zero_of_nonpos hle, zero_mul, zero_mul]

private lemma logBump_eq_zero_of_ge {δ t : ℝ} (ht : 3 ≤ t) : logBump δ t = 0 := by
  rw [logBump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 2), sub_self,
    mul_zero, zero_mul]

private lemma logBump_eq_log {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht1 : -δ / 2 ≤ t) (ht2 : t ≤ 2) :
    logBump δ t = Real.log (t + δ) - Real.log δ := by
  have hge : 1 ≤ 4 * t / δ + 3 := by
    rw [show 4 * t / δ + 3 = (4 * t + 3 * δ) / δ by field_simp, one_le_div hδ]
    linarith
  rw [logBump, Real.smoothTransition.one_of_one_le hge,
    Real.smoothTransition.zero_of_nonpos (by linarith : t - 2 ≤ 0), sub_zero, mul_one, one_mul]

private lemma logBump_zero {δ : ℝ} (hδ : 0 < δ) : logBump δ 0 = 0 := by
  rw [logBump_eq_log hδ (by linarith) zero_le_two, zero_add, sub_self]

private lemma deriv_logBump_eq {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht1 : -δ / 2 < t) (ht2 : t < 2) :
    deriv (logBump δ) t = (t + δ)⁻¹ := by
  have hev : logBump δ =ᶠ[𝓝 t] fun s ↦ Real.log (s + δ) - Real.log δ :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht1 ht2) fun s hs ↦
      logBump_eq_log hδ hs.1.le hs.2.le
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun s ↦ Real.log (s + δ) - Real.log δ) (t + δ)⁻¹ t := by
    simpa only [id_eq, one_div] using
      (((hasDerivAt_id t).add_const δ).log (by dsimp; linarith)).sub_const (Real.log δ)
  exact hd.deriv

private lemma contDiff_logBump {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ (⊤ : ℕ∞) (logBump δ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (-3 * δ / 4) with hlt | hge
  · have hev : logBump δ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ logBump_eq_zero_of_le hδ hs.out.le
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · have hpos : t + δ ≠ 0 := by linarith
    have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun s ↦ Real.log (s + δ) - Real.log δ) t :=
      (((Real.contDiffOn_log.contDiffAt (isOpen_ne.mem_nhds hpos)).of_le le_top).comp t
        (contDiff_id.add contDiff_const).contDiffAt).sub contDiffAt_const
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun s ↦ Real.smoothTransition (4 * s / δ + 3)) t :=
      (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).div_const δ).add contDiff_const)).contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun s ↦ 1 - Real.smoothTransition (s - 2)) t :=
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (contDiff_id.sub contDiff_const))).contDiffAt
    exact (h1.mul h2).mul hlog

private lemma exists_bounds_logBump {δ : ℝ} (hδ : 0 < δ) :
    (∃ K₁ : ℝ≥0, ∀ t, ‖deriv (logBump δ) t‖₊ ≤ K₁) ∧
      (∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ t, |deriv (deriv (logBump δ)) t| ≤ K₂) := by
  have hcd2 : ContDiff ℝ 2 (logBump δ) :=
    (contDiff_logBump hδ).of_le (by simp)
  have hcd1 : ContDiff ℝ 1 (logBump δ) := hcd2.of_le (by simp)
  have hc1 : Continuous (deriv (logBump δ)) := hcd1.continuous_deriv le_rfl
  have hc2 : Continuous (deriv (deriv (logBump δ))) :=
    (hcd2.deriv' (n := 1)).continuous_deriv le_rfl
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc (a := -3 * δ / 4) (b := 3) |>.exists_bound_of_continuousOn
    hc1.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc (a := -3 * δ / 4) (b := 3) |>.exists_bound_of_continuousOn
    hc2.continuousOn
  have hzero_left : ∀ t < -3 * δ / 4,
      deriv (logBump δ) t = 0 ∧ deriv (deriv (logBump δ)) t = 0 := fun t ht ↦ by
    have hev0 : logBump δ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ logBump_eq_zero_of_le hδ hs.out.le
    have hev1 : deriv (logBump δ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by
        have hns : logBump δ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hs.out) fun r hr ↦
            logBump_eq_zero_of_le hδ hr.out.le
        rw [hns.deriv_eq, deriv_const]
    exact ⟨by rw [hev0.deriv_eq, deriv_const], by rw [hev1.deriv_eq, deriv_const]⟩
  have hzero_right : ∀ t > 3,
      deriv (logBump δ) t = 0 ∧ deriv (deriv (logBump δ)) t = 0 := fun t ht ↦ by
    have hev0 : logBump δ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ logBump_eq_zero_of_ge hs.out.le
    have hev1 : deriv (logBump δ) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
        have hns : logBump δ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hs.out) fun r hr ↦
            logBump_eq_zero_of_ge hr.out.le
        rw [hns.deriv_eq, deriv_const]
    exact ⟨by rw [hev0.deriv_eq, deriv_const], by rw [hev1.deriv_eq, deriv_const]⟩
  refine ⟨⟨Real.toNNReal (max B₁ 0), fun t ↦ ?_⟩, max B₂ 0, le_max_right _ _, fun t ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
    rcases lt_or_ge t (-3 * δ / 4) with hlt | hge
    · rw [(hzero_left t hlt).1, norm_zero]; exact le_max_right _ _
    · rcases le_or_gt t 3 with hle | hgt
      · exact (hB₁ t ⟨hge, hle⟩).trans (le_max_left _ _)
      · rw [(hzero_right t hgt).1, norm_zero]; exact le_max_right _ _
  · rw [← Real.norm_eq_abs]
    rcases lt_or_ge t (-3 * δ / 4) with hlt | hge
    · rw [(hzero_left t hlt).2, norm_zero]; exact le_max_right _ _
    · rcases le_or_gt t 3 with hle | hgt
      · exact (hB₂ t ⟨hge, hle⟩).trans (le_max_left _ _)
      · rw [(hzero_right t hgt).2, norm_zero]; exact le_max_right _ _

private lemma abs_logBump_sub_deriv_mul_le {δ K₂ : ℝ} (hδ : 0 < δ) (hK₂0 : 0 ≤ K₂)
    (hK₂ : ∀ t, |deriv (deriv (logBump δ)) t| ≤ K₂) (a b : ℝ) :
    |logBump δ b - logBump δ a - deriv (logBump δ) a * (b - a)| ≤ K₂ * (b - a) ^ 2 := by
  have hcd2 : ContDiff ℝ 2 (logBump δ) := (contDiff_logBump hδ).of_le (by simp)
  have hcd1 : ContDiff ℝ 1 (logBump δ) := hcd2.of_le (by simp)
  have hcd' : ContDiff ℝ 1 (deriv (logBump δ)) := hcd2.deriv' (n := 1)
  have hftc : logBump δ b - logBump δ a = ∫ t in a..b, deriv (logBump δ) t :=
    (intervalIntegral.integral_deriv_eq_sub
      (fun t _ ↦ hcd1.differentiable one_ne_zero t)
      ((hcd1.continuous_deriv le_rfl).intervalIntegrable a b)).symm
  have hconst : deriv (logBump δ) a * (b - a) = ∫ _ in a..b, deriv (logBump δ) a := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [hftc, hconst, ← intervalIntegral.integral_sub
    ((hcd1.continuous_deriv le_rfl).intervalIntegrable a b) intervalIntegrable_const]
  have hlip : ∀ t ∈ uIoc a b, ‖deriv (logBump δ) t - deriv (logBump δ) a‖ ≤ K₂ * |b - a| :=
    fun t ht ↦ by
      have hmvt : ‖deriv (logBump δ) t - deriv (logBump δ) a‖ ≤ K₂ * ‖t - a‖ :=
        convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun s _ ↦ (hcd'.differentiable one_ne_zero s))
          (fun s _ ↦ by simpa only [Real.norm_eq_abs] using hK₂ s)
          (mem_univ a) (mem_univ t)
      refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ hK₂0)
      rw [Real.norm_eq_abs]
      rcases le_total a b with hab | hba
      · rw [uIoc_of_le hab] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le), abs_of_nonneg (sub_nonneg.mpr hab)]
        linarith [ht.2]
      · rw [uIoc_of_ge hba] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hba)]
        linarith [ht.1]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hlip
  rw [Real.norm_eq_abs] at hbd
  exact hbd.trans_eq (by rw [← sq_abs]; ring)

private lemma memLp_deriv_logBump_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {δ : ℝ} (hδ : 0 < δ) {K₁ : ℝ≥0} (hK₁ : ∀ t, ‖deriv (logBump δ) t‖₊ ≤ K₁)
    (u v : Lp ℝ 2 μ) :
    MemLp (fun x ↦ deriv (logBump δ) (u x) * v x) 2 μ := by
  have hc : Continuous (deriv (logBump δ)) :=
    ((contDiff_logBump hδ).of_le (by simp)).continuous_deriv le_rfl
  refine (Lp.memLp v).const_mul (K₁ : ℝ) |>.of_le ?_ ?_
  · exact (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).mul (Lp.aestronglyMeasurable v)
  · filter_upwards with x
    have hbd : |deriv (logBump δ) (u x)| ≤ (K₁ : ℝ) := by
      simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hK₁ (u x)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg K₁.coe_nonneg]
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

private lemma continuous_deriv_logBump_mul_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {δ : ℝ} (hδ : 0 < δ) {K₁ : ℝ≥0} (hK₁ : ∀ t, ‖deriv (logBump δ) t‖₊ ≤ K₁) :
    Continuous (fun p : Lp ℝ 2 μ × Lp ℝ 2 μ ↦
      (memLp_deriv_logBump_mul hδ hK₁ p.1 p.2).toLp
        (fun x ↦ deriv (logBump δ) (p.1 x) * p.2 x)) := by
  let g : Lp ℝ 2 μ → Lp ℝ 2 μ → Lp ℝ 2 μ :=
    fun u v ↦ (memLp_deriv_logBump_mul hδ hK₁ u v).toLp (fun x ↦ deriv (logBump δ) (u x) * v x)
  have hcont : Continuous (deriv (logBump δ)) :=
    ((contDiff_logBump hδ).of_le (by simp)).continuous_deriv le_rfl
  rw [continuous_iff_seqContinuous]
  rintro a ⟨u, v⟩ ha
  have hau : Tendsto (fun k ↦ (a k).1) atTop (𝓝 u) := continuous_fst.continuousAt.tendsto.comp ha
  have hav : Tendsto (fun k ↦ (a k).2) atTop (𝓝 v) := continuous_snd.continuousAt.tendsto.comp ha
  have h1 : Tendsto (fun k ↦ ‖g (a k).1 (a k).2 - g (a k).1 v‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hav).const_mul (K₁ : ℝ))
    have he : eLpNorm (g (a k).1 (a k).2 - g (a k).1 v) 2 μ ≤
        eLpNorm ((K₁ : ℝ) • ((a k).2 - v)) 2 μ := by
      refine (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_).trans_eq
        (eLpNorm_congr_ae (Lp.coeFn_smul (K₁ : ℝ) _).symm)
      filter_upwards [Lp.coeFn_sub (g (a k).1 (a k).2) (g (a k).1 v),
        (memLp_deriv_logBump_mul hδ hK₁ (a k).1 (a k).2).coeFn_toLp,
        (memLp_deriv_logBump_mul hδ hK₁ (a k).1 v).coeFn_toLp,
        Lp.coeFn_sub (a k).2 v] with x hs hg1 hg2 hsub
      have hbd : |deriv (logBump δ) ((a k).1 x)| ≤ (K₁ : ℝ) := by
        simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hK₁ _
      rw [hs, Pi.sub_apply, hg1, hg2, ← mul_sub, Real.norm_eq_abs, abs_mul,
        Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg K₁.coe_nonneg,
        hsub, Pi.sub_apply]
      exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
    have hle : ‖g (a k).1 (a k).2 - g (a k).1 v‖ ≤ ‖(K₁ : ℝ) • ((a k).2 - v)‖ := by
      simpa only [Lp.norm_def] using ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne he
    simpa only [norm_smul, Real.norm_of_nonneg K₁.coe_nonneg] using hle
  have h2 : Tendsto (fun k ↦ ‖g (a k).1 v - g u v‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ‖g (a k).1 v - g u v‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      obtain ⟨ms, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (hau.comp hns)).exists_seq_tendsto_ae
      refine ⟨ms, ?_⟩
      have hconv : Tendsto (fun j ↦ ∫ x, ‖(g (a (ns (ms j))).1 v - g u v : Lp ℝ 2 μ) x‖ ^ 2 ∂μ)
          atTop (𝓝 0) := by
        refine (tendsto_integral_of_dominated_convergence
          (F := fun j x ↦ ‖(g (a (ns (ms j))).1 v - g u v : Lp ℝ 2 μ) x‖ ^ 2)
          (f := fun _ ↦ (0 : ℝ)) (fun x ↦ (2 * (K₁ : ℝ)) ^ 2 * ‖v x‖ ^ 2)
          (fun _ ↦ (Lp.aestronglyMeasurable _).norm.pow 2)
          (((Lp.memLp v).integrable_norm_pow two_ne_zero).const_mul ((2 * (K₁ : ℝ)) ^ 2))
          (fun j ↦ ?_) ?_).trans_eq (by rw [integral_zero])
        · filter_upwards [Lp.coeFn_sub (g (a (ns (ms j))).1 v) (g u v),
            (memLp_deriv_logBump_mul hδ hK₁ (a (ns (ms j))).1 v).coeFn_toLp,
            (memLp_deriv_logBump_mul hδ hK₁ u v).coeFn_toLp] with x hs h1 h2
          rw [Real.norm_of_nonneg (sq_nonneg _), hs, Pi.sub_apply, h1, h2, ← sub_mul,
            Real.norm_eq_abs, abs_mul, mul_pow, Real.norm_eq_abs]
          have ha1 : |deriv (logBump δ) ((a (ns (ms j))).1 x)| ≤ (K₁ : ℝ) := by
            simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hK₁ _
          have ha2 : |deriv (logBump δ) (u x)| ≤ (K₁ : ℝ) := by
            simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hK₁ _
          have hbd : |deriv (logBump δ) ((a (ns (ms j))).1 x) - deriv (logBump δ) (u x)| ≤
              2 * (K₁ : ℝ) := by
            rw [abs_le]
            constructor <;> linarith [abs_le.mp ha1, abs_le.mp ha2]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbd 2) (sq_nonneg _)
        · filter_upwards [hae,
            ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (g (a (ns (ms j))).1 v) (g u v),
            ae_all_iff.mpr fun j ↦ (memLp_deriv_logBump_mul hδ hK₁ (a (ns (ms j))).1 v).coeFn_toLp,
            (memLp_deriv_logBump_mul hδ hK₁ u v).coeFn_toLp] with x hx hs h1 h2
          have h0 : Tendsto (fun j ↦ deriv (logBump δ) ((a (ns (ms j))).1 x) -
              deriv (logBump δ) (u x)) atTop (𝓝 0) := by
            simpa [sub_self] using
              (hcont.continuousAt.tendsto.comp hx).sub_const (deriv (logBump δ) (u x))
          have hlim : Tendsto (fun j ↦ (deriv (logBump δ) ((a (ns (ms j))).1 x) -
              deriv (logBump δ) (u x)) ^ 2 * ‖v x‖ ^ 2) atTop (𝓝 0) := by
            simpa only [zero_pow two_ne_zero, zero_mul] using (h0.pow 2).mul_const (‖v x‖ ^ 2)
          exact hlim.congr fun j ↦ by
            rw [hs j, Pi.sub_apply, h1 j, h2, ← sub_mul, norm_mul, mul_pow]
            simp only [Real.norm_eq_abs, sq_abs]
      exact hconv.congr fun j ↦ Lp.integral_norm_sq_eq_norm_sq _
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (Real.sqrt_sq (norm_nonneg _)).symm.le) ?_
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_sub_le_norm_sub_add_norm_sub _ (g (a k).1 v) _) (by simpa using h1.add h2)

private lemma hasDerivAt_w1p_logBump_value {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {δ K₂ C : ℝ} (hδ : 0 < δ) {K₁ : ℝ≥0} (hK₁ : ∀ t, ‖deriv (logBump δ) t‖₊ ≤ K₁)
    (hK₂0 : 0 ≤ K₂) (hK₂ : ∀ t, |deriv (deriv (logBump δ)) t| ≤ K₂) (hC0 : 0 ≤ C)
    {u : ℝ → TauCeti.W1p volume Ω 2} {u' : ℝ → TauCeti.W1p volume Ω 2}
    (hu : ∀ t, HasDerivAt u (u' t) t)
    (hlip : ∀ t₁ t₂, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      |TauCeti.W1p.value (u t₂) x - TauCeti.W1p.value (u t₁) x| ≤ C * |t₂ - t₁|)
    (t : ℝ) :
    let hcd1 : ContDiff ℝ 1 (logBump δ) := (contDiff_logBump hδ).of_le (by simp)
    let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
      isFiniteMeasure_of_isBounded_log hΩ
    let ℓ : ℝ → TauCeti.W1p volume Ω 2 := fun s ↦
      TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top hcd1 hK₁ (logBump_zero hδ) (u s) +
        TauCeti.W1p.const (Real.log δ)
    let ℓ' : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
      (memLp_deriv_logBump_mul hδ hK₁ (TauCeti.W1p.value (u t))
        (TauCeti.W1p.value (u' t))).toLp
        (fun x ↦ deriv (logBump δ) (TauCeti.W1p.value (u t) x) * TauCeti.W1p.value (u' t) x)
    HasDerivAt (fun s ↦ TauCeti.W1p.value (ℓ s)) ℓ' t := by
  intro hcd1 _ ℓ ℓ'
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have hval_deriv : HasDerivAt (fun s ↦ TauCeti.W1p.value (u s)) (TauCeti.W1p.value (u' t)) t := by
    have heq : (fun s ↦ TauCeti.W1p.value (u s)) =
        TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2) ∘ u :=
      funext fun s ↦ (TauCeti.W1p.valueL_apply (u s)).symm
    rw [heq, ← TauCeti.W1p.valueL_apply (u' t)]
    exact (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).hasFDerivAt.comp_hasDerivAt t
      (hu t)
  rw [hasDerivAt_iff_tendsto]
  have hmul_cont : Continuous (fun s ↦ TauCeti.W1p.value (u s)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp
      (continuous_iff_continuousAt.mpr fun s ↦ (hu s).continuousAt)).congr fun s ↦
      TauCeti.W1p.valueL_apply (u s)
  have hdiff_tend : Tendsto (fun s ↦
      K₂ * C * ‖TauCeti.W1p.value (u s) - TauCeti.W1p.value (u t)‖ +
        (K₁ : ℝ) * (|s - t|⁻¹ * ‖TauCeti.W1p.value (u s) - TauCeti.W1p.value (u t) -
          (s - t) • TauCeti.W1p.value (u' t)‖))
      (𝓝 t) (𝓝 0) := by
    have h1 : Tendsto (fun s ↦ K₂ * C * ‖TauCeti.W1p.value (u s) - TauCeti.W1p.value (u t)‖)
        (𝓝 t) (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using
        ((hmul_cont.tendsto t).sub_const (TauCeti.W1p.value (u t))).norm.const_mul (K₂ * C)
    have h2 : Tendsto (fun s ↦ (K₁ : ℝ) * (|s - t|⁻¹ *
        ‖TauCeti.W1p.value (u s) - TauCeti.W1p.value (u t) -
          (s - t) • TauCeti.W1p.value (u' t)‖))
        (𝓝 t) (𝓝 0) := by
      have hhd := hasDerivAt_iff_tendsto.mp hval_deriv
      simpa only [norm_smul, Real.norm_eq_abs, abs_inv, smul_eq_mul, mul_zero] using
        hhd.const_mul (K₁ : ℝ)
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero (fun _ ↦ by positivity) (fun s ↦ ?_) hdiff_tend
  rw [Real.norm_eq_abs]
  by_cases hst : s = t
  · subst hst; simp
  · have hnorm_le : ‖TauCeti.W1p.value (ℓ s) - TauCeti.W1p.value (ℓ t) - (s - t) • ℓ'‖ ≤
        (K₂ * C * |s - t|) * ‖TauCeti.W1p.value (u s) - TauCeti.W1p.value (u t)‖ +
        (K₁ : ℝ) * ‖TauCeti.W1p.value (u s) - TauCeti.W1p.value (u t) -
          (s - t) • TauCeti.W1p.value (u' t)‖ := by
      refine lp_norm_le_add_of_ae_norm_le
        (g := TauCeti.W1p.value (u s) - TauCeti.W1p.value (u t))
        (h := TauCeti.W1p.value (u s) - TauCeti.W1p.value (u t) -
          (s - t) • TauCeti.W1p.value (u' t))
        (by positivity) K₁.coe_nonneg ?_
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (ℓ s) - TauCeti.W1p.value (ℓ t))
            ((s - t) • ℓ'),
          Lp.coeFn_sub (TauCeti.W1p.value (ℓ s)) (TauCeti.W1p.value (ℓ t)),
          Lp.coeFn_smul (s - t) ℓ',
          TauCeti.W1p.value_add_const_ae
            (TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top hcd1 hK₁ (logBump_zero hδ) (u s))
            (Real.log δ),
          TauCeti.W1p.value_add_const_ae
            (TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top hcd1 hK₁ (logBump_zero hδ) (u t))
            (Real.log δ),
          TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hcd1 hK₁ (logBump_zero hδ) (u s),
          TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hcd1 hK₁ (logBump_zero hδ) (u t),
          (memLp_deriv_logBump_mul hδ hK₁ (TauCeti.W1p.value (u t))
            (TauCeti.W1p.value (u' t))).coeFn_toLp,
          hlip t s,
          Lp.coeFn_sub (TauCeti.W1p.value (u s)) (TauCeti.W1p.value (u t)),
          Lp.coeFn_sub (TauCeti.W1p.value (u s) - TauCeti.W1p.value (u t))
            ((s - t) • TauCeti.W1p.value (u' t)),
          Lp.coeFn_smul (s - t) (TauCeti.W1p.value (u' t))] with
            x hs0 hs1 hsm hcs hct hvs hvt hl' hlipx hsubu hsubut hsmut
      have hdiff_eq : (TauCeti.W1p.value (ℓ s) - TauCeti.W1p.value (ℓ t) - (s - t) • ℓ') x =
          (logBump δ (TauCeti.W1p.value (u s) x) - logBump δ (TauCeti.W1p.value (u t) x) -
            deriv (logBump δ) (TauCeti.W1p.value (u t) x) *
              (TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x)) +
          deriv (logBump δ) (TauCeti.W1p.value (u t) x) *
            ((TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x) -
              (s - t) * TauCeti.W1p.value (u' t) x) := by
        rw [hs0, Pi.sub_apply, hs1, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hl', hcs, hct,
          hvs, hvt]
        ring
      have htay := abs_logBump_sub_deriv_mul_le hδ hK₂0 hK₂
        (TauCeti.W1p.value (u t) x) (TauCeti.W1p.value (u s) x)
      have htay' : |logBump δ (TauCeti.W1p.value (u s) x) -
          logBump δ (TauCeti.W1p.value (u t) x) -
          deriv (logBump δ) (TauCeti.W1p.value (u t) x) *
            (TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x)| ≤
          K₂ * C * |s - t| * |TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x| := by
        calc |logBump δ (TauCeti.W1p.value (u s) x) - logBump δ (TauCeti.W1p.value (u t) x) -
              deriv (logBump δ) (TauCeti.W1p.value (u t) x) *
                (TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x)|
            ≤ K₂ * (TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x) ^ 2 := htay
          _ = K₂ * |TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x| *
                |TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x| := by
              rw [← sq_abs (TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x)]; ring
          _ ≤ K₂ * (C * |s - t|) * |TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x| := by
              gcongr
          _ = K₂ * C * |s - t| * |TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x| := by
              ring
      have hbdK1 : |deriv (logBump δ) (TauCeti.W1p.value (u t) x)| ≤ (K₁ : ℝ) := by
        simpa only [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] using hK₁ _
      rw [Real.norm_eq_abs, hdiff_eq, hsubut, Pi.sub_apply, hsmut, Pi.smul_apply, smul_eq_mul,
        hsubu, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |logBump δ (TauCeti.W1p.value (u s) x) - logBump δ (TauCeti.W1p.value (u t) x) -
              deriv (logBump δ) (TauCeti.W1p.value (u t) x) *
                (TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x) +
            deriv (logBump δ) (TauCeti.W1p.value (u t) x) *
              (TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x -
                (s - t) * TauCeti.W1p.value (u' t) x)|
          ≤ |logBump δ (TauCeti.W1p.value (u s) x) - logBump δ (TauCeti.W1p.value (u t) x) -
              deriv (logBump δ) (TauCeti.W1p.value (u t) x) *
                (TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x)| +
            |deriv (logBump δ) (TauCeti.W1p.value (u t) x) *
              (TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x -
                (s - t) * TauCeti.W1p.value (u' t) x)| := abs_add_le _ _
        _ ≤ K₂ * C * |s - t| * |TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x| +
            (K₁ : ℝ) * |TauCeti.W1p.value (u s) x - TauCeti.W1p.value (u t) x -
              (s - t) * TauCeti.W1p.value (u' t) x| := by
            gcongr; rw [abs_mul]; exact mul_le_mul_of_nonneg_right hbdK1 (abs_nonneg _)
    have hinv_le : |s - t|⁻¹ * ‖TauCeti.W1p.value (ℓ s) - TauCeti.W1p.value (ℓ t) -
          (s - t) • ℓ'‖ ≤
        |s - t|⁻¹ * ((K₂ * C * |s - t|) * ‖TauCeti.W1p.value (u s) - TauCeti.W1p.value (u t)‖ +
          (K₁ : ℝ) * ‖TauCeti.W1p.value (u s) - TauCeti.W1p.value (u t) -
            (s - t) • TauCeti.W1p.value (u' t)‖) :=
      mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    refine hinv_le.trans_eq ?_
    have habs_ne : |s - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hst)
    field_simp [habs_ne]

/-- Weak time derivative product rule on `(0, T)` for a scalar weakly differentiable cutoff `η`
vanishing at `0` and `T` multiplied by a `C¹` Hilbert-space-valued trajectory `g`. -/
theorem hasWeakLineDerivOn_smul_of_hasDerivAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : ℝ} (hT : 0 < T)
    {η η' : ℝ → ℝ} (hη : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ η η' 1)
    (hη'_int : IntegrableOn η' (Ioo 0 T)) (hηc : ContinuousOn η (Icc 0 T))
    (hη0 : η 0 = 0) (hηT : η T = 0)
    {g g' : ℝ → H} (hg : ∀ t, HasDerivAt g (g' t) t) (hg'_cont : Continuous g') :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ η t • g t) (fun t ↦ η' t • g t + η t • g' t) 1 := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
  have hloc1 : LocallyIntegrableOn (fun t ↦ η t • g t) (Ioo 0 T) volume :=
    ((hηc.smul hg_cont.continuousOn).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).locallyIntegrableOn
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := T) |>.exists_bound_of_continuousOn
    hg_cont.continuousOn
  have hη'g_int : IntegrableOn (fun t ↦ η' t • g t) (Ioo 0 T) volume := by
    refine (hη'_int.norm.const_mul (max M 0)).mono'
      (hη'_int.aestronglyMeasurable.smul hg_cont.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
      (abs_nonneg _)
  have hηg'_int : IntegrableOn (fun t ↦ η t • g' t) (Ioo 0 T) volume :=
    (hηc.smul hg'_cont.continuousOn).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hloc2 : LocallyIntegrableOn (fun t ↦ η' t • g t + η t • g' t) (Ioo 0 T) volume :=
    (hη'g_int.add hηg'_int).locallyIntegrableOn
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hloc1, hloc2, fun φ ↦ ?_⟩
  apply ext_inner_right ℝ
  intro y
  let L : H →L[ℝ] ℝ := (innerSL ℝ (E := H)).flip y
  have hL1 := L.integral_comp_comm
    (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc1 φ 1)
  have hL2 := L.integral_comp_comm (φ.integrable_smul hloc2)
  have hld : ∀ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 = deriv (φ : ℝ → ℝ) t := fun t ↦ by
    simp [((φ.contDiff.differentiable (by simp) t).hasDerivAt.hasFDerivAt.hasLineDerivAt
      1).lineDeriv]
  let f : ℝ → ℝ := fun t ↦ ⟪g t, y⟫_ℝ
  let f' : ℝ → ℝ := fun t ↦ ⟪g' t, y⟫_ℝ
  have hf : ∀ t, HasDerivAt f (f' t) t := fun t ↦ L.hasFDerivAt.comp_hasDerivAt t (hg t)
  have hf'_cont : Continuous f' := L.continuous.comp hg'_cont
  have hf_cd : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hf t).differentiableAt,
      by simpa only [show deriv f = f' from funext fun t ↦ (hf t).deriv] using hf'_cont⟩
  have hφf_cd : ContDiff ℝ 1 (fun t ↦ (φ : ℝ → ℝ) t * f t) :=
    (φ.contDiff.of_le (by simp)).mul hf_cd
  have hibp := hη.integral_deriv_smul_eq_sub hη'_int hηc EventuallyEq.rfl hT.le hφf_cd
  rw [hηT, hη0, smul_zero, smul_zero, sub_zero, zero_sub] at hibp
  have hd_prod : ∀ t, deriv (fun s ↦ (φ : ℝ → ℝ) s * f s) t =
      deriv (φ : ℝ → ℝ) t * f t + (φ : ℝ → ℝ) t * f' t := fun t ↦
    (((φ.contDiff.differentiable (by simp) t).hasDerivAt).mul (hf t)).deriv
  have hi1 : IntervalIntegrable (fun t ↦ (deriv (φ : ℝ → ℝ) t * f t) • η t) volume 0 T :=
    ((((φ.contDiff.of_le (by simp)).continuous_deriv le_rfl).continuousOn.mul
      hf_cd.continuous.continuousOn).smul hηc).intervalIntegrable_of_Icc hT.le
  have hi2 : IntervalIntegrable (fun t ↦ ((φ : ℝ → ℝ) t * f' t) • η t) volume 0 T :=
    (((φ.continuous.continuousOn.mul hf'_cont.continuousOn).smul
      hηc)).intervalIntegrable_of_Icc hT.le
  have hsplit : ∫ t in (0 : ℝ)..T, deriv (fun s ↦ (φ : ℝ → ℝ) s * f s) t • η t =
      (∫ t in (0 : ℝ)..T, (deriv (φ : ℝ → ℝ) t * f t) • η t) +
        ∫ t in (0 : ℝ)..T, ((φ : ℝ → ℝ) t * f' t) • η t := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hd_prod t, add_smul]
  rw [hsplit] at hibp
  have h1_set : ⟪∫ t, lineDeriv ℝ (φ : ℝ → ℝ) t 1 • (η t • g t), y⟫_ℝ =
      ∫ t in (0 : ℝ)..T, (deriv (φ : ℝ → ℝ) t * f t) • η t := by
    change L _ = _
    rw [← hL1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) (fun t ht ↦ by
      rw [TauCeti.lineDeriv_of_notMem_tsupport (fun hm ↦ ht (φ.tsupport_subset hm)), zero_smul,
        map_zero]), intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo (.of_forall fun t _ ↦ ?_)
    change L (lineDeriv ℝ (φ : ℝ → ℝ) t 1 • (η t • g t)) = _
    rw [map_smul, map_smul, hld t, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    change deriv (φ : ℝ → ℝ) t * (η t * f t) = _
    ring
  have h2_set : ⟪-∫ t, (φ : ℝ → ℝ) t • (η' t • g t + η t • g' t), y⟫_ℝ =
      -((∫ t in (0 : ℝ)..T, ((φ : ℝ → ℝ) t * f t) • η' t) +
        ∫ t in (0 : ℝ)..T, ((φ : ℝ → ℝ) t * f' t) • η t) := by
    rw [inner_neg_left]
    congr 1
    change L _ = _
    rw [← hL2, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T) (fun t ht ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (φ.tsupport_subset hm)), zero_smul,
        map_zero])]
    simp_rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    have ha : IntegrableOn (fun t ↦ ((φ : ℝ → ℝ) t * f t) • η' t) (Ioo 0 T) volume := by
      have heq : (fun t ↦ ((φ : ℝ → ℝ) t * f t) • η' t) = fun t ↦ (φ : ℝ → ℝ) t * L (η' t • g t) :=
        funext fun t ↦ by
          change ((φ : ℝ → ℝ) t * f t) * η' t = _
          rw [map_smul]
          change _ = (φ : ℝ → ℝ) t * (η' t * f t)
          ring
      rw [heq]
      obtain ⟨Bφ, hBφ⟩ := isCompact_Icc (a := (0 : ℝ)) (b := T) |>.exists_bound_of_continuousOn
        φ.continuous.continuousOn
      refine ((L.integrable_comp hη'g_int).norm.const_mul (max Bφ 0)).mono'
        (φ.continuous.aestronglyMeasurable.restrict.mul
          (L.integrable_comp hη'g_int).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hBφ t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)) le_rfl
        (abs_nonneg _) (le_max_right _ _)
    have hb : IntegrableOn (fun t ↦ ((φ : ℝ → ℝ) t * f' t) • η t) (Ioo 0 T) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hi2
    rw [← integral_add ha hb]
    refine setIntegral_congr_ae measurableSet_Ioo (.of_forall fun t _ ↦ ?_)
    change L ((φ : ℝ → ℝ) t • (η' t • g t + η t • g' t)) = _
    rw [map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    change (φ : ℝ → ℝ) t * (η' t * f t + η t * f' t) =
      (φ : ℝ → ℝ) t * f t * η' t + (φ : ℝ → ℝ) t * f' t * η t
    ring
  rw [h1_set, h2_set]
  linarith

/-- Regularized logarithmic test curve `ℓ(t) = ln(c^ε(t) + δ)` in `C(ℝ; W^{1,2}(Ω))` together
with its `L²(Ω)` derivative `(c^ε + δ)⁻¹ ∂_t c^ε`. -/
theorem exists_log_test_curve {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {c : ℝ → TauCeti.W1p volume Ω 2}
    (hc_mem : MemLp c 2 (volume.restrict (Ioo 0 T)))
    (hc_bd : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        0 ≤ TauCeti.W1p.value (c t) x ∧ TauCeti.W1p.value (c t) x ≤ 1) :
    let uε : ℝ → TauCeti.W1p volume Ω 2 := timeMollify ε hε T c
    let uε' : ℝ → TauCeti.W1p volume Ω 2 := deriv uε
    let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
    ∃ (ℓ : ℝ → TauCeti.W1p volume Ω 2) (ℓ' : ℝ → Lp ℝ 2 μΩ),
      Continuous ℓ ∧ Continuous ℓ' ∧
      (∀ t, (TauCeti.W1p.value (ℓ t) : _ → ℝ) =ᵐ[μΩ]
        fun x ↦ Real.log (TauCeti.W1p.value (uε t) x + δ)) ∧
      (∀ t, (TauCeti.W1p.gradient (ℓ t) : _ → _) =ᵐ[μΩ]
        fun x ↦ (TauCeti.W1p.value (uε t) x + δ)⁻¹ • TauCeti.W1p.gradient (uε t) x) ∧
      (∀ t, (ℓ' t : _ → ℝ) =ᵐ[μΩ]
        fun x ↦ (TauCeti.W1p.value (uε t) x + δ)⁻¹ * TauCeti.W1p.value (uε' t) x) ∧
      (∀ t, HasDerivAt (fun s ↦ TauCeti.W1p.value (ℓ s)) (ℓ' t) t) ∧
      (∀ t, HasDerivAt uε (uε' t) t) ∧
      Continuous uε ∧ Continuous uε' ∧
      (∀ t, ∀ᵐ x ∂μΩ, 0 ≤ TauCeti.W1p.value (uε t) x ∧ TauCeti.W1p.value (uε t) x ≤ 1) := by
  intro uε uε' μΩ
  have := isFiniteMeasure_of_isBounded_log hΩ
  have hc_int : IntegrableOn c (Ioo 0 T) volume := hc_mem.integrable one_le_two
  have hc_val_mem : MemLp (fun t ↦ TauCeti.W1p.value (c t)) 2 (volume.restrict (Ioo 0 T)) :=
    ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp_memLp' hc_mem).ae_eq
      (.of_forall fun t ↦ TauCeti.W1p.valueL_apply (c t))
  have hc_val_int : IntegrableOn (fun t ↦ TauCeti.W1p.value (c t)) (Ioo 0 T) volume :=
    hc_val_mem.integrable one_le_two
  have huε_cd : ContDiff ℝ (⊤ : ℕ∞) uε := contDiff_timeMollify hε hc_int
  have huε_der : ∀ t, HasDerivAt uε (uε' t) t := fun t ↦
    ((huε_cd.of_le (by simp)).differentiable one_ne_zero t).hasDerivAt
  have huε_cont : Continuous uε := huε_cd.continuous
  have huε'_cont : Continuous uε' :=
    (huε_cd.of_le (by simp)).continuous_deriv le_rfl
  have huε_val : ∀ t, TauCeti.W1p.value (uε t) =
      timeMollify ε hε T (fun τ ↦ TauCeti.W1p.value (c τ)) t :=
    fun t ↦ timeMollify_value_eq hε hc_int t
  have huε_bd : ∀ t, ∀ᵐ x ∂μΩ,
      0 ≤ TauCeti.W1p.value (uε t) x ∧ TauCeti.W1p.value (uε t) x ≤ 1 := fun t ↦ by
    simpa only [huε_val t] using ae_mem_Icc_timeMollify hε hc_val_int hc_bd t
  obtain ⟨C_lip, hC0, hlip⟩ := exists_lipschitz_ae_timeMollify hε hc_val_int hc_bd
  have hlip' : ∀ t₁ t₂, ∀ᵐ x ∂μΩ,
      |TauCeti.W1p.value (uε t₂) x - TauCeti.W1p.value (uε t₁) x| ≤ C_lip * |t₂ - t₁| :=
    fun t₁ t₂ ↦ by simpa only [huε_val t₁, huε_val t₂] using hlip t₁ t₂
  obtain ⟨⟨K₁, hK₁⟩, ⟨K₂, hK₂0, hK₂⟩⟩ := exists_bounds_logBump hδ
  have hcd1 : ContDiff ℝ 1 (logBump δ) := (contDiff_logBump hδ).of_le (by simp)
  let ℓ : ℝ → TauCeti.W1p volume Ω 2 := fun s ↦
    TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top hcd1 hK₁ (logBump_zero hδ) (uε s) +
      TauCeti.W1p.const (Real.log δ)
  let ℓ' : ℝ → Lp ℝ 2 μΩ := fun s ↦
    (memLp_deriv_logBump_mul hδ hK₁ (TauCeti.W1p.value (uε s)) (TauCeti.W1p.value (uε' s))).toLp
      (fun x ↦ deriv (logBump δ) (TauCeti.W1p.value (uε s) x) * TauCeti.W1p.value (uε' s) x)
  have hℓ_cont : Continuous ℓ :=
    ((continuous_w1p_contDiffComp Ω hcd1 hK₁ (logBump_zero hδ)).comp huε_cont).add
      continuous_const
  have hℓ'_cont : Continuous ℓ' := by
    have h1 : Continuous (fun s ↦ TauCeti.W1p.value (uε s)) :=
      ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp huε_cont).congr
        fun s ↦ TauCeti.W1p.valueL_apply (uε s)
    have h2 : Continuous (fun s ↦ TauCeti.W1p.value (uε' s)) :=
      ((TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp
        huε'_cont).congr fun s ↦ TauCeti.W1p.valueL_apply (uε' s)
    exact (continuous_deriv_logBump_mul_lp hδ hK₁).comp (h1.prodMk h2)
  refine ⟨ℓ, ℓ', hℓ_cont, hℓ'_cont, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun t ↦ hasDerivAt_w1p_logBump_value hΩ hδ hK₁ hK₂0 hK₂ hC0 huε_der hlip' t,
    huε_der, huε_cont, huε'_cont, huε_bd⟩
  · filter_upwards [TauCeti.W1p.value_add_const_ae
        (TauCeti.W1p.contDiffComp ENNReal.ofNat_ne_top hcd1 hK₁ (logBump_zero hδ) (uε t))
        (Real.log δ),
      TauCeti.W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hcd1 hK₁ (logBump_zero hδ) (uε t),
      huε_bd t] with x hadd hcomp hbd
    rw [hadd, hcomp, logBump_eq_log hδ (by linarith [hbd.1]) (by linarith [hbd.2]),
      sub_add_cancel]
  · filter_upwards [TauCeti.W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hcd1 hK₁
        (logBump_zero hδ) (uε t),
      huε_bd t] with x hg hbd
    rw [TauCeti.W1p.gradient_add_const, hg,
      deriv_logBump_eq hδ (by linarith [hbd.1]) (by linarith [hbd.2])]
  · filter_upwards [(memLp_deriv_logBump_mul hδ hK₁ (TauCeti.W1p.value (uε t))
        (TauCeti.W1p.value (uε' t))).coeFn_toLp, huε_bd t] with x hcoe hbd
    rw [hcoe, deriv_logBump_eq hδ (by linarith [hbd.1]) (by linarith [hbd.2])]

end LogarithmicTestCurve

end Papers.arxiv_2407_10134

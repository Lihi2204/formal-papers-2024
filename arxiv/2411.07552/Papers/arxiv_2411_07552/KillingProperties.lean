module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renata Kallosh, Andrei Linde, "Landscape of
   Modular Cosmology", arXiv:2411.07552 (v1), https://arxiv.org/abs/2411.07552. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07552.KillingFamilies

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Metric, Potential, and Reflection Properties of New Killing Coordinate Families

Formalization of boundary behavior of the inverted fundamental domain (`MM01111.tex`, Fig. 2
caption, line 276) and Killing coordinates (`MM01111.tex`, lines 525–537), together with Summary
Bullets 1, 2, and 4 of Section 7.1 (`MM01111.tex`, lines 882–889):

1. **Metric invariance**: `pullback_killingFamilyPos_eq_killingMetric` and
   `pullback_killingFamilyNeg_eq_killingMetric`.
2. **Distinct potentials for `1 < c² + d²`**: `norm_j_im_eq_one_le`, `norm_j_I_mul_ge`,
   `killingFamilyPos_not_SL2Z_equiv`, and `alphaAttractorPotential_killingFamilyPos_ne_original`.
3. **Inversion symmetry, plateau limits, and separate reflection criterion**:
   `potential_killingFamilyPos_neg`, `alphaAttractorPotential_killingFamilyPos_neg`,
   `tendsto_alphaAttractorPotential_killingFamilyPos_pos`,
   `tendsto_alphaAttractorPotential_killingFamilyPos_neg`, and
   `potential_killingFamilyPos_neg_snd_of_half_int` / `_fst_of_half_int`.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07552

open Bundle Complex Filter Manifold ModularForm Real Set Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups

section BoundaryBehavior

/-- Under inversion `V = ModularGroup.S`, the vertical boundary lines `x = ±1 / 2` (`0 < y`)
of `ModularGroup.fd` map onto the unit circles `‖τ ± 1‖² = 1` merging to `0` as `y → ∞`. -/
theorem modularS_smul_vertical_boundary (y : ℝ) (hy : 0 < y) :
    let τp : ℍ := ⟨1 / 2 + Complex.I * y, by simp [hy]⟩
    let τm : ℍ := ⟨-(1 / 2 : ℝ) + Complex.I * y, by simp [hy]⟩
    Complex.normSq (((ModularGroup.S • τp : ℍ) : ℂ) + 1) = 1 ∧
      Complex.normSq (((ModularGroup.S • τm : ℍ) : ℂ) - 1) = 1 ∧
      (ModularGroup.S • τp).im = y / ((1 / 2 : ℝ) ^ 2 + y ^ 2) := by
  intro τp τm
  have hp : (τp : ℂ) ≠ 0 := τp.ne_zero
  have hm : (τm : ℂ) ≠ 0 := τm.ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [ModularGroup.coe_S_smul]
    have h1 : -1 / (τp : ℂ) + 1 = ((τp : ℂ) - 1) / (τp : ℂ) := by
      field_simp [hp]
      ring
    rw [h1, Complex.normSq_div]
    have hnum : Complex.normSq ((τp : ℂ) - 1) = (1 / 2 : ℝ) ^ 2 + y ^ 2 := by
      simp [τp, Complex.normSq_apply]
      ring
    have hden : Complex.normSq (τp : ℂ) = (1 / 2 : ℝ) ^ 2 + y ^ 2 := by
      simp [τp, Complex.normSq_apply]
      ring
    rw [hnum, hden, div_self (by positivity)]
  · rw [ModularGroup.coe_S_smul]
    have h1 : -1 / (τm : ℂ) - 1 = -((τm : ℂ) + 1) / (τm : ℂ) := by
      field_simp [hm]
      ring
    rw [h1, Complex.normSq_div, Complex.normSq_neg]
    have hnum : Complex.normSq ((τm : ℂ) + 1) = (1 / 2 : ℝ) ^ 2 + y ^ 2 := by
      simp [τm, Complex.normSq_apply]
      ring
    have hden : Complex.normSq (τm : ℂ) = (1 / 2 : ℝ) ^ 2 + y ^ 2 := by
      simp [τm, Complex.normSq_apply]
      ring
    rw [hnum, hden, div_self (by positivity)]
  · rw [← UpperHalfPlane.coe_im, ModularGroup.coe_S_smul, Complex.div_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im]
    have hnsq : Complex.normSq (τp : ℂ) = (1 / 2 : ℝ) ^ 2 + y ^ 2 := by
      simp [τp, Complex.normSq_apply]
      ring
    have him : (τp : ℂ).im = y := by simp [τp]
    rw [hnsq, him]
    ring

/-- The inverted vertical boundary points satisfy `Im (S • (±1/2 + i y)) → 0` as `y → +∞`. -/
theorem tendsto_modularS_smul_vertical_boundary_im :
    Filter.Tendsto
      (fun y : ℝ ↦
        if hy : 0 < y then (ModularGroup.S • (⟨1 / 2 + Complex.I * y, by simp [hy]⟩ : ℍ)).im
        else 0)
      Filter.atTop (𝓝 0) := by
  have hev :
      (fun y : ℝ ↦
        if hy : 0 < y then (ModularGroup.S • (⟨1 / 2 + Complex.I * y, by simp [hy]⟩ : ℍ)).im
        else 0) =ᶠ[Filter.atTop] fun y : ℝ ↦ y / ((1 / 2 : ℝ) ^ 2 + y ^ 2) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
    rw [dite_eq_left hy]
    exact (modularS_smul_vertical_boundary y hy).2.2
  rw [Filter.tendsto_congr' hev]
  have hrew : (fun y : ℝ ↦ y / ((1 / 2 : ℝ) ^ 2 + y ^ 2)) =ᶠ[Filter.atTop]
      fun y : ℝ ↦ (1 : ℝ) / ((1 / 2 : ℝ) ^ 2 * y⁻¹ + y) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
    field_simp [hy.ne']
  rw [Filter.tendsto_congr' hrew]
  refine tendsto_const_nhds.div_atTop ?_
  have hinv : Filter.Tendsto (fun y : ℝ ↦ (1 / 2 : ℝ) ^ 2 * y⁻¹) Filter.atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ) ^ 2)).mul tendsto_inv_atTop_zero
    simpa only [mul_zero] using h
  exact hinv.add_atTop tendsto_id

/-- Boundary asymptotics of Killing coordinates (`MM01111.tex`, lines 527–537): `Im τ → ∞` as
`φ̃ → +∞`, while `Im τ → 0` both as `φ̃ → -∞` (for fixed `|κ(α) ϑ| < π / 2`) and as
`κ(α) ϑ → ±π / 2` (for any fixed `φ̃`). -/
theorem tendsto_killing_im_boundaries (α : ℝ) (hα : 0 < α) :
    (∀ ϑ : ℝ, ∀ hϑ : |kappa α * ϑ| < Real.pi / 2,
      Filter.Tendsto
        (fun φt : ℝ ↦
          (killingDiffeo α hα ⟨(φt, ϑ), (mem_killingStrip_iff α (φt, ϑ)).mpr hϑ⟩).im)
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun φt : ℝ ↦
          (killingDiffeo α hα ⟨(φt, ϑ), (mem_killingStrip_iff α (φt, ϑ)).mpr hϑ⟩).im)
        Filter.atBot (𝓝 0)) ∧
    (∀ φt : ℝ,
      Filter.Tendsto (fun ϑ : ℝ ↦ (killingComplex α (φt, ϑ)).im)
        (𝓝 (Real.pi / (2 * kappa α))) (𝓝 0) ∧
      Filter.Tendsto (fun ϑ : ℝ ↦ (killingComplex α (φt, ϑ)).im)
        (𝓝 (-(Real.pi / (2 * kappa α)))) (𝓝 0)) := by
  refine ⟨fun ϑ hϑ ↦ ?_, fun φt ↦ ?_⟩
  · have hcos : 0 < Real.cos (kappa α * ϑ) :=
      cos_pos_of_mem_killingStrip (p := (0, ϑ)) ((mem_killingStrip_iff α _).mpr hϑ)
    have him : (fun φt : ℝ ↦
        (killingDiffeo α hα ⟨(φt, ϑ), (mem_killingStrip_iff α (φt, ϑ)).mpr hϑ⟩).im) =
        fun φt : ℝ ↦ Real.exp (kappa α * φt) * Real.cos (kappa α * ϑ) :=
      funext fun φt ↦ killingDiffeo_im α hα _
    rw [him]
    refine ⟨(Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (kappa_pos hα))).atTop_mul_const hcos, ?_⟩
    have h0 := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot (kappa_pos hα))).mul_const (Real.cos (kappa α * ϑ))
    rw [zero_mul] at h0
    exact h0
  · have him : (fun ϑ : ℝ ↦ (killingComplex α (φt, ϑ)).im) =
        fun ϑ : ℝ ↦ Real.exp (kappa α * φt) * Real.cos (kappa α * ϑ) := by
      ext ϑ
      rw [killingComplex_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [him]
    have hcont : Continuous fun ϑ : ℝ ↦ Real.exp (kappa α * φt) * Real.cos (kappa α * ϑ) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hk : kappa α ≠ 0 := kappa_ne_zero hα
    refine ⟨?_, ?_⟩
    · have hp := hcont.tendsto (Real.pi / (2 * kappa α))
      rw [show kappa α * (Real.pi / (2 * kappa α)) = Real.pi / 2 by field_simp [hk],
        Real.cos_pi_div_two, mul_zero] at hp
      exact hp
    · have hm := hcont.tendsto (-(Real.pi / (2 * kappa α)))
      rw [show kappa α * (-(Real.pi / (2 * kappa α))) = -(Real.pi / 2) by field_simp [hk],
        Real.cos_neg, Real.cos_pi_div_two, mul_zero] at hm
      exact hm

end BoundaryBehavior

section SummaryBulletOne

private theorem pullback_killingFamily_eq_aux (α : ℝ) (hα : 0 < α)
    (Φ : ↥(killingStrip α) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℂ)⟯ ℍ)
    (M : SL(2, ℝ)) (hΦ : ∀ p, Φ p = M • killingDiffeo α hα p)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (∞ + 1) Φ)
    (hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) Φ p)) :
    (cosmoMetric α hα).pullback Φ hf hinj = killingMetric α hα := by
  apply Bundle.ContMDiffRiemannianMetric.ext
  intro p v w
  let gΦ := sl2R_riemannianIsometry M
  have hcomp : ⇑Φ = ⇑gΦ ∘ ⇑(killingDiffeo α hα) := by
    funext q
    simp only [Function.comp_apply, gΦ, sl2R_riemannianIsometry_apply, hΦ q]
  have hmd_kd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (killingDiffeo α hα) p :=
    (killingDiffeo α hα).mdifferentiable (by simp) p
  have hmd_g : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) gΦ (killingDiffeo α hα p) :=
    gΦ.mdifferentiableAt (killingDiffeo α hα p)
  have hmf : ∀ u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p,
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) Φ p u =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) gΦ (killingDiffeo α hα p)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (killingDiffeo α hα) p u) := fun u ↦ by
    rw [hcomp, mfderiv_comp_apply p hmd_g hmd_kd u]
  have hpt : M • killingDiffeo α hα p = gΦ (killingDiffeo α hα p) := by
    simp only [gΦ, sl2R_riemannianIsometry_apply]
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner, killingMetric_def,
    Bundle.ContMDiffRiemannianMetric.pullback_inner, hmf v, hmf w, hΦ p, hpt]
  exact cosmoMetric_inner_riemannianIsometry α hα gΦ (killingDiffeo α hα p)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (killingDiffeo α hα) p v)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (killingDiffeo α hα) p w)

/-- **Summary Bullet 1 (Pos)**: pulling back `cosmoMetric α hα` along `killingFamilyPos` recovers
the exact Killing kinetic metric `killingMetric α hα`. -/
theorem pullback_killingFamilyPos_eq_killingMetric (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α) :
    (cosmoMetric α hα).pullback (killingFamilyPos g α hα)
        (by simpa using (killingFamilyPos g α hα).contMDiff)
        (fun p ↦ ((killingFamilyPos g α hα).isInvertible_mfderiv (by simp)).injective) =
      killingMetric α hα :=
  pullback_killingFamily_eq_aux α hα (killingFamilyPos g α hα) (restrictedUpperMatrix g)
    (killingFamilyPos_apply g α hα) _ _

/-- **Summary Bullet 1 (Neg)**: pulling back `cosmoMetric α hα` along `killingFamilyNeg` recovers
the exact Killing kinetic metric `killingMetric α hα`. -/
theorem pullback_killingFamilyNeg_eq_killingMetric (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α) :
    (cosmoMetric α hα).pullback (killingFamilyNeg g α hα)
        (by simpa using (killingFamilyNeg g α hα).contMDiff)
        (fun p ↦ ((killingFamilyNeg g α hα).isInvertible_mfderiv (by simp)).injective) =
      killingMetric α hα :=
  pullback_killingFamily_eq_aux α hα (killingFamilyNeg g α hα)
    (restrictedUpperMatrix g * (ModularGroup.S : SL(2, ℝ)))
    (fun p ↦ by rw [killingFamilyNeg_apply, mul_smul]; rfl) _ _

end SummaryBulletOne

section SummaryBulletTwo

private theorem norm_cexp_two_pi_I_smul (z : ℍ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))‖ = Real.exp (-2 * Real.pi * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im]
  ring

private theorem summable_sigma3_mul_exp (y : ℝ) (hy : 0 < y) :
    Summable fun n : ℕ ↦ (ArithmeticFunction.sigma 3 n : ℝ) * Real.exp (-2 * Real.pi * y) ^ n := by
  let r : ℝ := Real.exp (-2 * Real.pi * y)
  have hr_pos : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr_pos, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have hnorm : Summable fun n : ℕ ↦ ‖(n : ℝ) ^ 4 * r ^ n‖ :=
    summable_norm_pow_mul_geometric_of_norm_lt_one 4 hr_lt
  have hle : ∀ n : ℕ, 0 ≤ (ArithmeticFunction.sigma 3 n : ℝ) * r ^ n ∧
      (ArithmeticFunction.sigma 3 n : ℝ) * r ^ n ≤ ‖(n : ℝ) ^ 4 * r ^ n‖ := by
    intro n
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_pos _), ?_⟩
    have hσ : (ArithmeticFunction.sigma 3 n : ℝ) ≤ (n : ℝ) ^ 4 := by
      exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 3 n
    have hnonneg : 0 ≤ (n : ℝ) ^ 4 * r ^ n := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right hσ (pow_nonneg hr_pos _)
  exact Summable.of_nonneg_of_le (fun n ↦ (hle n).1) (fun n ↦ (hle n).2) hnorm

private theorem norm_tsum_pnat_le_tsum_norm {a : ℕ+ → ℂ} {b : ℕ+ → ℝ}
    (ha : Summable a) (hb : Summable b) (hle : ∀ n : ℕ+, ‖a n‖ ≤ b n) :
    ‖∑' n : ℕ+, a n‖ ≤ ∑' n : ℕ+, b n := by
  have ha_nat : Summable fun n : ℕ ↦ a ⟨n + 1, Nat.succ_pos n⟩ :=
    ha.comp_injective Equiv.pnatEquivNat.symm.injective
  have hb_nat : Summable fun n : ℕ ↦ b ⟨n + 1, Nat.succ_pos n⟩ :=
    hb.comp_injective Equiv.pnatEquivNat.symm.injective
  have hnorm_nat : Summable fun n : ℕ ↦ ‖a ⟨n + 1, Nat.succ_pos n⟩‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hle _) hb_nat
  have htsum_a : ∑' n : ℕ+, a n = ∑' n : ℕ, a ⟨n + 1, Nat.succ_pos n⟩ :=
    (Equiv.pnatEquivNat.symm.tsum_eq a).symm
  have htsum_b : ∑' n : ℕ+, b n = ∑' n : ℕ, b ⟨n + 1, Nat.succ_pos n⟩ :=
    (Equiv.pnatEquivNat.symm.tsum_eq b).symm
  rw [htsum_a, htsum_b]
  calc
    ‖∑' n : ℕ, a ⟨n + 1, Nat.succ_pos n⟩‖ ≤ ∑' n : ℕ, ‖a ⟨n + 1, Nat.succ_pos n⟩‖ :=
      norm_tsum_le_tsum_norm hnorm_nat
    _ ≤ ∑' n : ℕ, b ⟨n + 1, Nat.succ_pos n⟩ :=
      Summable.tsum_le_tsum (fun n ↦ hle _) hnorm_nat hb_nat

private theorem norm_E4_im_eq_one_le (x : ℝ) :
    ‖ModularForm.E₄ ⟨⟨x, 1⟩, one_pos⟩‖ ≤ ‖ModularForm.E₄ UpperHalfPlane.I‖ := by
  let τ : ℍ := ⟨⟨x, 1⟩, one_pos⟩
  have hqτ := EisensteinSeries.q_expansion_bernoulli (by norm_num : 3 ≤ 4) (by decide : Even 4) τ
  have hqI := EisensteinSeries.q_expansion_bernoulli (by norm_num : 3 ≤ 4) (by decide : Even 4)
    UpperHalfPlane.I
  change ModularForm.E₄ τ = _ at hqτ
  change ModularForm.E₄ UpperHalfPlane.I = _ at hqI
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  let f : ℕ+ → ℝ := fun n ↦ (ArithmeticFunction.sigma 3 n : ℝ) * Real.exp (-2 * Real.pi) ^ (n : ℕ)
  have hf_sum_nat : Summable fun n : ℕ ↦ (ArithmeticFunction.sigma 3 n : ℝ) *
      Real.exp (-2 * Real.pi) ^ n := by
    simpa [mul_one] using summable_sigma3_mul_exp 1 one_pos
  have hf_sum : Summable f := hf_sum_nat.comp_injective PNat.coe_injective
  have ha_sum_nat : Summable fun n : ℕ ↦ (ArithmeticFunction.sigma 3 n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ n := by
    simpa using EisensteinSeries.summable_sigma_mul_cexp_pow (k := 4) (by norm_num) τ
  have ha_sum : Summable fun n : ℕ+ ↦ (ArithmeticFunction.sigma 3 n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℤ) := by
    have hcomp := ha_sum_nat.comp_injective PNat.coe_injective
    refine hcomp.congr fun n ↦ ?_
    simp [zpow_natCast]
  have hnorm_le : ‖∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℤ)‖ ≤ ∑' n : ℕ+, f n := by
    refine norm_tsum_pnat_le_tsum_norm ha_sum hf_sum fun n ↦ ?_
    rw [norm_mul, Complex.norm_natCast, zpow_natCast, norm_pow, norm_cexp_two_pi_I_smul τ]
    have him : τ.im = 1 := rfl
    rw [him, mul_one]
  have hE4_I : ModularForm.E₄ UpperHalfPlane.I = ((1 + 240 * ∑' n : ℕ+, f n : ℝ) : ℂ) := by
    have hcexp : Complex.exp (2 * Real.pi * Complex.I * UpperHalfPlane.I) =
        ((Real.exp (-2 * Real.pi) : ℝ) : ℂ) := by
      have harg : (2 : ℂ) * Real.pi * Complex.I * UpperHalfPlane.I =
          ((-2 * Real.pi : ℝ) : ℂ) := by
        rw [UpperHalfPlane.coe_I, mul_assoc (2 * (Real.pi : ℂ)), Complex.I_mul_I]
        push_cast; ring
      rw [harg, ← Complex.ofReal_exp]
    have hc : (fun n : ℕ+ ↦ (ArithmeticFunction.sigma (4 - 1) n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * UpperHalfPlane.I) ^ (n : ℤ)) =
        fun n : ℕ+ ↦ ((f n : ℝ) : ℂ) := by
      ext n; rw [hcexp, zpow_natCast]
      simp only [f, Complex.ofReal_mul, Complex.ofReal_pow]; norm_cast
    rw [hqI, hc, ← Complex.ofReal_tsum f]
    push_cast [hb4]; ring
  have htsum_nonneg : 0 ≤ ∑' n : ℕ+, f n :=
    tsum_nonneg fun n : ℕ+ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_pos _).le (n : ℕ))
  have hnonneg : 0 ≤ 1 + 240 * ∑' n : ℕ+, f n := by linarith
  have hE4_τ : ModularForm.E₄ τ = 1 + 240 * ∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℤ) := by
    rw [hqτ]; push_cast [hb4]; ring
  calc
    ‖ModularForm.E₄ τ‖ ≤ 1 + 240 * ‖∑' n : ℕ+, (ArithmeticFunction.sigma 3 n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℤ)‖ := by
      rw [hE4_τ]
      calc
        ‖(1 : ℂ) + 240 * ∑' n : ℕ+, _‖ ≤ ‖(1 : ℂ)‖ + ‖(240 : ℂ) * ∑' n : ℕ+, _‖ :=
          norm_add_le _ _
        _ = 1 + 240 * ‖∑' n : ℕ+, _‖ := by rw [norm_one, norm_mul]; norm_num
    _ ≤ 1 + 240 * ∑' n : ℕ+, f n := by linarith
    _ = ‖((1 + 240 * ∑' n : ℕ+, f n : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
    _ = ‖ModularForm.E₄ UpperHalfPlane.I‖ := by rw [← hE4_I]

private theorem norm_discriminant_I_le_im_eq_one (x : ℝ) :
    ‖ModularForm.discriminant UpperHalfPlane.I‖ ≤
      ‖ModularForm.discriminant ⟨⟨x, 1⟩, one_pos⟩‖ := by
  let τ : ℍ := ⟨⟨x, 1⟩, one_pos⟩
  rw [ModularForm.discriminant_eq_q_prod, ModularForm.discriminant_eq_q_prod, norm_mul, norm_mul]
  have hqτ : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ = Real.exp (-2 * Real.pi) := by
    rw [Function.Periodic.norm_qParam]
    congr 1; simp [τ]
  have hqI : ‖Function.Periodic.qParam 1 (UpperHalfPlane.I : ℂ)‖ = Real.exp (-2 * Real.pi) := by
    rw [Function.Periodic.norm_qParam]
    congr 1; simp
  rw [hqτ, hqI]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hmτ : Multipliable fun n : ℕ ↦ (1 - ModularForm.eta_q n (τ : ℂ)) ^ 24 :=
    (ModularForm.multipliable_one_sub_pow
      (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ)).pow 24
  have hmI : Multipliable fun n : ℕ ↦ (1 - ModularForm.eta_q n (UpperHalfPlane.I : ℂ)) ^ 24 :=
    (ModularForm.multipliable_one_sub_pow
      (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 UpperHalfPlane.I)).pow 24
  have hI_tend : Filter.Tendsto
      (fun N : ℕ ↦ ‖∏ n ∈ Finset.range N, (1 - ModularForm.eta_q n (UpperHalfPlane.I : ℂ)) ^ 24‖)
      Filter.atTop (𝓝 ‖∏' n : ℕ, (1 - ModularForm.eta_q n (UpperHalfPlane.I : ℂ)) ^ 24‖) :=
    (continuous_norm.tendsto _).comp hmI.hasProd.tendsto_prod_nat
  have hτ_tend : Filter.Tendsto
      (fun N : ℕ ↦ ‖∏ n ∈ Finset.range N, (1 - ModularForm.eta_q n (τ : ℂ)) ^ 24‖)
      Filter.atTop (𝓝 ‖∏' n : ℕ, (1 - ModularForm.eta_q n (τ : ℂ)) ^ 24‖) :=
    (continuous_norm.tendsto _).comp hmτ.hasProd.tendsto_prod_nat
  have hterm : ∀ n : ℕ, ‖(1 - ModularForm.eta_q n (UpperHalfPlane.I : ℂ)) ^ 24‖ ≤
      ‖(1 - ModularForm.eta_q n (τ : ℂ)) ^ 24‖ := by
    intro n
    rw [norm_pow, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 24
    have hq1 : Function.Periodic.qParam 1 (UpperHalfPlane.I : ℂ) =
        ((Real.exp (-2 * Real.pi) : ℝ) : ℂ) := by
      rw [Function.Periodic.qParam, UpperHalfPlane.coe_I, Complex.ofReal_one, div_one]
      have harg : (2 : ℂ) * Real.pi * Complex.I * Complex.I = ((-2 * Real.pi : ℝ) : ℂ) := by
        rw [mul_assoc (2 * (Real.pi : ℂ)), Complex.I_mul_I]; push_cast; ring
      rw [harg, ← Complex.ofReal_exp]
    have hr_nonneg : 0 ≤ 1 - Real.exp (-2 * Real.pi) ^ (n + 1) := by
      have hexp_lt : Real.exp (-2 * Real.pi) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
      linarith [pow_le_one₀ (Real.exp_pos _).le hexp_lt.le (n := n + 1)]
    have hI_n : ‖1 - ModularForm.eta_q n (UpperHalfPlane.I : ℂ)‖ =
        1 - Real.exp (-2 * Real.pi) ^ (n + 1) := by
      simp only [ModularForm.eta_q, hq1]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg hr_nonneg]
    have hη_norm : ‖ModularForm.eta_q n (τ : ℂ)‖ = Real.exp (-2 * Real.pi) ^ (n + 1) := by
      rw [ModularForm.eta_q, norm_pow, hqτ]
    have htri : (1 : ℝ) ≤ ‖1 - ModularForm.eta_q n (τ : ℂ)‖ + ‖ModularForm.eta_q n (τ : ℂ)‖ := by
      calc
        (1 : ℝ) = ‖(1 - ModularForm.eta_q n (τ : ℂ)) + ModularForm.eta_q n (τ : ℂ)‖ := by simp
        _ ≤ ‖1 - ModularForm.eta_q n (τ : ℂ)‖ + ‖ModularForm.eta_q n (τ : ℂ)‖ := norm_add_le _ _
    linarith [hI_n, hη_norm, htri]
  refine le_of_tendsto_of_tendsto hI_tend hτ_tend (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  rw [norm_prod, norm_prod]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (hterm n) (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Upper bound on `|j(τ)|` along the horizontal line `Im τ = 1`: `‖j(x + i)‖ ≤ 1728`. -/
theorem norm_j_im_eq_one_le (x : ℝ) :
    ‖TauCeti.ModularForm.j ⟨⟨x, 1⟩, one_pos⟩‖ ≤ 1728 := by
  let τ : ℍ := ⟨⟨x, 1⟩, one_pos⟩
  have hjτ : ‖TauCeti.ModularForm.j τ‖ =
      ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ := by
    rw [TauCeti.ModularForm.j_apply, norm_div, norm_pow]
  have hjI : ‖TauCeti.ModularForm.j UpperHalfPlane.I‖ =
      ‖ModularForm.E₄ UpperHalfPlane.I‖ ^ 3 / ‖ModularForm.discriminant UpperHalfPlane.I‖ := by
    rw [TauCeti.ModularForm.j_apply, norm_div, norm_pow]
  have h1728 : ‖TauCeti.ModularForm.j UpperHalfPlane.I‖ = 1728 := by
    rw [TauCeti.ModularForm.j_I]; norm_num
  have hE4 := norm_E4_im_eq_one_le x
  have hΔ := norm_discriminant_I_le_im_eq_one x
  have hΔI_pos : 0 < ‖ModularForm.discriminant UpperHalfPlane.I‖ :=
    norm_pos_iff.mpr (ModularForm.discriminant_ne_zero _)
  have hΔτ_pos : 0 < ‖ModularForm.discriminant τ‖ :=
    norm_pos_iff.mpr (ModularForm.discriminant_ne_zero _)
  rw [hjτ, ← h1728, hjI]
  calc
    ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖
      ≤ ‖ModularForm.E₄ UpperHalfPlane.I‖ ^ 3 / ‖ModularForm.discriminant τ‖ :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hE4 3) hΔτ_pos.le
    _ ≤ ‖ModularForm.E₄ UpperHalfPlane.I‖ ^ 3 / ‖ModularForm.discriminant UpperHalfPlane.I‖ :=
        div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) 3) hΔI_pos hΔ

/-- Lower bound on `|j(i m)|` for integers `m ≥ 2`: `1728 < ‖j(i m)‖`. -/
theorem norm_j_I_mul_ge (m : ℕ) (hm : 2 ≤ m) :
    1728 < ‖TauCeti.ModularForm.j ⟨⟨0, m⟩, by positivity⟩‖ := by
  let z : ℍ := ⟨⟨0, m⟩, by positivity⟩
  have hm_pos : (0 : ℝ) < m := by positivity
  have hq := EisensteinSeries.q_expansion_bernoulli (by norm_num : 3 ≤ 4) (by decide : Even 4) z
  change ModularForm.E₄ z = _ at hq
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  let f : ℕ+ → ℝ := fun n ↦
    (ArithmeticFunction.sigma 3 n : ℝ) * Real.exp (-2 * Real.pi * m) ^ (n : ℕ)
  have hcexp : Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) =
      ((Real.exp (-2 * Real.pi * m) : ℝ) : ℂ) := by
    have harg : (2 : ℂ) * Real.pi * Complex.I * (z : ℂ) = ((-2 * Real.pi * m : ℝ) : ℂ) := by
      have hz : (z : ℂ) = Complex.I * m := by apply Complex.ext <;> simp [z]
      rw [hz, mul_assoc (2 * (Real.pi : ℂ)), ← mul_assoc Complex.I, Complex.I_mul_I]
      push_cast; ring
    rw [harg, ← Complex.ofReal_exp]
  have hc : (fun n : ℕ+ ↦ (ArithmeticFunction.sigma (4 - 1) n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) ^ (n : ℤ)) =
      fun n : ℕ+ ↦ ((f n : ℝ) : ℂ) := by
    ext n; rw [hcexp, zpow_natCast]
    simp only [f, Complex.ofReal_mul, Complex.ofReal_pow]; norm_cast
  have hE4_eq : ModularForm.E₄ z = ((1 + 240 * ∑' n : ℕ+, f n : ℝ) : ℂ) := by
    rw [hq, hc, ← Complex.ofReal_tsum f]; push_cast [hb4]; ring
  have hE4_ge : 1 ≤ ‖ModularForm.E₄ z‖ := by
    have hnonneg : 0 ≤ ∑' n : ℕ+, f n :=
      tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.exp_pos _).le (n : ℕ))
    rw [hE4_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hmΔ : Multipliable fun n : ℕ ↦ (1 - ModularForm.eta_q n (z : ℂ)) ^ 24 :=
    (ModularForm.multipliable_one_sub_pow
      (by simpa using UpperHalfPlane.norm_qParam_lt_one 1 z)).pow 24
  have hΔ_le : ‖ModularForm.discriminant z‖ ≤ Real.exp (-4 * Real.pi) := by
    rw [ModularForm.discriminant_eq_q_prod, norm_mul]
    have hq_norm : ‖Function.Periodic.qParam 1 (z : ℂ)‖ = Real.exp (-2 * Real.pi * m) := by
      rw [Function.Periodic.norm_qParam]
      congr 1; simp [z]
    have hq_le : Real.exp (-2 * Real.pi * m) ≤ Real.exp (-4 * Real.pi) := by
      apply Real.exp_le_exp.mpr
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [Real.pi_pos]
    have htprod_le : ‖∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24‖ ≤ 1 := by
      have htend : Filter.Tendsto
          (fun N : ℕ ↦ ‖∏ n ∈ Finset.range N, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24‖)
          Filter.atTop (𝓝 ‖∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24‖) :=
        (continuous_norm.tendsto _).comp hmΔ.hasProd.tendsto_prod_nat
      have hterm : ∀ n : ℕ, ‖(1 - ModularForm.eta_q n (z : ℂ)) ^ 24‖ ≤ 1 := by
        intro n
        rw [norm_pow]
        refine pow_le_one₀ (norm_nonneg _) ?_
        have hq_elt : ModularForm.eta_q n (z : ℂ) =
            ((Real.exp (-2 * Real.pi * m) ^ (n + 1) : ℝ) : ℂ) := by
          have hqz : Function.Periodic.qParam 1 (z : ℂ) =
              ((Real.exp (-2 * Real.pi * m) : ℝ) : ℂ) := by
            rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, hcexp]
          simp [ModularForm.eta_q, hqz]
        rw [hq_elt, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
        have hpow_pos : 0 < Real.exp (-2 * Real.pi * m) ^ (n + 1) := pow_pos (Real.exp_pos _) _
        have hpow_lt : Real.exp (-2 * Real.pi * m) ^ (n + 1) < 1 :=
          pow_lt_one₀ (Real.exp_pos _).le
            (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hm_pos]))
            (Nat.succ_ne_zero n)
        rw [Real.norm_of_nonneg (by linarith)]
        linarith
      refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
      rw [norm_prod]
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ]
        simpa only [mul_one] using mul_le_mul ih (hterm n) (norm_nonneg _) zero_le_one
    rw [hq_norm]
    calc
      Real.exp (-2 * Real.pi * m) * ‖∏' n : ℕ, (1 - ModularForm.eta_q n (z : ℂ)) ^ 24‖
        ≤ Real.exp (-2 * Real.pi * m) * 1 :=
          mul_le_mul_of_nonneg_left htprod_le (Real.exp_pos _).le
      _ ≤ Real.exp (-4 * Real.pi) := by rw [mul_one]; exact hq_le
  have hexp_big : (1728 : ℝ) < Real.exp (4 * Real.pi) := by
    have he1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have he12 : (4096 : ℝ) < Real.exp (12 : ℝ) := by
      have h12 : Real.exp (12 : ℝ) = (Real.exp 1) ^ 12 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h12]
      calc
        (4096 : ℝ) = 2 ^ 12 := by norm_num
        _ < (Real.exp 1) ^ 12 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have h4pi : (12 : ℝ) < 4 * Real.pi := by linarith [Real.pi_gt_three]
    linarith [Real.exp_lt_exp.mpr h4pi]
  have hΔ_pos : 0 < ‖ModularForm.discriminant z‖ :=
    norm_pos_iff.mpr (ModularForm.discriminant_ne_zero z)
  rw [TauCeti.ModularForm.j_apply, norm_div, norm_pow]
  calc
    (1728 : ℝ) < Real.exp (4 * Real.pi) := hexp_big
    _ = 1 / Real.exp (-4 * Real.pi) := by
        rw [show (-4 : ℝ) * Real.pi = -(4 * Real.pi) by ring, Real.exp_neg, one_div, inv_inv]
    _ ≤ 1 / ‖ModularForm.discriminant z‖ :=
        div_le_div_of_nonneg_left zero_le_one hΔ_pos hΔ_le
    _ ≤ ‖ModularForm.E₄ z‖ ^ 3 / ‖ModularForm.discriminant z‖ :=
        div_le_div_of_nonneg_right (one_le_pow₀ hE4_ge) hΔ_pos.le

/-- **Summary Bullet 2 (Non-equivalence under `SL(2, ℤ)`)**: whenever `1 < c² + d²`, the
new Killing chart `killingFamilyPos g α hα` is not `SL(2, ℤ)`-equivalent to the original Killing
chart `killingDiffeo α hα`. -/
theorem killingFamilyPos_not_SL2Z_equiv (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α)
    (hg : (1 : ℤ) < g 1 0 ^ 2 + g 1 1 ^ 2) :
    let p₀ : ↥(killingStrip α) :=
      ⟨(Real.log (bottomSqSum g) / kappa α, 0),
        (mem_killingStrip_iff α _).mpr (by simp [Real.pi_pos])⟩
    ¬ ∃ γ : SL(2, ℤ), γ • killingDiffeo α hα p₀ = killingFamilyPos g α hα p₀ := by
  intro p₀ ⟨γ, hγ⟩
  have hm : 2 ≤ (g 1 0 ^ 2 + g 1 1 ^ 2).natAbs := by omega
  have hcast : ((g 1 0 ^ 2 + g 1 1 ^ 2).natAbs : ℝ) = bottomSqSum g := by
    have hpos : 0 ≤ g 1 0 ^ 2 + g 1 1 ^ 2 := by positivity
    rw [bottomSqSum_apply, ← Int.cast_natCast, Int.natAbs_of_nonneg hpos]
    push_cast; rfl
  have hkd : killingDiffeo α hα p₀ = ⟨⟨0, ((g 1 0 ^ 2 + g 1 1 ^ 2).natAbs : ℝ)⟩,
      by positivity⟩ := by
    apply UpperHalfPlane.ext
    have hre : (killingDiffeo α hα p₀).re = 0 := by simp [p₀]
    have him : (killingDiffeo α hα p₀).im = bottomSqSum g := by
      simp only [p₀, killingDiffeo_im, mul_zero, Real.cos_zero, mul_one]
      rw [mul_div_cancel₀ _ (kappa_ne_zero hα), Real.exp_log (bottomSqSum_pos g)]
    apply Complex.ext
    · rw [UpperHalfPlane.coe_re, hre]
    · rw [UpperHalfPlane.coe_im, him, ← hcast]
  have hkf : killingFamilyPos g α hα p₀ = ⟨⟨crossDot g / bottomSqSum g, 1⟩, one_pos⟩ := by
    apply UpperHalfPlane.ext
    have hre : (killingFamilyPos g α hα p₀).re = crossDot g / bottomSqSum g := by
      rw [killingFamilyPos_re]; simp [p₀]
    have him : (killingFamilyPos g α hα p₀).im = 1 := by
      rw [killingFamilyPos_im]
      simp only [p₀, mul_zero, Real.cos_zero, mul_one]
      rw [mul_div_cancel₀ _ (kappa_ne_zero hα), Real.exp_log (bottomSqSum_pos g),
        div_self (bottomSqSum_ne_zero g)]
    apply Complex.ext
    · rw [UpperHalfPlane.coe_re, hre]
    · rw [UpperHalfPlane.coe_im, him]
  have hj1 : 1728 < ‖TauCeti.ModularForm.j (killingDiffeo α hα p₀)‖ := by
    rw [hkd]; exact norm_j_I_mul_ge _ hm
  have hj2 : ‖TauCeti.ModularForm.j (killingFamilyPos g α hα p₀)‖ ≤ 1728 := by
    rw [hkf]; exact norm_j_im_eq_one_le _
  have hjeq : TauCeti.ModularForm.j (killingDiffeo α hα p₀) =
      TauCeti.ModularForm.j (killingFamilyPos g α hα p₀) := by
    rw [← hγ, TauCeti.ModularForm.j_smul_SL2Z]
  linarith [congrArg norm hjeq]

/-- **Summary Bullet 2 (Distinct Potentials)**: for every `V₀ > 0`, `α > 0`, and `g : SL(2, ℤ)`
with `1 < c² + d²`, the potential in the new Killing coordinate chart genuinely differs from the
potential in the original Killing coordinate chart. -/
theorem alphaAttractorPotential_killingFamilyPos_ne_original (V₀ α : ℝ) (hV₀ : 0 < V₀)
    (hα : 0 < α) (g : SL(2, ℤ)) (hg : (1 : ℤ) < g 1 0 ^ 2 + g 1 1 ^ 2) :
    let p₀ : ↥(killingStrip α) :=
      ⟨(Real.log (bottomSqSum g) / kappa α, 0),
        (mem_killingStrip_iff α _).mpr (by simp [Real.pi_pos])⟩
    alphaAttractorPotential V₀ (killingFamilyPos g α hα p₀) <
      alphaAttractorPotential V₀ (killingDiffeo α hα p₀) := by
  intro p₀
  have hm : 2 ≤ (g 1 0 ^ 2 + g 1 1 ^ 2).natAbs := by omega
  have hcast : ((g 1 0 ^ 2 + g 1 1 ^ 2).natAbs : ℝ) = bottomSqSum g := by
    have hpos : 0 ≤ g 1 0 ^ 2 + g 1 1 ^ 2 := by positivity
    rw [bottomSqSum_apply, ← Int.cast_natCast, Int.natAbs_of_nonneg hpos]
    push_cast; rfl
  have hkd : killingDiffeo α hα p₀ = ⟨⟨0, ((g 1 0 ^ 2 + g 1 1 ^ 2).natAbs : ℝ)⟩,
      by positivity⟩ := by
    apply UpperHalfPlane.ext
    have hre : (killingDiffeo α hα p₀).re = 0 := by simp [p₀]
    have him : (killingDiffeo α hα p₀).im = bottomSqSum g := by
      simp only [p₀, killingDiffeo_im, mul_zero, Real.cos_zero, mul_one]
      rw [mul_div_cancel₀ _ (kappa_ne_zero hα), Real.exp_log (bottomSqSum_pos g)]
    apply Complex.ext
    · rw [UpperHalfPlane.coe_re, hre]
    · rw [UpperHalfPlane.coe_im, him, ← hcast]
  have hkf : killingFamilyPos g α hα p₀ = ⟨⟨crossDot g / bottomSqSum g, 1⟩, one_pos⟩ := by
    apply UpperHalfPlane.ext
    have hre : (killingFamilyPos g α hα p₀).re = crossDot g / bottomSqSum g := by
      rw [killingFamilyPos_re]; simp [p₀]
    have him : (killingFamilyPos g α hα p₀).im = 1 := by
      rw [killingFamilyPos_im]
      simp only [p₀, mul_zero, Real.cos_zero, mul_one]
      rw [mul_div_cancel₀ _ (kappa_ne_zero hα), Real.exp_log (bottomSqSum_pos g),
        div_self (bottomSqSum_ne_zero g)]
    apply Complex.ext
    · rw [UpperHalfPlane.coe_re, hre]
    · rw [UpperHalfPlane.coe_im, him]
  have hj1 : ‖TauCeti.ModularForm.j (killingFamilyPos g α hα p₀)‖ ≤ 1728 := by
    rw [hkf]; exact norm_j_im_eq_one_le _
  have hj2 : 1728 < ‖TauCeti.ModularForm.j (killingDiffeo α hα p₀)‖ := by
    rw [hkd]; exact norm_j_I_mul_ge _ hm
  have hnsq : Complex.normSq (TauCeti.ModularForm.j (killingFamilyPos g α hα p₀)) <
      Complex.normSq (TauCeti.ModularForm.j (killingDiffeo α hα p₀)) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact sq_lt_sq' (by linarith [norm_nonneg (TauCeti.ModularForm.j (killingFamilyPos g α hα p₀))])
      (lt_of_le_of_lt hj1 hj2)
  have hlog_pos1 : 0 < Real.log (Complex.normSq (TauCeti.ModularForm.j
      (killingFamilyPos g α hα p₀)) + jISq) :=
    log_normSq_j_add_jISq_pos _
  have hlog_lt : Real.log (Complex.normSq (TauCeti.ModularForm.j
        (killingFamilyPos g α hα p₀)) + jISq) <
      Real.log (Complex.normSq (TauCeti.ModularForm.j (killingDiffeo α hα p₀)) + jISq) :=
    Real.log_lt_log (by linarith [jISq_eq, Complex.normSq_nonneg (TauCeti.ModularForm.j
      (killingFamilyPos g α hα p₀))]) (by linarith)
  have hdiv : Real.log jISq / Real.log (Complex.normSq (TauCeti.ModularForm.j
        (killingDiffeo α hα p₀)) + jISq) <
      Real.log jISq / Real.log (Complex.normSq (TauCeti.ModularForm.j
        (killingFamilyPos g α hα p₀)) + jISq) :=
    div_lt_div_of_pos_left log_jISq_pos hlog_pos1 hlog_lt
  rw [alphaAttractorPotential_apply, alphaAttractorPotential_apply]
  exact mul_lt_mul_of_pos_left (by linarith) hV₀

end SummaryBulletTwo

section SummaryBulletFour

/-- **Summary Bullet 4 (`Φ ↦ -Φ` Symmetry)**: every `SL(2, ℤ)`-invariant potential `V` is
symmetric under `(φ̃, ϑ) ↦ (-φ̃, -ϑ)` in `killingFamilyPos`. -/
theorem potential_killingFamilyPos_neg (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α) (V : ℍ → ℝ)
    (hinv : ∀ γ : SL(2, ℤ), ∀ τ : ℍ, V (γ • τ) = V τ) (p : ↥(killingStrip α)) :
    V (killingFamilyPos g α hα ⟨(-p.1.1, -p.1.2), neg_mem_killingStrip p.2⟩) =
      V (killingFamilyPos g α hα p) := by
  rw [killingFamilyPos_neg_eq_smul, hinv]

/-- The `j`-attractor potential `alphaAttractorPotential V₀` is invariant under `Φ ↦ -Φ` in
every chart `killingFamilyPos g α hα`. -/
theorem alphaAttractorPotential_killingFamilyPos_neg (g : SL(2, ℤ)) (V₀ α : ℝ) (hα : 0 < α)
    (p : ↥(killingStrip α)) :
    alphaAttractorPotential V₀
        (killingFamilyPos g α hα ⟨(-p.1.1, -p.1.2), neg_mem_killingStrip p.2⟩) =
      alphaAttractorPotential V₀ (killingFamilyPos g α hα p) :=
  potential_killingFamilyPos_neg g α hα (alphaAttractorPotential V₀)
    (alphaAttractorPotential_smul_SL2Z V₀) p

/-- Upper plateau limit `φ̃ → +∞` in the chart `killingFamilyPos`. -/
theorem tendsto_alphaAttractorPotential_killingFamilyPos_pos (g : SL(2, ℤ)) (V₀ α : ℝ)
    (hα : 0 < α) (ϑ : ℝ) (hϑ : |kappa α * ϑ| < Real.pi / 2) :
    Filter.Tendsto
      (fun φt : ℝ ↦ alphaAttractorPotential V₀
        (killingFamilyPos g α hα ⟨(φt, ϑ), (mem_killingStrip_iff α (φt, ϑ)).mpr hϑ⟩))
      Filter.atTop (𝓝 V₀) := by
  refine (tendsto_alphaAttractorPotential_atImInfty V₀).comp ?_
  rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
  have hcos : 0 < Real.cos (kappa α * ϑ) / bottomSqSum g :=
    div_pos (cos_pos_of_mem_killingStrip (p := (0, ϑ)) ((mem_killingStrip_iff α (0, ϑ)).mpr hϑ))
      (bottomSqSum_pos g)
  have him : (UpperHalfPlane.im ∘ fun φt : ℝ ↦
      killingFamilyPos g α hα ⟨(φt, ϑ), (mem_killingStrip_iff α (φt, ϑ)).mpr hϑ⟩) =
      fun φt : ℝ ↦ Real.exp (kappa α * φt) * (Real.cos (kappa α * ϑ) / bottomSqSum g) := by
    ext φt
    rw [Function.comp_apply, killingFamilyPos_im]
    ring
  rw [him]
  exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (kappa_pos hα))).atTop_mul_const
    hcos

/-- Lower plateau limit `φ̃ → -∞` in the chart `killingFamilyPos`, equal to `V₀` by `Φ ↦ -Φ`. -/
theorem tendsto_alphaAttractorPotential_killingFamilyPos_neg (g : SL(2, ℤ)) (V₀ α : ℝ)
    (hα : 0 < α) (ϑ : ℝ) (hϑ : |kappa α * ϑ| < Real.pi / 2) :
    Filter.Tendsto
      (fun φt : ℝ ↦ alphaAttractorPotential V₀
        (killingFamilyPos g α hα ⟨(φt, ϑ), (mem_killingStrip_iff α (φt, ϑ)).mpr hϑ⟩))
      Filter.atBot (𝓝 V₀) := by
  have hϑ' : |kappa α * (-ϑ)| < Real.pi / 2 := by simpa [mul_neg, abs_neg] using hϑ
  have heq : (fun φt : ℝ ↦ alphaAttractorPotential V₀
        (killingFamilyPos g α hα ⟨(φt, ϑ), (mem_killingStrip_iff α (φt, ϑ)).mpr hϑ⟩)) =
      fun φt : ℝ ↦ alphaAttractorPotential V₀
        (killingFamilyPos g α hα ⟨(-φt, -ϑ), (mem_killingStrip_iff α (-φt, -ϑ)).mpr hϑ'⟩) :=
    funext fun φt ↦ (alphaAttractorPotential_killingFamilyPos_neg g V₀ α hα
      ⟨(φt, ϑ), (mem_killingStrip_iff α (φt, ϑ)).mpr hϑ⟩).symm
  rw [heq]
  exact (tendsto_alphaAttractorPotential_killingFamilyPos_pos g V₀ α hα (-ϑ) hϑ').comp
    Filter.tendsto_neg_atBot_atTop

/-- When `c² + d² ∣ 2 * (bd + ac)`, i.e. `xₙ = m / 2` is a half-integer, any `SL(2, ℤ)`- and
`J`-invariant potential retains the separate angular reflection symmetry `ϑ ↦ -ϑ`. -/
theorem potential_killingFamilyPos_neg_snd_of_half_int (g : SL(2, ℤ)) {m : ℤ}
    (hm : 2 * (g 0 1 * g 1 1 + g 0 0 * g 1 0) = m * (g 1 0 ^ 2 + g 1 1 ^ 2))
    (α : ℝ) (hα : 0 < α) (V : ℍ → ℝ)
    (hSL : ∀ γ : SL(2, ℤ), ∀ τ : ℍ, V (γ • τ) = V τ)
    (hJ : ∀ τ : ℍ, V (UpperHalfPlane.J • τ) = V τ) (p : ↥(killingStrip α)) :
    V (killingFamilyPos g α hα ⟨(p.1.1, -p.1.2), neg_snd_mem_killingStrip p.2⟩) =
      V (killingFamilyPos g α hα p) := by
  have hxm : 2 * crossDot g = (m : ℝ) * bottomSqSum g := by
    rw [crossDot_apply, bottomSqSum_apply]
    exact_mod_cast hm
  have hpt : killingFamilyPos g α hα ⟨(p.1.1, -p.1.2), neg_snd_mem_killingStrip p.2⟩ =
      (ModularGroup.T ^ m) • (UpperHalfPlane.J • killingFamilyPos g α hα p) := by
    apply UpperHalfPlane.ext
    rw [ModularGroup.coe_T_zpow_smul_eq, UpperHalfPlane.coe_J_smul,
      ← UpperHalfPlane.re_add_im (killingFamilyPos g α hα p),
      ← UpperHalfPlane.re_add_im (killingFamilyPos g α hα ⟨(p.1.1, -p.1.2),
        neg_snd_mem_killingStrip p.2⟩)]
    have hre1 : (killingFamilyPos g α hα
        ⟨(p.1.1, -p.1.2), neg_snd_mem_killingStrip p.2⟩).re =
        -(killingFamilyPos g α hα p).re + m := by
      rw [killingFamilyPos_re, killingFamilyPos_re]
      simp only [mul_neg, Real.sin_neg]
      have hbs := bottomSqSum_ne_zero g
      field_simp [hbs]
      linarith [hxm]
    have him1 : (killingFamilyPos g α hα
        ⟨(p.1.1, -p.1.2), neg_snd_mem_killingStrip p.2⟩).im =
        (killingFamilyPos g α hα p).im := by
      rw [killingFamilyPos_im, killingFamilyPos_im]
      simp [mul_neg, Real.cos_neg]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.intCast_re,
        Complex.neg_re, Complex.conj_re]
      exact hre1
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, zero_add, Complex.intCast_im, Complex.neg_im,
        Complex.conj_im, neg_neg]
      simpa [add_zero] using him1
  rw [hpt, hSL, hJ]

/-- When `c² + d² ∣ 2 * (bd + ac)`, any `SL(2, ℤ)`- and `J`-invariant potential also retains the
separate inflaton reflection symmetry `φ̃ ↦ -φ̃`. -/
theorem potential_killingFamilyPos_neg_fst_of_half_int (g : SL(2, ℤ)) {m : ℤ}
    (hm : 2 * (g 0 1 * g 1 1 + g 0 0 * g 1 0) = m * (g 1 0 ^ 2 + g 1 1 ^ 2))
    (α : ℝ) (hα : 0 < α) (V : ℍ → ℝ)
    (hSL : ∀ γ : SL(2, ℤ), ∀ τ : ℍ, V (γ • τ) = V τ)
    (hJ : ∀ τ : ℍ, V (UpperHalfPlane.J • τ) = V τ) (p : ↥(killingStrip α)) :
    V (killingFamilyPos g α hα ⟨(-p.1.1, p.1.2), neg_fst_mem_killingStrip p.2⟩) =
      V (killingFamilyPos g α hα p) := by
  let q : ↥(killingStrip α) := ⟨(p.1.1, -p.1.2), neg_snd_mem_killingStrip p.2⟩
  have hp : (⟨(-p.1.1, p.1.2), neg_fst_mem_killingStrip p.2⟩ : ↥(killingStrip α)) =
      ⟨(-q.1.1, -q.1.2), neg_mem_killingStrip q.2⟩ := by
    apply Subtype.ext; ext <;> simp [q]
  rw [hp, potential_killingFamilyPos_neg g α hα V hSL q]
  exact potential_killingFamilyPos_neg_snd_of_half_int g hm α hα V hSL hJ p

end SummaryBulletFour

end Papers.arxiv_2411_07552

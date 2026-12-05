module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayoung An, Jin Woo Jang, Donghyun Lee,
   "Quantitative pointwise estimates of the cooling process for inelastic Boltzmann equation",
   arXiv:2406.15077v2, https://arxiv.org/abs/2406.15077, DOI:
   https://doi.org/10.1007/s10955-025-03494-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.15077/README.md.
-/

public import Papers.arxiv_2406_15077.DissipativeMaxwellian
public import Papers.arxiv_2406_15077.GaussianMoments
public import Papers.arxiv_2406_15077.PointwiseEstimates

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Maxwellian Upper Bound, Sub-Cooling Uniform Decay, and Intended-Domain Non-Vacuity

Proof of Theorem 1.2 (`\label{thm_upper}`, including `theorem_1_2_uniform_a_C` with `α`-uniform
`a, C` and `b` depending on `α < 1` via `lemma_3_2_inelastic_full`), the strictly `α`-uniform
Maxwellian bound of Remark 1.3 on `(0, T_α)` (`remark_1_3_maxwellian_uniform`), simultaneous
non-vacuous instantiation on `unitNormalizedMaxwellian` at `α = 1`, and strictly inelastic
(`α = 1 / 2`) dissipative non-vacuity (`inelastic_estimates_nonvacuous_half`), formalized under
standard Lean axioms (`arXiv:2406.15077v2`, Section 1.5 and Section 3).

## Main declarations

- `inelasticGainOp_sub_right`, `inelasticCollisionOp_sub_right`: right-hand difference linearity
  for the inelastic gain and collision operators when both gain lintegrals are finite.
- `maxwellian_barrier_comparison_on`, `maxwellian_barrier_comparison`: finite-interval and
  uniform-in-time Maxwellian barrier comparison principles lifting `lemma_3_1` via mild continuity.
- `theorem_1_2_uniform_a_C`, `theorem_1_2`: Theorem 1.2 (`\label{thm_upper}`) Maxwellian upper
  bound for `0 < α ≤ 1`.
- `remark_1_3_maxwellian_uniform`, `remark_1_3_maxwellian`: strictly `α`-uniform Maxwellian upper
  bound on `(0, α² / (1 - α²))` for `0 < α < 1` (Remark 1.3).
- `joint_main_theorems_nonvacuous_unitNormalizedMaxwellian`, `inelastic_estimates_nonvacuous_half`:
  simultaneous elastic (`α = 1`) and strictly dissipative (`α = 1 / 2`) non-vacuity checks.

## Source correspondence & errata

- `main.tex` (`arXiv:2406.15077v2`):
  - Section 1.5 (`\label{thm_upper}`, lines 563–568; Remark 1.3, lines 570–578) and Section 3
    (proof of Theorem 1.2, lines 1242–1288).
  - See `ElasticCounterexample` and `README.md#formalization-notes` regarding both the `L^∞`
    hypothesis required at
    `α = 1` in Lemma 3.2 (`\label{Q(M)<0}`) and the `(1 - α)⁻¹` blowup of the un-bounded radius
    as `α → 1⁻` (forcing `b` in `theorem_1_2` beyond `(0, T_α)` to depend on `α < 1`, whereas
    `remark_1_3_maxwellian_uniform` obtains `α`-independent `a, b` on `(0, T_α)` via
    `theorem_1_1_i_ge_zero_of_bounds` and `lemma_3_2_repaired_uniform`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2406_15077

open KineticTransport MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => UnitSphere 3
local notation "μS" => sphereMeasure 3
local notation "preV" => inelasticPreVel
local notation "preVStar" => inelasticPreVelStar
local notation "gainLI" => inelasticGainLIntegral
local notation "gainOp" => inelasticGainOp
local notation "lossF" => inelasticLossFreq
local notation "collOp" => inelasticCollisionOp
local notation "ofR" => ENNReal.ofReal

/-! ### 1. Right-Hand Difference Linearity and Gaussian Helpers -/

private lemma inelasticGainLIntegral_ofReal_mul_const_right {α c : ℝ} (hc : 0 ≤ c)
    {f g : R3 → ℝ} (v₁ : R3) :
    gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (c * g w)) v₁ =
      ofR c * gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (g w)) v₁ := by
  have heq (vStar : R3) (n : S2) :
      ofR |⟪v₁ - vStar, n.1⟫_ℝ| * ofR (f (preVStar α v₁ vStar n.1)) *
        ofR (c * g (preV α v₁ vStar n.1)) =
      ofR c * (ofR |⟪v₁ - vStar, n.1⟫_ℝ| * ofR (f (preVStar α v₁ vStar n.1)) *
        ofR (g (preV α v₁ vStar n.1))) := by
    rw [ENNReal.ofReal_mul hc]; ring
  rw [inelasticGainLIntegral_def, inelasticGainLIntegral_def]
  simp_rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ring

private lemma integrable_gainIntegrand_of_gainLI_lt_top {α : ℝ} (hα : 0 < α) {f g : R3 → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf_nn : ∀ v, 0 ≤ f v) (hg_nn : ∀ v, 0 ≤ g v)
    (v₁ : R3) (hfin : gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (g w)) v₁ < ⊤) :
    Integrable (fun p : R3 × S2 ↦
      |⟪v₁ - p.1, p.2.1⟫_ℝ| * f (preVStar α v₁ p.1 p.2.1) * g (preV α v₁ p.1 p.2.1))
      (volume.prod μS) := by
  let K : R3 × S2 → ℝ := fun p ↦
    |⟪v₁ - p.1, p.2.1⟫_ℝ| * f (preVStar α v₁ p.1 p.2.1) * g (preV α v₁ p.1 p.2.1)
  have hK_meas : Measurable K := by
    simp only [K, inelasticPreVel_def, inelasticPreVelStar_def]
    exact (((by fun_prop : Continuous fun p : R3 × S2 ↦
      |⟪v₁ - p.1, p.2.1⟫_ℝ|).measurable.mul (hf.comp (by fun_prop))).mul
      (hg.comp (by fun_prop)))
  have hK_nn (p : R3 × S2) : 0 ≤ K p :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (hf_nn _)) (hg_nn _)
  have hlint_eq : ofR (1 / (2 * α ^ 2)) * ∫⁻ p, ‖K p‖ₑ ∂(volume.prod μS) =
      gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (g w)) v₁ := by
    rw [inelasticGainLIntegral_def, lintegral_prod _ hK_meas.eNorm.aemeasurable]
    congr 1; refine lintegral_congr fun vStar ↦ lintegral_congr fun n ↦ ?_
    dsimp only [K]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hK_nn (vStar, n)),
      ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hf_nn _)),
      ENNReal.ofReal_mul (abs_nonneg _)]
  refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
  change (∫⁻ p, ‖K p‖ₑ ∂(volume.prod μS)) < ⊤
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hlint_eq
  exact absurd hlint_eq hfin.ne.symm

/-- Right-hand difference linearity for `inelasticGainOp` when both gain lintegrals are finite. -/
theorem inelasticGainOp_sub_right {α : ℝ} (hα : 0 < α) {f g₁ g₂ : R3 → ℝ}
    (hf : Measurable f) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hf_nn : ∀ v, 0 ≤ f v) (hg₁_nn : ∀ v, 0 ≤ g₁ v) (hg₂_nn : ∀ v, 0 ≤ g₂ v) {v₁ : R3}
    (h1 : gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (g₁ w)) v₁ < ⊤)
    (h2 : gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (g₂ w)) v₁ < ⊤) :
    inelasticGainOp α f (fun w ↦ g₁ w - g₂ w) v₁ =
      inelasticGainOp α f g₁ v₁ - inelasticGainOp α f g₂ v₁ := by
  have hint1 := integrable_gainIntegrand_of_gainLI_lt_top hα hf hg₁ hf_nn hg₁_nn v₁ h1
  have hint2 := integrable_gainIntegrand_of_gainLI_lt_top hα hf hg₂ hf_nn hg₂_nn v₁ h2
  rw [inelasticGainOp_def, inelasticGainOp_def, inelasticGainOp_def, ← mul_sub,
    ← integral_sub hint1 hint2]
  congr 1; refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only [Pi.sub_apply]; ring

/-- Right-hand difference linearity for `inelasticCollisionOp` when both gain lintegrals are
finite. -/
theorem inelasticCollisionOp_sub_right {α : ℝ} (hα : 0 < α) {f g₁ g₂ : R3 → ℝ}
    (hf : Measurable f) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hf_nn : ∀ v, 0 ≤ f v) (hg₁_nn : ∀ v, 0 ≤ g₁ v) (hg₂_nn : ∀ v, 0 ≤ g₂ v) {v₁ : R3}
    (h1 : gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (g₁ w)) v₁ < ⊤)
    (h2 : gainLI α (fun w ↦ ofR (f w)) (fun w ↦ ofR (g₂ w)) v₁ < ⊤) :
    inelasticCollisionOp α f (fun w ↦ g₁ w - g₂ w) v₁ =
      inelasticCollisionOp α f g₁ v₁ - inelasticCollisionOp α f g₂ v₁ := by
  rw [inelasticCollisionOp_def, inelasticCollisionOp_def, inelasticCollisionOp_def,
    inelasticGainOp_sub_right hα hf hg₁ hg₂ hf_nn hg₁_nn hg₂_nn h1 h2]
  ring

private lemma integrable_exp_neg_mul_norm_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : R3 ↦ Real.exp (-a * ‖v‖ ^ 2)) volume := by
  have h1d : Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq ha
  have hme := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  have hfac (x : Fin 3 → ℝ) :
      Real.exp (-a * ‖WithLp.toLp 2 x‖ ^ 2) = ∏ i : Fin 3, Real.exp (-a * (x i) ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
  refine ((PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb hme).mp ?_
  rw [MeasureTheory.volume_pi]
  simpa only [Function.comp_def, hfac] using
    (Integrable.fintype_prod (f := fun (_ : Fin 3) (x : ℝ) ↦ Real.exp (-a * x ^ 2)) fun _ ↦ h1d)

private lemma integrable_exp_neg_mul_norm_sq_mul_one_add_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : R3 ↦ Real.exp (-a * ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2)) volume := by
  let C : ℝ := max 1 (2 / a)
  refine ((integrable_exp_neg_mul_norm_sq (by positivity : 0 < a / 2)).const_mul C).mono'
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
      (continuous_const.add (continuous_norm.pow 2))).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  have h12 : 1 + ‖v‖ ^ 2 ≤ C * (a / 2 * ‖v‖ ^ 2 + 1) := by
    have hC1 : 1 ≤ C := le_max_left 1 (2 / a)
    have hC2 : 2 / a ≤ C := le_max_right 1 (2 / a)
    have hterm : ‖v‖ ^ 2 ≤ C * (a / 2 * ‖v‖ ^ 2) := calc
      ‖v‖ ^ 2 = (2 / a) * (a / 2 * ‖v‖ ^ 2) := by field_simp [ha.ne']
      _ ≤ C * (a / 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_right hC2 (by positivity)
    nlinarith
  have hexp := h12.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / 2 * ‖v‖ ^ 2))
    (by positivity : 0 ≤ C))
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))]
  calc Real.exp (-a * ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2)
      ≤ Real.exp (-a * ‖v‖ ^ 2) * (C * Real.exp (a / 2 * ‖v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    _ = C * (Real.exp (-a * ‖v‖ ^ 2) * Real.exp (a / 2 * ‖v‖ ^ 2)) := by ring
    _ = C * Real.exp (-(a / 2) * ‖v‖ ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma memWeightedLp_top_of_le_exp_bound {a₀ c₀ s : ℝ} (ha₀ : 0 < a₀) :
    ∃ B ≥ 0, ∀ {f₀ : R3 → ℝ}, Measurable f₀ → (∀ v, 0 ≤ f₀ v) →
      (∀ᵐ v ∂volume, f₀ v ≤ Real.exp (-a₀ * ‖v‖ ^ 2 + c₀)) →
      MemWeightedLp ⊤ s f₀ ∧ weightedLpNorm ⊤ s f₀ ≤ B := by
  let k : ℕ := Nat.ceil (s / 2)
  let m : ℕ := max k 1
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right k 1))
  let r : ℝ := a₀ / m
  have hr_pos : 0 < r := div_pos ha₀ hm_pos
  let C : ℝ := max 1 (1 / r)
  have hC_nn : 0 ≤ C := by positivity
  let B : ℝ := C ^ k * Real.exp c₀
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨B, hB_nn, fun {f₀} hf₀_meas hf₀_nn hf₀_le ↦ ?_⟩
  have hbd : ∀ᵐ v ∂volume, ‖f₀ v * japaneseWeight s v‖ ≤ B := by
    filter_upwards [hf₀_le] with v hv
    have h1 : 1 + ‖v‖ ^ 2 ≤ C * Real.exp (r * ‖v‖ ^ 2) := by
      have hC1 : 1 ≤ C := le_max_left 1 (1 / r)
      have hC2 : 1 / r ≤ C := le_max_right 1 (1 / r)
      have hlin : 1 + ‖v‖ ^ 2 ≤ C * (r * ‖v‖ ^ 2 + 1) := by
        have hterm : ‖v‖ ^ 2 ≤ C * (r * ‖v‖ ^ 2) := calc
          ‖v‖ ^ 2 = (1 / r) * (r * ‖v‖ ^ 2) := by field_simp [hr_pos.ne']
          _ ≤ C * (r * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_right hC2 (by positivity)
        nlinarith
      exact hlin.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r * ‖v‖ ^ 2)) hC_nn)
    have hpow_r : (1 + ‖v‖ ^ 2) ^ (s / 2) ≤ C ^ k * Real.exp (a₀ * ‖v‖ ^ 2) := by
      have hks : (1 + ‖v‖ ^ 2) ^ (s / 2) ≤ (1 + ‖v‖ ^ 2) ^ k :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖v‖])
          (Nat.le_ceil (s / 2))).trans_eq (Real.rpow_natCast _ k)
      have hpk : (1 + ‖v‖ ^ 2) ^ k ≤ C ^ k * Real.exp ((k : ℝ) * (r * ‖v‖ ^ 2)) := by
        have h2 := pow_le_pow_left₀ (by positivity) h1 k
        rwa [mul_pow, ← Real.exp_nat_mul] at h2
      have hkr : (k : ℝ) * (r * ‖v‖ ^ 2) ≤ a₀ * ‖v‖ ^ 2 := by
        have hkm : (k : ℝ) ≤ m := Nat.cast_le.mpr (le_max_left k 1)
        have hkr_le : (k : ℝ) * r ≤ a₀ := by
          dsimp only [r]; rw [← mul_div_assoc, div_le_iff₀ hm_pos]
          exact (mul_le_mul_of_nonneg_right hkm ha₀.le).trans_eq (mul_comm _ _)
        exact (mul_assoc (k : ℝ) r (‖v‖ ^ 2)).symm ▸
          mul_le_mul_of_nonneg_right hkr_le (sq_nonneg ‖v‖)
      exact hks.trans (hpk.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hkr)
        (pow_nonneg hC_nn k)))
    rw [Real.norm_of_nonneg (mul_nonneg (hf₀_nn v) (japaneseWeight_pos s v).le), japaneseWeight_def]
    calc f₀ v * (1 + ‖v‖ ^ 2) ^ (s / 2)
        ≤ Real.exp (-a₀ * ‖v‖ ^ 2 + c₀) * (C ^ k * Real.exp (a₀ * ‖v‖ ^ 2)) :=
          mul_le_mul hv hpow_r (by positivity) (Real.exp_pos _).le
      _ = C ^ k * (Real.exp (-a₀ * ‖v‖ ^ 2 + c₀) * Real.exp (a₀ * ‖v‖ ^ 2)) := by ring
      _ = B := by rw [← Real.exp_add]; simp [B]
  have hasm : AEStronglyMeasurable (fun v : R3 ↦ f₀ v * japaneseWeight s v) volume :=
    (hf₀_meas.mul (continuous_japaneseWeight s).measurable).aestronglyMeasurable
  refine ⟨(memWeightedLp_iff ⊤ s f₀).mpr (memLp_top_of_bound hasm B hbd), ?_⟩
  rw [weightedLpNorm_def, ← ENNReal.toReal_ofReal hB_nn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (by simpa using eLpNorm_le_of_ae_bound (p := ⊤) hasm hbd)

private lemma memWeightedLp_top_of_le_exp {a₀ c₀ s : ℝ} (ha₀ : 0 < a₀)
    {f₀ : R3 → ℝ} (hf₀_meas : Measurable f₀) (hf₀_nn : ∀ v, 0 ≤ f₀ v)
    (hf₀_le : ∀ᵐ v ∂volume, f₀ v ≤ Real.exp (-a₀ * ‖v‖ ^ 2 + c₀)) :
    MemWeightedLp ⊤ s f₀ :=
  ((memWeightedLp_top_of_le_exp_bound ha₀).choose_spec.2 hf₀_meas hf₀_nn hf₀_le).1

/-! ### 2. Joint Product Integrability of the Collision Term and Barrier Comparison -/

private lemma integrable_collOp_self_Icc_prod {α T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hT : 0 ≤ T) {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) :
    Integrable (fun p : ℝ × R3 ↦ collOp α (f p.1) (f p.1) p.2)
      ((volume.restrict (Icc 0 T)).prod volume) := by
  let μT : Measure ℝ := volume.restrict (Icc 0 T)
  have hfinT : volume (Icc (0 : ℝ) T) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  let GainP : ℝ × R3 → ℝ := fun p ↦ gainOp α (f p.1) (f p.1) p.2
  let LossP : ℝ × R3 → ℝ := fun p ↦ lossF (f p.1) p.2 * f p.1 p.2
  have hGainP_meas : Measurable GainP := by
    simp only [GainP, inelasticGainOp_def]
    have hc1 : Continuous fun x : (ℝ × R3) × (R3 × S2) ↦ (x.1.1, preVStar α x.1.2 x.2.1 x.2.2.1) :=
      by simp only [inelasticPreVelStar_def]; fun_prop
    have hc2 : Continuous fun x : (ℝ × R3) × (R3 × S2) ↦ (x.1.1, preV α x.1.2 x.2.1 x.2.2.1) := by
      simp only [inelasticPreVel_def]; fun_prop
    exact measurable_const.mul ((((by fun_prop : Continuous fun x : (ℝ × R3) × (R3 × S2) ↦
      |⟪x.1.2 - x.2.1, x.2.2.1⟫_ℝ|).measurable.mul (h.measurable.comp hc1.measurable)).mul
      (h.measurable.comp hc2.measurable)).stronglyMeasurable.integral_prod_right'
        (ν := volume.prod μS) |>.measurable)
  have hLossP_meas : Measurable LossP := by
    have hL : Measurable fun p : ℝ × R3 ↦ lossF (f p.1) p.2 := by
      simp only [inelasticLossFreq_def]
      exact measurable_const.mul (((by fun_prop : Continuous fun x : (ℝ × R3) × R3 ↦
        ‖x.1.2 - x.2‖).measurable.mul (h.measurable.comp (by fun_prop :
          Continuous fun x : (ℝ × R3) × R3 ↦ (x.1.1, x.2)).measurable)).stronglyMeasurable
          |>.integral_prod_right' (ν := volume) |>.measurable)
    exact hL.mul h.measurable
  have hGainP_nn (p : ℝ × R3) (hp : 0 ≤ p.1) : 0 ≤ GainP p :=
    inelasticGainOp_nonneg α (h.nonneg p.1 hp) (h.nonneg p.1 hp) p.2
  have hLossP_nn (p : ℝ × R3) (hp : 0 ≤ p.1) : 0 ≤ LossP p :=
    mul_nonneg (inelasticLossFreq_nonneg (h.nonneg p.1 hp) p.2) (h.nonneg p.1 hp p.2)
  have hGainP_int : Integrable GainP (μT.prod volume) := by
    refine ⟨hGainP_meas.aestronglyMeasurable, ?_⟩
    change (∫⁻ p : ℝ × R3, ‖GainP p‖ₑ ∂(μT.prod volume)) < ⊤
    rw [lintegral_prod _ hGainP_meas.eNorm.aemeasurable]
    have hsl (s : ℝ) (hs : s ∈ Icc 0 T) :
        (∫⁻ v₁ : R3, ‖GainP (s, v₁)‖ₑ ∂volume) ≤ ofR (2 * Real.pi) := by
      have hs0 := hs.1
      have hweak : (∫⁻ v₁ : R3, ‖GainP (s, v₁)‖ₑ ∂volume) ≤
          ∫⁻ v₁ : R3, gainLI α (fun w ↦ ofR (f s w)) (fun w ↦ ofR (f s w)) v₁ * 1 ∂volume := by
        refine lintegral_mono fun v₁ ↦ ?_
        rw [mul_one, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hGainP_nn (s, v₁) hs0)]
        dsimp only [GainP]
        rw [inelasticGainOp_eq_toReal_inelasticGainLIntegral α (h.measurable_time_slice s)
          (h.measurable_time_slice s) (h.nonneg s hs0) (h.nonneg s hs0) v₁]
        exact ENNReal.ofReal_toReal_le
      rw [lintegral_inelasticGainLIntegral_mul hα0 (h.measurable_time_slice s).ennreal_ofReal
        (h.measurable_time_slice s).ennreal_ofReal measurable_const] at hweak
      have hpair (v vStar : R3) :
          (∫⁻ n : S2, ofR |⟪v - vStar, n.1⟫_ℝ| * ofR (f s vStar) * ofR (f s v) * 1 ∂μS) =
            ofR (2 * Real.pi * ‖v - vStar‖) * (ofR (f s vStar) * ofR (f s v)) := by
        simp_rw [mul_one, mul_assoc]
        rw [lintegral_mul_const _ (by fun_prop : Measurable fun n : S2 ↦ ofR |⟪v - vStar, n.1⟫_ℝ|),
          lintegral_sphereThree_abs_inner]
        congr 2; ring
      simp_rw [hpair] at hweak
      have hG_int : Integrable (fun p : R3 × R3 ↦
          2 * Real.pi * ((‖p.1‖ + ‖p.2‖) * (f s p.1 * f s p.2))) (volume.prod volume) :=
        ((((h.integrable_mul_norm hs0).mul_prod (h.integrable hs0)).add
          ((h.integrable hs0).mul_prod (h.integrable_mul_norm hs0))).const_mul (2 * Real.pi)).congr
            (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
      have hG_eval : (∫ p : R3 × R3, 2 * Real.pi * ((‖p.1‖ + ‖p.2‖) * (f s p.1 * f s p.2))
          ∂(volume.prod volume)) ≤ 4 * Real.pi := by
        rw [integral_const_mul, show (fun p : R3 × R3 ↦ (‖p.1‖ + ‖p.2‖) * (f s p.1 * f s p.2)) =
            fun p ↦ (f s p.1 * ‖p.1‖) * f s p.2 + f s p.1 * (f s p.2 * ‖p.2‖) from
            funext fun _ ↦ by ring,
          integral_add ((h.integrable_mul_norm hs0).mul_prod (h.integrable hs0))
            ((h.integrable hs0).mul_prod (h.integrable_mul_norm hs0)),
          integral_prod_mul (fun x : R3 ↦ f s x * ‖x‖) (f s),
          integral_prod_mul (f s) (fun x : R3 ↦ f s x * ‖x‖), h.integral_eq_one h₀ hs0]
        nlinarith [h.integral_mul_norm_le_one h₀ hα0.le hα1 hs0, Real.pi_pos]
      have hm_prod : Measurable fun p : R3 × R3 ↦
          ofR (2 * Real.pi * ‖p.1 - p.2‖) * (ofR (f s p.2) * ofR (f s p.1)) :=
        (ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun p : R3 × R3 ↦
          2 * Real.pi * ‖p.1 - p.2‖).measurable).mul ((ENNReal.measurable_ofReal.comp
          ((h.measurable_time_slice s).comp measurable_snd)).mul (ENNReal.measurable_ofReal.comp
          ((h.measurable_time_slice s).comp measurable_fst)))
      have hprod_le : (∫⁻ v : R3, ∫⁻ vStar : R3, ofR (2 * Real.pi * ‖v - vStar‖) *
            (ofR (f s vStar) * ofR (f s v)) ∂volume ∂volume) ≤ ofR (4 * Real.pi) := by
        rw [← lintegral_prod (fun p : R3 × R3 ↦
          ofR (2 * Real.pi * ‖p.1 - p.2‖) * (ofR (f s p.2) * ofR (f s p.1))) hm_prod.aemeasurable]
        calc (∫⁻ p : R3 × R3, ofR (2 * Real.pi * ‖p.1 - p.2‖) *
                (ofR (f s p.2) * ofR (f s p.1)) ∂(volume.prod volume))
            ≤ ∫⁻ p : R3 × R3, ofR (2 * Real.pi * ((‖p.1‖ + ‖p.2‖) * (f s p.1 * f s p.2)))
                ∂(volume.prod volume) := lintegral_mono fun p ↦ by
              rw [← ENNReal.ofReal_mul (h.nonneg s hs0 _),
                ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (norm_nonneg _)), ← mul_assoc]
              exact ENNReal.ofReal_le_ofReal (by
                have hle := mul_le_mul_of_nonneg_left (norm_sub_le p.1 p.2)
                  (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
                    (mul_nonneg (h.nonneg s hs0 p.1) (h.nonneg s hs0 p.2)))
                linarith)
          _ ≤ ofR (4 * Real.pi) := by
              rw [← ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ fun p ↦ by
                have := h.nonneg s hs0 p.1; have := h.nonneg s hs0 p.2; positivity)]
              exact ENNReal.ofReal_le_ofReal hG_eval
      refine hweak.trans ((mul_le_mul_of_nonneg_left hprod_le zero_le).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 1; ring
    exact (setLIntegral_mono_ae' measurableSet_Icc (ae_of_all _ hsl)).trans_lt (by
      rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinT)
  have hLossP_int : Integrable LossP (μT.prod volume) := by
    refine ⟨hLossP_meas.aestronglyMeasurable, ?_⟩
    change (∫⁻ p : ℝ × R3, ‖LossP p‖ₑ ∂(μT.prod volume)) < ⊤
    rw [lintegral_prod_symm _ hLossP_meas.eNorm.aemeasurable]
    have hv_bd (v : R3) :
        (∫⁻ s : ℝ, ‖LossP (s, v)‖ₑ ∂μT) ≤ ofR (f₀ v) + ∫⁻ s : ℝ, ‖GainP (s, v)‖ₑ ∂μT := by
      obtain ⟨hG_v, hL_v, hm_v⟩ := h.mild_eq T hT v
      have hG_eq : ofR (∫ s, GainP (s, v) ∂μT) = ∫⁻ s, ‖GainP (s, v)‖ₑ ∂μT := by
        rw [ofReal_integral_eq_lintegral_ofReal hG_v
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hGainP_nn (s, v) hs.1)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hGainP_nn (s, v) hs.1)]
      have hL_eq : ofR (∫ s, LossP (s, v) ∂μT) = ∫⁻ s, ‖LossP (s, v)‖ₑ ∂μT := by
        rw [ofReal_integral_eq_lintegral_ofReal hL_v
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hLossP_nn (s, v) hs.1)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hLossP_nn (s, v) hs.1)]
      have hsub : (∫ s in (0 : ℝ)..T, collOp α (f s) (f s) v) =
          (∫ s, GainP (s, v) ∂μT) - ∫ s, LossP (s, v) ∂μT := by
        rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
          ← integral_sub hG_v hL_v]
        exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
          rw [inelasticCollisionOp_def]; ring
      have hL_le : (∫ s, LossP (s, v) ∂μT) ≤ f₀ v + ∫ s, GainP (s, v) ∂μT := by
        linarith [h.nonneg T hT v]
      calc (∫⁻ s, ‖LossP (s, v)‖ₑ ∂μT) = ofR (∫ s, LossP (s, v) ∂μT) := hL_eq.symm
        _ ≤ ofR (f₀ v + ∫ s, GainP (s, v) ∂μT) := ENNReal.ofReal_le_ofReal hL_le
        _ = ofR (f₀ v) + ∫⁻ s, ‖GainP (s, v)‖ₑ ∂μT := by
            rw [ENNReal.ofReal_add (h₀.nonneg v) (integral_nonneg_of_ae
              ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hGainP_nn (s, v) hs.1)),
              hG_eq]
    refine lt_of_le_of_lt (lintegral_mono hv_bd) ?_
    rw [lintegral_add_left (f := fun v ↦ ofR (f₀ v)) (ENNReal.measurable_ofReal.comp h₀.measurable)
        (fun v ↦ ∫⁻ s : ℝ, ‖GainP (s, v)‖ₑ ∂μT),
      ← ofReal_integral_eq_lintegral_ofReal h₀.integrable (ae_of_all _ h₀.nonneg),
      ← lintegral_prod_symm _ hGainP_meas.eNorm.aemeasurable]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hGainP_int.2⟩
  exact (hGainP_int.sub hLossP_int).congr (ae_of_all _ fun p ↦ by
    dsimp only [Pi.sub_apply, GainP, LossP]; rw [inelasticCollisionOp_def]; ring)

private lemma ae_Ico_nonneg_of_ae_rat_continuous {T_max : ℝ} (hT_max : 0 < T_max)
    {f B : ℝ → R3 → ℝ} {α : ℝ} {f₀ : R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (hB_cont : ∀ v : R3, Continuous (fun t ↦ B t v))
    (hq : ∀ q : ℚ, 0 ≤ q → (q : ℝ) < T_max → ∀ᵐ v ∂volume, f (q : ℝ) v ≤ B (q : ℝ) v) :
    ∀ᵐ v ∂volume, ∀ t ∈ Ico 0 T_max, f t v ≤ B t v := by
  have hq_all : ∀ᵐ v ∂volume, ∀ q : {r : ℚ // 0 ≤ r ∧ (r : ℝ) < T_max},
      f (q.1 : ℝ) v ≤ B (q.1 : ℝ) v :=
    ae_all_iff.mpr fun q ↦ hq q.1 q.2.1 q.2.2
  filter_upwards [hq_all] with v hv t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using hv ⟨0, le_rfl, by simpa using hT_max⟩
  obtain ⟨hg, hl, _⟩ := h.mild_eq t ht.1 v
  have hcoll_int : IntegrableOn (fun s ↦ collOp α (f s) (f s) v) (uIcc 0 t) volume := by
    rw [uIcc_of_le ht.1]
    exact (hg.sub hl).congr_fun (fun s _ ↦ by
      dsimp only [Pi.sub_apply]; rw [inelasticCollisionOp_def]; ring) measurableSet_Icc
  have hf_cont : ContinuousOn (fun τ ↦ f τ v) (Icc 0 t) := by
    have hp := uIcc_of_le ht.1 ▸ intervalIntegral.continuousOn_primitive_interval hcoll_int
    refine ((continuousOn_const (c := f₀ v)).add hp).congr fun τ hτ ↦ ?_
    exact (h.mild_eq τ hτ.1 v).2.2
  have hg_cont : ContinuousOn (fun τ ↦ f τ v - B τ v) (Icc 0 t) :=
    hf_cont.sub (hB_cont v).continuousOn
  let S : Set ℝ := {τ ∈ Icc 0 t | f τ v - B τ v ≤ 0}
  have hS_closed : IsClosed S :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht_mem : t ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hlt : max 0 (t - ε) < t := max_lt ht_pos (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq0 : 0 ≤ q := Rat.cast_nonneg.mp ((le_max_left 0 (t - ε)).trans hq1.le)
    refine ⟨(q : ℝ), ⟨⟨(le_max_left 0 (t - ε)).trans hq1.le, hq2.le⟩,
      sub_nonpos.mpr (hv ⟨q, hq0, hq2.trans ht.2⟩)⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [le_max_right 0 (t - ε)], by linarith⟩
  exact sub_nonpos.mp ((hS_closed.closure_eq ▸ ht_mem).2)

private lemma ae_all_nonneg_of_ae_rat_continuous {f B : ℝ → R3 → ℝ} {α : ℝ}
    {f₀ : R3 → ℝ} (h : IsInelasticBoltzmannSolution α f₀ f)
    (hB_cont : ∀ v : R3, Continuous (fun t ↦ B t v))
    (hq : ∀ q : ℚ, 0 ≤ q → ∀ᵐ v ∂volume, f (q : ℝ) v ≤ B (q : ℝ) v) :
    ∀ᵐ v ∂volume, ∀ t ≥ 0, f t v ≤ B t v := by
  have hn : ∀ᵐ v ∂volume, ∀ n : ℕ, ∀ t ∈ Ico (0 : ℝ) ((n : ℝ) + 1), f t v ≤ B t v :=
    ae_all_iff.mpr fun n ↦
      ae_Ico_nonneg_of_ae_rat_continuous (by positivity) h hB_cont fun q hq0 _ ↦ hq q hq0
  filter_upwards [hn] with v hv t ht
  exact hv (Nat.floor t) t ⟨ht, Nat.lt_floor_add_one t⟩

private lemma maxwellian_barrier_comparison_at {α a b R C₁ T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ha : 0 < a) (hC₁ : 0 < C₁) (hT : 0 ≤ T) {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ}
    (h₀ : IsNormalizedInitialDatum f₀) (h : IsInelasticBoltzmannSolution α f₀ f)
    (hb_init : a * R ^ 2 + Real.log C₁ ≤ b)
    (hf₀_bd : ∀ᵐ v ∂volume, f₀ v ≤ Real.exp (-a * ‖v‖ ^ 2 + b))
    (hcoll_dom : ∀ s ∈ Icc 0 T, ∀ v₁ : R3, R < ‖v₁‖ →
      gainLI α (fun w ↦ ofR (f s w)) (fun w ↦ ofR (Real.exp (-a * ‖w‖ ^ 2 + b))) v₁ < ⊤ ∧
        collOp α (f s) (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ ≤ 0)
    (hgain_ae : ∀ᵐ v ∂volume, ∀ s ∈ Icc 0 T,
      gainLI α (fun w ↦ ofR (f s w)) (fun w ↦ ofR (f s w)) v < ⊤)
    {φ φ' : ℝ → ℝ} (hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hφ'_cont : Continuous φ')
    (hφ_zero : 1 ≤ φ 0) (hφ_pos : ∀ s ∈ Icc 0 T, 0 < φ s) (hφ'_nn : ∀ s ∈ Icc 0 T, 0 ≤ φ' s)
    (hf_ball : ∀ᵐ v ∂volume, ∀ s ∈ Icc 0 T, f s v ≤ C₁ * φ s) :
    ∀ᵐ v ∂volume, f T v ≤ φ T * Real.exp (-a * ‖v‖ ^ 2 + b) := by
  let E : R3 → ℝ := fun v ↦ Real.exp (-a * ‖v‖ ^ 2 + b)
  have hE_meas : Measurable E := (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_norm.pow 2)).add continuous_const)).measurable
  have hE_pos (v : R3) : 0 < E v := Real.exp_pos _
  have hE_int : Integrable (fun v : R3 ↦ E v * (1 + ‖v‖ ^ 2)) volume := by
    have heq : (fun v : R3 ↦ E v * (1 + ‖v‖ ^ 2)) =
        fun v ↦ Real.exp b * (Real.exp (-a * ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2)) := funext fun v ↦ by
      dsimp only [E]; rw [Real.exp_add]; ring
    rw [heq]; exact (integrable_exp_neg_mul_norm_sq_mul_one_add_sq ha).const_mul _
  have hE_int0 : Integrable E volume := by
    have heq : E = fun v ↦ Real.exp b * Real.exp (-a * ‖v‖ ^ 2) := funext fun v ↦ by
      dsimp only [E]; rw [Real.exp_add]; ring
    rw [heq]; exact (integrable_exp_neg_mul_norm_sq ha).const_mul _
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦
    (hφ_deriv t).continuousAt
  let u : ℝ → R3 → ℝ := fun s v ↦ f s v - φ s * E v
  let w : ℝ → R3 → ℝ := fun s v ↦ collOp α (f s) (f s) v - φ' s * E v
  have hu_meas : Measurable (Function.uncurry u) :=
    h.measurable.sub ((hφ_cont.measurable.comp measurable_fst).mul (hE_meas.comp measurable_snd))
  have hu_L12 : ∃ M ≥ 0, ∀ s ∈ Icc 0 T,
      Integrable (fun v ↦ |u s v| * (1 + ‖v‖ ^ 2)) volume ∧
        (∫ v, |u s v| * (1 + ‖v‖ ^ 2)) ≤ M := by
    obtain ⟨Mf, hMf, hf_L12⟩ := h.bdd_L1_2 T hT
    obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc.image hφ_cont).bddAbove
    let Mφ' : ℝ := max Mφ 0
    refine ⟨Mf + Mφ' * ∫ v, E v * (1 + ‖v‖ ^ 2),
      add_nonneg hMf (mul_nonneg (le_max_right _ _) (integral_nonneg fun v ↦
        mul_nonneg (hE_pos v).le (by positivity))), fun s hs ↦ ?_⟩
    have hφ_le : φ s ≤ Mφ' := (hMφ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
    have hdom (v : R3) : |u s v| * (1 + ‖v‖ ^ 2) ≤
        f s v * (1 + ‖v‖ ^ 2) + (Mφ' * E v) * (1 + ‖v‖ ^ 2) := by
      have habs : |u s v| ≤ f s v + Mφ' * E v := by
        dsimp only [u]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (h.nonneg s hs.1 v), abs_of_nonneg
          (mul_nonneg (hφ_pos s hs).le (hE_pos v).le)]
        linarith [mul_le_mul_of_nonneg_right hφ_le (hE_pos v).le]
      nlinarith [show 0 ≤ 1 + ‖v‖ ^ 2 by positivity]
    have hmaj_int : Integrable (fun v ↦ f s v * (1 + ‖v‖ ^ 2) + (Mφ' * E v) * (1 + ‖v‖ ^ 2))
        volume := (hf_L12 s hs).1.add ((hE_int.const_mul Mφ').congr
      (ae_of_all _ fun _ ↦ by ring))
    have hu_int : Integrable (fun v ↦ |u s v| * (1 + ‖v‖ ^ 2)) volume := hmaj_int.mono'
      ((continuous_abs.measurable.comp (hu_meas.comp (measurable_const.prodMk measurable_id))).mul
        (continuous_const.add (continuous_norm.pow 2)).measurable).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))]; exact hdom v)
    refine ⟨hu_int, (integral_mono hu_int hmaj_int hdom).trans ?_⟩
    rw [integral_add (hf_L12 s hs).1 ((hE_int.const_mul Mφ').congr (ae_of_all _ fun _ ↦ by ring)),
      show (fun v ↦ (Mφ' * E v) * (1 + ‖v‖ ^ 2)) = fun v ↦ Mφ' * (E v * (1 + ‖v‖ ^ 2)) from
        funext fun _ ↦ by ring, integral_const_mul]
    linarith [(hf_L12 s hs).2]
  have hw_int : Integrable (fun p : ℝ × R3 ↦ w p.1 p.2)
      ((volume.restrict (Icc 0 T)).prod volume) := by
    have h1 := integrable_collOp_self_Icc_prod hα0 hα1 hT h₀ h
    have h2 : Integrable (fun p : ℝ × R3 ↦ φ' p.1 * E p.2)
        ((volume.restrict (Icc 0 T)).prod volume) :=
      (hφ'_cont.continuousOn.integrableOn_Icc (a := 0) (b := T)).mul_prod hE_int0
    exact h1.sub h2
  have hmild : ∀ᵐ v ∂volume, ∀ t ∈ Icc 0 T, u t v = u 0 v + ∫ s in (0 : ℝ)..t, w s v := by
    refine ae_of_all _ fun v t ht ↦ ?_
    obtain ⟨hG_t, hL_t, hmf⟩ := h.mild_eq t ht.1 v
    have hftc : (∫ s in (0 : ℝ)..t, φ' s) = φ t - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ_deriv s)
        hφ'_cont.continuousOn.intervalIntegrable
    have hE_int_t : (∫ s in (0 : ℝ)..t, φ' s * E v) = φ t * E v - φ 0 * E v := by
      rw [intervalIntegral.integral_mul_const, hftc, sub_mul]
    have hi1 : IntervalIntegrable (fun s ↦ collOp α (f s) (f s) v) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        ((hG_t.sub hL_t).mono_set Ioc_subset_Icc_self |>.congr_fun (fun s _ ↦ by
          dsimp only [Pi.sub_apply]; rw [inelasticCollisionOp_def]; ring) measurableSet_Ioc)
    have hi2 : IntervalIntegrable (fun s ↦ φ' s * E v) volume 0 t :=
      hφ'_cont.continuousOn.intervalIntegrable.mul_const (E v)
    dsimp only [u, w]
    rw [intervalIntegral.integral_sub hi1 hi2, hE_int_t, h.init v]
    linarith
  have hu0 : ∀ᵐ v ∂volume, u 0 v ≤ 0 := by
    filter_upwards [hf₀_bd] with v hv
    dsimp only [u]; rw [h.init]
    have h1 : E v ≤ φ 0 * E v := le_mul_of_one_le_left (hE_pos v).le hφ_zero
    linarith
  have hu_ball : ∀ s ∈ Icc 0 T, ∀ᵐ v ∂volume, ‖v‖ ≤ R → u s v ≤ 0 := by
    intro s hs
    filter_upwards [hf_ball] with v hv hvR
    have hC_le : C₁ ≤ E v := by
      have ha_le : a * ‖v‖ ^ 2 ≤ a * R ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvR 2) ha.le
      calc C₁ = Real.exp (Real.log C₁) := (Real.exp_log hC₁).symm
        _ ≤ Real.exp (-a * ‖v‖ ^ 2 + b) := Real.exp_le_exp.mpr (by linarith)
    dsimp only [u]
    linarith [hv s hs, show C₁ * φ s ≤ φ s * E v from
      (mul_comm C₁ (φ s)).trans_le (mul_le_mul_of_nonneg_left hC_le (hφ_pos s hs).le)]
  have hw_le : ∀ s ∈ Icc 0 T, ∀ᵐ v ∂volume, R < ‖v‖ → w s v ≤ collOp α (f s) (u s) v := by
    intro s hs
    filter_upwards [hgain_ae] with v hv hvR
    have hdom := hcoll_dom s hs v hvR
    have hφE_meas : Measurable fun z : R3 ↦ φ s * E z := measurable_const.mul hE_meas
    have hφE_nn (z : R3) : 0 ≤ φ s * E z := mul_nonneg (hφ_pos s hs).le (hE_pos z).le
    have hφE_gain : gainLI α (fun z ↦ ofR (f s z)) (fun z ↦ ofR (φ s * E z)) v < ⊤ := by
      rw [inelasticGainLIntegral_ofReal_mul_const_right (hφ_pos s hs).le v]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdom.1
    have hsub := inelasticCollisionOp_sub_right hα0 (h.measurable_time_slice s)
      (h.measurable_time_slice s) hφE_meas (h.nonneg s hs.1) (h.nonneg s hs.1) hφE_nn
      (hv s hs) hφE_gain
    have hconst := inelasticCollisionOp_mul_const_right α (φ s) (f s) E v
    have hneg1 : 0 ≤ -(φ s * collOp α (f s) E v) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hφ_pos s hs).le hdom.2)
    have hneg2 : 0 ≤ φ' s * E v := mul_nonneg (hφ'_nn s hs) (hE_pos v).le
    dsimp only [w, u]
    change collOp α (f s) (f s) v - φ' s * E v ≤
      collOp α (f s) (fun z ↦ f s z - φ s * E z) v
    rw [hsub, hconst]; linarith
  have hcmp := lemma_3_1 hα0 h.measurable hu_meas (fun s hs v ↦ h.nonneg s hs.1 v)
    (h.bdd_L1_2 T hT) hu_L12 hw_int hmild hu0 hu_ball hw_le T ⟨hT, le_rfl⟩
  exact hcmp.mono fun v hv ↦ sub_nonpos.mp hv

/-- Interval-restricted Maxwellian barrier comparison principle on `[0, T_max)`: lifts spatial ball
control, `lemma_3_2_repaired_uniform` exterior nonpositivity on `[0, T_max)`, and `lemma_3_1` on
`[0, q]` (`q < T_max`) to a single velocity-full-measure set holding for all `t ∈ [0, T_max)`. -/
theorem maxwellian_barrier_comparison_on {α a b R C₁ : ℝ} (T_max : ℝ) (hT_max : 0 < T_max)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : 0 < a) (hC₁ : 0 < C₁) {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ}
    (h₀ : IsNormalizedInitialDatum f₀) (h : IsInelasticBoltzmannSolution α f₀ f)
    (hb_init : a * R ^ 2 + Real.log C₁ ≤ b)
    (hf₀_bd : ∀ᵐ v ∂volume, f₀ v ≤ Real.exp (-a * ‖v‖ ^ 2 + b))
    (hcoll_dom : ∀ s ∈ Ico 0 T_max, ∀ v₁ : R3, R < ‖v₁‖ →
      gainLI α (fun w ↦ ofR (f s w)) (fun w ↦ ofR (Real.exp (-a * ‖w‖ ^ 2 + b))) v₁ < ⊤ ∧
        collOp α (f s) (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ ≤ 0)
    (hgain_ae : ∀ᵐ v ∂volume, ∀ s ∈ Ico 0 T_max,
      gainLI α (fun w ↦ ofR (f s w)) (fun w ↦ ofR (f s w)) v < ⊤)
    {φ φ' : ℝ → ℝ} (hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hφ'_cont : Continuous φ')
    (hφ_zero : 1 ≤ φ 0) (hφ_pos : ∀ s ∈ Ico 0 T_max, 0 < φ s)
    (hφ'_nn : ∀ s ∈ Ico 0 T_max, 0 ≤ φ' s)
    (hf_ball : ∀ᵐ v ∂volume, ∀ s ∈ Ico 0 T_max, f s v ≤ C₁ * φ s) :
    ∀ᵐ v ∂volume, ∀ t ∈ Ico 0 T_max, f t v ≤ φ t * Real.exp (-a * ‖v‖ ^ 2 + b) := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦
    (hφ_deriv t).continuousAt
  refine ae_Ico_nonneg_of_ae_rat_continuous hT_max h (fun v ↦ hφ_cont.mul continuous_const)
    fun q hq hqT ↦ ?_
  have hsub {s : ℝ} (hs : s ∈ Icc 0 (q : ℝ)) : s ∈ Ico 0 T_max := ⟨hs.1, hs.2.trans_lt hqT⟩
  exact maxwellian_barrier_comparison_at hα0 hα1 ha hC₁ (Rat.cast_nonneg.mpr hq) h₀ h hb_init
    hf₀_bd (fun s hs ↦ hcoll_dom s (hsub hs)) (hgain_ae.mono fun v hv s hs ↦ hv s (hsub hs))
    hφ_deriv hφ'_cont hφ_zero (fun s hs ↦ hφ_pos s (hsub hs)) (fun s hs ↦ hφ'_nn s (hsub hs))
    (hf_ball.mono fun v hv s hs ↦ hv s (hsub hs))

/-- Uniform-in-time Maxwellian barrier comparison principle: lifts spatial ball control,
`lemma_3_2_repaired_uniform` exterior nonpositivity, and `lemma_3_1` on `[0, T]` to a single
velocity-full-measure set holding simultaneously for all `t ≥ 0`. -/
theorem maxwellian_barrier_comparison {α a b R C₁ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : 0 < a)
    (hC₁ : 0 < C₁) {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f) (hb_init : a * R ^ 2 + Real.log C₁ ≤ b)
    (hf₀_bd : ∀ᵐ v ∂volume, f₀ v ≤ Real.exp (-a * ‖v‖ ^ 2 + b))
    (hcoll_dom : ∀ s ≥ 0, ∀ v₁ : R3, R < ‖v₁‖ →
      gainLI α (fun w ↦ ofR (f s w)) (fun w ↦ ofR (Real.exp (-a * ‖w‖ ^ 2 + b))) v₁ < ⊤ ∧
        collOp α (f s) (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ ≤ 0)
    (hgain_ae : ∀ᵐ v ∂volume, ∀ s ≥ 0,
      gainLI α (fun w ↦ ofR (f s w)) (fun w ↦ ofR (f s w)) v < ⊤)
    {φ φ' : ℝ → ℝ} (hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hφ'_cont : Continuous φ')
    (hφ_zero : 1 ≤ φ 0) (hφ_pos : ∀ s ≥ 0, 0 < φ s) (hφ'_nn : ∀ s ≥ 0, 0 ≤ φ' s)
    (hf_ball : ∀ᵐ v ∂volume, ∀ s ≥ 0, f s v ≤ C₁ * φ s) :
    ∀ᵐ v ∂volume, ∀ t ≥ 0, f t v ≤ φ t * Real.exp (-a * ‖v‖ ^ 2 + b) := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦
    (hφ_deriv t).continuousAt
  refine ae_all_nonneg_of_ae_rat_continuous h (fun v ↦ hφ_cont.mul continuous_const) fun q hq ↦ ?_
  exact maxwellian_barrier_comparison_at hα0 hα1 ha hC₁ (Rat.cast_nonneg.mpr hq) h₀ h hb_init
    hf₀_bd (fun s hs ↦ hcoll_dom s hs.1) (hgain_ae.mono fun v hv s hs ↦ hv s hs.1) hφ_deriv
    hφ'_cont hφ_zero (fun s hs ↦ hφ_pos s hs.1) (fun s hs ↦ hφ'_nn s hs.1)
    (hf_ball.mono fun v hv s hs ↦ hv s hs.1)

/-! ### 3. Main Maxwellian Upper Bound (Theorem 1.2) and Remark 1.3 -/

private lemma maxwellian_upper_setup {a₀ : ℝ} (c₀ : ℝ) (ha₀ : 0 < a₀) :
    ∃ a ∈ Ioo 0 a₀, ∃ K₂ > 0, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∀ {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ},
        IsNormalizedInitialDatum f₀ → IsInelasticBoltzmannSolution α f₀ f →
        (∀ᵐ v ∂volume, f₀ v ≤ Real.exp (-a₀ * ‖v‖ ^ 2 + c₀)) →
        (∀ t ≥ 0, Integrable (fun v ↦ f t v * Real.exp (2 * a * ‖v‖ ^ 2)) volume ∧
          (∫ v, f t v * Real.exp (2 * a * ‖v‖ ^ 2)) ≤ K₂) ∧
        (∀ᵐ v ∂volume, ∀ t ≥ 0, f t v ≤ C₁ * min ((1 + t) ^ 3 / (1 + ‖v‖))
          (Real.exp (C₂ * (1 / α ^ 2 - 1) * t) / (1 + ‖v‖) ^ 2)) ∧
        (∀ᵐ v ∂volume, ∀ s ≥ 0,
          gainLI α (fun w ↦ ofR (f s w)) (fun w ↦ ofR (f s w)) v < ⊤) := by
  let I₀ : ℝ := Real.exp c₀ * ∫ v : R3, Real.exp (-(a₀ / 2) * ‖v‖ ^ 2)
  obtain ⟨a₁, ha₁, K₂, hK₂, hgauss_u⟩ :=
    exists_uniform_gaussian_moment_bound_of_le (I₀ := I₀) (half_pos ha₀)
  obtain ⟨L_max, hL_max, h_mem_u⟩ := memWeightedLp_top_of_le_exp_bound (a₀ := a₀) (c₀ := c₀)
    (s := 3) ha₀
  obtain ⟨C₁, hC₁, C₂, hC₂, h_linfty_u⟩ :=
    theorem_1_1_i_ge_zero_of_bounds (s := 3) (H_max := c₀) (L_max := L_max) (by norm_num) hL_max
  obtain ⟨K₁_g, hK₁_g, K₂_g, hK₂_g, hgain_u⟩ :=
    ae_gainLI_self_lt_top_of_bounds (s := 3) (H_max := c₀) (L_max := L_max) (by norm_num) hL_max
  let a : ℝ := min (a₀ / 2) (a₁ / 2)
  have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
  have ha_lt : a < a₀ := (min_le_left _ _).trans_lt (by linarith)
  have h2a_le : 2 * a ≤ a₁ := by
    have := min_le_right (a₀ / 2) (a₁ / 2); dsimp only [a]; linarith
  refine ⟨a, ⟨ha_pos, ha_lt⟩, K₂, hK₂, C₁, hC₁, C₂, hC₂,
    fun {α} hα0 hα1 {f₀ f} h₀ h hf₀_maxw ↦ ?_⟩
  have hinit_gauss : Integrable (fun v : R3 ↦ f₀ v * Real.exp ((a₀ / 2) * ‖v‖ ^ 2)) volume := by
    refine ((integrable_exp_neg_mul_norm_sq (by positivity : 0 < a₀ / 2)).const_mul
      (Real.exp c₀)).mono' (h₀.measurable.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2))).measurable).aestronglyMeasurable ?_
    filter_upwards [hf₀_maxw] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (h₀.nonneg v) (Real.exp_pos _).le)]
    calc f₀ v * Real.exp (a₀ / 2 * ‖v‖ ^ 2)
        ≤ Real.exp (-a₀ * ‖v‖ ^ 2 + c₀) * Real.exp (a₀ / 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le
      _ = Real.exp c₀ * Real.exp (-(a₀ / 2) * ‖v‖ ^ 2) := by
          rw [← Real.exp_add, show -a₀ * ‖v‖ ^ 2 + c₀ + a₀ / 2 * ‖v‖ ^ 2 =
            c₀ + -(a₀ / 2) * ‖v‖ ^ 2 by ring, Real.exp_add]
  have hinit_le_I₀ : (∫ v : R3, f₀ v * Real.exp ((a₀ / 2) * ‖v‖ ^ 2)) ≤ I₀ := by
    refine (integral_mono_ae hinit_gauss ((integrable_exp_neg_mul_norm_sq
      (half_pos ha₀)).const_mul (Real.exp c₀)) ?_).trans_eq (integral_const_mul _ _)
    filter_upwards [hf₀_maxw] with v hv
    calc f₀ v * Real.exp (a₀ / 2 * ‖v‖ ^ 2)
        ≤ Real.exp (-a₀ * ‖v‖ ^ 2 + c₀) * Real.exp (a₀ / 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le
      _ = Real.exp c₀ * Real.exp (-(a₀ / 2) * ‖v‖ ^ 2) := by
          rw [← Real.exp_add, show -a₀ * ‖v‖ ^ 2 + c₀ + a₀ / 2 * ‖v‖ ^ 2 =
            c₀ + -(a₀ / 2) * ‖v‖ ^ 2 by ring, Real.exp_add]
  have hgauss := hgauss_u hα0 hα1 h h₀ hinit_gauss hinit_le_I₀
  obtain ⟨hf₀_top, hL_le⟩ := h_mem_u h₀.measurable h₀.nonneg hf₀_maxw
  have hH_le : boltzmannEntropy f₀ ≤ c₀ := by
    have hH₀_int : Integrable (fun v : R3 ↦ f₀ v * Real.log (f₀ v)) volume :=
      (integrable_mul_log_of_memWeightedLp_top h₀.measurable h₀.nonneg h₀.memWeightedLp_one_two
        (hf₀_top.mono_exponent (by norm_num : (0 : ℝ) ≤ 3))).1
    have hpt : (fun v : R3 ↦ f₀ v * Real.log (f₀ v)) ≤ᵐ[volume] fun v ↦ f₀ v * c₀ := by
      filter_upwards [hf₀_maxw] with v hv
      rcases eq_or_lt_of_le (h₀.nonneg v) with h0 | hpos
      · simp [← h0]
      · have hle_exp : f₀ v ≤ Real.exp c₀ :=
          hv.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v‖]))
        exact mul_le_mul_of_nonneg_left
          ((Real.log_le_log hpos hle_exp).trans_eq (Real.log_exp c₀)) hpos.le
    calc boltzmannEntropy f₀ = ∫ v : R3, f₀ v * Real.log (f₀ v) := boltzmannEntropy_def f₀
      _ ≤ ∫ v : R3, f₀ v * c₀ := integral_mono_ae hH₀_int (h₀.integrable.mul_const c₀) hpt
      _ = c₀ := by rw [integral_mul_const, h₀.integral_eq_one, one_mul]
  have h_linfty := h_linfty_u hα0 hα1 h₀ h hf₀_top hL_le hH_le
  have hgain_ae_bd := hgain_u hα0 hα1 h₀ h hf₀_top hL_le hH_le
  have hgain_ae : ∀ᵐ v ∂volume, ∀ s ≥ 0,
      gainLI α (fun w ↦ ofR (f s w)) (fun w ↦ ofR (f s w)) v < ⊤ :=
    hgain_ae_bd.mono fun v hv s hs ↦ (hv s hs).1.trans_lt ENNReal.ofReal_lt_top
  have hexp_2a (t : ℝ) (ht : 0 ≤ t) :
      Integrable (fun v ↦ f t v * Real.exp (2 * a * ‖v‖ ^ 2)) volume ∧
        (∫ v, f t v * Real.exp (2 * a * ‖v‖ ^ 2)) ≤ K₂ := by
    have hpt (v : R3) : f t v * Real.exp (2 * a * ‖v‖ ^ 2) ≤ f t v * Real.exp (a₁ * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2a_le
        (sq_nonneg _))) (h.nonneg t ht v)
    have hint : Integrable (fun v ↦ f t v * Real.exp (2 * a * ‖v‖ ^ 2)) volume :=
      (hgauss t ht).1.mono' ((h.measurable_time_slice t).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2))).measurable).aestronglyMeasurable
        (ae_of_all _ fun v ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (h.nonneg t ht v) (Real.exp_pos _).le)]
          exact hpt v)
    exact ⟨hint, (integral_mono hint (hgauss t ht).1 hpt).trans (hgauss t ht).2⟩
  exact ⟨hexp_2a, h_linfty, hgain_ae⟩

/-- **Theorem 1.2 (with `α`-uniform decay rate `a` and growth rate `C`)** (`\label{thm_upper}`):
for fixed `a₀ > 0` and `c₀ : ℝ`, provides `a ∈ (0, a₀)` and `C > 0` strictly independent of
`α ∈ (0, 1]`, `f₀`, and `f`, together with `b : ℝ` (which depends on `α < 1` via
`lemma_3_2_inelastic_full` beyond `(0, T_α)`), yielding the global-in-time Maxwellian bound. -/
theorem theorem_1_2_uniform_a_C {a₀ c₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ a ∈ Ioo 0 a₀, ∃ C > 0, ∀ {α : ℝ}, 0 < α → α ≤ 1 →
      ∀ {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ}, IsNormalizedInitialDatum f₀ →
      IsInelasticBoltzmannSolution α f₀ f →
      (∀ᵐ v ∂volume, f₀ v ≤ Real.exp (-a₀ * ‖v‖ ^ 2 + c₀)) →
      ∃ b : ℝ, ∀ᵐ v ∂volume, ∀ t > 0,
        f t v ≤ min ((1 + t) ^ 3) (Real.exp (C * (1 / α ^ 2 - 1) * t)) *
          Real.exp (-a * ‖v‖ ^ 2 + b) := by
  obtain ⟨a, ha, K₂, hK₂, C₁, hC₁, C₂, hC₂, hsetup⟩ := maxwellian_upper_setup c₀ ha₀
  have ha_pos : 0 < a := ha.1
  refine ⟨a, ha, C₂, hC₂, fun {α} hα0 hα1 {f₀ f} h₀ h hf₀_maxw ↦ ?_⟩
  obtain ⟨hexp_2a, h_linfty, hgain_ae⟩ := hsetup hα0 hα1 h₀ h hf₀_maxw
  have hR_dom : ∃ R > 0, ∀ (s : ℝ), 0 ≤ s → ∀ (b : ℝ) (v₁ : R3), R < ‖v₁‖ →
      gainLI α (fun w ↦ ofR (f s w)) (fun w ↦ ofR (Real.exp (-a * ‖w‖ ^ 2 + b))) v₁ < ⊤ ∧
        collOp α (f s) (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b)) v₁ ≤ 0 := by
    rcases lt_or_eq_of_le hα1 with hα_lt | rfl
    · obtain ⟨R, hR, h_dom⟩ := lemma_3_2_inelastic_full hα0 hα_lt ha_pos hK₂
      exact ⟨R, hR, fun s hs b v₁ hv₁ ↦ h_dom (h.measurable_time_slice s) (h.nonneg s hs)
        (h.integral_eq_one h₀ hs) (h.integral_mul_coord_eq_zero h₀ hs)
        (hexp_2a s hs).1 (hexp_2a s hs).2 b v₁ hv₁⟩
    · obtain ⟨R, hR, h_dom⟩ := lemma_3_2_repaired_uniform (L := C₁) ha_pos hK₂ hC₁.le
      refine ⟨R, hR, fun s hs b v₁ hv₁ ↦ h_dom zero_lt_one le_rfl (h.measurable_time_slice s)
        (h.nonneg s hs) (h.integral_eq_one h₀ hs) (h.integral_mul_coord_eq_zero h₀ hs)
        (hexp_2a s hs).1 (hexp_2a s hs).2 (fun _ ↦ ?_) b v₁ hv₁⟩
      filter_upwards [h_linfty] with w hw
      have h1 := (hw s hs).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁.le)
      simp only [one_pow, div_one, sub_self, mul_zero, zero_mul, Real.exp_zero] at h1
      exact h1.trans (mul_le_of_le_one_right hC₁.le ((div_le_one (by positivity)).mpr
        (by have : 0 ≤ ‖w‖ := norm_nonneg w; nlinarith)))
  obtain ⟨R, _, hcoll_dom⟩ := hR_dom
  let b : ℝ := max c₀ (a * R ^ 2 + Real.log C₁)
  have hb_c₀ : c₀ ≤ b := le_max_left _ _
  have hb_init : a * R ^ 2 + Real.log C₁ ≤ b := le_max_right _ _
  have hf₀_bd : ∀ᵐ v ∂volume, f₀ v ≤ Real.exp (-a * ‖v‖ ^ 2 + b) := by
    filter_upwards [hf₀_maxw] with v hv
    exact hv.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v‖, ha.2]))
  have hφ1_deriv (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ (1 + τ) ^ 3) (3 * (1 + t) ^ 2) t := by
    have h1 := (hasDerivAt_pow 3 (1 + t)).comp t ((hasDerivAt_id t).const_add 1)
    convert h1 using 1 <;> [rfl; ring]
  have hpoly : ∀ᵐ v ∂volume, ∀ t ≥ 0, f t v ≤ (1 + t) ^ 3 * Real.exp (-a * ‖v‖ ^ 2 + b) := by
    refine maxwellian_barrier_comparison hα0 hα1 ha_pos hC₁ h₀ h hb_init hf₀_bd
      (fun s hs v₁ hv₁ ↦ hcoll_dom s hs b v₁ hv₁) hgain_ae
      hφ1_deriv (continuous_const.mul ((continuous_const.add continuous_id).pow 2))
      (by norm_num) (fun s hs ↦ by positivity) (fun s hs ↦ by positivity) ?_
    filter_upwards [h_linfty] with v hv s hs
    exact (hv s hs).trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
      (div_le_self (by positivity) (by linarith [norm_nonneg v]))) hC₁.le)
  let r : ℝ := C₂ * (1 / α ^ 2 - 1)
  have hα_sub : 0 ≤ 1 / α ^ 2 - 1 :=
    sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hα0)).mpr (by nlinarith))
  have hr_nn : 0 ≤ r := mul_nonneg hC₂.le hα_sub
  have hφ2_deriv (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ Real.exp (r * τ)) (Real.exp (r * t) * r) t := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_exp (r * t)).comp t ((hasDerivAt_id t).const_mul r)
  have hexp : ∀ᵐ v ∂volume, ∀ t ≥ 0, f t v ≤ Real.exp (r * t) * Real.exp (-a * ‖v‖ ^ 2 + b) := by
    refine maxwellian_barrier_comparison hα0 hα1 ha_pos hC₁ h₀ h hb_init hf₀_bd
      (fun s hs v₁ hv₁ ↦ hcoll_dom s hs b v₁ hv₁) hgain_ae
      hφ2_deriv ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const) (by simp) (fun _ _ ↦ Real.exp_pos _)
      (fun s _ ↦ mul_nonneg (Real.exp_pos _).le hr_nn) ?_
    filter_upwards [h_linfty] with v hv s hs
    exact (hv s hs).trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (div_le_self (Real.exp_pos _).le (by nlinarith [norm_nonneg v]))) hC₁.le)
  refine ⟨b, ?_⟩
  filter_upwards [hpoly, hexp] with v hv1 hv2 t ht
  exact (le_min (hv1 t ht.le) (hv2 t ht.le)).trans_eq
    (min_mul_of_nonneg _ _ (Real.exp_pos _).le).symm

/-- **Theorem 1.2** (`\label{thm_upper}`): global-in-time Maxwellian pointwise upper bound for any
`0 < α ≤ 1` and normalized initial datum satisfying `f₀(v) ≤ exp (-a₀ ‖v‖² + c₀)` a.e. -/
theorem theorem_1_2 {α a₀ c₀ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ha₀ : 0 < a₀)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f)
    (hf₀_maxw : ∀ᵐ v ∂volume, f₀ v ≤ Real.exp (-a₀ * ‖v‖ ^ 2 + c₀)) :
    ∃ a ∈ Ioo 0 a₀, ∃ b : ℝ, ∃ C > 0, ∀ᵐ v ∂volume, ∀ t > 0,
      f t v ≤ min ((1 + t) ^ 3) (Real.exp (C * (1 / α ^ 2 - 1) * t)) *
        Real.exp (-a * ‖v‖ ^ 2 + b) :=
  let ⟨a, ha, C, hC, hmain⟩ := theorem_1_2_uniform_a_C (c₀ := c₀) ha₀
  let ⟨b, hb⟩ := hmain hα0 hα1 h₀ h hf₀_maxw
  ⟨a, ha, b, C, hC, hb⟩

/-- **Uniform Remark 1.3** (Maxwellian bound on `(0, T_α)` with `ā, bbar` strictly independent of
`α, f₀, f`): for fixed `a₀ > 0` and `c₀ : ℝ`, provides `ā ∈ (0, a₀)` and `bbar : ℝ` depending only
on `a₀, c₀` such that every normalized solution with `f₀(v) ≤ exp(-a₀ ‖v‖² + c₀)` a.e. satisfies
`f(t, v) ≤ exp(-ā ‖v‖² + bbar)` for `0 < t < α² / (1 - α²)` across all `α ∈ (0, 1)`. -/
theorem remark_1_3_maxwellian_uniform {a₀ c₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ a ∈ Ioo 0 a₀, ∃ b : ℝ, ∀ {α : ℝ}, 0 < α → α < 1 →
      ∀ {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ}, IsNormalizedInitialDatum f₀ →
      IsInelasticBoltzmannSolution α f₀ f →
      (∀ᵐ v ∂volume, f₀ v ≤ Real.exp (-a₀ * ‖v‖ ^ 2 + c₀)) →
      ∀ᵐ v ∂volume, ∀ t ∈ Ioo (0 : ℝ) (α ^ 2 / (1 - α ^ 2)),
        f t v ≤ Real.exp (-a * ‖v‖ ^ 2 + b) := by
  obtain ⟨a, ha, K₂, hK₂, C₁, hC₁, C₂, hC₂, hsetup⟩ := maxwellian_upper_setup c₀ ha₀
  let L_unif : ℝ := C₁ * Real.exp C₂
  have hL_pos : 0 < L_unif := mul_pos hC₁ (Real.exp_pos _)
  obtain ⟨R, _, h_dom⟩ := lemma_3_2_repaired_uniform ha.1 hK₂ hL_pos.le
  let b₀ : ℝ := max c₀ (a * R ^ 2 + Real.log L_unif)
  have hb₀_c₀ : c₀ ≤ b₀ := le_max_left _ _
  have hb₀_init : a * R ^ 2 + Real.log L_unif ≤ b₀ := le_max_right _ _
  refine ⟨a, ha, b₀ + C₂, fun {α} hα0 hα1 {f₀ f} h₀ h hf₀_maxw ↦ ?_⟩
  obtain ⟨hexp_2a, h_linfty, hgain_ae⟩ := hsetup hα0 hα1.le h₀ h hf₀_maxw
  have h1mα : 0 < 1 - α ^ 2 := sub_pos.mpr (by nlinarith)
  let T_max : ℝ := α ^ 2 / (1 - α ^ 2)
  have hT_max : 0 < T_max := div_pos (sq_pos_of_pos hα0) h1mα
  have hrate {s : ℝ} (hs : s < T_max) : (1 / α ^ 2 - 1) * s ≤ 1 := by
    rw [show (1 / α ^ 2 - 1) * s = s * ((1 - α ^ 2) / α ^ 2) by field_simp [hα0.ne']]
    calc s * ((1 - α ^ 2) / α ^ 2) ≤ T_max * ((1 - α ^ 2) / α ^ 2) :=
          mul_le_mul_of_nonneg_right hs.le (by positivity)
      _ = 1 := by dsimp only [T_max]; field_simp [hα0.ne', h1mα.ne']
  have h_unif_ball : ∀ᵐ v ∂volume, ∀ s ∈ Ico 0 T_max, f s v ≤ L_unif := by
    filter_upwards [h_linfty] with v hv s hs
    have hexp_le : Real.exp (C₂ * (1 / α ^ 2 - 1) * s) ≤ Real.exp C₂ :=
      Real.exp_le_exp.mpr (by rw [mul_assoc]; exact mul_le_of_le_one_right hC₂.le (hrate hs.2))
    have h1 := (hv s hs.1).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁.le)
    have h2 : Real.exp (C₂ * (1 / α ^ 2 - 1) * s) / (1 + ‖v‖) ^ 2 ≤ Real.exp C₂ :=
      (div_le_self (Real.exp_pos _).le (by nlinarith [norm_nonneg v])).trans hexp_le
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₁.le)
  have hcoll_dom : ∀ s ∈ Ico 0 T_max, ∀ v₁ : R3, R < ‖v₁‖ →
      gainLI α (fun w ↦ ofR (f s w)) (fun w ↦ ofR (Real.exp (-a * ‖w‖ ^ 2 + b₀))) v₁ < ⊤ ∧
        collOp α (f s) (fun w ↦ Real.exp (-a * ‖w‖ ^ 2 + b₀)) v₁ ≤ 0 := by
    intro s hs v₁ hv₁
    refine h_dom hα0 hα1.le (h.measurable_time_slice s) (h.nonneg s hs.1)
      (h.integral_eq_one h₀ hs.1) (h.integral_mul_coord_eq_zero h₀ hs.1)
      (hexp_2a s hs.1).1 (hexp_2a s hs.1).2 (fun _ ↦ ?_) b₀ v₁ hv₁
    exact h_unif_ball.mono fun w hw ↦ hw s hs
  have hf₀_bd : ∀ᵐ v ∂volume, f₀ v ≤ Real.exp (-a * ‖v‖ ^ 2 + b₀) := by
    filter_upwards [hf₀_maxw] with v hv
    exact hv.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v‖, ha.2]))
  let r : ℝ := C₂ * (1 / α ^ 2 - 1)
  have hα_sub : 0 ≤ 1 / α ^ 2 - 1 :=
    sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hα0)).mpr (by nlinarith))
  have hr_nn : 0 ≤ r := mul_nonneg hC₂.le hα_sub
  have hφ_deriv (t : ℝ) : HasDerivAt (fun τ : ℝ ↦ Real.exp (r * τ)) (Real.exp (r * t) * r) t := by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_exp (r * t)).comp t ((hasDerivAt_id t).const_mul r)
  have hexp : ∀ᵐ v ∂volume, ∀ t ∈ Ico 0 T_max,
      f t v ≤ Real.exp (r * t) * Real.exp (-a * ‖v‖ ^ 2 + b₀) := by
    refine maxwellian_barrier_comparison_on T_max hT_max hα0 hα1.le ha.1 hL_pos h₀ h hb₀_init
      hf₀_bd hcoll_dom (hgain_ae.mono fun v hv s hs ↦ hv s hs.1) hφ_deriv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const)
      (by simp) (fun _ _ ↦ Real.exp_pos _) (fun s _ ↦ mul_nonneg (Real.exp_pos _).le hr_nn) ?_
    filter_upwards [h_unif_ball] with v hv s hs
    exact (hv s hs).trans (le_mul_of_one_le_right hL_pos.le
      (Real.one_le_exp (mul_nonneg hr_nn hs.1)))
  filter_upwards [hexp] with v hv t ht
  have hexp_le : Real.exp (r * t) ≤ Real.exp C₂ := Real.exp_le_exp.mpr (by
    dsimp only [r]; rw [mul_assoc]; exact mul_le_of_le_one_right hC₂.le (hrate ht.2))
  calc f t v ≤ Real.exp (r * t) * Real.exp (-a * ‖v‖ ^ 2 + b₀) := hv t ⟨ht.1.le, ht.2⟩
    _ ≤ Real.exp C₂ * Real.exp (-a * ‖v‖ ^ 2 + b₀) :=
        mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
    _ = Real.exp (-a * ‖v‖ ^ 2 + (b₀ + C₂)) := by rw [← Real.exp_add]; congr 1; ring

/-- **Remark 1.3** (Maxwellian bound on `(0, T_α)`): for `0 < α < 1` and
`T_α = α ^ 2 / (1 - α ^ 2)`, any normalized solution with `f₀(v) ≤ exp (-a₀ ‖v‖² + c₀)` a.e.
is bounded uniformly on `(0, T_α)` by a single Maxwellian `exp (-ā ‖v‖² + bbar)`. -/
theorem remark_1_3_maxwellian {α a₀ c₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha₀ : 0 < a₀)
    {f₀ : R3 → ℝ} {f : ℝ → R3 → ℝ} (h₀ : IsNormalizedInitialDatum f₀)
    (h : IsInelasticBoltzmannSolution α f₀ f)
    (hf₀_maxw : ∀ᵐ v ∂volume, f₀ v ≤ Real.exp (-a₀ * ‖v‖ ^ 2 + c₀)) :
    ∃ a ∈ Ioo 0 a₀, ∃ b : ℝ, ∀ᵐ v ∂volume, ∀ t ∈ Ioo (0 : ℝ) (α ^ 2 / (1 - α ^ 2)),
      f t v ≤ Real.exp (-a * ‖v‖ ^ 2 + b) :=
  let ⟨a, ha, b, hmain⟩ := remark_1_3_maxwellian_uniform (c₀ := c₀) ha₀
  ⟨a, ha, b, hmain hα0 hα1 h₀ h hf₀_maxw⟩

/-! ### 4. Joint Intended-Domain and Strictly Inelastic (`α = 1 / 2`) Non-Vacuity -/

/-- Simultaneous non-vacuity check on `unitNormalizedMaxwellian` (`α = 1`, `s = 3`): verifies
that all hypotheses of `theorem_1_1`, `corollary_1_1`, and `theorem_1_2` are jointly inhabited
on a genuine non-degenerate 3D Boltzmann solution, yielding infinite cooling time together with the
pointwise and Maxwellian upper bounds. -/
theorem joint_main_theorems_nonvacuous_unitNormalizedMaxwellian :
    0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ (2 : ℝ) < 3 ∧
      IsNormalizedInitialDatum unitNormalizedMaxwellian ∧
      IsInelasticBoltzmannSolution 1 unitNormalizedMaxwellian (fun _ ↦ unitNormalizedMaxwellian) ∧
      MemWeightedLp ⊤ 3 unitNormalizedMaxwellian ∧
      (∀ v : R3, unitNormalizedMaxwellian v ≤ Real.exp (-(3 / 2 : ℝ) * ‖v‖ ^ 2 +
        Real.log ((3 / (2 * Real.pi)) ^ (3 / 2 : ℝ)))) ∧
      coolingTime (fun _ ↦ unitNormalizedMaxwellian) = ⊤ ∧
      (∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
        (∀ᵐ v ∂volume, ∀ t > 0, unitNormalizedMaxwellian v ≤
          C₁ * min ((1 + t) ^ 3 / (1 + ‖v‖))
            (Real.exp (C₂ * (1 / (1 : ℝ) ^ 2 - 1) * t) / (1 + ‖v‖) ^ 2)) ∧
        (∀ᵐ v ∂volume, v ≠ 0 → ∀ t > 0, unitNormalizedMaxwellian v ≤
          C₃ * min ((1 + t) / ‖v‖ ^ 2)
            (Real.exp (C₂ * (1 / (1 : ℝ) ^ 2 - 1) * t) / (1 + ‖v‖) ^ 2))) ∧
      (∃ a ∈ Ioo 0 (3 / 2 : ℝ), ∃ b : ℝ, ∃ C > 0,
        ∀ᵐ v ∂volume, ∀ t > 0, unitNormalizedMaxwellian v ≤
          min ((1 + t) ^ 3) (Real.exp (C * (1 / (1 : ℝ) ^ 2 - 1) * t)) *
            Real.exp (-a * ‖v‖ ^ 2 + b)) := by
  have h₀ := isNormalizedInitialDatum_unitNormalizedMaxwellian
  have hsol := isInelasticBoltzmannSolution_one_unitNormalizedMaxwellian
  have htop := memWeightedLp_top_unitNormalizedMaxwellian 3
  have hmaxw : ∀ v : R3, unitNormalizedMaxwellian v ≤ Real.exp (-(3 / 2 : ℝ) * ‖v‖ ^ 2 +
      Real.log ((3 / (2 * Real.pi)) ^ (3 / 2 : ℝ))) := fun v ↦ by
    rw [unitNormalizedMaxwellian_def, Real.exp_add, mul_comm, Real.exp_log (by positivity)]
  refine ⟨zero_lt_one, le_rfl, by norm_num, h₀, hsol, htop, hmaxw,
    corollary_1_1 zero_lt_one le_rfl (by norm_num : (2 : ℝ) < 3) h₀ hsol htop,
    theorem_1_1 zero_lt_one le_rfl (by norm_num : (2 : ℝ) < 3) h₀ hsol htop,
    theorem_1_2 zero_lt_one le_rfl (by norm_num : (0 : ℝ) < 3 / 2) h₀ hsol (ae_of_all _ hmaxw)⟩

/-- Strictly inelastic (`α = 1 / 2`) non-vacuity check on `unitNormalizedMaxwellian`: constructively
inhabits `lemma_3_2_inelastic`, `lemma_3_2_repaired_uniform`, `pi_mul_norm_le_inelasticLossFreq`,
`integral_inelasticGainOp_self_mul_inv_norm_sub_le`,
`integral_inelasticGainOp_self_planeMeasure_le`, `lemma_2_8_general`, and `lemma_2_8_init` at
the strictly dissipative restitution coefficient `α = 1 / 2`. -/
theorem inelastic_estimates_nonvacuous_half :
    let f := unitNormalizedMaxwellian
    IsNormalizedInitialDatum f ∧
      (∃ R > 0, ∀ (b : ℝ) (v₁ : R3), R < ‖v₁‖ →
        collOp (1 / 2) f (fun w ↦ Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2 + b)) v₁ ≤ 0) ∧
      (∃ R > 0, ∀ (b : ℝ) (v₁ : R3), R < ‖v₁‖ →
        gainLI (1 / 2) (fun w ↦ ofR (f w))
            (fun w ↦ ofR (Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2 + b))) v₁ < ⊤ ∧
          collOp (1 / 2) f (fun w ↦ Real.exp (-(1 / 2 : ℝ) * ‖w‖ ^ 2 + b)) v₁ ≤ 0) ∧
      (∀ v₁ : R3, Real.pi * ‖v₁‖ ≤ lossF f v₁) ∧
      (∀ v : R3, (∫ v₁, gainOp (1 / 2) f f v₁ * ‖v - v₁‖⁻¹) ≤
        4 * Real.pi * weightedLpNorm 1 0 f ^ 2) ∧
      (∀ {P u : R3}, u ≠ 0 →
        (∫ x, gainOp (1 / 2) f f x ∂planeMeasure P u) ≤
          2 * Real.pi * weightedLpNorm 1 0 f ^ 2) ∧
      (∀ v : R3, Integrable (fun v₁ ↦ f v₁ * ‖v - v₁‖⁻¹) volume ∧
        (∫ v₁, f v₁ * ‖v - v₁‖⁻¹) ≤
          2 * max ((∫ v₁, f v₁) + 2 * Real.pi * weightedLpNorm ⊤ 0 f)
            (2 * (∫ v₁, f v₁) + (Real.pi / 2) * weightedLpNorm ⊤ 0 f +
              8 * (∫ v₁, f v₁ * (1 + ‖v₁‖ ^ 2))) * (1 + ‖v‖)⁻¹) ∧
      (∃ C > 0, ∀ v : R3, Integrable (fun v₁ ↦ f v₁ * ‖v - v₁‖⁻¹) volume ∧
        (∫ v₁, f v₁ * ‖v - v₁‖⁻¹) ≤ C * (1 + ‖v‖)⁻¹) := by
  let f := unitNormalizedMaxwellian
  have h₀ : IsNormalizedInitialDatum f := isNormalizedInitialDatum_unitNormalizedMaxwellian
  have hf₀ : MemWeightedLp ⊤ 0 f := memWeightedLp_top_unitNormalizedMaxwellian 0
  have hf_exp_int : Integrable (fun v : R3 ↦ f v * Real.exp (2 * (1 / 2 : ℝ) * ‖v‖ ^ 2)) volume :=
    ((integrable_exp_neg_mul_norm_sq (a := 1 / 2) (by norm_num)).const_mul
      ((3 / (2 * Real.pi)) ^ (3 / 2 : ℝ))).congr (ae_of_all _ fun v ↦ by
        dsimp only [f]; rw [unitNormalizedMaxwellian_def, mul_assoc, ← Real.exp_add]
        congr 2; ring)
  let C_exp : ℝ := (∫ v : R3, f v * Real.exp (2 * (1 / 2 : ℝ) * ‖v‖ ^ 2)) + 1
  have hC_exp_pos : 0 < C_exp := add_pos_of_nonneg_of_pos (integral_nonneg fun v ↦
    mul_nonneg (h₀.nonneg v) (Real.exp_pos _).le) zero_lt_one
  have hC_exp_le : (∫ v : R3, f v * Real.exp (2 * (1 / 2 : ℝ) * ‖v‖ ^ 2)) ≤ C_exp := by
    dsimp only [C_exp]; linarith
  have h_inelastic := lemma_3_2_inelastic (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) hC_exp_pos
    h₀.measurable h₀.nonneg h₀.integral_eq_one h₀.integral_mul_coord_eq_zero hf_exp_int hC_exp_le
  obtain ⟨R, hR, h_unif⟩ := lemma_3_2_repaired_uniform (by norm_num : (0 : ℝ) < 1 / 2) hC_exp_pos
    le_rfl
  have hL11 : Integrable (fun vStar : R3 ↦ (1 + ‖vStar‖) * f vStar) volume :=
    (h₀.integrable.add h₀.integrable_mul_norm).congr
      (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  have hL12 : Integrable (fun v : R3 ↦ f v * (1 + ‖v‖ ^ 2)) volume :=
    (h₀.integrable.add h₀.integrable_mul_norm_sq).congr
      (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  refine ⟨h₀, h_inelastic, ⟨R, hR, fun b v₁ hv₁ ↦ h_unif (by norm_num) (by norm_num)
    h₀.measurable h₀.nonneg h₀.integral_eq_one h₀.integral_mul_coord_eq_zero hf_exp_int
    hC_exp_le (fun h ↦ absurd h (lt_irrefl _)) b v₁ hv₁⟩,
    fun v₁ ↦ pi_mul_norm_le_inelasticLossFreq h₀.measurable h₀.nonneg h₀.integral_eq_one
      h₀.integral_mul_coord_eq_zero hL11 v₁,
    fun v ↦ ?_,
    fun {P u} hu ↦ integral_inelasticGainOp_self_planeMeasure_le (by norm_num : (0 : ℝ) < 1 / 2)
      hu h₀.measurable h₀.nonneg h₀.integrable,
    fun v ↦ lemma_2_8_general h₀.measurable h₀.nonneg hL12 hf₀ v,
    lemma_2_8_init h₀ hf₀⟩
  have hriesz := integral_inelasticGainOp_self_mul_inv_norm_sub_le (by norm_num : (0 : ℝ) < 1 / 2)
    h₀.measurable h₀.nonneg h₀.integrable v
  simpa only [norm_sub_rev] using hriesz

end Papers.arxiv_2406_15077
end

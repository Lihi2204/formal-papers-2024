module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.Moments
public import Papers.arxiv_2408_05514.T2Kernel

import Mathlib.Probability.Independence.Integration

/-!
# U-Statistic Parameter Identities and Hoeffding Variance Decomposition

Formalizes the pairwise covariance identities `psi2Param_eq_var` and `psi1Param_eq_cov`, the
exact variance formulas `variance_hatU_eq` and `variance_uStatU_eq`, and the `L²` Hájek
projection identity `integral_uStatU_sub_thetaU_sub_hatU_sq_eq`.

## Main declarations

* `psi2Param_eq_var`, `psi1Param_eq_cov`: U-statistic variance parameters as pairwise and
  single-overlap kernel covariances.
* `integral_hatU_eq_zero`, `integral_uStatU_eq_thetaU`: expectations of `Û` and `U`.
* `variance_hatU_eq`, `variance_uStatU_eq`: exact Hoeffding variance formulas (`eqn:hatUvar`,
  `eq:varu`).
* `integrable_uStatU_sub_thetaU_sub_hatU_sq`, `integral_uStatU_sub_thetaU_sub_hatU_sq_eq`:
  `L²` orthogonal residual identity `E[(U - θ - Û)²] = Var(U) - Var(Û)`.

## Source correspondence

Formalizes `eqn:hatUvar` and `eq:varu` in
`JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

section HoeffdingVariances

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma memLp_of_integrable_abs_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {r : ℕ} (hr : 0 < r) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ r) μ) : MemLp f (r : ℝ≥0∞) μ := by
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  have hrtop : (r : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top r
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop hf_meas, ENNReal.toReal_natCast]
  have hlt : ∫⁻ ω, ‖f ω‖ₑ ^ (r : ℝ) ∂μ < ⊤ := by
    have heq : (fun ω ↦ ‖f ω‖ₑ ^ (r : ℝ)) = fun ω ↦ ENNReal.ofReal (|f ω| ^ r) :=
      funext fun ω ↦ by
        rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs,
          ENNReal.ofReal_pow (abs_nonneg _)]
    rw [heq]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦
      pow_nonneg (abs_nonneg _) r)).mp hf_int.hasFiniteIntegral
  exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mpr hlt


theorem abs_h1Proj_obsVec_le (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₁ : EuclideanSpace ℝ (Fin (p k)),
      |h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) x₁| ≤
        C * (1 + ‖x₁‖ ^ 4) := by
  let α : ℝ := |1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2|
  let β : ℝ := |2 * ((n k : ℝ) - 2) / (n k : ℝ)|
  let c₀ : ℝ := |(1 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) * nu (S k) 1 ^ 2 -
    2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * nu (S k) 2|
  let opS : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S k)‖
  let C : ℝ := α * (2 + 2 * nu (S k) 1 ^ 2 + c₀) + β * (opS + |nu (S k) 2|)
  refine ⟨C, by positivity, fun x₁ ↦ ?_⟩
  rw [h1Proj_eq h k x₁]
  have h1 : (‖x₁‖ ^ 2 - nu (S k) 1) ^ 2 ≤ 2 * ‖x₁‖ ^ 4 + 2 * nu (S k) 1 ^ 2 := by
    nlinarith [sq_nonneg (‖x₁‖ ^ 2 + nu (S k) 1)]
  have h2 : |⟪x₁, (S k).toEuclideanLin x₁⟫_ℝ| ≤ opS * ‖x₁‖ ^ 2 := by
    calc |⟪x₁, (S k).toEuclideanLin x₁⟫_ℝ|
        ≤ ‖x₁‖ * ‖(S k).toEuclideanLin x₁‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x₁‖ * (opS * ‖x₁‖) :=
          mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S k)).le_opNorm x₁)
            (norm_nonneg _)
      _ = opS * ‖x₁‖ ^ 2 := by ring
  have hsq_le : ‖x₁‖ ^ 2 ≤ 1 + ‖x₁‖ ^ 4 := by
    nlinarith [sq_nonneg (‖x₁‖ ^ 2 - 1)]
  have hsub1 : |(‖x₁‖ ^ 2 - nu (S k) 1) ^ 2 +
      (1 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) * nu (S k) 1 ^ 2 -
      2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * nu (S k) 2| ≤
      2 * ‖x₁‖ ^ 4 + 2 * nu (S k) 1 ^ 2 + c₀ := by
    have htri := abs_add_le ((‖x₁‖ ^ 2 - nu (S k) 1) ^ 2)
      ((1 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) * nu (S k) 1 ^ 2 -
        2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * nu (S k) 2)
    rw [abs_of_nonneg (sq_nonneg (‖x₁‖ ^ 2 - nu (S k) 1))] at htri
    rw [add_sub_assoc]
    linarith [htri]
  have hsub2 : |⟪x₁, (S k).toEuclideanLin x₁⟫_ℝ - nu (S k) 2| ≤
      opS * (1 + ‖x₁‖ ^ 4) + |nu (S k) 2| := by
    have htri := abs_sub ⟪x₁, (S k).toEuclideanLin x₁⟫_ℝ (nu (S k) 2)
    have hop_nn : 0 ≤ opS := norm_nonneg _
    nlinarith
  have htri_main := abs_sub
    ((1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
      ((‖x₁‖ ^ 2 - nu (S k) 1) ^ 2 +
        (1 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) * nu (S k) 1 ^ 2 -
        2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * nu (S k) 2))
    ((2 * ((n k : ℝ) - 2) / (n k : ℝ)) * (⟪x₁, (S k).toEuclideanLin x₁⟫_ℝ - nu (S k) 2))
  rw [abs_mul, abs_mul] at htri_main
  have hm1 := mul_le_mul_of_nonneg_left hsub1 (abs_nonneg _ : 0 ≤ α)
  have hm2 := mul_le_mul_of_nonneg_left hsub2 (abs_nonneg _ : 0 ≤ β)
  have hnorm4 : 0 ≤ ‖x₁‖ ^ 4 := by positivity
  have hc0_nn : 0 ≤ c₀ := abs_nonneg _
  have hnu2_nn : 0 ≤ |nu (S k) 2| := abs_nonneg _
  have hop_nn : 0 ≤ opS := norm_nonneg _
  have hα_nn : 0 ≤ α := abs_nonneg _
  have hβ_nn : 0 ≤ β := abs_nonneg _
  have hpart1 : 2 * ‖x₁‖ ^ 4 + 2 * nu (S k) 1 ^ 2 + c₀ ≤
      (2 + 2 * nu (S k) 1 ^ 2 + c₀) * (1 + ‖x₁‖ ^ 4) := by
    nlinarith [sq_nonneg (nu (S k) 1)]
  have hpart2 : opS * (1 + ‖x₁‖ ^ 4) + |nu (S k) 2| ≤
      (opS + |nu (S k) 2|) * (1 + ‖x₁‖ ^ 4) := by
    nlinarith
  calc |(1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
          ((‖x₁‖ ^ 2 - nu (S k) 1) ^ 2 +
            (1 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) * nu (S k) 1 ^ 2 -
            2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * nu (S k) 2) -
        (2 * ((n k : ℝ) - 2) / (n k : ℝ)) * (⟪x₁, (S k).toEuclideanLin x₁⟫_ℝ - nu (S k) 2)|
      ≤ α * (2 * ‖x₁‖ ^ 4 + 2 * nu (S k) 1 ^ 2 + c₀) +
          β * (opS * (1 + ‖x₁‖ ^ 4) + |nu (S k) 2|) := by linarith
    _ ≤ α * ((2 + 2 * nu (S k) 1 ^ 2 + c₀) * (1 + ‖x₁‖ ^ 4)) +
          β * ((opS + |nu (S k) 2|) * (1 + ‖x₁‖ ^ 4)) := by gcongr
    _ = C * (1 + ‖x₁‖ ^ 4) := by dsimp only [C]; ring

theorem abs_hKernel_le (n : ℕ) {p : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin p),
      |hKernel n x₁ x₂| ≤ C * (1 + ‖x₁‖ ^ 4 + ‖x₂‖ ^ 4) := by
  let α : ℝ := |1 / 2 - 2 * ((n : ℝ) - 2) / (n : ℝ) ^ 2|
  let β : ℝ := |2 * ((n : ℝ) - 2) / (n : ℝ)|
  refine ⟨2 * α + β, by positivity, fun x₁ x₂ ↦ ?_⟩
  rw [hKernel_def]
  have htri := abs_sub
    ((1 / 2 - 2 * ((n : ℝ) - 2) / (n : ℝ) ^ 2) * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2) ^ 2)
    ((2 * ((n : ℝ) - 2) / (n : ℝ)) * ⟪x₁, x₂⟫_ℝ ^ 2)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)),
    abs_of_nonneg (sq_nonneg ⟪x₁, x₂⟫_ℝ)] at htri
  have h1 : (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2) ^ 2 ≤ 2 * (‖x₁‖ ^ 4 + ‖x₂‖ ^ 4) := by
    nlinarith [sq_nonneg (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2)]
  have h2 : ⟪x₁, x₂⟫_ℝ ^ 2 ≤ ‖x₁‖ ^ 4 + ‖x₂‖ ^ 4 := by
    have hcs : |⟪x₁, x₂⟫_ℝ| ≤ ‖x₁‖ * ‖x₂‖ := abs_real_inner_le_norm x₁ x₂
    have hsq : ⟪x₁, x₂⟫_ℝ ^ 2 ≤ ‖x₁‖ ^ 2 * ‖x₂‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    nlinarith [sq_nonneg (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2)]
  have hα_nn : 0 ≤ α := abs_nonneg _
  have hβ_nn : 0 ≤ β := abs_nonneg _
  dsimp only [α, β] at htri ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 hα_nn, mul_le_mul_of_nonneg_left h2 hβ_nn]

theorem memLp_h1Proj_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    MemLp (fun ω ↦ h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      (obsVec S u ξ k i ω)) (r : ℝ≥0∞) (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  obtain ⟨C, hC, hbound⟩ := abs_h1Proj_obsVec_le h k
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (obsVec S u ξ k i ω)) (P k) :=
    ((continuous_h1Proj_obsVec h k).measurable.comp_aemeasurable
      (h.aemeasurable_obsVec k i)).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ (2 * C) ^ r * (1 + ‖obsVec S u ξ k i ω‖ ^ (4 * r))) (P k) :=
    ((integrable_const 1).add
      (integrable_norm_pow_obsVec h k i (by omega : 4 * r ≤ 16))).const_mul _
  refine memLp_of_integrable_abs_pow (by omega) hmeas
    (hdom.mono' ((continuous_abs.pow r).comp_aestronglyMeasurable hmeas)
      (Eventually.of_forall fun ω ↦ ?_))
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  have hb := hbound (obsVec S u ξ k i ω)
  have hmax : (1 + ‖obsVec S u ξ k i ω‖ ^ 4) ^ r ≤
      (2 : ℝ) ^ r * (1 + ‖obsVec S u ξ k i ω‖ ^ (4 * r)) := by
    rcases le_total (‖obsVec S u ξ k i ω‖ ^ 4) 1 with hle | hge
    · calc (1 + ‖obsVec S u ξ k i ω‖ ^ 4) ^ r ≤ (2 : ℝ) ^ r :=
            pow_le_pow_left₀ (by positivity) (by linarith) r
        _ ≤ (2 : ℝ) ^ r * (1 + ‖obsVec S u ξ k i ω‖ ^ (4 * r)) :=
            le_mul_of_one_le_right (by positivity)
              (by linarith [pow_nonneg (norm_nonneg (obsVec S u ξ k i ω)) (4 * r)])
    · calc (1 + ‖obsVec S u ξ k i ω‖ ^ 4) ^ r ≤ (2 * ‖obsVec S u ξ k i ω‖ ^ 4) ^ r :=
            pow_le_pow_left₀ (by positivity) (by linarith) r
        _ = (2 : ℝ) ^ r * ‖obsVec S u ξ k i ω‖ ^ (4 * r) := by rw [mul_pow, ← pow_mul]
        _ ≤ (2 : ℝ) ^ r * (1 + ‖obsVec S u ξ k i ω‖ ^ (4 * r)) := by
            gcongr; linarith
  calc |h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (obsVec S u ξ k i ω)| ^ r
      ≤ (C * (1 + ‖obsVec S u ξ k i ω‖ ^ 4)) ^ r := pow_le_pow_left₀ (abs_nonneg _) hb r
    _ = C ^ r * (1 + ‖obsVec S u ξ k i ω‖ ^ 4) ^ r := mul_pow _ _ _
    _ ≤ C ^ r * ((2 : ℝ) ^ r * (1 + ‖obsVec S u ξ k i ω‖ ^ (4 * r))) :=
        mul_le_mul_of_nonneg_left hmax (pow_nonneg hC r)
    _ = (2 * C) ^ r * (1 + ‖obsVec S u ξ k i ω‖ ^ (4 * r)) := by rw [mul_pow]; ring

theorem integral_h1Proj_obsVec_eq_zero (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) :
    ∫ ω, h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      (obsVec S u ξ k i ω) ∂P k = 0 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  let X₀ := obsVec S u ξ k i₀
  have hid := ((h.identDistrib_obsVec k i).comp (continuous_h1Proj_obsVec h k).measurable)
  change ∫ ω, (h1Proj (n k) (p k) (P k) X₀ ∘ obsVec S u ξ k i) ω ∂P k = 0
  rw [hid.integral_eq]
  dsimp only [Function.comp_def]
  rw [← integral_map (h.aemeasurable_obsVec k i₀)
    (continuous_h1Proj_obsVec h k).aestronglyMeasurable]
  have hh1 : Integrable (h1Proj (n k) (p k) (P k) X₀) ((P k).map X₀) :=
    (integrable_map_measure (continuous_h1Proj_obsVec h k).aestronglyMeasurable
      (h.aemeasurable_obsVec k i₀)).mpr
      ((memLp_h1Proj_obsVec h k i₀ le_rfl (by decide)).integrable (by norm_num))
  have : IsProbabilityMeasure ((P k).map X₀) :=
    (Measure.isProbabilityMeasure_map_iff (h.aemeasurable_obsVec k i₀)).mpr ‹_›
  have hint_g : Integrable (fun x₁ ↦ ∫ x₂, hKernel (n k) x₁ x₂ ∂(P k).map X₀) ((P k).map X₀) := by
    have heq : (fun x₁ ↦ ∫ x₂, hKernel (n k) x₁ x₂ ∂(P k).map X₀) =
        fun x₁ ↦ h1Proj (n k) (p k) (P k) X₀ x₁ + thetaU (n k) (p k) (P k) X₀ :=
      funext fun x₁ ↦ by rw [h1Proj_def]; ring
    rw [heq]
    exact hh1.add (integrable_const _)
  simp_rw [h1Proj_def]
  rw [integral_sub hint_g (integrable_const _), ← thetaU_def, integral_const, probReal_univ,
    one_smul, sub_self]

theorem integral_h1Proj_map_eq_zero (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    ∫ x₁, h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) x₁
      ∂(P k).map (obsVec S u ξ k ⟨0, h.n_pos k⟩) = 0 := by
  rw [integral_map (h.aemeasurable_obsVec k _) (continuous_h1Proj_obsVec h k).aestronglyMeasurable]
  exact integral_h1Proj_obsVec_eq_zero h k _

theorem psi1Param_eq_variance_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) :
    Var[fun ω ↦ h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      (obsVec S u ξ k i ω); P k] =
      psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) := by
  have hid := ((h.identDistrib_obsVec k i).comp (continuous_h1Proj_obsVec h k).measurable)
  change Var[h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ∘ obsVec S u ξ k i; P k] = _
  rw [hid.variance_eq, psi1Param_def,
    variance_map (continuous_h1Proj_obsVec h k).aestronglyMeasurable.aemeasurable
      (h.aemeasurable_obsVec k _)]

theorem integrable_hKernel_prod_map (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    Integrable (fun q : EuclideanSpace ℝ (Fin (p k)) × EuclideanSpace ℝ (Fin (p k)) ↦
      |hKernel (n k) q.1 q.2| ^ r)
      (((P k).map (obsVec S u ξ k ⟨0, h.n_pos k⟩)).prod
        ((P k).map (obsVec S u ξ k ⟨0, h.n_pos k⟩))) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let μ₀ := (P k).map (obsVec S u ξ k ⟨0, h.n_pos k⟩)
  have hX₀_meas : AEMeasurable (obsVec S u ξ k ⟨0, h.n_pos k⟩) (P k) :=
    h.aemeasurable_obsVec k _
  have : IsProbabilityMeasure μ₀ := (Measure.isProbabilityMeasure_map_iff hX₀_meas).mpr ‹_›
  obtain ⟨C, hC, hb⟩ := abs_hKernel_le (p := p k) (n k)
  have hnorm_μ (m : ℕ) (hm : m ≤ 16) :
      Integrable (fun x : EuclideanSpace ℝ (Fin (p k)) ↦ ‖x‖ ^ m) μ₀ :=
    (integrable_map_measure ((continuous_norm.pow m).aestronglyMeasurable) hX₀_meas).mpr
      (integrable_norm_pow_obsVec h k _ hm)
  have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin (p k)) × EuclideanSpace ℝ (Fin (p k)) ↦
      (3 * C) ^ r * ((1 : ℝ) + ‖q.1‖ ^ (4 * r) + ‖q.2‖ ^ (4 * r))) (μ₀.prod μ₀) := by
    have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin (p k)) × EuclideanSpace ℝ (Fin (p k)) ↦
        (1 : ℝ)) (μ₀.prod μ₀) := integrable_const 1
    have h2 : Integrable (fun q : EuclideanSpace ℝ (Fin (p k)) × EuclideanSpace ℝ (Fin (p k)) ↦
        ‖q.1‖ ^ (4 * r)) (μ₀.prod μ₀) := (hnorm_μ (4 * r) (by omega)).comp_fst μ₀
    have h3 : Integrable (fun q : EuclideanSpace ℝ (Fin (p k)) × EuclideanSpace ℝ (Fin (p k)) ↦
        ‖q.2‖ ^ (4 * r)) (μ₀.prod μ₀) := (hnorm_μ (4 * r) (by omega)).comp_snd μ₀
    exact ((h1.add h2).add h3).const_mul _
  refine hdom.mono' (((continuous_abs.pow r).comp (continuous_hKernel (n k))).aestronglyMeasurable)
    (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) r)]
  have hq := hb q.1 q.2
  have h3_pow : (1 + ‖q.1‖ ^ 4 + ‖q.2‖ ^ 4) ^ r ≤
      (3 : ℝ) ^ r * (1 + ‖q.1‖ ^ (4 * r) + ‖q.2‖ ^ (4 * r)) := by
    interval_cases r
    · simp only [pow_one, mul_one]; linarith [pow_nonneg (norm_nonneg q.1) 4,
        pow_nonneg (norm_nonneg q.2) 4]
    · simp only [show 4 * 2 = 8 by rfl]
      nlinarith [sq_nonneg (‖q.1‖ ^ 4 - 1), sq_nonneg (‖q.2‖ ^ 4 - 1),
        sq_nonneg (‖q.1‖ ^ 4 - ‖q.2‖ ^ 4)]
  calc |hKernel (n k) q.1 q.2| ^ r
      ≤ (C * (1 + ‖q.1‖ ^ 4 + ‖q.2‖ ^ 4)) ^ r := pow_le_pow_left₀ (abs_nonneg _) hq r
    _ = C ^ r * (1 + ‖q.1‖ ^ 4 + ‖q.2‖ ^ 4) ^ r := mul_pow _ _ _
    _ ≤ C ^ r * ((3 : ℝ) ^ r * (1 + ‖q.1‖ ^ (4 * r) + ‖q.2‖ ^ (4 * r))) :=
        mul_le_mul_of_nonneg_left h3_pow (pow_nonneg hC r)
    _ = (3 * C) ^ r * (1 + ‖q.1‖ ^ (4 * r) + ‖q.2‖ ^ (4 * r)) := by rw [mul_pow]; ring

theorem map_pair_obsVec_eq_prod (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {i₁ i₂ : Fin (n k)} (h12 : i₁ ≠ i₂) :
    (P k).map (fun ω ↦ (obsVec S u ξ k i₁ ω, obsVec S u ξ k i₂ ω)) =
      ((P k).map (obsVec S u ξ k ⟨0, h.n_pos k⟩)).prod
        ((P k).map (obsVec S u ξ k ⟨0, h.n_pos k⟩)) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  rw [((h.iIndepFun_obsVec k).indepFun h12).map_prod_eq_prod_map_map
    (h.aemeasurable_obsVec k i₁) (h.aemeasurable_obsVec k i₂),
    (h.identDistrib_obsVec k i₁).map_eq, (h.identDistrib_obsVec k i₂).map_eq]

/-- For distinct observation indices `i₁ ≠ i₂`, `Var(h(x_{i₁}, x_{i₂})) = ψ₂`. -/
theorem psi2Param_eq_var (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ)
    {i₁ i₂ : Fin (n k)} (h12 : i₁ ≠ i₂) :
    Var[fun ω ↦ hKernel (n k) (obsVec S u ξ k i₁ ω) (obsVec S u ξ k i₂ ω); P k] =
      psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) := by
  rw [psi2Param_def, ← map_pair_obsVec_eq_prod h k h12,
    variance_map (measurable_hKernel (n k)).aemeasurable
      ((h.aemeasurable_obsVec k i₁).prodMk (h.aemeasurable_obsVec k i₂))]
  rfl

/-- For pairwise distinct indices `i₁, i₂, i₃`, `Cov(h(x_{i₁}, x_{i₂}), h(x_{i₁}, x_{i₃})) = ψ₁`. -/
theorem psi1Param_eq_cov (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ)
    {i₁ i₂ i₃ : Fin (n k)} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    cov[fun ω ↦ hKernel (n k) (obsVec S u ξ k i₁ ω) (obsVec S u ξ k i₂ ω),
        fun ω ↦ hKernel (n k) (obsVec S u ξ k i₁ ω) (obsVec S u ξ k i₃ ω); P k] =
      psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let E := EuclideanSpace ℝ (Fin (p k))
  let X := obsVec S u ξ k
  let X₀ := X ⟨0, h.n_pos k⟩
  let μ₀ : Measure E := (P k).map X₀
  have hX₀_meas : AEMeasurable X₀ (P k) := h.aemeasurable_obsVec k _
  have : IsProbabilityMeasure μ₀ := (Measure.isProbabilityMeasure_map_iff hX₀_meas).mpr ‹_›
  have hmem_pair {a b : Fin (n k)} (hab : a ≠ b) :
      MemLp (fun ω ↦ hKernel (n k) (X a ω) (X b ω)) 2 (P k) := by
    have h2_prod : Integrable (fun q : E × E ↦ |hKernel (n k) q.1 q.2| ^ 2) (μ₀.prod μ₀) :=
      integrable_hKernel_prod_map h k (r := 2) (by decide) le_rfl
    rw [← map_pair_obsVec_eq_prod h k hab] at h2_prod
    have hpair : AEMeasurable (fun ω ↦ (X a ω, X b ω)) (P k) :=
      (h.aemeasurable_obsVec k a).prodMk (h.aemeasurable_obsVec k b)
    have h2_P : Integrable (fun ω ↦ |hKernel (n k) (X a ω) (X b ω)| ^ 2) (P k) :=
      (integrable_map_measure
        (((continuous_abs.pow 2).comp (continuous_hKernel (n k))).aestronglyMeasurable)
        hpair).mp h2_prod
    exact memLp_of_integrable_abs_pow (by decide : 0 < 2)
      (((measurable_hKernel (n k)).comp_aemeasurable hpair).aestronglyMeasurable) h2_P
  have hmean_pair {a b : Fin (n k)} (hab : a ≠ b) :
      ∫ ω, hKernel (n k) (X a ω) (X b ω) ∂P k = thetaU (n k) (p k) (P k) X₀ := by
    have hpair : AEMeasurable (fun ω ↦ (X a ω, X b ω)) (P k) :=
      (h.aemeasurable_obsVec k a).prodMk (h.aemeasurable_obsVec k b)
    have hint1 : Integrable (fun q : E × E ↦ hKernel (n k) q.1 q.2) (μ₀.prod μ₀) :=
      (integrable_hKernel_prod_map h k le_rfl (by decide)).mono'
        (continuous_hKernel (n k)).aestronglyMeasurable
        (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs, pow_one])
    rw [← integral_map hpair (continuous_hKernel (n k)).aestronglyMeasurable,
      map_pair_obsVec_eq_prod h k hab, integral_prod _ hint1, thetaU_def]
  have hdisj : Disjoint ({i₁, i₂} : Finset (Fin (n k))) ({i₃} : Finset (Fin (n k))) := by
    rw [Finset.disjoint_singleton_right]
    simp [h13.symm, h23.symm]
  have hind_triple : IndepFun (fun ω ↦ (X i₁ ω, X i₂ ω)) (X i₃) (P k) := by
    have hfs := (h.iIndepFun_obsVec k).indepFun_finset₀ ({i₁, i₂} : Finset (Fin (n k)))
      ({i₃} : Finset (Fin (n k))) hdisj (fun j ↦ h.aemeasurable_obsVec k j)
    let φ₁ : (({i₁, i₂} : Finset (Fin (n k))) → E) → E × E :=
      fun f ↦ (f ⟨i₁, by simp⟩, f ⟨i₂, by simp⟩)
    let φ₂ : (({i₃} : Finset (Fin (n k))) → E) → E :=
      fun f ↦ f ⟨i₃, Finset.mem_singleton_self i₃⟩
    exact hfs.comp (by dsimp [φ₁]; fun_prop : Measurable φ₁)
      (by dsimp [φ₂]; fun_prop : Measurable φ₂)
  have htriple_meas : AEMeasurable (fun ω ↦ ((X i₁ ω, X i₂ ω), X i₃ ω)) (P k) :=
    ((h.aemeasurable_obsVec k i₁).prodMk (h.aemeasurable_obsVec k i₂)).prodMk
      (h.aemeasurable_obsVec k i₃)
  have hmap_triple :
      (P k).map (fun ω ↦ ((X i₁ ω, X i₂ ω), X i₃ ω)) = (μ₀.prod μ₀).prod μ₀ := by
    rw [hind_triple.map_prod_eq_prod_map_map
      ((h.aemeasurable_obsVec k i₁).prodMk (h.aemeasurable_obsVec k i₂))
      (h.aemeasurable_obsVec k i₃),
      map_pair_obsVec_eq_prod h k h12, (h.identDistrib_obsVec k i₃).map_eq]
  let Ψ : (E × E) × E → ℝ := fun r ↦ hKernel (n k) r.1.1 r.1.2 * hKernel (n k) r.1.1 r.2
  have hΨ_cont : Continuous Ψ :=
    ((continuous_hKernel (n k)).comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_fst))).mul
      ((continuous_hKernel (n k)).comp ((continuous_fst.comp continuous_fst).prodMk
        continuous_snd))
  have hΨ_int : Integrable Ψ ((μ₀.prod μ₀).prod μ₀) := by
    have hP_int : Integrable (fun ω ↦
        hKernel (n k) (X i₁ ω) (X i₂ ω) * hKernel (n k) (X i₁ ω) (X i₃ ω)) (P k) := by
      have hm12 := (hmem_pair h12).integrable_norm_pow (by decide)
      have hm13 := (hmem_pair h13).integrable_norm_pow (by decide)
      simp only [Real.norm_eq_abs, sq_abs] at hm12 hm13
      refine (hm12.add hm13).mono'
        ((hmem_pair h12).aestronglyMeasurable.mul (hmem_pair h13).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|hKernel (n k) (X i₁ ω) (X i₂ ω)| -
        |hKernel (n k) (X i₁ ω) (X i₃ ω)|),
        sq_abs (hKernel (n k) (X i₁ ω) (X i₂ ω)),
        sq_abs (hKernel (n k) (X i₁ ω) (X i₃ ω))]
    rw [← hmap_triple]
    exact (integrable_map_measure hΨ_cont.aestronglyMeasurable htriple_meas).mpr hP_int
  have hcross : ∫ ω, hKernel (n k) (X i₁ ω) (X i₂ ω) * hKernel (n k) (X i₁ ω) (X i₃ ω) ∂P k =
      (∫ x₁, (h1Proj (n k) (p k) (P k) X₀ x₁) ^ 2 ∂μ₀) +
        thetaU (n k) (p k) (P k) X₀ ^ 2 := by
    have hstep1 : ∫ ω, hKernel (n k) (X i₁ ω) (X i₂ ω) * hKernel (n k) (X i₁ ω) (X i₃ ω) ∂P k =
        ∫ r, Ψ r ∂((μ₀.prod μ₀).prod μ₀) := by
      rw [← hmap_triple, integral_map htriple_meas hΨ_cont.aestronglyMeasurable]
    rw [hstep1, integral_prod _ hΨ_int]
    have hinner1 (q : E × E) :
        ∫ x₃, Ψ (q, x₃) ∂μ₀ =
          hKernel (n k) q.1 q.2 * (h1Proj (n k) (p k) (P k) X₀ q.1 +
            thetaU (n k) (p k) (P k) X₀) := by
      dsimp only [Ψ]
      rw [integral_const_mul, h1Proj_def]; ring
    simp_rw [hinner1]
    have hslice_int : Integrable (fun q : E × E ↦
        hKernel (n k) q.1 q.2 * (h1Proj (n k) (p k) (P k) X₀ q.1 +
          thetaU (n k) (p k) (P k) X₀)) (μ₀.prod μ₀) := by
      simpa only [hinner1] using hΨ_int.integral_prod_left
    rw [integral_prod _ hslice_int]
    have hinner2 (x₁ : E) :
        ∫ x₂, hKernel (n k) x₁ x₂ *
            (h1Proj (n k) (p k) (P k) X₀ x₁ + thetaU (n k) (p k) (P k) X₀) ∂μ₀ =
          (h1Proj (n k) (p k) (P k) X₀ x₁) ^ 2 +
            2 * thetaU (n k) (p k) (P k) X₀ * h1Proj (n k) (p k) (P k) X₀ x₁ +
            thetaU (n k) (p k) (P k) X₀ ^ 2 := by
      rw [integral_mul_const, show ∫ x₂, hKernel (n k) x₁ x₂ ∂μ₀ =
        h1Proj (n k) (p k) (P k) X₀ x₁ + thetaU (n k) (p k) (P k) X₀ by rw [h1Proj_def]; ring]
      ring
    simp_rw [hinner2]
    have hh1_mem2 : MemLp (h1Proj (n k) (p k) (P k) X₀) 2 μ₀ := by
      rw [memLp_map_measure_iff (continuous_h1Proj_obsVec h k).aestronglyMeasurable hX₀_meas]
      exact memLp_h1Proj_obsVec h k _ (by decide) (by decide)
    have hh1_sq : Integrable (fun x₁ ↦ h1Proj (n k) (p k) (P k) X₀ x₁ ^ 2) μ₀ := by
      simpa only [Real.norm_eq_abs, sq_abs] using hh1_mem2.integrable_norm_pow (by decide)
    have hh1_int : Integrable (h1Proj (n k) (p k) (P k) X₀) μ₀ := hh1_mem2.integrable one_le_two
    have hfirst_add : Integrable (fun x₁ ↦ h1Proj (n k) (p k) (P k) X₀ x₁ ^ 2 +
        2 * thetaU (n k) (p k) (P k) X₀ * h1Proj (n k) (p k) (P k) X₀ x₁) μ₀ :=
      hh1_sq.add (hh1_int.const_mul _)
    rw [integral_add hfirst_add (integrable_const _),
      integral_add hh1_sq (hh1_int.const_mul _), integral_const_mul,
      integral_h1Proj_map_eq_zero h k, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  rw [covariance_eq_sub (hmem_pair h12) (hmem_pair h13)]
  dsimp only [Pi.mul_apply]
  rw [hcross, hmean_pair h12, hmean_pair h13, psi1Param_def,
    variance_of_integral_eq_zero (continuous_h1Proj_obsVec h k).measurable.aemeasurable
      (integral_h1Proj_map_eq_zero h k)]
  ring

theorem memLp_two_hKernel_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {i₁ i₂ : Fin (n k)} (h12 : i₁ ≠ i₂) :
    MemLp (fun ω ↦ hKernel (n k) (obsVec S u ξ k i₁ ω) (obsVec S u ξ k i₂ ω)) 2 (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let E := EuclideanSpace ℝ (Fin (p k))
  let X₀ := obsVec S u ξ k ⟨0, h.n_pos k⟩
  let μ₀ : Measure E := (P k).map X₀
  have h2_prod : Integrable (fun q : E × E ↦ |hKernel (n k) q.1 q.2| ^ 2) (μ₀.prod μ₀) :=
    integrable_hKernel_prod_map h k (r := 2) (by decide) le_rfl
  rw [← map_pair_obsVec_eq_prod h k h12] at h2_prod
  have hpair : AEMeasurable (fun ω ↦ (obsVec S u ξ k i₁ ω, obsVec S u ξ k i₂ ω)) (P k) :=
    (h.aemeasurable_obsVec k i₁).prodMk (h.aemeasurable_obsVec k i₂)
  have h2_P : Integrable (fun ω ↦
      |hKernel (n k) (obsVec S u ξ k i₁ ω) (obsVec S u ξ k i₂ ω)| ^ 2) (P k) :=
    (integrable_map_measure
      (((continuous_abs.pow 2).comp (continuous_hKernel (n k))).aestronglyMeasurable)
      hpair).mp h2_prod
  exact memLp_of_integrable_abs_pow (by decide : 0 < 2)
    (((measurable_hKernel (n k)).comp_aemeasurable hpair).aestronglyMeasurable) h2_P

private lemma integral_hKernel_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {i₁ i₂ : Fin (n k)} (h12 : i₁ ≠ i₂) :
    ∫ ω, hKernel (n k) (obsVec S u ξ k i₁ ω) (obsVec S u ξ k i₂ ω) ∂P k =
      thetaU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let X₀ := obsVec S u ξ k ⟨0, h.n_pos k⟩
  let μ₀ := (P k).map X₀
  have : IsProbabilityMeasure μ₀ :=
    (Measure.isProbabilityMeasure_map_iff (h.aemeasurable_obsVec k _)).mpr ‹_›
  have hint1 : Integrable (fun q : EuclideanSpace ℝ (Fin (p k)) ×
      EuclideanSpace ℝ (Fin (p k)) ↦ hKernel (n k) q.1 q.2) (μ₀.prod μ₀) :=
    (integrable_hKernel_prod_map h k le_rfl (by decide)).mono'
      (continuous_hKernel (n k)).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs, pow_one])
  have hpair : AEMeasurable (fun ω ↦ (obsVec S u ξ k i₁ ω, obsVec S u ξ k i₂ ω)) (P k) :=
    (h.aemeasurable_obsVec k i₁).prodMk (h.aemeasurable_obsVec k i₂)
  rw [← integral_map hpair (continuous_hKernel (n k)).aestronglyMeasurable,
    map_pair_obsVec_eq_prod h k h12, integral_prod _ hint1, thetaU_def]

private lemma indepFun_pair_singleton_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {i₁ i₂ l : Fin (n k)} (hl1 : l ≠ i₁) (hl2 : l ≠ i₂) :
    IndepFun (fun ω ↦ hKernel (n k) (obsVec S u ξ k i₁ ω) (obsVec S u ξ k i₂ ω))
      (fun ω ↦ h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (obsVec S u ξ k l ω)) (P k) := by
  have hdisj : Disjoint ({i₁, i₂} : Finset (Fin (n k))) ({l} : Finset (Fin (n k))) := by
    rw [Finset.disjoint_singleton_right]
    simp [hl1, hl2]
  have hfs := (h.iIndepFun_obsVec k).indepFun_finset₀ ({i₁, i₂} : Finset (Fin (n k)))
    ({l} : Finset (Fin (n k))) hdisj (fun j ↦ h.aemeasurable_obsVec k j)
  let E := EuclideanSpace ℝ (Fin (p k))
  let π₁ : (({i₁, i₂} : Finset (Fin (n k))) → E) → E × E :=
    fun f ↦ (f ⟨i₁, by simp⟩, f ⟨i₂, by simp⟩)
  have hπ₁ : Measurable π₁ :=
    (measurable_pi_apply (⟨i₁, by simp⟩ : ({i₁, i₂} : Finset (Fin (n k))))).prodMk
      (measurable_pi_apply (⟨i₂, by simp⟩ : ({i₁, i₂} : Finset (Fin (n k)))))
  have hm1 : Measurable (fun f : ({i₁, i₂} : Finset (Fin (n k))) → E ↦
      hKernel (n k) (f ⟨i₁, by simp⟩) (f ⟨i₂, by simp⟩)) :=
    (measurable_hKernel (n k)).comp hπ₁
  have hm2 : Measurable (fun f : ({l} : Finset (Fin (n k))) → E ↦
      h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (f ⟨l, Finset.mem_singleton_self l⟩)) :=
    (continuous_h1Proj_obsVec h k).measurable.comp
      (measurable_pi_apply (⟨l, Finset.mem_singleton_self l⟩ : ({l} : Finset (Fin (n k)))))
  exact hfs.comp hm1 hm2

private lemma indepFun_pair_pair_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {i₁ i₂ j₁ j₂ : Fin (n k)}
    (h11 : i₁ ≠ j₁) (h12 : i₁ ≠ j₂) (h21 : i₂ ≠ j₁) (h22 : i₂ ≠ j₂) :
    IndepFun (fun ω ↦ hKernel (n k) (obsVec S u ξ k i₁ ω) (obsVec S u ξ k i₂ ω))
      (fun ω ↦ hKernel (n k) (obsVec S u ξ k j₁ ω) (obsVec S u ξ k j₂ ω)) (P k) := by
  have hdisj : Disjoint ({i₁, i₂} : Finset (Fin (n k))) ({j₁, j₂} : Finset (Fin (n k))) := by
    rw [Finset.disjoint_left]; intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl <;> simp [h11, h12, h21, h22]
  have hfs := (h.iIndepFun_obsVec k).indepFun_finset₀ ({i₁, i₂} : Finset (Fin (n k)))
    ({j₁, j₂} : Finset (Fin (n k))) hdisj (fun j ↦ h.aemeasurable_obsVec k j)
  let E := EuclideanSpace ℝ (Fin (p k))
  let π₁ : (({i₁, i₂} : Finset (Fin (n k))) → E) → E × E :=
    fun f ↦ (f ⟨i₁, by simp⟩, f ⟨i₂, by simp⟩)
  let π₂ : (({j₁, j₂} : Finset (Fin (n k))) → E) → E × E :=
    fun f ↦ (f ⟨j₁, by simp⟩, f ⟨j₂, by simp⟩)
  have hπ₁ : Measurable π₁ :=
    (measurable_pi_apply (⟨i₁, by simp⟩ : ({i₁, i₂} : Finset (Fin (n k))))).prodMk
      (measurable_pi_apply (⟨i₂, by simp⟩ : ({i₁, i₂} : Finset (Fin (n k)))))
  have hπ₂ : Measurable π₂ :=
    (measurable_pi_apply (⟨j₁, by simp⟩ : ({j₁, j₂} : Finset (Fin (n k))))).prodMk
      (measurable_pi_apply (⟨j₂, by simp⟩ : ({j₁, j₂} : Finset (Fin (n k)))))
  exact hfs.comp ((measurable_hKernel (n k)).comp hπ₁) ((measurable_hKernel (n k)).comp hπ₂)

private lemma cov_hKernel_h1Proj_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {i₁ i₂ l : Fin (n k)} (h12 : i₁ ≠ i₂) :
    cov[fun ω ↦ hKernel (n k) (obsVec S u ξ k i₁ ω) (obsVec S u ξ k i₂ ω),
        fun ω ↦ h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
          (obsVec S u ξ k l ω); P k] =
      if l = i₁ ∨ l = i₂ then
        psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      else 0 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let E := EuclideanSpace ℝ (Fin (p k))
  let X := obsVec S u ξ k
  let X₀ := X ⟨0, h.n_pos k⟩
  let μ₀ : Measure E := (P k).map X₀
  have hX₀_meas : AEMeasurable X₀ (P k) := h.aemeasurable_obsVec k _
  have : IsProbabilityMeasure μ₀ := (Measure.isProbabilityMeasure_map_iff hX₀_meas).mpr ‹_›
  have hm12 := memLp_two_hKernel_obsVec h k h12
  have hml := memLp_h1Proj_obsVec h k l (r := 2) (by decide) (by decide)
  by_cases hl : l = i₁ ∨ l = i₂
  · simp only [hl, ↓reduceIte]
    have hcov_pair (a b : Fin (n k)) (hab : a ≠ b) :
        cov[fun ω ↦ hKernel (n k) (X a ω) (X b ω),
            fun ω ↦ h1Proj (n k) (p k) (P k) X₀ (X a ω); P k] =
          psi1Param (n k) (p k) (P k) X₀ := by
      have hpair : AEMeasurable (fun ω ↦ (X a ω, X b ω)) (P k) :=
        (h.aemeasurable_obsVec k a).prodMk (h.aemeasurable_obsVec k b)
      let Φ : E × E → ℝ := fun q ↦ hKernel (n k) q.1 q.2 * h1Proj (n k) (p k) (P k) X₀ q.1
      have hΦ_cont : Continuous Φ :=
        (continuous_hKernel (n k)).mul ((continuous_h1Proj_obsVec h k).comp continuous_fst)
      have hΦ_int : Integrable Φ (μ₀.prod μ₀) := by
        have hP_int : Integrable (fun ω ↦
            hKernel (n k) (X a ω) (X b ω) * h1Proj (n k) (p k) (P k) X₀ (X a ω)) (P k) := by
          have ha := memLp_two_hKernel_obsVec h k hab
          have hb := memLp_h1Proj_obsVec h k a (r := 2) (by decide) (by decide)
          refine (ha.integrable_sq.add hb.integrable_sq).mono'
            (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable)
            (Eventually.of_forall fun ω ↦ ?_)
          dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
          nlinarith [sq_nonneg (|hKernel (n k) (X a ω) (X b ω)| -
            |h1Proj (n k) (p k) (P k) X₀ (X a ω)|),
            sq_abs (hKernel (n k) (X a ω) (X b ω)),
            sq_abs (h1Proj (n k) (p k) (P k) X₀ (X a ω))]
        rw [← map_pair_obsVec_eq_prod h k hab]
        exact (integrable_map_measure hΦ_cont.aestronglyMeasurable hpair).mpr hP_int
      have hcross : ∫ ω, hKernel (n k) (X a ω) (X b ω) *
          h1Proj (n k) (p k) (P k) X₀ (X a ω) ∂P k = psi1Param (n k) (p k) (P k) X₀ := by
        calc ∫ ω, hKernel (n k) (X a ω) (X b ω) * h1Proj (n k) (p k) (P k) X₀ (X a ω) ∂P k
            = ∫ q : E × E, Φ q ∂(μ₀.prod μ₀) := by
              rw [← map_pair_obsVec_eq_prod h k hab,
                integral_map hpair hΦ_cont.aestronglyMeasurable]
          _ = ∫ x₁ : E, (∫ x₂ : E, hKernel (n k) x₁ x₂ *
                h1Proj (n k) (p k) (P k) X₀ x₁ ∂μ₀) ∂μ₀ := integral_prod _ hΦ_int
          _ = ∫ x₁ : E, (h1Proj (n k) (p k) (P k) X₀ x₁ ^ 2 +
                thetaU (n k) (p k) (P k) X₀ * h1Proj (n k) (p k) (P k) X₀ x₁) ∂μ₀ := by
              refine integral_congr_ae (Eventually.of_forall fun x₁ ↦ ?_)
              have hm : ∫ x₂ : E, hKernel (n k) x₁ x₂ * h1Proj (n k) (p k) (P k) X₀ x₁ ∂μ₀ =
                  (∫ x₂ : E, hKernel (n k) x₁ x₂ ∂μ₀) * h1Proj (n k) (p k) (P k) X₀ x₁ :=
                integral_mul_const _ _
              have hproj : ∫ x₂, hKernel (n k) x₁ x₂ ∂μ₀ =
                  h1Proj (n k) (p k) (P k) X₀ x₁ + thetaU (n k) (p k) (P k) X₀ := by
                rw [h1Proj_def]; ring
              dsimp only
              rw [hm, hproj]
              ring
          _ = psi1Param (n k) (p k) (P k) X₀ := by
              have hh1_mem : MemLp (h1Proj (n k) (p k) (P k) X₀) 2 μ₀ := by
                rw [memLp_map_measure_iff (continuous_h1Proj_obsVec h k).aestronglyMeasurable
                  hX₀_meas]
                exact memLp_h1Proj_obsVec h k _ (r := 2) (by decide) (by decide)
              rw [integral_add hh1_mem.integrable_sq ((hh1_mem.integrable one_le_two).const_mul _),
                integral_const_mul, integral_h1Proj_map_eq_zero h k, mul_zero, add_zero,
                psi1Param_def, variance_of_integral_eq_zero
                  (continuous_h1Proj_obsVec h k).measurable.aemeasurable
                  (integral_h1Proj_map_eq_zero h k)]
      rw [covariance_eq_sub (memLp_two_hKernel_obsVec h k hab)
        (memLp_h1Proj_obsVec h k a (r := 2) (by decide) (by decide))]
      dsimp only [Pi.mul_apply]
      rw [hcross, integral_h1Proj_obsVec_eq_zero h k a, mul_zero, sub_zero]
    rcases hl with hli1 | hli2
    · rw [hli1]; exact hcov_pair i₁ i₂ h12
    · rw [hli2]
      have hswap : (fun ω ↦ hKernel (n k) (X i₁ ω) (X i₂ ω)) =
          fun ω ↦ hKernel (n k) (X i₂ ω) (X i₁ ω) :=
        funext fun ω ↦ hKernel_symm (n k) (X i₁ ω) (X i₂ ω)
      rw [hswap]; exact hcov_pair i₂ i₁ h12.symm
  · simp only [hl, ↓reduceIte]
    push Not at hl
    exact (indepFun_pair_singleton_obsVec h k hl.1 hl.2).covariance_eq_zero hm12 hml

private lemma cov_hKernel_hKernel_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {i₁ i₂ j₁ j₂ : Fin (n k)} (h12 : i₁ ≠ i₂) (hj12 : j₁ ≠ j₂) :
    cov[fun ω ↦ hKernel (n k) (obsVec S u ξ k i₁ ω) (obsVec S u ξ k i₂ ω),
        fun ω ↦ hKernel (n k) (obsVec S u ξ k j₁ ω) (obsVec S u ξ k j₂ ω); P k] =
      if (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁) then
        psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      else if i₁ = j₁ ∨ i₁ = j₂ ∨ i₂ = j₁ ∨ i₂ = j₂ then
        psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      else 0 := by
  let X := obsVec S u ξ k
  by_cases hsame : (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)
  · simp only [hsame, ↓reduceIte]
    rcases hsame with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
    · rw [hi1, hi2,
        covariance_self (memLp_two_hKernel_obsVec h k hj12).aestronglyMeasurable.aemeasurable,
        psi2Param_eq_var h k hj12]
    · have hswap : (fun ω ↦ hKernel (n k) (X j₁ ω) (X j₂ ω)) =
          fun ω ↦ hKernel (n k) (X j₂ ω) (X j₁ ω) :=
        funext fun ω ↦ hKernel_symm (n k) (X j₁ ω) (X j₂ ω)
      rw [hi1, hi2, hswap,
        covariance_self (memLp_two_hKernel_obsVec h k hj12.symm).aestronglyMeasurable.aemeasurable,
        psi2Param_eq_var h k hj12.symm]
  · simp only [hsame, ↓reduceIte]
    by_cases h1 : i₁ = j₁ ∨ i₁ = j₂ ∨ i₂ = j₁ ∨ i₂ = j₂
    · simp only [h1, ↓reduceIte]
      rcases h1 with hij | hij | hij | hij
      · have hne2 : i₂ ≠ j₂ := fun h2 ↦ hsame (Or.inl ⟨hij, h2⟩)
        rw [hij]
        exact psi1Param_eq_cov h k (hij ▸ h12) hj12 hne2
      · have hne2 : i₂ ≠ j₁ := fun h2 ↦ hsame (Or.inr ⟨hij, h2⟩)
        have hswap : (fun ω ↦ hKernel (n k) (X j₁ ω) (X j₂ ω)) =
            fun ω ↦ hKernel (n k) (X j₂ ω) (X j₁ ω) :=
          funext fun ω ↦ hKernel_symm (n k) (X j₁ ω) (X j₂ ω)
        rw [hswap, hij]
        exact psi1Param_eq_cov h k (hij ▸ h12) hj12.symm hne2
      · have hne1 : i₁ ≠ j₂ := fun h2 ↦ hsame (Or.inr ⟨h2, hij⟩)
        have hswap : (fun ω ↦ hKernel (n k) (X i₁ ω) (X i₂ ω)) =
            fun ω ↦ hKernel (n k) (X i₂ ω) (X i₁ ω) :=
          funext fun ω ↦ hKernel_symm (n k) (X i₁ ω) (X i₂ ω)
        rw [hswap, hij]
        exact psi1Param_eq_cov h k (hij ▸ h12.symm) hj12 hne1
      · have hne1 : i₁ ≠ j₁ := fun h2 ↦ hsame (Or.inl ⟨h2, hij⟩)
        have hswap1 : (fun ω ↦ hKernel (n k) (X i₁ ω) (X i₂ ω)) =
            fun ω ↦ hKernel (n k) (X i₂ ω) (X i₁ ω) :=
          funext fun ω ↦ hKernel_symm (n k) (X i₁ ω) (X i₂ ω)
        have hswap2 : (fun ω ↦ hKernel (n k) (X j₁ ω) (X j₂ ω)) =
            fun ω ↦ hKernel (n k) (X j₂ ω) (X j₁ ω) :=
          funext fun ω ↦ hKernel_symm (n k) (X j₁ ω) (X j₂ ω)
        rw [hswap1, hswap2, hij]
        exact psi1Param_eq_cov h k (hij ▸ h12.symm) hj12.symm hne1
    · simp only [h1, ↓reduceIte]
      push Not at h1
      exact (indepFun_pair_pair_obsVec h k h1.1 h1.2.1 h1.2.2.1 h1.2.2.2).covariance_eq_zero
        (memLp_two_hKernel_obsVec h k h12) (memLp_two_hKernel_obsVec h k hj12)

private lemma memLp_finset_sum_pairs (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ)
    (s : Finset (Fin (n k))) :
    MemLp (fun ω ↦ ∑ q ∈ (s ×ˢ s).filter (fun q ↦ q.1 < q.2),
      hKernel (n k) (obsVec S u ξ k q.1 ω) (obsVec S u ξ k q.2 ω)) 2 (P k) :=
  MeasureTheory.memLp_finsetSum _ fun _ hq ↦
    memLp_two_hKernel_obsVec h k (Finset.mem_filter.mp hq).2.ne

private lemma sum_filter_lt_pairs {n : ℕ} (s : Finset (Fin n)) (g : Fin n → Fin n → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), g i j) =
      ∑ q ∈ (s ×ˢ s).filter (fun q ↦ q.1 < q.2), g q.1 q.2 := by
  classical
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]

private lemma memLp_two_uStatU (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) (hn4 : 4 ≤ n k) :
    MemLp (fun ω ↦ uStatU (sampleArr S u ξ k ω)) 2 (P k) := by
  classical
  have hpt : (fun ω ↦ uStatU (sampleArr S u ξ k ω)) =
      fun ω ↦ ((Nat.choose (n k / 2) 2 : ℕ) : ℝ)⁻¹ *
        ∑ q ∈ (secondHalf (n k) ×ˢ secondHalf (n k)).filter (fun q ↦ q.1 < q.2),
          hKernel (n k) (obsVec S u ξ k q.1 ω) (obsVec S u ξ k q.2 ω) :=
    funext fun ω ↦ by
      rw [uStatU_eq_sum_hKernel (h.n_even k) hn4]
      simp_rw [sampleArr_apply]
      rw [sum_filter_lt_pairs]
  rw [hpt]
  exact (memLp_finset_sum_pairs h k (secondHalf (n k))).const_mul _

private lemma memLp_two_hatU (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    MemLp (fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      (sampleArr S u ξ k ω)) 2 (P k) := by
  have hpt : (fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      (sampleArr S u ξ k ω)) = fun ω ↦ (2 / ((n k / 2 : ℕ) : ℝ)) *
      ∑ i ∈ secondHalf (n k), h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (obsVec S u ξ k i ω) :=
    funext fun ω ↦ by rw [hatU_def]; simp_rw [sampleArr_apply]
  rw [hpt]
  exact (MeasureTheory.memLp_finsetSum (secondHalf (n k)) fun i _ ↦
    memLp_h1Proj_obsVec h k i (r := 2) (by decide) (by decide)).const_mul _

/-- The Hájek projection `Û` has expectation zero under `P k`. -/
theorem integral_hatU_eq_zero (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    ∫ ω, hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      (sampleArr S u ξ k ω) ∂P k = 0 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  simp_rw [hatU_def, sampleArr_apply]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum (secondHalf (n k)) fun i _ ↦
    (memLp_h1Proj_obsVec h k i (r := 2) (by decide) (by decide)).integrable one_le_two]
  simp_rw [integral_h1Proj_obsVec_eq_zero h k, Finset.sum_const_zero, mul_zero]

/-- For `4 ≤ n k`, `E[uStatU] = θ`. -/
theorem integral_uStatU_eq_thetaU (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (hn4 : 4 ≤ n k) :
    ∫ ω, uStatU (sampleArr S u ξ k ω) ∂P k =
      thetaU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let s := secondHalf (n k)
  let m := n k / 2
  have hm2 : 2 ≤ m := by obtain ⟨r, hr⟩ := h.n_even k; dsimp [m]; omega
  have hcard : s.card = m := secondHalf_card (h.n_even k)
  have hchoose_pos : (0 : ℝ) < ((Nat.choose m 2 : ℕ) : ℝ) := by
    have h2c := two_mul_choose_two m
    have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    nlinarith
  let X := obsVec S u ξ k
  let X₀ := X ⟨0, h.n_pos k⟩
  have hint_pair : ∀ i ∈ s, ∀ j ∈ s.filter (fun j ↦ i < j),
      Integrable (fun ω ↦ hKernel (n k) (X i ω) (X j ω)) (P k) ∧
        ∫ ω, hKernel (n k) (X i ω) (X j ω) ∂P k = thetaU (n k) (p k) (P k) X₀ :=
    fun i _ j hj ↦ ⟨(memLp_two_hKernel_obsVec h k (Finset.mem_filter.mp hj).2.ne).integrable
      one_le_two, integral_hKernel_obsVec h k (Finset.mem_filter.mp hj).2.ne⟩
  simp_rw [uStatU_eq_sum_hKernel (h.n_even k) hn4, sampleArr_apply]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum s fun i hi ↦
    MeasureTheory.integrable_finsetSum _ fun j hj ↦ (hint_pair i hi j hj).1]
  have hsum : (∑ i ∈ s, ∫ ω, ∑ j ∈ s.filter (fun j ↦ i < j), hKernel (n k) (X i ω) (X j ω) ∂P k) =
      ((Nat.choose m 2 : ℕ) : ℝ) * thetaU (n k) (p k) (P k) X₀ := by
    have hrow : ∀ i ∈ s,
        (∫ ω, ∑ j ∈ s.filter (fun j ↦ i < j), hKernel (n k) (X i ω) (X j ω) ∂P k) =
          ((s.filter (fun j ↦ i < j)).card : ℝ) * thetaU (n k) (p k) (P k) X₀ := by
      intro i hi
      rw [MeasureTheory.integral_finsetSum _ fun j hj ↦ (hint_pair i hi j hj).1,
        Finset.sum_congr rfl fun j hj ↦ (hint_pair i hi j hj).2, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul, sum_card_lt_eq_choose, hcard]
  rw [hsum, inv_mul_cancel_left₀ hchoose_pos.ne']

/-- Exact variance of the Hájek projection: `Var(Û) = (4 / (n / 2)) ψ₁`. -/
theorem variance_hatU_eq (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      (sampleArr S u ξ k ω); P k] =
      (4 / ((n k / 2 : ℕ) : ℝ)) *
        psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let s := secondHalf (n k)
  let m := n k / 2
  have hm1 : 1 ≤ m := by
    obtain ⟨r, hr⟩ := h.n_even k; have hpos := h.n_pos k; dsimp [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hcard : s.card = m := secondHalf_card (h.n_even k)
  let X := obsVec S u ξ k
  let X₀ := X ⟨0, h.n_pos k⟩
  let f : Fin (n k) → Ω k → ℝ := fun i ω ↦ h1Proj (n k) (p k) (P k) X₀ (X i ω)
  have hf_mem : ∀ i ∈ s, MemLp (f i) 2 (P k) :=
    fun i _ ↦ memLp_h1Proj_obsVec h k i (r := 2) (by decide) (by decide)
  have hhat_eq : (fun ω ↦ hatU (n k) (p k) (P k) X₀ (sampleArr S u ξ k ω)) =
      fun ω ↦ (2 / (m : ℝ)) * (∑ i ∈ s, f i) ω := funext fun ω ↦ by
    rw [hatU_def, Finset.sum_apply]; simp only [sampleArr_apply, f, s, m]; rfl
  rw [hhat_eq, variance_const_mul, variance_sum' hf_mem]
  have hcov : ∀ i ∈ s, ∀ j ∈ s, cov[f i, f j; P k] =
      if i = j then psi1Param (n k) (p k) (P k) X₀ else 0 := by
    intro i hi j hj
    split_ifs with hij
    · subst hij
      rw [covariance_self (hf_mem i hi).aestronglyMeasurable.aemeasurable,
        psi1Param_eq_variance_obsVec h k i]
    · have hind := ((h.iIndepFun_obsVec k).indepFun hij).comp
        (continuous_h1Proj_obsVec h k).measurable (continuous_h1Proj_obsVec h k).measurable
      exact hind.covariance_eq_zero (hf_mem i hi) (hf_mem j hj)
  have hsum : (∑ i ∈ s, ∑ j ∈ s, cov[f i, f j; P k]) =
      (m : ℝ) * psi1Param (n k) (p k) (P k) X₀ := by
    have hrow : ∀ i ∈ s, (∑ j ∈ s, cov[f i, f j; P k]) = psi1Param (n k) (p k) (P k) X₀ := by
      intro i hi
      rw [Finset.sum_congr rfl fun j hj ↦ hcov i hi j hj, Finset.sum_ite_eq,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsum]
  dsimp only [m] at hm_pos ⊢
  field_simp [hm_pos.ne']
  ring

private lemma card_pairs_eq_choose {n : ℕ} (s : Finset (Fin n)) :
    (((s ×ˢ s).filter (fun q : Fin n × Fin n ↦ q.1 < q.2)).card : ℝ) =
      ((Nat.choose s.card 2 : ℕ) : ℝ) := by
  have h1 := sum_filter_lt_pairs s (fun _ _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  rw [← h1, sum_card_lt_eq_choose]

private lemma card_share_one_pairs {n : ℕ} {s : Finset (Fin n)} {q₁ : Fin n × Fin n}
    (hq₁ : q₁ ∈ (s ×ˢ s).filter (fun q ↦ q.1 < q.2)) :
    (((s ×ˢ s).filter (fun q ↦ q.1 < q.2)).filter
      (fun q₂ ↦ q₂ ≠ q₁ ∧ (q₁.1 = q₂.1 ∨ q₁.1 = q₂.2 ∨ q₁.2 = q₂.1 ∨ q₁.2 = q₂.2))).card =
      2 * (s.card - 2) := by
  classical
  set P := (s ×ˢ s).filter (fun q : Fin n × Fin n ↦ q.1 < q.2)
  set S₀ := (s.erase q₁.1).erase q₁.2
  have hmem1 : q₁.1 ∈ s := (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).1
  have hmem2 : q₁.2 ∈ s := (Finset.mem_product.mp (Finset.mem_filter.mp hq₁).1).2
  have hlt1 : q₁.1 < q₁.2 := (Finset.mem_filter.mp hq₁).2
  have hS₀_card : S₀.card = s.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hlt1.ne', hmem2⟩),
      Finset.card_erase_of_mem hmem1]
    omega
  let mk₁ : Fin n → Fin n × Fin n := fun x ↦ if q₁.1 < x then (q₁.1, x) else (x, q₁.1)
  let mk₂ : Fin n → Fin n × Fin n := fun x ↦ if q₁.2 < x then (q₁.2, x) else (x, q₁.2)
  have hsub1 : P.filter (fun q₂ ↦ q₂ ≠ q₁ ∧ (q₁.1 = q₂.1 ∨ q₁.1 = q₂.2)) = S₀.image mk₁ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_image, S₀, Finset.mem_erase,
      ne_eq, Prod.ext_iff, mk₁]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hne, h | h⟩
      · subst h
        refine ⟨b, ⟨fun hbq ↦ hne ⟨rfl, hbq⟩, hab.ne', hb⟩, ?_⟩
        simp only [hab, ↓reduceIte, and_self]
      · subst h
        refine ⟨a, ⟨fun h ↦ absurd (h ▸ hab) (lt_asymm hlt1), hab.ne, ha⟩, ?_⟩
        simp only [not_lt.mpr hab.le, ↓reduceIte, and_self]
    · rintro ⟨x, ⟨hx2, hx1, hxs⟩, heq⟩
      split_ifs at heq with hlt <;> rcases heq with ⟨rfl, rfl⟩
      · exact ⟨⟨⟨hmem1, hxs⟩, hlt⟩, fun h ↦ hx2 h.2, Or.inl rfl⟩
      · exact ⟨⟨⟨hxs, hmem1⟩, lt_of_le_of_ne (not_lt.mp hlt) hx1⟩, fun h ↦ hx1 h.1, Or.inr rfl⟩
  have hsub2 : P.filter (fun q₂ ↦ q₂ ≠ q₁ ∧ (q₁.2 = q₂.1 ∨ q₁.2 = q₂.2)) = S₀.image mk₂ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, P, Finset.mem_product, Finset.mem_image, S₀, Finset.mem_erase,
      ne_eq, Prod.ext_iff, mk₂]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hne, h | h⟩
      · subst h
        refine ⟨b, ⟨hab.ne', fun hb1 ↦ hab.asymm (hb1 ▸ hlt1), hb⟩, ?_⟩
        simp only [hab, ↓reduceIte, and_self]
      · subst h
        refine ⟨a, ⟨hab.ne, fun ha1 ↦ hne ⟨ha1, rfl⟩, ha⟩, ?_⟩
        simp only [not_lt.mpr hab.le, ↓reduceIte, and_self]
    · rintro ⟨x, ⟨hx2, hx1, hxs⟩, heq⟩
      split_ifs at heq with hlt <;> rcases heq with ⟨rfl, rfl⟩
      · exact ⟨⟨⟨hmem2, hxs⟩, hlt⟩, fun h ↦ hlt1.ne h.1.symm, Or.inl rfl⟩
      · exact ⟨⟨⟨hxs, hmem2⟩, lt_of_le_of_ne (not_lt.mp hlt) hx2⟩, fun h ↦ hx1 h.1, Or.inr rfl⟩
  have hunion : P.filter (fun q₂ ↦
      q₂ ≠ q₁ ∧ (q₁.1 = q₂.1 ∨ q₁.1 = q₂.2 ∨ q₁.2 = q₂.1 ∨ q₁.2 = q₂.2)) =
      S₀.image mk₁ ∪ S₀.image mk₂ := by
    rw [← hsub1, ← hsub2]
    ext q₂
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hdisj : Disjoint (S₀.image mk₁) (S₀.image mk₂) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    rw [← hsub1, Finset.mem_filter] at h1
    rw [← hsub2, Finset.mem_filter] at h2
    rcases h1 with ⟨hqP, hne1, ha | ha⟩ <;> rcases h2 with ⟨_, _, hb | hb⟩
    · exact hlt1.ne (ha.trans hb.symm)
    · exact hne1 (Prod.ext ha.symm hb.symm)
    · have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hqP).2
      rw [← hb, ← ha] at hqlt
      exact absurd hqlt (lt_asymm hlt1)
    · exact hlt1.ne (ha.trans hb.symm)
  have hinj1 : Set.InjOn mk₁ S₀ := by
    intro x hx y hy hxy
    simp only [S₀, Finset.mem_coe, Finset.mem_erase, ne_eq] at hx hy
    have hxy' : (if q₁.1 < x then (q₁.1, x) else (x, q₁.1)) =
        (if q₁.1 < y then (q₁.1, y) else (y, q₁.1)) := hxy
    split_ifs at hxy' with hlt_x hlt_y
    · exact (Prod.mk.inj hxy').2
    · exact False.elim (hy.2.1 (Prod.mk.inj hxy').1.symm)
    · exact False.elim (hx.2.1 (Prod.mk.inj hxy').1)
    · exact (Prod.mk.inj hxy').1
  have hinj2 : Set.InjOn mk₂ S₀ := by
    intro x hx y hy hxy
    simp only [S₀, Finset.mem_coe, Finset.mem_erase, ne_eq] at hx hy
    have hxy' : (if q₁.2 < x then (q₁.2, x) else (x, q₁.2)) =
        (if q₁.2 < y then (q₁.2, y) else (y, q₁.2)) := hxy
    split_ifs at hxy' with hlt_x hlt_y
    · exact (Prod.mk.inj hxy').2
    · exact False.elim (hy.1 (Prod.mk.inj hxy').1.symm)
    · exact False.elim (hx.1 (Prod.mk.inj hxy').1)
    · exact (Prod.mk.inj hxy').1
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj1,
    Finset.card_image_of_injOn hinj2, hS₀_card, two_mul]

/-- Exact Hoeffding variance formula for `uStatU`: for `4 ≤ n k`,
`Var(U) = (2(n/2 - 2) / C(n/2, 2)) ψ₁ + C(n/2, 2)⁻¹ ψ₂`. -/
theorem variance_uStatU_eq (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ)
    (hn4 : 4 ≤ n k) :
    Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k] =
      (2 * (((n k / 2 : ℕ) : ℝ) - 2) / ((Nat.choose (n k / 2) 2 : ℕ) : ℝ)) *
        psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) +
      (((Nat.choose (n k / 2) 2 : ℕ) : ℝ))⁻¹ *
        psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let s := secondHalf (n k)
  let m := n k / 2
  have hm2 : 2 ≤ m := by obtain ⟨r, hr⟩ := h.n_even k; dsimp [m]; omega
  have hcard : s.card = m := secondHalf_card (h.n_even k)
  let pairs : Finset (Fin (n k) × Fin (n k)) := (s ×ˢ s).filter (fun q ↦ q.1 < q.2)
  let X := obsVec S u ξ k
  let X₀ := X ⟨0, h.n_pos k⟩
  let g : Fin (n k) × Fin (n k) → Ω k → ℝ := fun q ω ↦ hKernel (n k) (X q.1 ω) (X q.2 ω)
  have hg_mem : ∀ q ∈ pairs, MemLp (g q) 2 (P k) := fun q hq ↦
    memLp_two_hKernel_obsVec h k (Finset.mem_filter.mp hq).2.ne
  have hU_eq : (fun ω ↦ uStatU (sampleArr S u ξ k ω)) =
      fun ω ↦ ((Nat.choose m 2 : ℕ) : ℝ)⁻¹ * (∑ q ∈ pairs, g q) ω := by
    ext ω
    rw [uStatU_eq_sum_hKernel (h.n_even k) hn4, Finset.sum_apply]
    congr 1
    simp_rw [sampleArr_apply]
    exact sum_filter_lt_pairs s fun i j ↦ hKernel (n k) (X i ω) (X j ω)
  rw [hU_eq, variance_const_mul, variance_sum' hg_mem]
  have hrow : ∀ q₁ ∈ pairs, (∑ q₂ ∈ pairs, cov[g q₁, g q₂; P k]) =
      psi2Param (n k) (p k) (P k) X₀ +
        (2 * ((m : ℝ) - 2)) * psi1Param (n k) (p k) (P k) X₀ := by
    intro q₁ hq₁
    have hlt1 : q₁.1 < q₁.2 := (Finset.mem_filter.mp hq₁).2
    have hcov_pt : ∀ q₂ ∈ pairs, cov[g q₁, g q₂; P k] =
        (if q₂ = q₁ then psi2Param (n k) (p k) (P k) X₀ else 0) +
        (if q₂ ≠ q₁ ∧ (q₁.1 = q₂.1 ∨ q₁.1 = q₂.2 ∨ q₁.2 = q₂.1 ∨ q₁.2 = q₂.2) then
          psi1Param (n k) (p k) (P k) X₀ else 0) := by
      intro q₂ hq₂
      have hlt2 : q₂.1 < q₂.2 := (Finset.mem_filter.mp hq₂).2
      rw [cov_hKernel_hKernel_obsVec h k hlt1.ne hlt2.ne]
      by_cases hq : q₂ = q₁
      · subst hq
        have ht : (q₂.1 = q₂.1 ∧ q₂.2 = q₂.2) ∨ (q₂.1 = q₂.2 ∧ q₂.2 = q₂.1) := Or.inl ⟨rfl, rfl⟩
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd ht hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
        rfl
      · have hf : ¬((q₁.1 = q₂.1 ∧ q₁.2 = q₂.2) ∨ (q₁.1 = q₂.2 ∧ q₁.2 = q₂.1)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hq (Prod.ext h1.symm h2.symm)
          · exact hlt1.asymm (h1 ▸ h2 ▸ hlt2)
        rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hf,
          ite_eq_right_iff.mpr fun hm ↦ absurd hm hq, zero_add]
        simp only [ne_eq, hq, not_false_eq_true, true_and]
        split_ifs <;> rfl
    rw [Finset.sum_congr rfl hcov_pt, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun hn ↦ absurd hq₁ hn]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_share_one_pairs hq₁]
    have hsub2 : ((2 * (s.card - 2) : ℕ) : ℝ) = 2 * ((m : ℝ) - 2) := by
      rw [hcard]; push_cast [hm2]; ring
    rw [hsub2]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul,
    show (pairs.card : ℝ) *
        (psi2Param (n k) (p k) (P k) X₀ + 2 * ((m : ℝ) - 2) * psi1Param (n k) (p k) (P k) X₀) =
      ((pairs.card : ℝ)) *
        (psi2Param (n k) (p k) (P k) X₀ + (2 * ((m : ℝ) - 2)) * psi1Param (n k) (p k) (P k) X₀)
      from rfl]
  rw [show pairs.card = ((s ×ˢ s).filter (fun q ↦ q.1 < q.2)).card from rfl,
    card_pairs_eq_choose s, hcard]
  have hchoose_pos : (0 : ℝ) < ((Nat.choose m 2 : ℕ) : ℝ) := by
    have h2 := two_mul_choose_two m
    have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    nlinarith
  dsimp only [m, X₀] at hchoose_pos ⊢
  field_simp [hchoose_pos.ne']
  ring

/-- The squared Hájek projection residual `(U - θ - Û)²` is integrable for `4 ≤ n k`. -/
theorem integrable_uStatU_sub_thetaU_sub_hatU_sq
    (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) (hn4 : 4 ≤ n k) :
    Integrable (fun ω ↦ (uStatU (sampleArr S u ξ k ω) -
      thetaU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) -
      hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω)) ^ 2) (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  exact ((memLp_two_uStatU h k hn4).sub (memLp_const _) |>.sub (memLp_two_hatU h k)).integrable_sq

/-- Exact `L²` residual identity `E[(U - θ - Û)²] = Var(U) - Var(Û)` for `4 ≤ n k`. -/
theorem integral_uStatU_sub_thetaU_sub_hatU_sq_eq
    (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) (hn4 : 4 ≤ n k) :
    ∫ ω, (uStatU (sampleArr S u ξ k ω) -
        thetaU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) -
        hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
          (sampleArr S u ξ k ω)) ^ 2 ∂P k =
      Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k] -
        Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
          (sampleArr S u ξ k ω); P k] := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let X₀ := obsVec S u ξ k ⟨0, h.n_pos k⟩
  let U : Ω k → ℝ := fun ω ↦ uStatU (sampleArr S u ξ k ω)
  let H : Ω k → ℝ := fun ω ↦ hatU (n k) (p k) (P k) X₀ (sampleArr S u ξ k ω)
  have hU_mem := memLp_two_uStatU h k hn4
  have hH_mem := memLp_two_hatU h k
  have hR_mem : MemLp (fun ω ↦ U ω - thetaU (n k) (p k) (P k) X₀ - H ω) 2 (P k) :=
    (hU_mem.sub (memLp_const _)).sub hH_mem
  have hR_mean : ∫ ω, (U ω - thetaU (n k) (p k) (P k) X₀ - H ω) ∂P k = 0 := by
    have hU_sub : Integrable (fun ω ↦ U ω - thetaU (n k) (p k) (P k) X₀) (P k) :=
      (hU_mem.sub (memLp_const _)).integrable one_le_two
    rw [integral_sub hU_sub (hH_mem.integrable one_le_two),
      integral_sub (hU_mem.integrable one_le_two) (integrable_const _),
      integral_uStatU_eq_thetaU h k hn4, integral_const, probReal_univ, one_smul, sub_self,
      integral_hatU_eq_zero h k, sub_zero]
  rw [← variance_of_integral_eq_zero hR_mem.aestronglyMeasurable.aemeasurable hR_mean]
  have hR_eq : (fun ω ↦ U ω - thetaU (n k) (p k) (P k) X₀ - H ω) =
      fun ω ↦ (U - H) ω - thetaU (n k) (p k) (P k) X₀ := funext fun _ ↦ by
    dsimp only [Pi.sub_apply]; ring
  rw [hR_eq, variance_sub_const (hU_mem.sub hH_mem).aestronglyMeasurable]
  change Var[fun ω ↦ uStatU (sampleArr S u ξ k ω) -
    hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω); P k] = _
  rw [variance_fun_sub hU_mem hH_mem]
  have hcov : cov[U, H; P k] = Var[H; P k] := by
    let s := secondHalf (n k)
    let m := n k / 2
    have hm2 : 2 ≤ m := by obtain ⟨r, hr⟩ := h.n_even k; dsimp [m]; omega
    have hcard : s.card = m := secondHalf_card (h.n_even k)
    let pairs := (s ×ˢ s).filter (fun q : Fin (n k) × Fin (n k) ↦ q.1 < q.2)
    let X := obsVec S u ξ k
    let g : Fin (n k) × Fin (n k) → Ω k → ℝ := fun q ω ↦ hKernel (n k) (X q.1 ω) (X q.2 ω)
    let f : Fin (n k) → Ω k → ℝ := fun l ω ↦ h1Proj (n k) (p k) (P k) X₀ (X l ω)
    have hg_mem : ∀ q ∈ pairs, MemLp (g q) 2 (P k) := fun q hq ↦
      memLp_two_hKernel_obsVec h k (Finset.mem_filter.mp hq).2.ne
    have hf_mem : ∀ l ∈ s, MemLp (f l) 2 (P k) :=
      fun l _ ↦ memLp_h1Proj_obsVec h k l (by decide) (by decide)
    have hU_sum : U = fun ω ↦ ((Nat.choose m 2 : ℕ) : ℝ)⁻¹ * (∑ q ∈ pairs, g q) ω := by
      ext ω; dsimp only [U]
      rw [uStatU_eq_sum_hKernel (h.n_even k) hn4, Finset.sum_apply]; congr 1
      simp_rw [sampleArr_apply]
      exact sum_filter_lt_pairs s fun i j ↦ hKernel (n k) (X i ω) (X j ω)
    have hH_sum : H = fun ω ↦ (2 / (m : ℝ)) * (∑ l ∈ s, f l) ω := by
      ext ω; dsimp only [H]; rw [hatU_def, Finset.sum_apply]; simp_rw [sampleArr_apply]; rfl
    have hsum_f_mem : MemLp (∑ l ∈ s, f l) 2 (P k) := by
      rw [show (∑ l ∈ s, f l) = fun ω ↦ ∑ l ∈ s, f l ω from funext fun ω ↦ Finset.sum_apply _ _ _]
      exact MeasureTheory.memLp_finsetSum s hf_mem
    have hcov_pair (q : Fin (n k) × Fin (n k)) (hq : q ∈ pairs) :
        ∑ l ∈ s, cov[g q, f l; P k] = 2 * psi1Param (n k) (p k) (P k) X₀ := by
      have hq_prod := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      have hq1 : q.1 ∈ s := hq_prod.1
      have hq2 : q.2 ∈ s := hq_prod.2
      have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2.ne
      have hcov_l (l : Fin (n k)) (_hl : l ∈ s) : cov[g q, f l; P k] =
          (if l = q.1 then psi1Param (n k) (p k) (P k) X₀ else 0) +
          (if l = q.2 then psi1Param (n k) (p k) (P k) X₀ else 0) := by
        rw [cov_hKernel_h1Proj_obsVec h k hne]
        by_cases h1 : l = q.1
        · have h2 : l ≠ q.2 := h1 ▸ hne
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inl h1) hn,
            ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
            ite_eq_right_iff.mpr fun hm ↦ absurd hm h2, add_zero]
        · by_cases h2 : l = q.2
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr h2) hn,
              ite_eq_right_iff.mpr fun hm ↦ absurd hm h1,
              ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn, zero_add]
          · have hor : ¬(l = q.1 ∨ l = q.2) := not_or.mpr ⟨h1, h2⟩
            rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hor,
              ite_eq_right_iff.mpr fun hm ↦ absurd hm h1,
              ite_eq_right_iff.mpr fun hm ↦ absurd hm h2, add_zero]
      rw [Finset.sum_congr rfl hcov_l, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hn ↦ absurd hq1 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd hq2 hn, two_mul]
    have hcov_sum : cov[fun ω ↦ (∑ q ∈ pairs, g q) ω, fun ω ↦ (∑ l ∈ s, f l) ω; P k] =
        ∑ q ∈ pairs, ∑ l ∈ s, cov[g q, f l; P k] := by
      have hg_att : ∀ q : pairs, MemLp (g q.1) 2 (P k) := fun q ↦ hg_mem q.1 q.2
      have hf_att : ∀ l : s, MemLp (f l.1) 2 (P k) := fun l ↦ hf_mem l.1 l.2
      rw [show (fun ω ↦ (∑ q ∈ pairs, g q) ω) = fun ω ↦ ∑ q : pairs, g q.1 ω from
          funext fun ω ↦ by rw [Finset.sum_apply, ← Finset.sum_coe_sort pairs (fun q ↦ g q ω)],
        show (fun ω ↦ (∑ l ∈ s, f l) ω) = fun ω ↦ ∑ l : s, f l.1 ω from
          funext fun ω ↦ by rw [Finset.sum_apply, ← Finset.sum_coe_sort s (fun l ↦ f l ω)],
        covariance_fun_sum_fun_sum hg_att hf_att,
        ← Finset.sum_coe_sort pairs]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_coe_sort s]
    rw [hU_sum, hH_sum, covariance_const_mul_left, covariance_const_mul_right, hcov_sum]
    have hterm : ∀ q ∈ pairs, ∑ l ∈ s, cov[g q, f l; P k] =
        2 * psi1Param (n k) (p k) (P k) X₀ := fun q hq ↦ hcov_pair q hq
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      show pairs.card = ((s ×ˢ s).filter (fun q ↦ q.1 < q.2)).card from rfl,
      card_pairs_eq_choose s, hcard, ← hH_sum]
    change _ = Var[fun ω ↦ hatU (n k) (p k) (P k) X₀ (sampleArr S u ξ k ω); P k]
    rw [variance_hatU_eq h k]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hchoose_eq : ((Nat.choose m 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      linarith [two_mul_choose_two m]
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := hm1_pos.ne'
    have hchoose_pos : (0 : ℝ) < ((Nat.choose m 2 : ℕ) : ℝ) := by
      rw [hchoose_eq]; exact div_pos (mul_pos hm_pos hm1_pos) two_pos
    dsimp only [m, X₀] at hm_pos hm1_ne hchoose_eq hchoose_pos ⊢
    rw [hchoose_eq]
    field_simp [hm_pos.ne', hm1_ne]
    ring
  rw [show cov[fun ω ↦ uStatU (sampleArr S u ξ k ω),
      fun ω ↦ hatU (n k) (p k) (P k) X₀ (sampleArr S u ξ k ω); P k] = cov[U, H; P k] from rfl,
    hcov]
  ring

end HoeffdingVariances

end Papers.arxiv_2408_05514

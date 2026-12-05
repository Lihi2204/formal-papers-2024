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

public import Papers.arxiv_2408_05514.T2Hoeffding

import Mathlib.Probability.Independence.Integration

/-!
# U-Statistic Projection Moments and `ψ₂` Asymptotics (`T_{n,2}`)

Formalizes the fourth central moment of `‖x‖²` (`eq:fourthmomentofx1'x1`), the cubic mixed
covariance `cov((x₁ᵀ x₁)², x₁ᵀ Σ x₁)` (`eq:covinpsi2`), asymptotic expansions of `ψ₂` in both
rank regimes (`lem:psi2`), and trace/moment-ratio bounds used for `ψ₁` and `h₁`.

## Main declarations

* `integral_norm_sq_sub_trace_pow_four_obsVec`: exact expansion of `E[(‖x₀‖² - ν₁)⁴]`.
* `cov_norm_sq_sq_quadForm_obsVec`: exact expansion of `cov((‖x₀‖²)², x₀ᵀ Σ x₀)` via cubic
  polarization of `gaussianQuadMoment_three`.
* `tendsto_psi2_div_nu_one_pow_four`, `exists_bound_psi2_smallRank`: `lem:psi2`.

## Source correspondence

Formalizes `eq:fourthmomentofx1'x1`, `eq:covinpsi2`, and `lem:psi2` in
`JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

section ExactFourthAndCubicMoments

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma nu_one_mul_nu_two_le_sqrt_mul_nu_two_sq {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.PosSemidef) : nu M 1 * nu M 2 ≤ √(q : ℝ) * (nu M 2) ^ (3 / 2 : ℝ) := by
  have h1 : nu M 1 ^ 2 ≤ (q : ℝ) * nu M 2 := nu_one_sq_le_card_mul_nu_two hM
  have hnu1_nn : 0 ≤ nu M 1 := nu_nonneg hM 1
  have hnu2_nn : 0 ≤ nu M 2 := nu_nonneg hM 2
  have hsqrt : nu M 1 ≤ √(q : ℝ) * √(nu M 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg q)]
    exact (Real.sqrt_sq hnu1_nn).symm.trans_le (Real.sqrt_le_sqrt h1)
  calc nu M 1 * nu M 2 ≤ (√(q : ℝ) * √(nu M 2)) * nu M 2 :=
        mul_le_mul_of_nonneg_right hsqrt hnu2_nn
    _ = √(q : ℝ) * (√(nu M 2) * nu M 2) := by ring
    _ = √(q : ℝ) * (nu M 2 ^ (1 / 2 : ℝ) * nu M 2 ^ (1 : ℝ)) := by
        rw [Real.sqrt_eq_rpow (nu M 2), Real.rpow_one]
    _ = √(q : ℝ) * nu M 2 ^ (3 / 2 : ℝ) := by
        rcases hnu2_nn.eq_or_lt with h0 | hpos
        · rw [← h0]; norm_num
        · rw [← Real.rpow_add hpos]; norm_num

theorem nu_one_mul_nu_three_le_sqrt_mul_nu_two_sq {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.PosSemidef) : nu M 1 * nu M 3 ≤ √(q : ℝ) * nu M 2 ^ 2 := by
  have hnu1_nn : 0 ≤ nu M 1 := nu_nonneg hM 1
  have hnu2_nn : 0 ≤ nu M 2 := nu_nonneg hM 2
  have h3 := nu_three_le_sqrt_nu_two_mul_nu_two hM
  have hsqrt : nu M 1 ≤ √(q : ℝ) * √(nu M 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg q)]
    exact (Real.sqrt_sq hnu1_nn).symm.trans_le (Real.sqrt_le_sqrt (nu_one_sq_le_card_mul_nu_two hM))
  calc nu M 1 * nu M 3 ≤ nu M 1 * (√(nu M 2) * nu M 2) := mul_le_mul_of_nonneg_left h3 hnu1_nn
    _ ≤ (√(q : ℝ) * √(nu M 2)) * (√(nu M 2) * nu M 2) :=
        mul_le_mul_of_nonneg_right hsqrt (by positivity)
    _ = √(q : ℝ) * ((√(nu M 2) * √(nu M 2)) * nu M 2) := by ring
    _ = √(q : ℝ) * nu M 2 ^ 2 := by rw [Real.mul_self_sqrt hnu2_nn]; ring

/-- Exact fourth central moment of `‖x₀‖²` around `ν₁` (`eq:fourthmomentofx1'x1`). -/
theorem integral_norm_sq_sub_trace_pow_four_obsVec
    (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    ∫ ω, (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 - nu (S k) 1) ^ 4 ∂P k =
      48 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 * nu (S k) 4 +
      12 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 * nu (S k) 2 ^ 2 -
      32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) * nu (S k) 1 * nu (S k) 3 +
      12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
        2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) * nu (S k) 1 ^ 2 * nu (S k) 2 -
      (3 - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
        4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) * nu (S k) 1 ^ 4 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  let X₀ := obsVec S u ξ k i₀
  have hS_symm : (S k).IsSymm := (h.sigma_posSemidef k).isHermitian.isSymm
  have h2 := integrable_norm_pow_obsVec h k i₀ (r := 2) (by decide)
  have h4 := integrable_norm_pow_obsVec h k i₀ (r := 4) (by decide)
  have h6 := integrable_norm_pow_obsVec h k i₀ (r := 6) (by decide)
  have h8 := integrable_norm_pow_obsVec h k i₀ (r := 8) (by decide)
  have he2 : ∫ ω, ‖X₀ ω‖ ^ 2 ∂P k = nu (S k) 1 := integral_norm_sq_obsVec h k i₀
  have he4 : ∫ ω, ‖X₀ ω‖ ^ 4 ∂P k =
      ellipticalRatio (P k) (p k) (ξ k i₀) 2 * (2 * nu (S k) 2 + nu (S k) 1 ^ 2) :=
    integral_norm_pow_four_obsVec h k i₀
  have he6 : ∫ ω, ‖X₀ ω‖ ^ 6 ∂P k =
      ellipticalRatio (P k) (p k) (ξ k i₀) 3 *
        (8 * nu (S k) 3 + 6 * nu (S k) 2 * nu (S k) 1 + nu (S k) 1 ^ 3) := by
    simpa only [show 2 * 3 = 6 by rfl, gaussianQuadMoment_three hS_symm] using
      integral_norm_pow_two_mul_obsVec h k i₀ 3 (by decide)
  have he8 : ∫ ω, ‖X₀ ω‖ ^ 8 ∂P k =
      ellipticalRatio (P k) (p k) (ξ k i₀) 4 *
        (48 * nu (S k) 4 + 32 * nu (S k) 3 * nu (S k) 1 + 12 * nu (S k) 2 ^ 2 +
          12 * nu (S k) 2 * nu (S k) 1 ^ 2 + nu (S k) 1 ^ 4) := by
    simpa only [show 2 * 4 = 8 by rfl, gaussianQuadMoment_four hS_symm] using
      integral_norm_pow_two_mul_obsVec h k i₀ 4 (by decide)
  have hexp (ω : Ω k) :
      (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 4 =
        (((‖X₀ ω‖ ^ 8 - (4 * nu (S k) 1) * ‖X₀ ω‖ ^ 6) +
          (6 * nu (S k) 1 ^ 2) * ‖X₀ ω‖ ^ 4) -
          (4 * nu (S k) 1 ^ 3) * ‖X₀ ω‖ ^ 2) + nu (S k) 1 ^ 4 := by
    ring
  have h86 : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 8 - (4 * nu (S k) 1) * ‖X₀ ω‖ ^ 6) (P k) :=
    h8.sub (h6.const_mul _)
  have h864 : Integrable (fun ω ↦ (‖X₀ ω‖ ^ 8 - (4 * nu (S k) 1) * ‖X₀ ω‖ ^ 6) +
      (6 * nu (S k) 1 ^ 2) * ‖X₀ ω‖ ^ 4) (P k) :=
    h86.add (h4.const_mul _)
  have h8642 : Integrable (fun ω ↦ ((‖X₀ ω‖ ^ 8 - (4 * nu (S k) 1) * ‖X₀ ω‖ ^ 6) +
      (6 * nu (S k) 1 ^ 2) * ‖X₀ ω‖ ^ 4) - (4 * nu (S k) 1 ^ 3) * ‖X₀ ω‖ ^ 2) (P k) :=
    h864.sub (h2.const_mul _)
  rw [show (fun ω ↦ (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 - nu (S k) 1) ^ 4) =
      fun ω ↦ (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 4 from rfl]
  simp_rw [hexp]
  rw [integral_add h8642 (integrable_const _), integral_sub h864 (h2.const_mul _),
    integral_add h86 (h4.const_mul _), integral_sub h8 (h6.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul, he8, he6, he4, he2]
  ring

theorem memLp_of_integrable_abs_pow_t2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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

private lemma integral_quadForm_sq_mul_quadForm_sq_stdGaussian {q : ℕ}
    {M : Matrix (Fin q) (Fin q) ℝ} (hM : M.IsSymm) :
    ∫ z : EuclideanSpace ℝ (Fin q),
        ⟪z, M.toEuclideanLin z⟫_ℝ ^ 2 * ⟪z, (M ^ 2).toEuclideanLin z⟫_ℝ
      ∂stdGaussian (EuclideanSpace ℝ (Fin q)) =
      8 * nu M 4 + 4 * nu M 3 * nu M 1 + 2 * nu M 2 ^ 2 + nu M 1 ^ 2 * nu M 2 := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin q))
  have hM2_symm : (M ^ 2).IsSymm := by
    rw [Matrix.IsSymm, pow_two, Matrix.transpose_mul, hM.eq]
  have hquad_symm (t : ℝ) : (M + t • (M ^ 2)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hM.eq, hM2_symm.eq]
  let a : EuclideanSpace ℝ (Fin q) → ℝ := fun z ↦ ⟪z, M.toEuclideanLin z⟫_ℝ
  let b : EuclideanSpace ℝ (Fin q) → ℝ := fun z ↦ ⟪z, (M ^ 2).toEuclideanLin z⟫_ℝ
  have ha_int (k : ℕ) : Integrable (fun z ↦ a z ^ k) μ :=
    integrable_inner_toEuclideanLin_pow_stdGaussian M k
  have hb_int (k : ℕ) : Integrable (fun z ↦ b z ^ k) μ :=
    integrable_inner_toEuclideanLin_pow_stdGaussian (M ^ 2) k
  have ha2b : Integrable (fun z ↦ a z ^ 2 * b z) μ := by
    have h4a := ha_int 4
    have h2b := hb_int 2
    have hmeas : AEStronglyMeasurable (fun z ↦ a z ^ 2 * b z) μ :=
      (((continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional).pow 2).mul
        (continuous_id.inner (M ^ 2).toEuclideanLin.continuous_of_finiteDimensional)
        |>.aestronglyMeasurable)
    refine ((h4a.add h2b).const_mul (1 / 2 : ℝ)).mono' hmeas (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
    nlinarith [sq_nonneg (a z ^ 2 - |b z|), sq_abs (b z)]
  have hab2 : Integrable (fun z ↦ a z * b z ^ 2) μ := by
    have h2a := ha_int 2
    have h4b := hb_int 4
    have hmeas : AEStronglyMeasurable (fun z ↦ a z * b z ^ 2) μ :=
      ((continuous_id.inner M.toEuclideanLin.continuous_of_finiteDimensional).mul
        ((continuous_id.inner (M ^ 2).toEuclideanLin.continuous_of_finiteDimensional).pow 2)
        |>.aestronglyMeasurable)
    refine ((h2a.add h4b).const_mul (1 / 2 : ℝ)).mono' hmeas (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
    nlinarith [sq_nonneg (|a z| - b z ^ 2), sq_abs (a z)]
  let I30 := ∫ z, a z ^ 3 ∂μ
  let I21 := ∫ z, a z ^ 2 * b z ∂μ
  let I12 := ∫ z, a z * b z ^ 2 ∂μ
  let I03 := ∫ z, b z ^ 3 ∂μ
  have hpoly (t : ℝ) : gaussianQuadMoment (M + t • (M ^ 2)) 3 =
      I30 + 3 * t * I21 + 3 * t ^ 2 * I12 + t ^ 3 * I03 := by
    rw [gaussianQuadMoment_def]
    have hpt (z : EuclideanSpace ℝ (Fin q)) :
        ⟪z, (M + t • (M ^ 2)).toEuclideanLin z⟫_ℝ ^ 3 =
          ((a z ^ 3 + (3 * t) * (a z ^ 2 * b z)) + (3 * t ^ 2) * (a z * b z ^ 2)) +
            (t ^ 3) * b z ^ 3 := by
      simp only [a, b, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        inner_add_right, inner_smul_right]
      ring
    simp_rw [hpt]
    have i12 : Integrable (fun z ↦ a z ^ 3 + (3 * t) * (a z ^ 2 * b z)) μ :=
      (ha_int 3).add (ha2b.const_mul _)
    have i123 : Integrable (fun z ↦ (a z ^ 3 + (3 * t) * (a z ^ 2 * b z)) +
        (3 * t ^ 2) * (a z * b z ^ 2)) μ := i12.add (hab2.const_mul _)
    rw [integral_add i123 ((hb_int 3).const_mul _), integral_add i12 (hab2.const_mul _),
      integral_add (ha_int 3) (ha2b.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul]
  have hmag (t : ℝ) : gaussianQuadMoment (M + t • (M ^ 2)) 3 =
      8 * nu (M + t • (M ^ 2)) 3 + 6 * nu (M + t • (M ^ 2)) 2 * nu (M + t • (M ^ 2)) 1 +
        nu (M + t • (M ^ 2)) 1 ^ 3 :=
    gaussianQuadMoment_three (hquad_symm t)
  have hnu1 (t : ℝ) : nu (M + t • (M ^ 2)) 1 = nu M 1 + t * nu M 2 := by
    rw [nu_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, ← nu_one, ← nu_def]
  have hnu2 (t : ℝ) : nu (M + t • (M ^ 2)) 2 = nu M 2 + 2 * t * nu M 3 + t ^ 2 * nu M 4 := by
    rw [nu_def, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hm12 : M * M ^ 2 = M ^ 3 := by rw [pow_two, pow_three]
    have hm21 : M ^ 2 * M = M ^ 3 := by rw [pow_two, Matrix.mul_assoc, pow_three]
    have hm22 : M ^ 2 * M ^ 2 = M ^ 4 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    rw [← pow_two, hm12, hm21, hm22, ← nu_def, ← nu_def, ← nu_def]
    ring
  have hnu3 (t : ℝ) :
      nu (M + t • (M ^ 2)) 3 =
        nu M 3 + 3 * t * nu M 4 + 3 * t ^ 2 * nu M 5 + t ^ 3 * nu M 6 := by
    have hpow3 : (M + t • (M ^ 2)) ^ 3 =
        M ^ 3 + (3 * t) • (M ^ 4) + (3 * t ^ 2) • (M ^ 5) + (t ^ 3) • (M ^ 6) := by
      have hm3 : M * M ^ 2 = M ^ 3 := by rw [pow_two, pow_three]
      have hm4 : M ^ 2 * M ^ 2 = M ^ 4 := by rw [← pow_add]
      have hm5 : M * M ^ 4 = M ^ 5 := by rw [show (5 : ℕ) = 1 + 4 by rfl, pow_add, pow_one]
      have hm6 : M ^ 2 * M ^ 4 = M ^ 6 := by rw [← pow_add]
      have hsq : (M + t • (M ^ 2)) ^ 2 = M ^ 2 + (2 * t) • M ^ 3 + (t ^ 2) • M ^ 4 := by
        rw [pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          ← pow_two, hm3, show M ^ 2 * M = M ^ 3 by rw [pow_two, Matrix.mul_assoc, pow_three],
          hm4, ← sq]
        module
      rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, hsq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      rw [hm3, hm4, show M * (M ^ 3) = M ^ 4 by rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one],
        hm5, show M ^ 2 * (M ^ 3) = M ^ 5 by rw [← pow_add], hm6]
      module
    rw [nu_def, hpow3, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← nu_def, ← nu_def, ← nu_def, ← nu_def]
  have h1 := (hpoly 1).symm.trans (hmag 1)
  have hm1 := (hpoly (-1)).symm.trans (hmag (-1))
  have h2 := (hpoly 2).symm.trans (hmag 2)
  have h0 := (hpoly 0).symm.trans (hmag 0)
  rw [hnu1, hnu2, hnu3] at h1 hm1 h2 h0
  change I21 = _
  linarith

/-- Exact cubic covariance `Cov((‖x₀‖²)², x₀ᵀ Σ x₀)` via polarization of `gaussianQuadMoment M 3`
(avoiding spectral diagonalization, `eq:covinpsi2`). -/
theorem cov_norm_sq_sq_quadForm_obsVec
    (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    cov[fun ω ↦ (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2) ^ 2,
        fun ω ↦ ⟪obsVec S u ξ k ⟨0, h.n_pos k⟩ ω,
          (S k).toEuclideanLin (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)⟫_ℝ; P k] =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 *
        (8 * nu (S k) 4 + 4 * nu (S k) 3 * nu (S k) 1 +
          2 * nu (S k) 2 ^ 2 + nu (S k) 1 ^ 2 * nu (S k) 2) -
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 *
        (2 * nu (S k) 2 + nu (S k) 1 ^ 2) * nu (S k) 2 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  let X₀ := obsVec S u ξ k i₀
  have hS_symm : (S k).IsSymm := (h.sigma_posSemidef k).isHermitian.isSymm
  have hmem_norm4 : MemLp (fun ω ↦ (‖X₀ ω‖ ^ 2) ^ 2) 2 (P k) := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ (‖X₀ ω‖ ^ 2) ^ 2) (P k) :=
      ((continuous_norm.pow 2 |>.pow 2).measurable.comp_aemeasurable
        (h.aemeasurable_obsVec k i₀)).aestronglyMeasurable
    have h8 := integrable_norm_pow_obsVec h k i₀ (r := 8) (by decide)
    have hint : Integrable (fun ω ↦ |(‖X₀ ω‖ ^ 2) ^ 2| ^ 2) (P k) :=
      h8.congr (Eventually.of_forall fun ω ↦ by
        dsimp only
        rw [abs_of_nonneg (sq_nonneg _), ← pow_mul, ← pow_mul])
    exact memLp_of_integrable_abs_pow_t2 (by decide : 0 < 2) hmeas hint
  have hmem_quad : MemLp (fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ) 2 (P k) := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ) (P k) :=
      ((continuous_id.inner (S k).toEuclideanLin.continuous_of_finiteDimensional).measurable
        |>.comp_aemeasurable (h.aemeasurable_obsVec k i₀)).aestronglyMeasurable
    have h4 := integrable_norm_pow_obsVec h k i₀ (r := 4) (by decide)
    let opS : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S k)‖
    have hint : Integrable (fun ω ↦ |⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ| ^ 2) (P k) :=
      (h4.const_mul (opS ^ 2)).mono' ((continuous_abs.pow 2).comp_aestronglyMeasurable hmeas)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_abs]
          have hq : |⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ| ≤ opS * ‖X₀ ω‖ ^ 2 := by
            calc |⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ|
                ≤ ‖X₀ ω‖ * ‖(S k).toEuclideanLin (X₀ ω)‖ := by
                    simpa using abs_real_inner_le_norm _ _
              _ ≤ ‖X₀ ω‖ * (opS * ‖X₀ ω‖) :=
                    mul_le_mul_of_nonneg_left
                      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S k)).le_opNorm _) (norm_nonneg _)
              _ = opS * ‖X₀ ω‖ ^ 2 := by ring
          exact (pow_le_pow_left₀ (abs_nonneg _) hq 2).trans_eq (by rw [mul_pow, ← pow_mul]))
    exact memLp_of_integrable_abs_pow_t2 (by decide : 0 < 2) hmeas hint
  have hcross : ∫ ω, (‖X₀ ω‖ ^ 2) ^ 2 * ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ ∂P k =
      ellipticalRatio (P k) (p k) (ξ k i₀) 3 *
        (8 * nu (S k) 4 + 4 * nu (S k) 3 * nu (S k) 1 +
          2 * nu (S k) 2 ^ 2 + nu (S k) 1 ^ 2 * nu (S k) 2) := by
    let f : EuclideanSpace ℝ (Fin (p k)) → ℝ :=
      fun v ↦ (‖v‖ ^ 2) ^ 2 * ⟪v, (S k).toEuclideanLin v⟫_ℝ
    have hf_meas : Measurable f :=
      (((continuous_norm.pow 2).pow 2).mul
        (continuous_id.inner (S k).toEuclideanLin.continuous_of_finiteDimensional)).measurable
    have hf_hom : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin (p k))), 0 ≤ c →
        f (c • v) = c ^ (2 * 3) * f v := fun c v hc ↦ by
      simp only [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, map_smul, inner_smul_left,
        inner_smul_right, conj_trivial]
      ring
    have hsqrt_symm : (CFC.sqrt (S k)).IsSymm :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (S k))).isHermitian.isSymm
    have hsqrt_sq : (CFC.sqrt (S k)) * (CFC.sqrt (S k)) = S k :=
      CFC.sqrt_mul_sqrt_self (S k) (h.sigma_posSemidef k).nonneg
    have hgauss_pt (z : EuclideanSpace ℝ (Fin (p k))) :
        f ((CFC.sqrt (S k)).toEuclideanLin z) =
          ⟪z, (S k).toEuclideanLin z⟫_ℝ ^ 2 * ⟪z, (S k ^ 2).toEuclideanLin z⟫_ℝ := by
      have h1 : ‖(CFC.sqrt (S k)).toEuclideanLin z‖ ^ 2 = ⟪z, (S k).toEuclideanLin z⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, show ⟪(CFC.sqrt (S k)).toEuclideanLin z,
            (CFC.sqrt (S k)).toEuclideanLin z⟫_ℝ =
            ⟪(CFC.sqrt (S k)).toEuclideanLin z,
              (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ).toEuclideanLin
                ((CFC.sqrt (S k)).toEuclideanLin z)⟫_ℝ by simp,
          Matrix.inner_toEuclideanLin_toEuclideanLin,
          Matrix.conjTranspose_eq_transpose_of_trivial, hsqrt_symm.eq, Matrix.mul_one, hsqrt_sq]
      have h2 : ⟪(CFC.sqrt (S k)).toEuclideanLin z,
          (S k).toEuclideanLin ((CFC.sqrt (S k)).toEuclideanLin z)⟫_ℝ =
          ⟪z, (S k ^ 2).toEuclideanLin z⟫_ℝ := by
        rw [Matrix.inner_toEuclideanLin_toEuclideanLin,
          Matrix.conjTranspose_eq_transpose_of_trivial, hsqrt_symm.eq, pow_two]
        have hmat : CFC.sqrt (S k) * S k * CFC.sqrt (S k) = S k * S k := by
          have hcomm : CFC.sqrt (S k) * S k = S k * CFC.sqrt (S k) := by
            calc CFC.sqrt (S k) * S k
                = CFC.sqrt (S k) * (CFC.sqrt (S k) * CFC.sqrt (S k)) := by rw [hsqrt_sq]
              _ = (CFC.sqrt (S k) * CFC.sqrt (S k)) * CFC.sqrt (S k) :=
                  (Matrix.mul_assoc _ _ _).symm
              _ = S k * CFC.sqrt (S k) := by rw [hsqrt_sq]
          calc CFC.sqrt (S k) * S k * CFC.sqrt (S k)
              = (S k * CFC.sqrt (S k)) * CFC.sqrt (S k) := by rw [hcomm]
            _ = S k * (CFC.sqrt (S k) * CFC.sqrt (S k)) := Matrix.mul_assoc _ _ _
            _ = S k * S k := by rw [hsqrt_sq]
        rw [hmat]
      dsimp only [f]
      rw [h1, h2]
    have hf_int : Integrable (fun z ↦ f ((CFC.sqrt (S k)).toEuclideanLin z))
        (stdGaussian (EuclideanSpace ℝ (Fin (p k)))) := by
      simp_rw [hgauss_pt]
      have h3a := integrable_inner_toEuclideanLin_pow_stdGaussian (S k) 4
      have h2b := integrable_inner_toEuclideanLin_pow_stdGaussian (S k ^ 2) 2
      have hmeas : AEStronglyMeasurable (fun z ↦ ⟪z, (S k).toEuclideanLin z⟫_ℝ ^ 2 *
          ⟪z, (S k ^ 2).toEuclideanLin z⟫_ℝ) (stdGaussian (EuclideanSpace ℝ (Fin (p k)))) :=
        (((continuous_id.inner (S k).toEuclideanLin.continuous_of_finiteDimensional).pow 2).mul
          (continuous_id.inner (S k ^ 2).toEuclideanLin.continuous_of_finiteDimensional)
          |>.aestronglyMeasurable)
      refine ((h3a.add h2b).const_mul (1 / 2 : ℝ)).mono' hmeas (Eventually.of_forall fun z ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
      nlinarith
        [sq_nonneg (⟪z, (S k).toEuclideanLin z⟫_ℝ ^ 2 - |⟪z, (S k ^ 2).toEuclideanLin z⟫_ℝ|),
         sq_abs ⟪z, (S k ^ 2).toEuclideanLin z⟫_ℝ]
    have hξ6 : Integrable (fun ω ↦ ξ k i₀ ω ^ (2 * 3)) (P k) :=
      integrable_xi_zero_pow_even h k (m := 3) (by decide)
    have hpol := (integral_ellipticalObs_homogeneous (h.p_pos k) (S k) (h.u_hasLaw k)
      (h.xi_memLp k).aestronglyMeasurable.aemeasurable (h.xi_nonneg k i₀) (h.u_indep_xi k) 3 hξ6
      hf_meas hf_hom hf_int).2
    have hobs_eq : (fun ω ↦ (‖X₀ ω‖ ^ 2) ^ 2 * ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ) =
        fun ω ↦ f (ellipticalObs (S k) (ξ k i₀ ω) (u k i₀ ω)) := funext fun ω ↦ by
      dsimp only [f, X₀]; rw [obsVec_apply]
    rw [hobs_eq, hpol]
    congr 1
    simp_rw [hgauss_pt]
    exact integral_quadForm_sq_mul_quadForm_sq_stdGaussian hS_symm
  rw [covariance_eq_sub hmem_norm4 hmem_quad]
  dsimp only [Pi.mul_apply]
  rw [hcross, show (fun ω ↦ (‖X₀ ω‖ ^ 2) ^ 2) = fun ω ↦ ‖X₀ ω‖ ^ 4 from funext fun _ ↦ by ring,
    integral_norm_pow_four_obsVec h k i₀, (integral_quadForm_obsVec h k i₀ (S k)).2,
    show (S k * S k).trace = nu (S k) 2 by rw [nu_def, pow_two]]

end ExactFourthAndCubicMoments

/-! ### 2. Asymptotics for `psi2Param`, `psi1Param`, and Fourth Moment of `h1Proj` -/

section T2VarianceAsymptotics

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma tendsto_p_atTop_t2 (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ (p k : ℝ)) atTop atTop := by
  obtain ⟨c₁, hc₁, _, _, hp_ev⟩ := h.p_asymp_n
  exact tendsto_atTop_mono' atTop (hp_ev.mono fun _ hk ↦ hk.1)
    ((tendsto_natCast_atTop_atTop.comp h.n_tendsto).const_mul_atTop hc₁)

theorem nu_one_pow_four_pos (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    0 < nu (S k) 1 ^ 4 :=
  pow_pos (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1 4

theorem nu_two_sq_pos (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    0 < nu (S k) 2 ^ 2 :=
  sq_pos_of_pos (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1

theorem tendsto_inv_p_rpow_t2 (h : IsEllipticalNullArray n p P S u ξ τ)
    {s : ℝ} (hs : 0 < s) : Tendsto (fun k ↦ ((p k : ℝ) ^ s)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hs).comp (tendsto_p_atTop_t2 h))

theorem tendsto_largeRank_nu_ratios (h : IsEllipticalNullArray n p P S u ξ τ)
    (hlarge : Tendsto (fun k ↦ stableRank (S k) / √(p k : ℝ)) atTop atTop) :
    Tendsto (fun k ↦ nu (S k) 2 ^ 2 / nu (S k) 1 ^ 4) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (p k : ℝ) * (nu (S k) 2 ^ 2 / nu (S k) 1 ^ 4)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (p k : ℝ) * (nu (S k) 4 / nu (S k) 1 ^ 4)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ nu (S k) 3 * nu (S k) 1 / nu (S k) 1 ^ 4) atTop (𝓝 0) := by
  have hr2 : Tendsto (fun k ↦ (p k : ℝ) / stableRank (S k) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ (stableRank (S k) / √(p k : ℝ)) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlarge
    refine (tendsto_inv_atTop_zero.comp hsq).congr' (Eventually.of_forall fun k ↦ ?_)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    dsimp only; rw [Function.comp_apply, div_pow, Real.sq_sqrt hp_pos.le, inv_div]
  have h1 : Tendsto (fun k ↦ (p k : ℝ) * (nu (S k) 2 ^ 2 / nu (S k) 1 ^ 4)) atTop (𝓝 0) := by
    refine hr2.congr' (Eventually.of_forall fun k ↦ ?_)
    have hnu1 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1
    have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    rw [stableRank_def, divOne_of_ne_zero hnu2.ne']
    field_simp [hnu1.ne', hnu2.ne']
  have h0 : Tendsto (fun k ↦ nu (S k) 2 ^ 2 / nu (S k) 1 ^ 4) atTop (𝓝 0) := by
    have hm := (tendsto_inv_p_rpow_t2 h one_pos).mul h1
    rw [zero_mul] at hm
    refine hm.congr' (Eventually.of_forall fun k ↦ ?_)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    dsimp only; rw [Real.rpow_one]; field_simp [hp_pos.ne']
  have h2 : Tendsto (fun k ↦ (p k : ℝ) * (nu (S k) 4 / nu (S k) 1 ^ 4)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ by
        have hS := h.sigma_posSemidef k
        have := nu_nonneg hS 4; have := nu_nonneg hS 1; positivity)
      (fun k ↦ mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (nu_four_le_nu_two_sq (h.sigma_posSemidef k))
          (nu_one_pow_four_pos h k).le) (Nat.cast_nonneg _)) h1
  have h3 : Tendsto (fun k ↦ nu (S k) 3 * nu (S k) 1 / nu (S k) 1 ^ 4) atTop (𝓝 0) := by
    have hlim_32 : Tendsto (fun k ↦ (nu (S k) 2 / nu (S k) 1 ^ 2) *
        √(nu (S k) 2 / nu (S k) 1 ^ 2)) atTop (𝓝 0) := by
      have hnu2_div : Tendsto (fun k ↦ nu (S k) 2 / nu (S k) 1 ^ 2) atTop (𝓝 0) := by
        have hs : Tendsto (fun k ↦ √(nu (S k) 2 ^ 2 / nu (S k) 1 ^ 4)) atTop (𝓝 0) := by
          have hs0 := (Real.continuous_sqrt.tendsto 0).comp h0
          rw [Real.sqrt_zero] at hs0
          exact hs0
        refine hs.congr' (Eventually.of_forall fun k ↦ ?_)
        have hS := h.sigma_posSemidef k
        have h2 := nu_nonneg hS 2
        dsimp only [Function.comp_apply]
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h2,
          show nu (S k) 1 ^ 4 = (nu (S k) 1 ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      have hm := hnu2_div.mul ((Real.continuous_sqrt.tendsto 0).comp hnu2_div)
      rw [Real.sqrt_zero, mul_zero] at hm
      exact hm
    refine squeeze_zero (fun k ↦ by
        have hS := h.sigma_posSemidef k
        have := nu_nonneg hS 3; have := nu_nonneg hS 1; positivity) (fun k ↦ ?_) hlim_32
    have hnu1 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1
    have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    have hle := nu_three_le_sqrt_nu_two_mul_nu_two (h.sigma_posSemidef k)
    calc nu (S k) 3 * nu (S k) 1 / nu (S k) 1 ^ 4
        ≤ (√(nu (S k) 2) * nu (S k) 2) * nu (S k) 1 / nu (S k) 1 ^ 4 := by gcongr
      _ = (nu (S k) 2 / nu (S k) 1 ^ 2) * (√(nu (S k) 2) / nu (S k) 1) := by field_simp [hnu1.ne']
      _ = (nu (S k) 2 / nu (S k) 1 ^ 2) * √(nu (S k) 2 / nu (S k) 1 ^ 2) := by
          rw [Real.sqrt_div hnu2.le, Real.sqrt_sq hnu1.le]
  exact ⟨h0, h1, h2, h3⟩

private lemma psi2Param_le_bound (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ)
    (hn4 : 4 ≤ n k) :
    psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ≤
      2 * (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) ^ 2 *
        (4 * ∫ ω, (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 - nu (S k) 1) ^ 4 ∂P k +
          12 * varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ^ 2) +
      2 * (2 * ((n k : ℝ) - 2) / (n k : ℝ)) ^ 2 *
        (3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 *
          (nu (S k) 2 ^ 2 + 2 * nu (S k) 4) - nu (S k) 2 ^ 2) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  let i₁ : Fin (n k) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let X := obsVec S u ξ k
  let A : Ω k → ℝ := fun ω ↦ (‖X i₀ ω‖ ^ 2 - ‖X i₁ ω‖ ^ 2) ^ 2
  let B : Ω k → ℝ := fun ω ↦ ⟪X i₀ ω, X i₁ ω⟫_ℝ ^ 2
  let c₁ : ℝ := 1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2
  let c₂ : ℝ := 2 * ((n k : ℝ) - 2) / (n k : ℝ)
  have hy_mem4 (j : Fin (n k)) : MemLp (fun ω ↦ ‖X j ω‖ ^ 2 - nu (S k) 1) 4 (P k) := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖X j ω‖ ^ 2 - nu (S k) 1) (P k) :=
      (((continuous_norm.pow 2).sub continuous_const).measurable.comp_aemeasurable
        (h.aemeasurable_obsVec k j)).aestronglyMeasurable
    have h8 := integrable_norm_pow_obsVec h k j (r := 8) (by decide)
    have hint : Integrable (fun ω ↦ |‖X j ω‖ ^ 2 - nu (S k) 1| ^ 4) (P k) :=
      ((h8.add (integrable_const (|nu (S k) 1| ^ 4))).const_mul 8).mono'
        ((continuous_abs.pow 4).comp_aestronglyMeasurable hmeas) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_abs]
          have hle : |‖X j ω‖ ^ 2 - nu (S k) 1| ≤ ‖X j ω‖ ^ 2 + |nu (S k) 1| :=
            (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)])
          have hp : (‖X j ω‖ ^ 2 + |nu (S k) 1|) ^ 4 ≤
              8 * (‖X j ω‖ ^ 8 + |nu (S k) 1| ^ 4) := by
            have h1 : (‖X j ω‖ ^ 2 + |nu (S k) 1|) ^ 2 ≤
                2 * (‖X j ω‖ ^ 4 + |nu (S k) 1| ^ 2) := by
              nlinarith [sq_nonneg (‖X j ω‖ ^ 2 - |nu (S k) 1|)]
            calc (‖X j ω‖ ^ 2 + |nu (S k) 1|) ^ 4
                = ((‖X j ω‖ ^ 2 + |nu (S k) 1|) ^ 2) ^ 2 := by ring
              _ ≤ (2 * (‖X j ω‖ ^ 4 + |nu (S k) 1| ^ 2)) ^ 2 :=
                  pow_le_pow_left₀ (sq_nonneg _) h1 2
              _ ≤ 8 * (‖X j ω‖ ^ 8 + |nu (S k) 1| ^ 4) := by
                  nlinarith [sq_nonneg (‖X j ω‖ ^ 4 - |nu (S k) 1| ^ 2)]
          exact (pow_le_pow_left₀ (abs_nonneg _) hle 4).trans hp)
    exact memLp_of_integrable_abs_pow_t2 (by decide : 0 < 4) hmeas hint
  have hA_mem : MemLp A 2 (P k) := by
    have hdiff : MemLp
        (fun ω ↦ (‖X i₀ ω‖ ^ 2 - nu (S k) 1) - (‖X i₁ ω‖ ^ 2 - nu (S k) 1)) 4 (P k) :=
      (hy_mem4 i₀).sub (hy_mem4 i₁)
    have h4_int : Integrable (fun ω ↦ |A ω| ^ 2) (P k) := by
      have hsub := hdiff.integrable_norm_pow (by decide : 4 ≠ 0)
      refine hsub.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [A]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖X i₀ ω‖ ^ 2 - ‖X i₁ ω‖ ^ 2)),
        show (‖X i₀ ω‖ ^ 2 - nu (S k) 1) - (‖X i₁ ω‖ ^ 2 - nu (S k) 1) =
          ‖X i₀ ω‖ ^ 2 - ‖X i₁ ω‖ ^ 2 by ring,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    have hmeas : AEStronglyMeasurable A (P k) := by
      have hm (j : Fin (n k)) : AEMeasurable (fun ω ↦ ‖X j ω‖ ^ 2) (P k) :=
        (continuous_norm.pow 2).measurable.comp_aemeasurable (h.aemeasurable_obsVec k j)
      have haeq : A =ᵐ[P k] fun ω ↦
          ((hm i₀).mk (fun ω ↦ ‖X i₀ ω‖ ^ 2) ω -
            (hm i₁).mk (fun ω ↦ ‖X i₁ ω‖ ^ 2) ω) ^ 2 := by
        filter_upwards [(hm i₀).ae_eq_mk, (hm i₁).ae_eq_mk] with ω hω0 hω1
        dsimp only [A]; rw [← hω0, ← hω1]
      exact (Measurable.aestronglyMeasurable
        (((hm i₀).measurable_mk.sub (hm i₁).measurable_mk).pow_const 2)).congr haeq.symm
    exact memLp_of_integrable_abs_pow_t2 (by decide : 0 < 2) hmeas h4_int
  have hB_mem : MemLp B 2 (P k) := by
    have h8 := integrable_norm_pow_obsVec h k i₀ (r := 8) (by decide)
    have h8' := integrable_norm_pow_obsVec h k i₁ (r := 8) (by decide)
    have hpair_meas : AEMeasurable (fun ω ↦ (X i₀ ω, X i₁ ω)) (P k) :=
      (h.aemeasurable_obsVec k i₀).prodMk (h.aemeasurable_obsVec k i₁)
    have hmeas : AEStronglyMeasurable B (P k) :=
      (((continuous_fst.inner continuous_snd).pow 2).measurable.comp_aemeasurable
        hpair_meas).aestronglyMeasurable
    have h4_int : Integrable (fun ω ↦ |B ω| ^ 2) (P k) :=
      ((h8.add h8').const_mul (1 / 2 : ℝ)).mono'
        ((continuous_abs.pow 2).comp_aestronglyMeasurable hmeas) (Eventually.of_forall fun ω ↦ by
          dsimp only [B, Pi.add_apply]
          rw [Real.norm_eq_abs, abs_pow, abs_abs, abs_of_nonneg (sq_nonneg _)]
          have hcs : ⟪X i₀ ω, X i₁ ω⟫_ℝ ^ 2 ≤ ‖X i₀ ω‖ ^ 2 * ‖X i₁ ω‖ ^ 2 := by
            simpa only [sq_abs, mul_pow] using
              pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (X i₀ ω) (X i₁ ω)) 2
          have h4 : (⟪X i₀ ω, X i₁ ω⟫_ℝ ^ 2) ^ 2 ≤ ‖X i₀ ω‖ ^ 4 * ‖X i₁ ω‖ ^ 4 := by
            calc (⟪X i₀ ω, X i₁ ω⟫_ℝ ^ 2) ^ 2
                ≤ (‖X i₀ ω‖ ^ 2 * ‖X i₁ ω‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
              _ = ‖X i₀ ω‖ ^ 4 * ‖X i₁ ω‖ ^ 4 := by ring
          calc (⟪X i₀ ω, X i₁ ω⟫_ℝ ^ 2) ^ 2
              ≤ ‖X i₀ ω‖ ^ 4 * ‖X i₁ ω‖ ^ 4 := h4
            _ ≤ 1 / 2 * (‖obsVec S u ξ k i₀ ω‖ ^ 8 + ‖obsVec S u ξ k i₁ ω‖ ^ 8) := by
                change ‖X i₀ ω‖ ^ 4 * ‖X i₁ ω‖ ^ 4 ≤ 1 / 2 * (‖X i₀ ω‖ ^ 8 + ‖X i₁ ω‖ ^ 8)
                nlinarith [sq_nonneg (‖X i₀ ω‖ ^ 4 - ‖X i₁ ω‖ ^ 4)])
    exact memLp_of_integrable_abs_pow_t2 (by decide : 0 < 2) hmeas h4_int
  have hvar_le : psi2Param (n k) (p k) (P k) (X i₀) ≤
      2 * c₁ ^ 2 * Var[A; P k] + 2 * c₂ ^ 2 * Var[B; P k] := by
    rw [← psi2Param_eq_var h k hne]
    have hhk : (fun ω ↦ hKernel (n k) (X i₀ ω) (X i₁ ω)) = c₁ • A - c₂ • B := funext fun ω ↦ by
      dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, A, B, c₁, c₂]
      exact hKernel_def (n k) (X i₀ ω) (X i₁ ω)
    rw [hhk, variance_sub (hA_mem.const_smul c₁) (hB_mem.const_smul c₂)]
    have hcov_nn : 0 ≤ Var[c₁ • A + c₂ • B; P k] := variance_nonneg _ _
    rw [variance_add (hA_mem.const_smul c₁) (hB_mem.const_smul c₂)] at hcov_nn
    rw [variance_smul, variance_smul] at hcov_nn ⊢
    linarith
  have hB_var : Var[B; P k] =
      3 * ellipticalRatio (P k) (p k) (ξ k i₀) 2 ^ 2 * (nu (S k) 2 ^ 2 + 2 * nu (S k) 4) -
        nu (S k) 2 ^ 2 :=
    var_inner_sq_obsVec h k hne
  have hA_var : Var[A; P k] ≤
      4 * ∫ ω, (‖X i₀ ω‖ ^ 2 - nu (S k) 1) ^ 4 ∂P k + 12 * varsigmaSq (P k) (X i₀) ^ 2 := by
    let Y₀ : Ω k → ℝ := fun ω ↦ ‖X i₀ ω‖ ^ 2 - nu (S k) 1
    let Y₁ : Ω k → ℝ := fun ω ↦ ‖X i₁ ω‖ ^ 2 - nu (S k) 1
    have hvarA : Var[A; P k] ≤ ∫ ω, A ω ^ 2 ∂P k := by
      rw [variance_eq_sub hA_mem]
      change ∫ ω, A ω ^ 2 ∂P k - (∫ ω, A ω ∂P k) ^ 2 ≤ ∫ ω, A ω ^ 2 ∂P k
      linarith [sq_nonneg (∫ ω, A ω ∂P k)]
    have hA2_eq (ω : Ω k) : A ω ^ 2 =
        Y₀ ω ^ 4 - 4 * Y₀ ω ^ 3 * Y₁ ω + 6 * Y₀ ω ^ 2 * Y₁ ω ^ 2 - 4 * Y₀ ω * Y₁ ω ^ 3 +
          Y₁ ω ^ 4 := by
      dsimp only [A, Y₀, Y₁]; ring
    have hind : IndepFun Y₀ Y₁ (P k) :=
      ((h.iIndepFun_obsVec k).indepFun hne).comp
        ((continuous_norm.pow 2).sub continuous_const).measurable
        ((continuous_norm.pow 2).sub continuous_const).measurable
    have hid : IdentDistrib Y₁ Y₀ (P k) (P k) :=
      (h.identDistrib_obsVec k i₁).comp ((continuous_norm.pow 2).sub continuous_const).measurable
    have hy0_4 : Integrable (fun ω ↦ Y₀ ω ^ 4) (P k) := by
      simpa only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using
        (hy_mem4 i₀).integrable_norm_pow (by decide)
    have hy1_4 : Integrable (fun ω ↦ Y₁ ω ^ 4) (P k) := by
      simpa only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using
        (hy_mem4 i₁).integrable_norm_pow (by decide)
    have hy0_1 : Integrable Y₀ (P k) := (hy_mem4 i₀).integrable (by norm_num)
    have hy1_1 : Integrable Y₁ (P k) := (hy_mem4 i₁).integrable (by norm_num)
    have hy0_2 : Integrable (fun ω ↦ Y₀ ω ^ 2) (P k) := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        ((hy_mem4 i₀).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_norm_pow (by decide)
    have hy1_2 : Integrable (fun ω ↦ Y₁ ω ^ 2) (P k) := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        ((hy_mem4 i₁).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_norm_pow (by decide)
    have hy0_3 : Integrable (fun ω ↦ Y₀ ω ^ 3) (P k) := by
      have h3m : Integrable (fun ω ↦ ‖Y₀ ω‖ ^ 3) (P k) :=
        ((hy_mem4 i₀).mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4)).integrable_norm_pow (by decide)
      exact h3m.mono' ((hy_mem4 i₀).aestronglyMeasurable.pow 3)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
    have hy1_3 : Integrable (fun ω ↦ Y₁ ω ^ 3) (P k) := by
      have h3m : Integrable (fun ω ↦ ‖Y₁ ω‖ ^ 3) (P k) :=
        ((hy_mem4 i₁).mono_exponent (by norm_num : (3 : ℝ≥0∞) ≤ 4)).integrable_norm_pow (by decide)
      exact h3m.mono' ((hy_mem4 i₁).aestronglyMeasurable.pow 3)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
    have hy0_mean : ∫ ω, Y₀ ω ∂P k = 0 := by
      have h2 := integrable_norm_pow_obsVec h k i₀ (r := 2) (by decide)
      rw [show Y₀ = fun ω ↦ ‖X i₀ ω‖ ^ 2 - nu (S k) 1 from rfl,
        integral_sub h2 (integrable_const _), integral_norm_sq_obsVec h k i₀,
        integral_const, probReal_univ, one_smul, sub_self]
    have h_31 : Integrable (fun ω ↦ Y₀ ω ^ 3 * Y₁ ω) (P k) :=
      (hind.comp (measurable_id.pow_const 3) measurable_id).integrable_mul hy0_3 hy1_1
    have h_22 : Integrable (fun ω ↦ Y₀ ω ^ 2 * Y₁ ω ^ 2) (P k) :=
      (hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul hy0_2 hy1_2
    have h_13 : Integrable (fun ω ↦ Y₀ ω * Y₁ ω ^ 3) (P k) :=
      (hind.comp measurable_id (measurable_id.pow_const 3)).integrable_mul hy0_1 hy1_3
    have h_int_31 : ∫ ω, Y₀ ω ^ 3 * Y₁ ω ∂P k = 0 := by
      have hm := (hind.comp (measurable_id.pow_const 3) measurable_id).integral_mul_eq_mul_integral
        hy0_3.aestronglyMeasurable hy1_1.aestronglyMeasurable
      have h1m : ∫ ω, Y₁ ω ∂P k = 0 := by rw [hid.integral_eq]; exact hy0_mean
      simp only [Pi.mul_apply, Function.comp_apply, id_eq] at hm
      rw [hm, h1m, mul_zero]
    have h_int_13 : ∫ ω, Y₀ ω * Y₁ ω ^ 3 ∂P k = 0 := by
      have hm := (hind.comp measurable_id (measurable_id.pow_const 3)).integral_mul_eq_mul_integral
        hy0_1.aestronglyMeasurable hy1_3.aestronglyMeasurable
      simp only [Pi.mul_apply, Function.comp_apply, id_eq] at hm
      rw [hm, hy0_mean, zero_mul]
    have h_int_22 : ∫ ω, Y₀ ω ^ 2 * Y₁ ω ^ 2 ∂P k = varsigmaSq (P k) (X i₀) ^ 2 := by
      have hm := (hind.comp (measurable_id.pow_const 2)
        (measurable_id.pow_const 2)).integral_mul_eq_mul_integral
        hy0_2.aestronglyMeasurable hy1_2.aestronglyMeasurable
      have hid2 : ∫ ω, Y₁ ω ^ 2 ∂P k = ∫ ω, Y₀ ω ^ 2 ∂P k :=
        (hid.comp (measurable_id.pow_const 2)).integral_eq
      simp only [Pi.mul_apply, Function.comp_apply, id_eq] at hm
      rw [hm, hid2, ← sq, show ∫ ω, Y₀ ω ^ 2 ∂P k = varsigmaSq (P k) (X i₀) from
        integral_norm_sq_sub_trace_sq_obsVec h k i₀]
    have h_int_14 : ∫ ω, Y₁ ω ^ 4 ∂P k = ∫ ω, Y₀ ω ^ 4 ∂P k :=
      (hid.comp (measurable_id.pow_const 4)).integral_eq
    have hi_01 : Integrable (fun ω ↦ Y₀ ω ^ 4 - 4 * (Y₀ ω ^ 3 * Y₁ ω)) (P k) :=
      hy0_4.sub (h_31.const_mul 4)
    have hi_012 : Integrable
        (fun ω ↦ Y₀ ω ^ 4 - 4 * (Y₀ ω ^ 3 * Y₁ ω) + 6 * (Y₀ ω ^ 2 * Y₁ ω ^ 2)) (P k) :=
      hi_01.add (h_22.const_mul 6)
    have hi_0123 : Integrable
        (fun ω ↦ Y₀ ω ^ 4 - 4 * (Y₀ ω ^ 3 * Y₁ ω) + 6 * (Y₀ ω ^ 2 * Y₁ ω ^ 2) -
          4 * (Y₀ ω * Y₁ ω ^ 3)) (P k) :=
      hi_012.sub (h_13.const_mul 4)
    have hint_A2 : ∫ ω, A ω ^ 2 ∂P k =
        2 * ∫ ω, Y₀ ω ^ 4 ∂P k + 6 * varsigmaSq (P k) (X i₀) ^ 2 := by
      have hpt : (fun ω ↦ A ω ^ 2) = fun ω ↦
          ((Y₀ ω ^ 4 - 4 * (Y₀ ω ^ 3 * Y₁ ω) + 6 * (Y₀ ω ^ 2 * Y₁ ω ^ 2)) -
            4 * (Y₀ ω * Y₁ ω ^ 3)) + Y₁ ω ^ 4 := funext fun ω ↦ by
        rw [hA2_eq]; ring
      have ha1 : ∫ ω, Y₀ ω ^ 4 - 4 * (Y₀ ω ^ 3 * Y₁ ω) ∂P k = ∫ ω, Y₀ ω ^ 4 ∂P k := by
        rw [integral_sub hy0_4 (h_31.const_mul 4), integral_const_mul, h_int_31, mul_zero, sub_zero]
      have ha2 : ∫ ω, Y₀ ω ^ 4 - 4 * (Y₀ ω ^ 3 * Y₁ ω) + 6 * (Y₀ ω ^ 2 * Y₁ ω ^ 2) ∂P k =
          ∫ ω, Y₀ ω ^ 4 ∂P k + 6 * varsigmaSq (P k) (X i₀) ^ 2 := by
        rw [integral_add hi_01 (h_22.const_mul 6), integral_const_mul, ha1, h_int_22]
      rw [hpt, integral_add hi_0123 hy1_4, integral_sub hi_012 (h_13.const_mul 4),
        integral_const_mul, h_int_13, mul_zero, sub_zero, ha2, h_int_14]
      ring
    have hy04_nn : 0 ≤ ∫ ω, Y₀ ω ^ 4 ∂P k :=
      integral_nonneg fun ω ↦ by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
    linarith [sq_nonneg (varsigmaSq (P k) (X i₀))]
  calc psi2Param (n k) (p k) (P k) (X i₀)
      ≤ 2 * c₁ ^ 2 * Var[A; P k] + 2 * c₂ ^ 2 * Var[B; P k] := hvar_le
    _ ≤ 2 * c₁ ^ 2 * (4 * ∫ ω, (‖X i₀ ω‖ ^ 2 - nu (S k) 1) ^ 4 ∂P k +
          12 * varsigmaSq (P k) (X i₀) ^ 2) + 2 * c₂ ^ 2 * Var[B; P k] := by
        gcongr
    _ = _ := by rw [hB_var]

theorem tendsto_c1_c2 (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ (1 / 2 : ℝ) - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun k ↦ 2 * ((n k : ℝ) - 2) / (n k : ℝ)) atTop (𝓝 2) := by
  have hn_inv : Tendsto (fun k ↦ ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.n_tendsto)
  have hc1 :
      Tendsto (fun k ↦ (1 / 2 : ℝ) - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) atTop (𝓝 (1 / 2)) := by
    have hsub : Tendsto (fun k ↦ (1 / 2 : ℝ) - 2 * ((n k : ℝ))⁻¹ + 4 * (((n k : ℝ))⁻¹) ^ 2)
        atTop (𝓝 (1 / 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hn_inv.const_mul 2)).add
        ((hn_inv.pow 2).const_mul 4)
    refine hsub.congr' (Eventually.of_forall fun k ↦ ?_)
    have hn_ne : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (h.n_pos k)).ne'
    dsimp only; field_simp [hn_ne]; ring
  have hc2 : Tendsto (fun k ↦ 2 * ((n k : ℝ) - 2) / (n k : ℝ)) atTop (𝓝 2) := by
    have hsub : Tendsto (fun k ↦ 2 - 4 * ((n k : ℝ))⁻¹) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (hn_inv.const_mul 4)
    refine hsub.congr' (Eventually.of_forall fun k ↦ ?_)
    have hn_ne : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (h.n_pos k)).ne'
    dsimp only; field_simp [hn_ne]; ring
  exact ⟨hc1, hc2⟩

theorem tendsto_fourth_central_moment_rem (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ (p k : ℝ) * ((3 : ℝ) - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
        4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4)) atTop (𝓝 0) := by
  have h1 := tendsto_ellipticalRatio_four_comb_zero h
  have hr2 := tendsto_ellipticalRatio_one h 2 (by decide)
  have hm := tendsto_mul_ellipticalRatio_two_sub_one h
  have hr2_sq :
      Tendsto (fun k ↦ (p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) ^ 2)
        atTop (𝓝 0) := by
    have hprod := hm.mul (hr2.sub (tendsto_const_nhds (x := (1 : ℝ))))
    rw [sub_self, mul_zero] at hprod
    refine hprod.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only; ring
  have hcomb := h1.neg.sub hr2_sq
  rw [neg_zero, sub_zero] at hcomb
  refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only; ring

theorem tendsto_fourth_central_moment_mid (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ (p k : ℝ) ^ (3 / 4 : ℝ) *
      (12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
        2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4))) atTop (𝓝 0) := by
  have h2 := (tendsto_ellipticalRatio_sub_one h 2 (by decide)).const_mul 12
  have h3 := (tendsto_ellipticalRatio_sub_one h 3 (by decide)).const_mul 24
  have h4 := (tendsto_ellipticalRatio_sub_one h 4 (by decide)).const_mul 12
  have hcomb := (h2.sub h3).add h4
  simp only [mul_zero, sub_zero, add_zero] at hcomb
  refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only; ring

theorem smallRank_nu_bounds (h : IsEllipticalNullArray n p P S u ξ τ)
    {C : ℝ} (hsmall : ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    (∀ᶠ k in atTop, nu (S k) 1 ^ 2 ≤ C * √(p k : ℝ) * nu (S k) 2) ∧
      (∀ᶠ k in atTop, nu (S k) 1 ^ 4 / ((p k : ℝ) * nu (S k) 2 ^ 2) ≤ C ^ 2) ∧
      (∀ᶠ k in atTop, nu (S k) 1 ^ 2 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2) ≤
        C / (p k : ℝ) ^ (1 / 4 : ℝ)) ∧
      (∀ᶠ k in atTop, nu (S k) 1 * nu (S k) 3 / nu (S k) 2 ^ 2 ≤
        √C * (p k : ℝ) ^ (1 / 4 : ℝ)) ∧
      (∀ᶠ k in atTop, nu (S k) 1 * nu (S k) 3 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2 ^ 2) ≤
        √C / (p k : ℝ) ^ (1 / 2 : ℝ)) := by
  have h1 : ∀ᶠ k in atTop, nu (S k) 1 ^ 2 ≤ C * √(p k : ℝ) * nu (S k) 2 :=
    hsmall.mono fun k hk ↦ by
      have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
      rw [stableRank_def, divOne_of_ne_zero hnu2.ne'] at hk
      exact (div_le_iff₀ hnu2).mp hk
  have hC_nn : 0 ≤ C := by
    obtain ⟨k, hk⟩ := h1.exists
    have hnu1 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1
    have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    by_contra hlt
    have hCneg : C < 0 := not_le.mp hlt
    have hneg : C * √(p k : ℝ) * nu (S k) 2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hCneg (Real.sqrt_pos.mpr hp_pos)) hnu2
    linarith [pow_pos hnu1 2]
  have h2 : ∀ᶠ k in atTop, nu (S k) 1 ^ 4 / ((p k : ℝ) * nu (S k) 2 ^ 2) ≤ C ^ 2 :=
    h1.mono fun k hk ↦ by
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
      have hsq : nu (S k) 1 ^ 4 ≤ (C * √(p k : ℝ) * nu (S k) 2) ^ 2 := by
        simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) hk 2
      have hrhs : (C * √(p k : ℝ) * nu (S k) 2) ^ 2 = C ^ 2 * ((p k : ℝ) * nu (S k) 2 ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hp_pos.le]; ring
      rw [div_le_iff₀ (mul_pos hp_pos (sq_pos_of_pos hnu2))]
      exact hsq.trans_eq hrhs
  have h3 : ∀ᶠ k in atTop, nu (S k) 1 ^ 2 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2) ≤
      C / (p k : ℝ) ^ (1 / 4 : ℝ) :=
    h1.mono fun k hk ↦ by
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
      have hsqrt : √(p k : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ) = (p k : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]; norm_num
      rw [div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hp_pos _) hnu2)
        (Real.rpow_pos_of_pos hp_pos _)]
      calc nu (S k) 1 ^ 2 * (p k : ℝ) ^ (1 / 4 : ℝ)
          ≤ (C * √(p k : ℝ) * nu (S k) 2) * (p k : ℝ) ^ (1 / 4 : ℝ) := by gcongr
        _ = C * ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2) := by rw [← hsqrt]; ring
  have h4 : ∀ᶠ k in atTop,
      nu (S k) 1 * nu (S k) 3 / nu (S k) 2 ^ 2 ≤ √C * (p k : ℝ) ^ (1 / 4 : ℝ) :=
    h1.mono fun k hk ↦ by
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hnu1 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1
      have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
      have hsqrt1 : nu (S k) 1 ≤ √C * (p k : ℝ) ^ (1 / 4 : ℝ) * √(nu (S k) 2) := by
        have hs := (Real.sqrt_sq hnu1.le).symm.trans_le (Real.sqrt_le_sqrt hk)
        rw [Real.sqrt_mul (mul_nonneg hC_nn (Real.sqrt_nonneg _)), Real.sqrt_mul hC_nn,
          Real.sqrt_eq_rpow (√(p k : ℝ)), Real.sqrt_eq_rpow (p k : ℝ),
          ← Real.rpow_mul hp_pos.le,
          show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at hs
        exact hs
      have h3le := nu_three_le_sqrt_nu_two_mul_nu_two (h.sigma_posSemidef k)
      rw [div_le_iff₀ (sq_pos_of_pos hnu2)]
      calc nu (S k) 1 * nu (S k) 3
          ≤ (√C * (p k : ℝ) ^ (1 / 4 : ℝ) * √(nu (S k) 2)) * (√(nu (S k) 2) * nu (S k) 2) :=
            mul_le_mul hsqrt1 h3le (nu_nonneg (h.sigma_posSemidef k) 3) (by positivity)
        _ = √C * (p k : ℝ) ^ (1 / 4 : ℝ) * ((√(nu (S k) 2) * √(nu (S k) 2)) * nu (S k) 2) := by
            ring
        _ = √C * (p k : ℝ) ^ (1 / 4 : ℝ) * nu (S k) 2 ^ 2 := by
            rw [Real.mul_self_sqrt hnu2.le]; ring
  have h5 : ∀ᶠ k in atTop, nu (S k) 1 * nu (S k) 3 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2 ^ 2) ≤
      √C / (p k : ℝ) ^ (1 / 2 : ℝ) :=
    h4.mono fun k hk ↦ by
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
      have hadd : (p k : ℝ) ^ (1 / 4 : ℝ) * (p k : ℝ) ^ (1 / 2 : ℝ) = (p k : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hp_pos]; norm_num
      rw [div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hp_pos _) (sq_pos_of_pos hnu2))
        (Real.rpow_pos_of_pos hp_pos _)]
      calc nu (S k) 1 * nu (S k) 3 * (p k : ℝ) ^ (1 / 2 : ℝ)
          ≤ (√C * (p k : ℝ) ^ (1 / 4 : ℝ) * nu (S k) 2 ^ 2) * (p k : ℝ) ^ (1 / 2 : ℝ) := by
            have := (div_le_iff₀ (sq_pos_of_pos hnu2)).mp hk
            gcongr
        _ = √C * ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2 ^ 2) := by rw [← hadd]; ring
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Asymptotic bound for `ψ₂` in the large stable-rank regime: `ψ₂ = o(ν₁⁴)` (`lem:psi2`). -/
theorem tendsto_psi2_div_nu_one_pow_four (h : IsEllipticalNullArray n p P S u ξ τ)
    (hlarge : Tendsto (fun k ↦ stableRank (S k) / √(p k : ℝ)) atTop atTop) :
    Tendsto (fun k ↦ psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) /
      nu (S k) 1 ^ 4) atTop (𝓝 0) := by
  obtain ⟨hnu2_lim, _, hnu4_lim, hnu3_0⟩ := tendsto_largeRank_nu_ratios h hlarge
  have hnu2_div : Tendsto (fun k ↦ nu (S k) 2 / nu (S k) 1 ^ 2) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ √(nu (S k) 2 ^ 2 / nu (S k) 1 ^ 4)) atTop (𝓝 0) := by
      have hs0 := (Real.continuous_sqrt.tendsto 0).comp hnu2_lim
      rw [Real.sqrt_zero] at hs0
      exact hs0
    refine hsqrt.congr' (Eventually.of_forall fun k ↦ ?_)
    have hS := h.sigma_posSemidef k
    have h2 := nu_nonneg hS 2
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h2,
      show nu (S k) 1 ^ 4 = (nu (S k) 1 ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hnu4_0 : Tendsto (fun k ↦ nu (S k) 4 / nu (S k) 1 ^ 4) atTop (𝓝 0) := by
    have hm := (tendsto_inv_p_rpow_t2 h one_pos).mul hnu4_lim
    rw [zero_mul] at hm
    refine hm.congr' (Eventually.of_forall fun k ↦ ?_)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    dsimp only; rw [Real.rpow_one]; field_simp [hp_pos.ne']
  have hfourth : Tendsto (fun k ↦ (∫ ω, (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 - nu (S k) 1) ^ 4
      ∂P k) / nu (S k) 1 ^ 4) atTop (𝓝 0) := by
    have hr2 := tendsto_ellipticalRatio_one h 2 (by decide)
    have hr3 := tendsto_ellipticalRatio_one h 3 (by decide)
    have hr4 := tendsto_ellipticalRatio_one h 4 (by decide)
    have ht1 := (hr4.const_mul 48).mul hnu4_0
    have ht2 := (hr4.const_mul 12).mul hnu2_lim
    have ht3 := ((hr3.sub hr4).const_mul 32).mul hnu3_0
    have ht4 := (((hr2.sub (hr3.const_mul 2)).add hr4).const_mul 12).mul hnu2_div
    have ht5 : Tendsto (fun k ↦ 3 - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
        4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) atTop (𝓝 0) := by
      have hsub := ((tendsto_const_nhds (x := (3 : ℝ))).sub (hr2.const_mul 6)).add
        (hr3.const_mul 4) |>.sub hr4
      norm_num at hsub; exact hsub
    simp only [mul_zero] at ht1 ht2 ht3 ht4
    have hcomb := (((ht1.add ht2).sub ht3).add ht4).sub ht5
    simp only [add_zero, sub_zero] at hcomb
    refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
    have hnu1_ne : nu (S k) 1 ≠ 0 :=
      (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1.ne'
    dsimp only; rw [integral_norm_sq_sub_trace_pow_four_obsVec h k]
    field_simp [hnu1_ne]
  have hvarsig : Tendsto (fun k ↦ varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ^ 2 /
      nu (S k) 1 ^ 4) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / nu (S k) 1 ^ 2)
        atTop (𝓝 0) := by
      have hr2_sub := (tendsto_ellipticalRatio_one h 2 (by decide)).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      rw [sub_self] at hr2_sub
      have hcomb := hr2_sub.add
        (((tendsto_ellipticalRatio_one h 2 (by decide)).const_mul 2).mul hnu2_div)
      rw [mul_zero, add_zero] at hcomb
      refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
      have hnu1 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1
      dsimp only; rw [varsigmaSq_obsVec_eq h k ⟨0, h.n_pos k⟩]
      field_simp [hnu1.ne']; ring
    simpa only [div_pow, show (nu (S _) 1 ^ 2) ^ 2 = nu (S _) 1 ^ 4 by ring,
      zero_pow (by decide : 2 ≠ 0)] using h1.pow 2
  have hB : Tendsto (fun k ↦ (3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 *
      (nu (S k) 2 ^ 2 + 2 * nu (S k) 4) - nu (S k) 2 ^ 2) / nu (S k) 1 ^ 4) atTop (𝓝 0) := by
    have hr2_sq := ((tendsto_ellipticalRatio_one h 2 (by decide)).pow 2).const_mul 3
    have hcomb := (hr2_sq.mul (hnu2_lim.add (hnu4_0.const_mul 2))).sub hnu2_lim
    simp only [mul_zero, add_zero, sub_zero] at hcomb
    refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
    have hnu1_ne : nu (S k) 1 ^ 4 ≠ 0 := (nu_one_pow_four_pos h k).ne'
    dsimp only; field_simp [hnu1_ne]
  obtain ⟨hc1, hc2⟩ := tendsto_c1_c2 h
  have hupper :=
    ((hc1.pow 2 |>.const_mul 2).mul ((hfourth.const_mul 4).add (hvarsig.const_mul 12))).add
      ((hc2.pow 2 |>.const_mul 2).mul hB)
  simp only [mul_zero, add_zero] at hupper
  refine squeeze_zero' (Eventually.of_forall fun k ↦
      div_nonneg (psi2Param_nonneg _ _ _ _) (nu_one_pow_four_pos h k).le) ?_ hupper
  filter_upwards [(h.n_tendsto.eventually_ge_atTop 4)] with k hn4
  calc psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / nu (S k) 1 ^ 4
      ≤ (2 * (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) ^ 2 *
            (4 * ∫ ω, (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 - nu (S k) 1) ^ 4 ∂P k +
              12 * varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ^ 2) +
          2 * (2 * ((n k : ℝ) - 2) / (n k : ℝ)) ^ 2 *
            (3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 *
              (nu (S k) 2 ^ 2 + 2 * nu (S k) 4) - nu (S k) 2 ^ 2)) / nu (S k) 1 ^ 4 :=
        div_le_div_of_nonneg_right (psi2Param_le_bound h k hn4) (nu_one_pow_four_pos h k).le
    _ = _ := by ring

theorem tendsto_fourth_central_moment_div_nu_two_sq_smallRank
    (h : IsEllipticalNullArray n p P S u ξ τ)
    {C : ℝ} (_hC : 0 < C) (hsmall : ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    ∀ᶠ k in atTop,
      (∫ ω, (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 - nu (S k) 1) ^ 4 ∂P k) / nu (S k) 2 ^ 2 ≤
        64 * (48 + 12 + 1) := by
  obtain ⟨_, hbdd_r4, hsr_le, _, hsr_3⟩ := smallRank_nu_bounds h hsmall
  have hr2 := tendsto_ellipticalRatio_one h 2 (by decide)
  have hr3 := tendsto_ellipticalRatio_one h 3 (by decide)
  have hr4 := tendsto_ellipticalRatio_one h 4 (by decide)
  have hrem : Tendsto (fun k ↦ ((3 : ℝ) - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
      4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) *
      (nu (S k) 1 ^ 4 / nu (S k) 2 ^ 2)) atTop (𝓝 0) := by
    have hupper := (tendsto_fourth_central_moment_rem h).abs.const_mul (C ^ 2)
    rw [abs_zero, mul_zero] at hupper
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [hbdd_r4] with k hk
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hnu2_sq := nu_two_sq_pos h k
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (nu_one_pow_four_pos h k).le hnu2_sq.le)]
    calc |((3 : ℝ) - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
            4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4)| *
          (nu (S k) 1 ^ 4 / nu (S k) 2 ^ 2)
        = (|(3 : ℝ) - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
            4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4| * |(p k : ℝ)|) *
          (nu (S k) 1 ^ 4 / ((p k : ℝ) * nu (S k) 2 ^ 2)) := by
          rw [abs_of_pos hp_pos]; field_simp [hp_pos.ne']
      _ = |(p k : ℝ) * ((3 : ℝ) - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
            4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4)| *
          (nu (S k) 1 ^ 4 / ((p k : ℝ) * nu (S k) 2 ^ 2)) := by
          rw [← abs_mul, mul_comm (p k : ℝ)]; ring_nf
      _ ≤ |(p k : ℝ) * ((3 : ℝ) - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
            4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4)| * C ^ 2 := by gcongr
      _ = C ^ 2 * _ := mul_comm _ _
  have hmid : Tendsto (fun k ↦ 12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
      2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) *
      (nu (S k) 1 ^ 2 * nu (S k) 2 / nu (S k) 2 ^ 2)) atTop (𝓝 0) := by
    have hupper := (tendsto_fourth_central_moment_mid h).abs.mul
      ((tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C)
    rw [abs_zero, mul_zero, mul_zero] at hupper
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [hsr_le] with k hk
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hp34 : (0 : ℝ) < (p k : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hnu2.le) (sq_pos_of_pos hnu2).le),
      show nu (S k) 1 ^ 2 * nu (S k) 2 / nu (S k) 2 ^ 2 =
        (p k : ℝ) ^ (3 / 4 : ℝ) * (nu (S k) 1 ^ 2 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2)) by
        field_simp [hp34.ne', hnu2.ne']]
    calc |12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
            2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4)| *
          ((p k : ℝ) ^ (3 / 4 : ℝ) * (nu (S k) 1 ^ 2 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2)))
        = (|(p k : ℝ) ^ (3 / 4 : ℝ)| * |12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
            2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4)|) *
          (nu (S k) 1 ^ 2 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2)) := by
          rw [abs_of_pos hp34]; ring
      _ = |(p k : ℝ) ^ (3 / 4 : ℝ) *
            (12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
              2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
              ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4))| *
          (nu (S k) 1 ^ 2 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2)) := by
          rw [← abs_mul]
      _ ≤ |(p k : ℝ) ^ (3 / 4 : ℝ) *
            (12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
              2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
              ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4))| *
          (C * ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹) := by
          gcongr; exact hk.trans_eq (div_eq_mul_inv _ _)
  have hcubic : Tendsto (fun k ↦ 32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) *
      (nu (S k) 1 * nu (S k) 3 / nu (S k) 2 ^ 2)) atTop (𝓝 0) := by
    have hdiff_p34 : Tendsto (fun k ↦ (p k : ℝ) ^ (3 / 4 : ℝ) *
        (32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
          ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4))) atTop (𝓝 0) := by
      have h34 := ((tendsto_ellipticalRatio_sub_one h 3 (by decide)).sub
        (tendsto_ellipticalRatio_sub_one h 4 (by decide))).const_mul 32
      rw [sub_self, mul_zero] at h34
      refine h34.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only; ring
    have hupper := hdiff_p34.abs.mul
      ((tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (√C))
    rw [abs_zero, mul_zero, mul_zero] at hupper
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [hsr_3] with k hk
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hp34 : (0 : ℝ) < (p k : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    have hnu13 : 0 ≤ nu (S k) 1 * nu (S k) 3 :=
      mul_nonneg (nu_nonneg (h.sigma_posSemidef k) 1) (nu_nonneg (h.sigma_posSemidef k) 3)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hnu13 (sq_nonneg _)),
      show nu (S k) 1 * nu (S k) 3 / nu (S k) 2 ^ 2 =
        (p k : ℝ) ^ (3 / 4 : ℝ) *
          (nu (S k) 1 * nu (S k) 3 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2 ^ 2)) by
        field_simp [hp34.ne']]
    calc |32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4)| *
          ((p k : ℝ) ^ (3 / 4 : ℝ) *
            (nu (S k) 1 * nu (S k) 3 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2 ^ 2)))
        = (|(p k : ℝ) ^ (3 / 4 : ℝ)| * |32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4)|) *
          (nu (S k) 1 * nu (S k) 3 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2 ^ 2)) := by
          rw [abs_of_pos hp34]; ring
      _ = |(p k : ℝ) ^ (3 / 4 : ℝ) * (32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4))| *
          (nu (S k) 1 * nu (S k) 3 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2 ^ 2)) := by
          rw [← abs_mul]
      _ ≤ |(p k : ℝ) ^ (3 / 4 : ℝ) * (32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4))| *
          (√C * ((p k : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
          gcongr; exact hk.trans_eq (div_eq_mul_inv _ _)
  filter_upwards [hr4.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hcubic.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hcubic.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
    hmid.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hrem.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with
    k hr4_lt hcub_lt hcub_gt hmid_lt hrem_gt
  have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
  have hnu2_sq := nu_two_sq_pos h k
  have hr4_nn : 0 ≤ ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 := by
    rw [ellipticalRatio_def]
    exact div_nonneg (integral_nonneg fun ω ↦ pow_nonneg (h.xi_nonneg k _ ω) _)
      (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)
  have h4_le := nu_four_le_nu_two_sq (h.sigma_posSemidef k)
  rw [integral_norm_sq_sub_trace_pow_four_obsVec h k]
  calc (48 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 * nu (S k) 4 +
          12 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 * nu (S k) 2 ^ 2 -
          32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) * nu (S k) 1 * nu (S k) 3 +
          12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
            2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) * nu (S k) 1 ^ 2 * nu (S k) 2 -
          (3 - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
            4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) * nu (S k) 1 ^ 4) / nu (S k) 2 ^ 2
      = 48 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 * (nu (S k) 4 / nu (S k) 2 ^ 2) +
          12 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 -
          32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) *
            (nu (S k) 1 * nu (S k) 3 / nu (S k) 2 ^ 2) +
          12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
            2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) *
            (nu (S k) 1 ^ 2 * nu (S k) 2 / nu (S k) 2 ^ 2) -
          (3 - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
            4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) *
            (nu (S k) 1 ^ 4 / nu (S k) 2 ^ 2) := by
          field_simp [hnu2.ne']
    _ ≤ 48 * 2 * 1 + 12 * 2 - (-1) + 1 - (-1) := by
          have hdiv4 : nu (S k) 4 / nu (S k) 2 ^ 2 ≤ 1 := (div_le_one hnu2_sq).mpr h4_le
          nlinarith [nu_nonneg (h.sigma_posSemidef k) 4]
    _ ≤ 64 * (48 + 12 + 1) := by norm_num

/-- Small stable-rank bound `ψ₂ ≤ M * ν₂²` eventually when `r(Σ) ≤ C √p` (`lem:psi2`). -/
theorem exists_bound_psi2_smallRank (h : IsEllipticalNullArray n p P S u ξ τ)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop,
      psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ≤ M * nu (S k) 2 ^ 2 := by
  obtain ⟨C, hC, hC_ev⟩ := hsmall
  have hfourth_bdd := tendsto_fourth_central_moment_div_nu_two_sq_smallRank h hC hC_ev
  obtain ⟨hc1, hc2⟩ := tendsto_c1_c2 h
  have hvarsig_div : Tendsto (fun k ↦
      varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / nu (S k) 2) atTop (𝓝 2) := by
    have h1 : Tendsto (fun k ↦ (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) *
        (nu (S k) 1 ^ 2 / nu (S k) 2)) atTop (𝓝 0) := by
      have hm := (tendsto_mul_ellipticalRatio_two_sub_one h).abs.mul
        ((tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C)
      rw [mul_zero, mul_zero] at hm
      refine squeeze_zero_norm' ?_ hm
      filter_upwards [hC_ev] with k hk
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
      rw [stableRank_def, divOne_of_ne_zero hnu2.ne'] at hk
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hnu2.le)]
      calc |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1| *
            (nu (S k) 1 ^ 2 / nu (S k) 2)
          ≤ |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1| * (C * √(p k : ℝ)) := by gcongr
        _ = (|(p k : ℝ)| * |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1|) *
              (C * (√(p k : ℝ) / (p k : ℝ))) := by
            rw [abs_of_pos hp_pos]; field_simp [hp_pos.ne']
        _ = |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| *
              (C * ((p k : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
            rw [← abs_mul, Real.sqrt_eq_rpow]
            have hp_sqrt : ((p k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = p k := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
            field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos _).ne']
            rw [hp_sqrt, mul_comm]
    have hcomb := h1.add ((tendsto_ellipticalRatio_one h 2 (by decide)).const_mul 2)
    rw [zero_add, mul_one] at hcomb
    refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
    have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    dsimp only; rw [varsigmaSq_obsVec_eq h k ⟨0, h.n_pos k⟩]; field_simp [hnu2.ne']; ring
  let M : ℝ := 2 * 1 ^ 2 * (4 * (64 * (48 + 12 + 1)) + 12 * 3 ^ 2) + 2 * 3 ^ 2 * (3 * 2 ^ 2 * 3)
  refine ⟨M, by positivity, ?_⟩
  have hr2 := tendsto_ellipticalRatio_one h 2 (by decide)
  filter_upwards [(h.n_tendsto.eventually_ge_atTop 4), hfourth_bdd,
    hc1.eventually (gt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hc1.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 1 / 2)),
    hc2.eventually (gt_mem_nhds (by norm_num : (2 : ℝ) < 3)),
    hc2.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 2)),
    hvarsig_div.eventually (gt_mem_nhds (by norm_num : (2 : ℝ) < 3)),
    hvarsig_div.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 2)),
    hr2.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hr2.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with
    k hn4 hf_le hc1_lt hc1_gt hc2_lt hc2_gt hv_lt hv_gt hr2_lt hr2_gt
  have hnu2_sq := nu_two_sq_pos h k
  have hc1_sq : (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) ^ 2 ≤ 1 ^ 2 := by nlinarith
  have hc2_sq : (2 * ((n k : ℝ) - 2) / (n k : ℝ)) ^ 2 ≤ 3 ^ 2 := by nlinarith
  have hv_sq : varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ^ 2 ≤ 3 ^ 2 * nu (S k) 2 ^ 2 := by
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ varsigmaSq _ _ / nu (S k) 2) hv_lt.le 2
    rwa [div_pow, div_le_iff₀ hnu2_sq] at hsq
  have hf_int : ∫ ω, (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 - nu (S k) 1) ^ 4 ∂P k ≤
      (64 * (48 + 12 + 1)) * nu (S k) 2 ^ 2 :=
    (div_le_iff₀ hnu2_sq).mp hf_le
  have hB_le : 3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 *
      (nu (S k) 2 ^ 2 + 2 * nu (S k) 4) - nu (S k) 2 ^ 2 ≤ (3 * 2 ^ 2 * 3) * nu (S k) 2 ^ 2 := by
    have h4 := nu_four_le_nu_two_sq (h.sigma_posSemidef k)
    have hr2_sq : ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 ≤ 2 ^ 2 := by nlinarith
    have hsum_le : nu (S k) 2 ^ 2 + 2 * nu (S k) 4 ≤ 3 * nu (S k) 2 ^ 2 := by linarith
    have hb1 : 3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 *
        (nu (S k) 2 ^ 2 + 2 * nu (S k) 4) ≤ 3 * 2 ^ 2 * (3 * nu (S k) 2 ^ 2) := by
      gcongr
      · have := nu_nonneg (h.sigma_posSemidef k) 4; positivity
    linarith [hnu2_sq]
  have h1 := psi2Param_le_bound h k hn4
  have hp1 : 2 * (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) ^ 2 *
      (4 * ∫ ω, (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 - nu (S k) 1) ^ 4 ∂P k +
        12 * varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ^ 2) ≤
      2 * 1 ^ 2 * (4 * (64 * (48 + 12 + 1)) + 12 * 3 ^ 2) * nu (S k) 2 ^ 2 := by
    calc 2 * (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) ^ 2 *
          (4 * ∫ ω, (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 - nu (S k) 1) ^ 4 ∂P k +
            12 * varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ^ 2)
        ≤ 2 * 1 ^ 2 * (4 * ((64 * (48 + 12 + 1)) * nu (S k) 2 ^ 2) +
            12 * (3 ^ 2 * nu (S k) 2 ^ 2)) := by
          gcongr
      _ = 2 * 1 ^ 2 * (4 * (64 * (48 + 12 + 1)) + 12 * 3 ^ 2) * nu (S k) 2 ^ 2 := by ring
  have hp2 : 2 * (2 * ((n k : ℝ) - 2) / (n k : ℝ)) ^ 2 *
      (3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 *
        (nu (S k) 2 ^ 2 + 2 * nu (S k) 4) - nu (S k) 2 ^ 2) ≤
      2 * 3 ^ 2 * (3 * 2 ^ 2 * 3) * nu (S k) 2 ^ 2 := by
    have hB_nn : 0 ≤ 3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 *
        (nu (S k) 2 ^ 2 + 2 * nu (S k) 4) - nu (S k) 2 ^ 2 := by
      have : 0 ≤ Var[fun ω ↦ ⟪obsVec S u ξ k ⟨0, h.n_pos k⟩ ω,
          obsVec S u ξ k ⟨1, by omega⟩ ω⟫_ℝ ^ 2; P k] := variance_nonneg _ _
      have hne01 : (⟨0, h.n_pos k⟩ : Fin (n k)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rwa [var_inner_sq_obsVec h k hne01] at this
    calc 2 * (2 * ((n k : ℝ) - 2) / (n k : ℝ)) ^ 2 *
          (3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 *
            (nu (S k) 2 ^ 2 + 2 * nu (S k) 4) - nu (S k) 2 ^ 2)
        ≤ 2 * 3 ^ 2 * ((3 * 2 ^ 2 * 3) * nu (S k) 2 ^ 2) := by gcongr
      _ = 2 * 3 ^ 2 * (3 * 2 ^ 2 * 3) * nu (S k) 2 ^ 2 := by ring
  calc psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      ≤ _ := h1
    _ ≤ M * nu (S k) 2 ^ 2 := by dsimp only [M]; linarith

theorem psi1Param_exact_decomposition (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
    let X₀ := obsVec S u ξ k i₀
    let c₁ : ℝ := 1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2
    let c₂ : ℝ := 2 * ((n k : ℝ) - 2) / (n k : ℝ)
    psi1Param (n k) (p k) (P k) X₀ =
      c₁ ^ 2 * Var[fun ω ↦ (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 2; P k] +
        c₂ ^ 2 * Var[fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ; P k] -
        2 * c₁ * c₂ * cov[fun ω ↦ (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 2,
          fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ; P k] ∧
      Var[fun ω ↦ (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 2; P k] =
        (∫ ω, (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 4 ∂P k) - varsigmaSq (P k) X₀ ^ 2 ∧
      Var[fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ; P k] =
        (ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1) * nu (S k) 2 ^ 2 +
          2 * ellipticalRatio (P k) (p k) (ξ k i₀) 2 * nu (S k) 4 ∧
      cov[fun ω ↦ (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 2,
          fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ; P k] =
        8 * ellipticalRatio (P k) (p k) (ξ k i₀) 3 * nu (S k) 4 +
          4 * (ellipticalRatio (P k) (p k) (ξ k i₀) 3 -
            ellipticalRatio (P k) (p k) (ξ k i₀) 2) * nu (S k) 1 * nu (S k) 3 +
          2 * (ellipticalRatio (P k) (p k) (ξ k i₀) 3 -
            ellipticalRatio (P k) (p k) (ξ k i₀) 2) * nu (S k) 2 ^ 2 +
          (ellipticalRatio (P k) (p k) (ξ k i₀) 3 -
              3 * ellipticalRatio (P k) (p k) (ξ k i₀) 2 + 2) *
            nu (S k) 1 ^ 2 * nu (S k) 2 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  let X₀ := obsVec S u ξ k i₀
  let c₁ : ℝ := 1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2
  let c₂ : ℝ := 2 * ((n k : ℝ) - 2) / (n k : ℝ)
  let A : Ω k → ℝ := fun ω ↦ (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 2
  let B : Ω k → ℝ := fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ
  have hS_symm : (S k).IsSymm := (h.sigma_posSemidef k).isHermitian.isSymm
  have hA_mem : MemLp A 2 (P k) := by
    have hmeas : AEStronglyMeasurable A (P k) :=
      ((((continuous_norm.pow 2).sub continuous_const).pow 2).measurable.comp_aemeasurable
        (h.aemeasurable_obsVec k i₀)).aestronglyMeasurable
    have h8 := integrable_norm_pow_obsVec h k i₀ (r := 8) (by decide)
    have hint : Integrable (fun ω ↦ |A ω| ^ 2) (P k) := by
      refine ((h8.add (integrable_const (|nu (S k) 1| ^ 4))).const_mul 8).mono'
        ((continuous_abs.pow 2).comp_aestronglyMeasurable hmeas) (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [A, Pi.add_apply]
      rw [Real.norm_eq_abs, abs_pow, abs_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul]
      have hle : |‖X₀ ω‖ ^ 2 - nu (S k) 1| ≤ ‖X₀ ω‖ ^ 2 + |nu (S k) 1| :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)])
      have h4_eq : (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 4 = |‖X₀ ω‖ ^ 2 - nu (S k) 1| ^ 4 := by
        calc (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 4
            = ((‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 2) ^ 2 := by ring
          _ = (|‖X₀ ω‖ ^ 2 - nu (S k) 1| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |‖X₀ ω‖ ^ 2 - nu (S k) 1| ^ 4 := by ring
      rw [h4_eq]
      have hp : (‖X₀ ω‖ ^ 2 + |nu (S k) 1|) ^ 4 ≤ 8 * (‖X₀ ω‖ ^ 8 + |nu (S k) 1| ^ 4) := by
        have h1 : (‖X₀ ω‖ ^ 2 + |nu (S k) 1|) ^ 2 ≤ 2 * (‖X₀ ω‖ ^ 4 + |nu (S k) 1| ^ 2) := by
          nlinarith [sq_nonneg (‖X₀ ω‖ ^ 2 - |nu (S k) 1|)]
        calc (‖X₀ ω‖ ^ 2 + |nu (S k) 1|) ^ 4
            = ((‖X₀ ω‖ ^ 2 + |nu (S k) 1|) ^ 2) ^ 2 := by ring
          _ ≤ (2 * (‖X₀ ω‖ ^ 4 + |nu (S k) 1| ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
          _ ≤ 8 * (‖X₀ ω‖ ^ 8 + |nu (S k) 1| ^ 4) := by
              nlinarith [sq_nonneg (‖X₀ ω‖ ^ 4 - |nu (S k) 1| ^ 2)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hle 4).trans hp
    exact memLp_of_integrable_abs_pow_t2 (by decide : 0 < 2) hmeas hint
  have hB_mem : MemLp B 2 (P k) := by
    have hmeas : AEStronglyMeasurable B (P k) :=
      ((continuous_id.inner (S k).toEuclideanLin.continuous_of_finiteDimensional).measurable
        |>.comp_aemeasurable (h.aemeasurable_obsVec k i₀)).aestronglyMeasurable
    have h4 := integrable_norm_pow_obsVec h k i₀ (r := 4) (by decide)
    let opS : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S k)‖
    have hint : Integrable (fun ω ↦ |B ω| ^ 2) (P k) :=
      (h4.const_mul (opS ^ 2)).mono' ((continuous_abs.pow 2).comp_aestronglyMeasurable hmeas)
        (Eventually.of_forall fun ω ↦ by
          dsimp only [B]; rw [Real.norm_eq_abs, abs_pow, abs_abs]
          have hq : |⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ| ≤ opS * ‖X₀ ω‖ ^ 2 := by
            calc |⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ|
                ≤ ‖X₀ ω‖ * ‖(S k).toEuclideanLin (X₀ ω)‖ := by
                    simpa using abs_real_inner_le_norm _ _
              _ ≤ ‖X₀ ω‖ * (opS * ‖X₀ ω‖) :=
                    mul_le_mul_of_nonneg_left
                      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S k)).le_opNorm _) (norm_nonneg _)
              _ = opS * ‖X₀ ω‖ ^ 2 := by ring
          exact (pow_le_pow_left₀ (abs_nonneg _) hq 2).trans_eq (by rw [mul_pow, ← pow_mul]))
    exact memLp_of_integrable_abs_pow_t2 (by decide : 0 < 2) hmeas hint
  have h1proj_eq : (fun ω ↦ h1Proj (n k) (p k) (P k) X₀ (X₀ ω)) = fun ω ↦
      (c₁ • A - c₂ • B) ω +
        (c₁ * ((1 - ellipticalRatio (P k) (p k) (ξ k i₀) 2) * nu (S k) 1 ^ 2 -
          2 * ellipticalRatio (P k) (p k) (ξ k i₀) 2 * nu (S k) 2) + c₂ * nu (S k) 2) :=
    funext fun ω ↦ by
      dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, A, B, c₁, c₂]
      rw [h1Proj_eq h k]
      ring
  have hpsi1_eq : psi1Param (n k) (p k) (P k) X₀ =
      c₁ ^ 2 * Var[A; P k] + c₂ ^ 2 * Var[B; P k] - 2 * c₁ * c₂ * cov[A, B; P k] := by
    rw [← psi1Param_eq_variance_obsVec h k i₀, h1proj_eq,
      variance_add_const ((hA_mem.const_smul c₁).sub (hB_mem.const_smul c₂)).aestronglyMeasurable]
    change Var[fun ω ↦ (c₁ • A) ω - (c₂ • B) ω; P k] = _
    rw [variance_fun_sub (hA_mem.const_smul c₁) (hB_mem.const_smul c₂),
      variance_smul, variance_smul, covariance_smul_left, covariance_smul_right]
    ring
  have hvarA : Var[A; P k] =
      (∫ ω, (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 4 ∂P k) - varsigmaSq (P k) X₀ ^ 2 := by
    rw [variance_eq_sub hA_mem]
    dsimp only [A, Pi.pow_apply]
    rw [show (fun ω ↦ ((‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 2) ^ 2) =
        fun ω ↦ (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 4 from funext fun _ ↦ by ring,
      integral_norm_sq_sub_trace_sq_obsVec h k i₀]
  have hvarB : Var[B; P k] =
      (ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1) * nu (S k) 2 ^ 2 +
        2 * ellipticalRatio (P k) (p k) (ξ k i₀) 2 * nu (S k) 4 := by
    rw [variance_eq_sub hB_mem]
    dsimp only [B, Pi.pow_apply]
    have hξ4 : Integrable (fun ω ↦ ξ k i₀ ω ^ 4) (P k) :=
      integrable_xi_zero_pow_even h k (m := 2) (by decide)
    have he2 : ∫ ω, ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ ∂P k = nu (S k) 2 := by
      rw [(integral_quadForm_obsVec h k i₀ (S k)).2, nu_def, pow_two]
    have he4 : ∫ ω, ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ ^ 2 ∂P k =
        ellipticalRatio (P k) (p k) (ξ k i₀) 2 * (nu (S k) 2 ^ 2 + 2 * nu (S k) 4) := by
      have hsq : (fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ ^ 2) = fun ω ↦
          ⟪ellipticalObs (S k) (ξ k i₀ ω) (u k i₀ ω),
            (S k).toEuclideanLin (ellipticalObs (S k) (ξ k i₀ ω) (u k i₀ ω))⟫_ℝ *
          ⟪ellipticalObs (S k) (ξ k i₀ ω) (u k i₀ ω),
            (S k).toEuclideanLin (ellipticalObs (S k) (ξ k i₀ ω) (u k i₀ ω))⟫_ℝ :=
        funext fun ω ↦ by dsimp only [X₀]; rw [obsVec_apply, sq]
      rw [hsq, (integral_inner_mul_inner_ellipticalObs (h.p_pos k) (h.sigma_posSemidef k)
        (h.u_hasLaw k) (h.xi_memLp k).aestronglyMeasurable.aemeasurable (h.xi_nonneg k i₀)
        (h.u_indep_xi k) hξ4 (S k) (S k)).2, hS_symm.eq,
        show (S k * S k).trace = nu (S k) 2 by rw [nu_def, pow_two],
        show (S k * S k * S k * S k).trace = nu (S k) 4 by
          rw [nu_def, show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, pow_add, pow_add, pow_add, pow_one]]
      ring
    rw [he4, he2]; ring
  have hcovAB : cov[A, B; P k] =
      8 * ellipticalRatio (P k) (p k) (ξ k i₀) 3 * nu (S k) 4 +
        4 * (ellipticalRatio (P k) (p k) (ξ k i₀) 3 -
          ellipticalRatio (P k) (p k) (ξ k i₀) 2) * nu (S k) 1 * nu (S k) 3 +
        2 * (ellipticalRatio (P k) (p k) (ξ k i₀) 3 -
          ellipticalRatio (P k) (p k) (ξ k i₀) 2) * nu (S k) 2 ^ 2 +
        (ellipticalRatio (P k) (p k) (ξ k i₀) 3 - 3 * ellipticalRatio (P k) (p k) (ξ k i₀) 2 + 2) *
          nu (S k) 1 ^ 2 * nu (S k) 2 := by
    let N4 : Ω k → ℝ := fun ω ↦ (‖X₀ ω‖ ^ 2) ^ 2
    let N2 : Ω k → ℝ := fun ω ↦ ‖X₀ ω‖ ^ 2
    have hN4_mem : MemLp N4 2 (P k) := by
      have hmeas : AEStronglyMeasurable N4 (P k) :=
        ((continuous_norm.pow 2 |>.pow 2).measurable.comp_aemeasurable
          (h.aemeasurable_obsVec k i₀)).aestronglyMeasurable
      have h8 := integrable_norm_pow_obsVec h k i₀ (r := 8) (by decide)
      have hint : Integrable (fun ω ↦ |N4 ω| ^ 2) (P k) :=
        h8.congr (Eventually.of_forall fun ω ↦ by
          dsimp only [N4]; rw [abs_of_nonneg (sq_nonneg _), ← pow_mul, ← pow_mul])
      exact memLp_of_integrable_abs_pow_t2 (by decide : 0 < 2) hmeas hint
    have hN2_mem : MemLp N2 2 (P k) := by
      have hmeas : AEStronglyMeasurable N2 (P k) :=
        ((continuous_norm.pow 2).measurable.comp_aemeasurable
          (h.aemeasurable_obsVec k i₀)).aestronglyMeasurable
      have h4 := integrable_norm_pow_obsVec h k i₀ (r := 4) (by decide)
      have hint : Integrable (fun ω ↦ |N2 ω| ^ 2) (P k) :=
        h4.congr (Eventually.of_forall fun ω ↦ by
          dsimp only [N2]; rw [abs_of_nonneg (sq_nonneg _), ← pow_mul])
      exact memLp_of_integrable_abs_pow_t2 (by decide : 0 < 2) hmeas hint
    have hA_decomp : A = fun ω ↦ (N4 - (2 * nu (S k) 1) • N2) ω + nu (S k) 1 ^ 2 :=
      funext fun ω ↦ by
        dsimp only [A, N4, N2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hcov_N2B : cov[N2, B; P k] =
        2 * ellipticalRatio (P k) (p k) (ξ k i₀) 2 * nu (S k) 3 +
          (ellipticalRatio (P k) (p k) (ξ k i₀) 2 - 1) * nu (S k) 1 * nu (S k) 2 := by
      rw [covariance_eq_sub hN2_mem hB_mem]
      dsimp only [N2, B, Pi.mul_apply]
      have hξ4 : Integrable (fun ω ↦ ξ k i₀ ω ^ 4) (P k) :=
        integrable_xi_zero_pow_even h k (m := 2) (by decide)
      have hmul_eq : (fun ω ↦ ‖X₀ ω‖ ^ 2 * ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ) = fun ω ↦
          ⟪ellipticalObs (S k) (ξ k i₀ ω) (u k i₀ ω),
            (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ).toEuclideanLin
              (ellipticalObs (S k) (ξ k i₀ ω) (u k i₀ ω))⟫_ℝ *
          ⟪ellipticalObs (S k) (ξ k i₀ ω) (u k i₀ ω),
            (S k).toEuclideanLin (ellipticalObs (S k) (ξ k i₀ ω) (u k i₀ ω))⟫_ℝ :=
        funext fun ω ↦ by
          dsimp only [X₀]; rw [obsVec_apply, one_toEuclideanLin_apply_t2]
      have hcross2 := (integral_inner_mul_inner_ellipticalObs (h.p_pos k) (h.sigma_posSemidef k)
        (h.u_hasLaw k) (h.xi_memLp k).aestronglyMeasurable.aemeasurable (h.xi_nonneg k i₀)
        (h.u_indep_xi k) hξ4 1 (S k)).2
      rw [← hmul_eq] at hcross2
      simp only [Matrix.one_mul] at hcross2
      rw [hcross2, hS_symm.eq, ← nu_one,
        show (S k * S k * S k).trace = nu (S k) 3 by
          rw [nu_def, show (3 : ℕ) = 1 + 1 + 1 by rfl, pow_add, pow_add, pow_one],
        integral_norm_sq_obsVec h k i₀, (integral_quadForm_obsVec h k i₀ (S k)).2,
        show (S k * S k).trace = nu (S k) 2 by rw [nu_def, pow_two]]
      ring
    rw [hA_decomp,
      covariance_add_const_left ((hN4_mem.sub (hN2_mem.const_smul _)).integrable one_le_two)]
    change cov[fun ω ↦ N4 ω - ((2 * nu (S k) 1) • N2) ω, B; P k] = _
    rw [covariance_fun_sub_left hN4_mem (hN2_mem.const_smul _) hB_mem,
      covariance_smul_left, cov_norm_sq_sq_quadForm_obsVec h k, hcov_N2B]
    ring
  exact ⟨hpsi1_eq, hvarA, hvarB, hcovAB⟩
where
  one_toEuclideanLin_apply_t2 {q : ℕ} (v : EuclideanSpace ℝ (Fin q)) :
      ⟪v, (1 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin v⟫_ℝ = ‖v‖ ^ 2 := by
    simp

end T2VarianceAsymptotics

end Papers.arxiv_2408_05514

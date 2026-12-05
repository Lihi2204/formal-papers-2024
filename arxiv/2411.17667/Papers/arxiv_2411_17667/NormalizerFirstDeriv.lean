module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.CouplingNormalizer

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Directional Variance and First Derivative of `Z(w)`

Formalizes the directional Gaussian variance `\tilde{\sigma}^2`, positivity of `P(ξ ∈ B | w)`,
and the first Fréchet derivative of `couplingNormConst` and `logCouplingNormConst` in Section 4.2
and Appendix Section 7.1 of `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, eqs. 455, 867).

## Main declarations

- `Papers.«arxiv-2411.17667».dirNoiseVar`.
- `Papers.«arxiv-2411.17667».couplingNormConst_pos`.
- `Papers.«arxiv-2411.17667».hasFDerivAt_couplingNormConst`.
- `Papers.«arxiv-2411.17667».fderiv_logCouplingNormConst_apply`.

## Source correspondence

- Equations (455) and (867): directional variance and first derivative of `Z(w)`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

/-! ### 1. Directional Variance and Parametric Derivatives of `Z(w)` -/

/-- Directional variance `\tilde{\sigma}^2 = ∑_{i,k} ⟪u_k, x_i⟫^2 / ρ` (`eq. 455`). -/
def dirNoiseVar {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
  (∑ i : Fin N, ∑ k : Fin K, ⟪neuronBlock k u, x i⟫ ^ 2) / ρ

theorem dirNoiseVar_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin K × Fin d)) :
    dirNoiseVar x ρ u = (∑ i : Fin N, ∑ k : Fin K, ⟪neuronBlock k u, x i⟫ ^ 2) / ρ := rfl

theorem dirNoiseVar_eq_norm_sq_div {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin K × Fin d)) :
    dirNoiseVar x ρ u = ‖dataLinearMap x u‖ ^ 2 / ρ := by
  rw [dirNoiseVar_def, norm_sq_dataLinearMap]

theorem dirNoiseVar_nonneg {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (u : EuclideanSpace ℝ (Fin K × Fin d)) :
    0 ≤ dirNoiseVar x ρ u := by
  rw [dirNoiseVar_eq_norm_sq_div]; positivity

theorem dirNoiseVar_sub_le_of_mem_productL1Ball {N K d : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) {w w₀ : EuclideanSpace ℝ (Fin K × Fin d)}
    (hw : w ∈ productL1Ball K d) (hw₀ : w₀ ∈ productL1Ball K d) :
    dirNoiseVar x ρ (w - w₀) ≤ 4 * (N : ℝ) * (K : ℝ) / ρ := by
  rw [dirNoiseVar_def]
  gcongr
  calc ∑ i : Fin N, ∑ k : Fin K, ⟪neuronBlock k (w - w₀), x i⟫ ^ 2
      ≤ ∑ _ : Fin N, ∑ _ : Fin K, (4 : ℝ) := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun k _ ↦ by
          have h1 := abs_inner_le_one_of_mem_productL1Ball hw k (hx i)
          have h2 := abs_inner_le_one_of_mem_productL1Ball hw₀ k (hx i)
          have hsub : |⟪neuronBlock k (w - w₀), x i⟫| ≤ 2 := by
            rw [map_sub, inner_sub_left]
            exact (abs_sub _ _).trans (by linarith)
          rw [abs_le] at hsub
          nlinarith
    _ = 4 * (N : ℝ) * (K : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem integrable_norm_rpow_mul_exp_neg_sq {N K : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦
      ‖ξ‖ ^ m * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)) volume := by
  have hmp := PiLp.volume_preserving_toLp (Fin N × Fin K)
  rw [← hmp.integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin N × Fin K → ℝ)).measurableEmbedding]
  change Integrable (fun f : Fin N × Fin K → ℝ ↦
    ‖WithLp.toLp 2 f‖ ^ m * Real.exp (-(ρ / 4) * ‖WithLp.toLp 2 f‖ ^ 2)) volume
  rcases m with _ | m
  · have heq0 : (fun f : Fin N × Fin K → ℝ ↦
        ‖WithLp.toLp 2 f‖ ^ 0 * Real.exp (-(ρ / 4) * ‖WithLp.toLp 2 f‖ ^ 2)) =
        fun f ↦ ∏ p : Fin N × Fin K, Real.exp (-(ρ / 4) * f p ^ 2) := by
      ext f; simp only [pow_zero, one_mul, ← Real.exp_sum, ← Finset.mul_sum]
      congr 1; rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq0, MeasureTheory.volume_pi]
    exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by positivity)
  · have hbound : ∀ f : Fin N × Fin K → ℝ,
        ‖‖WithLp.toLp 2 f‖ ^ (m + 1) * Real.exp (-(ρ / 4) * ‖WithLp.toLp 2 f‖ ^ 2)‖ ≤
          (∑ p : Fin N × Fin K, |f p|) ^ (m + 1) *
            ∏ p : Fin N × Fin K, Real.exp (-(ρ / 4) * f p ^ 2) := by
      intro f
      rw [Real.norm_of_nonneg (by positivity)]
      have hnorm_le : ‖WithLp.toLp 2 f‖ ≤ ∑ p : Fin N × Fin K, |f p| := by
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
        calc ∑ p : Fin N × Fin K, ‖f p‖ ^ 2
            = ∑ p : Fin N × Fin K, |f p| ^ 2 := by simp [Real.norm_eq_abs]
          _ ≤ (∑ p : Fin N × Fin K, |f p|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      have hexp_eq : Real.exp (-(ρ / 4) * ‖WithLp.toLp 2 f‖ ^ 2) =
          ∏ p : Fin N × Fin K, Real.exp (-(ρ / 4) * f p ^ 2) := by
        rw [← Real.exp_sum, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
      rw [hexp_eq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm_le (m + 1))
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    have hprod_int : Integrable (fun f : Fin N × Fin K → ℝ ↦
        (∑ p : Fin N × Fin K, |f p|) ^ (m + 1) *
          ∏ p : Fin N × Fin K, Real.exp (-(ρ / 4) * f p ^ 2))
        (Measure.pi fun _ : Fin N × Fin K ↦ (volume : Measure ℝ)) := by
      let C : ℝ := (Fintype.card (Fin N × Fin K) : ℝ) ^ (m + 1)
      have hsum_pow (f : Fin N × Fin K → ℝ) :
          (∑ p : Fin N × Fin K, |f p|) ^ (m + 1) ≤ C * ∑ p : Fin N × Fin K, |f p| ^ (m + 1) := by
        rcases isEmpty_or_nonempty (Fin N × Fin K) with hEmp | hNon
        · simp [C]
        · obtain ⟨p₀, _, hp₀⟩ :=
            Finset.exists_max_image Finset.univ (fun p : Fin N × Fin K ↦ |f p|) Finset.univ_nonempty
          have hle1 : ∑ p : Fin N × Fin K, |f p| ≤ (Fintype.card (Fin N × Fin K) : ℝ) * |f p₀| := by
            simpa [nsmul_eq_mul] using
              Finset.sum_le_card_nsmul Finset.univ (fun p ↦ |f p|) |f p₀| fun p _ ↦ hp₀ p
                (Finset.mem_univ p)
          calc (∑ p : Fin N × Fin K, |f p|) ^ (m + 1)
              ≤ ((Fintype.card (Fin N × Fin K) : ℝ) * |f p₀|) ^ (m + 1) :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hle1 _
            _ = C * |f p₀| ^ (m + 1) := by dsimp only [C]; ring
            _ ≤ C * ∑ p : Fin N × Fin K, |f p| ^ (m + 1) :=
                mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun p ↦ |f p| ^ (m + 1))
                    (fun _ _ ↦ by positivity) (Finset.mem_univ p₀))
                  (by positivity)
      have hterm_int (q : Fin N × Fin K) : Integrable (fun f : Fin N × Fin K → ℝ ↦
          ∏ p : Fin N × Fin K, (if p = q then |f p| ^ (m + 1) * Real.exp (-(ρ / 4) * f p ^ 2)
            else Real.exp (-(ρ / 4) * f p ^ 2)))
          (Measure.pi fun _ : Fin N × Fin K ↦ (volume : Measure ℝ)) := by
        refine Integrable.fintype_prod
          (f := fun p (t : ℝ) ↦ if p = q then |t| ^ (m + 1) * Real.exp (-(ρ / 4) * t ^ 2)
            else Real.exp (-(ρ / 4) * t ^ 2)) fun p ↦ ?_
        by_cases hp : p = q
        · subst hp
          have hm1 : (-1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
          have h_eq : (fun t : ℝ ↦ |t| ^ (m + 1) * Real.exp (-(ρ / 4) * t ^ 2)) =
              fun t : ℝ ↦ ‖t ^ (((m + 1 : ℕ) : ℝ)) * Real.exp (-(ρ / 4) * t ^ 2)‖ := by
            ext t
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← abs_pow,
              ← Real.rpow_natCast]
          simp only [↓reduceIte, h_eq]
          exact (integrable_rpow_mul_exp_neg_mul_sq (by positivity : 0 < ρ / 4) hm1).norm
        · simp only [hp, ↓reduceIte]
          exact integrable_exp_neg_mul_sq (by positivity : 0 < ρ / 4)
      have hsum_int : Integrable (fun f : Fin N × Fin K → ℝ ↦
          C * ∑ q : Fin N × Fin K, ∏ p : Fin N × Fin K,
            (if p = q then |f p| ^ (m + 1) * Real.exp (-(ρ / 4) * f p ^ 2)
             else Real.exp (-(ρ / 4) * f p ^ 2)))
          (Measure.pi fun _ : Fin N × Fin K ↦ (volume : Measure ℝ)) :=
        (integrable_finsetSum Finset.univ fun q _ ↦ hterm_int q).const_mul C
      refine hsum_int.mono' (by fun_prop) (ae_of_all _ fun f ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_right (hsum_pow f)
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)).trans_eq ?_
      rw [mul_assoc C, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
      simp only [↓reduceIte, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hp)]
    rw [← MeasureTheory.volume_pi] at hprod_int
    exact hprod_int.mono' (by fun_prop) (ae_of_all _ hbound)

theorem forwardGaussianDensity_le_ball_dom {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (R : ℝ) {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : ‖w‖ ≤ R)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    forwardGaussianDensity x ρ w ξ ≤
      ((ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
        Real.exp ((ρ / 2) * (‖dataLinearMap (K := K) x‖ * R) ^ 2)) *
        Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2) := by
  rw [forwardGaussianDensity_eq_rpow_exp x hρ w ξ, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hAw : ‖dataLinearMap (K := K) x w‖ ≤ ‖dataLinearMap (K := K) x‖ * R :=
    ((dataLinearMap (K := K) x).le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have htri : ‖ξ‖ ≤ ‖ξ - dataLinearMap (K := K) x w‖ + ‖dataLinearMap (K := K) x w‖ := by
    calc ‖ξ‖ = ‖(ξ - dataLinearMap (K := K) x w) + dataLinearMap (K := K) x w‖ := by
          rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hsq : ‖ξ‖ ^ 2 ≤
      2 * ‖ξ - dataLinearMap (K := K) x w‖ ^ 2 + 2 * ‖dataLinearMap (K := K) x w‖ ^ 2 := by
    nlinarith [norm_nonneg ξ, norm_nonneg (ξ - dataLinearMap (K := K) x w),
      norm_nonneg (dataLinearMap (K := K) x w),
      sq_nonneg (‖ξ - dataLinearMap (K := K) x w‖ - ‖dataLinearMap (K := K) x w‖)]
  have hsq3 : ‖dataLinearMap (K := K) x w‖ ^ 2 ≤ (‖dataLinearMap (K := K) x‖ * R) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hAw 2
  nlinarith

theorem hasFDerivAt_forwardGaussianDensity_left {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    HasFDerivAt (fun v ↦ forwardGaussianDensity x ρ v ξ)
      ((ρ * forwardGaussianDensity x ρ w ξ) •
        ((innerSL ℝ (ξ - dataLinearMap x w)).comp (dataLinearMap x))) w := by
  let A := dataLinearMap (K := K) x
  have heq : (fun v ↦ forwardGaussianDensity x ρ v ξ) =
      fun v ↦ (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
        Real.exp (-(ρ / 2) * ‖ξ - A v‖ ^ 2) :=
    funext fun v ↦ forwardGaussianDensity_eq_rpow_exp x hρ v ξ
  rw [heq]
  have hsub : HasFDerivAt (fun v ↦ ξ - A v) (-A) w := A.hasFDerivAt.const_sub ξ
  have hexp : HasFDerivAt (fun v ↦ Real.exp (-(ρ / 2) * ‖ξ - A v‖ ^ 2))
      (Real.exp (-(ρ / 2) * ‖ξ - A w‖ ^ 2) •
        ((-(ρ / 2)) • (2 • (innerSL ℝ (ξ - A w)).comp (-A)))) w :=
    (hsub.norm_sq.const_mul (-(ρ / 2))).exp
  refine (hexp.const_mul ((ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2))).congr_fderiv ?_
  ext u
  rw [forwardGaussianDensity_eq_rpow_exp x hρ w ξ]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    innerSL_apply_apply, smul_eq_mul, inner_neg_right]
  ring

theorem couplingNormConst_pos {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    0 < couplingNormConst x ρ δ w := by
  rw [couplingNormConst_def]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun ξ ↦ forwardGaussianDensity_nonneg x ρ w ξ) ?_).mpr ?_
  · have huniv := (instIsProbabilityMeasureForwardGaussianMeasure x ρ w).measure_univ
    rw [forwardGaussianMeasure_eq_withDensity x hρ w, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at huniv
    refine ⟨(continuous_forwardGaussianDensity_right x hρ w).aestronglyMeasurable.restrict, ?_⟩
    rw [HasFiniteIntegral]
    calc (∫⁻ ξ in constraintSetB x ρ δ, ‖forwardGaussianDensity x ρ w ξ‖ₑ)
        ≤ ∫⁻ ξ, ‖forwardGaussianDensity x ρ w ξ‖ₑ := setLIntegral_le_lintegral _ _
      _ = 1 := by simpa only [Real.eNorm_eq_ofReal (forwardGaussianDensity_nonneg x ρ w _)]
        using huniv
      _ < ⊤ := ENNReal.one_lt_top
  · refine lt_of_lt_of_le
      (isOpen_interior.measure_pos volume
        ⟨0, zero_mem_interior_constraintSetB hN hK h₁ x hρ hδ0 hδ1⟩)
      (measure_mono fun ξ hξ ↦
        ⟨Function.mem_support.mpr (forwardGaussianDensity_pos x hρ w ξ).ne',
          interior_subset hξ⟩)

/-- Fréchet derivative of `couplingNormConst` (`eq. 867` numerator). -/
theorem hasFDerivAt_couplingNormConst {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) (δ : ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    HasFDerivAt (couplingNormConst x ρ δ)
      (∫ ξ in constraintSetB x ρ δ,
        (ρ * forwardGaussianDensity x ρ w ξ) •
          ((innerSL ℝ (ξ - dataLinearMap x w)).comp (dataLinearMap x))) w := by
  let μB : Measure (EuclideanSpace ℝ (Fin N × Fin K)) := volume.restrict (constraintSetB x ρ δ)
  let F : EuclideanSpace ℝ (Fin K × Fin d) → EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
    fun v ξ ↦ forwardGaussianDensity x ρ v ξ
  let F' : EuclideanSpace ℝ (Fin K × Fin d) → EuclideanSpace ℝ (Fin N × Fin K) →
      EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ :=
    fun v ξ ↦ (ρ * forwardGaussianDensity x ρ v ξ) •
      ((innerSL ℝ (ξ - dataLinearMap x v)).comp (dataLinearMap x))
  let R : ℝ := ‖w‖ + 1
  have hR : 0 ≤ R := by positivity
  let C₀ : ℝ := (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
    Real.exp ((ρ / 2) * (‖dataLinearMap (K := K) x‖ * R) ^ 2)
  let bound : EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
    fun ξ ↦ (ρ * C₀ * ‖dataLinearMap (K := K) x‖ * (‖ξ‖ + ‖dataLinearMap (K := K) x‖ * R)) *
      Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)
  have hbound_int : Integrable bound μB := by
    refine Integrable.restrict ?_
    have h1 := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 1).const_mul
      (ρ * C₀ * ‖dataLinearMap (K := K) x‖)
    have h0 := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 0).const_mul
      (ρ * C₀ * ‖dataLinearMap (K := K) x‖ * (‖dataLinearMap (K := K) x‖ * R))
    convert h1.add h0 using 1
    ext ξ; simp [bound]; ring
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F') (μ := μB)
    (bound := bound) (Metric.ball_mem_nhds w zero_lt_one)
    (Filter.Eventually.of_forall fun v ↦ (continuous_forwardGaussianDensity_right x hρ
      v).aestronglyMeasurable.restrict)
    (?_) (by
      dsimp only [F']
      have hcont : Continuous fun ξ' : EuclideanSpace ℝ (Fin N × Fin K) ↦
          (ρ * forwardGaussianDensity x ρ w ξ') •
            ((innerSL ℝ (ξ' - dataLinearMap (K := K) x w)).comp (dataLinearMap (K := K) x)) :=
        (continuous_const.mul (continuous_forwardGaussianDensity_right x hρ w)).smul
          (((InnerProductSpace.toDual ℝ _).continuous.comp
            (continuous_id.sub continuous_const)).clm_comp
              (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin N × Fin K) ↦
                dataLinearMap (K := K) x))
      exact hcont.aestronglyMeasurable.restrict)
    (ae_of_all _ fun ξ v hv ↦ ?_)
    hbound_int
    (ae_of_all _ fun ξ v _ ↦ hasFDerivAt_forwardGaussianDensity_left x hρ v ξ)
  · refine Integrable.restrict ?_
    have hdom := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 0).const_mul C₀
    exact hdom.mono' (continuous_forwardGaussianDensity_right x hρ w).aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_of_nonneg (forwardGaussianDensity_nonneg x ρ w ξ)]
        simpa [C₀] using forwardGaussianDensity_le_ball_dom x hρ R (by linarith [norm_nonneg w]) ξ)
  · have hv_le : ‖v‖ ≤ R := by
      have hv_dist : dist v w < 1 := Metric.mem_ball.mp hv
      rw [dist_eq_norm] at hv_dist
      linarith [norm_sub_norm_le v w]
    have hnorm_F' : ‖F' v ξ‖ ≤
        (ρ * forwardGaussianDensity x ρ v ξ) *
          (‖ξ - dataLinearMap (K := K) x v‖ * ‖dataLinearMap (K := K) x‖) := by
      dsimp only [F']
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hρ.le (forwardGaussianDensity_nonneg x ρ v ξ))]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg hρ.le (forwardGaussianDensity_nonneg x ρ v ξ))
      exact (ContinuousLinearMap.opNorm_comp_le
        (innerSL ℝ (ξ - dataLinearMap (K := K) x v)) (dataLinearMap (K := K) x)).trans
        (mul_le_mul_of_nonneg_right (innerSL_apply_norm _ _).le (norm_nonneg _))
    have hAv : ‖ξ - dataLinearMap (K := K) x v‖ ≤ ‖ξ‖ + ‖dataLinearMap (K := K) x‖ * R :=
      (norm_sub_le _ _).trans (add_le_add_right
        (((dataLinearMap (K := K) x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))) _)
    have hdens := forwardGaussianDensity_le_ball_dom x hρ R hv_le ξ
    dsimp only [bound]
    calc ‖F' v ξ‖
        ≤ (ρ * forwardGaussianDensity x ρ v ξ) *
            (‖ξ - dataLinearMap (K := K) x v‖ * ‖dataLinearMap (K := K) x‖) :=
          hnorm_F'
      _ ≤ (ρ * (C₀ * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2))) *
            ((‖ξ‖ + ‖dataLinearMap (K := K) x‖ * R) * ‖dataLinearMap (K := K) x‖) := by gcongr
      _ = (ρ * C₀ * ‖dataLinearMap (K := K) x‖ * (‖ξ‖ + ‖dataLinearMap (K := K) x‖ * R)) *
            Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2) := by ring

/-- Exact first directional derivative of `Z(w) = log P(ξ ∈ B | w)` (`eq. 867`). -/
theorem fderiv_logCouplingNormConst_apply {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (w u : EuclideanSpace ℝ (Fin K × Fin d)) :
    fderiv ℝ (logCouplingNormConst x ρ δ) w u =
      (∫ ξ in constraintSetB x ρ δ,
        ρ * ⟪dataLinearMap x u, ξ - dataLinearMap x w⟫ * forwardGaussianDensity x ρ w ξ) /
        couplingNormConst x ρ δ w := by
  have hZ_pos := couplingNormConst_pos hN hK h₁ x hρ hδ0 hδ1 w
  have hd_log : HasFDerivAt (logCouplingNormConst (K := K) x ρ δ)
      ((couplingNormConst (K := K) x ρ δ w)⁻¹ • fderiv ℝ (couplingNormConst (K :=
        K) x ρ δ) w) w := by
    rw [(hasFDerivAt_couplingNormConst (K := K) x hρ δ w).fderiv]
    exact (hasFDerivAt_couplingNormConst (K := K) x hρ δ w).log hZ_pos.ne'
  rw [hd_log.fderiv, (hasFDerivAt_couplingNormConst (K := K) x hρ δ w).fderiv, smul_apply,
    smul_eq_mul, inv_mul_eq_div]
  congr 1
  let μB : Measure (EuclideanSpace ℝ (Fin N × Fin K)) := volume.restrict (constraintSetB (K :=
    K) x ρ δ)
  have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin N × Fin K) ↦
      (ρ * forwardGaussianDensity x ρ w ξ) •
        ((innerSL ℝ (ξ - dataLinearMap (K := K) x w)).comp (dataLinearMap (K := K) x))) μB := by
    let C₀ : ℝ := (ρ / (2 * π)) ^ (((N * K : ℕ) : ℝ) / 2) *
      Real.exp ((ρ / 2) * (‖dataLinearMap (K := K) x‖ * ‖w‖) ^ 2)
    let bound : EuclideanSpace ℝ (Fin N × Fin K) → ℝ :=
      fun ξ ↦ (ρ * C₀ * ‖dataLinearMap (K := K) x‖ *
        (‖ξ‖ + ‖dataLinearMap (K := K) x‖ * ‖w‖)) *
        Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)
    have hbound_int : Integrable bound μB := by
      refine Integrable.restrict ?_
      have h1 := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 1).const_mul
        (ρ * C₀ * ‖dataLinearMap (K := K) x‖)
      have h0 := (integrable_norm_rpow_mul_exp_neg_sq (N := N) (K := K) hρ 0).const_mul
        (ρ * C₀ * ‖dataLinearMap (K := K) x‖ * (‖dataLinearMap (K := K) x‖ * ‖w‖))
      convert h1.add h0 using 1
      ext ξ; simp [bound]; ring
    refine hbound_int.mono' ?_ (ae_of_all _ fun ξ ↦ ?_)
    · have hcont : Continuous fun ξ' : EuclideanSpace ℝ (Fin N × Fin K) ↦
          (ρ * forwardGaussianDensity x ρ w ξ') •
            ((innerSL ℝ (ξ' - dataLinearMap (K := K) x w)).comp (dataLinearMap (K := K) x)) :=
        (continuous_const.mul (continuous_forwardGaussianDensity_right x hρ w)).smul
          (((InnerProductSpace.toDual ℝ _).continuous.comp
            (continuous_id.sub continuous_const)).clm_comp
              (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin N × Fin K) ↦
                dataLinearMap (K := K) x))
      exact hcont.aestronglyMeasurable.restrict
    · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hρ.le (forwardGaussianDensity_nonneg x ρ w ξ))]
      have hop : ‖(innerSL ℝ (ξ - dataLinearMap (K := K) x w)).comp
            (dataLinearMap (K := K) x)‖ ≤
          (‖ξ‖ + ‖dataLinearMap (K := K) x‖ * ‖w‖) * ‖dataLinearMap (K := K) x‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le
          (innerSL ℝ (ξ - dataLinearMap (K := K) x w)) (dataLinearMap (K := K) x)).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [innerSL_apply_norm]
        exact (norm_sub_le _ _).trans (add_le_add_right ((dataLinearMap (K := K) x).le_opNorm w) _)
      have hdens := forwardGaussianDensity_le_ball_dom x hρ ‖w‖ le_rfl ξ
      dsimp only [bound]
      calc ρ * forwardGaussianDensity x ρ w ξ *
            ‖(innerSL ℝ (ξ - dataLinearMap (K := K) x w)).comp (dataLinearMap (K := K) x)‖
          ≤ ρ * (C₀ * Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2)) *
              ((‖ξ‖ + ‖dataLinearMap (K := K) x‖ * ‖w‖) * ‖dataLinearMap (K := K) x‖) := by gcongr
        _ = (ρ * C₀ * ‖dataLinearMap (K := K) x‖ * (‖ξ‖ + ‖dataLinearMap (K := K) x‖ * ‖w‖)) *
              Real.exp (-(ρ / 4) * ‖ξ‖ ^ 2) := by ring
  let G_int : EuclideanSpace ℝ (Fin N × Fin K) → EuclideanSpace ℝ (Fin K × Fin d) →L[ℝ] ℝ :=
    fun ξ ↦ (ρ * forwardGaussianDensity x ρ w ξ) •
      ((innerSL ℝ (ξ - dataLinearMap (K := K) x w)).comp (dataLinearMap (K := K) x))
  change (∫ ξ, G_int ξ ∂μB) u = _
  rw [ContinuousLinearMap.integral_apply hint u]
  refine setIntegral_congr_fun (measurableSet_constraintSetB x ρ δ) fun ξ _ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_comm (ξ - dataLinearMap (K := K) x w)]
  ring

end Papers.arxiv_2411_17667

end

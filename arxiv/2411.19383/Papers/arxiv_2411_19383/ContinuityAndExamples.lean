module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Existence of stationary solutions for some integro-differential equations with the double
   scale anomalous diffusion", arXiv:2411.19383, https://arxiv.org/abs/2411.19383. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19383/README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.LaguerreCellCalculus.Basic
public import Papers.arxiv_2411_19383.StationarySolution

/-!
# Continuity with Respect to Nonlinearity (Theorem 1.5), Non-Vacuity, and Sharpness

This module completes the formalization of `arXiv:2411.19383v1` and verifies intended-domain
non-vacuity and threshold sharpness:

1. **Nonlinearity-difference stability of `t_g` (`norm_auxSolutionMap_sub_nonlinearity_le`)**:
   for `v ∈ H²(ℝ³)` with `‖v‖ ≤ 1`, `0 ≤ ε`, and two admissible nonlinearities `g₁, g₂`, the
   difference `γ - u = t_{g₁} v - t_{g₂} v` satisfies the linear problem
   `[(-Δ)^{s₁} + (-Δ)^{s₂}](γ - u) = ε (K ⋆ (g₁ - g₂)(u₀ + v))` and obeys the `H²(ℝ³)` bound
   `(\ref{G1222})`–`(\ref{cont})`.
2. **Theorem 1.5 (`theorem_1_5`, `theorem_1_5_of_solutions`)**:
   for `0 < ρ ≤ 1`, `0 < ε ≤ ρ / H`, and `g₁, g₂` satisfying Assumption 1.2, the resulting
   stationary solutions `u_j = u₀ + u_{p,j}` (`j = 1, 2`) satisfy the `C²(I)` stability estimate
   `(\ref{cont})`.
3. **Intended-domain non-vacuity and `s₁ < 3/4` threshold sharpness**:
   * `gaussian_isAdmissibleDoubleScaleData` and `quadratic_isAdmissibleNonlinearity` prove that
     Assumptions 1.1 and 1.2 are jointly inhabited on `ℝ³` by the radial Gaussian
     `f(x) = K(x) = exp(-‖x‖²)` at `(s₁, s₂) = (1/2, 3/4)` and the quadratic cell-cell
     interaction `g(z) = z²` (`main.tex:461–462`), yielding concrete nontrivial stationary solutions
     (`exists_gaussian_quadratic_stationaryDoubleScaleSolution`).
   * `not_exists_linearDoubleScaleSolution_gaussian_of_three_quarters_le` establishes sharpness of
     the `s₁ < 3/4` threshold in Lemma 4.1: for `3/4 ≤ s₁ < s₂ < 1` and the positive Gaussian
     source `f(x) = exp(-‖x‖²)`, `(f, 1)_{L²(ℝ³)} > 0` obstructs solvability in `H^{2 s₂}(ℝ³)`.

## Main declarations

* `Papers.arxiv_2411_19383.norm_auxSolutionMap_sub_nonlinearity_le`.
* `Papers.arxiv_2411_19383.theorem_1_5`,
  `Papers.arxiv_2411_19383.theorem_1_5_of_solutions`.
* `Papers.arxiv_2411_19383.gaussian_isAdmissibleDoubleScaleData`,
  `Papers.arxiv_2411_19383.quadratic_isAdmissibleNonlinearity`,
  `Papers.arxiv_2411_19383.exists_gaussian_quadratic_stationaryDoubleScaleSolution`.
* `Papers.arxiv_2411_19383.not_exists_linearDoubleScaleSolution_gaussian_of_three_quarters_le`.

## Source correspondence

* `main.tex` (`arXiv:2411.19383v1`):
  * Quadratic biological nonlinearity example (`lines 461–462`):
    `quadratic_isAdmissibleNonlinearity`, `gaussian_isAdmissibleDoubleScaleData`,
    `exists_gaussian_quadratic_stationaryDoubleScaleSolution`.
  * Theorem 1.5 (`lines 537–562`) and Section 3 proof
    (`lines 909–1127`, eqs. `(\ref{sig})`, `(\ref{sigma})`, `(\ref{12})`, `(\ref{22})`,
    `(\ref{xiup2n})`, `(\ref{G1222})`, `(\ref{xiup2n2})`):
    `norm_auxSolutionMap_sub_nonlinearity_le`, `theorem_1_5`, `theorem_1_5_of_solutions`.
  * Lemma 4.1(b) threshold sharpness at `s₁ = 3/4` (`lines 1182–1190`):
    `not_exists_linearDoubleScaleSolution_gaussian_of_three_quarters_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19383

open ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev
open PaperLib PaperLib.RealFracSobolev
open scoped ContDiff Convolution ENNReal FourierTransform InnerProductSpace NNReal Real Topology

section Theorem15Continuity

private lemma mul_convolution_r3_cont (ε : ℝ) (K G : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ε * (K ⋆[lsmul ℝ ℝ, volume] G) x = (K ⋆[lsmul ℝ ℝ, volume] fun y ↦ ε * G y) x := by
  rw [convolution_lsmul, convolution_lsmul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul]
  ring

private lemma sub_convolution_r3_ae_cont {K G₁ G₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : Integrable K volume) (hG₁ : Integrable G₁ volume) (hG₂ : Integrable G₂ volume) :
    (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (K ⋆[lsmul ℝ ℝ, volume] G₁) x - (K ⋆[lsmul ℝ ℝ, volume] G₂) x) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        (K ⋆[lsmul ℝ ℝ, volume] fun y ↦ G₁ y - G₂ y) x := by
  filter_upwards [(hK.convolution_integrand (lsmul ℝ ℝ) hG₁).prod_right_ae,
    (hK.convolution_integrand (lsmul ℝ ℝ) hG₂).prod_right_ae] with x hint₁ hint₂
  rw [convolution_lsmul, convolution_lsmul, convolution_lsmul]
  simp only [lsmul_apply, smul_eq_mul] at hint₁ hint₂ ⊢
  rw [← integral_sub hint₁ hint₂]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

/-- Variation of `t_g v` with respect to the nonlinearity `g` (`main.tex:956–1112`,
eqs. `(\ref{12})`–`(\ref{xiup2n2})`): for `‖v‖ ≤ 1` and `0 ≤ ε`,
`‖t_{g₁} v - t_{g₂} v‖_{H²(ℝ³)} ≤ ε (‖u₀‖_{H²} + 1)² [...]^(1/2) ‖g₁ - g₂‖_{C²(I)}`. -/
theorem norm_auxSolutionMap_sub_nonlinearity_le
    {s₁ s₂ M₁ M₂ : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg₁ : IsAdmissibleNonlinearity (unperturbedSolution h) M₁ g₁)
    (hg₂ : IsAdmissibleNonlinearity (unperturbedSolution h) M₂ g₂)
    {ε : ℝ} (hε : 0 ≤ ε)
    {v : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2} (hv : ‖v‖ ≤ 1) :
    ‖auxSolutionMap h hg₁ ε hv - auxSolutionMap h hg₂ ε hv‖ ≤
      ε * (‖unperturbedSolution h‖ + 1) ^ 2 *
        Real.sqrt
          (((∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
              (‖unperturbedSolution h‖ + 1) ^ (8 * s₁ / 3 - 2)) /
            (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
              (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) *
            (3 / (3 - 4 * s₁)) + ‖kernelFracLp h‖ ^ 2 / 4) *
        c2NormOn (sobolevIntervalR3 (unperturbedSolution h)) (g₁ - g₂) := by
  let u₀ := unperturbedSolution h
  let u₁ := auxSolutionMap h hg₁ ε hv
  let u₂ := auxSolutionMap h hg₂ ε hv
  let A : ℝ := ‖u₀‖
  let K₁ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 3), |K x|
  let Q : ℝ := ‖kernelFracLp h‖
  let D : ℝ := c2NormOn (sobolevIntervalR3 u₀) (g₁ - g₂)
  have hA_nn : 0 ≤ A := norm_nonneg u₀
  have hA1_pos : 0 < A + 1 := by linarith
  have hK₁_nn : 0 ≤ K₁ := integral_nonneg fun _ ↦ abs_nonneg _
  have hQ_pos : 0 < Q := kernelFracNorm_pos h
  have hD_nn : 0 ≤ D := c2NormOn_nonneg _ _
  have hdg_cd : ContDiffOn ℝ 2 (g₁ - g₂) (sobolevIntervalR3 u₀) :=
    contDiffOn_sub_sobolevIntervalR3 hg₁.contDiffOn hg₂.contDiffOn
  have hdg_zero : (g₁ - g₂) 0 = 0 := by
    simp [hg₁.hg_zero, hg₂.hg_zero]
  have hdg_deriv : deriv (g₁ - g₂) 0 = 0 := by
    have hd1 := differentiableAt_zero_of_contDiffOn_sobolevIntervalR3 hg₁.contDiffOn
    have hd2 := differentiableAt_zero_of_contDiffOn_sobolevIntervalR3 hg₂.contDiffOn
    rw [deriv_sub hd1 hd2, hg₁.hg_deriv_zero, hg₂.hg_deriv_zero, sub_self]
  let G₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ g₁ (u₀ y + v y)
  let G₂ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ g₂ (u₀ y + v y)
  let dG : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (g₁ - g₂) (u₀ y + v y)
  let dG_ε : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ε * dG y
  have hG₁_int := integrable_comp_add u₀ v hv hg₁.contDiffOn hg₁.hg_zero hg₁.hg_deriv_zero
  have hG₂_int := integrable_comp_add u₀ v hv hg₂.contDiffOn hg₂.hg_zero hg₂.hg_deriv_zero
  have hdG₁ : Integrable dG volume := integrable_comp_add u₀ v hv hdg_cd hdg_zero hdg_deriv
  have hdG₂ : MemLp dG 2 volume := memLp_two_comp_add u₀ v hv hdg_cd hdg_zero
  have hdGε₁ : Integrable dG_ε volume := hdG₁.const_mul ε
  have hdGε₂ : MemLp dG_ε 2 volume := hdG₂.const_mul ε
  have hdiff_sol : IsLinearDoubleScaleSolution s₁ s₂ (K ⋆[lsmul ℝ ℝ, volume] dG_ε)
      (mono h.two_mul_s₂_le_two (u₁ - u₂)) := by
    have hsol₁ := (isAuxiliaryDoubleScaleSolution_iff h.two_mul_s₂_le_two).mp
      (auxSolutionMap_spec h hg₁ ε hv)
    have hsol₂ := (isAuxiliaryDoubleScaleSolution_iff h.two_mul_s₂_le_two).mp
      (auxSolutionMap_spec h hg₂ ε hv)
    have hf₁ : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ε * (K ⋆[lsmul ℝ ℝ, volume] G₁) x) 2 volume :=
      (memLp_two_convolution_r3 h.hK_l1
        (memLp_two_comp_add u₀ v hv hg₁.contDiffOn hg₁.hg_zero)).const_mul ε
    have hf₂ : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ε * (K ⋆[lsmul ℝ ℝ, volume] G₂) x) 2 volume :=
      (memLp_two_convolution_r3 h.hK_l1
        (memLp_two_comp_add u₀ v hv hg₂.contDiffOn hg₂.hg_zero)).const_mul ε
    have eq₁ := (isLinearDoubleScaleSolution_iff h.hs₁_pos.le h.hs₁₂.le hf₁).mp hsol₁
    have eq₂ := (isLinearDoubleScaleSolution_iff h.hs₁_pos.le h.hs₁₂.le hf₂).mp hsol₂
    have hmono_sub : mono h.two_mul_s₂_le_two (u₁ - u₂) =
        mono h.two_mul_s₂_le_two u₁ - mono h.two_mul_s₂_le_two u₂ :=
      toLp_injective (by simp)
    have hsub_raw : IsLinearDoubleScaleSolution s₁ s₂
        ((fun x ↦ ε * (K ⋆[lsmul ℝ ℝ, volume] G₁) x) -
          (fun x ↦ ε * (K ⋆[lsmul ℝ ℝ, volume] G₂) x))
        (mono h.two_mul_s₂_le_two (u₁ - u₂)) := by
      refine (isLinearDoubleScaleSolution_iff h.hs₁_pos.le h.hs₁₂.le (hf₁.sub hf₂)).mpr ?_
      rw [hmono_sub, map_sub, eq₁, eq₂, MemLp.toLp_sub hf₁ hf₂]
    refine hsub_raw.congr_ae ?_
    filter_upwards [sub_convolution_r3_ae_cont h.hK_l1 hG₁_int hG₂_int] with x hx
    simp only [Pi.sub_apply, dG_ε, dG]
    rw [← mul_sub, hx, mul_convolution_r3_cont]
  have hdGε_l1 : ∫ x : EuclideanSpace ℝ (Fin 3), |dG_ε x| ≤
      ε * ((D / 2) * (A + 1) ^ 2) := by
    have habs : (fun x : EuclideanSpace ℝ (Fin 3) ↦ |dG_ε x|) =
        fun x ↦ ε * |dG x| := by
      ext x
      simp only [dG_ε, abs_mul, abs_of_nonneg hε]
    rw [habs, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_abs_comp_add_le u₀ v hv hdg_cd hdg_zero hdg_deriv) hε
  have hdGε_l2 : ‖hdGε₂.toLp dG_ε‖ ≤ ε * (D * (A + 1)) := by
    have htoLp_eq : hdGε₂.toLp dG_ε = ε • hdG₂.toLp dG := by
      refine Lp.ext ?_
      filter_upwards [hdGε₂.coeFn_toLp, Lp.coeFn_smul ε (hdG₂.toLp dG), hdG₂.coeFn_toLp] with
        x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    rw [htoLp_eq, norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (norm_toLp_comp_add_le u₀ v hv hdg_cd hdg_zero) hε
  let α : ℝ := (A + 1) ^ 2 / (8 * Real.pi ^ 2 * (3 - 4 * s₁))
  have hs₁_pos : 0 < s₁ := h.hs₁_pos
  have h3_pos : 0 < 3 - 4 * s₁ := by linarith [h.hs₁_high]
  have hα : 0 < α := by positivity
  let R : ℝ := radialSplitMinimizer s₁ α
  have hR : 0 < R := radialSplitMinimizer_pos h.hs₁_low h.hs₁_high hα
  have hRpow1 : 0 ≤ R ^ (3 - 4 * s₁) / (3 - 4 * s₁) :=
    div_nonneg (Real.rpow_nonneg hR.le _) h3_pos.le
  have hRpow2 : 0 < R ^ (4 * s₁) := Real.rpow_pos_of_pos hR _
  have hdiff_l2_sq : ‖(u₁ - u₂).toLp‖ ^ 2 ≤
      ε ^ 2 * (A + 1) ^ 4 * D ^ 2 *
        ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
          (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) *
          (3 / (3 - 4 * s₁))) := by
    have hsplit := norm_toLp_sq_doubleScale_convolution_le
      h.hs₁_low h.hs₁_high h.hs₁₂ h.hs₂ h.hK_l1 hdGε₁ hdGε₂ hdiff_sol (R := R) hR
    have hterm1 : (1 / (2 * Real.pi ^ 2)) * (∫ x : EuclideanSpace ℝ (Fin 3), |dG_ε x|) ^ 2 *
        (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) ≤
        (1 / (2 * Real.pi ^ 2)) * (ε * ((D / 2) * (A + 1) ^ 2)) ^ 2 *
          (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) := by
      have hsq := pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hdGε_l1 2
      gcongr
    have hterm2 : ‖hdGε₂.toLp dG_ε‖ ^ 2 / R ^ (4 * s₁) ≤
        (ε * (D * (A + 1))) ^ 2 / R ^ (4 * s₁) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hdGε_l2 2
      gcongr
    have halg1 :
        K₁ ^ 2 * ((1 / (2 * Real.pi ^ 2)) * (ε * ((D / 2) * (A + 1) ^ 2)) ^ 2 *
          (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) +
          (ε * (D * (A + 1))) ^ 2 / R ^ (4 * s₁)) =
        ε ^ 2 * K₁ ^ 2 * D ^ 2 * ((A + 1) ^ 2 * radialSplitFun s₁ α R) := by
      rw [radialSplitFun_apply]
      dsimp only [α]
      field_simp [Real.pi_ne_zero, h3_pos.ne', hRpow2.ne']
      ring
    have hmin_eval : (A + 1) ^ 2 * radialSplitFun s₁ α R =
        (A + 1) ^ (2 + 8 * s₁ / 3) *
          (3 / ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
            (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3))) := by
      dsimp only [R, α]
      rw [radialSplitFun_minimizer h.hs₁_low h.hs₁_high hα]
      exact radialSplitMinVal_div_eight_pi_sq h.hs₁_low h.hs₁_high hA1_pos
    have hA_exp : (A + 1) ^ (2 + 8 * s₁ / 3) =
        (A + 1) ^ 4 * (A + 1) ^ (8 * s₁ / 3 - 2) := by
      rw [← Real.rpow_natCast (A + 1) 4, ← Real.rpow_add hA1_pos]
      congr 1; push_cast; ring
    calc ‖(u₁ - u₂).toLp‖ ^ 2
        ≤ K₁ ^ 2 * ((1 / (2 * Real.pi ^ 2)) * (∫ x : EuclideanSpace ℝ (Fin 3), |dG_ε x|) ^ 2 *
            (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) +
            ‖hdGε₂.toLp dG_ε‖ ^ 2 / R ^ (4 * s₁)) := hsplit
      _ ≤ K₁ ^ 2 * ((1 / (2 * Real.pi ^ 2)) * (ε * ((D / 2) * (A + 1) ^ 2)) ^ 2 *
            (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) +
            (ε * (D * (A + 1))) ^ 2 / R ^ (4 * s₁)) := by gcongr
      _ = ε ^ 2 * K₁ ^ 2 * D ^ 2 * ((A + 1) ^ 2 * radialSplitFun s₁ α R) := halg1
      _ = ε ^ 2 * K₁ ^ 2 * D ^ 2 *
            ((A + 1) ^ (2 + 8 * s₁ / 3) *
              (3 / ((3 - 4 * s₁) * s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
                (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)))) := by rw [hmin_eval]
      _ = ε ^ 2 * (A + 1) ^ 4 * D ^ 2 *
            ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
              (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) *
              (3 / (3 - 4 * s₁))) := by
          rw [hA_exp]
          simp only [div_eq_mul_inv, mul_inv]
          ring
  have hdiff_lap_sq : ‖weakLaplacianLp (u₁ - u₂)‖ ^ 2 ≤
      ε ^ 2 * (A + 1) ^ 4 * D ^ 2 * (Q ^ 2 / 4) := by
    have hlap := norm_weakLaplacianLp_doubleScale_convolution_le
      h.hs₁_low h.hs₁_high h.hs₁₂ h.hs₂ h.hK_l1 (kernelFracLp_spec h) hdGε₁ hdGε₂ hdiff_sol
    have hlap_le : ‖weakLaplacianLp (u₁ - u₂)‖ ≤ ε * ((D / 2) * (A + 1) ^ 2) * Q :=
      hlap.trans (mul_le_mul_of_nonneg_right hdGε_l1 hQ_pos.le)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlap_le 2
    refine hsq.trans_eq ?_
    ring
  have hrad_nn : 0 ≤
      (K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
        (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) *
        (3 / (3 - 4 * s₁)) + Q ^ 2 / 4 := by
    positivity
  have hrhs_nn : 0 ≤
      ε * (A + 1) ^ 2 *
        Real.sqrt
          ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
              (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) *
              (3 / (3 - 4 * s₁)) + Q ^ 2 / 4) * D := by
    positivity
  have hsq_total : ‖u₁ - u₂‖ ^ 2 ≤
      (ε * (A + 1) ^ 2 *
        Real.sqrt
          ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
              (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) *
              (3 / (3 - 4 * s₁)) + Q ^ 2 / 4) * D) ^ 2 := by
    rw [norm_sq_eq_add_norm_sq_weakLaplacianLp (u₁ - u₂), mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt hrad_nn]
    calc ‖(u₁ - u₂).toLp‖ ^ 2 + ‖weakLaplacianLp (u₁ - u₂)‖ ^ 2
        ≤ ε ^ 2 * (A + 1) ^ 4 * D ^ 2 *
            ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
              (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) *
              (3 / (3 - 4 * s₁))) +
            ε ^ 2 * (A + 1) ^ 4 * D ^ 2 * (Q ^ 2 / 4) := add_le_add hdiff_l2_sq hdiff_lap_sq
      _ = (ε ^ 2 * ((A + 1) ^ 2) ^ 2 *
            ((K₁ ^ 2 * (A + 1) ^ (8 * s₁ / 3 - 2)) /
              (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) * (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) *
              (3 / (3 - 4 * s₁)) + Q ^ 2 / 4)) * D ^ 2 := by ring
  exact le_of_sq_le_sq hsq_total hrhs_nn

/-- **Theorem 1.5** (solution-pair form): under Assumptions 1.1 and 1.2 for `g₁, g₂` with common
bound `M`, for every `ρ ∈ (0, 1]`, `0 < ε ≤ ρ / H`, and any solutions `u_p₁, u_p₂ ∈ B_ρ` of
`(\ref{pert})` for `g₁, g₂`, the stationary solutions `u_j = u₀ + u_{p,j}` (`(\ref{ressol})`)
satisfy the `C²(I)` stability bound `(\ref{cont})` (`main.tex:537–562`). -/
theorem theorem_1_5_of_solutions
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg₁ : IsAdmissibleNonlinearity (unperturbedSolution h) M g₁)
    (hg₂ : IsAdmissibleNonlinearity (unperturbedSolution h) M g₂)
    {ρ ε : ℝ} (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖)
    {u_p₁ u_p₂ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2}
    (hu₁_mem : u_p₁ ∈ Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ)
    (hu₁_sol : IsPerturbedDoubleScaleSolution s₁ s₂ ε K g₁ (unperturbedSolution h) u_p₁)
    (hu₂_mem : u_p₂ ∈ Metric.closedBall (0 : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) ρ)
    (hu₂_sol : IsPerturbedDoubleScaleSolution s₁ s₂ ε K g₂ (unperturbedSolution h) u_p₂) :
    ‖(unperturbedSolution h + u_p₁) - (unperturbedSolution h + u_p₂)‖ ≤
      (ε / (1 - ε * contractionSigma s₁ M ‖unperturbedSolution h‖
          (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖)) *
        (‖unperturbedSolution h‖ + 1) ^ 2 *
        Real.sqrt
          (((∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
              (‖unperturbedSolution h‖ + 1) ^ (8 * s₁ / 3 - 2)) /
            (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
              (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) *
            (3 / (3 - 4 * s₁)) + ‖kernelFracLp h‖ ^ 2 / 4) *
        c2NormOn (sobolevIntervalR3 (unperturbedSolution h)) (g₁ - g₂) := by
  have hu₁_norm : ‖u_p₁‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hu₁_mem
    exact hu₁_mem.trans hρ_le
  have hu₂_norm : ‖u_p₂‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hu₂_mem
    exact hu₂_mem.trans hρ_le
  have hu₁_eq : u_p₁ = auxSolutionMap h hg₁ ε hu₁_norm :=
    auxSolutionMap_unique h hg₁ ε hu₁_norm
      ((isPerturbedDoubleScaleSolution_def _ _ _ _ _ _ _).mp hu₁_sol)
  have hu₂_eq : u_p₂ = auxSolutionMap h hg₂ ε hu₂_norm :=
    auxSolutionMap_unique h hg₂ ε hu₂_norm
      ((isPerturbedDoubleScaleSolution_def _ _ _ _ _ _ _).mp hu₂_sol)
  let σ := contractionSigma s₁ M ‖unperturbedSolution h‖
    (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖
  have hεσ_lt : ε * σ < 1 := mul_contractionSigma_lt_one h hg₁ hρ_le hε_pos hε_le
  have h1m_pos : 0 < 1 - ε * σ := sub_pos.mpr hεσ_lt
  have hsplit_eq : u_p₁ - u_p₂ =
      (auxSolutionMap h hg₁ ε hu₁_norm - auxSolutionMap h hg₁ ε hu₂_norm) +
        (auxSolutionMap h hg₁ ε hu₂_norm - auxSolutionMap h hg₂ ε hu₂_norm) :=
    (sub_add_sub_cancel u_p₁ (auxSolutionMap h hg₁ ε hu₂_norm) u_p₂).symm.trans
      (congrArg₂
        (fun a b ↦ (a - auxSolutionMap h hg₁ ε hu₂_norm) +
          (auxSolutionMap h hg₁ ε hu₂_norm - b))
        hu₁_eq hu₂_eq)
  have htri : ‖u_p₁ - u_p₂‖ ≤
      ‖auxSolutionMap h hg₁ ε hu₁_norm - auxSolutionMap h hg₁ ε hu₂_norm‖ +
        ‖auxSolutionMap h hg₁ ε hu₂_norm - auxSolutionMap h hg₂ ε hu₂_norm‖ := by
    rw [hsplit_eq]
    exact norm_add_le _ _
  have hlip1 : ‖auxSolutionMap h hg₁ ε hu₁_norm - auxSolutionMap h hg₁ ε hu₂_norm‖ ≤
      (ε * σ) * ‖u_p₁ - u_p₂‖ := by
    simpa only [← hu₁_eq, ← hu₂_eq] using
      norm_auxSolutionMap_sub_le h hg₁ hε_pos.le hu₁_norm hu₂_norm
  have hlip2 := norm_auxSolutionMap_sub_nonlinearity_le h hg₁ hg₂ hε_pos.le hu₂_norm
  have hlin : (1 - ε * σ) * ‖u_p₁ - u_p₂‖ ≤
      ε * (‖unperturbedSolution h‖ + 1) ^ 2 *
        Real.sqrt
          (((∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
              (‖unperturbedSolution h‖ + 1) ^ (8 * s₁ / 3 - 2)) /
            (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
              (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) *
            (3 / (3 - 4 * s₁)) + ‖kernelFracLp h‖ ^ 2 / 4) *
        c2NormOn (sobolevIntervalR3 (unperturbedSolution h)) (g₁ - g₂) := by
    linarith
  rw [add_sub_add_left_eq_sub]
  calc ‖u_p₁ - u_p₂‖
      = ((1 - ε * σ) * ‖u_p₁ - u_p₂‖) / (1 - ε * σ) :=
        (mul_div_cancel_left₀ _ h1m_pos.ne').symm
    _ ≤ (ε * (‖unperturbedSolution h‖ + 1) ^ 2 *
          Real.sqrt
            (((∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
                (‖unperturbedSolution h‖ + 1) ^ (8 * s₁ / 3 - 2)) /
              (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
                (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) *
              (3 / (3 - 4 * s₁)) + ‖kernelFracLp h‖ ^ 2 / 4) *
          c2NormOn (sobolevIntervalR3 (unperturbedSolution h)) (g₁ - g₂)) / (1 - ε * σ) :=
        div_le_div_of_nonneg_right hlin h1m_pos.le
    _ = (ε / (1 - ε * σ)) *
          (‖unperturbedSolution h‖ + 1) ^ 2 *
          Real.sqrt
            (((∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
                (‖unperturbedSolution h‖ + 1) ^ (8 * s₁ / 3 - 2)) /
              (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
                (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) *
              (3 / (3 - 4 * s₁)) + ‖kernelFracLp h‖ ^ 2 / 4) *
          c2NormOn (sobolevIntervalR3 (unperturbedSolution h)) (g₁ - g₂) := by ring

/-- **Theorem 1.5**: canonical `perturbedSolution` form (`main.tex:537–562`, eqs. `(\ref{ressol})`
and `(\ref{cont})`). -/
theorem theorem_1_5
    {s₁ s₂ M : ℝ} {f K : EuclideanSpace ℝ (Fin 3) → ℝ} {g₁ g₂ : ℝ → ℝ}
    (h : IsAdmissibleDoubleScaleData s₁ s₂ f K)
    (hg₁ : IsAdmissibleNonlinearity (unperturbedSolution h) M g₁)
    (hg₂ : IsAdmissibleNonlinearity (unperturbedSolution h) M g₂)
    {ρ ε : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / thresholdH s₁ M ‖unperturbedSolution h‖
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖) :
    ‖(unperturbedSolution h + perturbedSolution h hg₁ hρ_pos hρ_le hε_pos hε_le) -
        (unperturbedSolution h + perturbedSolution h hg₂ hρ_pos hρ_le hε_pos hε_le)‖ ≤
      (ε / (1 - ε * contractionSigma s₁ M ‖unperturbedSolution h‖
          (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ‖kernelFracLp h‖)) *
        (‖unperturbedSolution h‖ + 1) ^ 2 *
        Real.sqrt
          (((∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
              (‖unperturbedSolution h‖ + 1) ^ (8 * s₁ / 3 - 2)) /
            (s₁ ^ (4 * s₁ / 3) * Real.pi ^ (8 * s₁ / 3) *
              (2 : ℝ) ^ (4 * s₁ + 8 * s₁ / 3)) *
            (3 / (3 - 4 * s₁)) + ‖kernelFracLp h‖ ^ 2 / 4) *
        c2NormOn (sobolevIntervalR3 (unperturbedSolution h)) (g₁ - g₂) :=
  theorem_1_5_of_solutions h hg₁ hg₂ hρ_le hε_pos hε_le
    (perturbedSolution_mem_closedBall h hg₁ hρ_pos hρ_le hε_pos hε_le)
    (perturbedSolution_spec h hg₁ hρ_pos hρ_le hε_pos hε_le)
    (perturbedSolution_mem_closedBall h hg₂ hρ_pos hρ_le hε_pos hε_le)
    (perturbedSolution_spec h hg₂ hρ_pos hρ_le hε_pos hε_le)

end Theorem15Continuity

section NonVacuityAndSharpness

private lemma integrable_gaussian_r3 :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2)) volume := by
  simpa using MeasureTheory.integrable_exp_neg_mul_norm_sq
    (E := EuclideanSpace ℝ (Fin 3)) zero_lt_one

private lemma gaussian_r3_not_ae_zero :
    ¬ ((fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2)) =ᵐ[volume] 0) := by
  intro hae
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2)) := by
    fun_prop
  have hzero := (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  have h0 : Real.exp (-‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2) = (0 : ℝ) := congrFun hzero 0
  norm_num at h0

private lemma exists_nonzero_hasSpectralFracLaplacianL2_gaussian_r3
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
      HasSpectralFracLaplacianL2 s
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2)) g ∧ 0 < ‖g‖ := by
  obtain ⟨g, hg_ne, hg_spec⟩ :=
    exists_nonzero_hasSpectralFracLaplacianL2_gaussian
      (E := EuclideanSpace ℝ (Fin 3)) zero_lt_one hs
  refine ⟨g, ?_, norm_pos_iff.mpr hg_ne⟩
  simpa using hg_spec

/-- Intended-domain non-vacuity of **Assumption 1.1**: the radial Gaussian
`f(x) = K(x) = exp(-‖x‖²)` on `ℝ³` with fractional powers `(s₁, s₂) = (1/2, 3/4)` satisfies
`IsAdmissibleDoubleScaleData`. -/
theorem gaussian_isAdmissibleDoubleScaleData :
    IsAdmissibleDoubleScaleData (1 / 2) (3 / 4)
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2)) where
  hs₁_low := by norm_num
  hs₁_high := by norm_num
  hs₁₂ := by norm_num
  hs₂ := by norm_num
  hf_nontrivial := gaussian_r3_not_ae_zero
  hf_l1 := integrable_gaussian_r3
  hf_frac := by
    obtain ⟨g, hg, _⟩ :=
      exists_nonzero_hasSpectralFracLaplacianL2_gaussian_r3 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)
    exact ⟨g, hg⟩
  hK_l1 := integrable_gaussian_r3
  hK_frac :=
    exists_nonzero_hasSpectralFracLaplacianL2_gaussian_r3 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)

/-- Intended-domain non-vacuity of **Assumption 1.2** (`main.tex:461–462`): for any
`u₀ ∈ H²(ℝ³)`, the quadratic cell-cell interaction `g(z) = z²` satisfies
`IsAdmissibleNonlinearity u₀ (c2NormOn (sobolevIntervalR3 u₀) (fun z ↦ z ^ 2)) (fun z ↦ z ^ 2)`. -/
theorem quadratic_isAdmissibleNonlinearity
    (u₀ : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2) :
    IsAdmissibleNonlinearity u₀
      (c2NormOn (sobolevIntervalR3 u₀) (fun z : ℝ ↦ z ^ 2))
      (fun z : ℝ ↦ z ^ 2) where
  hg_zero := by norm_num
  hg_deriv_zero := by simp
  hg_ball := mem_c2BallOn_iff.mpr ⟨(contDiff_id.pow 2).contDiffOn, le_rfl⟩
  hg_nontrivial := by
    let L := sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2 * ‖u₀‖ +
      sobolevSupConst (EuclideanSpace ℝ (Fin 3)) 2
    have hL_pos : 0 < L := sobolevIntervalR3_radius_pos u₀
    have hL_mem : L ∈ sobolevIntervalR3 u₀ := by
      rw [sobolevIntervalR3_def]
      constructor <;> dsimp only [L] <;> linarith
    exact ⟨L, hL_mem, pow_ne_zero 2 hL_pos.ne'⟩

/-- Concrete intended-domain instantiation of **Theorem 1.3**: for `(s₁, s₂) = (1/2, 3/4)`,
Gaussian source and kernel `f(x) = K(x) = exp(-‖x‖²)`, and quadratic interaction `g(z) = z²`,
there exists `ε₀ > 0` such that for all `0 < ε ≤ ε₀`, the stationary equation `(\ref{p})`
admits a nontrivial solution `u ∈ H²(ℝ³)`. -/
theorem exists_gaussian_quadratic_stationaryDoubleScaleSolution :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∃ u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2,
        IsStationaryDoubleScaleSolution (1 / 2) (3 / 4) ε
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2))
          (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2))
          (fun z : ℝ ↦ z ^ 2) u ∧
        u ≠ 0 := by
  let h := gaussian_isAdmissibleDoubleScaleData
  let g : ℝ → ℝ := fun z ↦ z ^ 2
  let M := c2NormOn (sobolevIntervalR3 (unperturbedSolution h)) g
  let hg := quadratic_isAdmissibleNonlinearity (unperturbedSolution h)
  let H := thresholdH (1 / 2) M ‖unperturbedSolution h‖
    (∫ x : EuclideanSpace ℝ (Fin 3), |Real.exp (-‖x‖ ^ 2)|) ‖kernelFracLp h‖
  have hH_pos : 0 < H := thresholdH_pos
    (K₁ := ∫ x : EuclideanSpace ℝ (Fin 3), |Real.exp (-‖x‖ ^ 2)|)
    h.hs₁_low h.hs₁_high hg.pos_bound (norm_nonneg (unperturbedSolution h)) (kernelFracNorm_pos h)
  refine ⟨1 / H, one_div_pos.mpr hH_pos, fun {ε} hε_pos hε_le ↦ ?_⟩
  obtain ⟨u, hstat, hne, _⟩ :=
    exists_stationaryDoubleScaleSolution h hg zero_lt_one le_rfl hε_pos hε_le
  exact ⟨u, hstat, hne⟩

/-- **Threshold sharpness at `s₁ = 3 / 4` (Lemma 4.1(b))**: for `3 / 4 ≤ s₁ < s₂ < 1` and the
positive Gaussian source `f(x) = exp(-‖x‖²)`, `∫ f(x) dx > 0`, so `[(-Δ)^{s₁} + (-Δ)^{s₂}] u = f`
admits **no** solution `u ∈ H^{2 s₂}(ℝ³)`. -/
theorem not_exists_linearDoubleScaleSolution_gaussian_of_three_quarters_le
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁_ge : 3 / 4 ≤ s₁) (hle : s₁ < s₂) (hs₂ : s₂ < 1) :
    ¬ ∃ u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) (2 * s₂),
      IsLinearDoubleScaleSolution s₁ s₂
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖x‖ ^ 2)) u := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
  have hf_int : Integrable f volume := integrable_gaussian_r3
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hf_sq : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ f x ^ 2) volume := by
    have h2 := MeasureTheory.integrable_exp_neg_mul_norm_sq
      (E := EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) < 2)
    refine h2.congr (.of_forall fun x ↦ ?_)
    dsimp only [f]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hf₂ : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable).mpr hf_sq
  have hxf : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |f x|) volume := by
    have hhalf := MeasureTheory.integrable_exp_neg_mul_norm_sq
      (E := EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) < 1 / 2)
    refine hhalf.mono' ((continuous_norm.mul hf_cont.abs).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    dsimp only [f]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) (abs_nonneg _)),
      abs_of_pos (Real.exp_pos _)]
    have h1 : ‖x‖ ≤ Real.exp (‖x‖ ^ 2 / 2) := by
      have hexp := Real.add_one_le_exp (‖x‖ ^ 2 / 2)
      nlinarith [sq_nonneg (‖x‖ - 1)]
    calc ‖x‖ * Real.exp (-‖x‖ ^ 2)
        ≤ Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (‖x‖ ^ 2 / 2 + -‖x‖ ^ 2) := (Real.exp_add _ _).symm
      _ = Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by congr 1; ring
  rw [exists_linearDoubleScaleSolution_iff_integral_eq_zero hs₁ hs₁_ge hle hs₂ hf₂ hxf]
  have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin 3), f x := by
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ (Real.exp_pos _).le) hf_int).mpr ?_
    have hsupp : Function.support f = univ := by
      ext x
      simp [f, (Real.exp_pos _).ne']
    rw [hsupp]
    exact Measure.measure_univ_pos.mpr (NeZero.ne volume)
  exact hpos.ne'

end NonVacuityAndSharpness

end Papers.arxiv_2411_19383

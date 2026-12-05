module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.CrossOrderCovariance
public import Papers.arxiv_2410_15187.MeanConvergence

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Proposition 2: Asymptotic Variance and MSE Convergence (`arXiv:2410.15187v1`)

Formalizes Proposition 2 (`\label{prop2}`):
* `tendsto_mul_cov_re_polyspectralMeanEst`:
  `T * Cov(Re M̂_{g₁}(f_k), Re M̂_{g₂}(f_k)) → Re V_{g₁,g₂}`;
* `prop2_complex_variance_tendsto`: `T * E[‖M̂_g(f_k) - E[M̂_g(f_k)]‖²] → asympVar X P g`;
* `asympVar_nonneg`: `0 ≤ asympVar X P g`;
* `prop2_variance_tendsto`: `T * Var[Re M̂_g(f_k)] → asympVar X P g`;
* `prop2_mse_tendsto`: MSE convergence for both `Re M̂_g(f_k)` and complex `M̂_g(f_k)` under
  `HasDiscretizationRate g`, under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section VarianceAndMSE

private lemma complexJointCumulant_pair_conj_re {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z₁ Z₂ : Ω → ℂ}
    (hZ₁ : MemLp Z₁ 2 P) (hZ₂ : MemLp Z₂ 2 P) :
    (complexJointCumulant Finset.univ ![Z₁, fun ω ↦ conj (Z₂ ω)] P).re =
      cov[fun ω ↦ (Z₁ ω).re, fun ω ↦ (Z₂ ω).re; P] +
        cov[fun ω ↦ (Z₁ ω).im, fun ω ↦ (Z₂ ω).im; P] := by
  have hx₁ : MemLp (fun ω ↦ (Z₁ ω).re) 2 P := Complex.reCLM.comp_memLp' hZ₁
  have hy₁ : MemLp (fun ω ↦ (Z₁ ω).im) 2 P := Complex.imCLM.comp_memLp' hZ₁
  have hx₂ : MemLp (fun ω ↦ (Z₂ ω).re) 2 P := Complex.reCLM.comp_memLp' hZ₂
  have hy₂ : MemLp (fun ω ↦ (Z₂ ω).im) 2 P := Complex.imCLM.comp_memLp' hZ₂
  have h1 : Integrable (fun ω ↦ Z₁ ω * conj (Z₂ ω)) P :=
    hZ₁.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hZ₂)
  have h2 : Integrable (fun ω ↦ (Z₁ ω).re * (Z₂ ω).re) P := hx₁.integrable_mul hx₂
  have h3 : Integrable (fun ω ↦ (Z₁ ω).im * (Z₂ ω).im) P := hy₁.integrable_mul hy₂
  have hint_prod : (∫ ω, Z₁ ω * conj (Z₂ ω) ∂P).re =
      (∫ ω, (Z₁ ω).re * (Z₂ ω).re ∂P) + ∫ ω, (Z₁ ω).im * (Z₂ ω).im ∂P := by
    have hre := Complex.reCLM.integral_comp_comm h1
    rw [← Complex.reCLM_apply, ← hre, ← integral_add h2 h3]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [Complex.reCLM_apply]
  have hz₁ : (∫ ω, Z₁ ω ∂P).re = ∫ ω, (Z₁ ω).re ∂P := by
    simpa [Complex.reCLM_apply] using
      (Complex.reCLM.integral_comp_comm (hZ₁.integrable one_le_two)).symm
  have hz₁i : (∫ ω, Z₁ ω ∂P).im = ∫ ω, (Z₁ ω).im ∂P := by
    simpa [Complex.imCLM_apply] using
      (Complex.imCLM.integral_comp_comm (hZ₁.integrable one_le_two)).symm
  have hz₂ : (∫ ω, Z₂ ω ∂P).re = ∫ ω, (Z₂ ω).re ∂P := by
    simpa [Complex.reCLM_apply] using
      (Complex.reCLM.integral_comp_comm (hZ₂.integrable one_le_two)).symm
  have hz₂i : (∫ ω, Z₂ ω ∂P).im = ∫ ω, (Z₂ ω).im ∂P := by
    simpa [Complex.imCLM_apply] using
      (Complex.imCLM.integral_comp_comm (hZ₂.integrable one_le_two)).symm
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    complexJointCumulant_pair (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, integral_conj, Complex.sub_re,
    hint_prod, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
    hz₁, hz₁i, hz₂, hz₂i, covariance_eq_sub hx₁ hx₂, covariance_eq_sub hy₁ hy₂, Pi.mul_apply]
  ring

private lemma abs_cov_le_sqrt_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → ℝ} (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P) :
    |cov[Y₁, Y₂; P]| ≤ Real.sqrt ((∫ ω, Y₁ ω ^ 2 ∂P) * ∫ ω, Y₂ ω ^ 2 ∂P) := by
  have hi₁ : Integrable (fun ω ↦ Y₁ ω ^ 2) P := hY₁.integrable_sq
  have hi₂ : Integrable (fun ω ↦ Y₂ ω ^ 2) P := hY₂.integrable_sq
  let I₁ := ∫ ω, Y₁ ω ^ 2 ∂P
  let I₂ := ∫ ω, Y₂ ω ^ 2 ∂P
  let m₁ := ∫ ω, Y₁ ω ∂P
  let m₂ := ∫ ω, Y₂ ω ∂P
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have hvar₁ : ∫ ω, (Y₁ ω - m₁) ^ 2 ∂P ≤ I₁ := by
    rw [show (fun ω ↦ (Y₁ ω - m₁) ^ 2) = fun ω ↦ (Y₁ ω ^ 2 - (2 * m₁) * Y₁ ω) + m₁ ^ 2 by
        ext ω; ring,
      integral_add (f := fun ω ↦ Y₁ ω ^ 2 - (2 * m₁) * Y₁ ω) (g := fun _ ↦ m₁ ^ 2)
        (hi₁.sub ((hY₁.integrable one_le_two).const_mul _)) (integrable_const _),
      integral_sub (f := fun ω ↦ Y₁ ω ^ 2) (g := fun ω ↦ (2 * m₁) * Y₁ ω)
        hi₁ ((hY₁.integrable one_le_two).const_mul _),
      integral_const_mul, integral_const]
    simp only [smul_eq_mul, probReal_univ, one_mul, I₁, m₁]
    nlinarith [sq_nonneg (∫ ω, Y₁ ω ∂P)]
  have hvar₂ : ∫ ω, (Y₂ ω - m₂) ^ 2 ∂P ≤ I₂ := by
    rw [show (fun ω ↦ (Y₂ ω - m₂) ^ 2) = fun ω ↦ (Y₂ ω ^ 2 - (2 * m₂) * Y₂ ω) + m₂ ^ 2 by
        ext ω; ring,
      integral_add (f := fun ω ↦ Y₂ ω ^ 2 - (2 * m₂) * Y₂ ω) (g := fun _ ↦ m₂ ^ 2)
        (hi₂.sub ((hY₂.integrable one_le_two).const_mul _)) (integrable_const _),
      integral_sub (f := fun ω ↦ Y₂ ω ^ 2) (g := fun ω ↦ (2 * m₂) * Y₂ ω)
        hi₂ ((hY₂.integrable one_le_two).const_mul _),
      integral_const_mul, integral_const]
    simp only [smul_eq_mul, probReal_univ, one_mul, I₂, m₂]
    nlinarith [sq_nonneg (∫ ω, Y₂ ω ∂P)]
  have hcs : cov[Y₁, Y₂; P] ^ 2 ≤
      (∫ ω, (Y₁ ω - m₁) ^ 2 ∂P) * ∫ ω, (Y₂ ω - m₂) ^ 2 ∂P := by
    let U := fun ω ↦ Y₁ ω - m₁
    let V := fun ω ↦ Y₂ ω - m₂
    have hU : MemLp U 2 P := hY₁.sub (memLp_const m₁)
    have hV : MemLp V 2 P := hY₂.sub (memLp_const m₂)
    have hcov_eq : cov[Y₁, Y₂; P] = ∫ ω, U ω * V ω ∂P := by
      rw [covariance_eq_sub hY₁ hY₂]
      change (∫ ω, Y₁ ω * Y₂ ω ∂P) - (∫ ω, Y₁ ω ∂P) * ∫ ω, Y₂ ω ∂P = ∫ ω, U ω * V ω ∂P
      have heq_f : (fun ω ↦ U ω * V ω) =
          fun ω ↦ (Y₁ ω * Y₂ ω - Y₁ ω * m₂) - (m₁ * Y₂ ω - m₁ * m₂) := by
        ext ω; dsimp only [U, V]; ring
      rw [heq_f,
        integral_sub (f := fun ω ↦ Y₁ ω * Y₂ ω - Y₁ ω * m₂) (g := fun ω ↦ m₁ * Y₂ ω - m₁ * m₂)
          ((hY₁.integrable_mul hY₂).sub ((hY₁.integrable one_le_two).mul_const _))
          (((hY₂.integrable one_le_two).const_mul _).sub (integrable_const _)),
        integral_sub (f := fun ω ↦ Y₁ ω * Y₂ ω) (g := fun ω ↦ Y₁ ω * m₂)
          (hY₁.integrable_mul hY₂) ((hY₁.integrable one_le_two).mul_const _),
        integral_sub (f := fun ω ↦ m₁ * Y₂ ω) (g := fun _ ↦ m₁ * m₂)
          ((hY₂.integrable one_le_two).const_mul _) (integrable_const _),
        integral_mul_const, integral_const_mul, integral_const]
      simp only [m₁, m₂, smul_eq_mul, probReal_univ, one_mul]; ring
    have hquad (t : ℝ) : 0 ≤ (∫ ω, U ω ^ 2 ∂P) * t ^ 2 + 2 * (∫ ω, U ω * V ω ∂P) * t +
        ∫ ω, V ω ^ 2 ∂P := by
      have hiq : (fun ω ↦ (t * U ω + V ω) ^ 2) =
          fun ω ↦ ((t ^ 2) * U ω ^ 2 + (2 * t) * (U ω * V ω)) + V ω ^ 2 := by ext ω; ring
      have h0 : 0 ≤ ∫ ω, (t * U ω + V ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      rw [hiq,
        integral_add (f := fun ω ↦ t ^ 2 * U ω ^ 2 + 2 * t * (U ω * V ω)) (g := fun ω ↦ V ω ^ 2)
          ((hU.integrable_sq.const_mul _).add ((hU.integrable_mul hV).const_mul _))
          hV.integrable_sq,
        integral_add (f := fun ω ↦ t ^ 2 * U ω ^ 2) (g := fun ω ↦ 2 * t * (U ω * V ω))
          (hU.integrable_sq.const_mul _) ((hU.integrable_mul hV).const_mul _),
        integral_const_mul, integral_const_mul] at h0
      linarith
    rw [hcov_eq]
    change (∫ ω, U ω * V ω ∂P) ^ 2 ≤ (∫ ω, U ω ^ 2 ∂P) * ∫ ω, V ω ^ 2 ∂P
    by_cases hU0 : ∫ ω, U ω ^ 2 ∂P = 0
    · have hUV0 : ∫ ω, U ω * V ω ∂P = 0 := by
        by_contra hne
        have hq := hquad (-(∫ ω, V ω ^ 2 ∂P + 1) / (2 * ∫ ω, U ω * V ω ∂P))
        rw [hU0, zero_mul, zero_add, show 2 * (∫ ω, U ω * V ω ∂P) *
            (-(∫ ω, V ω ^ 2 ∂P + 1) / (2 * ∫ ω, U ω * V ω ∂P)) =
          -(∫ ω, V ω ^ 2 ∂P + 1) by field_simp [hne]] at hq
        linarith
      rw [hUV0, zero_pow two_ne_zero, hU0, zero_mul]
    · have hU_pos : 0 < ∫ ω, U ω ^ 2 ∂P :=
        lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hU0)
      have hmin := hquad (-(∫ ω, U ω * V ω ∂P) / (∫ ω, U ω ^ 2 ∂P))
      have : (∫ ω, U ω ^ 2 ∂P) * (-(∫ ω, U ω * V ω ∂P) / (∫ ω, U ω ^ 2 ∂P)) ^ 2 +
          2 * (∫ ω, U ω * V ω ∂P) * (-(∫ ω, U ω * V ω ∂P) / (∫ ω, U ω ^ 2 ∂P)) +
          (∫ ω, V ω ^ 2 ∂P) =
          ((∫ ω, U ω ^ 2 ∂P) * (∫ ω, V ω ^ 2 ∂P) - (∫ ω, U ω * V ω ∂P) ^ 2) /
            (∫ ω, U ω ^ 2 ∂P) := by
        field_simp [hU_pos.ne']; ring
      rw [this, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  exact Real.abs_le_sqrt (hcs.trans (mul_le_mul hvar₁ hvar₂ (integral_nonneg fun _ ↦ sq_nonneg _)
    hI₁))

/-- Same-order real covariance convergence: for `1 ≤ k`, Hermitian bounded weights `g₁, g₂`,
`(T : ℝ) * cov[Re M̂_{g₁}(f_k), Re M̂_{g₂}(f_k); P] → (asympCov X P g₁ g₂).re`. -/
theorem tendsto_mul_cov_re_polyspectralMeanEst {k : ℕ} (hk : 1 ≤ k) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hmean : IsZeroMean X P) (hX : IsMomentStationaryUpTo (2 * (k + 1)) X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * (k + 1) → HasAssumptionA r X P)
    {g₁ g₂ : (Fin k → ℝ) → ℂ} (hg₁ : IsHermitianWeight g₁) (hg₂ : IsHermitianWeight g₂)
    (hb₁ : IsBoundedOnTorus g₁) (hc₁ : IsAEContinuousOnTorus g₁)
    (hb₂ : IsBoundedOnTorus g₂) (hc₂ : IsAEContinuousOnTorus g₂) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) *
        cov[fun ω ↦ (polyspectralMeanEst T X g₁ ω).re,
          fun ω ↦ (polyspectralMeanEst T X g₂ ω).re; P])
      atTop (𝓝 (asympCov X P g₁ g₂).re) := by
  have hX' : IsMomentStationaryUpTo (k + k + 2) X P := by
    rw [show k + k + 2 = 2 * (k + 1) by ring]; exact hX
  have hlim_c := (Complex.continuous_re.continuousAt.tendsto).comp
    (tendsto_mul_complexJointCumulant_polyspectralMeanEst hk hk hmean hX'
      (fun r hr₁ hr₂ ↦ hh r hr₁ (by omega)) hb₁ hc₁ hb₂ hc₂)
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_bound_integral_im_polyspectralMeanEst_sq k hmean hX hh hg₁ hb₁
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_bound_integral_im_polyspectralMeanEst_sq k hmean hX hh hg₂ hb₂
  have him_cov : Tendsto (fun T : ℕ ↦
      (T : ℝ) * cov[fun ω ↦ (polyspectralMeanEst T X g₁ ω).im,
        fun ω ↦ (polyspectralMeanEst T X g₂ ω).im; P]) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop 1).mono fun T hT ↦ ?_)
      (show Tendsto (fun T : ℕ ↦ Real.sqrt (C₁ * C₂) * (T : ℝ)⁻¹) atTop (𝓝 0) by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (Real.sqrt (C₁ * C₂)))
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hm1 := memLp_polyspectralMeanEst (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T g₁
    have hm2 := memLp_polyspectralMeanEst (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T g₂
    have hcs := abs_cov_le_sqrt_mul_integral_sq (Complex.imCLM.comp_memLp' hm1)
      (Complex.imCLM.comp_memLp' hm2)
    have hmul : (∫ ω, (polyspectralMeanEst T X g₁ ω).im ^ 2 ∂P) *
          (∫ ω, (polyspectralMeanEst T X g₂ ω).im ^ 2 ∂P) ≤
        (C₁ * C₂) / (T : ℝ) ^ 4 := by
      refine (mul_le_mul (hbd₁ T hT) (hbd₂ T hT) (integral_nonneg fun _ ↦ sq_nonneg _)
        (by positivity)).trans_eq (by ring)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg T)]
    refine (mul_le_mul_of_nonneg_left (hcs.trans (Real.sqrt_le_sqrt hmul))
      (Nat.cast_nonneg T)).trans_eq ?_
    rw [Real.sqrt_div (mul_nonneg hC₁ hC₂), show (T : ℝ) ^ 4 = ((T : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    field_simp [hT_pos.ne']
  have heq (T : ℕ) : (T : ℝ) *
      cov[fun ω ↦ (polyspectralMeanEst T X g₁ ω).re,
        fun ω ↦ (polyspectralMeanEst T X g₂ ω).re; P] =
      ((T : ℂ) * complexJointCumulant Finset.univ
        ![polyspectralMeanEst T X g₁, fun ω ↦ conj (polyspectralMeanEst T X g₂ ω)] P).re -
      (T : ℝ) * cov[fun ω ↦ (polyspectralMeanEst T X g₁ ω).im,
        fun ω ↦ (polyspectralMeanEst T X g₂ ω).im; P] := by
    have hm1 := memLp_polyspectralMeanEst (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T g₁
    have hm2 := memLp_polyspectralMeanEst (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T g₂
    rw [show ((T : ℂ) * complexJointCumulant Finset.univ
        ![polyspectralMeanEst T X g₁, fun ω ↦ conj (polyspectralMeanEst T X g₂ ω)] P).re =
        (T : ℝ) * (complexJointCumulant Finset.univ
          ![polyspectralMeanEst T X g₁,
            fun ω ↦ conj (polyspectralMeanEst T X g₂ ω)] P).re by simp,
      complexJointCumulant_pair_conj_re hm1 hm2, mul_add]; ring
  simpa only [sub_zero] using (hlim_c.sub him_cov).congr fun T ↦ (heq T).symm

/-- **Proposition 2 (complex variance convergence)**:
`(T : ℝ) * ∫ ω, ‖M̂_g(f_k) ω - E[M̂_g(f_k)]‖^2 ∂P → asympVar X P g`. -/
theorem prop2_complex_variance_tendsto {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P)
    (hX : IsMomentStationaryUpTo (2 * (k + 1)) X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * (k + 1) → HasAssumptionA r X P)
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) *
        ∫ ω, ‖polyspectralMeanEst T X g ω - ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P)
      atTop (𝓝 (asympVar X P g)) := by
  have hX' : IsMomentStationaryUpTo (k + k + 2) X P := by
    rw [show k + k + 2 = 2 * (k + 1) by ring]; exact hX
  have hlim := (Complex.continuous_re.continuousAt.tendsto).comp
    (tendsto_mul_complexJointCumulant_polyspectralMeanEst hk hk hmean hX'
      (fun r hr₁ hr₂ ↦ hh r hr₁ (by omega)) hb hc hb hc)
  refine hlim.congr fun T ↦ ?_
  have hm := memLp_polyspectralMeanEst (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T g
  have hre := complexJointCumulant_pair_conj_re hm hm
  have hx : MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).re) 2 P :=
    Complex.reCLM.comp_memLp' hm
  have hy : MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).im) 2 P :=
    Complex.imCLM.comp_memLp' hm
  have hre_int : ∫ ω', (polyspectralMeanEst T X g ω').re ∂P =
      (∫ ω', polyspectralMeanEst T X g ω' ∂P).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm (hm.integrable one_le_two)
  have him_int : ∫ ω', (polyspectralMeanEst T X g ω').im ∂P =
      (∫ ω', polyspectralMeanEst T X g ω' ∂P).im := by
    simpa [Complex.imCLM_apply] using Complex.imCLM.integral_comp_comm (hm.integrable one_le_two)
  have hvar_x : cov[fun ω ↦ (polyspectralMeanEst T X g ω).re,
      fun ω ↦ (polyspectralMeanEst T X g ω).re; P] =
      ∫ ω, ((polyspectralMeanEst T X g ω).re -
        (∫ ω', polyspectralMeanEst T X g ω' ∂P).re) ^ 2 ∂P := by
    rw [covariance_self hx.aemeasurable, variance_eq_integral hx.aemeasurable, hre_int]
  have hvar_y : cov[fun ω ↦ (polyspectralMeanEst T X g ω).im,
      fun ω ↦ (polyspectralMeanEst T X g ω).im; P] =
      ∫ ω, ((polyspectralMeanEst T X g ω).im -
        (∫ ω', polyspectralMeanEst T X g ω' ∂P).im) ^ 2 ∂P := by
    rw [covariance_self hy.aemeasurable, variance_eq_integral hy.aemeasurable, him_int]
  have hnorm_sq : ∫ ω, ‖polyspectralMeanEst T X g ω -
        ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P =
      (∫ ω, ((polyspectralMeanEst T X g ω).re -
          (∫ ω', polyspectralMeanEst T X g ω' ∂P).re) ^ 2 ∂P) +
        (∫ ω, ((polyspectralMeanEst T X g ω).im -
          (∫ ω', polyspectralMeanEst T X g ω' ∂P).im) ^ 2 ∂P) := by
    rw [← integral_add (f := fun ω ↦ ((polyspectralMeanEst T X g ω).re -
          (∫ ω', polyspectralMeanEst T X g ω' ∂P).re) ^ 2)
        (g := fun ω ↦ ((polyspectralMeanEst T X g ω).im -
          (∫ ω', polyspectralMeanEst T X g ω' ∂P).im) ^ 2)
        (hx.sub (memLp_const _)).integrable_sq (hy.sub (memLp_const _)).integrable_sq]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  change ((T : ℂ) * complexJointCumulant Finset.univ
      ![polyspectralMeanEst T X g, fun ω ↦ conj (polyspectralMeanEst T X g ω)] P).re = _
  rw [show ((T : ℂ) * complexJointCumulant Finset.univ
        ![polyspectralMeanEst T X g, fun ω ↦ conj (polyspectralMeanEst T X g ω)] P).re =
      (T : ℝ) * (complexJointCumulant Finset.univ
        ![polyspectralMeanEst T X g, fun ω ↦ conj (polyspectralMeanEst T X g ω)] P).re by simp,
    hre, hvar_x, hvar_y, hnorm_sq]

/-- Nonnegativity `0 ≤ asympVar X P g` under Proposition 2 regularity conditions. -/
theorem asympVar_nonneg {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P)
    (hX : IsMomentStationaryUpTo (2 * (k + 1)) X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * (k + 1) → HasAssumptionA r X P)
    {g : (Fin k → ℝ) → ℂ} (hb : IsBoundedOnTorus g) (hc : IsAEContinuousOnTorus g) :
    0 ≤ asympVar X P g :=
  ge_of_tendsto (prop2_complex_variance_tendsto hk hmean hX hh hb hc)
    (Eventually.of_forall fun T ↦ mul_nonneg (Nat.cast_nonneg T)
      (integral_nonneg fun _ ↦ sq_nonneg _))

/-- **Proposition 2 (variance convergence for `Re M̂_g(f_k)`)**:
`(T : ℝ) * Var[fun ω ↦ (polyspectralMeanEst T X g ω).re; P] → asympVar X P g`. -/
theorem prop2_variance_tendsto {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P)
    (hX : IsMomentStationaryUpTo (2 * (k + 1)) X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * (k + 1) → HasAssumptionA r X P)
    {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g) (hb : IsBoundedOnTorus g)
    (hc : IsAEContinuousOnTorus g) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) * Var[fun ω ↦ (polyspectralMeanEst T X g ω).re; P])
      atTop (𝓝 (asympVar X P g)) := by
  have hlim := tendsto_mul_cov_re_polyspectralMeanEst hk hmean hX hh hg hg hb hc hb hc
  refine hlim.congr fun T ↦ ?_
  have hm : MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).re) 2 P :=
    Complex.reCLM.comp_memLp'
      (memLp_polyspectralMeanEst (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T g)
  rw [covariance_self hm.aemeasurable]

/-- **Proposition 2 (`\label{prop2}`, MSE convergence under `\eqref{eq:g-cond}`)**:
`(T : ℝ) * ∫ ω, ((M̂_g(f_k) ω).re - (M_g(f_k)).re)^2 ∂P → asympVar X P g` and
`(T : ℝ) * ∫ ω, ‖M̂_g(f_k) ω - M_g(f_k)‖^2 ∂P → asympVar X P g`. -/
theorem prop2_mse_tendsto {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P)
    (hX : IsMomentStationaryUpTo (2 * (k + 1)) X P)
    (hh : ∀ r : ℕ, 2 ≤ r → r ≤ 2 * (k + 1) → HasAssumptionA r X P)
    {g : (Fin k → ℝ) → ℂ} (hg : IsHermitianWeight g) (hb : IsBoundedOnTorus g)
    (hc : IsAEContinuousOnTorus g) (hrate : HasDiscretizationRate g) :
    Tendsto (fun T : ℕ ↦ (T : ℝ) *
        ∫ ω, ((polyspectralMeanEst T X g ω).re - (polyspectralMean X P g).re) ^ 2 ∂P)
      atTop (𝓝 (asympVar X P g)) ∧
    Tendsto (fun T : ℕ ↦ (T : ℝ) *
        ∫ ω, ‖polyspectralMeanEst T X g ω - polyspectralMean X P g‖ ^ 2 ∂P)
      atTop (𝓝 (asympVar X P g)) := by
  have hX1 : IsMomentStationaryUpTo (k + 1) X P := hX.mono (by omega)
  have hh1 : ∀ m, 2 ≤ m → m ≤ k + 1 → HasAssumptionA m X P := fun m hm₁ hm₂ ↦
    hh m hm₁ (by omega)
  obtain ⟨C, hC_nn, hC⟩ := prop1_expectation_bias_O_inv_T hk hX1 hh1 hb hc hrate
  have hvar := prop2_variance_tendsto hk hmean hX hh hg hb hc
  have hvar_c := prop2_complex_variance_tendsto hk hmean hX hh hb hc
  have hbias_lim : Tendsto (fun T : ℕ ↦ (T : ℝ) *
      ‖(∫ ω, polyspectralMeanEst T X g ω ∂P) - polyspectralMean X P g‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ((eventually_ge_atTop 1).mono fun T hT ↦ ?_)
      (show Tendsto (fun T : ℕ ↦ C ^ 2 * (T : ℝ)⁻¹) atTop (𝓝 0) by
        simpa using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C ^ 2))
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC T hT) 2)
      (Nat.cast_nonneg T)).trans_eq ?_
    rw [div_pow]; field_simp [hT_pos.ne']
  have hbias_re_lim : Tendsto (fun T : ℕ ↦ (T : ℝ) *
      ((∫ ω, (polyspectralMeanEst T X g ω).re ∂P) - (polyspectralMean X P g).re) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun T ↦ ?_) hbias_lim
    have hm := memLp_polyspectralMeanEst (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T g
    have hre_int : ∫ ω, (polyspectralMeanEst T X g ω).re ∂P =
        (∫ ω, polyspectralMeanEst T X g ω ∂P).re := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm (hm.integrable one_le_two)
    have hsq_le : ((∫ ω, polyspectralMeanEst T X g ω ∂P) - polyspectralMean X P g).re ^ 2 ≤
        ‖(∫ ω, polyspectralMeanEst T X g ω ∂P) - polyspectralMean X P g‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (Complex.abs_re_le_norm ((∫ ω, polyspectralMeanEst T X g ω ∂P) -
          polyspectralMean X P g)) 2
    rw [Real.norm_of_nonneg (by positivity), hre_int, ← Complex.sub_re]
    exact mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg T)
  have heq_re (T : ℕ) : (T : ℝ) *
      ∫ ω, ((polyspectralMeanEst T X g ω).re - (polyspectralMean X P g).re) ^ 2 ∂P =
      (T : ℝ) * Var[fun ω ↦ (polyspectralMeanEst T X g ω).re; P] +
        (T : ℝ) * ((∫ ω, (polyspectralMeanEst T X g ω).re ∂P) -
          (polyspectralMean X P g).re) ^ 2 := by
    have hm : MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).re) 2 P :=
      Complex.reCLM.comp_memLp'
        (memLp_polyspectralMeanEst (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T g)
    let μ := ∫ ω, (polyspectralMeanEst T X g ω).re ∂P
    let ν := (polyspectralMean X P g).re
    have hdec : (fun ω ↦ ((polyspectralMeanEst T X g ω).re - ν) ^ 2) =
        fun ω ↦ (((polyspectralMeanEst T X g ω).re - μ) ^ 2 +
          2 * (μ - ν) * ((polyspectralMeanEst T X g ω).re - μ)) + (μ - ν) ^ 2 := by
      ext ω; ring
    have hc_int : ∫ ω, ((polyspectralMeanEst T X g ω).re - μ) ∂P = 0 := by
      rw [integral_sub (f := fun ω ↦ (polyspectralMeanEst T X g ω).re) (g := fun _ ↦ μ)
        (hm.integrable one_le_two) (integrable_const _), integral_const]
      simp [μ]
    rw [variance_eq_integral hm.aemeasurable, hdec,
      integral_add (f := fun ω ↦ ((polyspectralMeanEst T X g ω).re - μ) ^ 2 +
          2 * (μ - ν) * ((polyspectralMeanEst T X g ω).re - μ))
        (g := fun _ ↦ (μ - ν) ^ 2)
        ((hm.sub (memLp_const μ)).integrable_sq.add
          (((hm.integrable one_le_two).sub (integrable_const μ)).const_mul _))
        (integrable_const _),
      integral_add (f := fun ω ↦ ((polyspectralMeanEst T X g ω).re - μ) ^ 2)
        (g := fun ω ↦ 2 * (μ - ν) * ((polyspectralMeanEst T X g ω).re - μ))
        (hm.sub (memLp_const μ)).integrable_sq
        (((hm.integrable one_le_two).sub (integrable_const μ)).const_mul _),
      integral_const_mul, hc_int, mul_zero, add_zero, integral_const]
    simp only [smul_eq_mul, probReal_univ, one_mul, μ, ν]; ring
  have heq_c (T : ℕ) : (T : ℝ) *
      ∫ ω, ‖polyspectralMeanEst T X g ω - polyspectralMean X P g‖ ^ 2 ∂P =
      ((T : ℝ) * ∫ ω, ‖polyspectralMeanEst T X g ω -
          ∫ ω', polyspectralMeanEst T X g ω' ∂P‖ ^ 2 ∂P) +
        (T : ℝ) * ‖(∫ ω, polyspectralMeanEst T X g ω ∂P) - polyspectralMean X P g‖ ^ 2 := by
    have hm := memLp_polyspectralMeanEst (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T g
    have hx : MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).re) 2 P :=
      Complex.reCLM.comp_memLp' hm
    have hy : MemLp (fun ω ↦ (polyspectralMeanEst T X g ω).im) 2 P :=
      Complex.imCLM.comp_memLp' hm
    let m := ∫ ω', polyspectralMeanEst T X g ω' ∂P
    let ν := polyspectralMean X P g
    have hint_re : ∫ ω, ((polyspectralMeanEst T X g ω).re - m.re) ∂P = 0 := by
      rw [integral_sub (f := fun ω ↦ (polyspectralMeanEst T X g ω).re) (g := fun _ ↦ m.re)
        (hx.integrable one_le_two) (integrable_const _), integral_const]
      simp only [smul_eq_mul, probReal_univ, one_mul]
      exact sub_eq_zero.mpr (by
        simpa [Complex.reCLM_apply, m] using
          Complex.reCLM.integral_comp_comm (hm.integrable one_le_two))
    have hint_im : ∫ ω, ((polyspectralMeanEst T X g ω).im - m.im) ∂P = 0 := by
      rw [integral_sub (f := fun ω ↦ (polyspectralMeanEst T X g ω).im) (g := fun _ ↦ m.im)
        (hy.integrable one_le_two) (integrable_const _), integral_const]
      simp only [smul_eq_mul, probReal_univ, one_mul]
      exact sub_eq_zero.mpr (by
        simpa [Complex.imCLM_apply, m] using
          Complex.imCLM.integral_comp_comm (hm.integrable one_le_two))
    have hsplit_re (ω : Ω) :
        ((polyspectralMeanEst T X g ω).re - ν.re) ^ 2 =
          ((polyspectralMeanEst T X g ω).re - m.re) ^ 2 +
            2 * (m.re - ν.re) * ((polyspectralMeanEst T X g ω).re - m.re) + (m.re - ν.re) ^ 2 := by
      ring
    have hsplit_im (ω : Ω) :
        ((polyspectralMeanEst T X g ω).im - ν.im) ^ 2 =
          ((polyspectralMeanEst T X g ω).im - m.im) ^ 2 +
            2 * (m.im - ν.im) * ((polyspectralMeanEst T X g ω).im - m.im) + (m.im - ν.im) ^ 2 := by
      ring
    have hnorm_eq : (fun ω ↦ ‖polyspectralMeanEst T X g ω - ν‖ ^ 2) =
        fun ω ↦ (((polyspectralMeanEst T X g ω).re - m.re) ^ 2 +
            ((polyspectralMeanEst T X g ω).im - m.im) ^ 2) +
          (2 * (m.re - ν.re) * ((polyspectralMeanEst T X g ω).re - m.re) +
            2 * (m.im - ν.im) * ((polyspectralMeanEst T X g ω).im - m.im)) +
          ((m.re - ν.re) ^ 2 + (m.im - ν.im) ^ 2) := by
      ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      nlinarith [hsplit_re ω, hsplit_im ω]
    have hm_c : ∫ ω, ‖polyspectralMeanEst T X g ω - m‖ ^ 2 ∂P =
        ∫ ω, ((polyspectralMeanEst T X g ω).re - m.re) ^ 2 +
          ((polyspectralMeanEst T X g ω).im - m.im) ^ 2 ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by
        simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq])
    have hm_b : ‖m - ν‖ ^ 2 = (m.re - ν.re) ^ 2 + (m.im - ν.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [show (fun ω ↦ ‖polyspectralMeanEst T X g ω - polyspectralMean X P g‖ ^ 2) =
        fun ω ↦ ‖polyspectralMeanEst T X g ω - ν‖ ^ 2 from rfl, hnorm_eq,
      integral_add (f := fun ω ↦ (((polyspectralMeanEst T X g ω).re - m.re) ^ 2 +
            ((polyspectralMeanEst T X g ω).im - m.im) ^ 2) +
          (2 * (m.re - ν.re) * ((polyspectralMeanEst T X g ω).re - m.re) +
            2 * (m.im - ν.im) * ((polyspectralMeanEst T X g ω).im - m.im)))
        (g := fun _ ↦ (m.re - ν.re) ^ 2 + (m.im - ν.im) ^ 2)
        (((hx.sub (memLp_const _)).integrable_sq.add
          (hy.sub (memLp_const _)).integrable_sq).add
          ((((hx.integrable one_le_two).sub (integrable_const _)).const_mul _).add
            (((hy.integrable one_le_two).sub (integrable_const _)).const_mul _)))
        (integrable_const _),
      integral_add (f := fun ω ↦ ((polyspectralMeanEst T X g ω).re - m.re) ^ 2 +
            ((polyspectralMeanEst T X g ω).im - m.im) ^ 2)
        (g := fun ω ↦ 2 * (m.re - ν.re) * ((polyspectralMeanEst T X g ω).re - m.re) +
            2 * (m.im - ν.im) * ((polyspectralMeanEst T X g ω).im - m.im))
        ((hx.sub (memLp_const _)).integrable_sq.add (hy.sub (memLp_const _)).integrable_sq)
        ((((hx.integrable one_le_two).sub (integrable_const _)).const_mul _).add
          (((hy.integrable one_le_two).sub (integrable_const _)).const_mul _)),
      integral_add (f := fun ω ↦ 2 * (m.re - ν.re) * ((polyspectralMeanEst T X g ω).re - m.re))
        (g := fun ω ↦ 2 * (m.im - ν.im) * ((polyspectralMeanEst T X g ω).im - m.im))
        (((hx.integrable one_le_two).sub (integrable_const _)).const_mul _)
        (((hy.integrable one_le_two).sub (integrable_const _)).const_mul _),
      integral_const_mul, integral_const_mul, hint_re, hint_im, mul_zero, mul_zero, add_zero,
      add_zero, integral_const, smul_eq_mul, probReal_univ, one_mul, ← hm_c, ← hm_b]
    change (T : ℝ) * (∫ ω, ‖polyspectralMeanEst T X g ω - m‖ ^ 2 ∂P + ‖m - ν‖ ^ 2) =
      (T : ℝ) * ∫ ω, ‖polyspectralMeanEst T X g ω - m‖ ^ 2 ∂P + (T : ℝ) * ‖m - ν‖ ^ 2
    ring
  exact ⟨by simpa only [add_zero] using (hvar.add hbias_re_lim).congr fun T ↦ (heq_re T).symm,
    by simpa only [add_zero] using (hvar_c.add hbias_lim).congr fun T ↦ (heq_c T).symm⟩

end VarianceAndMSE

end Papers.arxiv_2410_15187

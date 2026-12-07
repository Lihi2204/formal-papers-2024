module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Albrecht, Sebastian Reich, "Parameter
   estimation for partially observed second-order diffusion processes", arXiv:2406.14738 (v2),
   https://arxiv.org/abs/2406.14738. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.FiniteDimConvergence
public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import Papers.arxiv_2406_14738.InnovationsCovariance
public import Papers.arxiv_2406_14738.StandardSGDBias

import Mathlib.MeasureTheory.Function.Floor
import PaperLib.Probability.SkorokhodSpace.Convergence
import PaperLib.Probability.SkorokhodSpace.Cylindrical

/-!
# Brownian Motion Limit, General-Drift Carryover, and Shifted SGD Decomposition

This module formalizes the Brownian motion limit of $Z_t$ in the Skorokhod space
$D([0, \infty), \mathbb{R})$ (via almost-sure locally uniform convergence, $J_1$ weak convergence
`TendstoInDistribution`, finite-dimensional convergence `TendstoInFiniteDimDist`, and $O(\tau)$
$L^2$ bounds), the general-drift ($\theta_\ast \in \mathbb{R}$) variance carryover for
$\tilde\Xi_n$, the drift-plus-noise decomposition and $O(\tau^3)$ second-moment remainder bound of
the shifted discrete-time SGD update, and a concrete nonzero-drift Ornstein–Uhlenbeck witness on
`stdWienerInfinitePi` from Section 2 of Jan Albrecht and Sebastian Reich, *Parameter estimation
for partially observed second-order diffusion processes* (`arXiv:2406.14738v2`). All results
are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_14738.isCadlag_rescaledInnovPartialSum`,
  `Papers.arxiv_2406_14738.rescaledInnovPartialSumPath`,
  `Papers.arxiv_2406_14738.brownianCenteredPath`,
  `Papers.arxiv_2406_14738.IsLinearOU.tendstoLocallyUniformly_rescaledInnovPartialSum`,
  `Papers.arxiv_2406_14738.IsLinearOU.ae_tendsto_skorokhod_rescaledInnovPartialSum`,
  `Papers.arxiv_2406_14738.IsLinearOU.tendstoInDistribution_rescaledInnovPartialSum_skorokhod`,
  `Papers.arxiv_2406_14738.IsLinearOU.tendstoInFiniteDimDist_rescaledInnovPartialSum`,
  `Papers.arxiv_2406_14738.IsLinearOU.variance_rescaledInnovPartialSum`,
  `Papers.arxiv_2406_14738.IsLinearOU.integral_sq_rescaledInnovPartialSum_sub_brownian_le`,
  `Papers.arxiv_2406_14738.IsLinearOU.tendsto_rescaledInnovPartialSum_L2`,
  `Papers.arxiv_2406_14738.IsLinearOU.tendsto_rescaledInnovPartialSum_evalFinset_L2`.
* `Papers.arxiv_2406_14738.IsLinearOU.integral_sq_xiTilde_sub_zeroDrift_le`,
  `Papers.arxiv_2406_14738.IsLinearOU.tendsto_variance_xiTilde_general_drift`.
* `Papers.arxiv_2406_14738.shiftedSGDOUDriftRem`,
  `Papers.arxiv_2406_14738.IsLinearOU.shiftedSGDStepOU_eq_drift_add_noise`,
  `Papers.arxiv_2406_14738.IsLinearOU.integral_sq_shiftedSGDOUDriftRem_le`,
  `Papers.arxiv_2406_14738.IsLinearOU.integral_sq_shiftedSGDOUDriftRem_cube_le`,
  `Papers.arxiv_2406_14738.IsLinearOU.integral_sq_velCenteredApprox_shift_sub_le`.
* `Papers.arxiv_2406_14738.exists_wiener_ouProcess_general_drift_witness`.

## Source correspondence

* `draft_v1.tex`, Section 2:
  * Line 245 (general-drift $\theta_\ast \ne 0$ variance carryover):
    `IsLinearOU.integral_sq_xiTilde_sub_zeroDrift_le`,
    `IsLinearOU.tendsto_variance_xiTilde_general_drift`.
  * Eq. (30) (lines 255–262):
    `IsLinearOU.tendstoLocallyUniformly_rescaledInnovPartialSum`,
    `IsLinearOU.ae_tendsto_skorokhod_rescaledInnovPartialSum`,
    `IsLinearOU.tendstoInDistribution_rescaledInnovPartialSum_skorokhod`,
    `IsLinearOU.tendstoInFiniteDimDist_rescaledInnovPartialSum`,
    `IsLinearOU.variance_rescaledInnovPartialSum`,
    `IsLinearOU.integral_sq_rescaledInnovPartialSum_sub_brownian_le`,
    `IsLinearOU.tendsto_rescaledInnovPartialSum_L2`,
    `IsLinearOU.tendsto_rescaledInnovPartialSum_evalFinset_L2`.
  * Eq. (31) (lines 264–270): `shiftedSGDOUDriftRem`,
    `IsLinearOU.shiftedSGDStepOU_eq_drift_add_noise`,
    `IsLinearOU.integral_sq_shiftedSGDOUDriftRem_le`,
    `IsLinearOU.integral_sq_shiftedSGDOUDriftRem_cube_le`,
    `IsLinearOU.integral_sq_velCenteredApprox_shift_sub_le`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace BigOperators Real

namespace Papers.arxiv_2406_14738

/-! ### Part 1: Brownian motion limit of the rescaled partial-sum process $Z_t$ -/

section BrownianLimitProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma rescaledInnovPartialSum_eq_telescoping_of_continuous {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hBc : Continuous (B · ω)) {σ τ t : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (ht : 0 ≤ t)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU 0 σ W X U) :
    rescaledInnovPartialSum (X · ω) σ τ t =
      (B (gridTime τ ⌊t / τ⌋) ω - B 0 ω) + (1 / τ) * (integratedBrownian
        (fun s ω' ↦ B (gridTime τ ⌊t / τ⌋ + s) ω' - B (gridTime τ ⌊t / τ⌋) ω') τ.toNNReal ω -
      integratedBrownian (fun s ω' ↦ B (gridTime τ 0 + s) ω' - B (gridTime τ 0) ω')
        τ.toNNReal ω) := by
  by_cases hτt : τ ≤ t
  · let M : ℤ := ⌊t / τ⌋
    have hM1 : 1 ≤ M := Int.le_floor.mpr (by rw [Int.cast_one, one_le_div hτ]; exact hτt)
    have hM0 : 0 ≤ M := by omega
    have hWc : Continuous (W · ω) := by
      simpa only [show (W · ω) = fun r ↦ B r.toNNReal ω from funext fun r ↦ hW r ω] using
        continuous_toNNReal_comp hBc
    rw [rescaledInnovPartialSum_def]; split_ifs with hlt
    · exact absurd hlt (not_lt.mpr hτt)
    have hterm (k : ℤ) : Real.sqrt τ * xiTilde (X · ω) σ τ k =
        (1 / Real.sqrt σ) * (velHalfApprox (X · ω) τ k - velHalfApprox (X · ω) τ (k - 1)) := by
      rw [xiTilde_def, Real.sqrt_mul hσ.le]
      have := (Real.sqrt_pos.mpr hσ).ne'; have := (Real.sqrt_pos.mpr hτ).ne'; field_simp
    simp_rw [hterm, ← Finset.mul_sum]; let m : ℕ := M.toNat
    have hmM : (m : ℤ) = M := Int.toNat_of_nonneg hM0
    have hIcc : Finset.Icc (1 : ℤ) M = (Finset.range m).image (fun j : ℕ ↦ (j : ℤ) + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun _ ↦ ⟨(x - 1).toNat, by omega, by omega⟩, fun ⟨_, _, h⟩ ↦ by subst h; omega⟩
    have htele : ∑ k ∈ Finset.Icc (1 : ℤ) M,
        (velHalfApprox (X · ω) τ k - velHalfApprox (X · ω) τ (k - 1)) =
        velHalfApprox (X · ω) τ M - velHalfApprox (X · ω) τ 0 := by
      rw [hIcc, Finset.sum_image fun _ _ _ _ h ↦ Int.natCast_inj.mp (add_right_cancel h)]
      simp_rw [add_sub_cancel_right]
      simpa [hmM] using Finset.sum_range_sub (fun j : ℕ ↦ velHalfApprox (X · ω) τ (j : ℤ)) m
    have hcongr (k : ℤ) : (∫ s in sampleTime τ k..sampleTime τ (k + 1),
        (W s ω - W (sampleTime τ k) ω)) = ∫ s in sampleTime τ k..sampleTime τ (k + 1),
          (B s.toNNReal ω - B (sampleTime τ k).toNNReal ω) :=
      intervalIntegral.integral_congr fun _ _ ↦ by rw [hW, hW]
    rw [htele, hOU.velHalfApprox_eq (ω := ω) hWc hτ hM0,
      hOU.velHalfApprox_eq (ω := ω) hWc hτ le_rfl,
      hOU.zero_drift_vel le_rfl (sampleTime_nonneg hτ.le hM0) ω, hcongr M, hcongr 0,
      intervalIntegral_sub_eq_integratedBrownian_shift B hτ.le hM0 ω,
      intervalIntegral_sub_eq_integratedBrownian_shift B hτ.le le_rfl ω, sampleTime_zero,
      show W (sampleTime τ M) ω = B (gridTime τ M) ω from by rw [hW, gridTime_def],
      show W 0 ω = B 0 ω from by rw [hW, Real.toNNReal_zero]]
    dsimp only [M]; have := (Real.sqrt_pos.mpr hσ).ne'; field_simp; ring
  · have hlt : t < τ := lt_of_not_ge hτt
    have hfl : ⌊t / τ⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht hτ.le, (div_lt_one hτ).mpr hlt⟩
    rw [rescaledInnovPartialSum_def]
    simp only [hlt, ↓reduceIte, hfl, gridTime_zero]
    ring

private lemma rescaledInnovPartialSum_ae_eq_telescoping {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ t : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hτt : τ ≤ t)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU 0 σ W X U) :
    (fun ω ↦ rescaledInnovPartialSum (X · ω) σ τ t) =ᵐ[P] fun ω ↦
      (B (gridTime τ ⌊t / τ⌋) ω - B 0 ω) + (1 / τ) * (integratedBrownian
        (fun s ω' ↦ B (gridTime τ ⌊t / τ⌋ + s) ω' - B (gridTime τ ⌊t / τ⌋) ω') τ.toNNReal ω -
      integratedBrownian (fun s ω' ↦ B (gridTime τ 0 + s) ω' - B (gridTime τ 0) ω')
        τ.toNNReal ω) := by
  filter_upwards [hB.cont] with ω hBc
  exact rescaledInnovPartialSum_eq_telescoping_of_continuous hBc hσ hτ (hτ.le.trans hτt) hW hOU

private lemma integral_sub_mul_ib_eq_zero {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {t₀ t₁ t₂ : ℝ≥0} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) :
    ∫ ω, (B t₂ ω - B t₁ ω) * integratedBrownian B t₀ ω ∂P = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [integral_mul_integratedBrownian_eq hB t₀ (memLp_eval_sub hB t₂ t₁)
      (g := fun _ ↦ 0) fun u hu ↦ ?_, intervalIntegral.integral_zero]
  rw [uIcc_of_le (NNReal.coe_nonneg t₀)] at hu
  have hule : u.toNNReal ≤ t₀ := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1]; exact hu.2
  rw [show (fun ω ↦ (B t₂ ω - B t₁ ω) * B u.toNNReal ω) =
      fun ω ↦ B t₂ ω * B u.toNNReal ω - B t₁ ω * B u.toNNReal ω by ext ω; ring,
    MeasureTheory.integral_sub (f := fun ω ↦ B t₂ ω * B u.toNNReal ω)
      (g := fun ω ↦ B t₁ ω * B u.toNNReal ω)
      ((memLp2_eval hB t₂).integrable_mul (memLp2_eval hB _))
      ((memLp2_eval hB t₁).integrable_mul (memLp2_eval hB _)),
    integral_brownian_mul hB t₂ _, integral_brownian_mul hB t₁ _,
    min_eq_right (NNReal.coe_le_coe.mpr ((hule.trans h01).trans h12)),
    min_eq_right (NNReal.coe_le_coe.mpr (hule.trans h01)), sub_self]

private lemma integral_sq_inv_tau_ib_shift {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (t₀ : ℝ≥0) {τ : ℝ} (hτ : 0 < τ) :
    ∫ ω, ((1 / τ) * integratedBrownian (fun s ω' ↦ B (t₀ + s) ω' - B t₀ ω')
      τ.toNNReal ω) ^ 2 ∂P = τ / 3 := by
  rw [integral_sq_const_mul_ib_shift hB t₀ hτ.le]; have := hτ.ne'; field_simp

/-- Exact finite-$\tau$ mean and variance of $Z_t$: for $0 < \tau \le t$, $\mathbb{E}[Z_t] = 0$
and $\mathrm{Var}(Z_t) = \tau(\lfloor t/\tau\rfloor - 1/3)$. -/
theorem IsLinearOU.variance_rescaledInnovPartialSum {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ τ t : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hτt : τ ≤ t)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU 0 σ W X U) :
    P[fun ω ↦ rescaledInnovPartialSum (X · ω) σ τ t] = 0 ∧
      Var[fun ω ↦ rescaledInnovPartialSum (X · ω) σ τ t; P] = τ * ((⌊t / τ⌋ : ℝ) - 1 / 3) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure; let M : ℤ := ⌊t / τ⌋
  have hM1 : 1 ≤ M := Int.le_floor.mpr (by rw [Int.cast_one, one_le_div hτ]; exact hτt)
  have hM0 : 0 ≤ M := by omega
  let tM := gridTime τ M; let t1 := gridTime τ 1; let τnn := τ.toNNReal
  let BsM : ℝ≥0 → Ω → ℝ := fun s ω ↦ B (tM + s) ω - B tM ω
  let Bs0 : ℝ≥0 → Ω → ℝ := fun s ω ↦ B (gridTime τ 0 + s) ω - B (gridTime τ 0) ω
  let A : Ω → ℝ := fun ω ↦ B tM ω - B 0 ω
  let C : Ω → ℝ := fun ω ↦ (1 / τ) * integratedBrownian BsM τnn ω
  let D : Ω → ℝ := fun ω ↦ (1 / τ) * integratedBrownian Bs0 τnn ω
  have hae : (fun ω ↦ rescaledInnovPartialSum (X · ω) σ τ t) =ᵐ[P]
      fun ω ↦ A ω + (C ω - D ω) := by
    filter_upwards [rescaledInnovPartialSum_ae_eq_telescoping hB hσ hτ hτt hW hOU] with ω hω
    rw [hω]; dsimp only [A, C, D, tM, BsM, Bs0, τnn, M]; ring
  have hAm : MemLp A 2 P := memLp_eval_sub hB tM 0
  have hCm : MemLp C 2 P := ((hB.shift tM).memLp_integratedBrownian τnn).const_mul (1 / τ)
  have hDm : MemLp D 2 P := ((hB.shift (gridTime τ 0)).memLp_integratedBrownian τnn).const_mul _
  have hmean : P[fun ω ↦ rescaledInnovPartialSum (X · ω) σ τ t] = 0 := by
    have hA0 : P[A] = 0 := by
      dsimp only [A]; rw [MeasureTheory.integral_sub (hB.toIsPreBrownianReal.integrable_eval tM)
        (hB.toIsPreBrownianReal.integrable_eval 0), hB.toIsPreBrownianReal.integral_eval,
        hB.toIsPreBrownianReal.integral_eval, sub_self]
    have hC0 : P[C] = 0 := by
      dsimp only [C]; rw [integral_const_mul, (hB.shift tM).integral_integratedBrownian, mul_zero]
    have hD0 : P[D] = 0 := by
      dsimp only [D]; rw [integral_const_mul, (hB.shift _).integral_integratedBrownian, mul_zero]
    rw [integral_congr_ae hae, MeasureTheory.integral_add (f := A) (g := fun ω ↦ C ω - D ω)
        (hAm.integrable one_le_two) ((hCm.sub hDm).integrable one_le_two),
      MeasureTheory.integral_sub (f := C) (g := D)
        (hCm.integrable one_le_two) (hDm.integrable one_le_two), hA0, hC0, hD0]; ring
  refine ⟨hmean, ?_⟩
  rw [variance_eq_integral ((hAm.add (hCm.sub hDm)).ae_eq hae.symm).aemeasurable, hmean]
  simp only [sub_zero]
  have hDae : D =ᵐ[P] fun ω ↦ (1 / τ) * integratedBrownian B t1 ω := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0
    have h1 : (t1 : ℝ) = (τnn : ℝ) := by
      simp [t1, τnn, coe_gridTime hτ.le zero_le_one, Real.coe_toNNReal _ hτ.le]
    simp only [D, Bs0, integratedBrownian_apply, h1, gridTime_zero, zero_add, hB0, sub_zero]
  have ht1M : t1 ≤ tM := by
    rw [← NNReal.coe_le_coe, coe_gridTime hτ.le zero_le_one, coe_gridTime hτ.le hM0]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM1) hτ.le
  have hAC : ∫ ω, A ω * C ω ∂P = 0 := by
    rw [show (fun ω ↦ A ω * C ω) = fun ω ↦ (1 / τ) * (A ω * integratedBrownian BsM τnn ω) by
          ext ω; dsimp only [C]; ring,
      integral_const_mul, integral_mul_integratedBrownian_shift_eq_zero hB tM τnn hAm fun u ↦
        ((hB.toIsPreBrownianReal.indepFun_shift tM).symm.comp
          ((measurable_pi_apply (⟨tM, le_rfl⟩ : Iic tM)).sub
            (measurable_pi_apply (⟨0, (zero_le : (0 : ℝ≥0) ≤ tM)⟩ : Iic tM)))
          (measurable_pi_apply u)).congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ rfl),
      mul_zero]
  have hDC : ∫ ω, D ω * C ω ∂P = 0 := by
    have hc : (fun ω ↦ D ω * C ω) =ᵐ[P] fun ω ↦
        (1 / τ) ^ 2 * (integratedBrownian B t1 ω * integratedBrownian BsM τnn ω) := by
      filter_upwards [hDae] with ω hω; dsimp only [C]; rw [hω]; ring
    rw [integral_congr_ae hc, integral_const_mul,
      integral_mul_integratedBrownian_eq (hB.shift tM) τnn (hB.memLp_integratedBrownian t1)
        (g := fun _ ↦ 0) fun u _ ↦ by
        simp_rw [mul_comm (integratedBrownian B t1 _) _]
        exact integral_sub_mul_ib_eq_zero hB ht1M le_self_add,
      intervalIntegral.integral_zero, mul_zero]
  have hAD : ∫ ω, A ω * D ω ∂P = τ / 2 := by
    have hc : (fun ω ↦ A ω * D ω) =ᵐ[P] fun ω ↦
        (1 / τ) * (B t1 ω * integratedBrownian B t1 ω) +
          (1 / τ) * ((B tM ω - B t1 ω) * integratedBrownian B t1 ω) := by
      filter_upwards [hDae, hB.eval_zero_ae_eq_zero] with ω hω hB0
      dsimp only [A]; rw [hω, hB0, sub_zero]; ring
    rw [integral_congr_ae hc, MeasureTheory.integral_add
        (f := fun ω ↦ (1 / τ) * (B t1 ω * integratedBrownian B t1 ω))
        (g := fun ω ↦ (1 / τ) * ((B tM ω - B t1 ω) * integratedBrownian B t1 ω))
        (((memLp2_eval hB t1).integrable_mul (hB.memLp_integratedBrownian t1)).const_mul _)
        (((memLp_eval_sub hB tM t1).integrable_mul (hB.memLp_integratedBrownian t1)).const_mul _),
      integral_const_mul, integral_const_mul, integral_mul_integratedBrownian hB t1,
      integral_sub_mul_ib_eq_zero hB le_rfl ht1M, coe_gridTime hτ.le zero_le_one]
    have := hτ.ne'; push_cast; field_simp; ring
  have hACD : ∫ ω, A ω * (C ω - D ω) ∂P = -(τ / 2) := by
    rw [show (fun ω ↦ A ω * (C ω - D ω)) = fun ω ↦ A ω * C ω - A ω * D ω by ext ω; ring,
      MeasureTheory.integral_sub (f := fun ω ↦ A ω * C ω) (g := fun ω ↦ A ω * D ω)
        (hAm.integrable_mul hCm) (hAm.integrable_mul hDm), hAC, hAD, zero_sub]
  have hAsq : ∫ ω, (A ω) ^ 2 ∂P = (M : ℝ) * τ := by
    have h := hB.toIsPreBrownianReal.integral_sub_sq (zero_le : (0 : ℝ≥0) ≤ tM)
    rw [coe_gridTime hτ.le hM0] at h; simpa [A] using h
  have hCD : ∫ ω, C ω * D ω ∂P = 0 := by simpa only [mul_comm] using hDC
  rw [integral_congr_ae (by filter_upwards [hae] with ω hω; rw [hω])]
  change ∫ ω, (A ω + (C - D) ω) ^ 2 ∂P = _; rw [integral_add_sq hAm (hCm.sub hDm)]
  change (∫ ω, (A ω) ^ 2 ∂P) + 2 * (∫ ω, A ω * (C ω - D ω) ∂P) + (∫ ω, (C ω - D ω) ^ 2 ∂P) = _
  rw [integral_sub_sq hCm hDm, hAsq, integral_sq_inv_tau_ib_shift hB tM hτ,
    integral_sq_inv_tau_ib_shift hB (gridTime τ 0) hτ, hACD, hCD]; dsimp only [M]; ring

private lemma memLp_and_integral_sq_rescaledInnovPartialSum_sub_brownian_le {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {σ τ t : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hτt : τ ≤ t) {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) :
    MemLp (fun ω ↦ rescaledInnovPartialSum (X · ω) σ τ t - (B t.toNNReal ω - B 0 ω)) 2 P ∧
      ∫ ω, (rescaledInnovPartialSum (X · ω) σ τ t - (B t.toNNReal ω - B 0 ω)) ^ 2 ∂P ≤
        (14 / 3 : ℝ) * τ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure; let M : ℤ := ⌊t / τ⌋
  have hM0 : 0 ≤ M := Int.floor_nonneg.mpr (div_nonneg (hτ.le.trans hτt) hτ.le)
  let tM := gridTime τ M; let τnn := τ.toNNReal
  let C : Ω → ℝ :=
    fun ω ↦ (1 / τ) * integratedBrownian (fun s ω' ↦ B (tM + s) ω' - B tM ω') τnn ω
  let D : Ω → ℝ := fun ω ↦ (1 / τ) *
    integratedBrownian (fun s ω' ↦ B (gridTime τ 0 + s) ω' - B (gridTime τ 0) ω') τnn ω
  let E : Ω → ℝ := fun ω ↦ B tM ω - B t.toNNReal ω
  have hCm : MemLp C 2 P := ((hB.shift tM).memLp_integratedBrownian τnn).const_mul (1 / τ)
  have hDm : MemLp D 2 P := ((hB.shift (gridTime τ 0)).memLp_integratedBrownian τnn).const_mul _
  have hEm : MemLp E 2 P := memLp_eval_sub hB tM t.toNNReal
  have hae : (fun ω ↦ rescaledInnovPartialSum (X · ω) σ τ t - (B t.toNNReal ω - B 0 ω)) =ᵐ[P]
      fun ω ↦ (C ω - D ω) + E ω := by
    filter_upwards [rescaledInnovPartialSum_ae_eq_telescoping hB hσ hτ hτt hW hOU] with ω hω
    rw [hω]; dsimp only [C, D, E, M]; ring
  refine ⟨((hCm.sub hDm).add hEm).ae_eq hae.symm, ?_⟩
  have hEsq : ∫ ω, (E ω) ^ 2 ∂P ≤ τ := by
    have htM : tM ≤ t.toNNReal := by
      rw [← NNReal.coe_le_coe, coe_gridTime hτ.le hM0, Real.coe_toNNReal _ (hτ.le.trans hτt)]
      exact (mul_le_mul_of_nonneg_right (Int.floor_le (t / τ)) hτ.le).trans
        (by rw [div_mul_cancel₀ _ hτ.ne'])
    have h1 := (mul_lt_mul_iff_left₀ hτ).mpr (Int.sub_one_lt_floor (t / τ))
    rw [sub_mul, div_mul_cancel₀ _ hτ.ne', one_mul] at h1
    rw [show (fun ω ↦ (E ω) ^ 2) = fun ω ↦ (B t.toNNReal ω - B tM ω) ^ 2 by
          ext ω; dsimp only [E]; ring, hB.toIsPreBrownianReal.integral_sub_sq htM,
      coe_gridTime hτ.le hM0, Real.coe_toNNReal _ (hτ.le.trans hτt)]; linarith
  have hCD : ∫ ω, (C ω - D ω) ^ 2 ∂P ≤ 2 * (τ / 3) + 2 * (τ / 3) := by
    have h1 := integral_add_two_sq_le hCm hDm.neg
    simp only [Pi.neg_apply, neg_sq, ← sub_eq_add_neg] at h1
    linarith [h1, integral_sq_inv_tau_ib_shift hB tM hτ,
      integral_sq_inv_tau_ib_shift hB (gridTime τ 0) hτ]
  rw [integral_congr_ae (by filter_upwards [hae] with ω hω; rw [hω])]
  have hb := integral_add_two_sq_le (hCm.sub hDm) hEm; simp only [Pi.sub_apply] at hb; linarith

/-- Quantitative $O(\tau)$ $L^2$ approximation bound for the rescaled partial-sum process $Z_t$:
for $0 < \tau \le t$, $\mathbb{E}[(Z_t - (B_t - B_0))^2] \le \frac{14}{3}\tau$. -/
theorem IsLinearOU.integral_sq_rescaledInnovPartialSum_sub_brownian_le {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {σ τ t : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hτt : τ ≤ t) {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) :
    ∫ ω, (rescaledInnovPartialSum (X · ω) σ τ t - (B t.toNNReal ω - B 0 ω)) ^ 2 ∂P ≤
      (14 / 3 : ℝ) * τ :=
  (memLp_and_integral_sq_rescaledInnovPartialSum_sub_brownian_le hB hσ hτ hτt hW hOU).2

/-- $L^2$ convergence of the rescaled partial-sum process $Z_t \to B_t - B_0$ as $\tau \to 0^+$
for every fixed $t > 0$. -/
theorem IsLinearOU.tendsto_rescaledInnovPartialSum_L2 {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU 0 σ W X U) :
    Tendsto (fun τ : ℝ ↦
        ∫ ω, (rescaledInnovPartialSum (X · ω) σ τ t - (B t.toNNReal ω - B 0 ω)) ^ 2 ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (((continuous_const (y := (14 / 3 : ℝ))).mul continuous_id).tendsto
      (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with τ _; exact integral_nonneg fun _ ↦ sq_nonneg _)
    ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ht] with τ hτ hτt
  exact hOU.integral_sq_rescaledInnovPartialSum_sub_brownian_le hB hσ hτ hτt.2.le hW

/-- Simultaneous finite-dimensional $L^2$ convergence of the rescaled partial-sum process $Z_t$
to $B_t - B_0$ as $\tau \to 0^+$ across any finite set of positive times. -/
theorem IsLinearOU.tendsto_rescaledInnovPartialSum_evalFinset_L2 {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {σ : ℝ} (hσ : 0 < σ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {J : Finset ℝ} (hJ : ∀ t ∈ J, 0 < t) :
    Tendsto (fun τ : ℝ ↦ ∫ ω, ∑ t ∈ J,
        (rescaledInnovPartialSum (X · ω) σ τ t - (B t.toNNReal ω - B 0 ω)) ^ 2 ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · simp
  have hev : (fun τ : ℝ ↦ ∫ ω, ∑ t ∈ J,
        (rescaledInnovPartialSum (X · ω) σ τ t - (B t.toNNReal ω - B 0 ω)) ^ 2 ∂P) =ᶠ[𝓝[>] 0]
      fun τ : ℝ ↦ ∑ t ∈ J, ∫ ω,
        (rescaledInnovPartialSum (X · ω) σ τ t - (B t.toNNReal ω - B 0 ω)) ^ 2 ∂P := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (hJ _ (J.min'_mem hJne))] with τ hτ hτ0
    exact integral_finsetSum J fun t ht ↦
      (memLp_and_integral_sq_rescaledInnovPartialSum_sub_brownian_le hB hσ hτ
        (hτ0.2.le.trans (Finset.min'_le J t ht)) hW hOU).1.integrable_sq
  rw [tendsto_congr' hev]; clear hev hJne
  induction J using Finset.induction_on with
  | empty => simp
  | insert t s hts ih =>
    simp only [Finset.sum_insert hts]
    simpa only [zero_add] using (hOU.tendsto_rescaledInnovPartialSum_L2 hB hσ
      (hJ t (Finset.mem_insert_self t s)) hW).add
      (ih fun u hu ↦ hJ u (Finset.mem_insert_of_mem hu))

private noncomputable def rescaledInnovPartialSumSeq (X : ℝ → ℝ) (σ τ : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), Real.sqrt τ * xiTilde X σ τ k

/-- For any path $X : \mathbb{R} \to \mathbb{R}$ and step size $\tau > 0$, the rescaled partial-sum
trajectory $t \mapsto Z_t$ on $[0, \infty)$ is càdlàg and hence belongs to
`ProbabilityTheory.SkorokhodSpace ℝ` ($D([0, \infty), \mathbb{R})$). -/
theorem isCadlag_rescaledInnovPartialSum (X : ℝ → ℝ) (σ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IsCadlag (fun t : ℝ≥0 ↦ rescaledInnovPartialSum X σ τ t) := by
  have heq : (fun t : ℝ≥0 ↦ rescaledInnovPartialSum X σ τ t) =
      fun t : ℝ≥0 ↦ rescaledInnovPartialSumSeq X σ τ ⌊(1 / τ) * (t : ℝ)⌋₊ := by
    ext t
    rw [rescaledInnovPartialSum_def]
    by_cases hlt : (t : ℝ) < τ
    · have h0 : ⌊τ⁻¹ * (t : ℝ)⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr (by rw [← one_div, one_div_mul_eq_div, div_lt_one hτ]; exact hlt)
      simp [hlt, h0, rescaledInnovPartialSumSeq]
    · have hfl : ⌊(t : ℝ) / τ⌋ = (⌊(1 / τ) * (t : ℝ)⌋₊ : ℤ) := by
        rw [Int.floor_eq_iff, one_div_mul_eq_div]
        have hn : 0 ≤ (t : ℝ) / τ := div_nonneg t.coe_nonneg hτ.le
        push_cast
        exact ⟨Nat.floor_le hn, Nat.lt_floor_add_one _⟩
      simp [hlt, rescaledInnovPartialSumSeq, hfl]
  rw [heq]
  exact isCadlag_floor_mul (rescaledInnovPartialSumSeq X σ τ) (one_div_nonneg.mpr hτ.le)

/-- The rescaled partial-sum process $Z$ viewed as a càdlàg path in the half-line Skorokhod space
$D([0, \infty), \mathbb{R})$ (defined as the zero path when $\tau \le 0$). -/
noncomputable def rescaledInnovPartialSumPath (X : ℝ → ℝ) (σ τ : ℝ) :
    ProbabilityTheory.SkorokhodSpace ℝ :=
  if hτ : 0 < τ then
    ⟨fun t : ℝ≥0 ↦ rescaledInnovPartialSum X σ τ t,
      isCadlag_rescaledInnovPartialSum X σ hτ⟩
  else 0

@[simp] theorem rescaledInnovPartialSumPath_apply {X : ℝ → ℝ} {σ τ : ℝ} (hτ : 0 < τ)
    (t : ℝ≥0) :
    rescaledInnovPartialSumPath X σ τ t = rescaledInnovPartialSum X σ τ t := by
  simp [rescaledInnovPartialSumPath, hτ]

/-- Centered Brownian motion sample path $t \mapsto B_t(\omega) - B_0(\omega)$ as an element of
$D([0, \infty), \mathbb{R})$ (defaulting to the zero path off the continuity event). -/
noncomputable def brownianCenteredPath (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ProbabilityTheory.SkorokhodSpace ℝ := by
  classical
  exact if hBc : Continuous (B · ω) then
    ProbabilityTheory.SkorokhodSpace.ofContinuous
      ⟨fun t ↦ B t ω - B 0 ω, hBc.sub continuous_const⟩
  else 0

@[simp] theorem brownianCenteredPath_apply_of_continuous {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hBc : Continuous (B · ω)) (t : ℝ≥0) :
    brownianCenteredPath B ω t = B t ω - B 0 ω := by
  simp [brownianCenteredPath, hBc]

private lemma aemeasurable_rescaledInnovPartialSumPath {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX_meas : ∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) P)
    (σ τ : ℝ) :
    AEMeasurable (fun ω ↦ rescaledInnovPartialSumPath (X · ω) σ τ) P := by
  by_cases hτ : 0 < τ
  · let step (g : ℕ → ℝ) (r : ℝ) : ℝ := g ⌊r / τ⌋₊
    let Φ (g : ℕ → ℝ) : ProbabilityTheory.SkorokhodSpace ℝ :=
      rescaledInnovPartialSumPath (step g) σ τ
    have hΦ_eq (ω : Ω) :
        rescaledInnovPartialSumPath (X · ω) σ τ = Φ (fun k ↦ X (sampleTime τ (k : ℤ)) ω) := by
      ext t
      rw [rescaledInnovPartialSumPath_apply hτ,
        show Φ (fun k ↦ X (sampleTime τ (k : ℤ)) ω) t =
          rescaledInnovPartialSum (step fun k ↦ X (sampleTime τ (k : ℤ)) ω) σ τ t from
          rescaledInnovPartialSumPath_apply hτ t,
        rescaledInnovPartialSum_def, rescaledInnovPartialSum_def]
      split_ifs with hlt
      · rfl
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hm (m : ℤ) (hm0 : 0 ≤ m) :
            step (fun j ↦ X (sampleTime τ (j : ℤ)) ω) (sampleTime τ m) = X (sampleTime τ m) ω := by
          have hm_cast : (m : ℝ) = (m.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hm0).symm
          have hm_eq : ⌊sampleTime τ m / τ⌋₊ = m.toNat := by
            rw [sampleTime_def, mul_div_cancel_right₀ _ hτ.ne', hm_cast, Nat.floor_natCast]
          dsimp only [step]
          rw [hm_eq]; simp only [sampleTime_def, Int.cast_natCast, hm_cast]
        simp only [xiTilde_def, velHalfApprox_def, smul_eq_mul, sub_add_cancel,
          hm (k + 1) (by omega), hm k (by omega), hm (k - 1) (by omega)]
    have hΦ_meas : Measurable Φ := by
      rw [measurable_iff_comap_le,
        show ProbabilityTheory.SkorokhodSpace.instMeasurableSpace =
          ProbabilityTheory.SkorokhodSpace.cylindricalMeasurableSpace from
          ProbabilityTheory.SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
        ProbabilityTheory.SkorokhodSpace.cylindricalMeasurableSpace_def,
        MeasurableSpace.comap_iSup, iSup_le_iff]
      intro t
      rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
      change Measurable (fun g : ℕ → ℝ ↦ Φ g t)
      simp_rw [Φ, rescaledInnovPartialSumPath_apply hτ, rescaledInnovPartialSum_def]
      by_cases ht : (t : ℝ) < τ
      · simp only [ht, ↓reduceIte, measurable_const]
      · simp only [ht, ↓reduceIte]
        refine Finset.measurable_sum _ fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        simp only [xiTilde_def, velHalfApprox_def, smul_eq_mul, sub_add_cancel]
        have hm (m : ℤ) (hm0 : 0 ≤ m) : Measurable (fun g : ℕ → ℝ ↦ step g (sampleTime τ m)) := by
          have hm_cast : (m : ℝ) = (m.toNat : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hm0).symm
          have hm_eq : ⌊sampleTime τ m / τ⌋₊ = m.toNat := by
            rw [sampleTime_def, mul_div_cancel_right₀ _ hτ.ne', hm_cast, Nat.floor_natCast]
          have hstep : ∀ g : ℕ → ℝ, step g (sampleTime τ m) = g m.toNat := fun g ↦ by
            dsimp only [step]; rw [hm_eq]
          simp_rw [hstep]
          exact measurable_pi_apply m.toNat
        exact (((hm (k + 1) (by omega)).sub (hm k (by omega))).const_mul _ |>.sub
          (((hm k (by omega)).sub (hm (k - 1) (by omega))).const_mul _)).const_mul _ |>.const_mul _
    let G : Ω → ℕ → ℝ := fun ω k ↦ X (sampleTime τ (k : ℤ)) ω
    have hG_meas (k : ℕ) : AEMeasurable (fun ω ↦ G ω k) P :=
      hX_meas (sampleTime τ (k : ℤ)) (sampleTime_nonneg hτ.le (Nat.cast_nonneg k))
    let G' : Ω → ℕ → ℝ := fun ω k ↦ (hG_meas k).mk (fun ω ↦ G ω k) ω
    have hG'_meas : Measurable G' :=
      measurable_pi_iff.mpr fun k ↦ (hG_meas k).measurable_mk
    have hG_ae : G =ᵐ[P] G' := by
      have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, G ω k = G' ω k := ae_all_iff.mpr fun k ↦ (hG_meas k).ae_eq_mk
      filter_upwards [hall] with ω hω
      exact funext hω
    exact (hΦ_meas.comp hG'_meas).aemeasurable.congr (by
      filter_upwards [hG_ae] with ω hω; dsimp only [Function.comp_apply]; rw [← hω, hΦ_eq])
  · simp only [rescaledInnovPartialSumPath, hτ, ↓reduceDIte]
    exact aemeasurable_const

/-- Pathwise locally uniform convergence on $[0, \infty)$ of $t \mapsto Z_t(\omega)$ to
$t \mapsto B_t(\omega) - B_0(\omega)$ as $\tau \to 0^+$ along every continuous Brownian sample
path $\omega$ (Eq. (30), `draft_v1.tex` lines 255–262). -/
theorem IsLinearOU.tendstoLocallyUniformly_rescaledInnovPartialSum {B : ℝ≥0 → Ω → ℝ}
    {σ : ℝ} (hσ : 0 < σ) {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU 0 σ W X U) {ω : Ω} (hBc : Continuous (B · ω)) :
    TendstoLocallyUniformly (fun τ t ↦ rescaledInnovPartialSumPath (X · ω) σ τ t)
      (brownianCenteredPath B ω) (𝓝[>] 0) := by
  rw [ProbabilityTheory.SkorokhodSpace.tendstoLocallyUniformly_iff_forall_Iic]
  intro T ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T + 1)).uniformContinuousOn_of_continuous
      (f := (B · ω)) hBc.continuousOn)
    (ε / 4) (by positivity)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (lt_min hδ one_pos)] with τ (hτ : 0 < τ) hτl
  have hτ_lt_δ : τ < δ := lt_of_lt_of_le hτl.2 (min_le_left _ _)
  have hτ_lt_1 : τ < 1 := lt_of_lt_of_le hτl.2 (min_le_right _ _)
  intro t ht
  rw [rescaledInnovPartialSumPath_apply hτ, brownianCenteredPath_apply_of_continuous hBc,
    rescaledInnovPartialSum_eq_telescoping_of_continuous hBc hσ hτ t.coe_nonneg hW hOU,
    Real.dist_eq]
  let M : ℤ := ⌊(t : ℝ) / τ⌋
  have hM0 : 0 ≤ M := Int.floor_nonneg.mpr (div_nonneg t.coe_nonneg hτ.le)
  let tM := gridTime τ M
  have htM_coe : (tM : ℝ) = (M : ℝ) * τ := coe_gridTime hτ.le hM0
  have htM_le_t : tM ≤ t := by
    rw [← NNReal.coe_le_coe, htM_coe]
    exact (mul_le_mul_of_nonneg_right (Int.floor_le ((t : ℝ) / τ)) hτ.le).trans_eq
      (div_mul_cancel₀ _ hτ.ne')
  have ht_sub_lt : (t : ℝ) - (tM : ℝ) < τ := by
    have h1 := (mul_lt_mul_iff_left₀ hτ).mpr (Int.sub_one_lt_floor ((t : ℝ) / τ))
    rw [sub_mul, div_mul_cancel₀ _ hτ.ne', one_mul, ← htM_coe] at h1
    linarith
  have ht_mem : t ∈ Icc (0 : ℝ≥0) (T + 1) := ⟨zero_le, ht.trans (le_add_right le_rfl)⟩
  have htM_mem : tM ∈ Icc (0 : ℝ≥0) (T + 1) := ⟨zero_le, htM_le_t.trans ht_mem.2⟩
  have hdist_tM : dist tM t < δ := by
    rw [NNReal.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr htM_le_t))]
    exact ht_sub_lt.trans hτ_lt_δ
  have hterm1 : |B tM ω - B t ω| < ε / 4 := by
    simpa only [Real.dist_eq] using hδ_prop tM htM_mem t ht_mem hdist_tM
  have hib_bound (t₀ : ℝ≥0) (ht₀ : t₀ ≤ T) :
      |(1 / τ) * integratedBrownian (fun s ω' ↦ B (t₀ + s) ω' - B t₀ ω') τ.toNNReal ω| ≤
        ε / 4 := by
    rw [integratedBrownian_apply, Real.coe_toNNReal τ hτ.le, abs_mul,
      abs_of_pos (one_div_pos.mpr hτ)]
    have hnorm_le :
        ∀ s ∈ uIoc (0 : ℝ) τ, ‖B (t₀ + s.toNNReal) ω - B t₀ ω‖ ≤ ε / 4 := by
      intro s hs
      rw [uIoc_of_le hτ.le] at hs
      have hs0 : 0 < s := hs.1
      have hsτ : s ≤ τ := hs.2
      have ht0_mem : t₀ ∈ Icc (0 : ℝ≥0) (T + 1) := ⟨zero_le, ht₀.trans (le_add_right le_rfl)⟩
      have hts_mem : t₀ + s.toNNReal ∈ Icc (0 : ℝ≥0) (T + 1) := by
        refine ⟨zero_le, ?_⟩
        rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one,
          Real.coe_toNNReal _ hs0.le]
        have : (t₀ : ℝ) ≤ T := ht₀
        linarith [hsτ, hτ_lt_1]
      have hdist_s : dist (t₀ + s.toNNReal) t₀ < δ := by
        rw [NNReal.dist_eq, NNReal.coe_add, Real.coe_toNNReal _ hs0.le, add_sub_cancel_left,
          abs_of_pos hs0]
        exact hsτ.trans_lt hτ_lt_δ
      rw [Real.norm_eq_abs]
      exact (hδ_prop (t₀ + s.toNNReal) hts_mem t₀ ht0_mem hdist_s).le
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hτ] at hint_le
    calc (1 / τ) * |∫ s in (0 : ℝ)..τ, (B (t₀ + s.toNNReal) ω - B t₀ ω)|
        ≤ (1 / τ) * ((ε / 4) * τ) := mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr hτ.le)
      _ = ε / 4 := by have := hτ.ne'; field_simp
  have hterm2 := hib_bound tM (htM_le_t.trans ht)
  have hterm3 := hib_bound (gridTime τ 0) (by rw [gridTime_zero]; exact zero_le)
  have hsplit : (B tM ω - B 0 ω) + (1 / τ) * (integratedBrownian
        (fun s ω' ↦ B (tM + s) ω' - B tM ω') τ.toNNReal ω -
      integratedBrownian (fun s ω' ↦ B (gridTime τ 0 + s) ω' - B (gridTime τ 0) ω')
        τ.toNNReal ω) - (B t ω - B 0 ω) =
      (B tM ω - B t ω) +
        (1 / τ) * integratedBrownian (fun s ω' ↦ B (tM + s) ω' - B tM ω') τ.toNNReal ω -
        (1 / τ) * integratedBrownian
          (fun s ω' ↦ B (gridTime τ 0 + s) ω' - B (gridTime τ 0) ω') τ.toNNReal ω := by ring
  dsimp only [tM, M] at hsplit hterm1 hterm2 ⊢
  rw [hsplit]
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_lt (by linarith)

/-- Almost-sure convergence of $Z$ to the centered Brownian path $t \mapsto B_t - B_0$ in the
Skorokhod $J_1$ topology on $D([0, \infty), \mathbb{R})$ as $\tau \to 0^+$ (Eq. (30),
`draft_v1.tex` lines 255–262). -/
theorem IsLinearOU.ae_tendsto_skorokhod_rescaledInnovPartialSum {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {σ : ℝ} (hσ : 0 < σ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU 0 σ W X U) :
    ∀ᵐ ω ∂P, Tendsto (fun τ : ℝ ↦ rescaledInnovPartialSumPath (X · ω) σ τ) (𝓝[>] 0)
      (𝓝 (brownianCenteredPath B ω)) := by
  filter_upwards [hB.cont] with ω hBc
  exact ProbabilityTheory.SkorokhodSpace.tendsto_of_tendstoLocallyUniformly
    (hOU.tendstoLocallyUniformly_rescaledInnovPartialSum hσ hW hBc)

/-- Path-space weak convergence (`TendstoInDistribution` on `SkorokhodSpace ℝ` endowed with the
Skorokhod $J_1$ topology) of the rescaled partial-sum process $Z$ to $t \mapsto B_t - B_0$ as
$\tau \to 0^+$ (Eq. (30), `draft_v1.tex` lines 255–262). -/
theorem IsLinearOU.tendstoInDistribution_rescaledInnovPartialSum_skorokhod {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {σ : ℝ} (hσ : 0 < σ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU 0 σ W X U)
    (hX_meas : ∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) P) :
    TendstoInDistribution (fun τ ω ↦ rescaledInnovPartialSumPath (X · ω) σ τ) (𝓝[>] 0)
      (brownianCenteredPath B) (fun _ ↦ P) P := by
  have hX_ae := aemeasurable_rescaledInnovPartialSumPath hX_meas σ
  have hae := hOU.ae_tendsto_skorokhod_rescaledInnovPartialSum hB hσ hW
  exact MeasureTheory.tendstoInDistribution_of_ae_tendsto hX_ae
    (aemeasurable_of_tendsto_metrizable_ae (𝓝[>] (0 : ℝ)) hX_ae hae) hae

/-- Convergence in finite-dimensional distributions (`TendstoInFiniteDimDist`) of the rescaled
partial-sum process $Z_t$ on $\mathbb{R}_{\ge 0}$ to $B_t - B_0$ as $\tau \to 0^+$ (Eq. (30),
`draft_v1.tex` lines 255–262). -/
theorem IsLinearOU.tendstoInFiniteDimDist_rescaledInnovPartialSum {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {σ : ℝ} (hσ : 0 < σ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU 0 σ W X U)
    (hX_meas : ∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) P) :
    ProbabilityTheory.TendstoInFiniteDimDist
      (fun τ (t : ℝ≥0) ω ↦ rescaledInnovPartialSumPath (X · ω) σ τ t) (𝓝[>] 0)
      (fun (t : ℝ≥0) ω ↦ B t ω - B 0 ω) (fun _ ↦ P) P := by
  rw [ProbabilityTheory.tendstoInFiniteDimDist_def]; intro k p
  refine MeasureTheory.tendstoInDistribution_of_ae_tendsto
    (fun τ ↦ aemeasurable_pi_iff.mpr fun j ↦
      (ProbabilityTheory.SkorokhodSpace.measurable_eval (p j)).comp_aemeasurable
        (aemeasurable_rescaledInnovPartialSumPath hX_meas σ τ))
    (aemeasurable_pi_iff.mpr fun j ↦ (memLp_eval_sub hB (p j) 0).aemeasurable) ?_
  filter_upwards [hB.cont] with ω hBc
  rw [tendsto_pi_nhds]; intro j
  have hloc := hOU.tendstoLocallyUniformly_rescaledInnovPartialSum hσ hW hBc
  simpa only [brownianCenteredPath_apply_of_continuous hBc] using
    hloc.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ (p j))

end BrownianLimitProcess

/-! ### Part 2: General-drift variance carryover and shifted SGD decomposition -/

section GeneralDriftAndDecomposition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma abs_intervalIntegral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    |∫ u in a..b, f u| ≤ ∫ u in a..b, |f u| := by
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hab

private lemma sq_three_term_integral_le {f : ℝ → ℝ} (hf : Continuous f) {a b c τ : ℝ}
    (hτ : 0 < τ) (hba : b - a = τ) (hcb : c - b = τ) (p q r : ℝ) :
    (p * (∫ u in a..b, f u) + q * (∫ u in b..c, f u) +
        r * ((1 / τ) * (∫ s in b..c, ∫ u in b..s, f u) -
          (1 / τ) * (∫ s in a..b, ∫ u in a..s, f u))) ^ 2 ≤
      2 * (max (|p| + |r|) (|q| + |r|)) ^ 2 * τ * ∫ u in a..c, (f u) ^ 2 := by
  have hab : a ≤ b := by linarith
  have hbc : b ≤ c := by linarith
  have hac : a ≤ c := hab.trans hbc
  have inv_dbl (s t : ℝ) (hst : s ≤ t) (ht : t - s = τ) :
      |(1 / τ) * ∫ y in s..t, ∫ u in s..y, f u| ≤ ∫ u in s..t, |f u| := by
    have hprim := intervalIntegral.continuous_primitive (μ := volume)
      (fun x y ↦ hf.intervalIntegrable x y) s
    have h1 : ∫ y in s..t, |∫ u in s..y, f u| ≤ ∫ _y in s..t, (∫ u in s..t, |f u|) := by
      refine intervalIntegral.integral_mono_on hst (hprim.norm.intervalIntegrable s t)
        intervalIntegrable_const fun y hy ↦ ?_
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf.abs.intervalIntegrable s y) (hf.abs.intervalIntegrable y t)
      have hnn : 0 ≤ ∫ u in y..t, |f u| :=
        intervalIntegral.integral_nonneg (μ := volume) (f := fun u ↦ |f u|) hy.2
          fun _ _ ↦ abs_nonneg _
      linarith [abs_intervalIntegral_le (f := f) hy.1]
    rw [intervalIntegral.integral_const, smul_eq_mul, ht] at h1
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hτ)]
    have h2 := mul_le_mul_of_nonneg_left
      ((abs_intervalIntegral_le (f := fun y ↦ ∫ u in s..y, f u) hst).trans h1)
      (one_div_nonneg.mpr hτ.le)
    rwa [← mul_assoc, one_div_mul_cancel hτ.ne', one_mul] at h2
  let I₁ := ∫ u in a..b, |f u|; let I₂ := ∫ u in b..c, |f u|
  have hI₁ : 0 ≤ I₁ := intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _
  have hI₂ : 0 ≤ I₂ := intervalIntegral.integral_nonneg hbc fun _ _ ↦ abs_nonneg _
  have hadj : I₁ + I₂ = ∫ u in a..c, |f u| :=
    intervalIntegral.integral_add_adjacent_intervals (hf.abs.intervalIntegrable a b)
      (hf.abs.intervalIntegrable b c)
  let M := max (|p| + |r|) (|q| + |r|)
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have h1 := (abs_add_le (p * (∫ u in a..b, f u) + q * (∫ u in b..c, f u))
    (r * ((1 / τ) * (∫ s in b..c, ∫ u in b..s, f u) -
      (1 / τ) * (∫ s in a..b, ∫ u in a..s, f u)))).trans (add_le_add (abs_add_le _ _) le_rfl)
  have h2 : |r * ((1 / τ) * (∫ s in b..c, ∫ u in b..s, f u) -
      (1 / τ) * (∫ s in a..b, ∫ u in a..s, f u))| ≤ |r| * (I₂ + I₁) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (inv_dbl b c hbc hcb) (inv_dbl a b hab hba))) (abs_nonneg _)
  rw [abs_mul, abs_mul] at h1
  have hpa := mul_le_mul_of_nonneg_left (abs_intervalIntegral_le (f := f) hab) (abs_nonneg p)
  have hqb := mul_le_mul_of_nonneg_left (abs_intervalIntegral_le (f := f) hbc) (abs_nonneg q)
  have habs : |p * (∫ u in a..b, f u) + q * (∫ u in b..c, f u) +
      r * ((1 / τ) * (∫ s in b..c, ∫ u in b..s, f u) -
        (1 / τ) * (∫ s in a..b, ∫ u in a..s, f u))| ≤ M * ∫ u in a..c, |f u| := by
    calc |p * (∫ u in a..b, f u) + q * (∫ u in b..c, f u) +
          r * ((1 / τ) * (∫ s in b..c, ∫ u in b..s, f u) -
            (1 / τ) * (∫ s in a..b, ∫ u in a..s, f u))|
        ≤ (|p| + |r|) * I₁ + (|q| + |r|) * I₂ := by linarith
      _ ≤ M * I₁ + M * I₂ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hI₁)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hI₂)
      _ = M * ∫ u in a..c, |f u| := by rw [← mul_add, hadj]
  have hcs : (∫ u in a..c, |f u|) ^ 2 ≤ 2 * τ * ∫ u in a..c, (f u) ^ 2 := by
    have hl : 0 < c - a := by linarith
    let m : ℝ := (∫ u in a..c, |f u|) / (c - a)
    have h1a := hf.abs.intervalIntegrable (μ := volume) a c
    have h2a := (by fun_prop : Continuous fun u ↦ (f u) ^ 2).intervalIntegrable (μ := volume) a c
    have hnn : 0 ≤ ∫ u in a..c, (|f u| - m) ^ 2 :=
      intervalIntegral.integral_nonneg hac fun _ _ ↦ sq_nonneg _
    rw [show (fun u : ℝ ↦ (|f u| - m) ^ 2) = fun u ↦ ((f u) ^ 2 - (2 * m) * |f u|) + m ^ 2 by
          ext u; rw [sub_sq, sq_abs]; ring,
      intervalIntegral.integral_add (h2a.sub (h1a.const_mul (2 * m))) intervalIntegrable_const,
      intervalIntegral.integral_sub h2a (h1a.const_mul (2 * m)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hnn
    have hm : m * (c - a) = ∫ u in a..c, |f u| := div_mul_cancel₀ _ hl.ne'
    have hca : c - a = 2 * τ := by linarith
    have h2 : (c - a) * (((∫ u in a..c, (f u) ^ 2) - 2 * m * ∫ u in a..c, |f u|) +
        (c - a) * m ^ 2) =
        2 * τ * (∫ u in a..c, (f u) ^ 2) - (∫ u in a..c, |f u|) ^ 2 := by
      calc (c - a) * (((∫ u in a..c, (f u) ^ 2) - 2 * m * ∫ u in a..c, |f u|) +
            (c - a) * m ^ 2)
          = (c - a) * (∫ u in a..c, (f u) ^ 2) -
              2 * (m * (c - a)) * (∫ u in a..c, |f u|) + (m * (c - a)) ^ 2 := by ring
        _ = 2 * τ * (∫ u in a..c, (f u) ^ 2) - (∫ u in a..c, |f u|) ^ 2 := by
            rw [hm, hca]; ring
    linarith [mul_nonneg hl.le hnn]
  calc _ ≤ (M * ∫ u in a..c, |f u|) ^ 2 := by
          rw [← sq_abs (_ + _)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = M ^ 2 * (∫ u in a..c, |f u|) ^ 2 := mul_pow _ _ _
    _ ≤ M ^ 2 * (2 * τ * ∫ u in a..c, (f u) ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
    _ = _ := by ring

private lemma integral_sq_two_step_U_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℝ → Ω → ℝ} {T M_U τ C : ℝ} {k : ℤ} (hτ : 0 < τ) (hk : 0 ≤ k)
    (hkT : sampleTime τ (k + 2) ≤ T)
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U)
    {g : Ω → ℝ} (hg : AEMeasurable g P) (hC : 0 ≤ C)
    (hpt : ∀ᵐ ω ∂P,
      (g ω) ^ 2 ≤ C * ∫ u in sampleTime τ k..sampleTime τ (k + 2), (U u ω) ^ 2 ∂volume) :
    MemLp g 2 P ∧ ∫ ω, (g ω) ^ 2 ∂P ≤ 2 * C * M_U * τ := by
  let a := sampleTime τ k; let c := sampleTime τ (k + 2)
  have hca : c - a = 2 * τ := by simp only [a, c, sampleTime_def, Int.cast_add]; ring
  have hac : a ≤ c := by linarith
  have hsub : Ioc a c ⊆ Ioc 0 T := Ioc_subset_Ioc (sampleTime_nonneg hτ.le hk) hkT
  have hUac := hU_int.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  have hrhs : Integrable (fun ω ↦ C * ∫ u in a..c, (U u ω) ^ 2 ∂volume) P := by
    simp_rw [intervalIntegral.integral_of_le hac]; exact hUac.integral_prod_right.const_mul C
  have hlhs := hrhs.mono' (hg.pow_const 2).aestronglyMeasurable
    (by filter_upwards [hpt] with ω hω; rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hlhs, ?_⟩
  have hbd : ∫ ω, (∫ r in a..c, (U r ω) ^ 2 ∂volume) ∂P ≤ M_U * (2 * τ) := by
    rw [show (fun ω ↦ ∫ r in a..c, (U r ω) ^ 2 ∂volume) =
          fun ω ↦ ∫ r in Ioc a c, (U r ω) ^ 2 ∂volume by
        ext ω; exact intervalIntegral.integral_of_le hac,
      ← MeasureTheory.integral_integral_swap (f := fun r ω ↦ (U r ω) ^ 2) hUac]
    refine (setIntegral_mono_on hUac.integral_prod_left
      (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc
      fun r hr ↦ hU_bound r (hsub hr)).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hac), hca, mul_comm]
  calc ∫ ω, (g ω) ^ 2 ∂P
      ≤ ∫ ω, C * ∫ u in a..c, (U u ω) ^ 2 ∂volume ∂P := integral_mono_ae hlhs hrhs hpt
    _ = C * ∫ ω, (∫ u in a..c, (U u ω) ^ 2 ∂volume) ∂P := integral_const_mul _ _
    _ ≤ C * (M_U * (2 * τ)) := mul_le_mul_of_nonneg_left hbd hC
    _ = 2 * C * M_U * τ := by ring

private lemma velHalfApprox_diff_sub_brownian_eq {θ_star σ τ : ℝ} {W X U : ℝ → Ω → ℝ}
    (hOU : IsLinearOU θ_star σ W X U) {B : ℝ≥0 → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    {ω : Ω} (hBc : Continuous (B · ω)) (hUc : Continuous (U · ω))
    (hσ : 0 < σ) (hτ : 0 < τ) {m : ℤ} (hm : 1 ≤ m) :
    velHalfApprox (X · ω) τ m - velHalfApprox (X · ω) τ (m - 1) -
        Real.sqrt (σ * τ) * xiTildeOfIntegrated B τ m ω =
      -θ_star * (∫ u in sampleTime τ (m - 1)..sampleTime τ m, U u ω) -
        (θ_star / τ) *
          (∫ r in sampleTime τ m..sampleTime τ (m + 1), ∫ u in sampleTime τ m..r, U u ω) +
        (θ_star / τ) *
          (∫ r in sampleTime τ (m - 1)..sampleTime τ m,
            ∫ u in sampleTime τ (m - 1)..r, U u ω) := by
  let a := sampleTime τ (m - 1); let b := sampleTime τ m; let c := sampleTime τ (m + 1)
  have ha0 : 0 ≤ a := sampleTime_nonneg hτ.le (by omega)
  have hba : b - a = τ := by dsimp only [a, b]; rw [sampleTime_sub_one]; ring
  have hcb : c - b = τ := by dsimp only [b, c]; rw [sampleTime_add_one]; ring
  have hab : a ≤ b := by linarith
  have hbc : b ≤ c := by linarith
  have hWc : Continuous (W · ω) := by
    simpa only [show (W · ω) = fun r ↦ B r.toNNReal ω from funext fun r ↦ hW r ω] using
      continuous_toNNReal_comp hBc
  have hstep (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      X t ω - X s ω = (t - s) * U s ω - θ_star * (∫ r in s..t, ∫ u in s..r, U u ω) +
        Real.sqrt σ * (∫ r in s..t, (W r ω - W s ω)) := by
    have hx := ((isLinearOU_def θ_star σ W X U).mp hOU ω s t hs hst).1
    have hcp := intervalIntegral.continuous_primitive
      (μ := volume) (fun x y ↦ hUc.intervalIntegrable x y) s
    rw [intervalIntegral.integral_congr
        (g := fun r ↦ (U s ω + -θ_star * (∫ u in s..r, U u ω)) + Real.sqrt σ * (W r ω - W s ω))
        (fun r hr ↦ by
          rw [uIcc_of_le hst] at hr
          linarith [((isLinearOU_def θ_star σ W X U).mp hOU ω s r hs hr.1).2]),
      intervalIntegral.integral_add
        (f := fun r ↦ U s ω + -θ_star * ∫ u in s..r, U u ω)
        (g := fun r ↦ Real.sqrt σ * (W r ω - W s ω))
        (intervalIntegrable_const.add ((hcp.intervalIntegrable s t).const_mul _))
        (((hWc.sub continuous_const).intervalIntegrable s t).const_mul _),
      intervalIntegral.integral_add (f := fun _ ↦ U s ω)
        (g := fun r ↦ -θ_star * ∫ u in s..r, U u ω)
        intervalIntegrable_const ((hcp.intervalIntegrable s t).const_mul _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul (f := fun r ↦ W r ω - W s ω)] at hx; linarith
  have hcw (k : ℤ) :
      (∫ r in sampleTime τ k..sampleTime τ (k + 1), (W r ω - W (sampleTime τ k) ω)) =
        ∫ r in sampleTime τ k..sampleTime τ (k + 1),
          (B r.toNNReal ω - B (sampleTime τ k).toNNReal ω) :=
    intervalIntegral.integral_congr fun _ _ ↦ by rw [hW, hW]
  have hint1 := intervalIntegral_sub_grid_eq B hτ hBc (by omega : 0 ≤ m - 1)
  have hcw1 := hcw (m - 1); rw [sub_add_cancel] at hint1 hcw1
  have huab := ((isLinearOU_def θ_star σ W X U).mp hOU ω a b ha0 hab).2
  rw [velHalfApprox_def, velHalfApprox_def, xiTildeOfIntegrated_def, smul_eq_mul, smul_eq_mul,
    sub_add_cancel, Real.sqrt_mul hσ.le]
  change (1 / τ) * (X c ω - X b ω) - (1 / τ) * (X b ω - X a ω) -
      (Real.sqrt σ * Real.sqrt τ) * ((1 / (τ * Real.sqrt τ)) *
        (integratedBrownian B (gridTime τ (m + 1)) ω -
          2 * integratedBrownian B (gridTime τ m) ω +
          integratedBrownian B (gridTime τ (m - 1)) ω)) = _
  rw [hstep b c (ha0.trans hab) hbc, hstep a b ha0 hab, hcb, hba]
  dsimp only [a, b, c] at huab ⊢
  rw [hcw m, hcw1, intervalIntegral_sub_grid_eq B hτ hBc (by omega : 0 ≤ m), hint1]
  have hud : U (sampleTime τ m) ω = U (sampleTime τ (m - 1)) ω -
      θ_star * (∫ u in sampleTime τ (m - 1)..sampleTime τ m, U u ω) +
        Real.sqrt σ * (B (gridTime τ m) ω - B (gridTime τ (m - 1)) ω) := by
    rw [hW, hW, ← gridTime_def, ← gridTime_def] at huab; linarith
  rw [hud]; have := (Real.sqrt_pos.mpr hτ).ne'; have := hτ.ne'; field_simp; ring

private lemma memLp_and_integral_sq_xiTilde_sub_zeroDrift_le {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {θ_star σ τ T M_U : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    (hOU : IsLinearOU θ_star σ W X U) (hX_meas : ∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) P)
    (hUc : ∀ ω, Continuous (U · ω))
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U)
    {n : ℤ} (hn : 1 ≤ n) (hnT : sampleTime τ (n + 1) ≤ T) :
    MemLp (fun ω ↦ xiTilde (X · ω) σ τ n - xiTildeOfIntegrated B τ n ω) 2 P ∧
      ∫ ω, (xiTilde (X · ω) σ τ n - xiTildeOfIntegrated B τ n ω) ^ 2 ∂P ≤
        (16 * θ_star ^ 2 * M_U / σ) * τ := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let a := sampleTime τ (n - 1); let b := sampleTime τ n; let c := sampleTime τ (n + 1)
  have ha0 : 0 ≤ a := sampleTime_nonneg hτ.le (by omega)
  have hba : b - a = τ := by dsimp only [a, b]; rw [sampleTime_sub_one]; ring
  have hcb : c - b = τ := by dsimp only [b, c]; rw [sampleTime_add_one]; ring
  have hab : a ≤ b := by linarith
  have hac : a ≤ c := by linarith
  have hpt : ∀ᵐ ω ∂P, (xiTilde (X · ω) σ τ n - xiTildeOfIntegrated B τ n ω) ^ 2 ≤
      (8 * θ_star ^ 2 / σ) *
        ∫ u in sampleTime τ (n - 1)..sampleTime τ (n - 1 + 2), (U u ω) ^ 2 ∂volume := by
    filter_upwards [hB.cont] with ω hBc
    rw [show n - 1 + 2 = n + 1 by ring]
    let expr := (1 : ℝ) * (∫ u in a..b, U u ω) + (0 : ℝ) * (∫ u in b..c, U u ω) +
      (1 : ℝ) * ((1 / τ) * (∫ s in b..c, ∫ u in b..s, U u ω) -
        (1 / τ) * (∫ s in a..b, ∫ u in a..s, U u ω))
    have hdiff_id : xiTilde (X · ω) σ τ n - xiTildeOfIntegrated B τ n ω =
        -(θ_star / (Real.sqrt σ * Real.sqrt τ)) * expr := by
      have hsr : Real.sqrt (σ * τ) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hσ hτ)).ne'
      have h1 : Real.sqrt (σ * τ) * (xiTilde (X · ω) σ τ n - xiTildeOfIntegrated B τ n ω) =
          velHalfApprox (X · ω) τ n - velHalfApprox (X · ω) τ (n - 1) -
            Real.sqrt (σ * τ) * xiTildeOfIntegrated B τ n ω := by rw [xiTilde_def]; field_simp
      rw [velHalfApprox_diff_sub_brownian_eq hOU hW hBc (hUc ω) hσ hτ hn] at h1
      have h2 := congrArg (fun z ↦ (1 / Real.sqrt (σ * τ)) * z) h1
      rw [← mul_assoc, one_div_mul_cancel hsr, one_mul, Real.sqrt_mul hσ.le] at h2
      rw [h2]; dsimp only [expr, a, b, c]; field_simp; ring
    have hsq := sq_three_term_integral_le (hUc ω) hτ hba hcb 1 0 1
    rw [show max (|(1 : ℝ)| + |(1 : ℝ)|) (|(0 : ℝ)| + |(1 : ℝ)|) = 2 by norm_num] at hsq
    rw [hdiff_id, mul_pow, neg_sq, div_pow, mul_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt hτ.le]
    calc (θ_star ^ 2 / (σ * τ)) * expr ^ 2
        ≤ (θ_star ^ 2 / (σ * τ)) * (2 * 2 ^ 2 * τ * ∫ u in a..c, (U u ω) ^ 2 ∂volume) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by have := hσ.ne'; have := hτ.ne'; field_simp; ring
  have hxim : AEMeasurable (fun ω ↦ xiTilde (X · ω) σ τ n) P := by
    simp_rw [xiTilde_def, velHalfApprox_def, smul_eq_mul, sub_add_cancel]
    exact (((hX_meas _ (ha0.trans hac)).sub (hX_meas _ (ha0.trans hab))).const_mul _ |>.sub
      (((hX_meas _ (ha0.trans hab)).sub (hX_meas _ ha0)).const_mul _)).const_mul _
  have hgm : AEMeasurable (fun ω ↦ xiTilde (X · ω) σ τ n - xiTildeOfIntegrated B τ n ω) P :=
    hxim.sub (memLp_xiTildeOfIntegrated hB τ n).aemeasurable
  have hn12 : sampleTime τ (n - 1 + 2) ≤ T := by simpa [show n - 1 + 2 = n + 1 by ring] using hnT
  simpa only [show (2 : ℝ) * (8 * θ_star ^ 2 / σ) * M_U * τ =
      (16 * θ_star ^ 2 * M_U / σ) * τ by ring] using
    integral_sq_two_step_U_bound (k := n - 1) hτ (by omega) hn12 hU_int hU_bound hgm
      (by positivity) hpt

/-- Quantitative $O(\tau)$ $L^2$ closeness of the general-drift innovation $\tilde\Xi_n$ to its
zero-drift integrated-Brownian counterpart. -/
theorem IsLinearOU.integral_sq_xiTilde_sub_zeroDrift_le {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {θ_star σ τ T M_U : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU θ_star σ W X U)
    (hX_meas : ∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) P) (hUc : ∀ ω, Continuous (U · ω))
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U)
    {n : ℤ} (hn : 1 ≤ n) (hnT : sampleTime τ (n + 1) ≤ T) :
    ∫ ω, (xiTilde (X · ω) σ τ n - xiTildeOfIntegrated B τ n ω) ^ 2 ∂P ≤
      (16 * θ_star ^ 2 * M_U / σ) * τ :=
  (memLp_and_integral_sq_xiTilde_sub_zeroDrift_le hB hσ hτ hW hOU hX_meas hUc hU_int hU_bound
    hn hnT).2

/-- Asymptotic variance invariance $\mathrm{Var}(\tilde\Xi_n) \to 2/3$ as $\tau \to 0^+$ for any
linear Ornstein–Uhlenbeck drift $\theta_\ast \in \mathbb{R}$. -/
theorem IsLinearOU.tendsto_variance_xiTilde_general_drift {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {θ_star σ T M_U : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU θ_star σ W X U)
    (hX_meas : ∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) P) (hUc : ∀ ω, Continuous (U · ω))
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U) {n : ℤ} (hn : 1 ≤ n) :
    Tendsto (fun τ : ℝ ↦ Var[fun ω ↦ xiTilde (X · ω) σ τ n; P]) (𝓝[>] 0) (𝓝 (2 / 3)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hMU : 0 ≤ M_U := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hU_bound T ⟨hT, le_rfl⟩)
  let C : ℝ := 16 * θ_star ^ 2 * M_U / σ; have hCn : 0 ≤ C := by positivity
  let err (τ : ℝ) : ℝ := (5 / 3 : ℝ) * Real.sqrt (C * τ + τ) + 2 * C * τ
  have hb : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      2 / 3 - err τ ≤ Var[fun ω ↦ xiTilde (X · ω) σ τ n; P] ∧
        Var[fun ω ↦ xiTilde (X · ω) σ τ n; P] ≤ 2 / 3 + err τ := by
    have hnp : (0 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 0 < n + 1)
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (div_pos hT hnp)] with τ (hτ : 0 < τ) hτl
    have hnT : sampleTime τ (n + 1) ≤ T := by
      have h1 := mul_le_mul_of_nonneg_right hτl.2.le hnp.le
      rw [div_mul_cancel₀ _ hnp.ne'] at h1; rw [sampleTime_def]; push_cast; linarith
    let Z₀ : Ω → ℝ := xiTildeOfIntegrated B τ n
    let R : Ω → ℝ := fun ω ↦ xiTilde (X · ω) σ τ n - Z₀ ω
    have hZ₀m : MemLp Z₀ 2 P := memLp_xiTildeOfIntegrated hB τ n
    obtain ⟨hRm, hRsq⟩ := memLp_and_integral_sq_xiTilde_sub_zeroDrift_le hB hσ hτ hW hOU
      hX_meas hUc hU_int hU_bound hn hnT
    change MemLp R 2 P at hRm
    have hZ₀0 : P[Z₀] = 0 := integral_xiTildeOfIntegrated hB τ n
    have hZ₀sq : ∫ ω, (Z₀ ω) ^ 2 ∂P = 2 / 3 := by
      have hc := covariance_xiTildeOfIntegrated_self hB hτ hn
      rw [covariance_self hZ₀m.aemeasurable, variance_eq_integral hZ₀m.aemeasurable, hZ₀0] at hc
      simpa using hc
    have hmsq : (P[fun ω ↦ xiTilde (X · ω) σ τ n]) ^ 2 ≤ C * τ := by
      have heq : P[fun ω ↦ xiTilde (X · ω) σ τ n] = P[R] := by
        rw [show (fun ω ↦ xiTilde (X · ω) σ τ n) = fun ω ↦ Z₀ ω + R ω by ext ω; simp [R],
          MeasureTheory.integral_add (f := Z₀) (g := R)
            (hZ₀m.integrable one_le_two) (hRm.integrable one_le_two), hZ₀0, zero_add]
      have hvn := variance_nonneg R P
      rw [variance_eq_integral hRm.aemeasurable, integral_sub_const_sq hRm] at hvn
      rw [heq]; linarith
    let r : ℝ := Real.sqrt (C * τ + τ); have hrp : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hca : 2 * |∫ ω, Z₀ ω * R ω ∂P| ≤ (5 / 3 : ℝ) * r := by
      have hpt (ω : Ω) : 2 * |Z₀ ω * R ω| ≤ r * (Z₀ ω) ^ 2 + r⁻¹ * (R ω) ^ 2 := by
        rw [← mul_le_mul_iff_right₀ hrp, mul_add, mul_inv_cancel_left₀ hrp.ne', abs_mul]
        calc r * (2 * (|Z₀ ω| * |R ω|))
            = 2 * (r * |Z₀ ω|) * |R ω| := by ring
          _ ≤ (r * |Z₀ ω|) ^ 2 + |R ω| ^ 2 := two_mul_le_add_sq _ _
          _ = r * (r * (Z₀ ω) ^ 2) + (R ω) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]; ring
      have hnorm : 2 * |∫ ω, Z₀ ω * R ω ∂P| ≤ 2 * ∫ ω, |Z₀ ω * R ω| ∂P := by
        have hle : |∫ ω, Z₀ ω * R ω ∂P| ≤ ∫ ω, |Z₀ ω * R ω| ∂P := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ Z₀ ω * R ω)
        exact mul_le_mul_of_nonneg_left hle zero_le_two
      have him := integral_mono (((hZ₀m.integrable_mul hRm).abs).const_mul 2)
        ((hZ₀m.integrable_sq.const_mul r).add (hRm.integrable_sq.const_mul r⁻¹)) hpt
      dsimp only [Pi.add_apply, Pi.mul_apply] at him
      rw [integral_const_mul, MeasureTheory.integral_add (hZ₀m.integrable_sq.const_mul r)
        (hRm.integrable_sq.const_mul r⁻¹), integral_const_mul, integral_const_mul, hZ₀sq] at him
      have hct : r⁻¹ * (C * τ) ≤ r := by
        rw [← div_eq_inv_mul, div_le_iff₀ hrp, ← sq, Real.sq_sqrt (by positivity)]; linarith
      have hrR : r⁻¹ * ∫ ω, (R ω) ^ 2 ∂P ≤ r⁻¹ * (C * τ) :=
        mul_le_mul_of_nonneg_left hRsq (inv_nonneg.mpr hrp.le)
      linarith
    have hveq : Var[fun ω ↦ xiTilde (X · ω) σ τ n; P] = 2 / 3 + 2 * (∫ ω, Z₀ ω * R ω ∂P) +
        (∫ ω, (R ω) ^ 2 ∂P) - (P[fun ω ↦ xiTilde (X · ω) σ τ n]) ^ 2 := by
      rw [show (fun ω ↦ xiTilde (X · ω) σ τ n) = Z₀ + R by ext ω; simp [R]]
      generalize R = R' at hRm ⊢
      rw [variance_eq_integral (hZ₀m.add hRm).aemeasurable, integral_sub_const_sq (hZ₀m.add hRm)]
      change (∫ ω, (Z₀ ω + R' ω) ^ 2 ∂P) - 2 * (∫ x, (Z₀ x + R' x) ∂P) *
          (∫ x, (Z₀ x + R' x) ∂P) + (∫ x, (Z₀ x + R' x) ∂P) ^ 2 =
        2 / 3 + 2 * (∫ ω, Z₀ ω * R' ω ∂P) + (∫ ω, (R' ω) ^ 2 ∂P) - (∫ x, (Z₀ x + R' x) ∂P) ^ 2
      rw [integral_add_sq hZ₀m hRm, hZ₀sq]; ring
    obtain ⟨_, _⟩ := abs_le.mp (show |∫ ω, Z₀ ω * R ω ∂P| ≤ (5 / 3 : ℝ) * r / 2 by linarith)
    have hRn : 0 ≤ ∫ ω, (R ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hmn : 0 ≤ (P[fun ω ↦ xiTilde (X · ω) σ τ n]) ^ 2 := sq_nonneg _
    dsimp only [err]; constructor <;> linarith
  have hel : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ ↦ (5 / 3 : ℝ) * Real.sqrt (C * x + x) + 2 * C * x) :=
      (continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop))).add (by fun_prop)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hel)
    (by simpa using tendsto_const_nhds.add hel)
    (by filter_upwards [hb] with _ h; exact h.1) (by filter_upwards [hb] with _ h; exact h.2)

/-- Higher-order drift remainder in the drift-plus-noise decomposition of the shifted discrete-time
SGD step for general Ornstein–Uhlenbeck drift $\theta_\ast$. -/
noncomputable def shiftedSGDOUDriftRem (θ_star : ℝ) (U : ℝ → ℝ) (τ : ℝ) (n : ℤ) : ℝ :=
  (θ_star / 2) * ((∫ u in sampleTime τ (n + 2)..sampleTime τ (n + 3), U u) -
      (∫ u in sampleTime τ (n + 1)..sampleTime τ (n + 2), U u)) -
    (θ_star / τ) * (∫ r in sampleTime τ (n + 2)..sampleTime τ (n + 3),
      ∫ u in sampleTime τ (n + 2)..r, U u) +
    (θ_star / τ) * (∫ r in sampleTime τ (n + 1)..sampleTime τ (n + 2),
      ∫ u in sampleTime τ (n + 1)..r, U u)

/-- Definitional expansion of `shiftedSGDOUDriftRem`. -/
theorem shiftedSGDOUDriftRem_def (θ_star : ℝ) (U : ℝ → ℝ) (τ : ℝ) (n : ℤ) :
    shiftedSGDOUDriftRem θ_star U τ n =
      (θ_star / 2) * ((∫ u in sampleTime τ (n + 2)..sampleTime τ (n + 3), U u) -
          (∫ u in sampleTime τ (n + 1)..sampleTime τ (n + 2), U u)) -
        (θ_star / τ) * (∫ r in sampleTime τ (n + 2)..sampleTime τ (n + 3),
          ∫ u in sampleTime τ (n + 2)..r, U u) +
        (θ_star / τ) * (∫ r in sampleTime τ (n + 1)..sampleTime τ (n + 2),
          ∫ u in sampleTime τ (n + 1)..r, U u) := by
  rfl

private lemma velHalfApprox_shifted_diff_eq {θ_star σ τ : ℝ} {W X U : ℝ → Ω → ℝ}
    (hOU : IsLinearOU θ_star σ W X U) {B : ℝ≥0 → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    {ω : Ω} (hBc : Continuous (B · ω)) (hUc : Continuous (U · ω)) (hσ : 0 < σ) (hτ : 0 < τ)
    {n : ℤ} (hn : 1 ≤ n) :
    velHalfApprox (X · ω) τ (n + 2) - velHalfApprox (X · ω) τ (n + 1) -
        Real.sqrt (σ * τ) * xiTildeOfIntegrated B τ (n + 2) ω +
        θ_star * velCenteredApprox (X · ω) τ (n + 2) * τ =
      shiftedSGDOUDriftRem θ_star (U · ω) τ n := by
  have hdiff := velHalfApprox_diff_sub_brownian_eq hOU hW hBc hUc hσ hτ (by omega : 1 ≤ n + 2)
  have hv1 := hOU.velHalfApprox_eq_timeAverage hτ.le (by omega : 0 ≤ n + 1) ω
  have hv2 := hOU.velHalfApprox_eq_timeAverage hτ.le (by omega : 0 ≤ n + 2) ω
  have hvc : velCenteredApprox (X · ω) τ (n + 2) =
      (1 / 2 : ℝ) * (velHalfApprox (X · ω) τ (n + 2) + velHalfApprox (X · ω) τ (n + 1)) := by
    rw [velCenteredApprox_def, smul_eq_mul]; ring_nf
  have heq : θ_star * velCenteredApprox (X · ω) τ (n + 2) * τ =
      (θ_star / 2) * ((∫ u in sampleTime τ (n + 2)..sampleTime τ (n + 3), U u ω) +
        (∫ u in sampleTime τ (n + 1)..sampleTime τ (n + 2), U u ω)) := by
    rw [hvc, hv2, hv1, show n + 2 + 1 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring]
    have := hτ.ne'; field_simp
  rw [show n + 2 - 1 = n + 1 by ring, show n + 2 + 1 = n + 3 by ring] at hdiff
  rw [hdiff, heq, shiftedSGDOUDriftRem_def]; ring

/-- Pathwise drift-plus-noise decomposition of `shiftedSGDStepOU` for general Ornstein–Uhlenbeck
drift $\theta_\ast \in \mathbb{R}$. -/
theorem IsLinearOU.shiftedSGDStepOU_eq_drift_add_noise {θ_star σ τ : ℝ} {W X U : ℝ → Ω → ℝ}
    (hOU : IsLinearOU θ_star σ W X U) {B : ℝ≥0 → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω)
    {ω : Ω} (hBc : Continuous (B · ω)) (hUc : Continuous (U · ω)) (hσ : 0 < σ) (hτ : 0 < τ)
    (c₁ c₂ θ : ℝ) {n : ℤ} (hn : 1 ≤ n) :
    shiftedSGDStepOU (X · ω) τ c₁ c₂ n θ =
      θ - learningRate c₁ c₂ (sampleTime τ n) * velCenteredApprox (X · ω) τ n *
        ((θ - θ_star) * velCenteredApprox (X · ω) τ (n + 2) * τ +
          Real.sqrt (σ * τ) * xiTildeOfIntegrated B τ (n + 2) ω +
          shiftedSGDOUDriftRem θ_star (U · ω) τ n) := by
  rw [shiftedSGDStepOU_def, ← velHalfApprox_shifted_diff_eq hOU hW hBc hUc hσ hτ hn]; ring

/-- Quantitative $O(\tau^2)$ second-moment bound on the higher-order drift remainder
`shiftedSGDOUDriftRem` for general Ornstein–Uhlenbeck drift $\theta_\ast \in \mathbb{R}$. -/
theorem IsLinearOU.integral_sq_shiftedSGDOUDriftRem_le {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {θ_star σ τ T M_U : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU θ_star σ W X U)
    (hX_meas : ∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) P) (hUc : ∀ ω, Continuous (U · ω))
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U)
    {n : ℤ} (hn : 1 ≤ n) (hnT : sampleTime τ (n + 3) ≤ T) :
    ∫ ω, (shiftedSGDOUDriftRem θ_star (U · ω) τ n) ^ 2 ∂P ≤ 9 * θ_star ^ 2 * M_U * τ ^ 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let a := sampleTime τ (n + 1); let b := sampleTime τ (n + 2); let c := sampleTime τ (n + 3)
  have hba : b - a = τ := by
    dsimp only [a, b]; rw [show n + 2 = n + 1 + 1 by ring, sampleTime_add_one]; ring
  have hcb : c - b = τ := by
    dsimp only [b, c]; rw [show n + 3 = n + 2 + 1 by ring, sampleTime_add_one]; ring
  have hpt : ∀ᵐ ω ∂P, (shiftedSGDOUDriftRem θ_star (U · ω) τ n) ^ 2 ≤
      (9 / 2 : ℝ) * θ_star ^ 2 * τ *
        ∫ u in sampleTime τ (n + 1)..sampleTime τ (n + 1 + 2), (U u ω) ^ 2 ∂volume := by
    refine ae_of_all _ fun ω ↦ ?_; rw [show n + 1 + 2 = n + 3 by ring]
    have hrem_eq : shiftedSGDOUDriftRem θ_star (U · ω) τ n = θ_star *
        ((-1 / 2 : ℝ) * (∫ u in a..b, U u ω) + (1 / 2 : ℝ) * (∫ u in b..c, U u ω) +
          (-1 : ℝ) * ((1 / τ) * (∫ s in b..c, ∫ u in b..s, U u ω) -
            (1 / τ) * (∫ s in a..b, ∫ u in a..s, U u ω))) := by
      rw [shiftedSGDOUDriftRem_def]; dsimp only [a, b, c]; ring
    have hsq := sq_three_term_integral_le (hUc ω) hτ hba hcb (-1 / 2) (1 / 2) (-1)
    rw [show max (|-1 / 2| + |(-1 : ℝ)|) (|1 / 2| + |(-1 : ℝ)|) = (3 / 2 : ℝ) by norm_num] at hsq
    rw [hrem_eq, mul_pow]
    calc θ_star ^ 2 * _ ≤ θ_star ^ 2 * (2 * (3 / 2 : ℝ) ^ 2 * τ * ∫ u in a..c, (U u ω) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by dsimp only [a, c]; ring
  have hae : (fun ω ↦ shiftedSGDOUDriftRem θ_star (U · ω) τ n) =ᵐ[P] fun ω ↦
      velHalfApprox (X · ω) τ (n + 2) - velHalfApprox (X · ω) τ (n + 1) -
        Real.sqrt (σ * τ) * xiTildeOfIntegrated B τ (n + 2) ω +
        θ_star * velCenteredApprox (X · ω) τ (n + 2) * τ := by
    filter_upwards [hB.cont] with ω hBc
    exact (velHalfApprox_shifted_diff_eq hOU hW hBc (hUc ω) hσ hτ hn).symm
  have hvhm (k : ℤ) (hk : 0 ≤ k) : AEMeasurable (fun ω ↦ velHalfApprox (X · ω) τ k) P := by
    simp_rw [velHalfApprox_def, smul_eq_mul]
    exact ((hX_meas _ (sampleTime_nonneg hτ.le (by omega))).sub
      (hX_meas _ (sampleTime_nonneg hτ.le hk))).const_mul _
  have hvcm : AEMeasurable (fun ω ↦ velCenteredApprox (X · ω) τ (n + 2)) P := by
    simp_rw [velCenteredApprox_def, smul_eq_mul, show n + 2 - 1 = n + 1 by ring]
    exact ((hvhm (n + 2) (by omega)).add (hvhm (n + 1) (by omega))).const_mul _
  have hremm : AEMeasurable (fun ω ↦ shiftedSGDOUDriftRem θ_star (U · ω) τ n) P :=
    ((((hvhm (n + 2) (by omega)).sub (hvhm (n + 1) (by omega))).sub
      ((memLp_xiTildeOfIntegrated hB τ (n + 2)).aemeasurable.const_mul _)).add
      ((hvcm.const_mul _).mul_const _)).congr hae.symm
  simpa only [show 2 * ((9 / 2 : ℝ) * θ_star ^ 2 * τ) * M_U * τ =
      9 * θ_star ^ 2 * M_U * τ ^ 2 by ring] using
    (integral_sq_two_step_U_bound (k := n + 1) hτ (by omega)
      (by simpa [show n + 1 + 2 = n + 3 by ring] using hnT) hU_int hU_bound hremm
      (by positivity) hpt).2

private lemma shiftedSGDOUDriftRem_sub_const {U : ℝ → ℝ} (hUc : Continuous U)
    (θ_star τ : ℝ) (n : ℤ) (c : ℝ) :
    shiftedSGDOUDriftRem θ_star (fun u ↦ U u - c) τ n =
      shiftedSGDOUDriftRem θ_star U τ n := by
  let a := sampleTime τ (n + 1); let b := sampleTime τ (n + 2); let d := sampleTime τ (n + 3)
  have hba : b - a = τ := by
    dsimp only [a, b]; rw [show n + 2 = n + 1 + 1 by ring, sampleTime_add_one]; ring
  have hdb : d - b = τ := by
    dsimp only [b, d]; rw [show n + 3 = n + 2 + 1 by ring, sampleTime_add_one]; ring
  have hsub1 (s t : ℝ) : ∫ u in s..t, (U u - c) = (∫ u in s..t, U u) - c * (t - s) := by
    rw [intervalIntegral.integral_sub (hUc.intervalIntegrable s t) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hsub2 (s t : ℝ) :
      ∫ r in s..t, ∫ u in s..r, (U u - c) =
        (∫ r in s..t, ∫ u in s..r, U u) - c * ((t - s) ^ 2 / 2) := by
    have hprim := intervalIntegral.continuous_primitive
      (μ := volume) (fun x y ↦ hUc.intervalIntegrable x y) s
    have h_inner : (fun r : ℝ ↦ ∫ u in s..r, (U u - c)) =
        fun r ↦ (∫ u in s..r, U u) - (c * r - c * s) := funext fun r ↦ by
      rw [hsub1 s r]; ring
    rw [h_inner, intervalIntegral.integral_sub (hprim.intervalIntegrable s t)
        ((by fun_prop : Continuous fun r : ℝ ↦ c * r - c * s).intervalIntegrable s t),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun r : ℝ ↦ c * r).intervalIntegrable s t)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      integral_id]
    ring
  rw [shiftedSGDOUDriftRem_def, shiftedSGDOUDriftRem_def]
  rw [show sampleTime τ (n + 1) = a from rfl, show sampleTime τ (n + 2) = b from rfl,
    show sampleTime τ (n + 3) = d from rfl]
  rw [hsub2 b d, hsub2 a b, hsub1 b d, hsub1 a b, hdb, hba]
  ring

private lemma aestronglyMeasurable_uncurry_Ioc_U {P : Measure Ω}
    {U : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 < T) (hUc : ∀ ω, Continuous (U · ω))
    (hU_mem : ∀ s ∈ Icc 0 T, MemLp (U s) 2 P) :
    AEStronglyMeasurable (Function.uncurry U) ((volume.restrict (Ioc 0 T)).prod P) := by
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  let K : ℕ := Nat.ceil T
  let rgrid (n k : ℕ) : ℝ := min T ((k : ℝ) / ((n : ℝ) + 1))
  let Hn (n : ℕ) (p : ℝ × Ω) : ℝ :=
    ∑ k ∈ Finset.range (K * (n + 1) + 1),
      (Set.indicator {r : ℝ | Nat.floor (((n : ℝ) + 1) * r) = k} (fun _ ↦ (1 : ℝ)) p.1) *
        U (rgrid n k) p.2
  have hU_ae (n k : ℕ) : AEStronglyMeasurable (U (rgrid n k)) P := by
    have hr_mem : rgrid n k ∈ Icc 0 T := by
      refine ⟨le_min hT.le (div_nonneg (Nat.cast_nonneg k) (by positivity)), min_le_left _ _⟩
    exact (hU_mem (rgrid n k) hr_mem).aestronglyMeasurable
  have hHn_meas (n : ℕ) : AEStronglyMeasurable (Hn n) (μ.prod P) :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ((measurable_const.indicator
      ((Nat.measurable_floor.comp (measurable_const.mul measurable_id))
        (measurableSet_singleton k))).comp measurable_fst).aestronglyMeasurable.mul
      (hU_ae n k).comp_snd
  refine aestronglyMeasurable_of_tendsto_ae atTop hHn_meas ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with ⟨r, ω⟩ hr
  have hfl_lt (n : ℕ) : Nat.floor (((n : ℝ) + 1) * r) < K * (n + 1) + 1 := by
    rw [Nat.floor_lt (mul_nonneg (by positivity) hr.1.le)]; push_cast
    nlinarith [hr.1, hr.2, Nat.le_ceil T]
  have hEq (n : ℕ) : Hn n (r, ω) = U (rgrid n (Nat.floor (((n : ℝ) + 1) * r))) ω := by
    dsimp only [Hn]; rw [Finset.sum_eq_single (Nat.floor (((n : ℝ) + 1) * r))]
    · simp
    · intro k _ hkne; simp [Set.indicator_of_notMem, hkne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (hfl_lt n)) hnot
  have ht_lim : Tendsto (fun n : ℕ ↦ rgrid n (Nat.floor (((n : ℝ) + 1) * r))) atTop (𝓝 r) := by
    have hdiv_lim : Tendsto (fun n : ℕ ↦ (Nat.floor (((n : ℝ) + 1) * r) : ℝ) / ((n : ℝ) + 1))
        atTop (𝓝 r) := by
      have hlo : Tendsto (fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
        simpa only [sub_zero, Function.comp_apply, Nat.cast_add, Nat.cast_one] using
          (tendsto_const_nhds (x := r)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (tendsto_const_nhds (x := r)) ?_ ?_
      · filter_upwards with n; have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hn1, sub_mul, div_mul_cancel₀ _ hn1.ne']
        linarith [Nat.lt_floor_add_one (((n : ℝ) + 1) * r)]
      · filter_upwards with n; have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hn1]
        linarith [Nat.floor_le (mul_nonneg hn1.le hr.1.le)]
    simpa only [min_eq_right hr.2] using (tendsto_const_nhds (x := T)).min hdiv_lim
  exact ((hUc ω).tendsto r |>.comp ht_lim).congr (fun n ↦ (hEq n).symm)

/-- Quantitative $O(\tau^3)$ second-moment bound on the higher-order drift remainder
`shiftedSGDOUDriftRem` for general Ornstein–Uhlenbeck drift $\theta_\ast \in \mathbb{R}$,
formalizing the $O(\tau^{3/2})$ scaling in Eq. (31) (`draft_v1.tex` lines 264–270) via the
$O(\sqrt{\tau})$ $L^2$-continuity of velocity increments. -/
theorem IsLinearOU.integral_sq_shiftedSGDOUDriftRem_cube_le {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {θ_star σ τ T M_U : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU θ_star σ W X U)
    (hX_meas : ∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) P) (hUc : ∀ ω, Continuous (U · ω))
    (hU_mem : ∀ s ∈ Icc 0 T, MemLp (U s) 2 P)
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U)
    {n : ℤ} (hn : 1 ≤ n) (hnT : sampleTime τ (n + 3) ≤ T) :
    ∫ ω, (shiftedSGDOUDriftRem θ_star (U · ω) τ n) ^ 2 ∂P ≤
      9 * θ_star ^ 2 * (8 * θ_star ^ 2 * M_U * τ + 4 * σ) * τ ^ 3 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let a := sampleTime τ (n + 1); let b := sampleTime τ (n + 2); let c := sampleTime τ (n + 3)
  have ha0 : 0 ≤ a := sampleTime_nonneg hτ.le (by omega)
  have hba : b - a = τ := by
    dsimp only [a, b]; rw [show n + 2 = n + 1 + 1 by ring, sampleTime_add_one]; ring
  have hcb : c - b = τ := by
    dsimp only [b, c]; rw [show n + 3 = n + 2 + 1 by ring, sampleTime_add_one]; ring
  have hca : c - a = 2 * τ := by linarith
  have hac : a ≤ c := by linarith
  have hT : 0 < T := lt_of_lt_of_le (by linarith : 0 < c) hnT
  have haT : a ∈ Icc 0 T := ⟨ha0, hac.trans hnT⟩
  have hsub : Ioc a c ⊆ Ioc 0 T := Ioc_subset_Ioc ha0 hnT
  have hpt (ω : Ω) : (shiftedSGDOUDriftRem θ_star (U · ω) τ n) ^ 2 ≤
      (9 / 2 : ℝ) * θ_star ^ 2 * τ * ∫ u in a..c, (U u ω - U a ω) ^ 2 ∂volume := by
    have hrem_eq : shiftedSGDOUDriftRem θ_star (U · ω) τ n = θ_star *
        ((-1 / 2 : ℝ) * (∫ u in a..b, U u ω - U a ω) +
          (1 / 2 : ℝ) * (∫ u in b..c, U u ω - U a ω) +
          (-1 : ℝ) * ((1 / τ) * (∫ s in b..c, ∫ u in b..s, U u ω - U a ω) -
            (1 / τ) * (∫ s in a..b, ∫ u in a..s, U u ω - U a ω))) := by
      rw [← shiftedSGDOUDriftRem_sub_const (hUc ω) θ_star τ n (U a ω), shiftedSGDOUDriftRem_def]
      dsimp only [a, b, c]; ring
    have hsq := sq_three_term_integral_le (f := fun x ↦ U x ω - U a ω)
      ((hUc ω).sub continuous_const) hτ hba hcb (-1 / 2) (1 / 2) (-1)
    rw [show max (|-1 / 2| + |(-1 : ℝ)|) (|1 / 2| + |(-1 : ℝ)|) = (3 / 2 : ℝ) by norm_num] at hsq
    rw [hrem_eq, mul_pow]
    calc θ_star ^ 2 * _ ≤ θ_star ^ 2 * (2 * (3 / 2 : ℝ) ^ 2 * τ *
          ∫ u in a..c, (U u ω - U a ω) ^ 2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by ring
  have hae : (fun ω ↦ shiftedSGDOUDriftRem θ_star (U · ω) τ n) =ᵐ[P] fun ω ↦
      velHalfApprox (X · ω) τ (n + 2) - velHalfApprox (X · ω) τ (n + 1) -
        Real.sqrt (σ * τ) * xiTildeOfIntegrated B τ (n + 2) ω +
        θ_star * velCenteredApprox (X · ω) τ (n + 2) * τ := by
    filter_upwards [hB.cont] with ω hBc
    exact (velHalfApprox_shifted_diff_eq hOU hW hBc (hUc ω) hσ hτ hn).symm
  have hvhm (k : ℤ) (hk : 0 ≤ k) : AEMeasurable (fun ω ↦ velHalfApprox (X · ω) τ k) P := by
    simp_rw [velHalfApprox_def, smul_eq_mul]
    exact ((hX_meas _ (sampleTime_nonneg hτ.le (by omega))).sub
      (hX_meas _ (sampleTime_nonneg hτ.le hk))).const_mul _
  have hvcm : AEMeasurable (fun ω ↦ velCenteredApprox (X · ω) τ (n + 2)) P := by
    simp_rw [velCenteredApprox_def, smul_eq_mul, show n + 2 - 1 = n + 1 by ring]
    exact ((hvhm (n + 2) (by omega)).add (hvhm (n + 1) (by omega))).const_mul _
  have hremm : AEMeasurable (fun ω ↦ shiftedSGDOUDriftRem θ_star (U · ω) τ n) P :=
    ((((hvhm (n + 2) (by omega)).sub (hvhm (n + 1) (by omega))).sub
      ((memLp_xiTildeOfIntegrated hB τ (n + 2)).aemeasurable.const_mul _)).add
      ((hvcm.const_mul _).mul_const _)).congr hae.symm
  let μ_ac := (volume.restrict (Ioc a c)).prod P
  have hU_ac2 : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) μ_ac :=
    hU_int.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  have hmeas_ac : AEStronglyMeasurable (Function.uncurry U) μ_ac :=
    (aestronglyMeasurable_uncurry_Ioc_U hT hUc hU_mem).mono_measure
      (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  have hMem_U : MemLp (Function.uncurry U) 2 μ_ac :=
    (memLp_two_iff_integrable_sq hmeas_ac).mpr hU_ac2
  have hMem_Ua : MemLp (fun p : ℝ × Ω ↦ U a p.2) 2 μ_ac := by
    have hm : AEStronglyMeasurable (fun p : ℝ × Ω ↦ U a p.2) μ_ac :=
      (hU_mem a haT).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    refine (memLp_two_iff_integrable_sq hm).mpr ?_
    change Integrable (fun p : ℝ × Ω ↦ (U a p.2) ^ 2) ((volume.restrict (Ioc a c)).prod P)
    exact (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioc])).integrable.mul_prod
      (hU_mem a haT).integrable_sq |>.congr (ae_of_all _ fun ⟨_, ω⟩ ↦ by simp)
  have hDiff_sq : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2 - U a p.2) ^ 2) μ_ac :=
    (hMem_U.sub hMem_Ua).integrable_sq
  have hrhs_int : Integrable (fun ω ↦ (9 / 2 : ℝ) * θ_star ^ 2 * τ *
      ∫ u in a..c, (U u ω - U a ω) ^ 2 ∂volume) P := by
    simp_rw [intervalIntegral.integral_of_le hac]
    exact hDiff_sq.integral_prod_right.const_mul _
  have hlhs_int : Integrable (fun ω ↦ (shiftedSGDOUDriftRem θ_star (U · ω) τ n) ^ 2) P :=
    hrhs_int.mono' (hremm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  have hu_bound : ∀ u ∈ Ioc a c,
      ∫ ω, (U u ω - U a ω) ^ 2 ∂P ≤ 8 * θ_star ^ 2 * M_U * τ ^ 2 + 4 * σ * τ := by
    intro u hu
    have huT : u ∈ Icc 0 T := ⟨ha0.trans hu.1.le, hu.2.trans hnT⟩
    have h1 := integral_sq_vel_sub_le hB hσ.le hT hW hOU hUc hU_int hU_bound ha0 hu.1.le
      huT.2 (hU_mem a haT) (hU_mem u huT)
    have hua : u - a ≤ 2 * τ := by linarith [hu.2, hca]
    have h2 : (u - a) ^ 2 ≤ (2 * τ) ^ 2 := by nlinarith [sub_nonneg.mpr hu.1.le]
    have hM_nn : 0 ≤ M_U :=
      le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (hU_bound T ⟨hT, le_rfl⟩)
    calc ∫ ω, (U u ω - U a ω) ^ 2 ∂P
        ≤ 2 * θ_star ^ 2 * M_U * (u - a) ^ 2 + 2 * σ * (u - a) := h1
      _ ≤ 2 * θ_star ^ 2 * M_U * (2 * τ) ^ 2 + 2 * σ * (2 * τ) := by gcongr
      _ = 8 * θ_star ^ 2 * M_U * τ ^ 2 + 4 * σ * τ := by ring
  have hbd_ac : ∫ ω, (∫ u in a..c, (U u ω - U a ω) ^ 2 ∂volume) ∂P ≤
      (8 * θ_star ^ 2 * M_U * τ ^ 2 + 4 * σ * τ) * (2 * τ) := by
    rw [show (fun ω ↦ ∫ u in a..c, (U u ω - U a ω) ^ 2 ∂volume) =
          fun ω ↦ ∫ u in Ioc a c, (U u ω - U a ω) ^ 2 ∂volume by
        ext ω; exact intervalIntegral.integral_of_le hac,
      ← MeasureTheory.integral_integral_swap (f := fun u ω ↦ (U u ω - U a ω) ^ 2) hDiff_sq]
    refine (setIntegral_mono_on hDiff_sq.integral_prod_left
      (integrableOn_const (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc hu_bound).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hac), hca, mul_comm]
  calc ∫ ω, (shiftedSGDOUDriftRem θ_star (U · ω) τ n) ^ 2 ∂P
      ≤ ∫ ω, (9 / 2 : ℝ) * θ_star ^ 2 * τ * ∫ u in a..c, (U u ω - U a ω) ^ 2 ∂volume ∂P :=
        MeasureTheory.integral_mono hlhs_int hrhs_int hpt
    _ = (9 / 2 : ℝ) * θ_star ^ 2 * τ * ∫ ω, (∫ u in a..c, (U u ω - U a ω) ^ 2 ∂volume) ∂P :=
        integral_const_mul _ _
    _ ≤ (9 / 2 : ℝ) * θ_star ^ 2 * τ * ((8 * θ_star ^ 2 * M_U * τ ^ 2 + 4 * σ * τ) * (2 * τ)) :=
        mul_le_mul_of_nonneg_left hbd_ac (by positivity)
    _ = 9 * θ_star ^ 2 * (8 * θ_star ^ 2 * M_U * τ + 4 * σ) * τ ^ 3 := by ring

/-- Quantitative $O(\tau)$ $L^2$-difference bound between the shifted centered velocity
approximation $\tilde U_{n+2}$ and $\tilde U_n$ justifying the drift replacement in Eq. (31b) for
general Ornstein–Uhlenbeck drift $\theta_\ast \in \mathbb{R}$:
$\mathbb{E}[(\tilde U_{n+2} - \tilde U_n)^2] \le 6\sigma\tau + 144\theta_\ast^2 M_U\tau^2$. -/
theorem IsLinearOU.integral_sq_velCenteredApprox_shift_sub_le {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {θ_star σ τ T M_U : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    {W X U : ℝ → Ω → ℝ} (hW : ∀ r ω, W r ω = B r.toNNReal ω) (hOU : IsLinearOU θ_star σ W X U)
    (hX_meas : ∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) P) (hUc : ∀ ω, Continuous (U · ω))
    (hU_int : Integrable (fun p : ℝ × Ω ↦ (U p.1 p.2) ^ 2) ((volume.restrict (Ioc 0 T)).prod P))
    (hU_bound : ∀ u ∈ Ioc (0 : ℝ) T, ∫ ω, (U u ω) ^ 2 ∂P ≤ M_U)
    {n : ℤ} (hn : 1 ≤ n) (hnT : sampleTime τ (n + 3) ≤ T) :
    ∫ ω, (velCenteredApprox (X · ω) τ (n + 2) - velCenteredApprox (X · ω) τ n) ^ 2 ∂P ≤
      6 * σ * τ + 144 * θ_star ^ 2 * M_U * τ ^ 2 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hst : Real.sqrt (σ * τ) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hσ hτ)).ne'
  have hdiff (ω : Ω) : velCenteredApprox (X · ω) τ (n + 2) - velCenteredApprox (X · ω) τ n =
      (Real.sqrt (σ * τ) / 2) * (xiTilde (X · ω) σ τ (n + 2) +
        2 * xiTilde (X · ω) σ τ (n + 1) + xiTilde (X · ω) σ τ n) := by
    simp only [velCenteredApprox_def, xiTilde_def, smul_eq_mul,
      show n + 2 - 1 = n + 1 by ring, show n + 1 - 1 = n by ring]
    field_simp; ring
  have hk_props (k : ℤ) (hk1 : 1 ≤ k) (hkT : sampleTime τ (k + 1) ≤ T) :
      MemLp (fun ω ↦ xiTilde (X · ω) σ τ k) 2 P ∧
        ∫ ω, (xiTilde (X · ω) σ τ k) ^ 2 ∂P ≤ 4 / 3 + (32 * θ_star ^ 2 * M_U / σ) * τ := by
    let Z₀ : Ω → ℝ := xiTildeOfIntegrated B τ k
    have hZ₀m : MemLp Z₀ 2 P := memLp_xiTildeOfIntegrated hB τ k
    obtain ⟨hRm, hRbd⟩ := memLp_and_integral_sq_xiTilde_sub_zeroDrift_le hB hσ hτ hW hOU
      hX_meas hUc hU_int hU_bound hk1 hkT
    have hZ₀sq : ∫ ω, (Z₀ ω) ^ 2 ∂P = 2 / 3 := by
      have hc := covariance_xiTildeOfIntegrated_self hB hτ hk1
      rw [covariance_self hZ₀m.aemeasurable, variance_eq_integral hZ₀m.aemeasurable,
        integral_xiTildeOfIntegrated hB τ k] at hc
      simpa using hc
    have hbd := integral_add_two_sq_le hZ₀m hRm
    have heq : (fun ω ↦ xiTilde (X · ω) σ τ k) =
        Z₀ + fun ω ↦ xiTilde (X · ω) σ τ k - xiTildeOfIntegrated B τ k ω := by
      ext ω; dsimp only [Pi.add_apply, Z₀]; ring
    refine ⟨(hZ₀m.add hRm).ae_eq (ae_of_all _ fun ω ↦ congr_fun heq.symm ω), ?_⟩
    rw [show (fun ω ↦ (xiTilde (X · ω) σ τ k) ^ 2) =
        fun ω ↦ ((Z₀ + fun ω ↦ xiTilde (X · ω) σ τ k - xiTildeOfIntegrated B τ k ω) ω) ^ 2 from
      funext fun ω ↦ by rw [congr_fun heq ω]]
    calc ∫ ω, ((Z₀ + fun ω ↦ xiTilde (X · ω) σ τ k - xiTildeOfIntegrated B τ k ω) ω) ^ 2 ∂P
        ≤ 2 * ∫ ω, (Z₀ ω) ^ 2 ∂P +
            2 * ∫ ω, (xiTilde (X · ω) σ τ k - xiTildeOfIntegrated B τ k ω) ^ 2 ∂P := hbd
      _ ≤ 2 * (2 / 3 : ℝ) + 2 * ((16 * θ_star ^ 2 * M_U / σ) * τ) := by
          rw [hZ₀sq]; gcongr
      _ = 4 / 3 + (32 * θ_star ^ 2 * M_U / σ) * τ := by ring
  have hk0T : sampleTime τ (n + 1) ≤ T := by
    refine le_trans ?_ hnT
    simp only [sampleTime_def, Int.cast_add]; push_cast; nlinarith
  have hk1T : sampleTime τ (n + 1 + 1) ≤ T := by
    refine le_trans ?_ hnT
    simp only [sampleTime_def, Int.cast_add]; push_cast; nlinarith
  have hk2T : sampleTime τ (n + 2 + 1) ≤ T := by
    simpa only [show n + 2 + 1 = n + 3 by ring] using hnT
  obtain ⟨hm2, hb2⟩ := hk_props (n + 2) (by omega) hk2T
  obtain ⟨hm1, hb1⟩ := hk_props (n + 1) (by omega) hk1T
  obtain ⟨hm0, hb0⟩ := hk_props n hn hk0T
  let M : Ω → ℝ := fun ω ↦
    (6 * ((xiTilde (X · ω) σ τ (n + 2)) ^ 2 + (xiTilde (X · ω) σ τ (n + 1)) ^ 2 +
      (xiTilde (X · ω) σ τ n) ^ 2))
  have hmL : Integrable (fun ω ↦ (xiTilde (X · ω) σ τ (n + 2) +
      2 * xiTilde (X · ω) σ τ (n + 1) + xiTilde (X · ω) σ τ n) ^ 2) P :=
    ((hm2.add (hm1.const_mul 2)).add hm0).integrable_sq
  have hmR : Integrable M P :=
    ((hm2.integrable_sq.add hm1.integrable_sq).add hm0.integrable_sq).const_mul 6
  have hmono : ∫ ω, (xiTilde (X · ω) σ τ (n + 2) +
      2 * xiTilde (X · ω) σ τ (n + 1) + xiTilde (X · ω) σ τ n) ^ 2 ∂P ≤ ∫ ω, M ω ∂P :=
    integral_mono hmL hmR fun ω ↦ by
      dsimp only [M]
      nlinarith [sq_nonneg (2 * xiTilde (X · ω) σ τ (n + 2) - xiTilde (X · ω) σ τ (n + 1)),
        sq_nonneg (xiTilde (X · ω) σ τ (n + 2) - xiTilde (X · ω) σ τ n),
        sq_nonneg (xiTilde (X · ω) σ τ (n + 1) - 2 * xiTilde (X · ω) σ τ n)]
  have hMb : ∫ ω, M ω ∂P ≤ 6 * (3 * (4 / 3 + (32 * θ_star ^ 2 * M_U / σ) * τ)) := by
    dsimp only [M]
    rw [integral_const_mul,
      MeasureTheory.integral_add
        (f := fun ω ↦ (xiTilde (X · ω) σ τ (n + 2)) ^ 2 + (xiTilde (X · ω) σ τ (n + 1)) ^ 2)
        (g := fun ω ↦ (xiTilde (X · ω) σ τ n) ^ 2)
        (hm2.integrable_sq.add hm1.integrable_sq) hm0.integrable_sq,
      MeasureTheory.integral_add
        (f := fun ω ↦ (xiTilde (X · ω) σ τ (n + 2)) ^ 2)
        (g := fun ω ↦ (xiTilde (X · ω) σ τ (n + 1)) ^ 2)
        hm2.integrable_sq hm1.integrable_sq]
    linarith
  simp_rw [hdiff, mul_pow, div_pow, Real.sq_sqrt (mul_nonneg hσ.le hτ.le), integral_const_mul]
  have hle : (σ * τ / 2 ^ 2) * ∫ ω, (xiTilde (X · ω) σ τ (n + 2) +
      2 * xiTilde (X · ω) σ τ (n + 1) + xiTilde (X · ω) σ τ n) ^ 2 ∂P ≤
      (σ * τ / 4) * (6 * (3 * (4 / 3 + (32 * θ_star ^ 2 * M_U / σ) * τ))) := by
    have := mul_le_mul_of_nonneg_left (hmono.trans hMb) (by positivity : 0 ≤ σ * τ / 4)
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using this
  refine hle.trans_eq ?_
  have := hσ.ne'
  field_simp; ring

end GeneralDriftAndDecomposition

/-! ### Part 3: Concrete nonzero-drift Ornstein–Uhlenbeck witness on Wiener space -/

section NonzeroDriftWitness

private lemma integral_sq_ouVel_unit (u : ℝ) :
    ∫ ω, (ouVel 1 1 0 gluedWienerProcess u ω) ^ 2 ∂stdWienerInfinitePi =
      (1 / 2 : ℝ) * (1 - Real.exp (-2 * (u.toNNReal : ℝ))) := by
  have hB : IsBrownianReal gluedWienerProcess stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess
  have hv := hB.variance_ornsteinUhlenbeckPathwise one_pos 0 1 0 u.toNNReal
  have hm := hB.integral_ornsteinUhlenbeckPathwise 1 0 1 0 u.toNNReal
  have hmem := hB.memLp_ornsteinUhlenbeckPathwise 1 0 1 0 u.toNNReal
  rw [variance_eq_integral hmem.aemeasurable, hm, ornsteinUhlenbeckMean_apply] at hv
  simp only [mul_zero, add_zero, sub_zero] at hv
  rw [coe_ornsteinUhlenbeckVar one_pos u.toNNReal.coe_nonneg 1] at hv
  simp_rw [funext fun ω ↦ show ouVel 1 1 0 gluedWienerProcess u ω =
    ornsteinUhlenbeckPathwise 1 0 1 0 gluedWienerProcess u.toNNReal ω by
      rw [ouVel_def, Real.sqrt_one]]
  rw [hv]; simp only [mul_one, one_pow]

private lemma ouVel_unit_prod_props {T : ℝ} (hT : 0 < T) :
    let U := ouVel 1 1 0 gluedWienerProcess
    Integrable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ (U p.1 p.2) ^ 2)
      ((volume.restrict (Ioc (0 : ℝ) T)).prod stdWienerInfinitePi) ∧
    Integrable (Function.uncurry U)
      ((volume.restrict (Ioc (0 : ℝ) T)).prod stdWienerInfinitePi) := by
  let P := stdWienerInfinitePi; let μ := volume.restrict (Ioc (0 : ℝ) T)
  let U := ouVel 1 1 0 gluedWienerProcess
  have hB : IsBrownianReal gluedWienerProcess P := isBrownianReal_gluedWienerProcess
  have hU_eq (r : ℝ) (ω : ℕ → C(unitInterval, ℝ)) :
      U r ω = ornsteinUhlenbeckPathwise 1 0 1 0 gluedWienerProcess r.toNNReal ω := by
    dsimp only [U]; rw [ouVel_def, Real.sqrt_one]
  have hU_mem (r : ℝ) : MemLp (U r) 2 P := by
    simp_rw [funext (hU_eq r)]
    exact hB.memLp_ornsteinUhlenbeckPathwise 1 0 1 0 r.toNNReal
  have hU_meas : AEStronglyMeasurable (Function.uncurry U) (μ.prod P) :=
    aestronglyMeasurable_uncurry_Ioc_U hT
      (fun ω ↦ continuous_ouVel 1 1 0 (continuous_gluedWienerProcess ω)) fun s _ ↦ hU_mem s
  have hU2_int : Integrable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ (U p.1 p.2) ^ 2)
      (μ.prod P) := by
    rw [integrable_prod_iff
      (f := fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ (U p.1 p.2) ^ 2) (hU_meas.pow 2)]
    refine ⟨Eventually.of_forall fun r ↦ (hU_mem r).integrable_sq, ?_⟩
    dsimp only [U, P]; simp_rw [Real.norm_of_nonneg (sq_nonneg _), integral_sq_ouVel_unit]
    have : Continuous (fun r : ℝ ↦ (r.toNNReal : ℝ)) :=
      NNReal.continuous_coe.comp continuous_real_toNNReal
    exact (by fun_prop : Continuous fun r : ℝ ↦
      (1 / 2 : ℝ) * (1 - Real.exp (-2 * (r.toNNReal : ℝ)))).integrableOn_Ioc.integrable
  have hU_int : Integrable (Function.uncurry U) (μ.prod P) := by
    refine ((integrable_const (1 : ℝ)).add hU2_int).mono' hU_meas
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, Pi.add_apply]; rw [Real.norm_eq_abs]
    nlinarith [sq_abs (U p.1 p.2), sq_nonneg (|U p.1 p.2| - 1)]
  exact ⟨hU2_int, hU_int⟩

/-- Concrete nonzero-drift ($\theta_\ast = 1$) Ornstein–Uhlenbeck witness on `stdWienerInfinitePi`
driven by `gluedWienerProcess`, verifying `IsLinearOU 1 1`, square-integrability and measurability
hypotheses, uniform second-moment bound $M_U = 1/2$, and $\mathrm{Var}(\tilde\Xi_n) \to 2/3$. -/
theorem exists_wiener_ouProcess_general_drift_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      ∃ (W X U : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ),
        (∀ r ω, W r ω = gluedWienerProcess r.toNNReal ω) ∧
        X = ouPos 1 1 0 0 gluedWienerProcess ∧
        U = ouVel 1 1 0 gluedWienerProcess ∧
        IsLinearOU 1 1 W X U ∧
        (∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) stdWienerInfinitePi) ∧
        (∀ ω, Continuous (U · ω)) ∧
        (∀ T : ℝ, 0 < T →
          Integrable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ (U p.1 p.2) ^ 2)
            ((volume.restrict (Ioc (0 : ℝ) T)).prod stdWienerInfinitePi)) ∧
        (∀ u : ℝ, ∫ ω, (U u ω) ^ 2 ∂stdWienerInfinitePi ≤ 1 / 2) ∧
        (∀ n : ℤ, 1 ≤ n →
          Tendsto (fun τ : ℝ ↦ Var[fun ω ↦ xiTilde (X · ω) 1 τ n; stdWienerInfinitePi])
            (𝓝[>] 0) (𝓝 (2 / 3))) := by
  let P := stdWienerInfinitePi; let B := gluedWienerProcess
  have hB : IsBrownianReal B P := isBrownianReal_gluedWienerProcess
  let W : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun r ω ↦ B r.toNNReal ω
  let X := ouPos 1 1 0 0 B; let U := ouVel 1 1 0 B
  have hOU : IsLinearOU 1 1 W X U := isLinearOU_ouProcess 1 1 0 0 continuous_gluedWienerProcess
  have hUc : ∀ ω, Continuous (U · ω) := fun ω ↦
    continuous_ouVel 1 1 0 (continuous_gluedWienerProcess ω)
  have hX_meas : ∀ t : ℝ, 0 ≤ t → AEMeasurable (fun ω ↦ X t ω) P := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | htp
    · rw [show (fun ω ↦ X 0 ω) = fun _ ↦ (0 : ℝ) by ext ω; simp [X, ouPos_def]]
      exact aemeasurable_const
    · rw [show (fun ω ↦ X t ω) = fun ω ↦ ∫ r in Ioc (0 : ℝ) t, U r ω ∂volume by
        ext ω; dsimp only [X, U]; simp [ouPos_def, intervalIntegral.integral_of_le htp.le]]
      exact (ouVel_unit_prod_props htp).2.integral_prod_right.aestronglyMeasurable.aemeasurable
  have hU_int : ∀ T : ℝ, 0 < T →
      Integrable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ (U p.1 p.2) ^ 2)
        ((volume.restrict (Ioc (0 : ℝ) T)).prod P) := fun _ hT ↦ (ouVel_unit_prod_props hT).1
  have hU_bound : ∀ u : ℝ, ∫ ω, (U u ω) ^ 2 ∂P ≤ 1 / 2 := fun u ↦ by
    rw [show U = ouVel 1 1 0 gluedWienerProcess from rfl, integral_sq_ouVel_unit u]
    nlinarith [Real.exp_pos (-2 * (u.toNNReal : ℝ))]
  have hlim : ∀ n : ℤ, 1 ≤ n →
      Tendsto (fun τ : ℝ ↦ Var[fun ω ↦ xiTilde (X · ω) 1 τ n; P]) (𝓝[>] 0) (𝓝 (2 / 3)) :=
    fun _ hn ↦ hOU.tendsto_variance_xiTilde_general_drift hB one_pos one_pos
      (fun _ _ ↦ rfl) hX_meas hUc (hU_int 1 one_pos) (fun u _ ↦ hU_bound u) hn
  exact ⟨inferInstance, W, X, U, fun _ _ ↦ rfl, rfl, rfl, hOU, hX_meas, hUc, hU_int, hU_bound,
    hlim⟩

end NonzeroDriftWitness

end Papers.arxiv_2406_14738

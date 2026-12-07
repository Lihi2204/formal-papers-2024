module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Fernández,
   J. Alfonso Bailón-Martínez, Juan E. Galeote-Cazorla, and F. Javier López-Martínez,
   "Analytical Characterization of the Operational Diversity Order in Fading Channels",
   arXiv:2405.09336 (v3), https://arxiv.org/abs/2405.09336. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_09336.LineOfSightChannels
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Operational Diversity Order in Two-Wave with Diffuse Power (TWDP) Fading Channels

Formalization of Section IV-C and Abstract item (ii) from
Fernández, Bailón-Martínez, Galeote-Cazorla, and López-Martínez (`arXiv:2405.09336v3`), proved
under standard Lean axioms using `Real.besselI` and `ProbabilityTheory.marcumQ 1`.

## Main declarations (in `Papers.arxiv_2405_09336`)

- Section IV-C definitions & $\Delta = 0$ reduction (`twdpPDF`, `twdpCDF`, `twdpODO`,
  `operationalDiversityOrder_twdp_eq`), density-integral & Lemma 1 (`twdpCDF_eq_fadingCDF`,
  `tendsto_twdpODO_atTop`), high-SNR expansion (`twdpEffectiveK`, `strictAntiOn_twdpEffectiveK`,
  `tendsto_twdpODO_sub_one_div_atTop`), and Abstract (ii) (`eventually_one_lt_twdpODO_atTop`,
  `exists_threshold_twdpODO_lt_one_near_one`, `exists_twdpODO_lt_one_twelve`).

## Source correspondence & formalization notes

- Section IV-C and Abstract item (ii); formalization discrepancies: None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2405_09336
open MeasureTheory Filter Topology PaperLib

/-! ### Section IV-C: TWDP Fading Definitions and Reduction at $\Delta = 0$ -/

/-- The auxiliary TWDP normalization ratio $\xi_0 = (K + 1) / \Omega_0$. -/
def twdpXi0 (K Ω₀ : ℝ) : ℝ := (K + 1) / Ω₀
theorem twdpXi0_def (K Ω₀ : ℝ) : twdpXi0 K Ω₀ = (K + 1) / Ω₀ := rfl

/-- The angle-dependent specular power parameter $\kappa_\theta = K (1 + \Delta \cos \theta)$. -/
def twdpKappa (K Δ θ : ℝ) : ℝ := K * (1 + Δ * Real.cos θ)
theorem twdpKappa_def (K Δ θ : ℝ) : twdpKappa K Δ θ = K * (1 + Δ * Real.cos θ) := rfl

/-- The probability density function of the normalized TWDP fading power coefficient $g$. -/
def twdpPDF (K Δ y : ℝ) : ℝ :=
  ((K + 1) / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
    Real.exp (-twdpKappa K Δ θ - (K + 1) * y) *
      Real.besselI 0 (2 * Real.sqrt (twdpKappa K Δ θ * (K + 1) * y))
theorem twdpPDF_def (K Δ y : ℝ) :
    twdpPDF K Δ y = ((K + 1) / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      Real.exp (-twdpKappa K Δ θ - (K + 1) * y) *
        Real.besselI 0 (2 * Real.sqrt (twdpKappa K Δ θ * (K + 1) * y)) := rfl

/-- The cumulative distribution function of the normalized TWDP fading power coefficient $g$. -/
def twdpCDF (K Δ y : ℝ) : ℝ :=
  1 - (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
    ProbabilityTheory.marcumQ 1 (Real.sqrt (2 * twdpKappa K Δ θ)) (Real.sqrt (2 * (K + 1) * y))
theorem twdpCDF_def (K Δ y : ℝ) :
    twdpCDF K Δ y = 1 - (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      ProbabilityTheory.marcumQ 1 (Real.sqrt (2 * twdpKappa K Δ θ))
        (Real.sqrt (2 * (K + 1) * y)) := rfl

/-- The closed-form operational diversity order $\delta_{\mathrm{TWDP}}$ (Eq. (14)). -/
def twdpODO (K Δ WTh Ω₀ : ℝ) : ℝ :=
  (WTh * twdpXi0 K Ω₀ / Real.pi) *
    ((∫ θ in (0 : ℝ)..Real.pi, Real.exp (-twdpKappa K Δ θ - WTh * twdpXi0 K Ω₀) *
        Real.besselI 0 (2 * Real.sqrt (twdpKappa K Δ θ * twdpXi0 K Ω₀ * WTh))) /
      (1 - (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        ProbabilityTheory.marcumQ 1 (Real.sqrt (2 * twdpKappa K Δ θ))
          (Real.sqrt (2 * twdpXi0 K Ω₀ * WTh))))
theorem twdpODO_def (K Δ WTh Ω₀ : ℝ) :
    twdpODO K Δ WTh Ω₀ = (WTh * twdpXi0 K Ω₀ / Real.pi) *
      ((∫ θ in (0 : ℝ)..Real.pi, Real.exp (-twdpKappa K Δ θ - WTh * twdpXi0 K Ω₀) *
          Real.besselI 0 (2 * Real.sqrt (twdpKappa K Δ θ * twdpXi0 K Ω₀ * WTh))) /
        (1 - (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          ProbabilityTheory.marcumQ 1 (Real.sqrt (2 * twdpKappa K Δ θ))
            (Real.sqrt (2 * twdpXi0 K Ω₀ * WTh)))) := rfl

/-- `operationalDiversityOrder` evaluated on TWDP fading equals `twdpODO`. -/
theorem operationalDiversityOrder_twdp_eq (K Δ WTh Ω₀ : ℝ) :
    operationalDiversityOrder (twdpPDF K Δ) (twdpCDF K Δ) WTh Ω₀ = twdpODO K Δ WTh Ω₀ := by
  rw [operationalDiversityOrder_def, twdpPDF_def, twdpCDF_def, twdpODO_def, twdpXi0_def]
  have ha : (K + 1) * (WTh / Ω₀) = WTh * ((K + 1) / Ω₀) := by ring
  have hb (θ : ℝ) : twdpKappa K Δ θ * (K + 1) * (WTh / Ω₀) =
      twdpKappa K Δ θ * ((K + 1) / Ω₀) * WTh := by ring
  have hc : 2 * (K + 1) * (WTh / Ω₀) = 2 * ((K + 1) / Ω₀) * WTh := by ring
  simp_rw [ha, hb, hc]; ring

/-- At $\Delta = 0$, $\kappa_\theta$ reduces to $K$. -/
@[simp] theorem twdpKappa_zero_right (K θ : ℝ) : twdpKappa K 0 θ = K := by simp [twdpKappa_def]

/-- At $\Delta = 0$, the TWDP PDF reduces to the Rician PDF. -/
@[simp] theorem twdpPDF_zero_right (K y : ℝ) : twdpPDF K 0 y = ricianPDF K y := by
  rw [twdpPDF_def, ricianPDF_def]
  simp only [twdpKappa_zero_right, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]; ring

/-- At $\Delta = 0$, the TWDP CDF reduces to the Rician CDF. -/
@[simp] theorem twdpCDF_zero_right (K y : ℝ) : twdpCDF K 0 y = ricianCDF K y := by
  rw [twdpCDF_def, ricianCDF_def]
  simp only [twdpKappa_zero_right, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]; ring_nf

/-- At $\Delta = 0$, the TWDP operational diversity order reduces to the Rician ODO. -/
theorem twdpODO_zero_right (K WTh Ω₀ : ℝ) : twdpODO K 0 WTh Ω₀ = ricianODO K WTh Ω₀ := by
  rw [← operationalDiversityOrder_twdp_eq, ← operationalDiversityOrder_rician_eq,
    operationalDiversityOrder_def, operationalDiversityOrder_def, twdpPDF_zero_right,
    twdpCDF_zero_right]

/-! ### Density-Integral Representation, Derivative, and Asymptotic Limit -/

/-- For $K \ge 0$ and $\Delta \in [0, 1]$, $\kappa_\theta \ge 0$. -/
theorem twdpKappa_nonneg {K Δ θ : ℝ} (hK : 0 ≤ K) (hΔ : Δ ∈ Set.Icc 0 1) :
    0 ≤ twdpKappa K Δ θ := by
  rw [twdpKappa_def]; have := Real.neg_one_le_cos θ; exact mul_nonneg hK (by nlinarith [hΔ.1, hΔ.2])

private theorem continuous_besselI_zero : Continuous (Real.besselI 0) := by
  simpa only [Nat.cast_zero] using Real.continuous_besselI_natCast 0

private theorem continuous_besselI_one : Continuous (Real.besselI 1) := by
  simpa only [Nat.cast_one] using Real.continuous_besselI_natCast 1

private theorem continuous_twdpPDF_theta (K Δ y : ℝ) :
    Continuous fun θ : ℝ ↦ Real.exp (-twdpKappa K Δ θ - (K + 1) * y) *
      Real.besselI 0 (2 * Real.sqrt (twdpKappa K Δ θ * (K + 1) * y)) := by
  have hkap : Continuous fun θ : ℝ ↦ twdpKappa K Δ θ := by unfold twdpKappa; fun_prop
  exact (Real.continuous_exp.comp (hkap.neg.sub continuous_const)).mul
    (continuous_besselI_zero.comp (continuous_const.mul
      (Real.continuous_sqrt.comp ((hkap.mul continuous_const).mul continuous_const))))

/-- Continuity of the TWDP fading PDF $y \mapsto f_{\mathrm{TWDP}}(K, \Delta, y)$. -/
theorem continuous_twdpPDF (K Δ : ℝ) : Continuous (twdpPDF K Δ) := by
  have hk : Continuous fun p : ℝ × ℝ ↦ Real.exp (-twdpKappa K Δ p.2 - (K + 1) * p.1) *
      Real.besselI 0 (2 * Real.sqrt (twdpKappa K Δ p.2 * (K + 1) * p.1)) := by
    have hkap : Continuous fun p : ℝ × ℝ ↦ twdpKappa K Δ p.2 := by unfold twdpKappa; fun_prop
    exact (Real.continuous_exp.comp (hkap.neg.sub (continuous_const.mul continuous_fst))).mul
      (continuous_besselI_zero.comp (continuous_const.mul
        (Real.continuous_sqrt.comp ((hkap.mul continuous_const).mul continuous_fst))))
  unfold twdpPDF
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hk 0 Real.pi)

/-- For $K > -1$ and $\Delta, y \in \mathbb{R}$, $f_{\mathrm{TWDP}}(K, \Delta, y) > 0$. -/
theorem twdpPDF_pos {K Δ : ℝ} (hK : -1 < K) (y : ℝ) : 0 < twdpPDF K Δ y := by
  rw [twdpPDF_def]
  let c : ℝ := Real.exp (-(|K| * (1 + |Δ|)) - (K + 1) * y)
  have hle : Real.pi * c ≤ ∫ θ in (0 : ℝ)..Real.pi,
      Real.exp (-twdpKappa K Δ θ - (K + 1) * y) *
        Real.besselI 0 (2 * Real.sqrt (twdpKappa K Δ θ * (K + 1) * y)) := by
    simpa using intervalIntegral.integral_mono_on Real.pi_pos.le intervalIntegrable_const
      ((continuous_twdpPDF_theta K Δ y).intervalIntegrable (μ := volume) 0 Real.pi) fun θ _ ↦ by
        have hkap_abs : twdpKappa K Δ θ ≤ |K| * (1 + |Δ|) := by
          rw [twdpKappa_def]
          refine (le_abs_self _).trans ?_; rw [abs_mul]; gcongr
          refine (abs_add_le _ _).trans ?_; rw [abs_one, abs_mul]
          linarith [mul_le_of_le_one_right (abs_nonneg Δ) (Real.abs_cos_le_one θ)]
        exact (Real.exp_le_exp.mpr (by linarith)).trans
          (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_besselI_zero_left _))
  exact mul_pos (div_pos (by linarith) Real.pi_pos)
    (lt_of_lt_of_le (mul_pos Real.pi_pos (Real.exp_pos _)) hle)

/-- For $K \ge 0$, $\Delta \in [0, 1]$, $y \ge 0$, `twdpCDF K Δ y = fadingCDF (twdpPDF K Δ) 0 y`. -/
theorem twdpCDF_eq_fadingCDF {K Δ y : ℝ} (hK : 0 ≤ K) (hΔ : Δ ∈ Set.Icc 0 1) (hy : 0 ≤ y) :
    twdpCDF K Δ y = fadingCDF (twdpPDF K Δ) 0 y := by
  rw [twdpCDF_def, fadingCDF_def]; have hK1 : 0 < K + 1 := by linarith
  let F : ℝ → ℝ → ℝ := fun θ u ↦ Real.exp (-twdpKappa K Δ θ - (K + 1) * u) *
    Real.besselI 0 (2 * Real.sqrt (twdpKappa K Δ θ * (K + 1) * u))
  have hF_cont : Continuous (Function.uncurry F) := by
    have hkap : Continuous fun p : ℝ × ℝ ↦ twdpKappa K Δ p.1 := by unfold twdpKappa; fun_prop
    exact (Real.continuous_exp.comp (hkap.neg.sub (continuous_const.mul continuous_snd))).mul
      (continuous_besselI_zero.comp (continuous_const.mul
        (Real.continuous_sqrt.comp ((hkap.mul continuous_const).mul continuous_snd))))
  let g : ℝ → ℝ := fun θ ↦ (K + 1) * ∫ u in (0 : ℝ)..y, F θ u
  have hg_cont : Continuous g := continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 y)
  have hmarcum (θ : ℝ) : ProbabilityTheory.marcumQ 1 (Real.sqrt (2 * twdpKappa K Δ θ))
      (Real.sqrt (2 * (K + 1) * y)) = 1 - g θ := by
    have hkap := twdpKappa_nonneg hK hΔ (θ := θ)
    have h1 := one_sub_marcumQ_one_eq_integral (Real.sqrt_nonneg (2 * twdpKappa K Δ θ))
      (Real.sqrt_nonneg (2 * (K + 1) * y))
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      show 2 * (K + 1) * y / 2 = (K + 1) * y by ring,
      show 2 * twdpKappa K Δ θ / 2 = twdpKappa K Δ θ by ring] at h1
    have hcomp := congrArg ((K + 1) * ·) (intervalIntegral.integral_comp_mul_left (fun t ↦
      Real.exp (-twdpKappa K Δ θ - t) * Real.besselI 0 (2 * Real.sqrt (twdpKappa K Δ θ * t)))
      hK1.ne' (a := 0) (b := y))
    simp only [mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hK1.ne', one_mul] at hcomp
    have ha : ∫ t in (0 : ℝ)..((K + 1) * y), Real.exp (-t - twdpKappa K Δ θ) *
        Real.besselI 0 (Real.sqrt (2 * twdpKappa K Δ θ) * Real.sqrt (2 * t)) =
        ∫ t in (0 : ℝ)..((K + 1) * y), Real.exp (-twdpKappa K Δ θ - t) *
          Real.besselI 0 (2 * Real.sqrt (twdpKappa K Δ θ * t)) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by positivity)] at ht; have ht0 : 0 ≤ t := ht.1
        rw [← Real.sqrt_mul (by positivity), show 2 * twdpKappa K Δ θ * (2 * t) =
          (2 : ℝ) ^ 2 * (twdpKappa K Δ θ * t) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq two_pos.le, show -t - twdpKappa K Δ θ = -twdpKappa K Δ θ - t by ring]
    linarith [h1, ha.trans hcomp.symm]
  rw [intervalIntegral.integral_congr fun θ _ ↦ hmarcum θ,
    intervalIntegral.integral_sub intervalIntegrable_const (hg_cont.intervalIntegrable 0 Real.pi),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc 0 Real.pi)).prod (volume.restrict (Set.uIoc 0 y))) := by
    rw [Measure.prod_restrict, Set.uIoc_of_le Real.pi_pos.le, Set.uIoc_of_le hy]
    exact (hF_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap := MeasureTheory.intervalIntegral_integral_swap (a := 0) (b := Real.pi)
    (μ := volume.restrict (Set.uIoc 0 y)) hF_int
  simp_rw [Set.uIoc_of_le hy, ← intervalIntegral.integral_of_le hy] at hswap
  rw [show 1 - (1 / Real.pi) * (Real.pi - ∫ θ in (0 : ℝ)..Real.pi, g θ) =
      ((K + 1) / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, ∫ u in (0 : ℝ)..y, F θ u by
    dsimp [g]; rw [intervalIntegral.integral_const_mul]; field_simp [Real.pi_ne_zero]; ring,
    hswap, ← intervalIntegral.integral_const_mul]; rfl

/-- Derivative of `twdpCDF K Δ` on $(0, \infty)$ is `twdpPDF K Δ`. -/
theorem hasDerivAt_twdpCDF {K Δ y : ℝ} (hK : 0 ≤ K) (hΔ : Δ ∈ Set.Icc 0 1) (hy : 0 < y) :
    HasDerivAt (twdpCDF K Δ) (twdpPDF K Δ y) y := by
  refine (hasDerivAt_fadingCDF (continuous_twdpPDF K Δ) 0 y).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hy] with u hu; exact twdpCDF_eq_fadingCDF hK hΔ hu.le

/-- For $K \ge 0$, $\Delta \in [0, 1]$, and $y > 0$, `twdpCDF K Δ y > 0`. -/
theorem twdpCDF_pos {K Δ y : ℝ} (hK : 0 ≤ K) (hΔ : Δ ∈ Set.Icc 0 1) (hy : 0 < y) :
    0 < twdpCDF K Δ y := by
  rw [twdpCDF_eq_fadingCDF hK hΔ hy.le, fadingCDF_def]
  exact intervalIntegral.integral_pos hy (continuous_twdpPDF K Δ).continuousOn
    (fun u _ ↦ (twdpPDF_pos (by linarith) u).le) ⟨0, ⟨le_rfl, hy.le⟩, twdpPDF_pos (by linarith) 0⟩

/-- For $K \ge 0$, $\Delta \in [0, 1]$, and $W_{\mathrm{th}}, \Omega_0 > 0$, `0 < twdpODO`. -/
theorem twdpODO_pos {K Δ WTh Ω₀ : ℝ} (hK : 0 ≤ K) (hΔ : Δ ∈ Set.Icc 0 1) (hW : 0 < WTh)
    (hΩ₀ : 0 < Ω₀) : 0 < twdpODO K Δ WTh Ω₀ := by
  rw [← operationalDiversityOrder_twdp_eq]
  exact operationalDiversityOrder_pos hW hΩ₀ (twdpPDF_pos (by linarith) _)
    (twdpCDF_pos hK hΔ (div_pos hW hΩ₀))

/-- Lemma 1 instantiated to the TWDP fading channel. -/
theorem rpow_ten_linearApprox_twdp_eq {K Δ WTh Ω₀ Ω : ℝ} (hK : 0 ≤ K) (hΔ : Δ ∈ Set.Icc 0 1)
    (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) (hΩ : 0 < Ω) :
    (10 : ℝ) ^ linearApprox (logOutageProbDB (twdpCDF K Δ) WTh) (RadioPropagation.toDecibel Ω)
        (RadioPropagation.toDecibel Ω₀) =
      odoOutageApprox (twdpPDF K Δ) (twdpCDF K Δ) WTh Ω₀ Ω :=
  rpow_ten_linearApprox_logOutageProbDB_eq_odoOutageApprox
    (hasDerivAt_twdpCDF hK hΔ (div_pos hW hΩ₀)) hΩ₀ hΩ (twdpCDF_pos hK hΔ (div_pos hW hΩ₀))

/-- Asymptotic limit $\lim_{\Omega_0 \to \infty} \delta_{\mathrm{TWDP}} = 1$. -/
theorem tendsto_twdpODO_atTop {K Δ WTh : ℝ} (hK : 0 ≤ K) (hΔ : Δ ∈ Set.Icc 0 1) (hW : 0 < WTh) :
    Tendsto (twdpODO K Δ WTh) atTop (nhds 1) := by
  refine (tendsto_operationalDiversityOrder_atTop_of_hasDerivAt_zero hW
    (by simp [fadingCDF_def] : fadingCDF (twdpPDF K Δ) 0 0 = 0)
    (hasDerivAt_fadingCDF (continuous_twdpPDF K Δ) 0 0) (continuous_twdpPDF K Δ).continuousAt
    (twdpPDF_pos (by linarith) 0).ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω₀ hΩ₀
  rw [← operationalDiversityOrder_twdp_eq, operationalDiversityOrder_def,
    operationalDiversityOrder_def, twdpCDF_eq_fadingCDF hK hΔ (div_pos hW hΩ₀).le]

/-! ### Effective Rician Factor, High-SNR Expansion, and Attenuation Analysis -/

/-- The effective Rician factor $K_{\mathrm{eff}}(K, \Delta)$. -/
def twdpEffectiveK (K Δ : ℝ) : ℝ :=
  K * (1 - Δ * (Real.besselI 1 (K * Δ) / Real.besselI 0 (K * Δ)))
theorem twdpEffectiveK_def (K Δ : ℝ) :
    twdpEffectiveK K Δ = K * (1 - Δ * (Real.besselI 1 (K * Δ) / Real.besselI 0 (K * Δ))) := rfl

private theorem besselI_zero_neg (x : ℝ) : Real.besselI 0 (-x) = Real.besselI 0 x := by
  have h1 := Real.hasSum_besselI_natCast 0 (-x); have h2 := Real.hasSum_besselI_natCast 0 x
  simp only [Nat.cast_zero, Nat.add_zero, neg_div, pow_mul, neg_sq] at h1 h2
  exact h1.unique h2

private theorem besselI_one_neg (x : ℝ) : Real.besselI 1 (-x) = -Real.besselI 1 x := by
  have h1 := Real.hasSum_besselI_natCast 1 (-x); have h2 := (Real.hasSum_besselI_natCast 1 x).neg
  simp only [Nat.cast_one] at h1 h2
  rw [show (fun j : ℕ ↦ (-x / 2) ^ (2 * j + 1) / (j.factorial * (j + 1).factorial : ℝ)) =
      fun j : ℕ ↦ -((x / 2) ^ (2 * j + 1) / (j.factorial * (j + 1).factorial : ℝ)) from
    funext fun j ↦ by rw [neg_div, pow_add, pow_one, pow_mul, neg_sq, ← pow_mul]; ring] at h1
  exact h1.unique h2

private theorem integral_zero_pi_exp_mul_cos_mul_cos (x : ℝ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) * Real.cos ((n : ℝ) * θ) =
      Real.pi * Real.besselI n x := by
  have hfull := Real.integral_exp_mul_cos_mul_cos x n
  have hcont : Continuous fun θ : ℝ ↦ Real.exp (x * Real.cos θ) * Real.cos ((n : ℝ) * θ) := by
    fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-Real.pi) 0)
    (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
  have hc := intervalIntegral.integral_comp_neg
    (fun θ ↦ Real.exp (x * Real.cos θ) * Real.cos ((n : ℝ) * θ)) (a := 0) (b := Real.pi)
  simp only [Real.cos_neg, mul_neg, neg_zero] at hc; linarith

/-- Integral representation of the effective Rician factor for $K, \Delta \in \mathbb{R}$. -/
theorem twdpEffectiveK_eq_integral_div (K Δ : ℝ) :
    twdpEffectiveK K Δ =
      (∫ θ in (0 : ℝ)..Real.pi, twdpKappa K Δ θ * Real.exp (-twdpKappa K Δ θ)) /
        (∫ θ in (0 : ℝ)..Real.pi, Real.exp (-twdpKappa K Δ θ)) := by
  have hi0 := integral_zero_pi_exp_mul_cos_mul_cos (-(K * Δ)) 0
  have hi1 := integral_zero_pi_exp_mul_cos_mul_cos (-(K * Δ)) 1
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.cast_one, one_mul,
    besselI_zero_neg, besselI_one_neg] at hi0 hi1
  have h0 : ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-twdpKappa K Δ θ) =
      Real.exp (-K) * (Real.pi * Real.besselI 0 (K * Δ)) := by
    rw [← hi0, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [twdpKappa_def, ← Real.exp_add]; congr 1; ring
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, twdpKappa K Δ θ * Real.exp (-twdpKappa K Δ θ) =
      Real.exp (-K) * Real.pi * K * (Real.besselI 0 (K * Δ) - Δ * Real.besselI 1 (K * Δ)) := by
    rw [show (∫ θ in (0 : ℝ)..Real.pi, twdpKappa K Δ θ * Real.exp (-twdpKappa K Δ θ)) =
        ∫ θ in (0 : ℝ)..Real.pi, (Real.exp (-K) * K * Real.exp (-(K * Δ) * Real.cos θ) +
          Real.exp (-K) * (K * Δ) * (Real.exp (-(K * Δ) * Real.cos θ) * Real.cos θ)) from
      intervalIntegral.integral_congr fun θ _ ↦ by
        rw [twdpKappa_def, show -(K * (1 + Δ * Real.cos θ)) =
          -K + -(K * Δ) * Real.cos θ by ring, Real.exp_add]; ring,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hi0, hi1]; ring
  rw [h0, h1, twdpEffectiveK_def]
  field_simp [(Real.exp_pos _).ne', Real.pi_ne_zero, (Real.besselI_zero_left_pos _).ne']

private theorem exp_neg_sub_linear_bound {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ Real.exp (-w) - (1 - w) ∧ Real.exp (-w) - (1 - w) ≤ w ^ 2 / 2 := by
  let h : ℝ → ℝ := fun t ↦ Real.exp (-t) - 1 + t - t ^ 2 / 2
  have hd (t : ℝ) : HasDerivAt h (-Real.exp (-t) + 1 - t) t :=
    (((hasDerivAt_neg' t).exp.sub_const 1).add (hasDerivAt_id' t)).sub
      ((hasDerivAt_pow 2 t).div_const 2) |>.congr_deriv (by ring)
  have h0 := (antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (by unfold h; fun_prop : Continuous h).continuousOn
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt)
    fun t _ ↦ by rw [(hd t).deriv]; linarith [Real.add_one_le_exp (-t)])
      (le_rfl : (0 : ℝ) ∈ _) hw hw
  simp only [h, neg_zero, Real.exp_zero, sub_self, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h0
  exact ⟨by linarith [Real.add_one_le_exp (-w)], by linarith⟩

private theorem besselI_zero_sqrt_hasSum (z : ℝ) (hz : 0 ≤ z) :
    HasSum (fun j : ℕ ↦ z ^ j / ((j.factorial : ℝ) ^ 2)) (Real.besselI 0 (2 * Real.sqrt z)) := by
  have h0 := Real.hasSum_besselI_natCast 0 (2 * Real.sqrt z); simp only [Nat.cast_zero] at h0
  rwa [show (fun j : ℕ ↦ (2 * Real.sqrt z / 2) ^ (2 * j + 0) /
      (j.factorial * (j + 0).factorial : ℝ)) = fun j : ℕ ↦ z ^ j / ((j.factorial : ℝ) ^ 2) from
    funext fun j ↦ by
      simp [show 2 * Real.sqrt z / 2 = Real.sqrt z by ring, pow_mul, Real.sq_sqrt hz, sq]] at h0

private theorem besselI_zero_sqrt_le_exp {z : ℝ} (hz : 0 ≤ z) :
    Real.besselI 0 (2 * Real.sqrt z) ≤ Real.exp z := by
  refine hasSum_le (fun j ↦ ?_) (besselI_zero_sqrt_hasSum z hz) (by
    simpa only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (NormedSpace.expSeries_div_summable z).hasSum)
  have hpos : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos j)
  exact div_le_div_of_nonneg_left (pow_nonneg hz j) hpos
    (by rw [sq]; exact le_mul_of_one_le_right hpos.le (Nat.one_le_cast.mpr (Nat.factorial_pos j)))

private theorem besselI_zero_sqrt_sub_linear_bound {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ Real.besselI 0 (2 * Real.sqrt z) - (1 + z) ∧
      Real.besselI 0 (2 * Real.sqrt z) - (1 + z) ≤ (z ^ 2 / 4) * Real.exp z := by
  have hshift : HasSum (fun j : ℕ ↦ z ^ (j + 2) / (((j + 2).factorial : ℝ) ^ 2))
      (Real.besselI 0 (2 * Real.sqrt z) - (1 + z)) := by
    simpa [Finset.sum_range_succ] using (hasSum_nat_add_iff' 2).mpr (besselI_zero_sqrt_hasSum z hz)
  have hexp : HasSum (fun j : ℕ ↦ (z ^ 2 / 4) * (z ^ j / (j.factorial : ℝ)))
      ((z ^ 2 / 4) * Real.exp z) := by
    simpa only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (NormedSpace.expSeries_div_summable z).hasSum.mul_left (z ^ 2 / 4)
  refine ⟨hshift.nonneg fun _ ↦ by positivity, hasSum_le (fun j ↦ ?_) hshift hexp⟩
  have h2 : 2 * j.factorial ≤ (j + 2).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hfac : 4 * (j.factorial : ℝ) ≤ ((j + 2).factorial : ℝ) ^ 2 := by
    exact_mod_cast (by nlinarith [Nat.factorial_pos j] : 4 * j.factorial ≤ (j + 2).factorial ^ 2)
  rw [show (z ^ 2 / 4) * (z ^ j / (j.factorial : ℝ)) = z ^ (j + 2) / (4 * (j.factorial : ℝ)) by
    rw [pow_add]; ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

private theorem twdpKernel_taylor_bound {K Δ : ℝ} (hK : 0 ≤ K) (hΔ : Δ ∈ Set.Icc 0 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |Real.exp (-((K + 1) * u)) *
          Real.besselI 0 (2 * Real.sqrt (twdpKappa K Δ θ * (K + 1) * u)) -
        (1 + (twdpKappa K Δ θ - 1) * (K + 1) * u)| ≤ M * u ^ 2 := by
  let b : ℝ := K + 1; have hb_pos : 0 < b := by linarith
  let M : ℝ := b ^ 2 * Real.exp (2 * K * b) / 2 +
    (1 + b) * (K ^ 2 * b ^ 2 * Real.exp (2 * K * b)) + 2 * K * b ^ 2
  refine ⟨M, by positivity, fun θ u hu ↦ ?_⟩
  set a : ℝ := twdpKappa K Δ θ; set w : ℝ := b * u; set z : ℝ := a * w
  have ha0 : 0 ≤ a := twdpKappa_nonneg hK hΔ
  have ha_le : a ≤ 2 * K := by
    dsimp [a]; rw [twdpKappa_def]
    have := (mul_le_of_le_one_right hΔ.1 (Real.cos_le_one θ)).trans hΔ.2; nlinarith
  have hw0 : 0 ≤ w := mul_nonneg hb_pos.le hu.1; have hz0 : 0 ≤ z := mul_nonneg ha0 hw0
  have hz_le : z ≤ 2 * K * b :=
    mul_le_mul ha_le (mul_le_of_le_one_right hb_pos.le hu.2) hw0 (by positivity)
  rw [show twdpKappa K Δ θ * (K + 1) * u = z by dsimp [a, b, w, z]; ring,
    show Real.exp (-((K + 1) * u)) * Real.besselI 0 (2 * Real.sqrt z) -
      (1 + (twdpKappa K Δ θ - 1) * (K + 1) * u) =
      (Real.exp (-w) - (1 - w)) * Real.besselI 0 (2 * Real.sqrt z) +
        (1 - w) * (Real.besselI 0 (2 * Real.sqrt z) - (1 + z)) - a * w ^ 2 by
      dsimp [a, b, w, z]; ring]
  have hI0_le := (besselI_zero_sqrt_le_exp hz0).trans (Real.exp_le_exp.mpr hz_le)
  obtain ⟨hexp_nn, hexp_le⟩ := exp_neg_sub_linear_bound hw0
  obtain ⟨hbes_nn, hbes_le⟩ := besselI_zero_sqrt_sub_linear_bound hz0
  have h1 : |(Real.exp (-w) - (1 - w)) * Real.besselI 0 (2 * Real.sqrt z)| ≤
      (b ^ 2 * Real.exp (2 * K * b) / 2) * u ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg hexp_nn (Real.besselI_zero_left_pos _).le)]
    exact (mul_le_mul hexp_le hI0_le (Real.besselI_zero_left_pos _).le (by positivity)).trans_eq
      (by dsimp [w]; ring)
  have h2 : |(1 - w) * (Real.besselI 0 (2 * Real.sqrt z) - (1 + z))| ≤
      ((1 + b) * (K ^ 2 * b ^ 2 * Real.exp (2 * K * b))) * u ^ 2 := by
    rw [abs_mul, abs_of_nonneg hbes_nn]
    have h1w : |1 - w| ≤ 1 + b :=
      abs_le.mpr ⟨by linarith [mul_le_of_le_one_right hb_pos.le hu.2], by linarith⟩
    have hz_sq : z ^ 2 ≤ 4 * K ^ 2 * b ^ 2 * u ^ 2 := by
      rw [show z = a * b * u by dsimp [w, z]; ring]
      nlinarith [mul_nonneg (sq_nonneg u) (by positivity : 0 ≤ (2 * K) ^ 2 * b ^ 2),
        show a ^ 2 ≤ (2 * K) ^ 2 by nlinarith]
    exact (mul_le_mul h1w (hbes_le.trans (mul_le_mul (div_le_div_of_nonneg_right hz_sq
      (by norm_num)) (Real.exp_le_exp.mpr hz_le) (Real.exp_pos _).le (by positivity)))
      hbes_nn (by positivity)).trans_eq (by ring)
  have h3 : |a * w ^ 2| ≤ (2 * K * b ^ 2) * u ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg ha0 (sq_nonneg w)), show w ^ 2 = b ^ 2 * u ^ 2 by dsimp [w]; ring]
    exact (mul_le_mul_of_nonneg_right ha_le (by positivity)).trans_eq (by ring)
  refine (abs_sub _ _).trans (le_trans (add_le_add_left (abs_add_le _ _) _) ?_); dsimp [M]; linarith

private theorem twdpPDF_zero_eq (K Δ : ℝ) :
    twdpPDF K Δ 0 = ((K + 1) / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-twdpKappa K Δ θ) := by
  rw [twdpPDF_def]; congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by simp [Real.besselI_zero]

private theorem twdpPDF_taylor_err {K Δ : ℝ} (hK : 0 ≤ K) (hΔ : Δ ∈ Set.Icc 0 1) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |twdpPDF K Δ u - (twdpPDF K Δ 0 + ((K + 1) ^ 2 / Real.pi *
        ∫ θ in (0 : ℝ)..Real.pi, (twdpKappa K Δ θ - 1) * Real.exp (-twdpKappa K Δ θ)) * u)| ≤
        M' * u ^ 2 := by
  obtain ⟨M, hM0, hbound⟩ := twdpKernel_taylor_bound hK hΔ
  refine ⟨(K + 1) * M, mul_nonneg (by linarith) hM0, fun u hu ↦ ?_⟩
  let c₀ : ℝ := twdpPDF K Δ 0
  let c₁ : ℝ := (K + 1) ^ 2 / Real.pi *
    ∫ θ in (0 : ℝ)..Real.pi, (twdpKappa K Δ θ - 1) * Real.exp (-twdpKappa K Δ θ)
  have hc₁_i : c₁ * u = ((K + 1) / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      Real.exp (-twdpKappa K Δ θ) * ((twdpKappa K Δ θ - 1) * (K + 1) * u) := by
    dsimp [c₁]
    rw [show (K + 1) ^ 2 / Real.pi * (∫ θ in (0 : ℝ)..Real.pi, (twdpKappa K Δ θ - 1) *
        Real.exp (-twdpKappa K Δ θ)) * u = ((K + 1) / Real.pi) * (((K + 1) * u) *
        ∫ θ in (0 : ℝ)..Real.pi, (twdpKappa K Δ θ - 1) * Real.exp (-twdpKappa K Δ θ)) by ring,
      ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  let diff : ℝ → ℝ := fun θ ↦ Real.exp (-twdpKappa K Δ θ) * (Real.exp (-((K + 1) * u)) *
    Real.besselI 0 (2 * Real.sqrt (twdpKappa K Δ θ * (K + 1) * u)) -
    (1 + (twdpKappa K Δ θ - 1) * (K + 1) * u))
  have hb : IntervalIntegrable (fun θ ↦ Real.exp (-twdpKappa K Δ θ)) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by unfold twdpKappa; fun_prop) 0 Real.pi
  have hc : IntervalIntegrable (fun θ ↦ Real.exp (-twdpKappa K Δ θ) *
      ((twdpKappa K Δ θ - 1) * (K + 1) * u)) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by unfold twdpKappa; fun_prop) 0 Real.pi
  have hdiff : twdpPDF K Δ u - (c₀ + c₁ * u) =
      ((K + 1) / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, diff θ := by
    rw [twdpPDF_def, show c₀ = _ from twdpPDF_zero_eq K Δ, hc₁_i, ← mul_add, ← mul_sub,
      ← intervalIntegral.integral_add hb hc, ← intervalIntegral.integral_sub
        ((continuous_twdpPDF_theta K Δ u).intervalIntegrable 0 Real.pi) (hb.add hc)]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by
      dsimp [diff]; rw [show -twdpKappa K Δ θ - (K + 1) * u =
        -twdpKappa K Δ θ + -((K + 1) * u) by ring, Real.exp_add]; ring
  have hdiff_cont : Continuous diff :=
    (by unfold twdpKappa; fun_prop : Continuous fun θ ↦ Real.exp (-twdpKappa K Δ θ)).mul
      ((continuous_const.mul (continuous_besselI_zero.comp (continuous_const.mul
        (Real.continuous_sqrt.comp (by unfold twdpKappa; fun_prop))))).sub
        (by unfold twdpKappa; fun_prop))
  have hmono : ∫ θ in (0 : ℝ)..Real.pi, |diff θ| ≤ Real.pi * (M * u ^ 2) := by
    simpa using intervalIntegral.integral_mono_on Real.pi_pos.le
      (hdiff_cont.abs.intervalIntegrable (μ := volume) 0 Real.pi)
      (intervalIntegrable_const (μ := volume)) fun θ _ ↦ by
        dsimp [diff]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (twdpKappa_nonneg hK hΔ)))
          (hbound θ u hu) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hnorm := (intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := diff) Real.pi_pos.le).trans (by simpa [Real.norm_eq_abs] using hmono)
  rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg (by linarith) Real.pi_pos.le)]
  exact (mul_le_mul_of_nonneg_left hnorm (div_nonneg (by linarith) Real.pi_pos.le)).trans_eq
    (by field_simp [Real.pi_ne_zero])

/-- **Section IV-C Second-Order High-SNR Expansion**: For $K \ge 0$, $\Delta \in [0, 1]$, and
$W_{\mathrm{th}} > 0$,
$\lim_{\Omega_0 \to \infty} \frac{\delta_{\mathrm{TWDP}} - 1}{W_{\mathrm{th}} / \Omega_0} =
\frac{K + 1}{2}\left(K_{\mathrm{eff}}(K, \Delta) - 1\right)$. -/
theorem tendsto_twdpODO_sub_one_div_atTop {K Δ WTh : ℝ} (hK : 0 ≤ K) (hΔ : Δ ∈ Set.Icc 0 1)
    (hW : 0 < WTh) :
    Tendsto (fun Ω₀ ↦ (twdpODO K Δ WTh Ω₀ - 1) / (WTh / Ω₀)) atTop
      (nhds ((K + 1) / 2 * (twdpEffectiveK K Δ - 1))) := by
  let c₀ : ℝ := twdpPDF K Δ 0
  let c₁ : ℝ := (K + 1) ^ 2 / Real.pi *
    ∫ θ in (0 : ℝ)..Real.pi, (twdpKappa K Δ θ - 1) * Real.exp (-twdpKappa K Δ θ)
  have hc₀_pos : 0 < c₀ := twdpPDF_pos (by linarith) 0
  have hc_ratio : (c₁ / 2) / c₀ = (K + 1) / 2 * (twdpEffectiveK K Δ - 1) := by
    have hI_pos := intervalIntegral.integral_pos Real.pi_pos
      (Continuous.continuousOn (by unfold twdpKappa; fun_prop))
      (fun θ _ ↦ (Real.exp_pos (-twdpKappa K Δ θ)).le) ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, Real.exp_pos _⟩
    rw [twdpEffectiveK_eq_integral_div, show c₀ = _ from twdpPDF_zero_eq K Δ]; dsimp [c₁]
    rw [show (∫ θ in (0 : ℝ)..Real.pi, (twdpKappa K Δ θ - 1) * Real.exp (-twdpKappa K Δ θ)) =
        (∫ θ in (0 : ℝ)..Real.pi, twdpKappa K Δ θ * Real.exp (-twdpKappa K Δ θ)) -
          ∫ θ in (0 : ℝ)..Real.pi, Real.exp (-twdpKappa K Δ θ) by
      rw [← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by unfold twdpKappa; fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by unfold twdpKappa; fun_prop) 0 Real.pi)]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring]
    field_simp [hI_pos.ne', show K + 1 ≠ 0 by linarith, Real.pi_ne_zero]
  obtain ⟨M', _, hpdf_err⟩ := twdpPDF_taylor_err hK hΔ
  have hy_nhds : Tendsto (fun Ω₀ : ℝ ↦ WTh / Ω₀) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun Ω₀ : ℝ ↦ twdpCDF K Δ (WTh / Ω₀) / (WTh / Ω₀)) atTop (nhds c₀) := by
    have hslope : Tendsto (fun y : ℝ ↦ fadingCDF (twdpPDF K Δ) 0 y / y)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds c₀) := by
      simpa [show fadingCDF (twdpPDF K Δ) 0 0 = 0 by simp [fadingCDF_def], div_eq_inv_mul] using
        (hasDerivAt_fadingCDF (continuous_twdpPDF K Δ) 0 0).tendsto_slope_zero
    refine (hslope.comp (tendsto_nhdsWithin_iff.mpr ⟨hy_nhds,
      (eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ (div_pos hW h).ne'⟩)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω₀ hΩ₀
    exact twdpCDF_eq_fadingCDF hK hΔ (div_pos hW hΩ₀).le ▸ rfl
  have hnum : Tendsto (fun Ω₀ : ℝ ↦
      ((WTh / Ω₀) * twdpPDF K Δ (WTh / Ω₀) - twdpCDF K Δ (WTh / Ω₀)) / (WTh / Ω₀) ^ 2)
      atTop (nhds (c₁ / 2)) := by
    have hbound_y : ∀ y ∈ Set.Ioc (0 : ℝ) 1,
        |((y * twdpPDF K Δ y - twdpCDF K Δ y) / y ^ 2) - c₁ / 2| ≤ (4 * M' / 3) * y := by
      intro y ⟨hy0, hy1⟩
      have hpoly : ∫ u in (0 : ℝ)..y, (c₀ + c₁ * u) = c₀ * y + c₁ / 2 * y ^ 2 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f :=
          fun t : ℝ ↦ c₀ * t + c₁ / 2 * t ^ 2)
          (fun u _ ↦ (((hasDerivAt_id' u).const_mul c₀).add
            ((hasDerivAt_pow 2 u).const_mul (c₁ / 2))).congr_deriv (by ring))
          (Continuous.intervalIntegrable (by fun_prop) 0 y)]; ring
      have hcdf_err : |twdpCDF K Δ y - (c₀ * y + c₁ / 2 * y ^ 2)| ≤ (M' / 3) * y ^ 3 := by
        rw [twdpCDF_eq_fadingCDF hK hΔ hy0.le, fadingCDF_def, ← hpoly,
          ← intervalIntegral.integral_sub ((continuous_twdpPDF K Δ).intervalIntegrable 0 y)
            (Continuous.intervalIntegrable (by fun_prop) 0 y)]
        have hm := intervalIntegral.integral_mono_on hy0.le
          (((continuous_twdpPDF K Δ).sub (by fun_prop)).abs.intervalIntegrable (μ := volume) 0 y)
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 y)
          fun u hu ↦ hpdf_err u ⟨hu.1, hu.2.trans hy1⟩
        have hp : ∫ u in (0 : ℝ)..y, M' * u ^ 2 = (M' / 3) * y ^ 3 := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
            ((hasDerivAt_pow 3 u).const_mul (M' / 3)).congr_deriv (by ring))
            (Continuous.intervalIntegrable (by fun_prop) 0 y)]; ring
        simpa [Real.norm_eq_abs, hp] using (intervalIntegral.norm_integral_le_integral_norm
          (μ := volume) (f := fun u ↦ twdpPDF K Δ u - (c₀ + c₁ * u)) hy0.le).trans hm
      have hmain : |(y * twdpPDF K Δ y - twdpCDF K Δ y) - c₁ / 2 * y ^ 2| ≤
          (4 * M' / 3) * y ^ 3 := by
        rw [show (y * twdpPDF K Δ y - twdpCDF K Δ y) - c₁ / 2 * y ^ 2 =
            y * (twdpPDF K Δ y - (c₀ + c₁ * y)) -
              (twdpCDF K Δ y - (c₀ * y + c₁ / 2 * y ^ 2)) by ring]
        have hyerr : |y * (twdpPDF K Δ y - (c₀ + c₁ * y))| ≤ y * (M' * y ^ 2) := by
          rw [abs_mul, abs_of_pos hy0]
          exact mul_le_mul_of_nonneg_left (hpdf_err y ⟨hy0.le, hy1⟩) hy0.le
        linarith [abs_sub (y * (twdpPDF K Δ y - (c₀ + c₁ * y)))
          (twdpCDF K Δ y - (c₀ * y + c₁ / 2 * y ^ 2))]
      rw [show ((y * twdpPDF K Δ y - twdpCDF K Δ y) / y ^ 2) - c₁ / 2 =
          ((y * twdpPDF K Δ y - twdpCDF K Δ y) - c₁ / 2 * y ^ 2) / y ^ 2 by field_simp [hy0.ne'],
        abs_div, abs_of_pos (sq_pos_of_pos hy0)]
      exact (div_le_div_of_nonneg_right hmain (sq_pos_of_pos hy0).le).trans_eq
        (by field_simp [hy0.ne'])
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_const_nhds (x := 4 * M' / 3)).mul hy_nhds))
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop WTh] with Ω₀ hΩ₀ hWΩ
    rw [Real.norm_eq_abs]; exact hbound_y (WTh / Ω₀) ⟨div_pos hW hΩ₀, (div_le_one hΩ₀).mpr hWΩ⟩
  refine ((hc_ratio ▸ hnum.div hden hc₀_pos.ne' :
      Tendsto (fun Ω₀ ↦ ((WTh / Ω₀) * twdpPDF K Δ (WTh / Ω₀) - twdpCDF K Δ (WTh / Ω₀)) /
        (WTh / Ω₀) ^ 2 / (twdpCDF K Δ (WTh / Ω₀) / (WTh / Ω₀))) atTop
        (nhds ((K + 1) / 2 * (twdpEffectiveK K Δ - 1))))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω₀ hΩ₀
  have hy_pos : 0 < WTh / Ω₀ := div_pos hW hΩ₀
  rw [← operationalDiversityOrder_twdp_eq, operationalDiversityOrder_def]
  field_simp [hy_pos.ne', (twdpCDF_pos hK hΔ hy_pos).ne']

private theorem besselI_one_lt_besselI_zero (x : ℝ) : Real.besselI 1 x < Real.besselI 0 x := by
  have h0 := Real.integral_exp_mul_cos_mul_cos x 0
  have h1 := Real.integral_exp_mul_cos_mul_cos x 1
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.cast_one, one_mul] at h0 h1
  have hint_pos : 0 < ∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ) * (1 - Real.cos θ) :=
    intervalIntegral.integral_pos (by linarith [Real.pi_pos])
      (Continuous.continuousOn (by fun_prop))
      (fun θ _ ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one θ)))
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩
  have hsub : ∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ) * (1 - Real.cos θ) =
      2 * Real.pi * (Real.besselI 0 x - Real.besselI 1 x) := by
    rw [show (fun θ : ℝ ↦ Real.exp (x * Real.cos θ) * (1 - Real.cos θ)) =
        fun θ ↦ Real.exp (x * Real.cos θ) - Real.exp (x * Real.cos θ) * Real.cos θ by ext; ring,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), h0, h1]; ring
  linarith [pos_of_mul_pos_right (hsub ▸ hint_pos) (by positivity : 0 ≤ 2 * Real.pi)]

private theorem hasDerivAt_besselI_ratio {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.besselI 1 t / Real.besselI 0 t)
      (1 - (1 / x) * (Real.besselI 1 x / Real.besselI 0 x) -
        (Real.besselI 1 x / Real.besselI 0 x) ^ 2) x := by
  have hI0 : HasDerivAt (Real.besselI 0) (Real.besselI 1 x) x := by
    simpa using Real.hasDerivAt_besselI 0 hx
  have hI1 : HasDerivAt (Real.besselI 1) (Real.besselI 0 x - (1 / x) * Real.besselI 1 x) x := by
    have hrec := Real.besselI_sub_besselI 1 hx; rw [sub_self] at hrec
    exact (Real.hasDerivAt_besselI 1 hx).congr_deriv (by linear_combination -hrec)
  have hI0_ne : Real.besselI 0 x ≠ 0 := (Real.besselI_zero_left_pos x).ne'
  refine (hI1.div hI0 hI0_ne).congr_deriv ?_; field_simp [hx, hI0_ne]

/-- For $K > 0$, $\Delta \mapsto K_{\mathrm{eff}}(K, \Delta)$ strictly decreases on $[0, \infty)$.
-/
theorem strictAntiOn_twdpEffectiveK {K : ℝ} (hK : 0 < K) :
    StrictAntiOn (twdpEffectiveK K) (Set.Ici 0) := by
  let φ : ℝ → ℝ := fun x ↦ x * (Real.besselI 1 x / Real.besselI 0 x)
  have hφ_mono : StrictMonoOn φ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_id.mul (continuous_besselI_one.div
      continuous_besselI_zero fun x ↦ (Real.besselI_zero_left_pos x).ne')).continuousOn
      fun x hx ↦ ?_
    have hx' : 0 < x := by simpa [interior_Ici] using hx
    have hd : HasDerivAt φ (x * (1 - (Real.besselI 1 x / Real.besselI 0 x) ^ 2)) x :=
      ((hasDerivAt_id' x).mul (hasDerivAt_besselI_ratio hx'.ne')).congr_deriv
        (by field_simp [hx'.ne']; ring)
    have hrat_pos : 0 < Real.besselI 1 x / Real.besselI 0 x :=
      div_pos (Real.besselI_pos (by norm_num) hx') (Real.besselI_zero_left_pos x)
    have hrat_lt : Real.besselI 1 x / Real.besselI 0 x < 1 :=
      (div_lt_one (Real.besselI_zero_left_pos x)).mpr (besselI_one_lt_besselI_zero x)
    rw [hd.deriv]; exact mul_pos hx' (by nlinarith)
  intro Δ₁ hΔ₁ Δ₂ hΔ₂ h12
  have hlt := hφ_mono (mul_nonneg hK.le hΔ₁) (mul_nonneg hK.le hΔ₂) (mul_lt_mul_of_pos_left h12 hK)
  have heq (Δ : ℝ) : twdpEffectiveK K Δ = K - φ (K * Δ) := by
    rw [twdpEffectiveK_def]; dsimp [φ]; ring
  rw [heq Δ₁, heq Δ₂]; linarith

/-- Increasing $\Delta \in [0, 1]$ strictly attenuates `twdpODO` for large $\Omega_0$. -/
theorem eventually_twdpODO_lt_of_lt {K Δ₁ Δ₂ WTh : ℝ} (hK : 0 < K) (hΔ₁ : 0 ≤ Δ₁)
    (hΔ : Δ₁ < Δ₂) (hΔ₂ : Δ₂ ≤ 1) (hW : 0 < WTh) :
    ∀ᶠ Ω₀ in atTop, twdpODO K Δ₂ WTh Ω₀ < twdpODO K Δ₁ WTh Ω₀ := by
  have hKΔ := strictAntiOn_twdpEffectiveK hK hΔ₁ (hΔ₁.trans hΔ.le) hΔ
  have hL := mul_lt_mul_of_pos_left (sub_lt_sub_right hKΔ 1) (by linarith : 0 < (K + 1) / 2)
  have ht₁ := tendsto_twdpODO_sub_one_div_atTop hK.le ⟨hΔ₁, hΔ.le.trans hΔ₂⟩ hW
  have ht₂ := tendsto_twdpODO_sub_one_div_atTop hK.le ⟨hΔ₁.trans hΔ.le, hΔ₂⟩ hW
  filter_upwards [(ht₂.eventually_lt ht₁ hL).and (eventually_gt_atTop (0 : ℝ))] with Ω₀ ⟨hs, hΩ₀⟩
  linarith [(div_lt_div_iff_of_pos_right (div_pos hW hΩ₀)).mp hs]

/-- Increasing $\Delta$ strictly increases $c_{\mathrm{dB}}$ for sufficiently large $\Omega_0$. -/
theorem eventually_tenFoldPowerIncreaseDB_twdp_lt_of_lt {K Δ₁ Δ₂ WTh : ℝ} (hK : 0 < K)
    (hΔ₁ : 0 ≤ Δ₁) (hΔ : Δ₁ < Δ₂) (hΔ₂ : Δ₂ ≤ 1) (hW : 0 < WTh) :
    ∀ᶠ Ω₀ in atTop, tenFoldPowerIncreaseDB (twdpODO K Δ₁ WTh Ω₀) <
      tenFoldPowerIncreaseDB (twdpODO K Δ₂ WTh Ω₀) := by
  filter_upwards [eventually_twdpODO_lt_of_lt hK hΔ₁ hΔ hΔ₂ hW, eventually_gt_atTop (0 : ℝ)]
    with Ω₀ hlt hΩ₀
  rw [tenFoldPowerIncreaseDB_def, tenFoldPowerIncreaseDB_def]
  exact div_lt_div_of_pos_left (by norm_num) (twdpODO_pos hK.le ⟨hΔ₁.trans hΔ.le, hΔ₂⟩ hW hΩ₀) hlt

/-- For $K > 0$ and $\Delta \in (0, 1]$, `twdpODO` is strictly below `ricianODO` eventually. -/
theorem eventually_twdpODO_lt_ricianODO_atTop {K Δ WTh : ℝ} (hK : 0 < K) (hΔ₀ : 0 < Δ)
    (hΔ₁ : Δ ≤ 1) (hW : 0 < WTh) : ∀ᶠ Ω₀ in atTop, twdpODO K Δ WTh Ω₀ < ricianODO K WTh Ω₀ := by
  filter_upwards [eventually_twdpODO_lt_of_lt hK le_rfl hΔ₀ hΔ₁ hW] with Ω₀ hlt
  rwa [twdpODO_zero_right] at hlt

/-! ### Super-Unitary Diversity and Worse-than-Rayleigh Behavior near $\Delta = 1$ -/

/-- For $K > 1$ and $0 \le \Delta \le 1 - 1 / K$, $1 < K_{\mathrm{eff}}(K, \Delta)$. -/
theorem one_lt_twdpEffectiveK_of_le {K Δ : ℝ} (hK : 1 < K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 - 1 / K) :
    1 < twdpEffectiveK K Δ := by
  rw [twdpEffectiveK_def]; have hK0 : 0 < K := by linarith
  rcases hΔ0.eq_or_lt with rfl | hΔ_pos
  · simpa using hK
  · have hrat_lt : Real.besselI 1 (K * Δ) / Real.besselI 0 (K * Δ) < 1 :=
      (div_lt_one (Real.besselI_zero_left_pos _)).mpr (besselI_one_lt_besselI_zero _)
    have hsub : 1 / K < 1 - Δ * (Real.besselI 1 (K * Δ) / Real.besselI 0 (K * Δ)) := by
      linarith [mul_lt_of_lt_one_right hΔ_pos hrat_lt]
    linarith [mul_lt_mul_of_pos_left hsub hK0, mul_one_div_cancel hK0.ne']

/-- **Abstract item (ii)**: For $K > 1$, $0 \le \Delta \le 1 - 1 / K$, and $W_{\mathrm{th}} > 0$,
$1 < \delta_{\mathrm{TWDP}}$ for all sufficiently large $\Omega_0$. -/
theorem eventually_one_lt_twdpODO_atTop {K Δ WTh : ℝ} (hK : 1 < K) (hΔ0 : 0 ≤ Δ)
    (hΔ1 : Δ ≤ 1 - 1 / K) (hW : 0 < WTh) : ∀ᶠ Ω₀ in atTop, 1 < twdpODO K Δ WTh Ω₀ := by
  have hK0 : 0 < K := by linarith
  have hlim_pos : 0 < (K + 1) / 2 * (twdpEffectiveK K Δ - 1) :=
    mul_pos (by linarith) (sub_pos.mpr (one_lt_twdpEffectiveK_of_le hK hΔ0 hΔ1))
  have ht := tendsto_twdpODO_sub_one_div_atTop hK0.le
    ⟨hΔ0, hΔ1.trans (sub_le_self 1 (one_div_nonneg.mpr hK0.le))⟩ hW
  filter_upwards [ht.eventually (Ioi_mem_nhds hlim_pos), eventually_gt_atTop (0 : ℝ)] with Ω₀ hg hΩ
  linarith [(div_pos_iff_of_pos_right (div_pos hW hΩ)).mp (hg : _ < _)]

/-- **Abstract item (ii)**: Some $\Omega_0 > 0$ achieves $1 < \delta_{\mathrm{TWDP}}$. -/
theorem exists_one_lt_twdpODO {K Δ WTh : ℝ} (hK : 1 < K) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 - 1 / K)
    (hW : 0 < WTh) : ∃ Ω₀ > 0, 1 < twdpODO K Δ WTh Ω₀ :=
  ((eventually_gt_atTop (0 : ℝ)).and (eventually_one_lt_twdpODO_atTop hK hΔ0 hΔ1 hW)).exists

private theorem one_sub_inv_lt_besselI_ratio {K : ℝ} (hK : 1 < K) :
    1 - 1 / K < Real.besselI 1 K / Real.besselI 0 K := by
  let g : ℝ → ℝ := fun t ↦ Real.besselI 1 t / Real.besselI 0 t - (1 - 1 / t)
  have hrat : Continuous fun t ↦ Real.besselI 1 t / Real.besselI 0 t :=
    continuous_besselI_one.div continuous_besselI_zero fun t ↦ (Real.besselI_zero_left_pos t).ne'
  have hg_cont : ContinuousOn g (Set.Icc 1 K) := hrat.continuousOn.sub
    (continuousOn_const.sub (continuousOn_const.div continuousOn_id fun _ h ↦ by linarith [h.1]))
  have hg1 : 0 < g 1 := by
    dsimp [g]; norm_num
    exact div_pos (Real.besselI_pos (by norm_num) one_pos) (Real.besselI_zero_left_pos 1)
  by_contra hle; push Not at hle
  let S : Set ℝ := Set.Icc 1 K ∩ g ⁻¹' Set.Iic 0
  have hS_bdd : BddBelow S := ⟨1, fun _ hu ↦ hu.1.1⟩; let s : ℝ := sInf S
  have hs_mem : s ∈ S :=
    (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csInf_mem
      ⟨K, ⟨hK.le, le_rfl⟩, sub_nonpos.mpr hle⟩ hS_bdd
  have hgs_le : g s ≤ 0 := hs_mem.2
  have hs_gt : 1 < s := lt_of_le_of_ne hs_mem.1.1 fun hs1 ↦ by rw [← hs1] at hgs_le; linarith
  have hpos_left : ∀ u ∈ Set.Ico 1 s, 0 < g u := fun u hu ↦ by
    by_contra hu_le; push Not at hu_le
    exact (notMem_of_lt_csInf hu.2 hS_bdd) ⟨⟨hu.1, hu.2.le.trans hs_mem.1.2⟩, hu_le⟩
  have hgs_ge : 0 ≤ g s :=
    ge_of_tendsto ((hrat.continuousAt.sub (continuousAt_const.sub (continuousAt_const.div
      continuousAt_id (by dsimp; linarith)))).mono_left (nhdsWithin_le_nhds : 𝓝[<] s ≤ 𝓝 s))
      (by filter_upwards [Ico_mem_nhdsLT hs_gt] with u hu; exact (hpos_left u hu).le)
  have hgs : g s = 0 := le_antisymm hgs_le hgs_ge
  have hderiv : HasDerivAt g (1 / s - 1 / s ^ 2) s := by
    have hinv : HasDerivAt (fun t : ℝ ↦ 1 - 1 / t) (1 / s ^ 2) s := by
      simpa [one_div, neg_neg] using (hasDerivAt_inv (by linarith : s ≠ 0)).const_sub 1
    refine ((hasDerivAt_besselI_ratio (by linarith)).sub hinv).congr_deriv ?_
    rw [sub_eq_zero.mp hgs]; field_simp [show s ≠ 0 by linarith]; ring
  have hd_pos : 0 < 1 / s - 1 / s ^ 2 := by
    rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]; nlinarith
  obtain ⟨t, ht_slope, ht1, ht2⟩ := ((hderiv.tendsto_slope_zero_left.eventually
    (Ioi_mem_nhds hd_pos)).and (((eventually_gt_nhds (by linarith : 1 - s < 0)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hmul := mul_lt_mul_of_neg_right (by rwa [hgs, sub_zero] at ht_slope) ht2
  rw [smul_eq_mul, mul_comm (t⁻¹), mul_assoc, inv_mul_cancel₀ ht2.ne, mul_one, zero_mul] at hmul
  linarith [hpos_left (s + t) ⟨by linarith, by linarith⟩]

/-- For every $K \ge 0$, $K_{\mathrm{eff}}(K, 1) < 1$. -/
theorem twdpEffectiveK_one_lt_one {K : ℝ} (hK : 0 ≤ K) : twdpEffectiveK K 1 < 1 := by
  rw [twdpEffectiveK_def, mul_one, one_mul]
  rcases le_or_gt K 1 with hK1 | hK1
  · rcases hK.eq_or_lt with rfl | hK_pos
    · norm_num
    · have := div_pos (Real.besselI_pos (ν := 1) (by norm_num) hK_pos)
        (Real.besselI_zero_left_pos K)
      nlinarith
  · have hsub : 1 - Real.besselI 1 K / Real.besselI 0 K < 1 / K := by
      linarith [one_sub_inv_lt_besselI_ratio hK1]
    linarith [mul_lt_mul_of_pos_left hsub (by linarith : 0 < K),
      mul_one_div_cancel (by linarith : K ≠ 0)]

private theorem eventually_twdpODO_lt_one_of_effectiveK_lt_one {K Δ WTh : ℝ} (hK : 0 ≤ K)
    (hΔ : Δ ∈ Set.Icc 0 1) (hKeff : twdpEffectiveK K Δ < 1) (hW : 0 < WTh) :
    ∀ᶠ Ω₀ in atTop, twdpODO K Δ WTh Ω₀ < 1 := by
  have hlim_neg : (K + 1) / 2 * (twdpEffectiveK K Δ - 1) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hKeff)
  filter_upwards [(tendsto_twdpODO_sub_one_div_atTop hK hΔ hW).eventually (Iio_mem_nhds hlim_neg),
    eventually_gt_atTop (0 : ℝ)] with Ω₀ hlt hΩ₀
  have hmul := mul_neg_of_neg_of_pos (hlt : _ < _) (div_pos hW hΩ₀)
  rw [div_mul_cancel₀ _ (div_pos hW hΩ₀).ne'] at hmul; linarith

/-- At $\Delta = 1$, $\delta_{\mathrm{TWDP}} < 1$ for all sufficiently large $\Omega_0$. -/
theorem eventually_twdpODO_lt_one_atTop_one {K WTh : ℝ} (hK : 0 ≤ K) (hW : 0 < WTh) :
    ∀ᶠ Ω₀ in atTop, twdpODO K 1 WTh Ω₀ < 1 :=
  eventually_twdpODO_lt_one_of_effectiveK_lt_one hK ⟨zero_le_one, le_rfl⟩
    (twdpEffectiveK_one_lt_one hK) hW

/-- **Worse-than-Rayleigh Near $\Delta = 1$**: For $K \ge 0$, some $\Delta_0 \in [0, 1)$ gives
$\delta_{\mathrm{TWDP}} < 1$ and $c_{\mathrm{dB}} > 10$ on $[\Delta_0, 1]$ for large $\Omega_0$. -/
theorem exists_threshold_twdpODO_lt_one_near_one {K WTh : ℝ} (hK : 0 ≤ K) (hW : 0 < WTh) :
    ∃ Δ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ Δ ∈ Set.Icc Δ₀ 1,
      ∀ᶠ Ω₀ in atTop, twdpODO K Δ WTh Ω₀ < 1 ∧
        10 < tenFoldPowerIncreaseDB (twdpODO K Δ WTh Ω₀) := by
  have hcont : Continuous (twdpEffectiveK K) := continuous_const.mul (continuous_const.sub
    (continuous_id.mul ((continuous_besselI_one.comp (continuous_const.mul continuous_id)).div
      (continuous_besselI_zero.comp (continuous_const.mul continuous_id))
      fun _ ↦ (Real.besselI_zero_left_pos _).ne')))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (Iio_mem_nhds (twdpEffectiveK_one_lt_one hK)))
  let δ : ℝ := min (ε / 2) (1 / 2); have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let Δ₀ : ℝ := max 0 (1 - δ)
  have hΔ₀_mem : Δ₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩
  refine ⟨Δ₀, hΔ₀_mem, fun Δ hΔ ↦ ?_⟩
  have hΔ_eff : twdpEffectiveK K Δ < 1 := by
    refine hball (y := Δ) ?_; rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hΔ.1, hΔ.2, le_max_right (0 : ℝ) (1 - δ), min_le_left (ε / 2) (1 / 2)]
  filter_upwards [eventually_twdpODO_lt_one_of_effectiveK_lt_one hK
      ⟨hΔ₀_mem.1.trans hΔ.1, hΔ.2⟩ hΔ_eff hW, eventually_gt_atTop (0 : ℝ)] with Ω₀ hlt hΩ₀
  have hodo := twdpODO_pos hK ⟨hΔ₀_mem.1.trans hΔ.1, hΔ.2⟩ hW hΩ₀
  exact ⟨hlt, by rw [tenFoldPowerIncreaseDB_def, lt_div_iff₀ hodo]; linarith⟩

/-- **Section IV-C ($K = 12$)**: $c_{\mathrm{dB}} > 10$ at $\Omega_0 > 0$ for $\Delta$ near $1$. -/
theorem exists_twdpODO_lt_one_twelve {WTh : ℝ} (hW : 0 < WTh) :
    ∃ Δ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ Δ ∈ Set.Icc Δ₀ 1,
      ∃ Ω₀ > 0, twdpODO 12 Δ WTh Ω₀ < 1 ∧
        10 < tenFoldPowerIncreaseDB (twdpODO 12 Δ WTh Ω₀) := by
  obtain ⟨Δ₀, hΔ₀, hfor⟩ := exists_threshold_twdpODO_lt_one_near_one (K := 12) (by norm_num) hW
  exact ⟨Δ₀, hΔ₀, fun Δ hΔ ↦ ((eventually_gt_atTop (0 : ℝ)).and (hfor Δ hΔ)).exists⟩

end Papers.arxiv_2405_09336
end

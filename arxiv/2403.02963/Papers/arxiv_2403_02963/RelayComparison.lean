module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Sarbani Ghose, Chinmoy Kundu, Ankit Dubey, and Mark F. Flanagan, "Opportunistic
User Scheduling for Secure RIS-aided Wireless Communications", arXiv:2403.02963 (v1),
https://arxiv.org/abs/2403.02963. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2403_02963.HighSnrClosedForms
public import Papers.arxiv_2403_02963.HighSnrSaturation
public import Papers.arxiv_2403_02963.OptimalScheduling
public import Papers.arxiv_2403_02963.RelayDistributions
public import Papers.arxiv_2403_02963.RelayModel
public import Papers.arxiv_2403_02963.SignalModel
public import Papers.arxiv_2403_02963.SuboptimalScheduling
public import Papers.arxiv_2403_02963.SystemModel

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Order.Filter.AtTopBot.Field
import TauCeti.Probability.Density

/-!
# Large-$N$ Asymptotics and Comparison of RIS-Aided vs. DF Relay-Aided Systems

This module formalizes Section VII-A (Remarks 9–10) and Section VII-C (Remark 11) of
`arXiv:2403.02963v1` (*"Opportunistic User Scheduling for Secure RIS-aided Wireless
Communications"*), establishing the large-$N$ vanishing of the exact RIS secrecy outage
probabilities (as well as the high-SNR saturation floor) and proving that RIS-aided opportunistic
scheduling strictly outperforms both `R-NDL` and `R-DL` decode-and-forward relaying once the
number of RIS elements $N$ is sufficiently large.

## Main declarations

- **Large-$N$ vanishing of exact and high-SNR RIS SOPs**:
  - `Papers.«arxiv-2403.02963».tendsto_normUserSnrCdf_atTop_N`: pointwise convergence
    `normUserSnrCdf N (N * a + b) → 0` as $N \to \infty$ (since coherent RIS combining grows as
    $N^2$ in SNR while unaligned eavesdropper SNR grows linearly in $N$).
  - `Papers.«arxiv-2403.02963».tendsto_suboptSopIntegral_atTop_N`,
    `Papers.«arxiv-2403.02963».tendsto_singleUserSopIntegral_atTop_N`,
    `Papers.«arxiv-2403.02963».tendsto_optSop_atTop_N`: Lebesgue dominated convergence proof that
    for any fixed positive transmit power and path losses, the exact `SS`, single-user (`ME`/`SE`),
    and `OS` secrecy outage probabilities converge to `0` as $N \to \infty$, together with
    `Papers.«arxiv-2403.02963».tendsto_subopt_sub_opt_sop_atTop_N` (**Remark 9**: the `SS`–`OS`
    SOP gap vanishes as $N \to \infty$).
  - `Papers.«arxiv-2403.02963».tendsto_highSnrSuboptSopNormalized_atTop_N` and
    `Papers.«arxiv-2403.02963».highSnr_opt_gain_gt_subopt_gain` (**Remark 10**: high-SNR saturation
    vanishing as $N \to \infty$ and dominance of the `OS` multi-user gain over the `SS` gain).
- **Remark 11: RIS-aided scheduling outperforms DF relaying for large $N$**:
  - `Papers.«arxiv-2403.02963».ris_eventually_outperforms_dfRelayNdl` and
    `Papers.«arxiv-2403.02963».ris_eventually_outperforms_dfRelayDl`: proves that for any fixed
    positive system parameters, there exists a critical element count $N_0 \ge 1$ such that for all
    $N \ge N_0$, both RIS `OS` and RIS `SS` achieve strictly smaller secrecy outage probability
    than the `R-NDL` and `R-DL` DF relay systems (even when the RIS lacks a direct link while the
    relay exploits a source-to-user MRC direct link).

## Source correspondence

- Section VII-A Remark 9 (`RIS.tex:1210–1217`):
  `Papers.«arxiv-2403.02963».tendsto_subopt_sub_opt_sop_atTop_N`.
- Section VII-A Remark 10 (`RIS.tex:1233–1236`):
  `Papers.«arxiv-2403.02963».highSnr_opt_gain_gt_subopt_gain`.
- Section VII-C Remark 11 (`RIS.tex:1302–1305`):
  `Papers.«arxiv-2403.02963».tendsto_suboptSopIntegral_atTop_N`,
  `Papers.«arxiv-2403.02963».tendsto_optSop_atTop_N`,
  `Papers.«arxiv-2403.02963».ris_eventually_outperforms_dfRelayNdl`,
  `Papers.«arxiv-2403.02963».ris_eventually_outperforms_dfRelayDl`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2403_02963

/-! ### 1. Large-$N$ Vanishing of Exact and High-SNR RIS Secrecy Outage Probabilities -/

private lemma sixteen_sub_pi_sq_pos''' : 0 < 16 - Real.pi ^ 2 := by
  nlinarith [Real.pi_pos, Real.pi_lt_four]

private lemma maxEvePdf_scale_N {eta snrBarE : ℝ} (heta : 0 < eta) (hE : 0 < snrBarE)
    {N : ℕ} (hN : 1 ≤ N) (L : ℕ) (u : ℝ) :
    (eta ^ 2 * (N : ℝ) * snrBarE) *
        maxEvePdf eta N L snrBarE (eta ^ 2 * (N : ℝ) * snrBarE * u) =
      maxEvePdf 1 1 L 1 u := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [maxEvePdf_def, maxEvePdf_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hlam : risLambdaEL eta N l snrBarE =
      (eta ^ 2 * (N : ℝ) * snrBarE) * risLambdaEL 1 1 l 1 := by
    rw [risLambdaEL_def, risLambdaEL_def, risLambdaE_def, risLambdaE_def]
    simp only [Nat.cast_one]
    ring
  rw [hlam]
  have hsc : eta ^ 2 * (N : ℝ) * snrBarE ≠ 0 := by positivity
  have hexp :
      -(eta ^ 2 * (N : ℝ) * snrBarE * u) /
          ((eta ^ 2 * (N : ℝ) * snrBarE) * risLambdaEL 1 1 l 1) =
        -u / risLambdaEL 1 1 l 1 := by
    field_simp
  rw [hexp]
  field_simp

/-- Pointwise large-$N$ vanishing of the normalized single-user SNR CDF along any linearly growing
eavesdropper threshold $y_N = N a + b$: because $\mu_1(N) = N \pi / 4$ grows linearly in $N$ while
$\sqrt{N a + b}$ and $\sigma_1(N)$ grow as $\sqrt{N}$, we have
`normUserSnrCdf N (N * a + b) → 0` as $N \to \infty$. -/
theorem tendsto_normUserSnrCdf_atTop_N (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun N : ℕ ↦ normUserSnrCdf N ((N : ℝ) * a + b)) atTop (𝓝 0) := by
  set c0 := Real.sqrt (16 - Real.pi ^ 2) / 4
  have hc0 : 0 < c0 := div_pos (Real.sqrt_pos.mpr sixteen_sub_pi_sq_pos''') (by norm_num)
  have hbound : ∀ N : ℕ, 1 ≤ N →
      normUserSnrCdf N ((N : ℝ) * a + b) ≤
        gaussianQ ((Real.sqrt (N : ℝ) * (Real.pi / 4) -
          (Real.sqrt a + Real.sqrt b)) / c0) := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hsN_ge : (1 : ℝ) ≤ Real.sqrt (N : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast hN)
    have hy_nn : 0 ≤ (N : ℝ) * a + b := by positivity
    rw [normUserSnrCdf_def, ite_eq_left hy_nn]
    have hxi_gt : 1 < risXi 1 N := one_lt_risXi 1 N
    have hq_pos : 0 < gaussianQ ((Real.sqrt ((N : ℝ) * a + b) - risMuU 1 N) / risSigmaU 1 N) :=
      gaussianQ_pos _
    have h1 : 1 - risXi 1 N *
          gaussianQ ((Real.sqrt ((N : ℝ) * a + b) - risMuU 1 N) / risSigmaU 1 N) ≤
        1 - gaussianQ ((Real.sqrt ((N : ℝ) * a + b) - risMuU 1 N) / risSigmaU 1 N) := by
      nlinarith
    have h2 : 1 - gaussianQ ((Real.sqrt ((N : ℝ) * a + b) - risMuU 1 N) / risSigmaU 1 N) =
        gaussianQ ((risMuU 1 N - Real.sqrt ((N : ℝ) * a + b)) / risSigmaU 1 N) := by
      have hneg :
          -((risMuU 1 N - Real.sqrt ((N : ℝ) * a + b)) / risSigmaU 1 N) =
            (Real.sqrt ((N : ℝ) * a + b) - risMuU 1 N) / risSigmaU 1 N := by ring
      have hqn := gaussianQ_neg ((risMuU 1 N - Real.sqrt ((N : ℝ) * a + b)) / risSigmaU 1 N)
      linarith [hneg ▸ hqn]
    rw [h2] at h1
    refine h1.trans (antitone_gaussianQ ?_)
    have hsig_eq : risSigmaU 1 N = Real.sqrt (N : ℝ) * c0 := by
      rw [risSigmaU_def, one_mul,
        show (N : ℝ) * (16 - Real.pi ^ 2) / 16 =
          (N : ℝ) * ((16 - Real.pi ^ 2) / 4 ^ 2) by ring,
        Real.sqrt_mul hN_pos.le, Real.sqrt_div sixteen_sub_pi_sq_pos'''.le,
        Real.sqrt_sq (by norm_num)]
    have hmu_eq : risMuU 1 N = (N : ℝ) * (Real.pi / 4) := by
      rw [risMuU_def]
      ring
    have hsqrt_le : Real.sqrt ((N : ℝ) * a + b) ≤
        Real.sqrt (N : ℝ) * (Real.sqrt a + Real.sqrt b) := by
      have hsq_rhs :
          0 ≤ Real.sqrt (N : ℝ) * Real.sqrt a + Real.sqrt b := by positivity
      have hsub_add : Real.sqrt ((N : ℝ) * a + b) ≤
          Real.sqrt (N : ℝ) * Real.sqrt a + Real.sqrt b := by
        refine Real.sqrt_le_iff.mpr ⟨hsq_rhs, ?_⟩
        have hcross : 0 ≤ 2 * (Real.sqrt (N : ℝ) * Real.sqrt a) * Real.sqrt b := by positivity
        calc (N : ℝ) * a + b
            = (Real.sqrt (N : ℝ) * Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt ha, Real.sq_sqrt hb]
          _ ≤ (Real.sqrt (N : ℝ) * Real.sqrt a + Real.sqrt b) ^ 2 := by nlinarith
      have hb_scale : Real.sqrt b ≤ Real.sqrt (N : ℝ) * Real.sqrt b :=
        le_mul_of_one_le_left (Real.sqrt_nonneg b) hsN_ge
      linarith
    rw [hsig_eq, hmu_eq]
    have hN_sq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
      (Real.mul_self_sqrt hN_pos.le).symm
    have hdiv_eq :
        (Real.sqrt (N : ℝ) * (Real.pi / 4) - (Real.sqrt a + Real.sqrt b)) / c0 =
          (Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) * (Real.pi / 4) -
            (Real.sqrt a + Real.sqrt b))) / (Real.sqrt (N : ℝ) * c0) := by
      field_simp
    rw [hdiv_eq]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hsN_pos hc0).le
    calc Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) * (Real.pi / 4) - (Real.sqrt a + Real.sqrt b))
        = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (Real.pi / 4) -
            Real.sqrt (N : ℝ) * (Real.sqrt a + Real.sqrt b) := by ring
      _ = (N : ℝ) * (Real.pi / 4) - Real.sqrt (N : ℝ) * (Real.sqrt a + Real.sqrt b) := by
            rw [← hN_sq]
      _ ≤ (N : ℝ) * (Real.pi / 4) - Real.sqrt ((N : ℝ) * a + b) := by linarith
  have harg_top :
      Tendsto (fun N : ℕ ↦
        (Real.sqrt (N : ℝ) * (Real.pi / 4) - (Real.sqrt a + Real.sqrt b)) / c0)
        atTop atTop := by
    have hs_top : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hpi4 : 0 < Real.pi / 4 := div_pos Real.pi_pos (by norm_num)
    have hmul_top : Tendsto (fun N : ℕ ↦ (Real.pi / 4) * Real.sqrt (N : ℝ)) atTop atTop :=
      hs_top.const_mul_atTop hpi4
    have hlin_top :
        Tendsto (fun N : ℕ ↦
          Real.sqrt (N : ℝ) * (Real.pi / 4) - (Real.sqrt a + Real.sqrt b)) atTop atTop := by
      rw [show (fun N : ℕ ↦ Real.sqrt (N : ℝ) * (Real.pi / 4) - (Real.sqrt a + Real.sqrt b)) =
          fun N : ℕ ↦ (Real.pi / 4) * Real.sqrt (N : ℝ) + (-(Real.sqrt a + Real.sqrt b)) by
        funext N; ring]
      exact hmul_top.atTop_add tendsto_const_nhds
    rw [show (fun N : ℕ ↦
        (Real.sqrt (N : ℝ) * (Real.pi / 4) - (Real.sqrt a + Real.sqrt b)) / c0) =
        fun N : ℕ ↦ c0⁻¹ * (Real.sqrt (N : ℝ) * (Real.pi / 4) - (Real.sqrt a + Real.sqrt b)) by
      funext N; ring]
    exact hlin_top.const_mul_atTop (inv_pos.mpr hc0)
  have hq_zero :
      Tendsto (fun N : ℕ ↦
        gaussianQ ((Real.sqrt (N : ℝ) * (Real.pi / 4) - (Real.sqrt a + Real.sqrt b)) / c0))
        atTop (𝓝 0) :=
    tendsto_gaussianQ_atTop.comp harg_top
  refine squeeze_zero' ?_ ?_ hq_zero
  · filter_upwards [Ici_mem_atTop 1] with N hN
    exact normUserSnrCdf_nonneg hN _
  · filter_upwards [Ici_mem_atTop 1] with N hN
    exact hbound N hN

/-- **Large-$N$ Vanishing of Exact SS Secrecy Outage Probability**: for any fixed positive
reflection coefficient $\eta > 0$, average SNRs $\bar{\Gamma}_{\text{U}}, \bar{\Gamma}_{\text{E}}
> 0$, threshold $\rho \ge 1$, and $M, L \ge 1$, `suboptSopIntegral eta snrBarU snrBarE ρ M N L`
converges to `0` as the number of RIS elements $N \to \infty$. -/
theorem tendsto_suboptSopIntegral_atTop_N {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 1 ≤ ρ)
    {M : ℕ} (hM : 1 ≤ M) (L : ℕ) :
    Tendsto (fun N : ℕ ↦ suboptSopIntegral eta snrBarU snrBarE ρ M N L) atTop (𝓝 0) := by
  let μ0 : Measure ℝ := volume.restrict (Set.Ioi 0)
  let a : ℝ → ℝ := fun u ↦ ρ * snrBarE * u / snrBarU
  let b : ℝ := (ρ - 1) / (eta ^ 2 * snrBarU)
  let F : ℕ → ℝ → ℝ := fun N u ↦
    normUserSnrCdf N ((N : ℝ) * a u + b) ^ M * maxEvePdf 1 1 L 1 u
  have hF_meas : ∀ᶠ N in atTop, AEStronglyMeasurable (F N) μ0 := by
    refine Eventually.of_forall fun N ↦ ?_
    exact (((continuous_normUserSnrCdf N).measurable.comp
      ((measurable_const.mul ((measurable_const.mul measurable_id).div_const _)).add_const
        b)).pow_const M |>.mul
      (measurable_maxEvePdf 1 1 L 1)).aestronglyMeasurable
  have h_bound : ∀ᶠ N in atTop, ∀ᵐ u ∂μ0, ‖F N u‖ ≤ maxEvePdf 1 1 L 1 u := by
    filter_upwards [Ici_mem_atTop 1] with N hN
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hcdf_nn := normUserSnrCdf_nonneg hN ((N : ℝ) * a u + b)
    have hpdf_nn := maxEvePdf_nonneg zero_lt_one zero_lt_one le_rfl L (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hcdf_nn M), abs_of_nonneg hpdf_nn]
    exact mul_le_of_le_one_left hpdf_nn (pow_le_one₀ hcdf_nn (normUserSnrCdf_le_one N _))
  have h_lim : ∀ᵐ u ∂μ0, Tendsto (fun N : ℕ ↦ F N u) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hρ_pos : 0 < ρ := by linarith
    have ha_nn : 0 ≤ a u := div_nonneg (mul_nonneg (mul_nonneg hρ_pos.le hE.le) hu_pos.le) hU.le
    have hb_nn : 0 ≤ b := div_nonneg (sub_nonneg.mpr hρ) (mul_nonneg (sq_nonneg eta) hU.le)
    have hcdf_lim := (tendsto_normUserSnrCdf_atTop_N (a u) b ha_nn hb_nn).pow M
    rw [zero_pow (by omega : M ≠ 0)] at hcdf_lim
    simpa only [F, zero_mul] using hcdf_lim.mul_const (maxEvePdf 1 1 L 1 u)
  have hdct := tendsto_integral_filter_of_dominated_convergence (maxEvePdf 1 1 L 1)
    hF_meas h_bound (integrableOn_Ioi_maxEvePdf zero_lt_one zero_lt_one le_rfl L) h_lim
  simp only [integral_zero] at hdct
  refine hdct.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set c := eta ^ 2 * (N : ℝ) * snrBarE
  have hc : 0 < c := by positivity
  change (∫ u in Set.Ioi (0 : ℝ), F N u) = suboptSopIntegral eta snrBarU snrBarE ρ M N L
  rw [suboptSopIntegral_def]
  have hcomp := integral_comp_mul_left_Ioi'
    (fun x ↦ suboptUserSnrCdf eta snrBarU M N (ρ * x + ρ - 1) * maxEvePdf eta N L snrBarE x) 0 hc
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hcomp
  rw [← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := Set.mem_Ioi.mp hu
  have hρ_pos : 0 < ρ := by linarith
  have harg_nn : 0 ≤ ρ * ((N : ℝ) * snrBarE * u) + (ρ - 1) / eta ^ 2 := by
    have h1 : 0 ≤ ρ * ((N : ℝ) * snrBarE * u) := by positivity
    have h2 : 0 ≤ (ρ - 1) / eta ^ 2 := div_nonneg (sub_nonneg.mpr hρ) (sq_nonneg eta)
    linarith
  have harg_eq : ρ * (c * u) + ρ - 1 =
      eta ^ 2 * (ρ * ((N : ℝ) * snrBarE * u) + (ρ - 1) / eta ^ 2) := by
    dsimp only [c]
    field_simp
    ring
  have hnorm_eq :
      (ρ * ((N : ℝ) * snrBarE * u) + (ρ - 1) / eta ^ 2) / snrBarU = (N : ℝ) * a u + b := by
    dsimp only [a, b]
    field_simp
  rw [suboptUserSnrCdf_def, harg_eq, userSnrCdf_scale heta hU N harg_nn, hnorm_eq]
  have hpdf := maxEvePdf_scale_N heta hE hN L u
  dsimp only [F, c] at hpdf ⊢
  linear_combination -normUserSnrCdf N ((N : ℝ) * a u + b) ^ M * hpdf

/-- **Large-$N$ Vanishing of Single-User RIS SOP (`SE` / `ME`)**: for fixed positive channel
parameters and $\rho \ge 1$, `singleUserSopIntegral eta snrBarU snrBarE ρ N L → 0` as
$N \to \infty$. -/
theorem tendsto_singleUserSopIntegral_atTop_N {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 1 ≤ ρ)
    (L : ℕ) :
    Tendsto (fun N : ℕ ↦ singleUserSopIntegral eta snrBarU snrBarE ρ N L) atTop (𝓝 0) := by
  refine (tendsto_suboptSopIntegral_atTop_N heta hU hE hρ le_rfl L).congr fun N ↦ ?_
  rw [suboptSopIntegral_def, singleUserSopIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [suboptUserSnrCdf_def, pow_one]

/-- **Large-$N$ Vanishing of Exact OS Secrecy Outage Probability**: for any fixed positive
parameters, $R_{\text{th}} \ge 0$, and $M, L \ge 1$, `optSop eta snrBarU snrBarE Rth M N L → 0`
as $N \to \infty$. -/
theorem tendsto_optSop_atTop_N {eta snrBarU snrBarE Rth : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hR : 0 ≤ Rth)
    {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    Tendsto (fun N : ℕ ↦ optSop eta snrBarU snrBarE Rth M N L) atTop (𝓝 0) := by
  have hrho : 1 ≤ sopThreshold Rth := by
    rw [sopThreshold_def]
    exact Real.one_le_rpow one_le_two hR
  have hsing := (tendsto_singleUserSopIntegral_atTop_N heta hU hE hrho L).pow M
  rw [zero_pow (by omega : M ≠ 0)] at hsing
  refine hsing.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with N hN
  exact (opt_sop_eq_singleUser_pow heta hU hE hN hL).symm

/-- **Remark 9** (`RIS.tex:1210–1217`): as the number of RIS elements $N \to \infty$, the
performance gap $\mathcal{P}_{\text{out}}^{\text{SS}} - \mathcal{P}_{\text{out}}^{\text{OS}}$
between suboptimal scheduling (without eavesdropper CSI) and optimal scheduling (with global CSI)
converges to `0` while remaining nonnegative for all $N \ge 1$. -/
theorem tendsto_subopt_sub_opt_sop_atTop_N {eta snrBarU snrBarE Rth : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hR : 0 ≤ Rth)
    {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    (∀ N : ℕ, 1 ≤ N →
      0 ≤ suboptSopIntegral eta snrBarU snrBarE (sopThreshold Rth) M N L -
        optSop eta snrBarU snrBarE Rth M N L) ∧
      Tendsto
        (fun N : ℕ ↦ suboptSopIntegral eta snrBarU snrBarE (sopThreshold Rth) M N L -
          optSop eta snrBarU snrBarE Rth M N L)
        atTop (𝓝 0) := by
  have hrho : 1 ≤ sopThreshold Rth := by
    rw [sopThreshold_def]
    exact Real.one_le_rpow one_le_two hR
  refine ⟨fun N hN ↦ sub_nonneg.mpr (optSop_le_suboptSop heta hU hE hN hL), ?_⟩
  simpa only [sub_zero] using
    (tendsto_suboptSopIntegral_atTop_N heta hU hE hrho hM L).sub
      (tendsto_optSop_atTop_N heta hU hE hR hM hL)

/-- **Large-$N$ Vanishing of the High-SNR Saturation Floor**: for any $r > 0$, $\rho > 0$, and
$M \ge 1$, the exact high-SNR saturation limit `highSnrSuboptSopNormalized r ρ M N L` converges
to `0` as $N \to \infty$. -/
theorem tendsto_highSnrSuboptSopNormalized_atTop_N {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) {M : ℕ} (hM : 1 ≤ M) (L : ℕ) :
    Tendsto (fun N : ℕ ↦ highSnrSuboptSopNormalized r ρ M N L) atTop (𝓝 0) := by
  let μ0 : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℕ → ℝ → ℝ := fun N u ↦
    normUserSnrCdf N ((N : ℝ) * (ρ * u / r) + 0) ^ M * maxEvePdf 1 1 L 1 u
  have hF_meas : ∀ᶠ N in atTop, AEStronglyMeasurable (F N) μ0 := by
    refine Eventually.of_forall fun N ↦ ?_
    exact (((continuous_normUserSnrCdf N).measurable.comp
      ((measurable_const.mul ((measurable_const.mul measurable_id).div_const r)).add_const
        0)).pow_const M |>.mul
      (measurable_maxEvePdf 1 1 L 1)).aestronglyMeasurable
  have h_bound : ∀ᶠ N in atTop, ∀ᵐ u ∂μ0, ‖F N u‖ ≤ maxEvePdf 1 1 L 1 u := by
    filter_upwards [Ici_mem_atTop 1] with N hN
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hcdf_nn := normUserSnrCdf_nonneg hN ((N : ℝ) * (ρ * u / r) + 0)
    have hpdf_nn := maxEvePdf_nonneg zero_lt_one zero_lt_one le_rfl L (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hcdf_nn M), abs_of_nonneg hpdf_nn]
    exact mul_le_of_le_one_left hpdf_nn (pow_le_one₀ hcdf_nn (normUserSnrCdf_le_one N _))
  have h_lim : ∀ᵐ u ∂μ0, Tendsto (fun N : ℕ ↦ F N u) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have ha_nn : 0 ≤ ρ * u / r := by positivity
    have hcdf_lim := (tendsto_normUserSnrCdf_atTop_N (ρ * u / r) 0 ha_nn le_rfl).pow M
    rw [zero_pow (by omega : M ≠ 0)] at hcdf_lim
    simpa only [F, zero_mul] using hcdf_lim.mul_const (maxEvePdf 1 1 L 1 u)
  have hdct := tendsto_integral_filter_of_dominated_convergence (maxEvePdf 1 1 L 1)
    hF_meas h_bound (integrableOn_Ioi_maxEvePdf zero_lt_one zero_lt_one le_rfl L) h_lim
  simp only [integral_zero] at hdct
  refine hdct.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  change (∫ u in Set.Ioi (0 : ℝ), F N u) = highSnrSuboptSopNormalized r ρ M N L
  rw [highSnrSuboptSopNormalized_def]
  have hcomp := integral_comp_mul_left_Ioi'
    (fun x ↦ normUserSnrCdf N (ρ * x / r) ^ M * maxEvePdf 1 N L 1 x) 0 hN_pos
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hcomp
  rw [← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hpdf := maxEvePdf_scale_N zero_lt_one zero_lt_one hN L u
  simp only [one_pow, one_mul, mul_one] at hpdf
  dsimp only [F]
  rw [add_zero, show ρ * ((N : ℝ) * u) / r = (N : ℝ) * (ρ * u / r) by ring]
  linear_combination -normUserSnrCdf N ((N : ℝ) * (ρ * u / r)) ^ M * hpdf

private lemma integral_Ioi_pos_of_continuousOn_pos'' {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hg_int : IntegrableOn g (Set.Ioi 0) volume)
    (h_le : ∀ u ∈ Set.Ioi (0 : ℝ), f u ≤ g u)
    (h_lt : ∀ u ∈ Set.Ioo (1 : ℝ) 2, f u < g u)
    (hcont : ContinuousOn (fun u ↦ g u - f u) (Set.Icc (1 : ℝ) 2)) :
    (∫ u in Set.Ioi (0 : ℝ), f u) < ∫ u in Set.Ioi (0 : ℝ), g u := by
  have hsub_icc : Set.Icc (5 / 4 : ℝ) (7 / 4) ⊆ Set.Icc (1 : ℝ) 2 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hsub : Set.Icc (5 / 4 : ℝ) (7 / 4) ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦
    Set.mem_Ioi.mpr (by linarith [(Set.mem_Icc.mp hu).1])
  have hdiff_int : IntegrableOn (fun u ↦ g u - f u) (Set.Ioi 0) volume := hg_int.sub hf_int
  have hdiff_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u - f u := fun u hu ↦ sub_nonneg.mpr (h_le u hu)
  have hmono_set :
      (∫ u in Set.Icc (5 / 4 : ℝ) (7 / 4), g u - f u) ≤
        ∫ u in Set.Ioi (0 : ℝ), g u - f u :=
    setIntegral_mono_set hdiff_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hdiff_nn) hsub.eventuallySubset
  have hmin_mem : ∃ u₀ ∈ Set.Icc (5 / 4 : ℝ) (7 / 4),
      ∀ u ∈ Set.Icc (5 / 4 : ℝ) (7 / 4), g u₀ - f u₀ ≤ g u - f u :=
    isCompact_Icc.exists_isMinOn ⟨(3 / 2 : ℝ), by norm_num⟩ (hcont.mono hsub_icc)
  obtain ⟨u₀, hu₀_icc, hu₀_min⟩ := hmin_mem
  have hu₀_pos : 0 < g u₀ - f u₀ :=
    sub_pos.mpr (h_lt u₀ ⟨by linarith [hu₀_icc.1], by linarith [hu₀_icc.2]⟩)
  set c0 := g u₀ - f u₀
  have hconst_le :
      (∫ _ in Set.Icc (5 / 4 : ℝ) (7 / 4), c0) ≤
        ∫ u in Set.Icc (5 / 4 : ℝ) (7 / 4), g u - f u :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hdiff_int.mono_set hsub)
      measurableSet_Icc fun u hu ↦ hu₀_min u hu
  have hconst_val : (∫ _ in Set.Icc (5 / 4 : ℝ) (7 / 4), c0) = (1 / 2 : ℝ) * c0 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hsub_int :
      (∫ u in Set.Ioi (0 : ℝ), g u - f u) =
        (∫ u in Set.Ioi (0 : ℝ), g u) - ∫ u in Set.Ioi (0 : ℝ), f u :=
    integral_sub hg_int hf_int
  linarith

private lemma pow_strict_tangency {M : ℕ} (hM : 2 ≤ M) {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ)
    (hne : t ≠ μ) :
    μ ^ M + (M : ℝ) * μ ^ (M - 1) * (t - μ) < t ^ M := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ M) ((M : ℝ) * x ^ (M - 1)) x :=
    fun x ↦ hasDerivAt_pow M x
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmvt := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ M)
      (fun s : ℝ ↦ (M : ℝ) * s ^ (M - 1)) hlt
      (continuousOn_pow M) (fun x _ ↦ hderiv x)
    obtain ⟨c, ⟨htc, hcμ⟩, hc_eq⟩ := hmvt
    have hc_pos : 0 < c := by linarith
    have hpow_lt : c ^ (M - 1) < μ ^ (M - 1) := pow_lt_pow_left₀ hcμ hc_pos.le (by omega)
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hslope_lt : (μ ^ M - t ^ M) / (μ - t) < (M : ℝ) * μ ^ (M - 1) := by
      rw [← hc_eq]
      exact mul_lt_mul_of_pos_left hpow_lt hM_pos
    have hsub_pos : 0 < μ - t := sub_pos.mpr hlt
    rw [div_lt_iff₀ hsub_pos] at hslope_lt
    linarith
  · have hmvt := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ M)
      (fun s : ℝ ↦ (M : ℝ) * s ^ (M - 1)) hgt
      (continuousOn_pow M) (fun x _ ↦ hderiv x)
    obtain ⟨c, ⟨hμc, hct⟩, hc_eq⟩ := hmvt
    have hc_pos : 0 < c := by linarith
    have hpow_lt : μ ^ (M - 1) < c ^ (M - 1) := pow_lt_pow_left₀ hμc hμ (by omega)
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hslope_gt : (M : ℝ) * μ ^ (M - 1) < (t ^ M - μ ^ M) / (t - μ) := by
      rw [← hc_eq]
      exact mul_lt_mul_of_pos_left hpow_lt hM_pos
    have hsub_pos : 0 < t - μ := sub_pos.mpr hgt
    rw [lt_div_iff₀ hsub_pos] at hslope_gt
    linarith

private lemma pow_nonneg_tangency {M : ℕ} (hM : 2 ≤ M) {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ) :
    μ ^ M + (M : ℝ) * μ ^ (M - 1) * (t - μ) ≤ t ^ M := by
  by_cases hne : t = μ
  · subst hne; ring_nf; rfl
  · exact (pow_strict_tangency hM ht hμ hne).le

/-- **Section V-C High-SNR Closed-Form OS SOP (`RIS.tex:1080–1087`)**: by Eq. (29)
`\eqref{eq_SOP_optimal}` and the single-user high-SNR closed form `\eqref{eq_sop_hsnr_final}`, the
high-SNR OS SOP is `(highSnrSingleUserClosedForm r ρ L N) ^ M`. -/
def highSnrOptClosedForm (pathLossRatio ρ : ℝ) (M L N : ℕ) : ℝ :=
  highSnrSingleUserClosedForm pathLossRatio ρ L N ^ M

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrOptClosedForm`. -/
theorem highSnrOptClosedForm_def (pathLossRatio ρ : ℝ) (M L N : ℕ) :
    highSnrOptClosedForm pathLossRatio ρ M L N =
      highSnrSingleUserClosedForm pathLossRatio ρ L N ^ M := rfl

/-- Positivity of `highSnrOptClosedForm` for positive $r, \rho > 0$ and $L, N \ge 1$. -/
theorem highSnrOptClosedForm_pos {pathLossRatio ρ : ℝ} (hr : 0 < pathLossRatio)
    (hρ : 0 < ρ) (M : ℕ) {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) :
    0 < highSnrOptClosedForm pathLossRatio ρ M L N :=
  pow_pos (highSnrSingleUserClosedForm_pos hr hρ hL hN) M

/-- **Remark 8 ($L^M$ Scaling, `RIS.tex:1085–1087`)**: `highSnrOptClosedForm` scales with the
number of eavesdroppers $L$ as $(L / L_0)^M$ (specifically $(k L)^M$). -/
theorem highSnrOptClosedForm_pow_L (pathLossRatio ρ : ℝ) (M k L N : ℕ) :
    highSnrOptClosedForm pathLossRatio ρ M (k * L) N =
      (k : ℝ) ^ M * highSnrOptClosedForm pathLossRatio ρ M L N := by
  rw [highSnrOptClosedForm_def, highSnrSingleUserClosedForm_linear_L, mul_pow,
    highSnrOptClosedForm_def]

/-- Minimum mode decay rate $\beta_{\min} = \min_{i \in \{1, 2, 3\}} \beta_i$ in Remark 8. -/
def highSnrSingleBetaMin (pathLossRatio ρ : ℝ) : ℝ :=
  min (highSnrSingleBeta pathLossRatio ρ 0)
    (min (highSnrSingleBeta pathLossRatio ρ 1) (highSnrSingleBeta pathLossRatio ρ 2))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrSingleBetaMin`. -/
theorem highSnrSingleBetaMin_def (pathLossRatio ρ : ℝ) :
    highSnrSingleBetaMin pathLossRatio ρ =
      min (highSnrSingleBeta pathLossRatio ρ 0)
        (min (highSnrSingleBeta pathLossRatio ρ 1) (highSnrSingleBeta pathLossRatio ρ 2)) := rfl

/-- Strict positivity $\beta_{\min} > 0$ for all $r > 0$ and $\rho > 0$. -/
theorem highSnrSingleBetaMin_pos {pathLossRatio ρ : ℝ} (hr : 0 < pathLossRatio) (hρ : 0 < ρ) :
    0 < highSnrSingleBetaMin pathLossRatio ρ := by
  rw [highSnrSingleBetaMin_def]
  exact lt_min (highSnrSingleBeta_pos hr hρ 0)
    (lt_min (highSnrSingleBeta_pos hr hρ 1) (highSnrSingleBeta_pos hr hρ 2))

private lemma highSnrSingleBetaMin_le {pathLossRatio ρ : ℝ} (i : Fin 3) :
    highSnrSingleBetaMin pathLossRatio ρ ≤ highSnrSingleBeta pathLossRatio ρ i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- **Remark 8 ($\exp(-M N)$ Bound, `RIS.tex:1085–1087`)**: `highSnrOptClosedForm` is bounded
above by $C^M (\sqrt{N})^M \exp(-M \beta_{\min} N)$, exhibiting the explicit $L^M$ and
$\exp(-M \beta_{\min} N)$ scaling rates. -/
theorem highSnrOptClosedForm_exp_bound {pathLossRatio ρ : ℝ}
    (hr : 0 < pathLossRatio) (hρ : 0 < ρ) (M L N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      highSnrOptClosedForm pathLossRatio ρ M L N ≤
        (L : ℝ) ^ M * C ^ M * (Real.sqrt N) ^ M *
          Real.exp (-((M : ℝ) * highSnrSingleBetaMin pathLossRatio ρ * (N : ℝ))) := by
  let coeff : Fin 3 → ℝ := fun i ↦
    qApproxWeight i * ((16 - Real.pi ^ 2) / 16) * Real.pi *
      Real.sqrt (2 * Real.pi * ρ * qApproxRate i) /
      ((ρ / (pathLossRatio / qApproxRate i) + 2 * ((16 - Real.pi ^ 2) / 16)) *
        Real.sqrt ((16 - Real.pi ^ 2) *
          (ρ + 2 * (pathLossRatio / qApproxRate i) * ((16 - Real.pi ^ 2) / 16))))
  have hcoeff_pos : ∀ i : Fin 3, 0 < coeff i := fun i ↦ by
    dsimp only [coeff]
    have hw : 0 < qApproxWeight i := qApproxWeight_pos i
    have hp : 0 < qApproxRate i := qApproxRate_pos i
    have ha0 : 0 < (16 - Real.pi ^ 2) / 16 := div_pos sixteen_sub_pi_sq_pos''' (by norm_num)
    have hpi : 0 < Real.pi := Real.pi_pos
    have h16 : 0 < 16 - Real.pi ^ 2 := sixteen_sub_pi_sq_pos'''
    positivity
  let C : ℝ := ∑ i : Fin 3, coeff i
  have hC_pos : 0 < C := Finset.sum_pos (fun i _ ↦ hcoeff_pos i) Finset.univ_nonempty
  refine ⟨C, hC_pos, ?_⟩
  have hsingle_le :
      highSnrSingleUserClosedForm pathLossRatio ρ L N ≤
        (L : ℝ) * C * Real.sqrt N *
          Real.exp (-highSnrSingleBetaMin pathLossRatio ρ * N) := by
    rw [highSnrSingleUserClosedForm_eq_exp_sum hr hρ L N]
    have hsum_le :
        (∑ i : Fin 3, coeff i *
            (Real.sqrt N * Real.exp (-highSnrSingleBeta pathLossRatio ρ i * N))) ≤
          ∑ i : Fin 3, coeff i *
            (Real.sqrt N * Real.exp (-highSnrSingleBetaMin pathLossRatio ρ * N)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
        (hcoeff_pos i).le
      refine Real.exp_le_exp.mpr ?_
      have hle := highSnrSingleBetaMin_le (pathLossRatio := pathLossRatio) (ρ := ρ) i
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hsum_eq :
        (∑ i : Fin 3, coeff i *
            (Real.sqrt N * Real.exp (-highSnrSingleBetaMin pathLossRatio ρ * N))) =
          C * Real.sqrt N * Real.exp (-highSnrSingleBetaMin pathLossRatio ρ * N) := by
      rw [← Finset.sum_mul]
      ring
    calc (L : ℝ) * ∑ i : Fin 3, coeff i * (Real.sqrt N *
            Real.exp (-highSnrSingleBeta pathLossRatio ρ i * N))
        ≤ (L : ℝ) * ∑ i : Fin 3, coeff i * (Real.sqrt N *
            Real.exp (-highSnrSingleBetaMin pathLossRatio ρ * N)) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
      _ = (L : ℝ) * C * Real.sqrt N * Real.exp (-highSnrSingleBetaMin pathLossRatio ρ * N) := by
          rw [hsum_eq]; ring
  have hsingle_nn : 0 ≤ highSnrSingleUserClosedForm pathLossRatio ρ L N := by
    rw [highSnrSingleUserClosedForm_eq_exp_sum hr hρ L N]
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact mul_nonneg (hcoeff_pos i).le (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  have hpow := pow_le_pow_left₀ hsingle_nn hsingle_le M
  rw [highSnrOptClosedForm_def]
  have hrhs :
      ((L : ℝ) * C * Real.sqrt N * Real.exp (-highSnrSingleBetaMin pathLossRatio ρ * N)) ^ M =
        (L : ℝ) ^ M * C ^ M * (Real.sqrt N) ^ M *
          Real.exp (-((M : ℝ) * highSnrSingleBetaMin pathLossRatio ρ * (N : ℝ))) := by
    rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul]
    congr 1
    ring_nf
  exact hpow.trans_eq hrhs

/-- **Remark 8 ($N \to \infty$ Decay, `RIS.tex:1085–1087`)**: for any fixed $M \ge 1$ and $L$,
`highSnrOptClosedForm r ρ M L N → 0` as $N \to \infty$. -/
theorem tendsto_highSnrOptClosedForm_atTop_N {pathLossRatio ρ : ℝ}
    (hr : 0 < pathLossRatio) (hρ : 0 < ρ) {M : ℕ} (hM : 1 ≤ M) (L : ℕ) :
    Tendsto (fun N : ℕ ↦ highSnrOptClosedForm pathLossRatio ρ M L N) atTop (𝓝 0) := by
  have hpow := (tendsto_highSnrSingleUserClosedForm_atTop hr hρ L).pow M
  rwa [zero_pow (by omega : M ≠ 0)] at hpow

/-- **Remark 8 ($M \to \infty$ Decay of Closed Form, `RIS.tex:1085–1087`)**: whenever the
single-user high-SNR closed form lies below `1` (which holds for all sufficiently large $N$ by
`tendsto_highSnrSingleUserClosedForm_atTop`), `highSnrOptClosedForm r ρ M L N → 0` exponentially
as $M \to \infty$. -/
theorem tendsto_highSnrOptClosedForm_atTop_M {pathLossRatio ρ : ℝ}
    (hr : 0 < pathLossRatio) (hρ : 0 < ρ) {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N)
    (hlt : highSnrSingleUserClosedForm pathLossRatio ρ L N < 1) :
    Tendsto (fun M : ℕ ↦ highSnrOptClosedForm pathLossRatio ρ M L N) atTop (𝓝 0) := by
  have hpos := highSnrSingleUserClosedForm_pos hr hρ hL hN
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le hlt

/-- **Remark 8 ($M \to \infty$ Decay of Exact High-SNR `OS` SOP, `RIS.tex:1085–1087`)**: for every
$r > 0$, $\rho > 0$, and $N, L \ge 1$, the normalized high-SNR `OS` SOP
`(highSnrSuboptSopNormalized r ρ 1 N L) ^ M` lies in $(0, 1)^M$ and decays geometrically to `0`
as $M \to \infty$. -/
theorem tendsto_highSnrOptSop_atTop_M {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    Tendsto (fun M : ℕ ↦ highSnrSuboptSopNormalized r ρ 1 N L ^ M) atTop (𝓝 0) := by
  have hpos : 0 < highSnrSuboptSopNormalized r ρ 1 N L :=
    highSnrSuboptSopNormalized_pos hr hρ hN hL
  have hlt : highSnrSuboptSopNormalized r ρ 1 N L < 1 := by
    rw [highSnrSuboptSopNormalized_def]
    have h1 : (∫ u in Set.Ioi (0 : ℝ), maxEvePdf 1 N L 1 u) = 1 :=
      integral_Ioi_maxEvePdf zero_lt_one zero_lt_one hN hL
    have hint : IntegrableOn (fun u : ℝ ↦ normUserSnrCdf N (ρ * u / r) * maxEvePdf 1 N L 1 u)
        (Set.Ioi 0) volume := by
      simpa only [pow_one] using
        integrableOn_normCdfPow_mul_maxEvePdf (r := r) (ρ := ρ) (M := 1) (L := L) hN
    have hcont_cdf : Continuous (fun u : ℝ ↦ normUserSnrCdf N (ρ * u / r)) :=
      (continuous_normUserSnrCdf N).comp
        ((continuous_const.mul continuous_id).div_const r)
    have hlt_int := integral_Ioi_pos_of_continuousOn_pos''
      hint (integrableOn_Ioi_maxEvePdf zero_lt_one zero_lt_one hN L)
      (fun u hu ↦ mul_le_of_le_one_left
        (maxEvePdf_nonneg zero_lt_one zero_lt_one hN L (Set.mem_Ioi.mp hu).le)
        (normUserSnrCdf_le_one N _))
      (fun u hu ↦ mul_lt_of_lt_one_left
        (maxEvePdf_pos zero_lt_one zero_lt_one hN hL (by linarith [(Set.mem_Ioo.mp hu).1]))
        (normUserSnrCdf_lt_one N _))
      ((continuous_maxEvePdf 1 N L 1).sub
        (hcont_cdf.mul (continuous_maxEvePdf 1 N L 1))).continuousOn
    simp only [pow_one]
    rwa [h1] at hlt_int
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le hlt

/-- **Remark 10** (`RIS.tex:1233–1236`): in the high-SNR saturation region, for any $M \ge 2$ users
and $N, L \ge 1$, the outage reduction achieved by `OS` relative to the single-user `ME` baseline
strictly exceeds the outage reduction achieved by `SS` relative to `ME`:
`ME - SS < ME - OS` (equivalently `OS < SS < ME`). -/
theorem highSnr_opt_gain_gt_subopt_gain {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {M N L : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    0 < highSnrSuboptSopNormalized r ρ 1 N L - highSnrSuboptSopNormalized r ρ M N L ∧
      highSnrSuboptSopNormalized r ρ 1 N L - highSnrSuboptSopNormalized r ρ M N L <
        highSnrSuboptSopNormalized r ρ 1 N L - highSnrSuboptSopNormalized r ρ 1 N L ^ M := by
  have hstrict :
      highSnrSuboptSopNormalized r ρ M N L < highSnrSuboptSopNormalized r ρ 1 N L :=
    highSnrSuboptSopNormalized_strictAnti_M hr hρ hN hL (by omega : 1 < M)
  have hjensen :
      highSnrSuboptSopNormalized r ρ 1 N L ^ M < highSnrSuboptSopNormalized r ρ M N L := by
    let μ : ℝ := highSnrSuboptSopNormalized r ρ 1 N L
    let pdf : ℝ → ℝ := maxEvePdf 1 N L 1
    let g : ℝ → ℝ := fun u ↦ normUserSnrCdf N (ρ * u / r)
    have hμ_nn : 0 ≤ μ := (highSnrSuboptSopNormalized_pos hr hρ hN hL).le
    have hpdf_int : IntegrableOn pdf (Set.Ioi 0) volume :=
      integrableOn_Ioi_maxEvePdf zero_lt_one zero_lt_one hN L
    have hpdf_one : (∫ u in Set.Ioi (0 : ℝ), pdf u) = 1 :=
      integral_Ioi_maxEvePdf zero_lt_one zero_lt_one hN hL
    have hg1_int : IntegrableOn (fun u ↦ g u * pdf u) (Set.Ioi 0) volume := by
      simpa only [g, pdf, pow_one] using
        integrableOn_normCdfPow_mul_maxEvePdf (r := r) (ρ := ρ) (M := 1) (L := L) hN
    have hgM_int : IntegrableOn (fun u ↦ g u ^ M * pdf u) (Set.Ioi 0) volume :=
      integrableOn_normCdfPow_mul_maxEvePdf (r := r) (ρ := ρ) (M := M) (L := L) hN
    have hg1_eq : (∫ u in Set.Ioi (0 : ℝ), g u * pdf u) = μ := by
      dsimp only [μ, g, pdf]
      rw [highSnrSuboptSopNormalized_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [pow_one]
    let f_lin : ℝ → ℝ := fun u ↦ (μ ^ M + (M : ℝ) * μ ^ (M - 1) * (g u - μ)) * pdf u
    have hflin_int : IntegrableOn f_lin (Set.Ioi 0) volume := by
      have hfun : f_lin = fun u ↦ (μ ^ M - (M : ℝ) * μ ^ (M - 1) * μ) * pdf u +
          ((M : ℝ) * μ ^ (M - 1)) * (g u * pdf u) := by
        funext u
        dsimp only [f_lin]
        ring
      rw [hfun]
      exact (hpdf_int.const_mul _).add (hg1_int.const_mul _)
    have hflin_eq : (∫ u in Set.Ioi (0 : ℝ), f_lin u) = μ ^ M := by
      have hfun : f_lin = fun u ↦ (μ ^ M - (M : ℝ) * μ ^ (M - 1) * μ) * pdf u +
          ((M : ℝ) * μ ^ (M - 1)) * (g u * pdf u) := by
        funext u
        dsimp only [f_lin]
        ring
      rw [hfun, integral_add (hpdf_int.const_mul _) (hg1_int.const_mul _),
        integral_const_mul, integral_const_mul, hpdf_one, hg1_eq]
      ring
    have h_le : ∀ u ∈ Set.Ioi (0 : ℝ), f_lin u ≤ g u ^ M * pdf u := fun u hu ↦ by
      have hpdf_nn := maxEvePdf_nonneg zero_lt_one zero_lt_one hN L (Set.mem_Ioi.mp hu).le
      have hg_nn := normUserSnrCdf_nonneg hN (ρ * u / r)
      exact mul_le_mul_of_nonneg_right (pow_nonneg_tangency hM hg_nn hμ_nn) hpdf_nn
    have h_not_all : ∃ u₀ ∈ Set.Ioi (0 : ℝ), f_lin u₀ < g u₀ ^ M * pdf u₀ := by
      have hg_mono : StrictMonoOn g (Set.Ioi 0) := by
        intro u₁ hu₁ u₂ hu₂ hlt
        dsimp only [g]
        exact strictMonoOn_normUserSnrCdf hN
          (Set.mem_Ici.mpr (by positivity [Set.mem_Ioi.mp hu₁]))
          (Set.mem_Ici.mpr (by positivity [Set.mem_Ioi.mp hu₂]))
          (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hρ) hr)
      have hne_or : g 1 ≠ μ ∨ g 2 ≠ μ := by
        by_contra h
        push Not at h
        have hlt : g 1 < g 2 := hg_mono (by simp : (1 : ℝ) ∈ Set.Ioi 0)
          (by simp : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num)
        linarith [h.1, h.2]
      obtain ⟨u₀, hu₀, hne⟩ : ∃ u₀ ∈ Set.Ioi (0 : ℝ), g u₀ ≠ μ := by
        rcases hne_or with h1 | h2
        · exact ⟨1, by simp, h1⟩
        · exact ⟨2, by simp, h2⟩
      have hu₀_pos : 0 < u₀ := Set.mem_Ioi.mp hu₀
      exact ⟨u₀, hu₀, mul_lt_mul_of_pos_right
        (pow_strict_tangency hM (normUserSnrCdf_nonneg hN _) hμ_nn hne)
        (maxEvePdf_pos zero_lt_one zero_lt_one hN hL hu₀_pos)⟩
    obtain ⟨u₀, hu₀, hlt_u0⟩ := h_not_all
    have hcont_diff : Continuous (fun u : ℝ ↦ g u ^ M * pdf u - f_lin u) := by
      have hg_cont : Continuous g :=
        (continuous_normUserSnrCdf N).comp ((continuous_const.mul continuous_id).div_const r)
      have hpdf_cont : Continuous pdf := continuous_maxEvePdf 1 N L 1
      have hflin_cont : Continuous f_lin :=
        ((continuous_const.add (continuous_const.mul (hg_cont.sub continuous_const)))).mul
          hpdf_cont
      exact ((hg_cont.pow M).mul hpdf_cont).sub hflin_cont
    have h_open : IsOpen ((fun u ↦ g u ^ M * pdf u - f_lin u) ⁻¹' Set.Ioi 0 ∩ Set.Ioi 0) :=
      (isOpen_Ioi.preimage hcont_diff).inter isOpen_Ioi
    have hu₀_mem : u₀ ∈ (fun u ↦ g u ^ M * pdf u - f_lin u) ⁻¹' Set.Ioi 0 ∩ Set.Ioi 0 :=
      ⟨sub_pos.mpr hlt_u0, hu₀⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp h_open u₀ hu₀_mem
    let a : ℝ := u₀ - δ / 2
    let b : ℝ := u₀ + δ / 2
    have ha_lt_b : a < b := by dsimp only [a, b]; linarith
    have hab_sub_Ioi : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦ by
      have hmem : u ∈ Metric.ball u₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hu1 : u₀ - δ / 2 ≤ u := (Set.mem_Icc.mp hu).1
        have hu2 : u ≤ u₀ + δ / 2 := (Set.mem_Icc.mp hu).2
        constructor <;> linarith
      exact (hball hmem).2
    have hab_pos : ∀ u ∈ Set.Icc a b, 0 < g u ^ M * pdf u - f_lin u := fun u hu ↦ by
      have hmem : u ∈ Metric.ball u₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hu1 : u₀ - δ / 2 ≤ u := (Set.mem_Icc.mp hu).1
        have hu2 : u ≤ u₀ + δ / 2 := (Set.mem_Icc.mp hu).2
        constructor <;> linarith
      exact (hball hmem).1
    have hdiff_int : IntegrableOn (fun u ↦ g u ^ M * pdf u - f_lin u) (Set.Ioi 0) volume :=
      hgM_int.sub hflin_int
    have hmono_set :
        (∫ u in Set.Icc a b, g u ^ M * pdf u - f_lin u) ≤
          ∫ u in Set.Ioi (0 : ℝ), g u ^ M * pdf u - f_lin u :=
      setIntegral_mono_set hdiff_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ sub_nonneg.mpr (h_le u hu))
        hab_sub_Ioi.eventuallySubset
    have hu₀_icc : u₀ ∈ Set.Icc a b := ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
    obtain ⟨v₀, hv₀_icc, hv₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨u₀, hu₀_icc⟩ hcont_diff.continuousOn
    have hv₀_pos : 0 < g v₀ ^ M * pdf v₀ - f_lin v₀ := hab_pos v₀ hv₀_icc
    have hconst_le :
        (∫ _ in Set.Icc a b, g v₀ ^ M * pdf v₀ - f_lin v₀) ≤
          ∫ u in Set.Icc a b, g u ^ M * pdf u - f_lin u :=
      setIntegral_mono_on (integrableOn_const (by simp)) (hdiff_int.mono_set hab_sub_Ioi)
        measurableSet_Icc fun u hu ↦ hv₀_min hu
    have hconst_pos : 0 < ∫ _ in Set.Icc a b, g v₀ ^ M * pdf v₀ - f_lin v₀ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le ha_lt_b.le, smul_eq_mul]
      exact mul_pos (sub_pos.mpr ha_lt_b) hv₀_pos
    have hsub_eq :
        (∫ u in Set.Ioi (0 : ℝ), g u ^ M * pdf u - f_lin u) =
          (∫ u in Set.Ioi (0 : ℝ), g u ^ M * pdf u) - ∫ u in Set.Ioi (0 : ℝ), f_lin u :=
      integral_sub hgM_int hflin_int
    have hfin : (∫ u in Set.Ioi (0 : ℝ), f_lin u) < ∫ u in Set.Ioi (0 : ℝ), g u ^ M * pdf u := by
      linarith
    rwa [hflin_eq, show (∫ u in Set.Ioi (0 : ℝ), g u ^ M * pdf u) =
        highSnrSuboptSopNormalized r ρ M N L from rfl] at hfin
  exact ⟨sub_pos.mpr hstrict, by linarith⟩

/-! ### 2. Remark 11: RIS-Aided Scheduling Outperforms DF Relaying (`R-NDL` and `R-DL`) for
Sufficiently Large $N$ -/

/-- **Remark 11 (`R-NDL` comparison, `RIS.tex:1302–1305`)**: for any fixed positive RIS parameters
($\eta, \bar{\Gamma}_{\text{U}}, \bar{\Gamma}_{\text{E}} > 0$, $R_{\text{th}} \ge 0$) and any
fixed positive `R-NDL` DF relay link SNRs ($\lambda_{\text{SR}}, \lambda_{\text{RU}},
\lambda_{\text{RE}} > 0$, threshold $\rho_{\text{relay}} \ge 1$), there exists a critical RIS
element count $N_0 \ge 1$ such that for all $N \ge N_0$, both RIS `OS` and RIS `SS` achieve
strictly smaller secrecy outage probability than `R-NDL` relaying. -/
theorem ris_eventually_outperforms_dfRelayNdl
    {eta snrBarU snrBarE Rth lambdaSR lambdaRU lambdaRE rhoRelay : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hR : 0 ≤ Rth)
    (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (hRE : 0 < lambdaRE) (hρR : 1 ≤ rhoRelay)
    {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      optSop eta snrBarU snrBarE Rth M N L ≤
          suboptSopIntegral eta snrBarU snrBarE (sopThreshold Rth) M N L ∧
        suboptSopIntegral eta snrBarU snrBarE (sopThreshold Rth) M N L <
          dfRelayNdlClosedFormSop lambdaSR lambdaRU lambdaRE rhoRelay M L := by
  have hrho : 1 ≤ sopThreshold Rth := by
    rw [sopThreshold_def]
    exact Real.one_le_rpow one_le_two hR
  have hpos := dfRelayNdlClosedFormSop_pos hSR hRU hRE hρR hM hL
  have hlim := tendsto_suboptSopIntegral_atTop_N heta hU hE hrho hM L
  have hev : ∀ᶠ N in atTop,
      suboptSopIntegral eta snrBarU snrBarE (sopThreshold Rth) M N L <
        dfRelayNdlClosedFormSop lambdaSR lambdaRU lambdaRE rhoRelay M L :=
    hlim.eventually (gt_mem_nhds hpos)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 1 N₁, le_max_left 1 N₁, fun N hN ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := (le_max_left 1 N₁).trans hN
  have hN_geN1 : N₁ ≤ N := (le_max_right 1 N₁).trans hN
  exact ⟨optSop_le_suboptSop heta hU hE hN_ge1 hL, hN₁ N hN_geN1⟩

/-- **Remark 11 (`R-DL` comparison, `RIS.tex:1302–1305`)**: for any fixed positive RIS parameters
and any fixed positive `R-DL` DF relay link SNRs satisfying distinct pole rates, there exists a
critical RIS element count $N_0 \ge 1$ such that for all $N \ge N_0$, both RIS `OS` and RIS `SS`
achieve strictly smaller secrecy outage probability than `R-DL` relaying (despite the RIS lacking
a direct link while `R-DL` exploits MRC over the source-to-user direct link) as well as `R-NDL`. -/
theorem ris_eventually_outperforms_dfRelayDl
    {eta snrBarU snrBarE Rth lambdaSU lambdaSR lambdaRU lambdaRE rhoRelay : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hR : 0 ≤ Rth)
    (hSU : 0 < lambdaSU) (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (hRE : 0 < lambdaRE)
    (hρR : 1 ≤ rhoRelay) {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hnondeg : ∀ m ∈ Finset.Icc 1 M,
      1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m ≠ 0) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      optSop eta snrBarU snrBarE Rth M N L ≤
          suboptSopIntegral eta snrBarU snrBarE (sopThreshold Rth) M N L ∧
        suboptSopIntegral eta snrBarU snrBarE (sopThreshold Rth) M N L <
          dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE rhoRelay M L ∧
        dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE rhoRelay M L ≤
          dfRelayNdlClosedFormSop lambdaSR lambdaRU lambdaRE rhoRelay M L := by
  have hrho : 1 ≤ sopThreshold Rth := by
    rw [sopThreshold_def]
    exact Real.one_le_rpow one_le_two hR
  have hpos := dfRelayDlClosedFormSop_pos hSU hSR hRU hRE hρR hM hL hnondeg
  have hdom := dfRelayDlSop_le_dfRelayNdlSop hSU hSR hRU hRE hρR hM hL hnondeg
  have hlim := tendsto_suboptSopIntegral_atTop_N heta hU hE hrho hM L
  have hev : ∀ᶠ N in atTop,
      suboptSopIntegral eta snrBarU snrBarE (sopThreshold Rth) M N L <
        dfRelayDlClosedFormSop lambdaSU lambdaSR lambdaRU lambdaRE rhoRelay M L :=
    hlim.eventually (gt_mem_nhds hpos)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 1 N₁, le_max_left 1 N₁, fun N hN ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := (le_max_left 1 N₁).trans hN
  have hN_geN1 : N₁ ≤ N := (le_max_right 1 N₁).trans hN
  exact ⟨optSop_le_suboptSop heta hU hE hN_ge1 hL, hN₁ N hN_geN1, hdom⟩

end Papers.arxiv_2403_02963

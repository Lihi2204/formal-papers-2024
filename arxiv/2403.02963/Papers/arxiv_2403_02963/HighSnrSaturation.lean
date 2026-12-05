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
public import Papers.arxiv_2403_02963.GaussianIntegrals
public import Papers.arxiv_2403_02963.OptimalScheduling
public import Papers.arxiv_2403_02963.PlanarGeometry
public import Papers.arxiv_2403_02963.SignalModel
public import Papers.arxiv_2403_02963.SuboptimalScheduling
public import Papers.arxiv_2403_02963.SystemModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# High-SNR Saturation and Single-User Asymptotic SOP Analysis

This module formalizes Section V (opening saturation limit Eq. (30)) and Section V-A (Eqs. (31)–(36)
and Remarks 1–4) of `arXiv:2403.02963v1` (*"Opportunistic User Scheduling for Secure RIS-aided
Wireless Communications"*), establishing the zero-noise-floor high-SNR SNR-ratio outage probability
and integral representation, Lebesgue dominated convergence saturation as $P \to \infty$,
single-user high-SNR closed forms, and parameter scaling (Remarks 1–4).

## Main declarations

- **Zero-noise-floor high-SNR integrals (Eq. (30) `\eqref{eq_SOP_approx}`) and $P \to \infty$
  saturation**:
  - `Papers.«arxiv-2403.02963».highSnrSingleUserSopIntegral`,
    `Papers.«arxiv-2403.02963».highSnrSuboptSopIntegral`,
    `Papers.«arxiv-2403.02963».highSnrOptSop`,
    `Papers.«arxiv-2403.02963».highSnrSuboptSopNormalized`: zero-noise-floor integrals
    $\int_0^\infty F_{\Gamma_{\text{U}}^{(m^*)}}(\rho x) f_{\Gamma_{\text{E}}^{(m^*)}}(x)\,dx$
    and their $(P, N_0, \eta, \xi)$-invariant normalized form.
  - `Papers.«arxiv-2403.02963».highSnrSubopt_ratio_prob_eq_integral`,
    `Papers.«arxiv-2403.02963».highSnrSingleUser_ratio_prob_eq_integral`: product-measure SNR-ratio
    outage probability identity $\mathbb{P}(\Gamma_{\text{U}}^{(m^*)} / \Gamma_{\text{E}}^{(m^*)} <
    \rho) = \int_0^\infty F_{\Gamma_{\text{U}}^{(m^*)}}(\rho x)
    f_{\Gamma_{\text{E}}^{(m^*)}}(x)\,dx$ (Eq. (30)).
  - `Papers.«arxiv-2403.02963».highSnrSuboptSopIntegral_eq_normalized`,
    `Papers.«arxiv-2403.02963».highSnrOptSop_eq_normalized`,
    `Papers.«arxiv-2403.02963».highSnrSuboptSopNormalized_pos`,
    `Papers.«arxiv-2403.02963».tendsto_suboptSopIntegral_atTop`,
    `Papers.«arxiv-2403.02963».tendsto_optSop_atTop`,
    `Papers.«arxiv-2403.02963».tendsto_optSop_atTop_eq_highSnrOptSop`: Lebesgue dominated
    convergence proof that both exact `SS` and `OS` SOPs converge as $P \to \infty$ to strictly
    positive, $(P, N_0, \eta)$-independent saturation floors.
- **Single-user high-SNR closed forms (Section V-A) and Remarks 1–4**:
  - `Papers.«arxiv-2403.02963».highSnrJPlusTerm`,
    `Papers.«arxiv-2403.02963».highSnrJPlusTerm_eq_integral`: evaluation of Eqs. (32)–(33)
    (`\eqref{eq_Jplus_approx}` = `\eqref{eq_Jplus_closed}`).
  - `Papers.«arxiv-2403.02963».highSnrSingleUserApprox2`,
    `Papers.«arxiv-2403.02963».highSnrSingleUserApprox3`,
    `Papers.«arxiv-2403.02963».highSnrSingleUserClosedForm`: Eqs. (34)–(36)
    (`\eqref{eq_sop_hsnr2}`–`\eqref{eq_sop_hsnr_final}`), with
    `Papers.«arxiv-2403.02963».highSnrSingleUserApprox2_eq_approx3` proving exact cancellation of
    $\eta$, $P$, and $N_0$ (Remark 1).
  - `Papers.«arxiv-2403.02963».highSnrSingleUserClosedForm_linear_L` (Remark 2),
    `Papers.«arxiv-2403.02963».tendsto_highSnrSingleUserClosedForm_atTop` (Remark 3:
    $\sqrt{N} e^{-\beta N}$ decay with $\beta > 0$), and
    `Papers.«arxiv-2403.02963».highSnrSuboptSopNormalized_strictAnti_pathLossRatio` (Remark 4 &
    Remark 7: path-loss ratio $\zeta_{\text{SU}} / \zeta_{\text{SE}}$ monotonicity via
    `RisPlanarGeometry`).

## Source correspondence

- Eq. (30) `\eqref{eq_SOP_approx}`:
  `Papers.«arxiv-2403.02963».highSnrSubopt_ratio_prob_eq_integral`,
  `Papers.«arxiv-2403.02963».tendsto_suboptSopIntegral_atTop`,
  `Papers.«arxiv-2403.02963».tendsto_optSop_atTop`.
- Eqs. (32)–(36) `\eqref{eq_Jplus_approx}`–`\eqref{eq_sop_hsnr_final}` & Remarks 1–4:
  `Papers.«arxiv-2403.02963».highSnrJPlusTerm_eq_integral`,
  `Papers.«arxiv-2403.02963».highSnrSingleUserApprox2_eq_approx3`,
  `Papers.«arxiv-2403.02963».highSnrSingleUserClosedForm`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2403_02963

private lemma sixteen_sub_pi_sq_pos' : 0 < 16 - Real.pi ^ 2 := by
  nlinarith [Real.pi_pos, Real.pi_lt_four]

private lemma risMuU_eq_eta_mul (eta : ℝ) (N : ℕ) :
    risMuU eta N = eta * risMuU 1 N := by
  rw [risMuU_def, risMuU_def]
  ring

private lemma risSigmaU_eq_eta_mul (eta : ℝ) (N : ℕ) :
    risSigmaU eta N = eta * risSigmaU 1 N := by
  rw [risSigmaU_def, risSigmaU_def]
  ring

private lemma risXi_eq_one {eta : ℝ} (heta : 0 < eta) (N : ℕ) :
    risXi eta N = risXi 1 N := by
  rw [risXi_def, risXi_def, risMuU_eq_eta_mul eta N, risSigmaU_eq_eta_mul eta N]
  congr 2
  field_simp

/-! ### 1. Zero-Noise-Floor High-SNR Integrals (`\eqref{eq_SOP_approx}`) and Saturation Limit -/

/-- Zero-noise-floor high-SNR single-user SOP integral
$\int_0^{\infty} F_{\Gamma_{\text{U}}^{(m)}}(\rho x) f_{\Gamma_{\text{E}}^{(m)}}(x)\,dx$
(`\eqref{eq_SOP_approx}` for $M = 1$). -/
def highSnrSingleUserSopIntegral (eta snrBarU snrBarE ρ : ℝ) (N L : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), userSnrCdf eta snrBarU N (ρ * x) * maxEvePdf eta N L snrBarE x

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrSingleUserSopIntegral`. -/
theorem highSnrSingleUserSopIntegral_def (eta snrBarU snrBarE ρ : ℝ) (N L : ℕ) :
    highSnrSingleUserSopIntegral eta snrBarU snrBarE ρ N L =
      ∫ x in Set.Ioi (0 : ℝ),
        userSnrCdf eta snrBarU N (ρ * x) * maxEvePdf eta N L snrBarE x := rfl

/-- Zero-noise-floor high-SNR SS SOP integral
$\int_0^{\infty} F_{\Gamma_{\text{U}}^{(m^*)}}(\rho x) f_{\Gamma_{\text{E}}^{(m^*)}}(x)\,dx$
(`\eqref{eq_SOP_approx}`). -/
def highSnrSuboptSopIntegral (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    suboptUserSnrCdf eta snrBarU M N (ρ * x) * maxEvePdf eta N L snrBarE x

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrSuboptSopIntegral`. -/
theorem highSnrSuboptSopIntegral_def (eta snrBarU snrBarE ρ : ℝ) (M N L : ℕ) :
    highSnrSuboptSopIntegral eta snrBarU snrBarE ρ M N L =
      ∫ x in Set.Ioi (0 : ℝ),
        suboptUserSnrCdf eta snrBarU M N (ρ * x) * maxEvePdf eta N L snrBarE x := rfl

/-- Zero-noise-floor high-SNR OS secrecy outage probability
$(\mathcal{P}_{\text{out}, 1}^{\text{high}})^M$. -/
def highSnrOptSop (eta snrBarU snrBarE Rth : ℝ) (M N L : ℕ) : ℝ :=
  highSnrSingleUserSopIntegral eta snrBarU snrBarE (sopThreshold Rth) N L ^ M

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrOptSop`. -/
theorem highSnrOptSop_def (eta snrBarU snrBarE Rth : ℝ) (M N L : ℕ) :
    highSnrOptSop eta snrBarU snrBarE Rth M N L =
      highSnrSingleUserSopIntegral eta snrBarU snrBarE (sopThreshold Rth) N L ^ M := rfl

/-- Scale-normalized single-user SNR CDF $F_0(y) = 1 - \xi_1 Q((\sqrt{y} - \mu_1)/\sigma_1)$
for $y \ge 0$ (independent of $P$, $N_0$, and $\eta$). -/
def normUserSnrCdf (N : ℕ) (y : ℝ) : ℝ :=
  if 0 ≤ y then
    1 - risXi 1 N * gaussianQ ((Real.sqrt y - risMuU 1 N) / risSigmaU 1 N)
  else 0

/-- Definitional expansion of `Papers.«arxiv-2403.02963».normUserSnrCdf`. -/
theorem normUserSnrCdf_def (N : ℕ) (y : ℝ) :
    normUserSnrCdf N y =
      if 0 ≤ y then
        1 - risXi 1 N * gaussianQ ((Real.sqrt y - risMuU 1 N) / risSigmaU 1 N)
      else 0 := rfl

/-- Scale-invariant high-SNR SS SOP integral expressed solely in terms of the path-loss ratio
$r = \zeta_{\text{SU}} / \zeta_{\text{SE}}$, threshold $\rho$, and $(M, N, L)$. -/
def highSnrSuboptSopNormalized (pathLossRatio ρ : ℝ) (M N L : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ),
    normUserSnrCdf N (ρ * u / pathLossRatio) ^ M * maxEvePdf 1 N L 1 u

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrSuboptSopNormalized`. -/
theorem highSnrSuboptSopNormalized_def (pathLossRatio ρ : ℝ) (M N L : ℕ) :
    highSnrSuboptSopNormalized pathLossRatio ρ M N L =
      ∫ u in Set.Ioi (0 : ℝ),
        normUserSnrCdf N (ρ * u / pathLossRatio) ^ M * maxEvePdf 1 N L 1 u := rfl

/-- Nonnegativity of `normUserSnrCdf N y` for `1 ≤ N`. -/
theorem normUserSnrCdf_nonneg {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    0 ≤ normUserSnrCdf N y := by
  simpa only [normUserSnrCdf_def, userSnrCdf_def, div_one] using
    userSnrCdf_nonneg zero_lt_one hN 1 y

/-- Upper bound `normUserSnrCdf N y ≤ 1`. -/
theorem normUserSnrCdf_le_one (N : ℕ) (y : ℝ) :
    normUserSnrCdf N y ≤ 1 := by
  simpa only [normUserSnrCdf_def, userSnrCdf_def, div_one] using
    userSnrCdf_le_one 1 1 N y

/-- Strict positivity of `normUserSnrCdf N y` for `1 ≤ N` and `0 < y`. -/
theorem normUserSnrCdf_pos {N : ℕ} (hN : 1 ≤ N) {y : ℝ} (hy : 0 < y) :
    0 < normUserSnrCdf N y := by
  rw [normUserSnrCdf_def, ite_eq_left hy.le]
  have hsig : 0 < risSigmaU 1 N := risSigmaU_pos zero_lt_one hN
  have hq_lt :
      gaussianQ ((Real.sqrt y - risMuU 1 N) / risSigmaU 1 N) <
        gaussianQ (-risMuU 1 N / risSigmaU 1 N) := by
    refine strictAnti_gaussianQ ?_
    rw [div_lt_div_iff_of_pos_right hsig]
    linarith [Real.sqrt_pos.mpr hy]
  have hprod :
      risXi 1 N * gaussianQ ((Real.sqrt y - risMuU 1 N) / risSigmaU 1 N) < 1 := by
    rw [risXi_def, inv_mul_lt_iff₀ (gaussianQ_pos _), mul_one]
    exact hq_lt
  linarith

/-- Strict upper bound `normUserSnrCdf N y < 1`. -/
theorem normUserSnrCdf_lt_one (N : ℕ) (y : ℝ) :
    normUserSnrCdf N y < 1 := by
  rw [normUserSnrCdf_def]
  split_ifs
  · have hprod : 0 < risXi 1 N * gaussianQ ((Real.sqrt y - risMuU 1 N) / risSigmaU 1 N) :=
      mul_pos (risXi_pos 1 N) (gaussianQ_pos _)
    linarith
  · exact zero_lt_one

/-- Strict monotonicity of `normUserSnrCdf N` on `[0, ∞)` for `1 ≤ N`. -/
theorem strictMonoOn_normUserSnrCdf {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (normUserSnrCdf N) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hy₁_nn : 0 ≤ y₁ := Set.mem_Ici.mp hy₁
  have hy₂_nn : 0 ≤ y₂ := Set.mem_Ici.mp hy₂
  rw [normUserSnrCdf_def, ite_eq_left hy₁_nn, normUserSnrCdf_def, ite_eq_left hy₂_nn]
  have hsig : 0 < risSigmaU 1 N := risSigmaU_pos zero_lt_one hN
  have hxi : 0 < risXi 1 N := risXi_pos 1 N
  have hsqrt : Real.sqrt y₁ < Real.sqrt y₂ := Real.sqrt_lt_sqrt hy₁_nn hlt
  have hq : gaussianQ ((Real.sqrt y₂ - risMuU 1 N) / risSigmaU 1 N) <
      gaussianQ ((Real.sqrt y₁ - risMuU 1 N) / risSigmaU 1 N) :=
    strictAnti_gaussianQ (div_lt_div_of_pos_right (by linarith) hsig)
  nlinarith

/-- Continuity of `normUserSnrCdf N` on `ℝ`. -/
theorem continuous_normUserSnrCdf (N : ℕ) : Continuous (normUserSnrCdf N) := by
  have heq : normUserSnrCdf N = userSnrCdf 1 1 N := by
    ext y
    simp [normUserSnrCdf_def, userSnrCdf_def]
  rw [heq]
  exact continuous_userSnrCdf 1 1 N

/-- Scaling invariance `userSnrCdf eta snrBarU N (eta^2 * x) = normUserSnrCdf N (x / snrBarU)`. -/
theorem userSnrCdf_scale {eta snrBarU : ℝ} (heta : 0 < eta) (hU : 0 < snrBarU)
    (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    userSnrCdf eta snrBarU N (eta ^ 2 * x) = normUserSnrCdf N (x / snrBarU) := by
  have h1 : 0 ≤ eta ^ 2 * x := mul_nonneg (sq_nonneg eta) hx
  have h2 : 0 ≤ x / snrBarU := div_nonneg hx hU.le
  rw [userSnrCdf_of_nonneg eta snrBarU N h1, normUserSnrCdf_def, ite_eq_left h2,
    risXi_eq_one heta N, risMuU_eq_eta_mul eta N, risSigmaU_eq_eta_mul eta N]
  have hsqrt : Real.sqrt (eta ^ 2 * x / snrBarU) = eta * Real.sqrt (x / snrBarU) := by
    rw [show eta ^ 2 * x / snrBarU = eta ^ 2 * (x / snrBarU) by ring,
      Real.sqrt_mul (sq_nonneg eta), Real.sqrt_sq heta.le]
  rw [hsqrt]
  congr 2
  field_simp

private lemma maxEvePdf_scale {eta snrBarE : ℝ} (heta : 0 < eta) (hE : 0 < snrBarE)
    (N L : ℕ) (u : ℝ) :
    (eta ^ 2 * snrBarE) * maxEvePdf eta N L snrBarE (eta ^ 2 * snrBarE * u) =
      maxEvePdf 1 N L 1 u := by
  rw [maxEvePdf_def, maxEvePdf_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hlam : risLambdaEL eta N l snrBarE = (eta ^ 2 * snrBarE) * risLambdaEL 1 N l 1 := by
    rw [risLambdaEL_def, risLambdaEL_def, risLambdaE_def, risLambdaE_def]
    ring
  rw [hlam]
  have hsc : eta ^ 2 * snrBarE ≠ 0 := by positivity
  have hexp : -(eta ^ 2 * snrBarE * u) / ((eta ^ 2 * snrBarE) * risLambdaEL 1 N l 1) =
      -u / risLambdaEL 1 N l 1 := by
    field_simp
  rw [hexp]
  field_simp

private lemma ratio_prod_eq_integral {μU : Measure ℝ} [IsProbabilityMeasure μU]
    [NullSingletonClass μU] {eta snrBarE ρ : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarE)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    (μU.prod (maxEveMeasure eta N L snrBarE)).real {p : ℝ × ℝ | p.1 / p.2 < ρ} =
      ∫ x in Set.Ioi (0 : ℝ), cdf μU (ρ * x) * maxEvePdf eta N L snrBarE x := by
  set μE := maxEveMeasure eta N L snrBarE
  have _ : IsProbabilityMeasure μE := isProbabilityMeasure_maxEveMeasure heta hsnr hN hL
  have hdens : μE = ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
      (fun x ↦ ENNReal.ofReal (maxEvePdf eta N L snrBarE x)) :=
    maxEveMeasure_eq_withDensity heta hsnr hN hL
  have hE_nonpos : μE (Set.Iic 0) = 0 := by
    have hinter : (Set.Iic (0 : ℝ)) ∩ Set.Ioi 0 = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      linarith
    rw [hdens, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hinter, setLIntegral_empty]
  have hnull_strip : (μU.prod μE) (Set.univ ×ˢ Set.Iic 0) = 0 := by
    rw [Measure.prod_prod, hE_nonpos, mul_zero]
  set A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 / p.2 < ρ}
  set B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < ρ * p.2}
  set N0s : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iic 0
  have hdiff_eq : A \ N0s = B \ N0s := by
    ext p
    simp only [A, B, N0s, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ,
      Set.mem_Iic, true_and, not_le]
    constructor <;> rintro ⟨h1, hp2⟩ <;> refine ⟨?_, hp2⟩
    · exact (div_lt_iff₀ hp2).mp h1
    · exact (div_lt_iff₀ hp2).mpr h1
  have hnull_real : (μU.prod μE).real N0s = 0 := by
    rw [measureReal_def, hnull_strip, ENNReal.toReal_zero]
  have hfin : (μU.prod μE) N0s ≠ ⊤ := by
    rw [hnull_strip]
    exact ENNReal.zero_ne_top
  have hprod_real : (μU.prod μE).real A = (μU.prod μE).real B := by
    rw [← measureReal_sdiff_null hnull_real hfin, hdiff_eq, measureReal_sdiff_null hnull_real hfin]
  have hmeas_lt : MeasurableSet B :=
    measurableSet_lt measurable_fst (measurable_const.mul measurable_snd)
  have hsec : ∀ x : ℝ,
      μU ((fun u : ℝ ↦ (u, x)) ⁻¹' B) = ENNReal.ofReal (cdf μU (ρ * x)) := by
    intro x
    have hpre : (fun u : ℝ ↦ (u, x)) ⁻¹' B = Set.Iio (ρ * x) := rfl
    rw [hpre, measure_congr (Iio_ae_eq_Iic (μ := μU) (a := ρ * x)), ofReal_cdf]
  have hint_cdf : Integrable (fun x : ℝ ↦ cdf μU (ρ * x)) μE := by
    refine Integrable.of_bound
      ((monotone_cdf μU).measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (cdf_nonneg μU _)]
    exact cdf_le_one μU _
  have hnn_cdf : 0 ≤ᵐ[μE] fun x : ℝ ↦ cdf μU (ρ * x) :=
    ae_of_all _ fun x ↦ cdf_nonneg μU _
  have hnn_pdf : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 0)] maxEvePdf eta N L snrBarE :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      maxEvePdf_nonneg heta hsnr hN L (Set.mem_Ioi.mp hx).le
  rw [hprod_real, measureReal_def, Measure.prod_apply_symm hmeas_lt]
  simp_rw [hsec]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_cdf hnn_cdf,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_cdf),
    hdens, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_maxEvePdf eta N L snrBarE).aemeasurable hnn_pdf]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- **Eq. (30) (`\eqref{eq_SOP_approx}`) Product-Measure SNR-Ratio Identity for `SS`**: for
independent scheduled user SNR `suboptUserSnrMeasure eta snrBarU M N` and maximum eavesdropper SNR
`maxEveMeasure eta N L snrBarE`, the zero-noise-floor ratio outage probability
$\mathbb{P}(\Gamma_{\text{U}}^{(m^*)} / \Gamma_{\text{E}}^{(m^*)} < \rho)$ equals
`highSnrSuboptSopIntegral eta snrBarU snrBarE ρ M N L`. -/
theorem highSnrSubopt_ratio_prob_eq_integral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE)
    {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ((suboptUserSnrMeasure eta snrBarU M N).prod (maxEveMeasure eta N L snrBarE)).real
        {p : ℝ × ℝ | p.1 / p.2 < ρ} =
      highSnrSuboptSopIntegral eta snrBarU snrBarE ρ M N L := by
  have _ := isProbabilityMeasure_suboptUserSnrMeasure heta hM hN snrBarU
  have _ := nullSingletonClass_suboptUserSnrMeasure heta hU hM hN
  rw [ratio_prod_eq_integral heta hE hN hL, highSnrSuboptSopIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [cdf_suboptUserSnrMeasure_eq heta hU hM hN]

/-- **Eq. (30) (`\eqref{eq_SOP_approx}`) Product-Measure SNR-Ratio Identity for a Single User**:
the single-user zero-noise-floor ratio outage probability equals `highSnrSingleUserSopIntegral`. -/
theorem highSnrSingleUser_ratio_prob_eq_integral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ((userSnrMeasure eta snrBarU N).prod (maxEveMeasure eta N L snrBarE)).real
        {p : ℝ × ℝ | p.1 / p.2 < ρ} =
      highSnrSingleUserSopIntegral eta snrBarU snrBarE ρ N L := by
  have _ := isProbabilityMeasure_userSnrMeasure heta hN snrBarU
  have _ := nullSingletonClass_userSnrMeasure heta hU hN
  rw [ratio_prod_eq_integral heta hE hN hL, highSnrSingleUserSopIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [cdf_userSnrMeasure_eq heta hU hN]

/-- Exact $(P, N_0, \eta, \xi)$-invariance of the zero-noise-floor high-SNR SS SOP integral
`\eqref{eq_SOP_approx}`: for all positive $P, N_0, \eta, \zeta_{\text{SU}}, \zeta_{\text{SE}}$,
`highSnrSuboptSopIntegral` equals `highSnrSuboptSopNormalized (zetaSU / zetaSE) ρ M N L`. -/
theorem highSnrSuboptSopIntegral_eq_normalized
    {P N0 eta zetaSU zetaSE ρ : ℝ}
    (hP : 0 < P) (hN0 : 0 < N0) (heta : 0 < eta) (hSU : 0 < zetaSU) (hSE : 0 < zetaSE)
    {M N L : ℕ} :
    highSnrSuboptSopIntegral eta (P * zetaSU / N0) (P * zetaSE / N0) ρ M N L =
      highSnrSuboptSopNormalized (zetaSU / zetaSE) ρ M N L := by
  set snrBarU := P * zetaSU / N0
  set snrBarE := P * zetaSE / N0
  have hU : 0 < snrBarU := by positivity
  have hE : 0 < snrBarE := by positivity
  set c := eta ^ 2 * snrBarE
  have hc : 0 < c := by positivity
  rw [highSnrSuboptSopIntegral_def, highSnrSuboptSopNormalized_def]
  have hcomp := integral_comp_mul_left_Ioi'
    (fun x ↦ suboptUserSnrCdf eta snrBarU M N (ρ * x) * maxEvePdf eta N L snrBarE x) 0 hc
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hcomp
  rw [← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := Set.mem_Ioi.mp hu
  by_cases hρ : 0 ≤ ρ
  · have harg_nn : 0 ≤ ρ * (snrBarE * u) := mul_nonneg hρ (mul_nonneg hE.le hu_pos.le)
    rw [suboptUserSnrCdf_def,
      show ρ * (c * u) = eta ^ 2 * (ρ * (snrBarE * u)) by dsimp only [c]; ring,
      userSnrCdf_scale heta hU N harg_nn,
      show ρ * (snrBarE * u) / snrBarU = ρ * u / (zetaSU / zetaSE) by
        dsimp only [snrBarU, snrBarE]
        field_simp]
    have hpdf := maxEvePdf_scale heta hE N L u
    dsimp only [c] at hpdf ⊢
    linear_combination normUserSnrCdf N (ρ * u / (zetaSU / zetaSE)) ^ M * hpdf
  · have hρ_neg : ρ < 0 := not_le.mp hρ
    have h1 : ¬ (0 : ℝ) ≤ ρ * (c * u) := by
      have : ρ * (c * u) < 0 := mul_neg_of_neg_of_pos hρ_neg (mul_pos hc hu_pos)
      linarith
    have h2 : ¬ (0 : ℝ) ≤ ρ * u / (zetaSU / zetaSE) := by
      have hdiv : 0 < u / (zetaSU / zetaSE) := div_pos hu_pos (div_pos hSU hSE)
      rw [mul_div_assoc]
      exact not_le.mpr (mul_neg_of_neg_of_pos hρ_neg hdiv)
    rw [suboptUserSnrCdf_def, userSnrCdf_def, ite_eq_right h1, normUserSnrCdf_def, ite_eq_right h2]
    have hpdf := maxEvePdf_scale heta hE N L u
    dsimp only [c] at hpdf ⊢
    calc c * ((0 : ℝ) ^ M * maxEvePdf eta N L snrBarE (c * u))
        = (0 : ℝ) ^ M * (c * maxEvePdf eta N L snrBarE (c * u)) := by ring
      _ = (0 : ℝ) ^ M * maxEvePdf 1 N L 1 u := by rw [hpdf]

/-- Exact $(P, N_0, \eta, \xi)$-invariance of the zero-noise-floor high-SNR single-user SOP
integral (`\eqref{eq_SOP_approx}` for $M = 1$). -/
theorem highSnrSingleUserSopIntegral_eq_normalized
    {P N0 eta zetaSU zetaSE ρ : ℝ}
    (hP : 0 < P) (hN0 : 0 < N0) (heta : 0 < eta) (hSU : 0 < zetaSU) (hSE : 0 < zetaSE)
    {N L : ℕ} :
    highSnrSingleUserSopIntegral eta (P * zetaSU / N0) (P * zetaSE / N0) ρ N L =
      highSnrSuboptSopNormalized (zetaSU / zetaSE) ρ 1 N L := by
  have h := highSnrSuboptSopIntegral_eq_normalized hP hN0 heta hSU hSE (M := 1) (N := N) (L := L)
    (ρ := ρ)
  rw [highSnrSuboptSopIntegral_def] at h
  simpa only [suboptUserSnrCdf_def, pow_one, highSnrSingleUserSopIntegral_def] using h

/-- Integrability of `u ↦ normUserSnrCdf N (ρ * u / r)^M * maxEvePdf 1 N L 1 u` on `(0, ∞)`. -/
theorem integrableOn_normCdfPow_mul_maxEvePdf {r ρ : ℝ} {M N L : ℕ}
    (hN : 1 ≤ N) :
    IntegrableOn (fun u : ℝ ↦ normUserSnrCdf N (ρ * u / r) ^ M * maxEvePdf 1 N L 1 u)
      (Set.Ioi 0) volume := by
  refine (integrableOn_Ioi_maxEvePdf zero_lt_one zero_lt_one hN L).mono'
    (((continuous_normUserSnrCdf N).measurable.comp
      ((measurable_const.mul measurable_id).div_const r)).pow_const M |>.mul
      (measurable_maxEvePdf 1 N L 1)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hcdf_nn := normUserSnrCdf_nonneg hN (ρ * u / r)
  have hpdf_nn := maxEvePdf_nonneg zero_lt_one zero_lt_one hN L (Set.mem_Ioi.mp hu).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hcdf_nn M), abs_of_nonneg hpdf_nn]
  exact mul_le_of_le_one_left hpdf_nn (pow_le_one₀ hcdf_nn (normUserSnrCdf_le_one N _))

private lemma integral_Ioi_pos_of_continuousOn_pos {f g : ℝ → ℝ}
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

/-- Strict positivity of the high-SNR saturation floor `highSnrSuboptSopNormalized` for any
positive path-loss ratio $r > 0$, threshold $\rho > 0$, and $M, N, L \ge 1$. -/
theorem highSnrSuboptSopNormalized_pos {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    0 < highSnrSuboptSopNormalized r ρ M N L := by
  rw [highSnrSuboptSopNormalized_def]
  have hint := integrableOn_normCdfPow_mul_maxEvePdf (r := r) (ρ := ρ) (M := M) (L := L) hN
  have hzero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioi 0) volume := integrableOn_zero
  have hzero_eq : (∫ _ : ℝ in Set.Ioi (0 : ℝ), (0 : ℝ)) = 0 := integral_zero _ _
  have hpos :
      (∫ _ : ℝ in Set.Ioi (0 : ℝ), (0 : ℝ)) <
        ∫ u in Set.Ioi (0 : ℝ), normUserSnrCdf N (ρ * u / r) ^ M * maxEvePdf 1 N L 1 u := by
    refine integral_Ioi_pos_of_continuousOn_pos hzero hint
      (fun u hu ↦ mul_nonneg (pow_nonneg (normUserSnrCdf_nonneg hN _) M)
        (maxEvePdf_nonneg zero_lt_one zero_lt_one hN L (Set.mem_Ioi.mp hu).le))
      (fun u hu ↦ ?_) ?_
    · have hu_pos : 0 < u := by linarith [(Set.mem_Ioo.mp hu).1]
      have hcdf_pos : 0 < normUserSnrCdf N (ρ * u / r) :=
        normUserSnrCdf_pos hN (div_pos (mul_pos hρ hu_pos) hr)
      have hpdf_pos : 0 < maxEvePdf 1 N L 1 u :=
        maxEvePdf_pos zero_lt_one zero_lt_one hN hL hu_pos
      exact mul_pos (pow_pos hcdf_pos M) hpdf_pos
    · have hcont_cdf : Continuous (fun u : ℝ ↦ normUserSnrCdf N (ρ * u / r) ^ M) :=
        ((continuous_normUserSnrCdf N).comp
          ((continuous_const.mul continuous_id).div_const r)).pow M
      exact ((hcont_cdf.mul (continuous_maxEvePdf 1 N L 1)).sub continuous_const).continuousOn
  rw [hzero_eq] at hpos
  exact hpos

/-- **High-SNR Saturation Theorem (`\eqref{eq_SOP_approx}`) for Suboptimal Scheduling (`SS`)**:
for fixed noise variance $N_0 > 0$, reflection coefficient $\eta \in (0, 1]$, path losses
$\zeta_{\text{SU}}, \zeta_{\text{SE}} > 0$, threshold $\rho \ge 1$, and $N \ge 1$, as the
transmit power $P \to \infty$, the exact SS SOP `suboptSopIntegral` converges to the
$(P, N_0, \eta)$-invariant high-SNR saturation limit
`highSnrSuboptSopNormalized (zetaSU / zetaSE) ρ M N L`. -/
theorem tendsto_suboptSopIntegral_atTop
    {N0 eta zetaSU zetaSE ρ : ℝ}
    (hN0 : 0 < N0) (heta : 0 < eta) (hSU : 0 < zetaSU) (hSE : 0 < zetaSE) (hρ : 1 ≤ ρ)
    {M N L : ℕ} (hN : 1 ≤ N) :
    Tendsto
      (fun P : ℝ ↦ suboptSopIntegral eta (P * zetaSU / N0) (P * zetaSE / N0) ρ M N L)
      atTop
      (𝓝 (highSnrSuboptSopNormalized (zetaSU / zetaSE) ρ M N L)) := by
  let μ0 : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℝ → ℝ → ℝ := fun P u ↦
    normUserSnrCdf N (ρ * u / (zetaSU / zetaSE) + (ρ - 1) * N0 / (eta ^ 2 * P * zetaSU)) ^ M *
      maxEvePdf 1 N L 1 u
  let f : ℝ → ℝ := fun u ↦ normUserSnrCdf N (ρ * u / (zetaSU / zetaSE)) ^ M * maxEvePdf 1 N L 1 u
  have hF_meas : ∀ᶠ P in atTop, AEStronglyMeasurable (F P) μ0 := by
    refine Eventually.of_forall fun P ↦ ?_
    exact (((continuous_normUserSnrCdf N).measurable.comp
      (((measurable_const.mul measurable_id).div_const _).add_const _)).pow_const M |>.mul
      (measurable_maxEvePdf 1 N L 1)).aestronglyMeasurable
  have h_bound : ∀ᶠ P in atTop, ∀ᵐ u ∂μ0, ‖F P u‖ ≤ maxEvePdf 1 N L 1 u := by
    refine Eventually.of_forall fun P ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hcdf_nn := normUserSnrCdf_nonneg hN
      (ρ * u / (zetaSU / zetaSE) + (ρ - 1) * N0 / (eta ^ 2 * P * zetaSU))
    have hpdf_nn := maxEvePdf_nonneg zero_lt_one zero_lt_one hN L (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hcdf_nn M), abs_of_nonneg hpdf_nn]
    exact mul_le_of_le_one_left hpdf_nn (pow_le_one₀ hcdf_nn (normUserSnrCdf_le_one N _))
  have h_lim : ∀ᵐ u ∂μ0, Tendsto (fun P : ℝ ↦ F P u) atTop (𝓝 (f u)) := by
    refine ae_of_all μ0 fun u ↦ ?_
    have hshift :
        Tendsto (fun P : ℝ ↦ ρ * u / (zetaSU / zetaSE) + (ρ - 1) * N0 / (eta ^ 2 * P * zetaSU))
          atTop (𝓝 (ρ * u / (zetaSU / zetaSE) + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hdiv :
          (fun P : ℝ ↦ (ρ - 1) * N0 / (eta ^ 2 * P * zetaSU)) =
            fun P : ℝ ↦ ((ρ - 1) * N0 / (eta ^ 2 * zetaSU)) * P⁻¹ := by
        funext P
        ring
      rw [hdiv]
      have hlim := tendsto_inv_atTop_zero.const_mul ((ρ - 1) * N0 / (eta ^ 2 * zetaSU))
      rw [mul_zero] at hlim
      exact hlim
    rw [add_zero] at hshift
    exact (((continuous_normUserSnrCdf N).continuousAt.tendsto.comp hshift).pow M).mul
      tendsto_const_nhds
  have hdct := tendsto_integral_filter_of_dominated_convergence (maxEvePdf 1 N L 1)
    hF_meas h_bound (integrableOn_Ioi_maxEvePdf zero_lt_one zero_lt_one hN L) h_lim
  refine hdct.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with P hP
  have hP_pos : 0 < P := Set.mem_Ioi.mp hP
  set snrBarU := P * zetaSU / N0
  set snrBarE := P * zetaSE / N0
  have hU : 0 < snrBarU := by positivity
  have hE : 0 < snrBarE := by positivity
  set c := eta ^ 2 * snrBarE
  have hc : 0 < c := by positivity
  change (∫ u in Set.Ioi (0 : ℝ), F P u) =
    suboptSopIntegral eta snrBarU snrBarE ρ M N L
  rw [suboptSopIntegral_def]
  have hcomp := integral_comp_mul_left_Ioi'
    (fun x ↦ suboptUserSnrCdf eta snrBarU M N (ρ * x + ρ - 1) * maxEvePdf eta N L snrBarE x) 0 hc
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at hcomp
  rw [← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < u := Set.mem_Ioi.mp hu
  have hρ_pos : 0 < ρ := by linarith
  have harg_nn : 0 ≤ ρ * (snrBarE * u) + (ρ - 1) / eta ^ 2 := by
    have h1 : 0 ≤ ρ * (snrBarE * u) := mul_nonneg hρ_pos.le (mul_nonneg hE.le hu_pos.le)
    have h2 : 0 ≤ (ρ - 1) / eta ^ 2 := div_nonneg (sub_nonneg.mpr hρ) (sq_nonneg eta)
    linarith
  have harg_eq : ρ * (c * u) + ρ - 1 = eta ^ 2 * (ρ * (snrBarE * u) + (ρ - 1) / eta ^ 2) := by
    dsimp only [c]
    field_simp
    ring
  have hnorm_eq :
      (ρ * (snrBarE * u) + (ρ - 1) / eta ^ 2) / snrBarU =
        ρ * u / (zetaSU / zetaSE) + (ρ - 1) * N0 / (eta ^ 2 * P * zetaSU) := by
    dsimp only [snrBarU, snrBarE]
    field_simp
  rw [suboptUserSnrCdf_def, harg_eq, userSnrCdf_scale heta hU N harg_nn, hnorm_eq]
  have hpdf := maxEvePdf_scale heta hE N L u
  dsimp only [F, c] at hpdf ⊢
  linear_combination
    -normUserSnrCdf N (ρ * u / (zetaSU / zetaSE) + (ρ - 1) * N0 / (eta ^ 2 * P * zetaSU)) ^ M *
      hpdf

/-- Exact $(P, N_0, \eta, \xi)$-invariance of `highSnrOptSop`: for any positive transmit power
$P > 0$, noise power $N_0 > 0$, reflection amplitude $\eta > 0$, and path losses
$\zeta_{\text{SU}}, \zeta_{\text{SE}} > 0$, `highSnrOptSop` equals
`highSnrSuboptSopNormalized (zetaSU / zetaSE) (sopThreshold Rth) 1 N L ^ M`. -/
theorem highSnrOptSop_eq_normalized
    {P N0 eta zetaSU zetaSE Rth : ℝ}
    (hP : 0 < P) (hN0 : 0 < N0) (heta : 0 < eta) (hSU : 0 < zetaSU) (hSE : 0 < zetaSE)
    {M N L : ℕ} :
    highSnrOptSop eta (P * zetaSU / N0) (P * zetaSE / N0) Rth M N L =
      highSnrSuboptSopNormalized (zetaSU / zetaSE) (sopThreshold Rth) 1 N L ^ M := by
  rw [highSnrOptSop_def,
    highSnrSingleUserSopIntegral_eq_normalized hP hN0 heta hSU hSE (ρ := sopThreshold Rth)]

/-- **High-SNR Saturation Theorem (`\eqref{eq_SOP_approx}`) for Optimal Scheduling (`OS`)**:
as $P \to \infty$, the exact OS SOP `optSop` converges to the strictly positive, $(P, N_0, \eta)$-
invariant high-SNR saturation floor
`highSnrSuboptSopNormalized (zetaSU / zetaSE) (2^Rth) 1 N L ^ M`. -/
theorem tendsto_optSop_atTop
    {N0 eta zetaSU zetaSE Rth : ℝ}
    (hN0 : 0 < N0) (heta : 0 < eta) (hSU : 0 < zetaSU) (hSE : 0 < zetaSE) (hR : 0 ≤ Rth)
    {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    Tendsto
      (fun P : ℝ ↦ optSop eta (P * zetaSU / N0) (P * zetaSE / N0) Rth M N L)
      atTop
      (𝓝 (highSnrSuboptSopNormalized (zetaSU / zetaSE) (sopThreshold Rth) 1 N L ^ M)) := by
  have hrho : 1 ≤ sopThreshold Rth := by
    rw [sopThreshold_def]
    exact Real.one_le_rpow one_le_two hR
  have hsingle := tendsto_suboptSopIntegral_atTop hN0 heta hSU hSE hrho (M := 1) (L := L) hN
  have hsingle' :
      Tendsto
        (fun P : ℝ ↦
          singleUserSopIntegral eta (P * zetaSU / N0) (P * zetaSE / N0) (sopThreshold Rth) N L)
        atTop
        (𝓝 (highSnrSuboptSopNormalized (zetaSU / zetaSE) (sopThreshold Rth) 1 N L)) := by
    refine hsingle.congr fun P ↦ ?_
    rw [suboptSopIntegral_def, singleUserSopIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [suboptUserSnrCdf_def, pow_one]
  refine (hsingle'.pow M).congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with P hP
  have hP_pos : 0 < P := Set.mem_Ioi.mp hP
  exact (opt_sop_eq_singleUser_pow heta (by positivity) (by positivity) hN hL).symm

/-- Direct connection between the $P \to \infty$ saturation limit of `optSop` and `highSnrOptSop`
at any reference power $P_0 > 0$. -/
theorem tendsto_optSop_atTop_eq_highSnrOptSop
    {P0 N0 eta zetaSU zetaSE Rth : ℝ}
    (hP0 : 0 < P0) (hN0 : 0 < N0) (heta : 0 < eta) (hSU : 0 < zetaSU) (hSE : 0 < zetaSE)
    (hR : 0 ≤ Rth) {M N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    Tendsto
      (fun P : ℝ ↦ optSop eta (P * zetaSU / N0) (P * zetaSE / N0) Rth M N L)
      atTop
      (𝓝 (highSnrOptSop eta (P0 * zetaSU / N0) (P0 * zetaSE / N0) Rth M N L)) := by
  rw [highSnrOptSop_eq_normalized hP0 hN0 heta hSU hSE]
  exact tendsto_optSop_atTop hN0 heta hSU hSE hR hN hL

/-! ### 2. Single-User High-SNR Closed Forms (`\eqref{eq_Jplus_approx}`–`\eqref{eq_sop_hsnr_final}`)
and Remarks 1–4 -/

/-- High-SNR single-mode auxiliary parameter
$\Upsilon^{(i,l)} = \frac{p_i}{2 \sigma_{\text{U}}^2} +
\frac{\bar{\Gamma}_{\text{U}}}{\rho \lambda_{\text{E}}^{(l)}}$ (`RIS.tex:773`). -/
def highSnrSingleUpsilon (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) (i : Fin 3) : ℝ :=
  qApproxRate i / (2 * risSigmaU eta N ^ 2) + snrBarU / (ρ * risLambdaEL eta N l snrBarE)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrSingleUpsilon`. -/
theorem highSnrSingleUpsilon_def (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) (i : Fin 3) :
    highSnrSingleUpsilon eta snrBarU snrBarE ρ N l i =
      qApproxRate i / (2 * risSigmaU eta N ^ 2) + snrBarU / (ρ * risLambdaEL eta N l snrBarE) := rfl

/-- Closed-form high-SNR integral term $\mathcal{J}_+^{(i,l)}((\sigma_{\text{U}}^{(i)})^2)$ in
Eq. (33) (`\eqref{eq_Jplus_closed}`). -/
def highSnrJPlusTerm (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) (i : Fin 3) : ℝ :=
  let v := risSigmaU eta N ^ 2 / qApproxRate i
  let ups := highSnrSingleUpsilon eta snrBarU snrBarE ρ N l i
  let lam := risLambdaEL eta N l snrBarE
  let mu := risMuU eta N
  (snrBarU / (2 * ρ * lam * ups)) *
    (Real.exp (-mu ^ 2 / (2 * v)) +
      (mu * Real.sqrt Real.pi / (v * Real.sqrt ups)) *
        Real.exp (-mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups)) *
        gaussianQ (-mu * Real.sqrt 2 / (2 * v * Real.sqrt ups)))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrJPlusTerm`. -/
theorem highSnrJPlusTerm_def (eta snrBarU snrBarE ρ : ℝ) (N l : ℕ) (i : Fin 3) :
    highSnrJPlusTerm eta snrBarU snrBarE ρ N l i =
      let v := risSigmaU eta N ^ 2 / qApproxRate i
      let ups := highSnrSingleUpsilon eta snrBarU snrBarE ρ N l i
      let lam := risLambdaEL eta N l snrBarE
      let mu := risMuU eta N
      (snrBarU / (2 * ρ * lam * ups)) *
        (Real.exp (-mu ^ 2 / (2 * v)) +
          (mu * Real.sqrt Real.pi / (v * Real.sqrt ups)) *
            Real.exp (-mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups)) *
            gaussianQ (-mu * Real.sqrt 2 / (2 * v * Real.sqrt ups))) := rfl

/-- Exact improper integral evaluation Eq. (32) = Eq. (33) (`\eqref{eq_Jplus_approx}` =
`\eqref{eq_Jplus_closed}`, Appendix C) via `integral_Ioi_risTailIntegrand` at $c = 0, x_0 = 0$. -/
theorem highSnrJPlusTerm_eq_integral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE) (hρ : 0 < ρ)
    {N l : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ l) (i : Fin 3) :
    (∫ x in Set.Ioi (0 : ℝ),
      (1 / 2) *
        Real.exp (-((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) ^ 2) /
          (2 * (risSigmaU eta N ^ 2 / qApproxRate i))) *
        ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))) =
      highSnrJPlusTerm eta snrBarU snrBarE ρ N l i := by
  have hv : 0 < risSigmaU eta N ^ 2 / qApproxRate i :=
    div_pos (sq_pos_of_pos (risSigmaU_pos heta hN)) (qApproxRate_pos i)
  have hlam : 0 < risLambdaEL eta N l snrBarE := risLambdaEL_pos heta hE hN hl
  have halpha : 0 < ρ / snrBarU := div_pos hρ hU
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ),
        (1 / 2) *
          Real.exp (-((Real.sqrt (ρ * x / snrBarU) - risMuU eta N) ^ 2) /
            (2 * (risSigmaU eta N ^ 2 / qApproxRate i))) *
          ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE))) =
      ∫ x in Set.Ioi (0 : ℝ),
        risTailIntegrand (ρ / snrBarU) (risSigmaU eta N ^ 2 / qApproxRate i)
          (risLambdaEL eta N l snrBarE) 0 (risMuU eta N) x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [risTailIntegrand_def, zero_add, mul_div_right_comm]
  rw [hcongr, integral_Ioi_risTailIntegrand halpha hv hlam (by positivity)]
  have hpf := risTailIntegral_eq_paper_form (c := 0) (μ := risMuU eta N) (x₀ := 0)
    hU hρ hv hlam
  dsimp only at hpf
  rw [hpf, highSnrJPlusTerm_def, highSnrSingleUpsilon_def]
  simp only [mul_zero, add_zero, Real.sqrt_zero, zero_mul, zero_div, zero_sub]
  have hsig : 0 < risSigmaU eta N := risSigmaU_pos heta hN
  have hq : 0 < qApproxRate i := qApproxRate_pos i
  set v := risSigmaU eta N ^ 2 / qApproxRate i
  set lam := risLambdaEL eta N l snrBarE
  set mu := risMuU eta N
  have hups_eq : 1 / (2 * v) + snrBarU / (ρ * lam) =
      qApproxRate i / (2 * risSigmaU eta N ^ 2) + snrBarU / (ρ * lam) := by
    dsimp only [v]
    field_simp
  set ups := qApproxRate i / (2 * risSigmaU eta N ^ 2) + snrBarU / (ρ * lam)
  have hups : 0 < ups := by positivity
  rw [hups_eq]
  congr 1
  congr 1
  · congr 1
    ring
  · have hqarg : Real.sqrt (2 * ups) * -(mu / (2 * v * ups)) =
        -mu * Real.sqrt 2 / (2 * v * Real.sqrt ups) := by
      have h2ups : Real.sqrt (2 * ups) = Real.sqrt 2 * Real.sqrt ups :=
        Real.sqrt_mul zero_le_two ups
      have hsups : Real.sqrt ups ≠ 0 := (Real.sqrt_pos.mpr hups).ne'
      rw [h2ups]
      field_simp
      rw [Real.sq_sqrt hups.le]
      ring
    rw [hqarg]
    congr 1
    congr 1
    · have hsups : Real.sqrt ups ≠ 0 := (Real.sqrt_pos.mpr hups).ne'
      field_simp
    · congr 1
      ring

/-- Pre-substitution large-$N$ single-user high-SNR SOP expression in Eq. (34)
(`\eqref{eq_sop_hsnr2}`). -/
def highSnrSingleUserApprox2 (eta snrBarU snrBarE ρ : ℝ) (L N : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (l + 1) * (L.choose l : ℝ) *
    ∑ i : Fin 3,
      let v := risSigmaU eta N ^ 2 / qApproxRate i
      let ups := highSnrSingleUpsilon eta snrBarU snrBarE ρ N l i
      let lam := risLambdaEL eta N l snrBarE
      let mu := risMuU eta N
      (qApproxWeight i * snrBarU * mu * Real.sqrt Real.pi /
        (2 * ρ * lam * v * ups * Real.sqrt ups)) *
        Real.exp (-mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrSingleUserApprox2`. -/
theorem highSnrSingleUserApprox2_def (eta snrBarU snrBarE ρ : ℝ) (L N : ℕ) :
    highSnrSingleUserApprox2 eta snrBarU snrBarE ρ L N =
      ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (l + 1) * (L.choose l : ℝ) *
        ∑ i : Fin 3,
          let v := risSigmaU eta N ^ 2 / qApproxRate i
          let ups := highSnrSingleUpsilon eta snrBarU snrBarE ρ N l i
          let lam := risLambdaEL eta N l snrBarE
          let mu := risMuU eta N
          (qApproxWeight i * snrBarU * mu * Real.sqrt Real.pi /
            (2 * ρ * lam * v * ups * Real.sqrt ups)) *
            Real.exp (-mu ^ 2 * snrBarU / (2 * v * ρ * lam * ups)) := rfl

/-- Parameter-explicit multi-eavesdropper high-SNR single-user SOP expression in Eq. (35)
(`\eqref{eq_sop_hsnr3}`), after exact algebraic cancellation of $\eta$, $P$, and $N_0$. -/
def highSnrSingleUserApprox3 (pathLossRatio ρ : ℝ) (L N : ℕ) : ℝ :=
  let a0 := (16 - Real.pi ^ 2) / 16
  ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (l + 1) * (L.choose l : ℝ) *
    ∑ i : Fin 3,
      let rli := (l : ℝ) * pathLossRatio / qApproxRate i
      Real.exp (-(N : ℝ) * Real.pi ^ 2 /
        (16 * (ρ / ((l : ℝ) * pathLossRatio) + 2 / qApproxRate i * a0))) *
        (qApproxWeight i * a0 * Real.pi * Real.sqrt (2 * Real.pi * ρ * N * qApproxRate i) /
          ((ρ / rli + 2 * a0) *
            Real.sqrt ((16 - Real.pi ^ 2) * (ρ + 2 * rli * a0))))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrSingleUserApprox3`. -/
theorem highSnrSingleUserApprox3_def (pathLossRatio ρ : ℝ) (L N : ℕ) :
    highSnrSingleUserApprox3 pathLossRatio ρ L N =
      let a0 := (16 - Real.pi ^ 2) / 16
      ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (l + 1) * (L.choose l : ℝ) *
        ∑ i : Fin 3,
          let rli := (l : ℝ) * pathLossRatio / qApproxRate i
          Real.exp (-(N : ℝ) * Real.pi ^ 2 /
            (16 * (ρ / ((l : ℝ) * pathLossRatio) + 2 / qApproxRate i * a0))) *
            (qApproxWeight i * a0 * Real.pi * Real.sqrt (2 * Real.pi * ρ * N * qApproxRate i) /
              ((ρ / rli + 2 * a0) *
                Real.sqrt ((16 - Real.pi ^ 2) * (ρ + 2 * rli * a0)))) := rfl

/-- **Exact Algebraic Cancellation (Eq. (34) `\eqref{eq_sop_hsnr2}` = Eq. (35)
`\eqref{eq_sop_hsnr3}`)**: substituting $\bar{\Gamma}_{\text{U}} = P \zeta_{\text{SU}} / N_0$,
$\lambda_{\text{E}}^{(l)} = \eta^2 N \bar{\Gamma}_{\text{E}} / l$, $\mu_{\text{U}} = \eta N \pi /
4$, and $\sigma_{\text{U}} = \eta \sqrt{N(16-\pi^2)/16}$ into `highSnrSingleUserApprox2` cancels
$P$, $N_0$, and $\eta$ identically to produce `highSnrSingleUserApprox3`. -/
theorem highSnrSingleUserApprox2_eq_approx3
    {P N0 eta zetaSU zetaSE ρ : ℝ}
    (hP : 0 < P) (hN0 : 0 < N0) (heta : 0 < eta) (hSU : 0 < zetaSU) (hSE : 0 < zetaSE)
    (hρ : 0 < ρ) {N : ℕ} (hN : 1 ≤ N) (L : ℕ) :
    highSnrSingleUserApprox2 eta (P * zetaSU / N0) (P * zetaSE / N0) ρ L N =
      highSnrSingleUserApprox3 (zetaSU / zetaSE) ρ L N := by
  rw [highSnrSingleUserApprox2_def, highSnrSingleUserApprox3_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  generalize hp_def : qApproxRate i = pi
  have hp_pos : 0 < pi := hp_def ▸ qApproxRate_pos i
  have hp_ne : pi ≠ 0 := hp_pos.ne'
  set r := zetaSU / zetaSE
  set a0 := (16 - Real.pi ^ 2) / 16
  have hr : 0 < r := div_pos hSU hSE
  have ha0 : 0 < a0 := div_pos sixteen_sub_pi_sq_pos' (by norm_num)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl.1
  set rli := (l : ℝ) * r / pi
  have hrli : 0 < rli := by positivity
  have hr_eq : (l : ℝ) * (zetaSU / zetaSE) = rli * pi := by
    dsimp only [rli, r]
    field_simp
  have hsig_sq : risSigmaU eta N ^ 2 = eta ^ 2 * (N : ℝ) * a0 := by
    rw [risSigmaU_def, mul_pow, Real.sq_sqrt (by positivity [sixteen_sub_pi_sq_pos'])]
    dsimp only [a0]
    ring
  have hv_eq : risSigmaU eta N ^ 2 / pi = eta ^ 2 * (N : ℝ) * a0 / pi := by
    rw [hsig_sq]
  have hlam_eq : risLambdaEL eta N l (P * zetaSE / N0) =
      eta ^ 2 * (N : ℝ) * (P * zetaSE / N0) / l := by
    rw [risLambdaEL_def, risLambdaE_def]
  have hups_eq :
      highSnrSingleUpsilon eta (P * zetaSU / N0) (P * zetaSE / N0) ρ N l i =
        pi * (ρ + 2 * rli * a0) / (2 * eta ^ 2 * (N : ℝ) * ρ * a0) := by
    rw [highSnrSingleUpsilon_def, hp_def, hsig_sq, hlam_eq]
    have h1 : pi / (2 * (eta ^ 2 * (N : ℝ) * a0)) =
        (pi * ρ) / (2 * eta ^ 2 * (N : ℝ) * ρ * a0) := by
      field_simp
    have h2 : (P * zetaSU / N0) / (ρ * (eta ^ 2 * (N : ℝ) * (P * zetaSE / N0) / l)) =
        (2 * pi * rli * a0) / (2 * eta ^ 2 * (N : ℝ) * ρ * a0) := by
      calc (P * zetaSU / N0) / (ρ * (eta ^ 2 * (N : ℝ) * (P * zetaSE / N0) / l))
          = ((l : ℝ) * (zetaSU / zetaSE)) / (eta ^ 2 * (N : ℝ) * ρ) := by field_simp
        _ = (rli * pi) / (eta ^ 2 * (N : ℝ) * ρ) := by rw [hr_eq]
        _ = (2 * pi * rli * a0) / (2 * eta ^ 2 * (N : ℝ) * ρ * a0) := by field_simp
    rw [h1, h2, ← add_div]
    congr 1
    ring
  have hhexp :
      -risMuU eta N ^ 2 * (P * zetaSU / N0) /
          (2 * (risSigmaU eta N ^ 2 / pi) * ρ *
            risLambdaEL eta N l (P * zetaSE / N0) *
            highSnrSingleUpsilon eta (P * zetaSU / N0) (P * zetaSE / N0) ρ N l i) =
        -(N : ℝ) * Real.pi ^ 2 /
          (16 * (ρ / ((l : ℝ) * r) + 2 / pi * a0)) := by
    rw [risMuU_def, hv_eq, hlam_eq, hups_eq]
    have hden1 : ρ / ((l : ℝ) * r) + 2 / pi * a0 ≠ 0 := by positivity
    have hden2 : ρ + 2 * rli * a0 ≠ 0 := by positivity
    have hden3 : ρ / rli + 2 * a0 ≠ 0 := by positivity
    have hlr_ne : (l : ℝ) * (zetaSU / zetaSE) ≠ 0 := by positivity
    calc -(eta * (N : ℝ) * Real.pi / 4) ^ 2 * (P * zetaSU / N0) /
          (2 * (eta ^ 2 * (N : ℝ) * a0 / pi) * ρ *
            (eta ^ 2 * (N : ℝ) * (P * zetaSE / N0) / l) *
            (pi * (ρ + 2 * rli * a0) / (2 * eta ^ 2 * (N : ℝ) * ρ * a0)))
        = -(N : ℝ) * Real.pi ^ 2 * ((l : ℝ) * (zetaSU / zetaSE)) /
            (16 * (ρ + 2 * rli * a0)) := by
          field_simp
          ring
      _ = -(N : ℝ) * Real.pi ^ 2 * (rli * pi) / (16 * (ρ + 2 * rli * a0)) := by
          rw [hr_eq]
      _ = -(N : ℝ) * Real.pi ^ 2 / (16 * (ρ / (rli * pi) + 2 / pi * a0)) := by
          field_simp
      _ = -(N : ℝ) * Real.pi ^ 2 / (16 * (ρ / ((l : ℝ) * r) + 2 / pi * a0)) := by
          rw [← hr_eq]
  dsimp only
  rw [hhexp, mul_comm (Real.exp _)]
  congr 1
  have hsqrt_ups :
      Real.sqrt (pi * (ρ + 2 * rli * a0) / (2 * eta ^ 2 * (N : ℝ) * ρ * a0)) =
        Real.sqrt pi * Real.sqrt (ρ + 2 * rli * a0) / (eta * Real.sqrt (2 * (N : ℝ) * ρ * a0)) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hp_pos.le,
      show 2 * eta ^ 2 * (N : ℝ) * ρ * a0 = eta ^ 2 * (2 * (N : ℝ) * ρ * a0) by ring,
      Real.sqrt_mul (sq_nonneg eta), Real.sqrt_sq heta.le]
  have hsqrt_16 :
      Real.sqrt ((16 - Real.pi ^ 2) * (ρ + 2 * rli * a0)) =
        4 * Real.sqrt a0 * Real.sqrt (ρ + 2 * rli * a0) := by
    rw [show (16 - Real.pi ^ 2) * (ρ + 2 * rli * a0) =
        (4 ^ 2 * a0) * (ρ + 2 * rli * a0) by dsimp only [a0]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsqrt_num :
      Real.sqrt (2 * Real.pi * ρ * (N : ℝ) * pi) =
        Real.sqrt (2 * (N : ℝ) * ρ) * Real.sqrt Real.pi * Real.sqrt pi := by
    rw [show 2 * Real.pi * ρ * (N : ℝ) * pi =
        (2 * (N : ℝ) * ρ) * Real.pi * pi by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hsqrt_den :
      Real.sqrt (2 * (N : ℝ) * ρ * a0) = Real.sqrt (2 * (N : ℝ) * ρ) * Real.sqrt a0 :=
    Real.sqrt_mul (by positivity) a0
  rw [hv_eq, hlam_eq, hups_eq, hsqrt_ups, hsqrt_16, hsqrt_num, hsqrt_den, risMuU_def]
  have hs1 : Real.sqrt (ρ + 2 * rli * a0) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : Real.sqrt (2 * (N : ℝ) * ρ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs3 : Real.sqrt a0 ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
  have hs4 : Real.sqrt pi ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  have hs5 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi_c_sq : Real.pi = Real.sqrt Real.pi ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
  have ha0_sq : a0 = Real.sqrt a0 ^ 2 := (Real.sq_sqrt ha0.le).symm
  have hp_sq : pi = Real.sqrt pi ^ 2 := (Real.sq_sqrt hp_pos.le).symm
  have hden_pos : ρ / rli + 2 * a0 ≠ 0 := by positivity
  calc qApproxWeight i * (P * zetaSU / N0) * (eta * (N : ℝ) * Real.pi / 4) * Real.sqrt Real.pi /
        (2 * ρ * (eta ^ 2 * (N : ℝ) * (P * zetaSE / N0) / l) * (eta ^ 2 * (N : ℝ) * a0 / pi) *
          (pi * (ρ + 2 * rli * a0) / (2 * eta ^ 2 * (N : ℝ) * ρ * a0)) *
          (Real.sqrt pi * Real.sqrt (ρ + 2 * rli * a0) /
            (eta * (Real.sqrt (2 * (N : ℝ) * ρ) * Real.sqrt a0))))
      = qApproxWeight i * Real.pi * Real.sqrt Real.pi * ((l : ℝ) * (zetaSU / zetaSE)) *
          Real.sqrt (2 * (N : ℝ) * ρ) * Real.sqrt a0 /
          (4 * (ρ + 2 * rli * a0) * Real.sqrt pi * Real.sqrt (ρ + 2 * rli * a0)) := by
        field_simp
    _ = qApproxWeight i * Real.pi * Real.sqrt Real.pi * (rli * pi) *
          Real.sqrt (2 * (N : ℝ) * ρ) * Real.sqrt a0 /
          (4 * (ρ + 2 * rli * a0) * Real.sqrt pi * Real.sqrt (ρ + 2 * rli * a0)) := by
        rw [hr_eq]
    _ = qApproxWeight i * a0 * Real.pi *
          (Real.sqrt (2 * (N : ℝ) * ρ) * Real.sqrt Real.pi * Real.sqrt pi) /
          ((ρ / rli + 2 * a0) * (4 * Real.sqrt a0 * Real.sqrt (ρ + 2 * rli * a0))) := by
        generalize hspic : Real.sqrt Real.pi = spic at hs5 hpi_c_sq ⊢
        generalize hsa0 : Real.sqrt a0 = sa0 at hs3 ha0_sq ⊢
        generalize hspi : Real.sqrt pi = spi at hs4 hp_sq ⊢
        rw [hpi_c_sq, ha0_sq, hp_sq]
        field_simp

/-- Closed-form high-SNR single-user SOP expression in Eq. (36) (`\eqref{eq_sop_hsnr_final}`),
retaining the dominant $l = 1$ term of `\eqref{eq_sop_hsnr3}` multiplied by $L$. -/
def highSnrSingleUserClosedForm (pathLossRatio ρ : ℝ) (L N : ℕ) : ℝ :=
  let a0 := (16 - Real.pi ^ 2) / 16
  (L : ℝ) * ∑ i : Fin 3,
    Real.exp (-(N : ℝ) * Real.pi ^ 2 /
      (16 * (ρ / pathLossRatio + 2 / qApproxRate i * a0))) *
      (qApproxWeight i * a0 * Real.pi * Real.sqrt (2 * Real.pi * ρ * N * qApproxRate i) /
        ((ρ / (pathLossRatio / qApproxRate i) + 2 * a0) *
          Real.sqrt ((16 - Real.pi ^ 2) * (ρ + 2 * (pathLossRatio / qApproxRate i) * a0))))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrSingleUserClosedForm`. -/
theorem highSnrSingleUserClosedForm_def (pathLossRatio ρ : ℝ) (L N : ℕ) :
    highSnrSingleUserClosedForm pathLossRatio ρ L N =
      let a0 := (16 - Real.pi ^ 2) / 16
      (L : ℝ) * ∑ i : Fin 3,
        Real.exp (-(N : ℝ) * Real.pi ^ 2 /
          (16 * (ρ / pathLossRatio + 2 / qApproxRate i * a0))) *
          (qApproxWeight i * a0 * Real.pi * Real.sqrt (2 * Real.pi * ρ * N * qApproxRate i) /
            ((ρ / (pathLossRatio / qApproxRate i) + 2 * a0) *
              Real.sqrt ((16 - Real.pi ^ 2) *
                (ρ + 2 * (pathLossRatio / qApproxRate i) * a0)))) := rfl

/-- Per-mode exponential decay rate $\beta_i = \frac{\pi^2 (\zeta_{\text{SU}} / \zeta_{\text{SE}})}
{16 \left(\rho + \frac{2 \zeta_{\text{SU}}}{p_i \zeta_{\text{SE}}} \frac{16 - \pi^2}{16}\right)}$
in **Remark 3** (`RIS.tex:855`). -/
def highSnrSingleBeta (pathLossRatio ρ : ℝ) (i : Fin 3) : ℝ :=
  Real.pi ^ 2 * pathLossRatio /
    (16 * (ρ + 2 * pathLossRatio / qApproxRate i * ((16 - Real.pi ^ 2) / 16)))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».highSnrSingleBeta`. -/
theorem highSnrSingleBeta_def (pathLossRatio ρ : ℝ) (i : Fin 3) :
    highSnrSingleBeta pathLossRatio ρ i =
      Real.pi ^ 2 * pathLossRatio /
        (16 * (ρ + 2 * pathLossRatio / qApproxRate i * ((16 - Real.pi ^ 2) / 16))) := rfl

/-- **Remark 3** positivity: $\beta_i > 0$ for every mode $i \in \{1, 2, 3\}$ whenever
$\zeta_{\text{SU}} / \zeta_{\text{SE}} > 0$ and $\rho > 0$. -/
theorem highSnrSingleBeta_pos {pathLossRatio ρ : ℝ} (hr : 0 < pathLossRatio) (hρ : 0 < ρ)
    (i : Fin 3) : 0 < highSnrSingleBeta pathLossRatio ρ i := by
  rw [highSnrSingleBeta_def]
  have hp : 0 < qApproxRate i := qApproxRate_pos i
  have ha0 : 0 < (16 - Real.pi ^ 2) / 16 := div_pos sixteen_sub_pi_sq_pos' (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Positivity of `highSnrSingleUserClosedForm` for any $r > 0, \rho > 0, L \ge 1, N \ge 1$. -/
theorem highSnrSingleUserClosedForm_pos {pathLossRatio ρ : ℝ} (hr : 0 < pathLossRatio)
    (hρ : 0 < ρ) {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) :
    0 < highSnrSingleUserClosedForm pathLossRatio ρ L N := by
  rw [highSnrSingleUserClosedForm_def]
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine mul_pos hL_pos (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
  have hw : 0 < qApproxWeight i := qApproxWeight_pos i
  have hp : 0 < qApproxRate i := qApproxRate_pos i
  have ha0 : 0 < (16 - Real.pi ^ 2) / 16 := div_pos sixteen_sub_pi_sq_pos' (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have h16 : 0 < 16 - Real.pi ^ 2 := sixteen_sub_pi_sq_pos'
  positivity

/-- **Remark 2** (`RIS.tex:853–854`): `highSnrSingleUserClosedForm` scales linearly with the
number of eavesdroppers $L$. -/
theorem highSnrSingleUserClosedForm_linear_L (pathLossRatio ρ : ℝ) (k L N : ℕ) :
    highSnrSingleUserClosedForm pathLossRatio ρ (k * L) N =
      (k : ℝ) * highSnrSingleUserClosedForm pathLossRatio ρ L N := by
  rw [highSnrSingleUserClosedForm_def, highSnrSingleUserClosedForm_def, Nat.cast_mul, mul_assoc]

/-- Decomposition of `highSnrSingleUserClosedForm` into $\sum_{i=1}^3 c_i \sqrt{N} \exp(-\beta_i N)$
with $\beta_i = \mathrm{highSnrSingleBeta}\;r\;\rho\;i > 0$ (**Remark 3**, `RIS.tex:855`). -/
theorem highSnrSingleUserClosedForm_eq_exp_sum {pathLossRatio ρ : ℝ}
    (hr : 0 < pathLossRatio) (hρ : 0 < ρ) (L N : ℕ) :
    highSnrSingleUserClosedForm pathLossRatio ρ L N =
      (L : ℝ) * ∑ i : Fin 3,
        (qApproxWeight i * ((16 - Real.pi ^ 2) / 16) * Real.pi *
          Real.sqrt (2 * Real.pi * ρ * qApproxRate i) /
          ((ρ / (pathLossRatio / qApproxRate i) + 2 * ((16 - Real.pi ^ 2) / 16)) *
            Real.sqrt ((16 - Real.pi ^ 2) *
              (ρ + 2 * (pathLossRatio / qApproxRate i) * ((16 - Real.pi ^ 2) / 16))))) *
        (Real.sqrt N * Real.exp (-highSnrSingleBeta pathLossRatio ρ i * N)) := by
  rw [highSnrSingleUserClosedForm_def]
  refine congrArg ((L : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hp_pos : 0 < qApproxRate i := qApproxRate_pos i
  have hp : qApproxRate i ≠ 0 := hp_pos.ne'
  have hexp :
      -(N : ℝ) * Real.pi ^ 2 /
          (16 * (ρ / pathLossRatio + 2 / qApproxRate i * ((16 - Real.pi ^ 2) / 16))) =
        -highSnrSingleBeta pathLossRatio ρ i * N := by
    rw [highSnrSingleBeta_def]
    field_simp
  have hsqrt :
      Real.sqrt (2 * Real.pi * ρ * (N : ℝ) * qApproxRate i) =
        Real.sqrt (2 * Real.pi * ρ * qApproxRate i) * Real.sqrt N := by
    rw [show 2 * Real.pi * ρ * (N : ℝ) * qApproxRate i =
        (2 * Real.pi * ρ * qApproxRate i) * (N : ℝ) by ring,
      Real.sqrt_mul (by positivity)]
  rw [hexp, hsqrt]
  ring

private lemma tendsto_sqrt_nat_mul_exp_neg {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦ Real.sqrt N * Real.exp (-β * N)) atTop (𝓝 0) := by
  have h_real : Tendsto (fun x : ℝ ↦ Real.sqrt x * Real.exp (-β * x)) atTop (𝓝 0) := by
    have hexp_eq :
        (fun x : ℝ ↦ Real.sqrt x * Real.exp (-β * x)) =
          fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) * Real.exp (-β * x) := by
      funext x
      rw [Real.sqrt_eq_rpow]
    rw [hexp_eq]
    exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 : ℝ) / 2) β hβ
  exact h_real.comp tendsto_natCast_atTop_atTop

/-- **Remark 3** (`RIS.tex:855–859`): as the number of RIS elements $N \to \infty$,
`highSnrSingleUserClosedForm` decays exponentially to `0`. -/
theorem tendsto_highSnrSingleUserClosedForm_atTop {pathLossRatio ρ : ℝ}
    (hr : 0 < pathLossRatio) (hρ : 0 < ρ) (L : ℕ) :
    Tendsto (fun N : ℕ ↦ highSnrSingleUserClosedForm pathLossRatio ρ L N) atTop (𝓝 0) := by
  have hfun :
      (fun N : ℕ ↦ highSnrSingleUserClosedForm pathLossRatio ρ L N) =
        fun N : ℕ ↦ (L : ℝ) * ∑ i : Fin 3,
          (qApproxWeight i * ((16 - Real.pi ^ 2) / 16) * Real.pi *
            Real.sqrt (2 * Real.pi * ρ * qApproxRate i) /
            ((ρ / (pathLossRatio / qApproxRate i) + 2 * ((16 - Real.pi ^ 2) / 16)) *
              Real.sqrt ((16 - Real.pi ^ 2) *
                (ρ + 2 * (pathLossRatio / qApproxRate i) * ((16 - Real.pi ^ 2) / 16))))) *
          (Real.sqrt N * Real.exp (-highSnrSingleBeta pathLossRatio ρ i * N)) :=
    funext (highSnrSingleUserClosedForm_eq_exp_sum hr hρ L)
  rw [hfun, ← mul_zero (L : ℝ)]
  refine tendsto_const_nhds.mul ?_
  simp_rw [Fin.sum_univ_three]
  rw [← add_zero (0 : ℝ), ← add_zero (0 + 0 : ℝ)]
  refine (Tendsto.add (Tendsto.add ?_ ?_) ?_) <;>
    simpa only [mul_zero] using
      (tendsto_sqrt_nat_mul_exp_neg (highSnrSingleBeta_pos hr hρ _)).const_mul _

/-- **Remark 4** (`RIS.tex:868–873`, exact integral): `highSnrSuboptSopNormalized` is strictly
decreasing (`StrictAntiOn` on $(0, \infty)$) as a function of the path-loss ratio
$r = \zeta_{\text{SU}} / \zeta_{\text{SE}} =
\left(\frac{\cos\gamma^{(\text{inc})} + \cos\gamma_{\text{U}}^{(\text{ref})}}
{\cos\gamma^{(\text{inc})} + \cos\gamma_{\text{E}}^{(\text{ref})}}\right)^2
\frac{d_{\text{RE}}^2}{d_{\text{RU}}^2}$ for all $M, N, L \ge 1$ and $\rho > 0$. -/
theorem highSnrSuboptSopNormalized_strictAnti_pathLossRatio {ρ : ℝ} (hρ : 0 < ρ)
    {M N L : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hL : 1 ≤ L) :
    StrictAntiOn (fun r : ℝ ↦ highSnrSuboptSopNormalized r ρ M N L) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁_pos : 0 < r₁ := Set.mem_Ioi.mp hr₁
  have hr₂_pos : 0 < r₂ := Set.mem_Ioi.mp hr₂
  dsimp only
  rw [highSnrSuboptSopNormalized_def, highSnrSuboptSopNormalized_def]
  have hint1 := integrableOn_normCdfPow_mul_maxEvePdf (r := r₁) (ρ := ρ) (M := M) (L := L) hN
  have hint2 := integrableOn_normCdfPow_mul_maxEvePdf (r := r₂) (ρ := ρ) (M := M) (L := L) hN
  refine integral_Ioi_pos_of_continuousOn_pos hint2 hint1 (fun u hu ↦ ?_) (fun u hu ↦ ?_) ?_
  · have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have harg : ρ * u / r₂ < ρ * u / r₁ := div_lt_div_of_pos_left (mul_pos hρ hu_pos) hr₁_pos hlt
    have hcdf_lt : normUserSnrCdf N (ρ * u / r₂) < normUserSnrCdf N (ρ * u / r₁) :=
      strictMonoOn_normUserSnrCdf hN (Set.mem_Ici.mpr (by positivity))
        (Set.mem_Ici.mpr (by positivity)) harg
    have hpow : normUserSnrCdf N (ρ * u / r₂) ^ M ≤ normUserSnrCdf N (ρ * u / r₁) ^ M :=
      pow_le_pow_left₀ (normUserSnrCdf_nonneg hN _) hcdf_lt.le M
    exact mul_le_mul_of_nonneg_right hpow
      (maxEvePdf_nonneg zero_lt_one zero_lt_one hN L hu_pos.le)
  · have hu_pos : 0 < u := by linarith [(Set.mem_Ioo.mp hu).1]
    have harg : ρ * u / r₂ < ρ * u / r₁ := div_lt_div_of_pos_left (mul_pos hρ hu_pos) hr₁_pos hlt
    have hcdf_lt : normUserSnrCdf N (ρ * u / r₂) < normUserSnrCdf N (ρ * u / r₁) :=
      strictMonoOn_normUserSnrCdf hN (Set.mem_Ici.mpr (by positivity))
        (Set.mem_Ici.mpr (by positivity)) harg
    have hpow : normUserSnrCdf N (ρ * u / r₂) ^ M < normUserSnrCdf N (ρ * u / r₁) ^ M :=
      pow_lt_pow_left₀ hcdf_lt (normUserSnrCdf_nonneg hN _) (by omega)
    exact mul_lt_mul_of_pos_right hpow (maxEvePdf_pos zero_lt_one zero_lt_one hN hL hu_pos)
  · have hcont1 : Continuous (fun u : ℝ ↦ normUserSnrCdf N (ρ * u / r₁) ^ M) :=
      ((continuous_normUserSnrCdf N).comp
        ((continuous_const.mul continuous_id).div_const r₁)).pow M
    have hcont2 : Continuous (fun u : ℝ ↦ normUserSnrCdf N (ρ * u / r₂) ^ M) :=
      ((continuous_normUserSnrCdf N).comp
        ((continuous_const.mul continuous_id).div_const r₂)).pow M
    have hpdf := continuous_maxEvePdf 1 N L 1
    exact ((hcont1.mul hpdf).sub (hcont2.mul hpdf)).continuousOn

/-- Geometric path-loss ratio formula (**Remark 4**, `RIS.tex:869–872`) linking
`RisPlanarGeometry.zetaSU_div_zetaSE_eq` to `highSnrSuboptSopNormalized`. -/
theorem highSnrSuboptSopNormalized_planarGeometry (g : RisPlanarGeometry) (ρ : ℝ) (M N L : ℕ) :
    highSnrSuboptSopNormalized (g.zetaSU / g.zetaSE) ρ M N L =
      highSnrSuboptSopNormalized
        (((g.cosInc + g.cosRefU) / (g.cosInc + g.cosRefE)) ^ 2 *
          (g.distRE ^ 2 / g.distRU ^ 2)) ρ M N L := by
  rw [g.zetaSU_div_zetaSE_eq]

end Papers.arxiv_2403_02963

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

public import Papers.arxiv_2405_09336.OperationalDiversityOrder
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import PaperLib.Probability.Distributions.MarcumQ
public import PaperLib.Probability.MarcumQ.Basic
import TauCeti.Probability.Density
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Operational Diversity Order in Line-of-Sight (Rician) Fading Channels

Formalization of Section IV-A (Rician fading channel, Eq. (12), and Remarks (i)–(iii)) from
Fernández, Bailón-Martínez, Galeote-Cazorla, and López-Martínez,
*Analytical Characterization of the Operational Diversity Order in Fading Channels*
(`arXiv:2405.09336v3`), expressed via the canonical `TauCeti` modified Bessel function
`Real.besselI`, the canonical `PaperLib` generalized Marcum $Q$-function
`ProbabilityTheory.marcumQ`, and the noncentral $\chi^2$ law
`TauCeti.Probability.noncentralChiSquaredMeasure`.

## Main declarations

- `Papers.arxiv_2405_09336.marcumQ_one_eq_marcumQ1`,
  `Papers.arxiv_2405_09336.one_sub_marcumQ_one_eq_integral`: equivalence between
  `ProbabilityTheory.marcumQ 1` and `ProbabilityTheory.marcumQ1` and complementary Bessel integral
  representation of $1 - Q_1(a; b)$.
- `Papers.arxiv_2405_09336.ricianPDF`, `Papers.arxiv_2405_09336.ricianCDF`,
  `Papers.arxiv_2405_09336.ricianODO`,
  `Papers.arxiv_2405_09336.operationalDiversityOrder_rician_eq`,
  `Papers.arxiv_2405_09336.ricianCDF_eq_cdf_noncentralChiSquared`,
  `Papers.arxiv_2405_09336.ricianCDF_eq_fadingCDF`,
  `Papers.arxiv_2405_09336.hasDerivAt_ricianCDF`,
  `Papers.arxiv_2405_09336.rpow_ten_linearApprox_rician_eq`: Rician fading PDF, CDF, closed-form
  operational diversity order (Eq. (12)), canonical noncentral $\chi^2_2(2 K)$ CDF identity,
  integral CDF representation, derivative, and Lemma 1 local outage probability approximation.
- `Papers.arxiv_2405_09336.ricianPDF_zero`, `Papers.arxiv_2405_09336.ricianCDF_zero`,
  `Papers.arxiv_2405_09336.ricianODO_zero`: reduction of Rician fading at $K = 0$ to single
  Rayleigh fading.
- `Papers.arxiv_2405_09336.tendsto_ricianODO_atTop`,
  `Papers.arxiv_2405_09336.eventually_one_lt_ricianODO_atTop`,
  `Papers.arxiv_2405_09336.exists_one_lt_ricianODO`,
  `Papers.arxiv_2405_09336.strictAntiOn_ricianPDF`,
  `Papers.arxiv_2405_09336.ricianODO_lt_one`,
  `Papers.arxiv_2405_09336.eventually_ricianODO_lt_one_atTop`,
  `Papers.arxiv_2405_09336.strictMonoOn_ricianODO`: Section IV-A Remarks (i)–(iii) on asymptotic
  convergence $\delta_{\mathrm{Rice}} \to 1$, super-unitary ODO ($\delta_{\mathrm{Rice}} > 1$)
  under dominant LoS ($K > 1$), and full-range ($0 \le K \le 1$) strict monotonicity in
  $\Omega_0 > 0$ and finite-SNR sub-unitary bound ($\delta_{\mathrm{Rice}} < 1$).

## Source correspondence

- Section IV-A, Eq. (12) and Remarks (i)–(iii):
  `Papers.arxiv_2405_09336.marcumQ_one_eq_marcumQ1`,
  `Papers.arxiv_2405_09336.one_sub_marcumQ_one_eq_integral`,
  `Papers.arxiv_2405_09336.ricianPDF`, `Papers.arxiv_2405_09336.ricianCDF`,
  `Papers.arxiv_2405_09336.ricianODO`,
  `Papers.arxiv_2405_09336.operationalDiversityOrder_rician_eq`,
  `Papers.arxiv_2405_09336.ricianCDF_eq_cdf_noncentralChiSquared`,
  `Papers.arxiv_2405_09336.ricianCDF_eq_fadingCDF`,
  `Papers.arxiv_2405_09336.hasDerivAt_ricianCDF`,
  `Papers.arxiv_2405_09336.rpow_ten_linearApprox_rician_eq`,
  `Papers.arxiv_2405_09336.tendsto_ricianODO_atTop`,
  `Papers.arxiv_2405_09336.eventually_one_lt_ricianODO_atTop`,
  `Papers.arxiv_2405_09336.exists_one_lt_ricianODO`,
  `Papers.arxiv_2405_09336.strictAntiOn_ricianPDF`,
  `Papers.arxiv_2405_09336.ricianODO_lt_one`,
  `Papers.arxiv_2405_09336.eventually_ricianODO_lt_one_atTop`,
  `Papers.arxiv_2405_09336.strictMonoOn_ricianODO`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_09336

open MeasureTheory Filter Topology PaperLib
open scoped NNReal Nat

/-! ### Canonical First-Order Marcum $Q$-Function Helpers -/

/-- Equivalence between `ProbabilityTheory.marcumQ 1` and `ProbabilityTheory.marcumQ1`. -/
theorem marcumQ_one_eq_marcumQ1 (a b : ℝ) :
    ProbabilityTheory.marcumQ 1 a b = ProbabilityTheory.marcumQ1 a b := by
  rw [ProbabilityTheory.marcumQ_def, ProbabilityTheory.marcumQ1_def]
  norm_num

/-- Complementary integral representation of the first-order Marcum $Q$-function for $a \ge 0$ and
$b \ge 0$:
$1 - Q_1(a; b) = \int_0^{b^2 / 2} e^{-t - a^2 / 2} I_0\!\left(a \sqrt{2 t}\right) dt$. -/
theorem one_sub_marcumQ_one_eq_integral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - ProbabilityTheory.marcumQ 1 a b =
      ∫ t in (0 : ℝ)..(b ^ 2 / 2),
        Real.exp (-t - a ^ 2 / 2) * Real.besselI 0 (a * Real.sqrt (2 * t)) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [marcumQ_one_eq_marcumQ1, ProbabilityTheory.marcumQ1_zero_left hb]
    have hint :
        (∫ t in (0 : ℝ)..(b ^ 2 / 2),
          Real.exp (-t - (0 : ℝ) ^ 2 / 2) * Real.besselI 0 ((0 : ℝ) * Real.sqrt (2 * t))) =
        ∫ t in (0 : ℝ)..(b ^ 2 / 2), Real.exp (-t) :=
      intervalIntegral.integral_congr (fun t _ ↦ by simp [Real.besselI_zero])
    rw [hint]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (b ^ 2 / 2),
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-t)) t := fun t _ ↦
      (hasDerivAt_neg' t).exp.neg.congr_deriv (by ring)
    have hint_exp : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-x)) volume 0 (b ^ 2 / 2) :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 (b ^ 2 / 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
    simp [sub_eq_add_neg, add_comm]
  · let l : ℝ≥0 := Real.toNNReal (a ^ 2)
    have hl_pos : 0 < l := Real.toNNReal_pos.mpr (sq_pos_of_pos ha_pos)
    have hl_coe : (l : ℝ) = a ^ 2 := Real.coe_toNNReal (a ^ 2) (sq_nonneg a)
    let _ := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure
      (by norm_num : (0 : ℝ) ≤ 2) l
    rw [ProbabilityTheory.marcumQ_of_nonneg 1 a hb, sub_sub_cancel, show (2 : ℝ) * 1 = 2 by ring,
      ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.noncentralChiSquaredMeasure_eq_withDensity
        (by norm_num : (0 : ℝ) < 2) l]
    have hpdf_eq : TauCeti.Probability.noncentralChiSquaredPDF 2 l =
        fun x ↦ ENNReal.ofReal (TauCeti.Probability.noncentralChiSquaredPDFReal 2 l x) :=
      funext fun x ↦ TauCeti.Probability.noncentralChiSquaredPDF_eq_ofReal 2 l x
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Iic (b ^ 2))]
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 l :=
      ae_of_all _ fun u ↦ TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg 2 l u
    have hmeas : AEMeasurable (TauCeti.Probability.noncentralChiSquaredPDFReal 2 l)
        (volume.restrict (Set.Iic (b ^ 2))) :=
      (TauCeti.Probability.measurable_noncentralChiSquaredPDFReal 2 l).aemeasurable
    rw [hpdf_eq, TauCeti.Probability.measureReal_withDensity_ofReal hnn measurableSet_Iic hmeas]
    have hsplit_set : Set.Iic (b ^ 2) = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 (b ^ 2) := by
      ext u; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun hu ↦ (le_or_gt u 0).imp id fun hu0 ↦ ⟨hu0, hu⟩,
        fun h ↦ h.elim (fun hu0 ↦ hu0.trans (sq_nonneg b)) And.right⟩
    have hint_all := TauCeti.Probability.integrable_noncentralChiSquaredPDFReal 2 l
    rw [hsplit_set, MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint_all.integrableOn hint_all.integrableOn]
    have hzero_left : ∫ u in Set.Iic (0 : ℝ),
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u = 0 := by
      rw [setIntegral_congr_fun measurableSet_Iic fun u hu ↦
        TauCeti.Probability.noncentralChiSquaredPDFReal_of_nonpos hu, integral_zero]
    rw [hzero_left, zero_add]
    have hcongr_ioc : ∫ u in Set.Ioc (0 : ℝ) (b ^ 2),
        TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u =
        ∫ u in Set.Ioc (0 : ℝ) (b ^ 2),
          (2 : ℝ)⁻¹ * (Real.exp (-u / 2 - a ^ 2 / 2) * Real.besselI 0 (a * Real.sqrt u)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      rw [TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI (by norm_num) hl_pos hu.1,
        hl_coe, show (2 : ℝ) / 4 - 1 / 2 = 0 by ring, Real.rpow_zero,
        show (2 : ℝ) / 2 - 1 = 0 by ring, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha_pos.le,
        show -(u + a ^ 2) / 2 = -u / 2 - a ^ 2 / 2 by ring]
      ring
    rw [hcongr_ioc, ← intervalIntegral.integral_of_le (sq_nonneg b),
      intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ Real.exp (-u / 2 - a ^ 2 / 2) * Real.besselI 0 (a * Real.sqrt u))
      two_ne_zero (a := 0) (b := b ^ 2 / 2)
    simp only [mul_zero, smul_eq_mul, show 2 * (b ^ 2 / 2) = b ^ 2 by ring] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr (fun t _ ↦ by rw [show -(2 * t) / 2 = -t by ring])

/-! ### Section IV-A: Rician Fading Channel (Eq. (12) and Remarks (i)–(iii)) -/

/-- The probability density function of the normalized Rician fading power coefficient $g$
with Rician $K$-factor $K$:
$f_{\mathrm{Rice}}(K, y) = (1 + K) e^{-K - (1 + K) y} I_0\!\left(2 \sqrt{K (1 + K) y}\right)$. -/
def ricianPDF (K y : ℝ) : ℝ :=
  (1 + K) * Real.exp (-K - (1 + K) * y) * Real.besselI 0 (2 * Real.sqrt (K * (1 + K) * y))

theorem ricianPDF_def (K y : ℝ) :
    ricianPDF K y =
      (1 + K) * Real.exp (-K - (1 + K) * y) *
        Real.besselI 0 (2 * Real.sqrt (K * (1 + K) * y)) := rfl

/-- Continuity of the Rician fading PDF $y \mapsto f_{\mathrm{Rice}}(K, y)$. -/
theorem continuous_ricianPDF (K : ℝ) : Continuous (ricianPDF K) := by
  unfold ricianPDF
  have h1 : Continuous (fun y : ℝ ↦ (1 + K) * Real.exp (-K - (1 + K) * y)) := by fun_prop
  have h2 : Continuous (fun y : ℝ ↦ 2 * Real.sqrt (K * (1 + K) * y)) := by fun_prop
  have hbes : Continuous (Real.besselI 0) := by
    simpa using Real.continuous_besselI_natCast 0
  exact h1.mul (hbes.comp h2)

/-- The cumulative distribution function of the normalized Rician fading power coefficient $g$
with Rician $K$-factor $K$:
$F_{\mathrm{Rice}}(K, y) = 1 - Q_1\!\left(\sqrt{2 K}; \sqrt{2 (1 + K) y}\right)$. -/
def ricianCDF (K y : ℝ) : ℝ :=
  1 - ProbabilityTheory.marcumQ 1 (Real.sqrt (2 * K)) (Real.sqrt (2 * (1 + K) * y))

theorem ricianCDF_def (K y : ℝ) :
    ricianCDF K y =
      1 - ProbabilityTheory.marcumQ 1 (Real.sqrt (2 * K)) (Real.sqrt (2 * (1 + K) * y)) := rfl

/-- Canonical noncentral $\chi^2_2(2 K)$ cumulative distribution representation of the Rician
fading CDF for $K \ge 0$ and $y \ge 0$. -/
theorem ricianCDF_eq_cdf_noncentralChiSquared {K y : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ y) :
    ricianCDF K y =
      ProbabilityTheory.cdf
        (TauCeti.Probability.noncentralChiSquaredMeasure 2 (Real.toNNReal (2 * K)))
        (2 * (1 + K) * y) := by
  rw [ricianCDF_def,
    ProbabilityTheory.marcumQ_of_nonneg 1 (Real.sqrt (2 * K)) (Real.sqrt_nonneg _),
    sub_sub_cancel, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  norm_num

/-- The closed-form operational diversity order $\delta_{\mathrm{Rice}}$ for a Rician fading
channel (Section IV-A, Eq. (12)):
$\delta_{\mathrm{Rice}} = \frac{W_{\mathrm{th}}}{\Omega_0}
\frac{(1 + K) e^{-K - (1 + K) W_{\mathrm{th}} / \Omega_0}
I_0\!\left(2 \sqrt{K (1 + K) W_{\mathrm{th}} / \Omega_0}\right)}
{1 - Q_1\!\left(\sqrt{2 K}; \sqrt{2 (1 + K) W_{\mathrm{th}} / \Omega_0}\right)}$. -/
def ricianODO (K WTh Ω₀ : ℝ) : ℝ :=
  (WTh / Ω₀) *
    (((1 + K) * Real.exp (-K - (1 + K) * WTh / Ω₀) *
        Real.besselI 0 (2 * Real.sqrt (K * (1 + K) * WTh / Ω₀))) /
      (1 - ProbabilityTheory.marcumQ 1 (Real.sqrt (2 * K))
        (Real.sqrt (2 * (1 + K) * WTh / Ω₀))))

theorem ricianODO_def (K WTh Ω₀ : ℝ) :
    ricianODO K WTh Ω₀ =
      (WTh / Ω₀) *
        (((1 + K) * Real.exp (-K - (1 + K) * WTh / Ω₀) *
            Real.besselI 0 (2 * Real.sqrt (K * (1 + K) * WTh / Ω₀))) /
          (1 - ProbabilityTheory.marcumQ 1 (Real.sqrt (2 * K))
            (Real.sqrt (2 * (1 + K) * WTh / Ω₀)))) := rfl

/-- The general operational diversity order evaluated on `ricianPDF K` and `ricianCDF K`
equals the closed-form Rician ODO expression `ricianODO K WTh Ω₀` (Eq. (12)). -/
theorem operationalDiversityOrder_rician_eq (K WTh Ω₀ : ℝ) :
    operationalDiversityOrder (ricianPDF K) (ricianCDF K) WTh Ω₀ = ricianODO K WTh Ω₀ := by
  simp only [operationalDiversityOrder_def, ricianPDF_def, ricianCDF_def, ricianODO_def,
    mul_div_assoc]

/-- For $K \ge 0$ and $y \ge 0$, the Marcum-$Q$ representation of the Rician CDF coincides with
the density-defined CDF $\int_0^y f_{\mathrm{Rice}}(K, u)\,du$. -/
theorem ricianCDF_eq_fadingCDF {K y : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ y) :
    ricianCDF K y = fadingCDF (ricianPDF K) 0 y := by
  rw [ricianCDF_def,
    one_sub_marcumQ_one_eq_integral (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), fadingCDF_def]
  have hK1 : 0 < 1 + K := by linarith
  have h1 : Real.sqrt (2 * (1 + K) * y) ^ 2 / 2 = (1 + K) * y := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have h2 : Real.sqrt (2 * K) ^ 2 / 2 = K := by
    rw [Real.sq_sqrt (by positivity)]; ring
  rw [h1, h2]
  let kern : ℝ → ℝ := fun t ↦ Real.exp (-K - t) * Real.besselI 0 (2 * Real.sqrt (K * t))
  have hcongr :
      (∫ t in (0 : ℝ)..((1 + K) * y),
        Real.exp (-t - K) * Real.besselI 0 (Real.sqrt (2 * K) * Real.sqrt (2 * t))) =
      ∫ t in (0 : ℝ)..((1 + K) * y), kern t := by
    refine intervalIntegral.integral_congr (fun t ht ↦ ?_)
    rw [Set.uIcc_of_le (by positivity)] at ht
    have ht0 : 0 ≤ t := ht.1
    have hsqrt : Real.sqrt (2 * K) * Real.sqrt (2 * t) = 2 * Real.sqrt (K * t) := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 * K * (2 * t) = (2 : ℝ) ^ 2 * (K * t) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    dsimp [kern]
    rw [hsqrt, show -t - K = -K - t by ring]
  rw [hcongr]
  have hcomp := intervalIntegral.integral_comp_mul_left kern hK1.ne' (a := 0) (b := y)
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hpdf :
      (∫ u in (0 : ℝ)..y, ricianPDF K u) =
      (1 + K) * ∫ u in (0 : ℝ)..y, kern ((1 + K) * u) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext u
    dsimp [ricianPDF, kern]
    rw [mul_assoc K (1 + K) u]
    ring
  rw [hpdf, hcomp, mul_inv_cancel_left₀ hK1.ne']

/-- At $K = 0$, the Rician PDF reduces to the unit-mean exponential (Rayleigh power) PDF
$f_{\mathrm{Rice}}(0, y) = e^{-y}$. -/
@[simp]
theorem ricianPDF_zero (y : ℝ) : ricianPDF 0 y = Real.exp (-y) := by
  simp [ricianPDF_def, Real.besselI_zero]

/-- At $K = 0$ and $y \ge 0$, the Rician CDF reduces to the Rayleigh power CDF
$F_{\mathrm{Rice}}(0, y) = 1 - e^{-y}$. -/
theorem ricianCDF_zero {y : ℝ} (hy : 0 ≤ y) : ricianCDF 0 y = 1 - Real.exp (-y) := by
  rw [ricianCDF_def, marcumQ_one_eq_marcumQ1]
  simp only [mul_zero, Real.sqrt_zero]
  rw [ProbabilityTheory.marcumQ1_zero_left (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  ring_nf

/-- At $K = 0$, $W_{\mathrm{th}} \ge 0$, and $\Omega_0 > 0$, the Rician ODO reduces to the single
Rayleigh ODO $\delta_{\mathrm{Ray}} = \frac{W_{\mathrm{th}}}{\Omega_0}
\frac{e^{-W_{\mathrm{th}} / \Omega_0}}{1 - e^{-W_{\mathrm{th}} / \Omega_0}}$. -/
theorem ricianODO_zero {WTh Ω₀ : ℝ} (hW : 0 ≤ WTh) (hΩ₀ : 0 < Ω₀) :
    ricianODO 0 WTh Ω₀ =
      (WTh / Ω₀) * (Real.exp (-(WTh / Ω₀)) / (1 - Real.exp (-(WTh / Ω₀)))) := by
  rw [← operationalDiversityOrder_rician_eq, operationalDiversityOrder_def, ricianPDF_zero,
    ricianCDF_zero (div_nonneg hW hΩ₀.le)]

/-- For $K > -1$ and any $y \in \mathbb{R}$, the Rician PDF $f_{\mathrm{Rice}}(K, y)$ is strictly
positive. -/
theorem ricianPDF_pos {K : ℝ} (hK : -1 < K) (y : ℝ) : 0 < ricianPDF K y := by
  rw [ricianPDF_def]
  have hK1 : 0 < 1 + K := by linarith
  exact mul_pos (mul_pos hK1 (Real.exp_pos _)) (Real.besselI_zero_left_pos _)

/-- For $K \ge 0$ and $y > 0$, the Rician CDF $F_{\mathrm{Rice}}(K, y)$ is strictly positive. -/
theorem ricianCDF_pos {K y : ℝ} (hK : 0 ≤ K) (hy : 0 < y) : 0 < ricianCDF K y := by
  rw [ricianCDF_eq_fadingCDF hK hy.le, fadingCDF_def]
  set c : ℝ := (1 + K) * Real.exp (-K - (1 + K) * y)
  have hc : 0 < c := mul_pos (by linarith) (Real.exp_pos _)
  have hle : ∫ u in (0 : ℝ)..y, c ≤ ∫ u in (0 : ℝ)..y, ricianPDF K u := by
    refine intervalIntegral.integral_mono_on hy.le intervalIntegrable_const
      ((continuous_ricianPDF K).intervalIntegrable 0 y) (fun u hu ↦ ?_)
    rw [ricianPDF_def]
    have hexp : Real.exp (-K - (1 + K) * y) ≤ Real.exp (-K - (1 + K) * u) :=
      Real.exp_le_exp.mpr (by nlinarith [hu.2])
    have h1 : c ≤ (1 + K) * Real.exp (-K - (1 + K) * u) :=
      mul_le_mul_of_nonneg_left hexp (by linarith)
    exact le_trans h1
      (le_mul_of_one_le_right (by positivity) (Real.one_le_besselI_zero_left _))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  exact lt_of_lt_of_le (mul_pos hy hc) hle

/-- For $K \ge 0$, $W_{\mathrm{th}} > 0$, and $\Omega_0 > 0$, the Rician operational diversity
order $\delta_{\mathrm{Rice}}$ is strictly positive. -/
theorem ricianODO_pos {K WTh Ω₀ : ℝ} (hK : 0 ≤ K) (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) :
    0 < ricianODO K WTh Ω₀ := by
  rw [← operationalDiversityOrder_rician_eq]
  exact operationalDiversityOrder_pos hW hΩ₀ (ricianPDF_pos (by linarith) _)
    (ricianCDF_pos hK (div_pos hW hΩ₀))

/-- For $K \ge 0$ and $y > 0$, the Rician CDF $F_{\mathrm{Rice}}(K, \cdot)$ has derivative
$f_{\mathrm{Rice}}(K, y)$ at $y$. -/
theorem hasDerivAt_ricianCDF {K y : ℝ} (hK : 0 ≤ K) (hy : 0 < y) :
    HasDerivAt (ricianCDF K) (ricianPDF K y) y := by
  refine (hasDerivAt_fadingCDF (continuous_ricianPDF K) 0 y).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hy] with u hu
  exact ricianCDF_eq_fadingCDF hK hu.le

/-- Lemma 1 instantiated to the Rician fading channel ($K \ge 0$, $W_{\mathrm{th}} > 0$,
$\Omega_0 > 0$, $\Omega > 0$): exponentiating the first-order decibel linear approximation of the
log-outage probability yields the Rician ODO power-law approximation. -/
theorem rpow_ten_linearApprox_rician_eq {K WTh Ω₀ Ω : ℝ} (hK : 0 ≤ K) (hW : 0 < WTh)
    (hΩ₀ : 0 < Ω₀) (hΩ : 0 < Ω) :
    (10 : ℝ) ^ linearApprox (logOutageProbDB (ricianCDF K) WTh) (RadioPropagation.toDecibel Ω)
        (RadioPropagation.toDecibel Ω₀) =
      odoOutageApprox (ricianPDF K) (ricianCDF K) WTh Ω₀ Ω :=
  rpow_ten_linearApprox_logOutageProbDB_eq_odoOutageApprox
    (hasDerivAt_ricianCDF hK (div_pos hW hΩ₀)) hΩ₀ hΩ (ricianCDF_pos hK (div_pos hW hΩ₀))

/-- **Section IV-A, Remark (i)**: For any $K \ge 0$ and threshold power $W_{\mathrm{th}} > 0$,
the Rician operational diversity order $\delta_{\mathrm{Rice}}$ converges to the classical
diversity order $1$ as $\Omega_0 \to \infty$. -/
theorem tendsto_ricianODO_atTop {K WTh : ℝ} (hK : 0 ≤ K) (hW : 0 < WTh) :
    Tendsto (ricianODO K WTh) atTop (nhds 1) := by
  have hF0 : fadingCDF (ricianPDF K) 0 0 = 0 := by simp [fadingCDF_def]
  have hderiv : HasDerivAt (fadingCDF (ricianPDF K) 0) (ricianPDF K 0) 0 :=
    hasDerivAt_fadingCDF (continuous_ricianPDF K) 0 0
  have hcont : ContinuousAt (ricianPDF K) 0 := (continuous_ricianPDF K).continuousAt
  have hf0 : ricianPDF K 0 ≠ 0 := (ricianPDF_pos (by linarith) 0).ne'
  have hlim :=
    tendsto_operationalDiversityOrder_atTop_of_hasDerivAt_zero hW hF0 hderiv hcont hf0
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω₀ hΩ₀
  rw [← operationalDiversityOrder_rician_eq, operationalDiversityOrder_def,
    operationalDiversityOrder_def, ricianCDF_eq_fadingCDF hK (div_pos hW hΩ₀).le]

/-- Derivative of `ricianPDF K` on $(0, \infty)$ for $K > 0$. -/
private theorem hasDerivAt_ricianPDF {K y : ℝ} (hK : 0 < K) (hy : 0 < y) :
    HasDerivAt (ricianPDF K)
      ((1 + K) * Real.exp (-K - (1 + K) * y) * (1 + K) *
        (2 * K * Real.besselI 1 (2 * Real.sqrt (K * (1 + K) * y)) /
            (2 * Real.sqrt (K * (1 + K) * y)) -
          Real.besselI 0 (2 * Real.sqrt (K * (1 + K) * y))))
      y := by
  have hK1 : 0 < 1 + K := by linarith
  have harg_pos : 0 < K * (1 + K) * y := by positivity
  set z : ℝ := 2 * Real.sqrt (K * (1 + K) * y)
  have hz_pos : 0 < z := by positivity
  have hexp : HasDerivAt (fun t : ℝ ↦ (1 + K) * Real.exp (-K - (1 + K) * t))
      ((1 + K) * Real.exp (-K - (1 + K) * y) * -(1 + K)) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -K - (1 + K) * t) (-(1 + K)) y := by
      have h0 := ((hasDerivAt_id' y).const_mul (-(1 + K))).const_add (-K)
      refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · ring
      · ring
    exact (hlin.exp.const_mul (1 + K)).congr_deriv (by ring)
  have hrad : HasDerivAt (fun t : ℝ ↦ K * (1 + K) * t) (K * (1 + K)) y := by
    simpa using (hasDerivAt_id' y).const_mul (K * (1 + K))
  have hz_deriv : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt (K * (1 + K) * t))
      (2 * (K * (1 + K) / z)) y := by
    have h := (hrad.sqrt harg_pos.ne').const_mul 2
    exact h.congr_deriv (by dsimp [z])
  have hI0 : HasDerivAt (Real.besselI 0) (Real.besselI 1 z) z := by
    simpa using Real.hasDerivAt_besselI 0 hz_pos.ne'
  have hbes : HasDerivAt (fun t : ℝ ↦ Real.besselI 0 (2 * Real.sqrt (K * (1 + K) * t)))
      (Real.besselI 1 z * (2 * (K * (1 + K) / z))) y := hI0.comp y hz_deriv
  have hprod : HasDerivAt (ricianPDF K)
      ((1 + K) * Real.exp (-K - (1 + K) * y) * -(1 + K) * Real.besselI 0 z +
        (1 + K) * Real.exp (-K - (1 + K) * y) *
          (Real.besselI 1 z * (2 * (K * (1 + K) / z)))) y :=
    (hexp.mul hbes).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (ricianPDF_def K t).symm)
  refine hprod.congr_deriv ?_
  ring

/-- Auxiliary function $\psi_K(z) = 1 - \frac{z^2}{4 K} + \frac{z}{2} \frac{I_1(z)}{I_0(z)}$
representing the derivative ratio $(y f_{\mathrm{Rice}}(K, y))' / f_{\mathrm{Rice}}(K, y)$ at
$z = 2 \sqrt{K (1 + K) y}$ for $K > 0$. -/
private def ricianRatioPsi (K z : ℝ) : ℝ :=
  1 - z ^ 2 / (4 * K) + (z / 2) * (Real.besselI 1 z / Real.besselI 0 z)

private theorem hasDerivAt_mul_ricianPDF {K y : ℝ} (hK : 0 < K) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ t * ricianPDF K t)
      (ricianPDF K y * ricianRatioPsi K (2 * Real.sqrt (K * (1 + K) * y))) y := by
  have hprod := (hasDerivAt_id' y).mul (hasDerivAt_ricianPDF hK hy)
  refine hprod.congr_deriv ?_
  set z : ℝ := 2 * Real.sqrt (K * (1 + K) * y)
  have hz_pos : 0 < z := by positivity
  have hz_sq : z ^ 2 = 4 * K * (1 + K) * y := by
    dsimp [z]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hI0_ne : Real.besselI 0 z ≠ 0 := (Real.besselI_zero_left_pos z).ne'
  have hcoeff : 1 * Real.besselI 0 z +
      y * (1 + K) * (2 * K * Real.besselI 1 z / z - Real.besselI 0 z) =
      Real.besselI 0 z *
        (1 - z ^ 2 / (4 * K) + z / 2 * (Real.besselI 1 z / Real.besselI 0 z)) := by
    have hsub : z ^ 2 / (4 * K) = (1 + K) * y := by rw [hz_sq]; field_simp [hK.ne']
    have hbes : y * (1 + K) * (2 * K * Real.besselI 1 z / z) =
        Real.besselI 0 z * (z / 2 * (Real.besselI 1 z / Real.besselI 0 z)) := by
      field_simp [hz_pos.ne', hI0_ne]
      rw [hz_sq]; ring
    rw [hsub]; linear_combination hbes
  have hz_def : 2 * Real.sqrt (K * (1 + K) * y) = z := rfl
  dsimp [ricianRatioPsi]
  rw [ricianPDF_def, hz_def]
  calc 1 * ((1 + K) * Real.exp (-K - (1 + K) * y) * Real.besselI 0 z) +
        y * ((1 + K) * Real.exp (-K - (1 + K) * y) * (1 + K) *
          (2 * K * Real.besselI 1 z / z - Real.besselI 0 z))
      = ((1 + K) * Real.exp (-K - (1 + K) * y)) * (1 * Real.besselI 0 z +
          y * (1 + K) * (2 * K * Real.besselI 1 z / z - Real.besselI 0 z)) := by ring
    _ = ((1 + K) * Real.exp (-K - (1 + K) * y)) * (Real.besselI 0 z *
          (1 - z ^ 2 / (4 * K) + z / 2 * (Real.besselI 1 z / Real.besselI 0 z))) := by rw [hcoeff]
    _ = (1 + K) * Real.exp (-K - (1 + K) * y) * Real.besselI 0 z *
          (1 - z ^ 2 / (4 * K) + z / 2 * (Real.besselI 1 z / Real.besselI 0 z)) := by ring

private theorem continuousOn_ricianCDF {K : ℝ} (hK : 0 ≤ K) :
    ContinuousOn (ricianCDF K) (Set.Ici 0) :=
  (continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_fadingCDF (continuous_ricianPDF K) 0 t).continuousAt).continuousOn.congr
      fun _ ht ↦ ricianCDF_eq_fadingCDF hK ht

private theorem besselI_zero_le_exp (z : ℝ) : Real.besselI 0 z ≤ Real.exp (z ^ 2 / 4) := by
  have hI0 := Real.hasSum_besselI_natCast 0 z
  simp only [Nat.cast_zero] at hI0
  have hexp : HasSum (fun j : ℕ ↦ (z ^ 2 / 4) ^ j / (j.factorial : ℝ)) (Real.exp (z ^ 2 / 4)) := by
    simpa only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (NormedSpace.expSeries_div_summable (z ^ 2 / 4)).hasSum
  refine hasSum_le (fun j ↦ ?_) hI0 hexp
  have hpow : (z / 2) ^ (2 * j + 0) = (z ^ 2 / 4) ^ j := by
    rw [Nat.add_zero, pow_mul]; congr 1; ring
  rw [hpow, Nat.add_zero]
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hfac_one : (1 : ℝ) ≤ (j.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos j)
  exact div_le_div_of_nonneg_left (pow_nonneg (by positivity) j) hfac_pos
    (le_mul_of_one_le_right hfac_pos.le hfac_one)

private theorem half_le_besselI_one {z : ℝ} (hz : 0 ≤ z) : z / 2 ≤ Real.besselI 1 z := by
  have hI1 := Real.hasSum_besselI_natCast 1 z
  simp only [Nat.cast_one] at hI1
  simpa using le_hasSum hI1 0 fun j _ ↦ by
    have : 0 ≤ z / 2 := by linarith
    positivity

/-- **Section IV-A, Remark (ii)**: Under a dominant line-of-sight component ($K > 1$) and
positive threshold power $W_{\mathrm{th}} > 0$, the Rician operational diversity order exceeds
the classical diversity order $1$ for all sufficiently large operating powers $\Omega_0$. -/
theorem eventually_one_lt_ricianODO_atTop {K WTh : ℝ} (hK : 1 < K) (hW : 0 < WTh) :
    ∀ᶠ Ω₀ in atTop, 1 < ricianODO K WTh Ω₀ := by
  have hK0 : 0 < K := by linarith
  have hK1 : 0 < 1 + K := by linarith
  set B : ℝ := K ^ 2 * (1 + K) / (K - 1)
  have hB_pos : 0 < B := div_pos (mul_pos (sq_pos_of_pos hK0) hK1) (by linarith)
  set H : ℝ → ℝ := fun y ↦ y * ricianPDF K y - ricianCDF K y
  have hH_cont : ContinuousOn H (Set.Ici 0) :=
    (continuous_id.mul (continuous_ricianPDF K)).continuousOn.sub (continuousOn_ricianCDF hK0.le)
  have hH_deriv : ∀ u > 0, u < (K - 1) / (K ^ 2 * (1 + K)) → 0 < deriv H u := by
    intro u hu hu_lt
    set z : ℝ := 2 * Real.sqrt (K * (1 + K) * u)
    have hz_pos : 0 < z := by positivity
    have hz_sq : z ^ 2 = 4 * K * (1 + K) * u := by
      dsimp [z]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hHD : HasDerivAt H (ricianPDF K u * (ricianRatioPsi K z - 1)) u :=
      ((hasDerivAt_mul_ricianPDF hK0 hu).sub (hasDerivAt_ricianCDF hK0.le hu)).congr_deriv
        (by ring)
    rw [hHD.deriv]
    have hI0_pos : 0 < Real.besselI 0 z := Real.besselI_zero_left_pos z
    have hI1_pos : 0 < Real.besselI 1 z := Real.besselI_pos (by norm_num) hz_pos
    have hrat_lb : (z / 2) * (1 - z ^ 2 / 4) ≤ Real.besselI 1 z / Real.besselI 0 z := by
      have h1 : (z / 2) / Real.exp (z ^ 2 / 4) ≤ Real.besselI 1 z / Real.besselI 0 z :=
        div_le_div₀ hI1_pos.le (half_le_besselI_one hz_pos.le) hI0_pos (besselI_zero_le_exp z)
      have h2 : 1 - z ^ 2 / 4 ≤ Real.exp (-(z ^ 2 / 4)) := by
        linarith [Real.add_one_le_exp (-(z ^ 2 / 4))]
      have h3 : (z / 2) * (1 - z ^ 2 / 4) ≤ (z / 2) / Real.exp (z ^ 2 / 4) := by
        rw [div_eq_mul_inv (z / 2), ← Real.exp_neg]
        exact mul_le_mul_of_nonneg_left h2 (half_pos hz_pos).le
      exact le_trans h3 h1
    have hpsi_lb : (1 + K) * u * ((K - 1) - K ^ 2 * (1 + K) * u) ≤ ricianRatioPsi K z - 1 := by
      have hmul : (z / 2) * ((z / 2) * (1 - z ^ 2 / 4)) ≤
          (z / 2) * (Real.besselI 1 z / Real.besselI 0 z) :=
        mul_le_mul_of_nonneg_left hrat_lb (half_pos hz_pos).le
      dsimp [ricianRatioPsi]
      have hsq4 : (z / 2) * ((z / 2) * (1 - z ^ 2 / 4)) =
          (K * (1 + K) * u) * (1 - K * (1 + K) * u) := by
        have h4 : z ^ 2 / 4 = K * (1 + K) * u := by rw [hz_sq]; ring
        rw [show (z / 2) * ((z / 2) * (1 - z ^ 2 / 4)) = (z ^ 2 / 4) * (1 - z ^ 2 / 4) by ring,
          h4]
      have hsub : z ^ 2 / (4 * K) = (1 + K) * u := by rw [hz_sq]; field_simp [hK0.ne']
      linarith [hsq4, hsub, show -(1 + K) * u + (K * (1 + K) * u) * (1 - K * (1 + K) * u) =
        (1 + K) * u * ((K - 1) - K ^ 2 * (1 + K) * u) by ring]
    have hfac_pos : 0 < (1 + K) * u * ((K - 1) - K ^ 2 * (1 + K) * u) :=
      mul_pos (mul_pos hK1 hu) (by
        linarith [(lt_div_iff₀ (mul_pos (sq_pos_of_pos hK0) hK1)).mp hu_lt])
    exact mul_pos (ricianPDF_pos (by linarith) u) (lt_of_lt_of_le hfac_pos hpsi_lb)
  filter_upwards [eventually_gt_atTop (WTh * B)] with Ω₀ hΩ₀
  have hΩ₀_pos : 0 < Ω₀ := lt_trans (mul_pos hW hB_pos) hΩ₀
  set y : ℝ := WTh / Ω₀
  have hy_pos : 0 < y := div_pos hW hΩ₀_pos
  have hy_lt : y < (K - 1) / (K ^ 2 * (1 + K)) := by
    have h1 : WTh * (K ^ 2 * (1 + K) / (K - 1)) < Ω₀ := hΩ₀
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < K - 1)] at h1
    rw [div_lt_div_iff₀ hΩ₀_pos (mul_pos (sq_pos_of_pos hK0) hK1)]
    linarith
  have hH_mono : StrictMonoOn H (Set.Icc 0 y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 y) (hH_cont.mono Set.Icc_subset_Ici_self)
      (fun u hu ↦ by rw [interior_Icc] at hu; exact hH_deriv u hu.1 (hu.2.trans hy_lt))
  have hH0 : H 0 = 0 := by
    dsimp [H]; rw [zero_mul, zero_sub, ricianCDF_eq_fadingCDF hK0.le le_rfl]; simp [fadingCDF_def]
  have hHy_pos : 0 < H y := by
    rw [← hH0]; exact hH_mono ⟨le_rfl, hy_pos.le⟩ ⟨hy_pos.le, le_rfl⟩ hy_pos
  have hF_pos : 0 < ricianCDF K y := ricianCDF_pos hK0.le hy_pos
  rw [← operationalDiversityOrder_rician_eq, operationalDiversityOrder_def,
    ← mul_div_assoc, lt_div_iff₀ hF_pos, one_mul]
  change ricianCDF K y < y * ricianPDF K y
  dsimp [H] at hHy_pos; linarith

/-- **Section IV-A, Remark (ii) (Existential Form)**: Under a dominant line-of-sight component
($K > 1$) and $W_{\mathrm{th}} > 0$, there exists an operating average received power
$\Omega_0 > 0$ at which the Rician operational diversity order exceeds $1$. -/
theorem exists_one_lt_ricianODO {K WTh : ℝ} (hK : 1 < K) (hW : 0 < WTh) :
    ∃ Ω₀ > 0, 1 < ricianODO K WTh Ω₀ := by
  rcases ((eventually_gt_atTop (0 : ℝ)).and (eventually_one_lt_ricianODO_atTop hK hW)).exists with
    ⟨Ω₀, hΩ₀, hlt⟩
  exact ⟨Ω₀, hΩ₀, hlt⟩

/-- For every $z > 0$, the modified Bessel functions satisfy $2 I_1(z) < z I_0(z)$. -/
private theorem two_mul_besselI_one_lt {z : ℝ} (hz : 0 < z) :
    2 * Real.besselI 1 z < z * Real.besselI 0 z := by
  have h0 : HasSum
      (fun j : ℕ ↦ (z / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * (j.factorial : ℝ)))
      ((z / 2) * Real.besselI 0 z) := by
    have hs := (Real.hasSum_besselI_natCast 0 z).mul_left (z / 2)
    simp only [Nat.cast_zero] at hs
    refine hs.congr_fun (fun j ↦ ?_)
    rw [Nat.add_zero, pow_add, pow_one]
    ring
  have h1 : HasSum
      (fun j : ℕ ↦ (z / 2) ^ (2 * j + 1) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)))
      (Real.besselI 1 z) := by
    simpa only [Nat.cast_one] using Real.hasSum_besselI_natCast 1 z
  have hlt : Real.besselI 1 z < (z / 2) * Real.besselI 0 z := by
    refine hasSum_lt (i := 1) (fun j ↦ ?_) ?_ h1 h0
    · have hz2 : 0 < z / 2 := half_pos hz
      have hfac : (j.factorial : ℝ) * (j.factorial : ℝ) ≤
          (j.factorial : ℝ) * ((j + 1).factorial : ℝ) := by
        have hle : j.factorial ≤ (j + 1).factorial := Nat.factorial_le (Nat.le_succ j)
        gcongr
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    · have hz2 : 0 < z / 2 := half_pos hz
      have hnum : 0 < (z / 2) ^ (2 * 1 + 1) := pow_pos hz2 3
      norm_num
      linarith
  linarith

/-- **Section IV-A, Remark (iii) (PDF Strict Monotonicity)**: For every $0 \le K \le 1$, the
Rician probability density function $y \mapsto f_{\mathrm{Rice}}(K, y)$ is strictly decreasing
on $[0, \infty)$. -/
theorem strictAntiOn_ricianPDF {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1) :
    StrictAntiOn (ricianPDF K) (Set.Ici 0) := by
  rcases hK0.eq_or_lt with rfl | hK_pos
  · intro y₁ _ y₂ _ h12
    simp only [ricianPDF_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_neg h12)
  · refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuous_ricianPDF K).continuousOn
      (fun y hy ↦ ?_)
    rw [interior_Ici] at hy
    have hy' : 0 < y := hy
    rw [(hasDerivAt_ricianPDF hK_pos hy').deriv]
    set z : ℝ := 2 * Real.sqrt (K * (1 + K) * y)
    have hz_pos : 0 < z := by positivity
    have hbes_lt : 2 * Real.besselI 1 z / z < Real.besselI 0 z :=
      (div_lt_iff₀ hz_pos).mpr (by linarith [two_mul_besselI_one_lt hz_pos])
    have hI0_pos : 0 < Real.besselI 0 z := Real.besselI_zero_left_pos z
    have hfac_neg : 2 * K * Real.besselI 1 z / z - Real.besselI 0 z < 0 := by
      have hmul : K * (2 * Real.besselI 1 z / z) < K * Real.besselI 0 z :=
        mul_lt_mul_of_pos_left hbes_lt hK_pos
      have hK_le : K * Real.besselI 0 z ≤ Real.besselI 0 z :=
        mul_le_of_le_one_left hI0_pos.le hK1
      linarith [show 2 * K * Real.besselI 1 z / z = K * (2 * Real.besselI 1 z / z) by ring]
    have hpre_pos : 0 < (1 + K) * Real.exp (-K - (1 + K) * y) * (1 + K) := by
      have hK1_pos : 0 < 1 + K := by linarith
      positivity
    exact mul_neg_of_pos_of_neg hpre_pos hfac_neg

/-- **Section IV-A, Remark (iii) (Finite-SNR Sub-Unitary Bound)**: For every $0 \le K \le 1$,
threshold power $W_{\mathrm{th}} > 0$, and finite operating power $\Omega_0 > 0$, the Rician
operational diversity order stays strictly below $1$: $\delta_{\mathrm{Rice}} < 1$. -/
theorem ricianODO_lt_one {K WTh Ω₀ : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hW : 0 < WTh)
    (hΩ₀ : 0 < Ω₀) :
    ricianODO K WTh Ω₀ < 1 := by
  rw [← operationalDiversityOrder_rician_eq]
  exact operationalDiversityOrder_lt_one_of_strictAntiOn hW hΩ₀
    (continuous_ricianPDF K).continuousOn
    ((strictAntiOn_ricianPDF hK0 hK1).mono Set.Icc_subset_Ici_self)
    (ricianPDF_pos (by linarith) _)
    (ricianCDF_eq_fadingCDF hK0 (div_pos hW hΩ₀).le)

/-- **Section IV-A, Remark (iii)**: When $0 \le K \le 1$ and $W_{\mathrm{th}} > 0$, the Rician
operational diversity order remains strictly below the asymptotic limit $1$ for all sufficiently
large operating powers $\Omega_0$. -/
theorem eventually_ricianODO_lt_one_atTop {K WTh : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1)
    (hW : 0 < WTh) :
    ∀ᶠ Ω₀ in atTop, ricianODO K WTh Ω₀ < 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω₀ hΩ₀
  exact ricianODO_lt_one hK0 hK1 hW hΩ₀

private theorem hasDerivAt_ricianRatioPsi {K z : ℝ} (hK : 0 < K) (hz : z ≠ 0) :
    HasDerivAt (ricianRatioPsi K)
      ((z / 2) * (1 - 1 / K - (Real.besselI 1 z / Real.besselI 0 z) ^ 2)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / (4 * K)) (-(2 * z) / (4 * K)) z := by
    have hpow := ((hasDerivAt_pow 2 z).div_const (4 * K)).const_sub 1
    exact hpow.congr_deriv (by ring)
  have hI0 : HasDerivAt (Real.besselI 0) (Real.besselI 1 z) z := by
    simpa using Real.hasDerivAt_besselI 0 hz
  have hI1 : HasDerivAt (Real.besselI 1) (Real.besselI 0 z - (1 / z) * Real.besselI 1 z) z := by
    have hrec := Real.besselI_sub_besselI 1 hz
    rw [sub_self] at hrec
    refine (Real.hasDerivAt_besselI 1 hz).congr_deriv ?_
    linear_combination -hrec
  have hI0_ne : Real.besselI 0 z ≠ 0 := (Real.besselI_zero_left_pos z).ne'
  have hrat : HasDerivAt (fun t : ℝ ↦ Real.besselI 1 t / Real.besselI 0 t)
      (((Real.besselI 0 z - (1 / z) * Real.besselI 1 z) * Real.besselI 0 z -
          Real.besselI 1 z * Real.besselI 1 z) /
        Real.besselI 0 z ^ 2) z :=
    hI1.div hI0 hI0_ne
  have h2 : HasDerivAt (fun t : ℝ ↦ (t / 2) * (Real.besselI 1 t / Real.besselI 0 t))
      ((1 / 2) * (Real.besselI 1 z / Real.besselI 0 z) +
        (z / 2) * (((Real.besselI 0 z - (1 / z) * Real.besselI 1 z) * Real.besselI 0 z -
            Real.besselI 1 z * Real.besselI 1 z) /
          Real.besselI 0 z ^ 2)) z := by
    have ht : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) z := by
      simpa using (hasDerivAt_id' z).div_const 2
    exact ht.mul hrat
  refine (h1.add h2).congr_deriv ?_
  field_simp [hK.ne', hz, hI0_ne]
  ring

private theorem strictAntiOn_ricianRatioPsi {K : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1) :
    StrictAntiOn (ricianRatioPsi K) (Set.Ioi 0) := by
  have hI1_cont : Continuous (Real.besselI 1) := by
    simpa only [Nat.cast_one] using Real.continuous_besselI_natCast 1
  have hI0_cont : Continuous (Real.besselI 0) := by
    simpa only [Nat.cast_zero] using Real.continuous_besselI_natCast 0
  have hcont : Continuous (ricianRatioPsi K) := by
    unfold ricianRatioPsi
    have hrat_cont : Continuous (fun z : ℝ ↦ Real.besselI 1 z / Real.besselI 0 z) :=
      hI1_cont.div hI0_cont (fun z ↦ (Real.besselI_zero_left_pos z).ne')
    have hpoly : Continuous fun z : ℝ ↦ 1 - z ^ 2 / (4 * K) := by fun_prop
    have hhalf : Continuous fun z : ℝ ↦ z / 2 := by fun_prop
    exact hpoly.add (hhalf.mul hrat_cont)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont.continuousOn (fun z hz ↦ ?_)
  rw [interior_Ioi] at hz
  rw [(hasDerivAt_ricianRatioPsi hK0 hz.ne').deriv]
  have hKinv : 1 ≤ 1 / K := (one_le_div hK0).mpr hK1
  have hI1_pos : 0 < Real.besselI 1 z := Real.besselI_pos (by norm_num) hz
  have hI0_pos : 0 < Real.besselI 0 z := Real.besselI_zero_left_pos z
  have hrat_pos : 0 < Real.besselI 1 z / Real.besselI 0 z := div_pos hI1_pos hI0_pos
  have hneg : 1 - 1 / K - (Real.besselI 1 z / Real.besselI 0 z) ^ 2 < 0 := by
    nlinarith [sq_pos_of_pos hrat_pos]
  exact mul_neg_of_pos_of_neg (half_pos hz) hneg

/-- **Section IV-A, Remark (iii) (Strict Monotonicity of Rician ODO)**: For every $0 \le K \le 1$
and threshold power $W_{\mathrm{th}} > 0$, the Rician operational diversity order
$\Omega_0 \mapsto \delta_{\mathrm{Rice}}(K, W_{\mathrm{th}}, \Omega_0)$ is strictly increasing
on $(0, \infty)$. -/
theorem strictMonoOn_ricianODO {K WTh : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hW : 0 < WTh) :
    StrictMonoOn (ricianODO K WTh) (Set.Ioi 0) := by
  set A : ℝ → ℝ := fun y ↦ y * ricianPDF K y
  set B : ℝ → ℝ := ricianCDF K
  set q : ℝ → ℝ := fun y ↦
    if K = 0 then 1 - y else ricianRatioPsi K (2 * Real.sqrt (K * (1 + K) * y))
  have hq_anti : StrictAntiOn q (Set.Ioi 0) := by
    rcases hK0.eq_or_lt with rfl | hK_pos
    · intro y₁ _ y₂ _ h12
      dsimp [q]; simp only [↓reduceIte]; linarith
    · intro y₁ hy₁ y₂ hy₂ h12
      have hy₁' : 0 < y₁ := hy₁
      have hy₂' : 0 < y₂ := hy₂
      dsimp [q]; simp only [hK_pos.ne', ↓reduceIte]
      have hz₁ : 0 < 2 * Real.sqrt (K * (1 + K) * y₁) := by positivity
      have hz₂ : 0 < 2 * Real.sqrt (K * (1 + K) * y₂) := by positivity
      have harg_lt : K * (1 + K) * y₁ < K * (1 + K) * y₂ :=
        mul_lt_mul_of_pos_left h12 (by positivity)
      have hz_lt : 2 * Real.sqrt (K * (1 + K) * y₁) < 2 * Real.sqrt (K * (1 + K) * y₂) :=
        mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) harg_lt) two_pos
      exact strictAntiOn_ricianRatioPsi hK_pos hK1 hz₁ hz₂ hz_lt
  have hA_deriv : ∀ y > 0, HasDerivAt A (ricianPDF K y * q y) y := by
    intro y hy
    rcases hK0.eq_or_lt with rfl | hK_pos
    · have hexp : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t))
          (1 * Real.exp (-y) + y * (Real.exp (-y) * -1)) y :=
        (hasDerivAt_id' y).mul (hasDerivAt_neg' y).exp
      have hfun : (fun t : ℝ ↦ t * Real.exp (-t)) = A := by ext t; simp [A]
      rw [hfun] at hexp
      refine hexp.congr_deriv ?_
      dsimp [q]; simp only [↓reduceIte, ricianPDF_zero]; ring
    · dsimp [q]; simp only [hK_pos.ne', ↓reduceIte]
      exact hasDerivAt_mul_ricianPDF hK_pos hy
  have hA_cont : Continuous A := continuous_id.mul (continuous_ricianPDF K)
  have hB_cont : ContinuousOn B (Set.Ici 0) := continuousOn_ricianCDF hK0
  have hB_mono : StrictMonoOn B (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hB_cont (fun y hy ↦ ?_)
    rw [interior_Ici] at hy
    rw [(hasDerivAt_ricianCDF hK0 hy).deriv]
    exact ricianPDF_pos (by linarith) y
  have hratio_anti : StrictAntiOn (fun y ↦ A y / B y) (Set.Ioi 0) := by
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    have hy₁_pos : 0 < y₁ := hy₁
    have hy₂_pos : 0 < y₂ := hy₂
    have hA0 : A 0 = 0 := by simp [A]
    have hB0 : B 0 = 0 := by
      dsimp [B]
      rw [ricianCDF_eq_fadingCDF hK0 le_rfl]
      simp [fadingCDF_def]
    obtain ⟨ξ₁, hξ₁, hcmvt₁⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      A (fun y ↦ ricianPDF K y * q y) hy₁_pos
      (hA_cont.continuousOn) (fun y hy ↦ hA_deriv y hy.1)
      B (ricianPDF K) (hB_cont.mono Set.Icc_subset_Ici_self)
      (fun y hy ↦ hasDerivAt_ricianCDF hK0 hy.1)
    obtain ⟨ξ₂, hξ₂, hcmvt₂⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      A (fun y ↦ ricianPDF K y * q y) hy₁₂
      (hA_cont.continuousOn) (fun y hy ↦ hA_deriv y (hy₁_pos.trans hy.1))
      B (ricianPDF K) (hB_cont.mono (fun _ hu ↦ hy₁_pos.le.trans hu.1))
      (fun y hy ↦ hasDerivAt_ricianCDF hK0 (hy₁_pos.trans hy.1))
    have hf₁_ne : ricianPDF K ξ₁ ≠ 0 := (ricianPDF_pos (by linarith) ξ₁).ne'
    have hf₂_ne : ricianPDF K ξ₂ ≠ 0 := (ricianPDF_pos (by linarith) ξ₂).ne'
    have h1 : B y₁ * q ξ₁ = A y₁ := by
      rw [hB0, hA0, sub_zero, sub_zero] at hcmvt₁
      exact mul_right_cancel₀ hf₁_ne (by linear_combination hcmvt₁)
    have h2 : (B y₂ - B y₁) * q ξ₂ = A y₂ - A y₁ :=
      mul_right_cancel₀ hf₂_ne (by linear_combination hcmvt₂)
    have hq_lt : q ξ₂ < q ξ₁ := hq_anti hξ₁.1 (hy₁_pos.trans hξ₂.1) (hξ₁.2.trans hξ₂.1)
    have hB₁_pos : 0 < B y₁ := ricianCDF_pos hK0 hy₁_pos
    have hB₂_pos : 0 < B y₂ := ricianCDF_pos hK0 hy₂_pos
    have hB_diff_pos : 0 < B y₂ - B y₁ := sub_pos.mpr (hB_mono hy₁_pos.le hy₂_pos.le hy₁₂)
    have hmul_lt : (B y₂ - B y₁) * (B y₁ * q ξ₂) < (B y₂ - B y₁) * (B y₁ * q ξ₁) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hq_lt hB₁_pos) hB_diff_pos
    have hcross : B y₁ * A y₂ < B y₂ * A y₁ := by
      have hlhs : (B y₂ - B y₁) * (B y₁ * q ξ₂) = B y₁ * (A y₂ - A y₁) := by
        rw [← h2]; ring
      have hrhs : (B y₂ - B y₁) * (B y₁ * q ξ₁) = (B y₂ - B y₁) * A y₁ := by
        rw [← h1]
      rw [hlhs, hrhs] at hmul_lt
      linarith
    exact (div_lt_div_iff₀ hB₂_pos hB₁_pos).mpr (by linarith)
  intro Ω₁ hΩ₁ Ω₂ hΩ₂ hΩ₁₂
  have hy_lt : WTh / Ω₂ < WTh / Ω₁ := div_lt_div_of_pos_left hW hΩ₁ hΩ₁₂
  have hy₂_pos : 0 < WTh / Ω₂ := div_pos hW hΩ₂
  have hy₁_pos : 0 < WTh / Ω₁ := div_pos hW hΩ₁
  have hodo_eq : ∀ Ω : ℝ, ricianODO K WTh Ω = A (WTh / Ω) / B (WTh / Ω) := fun Ω ↦ by
    rw [← operationalDiversityOrder_rician_eq, operationalDiversityOrder_def, mul_div_assoc]
  rw [hodo_eq Ω₁, hodo_eq Ω₂]
  exact hratio_anti hy₂_pos hy₁_pos hy_lt

end Papers.arxiv_2405_09336

end

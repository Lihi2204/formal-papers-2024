module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Sharp pointwise estimate of
   $\alpha-$harmonic functions", arXiv:2402.16062, https://arxiv.org/abs/2402.16062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16062.Basic
public import Papers.arxiv_2402_16062.KernelPDE
public import Papers.arxiv_2402_16062.HypergeometricMeans
public import Papers.arxiv_2402_16062.PoissonRepresentation
public import PaperLib.Analysis.SpecialFunctions.Racah

import Papers.arxiv_2402_16062.MobiusChange
import PaperLib.Analysis.SpecialFunctions.CosinePower
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Schwarz Lemma for $\alpha$-Harmonic Mappings (Theorem 1.3 and Remark 1.4)

Sharp Schwarz-type pointwise estimate for $\alpha$-harmonic self-mappings $f : \mathbb{D} \to
\mathbb{D}$ fixing the origin (`arXiv:2402.16062`, Theorem 1.3 `\label{three}` and Remark 1.4),
proved entirely under standard Lean axioms:

1. The sharp hypergeometric Schwarz bound `schwarzBound`, together with nonnegativity and vanishing
   at the origin.
2. The extremal $\alpha$-harmonic mapping `schwarzExtremal`, which is $\alpha$-harmonic on
   $\mathbb{D}$, maps $\mathbb{D}$ into $\mathbb{D}$, vanishes at $0$, and evaluates on the positive
   imaginary axis $ir$ ($r \in [0, 1)$) to `schwarzBound α r` via the negative-binomial series and
   ${}_3F_2(1, 1 + \alpha/4, 3/2 + \alpha/4; 3/2, 3/2; 4r^2/(1+r^2)^2)$ identification.
3. `theorem_three` and `theorem_three_sharp`: $|f(z)| \le \text{schwarzBound}(\alpha, |z|)$ and
   its exact attainment via rotated copies of `schwarzExtremal α`.
4. `schwarzBound_zero_left`, `remark_one_four`, and `remark_one_four_sharp`: exact reduction to
   the classical harmonic Schwarz lemma $|f(z)| \le \frac{4}{\pi}\arctan |z|$ at $\alpha = 0$.

## Main declarations

* `Papers.arxiv_2402_16062.schwarzBound`,
  `Papers.arxiv_2402_16062.schwarzBound_def`,
  `Papers.arxiv_2402_16062.schwarzBound_zero`,
  `Papers.arxiv_2402_16062.schwarzBound_nonneg`.
* `Papers.arxiv_2402_16062.schwarzExtremalBoundary`,
  `Papers.arxiv_2402_16062.schwarzExtremal`,
  `Papers.arxiv_2402_16062.isAlphaHarmonic_schwarzExtremal`,
  `Papers.arxiv_2402_16062.mapsTo_schwarzExtremal`,
  `Papers.arxiv_2402_16062.schwarzExtremal_zero`,
  `Papers.arxiv_2402_16062.schwarzExtremal_I_mul_ofReal_eq_schwarzBound`.
* `Papers.arxiv_2402_16062.theorem_three`,
  `Papers.arxiv_2402_16062.theorem_three_sharp`.
* `Papers.arxiv_2402_16062.schwarzBound_zero_left`,
  `Papers.arxiv_2402_16062.remark_one_four`,
  `Papers.arxiv_2402_16062.remark_one_four_sharp`.

## Source correspondence

* `main.tex` (`arXiv:2402.16062`):
  - Section 1, Theorem 1.3 (`\label{three}`, `L248–253`): `schwarzBound`, `theorem_three`,
    `theorem_three_sharp`.
  - Section 1, Remark 1.4 (`L254–256`): `schwarzBound_zero_left`, `remark_one_four`,
    `remark_one_four_sharp`.
  - Section 2, Proof of Theorem 1.3 (`\label{weneed}`, `L399–427`):
    `schwarzExtremal`, `mapsTo_schwarzExtremal`, `schwarzExtremal_I_mul_ofReal_eq_schwarzBound`,
    `theorem_three`.

## Formalization Notes

None in this module (in the proof text at `L418`, the source prints `(-2k)^k` where `(-2r)^k` is
intended in the binomial coefficient $a_k$).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Papers.arxiv_2402_16062

/-! ### 1. Hypergeometric Schwarz Bound -/

section SchwarzBound

/-- The sharp radial bound for the Schwarz lemma for $\alpha$-harmonic mappings (`arXiv:2402.16062`,
Theorem 1.3 `\label{three}`):
$$\frac{2(2+\alpha)\,r\,(1-r^2)^{1+\alpha}\,\Gamma(1+\alpha/2)^2}
  {(1+r^2)^{2+\alpha/2}\,\pi\,\Gamma(1+\alpha)}\,
  {}_3F_2\!\left(1,\,1+\frac{\alpha}{4},\,\frac{3}{2}+\frac{\alpha}{4};\,
    \frac{3}{2},\,\frac{3}{2};\,\frac{4r^2}{(1+r^2)^2}\right).$$ -/
def schwarzBound (α r : ℝ) : ℝ :=
  2 * (2 + α) * r * (1 - r ^ 2) ^ (1 + α) * Real.Gamma (1 + α / 2) ^ 2 /
    ((1 + r ^ 2) ^ (2 + α / 2) * π * Real.Gamma (1 + α)) *
    Hypergeometric.generalized ![1, 1 + α / 4, 3 / 2 + α / 4] ![3 / 2, 3 / 2]
      (4 * r ^ 2 / (1 + r ^ 2) ^ 2)

/-- Definitional expansion of `schwarzBound`. -/
theorem schwarzBound_def (α r : ℝ) :
    schwarzBound α r =
      2 * (2 + α) * r * (1 - r ^ 2) ^ (1 + α) * Real.Gamma (1 + α / 2) ^ 2 /
        ((1 + r ^ 2) ^ (2 + α / 2) * π * Real.Gamma (1 + α)) *
        Hypergeometric.generalized ![1, 1 + α / 4, 3 / 2 + α / 4] ![3 / 2, 3 / 2]
          (4 * r ^ 2 / (1 + r ^ 2) ^ 2) := by rfl

@[simp]
theorem schwarzBound_zero (α : ℝ) : schwarzBound α 0 = 0 := by
  simp [schwarzBound_def]

/-- Expression of the prefactor of `schwarzBound` in terms of `alphaPoissonNormConst`. -/
theorem schwarzBound_eq_alphaPoissonNormConst_mul (α r : ℝ) :
    schwarzBound α r =
      (alphaPoissonNormConst α * (2 * (2 + α) * r * (1 - r ^ 2) ^ (1 + α)) /
        (π * (1 + r ^ 2) ^ (2 + α / 2))) *
        Hypergeometric.generalized ![1, 1 + α / 4, 3 / 2 + α / 4] ![3 / 2, 3 / 2]
          (4 * r ^ 2 / (1 + r ^ 2) ^ 2) := by
  rw [schwarzBound_def, alphaPoissonNormConst_def]
  ring

/-- Nonnegativity of `schwarzBound α r` for $\alpha > -1$ and $r \in [0, 1)$. -/
theorem schwarzBound_nonneg {α r : ℝ} (hα : -1 < α) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ schwarzBound α r := by
  rw [schwarzBound_def, Hypergeometric.generalized_def]
  have h1mr : 0 < 1 - r ^ 2 := by nlinarith
  have h1pr : 0 < 1 + r ^ 2 := by positivity
  have hpref : 0 ≤ 2 * (2 + α) * r * (1 - r ^ 2) ^ (1 + α) * Real.Gamma (1 + α / 2) ^ 2 /
      ((1 + r ^ 2) ^ (2 + α / 2) * π * Real.Gamma (1 + α)) := by
    refine div_nonneg ?_ ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (by linarith)) hr0)
        (Real.rpow_nonneg h1mr.le _)) (sq_nonneg _)
    · exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos h1pr _).le Real.pi_pos.le)
        (Real.Gamma_pos_of_pos (by linarith)).le
  refine mul_nonneg hpref (tsum_nonneg fun k ↦ ?_)
  rw [Hypergeometric.generalizedCoeff_def]
  have hpoch_nn : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ (ascPochhammer ℝ k).eval x := fun hx ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine div_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (pow_nonneg (by positivity) k))
    (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ ↦ ?_))
  · fin_cases i <;> dsimp
    · exact hpoch_nn zero_le_one
    · exact hpoch_nn (by linarith)
    · exact hpoch_nn (by linarith)
  · fin_cases j <;> exact hpoch_nn (by norm_num)

end SchwarzBound

/-! ### 2. Extremal Mapping $U_\alpha$ and Series Evaluation -/

section ExtremalMapping

/-- Boundary datum of the Schwarz extremal $\alpha$-harmonic mapping: $+1$ on the upper semicircle
$\{\Im \zeta > 0\}$, $-1$ on the lower semicircle $\{\Im \zeta < 0\}$, and $0$ on $\{\pm 1\}$. -/
def schwarzExtremalBoundary (ζ : ℂ) : ℂ :=
  if 0 < ζ.im then 1 else if ζ.im < 0 then -1 else 0

/-- Definitional expansion of `schwarzExtremalBoundary`. -/
theorem schwarzExtremalBoundary_def (ζ : ℂ) :
    schwarzExtremalBoundary ζ = if 0 < ζ.im then 1 else if ζ.im < 0 then -1 else 0 := by rfl

/-- The extremal $\alpha$-harmonic self-mapping $U_\alpha = P_\alpha[\mathrm{sgn}(\Im \zeta)]$
of the unit disk (`arXiv:2402.16062`, proof of Theorem 1.3). -/
def schwarzExtremal (α : ℝ) (z : ℂ) : ℂ :=
  alphaPoissonIntegral α schwarzExtremalBoundary z

/-- Definitional expansion of `schwarzExtremal`. -/
theorem schwarzExtremal_def (α : ℝ) (z : ℂ) :
    schwarzExtremal α z = alphaPoissonIntegral α schwarzExtremalBoundary z := by rfl

private lemma measurable_schwarzExtremalBoundary : Measurable schwarzExtremalBoundary := by
  unfold schwarzExtremalBoundary
  refine Measurable.ite (measurableSet_lt measurable_const Complex.continuous_im.measurable)
    measurable_const ?_
  exact Measurable.ite (measurableSet_lt Complex.continuous_im.measurable measurable_const)
    measurable_const measurable_const

private lemma norm_schwarzExtremalBoundary_le_one (ζ : ℂ) :
    ‖schwarzExtremalBoundary ζ‖ ≤ 1 := by
  rw [schwarzExtremalBoundary_def]
  split_ifs <;> norm_num

/-- `schwarzExtremalBoundary` belongs to $L^\infty(\mathbb{T})$. -/
theorem memLp_top_schwarzExtremalBoundary : MemLp schwarzExtremalBoundary ⊤ unitCircleMeasure :=
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  MemLp.of_bound measurable_schwarzExtremalBoundary.aestronglyMeasurable 1
    (Eventually.of_forall norm_schwarzExtremalBoundary_le_one)

/-- `schwarzExtremalBoundary` is integrable with respect to `Complex.unitCircleMeasure`. -/
theorem integrable_schwarzExtremalBoundary : Integrable schwarzExtremalBoundary unitCircleMeasure :=
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  memLp_top_schwarzExtremalBoundary.integrable le_top

/-- The extremal mapping `schwarzExtremal α` is $\alpha$-harmonic on `Complex.openUnitDisk`. -/
theorem isAlphaHarmonic_schwarzExtremal (α : ℝ) : IsAlphaHarmonic α (schwarzExtremal α) :=
  isAlphaHarmonic_alphaPoissonIntegral α integrable_schwarzExtremalBoundary

private lemma schwarzExtremalBoundary_unitCircleParam_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) π) :
    schwarzExtremalBoundary (unitCircleParam t) = 1 := by
  have him : (unitCircleParam t).im = Real.sin t := by
    rw [unitCircleParam_def, mul_comm I]
    exact Complex.exp_ofReal_mul_I_im t
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  rw [schwarzExtremalBoundary_def, him]
  split_ifs
  rfl

private lemma schwarzExtremalBoundary_unitCircleParam_neg {t : ℝ}
    (ht : t ∈ Ioo π (2 * π)) : schwarzExtremalBoundary (unitCircleParam t) = -1 := by
  have him : (unitCircleParam t).im = Real.sin t := by
    rw [unitCircleParam_def, mul_comm I]
    exact Complex.exp_ofReal_mul_I_im t
  have hsin_neg : Real.sin t < 0 := by
    have h1 : Real.sin (t - π) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
    rw [Real.sin_sub_pi] at h1
    linarith
  rw [schwarzExtremalBoundary_def, him]
  split_ifs <;> first | rfl | linarith

private lemma intervalIntegral_split_pi_schwarz {F : ℝ → ℂ} (hF : Continuous F) :
    ∫ t in (0 : ℝ)..(2 * π), F t * schwarzExtremalBoundary (unitCircleParam t) =
      (∫ t in (0 : ℝ)..π, F t) - ∫ t in π..(2 * π), F t := by
  have hF_meas : Measurable (fun t : ℝ ↦ F t * schwarzExtremalBoundary (unitCircleParam t)) :=
    hF.measurable.mul (measurable_schwarzExtremalBoundary.comp measurable_unitCircleParam)
  have hdom : ∀ t : ℝ, ‖F t * schwarzExtremalBoundary (unitCircleParam t)‖ ≤ ‖F t‖ := fun t ↦ by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_schwarzExtremalBoundary_le_one _)
  have hint_0_pi : IntervalIntegrable
      (fun t : ℝ ↦ F t * schwarzExtremalBoundary (unitCircleParam t)) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    exact hF.integrableOn_Ioc.norm.mono' hF_meas.aestronglyMeasurable
      (Eventually.of_forall hdom)
  have hint_pi_2pi : IntervalIntegrable
      (fun t : ℝ ↦ F t * schwarzExtremalBoundary (unitCircleParam t)) volume π (2 * π) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
    exact hF.integrableOn_Ioc.norm.mono' hF_meas.aestronglyMeasurable
      (Eventually.of_forall hdom)
  have h1 : ∫ t in (0 : ℝ)..π, F t * schwarzExtremalBoundary (unitCircleParam t) =
      ∫ t in (0 : ℝ)..π, F t := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [schwarzExtremalBoundary_unitCircleParam_pos ht, mul_one]
  have h2 : ∫ t in π..(2 * π), F t * schwarzExtremalBoundary (unitCircleParam t) =
      -(∫ t in π..(2 * π), F t) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [schwarzExtremalBoundary_unitCircleParam_neg ht, mul_neg_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_pi hint_pi_2pi, h1, h2,
    sub_eq_add_neg]

/-- `schwarzExtremal α` vanishes at the origin: $U_\alpha(0) = 0$. -/
@[simp]
theorem schwarzExtremal_zero (α : ℝ) : schwarzExtremal α 0 = 0 := by
  rw [schwarzExtremal_def, alphaPoissonIntegral_eq_intervalIntegral]
  simp only [zero_mul, alphaPoissonKernel_zero]
  rw [intervalIntegral_split_pi_schwarz continuous_const]
  simp only [intervalIntegral.integral_const, sub_zero]
  have hpi : (2 * π - π : ℝ) = π := by ring
  rw [hpi, sub_self, smul_zero]

private lemma continuous_alphaPoissonKernel_mul_unitCircleParam_neg (α : ℝ)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    Continuous (fun t : ℝ ↦ (alphaPoissonKernel α (z * unitCircleParam (-t)) : ℂ)) := by
  refine Complex.continuous_ofReal.comp ?_
  have hcont : ContinuousOn (fun w : ℂ ↦ (alphaPoissonKernel α w : ℂ)) openUnitDisk :=
    (contDiffOn_alphaPoissonKernel α).continuousOn
  have hmaps : MapsTo (fun t : ℝ ↦ z * unitCircleParam (-t)) univ openUnitDisk := fun t _ ↦ by
    rw [mem_openUnitDisk_iff, norm_mul, norm_unitCircleParam, mul_one]
    exact mem_openUnitDisk_iff.mp hz
  exact Complex.continuous_re.comp (continuousOn_univ.mp (hcont.comp
    (continuous_const.mul (continuous_unitCircleParam.comp continuous_neg)).continuousOn hmaps))

/-- Explicit integral formula for `schwarzExtremal α z` for every $z \in \mathbb{D}$:
$$U_\alpha(z) = \frac{1}{2\pi}\left(\int_0^\pi K_\alpha(z e^{-it})\,dt -
  \int_\pi^{2\pi} K_\alpha(z e^{-it})\,dt\right).$$ -/
theorem schwarzExtremal_eq_ofReal_integral (α : ℝ) {z : ℂ} (hz : z ∈ openUnitDisk) :
    schwarzExtremal α z =
      (((2 * π)⁻¹ *
        ((∫ t in (0 : ℝ)..π, alphaPoissonKernel α (z * unitCircleParam (-t))) -
          ∫ t in π..(2 * π), alphaPoissonKernel α (z * unitCircleParam (-t))) : ℝ) : ℂ) := by
  rw [schwarzExtremal_def, alphaPoissonIntegral_eq_intervalIntegral,
    intervalIntegral_split_pi_schwarz (continuous_alphaPoissonKernel_mul_unitCircleParam_neg α hz),
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, Complex.real_smul]
  push_cast; ring

/-- The extremal mapping `schwarzExtremal α` maps `Complex.openUnitDisk` into itself for every
$\alpha > -1$. -/
theorem mapsTo_schwarzExtremal {α : ℝ} (hα : -1 < α) :
    MapsTo (schwarzExtremal α) openUnitDisk openUnitDisk := by
  intro z hz
  rw [mem_openUnitDisk_iff, schwarzExtremal_eq_ofReal_integral α hz, Complex.norm_real,
    Real.norm_eq_abs]
  have hKcont : Continuous (fun t : ℝ ↦ alphaPoissonKernel α (z * unitCircleParam (-t))) := by
    have h1 := continuous_alphaPoissonKernel_mul_unitCircleParam_neg α hz
    simpa [Function.comp_def] using Complex.continuous_re.comp h1
  have hKpos : ∀ t : ℝ, 0 < alphaPoissonKernel α (z * unitCircleParam (-t)) := fun t ↦
    alphaPoissonKernel_pos hα (by
      rw [mem_openUnitDisk_iff, norm_mul, norm_unitCircleParam, mul_one]
      exact mem_openUnitDisk_iff.mp hz)
  have hA_pos : 0 < ∫ t in (0 : ℝ)..π, alphaPoissonKernel α (z * unitCircleParam (-t)) :=
    intervalIntegral.integral_pos Real.pi_pos hKcont.continuousOn
      (fun t _ ↦ (hKpos t).le) ⟨0, left_mem_Icc.mpr Real.pi_pos.le, hKpos 0⟩
  have hB_pos : 0 < ∫ t in π..(2 * π), alphaPoissonKernel α (z * unitCircleParam (-t)) :=
    intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hKcont.continuousOn
      (fun t _ ↦ (hKpos t).le) ⟨π, left_mem_Icc.mpr (by linarith [Real.pi_pos]), hKpos π⟩
  have hsum : (2 * π)⁻¹ *
      ((∫ t in (0 : ℝ)..π, alphaPoissonKernel α (z * unitCircleParam (-t))) +
        ∫ t in π..(2 * π), alphaPoissonKernel α (z * unitCircleParam (-t))) ≤ 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hKcont.intervalIntegrable _ _) (hKcont.intervalIntegrable _ _),
      integral_alphaPoissonKernel_eq hα hz]
    exact alphaPoissonNormConst_mul_integral_le_one hα (norm_nonneg z)
      (mem_openUnitDisk_iff.mp hz).le
  have hdiff_lt : |(∫ t in (0 : ℝ)..π, alphaPoissonKernel α (z * unitCircleParam (-t))) -
      ∫ t in π..(2 * π), alphaPoissonKernel α (z * unitCircleParam (-t))| <
      (∫ t in (0 : ℝ)..π, alphaPoissonKernel α (z * unitCircleParam (-t))) +
        ∫ t in π..(2 * π), alphaPoissonKernel α (z * unitCircleParam (-t)) := by
    rw [abs_lt]; constructor <;> linarith
  have h2pi_inv_pos : (0 : ℝ) < (2 * π)⁻¹ := inv_pos.mpr Real.two_pi_pos
  rw [abs_mul, abs_of_pos h2pi_inv_pos]
  exact (mul_lt_mul_of_pos_left hdiff_lt h2pi_inv_pos).trans_le hsum

private lemma norm_one_sub_I_mul_r_mul_unitCircleParam_neg_sq (r t : ℝ) :
    ‖1 - (I * (r : ℂ)) * unitCircleParam (-t)‖ ^ 2 = 1 + r ^ 2 - 2 * r * Real.sin t := by
  rw [unitCircleParam_def, show I * ((-t : ℝ) : ℂ) = (-t : ℝ) * I by ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.sub_im, Complex.one_im,
    Complex.mul_im, Complex.add_im, Real.cos_neg, Real.sin_neg, mul_zero, sub_zero, zero_mul,
    add_zero, one_mul, zero_add, zero_sub, mul_neg]
  nlinarith [Real.sin_sq_add_cos_sq t]

private lemma integral_sin_pow_zero_pi (k : ℕ) :
    ∫ t in (0 : ℝ)..π, Real.sin t ^ k =
      Real.sqrt π * Real.Gamma ((1 + (k : ℝ)) / 2) / Real.Gamma (1 + (k : ℝ) / 2) := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.sin t ^ k) volume 0 (π / 2) :=
    (Real.continuous_sin.pow k).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.sin t ^ k) volume (π / 2) π :=
    (Real.continuous_sin.pow k).intervalIntegrable _ _
  have hsym : ∫ t in (π / 2)..π, Real.sin t ^ k = ∫ t in (0 : ℝ)..(π / 2), Real.sin t ^ k := by
    have hc := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ Real.sin t ^ k) π
      (a := (0 : ℝ)) (b := π / 2)
    simp only [Real.sin_pi_sub, sub_zero, show π - π / 2 = π / 2 by ring] at hc
    exact hc.symm
  have hcos : ∫ t in (0 : ℝ)..(π / 2), Real.sin t ^ k =
      ∫ s in (0 : ℝ)..(π / 2), (Real.cos s) ^ (k : ℝ) := by
    have hc := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ Real.cos s ^ k) (π / 2)
      (a := (0 : ℝ)) (b := π / 2)
    simp only [Real.cos_pi_div_two_sub, sub_zero, sub_self] at hc
    rw [hc]
    refine intervalIntegral.integral_congr fun s _ ↦ (Real.rpow_natCast _ k).symm
  have hbeta := Real.integral_cos_rpow_zero_pi_div_two (α := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hsym, ← two_mul, hcos, hbeta,
    ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  rw [show ((k : ℝ) + 1) / 2 = (1 + (k : ℝ)) / 2 by ring,
    show (1 + (k : ℝ)) / 2 + 1 / 2 = 1 + (k : ℝ) / 2 by ring]
  ring

private lemma integral_sin_pow_pi_two_pi (k : ℕ) :
    ∫ t in π..(2 * π), Real.sin t ^ k = (-1 : ℝ) ^ k * ∫ t in (0 : ℝ)..π, Real.sin t ^ k := by
  have hc := intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ Real.sin t ^ k) π
    (a := (0 : ℝ)) (b := π)
  simp only [zero_add, show π + π = 2 * π by ring, Real.sin_add_pi] at hc
  rw [← hc]
  have hpt : (fun t : ℝ ↦ (-Real.sin t) ^ k) = fun t ↦ (-1 : ℝ) ^ k * Real.sin t ^ k := by
    ext t; rw [neg_eq_neg_one_mul, mul_pow]
  rw [hpt, intervalIntegral.integral_const_mul]

private lemma odd_schwarz_gamma_ratio {α : ℝ} (hα : -1 < α) (m : ℕ) :
    Real.Gamma (1 + α / 2 + (2 * m + 1 : ℕ)) /
        (Real.Gamma (1 + α / 2) * ((2 * m + 1).factorial : ℝ)) *
      (Real.sqrt π * Real.Gamma ((1 + ((2 * m + 1 : ℕ) : ℝ)) / 2) /
        Real.Gamma (1 + ((2 * m + 1 : ℕ) : ℝ) / 2)) =
    (2 + α) *
      Hypergeometric.generalizedCoeff ![1, 1 + α / 4, 3 / 2 + α / 4] ![3 / 2, 3 / 2] 1 m := by
  have hGa_ne : Real.Gamma (1 + α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsqrt : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpoch_ne : ∀ k : ℕ, ∀ j : Fin 2,
      (ascPochhammer ℝ k).eval (![(3 / 2 : ℝ), 3 / 2] j) ≠ 0 := fun k j ↦ by
    have hpos : ∀ (x : ℝ), 0 < x → 0 < (ascPochhammer ℝ k).eval x := fun x hx ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_eval]
        exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hj : (0 : ℝ) < ![(3 / 2 : ℝ), 3 / 2] j := by fin_cases j <;> norm_num
    exact (hpos _ hj).ne'
  induction m with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Nat.cast_one, Nat.factorial_one, mul_one,
      Hypergeometric.generalizedCoeff_zero]
    rw [show (1 + α / 2 + 1 : ℝ) = (1 + α / 2) + 1 by ring, Real.Gamma_add_one (by linarith),
      show (1 + 1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, mul_one,
      show (1 + (1 : ℝ) / 2) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    have hGa_ne' : Real.Gamma (1 + α * (1 / 2)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2_ne : Real.Gamma ((2 + α) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hGa_ne', hsqrt]
  | succ m ih =>
    have hm1 : 0 < 1 + α / 2 + ((2 * m + 1 : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (2 * m + 1)]
    have hm2 : 0 < 1 + α / 2 + ((2 * m + 1 : ℕ) : ℝ) + 1 := by linarith
    have hG_num : Real.Gamma (1 + α / 2 + ((2 * (m + 1) + 1 : ℕ) : ℝ)) =
        (1 + α / 2 + ((2 * m + 1 : ℕ) : ℝ) + 1) * (1 + α / 2 + ((2 * m + 1 : ℕ) : ℝ)) *
          Real.Gamma (1 + α / 2 + ((2 * m + 1 : ℕ) : ℝ)) := by
      have heq : 1 + α / 2 + ((2 * (m + 1) + 1 : ℕ) : ℝ) =
          (1 + α / 2 + ((2 * m + 1 : ℕ) : ℝ) + 1) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one hm2.ne', Real.Gamma_add_one hm1.ne']; ring
    have hfac : ((2 * (m + 1) + 1).factorial : ℝ) =
        ((2 * m + 3 : ℝ) * (2 * m + 2)) * ((2 * m + 1).factorial : ℝ) := by
      have hsucc1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      have hsucc2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
      rw [hsucc1, Nat.factorial_succ, hsucc2, Nat.factorial_succ]
      push_cast; ring
    have hG_sin_num : Real.Gamma ((1 + ((2 * (m + 1) + 1 : ℕ) : ℝ)) / 2) =
        ((1 + ((2 * m + 1 : ℕ) : ℝ)) / 2) * Real.Gamma ((1 + ((2 * m + 1 : ℕ) : ℝ)) / 2) := by
      have heq : (1 + ((2 * (m + 1) + 1 : ℕ) : ℝ)) / 2 =
          (1 + ((2 * m + 1 : ℕ) : ℝ)) / 2 + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one (by positivity)]
    have hG_sin_den : Real.Gamma (1 + ((2 * (m + 1) + 1 : ℕ) : ℝ) / 2) =
        (1 + ((2 * m + 1 : ℕ) : ℝ) / 2) * Real.Gamma (1 + ((2 * m + 1 : ℕ) : ℝ) / 2) := by
      have heq : 1 + ((2 * (m + 1) + 1 : ℕ) : ℝ) / 2 =
          (1 + ((2 * m + 1 : ℕ) : ℝ) / 2) + 1 := by push_cast; ring
      rw [heq, Real.Gamma_add_one (by positivity)]
    have hcoeff_succ :
        Hypergeometric.generalizedCoeff ![1, 1 + α / 4, 3 / 2 + α / 4] ![3 / 2, 3 / 2] 1 (m + 1) =
          (((1 + (m : ℝ)) * (1 + α / 4 + (m : ℝ)) * (3 / 2 + α / 4 + (m : ℝ))) /
            ((m + 1 : ℝ) * ((3 / 2 + (m : ℝ)) * (3 / 2 + (m : ℝ))))) *
          Hypergeometric.generalizedCoeff ![1, 1 + α / 4, 3 / 2 + α / 4] ![3 / 2, 3 / 2] 1 m := by
      have hrec := Hypergeometric.generalizedCoeff_succ
        ![(1 : ℝ), 1 + α / 4, 3 / 2 + α / 4] ![3 / 2, 3 / 2] 1 m
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))) (hpoch_ne (m + 1))
      simpa only [Fin.prod_univ_three, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
        using hrec
    have hstep_lhs :
        Real.Gamma (1 + α / 2 + (2 * (m + 1) + 1 : ℕ)) /
            (Real.Gamma (1 + α / 2) * ((2 * (m + 1) + 1).factorial : ℝ)) *
          (Real.sqrt π * Real.Gamma ((1 + ((2 * (m + 1) + 1 : ℕ) : ℝ)) / 2) /
            Real.Gamma (1 + ((2 * (m + 1) + 1 : ℕ) : ℝ) / 2)) =
        (((1 + (m : ℝ)) * (1 + α / 4 + (m : ℝ)) * (3 / 2 + α / 4 + (m : ℝ))) /
            ((m + 1 : ℝ) * ((3 / 2 + (m : ℝ)) * (3 / 2 + (m : ℝ))))) *
          (Real.Gamma (1 + α / 2 + (2 * m + 1 : ℕ)) /
            (Real.Gamma (1 + α / 2) * ((2 * m + 1).factorial : ℝ)) *
          (Real.sqrt π * Real.Gamma ((1 + ((2 * m + 1 : ℕ) : ℝ)) / 2) /
            Real.Gamma (1 + ((2 * m + 1 : ℕ) : ℝ) / 2))) := by
      rw [hG_num, hfac, hG_sin_num, hG_sin_den]
      have hfac_ne : ((2 * m + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hGs_ne : Real.Gamma (1 + ((2 * m + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hm1_ne : (m + 1 : ℝ) ≠ 0 := by positivity
      have h32_ne : (3 / 2 + (m : ℝ)) ≠ 0 := by positivity
      have h2m2_ne : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      have h2m3_ne : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
      have h1_2m_ne : (1 + ((2 * m + 1 : ℕ) : ℝ) / 2) ≠ 0 := by positivity
      push_cast
      field_simp [hGa_ne, hfac_ne, hGs_ne, hm1_ne, h32_ne, h2m2_ne, h2m3_ne, h1_2m_ne]
      ring
    rw [hstep_lhs, ih, hcoeff_succ]; ring

/-- Exact hypergeometric evaluation of `schwarzExtremal α (I * r)` on the positive imaginary
radius $r \in [0, 1)$ (`arXiv:2402.16062`, proof of Theorem 1.3 `\label{weneed1}`–`L426`). -/
theorem schwarzExtremal_I_mul_ofReal_eq_schwarzBound {α r : ℝ} (hα : -1 < α)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    schwarzExtremal α (I * (r : ℂ)) = (schwarzBound α r : ℂ) := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · simp
  have hz : I * (r : ℂ) ∈ openUnitDisk := by
    rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    exact hr1
  have h1mr_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1pr_pos : 0 < 1 + r ^ 2 := by positivity
  set a : ℝ := 1 + α / 2
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  set u : ℝ := 2 * r / (1 + r ^ 2)
  have hu_pos : 0 < u := by positivity
  have hu_lt : u < 1 := by
    rw [div_lt_one h1pr_pos]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
  let c : ℕ → ℝ := fun k ↦ Real.Gamma (a + k) / (Real.Gamma a * (k.factorial : ℝ)) * u ^ k
  have hc_sum : Summable c := (Real.hasSum_negBinom ha_pos hu_pos.le hu_lt).summable
  let F : ℕ → ℝ → ℝ := fun k t ↦ c k * Real.sin t ^ k
  have hint_sum : ∀ {x y : ℝ}, x ≤ y →
      HasSum (fun k : ℕ ↦ ∫ t in x..y, F k t)
        (∫ t in x..y, (1 - u * Real.sin t) ^ (-a)) := fun {x y} hxy ↦ by
    let μ : Measure ℝ := volume.restrict (Ioc x y)
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ := fun k ↦
      (continuous_const.mul (Real.continuous_sin.pow k)).aestronglyMeasurable
    have h_bound : ∀ k : ℕ, ∀ᵐ t ∂μ, ‖F k t‖ ≤ c k := fun k ↦ Eventually.of_forall fun t ↦ by
      dsimp only [F, c]
      have hck : 0 ≤ Real.Gamma (a + k) / (Real.Gamma a * (k.factorial : ℝ)) * u ^ k :=
        mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (mul_nonneg (Real.Gamma_pos_of_pos ha_pos).le (Nat.cast_nonneg _)))
          (pow_nonneg hu_pos.le k)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hck, abs_pow]
      exact mul_le_of_le_one_right hck (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t))
    have h_hasSum : ∀ᵐ t ∂μ, HasSum (fun k : ℕ ↦ F k t) ((1 - u * Real.sin t) ^ (-a)) :=
      Eventually.of_forall fun t ↦ by
        have ht_abs : |u * Real.sin t| < 1 := by
          rw [abs_mul, abs_of_pos hu_pos]
          exact (mul_le_of_le_one_right hu_pos.le (Real.abs_sin_le_one t)).trans_lt hu_lt
        have hhs := Real.hasSum_negBinom_of_abs_lt_one ha_pos ht_abs
        refine hhs.congr_fun fun k ↦ ?_
        dsimp only [F, c]; rw [mul_pow]; ring
    have hres := MeasureTheory.hasSum_integral_of_dominated_convergence (fun k _ ↦ c k) hF_meas
      h_bound (Eventually.of_forall fun _ ↦ hc_sum) (integrable_const _) h_hasSum
    simpa only [μ, ← intervalIntegral.integral_of_le hxy] using hres
  have hs1 := hint_sum Real.pi_pos.le
  have hs2 := hint_sum (by linarith [Real.pi_pos] : π ≤ 2 * π)
  set pref : ℝ := alphaPoissonNormConst α * (1 - r ^ 2) ^ (1 + α) / (1 + r ^ 2) ^ a
  have hker_eq : ∀ t : ℝ, alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) =
      pref * (1 - u * Real.sin t) ^ (-a) := fun t ↦ by
    have h1mu : 0 < 1 - u * Real.sin t := by
      have hle : |u * Real.sin t| < 1 := by
        rw [abs_mul, abs_of_pos hu_pos]
        exact (mul_le_of_le_one_right hu_pos.le (Real.abs_sin_le_one t)).trans_lt hu_lt
      linarith [(abs_lt.mp hle).2]
    have hnorm_z : ‖(I * (r : ℂ)) * unitCircleParam (-t)‖ = r := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0, norm_unitCircleParam, mul_one]
    have hden_sq : ‖1 - (I * (r : ℂ)) * unitCircleParam (-t)‖ ^ (α + 2) =
        (1 + r ^ 2 - 2 * r * Real.sin t) ^ a := by
      rw [show α + 2 = (2 : ℝ) * ((α + 2) / 2) by ring, Real.rpow_mul (norm_nonneg _),
        Real.rpow_two, norm_one_sub_I_mul_r_mul_unitCircleParam_neg_sq]
      congr 1; simp only [a]; ring
    have hprod : 1 + r ^ 2 - 2 * r * Real.sin t = (1 + r ^ 2) * (1 - u * Real.sin t) := by
      dsimp only [u]; field_simp [h1pr_pos.ne']
    rw [alphaPoissonKernel_def, hnorm_z, hden_sq, hprod, Real.mul_rpow h1pr_pos.le h1mu.le,
      Real.rpow_neg h1mu.le, div_eq_mul_inv, show α + 1 = 1 + α by ring]
    dsimp only [pref]; ring
  have hU_hasSum : HasSum
      (fun k : ℕ ↦ (2 * π)⁻¹ * pref * ((∫ t in (0 : ℝ)..π, F k t) - ∫ t in π..(2 * π), F k t))
      (schwarzExtremal α (I * (r : ℂ))).re := by
    have hre : (schwarzExtremal α (I * (r : ℂ))).re = (2 * π)⁻¹ * pref *
        ((∫ t in (0 : ℝ)..π, (1 - u * Real.sin t) ^ (-a)) -
          ∫ t in π..(2 * π), (1 - u * Real.sin t) ^ (-a)) := by
      rw [schwarzExtremal_eq_ofReal_integral α hz, Complex.ofReal_re]
      simp_rw [hker_eq, intervalIntegral.integral_const_mul]
      ring
    rw [hre]
    exact (hs1.sub hs2).mul_left ((2 * π)⁻¹ * pref)
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun m₁ m₂ h ↦ by
    dsimp only at h; omega
  have hsupp : ∀ k : ℕ, k ∉ Set.range (fun m : ℕ ↦ 2 * m + 1) →
      (2 * π)⁻¹ * pref * ((∫ t in (0 : ℝ)..π, F k t) - ∫ t in π..(2 * π), F k t) = 0 := by
    intro k hk
    have hF_int : ∀ x y : ℝ, ∫ t in x..y, F k t = c k * ∫ t in x..y, Real.sin t ^ k := fun x y ↦
      intervalIntegral.integral_const_mul _ _
    rw [hF_int, hF_int, integral_sin_pow_pi_two_pi]
    have heven : Even k := by
      rcases Nat.even_or_odd k with he | ⟨m, rfl⟩
      · exact he
      · exact absurd ⟨m, rfl⟩ hk
    rw [heven.neg_one_pow]
    ring
  have hodd_sum := (hinj.hasSum_iff hsupp).mpr hU_hasSum
  set P : ℝ := 2 * (2 + α) * r * (1 - r ^ 2) ^ (1 + α) * Real.Gamma (1 + α / 2) ^ 2 /
    ((1 + r ^ 2) ^ (2 + α / 2) * π * Real.Gamma (1 + α))
  have hP_ne : P ≠ 0 := by
    dsimp only [P]
    refine div_ne_zero ?_ ?_
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by linarith))
        hrpos.ne') (Real.rpow_pos_of_pos h1mr_pos _).ne')
        (pow_ne_zero 2 (Real.Gamma_pos_of_pos (by linarith)).ne')
    · exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos h1pr_pos _).ne' Real.pi_ne_zero)
        (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hodd_eq : ∀ m : ℕ,
      (2 * π)⁻¹ * pref *
          ((∫ t in (0 : ℝ)..π, F (2 * m + 1) t) - ∫ t in π..(2 * π), F (2 * m + 1) t) =
        P * Hypergeometric.generalizedCoeff ![1, 1 + α / 4, 3 / 2 + α / 4] ![3 / 2, 3 / 2]
          (4 * r ^ 2 / (1 + r ^ 2) ^ 2) m := fun m ↦ by
    have hF_int : ∀ x y : ℝ,
        ∫ t in x..y, F (2 * m + 1) t = c (2 * m + 1) * ∫ t in x..y, Real.sin t ^ (2 * m + 1) :=
      fun x y ↦ intervalIntegral.integral_const_mul _ _
    rw [hF_int, hF_int, integral_sin_pow_pi_two_pi, Odd.neg_one_pow ⟨m, rfl⟩,
      integral_sin_pow_zero_pi]
    dsimp only [c, pref]
    have hrat := odd_schwarz_gamma_ratio hα m
    have hgen_pow :
        Hypergeometric.generalizedCoeff ![1, 1 + α / 4, 3 / 2 + α / 4] ![3 / 2, 3 / 2]
            (4 * r ^ 2 / (1 + r ^ 2) ^ 2) m =
          Hypergeometric.generalizedCoeff ![1, 1 + α / 4, 3 / 2 + α / 4] ![3 / 2, 3 / 2] 1 m *
            (4 * r ^ 2 / (1 + r ^ 2) ^ 2) ^ m := by
      simp only [Hypergeometric.generalizedCoeff_def, one_pow, mul_one]; ring
    have hu_pow : u ^ (2 * m + 1) = (2 * r / (1 + r ^ 2)) * (4 * r ^ 2 / (1 + r ^ 2) ^ 2) ^ m := by
      dsimp only [u]; rw [pow_succ', pow_mul, div_pow]; ring
    have hrpow_step : (1 + r ^ 2) ^ (2 + α / 2) = (1 + r ^ 2) ^ a * (1 + r ^ 2) := by
      rw [show (2 : ℝ) + α / 2 = a + 1 by dsimp only [a]; ring, Real.rpow_add h1pr_pos,
        Real.rpow_one]
    calc (2 * π)⁻¹ * (alphaPoissonNormConst α * (1 - r ^ 2) ^ (1 + α) / (1 + r ^ 2) ^ a) *
          (Real.Gamma (a + ↑(2 * m + 1)) / (Real.Gamma a * ((2 * m + 1).factorial : ℝ)) *
              u ^ (2 * m + 1) *
              (Real.sqrt π * Real.Gamma ((1 + ↑(2 * m + 1)) / 2) /
                Real.Gamma (1 + ↑(2 * m + 1) / 2)) -
            Real.Gamma (a + ↑(2 * m + 1)) / (Real.Gamma a * ((2 * m + 1).factorial : ℝ)) *
              u ^ (2 * m + 1) * (-1 * (Real.sqrt π * Real.Gamma ((1 + ↑(2 * m + 1)) / 2) /
                Real.Gamma (1 + ↑(2 * m + 1) / 2))))
        = (alphaPoissonNormConst α * (1 - r ^ 2) ^ (1 + α) / (π * (1 + r ^ 2) ^ a)) *
            (Real.Gamma (a + ↑(2 * m + 1)) / (Real.Gamma a * ((2 * m + 1).factorial : ℝ)) *
              (Real.sqrt π * Real.Gamma ((1 + ↑(2 * m + 1)) / 2) /
                Real.Gamma (1 + ↑(2 * m + 1) / 2))) * u ^ (2 * m + 1) := by ring
      _ = (alphaPoissonNormConst α * (1 - r ^ 2) ^ (1 + α) / (π * (1 + r ^ 2) ^ a)) *
            ((2 + α) * Hypergeometric.generalizedCoeff ![1, 1 + α / 4, 3 / 2 + α / 4]
              ![3 / 2, 3 / 2] 1 m) * ((2 * r / (1 + r ^ 2)) *
              (4 * r ^ 2 / (1 + r ^ 2) ^ 2) ^ m) := by rw [hrat, hu_pow]
      _ = P * Hypergeometric.generalizedCoeff ![1, 1 + α / 4, 3 / 2 + α / 4] ![3 / 2, 3 / 2]
            (4 * r ^ 2 / (1 + r ^ 2) ^ 2) m := by
          rw [hgen_pow]; dsimp only [P]; rw [alphaPoissonNormConst_def, hrpow_step]
          have h1pra_ne : (1 + r ^ 2) ^ a ≠ 0 := (Real.rpow_pos_of_pos h1pr_pos _).ne'
          have hG_ne : Real.Gamma (1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
          field_simp [h1pr_pos.ne', h1pra_ne, hG_ne, Real.pi_ne_zero]
  have hgen_hasSum : HasSum
      (Hypergeometric.generalizedCoeff ![1, 1 + α / 4, 3 / 2 + α / 4] ![3 / 2, 3 / 2]
        (4 * r ^ 2 / (1 + r ^ 2) ^ 2))
      ((schwarzExtremal α (I * (r : ℂ))).re / P) := by
    have h1 := hodd_sum.congr_fun fun m ↦ (hodd_eq m).symm
    have h2 := h1.mul_left P⁻¹
    rw [show (schwarzExtremal α (I * (r : ℂ))).re / P =
        P⁻¹ * (schwarzExtremal α (I * (r : ℂ))).re by ring]
    refine h2.congr_fun fun m ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hP_ne, one_mul]
  have hre_eq : (schwarzExtremal α (I * (r : ℂ))).re = schwarzBound α r := by
    rw [schwarzBound_def, Hypergeometric.generalized_def, hgen_hasSum.tsum_eq]
    change _ = P * ((schwarzExtremal α (I * (r : ℂ))).re / P)
    field_simp [hP_ne]
  rw [schwarzExtremal_eq_ofReal_integral α hz] at hre_eq ⊢
  simp only [Complex.ofReal_re] at hre_eq
  rw [hre_eq]

end ExtremalMapping

/-! ### 3. Schwarz Lemma (Theorem 1.3) and Harmonic Limit (Remark 1.4) -/

section TheoremThreeAndRemark

/-- Schwarz lemma for $\alpha$-harmonic mappings (`arXiv:2402.16062`, Theorem 1.3 `\label{three}`):
if $\alpha > -1$, $f$ is $\alpha$-harmonic on $\mathbb{D}$, $f(\mathbb{D}) \subseteq \mathbb{D}$,
and $f(0) = 0$, then for every $z \in \mathbb{D}$, $|f(z)| \le \text{schwarzBound}(\alpha, |z|)$. -/
theorem theorem_three {α : ℝ} (hα : -1 < α) {f : ℂ → ℂ} (hf : IsAlphaHarmonic α f)
    (hmaps : MapsTo f openUnitDisk openUnitDisk) (hf0 : f 0 = 0)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖f z‖ ≤ schwarzBound α ‖z‖ := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  by_cases hfz : f z = 0
  · rw [hfz, norm_zero]
    exact schwarzBound_nonneg hα hr0 hr1
  have hzne : z ≠ 0 := fun h ↦ hfz (h ▸ hf0)
  have hrpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  set r : ℝ := ‖z‖
  set c1 : ℂ := (‖f z‖ : ℂ) / f z
  have hc1 : ‖c1‖ = 1 := by
    dsimp only [c1]
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hfz)]
  set c2 : ℂ := z / (I * (r : ℂ))
  have hc2_den : I * (r : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr hrpos.ne')
  have hc2 : ‖c2‖ = 1 := by
    dsimp only [c2]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0, div_self hrpos.ne']
  let g : ℂ → ℂ := fun w ↦ (((c1 * f (w * c2)).re : ℝ) : ℂ)
  have hg : IsAlphaHarmonic α g := ((hf.comp_mul_unit hc2).smul c1).re
  have hg_real : ∀ w ∈ openUnitDisk, (g w).im = 0 := fun _ _ ↦ Complex.ofReal_im _
  have hg_bound : ∀ w ∈ openUnitDisk, |(g w).re| ≤ 1 := fun w hw ↦ by
    have hwc2 : w * c2 ∈ openUnitDisk := by
      rw [mem_openUnitDisk_iff, norm_mul, hc2, mul_one]
      exact mem_openUnitDisk_iff.mp hw
    have hf_lt : ‖f (w * c2)‖ < 1 := mem_openUnitDisk_iff.mp (hmaps hwc2)
    have h1 : |(g w).re| ≤ ‖c1 * f (w * c2)‖ := by
      simpa [g] using Complex.abs_re_le_norm (c1 * f (w * c2))
    rw [norm_mul, hc1, one_mul] at h1
    exact h1.trans hf_lt.le
  obtain ⟨uStar, hu_sm, hu_bound, hu_repr⟩ :=
    exists_real_boundary_alphaPoissonIntegral_of_bounded hα zero_le_one hg hg_real hg_bound
  have hu_int : Integrable (fun t : ℝ ↦ uStar (unitCircleParam t))
      (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
    have hsm := aestronglyMeasurable_unitCircleMeasure_iff.mp hu_sm
    exact (integrableOn_const (C := (1 : ℝ))
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      hsm (Eventually.of_forall fun t ↦ by simpa using hu_bound (unitCircleParam t))
  have hu_int_0_pi : IntervalIntegrable (fun t : ℝ ↦ uStar (unitCircleParam t)) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    exact hu_int.mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc_right (by linarith [Real.pi_pos])) le_rfl)
  have hu_int_pi_2pi :
      IntervalIntegrable (fun t : ℝ ↦ uStar (unitCircleParam t)) volume π (2 * π) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
    exact hu_int.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_left Real.pi_pos.le) le_rfl)
  have hu_sum_zero : (∫ t in (0 : ℝ)..π, uStar (unitCircleParam t)) +
      ∫ t in π..(2 * π), uStar (unitCircleParam t) = 0 := by
    have hg0 : g 0 = 0 := by simp [g, hf0]
    have hpoi0 := hu_repr 0 (by rw [mem_openUnitDisk_iff, norm_zero]; exact zero_lt_one)
    rw [hg0, alphaPoissonIntegral_zero_arg, integral_unitCircleMeasure_eq, Complex.real_smul]
      at hpoi0
    have h2pi_ne : (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero Real.two_pi_pos.ne')
    have hc_ne : (alphaPoissonNormConst α : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (alphaPoissonNormConst_ne_zero hα)
    have hint0 : ∫ t in (0 : ℝ)..(2 * π), (uStar (unitCircleParam t) : ℂ) = 0 := by
      have h1 := mul_eq_zero.mp hpoi0.symm |>.resolve_left hc_ne
      exact mul_eq_zero.mp h1 |>.resolve_left h2pi_ne
    rw [intervalIntegral.integral_ofReal] at hint0
    have hint_real : ∫ t in (0 : ℝ)..(2 * π), uStar (unitCircleParam t) = 0 :=
      Complex.ofReal_injective hint0
    rwa [intervalIntegral.integral_add_adjacent_intervals hu_int_0_pi hu_int_pi_2pi]
  have hir_mem : I * (r : ℂ) ∈ openUnitDisk := by
    rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    exact hr1
  have hKcont : Continuous (fun t : ℝ ↦
      alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t))) := by
    have h1 := continuous_alphaPoissonKernel_mul_unitCircleParam_neg α hir_mem
    simpa [Function.comp_def] using Complex.continuous_re.comp h1
  have hKu_int : ∀ {x y : ℝ}, x ≤ y → 0 ≤ x → y ≤ 2 * π →
      IntervalIntegrable (fun t : ℝ ↦
        alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
          uStar (unitCircleParam t)) volume x y := fun {x y} hxy hx0 hy2 ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    obtain ⟨M, hM⟩ := isCompact_Icc (a := x) (b := y) |>.exists_bound_of_continuousOn
      hKcont.continuousOn
    refine ((hu_int.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hx0 hy2)
        le_rfl)).norm.const_mul M).mono'
      (hKcont.aestronglyMeasurable.mul
        ((aestronglyMeasurable_unitCircleMeasure_iff.mp hu_sm).mono_measure
          (Measure.restrict_mono (Ioc_subset_Ioc hx0 hy2) le_rfl))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)
  have hfz_eq : ‖f z‖ = (2 * π)⁻¹ *
      ((∫ t in (0 : ℝ)..π, alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
          uStar (unitCircleParam t)) +
        ∫ t in π..(2 * π), alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
          uStar (unitCircleParam t)) := by
    have h1 : g (I * (r : ℂ)) = (‖f z‖ : ℂ) := by
      dsimp only [g]
      have hmul : (I * (r : ℂ)) * c2 = z := by
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
        dsimp only [c2]; field_simp [I_ne_zero, hr_ne]
      rw [hmul, show c1 * f z = (‖f z‖ : ℂ) by dsimp only [c1]; field_simp [hfz]]
      simp
    have h2 := hu_repr (I * (r : ℂ)) hir_mem
    rw [h1, alphaPoissonIntegral_eq_intervalIntegral] at h2
    have hsplit_int := intervalIntegral.integral_add_adjacent_intervals
      (hKu_int Real.pi_pos.le le_rfl (by linarith [Real.pi_pos]))
      (hKu_int (by linarith [Real.pi_pos]) Real.pi_pos.le le_rfl)
    have h2' : (‖f z‖ : ℂ) = (((2 * π)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
          uStar (unitCircleParam t) : ℝ) : ℂ) := by
      convert h2 using 1
      simp_rw [← Complex.ofReal_mul, intervalIntegral.integral_ofReal, Complex.real_smul]
      push_cast; rfl
    have hreal := Complex.ofReal_injective h2'
    rwa [← hsplit_int] at hreal
  set a : ℝ := 1 + α / 2
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have h1mr_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1pr_pos : 0 < 1 + r ^ 2 := by positivity
  set C : ℝ := alphaPoissonNormConst α * (1 - r ^ 2) ^ (1 + α) / (1 + r ^ 2) ^ a
  have hC_pos : 0 < C := div_pos (mul_pos (alphaPoissonNormConst_pos hα)
    (Real.rpow_pos_of_pos h1mr_pos _)) (Real.rpow_pos_of_pos h1pr_pos _)
  have hC_def : C = alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-0)) := by
    have hnorm0 : ‖(I * (r : ℂ)) * unitCircleParam (-0)‖ = r := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0, norm_unitCircleParam, mul_one]
    have hden0 : ‖1 - (I * (r : ℂ)) * unitCircleParam (-0)‖ ^ (α + 2) = (1 + r ^ 2) ^ a := by
      rw [show α + 2 = (2 : ℝ) * ((α + 2) / 2) by ring, Real.rpow_mul (norm_nonneg _),
        Real.rpow_two, norm_one_sub_I_mul_r_mul_unitCircleParam_neg_sq, Real.sin_zero, mul_zero,
        sub_zero]
      congr 1; simp only [a]; ring
    rw [alphaPoissonKernel_def, hnorm0, hden0, show α + 1 = 1 + α by ring]
  have hK_ge_on_0_pi : ∀ t ∈ Icc (0 : ℝ) π,
      C ≤ alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) := fun t ht ↦ by
    have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    have hpos_den : 0 < 1 + r ^ 2 - 2 * r * Real.sin t := by
      nlinarith [Real.sin_le_one t, sq_nonneg (1 - r)]
    have hden_le : (1 + r ^ 2 - 2 * r * Real.sin t) ^ a ≤ (1 + r ^ 2) ^ a :=
      Real.rpow_le_rpow hpos_den.le (by nlinarith [mul_nonneg hr0 hsin]) ha_pos.le
    have hnorm_z : ‖(I * (r : ℂ)) * unitCircleParam (-t)‖ = r := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0, norm_unitCircleParam, mul_one]
    have hden_eq : ‖1 - (I * (r : ℂ)) * unitCircleParam (-t)‖ ^ (α + 2) =
        (1 + r ^ 2 - 2 * r * Real.sin t) ^ a := by
      rw [show α + 2 = (2 : ℝ) * ((α + 2) / 2) by ring, Real.rpow_mul (norm_nonneg _),
        Real.rpow_two, norm_one_sub_I_mul_r_mul_unitCircleParam_neg_sq]
      congr 1; simp only [a]; ring
    rw [alphaPoissonKernel_def, hnorm_z, hden_eq, show α + 1 = 1 + α by ring]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (alphaPoissonNormConst_pos hα).le (Real.rpow_nonneg h1mr_pos.le _))
      (Real.rpow_pos_of_pos hpos_den _) hden_le
  have hK_le_on_pi_2pi : ∀ t ∈ Icc π (2 * π),
      alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) ≤ C := fun t ht ↦ by
    have hsin : Real.sin t ≤ 0 := by
      have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1] : 0 ≤ t - π)
        (by linarith [ht.2] : t - π ≤ π)
      rw [Real.sin_sub_pi] at h1; linarith
    have hden_ge : (1 + r ^ 2) ^ a ≤ (1 + r ^ 2 - 2 * r * Real.sin t) ^ a :=
      Real.rpow_le_rpow h1pr_pos.le (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hr0 hsin])
        ha_pos.le
    have hnorm_z : ‖(I * (r : ℂ)) * unitCircleParam (-t)‖ = r := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0, norm_unitCircleParam, mul_one]
    have hden_eq : ‖1 - (I * (r : ℂ)) * unitCircleParam (-t)‖ ^ (α + 2) =
        (1 + r ^ 2 - 2 * r * Real.sin t) ^ a := by
      rw [show α + 2 = (2 : ℝ) * ((α + 2) / 2) by ring, Real.rpow_mul (norm_nonneg _),
        Real.rpow_two, norm_one_sub_I_mul_r_mul_unitCircleParam_neg_sq]
      congr 1; simp only [a]; ring
    rw [alphaPoissonKernel_def, hnorm_z, hden_eq, show α + 1 = 1 + α by ring]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (alphaPoissonNormConst_pos hα).le (Real.rpow_nonneg h1mr_pos.le _))
      (Real.rpow_pos_of_pos h1pr_pos _) hden_ge
  have hle_0_pi : ∫ t in (0 : ℝ)..π,
      alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
        (uStar (unitCircleParam t) - 1) ≤
      ∫ t in (0 : ℝ)..π, C * (uStar (unitCircleParam t) - 1) := by
    have hint_lhs : IntervalIntegrable (fun t : ℝ ↦
        alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
          (uStar (unitCircleParam t) - 1)) volume 0 π := by
      rw [show (fun t : ℝ ↦ alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
          (uStar (unitCircleParam t) - 1)) =
          fun t ↦ alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
            uStar (unitCircleParam t) -
            alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) by ext t; ring]
      exact (hKu_int Real.pi_pos.le le_rfl (by linarith [Real.pi_pos])).sub
        (hKcont.intervalIntegrable _ _)
    refine intervalIntegral.integral_mono_on Real.pi_pos.le hint_lhs
      ((hu_int_0_pi.sub intervalIntegrable_const).const_mul C) fun t ht ↦ ?_
    have hnonpos : uStar (unitCircleParam t) - 1 ≤ 0 := by
      linarith [(abs_le.mp (hu_bound (unitCircleParam t))).2]
    nlinarith [hK_ge_on_0_pi t ht]
  have hle_pi_2pi : ∫ t in π..(2 * π),
      alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
        (1 + uStar (unitCircleParam t)) ≤
      ∫ t in π..(2 * π), C * (1 + uStar (unitCircleParam t)) := by
    have hint_lhs : IntervalIntegrable (fun t : ℝ ↦
        alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
          (1 + uStar (unitCircleParam t))) volume π (2 * π) := by
      rw [show (fun t : ℝ ↦ alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
          (1 + uStar (unitCircleParam t))) =
          fun t ↦ alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) +
            alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
              uStar (unitCircleParam t) by ext t; ring]
      exact (hKcont.intervalIntegrable _ _).add
        (hKu_int (by linarith [Real.pi_pos]) Real.pi_pos.le le_rfl)
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_lhs
      ((intervalIntegrable_const.add hu_int_pi_2pi).const_mul C) fun t ht ↦ ?_
    have hnonneg : 0 ≤ 1 + uStar (unitCircleParam t) := by
      linarith [(abs_le.mp (hu_bound (unitCircleParam t))).1]
    exact mul_le_mul_of_nonneg_right (hK_le_on_pi_2pi t ht) hnonneg
  have hsub_pt1 : (fun t : ℝ ↦ alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
        (uStar (unitCircleParam t) - 1)) =
      fun t ↦ alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
        uStar (unitCircleParam t) -
        alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) := by ext t; ring
  have hsub_pt2 : (fun t : ℝ ↦ alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
        (1 + uStar (unitCircleParam t))) =
      fun t ↦ alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) +
        alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
          uStar (unitCircleParam t) := by ext t; ring
  rw [hsub_pt1, intervalIntegral.integral_sub
        (hKu_int Real.pi_pos.le le_rfl (by linarith [Real.pi_pos]))
        (hKcont.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hu_int_0_pi intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle_0_pi
  rw [hsub_pt2, intervalIntegral.integral_add (hKcont.intervalIntegrable _ _)
        (hKu_int (by linarith [Real.pi_pos]) Real.pi_pos.le le_rfl),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const hu_int_pi_2pi,
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      show 2 * π - π = π by ring] at hle_pi_2pi
  have hcomb : (∫ t in (0 : ℝ)..π, alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
        uStar (unitCircleParam t)) +
      (∫ t in π..(2 * π), alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) *
        uStar (unitCircleParam t)) ≤
      (∫ t in (0 : ℝ)..π, alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t))) -
        ∫ t in π..(2 * π), alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t)) := by
    have hsumC : C * ((∫ t in (0 : ℝ)..π, uStar (unitCircleParam t)) - π) +
        C * (π + ∫ t in π..(2 * π), uStar (unitCircleParam t)) = 0 := by
      calc C * ((∫ t in (0 : ℝ)..π, uStar (unitCircleParam t)) - π) +
            C * (π + ∫ t in π..(2 * π), uStar (unitCircleParam t))
          = C * ((∫ t in (0 : ℝ)..π, uStar (unitCircleParam t)) +
              ∫ t in π..(2 * π), uStar (unitCircleParam t)) := by ring
        _ = 0 := by rw [hu_sum_zero, mul_zero]
    linarith
  have hU_eq : schwarzBound α r = (2 * π)⁻¹ *
      ((∫ t in (0 : ℝ)..π, alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t))) -
        ∫ t in π..(2 * π), alphaPoissonKernel α ((I * (r : ℂ)) * unitCircleParam (-t))) := by
    have h1 := schwarzExtremal_I_mul_ofReal_eq_schwarzBound hα hr0 hr1
    rw [schwarzExtremal_eq_ofReal_integral α hir_mem] at h1
    exact (Complex.ofReal_injective h1).symm
  rw [hfz_eq]
  change (2 * π)⁻¹ * _ ≤ schwarzBound α r
  rw [hU_eq]
  exact mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr Real.two_pi_pos).le

/-- Sharpness of Theorem 1.3 for every $\alpha > -1$ and $z \in \mathbb{D}$:
there exists an $\alpha$-harmonic self-mapping $f : \mathbb{D} \to \mathbb{D}$ with $f(0) = 0$
achieving equality $|f(z)| = \text{schwarzBound}(\alpha, |z|)$. -/
theorem theorem_three_sharp {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : z ∈ openUnitDisk) :
    ∃ f : ℂ → ℂ,
      IsAlphaHarmonic α f ∧
      MapsTo f openUnitDisk openUnitDisk ∧
      f 0 = 0 ∧
      ‖f z‖ = schwarzBound α ‖z‖ := by
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨schwarzExtremal α, isAlphaHarmonic_schwarzExtremal α, mapsTo_schwarzExtremal hα,
      schwarzExtremal_zero α, ?_⟩
    simp
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hrpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  set c : ℂ := I * (‖z‖ : ℂ) / z
  have hc : ‖c‖ = 1 := by
    dsimp only [c]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0, div_self hrpos.ne']
  refine ⟨fun w ↦ schwarzExtremal α (w * c),
    (isAlphaHarmonic_schwarzExtremal α).comp_mul_unit hc, ?_, ?_, ?_⟩
  · intro w hw
    apply mapsTo_schwarzExtremal hα
    rw [mem_openUnitDisk_iff, norm_mul, hc, mul_one]
    exact mem_openUnitDisk_iff.mp hw
  · simp
  · have hzc : z * c = I * (‖z‖ : ℂ) := by dsimp only [c]; field_simp [hz0]
    dsimp only
    rw [hzc, schwarzExtremal_I_mul_ofReal_eq_schwarzBound hα hr0 hr1, Complex.norm_real,
      Real.norm_of_nonneg (schwarzBound_nonneg hα hr0 hr1)]

/-- Remark 1.4 (`arXiv:2402.16062`, `L254–256`): at $\alpha = 0$ and for $r \in [0, 1)$,
`schwarzBound 0 r = (4 / π) * Real.arctan r`. -/
theorem schwarzBound_zero_left {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    schwarzBound 0 r = 4 / π * Real.arctan r := by
  have hir_mem : I * (r : ℂ) ∈ openUnitDisk := by
    rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    exact hr1
  have hU_eq : schwarzBound 0 r = (2 * π)⁻¹ *
      ((∫ t in (0 : ℝ)..π, alphaPoissonKernel 0 ((I * (r : ℂ)) * unitCircleParam (-t))) -
        ∫ t in π..(2 * π), alphaPoissonKernel 0 ((I * (r : ℂ)) * unitCircleParam (-t))) := by
    have h1 := schwarzExtremal_I_mul_ofReal_eq_schwarzBound (by norm_num : (-1 : ℝ) < 0) hr0 hr1
    rw [schwarzExtremal_eq_ofReal_integral 0 hir_mem] at h1
    exact (Complex.ofReal_injective h1).symm
  have hker_zero : ∀ t : ℝ, alphaPoissonKernel 0 ((I * (r : ℂ)) * unitCircleParam (-t)) =
      (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.sin t) := fun t ↦ by
    have hnorm_z : ‖(I * (r : ℂ)) * unitCircleParam (-t)‖ = r := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0, norm_unitCircleParam, mul_one]
    have hden : ‖1 - (I * (r : ℂ)) * unitCircleParam (-t)‖ ^ ((0 : ℝ) + 2) =
        1 + r ^ 2 - 2 * r * Real.sin t := by
      rw [zero_add, Real.rpow_two, norm_one_sub_I_mul_r_mul_unitCircleParam_neg_sq]
    rw [alphaPoissonKernel_def, alphaPoissonNormConst_zero, one_mul, hnorm_z, hden, zero_add,
      Real.rpow_one]
  have hshift : ∫ t in π..(2 * π), (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.sin t) =
      ∫ t in (0 : ℝ)..π, (1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.sin t) := by
    have hc := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.sin t)) π (a := (0 : ℝ)) (b := π)
    simp only [zero_add, show π + π = 2 * π by ring, Real.sin_add_pi, mul_neg, sub_neg_eq_add]
      at hc
    exact hc.symm
  have hden1_pos : ∀ t : ℝ, 0 < 1 + r ^ 2 - 2 * r * Real.sin t := fun t ↦ by
    nlinarith [Real.sin_le_one t, sq_nonneg (1 - r), sub_pos.mpr hr1]
  have hden2_pos : ∀ t : ℝ, 0 < 1 + r ^ 2 + 2 * r * Real.sin t := fun t ↦ by
    nlinarith [Real.neg_one_le_sin t, sq_nonneg (1 - r), sub_pos.mpr hr1]
  have h1mr_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.sin t)) volume 0 π :=
    (Continuous.div continuous_const
      (continuous_const.sub (continuous_const.mul Real.continuous_sin))
      fun t ↦ (hden1_pos t).ne').intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ (1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.sin t)) volume 0 π :=
    (Continuous.div continuous_const
      (continuous_const.add (continuous_const.mul Real.continuous_sin))
      fun t ↦ (hden2_pos t).ne').intervalIntegrable _ _
  let F : ℝ → ℝ := fun t ↦ -(1 / π) * Real.arctan (2 * r * Real.cos t / (1 - r ^ 2))
  let g : ℝ → ℝ := fun t ↦ (2 * π)⁻¹ *
    ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.sin t) -
      (1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.sin t))
  have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) π, HasDerivAt F (g t) t := fun t _ ↦ by
    have harg : HasDerivAt (fun x : ℝ ↦ 2 * r * Real.cos x / (1 - r ^ 2))
        (-2 * r * Real.sin t / (1 - r ^ 2)) t := by
      simpa [mul_div_assoc] using ((Real.hasDerivAt_cos t).const_mul (2 * r)).div_const (1 - r ^ 2)
    have harctan := (harg.arctan).const_mul (-(1 / π))
    refine harctan.congr_deriv ?_
    dsimp only [g]
    have hpyth : (1 - r ^ 2) ^ 2 + (2 * r * Real.cos t) ^ 2 =
        (1 + r ^ 2 - 2 * r * Real.sin t) * (1 + r ^ 2 + 2 * r * Real.sin t) := by
      nlinarith [Real.sin_sq_add_cos_sq t]
    have hprod_ne : (1 + r ^ 2 - 2 * r * Real.sin t) * (1 + r ^ 2 + 2 * r * Real.sin t) ≠ 0 :=
      mul_ne_zero (hden1_pos t).ne' (hden2_pos t).ne'
    have h1mr_ne : 1 - r ^ 2 ≠ 0 := h1mr_pos.ne'
    calc -(1 / π) * (1 / (1 + (2 * r * Real.cos t / (1 - r ^ 2)) ^ 2) *
          (-2 * r * Real.sin t / (1 - r ^ 2)))
        = (2 * r * Real.sin t * (1 - r ^ 2)) /
            (π * ((1 - r ^ 2) ^ 2 + (2 * r * Real.cos t) ^ 2)) := by
          have hsq : (1 - r ^ 2) ^ 2 + (2 * r * Real.cos t) ^ 2 ≠ 0 := by
            rw [hpyth]; exact hprod_ne
          rw [show 1 + (2 * r * Real.cos t / (1 - r ^ 2)) ^ 2 =
              ((1 - r ^ 2) ^ 2 + (2 * r * Real.cos t) ^ 2) / (1 - r ^ 2) ^ 2 by
            rw [div_pow, one_add_div (pow_ne_zero 2 h1mr_ne)]]
          field_simp [Real.pi_ne_zero, h1mr_ne, hsq]
      _ = (2 * π)⁻¹ * ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.sin t) -
            (1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.sin t)) := by
          rw [hpyth, div_sub_div _ _ (hden1_pos t).ne' (hden2_pos t).ne',
            show (1 - r ^ 2) * (1 + r ^ 2 + 2 * r * Real.sin t) -
              (1 + r ^ 2 - 2 * r * Real.sin t) * (1 - r ^ 2) =
              4 * r * (1 - r ^ 2) * Real.sin t by ring,
            div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
          ring
  have hg_int : IntervalIntegrable g volume 0 π := (hi1.sub hi2).const_mul _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hg_int
  have hF_sub : F π - F 0 = 2 / π * Real.arctan (2 * r / (1 - r ^ 2)) := by
    dsimp only [F]
    rw [Real.cos_pi, Real.cos_zero, mul_neg_one, neg_div, Real.arctan_neg]
    ring
  have harctan_dbl : Real.arctan (2 * r / (1 - r ^ 2)) = 2 * Real.arctan r := by
    have hrr : r * r < 1 := by nlinarith
    have ha := Real.arctan_add hrr
    rw [show r + r = 2 * r by ring, show r * r = r ^ 2 by ring] at ha
    linarith
  rw [hU_eq]
  simp_rw [hker_zero]
  rw [hshift, ← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
  change ∫ t in (0 : ℝ)..π, g t = _
  rw [hftc, hF_sub, harctan_dbl]
  ring

/-- Classical harmonic Schwarz lemma (`arXiv:2402.16062`, Remark 1.4): for every $0$-harmonic
self-mapping $f : \mathbb{D} \to \mathbb{D}$ with $f(0) = 0$,
$|f(z)| \le \frac{4}{\pi}\arctan |z|$ for all $z \in \mathbb{D}$. -/
theorem remark_one_four {f : ℂ → ℂ} (hf : IsAlphaHarmonic 0 f)
    (hmaps : MapsTo f openUnitDisk openUnitDisk) (hf0 : f 0 = 0)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖f z‖ ≤ 4 / π * Real.arctan ‖z‖ := by
  have h := theorem_three (by norm_num : (-1 : ℝ) < 0) hf hmaps hf0 hz
  rwa [schwarzBound_zero_left (norm_nonneg z) (mem_openUnitDisk_iff.mp hz)] at h

/-- Sharpness of Remark 1.4 for $0$-harmonic self-mappings of $\mathbb{D}$ fixing $0$. -/
theorem remark_one_four_sharp {z : ℂ} (hz : z ∈ openUnitDisk) :
    ∃ f : ℂ → ℂ,
      IsAlphaHarmonic 0 f ∧
      MapsTo f openUnitDisk openUnitDisk ∧
      f 0 = 0 ∧
      ‖f z‖ = 4 / π * Real.arctan ‖z‖ := by
  obtain ⟨f, hf, hmaps, hf0, heq⟩ := theorem_three_sharp (by norm_num : (-1 : ℝ) < 0) hz
  rw [schwarzBound_zero_left (norm_nonneg z) (mem_openUnitDisk_iff.mp hz)] at heq
  exact ⟨f, hf, hmaps, hf0, heq⟩

end TheoremThreeAndRemark

end Papers.arxiv_2402_16062

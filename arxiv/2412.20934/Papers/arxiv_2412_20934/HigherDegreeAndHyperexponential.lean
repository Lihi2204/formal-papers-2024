module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Optimal Diffusion
   Processes", arXiv:2412.20934 (v1), https://arxiv.org/abs/2412.20934, DOI:
   https://doi.org/10.1109/LCSYS.2018.2843172. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2412_20934.OptimalDiffusion

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Cubic-Variance Optimal Diffusion Processes (Section 5.2)

This module formalizes **Section 5.2** (Diffusion Processes with Polynomial Variance Functions of
Degree Higher than Two; Section 5.3 is formalized in
`Papers.arxiv_2412_20934.HyperexponentialDiffusion`) of Saber Jafarizadeh, *Optimal Diffusion
Processes* (`arXiv:2412.20934v1`, `Diffusion_Process_ArXiv_Format.tex`, lines 3983–4087), together
with compiling counterexamples for the four printed typographical errors in Section 5.2, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Euler's integral representation for ${}_2F_1$**:
   `integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo` proves
   $\int_0^1 x^{b-1}(1-x)^{d-b-1}(1-ax)^{-c}\,\mathrm{d}x = B(b, d-b)\,{}_2F_1(c, b; d; a)$ for
   $0 < b < d$ and $|a| < 1$, together with integrability and strict positivity of ${}_2F_1$.
2. **Cubic-variance diffusion on $(0, 1)$**:
   `cubicDiffusionDensity`, `isStationaryDensityOn_cubicDiffusionDensity`,
   `firstMoment_cubicDiffusionDensity`, `secondMoment_cubicDiffusionDensity`,
   `cubicDiffusionDrift`, `cubicDiffusionVolatility`, `isReversibleDiffusionOn_cubicDiffusion`,
   `averageVariance_cubicDiffusion`, and `cubicDiffusion_optimal`.
3. **Section 5.2 errata counterexamples**:
   `cubicDiffusion_printed_density_not_integrable`,
   `cubicDiffusion_printed_firstMoment_counterexample`,
   `cubicDiffusion_printed_secondMoment_counterexample`, and
   `cubicDiffusion_printed_drift_counterexample`.

## Main declarations

* `Papers.arxiv_2412_20934.integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo`,
  `Papers.arxiv_2412_20934.integrableOn_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo`,
  `Papers.arxiv_2412_20934.ordinaryHypergeometric_pos_of_abs_lt`: Euler's Beta–hypergeometric
  integral identity and positivity.
* `Papers.arxiv_2412_20934.cubicDiffusionDensity`,
  `Papers.arxiv_2412_20934.isStationaryDensityOn_cubicDiffusionDensity`,
  `Papers.arxiv_2412_20934.firstMoment_cubicDiffusionDensity`,
  `Papers.arxiv_2412_20934.secondMoment_cubicDiffusionDensity`,
  `Papers.arxiv_2412_20934.cubicDiffusionDrift`,
  `Papers.arxiv_2412_20934.cubicDiffusionVolatility`,
  `Papers.arxiv_2412_20934.isReversibleDiffusionOn_cubicDiffusion`,
  `Papers.arxiv_2412_20934.averageVariance_cubicDiffusion`,
  `Papers.arxiv_2412_20934.cubicDiffusion_optimal`: cubic-variance diffusion family on $(0, 1)$.
* `Papers.arxiv_2412_20934.cubicDiffusion_printed_density_not_integrable`,
  `Papers.arxiv_2412_20934.cubicDiffusion_printed_firstMoment_counterexample`,
  `Papers.arxiv_2412_20934.cubicDiffusion_printed_secondMoment_counterexample`,
  `Papers.arxiv_2412_20934.cubicDiffusion_printed_drift_counterexample`: counterexamples to the
  printed equations in Section 5.2.

## Source correspondence

Corresponds to `Diffusion_Process_ArXiv_Format.tex`
(`arXiv:2412.20934v1`), Section 5.2 (`\label{eq:201803043479}`–`\label{eq:201803043505}`, lines
3983–4087).

## Formalization Notes

* **Section 5.2, eq. (34)**: the factor in the numerator of $\pi(x)$ is
  printed as $(1 - \alpha x)^{-(\alpha + \beta + 1)}$ instead of
  $(1 - a x)^{-(\alpha + \beta + 1)}$ (`cubicDiffusion_printed_density_not_integrable`).
* **Section 5.2, eq. (35)**: the numerator hypergeometric function in
  $m_1$ is printed as ${}_2F_1(\alpha + \beta + 2, \alpha + 1, \alpha + \beta + 1, a)$ instead of
  ${}_2F_1(\alpha + \beta + 1, \alpha + 1, \alpha + \beta + 1, a)$
  (`cubicDiffusion_printed_firstMoment_counterexample`).
* **Section 5.2, eq. (36)**: the numerator hypergeometric function in
  $m_2$ is printed as ${}_2F_1(\alpha + \beta + 2, \alpha + 2, \alpha + \beta + 2, \alpha)$ instead
  of ${}_2F_1(\alpha + \beta + 1, \alpha + 2, \alpha + \beta + 2, a)$
  (`cubicDiffusion_printed_secondMoment_counterexample`).
* **Section 5.2, eq. (39)**: the drift is printed as
  $\mu(x) = -(\beta(1 - a))x + \alpha$, omitting $+\alpha$ in the linear slope; detailed balance
  $\frac{\mathrm{d}}{\mathrm{d}x}(V(x)\pi(x)) = \mu(x)\pi(x)$ yields
  $\mu(x) = -(\alpha + \beta(1 - a))x + \alpha$ (`cubicDiffusion_printed_drift_counterexample`).
-/

public section

noncomputable section

open Convexity Filter MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2412_20934

section EulerHypergeometricIntegral

private lemma one_sub_mul_pos_of_abs_lt {a x : ℝ} (ha : |a| < 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 1 - a * x ∧ |a * x| < 1 := by
  have hax : |a * x| < 1 := by
    rw [abs_mul, abs_of_pos hx.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg a) hx.2.le) ha
  exact ⟨by linarith [(abs_lt.mp hax).2], hax⟩

private lemma ring_choose_add_sub_one_eq (c : ℝ) (n : ℕ) :
    Ring.choose (c + (n : ℝ) - 1) n = (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval c := by
  rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_cast, Polynomial.ascPochhammer_smeval_eq_eval, smul_eq_mul]
  congr 2
  ring

private lemma hasSum_one_sub_rpow_neg {c y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval c * y ^ n)
      ((1 - y) ^ (-c)) := by
  have hy_ball : y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg y)).mpr hy
  have hsum := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero c).hasSum hy_ball
  have h1y : 0 < 1 - y := by linarith [(abs_lt.mp hy).2]
  rw [zero_add, one_div, ← Real.rpow_neg h1y.le] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ring_choose_add_sub_one_eq]

private lemma summable_abs_one_sub_rpow_neg {c a : ℝ} (ha : |a| < 1) :
    Summable (fun n : ℕ ↦ |(n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval c| * |a| ^ n) := by
  have habs : |(|a|)| < 1 := by rwa [abs_abs]
  refine (hasSum_one_sub_rpow_neg (c := c) habs).summable.norm.congr fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (abs_nonneg a) n)]

private lemma beta_add_nat_left {b d : ℝ} (hb : 0 < b) (hbd : b < d) (n : ℕ) :
    ProbabilityTheory.beta (b + n) (d - b) =
      (ascPochhammer ℝ n).eval b * ((ascPochhammer ℝ n).eval d)⁻¹ *
        ProbabilityTheory.beta b (d - b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
      ProbabilityTheory.beta_add_one_left (by positivity) (by linarith), ih,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_inv_rev]
    have hdn : d + (n : ℝ) ≠ 0 := by linarith
    field_simp [hdn]
    ring

/-- Euler's integral representation for the Gauss hypergeometric function: for $0 < b < d$,
$|a| < 1$, and $c \in \mathbb{R}$,
$\int_0^1 x^{b-1}(1-x)^{d-b-1}(1-ax)^{-c}\,\mathrm{d}x = B(b, d-b)\,{}_2F_1(c, b; d; a)$. -/
theorem integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo
    {b d a : ℝ} (hb : 0 < b) (hbd : b < d) (ha : |a| < 1) (c : ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1,
      x ^ (b - 1) * (1 - x) ^ (d - b - 1) * (1 - a * x) ^ (-c) =
        ProbabilityTheory.beta b (d - b) * ₂F₁ c b d a := by
  let coeff : ℕ → ℝ := fun n ↦ (n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval c * a ^ n
  let F : ℕ → ℝ → ℝ := fun n x ↦ coeff n * (x ^ (b + (n : ℝ) - 1) * (1 - x) ^ (d - b - 1))
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioo (0 : ℝ) 1) := fun n ↦
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨by positivity, sub_pos.mpr hbd⟩).const_mul (coeff n)
  have hF_eval : ∀ n : ℕ, ∫ x in Set.Ioo (0 : ℝ) 1, F n x =
      ProbabilityTheory.beta b (d - b) *
        (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval c * (ascPochhammer ℝ n).eval b *
          ((ascPochhammer ℝ n).eval d)⁻¹) * a ^ n) := by
    intro n
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (sub_pos.mpr hbd),
      beta_add_nat_left hb hbd n]
    dsimp [coeff]
    ring
  have hF_sum : Summable (fun n : ℕ ↦ ∫ x in Set.Ioo (0 : ℝ) 1, ‖F n x‖) := by
    have hub : Summable (fun n : ℕ ↦
        (|(n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval c| * |a| ^ n) *
          ProbabilityTheory.beta b (d - b)) :=
      (summable_abs_one_sub_rpow_neg (c := c) ha).mul_right _
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hub
    have hdom_int : IntegrableOn
        (fun x : ℝ ↦ (|(n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval c| * |a| ^ n) *
          (x ^ (b - 1) * (1 - x) ^ (d - b - 1))) (Set.Ioo (0 : ℝ) 1) :=
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
        ⟨hb, sub_pos.mpr hbd⟩).const_mul _
    calc
      ∫ x in Set.Ioo (0 : ℝ) 1, ‖F n x‖
          ≤ ∫ x in Set.Ioo (0 : ℝ) 1,
              (|(n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval c| * |a| ^ n) *
                (x ^ (b - 1) * (1 - x) ^ (d - b - 1)) := by
            refine setIntegral_mono_on (hF_int n).norm hdom_int measurableSet_Ioo fun x hx ↦ ?_
            have h1x : 0 < 1 - x := sub_pos.mpr hx.2
            have hbase : 0 ≤ x ^ (b + (n : ℝ) - 1) * (1 - x) ^ (d - b - 1) :=
              mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg h1x.le _)
            rw [Real.norm_eq_abs]
            dsimp [F, coeff]
            rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hbase]
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1x.le _)
            exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith)
      _ = (|(n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval c| * |a| ^ n) *
            ProbabilityTheory.beta b (d - b) := by
          rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le zero_le_one,
            TauCeti.integral_rpow_mul_one_sub_rpow hb (sub_pos.mpr hbd)]
  have htsum_pt : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, F n x) = x ^ (b - 1) * (1 - x) ^ (d - b - 1) * (1 - a * x) ^ (-c) := by
    intro x hx
    have hsum_x := (hasSum_one_sub_rpow_neg (c := c) (one_sub_mul_pos_of_abs_lt ha hx).2).mul_left
      (x ^ (b - 1) * (1 - x) ^ (d - b - 1))
    rw [← hsum_x.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp [F, coeff]
    rw [mul_pow, ← Real.rpow_natCast x n]
    have hxp : x ^ (b - 1) * x ^ (n : ℝ) = x ^ (b + (n : ℝ) - 1) := by
      rw [← Real.rpow_add hx.1]
      congr 1
      ring
    calc
      ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval c * a ^ n) *
          (x ^ (b + (n : ℝ) - 1) * (1 - x) ^ (d - b - 1))
          = ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval c * a ^ n) *
              ((x ^ (b - 1) * x ^ (n : ℝ)) * (1 - x) ^ (d - b - 1)) := by rw [hxp]
      _ = x ^ (b - 1) * (1 - x) ^ (d - b - 1) *
            ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval c * (a ^ n * x ^ (n : ℝ))) := by ring
  rw [← setIntegral_congr_fun measurableSet_Ioo htsum_pt,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum,
    tsum_congr hF_eval, tsum_mul_left, ordinaryHypergeometric_eq_tsum]
  simp only [smul_eq_mul]

/-- Integrability of $x \mapsto x^{b-1}(1-x)^{d-b-1}(1-ax)^{-c}$ on $(0, 1)$ for $0 < b < d$ and
$|a| < 1$. -/
theorem integrableOn_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo
    {b d a : ℝ} (hb : 0 < b) (hbd : b < d) (ha : |a| < 1) (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ (b - 1) * (1 - x) ^ (d - b - 1) * (1 - a * x) ^ (-c))
      (Set.Ioo (0 : ℝ) 1) := by
  have h1a : 0 < 1 - |a| := sub_pos.mpr ha
  let M : ℝ := max ((1 - |a|) ^ (-c)) ((1 + |a|) ^ (-c))
  have hdom : IntegrableOn (fun x : ℝ ↦ M * (x ^ (b - 1) * (1 - x) ^ (d - b - 1)))
      (Set.Ioo (0 : ℝ) 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hb, sub_pos.mpr hbd⟩).const_mul M
  have hcont : ContinuousOn
      (fun x : ℝ ↦ x ^ (b - 1) * (1 - x) ^ (d - b - 1) * (1 - a * x) ^ (-c))
      (Set.Ioo (0 : ℝ) 1) :=
    (((continuousOn_id (s := Set.Ioo (0 : ℝ) 1)).rpow_const fun x hx ↦ Or.inl hx.1.ne').mul
      ((continuousOn_const.sub (continuousOn_id (s := Set.Ioo (0 : ℝ) 1))).rpow_const
        fun x hx ↦ Or.inl (sub_pos.mpr hx.2).ne')).mul
      ((continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_id (s := Set.Ioo (0 : ℝ) 1)))).rpow_const
        fun x hx ↦ Or.inl (one_sub_mul_pos_of_abs_lt ha hx).1.ne')
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
  have hpos1 : 0 < 1 - a * x := (one_sub_mul_pos_of_abs_lt ha hx).1
  have hbase : 0 ≤ x ^ (b - 1) * (1 - x) ^ (d - b - 1) :=
    mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
  have hle_M : (1 - a * x) ^ (-c) ≤ M := by
    have hbounds : 1 - |a| ≤ 1 - a * x ∧ 1 - a * x ≤ 1 + |a| := by
      have hab : |a * x| ≤ |a| := by
        rw [abs_mul, abs_of_pos hx.1]
        exact mul_le_of_le_one_right (abs_nonneg a) hx.2.le
      exact ⟨by linarith [(abs_le.mp hab).2], by linarith [(abs_le.mp hab).1]⟩
    rcases le_or_gt 0 (-c) with hc | hc
    · exact (Real.rpow_le_rpow hpos1.le hbounds.2 hc).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos h1a hbounds.1 hc.le).trans (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hbase (Real.rpow_nonneg hpos1.le _)), mul_comm]
  exact mul_le_mul_of_nonneg_right hle_M hbase

/-- Strict positivity of ${}_2F_1(c, b; d; a)$ for $0 < b < d$, $|a| < 1$, and
$c \in \mathbb{R}$. -/
theorem ordinaryHypergeometric_pos_of_abs_lt
    {b d a : ℝ} (hb : 0 < b) (hbd : b < d) (ha : |a| < 1) (c : ℝ) :
    0 < ₂F₁ c b d a := by
  have hint := integrableOn_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo hb hbd ha c
  have hpos_int : 0 < ∫ x in Set.Ioo (0 : ℝ) 1,
      x ^ (b - 1) * (1 - x) ^ (d - b - 1) * (1 - a * x) ^ (-c) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
          (Real.rpow_nonneg (sub_pos.mpr hx.2).le _))
          (Real.rpow_nonneg (one_sub_mul_pos_of_abs_lt ha hx).1.le _)) hint]
    refine lt_of_lt_of_le
      ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).measure_pos volume ⟨1 / 2, by norm_num⟩)
      (measure_mono ?_)
    intro x hx
    have hpos : 0 < x ^ (b - 1) * (1 - x) ^ (d - b - 1) * (1 - a * x) ^ (-c) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _))
        (Real.rpow_pos_of_pos (one_sub_mul_pos_of_abs_lt ha hx).1 _)
    exact ⟨Function.mem_support.mpr hpos.ne', hx⟩
  rw [integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo hb hbd ha c] at hpos_int
  exact pos_of_mul_pos_right hpos_int
    (ProbabilityTheory.beta_pos hb (sub_pos.mpr hbd)).le

end EulerHypergeometricIntegral

section CubicVarianceDiffusion

/-- Stationary probability density on $(0, 1)$ for the cubic-variance diffusion process
($\sigma^2(x)/2 = x(1 - x)(1 - ax)$):
$\pi(x) = \frac{x^{\alpha-1}(1-x)^{\beta-1}(1-ax)^{-(\alpha+\beta+1)}}
{B(\alpha,\beta)\,{}_2F_1(\alpha+\beta+1, \alpha; \alpha+\beta; a)}$. -/
@[expose] def cubicDiffusionDensity (α β a x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then
    x ^ (α - 1) * (1 - x) ^ (β - 1) * (1 - a * x) ^ (-(α + β + 1)) /
      (ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a)
  else 0

/-- Definitional function equality for `cubicDiffusionDensity`. -/
lemma cubicDiffusionDensity_def (α β a : ℝ) :
    cubicDiffusionDensity α β a = fun x ↦
      if 0 < x ∧ x < 1 then
        x ^ (α - 1) * (1 - x) ^ (β - 1) * (1 - a * x) ^ (-(α + β + 1)) /
          (ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a)
      else 0 := rfl

/-- Pointwise evaluation of `cubicDiffusionDensity`. -/
@[simp, grind =] lemma cubicDiffusionDensity_apply (α β a x : ℝ) :
    cubicDiffusionDensity α β a x =
      if 0 < x ∧ x < 1 then
        x ^ (α - 1) * (1 - x) ^ (β - 1) * (1 - a * x) ^ (-(α + β + 1)) /
          (ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a)
      else 0 := rfl

private lemma cubicNorm_pos {α β a : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : |a| < 1) :
    0 < ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a :=
  mul_pos (ProbabilityTheory.beta_pos hα hβ)
    (ordinaryHypergeometric_pos_of_abs_lt hα (by linarith) ha (α + β + 1))

private lemma cubicDiffusionDensity_eqOn_Ioo (α β a : ℝ) :
    Set.EqOn (cubicDiffusionDensity α β a)
      (fun x ↦ x ^ (α - 1) * (1 - x) ^ (β - 1) * (1 - a * x) ^ (-(α + β + 1)) /
        (ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a))
      (Set.Ioo (0 : ℝ) 1) := fun _ hx ↦ by
  simp [cubicDiffusionDensity_apply, hx.1, hx.2]

/-- `cubicDiffusionDensity α β a` is a stationary probability density on $(0, 1)$ whenever
$0 < \alpha$, $0 < \beta$, and $|a| < 1$. -/
theorem isStationaryDensityOn_cubicDiffusionDensity
    {α β a : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : |a| < 1) :
    IsStationaryDensityOn 0 1 (cubicDiffusionDensity α β a) := by
  let Z := ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a
  have hZ : 0 < Z := cubicNorm_pos hα hβ ha
  have hint_raw :=
    integrableOn_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo
      (d := α + β) hα (by linarith) ha (α + β + 1)
  have hint_pi : IntegrableOn (cubicDiffusionDensity α β a) (Set.Ioo (0 : ℝ) 1) := by
    refine IntegrableOn.congr_fun (hint_raw.div_const Z) (fun x hx ↦ ?_) measurableSet_Ioo
    rw [cubicDiffusionDensity_eqOn_Ioo α β a hx]
    dsimp [Z]
    ring
  have hsq_raw : IntegrableOn
      (fun x : ℝ ↦ x ^ ((α + 2) - 1) * (1 - x) ^ ((α + β + 2) - (α + 2) - 1) *
        (1 - a * x) ^ (-(α + β + 1))) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo
      (b := α + 2) (d := α + β + 2) (by positivity) (by linarith) ha (α + β + 1)
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe]
    refine ContinuousOn.congr ?_ (cubicDiffusionDensity_eqOn_Ioo α β a)
    refine ((((continuousOn_id (s := Set.Ioo (0 : ℝ) 1)).rpow_const
        (p := α - 1) (fun x hx ↦ Or.inl hx.1.ne')).mul
      (((continuousOn_const.sub (continuousOn_id (s := Set.Ioo (0 : ℝ) 1))).rpow_const
        (p := β - 1) (fun x hx ↦ Or.inl (sub_pos.mpr hx.2).ne')).mul
      ((continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_id (s := Set.Ioo (0 : ℝ) 1)))).rpow_const
        (p := -(α + β + 1)) (fun x hx ↦ Or.inl (one_sub_mul_pos_of_abs_lt ha hx).1.ne')))).div_const
        Z).congr fun x _ ↦ by
      dsimp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply, id_eq, Z]
      ring
  · intro x hx
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe] at hx
    rw [cubicDiffusionDensity_eqOn_Ioo α β a hx]
    exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _)
      (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _))
      (Real.rpow_pos_of_pos (one_sub_mul_pos_of_abs_lt ha hx).1 _)) hZ
  · intro x hx
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe, Set.mem_Ioo] at hx
    simp [cubicDiffusionDensity_apply, hx]
  · rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe]
    exact hint_pi
  · rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe]
    rw [setIntegral_congr_fun measurableSet_Ioo (cubicDiffusionDensity_eqOn_Ioo α β a),
      integral_div,
      show (fun x : ℝ ↦ x ^ (α - 1) * (1 - x) ^ (β - 1) * (1 - a * x) ^ (-(α + β + 1))) =
        fun x : ℝ ↦ x ^ (α - 1) * (1 - x) ^ (α + β - α - 1) * (1 - a * x) ^ (-(α + β + 1)) from
        funext fun _ ↦ by congr 2; ring,
      integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo
        (d := α + β) hα (by linarith) ha (α + β + 1),
      add_sub_cancel_left, div_self hZ.ne']
  · rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe]
    refine IntegrableOn.congr_fun (hsq_raw.div_const Z) (fun x hx ↦ ?_) measurableSet_Ioo
    rw [cubicDiffusionDensity_eqOn_Ioo α β a hx]
    have hxp : x ^ 2 * x ^ (α - 1) = x ^ ((α + 2) - 1) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx.1]
      congr 1
      ring
    have h1x : α + β + 2 - (α + 2) - 1 = β - 1 := by ring
    rw [h1x, ← hxp]
    ring

/-- First moment $m_1$ of `cubicDiffusionDensity α β a` on $(0, 1)$ (corrected eq. 35):
$m_1 = \frac{B(\alpha+1,\beta)\,{}_2F_1(\alpha+\beta+1,\alpha+1;\alpha+\beta+1;a)}
{B(\alpha,\beta)\,{}_2F_1(\alpha+\beta+1,\alpha;\alpha+\beta;a)}$. -/
theorem firstMoment_cubicDiffusionDensity
    {α β a : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : |a| < 1) :
    firstMoment 0 1 (cubicDiffusionDensity α β a) =
      ProbabilityTheory.beta (α + 1) β * ₂F₁ (α + β + 1) (α + 1) (α + β + 1) a /
        (ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a) := by
  rw [firstMoment_def, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
    show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe]
  have heq : Set.EqOn (fun x : ℝ ↦ x * cubicDiffusionDensity α β a x)
      (fun x : ℝ ↦ (x ^ ((α + 1) - 1) * (1 - x) ^ ((α + β + 1) - (α + 1) - 1) *
        (1 - a * x) ^ (-(α + β + 1))) /
        (ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a)) (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    dsimp only
    rw [cubicDiffusionDensity_eqOn_Ioo α β a hx]
    have hxp : x * x ^ (α - 1) = x ^ ((α + 1) - 1) := by
      calc x * x ^ (α - 1) = x ^ (1 : ℝ) * x ^ (α - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (α - 1)) := (Real.rpow_add hx.1 1 (α - 1)).symm
        _ = x ^ ((α + 1) - 1) := by congr 1; ring
    have h1x : α + β + 1 - (α + 1) - 1 = β - 1 := by ring
    rw [h1x, ← hxp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_div,
    integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo
      (b := α + 1) (d := α + β + 1) (by positivity) (by linarith) ha (α + β + 1)]
  congr 2
  ring

/-- Second moment $m_2$ of `cubicDiffusionDensity α β a` on $(0, 1)$ (corrected eq. 36):
$m_2 = \frac{B(\alpha+2,\beta)\,{}_2F_1(\alpha+\beta+1,\alpha+2;\alpha+\beta+2;a)}
{B(\alpha,\beta)\,{}_2F_1(\alpha+\beta+1,\alpha;\alpha+\beta;a)}$. -/
theorem secondMoment_cubicDiffusionDensity
    {α β a : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : |a| < 1) :
    secondMoment 0 1 (cubicDiffusionDensity α β a) =
      ProbabilityTheory.beta (α + 2) β * ₂F₁ (α + β + 1) (α + 2) (α + β + 2) a /
        (ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a) := by
  rw [secondMoment_def, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
    show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe]
  have heq : Set.EqOn (fun x : ℝ ↦ x ^ 2 * cubicDiffusionDensity α β a x)
      (fun x : ℝ ↦ (x ^ ((α + 2) - 1) * (1 - x) ^ ((α + β + 2) - (α + 2) - 1) *
        (1 - a * x) ^ (-(α + β + 1))) /
        (ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a)) (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    dsimp only
    rw [cubicDiffusionDensity_eqOn_Ioo α β a hx]
    have hxp : x ^ 2 * x ^ (α - 1) = x ^ ((α + 2) - 1) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx.1]
      congr 1
      ring
    have h1x : α + β + 2 - (α + 2) - 1 = β - 1 := by ring
    rw [h1x, ← hxp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_div,
    integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo
      (b := α + 2) (d := α + β + 2) (by positivity) (by linarith) ha (α + β + 1)]
  congr 2
  ring

/-- Optimal linear drift $\mu(x) = -(\alpha + \beta(1 - a))x + \alpha$ on $(0, 1)$ for the
cubic-variance diffusion process (corrected eq. 39). -/
@[expose] def cubicDiffusionDrift (α β a x : ℝ) : ℝ :=
  -(α + β * (1 - a)) * x + α

/-- Definitional function equality for `cubicDiffusionDrift`. -/
lemma cubicDiffusionDrift_def (α β a : ℝ) :
    cubicDiffusionDrift α β a = fun x ↦ -(α + β * (1 - a)) * x + α := rfl

/-- Pointwise evaluation of `cubicDiffusionDrift`. -/
@[simp, grind =] lemma cubicDiffusionDrift_apply (α β a x : ℝ) :
    cubicDiffusionDrift α β a x = -(α + β * (1 - a)) * x + α := rfl

/-- Volatility function $\sigma(x) = \sqrt{2 x(1 - x)(1 - a x)}$ on $(0, 1)$ corresponding to
the cubic variance function $\sigma^2(x)/2 = x(1 - x)(1 - ax)$ (eq. 38). -/
@[expose] def cubicDiffusionVolatility (a x : ℝ) : ℝ :=
  Real.sqrt (2 * (x * (1 - x) * (1 - a * x)))

/-- Definitional function equality for `cubicDiffusionVolatility`. -/
lemma cubicDiffusionVolatility_def (a : ℝ) :
    cubicDiffusionVolatility a = fun x ↦ Real.sqrt (2 * (x * (1 - x) * (1 - a * x))) := rfl

/-- Pointwise evaluation of `cubicDiffusionVolatility`. -/
@[simp, grind =] lemma cubicDiffusionVolatility_apply (a x : ℝ) :
    cubicDiffusionVolatility a x = Real.sqrt (2 * (x * (1 - x) * (1 - a * x))) := rfl

private lemma cubicFlux_eqOn_Ioo (α β a : ℝ) (ha : |a| < 1) :
    Set.EqOn
      (fun x : ℝ ↦ (1 / 2 : ℝ) * cubicDiffusionVolatility a x ^ 2 *
        cubicDiffusionDensity α β a x)
      (fun x : ℝ ↦ x ^ α * (1 - x) ^ β * (1 - a * x) ^ (-(α + β)) /
        (ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a))
      (Set.Ioo (0 : ℝ) 1) := by
  intro x hx
  dsimp only
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1ax : 0 < 1 - a * x := (one_sub_mul_pos_of_abs_lt ha hx).1
  have hsq : (1 / 2 : ℝ) * cubicDiffusionVolatility a x ^ 2 = x * (1 - x) * (1 - a * x) := by
    rw [cubicDiffusionVolatility_apply, Real.sq_sqrt (by positivity)]
    ring
  have hxp : x * x ^ (α - 1) = x ^ α := by
    calc x * x ^ (α - 1) = x ^ (1 : ℝ) * x ^ (α - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (α - 1)) := (Real.rpow_add hx0 1 (α - 1)).symm
      _ = x ^ α := by ring_nf
  have h1xp : (1 - x) * (1 - x) ^ (β - 1) = (1 - x) ^ β := by
    calc (1 - x) * (1 - x) ^ (β - 1) = (1 - x) ^ (1 : ℝ) * (1 - x) ^ (β - 1) := by
          rw [Real.rpow_one]
      _ = (1 - x) ^ (1 + (β - 1)) := (Real.rpow_add h1x 1 (β - 1)).symm
      _ = (1 - x) ^ β := by ring_nf
  have haxp : (1 - a * x) * (1 - a * x) ^ (-(α + β + 1)) = (1 - a * x) ^ (-(α + β)) := by
    calc (1 - a * x) * (1 - a * x) ^ (-(α + β + 1))
        = (1 - a * x) ^ (1 : ℝ) * (1 - a * x) ^ (-(α + β + 1)) := by rw [Real.rpow_one]
      _ = (1 - a * x) ^ (1 + -(α + β + 1)) :=
          (Real.rpow_add h1ax 1 (-(α + β + 1))).symm
      _ = (1 - a * x) ^ (-(α + β)) := by congr 1; ring
  rw [hsq, cubicDiffusionDensity_eqOn_Ioo α β a hx, ← hxp, ← h1xp, ← haxp]
  ring

/-- Reversibility of `(cubicDiffusionDrift α β a, cubicDiffusionVolatility a)` with stationary
density `cubicDiffusionDensity α β a` on $(0, 1)$. -/
theorem isReversibleDiffusionOn_cubicDiffusion
    {α β a : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : |a| < 1) :
    IsReversibleDiffusionOn 0 1 (cubicDiffusionDrift α β a) (cubicDiffusionVolatility a)
      (cubicDiffusionDensity α β a) := by
  let Z := ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a
  let flux : ℝ → ℝ := fun x ↦ x ^ α * (1 - x) ^ β * (1 - a * x) ^ (-(α + β)) / Z
  have hflux_cont : ContinuousOn flux (Set.Icc (0 : ℝ) 1) := by
    refine (((Real.continuous_rpow_const hα.le).continuousOn.mul
      ((Real.continuous_rpow_const hβ.le).comp
        (continuous_const.sub continuous_id)).continuousOn).mul ?_).div_const Z
    refine (continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id (s := Set.Icc (0 : ℝ) 1)))).rpow_const fun x hx ↦ Or.inl ?_
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
    have hab : |a * x| ≤ |a| := by
      rw [abs_mul, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_right (abs_nonneg a) hx.2
    linarith [(abs_le.mp hab).2]
  have hflux_0 : flux 0 = 0 := by simp [flux, Real.zero_rpow hα.ne']
  have hflux_1 : flux 1 = 0 := by simp [flux, Real.zero_rpow hβ.ne']
  refine ⟨isStationaryDensityOn_cubicDiffusionDensity hα hβ ha, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe]
    refine Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul ?_)
    fun_prop
  · rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe]
    have hint_f : IntegrableOn flux (Set.Ioo (0 : ℝ) 1) := by
      have hraw := integrableOn_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo
        (b := α + 1) (d := α + β + 2) (by positivity) (by linarith) ha (α + β)
      refine IntegrableOn.congr_fun (hraw.div_const Z) (fun x hx ↦ ?_) measurableSet_Ioo
      have h1x : α + β + 2 - (α + 1) - 1 = β := by ring
      simp only [flux, add_sub_cancel_right, h1x]
    exact hint_f.congr_fun (fun x hx ↦ (cubicFlux_eqOn_Ioo α β a ha hx).symm) measurableSet_Ioo
  · intro x hx
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe] at hx
    have h1ax : 0 < 1 - a * x := (one_sub_mul_pos_of_abs_lt ha hx).1
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ α) _ x :=
      (hasDerivAt_id x).rpow_const (Or.inl hx.1.ne')
    have hd2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ β) (β * (1 - x) ^ (β - 1) * (-1)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).rpow_const (Or.inl (sub_pos.mpr hx.2).ne')
    have hd3 : HasDerivAt (fun y : ℝ ↦ (1 - a * y) ^ (-(α + β)))
        (-a * -(α + β) * (1 - a * x) ^ (-(α + β) - 1)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 - a * y) (-a) x := by
        simpa using ((hasDerivAt_id x).const_mul a).const_sub 1
      exact hlin.rpow_const (p := -(α + β)) (Or.inl h1ax.ne')
    have hd_flux : HasDerivAt flux
        (cubicDiffusionDrift α β a x * cubicDiffusionDensity α β a x) x := by
      have hd_prod := ((hd1.mul hd2).mul hd3).div_const Z
      refine hd_prod.congr_deriv ?_
      rw [cubicDiffusionDrift_apply, cubicDiffusionDensity_eqOn_Ioo α β a hx]
      have hxp : x ^ α = x * x ^ (α - 1) := by
        calc x ^ α = x ^ (1 + (α - 1)) := by ring_nf
          _ = x ^ (1 : ℝ) * x ^ (α - 1) := Real.rpow_add hx.1 1 (α - 1)
          _ = x * x ^ (α - 1) := by rw [Real.rpow_one]
      have h1xp : (1 - x) ^ β = (1 - x) * (1 - x) ^ (β - 1) := by
        calc (1 - x) ^ β = (1 - x) ^ (1 + (β - 1)) := by ring_nf
          _ = (1 - x) ^ (1 : ℝ) * (1 - x) ^ (β - 1) :=
              Real.rpow_add (sub_pos.mpr hx.2) 1 (β - 1)
          _ = (1 - x) * (1 - x) ^ (β - 1) := by rw [Real.rpow_one]
      have haxp : (1 - a * x) ^ (-(α + β)) = (1 - a * x) * (1 - a * x) ^ (-(α + β + 1)) := by
        calc (1 - a * x) ^ (-(α + β)) = (1 - a * x) ^ (1 + -(α + β + 1)) := by congr 1; ring
          _ = (1 - a * x) ^ (1 : ℝ) * (1 - a * x) ^ (-(α + β + 1)) :=
              Real.rpow_add h1ax 1 (-(α + β + 1))
          _ = (1 - a * x) * (1 - a * x) ^ (-(α + β + 1)) := by rw [Real.rpow_one]
      have haxp' : (1 - a * x) ^ (-(α + β) - 1) = (1 - a * x) ^ (-(α + β + 1)) := by
        congr 1
        ring
      simp only [Pi.mul_apply, hxp, h1xp, haxp, haxp', id_eq]
      dsimp [Z]
      ring
    refine hd_flux.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact cubicFlux_eqOn_Ioo α β a ha hy
  · rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, rightFilter_coe]
    have hsub : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) :=
      inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds zero_lt_one)
    have hlim : Tendsto flux (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      conv_rhs => rw [← hflux_0]
      exact ((hflux_cont 0 ⟨le_rfl, zero_le_one⟩).mono_left
        (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hsub))
    refine hlim.congr' (eventually_of_mem hsub fun x hx ↦ ?_)
    exact (cubicFlux_eqOn_Ioo α β a ha hx).symm
  · rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, leftFilter_coe]
    have hsub : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 1 (Set.Iio 1) := by
      have heq : Set.Ioo (0 : ℝ) 1 = Set.Iio 1 ∩ Set.Ioi 0 := by ext y; simp [and_comm]
      rw [heq]
      exact inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds zero_lt_one)
    have hlim : Tendsto flux (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      conv_rhs => rw [← hflux_1]
      exact ((hflux_cont 1 ⟨zero_le_one, le_rfl⟩).mono_left
        (nhdsWithin_mono 1 Set.Ioo_subset_Icc_self)).mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hsub))
    refine hlim.congr' (eventually_of_mem hsub fun x hx ↦ ?_)
    exact (cubicFlux_eqOn_Ioo α β a ha hx).symm

/-- Average variance $\frac{1}{2}\widehat{\sigma}^2$ of `(cubicDiffusionVolatility a,
cubicDiffusionDensity α β a)` on $(0, 1)$ (eq. 37):
$$\frac{\widehat{\sigma}^2}{2} =
\frac{B(\alpha+1,\beta+1)\,{}_2F_1(\alpha+\beta,\alpha+1;\alpha+\beta+2;a)}
{B(\alpha,\beta)\,{}_2F_1(\alpha+\beta+1,\alpha;\alpha+\beta;a)}.$$ -/
theorem averageVariance_cubicDiffusion
    {α β a : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : |a| < 1) :
    averageVariance 0 1 (cubicDiffusionVolatility a) (cubicDiffusionDensity α β a) =
      ProbabilityTheory.beta (α + 1) (β + 1) * ₂F₁ (α + β) (α + 1) (α + β + 2) a /
        (ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a) := by
  rw [averageVariance_def, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
    show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe]
  have heq : Set.EqOn
      (fun x : ℝ ↦ (1 / 2 : ℝ) * cubicDiffusionVolatility a x ^ 2 *
        cubicDiffusionDensity α β a x)
      (fun x : ℝ ↦ (x ^ ((α + 1) - 1) * (1 - x) ^ ((α + β + 2) - (α + 1) - 1) *
        (1 - a * x) ^ (-(α + β))) /
        (ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a)) (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    rw [cubicFlux_eqOn_Ioo α β a ha hx]
    have h1x : α + β + 2 - (α + 1) - 1 = β := by ring
    simp only [add_sub_cancel_right, h1x]
  rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_div,
    integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo
      (b := α + 1) (d := α + β + 2) (by positivity) (by linarith) ha (α + β)]
  congr 2
  ring

/-- Optimality of the cubic-variance diffusion process on $(0, 1)$ (`0 < α`, `0 < β`, `|a| < 1`):
spectral gap $\lambda_1^* = \alpha + \beta(1 - a)$, optimal drift
$\mu^*(x) = -(\alpha + \beta(1 - a))x + \alpha$, and optimal variance
$V^*(x) = x(1 - x)(1 - ax)$. -/
theorem cubicDiffusion_optimal
    {α β a : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : |a| < 1) :
    let σ_hat_sq := 2 *
      (ProbabilityTheory.beta (α + 1) (β + 1) * ₂F₁ (α + β) (α + 1) (α + β + 2) a /
        (ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a))
    spectralGap 0 1 (cubicDiffusionVolatility a) (cubicDiffusionDensity α β a) =
        α + β * (1 - a) ∧
      optimalRate 0 1 (cubicDiffusionDensity α β a) σ_hat_sq = α + β * (1 - a) ∧
      (∀ x ∈ openInterval 0 1, cubicDiffusionDrift α β a x =
        optimalDrift 0 1 (cubicDiffusionDensity α β a) σ_hat_sq x) ∧
      (∀ x ∈ openInterval 0 1, (1 / 2 : ℝ) * cubicDiffusionVolatility a x ^ 2 =
        optimalVarianceFn 0 1 (cubicDiffusionDensity α β a) σ_hat_sq x) := by
  intro σ_hat_sq
  have hrev := isReversibleDiffusionOn_cubicDiffusion hα hβ ha
  have havg : averageVariance 0 1 (cubicDiffusionVolatility a) (cubicDiffusionDensity α β a) =
      σ_hat_sq / 2 := by
    dsimp only [σ_hat_sq]; rw [averageVariance_cubicDiffusion hα hβ ha]; ring
  have h1a : 0 < 1 - a := by linarith [(abs_lt.mp ha).2]
  have hσ : 0 < σ_hat_sq := by
    dsimp only [σ_hat_sq]
    have hnum : 0 < ProbabilityTheory.beta (α + 1) (β + 1) *
        ₂F₁ (α + β) (α + 1) (α + β + 2) a :=
      mul_pos (ProbabilityTheory.beta_pos (by positivity) (by positivity))
        (ordinaryHypergeometric_pos_of_abs_lt (by positivity) (by linarith) ha (α + β))
    have hden : 0 < ProbabilityTheory.beta α β * ₂F₁ (α + β + 1) α (α + β) a :=
      mul_pos (ProbabilityTheory.beta_pos hα hβ)
        (ordinaryHypergeometric_pos_of_abs_lt hα (by linarith) ha (α + β + 1))
    exact mul_pos two_pos (div_pos hnum hden)
  obtain ⟨_, _, hpt, hgap1, hgap2⟩ := isOptimal_of_linear_drift hrev
    (a := -(α + β * (1 - a))) (b := α)
    (fun x _ ↦ by rw [cubicDiffusionDrift_apply]) havg hσ
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · exact fun x hx ↦ (hpt x hx).1
  · exact fun x hx ↦ (hpt x hx).2

/-- Counterexample (Section 5.2, eq. 34): at `α = 1, β = 1, a = 1/2`,
replacing `(1 - a x)` by `(1 - α x)` in the numerator yields $(1 - x)^{-3}$, which is not
integrable on $(0, 1)$. -/
theorem cubicDiffusion_printed_density_not_integrable :
    ¬ IntegrableOn
      (fun x : ℝ ↦ x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1) *
        (1 - (1 : ℝ) * x) ^ (-((1 : ℝ) + 1 + 1)))
      (Set.Ioo (0 : ℝ) 1) := by
  intro hint
  have heq : Set.EqOn
      (fun x : ℝ ↦ x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1) *
        (1 - (1 : ℝ) * x) ^ (-((1 : ℝ) + 1 + 1)))
      (fun x : ℝ ↦ x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((-2 : ℝ) - 1)) (Set.Ioo (0 : ℝ) 1) := by
    intro x _
    norm_num
  have hint' := hint.congr_fun heq measurableSet_Ioo
  have hbad := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mp hint'
  norm_num at hbad

/-- Counterexample (Section 5.2, eq. 35): at `α = 1, β = 1, a = 1/2`,
the printed numerator `₂F₁ (α + β + 2) (α + 1) (α + β + 1) a = ₂F₁ 4 2 3 (1/2)` strictly exceeds
the true `₂F₁ 3 2 3 (1/2)`, so the printed first moment differs from `firstMoment`. -/
theorem cubicDiffusion_printed_firstMoment_counterexample :
    ProbabilityTheory.beta ((1 : ℝ) + 1) 1 *
        ₂F₁ ((1 : ℝ) + 1 + 2) ((1 : ℝ) + 1) ((1 : ℝ) + 1 + 1) (1 / 2) /
          (ProbabilityTheory.beta 1 1 * ₂F₁ ((1 : ℝ) + 1 + 1) 1 ((1 : ℝ) + 1) (1 / 2)) ≠
      firstMoment 0 1 (cubicDiffusionDensity 1 1 (1 / 2)) := by
  have ha : |(1 / 2 : ℝ)| < 1 := by norm_num
  rw [firstMoment_cubicDiffusionDensity zero_lt_one zero_lt_one ha]
  have hbeta_den : 0 < ProbabilityTheory.beta (1 : ℝ) 1 *
      ₂F₁ ((1 : ℝ) + 1 + 1) 1 ((1 : ℝ) + 1) (1 / 2) :=
    mul_pos (ProbabilityTheory.beta_pos zero_lt_one zero_lt_one)
      (ordinaryHypergeometric_pos_of_abs_lt zero_lt_one (by norm_num) ha ((1 : ℝ) + 1 + 1))
  have hint3 := integrableOn_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo
    (b := (1 : ℝ) + 1) (d := (1 : ℝ) + 1 + 1) (by norm_num) (by norm_num) ha ((1 : ℝ) + 1 + 1)
  have hint4 := integrableOn_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo
    (b := (1 : ℝ) + 1) (d := (1 : ℝ) + 1 + 1) (by norm_num) (by norm_num) ha ((1 : ℝ) + 1 + 2)
  have hdiff_pos : 0 < ∫ x in Set.Ioo (0 : ℝ) 1,
      ((fun x : ℝ ↦ x ^ (((1 : ℝ) + 1) - 1) * (1 - x) ^ (((1 : ℝ) + 1 + 1) - ((1 : ℝ) + 1) - 1) *
        (1 - (1 / 2 : ℝ) * x) ^ (-((1 : ℝ) + 1 + 2))) -
       (fun x : ℝ ↦ x ^ (((1 : ℝ) + 1) - 1) * (1 - x) ^ (((1 : ℝ) + 1 + 1) - ((1 : ℝ) + 1) - 1) *
        (1 - (1 / 2 : ℝ) * x) ^ (-((1 : ℝ) + 1 + 1)))) x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_) (hint4.sub hint3)]
    · refine lt_of_lt_of_le
        ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).measure_pos volume ⟨1 / 2, by norm_num⟩)
        (measure_mono fun x hx ↦ ?_)
      have h1x : 0 < 1 - (1 / 2 : ℝ) * x := by linarith [hx.2]
      have hlt_rpow : (1 - (1 / 2 : ℝ) * x) ^ (-((1 : ℝ) + 1 + 1)) <
          (1 - (1 / 2 : ℝ) * x) ^ (-((1 : ℝ) + 1 + 2)) :=
        Real.rpow_lt_rpow_of_exponent_gt h1x (by linarith [hx.1]) (by norm_num)
      have hpos_val : 0 <
          x ^ (((1 : ℝ) + 1) - 1) * (1 - x) ^ (((1 : ℝ) + 1 + 1) - ((1 : ℝ) + 1) - 1) *
            (1 - (1 / 2 : ℝ) * x) ^ (-((1 : ℝ) + 1 + 2)) -
          x ^ (((1 : ℝ) + 1) - 1) * (1 - x) ^ (((1 : ℝ) + 1 + 1) - ((1 : ℝ) + 1) - 1) *
            (1 - (1 / 2 : ℝ) * x) ^ (-((1 : ℝ) + 1 + 1)) := by
        rw [← mul_sub]
        exact mul_pos
          (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _))
          (sub_pos.mpr hlt_rpow)
      exact ⟨Function.mem_support.mpr hpos_val.ne', hx⟩
    · have h1x : 0 < 1 - (1 / 2 : ℝ) * x := by linarith [hx.2]
      have hle_rpow : (1 - (1 / 2 : ℝ) * x) ^ (-((1 : ℝ) + 1 + 1)) ≤
          (1 - (1 / 2 : ℝ) * x) ^ (-((1 : ℝ) + 1 + 2)) :=
        Real.rpow_le_rpow_of_exponent_ge h1x (by linarith [hx.1]) (by norm_num)
      simp only [Pi.sub_apply]
      rw [← mul_sub]
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _))
        (sub_nonneg.mpr hle_rpow)
  simp only [Pi.sub_apply] at hdiff_pos
  rw [integral_sub hint4 hint3,
    integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo
      (b := (1 : ℝ) + 1) (d := (1 : ℝ) + 1 + 1) (by norm_num) (by norm_num) ha ((1 : ℝ) + 1 + 2),
    integral_rpow_mul_one_sub_rpow_mul_one_sub_mul_rpow_Ioo
      (b := (1 : ℝ) + 1) (d := (1 : ℝ) + 1 + 1) (by norm_num) (by norm_num) ha ((1 : ℝ) + 1 + 1)]
    at hdiff_pos
  have hsub_eq : ((1 : ℝ) + 1 + 1) - ((1 : ℝ) + 1) = 1 := by ring
  rw [hsub_eq] at hdiff_pos
  intro heq
  have hmul : ProbabilityTheory.beta ((1 : ℝ) + 1) 1 *
      ₂F₁ ((1 : ℝ) + 1 + 2) ((1 : ℝ) + 1) ((1 : ℝ) + 1 + 1) (1 / 2) =
      ProbabilityTheory.beta ((1 : ℝ) + 1) 1 *
        ₂F₁ ((1 : ℝ) + 1 + 1) ((1 : ℝ) + 1) ((1 : ℝ) + 1 + 1) (1 / 2) :=
    (div_left_inj₀ hbeta_den.ne').mp heq
  linarith

/-- Counterexample (Section 5.2, eq. 36): at `α = 1, β = 1, a = 1/2`,
the printed numerator `₂F₁ (α + β + 2) (α + 2) (α + β + 2) α = ₂F₁ 4 3 4 1` diverges (so its
totalized series value vanishes), whereas `secondMoment` is strictly positive. -/
theorem cubicDiffusion_printed_secondMoment_counterexample :
    ProbabilityTheory.beta ((1 : ℝ) + 2) 1 *
        ₂F₁ ((1 : ℝ) + 1 + 2) ((1 : ℝ) + 2) ((1 : ℝ) + 1 + 2) (1 : ℝ) /
          (ProbabilityTheory.beta 1 1 * ₂F₁ ((1 : ℝ) + 1 + 1) 1 ((1 : ℝ) + 1) (1 / 2)) ≠
      secondMoment 0 1 (cubicDiffusionDensity 1 1 (1 / 2)) := by
  have ha : |(1 / 2 : ℝ)| < 1 := by norm_num
  rw [secondMoment_cubicDiffusionDensity zero_lt_one zero_lt_one ha]
  have hd_pos : ∀ n : ℕ, 0 < (ascPochhammer ℝ n).eval ((1 : ℝ) + 1 + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
  have hfac_le : ∀ n : ℕ, (n.factorial : ℝ) ≤ (ascPochhammer ℝ n).eval ((1 : ℝ) + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, ascPochhammer_succ_eval]
      have h0 : (0 : ℝ) ≤ (ascPochhammer ℝ n).eval ((1 : ℝ) + 2) :=
        (Nat.cast_nonneg n.factorial).trans ih
      push_cast
      nlinarith
  have hnot_sum : ¬ Summable (fun n : ℕ ↦
      ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((1 : ℝ) + 1 + 2) *
        (ascPochhammer ℝ n).eval ((1 : ℝ) + 2) *
        ((ascPochhammer ℝ n).eval ((1 : ℝ) + 1 + 2))⁻¹) • (1 : ℝ) ^ n) := by
    intro hsum
    have hlim := hsum.tendsto_atTop_zero
    have hge1 : ∀ n : ℕ, 1 ≤
        ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((1 : ℝ) + 1 + 2) *
          (ascPochhammer ℝ n).eval ((1 : ℝ) + 2) *
          ((ascPochhammer ℝ n).eval ((1 : ℝ) + 1 + 2))⁻¹) • (1 : ℝ) ^ n := by
      intro n
      have hterm :
          ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval ((1 : ℝ) + 1 + 2) *
            (ascPochhammer ℝ n).eval ((1 : ℝ) + 2) *
            ((ascPochhammer ℝ n).eval ((1 : ℝ) + 1 + 2))⁻¹) • (1 : ℝ) ^ n =
          (ascPochhammer ℝ n).eval ((1 : ℝ) + 2) / (n.factorial : ℝ) := by
        rw [one_pow, smul_eq_mul, mul_one]
        field_simp [(hd_pos n).ne']
      rw [hterm, one_le_div (by positivity)]
      exact hfac_le n
    have h0_ge := ge_of_tendsto' hlim hge1
    linarith
  have hzero : ₂F₁ ((1 : ℝ) + 1 + 2) ((1 : ℝ) + 2) ((1 : ℝ) + 1 + 2) (1 : ℝ) = 0 := by
    rw [ordinaryHypergeometric_eq_tsum]
    exact tsum_eq_zero_of_not_summable hnot_sum
  rw [hzero, mul_zero, zero_div]
  have hpos : 0 < ProbabilityTheory.beta ((1 : ℝ) + 2) 1 *
      ₂F₁ ((1 : ℝ) + 1 + 1) ((1 : ℝ) + 2) ((1 : ℝ) + 1 + 2) (1 / 2) /
        (ProbabilityTheory.beta 1 1 * ₂F₁ ((1 : ℝ) + 1 + 1) 1 ((1 : ℝ) + 1) (1 / 2)) :=
    div_pos
      (mul_pos (ProbabilityTheory.beta_pos (by norm_num) zero_lt_one)
        (ordinaryHypergeometric_pos_of_abs_lt (by norm_num) (by norm_num) ha
          ((1 : ℝ) + 1 + 1)))
      (mul_pos (ProbabilityTheory.beta_pos zero_lt_one zero_lt_one)
        (ordinaryHypergeometric_pos_of_abs_lt zero_lt_one (by norm_num) ha ((1 : ℝ) + 1 + 1)))
  exact hpos.ne

/-- Counterexample (Section 5.2, eq. 39): at `α = 1, β = 1, a = 1/2`,
the printed drift `-(β(1 - a))x + α = -(1/2)x + 1` violates detailed balance at `x = 1/2`. -/
theorem cubicDiffusion_printed_drift_counterexample :
    let printedDrift : ℝ → ℝ := fun x ↦ -(1 * (1 - 1 / 2)) * x + 1
    deriv (fun y ↦ (1 / 2 : ℝ) * cubicDiffusionVolatility (1 / 2) y ^ 2 *
      cubicDiffusionDensity 1 1 (1 / 2) y) (1 / 2) ≠
        printedDrift (1 / 2) * cubicDiffusionDensity 1 1 (1 / 2) (1 / 2) := by
  intro printedDrift
  have hrev := isReversibleDiffusionOn_cubicDiffusion
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : |(1 / 2 : ℝ)| < 1)
  have hx : (1 / 2 : ℝ) ∈ openInterval 0 1 := by
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, openInterval_coe_coe]
    norm_num
  have hdb := (hrev.detailed_balance (1 / 2) hx).deriv
  have hπ_pos : 0 < cubicDiffusionDensity 1 1 (1 / 2) (1 / 2) :=
    (isStationaryDensityOn_cubicDiffusionDensity
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
      (by norm_num : |(1 / 2 : ℝ)| < 1)).pos_on (1 / 2) hx
  rw [hdb, cubicDiffusionDrift_apply]
  dsimp [printedDrift]
  intro h
  have hcoeff : -(1 + 1 * (1 - 1 / 2 : ℝ)) * (1 / 2) + 1 = -(1 * (1 - 1 / 2)) * (1 / 2) + 1 :=
    mul_right_cancel₀ hπ_pos.ne' h
  norm_num at hcoeff

end CubicVarianceDiffusion

end Papers.arxiv_2412_20934

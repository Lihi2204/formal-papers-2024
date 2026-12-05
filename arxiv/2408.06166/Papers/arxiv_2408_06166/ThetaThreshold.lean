module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v1),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2408_06166.AlternatingGaussian

/-!
# Sparsity Threshold Function $G(a)$ and Poisson Series Representation

This module defines the sparsity threshold function
$$G(a) = \int_{-a/2}^{a/2} g_a(x)\,\mathrm{d}x$$
from Section 1 (`\eqref{G}`, `\eqref{G-int}`) and Section 4 (`\label{g_testing}`) of Gleb Smirnov,
*Detecting adversarial attacks on random samples* (`arXiv:2408.06166v1`), and establishes its
alternating bin-probability sum formula, Poisson-summation Fourier expansion, two-term alternating
series bounds, and strict bounds $0 < G(a) < \gamma([-a/2, a/2]) < 1$ for $a > 0$.

## Main declarations

- `Papers.«arxiv-2408.06166».thresholdG`: the sparsity threshold $G(a)$ (`thresholdG_def`,
  `thresholdG_zero`).
- `Papers.«arxiv-2408.06166».hasSum_bin_prob_thresholdG` and
  `Papers.«arxiv-2408.06166».thresholdG_eq_tsum_bin_prob`: alternating standard normal
  bin-probability identities $\sum_{k \in \mathbb{Z}} (-1)^k \gamma([ka - a/2, ka + a/2)) = G(a)$.
- `Papers.«arxiv-2408.06166».thresholdG_eq_tsum_exp`: Poisson-summation exponential series
  representation $G(a) = \frac{4}{\pi} \sum_{k \ge 0} \frac{(-1)^k}{1 + 2k}
  \exp(-(1 + 2k)^2 \pi^2 / (2 a^2))$.
- `Papers.«arxiv-2408.06166».thresholdG_lt_four_div_pi_mul_exp` and
  `Papers.«arxiv-2408.06166».four_div_pi_mul_exp_mul_lt_thresholdG`: quantitative upper and lower
  bounds from truncating the alternating Poisson series.
- `Papers.«arxiv-2408.06166».thresholdG_pos`,
  `Papers.«arxiv-2408.06166».thresholdG_lt_gaussianReal_closedBall`, and
  `Papers.«arxiv-2408.06166».thresholdG_lt_one`: strict positivity and strict upper bounds for
  $a > 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.06166v1`):

- Section 1 (`\label{intro}`), Equations (`\label{G}`, `\label{G-int}`, lines 192–200):
  `Papers.«arxiv-2408.06166».thresholdG`, `Papers.«arxiv-2408.06166».thresholdG_eq_tsum_exp`.
- Section 4 (`\label{g_testing}`), Equation (`\label{Z_bern}`, lines 461–468) and Lemma
  (`[\eqref{G-int}]`, lines 514–574):
  `Papers.«arxiv-2408.06166».hasSum_bin_prob_thresholdG`,
  `Papers.«arxiv-2408.06166».thresholdG_eq_tsum_bin_prob`,
  `Papers.«arxiv-2408.06166».thresholdG_eq_tsum_exp`.
- Section 4, Alternating series truncation (lines 499–512):
  `Papers.«arxiv-2408.06166».thresholdG_lt_four_div_pi_mul_exp`,
  `Papers.«arxiv-2408.06166».four_div_pi_mul_exp_mul_lt_thresholdG`.
-/

@[expose] public section

namespace Papers.arxiv_2408_06166

open Complex Filter MeasureTheory Set Topology
open ProbabilityTheory
open scoped ENNReal NNReal Real

private lemma neg_one_zpow_neg_int (k : ℤ) : (-1 : ℝ) ^ (-k) = (-1 : ℝ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma neg_one_zpow_add_one_int (k : ℤ) : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

private lemma gaussianPDFReal_std_eq (y : ℝ) :
    gaussianPDFReal 0 1 y = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp

/-! ### Sparsity Threshold Function `thresholdG` -/

/-- The sparsity threshold function $G(a) = \int_{-a/2}^{a/2} g_a(x)\,\mathrm{d}x$. -/
noncomputable def thresholdG (a : ℝ) : ℝ :=
  ∫ x in (-a / 2)..(a / 2), alternatingGaussian a x

/-- Definitional unfolding of `Papers.«arxiv-2408.06166».thresholdG`. -/
lemma thresholdG_def (a : ℝ) :
    thresholdG a = ∫ x in (-a / 2)..(a / 2), alternatingGaussian a x :=
  rfl

/-- At $a = 0$, the threshold integral vanishes. -/
@[simp]
theorem thresholdG_zero : thresholdG 0 = 0 := by
  simp [thresholdG_def]

private lemma bin_prob_eq_intervalIntegral {a : ℝ} (ha : 0 ≤ a) (k : ℤ) :
    (gaussianReal 0 1).real (Ico ((k : ℝ) * a - a / 2) ((k : ℝ) * a + a / 2)) =
      ∫ x in (-a / 2)..(a / 2), gaussianPDFReal 0 1 (x + (k : ℝ) * a) := by
  rw [gaussianReal_real_eq_integral, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_right (fun y ↦ gaussianPDFReal 0 1 y) ((k : ℝ) * a)]
  congr 1 <;> ring

/-- The standard normal bin probabilities $\gamma([ka - a/2, ka + a/2))$ ($k \in \mathbb{Z}$)
sum to $1$ for every $a > 0$. -/
theorem hasSum_bin_prob_one {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℤ ↦
      (gaussianReal 0 1).real (Ico ((k : ℝ) * a - a / 2) ((k : ℝ) * a + a / 2))) 1 := by
  let U : ℤ → Set ℝ := fun k ↦ Ico ((k : ℝ) * a - a / 2) ((k : ℝ) * a + a / 2)
  have hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      nlinarith [hxi.2, hxj.1]
    · have hji' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      nlinarith [hxj.2, hxi.1]
  have hunion : (⋃ k : ℤ, U k) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, U, mem_Ico]
    refine ⟨⌊x / a + 1 / 2⌋, ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right
        (sub_le_iff_le_add.mpr (Int.floor_le (x / a + 1 / 2))) ha.le
      rw [div_mul_cancel₀ x ha.ne'] at h1
      linarith
    · have h1 : x / a < (⌊x / a + 1 / 2⌋ : ℝ) + 1 / 2 := by
        linarith [Int.lt_floor_add_one (x / a + 1 / 2)]
      have h2 := mul_lt_mul_of_pos_right h1 ha
      rw [div_mul_cancel₀ x ha.ne'] at h2
      linarith
  have hsum_int := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) hdisj
    (hunion.symm ▸ (integrableOn_univ.mpr (integrable_gaussianPDFReal 0 1)))
  rw [hunion, Measure.restrict_univ, integral_gaussianPDFReal_eq_one 0 one_ne_zero] at hsum_int
  exact hsum_int.congr_fun fun k ↦ gaussianReal_real_eq_integral (U k)

/-- Alternating bin-probability `HasSum` identity for $G(a)$ ($a > 0$):
$\sum_{k \in \mathbb{Z}} (-1)^k \gamma([ka - a/2, ka + a/2)) = G(a)$ for $\gamma = N(0, 1)$. -/
theorem hasSum_bin_prob_thresholdG {a : ℝ} (ha : 0 < a) :
    HasSum
      (fun k : ℤ ↦
        (-1 : ℝ) ^ k *
          (gaussianReal 0 1).real (Set.Ico ((k : ℝ) * a - a / 2) ((k : ℝ) * a + a / 2)))
      (thresholdG a) := by
  have hprob_sum := (hasSum_bin_prob_one ha).summable
  have halt_sum : Summable (fun k : ℤ ↦
      (-1 : ℝ) ^ k *
        (gaussianReal 0 1).real (Ico ((k : ℝ) * a - a / 2) ((k : ℝ) * a + a / 2))) :=
    hprob_sum.of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        abs_of_nonneg measureReal_nonneg]
  have hint : ∀ k : ℤ, Integrable (fun x : ℝ ↦
      (-1 : ℝ) ^ k * gaussianPDFReal 0 1 (x + (k : ℝ) * a))
      (volume.restrict (Ioc (-a / 2) (a / 2))) := fun k ↦ by
    refine Continuous.integrableOn_Ioc ?_
    simp_rw [gaussianPDFReal_std_eq]; fun_prop
  have hnorm_sum : Summable (fun k : ℤ ↦
      ∫ x in Ioc (-a / 2) (a / 2),
        ‖(-1 : ℝ) ^ k * gaussianPDFReal 0 1 (x + (k : ℝ) * a)‖) := by
    refine hprob_sum.congr fun k ↦ ?_
    rw [bin_prob_eq_intervalIntegral ha.le k, intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
  have htsum_eq : thresholdG a =
      ∑' k : ℤ, (-1 : ℝ) ^ k *
        (gaussianReal 0 1).real (Ico ((k : ℝ) * a - a / 2) ((k : ℝ) * a + a / 2)) := by
    rw [thresholdG_def, intervalIntegral.integral_of_le (by linarith)]
    simp_rw [alternatingGaussian_eq_tsum_gaussianPDFReal]
    rw [(integral_tsum_of_summable_integral_norm hint hnorm_sum).symm]
    refine tsum_congr fun k ↦ ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith),
      ← bin_prob_eq_intervalIntegral ha.le k]
  rw [htsum_eq]
  exact halt_sum.hasSum

/-- Alternating bin-probability `tsum` identity for $G(a)$ ($a > 0$). -/
theorem thresholdG_eq_tsum_bin_prob {a : ℝ} (ha : 0 < a) :
    ∑' k : ℤ,
        (-1 : ℝ) ^ k *
          (gaussianReal 0 1).real (Set.Ico ((k : ℝ) * a - a / 2) ((k : ℝ) * a + a / 2)) =
      thresholdG a :=
  (hasSum_bin_prob_thresholdG ha).tsum_eq

private lemma integral_cexp_odd_mode {a : ℝ} (ha : 0 < a) (m : ℤ) :
    ∫ x in (-a / 2)..(a / 2),
        cexp ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (a : ℂ)) =
      ((-1 : ℂ) ^ m * (2 * (a : ℂ)) / ((1 - 2 * (m : ℂ)) * (Real.pi : ℂ))) := by
  have hoddm : (2 * (m : ℂ) - 1) ≠ 0 := by
    intro h0; have : (2 * m - 1 : ℤ) = 0 := by exact_mod_cast h0
    omega
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set c : ℂ := (2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I / (a : ℂ)
  have hc_ne : c ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero hoddm hpi_ne) Complex.I_ne_zero) ha_ne
  let F : ℝ → ℂ := fun x ↦ cexp (c * (x : ℂ)) / c
  have hderiv : ∀ x ∈ Set.uIcc (-a / 2) (a / 2),
      HasDerivAt F
        (cexp ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (a : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        Complex.ofRealCLM.hasDerivAt.const_mul c
    simpa only [show c * (x : ℂ) =
        (2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (a : ℂ) by simp only [c]; ring,
      mul_div_cancel_right₀ _ hc_ne] using h1.cexp.div_const c
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ cexp ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (a : ℂ)))
      volume (-a / 2) (a / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp_pos : cexp (c * ((a / 2 : ℝ) : ℂ)) = (-1 : ℂ) ^ m * (-Complex.I) := by
    rw [show c * ((a / 2 : ℝ) : ℂ) =
        (m : ℂ) * ((Real.pi : ℂ) * Complex.I) + (-((Real.pi : ℂ) / 2 * Complex.I)) by
          simp only [c]; push_cast; field_simp [ha_ne]; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  have hexp_neg : cexp (c * ((-a / 2 : ℝ) : ℂ)) = (-1 : ℂ) ^ m * Complex.I := by
    rw [show c * ((-a / 2 : ℝ) : ℂ) =
        (-m : ℤ) * ((Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) / 2 * Complex.I by
          simp only [c]; push_cast; field_simp [ha_ne]; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I,
      zpow_neg, ← inv_zpow, inv_neg, inv_one, Complex.exp_pi_div_two_mul_I]
  simp only [F, hexp_pos, hexp_neg, c]
  have h1m : (1 - 2 * (m : ℂ)) ≠ 0 := fun h0 ↦ hoddm (by linear_combination -h0)
  field_simp [hc_ne, ha_ne, hpi_ne, hoddm, h1m, Complex.I_ne_zero]
  ring

private lemma summable_thresholdG_exp_abs {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦
      1 / (1 + 2 * (k : ℝ)) * Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * t)) := by
  have hexp : Summable (fun k : ℕ ↦ Real.exp (-t * (k : ℝ))) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg (-t))
      (Real.exp_lt_one_iff.mpr (by linarith))).congr fun k ↦ by
        rw [← Real.exp_nat_mul]; ring_nf
  refine hexp.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsq : (k : ℝ) ≤ (1 + 2 * (k : ℝ)) ^ 2 := by nlinarith
  have hdiv : 1 / (1 + 2 * (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  calc
    1 / (1 + 2 * (k : ℝ)) * Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * t)
      ≤ 1 * Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * t) :=
        mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)
    _ ≤ Real.exp (-t * (k : ℝ)) := by
        rw [one_mul, Real.exp_le_exp]; nlinarith

/-- Poisson-summation exponential series representation for $G(a)$ ($a > 0$):
$$G(a) = \frac{4}{\pi} \sum_{k = 0}^{\infty} \frac{(-1)^k}{1 + 2k}
\exp\left(-\frac{(1 + 2k)^2 \pi^2}{2 a^2}\right).$$ -/
theorem thresholdG_eq_tsum_exp {a : ℝ} (ha : 0 < a) :
    thresholdG a =
      (4 / Real.pi) *
        ∑' k : ℕ,
          (-1 : ℝ) ^ k / (1 + 2 * (k : ℝ)) *
            Real.exp (-((1 + 2 * (k : ℝ)) ^ 2 * Real.pi ^ 2) / (2 * a ^ 2)) := by
  apply Complex.ofReal_injective
  rw [thresholdG_def, intervalIntegral.integral_of_le (by linarith), ← integral_complex_ofReal]
  simp_rw [ofReal_alternatingGaussian_eq_poisson_tsum ha]
  rw [integral_const_mul]
  let term : ℤ → ℝ → ℂ := fun m x ↦
    cexp (-((2 * (m : ℂ) - 1) ^ 2 * (Real.pi : ℂ) ^ 2) / (2 * (a : ℂ) ^ 2) +
      (2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (a : ℂ))
  have hint : ∀ m : ℤ, Integrable (term m) (volume.restrict (Ioc (-a / 2) (a / 2))) :=
    fun m ↦ (by simp only [term]; fun_prop : Continuous (term m)).integrableOn_Ioc
  have hnorm_eq : ∀ (m : ℤ) (x : ℝ),
      ‖term m x‖ = Real.exp (-((2 * (m : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (2 * a ^ 2)) := by
    intro m x
    simp only [term, Complex.norm_exp]
    congr 1
    rw [show -((2 * (m : ℂ) - 1) ^ 2 * (Real.pi : ℂ) ^ 2) / (2 * (a : ℂ) ^ 2) +
          (2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (a : ℂ) =
        ((-((2 * (m : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (2 * a ^ 2) : ℝ) : ℂ) +
          (((2 * (m : ℝ) - 1) * Real.pi * x / a : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hnorm_sum : Summable (fun m : ℤ ↦ ∫ x in Ioc (-a / 2) (a / 2), ‖term m x‖) := by
    simp_rw [hnorm_eq]
    refine ((summable_poisson_bound ha).mul_left a).congr fun m ↦ ?_
    rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    ring
  change (a : ℂ)⁻¹ * ∫ x in Ioc (-a / 2) (a / 2), ∑' m : ℤ, term m x = _
  rw [(integral_tsum_of_summable_integral_norm hint hnorm_sum).symm, ← tsum_mul_left]
  have hterm_int : ∀ m : ℤ,
      (a : ℂ)⁻¹ * ∫ x in Ioc (-a / 2) (a / 2), term m x =
        (((2 / Real.pi) * ((-1 : ℝ) ^ m / (1 - 2 * (m : ℝ)) *
          Real.exp (-((2 * (m : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (2 * a ^ 2))) : ℝ) : ℂ) := by
    intro m
    rw [← intervalIntegral.integral_of_le (by linarith)]
    simp_rw [show ∀ x : ℝ, term m x =
        cexp (-((2 * (m : ℂ) - 1) ^ 2 * (Real.pi : ℂ) ^ 2) / (2 * (a : ℂ) ^ 2)) *
          cexp ((2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (a : ℂ)) from
      fun _ ↦ Complex.exp_add _ _]
    rw [intervalIntegral.integral_const_mul, integral_cexp_odd_mode ha m,
      show cexp (-((2 * (m : ℂ) - 1) ^ 2 * (Real.pi : ℂ) ^ 2) / (2 * (a : ℂ) ^ 2)) =
        ((Real.exp (-((2 * (m : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (2 * a ^ 2)) : ℝ) : ℂ) by
          rw [Complex.ofReal_exp]; push_cast; rfl]
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hoddm : (1 - 2 * (m : ℂ)) ≠ 0 := by
      intro h0; have : (1 - 2 * m : ℤ) = 0 := by exact_mod_cast h0
      omega
    push_cast
    field_simp [ha_ne, hpi_ne, hoddm]
  simp_rw [hterm_int]
  rw [← Complex.ofReal_tsum, Complex.ofReal_inj]
  let g : ℤ → ℝ := fun m ↦
    (-1 : ℝ) ^ (-m) / (1 + 2 * (m : ℝ)) *
      Real.exp (-((1 + 2 * (m : ℝ)) ^ 2 * Real.pi ^ 2) / (2 * a ^ 2))
  let h : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ k / (1 + 2 * (k : ℝ)) *
      Real.exp (-((1 + 2 * (k : ℝ)) ^ 2 * Real.pi ^ 2) / (2 * a ^ 2))
  have hh_sum : Summable h :=
    (summable_thresholdG_exp_abs (by positivity : 0 < Real.pi ^ 2 / (2 * a ^ 2))).alternating.congr
      fun k ↦ by
        simp only [h, div_eq_mul_one_div ((-1 : ℝ) ^ k)]
        rw [mul_assoc]
        congr 2
        congr 1
        ring
  have hneg_reindex :
      (∑' m : ℤ, (2 / Real.pi) * ((-1 : ℝ) ^ m / (1 - 2 * (m : ℝ)) *
        Real.exp (-((2 * (m : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (2 * a ^ 2)))) =
      (2 / Real.pi) * ∑' m : ℤ, g m := by
    rw [tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]
    congr 1
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.neg_apply, Int.cast_neg, g]
    congr 2
    · ring
    · congr 1; ring
  have hg_nat : ∀ k : ℕ, g k = h k := fun k ↦ by
    simp only [g, h, neg_one_zpow_neg_int, zpow_natCast, Int.cast_natCast]
  have hg_neg : ∀ k : ℕ, g (-((k : ℤ) + 1)) = h k := by
    intro k
    simp only [g, h, neg_neg, neg_one_zpow_add_one_int, zpow_natCast, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one]
    rw [show 1 + 2 * (-((k : ℝ) + 1)) = -(1 + 2 * (k : ℝ)) by ring,
      show (-(1 + 2 * (k : ℝ))) ^ 2 = (1 + 2 * (k : ℝ)) ^ 2 by ring, neg_div_neg_eq]
  rw [hneg_reindex, tsum_of_nat_of_neg_add_one (hh_sum.congr fun k ↦ (hg_nat k).symm)
    (hh_sum.congr fun k ↦ (hg_neg k).symm), tsum_congr hg_nat, tsum_congr hg_neg]
  dsimp only [h]
  ring

private noncomputable def thresholdGExpTerm (a : ℝ) (k : ℕ) : ℝ :=
  1 / (1 + 2 * (k : ℝ)) * Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * (Real.pi ^ 2 / (2 * a ^ 2)))

private lemma thresholdG_eq_four_div_pi_mul_tsum {a : ℝ} (ha : 0 < a) :
    thresholdG a = (4 / Real.pi) * ∑' k : ℕ, (-1 : ℝ) ^ k * thresholdGExpTerm a k := by
  rw [thresholdG_eq_tsum_exp ha]
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp only [thresholdGExpTerm, div_eq_mul_one_div ((-1 : ℝ) ^ k)]
  rw [mul_assoc]
  congr 2
  congr 1
  ring

private lemma strictAnti_thresholdG_exp_term {t : ℝ} (ht : 0 < t) :
    StrictAnti (fun k : ℕ ↦
      1 / (1 + 2 * (k : ℝ)) * Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * t)) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hdiv : 1 / (1 + 2 * ((k + 1 : ℕ) : ℝ)) < 1 / (1 + 2 * (k : ℝ)) :=
    one_div_lt_one_div_of_lt (by linarith) (by push_cast; linarith)
  have hexp : Real.exp (-(1 + 2 * ((k + 1 : ℕ) : ℝ)) ^ 2 * t) <
      Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * t) := by
    rw [Real.exp_lt_exp]
    have hsq : (1 + 2 * (k : ℝ)) ^ 2 < (1 + 2 * ((k + 1 : ℕ) : ℝ)) ^ 2 := by
      push_cast; nlinarith
    nlinarith
  exact mul_lt_mul'' hdiv hexp (by positivity) (by positivity)

/-- Leading-term alternating-series upper bound on $G(a)$ for $a > 0$:
$G(a) < \frac{4}{\pi} \exp(-\pi^2 / (2 a^2))$. -/
theorem thresholdG_lt_four_div_pi_mul_exp {a : ℝ} (ha : 0 < a) :
    thresholdG a < (4 / Real.pi) * Real.exp (-Real.pi ^ 2 / (2 * a ^ 2)) := by
  rw [thresholdG_eq_four_div_pi_mul_tsum ha]
  have ht : 0 < Real.pi ^ 2 / (2 * a ^ 2) := by positivity
  have hlt := alternating_tsum_lt_first_of_strictAnti (strictAnti_thresholdG_exp_term ht)
    (summable_thresholdG_exp_abs ht)
  have hf0 : thresholdGExpTerm a 0 = Real.exp (-Real.pi ^ 2 / (2 * a ^ 2)) := by
    simp only [thresholdGExpTerm, Nat.cast_zero, mul_zero, add_zero, div_self one_ne_zero,
      one_pow, one_mul]
    ring_nf
  exact mul_lt_mul_of_pos_left (hf0 ▸ hlt) (by positivity)

/-- Two-term alternating-series lower bound on $G(a)$ for $a > 0$:
$\frac{4}{\pi} \exp(-\pi^2 / (2 a^2)) (1 - \frac{1}{3} \exp(-4\pi^2 / a^2)) < G(a)$. -/
theorem four_div_pi_mul_exp_mul_lt_thresholdG {a : ℝ} (ha : 0 < a) :
    (4 / Real.pi) * Real.exp (-Real.pi ^ 2 / (2 * a ^ 2)) *
        (1 - (1 / 3) * Real.exp (-4 * Real.pi ^ 2 / a ^ 2)) <
      thresholdG a := by
  rw [thresholdG_eq_four_div_pi_mul_tsum ha]
  have ht : 0 < Real.pi ^ 2 / (2 * a ^ 2) := by positivity
  have hgt := first_sub_second_lt_alternating_tsum_of_strictAnti
    (strictAnti_thresholdG_exp_term ht) (summable_thresholdG_exp_abs ht)
  have hf01 : thresholdGExpTerm a 0 - thresholdGExpTerm a 1 =
      Real.exp (-Real.pi ^ 2 / (2 * a ^ 2)) *
        (1 - (1 / 3) * Real.exp (-4 * Real.pi ^ 2 / a ^ 2)) := by
    simp only [thresholdGExpTerm, Nat.cast_zero, Nat.cast_one]
    rw [mul_sub, mul_one, mul_left_comm (Real.exp _) (1 / 3), ← Real.exp_add]
    congr 1
    · norm_num
      ring_nf
    · congr 1
      · norm_num
      · congr 1
        ring
  simpa only [mul_assoc] using mul_lt_mul_of_pos_left (hf01 ▸ hgt) (by positivity)

/-- Strict positivity of the sparsity threshold $G(a)$ for every $a > 0$. -/
theorem thresholdG_pos {a : ℝ} (ha : 0 < a) : 0 < thresholdG a := by
  rw [thresholdG_eq_four_div_pi_mul_tsum ha]
  have ht : 0 < Real.pi ^ 2 / (2 * a ^ 2) := by positivity
  exact mul_pos (by positivity)
    (alternating_tsum_pos_of_strictAnti (strictAnti_thresholdG_exp_term ht)
      (summable_thresholdG_exp_abs ht))

/-- Strict upper bound comparing $G(a)$ to the standard Gaussian mass of $[-a/2, a/2]$ for
$a > 0$. -/
theorem thresholdG_lt_gaussianReal_closedBall {a : ℝ} (ha : 0 < a) :
    thresholdG a < (gaussianReal 0 1).real (Metric.closedBall 0 (a / 2)) := by
  rw [Real.closedBall_eq_Icc, zero_sub, ← neg_div, zero_add, gaussianReal_real_eq_integral,
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by linarith),
    thresholdG_def]
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
    rw [funext gaussianPDFReal_std_eq]; fun_prop
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith) (continuous_alternatingGaussian ha).continuousOn hpdf_cont.continuousOn
    (fun x hx ↦ ?_) ⟨0, ⟨by linarith, by linarith⟩,
      alternatingGaussian_lt_gaussianPDFReal_of_abs_lt_half ha (by simp [ha])⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [alternatingGaussian_half ha.ne']
    exact (gaussianPDFReal_pos 0 1 _ one_ne_zero).le
  · exact (alternatingGaussian_lt_gaussianPDFReal_of_abs_lt_half ha
      (abs_lt.mpr ⟨by linarith [hx.1], hlt⟩)).le

/-- Strict upper bound $G(a) < 1$ for every $a > 0$. -/
theorem thresholdG_lt_one {a : ℝ} (ha : 0 < a) : thresholdG a < 1 :=
  (thresholdG_lt_gaussianReal_closedBall ha).trans_le measureReal_le_one

end Papers.arxiv_2408_06166

end

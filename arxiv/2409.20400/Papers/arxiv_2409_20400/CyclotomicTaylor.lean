module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Roberto Tauraso, "Further study on MacMahon-type sums of divisors", arXiv:2409.20400v1,
   https://arxiv.org/abs/2409.20400, DOI: https://doi.org/10.1007/s40993-024-00611-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2409_20400.CyclotomicThetaEta

import PaperLib.AlgebraicGeometry.ModularCurve.CongruenceIndex
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2409_20400.ThetaBaseCases
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic

/-!
# Half-Binomial Convolutions and Pure-Weight Cyclotomic Taylor Quasimodularity

Half-binomial convolution expansions around $z_a \in \{1/6, 1/3, 1/4\}$, Taylor-jet extraction,
logarithmic derivatives of Dedekind $\eta$-quotients, and pure-weight $r$, depth
$\lfloor r / 2 \rfloor$ quasimodularity of the normalized theta Taylor ratios on $\Gamma_1(3)$,
$\Gamma_1(4)$, and $\Gamma_1(6)$ from Section 8 (`lines 666–690`) of
`main.tex` (`arXiv:2409.20400v1`), proved under standard Lean axioms.

## Main declarations

- `halfBinom`, `cyclotomicConvCoeff`, `hasSum_cyclotomicConvCoeff_mul_pow`,
  `sqrt_mul_tsum_cyclotomicConvCoeff_eq_varthetaHalf_div`,
  `tsum_cyclotomicConvCoeff_one_eq_varthetaHalf_div_eta`,
  `tsum_cyclotomicConvCoeff_neg_one_eq_varthetaHalf_div_eta`,
  `tsum_cyclotomicConvCoeff_zero_eq_varthetaHalf_div_eta`,
  `eventuallyEq_tsum_cyclotomicConvCoeff`: half-binomial convolution identities (`lines 666–689`).
- `iteratedDeriv_varthetaHalf_div_basePoint`: Taylor-jet extraction of `cyclotomicConvCoeff`.
- `cyclotomicLevel`, `logDeriv_cyclotomicEtaDenom_mem_quasiModularSubmodule`,
  `normalizedThetaQuotDeriv`, `normalizedThetaQuotDeriv_mem_quasiModularSubmodule`,
  `normalizedThetaQuotDeriv_mem_mixedQuasiModularSubmodule`: pure-weight $r$, depth
  $\lfloor r / 2 \rfloor$ quasimodularity at $z_a \in \{1/6, 1/3, 1/4\}$ (`line 690`).

## Source correspondence & errata

`main.tex`, Section 8 (`lines 666–690`); zero errata in this range.
-/

public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Filter Function Derivative Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Manifold MatrixGroups ModularForm Topology

namespace Papers.arxiv_2409_20400

open ModularForm

/-! ### 1. Half-Binomial Convolution Identities around $z_a \in \{1/6, 1/3, 1/4\}$ -/

section Convolutions

private lemma cyclotomic_param_facts' {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    a ∈ macMahonParamSet ∧ 0 < (a : ℝ) + 2 ∧ ((a : ℂ) + 2) ≠ 0 ∧ 1 ≤ ‖(a : ℂ) + 2‖ := by
  rcases Finset.mem_insert.mp ha with rfl | h1
  · refine ⟨by simp, by norm_num, by norm_num, ?_⟩
    rw [show ((-1 : ℤ) : ℂ) + 2 = 1 by norm_num, norm_one]
  · rcases Finset.mem_insert.mp h1 with rfl | h2
    · refine ⟨by simp, by norm_num, by norm_num, ?_⟩
      rw [show ((0 : ℤ) : ℂ) + 2 = 2 by norm_num, Complex.norm_ofNat]; norm_num
    · obtain rfl := Finset.mem_singleton.mp h2
      refine ⟨by simp, by norm_num, by norm_num, ?_⟩
      rw [show ((1 : ℤ) : ℂ) + 2 = 3 by norm_num, Complex.norm_ofNat]; norm_num

/-- The generalized half-binomial coefficient $\binom{1/2}{k} \in \mathbb{C}$. -/
def halfBinom (k : ℕ) : ℂ := Ring.choose (1 / 2 : ℂ) k

theorem halfBinom_def (k : ℕ) : halfBinom k = Ring.choose (1 / 2 : ℂ) k := (rfl)

@[simp] theorem halfBinom_zero : halfBinom 0 = 1 := by simp [halfBinom]

theorem halfBinom_one : halfBinom 1 = 1 / 2 := by simp [halfBinom]

/-- Newton's binomial series for $(1 + w)^{1/2}$ on $\|w\| < 1$. -/
theorem hasSum_halfBinom_mul_pow {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ halfBinom k * w ^ k) ((1 + w) ^ (1 / 2 : ℂ)) := by
  have hmem : w ∈ Metric.eball (0 : ℂ) 1 := by
    rwa [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, Metric.mem_ball, dist_zero_right]
  have hs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℂ))).hasSum hmem
  rw [zero_add] at hs
  exact hs.congr_fun fun _ ↦ by rw [binomialSeries_apply]; simp [halfBinom_def]

private lemma summable_norm_of_summable_larger_radius {c : ℕ → ℂ} {w : ℂ} {R : ℝ}
    (hR_pos : 0 < R) (hw : ‖w‖ < R) (hs : Summable fun k : ℕ ↦ c k * (R : ℂ) ^ k) :
    Summable fun k : ℕ ↦ ‖c k * w ^ k‖ := by
  have htend : Tendsto (fun k : ℕ ↦ ‖c k * (R : ℂ) ^ k‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hs.tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in Filter.cofinite, ‖c k * (R : ℂ) ^ k‖ ≤ 1 :=
    Nat.cofinite_eq_atTop ▸ htend.eventually (Iic_mem_nhds zero_lt_one)
  have hρ0 : 0 ≤ ‖w‖ / R := div_nonneg (norm_nonneg w) hR_pos.le
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one hρ0 ((div_lt_one hR_pos).mpr hw)) ?_
  filter_upwards [hev] with k hk
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at hk
  calc ‖c k‖ * ‖w‖ ^ k = (‖c k‖ * R ^ k) * (‖w‖ / R) ^ k := by
        rw [div_pow]; field_simp [pow_ne_zero k hR_pos.ne']
    _ ≤ 1 * (‖w‖ / R) ^ k := mul_le_mul_of_nonneg_right hk (pow_nonneg hρ0 k)
    _ = (‖w‖ / R) ^ k := one_mul _

/-- The $n$-th half-binomial convolution coefficient
$\sum_{k=0}^n \frac{1}{(a + 2)^k} \binom{1/2}{k} U_{n - k}(a, q(\tau))$. -/
def cyclotomicConvCoeff (a : ℤ) (n : ℕ) (τ : ℍ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (1 / ((a : ℂ) + 2) ^ k) * halfBinom k * macMahonUpper (a : ℂ) (n - k) τ

theorem cyclotomicConvCoeff_def (a : ℤ) (n : ℕ) (τ : ℍ) :
    cyclotomicConvCoeff a n τ =
      ∑ k ∈ Finset.range (n + 1),
        (1 / ((a : ℂ) + 2) ^ k) * halfBinom k * macMahonUpper (a : ℂ) (n - k) τ := (rfl)

@[simp]
theorem cyclotomicConvCoeff_zero (a : ℤ) (τ : ℍ) : cyclotomicConvCoeff a 0 τ = 1 := by
  simp [cyclotomicConvCoeff]

/-- Isolation of the leading $k = 0$ term $U_n(a, q(\tau))$ in `cyclotomicConvCoeff a n τ`. -/
theorem cyclotomicConvCoeff_eq_add_sum (a : ℤ) (n : ℕ) (τ : ℍ) :
    cyclotomicConvCoeff a n τ =
      macMahonUpper (a : ℂ) n τ +
        ∑ j ∈ Finset.range n,
          (1 / ((a : ℂ) + 2) ^ (j + 1)) * halfBinom (j + 1) *
            macMahonUpper (a : ℂ) (n - (j + 1)) τ := by
  rw [cyclotomicConvCoeff_def, Finset.sum_range_succ']; simp [add_comm]

/-- Cauchy-product expansion of `(1 + w / (a + 2)) ^ (1 / 2) * ∑' t, U_t(a, q(τ)) w ^ t` on
$\|w / (a + 2)\| < 1$. -/
theorem hasSum_cyclotomicConvCoeff_mul_pow {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (τ : ℍ)
    {w : ℂ} (hw : ‖w / ((a : ℂ) + 2)‖ < 1) :
    HasSum (fun n : ℕ ↦ cyclotomicConvCoeff a n τ * w ^ n)
      ((1 + w / ((a : ℂ) + 2)) ^ (1 / 2 : ℂ) * ∑' t : ℕ, macMahonUpper (a : ℂ) t τ * w ^ t) := by
  set u : ℂ := w / ((a : ℂ) + 2)
  have hq := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have ha2_ne : ((a : ℂ) + 2) ≠ 0 := (cyclotomic_param_facts' ha).2.2.1
  set ρ : ℝ := (‖u‖ + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg u]
  have hρ_lt1 : ‖(ρ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; dsimp [ρ]; linarith
  let f : ℕ → ℂ := fun k ↦ (1 / ((a : ℂ) + 2) ^ k) * halfBinom k * w ^ k
  let g : ℕ → ℂ := fun t ↦ macMahonUpper (a : ℂ) t τ * w ^ t
  have hf_eq : ∀ k : ℕ, f k = halfBinom k * u ^ k := fun k ↦ by
    dsimp [f, u]; rw [div_pow]; field_simp [pow_ne_zero k ha2_ne]
  have hf_hasSum : HasSum f ((1 + u) ^ (1 / 2 : ℂ)) :=
    (hasSum_halfBinom_mul_pow hw).congr_fun fun k ↦ by rw [hf_eq k]
  have hf_norm : Summable fun k : ℕ ↦ ‖f k‖ := by
    simp_rw [hf_eq]
    exact summable_norm_of_summable_larger_radius hρ_pos (by dsimp [ρ]; linarith)
      (hasSum_halfBinom_mul_pow hρ_lt1).summable
  have hg_norm : Summable fun t : ℕ ↦ ‖g t‖ :=
    summable_norm_of_summable_larger_radius (by positivity : 0 < ‖w‖ + 1) (by linarith)
      (by simpa [macMahonUpper_apply] using
        summable_macMahonSeries_mul_pow (a : ℂ) ((‖w‖ + 1 : ℝ) : ℂ) hq)
  have hprod_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hg_norm
  have htsum_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
  rw [hf_hasSum.tsum_eq] at htsum_eq
  have hterm : ∀ n : ℕ, (∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) =
      cyclotomicConvCoeff a n τ * w ^ n := fun n ↦ by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k m ↦ f k * g m),
      cyclotomicConvCoeff_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpow : w ^ k * w ^ (n - k) = w ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    dsimp [f, g]
    linear_combination (1 / ((a : ℂ) + 2) ^ k) * halfBinom k *
      macMahonUpper (a : ℂ) (n - k) τ * hpow
  exact (htsum_eq ▸ hprod_norm.of_norm.hasSum).congr_fun fun n ↦ (hterm n).symm

private lemma one_add_cpow_half_eq_of_re_pos {u : ℂ} (hu_re : 0 < u.re)
    (hu_sq : ‖u ^ 2 - 1‖ < 1) : (1 + (u ^ 2 - 1)) ^ (1 / 2 : ℂ) = u := by
  set x : ℂ := u ^ 2 - 1
  have hx_re : -1 < x.re := by linarith [Complex.abs_re_le_norm x, neg_abs_le x.re]
  have h1x_re : 0 < (1 + x).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have h1x_ne : 1 + x ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at h1x_re; linarith
  set v : ℂ := (1 + x) ^ (1 / 2 : ℂ)
  have hv_def : v = cexp (Complex.log (1 + x) * (1 / 2)) := Complex.cpow_def_of_ne_zero h1x_ne _
  have hv_sq : v ^ 2 = u ^ 2 := by
    rw [hv_def, sq, ← Complex.exp_add,
      show Complex.log (1 + x) * (1 / 2) + Complex.log (1 + x) * (1 / 2) = Complex.log (1 + x) by
        ring, Complex.exp_log h1x_ne]
    dsimp [x]; ring
  have hv_re : 0 < v.re := by
    rw [hv_def, Complex.exp_re,
      show (Complex.log (1 + x) * (1 / 2)).im = (1 + x).arg / 2 by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mul_comm, Complex.im_ofReal_mul,
          Complex.log_im]; ring]
    have harg_lt : (1 + x).arg < π := lt_of_le_of_ne (Complex.arg_le_pi _)
      (fun hpi ↦ by linarith [(Complex.arg_eq_pi_iff.mp hpi).1])
    have harg_gt : -π < (1 + x).arg := Complex.neg_pi_lt_arg _
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  rcases mul_eq_zero.mp (show (v - u) * (v + u) = 0 by linear_combination hv_sq) with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso; have h0 : (v + u).re = 0 := by rw [hadd, Complex.zero_re]
    rw [Complex.add_re] at h0; linarith

/-- Half-binomial convolution identity for $a \in \{-1, 0, 1\}$, $\tau \in \mathbb{H}$, and $z \in
\mathbb{C}$ with $\mathrm{Re}(\cos(\pi z)) > 0$ and $\|y_a(z) / (a + 2)\| < 1$. -/
theorem sqrt_mul_tsum_cyclotomicConvCoeff_eq_varthetaHalf_div {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (τ : ℍ) {z : ℂ}
    (hre : 0 < (Complex.cos (π * z)).re) (hy : ‖cyclotomicCoord a z / ((a : ℂ) + 2)‖ < 1) :
    (Real.sqrt ((a : ℝ) + 2) : ℂ) *
        (∑' n : ℕ, cyclotomicConvCoeff a n τ * cyclotomicCoord a z ^ n) =
      varthetaHalf τ z / cyclotomicEtaDenom a τ := by
  obtain ⟨ha_mem, ha2_pos, ha2_ne, -⟩ := cyclotomic_param_facts' ha
  set sR : ℝ := Real.sqrt ((a : ℝ) + 2)
  have hsR_pos : 0 < sR := Real.sqrt_pos.mpr ha2_pos
  have hsR_ne : (sR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsR_pos.ne'
  have hsR_sq : (sR : ℂ) ^ 2 = (a : ℂ) + 2 := by
    have hR : sR ^ 2 = (a : ℝ) + 2 := Real.sq_sqrt ha2_pos.le
    exact_mod_cast hR
  set u : ℂ := 2 * Complex.cos (π * z) / (sR : ℂ)
  have hu_re : 0 < u.re := by
    rw [show u = ((2 / sR : ℝ) : ℂ) * Complex.cos (π * z) by dsimp [u]; push_cast; ring,
      Complex.re_ofReal_mul]
    exact mul_pos (by positivity) hre
  have hcos_dupl : (2 * Complex.cos (π * z)) ^ 2 = cyclotomicCoord a z + ((a : ℂ) + 2) := by
    rw [cyclotomicCoord_apply, Complex.cos, Complex.cos,
      show 2 * π * z * I = (π * z * I) + (π * z * I) by ring,
      show -(2 * π * z) * I = (-(π * z) * I) + (-(π * z) * I) by ring,
      Complex.exp_add, Complex.exp_add]
    have hprod : cexp (π * z * I) * cexp (-(π * z) * I) = 1 := by
      rw [← Complex.exp_add, show π * z * I + -(π * z) * I = 0 by ring, Complex.exp_zero]
    linear_combination 2 * hprod
  have hu_sq_eq : u ^ 2 - 1 = cyclotomicCoord a z / ((a : ℂ) + 2) := by
    dsimp [u]; rw [div_pow, hcos_dupl, hsR_sq]; field_simp [ha2_ne]; ring
  rw [(hasSum_cyclotomicConvCoeff_mul_pow ha τ hy).tsum_eq, ← hu_sq_eq,
    one_add_cpow_half_eq_of_re_pos hu_re (hu_sq_eq ▸ hy), ← mul_assoc,
    show (sR : ℂ) * u = 2 * Complex.cos (π * z) from mul_div_cancel₀ _ hsR_ne]
  exact cos_mul_tsum_macMahonUpper_eq_varthetaHalf_div ha_mem τ z

/-- Specialized Dedekind $\eta$-quotient convolution identity for $a = 1$ around $z = 1/6$. -/
theorem tsum_cyclotomicConvCoeff_one_eq_varthetaHalf_div_eta (τ : ℍ) {z : ℂ}
    (hre : 0 < (Complex.cos (π * z)).re) (hy : ‖cyclotomicCoord 1 z / 3‖ < 1) :
    (∑' n : ℕ, cyclotomicConvCoeff 1 n τ * cyclotomicCoord 1 z ^ n) =
      (1 / (Real.sqrt 3 : ℂ)) * (varthetaHalf τ z / η (3 * (τ : ℂ))) := by
  have hy' : ‖cyclotomicCoord 1 z / (((1 : ℤ) : ℂ) + 2)‖ < 1 := by
    rwa [show (((1 : ℤ) : ℂ) + 2) = 3 by norm_num]
  have h := sqrt_mul_tsum_cyclotomicConvCoeff_eq_varthetaHalf_div (a := 1) (by simp) τ hre hy'
  rw [Int.cast_one, show (1 : ℝ) + 2 = 3 by norm_num, cyclotomicEtaDenom_one] at h
  have hsq : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  exact mul_left_cancel₀ hsq (by rw [h]; field_simp [hsq])

/-- Specialized Dedekind $\eta$-quotient convolution identity for $a = -1$ around $z = 1/3$. -/
theorem tsum_cyclotomicConvCoeff_neg_one_eq_varthetaHalf_div_eta (τ : ℍ) {z : ℂ}
    (hre : 0 < (Complex.cos (π * z)).re) (hy : ‖cyclotomicCoord (-1) z‖ < 1) :
    (∑' n : ℕ, cyclotomicConvCoeff (-1) n τ * cyclotomicCoord (-1) z ^ n) =
      η (2 * (τ : ℂ)) * η (3 * (τ : ℂ)) * varthetaHalf τ z /
        (η (τ : ℂ) ^ 2 * η (6 * (τ : ℂ))) := by
  have hy' : ‖cyclotomicCoord (-1) z / (((-1 : ℤ) : ℂ) + 2)‖ < 1 := by
    rwa [show (((-1 : ℤ) : ℂ) + 2) = 1 by norm_num, div_one]
  have h := sqrt_mul_tsum_cyclotomicConvCoeff_eq_varthetaHalf_div (a := -1) (by simp) τ hre hy'
  rw [Int.cast_neg, Int.cast_one, show (-1 : ℝ) + 2 = 1 by norm_num, Real.sqrt_one,
    Complex.ofReal_one, one_mul, cyclotomicEtaDenom_neg_one] at h
  rw [h, div_div_eq_mul_div, mul_comm (varthetaHalf τ z), mul_assoc]

/-- Specialized Dedekind $\eta$-quotient convolution identity for $a = 0$ around $z = 1/4$. -/
theorem tsum_cyclotomicConvCoeff_zero_eq_varthetaHalf_div_eta (τ : ℍ) {z : ℂ}
    (hre : 0 < (Complex.cos (π * z)).re) (hy : ‖cyclotomicCoord 0 z / 2‖ < 1) :
    (∑' n : ℕ, cyclotomicConvCoeff 0 n τ * cyclotomicCoord 0 z ^ n) =
      (1 / (Real.sqrt 2 : ℂ)) *
        (η (2 * (τ : ℂ)) * varthetaHalf τ z / (η (τ : ℂ) * η (4 * (τ : ℂ)))) := by
  have hy' : ‖cyclotomicCoord 0 z / (((0 : ℤ) : ℂ) + 2)‖ < 1 := by
    rwa [show (((0 : ℤ) : ℂ) + 2) = 2 by norm_num]
  have h := sqrt_mul_tsum_cyclotomicConvCoeff_eq_varthetaHalf_div (a := 0) (by simp) τ hre hy'
  rw [Int.cast_zero, show (0 : ℝ) + 2 = 2 by norm_num, cyclotomicEtaDenom_zero] at h
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  refine mul_left_cancel₀ hsq ?_
  rw [h, div_div_eq_mul_div, mul_comm (varthetaHalf τ z)]; field_simp [hsq]

/-- Local equality on a neighborhood of $z_a$ ($a \in \{-1, 0, 1\}$) between the half-binomial
convolution series and $\vartheta_{1/2}(\tau, z) / \vartheta_{1/2}(\tau, z_a)$. -/
theorem eventuallyEq_tsum_cyclotomicConvCoeff {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ))
    (τ : ℍ) :
    (fun z : ℂ ↦ ∑' n : ℕ, cyclotomicConvCoeff a n τ * cyclotomicCoord a z ^ n) =ᶠ[
        𝓝 (cyclotomicBasePoint a)]
      fun z : ℂ ↦ varthetaHalf τ z / varthetaHalf τ (cyclotomicBasePoint a) := by
  set z₀ : ℂ := cyclotomicBasePoint a
  have ha2_pos := (cyclotomic_param_facts' ha).2.1
  have hsR_pos : 0 < Real.sqrt ((a : ℝ) + 2) := Real.sqrt_pos.mpr ha2_pos
  have hsR_ne : (Real.sqrt ((a : ℝ) + 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsR_pos.ne'
  have hre₀ : 0 < (Complex.cos (π * z₀)).re := by
    have hc := two_mul_cos_pi_mul_basePoint ha
    rw [show Complex.cos (π * z₀) = ((Real.sqrt ((a : ℝ) + 2) / 2 : ℝ) : ℂ) by
      push_cast; linear_combination hc / 2, Complex.ofReal_re]
    positivity
  have hy₀ : ‖cyclotomicCoord a z₀ / ((a : ℂ) + 2)‖ < 1 := by
    rw [cyclotomicCoord_basePoint ha, zero_div, norm_zero]; exact zero_lt_one
  have hcont_re : Continuous fun z : ℂ ↦ (Complex.cos (π * z)).re :=
    Complex.continuous_re.comp (Complex.continuous_cos.comp (continuous_const.mul continuous_id))
  have hcont_y : Continuous fun z : ℂ ↦ ‖cyclotomicCoord a z / ((a : ℂ) + 2)‖ :=
    continuous_norm.comp (((differentiable_cyclotomicCoord a).continuous).div_const _)
  filter_upwards [(isOpen_lt continuous_const hcont_re).mem_nhds hre₀,
    (isOpen_lt hcont_y continuous_const).mem_nhds hy₀] with z hre hy
  refine mul_left_cancel₀ hsR_ne ?_
  rw [sqrt_mul_tsum_cyclotomicConvCoeff_eq_varthetaHalf_div ha τ hre hy, varthetaHalf_basePoint ha]
  field_simp [hsR_ne, cyclotomicEtaDenom_ne_zero ha τ]

end Convolutions

/-! ### 2. Taylor-Jet Extraction of Half-Binomial Convolution Coefficients -/

section TaylorJet

private lemma iteratedDeriv_vanishing_pow_mul {y : ℂ → ℂ} {z₀ : ℂ} (hy : AnalyticAt ℂ y z₀)
    (hy0 : y z₀ = 0) :
    ∀ m : ℕ,
      (∀ (k : ℕ) {F : ℂ → ℂ}, m < k → AnalyticAt ℂ F z₀ →
        iteratedDeriv m (fun z ↦ y z ^ k * F z) z₀ = 0) ∧
      (∀ {F : ℂ → ℂ}, AnalyticAt ℂ F z₀ →
        iteratedDeriv m (fun z ↦ y z ^ m * F z) z₀ =
          (m.factorial : ℂ) * deriv y z₀ ^ m * F z₀)
  | 0 => ⟨fun k {_} hk _ ↦ by simp [hy0, zero_pow hk.ne'], fun _ ↦ by simp⟩
  | m + 1 => by
    obtain ⟨ih_lt, ih_eq⟩ := iteratedDeriv_vanishing_pow_mul hy hy0 m
    have hstep (j : ℕ) {F : ℂ → ℂ} (hF : AnalyticAt ℂ F z₀) :
        iteratedDeriv (m + 1) (fun z ↦ y z ^ (j + 1) * F z) z₀ =
          iteratedDeriv m (fun w ↦ y w ^ j * (((j + 1 : ℕ) : ℂ) * deriv y w * F w)) z₀ +
            iteratedDeriv m (fun w ↦ y w ^ (j + 1) * deriv F w) z₀ := by
      have hev : deriv (fun z ↦ y z ^ (j + 1) * F z) =ᶠ[𝓝 z₀]
          (fun w ↦ y w ^ j * (((j + 1 : ℕ) : ℂ) * deriv y w * F w)) +
            (fun w ↦ y w ^ (j + 1) * deriv F w) := by
        filter_upwards [hy.eventually_analyticAt, hF.eventually_analyticAt] with w hyw hFw
        have hd := (hyw.differentiableAt.hasDerivAt.pow (j + 1)).mul hFw.differentiableAt.hasDerivAt
        have hfun : (y ^ (j + 1) * F) = fun z ↦ y z ^ (j + 1) * F z := rfl
        rw [← hfun, hd.deriv, Nat.add_sub_cancel]; simp only [Pi.pow_apply, Pi.add_apply]; ring
      have ha1 : AnalyticAt ℂ (fun w ↦ y w ^ j * (((j + 1 : ℕ) : ℂ) * deriv y w * F w)) z₀ :=
        (hy.pow j).mul ((analyticAt_const.mul hy.deriv).mul hF)
      have ha2 : AnalyticAt ℂ (fun w ↦ y w ^ (j + 1) * deriv F w) z₀ := (hy.pow _).mul hF.deriv
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq]
      exact iteratedDeriv_add ha1.contDiffAt ha2.contDiffAt
    refine ⟨fun k {F} hk hF ↦ ?_, fun {F} hF ↦ ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      rw [hstep j hF,
        ih_lt j (F := fun w ↦ ((j + 1 : ℕ) : ℂ) * deriv y w * F w) (by omega)
          ((analyticAt_const.mul hy.deriv).mul hF),
        ih_lt (j + 1) (by omega) hF.deriv, add_zero]
    · rw [hstep m hF,
        ih_eq (F := fun w ↦ ((m + 1 : ℕ) : ℂ) * deriv y w * F w)
          ((analyticAt_const.mul hy.deriv).mul hF),
        ih_lt (m + 1) (Nat.lt_succ_self m) hF.deriv, add_zero, Nat.factorial_succ, pow_succ]
      push_cast; ring

private lemma analyticAt_cyclotomicConvTail {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (τ : ℍ)
    (M : ℕ) : AnalyticAt ℂ (fun w : ℂ ↦ ∑' k : ℕ, cyclotomicConvCoeff a (k + M) τ * w ^ k) 0 := by
  have ha2_ge : 1 ≤ ‖(a : ℂ) + 2‖ := (cyclotomic_param_facts' ha).2.2.2
  have hc : ∀ {q : ℂ}, ‖q‖ < 1 →
      HasSum (fun k : ℕ ↦ cyclotomicConvCoeff a (k + M) τ * q ^ k)
        (∑' k : ℕ, cyclotomicConvCoeff a (k + M) τ * q ^ k) := fun {q} hq ↦ by
    have hq_div : ‖q / ((a : ℂ) + 2)‖ < 1 := by
      rw [norm_div]; exact (div_le_self (norm_nonneg q) ha2_ge).trans_lt hq
    rcases eq_or_ne q 0 with rfl | hq0
    · exact ((hasSum_ite_eq 0 (cyclotomicConvCoeff a M τ)).congr_fun fun k ↦ by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · simp [hk0]).summable.hasSum
    · have hs :=
        (summable_nat_add_iff M).mpr (hasSum_cyclotomicConvCoeff_mul_pow ha τ hq_div).summable
      refine ((hs.mul_right (q ^ M)⁻¹).congr fun k ↦ ?_).hasSum
      rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero M hq0), mul_one]
  exact (hasFPowerSeriesOnBall_of_hasSum_unitDisk hc).analyticAt

/-- Taylor-jet extraction of `cyclotomicConvCoeff` from $\vartheta_{1/2}(\tau, z) /
\vartheta_{1/2}(\tau, z_a)$ for $a \in \{-1, 0, 1\}$ and $m \in \mathbb{N}$. -/
theorem iteratedDeriv_varthetaHalf_div_basePoint {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ))
    (m : ℕ) (τ : ℍ) :
    iteratedDeriv m (fun z : ℂ ↦ varthetaHalf τ z / varthetaHalf τ (cyclotomicBasePoint a))
        (cyclotomicBasePoint a) =
      (m.factorial : ℂ) * deriv (cyclotomicCoord a) (cyclotomicBasePoint a) ^ m *
          cyclotomicConvCoeff a m τ +
        ∑ n ∈ Finset.range m,
          iteratedDeriv m (fun z : ℂ ↦ cyclotomicCoord a z ^ n) (cyclotomicBasePoint a) *
            cyclotomicConvCoeff a n τ := by
  set z₀ : ℂ := cyclotomicBasePoint a
  have ha2_ge : 1 ≤ ‖(a : ℂ) + 2‖ := (cyclotomic_param_facts' ha).2.2.2
  let R : ℂ → ℂ := fun w ↦ ∑' k : ℕ, cyclotomicConvCoeff a (k + (m + 1)) τ * w ^ k
  have hR_an : AnalyticAt ℂ R (cyclotomicCoord a z₀) := by
    rw [cyclotomicCoord_basePoint ha]; exact analyticAt_cyclotomicConvTail ha τ (m + 1)
  have hy_an : AnalyticAt ℂ (cyclotomicCoord a) z₀ := analyticAt_cyclotomicCoord a z₀
  have hcomp_an : AnalyticAt ℂ (fun z ↦ R (cyclotomicCoord a z)) z₀ := hR_an.comp hy_an
  have hcont_y : Continuous fun z : ℂ ↦ ‖cyclotomicCoord a z‖ :=
    continuous_norm.comp (differentiable_cyclotomicCoord a).continuous
  have hy0_lt : ‖cyclotomicCoord a z₀‖ < 1 := by
    rw [cyclotomicCoord_basePoint ha, norm_zero]; exact zero_lt_one
  let S : ℕ → ℂ → ℂ := fun n z ↦ cyclotomicConvCoeff a n τ * cyclotomicCoord a z ^ n
  have hS_cd (n : ℕ) : ContDiffAt ℂ m (S n) z₀ := by
    change ContDiffAt ℂ m (fun z ↦ cyclotomicConvCoeff a n τ * (cyclotomicCoord a ^ n) z) z₀
    exact contDiffAt_const.mul (hy_an.pow n).contDiffAt
  have hev_split : (fun z : ℂ ↦ varthetaHalf τ z / varthetaHalf τ z₀) =ᶠ[𝓝 z₀]
      (∑ n ∈ Finset.range (m + 1), S n) +
        fun z : ℂ ↦ cyclotomicCoord a z ^ (m + 1) * R (cyclotomicCoord a z) := by
    filter_upwards [(eventuallyEq_tsum_cyclotomicConvCoeff ha τ).symm,
      (isOpen_lt hcont_y continuous_const).mem_nhds hy0_lt] with z htheta hyz
    have hy_div : ‖cyclotomicCoord a z / ((a : ℂ) + 2)‖ < 1 := by
      rw [norm_div]; exact (div_le_self (norm_nonneg _) ha2_ge).trans_lt hyz
    have hs := (hasSum_cyclotomicConvCoeff_mul_pow ha τ hy_div).summable
    rw [htheta, ← hs.sum_add_tsum_nat_add (m + 1), Pi.add_apply, Finset.sum_apply]
    congr 1; dsimp [R]; rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [pow_add]; ring
  have hsum_cd : ContDiffAt ℂ m (∑ n ∈ Finset.range (m + 1), S n) z₀ := by
    rw [show (∑ n ∈ Finset.range (m + 1), S n) = fun z ↦ ∑ n ∈ Finset.range (m + 1), S n z by
      ext z; simp]
    exact ContDiffAt.sum fun n _ ↦ hS_cd n
  have hrem_cd : ContDiffAt ℂ m
      (fun z : ℂ ↦ cyclotomicCoord a z ^ (m + 1) * R (cyclotomicCoord a z)) z₀ :=
    ((hy_an.pow (m + 1)).mul hcomp_an).contDiffAt
  have hrem0 : iteratedDeriv m
      (fun z : ℂ ↦ cyclotomicCoord a z ^ (m + 1) * R (cyclotomicCoord a z)) z₀ = 0 :=
    (iteratedDeriv_vanishing_pow_mul hy_an (cyclotomicCoord_basePoint ha) m).1 (m + 1)
      (Nat.lt_succ_self m) hcomp_an
  have hdiag : iteratedDeriv m (fun z : ℂ ↦ cyclotomicCoord a z ^ m) z₀ =
      (m.factorial : ℂ) * deriv (cyclotomicCoord a) z₀ ^ m := by
    simpa using (iteratedDeriv_vanishing_pow_mul hy_an (cyclotomicCoord_basePoint ha) m).2
      (F := fun _ ↦ 1) analyticAt_const
  rw [hev_split.iteratedDeriv_eq, iteratedDeriv_add hsum_cd hrem_cd, hrem0, add_zero,
    iteratedDeriv_sum fun n _ ↦ hS_cd n, Finset.sum_range_succ]
  simp_rw [S, iteratedDeriv_const_mul_field]
  have hcomm :
      (∑ x ∈ Finset.range m,
        cyclotomicConvCoeff a x τ * iteratedDeriv m (fun z ↦ cyclotomicCoord a z ^ x) z₀) =
      ∑ x ∈ Finset.range m,
        iteratedDeriv m (fun z ↦ cyclotomicCoord a z ^ x) z₀ * cyclotomicConvCoeff a x τ :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hdiag, hcomm]; ring

end TaylorJet

/-! ### 3. Logarithmic Derivatives of Dedekind $\eta$-Quotients -/

section LogDerivEta

/-- The congruence level $N_a \in \{3, 4, 6\}$ associated to $a \in \{1, 0, -1\}$. -/
def cyclotomicLevel (a : ℤ) : ℕ :=
  if a = 1 then 3 else if a = 0 then 4 else 6

theorem cyclotomicLevel_def (a : ℤ) :
    cyclotomicLevel a = if a = 1 then 3 else if a = 0 then 4 else 6 := (rfl)

@[simp] theorem cyclotomicLevel_one : cyclotomicLevel 1 = 3 := by simp [cyclotomicLevel]

@[simp] theorem cyclotomicLevel_zero : cyclotomicLevel 0 = 4 := by simp [cyclotomicLevel]

@[simp] theorem cyclotomicLevel_neg_one : cyclotomicLevel (-1) = 6 := by simp [cyclotomicLevel]

private def etaScaled (d : ℕ) (τ : ℍ) : ℂ := η ((d : ℂ) * (τ : ℂ))

private lemma etaScaled_props (d : ℕ) (hd : 1 ≤ d) :
    (∀ τ : ℍ, etaScaled d τ ≠ 0) ∧
      MDiff (etaScaled d) ∧
      (fun τ : ℍ ↦ D (etaScaled d) τ / etaScaled d τ) ∈ quasiModularSubmodule (Gamma0 d) 2 1 := by
  have : NeZero d := ⟨Nat.pos_iff_ne_zero.mp hd⟩
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have him (w : ℂ) (hw : 0 < w.im) : 0 < ((d : ℂ) * w).im := by
    rw [show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
    exact mul_pos hd_pos hw
  have hne (τ : ℍ) : etaScaled d τ ≠ 0 := ModularForm.eta_ne_zero (him τ τ.im_pos)
  have hderiv_aux (τ : ℍ) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (etaScaled d) τ ∧
        D (etaScaled d) τ / etaScaled d τ =
          ((d : ℂ) / 24) * EisensteinSeries.E2 (TauCeti.scaleGL d • τ) := by
    have hev : (etaScaled d ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)] fun w : ℂ ↦ η ((d : ℂ) * w) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
      simp [etaScaled, ofComplex_apply_of_im_pos hw]
    have hd_eta := (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
      (him τ τ.im_pos)).hasDerivAt
    have hd_comp : HasDerivAt (fun w : ℂ ↦ η ((d : ℂ) * w))
        (deriv eta ((d : ℂ) * (τ : ℂ)) * (d : ℂ)) (τ : ℂ) :=
      hd_eta.comp (τ : ℂ) (by simpa using (hasDerivAt_id (τ : ℂ)).const_mul (d : ℂ))
    refine ⟨mdifferentiableAt_iff.mpr (hd_comp.differentiableAt.congr_of_eventuallyEq hev), ?_⟩
    set τd : ℍ := TauCeti.scaleGL d • τ
    have hτd : (τd : ℂ) = (d : ℂ) * (τ : ℂ) := TauCeti.coe_scaleGL_smul τ
    have hlog := ModularForm.logDeriv_eta_eq_E2 τd
    rw [logDeriv_apply] at hlog
    rw [Derivative.normalizedDerivOfComplex, hev.deriv_eq, hd_comp.deriv, etaScaled, ← hτd,
      show (2 * π * I)⁻¹ * (deriv eta (τd : ℂ) * (d : ℂ)) / η (τd : ℂ) =
        (2 * π * I)⁻¹ * (d : ℂ) * (deriv eta (τd : ℂ) / η (τd : ℂ)) by ring, hlog]
    field_simp [h2piI]; ring
  refine ⟨hne, fun τ ↦ (hderiv_aux τ).1, ?_⟩
  have hE2_scaled : (fun τ : ℍ ↦ EisensteinSeries.E2 (TauCeti.scaleGL d • τ)) =
      (1 / (d : ℂ)) • (EisensteinSeries.E2 - ⇑(TauCeti.EisensteinSeries.correctedE2 d)) := by
    ext τ; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      TauCeti.EisensteinSeries.correctedE2_apply]
    field_simp [hd_ne]; ring
  have hcorr_mem : (⇑(TauCeti.EisensteinSeries.correctedE2 d) : ℍ → ℂ) ∈
      quasiModularSubmodule (Gamma0 d) 2 1 :=
    mono_depth_quasiModularSubmodule (Nat.zero_le 1)
      (mem_quasiModularSubmodule_zero_iff.mpr ⟨TauCeti.EisensteinSeries.correctedE2 d, rfl⟩)
  rw [show (fun τ : ℍ ↦ D (etaScaled d) τ / etaScaled d τ) =
    ((d : ℂ) / 24) • fun τ : ℍ ↦ EisensteinSeries.E2 (TauCeti.scaleGL d • τ) by
      ext τ; exact (hderiv_aux τ).2, hE2_scaled]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (sub_mem (E2_mem_quasiModularSubmodule _) hcorr_mem))

private lemma logDeriv_mul_upper {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (hf0 : ∀ τ, f τ ≠ 0) (hg0 : ∀ τ, g τ ≠ 0) :
    (fun τ : ℍ ↦ D (f * g) τ / (f * g) τ) =
      (fun τ : ℍ ↦ D f τ / f τ) + fun τ : ℍ ↦ D g τ / g τ := by
  ext τ; rw [normalizedDerivOfComplex_mul f g hf hg, Pi.add_apply, Pi.mul_apply, Pi.mul_apply,
    Pi.mul_apply, Pi.add_apply]; field_simp [hf0 τ, hg0 τ]

private lemma logDeriv_div_upper {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (hf0 : ∀ τ, f τ ≠ 0) (hg0 : ∀ τ, g τ ≠ 0) :
    MDiff (f / g) ∧
      (fun τ : ℍ ↦ D (f / g) τ / (f / g) τ) =
        (fun τ : ℍ ↦ D f τ / f τ) - fun τ : ℍ ↦ D g τ / g τ := by
  have hq_mdiff : MDiff (f / g) := hf.div hg hg0
  have hq0 : ∀ τ, (f / g) τ ≠ 0 := fun τ ↦ div_ne_zero (hf0 τ) (hg0 τ)
  have hprod : (f / g) * g = f := by ext τ; exact div_mul_cancel₀ (f τ) (hg0 τ)
  have hlog := logDeriv_mul_upper hq_mdiff hg hq0 hg0
  rw [hprod] at hlog
  refine ⟨hq_mdiff, ?_⟩
  ext τ; have hτ := congrFun hlog τ; simp only [Pi.add_apply, Pi.sub_apply] at hτ ⊢
  linear_combination -hτ

private lemma cyclotomicEtaDenom_eq_etaScaled :
    cyclotomicEtaDenom 1 = etaScaled 3 ∧
      cyclotomicEtaDenom 0 = (etaScaled 1 * etaScaled 4) / etaScaled 2 ∧
      cyclotomicEtaDenom (-1) =
        (etaScaled 1 * etaScaled 1 * etaScaled 6) / (etaScaled 2 * etaScaled 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext τ
  · simp [etaScaled, cyclotomicEtaDenom_one]
  · simp [etaScaled, cyclotomicEtaDenom_zero]
  · simp [etaScaled, cyclotomicEtaDenom_neg_one, sq]

/-- Holomorphy on $\mathbb{H}$ of `cyclotomicEtaDenom a` for $a \in \{-1, 0, 1\}$. -/
theorem mdifferentiable_cyclotomicEtaDenom {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    MDiff (cyclotomicEtaDenom a) := by
  obtain ⟨-, h1_md, -⟩ := etaScaled_props 1 le_rfl
  obtain ⟨h2_ne, h2_md, -⟩ := etaScaled_props 2 (by norm_num)
  obtain ⟨h3_ne, h3_md, -⟩ := etaScaled_props 3 (by norm_num)
  obtain ⟨-, h4_md, -⟩ := etaScaled_props 4 (by norm_num)
  obtain ⟨-, h6_md, -⟩ := etaScaled_props 6 (by norm_num)
  rcases Finset.mem_insert.mp ha with rfl | h1
  · rw [cyclotomicEtaDenom_eq_etaScaled.2.2]
    exact ((h1_md.mul h1_md).mul h6_md).div (h2_md.mul h3_md)
      fun τ ↦ mul_ne_zero (h2_ne τ) (h3_ne τ)
  · rcases Finset.mem_insert.mp h1 with rfl | h2
    · rw [cyclotomicEtaDenom_eq_etaScaled.2.1]; exact (h1_md.mul h4_md).div h2_md h2_ne
    · obtain rfl := Finset.mem_singleton.mp h2; rw [cyclotomicEtaDenom_eq_etaScaled.1]; exact h3_md

/-- Weight-$2$, depth-$1$ quasimodularity of $D(\mathrm{cyclotomicEtaDenom}\,a) /
\mathrm{cyclotomicEtaDenom}\,a$ on $\Gamma_1(N_a)$ for $a \in \{-1, 0, 1\}$. -/
theorem logDeriv_cyclotomicEtaDenom_mem_quasiModularSubmodule {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) :
    (fun τ : ℍ ↦ D (cyclotomicEtaDenom a) τ / cyclotomicEtaDenom a τ) ∈
      quasiModularSubmodule (Gamma1 (cyclotomicLevel a)) 2 1 := by
  have hlift {d N : ℕ} (hd : 1 ≤ d) (hdvd : d ∣ N) :
      (fun τ : ℍ ↦ D (etaScaled d) τ / etaScaled d τ) ∈ quasiModularSubmodule (Gamma1 N) 2 1 :=
    anti_group_quasiModularSubmodule ((Gamma1_in_Gamma0 N).trans (Gamma0_le_Gamma0_of_dvd hdvd))
      2 1 (etaScaled_props d hd).2.2
  obtain ⟨h1_ne, h1_md, -⟩ := etaScaled_props 1 le_rfl
  obtain ⟨h2_ne, h2_md, -⟩ := etaScaled_props 2 (by norm_num)
  obtain ⟨h3_ne, h3_md, -⟩ := etaScaled_props 3 (by norm_num)
  obtain ⟨h4_ne, h4_md, -⟩ := etaScaled_props 4 (by norm_num)
  obtain ⟨h6_ne, h6_md, -⟩ := etaScaled_props 6 (by norm_num)
  rcases Finset.mem_insert.mp ha with rfl | h1
  · simp only [cyclotomicLevel_neg_one, cyclotomicEtaDenom_eq_etaScaled.2.2]
    rw [(logDeriv_div_upper ((h1_md.mul h1_md).mul h6_md) (h2_md.mul h3_md)
      (fun τ ↦ mul_ne_zero (mul_ne_zero (h1_ne τ) (h1_ne τ)) (h6_ne τ))
      (fun τ ↦ mul_ne_zero (h2_ne τ) (h3_ne τ))).2,
      logDeriv_mul_upper (h1_md.mul h1_md) h6_md (fun τ ↦ mul_ne_zero (h1_ne τ) (h1_ne τ)) h6_ne,
      logDeriv_mul_upper h1_md h1_md h1_ne h1_ne, logDeriv_mul_upper h2_md h3_md h2_ne h3_ne]
    exact sub_mem (add_mem (add_mem (hlift le_rfl (by norm_num)) (hlift le_rfl (by norm_num)))
      (hlift (by norm_num) (by norm_num)))
      (add_mem (hlift (by norm_num) (by norm_num)) (hlift (by norm_num) (by norm_num)))
  · rcases Finset.mem_insert.mp h1 with rfl | h2
    · simp only [cyclotomicLevel_zero, cyclotomicEtaDenom_eq_etaScaled.2.1]
      rw [(logDeriv_div_upper (h1_md.mul h4_md) h2_md
        (fun τ ↦ mul_ne_zero (h1_ne τ) (h4_ne τ)) h2_ne).2,
        logDeriv_mul_upper h1_md h4_md h1_ne h4_ne]
      exact sub_mem (add_mem (hlift le_rfl (by norm_num)) (hlift (by norm_num) (by norm_num)))
        (hlift (by norm_num) (by norm_num))
    · obtain rfl := Finset.mem_singleton.mp h2
      simp only [cyclotomicLevel_one, cyclotomicEtaDenom_eq_etaScaled.1]
      exact hlift (by norm_num) dvd_rfl

end LogDerivEta

/-! ### 4. Pure-Weight Quasimodularity of Normalized Taylor Coefficients at $z_a$ -/

section PureWeightTaylor

/-- The $r$-th normalized elliptic Taylor ratio
$(\delta_z^r \vartheta_{1/2})(\tau, z_0) / \vartheta_{1/2}(\tau, z_0)$ on $\mathbb{H}$. -/
def normalizedThetaQuotDeriv (z₀ : ℂ) (r : ℕ) (τ : ℍ) : ℂ :=
  (normalizedZDeriv^[r] (varthetaHalf τ)) z₀ / varthetaHalf τ z₀

theorem normalizedThetaQuotDeriv_def (z₀ : ℂ) (r : ℕ) :
    normalizedThetaQuotDeriv z₀ r =
      fun τ : ℍ ↦ (normalizedZDeriv^[r] (varthetaHalf τ)) z₀ / varthetaHalf τ z₀ := (rfl)

@[simp, grind =]
theorem normalizedThetaQuotDeriv_apply (z₀ : ℂ) (r : ℕ) (τ : ℍ) :
    normalizedThetaQuotDeriv z₀ r τ =
      (normalizedZDeriv^[r] (varthetaHalf τ)) z₀ / varthetaHalf τ z₀ := (rfl)

/-- Holomorphy of `normalizedThetaQuotDeriv (cyclotomicBasePoint a) r` on $\mathbb{H}$. -/
theorem mdifferentiable_normalizedThetaQuotDeriv {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ))
    (r : ℕ) : MDiff (normalizedThetaQuotDeriv (cyclotomicBasePoint a) r) :=
  (mdifferentiable_iterate_normalizedZDeriv_varthetaHalf_left r (cyclotomicBasePoint a)).div
    (mdifferentiable_varthetaHalf_left (cyclotomicBasePoint a))
    (varthetaHalf_basePoint_ne_zero ha)

private lemma slash_one_normalizedThetaQuotDeriv_one {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 (cyclotomicLevel a)) :
    normalizedThetaQuotDeriv (cyclotomicBasePoint a) 1 ∣[(1 : ℤ)] γ =
      normalizedThetaQuotDeriv (cyclotomicBasePoint a) 1 := by
  set N : ℕ := cyclotomicLevel a
  set z₀ : ℂ := cyclotomicBasePoint a
  have hN_ge : 2 ≤ N := by
    rcases Finset.mem_insert.mp ha with rfl | h1
    · simp [N]
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · simp [N]
      · obtain rfl := Finset.mem_singleton.mp h2; simp [N]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set w : ℂ := -(1 / (N : ℂ))
  have hw_eq : z₀ - 1 / 2 = w := by
    rcases Finset.mem_insert.mp ha with rfl | h1
    · simp [z₀, w, N]; norm_num
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · simp [z₀, w, N]; norm_num
      · obtain rfl := Finset.mem_singleton.mp h2; simp [z₀, w, N]; norm_num
  have hw_im : w.im = 0 := by
    rw [show w = ((-1 / (N : ℝ) : ℝ) : ℂ) by dsimp [w]; push_cast; ring, Complex.ofReal_im]
  have hw_notMem (τ' : ℍ) : w ∉ τ'.periodPair.lattice := by
    intro hmem
    obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hmem
    simp only [periodPair_ω₁, periodPair_ω₂, mul_one] at hpq
    have hp_im : (p : ℝ) * τ'.im = 0 := by
      have him := congrArg Complex.im hpq
      rw [show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, Complex.add_im, Complex.im_ofReal_mul,
        Complex.intCast_im, add_zero, hw_im] at him
      exact him
    have hp0 : p = 0 := by exact_mod_cast (mul_eq_zero.mp hp_im).resolve_right τ'.im_ne_zero
    rw [hp0, Int.cast_zero, zero_mul, zero_add] at hpq
    have hqNZ : q * (N : ℤ) = -1 := by
      exact_mod_cast (show (q : ℂ) * (N : ℂ) = -1 by rw [hpq]; dsimp [w]; field_simp [hN_ne])
    have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨-q, by linarith⟩
    omega
  have hzeta_eq (τ' : ℍ) :
      deriv (varthetaHalf τ') z₀ / varthetaHalf τ' z₀ = τ'.periodPair.weierstrassZetaStar w := by
    have hd := ((UpperHalfPlane.differentiable_jacobiOddTheta τ' (z₀ - 1 / 2)).hasDerivAt).comp z₀
      ((hasDerivAt_id z₀).sub_const (1 / 2))
    have hfun : (τ'.jacobiOddTheta ∘ fun x : ℂ ↦ id x - 1 / 2) = varthetaHalf τ' :=
      funext fun x ↦ (varthetaHalf_def τ' x).symm
    have hd_shift : deriv (varthetaHalf τ') z₀ = deriv (τ'.jacobiOddTheta) w := by
      rw [← hfun, hd.deriv, mul_one, hw_eq]
    rw [hd_shift, varthetaHalf_def, hw_eq,
      UpperHalfPlane.weierstrassZetaStar_periodPair_eq_raising_div τ' (hw_notMem τ'),
      hw_im, Complex.ofReal_zero, mul_zero, zero_div, zero_mul, add_zero]
  have hγ_mem := (CongruenceSubgroup.Gamma1_mem N γ).mp hγ
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp hγ_mem.2.2
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 1 - 1) N).mp
    (by rw [Int.cast_sub, Int.cast_one, hγ_mem.2.1, sub_self])
  ext τ
  have hd_ne : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have hshift : w * denom γ τ = w + (((-k : ℤ) : ℂ) * (τ : ℂ) + ((-m : ℤ) : ℂ)) := by
    rw [ModularGroup.denom_apply, hk, show γ 1 1 = (N : ℤ) * m + 1 by omega]
    dsimp [w]; push_cast; field_simp [hN_ne]; ring
  let l : τ.periodPair.lattice :=
    ⟨((-k : ℤ) : ℂ) * (τ : ℂ) + ((-m : ℤ) : ℂ),
      UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair τ (-k) (-m)⟩
  have hper : τ.periodPair.weierstrassZetaStar (w * denom γ τ) =
      τ.periodPair.weierstrassZetaStar w := by
    rw [hshift]
    exact PeriodPair.weierstrassZetaStar_add_coe τ.periodPair (by simpa using τ.im_pos) w l
  have hsmul := UpperHalfPlane.weierstrassZetaStar_periodPair_smul γ τ (w * denom γ τ)
  rw [mul_div_cancel_right₀ w hd_ne, hper] at hsmul
  simp only [SL_slash_apply, zpow_neg_one, normalizedThetaQuotDeriv_apply, Function.iterate_one,
    normalizedZDeriv_apply, mul_div_assoc]
  rw [hzeta_eq (γ • τ), hzeta_eq τ, hsmul]
  field_simp [hd_ne]

private lemma mem_quasiModularSubmodule_one_zero_of_slash_one {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] {f : ℍ → ℂ} (hf_mix : f ∈ mixedQuasiModularSubmodule Γ 1)
    (hf_slash : ∀ γ ∈ Γ, f ∣[(1 : ℤ)] γ = f) : f ∈ quasiModularSubmodule Γ 1 0 := by
  have hdepth (k : ℕ) (hk : k ≤ 1) (p : ℕ) :
      quasiModularSubmodule Γ (k : ℤ) p ≤ quasiModularSubmodule Γ (k : ℤ) 0 := by
    intro x hx
    obtain ⟨g, hg⟩ := (kanekoZagierEquiv Γ (k : ℤ) p).surjective ⟨x, hx⟩
    have hx_eq : x = ⇑(g 0) := by
      have hv := (congrArg Subtype.val hg).symm
      dsimp only at hv
      rw [kanekoZagierEquiv_apply, Fin.sum_univ_succ] at hv
      have htail : (∑ i : Fin p, (g i.succ : ℍ → ℂ) * EisensteinSeries.E2 ^ (i.succ : ℕ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hneg : (k : ℤ) - 2 * (i.succ : ℤ) < 0 := by simp [Fin.val_succ]; omega
          rw [ModularForm.isZero_of_neg_weight hneg (g i.succ)]; simp
      have hp0 : EisensteinSeries.E2 ^ ((0 : Fin (p + 1)) : ℕ) = 1 := pow_zero _
      rw [hv, htail, add_zero, hp0, mul_one]
    exact hx_eq ▸ mem_quasiModularSubmodule_zero_iff.mpr ⟨g 0, rfl⟩
  have hle : mixedQuasiModularSubmodule Γ 1 ≤
      quasiModularSubmodule Γ 0 0 ⊔ quasiModularSubmodule Γ 1 0 := by
    rw [mixedQuasiModularSubmodule_def]
    refine iSup₂_le fun k hk ↦ iSup_le fun p ↦ ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with
      rfl | rfl
    · exact (hdepth 0 (by omega) p).trans le_sup_left
    · exact (hdepth 1 le_rfl p).trans le_sup_right
  obtain ⟨f₀, hf₀, f₁, hf₁, rfl⟩ := Submodule.mem_sup.mp (hle hf_mix)
  suffices hf₀_zero : f₀ = 0 by rwa [hf₀_zero, zero_add]
  obtain ⟨g₀, hg₀⟩ := mem_quasiModularSubmodule_zero_iff.mp hf₀
  obtain ⟨g₁, hg₁⟩ := mem_quasiModularSubmodule_zero_iff.mp hf₁
  obtain ⟨M, hM, hu, hl⟩ := exists_transvection_mem_of_finiteIndex Γ
  set γ : SL(2, ℤ) := lowerUpperProduct M 1 0
  have hγ : γ ∈ Γ := lowerUpperProduct_mem hu hl 1 0
  have hf₀_slash0 : f₀ ∣[(0 : ℤ)] γ = f₀ := by
    rw [← hg₀]; exact g₀.slash_action_eq' _ ⟨γ, hγ, rfl⟩
  have hf₁_slash1 : f₁ ∣[(1 : ℤ)] γ = f₁ := by
    rw [← hg₁]; exact g₁.slash_action_eq' _ ⟨γ, hγ, rfl⟩
  have hf₀_slash1 : f₀ ∣[(1 : ℤ)] γ = f₀ := by
    have hsum := hf_slash γ hγ
    rw [SlashAction.add_slash, hf₁_slash1] at hsum
    ext τ; have hτ := congrFun hsum τ; simp only [Pi.add_apply] at hτ; linear_combination hτ
  ext τ; rw [Pi.zero_apply]
  have h0 := congrFun hf₀_slash0 τ
  have h1 := congrFun hf₀_slash1 τ
  simp only [SL_slash_apply, neg_zero, zpow_zero, mul_one] at h0
  rw [SL_slash_apply, h0, zpow_neg_one] at h1
  have hd_im : (denom γ τ).im = (M : ℝ) * τ.im := by
    simp [γ, ModularGroup.denom_apply, Complex.add_im, Complex.mul_im]
  have hd_ne_one : denom γ τ ≠ 1 := fun h_one ↦ by
    rw [h_one, Complex.one_im] at hd_im
    exact (mul_pos (by exact_mod_cast hM : (0 : ℝ) < M) τ.im_pos).ne hd_im
  have hinv_ne : (denom γ τ)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr fun hinv ↦
    hd_ne_one (inv_eq_one.mp hinv)
  exact (mul_eq_zero.mp (show ((denom γ τ)⁻¹ - 1) * f₀ τ = 0 by linear_combination h1)).resolve_left
    hinv_ne

/-- Explicit formula relating `normalizedThetaQuotDeriv (cyclotomicBasePoint a) 1` to
`macMahonUpper (a : ℂ) 1` for $a \in \{-1, 0, 1\}$. -/
theorem normalizedThetaQuotDeriv_one_eq {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (τ : ℍ) :
    normalizedThetaQuotDeriv (cyclotomicBasePoint a) 1 τ =
      (2 * π * I)⁻¹ * deriv (cyclotomicCoord a) (cyclotomicBasePoint a) *
        (macMahonUpper (a : ℂ) 1 τ + 1 / (2 * ((a : ℂ) + 2))) := by
  have ha2_ne : ((a : ℂ) + 2) ≠ 0 := (cyclotomic_param_facts' ha).2.2.1
  have h1 := iteratedDeriv_varthetaHalf_div_basePoint ha 1 τ
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one, Finset.sum_range_one,
    show (fun z : ℂ ↦ cyclotomicCoord a z ^ 0) = fun _ ↦ (1 : ℂ) by ext; simp,
    iteratedDeriv_one, deriv_const, zero_mul, add_zero,
    deriv_div_const, cyclotomicConvCoeff_eq_add_sum, Finset.sum_range_one, pow_one, halfBinom_one,
    Nat.sub_self, macMahonUpper_zero, Function.const_apply] at h1
  rw [normalizedThetaQuotDeriv_apply, Function.iterate_one, normalizedZDeriv_apply, mul_div_assoc,
    h1]
  field_simp [ha2_ne]

/-- Heat recurrence for `normalizedThetaQuotDeriv (cyclotomicBasePoint a)`. -/
theorem normalizedThetaQuotDeriv_succ_succ {a : ℤ} (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (r : ℕ)
    (τ : ℍ) :
    normalizedThetaQuotDeriv (cyclotomicBasePoint a) (r + 2) τ =
      2 * D (normalizedThetaQuotDeriv (cyclotomicBasePoint a) r) τ +
        2 * (D (cyclotomicEtaDenom a) τ / cyclotomicEtaDenom a τ) *
          normalizedThetaQuotDeriv (cyclotomicBasePoint a) r τ := by
  set z₀ : ℂ := cyclotomicBasePoint a
  let Qr : ℍ → ℂ := normalizedThetaQuotDeriv z₀ r
  let F0 : ℍ → ℂ := fun τ' ↦ varthetaHalf τ' z₀
  have hF0_ne : ∀ τ', F0 τ' ≠ 0 := varthetaHalf_basePoint_ne_zero ha
  have hmul_eq : (fun τ' : ℍ ↦ (normalizedZDeriv^[r] (varthetaHalf τ')) z₀) = Qr * F0 := by
    ext τ'; exact (div_mul_cancel₀ _ (hF0_ne τ')).symm
  have hheat := iterate_normalizedZDeriv_varthetaHalf_succ_succ r τ z₀
  rw [hmul_eq, normalizedDerivOfComplex_mul Qr F0 (mdifferentiable_normalizedThetaQuotDeriv ha r)
    (mdifferentiable_varthetaHalf_left z₀)] at hheat
  have hlogF0 : D F0 τ / F0 τ = D (cyclotomicEtaDenom a) τ / cyclotomicEtaDenom a τ := by
    set sC : ℂ := (Real.sqrt ((a : ℝ) + 2) : ℂ)
    have hsC_ne : sC ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (cyclotomic_param_facts' ha).2.1)
    have hF0_smul : F0 = sC • cyclotomicEtaDenom a := funext (varthetaHalf_basePoint ha)
    rw [hF0_smul, normalizedDerivOfComplex_smul sC _ (mdifferentiable_cyclotomicEtaDenom ha),
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_div_mul_left _ _ hsC_ne
  rw [normalizedThetaQuotDeriv_apply, hheat, Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
  calc 2 * (D Qr τ * F0 τ + Qr τ * D F0 τ) / F0 τ
      = 2 * D Qr τ + 2 * (D F0 τ / F0 τ) * Qr τ := by field_simp [hF0_ne τ]
    _ = _ := by rw [hlogF0]

/-- Pure-weight $r$, depth $\lfloor r / 2 \rfloor$ quasimodularity of
`normalizedThetaQuotDeriv (cyclotomicBasePoint a) r` on $\Gamma_1(N_a)$ for $a \in \{-1, 0, 1\}$ and
all $r \in \mathbb{N}$ (`main.tex` line 690). -/
theorem normalizedThetaQuotDeriv_mem_quasiModularSubmodule {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (r : ℕ) :
    normalizedThetaQuotDeriv (cyclotomicBasePoint a) r ∈
      quasiModularSubmodule (Gamma1 (cyclotomicLevel a)) (r : ℤ) (r / 2) := by
  set Γ : Subgroup SL(2, ℤ) := Gamma1 (cyclotomicLevel a)
  have hN0 : cyclotomicLevel a ≠ 0 := by
    rcases Finset.mem_insert.mp ha with rfl | h1
    · simp
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · simp
      · obtain rfl := Finset.mem_singleton.mp h2; simp
  have : Γ.FiniteIndex :=
    CongruenceSubgroup.IsCongruenceSubgroup.finiteIndex
      ⟨cyclotomicLevel a, hN0, CongruenceSubgroup.Gamma_le_Gamma1 _⟩
  have hbase0 : normalizedThetaQuotDeriv (cyclotomicBasePoint a) 0 ∈
      quasiModularSubmodule Γ 0 0 := by
    have heq : normalizedThetaQuotDeriv (cyclotomicBasePoint a) 0 = Function.const ℍ 1 := by
      ext τ; simp [varthetaHalf_basePoint_ne_zero ha τ]
    rw [heq, mem_quasiModularSubmodule_iff]
    exact ⟨fun _ ↦ Function.const ℍ 1, isQuasiModularWitness_iff.mpr
      ⟨fun _ _ ↦ mdifferentiableAt_const, fun m c _ g _ ↦ by
          simp only [Fin.eq_zero m, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
          rw [show (Function.const ℍ (1 : ℂ) ∣[(0 : ℤ)] g) =
            Function.const ℍ (σ g 1 * |g.det.val| ^ ((0 : ℤ) - 1)) by ext; simp [slash_apply]]
          exact atImInfty.const_boundedAtFilter _,
        fun _ _ _ ↦ by simp [SL_slash_apply]⟩⟩
  have hU1_mix : macMahonUpper (a : ℂ) 1 ∈ mixedQuasiModularSubmodule Γ 1 := by
    rcases Finset.mem_insert.mp ha with rfl | h1
    · simpa [Γ] using macMahonUpper_neg_one_one_mem_mixedQuasiModularSubmodule
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · simpa [Γ] using macMahonUpper_zero_one_mem_mixedQuasiModularSubmodule
      · obtain rfl := Finset.mem_singleton.mp h2
        simpa [Γ] using macMahonUpper_one_one_mem_mixedQuasiModularSubmodule
  have hbase1 : normalizedThetaQuotDeriv (cyclotomicBasePoint a) 1 ∈
      quasiModularSubmodule Γ 1 0 := by
    refine mem_quasiModularSubmodule_one_zero_of_slash_one ?_
      fun γ hγ ↦ slash_one_normalizedThetaQuotDeriv_one ha hγ
    have heq1 : normalizedThetaQuotDeriv (cyclotomicBasePoint a) 1 =
        ((2 * π * I)⁻¹ * deriv (cyclotomicCoord a) (cyclotomicBasePoint a)) •
          (macMahonUpper (a : ℂ) 1 + Function.const ℍ (1 / (2 * ((a : ℂ) + 2)))) := by
      ext τ; rw [Pi.smul_apply, Pi.add_apply, Function.const_apply, smul_eq_mul,
        normalizedThetaQuotDeriv_one_eq ha τ]
    rw [heq1]
    exact Submodule.smul_mem _ _ (add_mem hU1_mix (const_mem_mixedQuasiModularSubmodule Γ 1 _))
  suffices hpair : ∀ k : ℕ,
      normalizedThetaQuotDeriv (cyclotomicBasePoint a) k ∈
        quasiModularSubmodule Γ (k : ℤ) (k / 2) ∧
      normalizedThetaQuotDeriv (cyclotomicBasePoint a) (k + 1) ∈
        quasiModularSubmodule Γ ((k + 1 : ℕ) : ℤ) ((k + 1) / 2) from (hpair r).1
  intro k; induction k with
  | zero => exact ⟨hbase0, hbase1⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hrec : normalizedThetaQuotDeriv (cyclotomicBasePoint a) (k + 2) =
        (2 : ℂ) • D (normalizedThetaQuotDeriv (cyclotomicBasePoint a) k) +
          (2 : ℂ) • ((fun τ ↦ D (cyclotomicEtaDenom a) τ / cyclotomicEtaDenom a τ) *
            normalizedThetaQuotDeriv (cyclotomicBasePoint a) k) := by
      ext τ; simpa [smul_eq_mul, mul_assoc] using normalizedThetaQuotDeriv_succ_succ ha k τ
    have hD := normalizedDerivOfComplex_mem_quasiModularSubmodule ih.1
    have hM := mul_mem_quasiModularSubmodule
      (logDeriv_cyclotomicEtaDenom_mem_quasiModularSubmodule ha) ih.1
    have hdiv : (k + 2) / 2 = k / 2 + 1 := Nat.add_div_right k two_pos
    rw [hrec, hdiv, show ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 by omega]
    refine add_mem (Submodule.smul_mem _ _ hD) (Submodule.smul_mem _ _ ?_)
    rwa [add_comm (2 : ℤ) (k : ℤ), add_comm 1 (k / 2)] at hM

/-- Inclusion of `normalizedThetaQuotDeriv (cyclotomicBasePoint a) r` in the mixed-weight space
`mixedQuasiModularSubmodule (Gamma1 (cyclotomicLevel a)) r`. -/
theorem normalizedThetaQuotDeriv_mem_mixedQuasiModularSubmodule {a : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Finset ℤ)) (r : ℕ) :
    normalizedThetaQuotDeriv (cyclotomicBasePoint a) r ∈
      mixedQuasiModularSubmodule (Gamma1 (cyclotomicLevel a)) r :=
  mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule le_rfl
    (normalizedThetaQuotDeriv_mem_quasiModularSubmodule ha r)

end PureWeightTaylor

end Papers.arxiv_2409_20400

end

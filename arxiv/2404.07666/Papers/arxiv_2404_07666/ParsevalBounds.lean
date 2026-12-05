module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming-Sheng Liu, Hao XU, "On the elliptic
   harmonic mappings and sense-preserving harmonic mappings", arXiv:2404.07666,
   https://arxiv.org/abs/2404.07666, DOI: https://doi.org/10.1007/s00605-024-02019-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import Mathlib.Analysis.Complex.TaylorSeries

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Parseval-Bessel Bounds for Radial Harmonic Stretches (`z f_z + \bar z f_{\bar z}`)

This module establishes the Parseval-Bessel inequality on concentric circles and its
Cauchy-Schwarz tail consequences for planar harmonic mappings $f = h + \overline{g}$ on
`Metric.ball (0 : ℂ) 1` satisfying the radial differential bound
$\|z f_z(z) + \bar z f_{\bar z}(z)\| < \Lambda$ (or $\le \Lambda$), used to prove Theorem 9
(`HLP-th10`, lines 666–675 and 1037–1092 of `main.tex`).

## Main declarations

* `Papers.arxiv_2404_07666.hasSum_taylorCoeff_mul_pow`,
  `Papers.arxiv_2404_07666.tsum_taylorCoeff_mul_pow`,
  `Papers.arxiv_2404_07666.differentiableOn_of_hasSum_pow`,
  `Papers.arxiv_2404_07666.coeff_eq_taylorCoeff_of_hasSum_pow`:
  power-series expansions and coefficient recovery on `Metric.ball 0 1`.
* `Papers.arxiv_2404_07666.sum_taylorCoeff_norm_sq_le_of_add_conj`,
  `Papers.arxiv_2404_07666.sum_sq_mul_taylorCoeff_le_of_radial_stretch_le`: Parseval-Bessel
  partial-sum bound $\sum_{n=2}^N n^2 (\|a_n\|^2 + \|b_n\|^2) \le \Lambda^2 - 1$ under
  $\|z h'(z) + \bar z \overline{g'(z)}\| \le \Lambda$ and $\lambda_f(0) = 1$.
* `Papers.arxiv_2404_07666.sum_mul_norm_add_pow_le_of_radial_stretch_le`,
  `Papers.arxiv_2404_07666.norm_deriv_add_sub_zero_le_of_radial_stretch_le`: finite-sum and
  convergent tail Cauchy-Schwarz bounds
  $\sum_{n=2}^\infty n (\|a_n\| + \|b_n\|) r^{n-1} \le r \sqrt{(\Lambda^2 - 1)/(1 - r^2)}$
  when $a_n b_n = 0$ for all $n \ge 2$.

## Source correspondence

Corresponds to `main.tex`, Section 4.8 (lines 1037–1092):

* Parseval-Bessel identity on circles and $\Lambda \ge 1$ bound (`lines 1044–1056`):
  `sum_taylorCoeff_norm_sq_le_of_add_conj`, `sum_sq_mul_taylorCoeff_le_of_radial_stretch_le`.
* Cauchy-Schwarz radial derivative tail estimate (`lines 1063–1091`):
  `sum_mul_norm_add_pow_le_of_radial_stretch_le`, `norm_deriv_add_sub_zero_le_of_radial_stretch_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_07666

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ComplexConjugate Topology

section PowerSeriesHelpers

/-- Taylor series expansion on the open unit disc in coefficient-times-power form. -/
theorem hasSum_taylorCoeff_mul_pow {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hz : z ∈ ball 0 1) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n f 0 / (n.factorial : ℂ)) * z ^ n) (f z) := by
  convert hasSum_taylorSeries_on_ball hf hz using 2 with n
  simp [div_eq_inv_mul, mul_assoc, mul_comm (z ^ n)]

/-- `tsum` form of the Taylor series expansion on `Metric.ball 0 1`. -/
theorem tsum_taylorCoeff_mul_pow {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hz : z ∈ ball 0 1) :
    (∑' n : ℕ, (iteratedDeriv n f 0 / (n.factorial : ℂ)) * z ^ n) = f z :=
  (hasSum_taylorCoeff_mul_pow hf hz).tsum_eq

private lemma hasFPowerSeriesOnBall_of_hasSum_powP {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 where
  r_le := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hz : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
      exact_mod_cast hr
    refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
    have h_tend := (hf (r : ℂ) hz).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at h_tend
    refine h_tend.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg,
      FormalMultilinearSeries.ofScalars_norm]
  r_pos := zero_lt_one
  hasSum {y} hy := by
    have hy' : y ∈ ball (0 : ℂ) 1 := by
      rwa [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff,
        ← dist_zero_right, ← mem_ball] at hy
    rw [zero_add, FormalMultilinearSeries.ofScalars_apply_eq']
    simpa only [smul_eq_mul] using hf y hy'

/-- A function represented by a convergent power series `∑ n, a n * z ^ n` on `Metric.ball 0 1`
is holomorphic on `Metric.ball 0 1`. -/
theorem differentiableOn_of_hasSum_pow {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) :
    DifferentiableOn ℂ f (ball 0 1) := by
  have h := (hasFPowerSeriesOnBall_of_hasSum_powP hf).differentiableOn
  rwa [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one] at h

/-- Uniqueness of Taylor coefficients on `Metric.ball 0 1`. -/
theorem coeff_eq_taylorCoeff_of_hasSum_pow {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hf : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n ↦ a n * z ^ n) (f z)) (n : ℕ) :
    a n = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  have hfp := (hasFPowerSeriesOnBall_of_hasSum_powP hf).hasFPowerSeriesAt
  have h_eq := hfp.eq_formalMultilinearSeries hfp.analyticAt.hasFPowerSeriesAt
  have h_apply := congrArg (fun p ↦ p.coeff n) h_eq
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using h_apply

end PowerSeriesHelpers

section ParsevalBessel

private lemma exists_holomorphic_taylor_remainderP {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (k : ℕ) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        h z = (∑ j ∈ Finset.range k, (iteratedDeriv j h 0 / (j.factorial : ℂ)) * z ^ j) +
          z ^ k * R z := by
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n h 0 / (n.factorial : ℂ)
  let R : ℂ → ℂ := fun z ↦ ∑' j : ℕ, a (j + k) * z ^ j
  have hR_sum : ∀ z ∈ ball (0 : ℂ) 1,
      ∃ S : ℂ, HasSum (fun j : ℕ ↦ a (j + k) * z ^ j) S ∧
        h z = (∑ j ∈ Finset.range k, a j * z ^ j) + z ^ k * S := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      refine ⟨a k, (hasSum_ite_eq 0 (a k)).congr_fun fun j ↦ ?_, ?_⟩
      · rcases eq_or_ne j 0 with rfl | hj <;> simp [*]
      · rcases k with _ | k
        · simp [a]
        · rw [zero_pow (Nat.succ_ne_zero k), zero_mul, add_zero, Finset.sum_range_succ']
          simp [a]
    · have hzk : z ^ k ≠ 0 := pow_ne_zero k hz0
      have hshift : HasSum (fun j : ℕ ↦ a (j + k) * z ^ (j + k))
          (h z - ∑ j ∈ Finset.range k, a j * z ^ j) :=
        (hasSum_nat_add_iff' k).mpr (hasSum_taylorCoeff_mul_pow hh hz)
      refine ⟨(h z - ∑ j ∈ Finset.range k, a j * z ^ j) * (z ^ k)⁻¹,
        (hshift.mul_right (z ^ k)⁻¹).congr_fun fun j ↦ ?_, ?_⟩
      · rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hzk, mul_one]
      · rw [mul_comm (z ^ k), mul_assoc, inv_mul_cancel₀ hzk, mul_one, add_sub_cancel]
  have hR_hasSum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun j : ℕ ↦ a (j + k) * z ^ j) (R z) :=
    fun z hz ↦ by obtain ⟨S, hS, -⟩ := hR_sum z hz; simpa [R, hS.tsum_eq] using hS
  refine ⟨R, differentiableOn_of_hasSum_pow hR_hasSum, fun z hz ↦ ?_⟩
  obtain ⟨S, hS, heq⟩ := hR_sum z hz
  simpa [R, hS.tsum_eq] using heq

private lemma harmonicOnNhd_holomorphic_ballP {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1)) :
    HarmonicOnNhd h (ball 0 1) :=
  fun z hz ↦ ((hh.analyticOnNhd isOpen_ball) z hz).harmonicAt

private lemma harmonicOnNhd_conj_holomorphic_ballP {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) :
    HarmonicOnNhd (fun z ↦ conj (g z)) (ball 0 1) :=
  fun z hz ↦ (InnerProductSpace.harmonicAt_comp_CLE_iff conjCLE).mpr
    (((hg.analyticOnNhd isOpen_ball) z hz).harmonicAt)

private lemma mul_conj_pow_on_sphereP {r : ℝ} {w : ℂ} (hw : w ∈ sphere (0 : ℂ) |r|) {j m : ℕ}
    (hjm : j ≤ m) :
    w ^ j * conj (w ^ m) = (r : ℂ) ^ (2 * j) * conj (w ^ (m - j)) := by
  have hwc : w * conj w = (r : ℂ) ^ 2 := by
    rw [mul_conj, normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hw, sq_abs]
    norm_cast
  conv_lhs => rw [(Nat.add_sub_of_le hjm).symm]
  rw [pow_add, map_mul, ← mul_assoc, map_pow, ← mul_pow, hwc, ← pow_mul]

private lemma circleAverage_mul_conj_pow_of_add_conj {f h g : ℂ → ℂ} {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hh : DifferentiableOn ℂ h (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) {m : ℕ} (hm : 1 ≤ m) :
    Real.circleAverage (fun w ↦ f w * conj (w ^ m)) 0 r =
      (iteratedDeriv m h 0 / (m.factorial : ℂ)) * (r : ℂ) ^ (2 * m) := by
  let a : ℕ → ℂ := fun j ↦ iteratedDeriv j h 0 / (j.factorial : ℂ)
  obtain ⟨R, hR, hh_eq⟩ := exists_holomorphic_taylor_remainderP hh (m + 1)
  let H_part : ℂ → ℂ := fun w ↦ a m * (r : ℂ) ^ (2 * m) + (r : ℂ) ^ (2 * m) * (w * R w)
  let G_part : ℂ → ℂ := fun w ↦
    (∑ j ∈ Finset.range m, conj (a j * (r : ℂ) ^ (2 * j)) * w ^ (m - j)) + g w * w ^ m
  have hH_diff : DifferentiableOn ℂ H_part (ball 0 1) :=
    (differentiableOn_const _).add ((differentiableOn_id.mul hR).const_mul _)
  have hG_diff : DifferentiableOn ℂ G_part (ball 0 1) :=
    (DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_id.pow (m - j)).const_mul _).add
      (hg.mul (differentiableOn_id.pow m))
  let Q : ℂ → ℂ := fun w ↦ H_part w + conj (G_part w)
  have hQ_harm : HarmonicOnNhd Q (closedBall 0 |r|) :=
    ((harmonicOnNhd_holomorphic_ballP hH_diff).add
      (harmonicOnNhd_conj_holomorphic_ballP hG_diff)).mono
      (closedBall_subset_ball (by rw [abs_of_pos hr.1]; exact hr.2))
  have hQ0 : Q 0 = a m * (r : ℂ) ^ (2 * m) := by
    have hsum0 : (∑ j ∈ Finset.range m,
        conj (a j * (r : ℂ) ^ (2 * j)) * (0 : ℂ) ^ (m - j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [zero_pow (by rw [Finset.mem_range] at hj; omega), mul_zero]
    simp only [Q, H_part, G_part, zero_mul, mul_zero, add_zero, hsum0,
      zero_pow (by omega : m ≠ 0), map_zero]
  have hcongr : Set.EqOn (fun w ↦ f w * conj (w ^ m)) Q (sphere 0 |r|) := by
    intro w hw; dsimp only
    have hw_ball : w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw, abs_of_pos hr.1]; exact hr.2
    rw [hfg w hw_ball, hh_eq w hw_ball, Finset.sum_range_succ, add_mul, add_mul, add_mul,
      Finset.sum_mul]
    have h_low : (∑ j ∈ Finset.range m, a j * w ^ j * conj (w ^ m)) =
        conj (∑ j ∈ Finset.range m, conj (a j * (r : ℂ) ^ (2 * j)) * w ^ (m - j)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [mul_assoc, mul_conj_pow_on_sphereP hw (Nat.le_of_lt (Finset.mem_range.mp hj)), map_mul,
        conj_conj, ← mul_assoc]
    have h_diag : a m * w ^ m * conj (w ^ m) = a m * (r : ℂ) ^ (2 * m) := by
      rw [mul_assoc, mul_conj_pow_on_sphereP hw le_rfl, Nat.sub_self, pow_zero, map_one, mul_one]
    have h_tail : w ^ (m + 1) * R w * conj (w ^ m) = (r : ℂ) ^ (2 * m) * (w * R w) := by
      calc w ^ (m + 1) * R w * conj (w ^ m)
          = (w ^ m * conj (w ^ m)) * (w * R w) := by rw [pow_succ]; ring
        _ = (r : ℂ) ^ (2 * m) * (w * R w) := by
          rw [mul_conj_pow_on_sphereP hw le_rfl, Nat.sub_self, pow_zero, map_one, mul_one]
    rw [h_low, h_diag, h_tail]; simp only [Q, H_part, G_part, map_add, map_mul]; ring
  rw [Real.circleAverage_congr_sphere hcongr, hQ_harm.circleAverage_eq, hQ0]

private lemma circleAverage_mul_pow_of_add_conj {f h g : ℂ → ℂ} {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hh : DifferentiableOn ℂ h (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z)) {m : ℕ} (hm : 1 ≤ m) :
    Real.circleAverage (fun w ↦ f w * w ^ m) 0 r =
      conj (iteratedDeriv m g 0 / (m.factorial : ℂ)) * (r : ℂ) ^ (2 * m) := by
  have hsub : sphere (0 : ℂ) |r| ⊆ ball 0 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw, abs_of_pos hr.1]; exact hr.2
  have hf_cont : ContinuousOn (fun w ↦ f w * w ^ m) (sphere 0 |r|) :=
    (((hh.continuousOn.add (conjCLE.continuous.comp_continuousOn hg.continuousOn)).congr
      fun w hw ↦ hfg w hw).mono hsub).mul (continuous_id.pow m).continuousOn
  have hcomm := conjCLE.toContinuousLinearMap.circleAverage_comp_comm hf_cont.circleIntegrable'
  have hconj_eq : Real.circleAverage (conjCLE ∘ fun w ↦ f w * w ^ m) 0 r =
      (iteratedDeriv m g 0 / (m.factorial : ℂ)) * (r : ℂ) ^ (2 * m) :=
    (Real.circleAverage_congr_sphere (f₂ := fun w ↦
      conj (f w) * conj (w ^ m)) fun w _ ↦ by simp).trans
      (circleAverage_mul_conj_pow_of_add_conj hr hg hh
        (fun z hz ↦ by rw [hfg z hz, map_add, conj_conj, add_comm]) hm)
  have h1 : conj (Real.circleAverage (fun w ↦ f w * w ^ m) 0 r) =
      (iteratedDeriv m g 0 / (m.factorial : ℂ)) * (r : ℂ) ^ (2 * m) := by
    simpa using hcomm.symm.trans hconj_eq
  simpa [conj_ofReal] using congrArg conj h1

private lemma finset_sum_taylorCoeffP (s : Finset ℕ) (c : ℕ → ℂ) {m : ℕ} (hm : m ∈ s) :
    iteratedDeriv m (fun w ↦ ∑ k ∈ s, c k * w ^ k) 0 / (m.factorial : ℂ) = c m := by
  let c' : ℕ → ℂ := fun k ↦ if k ∈ s then c k else 0
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c' k * z ^ k)
      (∑ k ∈ s, c k * z ^ k) := fun z _ ↦ by
    have hfin : HasSum (fun k : ℕ ↦ c' k * z ^ k) (∑ k ∈ s, c' k * z ^ k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by simp only [c']; split_ifs; exact zero_mul _
    rwa [Finset.sum_congr rfl fun k hk ↦ by simp only [c']; split_ifs; rfl] at hfin
  have heq := (coeff_eq_taylorCoeff_of_hasSum_pow hsum m).symm
  dsimp only [c'] at heq; split_ifs at heq; exact heq

/-- **Parseval-Bessel partial-sum inequality** for bounded harmonic functions `f = h + conj g` on
`Metric.ball 0 1` with `g 0 = 0` and `‖f z‖ ≤ M`:
`‖h 0‖ ^ 2 + ∑ n ∈ Finset.Icc 1 N, (‖a_n‖ ^ 2 + ‖b_n‖ ^ 2) ≤ M ^ 2`. -/
theorem sum_taylorCoeff_norm_sq_le_of_add_conj {f h g : ℂ → ℂ} {M : ℝ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 = 0)
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ M) (N : ℕ) :
    ‖h 0‖ ^ 2 + ∑ n ∈ Finset.Icc 1 N,
        (‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 +
          ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2) ≤ M ^ 2 := by
  set a : ℕ → ℂ := fun n ↦ iteratedDeriv n h 0 / (n.factorial : ℂ)
  set b : ℕ → ℂ := fun n ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)
  have ha0 : a 0 = h 0 := by simp [a]
  suffices h_rad : ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖h 0‖ ^ 2 + ∑ n ∈ Finset.Icc 1 N, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n) ≤ M ^ 2 by
    have h_tend : Tendsto (fun r : ℝ ↦
        ‖h 0‖ ^ 2 + ∑ n ∈ Finset.Icc 1 N, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * r ^ (2 * n))
        (𝓝[<] 1) (𝓝 (‖h 0‖ ^ 2 + ∑ n ∈ Finset.Icc 1 N, (‖a n‖ ^ 2 + ‖b n‖ ^ 2) * 1 ^ (2 * n))) :=
      Continuous.continuousWithinAt (by fun_prop)
    simp only [one_pow, mul_one] at h_tend
    exact le_of_tendsto h_tend (eventually_nhdsWithin_iff.mpr
      ((eventually_gt_nhds zero_lt_one).mono fun r hr0 hr1 ↦ h_rad r ⟨hr0, hr1⟩))
  intro r hr
  have hsub : sphere (0 : ℂ) |r| ⊆ ball 0 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hw, abs_of_pos hr.1]; exact hr.2
  have hcl_sub : closedBall (0 : ℂ) |r| ⊆ ball 0 1 :=
    closedBall_subset_ball (by rw [abs_of_pos hr.1]; exact hr.2)
  let H_N : ℂ → ℂ := fun w ↦ a 0 + ∑ m ∈ Finset.Icc 1 N, a m * w ^ m
  let G_N : ℂ → ℂ := fun w ↦ ∑ m ∈ Finset.Icc 1 N, b m * w ^ m
  let P_N : ℂ → ℂ := fun w ↦ H_N w + conj (G_N w)
  have hHN_diff : DifferentiableOn ℂ H_N (ball 0 1) :=
    (differentiableOn_const _).add
      (DifferentiableOn.fun_sum fun m _ ↦ (differentiableOn_id.pow m).const_mul _)
  have hGN_diff : DifferentiableOn ℂ G_N (ball 0 1) :=
    DifferentiableOn.fun_sum fun m _ ↦ (differentiableOn_id.pow m).const_mul _
  have hHN_coeff : ∀ m ∈ Finset.Icc 1 N, iteratedDeriv m H_N 0 / (m.factorial : ℂ) = a m := by
    intro m hm
    have hHN_eq : H_N = fun w ↦ ∑ k ∈ insert 0 (Finset.Icc 1 N), a k * w ^ k := by
      ext w; rw [Finset.sum_insert (by simp), pow_zero, mul_one]
    rw [hHN_eq]
    exact finset_sum_taylorCoeffP (insert 0 (Finset.Icc 1 N)) a (Finset.mem_insert_of_mem hm)
  have hGN_coeff : ∀ m ∈ Finset.Icc 1 N, iteratedDeriv m G_N 0 / (m.factorial : ℂ) = b m :=
    fun _ hm ↦ finset_sum_taylorCoeffP (Finset.Icc 1 N) b hm
  have hf_harm : HarmonicOnNhd f (ball 0 1) := fun z hz ↦ by
    have hsum := (harmonicOnNhd_holomorphic_ballP hh).add (harmonicOnNhd_conj_holomorphic_ballP hg)
    have hev : (h + fun w ↦ conj (g w)) =ᶠ[𝓝 z] f :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hfg w hw).symm
    exact (harmonicAt_congr_nhds hev).mp (hsum z hz)
  have hPN_harm : HarmonicOnNhd P_N (ball 0 1) :=
    (harmonicOnNhd_holomorphic_ballP hHN_diff).add (harmonicOnNhd_conj_holomorphic_ballP hGN_diff)
  let S : ℝ := ‖h 0‖ ^ 2 + ∑ m ∈ Finset.Icc 1 N, (‖a m‖ ^ 2 + ‖b m‖ ^ 2) * r ^ (2 * m)
  have h_inner : ∀ (F H G : ℂ → ℂ), DifferentiableOn ℂ H (ball 0 1) →
      DifferentiableOn ℂ G (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, F z = H z + conj (G z)) →
      HarmonicOnNhd F (ball 0 1) → F 0 = a 0 →
      (∀ m ∈ Finset.Icc 1 N, iteratedDeriv m H 0 / (m.factorial : ℂ) = a m) →
      (∀ m ∈ Finset.Icc 1 N, iteratedDeriv m G 0 / (m.factorial : ℂ) = b m) →
      Real.circleAverage (fun w ↦ F w * conj (P_N w)) 0 r = (S : ℂ) := by
    intro F H G hH hG hFG hF_harm hF0 hHc hGc
    have hF_sp : ContinuousOn F (sphere 0 |r|) := hF_harm.continuousOn.mono hsub
    have hexpand : (fun w ↦ F w * conj (P_N w)) = fun w ↦
        conj (a 0) • F w + ∑ m ∈ Finset.Icc 1 N,
          (conj (a m) • (F w * conj (w ^ m)) + b m • (F w * w ^ m)) := by
      ext w
      simp only [P_N, H_N, G_N, map_add, map_sum, map_mul, conj_conj, mul_add, Finset.mul_sum,
        smul_eq_mul]
      rw [add_assoc, ← Finset.sum_add_distrib]; congr 1
      · ring
      · exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hexpand, Real.circleAverage_fun_add
      ((by fun_prop : ContinuousOn (fun w ↦ conj (a 0) • F w)
        (sphere 0 |r|)).circleIntegrable')
      ((by fun_prop : ContinuousOn (fun w ↦ ∑ m ∈ Finset.Icc 1 N,
        (conj (a m) • (F w * conj (w ^ m)) + b m • (F w * w ^ m)))
        (sphere 0 |r|)).circleIntegrable'),
      Real.circleAverage_fun_smul, (hF_harm.mono hcl_sub).circleAverage_eq, hF0,
      Real.circleAverage_fun_sum fun m _ ↦ (by fun_prop : ContinuousOn
        (fun w ↦ conj (a m) • (F w * conj (w ^ m)) + b m • (F w * w ^ m))
        (sphere 0 |r|)).circleIntegrable']
    have hsum_eq : (∑ x ∈ Finset.Icc 1 N, Real.circleAverage
        (fun w ↦ conj (a x) • (F w * conj (w ^ x)) + b x • (F w * w ^ x)) 0 r) =
        ∑ m ∈ Finset.Icc 1 N, (((‖a m‖ ^ 2 + ‖b m‖ ^ 2) * r ^ (2 * m) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [Real.circleAverage_fun_add
          ((by fun_prop : ContinuousOn (fun w ↦ conj (a m) • (F w * conj (w ^ m)))
            (sphere 0 |r|)).circleIntegrable')
          ((by fun_prop : ContinuousOn (fun w ↦ b m • (F w * w ^ m))
            (sphere 0 |r|)).circleIntegrable'),
        Real.circleAverage_fun_smul, Real.circleAverage_fun_smul,
        circleAverage_mul_conj_pow_of_add_conj hr hH hG hFG hm1,
        circleAverage_mul_pow_of_add_conj hr hH hG hFG hm1, hHc m hm, hGc m hm]
      simp only [smul_eq_mul, ← mul_assoc, conj_mul', mul_conj, normSq_eq_norm_sq]; push_cast; ring
    rw [hsum_eq, smul_eq_mul, ha0, conj_mul']
    simp only [S]
    push_cast
    rfl
  have hf_inner := h_inner f h g hh hg hfg hf_harm
    (by rw [hfg 0 (mem_ball_self one_pos), hg0, map_zero, add_zero, ha0])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hPN0 : P_N 0 = a 0 := by
    have h01 : (∑ m ∈ Finset.Icc 1 N, a m * (0 : ℂ) ^ m) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by rw [zero_pow (by rw [Finset.mem_Icc] at hm; omega), mul_zero]
    have h02 : (∑ m ∈ Finset.Icc 1 N, b m * (0 : ℂ) ^ m) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by rw [zero_pow (by rw [Finset.mem_Icc] at hm; omega), mul_zero]
    simp only [P_N, H_N, G_N, h01, h02, map_zero, add_zero]
  have hPN_inner := h_inner P_N H_N G_N hHN_diff hGN_diff (fun _ _ ↦ rfl) hPN_harm hPN0
    hHN_coeff hGN_coeff
  have hf_cont : ContinuousOn f (sphere 0 |r|) := hf_harm.continuousOn.mono hsub
  have hPN_cont : ContinuousOn P_N (sphere 0 |r|) := hPN_harm.continuousOn.mono hsub
  have hf_re : Real.circleAverage (fun w ↦ (f w * conj (P_N w)).re) 0 r = S := by
    have hcomm := reCLM.circleAverage_comp_comm (f := fun w ↦ f w * conj (P_N w))
      ((hf_cont.mul (conjCLE.continuous.comp_continuousOn hPN_cont)).circleIntegrable')
    rw [hf_inner] at hcomm; exact hcomm
  have hPN_re : Real.circleAverage (fun w ↦ ‖P_N w‖ ^ 2) 0 r = S := by
    have hcomm := reCLM.circleAverage_comp_comm (f := fun w ↦ P_N w * conj (P_N w))
      ((hPN_cont.mul (conjCLE.continuous.comp_continuousOn hPN_cont)).circleIntegrable')
    rw [hPN_inner] at hcomm
    refine (Real.circleAverage_congr_sphere (f₂ := reCLM ∘ fun w ↦ P_N w * conj (P_N w))
      fun w _ ↦ ?_).trans hcomm
    simp only [Function.comp_apply, reCLM_apply, mul_conj, normSq_eq_norm_sq]; norm_cast
  have hi_re : CircleIntegrable (fun w ↦ (2 : ℝ) • (f w * conj (P_N w)).re) 0 r :=
    (ContinuousOn.const_smul
      (reCLM.continuous.comp_continuousOn
        (hf_cont.mul (conjCLE.continuous.comp_continuousOn hPN_cont))) (2 : ℝ)).circleIntegrable'
  have hi_sq : CircleIntegrable (fun w ↦ ‖P_N w‖ ^ 2) 0 r :=
    ((continuous_norm.comp_continuousOn hPN_cont).pow 2).circleIntegrable'
  have h_avg_le : Real.circleAverage
      (fun w ↦ (2 : ℝ) • (f w * conj (P_N w)).re - ‖P_N w‖ ^ 2) 0 r ≤ M ^ 2 :=
    Real.circleAverage_mono_on_of_le_circle (hi_re.sub hi_sq) fun w hw ↦ by
      have hexp : ‖f w - P_N w‖ ^ 2 =
          ‖f w‖ ^ 2 - 2 * (f w * conj (P_N w)).re + ‖P_N w‖ ^ 2 := by
        simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, conj_re, conj_im]
        ring
      have hfw : ‖f w‖ ≤ M := hM w (hsub hw)
      have hfw_sq : ‖f w‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [norm_nonneg (f w)]) hfw
      rw [smul_eq_mul]; linarith [sq_nonneg ‖f w - P_N w‖]
  rw [Real.circleAverage_fun_sub hi_re hi_sq, Real.circleAverage_fun_smul, hf_re, hPN_re,
    smul_eq_mul] at h_avg_le
  linarith

private lemma taylorCoeff_id_mul_eq {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1)) (n : ℕ)
    (hn : 1 ≤ n) :
    iteratedDeriv n (fun z ↦ z * φ z) 0 / (n.factorial : ℂ) =
      iteratedDeriv (n - 1) φ 0 / ((n - 1).factorial : ℂ) := by
  have hsmooth_φ : ContDiffAt ℂ n φ 0 :=
    ((hφ.analyticOnNhd isOpen_ball) 0 (mem_ball_self one_pos)).contDiffAt
  have hsmooth_id : ContDiffAt ℂ n (fun z : ℂ ↦ z) 0 := contDiffAt_id
  have hmul : iteratedDeriv n (fun z : ℂ ↦ z * φ z) 0 =
      (n : ℂ) * iteratedDeriv (n - 1) φ 0 := by
    rw [iteratedDeriv_fun_mul hsmooth_id hsmooth_φ]
    have h_zero : ∀ i ∈ Finset.range (n + 1), i ≠ 1 →
        (n.choose i : ℂ) * iteratedDeriv i (fun z : ℂ ↦ z) 0 * iteratedDeriv (n - i) φ 0 = 0 := by
      intro i _ hi1
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · have hid1 : (fun z : ℂ ↦ z) = fun z ↦ z ^ 1 := by ext z; ring
        have hd0 : iteratedDeriv i (fun z : ℂ ↦ z) 0 = 0 := by
          rw [hid1, iteratedDeriv_fun_pow_zero]
          simp [hi1]
        simp [hd0]
    rw [Finset.sum_eq_single 1 h_zero
      (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (by omega))))]
    simp [Nat.choose_one_right]
  have hfact : (n.factorial : ℂ) = (n : ℂ) * ((n - 1).factorial : ℂ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_sub_one, Nat.factorial_succ]
    push_cast
    ring
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hmul, hfact, mul_div_mul_left _ _ hn_ne]

private lemma taylorCoeff_id_mul_deriv_eq {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (n : ℕ) (hn : 1 ≤ n) :
    iteratedDeriv n (fun z ↦ z * deriv φ z) 0 / (n.factorial : ℂ) =
      (n : ℂ) * (iteratedDeriv n φ 0 / (n.factorial : ℂ)) := by
  have hderiv_diff : DifferentiableOn ℂ (deriv φ) (ball 0 1) := hφ.deriv isOpen_ball
  rw [taylorCoeff_id_mul_eq hderiv_diff n hn, ← iteratedDeriv_succ',
    Nat.sub_add_cancel hn]
  have hfact : (n.factorial : ℂ) = (n : ℂ) * ((n - 1).factorial : ℂ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_sub_one, Nat.factorial_succ]
    push_cast
    ring
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfact]
  field_simp [hn_ne]

/-- **Radial Parseval-Bessel estimate** for Theorem 9 (`HLP-th10`): if `h, g` are holomorphic on
`Metric.ball 0 1`, `minDirectionalStretch (fun z ↦ h z + conj (g z)) 0 = 1`, and
`‖z * deriv h z + conj z * conj (deriv g z)‖ ≤ Λ` on `Metric.ball 0 1`, then `1 ≤ Λ` and for
every `N : ℕ`,
`∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ 2 * (‖a_n‖ ^ 2 + ‖b_n‖ ^ 2) ≤ Λ ^ 2 - 1`. -/
theorem sum_sq_mul_taylorCoeff_le_of_radial_stretch_le {h g : ℂ → ℂ} {Λ : ℝ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hlam0 : minDirectionalStretch (fun z ↦ h z + conj (g z)) 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖z * deriv h z + conj z * conj (deriv g z)‖ ≤ Λ) :
    1 ≤ Λ ∧ ∀ N : ℕ,
      ∑ n ∈ Finset.Icc 2 N,
        (n : ℝ) ^ 2 *
          (‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 +
            ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2) ≤ Λ ^ 2 - 1 := by
  let H₁ : ℂ → ℂ := fun z ↦ z * deriv h z
  let G₁ : ℂ → ℂ := fun z ↦ z * deriv g z
  have hH₁_diff : DifferentiableOn ℂ H₁ (ball 0 1) :=
    differentiableOn_id.mul (hh.deriv isOpen_ball)
  have hG₁_diff : DifferentiableOn ℂ G₁ (ball 0 1) :=
    differentiableOn_id.mul (hg.deriv isOpen_ball)
  have hG₁0 : G₁ 0 = 0 := by simp [G₁]
  have hH₁0 : H₁ 0 = 0 := by simp [H₁]
  have hbound' : ∀ z ∈ ball (0 : ℂ) 1, ‖H₁ z + conj (G₁ z)‖ ≤ Λ := fun z hz ↦ by
    simpa only [H₁, G₁, map_mul] using hbound z hz
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hbound' 0 (mem_ball_self one_pos))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hlam0' : |‖deriv h 0‖ - ‖deriv g 0‖| = 1 := by
    have hda := hh.differentiableAt (isOpen_ball.mem_nhds h0)
    have hdb := hg.differentiableAt (isOpen_ball.mem_nhds h0)
    have h0eq := minDirectionalStretch_add_conj hda hdb
    exact h0eq.symm.trans hlam0
  have h1_sq : 1 ≤ ‖iteratedDeriv 1 H₁ 0 / ((1 : ℕ).factorial : ℂ)‖ ^ 2 +
      ‖iteratedDeriv 1 G₁ 0 / ((1 : ℕ).factorial : ℂ)‖ ^ 2 := by
    rw [taylorCoeff_id_mul_deriv_eq hh 1 le_rfl, taylorCoeff_id_mul_deriv_eq hg 1 le_rfl]
    simp only [Nat.cast_one, one_mul, iteratedDeriv_one, Nat.factorial_one, div_one]
    nlinarith [sq_abs (‖deriv h 0‖ - ‖deriv g 0‖), hlam0',
      norm_nonneg (deriv h 0), norm_nonneg (deriv g 0)]
  have hparseval : ∀ N : ℕ,
      ∑ n ∈ Finset.Icc 1 N,
        (‖iteratedDeriv n H₁ 0 / (n.factorial : ℂ)‖ ^ 2 +
          ‖iteratedDeriv n G₁ 0 / (n.factorial : ℂ)‖ ^ 2) ≤ Λ ^ 2 := fun N ↦ by
    have h := sum_taylorCoeff_norm_sq_le_of_add_conj hH₁_diff hG₁_diff hG₁0
      (fun _ _ ↦ rfl) hbound' N
    simpa [hH₁0] using h
  have hΛ1 : 1 ≤ Λ := by
    have h1 := (h1_sq.trans (Finset.single_le_sum
      (f := fun n : ℕ ↦ ‖iteratedDeriv n H₁ 0 / (n.factorial : ℂ)‖ ^ 2 +
        ‖iteratedDeriv n G₁ 0 / (n.factorial : ℂ)‖ ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))).trans (hparseval 1)
    nlinarith
  refine ⟨hΛ1, fun N ↦ ?_⟩
  rcases lt_or_ge N 2 with hN2 | hN2
  · have hemp : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    nlinarith
  · have h_ins : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hsplit : ∑ n ∈ Finset.Icc 1 N,
        (‖iteratedDeriv n H₁ 0 / (n.factorial : ℂ)‖ ^ 2 +
          ‖iteratedDeriv n G₁ 0 / (n.factorial : ℂ)‖ ^ 2) =
        (‖iteratedDeriv 1 H₁ 0 / ((1 : ℕ).factorial : ℂ)‖ ^ 2 +
          ‖iteratedDeriv 1 G₁ 0 / ((1 : ℕ).factorial : ℂ)‖ ^ 2) +
        ∑ n ∈ Finset.Icc 2 N,
          (‖iteratedDeriv n H₁ 0 / (n.factorial : ℂ)‖ ^ 2 +
            ‖iteratedDeriv n G₁ 0 / (n.factorial : ℂ)‖ ^ 2) := by
      rw [h_ins, Finset.sum_insert (by simp)]
    have hcongr : ∑ n ∈ Finset.Icc 2 N,
        (‖iteratedDeriv n H₁ 0 / (n.factorial : ℂ)‖ ^ 2 +
          ‖iteratedDeriv n G₁ 0 / (n.factorial : ℂ)‖ ^ 2) =
        ∑ n ∈ Finset.Icc 2 N,
          (n : ℝ) ^ 2 *
            (‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ ^ 2 +
              ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn1 : 1 ≤ n := by rw [Finset.mem_Icc] at hn; omega
      rw [taylorCoeff_id_mul_deriv_eq hh n hn1, taylorCoeff_id_mul_deriv_eq hg n hn1,
        norm_mul, norm_mul, Complex.norm_natCast, mul_pow, mul_pow]
      ring
    rw [← hcongr]
    linarith [hparseval N, hsplit]

/-- Cauchy-Schwarz tail bound on finite partial sums for Theorem 9 (`HLP-th10`): if
`a_n * b_n = 0` for all `n ≥ 2` and `0 ≤ r < 1`, then
`∑ n ∈ Finset.Icc 2 N, n * (‖a_n‖ + ‖b_n‖) * r ^ (n - 1) ≤ √(Λ^2 - 1) * r / √(1 - r^2)`. -/
theorem sum_mul_norm_add_pow_le_of_radial_stretch_le {h g : ℂ → ℂ} {Λ r : ℝ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hlam0 : minDirectionalStretch (fun z ↦ h z + conj (g z)) 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖z * deriv h z + conj z * conj (deriv g z)‖ ≤ Λ)
    (hprod : ∀ n : ℕ, 2 ≤ n →
      (iteratedDeriv n h 0 / (n.factorial : ℂ)) * (iteratedDeriv n g 0 / (n.factorial : ℂ)) = 0)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N,
      (n : ℝ) * (‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ +
        ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖) * r ^ (n - 1) ≤
      Real.sqrt (Λ ^ 2 - 1) * r / Real.sqrt (1 - r ^ 2) := by
  obtain ⟨hΛ1, hsum⟩ := sum_sq_mul_taylorCoeff_le_of_radial_stretch_le hh hg hlam0 hbound
  set a : ℕ → ℂ := fun n ↦ iteratedDeriv n h 0 / (n.factorial : ℂ)
  set b : ℕ → ℂ := fun n ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 2 N)
    (fun n ↦ (n : ℝ) * (‖a n‖ + ‖b n‖)) (fun n ↦ r ^ (n - 1))
  have h_prod_sq : ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) * (‖a n‖ + ‖b n‖)) ^ 2 ≤ Λ ^ 2 - 1 := by
    have h_eq : ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) * (‖a n‖ + ‖b n‖)) ^ 2 =
        ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ 2 * (‖a n‖ ^ 2 + ‖b n‖ ^ 2) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have h0 : a n = 0 ∨ b n = 0 := mul_eq_zero.mp (hprod n hn2)
      rcases h0 with ha0 | hb0
      · simp [ha0, mul_pow]
      · simp [hb0, mul_pow]
    rw [h_eq]
    exact hsum N
  have h_geom_sq : ∑ n ∈ Finset.Icc 2 N, (r ^ (n - 1)) ^ 2 ≤ r ^ 2 / (1 - r ^ 2) := by
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    rcases lt_or_ge N 2 with hN2 | hN2
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      positivity
    · have h_eq : ∑ n ∈ Finset.Icc 2 N, (r ^ (n - 1)) ^ 2 =
          r ^ 2 * ∑ k ∈ Finset.range (N - 1), (r ^ 2) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun n _ ↦ n - 2)
          (fun n hn ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hn; omega))
          (fun n₁ hn₁ n₂ hn₂ heq ↦ by
            rw [Finset.mem_Icc] at hn₁ hn₂; omega)
          (fun k hk ↦ ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by
            rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
          (fun n hn ↦ ?_)
        rw [Finset.mem_Icc] at hn
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        omega
      rw [h_eq]
      have hgeo : ∑ k ∈ Finset.range (N - 1), (r ^ 2) ^ k ≤ 1 / (1 - r ^ 2) := by
        rw [geom_sum_eq hr2_lt.ne]
        have hpos : 0 ≤ (r ^ 2) ^ (N - 1) := pow_nonneg (sq_nonneg r) _
        rw [show ((r ^ 2) ^ (N - 1) - 1) / (r ^ 2 - 1) =
            (1 - (r ^ 2) ^ (N - 1)) / (1 - r ^ 2) by
          field_simp [show r ^ 2 - 1 ≠ 0 by linarith, h1r2.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) h1r2.le
      calc r ^ 2 * ∑ k ∈ Finset.range (N - 1), (r ^ 2) ^ k
          ≤ r ^ 2 * (1 / (1 - r ^ 2)) := mul_le_mul_of_nonneg_left hgeo (sq_nonneg r)
        _ = r ^ 2 / (1 - r ^ 2) := by ring
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hΛ2_nn : 0 ≤ Λ ^ 2 - 1 := by nlinarith
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 2 N,
      (n : ℝ) * (‖a n‖ + ‖b n‖) * r ^ (n - 1) :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (pow_nonneg hr0 _)
  have h_sq_bound :
      (∑ n ∈ Finset.Icc 2 N, (n : ℝ) * (‖a n‖ + ‖b n‖) * r ^ (n - 1)) ^ 2 ≤
        (Real.sqrt (Λ ^ 2 - 1) * r / Real.sqrt (1 - r ^ 2)) ^ 2 := by
    have h_mul : (∑ n ∈ Finset.Icc 2 N, ((n : ℝ) * (‖a n‖ + ‖b n‖)) ^ 2) *
        (∑ n ∈ Finset.Icc 2 N, (r ^ (n - 1)) ^ 2) ≤ (Λ ^ 2 - 1) * (r ^ 2 / (1 - r ^ 2)) :=
      mul_le_mul h_prod_sq h_geom_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hΛ2_nn
    have h_rhs_eq : (Real.sqrt (Λ ^ 2 - 1) * r / Real.sqrt (1 - r ^ 2)) ^ 2 =
        (Λ ^ 2 - 1) * (r ^ 2 / (1 - r ^ 2)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hΛ2_nn, Real.sq_sqrt h1r2_pos.le]
      ring
    rw [h_rhs_eq]
    have hcs' : (∑ n ∈ Finset.Icc 2 N, (n : ℝ) * (‖a n‖ + ‖b n‖) * r ^ (n - 1)) ^ 2 ≤
        (∑ n ∈ Finset.Icc 2 N, ((n : ℝ) * (‖a n‖ + ‖b n‖)) ^ 2) *
          (∑ n ∈ Finset.Icc 2 N, (r ^ (n - 1)) ^ 2) := by
      simpa only [mul_assoc] using hcs
    exact hcs'.trans h_mul
  exact le_of_sq_le_sq h_sq_bound (by positivity)

/-- Derivative norm expansion identity: for any holomorphic function `φ : ℂ → ℂ` on
`Metric.ball 0 1`,
`deriv φ z = ∑' n, (n + 1) * (iteratedDeriv (n + 1) φ 0 / (n + 1)!) * z ^ n`. -/
theorem hasSum_deriv_taylorCoeff_mul_pow {φ : ℂ → ℂ} {z : ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hz : z ∈ ball 0 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℂ) * (iteratedDeriv (n + 1) φ 0 / ((n + 1).factorial : ℂ))) *
        z ^ n) (deriv φ z) := by
  refine (hasSum_taylorCoeff_mul_pow (hφ.deriv isOpen_ball) hz).congr_fun fun n ↦ ?_
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hfact : ((n + 1).factorial : ℂ) = ((n : ℂ) + 1) * (n.factorial : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [← iteratedDeriv_succ', hfact]
  field_simp

/-- Tail bound for `deriv h z + μ * deriv g z - (deriv h 0 + μ * deriv g 0)` for `‖μ‖ = 1`
and `‖z‖ ≤ r < 1` under the radial stretch bound of Theorem 9 (`HLP-th10`). -/
theorem norm_deriv_add_sub_zero_le_of_radial_stretch_le {h g : ℂ → ℂ} {Λ r : ℝ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hlam0 : minDirectionalStretch (fun z ↦ h z + conj (g z)) 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖z * deriv h z + conj z * conj (deriv g z)‖ ≤ Λ)
    (hprod : ∀ n : ℕ, 2 ≤ n →
      (iteratedDeriv n h 0 / (n.factorial : ℂ)) * (iteratedDeriv n g 0 / (n.factorial : ℂ)) = 0)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {μ z : ℂ} (hμ : ‖μ‖ = 1) (hz : z ∈ closedBall (0 : ℂ) r) :
    ‖(deriv h z + μ * deriv g z) - (deriv h 0 + μ * deriv g 0)‖ ≤
      Real.sqrt (Λ ^ 2 - 1) * r / Real.sqrt (1 - r ^ 2) := by
  have hz_norm : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz_norm.trans_lt hr1)
  set a : ℕ → ℂ := fun n ↦ iteratedDeriv n h 0 / (n.factorial : ℂ)
  set b : ℕ → ℂ := fun n ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)
  have hsum_h := hasSum_deriv_taylorCoeff_mul_pow hh hz_ball
  have hsum_g := (hasSum_deriv_taylorCoeff_mul_pow hg hz_ball).mul_left μ
  have hsum_comb := hsum_h.add hsum_g
  have h0_eq : (deriv h 0 + μ * deriv g 0) =
      ((0 + 1 : ℂ) * a 1 * z ^ 0 + μ * ((0 + 1 : ℂ) * b 1 * z ^ 0)) := by
    simp [a, b]
  have h_tail : HasSum (fun k : ℕ ↦
      (((k + 2 : ℂ) * (a (k + 2) + μ * b (k + 2))) * z ^ (k + 1)))
      ((deriv h z + μ * deriv g z) - (deriv h 0 + μ * deriv g 0)) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hsum_comb
    rw [Finset.sum_range_one] at hshift
    simp only [Nat.cast_zero, zero_add, one_mul, iteratedDeriv_one, Nat.factorial_one,
      Nat.cast_one, div_one, pow_zero, mul_one] at hshift
    refine hshift.congr_fun fun k ↦ ?_
    push_cast
    ring
  have h_tend : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range N,
        ‖((k + 2 : ℂ) * (a (k + 2) + μ * b (k + 2))) * z ^ (k + 1)‖)
      atTop (𝓝 (∑' k : ℕ,
        ‖((k + 2 : ℂ) * (a (k + 2) + μ * b (k + 2))) * z ^ (k + 1)‖)) :=
    h_tail.summable.norm.hasSum.tendsto_sum_nat
  have h_norm_le_tsum :
      ‖(deriv h z + μ * deriv g z) - (deriv h 0 + μ * deriv g 0)‖ ≤
        ∑' k : ℕ, ‖((k + 2 : ℂ) * (a (k + 2) + μ * b (k + 2))) * z ^ (k + 1)‖ := by
    rw [← h_tail.tsum_eq]
    exact norm_tsum_le_tsum_norm h_tail.summable.norm
  refine h_norm_le_tsum.trans (le_of_tendsto h_tend (Eventually.of_forall fun N ↦ ?_))
  have h_term_le : ∀ k : ℕ,
      ‖((k + 2 : ℂ) * (a (k + 2) + μ * b (k + 2))) * z ^ (k + 1)‖ ≤
        ((k + 2 : ℕ) : ℝ) * (‖a (k + 2)‖ + ‖b (k + 2)‖) * r ^ ((k + 2) - 1) := fun k ↦ by
    rw [norm_mul, norm_mul, norm_pow,
      show (k : ℂ) + 2 = ((k + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    have htri : ‖a (k + 2) + μ * b (k + 2)‖ ≤ ‖a (k + 2)‖ + ‖b (k + 2)‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_mul, hμ, one_mul])
    have hpow : ‖z‖ ^ (k + 1) ≤ r ^ ((k + 2) - 1) := by
      simpa [Nat.add_sub_cancel] using pow_le_pow_left₀ (norm_nonneg z) hz_norm (k + 1)
    exact mul_le_mul (mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg _)) hpow
      (pow_nonneg (norm_nonneg z) _) (by positivity)
  have h_sum_bij :
      ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) * (‖a (k + 2)‖ + ‖b (k + 2)‖) * r ^ ((k + 2) - 1) =
        ∑ n ∈ Finset.Icc 2 (N + 1), (n : ℝ) * (‖a n‖ + ‖b n‖) * r ^ (n - 1) := by
    refine Finset.sum_bij (fun k _ ↦ k + 2)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ ⟨n - 2, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hn; omega),
        by rw [Finset.mem_Icc] at hn; omega⟩)
      (fun _ _ ↦ rfl)
  exact (Finset.sum_le_sum fun k _ ↦ h_term_le k).trans
    (h_sum_bij ▸ sum_mul_norm_add_pow_le_of_radial_stretch_le hh hg hlam0 hbound hprod hr0 hr1
      (N + 1))

end ParsevalBessel

end Papers.arxiv_2404_07666

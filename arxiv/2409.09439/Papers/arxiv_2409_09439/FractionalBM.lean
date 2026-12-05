module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Butzek, Peter Eichelsbacher,
   "Non-uniform Berry–Esseen bounds for Gaussian, Poisson and Rademacher processes",
   arXiv:2409.09439, https://arxiv.org/abs/2409.09439, DOI: https://doi.org/10.1214/26-ejp1607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FbmCovarianceDecay
public import Papers.arxiv_2409_09439.NonUniformBounds

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Fractional Brownian Motion Quadratic Variation Bounds (Section 5.1)

Formalization of Section 5.1 ("Fractional Brownian motion", `main.tex:815-891`) of Butzek and
Eichelsbacher (`arXiv:2409.09439`):

* **`fbm_quad_var_uniform_bound` (`(5.1)`, `main.tex:845-854`)**: uniform four-regime Kolmogorov
  Berry–Esseen bound `|P(F_n ≤ z) - Φ(z)| ≤ fbmQuadVarRate c_H H n` for `0 < H ≤ 3 / 4` and
  `2 ≤ n`.
* **`fbm_quad_var_concentration` (`(5.3)`, `main.tex:869-871`)**: two-sided sub-gamma / chi-square
  tail bound `P(|F_n| ≥ u) ≤ 2 * exp (-(1 / 4) * min (u ^ 2 / 2) (2 ^ (-9 / 4) * A_n ^ (-1 / 2) *
  u))` for all `u ≥ 0`, proved via spectral diagonalization of the fractional Gaussian noise
  correlation matrix and the exact chi-square moment-generating function.
* **`theorem_5_1`, `theorem_5_1_literal_z` (`main.tex:874-882`)**: non-uniform exponential-tail
  Berry–Esseen bound for the discretized quadratic variation `fbmQuadVarNormalized B H n P` across
  `0 < H ≤ 3 / 4` and `2 ≤ n` (both the sharp two-sided `|z|` form and the literal `z` form on
  `main.tex:880`), plus polynomial Theorem 2.2 corollary `theorem_5_1_polynomial` and concrete
  `H = 1 / 2` witness `exists_theorem_5_1_witness`.

## Implementation Notes

* On `main.tex:868`, `\|f_n \otimes_1 f_n\| \le \frac{1}{\sqrt{8}} A_n` implies the **lower** bound
  `c_n(2, f_n) = (8 \|f_n \otimes_1 f_n\|^{1/2})^{-1} \ge 2^{-9/4} A_n^{-1/2}` (printed with `\le`),
  which is the direction needed to upper-bound `(5.3)` (`main.tex:870`).
* On `main.tex:880`, the linear argument inside `min` is printed as `2^{-13/4} A_n^{-1/2} z` without
  absolute value bars; we prove the stronger symmetric `|z|` bound in `theorem_5_1`, which
  immediately implies the literal `z` bound in `theorem_5_1_literal_z` for all `z ∈ ℝ`.
-/

universe u

public section

noncomputable section

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2409_09439

/-! ### Chi-Square MGF and Diagonalized Second-Chaos Representation -/

private lemma integrable_exp_mul_sq_sub_one {t : ℝ} (ht : t ≤ 1 / 4) :
    Integrable (fun x : ℝ ↦ Real.exp (t * (x ^ 2 - 1))) (gaussianReal 0 1) := by
  let b : ℝ := 1 / 2 - t
  have hb : 0 < b := by dsimp only [b]; linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  refine (integrable_withDensity_iff (μ := volume) (f := gaussianPDF 0 1)
    (g := fun x : ℝ ↦ Real.exp (t * (x ^ 2 - 1))) (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)).mpr ?_
  have heq : (fun x : ℝ ↦ Real.exp (t * (x ^ 2 - 1)) * (gaussianPDF 0 1 x).toReal) =
      fun x : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t)) * Real.exp (-b * x ^ 2) := by
    ext x
    have hlin : -(x ^ 2) / 2 + t * (x ^ 2 - 1) = -t + (-b * x ^ 2) := by dsimp only [b]; ring
    rw [mul_comm (Real.exp _), gaussianPDF_def,
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_add, hlin, Real.exp_add, ← mul_assoc]
  rw [heq]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

private lemma integral_exp_mul_sq_sub_one_le {t : ℝ} (ht : t ≤ 1 / 4) :
    ∫ x : ℝ, Real.exp (t * (x ^ 2 - 1)) ∂gaussianReal 0 1 ≤ Real.exp (4 * t ^ 2) := by
  let b : ℝ := 1 / 2 - t
  have hb : 0 < b := by dsimp only [b]; linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (t * (x ^ 2 - 1))) =
      fun x : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t)) * Real.exp (-b * x ^ 2) := by
    ext x
    have hlin : -(x ^ 2) / 2 + t * (x ^ 2 - 1) = -t + (-b * x ^ 2) := by dsimp only [b]; ring
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add, hlin, Real.exp_add, ← mul_assoc]
  rw [heq, integral_const_mul, integral_gaussian b]
  have h1m2t_pos : 0 < 1 - 2 * t := by linarith
  have hrad : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / b) =
      1 / Real.sqrt (1 - 2 * t) := by
    have h2b : 2 * b = 1 - 2 * t := by dsimp only [b]; ring
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two, mul_inv,
      show (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi / Real.sqrt b) =
        ((Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi) / (Real.sqrt 2 * Real.sqrt b) by ring,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne',
      ← Real.sqrt_mul zero_le_two, h2b]
  have hlhs_eq : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t) * Real.sqrt (Real.pi / b) =
      Real.exp (-t) / Real.sqrt (1 - 2 * t) := by
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t) * Real.sqrt (Real.pi / b)
        = Real.exp (-t) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / b)) := by ring
      _ = Real.exp (-t) / Real.sqrt (1 - 2 * t) := by rw [hrad]; ring
  rw [hlhs_eq]
  let u : ℝ := 2 * t
  have hu_le : u ≤ 1 / 2 := by dsimp only [u]; linarith
  have h1mu_pos : 0 < 1 - u := by linarith
  have hpoly : 1 ≤ (1 - u) * (1 + u + 2 * u ^ 2) := by
    have hid : (1 - u) * (1 + u + 2 * u ^ 2) = 1 + u ^ 2 * (1 - 2 * u) := by ring
    rw [hid]
    nlinarith [sq_nonneg u]
  have hinv_le : 1 / (1 - u) ≤ Real.exp (u + 2 * u ^ 2) := by
    have h1 : 1 / (1 - u) ≤ 1 + u + 2 * u ^ 2 := (div_le_iff₀ h1mu_pos).mpr (by linarith)
    have h2 : 1 + u + 2 * u ^ 2 ≤ Real.exp (u + 2 * u ^ 2) := by
      linarith [Real.add_one_le_exp (u + 2 * u ^ 2)]
    exact h1.trans h2
  have hsq_le : (Real.exp (-t) / Real.sqrt (1 - 2 * t)) ^ 2 ≤ (Real.exp (4 * t ^ 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt h1m2t_pos.le, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hexp1 : ((2 : ℕ) : ℝ) * (-t) = -u := by dsimp only [u]; push_cast; ring
    have hexp2 : ((2 : ℕ) : ℝ) * (4 * t ^ 2) = 2 * u ^ 2 := by dsimp only [u]; push_cast; ring
    rw [hexp1, hexp2, show 1 - 2 * t = 1 - u from rfl, div_eq_mul_one_div]
    calc Real.exp (-u) * (1 / (1 - u))
        ≤ Real.exp (-u) * Real.exp (u + 2 * u ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le
      _ = Real.exp (2 * u ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  exact nonneg_le_nonneg_of_sq_le_sq (Real.exp_pos _).le (by simpa only [sq] using hsq_le)

private lemma diag_quad_chaos_mgf_le {n : ℕ} (lam : Fin n → ℝ)
    {s : ℝ} (hs : ∀ i, |s * lam i| ≤ 1 / 4) :
    let γ_n := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
    Integrable (fun z : Fin n → ℝ ↦
      Real.exp (s * ∑ i : Fin n, lam i * ((z i) ^ 2 - 1))) γ_n ∧
      ∫ z : Fin n → ℝ, Real.exp (s * ∑ i : Fin n, lam i * ((z i) ^ 2 - 1)) ∂γ_n ≤
        Real.exp (4 * s ^ 2 * ∑ i : Fin n, (lam i) ^ 2) := by
  let γ_n := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  have hfun : (fun z : Fin n → ℝ ↦ Real.exp (s * ∑ i : Fin n, lam i * ((z i) ^ 2 - 1))) =
      fun z ↦ ∏ i : Fin n, Real.exp ((s * lam i) * ((z i) ^ 2 - 1)) := by
    ext z
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; ring
  have hcoord_int : ∀ i : Fin n,
      Integrable (fun u : ℝ ↦ Real.exp ((s * lam i) * (u ^ 2 - 1))) (gaussianReal 0 1) :=
    fun i ↦ integrable_exp_mul_sq_sub_one ((le_abs_self _).trans (hs i))
  have hint_prod : Integrable (fun z : Fin n → ℝ ↦
      ∏ i : Fin n, Real.exp ((s * lam i) * ((z i) ^ 2 - 1))) γ_n :=
    MeasureTheory.Integrable.fintype_prod hcoord_int
  refine ⟨hfun ▸ hint_prod, ?_⟩
  rw [hfun, integral_fintype_prod_eq_prod
    (f := fun (i : Fin n) (u : ℝ) ↦ Real.exp ((s * lam i) * (u ^ 2 - 1)))]
  calc ∏ i : Fin n, ∫ u : ℝ, Real.exp ((s * lam i) * (u ^ 2 - 1)) ∂gaussianReal 0 1
      ≤ ∏ i : Fin n, Real.exp (4 * (s * lam i) ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (fun i _ ↦ integral_exp_mul_sq_sub_one_le ((le_abs_self _).trans (hs i)))
    _ = Real.exp (∑ i : Fin n, 4 * (s * lam i) ^ 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (4 * s ^ 2 * ∑ i : Fin n, (lam i) ^ 2) := by
        congr 1
        simp_rw [mul_pow, ← mul_assoc, ← Finset.mul_sum]

private lemma diag_quad_chaos_tail_le {n : ℕ} (lam : Fin n → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i)
    (hsum2 : 2 * ∑ i : Fin n, (lam i) ^ 2 = 1) {A : ℝ} (hA_pos : 0 < A)
    (hsum4 : 8 * ∑ i : Fin n, (lam i) ^ 4 ≤ A ^ 2) {u : ℝ} (hu : 0 ≤ u) :
    let γ_n := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
    γ_n.real {z : Fin n → ℝ | u ≤ |∑ i : Fin n, lam i * ((z i) ^ 2 - 1)|} ≤
      2 * Real.exp (-(1 / 4) * min (u ^ 2 / 2)
        ((2 : ℝ) ^ (-(9 / 4 : ℝ)) * A ^ (-(1 / 2 : ℝ)) * u)) := by
  let γ_n := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let G : (Fin n → ℝ) → ℝ := fun z ↦ ∑ i : Fin n, lam i * ((z i) ^ 2 - 1)
  by_cases hu0 : u = 0
  · subst hu0
    have hmin0 : min ((0 : ℝ) ^ 2 / 2) ((2 : ℝ) ^ (-(9 / 4 : ℝ)) * A ^ (-(1 / 2 : ℝ)) * 0) = 0 :=
      by simp
    rw [hmin0, mul_zero, Real.exp_zero, mul_one]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq (probReal_univ (μ := γ_n))).trans
      (by norm_num)
  have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
  let M : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ)) * A ^ (1 / 2 : ℝ)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hlam_le_M : ∀ i : Fin n, lam i ≤ M := fun i ↦ by
    have hi4 : (lam i) ^ 4 ≤ ∑ j : Fin n, (lam j) ^ 4 :=
      Finset.single_le_sum (f := fun j : Fin n ↦ (lam j) ^ 4)
        (fun j _ ↦ by positivity) (Finset.mem_univ i)
    have hM4 : M ^ 4 = (1 / 8 : ℝ) * A ^ 2 := by
      dsimp only [M]
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 4, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast (A ^ _) 4, ← Real.rpow_mul hA_pos.le]
      norm_num
    have hle4 : (lam i) ^ 4 ≤ M ^ 4 := by linarith
    have hsq : (lam i) ^ 2 ≤ M ^ 2 :=
      nonneg_le_nonneg_of_sq_le_sq (sq_nonneg M)
        (by calc (lam i) ^ 2 * (lam i) ^ 2 = (lam i) ^ 4 := by ring
          _ ≤ M ^ 4 := hle4
          _ = M ^ 2 * M ^ 2 := by ring)
    exact nonneg_le_nonneg_of_sq_le_sq hM_pos.le (by simpa only [sq] using hsq)
  let s : ℝ := min (u / 4) (1 / (4 * M))
  have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
  have hs_lam : ∀ i : Fin n, |s * lam i| ≤ 1 / 4 := fun i ↦ by
    rw [abs_of_nonneg (mul_nonneg hs_pos.le (hlam_nn i))]
    have hsM : s ≤ 1 / (4 * M) := min_le_right _ _
    calc s * lam i ≤ (1 / (4 * M)) * M :=
          mul_le_mul hsM (hlam_le_M i) (hlam_nn i) (by positivity)
      _ = 1 / 4 := by field_simp [hM_pos.ne']
  have hneg_s_lam : ∀ i : Fin n, |(-s) * lam i| ≤ 1 / 4 := fun i ↦ by
    simpa [neg_mul, abs_neg] using hs_lam i
  obtain ⟨hint_pos, hmgf_pos⟩ := diag_quad_chaos_mgf_le lam hs_lam
  obtain ⟨hint_neg, hmgf_neg⟩ := diag_quad_chaos_mgf_le lam hneg_s_lam
  have hsum_half : ∑ i : Fin n, (lam i) ^ 2 = 1 / 2 := by linarith
  have h4s : 4 * s ^ 2 * ∑ i : Fin n, (lam i) ^ 2 = 2 * s ^ 2 := by rw [hsum_half]; ring
  have h4ns : 4 * (-s) ^ 2 * ∑ i : Fin n, (lam i) ^ 2 = 2 * s ^ 2 := by rw [hsum_half]; ring
  rw [h4s] at hmgf_pos
  rw [h4ns] at hmgf_neg
  have hmarkov (ε : ℝ)
      (hint : Integrable (fun z ↦ Real.exp ((ε * s) * G z)) γ_n)
      (hmgf : ∫ z, Real.exp ((ε * s) * G z) ∂γ_n ≤ Real.exp (2 * s ^ 2)) :
      γ_n.real {z | u ≤ ε * G z} ≤ Real.exp (-(s * u / 2)) := by
    have hmeas_G : Measurable G := by
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      exact measurable_const.mul (((measurable_pi_apply i).pow_const 2).sub measurable_const)
    have hset_m : MeasurableSet {z : Fin n → ℝ | u ≤ ε * G z} :=
      measurableSet_le measurable_const (measurable_const.mul hmeas_G)
    have hind_le : ∀ z : Fin n → ℝ,
        Real.exp (s * u) * ({z' | u ≤ ε * G z'}.indicator (1 : (Fin n → ℝ) → ℝ) z) ≤
          Real.exp ((ε * s) * G z) := fun z ↦ by
      by_cases hz : u ≤ ε * G z
      · simp only [Set.mem_ofPred_eq, hz, indicator_of_mem, Pi.one_apply, mul_one]
        exact Real.exp_le_exp.mpr (by nlinarith [hs_pos])
      · simp only [Set.mem_ofPred_eq, hz, not_false_eq_true, indicator_of_notMem, mul_zero]
        exact (Real.exp_pos _).le
    have hint_ind : Integrable (fun z ↦
        Real.exp (s * u) * ({z' | u ≤ ε * G z'}.indicator (1 : (Fin n → ℝ) → ℝ) z)) γ_n :=
      ((integrable_const (1 : ℝ)).indicator hset_m).const_mul (Real.exp (s * u))
    have hle := (integral_mono hint_ind hint hind_le).trans hmgf
    rw [integral_const_mul, integral_indicator hset_m, Pi.one_def, setIntegral_const,
      smul_eq_mul, mul_one] at hle
    have hdiv : γ_n.real {z | u ≤ ε * G z} ≤ Real.exp (2 * s ^ 2 - s * u) := by
      rw [Real.exp_sub]
      exact (le_div_iff₀' (Real.exp_pos _)).mpr hle
    have hsu : 2 * s ^ 2 - s * u ≤ -(s * u / 2) := by
      have hs_u4 : s ≤ u / 4 := min_le_left _ _
      nlinarith [hs_pos]
    exact hdiv.trans (Real.exp_le_exp.mpr hsu)
  have hpos_tail := hmarkov 1 (by simpa using hint_pos) (by simpa using hmgf_pos)
  have hneg_tail := hmarkov (-1) (by simpa using hint_neg) (by simpa using hmgf_neg)
  have hunion : {z : Fin n → ℝ | u ≤ |G z|} ⊆
      {z | u ≤ 1 * G z} ∪ {z | u ≤ (-1) * G z} := fun z hz ↦ by
    have hz' : u ≤ |G z| := hz
    rcases le_abs.mp hz' with h1 | h2
    · exact Or.inl (by change u ≤ 1 * G z; linarith)
    · exact Or.inr (by change u ≤ (-1) * G z; linarith)
  have hexp_bound : -(s * u / 2) ≤
      -(1 / 4) * min (u ^ 2 / 2) ((2 : ℝ) ^ (-(9 / 4 : ℝ)) * A ^ (-(1 / 2 : ℝ)) * u) := by
    have hM_inv : (2 : ℝ) ^ (-(9 / 4 : ℝ)) * A ^ (-(1 / 2 : ℝ)) = 1 / (8 * M) := by
      dsimp only [M]
      have h2prod : (2 : ℝ) ^ (3 : ℝ) * (2 : ℝ) ^ (-(3 / 4 : ℝ)) = (2 : ℝ) ^ (9 / 4 : ℝ) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      have h8eq : 8 * ((2 : ℝ) ^ (-(3 / 4 : ℝ)) * A ^ (1 / 2 : ℝ)) =
          (2 : ℝ) ^ (9 / 4 : ℝ) * A ^ (1 / 2 : ℝ) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← mul_assoc, h2prod]
      rw [h8eq, Real.rpow_neg zero_le_two, Real.rpow_neg hA_pos.le, ← mul_inv, ← one_div]
    have hsu_eq : s * u / 2 = (1 / 4) * min (u ^ 2 / 2) ((2 / (4 * M)) * u) := by
      dsimp only [s]
      rcases le_total (u / 4) (1 / (4 * M)) with h1 | h2
      · have h1' : u ^ 2 / 2 ≤ (2 / (4 * M)) * u := by
          have := mul_le_mul_of_nonneg_right h1 hu_pos.le
          have hl : (u / 4) * u = u ^ 2 / 4 := by ring
          have hr : (1 / (4 * M)) * u = ((2 / (4 * M)) * u) / 2 := by ring
          linarith
        rw [min_eq_left h1, min_eq_left h1']
        ring
      · have h2' : (2 / (4 * M)) * u ≤ u ^ 2 / 2 := by
          have := mul_le_mul_of_nonneg_right h2 hu_pos.le
          have hl : (1 / (4 * M)) * u = ((2 / (4 * M)) * u) / 2 := by ring
          have hr : (u / 4) * u = u ^ 2 / 4 := by ring
          linarith
        rw [min_eq_right h2, min_eq_right h2']
        ring
    have hlin_ge : (2 : ℝ) ^ (-(9 / 4 : ℝ)) * A ^ (-(1 / 2 : ℝ)) ≤ 2 / (4 * M) := by
      rw [hM_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hmin_ge : min (u ^ 2 / 2) ((2 : ℝ) ^ (-(9 / 4 : ℝ)) * A ^ (-(1 / 2 : ℝ)) * u) ≤
        min (u ^ 2 / 2) ((2 / (4 * M)) * u) :=
      min_le_min_left _ (mul_le_mul_of_nonneg_right hlin_ge hu_pos.le)
    rw [hsu_eq]
    linarith
  calc γ_n.real {z | u ≤ |G z|}
      ≤ γ_n.real ({z | u ≤ 1 * G z} ∪ {z | u ≤ (-1) * G z}) := measureReal_mono hunion
    _ ≤ γ_n.real {z | u ≤ 1 * G z} + γ_n.real {z | u ≤ (-1) * G z} := measureReal_union_le _ _
    _ ≤ Real.exp (-(s * u / 2)) + Real.exp (-(s * u / 2)) := add_le_add hpos_tail hneg_tail
    _ = 2 * Real.exp (-(s * u / 2)) := by ring
    _ ≤ 2 * Real.exp (-(1 / 4) * min (u ^ 2 / 2)
          ((2 : ℝ) ^ (-(9 / 4 : ℝ)) * A ^ (-(1 / 2 : ℝ)) * u)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) zero_le_two

private lemma coeFn_finset_sum_lp {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, f i ω := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
    rw [Finset.sum_empty, Finset.sum_empty, hω, Pi.zero_apply]
  | cons a t ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ t, f i), ih] with ω hadd ht
    rw [Finset.sum_cons, Finset.sum_cons, hadd, Pi.add_apply, ht]

private lemma sq_sub_one_gaussianReal_moments :
    Integrable (fun u : ℝ ↦ u ^ 2 - 1) (gaussianReal 0 1) ∧
      Integrable (fun u : ℝ ↦ (u ^ 2 - 1) ^ 2) (gaussianReal 0 1) ∧
      Integrable (fun u : ℝ ↦ (u ^ 2 - 1) ^ 3) (gaussianReal 0 1) ∧
      Integrable (fun u : ℝ ↦ (u ^ 2 - 1) ^ 4) (gaussianReal 0 1) ∧
      ∫ u : ℝ, (u ^ 2 - 1) ∂gaussianReal 0 1 = 0 ∧
      ∫ u : ℝ, (u ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 ∧
      ∫ u : ℝ, (u ^ 2 - 1) ^ 4 ∂gaussianReal 0 1 = 60 := by
  have hg : ∀ k : ℕ, Integrable (fun u : ℝ ↦ u ^ k) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1
  have hm (m : ℕ) :
      ∫ u : ℝ, u ^ (2 * m) ∂gaussianReal 0 1 = (Nat.doubleFactorial (2 * m - 1) : ℝ) := by
    simpa only [sub_zero, NNReal.coe_one, one_pow, one_mul] using
      TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 m
  have hm2 : ∫ u : ℝ, u ^ 2 ∂gaussianReal 0 1 = 1 := by simpa [Nat.doubleFactorial] using hm 1
  have hm4 : ∫ u : ℝ, u ^ 4 ∂gaussianReal 0 1 = 3 := by simpa [Nat.doubleFactorial] using hm 2
  have hm6 : ∫ u : ℝ, u ^ 6 ∂gaussianReal 0 1 = 15 := by simpa [Nat.doubleFactorial] using hm 3
  have hm8 : ∫ u : ℝ, u ^ 8 ∂gaussianReal 0 1 = 105 := by simpa [Nat.doubleFactorial] using hm 4
  have hi1 : Integrable (fun u : ℝ ↦ u ^ 2 - 1) (gaussianReal 0 1) :=
    (hg 2).sub (integrable_const 1)
  have hi2 : Integrable (fun u : ℝ ↦ (u ^ 2 - 1) ^ 2) (gaussianReal 0 1) := by
    refine (((hg 4).sub ((hg 2).const_mul 2)).add (integrable_const 1)).congr
      (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hi3 : Integrable (fun u : ℝ ↦ (u ^ 2 - 1) ^ 3) (gaussianReal 0 1) := by
    refine ((((hg 6).sub ((hg 4).const_mul 3)).add ((hg 2).const_mul 3)).sub
      (integrable_const 1)).congr (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hi4 : Integrable (fun u : ℝ ↦ (u ^ 2 - 1) ^ 4) (gaussianReal 0 1) := by
    refine (((((hg 8).sub ((hg 6).const_mul 4)).add ((hg 4).const_mul 6)).sub
      ((hg 2).const_mul 4)).add (integrable_const 1)).congr
      (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  refine ⟨hi1, hi2, hi3, hi4, ?_, ?_, ?_⟩
  · rw [integral_sub (hg 2) (integrable_const 1), hm2, integral_const]; simp
  · have ha1 : Integrable (fun u : ℝ ↦ u ^ 4 - 2 * u ^ 2) (gaussianReal 0 1) :=
      (hg 4).sub ((hg 2).const_mul 2)
    have heq : (fun u : ℝ ↦ (u ^ 2 - 1) ^ 2) = fun u ↦ (u ^ 4 - 2 * u ^ 2) + 1 := by ext u; ring
    rw [heq, integral_add ha1 (integrable_const 1),
      integral_sub (hg 4) ((hg 2).const_mul 2), integral_const_mul, hm4, hm2, integral_const]
    simp; norm_num
  · have hb1 : Integrable (fun u : ℝ ↦ u ^ 8 - 4 * u ^ 6) (gaussianReal 0 1) :=
      (hg 8).sub ((hg 6).const_mul 4)
    have hb2 : Integrable (fun u : ℝ ↦ (u ^ 8 - 4 * u ^ 6) + 6 * u ^ 4) (gaussianReal 0 1) :=
      hb1.add ((hg 4).const_mul 6)
    have hb3 : Integrable (fun u : ℝ ↦ ((u ^ 8 - 4 * u ^ 6) + 6 * u ^ 4) - 4 * u ^ 2)
        (gaussianReal 0 1) := hb2.sub ((hg 2).const_mul 4)
    have heq : (fun u : ℝ ↦ (u ^ 2 - 1) ^ 4) =
        fun u ↦ (((u ^ 8 - 4 * u ^ 6) + 6 * u ^ 4) - 4 * u ^ 2) + 1 := by ext u; ring
    rw [heq, integral_add hb3 (integrable_const 1), integral_sub hb2 ((hg 2).const_mul 4),
      integral_add hb1 ((hg 4).const_mul 6), integral_sub (hg 8) ((hg 6).const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hm8, hm6, hm4, hm2, integral_const]
    simp; norm_num

private lemma indep_centered_sum_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y μ)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hX1 : Integrable X μ) (hX2 : Integrable (fun ω ↦ (X ω) ^ 2) μ)
    (hX3 : Integrable (fun ω ↦ (X ω) ^ 3) μ) (hX4 : Integrable (fun ω ↦ (X ω) ^ 4) μ)
    (hY1 : Integrable Y μ) (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ)
    (hY3 : Integrable (fun ω ↦ (Y ω) ^ 3) μ) (hY4 : Integrable (fun ω ↦ (Y ω) ^ 4) μ)
    (hmX : ∫ ω, X ω ∂μ = 0) (hmY : ∫ ω, Y ω ∂μ = 0) :
    Integrable (fun ω ↦ X ω + Y ω) μ ∧
      Integrable (fun ω ↦ (X ω + Y ω) ^ 2) μ ∧
      Integrable (fun ω ↦ (X ω + Y ω) ^ 3) μ ∧
      Integrable (fun ω ↦ (X ω + Y ω) ^ 4) μ ∧
      ∫ ω, (X ω + Y ω) ∂μ = 0 ∧
      ∫ ω, (X ω + Y ω) ^ 2 ∂μ = (∫ ω, (X ω) ^ 2 ∂μ) + ∫ ω, (Y ω) ^ 2 ∂μ ∧
      ∫ ω, (X ω + Y ω) ^ 4 ∂μ =
        (∫ ω, (X ω) ^ 4 ∂μ) + 6 * (∫ ω, (X ω) ^ 2 ∂μ) * (∫ ω, (Y ω) ^ 2 ∂μ) +
          ∫ ω, (Y ω) ^ 4 ∂μ := by
  have hi_xy : Integrable (fun ω ↦ X ω * Y ω) μ :=
    (hX2.add hY2).mono' (hXm.mul hYm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|X ω| - |Y ω|), sq_abs (X ω), sq_abs (Y ω)])
  have hi_x2y : Integrable (fun ω ↦ (X ω) ^ 2 * Y ω) μ :=
    (hX4.add hY2).mono' ((hXm.pow_const 2).mul hYm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
        rw [abs_of_nonneg (sq_nonneg (X ω))]
        nlinarith [sq_nonneg ((X ω) ^ 2 - |Y ω|), sq_abs (Y ω)])
  have hi_xy2 : Integrable (fun ω ↦ X ω * (Y ω) ^ 2) μ :=
    (hX2.add hY4).mono' (hXm.mul (hYm.pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
        rw [abs_of_nonneg (sq_nonneg (Y ω))]
        nlinarith [sq_nonneg (|X ω| - (Y ω) ^ 2), sq_abs (X ω)])
  have hi_x3y : Integrable (fun ω ↦ (X ω) ^ 3 * Y ω) μ :=
    (hX4.add hY4).mono' ((hXm.pow_const 3).mul hYm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow]
        have hpoly : 0 ≤ (|X ω| - |Y ω|) ^ 2 *
            (3 * |X ω| ^ 2 + 2 * |X ω| * |Y ω| + |Y ω| ^ 2) :=
          mul_nonneg (sq_nonneg _) (by positivity)
        have hexp : (|X ω| - |Y ω|) ^ 2 *
            (3 * |X ω| ^ 2 + 2 * |X ω| * |Y ω| + |Y ω| ^ 2) =
            3 * |X ω| ^ 4 - 4 * (|X ω| ^ 3 * |Y ω|) + |Y ω| ^ 4 := by ring
        have h4X : |X ω| ^ 4 = (X ω) ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        have h4Y : |Y ω| ^ 4 = (Y ω) ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        have hX4_nn : 0 ≤ (X ω) ^ 4 := by positivity
        have hY4_nn : 0 ≤ (Y ω) ^ 4 := by positivity
        linarith [abs_nonneg (X ω), abs_nonneg (Y ω), hX4_nn, hY4_nn])
  have hi_xy3 : Integrable (fun ω ↦ X ω * (Y ω) ^ 3) μ :=
    (hX4.add hY4).mono' (hXm.mul (hYm.pow_const 3)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow]
        have hpoly : 0 ≤ (|Y ω| - |X ω|) ^ 2 *
            (3 * |Y ω| ^ 2 + 2 * |Y ω| * |X ω| + |X ω| ^ 2) :=
          mul_nonneg (sq_nonneg _) (by positivity)
        have hexp : (|Y ω| - |X ω|) ^ 2 *
            (3 * |Y ω| ^ 2 + 2 * |Y ω| * |X ω| + |X ω| ^ 2) =
            3 * |Y ω| ^ 4 - 4 * (|X ω| * |Y ω| ^ 3) + |X ω| ^ 4 := by ring
        have h4X : |X ω| ^ 4 = (X ω) ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        have h4Y : |Y ω| ^ 4 = (Y ω) ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        have hX4_nn : 0 ≤ (X ω) ^ 4 := by positivity
        have hY4_nn : 0 ≤ (Y ω) ^ 4 := by positivity
        linarith [abs_nonneg (X ω), abs_nonneg (Y ω), hX4_nn, hY4_nn])
  have hi_x2y2 : Integrable (fun ω ↦ (X ω) ^ 2 * (Y ω) ^ 2) μ :=
    (hX4.add hY4).mono' ((hXm.pow_const 2).mul (hYm.pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg (X ω)) (sq_nonneg (Y ω)))]
        nlinarith [sq_nonneg ((X ω) ^ 2 - (Y ω) ^ 2)])
  have hi_sum2 : Integrable (fun ω ↦ (X ω + Y ω) ^ 2) μ := by
    refine ((hX2.add (hi_xy.const_mul 2)).add hY2).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]; ring
  have hi_sum3 : Integrable (fun ω ↦ (X ω + Y ω) ^ 3) μ := by
    refine (((hX3.add (hi_x2y.const_mul 3)).add (hi_xy2.const_mul 3)).add hY3).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]; ring
  have hi_sum4 : Integrable (fun ω ↦ (X ω + Y ω) ^ 4) μ := by
    refine ((((hX4.add (hi_x3y.const_mul 4)).add (hi_x2y2.const_mul 6)).add
      (hi_xy3.const_mul 4)).add hY4).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply]; ring
  have hm_xy : ∫ ω, X ω * Y ω ∂μ = 0 := by
    rw [hXY.integral_fun_mul_eq_mul_integral hXm.aestronglyMeasurable hYm.aestronglyMeasurable,
      hmX, zero_mul]
  have hm_x3y : ∫ ω, (X ω) ^ 3 * Y ω ∂μ = 0 := by
    have hind : IndepFun (fun ω ↦ (X ω) ^ 3) Y μ :=
      hXY.comp (measurable_id'.pow_const 3) measurable_id'
    rw [hind.integral_fun_mul_eq_mul_integral (hXm.pow_const 3).aestronglyMeasurable
      hYm.aestronglyMeasurable, hmY, mul_zero]
  have hm_xy3 : ∫ ω, X ω * (Y ω) ^ 3 ∂μ = 0 := by
    have hind : IndepFun X (fun ω ↦ (Y ω) ^ 3) μ :=
      hXY.comp measurable_id' (measurable_id'.pow_const 3)
    rw [hind.integral_fun_mul_eq_mul_integral hXm.aestronglyMeasurable
      (hYm.pow_const 3).aestronglyMeasurable, hmX, zero_mul]
  have hm_x2y2 : ∫ ω, (X ω) ^ 2 * (Y ω) ^ 2 ∂μ =
      (∫ ω, (X ω) ^ 2 ∂μ) * ∫ ω, (Y ω) ^ 2 ∂μ := by
    have hind : IndepFun (fun ω ↦ (X ω) ^ 2) (fun ω ↦ (Y ω) ^ 2) μ :=
      hXY.comp (measurable_id'.pow_const 2) (measurable_id'.pow_const 2)
    exact hind.integral_fun_mul_eq_mul_integral (hXm.pow_const 2).aestronglyMeasurable
      (hYm.pow_const 2).aestronglyMeasurable
  refine ⟨hX1.add hY1, hi_sum2, hi_sum3, hi_sum4, ?_, ?_, ?_⟩
  · rw [integral_add hX1 hY1, hmX, hmY, add_zero]
  · have hc1 : Integrable (fun ω ↦ (X ω) ^ 2 + 2 * (X ω * Y ω)) μ := hX2.add (hi_xy.const_mul 2)
    have heq : (fun ω ↦ (X ω + Y ω) ^ 2) = fun ω ↦ ((X ω) ^ 2 + 2 * (X ω * Y ω)) + (Y ω) ^ 2 := by
      ext ω; ring
    rw [heq, integral_add hc1 hY2,
      integral_add hX2 (hi_xy.const_mul 2), integral_const_mul, hm_xy, mul_zero, add_zero]
  · have hd1 : Integrable (fun ω ↦ (X ω) ^ 4 + 4 * ((X ω) ^ 3 * Y ω)) μ :=
      hX4.add (hi_x3y.const_mul 4)
    have hd2 : Integrable (fun ω ↦ ((X ω) ^ 4 + 4 * ((X ω) ^ 3 * Y ω)) +
        6 * ((X ω) ^ 2 * (Y ω) ^ 2)) μ := hd1.add (hi_x2y2.const_mul 6)
    have hd3 : Integrable (fun ω ↦ (((X ω) ^ 4 + 4 * ((X ω) ^ 3 * Y ω)) +
        6 * ((X ω) ^ 2 * (Y ω) ^ 2)) + 4 * (X ω * (Y ω) ^ 3)) μ := hd2.add (hi_xy3.const_mul 4)
    have heq : (fun ω ↦ (X ω + Y ω) ^ 4) = fun ω ↦
        ((((X ω) ^ 4 + 4 * ((X ω) ^ 3 * Y ω)) + 6 * ((X ω) ^ 2 * (Y ω) ^ 2)) +
          4 * (X ω * (Y ω) ^ 3)) + (Y ω) ^ 4 := by
      ext ω; ring
    rw [heq, integral_add hd3 hY4, integral_add hd2 (hi_xy3.const_mul 4),
      integral_add hd1 (hi_x2y2.const_mul 6), integral_add hX4 (hi_x3y.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hm_x3y, hm_x2y2, hm_xy3]
    ring

private lemma diag_quad_chaos_moments_and_membership {n : ℕ} (lam : Fin n → ℝ) :
    let γ_n := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
    let W_n := piGaussianLinearObservable (Fin n)
    let G_fn : (Fin n → ℝ) → ℝ := fun z ↦ ∑ i : Fin n, lam i * ((z i) ^ 2 - 1)
    ∃ G : Lp ℝ 2 γ_n,
      (⇑G =ᵐ[γ_n] G_fn) ∧
      G ∈ isonormalWienerChaos W_n γ_n 2 ∧
      ∫ z, (G_fn z) ^ 2 ∂γ_n = 2 * ∑ i : Fin n, (lam i) ^ 2 ∧
      ∫ z, (G_fn z) ^ 4 ∂γ_n =
        3 * (2 * ∑ i : Fin n, (lam i) ^ 2) ^ 2 + 48 * ∑ i : Fin n, (lam i) ^ 4 := by
  let γ_n := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let W_n := piGaussianLinearObservable (Fin n)
  let hW := isIsonormalProcess_pi_gaussianReal (Fin n)
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have he_norm : ∀ i : Fin n, ‖e i‖ = 1 := fun i ↦ by simp [e]
  have hWe : ∀ (i : Fin n) (z : Fin n → ℝ), W_n (e i) z = z i := fun i z ↦ by
    simp [W_n, e, piGaussianLinearObservable_apply]
  have hh2 : ∀ x : ℝ, Polynomial.aeval x (Polynomial.hermite 2) = x ^ 2 - 1 := fun x ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ, Polynomial.hermite_one,
      Polynomial.derivative_X]
    simp; ring
  let U_lp : Fin n → Lp ℝ 2 γ_n := fun i ↦ (hW.memLp_two_aeval_hermite 2 (e i)).toLp _
  have hU_mem : ∀ i : Fin n, U_lp i ∈ isonormalWienerChaos W_n γ_n 2 := fun i ↦
    hermite_mem_isonormalWienerChaos (he_norm i) (hW.memLp_two_aeval_hermite 2 (e i)).coeFn_toLp
  let G : Lp ℝ 2 γ_n := ∑ i : Fin n, lam i • U_lp i
  have hG_mem : G ∈ isonormalWienerChaos W_n γ_n 2 :=
    (isonormalWienerChaos W_n γ_n 2).sum_mem fun i _ ↦
      (isonormalWienerChaos W_n γ_n 2).smul_mem (lam i) (hU_mem i)
  have hG_ae : ⇑G =ᵐ[γ_n] fun z ↦ ∑ i : Fin n, lam i * ((z i) ^ 2 - 1) := by
    have hsum_ae := coeFn_finset_sum_lp (Finset.univ : Finset (Fin n)) (fun i ↦ lam i • U_lp i)
    have hall : ∀ᵐ z ∂γ_n, ∀ i : Fin n,
        (lam i • U_lp i : Lp ℝ 2 γ_n) z = lam i * ((z i) ^ 2 - 1) := by
      rw [ae_all_iff]
      intro i
      filter_upwards [Lp.coeFn_smul (lam i) (U_lp i),
        (hW.memLp_two_aeval_hermite 2 (e i)).coeFn_toLp] with z hsm hu
      rw [hsm, Pi.smul_apply, hu, hWe, hh2, smul_eq_mul]
    filter_upwards [hsum_ae, hall] with z hz hi
    rw [hz]
    exact Finset.sum_congr rfl fun i _ ↦ hi i
  let f : Fin n → (Fin n → ℝ) → ℝ := fun i z ↦ lam i * ((z i) ^ 2 - 1)
  have hf_meas : ∀ i : Fin n, Measurable (f i) := fun i ↦
    measurable_const.mul (((measurable_pi_apply i).pow_const 2).sub measurable_const)
  have hf_indep : iIndepFun f γ_n :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
      (X := fun i (u : ℝ) ↦ lam i * (u ^ 2 - 1))
      (fun i ↦ (measurable_const.mul ((measurable_id'.pow_const 2).sub
        measurable_const)).aemeasurable)
  obtain ⟨hgi1, hgi2, hgi3, hgi4, hgm1, hgm2, hgm4⟩ := sq_sub_one_gaussianReal_moments
  have hf_coord (i : Fin n) :
      Integrable (f i) γ_n ∧
      Integrable (fun z ↦ (f i z) ^ 2) γ_n ∧
      Integrable (fun z ↦ (f i z) ^ 3) γ_n ∧
      Integrable (fun z ↦ (f i z) ^ 4) γ_n ∧
      ∫ z, f i z ∂γ_n = 0 ∧
      ∫ z, (f i z) ^ 2 ∂γ_n = 2 * (lam i) ^ 2 ∧
      ∫ z, (f i z) ^ 4 ∂γ_n = 60 * (lam i) ^ 4 := by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
    have hmap : γ_n.map (fun z : Fin n → ℝ ↦ z i) = gaussianReal 0 1 := hmp.map_eq
    have hp1 : Integrable (fun u : ℝ ↦ lam i * (u ^ 2 - 1)) (gaussianReal 0 1) :=
      hgi1.const_mul (lam i)
    have hp2 : Integrable (fun u : ℝ ↦ (lam i) ^ 2 * (u ^ 2 - 1) ^ 2) (gaussianReal 0 1) :=
      hgi2.const_mul ((lam i) ^ 2)
    have hp3 : Integrable (fun u : ℝ ↦ (lam i) ^ 3 * (u ^ 2 - 1) ^ 3) (gaussianReal 0 1) :=
      hgi3.const_mul ((lam i) ^ 3)
    have hp4 : Integrable (fun u : ℝ ↦ (lam i) ^ 4 * (u ^ 2 - 1) ^ 4) (gaussianReal 0 1) :=
      hgi4.const_mul ((lam i) ^ 4)
    have hp1m : Integrable (fun u : ℝ ↦ lam i * (u ^ 2 - 1))
        (γ_n.map (fun z : Fin n → ℝ ↦ z i)) := by
      rw [hmap]; exact hp1
    have hp2m : Integrable (fun u : ℝ ↦ (lam i) ^ 2 * (u ^ 2 - 1) ^ 2)
        (γ_n.map (fun z : Fin n → ℝ ↦ z i)) := by
      rw [hmap]; exact hp2
    have hp3m : Integrable (fun u : ℝ ↦ (lam i) ^ 3 * (u ^ 2 - 1) ^ 3)
        (γ_n.map (fun z : Fin n → ℝ ↦ z i)) := by
      rw [hmap]; exact hp3
    have hp4m : Integrable (fun u : ℝ ↦ (lam i) ^ 4 * (u ^ 2 - 1) ^ 4)
        (γ_n.map (fun z : Fin n → ℝ ↦ z i)) := by
      rw [hmap]; exact hp4
    have hi1 : Integrable (f i) γ_n :=
      (integrable_map_measure hp1m.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp hp1m
    have hi2 : Integrable (fun z : Fin n → ℝ ↦ (f i z) ^ 2) γ_n := by
      have hm := (integrable_map_measure hp2m.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp hp2m
      exact hm.congr (Filter.Eventually.of_forall fun z ↦ by dsimp only [f, Function.comp]; ring)
    have hi3 : Integrable (fun z : Fin n → ℝ ↦ (f i z) ^ 3) γ_n := by
      have hm := (integrable_map_measure hp3m.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp hp3m
      exact hm.congr (Filter.Eventually.of_forall fun z ↦ by dsimp only [f, Function.comp]; ring)
    have hi4 : Integrable (fun z : Fin n → ℝ ↦ (f i z) ^ 4) γ_n := by
      have hm := (integrable_map_measure hp4m.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp hp4m
      exact hm.congr (Filter.Eventually.of_forall fun z ↦ by dsimp only [f, Function.comp]; ring)
    refine ⟨hi1, hi2, hi3, hi4, ?_, ?_, ?_⟩
    · have him1 := integral_map (μ := γ_n) (φ := fun z : Fin n → ℝ ↦ z i)
        (f := fun u : ℝ ↦ lam i * (u ^ 2 - 1)) (measurable_pi_apply i).aemeasurable
        hp1m.aestronglyMeasurable
      dsimp only [f]
      rw [← him1, hmap, integral_const_mul, hgm1, mul_zero]
    · have him2 := integral_map (μ := γ_n) (φ := fun z : Fin n → ℝ ↦ z i)
        (f := fun u : ℝ ↦ (lam i) ^ 2 * (u ^ 2 - 1) ^ 2) (measurable_pi_apply i).aemeasurable
        hp2m.aestronglyMeasurable
      have heq : (fun z : Fin n → ℝ ↦ (f i z) ^ 2) =
          fun z ↦ (lam i) ^ 2 * ((z i) ^ 2 - 1) ^ 2 := by ext z; dsimp only [f]; ring
      rw [heq, ← him2, hmap, integral_const_mul, hgm2]; ring
    · have him4 := integral_map (μ := γ_n) (φ := fun z : Fin n → ℝ ↦ z i)
        (f := fun u : ℝ ↦ (lam i) ^ 4 * (u ^ 2 - 1) ^ 4) (measurable_pi_apply i).aemeasurable
        hp4m.aestronglyMeasurable
      have heq : (fun z : Fin n → ℝ ↦ (f i z) ^ 4) =
          fun z ↦ (lam i) ^ 4 * ((z i) ^ 2 - 1) ^ 4 := by ext z; dsimp only [f]; ring
      rw [heq, ← him4, hmap, integral_const_mul, hgm4]; ring
  have hind_s : ∀ s : Finset (Fin n),
      let S : (Fin n → ℝ) → ℝ := fun z ↦ ∑ i ∈ s, f i z
      Integrable S γ_n ∧
      Integrable (fun z ↦ (S z) ^ 2) γ_n ∧
      Integrable (fun z ↦ (S z) ^ 3) γ_n ∧
      Integrable (fun z ↦ (S z) ^ 4) γ_n ∧
      ∫ z, S z ∂γ_n = 0 ∧
      ∫ z, (S z) ^ 2 ∂γ_n = 2 * ∑ i ∈ s, (lam i) ^ 2 ∧
      ∫ z, (S z) ^ 4 ∂γ_n = 3 * (2 * ∑ i ∈ s, (lam i) ^ 2) ^ 2 + 48 * ∑ i ∈ s, (lam i) ^ 4 := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp
    | cons a t ha ih =>
      obtain ⟨ht1, ht2, ht3, ht4, htm1, htm2, htm4⟩ := ih
      obtain ⟨ha1, ha2, ha3, ha4, ham1, ham2, ham4⟩ := hf_coord a
      have hdisj : Disjoint ({a} : Finset (Fin n)) t := Finset.disjoint_singleton_left.mpr ha
      have hind_ft := hf_indep.indepFun_finset ({a} : Finset (Fin n)) t hdisj hf_meas
      let φ : (↑({a} : Finset (Fin n)) → ℝ) → ℝ := fun g ↦ g ⟨a, Finset.mem_singleton_self a⟩
      let ψ : (↑t → ℝ) → ℝ := fun g ↦ ∑ i : ↑t, g i
      have hφ_m : Measurable φ := measurable_pi_apply _
      have hψ_m : Measurable ψ := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
      have hcomp1 : (φ ∘ fun z (i : ↑({a} : Finset (Fin n))) ↦ f i z) = f a := rfl
      have hcomp2 : (ψ ∘ fun z (i : ↑t) ↦ f i z) = fun z ↦ ∑ i ∈ t, f i z :=
        funext fun z ↦ Finset.sum_coe_sort t (fun i ↦ f i z)
      have hind_comp : IndepFun (f a) (fun z ↦ ∑ i ∈ t, f i z) γ_n :=
        hcomp1 ▸ hcomp2 ▸ hind_ft.comp hφ_m hψ_m
      have ht_m : Measurable (fun z ↦ ∑ i ∈ t, f i z) :=
        Finset.measurable_sum t fun i _ ↦ hf_meas i
      obtain ⟨hc1, hc2, hc3, hc4, hcm1, hcm2, hcm4⟩ :=
        indep_centered_sum_moments hind_comp (hf_meas a) ht_m
          ha1 ha2 ha3 ha4 ht1 ht2 ht3 ht4 ham1 htm1
      dsimp only
      simp_rw [Finset.sum_cons]
      refine ⟨hc1, hc2, hc3, hc4, hcm1, ?_, ?_⟩
      · rw [hcm2, ham2, htm2]; ring
      · rw [hcm4, ham4, ham2, htm2, htm4]; ring
  obtain ⟨_, _, _, _, _, hm2, hm4⟩ := hind_s Finset.univ
  exact ⟨G, hG_ae, hG_mem, hm2, hm4⟩

private lemma fbmQuadVarNormalized_eq_diag_chaos_in_law {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} (hH0 : 0 < H) {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFractionalBrownianMotion H B P) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (lam : Fin n → ℝ),
      (∀ i, 0 ≤ lam i) ∧
      2 * ∑ i : Fin n, (lam i) ^ 2 = 1 ∧
      ∑ i : Fin n, (lam i) ^ 4 =
        fbmTraceQuadPow4 H n / (Var[fbmQuadVarCentered B H n; P]) ^ 2 ∧
      HasLaw (fbmQuadVarNormalized B H n P)
        ((Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).map
          (fun z : Fin n → ℝ ↦ ∑ i : Fin n, lam i * ((z i) ^ 2 - 1))) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hn1 : 1 ≤ n := by omega
  have hX := isStationaryCenteredGaussianSeq_fbmScaledIncrement hB hH0.ne' hn1
  let X : ℕ → Ω → ℝ := fun k ω ↦ (n : ℝ) ^ H *
    (B (((k : ℝ≥0) + 1) / (n : ℝ≥0)) ω - B ((k : ℝ≥0) / (n : ℝ≥0)) ω)
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j))
  have hR_herm : R.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, R]
    rw [← Int.natAbs_neg ((j : ℤ) - i), neg_sub]
  have hR_quad : ∀ v : Fin n → ℝ,
      ∫ ω, (∑ i : Fin n, v i * X i ω) ^ 2 ∂P = v ⬝ᵥ R *ᵥ v := fun v ↦ by
    have hexp : (fun ω ↦ (∑ i : Fin n, v i * X i ω) ^ 2) =
        fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, (v i * v j) * (X i ω * X j ω) := by
      ext ω
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hint_ij : ∀ i j : Fin n, Integrable (fun ω ↦ X i ω * X j ω) P := fun i j ↦ by
      dsimp only [X]
      exact (hX.hasGaussianLaw_eval i).memLp_two.integrable_mul
        (hX.hasGaussianLaw_eval j).memLp_two
    rw [hexp, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint_ij i j).const_mul _]
    simp_rw [integral_finsetSum _ fun j _ ↦ (hint_ij _ j).const_mul _, integral_const_mul]
    have hij_cov : ∀ i j : Fin n,
        ∫ ω, X i ω * X j ω ∂P = fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j)) :=
      fun i j ↦ hX.integral_mul_eq i j
    simp_rw [hij_cov]
    simp only [dotProduct, mulVec, Matrix.of_apply, R]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hR_psd : R.PosSemidef := by
    refine ⟨hR_herm, fun x ↦ ?_⟩
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * R i j * xj) =
        (fun i ↦ x i) ⬝ᵥ R *ᵥ (fun i ↦ x i) := by
      rw [Finsupp.sum_fintype _ _ fun _ ↦ by simp]
      simp only [dotProduct, mulVec, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ fun _ ↦ by simp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum, ← hR_quad]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  let d : Fin n → ℝ := hR_herm.eigenvalues
  have hd_nn : ∀ i : Fin n, 0 ≤ d i := hR_psd.eigenvalues_nonneg
  have htrace_pow : ∀ k : ℕ, (R ^ k).trace = ∑ i : Fin n, (d i) ^ k := fun k ↦ by
    conv_lhs => rw [hR_herm.spectral_theorem, ← map_pow, Matrix.diagonal_pow,
      Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      one_mul, Matrix.trace_diagonal]
    simp [d]
  have hd_sum1 : ∑ i : Fin n, d i = n := by
    have h1 := (htrace_pow 1).symm
    simp only [pow_one] at h1
    rw [h1, Matrix.trace]
    have hdiag : ∀ i : Fin n, R.diag i = 1 := fun i ↦ by
      rw [Matrix.diag_apply]
      dsimp only [R]
      rw [Matrix.of_apply, sub_self, Int.natAbs_zero, fbmIncrementCorr_zero hH0.ne']
    simp_rw [hdiag]
    simp
  have hd_sum2 : 2 * ∑ i : Fin n, (d i) ^ 2 = Var[fbmQuadVarCentered B H n; P] := by
    have h2 := htrace_pow 2
    have htr2 : (R ^ 2).trace = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j))) ^ 2 := by
      rw [sq, Matrix.trace, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsym : R j i = R i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hR_herm.eq i) j
      rw [hsym, ← sq]
      rfl
    rw [variance_fbmQuadVarCentered_eq_hermitePartialSumVar hB hH0.ne' hn1,
      hermitePartialSumVar_apply, Nat.factorial_two, Nat.cast_ofNat, ← htr2, h2]
  have hd_sum4 : ∑ i : Fin n, (d i) ^ 4 = fbmTraceQuadPow4 H n := by
    have h4 := htrace_pow 4
    have htr4 : (R ^ 4).trace = fbmTraceQuadPow4 H n := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq, Matrix.trace,
        fbmTraceQuadPow4_eq_sum_sq, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hh2_mat : (R * R).IsHermitian := by
        rw [← sq]; exact hR_herm.pow 2
      have hsym2 : (R * R) k i = (R * R) i k := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hh2_mat.eq i) k
      rw [hsym2, ← sq, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
      rfl
    rw [← h4, htr4]
  let σ : ℝ := fbmQuadVarStdDev B H n P
  have hσ_pos : 0 < σ := fbmQuadVarStdDev_pos hB hH0.ne' hn1
  have hσ_sq : σ ^ 2 = Var[fbmQuadVarCentered B H n; P] := fbmQuadVarStdDev_sq B H n P
  let lam : Fin n → ℝ := fun i ↦ d i / σ
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i ↦ div_nonneg (hd_nn i) hσ_pos.le
  have hlam_sum2 : 2 * ∑ i : Fin n, (lam i) ^ 2 = 1 := by
    simp_rw [lam, div_pow, ← Finset.sum_div]
    rw [← mul_div_assoc, hd_sum2, hσ_sq, div_self (hσ_sq ▸ pow_pos hσ_pos 2).ne']
  have hlam_sum4 : ∑ i : Fin n, (lam i) ^ 4 =
      fbmTraceQuadPow4 H n / (Var[fbmQuadVarCentered B H n; P]) ^ 2 := by
    simp_rw [lam, div_pow, ← Finset.sum_div]
    rw [hd_sum4, show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ_sq]
  let D_sqrt : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (d i))
  let U_u := hR_herm.eigenvectorUnitary
  let U : Matrix (Fin n) (Fin n) ℝ := U_u
  let A : Matrix (Fin n) (Fin n) ℝ := U * D_sqrt
  have hD_tr : D_sqrtᵀ = D_sqrt := Matrix.diagonal_transpose _
  have hD_sq : D_sqrt * D_sqrt = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hd_nn i)
  have hU_star : star U = Uᵀ := by ext i j; rfl
  have hAAt : A * Aᵀ = R := by
    dsimp only [A]
    rw [Matrix.transpose_mul, hD_tr, ← Matrix.mul_assoc, Matrix.mul_assoc U D_sqrt D_sqrt,
      hD_sq, ← hU_star]
    simpa [U, U_u, Unitary.conjStarAlgAut_apply] using hR_herm.spectral_theorem.symm
  have hAtA : Aᵀ * A = Matrix.diagonal d := by
    dsimp only [A]
    rw [Matrix.transpose_mul, hD_tr, ← Matrix.mul_assoc, Matrix.mul_assoc D_sqrt Uᵀ U]
    have hUtU : Uᵀ * U = 1 := by
      rw [← hU_star]
      exact Unitary.coe_star_mul_self U_u
    rw [hUtU, Matrix.mul_one, hD_sq]
  let γ_n := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ X i ω)
  let L : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun z ↦ WithLp.toLp 2 (A *ᵥ z)
  have hY_aemeas : AEMeasurable Y P := by
    have hg : HasGaussianLaw (fun ω (i : Fin n) ↦ X i ω) P := hX.hasGaussianLaw_fin Fin.val
    exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp_aemeasurable hg.aemeasurable
  have hL_meas : Measurable L := by
    have hm : Measurable (fun z : Fin n → ℝ ↦ A *ᵥ z) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      change Measurable fun z : Fin n → ℝ ↦ ∑ j : Fin n, A i j * z j
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (measurable_pi_apply j)
    exact (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp hm
  have hmap_eq : P.map Y = γ_n.map L := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_apply, integral_map hY_aemeas (by fun_prop),
      charFun_apply, integral_map hL_meas.aemeasurable (by fun_prop)]
    let S_Y : Ω → ℝ := fun ω ↦ ∑ i : Fin n, t.ofLp i * X i ω
    have hS_gauss : HasGaussianLaw S_Y P := by
      let CL : (Fin n → ℝ) →L[ℝ] ℝ := ∑ i : Fin n, t.ofLp i • ContinuousLinearMap.proj i
      convert (hX.hasGaussianLaw_fin Fin.val).map CL using 1
      ext ω
      simp only [Function.comp_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, CL, S_Y, X]
    have hS_mean : ∫ ω, S_Y ω ∂P = 0 := by
      change ∫ ω, (∑ i : Fin n, t.ofLp i * X i ω) ∂P = 0
      rw [integral_finsetSum _ fun i _ ↦ by
        dsimp only [X]
        exact ((hX.hasGaussianLaw_eval i).memLp_two.integrable one_le_two).const_mul _]
      have hmean_i : ∀ i : Fin n, ∫ ω, X i ω ∂P = 0 := fun i ↦ hX.integral_eq_zero i
      simp_rw [integral_const_mul, hmean_i, mul_zero, Finset.sum_const_zero]
    have hS_var : Var[S_Y; P] = t.ofLp ⬝ᵥ R *ᵥ t.ofLp := by
      rw [variance_of_integral_eq_zero hS_gauss.aemeasurable hS_mean]
      exact hR_quad t.ofLp
    have hquad_nn : 0 ≤ t.ofLp ⬝ᵥ R *ᵥ t.ofLp := hS_var ▸ variance_nonneg S_Y P
    have hlhs : ∫ ω, Complex.exp (↑⟪Y ω, t⟫ * Complex.I) ∂P =
        Complex.exp (-(↑(t.ofLp ⬝ᵥ R *ᵥ t.ofLp) / 2)) := by
      have hinner_Y : ∀ ω, ⟪Y ω, t⟫ = S_Y ω := fun ω ↦ by
        simp [Y, S_Y, PiLp.inner_apply, mul_comm]
      simp_rw [hinner_Y]
      have hcf := charFun_gaussianReal (μ := 0) (v := (Var[S_Y; P]).toNNReal) 1
      have hlaw_S : P.map S_Y = gaussianReal 0 (Var[S_Y; P]).toNNReal := by
        simpa [hS_mean] using hS_gauss.map_eq_gaussianReal
      rw [← show charFun (P.map S_Y) (1 : ℝ) = ∫ ω, Complex.exp (↑(S_Y ω) * Complex.I) ∂P by
        rw [charFun_apply_real, integral_map hS_gauss.aemeasurable (by fun_prop)]
        simp, hlaw_S, hcf]
      simp [hS_var, max_eq_left hquad_nn]
    have hrhs : ∫ z : Fin n → ℝ, Complex.exp (↑⟪L z, t⟫ * Complex.I) ∂γ_n =
        Complex.exp (-(↑(t.ofLp ⬝ᵥ R *ᵥ t.ofLp) / 2)) := by
      let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Aᵀ *ᵥ t.ofLp)
      have hinner_L : ∀ z : Fin n → ℝ, ⟪L z, t⟫ = ⟪WithLp.toLp 2 z, u⟫ := fun z ↦ by
        simp only [L, u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec, dotProduct,
          Matrix.transpose_apply]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [hinner_L]
      have hcf_std := charFun_stdGaussian u
      rw [← map_pi_eq_stdGaussian, charFun_apply,
        integral_map (by fun_prop) (by fun_prop)] at hcf_std
      rw [hcf_std]
      have hu_norm : ‖u‖ ^ 2 = t.ofLp ⬝ᵥ R *ᵥ t.ofLp := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc (∑ k : Fin n, (u.ofLp k) ^ 2)
            = ∑ k : Fin n, (∑ i : Fin n, A i k * t.ofLp i) *
                (∑ j : Fin n, A j k * t.ofLp j) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [u, mulVec, dotProduct, sq]
          _ = ∑ i : Fin n, t.ofLp i * ∑ j : Fin n, (∑ k : Fin n, A i k * A j k) * t.ofLp j := by
              simp_rw [Finset.sum_mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = t.ofLp ⬝ᵥ R *ᵥ t.ofLp := by
              simp only [dotProduct, mulVec]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hij := congrFun (congrFun hAAt i) j
              rw [Matrix.mul_apply] at hij
              simp only [Matrix.transpose_apply] at hij
              rw [hij]
      rw [← Complex.ofReal_pow, hu_norm]
      congr 1; ring
    exact hlhs.trans hrhs.symm
  let g_fn : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ (∑ i : Fin n, ((v.ofLp i) ^ 2 - 1)) / σ
  have hg_meas : Measurable g_fn := by
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div measurable_const
    exact (((measurable_pi_apply i).comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable).pow_const 2).sub measurable_const
  have hgY : g_fn ∘ Y = fbmQuadVarNormalized B H n P := by
    ext ω
    dsimp only [Function.comp_apply, g_fn, Y, σ]
    rw [fbmQuadVarNormalized_apply, fbmQuadVarCentered_eq_sum_hermite,
      ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hh2 : ∀ x : ℝ, Polynomial.aeval x (Polynomial.hermite 2) = x ^ 2 - 1 := fun x ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.hermite_succ, Polynomial.hermite_one,
        Polynomial.derivative_X]
      simp; ring
    rw [hh2]
  have hgL : g_fn ∘ L = fun z : Fin n → ℝ ↦ ∑ i : Fin n, lam i * ((z i) ^ 2 - 1) := by
    ext z
    dsimp only [Function.comp_apply, g_fn, L, lam]
    have hquad_z : ∑ i : Fin n, ((A *ᵥ z) i) ^ 2 = ∑ i : Fin n, d i * (z i) ^ 2 := by
      calc ∑ k : Fin n, ((A *ᵥ z) k) ^ 2
          = ∑ k : Fin n, (∑ i : Fin n, A k i * z i) * (∑ j : Fin n, A k j * z j) := by
            refine Finset.sum_congr rfl fun k _ ↦ by simp [mulVec, dotProduct, sq]
        _ = ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, A k i * A k j) * z i * z j := by
            simp_rw [Finset.sum_mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ i : Fin n, d i * (z i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hrow : ∀ j : Fin n, ∑ k : Fin n, A k i * A k j = if i = j then d i else 0 :=
              fun j ↦ by
                have hij := congrFun (congrFun hAtA i) j
                simpa [Matrix.mul_apply, Matrix.diagonal] using hij
            simp_rw [hrow]
            rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
            simp [sq]; ring
    rw [Finset.sum_sub_distrib, hquad_z, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← hd_sum1, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine ⟨lam, hlam_nn, hlam_sum2, hlam_sum4, ?_⟩
  refine ⟨aemeasurable_fbmQuadVarNormalized hB n, ?_⟩
  rw [← hgY, ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hY_aemeas, hmap_eq,
    Measure.map_map hg_meas hL_meas, hgL]

/-! ### Uniform Bound `(5.1)`, Concentration `(5.3)`, and Theorem 5.1 -/

private lemma fbmQuadVarNormalized_chaos_rep {H : ℝ} (hH0 : 0 < H)
    {Ω : Type u} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFractionalBrownianMotion H B P) {n : ℕ} (hn : 2 ≤ n) :
    let γ_n := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
    ∃ (lam : Fin n → ℝ) (G : Lp ℝ 2 γ_n),
      (∀ i, 0 ≤ lam i) ∧
      (2 * ∑ i : Fin n, (lam i) ^ 2 = 1) ∧
      (∑ i : Fin n, (lam i) ^ 4 =
        fbmTraceQuadPow4 H n / (Var[fbmQuadVarCentered B H n; P]) ^ 2) ∧
      (⇑G =ᵐ[γ_n] fun z' ↦ ∑ i : Fin n, lam i * ((z' i) ^ 2 - 1)) ∧
      G ∈ isonormalWienerChaos (piGaussianLinearObservable (Fin n)) γ_n 2 ∧
      (∫ z', (G z') ^ 2 ∂γ_n = 1) ∧
      (∫ z', (G z') ^ 4 ∂γ_n - 3 =
        48 * (fbmTraceQuadPow4 H n / (Var[fbmQuadVarCentered B H n; P]) ^ 2)) ∧
      (∀ z : ℝ, P.real {ω | fbmQuadVarNormalized B H n P ω ≤ z} =
        γ_n.real {z' | G z' ≤ z}) := by
  obtain ⟨lam, hlam_nn, hsum2, hsum4, hlaw⟩ :=
    fbmQuadVarNormalized_eq_diag_chaos_in_law hH0 hB hn
  obtain ⟨G, hG_ae, hG_mem, hm2, hm4⟩ := diag_quad_chaos_moments_and_membership lam
  let γ_n := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  have hG_var : ∫ z', (G z') ^ 2 ∂γ_n = 1 :=
    (integral_congr_ae (hG_ae.mono fun z' hz' ↦ by dsimp only; rw [hz'])).trans (hm2.trans hsum2)
  have hG_m4 : ∫ z', (G z') ^ 4 ∂γ_n - 3 =
      48 * (fbmTraceQuadPow4 H n / (Var[fbmQuadVarCentered B H n; P]) ^ 2) := by
    have heq4 : ∫ z', (G z') ^ 4 ∂γ_n =
        ∫ z', (∑ i : Fin n, lam i * ((z' i) ^ 2 - 1)) ^ 4 ∂γ_n :=
      integral_congr_ae (hG_ae.mono fun z' hz' ↦ by dsimp only; rw [hz'])
    rw [heq4, hm4, hsum2, hsum4]; ring
  have hprob_eq : ∀ z : ℝ, P.real {ω | fbmQuadVarNormalized B H n P ω ≤ z} =
      γ_n.real {z' | G z' ≤ z} := fun z ↦ by
    have hmeas_fn : Measurable (fun z' : Fin n → ℝ ↦ ∑ i : Fin n, lam i * ((z' i) ^ 2 - 1)) :=
      Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul (((measurable_pi_apply i).pow_const 2).sub measurable_const)
    have h1 : P.real {ω | fbmQuadVarNormalized B H n P ω ≤ z} =
        γ_n.real {z' | ∑ i : Fin n, lam i * ((z' i) ^ 2 - 1) ≤ z} := by
      rw [measureReal_def, show {ω | fbmQuadVarNormalized B H n P ω ≤ z} =
          fbmQuadVarNormalized B H n P ⁻¹' Set.Iic z from rfl,
        ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic, hlaw.map_eq,
        Measure.map_apply hmeas_fn measurableSet_Iic, measureReal_def]
      rfl
    rw [h1]
    exact measureReal_congr (hG_ae.symm.mono fun z' hz' ↦ by simp [hz'])
  exact ⟨lam, G, hlam_nn, hsum2, hsum4, hG_ae, hG_mem, hG_var, hG_m4, hprob_eq⟩

/-- **Uniform Four-Regime Kolmogorov Bound (`main.tex:845-854`)**:
for every `0 < H ≤ 3 / 4`, there exists `c_H > 0` such that for every fractional Brownian motion
`(B, P)` with Hurst parameter `H`, every `n ≥ 2`, and every `z : ℝ`,
`|P.real {ω | fbmQuadVarNormalized B H n P ω ≤ z} - Φ(z)| ≤ fbmQuadVarRate c_H H n`. -/
theorem fbm_quad_var_uniform_bound {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 3 / 4) :
    ∃ c_H > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFractionalBrownianMotion H B P → ∀ {n : ℕ}, 2 ≤ n → ∀ z : ℝ,
        |P.real {ω | fbmQuadVarNormalized B H n P ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
          fbmQuadVarRate c_H H n := by
  obtain ⟨c_H, hc_H, hrate⟩ := exists_fbmTraceQuadPow4_div_variance_le_fbmQuadVarRate.{u} hH0 hH1
  refine ⟨c_H, hc_H, ?_⟩
  intro Ω _ B P hB n hn z
  obtain ⟨_, G, _, _, _, _, hG_mem, hG_var, hG_m4, hprob_eq⟩ :=
    fbmQuadVarNormalized_chaos_rep hH0 hB hn
  let γ_n := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let hW := isIsonormalProcess_pi_gaussianReal (Fin n)
  have hkol := fourth_moment_kolmogorov hW (by norm_num : 1 ≤ 2) hG_mem hG_var z
  have htr_nn : 0 ≤ 8 * fbmTraceQuadPow4 H n :=
    mul_nonneg (by norm_num) (fbmTraceQuadPow4_nonneg H n)
  rw [hprob_eq z]
  refine hkol.trans ?_
  change Real.sqrt ((((2 : ℕ) : ℝ) - 1) / (3 * ((2 : ℕ) : ℝ)) * (∫ z', (G z') ^ 4 ∂γ_n - 3)) ≤
    fbmQuadVarRate c_H H n
  rw [hG_m4, show (((2 : ℕ) : ℝ) - 1) / (3 * ((2 : ℕ) : ℝ)) *
      (48 * (fbmTraceQuadPow4 H n / (Var[fbmQuadVarCentered B H n; P]) ^ 2)) =
      (8 * fbmTraceQuadPow4 H n) / (Var[fbmQuadVarCentered B H n; P]) ^ 2 by push_cast; ring,
    Real.sqrt_div htr_nn, Real.sqrt_sq (variance_nonneg _ _)]
  exact hrate hB hn

/-- **Concentration Inequality `(5.3)` (`main.tex:869-871`, under standard Lean axioms)**:
for every `0 < H ≤ 3 / 4`, there exists `c_H > 0` such that with `A_n = fbmQuadVarRate c_H H n`,
every fractional Brownian motion `(B, P)` with Hurst parameter `H`, every `n ≥ 2`, and every
`u ≥ 0` satisfy
`P.real {ω | u ≤ |fbmQuadVarNormalized B H n P ω|} ≤
  2 * exp (-(1 / 4) * min (u ^ 2 / 2) (2 ^ (-9 / 4) * A_n ^ (-1 / 2) * u))`. -/
theorem fbm_quad_var_concentration {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 3 / 4) :
    ∃ c_H > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFractionalBrownianMotion H B P → ∀ {n : ℕ}, 2 ≤ n → ∀ {u : ℝ}, 0 ≤ u →
        let A_n := fbmQuadVarRate c_H H n
        P.real {ω | u ≤ |fbmQuadVarNormalized B H n P ω|} ≤
          2 * Real.exp (-(1 / 4) * min (u ^ 2 / 2)
            ((2 : ℝ) ^ (-(9 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * u)) := by
  obtain ⟨c_H, hc_H, hrate⟩ := exists_fbmTraceQuadPow4_div_variance_le_fbmQuadVarRate.{u} hH0 hH1
  refine ⟨c_H, hc_H, ?_⟩
  intro Ω _ B P hB n hn u hu
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨lam, hlam_nn, hsum2, hsum4, hlaw⟩ :=
    fbmQuadVarNormalized_eq_diag_chaos_in_law hH0 hB hn
  let A_n := fbmQuadVarRate c_H H n
  have hA_pos : 0 < A_n := fbmQuadVarRate_pos hc_H hH0 hH1 hn
  have htr_nn : 0 ≤ 8 * fbmTraceQuadPow4 H n :=
    mul_nonneg (by norm_num) (fbmTraceQuadPow4_nonneg H n)
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hvar_pos : 0 < Var[fbmQuadVarCentered B H n; P] :=
    hn_pos.trans_le (two_mul_le_variance_fbmQuadVarCentered hB hH0.ne' n)
  have h8 : 8 * ∑ i : Fin n, (lam i) ^ 4 ≤ A_n ^ 2 := by
    have hr := hrate hB hn
    have hsq := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hvar_pos.le) hr 2
    rw [div_pow, Real.sq_sqrt htr_nn] at hsq
    rw [hsum4, ← mul_div_assoc]
    exact hsq
  have hmeas_set : MeasurableSet {x : ℝ | u ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hmeas_fn : Measurable (fun z' : Fin n → ℝ ↦ ∑ i : Fin n, lam i * ((z' i) ^ 2 - 1)) :=
    Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (((measurable_pi_apply i).pow_const 2).sub measurable_const)
  have hprob_eq : P.real {ω | u ≤ |fbmQuadVarNormalized B H n P ω|} =
      (Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)).real
        {z' : Fin n → ℝ | u ≤ |∑ i : Fin n, lam i * ((z' i) ^ 2 - 1)|} := by
    rw [measureReal_def, show {ω | u ≤ |fbmQuadVarNormalized B H n P ω|} =
        fbmQuadVarNormalized B H n P ⁻¹' {x : ℝ | u ≤ |x|} from rfl,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmeas_set, hlaw.map_eq,
      Measure.map_apply hmeas_fn hmeas_set, measureReal_def]
    rfl
  rw [hprob_eq]
  exact diag_quad_chaos_tail_le lam hlam_nn hsum2 hA_pos h8 hu

/-- **Theorem 5.1 (`main.tex:874-882`, Sharp Two-Sided `|z|` Non-Uniform Berry–Esseen Bound for
Discretized Quadratic Variation of Fractional Brownian Motion)**:
for every `0 < H ≤ 3 / 4`, there exist `c_H > 0` and `c > 0` (`c = 2`) such that with
`A_n = fbmQuadVarRate c_H H n`, every fractional Brownian motion `(B, P)` with Hurst parameter `H`,
every `n ≥ 2`, and every `z : ℝ` satisfy
`|P(F_n ≤ z) - Φ(z)| ≤
  (√2 * exp (-(1 / 8) * min (z ^ 2 / 8) (2 ^ (-13 / 4) * A_n ^ (-1 / 2) * |z|)) +
    c * exp (-z ^ 2 / 4)) * A_n`. -/
theorem theorem_5_1 {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 3 / 4) :
    ∃ (c_H c : ℝ), 0 < c_H ∧ 0 < c ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
        IsFractionalBrownianMotion H B P → ∀ {n : ℕ}, 2 ≤ n → ∀ z : ℝ,
          let A_n := fbmQuadVarRate c_H H n
          |P.real {ω | fbmQuadVarNormalized B H n P ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
            (Real.sqrt 2 * Real.exp (-(1 / 8) * min (z ^ 2 / 8)
                ((2 : ℝ) ^ (-(13 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * |z|)) +
              c * Real.exp (-z ^ 2 / 4)) * A_n := by
  obtain ⟨c_H, hc_H, hrate⟩ := exists_fbmTraceQuadPow4_div_variance_le_fbmQuadVarRate.{u} hH0 hH1
  refine ⟨c_H, 2, hc_H, two_pos, ?_⟩
  intro Ω _ B P hB n hn z
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨lam, G, hlam_nn, hsum2, hsum4, hG_ae, hG_mem, hG_var, hG_m4, hprob_eq⟩ :=
    fbmQuadVarNormalized_chaos_rep hH0 hB hn
  let γ_n := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let hW := isIsonormalProcess_pi_gaussianReal (Fin n)
  let A_n := fbmQuadVarRate c_H H n
  have hA_pos : 0 < A_n := fbmQuadVarRate_pos hc_H hH0 hH1 hn
  have htr_nn : 0 ≤ 8 * fbmTraceQuadPow4 H n :=
    mul_nonneg (by norm_num) (fbmTraceQuadPow4_nonneg H n)
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hvar_pos : 0 < Var[fbmQuadVarCentered B H n; P] :=
    hn_pos.trans_le (two_mul_le_variance_fbmQuadVarCentered hB hH0.ne' n)
  obtain ⟨_, hW2, hstein_bd⟩ := fourthMoment_steinWeight_variance_le hW (by norm_num : 1 ≤ 2)
    hG_mem hG_var
  have hSob := hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hG_mem
  have hmean := hW.integral_eq_zero_of_mem_isonormalWienerChaos (by norm_num : 1 ≤ 2) hG_mem
  have h8 : 8 * ∑ i : Fin n, (lam i) ^ 4 ≤ A_n ^ 2 := by
    have hr := hrate hB hn
    have hsq := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hvar_pos.le) hr 2
    rw [div_pow, Real.sq_sqrt htr_nn] at hsq
    rw [hsum4, ← mul_div_assoc]
    exact hsq
  have htail_G : γ_n.real {z' | |z| / 2 ≤ |G z'|} ≤
      2 * Real.exp (-(1 / 4) * min ((|z| / 2) ^ 2 / 2)
        ((2 : ℝ) ^ (-(9 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * (|z| / 2))) := by
    have heq : γ_n.real {z' | |z| / 2 ≤ |G z'|} =
        γ_n.real {z' | |z| / 2 ≤ |∑ i : Fin n, lam i * ((z' i) ^ 2 - 1)|} :=
      measureReal_congr (hG_ae.mono fun z' hz' ↦ by simp [hz'])
    rw [heq]
    exact diag_quad_chaos_tail_le lam hlam_nn hsum2 hA_pos h8 (by positivity)
  have hnu := remark_2_3_two_sided hW hSob hmean hW2 z htail_G
  have hstein_A : Real.sqrt (∫ z', (1 - isonormalSteinWeight hW G z') ^ 2 ∂γ_n) ≤ A_n := by
    refine (Real.sqrt_le_sqrt hstein_bd).trans ?_
    change Real.sqrt ((((2 : ℕ) : ℝ) - 1) / (3 * ((2 : ℕ) : ℝ)) * (∫ z', (G z') ^ 4 ∂γ_n - 3)) ≤
      A_n
    rw [hG_m4, show (((2 : ℕ) : ℝ) - 1) / (3 * ((2 : ℕ) : ℝ)) *
        (48 * (fbmTraceQuadPow4 H n / (Var[fbmQuadVarCentered B H n; P]) ^ 2)) =
        (8 * fbmTraceQuadPow4 H n) / (Var[fbmQuadVarCentered B H n; P]) ^ 2 by push_cast; ring,
      Real.sqrt_div htr_nn, Real.sqrt_sq (variance_nonneg _ _)]
    exact hrate hB hn
  have hmin_eq : min ((|z| / 2) ^ 2 / 2)
      ((2 : ℝ) ^ (-(9 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * (|z| / 2)) =
      min (z ^ 2 / 8) ((2 : ℝ) ^ (-(13 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * |z|) := by
    have h1 : (|z| / 2) ^ 2 / 2 = z ^ 2 / 8 := by rw [div_pow, sq_abs]; ring
    have h2 : (2 : ℝ) ^ (-(9 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * (|z| / 2) =
        (2 : ℝ) ^ (-(13 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * |z| := by
      have h2pow : (2 : ℝ) ^ (-(9 / 4 : ℝ)) / 2 = (2 : ℝ) ^ (-(13 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
          ← Real.rpow_add two_pos]
        congr 1; ring
      calc (2 : ℝ) ^ (-(9 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * (|z| / 2)
          = ((2 : ℝ) ^ (-(9 / 4 : ℝ)) / 2) * A_n ^ (-(1 / 2 : ℝ)) * |z| := by ring
        _ = (2 : ℝ) ^ (-(13 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * |z| := by rw [h2pow]
    rw [h1, h2]
  have hsqrt_exp : ∀ x : ℝ, Real.sqrt (2 * Real.exp (-(1 / 4) * x)) =
      Real.sqrt 2 * Real.exp (-(1 / 8) * x) := fun x ↦ by
    rw [Real.sqrt_mul zero_le_two, show -(1 / 4 : ℝ) * x = ((2 : ℕ) : ℝ) * (-(1 / 8) * x) by
      push_cast; ring, Real.exp_nat_mul, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hprob_eq z]
  refine hnu.trans ?_
  rw [hmin_eq, hsqrt_exp, add_comm (2 * Real.exp (-z ^ 2 / 4))]
  exact mul_le_mul_of_nonneg_left hstein_A (by positivity)

/-- **Literal `z` Form of Theorem 5.1 (`main.tex:880`)**:
implies the literal printed inequality of `main.tex:880` (with `z` in place of `|z|`) for all
`z : ℝ`, coinciding identically with `theorem_5_1` for `z ≥ 0`. -/
theorem theorem_5_1_literal_z {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 3 / 4) :
    ∃ (c_H c : ℝ), 0 < c_H ∧ 0 < c ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
        IsFractionalBrownianMotion H B P → ∀ {n : ℕ}, 2 ≤ n → ∀ z : ℝ,
          let A_n := fbmQuadVarRate c_H H n
          |P.real {ω | fbmQuadVarNormalized B H n P ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
            (Real.sqrt 2 * Real.exp (-(1 / 8) * min (z ^ 2 / 8)
                ((2 : ℝ) ^ (-(13 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * z)) +
              c * Real.exp (-z ^ 2 / 4)) * A_n := by
  obtain ⟨c_H, c, hc_H, hc, hthm⟩ := theorem_5_1.{u} hH0 hH1
  refine ⟨c_H, c, hc_H, hc, ?_⟩
  intro Ω _ B P hB n hn z
  refine (hthm hB hn z).trans ?_
  let A_n := fbmQuadVarRate c_H H n
  have hA_nn : 0 ≤ A_n := fbmQuadVarRate_nonneg hc_H.le H n
  have hz_le : (2 : ℝ) ^ (-(13 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * z ≤
      (2 : ℝ) ^ (-(13 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * |z| :=
    mul_le_mul_of_nonneg_left (le_abs_self z) (by positivity)
  have hmin_le : min (z ^ 2 / 8) ((2 : ℝ) ^ (-(13 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * z) ≤
      min (z ^ 2 / 8) ((2 : ℝ) ^ (-(13 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * |z|) :=
    min_le_min_left _ hz_le
  have hexp_le : Real.exp (-(1 / 8) * min (z ^ 2 / 8)
        ((2 : ℝ) ^ (-(13 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * |z|)) ≤
      Real.exp (-(1 / 8) * min (z ^ 2 / 8)
        ((2 : ℝ) ^ (-(13 / 4 : ℝ)) * A_n ^ (-(1 / 2 : ℝ)) * z)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg 2)) _) hA_nn

/-- **Polynomial `(1 + |z|)⁻³` Corollary for Fractional Brownian Quadratic Variation**:
direct specialization of Theorem 2.2 (`q = 2`) giving `(C / (1 + |z|) ^ 3) * fbmQuadVarRate c_H H n`
across `0 < H ≤ 3 / 4` and `2 ≤ n`. -/
theorem theorem_5_1_polynomial {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 3 / 4) :
    ∃ (c_H C : ℝ), 0 < c_H ∧ 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
        IsFractionalBrownianMotion H B P → ∀ {n : ℕ}, 2 ≤ n → ∀ z : ℝ,
          |P.real {ω | fbmQuadVarNormalized B H n P ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
            (C / (1 + |z|) ^ 3) * fbmQuadVarRate c_H H n := by
  obtain ⟨c_H, hc_H, hrate⟩ := exists_fbmTraceQuadPow4_div_variance_le_fbmQuadVarRate.{u} hH0 hH1
  let C : ℝ := steinIndicatorDerivMomentConst 3 ((5 : ℝ) ^ (3 * 2)) + 1
  have hC_pos : 0 < C := by
    have := steinIndicatorDerivMomentConst_nonneg 3 ((5 : ℝ) ^ (3 * 2))
    dsimp only [C]; linarith
  refine ⟨c_H, C, hc_H, hC_pos, ?_⟩
  intro Ω _ B P hB n hn z
  obtain ⟨_, G, _, _, _, _, hG_mem, hG_var, hG_m4, hprob_eq⟩ :=
    fbmQuadVarNormalized_chaos_rep hH0 hB hn
  let γ_n := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
  let hW := isIsonormalProcess_pi_gaussianReal (Fin n)
  have htr_nn : 0 ≤ 8 * fbmTraceQuadPow4 H n :=
    mul_nonneg (by norm_num) (fbmTraceQuadPow4_nonneg H n)
  have hpoly := theorem_2_2_wiener_chaos hW (by norm_num : 1 ≤ 2) hG_mem hG_var z
  have hstein_A : Real.sqrt (((2 : ℝ) - 1) / (3 * (2 : ℝ)) * (∫ z', (G z') ^ 4 ∂γ_n - 3)) ≤
      fbmQuadVarRate c_H H n := by
    rw [hG_m4, show ((2 : ℝ) - 1) / (3 * (2 : ℝ)) *
        (48 * (fbmTraceQuadPow4 H n / (Var[fbmQuadVarCentered B H n; P]) ^ 2)) =
        (8 * fbmTraceQuadPow4 H n) / (Var[fbmQuadVarCentered B H n; P]) ^ 2 by ring,
      Real.sqrt_div htr_nn, Real.sqrt_sq (variance_nonneg _ _)]
    exact hrate hB hn
  have hC_le : steinIndicatorDerivMomentConst 3 ((5 : ℝ) ^ (3 * 2)) / (1 + |z|) ^ 3 ≤
      C / (1 + |z|) ^ 3 :=
    div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)
  rw [hprob_eq z]
  exact hpoly.trans (mul_le_mul hC_le hstein_A (Real.sqrt_nonneg _) (by positivity))

/-- **Non-Vacuity Witness for Theorem 5.1**:
exhibits a continuous fractional Brownian motion on `ℝ≥0 → ℝ` at `H = 1 / 2` (`0 < 1 / 2 ≤ 3 / 4`)
with normalized quadratic variation at `n = 2` having zero mean, unit variance, and strictly
positive Berry–Esseen rate `fbmQuadVarRate 1 (1 / 2) 2 > 0`. -/
theorem exists_theorem_5_1_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω),
      IsFractionalBrownianMotion (1 / 2) B P ∧
      ∫ ω, fbmQuadVarNormalized B (1 / 2) 2 P ω ∂P = 0 ∧
      Var[fbmQuadVarNormalized B (1 / 2) 2 P; P] = 1 ∧
      0 < fbmQuadVarRate 1 (1 / 2) 2 := by
  obtain ⟨Ω, _, mΩ, P, _, B, hB, _, hm, hv, hr⟩ := exists_nontrivial_fbmQuadVarNormalized
  exact ⟨Ω, mΩ, B, P, hB, hm, hv, hr⟩

end Papers.arxiv_2409_09439

end

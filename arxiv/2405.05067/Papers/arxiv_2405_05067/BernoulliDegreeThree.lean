module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Aljoscha Hübner, Olof Rubin,
   "Computing Chebyshev polynomials using the complex Remez algorithm", arXiv:2405.05067 (v1),
   https://arxiv.org/abs/2405.05067, DOI: https://doi.org/10.1080/10586458.2025.2514710.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05067.Defs
public import Papers.arxiv_2405_05067.FaberPolynomials
public import Papers.arxiv_2405_05067.LemniscatesAndWidom

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Explicit Degree-3 Chebyshev Polynomial on Bernoulli Lemniscates (`arXiv:2405.05067v1`)

Formalizes the explicit degree-3 formula `\eqref{eq:cheb_lemniscate_deg_three}` and its
asymptotic convergence to `F_3^L` as `r → ∞` (`§3.2.1`, lines 553–558) from Hübner and Rubin,
*Computing Chebyshev polynomials using the complex Remez algorithm* (`arXiv:2405.05067v1`),
under standard Lean axioms:

1. `bernoulliDegreeThreeRoot` and `bernoulliDegreeThreeRoot_def`.
2. `chebyshevPoly_bernoulliLemniscate_three`: for `r ≥ 1`,
   `T_3^{L^r}(z) = z * (z^2 - (4 - r^4 + √(1 + 7 r^4 + r^8)) / 5)`.
3. `tendsto_chebyshevPoly_bernoulliLemniscate_three_coeffNorm` and
   `tendsto_chebyshevPoly_bernoulliLemniscate_three_uniform`: `T_3^{L^r} → F_3^L` as `r → ∞`.
-/

public section

namespace Papers.arxiv_2405_05067

open Bornology Filter Metric Set Topology
open scoped Polynomial Real

/-- Explicit root coefficient `a_*(r) = (4 - r^4 + √(1 + 7 r^4 + r^8)) / 5` for `T_3^{L^r}`
(`\eqref{eq:cheb_lemniscate_deg_three}`, line 553). -/
noncomputable def bernoulliDegreeThreeRoot (r : ℝ) : ℝ :=
  (4 - r ^ 4 + Real.sqrt (1 + 7 * r ^ 4 + r ^ 8)) / 5

theorem bernoulliDegreeThreeRoot_def (r : ℝ) :
    bernoulliDegreeThreeRoot r = (4 - r ^ 4 + Real.sqrt (1 + 7 * r ^ 4 + r ^ 8)) / 5 := by
  unfold bernoulliDegreeThreeRoot; rfl

private lemma one_lt_bernoulliDegreeThreeRoot {r : ℝ} (hr : 0 < r) :
    1 < bernoulliDegreeThreeRoot r := by
  rw [bernoulliDegreeThreeRoot_def, lt_div_iff₀ (by norm_num)]
  have hlt : 1 + r ^ 4 < Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hr4 : 0 < r ^ 4 := pow_pos hr 4
    nlinarith
  linarith

private lemma bernoulliDegreeThreeRoot_le {r : ℝ} (hr : 0 ≤ r) :
    bernoulliDegreeThreeRoot r ≤ r ^ 2 + 1 := by
  rw [bernoulliDegreeThreeRoot_def, div_le_iff₀ (by norm_num)]
  have hle : Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) ≤ r ^ 4 + 5 * r ^ 2 + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    have hr4 : 0 ≤ r ^ 4 := pow_nonneg hr 4
    have hr6 : 0 ≤ r ^ 6 := pow_nonneg hr 6
    nlinarith
  linarith

private lemma bernoulliDegreeThreeRoot_quad (r : ℝ) :
    5 * (bernoulliDegreeThreeRoot r) ^ 2 + 2 * (r ^ 4 - 4) * bernoulliDegreeThreeRoot r -
      3 * (r ^ 4 - 1) = 0 := by
  have hnn : 0 ≤ 1 + 7 * r ^ 4 + r ^ 8 := by positivity
  have hsq : Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) ^ 2 = 1 + 7 * r ^ 4 + r ^ 8 := Real.sq_sqrt hnn
  have h1 : (5 * bernoulliDegreeThreeRoot r - (4 - r ^ 4)) ^ 2 = 1 + 7 * r ^ 4 + r ^ 8 := by
    rw [bernoulliDegreeThreeRoot_def]
    have heq : 5 * ((4 - r ^ 4 + Real.sqrt (1 + 7 * r ^ 4 + r ^ 8)) / 5) - (4 - r ^ 4) =
        Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) := by ring
    rw [heq, hsq]
  linarith

private lemma norm_sq_bernoulliCubic_on_lemniscate {r : ℝ} (a : ℝ) {z : ℂ}
    (hz : z ∈ bernoulliLemniscate r) :
    ‖(Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (a : ℂ))).eval z‖ ^ 2 =
      (1 - a) * (‖z‖ ^ 2) ^ 3 + a * (r ^ 4 + a - 1) * (‖z‖ ^ 2) := by
  change ‖z ^ 2 - 1‖ = r ^ 2 at hz
  set w : ℂ := z ^ 2 - 1
  set s : ℝ := ‖z‖ ^ 2
  have hw_norm : ‖w‖ = r ^ 2 := hz
  have hs_def : s = ‖1 + w‖ := by
    dsimp [s, w]
    rw [show (1 : ℂ) + (z ^ 2 - 1) = z ^ 2 by ring, norm_pow]
  have hw_sq : w.re ^ 2 + w.im ^ 2 = r ^ 4 := by
    have h := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply, hw_norm] at h
    linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring]
  have hs_sq : s ^ 2 = 1 + 2 * w.re + r ^ 4 := by
    have h := Complex.normSq_eq_norm_sq (1 + w)
    rw [Complex.normSq_apply, ← hs_def] at h
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at h
    linarith
  have hz2_a : ‖z ^ 2 - (a : ℂ)‖ ^ 2 = (1 - a) * s ^ 2 + a * (r ^ 4 + a - 1) := by
    have h := Complex.normSq_eq_norm_sq (z ^ 2 - (a : ℂ))
    rw [Complex.normSq_apply] at h
    have hrew : z ^ 2 - (a : ℂ) = ((1 - a : ℝ) : ℂ) + w := by
      simp only [w, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hrew] at h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add] at h
    have hexp : (1 - a + w.re) * (1 - a + w.re) + w.im * w.im =
        (1 - a) ^ 2 + 2 * (1 - a) * w.re + (w.re ^ 2 + w.im ^ 2) := by ring
    have hnorm_eq : ‖z ^ 2 - (a : ℂ)‖ ^ 2 =
        (1 - a) ^ 2 + 2 * (1 - a) * w.re + (w.re ^ 2 + w.im ^ 2) := by
      rw [hrew, ← h, hexp]
    rw [hnorm_eq, hw_sq]
    have h2wre : 2 * w.re = s ^ 2 - 1 - r ^ 4 := by linarith
    calc (1 - a) ^ 2 + 2 * (1 - a) * w.re + r ^ 4
        = (1 - a) ^ 2 + (1 - a) * (2 * w.re) + r ^ 4 := by ring
      _ = (1 - a) ^ 2 + (1 - a) * (s ^ 2 - 1 - r ^ 4) + r ^ 4 := by rw [h2wre]
      _ = (1 - a) * s ^ 2 + a * (r ^ 4 + a - 1) := by ring
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, norm_mul, mul_pow]
  rw [show ‖z‖ ^ 2 = s by rfl, hz2_a]
  ring

private lemma exists_mem_bernoulliLemniscate_norm_sq {r s₀ : ℝ} (hr : 1 ≤ r)
    (hs_lo : r ^ 2 - 1 ≤ s₀) (hs_hi : s₀ ≤ r ^ 2 + 1) :
    ∃ z₀ ∈ bernoulliLemniscate r, ‖z₀‖ ^ 2 = s₀ := by
  have hr2_pos : 0 < r ^ 2 := by nlinarith
  have hr2_ge : 0 ≤ r ^ 2 - 1 := by nlinarith
  have hs₀_nn : 0 ≤ s₀ := by linarith
  set c : ℝ := (s₀ ^ 2 - 1 - r ^ 4) / (2 * r ^ 2)
  have hc_ge : -1 ≤ c := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (r ^ 2 - 1) ^ 2 ≤ s₀ ^ 2 := by nlinarith
    nlinarith
  have hc_le : c ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : s₀ ^ 2 ≤ (r ^ 2 + 1) ^ 2 := by nlinarith
    nlinarith
  set y : ℝ := Real.sqrt (1 - c ^ 2)
  have hy_sq : c ^ 2 + y ^ 2 = 1 := by
    have h1 : 0 ≤ 1 - c ^ 2 := by nlinarith
    rw [show y ^ 2 = 1 - c ^ 2 from Real.sq_sqrt h1]
    ring
  let w : ℂ := ((r ^ 2 : ℝ) : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)
  have hw_norm : ‖w‖ = r ^ 2 := by
    have hns : Complex.normSq ((c : ℂ) + (y : ℂ) * Complex.I) = 1 := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      linarith
    have hunit : ‖(c : ℂ) + (y : ℂ) * Complex.I‖ = 1 := by
      have h := Complex.normSq_eq_norm_sq ((c : ℂ) + (y : ℂ) * Complex.I)
      rw [hns] at h
      nlinarith [norm_nonneg ((c : ℂ) + (y : ℂ) * Complex.I)]
    rw [show w = ((r ^ 2 : ℝ) : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I) by rfl, norm_mul, hunit,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hr2_pos.le]
  let Q : ℂ[X] := Polynomial.X ^ 2 - Polynomial.C (1 + w)
  have hQ_deg : 0 < Q.degree := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · rw [Polynomial.degree_X_pow]; exact by decide
    · rw [Polynomial.degree_X_pow]; exact Polynomial.degree_C_le.trans_lt (by decide)
  obtain ⟨z₀, hz₀⟩ := Complex.exists_root hQ_deg
  have hz₀_sq : z₀ ^ 2 = 1 + w := by
    have h1 := Polynomial.IsRoot.def.mp hz₀
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at h1
    exact sub_eq_zero.mp h1
  refine ⟨z₀, ?_, ?_⟩
  · change ‖z₀ ^ 2 - 1‖ = r ^ 2
    rw [hz₀_sq, add_sub_cancel_left, hw_norm]
  · have hns_1w : Complex.normSq (1 + w) = s₀ ^ 2 := by
      rw [Complex.normSq_apply]
      have hw_re : w.re = r ^ 2 * c := by
        simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_zero, add_zero, zero_mul]
      have hw_im : w.im = r ^ 2 * y := by
        simp only [w, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, Complex.add_re, add_zero,
          zero_mul]
      have hre : (1 + w).re = 1 + r ^ 2 * c := by simp [hw_re]
      have him : (1 + w).im = r ^ 2 * y := by simp [hw_im]
      rw [hre, him]
      have hc_mul : 2 * r ^ 2 * c = s₀ ^ 2 - 1 - r ^ 4 := by
        dsimp [c]; field_simp [hr2_pos.ne']
      calc (1 + r ^ 2 * c) * (1 + r ^ 2 * c) + r ^ 2 * y * (r ^ 2 * y)
          = 1 + 2 * r ^ 2 * c + r ^ 4 * (c ^ 2 + y ^ 2) := by ring
        _ = 1 + (s₀ ^ 2 - 1 - r ^ 4) + r ^ 4 * 1 := by rw [hc_mul, hy_sq]
        _ = s₀ ^ 2 := by ring
    have hn_1w : ‖1 + w‖ = s₀ := by
      have h := Complex.normSq_eq_norm_sq (1 + w)
      rw [hns_1w] at h
      nlinarith [norm_nonneg (1 + w)]
    rw [← norm_pow z₀ 2, hz₀_sq, hn_1w]

/-- **§3.2.1 (`\eqref{eq:cheb_lemniscate_deg_three}`, line 553)**: for all `r ≥ 1`, the degree-3
Chebyshev polynomial on the Bernoulli lemniscate `L^r = {z ∈ ℂ : |z^2 - 1| = r^2}` is
`z * (z^2 - (4 - r^4 + √(1 + 7 r^4 + r^8)) / 5)`. -/
theorem chebyshevPoly_bernoulliLemniscate_three {r : ℝ} (hr : 1 ≤ r) :
    chebyshevPoly (bernoulliLemniscate r) 3 =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (bernoulliDegreeThreeRoot r : ℂ)) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨q, hq_mon, hq_deg, hq_eq⟩ :=
    lemniscate_chebyshevPoly_decomp (by omega : 1 ≤ 2) hr_pos 1 (by omega : 1 < 2)
  rw [one_mul, pow_one] at hq_eq
  let b : ℝ := -q.coeff 0
  have hq_form : q = Polynomial.X - Polynomial.C b := by
    ext k
    rcases lt_trichotomy k 1 with hk | rfl | hk
    · obtain rfl : k = 0 := by omega
      simp [b]
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero]
      rw [← hq_deg, hq_mon.coeff_natDegree]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_sub,
        Polynomial.coeff_X_of_ne_one (by omega), Polynomial.coeff_C_of_ne_zero (by omega), sub_zero]
  have hT_form : chebyshevPoly (bernoulliLemniscate r) 3 =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (b : ℂ)) := by
    rw [bernoulliLemniscate_def, show (3 : ℕ) = 1 * 2 + 1 by rfl, hq_eq, hq_form]
    simp
  set a : ℝ := bernoulliDegreeThreeRoot r
  have ha_gt : 1 < a := one_lt_bernoulliDegreeThreeRoot hr_pos
  have ha_le : a ≤ r ^ 2 + 1 := bernoulliDegreeThreeRoot_le hr_pos.le
  have ha_quad : 5 * a ^ 2 + 2 * (r ^ 4 - 4) * a - 3 * (r ^ 4 - 1) = 0 :=
    bernoulliDegreeThreeRoot_quad r
  have hs₀_arg : 0 < r ^ 4 + 2 * a - 1 := by
    have : 1 ≤ r ^ 4 := one_le_pow₀ hr
    linarith
  set s₀ : ℝ := Real.sqrt (r ^ 4 + 2 * a - 1)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr hs₀_arg
  have hs₀_sq : s₀ ^ 2 = r ^ 4 + 2 * a - 1 := Real.sq_sqrt hs₀_arg.le
  have hs₀_lo : r ^ 2 - 1 ≤ s₀ := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (r ^ 2 - 1) ^ 2 ≤ r ^ 4 + 2 * a - 1 := by nlinarith
    exact this
  have hs₀_hi : s₀ ≤ r ^ 2 + 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : r ^ 4 + 2 * a - 1 ≤ (r ^ 2 + 1) ^ 2 := by nlinarith
    exact this
  obtain ⟨z₀, hz₀_mem, hz₀_sq⟩ := exists_mem_bernoulliLemniscate_norm_sq hr hs₀_lo hs₀_hi
  let Pa : ℂ[X] := Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (a : ℂ))
  let Pb : ℂ[X] := Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (b : ℂ))
  have hPa_mon : Pa.Monic := by
    refine Polynomial.monic_X.mul ((Polynomial.monic_X_pow 2).sub_of_left ?_)
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_C_le.trans_lt (by decide)
  have hPa_deg : Pa.natDegree = 3 := by
    have hsub_deg : (Polynomial.X ^ 2 - Polynomial.C (a : ℂ)).natDegree = 2 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 2
      · simp
    have hsub_ne : Polynomial.X ^ 2 - Polynomial.C (a : ℂ) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hsub_deg
      omega
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hsub_ne, Polynomial.natDegree_X, hsub_deg]
  set F0 : ℝ := (1 - a) * s₀ ^ 3 + a * (r ^ 4 + a - 1) * s₀
  have hF_rel : a * (r ^ 4 + a - 1) = 3 * (a - 1) * s₀ ^ 2 := by
    rw [hs₀_sq]
    linarith
  have hPa_bound : ∀ z ∈ bernoulliLemniscate r, |(1 : ℝ)| * ‖Pa.eval z‖ ≤ Real.sqrt F0 := by
    intro z hz
    rw [abs_one, one_mul]
    have hsq := norm_sq_bernoulliCubic_on_lemniscate a hz
    have hs_nn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    have hle_F0 : (1 - a) * (‖z‖ ^ 2) ^ 3 + a * (r ^ 4 + a - 1) * (‖z‖ ^ 2) ≤ F0 := by
      have hdiff : F0 - ((1 - a) * (‖z‖ ^ 2) ^ 3 + a * (r ^ 4 + a - 1) * (‖z‖ ^ 2)) =
          (a - 1) * (‖z‖ ^ 2 - s₀) ^ 2 * (‖z‖ ^ 2 + 2 * s₀) := by
        dsimp [F0]
        rw [hF_rel]
        ring
      have hdiff_nn : 0 ≤ (a - 1) * (‖z‖ ^ 2 - s₀) ^ 2 * (‖z‖ ^ 2 + 2 * s₀) := by
        have h1 : 0 ≤ a - 1 := by linarith
        have h2 : 0 ≤ (‖z‖ ^ 2 - s₀) ^ 2 := sq_nonneg _
        have h3 : 0 ≤ ‖z‖ ^ 2 + 2 * s₀ := by linarith
        positivity
      linarith
    rw [← Real.sqrt_sq (norm_nonneg (Pa.eval z))]
    exact Real.sqrt_le_sqrt (hsq.trans_le hle_F0)
  have hcheb_le : chebyshevNorm (bernoulliLemniscate r) 3 ≤ Real.sqrt F0 := by
    rw [chebyshevNorm_def]
    refine (Polynomial.complexWeightedChebyshevNorm_le hPa_mon hPa_deg).trans ?_
    exact Polynomial.complexWeightedSupNorm_le (Real.sqrt_nonneg F0) hPa_bound
  have hPb_z0 : ‖Pb.eval z₀‖ ≤ chebyshevNorm (bernoulliLemniscate r) 3 := by
    have hcomp : IsCompact (bernoulliLemniscate r) := isCompact_lemniscate_set (by omega : 1 ≤ 2) r
    have hsup_eq : Polynomial.complexWeightedSupNorm (fun _ ↦ 1) (bernoulliLemniscate r) Pb =
        chebyshevNorm (bernoulliLemniscate r) 3 := by
      change Polynomial.complexWeightedSupNorm (fun _ ↦ 1) (bernoulliLemniscate r)
          (Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (b : ℂ))) =
        chebyshevNorm (bernoulliLemniscate r) 3
      rw [← hT_form, chebyshevPoly_def, chebyshevNorm_def]
      exact Polynomial.complexWeightedSupNorm_complexWeightedChebyshev hcomp continuousOn_const 3
    have hle := @Polynomial.le_complexWeightedSupNorm_of_continuousOn
      (fun _ ↦ (1 : ℝ)) (bernoulliLemniscate r) hcomp continuousOn_const Pb z₀ hz₀_mem
    change |(1 : ℝ)| * ‖Pb.eval z₀‖ ≤
      Polynomial.complexWeightedSupNorm (fun _ ↦ 1) (bernoulliLemniscate r) Pb at hle
    rw [abs_one, one_mul, hsup_eq] at hle
    exact hle
  have hPb_le_F0 : ‖Pb.eval z₀‖ ^ 2 ≤ F0 := by
    have h1 : ‖Pb.eval z₀‖ ≤ Real.sqrt F0 := hPb_z0.trans hcheb_le
    have hF0_nn : 0 ≤ F0 := by
      have hsq : ‖Pa.eval z₀‖ ^ 2 = F0 := by
        rw [norm_sq_bernoulliCubic_on_lemniscate a hz₀_mem, hz₀_sq]
      linarith [sq_nonneg ‖Pa.eval z₀‖]
    calc ‖Pb.eval z₀‖ ^ 2 ≤ (Real.sqrt F0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = F0 := Real.sq_sqrt hF0_nn
  have hPb_sq : ‖Pb.eval z₀‖ ^ 2 = F0 + s₀ * (b - a) ^ 2 := by
    rw [norm_sq_bernoulliCubic_on_lemniscate b hz₀_mem, hz₀_sq]
    dsimp [F0]
    have hsub : r ^ 4 - 1 - s₀ ^ 2 = -2 * a := by linarith [hs₀_sq]
    calc (1 - b) * s₀ ^ 3 + b * (r ^ 4 + b - 1) * s₀
        = ((1 - a) * s₀ ^ 3 + a * (r ^ 4 + a - 1) * s₀) +
            s₀ * ((b ^ 2 - a ^ 2) + (r ^ 4 - 1 - s₀ ^ 2) * (b - a)) := by ring
      _ = F0 + s₀ * ((b ^ 2 - a ^ 2) + (-2 * a) * (b - a)) := by rw [hsub]
      _ = F0 + s₀ * (b - a) ^ 2 := by ring
  have hba_zero : b - a = 0 := by
    have hmul_le : s₀ * (b - a) ^ 2 ≤ 0 := by linarith
    have hsq_le : (b - a) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmul_le hs₀_pos
    exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  rw [hT_form, sub_eq_zero.mp hba_zero]

private lemma tendsto_bernoulliDegreeThreeRoot_atTop :
    Tendsto bernoulliDegreeThreeRoot atTop (𝓝 (3 / 2 : ℝ)) := by
  have hsqrt_diff : Tendsto
      (fun r : ℝ ↦ Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) - r ^ 4) atTop (𝓝 (7 / 2 : ℝ)) := by
    have h4 : Tendsto (fun r : ℝ ↦ (r ^ 4)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_pow_atTop (by omega : 4 ≠ 0)).inv_tendsto_atTop
    have h8 : Tendsto (fun r : ℝ ↦ (r ^ 8)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_pow_atTop (by omega : 8 ≠ 0)).inv_tendsto_atTop
    have hnum : Tendsto (fun r : ℝ ↦ (7 : ℝ) + (r ^ 4)⁻¹) atTop (𝓝 (7 : ℝ)) := by
      have h : Tendsto (fun r : ℝ ↦ (7 : ℝ) + (r ^ 4)⁻¹) atTop (𝓝 ((7 : ℝ) + 0)) :=
        tendsto_const_nhds.add h4
      rwa [add_zero] at h
    have harg : Tendsto (fun r : ℝ ↦ (1 : ℝ) + 7 * (r ^ 4)⁻¹ + (r ^ 8)⁻¹)
        atTop (𝓝 (1 : ℝ)) := by
      have h : Tendsto (fun r : ℝ ↦ (1 : ℝ) + 7 * (r ^ 4)⁻¹ + (r ^ 8)⁻¹)
          atTop (𝓝 ((1 : ℝ) + 7 * 0 + 0)) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.mul h4)).add h8
      rwa [mul_zero, add_zero, add_zero] at h
    have hden : Tendsto (fun r : ℝ ↦ Real.sqrt (1 + 7 * (r ^ 4)⁻¹ + (r ^ 8)⁻¹) + 1)
        atTop (𝓝 (2 : ℝ)) := by
      have hsq : Tendsto (fun r : ℝ ↦ Real.sqrt (1 + 7 * (r ^ 4)⁻¹ + (r ^ 8)⁻¹) + 1)
          atTop (𝓝 (Real.sqrt 1 + 1)) :=
        (Real.continuous_sqrt.continuousAt.tendsto.comp harg).add tendsto_const_nhds
      convert hsq using 2
      norm_num
    have hquot : Tendsto
        (fun r : ℝ ↦ (7 + (r ^ 4)⁻¹) / (Real.sqrt (1 + 7 * (r ^ 4)⁻¹ + (r ^ 8)⁻¹) + 1))
        atTop (𝓝 (7 / 2 : ℝ)) := hnum.div hden two_ne_zero
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hr4_pos : 0 < r ^ 4 := pow_pos hr_pos 4
    have hden_pos : 0 < Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) + r ^ 4 := by positivity
    have hconj : Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) - r ^ 4 =
        (7 * r ^ 4 + 1) / (Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) + r ^ 4) := by
      rw [eq_div_iff hden_pos.ne']
      have hsq : Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) ^ 2 = 1 + 7 * r ^ 4 + r ^ 8 :=
        Real.sq_sqrt (by positivity)
      linarith [show (Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) - r ^ 4) *
          (Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) + r ^ 4) =
        Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) ^ 2 - r ^ 8 by ring]
    have hfac : Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) =
        r ^ 4 * Real.sqrt (1 + 7 * (r ^ 4)⁻¹ + (r ^ 8)⁻¹) := by
      have hr4s : Real.sqrt ((r ^ 4) ^ 2) = r ^ 4 := Real.sqrt_sq hr4_pos.le
      have hr8 : (r ^ 4) ^ 2 = r ^ 8 := by ring
      calc Real.sqrt (1 + 7 * r ^ 4 + r ^ 8)
          = Real.sqrt ((r ^ 4) ^ 2 * (1 + 7 * (r ^ 4)⁻¹ + (r ^ 8)⁻¹)) := by
              congr 1; rw [hr8]; field_simp [hr_pos.ne']; ring
        _ = Real.sqrt ((r ^ 4) ^ 2) * Real.sqrt (1 + 7 * (r ^ 4)⁻¹ + (r ^ 8)⁻¹) :=
              Real.sqrt_mul (by positivity) _
        _ = r ^ 4 * Real.sqrt (1 + 7 * (r ^ 4)⁻¹ + (r ^ 8)⁻¹) := by rw [hr4s]
    rw [hconj, hfac]
    have hden2 : Real.sqrt (1 + 7 * (r ^ 4)⁻¹ + (r ^ 8)⁻¹) + 1 ≠ 0 := by positivity
    rw [show r ^ 4 * Real.sqrt (1 + 7 * (r ^ 4)⁻¹ + (r ^ 8)⁻¹) + r ^ 4 =
        r ^ 4 * (Real.sqrt (1 + 7 * (r ^ 4)⁻¹ + (r ^ 8)⁻¹) + 1) by ring,
      show 7 * r ^ 4 + 1 = r ^ 4 * (7 + (r ^ 4)⁻¹) by field_simp [hr_pos.ne']]
    field_simp [hr4_pos.ne', hden2]
  have hdiv : Tendsto (fun r : ℝ ↦ (4 + (Real.sqrt (1 + 7 * r ^ 4 + r ^ 8) - r ^ 4)) / 5)
      atTop (𝓝 ((4 + 7 / 2 : ℝ) / 5)) :=
    ((tendsto_const_nhds.add hsqrt_diff).div_const 5)
  have hdiv' : Tendsto bernoulliDegreeThreeRoot atTop (𝓝 ((4 + 7 / 2 : ℝ) / 5)) :=
    hdiv.congr (fun r ↦ by rw [bernoulliDegreeThreeRoot_def]; ring)
  rw [show (4 + 7 / 2 : ℝ) / 5 = 3 / 2 by norm_num] at hdiv'
  exact hdiv'

/-- **§3.2.1 (line 558)**: as `r → ∞`, `T_3^{L^r} → F_3^L` in the polynomial coefficient
supremum norm `polyCoeffSupNorm`. -/
theorem tendsto_chebyshevPoly_bernoulliLemniscate_three_coeffNorm :
    Tendsto (fun r : ℝ ↦
      polyCoeffSupNorm (chebyshevPoly (bernoulliLemniscate r) 3 - faberPolyBernoulliThree))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ ↦ |bernoulliDegreeThreeRoot r - 3 / 2|) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ bernoulliDegreeThreeRoot r - 3 / 2) atTop (𝓝 (3 / 2 - 3 / 2)) :=
      tendsto_bernoulliDegreeThreeRoot_atTop.sub_const (3 / 2 : ℝ)
    rw [sub_self] at h
    have h2 : Tendsto (fun r : ℝ ↦ |bernoulliDegreeThreeRoot r - 3 / 2|) atTop (𝓝 |(0 : ℝ)|) :=
      continuous_abs.continuousAt.tendsto.comp h
    convert h2 using 2
    simp [abs_zero]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hsub : chebyshevPoly (bernoulliLemniscate r) 3 - faberPolyBernoulliThree =
      Polynomial.C (-((bernoulliDegreeThreeRoot r - 3 / 2 : ℝ) : ℂ)) * Polynomial.X := by
    rw [chebyshevPoly_bernoulliLemniscate_three hr, faberPolyBernoulliThree_def]
    calc Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (bernoulliDegreeThreeRoot r : ℂ)) -
          Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (3 / 2 : ℂ))
        = Polynomial.X *
            (Polynomial.C (3 / 2 : ℂ) - Polynomial.C (bernoulliDegreeThreeRoot r : ℂ)) := by ring
      _ = Polynomial.C (-((bernoulliDegreeThreeRoot r - 3 / 2 : ℝ) : ℂ)) * Polynomial.X := by
          rw [mul_comm, ← map_sub]
          congr 2
          push_cast
          ring
  rw [hsub]
  set c : ℂ := -((bernoulliDegreeThreeRoot r - 3 / 2 : ℝ) : ℂ)
  by_cases hc : c = 0
  · have hc' : ((bernoulliDegreeThreeRoot r - 3 / 2 : ℝ) : ℂ) = 0 := by
      simpa [c] using neg_eq_zero.mp hc
    have hzero : bernoulliDegreeThreeRoot r - 3 / 2 = 0 := Complex.ofReal_eq_zero.mp hc'
    simp [hc, hzero, polyCoeffSupNorm_def]
  · have hdeg : (Polynomial.C c * Polynomial.X).natDegree = 1 := Polynomial.natDegree_C_mul_X c hc
    have hsup : polyCoeffSupNorm (Polynomial.C c * Polynomial.X) = ‖c‖ := by
      rw [polyCoeffSupNorm_def]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun k _ ↦ ?_
        rcases k with _ | _ | k <;> simp
      · have h1 : (1 : ℕ) ∈ Finset.range ((Polynomial.C c * Polynomial.X).natDegree + 1) :=
          Finset.mem_range.mpr (by omega)
        have h1eq : ‖c‖ = ‖(Polynomial.C c * Polynomial.X).coeff 1‖ := by
          simp
        rw [h1eq]
        exact Finset.le_sup' (fun k ↦ ‖(Polynomial.C c * Polynomial.X).coeff k‖) h1
    rw [hsup]
    dsimp [c]
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]

/-- **§3.2.1 (line 558)**: as `r → ∞`, `T_3^{L^r}(z) → F_3^L(z)` uniformly on every compact
subset `K ⊆ ℂ`. -/
theorem tendsto_chebyshevPoly_bernoulliLemniscate_three_uniform {K : Set ℂ} (hK : IsCompact K) :
    ∀ ε > 0, ∀ᶠ r in atTop, ∀ z ∈ K,
      ‖(chebyshevPoly (bernoulliLemniscate r) 3).eval z - faberPolyBernoulliThree.eval z‖ < ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hR_pos : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hlim := Metric.tendsto_atTop.mp tendsto_bernoulliDegreeThreeRoot_atTop
    (ε / max R 1) (div_pos hε hR_pos)
  obtain ⟨N, hN⟩ := hlim
  refine eventually_atTop.mpr ⟨max N 1, fun r hr z hz ↦ ?_⟩
  have hT := chebyshevPoly_bernoulliLemniscate_three (le_trans (le_max_right N 1) hr)
  rw [hT, faberPolyBernoulliThree_def]
  have hev : (Polynomial.X *
        (Polynomial.X ^ 2 - Polynomial.C (bernoulliDegreeThreeRoot r : ℂ))).eval z -
      (Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (3 / 2 : ℂ))).eval z =
      -(((bernoulliDegreeThreeRoot r - 3 / 2 : ℝ) : ℂ) * z) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_C, Complex.ofReal_sub]
    push_cast
    ring
  rw [hev, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hz_le : ‖z‖ ≤ max R 1 := by
    have hz' := hR hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz'
    exact hz'.trans (le_max_left R 1)
  have hdist : |bernoulliDegreeThreeRoot r - 3 / 2| < ε / max R 1 := by
    simpa [Real.dist_eq] using hN r (le_trans (le_max_left N 1) hr)
  calc |bernoulliDegreeThreeRoot r - 3 / 2| * ‖z‖
      ≤ |bernoulliDegreeThreeRoot r - 3 / 2| * max R 1 :=
        mul_le_mul_of_nonneg_left hz_le (abs_nonneg _)
    _ < (ε / max R 1) * max R 1 := mul_lt_mul_of_pos_right hdist hR_pos
    _ = ε := div_mul_cancel₀ ε hR_pos.ne'

end Papers.arxiv_2405_05067

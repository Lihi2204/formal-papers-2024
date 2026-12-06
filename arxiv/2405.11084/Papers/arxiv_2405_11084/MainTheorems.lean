module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11084.ContourSetup
public import Papers.arxiv_2405_11084.HorizontalAndReflectedContours
public import Papers.arxiv_2405_11084.ReflectedJ1Bound
public import Papers.arxiv_2405_11084.ReflectedJ2J3Bounds

import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Main Theorems: Shifted Zero Sums and Non-Vanishing Shifts in Short Intervals

This module formalizes Section 3.6 (Endgame) and Section 2.1 (Proof of Theorem 1.1) of
W. D. Banks, *Shifting the ordinates of zeros of the Riemann zeta function*
(`arXiv:2405.11084v2`), under standard Lean axioms (with `RiemannHypothesis` passed explicitly):

1. **`shiftedZetaZeroSum_prime_range_asymptotic`** (Theorem 1.2,
   `\eqref{eq:super}`): combining the rectangular residue identity with the estimates for
   `I₁`–`I₄` and `J₁`–`J₃` after a symmetric zero-avoidance perturbation of `(T₁, T₂)`.
2. **`exists_prime_in_exp_range_norm_sub_one_gt`** (Lemma 2.1):
   unconditional existence of a prime `p ∈ (t, exp(π / |y|) * t)` with `‖p^(-iy) - 1‖ > 1 / √2`
   via Chebyshev's Prime Number Theorem (`ArithmeticFunction.theta_isEquivalent_id`).
3. **`exists_critical_zero_nonvanishing_shift_short_interval`** (Theorem 1.1):
   for every large `T`, the interval `[T, T * (1 + T ^ (-C / log log T))]` contains a critical
   zero `1/2 + i γ` of `riemannZeta` such that `riemannZeta (1/2 + i (γ + y)) ≠ 0`.

## Main declarations

* `Papers.arxiv_2405_11084.shiftedZetaZeroSum_prime_range_asymptotic`
* `Papers.arxiv_2405_11084.exists_prime_in_exp_range_norm_sub_one_gt`
* `Papers.arxiv_2405_11084.exists_critical_zero_nonvanishing_shift_short_interval`

## Source correspondence

* `shiftzeta_v2.tex` (`arXiv:2405.11084v2`):
  - Theorem `\label{thm:main2}` (`\eqref{eq:super}`), Section 3.6:
    `shiftedZetaZeroSum_prime_range_asymptotic`.
  - Lemma `\label{lem:prime find}` (Lemma 2.1):
    `exists_prime_in_exp_range_norm_sub_one_gt`.
  - Theorem `\label{thm:main}` (Theorem 1.1), Section 2.1:
    `exists_critical_zero_nonvanishing_shift_short_interval`.

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set Finset
open scoped Topology

namespace Papers.arxiv_2405_11084

/-! ### Section 1: Symmetric zero-avoidance perturbation and asymptotic helpers -/

private lemma deltaSpan_eq (T₁ T₂ : ℝ) : deltaSpan T₁ T₂ = T₂ - T₁ := rfl
private lemma midHeight_eq (T₁ T₂ : ℝ) : midHeight T₁ T₂ = (1 / 2 : ℝ) * (T₁ + T₂) := rfl

private lemma subExpScale_eq (Tbf : ℝ) :
    subExpScale Tbf = Real.exp (Real.log Tbf / Real.log (Real.log Tbf)) := rfl

private lemma primeScaleLower_eq (Tbf Theta : ℝ) :
    primeScaleLower Tbf Theta = Tbf * (subExpScale Tbf) ^ (-Theta) := rfl

private lemma primeScaleUpper_eq (y Tbf Theta : ℝ) :
    primeScaleUpper y Tbf Theta = Real.exp (Real.pi / |y|) * primeScaleLower Tbf Theta := rfl

private lemma shiftedZetaZeroSum_eq (y x T₁ T₂ : ℝ) :
    shiftedZetaZeroSum y x T₁ T₂ =
      ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (|T₂| + 1)).filter
          (fun ρ ↦ ρ.re = 1 / 2 ∧ T₁ < ρ.im ∧ ρ.im < T₂),
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ *
          riemannZeta (ρ + (y : ℂ) * Complex.I) := rfl

private lemma exists_symmetric_zero_free_endpoints (y x T₀ T₁ T₂ : ℝ)
    (hT₀ : 10 ≤ T₀) (hT₁ : T₀ < T₁) (h12 : T₁ < T₂) (h21 : T₂ < 2 * T₁) :
    ∃ T₁' T₂' : ℝ,
      T₁ < T₁' ∧ T₁' < T₂' ∧ T₂' < T₂ ∧ 2 * T₁' > T₂' ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T₁' ∧ ρ.im ≠ T₂') ∧
      shiftedZetaZeroSum y x T₁' T₂' = shiftedZetaZeroSum y x T₁ T₂ ∧
      midHeight T₁' T₂' = midHeight T₁ T₂ ∧
      |deltaSpan T₁' T₂' - deltaSpan T₁ T₂| ≤ 1 / (midHeight T₁ T₂ + 1) := by
  let Z_all : Finset ℂ := RiemannZeta.zetaZerosInBox 0 (|T₂| + 2)
  let Z_lo : Finset ℝ := (Z_all.filter (fun ρ ↦ T₁ < ρ.im)).image Complex.im
  let Z_hi : Finset ℝ := (Z_all.filter (fun ρ ↦ ρ.im < T₂)).image Complex.im
  let d_lo : ℝ := if h : Z_lo.Nonempty then Z_lo.min' h - T₁ else 1
  let d_hi : ℝ := if h : Z_hi.Nonempty then T₂ - Z_hi.max' h else 1
  have hd_lo_pos : 0 < d_lo := by
    dsimp [d_lo]; split_ifs with h
    · obtain ⟨ρ, hρ, him⟩ := Finset.mem_image.mp (Finset.min'_mem Z_lo h)
      linarith [(Finset.mem_filter.mp hρ).2]
    · norm_num
  have hd_hi_pos : 0 < d_hi := by
    dsimp [d_hi]; split_ifs with h
    · obtain ⟨ρ, hρ, him⟩ := Finset.mem_image.mp (Finset.max'_mem Z_hi h)
      linarith [(Finset.mem_filter.mp hρ).2]
    · norm_num
  set Tbf := midHeight T₁ T₂
  have hTbf_pos : 0 < Tbf := by dsimp only [Tbf]; rw [midHeight_eq]; linarith
  let δ_cap : ℝ := (1 : ℝ) / (2 * (Tbf + 1))
  have hδ_cap_pos : 0 < δ_cap := by dsimp [δ_cap]; positivity
  let δ_step : ℝ := min (min (d_lo / 2) (d_hi / 2))
    (min ((T₂ - T₁) / 4) (min ((2 * T₁ - T₂) / 4) δ_cap))
  have hδ_pos : 0 < δ_step :=
    lt_min (lt_min (half_pos hd_lo_pos) (half_pos hd_hi_pos))
      (lt_min (by linarith) (lt_min (by linarith) hδ_cap_pos))
  have hδ_12 : δ_step ≤ (T₂ - T₁) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_21 : δ_step ≤ (2 * T₁ - T₂) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_cap : δ_step ≤ δ_cap :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨T₁ + δ_step, T₂ - δ_step, by linarith, by linarith, by linarith, by linarith,
    ?_, ?_, ?_, ?_⟩
  · intro ρ hζρ
    have hnot_eq : ∀ u : ℝ, T₁ < u → u < T₂ → (u = T₁ + δ_step ∨ u = T₂ - δ_step) →
        ρ.im ≠ u := by
      intro u hu1 hu2 hu_end heq
      have hρ_box : ρ ∈ Z_all := by
        have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_im] at heq; linarith
        have htriv : ¬ ∃ n : ℕ, ρ = -2 * (n + 1) := by
          rintro ⟨n, rfl⟩; simp at heq; linarith
        have h0 : 0 < ρ.re := by
          by_contra hle
          exact htriv ((riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hle)).mp hζρ)
        have h1 : ρ.re < 1 := by
          by_contra hge
          exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hζρ
        refine RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζρ, h0.le, h1.le, ?_⟩
        rw [heq, abs_of_pos (by linarith)]; linarith [le_abs_self T₂]
      rcases hu_end with rfl | rfl
      · have hmem : ρ.im ∈ Z_lo := Finset.mem_image.mpr
          ⟨ρ, Finset.mem_filter.mpr ⟨hρ_box, by linarith⟩, rfl⟩
        have hmin := Finset.min'_le Z_lo ρ.im hmem
        have hd_le : δ_step ≤ d_lo / 2 := (min_le_left _ _).trans (min_le_left _ _)
        dsimp [d_lo] at hd_le; split_ifs at hd_le with hd
        · linarith
        · exact hd ⟨ρ.im, hmem⟩
      · have hmem : ρ.im ∈ Z_hi := Finset.mem_image.mpr
          ⟨ρ, Finset.mem_filter.mpr ⟨hρ_box, by linarith⟩, rfl⟩
        have hmax := Finset.le_max' Z_hi ρ.im hmem
        have hd_le : δ_step ≤ d_hi / 2 := (min_le_left _ _).trans (min_le_right _ _)
        dsimp [d_hi] at hd_le; split_ifs at hd_le with hd
        · linarith
        · exact hd ⟨ρ.im, hmem⟩
    refine ⟨hnot_eq (T₁ + δ_step) (by linarith) (by linarith) (Or.inl rfl),
      hnot_eq (T₂ - δ_step) (by linarith) (by linarith) (Or.inr rfl)⟩
  · rw [shiftedZetaZeroSum_eq, shiftedZetaZeroSum_eq]
    have hsub : (RiemannZeta.zetaZerosInBox 0 (|T₂ - δ_step| + 1)).filter
          (fun ρ ↦ ρ.re = 1 / 2 ∧ T₁ + δ_step < ρ.im ∧ ρ.im < T₂ - δ_step) =
        (RiemannZeta.zetaZerosInBox 0 (|T₂| + 1)).filter
          (fun ρ ↦ ρ.re = 1 / 2 ∧ T₁ < ρ.im ∧ ρ.im < T₂) := by
      ext ρ
      simp only [Finset.mem_filter, RiemannZeta.mem_zetaZerosInBox]
      refine ⟨fun ⟨⟨hζ, h0, h1, _⟩, hhalf, hlo, hhi⟩ ↦
        ⟨⟨hζ, h0, h1, by rw [abs_of_pos (by linarith)]; linarith [le_abs_self T₂]⟩,
          hhalf, by linarith, by linarith⟩, fun ⟨⟨hζ, h0, h1, _⟩, hhalf, hlo, hhi⟩ ↦ ?_⟩
      have hρ_box : ρ ∈ Z_all := RiemannZeta.mem_zetaZerosInBox.mpr
        ⟨hζ, h0, h1, by rw [abs_of_pos (by linarith)]; linarith [le_abs_self T₂]⟩
      have hmem_lo : ρ.im ∈ Z_lo := Finset.mem_image.mpr
        ⟨ρ, Finset.mem_filter.mpr ⟨hρ_box, hlo⟩, rfl⟩
      have hmem_hi : ρ.im ∈ Z_hi := Finset.mem_image.mpr
        ⟨ρ, Finset.mem_filter.mpr ⟨hρ_box, hhi⟩, rfl⟩
      have hd1 : δ_step ≤ d_lo / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hd2 : δ_step ≤ d_hi / 2 := (min_le_left _ _).trans (min_le_right _ _)
      dsimp [d_lo] at hd1; split_ifs at hd1 with hd_lo_ne
      · dsimp [d_hi] at hd2; split_ifs at hd2 with hd_hi_ne
        · have hmin := Finset.min'_le Z_lo ρ.im hmem_lo
          have hmax := Finset.le_max' Z_hi ρ.im hmem_hi
          refine ⟨⟨hζ, h0, h1, ?_⟩, hhalf, by linarith, by linarith⟩
          rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
        · exact absurd ⟨ρ.im, hmem_hi⟩ hd_hi_ne
      · exact absurd ⟨ρ.im, hmem_lo⟩ hd_lo_ne
    rw [hsub]
  · dsimp only [Tbf]; rw [midHeight_eq, midHeight_eq]; ring
  · rw [deltaSpan_eq, deltaSpan_eq]
    rw [show (T₂ - δ_step - (T₁ + δ_step)) - (T₂ - T₁) = -(2 * δ_step) by ring, abs_neg,
      abs_of_pos (by positivity)]
    have h1 : 2 * δ_step ≤ 2 * δ_cap := by linarith
    have h2 : 2 * δ_cap = 1 / (Tbf + 1) := by
      dsimp [δ_cap]
      have : Tbf + 1 ≠ 0 := by linarith
      field_simp
    linarith

private lemma div_log_ge_half_rpow_half {u : ℝ} (hu : 1 < u) :
    (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) ≤ u / Real.log u := by
  have hu_pos : 0 < u := by linarith
  have hlog_u_pos : 0 < Real.log u := Real.log_pos hu
  have hq_pos : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu_pos _
  have hlog_q : Real.log (u ^ (1 / 2 : ℝ)) ≤ u ^ (1 / 2 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hq_pos]
  rw [Real.log_rpow hu_pos] at hlog_q
  have hlog_le : Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := by linarith
  rw [le_div_iff₀ hlog_u_pos]
  have hsq : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
    rw [← Real.rpow_add hu_pos]; norm_num
  calc (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) * Real.log u
      ≤ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) * (2 * u ^ (1 / 2 : ℝ)) := by gcongr
    _ = u := by linarith [hsq]

private lemma mul_log_div_log_log_ge {c K T : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hT : Real.exp (max 4 ((2 * K / c) ^ 2)) ≤ T) :
    K ≤ c * (Real.log T / Real.log (Real.log T)) := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hlog_ge : max 4 ((2 * K / c) ^ 2) ≤ Real.log T :=
    (Real.le_log_iff_exp_le hT_pos).mpr hT
  have h4 : 4 ≤ Real.log T := (le_max_left _ _).trans hlog_ge
  have hKsq : (2 * K / c) ^ 2 ≤ Real.log T := (le_max_right _ _).trans hlog_ge
  have h2Kc : 2 * K / c ≤ (Real.log T) ^ (1 / 2 : ℝ) := by
    have h1 : ((2 * K / c) ^ 2) ^ (1 / 2 : ℝ) ≤ (Real.log T) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (sq_nonneg _) hKsq (by norm_num)
    have h2 : ((2 * K / c) ^ 2) ^ (1 / 2 : ℝ) = 2 * K / c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hdiv := div_log_ge_half_rpow_half (by linarith : 1 < Real.log T)
  have hKc : K / c ≤ Real.log T / Real.log (Real.log T) := by
    rw [show K / c = (1 / 2 : ℝ) * (2 * K / c) by ring]
    linarith
  calc K = c * (K / c) := by field_simp [hc.ne']
    _ ≤ c * (Real.log T / Real.log (Real.log T)) := by gcongr

private lemma le_log_log_of_exp_exp_le {c T : ℝ} (hT : Real.exp (Real.exp c) ≤ T) :
    c ≤ Real.log (Real.log T) := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hlogT : Real.exp c ≤ Real.log T := (Real.le_log_iff_exp_le hT_pos).mpr hT
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlogT
  exact (Real.le_log_iff_exp_le hlogT_pos).mpr hlogT

/-! ### Section 2: Proof of Theorem 1.2 (`shiftedZetaZeroSum_prime_range_asymptotic`) -/

/-- Asymptotic formula for the multiplicity-weighted shifted zeta zero sum (`Theorem 1.2`,
`\eqref{eq:super}`). -/
theorem shiftedZetaZeroSum_prime_range_asymptotic (hRH : RiemannHypothesis) :
    ∀ A : ℝ, 0 < A → ∃ Theta : ℝ, 0 < Theta ∧ ∀ y : ℝ, y ≠ 0 →
      ∃ T₀ > 0, ∃ C > 0, ∀ (T₁ T₂ : ℝ) (p : ℕ),
        T₀ < T₁ → T₁ < T₂ → T₂ < 2 * T₁ →
        let Tbf := midHeight T₁ T₂
        let Delta := deltaSpan T₁ T₂
        let L_scale := subExpScale Tbf
        p.Prime →
        primeScaleLower Tbf Theta < (p : ℝ) →
        (p : ℝ) < primeScaleUpper y Tbf Theta →
        ‖shiftedZetaZeroSum y (p : ℝ) T₁ T₂ -
            ((1 / (2 * Real.pi) : ℂ) * ((p : ℂ) ^ (-(y : ℂ) * Complex.I) - 1) *
              (Delta : ℂ) * (Real.log Tbf : ℂ))‖ ≤
          C * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) +
            Tbf * L_scale ^ (-A)) := by
  intro A hA
  let lam : ℝ := littlewoodShiftExp hRH
  have hlam_pos : 0 < lam := littlewoodShiftExp_pos hRH
  let Theta : ℝ := max (max A 2) (max (A + lam + 2) (4 * A))
  have hTheta_pos : 0 < Theta := lt_of_lt_of_le (by norm_num)
    ((le_max_right A 2).trans (le_max_left _ _))
  have hTheta2 : 2 ≤ Theta := (le_max_right A 2).trans (le_max_left _ _)
  have hTheta_lam : A + lam + 2 ≤ Theta := (le_max_left _ _).trans (le_max_right _ _)
  have hTheta_4A : 4 * A ≤ Theta := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Theta, hTheta_pos, fun y hy ↦ ?_⟩
  obtain ⟨C_I1, hC_I1, hI1⟩ := contourI1_asymptotic y Theta hy hTheta2
  obtain ⟨C_I2, hC_I2, T₀_I2, hT₀_I2, hI2⟩ := contourI2_bound hRH y Theta hy hTheta2
  obtain ⟨C_I4, hC_I4, T₀_I4, hT₀_I4, hI4⟩ := contourI4_bound hRH y Theta hy hTheta2
  obtain ⟨C_I3, hC_I3, T₀_I3, hT₀_I3, hI3⟩ :=
    contourI3_eq_contourJ_sum_add_error hRH y Theta hy hTheta2
  obtain ⟨C_J1, hC_J1, T₀_J1, hT₀_J1, hJ1⟩ := contourJ1_bound hRH y Theta hy hTheta2
  obtain ⟨C_J2, hC_J2, T₀_J2, hT₀_J2, hJ2⟩ := contourJ2_bound y Theta hy hTheta2
  obtain ⟨C_J3, hC_J3, T₀_J3, hT₀_J3, hJ3⟩ := contourJ3_asymptotic y Theta hy hTheta2
  let T₀_base : ℝ := max (10 * (|y| + 1))
    (max (Real.exp (Real.exp 7))
      (max (Real.exp (Real.exp (max (Theta ^ 2) (2 * (lam + 1 + A)))))
        (Real.exp (max 4 ((2 * |y|⁻¹) ^ 2)))))
  let T₀ : ℝ := max T₀_base (max T₀_I2 (max T₀_I4 (max T₀_I3 (max T₀_J1 (max T₀_J2 T₀_J3)))))
  have hT₀_10y : 10 * (|y| + 1) ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le (by positivity) hT₀_10y
  let C_tot : ℝ := C_I1 + C_I2 + C_I4 + C_I3 + C_J1 + C_J2 + C_J3 + 2
  refine ⟨T₀, hT₀_pos, C_tot, by positivity,
    fun T₁ T₂ p hT₁ h12 h21 hp hp_lo hp_hi ↦ ?_⟩
  set Tbf := midHeight T₁ T₂
  set Delta := deltaSpan T₁ T₂
  set L_scale := subExpScale Tbf
  have hT₁_10y : 10 * (|y| + 1) ≤ T₁ := hT₀_10y.trans hT₁.le
  have hT₁_10 : 10 ≤ T₁ := by linarith [abs_nonneg y]
  have hTbf_gt_T₁ : T₁ < Tbf := by dsimp only [Tbf]; rw [midHeight_eq]; linarith
  have hT₀_lt_Tbf : T₀ < Tbf := hT₁.trans hTbf_gt_T₁
  have hTbf_exp7 : Real.exp (Real.exp 7) ≤ Tbf :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hT₀_lt_Tbf.le)
  have hTbf_ll : max (Theta ^ 2) (2 * (lam + 1 + A)) ≤ Real.log (Real.log Tbf) :=
    le_log_log_of_exp_exp_le <|
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        ((le_max_left _ _).trans hT₀_lt_Tbf.le)
  have hll_Theta : Theta ^ 2 ≤ Real.log (Real.log Tbf) := (le_max_left _ _).trans hTbf_ll
  have hll_lamA : 2 * (lam + 1 + A) ≤ Real.log (Real.log Tbf) := (le_max_right _ _).trans hTbf_ll
  have hll_y : |y|⁻¹ ≤ Real.log Tbf / Real.log (Real.log Tbf) := by
    have h1 : Real.exp (max 4 ((2 * |y|⁻¹ / 1) ^ 2)) ≤ Tbf := by
      have h2 := ((le_max_right _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans ((le_max_left _ _).trans hT₀_lt_Tbf.le))
      simpa only [div_one] using h2
    simpa only [one_mul] using
      mul_log_div_log_log_ge zero_lt_one (inv_nonneg.mpr (abs_nonneg y)) h1
  have hT₁_gt10 : 10 < T₁ := by
    have hy_pos : 0 < |y| := abs_pos.mpr hy
    nlinarith only [hT₁_10y, hy_pos]
  obtain ⟨T₁', T₂', hT₁1', h12', h2'2, h21', hno0, hsum_eq, hmid_eq, hdelta_diff⟩ :=
    exists_symmetric_zero_free_endpoints y (p : ℝ) 10 T₁ T₂ le_rfl hT₁_gt10 h12 h21
  have hT₁'_10y : 10 * (|y| + 1) ≤ T₁' := by linarith
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  obtain ⟨_, hlogx_lo, _, _, _, _⟩ :=
    log_prime_approx hTheta2 hTbf_exp7 hll_Theta hll_y hp_lo.le hp_hi.le
  have hT₀_I2_le : T₀_I2 ≤ Tbf :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hT₀_lt_Tbf.le
  have hT₀_I4_le : T₀_I4 ≤ Tbf :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hT₀_lt_Tbf.le
  have hT₀_I3_le : T₀_I3 ≤ Tbf :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans
      hT₀_lt_Tbf.le
  have hT₀_J1_le : T₀_J1 ≤ Tbf :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))).trans
      hT₀_lt_Tbf.le
  have hT₀_J2_le : T₀_J2 ≤ Tbf :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans
      hT₀_lt_Tbf.le
  have hT₀_J3_le : T₀_J3 ≤ Tbf :=
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans
      hT₀_lt_Tbf.le
  have hres_id := shiftedZetaZeroSum_eq_contourI_sum hRH hT₁'_10y h12' h21'
    (by rw [hmid_eq]; exact hTbf_exp7) hp_pos (by rw [hmid_eq]; exact hlogx_lo)
    (fun ρ hζ ↦ (hno0 ρ hζ).1) (fun ρ hζ ↦ (hno0 ρ hζ).2)
  have hI1_bd := hI1 T₁' T₂' p hT₁'_10y h12' h21'
    (by rw [hmid_eq]; exact hTbf_exp7) (by rw [hmid_eq]; exact hll_Theta)
    (by rw [hmid_eq]; exact hll_y) hp (by rw [hmid_eq]; exact hp_lo.le)
    (by rw [hmid_eq]; exact hp_hi.le)
  have hI2_bd := hI2 T₁' T₂' (p : ℝ) (by rw [hmid_eq]; exact hT₀_I2_le) hT₁'_10y h12' h21'
    (by rw [hmid_eq]; exact hTbf_exp7) (by rw [hmid_eq]; exact hll_Theta)
    (by rw [hmid_eq]; exact hll_y) (by rw [hmid_eq]; exact hp_lo.le)
    (by rw [hmid_eq]; exact hp_hi.le) (fun ρ hζ ↦ (hno0 ρ hζ).2)
  have hI4_bd := hI4 T₁' T₂' (p : ℝ) (by rw [hmid_eq]; exact hT₀_I4_le) hT₁'_10y h12' h21'
    (by rw [hmid_eq]; exact hTbf_exp7) (by rw [hmid_eq]; exact hll_Theta)
    (by rw [hmid_eq]; exact hll_y) (by rw [hmid_eq]; exact hp_lo.le)
    (by rw [hmid_eq]; exact hp_hi.le) (fun ρ hζ ↦ (hno0 ρ hζ).1)
  have hI3_bd := hI3 T₁' T₂' (p : ℝ) (by rw [hmid_eq]; exact hT₀_I3_le) hT₁'_10y h12' h21'
    (by rw [hmid_eq]; exact hTbf_exp7) (by rw [hmid_eq]; exact hll_Theta)
    (by rw [hmid_eq]; exact hll_y) (by rw [hmid_eq]; exact hp_lo.le)
    (by rw [hmid_eq]; exact hp_hi.le)
  have hJ1_bd := hJ1 T₁' T₂' p (by rw [hmid_eq]; exact hT₀_J1_le) hT₁'_10y h12' h21'
    (by rw [hmid_eq]; exact hTbf_exp7) (by rw [hmid_eq]; exact hll_Theta)
    (by rw [hmid_eq]; exact hll_y) hp (by rw [hmid_eq]; exact hp_lo.le)
    (by rw [hmid_eq]; exact hp_hi.le)
  have hJ2_bd := hJ2 T₁' T₂' p (by rw [hmid_eq]; exact hT₀_J2_le) hT₁'_10y h12' h21'
    (by rw [hmid_eq]; exact hTbf_exp7) (by rw [hmid_eq]; exact hll_Theta)
    (by rw [hmid_eq]; exact hll_y) hp (by rw [hmid_eq]; exact hp_lo.le)
    (by rw [hmid_eq]; exact hp_hi.le)
  have hJ3_bd := hJ3 T₁' T₂' p (by rw [hmid_eq]; exact hT₀_J3_le) hT₁'_10y h12' h21'
    (by rw [hmid_eq]; exact hTbf_exp7) (by rw [hmid_eq]; exact hll_Theta)
    (by rw [hmid_eq]; exact hll_y) hp (by rw [hmid_eq]; exact hp_lo.le)
    (by rw [hmid_eq]; exact hp_hi.le)
  rw [hmid_eq] at hI1_bd hI2_bd hI4_bd hI3_bd hJ1_bd hJ2_bd hJ3_bd
  obtain ⟨hlog1096, hll7, hT65536⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf_exp7
  obtain ⟨hL_gt1, hlog_le_L, _, _⟩ := subExpScale_bounds hTbf_exp7
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf_exp7
  have hL_pos : 0 < L_scale := lt_of_lt_of_le zero_lt_one hL_gt1.le
  have hlogTbf_pos : 0 < Real.log Tbf := by linarith
  have hll_pos : 0 < Real.log (Real.log Tbf) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.log (Real.log Tbf)) := Real.sqrt_pos.mpr hll_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (Real.log Tbf)) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ Real.log (Real.log Tbf))
  have hsqrt_le_ll : Real.sqrt (Real.log (Real.log Tbf)) ≤ Real.log (Real.log Tbf) := by
    calc Real.sqrt (Real.log (Real.log Tbf))
        ≤ Real.sqrt (Real.log (Real.log Tbf)) * Real.sqrt (Real.log (Real.log Tbf)) :=
          le_mul_of_one_le_right hsqrt_pos.le hsqrt_ge1
      _ = Real.log (Real.log Tbf) := Real.mul_self_sqrt hll_pos.le
  have hll_le_l : Real.log (Real.log Tbf) ≤ Real.log Tbf := by
    linarith [Real.log_le_sub_one_of_pos hlogTbf_pos]
  have hone_le_l_div_sqrt : 1 ≤ Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) :=
    (one_le_div hsqrt_pos).mpr (hsqrt_le_ll.trans hll_le_l)
  set Delta' := deltaSpan T₁' T₂'
  have hDelta'_pos : 0 < Delta' := by dsimp only [Delta']; rw [deltaSpan_eq]; linarith
  have hDelta'_le : Delta' ≤ Delta := by
    dsimp only [Delta', Delta]; rw [deltaSpan_eq, deltaSpan_eq]; linarith
  have hDelta_pos : 0 < Delta := hDelta'_pos.trans_le hDelta'_le
  set E₁ : ℝ := Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))
  set E₂ : ℝ := Tbf * L_scale ^ (-A)
  have hE₁_nn : 0 ≤ E₁ := by dsimp [E₁]; positivity
  have hE₂_nn : 0 ≤ E₂ := by dsimp [E₂]; positivity
  have hDelta'_le_E₁ : Delta' ≤ E₁ := by
    calc Delta' ≤ Delta := hDelta'_le
      _ ≤ Delta * (Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) :=
          le_mul_of_one_le_right hDelta_pos.le hone_le_l_div_sqrt
      _ = E₁ := by dsimp [E₁]; ring
  have hDelta'_ll_le_E₁ : Delta' * Real.log Tbf / Real.log (Real.log Tbf) ≤ E₁ := by
    dsimp [E₁]
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul hDelta'_le
      (div_le_div_of_nonneg_left hlogTbf_pos.le hsqrt_pos hsqrt_le_ll)
      (by positivity) hDelta_pos.le
  have hDelta'_sqrt_le_E₁ : Delta' * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) ≤ E₁ := by
    dsimp [E₁]; gcongr
  have hL_Θ1 : L_scale ^ (-Theta + 1) ≤ L_scale ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
  have hL_Θ2 : L_scale ^ (-Theta + 2) ≤ L_scale ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
  have hL_Θlam : L_scale ^ (-Theta + lam + 1) ≤ L_scale ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
  have hL_Θ4 : L_scale ^ (-Theta / 4) ≤ L_scale ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
  have hL_pow_lam : L_scale ^ (lam + 1 + A) ≤ Tbf ^ (1 / 2 : ℝ) := by
    have hhalf_ratio : (lam + 1 + A) / Real.log (Real.log Tbf) ≤ 1 / 2 := by
      rw [div_le_iff₀ hll_pos]; linarith
    dsimp only [L_scale]; rw [subExpScale_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
      Real.rpow_def_of_pos hTbf_pos]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log Tbf / Real.log (Real.log Tbf) * (lam + 1 + A)
        = Real.log Tbf * ((lam + 1 + A) / Real.log (Real.log Tbf)) := by ring
      _ ≤ Real.log Tbf * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hhalf_ratio hlogTbf_pos.le
  have hT_half_E₂ : Tbf ^ (1 / 2 : ℝ) * L_scale ^ (lam + 1) ≤ E₂ := by
    calc Tbf ^ (1 / 2 : ℝ) * L_scale ^ (lam + 1)
        = (Tbf ^ (1 / 2 : ℝ) * L_scale ^ (lam + 1 + A)) * L_scale ^ (-A) := by
          rw [mul_assoc, ← Real.rpow_add hL_pos]; congr 2; ring
      _ ≤ (Tbf ^ (1 / 2 : ℝ) * Tbf ^ (1 / 2 : ℝ)) * L_scale ^ (-A) := by gcongr
      _ = E₂ := by
          dsimp [E₂]; rw [← Real.rpow_add hTbf_pos]; norm_num
  have hone_le_E₂ : 1 ≤ E₂ := by
    have hL_A_le : L_scale ^ A ≤ Tbf := by
      have h1 : L_scale ^ A ≤ L_scale ^ (lam + 1 + A) :=
        Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
      have h3 : Tbf ^ (1 / 2 : ℝ) ≤ Tbf :=
        Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
      exact h1.trans (hL_pow_lam.trans h3)
    calc (1 : ℝ) = L_scale ^ A * L_scale ^ (-A) := by
          rw [← Real.rpow_add hL_pos, add_neg_cancel, Real.rpow_zero]
      _ ≤ E₂ := mul_le_mul_of_nonneg_right hL_A_le (Real.rpow_nonneg hL_pos.le _)
  let M : ℝ → ℂ := fun d ↦
    (1 / (2 * Real.pi) : ℂ) * ((p : ℂ) ^ (-(y : ℂ) * Complex.I) - 1) *
      (d : ℂ) * (Real.log Tbf : ℂ)
  have hM_split : M Delta' =
      (-(Delta' / (2 * Real.pi) : ℂ) * (Real.log Tbf : ℂ)) +
        ((p : ℂ) ^ (-(y : ℂ) * Complex.I) / (2 * (Real.pi : ℂ)) *
          (Delta' : ℂ) * (Real.log Tbf : ℂ)) := by
    dsimp [M]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi_ne]
    ring
  have hM_diff : ‖M Delta' - M Delta‖ ≤ 2 * E₂ := by
    have heq : M Delta' - M Delta =
        (1 / (2 * Real.pi) : ℂ) * ((p : ℂ) ^ (-(y : ℂ) * Complex.I) - 1) *
          (((Delta' - Delta) * Real.log Tbf : ℝ) : ℂ) := by
      dsimp [M]; push_cast; ring
    have hpref_norm : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      rw [show (1 / (2 * Real.pi) : ℂ) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (div_nonneg zero_le_one h2pi_pos.le),
        div_le_one h2pi_pos]
      linarith [Real.two_le_pi]
    have hp_norm : ‖(p : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_natCast_cpow_of_pos hp.pos, norm_one]
      simp only [neg_mul, neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, neg_zero, Real.rpow_zero]
      norm_num
    have hlog_div : |Delta' - Delta| * |Real.log Tbf| ≤ 1 := by
      have hlog_bd : |Real.log Tbf| ≤ Tbf + 1 := by
        rw [abs_of_pos hlogTbf_pos]
        linarith [Real.log_le_sub_one_of_pos hTbf_pos]
      calc |Delta' - Delta| * |Real.log Tbf|
          ≤ (1 / (Tbf + 1)) * (Tbf + 1) := mul_le_mul hdelta_diff hlog_bd (abs_nonneg _)
            (div_nonneg zero_le_one (by linarith))
        _ = 1 := by field_simp [show Tbf + 1 ≠ 0 by linarith]
    rw [heq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖(p : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖ *
            (|Delta' - Delta| * |Real.log Tbf|)
        ≤ 1 * 2 * 1 := by gcongr
      _ = 2 := by ring
      _ ≤ 2 * E₂ := by linarith [hone_le_E₂]
  have hI1_e : ‖contourI1 y (p : ℝ) T₁' T₂' -
        (-(Delta' / (2 * Real.pi) : ℂ) * (Real.log Tbf : ℂ))‖ ≤
      C_I1 * (E₁ + E₂) :=
    hI1_bd.trans (mul_le_mul_of_nonneg_left (add_le_add hDelta'_sqrt_le_E₁
      (mul_le_mul_of_nonneg_left hL_Θ1 hTbf_pos.le)) hC_I1.le)
  have hI2_e : ‖contourI2 y (p : ℝ) T₁' T₂'‖ ≤ C_I2 * (E₁ + E₂) :=
    hI2_bd.trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left hL_Θlam hTbf_pos.le]) hC_I2.le)
  have hI4_e : ‖contourI4 y (p : ℝ) T₁' T₂'‖ ≤ C_I4 * (E₁ + E₂) :=
    hI4_bd.trans (mul_le_mul_of_nonneg_left
      (by linarith [mul_le_mul_of_nonneg_left hL_Θlam hTbf_pos.le]) hC_I4.le)
  have hI3_e : ‖contourI3 y (p : ℝ) T₁' T₂' -
        (contourJ1 y (p : ℝ) T₁' T₂' + contourJ2 y (p : ℝ) T₁' T₂' +
          contourJ3 y (p : ℝ) T₁' T₂')‖ ≤
      C_I3 * (E₁ + E₂) :=
    hI3_bd.trans (mul_le_mul_of_nonneg_left (by linarith [hT_half_E₂]) hC_I3.le)
  have hJ1_e : ‖contourJ1 y (p : ℝ) T₁' T₂'‖ ≤ C_J1 * (E₁ + E₂) :=
    hJ1_bd.trans (mul_le_mul_of_nonneg_left (add_le_add hDelta'_ll_le_E₁
      (mul_le_mul_of_nonneg_left hL_Θ4 hTbf_pos.le)) hC_J1.le)
  have hJ2_e : ‖contourJ2 y (p : ℝ) T₁' T₂'‖ ≤ C_J2 * (E₁ + E₂) :=
    hJ2_bd.trans (mul_le_mul_of_nonneg_left (add_le_add hDelta'_le_E₁
      (mul_le_mul_of_nonneg_left hL_Θ1 hTbf_pos.le)) hC_J2.le)
  have hJ3_e : ‖contourJ3 y (p : ℝ) T₁' T₂' -
        ((p : ℂ) ^ (-(y : ℂ) * Complex.I) / (2 * (Real.pi : ℂ)) *
          (Delta' : ℂ) * (Real.log Tbf : ℂ))‖ ≤
      C_J3 * (E₁ + E₂) :=
    hJ3_bd.trans (mul_le_mul_of_nonneg_left (add_le_add hDelta'_le_E₁
      (mul_le_mul_of_nonneg_left hL_Θ2 hTbf_pos.le)) hC_J3.le)
  have hdecomp : shiftedZetaZeroSum y (p : ℝ) T₁ T₂ - M Delta =
      (contourI1 y (p : ℝ) T₁' T₂' - (-(Delta' / (2 * Real.pi) : ℂ) * (Real.log Tbf : ℂ))) +
        contourI2 y (p : ℝ) T₁' T₂' +
        contourI4 y (p : ℝ) T₁' T₂' +
        (contourI3 y (p : ℝ) T₁' T₂' -
          (contourJ1 y (p : ℝ) T₁' T₂' + contourJ2 y (p : ℝ) T₁' T₂' +
            contourJ3 y (p : ℝ) T₁' T₂')) +
        contourJ1 y (p : ℝ) T₁' T₂' +
        contourJ2 y (p : ℝ) T₁' T₂' +
        (contourJ3 y (p : ℝ) T₁' T₂' -
          ((p : ℂ) ^ (-(y : ℂ) * Complex.I) / (2 * (Real.pi : ℂ)) *
            (Delta' : ℂ) * (Real.log Tbf : ℂ))) +
        (M Delta' - M Delta) := by
    rw [← hsum_eq, hres_id, hM_split]; ring
  rw [hdecomp]
  have htri : ‖(contourI1 y (p : ℝ) T₁' T₂' -
          (-(Delta' / (2 * Real.pi) : ℂ) * (Real.log Tbf : ℂ))) +
        contourI2 y (p : ℝ) T₁' T₂' + contourI4 y (p : ℝ) T₁' T₂' +
        (contourI3 y (p : ℝ) T₁' T₂' -
          (contourJ1 y (p : ℝ) T₁' T₂' + contourJ2 y (p : ℝ) T₁' T₂' +
            contourJ3 y (p : ℝ) T₁' T₂')) +
        contourJ1 y (p : ℝ) T₁' T₂' + contourJ2 y (p : ℝ) T₁' T₂' +
        (contourJ3 y (p : ℝ) T₁' T₂' -
          ((p : ℂ) ^ (-(y : ℂ) * Complex.I) / (2 * (Real.pi : ℂ)) *
            (Delta' : ℂ) * (Real.log Tbf : ℂ))) +
        (M Delta' - M Delta)‖ ≤
      ‖contourI1 y (p : ℝ) T₁' T₂' - (-(Delta' / (2 * Real.pi) : ℂ) * (Real.log Tbf : ℂ))‖ +
        ‖contourI2 y (p : ℝ) T₁' T₂'‖ + ‖contourI4 y (p : ℝ) T₁' T₂'‖ +
        ‖contourI3 y (p : ℝ) T₁' T₂' -
          (contourJ1 y (p : ℝ) T₁' T₂' + contourJ2 y (p : ℝ) T₁' T₂' +
            contourJ3 y (p : ℝ) T₁' T₂')‖ +
        ‖contourJ1 y (p : ℝ) T₁' T₂'‖ + ‖contourJ2 y (p : ℝ) T₁' T₂'‖ +
        ‖contourJ3 y (p : ℝ) T₁' T₂' -
          ((p : ℂ) ^ (-(y : ℂ) * Complex.I) / (2 * (Real.pi : ℂ)) *
            (Delta' : ℂ) * (Real.log Tbf : ℂ))‖ +
        ‖M Delta' - M Delta‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_add_le _ _
  calc _ ≤ C_I1 * (E₁ + E₂) + C_I2 * (E₁ + E₂) + C_I4 * (E₁ + E₂) + C_I3 * (E₁ + E₂) +
          C_J1 * (E₁ + E₂) + C_J2 * (E₁ + E₂) + C_J3 * (E₁ + E₂) + 2 * E₂ := by
        linarith only [htri, hI1_e, hI2_e, hI4_e, hI3_e, hJ1_e, hJ2_e, hJ3_e, hM_diff]
    _ ≤ C_tot * (E₁ + E₂) := by
        dsimp [C_tot]; nlinarith only [hE₁_nn, hE₂_nn]

/-! ### Section 3: Proof of Lemma 2.1 (`exists_prime_in_exp_range_norm_sub_one_gt`) -/

private lemma exists_prime_in_Ioo_mul {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      ∃ p : ℕ, p.Prime ∧ a * t < (p : ℝ) ∧ (p : ℝ) < b * t := by
  let b' : ℝ := (a + b) / 2
  have hab' : a < b' := by dsimp [b']; linarith
  have hb'b : b' < b := by dsimp [b']; linarith
  let ε : ℝ := (b' - a) / (2 * (a + b'))
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hab') (by linarith)
  have h_o : (fun x : ℝ ↦ Chebyshev.theta x - x) =o[atTop] (fun x : ℝ ↦ x) :=
    ArithmeticFunction.theta_isEquivalent_id.isLittleO
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h_o.bound hε_pos)
  let T₀ : ℝ := max 1 (max (X₀ / a) (X₀ / b'))
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨T₀, hT₀_pos, fun t ht ↦ ?_⟩
  have ht_ge1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have hat_ge : X₀ ≤ a * t := by
    have h1 : X₀ / a ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
    exact ((div_le_iff₀ ha).mp h1).trans_eq (mul_comm t a)
  have hb't_ge : X₀ ≤ b' * t := by
    have h1 : X₀ / b' ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
    exact ((div_le_iff₀ (by linarith : 0 < b')).mp h1).trans_eq (mul_comm t b')
  have hbd_a : |Chebyshev.theta (a * t) - a * t| ≤ ε * (a * t) := by
    have h1 := hX₀ (a * t) hat_ge
    simpa only [Real.norm_eq_abs, abs_of_pos (mul_pos ha ht_pos)] using h1
  have hbd_b' : |Chebyshev.theta (b' * t) - b' * t| ≤ ε * (b' * t) := by
    have h1 := hX₀ (b' * t) hb't_ge
    simpa only [Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith : 0 < b') ht_pos)] using h1
  have hθ_a : Chebyshev.theta (a * t) ≤ (1 + ε) * (a * t) := by
    linarith [(abs_le.mp hbd_a).2]
  have hθ_b' : (1 - ε) * (b' * t) ≤ Chebyshev.theta (b' * t) := by
    linarith [(abs_le.mp hbd_b').1]
  have hgap : (1 + ε) * a < (1 - ε) * b' := by
    have hε_eq : ε * (a + b') = (b' - a) / 2 := by
      dsimp [ε]
      have hne : a + b' ≠ 0 := by linarith
      field_simp [hne]
    linarith [hε_eq]
  have hθ_lt : Chebyshev.theta (a * t) < Chebyshev.theta (b' * t) := by
    have h1 : (1 + ε) * (a * t) < (1 - ε) * (b' * t) := by
      calc (1 + ε) * (a * t) = ((1 + ε) * a) * t := by ring
        _ < ((1 - ε) * b') * t := mul_lt_mul_of_pos_right hgap ht_pos
        _ = (1 - ε) * (b' * t) := by ring
    linarith
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE] at hθ_lt
  have hnot_sub : ¬ (Nat.primesLE ⌊b' * t⌋₊ ⊆ Nat.primesLE ⌊a * t⌋₊) := by
    intro hsub
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ ↦ Real.log_natCast_nonneg p)
    linarith
  obtain ⟨p, hp_mem, hp_not⟩ := Finset.not_subset.mp hnot_sub
  rw [Nat.mem_primesLE] at hp_mem hp_not
  obtain ⟨hp_le, hp_prime⟩ := hp_mem
  have hp_gt : ⌊a * t⌋₊ < p := by
    by_contra hle; exact hp_not ⟨not_lt.mp hle, hp_prime⟩
  have hlo : a * t < (p : ℝ) := by
    have h1 : a * t < (⌊a * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (a * t)
    have h2 : (⌊a * t⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt
    linarith
  have hhi : (p : ℝ) < b * t := by
    have h1 : (p : ℝ) ≤ b' * t := (Nat.le_floor_iff (mul_pos (by linarith) ht_pos).le).mp hp_le
    exact h1.trans_lt (mul_lt_mul_of_pos_right hb'b ht_pos)
  exact ⟨p, hp_prime, hlo, hhi⟩

private lemma norm_rpow_neg_mul_I_sub_one_gt_sqrt_two {y β : ℝ} (hy : y ≠ 0)
    (hlo : (Real.exp (Real.pi / (4 * |y|))) ^ 2 < β)
    (hhi : β < (Real.exp (Real.pi / (4 * |y|))) ^ 4) :
    Real.sqrt 2 < ‖(β : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖ := by
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  have hβ_pos : 0 < β := lt_of_le_of_lt (sq_nonneg _) hlo
  let θ : ℝ := -(y * Real.log β)
  have hcpow : (β : ℂ) ^ (-(y : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hβ_pos.ne'),
      ← Complex.ofReal_log hβ_pos.le]
    dsimp [θ]; push_cast; ring_nf
  have hsq2 : (Real.exp (Real.pi / (4 * |y|))) ^ 2 = Real.exp (Real.pi / (2 * |y|)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsq4 : (Real.exp (Real.pi / (4 * |y|))) ^ 4 = Real.exp (Real.pi / |y|) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hlog_lo : Real.pi / (2 * |y|) < Real.log β := by
    rw [hsq2] at hlo
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlo
  have hlog_hi : Real.log β < Real.pi / |y| := by
    rw [hsq4] at hhi
    simpa [Real.log_exp] using Real.log_lt_log hβ_pos hhi
  have hlog_pos : 0 < Real.log β := lt_trans (by positivity) hlog_lo
  have hθ_abs : |θ| = |y| * Real.log β := by
    dsimp [θ]; rw [abs_neg, abs_mul, abs_of_pos hlog_pos]
  have hθ_lo : Real.pi / 2 < |θ| := by
    rw [hθ_abs]
    have h1 := mul_lt_mul_of_pos_left hlog_lo hy_pos
    simpa [show |y| * (Real.pi / (2 * |y|)) = Real.pi / 2 by field_simp [hy_pos.ne']] using h1
  have hθ_hi : |θ| < Real.pi := by
    rw [hθ_abs]
    have h1 := mul_lt_mul_of_pos_left hlog_hi hy_pos
    simpa [show |y| * (Real.pi / |y|) = Real.pi by field_simp [hy_pos.ne']] using h1
  have hcos_neg : Real.cos θ < 0 := by
    rw [← Real.cos_abs θ, ← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg θ, hθ_hi.le⟩ hθ_lo
  let z : ℂ := (β : ℂ) ^ (-(y : ℂ) * Complex.I) - 1
  have hz_eq : z = ((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    dsimp [z]; rw [hcpow, Complex.exp_ofReal_mul_I]; push_cast; ring
  have hz_re : z.re = Real.cos θ - 1 := by
    rw [hz_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have hz_im : z.im = Real.sin θ := by
    rw [hz_eq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero]
  have hnorm_sq : ‖z‖ ^ 2 = 2 - 2 * Real.cos θ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re, hz_im]
    have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq θ
    linarith
  have hlt_sq : (Real.sqrt 2) ^ 2 < ‖z‖ ^ 2 := by
    rw [Real.sq_sqrt (by norm_num), hnorm_sq]; linarith
  have h_pos : Real.sqrt 2 < ‖z‖ := by
    by_contra hle; push Not at hle
    have hsq := pow_le_pow_left₀ (norm_nonneg z) hle 2
    linarith
  exact h_pos

/-- Unconditional existence of a prime `p ∈ (t, exp (π / |y|) * t)` with
`‖p ^ (-i * y) - 1‖ > 1 / √2` (`Lemma 2.1`). -/
theorem exists_prime_in_exp_range_norm_sub_one_gt {y : ℝ} (hy : y ≠ 0) :
    ∃ T₀ > 0, ∀ t : ℝ, T₀ ≤ t →
      ∃ p : ℕ, p.Prime ∧ t < (p : ℝ) ∧ (p : ℝ) < Real.exp (Real.pi / |y|) * t ∧
        1 / Real.sqrt 2 < ‖(p : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖ := by
  let α : ℝ := Real.exp (Real.pi / (4 * |y|))
  have hα_gt1 : 1 < α := Real.one_lt_exp_iff.mpr (div_pos Real.pi_pos (by positivity))
  have hα_pow4 : α ^ 4 = Real.exp (Real.pi / |y|) := by
    dsimp [α]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hα34 : α ^ 3 < α ^ 4 := by
    rw [show α ^ 4 = α ^ 3 * α by ring]
    exact lt_mul_of_one_lt_right (pow_pos (by linarith) 3) hα_gt1
  obtain ⟨T₁, hT₁_pos, hP₁⟩ := exists_prime_in_Ioo_mul zero_lt_one hα_gt1
  obtain ⟨T₂, hT₂_pos, hP₂⟩ := exists_prime_in_Ioo_mul (pow_pos (by linarith) 3) hα34
  refine ⟨max T₁ T₂, lt_of_lt_of_le hT₁_pos (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le hT₁_pos (le_max_left _ _)) ht
  obtain ⟨p₁, hp₁, hp₁_lo, hp₁_hi⟩ := hP₁ t ((le_max_left _ _).trans ht)
  obtain ⟨p₂, hp₂, hp₂_lo, hp₂_hi⟩ := hP₂ t ((le_max_right _ _).trans ht)
  rw [one_mul] at hp₁_lo
  have hp₁_pos : (0 : ℝ) < p₁ := Nat.cast_pos.mpr hp₁.pos
  have hβ_lo : α ^ 2 < (p₂ : ℝ) / (p₁ : ℝ) := by
    rw [lt_div_iff₀ hp₁_pos]
    calc α ^ 2 * (p₁ : ℝ) < α ^ 2 * (α * t) := mul_lt_mul_of_pos_left hp₁_hi (by positivity)
      _ = α ^ 3 * t := by ring
      _ < (p₂ : ℝ) := hp₂_lo
  have hβ_hi : (p₂ : ℝ) / (p₁ : ℝ) < α ^ 4 := by
    rw [div_lt_iff₀ hp₁_pos]
    calc (p₂ : ℝ) < α ^ 4 * t := hp₂_hi
      _ < α ^ 4 * (p₁ : ℝ) := mul_lt_mul_of_pos_left hp₁_lo (by positivity)
  have hβ_norm := norm_rpow_neg_mul_I_sub_one_gt_sqrt_two hy hβ_lo hβ_hi
  have hdiff_eq : (p₂ : ℂ) ^ (-(y : ℂ) * Complex.I) - (p₁ : ℂ) ^ (-(y : ℂ) * Complex.I) =
      (p₁ : ℂ) ^ (-(y : ℂ) * Complex.I) *
        ((((p₂ : ℝ) / (p₁ : ℝ) : ℝ) : ℂ) ^ (-(y : ℂ) * Complex.I) - 1) := by
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    have hp₁_ne : (p₁ : ℂ) ^ (-(y : ℂ) * Complex.I) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hp₁.ne_zero))
    rw [mul_sub, mul_div_cancel₀ _ hp₁_ne, mul_one]
  have hp₁_unit : ‖(p₁ : ℂ) ^ (-(y : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp₁.pos]
    simp only [neg_mul, neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, neg_zero, Real.rpow_zero]
  have hdiff_gt : Real.sqrt 2 <
      ‖(p₂ : ℂ) ^ (-(y : ℂ) * Complex.I) - (p₁ : ℂ) ^ (-(y : ℂ) * Complex.I)‖ := by
    rwa [hdiff_eq, norm_mul, hp₁_unit, one_mul]
  have htri : ‖(p₂ : ℂ) ^ (-(y : ℂ) * Complex.I) - (p₁ : ℂ) ^ (-(y : ℂ) * Complex.I)‖ ≤
      ‖(p₂ : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖ +
        ‖(p₁ : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖ := by
    rw [show (p₂ : ℂ) ^ (-(y : ℂ) * Complex.I) - (p₁ : ℂ) ^ (-(y : ℂ) * Complex.I) =
      ((p₂ : ℂ) ^ (-(y : ℂ) * Complex.I) - 1) -
        ((p₁ : ℂ) ^ (-(y : ℂ) * Complex.I) - 1) by ring]
    exact norm_sub_le _ _
  have hsum_gt : 2 / Real.sqrt 2 <
      ‖(p₂ : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖ +
        ‖(p₁ : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖ := by
    have h2eq : 2 / Real.sqrt 2 = Real.sqrt 2 := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs]
      exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
    linarith [h2eq]
  by_cases h1 : 1 / Real.sqrt 2 < ‖(p₁ : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖
  · refine ⟨p₁, hp₁, hp₁_lo, ?_, h1⟩
    have hα_lt4 : α < α ^ 4 := by
      have h14 : (1 : ℝ) < α ^ 3 := one_lt_pow₀ hα_gt1 (by norm_num)
      calc α = α * 1 := (mul_one α).symm
        _ < α * α ^ 3 := mul_lt_mul_of_pos_left h14 (by linarith)
        _ = α ^ 4 := by ring
    exact hp₁_hi.trans (by rw [← hα_pow4]; exact mul_lt_mul_of_pos_right hα_lt4 ht_pos)
  · push Not at h1
    have h2 : 1 / Real.sqrt 2 < ‖(p₂ : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖ := by
      linarith [show 2 / Real.sqrt 2 = 2 * (1 / Real.sqrt 2) by ring]
    refine ⟨p₂, hp₂, ?_, ?_, h2⟩
    · have h13 : 1 < α ^ 3 := one_lt_pow₀ hα_gt1 (by norm_num)
      calc t = 1 * t := (one_mul t).symm
        _ < α ^ 3 * t := mul_lt_mul_of_pos_right h13 ht_pos
        _ < (p₂ : ℝ) := hp₂_lo
    · rwa [← hα_pow4]

/-! ### Section 4: Proof of Theorem 1.1 (`exists_critical_zero_nonvanishing_shift_short_interval`)
-/

/-- Existence of a critical zero `1/2 + i γ` in `[T, T * (1 + T ^ (-C / log log T))]` such that
`ζ(1/2 + i (γ + y)) ≠ 0` (`Theorem 1.1`). -/
theorem exists_critical_zero_nonvanishing_shift_short_interval (hRH : RiemannHypothesis)
    {y C : ℝ} (hy : y ≠ 0) (hC : 0 < C) :
    ∃ T_star > 0, ∀ T : ℝ, T_star ≤ T →
      let eps : ℝ := T ^ (-C / Real.log (Real.log T))
      ∃ γ : ℝ, T ≤ γ ∧ γ ≤ T * (1 + eps) ∧
        riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0 ∧
        riemannZeta ((1 / 2 : ℂ) + ((γ + y : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨Theta, hTheta_pos, hasymp⟩ :=
    shiftedZetaZeroSum_prime_range_asymptotic hRH (2 * C) (by positivity)
  obtain ⟨T₀_m, hT₀_m, C_m, hC_m, hmain⟩ := hasymp y hy
  obtain ⟨T₀_p, hT₀_p, hprime⟩ := exists_prime_in_exp_range_norm_sub_one_gt hy
  let K_err : ℝ := Real.log (8 * Real.pi * Real.sqrt 2 * C_m + 2)
  have hK_err_pos : 0 < K_err :=
    Real.log_pos (by linarith [show 0 < 8 * Real.pi * Real.sqrt 2 * C_m by positivity])
  let T_ll_req : ℝ := Real.exp (Real.exp ((4 * Real.pi * Real.sqrt 2 * C_m + 1) ^ 2))
  let T_eps_req : ℝ := Real.exp (max 4 ((2 * Real.log 2 / C) ^ 2))
  let T_K_req : ℝ := Real.exp (max 4 ((2 * K_err / (C / 3)) ^ 2))
  let T_star : ℝ := max (T₀_m + 1)
    (max (max (T₀_p ^ 2) (Real.exp (Real.exp 7)))
      (max (Real.exp (Real.exp (2 * Theta))) (max T_ll_req (max T_eps_req T_K_req))))
  have hT_star_pos : 0 < T_star := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨T_star, hT_star_pos, fun T hT ↦ ?_⟩
  let eps : ℝ := T ^ (-C / Real.log (Real.log T))
  have hT_pos : 0 < T := lt_of_lt_of_le hT_star_pos hT
  have hT₀m_le : T₀_m + 1 ≤ T := (le_max_left _ _).trans hT
  have hT_r1 : max (max (T₀_p ^ 2) (Real.exp (Real.exp 7)))
      (max (Real.exp (Real.exp (2 * Theta))) (max T_ll_req (max T_eps_req T_K_req))) ≤ T :=
    (le_max_right _ _).trans hT
  have hT_p_sq : T₀_p ^ 2 ≤ T :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hT_r1
  have hT_exp7 : Real.exp (Real.exp 7) ≤ T :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hT_r1
  have hT_r2 : max (Real.exp (Real.exp (2 * Theta)))
      (max T_ll_req (max T_eps_req T_K_req)) ≤ T :=
    (le_max_right _ _).trans hT_r1
  have hT_2Theta : Real.exp (Real.exp (2 * Theta)) ≤ T :=
    (le_max_left _ _).trans hT_r2
  have hT_r3 : max T_ll_req (max T_eps_req T_K_req) ≤ T :=
    (le_max_right _ _).trans hT_r2
  have hT_ll : T_ll_req ≤ T := (le_max_left _ _).trans hT_r3
  have hT_eps : T_eps_req ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_r3
  have hT_K : T_K_req ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT_r3
  obtain ⟨hlogT_1089, hllT_7, hT_65536⟩ := log_log_ge_seven_of_exp_exp_seven_le hT_exp7
  have hlogT_pos : 0 < Real.log T := by linarith
  have hllT_pos : 0 < Real.log (Real.log T) := by linarith
  have heps_eq : eps = Real.exp (-(C * (Real.log T / Real.log (Real.log T)))) := by
    dsimp [eps]; rw [Real.rpow_def_of_pos hT_pos]; congr 1; ring
  have heps_pos : 0 < eps := by rw [heps_eq]; exact Real.exp_pos _
  have heps_le_half : eps ≤ 1 / 2 := by
    have hlog2_le : Real.log 2 ≤ C * (Real.log T / Real.log (Real.log T)) :=
      mul_log_div_log_log_ge hC (Real.log_nonneg (by norm_num)) hT_eps
    rw [heps_eq]
    calc Real.exp (-(C * (Real.log T / Real.log (Real.log T))))
        ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  let T₁ : ℝ := T
  let T₂ : ℝ := T * (1 + eps)
  let Tbf : ℝ := midHeight T₁ T₂
  let Delta : ℝ := deltaSpan T₁ T₂
  let L_scale : ℝ := subExpScale Tbf
  have hT₀_lt_T₁ : T₀_m < T₁ := by dsimp [T₁]; linarith
  have h12 : T₁ < T₂ := by
    dsimp [T₁, T₂]; nlinarith only [hT_pos, heps_pos]
  have h21 : T₂ < 2 * T₁ := by
    dsimp [T₁, T₂]; nlinarith only [hT_pos, heps_le_half]
  have hDelta_eq : Delta = T * eps := by
    dsimp only [Delta]; rw [deltaSpan_eq]; dsimp only [T₁, T₂]; ring
  have hDelta_pos : 0 < Delta := by rw [hDelta_eq]; positivity
  have hT_le_Tbf : T ≤ Tbf := by
    dsimp only [Tbf]; rw [midHeight_eq]; dsimp only [T₁, T₂]; nlinarith only [hT_pos, heps_pos]
  have hTbf_le_2T : Tbf ≤ 2 * T := by
    dsimp only [Tbf]; rw [midHeight_eq]; dsimp only [T₁, T₂]; nlinarith only [hT_pos, heps_le_half]
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le hT_pos hT_le_Tbf
  have hlogT_le_Tbf : Real.log T ≤ Real.log Tbf := Real.log_le_log hT_pos hT_le_Tbf
  have hlogTbf_le_2T : Real.log Tbf ≤ 2 * Real.log T := by
    have h1 : Real.log Tbf ≤ Real.log (2 * T) := Real.log_le_log hTbf_pos hTbf_le_2T
    rw [Real.log_mul (by norm_num) hT_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hllTbf_le : Real.log (Real.log Tbf) ≤ (3 / 2 : ℝ) * Real.log (Real.log T) := by
    have h1 : Real.log (Real.log Tbf) ≤ Real.log (2 * Real.log T) :=
      Real.log_le_log (by linarith) hlogTbf_le_2T
    rw [Real.log_mul (by norm_num) hlogT_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hllTbf_pos : 0 < Real.log (Real.log Tbf) := by
    have h1 : Real.log (Real.log T) ≤ Real.log (Real.log Tbf) :=
      Real.log_le_log hlogT_pos hlogT_le_Tbf
    linarith
  have hL_2C : L_scale ^ (-(2 * C)) ≤
      eps * Real.exp (-(C / 3 * (Real.log T / Real.log (Real.log T)))) := by
    have hratio : (4 / 3 : ℝ) * (Real.log T / Real.log (Real.log T)) ≤
        2 * (Real.log Tbf / Real.log (Real.log Tbf)) := by
      have hdiv : Real.log T / ((3 / 2 : ℝ) * Real.log (Real.log T)) ≤
          Real.log Tbf / Real.log (Real.log Tbf) :=
        div_le_div₀ (by linarith) hlogT_le_Tbf hllTbf_pos hllTbf_le
      calc (4 / 3 : ℝ) * (Real.log T / Real.log (Real.log T))
          = 2 * (Real.log T / ((3 / 2 : ℝ) * Real.log (Real.log T))) := by ring
        _ ≤ 2 * (Real.log Tbf / Real.log (Real.log Tbf)) := by gcongr
    have hexp_eq : L_scale ^ (-(2 * C)) =
        Real.exp (-(2 * C * (Real.log Tbf / Real.log (Real.log Tbf)))) := by
      dsimp only [L_scale]; rw [subExpScale_eq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1; ring
    rw [hexp_eq, heps_eq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith only [hC, hratio]
  have hTL_bd : Tbf * L_scale ^ (-(2 * C)) ≤
      2 * Delta * Real.exp (-(C / 3 * (Real.log T / Real.log (Real.log T)))) := by
    calc Tbf * L_scale ^ (-(2 * C))
        ≤ (2 * T) * (eps * Real.exp (-(C / 3 * (Real.log T / Real.log (Real.log T))))) :=
          mul_le_mul hTbf_le_2T hL_2C (Real.rpow_nonneg (Real.exp_pos _).le _) (by positivity)
      _ = 2 * Delta * Real.exp (-(C / 3 * (Real.log T / Real.log (Real.log T)))) := by
          rw [hDelta_eq]; ring
  have hlow_ge_Tp : T₀_p ≤ primeScaleLower Tbf Theta := by
    have h2Theta_ll : 2 * Theta ≤ Real.log (Real.log Tbf) :=
      (le_log_log_of_exp_exp_le hT_2Theta).trans (Real.log_le_log hlogT_pos hlogT_le_Tbf)
    have hL_Theta : L_scale ^ Theta ≤ Tbf ^ (1 / 2 : ℝ) := by
      have hdiv : Theta / Real.log (Real.log Tbf) ≤ 1 / 2 := by
        rw [div_le_iff₀ hllTbf_pos]; linarith
      dsimp only [L_scale]; rw [subExpScale_eq, Real.rpow_def_of_pos (Real.exp_pos _),
        Real.log_exp, Real.rpow_def_of_pos hTbf_pos]
      refine Real.exp_le_exp.mpr ?_
      calc Real.log Tbf / Real.log (Real.log Tbf) * Theta
          = Real.log Tbf * (Theta / Real.log (Real.log Tbf)) := by ring
        _ ≤ Real.log Tbf * (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hdiv (by linarith)
    have hTp_half : T₀_p ≤ T ^ (1 / 2 : ℝ) := by
      have h1 : (T₀_p ^ 2) ^ (1 / 2 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (sq_nonneg _) hT_p_sq (by norm_num)
      have h2 : (T₀_p ^ 2) ^ (1 / 2 : ℝ) = T₀_p := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT₀_p.le]; norm_num
      linarith
    have hL_pos : 0 < L_scale := Real.exp_pos _
    have hTbf_half : T ^ (1 / 2 : ℝ) ≤ Tbf ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hT_pos.le hT_le_Tbf (by norm_num)
    calc T₀_p ≤ Tbf ^ (1 / 2 : ℝ) := hTp_half.trans hTbf_half
      _ = Tbf * (Tbf ^ (1 / 2 : ℝ))⁻¹ := by
          have hmul : Tbf ^ (1 / 2 : ℝ) * Tbf ^ (1 / 2 : ℝ) = Tbf := by
            rw [← Real.rpow_add hTbf_pos]; norm_num
          field_simp [(Real.rpow_pos_of_pos hTbf_pos _).ne']
          rw [sq, hmul]
      _ ≤ Tbf * (L_scale ^ Theta)⁻¹ := by gcongr
      _ = primeScaleLower Tbf Theta := by
          rw [primeScaleLower_eq, Real.rpow_neg hL_pos.le]
  obtain ⟨p, hp, hp_lo, hp_hi, hp_norm⟩ := hprime (primeScaleLower Tbf Theta) hlow_ge_Tp
  have hp_hi' : (p : ℝ) < primeScaleUpper y Tbf Theta := by
    rw [primeScaleUpper_eq]; exact hp_hi
  have hasymp_p := hmain T₁ T₂ p hT₀_lt_T₁ h12 h21 hp hp_lo hp_hi'
  change ‖shiftedZetaZeroSum y (p : ℝ) T₁ T₂ -
      ((1 / (2 * Real.pi) : ℂ) * ((p : ℂ) ^ (-(y : ℂ) * Complex.I) - 1) *
        (Delta : ℂ) * (Real.log Tbf : ℂ))‖ ≤
    C_m * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) +
      Tbf * L_scale ^ (-(2 * C))) at hasymp_p
  set main_term : ℂ := (1 / (2 * Real.pi) : ℂ) * ((p : ℂ) ^ (-(y : ℂ) * Complex.I) - 1) *
    (Delta : ℂ) * (Real.log Tbf : ℂ)
  have hlogTbf_ge1 : 1 ≤ Real.log Tbf := by linarith
  have hmain_gt : (1 / (2 * Real.pi * Real.sqrt 2)) * Delta * Real.log Tbf < ‖main_term‖ := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hnorm_eq : ‖main_term‖ =
        (1 / (2 * Real.pi)) * ‖(p : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖ * Delta * Real.log Tbf := by
      dsimp [main_term]
      rw [norm_mul, norm_mul, norm_mul,
        show (1 / (2 * Real.pi) : ℂ) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_real, Real.norm_of_nonneg hDelta_pos.le,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hnorm_eq]
    have hmul : (1 / (2 * Real.pi)) * (1 / Real.sqrt 2) * Delta * Real.log Tbf <
        (1 / (2 * Real.pi)) * ‖(p : ℂ) ^ (-(y : ℂ) * Complex.I) - 1‖ * Delta * Real.log Tbf := by
      have h1 : 0 < (1 / (2 * Real.pi)) * Delta * Real.log Tbf := by positivity
      nlinarith only [hp_norm, h1]
    linarith only [hmul, show (1 / (2 * Real.pi)) * (1 / Real.sqrt 2) * Delta * Real.log Tbf =
      (1 / (2 * Real.pi * Real.sqrt 2)) * Delta * Real.log Tbf by ring]
  have hpiece1 : C_m * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) <
      (1 / (4 * Real.pi * Real.sqrt 2)) * Delta * Real.log Tbf := by
    have hreq : (4 * Real.pi * Real.sqrt 2 * C_m + 1) ^ 2 ≤ Real.log (Real.log Tbf) :=
      (le_log_log_of_exp_exp_le hT_ll).trans (Real.log_le_log hlogT_pos hlogT_le_Tbf)
    have hsqrt_gt : 4 * Real.pi * Real.sqrt 2 * C_m < Real.sqrt (Real.log (Real.log Tbf)) := by
      have h1 : 4 * Real.pi * Real.sqrt 2 * C_m + 1 ≤ Real.sqrt (Real.log (Real.log Tbf)) := by
        simpa [Real.sqrt_sq (by positivity : 0 ≤ 4 * Real.pi * Real.sqrt 2 * C_m + 1)] using
          Real.sqrt_le_sqrt hreq
      linarith
    have hsqrt_pos : 0 < Real.sqrt (Real.log (Real.log Tbf)) := Real.sqrt_pos.mpr hllTbf_pos
    have hdiv : C_m / Real.sqrt (Real.log (Real.log Tbf)) < 1 / (4 * Real.pi * Real.sqrt 2) := by
      rw [div_lt_div_iff₀ hsqrt_pos (by positivity)]
      linarith [show C_m * (4 * Real.pi * Real.sqrt 2) = 4 * Real.pi * Real.sqrt 2 * C_m by ring]
    have hDL_pos : 0 < Delta * Real.log Tbf := by positivity
    calc C_m * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)))
        = (C_m / Real.sqrt (Real.log (Real.log Tbf))) * (Delta * Real.log Tbf) := by ring
      _ < (1 / (4 * Real.pi * Real.sqrt 2)) * (Delta * Real.log Tbf) :=
          mul_lt_mul_of_pos_right hdiv hDL_pos
      _ = (1 / (4 * Real.pi * Real.sqrt 2)) * Delta * Real.log Tbf := by ring
  have hpiece2 : C_m * (Tbf * L_scale ^ (-(2 * C))) <
      (1 / (4 * Real.pi * Real.sqrt 2)) * Delta * Real.log Tbf := by
    have hK_le : K_err ≤ (C / 3) * (Real.log T / Real.log (Real.log T)) :=
      mul_log_div_log_log_ge (by positivity) hK_err_pos.le hT_K
    have hexp_le : Real.exp (-(C / 3 * (Real.log T / Real.log (Real.log T)))) ≤
        (8 * Real.pi * Real.sqrt 2 * C_m + 2)⁻¹ := by
      calc Real.exp (-(C / 3 * (Real.log T / Real.log (Real.log T))))
          ≤ Real.exp (-K_err) := Real.exp_le_exp.mpr (by linarith)
        _ = (8 * Real.pi * Real.sqrt 2 * C_m + 2)⁻¹ := by
            dsimp [K_err]; rw [Real.exp_neg, Real.exp_log (by positivity)]
    have hinv_lt : 2 * C_m * (8 * Real.pi * Real.sqrt 2 * C_m + 2)⁻¹ <
        1 / (4 * Real.pi * Real.sqrt 2) := by
      have hpos1 : 0 < 8 * Real.pi * Real.sqrt 2 * C_m + 2 := by positivity
      have hpos2 : 0 < 4 * Real.pi * Real.sqrt 2 := by positivity
      rw [← div_eq_mul_inv, div_lt_div_iff₀ hpos1 hpos2]
      linarith
    calc C_m * (Tbf * L_scale ^ (-(2 * C)))
        ≤ C_m * (2 * Delta * Real.exp (-(C / 3 * (Real.log T / Real.log (Real.log T))))) :=
          mul_le_mul_of_nonneg_left hTL_bd hC_m.le
      _ ≤ (2 * C_m * (8 * Real.pi * Real.sqrt 2 * C_m + 2)⁻¹) * Delta := by
          have h1 : 0 ≤ 2 * C_m * Delta := by positivity
          calc C_m * (2 * Delta * Real.exp (-(C / 3 * (Real.log T / Real.log (Real.log T)))))
              = (2 * C_m * Delta) * Real.exp (-(C / 3 * (Real.log T / Real.log (Real.log T)))) :=
                by ring
            _ ≤ (2 * C_m * Delta) * (8 * Real.pi * Real.sqrt 2 * C_m + 2)⁻¹ :=
                mul_le_mul_of_nonneg_left hexp_le h1
            _ = _ := by ring
      _ < (1 / (4 * Real.pi * Real.sqrt 2)) * Delta :=
          mul_lt_mul_of_pos_right hinv_lt hDelta_pos
      _ ≤ (1 / (4 * Real.pi * Real.sqrt 2)) * Delta * Real.log Tbf :=
          le_mul_of_one_le_right (by positivity) hlogTbf_ge1
  have herr_lt_main : C_m * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) +
      Tbf * L_scale ^ (-(2 * C))) < ‖main_term‖ := by
    have h1 : C_m * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf)) +
        Tbf * L_scale ^ (-(2 * C))) =
        C_m * (Delta * Real.log Tbf / Real.sqrt (Real.log (Real.log Tbf))) +
        C_m * (Tbf * L_scale ^ (-(2 * C))) := by ring
    have hq_eq : (1 / (4 * Real.pi * Real.sqrt 2)) * Delta * Real.log Tbf +
        (1 / (4 * Real.pi * Real.sqrt 2)) * Delta * Real.log Tbf =
        (1 / (2 * Real.pi * Real.sqrt 2)) * Delta * Real.log Tbf := by ring
    linarith [h1, hpiece1, hpiece2, hmain_gt, hq_eq]
  have hsum_ne : shiftedZetaZeroSum y (p : ℝ) T₁ T₂ ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg] at hasymp_p
    linarith
  rw [shiftedZetaZeroSum_eq] at hsum_ne
  have hex_term : ∃ ρ ∈ (RiemannZeta.zetaZerosInBox 0 (|T₂| + 1)).filter
      (fun ρ ↦ ρ.re = 1 / 2 ∧ T₁ < ρ.im ∧ ρ.im < T₂),
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * ((p : ℝ) : ℂ) ^ ρ *
        riemannZeta (ρ + (y : ℂ) * Complex.I) ≠ 0 := by
    by_contra! hall
    exact hsum_ne (Finset.sum_eq_zero hall)
  obtain ⟨ρ, hρ_mem, hρ_term⟩ := hex_term
  obtain ⟨hρ_box, hρ_half, hρ_lo, hρ_hi⟩ := Finset.mem_filter.mp hρ_mem
  have hζρ : riemannZeta ρ = 0 := (RiemannZeta.mem_zetaZerosInBox.mp hρ_box).1
  have hζ_shift : riemannZeta (ρ + (y : ℂ) * Complex.I) ≠ 0 := right_ne_zero_of_mul hρ_term
  have hρ_eq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hρ_half]
  have hρ_shift_eq : ρ + (y : ℂ) * Complex.I =
      (1 / 2 : ℂ) + ((ρ.im + y : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hρ_half]
  refine ⟨ρ.im, hρ_lo.le, hρ_hi.le, ?_, ?_⟩
  · rwa [← hρ_eq]
  · rwa [← hρ_shift_eq]

end Papers.arxiv_2405_11084

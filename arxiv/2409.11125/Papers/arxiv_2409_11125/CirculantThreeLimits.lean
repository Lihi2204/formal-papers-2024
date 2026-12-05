module

/- Source paper attribution (adapted work):
   Title: "Arbitrarily Finely Divisible Matrices"
   Authors: Priyanka Joshi, Helena Šmigoc (2024)
   Source: arXiv:2409.11125 (https://arxiv.org/abs/2409.11125)
   Copyright © 2024 Priyanka Joshi, Helena Šmigoc.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (CC BY 4.0, Section 5).
   Adaptation: Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2409_11125.CirculantThree

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Infinite Divisibility and Cycle Limits of 3 × 3 Circulants (`arXiv:2409.11125`, Section 6)

Second part of the formalization of Section 6 of Priyanka Joshi and Helena
Šmigoc, *Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125`), inside
`namespace Papers.arxiv_2409_11125`:

1. **Local angle criterion around `0` (`lem:function_g`, `prop:circ_roots_around_0`,
   `rem:two sequences`)**:
   - Global nonnegativity and positivity of `g(z) = 1 - 2 e^{-sz} sin(π/6 + tz)` for `s ≥ √3 t`,
     and characterization `1 ∈ stochasticRootLimits (circulantThree s₀ t₀) ↔ √3 |t₀| ≤ s₀`.
2. **Infinite divisibility and cycle limits (`lem:c=3q`, `thm:inf_div_circ`,
   `cor:condition_for_C3`, Example 6.11)**:
   - Characterization `stochasticRootExponents (circulantThree s₀ t₀) = posNat` and
     `stochasticRootLimits (circulantThree s₀ t₀) = {I₃, C₃, C₃^2}` for `t₀ ≠ 0` with
     `√3 |t₀| ≤ s₀`, boundary witness `P₂₃ ∈ L_+(Γ(1, 0))`, sufficient cone conditions for
     `C₃` and `C₃^2` limits (`coprimePosNat 3 ⊆ P_+(Γ(s₀, t₀))`), and Example 6.11 witness
     `(s₀, t₀) = (Real.log 2, 2π/3)`.

## Main declarations

* `circulantAuxG`, `circulantAuxG_eventually_nonneg_iff`, `circulantAuxG_eventually_pos_iff`,
  `circulantThree_lem_function_g`
* `one_mem_stochasticRootLimits_circulantThree_iff`,
  `stochasticRootExponents_circulantThree_eq_posNat`, `circulantThree_rem_two_sequences`
* `circulantThreeRoot_three_mul`, `circulantThree_thm_inf_div`,
  `circulantThree_thm_inf_div_of_ne_zero`, `P₂₃_mem_stochasticRootLimits_circulantThree_one_zero`
* `circulantThree_cor_condition_for_C3_left`, `circulantThree_cor_condition_for_C3_right`,
  `circulantThree_example_criterion`, `circulantThree_log_two_two_pi_div_three_witness`

## Source correspondence

Corresponds to `AFDmatrices.tex` (`arXiv:2409.11125`), Section 6, second half:
* Lemma `\label{lem:function_g}`: `circulantAuxG_eventually_nonneg_iff`,
  `circulantAuxG_eventually_pos_iff`, `circulantThree_lem_function_g`.
* Proposition `\label{prop:circ_roots_around_0}` and Remark `\label{rem:two sequences}`:
  `one_mem_stochasticRootLimits_circulantThree_iff`,
  `stochasticRootExponents_circulantThree_eq_posNat`, `circulantThree_rem_two_sequences`.
* Lemma `\label{lem:c=3q}` and Theorem `\label{thm:inf_div_circ}`:
  `circulantThreeRoot_three_mul`, `circulantThree_thm_inf_div`,
  `circulantThree_thm_inf_div_of_ne_zero`, `P₂₃_mem_stochasticRootLimits_circulantThree_one_zero`.
* Corollary `\label{cor:condition_for_C3}` and Example 6.11:
  `circulantThree_cor_condition_for_C3_left`, `circulantThree_cor_condition_for_C3_right`,
  `circulantThree_example_criterion`, `circulantThree_log_two_two_pi_div_three_witness`.

## Formalization Notes

See `Papers/arxiv_2409_11125/CirculantThree.lean` (`(s, t) = (0, 0)` in Lemma `\ref{lem:function_g}`
and `t₀ = 0` in Theorem `\ref{thm:inf_div_circ}`).
-/

@[expose] public section

open Filter Matrix Polynomial Real
open scoped Matrix Topology

namespace Papers.arxiv_2409_11125

/-! ### 5. Local angle criterion around `0` (Lemma 6.5, Proposition 6.6 & Remark 6.7) -/

section LocalCriterionAroundZero

/-- Auxiliary function `g(z) = 1 - 2 e^{-sz} sin(π / 6 + tz)`. -/
noncomputable def circulantAuxG (s t z : ℝ) : ℝ :=
  1 - 2 * Real.exp (-s * z) * Real.sin (Real.pi / 6 + t * z)

theorem circulantAuxG_zero (s t : ℝ) : circulantAuxG s t 0 = 0 := by
  simp [circulantAuxG, Real.sin_pi_div_six]

/-- Counterexample for Lemma 6.5 at `(s, t) = (0, 0)`: `g(z) = 0`
identically for all `z ∈ ℝ` (not strictly positive). -/
theorem circulantAuxG_zero_zero (z : ℝ) : circulantAuxG 0 0 z = 0 := by
  simp [circulantAuxG, Real.sin_pi_div_six]

private lemma two_mul_sin_pi_div_six_add (θ : ℝ) :
    2 * Real.sin (Real.pi / 6 + θ) = Real.cos θ + Real.sqrt 3 * Real.sin θ := by
  rw [Real.sin_add, Real.sin_pi_div_six, Real.cos_pi_div_six]
  ring

private lemma cos_add_sqrt_three_sin_le_one_add {θ : ℝ} (hθ : 0 ≤ θ) :
    Real.cos θ + Real.sqrt 3 * Real.sin θ ≤ 1 + Real.sqrt 3 * θ := by
  rcases le_or_gt θ Real.pi with hle | hgt
  · let φ : ℝ → ℝ := fun u ↦ 1 + Real.sqrt 3 * u - (Real.cos u + Real.sqrt 3 * Real.sin u)
    have hderiv : ∀ u ∈ Set.Ioo 0 Real.pi,
        HasDerivAt φ (Real.sqrt 3 * (1 - Real.cos u) + Real.sin u) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.sqrt 3 * x) (Real.sqrt 3) u := by
        simpa using (hasDerivAt_id u).const_mul (Real.sqrt 3) |>.const_add 1
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.cos x + Real.sqrt 3 * Real.sin x)
          (-Real.sin u + Real.sqrt 3 * Real.cos u) u :=
        (Real.hasDerivAt_cos u).add ((Real.hasDerivAt_sin u).const_mul (Real.sqrt 3))
      convert h1.sub h2 using 1
      ring
    have hmono : MonotoneOn φ (Set.Icc 0 Real.pi) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) ?_ ?_ ?_
      · fun_prop
      · rw [interior_Icc]
        exact fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro u hu
        rw [(hderiv u hu).deriv]
        have hcos : Real.cos u ≤ 1 := Real.cos_le_one u
        have hsin : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le hu.2.le
        positivity
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ, hle⟩ hθ
    dsimp [φ] at hφ
    linarith
  · have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsin : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hpi : 1 < θ := lt_trans (by linarith [Real.pi_gt_three]) hgt
    nlinarith [Real.sqrt_nonneg 3]

/-- Global nonnegativity and strict positivity of `g(z)`. -/
theorem circulantAuxG_nonneg_of_sqrt_three_mul_le {s t z : ℝ} (ht : 0 ≤ t)
    (hst : Real.sqrt 3 * t ≤ s) (hz : 0 < z) :
    0 ≤ circulantAuxG s t z := by
  have hθ : 0 ≤ t * z := mul_nonneg ht hz.le
  have h1 : 2 * Real.sin (Real.pi / 6 + t * z) ≤ 1 + s * z := by
    rw [two_mul_sin_pi_div_six_add]
    have hle := cos_add_sqrt_three_sin_le_one_add hθ
    nlinarith
  have h2 : 1 + s * z ≤ Real.exp (s * z) := by
    linarith [Real.add_one_le_exp (s * z)]
  have hexp_pos : 0 < Real.exp (-s * z) := Real.exp_pos (-s * z)
  have hprod : Real.exp (-s * z) * Real.exp (s * z) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  unfold circulantAuxG
  nlinarith

theorem circulantAuxG_pos_of_sqrt_three_mul_le_of_pos {s t z : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hst : Real.sqrt 3 * t ≤ s) (hz : 0 < z) :
    0 < circulantAuxG s t z := by
  have hθ : 0 ≤ t * z := mul_nonneg ht hz.le
  have h1 : 2 * Real.sin (Real.pi / 6 + t * z) ≤ 1 + s * z := by
    rw [two_mul_sin_pi_div_six_add]
    have hle := cos_add_sqrt_three_sin_le_one_add hθ
    nlinarith
  have hsz : s * z ≠ 0 := mul_ne_zero hs.ne' hz.ne'
  have h2 : 1 + s * z < Real.exp (s * z) := by
    linarith [Real.add_one_lt_exp hsz]
  have hexp_pos : 0 < Real.exp (-s * z) := Real.exp_pos (-s * z)
  have hprod : Real.exp (-s * z) * Real.exp (s * z) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  unfold circulantAuxG
  nlinarith

private lemma circulantAuxG_eventually_neg {s t : ℝ} (hlt : s < Real.sqrt 3 * t) :
    ∀ᶠ z in nhdsWithin 0 (Set.Ioi 0), circulantAuxG s t z < 0 := by
  have hderiv0 : HasDerivAt (circulantAuxG s t) (s - Real.sqrt 3 * t) 0 := by
    have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp (-s * z)) (-s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-s)).exp
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.sin (Real.pi / 6 + t * z))
        (Real.sqrt 3 / 2 * t) 0 := by
      have harg : HasDerivAt (fun z : ℝ ↦ Real.pi / 6 + t * z) t 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul t).const_add (Real.pi / 6)
      have hsin : HasDerivAt (fun z : ℝ ↦ Real.sin (Real.pi / 6 + t * z))
          (Real.cos (Real.pi / 6 + t * 0) * t) 0 := harg.sin
      rw [mul_zero, add_zero, Real.cos_pi_div_six] at hsin
      exact hsin
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((h1.mul h2).const_mul 2) using 1
    · ext z; simp [circulantAuxG]; ring
    · simp [Real.sin_pi_div_six]; ring
  have hwithin : HasDerivWithinAt (circulantAuxG s t) (s - Real.sqrt 3 * t) (Set.Ioi 0) 0 :=
    hderiv0.hasDerivWithinAt
  have hlim : Tendsto (fun z : ℝ ↦ z⁻¹ * (circulantAuxG s t z - circulantAuxG s t 0))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (s - Real.sqrt 3 * t)) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hwithin
    have hsub : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := Set.sdiff_singleton_eq_self (by simp)
    rw [hsub] at h1
    exact h1.congr fun z ↦ by simp [slope_def_field, div_eq_inv_mul]
  have hlt_ev := hlim.eventually (Iio_mem_nhds (sub_neg.mpr hlt))
  refine (hlt_ev.and self_mem_nhdsWithin).mono fun z ⟨hz_slope, hz_pos⟩ ↦ ?_
  rw [circulantAuxG_zero, sub_zero, inv_mul_lt_iff₀ hz_pos] at hz_slope
  linarith

private lemma circulantAuxG_frequently_neg {s t : ℝ} (hlt : s < Real.sqrt 3 * t) :
    ∃ᶠ z in nhdsWithin 0 (Set.Ioi 0), circulantAuxG s t z < 0 :=
  (circulantAuxG_eventually_neg hlt).frequently

/-- Lemma 6.5: for `s ≥ 0` and `t ∈ [0, π]`, `g(z) ≥ 0` for all
sufficiently small `z > 0` iff `√3 t ≤ s`, and when `(s, t) ≠ (0, 0)` strict positivity `0 < g(z)`
holds for all `z > 0` iff `√3 t ≤ s`. -/
theorem circulantAuxG_eventually_nonneg_iff {s t : ℝ} (_hs : 0 ≤ s) (ht : t ∈ Set.Icc 0 Real.pi) :
    (∀ᶠ z in nhdsWithin 0 (Set.Ioi 0), 0 ≤ circulantAuxG s t z) ↔ Real.sqrt 3 * t ≤ s := by
  refine ⟨fun hev ↦ ?_, fun hst ↦ Filter.eventually_of_mem self_mem_nhdsWithin
    fun z hz ↦ circulantAuxG_nonneg_of_sqrt_three_mul_le ht.1 hst hz⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨z, hz1, hz2⟩ := ((circulantAuxG_frequently_neg hlt).and_eventually hev).exists
  linarith

theorem circulantAuxG_eventually_pos_iff {s t : ℝ} (hs : 0 < s) (ht : t ∈ Set.Icc 0 Real.pi) :
    (∀ᶠ z in nhdsWithin 0 (Set.Ioi 0), 0 < circulantAuxG s t z) ↔ Real.sqrt 3 * t ≤ s := by
  refine ⟨fun hev ↦ (circulantAuxG_eventually_nonneg_iff hs.le ht).mp
    (hev.mono fun _ h ↦ h.le), fun hst ↦ Filter.eventually_of_mem self_mem_nhdsWithin
    fun z hz ↦ circulantAuxG_pos_of_sqrt_three_mul_le_of_pos hs ht.1 hst hz⟩

private lemma entry₃_div_eq_circulantAuxG (s₀ t₀ c : ℝ) :
    circulantThreeEntry₃ (s₀ / c) (t₀ / c) =
      circulantAuxG s₀ t₀ (1 / c) := by
  rw [circulantThreeEntry₃_def]
  dsimp [circulantAuxG]
  have h1 : -(s₀ / c) = -s₀ * (1 / c) := by ring
  have h2 : Real.sin (-(t₀ / c) - Real.pi / 6) =
      -Real.sin (Real.pi / 6 + t₀ * (1 / c)) := by
    rw [← Real.sin_neg]; congr 1; ring
  rw [h1, h2]; ring

private lemma circulantThreeRoot_zero_mem_rowStochastic_of_le {s₀ t₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (ht₀ : t₀ ∈ circulantPosAngleSet s₀) (ht0_nonneg : 0 ≤ t₀)
    (hst : Real.sqrt 3 * t₀ ≤ s₀) {c : ℕ} (hc : 1 ≤ c) :
    circulantThreeRoot s₀ t₀ c 0 ∈ rowStochastic ℝ (Fin 3) := by
  rcases Nat.eq_or_lt_of_le hc with rfl | hc2
  · simpa [circulantThreeRoot_def] using ht₀.2
  · have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc2_ge : (2 : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hc2
    have ht_le_pi : t₀ ≤ Real.pi := ht₀.1.2
    have hdiv_le_half_pi : t₀ / (c : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hc_pos zero_lt_two]; nlinarith [Real.pi_pos]
    have hdiv_nonneg : 0 ≤ t₀ / (c : ℝ) := div_nonneg ht0_nonneg hc_pos.le
    have hexp_le_one : Real.exp (-(s₀ / (c : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (div_nonneg hs₀ hc_pos.le)
    rw [circulantThreeRoot_def, Int.cast_zero, mul_zero, add_zero,
      circulantThree_mem_rowStochastic_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [circulantThreeEntry₁_def, Real.sin_add_pi_div_two]
      have hcos : 0 ≤ Real.cos (t₀ / (c : ℝ)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hdiv_le_half_pi⟩
      nlinarith [Real.exp_pos (-(s₀ / (c : ℝ)))]
    · rw [circulantThreeEntry₂_def]
      have hsin : -(1 / 2) ≤ Real.sin (t₀ / (c : ℝ) - Real.pi / 6) := by
        rw [← Real.sin_pi_div_six, ← Real.sin_neg]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) (by linarith)
      nlinarith [Real.exp_pos (-(s₀ / (c : ℝ)))]
    · rw [entry₃_div_eq_circulantAuxG]
      exact circulantAuxG_nonneg_of_sqrt_three_mul_le ht0_nonneg hst (one_div_pos.mpr hc_pos)

/-- Karpelevich polynomial inequality `(trace B)^2 - 3 * trace B + 3 - 3 * det B ≥ 0`
for any 3 × 3 row-stochastic matrix `B`. -/
private lemma rowStochastic_fin_three_karpelevich_poly {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B ∈ rowStochastic ℝ (Fin 3)) :
    0 ≤ B.trace ^ 2 - 3 * B.trace + 3 - 3 * B.det := by
  have hnn : ∀ i j, 0 ≤ B i j := hB.1
  have hr0 : B 0 0 + B 0 1 + B 0 2 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hB.2 0
  have hr1 : B 1 0 + B 1 1 + B 1 2 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hB.2 1
  have hr2 : B 2 0 + B 2 1 + B 2 2 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hB.2 2
  have hprod :
      B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 2 1 * B 1 0 ≤
        (1 - B 0 0) * (1 - B 1 1) * (1 - B 2 2) := by
    have h0 : 1 - B 0 0 = B 0 1 + B 0 2 := by linarith
    have h1 : 1 - B 1 1 = B 1 0 + B 1 2 := by linarith
    have h2 : 1 - B 2 2 = B 2 0 + B 2 1 := by linarith
    rw [h0, h1, h2]
    have h01 := hnn 0 1; have h02 := hnn 0 2
    have h10 := hnn 1 0; have h12 := hnn 1 2
    have h20 := hnn 2 0; have h21 := hnn 2 1
    nlinarith [mul_nonneg h01 (mul_nonneg h10 h20), mul_nonneg h01 (mul_nonneg h10 h21),
      mul_nonneg h01 (mul_nonneg h12 h21), mul_nonneg h02 (mul_nonneg h10 h20),
      mul_nonneg h02 (mul_nonneg h12 h20), mul_nonneg h02 (mul_nonneg h12 h21)]
  have hdet_le : B.det ≤ B 0 0 * B 1 1 * B 2 2 +
      (1 - B 0 0) * (1 - B 1 1) * (1 - B 2 2) := by
    rw [Matrix.det_fin_three]
    have h1 := mul_nonneg (hnn 0 0) (mul_nonneg (hnn 1 2) (hnn 2 1))
    have h2 := mul_nonneg (hnn 1 1) (mul_nonneg (hnn 0 2) (hnn 2 0))
    have h3 := mul_nonneg (hnn 2 2) (mul_nonneg (hnn 0 1) (hnn 1 0))
    linarith
  have htr : B.trace = B 0 0 + B 1 1 + B 2 2 := by simp [Matrix.trace, Fin.sum_univ_three]
  simp only [htr] at hdet_le ⊢
  nlinarith [sq_nonneg (B 0 0 - B 1 1), sq_nonneg (B 1 1 - B 2 2), sq_nonneg (B 2 2 - B 0 0)]

private lemma charpoly_fin_three_coeff_two (B : Matrix (Fin 3) (Fin 3) ℝ) :
    (B.map Complex.ofReal).charpoly.coeff 2 = -((B.trace : ℝ) : ℂ) := by
  have had2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have had1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have had0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.trace, Fin.sum_univ_three,
    Polynomial.coeff_mul, had2, had1, had0, Polynomial.coeff_X, Polynomial.coeff_C]
  ring

private lemma charpoly_fin_three_coeff_zero (B : Matrix (Fin 3) (Fin 3) ℝ) :
    (B.map Complex.ofReal).charpoly.coeff 0 = -((B.det : ℝ) : ℂ) := by
  have had0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.det_fin_three,
    Polynomial.coeff_mul, had0, Polynomial.coeff_X, Polynomial.coeff_C]
  ring

private lemma rowStochastic_fin_three_angle_bound {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B ∈ rowStochastic ℝ (Fin 3)) {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hchar : (B.map Complex.ofReal).charpoly =
      (X - 1) * (X - C (↑r * Complex.exp (↑θ * Complex.I))) *
        (X - C (↑r * Complex.exp (-(↑θ * Complex.I))))) :
    r * (Real.cos θ + Real.sqrt 3 * |Real.sin θ|) ≤ 1 := by
  have hpoly := rowStochastic_fin_three_karpelevich_poly hB
  set μ : ℂ := ↑r * Complex.exp (↑θ * Complex.I)
  set ν : ℂ := ↑r * Complex.exp (-(↑θ * Complex.I))
  have hμν_sum : μ + ν = ↑(2 * r * Real.cos θ) := by
    simp only [μ, ν]
    rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  have hμν_prod : μ * ν = ↑(r ^ 2) := by
    simp only [μ, ν]
    calc ↑r * Complex.exp (↑θ * Complex.I) * (↑r * Complex.exp (-(↑θ * Complex.I)))
        = (↑r : ℂ) ^ 2 * (Complex.exp (↑θ * Complex.I) * Complex.exp (-(↑θ * Complex.I))) := by
          ring
      _ = (↑r : ℂ) ^ 2 * Complex.exp (↑θ * Complex.I + -(↑θ * Complex.I)) := by
          rw [← Complex.exp_add]
      _ = ↑(r ^ 2) := by simp [add_neg_cancel]
  have htr_c : ((B.trace : ℝ) : ℂ) = ↑(1 + 2 * r * Real.cos θ) := by
    have hc2 := congrArg (fun p : ℂ[X] ↦ p.coeff 2) hchar
    have hrhs : ((X - 1) * (X - C μ) * (X - C ν)).coeff 2 = -(1 + (μ + ν)) := by
      simp [Polynomial.coeff_X, sub_eq_add_neg, add_mul, mul_add]; ring
    rw [charpoly_fin_three_coeff_two, hrhs, hμν_sum] at hc2
    push_cast at hc2 ⊢; linear_combination -hc2
  have hdet_c : ((B.det : ℝ) : ℂ) = ↑(r ^ 2) := by
    have hc0 := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hchar
    have hrhs : ((X - 1) * (X - C μ) * (X - C ν)).coeff 0 = -(μ * ν) := by
      simp [sub_eq_add_neg, add_mul, mul_add]
    rw [charpoly_fin_three_coeff_zero, hrhs, hμν_prod] at hc0
    linear_combination -hc0
  have htr : B.trace = 1 + 2 * r * Real.cos θ := Complex.ofReal_injective htr_c
  have hdet : B.det = r ^ 2 := Complex.ofReal_injective hdet_c
  rw [htr, hdet] at hpoly
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdiff_sq : (Real.sqrt 3 * r * |Real.sin θ|) ^ 2 ≤ (1 - r * Real.cos θ) ^ 2 := by
    have habs : |Real.sin θ| ^ 2 = Real.sin θ ^ 2 := sq_abs (Real.sin θ)
    calc (Real.sqrt 3 * r * |Real.sin θ|) ^ 2
        = Real.sqrt 3 ^ 2 * r ^ 2 * |Real.sin θ| ^ 2 := by ring
      _ = 3 * r ^ 2 * (1 - Real.cos θ ^ 2) := by rw [hsq3, habs, hsc]
      _ ≤ (1 - r * Real.cos θ) ^ 2 := by linarith
  have ha_nonneg : 0 ≤ 1 - r * Real.cos θ := by nlinarith [Real.cos_le_one θ]
  have hb_nonneg : 0 ≤ Real.sqrt 3 * r * |Real.sin θ| := by positivity
  have hle : Real.sqrt 3 * r * |Real.sin θ| ≤ 1 - r * Real.cos θ := by nlinarith
  linarith

private lemma charpoly_circulantThree_map_ofReal (s t : ℝ) :
    ((circulantThree s t).map Complex.ofReal).charpoly =
      (X - 1) * (X - C (Complex.exp (-s + t * Complex.I))) *
        (X - C (Complex.exp (-s - t * Complex.I))) := by
  have h3 : circulantThreeOmega ^ 3 = 1 := by
    rw [circulantThreeOmega_def, ← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have h4 : circulantThreeOmega ^ 4 = circulantThreeOmega := by
    calc circulantThreeOmega ^ 4 = circulantThreeOmega * circulantThreeOmega ^ 3 := by ring
      _ = circulantThreeOmega := by rw [h3, mul_one]
  have hne1 : circulantThreeOmega ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    rw [circulantThreeOmega_def, Complex.exp_im] at him
    have hre : (2 * (Real.pi : ℂ) * Complex.I / 3).re = 0 := by simp
    have him_arg : (2 * (Real.pi : ℂ) * Complex.I / 3).im = 2 * Real.pi / 3 := by simp
    rw [hre, him_arg, Real.exp_zero, one_mul, Complex.one_im] at him
    have hsin : 0 < Real.sin (2 * Real.pi / 3) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hs2 : circulantThreeOmega ^ 2 = -1 - circulantThreeOmega := by
    have hfac : (circulantThreeOmega - 1) *
        (1 + circulantThreeOmega + circulantThreeOmega ^ 2) = 0 := by
      calc (circulantThreeOmega - 1) * (1 + circulantThreeOmega + circulantThreeOmega ^ 2)
          = circulantThreeOmega ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr h3
    have hsum := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    linear_combination hsum
  have hinv : circulantThreeFourierInv * circulantThreeFourier = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [circulantThreeFourier_def, circulantThreeFourierInv_def, Matrix.mul_apply,
          Fin.sum_univ_three]
        ring_nf
        first | done | (simp only [h3, h4, hs2]; ring)
  rw [circulantThree_map_ofReal_eq_conj_diagonal]
  have hmul := Matrix.charpoly_mul_comm
    (circulantThreeFourier *
      Matrix.diagonal
        ![(1 : ℂ), Complex.exp (-s + t * Complex.I), Complex.exp (-s - t * Complex.I)])
    circulantThreeFourierInv
  rw [hmul, ← mul_assoc, hinv, one_mul, Matrix.charpoly_diagonal, Fin.prod_univ_three]
  simp [mul_assoc]

private lemma charpoly_fin_three_of_mem_rowStochastic {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : B ∈ rowStochastic ℝ (Fin 3)) :
    (B.map Complex.ofReal).charpoly =
      (X - 1) * (X ^ 2 - C ((B.trace - 1 : ℝ) : ℂ) * X + C ((B.det : ℝ) : ℂ)) := by
  have hroot : (B.map Complex.ofReal).charpoly.IsRoot 1 := by
    rw [← Matrix.charpoly_mulVecLin,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly (B.map Complex.ofReal).mulVecLin 1]
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := 1) ⟨?_, fun h1 ↦ ?_⟩
    · rw [Module.End.mem_genEigenspace_one]
      ext i
      have hrow := congrFun hB.2 i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrArg Complex.ofReal hrow
    · have h0 := congrFun h1 0; simp at h0
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hdeg : (B.map Complex.ofReal).charpoly.natDegree = 3 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmonic : (B.map Complex.ofReal).charpoly.Monic := Matrix.charpoly_monic _
  have hc2 := charpoly_fin_three_coeff_two B
  have hc0 := charpoly_fin_three_coeff_zero B
  have hq_deg : q.natDegree = 2 := by
    have hq_ne : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hmonic.ne_zero hq
    have h1 : ((X - C (1 : ℂ)) * q).natDegree = 1 + q.natDegree := by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) hq_ne,
        Polynomial.natDegree_X_sub_C]
    rw [hq] at hdeg
    omega
  have hq_monic : q.Monic := by
    rw [hq] at hmonic; exact Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C 1) hmonic
  have hq2 : q.coeff 2 = 1 := by rw [← hq_deg]; exact hq_monic.leadingCoeff
  have hq1 : q.coeff 1 = -((B.trace - 1 : ℝ) : ℂ) := by
    have h2 : -((B.trace : ℝ) : ℂ) = q.coeff 1 - 1 := by
      have h2' := congrArg (fun p : ℂ[X] ↦ p.coeff 2) hq
      rw [hc2] at h2'
      simpa [Polynomial.coeff_X_mul, sub_eq_add_neg, add_mul, hq2] using h2'
    push_cast at h2 ⊢; linear_combination -h2
  have hq0 : q.coeff 0 = ((B.det : ℝ) : ℂ) := by
    have h0 : -((B.det : ℝ) : ℂ) = -q.coeff 0 := by
      have h0' := congrArg (fun p : ℂ[X] ↦ p.coeff 0) hq
      rw [hc0] at h0'
      simpa [sub_eq_add_neg, add_mul] using h0'
    linear_combination h0
  have hq_eq : q = X ^ 2 - C ((B.trace - 1 : ℝ) : ℂ) * X + C ((B.det : ℝ) : ℂ) := by
    ext n; rcases n with _ | _ | _ | n
    · simp [hq0]
    · simp [hq1, sub_eq_add_neg]
    · simp [hq2, Polynomial.coeff_one]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, sub_eq_add_neg]
  rw [hq, hq_eq, Polynomial.C_1]

private lemma isRoot_pow_of_charpoly_isRoot {B A : Matrix (Fin 3) (Fin 3) ℝ} {n : ℕ}
    (hpow : B ^ n = A) {μ : ℂ} (hμ : (B.map Complex.ofReal).charpoly.IsRoot μ) :
    (A.map Complex.ofReal).charpoly.IsRoot (μ ^ n) := by
  have hμ' : (B.map Complex.ofReal).mulVecLin.charpoly.IsRoot μ := by
    rwa [Matrix.charpoly_mulVecLin]
  have heig :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly (B.map Complex.ofReal).mulVecLin μ).mpr hμ'
  obtain ⟨v, hv_eig, hv_ne⟩ := heig.exists_hasEigenvector
  rw [Module.End.mem_genEigenspace_one] at hv_eig
  have hv_pow : ((B.map Complex.ofReal) ^ n).mulVecLin v = (μ ^ n) • v := by
    induction n generalizing A with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mulVecLin_mul, LinearMap.comp_apply, ih rfl, map_smul, hv_eig,
        smul_smul, pow_succ]
  have hmap : (B.map Complex.ofReal) ^ n = A.map Complex.ofReal := by
    change (Complex.ofRealHom.mapMatrix B) ^ n = Complex.ofRealHom.mapMatrix A
    rw [← map_pow, hpow]
  rw [hmap] at hv_pow
  have heig_A : Module.End.HasEigenvalue (A.map Complex.ofReal).mulVecLin (μ ^ n) :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨Module.End.mem_genEigenspace_one.mpr hv_pow, hv_ne⟩
  rw [← Matrix.charpoly_mulVecLin]
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly
    (A.map Complex.ofReal).mulVecLin (μ ^ n)).mp heig_A

private lemma sqrt_three_mul_le_of_one_mem_stochasticRootLimits {s₀ t₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (ht0_nonneg : 0 ≤ t₀) (ht0_le_pi : t₀ ≤ Real.pi)
    (hlim1 : 1 ∈ stochasticRootLimits (circulantThree s₀ t₀)) :
    Real.sqrt 3 * t₀ ≤ s₀ := by
  rcases eq_or_lt_of_le ht0_nonneg with rfl | ht0_pos
  · simpa using hs₀
  obtain ⟨c, B, hc_mono, hc1, hBS, hpow, hlim⟩ := mem_stochasticRootLimits.mp hlim1
  have htr_lim : Tendsto (fun i ↦ (B i).trace) atTop (𝓝 3) := by
    have hcont : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M.trace) := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three]; fun_prop
    have h := hcont.continuousAt.tendsto.comp hlim
    rw [Matrix.trace_one] at h
    exact h
  have hdet_lim : Tendsto (fun i ↦ (B i).det) atTop (𝓝 1) := by
    have h := (continuous_id.matrix_det).continuousAt.tendsto.comp hlim
    simpa [Function.comp_def] using h
  have hs₀_pos : 0 < s₀ := by
    by_contra hle
    have hs0_eq : s₀ = 0 := le_antisymm (not_lt.mp hle) hs₀
    obtain ⟨i, hdet_pos, htr_gt⟩ :=
      ((hdet_lim.eventually (Ioi_mem_nhds zero_lt_one)).and
        (htr_lim.eventually (Ioi_mem_nhds (by norm_num : (2 : ℝ) < 3)))).exists
    have hdet_pow : (B i).det ^ c i = 1 := by
      have h := congrArg Matrix.det (hpow i)
      rw [Matrix.det_pow, det_circulantThree, hs0_eq] at h; simpa using h
    have hdet_one : (B i).det = 1 := by
      have habs : |(B i).det| = 1 :=
        (pow_left_inj₀ (abs_nonneg _) zero_le_one (Nat.ne_of_gt (hc1 i))).mp
          (by rw [← abs_pow, hdet_pow, abs_one, one_pow])
      rwa [abs_of_pos hdet_pos] at habs
    obtain ⟨σ, hσ⟩ := Matrix.isPermutationMatrix_of_mem_rowStochastic_of_abs_det_eq_one (hBS i)
      (by rw [hdet_one, abs_one])
    have hBi_one : B i = 1 := by
      have hfix : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 := by
        simp only [hσ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Matrix.trace, Matrix.diag, Fin.sum_univ_three] at htr_gt
        by_cases h0 : σ 0 = 0 <;> by_cases h1 : σ 1 = 1 <;> by_cases h2 : σ 2 = 2 <;>
          simp_all <;> linarith
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [hσ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          hfix.1, hfix.2.1, hfix.2.2]
    have hA_one : circulantThree 0 t₀ = 1 := by rw [← hs0_eq, ← hpow i, hBi_one, one_pow]
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hA_one
    simp only [circulantThree_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      smul_eq_mul, circulantThreeEntry₁_def, Real.sin_add_pi_div_two, Matrix.one_apply_eq,
      neg_zero, Real.exp_zero] at h00
    have hcos1 : Real.cos t₀ = 1 := by linarith
    have hcos_lt : Real.cos t₀ < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) ht0_pos
    rw [Real.cos_zero] at hcos_lt
    linarith
  have hc_top : Tendsto (fun i ↦ (c i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hc_mono.tendsto_atTop
  have hr_lim : Tendsto (fun i ↦ Real.exp (-s₀ / (c i : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp (tendsto_const_nhds.div_atTop hc_top)
  have hev_all : ∀ᶠ i in atTop,
      2 ≤ c i ∧ 0 < (B i).det ∧ 2 < (B i).trace ∧
        (3 / 4 : ℝ) < Real.exp (-s₀ / (c i : ℝ)) :=
    (hc_mono.tendsto_atTop.eventually (eventually_ge_atTop 2)).and
      ((hdet_lim.eventually (Ioi_mem_nhds zero_lt_one)).and
        ((htr_lim.eventually (Ioi_mem_nhds (by norm_num : (2 : ℝ) < 3))).and
          (hr_lim.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)))))
  have hev_G : ∀ᶠ i in atTop, 0 ≤ circulantAuxG s₀ t₀ (1 / (c i : ℝ)) := by
    filter_upwards [hev_all] with i ⟨hci2, hdet_pos, htr_gt, hr_gt⟩
    set r : ℝ := Real.exp (-s₀ / (c i : ℝ))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt_one : r < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hs₀_pos) (Nat.cast_pos.mpr (by omega))
    have hdet_eq : (B i).det = r ^ 2 := by
      have h1 : (B i).det ^ c i = (r ^ 2) ^ c i := by
        have h := congrArg Matrix.det (hpow i)
        rw [Matrix.det_pow, det_circulantThree] at h
        rw [h, ← pow_mul, ← Real.exp_nat_mul]; congr 1
        have hc_ne : (c i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hc_ne]; push_cast; ring
      exact (pow_left_inj₀ hdet_pos.le (sq_nonneg r) (by omega)).mp h1
    have hdisc_neg : ((B i).trace - 1) ^ 2 < 4 * (B i).det := by
      by_contra hdisc_nonneg
      push Not at hdisc_nonneg
      let d := Real.sqrt (((B i).trace - 1) ^ 2 - 4 * (B i).det)
      let x := ((B i).trace - 1 - d) / 2
      have hd_sq : d ^ 2 = ((B i).trace - 1) ^ 2 - 4 * (B i).det :=
        Real.sq_sqrt (sub_nonneg.mpr hdisc_nonneg)
      have hx_quad : x ^ 2 - ((B i).trace - 1) * x + (B i).det = 0 := by
        dsimp [x]; linear_combination (1 / 4 : ℝ) * hd_sq
      have hx_root : ((B i).map Complex.ofReal).charpoly.IsRoot (x : ℂ) := by
        rw [Polynomial.IsRoot, charpoly_fin_three_of_mem_rowStochastic (hBS i)]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C]
        have hx_c : ((x : ℂ) ^ 2 - ((B i).trace - 1 : ℝ) * (x : ℂ) + ((B i).det : ℝ)) = 0 := by
          exact_mod_cast hx_quad
        rw [hx_c, mul_zero]
      have hx_pow_root := isRoot_pow_of_charpoly_isRoot (hpow i) hx_root
      rw [Polynomial.IsRoot, charpoly_circulantThree_map_ofReal] at hx_pow_root
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hx_pow_root
      have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
      have hd_lt : d < (B i).trace - 1 := by
        nlinarith [sq_nonneg d]
      have hx_pos : 0 < x := by dsimp [x]; linarith
      have hx_lt_one : x < 1 := by
        have hprod_eq : (((B i).trace - 1 + d) / 2) * x = r ^ 2 := by
          rw [← hdet_eq]; dsimp [x]; linear_combination -(1 / 4 : ℝ) * hd_sq
        nlinarith [sq_nonneg (x - 1)]
      have h_not_exp : ∀ sgn : ℝ, sgn ^ 2 = 1 →
          ((x : ℂ) ^ c i) ≠ Complex.exp (-s₀ + (sgn * t₀) * Complex.I) := by
        intro sgn hsgn heq
        have him := congrArg Complex.im heq
        have h_lhs : (((x : ℂ) ^ c i)).im = 0 := by exact_mod_cast rfl
        rw [h_lhs, Complex.exp_im] at him
        have hre : (-(s₀ : ℂ) + (sgn : ℂ) * (t₀ : ℂ) * Complex.I).re = -s₀ := by simp
        have him_arg : (-(s₀ : ℂ) + (sgn : ℂ) * (t₀ : ℂ) * Complex.I).im = sgn * t₀ := by simp
        rw [hre, him_arg] at him
        have hsin0 : Real.sin (sgn * t₀) = 0 :=
          (mul_eq_zero.mp him.symm).resolve_left (Real.exp_pos (-s₀)).ne'
        have ht0_eq_pi : t₀ = Real.pi := by
          by_contra hne
          have hsin_pos := Real.sin_pos_of_pos_of_lt_pi ht0_pos (lt_of_le_of_ne ht0_le_pi hne)
          rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;> simp at hsin0 <;> linarith
        have hre_eq := congrArg Complex.re heq
        have h_lhs_re : (((x : ℂ) ^ c i)).re = x ^ c i := by exact_mod_cast rfl
        rw [h_lhs_re, Complex.exp_re, hre, him_arg, ht0_eq_pi] at hre_eq
        rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;>
          · simp [Real.cos_pi] at hre_eq
            linarith [pow_pos hx_pos (c i), Real.exp_pos (-s₀)]
      have hx_pow_one : ((x : ℂ) ^ c i) = 1 := by
        rcases hx_pow_root with (h1 | h2) | h3
        · exact h1
        · exact absurd h2 (by simpa using h_not_exp 1 (by norm_num))
        · exact absurd h3 (by convert h_not_exp (-1) (by norm_num) using 2; push_cast; ring_nf)
      have hx_pow_one_r : x ^ c i = 1 := Complex.ofReal_injective (by simpa using hx_pow_one)
      have hx_one : x = 1 :=
        (pow_left_inj₀ hx_pos.le zero_le_one (by omega : c i ≠ 0)).mp
          (by simpa using hx_pow_one_r)
      linarith
    rw [hdet_eq] at hdisc_neg
    have hcos_mem : ((B i).trace - 1) / (2 * r) ∈ Set.Ioo 0 1 := by
      refine ⟨div_pos (by linarith) (by positivity), ?_⟩
      rw [div_lt_one (by positivity)]; nlinarith
    set θ := Real.arccos (((B i).trace - 1) / (2 * r))
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hcos_mem.2
    have hθ_lt_half_pi : θ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hcos_mem.1
    have htr_eq : (B i).trace - 1 = 2 * r * Real.cos θ := by
      rw [Real.cos_arccos (by linarith [hcos_mem.1]) hcos_mem.2.le]; field_simp [hr_pos.ne']
    have hchar_B : (B i |>.map Complex.ofReal).charpoly =
        (X - 1) * (X - C (↑r * Complex.exp (↑θ * Complex.I))) *
          (X - C (↑r * Complex.exp (-(↑θ * Complex.I)))) := by
      rw [charpoly_fin_three_of_mem_rowStochastic (hBS i), mul_assoc]
      congr 1
      set μ : ℂ := ↑r * Complex.exp (↑θ * Complex.I)
      set ν : ℂ := ↑r * Complex.exp (-(↑θ * Complex.I))
      have hsum : μ + ν = ↑((B i).trace - 1) := by
        simp only [μ, ν]
        rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          htr_eq]
        push_cast; ring
      have hprod : μ * ν = ↑((B i).det) := by
        rw [hdet_eq]; simp only [μ, ν]
        calc ↑r * Complex.exp (↑θ * Complex.I) * (↑r * Complex.exp (-(↑θ * Complex.I)))
            = (↑r : ℂ) ^ 2 * Complex.exp (↑θ * Complex.I + -(↑θ * Complex.I)) := by
              rw [Complex.exp_add]; ring
          _ = ↑(r ^ 2) := by simp [add_neg_cancel]
      have hrhs : (X - C μ) * (X - C ν) = X ^ 2 - C (μ + ν) * X + C (μ * ν) := by
        simp only [map_add, map_mul]; ring
      rw [hrhs, hsum, hprod]
    have hangle := rowStochastic_fin_three_angle_bound (hBS i) hr_pos hr_lt_one.le hchar_B
    have hsin_θ_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_trans hθ_lt_half_pi (by linarith [Real.pi_pos]))
    rw [abs_of_pos hsin_θ_pos] at hangle
    set μ : ℂ := ↑r * Complex.exp (↑θ * Complex.I)
    have hμ_pow_root := isRoot_pow_of_charpoly_isRoot (hpow i)
      (by rw [Polynomial.IsRoot, hchar_B]; simp : ((B i).map Complex.ofReal).charpoly.IsRoot μ)
    have hμ_pow_eq : μ ^ c i = Complex.exp (-s₀ + ((c i : ℝ) * θ) * Complex.I) := by
      simp only [μ, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      have hr_pow : r ^ c i = Real.exp (-s₀) := by
        dsimp [r]; rw [← Real.exp_nat_mul]; congr 1
        have hc_ne : (c i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hc_ne]
      rw [hr_pow, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [Polynomial.IsRoot, charpoly_circulantThree_map_ofReal, hμ_pow_eq] at hμ_pow_root
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hμ_pow_root
    have h_ne_one : Complex.exp (-s₀ + ((c i : ℝ) * θ) * Complex.I) ≠ 1 := by
      intro h1
      have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) h1
      rw [Complex.norm_exp, norm_one] at hnorm
      have hre : (-(s₀ : ℂ) + ((c i : ℝ) * θ : ℂ) * Complex.I).re = -s₀ := by simp
      rw [hre, Real.exp_eq_one_iff] at hnorm; linarith
    have hcos_eq : Real.cos ((c i : ℝ) * θ) = Real.cos t₀ := by
      rcases hμ_pow_root with (h1 | h2) | h3
      · exact absurd h1 h_ne_one
      · have hre := congrArg Complex.re h2
        rw [Complex.exp_re, Complex.exp_re] at hre
        have hre1 : (-(s₀ : ℂ) + ((c i : ℝ) * θ : ℂ) * Complex.I).re = -s₀ := by simp
        have him1 : (-(s₀ : ℂ) + ((c i : ℝ) * θ : ℂ) * Complex.I).im = (c i : ℝ) * θ := by simp
        have hre2 : (-(s₀ : ℂ) + (t₀ : ℂ) * Complex.I).re = -s₀ := by simp
        have him2 : (-(s₀ : ℂ) + (t₀ : ℂ) * Complex.I).im = t₀ := by simp
        rw [hre1, him1, hre2, him2] at hre
        exact mul_left_cancel₀ (Real.exp_pos (-s₀)).ne' hre
      · have hre := congrArg Complex.re h3
        rw [Complex.exp_re, Complex.exp_re] at hre
        have hre1 : (-(s₀ : ℂ) + ((c i : ℝ) * θ : ℂ) * Complex.I).re = -s₀ := by simp
        have him1 : (-(s₀ : ℂ) + ((c i : ℝ) * θ : ℂ) * Complex.I).im = (c i : ℝ) * θ := by simp
        have hre2 : (-(s₀ : ℂ) - (t₀ : ℂ) * Complex.I).re = -s₀ := by simp
        have him2 : (-(s₀ : ℂ) - (t₀ : ℂ) * Complex.I).im = -t₀ := by simp
        rw [hre1, him1, hre2, him2, Real.cos_neg] at hre
        exact mul_left_cancel₀ (Real.exp_pos (-s₀)).ne' hre
    have hc_pos : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht0_le_cθ : t₀ ≤ (c i : ℝ) * θ := by
      by_contra hlt; push Not at hlt
      have hcos_lt := Real.cos_lt_cos_of_nonneg_of_le_pi (mul_pos hc_pos hθ_pos).le ht0_le_pi hlt
      linarith
    have ht0_div_le : t₀ / (c i : ℝ) ≤ θ := (div_le_iff₀ hc_pos).mpr (by rwa [mul_comm])
    have hθ_lt_pi_div_six : θ < Real.pi / 6 := by
      by_contra hge
      push Not at hge
      have hsin_ge : Real.sqrt 3 / 2 ≤ Real.sin (Real.pi / 6 + θ) := by
        rcases le_or_gt (Real.pi / 6 + θ) (Real.pi / 2) with hle_h | hgt_h
        · rw [← Real.sin_pi_div_three]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) hle_h (by linarith)
        · rw [show Real.sin (Real.pi / 6 + θ) = Real.sin (5 * Real.pi / 6 - θ) by
              rw [← Real.sin_pi_sub]; congr 1; ring, ← Real.sin_pi_div_three]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith)
      rw [← two_mul_sin_pi_div_six_add] at hangle
      have hsq3 : (4 / 3 : ℝ) < Real.sqrt 3 :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have htwo_sin : (4 / 3 : ℝ) ≤ 2 * Real.sin (Real.pi / 6 + θ) := by linarith
      change 3 / 4 < r at hr_gt
      nlinarith [hangle]
    have hsin_mono :
        Real.sin (Real.pi / 6 + t₀ * (1 / (c i : ℝ))) ≤ Real.sin (Real.pi / 6 + θ) := by
      rw [show Real.pi / 6 + t₀ * (1 / (c i : ℝ)) = Real.pi / 6 + t₀ / (c i : ℝ) by ring]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, div_nonneg ht0_pos.le hc_pos.le])
        (by linarith [Real.pi_pos]) (by linarith)
    have hG_θ : 0 ≤ 1 - 2 * r * Real.sin (Real.pi / 6 + θ) := by
      rw [← two_mul_sin_pi_div_six_add] at hangle; linarith
    unfold circulantAuxG
    rw [show Real.exp (-s₀ * (1 / (c i : ℝ))) = r by dsimp [r]; congr 1; ring]
    nlinarith [hr_pos, hsin_mono]
  by_contra hlt; push Not at hlt
  have hsub_tend : Tendsto (fun i : ℕ ↦ c i - 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr
      ⟨N + 1, fun k hk ↦ by have hk_le : k ≤ c k := hc_mono.id_le k; have := hc1 k; omega⟩
  have hinv_tendsto : Tendsto (fun i ↦ (1 : ℝ) / (c i : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(tendsto_one_div_add_atTop_nhds_zero_nat.comp hsub_tend).congr fun i ↦ ?_,
      Eventually.of_forall fun i ↦ one_div_pos.mpr (Nat.cast_pos.mpr (by have := hc1 i; omega))⟩
    have hcast : ((c i - 1 : ℕ) : ℝ) + 1 = (c i : ℝ) := by exact_mod_cast Nat.sub_add_cancel (hc1 i)
    dsimp [Function.comp]
    rw [hcast]
  obtain ⟨i, h1, h2⟩ :=
    ((hinv_tendsto.eventually (circulantAuxG_eventually_neg hlt)).and hev_G).exists
  linarith

/-- Proposition 6.6(1): for `s₀ ≥ 0` and `t₀ ∈ I^+(s₀)`,
`I₃ ∈ L_+(Γ(s₀, t₀))` if and only if `√3 * |t₀| ≤ s₀`. -/
theorem one_mem_stochasticRootLimits_circulantThree_iff {s₀ t₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (ht₀ : t₀ ∈ circulantPosAngleSet s₀) :
    1 ∈ stochasticRootLimits (circulantThree s₀ t₀) ↔ Real.sqrt 3 * |t₀| ≤ s₀ := by
  constructor
  · intro hlim
    rcases le_total 0 t₀ with hnonneg | hnonpos
    · rw [abs_of_nonneg hnonneg]
      exact sqrt_three_mul_le_of_one_mem_stochasticRootLimits hs₀ hnonneg ht₀.1.2 hlim
    · rw [abs_of_nonpos hnonpos]
      exact sqrt_three_mul_le_of_one_mem_stochasticRootLimits hs₀ (neg_nonneg.mpr hnonpos)
        (by linarith [ht₀.1.1])
        ((one_mem_stochasticRootLimits_circulantThree_neg_iff s₀ t₀).mp hlim)
  · intro hst
    suffices h_nonneg : ∀ {u : ℝ}, u ∈ circulantPosAngleSet s₀ → 0 ≤ u → Real.sqrt 3 * u ≤ s₀ →
        1 ∈ stochasticRootLimits (circulantThree s₀ u) by
      rcases le_total 0 t₀ with hnonneg | hnonpos
      · exact h_nonneg ht₀ hnonneg (by rwa [abs_of_nonneg hnonneg] at hst)
      · rw [one_mem_stochasticRootLimits_circulantThree_neg_iff]
        exact h_nonneg (neg_mem_circulantPosAngleSet ht₀ (by linarith [Real.pi_pos]))
          (neg_nonneg.mpr hnonpos) (by rwa [abs_of_nonpos hnonpos] at hst)
    intro u hu hu0 hsu
    refine mem_rootLimits_of_tendsto_atTop
      (c := fun n ↦ n + 1) (B := fun n ↦ circulantThreeRoot s₀ u (n + 1) 0)
      (tendsto_add_atTop_nat 1) (fun n ↦ by omega)
      (fun n ↦ circulantThreeRoot_zero_mem_rowStochastic_of_le hs₀ hu hu0 hsu (by omega))
      (fun n ↦ circulantThreeRoot_pow (by omega) 0) ?_
    have hceil0 : ∀ n : ℕ, circulantCeilIdx u 0 (n + 1) = 0 := by
      intro n
      simp only [circulantCeilIdx_apply, Nat.cast_add, Nat.cast_one, mul_zero, zero_sub]
      rw [Int.ceil_eq_iff]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2pi : 0 < 2 * Real.pi := by positivity
      refine ⟨?_, ?_⟩
      · simp only [Int.cast_zero, zero_sub]
        rw [neg_div, neg_lt_neg_iff]
        exact (div_lt_one h2pi).mpr (by linarith [hu.1.2, Real.pi_pos])
      · simp only [Int.cast_zero]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu0) (by positivity)
    exact ((tendsto_circulantThreeRoot_ceilIdx_zero s₀ u).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by
        change circulantThreeRoot s₀ u (n + 1) (circulantCeilIdx u 0 (n + 1)) = _
        rw [hceil0 n]

/-- Proposition 6.6(2): if `s₀ ≥ 0`, `t₀ ∈ I^+(s₀)`, and
`√3 * |t₀| ≤ s₀`, then `P_+(Γ(s₀, t₀)) = ℕ` (`posNat`). -/
theorem stochasticRootExponents_circulantThree_eq_posNat {s₀ t₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (ht₀ : t₀ ∈ circulantPosAngleSet s₀) (hst : Real.sqrt 3 * |t₀| ≤ s₀) :
    stochasticRootExponents (circulantThree s₀ t₀) = posNat := by
  refine Set.Subset.antisymm (rootExponents_subset_posNat _ _) fun c hc ↦ ?_
  rw [mem_posNat] at hc
  rcases le_total 0 t₀ with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg] at hst
    exact ⟨hc, circulantThreeRoot s₀ t₀ c 0,
      circulantThreeRoot_zero_mem_rowStochastic_of_le hs₀ ht₀ hnonneg hst hc,
      circulantThreeRoot_pow hc 0⟩
  · rw [abs_of_nonpos hnonpos] at hst
    rw [stochasticRootExponents_circulantThree_neg_eq]
    have ht₀_neg := neg_mem_circulantPosAngleSet ht₀ (by linarith [Real.pi_pos])
    exact ⟨hc, circulantThreeRoot s₀ (-t₀) c 0,
      circulantThreeRoot_zero_mem_rowStochastic_of_le hs₀ ht₀_neg (neg_nonneg.mpr hnonpos) hst hc,
      circulantThreeRoot_pow hc 0⟩

/-- Remark 6.7: for `Γ(s₀, t₀) ∈ S_3^+` with `t₀ ∈ [0, π)`:
1. If `√3 * (2π - t₀) ≤ s₀`, then both `B(c, 0)` and `B(c, -1)` are row-stochastic for all `c ≥ 1`.
2. If `√3 * t₀ ≤ s₀ < √3 * (2π - t₀)`, then `B(c, 0)` is row-stochastic for all `c ≥ 1`, while
   `B(c, -1)` fails to be row-stochastic for all sufficiently large `c`. -/
theorem circulantThree_rem_two_sequences {s₀ t₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (ht₀ : t₀ ∈ circulantPosAngleSet s₀) (ht0_ico : t₀ ∈ Set.Ico 0 Real.pi) :
    (Real.sqrt 3 * (2 * Real.pi - t₀) ≤ s₀ →
      (∀ c : ℕ, 1 ≤ c → circulantThreeRoot s₀ t₀ c 0 ∈ rowStochastic ℝ (Fin 3)) ∧
      (∀ c : ℕ, 1 ≤ c → circulantThreeRoot s₀ t₀ c (-1) ∈ rowStochastic ℝ (Fin 3))) ∧
    (Real.sqrt 3 * t₀ ≤ s₀ ∧ s₀ < Real.sqrt 3 * (2 * Real.pi - t₀) →
      (∀ c : ℕ, 1 ≤ c → circulantThreeRoot s₀ t₀ c 0 ∈ rowStochastic ℝ (Fin 3)) ∧
      (∀ᶠ c : ℕ in atTop, circulantThreeRoot s₀ t₀ c (-1) ∉ rowStochastic ℝ (Fin 3))) := by
  have hBneg1_iff : ∀ c : ℕ,
      (circulantThreeRoot s₀ t₀ c (-1) ∈ rowStochastic ℝ (Fin 3) ↔
        circulantThree (s₀ / (c : ℝ)) ((2 * Real.pi - t₀) / (c : ℝ)) ∈
          rowStochastic ℝ (Fin 3)) := by
    intro c
    have hneg : circulantThreeRoot s₀ t₀ c (-1) =
        P₂₃ * circulantThree (s₀ / (c : ℝ)) ((2 * Real.pi - t₀) / (c : ℝ)) * P₂₃ := by
      rw [← circulantThree_neg_angle]
      simp only [circulantThreeRoot_def, Int.cast_neg, Int.cast_one]; congr 1; ring
    rw [hneg]
    refine ⟨fun h ↦ ?_, fun h ↦ mul_mem (mul_mem P₂₃_mem_rowStochastic h) P₂₃_mem_rowStochastic⟩
    have hconj := mul_mem (mul_mem P₂₃_mem_rowStochastic h) P₂₃_mem_rowStochastic
    rwa [← mul_assoc, ← mul_assoc, P₂₃_mul_self, one_mul, mul_assoc, P₂₃_mul_self, mul_one] at hconj
  constructor
  · intro hbig
    have hsmall : Real.sqrt 3 * t₀ ≤ s₀ := by
      nlinarith [ht0_ico.1, ht0_ico.2, Real.pi_pos, Real.sqrt_nonneg 3]
    refine ⟨fun c hc ↦ circulantThreeRoot_zero_mem_rowStochastic_of_le hs₀ ht₀ ht0_ico.1 hsmall hc,
      fun c hc ↦ ?_⟩
    rw [hBneg1_iff c]
    rcases Nat.eq_or_lt_of_le hc with rfl | hc2
    · have hper : circulantThree (s₀ / ((1 : ℕ) : ℝ)) ((2 * Real.pi - t₀) / ((1 : ℕ) : ℝ)) =
          P₂₃ * circulantThree s₀ t₀ * P₂₃ := by
        simp only [Nat.cast_one, div_one]
        rw [← circulantThree_neg_angle,
          show 2 * Real.pi - t₀ = -t₀ + 2 * Real.pi by ring, circulantThree_add_two_pi]
      rw [hper]; exact mul_mem (mul_mem P₂₃_mem_rowStochastic ht₀.2) P₂₃_mem_rowStochastic
    · have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2pi_nonneg : 0 ≤ 2 * Real.pi - t₀ := by linarith [ht0_ico.2, Real.pi_pos]
      rw [circulantThree_mem_rowStochastic_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [circulantThreeEntry₁_def, Real.sin_add_pi_div_two]
        rcases le_or_gt ((2 * Real.pi - t₀) / (c : ℝ)) (Real.pi / 2) with hle | hgt
        · have hcos := Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [Real.pi_pos, div_nonneg h2pi_nonneg hc_pos.le], hle⟩
          nlinarith [Real.exp_pos (-(s₀ / (c : ℝ)))]
        · have hsc_ge : Real.log 2 ≤ s₀ / (c : ℝ) := by
            rw [le_div_iff₀ hc_pos]
            have hpi_gt : 3 < Real.pi := Real.pi_gt_three
            have hsqrt_gt : 4 / 3 < Real.sqrt 3 :=
              (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
            have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            have hlog_lt : Real.log 2 < 1 := by
              rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
            have hc_le4 : (c : ℝ) ≤ 4 := by
              by_contra hgt4; push Not at hgt4
              have : (2 * Real.pi - t₀) / (c : ℝ) ≤ Real.pi / 2 := by
                rw [div_le_div_iff₀ hc_pos zero_lt_two]; nlinarith [ht0_ico.1, Real.pi_pos]
              linarith
            have hnum : (3 : ℝ) ≤ 2 * Real.pi - t₀ := by linarith [ht0_ico.2]
            have h1 : (c : ℝ) * Real.log 2 ≤ 4 * Real.log 2 :=
              mul_le_mul_of_nonneg_right hc_le4 hlog_nn
            have h2 : Real.sqrt 3 * 3 ≤ Real.sqrt 3 * (2 * Real.pi - t₀) :=
              mul_le_mul_of_nonneg_left hnum (Real.sqrt_nonneg 3)
            nlinarith
          have h0 := (forall_Icc_hatGamma_nonneg_iff (s₀ / (c : ℝ))).mpr hsc_ge
            (-(Real.pi / 2)) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          simp only [hatGamma_def, Real.sin_neg, Real.sin_pi_div_two] at h0
          have hmul : 2 * Real.exp (-(s₀ / (c : ℝ))) * (-1) ≤
              2 * Real.exp (-(s₀ / (c : ℝ))) * Real.cos ((2 * Real.pi - t₀) / (c : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) (by positivity)
          linarith
      · rw [circulantThreeEntry₂_def]
        have hexp_le_one : Real.exp (-(s₀ / (c : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (div_nonneg hs₀ hc_pos.le)
        have hsin : -(1 / 2) ≤ Real.sin ((2 * Real.pi - t₀) / (c : ℝ) - Real.pi / 6) := by
          rcases le_or_gt ((2 * Real.pi - t₀) / (c : ℝ) - Real.pi / 6) (Real.pi / 2) with
            hle_h | hgt_h
          · rw [← Real.sin_pi_div_six, ← Real.sin_neg]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
              hle_h (by linarith [div_nonneg h2pi_nonneg hc_pos.le])
          · have hc_ge2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
            have hdiv_le_pi : (2 * Real.pi - t₀) / (c : ℝ) ≤ Real.pi := by
              rw [div_le_iff₀ hc_pos]; nlinarith [ht0_ico.1, Real.pi_pos]
            have hsin_nn : 0 ≤ Real.sin ((2 * Real.pi - t₀) / (c : ℝ) - Real.pi / 6) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
            linarith
        nlinarith [Real.exp_pos (-(s₀ / (c : ℝ)))]
      · rw [entry₃_div_eq_circulantAuxG]
        exact circulantAuxG_nonneg_of_sqrt_three_mul_le h2pi_nonneg hbig (one_div_pos.mpr hc_pos)
  · rintro ⟨hsmall, hnot_big⟩
    refine ⟨fun c hc ↦ circulantThreeRoot_zero_mem_rowStochastic_of_le hs₀ ht₀ ht0_ico.1 hsmall hc,
      ?_⟩
    have hinv_tendsto :
        Tendsto (fun c : ℕ ↦ (1 : ℝ) / (c : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with c hc
      exact one_div_pos.mpr (Nat.cast_pos.mpr hc)
    refine ((hinv_tendsto.eventually (circulantAuxG_eventually_neg hnot_big)).and
      (eventually_ge_atTop 1)).mono fun c ⟨hG_neg, hc⟩ hmem ↦ ?_
    rw [hBneg1_iff c, circulantThree_mem_rowStochastic_iff, entry₃_div_eq_circulantAuxG] at hmem
    linarith [hmem.2.2]

end LocalCriterionAroundZero

/-! ### 6. Infinitely divisible and arbitrarily finely divisible 3 × 3 circulants
(Lemma 6.8, Theorem 6.9, Corollary 6.10 & Example 6.11) -/

section InfiniteDivisibilityAndExamples

/-- Lemma 6.8(1): `B(3q, q) = C₃^2 * B(3q, 0)` for `1 ≤ q`. -/
theorem circulantThreeRoot_three_mul_right (s₀ t₀ : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    circulantThreeRoot s₀ t₀ (3 * q) (q : ℤ) =
      directedCycle ℝ 3 ^ 2 * circulantThreeRoot s₀ t₀ (3 * q) 0 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [circulantThreeRoot_def, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast,
    Int.cast_zero, mul_zero, add_zero, ← circulantThree_add_two_pi_div_three]
  congr 1; field_simp [hq_ne]

/-- Lemma 6.8(2): `B(3q, -q) = C₃ * B(3q, 0)` for `1 ≤ q`. -/
theorem circulantThreeRoot_three_mul_left (s₀ t₀ : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    circulantThreeRoot s₀ t₀ (3 * q) (-(q : ℤ)) =
      directedCycle ℝ 3 * circulantThreeRoot s₀ t₀ (3 * q) 0 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [circulantThreeRoot_def, Nat.cast_mul, Nat.cast_ofNat, Int.cast_neg,
    Int.cast_natCast, Int.cast_zero, mul_zero, add_zero, ← circulantThree_sub_two_pi_div_three]
  congr 1; field_simp [hq_ne]; ring

/-- Theorem 6.9 (inclusion direction): for `s₀ ≥ 0`, `t₀ ∈ I^+(s₀)`,
and `√3 * |t₀| ≤ s₀`, `P_+(Γ(s₀, t₀)) = ℕ` and `{I₃, C₃, C₃^2} ⊆ L_+(Γ(s₀, t₀))`. -/
theorem circulantThree_thm_inf_div {s₀ t₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (ht₀ : t₀ ∈ circulantPosAngleSet s₀) (hst : Real.sqrt 3 * |t₀| ≤ s₀) :
    stochasticRootExponents (circulantThree s₀ t₀) = posNat ∧
      ({1, directedCycle ℝ 3, directedCycle ℝ 3 ^ 2} : Set (Matrix (Fin 3) (Fin 3) ℝ)) ⊆
        stochasticRootLimits (circulantThree s₀ t₀) := by
  refine ⟨stochasticRootExponents_circulantThree_eq_posNat hs₀ ht₀ hst, ?_⟩
  have h1 : 1 ∈ stochasticRootLimits (circulantThree s₀ t₀) :=
    (one_mem_stochasticRootLimits_circulantThree_iff hs₀ ht₀).mpr hst
  suffices h_nonneg : ∀ {u : ℝ}, u ∈ circulantPosAngleSet s₀ → 0 ≤ u → Real.sqrt 3 * u ≤ s₀ →
      directedCycle ℝ 3 ∈ stochasticRootLimits (circulantThree s₀ u) ∧
        directedCycle ℝ 3 ^ 2 ∈ stochasticRootLimits (circulantThree s₀ u) by
    intro L hL
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
    rcases hL with rfl | rfl | rfl
    · exact h1
    · rcases le_total 0 t₀ with hnonneg | hnonpos
      · exact (h_nonneg ht₀ hnonneg (by rwa [abs_of_nonneg hnonneg] at hst)).1
      · rw [directedCycle_mem_stochasticRootLimits_circulantThree_neg_iff]
        exact (h_nonneg (neg_mem_circulantPosAngleSet ht₀ (by linarith [Real.pi_pos]))
          (neg_nonneg.mpr hnonpos) (by rwa [abs_of_nonpos hnonpos] at hst)).2
    · rcases le_total 0 t₀ with hnonneg | hnonpos
      · exact (h_nonneg ht₀ hnonneg (by rwa [abs_of_nonneg hnonneg] at hst)).2
      · have hiff := directedCycle_mem_stochasticRootLimits_circulantThree_neg_iff s₀ (-t₀)
        rw [neg_neg] at hiff
        rw [← hiff]
        exact (h_nonneg (neg_mem_circulantPosAngleSet ht₀ (by linarith [Real.pi_pos]))
          (neg_nonneg.mpr hnonpos) (by rwa [abs_of_nonpos hnonpos] at hst)).1
  intro u hu hu0 hsu
  have hB0_mem : ∀ n : ℕ, circulantThreeRoot s₀ u (3 * (n + 1)) 0 ∈ rowStochastic ℝ (Fin 3) :=
    fun n ↦ circulantThreeRoot_zero_mem_rowStochastic_of_le hs₀ hu hu0 hsu (by omega)
  have hc3_tend : Tendsto (fun n : ℕ ↦ 3 * (n + 1)) atTop atTop :=
    Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by omega⟩
  have hB0_lim : Tendsto (fun n : ℕ ↦ circulantThreeRoot s₀ u (3 * (n + 1)) 0) atTop (𝓝 1) := by
    have hpair : Tendsto (fun n : ℕ ↦ (s₀ / ((3 * (n + 1) : ℕ) : ℝ),
        (u + 2 * Real.pi * ((0 : ℤ) : ℝ)) / ((3 * (n + 1) : ℕ) : ℝ))) atTop (𝓝 (0, 0)) := by
      rw [nhds_prod_eq]
      exact (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hc3_tend)).prodMk
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hc3_tend))
    have hlim := continuous_circulantThree.continuousAt.tendsto.comp hpair
    simpa [Function.comp_def, circulantThreeRoot_def, circulantThree_zero_zero] using hlim
  refine ⟨?_, ?_⟩
  · refine mem_rootLimits_of_tendsto_atTop
      (c := fun n ↦ 3 * (n + 1))
      (B := fun n ↦ circulantThreeRoot s₀ u (3 * (n + 1)) (-((n + 1 : ℕ) : ℤ)))
      hc3_tend (fun n ↦ by omega)
      (fun n ↦ by
        rw [circulantThreeRoot_three_mul_left s₀ u (by omega)]
        exact mul_mem (directedCycle_mem_rowStochastic ℝ 3) (hB0_mem n))
      (fun n ↦ circulantThreeRoot_pow (by omega) _) ?_
    have hlim' :
        Tendsto (fun n : ℕ ↦ directedCycle ℝ 3 * circulantThreeRoot s₀ u (3 * (n + 1)) 0)
          atTop (𝓝 (directedCycle ℝ 3 * 1)) := tendsto_const_nhds.mul hB0_lim
    rw [mul_one] at hlim'
    exact hlim'.congr fun n ↦ (circulantThreeRoot_three_mul_left s₀ u (by omega)).symm
  · refine mem_rootLimits_of_tendsto_atTop
      (c := fun n ↦ 3 * (n + 1))
      (B := fun n ↦ circulantThreeRoot s₀ u (3 * (n + 1)) ((n + 1 : ℕ) : ℤ))
      hc3_tend (fun n ↦ by omega)
      (fun n ↦ by
        rw [circulantThreeRoot_three_mul_right s₀ u (by omega)]
        exact mul_mem (pow_mem (directedCycle_mem_rowStochastic ℝ 3) 2) (hB0_mem n))
      (fun n ↦ circulantThreeRoot_pow (by omega) _) ?_
    have hlim' :
        Tendsto (fun n : ℕ ↦ directedCycle ℝ 3 ^ 2 * circulantThreeRoot s₀ u (3 * (n + 1)) 0)
          atTop (𝓝 (directedCycle ℝ 3 ^ 2 * 1)) := tendsto_const_nhds.mul hB0_lim
    rw [mul_one] at hlim'
    exact hlim'.congr fun n ↦ (circulantThreeRoot_three_mul_right s₀ u (by omega)).symm

/-- Sharp Theorem 6.9: for `s₀ ≥ 0`, `t₀ ∈ I^+(s₀) \ {0}`, and
`√3 * |t₀| ≤ s₀`, `L_+(Γ(s₀, t₀)) = {I₃, C₃, C₃^2}`. -/
theorem circulantThree_thm_inf_div_of_ne_zero {s₀ t₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (ht₀ : t₀ ∈ circulantPosAngleSet s₀) (ht0_ne : t₀ ≠ 0) (hst : Real.sqrt 3 * |t₀| ≤ s₀) :
    stochasticRootLimits (circulantThree s₀ t₀) =
      {1, directedCycle ℝ 3, directedCycle ℝ 3 ^ 2} := by
  refine Set.Subset.antisymm (fun L hL ↦ ?_) (circulantThree_thm_inf_div hs₀ ht₀ hst).2
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (by norm_num))
    (abs_pos.mpr ht0_ne)) hst
  have hL_stoch : L ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_of_mem_stochasticRootLimits hL
  obtain ⟨c, B, hc_mono, hc1, hBS, hpow, hlim⟩ := mem_stochasticRootLimits.mp hL
  have hdet_lim : Tendsto (fun i ↦ (B i).det) atTop (𝓝 L.det) :=
    (continuous_id.matrix_det).continuousAt.tendsto.comp hlim
  have habs_det_L : |L.det| = 1 := by
    have habs_lim : Tendsto (fun i ↦ |(B i).det|) atTop (𝓝 1) := by
      have h_eq : ∀ i, |(B i).det| = Real.exp (-2 * s₀ / (c i : ℝ)) := by
        intro i
        have hc1_i : 1 ≤ c i := hc1 i
        have h1 : |(B i).det| ^ c i = (Real.exp (-2 * s₀ / (c i : ℝ))) ^ c i := by
          rw [← abs_pow, ← Matrix.det_pow, hpow i, det_circulantThree,
            abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
          congr 1; have hc_ne : (c i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hc_ne]
        exact (pow_left_inj₀ (abs_nonneg _) (Real.exp_pos _).le (by omega)).mp h1
      simp_rw [h_eq]
      have h0 : Tendsto (fun i ↦ -2 * s₀ / (c i : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hc_mono.tendsto_atTop)
      have hexp_lim := (Real.continuous_exp.tendsto 0).comp h0
      simpa [Function.comp_def] using hexp_lim
    exact tendsto_nhds_unique (continuous_abs.continuousAt.tendsto.comp hdet_lim) habs_lim
  obtain ⟨σ, hσ⟩ :=
    Matrix.isPermutationMatrix_of_mem_rowStochastic_of_abs_det_eq_one hL_stoch habs_det_L
  have hdet_ne_neg : L.det ≠ -1 := by
    intro hneg1
    obtain ⟨i, hdet_neg⟩ := (hdet_lim.eventually (Iio_mem_nhds (by linarith : L.det < 0))).exists
    have hdet_pow : (B i).det ^ c i = Real.exp (-2 * s₀) := by
      have h := congrArg Matrix.det (hpow i); rwa [Matrix.det_pow, det_circulantThree] at h
    have heven : Even (c i) := by
      by_contra hodd
      have hpow_neg : (B i).det ^ c i < 0 := Odd.pow_neg (Nat.not_even_iff_odd.mp hodd) hdet_neg
      linarith [Real.exp_pos (-2 * s₀)]
    let d := Real.sqrt (((B i).trace - 1) ^ 2 - 4 * (B i).det)
    have hd_sq : d ^ 2 = ((B i).trace - 1) ^ 2 - 4 * (B i).det :=
      Real.sq_sqrt (by nlinarith [sq_nonneg ((B i).trace - 1)])
    let r₁ := ((B i).trace - 1 + d) / 2
    let r₂ := ((B i).trace - 1 - d) / 2
    have hr_prod : r₁ * r₂ = (B i).det := by dsimp [r₁, r₂]; linear_combination -(1 / 4 : ℝ) * hd_sq
    have hr_ne0 : r₁ ≠ 0 ∧ r₂ ≠ 0 := by
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩ <;> simp [h0] at hr_prod <;> linarith
    have hr_pow_one : ∀ x : ℝ, x ^ 2 - ((B i).trace - 1) * x + (B i).det = 0 →
        x ≠ 0 → x ^ c i = 1 := by
      intro x hxq hx0
      have hx_root : ((B i).map Complex.ofReal).charpoly.IsRoot (x : ℂ) := by
        rw [Polynomial.IsRoot, charpoly_fin_three_of_mem_rowStochastic (hBS i)]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C]
        have hx_c : ((x : ℂ) ^ 2 - ((B i).trace - 1 : ℝ) * (x : ℂ) + ((B i).det : ℝ)) = 0 := by
          exact_mod_cast hxq
        rw [hx_c, mul_zero]
      have hx_pow_root := isRoot_pow_of_charpoly_isRoot (hpow i) hx_root
      rw [Polynomial.IsRoot, charpoly_circulantThree_map_ofReal] at hx_pow_root
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hx_pow_root
      have hpos_pow : 0 < x ^ c i := heven.pow_pos hx0
      have h_not_exp : ∀ sgn : ℝ, sgn ^ 2 = 1 →
          ((x : ℂ) ^ c i) ≠ Complex.exp (-s₀ + (sgn * t₀) * Complex.I) := by
        intro sgn hsgn heq
        have him := congrArg Complex.im heq
        have h_lhs : (((x : ℂ) ^ c i)).im = 0 := by exact_mod_cast rfl
        rw [h_lhs, Complex.exp_im] at him
        have hre : (-(s₀ : ℂ) + (sgn : ℂ) * (t₀ : ℂ) * Complex.I).re = -s₀ := by simp
        have him_arg : (-(s₀ : ℂ) + (sgn : ℂ) * (t₀ : ℂ) * Complex.I).im = sgn * t₀ := by simp
        rw [hre, him_arg] at him
        have hsin0 : Real.sin (sgn * t₀) = 0 :=
          (mul_eq_zero.mp him.symm).resolve_left (Real.exp_pos (-s₀)).ne'
        have ht0_eq_pi : t₀ = Real.pi := by
          have hsin_t0 : Real.sin t₀ = 0 := by
            rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;> simpa using hsin0
          obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_t0
          have hk_lt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [ht₀.1.1, Real.pi_pos]
          have hk_le1 : (k : ℝ) ≤ 1 := by nlinarith [ht₀.1.2, Real.pi_pos]
          have hk_int : k = 0 ∨ k = 1 := by
            have : (-1 : ℤ) < k := by exact_mod_cast hk_lt1
            have : k ≤ (1 : ℤ) := by exact_mod_cast hk_le1
            omega
          rcases hk_int with rfl | rfl
          · simp at hk; exact absurd hk.symm ht0_ne
          · simp at hk; exact hk.symm
        have hre_eq := congrArg Complex.re heq
        have h_lhs_re : (((x : ℂ) ^ c i)).re = x ^ c i := by exact_mod_cast rfl
        have hre_pi : (-(s₀ : ℂ) + (sgn : ℂ) * (Real.pi : ℂ) * Complex.I).re = -s₀ := by simp
        have him_pi : (-(s₀ : ℂ) + (sgn : ℂ) * (Real.pi : ℂ) * Complex.I).im = sgn * Real.pi := by
          simp
        rw [h_lhs_re, ht0_eq_pi, Complex.exp_re, hre_pi, him_pi] at hre_eq
        rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;>
          · simp [Real.cos_pi] at hre_eq; linarith [Real.exp_pos (-s₀)]
      have hx_pow_one : ((x : ℂ) ^ c i) = 1 := by
        rcases hx_pow_root with (h1 | h2) | h3
        · exact h1
        · exact absurd h2 (by simpa using h_not_exp 1 (by norm_num))
        · exact absurd h3 (by convert h_not_exp (-1) (by norm_num) using 2; push_cast; ring_nf)
      exact Complex.ofReal_injective (by simpa using hx_pow_one)
    have hr1_pow := hr_pow_one r₁ (by dsimp [r₁]; linear_combination (1 / 4 : ℝ) * hd_sq) hr_ne0.1
    have hr2_pow := hr_pow_one r₂ (by dsimp [r₂]; linear_combination (1 / 4 : ℝ) * hd_sq) hr_ne0.2
    have hdet_pow1 : (B i).det ^ c i = 1 := by
      rw [← hr_prod, mul_pow, hr1_pow, hr2_pow, mul_one]
    rw [hdet_pow, Real.exp_eq_one_iff] at hdet_pow1
    linarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hv0 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by
    obtain ⟨_ | _ | _ | k, hk⟩ := σ 0
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · omega
  have hv1 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by
    obtain ⟨_ | _ | _ | k, hk⟩ := σ 1
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · omega
  have hv2 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 := by
    obtain ⟨_ | _ | _ | k, hk⟩ := σ 2
    · left; rfl
    · right; left; rfl
    · right; right; rfl
    · omega
  rcases hv0 with hx0 | hx0 | hx0 <;>
    rcases hv1 with hx1 | hx1 | hx1 <;>
    rcases hv2 with hx2 | hx2 | hx2
  all_goals
    try (exfalso; exact h01 (hx0.trans hx1.symm))
    try (exfalso; exact h02 (hx0.trans hx2.symm))
    try (exfalso; exact h12 (hx1.trans hx2.symm))
  · left; ext a b; fin_cases a <;> fin_cases b <;>
      simp [hσ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hx0, hx1, hx2]
  · exfalso; apply hdet_ne_neg
    rw [hσ, Matrix.det_fin_three]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hx0, hx1, hx2]
  · exfalso; apply hdet_ne_neg
    rw [hσ, Matrix.det_fin_three]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hx0, hx1, hx2]
  · right; left; ext a b; fin_cases a <;> fin_cases b <;>
      simp [hσ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        directedCycle_apply, Nat.ModEq, hx0, hx1, hx2]
  · right; right; ext a b; fin_cases a <;> fin_cases b <;>
      simp [hσ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        sq, directedCycle_apply, Nat.ModEq, Matrix.mul_apply, Fin.sum_univ_three, hx0, hx1, hx2]
  · exfalso; apply hdet_ne_neg
    rw [hσ, Matrix.det_fin_three]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hx0, hx1, hx2]

/-- Boundary witness for Theorem `\ref{thm:inf_div_circ}` at `t₀ = 0`: `P₂₃ ∈ L_+(Γ(1, 0))`,
whereas `P₂₃ ∉ {I₃, C₃, C₃^2}`. -/
theorem P₂₃_mem_stochasticRootLimits_circulantThree_one_zero :
    P₂₃ ∈ stochasticRootLimits (circulantThree 1 0) ∧
      P₂₃ ∉ ({1, directedCycle ℝ 3, directedCycle ℝ 3 ^ 2} : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hc_tend : Tendsto (fun n : ℕ ↦ 2 * (n + 1)) atTop atTop :=
      Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by omega⟩
    have h0_pos : (0 : ℝ) ∈ circulantPosAngleSet 1 := by
      refine ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ?_⟩
      refine (forall_Icc_circulantThree_mem_rowStochastic_iff 1).mpr ?_ 0
        ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hB_sto : ∀ n : ℕ,
        P₂₃ * circulantThree (1 / ((2 * (n + 1) : ℕ) : ℝ)) 0 ∈ rowStochastic ℝ (Fin 3) := by
      intro n
      have hroot := circulantThreeRoot_zero_mem_rowStochastic_of_le zero_le_one h0_pos le_rfl
        (by simp) (by omega : 1 ≤ 2 * (n + 1))
      rw [circulantThreeRoot_def] at hroot
      simp only [Int.cast_zero, mul_zero, add_zero, zero_div] at hroot
      exact mul_mem P₂₃_mem_rowStochastic hroot
    refine mem_rootLimits_of_tendsto_atTop
      (c := fun n ↦ 2 * (n + 1))
      (B := fun n ↦ P₂₃ * circulantThree (1 / ((2 * (n + 1) : ℕ) : ℝ)) 0)
      hc_tend (fun n ↦ by omega) hB_sto (fun n ↦ ?_) ?_
    · have hcomm : Commute P₂₃ (circulantThree (1 / ((2 * (n + 1) : ℕ) : ℝ)) 0) := by
        rw [Commute, SemiconjBy]
        have h := circulantThree_neg_angle (1 / ((2 * (n + 1) : ℕ) : ℝ)) 0
        simp only [neg_zero] at h
        calc P₂₃ * circulantThree (1 / ((2 * (n + 1) : ℕ) : ℝ)) 0
            = (P₂₃ * circulantThree (1 / ((2 * (n + 1) : ℕ) : ℝ)) 0 * P₂₃) * P₂₃ := by
                rw [mul_assoc, P₂₃_mul_self, mul_one]
          _ = circulantThree (1 / ((2 * (n + 1) : ℕ) : ℝ)) 0 * P₂₃ := by rw [← h]
      rw [hcomm.mul_pow, pow_mul P₂₃ 2 (n + 1), sq P₂₃, P₂₃_mul_self, one_pow, one_mul,
        circulantThree_pow]
      have hne : ((2 * (n + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      congr 1
      · field_simp [hne]
      · simp
    · have h0 : Tendsto (fun n : ℕ ↦ (1 / ((2 * (n + 1) : ℕ) : ℝ), (0 : ℝ))) atTop (𝓝 (0, 0)) := by
        rw [nhds_prod_eq]
        exact (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hc_tend)).prodMk
          tendsto_const_nhds
      have hlim := tendsto_const_nhds (x := P₂₃).mul
        (continuous_circulantThree.continuousAt.tendsto.comp h0)
      simpa [Function.comp_def, circulantThree_zero_zero] using hlim
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) h
      simp [P₂₃_def] at h11
    · have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
      simp [P₂₃_def, directedCycle_apply, Nat.ModEq] at h00
    · have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
      simp [P₂₃_def, sq, directedCycle_apply, Nat.ModEq, Matrix.mul_apply,
        Fin.sum_univ_three] at h00


private lemma cycle_mul_circulant_inf_div {L : Matrix (Fin 3) (Fin 3) ℝ}
    (hL : L ∈ rowStochastic ℝ (Fin 3)) (hL3 : L ^ 3 = 1)
    (hL_comm : ∀ s' t', Commute L (circulantThree s' t'))
    {s₀ t₀' : ℝ} (hs₀ : 0 ≤ s₀)
    (hA₀_sto : circulantThree s₀ t₀' ∈ rowStochastic ℝ (Fin 3))
    (hcone : Real.sqrt 3 * |t₀'| ≤ s₀) :
    L ∈ stochasticRootLimits (L * circulantThree s₀ t₀') ∧
      coprimePosNat 3 ⊆ stochasticRootExponents (L * circulantThree s₀ t₀') := by
  let k_shift : ℤ := ⌈(t₀' - Real.pi) / (2 * Real.pi)⌉
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = 2 * Real.pi * (k_shift : ℝ) := ⟨_, rfl⟩
  let t₁ : ℝ := t₀' - K
  have ht1_eq : t₁ = t₀' - K := rfl
  have h2pi : 0 < 2 * Real.pi := by positivity
  have ht₁_mem : t₁ ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hce := Int.le_ceil ((t₀' - Real.pi) / (2 * Real.pi))
    have hlt := Int.ceil_lt_add_one ((t₀' - Real.pi) / (2 * Real.pi))
    have h1 := mul_le_mul_of_nonneg_right hce h2pi.le
    have h2 := mul_lt_mul_of_pos_right hlt h2pi
    rw [div_mul_cancel₀ _ h2pi.ne'] at h1
    rw [add_mul, one_mul, div_mul_cancel₀ _ h2pi.ne'] at h2
    have h1' : t₀' - Real.pi ≤ K := by
      rw [hK_def]; linarith [mul_comm (k_shift : ℝ) (2 * Real.pi)]
    have h2' : K < t₀' - Real.pi + 2 * Real.pi := by
      rw [hK_def]; linarith [mul_comm (k_shift : ℝ) (2 * Real.pi)]
    dsimp [t₁]
    exact ⟨by linarith [h2'], by linarith [h1']⟩
  have hA₀_eq : circulantThree s₀ t₁ = circulantThree s₀ t₀' := by
    have h : t₀' = t₁ + 2 * Real.pi * (k_shift : ℝ) := by
      rw [ht1_eq, hK_def]; ring
    rw [h, circulantThree_add_two_pi_mul_int]
  have ht₁_pos : t₁ ∈ circulantPosAngleSet s₀ := ⟨ht₁_mem, hA₀_eq ▸ hA₀_sto⟩
  have ht1_lo : -Real.pi < t₁ := ht₁_mem.1
  have ht1_hi : t₁ ≤ Real.pi := ht₁_mem.2
  have ht₁_abs : |t₁| ≤ |t₀'| := by
    rcases le_or_gt 0 t₀' with ht0_nn | ht0_neg
    · have hk_nn : 0 ≤ k_shift := by
        have hgt : (-1 : ℤ) < k_shift := by
          rw [Int.lt_ceil]; simp only [Int.cast_neg, Int.cast_one]
          rw [lt_div_iff₀ h2pi]; linarith [Real.pi_pos]
        omega
      rcases le_or_gt t₀' Real.pi with ht0_le_pi | ht0_gt_pi
      · have hk_le : k_shift ≤ 0 := Int.ceil_le.mpr (by
          rw [Int.cast_zero]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) h2pi.le)
        have hk0 : k_shift = 0 := by omega
        have hK0 : K = 0 := by rw [hK_def, hk0, Int.cast_zero, mul_zero]
        have ht1_eq0 : t₁ = t₀' := by dsimp [t₁]; linarith
        rw [ht1_eq0]
      · have hk_cast : (0 : ℝ) ≤ (k_shift : ℝ) := by exact_mod_cast hk_nn
        have hprod : 0 ≤ K := by rw [hK_def]; exact mul_nonneg h2pi.le hk_cast
        have ht₁_le : t₁ ≤ t₀' := by dsimp [t₁]; linarith
        rw [abs_of_nonneg ht0_nn, abs_le]
        exact ⟨by linarith, ht₁_le⟩
    · have hk_le : k_shift ≤ 0 :=
        Int.ceil_le.mpr (by
          rw [Int.cast_zero]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) h2pi.le)
      rcases le_or_gt (-Real.pi) t₀' with ht0_ge_mpi | ht0_lt_mpi
      · rcases lt_or_eq_of_le ht0_ge_mpi with ht0_gt_mpi | rfl
        · have hk_ge : 0 ≤ k_shift := by
            have hgt : (-1 : ℤ) < k_shift := by
              rw [Int.lt_ceil]; simp only [Int.cast_neg, Int.cast_one]
              rw [lt_div_iff₀ h2pi]; linarith [Real.pi_pos]
            omega
          have hk0 : k_shift = 0 := by omega
          have hK0 : K = 0 := by rw [hK_def, hk0, Int.cast_zero, mul_zero]
          have ht1_eq0 : t₁ = t₀' := by dsimp [t₁]; linarith
          rw [ht1_eq0]
        · rw [abs_neg, abs_of_pos Real.pi_pos, abs_le]
          exact ⟨ht1_lo.le, ht1_hi⟩
      · have hk_cast : (k_shift : ℝ) ≤ 0 := by exact_mod_cast hk_le
        have hprod : K ≤ 0 := by rw [hK_def]; exact mul_nonpos_of_nonneg_of_nonpos h2pi.le hk_cast
        have ht₁_ge : t₀' ≤ t₁ := by dsimp [t₁]; linarith
        rw [abs_of_neg ht0_neg, abs_le]
        exact ⟨by linarith, by linarith⟩
  have hcone₁ : Real.sqrt 3 * |t₁| ≤ s₀ :=
    le_trans (mul_le_mul_of_nonneg_left ht₁_abs (Real.sqrt_nonneg 3)) hcone
  let R : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun c ↦
    circulantThree (s₀ / (c : ℝ)) (t₁ / (c : ℝ))
  have hR_sto : ∀ c : ℕ, 1 ≤ c → R c ∈ rowStochastic ℝ (Fin 3) := by
    intro c hc
    rcases le_or_gt 0 t₁ with ht1_nn | ht1_neg
    · have hroot := circulantThreeRoot_zero_mem_rowStochastic_of_le hs₀ ht₁_pos ht1_nn
        (by rwa [abs_of_nonneg ht1_nn] at hcone₁) hc
      simpa [R, circulantThreeRoot_def] using hroot
    · have hneg_pos : -t₁ ∈ circulantPosAngleSet s₀ :=
        neg_mem_circulantPosAngleSet ht₁_pos (by linarith [Real.pi_pos])
      have hroot := circulantThreeRoot_zero_mem_rowStochastic_of_le hs₀ hneg_pos
        (by linarith) (by rwa [abs_of_neg ht1_neg] at hcone₁) hc
      have hconj : R c = P₂₃ * circulantThreeRoot s₀ (-t₁) c 0 * P₂₃ := by
        have h1 : circulantThreeRoot s₀ (-t₁) c 0 =
            P₂₃ * circulantThree (s₀ / (c : ℝ)) (t₁ / (c : ℝ)) * P₂₃ := by
          rw [circulantThreeRoot_def]
          simp only [Int.cast_zero, mul_zero, add_zero, neg_div, circulantThree_neg_angle]
        rw [h1, ← mul_assoc, ← mul_assoc, P₂₃_mul_self, one_mul, mul_assoc, P₂₃_mul_self, mul_one]
      rw [hconj]
      exact mul_mem (mul_mem P₂₃_mem_rowStochastic hroot) P₂₃_mem_rowStochastic
  have hR_pow : ∀ c : ℕ, 1 ≤ c → R c ^ c = circulantThree s₀ t₀' := by
    intro c hc
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [R]
    rw [circulantThree_pow, mul_div_cancel₀ _ hc_ne, mul_div_cancel₀ _ hc_ne, hA₀_eq]
  have hR_lim : Tendsto R atTop (𝓝 1) := by
    have h0 : Tendsto (fun c : ℕ ↦ (s₀ / (c : ℝ), t₁ / (c : ℝ))) atTop (𝓝 (0, 0)) := by
      rw [nhds_prod_eq]
      exact (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).prodMk
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hlim := continuous_circulantThree.continuousAt.tendsto.comp h0
    simpa [Function.comp_def, R, circulantThree_zero_zero] using hlim
  refine ⟨?_, ?_⟩
  · refine mem_rootLimits_of_tendsto_atTop
      (c := fun k ↦ 3 * k + 1) (B := fun k ↦ L * R (3 * k + 1))
      (Filter.tendsto_atTop.mpr fun N ↦ Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by omega⟩)
      (fun k ↦ by omega)
      (fun k ↦ mul_mem hL (hR_sto (3 * k + 1) (by omega)))
      (fun k ↦ ?_) ?_
    · rw [(hL_comm _ _).mul_pow, hR_pow (3 * k + 1) (by omega), pow_add, pow_mul, hL3,
        one_pow, one_mul, pow_one]
    · simpa using tendsto_const_nhds (x := L).mul
        (hR_lim.comp (Filter.tendsto_atTop.mpr fun N ↦
          Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by omega⟩))
  · rintro x ⟨hx1, hcop⟩
    refine ⟨hx1, ?_⟩
    have hmod : x % 3 = 1 ∨ x % 3 = 2 := by
      have h0 : x % 3 ≠ 0 := fun h0 ↦ by
        have hdvd : 3 ∣ Nat.gcd x 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
        rw [hcop.gcd_eq_one] at hdvd
        omega
      omega
    rcases hmod with h1 | h2
    · refine ⟨L * R x, mul_mem hL (hR_sto x hx1), ?_⟩
      rw [(hL_comm _ _).mul_pow, hR_pow x hx1]
      have hx_eq : x = 3 * (x / 3) + 1 := by omega
      conv_lhs => rw [hx_eq, pow_add, pow_mul, hL3, one_pow, one_mul, pow_one]
    · refine ⟨L ^ 2 * R x, mul_mem (pow_mem hL 2) (hR_sto x hx1), ?_⟩
      rw [((hL_comm _ _).pow_left 2).mul_pow, hR_pow x hx1, ← pow_mul]
      have hx_eq : 2 * x = 3 * (2 * (x / 3) + 1) + 1 := by omega
      conv_lhs => rw [hx_eq, pow_add, pow_mul, hL3, one_pow, one_mul, pow_one]

/-- Corollary 6.10(1): if `√3 |t₀ + 2π / 3| ≤ s₀`, then
`C₃ ∈ L_+(Γ(s₀, t₀))` and `CP(3) ⊆ P_+(Γ(s₀, t₀))`. -/
theorem circulantThree_cor_condition_for_C3_left {s₀ t₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (ht₀ : t₀ ∈ circulantPosAngleSet s₀)
    (hcone : Real.sqrt 3 * |t₀ + 2 * Real.pi / 3| ≤ s₀) :
    directedCycle ℝ 3 ∈ stochasticRootLimits (circulantThree s₀ t₀) ∧
      coprimePosNat 3 ⊆ stochasticRootExponents (circulantThree s₀ t₀) := by
  have hC3 : directedCycle ℝ 3 ∈ rowStochastic ℝ (Fin 3) := directedCycle_mem_rowStochastic ℝ 3
  have hC3_cube : (directedCycle ℝ 3) ^ 3 = 1 :=
    (directedCycle_pow_eq_one_iff (R := ℝ) (n := 3) (by norm_num) 3).mpr dvd_rfl
  have hC3_comm : ∀ s' t', Commute (directedCycle ℝ 3) (circulantThree s' t') := by
    intro s' t'
    rw [← circulantThree_zero_neg_two_pi_div_three]
    simp only [Commute, SemiconjBy, circulantThree_mul, add_comm]
  have hA₀_sto : circulantThree s₀ (t₀ + 2 * Real.pi / 3) ∈ rowStochastic ℝ (Fin 3) := by
    rw [circulantThree_add_two_pi_div_three]
    exact mul_mem (pow_mem hC3 2) ht₀.2
  have hfactor : directedCycle ℝ 3 * circulantThree s₀ (t₀ + 2 * Real.pi / 3) =
      circulantThree s₀ t₀ := by
    rw [← circulantThree_sub_two_pi_div_three]; ring_nf
  rw [← hfactor]
  exact cycle_mul_circulant_inf_div hC3 hC3_cube hC3_comm hs₀ hA₀_sto hcone

/-- Corollary 6.10(2): if `√3 |t₀ - 2π / 3| ≤ s₀`, then
`C₃ ^ 2 ∈ L_+(Γ(s₀, t₀))` and `CP(3) ⊆ P_+(Γ(s₀, t₀))`. -/
theorem circulantThree_cor_condition_for_C3_right {s₀ t₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (ht₀ : t₀ ∈ circulantPosAngleSet s₀)
    (hcone : Real.sqrt 3 * |t₀ - 2 * Real.pi / 3| ≤ s₀) :
    directedCycle ℝ 3 ^ 2 ∈ stochasticRootLimits (circulantThree s₀ t₀) ∧
      coprimePosNat 3 ⊆ stochasticRootExponents (circulantThree s₀ t₀) := by
  have hC3 : directedCycle ℝ 3 ∈ rowStochastic ℝ (Fin 3) := directedCycle_mem_rowStochastic ℝ 3
  have hC3_sq : directedCycle ℝ 3 ^ 2 ∈ rowStochastic ℝ (Fin 3) := pow_mem hC3 2
  have hC3_cube : (directedCycle ℝ 3) ^ 3 = 1 :=
    (directedCycle_pow_eq_one_iff (R := ℝ) (n := 3) (by norm_num) 3).mpr dvd_rfl
  have hC3_sq_cube : (directedCycle ℝ 3 ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hC3_cube, one_pow]
  have hC3_sq_comm : ∀ s' t', Commute (directedCycle ℝ 3 ^ 2) (circulantThree s' t') := by
    intro s' t'
    rw [← circulantThree_zero_two_pi_div_three]
    simp only [Commute, SemiconjBy, circulantThree_mul, add_comm]
  have hA₀_sto : circulantThree s₀ (t₀ - 2 * Real.pi / 3) ∈ rowStochastic ℝ (Fin 3) := by
    rw [circulantThree_sub_two_pi_div_three]
    exact mul_mem hC3 ht₀.2
  have hfactor : directedCycle ℝ 3 ^ 2 * circulantThree s₀ (t₀ - 2 * Real.pi / 3) =
      circulantThree s₀ t₀ := by
    rw [← circulantThree_add_two_pi_div_three]; ring_nf
  rw [← hfactor]
  exact cycle_mul_circulant_inf_div hC3_sq hC3_sq_cube hC3_sq_comm hs₀ hA₀_sto hcone

/-- Example 6.11 (general criterion): if `t₀ ∈ I^+(s₀) ∩ (π / 3, π]` and
`√3 |t₀ - 2π / 3| ≤ s₀ < √3 t₀`, then `I₃ ∉ L_+(Γ(s₀, t₀))`, `C₃ ^ 2 ∈ L_+(Γ(s₀, t₀))`,
and `CP(3) ⊆ P_+(Γ(s₀, t₀))`. -/
theorem circulantThree_example_criterion {s₀ t₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (ht₀ : t₀ ∈ circulantPosAngleSet s₀) (ht₀_gt : Real.pi / 3 < t₀)
    (hcone : Real.sqrt 3 * |t₀ - 2 * Real.pi / 3| ≤ s₀) (hlt : s₀ < Real.sqrt 3 * t₀) :
    1 ∉ stochasticRootLimits (circulantThree s₀ t₀) ∧
      directedCycle ℝ 3 ^ 2 ∈ stochasticRootLimits (circulantThree s₀ t₀) ∧
      coprimePosNat 3 ⊆ stochasticRootExponents (circulantThree s₀ t₀) := by
  have ht0_nonneg : 0 ≤ t₀ := le_trans (by positivity) ht₀_gt.le
  have hnot1 : 1 ∉ stochasticRootLimits (circulantThree s₀ t₀) := by
    rw [one_mem_stochasticRootLimits_circulantThree_iff hs₀ ht₀, abs_of_nonneg ht0_nonneg]
    linarith
  obtain ⟨hC3sq, hcop⟩ := circulantThree_cor_condition_for_C3_right hs₀ ht₀ hcone
  exact ⟨hnot1, hC3sq, hcop⟩

/-- Concrete witness for Example 6.11 at `(s₀, t₀) = (Real.log 2, 2π / 3)`:
`I₃ ∉ L_+(Γ(log 2, 2π / 3))`, `C₃ ^ 2 ∈ L_+(Γ(log 2, 2π / 3))`, and
`CP(3) ⊆ P_+(Γ(log 2, 2π / 3))`. -/
theorem circulantThree_log_two_two_pi_div_three_witness :
    let A := circulantThree (Real.log 2) (2 * Real.pi / 3)
    1 ∉ stochasticRootLimits A ∧
      directedCycle ℝ 3 ^ 2 ∈ stochasticRootLimits A ∧
      coprimePosNat 3 ⊆ stochasticRootExponents A := by
  intro A
  have hs₀ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ht₀ : 2 * Real.pi / 3 ∈ circulantPosAngleSet (Real.log 2) := by
    rw [circulantPosAngleSet_eq_Ioc_of_log_two_le le_rfl]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlog_lt_one : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hsqrt3_gt_one : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hlt : Real.log 2 < Real.sqrt 3 * (2 * Real.pi / 3) := by nlinarith
  exact circulantThree_example_criterion hs₀ ht₀ (by linarith [Real.pi_pos])
    (by simp [hs₀]) hlt

end InfiniteDivisibilityAndExamples

end Papers.arxiv_2409_11125

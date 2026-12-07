module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė,
   "A Comparison of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems",
   arXiv:2405.18363 (v2), https://arxiv.org/abs/2405.18363v2
   (DOI: https://doi.org/10.1137/24m1664927, SIAM J. Matrix Anal. Appl., 2025). Original paper
   copyright (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2405_18363.AugmentedSystem
public import Papers.arxiv_2405_18363.HouseholderSolversFL

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Concrete Floating-Point Augmented System Bounds (Section 4.1–4.2)

Concrete floating-point Householder-QR augmented solver bounds complementing
`Papers.arxiv_2405_18363.AugmentedSystem`:

1. **Two-sided saddle-point Lemma 4.1 (`augmentedSystem_qr_twoSided_forward_error`)**: derives the
   forward error bounds for both `δx̂ - δx` and `δr̂ - δr` under the faithful two-sided
   backward perturbation `twoSidedSaddleMatrix (A + E₁) (A + E₂)` (Higham Theorem 20.4) via
   `Matrix.bjorck_twoSidedSaddle_perturbation`. Note that the `δx̂ - δx` bound matches the
   symmetric formula verbatim, so `BjorckRecognitionCond` holds without constant changes.
2. **Concrete `flAugmentedQRSolve` Lemma 4.1 (`augmentedSystem_fl_qr_forward_error`)**: derives the
   Lemma 4.1 forward error bounds directly from `flAugmentedQRSolve` (`c = 1800`) and
   `flAugmentedQRSolve_backward_error` without external `E₁`/`E₂`/`hpert` hypotheses.
3. **Concrete `flAugmentedQRSolve` recognition
   (`augmentedSystem_fl_qr_recognition_of_bjorckCond`)**: proves `O(u)` relative solution update
   recognition at `x_i = trueSol A b` under `BjorckRecognitionCond` directly for
   `flAugmentedQRSolve`.

## Source correspondence

- `main_final.tex`: Section 4.1–4.2 (`lines 591–669`, Eqs. (41)–(45), Lemma 4.1, and Eq. (47)).
-/

public section

open PaperLib PaperLib.Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_18363

/-- **Two-sided saddle-point Lemma 4.1 forward error bound**: generalizes
`augmentedSystem_qr_forward_error` to the faithful two-sided Householder QR backward model
`twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ Sum.elim δr_hat δx_hat = Sum.elim f_hat g_hat`
(Higham Theorem 20.4). The solution bound on `‖A‖ * ‖δx_hat - δx‖` matches the symmetric case
verbatim; the residual bound includes the two-sided `3 * ‖δr_hat‖` coefficient in addition to the
`1 / √(1 - β)` form. -/
theorem augmentedSystem_qr_twoSided_forward_error {m n : ℕ} [NeZero n]
    {A E₁ E₂ : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hlt : c * (m : ℝ) * u < 1)
    (hE₁ : ‖E₁‖ ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u * ‖A‖)
    (hE₂ : ‖E₂‖ ≤ (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u * ‖A‖)
    (hβ : (Real.sqrt 2 + 1) *
      ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u) *
      rectCondNumber A < 1)
    {δr δr_hat f f_hat : EuclideanSpace ℝ (Fin m)}
    {δx δx_hat g g_hat : EuclideanSpace ℝ (Fin n)}
    (hunpert : augmentedMatrix A *ᵥ Sum.elim δr.ofLp δx.ofLp = Sum.elim f.ofLp g.ofLp)
    (hpert : Matrix.twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ Sum.elim δr_hat.ofLp δx_hat.ofLp =
      Sum.elim f_hat.ofLp g_hat.ofLp)
    (hf_hat : ‖f_hat - f‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u * (‖f_hat‖ + ‖δr_hat‖))
    (hg_hat : ‖g_hat - g‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde c m u * ‖A‖ * ‖δr_hat‖) :
    let γ := FloatingPoint.gammaTilde c m u
    let ε := (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * γ
    let β := (Real.sqrt 2 + 1) * ε * rectCondNumber A
    let χ := rectCondNumber A / Real.sqrt (1 - β)
    ‖A‖ * ‖δx_hat - δx‖ ≤ ε * χ *
        (χ * (‖δr‖ + ‖δr_hat‖) + ‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) ∧
      ‖δr_hat - δr‖ ≤ (1 / Real.sqrt (1 - β)) * ε *
          (‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) +
        ε * χ * (‖δr‖ + ‖δr_hat‖) ∧
      ‖δr_hat - δr‖ ≤ ε *
        (χ * (‖δr‖ + 3 * ‖δr_hat‖) + ‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) := by
  intro γ ε β χ
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have hA_pos : 0 < ‖A‖ :=
    (A.minSingularValue_pos_of_mulVec_injective hA).trans_le A.minSingularValue_le_opNorm
  have hγ_nn : 0 ≤ γ := FloatingPoint.gammaTilde_nonneg hc hu hlt
  have hε_nn : 0 ≤ ε := by positivity
  have hpert' : Matrix.twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ Sum.elim δr_hat.ofLp δx_hat.ofLp =
      Sum.elim (f + (f_hat - f)).ofLp (g + (g_hat - g)).ofLp := by
    simpa only [add_sub_cancel] using hpert
  obtain ⟨h1, h2, h3⟩ :=
    Matrix.bjorck_twoSidedSaddle_perturbation hA hε_nn hE₁ hE₂ hβ hunpert hpert'
  have hg_div : ‖g_hat - g‖ / ‖A‖ ≤ ε * ‖δr_hat‖ := by
    rw [div_le_iff₀ hA_pos]; exact hg_hat.trans_eq (by ring)
  have hβ_nn : 0 ≤ β := mul_nonneg (mul_nonneg (by positivity) hε_nn) (rectCondNumber_nonneg A)
  have hχ_nn : 0 ≤ χ := div_nonneg (rectCondNumber_nonneg A) (Real.sqrt_nonneg _)
  have hinv_nn : 0 ≤ 1 / Real.sqrt (1 - β) := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hsum1 : ‖f_hat - f‖ + ε * ‖A‖ * ‖δx‖ ≤ ε * (‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) := by
    linarith only [hf_hat]
  have hsum2 : ‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖ ≤ ε * (‖δr‖ + ‖δr_hat‖) := by
    linarith only [hg_div]
  refine ⟨?_, ?_, ?_⟩
  · have h1a := mul_le_mul_of_nonneg_left hsum1 hχ_nn
    have h1b := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg χ)
    have h1c := h1.trans (add_le_add h1a h1b)
    exact h1c.trans_eq (by ring)
  · have h2a := mul_le_mul_of_nonneg_left hsum1 hinv_nn
    have h2b := mul_le_mul_of_nonneg_left hsum2 hχ_nn
    have h2c := h2.trans (add_le_add h2a h2b)
    exact h2c.trans_eq (by ring)
  · have hsum3 : ‖g_hat - g‖ / ‖A‖ + ε * ‖δr‖ + 2 * ε * ‖δr_hat‖ ≤
        ε * (‖δr‖ + 3 * ‖δr_hat‖) := by
      linarith only [hg_div]
    have h3b := mul_le_mul_of_nonneg_left hsum3 hχ_nn
    have h3c := h3.trans (add_le_add hsum1 h3b)
    exact h3c.trans_eq (by ring)

/-- **Concrete Lemma 4.1 forward error bound for `flAugmentedQRSolve`**: derives Björck's coupled
forward error bounds on `‖A‖ * ‖δx̂ - δx‖` and `‖δr̂ - δr‖` directly from `flAugmentedQRSolve`
(`c = 1800`) without any external `E₁`, `E₂`, or saddle-perturbation hypotheses. -/
theorem augmentedSystem_fl_qr_forward_error {m n : ℕ} [NeZero n] (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {δr f f_hat : EuclideanSpace ℝ (Fin m)} {δx g g_hat : EuclideanSpace ℝ (Fin n)}
    (ρ : AugmentedQRSolveRound m n) {u : ℝ}
    (hu : 0 ≤ u) (hm_u : 1800 * (m : ℝ) * u < 1)
    (hβ : (Real.sqrt 2 + 1) *
      ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u) *
      rectCondNumber A < 1)
    (hρ : ρ.BoundedBy u)
    (hunpert : augmentedMatrix A *ᵥ Sum.elim δr.ofLp δx.ofLp = Sum.elim f.ofLp g.ofLp)
    (hf_hat : ‖f_hat - f‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u *
        (‖f_hat‖ + ‖WithLp.toLp 2 (flAugmentedQRSolve hnm A f_hat.ofLp g_hat.ofLp ρ).1‖))
    (hg_hat : ‖g_hat - g‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u * ‖A‖ *
        ‖WithLp.toLp 2 (flAugmentedQRSolve hnm A f_hat.ofLp g_hat.ofLp ρ).1‖) :
    let sol := flAugmentedQRSolve hnm A f_hat.ofLp g_hat.ofLp ρ
    let δr_hat : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 sol.1
    let δx_hat : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 sol.2
    let γ := FloatingPoint.gammaTilde 1800 m u
    let ε := (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * γ
    let β := (Real.sqrt 2 + 1) * ε * rectCondNumber A
    let χ := rectCondNumber A / Real.sqrt (1 - β)
    ‖A‖ * ‖δx_hat - δx‖ ≤ 2 * ε * χ *
        (χ * (‖δr‖ + ‖δr_hat‖) + ‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) ∧
      ‖δr_hat - δr‖ ≤ 2 * ε *
        (χ * (‖δr‖ + 3 * ‖δr_hat‖) + ‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) := by
  intro sol δr_hat δx_hat γ ε β χ
  obtain ⟨E₁, E₂, Δf, Δg, hE₁, hE₂, hΔf, hΔg, hsaddle⟩ :=
    flAugmentedQRSolve_backward_error hnm hA f_hat.ofLp g_hat.ofLp ρ hu hm_u hβ hρ
  have hAne : A ≠ 0 := by
    have hn_pos : 0 < n := NeZero.pos n
    intro hA0
    have h0 : A.mulVec (Pi.single ⟨0, hn_pos⟩ 1) = A.mulVec 0 := by simp [hA0]
    have h1 := congrFun (hA h0) ⟨0, hn_pos⟩
    simp at h1
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  have hγ_nn : 0 ≤ γ := FloatingPoint.gammaTilde_nonneg (by norm_num) hu hm_u
  have hε_nn : 0 ≤ ε := by positivity
  have hβ_nn : 0 ≤ β := mul_nonneg (mul_nonneg (by positivity) hε_nn) (rectCondNumber_nonneg A)
  have hχ_ge : 1 ≤ χ :=
    (one_le_rectCondNumber_le_chi hAne hβ_nn hβ).1.trans
      (one_le_rectCondNumber_le_chi hAne hβ_nn hβ).2
  have hχ_nn : 0 ≤ χ := by linarith only [hχ_ge]
  let ΔfE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 Δf
  let ΔgE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 Δg
  have hpert' : Matrix.twoSidedSaddleMatrix (A + E₁) (A + E₂) *ᵥ
      Sum.elim δr_hat.ofLp δx_hat.ofLp =
      Sum.elim (f + ((f_hat - f) + ΔfE)).ofLp (g + ((g_hat - g) + ΔgE)).ofLp := by
    have h1 : (f + ((f_hat - f) + ΔfE)).ofLp = f_hat.ofLp + Δf := by
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, ΔfE, Pi.add_apply]; ring
    have h2 : (g + ((g_hat - g) + ΔgE)).ofLp = g_hat.ofLp + Δg := by
      ext j; simp only [PiLp.add_apply, PiLp.sub_apply, ΔgE, Pi.add_apply]; ring
    rw [h1, h2]
    exact hsaddle
  obtain ⟨hb1, -, hb3⟩ :=
    Matrix.bjorck_twoSidedSaddle_perturbation hA hε_nn hE₁ hE₂ hβ hunpert hpert'
  have hf_tot : ‖(f_hat - f) + ΔfE‖ ≤ 2 * ε * (‖f_hat‖ + ‖δr_hat‖) := by
    have htri := norm_add_le (f_hat - f) ΔfE
    have hΔf' : ‖ΔfE‖ ≤ ε * (‖f_hat‖ + ‖δr_hat‖) := hΔf
    linarith only [htri, hf_hat, hΔf']
  have hg_tot : ‖(g_hat - g) + ΔgE‖ / ‖A‖ ≤ 2 * ε * ‖δr_hat‖ := by
    have htri := norm_add_le (g_hat - g) ΔgE
    have hΔg' : ‖ΔgE‖ ≤ ε * ‖A‖ * ‖δr_hat‖ := hΔg
    rw [div_le_iff₀ hA_pos]
    calc ‖(g_hat - g) + ΔgE‖ ≤ ‖g_hat - g‖ + ‖ΔgE‖ := htri
      _ ≤ ε * ‖A‖ * ‖δr_hat‖ + ε * ‖A‖ * ‖δr_hat‖ := add_le_add hg_hat hΔg'
      _ = 2 * ε * ‖δr_hat‖ * ‖A‖ := by ring
  have hsum1 : ‖(f_hat - f) + ΔfE‖ + ε * ‖A‖ * ‖δx‖ ≤
      2 * ε * (‖A‖ * ‖δx‖ + ‖f_hat‖ + ‖δr_hat‖) := by
    have hnn : 0 ≤ ε * ‖A‖ * ‖δx‖ := by positivity
    linarith only [hf_tot, hnn]
  have hsum2 : ‖(g_hat - g) + ΔgE‖ / ‖A‖ + ε * ‖δr‖ ≤
      2 * ε * (‖δr‖ + ‖δr_hat‖) := by
    have hnn : 0 ≤ ε * ‖δr‖ := by positivity
    linarith only [hg_tot, hnn]
  have hsum3 : ‖(g_hat - g) + ΔgE‖ / ‖A‖ + ε * ‖δr‖ + 2 * ε * ‖δr_hat‖ ≤
      2 * ε * (‖δr‖ + 3 * ‖δr_hat‖) := by
    have hnn1 : 0 ≤ ε * ‖δr‖ := by positivity
    have hnn2 : 0 ≤ ε * ‖δr_hat‖ := by positivity
    linarith only [hg_tot, hnn1, hnn2]
  refine ⟨?_, ?_⟩
  · have h1a := mul_le_mul_of_nonneg_left hsum1 hχ_nn
    have h1b := mul_le_mul_of_nonneg_left hsum2 (sq_nonneg χ)
    exact (hb1.trans (add_le_add h1a h1b)).trans_eq (by ring)
  · have h3b := mul_le_mul_of_nonneg_left hsum3 hχ_nn
    exact (hb3.trans (add_le_add hsum1 h3b)).trans_eq (by ring)

/-- **Concrete `BjorckRecognitionCond` sufficiency for `flAugmentedQRSolve` at `x_i = x*`**:
under `BjorckRecognitionCond A b χ (r* - r_i) δr̂_i f̂_i`, solving with `flAugmentedQRSolve` at
`x_i = trueSol A b` yields `‖δx̂_i‖₂ / ‖x*‖₂ ≤ 2 * m * n^(3/2) * γ̃_m(1800, u) = O(u)` without any
external `E₁`/`E₂` or saddle-perturbation hypotheses. -/
theorem augmentedSystem_fl_qr_recognition_of_bjorckCond {m n : ℕ} [NeZero n] (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0) (r_i : EuclideanSpace ℝ (Fin m))
    (f_hat_i : EuclideanSpace ℝ (Fin m)) (g_hat_i : EuclideanSpace ℝ (Fin n))
    (ρ : AugmentedQRSolveRound m n) {u : ℝ} (hu : 0 ≤ u) (hm_u : 1800 * (m : ℝ) * u < 1)
    (hβ : (Real.sqrt 2 + 1) *
      ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u) *
      rectCondNumber A < 1)
    (hρ : ρ.BoundedBy u)
    (hf_hat : ‖f_hat_i - (trueResidual A b - r_i)‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u *
        (‖f_hat_i‖ + ‖WithLp.toLp 2 (flAugmentedQRSolve hnm A f_hat_i.ofLp g_hat_i.ofLp ρ).1‖))
    (hg_hat : ‖g_hat_i - (-(Aᵀ.toEuclideanLin r_i))‖ ≤
      (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u * ‖A‖ *
        ‖WithLp.toLp 2 (flAugmentedQRSolve hnm A f_hat_i.ofLp g_hat_i.ofLp ρ).1‖)
    (hrec : BjorckRecognitionCond A b
      (rectCondNumber A / Real.sqrt (1 - (Real.sqrt 2 + 1) *
        ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u) *
        rectCondNumber A))
      (trueResidual A b - r_i)
      (WithLp.toLp 2 (flAugmentedQRSolve hnm A f_hat_i.ofLp g_hat_i.ofLp ρ).1)
      f_hat_i) :
    let sol := flAugmentedQRSolve hnm A f_hat_i.ofLp g_hat_i.ofLp ρ
    let δx_hat_i : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 sol.2
    ‖δx_hat_i‖ / ‖trueSol A b‖ ≤
      2 * ((m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u) := by
  intro sol δx_hat_i
  have hAne : A ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  have hx_pos : 0 < ‖trueSol A b‖ := norm_pos_iff.mpr hx
  have hγ_nn : 0 ≤ FloatingPoint.gammaTilde 1800 m u :=
    FloatingPoint.gammaTilde_nonneg (by norm_num) hu hm_u
  set ε : ℝ := (m : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) * FloatingPoint.gammaTilde 1800 m u
  have hε_nn : 0 ≤ ε := by positivity
  set β : ℝ := (Real.sqrt 2 + 1) * ε * rectCondNumber A
  have hβ_nn : 0 ≤ β := mul_nonneg (mul_nonneg (by positivity) hε_nn) (rectCondNumber_nonneg A)
  set χ : ℝ := rectCondNumber A / Real.sqrt (1 - β)
  have hχ_ge : 1 ≤ χ :=
    (one_le_rectCondNumber_le_chi hAne hβ_nn hβ).1.trans
      (one_le_rectCondNumber_le_chi hAne hβ_nn hβ).2
  have hunpert : augmentedMatrix A *ᵥ
      Sum.elim (trueResidual A b - r_i).ofLp (0 : EuclideanSpace ℝ (Fin n)).ofLp =
      Sum.elim (trueResidual A b - r_i).ofLp (-(Aᵀ.toEuclideanLin r_i)).ofLp := by
    have h := augmentedMatrix_mulVec_augmentedExactCorrection hA b (r_i, trueSol A b)
    rwa [augmentedResidual_trueSol, augmentedExactCorrection_trueSol hA] at h
  have hfe := (augmentedSystem_fl_qr_forward_error hnm hA ρ hu hm_u hβ hρ hunpert
    hf_hat hg_hat).1
  simp only [sub_zero, norm_zero, mul_zero, add_zero] at hfe
  set δr_i := trueResidual A b - r_i
  set δr_hat_i : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 sol.1
  have hinner : χ * (‖δr_i‖ + ‖δr_hat_i‖) + ‖f_hat_i‖ + ‖δr_hat_i‖ ≤
      χ * (‖δr_i‖ + 2 * ‖δr_hat_i‖ + ‖f_hat_i‖) := by
    nlinarith only [hχ_ge, norm_nonneg f_hat_i, norm_nonneg δr_hat_i]
  have hrec_mul : χ ^ 2 * (‖δr_i‖ + 2 * ‖δr_hat_i‖ + ‖f_hat_i‖) ≤ ‖A‖ * ‖trueSol A b‖ := by
    have hlt1 : χ ^ 2 * ((‖δr_i‖ + 2 * ‖δr_hat_i‖ + ‖f_hat_i‖) / (‖A‖ * ‖trueSol A b‖)) < 1 :=
      hrec
    rw [← mul_div_assoc, div_lt_one (mul_pos hA_pos hx_pos)] at hlt1
    exact hlt1.le
  rw [div_le_iff₀ hx_pos, ← mul_le_mul_iff_right₀ hA_pos]
  calc ‖A‖ * ‖δx_hat_i‖
      ≤ 2 * ε * χ * (χ * (‖δr_i‖ + ‖δr_hat_i‖) + ‖f_hat_i‖ + ‖δr_hat_i‖) := hfe
    _ ≤ 2 * ε * χ * (χ * (‖δr_i‖ + 2 * ‖δr_hat_i‖ + ‖f_hat_i‖)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 2 * ε * (χ ^ 2 * (‖δr_i‖ + 2 * ‖δr_hat_i‖ + ‖f_hat_i‖)) := by ring
    _ ≤ 2 * ε * (‖A‖ * ‖trueSol A b‖) := mul_le_mul_of_nonneg_left hrec_mul (by positivity)
    _ = ‖A‖ * (2 * ε * ‖trueSol A b‖) := by ring

end Papers.arxiv_2405_18363

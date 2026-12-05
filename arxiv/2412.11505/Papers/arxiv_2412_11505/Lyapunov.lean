module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Boţ, Dang-Khoa Nguyen, Chunxiang
   Zong, "Fast Reflected Forward-Backward algorithm: achieving fast convergence rates for convex
   optimization with linear cone constraints", arXiv:2412.11505,
   https://arxiv.org/abs/2412.11505, DOI: https://doi.org/10.1007/s10915-025-03103-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11505.LyapunovEnergy

/-!
# Lyapunov Coercivity, Parameter Truncation, and Damping Nonnegativity

Formalization of the coercivity lower bound for the perturbed Lyapunov sequence
$(\mathcal{G}_{\lambda,s,k})$ (Lemma 2.5(ii)), the parameter truncation bounds
$\delta \in (0, 1)$ and $(\underline{\lambda}, \overline{\lambda})$ ensuring eventual
nonpositivity of $R_k$ (Lemma 2.6(i)), and eventual nonnegativity of the damping coefficient
$\mu_k$ (Lemma 2.6(ii)) for the Fast Reflected Forward–Backward algorithm.

## Main declarations

- `Papers.arxiv_2412_11505.fastRFB_G_lower_bound`: eventual coercivity lower bound for
  $\mathcal{G}_{\lambda,s,k}$ (Lemma 2.5(ii)).
- `Papers.arxiv_2412_11505.fastRFB_exists_delta`,
  `Papers.arxiv_2412_11505.fastRFB_exists_lambda_bounds_and_R_nonpos`: parameter truncation
  and eventual nonpositivity $R_k \le 0$ (Lemma 2.6(i)).
- `Papers.arxiv_2412_11505.fastRFB_exists_mu_nonneg`: eventual nonnegativity $\mu_k \ge 0$
  (Lemma 2.6(ii)).
- `Papers.arxiv_2412_11505.fastRFB_lyapunov_witness_real`: non-vacuity benchmark on `ℝ`.

## Source correspondence

Anchored to `fastreflectedfb20251016.tex` (`arXiv:2412.11505`):
- `\label{lem:reg}` (Lemma 2.5(ii)): `fastRFB_G_lower_bound`.
- `\label{lem:trunc}` (Lemma 2.6): `fastRFB_exists_delta`,
  `fastRFB_exists_lambda_bounds_and_R_nonpos`, `fastRFB_exists_mu_nonneg`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2412_11505

/-! ### Lemma 2.5(ii): Coercivity Lower Bound for `G` -/

section Lemma25ii

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma fastRFB_E_decomp (M : H → Set H) (F : H → H) (p : FastRFBParams)
    (z₀ y₀ w₀ zStar : H) {lam s : ℝ} (hlam : 0 ≤ lam) (hs1 : 1 < s) (hs2 : s < 2) (k : ℕ) :
    ∃ R_rem : ℝ, 0 ≤ R_rem ∧
      fastRFB_E M F p z₀ y₀ w₀ zStar lam s k =
        (omega₀ s / (4 * s)) *
            ‖(4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
              (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
              (2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 +
          2 * lam * (p.alpha - 1 - (4 * (p.alpha - 1) / (s * p.alpha)) * lam) *
            ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2 +
          (1 / 2 : ℝ) * omega₀ s * (k : ℝ) ^ 2 *
            ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 +
          (1 / (2 * s)) * omega₀ s ^ 2 * (k : ℝ) ^ 2 *
            ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 +
          p.gamma ^ 2 * ((omega₀ s * p.c + s * omega₆ p) * (k : ℝ) + 2 * p.c * omega₆ p -
            s * p.alpha * omega₆ p ^ 2 / (p.alpha - 2)) *
            ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 +
          R_rem := by
  let x := fastRFB_z M F p z₀ y₀ w₀ k - zStar
  let dz := fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)
  let v := fastRFB_v M F p z₀ y₀ w₀ k
  have hs0 : 0 < s := by linarith
  have hs_ne : s ≠ 0 := hs0.ne'
  have ha_ne : p.alpha ≠ 0 := p.alpha_ne_zero
  have ha2_ne : p.alpha - 2 ≠ 0 := p.alpha_sub_two_pos.ne'
  have hg_ne : p.gamma ≠ 0 := p.gamma_ne_zero
  have hw6_ne : omega₆ p ≠ 0 := (omega₆_pos p).ne'
  have h1 : (omega₀ s / s) * ((1 / 2 : ℝ) * ‖(2 * lam) • x + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 -
      2 * lam ^ 2 * ‖x‖ ^ 2) =
      2 * omega₀ s * lam * p.gamma * (k : ℝ) * ⟪x, v⟫_ℝ +
        (1 / 2 : ℝ) * omega₀ s * s * p.gamma ^ 2 * (k : ℝ) ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  have hsq_sum_id : ∀ a b : H, ‖a‖ ^ 2 + ‖b‖ ^ 2 = (1 / 2 : ℝ) * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) := by
    intro a b
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  have hcombine := hsq_sum_id ((2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v)
    ((2 * lam) • x + (s * p.gamma * (k : ℝ)) • v)
  have hadd_vec : ((2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v) +
      ((2 * lam) • x + (s * p.gamma * (k : ℝ)) • v) =
      (4 * lam) • x + (2 * (k : ℝ)) • dz + (2 * s * p.gamma * (k : ℝ)) • v := by
    module
  have hsub_vec : ((2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v) -
      ((2 * lam) • x + (s * p.gamma * (k : ℝ)) • v) =
      (2 * (k : ℝ)) • dz := by
    abel
  rw [hadd_vec, hsub_vec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hcombine
  have hsplit_main :
      (1 / 2 : ℝ) * ‖(2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
          (1 / (2 * s)) * omega₀ s * ‖(2 * lam) • x + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 =
        ((s - omega₀ s) / (2 * s)) *
            ‖(2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
          (omega₀ s / (4 * s)) *
            ‖(4 * lam) • x + (2 * (k : ℝ)) • dz + (2 * s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
          (omega₀ s / s) * (k : ℝ) ^ 2 * ‖dz‖ ^ 2 := by
    have heq : (1 / (2 * s)) * omega₀ s *
        (‖(2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
          ‖(2 * lam) • x + (s * p.gamma * (k : ℝ)) • v‖ ^ 2) =
        (1 / (2 * s)) * omega₀ s *
          ((1 / 2 : ℝ) * (‖(4 * lam) • x + (2 * (k : ℝ)) • dz +
              (2 * s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
            (2 * (k : ℝ)) ^ 2 * ‖dz‖ ^ 2)) := by
      rw [hcombine]
    have hcoeff_sum : (1 / 2 : ℝ) - (s - omega₀ s) / (2 * s) = (1 / (2 * s)) * omega₀ s := by
      rw [omega₀_def]; field_simp; ring
    calc (1 / 2 : ℝ) * ‖(2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
          (1 / (2 * s)) * omega₀ s * ‖(2 * lam) • x + (s * p.gamma * (k : ℝ)) • v‖ ^ 2
        = ((s - omega₀ s) / (2 * s)) *
              ‖(2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
            (1 / (2 * s)) * omega₀ s *
              (‖(2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
                ‖(2 * lam) • x + (s * p.gamma * (k : ℝ)) • v‖ ^ 2) := by
          have h1 : (1 / 2 : ℝ) = (s - omega₀ s) / (2 * s) + (1 / (2 * s)) * omega₀ s := by
            linarith [hcoeff_sum]
          rw [h1]; ring
      _ = ((s - omega₀ s) / (2 * s)) *
              ‖(2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
            (omega₀ s / (4 * s)) *
              ‖(4 * lam) • x + (2 * (k : ℝ)) • dz + (2 * s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
            (omega₀ s / s) * (k : ℝ) ^ 2 * ‖dz‖ ^ 2 := by
          rw [heq]
          field_simp
          ring
  have hdiv_om : (omega₀ s / s) * (k : ℝ) ^ 2 =
      (1 / 2 : ℝ) * omega₀ s * (k : ℝ) ^ 2 + (1 / (2 * s)) * omega₀ s ^ 2 * (k : ℝ) ^ 2 := by
    rw [omega₀_def]
    field_simp
    ring
  have hcoeff_lam : 2 * lam * (p.alpha - 1 - lam) - (omega₀ s / s) * (2 * lam ^ 2) =
      2 * lam * (p.alpha - 1 - (4 * (p.alpha - 1) / (s * p.alpha)) * lam) +
        (4 * lam ^ 2 * (p.alpha - 2) / (s * p.alpha)) := by
    rw [omega₀_def]
    field_simp
    ring
  have hcross_w6_ex : ∃ R2 : ℝ, 0 ≤ R2 ∧
      4 * lam * p.gamma * omega₆ p * ⟪x, v⟫_ℝ +
          (s * p.alpha * p.gamma ^ 2 * omega₆ p ^ 2 / (p.alpha - 2)) * ‖v‖ ^ 2 =
        R2 - (4 * lam ^ 2 * (p.alpha - 2) / (s * p.alpha)) * ‖x‖ ^ 2 := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · refine ⟨(s * p.alpha * p.gamma ^ 2 * omega₆ p ^ 2 / (p.alpha - 2)) * ‖v‖ ^ 2, ?_, ?_⟩
      · exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs0.le p.alpha_pos.le)
          (sq_nonneg _)) (sq_nonneg _)) p.alpha_sub_two_pos.le) (sq_nonneg _)
      · ring
    · have ha2_pos : 0 < p.alpha - 2 := p.alpha_sub_two_pos
      have hw6_pos : 0 < omega₆ p := omega₆_pos p
      let R2 : ℝ := 2 * lam * p.gamma * omega₆ p *
        ‖Real.sqrt (2 * (p.alpha - 2) * lam / (s * p.alpha * p.gamma * omega₆ p)) • x +
          Real.sqrt (s * p.alpha * p.gamma * omega₆ p / (2 * (p.alpha - 2) * lam)) • v‖ ^ 2
      refine ⟨R2, mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hlam_pos.le)
        p.gamma_pos.le) hw6_pos.le) (sq_nonneg _), ?_⟩
      have hc1_pos : 0 < 2 * (p.alpha - 2) * lam / (s * p.alpha * p.gamma * omega₆ p) :=
        div_pos (mul_pos (mul_pos two_pos ha2_pos) hlam_pos)
          (mul_pos (mul_pos (mul_pos hs0 p.alpha_pos) p.gamma_pos) hw6_pos)
      have hc2_pos : 0 < s * p.alpha * p.gamma * omega₆ p / (2 * (p.alpha - 2) * lam) :=
        div_pos (mul_pos (mul_pos (mul_pos hs0 p.alpha_pos) p.gamma_pos) hw6_pos)
          (mul_pos (mul_pos two_pos ha2_pos) hlam_pos)
      dsimp only [R2]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, Real.sq_sqrt hc1_pos.le, Real.sq_sqrt hc2_pos.le,
        real_inner_smul_left, real_inner_smul_right]
      have hmul_one : Real.sqrt (2 * (p.alpha - 2) * lam / (s * p.alpha * p.gamma * omega₆ p)) *
          Real.sqrt (s * p.alpha * p.gamma * omega₆ p / (2 * (p.alpha - 2) * lam)) = 1 := by
        rw [← Real.sqrt_mul hc1_pos.le]
        have h1 : (2 * (p.alpha - 2) * lam / (s * p.alpha * p.gamma * omega₆ p)) *
            (s * p.alpha * p.gamma * omega₆ p / (2 * (p.alpha - 2) * lam)) = 1 := by
          field_simp
        rw [h1, Real.sqrt_one]
      have hid_mid :
          2 * (Real.sqrt (2 * (p.alpha - 2) * lam / (s * p.alpha * p.gamma * omega₆ p)) *
            (Real.sqrt (s * p.alpha * p.gamma * omega₆ p / (2 * (p.alpha - 2) * lam)) *
              ⟪x, v⟫_ℝ)) =
          2 * ((Real.sqrt (2 * (p.alpha - 2) * lam / (s * p.alpha * p.gamma * omega₆ p)) *
            Real.sqrt (s * p.alpha * p.gamma * omega₆ p / (2 * (p.alpha - 2) * lam))) *
              ⟪x, v⟫_ℝ) := by
        ring
      rw [hid_mid, hmul_one]
      have hlam_ne : lam ≠ 0 := hlam_pos.ne'
      field_simp
      ring
  obtain ⟨R2, hR2, hcross_w6⟩ := hcross_w6_ex
  let R1 : ℝ := ((s - omega₀ s) / (2 * s)) *
    ‖(2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v‖ ^ 2
  have hR1 : 0 ≤ R1 := by
    have hs_diff : 0 ≤ s - omega₀ s := by rw [omega₀_def]; linarith
    exact mul_nonneg (div_nonneg hs_diff (by positivity)) (sq_nonneg _)
  refine ⟨R1 + R2, add_nonneg hR1 hR2, ?_⟩
  have hE_id : fastRFB_E M F p z₀ y₀ w₀ zStar lam s k =
      (1 / 2 : ℝ) * ‖(2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
        2 * lam * (p.alpha - 1 - lam) * ‖x‖ ^ 2 +
        2 * omega₀ s * lam * p.gamma * (k : ℝ) * ⟪x, v⟫_ℝ +
        4 * lam * p.gamma * omega₆ p * ⟪x, v⟫_ℝ +
        (1 / 2 : ℝ) * p.gamma ^ 2 * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
          (s * (k : ℝ) + 2 * p.c) * ‖v‖ ^ 2 := by
    rw [fastRFB_E_def, fastRFB_u_def, omega₀_def, omega₆_def]
    dsimp only [x, dz, v]
    ring
  have hv_coeff :
      (1 / 2 : ℝ) * p.gamma ^ 2 * (omega₀ s * (k : ℝ) + 2 * omega₆ p) * (s * (k : ℝ) + 2 * p.c) -
          (1 / 2 : ℝ) * omega₀ s * s * p.gamma ^ 2 * (k : ℝ) ^ 2 -
          s * p.alpha * p.gamma ^ 2 * omega₆ p ^ 2 / (p.alpha - 2) =
        p.gamma ^ 2 * ((omega₀ s * p.c + s * omega₆ p) * (k : ℝ) + 2 * p.c * omega₆ p -
          s * p.alpha * omega₆ p ^ 2 / (p.alpha - 2)) := by
    field_simp
    ring
  rw [hE_id]
  have hE_rewrite :
      (1 / 2 : ℝ) * ‖(2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
          2 * lam * (p.alpha - 1 - lam) * ‖x‖ ^ 2 +
          2 * omega₀ s * lam * p.gamma * (k : ℝ) * ⟪x, v⟫_ℝ +
          4 * lam * p.gamma * omega₆ p * ⟪x, v⟫_ℝ +
          (1 / 2 : ℝ) * p.gamma ^ 2 * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
            (s * (k : ℝ) + 2 * p.c) * ‖v‖ ^ 2 =
        ((1 / 2 : ℝ) * ‖(2 * lam) • x + (2 * (k : ℝ)) • dz + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
            (1 / (2 * s)) * omega₀ s * ‖(2 * lam) • x + (s * p.gamma * (k : ℝ)) • v‖ ^ 2) +
          (2 * lam * (p.alpha - 1 - lam) - (omega₀ s / s) * (2 * lam ^ 2)) * ‖x‖ ^ 2 +
          (4 * lam * p.gamma * omega₆ p * ⟪x, v⟫_ℝ +
            (s * p.alpha * p.gamma ^ 2 * omega₆ p ^ 2 / (p.alpha - 2)) * ‖v‖ ^ 2) +
          ((1 / 2 : ℝ) * p.gamma ^ 2 * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
              (s * (k : ℝ) + 2 * p.c) -
            (1 / 2 : ℝ) * omega₀ s * s * p.gamma ^ 2 * (k : ℝ) ^ 2 -
            s * p.alpha * p.gamma ^ 2 * omega₆ p ^ 2 / (p.alpha - 2)) * ‖v‖ ^ 2 := by
    have h1' : (omega₀ s / s) * ((1 / 2 : ℝ) * ‖(2 * lam) • x + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 -
        2 * lam ^ 2 * ‖x‖ ^ 2) =
        (1 / (2 * s)) * omega₀ s * ‖(2 * lam) • x + (s * p.gamma * (k : ℝ)) • v‖ ^ 2 -
          (omega₀ s / s) * (2 * lam ^ 2) * ‖x‖ ^ 2 := by
      ring
    linarith [h1]
  rw [hE_rewrite, hsplit_main, hdiv_om, hcoeff_lam, hcross_w6, hv_coeff]
  have hid_final :
      R1 + (omega₀ s / (4 * s)) *
            ‖(4 * lam) • x + (2 * (k : ℝ)) • dz + (2 * s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
          ((1 / 2 : ℝ) * omega₀ s * (k : ℝ) ^ 2 + (1 / (2 * s)) * omega₀ s ^ 2 * (k : ℝ) ^ 2) *
            ‖dz‖ ^ 2 +
          (2 * lam * (p.alpha - 1 - (4 * (p.alpha - 1) / (s * p.alpha)) * lam) +
            4 * lam ^ 2 * (p.alpha - 2) / (s * p.alpha)) * ‖x‖ ^ 2 +
          (R2 - 4 * lam ^ 2 * (p.alpha - 2) / (s * p.alpha) * ‖x‖ ^ 2) +
          p.gamma ^ 2 * ((omega₀ s * p.c + s * omega₆ p) * (k : ℝ) + 2 * p.c * omega₆ p -
            s * p.alpha * omega₆ p ^ 2 / (p.alpha - 2)) * ‖v‖ ^ 2 =
        (omega₀ s / (4 * s)) *
            ‖(4 * lam) • x + (2 * (k : ℝ)) • dz + (2 * s * p.gamma * (k : ℝ)) • v‖ ^ 2 +
          2 * lam * (p.alpha - 1 - (4 * (p.alpha - 1) / (s * p.alpha)) * lam) * ‖x‖ ^ 2 +
          (1 / 2 : ℝ) * omega₀ s * (k : ℝ) ^ 2 * ‖dz‖ ^ 2 +
          (1 / (2 * s)) * omega₀ s ^ 2 * (k : ℝ) ^ 2 * ‖dz‖ ^ 2 +
          p.gamma ^ 2 * ((omega₀ s * p.c + s * omega₆ p) * (k : ℝ) + 2 * p.c * omega₆ p -
            s * p.alpha * omega₆ p ^ 2 / (p.alpha - 2)) * ‖v‖ ^ 2 +
          (R1 + R2) := by
    ring
  dsimp only [R1] at hid_final ⊢
  linarith

private lemma fastRFB_G_quad1_nonneg (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {s : ℝ} (hs2 : s < 2) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ (1 / 2 : ℝ) * omega₀ s * (k : ℝ) ^ 2 *
          ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 -
        2 * omega₀ s * p.gamma * (k : ℝ) ^ 2 *
          ⟪fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1),
            F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ +
        omega₀ s * p.gamma ^ 3 * p.L * (k : ℝ) ^ 2 *
          ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 := by
  let dz := fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)
  let dF := F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))
  let dv := fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)
  have h0 : 0 < omega₀ s := omega₀_pos hs2
  have hlip : ‖dF‖ ≤ p.gamma * p.L * ‖dv‖ := by
    rcases k with _ | m
    · exact absurd hk (by omega)
    · have hm : 1 ≤ m := by omega
      simpa only [dF, dv, Nat.succ_sub_one, fastRFB_xi_add_F_sub_v] using
        fastRFB_lip_bound_mul_gamma_L M p hF_lip z₀ y₀ w₀ hm
  have hlip_sq : 2 * p.gamma ^ 2 * ‖dF‖ ^ 2 ≤ p.gamma ^ 3 * p.L * ‖dv‖ ^ 2 := by
    have hsq : ‖dF‖ ^ 2 ≤ (p.gamma * p.L * ‖dv‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg dF, norm_nonneg dv, p.gamma_pos, p.L_pos]) hlip
    have h2 : 2 * p.gamma ^ 2 * (p.gamma * p.L * ‖dv‖) ^ 2 =
        (2 * p.gamma * p.L) * (p.gamma ^ 3 * p.L * ‖dv‖ ^ 2) := by ring
    have h3 : 2 * p.gamma ^ 2 * ‖dF‖ ^ 2 ≤
        (2 * p.gamma * p.L) * (p.gamma ^ 3 * p.L * ‖dv‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq h2
    have hgl_nn : 0 ≤ p.gamma ^ 3 * p.L * ‖dv‖ ^ 2 :=
      mul_nonneg (mul_nonneg (pow_nonneg p.gamma_pos.le 3) p.L_pos.le) (sq_nonneg _)
    exact h3.trans (mul_le_of_le_one_left hgl_nn p.two_mul_gamma_mul_L_lt_one.le)
  have hsq_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖dz‖ ^ 2 - 2 * p.gamma * ⟪dz, dF⟫_ℝ +
      2 * p.gamma ^ 2 * ‖dF‖ ^ 2 := by
    have h := norm_sub_sq_real dz ((2 * p.gamma) • dF)
    rw [norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs] at h
    linarith [sq_nonneg ‖dz - (2 * p.gamma) • dF‖]
  have hcomb : 0 ≤ omega₀ s * (k : ℝ) ^ 2 *
      ((1 / 2 : ℝ) * ‖dz‖ ^ 2 - 2 * p.gamma * ⟪dz, dF⟫_ℝ + p.gamma ^ 3 * p.L * ‖dv‖ ^ 2) :=
    mul_nonneg (mul_nonneg h0.le (sq_nonneg _)) (by linarith)
  linarith

private lemma fastRFB_G_quad2_nonneg (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ : H) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ (1 / (4 * s)) * omega₀ s ^ 2 * (k : ℝ) ^ 2 *
          ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 -
        4 * omega₆ p * p.gamma * (k : ℝ) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1),
            F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ +
        (16 * omega₆ p ^ 2 * s / omega₀ s ^ 2) * p.gamma ^ 4 * p.L ^ 2 *
          ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 := by
  let dz := fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)
  let dF := F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))
  let dv := fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)
  have h0 : 0 < omega₀ s := omega₀_pos hs2
  have h6 : 0 < omega₆ p := omega₆_pos p
  have h0_ne : omega₀ s ≠ 0 := h0.ne'
  have hs_ne : s ≠ 0 := hs0.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlip : ‖dF‖ ≤ p.gamma * p.L * ‖dv‖ := by
    rcases k with _ | m
    · exact absurd hk (by omega)
    · have hm : 1 ≤ m := by omega
      simpa only [dF, dv, Nat.succ_sub_one, fastRFB_xi_add_F_sub_v] using
        fastRFB_lip_bound_mul_gamma_L M p hF_lip z₀ y₀ w₀ hm
  have hlip_sq : p.gamma ^ 2 * ‖dF‖ ^ 2 ≤ p.gamma ^ 4 * p.L ^ 2 * ‖dv‖ ^ 2 := by
    have hsq : ‖dF‖ ^ 2 ≤ (p.gamma * p.L * ‖dv‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg dF, norm_nonneg dv, p.gamma_pos, p.L_pos]) hlip
    calc p.gamma ^ 2 * ‖dF‖ ^ 2 ≤ p.gamma ^ 2 * (p.gamma * p.L * ‖dv‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = p.gamma ^ 4 * p.L ^ 2 * ‖dv‖ ^ 2 := by ring
  have hquad_dF : 0 ≤ (1 / (4 * s)) * omega₀ s ^ 2 * (k : ℝ) ^ 2 * ‖dz‖ ^ 2 -
      4 * omega₆ p * p.gamma * (k : ℝ) * ⟪dz, dF⟫_ℝ +
      (16 * omega₆ p ^ 2 * s / omega₀ s ^ 2) * p.gamma ^ 2 * ‖dF‖ ^ 2 := by
    let A : ℝ := (1 / (4 * s)) * omega₀ s ^ 2 * (k : ℝ) ^ 2
    let B : ℝ := -(2 * omega₆ p * p.gamma * (k : ℝ))
    let C : ℝ := (16 * omega₆ p ^ 2 * s / omega₀ s ^ 2) * p.gamma ^ 2
    have hA : 0 < A := by
      dsimp only [A]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      positivity
    have hdisc : B ^ 2 - A * C ≤ 0 := by
      dsimp only [A, B, C]
      have h0_sq_ne : omega₀ s ^ 2 ≠ 0 := pow_ne_zero 2 h0_ne
      have h0_eq : (-(2 * omega₆ p * p.gamma * (k : ℝ))) ^ 2 -
          1 / (4 * s) * omega₀ s ^ 2 * (k : ℝ) ^ 2 *
            (16 * omega₆ p ^ 2 * s / omega₀ s ^ 2 * p.gamma ^ 2) = 0 := by
        field_simp [hs_ne, h0_sq_ne]
        ring
      exact h0_eq.le
    have hq := lem_quad_nonneg hA hdisc dz dF
    dsimp only [A, B, C] at hq
    linarith
  have hmono : (16 * omega₆ p ^ 2 * s / omega₀ s ^ 2) * p.gamma ^ 2 * ‖dF‖ ^ 2 ≤
      (16 * omega₆ p ^ 2 * s / omega₀ s ^ 2) * p.gamma ^ 4 * p.L ^ 2 * ‖dv‖ ^ 2 := by
    have hfac : 0 ≤ 16 * omega₆ p ^ 2 * s / omega₀ s ^ 2 := by positivity
    calc (16 * omega₆ p ^ 2 * s / omega₀ s ^ 2) * p.gamma ^ 2 * ‖dF‖ ^ 2
        = (16 * omega₆ p ^ 2 * s / omega₀ s ^ 2) * (p.gamma ^ 2 * ‖dF‖ ^ 2) := by ring
      _ ≤ (16 * omega₆ p ^ 2 * s / omega₀ s ^ 2) * (p.gamma ^ 4 * p.L ^ 2 * ‖dv‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hlip_sq hfac
      _ = (16 * omega₆ p ^ 2 * s / omega₀ s ^ 2) * p.gamma ^ 4 * p.L ^ 2 * ‖dv‖ ^ 2 := by ring
  linarith

/-- Eventual coercivity lower bound for the perturbed Lyapunov sequence
$\mathcal{G}_{\lambda,s,k}$ for $0 \le \lambda$ and $1 < s < 2$. -/
theorem fastRFB_G_lower_bound (M : H → Set H) {F : H → H} (p : FastRFBParams)
    (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ p.L * ‖x - y‖)
    (z₀ y₀ w₀ zStar : H) {lam s : ℝ} (hlam0 : 0 ≤ lam) (hs1 : 1 < s) (hs2 : s < 2) :
    ∃ k₁ : ℕ, 2 ≤ k₁ ∧ ∀ k : ℕ, k₁ ≤ k →
      (omega₀ s / (4 * s)) *
          ‖(4 * lam) • (fastRFB_z M F p z₀ y₀ w₀ k - zStar) +
            (2 * (k : ℝ)) • (fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)) +
            (2 * s * p.gamma * (k : ℝ)) • fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 +
        omega₀ s ^ 2 / (4 * s) * (k : ℝ) ^ 2 *
          ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 +
        2 * lam * (p.alpha - 1 - (4 * (p.alpha - 1) / (s * p.alpha)) * lam) *
          ‖fastRFB_z M F p z₀ y₀ w₀ k - zStar‖ ^ 2 ≤
      fastRFB_G M F p z₀ y₀ w₀ zStar lam s k := by
  have hs0 : 0 < s := by linarith
  have h0 : 0 < omega₀ s := omega₀_pos hs2
  have hc_pos : 0 < omega₀ s * p.c + s * omega₆ p := omega₀_mul_c_add_s_mul_omega₆_pos p hs2
  let C_v : ℝ := s * p.alpha * omega₆ p ^ 2 / (p.alpha - 2) - 2 * p.c * omega₆ p
  obtain ⟨N_v, hN_v⟩ := exists_nat_gt (C_v / (omega₀ s * p.c + s * omega₆ p))
  let C_dv : ℝ := 16 * omega₆ p ^ 2 * s / omega₀ s ^ 2
  obtain ⟨N_dv, hN_dv⟩ := exists_nat_gt (C_dv * (p.gamma * p.L / omega₀ s))
  let k₁ : ℕ := max 2 (max N_v N_dv)
  refine ⟨k₁, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hk_v : N_v ≤ k := ((le_max_left N_v N_dv).trans (le_max_right 2 _)).trans hk
  have hk_dv : N_dv ≤ k := ((le_max_right N_v N_dv).trans (le_max_right 2 _)).trans hk
  obtain ⟨R_rem, hR_rem, hE_eq⟩ := fastRFB_E_decomp M F p z₀ y₀ w₀ zStar hlam0 hs1 hs2 k
  have hq1 := fastRFB_G_quad1_nonneg M p hF_lip z₀ y₀ w₀ hs2 hk2
  have hq2 := fastRFB_G_quad2_nonneg M p hF_lip z₀ y₀ w₀ hs0 hs2 hk2
  have hv_nonneg : 0 ≤ p.gamma ^ 2 * ((omega₀ s * p.c + s * omega₆ p) * (k : ℝ) +
      2 * p.c * omega₆ p - s * p.alpha * omega₆ p ^ 2 / (p.alpha - 2)) *
      ‖fastRFB_v M F p z₀ y₀ w₀ k‖ ^ 2 := by
    have hlin : C_v / (omega₀ s * p.c + s * omega₆ p) < (k : ℝ) :=
      hN_v.trans_le (Nat.cast_le.mpr hk_v)
    have hcoeff : 0 ≤ (omega₀ s * p.c + s * omega₆ p) * (k : ℝ) + 2 * p.c * omega₆ p -
        s * p.alpha * omega₆ p ^ 2 / (p.alpha - 2) := by
      have hmul := (div_lt_iff₀ hc_pos).mp hlin
      dsimp only [C_v] at hmul
      linarith
    exact mul_nonneg (mul_nonneg (sq_nonneg _) hcoeff) (sq_nonneg _)
  have hdv_nonneg : 0 ≤ (p.gamma ^ 4 * p.L ^ 2 * p.c * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
        Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) +
      p.gamma ^ 3 * p.L * (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ((k : ℝ) + p.alpha - p.c) -
      omega₀ s * p.gamma ^ 3 * p.L * (k : ℝ) ^ 2 - C_dv * p.gamma ^ 4 * p.L ^ 2) *
      ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 := by
    have hk_dv_lt : C_dv * (p.gamma * p.L / omega₀ s) < (k : ℝ) :=
      hN_dv.trans_le (Nat.cast_le.mpr hk_dv)
    have hgl_nonneg : 0 ≤ p.gamma ^ 3 * p.L := mul_nonneg (pow_nonneg p.gamma_pos.le 3) p.L_pos.le
    have hsqrt_nonneg : 0 ≤ p.gamma ^ 4 * p.L ^ 2 * p.c * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
        Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) := by
      have h6 : 0 ≤ omega₀ s * (k : ℝ) + 2 * omega₆ p := (omega₀_mul_add_two_omega₆_pos p hs2 k).le
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg p.gamma_pos.le 4)
        (sq_nonneg _)) p.c_pos.le) h6) (Real.sqrt_nonneg _)
    have hmain_diff : C_dv * p.gamma ^ 4 * p.L ^ 2 ≤
        p.gamma ^ 3 * p.L * ((omega₀ s * (k : ℝ) + 2 * omega₆ p) * ((k : ℝ) + p.alpha - p.c) -
          omega₀ s * (k : ℝ) ^ 2) := by
      have hk_gt : C_dv * (p.gamma * p.L) < omega₀ s * (k : ℝ) := by
        have h0_ne : omega₀ s ≠ 0 := h0.ne'
        have h1 : C_dv * (p.gamma * p.L / omega₀ s) * omega₀ s < (k : ℝ) * omega₀ s :=
          mul_lt_mul_of_pos_right hk_dv_lt h0
        have h2 : C_dv * (p.gamma * p.L / omega₀ s) * omega₀ s = C_dv * (p.gamma * p.L) := by
          field_simp
        linarith
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hac : 1 < p.alpha - p.c := p.one_lt_alpha_sub_c
      have h6 : 1 < omega₆ p := one_lt_omega₆ p
      have hsub_ge : omega₀ s * (k : ℝ) ≤
          (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ((k : ℝ) + p.alpha - p.c) -
            omega₀ s * (k : ℝ) ^ 2 := by
        have hid : (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ((k : ℝ) + p.alpha - p.c) -
            omega₀ s * (k : ℝ) ^ 2 =
            omega₀ s * (p.alpha - p.c) * (k : ℝ) + 2 * omega₆ p * ((k : ℝ) + p.alpha - p.c) := by
          ring
        rw [hid]
        have hterm1 : omega₀ s * (k : ℝ) ≤ omega₀ s * (p.alpha - p.c) * (k : ℝ) := by
          have h0k : 0 ≤ omega₀ s * (k : ℝ) := mul_nonneg h0.le hk_pos.le
          nlinarith
        have hterm2 : 0 ≤ 2 * omega₆ p * ((k : ℝ) + p.alpha - p.c) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      calc C_dv * p.gamma ^ 4 * p.L ^ 2
          = p.gamma ^ 3 * p.L * (C_dv * (p.gamma * p.L)) := by ring
        _ ≤ p.gamma ^ 3 * p.L * (omega₀ s * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hk_gt.le hgl_nonneg
        _ ≤ p.gamma ^ 3 * p.L * ((omega₀ s * (k : ℝ) + 2 * omega₆ p) * ((k : ℝ) + p.alpha - p.c) -
              omega₀ s * (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsub_ge hgl_nonneg
    have hcoeff_dv : 0 ≤ p.gamma ^ 4 * p.L ^ 2 * p.c * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
          Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) +
        p.gamma ^ 3 * p.L * (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ((k : ℝ) + p.alpha - p.c) -
        omega₀ s * p.gamma ^ 3 * p.L * (k : ℝ) ^ 2 - C_dv * p.gamma ^ 4 * p.L ^ 2 := by
      linarith
    exact mul_nonneg hcoeff_dv (sq_nonneg _)
  have hG_eq : fastRFB_G M F p z₀ y₀ w₀ zStar lam s k =
      fastRFB_E M F p z₀ y₀ w₀ zStar lam s k -
        2 * omega₀ s * p.gamma * (k : ℝ) ^ 2 *
          ⟪fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1),
            F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ -
        4 * omega₆ p * p.gamma * (k : ℝ) *
          ⟪fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1),
            F (fastRFB_z M F p z₀ y₀ w₀ k) - F (fastRFB_w M F p z₀ y₀ w₀ (k - 1))⟫_ℝ +
        (p.gamma ^ 4 * p.L ^ 2 * p.c * (omega₀ s * (k : ℝ) + 2 * omega₆ p) *
            Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) +
          p.gamma ^ 3 * p.L * (omega₀ s * (k : ℝ) + 2 * omega₆ p) * ((k : ℝ) + p.alpha - p.c)) *
          ‖fastRFB_v M F p z₀ y₀ w₀ k - fastRFB_v M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 := by
    rw [fastRFB_G_def, omega₀_def, omega₆_def]
    ring
  rw [hG_eq, hE_eq]
  have hdz_split : (1 / (2 * s)) * omega₀ s ^ 2 * (k : ℝ) ^ 2 *
        ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 =
      omega₀ s ^ 2 / (4 * s) * (k : ℝ) ^ 2 *
          ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 +
        (1 / (4 * s)) * omega₀ s ^ 2 * (k : ℝ) ^ 2 *
          ‖fastRFB_z M F p z₀ y₀ w₀ k - fastRFB_z M F p z₀ y₀ w₀ (k - 1)‖ ^ 2 := by
    ring
  dsimp only [C_dv] at hdv_nonneg
  linarith

end Lemma25ii

/-! ### Lemma 2.6: Parameter Truncation and Eventual Nonnegativity of `μ_k` -/

section Lemma26

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma fastRFB_delta_bounds_lt_one (p : FastRFBParams) {s : ℝ}
    (hs1 : 1 + p.alpha / (4 * p.c - p.alpha) < s) (hs2 : s < 2) :
    (s * (p.alpha - 2) + 2 * (2 * p.c - s)) / (4 * s * (p.c - 1)) < 1 ∧
      (-(2 - s) * (p.alpha - 1) - s + 2 * p.c) / (s * (p.c - 1)) < 1 := by
  have hs0 : 0 < s := by
    have h4c : 0 < 4 * p.c - p.alpha := p.four_mul_c_sub_alpha_pos
    have hdiv : 0 < p.alpha / (4 * p.c - p.alpha) := div_pos p.alpha_pos h4c
    linarith
  have hc1 : 0 < p.c - 1 := p.c_sub_one_pos
  have h1 : (s * (p.alpha - 2) + 2 * (2 * p.c - s)) / (4 * s * (p.c - 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    have h4c : 0 < 4 * p.c - p.alpha := p.four_mul_c_sub_alpha_pos
    have hs_mul : (4 * p.c - p.alpha) + p.alpha < s * (4 * p.c - p.alpha) := by
      have h := (div_lt_iff₀ h4c).mp (by linarith : p.alpha / (4 * p.c - p.alpha) < s - 1)
      linarith
    linarith
  have h2 : (-(2 - s) * (p.alpha - 1) - s + 2 * p.c) / (s * (p.c - 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hneg : s - 2 < 0 := by linarith
    have hfactor : -(2 - s) * (p.alpha - 1) - s + 2 * p.c - s * (p.c - 1) =
        (s - 2) * (p.alpha - 1 - p.c) := by ring
    have hac : 0 < p.alpha - 1 - p.c := p.alpha_sub_one_sub_c_pos
    have hmul : (s - 2) * (p.alpha - 1 - p.c) < 0 := mul_neg_of_neg_of_pos hneg hac
    linarith
  exact ⟨h1, h2⟩

/-- Existence of a truncation weight $\delta \in (0, 1)$ when
$1 + \frac{\alpha}{4c - \alpha} < s < 2$, satisfying both square-root lower bounds required
for the sign analysis of $R_k$. -/
theorem fastRFB_exists_delta (p : FastRFBParams) {s : ℝ}
    (hs1 : 1 + p.alpha / (4 * p.c - p.alpha) < s) (hs2 : s < 2) :
    ∃ delta : ℝ,
      Real.sqrt ((s * (p.alpha - 2) + 2 * (2 * p.c - s)) / (4 * s * (p.c - 1))) < delta ∧
        Real.sqrt ((-(2 - s) * (p.alpha - 1) - s + 2 * p.c) / (s * (p.c - 1))) < delta ∧
        delta < 1 ∧ 0 < delta := by
  obtain ⟨hb1, hb2⟩ := fastRFB_delta_bounds_lt_one p hs1 hs2
  let m1 : ℝ := Real.sqrt ((s * (p.alpha - 2) + 2 * (2 * p.c - s)) / (4 * s * (p.c - 1)))
  let m2 : ℝ := Real.sqrt ((-(2 - s) * (p.alpha - 1) - s + 2 * p.c) / (s * (p.c - 1)))
  have hm1_lt : m1 < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa [one_pow] using hb1)
  have hm2_lt : m2 < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa [one_pow] using hb2)
  let M : ℝ := max m1 m2
  have hM_nn : 0 ≤ M := le_max_of_le_left (Real.sqrt_nonneg _)
  have hM_lt : M < 1 := max_lt hm1_lt hm2_lt
  refine ⟨(M + 1) / 2, ?_, ?_, by linarith, by linarith⟩
  · exact (le_max_left m1 m2).trans_lt (by linarith)
  · exact (le_max_right m1 m2).trans_lt (by linarith)

private lemma fastRFB_R_eventually_nonpos (M : H → Set H) (F : H → H)
    (p : FastRFBParams) (z₀ y₀ w₀ : H) {lam s delta : ℝ}
    (hs1 : 1 < s) (hs2 : s < 2) (hdelta_pos : 0 < delta)
    (hlam_le : lam ≤ p.alpha - 1)
    (hquad : omega₁ p lam s ^ 2 - 2 * delta ^ 2 * omega₃ p lam * omega₄ p s < 0) :
    ∃ k_lam : ℕ, 1 ≤ k_lam ∧ ∀ k : ℕ, k_lam ≤ k →
      fastRFB_R M F p z₀ y₀ w₀ lam s delta k ≤ 0 := by
  have hs0 : 0 < s := by linarith
  have h0 : 0 < omega₀ s := omega₀_pos hs2
  have h3 : omega₃ p lam ≤ 0 := omega₃_nonpos p hlam_le
  have h4 : omega₄ p s < 0 := omega₄_neg p hs0
  have h5 : 0 < omega₅ p s := omega₅_pos p hs2
  have h6 : 0 < omega₆ p := omega₆_pos p
  have h7 : 0 < omega₇ p s := omega₇_pos p hs1
  let eta : ℝ := 2 * delta ^ 2 * omega₃ p lam * omega₄ p s - omega₁ p lam s ^ 2
  have heta : 0 < eta := by dsimp only [eta]; linarith
  let A_rad : ℝ := omega₀ s + 2 * omega₆ p
  let B_rad : ℝ := omega₅ p s + (omega₅ p s + omega₇ p s)
  let C_v : ℝ := p.c * Real.sqrt A_rad + s * omega₆ p
  let C_z : ℝ := Real.sqrt B_rad
  have hA_rad_nn : 0 ≤ A_rad := by dsimp only [A_rad]; linarith
  have hB_rad_nn : 0 ≤ B_rad := by dsimp only [B_rad]; linarith
  have hCv_nn : 0 ≤ C_v := by
    dsimp only [C_v]
    exact add_nonneg (mul_nonneg p.c_pos.le (Real.sqrt_nonneg _)) (mul_nonneg hs0.le h6.le)
  have hCz_nn : 0 ≤ C_z := Real.sqrt_nonneg _
  let K_disc : ℝ := 2 * delta ^ 2 * ((-omega₃ p lam) * C_v + (-omega₄ p s) * C_z) +
    2 * |omega₁ p lam s * omega₂ p lam s| + omega₂ p lam s ^ 2
  have hK_nn : 0 ≤ K_disc := by
    dsimp only [K_disc]
    have h3n : 0 ≤ -omega₃ p lam := by linarith
    have h4n : 0 ≤ -omega₄ p s := by linarith
    have hd2 : 0 ≤ 2 * delta ^ 2 := mul_nonneg two_pos.le (sq_nonneg _)
    have hlin : 0 ≤ (-omega₃ p lam) * C_v + (-omega₄ p s) * C_z :=
      add_nonneg (mul_nonneg h3n hCv_nn) (mul_nonneg h4n hCz_nn)
    have hfirst : 0 ≤ 2 * delta ^ 2 * ((-omega₃ p lam) * C_v + (-omega₄ p s) * C_z) :=
      mul_nonneg hd2 hlin
    have hsecond : 0 ≤ 2 * |omega₁ p lam s * omega₂ p lam s| :=
      mul_nonneg two_pos.le (abs_nonneg _)
    exact add_nonneg (add_nonneg hfirst hsecond) (sq_nonneg _)
  obtain ⟨N_v, hN_v⟩ := exists_nat_gt ((C_v / (-omega₄ p s)) ^ 2 + 1)
  obtain ⟨N_disc, hN_disc⟩ := exists_nat_gt ((K_disc / eta) ^ 2 + 1)
  let k_lam : ℕ := max 1 (max N_v N_disc)
  refine ⟨k_lam, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_ge_one : (1 : ℝ) ≤ k := by norm_cast
  have hk_v : N_v ≤ k := ((le_max_left N_v N_disc).trans (le_max_right 1 _)).trans hk
  have hk_disc : N_disc ≤ k := ((le_max_right N_v N_disc).trans (le_max_right 1 _)).trans hk
  have hsqrt_k_ge_one : 1 ≤ Real.sqrt (k : ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hkrt : 1 ≤ (k : ℝ) * Real.sqrt (k : ℝ) := by
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (k : ℝ) * Real.sqrt (k : ℝ) := mul_le_mul hk_ge_one hsqrt_k_ge_one zero_le_one hk_pos.le
  have hrad_A : Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) ≤
      Real.sqrt A_rad * Real.sqrt (k : ℝ) := by
    have hle : omega₀ s * (k : ℝ) + 2 * omega₆ p ≤ A_rad * (k : ℝ) := by
      dsimp only [A_rad]; nlinarith
    rw [← Real.sqrt_mul hA_rad_nn]
    exact Real.sqrt_le_sqrt hle
  have hrad_B : Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) ≤
      C_z * Real.sqrt (k : ℝ) := by
    have hle : omega₅ p s * ((k : ℝ) + 1) + omega₇ p s ≤ B_rad * (k : ℝ) := by
      dsimp only [B_rad]; nlinarith
    dsimp only [C_z]
    rw [← Real.sqrt_mul hB_rad_nn]
    exact Real.sqrt_le_sqrt hle
  have hCv_le : p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) + s * omega₆ p ≤
      C_v * Real.sqrt (k : ℝ) := by
    have h1 : p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) ≤
        p.c * Real.sqrt A_rad * Real.sqrt (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hrad_A p.c_pos.le
      linarith
    have h2 : s * omega₆ p ≤ s * omega₆ p * Real.sqrt (k : ℝ) := by
      have hsw6 : 0 ≤ s * omega₆ p := mul_nonneg hs0.le h6.le
      nlinarith
    dsimp only [C_v]
    linarith
  have ha_neg : omega₄ p s * (k : ℝ) + p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) +
      s * omega₆ p < 0 := by
    have h4neg : 0 < -omega₄ p s := by linarith
    have hgt : (C_v / (-omega₄ p s)) ^ 2 < (k : ℝ) := by
      have h1 : (C_v / (-omega₄ p s)) ^ 2 + 1 < (k : ℝ) := hN_v.trans_le (Nat.cast_le.mpr hk_v)
      linarith
    have hlt_sqrt : C_v / (-omega₄ p s) < Real.sqrt (k : ℝ) := by
      calc C_v / (-omega₄ p s) = Real.sqrt ((C_v / (-omega₄ p s)) ^ 2) :=
            (Real.sqrt_sq (div_nonneg hCv_nn h4neg.le)).symm
        _ < Real.sqrt (k : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    have hmul : C_v < (-omega₄ p s) * Real.sqrt (k : ℝ) := by
      have h := (div_lt_iff₀ h4neg).mp hlt_sqrt
      linarith
    have hmul2 : C_v * Real.sqrt (k : ℝ) < (-omega₄ p s) * Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
      mul_lt_mul_of_pos_right hmul (Real.sqrt_pos.mpr hk_pos)
    have hsqrt_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = k := Real.mul_self_sqrt hk_pos.le
    have hid : (-omega₄ p s) * Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (-omega₄ p s) * (k : ℝ) := by
      rw [mul_assoc, hsqrt_sq]
    linarith
  let A_q : ℝ := 2 * delta * (omega₃ p lam * (k : ℝ) +
    Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s))
  let B_q : ℝ := p.gamma * (omega₁ p lam s * (k : ℝ) + omega₂ p lam s)
  let C_q : ℝ := delta * p.gamma ^ 2 *
    (omega₄ p s * (k : ℝ) + p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) +
      s * omega₆ p)
  have hC_neg : C_q < 0 := by
    dsimp only [C_q]
    exact mul_neg_of_pos_of_neg (mul_pos hdelta_pos (sq_pos_of_pos p.gamma_pos)) ha_neg
  have hK_disc_bound : K_disc < eta * Real.sqrt (k : ℝ) := by
    have hgt : (K_disc / eta) ^ 2 < (k : ℝ) := by
      have h1 : (K_disc / eta) ^ 2 + 1 < (k : ℝ) := hN_disc.trans_le (Nat.cast_le.mpr hk_disc)
      linarith
    have hlt_sqrt : K_disc / eta < Real.sqrt (k : ℝ) := by
      calc K_disc / eta = Real.sqrt ((K_disc / eta) ^ 2) :=
            (Real.sqrt_sq (div_nonneg hK_nn heta.le)).symm
        _ < Real.sqrt (k : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    have h := (div_lt_iff₀ heta).mp hlt_sqrt
    linarith
  have hK_k2 : K_disc * (k : ℝ) * Real.sqrt (k : ℝ) ≤ eta * (k : ℝ) ^ 2 := by
    have h1 : K_disc * ((k : ℝ) * Real.sqrt (k : ℝ)) <
        eta * Real.sqrt (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) :=
      mul_lt_mul_of_pos_right hK_disc_bound (mul_pos hk_pos (Real.sqrt_pos.mpr hk_pos))
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = k := Real.mul_self_sqrt hk_pos.le
    have hid : eta * Real.sqrt (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) = eta * (k : ℝ) ^ 2 := by
      calc eta * Real.sqrt (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ))
          = eta * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
        _ = eta * (k : ℝ) ^ 2 := by rw [hsq]; ring
    linarith
  have hdisc_scaled : B_q ^ 2 - A_q * C_q ≤ 0 := by
    have hprod_id : B_q ^ 2 - A_q * C_q = p.gamma ^ 2 *
        ((omega₁ p lam s * (k : ℝ) + omega₂ p lam s) ^ 2 -
          2 * delta ^ 2 * (omega₃ p lam * (k : ℝ) +
            Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s)) *
            (omega₄ p s * (k : ℝ) + p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) +
              s * omega₆ p)) := by
      dsimp only [A_q, B_q, C_q]
      ring
    rw [hprod_id]
    refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
    let rv : ℝ := p.c * Real.sqrt (omega₀ s * (k : ℝ) + 2 * omega₆ p) + s * omega₆ p
    let rz : ℝ := Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s)
    have hrv_nn : 0 ≤ rv :=
      add_nonneg (mul_nonneg p.c_pos.le (Real.sqrt_nonneg _)) (mul_nonneg hs0.le h6.le)
    have hrz_nn : 0 ≤ rz := Real.sqrt_nonneg _
    have hprod_bound : omega₃ p lam * omega₄ p s * (k : ℝ) ^ 2 +
          (omega₃ p lam * rv + omega₄ p s * rz) * (k : ℝ) ≤
        (omega₃ p lam * (k : ℝ) + rz) * (omega₄ p s * (k : ℝ) + rv) := by
      have hrv_rz : 0 ≤ rv * rz := mul_nonneg hrv_nn hrz_nn
      have hid : (omega₃ p lam * (k : ℝ) + rz) * (omega₄ p s * (k : ℝ) + rv) -
          (omega₃ p lam * omega₄ p s * (k : ℝ) ^ 2 +
            (omega₃ p lam * rv + omega₄ p s * rz) * (k : ℝ)) = rv * rz := by ring
      linarith
    have hupper : (omega₁ p lam s * (k : ℝ) + omega₂ p lam s) ^ 2 -
          2 * delta ^ 2 * (omega₃ p lam * (k : ℝ) + rz) * (omega₄ p s * (k : ℝ) + rv) ≤
        -eta * (k : ℝ) ^ 2 + 2 * omega₁ p lam s * omega₂ p lam s * (k : ℝ) + omega₂ p lam s ^ 2 -
          2 * delta ^ 2 * (omega₃ p lam * rv + omega₄ p s * rz) * (k : ℝ) := by
      have hd_nn : 0 ≤ 2 * delta ^ 2 := mul_nonneg two_pos.le (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hprod_bound hd_nn
      have hsq_exp : (omega₁ p lam s * (k : ℝ) + omega₂ p lam s) ^ 2 =
          omega₁ p lam s ^ 2 * (k : ℝ) ^ 2 + 2 * omega₁ p lam s * omega₂ p lam s * (k : ℝ) +
            omega₂ p lam s ^ 2 := by ring
      have heta_eq : eta * (k : ℝ) ^ 2 =
          2 * delta ^ 2 * omega₃ p lam * omega₄ p s * (k : ℝ) ^ 2 -
            omega₁ p lam s ^ 2 * (k : ℝ) ^ 2 := by dsimp only [eta]; ring
      linarith
    have hlin_bound : 2 * omega₁ p lam s * omega₂ p lam s * (k : ℝ) ≤
        2 * |omega₁ p lam s * omega₂ p lam s| * (k : ℝ) * Real.sqrt (k : ℝ) := by
      have h1 : omega₁ p lam s * omega₂ p lam s ≤ |omega₁ p lam s * omega₂ p lam s| := le_abs_self _
      have hab : 0 ≤ |omega₁ p lam s * omega₂ p lam s| * (k : ℝ) :=
        mul_nonneg (abs_nonneg _) hk_pos.le
      have h2 : |omega₁ p lam s * omega₂ p lam s| * (k : ℝ) ≤
          |omega₁ p lam s * omega₂ p lam s| * (k : ℝ) * Real.sqrt (k : ℝ) :=
        le_mul_of_one_le_right hab hsqrt_k_ge_one
      have h3 : omega₁ p lam s * omega₂ p lam s * (k : ℝ) ≤
          |omega₁ p lam s * omega₂ p lam s| * (k : ℝ) := mul_le_mul_of_nonneg_right h1 hk_pos.le
      linarith
    have hconst_bound : omega₂ p lam s ^ 2 ≤ omega₂ p lam s ^ 2 * (k : ℝ) * Real.sqrt (k : ℝ) := by
      have h2 := le_mul_of_one_le_right (sq_nonneg (omega₂ p lam s)) hkrt
      linarith
    have hcross_bound : -(2 * delta ^ 2 * (omega₃ p lam * rv + omega₄ p s * rz) * (k : ℝ)) ≤
        2 * delta ^ 2 * ((-omega₃ p lam) * C_v + (-omega₄ p s) * C_z) *
          (k : ℝ) * Real.sqrt (k : ℝ) := by
      have hw3_nn : 0 ≤ -omega₃ p lam := by linarith
      have hw4_nn : 0 ≤ -omega₄ p s := by linarith
      have hd_nn : 0 ≤ 2 * delta ^ 2 * (k : ℝ) :=
        mul_nonneg (mul_nonneg two_pos.le (sq_nonneg _)) hk_pos.le
      have h1 : (-omega₃ p lam) * rv ≤ (-omega₃ p lam) * (C_v * Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hCv_le hw3_nn
      have h2 : (-omega₄ p s) * rz ≤ (-omega₄ p s) * (C_z * Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hrad_B hw4_nn
      have hsum : (-omega₃ p lam) * rv + (-omega₄ p s) * rz ≤
          ((-omega₃ p lam) * C_v + (-omega₄ p s) * C_z) * Real.sqrt (k : ℝ) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum hd_nn
      linarith
    have htot : -eta * (k : ℝ) ^ 2 + 2 * omega₁ p lam s * omega₂ p lam s * (k : ℝ) +
          omega₂ p lam s ^ 2 -
          2 * delta ^ 2 * (omega₃ p lam * rv + omega₄ p s * rz) * (k : ℝ) ≤
        K_disc * (k : ℝ) * Real.sqrt (k : ℝ) - eta * (k : ℝ) ^ 2 := by
      have hK_exp : K_disc * (k : ℝ) * Real.sqrt (k : ℝ) =
          2 * delta ^ 2 * ((-omega₃ p lam) * C_v + (-omega₄ p s) * C_z) *
              (k : ℝ) * Real.sqrt (k : ℝ) +
            2 * |omega₁ p lam s * omega₂ p lam s| * (k : ℝ) * Real.sqrt (k : ℝ) +
            omega₂ p lam s ^ 2 * (k : ℝ) * Real.sqrt (k : ℝ) := by
        dsimp only [K_disc]; ring
      linarith
    dsimp only [rv, rz] at hupper htot
    simpa only [← add_assoc] using hupper.trans (htot.trans (sub_nonpos.mpr hK_k2))
  have hquad_dz_v := lem_quad_nonpos hC_neg (show B_q ^ 2 - C_q * A_q ≤ 0 by linarith)
    (fastRFB_v M F p z₀ y₀ w₀ (k + 1))
    (fastRFB_z M F p z₀ y₀ w₀ (k + 1) - fastRFB_z M F p z₀ y₀ w₀ k)
  rw [fastRFB_R_def]
  dsimp only [A_q, B_q, C_q] at hquad_dz_v
  rw [real_inner_comm] at hquad_dz_v
  linarith

/-- For admissible $s$ and $\delta$, there exist bounds
$0 \le \underline{\lambda} < \overline{\lambda} \le \min(s\alpha/4, \alpha - 1)$ such that for
every $\lambda \in (\underline{\lambda}, \overline{\lambda})$ the truncation form $R_k$ is
eventually nonpositive. -/
theorem fastRFB_exists_lambda_bounds_and_R_nonpos (M : H → Set H) (F : H → H)
    (p : FastRFBParams) (z₀ y₀ w₀ : H) {s delta : ℝ}
    (hs1 : 1 + p.alpha / (4 * p.c - p.alpha) < s) (hs2 : s < 2)
    (hdelta1 : Real.sqrt ((s * (p.alpha - 2) + 2 * (2 * p.c - s)) / (4 * s * (p.c - 1))) < delta)
    (hdelta2 : Real.sqrt ((-(2 - s) * (p.alpha - 1) - s + 2 * p.c) / (s * (p.c - 1))) < delta)
    (hdelta_lt : delta < 1) :
    ∃ lamLo lamHi : ℝ, 0 ≤ lamLo ∧ lamLo < lamHi ∧ lamHi ≤ s * p.alpha / 4 ∧
      lamHi < p.alpha - 1 ∧
      ∀ lam : ℝ, lamLo < lam → lam < lamHi →
        ∃ k_lam : ℕ, 1 ≤ k_lam ∧ ∀ k : ℕ, k_lam ≤ k →
          fastRFB_R M F p z₀ y₀ w₀ lam s delta k ≤ 0 := by
  have hs0 : 0 < s := by
    have h4c : 0 < 4 * p.c - p.alpha := p.four_mul_c_sub_alpha_pos
    have hdiv : 0 < p.alpha / (4 * p.c - p.alpha) := div_pos p.alpha_pos h4c
    linarith
  have hs_gt_one : 1 < s := by
    have h4c : 0 < 4 * p.c - p.alpha := p.four_mul_c_sub_alpha_pos
    have hdiv : 0 < p.alpha / (4 * p.c - p.alpha) := div_pos p.alpha_pos h4c
    linarith
  have hc1 : 0 < p.c - 1 := p.c_sub_one_pos
  have hdelta_pos : 0 < delta := lt_of_le_of_lt (Real.sqrt_nonneg _) hdelta1
  have hsq1 : (s * (p.alpha - 2) + 2 * (2 * p.c - s)) / (4 * s * (p.c - 1)) < delta ^ 2 := by
    have h := (Real.sqrt_lt' hdelta_pos).mp hdelta1
    simpa [sq] using h
  have hsq2 : (-(2 - s) * (p.alpha - 1) - s + 2 * p.c) / (s * (p.c - 1)) < delta ^ 2 := by
    have h := (Real.sqrt_lt' hdelta_pos).mp hdelta2
    simpa [sq] using h
  have hcond1 : s * (p.alpha - 2) + 2 * (2 * p.c - s) < 4 * s * (p.c - 1) * delta ^ 2 := by
    have h := (div_lt_iff₀ (by positivity : 0 < 4 * s * (p.c - 1))).mp hsq1
    linarith
  have hcond2 : -(2 - s) * (p.alpha - 1) - s + 2 * p.c < s * (p.c - 1) * delta ^ 2 := by
    have h := (div_lt_iff₀ (by positivity : 0 < s * (p.c - 1))).mp hsq2
    linarith
  have hcond3 : delta ^ 2 < (s * (p.alpha - 2) + 2 * p.c) / (2 * s * (p.c - 1)) := by
    have h1 : delta ^ 2 < 1 := by nlinarith
    have hnum_gt : 2 * s * (p.c - 1) < s * (p.alpha - 2) + 2 * p.c := by
      have hfactor : s * (p.alpha - 2) + 2 * p.c - 2 * s * (p.c - 1) =
          s * (p.alpha - 2 * p.c) + 2 * p.c := by ring
      have hneg : p.alpha - 2 * p.c < 0 := by linarith [p.c_gt]
      have hmul : 2 * (p.alpha - 2 * p.c) < s * (p.alpha - 2 * p.c) :=
        mul_lt_mul_of_neg_right hs2 hneg
      have hac : 0 < p.alpha - p.c := p.alpha_sub_c_pos
      linarith
    have hgt1 : 1 < (s * (p.alpha - 2) + 2 * p.c) / (2 * s * (p.c - 1)) :=
      (one_lt_div (by positivity : 0 < 2 * s * (p.c - 1))).mpr hnum_gt
    linarith
  have hcond3_mul : 2 * s * (p.c - 1) * delta ^ 2 < s * (p.alpha - 2) + 2 * p.c := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * s * (p.c - 1))).mp hcond3
    linarith
  let K0 : ℝ := (2 - s) * (p.alpha - 1) + s - 2 * p.c
  have hK0_plus_pos : 0 < K0 + s * (p.c - 1) * delta ^ 2 := by
    dsimp only [K0]
    linarith
  let Bmid : ℝ := K0 + 2 * s * (p.c - 1) * delta ^ 2
  have hBmid_pos : 0 < Bmid := by
    have hs_pos_term : 0 < s * (p.c - 1) * delta ^ 2 := by positivity
    dsimp only [Bmid]
    linarith
  let D_xi : ℝ := 64 * s * (p.c - 1) * delta ^ 2 * (K0 + s * (p.c - 1) * delta ^ 2)
  have hD_xi_pos : 0 < D_xi := by
    dsimp only [D_xi]
    positivity
  have hD_xi_id : (4 * Bmid) ^ 2 - 16 * K0 ^ 2 = D_xi := by
    dsimp only [Bmid, D_xi, K0]
    ring
  have hsqrt_le : Real.sqrt D_xi ≤ 4 * Bmid := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    rw [← hD_xi_id]
    have hK0_sq_nn : 0 ≤ 16 * K0 ^ 2 := by positivity
    linarith
  let xi1 : ℝ := (-4 * Bmid - Real.sqrt D_xi) / 8
  let xi2 : ℝ := (-4 * Bmid + Real.sqrt D_xi) / 8
  have hxi1_lt_xi2 : xi1 < xi2 := by
    dsimp only [xi1, xi2]
    have hrt : 0 < Real.sqrt D_xi := Real.sqrt_pos.mpr hD_xi_pos
    linarith
  have hxi2_nonpos : xi2 ≤ 0 := by
    dsimp only [xi2]
    linarith
  have hmid_lo : 0 < p.alpha - 1 - Bmid / 2 := by
    dsimp only [Bmid, K0]
    linarith
  have hmid_hi : p.alpha - 1 - Bmid / 2 < s * p.alpha / 4 := by
    dsimp only [Bmid, K0]
    linarith
  have h0_lt_hi : 0 < p.alpha - 1 + xi2 := by
    dsimp only [xi2]
    have hrt : 0 < Real.sqrt D_xi := Real.sqrt_pos.mpr hD_xi_pos
    linarith
  have hlo_lt_cap : p.alpha - 1 + xi1 < s * p.alpha / 4 := by
    dsimp only [xi1]
    have hrt : 0 < Real.sqrt D_xi := Real.sqrt_pos.mpr hD_xi_pos
    linarith
  have hcap_lt_a1 : s * p.alpha / 4 < p.alpha - 1 := by
    have ha2 : 2 < p.alpha := p.two_lt_alpha
    nlinarith
  let lamLo : ℝ := max 0 (p.alpha - 1 + xi1)
  let lamHi : ℝ := min (s * p.alpha / 4) (p.alpha - 1 + xi2)
  refine ⟨lamLo, lamHi, le_max_left _ _, ?_, min_le_left _ _, ?_, fun lam hlam_lo hlam_hi ↦ ?_⟩
  · refine lt_min (max_lt ?_ hlo_lt_cap) (max_lt h0_lt_hi (by linarith))
    exact div_pos (mul_pos hs0 p.alpha_pos) (by norm_num)
  · exact (min_le_left _ _).trans_lt hcap_lt_a1
  · have hlam_le : lam ≤ p.alpha - 1 :=
      le_trans hlam_hi.le ((min_le_left _ _).trans hcap_lt_a1.le)
    have hxi_lo : xi1 < lam + 1 - p.alpha := by
      have h : p.alpha - 1 + xi1 ≤ lamLo := le_max_right _ _
      linarith
    have hxi_hi : lam + 1 - p.alpha < xi2 := by
      have h : lamHi ≤ p.alpha - 1 + xi2 := min_le_right _ _
      linarith
    let xi : ℝ := lam + 1 - p.alpha
    have hquad_xi : 4 * xi ^ 2 + 4 * Bmid * xi + K0 ^ 2 < 0 := by
      have hrt_sq : Real.sqrt D_xi ^ 2 = D_xi := Real.sq_sqrt hD_xi_pos.le
      have hfact : 4 * xi ^ 2 + 4 * Bmid * xi + K0 ^ 2 = 4 * ((xi - xi1) * (xi - xi2)) := by
        dsimp only [xi1, xi2]
        have h' : 4 * ((xi - (-4 * Bmid - Real.sqrt D_xi) / 8) *
            (xi - (-4 * Bmid + Real.sqrt D_xi) / 8)) =
            4 * xi ^ 2 + 4 * Bmid * xi + ((4 * Bmid) ^ 2 - Real.sqrt D_xi ^ 2) / 16 := by
          ring
        rw [h', hrt_sq, ← hD_xi_id]
        ring
      rw [hfact]
      have hp1 : 0 < xi - xi1 := by dsimp only [xi]; linarith
      have hp2 : xi - xi2 < 0 := by dsimp only [xi]; linarith
      linarith [mul_neg_of_pos_of_neg hp1 hp2]
    have hquad : omega₁ p lam s ^ 2 - 2 * delta ^ 2 * omega₃ p lam * omega₄ p s < 0 := by
      have hid : omega₁ p lam s ^ 2 - 2 * delta ^ 2 * omega₃ p lam * omega₄ p s =
          4 * xi ^ 2 + 4 * Bmid * xi + K0 ^ 2 := by
        dsimp only [xi, Bmid, K0]
        rw [omega₁_def, omega₃_def, omega₄_def, omega₀_def]
        ring
      rw [hid]
      exact hquad_xi
    exact fastRFB_R_eventually_nonpos M F p z₀ y₀ w₀ hs_gt_one hs2 hdelta_pos hlam_le hquad

/-- For $1 < s < 2$, the damping coefficient $\mu_k$ is eventually nonnegative:
$\exists k_2 \ge 2, \forall k \ge k_2, \mu_k \ge 0$. -/
theorem fastRFB_exists_mu_nonneg (p : FastRFBParams) {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    ∃ k₂ : ℕ, 2 ≤ k₂ ∧ ∀ k : ℕ, k₂ ≤ k → 0 ≤ fastRFB_mu p s k := by
  have hs0 : 0 < s := by linarith
  have h0 : 0 < omega₀ s := omega₀_pos hs2
  have h5 : 0 < omega₅ p s := omega₅_pos p hs2
  have h6 : 0 < omega₆ p := omega₆_pos p
  have h7 : 0 < omega₇ p s := omega₇_pos p hs1
  have h12 : 0 < 1 - 2 * p.gamma * p.L := p.one_sub_two_mul_gamma_mul_L_pos
  let A_lead : ℝ := omega₀ s * (1 - 2 * p.gamma * p.L)
  have hA_lead : 0 < A_lead := mul_pos h0 h12
  let D_lin : ℝ := |2 * p.gamma * p.L * (2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p)|
  let C_const : ℝ := |2 * p.gamma * p.L * ((omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c))|
  let B_rad : ℝ := omega₅ p s + (omega₅ p s + omega₇ p s)
  let A_rad : ℝ := omega₀ s + (omega₀ s + 2 * omega₆ p)
  have hB_rad_nn : 0 ≤ B_rad := by dsimp only [B_rad]; linarith
  have hA_rad_nn : 0 ≤ A_rad := by dsimp only [A_rad]; linarith
  let C_sqrt : ℝ := 2 * Real.sqrt 2 +
    B_rad * Real.sqrt B_rad * (2 * Real.sqrt 2) +
    p.gamma ^ 2 * p.L ^ 2 * p.c * A_rad * Real.sqrt A_rad * (2 * Real.sqrt 2)
  let K_tot : ℝ := D_lin + C_const + C_sqrt
  have hK_tot_nn : 0 ≤ K_tot := by
    dsimp only [K_tot, D_lin, C_const, C_sqrt]
    have h1 : 0 ≤ B_rad * Real.sqrt B_rad * (2 * Real.sqrt 2) :=
      mul_nonneg (mul_nonneg hB_rad_nn (Real.sqrt_nonneg _))
        (mul_nonneg two_pos.le (Real.sqrt_nonneg _))
    have hfac0 : 0 ≤ p.gamma ^ 2 * p.L ^ 2 * p.c :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) p.c_pos.le
    have h2 : 0 ≤ p.gamma ^ 2 * p.L ^ 2 * p.c * A_rad * Real.sqrt A_rad * (2 * Real.sqrt 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg hfac0 hA_rad_nn) (Real.sqrt_nonneg _))
        (mul_nonneg two_pos.le (Real.sqrt_nonneg _))
    have h0' : 0 ≤ 2 * Real.sqrt 2 := mul_nonneg two_pos.le (Real.sqrt_nonneg _)
    exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (add_nonneg (add_nonneg h0' h1) h2)
  obtain ⟨N, hN⟩ := exists_nat_gt ((K_tot / A_lead) ^ 2 + 1)
  refine ⟨max 2 N, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_left 2 N).trans hk
  have hkN : N ≤ k := (le_max_right 2 N).trans hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge_one : (1 : ℝ) ≤ k := by norm_cast; omega
  have hsqrt_k_ge_one : 1 ≤ Real.sqrt (k : ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hkrt : 1 ≤ (k : ℝ) * Real.sqrt (k : ℝ) := by
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (k : ℝ) * Real.sqrt (k : ℝ) := mul_le_mul hk_ge_one hsqrt_k_ge_one zero_le_one hk_pos.le
  have hrt2 : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsq_bound : K_tot < A_lead * Real.sqrt (k : ℝ) := by
    have hgt : (K_tot / A_lead) ^ 2 < (k : ℝ) := by
      have h1 : (K_tot / A_lead) ^ 2 + 1 < (k : ℝ) := hN.trans_le (Nat.cast_le.mpr hkN)
      linarith
    have hlt_sqrt : K_tot / A_lead < Real.sqrt (k : ℝ) := by
      calc K_tot / A_lead = Real.sqrt ((K_tot / A_lead) ^ 2) :=
            (Real.sqrt_sq (div_nonneg hK_tot_nn hA_lead.le)).symm
        _ < Real.sqrt (k : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hgt
    have hmul := (div_lt_iff₀ hA_lead).mp hlt_sqrt
    linarith
  have hK_k : K_tot * (k : ℝ) * Real.sqrt (k : ℝ) ≤ A_lead * (k : ℝ) ^ 2 := by
    have h1 : K_tot * ((k : ℝ) * Real.sqrt (k : ℝ)) <
        A_lead * Real.sqrt (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) :=
      mul_lt_mul_of_pos_right hsq_bound (mul_pos hk_pos (Real.sqrt_pos.mpr hk_pos))
    have hsqrt_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = k := Real.mul_self_sqrt hk_pos.le
    have hid : A_lead * Real.sqrt (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) =
        A_lead * (k : ℝ) ^ 2 := by
      calc A_lead * Real.sqrt (k : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ))
          = A_lead * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
        _ = A_lead * (k : ℝ) ^ 2 := by rw [hsqrt_sq]; ring
    linarith
  have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
  have hrt_k1 : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hk1_le
  have hterm_k1 : ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) ≤
      2 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (k : ℝ) := by
    have h1 : ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) ≤
        (2 * (k : ℝ)) * (Real.sqrt 2 * Real.sqrt (k : ℝ)) :=
      mul_le_mul hk1_le hrt_k1 (Real.sqrt_nonneg _) (by positivity)
    linarith
  have h2rt : 1 ≤ 2 * Real.sqrt 2 := by linarith
  have hterm_B : (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
      Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) ≤
      B_rad * Real.sqrt B_rad * (2 * Real.sqrt 2) * (k : ℝ) * Real.sqrt (k : ℝ) := by
    have hle_B : omega₅ p s * ((k : ℝ) + 1) + omega₇ p s ≤ B_rad * (k : ℝ) := by
      have h1 : omega₅ p s + omega₇ p s ≤ (omega₅ p s + omega₇ p s) * (k : ℝ) :=
        le_mul_of_one_le_right (by positivity) hk_ge_one
      dsimp only [B_rad]
      linarith
    have hrt_B : Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) ≤
        Real.sqrt B_rad * Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_mul hB_rad_nn]
      exact Real.sqrt_le_sqrt hle_B
    have hmul := mul_le_mul hle_B hrt_B (Real.sqrt_nonneg _) (mul_nonneg hB_rad_nn hk_pos.le)
    have hB_nn : 0 ≤ B_rad * Real.sqrt B_rad * (k : ℝ) * Real.sqrt (k : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg hB_rad_nn (Real.sqrt_nonneg _)) hk_pos.le)
        (Real.sqrt_nonneg _)
    have h2 : B_rad * Real.sqrt B_rad * (k : ℝ) * Real.sqrt (k : ℝ) ≤
        B_rad * Real.sqrt B_rad * (2 * Real.sqrt 2) * (k : ℝ) * Real.sqrt (k : ℝ) := by
      have hmul2 := le_mul_of_one_le_right hB_nn h2rt
      linarith
    linarith
  have hterm_A : p.gamma ^ 2 * p.L ^ 2 * p.c * (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
      Real.sqrt (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) ≤
      p.gamma ^ 2 * p.L ^ 2 * p.c * A_rad * Real.sqrt A_rad * (2 * Real.sqrt 2) *
        (k : ℝ) * Real.sqrt (k : ℝ) := by
    have hle_A : omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p ≤ A_rad * (k : ℝ) := by
      have h1 : omega₀ s + 2 * omega₆ p ≤ (omega₀ s + 2 * omega₆ p) * (k : ℝ) :=
        le_mul_of_one_le_right (by positivity) hk_ge_one
      dsimp only [A_rad]
      linarith
    have hrt_A : Real.sqrt (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) ≤
        Real.sqrt A_rad * Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_mul hA_rad_nn]
      exact Real.sqrt_le_sqrt hle_A
    have hmul := mul_le_mul hle_A hrt_A (Real.sqrt_nonneg _) (mul_nonneg hA_rad_nn hk_pos.le)
    have hfac_nn : 0 ≤ p.gamma ^ 2 * p.L ^ 2 * p.c :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) p.c_pos.le
    have hmul2 := mul_le_mul_of_nonneg_left hmul hfac_nn
    have hA_nn : 0 ≤ p.gamma ^ 2 * p.L ^ 2 * p.c * A_rad * Real.sqrt A_rad *
        (k : ℝ) * Real.sqrt (k : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hfac_nn hA_rad_nn) (Real.sqrt_nonneg _))
        hk_pos.le) (Real.sqrt_nonneg _)
    have h2 : p.gamma ^ 2 * p.L ^ 2 * p.c * A_rad * Real.sqrt A_rad * (k : ℝ) * Real.sqrt (k : ℝ) ≤
        p.gamma ^ 2 * p.L ^ 2 * p.c * A_rad * Real.sqrt A_rad * (2 * Real.sqrt 2) *
          (k : ℝ) * Real.sqrt (k : ℝ) := by
      have hmul3 := le_mul_of_one_le_right hA_nn h2rt
      linarith
    linarith
  have hlin_neg : 2 * p.gamma * p.L * (2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p) * (k : ℝ) ≤
      D_lin * (k : ℝ) * Real.sqrt (k : ℝ) := by
    have h1 : 2 * p.gamma * p.L * (2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p) ≤ D_lin :=
      le_abs_self _
    have hD_nn : 0 ≤ D_lin * (k : ℝ) := mul_nonneg (abs_nonneg _) hk_pos.le
    have h2 : D_lin * (k : ℝ) ≤ D_lin * (k : ℝ) * Real.sqrt (k : ℝ) :=
      le_mul_of_one_le_right hD_nn hsqrt_k_ge_one
    have h3 : 2 * p.gamma * p.L * (2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p) * (k : ℝ) ≤
        D_lin * (k : ℝ) := mul_le_mul_of_nonneg_right h1 hk_pos.le
    linarith
  have hconst_neg : 2 * p.gamma * p.L * ((omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c)) ≤
      C_const * (k : ℝ) * Real.sqrt (k : ℝ) := by
    have h1 : 2 * p.gamma * p.L * ((omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c)) ≤ C_const :=
      le_abs_self _
    have h2 : C_const ≤ C_const * ((k : ℝ) * Real.sqrt (k : ℝ)) :=
      le_mul_of_one_le_right (abs_nonneg _) hkrt
    linarith
  have hpos_lin : 0 ≤ (2 * omega₆ p + omega₀ s * p.alpha) * (k : ℝ) + 2 * omega₆ p * p.alpha :=
    add_nonneg (mul_nonneg (add_nonneg (mul_nonneg two_pos.le h6.le)
      (mul_nonneg h0.le p.alpha_pos.le)) hk_pos.le) (mul_nonneg (mul_nonneg two_pos.le h6.le)
      p.alpha_pos.le)
  have hsum_neg :
      2 * p.gamma * p.L *
          ((2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p) * (k : ℝ) +
            (omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c)) +
        ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) +
        (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
          Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) +
        p.gamma ^ 2 * p.L ^ 2 * p.c * (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
          Real.sqrt (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) ≤
      K_tot * (k : ℝ) * Real.sqrt (k : ℝ) := by
    have hlin_const_le :
        2 * p.gamma * p.L *
            ((2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p) * (k : ℝ) +
              (omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c)) ≤
          (D_lin + C_const) * (k : ℝ) * Real.sqrt (k : ℝ) := by
      have hid : 2 * p.gamma * p.L *
            ((2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p) * (k : ℝ) +
              (omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c)) =
          2 * p.gamma * p.L * (2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p) * (k : ℝ) +
            2 * p.gamma * p.L * ((omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c)) := by ring
      have hid2 : (D_lin + C_const) * (k : ℝ) * Real.sqrt (k : ℝ) =
          D_lin * (k : ℝ) * Real.sqrt (k : ℝ) + C_const * (k : ℝ) * Real.sqrt (k : ℝ) := by ring
      rw [hid, hid2]
      exact add_le_add hlin_neg hconst_neg
    have hK_exp : K_tot * (k : ℝ) * Real.sqrt (k : ℝ) =
        (D_lin + C_const) * (k : ℝ) * Real.sqrt (k : ℝ) +
          2 * Real.sqrt 2 * (k : ℝ) * Real.sqrt (k : ℝ) +
          B_rad * Real.sqrt B_rad * (2 * Real.sqrt 2) * (k : ℝ) * Real.sqrt (k : ℝ) +
          p.gamma ^ 2 * p.L ^ 2 * p.c * A_rad * Real.sqrt A_rad * (2 * Real.sqrt 2) *
            (k : ℝ) * Real.sqrt (k : ℝ) := by
      dsimp only [K_tot, C_sqrt]; ring
    rw [hK_exp]
    exact add_le_add (add_le_add (add_le_add hlin_const_le hterm_k1) hterm_B) hterm_A
  have hle_total :
      2 * p.gamma * p.L *
          ((2 * (omega₀ s + 2 * omega₆ p) - s * omega₆ p) * (k : ℝ) +
            (omega₀ s + 2 * omega₆ p) * (p.alpha + 1 - p.c)) +
        ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) +
        (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) *
          Real.sqrt (omega₅ p s * ((k : ℝ) + 1) + omega₇ p s) +
        p.gamma ^ 2 * p.L ^ 2 * p.c * (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) *
          Real.sqrt (omega₀ s * ((k : ℝ) + 1) + 2 * omega₆ p) ≤
      omega₀ s * (1 - 2 * p.gamma * p.L) * (k : ℝ) ^ 2 +
        ((2 * omega₆ p + omega₀ s * p.alpha) * (k : ℝ) + 2 * omega₆ p * p.alpha) := by
    calc _ ≤ K_tot * (k : ℝ) * Real.sqrt (k : ℝ) := hsum_neg
      _ ≤ omega₀ s * (1 - 2 * p.gamma * p.L) * (k : ℝ) ^ 2 := hK_k
      _ ≤ omega₀ s * (1 - 2 * p.gamma * p.L) * (k : ℝ) ^ 2 +
            ((2 * omega₆ p + omega₀ s * p.alpha) * (k : ℝ) + 2 * omega₆ p * p.alpha) :=
          le_add_of_nonneg_right hpos_lin
  rw [fastRFB_mu_def]
  linarith

end Lemma26

section Witnesses

/-- Non-vacuity benchmark on `ℝ`: the Lyapunov functional, parameter truncation (`δ`,
`lamLo < lamHi`), eventual nonpositivity of `R_k`, eventual nonnegativity of `μ_k`, and
energy estimates are simultaneously inhabited and valid for the default admissible configuration. -/
theorem fastRFB_lyapunov_witness_real :
    let p : FastRFBParams := default
    let s : ℝ := 19 / 10
    1 + p.alpha / (4 * p.c - p.alpha) < s ∧ s < 2 ∧
      ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
        ∃ lamLo lamHi : ℝ, 0 ≤ lamLo ∧ lamLo < lamHi ∧ lamHi ≤ s * p.alpha / 4 ∧
          lamHi < p.alpha - 1 ∧
          (∃ k₁ : ℕ, 2 ≤ k₁ ∧ ∀ k : ℕ, k₁ ≤ k →
            0 ≤ fastRFB_G (MonotoneOperator.ofFun (id : ℝ → ℝ)) id p 1 2 3 0
              ((lamLo + lamHi) / 2) s k) ∧
          (∃ k₂ : ℕ, 2 ≤ k₂ ∧ ∀ k : ℕ, k₂ ≤ k → 0 ≤ fastRFB_mu p s k) := by
  intro p s
  have hs1 : 1 + p.alpha / (4 * p.c - p.alpha) < s := by
    change 1 + (3 : ℝ) / (4 * (7 / 4) - 3) < 19 / 10
    norm_num
  have hs2 : s < 2 := by dsimp only [s]; norm_num
  have hs_gt1 : 1 < s := by dsimp only [s]; norm_num
  obtain ⟨delta, hd1, hd2, hd_lt, hd_pos⟩ := fastRFB_exists_delta p hs1 hs2
  obtain ⟨lamLo, lamHi, hlo, hlohi, hhi1, hhi2, -⟩ :=
    fastRFB_exists_lambda_bounds_and_R_nonpos (MonotoneOperator.ofFun (id : ℝ → ℝ)) id p 1 2 3
      hs1 hs2 hd1 hd2 hd_lt
  have hlam0 : 0 ≤ (lamLo + lamHi) / 2 := by linarith
  have hF_lip : ∀ x y : ℝ, ‖(id : ℝ → ℝ) x - id y‖ ≤ p.L * ‖x - y‖ := fun x y ↦ by
    change ‖x - y‖ ≤ (1 : ℝ) * ‖x - y‖
    rw [one_mul]
  obtain ⟨k₁, hk₁_2, hk₁⟩ := fastRFB_G_lower_bound (MonotoneOperator.ofFun (id : ℝ → ℝ)) p hF_lip
    1 2 3 (0 : ℝ) hlam0 hs_gt1 hs2
  obtain ⟨k₂, hk₂_2, hk₂⟩ := fastRFB_exists_mu_nonneg p hs_gt1 hs2
  refine ⟨hs1, hs2, delta, hd_pos, hd_lt, lamLo, lamHi, hlo, hlohi, hhi1, hhi2,
    ⟨k₁, hk₁_2, fun k hk ↦ ?_⟩, ⟨k₂, hk₂_2, hk₂⟩⟩
  have hlb := hk₁ k hk
  have hs0 : 0 < s := by linarith
  have h0 : 0 < omega₀ s := omega₀_pos hs2
  have ht1 : 0 ≤ (omega₀ s / (4 * s)) *
      ‖(4 * ((lamLo + lamHi) / 2)) •
            (fastRFB_z (MonotoneOperator.ofFun (id : ℝ → ℝ)) id p 1 2 3 k - 0) +
          (2 * (k : ℝ)) •
            (fastRFB_z (MonotoneOperator.ofFun (id : ℝ → ℝ)) id p 1 2 3 k -
              fastRFB_z (MonotoneOperator.ofFun (id : ℝ → ℝ)) id p 1 2 3 (k - 1)) +
          (2 * s * p.gamma * (k : ℝ)) •
            fastRFB_v (MonotoneOperator.ofFun (id : ℝ → ℝ)) id p 1 2 3 k‖ ^ 2 :=
    mul_nonneg (div_nonneg h0.le (by linarith)) (sq_nonneg _)
  have ht2 : 0 ≤ omega₀ s ^ 2 / (4 * s) * (k : ℝ) ^ 2 *
      ‖fastRFB_z (MonotoneOperator.ofFun (id : ℝ → ℝ)) id p 1 2 3 k -
        fastRFB_z (MonotoneOperator.ofFun (id : ℝ → ℝ)) id p 1 2 3 (k - 1)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)) (sq_nonneg _)
  have ht3 : 0 ≤ 2 * ((lamLo + lamHi) / 2) *
      (p.alpha - 1 - (4 * (p.alpha - 1) / (s * p.alpha)) * ((lamLo + lamHi) / 2)) *
      ‖fastRFB_z (MonotoneOperator.ofFun (id : ℝ → ℝ)) id p 1 2 3 k - 0‖ ^ 2 := by
    have hbound : (lamLo + lamHi) / 2 ≤ s * p.alpha / 4 := by linarith
    have hcoeff :
        0 ≤ p.alpha - 1 - (4 * (p.alpha - 1) / (s * p.alpha)) * ((lamLo + lamHi) / 2) := by
      have ha1 : 0 ≤ p.alpha - 1 := p.alpha_sub_one_pos.le
      have ha : p.alpha ≠ 0 := p.alpha_ne_zero
      have hs_ne : s ≠ 0 := hs0.ne'
      have hdiv_nn : 0 ≤ 4 * (p.alpha - 1) / (s * p.alpha) :=
        div_nonneg (mul_nonneg (by norm_num) ha1) (mul_nonneg hs0.le p.alpha_pos.le)
      have hmul : (4 * (p.alpha - 1) / (s * p.alpha)) * ((lamLo + lamHi) / 2) ≤
          (4 * (p.alpha - 1) / (s * p.alpha)) * (s * p.alpha / 4) :=
        mul_le_mul_of_nonneg_left hbound hdiv_nn
      have hid : (4 * (p.alpha - 1) / (s * p.alpha)) * (s * p.alpha / 4) = p.alpha - 1 := by
        field_simp
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlam0) hcoeff) (sq_nonneg _)
  linarith

end Witnesses

end Papers.arxiv_2412_11505

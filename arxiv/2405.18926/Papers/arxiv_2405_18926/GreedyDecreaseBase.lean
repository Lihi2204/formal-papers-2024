module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v2), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.GreedyStep

import Papers.arxiv_2405_18926.GreedyLowerBounds

/-!
# Greedy Newton One-Step Decrease Bounds

Single-step decrease bounds (`3 / 5 ≤ c_bar` and `rnStep` bound) for Greedy Newton steps on
`EuclideanSpace ℝ (Fin d)` (`UN.tex`, `arXiv:2405.18926v2`).

## Main declarations

- `Papers.arxiv_2405_18926.IsGreedyNewtonStep.decrease_ge`,
  `Papers.arxiv_2405_18926.IsGreedyNewtonStep.decrease_ge_of_rnStep_bound`,
  `Papers.arxiv_2405_18926.IsGreedyNewtonSeq.hasOneStepDecrease`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v2`):
  - Section 5 (`\label{eq:greedy_linesearch}`, lines 576–592).
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

section GreedyDecrease

variable {d : ℕ}

/-- Single-step decrease for Greedy Newton when `3 / 5 ≤ c_bar`:
if `‖∇f(x_next)‖_x^* ≤ c_bar * ‖∇f(x)‖_x^*`, then `IsGreedyNewtonStep f x x_next` satisfies
`HasOneStepDecrease` with constant `(1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (q - 1))`. -/
theorem IsGreedyNewtonStep.decrease_ge {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x x_next : EuclideanSpace ℝ (Fin d)} (hstep : IsGreedyNewtonStep f x x_next)
    {q M_q c_bar : ℝ} (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hc : 3 / 5 ≤ c_bar)
    (hgrad : localDualNorm f x (gradient f x_next) ≤ c_bar * localDualNorm f x (gradient f x)) :
    ((1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (q - 1))) *
        (localDualNorm f x (gradient f x_next) ^ 2 /
          localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1))) ≤
      f x - f x_next := by
  have hc_pos : 0 < c_bar := by linarith
  let g := localDualNorm f x (gradient f x)
  let u := localDualNorm f x (gradient f x_next)
  rcases eq_or_lt_of_le (localDualNorm_nonneg f x (gradient f x)) with hg0 | hg_pos
  · have hg_eq : g = 0 := hg0.symm
    have hu0 : u ≤ 0 := by
      dsimp [u]
      rw [← hg0, mul_zero] at hgrad
      exact hgrad
    have hu_eq : u = 0 := le_antisymm hu0 (localDualNorm_nonneg _ _ _)
    change ((1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (q - 1))) *
        (u ^ 2 / g ^ ((q - 2) / (q - 1))) ≤ f x - f x_next
    rw [hu_eq, zero_pow two_ne_zero, zero_div, mul_zero]
    have hmem : x ∈ newtonSegment f x := self_mem_newtonSegment f x
    have hfx : f x_next ≤ f x := (isGreedyNewtonStep_iff.mp hstep).2 hmem
    linarith only [hfx]
  · have hq1 : 0 < q - 1 := by linarith [hf.q_ge_two]
    have hg_ne : g ≠ 0 := hg_pos.ne'
    let θ := (9 * M_q) ^ (1 / (q - 1)) * g ^ ((q - 2) / (q - 1))
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hlhs_eq :
        ((1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (q - 1))) *
            (u ^ 2 / g ^ ((q - 2) / (q - 1))) =
          ((u / (c_bar * g)) ^ 2 / (2 * θ)) * g ^ 2 := by
      have hinv : (1 / (9 * M_q)) ^ (1 / (q - 1)) = ((9 * M_q) ^ (1 / (q - 1)))⁻¹ := by
        rw [one_div, Real.inv_rpow (by positivity)]
      rw [hinv]
      dsimp only [θ]
      field_simp [hc_pos.ne', hg_ne,
        (Real.rpow_pos_of_pos (by positivity : 0 < 9 * M_q) (1 / (q - 1))).ne',
        (Real.rpow_pos_of_pos hg_pos ((q - 2) / (q - 1))).ne']
    rw [hlhs_eq]
    have hratio_le_one : (u / (c_bar * g)) ^ 2 ≤ 1 := by
      have hle : u / (c_bar * g) ≤ 1 := (div_le_one (mul_pos hc_pos hg_pos)).mpr hgrad
      have hnn : 0 ≤ u / (c_bar * g) := div_nonneg (localDualNorm_nonneg _ _ _) (by positivity)
      nlinarith only [hle, hnn]
    obtain ⟨p, ν, hp, hpν, rfl⟩ := isLocalHolderSmoothQ_iff.mp hf
    rcases hp with rfl | rfl
    · have hf2 : IsLocalHessianHolder f ν M_q := (isLocalHolderSmooth_two f ν M_q).mp hpν
      have hq1_eq : ((2 : ℕ) : ℝ) + ν - 1 = 1 + ν := by push_cast; ring
      have hq2_eq : ((2 : ℕ) : ℝ) + ν - 2 = ν := by push_cast; ring
      dsimp only [θ] at hθ_pos ⊢
      rw [hq1_eq, hq2_eq] at hθ_pos ⊢
      obtain ⟨hu_le, hdec_rn, hdec_21⟩ := p2_greedy_bounds hf2 hM hstep hg_pos
      set θ₂ := (9 * M_q) ^ (1 / (1 + ν)) * g ^ (ν / (1 + ν))
      have hθ₂_pos : 0 < θ₂ := by positivity
      rcases le_or_gt (21 / 10 : ℝ) θ₂ with h21 | hθ21
      · refine le_trans ?_ (hdec_21 h21)
        calc ((u / (c_bar * g)) ^ 2 / (2 * θ₂)) * g ^ 2
            ≤ (1 / (2 * θ₂)) * g ^ 2 :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hratio_le_one (by positivity : 0 ≤ 2 * θ₂))
                (sq_nonneg g)
          _ = localDualNorm f x (gradient f x) ^ 2 / (2 * θ₂) := by dsimp [g]; ring
      · have hratio_R : u / (c_bar * g) ≤ θ₂ ^ (1 + ν) / (9 * c_bar) := by
          rw [div_le_div_iff₀ (mul_pos hc_pos hg_pos) (by positivity : (0 : ℝ) < 9 * c_bar)]
          calc u * (9 * c_bar)
              ≤ ((θ₂ ^ (1 + ν) / 9) * g) * (9 * c_bar) :=
                mul_le_mul_of_nonneg_right hu_le (by positivity)
            _ = θ₂ ^ (1 + ν) * (c_bar * g) := by ring
        have hw2 : 745 / 2883 ≤ (9 + 17 * θ₂) / (18 * (1 + θ₂) ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith only [hθ21.le, hθ₂_pos]
        have hlhs2 : (u / (c_bar * g)) ^ 2 / (2 * θ₂) ≤ 745 / 2883 := by
          rcases le_or_gt θ₂ 1 with hθ1 | h1θ
          · have hR1 : u / (c_bar * g) ≤ 5 * θ₂ / 27 := by
              have hpow : θ₂ ^ (1 + ν) ≤ θ₂ ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hθ₂_pos hθ1 (by linarith [hf2.nu_nonneg])
              rw [Real.rpow_one] at hpow
              calc u / (c_bar * g) ≤ θ₂ ^ (1 + ν) / (9 * c_bar) := hratio_R
                _ ≤ θ₂ / (9 * (3 / 5)) := div_le_div₀ hθ₂_pos.le hpow (by norm_num) (by linarith)
                _ = 5 * θ₂ / 27 := by ring
            have hsq : (u / (c_bar * g)) ^ 2 ≤ (5 * θ₂ / 27) ^ 2 :=
              pow_le_pow_left₀ (div_nonneg (localDualNorm_nonneg _ _ _) (by positivity)) hR1 2
            calc (u / (c_bar * g)) ^ 2 / (2 * θ₂)
                ≤ (5 * θ₂ / 27) ^ 2 / (2 * θ₂) := div_le_div_of_nonneg_right hsq (by positivity)
              _ = 25 * θ₂ / 1458 := by field_simp [hθ₂_pos.ne']; ring
              _ ≤ 745 / 2883 := by linarith only [hθ1]
          · have hR2 : u / (c_bar * g) ≤ 5 * θ₂ ^ 2 / 27 := by
              have hpow : θ₂ ^ (1 + ν) ≤ θ₂ ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1θ.le (by linarith [hf2.nu_le_one])
              rw [Real.rpow_two] at hpow
              calc u / (c_bar * g) ≤ θ₂ ^ (1 + ν) / (9 * c_bar) := hratio_R
                _ ≤ θ₂ ^ 2 / (9 * (3 / 5)) :=
                    div_le_div₀ (sq_nonneg θ₂) hpow (by norm_num) (by linarith)
                _ = 5 * θ₂ ^ 2 / 27 := by ring
            have hsq : (u / (c_bar * g)) ^ 2 ≤ (5 * θ₂ ^ 2 / 27) ^ 2 :=
              pow_le_pow_left₀ (div_nonneg (localDualNorm_nonneg _ _ _) (by positivity)) hR2 2
            calc (u / (c_bar * g)) ^ 2 / (2 * θ₂)
                ≤ (5 * θ₂ ^ 2 / 27) ^ 2 / (2 * θ₂) := div_le_div_of_nonneg_right hsq (by positivity)
              _ = 25 * θ₂ ^ 3 / 1458 := by field_simp [hθ₂_pos.ne']; ring
              _ ≤ 745 / 2883 := by nlinarith only [hθ21.le, sq_nonneg θ₂, hθ₂_pos]
        exact (mul_le_mul_of_nonneg_right (hlhs2.trans hw2) (sq_nonneg g)).trans hdec_rn
    · have hf3 : IsLocalThirdDerivHolder f ν M_q :=
        (isLocalHolderSmooth_three f ν M_q).mp hpν
      have hq1_eq : ((3 : ℕ) : ℝ) + ν - 1 = 2 + ν := by push_cast; ring
      have hq2_eq : ((3 : ℕ) : ℝ) + ν - 2 = 1 + ν := by push_cast; ring
      dsimp only [θ] at hθ_pos ⊢
      rw [hq1_eq, hq2_eq] at hθ_pos ⊢
      obtain ⟨hdec_rn, hdec_half12, hdec_2312, -, -, hdec_21⟩ :=
        p3_greedy_w_lower hf3 hM hstep hg_pos
      set θ₃ := (9 * M_q) ^ (1 / (2 + ν)) * g ^ ((1 + ν) / (2 + ν))
      have hθ₃_pos : 0 < θ₃ := by positivity
      rcases le_or_gt (21 / 10 : ℝ) θ₃ with h21 | hθ21
      · refine le_trans ?_ (hdec_21 h21)
        calc ((u / (c_bar * g)) ^ 2 / (2 * θ₃)) * g ^ 2
            ≤ (1 / (2 * θ₃)) * g ^ 2 :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hratio_le_one (by positivity : 0 ≤ 2 * θ₃))
                (sq_nonneg g)
          _ = localDualNorm f x (gradient f x) ^ 2 / (2 * θ₃) := by dsimp [g]; ring
      · obtain ⟨α, hα, hx_eq⟩ := mem_newtonSegment_iff.mp (isGreedyNewtonStep_iff.mp hstep).1
        have hres := p3_greedy_residual_le hf3 hstep hα hx_eq
        obtain ⟨hc30, hc40, -, -, -, h01, h12⟩ := p3_c3_c4_bounds hf3 hM hg_pos
        set c₃ := (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g
        set c₄ := (M_q / ((1 + ν) * (2 + ν))) * g ^ (1 + ν)
        have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hα.1 hα.2
        have hα2ν : α ^ (2 + ν) ≤ 1 :=
          Real.rpow_le_one hα.1 hα.2 (by linarith [hf3.nu_nonneg])
        have hu_le : u ≤ (c₃ + c₄) * g := by
          have h3 : c₃ * α ^ 2 ≤ c₃ := by nlinarith only [hα2, hc30]
          have h4 : c₄ * α ^ (2 + ν) ≤ c₄ := by nlinarith only [hα2ν, hc40]
          have hres' : u ≤ (c₃ * α ^ 2 + c₄ * α ^ (2 + ν)) * g := hres
          exact hres'.trans (mul_le_mul_of_nonneg_right (by linarith only [h3, h4]) hg_pos.le)
        rcases le_or_gt θ₃ 1 with hθ1 | h1θ
        · obtain ⟨hc3, hc4⟩ := h01 hθ1
          have hθ2_le : θ₃ ^ 2 ≤ θ₃ ^ (3 / 2 : ℝ) := by
            calc θ₃ ^ 2 = θ₃ ^ (2 : ℝ) := (Real.rpow_two θ₃).symm
              _ ≤ θ₃ ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge hθ₃_pos hθ1 (by norm_num)
          have hR : u / (c_bar * g) ≤ (37 / 126 : ℝ) * θ₃ ^ (3 / 2 : ℝ) / (3 / 5) := by
            have hc3' : c₃ ≤ (5 / 21 : ℝ) * θ₃ ^ (3 / 2 : ℝ) := hc3
            have hc4' : c₄ ≤ (1 / 18 : ℝ) * θ₃ ^ 2 := hc4
            have hc34 : c₃ + c₄ ≤ (37 / 126 : ℝ) * θ₃ ^ (3 / 2 : ℝ) :=
              by linarith only [hc3', hc4', hθ2_le]
            calc u / (c_bar * g) ≤ ((c₃ + c₄) * g) / (c_bar * g) :=
                  div_le_div_of_nonneg_right hu_le (by positivity)
              _ = (c₃ + c₄) / c_bar := mul_div_mul_right _ _ hg_pos.ne'
              _ ≤ ((37 / 126 : ℝ) * θ₃ ^ (3 / 2 : ℝ)) / (3 / 5) :=
                  div_le_div₀ (by positivity) hc34 (by norm_num) hc
          have hsq : (u / (c_bar * g)) ^ 2 ≤
              ((37 / 126 : ℝ) / (3 / 5)) ^ 2 * θ₃ ^ 3 := by
            have h1 := pow_le_pow_left₀ (div_nonneg (localDualNorm_nonneg _ _ _) (by positivity))
              hR 2
            have hpow3 : (θ₃ ^ (3 / 2 : ℝ)) ^ 2 = θ₃ ^ 3 := by
              rw [← Real.rpow_natCast (θ₃ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hθ₃_pos.le,
                show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
            have hrhs : (((37 / 126 : ℝ) * θ₃ ^ (3 / 2 : ℝ)) / (3 / 5)) ^ 2 =
                ((37 / 126 : ℝ) / (3 / 5)) ^ 2 * (θ₃ ^ (3 / 2 : ℝ)) ^ 2 := by ring
            rw [hrhs, hpow3] at h1
            exact h1
          have hdiv : (u / (c_bar * g)) ^ 2 / (2 * θ₃) ≤ 151 / 432 := by
            calc (u / (c_bar * g)) ^ 2 / (2 * θ₃)
                ≤ (((37 / 126 : ℝ) / (3 / 5)) ^ 2 * θ₃ ^ 3) / (2 * θ₃) :=
                  div_le_div_of_nonneg_right hsq (by positivity)
              _ = (1369 / 1143072 : ℝ) * 100 * θ₃ ^ 2 := by
                  field_simp [hθ₃_pos.ne']; ring
              _ ≤ 151 / 432 := by nlinarith only [hθ1, hθ₃_pos, sq_nonneg θ₃]
          have hw : 151 / 432 ≤ (54 + 97 * θ₃) / (108 * (1 + θ₃) ^ 2) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith only [hθ1, hθ₃_pos]
          exact (mul_le_mul_of_nonneg_right (hdiv.trans hw) (sq_nonneg g)).trans hdec_rn
        · obtain ⟨hc3, hc4⟩ := h12 h1θ.le hθ21.le
          have hR : u / (c_bar * g) ≤ (37 / 126 : ℝ) * θ₃ ^ 2 / (3 / 5) := by
            have hc3' : c₃ ≤ (5 / 21 : ℝ) * θ₃ ^ 2 := hc3
            have hc4' : c₄ ≤ (1 / 18 : ℝ) * θ₃ ^ 2 := hc4
            have hc34 : c₃ + c₄ ≤ (37 / 126 : ℝ) * θ₃ ^ 2 := by linarith only [hc3', hc4']
            calc u / (c_bar * g) ≤ ((c₃ + c₄) * g) / (c_bar * g) :=
                  div_le_div_of_nonneg_right hu_le (by positivity)
              _ = (c₃ + c₄) / c_bar := mul_div_mul_right _ _ hg_pos.ne'
              _ ≤ ((37 / 126 : ℝ) * θ₃ ^ 2) / (3 / 5) :=
                  div_le_div₀ (by positivity) hc34 (by norm_num) hc
          have hsq : (u / (c_bar * g)) ^ 2 ≤ ((185 / 378 : ℝ) * θ₃ ^ 2) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (localDualNorm_nonneg _ _ _) (by positivity))
              (hR.trans_eq (by ring)) 2
          rcases le_or_gt θ₃ (7 / 5) with h75 | h75_gt
          · have hcmp : (u / (c_bar * g)) ^ 2 / (2 * θ₃) ≤
                4 / 9 - (37 / 126 * θ₃ ^ 2) * (8 / 81) := by
              have h1 : (u / (c_bar * g)) ^ 2 / (2 * θ₃) ≤
                  (185 / 378 : ℝ) ^ 2 / 2 * θ₃ ^ 3 := by
                calc (u / (c_bar * g)) ^ 2 / (2 * θ₃)
                    ≤ ((185 / 378 : ℝ) * θ₃ ^ 2) ^ 2 / (2 * θ₃) :=
                      div_le_div_of_nonneg_right hsq (by positivity)
                  _ = (185 / 378 : ℝ) ^ 2 / 2 * θ₃ ^ 3 := by
                      field_simp [hθ₃_pos.ne']
              nlinarith only [h1, sq_nonneg (θ₃ - 1), h1θ.le, h75]
            exact (mul_le_mul_of_nonneg_right hcmp (sq_nonneg g)).trans (hdec_2312 h1θ.le hθ21.le)
          · rcases le_or_gt θ₃ (13 / 8) with h138 | h138_gt
            · have hcmp : (u / (c_bar * g)) ^ 2 / (2 * θ₃) ≤
                  4 / 9 - (37 / 126 * θ₃ ^ 2) * (8 / 81) := by
                have h1 : (u / (c_bar * g)) ^ 2 / (2 * θ₃) ≤ 1 / (2 * (7 / 5 : ℝ)) :=
                  div_le_div₀ zero_le_one hratio_le_one (by norm_num) (by linarith only [h75_gt])
                have hθ_sq : θ₃ ^ 2 ≤ (13 / 8) ^ 2 := by nlinarith only [h75_gt, h138]
                linarith only [h1, hθ_sq]
              exact (mul_le_mul_of_nonneg_right hcmp (sq_nonneg g)).trans
                (hdec_2312 h1θ.le hθ21.le)
            · have hcmp : (u / (c_bar * g)) ^ 2 / (2 * θ₃) ≤
                  3 / 8 - (37 / 126 * θ₃ ^ 2) / 24 := by
                have h1 : (u / (c_bar * g)) ^ 2 / (2 * θ₃) ≤ 1 / (2 * (13 / 8 : ℝ)) :=
                  div_le_div₀ zero_le_one hratio_le_one (by norm_num) (by linarith only [h138_gt])
                have hθ_sq : θ₃ ^ 2 ≤ (21 / 10) ^ 2 := by
                  nlinarith only [h138_gt, hθ21.le]
                linarith only [h1, hθ_sq]
              exact (mul_le_mul_of_nonneg_right hcmp (sq_nonneg g)).trans
                (hdec_half12 h1θ.le hθ21.le)

/-- Single-step decrease for Greedy Newton under a gradient bound at `rnStep f q M_q x`, valid
for every positive `0 < c_bar`. -/
theorem IsGreedyNewtonStep.decrease_ge_of_rnStep_bound {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x x_next : EuclideanSpace ℝ (Fin d)} (hstep : IsGreedyNewtonStep f x x_next)
    {q M_q c_bar : ℝ} (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hc : 0 < c_bar)
    (hgrad : localDualNorm f x (gradient f x_next) ≤
      c_bar * localDualNorm f x (gradient f (rnStep f q M_q x))) :
    ((1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (q - 1))) *
        (localDualNorm f x (gradient f x_next) ^ 2 /
          localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1))) ≤
      f x - f x_next := by
  have hdec := hf.rnStep_decrease_ge hM x
  have hopt : f x_next ≤ f (rnStep f q M_q x) :=
    (isGreedyNewtonStep_iff.mp hstep).2 (rnStep_mem_newtonSegment f q hM.le x)
  have hsq : localDualNorm f x (gradient f x_next) ^ 2 / c_bar ^ 2 ≤
      localDualNorm f x (gradient f (rnStep f q M_q x)) ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hc)]
    simpa only [mul_pow, mul_comm (c_bar ^ 2)] using
      pow_le_pow_left₀ (localDualNorm_nonneg _ _ _) hgrad 2
  have hdiv :
      (localDualNorm f x (gradient f x_next) ^ 2 / c_bar ^ 2) /
          localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1)) ≤
        localDualNorm f x (gradient f (rnStep f q M_q x)) ^ 2 /
          localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1)) :=
    div_le_div_of_nonneg_right hsq (Real.rpow_nonneg (localDualNorm_nonneg _ _ _) _)
  have hc₅ : 0 ≤ (1 / 2 : ℝ) * (1 / (9 * M_q)) ^ (1 / (q - 1)) := by positivity
  calc ((1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (q - 1))) *
          (localDualNorm f x (gradient f x_next) ^ 2 /
            localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1)))
      = ((1 / 2 : ℝ) * (1 / (9 * M_q)) ^ (1 / (q - 1))) *
          ((localDualNorm f x (gradient f x_next) ^ 2 / c_bar ^ 2) /
            localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1))) := by ring
    _ ≤ ((1 / 2 : ℝ) * (1 / (9 * M_q)) ^ (1 / (q - 1))) *
          (localDualNorm f x (gradient f (rnStep f q M_q x)) ^ 2 /
            localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1))) :=
        mul_le_mul_of_nonneg_left hdiv hc₅
    _ ≤ f x - f (rnStep f q M_q x) := hdec
    _ ≤ f x - f x_next := by linarith

/-- `HasOneStepDecrease` for any `IsGreedyNewtonSeq f x` with `3 / 5 ≤ c_bar`. -/
theorem IsGreedyNewtonSeq.hasOneStepDecrease {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsGreedyNewtonSeq f x)
    {q M_q c_bar : ℝ} (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hc : 3 / 5 ≤ c_bar)
    (hgrad : ∀ t : ℕ, localDualNorm f (x t) (gradient f (x (t + 1))) ≤
      c_bar * localDualNorm f (x t) (gradient f (x t))) :
    HasOneStepDecrease f x q ((1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (q - 1))) :=
  hasOneStepDecrease_iff.mpr fun t ↦
    (isGreedyNewtonSeq_iff.mp hseq t).decrease_ge hf hM hc (hgrad t)


end GreedyDecrease

end Papers.arxiv_2405_18926

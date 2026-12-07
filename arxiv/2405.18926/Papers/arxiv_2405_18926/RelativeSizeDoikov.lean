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

public import Papers.arxiv_2405_18926.RelativeSizeStep

/-!
# Linear Convergence Rates Under Relative Size (`s ≥ q` and `s = q`)

Re-exports `RelativeSizeStep`, and establishes Theorem 9 and Theorem 6 /
Theorem 8 for `RN`, `UN`, `GRLS`, and `GN`
(`UN.tex`, `arXiv:2405.18926v2`).

## Main declarations

- `Papers.arxiv_2405_18926.linrate_one_gt_of_one_step_decrease`,
  `Papers.arxiv_2405_18926.linrate_one_eq_of_one_step_decrease`,
  `Papers.arxiv_2405_18926.sub_min_le_of_linrate_lt`, and `RN`, `UN`, `GRLS`, `GN`
  specializations.
-/

public section

open Optimization Set
open scoped Gradient

namespace Papers.arxiv_2405_18926

/-! ### Theorem 9 (`\label{th:linrate_1}`, `UN.tex`, lines 1314–1348) -/

section TheoremSeven

variable {d : ℕ}

private lemma linrate_one_from_sum {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q s V D D_s c_scale γ ε B : ℝ}
    (hf : HasPosDefHessian f) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D) (hrel : HasBoundedRelativeSize f (x 0) s V D_s)
    (hγ : HasBoundedHessianChange f x γ) (hM : 0 < M_q) (hc : 0 < c_scale)
    (hdec : HasOneStepDecreaseUpTo f x k q ((1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))))
    (hε : 0 < ε) (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star) (hB : 0 ≤ B)
    (hsum : 1 ≤ k →
      relRateConst q s V M_q D_s c_scale *
          ∑ t ∈ Finset.range k,
            localDualNorm f (x t) (gradient f (x (t + 1))) ^ 2 /
              localDualNorm f (x t) (gradient f (x t)) ^ 2 ≤ B) :
    (k : ℝ) ≤ γ⁻¹ * (B / relRateConst q s V M_q D_s c_scale) +
      2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / ε) := by
  have hs := hrel.s_ge_two
  have hmem : ∀ t ≤ k, x t ∈ initialLevelSet f (x 0) :=
    fun t ht ↦ hdec.mem_initialLevelSet (by positivity) ht
  have hf_pos : ∀ t ≤ k, 0 < f (x t) - f x_star := fun t ht ↦ hε.trans_le (hft t ht)
  obtain ⟨hV, hDs, hD_pos, hg₀⟩ :=
    pos_of_sub_min_pos hf hmin hD hrel (hmem 0 (Nat.zero_le k)) (hf_pos 0 (Nat.zero_le k))
  have hω := relRateConst_pos (q := q) hs hV hM hDs hc; have hγ_pos := hγ.pos
  have hf₀_diam : f (x 0) - f x_star ≤ localDualNorm f (x 0) (gradient f (x 0)) * D := by
    linarith [hf.sub_min_le_diam_mul_localDualNorm hmin hD (hmem 0 (Nat.zero_le k))]
  have hlog_nn : 0 ≤ Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr ((hft 0 (Nat.zero_le k)).trans hf₀_diam))
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero]; positivity
  · have hlower := sum_dualNorm_ratio_ge_sub_two_mul_log_diam hf hmin hD hk_pos hγ hmem hf_pos
    have hchain := (mul_le_mul_of_nonneg_left hlower hω.le).trans (hsum hk_pos)
    have hdiv := div_le_div_of_nonneg_right hchain (mul_pos hω hγ_pos).le
    have hlhs : relRateConst q s V M_q D_s c_scale * (γ * ((k : ℝ) -
        2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / (f (x k) - f x_star)))) /
        (relRateConst q s V M_q D_s c_scale * γ) =
        (k : ℝ) - 2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D /
          (f (x k) - f x_star)) := by field_simp [hω.ne', hγ_pos.ne']
    have hlog_le : Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / (f (x k) - f x_star)) ≤
        Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / ε) :=
      Real.log_le_log (div_pos (mul_pos hg₀ hD_pos) (hf_pos k le_rfl))
        (div_le_div_of_nonneg_left (mul_nonneg hg₀.le hD_pos.le) hε (hft k le_rfl))
    rw [hlhs, div_mul_eq_div_div, div_eq_mul_inv _ γ, mul_comm _ γ⁻¹] at hdiv; linarith

/-- Repaired Theorem 9 (`\label{th:linrate_1}`, `q < s`, `UN.tex`, lines 1318–1320) with `γ⁻¹`. -/
theorem linrate_one_gt_of_one_step_decrease
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ} {q M_q s V D D_s c_scale γ ε : ℝ}
    (hf : HasPosDefHessian f) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D) (hrel : HasBoundedRelativeSize f (x 0) s V D_s)
    (hγ : HasBoundedHessianChange f x γ) (hq : 2 ≤ q) (hqs : q < s)
    (hM : 0 < M_q) (hc : 0 < c_scale)
    (hdec : HasOneStepDecreaseUpTo f x k q ((1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))))
    (hε : 0 < ε) (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star) :
    (k : ℝ) ≤
      2 * γ⁻¹ * c_scale * (s * (q - 1) / (s - q)) * ((s - 1) / s) ^ relRateExp q s *
          (9 * M_q * D_s ^ q / V ^ (q / s)) ^ (1 / (q - 1)) *
          (ε ^ (-(s - q) / (s * (q - 1))) -
            (f (x 0) - f x_star) ^ (-(s - q) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / ε) := by
  have hs := hrel.s_ge_two
  have hs0 : 0 < s := by linarith
  have hf_pos : ∀ t ≤ k, 0 < f (x t) - f x_star := fun t ht ↦ hε.trans_le (hft t ht)
  obtain ⟨hV, hDs, -, -⟩ := pos_of_sub_min_pos hf hmin hD hrel
    (hdec.mem_initialLevelSet (by positivity) (Nat.zero_le k)) (hf_pos 0 (Nat.zero_le k))
  let β := relRateExp q s - 1
  have hβ : 0 < β := by
    dsimp [β]; rw [relRateExp_sub_one (by linarith) hs0.ne']
    exact div_pos (by linarith) (mul_pos (by linarith) hs0)
  have hexp_neg : -(s - q) / (s * (q - 1)) = -β := by
    dsimp [β]; rw [relRateExp_sub_one (by linarith) hs0.ne']; ring
  have hB : 0 ≤ (1 / β) * (ε ^ (-β) - (f (x 0) - f x_star) ^ (-β)) := by
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    rw [Real.rpow_neg (hf_pos 0 (Nat.zero_le k)).le, Real.rpow_neg hε.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hε _)
      (Real.rpow_le_rpow hε.le (hft 0 (Nat.zero_le k)) hβ.le)
  have hlin := linrate_one_from_sum hf hmin hD hrel hγ hM hc hdec hε hft hB fun _ ↦ by
    rw [Finset.mul_sum]
    have htel := (Finset.sum_le_sum fun t ht ↦ hf.strictly_one_step_of_gt hmin hrel hq hqs hM hc
      hdec (Finset.mem_range.mp ht) (hf_pos (t + 1) (Finset.mem_range.mp ht))).trans_eq
      (Finset.sum_range_sub (fun t ↦ 1 / (β * (f (x t) - f x_star) ^ β)) k)
    have hfk : 1 / (f (x k) - f x_star) ^ β ≤ ε ^ (-β) := by
      rw [one_div, Real.rpow_neg hε.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hε _) (Real.rpow_le_rpow hε.le (hft k le_rfl) hβ.le)
    have hsplit : 1 / (β * (f (x k) - f x_star) ^ β) - 1 / (β * (f (x 0) - f x_star) ^ β) =
        (1 / β) * (1 / (f (x k) - f x_star) ^ β - (f (x 0) - f x_star) ^ (-β)) := by
      rw [Real.rpow_neg (hf_pos 0 (Nat.zero_le k)).le]
      field_simp [hβ.ne', (Real.rpow_pos_of_pos (hf_pos 0 (Nat.zero_le k)) β).ne',
        (Real.rpow_pos_of_pos (hf_pos k le_rfl) β).ne']
    exact htel.trans (hsplit ▸ mul_le_mul_of_nonneg_left (sub_le_sub_right hfk _) (by positivity))
  have hcoef : γ⁻¹ * ((1 / β) * (ε ^ (-β) - (f (x 0) - f x_star) ^ (-β)) /
      relRateConst q s V M_q D_s c_scale) =
      2 * γ⁻¹ * c_scale * (s * (q - 1) / (s - q)) * ((s - 1) / s) ^ relRateExp q s *
        (9 * M_q * D_s ^ q / V ^ (q / s)) ^ (1 / (q - 1)) *
        (ε ^ (-(s - q) / (s * (q - 1))) - (f (x 0) - f x_star) ^ (-(s - q) / (s * (q - 1)))) := by
    have hω := relRateConst_pos (q := q) hs hV hM hDs hc
    have h1 := inv_relRateConst_mul_sub_one (c_scale := c_scale) hq hqs hV hM.le hDs.le
    rw [show γ⁻¹ * ((1 / β) * (ε ^ (-β) - (f (x 0) - f x_star) ^ (-β)) /
        relRateConst q s V M_q D_s c_scale) =
        γ⁻¹ * (1 / (relRateConst q s V M_q D_s c_scale * β)) *
        (ε ^ (-β) - (f (x 0) - f x_star) ^ (-β)) by field_simp [hω.ne', hβ.ne'], h1, hexp_neg]
    ring
  linarith [hlin, hcoef]

/-- Repaired Theorem 9 (`\label{th:linrate_1}`, `s = q`, `UN.tex`, lines 1322–1327) with `γ⁻¹`. -/
theorem linrate_one_eq_of_one_step_decrease
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ} {q M_q V D D_q c_scale γ ε : ℝ}
    (hf : HasPosDefHessian f) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D) (hrel : HasBoundedRelativeSize f (x 0) q V D_q)
    (hγ : HasBoundedHessianChange f x γ) (hq : 2 ≤ q) (hM : 0 < M_q) (hc : 0 < c_scale)
    (hdec : HasOneStepDecreaseUpTo f x k q ((1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))))
    (hε : 0 < ε) (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star) :
    (k : ℝ) ≤
      2 * γ⁻¹ * c_scale * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
          Real.log ((f (x 0) - f x_star) / ε) +
        2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / ε) := by
  have hq0 : 0 < q := by linarith
  have hf_pos : ∀ t ≤ k, 0 < f (x t) - f x_star := fun t ht ↦ hε.trans_le (hft t ht)
  obtain ⟨hV, hDq, -, -⟩ := pos_of_sub_min_pos hf hmin hD hrel
    (hdec.mem_initialLevelSet (by positivity) (Nat.zero_le k)) (hf_pos 0 (Nat.zero_le k))
  have hB : 0 ≤ Real.log ((f (x 0) - f x_star) / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr (hft 0 (Nat.zero_le k)))
  have hlin := linrate_one_from_sum hf hmin hD hrel hγ hM hc hdec hε hft hB fun _ ↦ by
    rw [Finset.mul_sum]
    have hrew : ∀ t ∈ Finset.range k,
        Real.log ((f (x t) - f x_star) / (f (x (t + 1)) - f x_star)) =
          (-Real.log (f (x (t + 1)) - f x_star)) - (-Real.log (f (x t) - f x_star)) := fun t ht ↦
      by rw [Real.log_div (hf_pos t (Finset.mem_range.mp ht).le).ne'
        (hf_pos (t + 1) (Finset.mem_range.mp ht)).ne']; ring
    calc ∑ t ∈ Finset.range k, relRateConst q q V M_q D_q c_scale *
            (localDualNorm f (x t) (gradient f (x (t + 1))) ^ 2 /
              localDualNorm f (x t) (gradient f (x t)) ^ 2)
        ≤ ∑ t ∈ Finset.range k, Real.log ((f (x t) - f x_star) / (f (x (t + 1)) - f x_star)) :=
          Finset.sum_le_sum fun t ht ↦ hf.strictly_one_step_of_eq hmin hrel hq hM hc hdec
            (Finset.mem_range.mp ht) (hf_pos (t + 1) (Finset.mem_range.mp ht))
      _ = Real.log ((f (x 0) - f x_star) / (f (x k) - f x_star)) := by
          rw [Finset.sum_congr rfl hrew,
            Finset.sum_range_sub (fun t ↦ -Real.log (f (x t) - f x_star)),
            Real.log_div (hf_pos 0 (Nat.zero_le k)).ne' (hf_pos k le_rfl).ne']; ring
      _ ≤ Real.log ((f (x 0) - f x_star) / ε) :=
          Real.log_le_log (div_pos (hf_pos 0 (Nat.zero_le k)) (hf_pos k le_rfl))
            (div_le_div_of_nonneg_left (hf_pos 0 (Nat.zero_le k)).le hε (hft k le_rfl))
  have h1 := inv_relRateConst_eq (q := q) (s := q) (M_q := M_q) (D_s := D_q)
    (c_scale := c_scale) hq hV hM.le hDq.le
  rw [relRateExp_self (by linarith) hq0.ne', Real.rpow_one, div_self hq0.ne', Real.rpow_one] at h1
  have hcoef : γ⁻¹ * (Real.log ((f (x 0) - f x_star) / ε) / relRateConst q q V M_q D_q c_scale) =
      2 * γ⁻¹ * c_scale * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
        Real.log ((f (x 0) - f x_star) / ε) := by
    rw [show Real.log ((f (x 0) - f x_star) / ε) / relRateConst q q V M_q D_q c_scale =
        (1 / relRateConst q q V M_q D_q c_scale) * Real.log ((f (x 0) - f x_star) / ε) by ring,
      h1]; ring
  linarith [hlin, hcoef]

/-- Theorem 9 (`\label{th:linrate_1}`, `q < s`) for Root Newton (`rnSeq`). -/
theorem IsLocalHolderSmoothQ.linrate_one_gt_rnSeq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q M_q s V D D_s γ ε : ℝ} {x₀ x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f x₀ D) (hrel : HasBoundedRelativeSize f x₀ s V D_s)
    (hγ : HasBoundedHessianChange f (rnSeq f q M_q x₀) γ) (hqs : q < s)
    (hε : 0 < ε) (hft : ∀ t ≤ k, ε ≤ f (rnSeq f q M_q x₀ t) - f x_star) :
    (k : ℝ) ≤
      2 * γ⁻¹ * (s * (q - 1) / (s - q)) * ((s - 1) / s) ^ relRateExp q s *
          (9 * M_q * D_s ^ q / V ^ (q / s)) ^ (1 / (q - 1)) *
          (ε ^ (-(s - q) / (s * (q - 1))) -
            (f x₀ - f x_star) ^ (-(s - q) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) * D / ε) := by
  simpa only [rnSeq_zero, mul_one] using linrate_one_gt_of_one_step_decrease hf.hasPosDefHessian
    hmin (by simpa [rnSeq_zero] using hD) (by simpa [rnSeq_zero] using hrel) hγ hf.q_ge_two hqs hM
    one_pos (by simpa using (hf.hasOneStepDecrease_rnSeq hM x₀).upTo k) hε hft

/-- Theorem 9 (`\label{th:linrate_1}`, `s = q`) for Root Newton (`rnSeq`). -/
theorem IsLocalHolderSmoothQ.linrate_one_eq_rnSeq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q M_q V D D_q γ ε : ℝ} {x₀ x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f x₀ D) (hrel : HasBoundedRelativeSize f x₀ q V D_q)
    (hγ : HasBoundedHessianChange f (rnSeq f q M_q x₀) γ)
    (hε : 0 < ε) (hft : ∀ t ≤ k, ε ≤ f (rnSeq f q M_q x₀ t) - f x_star) :
    (k : ℝ) ≤
      2 * γ⁻¹ * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
          Real.log ((f x₀ - f x_star) / ε) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) * D / ε) := by
  simpa only [rnSeq_zero, mul_one] using linrate_one_eq_of_one_step_decrease hf.hasPosDefHessian
    hmin (by simpa [rnSeq_zero] using hD) (by simpa [rnSeq_zero] using hrel) hγ hf.q_ge_two hM
    one_pos (by simpa using (hf.hasOneStepDecrease_rnSeq hM x₀).upTo k) hε hft

/-- Theorem 9 (`\label{th:linrate_1}`, `q < s`) for Universal Backtracking (`unSeq`). -/
theorem IsLocalHolderSmoothQ.linrate_one_gt_unSeq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q M_q β c σ₀ s V D D_s γ ε : ℝ} {x₀ x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f x₀ D) (hrel : HasBoundedRelativeSize f x₀ s V D_s)
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ) (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1)
    (hσ₀_pos : 0 < σ₀) (hσ₀_le : σ₀ ≤ universalParamAt f q M_q β x₀) (hc_gt : 1 < c)
    (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c) (hqs : q < s)
    (hε : 0 < ε) (hft : ∀ t ≤ k, ε ≤ f (unSeq f β c x₀ σ₀ t) - f x_star) :
    (k : ℝ) ≤
      2 * γ⁻¹ * c * (s * (q - 1) / (s - q)) * ((s - 1) / s) ^ relRateExp q s *
          (9 * M_q * D_s ^ q / V ^ (q / s)) ^ (1 / (q - 1)) *
          (ε ^ (-(s - q) / (s * (q - 1))) -
            (f x₀ - f x_star) ^ (-(s - q) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) * D / ε) := by
  simpa only [unSeq_zero] using linrate_one_gt_of_one_step_decrease hf.hasPosDefHessian hmin
    (by simpa [unSeq_zero] using hD) (by simpa [unSeq_zero] using hrel) hγ hf.q_ge_two hqs hM
    (zero_lt_one.trans hc_gt)
    ((hf.hasOneStepDecrease_unSeq hγ hβ hσ₀_pos hσ₀_le hc_gt hc_ge).upTo k) hε hft

/-- Theorem 9 (`\label{th:linrate_1}`, `s = q`) for Universal Backtracking (`unSeq`). -/
theorem IsLocalHolderSmoothQ.linrate_one_eq_unSeq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q M_q β c σ₀ V D D_q γ ε : ℝ} {x₀ x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f x₀ D) (hrel : HasBoundedRelativeSize f x₀ q V D_q)
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ) (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1)
    (hσ₀_pos : 0 < σ₀) (hσ₀_le : σ₀ ≤ universalParamAt f q M_q β x₀) (hc_gt : 1 < c)
    (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c)
    (hε : 0 < ε) (hft : ∀ t ≤ k, ε ≤ f (unSeq f β c x₀ σ₀ t) - f x_star) :
    (k : ℝ) ≤
      2 * γ⁻¹ * c * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
          Real.log ((f x₀ - f x_star) / ε) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) * D / ε) := by
  simpa only [unSeq_zero] using linrate_one_eq_of_one_step_decrease hf.hasPosDefHessian hmin
    (by simpa [unSeq_zero] using hD) (by simpa [unSeq_zero] using hrel) hγ hf.q_ge_two hM
    (zero_lt_one.trans hc_gt)
    ((hf.hasOneStepDecrease_unSeq hγ hβ hσ₀_pos hσ₀_le hc_gt hc_ge).upTo k) hε hft

/-- Theorem 9 (`\label{th:linrate_1}`, `q < s`) for `GRLS` (`IsGRLSSeq`). -/
theorem IsGRLSSeq.linrate_one_gt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q s V D D_s γ ε : ℝ}
    (hseq : IsGRLSSeq f x) (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f (x 0) D)
    (hrel : HasBoundedRelativeSize f (x 0) s V D_s) (hγ : HasBoundedHessianChange f x γ)
    (hqs : q < s) (hε : 0 < ε) (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star) :
    (k : ℝ) ≤
      2 * γ⁻¹ * (s * (q - 1) / (s - q)) * ((s - 1) / s) ^ relRateExp q s *
          (9 * M_q * D_s ^ q / V ^ (q / s)) ^ (1 / (q - 1)) *
          (ε ^ (-(s - q) / (s * (q - 1))) -
            (f (x 0) - f x_star) ^ (-(s - q) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / ε) := by
  simpa only [mul_one] using linrate_one_gt_of_one_step_decrease hf.hasPosDefHessian hmin hD hrel
    hγ hf.q_ge_two hqs hM one_pos (by simpa using (hseq.hasOneStepDecrease hf hM).upTo k) hε hft

/-- Theorem 9 (`\label{th:linrate_1}`, `s = q`) for `GRLS` (`IsGRLSSeq`). -/
theorem IsGRLSSeq.linrate_one_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q V D D_q γ ε : ℝ}
    (hseq : IsGRLSSeq f x) (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f (x 0) D)
    (hrel : HasBoundedRelativeSize f (x 0) q V D_q) (hγ : HasBoundedHessianChange f x γ)
    (hε : 0 < ε) (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star) :
    (k : ℝ) ≤
      2 * γ⁻¹ * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
          Real.log ((f (x 0) - f x_star) / ε) +
        2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / ε) := by
  simpa only [mul_one] using linrate_one_eq_of_one_step_decrease hf.hasPosDefHessian hmin hD hrel
    hγ hf.q_ge_two hM one_pos (by simpa using (hseq.hasOneStepDecrease hf hM).upTo k) hε hft

/-- Remark on Theorem 9 (`\label{th:linrate_1}`, `q < s`) for `GN` (`IsGreedyNewtonSeq`). -/
theorem IsGreedyNewtonSeq.linrate_one_gt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q c_bar s V D D_s γ ε : ℝ}
    (hseq : IsGreedyNewtonSeq f x) (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hc : 3 / 5 ≤ c_bar)
    (hgrad : ∀ t : ℕ, localDualNorm f (x t) (gradient f (x (t + 1))) ≤
      c_bar * localDualNorm f (x t) (gradient f (x t)))
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f (x 0) D)
    (hrel : HasBoundedRelativeSize f (x 0) s V D_s) (hγ : HasBoundedHessianChange f x γ)
    (hqs : q < s) (hε : 0 < ε) (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star) :
    (k : ℝ) ≤
      2 * γ⁻¹ * c_bar ^ 2 * (s * (q - 1) / (s - q)) * ((s - 1) / s) ^ relRateExp q s *
          (9 * M_q * D_s ^ q / V ^ (q / s)) ^ (1 / (q - 1)) *
          (ε ^ (-(s - q) / (s * (q - 1))) -
            (f (x 0) - f x_star) ^ (-(s - q) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / ε) :=
  linrate_one_gt_of_one_step_decrease hf.hasPosDefHessian hmin hD hrel hγ hf.q_ge_two hqs hM
    (sq_pos_of_pos (by linarith)) ((hseq.hasOneStepDecrease hf hM hc hgrad).upTo k) hε hft

/-- Remark on Theorem 9 (`\label{th:linrate_1}`, `s = q`) for `GN` (`IsGreedyNewtonSeq`). -/
theorem IsGreedyNewtonSeq.linrate_one_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q c_bar V D D_q γ ε : ℝ}
    (hseq : IsGreedyNewtonSeq f x) (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hc : 3 / 5 ≤ c_bar)
    (hgrad : ∀ t : ℕ, localDualNorm f (x t) (gradient f (x (t + 1))) ≤
      c_bar * localDualNorm f (x t) (gradient f (x t)))
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f (x 0) D)
    (hrel : HasBoundedRelativeSize f (x 0) q V D_q) (hγ : HasBoundedHessianChange f x γ)
    (hε : 0 < ε) (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star) :
    (k : ℝ) ≤
      2 * γ⁻¹ * c_bar ^ 2 * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
          Real.log ((f (x 0) - f x_star) / ε) +
        2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / ε) :=
  linrate_one_eq_of_one_step_decrease hf.hasPosDefHessian hmin hD hrel hγ hf.q_ge_two hM
    (sq_pos_of_pos (by linarith)) ((hseq.hasOneStepDecrease hf hM hc hgrad).upTo k) hε hft

end TheoremSeven

/-! ### Theorems 6 and 8 (`\label{th:doikov_linear_from_main}`, `UN.tex`, lines 672–686,
1188–1199) -/

section DoikovLinear

variable {d : ℕ}

/-- Repaired Theorem 6 / Appendix G Theorem 8 (`\label{th:doikov_linear_from_main}`, `UN.tex`,
lines 672–683 and 1188–1199): once `k` exceeds the `s = q` linear-rate bound (with `γ⁻¹`),
`f (x k) - f x_star ≤ ε`. -/
theorem sub_min_le_of_linrate_lt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q V D D_q c_scale γ ε : ℝ}
    (hf : HasPosDefHessian f) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D) (hrel : HasBoundedRelativeSize f (x 0) q V D_q)
    (hγ : HasBoundedHessianChange f x γ) (hq : 2 ≤ q) (hM : 0 < M_q) (hc : 0 < c_scale)
    (hdec : HasOneStepDecreaseUpTo f x k q ((1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))))
    (hε : 0 < ε)
    (hk : 2 * γ⁻¹ * c_scale * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
        Real.log ((f (x 0) - f x_star) / ε) +
      2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / ε) < (k : ℝ)) :
    f (x k) - f x_star ≤ ε := by
  by_contra hgt
  have hc₅ : 0 ≤ (1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1)) := by positivity
  have hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star := fun t ht ↦ by
    linarith [not_lt.mp (not_le.mp hgt |>.le.not_gt), hdec.antitone hc₅ (mem_Iic.mpr ht)
      (mem_Iic.mpr le_rfl) ht, not_le.mp hgt]
  exact not_le.mpr hk (linrate_one_eq_of_one_step_decrease hf hmin hD hrel hγ hq hM hc hdec hε hft)

/-- Theorem 6 / Theorem 8 for Root Newton (`rnSeq`). -/
theorem IsLocalHolderSmoothQ.sub_min_rnSeq_le_of_linrate_lt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q M_q V D D_q γ ε : ℝ} {x₀ x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f x₀ D) (hrel : HasBoundedRelativeSize f x₀ q V D_q)
    (hγ : HasBoundedHessianChange f (rnSeq f q M_q x₀) γ) (hε : 0 < ε)
    (hk : 2 * γ⁻¹ * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
        Real.log ((f x₀ - f x_star) / ε) +
      2 * Real.log (localDualNorm f x₀ (gradient f x₀) * D / ε) < (k : ℝ)) :
    f (rnSeq f q M_q x₀ k) - f x_star ≤ ε :=
  sub_min_le_of_linrate_lt hf.hasPosDefHessian hmin (by simpa [rnSeq_zero] using hD)
    (by simpa [rnSeq_zero] using hrel) hγ hf.q_ge_two hM one_pos
    (by simpa using (hf.hasOneStepDecrease_rnSeq hM x₀).upTo k) hε
    (by simpa only [rnSeq_zero, mul_one] using hk)

/-- Theorem 6 / Theorem 8 for Universal Backtracking
(`unSeq`). -/
theorem IsLocalHolderSmoothQ.sub_min_unSeq_le_of_linrate_lt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q M_q β c σ₀ V D D_q γ ε : ℝ} {x₀ x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f x₀ D) (hrel : HasBoundedRelativeSize f x₀ q V D_q)
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ) (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1)
    (hσ₀_pos : 0 < σ₀) (hσ₀_le : σ₀ ≤ universalParamAt f q M_q β x₀) (hc_gt : 1 < c)
    (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c) (hε : 0 < ε)
    (hk : 2 * γ⁻¹ * c * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
        Real.log ((f x₀ - f x_star) / ε) +
      2 * Real.log (localDualNorm f x₀ (gradient f x₀) * D / ε) < (k : ℝ)) :
    f (unSeq f β c x₀ σ₀ k) - f x_star ≤ ε :=
  sub_min_le_of_linrate_lt hf.hasPosDefHessian hmin (by simpa [unSeq_zero] using hD)
    (by simpa [unSeq_zero] using hrel) hγ hf.q_ge_two hM (zero_lt_one.trans hc_gt)
    ((hf.hasOneStepDecrease_unSeq hγ hβ hσ₀_pos hσ₀_le hc_gt hc_ge).upTo k) hε
    (by simpa only [unSeq_zero] using hk)

/-- Theorem 6 / Theorem 8 for `GRLS` (`IsGRLSSeq`). -/
theorem IsGRLSSeq.sub_min_le_of_linrate_lt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q V D D_q γ ε : ℝ}
    (hseq : IsGRLSSeq f x) (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f (x 0) D)
    (hrel : HasBoundedRelativeSize f (x 0) q V D_q) (hγ : HasBoundedHessianChange f x γ)
    (hε : 0 < ε)
    (hk : 2 * γ⁻¹ * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
        Real.log ((f (x 0) - f x_star) / ε) +
      2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / ε) < (k : ℝ)) :
    f (x k) - f x_star ≤ ε :=
  Papers.arxiv_2405_18926.sub_min_le_of_linrate_lt hf.hasPosDefHessian hmin hD hrel hγ
    hf.q_ge_two hM one_pos (by simpa using (hseq.hasOneStepDecrease hf hM).upTo k) hε
    (by simpa only [mul_one] using hk)

/-- Remark on Theorem 6 / Theorem 8 (`\label{th:doikov_linear_from_main}`, `UN.tex`, line 685)
for `GN` (`IsGreedyNewtonSeq`). -/
theorem IsGreedyNewtonSeq.sub_min_le_of_linrate_lt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q c_bar V D D_q γ ε : ℝ}
    (hseq : IsGreedyNewtonSeq f x) (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hc : 3 / 5 ≤ c_bar)
    (hgrad : ∀ t : ℕ, localDualNorm f (x t) (gradient f (x (t + 1))) ≤
      c_bar * localDualNorm f (x t) (gradient f (x t)))
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f (x 0) D)
    (hrel : HasBoundedRelativeSize f (x 0) q V D_q) (hγ : HasBoundedHessianChange f x γ)
    (hε : 0 < ε)
    (hk : 2 * γ⁻¹ * c_bar ^ 2 * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
        Real.log ((f (x 0) - f x_star) / ε) +
      2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) * D / ε) < (k : ℝ)) :
    f (x k) - f x_star ≤ ε :=
  Papers.arxiv_2405_18926.sub_min_le_of_linrate_lt hf.hasPosDefHessian hmin hD hrel hγ
    hf.q_ge_two hM (sq_pos_of_pos (by linarith)) ((hseq.hasOneStepDecrease hf hM hc hgrad).upTo k)
    hε hk

end DoikovLinear

end Papers.arxiv_2405_18926

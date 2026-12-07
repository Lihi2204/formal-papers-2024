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

public import Papers.arxiv_2405_18926.GreedyDecrease

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Greedy Newton Line Search Global Convergence and Counterexample

Global $\mathcal{O}(k^{-(q - 1)})$ convergence guarantees for Greedy Newton line search
unconditionally across all `0 ≤ c_bar` via a prefix/suffix
threshold split (using the one-step threshold results in `GreedyDecrease.lean`), together with a
genuine 1D counterexample witnessing why the single-step lower bound
`IsGreedyNewtonStep.decrease_ge` requires `3 / 5 ≤ c_bar`, on `EuclideanSpace ℝ (Fin d)`
(`UN.tex`, `arXiv:2405.18926v2`).

## Main declarations

- **Corollary 2 (`\label{col:greedy_linesearch}`, all `0 ≤ c_bar`)**:
  - `Papers.arxiv_2405_18926.IsGreedyNewtonSeq.suboptimality_le_of_eq_zero`,
    `Papers.arxiv_2405_18926.IsGreedyNewtonSeq.suboptimality_le`,
    `Papers.arxiv_2405_18926.IsGreedyNewtonSeq.suboptimality_le_ciInf`,
    `Papers.arxiv_2405_18926.suboptimality_greedySeq_le_ciInf`,
    `Papers.arxiv_2405_18926.IsGreedyNewtonSeq.suboptimality_le_of_segment_bound`.
- **Counterexample for single-step `decrease_ge` at small `0 < c_bar < 3 / 5`**:
  - `Papers.arxiv_2405_18926.exists_counterexample_greedy_decrease_small_c_bar`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v2`):
  - Section 5 (`\label{eq:greedy_linesearch}`, lines 576–592).

## Formalization notes

- **Inherited placement of `γ⁻¹` in Corollary 2 (`UN.tex`, line 588, `arXiv:2405.18926v2`)**:
  Corollary 2 invokes Lemma 6, so the sublinear rate numerator
  carries `γ⁻¹` rather than `γ` (see `RateLemma.lean`).
- **One-step decrease threshold `3 / 5 ≤ c_bar` vs global Corollary 2 (`0 ≤ c_bar`)**:
  For `0 < c_bar < 3 / 5`, the single-step inequality `IsGreedyNewtonStep.decrease_ge`
  genuinely fails (`exists_counterexample_greedy_decrease_small_c_bar`), so `decrease_ge` and
  `IsGreedyNewtonSeq.hasOneStepDecrease` retain `3 / 5 ≤ c_bar` (`GreedyDecrease.lean`). Globally
  along an `IsGreedyNewtonSeq`, a prefix/suffix split at threshold `θ_* = 9 / 5` (`p = 2`) or
  `θ_* = 59 / 50` (`p = 3`) yields Corollary 2 (`suboptimality_le`, `suboptimality_le_ciInf`,
  `suboptimality_greedySeq_le_ciInf`) unconditionally for every `0 ≤ c_bar`.
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

section GreedyRates

variable {d : ℕ}

/-- Exact `c_bar = 0` boundary case of Corollary 2. -/
theorem IsGreedyNewtonSeq.suboptimality_le_of_eq_zero {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q D γ : ℝ}
    (hseq : IsGreedyNewtonSeq f x)
    (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 ≤ M_q)
    (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D)
    (hγ : 0 < γ)
    (hgrad0 : localDualNorm f (x 0) (gradient f (x 1)) ≤ 0)
    (hk : 1 ≤ k) :
    f (x k) - f x_star ≤
      9 * M_q * D ^ q * (4 * γ⁻¹ * (0 : ℝ) ^ 2 * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) +
        localDualNorm f (x 0) (gradient f (x 0)) * D * Real.exp (-(k : ℝ) / 4) := by
  have hg1_eq : localDualNorm f (x 0) (gradient f (x 1)) = 0 :=
    le_antisymm hgrad0 (localDualNorm_nonneg _ _ _)
  have hgrad_zero : gradient f (x 1) = 0 :=
    (hf.hasPosDefHessian.localDualNorm_eq_zero_iff (x 0)).mp hg1_eq
  have hx1_min : IsMinOn f Set.univ (x 1) := fun z _ ↦ by
    have h := hf.hasPosDefHessian.sub_le_inner_gradient (x 1) z
    rw [hgrad_zero, inner_zero_left] at h
    exact sub_nonpos.mp (by linarith)
  have hfx1 : f (x 1) = f x_star := le_antisymm (hx1_min (mem_univ x_star)) (hmin (mem_univ (x 1)))
  have hmono : ∀ m n : ℕ, m ≤ n → f (x n) ≤ f (x m) := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | @step r _ ih =>
      have hstep :=
        (isGreedyNewtonStep_iff.mp (isGreedyNewtonSeq_iff.mp hseq r)).2
          (self_mem_newtonSegment f (x r))
      exact hstep.trans ih
  have hfk_eq : f (x k) - f x_star = 0 :=
    le_antisymm (by linarith [hmono 1 k hk, hfx1]) (sub_nonneg.mpr (hmin (mem_univ (x k))))
  rw [hfk_eq]
  have hq1_pos : 0 < q - 1 := by linarith [hf.q_ge_two]
  have hD_nn : 0 ≤ D := hD.nonneg
  have hg₀_nn : 0 ≤ localDualNorm f (x 0) (gradient f (x 0)) := localDualNorm_nonneg _ _ _
  positivity

private lemma exp_neg_half_ge : (20 / 33 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
  have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 4, (1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) = 79 / 48 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hle : Real.exp (1 / 2 : ℝ) ≤ 33 / 20 := by
    have h1 := (abs_le.mp hb).2
    rw [hsum] at h1
    norm_num at h1
    linarith
  rw [Real.exp_neg]
  calc (20 / 33 : ℝ) = (33 / 20 : ℝ)⁻¹ := by norm_num
    _ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) hle

private lemma greedy_suboptimality_le_of_split {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q D γ c_bar : ℝ}
    (hf : HasPosDefHessian f)
    (hseq : IsGreedyNewtonSeq f x)
    (hM : 0 < M_q)
    (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D)
    (hγ : HasBoundedHessianChange f x γ)
    (hq : 2 ≤ q)
    (hc : 0 < c_bar)
    (hk : 1 ≤ k)
    (above : ℕ → Prop)
    (h_above : ∀ t, 0 < localDualNorm f (x t) (gradient f (x t)) → above t →
      ((1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (q - 1))) *
          (localDualNorm f (x t) (gradient f (x (t + 1))) ^ 2 /
            localDualNorm f (x t) (gradient f (x t)) ^ ((q - 2) / (q - 1))) ≤
        f (x t) - f (x (t + 1)))
    (h_below : ∀ t, 0 < localDualNorm f (x t) (gradient f (x t)) → ¬ above t →
      localDualNorm f (x (t + 1)) (gradient f (x (t + 1))) ≤
          (20 / 33 : ℝ) * localDualNorm f (x t) (gradient f (x t)) ∧
        ¬ above (t + 1)) :
    f (x k) - f x_star ≤
      9 * M_q * D ^ q * (4 * γ⁻¹ * c_bar ^ 2 * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) +
        localDualNorm f (x 0) (gradient f (x 0)) * D * Real.exp (-(k : ℝ) / 4) := by
  let g : ℕ → ℝ := fun t ↦ localDualNorm f (x t) (gradient f (x t))
  let T₁ : ℝ :=
    9 * M_q * D ^ q * (4 * γ⁻¹ * c_bar ^ 2 * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1)
  let T₂ : ℝ := g 0 * D * Real.exp (-(k : ℝ) / 4)
  have hD_nn : 0 ≤ D := hD.nonneg
  have hγ_pos : 0 < γ := hγ.pos
  have hq1_pos : 0 < q - 1 := by linarith
  have hg₀_nn : 0 ≤ g 0 := localDualNorm_nonneg _ _ _
  have hT₁_nn : 0 ≤ T₁ := by dsimp [T₁]; positivity
  have hT₂_nn : 0 ≤ T₂ := by dsimp [T₂]; positivity
  have hanti : Antitone (fun t ↦ f (x t)) := antitone_nat_of_succ_le fun t ↦
    (isGreedyNewtonStep_iff.mp (isGreedyNewtonSeq_iff.mp hseq t)).2 (self_mem_newtonSegment f (x t))
  have hmem : ∀ t, x t ∈ initialLevelSet f (x 0) :=
    fun t ↦ mem_initialLevelSet_iff.mpr (hanti (Nat.zero_le t))
  have hfk_nn : 0 ≤ f (x k) - f x_star := sub_nonneg.mpr (hmin (mem_univ (x k)))
  rcases eq_or_lt_of_le hfk_nn with hfk0 | hfk_pos
  · change f (x k) - f x_star ≤ T₁ + T₂
    rw [← hfk0]
    exact add_nonneg hT₁_nn hT₂_nn
  · have hf_pos : ∀ t ≤ k, 0 < f (x t) - f x_star := fun t ht ↦ by
      linarith [hanti ht]
    have hf_diam : ∀ t ≤ k, f (x t) - f x_star ≤ D * g t :=
      fun t _ ↦ hf.sub_min_le_diam_mul_localDualNorm hmin hD (hmem t)
    have hDg₀ : 0 < D * g 0 := (hf_pos 0 (Nat.zero_le k)).trans_le (hf_diam 0 (Nat.zero_le k))
    have hD_pos : 0 < D := pos_of_mul_pos_left hDg₀ hg₀_nn
    have hg_pos : ∀ t ≤ k, 0 < g t :=
      fun t ht ↦ pos_of_mul_pos_right ((hf_pos t ht).trans_le (hf_diam t ht)) hD_nn
    let c₅ : ℝ := (1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (q - 1))
    have hc₅_pos : 0 < c₅ := by dsimp [c₅]; positivity
    classical
    by_cases hall : ∀ t < k, above t
    · have hdec : HasOneStepDecreaseUpTo f x k q c₅ :=
        hasOneStepDecreaseUpTo_iff.mpr fun t ht ↦ h_above t (hg_pos t ht.le) (hall t ht)
      have hrate := suboptimality_le_of_one_step_decrease hf hmin hD hγ hk hq hc₅_pos hdec
      have hsimp := rateTermSimplify (D := D) (c_scale := c_bar ^ 2)
        hq hM hγ_pos (sq_pos_of_pos hc) k hk
      dsimp only at hsimp
      rwa [hsimp] at hrate
    · push Not at hall
      let k₁ := Nat.find hall
      have hk₁_spec : k₁ < k ∧ ¬ above k₁ := Nat.find_spec hall
      have hk₁_lt : k₁ < k := hk₁_spec.1
      have hk₁_not : ¬ above k₁ := hk₁_spec.2
      have hk₁_min : ∀ t < k₁, above t := fun t ht ↦ by
        by_contra hnot
        exact (Nat.lt_find_iff hall t).mp ht t le_rfl ⟨lt_trans ht hk₁_lt, hnot⟩
      let k₂ := k - k₁
      have hk₂_pos : 1 ≤ k₂ := by omega
      have hk_eq : k₁ + k₂ = k := Nat.add_sub_of_le hk₁_lt.le
      have hsuffix : ∀ m, k₁ + m ≤ k →
          ¬ above (k₁ + m) ∧ g (k₁ + m) ≤ (20 / 33 : ℝ) ^ m * g k₁ := by
        intro m
        induction m with
        | zero =>
          intro _
          simpa using hk₁_not
        | succ m ih =>
          intro hm
          obtain ⟨hnot_m, hgm⟩ := ih (by omega)
          have hlt_m : k₁ + m < k := by omega
          obtain ⟨hstep_m, hnot_next⟩ := h_below (k₁ + m) (hg_pos (k₁ + m) hlt_m.le) hnot_m
          refine ⟨by simpa only [add_assoc] using hnot_next, ?_⟩
          rw [← add_assoc]
          calc g (k₁ + m + 1) ≤ (20 / 33 : ℝ) * g (k₁ + m) := hstep_m
            _ ≤ (20 / 33 : ℝ) * ((20 / 33 : ℝ) ^ m * g k₁) :=
                mul_le_mul_of_nonneg_left hgm (by norm_num)
            _ = (20 / 33 : ℝ) ^ (m + 1) * g k₁ := by rw [pow_succ]; ring
      have hgk_le : g k ≤ (20 / 33 : ℝ) ^ k₂ * g k₁ := by
        simpa only [hk_eq] using (hsuffix k₂ hk_eq.le).2
      have hexp_k₂ : (20 / 33 : ℝ) ^ k₂ ≤ Real.exp (-(k₂ : ℝ) / 2) := by
        calc (20 / 33 : ℝ) ^ k₂
            ≤ (Real.exp (-(1 / 2 : ℝ))) ^ k₂ := pow_le_pow_left₀ (by norm_num) exp_neg_half_ge k₂
          _ = Real.exp ((k₂ : ℕ) * -(1 / 2 : ℝ)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-(k₂ : ℝ) / 2) := by congr 1; ring
      rcases Nat.eq_zero_or_pos k₁ with hk₁0 | hk₁_pos
      · have hk₂_eq : k₂ = k := by omega
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hgk_exp : g k ≤ g 0 * Real.exp (-(k : ℝ) / 4) := by
          rw [hk₁0] at hgk_le
          rw [hk₂_eq] at hgk_le hexp_k₂
          have hexp_le : Real.exp (-(k : ℝ) / 2) ≤ Real.exp (-(k : ℝ) / 4) :=
            Real.exp_le_exp.mpr (by linarith)
          calc g k ≤ (20 / 33 : ℝ) ^ k * g 0 := hgk_le
            _ ≤ Real.exp (-(k : ℝ) / 4) * g 0 :=
                mul_le_mul_of_nonneg_right (hexp_k₂.trans hexp_le) hg₀_nn
            _ = g 0 * Real.exp (-(k : ℝ) / 4) := mul_comm _ _
        have hf_T₂ : f (x k) - f x_star ≤ T₂ := by
          calc f (x k) - f x_star ≤ D * g k := hf_diam k le_rfl
            _ ≤ D * (g 0 * Real.exp (-(k : ℝ) / 4)) := mul_le_mul_of_nonneg_left hgk_exp hD_nn
            _ = T₂ := by dsimp [T₂]; ring
        change f (x k) - f x_star ≤ T₁ + T₂
        linarith
      · have hk₁_ge : 1 ≤ k₁ := hk₁_pos
        have hfk₁_pos : 0 < f (x k₁) - f x_star := hf_pos k₁ hk₁_lt.le
        have hdec : HasOneStepDecreaseUpTo f x k₁ q c₅ :=
          hasOneStepDecreaseUpTo_iff.mpr fun t ht ↦
            h_above t (hg_pos t (lt_trans ht hk₁_lt).le) (hk₁_min t ht)
        have hsum_up := sum_dualNorm_ratio_le_inv_rpow_sub hf hmin hD hq hc₅_pos hdec hfk₁_pos
        have hsum_lo := sum_dualNorm_ratio_ge_of_hasBoundedHessianChange hk₁_ge hγ
          (fun t ht ↦ hg_pos t (ht.trans hk₁_lt.le))
        let β : ℝ := 1 / (q - 1)
        have hβ_pos : 0 < β := div_pos one_pos hq1_pos
        have hcoeff_pos : 0 < β * c₅ / D ^ (q / (q - 1)) :=
          div_pos (mul_pos hβ_pos hc₅_pos) (Real.rpow_pos_of_pos hD_pos _)
        let r : ℝ := g k₁ / g 0
        have hr_pos : 0 < r := div_pos (hg_pos k₁ hk₁_lt.le) (hg_pos 0 (Nat.zero_le k))
        have hk₁_rpos : 0 < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁_pos
        have hk_rpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk₁_pos hk₁_lt.le)
        let L : ℝ := (β * c₅ / D ^ (q / (q - 1))) * (γ * ((k₁ : ℝ) * r ^ ((2 : ℝ) / (k₁ : ℝ))))
        have hL_pos : 0 < L := by dsimp [L]; positivity
        have hL_le : L ≤ 1 / (f (x k₁) - f x_star) ^ β := by
          have h1 := (mul_le_mul_of_nonneg_left hsum_lo hcoeff_pos.le).trans hsum_up
          have hf₀_pos : 0 < 1 / (f (x 0) - f x_star) ^ β :=
            div_pos one_pos (Real.rpow_pos_of_pos (hf_pos 0 (Nat.zero_le k)) β)
          dsimp only [L, β, r, g] at h1 ⊢
          linarith
        have hfβ_pos : 0 < (f (x k₁) - f x_star) ^ β := Real.rpow_pos_of_pos hfk₁_pos β
        have hfβ_le : (f (x k₁) - f x_star) ^ β ≤ 1 / L := by
          rw [le_div_iff₀' hL_pos]
          have h := mul_le_mul_of_nonneg_right hL_le hfβ_pos.le
          rwa [one_div_mul_cancel hfβ_pos.ne'] at h
        let R : ℝ := (k : ℝ) / (2 * (k₁ : ℝ) * r ^ ((2 : ℝ) / (k₁ : ℝ)))
        have hR_pos : 0 < R := by dsimp [R]; positivity
        have h1L_eq :
            1 / L = (D ^ (q / (q - 1)) * (2 * γ⁻¹ * (q - 1)) / (c₅ * (k : ℝ))) * R := by
          dsimp only [L, R, β]
          have hDq_ne : D ^ (q / (q - 1)) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
          have hrp_ne : r ^ ((2 : ℝ) / (k₁ : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
          field_simp [hq1_pos.ne', hc₅_pos.ne', hγ_pos.ne', hk₁_rpos.ne', hk_rpos.ne', hDq_ne,
            hrp_ne]
        rcases le_or_gt R 1 with hR1 | h1R
        · have hbase : 1 / L ≤ D ^ (q / (q - 1)) * (2 * γ⁻¹ * (q - 1)) / (c₅ * (k : ℝ)) := by
            rw [h1L_eq]
            exact mul_le_of_le_one_right (by positivity) hR1
          have hrpow := Real.rpow_le_rpow hfβ_pos.le (hfβ_le.trans hbase) hq1_pos.le
          have hlhs : ((f (x k₁) - f x_star) ^ β) ^ (q - 1) = f (x k₁) - f x_star := by
            dsimp only [β]
            rw [← Real.rpow_mul hfk₁_pos.le, one_div_mul_cancel hq1_pos.ne', Real.rpow_one]
          have hrhs :
              (D ^ (q / (q - 1)) * (2 * γ⁻¹ * (q - 1)) / (c₅ * (k : ℝ))) ^ (q - 1) = T₁ := by
            have hnum_nn : 0 ≤ D ^ (q / (q - 1)) * (2 * γ⁻¹ * (q - 1)) := by positivity
            have hden_nn : 0 ≤ c₅ * (k : ℝ) := by positivity
            rw [Real.div_rpow hnum_nn hden_nn (q - 1),
              Real.mul_rpow (Real.rpow_nonneg hD_nn _) (by positivity),
              ← Real.rpow_mul hD_nn, div_mul_cancel₀ q hq1_pos.ne',
              Real.mul_rpow hc₅_pos.le hk_rpos.le]
            have hsimp := rateTermSimplify (D := D) (c_scale := c_bar ^ 2)
              hq hM hγ_pos (sq_pos_of_pos hc) k hk
            dsimp only at hsimp
            exact hsimp
          rw [hlhs, hrhs] at hrpow
          have hfk_le : f (x k) - f x_star ≤ T₁ := by
            have h1 : f (x k) - f x_star ≤ f (x k₁) - f x_star := by linarith [hanti hk₁_lt.le]
            exact h1.trans hrpow
          change f (x k) - f x_star ≤ T₁ + T₂
          linarith
        · have hlt_r : r ^ ((2 : ℝ) / (k₁ : ℝ)) < (k : ℝ) / (2 * (k₁ : ℝ)) := by
            dsimp only [R] at h1R
            have hden_pos : 0 < 2 * (k₁ : ℝ) * r ^ ((2 : ℝ) / (k₁ : ℝ)) := by positivity
            have h1 : 2 * (k₁ : ℝ) * r ^ ((2 : ℝ) / (k₁ : ℝ)) < (k : ℝ) :=
              (one_lt_div hden_pos).mp h1R
            rw [lt_div_iff₀ (by positivity)]
            linarith
          have hlog_cmp :
              ((2 : ℝ) / (k₁ : ℝ)) * Real.log r ≤ Real.log ((k : ℝ) / (2 * (k₁ : ℝ))) := by
            rw [← Real.log_rpow hr_pos]
            exact Real.log_le_log (Real.rpow_pos_of_pos hr_pos _) hlt_r.le
          have hlog_sub :
              Real.log ((k : ℝ) / (2 * (k₁ : ℝ))) ≤ (k : ℝ) / (2 * (k₁ : ℝ)) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hk_rpos (by positivity))
          have hk_cast : (k : ℝ) = (k₁ : ℝ) + (k₂ : ℝ) := by exact_mod_cast hk_eq.symm
          have hsub_eq : (k : ℝ) / (2 * (k₁ : ℝ)) - 1 = ((k₂ : ℝ) - (k₁ : ℝ)) / (2 * (k₁ : ℝ)) := by
            rw [hk_cast]
            field_simp [hk₁_rpos.ne']
            ring
          have hlog_r : Real.log r ≤ ((k₂ : ℝ) - (k₁ : ℝ)) / 4 := by
            have h1 : ((2 : ℝ) / (k₁ : ℝ)) * Real.log r ≤
                ((k₂ : ℝ) - (k₁ : ℝ)) / (2 * (k₁ : ℝ)) := by
              linarith
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (k₁ : ℝ) / 2)
            have hlhs : ((k₁ : ℝ) / 2) * (((2 : ℝ) / (k₁ : ℝ)) * Real.log r) = Real.log r := by
              field_simp [hk₁_rpos.ne']
            have hrhs : ((k₁ : ℝ) / 2) * (((k₂ : ℝ) - (k₁ : ℝ)) / (2 * (k₁ : ℝ))) =
                ((k₂ : ℝ) - (k₁ : ℝ)) / 4 := by
              field_simp [hk₁_rpos.ne']
              ring
            rwa [hlhs, hrhs] at h2
          have hr_eq_exp : r = Real.exp (Real.log r) := (Real.exp_log hr_pos).symm
          have hgk₁_eq : g k₁ = g 0 * Real.exp (Real.log r) := by
            rw [← hr_eq_exp]
            dsimp [r]
            field_simp [(hg_pos 0 (Nat.zero_le k)).ne']
          have hgk_exp : g k ≤ g 0 * Real.exp (-(k : ℝ) / 4) := by
            calc g k ≤ (20 / 33 : ℝ) ^ k₂ * g k₁ := hgk_le
              _ ≤ Real.exp (-(k₂ : ℝ) / 2) * (g 0 * Real.exp (Real.log r)) := by
                  rw [← hgk₁_eq]
                  exact mul_le_mul_of_nonneg_right hexp_k₂ (hg_pos k₁ hk₁_lt.le).le
              _ = g 0 * (Real.exp (-(k₂ : ℝ) / 2) * Real.exp (Real.log r)) := by ring
              _ = g 0 * Real.exp (-(k₂ : ℝ) / 2 + Real.log r) := by
                  rw [Real.exp_add]
              _ ≤ g 0 * Real.exp (-(k₂ : ℝ) / 2 + ((k₂ : ℝ) - (k₁ : ℝ)) / 4) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hg₀_nn
              _ = g 0 * Real.exp (-(k : ℝ) / 4) := by
                  rw [hk_cast]
                  congr 2
                  ring
          have hf_T₂ : f (x k) - f x_star ≤ T₂ := by
            calc f (x k) - f x_star ≤ D * g k := hf_diam k le_rfl
              _ ≤ D * (g 0 * Real.exp (-(k : ℝ) / 4)) := mul_le_mul_of_nonneg_left hgk_exp hD_nn
              _ = T₂ := by dsimp [T₂]; ring
          change f (x k) - f x_star ≤ T₁ + T₂
          linarith

/-- Corollary 2 (`\label{col:greedy_linesearch}`, single-parameter form), valid unconditionally
for every `0 ≤ c_bar`. -/
theorem IsGreedyNewtonSeq.suboptimality_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q D γ c_bar : ℝ}
    (hseq : IsGreedyNewtonSeq f x)
    (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 < M_q)
    (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D)
    (hγ : HasBoundedHessianChange f x γ)
    (hc : 0 ≤ c_bar)
    (hgrad : ∀ t : ℕ, localDualNorm f (x t) (gradient f (x (t + 1))) ≤
      c_bar * localDualNorm f (x t) (gradient f (x t)))
    (hk : 1 ≤ k) :
    f (x k) - f x_star ≤
      9 * M_q * D ^ q * (4 * γ⁻¹ * c_bar ^ 2 * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) +
        localDualNorm f (x 0) (gradient f (x 0)) * D * Real.exp (-(k : ℝ) / 4) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · exact hseq.suboptimality_le_of_eq_zero hf hM.le hmin hD hγ.pos
      (by simpa using hgrad 0) hk
  · obtain ⟨p, ν, hp, hpν, rfl⟩ := isLocalHolderSmoothQ_iff.mp hf
    rcases hp with rfl | rfl
    · have hf2 : IsLocalHessianHolder f ν M_q := (isLocalHolderSmooth_two f ν M_q).mp hpν
      have hq_eq1 : ((2 : ℕ) : ℝ) + ν - 1 = 1 + ν := by push_cast; ring
      have hq_eq2 : ((2 : ℕ) : ℝ) + ν - 2 = ν := by push_cast; ring
      have hq2 : 2 ≤ ((2 : ℕ) : ℝ) + ν := by push_cast; linarith [hf2.nu_nonneg]
      let above : ℕ → Prop := fun t ↦
        9 / 5 ≤ (9 * M_q) ^ (1 / (1 + ν)) *
          localDualNorm f (x t) (gradient f (x t)) ^ (ν / (1 + ν))
      refine greedy_suboptimality_le_of_split hf2.hasPosDefHessian hseq hM hmin hD hγ hq2
        hc_pos hk above (fun t hgt hab ↦ ?_) (fun t hgt hnot ↦ ?_)
      · rw [hq_eq1, hq_eq2]
        exact (isGreedyNewtonSeq_iff.mp hseq t).p2_decrease_ge_of_theta_ge hf2 hM hc_pos
          hgt (hgrad t) hab
      · exact (isGreedyNewtonSeq_iff.mp hseq t).p2_dualNorm_contraction_of_theta_lt hf2 hM
          hgt (lt_of_not_ge hnot)
    · have hf3 : IsLocalThirdDerivHolder f ν M_q :=
        (isLocalHolderSmooth_three f ν M_q).mp hpν
      have hq_eq1 : ((3 : ℕ) : ℝ) + ν - 1 = 2 + ν := by push_cast; ring
      have hq_eq2 : ((3 : ℕ) : ℝ) + ν - 2 = 1 + ν := by push_cast; ring
      have hq2 : 2 ≤ ((3 : ℕ) : ℝ) + ν := by push_cast; linarith [hf3.nu_nonneg]
      let above : ℕ → Prop := fun t ↦
        59 / 50 ≤ (9 * M_q) ^ (1 / (2 + ν)) *
          localDualNorm f (x t) (gradient f (x t)) ^ ((1 + ν) / (2 + ν))
      refine greedy_suboptimality_le_of_split hf3.hasPosDefHessian hseq hM hmin hD hγ hq2
        hc_pos hk above (fun t hgt hab ↦ ?_) (fun t hgt hnot ↦ ?_)
      · rw [hq_eq1, hq_eq2]
        exact (isGreedyNewtonSeq_iff.mp hseq t).p3_decrease_ge_of_theta_ge hf3 hM hc_pos
          hgt (hgrad t) hab
      · exact (isGreedyNewtonSeq_iff.mp hseq t).p3_dualNorm_contraction_of_theta_lt hf3 hM
          hgt (lt_of_not_ge hnot)

/-- Corollary 2 (`\label{col:greedy_linesearch}`, multi-parameter infimum form), valid
unconditionally for every `0 ≤ c_bar`. -/
theorem IsGreedyNewtonSeq.suboptimality_le_ciInf {ι : Sort*} [Nonempty ι]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M : ι → ℝ} {D γ c_bar : ℝ}
    (hseq : IsGreedyNewtonSeq f x)
    (hf : ∀ i, IsLocalHolderSmoothQ f (q i) (M i))
    (hM : ∀ i, 0 < M i)
    (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D)
    (hγ : HasBoundedHessianChange f x γ)
    (hc : 0 ≤ c_bar)
    (hgrad : ∀ t : ℕ, localDualNorm f (x t) (gradient f (x (t + 1))) ≤
      c_bar * localDualNorm f (x t) (gradient f (x t)))
    (hk : 1 ≤ k) :
    f (x k) - f x_star ≤
      (⨅ i, 9 * M i * D ^ (q i) *
          (4 * γ⁻¹ * c_bar ^ 2 * (q i - 1)) ^ (q i - 1) / (k : ℝ) ^ (q i - 1)) +
        localDualNorm f (x 0) (gradient f (x 0)) * D * Real.exp (-(k : ℝ) / 4) := by
  have hle : f (x k) - f x_star -
      localDualNorm f (x 0) (gradient f (x 0)) * D * Real.exp (-(k : ℝ) / 4) ≤
      ⨅ i, 9 * M i * D ^ (q i) *
        (4 * γ⁻¹ * c_bar ^ 2 * (q i - 1)) ^ (q i - 1) / (k : ℝ) ^ (q i - 1) := by
    refine le_ciInf fun i ↦ ?_
    linarith [hseq.suboptimality_le (hf i) (hM i) hmin hD hγ hc hgrad hk]
  linarith

/-- Specialization of Corollary 2 to `greedySeq f x₀`, valid
unconditionally for every `0 ≤ c_bar`. -/
theorem suboptimality_greedySeq_le_ciInf {ι : Sort*} [Nonempty ι]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M : ι → ℝ} {D γ c_bar : ℝ}
    (hf : ∀ i, IsLocalHolderSmoothQ f (q i) (M i))
    (hM : ∀ i, 0 < M i)
    (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f x₀ D)
    (hγ : HasBoundedHessianChange f (greedySeq f x₀) γ)
    (hc : 0 ≤ c_bar)
    (hgrad : ∀ t : ℕ, localDualNorm f (greedySeq f x₀ t)
        (gradient f (greedySeq f x₀ (t + 1))) ≤
      c_bar * localDualNorm f (greedySeq f x₀ t) (gradient f (greedySeq f x₀ t)))
    (hk : 1 ≤ k) :
    f (greedySeq f x₀ k) - f x_star ≤
      (⨅ i, 9 * M i * D ^ (q i) *
          (4 * γ⁻¹ * c_bar ^ 2 * (q i - 1)) ^ (q i - 1) / (k : ℝ) ^ (q i - 1)) +
        localDualNorm f x₀ (gradient f x₀) * D * Real.exp (-(k : ℝ) / 4) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  simpa only [greedySeq_zero] using
    ((hf i₀).hasPosDefHessian.isGreedyNewtonSeq_greedySeq x₀).suboptimality_le_ciInf
      hf hM hmin (by simpa only [greedySeq_zero] using hD) hγ hc hgrad hk

/-- Appendix B segment-bound specialization of Corollary 2 (`\label{col:greedy_linesearch}`,
`UN.tex`, line 937) under `∀ t, ∀ y ∈ newtonSegment f (x t),
‖∇f(y)‖_{x^t}^* ≤ c_bar * ‖∇f(x^t)‖_{x^t}^*`. -/
theorem IsGreedyNewtonSeq.suboptimality_le_of_segment_bound {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q D γ c_bar : ℝ}
    (hseq : IsGreedyNewtonSeq f x)
    (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 < M_q)
    (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D)
    (hγ : HasBoundedHessianChange f x γ)
    (hseg : ∀ t : ℕ, ∀ y ∈ newtonSegment f (x t),
      localDualNorm f (x t) (gradient f y) ≤
        c_bar * localDualNorm f (x t) (gradient f (x t)))
    (hk : 1 ≤ k) :
    f (x k) - f x_star ≤
      9 * M_q * D ^ q * (4 * γ⁻¹ * c_bar ^ 2 * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) +
        localDualNorm f (x 0) (gradient f (x 0)) * D * Real.exp (-(k : ℝ) / 4) := by
  by_cases hg0 : localDualNorm f (x 0) (gradient f (x 0)) = 0
  · have h1 := hseg 0 (x 1) (isGreedyNewtonStep_iff.mp (isGreedyNewtonSeq_iff.mp hseq 0)).1
    rw [hg0, mul_zero] at h1
    have h0 := hseq.suboptimality_le_of_eq_zero hf hM.le hmin hD hγ.pos h1 hk
    have hq1 : 0 < q - 1 := by linarith [hf.q_ge_two]
    have h0_eq :
        9 * M_q * D ^ q * (4 * γ⁻¹ * (0 : ℝ) ^ 2 * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) =
          0 := by
      rw [sq, mul_zero, mul_zero, zero_mul, Real.zero_rpow hq1.ne', mul_zero, zero_div]
    have hD0 : 0 ≤ D := hD.nonneg
    have hγ0 : 0 < γ := hγ.pos
    have h0_le : (0 : ℝ) ≤
        9 * M_q * D ^ q * (4 * γ⁻¹ * c_bar ^ 2 * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) := by
      positivity
    linarith
  · have hg0_pos : 0 < localDualNorm f (x 0) (gradient f (x 0)) :=
      lt_of_le_of_ne (localDualNorm_nonneg _ _ _) (Ne.symm hg0)
    have hself := hseg 0 (x 0) (self_mem_newtonSegment f (x 0))
    have hc1 : (1 : ℝ) ≤ c_bar := by
      rw [← mul_le_mul_iff_left₀ hg0_pos] at *
      nlinarith
    exact hseq.suboptimality_le hf hM hmin hD hγ (by linarith)
      (fun t ↦ hseg t (x (t + 1)) (isGreedyNewtonStep_iff.mp (isGreedyNewtonSeq_iff.mp hseq t)).1)
      hk

end GreedyRates

/-! ### Counterexample showing `IsGreedyNewtonStep.decrease_ge` requires `3 / 5 ≤ c_bar` -/

section GreedyDecreaseCounterexample

private noncomputable def gnCeE0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private noncomputable def gnCeProj : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ gnCeE0

private lemma gnCeE0_norm : ‖gnCeE0‖ = 1 := by simp [gnCeE0]

private lemma gnCeProj_e0 : gnCeProj gnCeE0 = 1 := by simp [gnCeProj, gnCeE0]

private lemma gnCe_eq_proj_smul (v : EuclideanSpace ℝ (Fin 1)) : v = gnCeProj v • gnCeE0 := by
  ext i
  fin_cases i
  change v 0 = ⟪gnCeE0, v⟫_ℝ * gnCeE0 0
  simp [gnCeE0, EuclideanSpace.inner_single_left]

private lemma gnCe_oneD_setup {φ φ' φ'' : ℝ → ℝ}
    (hcd : ContDiff ℝ 2 φ) (hd1 : ∀ t, HasDerivAt φ (φ' t) t)
    (hd2 : ∀ t, HasDerivAt φ' (φ'' t) t) (hpos : ∀ t, 0 < φ'' t) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ φ (gnCeProj z)
    HasPosDefHessian f ∧
      (∀ z, gradient f z = φ' (gnCeProj z) • gnCeE0) ∧
      (∀ z h, gradHessian f z h = (φ'' (gnCeProj z) * gnCeProj h) • gnCeE0) ∧
      (∀ z v, localNorm f z v = Real.sqrt (φ'' (gnCeProj z)) * |gnCeProj v|) ∧
      (∀ z c, localDualNorm f z (c • gnCeE0) = |c| / Real.sqrt (φ'' (gnCeProj z))) := by
  intro f
  have hf_grad : ∀ z, gradient f z = φ' (gnCeProj z) • gnCeE0 := fun z ↦ by
    have hfd : HasFDerivAt f ((φ' (gnCeProj z)) • gnCeProj) z :=
      (hd1 (gnCeProj z)).comp_hasFDerivAt z gnCeProj.hasFDerivAt
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd.congr_fderiv ?_
    ext v
    simp [gnCeProj]
  have hf_hess : ∀ z h, gradHessian f z h = (φ'' (gnCeProj z) * gnCeProj h) • gnCeE0 :=
    fun z h ↦ by
      have hgd :
          HasFDerivAt (gradient f) (((φ'' (gnCeProj z)) • gnCeProj).smulRight gnCeE0) z := by
        have h1 : HasFDerivAt (fun w ↦ φ' (gnCeProj w)) ((φ'' (gnCeProj z)) • gnCeProj) z :=
          (hd2 (gnCeProj z)).comp_hasFDerivAt z gnCeProj.hasFDerivAt
        rw [show gradient f = fun w ↦ φ' (gnCeProj w) • gnCeE0 from funext hf_grad]
        exact h1.smul_const gnCeE0
      have huniq := (hasFDerivAt_gradHessian hgd.differentiableAt).unique hgd
      simpa using congr_arg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] _ ↦ L h) huniq
  have hcd_f : ContDiff ℝ 2 f := hcd.comp gnCeProj.contDiff
  have hpd_clm : ∀ z, IsPosDefCLM (gradHessian f z) := fun z ↦ by
    refine isPosDefCLM_iff.mpr ⟨isSymmetric_gradHessian hcd_f.contDiffAt le_rfl, fun v hv ↦ ?_⟩
    rw [hf_hess z v, inner_smul_left, conj_trivial, mul_assoc]
    have hpv : gnCeProj v ≠ 0 := fun h0 ↦ hv (by rw [gnCe_eq_proj_smul v, h0, zero_smul])
    have hsq : 0 < gnCeProj v * ⟪gnCeE0, v⟫_ℝ := by
      change 0 < ⟪gnCeE0, v⟫_ℝ * ⟪gnCeE0, v⟫_ℝ
      exact mul_self_pos.mpr hpv
    exact mul_pos (hpos (gnCeProj z)) hsq
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have hstrict : StrictConvexOn ℝ Set.univ φ := by
      refine strictConvexOn_univ_of_deriv2_pos
        (Differentiable.continuous fun t ↦ (hd1 t).differentiableAt) fun t ↦ ?_
      have hd_eq : deriv φ = φ' := funext fun s ↦ (hd1 s).deriv
      rw [Function.iterate_succ_apply', Function.iterate_one, hd_eq, (hd2 t).deriv]
      exact hpos t
    exact hstrict.convexOn.comp_linearMap gnCeProj.toLinearMap
  have hf_pd : HasPosDefHessian f := hasPosDefHessian_iff.mpr ⟨hcd_f, hf_conv, hpd_clm⟩
  have hnorm : ∀ z v, localNorm f z v = Real.sqrt (φ'' (gnCeProj z)) * |gnCeProj v| :=
    fun z v ↦ by
      have hsq : localNorm f z v ^ 2 = (Real.sqrt (φ'' (gnCeProj z)) * |gnCeProj v|) ^ 2 := by
        rw [hf_pd.localNorm_sq z v, hf_hess z v, inner_smul_left, conj_trivial, mul_pow,
          Real.sq_sqrt (hpos (gnCeProj z)).le, sq_abs]
        change φ'' (gnCeProj z) * gnCeProj v * gnCeProj v = φ'' (gnCeProj z) * gnCeProj v ^ 2
        ring
      rw [← Real.sqrt_sq (localNorm_nonneg f z v),
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)), hsq]
  have hinv_e0 : ∀ z, invCLM (gradHessian f z) gnCeE0 = (φ'' (gnCeProj z))⁻¹ • gnCeE0 :=
    fun z ↦ by
      have h1 : gradHessian f z ((φ'' (gnCeProj z))⁻¹ • gnCeE0) = gnCeE0 := by
        rw [hf_hess, map_smul, gnCeProj_e0, smul_eq_mul, mul_one,
          mul_inv_cancel₀ (hpos (gnCeProj z)).ne', one_smul]
      exact (hpd_clm z).injective (by rw [(hpd_clm z).apply_invCLM, h1])
  have hdual : ∀ z c, localDualNorm f z (c • gnCeE0) = |c| / Real.sqrt (φ'' (gnCeProj z)) :=
    fun z c ↦ by
      have hsq : localDualNorm f z (c • gnCeE0) ^ 2 =
          (|c| / Real.sqrt (φ'' (gnCeProj z))) ^ 2 := by
        rw [hf_pd.localDualNorm_sq, map_smul, hinv_e0, smul_smul, inner_smul_left,
          inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, gnCeE0_norm, one_pow,
          mul_one, div_pow, sq_abs, Real.sq_sqrt (hpos (gnCeProj z)).le]
        ring
      rw [← Real.sqrt_sq (localDualNorm_nonneg _ _ _),
        ← Real.sqrt_sq (div_nonneg (abs_nonneg c) (Real.sqrt_nonneg _)), hsq]
  exact ⟨hf_pd, hf_grad, hf_hess, hnorm, hdual⟩

private lemma gnCe_oneD_thirdDerivVec {φ φ'' φ''' : ℝ → ℝ}
    (hhess : ∀ z h, gradHessian (fun w ↦ φ (gnCeProj w)) z h =
      (φ'' (gnCeProj z) * gnCeProj h) • gnCeE0)
    (hd3 : ∀ t, HasDerivAt φ'' (φ''' t) t) (x h₁ h₂ : EuclideanSpace ℝ (Fin 1)) :
    thirdDerivVec (fun w ↦ φ (gnCeProj w)) x h₁ h₂ =
      (φ''' (gnCeProj x) * gnCeProj h₁ * gnCeProj h₂) • gnCeE0 := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ φ (gnCeProj w)
  let T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := gnCeProj.smulRight gnCeE0
  have hgrad_eq : gradHessian f = fun z ↦ φ'' (gnCeProj z) • T := by
    funext z; ext h : 1
    rw [hhess z h]; simp [T, smul_smul]
  have hfd : HasFDerivAt (gradHessian f) (((φ''' (gnCeProj x)) • gnCeProj).smulRight T) x := by
    rw [hgrad_eq]
    exact ((hd3 (gnCeProj x)).comp_hasFDerivAt x gnCeProj.hasFDerivAt).smul_const T
  rw [thirdDerivVec_def, hfd.fderiv]
  simp [T, smul_smul, mul_assoc]

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` witnessing that `IsGreedyNewtonStep.decrease_ge`
genuinely fails when `0 < c_bar < 3 / 5`: for `f(z) = (1 / 2) * (z 0) ^ 2 + (1 / 1000) * (z 0) ^ 4`,
`x = !₂[1]`, `x_next = !₂[2 / 253]`, `q = 4`, `M_q = 3 / 125`, and `c_bar = 1 / 125`, every other
hypothesis of `IsGreedyNewtonStep.decrease_ge` holds, yet `f x - f x_next` is strictly smaller
than the `(1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (q - 1))` lower bound. -/
theorem exists_counterexample_greedy_decrease_small_c_bar :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x x_next : EuclideanSpace ℝ (Fin 1))
      (q M_q c_bar : ℝ),
      IsLocalHolderSmoothQ f q M_q ∧
      0 < M_q ∧
      0 < c_bar ∧
      c_bar < 3 / 5 ∧
      IsGreedyNewtonStep f x x_next ∧
      localDualNorm f x (gradient f x_next) ≤ c_bar * localDualNorm f x (gradient f x) ∧
      f x - f x_next <
        ((1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (q - 1))) *
          (localDualNorm f x (gradient f x_next) ^ 2 /
            localDualNorm f x (gradient f x) ^ ((q - 2) / (q - 1))) := by
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 + (1 / 1000 : ℝ) * t ^ 4
  let φ' : ℝ → ℝ := fun t ↦ t + (1 / 250 : ℝ) * t ^ 3
  let φ'' : ℝ → ℝ := fun t ↦ 1 + (3 / 250 : ℝ) * t ^ 2
  let φ''' : ℝ → ℝ := fun t ↦ (3 / 125 : ℝ) * t
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ φ (gnCeProj z)
  have hcd_φ : ContDiff ℝ 3 φ :=
    ((contDiff_const.mul (contDiff_id.pow 2)).add
      (contDiff_const.mul (contDiff_id.pow 4))).of_le le_top
  have hd1 : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦
    (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).add
      ((hasDerivAt_pow 4 t).const_mul (1 / 1000 : ℝ))).congr_deriv (by dsimp [φ']; ring)
  have hd2 : ∀ t, HasDerivAt φ' (φ'' t) t := fun t ↦
    ((hasDerivAt_id t).add
      ((hasDerivAt_pow 3 t).const_mul (1 / 250 : ℝ))).congr_deriv (by dsimp [φ'']; ring)
  have hd3 : ∀ t, HasDerivAt φ'' (φ''' t) t := fun t ↦
    ((hasDerivAt_const t (1 : ℝ)).add
      ((hasDerivAt_pow 2 t).const_mul (3 / 250 : ℝ))).congr_deriv (by dsimp [φ''']; ring)
  have hφ''_ge : ∀ t, 1 ≤ φ'' t := fun t ↦ by dsimp [φ'']; nlinarith [sq_nonneg t]
  have hφ''_pos : ∀ t, 0 < φ'' t := fun t ↦ by linarith [hφ''_ge t]
  obtain ⟨hf_pd, hgrad, hhess, hnorm, hdual⟩ :=
    gnCe_oneD_setup (hcd_φ.of_le (by norm_num)) hd1 hd2 hφ''_pos
  have htd : ∀ z h₁ h₂, thirdDerivVec f z h₁ h₂ =
      (φ''' (gnCeProj z) * gnCeProj h₁ * gnCeProj h₂) • gnCeE0 :=
    gnCe_oneD_thirdDerivVec hhess hd3
  have hf3 : IsLocalThirdDerivHolder f 1 (3 / 125) := by
    refine isLocalThirdDerivHolder_iff.mpr
      ⟨hcd_φ.comp gnCeProj.contDiff, hf_pd, ⟨zero_le_one, le_rfl⟩, by norm_num,
        fun u v h₁ h₂ ↦ ?_⟩
    have hsub : thirdDerivVec f u h₁ h₂ - thirdDerivVec f v h₁ h₂ =
        ((φ''' (gnCeProj u) - φ''' (gnCeProj v)) * gnCeProj h₁ * gnCeProj h₂) • gnCeE0 := by
      rw [htd u h₁ h₂, htd v h₁ h₂, ← sub_smul]
      congr 1
      ring
    rw [hsub, hdual, Real.rpow_one, hnorm u (u - v), hnorm u h₁, hnorm u h₂]
    let r : ℝ := Real.sqrt (φ'' (gnCeProj u))
    have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr (hφ''_ge (gnCeProj u))
    have hr_pos : 0 < r := by linarith
    have hinv_le : r⁻¹ ≤ r ^ 3 := by
      calc r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
        _ ≤ r ^ 3 := one_le_pow₀ hr1
    have habs_eq : |((φ''' (gnCeProj u) - φ''' (gnCeProj v)) * gnCeProj h₁ * gnCeProj h₂)| =
        (3 / 125 : ℝ) * |gnCeProj (u - v)| * |gnCeProj h₁| * |gnCeProj h₂| := by
      dsimp only [φ''']
      rw [map_sub, ← mul_sub, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 125)]
    rw [habs_eq, div_eq_mul_inv]
    calc (3 / 125 : ℝ) * |gnCeProj (u - v)| * |gnCeProj h₁| * |gnCeProj h₂| * r⁻¹
        ≤ (3 / 125 : ℝ) * |gnCeProj (u - v)| * |gnCeProj h₁| * |gnCeProj h₂| * r ^ 3 :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (3 / 125 : ℝ) * (r * |gnCeProj (u - v)|) * (r * |gnCeProj h₁|) * (r * |gnCeProj h₂|) := by
          ring
  have hf_q : IsLocalHolderSmoothQ f 4 (3 / 125) := by
    simpa only [show (3 : ℝ) + 1 = 4 by norm_num] using hf3.isLocalHolderSmoothQ
  let x : EuclideanSpace ℝ (Fin 1) := gnCeE0
  let x_next : EuclideanSpace ℝ (Fin 1) := (2 / 253 : ℝ) • gnCeE0
  have hnd : newtonDir f x = (251 / 253 : ℝ) • gnCeE0 := by
    apply (hf_pd.isPosDefCLM x).injective
    rw [hf_pd.gradHessian_newtonDir x, hgrad, hhess, map_smul, gnCeProj_e0]
    dsimp [x, φ', φ'']
    congr 1
    norm_num
  have hx_next_eq : x - (1 : ℝ) • newtonDir f x = x_next := by
    dsimp [x, x_next]
    rw [one_smul, hnd]
    calc gnCeE0 - (251 / 253 : ℝ) • gnCeE0
        = (1 - 251 / 253 : ℝ) • gnCeE0 := by rw [sub_smul, one_smul]
      _ = (2 / 253 : ℝ) • gnCeE0 := by norm_num
  have hstep : IsGreedyNewtonStep f x x_next := by
    refine isGreedyNewtonStep_iff.mpr
      ⟨mem_newtonSegment_iff.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, hx_next_eq⟩, ?_⟩
    rintro y hy
    obtain ⟨α, hα, rfl⟩ := mem_newtonSegment_iff.mp hy
    have hproj_next : gnCeProj x_next = 2 / 253 := by
      dsimp [x_next]; rw [map_smul, gnCeProj_e0, smul_eq_mul, mul_one]
    have hproj_y : 2 / 253 ≤ gnCeProj (x - α • newtonDir f x) := by
      rw [map_sub, map_smul, hnd, map_smul, gnCeProj_e0]
      simp only [smul_eq_mul]
      nlinarith only [hα.2]
    dsimp only [f, φ]
    rw [hproj_next]
    have hsq : (2 / 253 : ℝ) ^ 2 ≤ gnCeProj (x - α • newtonDir f x) ^ 2 := by
      nlinarith only [hproj_y]
    have hpow4 : (2 / 253 : ℝ) ^ 4 ≤ gnCeProj (x - α • newtonDir f x) ^ 4 := by
      nlinarith only [hsq]
    exact add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num))
      (mul_le_mul_of_nonneg_left hpow4 (by norm_num))
  have hgx_val : localDualNorm f x (gradient f x) = (251 / 250 : ℝ) / Real.sqrt (253 / 250) := by
    rw [hgrad, hdual]
    dsimp [x, φ', φ'']
    rw [gnCeProj_e0]
    norm_num
  have hux_val :
      localDualNorm f x (gradient f x_next) = |φ' (2 / 253)| / Real.sqrt (253 / 250) := by
    rw [hgrad, hdual]
    dsimp [x, x_next, φ'']
    rw [map_smul, gnCeProj_e0, smul_eq_mul, mul_one]
    norm_num
  have hgrad_le : localDualNorm f x (gradient f x_next) ≤
      (1 / 125 : ℝ) * localDualNorm f x (gradient f x) := by
    rw [hux_val, hgx_val]
    have hnum : |φ' (2 / 253)| ≤ (1 / 125 : ℝ) * (251 / 250) := by
      dsimp [φ']
      rw [abs_of_nonneg (by norm_num)]
      norm_num
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
  have hg_pos : 0 < localDualNorm f x (gradient f x) := by
    rw [hgx_val]; positivity
  have hg_le_one : localDualNorm f x (gradient f x) ≤ 1 := by
    rw [hgx_val]
    have hsq : ((251 / 250 : ℝ) / Real.sqrt (253 / 250)) ^ 2 ≤ 1 ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq
  have hg_rpow_le : localDualNorm f x (gradient f x) ^ ((4 - 2 : ℝ) / (4 - 1)) ≤ 1 :=
    Real.rpow_le_one hg_pos.le hg_le_one (by norm_num)
  have hcube : (1 / (9 * (3 / 125 : ℝ))) ^ (1 / (4 - 1 : ℝ)) = 5 / 3 := by
    rw [show 1 / (9 * (3 / 125 : ℝ)) = (5 / 3 : ℝ) ^ (3 : ℝ) by norm_num,
      show 1 / (4 - 1 : ℝ) = 1 / 3 by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hu_sq : localDualNorm f x (gradient f x_next) ^ 2 =
      φ' (2 / 253) ^ 2 / (253 / 250) := by
    rw [hux_val, div_pow, sq_abs, Real.sq_sqrt (by norm_num)]
  have hdec_eq : f x - f x_next = φ 1 - φ (2 / 253) := by
    dsimp [f, x, x_next]
    rw [gnCeProj_e0, map_smul, gnCeProj_e0, smul_eq_mul, mul_one]
  have hstrict : φ 1 - φ (2 / 253) <
      ((1 / (2 * (1 / 125 : ℝ) ^ 2)) * (5 / 3 : ℝ)) * (φ' (2 / 253) ^ 2 / (253 / 250)) := by
    dsimp [φ, φ']
    norm_num
  have hge_rhs :
      ((1 / (2 * (1 / 125 : ℝ) ^ 2)) * (5 / 3 : ℝ)) * (φ' (2 / 253) ^ 2 / (253 / 250)) ≤
        ((1 / (2 * (1 / 125 : ℝ) ^ 2)) * (1 / (9 * (3 / 125 : ℝ))) ^ (1 / (4 - 1 : ℝ))) *
          (localDualNorm f x (gradient f x_next) ^ 2 /
            localDualNorm f x (gradient f x) ^ ((4 - 2 : ℝ) / (4 - 1))) := by
    rw [hcube, ← hu_sq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hg_pos _)]
    exact mul_le_of_le_one_right (sq_nonneg _) hg_rpow_le
  refine ⟨f, x, x_next, 4, 3 / 125, 1 / 125, hf_q, by norm_num, by norm_num, by norm_num,
    hstep, hgrad_le, ?_⟩
  rw [hdec_eq]
  exact hstrict.trans_le hge_rhs

end GreedyDecreaseCounterexample

end Papers.arxiv_2405_18926

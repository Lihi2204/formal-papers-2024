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

public import Papers.arxiv_2405_18926.ThirdOrderOptamiTaylor

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Third-Order OPTAMI Regularized Step Existence and Sequences

Re-exports `ThirdOrderOptamiTaylor`, and proves minimizer existence and step/sequence predicates
for third-order OPTAMI (`p = 3`) on `EuclideanSpace ℝ (Fin d)`
(`UN.tex`, `arXiv:2405.18926v2`).

## Main declarations

- `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.exists_isMinOn_regThirdOrderModel`,
  `Papers.arxiv_2405_18926.IsThirdOrderOptamiStep`,
  `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.exists_isThirdOrderOptamiStep`,
  `Papers.arxiv_2405_18926.IsThirdOrderOptamiSeq`.
-/

public section

namespace Papers.arxiv_2405_18926

open Optimization Set Filter
open scoped ContDiff Gradient InnerProductSpace Topology

section ThirdOrderOptamiModel

variable {d : ℕ}

private lemma exists_pos_mul_norm_le_localNorm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin d), c * ‖v‖ ≤ localNorm f x v := by
  by_cases hd : d = 0
  · subst hd; exact ⟨1, zero_lt_one, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ localNorm f x v) := by
      simp only [localNorm_def, opNormCLM_def]
      exact Real.continuous_sqrt.comp ((gradHessian f x).continuous.inner continuous_id)
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
        ⟨e₀, by simp [e₀]⟩ hcont.continuousOn
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      have hn := mem_sphere_zero_iff_norm.mp hv₀_mem; rw [h0, norm_zero] at hn; norm_num at hn
    refine ⟨localNorm f x v₀, (hf.localNorm_pos_iff x).mpr hv₀_ne, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu_mem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      have hle : localNorm f x v₀ ≤ localNorm f x (‖v‖⁻¹ • v) := hv₀_min hu_mem
      rw [localNorm_smul, abs_of_pos (inv_pos.mpr hv_pos)] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hv_pos.le
      rwa [mul_comm (‖v‖⁻¹), mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one] at hmul

/-- Existence of a global minimizer for `regThirdOrderModel f σ ν x` when
`M_q / ((1 + ν) * (2 + ν)) < σ` and `f` attains a global minimum at `x_star`. -/
theorem IsLocalThirdDerivHolder.exists_isMinOn_regThirdOrderModel
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q σ : ℝ}
    (hf : IsLocalThirdDerivHolder f ν M_q) (hσ : M_q / ((1 + ν) * (2 + ν)) < σ)
    {x_star : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn f Set.univ x_star)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ x_next : EuclideanSpace ℝ (Fin d), IsMinOn (regThirdOrderModel f σ ν x) Set.univ x_next := by
  have h3ν : 0 < 3 + ν := by linarith [hf.nu_nonneg]
  let ε := (σ - M_q / ((1 + ν) * (2 + ν))) / (3 + ν)
  have hε : 0 < ε := div_pos (sub_pos.mpr hσ) h3ν
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_le_localNorm hf.hasPosDefHessian x
  let R := ((max 0 (f x - f x_star) + 1) / ε) ^ (1 / (3 + ν)) / c
  have hnum_pos : 0 < max 0 (f x - f x_star) + 1 := by
    linarith [le_max_left (0 : ℝ) (f x - f x_star)]
  have hR_pos : 0 < R := div_pos (Real.rpow_pos_of_pos (div_pos hnum_pos hε) _) hc_pos
  have hc_diff : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x) :=
    continuous_id.sub continuous_const
  have hc_norm : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ localNorm f x (y - x)) := by
    simp only [localNorm_def, opNormCLM_def]
    exact Real.continuous_sqrt.comp (((gradHessian f x).continuous.comp hc_diff).inner hc_diff)
  have hcont_M : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ regThirdOrderModel f σ ν x y) := by
    have hc3 : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
        thirdDerivVec f x (y - x) (y - x)) := by
      simp only [thirdDerivVec_def]
      exact ((fderiv ℝ (gradHessian f) x).continuous.comp hc_diff).clm_apply hc_diff
    have ht3 : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ localThirdOrderTaylor f x y) := by
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ localThirdOrderTaylor f x y) = fun y ↦
          (f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2 : ℝ) * localNorm f x (y - x) ^ 2) +
            (1 / 6 : ℝ) * ⟪thirdDerivVec f x (y - x) (y - x), y - x⟫_ℝ := by
        funext y; rw [localThirdOrderTaylor_def, secondOrderTaylor_def]
      rw [heq]
      exact (((continuous_const.add (continuous_const.inner hc_diff)).add
        (continuous_const.mul (hc_norm.pow 2))).add (continuous_const.mul (hc3.inner hc_diff)))
    have heqM : (fun y : EuclideanSpace ℝ (Fin d) ↦ regThirdOrderModel f σ ν x y) = fun y ↦
        localThirdOrderTaylor f x y + (σ / (3 + ν)) * localNorm f x (y - x) ^ (3 + ν) := by
      funext y; rw [regThirdOrderModel_def]
    rw [heqM]
    exact ht3.add (continuous_const.mul ((Real.continuous_rpow_const h3ν.le).comp hc_norm))
  obtain ⟨x_next, _, hx_min⟩ := (isCompact_closedBall x R).exists_isMinOn
    ⟨x, Metric.mem_closedBall_self hR_pos.le⟩ hcont_M.continuousOn
  refine ⟨x_next, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall x R
  · exact hx_min hy
  · have hy_dist : R < ‖y - x‖ := by rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
    have hMx : regThirdOrderModel f σ ν x x_next ≤ f x := by
      simpa using hx_min (Metric.mem_closedBall_self hR_pos.le)
    have hrem := (abs_le.mp (hf.abs_sub_localThirdOrderTaylor_le x y)).2
    have hfstar : f x_star ≤ f y := hmin (mem_univ y)
    have heps : ε * localNorm f x (y - x) ^ (3 + ν) =
        (σ / (3 + ν)) * localNorm f x (y - x) ^ (3 + ν) -
          (M_q / ((1 + ν) * (2 + ν) * (3 + ν))) * localNorm f x (y - x) ^ (3 + ν) := by
      dsimp [ε]; rw [sub_div, div_div, sub_mul]
    have hlb1 : f x_star + ε * localNorm f x (y - x) ^ (3 + ν) ≤
        regThirdOrderModel f σ ν x y := by rw [regThirdOrderModel_def, heps]; linarith
    have hcR_eq : (c * R) ^ (3 + ν) = (max 0 (f x - f x_star) + 1) / ε := by
      dsimp [R]
      rw [mul_div_cancel₀ _ hc_pos.ne', ← Real.rpow_mul (div_pos hnum_pos hε).le,
        one_div_mul_cancel h3ν.ne', Real.rpow_one]
    have hpow_lt : (c * R) ^ (3 + ν) < localNorm f x (y - x) ^ (3 + ν) :=
      Real.rpow_lt_rpow (mul_pos hc_pos hR_pos).le
        ((mul_lt_mul_of_pos_left hy_dist hc_pos).trans_le (hc_le (y - x))) h3ν
    have hfx_lt : f x < f x_star + ε * localNorm f x (y - x) ^ (3 + ν) := by
      have hmul := mul_lt_mul_of_pos_left hpow_lt hε
      rw [hcR_eq, mul_div_cancel₀ _ hε.ne'] at hmul
      linarith [le_max_right (0 : ℝ) (f x - f x_star)]
    exact hMx.trans (hfx_lt.le.trans hlb1)

/-- Optimality predicate for a third-order OPTAMI step (`p = 3`). -/
def IsThirdOrderOptamiStep (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ ν : ℝ)
    (x x_next : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsMinOn (regThirdOrderModel f σ ν x) Set.univ x_next

lemma isThirdOrderOptamiStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ ν : ℝ)
    (x x_next : EuclideanSpace ℝ (Fin d)) :
    IsThirdOrderOptamiStep f σ ν x x_next =
      IsMinOn (regThirdOrderModel f σ ν x) Set.univ x_next := by
  unfold IsThirdOrderOptamiStep; rfl

@[simp, grind =]
lemma isThirdOrderOptamiStep_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {σ ν : ℝ}
    {x x_next : EuclideanSpace ℝ (Fin d)} :
    IsThirdOrderOptamiStep f σ ν x x_next ↔
      IsMinOn (regThirdOrderModel f σ ν x) Set.univ x_next := by
  rw [isThirdOrderOptamiStep_def]

/-- Existence of a third-order OPTAMI step when `M_q / ((1 + ν) * (2 + ν)) < σ` and `f` has a
global minimizer `x_star`. -/
theorem IsLocalThirdDerivHolder.exists_isThirdOrderOptamiStep
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q σ : ℝ}
    (hf : IsLocalThirdDerivHolder f ν M_q) (hσ : M_q / ((1 + ν) * (2 + ν)) < σ)
    {x_star : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn f Set.univ x_star)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ x_next : EuclideanSpace ℝ (Fin d), IsThirdOrderOptamiStep f σ ν x x_next :=
  hf.exists_isMinOn_regThirdOrderModel hσ hmin x

/-- Predicate characterizing an iterate sequence generated by third-order OPTAMI steps
(`p = 3`). -/
def IsThirdOrderOptamiSeq (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ ν : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : ℕ, IsThirdOrderOptamiStep f σ ν (x k) (x (k + 1))

lemma isThirdOrderOptamiSeq_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ ν : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsThirdOrderOptamiSeq f σ ν x = ∀ k : ℕ, IsThirdOrderOptamiStep f σ ν (x k) (x (k + 1)) := by
  unfold IsThirdOrderOptamiSeq; rfl

@[grind =]
lemma isThirdOrderOptamiSeq_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {σ ν : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsThirdOrderOptamiSeq f σ ν x ↔ ∀ k : ℕ, IsThirdOrderOptamiStep f σ ν (x k) (x (k + 1)) := by
  rw [isThirdOrderOptamiSeq_def]

end ThirdOrderOptamiModel

end Papers.arxiv_2405_18926

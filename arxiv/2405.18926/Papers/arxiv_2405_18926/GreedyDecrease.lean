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

public import Papers.arxiv_2405_18926.GreedyDecreaseBase

import Papers.arxiv_2405_18926.GreedyLowerBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Greedy Newton Threshold Contraction and Small-`c_bar` Decrease Bounds

Re-exports `GreedyDecreaseBase`, and establishes the sharp threshold analysis (`θ ≥ 9 / 5` for
`p = 2` and `θ ≥ 59 / 50` for `p = 3`) giving one-step decrease for all `0 < c_bar` above
threshold and local dual-norm contraction below threshold on `EuclideanSpace ℝ (Fin d)`
(`UN.tex`, `arXiv:2405.18926v2`).

## Main declarations

- `Papers.arxiv_2405_18926.IsGreedyNewtonStep.p2_decrease_ge_of_theta_ge`,
  `Papers.arxiv_2405_18926.IsGreedyNewtonStep.p2_dualNorm_contraction_of_theta_lt`,
  `Papers.arxiv_2405_18926.IsGreedyNewtonStep.p3_decrease_ge_of_theta_ge`,
  `Papers.arxiv_2405_18926.IsGreedyNewtonStep.p3_dualNorm_contraction_of_theta_lt`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v2`):
  - Section 5 (`\label{eq:greedy_linesearch}`, lines 576–592).

## Formalization notes

- For `0 < c_bar < 3 / 5`, the unconditional single-step decrease bound
  `IsGreedyNewtonStep.decrease_ge` genuinely fails (`GreedyLinesearch.lean`:
  `exists_counterexample_greedy_decrease_small_c_bar`), so `decrease_ge` and
  `IsGreedyNewtonSeq.hasOneStepDecrease` retain `3 / 5 ≤ c_bar`. Above the dimensionless threshold
  (`9 / 5` for `p = 2` and `59 / 50` for `p = 3`), the one-step decrease holds for all `0 < c_bar`,
  while below the threshold the dual gradient norm contracts by `20 / 33` and stays below threshold.
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

section GreedyDecrease

variable {d : ℕ}

private lemma mul_localDualNorm_sq_le_of_localNorm_sq_le_local {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x y : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 < c)
    (hH : ∀ v, c * localNorm f x v ^ 2 ≤ localNorm f y v ^ 2)
    (g : EuclideanSpace ℝ (Fin d)) :
    c * localDualNorm f y g ^ 2 ≤ localDualNorm f x g ^ 2 := by
  by_cases hg : g = 0
  · simp [hg]
  · let v := invCLM (gradHessian f y) g
    have hvy : localNorm f y v = localDualNorm f y g := by
      rw [localNorm_def, localDualNorm_def]
      exact (hf.isPosDefCLM y).opNormCLM_invCLM g
    have hpos : 0 < localDualNorm f y g ^ 2 :=
      sq_pos_of_pos ((hf.localDualNorm_pos_iff y).mpr hg)
    have hcs : localDualNorm f y g ^ 2 ≤ localDualNorm f x g * localNorm f x v := by
      rw [hf.localDualNorm_sq y g]
      exact hf.inner_le_localDualNorm_mul_localNorm x g v
    have hsq : (localDualNorm f y g ^ 2) ^ 2 ≤ localDualNorm f x g ^ 2 * localNorm f x v ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (sq_nonneg _) hcs 2
    have hchain : c * (localDualNorm f y g ^ 2) ^ 2 ≤
        localDualNorm f x g ^ 2 * localDualNorm f y g ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq hc.le).trans <| by
        rw [← hvy]
        simpa [mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left (hH v) (sq_nonneg _)
    nlinarith

/-- Single-step Greedy Newton decrease bound at `p = 2` (`IsLocalHessianHolder f ν M_q`) for every
`0 < c_bar` whenever the dimensionless parameter
`θ = (9 * M_q) ^ (1 / (1 + ν)) * ‖∇f(x)‖_x^{* ν / (1 + ν)}` satisfies `9 / 5 ≤ θ`. -/
theorem IsGreedyNewtonStep.p2_decrease_ge_of_theta_ge
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x x_next : EuclideanSpace ℝ (Fin d)}
    (hstep : IsGreedyNewtonStep f x x_next)
    {ν M_q c_bar : ℝ} (hf2 : IsLocalHessianHolder f ν M_q) (hM : 0 < M_q) (hc : 0 < c_bar)
    (hg : 0 < localDualNorm f x (gradient f x))
    (hgrad : localDualNorm f x (gradient f x_next) ≤ c_bar * localDualNorm f x (gradient f x))
    (hθ : 9 / 5 ≤ (9 * M_q) ^ (1 / (1 + ν)) *
      localDualNorm f x (gradient f x) ^ (ν / (1 + ν))) :
    ((1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (1 + ν))) *
        (localDualNorm f x (gradient f x_next) ^ 2 /
          localDualNorm f x (gradient f x) ^ (ν / (1 + ν))) ≤
      f x - f x_next := by
  let g := localDualNorm f x (gradient f x)
  let u := localDualNorm f x (gradient f x_next)
  let θ := (9 * M_q) ^ (1 / (1 + ν)) * g ^ (ν / (1 + ν))
  have h1ν : 0 < 1 + ν := by linarith [hf2.nu_nonneg]
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hlhs_eq :
      ((1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (1 + ν))) * (u ^ 2 / g ^ (ν / (1 + ν))) =
        ((u / (c_bar * g)) ^ 2 / (2 * θ)) * g ^ 2 := by
    have hinv : (1 / (9 * M_q)) ^ (1 / (1 + ν)) = ((9 * M_q) ^ (1 / (1 + ν)))⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity)]
    have hgp : 0 < g ^ (ν / (1 + ν)) := Real.rpow_pos_of_pos hg _
    have hg_pos : 0 < g := hg
    rw [hinv]
    dsimp only [θ]
    field_simp
  have hratio_le : (u / (c_bar * g)) ^ 2 ≤ 1 := by
    have hle : u / (c_bar * g) ≤ 1 := (div_le_one (mul_pos hc hg)).mpr hgrad
    have hnn : 0 ≤ u / (c_bar * g) := div_nonneg (localDualNorm_nonneg _ _ _) (by positivity)
    nlinarith only [hle, hnn]
  have hlhs_le : ((u / (c_bar * g)) ^ 2 / (2 * θ)) * g ^ 2 ≤ g ^ 2 / (2 * θ) := by
    calc ((u / (c_bar * g)) ^ 2 / (2 * θ)) * g ^ 2
        ≤ (1 / (2 * θ)) * g ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hratio_le (by positivity))
            (sq_nonneg g)
      _ = g ^ 2 / (2 * θ) := by ring
  rw [hlhs_eq]
  refine hlhs_le.trans ?_
  obtain ⟨-, hdec_rn, hdec_21⟩ := p2_greedy_bounds hf2 hM hstep hg
  rcases le_or_gt (21 / 10 : ℝ) θ with h21 | h21
  · exact hdec_21 h21
  · have hge : 1 / (2 * θ) ≤ (9 + 17 * θ) / (18 * (1 + θ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hθ]
    calc g ^ 2 / (2 * θ) = (1 / (2 * θ)) * g ^ 2 := by ring
      _ ≤ ((9 + 17 * θ) / (18 * (1 + θ) ^ 2)) * g ^ 2 :=
          mul_le_mul_of_nonneg_right hge (sq_nonneg g)
      _ ≤ f x - f x_next := hdec_rn

/-- At `p = 2` (`IsLocalHessianHolder f ν M_q`), whenever
`θ = (9 * M_q) ^ (1 / (1 + ν)) * ‖∇f(x)‖_x^{* ν / (1 + ν)} < 9 / 5`, a Greedy Newton step
contracts the local dual gradient norm by `20 / 33` and keeps `θ < 9 / 5` at `x_next`. -/
theorem IsGreedyNewtonStep.p2_dualNorm_contraction_of_theta_lt
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x x_next : EuclideanSpace ℝ (Fin d)}
    (hstep : IsGreedyNewtonStep f x x_next)
    {ν M_q : ℝ} (hf2 : IsLocalHessianHolder f ν M_q) (hM : 0 < M_q)
    (hg : 0 < localDualNorm f x (gradient f x))
    (hθ : (9 * M_q) ^ (1 / (1 + ν)) * localDualNorm f x (gradient f x) ^ (ν / (1 + ν)) < 9 / 5) :
    localDualNorm f x_next (gradient f x_next) ≤
        (20 / 33 : ℝ) * localDualNorm f x (gradient f x) ∧
      ¬ 9 / 5 ≤ (9 * M_q) ^ (1 / (1 + ν)) *
        localDualNorm f x_next (gradient f x_next) ^ (ν / (1 + ν)) := by
  let g := localDualNorm f x (gradient f x)
  let u := localDualNorm f x (gradient f x_next)
  let θ := (9 * M_q) ^ (1 / (1 + ν)) * g ^ (ν / (1 + ν))
  have h1ν : 0 < 1 + ν := by linarith [hf2.nu_nonneg]
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_pow : θ ^ (1 + ν) = 9 * M_q * g ^ ν := by
    dsimp [θ]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hg.le, one_div_mul_cancel h1ν.ne', div_mul_cancel₀ _ h1ν.ne', Real.rpow_one]
  have hθ_pow_le : θ ^ (1 + ν) ≤ 81 / 25 := by
    rcases le_or_gt θ 1 with h1 | h1
    · calc θ ^ (1 + ν) ≤ θ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hθ_pos h1 (by linarith [hf2.nu_nonneg])
        _ = θ := Real.rpow_one θ
        _ ≤ 81 / 25 := by linarith
    · calc θ ^ (1 + ν) ≤ θ ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1.le (by linarith [hf2.nu_le_one])
        _ = θ ^ 2 := Real.rpow_two θ
        _ ≤ (9 / 5 : ℝ) ^ 2 := by nlinarith only [hθ, hθ_pos]
        _ = 81 / 25 := by norm_num
  have hu_le : u ≤ (9 / 25 : ℝ) * g := by
    obtain ⟨hu, -, -⟩ := p2_greedy_bounds hf2 hM hstep hg
    calc u ≤ (θ ^ (1 + ν) / 9) * g := hu
      _ ≤ ((81 / 25 : ℝ) / 9) * g :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hθ_pow_le (by norm_num)) hg.le
      _ = (9 / 25 : ℝ) * g := by ring
  obtain ⟨α, hα, hx_eq⟩ := mem_newtonSegment_iff.mp (isGreedyNewtonStep_iff.mp hstep).1
  have hstep_norm : localNorm f x (x - x_next) ≤ g := by
    rw [← hx_eq, sub_sub_cancel, localNorm_smul, abs_of_nonneg hα.1,
      hf2.hasPosDefHessian.localNorm_newtonDir]
    nlinarith only [hα.2, hg]
  have hH : ∀ v, (16 / 25 : ℝ) * localNorm f x v ^ 2 ≤ localNorm f x_next v ^ 2 := by
    intro v
    have hdiff : localNorm f x v ^ 2 - localNorm f x_next v ^ 2 =
        ⟪gradHessian f x v - gradHessian f x_next v, v⟫_ℝ := by
      rw [hf2.hasPosDefHessian.localNorm_sq x v, hf2.hasPosDefHessian.localNorm_sq x_next v,
        inner_sub_left]
    have hcs : |⟪gradHessian f x v - gradHessian f x_next v, v⟫_ℝ| ≤
        localDualNorm f x (gradHessian f x v - gradHessian f x_next v) * localNorm f x v :=
      hf2.hasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm x _ v
    have hhold := hf2.localDualNorm_sub_le x x_next v
    have hrpow : localNorm f x (x - x_next) ^ ν ≤ g ^ ν :=
      Real.rpow_le_rpow (localNorm_nonneg _ _ _) hstep_norm hf2.nu_nonneg
    have hle :
        localNorm f x v ^ 2 - localNorm f x_next v ^ 2 ≤ (9 / 25 : ℝ) * localNorm f x v ^ 2 :=
      calc localNorm f x v ^ 2 - localNorm f x_next v ^ 2
          ≤ |⟪gradHessian f x v - gradHessian f x_next v, v⟫_ℝ| := by
            rw [← hdiff]; exact le_abs_self _
        _ ≤ (M_q * localNorm f x (x - x_next) ^ ν * localNorm f x v) * localNorm f x v :=
            hcs.trans (mul_le_mul_of_nonneg_right hhold (localNorm_nonneg _ _ _))
        _ ≤ (M_q * g ^ ν * localNorm f x v) * localNorm f x v := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrpow hf2.nonneg) (localNorm_nonneg _ _ _))
              (localNorm_nonneg _ _ _)
        _ = (θ ^ (1 + ν) / 9) * localNorm f x v ^ 2 := by rw [hθ_pow]; ring
        _ ≤ (9 / 25 : ℝ) * localNorm f x v ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  have hdual := mul_localDualNorm_sq_le_of_localNorm_sq_le_local hf2.hasPosDefHessian
    (by norm_num : (0 : ℝ) < 16 / 25) hH (gradient f x_next)
  have hsq : ((4 / 5 : ℝ) * localDualNorm f x_next (gradient f x_next)) ^ 2 ≤
      ((9 / 25 : ℝ) * g) ^ 2 := by
    have hu_sq : u ^ 2 ≤ ((9 / 25 : ℝ) * g) ^ 2 :=
      pow_le_pow_left₀ (localDualNorm_nonneg _ _ _) hu_le 2
    nlinarith only [hdual, hu_sq]
  have h45 : (4 / 5 : ℝ) * localDualNorm f x_next (gradient f x_next) ≤ (9 / 25 : ℝ) * g :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hg_next : localDualNorm f x_next (gradient f x_next) ≤ (20 / 33 : ℝ) * g := by
    linarith only [h45, hg]
  refine ⟨hg_next, ?_⟩
  have hle_g : localDualNorm f x_next (gradient f x_next) ≤ g := by linarith only [hg_next, hg]
  have hpow : localDualNorm f x_next (gradient f x_next) ^ (ν / (1 + ν)) ≤ g ^ (ν / (1 + ν)) :=
    Real.rpow_le_rpow (localDualNorm_nonneg _ _ _) hle_g (div_nonneg hf2.nu_nonneg h1ν.le)
  have hθ_next : (9 * M_q) ^ (1 / (1 + ν)) *
      localDualNorm f x_next (gradient f x_next) ^ (ν / (1 + ν)) ≤ θ :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith

private lemma convexOn_linear_add_mul_log (a : ℝ) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ a * t + t * Real.log t) := by
  have hd : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun u : ℝ ↦ a * u + u * Real.log u) (a + Real.log t + 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ ↦ a * u) a t := by
      simpa using (hasDerivAt_const t a).fun_mul (hasDerivAt_id' t)
    have h2 : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (Real.log t + 1) t := by
      have hm := (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_log ht.ne')
      refine hm.congr_deriv ?_
      rw [one_mul, mul_inv_cancel₀ ht.ne', add_comm]
    exact (h1.fun_add h2).congr_deriv (by ring)
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0) ?_ ?_ ?_
  · refine (continuous_const.mul continuous_id).continuousOn.add ?_
    exact continuousOn_id.mul (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (mem_Ioi.mp ht))
  · rw [interior_Ioi]
    intro t ht
    exact (hd t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    linarith [Real.strictMonoOn_log.monotoneOn hx hy hxy]

private lemma p3_c3_mul_one_add_le {θ ν hi sb : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hθ0 : 0 < θ) (hθ_hi : θ ≤ hi) (hsb0 : 0 ≤ sb) (hsb : hi ^ 3 ≤ sb ^ 2) :
    (1 + ν) * (θ ^ (2 + ν) / (9 * (1 + ν))) ^ (1 / (1 + ν)) ≤
      (1 - ν) * (hi ^ 2 / 9) + ν * (2 * sb * (500 / 2121)) := by
  have h1ν : 0 < 1 + ν := by linarith
  let u : ℝ := 1 / (1 + ν)
  let w₀ : ℝ := (1 - ν) / (1 + ν)
  let w₁ : ℝ := (2 * ν) / (1 + ν)
  have hu_pos : 0 < u := div_pos one_pos h1ν
  have hw₀ : 0 ≤ w₀ := div_nonneg (sub_nonneg.mpr hν1) h1ν.le
  have hw₁ : 0 ≤ w₁ := div_nonneg (mul_nonneg zero_le_two hν0) h1ν.le
  have hw_sum : w₀ + w₁ = 1 := by dsimp [w₀, w₁]; field_simp [h1ν.ne']; ring
  have hw_pt : w₀ * (1 : ℝ) + w₁ * (1 / 2 : ℝ) = u := by
    dsimp [w₀, w₁, u]; field_simp [h1ν.ne']; ring
  let ψ : ℝ → ℝ := fun t ↦ Real.log (θ / 9) * t + t * Real.log t
  have hψ := (convexOn_linear_add_mul_log (Real.log (θ / 9))).2
    (mem_Ioi.mpr one_pos) (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 2)) hw₀ hw₁ hw_sum
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hw_pt] at hψ
  have hexp_ψ : Real.exp (ψ u) ≤ w₀ * Real.exp (ψ 1) + w₁ * Real.exp (ψ (1 / 2)) :=
    (Real.exp_le_exp.mpr hψ).trans (by
      simpa only [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) hw₀ hw₁ hw_sum)
  have hψ_u : Real.exp (ψ u) = (u * θ / 9) ^ u := by
    have heq : ψ u = Real.log (u * θ / 9) * u := by
      dsimp [ψ]
      rw [show u * θ / 9 = (θ / 9) * u by ring, Real.log_mul (by positivity) hu_pos.ne']
      ring
    rw [heq, ← Real.rpow_def_of_pos (by positivity)]
  have hψ_1 : Real.exp (ψ 1) = θ / 9 := by
    dsimp [ψ]
    rw [mul_one, Real.log_one, mul_zero, add_zero, Real.exp_log (by positivity)]
  have hψ_half : Real.exp (ψ (1 / 2)) = Real.sqrt (θ / 18) := by
    have heq : ψ (1 / 2) = Real.log (θ / 18) * (1 / 2 : ℝ) := by
      dsimp [ψ]
      rw [show θ / 18 = (θ / 9) * (1 / 2 : ℝ) by ring,
        Real.log_mul (by positivity) (by norm_num)]
      ring
    rw [heq, ← Real.rpow_def_of_pos (by positivity), ← Real.sqrt_eq_rpow]
  have hc3_eq : (θ ^ (2 + ν) / (9 * (1 + ν))) ^ (1 / (1 + ν)) = θ * Real.exp (ψ u) := by
    rw [hψ_u]
    have hsplit : θ ^ (2 + ν) / (9 * (1 + ν)) = θ ^ (1 + ν) * (u * θ / 9) := by
      dsimp [u]
      rw [show (2 + ν : ℝ) = (1 + ν) + 1 by ring, Real.rpow_add hθ0 (1 + ν) 1, Real.rpow_one]
      field_simp [h1ν.ne']
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hθ0.le,
      mul_one_div_cancel h1ν.ne', Real.rpow_one]
  have hmul : (1 + ν) * (θ ^ (2 + ν) / (9 * (1 + ν))) ^ (1 / (1 + ν)) ≤
      (1 - ν) * (θ ^ 2 / 9) + ν * (2 * (θ * Real.sqrt (θ / 18))) := by
    rw [hc3_eq]
    have h1 := mul_le_mul_of_nonneg_left hexp_ψ (mul_pos h1ν hθ0).le
    rw [hψ_1, hψ_half] at h1
    have hrhs : (1 + ν) * θ * (w₀ * (θ / 9) + w₁ * Real.sqrt (θ / 18)) =
        (1 - ν) * (θ ^ 2 / 9) + ν * (2 * (θ * Real.sqrt (θ / 18))) := by
      dsimp [w₀, w₁]
      field_simp [h1ν.ne']
    nlinarith only [h1, hrhs]
  have hsqrt_le : θ * Real.sqrt (θ / 18) ≤ sb * (500 / 2121) := by
    have hsq : (θ * Real.sqrt (θ / 18)) ^ 2 ≤ (sb * (500 / 2121)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), show θ ^ 2 * (θ / 18) = θ ^ 3 / 18 by ring]
      have hθ3 : θ ^ 3 ≤ hi ^ 3 := pow_le_pow_left₀ hθ0.le hθ_hi 3
      calc θ ^ 3 / 18 ≤ sb ^ 2 / 18 := div_le_div_of_nonneg_right (hθ3.trans hsb) (by norm_num)
        _ ≤ sb ^ 2 * (500 / 2121 : ℝ) ^ 2 := by nlinarith only [sq_nonneg sb]
        _ = (sb * (500 / 2121)) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hθ2 : θ ^ 2 / 9 ≤ hi ^ 2 / 9 := by nlinarith only [hθ0, hθ_hi]
  nlinarith only [hmul, hsqrt_le, hθ2, hν0, sub_nonneg.mpr hν1]

private lemma three_halves_rpow_le {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    (3 / 2 : ℝ) ^ ν ≤ (2 + ν) / 2 := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hν1) hν0
    zero_le_one (by norm_num : (0 : ℝ) ≤ 3 / 2) (by ring : (1 - ν) + ν = 1)
  rw [Real.one_rpow, one_mul] at h
  linarith

private lemma rpow_le_linear_one {x ν : ℝ} (hx : 0 ≤ x) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    x ^ ν ≤ (1 - ν) + ν * x := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hν1) hν0
    zero_le_one hx (by ring : (1 - ν) + ν = 1)
  rw [Real.one_rpow, one_mul, mul_one] at h
  exact h

private lemma p3_dec_interval_step {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν M_q : ℝ}
    (hf3 : IsLocalThirdDerivHolder f ν M_q) (hM : 0 < M_q)
    {x x_next : EuclideanSpace ℝ (Fin d)} (hstep : IsGreedyNewtonStep f x x_next)
    (hg : 0 < localDualNorm f x (gradient f x)) (lo hi sb : ℝ)
    (hlo : 0 < lo)
    (hθ_lo : lo ≤ (9 * M_q) ^ (1 / (2 + ν)) *
      localDualNorm f x (gradient f x) ^ ((1 + ν) / (2 + ν)))
    (hθ_hi : (9 * M_q) ^ (1 / (2 + ν)) *
      localDualNorm f x (gradient f x) ^ ((1 + ν) / (2 + ν)) ≤ hi)
    (hsb0 : 0 ≤ sb) (hsb : hi ^ 3 ≤ sb ^ 2)
    (hP0 : 1 / (2 * lo) ≤ 12 / 25 - (64 / 375) * (hi ^ 2 / 9 + hi ^ 2 / 18))
    (hP1 : 1 / lo ≤ 24 / 25 - (64 / 375) * (2 * sb * (500 / 2121) + 4 * hi ^ 3 / 135)) :
    localDualNorm f x (gradient f x) ^ 2 /
        (2 * ((9 * M_q) ^ (1 / (2 + ν)) *
          localDualNorm f x (gradient f x) ^ ((1 + ν) / (2 + ν)))) ≤
      f x - f x_next := by
  let g := localDualNorm f x (gradient f x)
  let θ := (9 * M_q) ^ (1 / (2 + ν)) * g ^ ((1 + ν) / (2 + ν))
  have hθ0 : 0 < θ := lt_of_lt_of_le hlo hθ_lo
  have hhi0 : 0 ≤ hi := le_trans hlo.le (hθ_lo.trans hθ_hi)
  have h1ν : 0 < 1 + ν := by linarith [hf3.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf3.nu_nonneg]
  obtain ⟨-, -, hc₃_eq, hc₄_eq, -, -, -⟩ := p3_c3_c4_bounds hf3 hM hg
  set c₃ := (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g
  set c₄ := (M_q / ((1 + ν) * (2 + ν))) * g ^ (1 + ν)
  have hc3_lin : (1 + ν) * c₃ ≤ (1 - ν) * (hi ^ 2 / 9) + ν * (2 * sb * (500 / 2121)) := by
    rw [hc₃_eq]
    exact p3_c3_mul_one_add_le hf3.nu_nonneg hf3.nu_le_one hθ0 hθ_hi hsb0 hsb
  have hc4_lin : (1 + ν) * c₄ * (4 / 5 : ℝ) ^ ν ≤
      (1 - ν) * (hi ^ 2 / 18) + ν * (4 * hi ^ 3 / 135) := by
    rw [hc₄_eq]
    have h32 := three_halves_rpow_le hf3.nu_nonneg hf3.nu_le_one
    have hpow : θ ^ (2 + ν) = θ ^ 2 * θ ^ ν := by
      rw [Real.rpow_add hθ0 2 ν, Real.rpow_two]
    have h815 : ((8 / 15 : ℝ) * θ) ^ ν ≤ (1 - ν) + ν * ((8 / 15 : ℝ) * hi) := by
      calc ((8 / 15 : ℝ) * θ) ^ ν
          ≤ ((8 / 15 : ℝ) * hi) ^ ν :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) hf3.nu_nonneg
        _ ≤ (1 - ν) + ν * ((8 / 15 : ℝ) * hi) :=
            rpow_le_linear_one (by positivity) hf3.nu_nonneg hf3.nu_le_one
    have hdiv_le : θ ^ ν * (4 / 5 : ℝ) ^ ν / (2 + ν) ≤ ((8 / 15 : ℝ) * θ) ^ ν / 2 := by
      have hden : 2 * (3 / 2 : ℝ) ^ ν ≤ 2 + ν := by linarith
      have hnum : θ ^ ν * (4 / 5 : ℝ) ^ ν = ((8 / 15 : ℝ) * θ) ^ ν * (3 / 2 : ℝ) ^ ν := by
        rw [← Real.mul_rpow hθ0.le (by norm_num),
          ← Real.mul_rpow (by positivity) (by norm_num)]
        congr 1; ring
      rw [hnum, div_le_div_iff₀ h2ν zero_lt_two]
      nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ (8 / 15 : ℝ) * θ) ν]
    have hθ2 : θ ^ 2 / 18 ≤ hi ^ 2 / 18 := by nlinarith only [hθ0, hθ_hi]
    have hprod_eq : (1 + ν) * (θ ^ (2 + ν) / (9 * (1 + ν) * (2 + ν))) * (4 / 5 : ℝ) ^ ν =
        (θ ^ 2 / 9) * (θ ^ ν * (4 / 5 : ℝ) ^ ν / (2 + ν)) := by
      rw [hpow]; field_simp [h1ν.ne']
    rw [hprod_eq]
    calc (θ ^ 2 / 9) * (θ ^ ν * (4 / 5 : ℝ) ^ ν / (2 + ν))
        ≤ (θ ^ 2 / 9) * (((8 / 15 : ℝ) * θ) ^ ν / 2) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = (θ ^ 2 / 18) * ((8 / 15 : ℝ) * θ) ^ ν := by ring
      _ ≤ (hi ^ 2 / 18) * ((1 - ν) + ν * ((8 / 15 : ℝ) * hi)) :=
          mul_le_mul hθ2 h815 (Real.rpow_nonneg (by positivity) ν) (by positivity)
      _ = (1 - ν) * (hi ^ 2 / 18) + ν * (4 * hi ^ 3 / 135) := by ring
  have h1ν_cmp :
      (1 + ν) * (1 / (2 * θ)) ≤
        (1 + ν) * ((4 / 5 : ℝ) - (4 / 5 : ℝ) ^ 2 / 2 - (c₃ / 3) * (4 / 5 : ℝ) ^ 3 -
          (c₄ / 3) * (4 / 5 : ℝ) ^ (3 + ν)) := by
    have hlhs : (1 + ν) * (1 / (2 * θ)) ≤ (1 - ν) * (1 / (2 * lo)) + ν * (1 / lo) := by
      have hinv : 1 / (2 * θ) ≤ 1 / (2 * lo) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hid : (1 + ν) * (1 / (2 * lo)) = (1 - ν) * (1 / (2 * lo)) + ν * (1 / lo) := by ring
      calc (1 + ν) * (1 / (2 * θ)) ≤ (1 + ν) * (1 / (2 * lo)) :=
            mul_le_mul_of_nonneg_left hinv h1ν.le
        _ = (1 - ν) * (1 / (2 * lo)) + ν * (1 / lo) := hid
    have hrpow45 : (4 / 5 : ℝ) ^ (3 + ν) = (4 / 5 : ℝ) ^ 3 * (4 / 5 : ℝ) ^ ν := by
      rw [show (3 + ν : ℝ) = ((3 : ℕ) : ℝ) + ν by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 4 / 5) _ ν, Real.rpow_natCast]
    have hrhs_eq :
        (1 + ν) * ((4 / 5 : ℝ) - (4 / 5 : ℝ) ^ 2 / 2 - (c₃ / 3) * (4 / 5 : ℝ) ^ 3 -
            (c₄ / 3) * (4 / 5 : ℝ) ^ (3 + ν)) =
          (1 - ν) * (12 / 25) + ν * (24 / 25) -
            (64 / 375 : ℝ) * ((1 + ν) * c₃ + (1 + ν) * c₄ * (4 / 5 : ℝ) ^ ν) := by
      rw [hrpow45]; ring
    rw [hrhs_eq]
    nlinarith only [hlhs, hc3_lin, hc4_lin, hP0, hP1, hf3.nu_nonneg, sub_nonneg.mpr hf3.nu_le_one]
  have hcoeff :
      1 / (2 * θ) ≤ (4 / 5 : ℝ) - (4 / 5 : ℝ) ^ 2 / 2 - (c₃ / 3) * (4 / 5 : ℝ) ^ 3 -
        (c₄ / 3) * (4 / 5 : ℝ) ^ (3 + ν) :=
    le_of_mul_le_mul_left h1ν_cmp h1ν
  have hfa := p3_damped_decrease_ge hf3 hM hg (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num)
  have hmem : x - (4 / 5 : ℝ) • newtonDir f x ∈ newtonSegment f x :=
    mem_newtonSegment_iff.mpr ⟨4 / 5, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hopt : f x - f (x - (4 / 5 : ℝ) • newtonDir f x) ≤ f x - f x_next :=
    sub_le_sub_left ((isGreedyNewtonStep_iff.mp hstep).2 hmem) (f x)
  calc g ^ 2 / (2 * θ) = (1 / (2 * θ)) * g ^ 2 := by ring
    _ ≤ ((4 / 5 : ℝ) - (4 / 5 : ℝ) ^ 2 / 2 - (c₃ / 3) * (4 / 5 : ℝ) ^ 3 -
          (c₄ / 3) * (4 / 5 : ℝ) ^ (3 + ν)) * g ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg g)
    _ ≤ f x - f x_next := hfa.trans hopt

/-- Single-step Greedy Newton decrease bound at `p = 3` (`IsLocalThirdDerivHolder f ν M_q`) for
every `0 < c_bar` whenever the dimensionless parameter
`θ = (9 * M_q) ^ (1 / (2 + ν)) * ‖∇f(x)‖_x^{* (1 + ν) / (2 + ν)}` satisfies `59 / 50 ≤ θ`. -/
theorem IsGreedyNewtonStep.p3_decrease_ge_of_theta_ge
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x x_next : EuclideanSpace ℝ (Fin d)}
    (hstep : IsGreedyNewtonStep f x x_next)
    {ν M_q c_bar : ℝ} (hf3 : IsLocalThirdDerivHolder f ν M_q) (hM : 0 < M_q) (hc : 0 < c_bar)
    (hg : 0 < localDualNorm f x (gradient f x))
    (hgrad : localDualNorm f x (gradient f x_next) ≤ c_bar * localDualNorm f x (gradient f x))
    (hθ : 59 / 50 ≤ (9 * M_q) ^ (1 / (2 + ν)) *
      localDualNorm f x (gradient f x) ^ ((1 + ν) / (2 + ν))) :
    ((1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (2 + ν))) *
        (localDualNorm f x (gradient f x_next) ^ 2 /
          localDualNorm f x (gradient f x) ^ ((1 + ν) / (2 + ν))) ≤
      f x - f x_next := by
  let g := localDualNorm f x (gradient f x)
  let u := localDualNorm f x (gradient f x_next)
  let θ := (9 * M_q) ^ (1 / (2 + ν)) * g ^ ((1 + ν) / (2 + ν))
  have h2ν : 0 < 2 + ν := by linarith [hf3.nu_nonneg]
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hlhs_eq :
      ((1 / (2 * c_bar ^ 2)) * (1 / (9 * M_q)) ^ (1 / (2 + ν))) *
          (u ^ 2 / g ^ ((1 + ν) / (2 + ν))) =
        ((u / (c_bar * g)) ^ 2 / (2 * θ)) * g ^ 2 := by
    have hinv : (1 / (9 * M_q)) ^ (1 / (2 + ν)) = ((9 * M_q) ^ (1 / (2 + ν)))⁻¹ := by
      rw [one_div, Real.inv_rpow (by positivity)]
    have hgp : 0 < g ^ ((1 + ν) / (2 + ν)) := Real.rpow_pos_of_pos hg _
    have hg_pos : 0 < g := hg
    rw [hinv]
    dsimp only [θ]
    field_simp
  have hratio_le : (u / (c_bar * g)) ^ 2 ≤ 1 := by
    have hle : u / (c_bar * g) ≤ 1 := (div_le_one (mul_pos hc hg)).mpr hgrad
    have hnn : 0 ≤ u / (c_bar * g) := div_nonneg (localDualNorm_nonneg _ _ _) (by positivity)
    nlinarith only [hle, hnn]
  have hlhs_le : ((u / (c_bar * g)) ^ 2 / (2 * θ)) * g ^ 2 ≤ g ^ 2 / (2 * θ) := by
    calc ((u / (c_bar * g)) ^ 2 / (2 * θ)) * g ^ 2
        ≤ (1 / (2 * θ)) * g ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hratio_le (by positivity))
            (sq_nonneg g)
      _ = g ^ 2 / (2 * θ) := by ring
  rw [hlhs_eq]
  refine hlhs_le.trans ?_
  obtain ⟨-, -, -, -, -, hdec_21⟩ := p3_greedy_w_lower hf3 hM hstep hg
  by_cases h21 : (21 / 10 : ℝ) ≤ θ
  · exact hdec_21 h21
  · have hθ21 : θ ≤ 21 / 10 := by linarith
    by_cases h1 : θ ≤ 591 / 500
    · exact p3_dec_interval_step hf3 hM hstep hg (59 / 50) (591 / 500) (643 / 500)
        (by norm_num) hθ h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · by_cases h2 : θ ≤ 119 / 100
      · exact p3_dec_interval_step hf3 hM hstep hg (591 / 500) (119 / 100) (1299 / 1000)
          (by norm_num) (by linarith) h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · by_cases h3 : θ ≤ 61 / 50
        · exact p3_dec_interval_step hf3 hM hstep hg (119 / 100) (61 / 50) (337 / 250)
            (by norm_num) (by linarith) h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · by_cases h4 : θ ≤ 13 / 10
          · exact p3_dec_interval_step hf3 hM hstep hg (61 / 50) (13 / 10) (1483 / 1000)
              (by norm_num) (by linarith) h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · by_cases h5 : θ ≤ 3 / 2
            · exact p3_dec_interval_step hf3 hM hstep hg (13 / 10) (3 / 2) (919 / 500)
                (by norm_num) (by linarith) h5 (by norm_num) (by norm_num) (by norm_num)
                (by norm_num)
            · exact p3_dec_interval_step hf3 hM hstep hg (3 / 2) (21 / 10) (761 / 250)
                (by norm_num) (by linarith) hθ21 (by norm_num) (by norm_num) (by norm_num)
                (by norm_num)

/-- At `p = 3` (`IsLocalThirdDerivHolder f ν M_q`), whenever
`θ = (9 * M_q) ^ (1 / (2 + ν)) * ‖∇f(x)‖_x^{* (1 + ν) / (2 + ν)} < 59 / 50`, a Greedy Newton step
contracts the local dual gradient norm by `20 / 33` and keeps `θ < 59 / 50` at `x_next`. -/
theorem IsGreedyNewtonStep.p3_dualNorm_contraction_of_theta_lt
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x x_next : EuclideanSpace ℝ (Fin d)}
    (hstep : IsGreedyNewtonStep f x x_next)
    {ν M_q : ℝ} (hf3 : IsLocalThirdDerivHolder f ν M_q) (hM : 0 < M_q)
    (hg : 0 < localDualNorm f x (gradient f x))
    (hθ : (9 * M_q) ^ (1 / (2 + ν)) *
      localDualNorm f x (gradient f x) ^ ((1 + ν) / (2 + ν)) < 59 / 50) :
    localDualNorm f x_next (gradient f x_next) ≤
        (20 / 33 : ℝ) * localDualNorm f x (gradient f x) ∧
      ¬ 59 / 50 ≤ (9 * M_q) ^ (1 / (2 + ν)) *
        localDualNorm f x_next (gradient f x_next) ^ ((1 + ν) / (2 + ν)) := by
  let g := localDualNorm f x (gradient f x)
  let u := localDualNorm f x (gradient f x_next)
  let θ := (9 * M_q) ^ (1 / (2 + ν)) * g ^ ((1 + ν) / (2 + ν))
  have h1ν : 0 < 1 + ν := by linarith [hf3.nu_nonneg]
  have h2ν : 0 < 2 + ν := by linarith [hf3.nu_nonneg]
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ_pow : θ ^ (2 + ν) = 9 * M_q * g ^ (1 + ν) := by
    dsimp [θ]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hg.le, one_div_mul_cancel h2ν.ne', div_mul_cancel₀ _ h2ν.ne', Real.rpow_one]
  obtain ⟨α, hα, hx_eq⟩ := mem_newtonSegment_iff.mp (isGreedyNewtonStep_iff.mp hstep).1
  obtain ⟨hc30, hc40, hc3_eq, hc4_eq, -, h01, -⟩ := p3_c3_c4_bounds hf3 hM hg
  set c₃ := (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g
  set c₄ := (M_q / ((1 + ν) * (2 + ν))) * g ^ (1 + ν)
  let c₄' : ℝ := θ ^ (2 + ν) / (9 * (1 + ν))
  have hc4'_eq : c₄' = (M_q / (1 + ν)) * g ^ (1 + ν) := by
    dsimp [c₄']; rw [hθ_pow]; field_simp
  have hc4'_nn : 0 ≤ c₄' := by dsimp [c₄']; positivity
  have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hα.1 hα.2
  have hα2ν : α ^ (2 + ν) ≤ 1 := Real.rpow_le_one hα.1 hα.2 (by linarith [hf3.nu_nonneg])
  have hu_le : u ≤ (c₃ + c₄) * g := by
    have hres := p3_greedy_residual_le hf3 hstep hα hx_eq
    have h3 : c₃ * α ^ 2 ≤ c₃ := by nlinarith only [hα2, hc30]
    have h4 : c₄ * α ^ (2 + ν) ≤ c₄ := by nlinarith only [hα2ν, hc40]
    exact hres.trans (mul_le_mul_of_nonneg_right (by linarith only [h3, h4]) hg.le)
  have hstep_norm : localNorm f x (x_next - x) ≤ g := by
    rw [← hx_eq, localNorm_dampedNewton_sub hf3.hasPosDefHessian x hα.1]
    nlinarith only [hα.2, hg]
  have hH_gen : ∀ v, (1 - (2 * c₃ + c₄')) * localNorm f x v ^ 2 ≤ localNorm f x_next v ^ 2 := by
    intro v
    have habs := (abs_le.mp (hf3.abs_localNorm_sq_sub_le x x_next v)).1
    have hcs := hf3.hasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm x
      (thirdDerivVec f x v v) (x_next - x)
    have htd := hf3.localDualNorm_thirdDerivVec_sq_le x v
    have hinner : |⟪thirdDerivVec f x v v, x_next - x⟫_ℝ| ≤ 2 * c₃ * localNorm f x v ^ 2 :=
      calc |⟪thirdDerivVec f x v v, x_next - x⟫_ℝ|
          ≤ localDualNorm f x (thirdDerivVec f x v v) * localNorm f x (x_next - x) := hcs
        _ ≤ (2 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * localNorm f x v ^ 2) * g :=
            mul_le_mul htd hstep_norm (localNorm_nonneg _ _ _) (by positivity)
        _ = 2 * c₃ * localNorm f x v ^ 2 := by dsimp [c₃]; ring
    have hrem : (M_q / (1 + ν)) * localNorm f x (x_next - x) ^ (1 + ν) * localNorm f x v ^ 2 ≤
        c₄' * localNorm f x v ^ 2 := by
      have hrpow := Real.rpow_le_rpow (localNorm_nonneg _ _ _) hstep_norm h1ν.le
      rw [hc4'_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow (div_nonneg hf3.nonneg h1ν.le)) (sq_nonneg _)
    linarith [(abs_le.mp hinner).1, (abs_le.mp hinner).2, habs, hrem]
  have hkey : 0 < 1 - (2 * c₃ + c₄') ∧
      (c₃ + c₄) ^ 2 ≤ (20 / 33 : ℝ) ^ 2 * (1 - (2 * c₃ + c₄')) := by
    rcases le_or_gt θ 1 with h1 | h1
    · obtain ⟨hc3_1, hc4_1⟩ := h01 h1
      have hc3_le : c₃ ≤ 5 / 21 := by
        have hpow : θ ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hθ0.le h1 (by norm_num)
        nlinarith only [hc3_1, hpow]
      have hc4_le : c₄ ≤ 1 / 18 := hc4_1.trans (by nlinarith only [h1, hθ0])
      have hc4'_le : c₄' ≤ 1 / 9 := by
        dsimp [c₄']
        have hpow : θ ^ (2 + ν) ≤ 1 := Real.rpow_le_one hθ0.le h1 h2ν.le
        have hden : 9 ≤ 9 * (1 + ν) := by linarith [hf3.nu_nonneg]
        calc θ ^ (2 + ν) / (9 * (1 + ν)) ≤ 1 / (9 * (1 + ν)) :=
              div_le_div_of_nonneg_right hpow (by positivity)
          _ ≤ 1 / 9 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
      have hpos : 0 < 1 - (2 * c₃ + c₄') := by linarith
      have hsq : (c₃ + c₄) ^ 2 ≤ (37 / 126 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg hc30 hc40) (by linarith) 2
      have hnum : (37 / 126 : ℝ) ^ 2 ≤ (20 / 33 : ℝ) ^ 2 * (26 / 63 : ℝ) := by norm_num
      refine ⟨hpos, hsq.trans (hnum.trans (by nlinarith only [hc3_le, hc4'_le]))⟩
    · have hsb : (59 / 50 : ℝ) ^ 3 ≤ (641 / 500 : ℝ) ^ 2 := by norm_num
      have hc3_lin : (1 + ν) * c₃ ≤
          (1 - ν) * ((59 / 50 : ℝ) ^ 2 / 9) + ν * (2 * (641 / 500 : ℝ) * (500 / 2121)) := by
        rw [hc3_eq]
        exact p3_c3_mul_one_add_le hf3.nu_nonneg hf3.nu_le_one hθ0 hθ.le (by norm_num) hsb
      have hc4_lin : (1 + ν) * c₄ ≤
          (1 - ν) * ((59 / 50 : ℝ) ^ 2 / 18) + ν * ((59 / 50 : ℝ) ^ 3 / 27) := by
        rw [hc4_eq]
        have h32 := three_halves_rpow_le hf3.nu_nonneg hf3.nu_le_one
        have hpow : θ ^ (2 + ν) = θ ^ 2 * θ ^ ν := by
          rw [Real.rpow_add hθ0 2 ν, Real.rpow_two]
        have h23 : ((2 / 3 : ℝ) * θ) ^ ν ≤ (1 - ν) + ν * ((2 / 3 : ℝ) * (59 / 50)) := by
          calc ((2 / 3 : ℝ) * θ) ^ ν
              ≤ ((2 / 3 : ℝ) * (59 / 50)) ^ ν :=
                Real.rpow_le_rpow (by positivity) (by nlinarith) hf3.nu_nonneg
            _ ≤ (1 - ν) + ν * ((2 / 3 : ℝ) * (59 / 50)) :=
                rpow_le_linear_one (by positivity) hf3.nu_nonneg hf3.nu_le_one
        have hdiv : θ ^ ν / (2 + ν) ≤ ((2 / 3 : ℝ) * θ) ^ ν / 2 := by
          have hden : 2 * (3 / 2 : ℝ) ^ ν ≤ 2 + ν := by linarith
          have hnum : θ ^ ν = ((2 / 3 : ℝ) * θ) ^ ν * (3 / 2 : ℝ) ^ ν := by
            rw [← Real.mul_rpow (by positivity) (by norm_num)]
            congr 1; ring
          rw [hnum, div_le_div_iff₀ h2ν zero_lt_two]
          nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ (2 / 3 : ℝ) * θ) ν]
        have hθ2 : θ ^ 2 / 18 ≤ (59 / 50 : ℝ) ^ 2 / 18 := by nlinarith only [hθ0, hθ]
        have heq : (1 + ν) * (θ ^ (2 + ν) / (9 * (1 + ν) * (2 + ν))) =
            (θ ^ 2 / 9) * (θ ^ ν / (2 + ν)) := by
          rw [hpow]; field_simp [h1ν.ne']
        rw [heq]
        calc (θ ^ 2 / 9) * (θ ^ ν / (2 + ν))
            ≤ (θ ^ 2 / 9) * (((2 / 3 : ℝ) * θ) ^ ν / 2) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (θ ^ 2 / 18) * ((2 / 3 : ℝ) * θ) ^ ν := by ring
          _ ≤ ((59 / 50 : ℝ) ^ 2 / 18) * ((1 - ν) + ν * ((2 / 3 : ℝ) * (59 / 50))) :=
              mul_le_mul hθ2 h23 (Real.rpow_nonneg (by positivity) ν) (by positivity)
          _ = (1 - ν) * ((59 / 50 : ℝ) ^ 2 / 18) + ν * ((59 / 50 : ℝ) ^ 3 / 27) := by ring
      have hc4'_lin : (1 + ν) * c₄' ≤
          (1 - ν) * ((59 / 50 : ℝ) ^ 2 / 9) + ν * ((59 / 50 : ℝ) ^ 3 / 9) := by
        dsimp only [c₄']
        have hpow : θ ^ (2 + ν) = θ ^ 2 * θ ^ ν := by
          rw [Real.rpow_add hθ0 2 ν, Real.rpow_two]
        have hθ_nu : θ ^ ν ≤ (1 - ν) + ν * (59 / 50) :=
          (Real.rpow_le_rpow hθ0.le hθ.le hf3.nu_nonneg).trans
            (rpow_le_linear_one (by norm_num) hf3.nu_nonneg hf3.nu_le_one)
        have hθ2 : θ ^ 2 / 9 ≤ (59 / 50 : ℝ) ^ 2 / 9 := by nlinarith only [hθ0, hθ]
        have heq : (1 + ν) * (θ ^ (2 + ν) / (9 * (1 + ν))) = (θ ^ 2 / 9) * θ ^ ν := by
          rw [hpow]; field_simp [h1ν.ne']
        rw [heq]
        calc (θ ^ 2 / 9) * θ ^ ν
            ≤ ((59 / 50 : ℝ) ^ 2 / 9) * ((1 - ν) + ν * (59 / 50)) :=
              mul_le_mul hθ2 hθ_nu (Real.rpow_nonneg hθ0.le ν) (by positivity)
          _ = (1 - ν) * ((59 / 50 : ℝ) ^ 2 / 9) + ν * ((59 / 50 : ℝ) ^ 3 / 9) := by ring
      let U₀ : ℝ := (59 / 50 : ℝ) ^ 2 / 9 + (59 / 50 : ℝ) ^ 2 / 18
      let U₁ : ℝ := 2 * (641 / 500 : ℝ) * (500 / 2121) + (59 / 50 : ℝ) ^ 3 / 27
      let H₀ : ℝ := 1 - 2 * ((59 / 50 : ℝ) ^ 2 / 9) - (59 / 50 : ℝ) ^ 2 / 9
      let H₁ : ℝ := 2 - 2 * (2 * (641 / 500 : ℝ) * (500 / 2121)) - (59 / 50 : ℝ) ^ 3 / 9
      let U_lin : ℝ := (1 - ν) * U₀ + ν * U₁
      let H_lin : ℝ := (1 - ν) * H₀ + ν * H₁
      have hU_lin : (1 + ν) * (c₃ + c₄) ≤ U_lin := by dsimp [U_lin, U₀, U₁]; linarith
      have hH_lin : H_lin ≤ (1 + ν) * (1 - (2 * c₃ + c₄')) := by
        dsimp [H_lin, H₀, H₁]; linarith
      have hH₀_pos : 0 < H₀ := by dsimp [H₀]; norm_num
      have hH₁_pos : 0 < H₁ := by dsimp [H₁]; norm_num
      have hH_lin_pos : 0 < H_lin := by
        dsimp [H_lin]
        have hm : 0 < min H₀ H₁ := lt_min hH₀_pos hH₁_pos
        have h1d : 0 ≤ (1 - ν) * (H₀ - min H₀ H₁) :=
          mul_nonneg (sub_nonneg.mpr hf3.nu_le_one) (sub_nonneg.mpr (min_le_left H₀ H₁))
        have h2d : 0 ≤ ν * (H₁ - min H₀ H₁) :=
          mul_nonneg hf3.nu_nonneg (sub_nonneg.mpr (min_le_right H₀ H₁))
        linarith
      have hpos : 0 < 1 - (2 * c₃ + c₄') := by nlinarith only [hH_lin, hH_lin_pos, h1ν]
      have hid : (400 / 1089 : ℝ) * (1 + ν) * H_lin - U_lin ^ 2 =
          (1 - ν) * ((400 / 1089 : ℝ) * H₀ - U₀ ^ 2) +
            ν * ((400 / 1089 : ℝ) * 2 * H₁ - U₁ ^ 2) +
            ν * (1 - ν) * ((U₁ - U₀) ^ 2 - (400 / 1089 : ℝ) * (H₁ - H₀)) := by
        dsimp [U_lin, H_lin]; ring
      have hQ0 : 0 ≤ (400 / 1089 : ℝ) * H₀ - U₀ ^ 2 := by dsimp [H₀, U₀]; norm_num
      have hQ1 : 0 ≤ (400 / 1089 : ℝ) * 2 * H₁ - U₁ ^ 2 := by dsimp [H₁, U₁]; norm_num
      have hA2 : 0 ≤ (U₁ - U₀) ^ 2 - (400 / 1089 : ℝ) * (H₁ - H₀) := by
        dsimp [H₀, H₁, U₀, U₁]; norm_num
      have hquad : U_lin ^ 2 ≤ (400 / 1089 : ℝ) * (1 + ν) * H_lin := by
        have h1 : 0 ≤ (400 / 1089 : ℝ) * (1 + ν) * H_lin - U_lin ^ 2 := by
          rw [hid]
          nlinarith only [hQ0, hQ1, hA2, hf3.nu_nonneg, sub_nonneg.mpr hf3.nu_le_one]
        linarith
      have hsq_u : ((1 + ν) * (c₃ + c₄)) ^ 2 ≤ U_lin ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg h1ν.le (add_nonneg hc30 hc40)) hU_lin 2
      have h1ν_sq : 0 < (1 + ν) ^ 2 := sq_pos_of_pos h1ν
      have hmul_sq : (1 + ν) ^ 2 * (c₃ + c₄) ^ 2 ≤
          (1 + ν) ^ 2 * ((20 / 33 : ℝ) ^ 2 * (1 - (2 * c₃ + c₄'))) := by
        calc (1 + ν) ^ 2 * (c₃ + c₄) ^ 2 = ((1 + ν) * (c₃ + c₄)) ^ 2 := by ring
          _ ≤ U_lin ^ 2 := hsq_u
          _ ≤ (400 / 1089 : ℝ) * (1 + ν) * H_lin := hquad
          _ ≤ (400 / 1089 : ℝ) * (1 + ν) * ((1 + ν) * (1 - (2 * c₃ + c₄'))) := by
              gcongr
          _ = (1 + ν) ^ 2 * ((20 / 33 : ℝ) ^ 2 * (1 - (2 * c₃ + c₄'))) := by ring
      exact ⟨hpos, le_of_mul_le_mul_left hmul_sq h1ν_sq⟩
  have hdual := mul_localDualNorm_sq_le_of_localNorm_sq_le_local hf3.hasPosDefHessian
    hkey.1 hH_gen (gradient f x_next)
  have hsq : (1 - (2 * c₃ + c₄')) * localDualNorm f x_next (gradient f x_next) ^ 2 ≤
      (1 - (2 * c₃ + c₄')) * ((20 / 33 : ℝ) * g) ^ 2 := by
    have hu_sq : u ^ 2 ≤ ((c₃ + c₄) * g) ^ 2 :=
      pow_le_pow_left₀ (localDualNorm_nonneg _ _ _) hu_le 2
    calc (1 - (2 * c₃ + c₄')) * localDualNorm f x_next (gradient f x_next) ^ 2
        ≤ u ^ 2 := hdual
      _ ≤ (c₃ + c₄) ^ 2 * g ^ 2 := by nlinarith only [hu_sq]
      _ ≤ ((20 / 33 : ℝ) ^ 2 * (1 - (2 * c₃ + c₄'))) * g ^ 2 :=
          mul_le_mul_of_nonneg_right hkey.2 (sq_nonneg g)
      _ = (1 - (2 * c₃ + c₄')) * ((20 / 33 : ℝ) * g) ^ 2 := by ring
  have hnext_sq : localDualNorm f x_next (gradient f x_next) ^ 2 ≤ ((20 / 33 : ℝ) * g) ^ 2 :=
    le_of_mul_le_mul_left hsq hkey.1
  have hg_next : localDualNorm f x_next (gradient f x_next) ≤ (20 / 33 : ℝ) * g :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hnext_sq
  refine ⟨hg_next, ?_⟩
  have hle_g : localDualNorm f x_next (gradient f x_next) ≤ g := by linarith only [hg_next, hg]
  have hpow : localDualNorm f x_next (gradient f x_next) ^ ((1 + ν) / (2 + ν)) ≤
      g ^ ((1 + ν) / (2 + ν)) :=
    Real.rpow_le_rpow (localDualNorm_nonneg _ _ _) hle_g (div_nonneg h1ν.le h2ν.le)
  have hθ_next : (9 * M_q) ^ (1 / (2 + ν)) *
      localDualNorm f x_next (gradient f x_next) ^ ((1 + ν) / (2 + ν)) ≤ θ :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith

end GreedyDecrease

end Papers.arxiv_2405_18926

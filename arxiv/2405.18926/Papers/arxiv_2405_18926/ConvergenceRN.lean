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

public import Papers.arxiv_2405_18926.SelfConcordant

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Superlinear and Global Convergence Guarantees of Root Newton

Re-exports `SelfConcordant`, and establishes Theorem 3 and Theorem 4 on `EuclideanSpace ℝ (Fin
d)` (`UN.tex`,
`arXiv:2405.18926v2`).

## Main declarations

- `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.localDualNorm_rnSeq_succ_le_stepsize`,
  `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.localDualNorm_rnSeq_succ_le`,
  `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.suboptimality_rnSeq_le`,
  `Papers.arxiv_2405_18926.exists_counterexample_theorem_four_gamma_numerator`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v2`):
  - Section 4 & Appendix (`\label{th:superlinear}`, lines 508–537).

## Formalization notes

- **Placement of the Hessian-change constant `γ` in `\label{th:global}` (`UN.tex`, line 533,
  `arXiv:2405.18926v2`)**: Inherited from `\label{le:one_step_to_rate}` (line 525), substituting
  `c₅ = (1 / 2) * (1 / (9 * M_q)) ^ (1 / (q - 1))` from `\label{th:holder_un}` places
  `(4 * γ * (q - 1)) ^ (q - 1)` in the numerator in place of `(4 * γ⁻¹ * (q - 1)) ^ (q - 1)`.
  `exists_counterexample_theorem_four_gamma_numerator` constructs a quadratic objective on
  `EuclideanSpace ℝ (Fin 1)` satisfying all hypotheses of `\label{th:global}` (with exact
  initial level-set diameter `D = levelSetDiam f x₀`) on which the un-inverted formula fails
  strictly along the Root Newton trajectory `rnSeq`, while
  `IsLocalHolderSmoothQ.suboptimality_rnSeq_le` proves the repaired bound with `γ⁻¹`.
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Theorem 3: Local superlinear convergence of Root Newton -/

section SuperlinearRate

variable {d : ℕ}

private lemma localDualNorm_rnSeq_succ_le_theta_mul
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 < M_q) (x : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (gradient f (rnStep f q M_q x)) ≤
      2 * rnStepsize f q M_q x * rnTheta f q M_q x * localDualNorm f x (gradient f x) := by
  let g := localDualNorm f x (gradient f x); let x_next := rnStep f q M_q x
  let α := rnStepsize f q M_q x; let θ := rnTheta f q M_q x
  rcases eq_or_lt_of_le (localDualNorm_nonneg f x (gradient f x)) with hg0 | hg_pos
  · have hgrad0 : gradient f x = 0 := (hf.hasPosDefHessian.localDualNorm_eq_zero_iff x).mp hg0.symm
    have hstep : x_next = x := by
      dsimp only [x_next]; rw [rnStep_def, newtonDir_def, hgrad0, map_zero, smul_zero, sub_zero]
    change localDualNorm f x (gradient f x_next) ≤ 2 * α * θ * g
    rw [hstep, hgrad0, localDualNorm_zero, show g = 0 from hg0.symm, mul_zero]
  · have hq1 : 0 < q - 1 := by linarith [hf.q_ge_two]
    have hθ_pos : 0 < θ := by dsimp only [θ]; rw [rnTheta_def]; positivity
    have hα_pos : 0 < α := rnStepsize_pos f q hM.le x
    have hinner := hf.inner_newtonDir_ge x hθ_pos (by dsimp only [θ]; rw [rnTheta_def])
    have hα_eq : 1 / (1 + θ) = α := (rnStepsize_def f q M_q x).symm
    rw [show x - (1 / (1 + θ)) • newtonDir f x = x_next by rw [hα_eq, ← rnStep_def],
      hα_eq] at hinner
    have hcs : ⟪gradient f x_next, newtonDir f x⟫_ℝ ≤
        localDualNorm f x (gradient f x_next) * g := by
      simpa only [hf.hasPosDefHessian.localNorm_newtonDir x] using
        hf.hasPosDefHessian.inner_le_localDualNorm_mul_localNorm x (gradient f x_next)
          (newtonDir f x)
    have hdiv : localDualNorm f x (gradient f x_next) ^ 2 ≤
        localDualNorm f x (gradient f x_next) * g * (2 * α * θ) :=
      (div_le_iff₀ (by positivity : 0 < 2 * α * θ)).mp (hinner.trans hcs)
    by_cases hu0 : localDualNorm f x (gradient f x_next) = 0
    · rw [hu0]; positivity
    · have hu_pos : 0 < localDualNorm f x (gradient f x_next) :=
        lt_of_le_of_ne (localDualNorm_nonneg _ _ _) (Ne.symm hu0)
      nlinarith

/-- Tighter one-step local superlinear gradient contraction for Root Newton (`\label{alg:rn}`,
proof line 1806): along `x := rnSeq f q M_q x₀`, for every `k : ℕ`,
`‖∇f(x_{k+1})‖_{x_{k+1}}^* ≤`
`(2 * α_k / √γ) * (9 * M_q)^{1/(q - 1)} * ‖∇f(x_k)‖_{x_k}^{* (2 - 1/(q - 1))}`
where `α_k = rnStepsize f q M_q (x k)`. -/
theorem IsLocalHolderSmoothQ.localDualNorm_rnSeq_succ_le_stepsize
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q γ : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 < M_q) (x₀ : EuclideanSpace ℝ (Fin d))
    (hγ : HasBoundedHessianChange f (rnSeq f q M_q x₀) γ) (k : ℕ) :
    localDualNorm f (rnSeq f q M_q x₀ (k + 1)) (gradient f (rnSeq f q M_q x₀ (k + 1))) ≤
      (2 * rnStepsize f q M_q (rnSeq f q M_q x₀ k) / Real.sqrt γ) *
        (9 * M_q) ^ (1 / (q - 1)) *
        localDualNorm f (rnSeq f q M_q x₀ k) (gradient f (rnSeq f q M_q x₀ k)) ^
          (2 - 1 / (q - 1)) := by
  let xk := rnSeq f q M_q x₀ k; let xk1 := rnSeq f q M_q x₀ (k + 1)
  have hxk1 : xk1 = rnStep f q M_q xk := rnSeq_succ f q M_q x₀ k
  let g := localDualNorm f xk (gradient f xk)
  have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ.pos
  have hchange : localDualNorm f xk1 (gradient f xk1) ≤
      localDualNorm f xk (gradient f xk1) / Real.sqrt γ := by
    have h1 : Real.sqrt γ * localDualNorm f xk1 (gradient f xk1) ≤
        localDualNorm f xk (gradient f xk1) := hγ.sqrt_mul_localDualNorm_le k
    rwa [le_div_iff₀' hsqrt_pos]
  have hstep : localDualNorm f xk (gradient f xk1) ≤
      2 * rnStepsize f q M_q xk * rnTheta f q M_q xk * g := by
    simpa [hxk1] using localDualNorm_rnSeq_succ_le_theta_mul hf hM xk
  have hstep' : localDualNorm f xk (gradient f xk1) / Real.sqrt γ ≤
      (2 * rnStepsize f q M_q xk / Real.sqrt γ) * (rnTheta f q M_q xk * g) :=
    (div_le_div_of_nonneg_right hstep hsqrt_pos.le).trans_eq (by ring)
  have hq1 : 0 < q - 1 := by linarith [hf.q_ge_two]
  have hθg : rnTheta f q M_q xk * g =
      (9 * M_q) ^ (1 / (q - 1)) * g ^ (2 - 1 / (q - 1)) := by
    rw [rnTheta_def]
    rcases eq_or_lt_of_le (localDualNorm_nonneg f xk (gradient f xk)) with hg0 | hg_pos
    · have h21 : 2 - 1 / (q - 1) ≠ 0 := by
        linarith [div_le_one_of_le₀ (by linarith [hf.q_ge_two] : 1 ≤ q - 1) hq1.le]
      have hg0' : g = 0 := hg0.symm
      change (9 * M_q) ^ (1 / (q - 1)) * g ^ ((q - 2) / (q - 1)) * g =
        (9 * M_q) ^ (1 / (q - 1)) * g ^ (2 - 1 / (q - 1))
      rw [hg0', mul_zero, Real.zero_rpow h21, mul_zero]
    · have hexp : (q - 2) / (q - 1) + 1 = 2 - 1 / (q - 1) := by field_simp [hq1.ne']; ring
      calc (9 * M_q) ^ (1 / (q - 1)) * g ^ ((q - 2) / (q - 1)) * g
          = (9 * M_q) ^ (1 / (q - 1)) * (g ^ ((q - 2) / (q - 1)) * g ^ (1 : ℝ)) := by
            rw [Real.rpow_one, mul_assoc]
        _ = (9 * M_q) ^ (1 / (q - 1)) * g ^ (2 - 1 / (q - 1)) := by
            rw [← Real.rpow_add hg_pos, hexp]
  exact (hchange.trans hstep').trans_eq (by rw [hθg]; ring)

private lemma localNorm_rnStep_sq_le_one_add_rnTheta
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 < M_q) (x v : EuclideanSpace ℝ (Fin d)) :
    localNorm f (rnStep f q M_q x) v ^ 2 ≤
      (1 + rnTheta f q M_q x) * localNorm f x v ^ 2 := by
  let α := rnStepsize f q M_q x; let θ := rnTheta f q M_q x
  let g := localDualNorm f x (gradient f x); let y := rnStep f q M_q x
  have hα_pos : 0 < α := rnStepsize_pos f q hM.le x
  have hθ_nn : 0 ≤ θ := rnTheta_nonneg f q hM.le x
  have hg_nn : 0 ≤ g := localDualNorm_nonneg f x (gradient f x)
  have hv_nn : 0 ≤ localNorm f x v ^ 2 := sq_nonneg _
  have hy_norm : localNorm f x (y - x) = α * g := by
    dsimp only [y, α, g]; rw [rnStep_def]
    exact localNorm_dampedNewton_sub hf.hasPosDefHessian x hα_pos.le
  rcases eq_or_lt_of_le hg_nn with hg0 | hg_pos
  · have hgrad0 : gradient f x = 0 := (hf.hasPosDefHessian.localDualNorm_eq_zero_iff x).mp hg0.symm
    have hyx : y = x := by
      dsimp only [y]; rw [rnStep_def, newtonDir_def, hgrad0, map_zero, smul_zero, sub_zero]
    change localNorm f y v ^ 2 ≤ (1 + θ) * localNorm f x v ^ 2; rw [hyx]; nlinarith
  · have hθ_pos : 0 < θ := by
      have hq1 : 0 < q - 1 := by linarith [hf.q_ge_two]
      dsimp only [θ]; rw [rnTheta_def]; positivity
    have hα_eq : α = 1 / (1 + θ) := rnStepsize_def f q M_q x
    obtain ⟨p, ν, hp, hpν, hq_eq⟩ := isLocalHolderSmoothQ_iff.mp hf
    rcases hp with rfl | rfl
    · have hf2 : IsLocalHessianHolder f ν M_q := (isLocalHolderSmooth_two f ν M_q).mp hpν
      have hsub : localNorm f y v ^ 2 - localNorm f x v ^ 2 ≤
          M_q * (α * g) ^ ν * localNorm f x v ^ 2 := by
        have heq : localNorm f y v ^ 2 - localNorm f x v ^ 2 =
            ⟪gradHessian f y v - gradHessian f x v, v⟫_ℝ := by
          rw [hf2.hasPosDefHessian.localNorm_sq y v, hf2.hasPosDefHessian.localNorm_sq x v,
            inner_sub_left]
        rw [heq]
        calc ⟪gradHessian f y v - gradHessian f x v, v⟫_ℝ
            ≤ localDualNorm f x (gradHessian f y v - gradHessian f x v) * localNorm f x v :=
              hf2.hasPosDefHessian.inner_le_localDualNorm_mul_localNorm x _ v
          _ ≤ (M_q * (α * g) ^ ν * localNorm f x v) * localNorm f x v := by
              refine mul_le_mul_of_nonneg_right ?_ (localNorm_nonneg f x v)
              calc localDualNorm f x (gradHessian f y v - gradHessian f x v)
                  = localDualNorm f x (gradHessian f x v - gradHessian f y v) := by
                    rw [← neg_sub (gradHessian f y v), localDualNorm_neg]
                _ ≤ M_q * localNorm f x (x - y) ^ ν * localNorm f x v :=
                    hf2.localDualNorm_sub_le x y v
                _ = M_q * (α * g) ^ ν * localNorm f x v := by rw [← localNorm_sub_comm, hy_norm]
          _ = M_q * (α * g) ^ ν * localNorm f x v ^ 2 := by ring
      have hM_bound : M_q * (α * g) ^ ν ≤ θ := by
        have hq1 : q - 1 = 1 + ν := by rw [hq_eq, Nat.cast_ofNat]; ring
        have hq2 : q - 2 = ν := by rw [hq_eq, Nat.cast_ofNat]; ring
        rcases eq_or_lt_of_le hf2.nu_nonneg with hν0 | hν_pos
        · rw [← hν0, Real.rpow_zero, mul_one]
          have hθ_val : θ = 9 * M_q := by
            dsimp only [θ]; rw [rnTheta_def, hq1, hq2, ← hν0]; norm_num
          linarith
        · have hcond : M_q ^ (1 / (1 + ν)) * g ^ (ν / (1 + ν)) ≤ θ := by
            dsimp only [θ]; rw [rnTheta_def, hq1, hq2]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hM.le (by linarith) (by positivity)) (Real.rpow_nonneg hg_nn _)
          simpa [← hα_eq] using
            localDualNorm_theta_ge_mul_stepsize_rpow (f := f) (x := x) hM hν_pos hcond
      have hmul := mul_le_mul_of_nonneg_right hM_bound hv_nn
      change localNorm f y v ^ 2 ≤ (1 + θ) * localNorm f x v ^ 2; linarith
    · have hf3 : IsLocalThirdDerivHolder f ν M_q := (isLocalHolderSmooth_three f ν M_q).mp hpν
      have h1ν : 0 < 1 + ν := by linarith [hf3.nu_nonneg]
      have h2ν : 0 < 2 + ν := by linarith [hf3.nu_nonneg]
      have hrem := (abs_le.mp (hf3.abs_localNorm_sq_sub_le x y v)).2
      have htd_abs : |⟪thirdDerivVec f x v v, y - x⟫_ℝ| ≤
          2 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * localNorm f x v ^ 2 * (α * g) :=
        (hf3.hasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm x _ (y - x)).trans <| by
          rw [← hy_norm]
          exact mul_le_mul_of_nonneg_right (hf3.localDualNorm_thirdDerivVec_sq_le x v)
            (localNorm_nonneg f x (y - x))
      have htd_pos := (abs_le.mp htd_abs).2
      have hsub : localNorm f y v ^ 2 - localNorm f x v ^ 2 ≤
          (2 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * (α * g) +
            (M_q / (1 + ν)) * (α * g) ^ (1 + ν)) * localNorm f x v ^ 2 := by
        rw [hy_norm] at hrem; linarith
      have hθ_val : θ = (9 * M_q) ^ (1 / (2 + ν)) * g ^ ((1 + ν) / (2 + ν)) := by
        have hq1 : q - 1 = 2 + ν := by rw [hq_eq, Nat.cast_ofNat]; ring
        have hq2 : q - 2 = 1 + ν := by rw [hq_eq, Nat.cast_ofNat]; ring
        dsimp only [θ]; rw [rnTheta_def, hq1, hq2]
      have hθ_rpow_le : θ ^ (1 / (1 + ν)) ≤ 1 + θ := by
        have hag := Real.geom_mean_le_arith_mean2_weighted (by positivity)
          (div_nonneg hf3.nu_nonneg h1ν.le) hθ_pos.le zero_le_one
          (by field_simp [h1ν.ne'] : 1 / (1 + ν) + ν / (1 + ν) = 1)
        rw [Real.one_rpow, mul_one] at hag
        have hle1 : 1 / (1 + ν) * θ ≤ θ :=
          mul_le_of_le_one_left hθ_pos.le ((div_le_one h1ν).mpr (by linarith [hf3.nu_nonneg]))
        have hle2 : ν / (1 + ν) * 1 ≤ 1 := by
          rw [mul_one]; exact (div_le_one h1ν).mpr (by linarith)
        linarith
      have hα_le_rpow : α ≤ θ ^ (-(1 / (1 + ν))) := by
        rw [hα_eq, Real.rpow_neg hθ_pos.le, ← one_div]
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hθ_pos _) hθ_rpow_le
      have h3_le : 3 ^ (1 + ν) * (M_q / (1 + ν)) ≤ 9 * M_q := by
        have h3p : (3 : ℝ) ^ (1 + ν) ≤ (3 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hf3.nu_le_one])
        have h3_9 : (3 : ℝ) ^ (2 : ℝ) = 9 := by norm_num
        have hdiv : M_q / (1 + ν) ≤ M_q := div_le_self hM.le (by linarith [hf3.nu_nonneg])
        linarith [mul_le_mul (h3p.trans_eq h3_9) hdiv (div_nonneg hM.le h1ν.le) (by norm_num)]
      have hpow_θ : 9 * M_q * g ^ (1 + ν) = θ ^ (2 + ν) := by
        rw [hθ_val, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hg_pos.le,
          one_div_mul_cancel h2ν.ne', div_mul_cancel₀ _ h2ν.ne', Real.rpow_one]
      have hterm1 : 3 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * (α * g) ≤ θ := by
        have h3_eq : (3 : ℝ) = (3 ^ (1 + ν)) ^ (1 / (1 + ν)) := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel h1ν.ne', Real.rpow_one]
        have hg_eq : g = (g ^ (1 + ν)) ^ (1 / (1 + ν)) := by
          rw [← Real.rpow_mul hg_pos.le, mul_one_div_cancel h1ν.ne', Real.rpow_one]
        have hbase : 3 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g ≤ θ ^ ((2 + ν) / (1 + ν)) := by
          have hlhs : 3 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g =
              (3 ^ (1 + ν) * (M_q / (1 + ν)) * g ^ (1 + ν)) ^ (1 / (1 + ν)) := by
            conv_lhs => rw [h3_eq, hg_eq]
            rw [← Real.mul_rpow (by positivity) (by positivity),
              ← Real.mul_rpow (by positivity) (by positivity)]
          rw [hlhs, show (2 + ν) / (1 + ν) = (2 + ν) * (1 / (1 + ν)) by ring,
            Real.rpow_mul hθ_pos.le]
          exact Real.rpow_le_rpow (by positivity)
            ((mul_le_mul_of_nonneg_right h3_le (by positivity)).trans hpow_θ.le) (by positivity)
        calc 3 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * (α * g)
            = (3 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * g) * α := by ring
          _ ≤ θ ^ ((2 + ν) / (1 + ν)) * θ ^ (-(1 / (1 + ν))) :=
              mul_le_mul hbase hα_le_rpow hα_pos.le (by positivity)
          _ = θ ^ ((2 + ν) / (1 + ν) + -(1 / (1 + ν))) := (Real.rpow_add hθ_pos _ _).symm
          _ = θ := by
              rw [show (2 + ν) / (1 + ν) + -(1 / (1 + ν)) = 1 by field_simp [h1ν.ne']; ring,
                Real.rpow_one]
      have hterm2 : (M_q / (1 + ν)) * (α * g) ^ (1 + ν) ≤ (1 / 9 : ℝ) * θ := by
        have hcond : (9 * M_q) ^ (1 / (1 + (1 + ν))) * g ^ ((1 + ν) / (1 + (1 + ν))) ≤ θ := by
          rw [show (1 : ℝ) + (1 + ν) = 2 + ν by ring, hθ_val]
        have hs : 9 * M_q * (α * g) ^ (1 + ν) ≤ θ := by
          simpa [← hα_eq] using
            localDualNorm_theta_ge_mul_stepsize_rpow (f := f) (x := x) (by positivity) h1ν hcond
        have hm : (M_q / (1 + ν)) * (α * g) ^ (1 + ν) ≤ M_q * (α * g) ^ (1 + ν) :=
          mul_le_mul_of_nonneg_right (div_le_self hM.le (by linarith [hf3.nu_nonneg]))
            (Real.rpow_nonneg (mul_nonneg hα_pos.le hg_nn) (1 + ν))
        linarith
      have hcoeff : 2 * (M_q / (1 + ν)) ^ (1 / (1 + ν)) * (α * g) +
          (M_q / (1 + ν)) * (α * g) ^ (1 + ν) ≤ θ := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff hv_nn
      change localNorm f y v ^ 2 ≤ (1 + θ) * localNorm f x v ^ 2; linarith

private lemma boundedHessianChange_gamma_le_one_add_rnTheta
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q γ : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 < M_q) (x₀ : EuclideanSpace ℝ (Fin d))
    (hγ : HasBoundedHessianChange f (rnSeq f q M_q x₀) γ) {k : ℕ}
    (hg1 : gradient f (rnSeq f q M_q x₀ (k + 1)) ≠ 0) :
    γ ≤ 1 + rnTheta f q M_q (rnSeq f q M_q x₀ k) := by
  let xk := rnSeq f q M_q x₀ k; let xk1 := rnSeq f q M_q x₀ (k + 1)
  have hxk1 : xk1 = rnStep f q M_q xk := rnSeq_succ f q M_q x₀ k
  let g₁ := gradient f xk1; let v := invCLM (gradHessian f xk) g₁
  have hv_norm : localNorm f xk v = localDualNorm f xk g₁ := by
    rw [localNorm_def, localDualNorm_def]
    exact (hf.hasPosDefHessian.isPosDefCLM xk).opNormCLM_invCLM g₁
  have hv_pos : 0 < localNorm f xk v ^ 2 := by
    rw [hv_norm]; exact sq_pos_of_pos ((hf.hasPosDefHessian.localDualNorm_pos_iff xk).mpr hg1)
  have hcs : localNorm f xk v ^ 2 ≤ localDualNorm f xk1 g₁ * localNorm f xk1 v := by
    rw [hv_norm, hf.hasPosDefHessian.localDualNorm_sq xk g₁]
    exact hf.hasPosDefHessian.inner_le_localDualNorm_mul_localNorm xk1 g₁ v
  have hsq : (localNorm f xk v ^ 2) ^ 2 ≤ localDualNorm f xk1 g₁ ^ 2 * localNorm f xk1 v ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (sq_nonneg _) hcs 2
  have hγ_le : γ * localDualNorm f xk1 g₁ ^ 2 ≤ localNorm f xk v ^ 2 := by
    rw [hv_norm]; exact hγ.localDualNorm_sq_ge k
  have hmul : γ * (localNorm f xk v ^ 2) ^ 2 ≤ localNorm f xk v ^ 2 * localNorm f xk1 v ^ 2 :=
    (mul_le_mul_of_nonneg_left hsq hγ.pos.le).trans <| by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hγ_le (sq_nonneg _)
  have hγ_norm : γ * localNorm f xk v ^ 2 ≤ localNorm f xk1 v ^ 2 := by nlinarith
  have hupper := localNorm_rnStep_sq_le_one_add_rnTheta hf hM xk v
  rw [← hxk1] at hupper
  exact le_of_mul_le_mul_right (hγ_norm.trans hupper) hv_pos

/-- Theorem 3 (`\label{th:superlinear}`, `UN.tex`, lines 508–514, proof lines 1796–1810):
for `IsLocalHolderSmoothQ f q M_q` (`0 < M_q`) and `HasBoundedHessianChange f (rnSeq f q M_q x₀) γ`,
Root Newton satisfies
`‖∇f(x_{k+1})‖_{x_{k+1}}^* ≤ (2 / γ) * (9 * M_q)^{1/(q - 1)} * ‖∇f(x_k)‖_{x_k}^{* (2 - 1/(q - 1))}`
for every `k : ℕ` (unconditionally for any valid `γ > 0`). -/
theorem IsLocalHolderSmoothQ.localDualNorm_rnSeq_succ_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q γ : ℝ} (hf : IsLocalHolderSmoothQ f q M_q)
    (hM : 0 < M_q) (x₀ : EuclideanSpace ℝ (Fin d))
    (hγ : HasBoundedHessianChange f (rnSeq f q M_q x₀) γ) (k : ℕ) :
    localDualNorm f (rnSeq f q M_q x₀ (k + 1)) (gradient f (rnSeq f q M_q x₀ (k + 1))) ≤
      (2 / γ) * (9 * M_q) ^ (1 / (q - 1)) *
        localDualNorm f (rnSeq f q M_q x₀ k) (gradient f (rnSeq f q M_q x₀ k)) ^
          (2 - 1 / (q - 1)) := by
  let xk := rnSeq f q M_q x₀ k; let xk1 := rnSeq f q M_q x₀ (k + 1)
  have hq1 : 0 < q - 1 := by linarith [hf.q_ge_two]
  have hγ_pos : 0 < γ := hγ.pos
  by_cases hg1 : gradient f xk1 = 0
  · change localDualNorm f xk1 (gradient f xk1) ≤ _
    rw [hg1, localDualNorm_zero]; positivity [localDualNorm_nonneg f xk (gradient f xk)]
  · have htight := hf.localDualNorm_rnSeq_succ_le_stepsize hM x₀ hγ k
    have hγ_le := boundedHessianChange_gamma_le_one_add_rnTheta hf hM x₀ hγ hg1
    have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
    have h1θ_pos : 0 < 1 + rnTheta f q M_q xk := by linarith [rnTheta_nonneg f q hM.le xk]
    have hsqrt_le_1θ : Real.sqrt γ ≤ 1 + rnTheta f q M_q xk :=
      (Real.sqrt_le_sqrt (by nlinarith [rnTheta_nonneg f q hM.le xk])).trans_eq
        (Real.sqrt_sq h1θ_pos.le)
    have hcoef_le : 2 * rnStepsize f q M_q xk / Real.sqrt γ ≤ 2 / γ := by
      rw [rnStepsize_def]
      have hden : γ ≤ (1 + rnTheta f q M_q xk) * Real.sqrt γ := by
        simpa [Real.mul_self_sqrt hγ_pos.le] using
          mul_le_mul_of_nonneg_right hsqrt_le_1θ hsqrt_pos.le
      calc 2 * (1 / (1 + rnTheta f q M_q xk)) / Real.sqrt γ
          = 2 / ((1 + rnTheta f q M_q xk) * Real.sqrt γ) := by
            field_simp [h1θ_pos.ne', hsqrt_pos.ne']
        _ ≤ 2 / γ := div_le_div_of_nonneg_left zero_le_two hγ_pos hden
    have hrest_nn : 0 ≤ (9 * M_q) ^ (1 / (q - 1)) *
        localDualNorm f xk (gradient f xk) ^ (2 - 1 / (q - 1)) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (localDualNorm_nonneg _ _ _) _)
    have hcomp := mul_le_mul_of_nonneg_right hcoef_le hrest_nn
    dsimp only [xk, xk1] at htight hcomp ⊢; linarith [htight, hcomp]

end SuperlinearRate

/-! ### Theorem 4: Global convergence rate of Root Newton -/

section GlobalRate

variable {d : ℕ}

/-- Theorem 4 (`\label{th:global}`, `UN.tex`, lines 529–537, proof lines 1812–1815), with the
repaired `γ⁻¹` factor inherited from `\label{le:one_step_to_rate}`: under
`IsLocalHolderSmoothQ f q M_q` (`0 < M_q`), `HasBoundedLevelSet f x₀ D`, and
`HasBoundedHessianChange f (rnSeq f q M_q x₀) γ`, for every `1 ≤ k`,
`f (rnSeq f q M_q x₀ k) - f x_star ≤`
`9 * M_q * D ^ q * (4 * γ⁻¹ * (q - 1)) ^ (q - 1) / k ^ (q - 1) +`
`‖∇f(x₀)‖_{x₀}^* * D * exp(-k / 4)`. -/
theorem IsLocalHolderSmoothQ.suboptimality_rnSeq_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q M_q D γ : ℝ}
    {x₀ x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f x₀ D)
    (hγ : HasBoundedHessianChange f (rnSeq f q M_q x₀) γ) (hk : 1 ≤ k) :
    f (rnSeq f q M_q x₀ k) - f x_star ≤
      9 * M_q * D ^ q * (4 * γ⁻¹ * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) +
        localDualNorm f x₀ (gradient f x₀) * D * Real.exp (-(k : ℝ) / 4) := by
  let c₅ : ℝ := (1 / 2 : ℝ) * (1 / (9 * M_q)) ^ (1 / (q - 1))
  have hq1 : 0 < q - 1 := by linarith [hf.q_ge_two]
  have hc₅ : 0 < c₅ := by dsimp [c₅]; positivity
  have hD' : HasBoundedLevelSet f (rnSeq f q M_q x₀ 0) D := by simpa [rnSeq_zero] using hD
  have hsub := (hf.hasOneStepDecrease_rnSeq hM x₀).suboptimality_le hf.hasPosDefHessian hmin hD' hγ
    hk hf.q_ge_two hc₅
  rw [rnSeq_zero] at hsub; refine hsub.trans_eq ?_
  have hc₅_pow : c₅ ^ (q - 1) = (1 / 2 : ℝ) ^ (q - 1) * (1 / (9 * M_q)) := by
    dsimp [c₅]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hq1.ne', Real.rpow_one]
  have hγ_pos : 0 < γ := hγ.pos
  have hnum_pow : (4 * γ⁻¹ * (q - 1)) ^ (q - 1) =
      (2 : ℝ) ^ (q - 1) * (2 * γ⁻¹ * (q - 1)) ^ (q - 1) := by
    rw [show 4 * γ⁻¹ * (q - 1) = 2 * (2 * γ⁻¹ * (q - 1)) by ring,
      Real.mul_rpow zero_le_two (by positivity)]
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have h2_inv : ((1 / 2 : ℝ) ^ (q - 1))⁻¹ = (2 : ℝ) ^ (q - 1) := by
    rw [one_div, Real.inv_rpow (by positivity), inv_inv]
  rw [hc₅_pow, hnum_pow, ← h2_inv]
  have h2ne : (1 / 2 : ℝ) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hMne : 9 * M_q ≠ 0 := by positivity
  have hkne : (k : ℝ) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
  field_simp [h2ne, hMne, hkne]

/-- Genuine-carrier counterexample to the un-inverted `γ` numerator in `\label{th:global}`
(`UN.tex`, line 533, `arXiv:2405.18926v2`): on `EuclideanSpace ℝ (Fin 1)`, `f(z) = (1 / 2) ‖z‖ ^ 2`
(`IsLocalHolderSmoothQ f 2 10`) with minimizer `x_star = 0`, exact initial level-set diameter
`D = levelSetDiam f x₀ = 2` (`x₀ = e₀`), and `γ = 1 / 1000`, all hypotheses of `\label{th:global}`
hold along `rnSeq f 2 10 x₀`, while at `k = 16` the formula with `4 * γ * (q - 1)` in the numerator
is strictly less than `f (rnSeq f 2 10 x₀ k) - f x_star`. -/
theorem exists_counterexample_theorem_four_gamma_numerator :
    ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x₀ x_star : EuclideanSpace ℝ (Fin d)) (k : ℕ) (q M_q D γ : ℝ),
      IsLocalHolderSmoothQ f q M_q ∧ 0 < M_q ∧ IsMinOn f Set.univ x_star ∧
      D = levelSetDiam f x₀ ∧ HasBoundedLevelSet f x₀ D ∧
      HasBoundedHessianChange f (rnSeq f q M_q x₀) γ ∧ 1 ≤ k ∧
      9 * M_q * D ^ q * (4 * γ * (q - 1)) ^ (q - 1) / (k : ℝ) ^ (q - 1) +
        localDualNorm f x₀ (gradient f x₀) * D * Real.exp (-(k : ℝ) / 4) <
        f (rnSeq f q M_q x₀ k) - f x_star := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hf_grad : ∀ y, gradient f y = y := fun y ↦ (gradHessian_half_norm_sq y).1
  have hf_ln : ∀ y v, localNorm f y v = ‖v‖ := fun y v ↦ by
    rw [localNorm_def, (gradHessian_half_norm_sq y).2, opNormCLM_id]
  have hf_ldn : ∀ y g, localDualNorm f y g = ‖g‖ := fun y g ↦ by
    rw [localDualNorm_def, (gradHessian_half_norm_sq y).2, dualOpNormCLM_id]
  have hf_holder2 : IsLocalHessianHolder f 0 10 := by
    refine isLocalHessianHolder_iff.mpr
      ⟨hasPosDefHessian_half_norm_sq, ⟨le_rfl, zero_le_one⟩, by norm_num, fun x y h ↦ ?_⟩
    rw [(gradHessian_half_norm_sq x).2, (gradHessian_half_norm_sq y).2,
      ContinuousLinearMap.id_apply, sub_self, localDualNorm_zero]
    positivity [localNorm_nonneg f x (x - y), localNorm_nonneg f x h]
  have hf_q : IsLocalHolderSmoothQ f 2 10 := isLocalHolderSmoothQ_iff.mpr
    ⟨2, 0, Or.inl rfl, (isLocalHolderSmooth_two f 0 10).mpr hf_holder2, by norm_num⟩
  have hmin : IsMinOn f Set.univ 0 := fun y _ ↦ by
    change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2
    rw [norm_zero]; nlinarith [sq_nonneg ‖y‖]
  have hD : HasBoundedLevelSet f e₀ 2 := by
    rw [hasBoundedLevelSet_iff]; refine ⟨by norm_num, fun y hy z hz ↦ ?_⟩
    rw [mem_initialLevelSet_iff, show f e₀ = 1 / 2 by simp [f, he₀_norm]] at hy hz
    have hy_le : ‖y‖ ≤ 1 := by dsimp only [f] at hy; nlinarith [norm_nonneg y]
    have hz_le : ‖z‖ ≤ 1 := by dsimp only [f] at hz; nlinarith [norm_nonneg z]
    rw [hf_ln]; linarith [norm_sub_le y z]
  have hD_eq : (2 : ℝ) = levelSetDiam f e₀ := by
    have hge : 2 ≤ levelSetDiam f e₀ := by
      have hpair := (hasBoundedLevelSet_levelSetDiam hD.bddAbove_localLevelDiamSet).localNorm_sub_le
        (self_mem_initialLevelSet f e₀) (mem_initialLevelSet_iff.mpr (by simp [f] : f (-e₀) ≤ f e₀))
      rw [hf_ln, sub_neg_eq_add, ← two_smul ℝ e₀, norm_smul, he₀_norm] at hpair
      norm_num at hpair; exact hpair
    linarith [hD.levelSetDiam_le]
  have hγ : HasBoundedHessianChange f (rnSeq f 2 10 e₀) (1 / 1000) := by
    rw [hasBoundedHessianChange_iff]; refine ⟨by norm_num, fun k ↦ ?_⟩
    rw [hf_ldn, hf_ldn]; nlinarith [sq_nonneg ‖gradient f (rnSeq f 2 10 e₀ (k + 1))‖]
  have hrn_step : ∀ k : ℕ, rnSeq f 2 10 e₀ k = ((90 / 91 : ℝ) ^ k) • e₀ := fun k ↦ by
    induction k with
    | zero => simp [rnSeq_zero]
    | succ m ih =>
      rw [rnSeq_succ, ih, rnStep_def, rnStepsize_def, rnTheta_def]
      have hθ : (9 * (10 : ℝ)) ^ (1 / (2 - 1 : ℝ)) *
          localDualNorm f (((90 / 91 : ℝ) ^ m) • e₀)
            (gradient f (((90 / 91 : ℝ) ^ m) • e₀)) ^ ((2 - 2) / (2 - 1) : ℝ) = 90 := by norm_num
      have hnd : newtonDir f (((90 / 91 : ℝ) ^ m) • e₀) = ((90 / 91 : ℝ) ^ m) • e₀ := by
        rw [newtonDir_def, hf_grad, (gradHessian_half_norm_sq _).2, invCLM_id,
          ContinuousLinearMap.id_apply]
      rw [hθ, hnd, smul_smul, ← sub_smul]; congr 1; ring
  refine ⟨1, f, e₀, 0, 16, 2, 10, 2, 1 / 1000, hf_q, by norm_num, hmin, hD_eq, hD, hγ,
    by decide, ?_⟩
  have hexp4 : (3 / 2 : ℝ) ^ 8 ≤ Real.exp 4 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    calc (3 / 2 : ℝ) ^ 8 ≤ (Real.exp (1 / 2 : ℝ)) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp_neg4 : Real.exp (-(16 : ℝ) / 4) ≤ 256 / 6561 := by
    rw [show -(16 : ℝ) / 4 = -4 by norm_num, Real.exp_neg]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < (3 / 2) ^ 8) hexp4
    norm_num at hinv; exact hinv
  rw [hf_ldn, hf_grad, he₀_norm,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one, Real.rpow_two, hrn_step 16]
  have hf16 : f (((90 / 91 : ℝ) ^ 16) • e₀) - f 0 = (1 / 2 : ℝ) * ((90 / 91 : ℝ) ^ 16) ^ 2 := by
    dsimp only [f]
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity), norm_zero]; ring
  rw [hf16]; norm_num at *; linarith

end GlobalRate

end Papers.arxiv_2405_18926

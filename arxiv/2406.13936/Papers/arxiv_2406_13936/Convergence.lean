module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Tsz-Kit Lau, Weijian Li, Chenwei Xu,
   Han Liu, Mladen Kolar, "Communication-Efficient Adaptive Batch Size Strategies for
   Distributed Local Gradient Methods", arXiv:2406.13936 (v2), https://arxiv.org/abs/2406.13936v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13936.DescentAndDrift
public import Papers.arxiv_2406_13936.StochasticMinibatch

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence Guarantees for Adaptive Local Gradient Methods (`arXiv:2406.13936v2`, Section 5)

This module formalizes the main convergence theorems (Theorems 1–3), their Appendix B.2 proofs,
the analytical
threshold trade-off in Remark 1, and unconditional end-to-end instantiations on the concrete
multi-worker adaptive finite-sum Local SGD process from `StochasticMinibatch.lean` for Tim Tsz-Kit
Lau, Weijian Li, Chenwei Xu, Han Liu, and Mladen Kolar, *Communication-Efficient Adaptive Batch
Size Strategies for Distributed Local Gradient Methods* (`arXiv:2406.13936v2`).

## Main declarations

* `Papers.arxiv_2406_13936.conv_strong_convex_of_step`,
  `Papers.arxiv_2406_13936.conv_strong_convex`:
  Theorem 1, establishing non-asymptotic exponential convergence
  under $\mu$-strong convexity ($\mu > 0$) and $L$-smoothness.
* `Papers.arxiv_2406_13936.strongConvexOn_zero_iff_convexOn`,
  `Papers.arxiv_2406_13936.conv_convex_of_step`,
  `Papers.arxiv_2406_13936.conv_convex`:
  Theorem 2, establishing $\mathcal{O}(L(H M + \eta^2) \|x_0 - x^\star\|^2
  / K)$ ergodic convergence under convexity ($\mu = 0$).
* `Papers.arxiv_2406_13936.conv_nonconvex_of_step`,
  `Papers.arxiv_2406_13936.conv_nonconvex`:
  Theorem 3, establishing $\mathcal{O}(L(H M + \eta^2)(F(x_0) - F^\star)
  / K)$ stationarity convergence for general smooth nonconvex objectives.
* `Papers.arxiv_2406_13936.eta_complexity_strictMonoOn`,
  `Papers.arxiv_2406_13936.eta_batchCeil_antitoneOn`:
  Remark 1 (`main_batch_local.tex:960-962`) monotonicity trade-off in the norm-test parameter
  $\eta > 0$.
* `Papers.arxiv_2406_13936.concrete_conv_strong_convex`,
  `Papers.arxiv_2406_13936.concrete_conv_convex`,
  `Papers.arxiv_2406_13936.concrete_conv_nonconvex`:
  unconditional multi-worker convergence guarantees ($d = 2, M = 2, H = 2, n = 3, \eta = 1/2$) with
  strictly positive stochastic minibatch variance and inter-worker consensus drift.

## Source correspondence

* Section 5 & Appendix B.2 (`main_batch_local.tex:926-934, 1455-1478`),
  `\label{thm:conv_strong_cvx}`: `conv_strong_convex_of_step`, `conv_strong_convex`.
* Section 5 & Appendix B.2 (`main_batch_local.tex:939-946, 1481-1483`),
  `\label{thm:conv_cvx}`: `strongConvexOn_zero_iff_convexOn`, `conv_convex_of_step`, `conv_convex`.
* Section 5 & Appendix B.2 (`main_batch_local.tex:948-955, 1486-1498`),
  `\label{thm:conv_noncvx}`: `conv_nonconvex_of_step`, `conv_nonconvex`.
* Section 5, Remark 1 (`main_batch_local.tex:960-962`): `eta_complexity_strictMonoOn`,
  `eta_batchCeil_antitoneOn`.

## Formalization Notes

In Theorem 1 (`\label{thm:conv_strong_cvx}`, `main_batch_local.tex:930-931`), `arXiv:2406.13936v2`
displays the exponential decay factor $\exp(-\frac{\mu K}{10 L (H M + \eta^2)})$, whereas the
one-step contraction factor in Lemma B.8 (`1 - \mu \alpha / 2` with $\alpha \le \frac{1}{10 L (H M
+ \eta^2)}$, cf. `main_batch_local.tex:1477`) yields denominator $20$ rather than $10$:
$\exp(-\frac{\mu K}{20 L (H M + \eta^2)})$. As proved in
`Papers.arxiv_2406_13936.not_conv_strong_convex_unrepaired_exponent`
(`StochasticMinibatch.lean`), the denominator-$10$ bound fails even up to arbitrary polylogarithmic
factors; `conv_strong_convex_of_step` and `conv_strong_convex` establish the sharp repaired rate
with explicit constant $100$ and zero hidden logarithmic factors (see
`README.md#formalization-notes`).
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2406_13936

/-! ### Section 1: Step-size domination, output-law reduction, and weighted gap telescoping -/

section Helpers

variable {d M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma step_le_descent_bound {H : ℕ} (hM : 0 < M) (hH : 0 < H) {L η : ℝ} (hL : 0 < L) :
    1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2)) ≤
      (M : ℝ) / (4 * L * ((M : ℝ) + η ^ 2)) := by
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hquad : (M : ℝ) + η ^ 2 ≤ (M : ℝ) * ((H : ℝ) * (M : ℝ) + η ^ 2) := by
    have hHM : (M : ℝ) ≤ (H : ℝ) * (M : ℝ) := le_mul_of_one_le_left (by positivity) hH1
    nlinarith [sq_nonneg η]
  nlinarith

private lemma step_le_nonconvex_bound {H : ℕ} (hM : 0 < M) (hH : 0 < H) {L η : ℝ} (hL : 0 < L) :
    1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2)) ≤
      (M : ℝ) / (2 * L * ((M : ℝ) + η ^ 2)) :=
  (step_le_descent_bound hM hH hL).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg η]))

private lemma integral_randomizedOutput_sub_uniform
    {H K : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hK : 0 < K) (hM : 0 < M)
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) :
    ∫ p, F (randomizedOutput (localSGDProcess H x₀ α g) p)
        ∂(P.prod (uniformOutputMeasure K M)) - F xStar =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        ((M : ℝ)⁻¹ * ∑ m : Fin M,
          ∫ ω, (F (localSGDProcess H x₀ α g k m ω) - F xStar) ∂P) := by
  rw [integral_randomizedOutput_uniform hK hM fun k m ↦
    integrable_obj_localSGDProcess hSmooth hTest k m]
  have hterm : ∀ (k : ℕ) (m : Fin M),
      ∫ ω, F (localSGDProcess H x₀ α g k m ω) ∂P =
        ∫ ω, (F (localSGDProcess H x₀ α g k m ω) - F xStar) ∂P + F xStar := fun k m ↦ by
    rw [integral_sub (integrable_obj_localSGDProcess hSmooth hTest k m) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_add_cancel]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp; ring

private lemma integral_randomizedOutput_sub_geometric
    {H K : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {η : Fin M → ℝ}
    {L r : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hK : 0 < K) (hM : 0 < M) (hr : 0 < r)
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : IsLocalSGDWithNormTest H x₀ α η F ℱ P g) :
    ∫ p, F (randomizedOutput (localSGDProcess H x₀ α g) p)
        ∂(P.prod (geometricOutputMeasure K M r)) - F xStar =
      (∑ k ∈ Finset.range K, r ^ (k + 1))⁻¹ * ∑ k ∈ Finset.range K,
        r ^ (k + 1) * ((M : ℝ)⁻¹ * ∑ m : Fin M,
          ∫ ω, (F (localSGDProcess H x₀ α g k m ω) - F xStar) ∂P) := by
  rw [integral_randomizedOutput_geometric hK hM hr fun k m ↦
    integrable_obj_localSGDProcess hSmooth hTest k m]
  set A : ℕ → ℝ := fun k ↦ (M : ℝ)⁻¹ * ∑ m : Fin M,
    ∫ ω, (F (localSGDProcess H x₀ α g k m ω) - F xStar) ∂P
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hSr_pos : 0 < ∑ k ∈ Finset.range K, r ^ k :=
    Finset.sum_pos (fun k _ ↦ pow_pos hr k) (Finset.nonempty_range_iff.mpr hK.ne')
  have hinner : ∀ k : ℕ,
      (∑ m : Fin M, ∫ ω, F (localSGDProcess H x₀ α g k m ω) ∂P) =
        (M : ℝ) * A k + (M : ℝ) * F xStar := fun k ↦ by
    have hterm : ∀ m : Fin M,
        ∫ ω, F (localSGDProcess H x₀ α g k m ω) ∂P =
          ∫ ω, (F (localSGDProcess H x₀ α g k m ω) - F xStar) ∂P + F xStar := fun m ↦ by
      rw [integral_sub (integrable_obj_localSGDProcess hSmooth hTest k m) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_add_cancel]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp only [A]
    rw [← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ k ∈ Finset.range K, r ^ k * ((M : ℝ) * A k)) =
      (M : ℝ) * ∑ k ∈ Finset.range K, r ^ k * A k := by
    simp_rw [mul_left_comm (r ^ _), ← Finset.mul_sum]
  have h2 : (∑ k ∈ Finset.range K, r ^ k * ((M : ℝ) * F xStar)) =
      ((M : ℝ) * ∑ k ∈ Finset.range K, r ^ k) * F xStar := by
    rw [← Finset.sum_mul]; ring
  rw [h1, h2]
  have hSr_ne : (∑ k ∈ Finset.range K, r ^ k) ≠ 0 := hSr_pos.ne'
  have hsimp : ((M : ℝ) * ∑ k ∈ Finset.range K, r ^ k)⁻¹ *
        ((M : ℝ) * (∑ k ∈ Finset.range K, r ^ k * A k) +
          ((M : ℝ) * ∑ k ∈ Finset.range K, r ^ k) * F xStar) - F xStar =
      (∑ k ∈ Finset.range K, r ^ k)⁻¹ * ∑ k ∈ Finset.range K, r ^ k * A k := by
    field_simp; ring
  rw [hsimp, ← weighted_avg_pow_succ_eq hr.ne' K A]

private lemma weighted_gap_le_of_strongConvex
    {H : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α η L μ : ℝ} {w : ℕ → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hH : 0 < H) (hη : η ∈ Set.Ioo 0 1) (hμ0 : 0 ≤ μ)
    (hSmooth : IsSmoothObjective L F xStar)
    (hStrong : StrongConvexOn Set.univ μ F)
    (hTest : IsLocalSGDWithNormTest H x₀ (fun _ ↦ α) (fun _ ↦ η) F ℱ P g)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2)))
    (hw : IsTauSlowIncreasing (H : ℝ) w) (K' : ℕ) :
    (1 / 10 : ℝ) * ∑ k ∈ Finset.range (K' + 1), w k *
        ((M : ℝ)⁻¹ * ∑ m : Fin M,
          ∫ ω, (F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω) - F xStar) ∂P) ≤
      ∑ k ∈ Finset.range (K' + 1), w k *
        ((1 - μ * α / 2) *
            (∫ ω, ‖virtualAvgProcess x₀ (fun _ ↦ α) g k ω - xStar‖ ^ 2 ∂P) / α -
          (∫ ω, ‖virtualAvgProcess x₀ (fun _ ↦ α) g (k + 1) ω - xStar‖ ^ 2 ∂P) / α) := by
  have hL : 0 < L := hSmooth.pos
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hα_slow : IsTauSlowDecreasing (H : ℝ) (fun _ ↦ α ^ 2) :=
    isTauSlowDecreasing_const (Nat.one_le_cast.mpr hH) (sq_pos_of_pos hα_pos)
  set A : ℕ → ℝ := fun k ↦ (M : ℝ)⁻¹ * ∑ m : Fin M,
    ∫ ω, (F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω) - F xStar) ∂P
  set Dr : ℕ → ℝ := fun k ↦ ∑ m : Fin M,
    ∫ ω, ‖localSGDProcess H x₀ (fun _ ↦ α) g k m ω -
      virtualAvgProcess x₀ (fun _ ↦ α) g k ω‖ ^ 2 ∂P
  set u : ℕ → ℝ := fun k ↦ ∫ ω, ‖virtualAvgProcess x₀ (fun _ ↦ α) g k ω - xStar‖ ^ 2 ∂P
  have hdr_sum : ∑ k ∈ Finset.range (K' + 1), w k * ((3 * L / (M : ℝ)) * Dr k) ≤
      (2 / 5 : ℝ) * ∑ k ∈ Finset.range (K' + 1), w k * A k := by
    have h1 := consensus_drift_weighted_sum hM hH hη hSmooth hTest (fun _ ↦ hα_pos.le)
      (fun _ ↦ hα_le) hα_slow hw K'
    have hL_swap : (3 * L / (M : ℝ)) * ∑ m : Fin M, ∑ k ∈ Finset.range (K' + 1),
          w k * ∫ ω, ‖localSGDProcess H x₀ (fun _ ↦ α) g k m ω -
            virtualAvgProcess x₀ (fun _ ↦ α) g k ω‖ ^ 2 ∂P =
        ∑ k ∈ Finset.range (K' + 1), w k * ((3 * L / (M : ℝ)) * Dr k) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Dr]
      simp_rw [Finset.mul_sum, mul_left_comm (w k)]
    rw [hL_swap] at h1
    refine h1.trans ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hgrad_le : (∑ m : Fin M,
          w k * ∫ ω, ‖gradient F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω)‖ ^ 2 ∂P) ≤
        w k * (2 * L * ∑ m : Fin M,
          ∫ ω, (F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω) - F xStar) ∂P) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hw.pos k).le
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have hsub_int : Integrable
          (fun ω ↦ F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω) - F xStar) P :=
        (integrable_obj_localSGDProcess hSmooth hTest k m).sub (integrable_const _)
      exact (integral_mono (integrable_norm_grad_sq_localSGDProcess hSmooth hTest k m)
        (hsub_int.const_mul (2 * L)) fun ω ↦ hSmooth.norm_gradient_sq_le _).trans_eq
        (integral_const_mul (2 * L) _)
    refine (mul_le_mul_of_nonneg_left hgrad_le (by positivity)).trans_eq ?_
    dsimp only [A]
    field_simp
  have hstep : ∀ k ∈ Finset.range (K' + 1),
      w k * ((1 / 2 : ℝ) * A k) ≤
        w k * ((1 - μ * α / 2) * u k / α - u (k + 1) / α) +
          w k * ((3 * L / (M : ℝ)) * Dr k) := by
    intro k _
    have hdesc := descent_strong_convex hM hμ0 hSmooth hStrong hTest hα_pos.le
      (hα_le.trans (step_le_descent_bound hM hH hL)) (k := k)
    change u (k + 1) ≤ (1 - μ * α / 2) * u k - (α / (2 * (M : ℝ))) *
      (∑ m : Fin M, ∫ ω, (F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω) - F xStar) ∂P) +
      (3 * L * α / (M : ℝ)) * Dr k at hdesc
    have hdiv := div_le_div_of_nonneg_right hdesc hα_pos.le
    have hrew : ((1 - μ * α / 2) * u k - (α / (2 * (M : ℝ))) *
          (∑ m : Fin M, ∫ ω, (F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω) - F xStar) ∂P) +
          (3 * L * α / (M : ℝ)) * Dr k) / α =
        (1 - μ * α / 2) * u k / α - (1 / 2 : ℝ) * A k + (3 * L / (M : ℝ)) * Dr k := by
      dsimp only [A]
      have hα_ne : α ≠ 0 := hα_pos.ne'
      field_simp
    rw [hrew] at hdiv
    have hk_le : (1 / 2 : ℝ) * A k ≤
        ((1 - μ * α / 2) * u k / α - u (k + 1) / α) + (3 * L / (M : ℝ)) * Dr k := by linarith
    exact (mul_le_mul_of_nonneg_left hk_le (hw.pos k).le).trans_eq (mul_add _ _ _)
  have hsum_step := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib] at hsum_step
  have hhalf : (∑ k ∈ Finset.range (K' + 1), w k * ((1 / 2 : ℝ) * A k)) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (K' + 1), w k * A k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

end Helpers

/-! ### Section 2: Theorem 1 ($\mu$-strongly convex exponential convergence) -/

section StrongConvex

variable {d M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Repaired Theorem 1 for the canonical constant step size
$\alpha = \frac{1}{10 L (H M + \eta^2)}$ (`\label{thm:conv_strong_cvx}`,
`main_batch_local.tex:926-934, 1455-1478`). For $d > 0$, `StrongConvexOn` and $L$-smoothness imply
$\mu \le L$, ensuring $1 - \mu \alpha / 2 > 0$ so `geometricOutputMeasure` is a valid probability
measure; the exponential rate has sharp denominator $20$ (cf.
`not_conv_strong_convex_unrepaired_exponent` and `README.md#formalization-notes`). -/
theorem conv_strong_convex_of_step
    {H K : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α η L μ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hM : 0 < M) (hH : 0 < H) (hK : 0 < K)
    (hη : η ∈ Set.Ioo 0 1) (hμ : 0 < μ)
    (hSmooth : IsSmoothObjective L F xStar)
    (hStrong : StrongConvexOn Set.univ μ F)
    (hα : α = 1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2)))
    (hTest : IsLocalSGDWithNormTest H x₀ (fun _ ↦ α) (fun _ ↦ η) F ℱ P g) :
    ∫ p, F (randomizedOutput (localSGDProcess H x₀ (fun _ ↦ α) g) p)
        ∂(P.prod (geometricOutputMeasure K M ((1 - μ * α / 2)⁻¹))) - F xStar ≤
      100 * L * ((H : ℝ) * (M : ℝ) + η ^ 2) *
        Real.exp (-μ * (K : ℝ) / (20 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))) *
        ‖x₀ - xStar‖ ^ 2 := by
  have hL : 0 < L := hSmooth.pos
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), fun h ↦ ?_⟩
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    simp at h0
  have hμL : μ ≤ L := hStrong.le_of_hasLipschitzGrad hSmooth.hasLipschitzGrad
  set D : ℝ := (H : ℝ) * (M : ℝ) + η ^ 2
  have hH1 : (1 : ℝ) ≤ H := Nat.one_le_cast.mpr hH
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hD_ge_H : (H : ℝ) ≤ D := by
    have hHM : (H : ℝ) ≤ (H : ℝ) * (M : ℝ) := le_mul_of_one_le_right (by positivity) hM1
    dsimp only [D]; nlinarith [sq_nonneg η]
  have hD_pos : 0 < D := by linarith
  have hα_pos : 0 < α := by rw [hα]; positivity
  set c : ℝ := μ * α / 2
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hc_le : c ≤ 1 / (2 * (H : ℝ) + 1) := by
    have h1 : c ≤ 1 / (20 * D) := by
      dsimp only [c]; rw [hα]
      have hdiv : μ / (20 * L * D) ≤ L / (20 * L * D) :=
        div_le_div_of_nonneg_right hμL (by positivity)
      have heq1 : μ * (1 / (10 * L * D)) / 2 = μ / (20 * L * D) := by field_simp; ring
      have heq2 : L / (20 * L * D) = 1 / (20 * D) := by field_simp
      linarith
    exact h1.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have h1mc_pos : 0 < 1 - c := by
    have : 1 / (2 * (H : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hr_pos : 0 < (1 - c)⁻¹ := inv_pos.mpr h1mc_pos
  have hw : IsTauSlowIncreasing (H : ℝ) (fun k ↦ (1 - c)⁻¹ ^ (k + 1)) :=
    isTauSlowIncreasing_inv_sub_pow_succ hH1 hc0 hc_le
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [integral_randomizedOutput_sub_geometric hK hM hr_pos hSmooth hTest]
  have hgap := weighted_gap_le_of_strongConvex hM hH hη hμ.le hSmooth hStrong hTest hα_pos
    (by rw [hα]) hw K'
  set u : ℕ → ℝ := fun k ↦ ∫ ω, ‖virtualAvgProcess x₀ (fun _ ↦ α) g k ω - xStar‖ ^ 2 ∂P
  have hu_nonneg : ∀ k, 0 ≤ u k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hu0 : u 0 = ‖x₀ - xStar‖ ^ 2 := by
    dsimp only [u]
    simp_rw [virtualAvgProcess_zero]
    rw [integral_const, probReal_univ, one_smul]
  have hc_eq : (μ / 2) * α = c := by dsimp only [c]; ring
  have hneg_eq : -(μ / 2) * α = -c := by dsimp only [c]; ring
  have hχα : (μ / 2) * α < 1 := by linarith
  rcases linear_recurrence_fixed_lr hu_nonneg hα_pos hχα 0 K' with ⟨hW_pos, hlin⟩
  dsimp only at hW_pos hlin
  simp_rw [hc_eq, hneg_eq, zero_mul, add_zero] at hW_pos hlin
  have hstep1 : (∑ k ∈ Finset.range (K' + 1), (1 - c)⁻¹ ^ (k + 1))⁻¹ *
        ∑ k ∈ Finset.range (K' + 1), (1 - c)⁻¹ ^ (k + 1) *
          ((M : ℝ)⁻¹ * ∑ m : Fin M,
            ∫ ω, (F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω) - F xStar) ∂P) ≤
      10 * ((u 0 / α) * Real.exp (-c * ((K' : ℝ) + 1))) := by
    have hmul := mul_le_mul_of_nonneg_left hgap
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (inv_nonneg.mpr hW_pos.le))
    have hLHS : 10 * (∑ k ∈ Finset.range (K' + 1), (1 - c)⁻¹ ^ (k + 1))⁻¹ *
        ((1 / 10 : ℝ) * ∑ k ∈ Finset.range (K' + 1), (1 - c)⁻¹ ^ (k + 1) *
          ((M : ℝ)⁻¹ * ∑ m : Fin M,
            ∫ ω, (F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω) - F xStar) ∂P)) =
        (∑ k ∈ Finset.range (K' + 1), (1 - c)⁻¹ ^ (k + 1))⁻¹ *
          ∑ k ∈ Finset.range (K' + 1), (1 - c)⁻¹ ^ (k + 1) *
            ((M : ℝ)⁻¹ * ∑ m : Fin M,
              ∫ ω, (F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω) - F xStar) ∂P) := by ring
    rw [hLHS, mul_assoc] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hlin (by norm_num : (0 : ℝ) ≤ 10))
  refine hstep1.trans_eq ?_
  have hexp : -c * ((K' : ℝ) + 1) = -μ * ((K' + 1 : ℕ) : ℝ) / (20 * L * D) := by
    dsimp only [c]; rw [hα]; push_cast; field_simp; ring
  rw [hu0, hexp, hα]
  field_simp; ring

/-- Repaired Theorem 1, existential step-size form (`\label{thm:conv_strong_cvx}`,
`main_batch_local.tex:926-934`): for some constant step size
$0 < \alpha \le \frac{1}{10 L (H M + \eta^2)}$, the geometrically weighted randomized output
achieves exponential convergence with exponent $-\frac{\mu K}{20 L (H M + \eta^2)}$. -/
theorem conv_strong_convex
    {H K : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {η L μ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hH : 0 < H) (hK : 0 < K)
    (hη : η ∈ Set.Ioo 0 1) (hμ : 0 < μ)
    (hSmooth : IsSmoothObjective L F xStar)
    (hStrong : StrongConvexOn Set.univ μ F)
    (hTest : ∀ α ∈ Set.Ioc 0 (1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))),
      IsLocalSGDWithNormTest H x₀ (fun _ ↦ α) (fun _ ↦ η) F ℱ P (g α)) :
    ∃ α ∈ Set.Ioc 0 (1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))),
      ∫ p, F (randomizedOutput (localSGDProcess H x₀ (fun _ ↦ α) (g α)) p)
          ∂(P.prod (geometricOutputMeasure K M ((1 - μ * α / 2)⁻¹))) - F xStar ≤
        100 * L * ((H : ℝ) * (M : ℝ) + η ^ 2) *
          Real.exp (-μ * (K : ℝ) / (20 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))) *
          ‖x₀ - xStar‖ ^ 2 := by
  have hL : 0 < L := hSmooth.pos
  set α_max : ℝ := 1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hα_max_pos : 0 < α_max := by dsimp only [α_max]; positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · set α : ℝ := min α_max (1 / μ)
    have hα_pos : 0 < α := lt_min hα_max_pos (one_div_pos.mpr hμ)
    have hα_mem : α ∈ Set.Ioc 0 α_max := ⟨hα_pos, min_le_left _ _⟩
    refine ⟨α, hα_mem, ?_⟩
    have hμα : μ * α ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right α_max (1 / μ)) hμ.le).trans_eq
        (mul_one_div_cancel hμ.ne')
    have hr_pos : 0 < (1 - μ * α / 2)⁻¹ := inv_pos.mpr (by linarith)
    rw [integral_randomizedOutput_sub_geometric hK hM hr_pos hSmooth (hTest α hα_mem)]
    have hsub : ∀ (k : ℕ) (m : Fin M) (ω : Ω),
        F (localSGDProcess H x₀ (fun _ ↦ α) (g α) k m ω) - F xStar = 0 := fun k m ω ↦ by
      rw [Subsingleton.elim (localSGDProcess H x₀ (fun _ ↦ α) (g α) k m ω) xStar, sub_self]
    have hx0 : ‖x₀ - xStar‖ ^ 2 = 0 := by
      rw [Subsingleton.elim x₀ xStar, sub_self, norm_zero, sq, mul_zero]
    simp_rw [hsub, integral_zero, Finset.sum_const_zero, mul_zero, Finset.sum_const_zero, mul_zero,
      hx0, mul_zero]
    exact le_rfl
  · have hα_mem : α_max ∈ Set.Ioc 0 α_max := ⟨hα_max_pos, le_rfl⟩
    exact ⟨α_max, hα_mem,
      conv_strong_convex_of_step hd hM hH hK hη hμ hSmooth hStrong rfl (hTest α_max hα_mem)⟩

end StrongConvex

/-! ### Section 3: Theorem 2 (convex $\mathcal{O}(1/K)$ convergence, $\mu = 0$) -/

section Convex

variable {d M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Equivalence between `StrongConvexOn Set.univ 0 F` ($\mu = 0$ in Assumption 2) and standard
convexity `ConvexOn ℝ Set.univ F`. -/
theorem strongConvexOn_zero_iff_convexOn {F : EuclideanSpace ℝ (Fin d) → ℝ} :
    StrongConvexOn Set.univ 0 F ↔ ConvexOn ℝ Set.univ F := by
  constructor
  · intro h
    refine ⟨h.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h2 := h.2 hx hy ha hb hab
    simpa only [zero_div, zero_mul, mul_zero, sub_zero] using h2
  · intro h
    refine ⟨h.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simpa only [zero_div, zero_mul, mul_zero, sub_zero] using h.2 hx hy ha hb hab

/-- Theorem 2 for the canonical constant step size
$\alpha = \frac{1}{10 L (H M + \eta^2)}$ (`\label{thm:conv_cvx}`,
`main_batch_local.tex:939-946, 1481-1483`). -/
theorem conv_convex_of_step
    {H K : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α η L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hH : 0 < H) (hK : 0 < K) (hη : η ∈ Set.Ioo 0 1)
    (hSmooth : IsSmoothObjective L F xStar)
    (hStrong : StrongConvexOn Set.univ 0 F)
    (hα : α = 1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2)))
    (hTest : IsLocalSGDWithNormTest H x₀ (fun _ ↦ α) (fun _ ↦ η) F ℱ P g) :
    ∫ p, F (randomizedOutput (localSGDProcess H x₀ (fun _ ↦ α) g) p)
        ∂(P.prod (uniformOutputMeasure K M)) - F xStar ≤
      (100 * L * ((H : ℝ) * (M : ℝ) + η ^ 2) / (K : ℝ)) * ‖x₀ - xStar‖ ^ 2 := by
  have hL : 0 < L := hSmooth.pos
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hw : IsTauSlowIncreasing (H : ℝ) (fun _ ↦ (1 : ℝ)) :=
    isTauSlowIncreasing_const (Nat.one_le_cast.mpr hH) zero_lt_one
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [integral_randomizedOutput_sub_uniform hK hM hSmooth hTest]
  have hgap := weighted_gap_le_of_strongConvex hM hH hη le_rfl hSmooth hStrong hTest hα_pos
    (by rw [hα]) hw K'
  simp_rw [one_mul, zero_mul, zero_div, sub_zero, one_mul] at hgap
  set u : ℕ → ℝ := fun k ↦ ∫ ω, ‖virtualAvgProcess x₀ (fun _ ↦ α) g k ω - xStar‖ ^ 2 ∂P
  have hu_nonneg : ∀ k, 0 ≤ u k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hu0 : u 0 = ‖x₀ - xStar‖ ^ 2 := by
    dsimp only [u]
    simp_rw [virtualAvgProcess_zero]
    rw [integral_const, probReal_univ, one_smul]
  have hsub := sublinear_recurrence_fixed_lr hu_nonneg hα_pos 0 K'
  simp_rw [zero_mul, add_zero] at hsub
  have hK_pos : (0 : ℝ) < ((K' + 1 : ℕ) : ℝ) := by positivity
  have hcast : ((K' : ℝ) + 1) = ((K' + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at hsub
  have hmul := mul_le_mul_of_nonneg_left hgap
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (inv_nonneg.mpr hK_pos.le))
  have hLHS : 10 * (((K' + 1 : ℕ) : ℝ))⁻¹ *
      ((1 / 10 : ℝ) * ∑ k ∈ Finset.range (K' + 1),
        ((M : ℝ)⁻¹ * ∑ m : Fin M,
          ∫ ω, (F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω) - F xStar) ∂P)) =
      (((K' + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (K' + 1),
        ((M : ℝ)⁻¹ * ∑ m : Fin M,
          ∫ ω, (F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω) - F xStar) ∂P) := by ring
  rw [hLHS, mul_assoc] at hmul
  refine (hmul.trans (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 10))).trans_eq ?_
  rw [hu0, hα]
  field_simp; ring

/-- Theorem 2, existential step-size form (`\label{thm:conv_cvx}`,
`main_batch_local.tex:939-946`): under `StrongConvexOn Set.univ 0 F`, there exists a constant step
size $0 < \alpha \le \frac{1}{10 L (H M + \eta^2)}$ achieving the $\mathcal{O}(1/K)$ ergodic rate
with explicit constant $100$. -/
theorem conv_convex
    {H K : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {η L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hH : 0 < H) (hK : 0 < K) (hη : η ∈ Set.Ioo 0 1)
    (hSmooth : IsSmoothObjective L F xStar)
    (hStrong : StrongConvexOn Set.univ 0 F)
    (hTest : ∀ α ∈ Set.Ioc 0 (1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))),
      IsLocalSGDWithNormTest H x₀ (fun _ ↦ α) (fun _ ↦ η) F ℱ P (g α)) :
    ∃ α ∈ Set.Ioc 0 (1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))),
      ∫ p, F (randomizedOutput (localSGDProcess H x₀ (fun _ ↦ α) (g α)) p)
          ∂(P.prod (uniformOutputMeasure K M)) - F xStar ≤
        (100 * L * ((H : ℝ) * (M : ℝ) + η ^ 2) / (K : ℝ)) * ‖x₀ - xStar‖ ^ 2 := by
  have hL : 0 < L := hSmooth.pos
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set α_max : ℝ := 1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))
  have hα_mem : α_max ∈ Set.Ioc 0 α_max := ⟨by dsimp only [α_max]; positivity, le_rfl⟩
  exact ⟨α_max, hα_mem,
    conv_convex_of_step hM hH hK hη hSmooth hStrong rfl (hTest α_max hα_mem)⟩

/-- Convenience specialization of `conv_convex_of_step` formulated directly under
`ConvexOn ℝ Set.univ F`. -/
theorem conv_convex_of_convexOn
    {H K : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α η L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hH : 0 < H) (hK : 0 < K) (hη : η ∈ Set.Ioo 0 1)
    (hSmooth : IsSmoothObjective L F xStar)
    (hConv : ConvexOn ℝ Set.univ F)
    (hα : α = 1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2)))
    (hTest : IsLocalSGDWithNormTest H x₀ (fun _ ↦ α) (fun _ ↦ η) F ℱ P g) :
    ∫ p, F (randomizedOutput (localSGDProcess H x₀ (fun _ ↦ α) g) p)
        ∂(P.prod (uniformOutputMeasure K M)) - F xStar ≤
      (100 * L * ((H : ℝ) * (M : ℝ) + η ^ 2) / (K : ℝ)) * ‖x₀ - xStar‖ ^ 2 :=
  conv_convex_of_step hM hH hK hη hSmooth (strongConvexOn_zero_iff_convexOn.mpr hConv) hα hTest

end Convex

/-! ### Section 4: Theorem 3 (smooth nonconvex $\mathcal{O}(1/K)$ stationarity convergence) -/

section Nonconvex

variable {d M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Theorem 3 for the canonical constant step size
$\alpha = \frac{1}{10 L (H M + \eta^2)}$ (`\label{thm:conv_noncvx}`,
`main_batch_local.tex:948-955, 1486-1498`), with explicit constant $600 / 13$. -/
theorem conv_nonconvex_of_step
    {H K : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {α η L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hH : 0 < H) (hK : 0 < K) (hη : η ∈ Set.Ioo 0 1)
    (hSmooth : IsSmoothObjective L F xStar)
    (hα : α = 1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2)))
    (hTest : IsLocalSGDWithNormTest H x₀ (fun _ ↦ α) (fun _ ↦ η) F ℱ P g) :
    ∫ p, ‖gradient F (randomizedOutput (localSGDProcess H x₀ (fun _ ↦ α) g) p)‖ ^ 2
        ∂(P.prod (uniformOutputMeasure K M)) ≤
      ((600 / 13 : ℝ) * L * ((H : ℝ) * (M : ℝ) + η ^ 2) / (K : ℝ)) * (F x₀ - F xStar) := by
  have hL : 0 < L := hSmooth.pos
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hα_le : α ≤ 1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2)) := by rw [hα]
  have hα_slow : IsTauSlowDecreasing (H : ℝ) (fun _ ↦ α ^ 2) :=
    isTauSlowDecreasing_const (Nat.one_le_cast.mpr hH) (sq_pos_of_pos hα_pos)
  have hw : IsTauSlowIncreasing (H : ℝ) (fun _ ↦ (1 : ℝ)) :=
    isTauSlowIncreasing_const (Nat.one_le_cast.mpr hH) zero_lt_one
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [integral_randomizedOutput_uniform (φ := fun y ↦ ‖gradient F y‖ ^ 2) hK hM fun k m ↦
    integrable_norm_grad_sq_localSGDProcess hSmooth hTest k m]
  set G_avg : ℕ → ℝ := fun k ↦ (M : ℝ)⁻¹ * ∑ m : Fin M,
    ∫ ω, ‖gradient F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω)‖ ^ 2 ∂P
  set Dr : ℕ → ℝ := fun k ↦ ∑ m : Fin M,
    ∫ ω, ‖localSGDProcess H x₀ (fun _ ↦ α) g k m ω -
      virtualAvgProcess x₀ (fun _ ↦ α) g k ω‖ ^ 2 ∂P
  set v : ℕ → ℝ := fun k ↦ 4 * ∫ ω, (F (virtualAvgProcess x₀ (fun _ ↦ α) g k ω) - F xStar) ∂P
  have hv_nonneg : ∀ k, 0 ≤ v k := fun k ↦
    mul_nonneg (by norm_num) (integral_nonneg fun ω ↦ sub_nonneg.mpr (hSmooth.fstar_le _))
  have hv0 : v 0 = 4 * (F x₀ - F xStar) := by
    dsimp only [v]
    simp_rw [virtualAvgProcess_zero]
    rw [integral_const, probReal_univ, one_smul]
  have hdr_sum : ∑ k ∈ Finset.range (K' + 1), (2 * L ^ 2 / (M : ℝ)) * Dr k ≤
      (2 / 15 : ℝ) * ∑ k ∈ Finset.range (K' + 1), G_avg k := by
    have hcd := consensus_drift_weighted_sum hM hH hη hSmooth hTest (fun _ ↦ hα_pos.le)
      (fun _ ↦ hα_le) hα_slow hw K'
    simp_rw [one_mul] at hcd
    have hmul := mul_le_mul_of_nonneg_left hcd (show 0 ≤ 2 * L / 3 by positivity)
    have hL_eq : (2 * L / 3) * ((3 * L / (M : ℝ)) * ∑ m : Fin M, ∑ k ∈ Finset.range (K' + 1),
          ∫ ω, ‖localSGDProcess H x₀ (fun _ ↦ α) g k m ω -
            virtualAvgProcess x₀ (fun _ ↦ α) g k ω‖ ^ 2 ∂P) =
        ∑ k ∈ Finset.range (K' + 1), (2 * L ^ 2 / (M : ℝ)) * Dr k := by
      rw [Finset.sum_comm, ← mul_assoc]
      have hc1 : (2 * L / 3) * (3 * L / (M : ℝ)) = 2 * L ^ 2 / (M : ℝ) := by field_simp
      rw [hc1, Finset.mul_sum]
    have hR_eq : (2 * L / 3) * ((1 / (5 * L * (M : ℝ))) * ∑ m : Fin M,
          ∑ k ∈ Finset.range (K' + 1),
            ∫ ω, ‖gradient F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω)‖ ^ 2 ∂P) =
        (2 / 15 : ℝ) * ∑ k ∈ Finset.range (K' + 1), G_avg k := by
      rw [Finset.sum_comm, ← mul_assoc]
      have hc2 : (2 * L / 3) * (1 / (5 * L * (M : ℝ))) = (2 / 15 : ℝ) * (M : ℝ)⁻¹ := by
        field_simp; norm_num
      rw [hc2, mul_assoc, Finset.mul_sum]
    rwa [hL_eq, hR_eq] at hmul
  have hstep : ∀ k ∈ Finset.range (K' + 1),
      G_avg k ≤ (v k / α - v (k + 1) / α) + (2 * L ^ 2 / (M : ℝ)) * Dr k := by
    intro k _
    have hdesc := descent_nonconvex hM hSmooth hTest hα_pos.le
      (hα_le.trans (step_le_nonconvex_bound hM hH hL)) (k := k)
    have hvk : ∀ j : ℕ, ∫ ω, F (virtualAvgProcess x₀ (fun _ ↦ α) g j ω) ∂P =
        v j / 4 + F xStar := fun j ↦ by
      dsimp only [v]
      rw [integral_sub (integrable_obj_virtualAvgProcess hSmooth hTest j) (integrable_const _),
        integral_const, probReal_univ, one_smul]
      ring
    rw [hvk (k + 1), hvk k] at hdesc
    have hsub : v (k + 1) / 4 ≤ v k / 4 - (α / 4) * G_avg k +
        (L ^ 2 * α / (2 * (M : ℝ))) * Dr k := by
      dsimp only [G_avg, Dr] at hdesc ⊢
      have hg_eq : (α / (4 * (M : ℝ))) * (∑ m : Fin M,
            ∫ ω, ‖gradient F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω)‖ ^ 2 ∂P) =
          (α / 4) * ((M : ℝ)⁻¹ * ∑ m : Fin M,
            ∫ ω, ‖gradient F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω)‖ ^ 2 ∂P) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 4 / α by positivity)
    have hα_ne : α ≠ 0 := hα_pos.ne'
    have hL_id : (4 / α) * (v (k + 1) / 4) = v (k + 1) / α := by field_simp
    have hR_id : (4 / α) * (v k / 4 - (α / 4) * G_avg k +
          (L ^ 2 * α / (2 * (M : ℝ))) * Dr k) =
        v k / α - G_avg k + (2 * L ^ 2 / (M : ℝ)) * Dr k := by field_simp; ring
    rw [hL_id, hR_id] at hmul
    linarith
  have hsum_step := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib] at hsum_step
  have h13 : (13 / 15 : ℝ) * ∑ k ∈ Finset.range (K' + 1), G_avg k ≤
      ∑ k ∈ Finset.range (K' + 1), (v k / α - v (k + 1) / α) := by linarith
  have hsub_rec := sublinear_recurrence_fixed_lr hv_nonneg hα_pos 0 K'
  simp_rw [zero_mul, add_zero] at hsub_rec
  have hK_pos : (0 : ℝ) < ((K' + 1 : ℕ) : ℝ) := by positivity
  have hcast : ((K' : ℝ) + 1) = ((K' + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hcast] at hsub_rec
  have hLHS_rew : (((K' + 1 : ℕ) * M : ℝ)⁻¹) * ∑ k ∈ Finset.range (K' + 1), ∑ m : Fin M,
        ∫ ω, ‖gradient F (localSGDProcess H x₀ (fun _ ↦ α) g k m ω)‖ ^ 2 ∂P =
      (((K' + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (K' + 1), G_avg k := by
    dsimp only [G_avg]
    rw [← Finset.mul_sum]
    field_simp
  rw [hLHS_rew]
  have hmul := mul_le_mul_of_nonneg_left h13
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 13) (inv_nonneg.mpr hK_pos.le))
  have hcancel : (15 / 13 : ℝ) * (((K' + 1 : ℕ) : ℝ))⁻¹ *
      ((13 / 15 : ℝ) * ∑ k ∈ Finset.range (K' + 1), G_avg k) =
      (((K' + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (K' + 1), G_avg k := by ring
  rw [hcancel, mul_assoc] at hmul
  refine (hmul.trans (mul_le_mul_of_nonneg_left hsub_rec
    (by norm_num : (0 : ℝ) ≤ 15 / 13))).trans_eq ?_
  rw [hv0, hα]
  field_simp; ring

/-- Theorem 3, existential step-size form (`\label{thm:conv_noncvx}`,
`main_batch_local.tex:948-955`): for any $L$-smooth objective, there exists a constant step size
$0 < \alpha \le \frac{1}{10 L (H M + \eta^2)}$ achieving $\mathbb{E}\|\nabla F(x_{\mathrm{out}})\|^2
\le \frac{600 L (H M + \eta^2)}{13 K} (F(x_0) - F^\star)$. -/
theorem conv_nonconvex
    {H K : ℕ} {x₀ xStar : EuclideanSpace ℝ (Fin d)} {η L : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : ℝ → ℕ → Fin M → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hH : 0 < H) (hK : 0 < K) (hη : η ∈ Set.Ioo 0 1)
    (hSmooth : IsSmoothObjective L F xStar)
    (hTest : ∀ α ∈ Set.Ioc 0 (1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))),
      IsLocalSGDWithNormTest H x₀ (fun _ ↦ α) (fun _ ↦ η) F ℱ P (g α)) :
    ∃ α ∈ Set.Ioc 0 (1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))),
      ∫ p, ‖gradient F (randomizedOutput (localSGDProcess H x₀ (fun _ ↦ α) (g α)) p)‖ ^ 2
          ∂(P.prod (uniformOutputMeasure K M)) ≤
        ((600 / 13 : ℝ) * L * ((H : ℝ) * (M : ℝ) + η ^ 2) / (K : ℝ)) * (F x₀ - F xStar) := by
  have hL : 0 < L := hSmooth.pos
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set α_max : ℝ := 1 / (10 * L * ((H : ℝ) * (M : ℝ) + η ^ 2))
  have hα_mem : α_max ∈ Set.Ioc 0 α_max := ⟨by dsimp only [α_max]; positivity, le_rfl⟩
  exact ⟨α_max, hα_mem, conv_nonconvex_of_step hM hH hK hη hSmooth rfl (hTest α_max hα_mem)⟩

end Nonconvex

/-! ### Section 5: Remark 1 (convergence-vs-batch-size trade-off in $\eta$) -/

section EtaTradeoff

/-- Remark 1 (`main_batch_local.tex:960-962`): for $L > 0$, the convergence complexity factor
$\eta \mapsto L (H M + \eta^2)$ is strictly increasing on $(0, \infty)$, so smaller $\eta > 0$
strictly tightens the iteration-complexity factor in Theorems 1–3. -/
theorem eta_complexity_strictMonoOn (H M : ℕ) {L : ℝ} (hL : 0 < L) :
    StrictMonoOn (fun η : ℝ ↦ L * ((H : ℝ) * (M : ℝ) + η ^ 2)) (Set.Ioi 0) := by
  intro η₁ hη₁ η₂ _ hlt
  have h1 : 0 < η₁ := hη₁
  have hsq : η₁ ^ 2 < η₂ ^ 2 := pow_lt_pow_left₀ hlt h1.le two_ne_zero
  exact mul_lt_mul_of_pos_left (by linarith) hL

/-- Remark 1 (`main_batch_local.tex:960-962`): for variance proxy $V \ge 0$ and squared gradient
norm $G^2 > 0$, the adaptive batch-size ceiling $\eta \mapsto \lceil V / (\eta^2 G^2) \rceil$ is
antitone on $(0, \infty)$ ($0 < \eta_1 \le \eta_2 \implies \lceil V / (\eta_2^2 G^2) \rceil \le
\lceil V / (\eta_1^2 G^2) \rceil$). -/
theorem eta_batchCeil_antitoneOn {V gSq : ℝ} (hV : 0 ≤ V) (hgSq : 0 < gSq) :
    AntitoneOn (fun η : ℝ ↦ Nat.ceil (V / (η ^ 2 * gSq))) (Set.Ioi 0) := by
  intro η₁ hη₁ η₂ _ hle
  have h1 : 0 < η₁ := hη₁
  have hsq : η₁ ^ 2 ≤ η₂ ^ 2 := pow_le_pow_left₀ h1.le hle 2
  exact Nat.ceil_mono (div_le_div_of_nonneg_left hV (by positivity)
    (mul_le_mul_of_nonneg_right hsq hgSq.le))

end EtaTradeoff

/-! ### Section 6: End-to-end concrete multi-worker instantiations ($d = M = H = 2$, $n = 3$) -/

section ConcreteInstantiations

/-- Canonical constant-step-size Local SGD gradient process on `ConcreteSampleSpace` at
$\alpha = \frac{1}{10 L (H M + \eta^2)} = \frac{2}{85}$ ($d = M = H = 2$, $n = 3$, $L = 1$,
$\eta = 1/2$). -/
noncomputable abbrev concreteCanonicalGrad :
    ℕ → Fin 2 → ConcreteSampleSpace → EuclideanSpace ℝ (Fin 2) :=
  concreteGradProcess (fun _ ↦ (2 / 85 : ℝ)) concreteInit

private lemma concrete_canonical_step_eq :
    (2 / 85 : ℝ) = 1 / (10 * 1 * (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) + (1 / 2 : ℝ) ^ 2)) := by
  norm_num

/-- End-to-end concrete instantiation of Theorem 1 (`conv_strong_convex_of_step`) on the two-worker,
two-local-step adaptive finite-sum Local SGD process ($d = 2, M = 2, H = 2, n = 3, L = \mu = 1,
\eta = 1/2, \alpha = 2/85$) from `StochasticMinibatch.lean`, witnessing simultaneously positive
stochastic minibatch variance ($1/6$), positive inter-worker consensus drift at local step $k = 1$,
and unconditional exponential decay $2125 \exp(-K / 85)$ for all $K \ge 1$. -/
theorem concrete_conv_strong_convex {K : ℕ} (hK : 0 < K) :
    ∫ ω, ‖concreteCanonicalGrad 0 0 ω - gradient concreteObjective
          (localSGDProcess 2 concreteInit (fun _ ↦ (2 / 85 : ℝ))
            concreteCanonicalGrad 0 0 ω)‖ ^ 2 ∂concreteMeasure = 1 / 6 ∧
    0 < ∫ ω, ‖localSGDProcess 2 concreteInit (fun _ ↦ (2 / 85 : ℝ))
          concreteCanonicalGrad 1 0 ω -
        virtualAvgProcess concreteInit (fun _ ↦ (2 / 85 : ℝ))
          concreteCanonicalGrad 1 ω‖ ^ 2 ∂concreteMeasure ∧
    ∫ p, concreteObjective
          (randomizedOutput
            (localSGDProcess 2 concreteInit (fun _ ↦ (2 / 85 : ℝ)) concreteCanonicalGrad) p)
        ∂(concreteMeasure.prod (geometricOutputMeasure K 2 (85 / 84))) -
        concreteObjective 0 ≤
      2125 * Real.exp (-(K : ℝ) / 85) := by
  refine ⟨concrete_grad_variance_zero _, concrete_consensus_drift_one_pos (by norm_num), ?_⟩
  have hconv := conv_strong_convex_of_step (by decide : 0 < 2) (by decide : 0 < 2)
    (by decide : 0 < 2) hK (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) zero_lt_one
    isSmoothObjective_concreteObjective strongConvexOn_one_concreteObjective
    concrete_canonical_step_eq (concrete_isLocalSGDWithNormTest _ concreteInit)
  have hr : (1 - 1 * (2 / 85 : ℝ) / 2)⁻¹ = 85 / 84 := by norm_num
  have hnorm : ‖concreteInit - 0‖ ^ 2 = 5 := by rw [sub_zero, norm_sq_concreteInit]
  have hexp_arg : -1 * (K : ℝ) / (20 * 1 * (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) + (1 / 2 : ℝ) ^ 2)) =
      -(K : ℝ) / 85 := by push_cast; ring
  rw [hr, hnorm, hexp_arg] at hconv
  exact hconv.trans_eq (by push_cast; ring)

/-- End-to-end concrete instantiation of Theorem 2 (`conv_convex_of_step`) on the two-worker
adaptive finite-sum Local SGD process ($d = 2, M = 2, H = 2, n = 3, L = 1, \mu = 0, \eta = 1/2,
\alpha = 2/85$), proving ergodic $\mathcal{O}(1/K)$ objective suboptimality $2125 / K$ alongside
positive variance and consensus drift for all $K \ge 1$. -/
theorem concrete_conv_convex {K : ℕ} (hK : 0 < K) :
    ∫ ω, ‖concreteCanonicalGrad 0 0 ω - gradient concreteObjective
          (localSGDProcess 2 concreteInit (fun _ ↦ (2 / 85 : ℝ))
            concreteCanonicalGrad 0 0 ω)‖ ^ 2 ∂concreteMeasure = 1 / 6 ∧
    0 < ∫ ω, ‖localSGDProcess 2 concreteInit (fun _ ↦ (2 / 85 : ℝ))
          concreteCanonicalGrad 1 0 ω -
        virtualAvgProcess concreteInit (fun _ ↦ (2 / 85 : ℝ))
          concreteCanonicalGrad 1 ω‖ ^ 2 ∂concreteMeasure ∧
    ∫ p, concreteObjective
          (randomizedOutput
            (localSGDProcess 2 concreteInit (fun _ ↦ (2 / 85 : ℝ)) concreteCanonicalGrad) p)
        ∂(concreteMeasure.prod (uniformOutputMeasure K 2)) -
        concreteObjective 0 ≤
      2125 / (K : ℝ) := by
  refine ⟨concrete_grad_variance_zero _, concrete_consensus_drift_one_pos (by norm_num), ?_⟩
  have hconv := conv_convex_of_step (by decide : 0 < 2) (by decide : 0 < 2) hK
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) isSmoothObjective_concreteObjective
    strongConvexOn_zero_concreteObjective concrete_canonical_step_eq
    (concrete_isLocalSGDWithNormTest _ concreteInit)
  have hnorm : ‖concreteInit - 0‖ ^ 2 = 5 := by rw [sub_zero, norm_sq_concreteInit]
  rw [hnorm] at hconv
  exact hconv.trans_eq (by push_cast; ring)

/-- End-to-end concrete instantiation of Theorem 3 (`conv_nonconvex_of_step`) on the two-worker
adaptive finite-sum Local SGD process ($d = 2, M = 2, H = 2, n = 3, L = 1, \eta = 1/2,
\alpha = 2/85$), proving $\mathbb{E}\|\nabla F(x_{\mathrm{out}})\|^2 \le \frac{6375}{13 K}$
alongside positive variance and consensus drift for all $K \ge 1$. -/
theorem concrete_conv_nonconvex {K : ℕ} (hK : 0 < K) :
    ∫ ω, ‖concreteCanonicalGrad 0 0 ω - gradient concreteObjective
          (localSGDProcess 2 concreteInit (fun _ ↦ (2 / 85 : ℝ))
            concreteCanonicalGrad 0 0 ω)‖ ^ 2 ∂concreteMeasure = 1 / 6 ∧
    0 < ∫ ω, ‖localSGDProcess 2 concreteInit (fun _ ↦ (2 / 85 : ℝ))
          concreteCanonicalGrad 1 0 ω -
        virtualAvgProcess concreteInit (fun _ ↦ (2 / 85 : ℝ))
          concreteCanonicalGrad 1 ω‖ ^ 2 ∂concreteMeasure ∧
    ∫ p, ‖gradient concreteObjective
          (randomizedOutput
            (localSGDProcess 2 concreteInit (fun _ ↦ (2 / 85 : ℝ)) concreteCanonicalGrad) p)‖ ^ 2
        ∂(concreteMeasure.prod (uniformOutputMeasure K 2)) ≤
      (6375 / 13 : ℝ) / (K : ℝ) := by
  refine ⟨concrete_grad_variance_zero _, concrete_consensus_drift_one_pos (by norm_num), ?_⟩
  have hconv := conv_nonconvex_of_step (by decide : 0 < 2) (by decide : 0 < 2) hK
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) isSmoothObjective_concreteObjective
    concrete_canonical_step_eq (concrete_isLocalSGDWithNormTest _ concreteInit)
  have hgap0 : concreteObjective concreteInit - concreteObjective 0 = 5 / 2 := by
    rw [concreteObjective_eq, concreteObjective_eq, norm_sq_concreteInit, norm_zero]
    norm_num
  rw [hgap0] at hconv
  exact hconv.trans_eq (by push_cast; ring)

end ConcreteInstantiations

end Papers.arxiv_2406_13936

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Ashok Cutkosky, "Random
   Scaling and Momentum for Non-smooth Non-convex Optimization", arXiv:2405.09742 (v1),
   https://arxiv.org/abs/2405.09742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09742.ExpScalingVariance

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Algebraic, Measurability, and Martingale-Noise Lemmas for Exponentiated O2NC

This module provides the supporting algebraic, coordinate-splitting, and martingale-difference
noise lemmas used in the convergence analysis of Exponentiated O2NC
(`Algorithm \ref{alg:O2NC-exp-avg}` and `Appendix \ref{app:alg}`):
1. **Weighted telescoping and deterministic pairing bounds (`\eqref{eq:exp-1}`,
   `\eqref{eq:exp-2a}`, `\eqref{eq:exp-4a}`)**: exact telescoping of exponentially weighted
   sequences, alignment with `expO2NCComparator`, and quadratic regularizer cancellation.
2. **Coordinate-splitting expectations and joint measurability**: measurability of the coupled
   trajectory `(expO2NCIterate, expO2NCAction, expO2NCGrad)`, single-coordinate updates, and
   Fubini-style coordinate disintegration over `Measure.pi`.
3. **Martingale-difference noise variance bound (`\eqref{eq:exp-2b}`)**: conditional orthogonality
   of martingale gradient errors and the geometric `L^2` bound `σ * D * √(1 - β)`.

## Main declarations

- `expO2NCScaleMeasure`, `expO2NCNoiseMeasure`: `N`-fold product measures for scalings and noise.
- `expO2NCExtendScale`, `expO2NCExtendNoise`: padded extensions of finite `Fin N` trajectories.
- `sum_weighted_sub_add_tail`: exponentially weighted telescoping identity (`\eqref{eq:exp-1}`).
- `sum_comparator_inner_le`: deterministic gradient-comparator alignment (`\eqref{eq:exp-2a}`).
- `sum_regularizer_combine`: quadratic regularizer cancellation across rounds (`\eqref{eq:exp-4a}`).
- `integral_inner_noise_comparator_le`: martingale-difference noise bound (`\eqref{eq:exp-2b}`).

## Source correspondence

- `appendix/o2nc_proof.tex`: supporting derivations for equations `\eqref{eq:exp-1}`,
  `\eqref{eq:exp-2a}`, `\eqref{eq:exp-2b}`, and `\eqref{eq:exp-4a}` (`\label{app:alg}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

/-! ### Product-space and trajectory extension abbreviations -/

section ProductTrajectory

/-- Product of `N` i.i.d. unit exponential scaling distributions `Exp(1)`. -/
abbrev expO2NCScaleMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1

/-- Product of `N` i.i.d. stochastic gradient noise distributions `μZ`. -/
abbrev expO2NCNoiseMeasure {Z : Type*} [MeasurableSpace Z] (μZ : Measure Z) (N : ℕ) :
    Measure (Fin N → Z) :=
  Measure.pi fun _ : Fin N ↦ μZ

/-- Zero-padded extension of a finite `N`-step scaling vector `s : Fin N → ℝ` to `ℕ → ℝ`. -/
abbrev expO2NCExtendScale (N : ℕ) (s : Fin N → ℝ) (k : ℕ) : ℝ :=
  if hk : k < N then s ⟨k, hk⟩ else 0

/-- In-range evaluation of `expO2NCExtendScale`. -/
theorem expO2NCExtendScale_of_lt {N k : ℕ} (s : Fin N → ℝ) (hk : k < N) :
    expO2NCExtendScale N s k = s ⟨k, hk⟩ :=
  dite_eq_left_of_eq_true (eq_true hk)

/-- Default-padded extension of a finite `N`-step noise vector `z : Fin N → Z` to `ℕ → Z`. -/
abbrev expO2NCExtendNoise {Z : Type*} [Nonempty Z] (N : ℕ) (z : Fin N → Z) (k : ℕ) : Z :=
  if hk : k < N then z ⟨k, hk⟩ else Classical.arbitrary Z

/-- In-range evaluation of `expO2NCExtendNoise`. -/
theorem expO2NCExtendNoise_of_lt {Z : Type*} [Nonempty Z] {N k : ℕ} (z : Fin N → Z) (hk : k < N) :
    expO2NCExtendNoise N z k = z ⟨k, hk⟩ :=
  dite_eq_left_of_eq_true (eq_true hk)

end ProductTrajectory

/-! ### Algebraic telescoping and deterministic trajectory bounds -/

section DeterministicAlgebra

/-- Rewriting `β ^ (m - t)` as `β ^ (m + 1) * β ^ (-(t + 1 : ℤ))` for `t ≤ m` and `β ≠ 0`. -/
theorem pow_sub_eq_pow_succ_mul_zpow {β : ℝ} (hβ : β ≠ 0) {m t : ℕ} (htm : t ≤ m) :
    β ^ (m - t) = β ^ (m + 1) * β ^ (-(t + 1 : ℤ)) := by
  rw [zpow_neg, show (β ^ ((t + 1 : ℤ))) = β ^ (t + 1) by norm_cast,
    ← mul_inv_cancel_right₀ (pow_ne_zero (t + 1) hβ) (β ^ (m - t)), ← pow_add,
    show (m - t) + (t + 1) = m + 1 by omega]

private lemma sum_geom_Ico (β : ℝ) {t N : ℕ} (htN : t < N) :
    ∑ n ∈ Finset.Ico t N, β ^ (n - t) * (1 - β) = 1 - β ^ (N - t) := by
  have hreindex : ∑ n ∈ Finset.Ico t N, β ^ (n - t) * (1 - β) =
      (∑ k ∈ Finset.range (N - t), β ^ k) * (1 - β) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun n _ ↦ n - t) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Ico] at hn₁ hn₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨t + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hreindex]; linarith [geom_sum_mul β (N - t)]

private lemma sum_geom_Ico_succ (β : ℝ) {t N : ℕ} (htN : t < N) :
    ∑ n ∈ Finset.Ico t N, (1 - β) * β ^ (n + 1) = β ^ (t + 1) - β ^ (N + 1) := by
  have hfactor : ∑ n ∈ Finset.Ico t N, (1 - β) * β ^ (n + 1) =
      β ^ (t + 1) * ∑ n ∈ Finset.Ico t N, β ^ (n - t) * (1 - β) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have htn : t ≤ n := (Finset.mem_Ico.mp hn).1
    rw [show n + 1 = (t + 1) + (n - t) by omega, pow_add]; ring
  rw [hfactor, sum_geom_Ico β htN]
  calc β ^ (t + 1) * (1 - β ^ (N - t))
      = β ^ (t + 1) - β ^ (t + 1) * β ^ (N - t) := by ring
    _ = β ^ (t + 1) - β ^ ((t + 1) + (N - t)) := by rw [← pow_add]
    _ = β ^ (t + 1) - β ^ (N + 1) := by congr 2; omega

private lemma sum_triangular_swap (g : ℕ → ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1), g n t =
      ∑ t ∈ Finset.range N, ∑ n ∈ Finset.Ico t N, g n t := by
  let Tset := (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ p.2 ≤ p.1)
  have hlhs : ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1), g n t =
      ∑ p ∈ Tset, g p.1 p.2 := by
    simp only [Tset, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n < N := Finset.mem_range.mp hn
    have hfilt : (Finset.range N).filter (fun t ↦ t ≤ n) = Finset.range (n + 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.sum_filter, hfilt]
  have hrhs : ∑ t ∈ Finset.range N, ∑ n ∈ Finset.Ico t N, g n t =
      ∑ p ∈ Tset, g p.1 p.2 := by
    simp only [Tset, Finset.sum_filter, Finset.sum_product]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfilt : (Finset.range N).filter (fun n ↦ t ≤ n) = Finset.Ico t N := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← Finset.sum_filter, hfilt]
  rw [hlhs, hrhs]

/-- Exponentially weighted telescoping identity (`\eqref{eq:exp-1}`): splitting `f N - f 0`
into the triangular double sum with weights `β ^ (n - t) * (1 - β)` plus the boundary tail
with weights `β ^ (N - t)`. -/
theorem sum_weighted_sub_add_tail (f : ℕ → ℝ) (β : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        β ^ (n - t) * (1 - β) * (f (t + 1) - f t)) +
      ∑ t ∈ Finset.range N, β ^ (N - t) * (f (t + 1) - f t) = f N - f 0 := by
  rw [sum_triangular_swap (fun n t ↦ β ^ (n - t) * (1 - β) * (f (t + 1) - f t)) N]
  have h1 : ∑ t ∈ Finset.range N, ∑ n ∈ Finset.Ico t N,
        β ^ (n - t) * (1 - β) * (f (t + 1) - f t) =
      ∑ t ∈ Finset.range N, (1 - β ^ (N - t)) * (f (t + 1) - f t) :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [← Finset.sum_mul, sum_geom_Ico β (Finset.mem_range.mp ht)]
  rw [h1, ← Finset.sum_add_distrib]
  have h2 : ∑ t ∈ Finset.range N,
        ((1 - β ^ (N - t)) * (f (t + 1) - f t) + β ^ (N - t) * (f (t + 1) - f t)) =
      ∑ t ∈ Finset.range N, (f (t + 1) - f t) := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h2, Finset.sum_range_sub f N]

/-- Deterministic gradient-comparator alignment bound (`\eqref{eq:exp-2a}`) relating the
exponentially weighted inner products `⟪∇F(x_t), u_n⟫` to the output-distribution expected
gradient norms `‖∫ y, ∇F(y) ∂P_n‖`. -/
theorem sum_comparator_inner_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    {G D β : ℝ} {F : E → ℝ} (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 0 ≤ D) (xSeq : ℕ → E) (N : ℕ) :
    let u : ℕ → E := expO2NCComparator D β (fun t ↦ gradient F (xSeq t))
    ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        β ^ (n - t) * (1 - β) * ⟪gradient F (xSeq t), u n⟫_ℝ ≤
      -D * (∑ n ∈ Finset.range N, ‖∫ y : E, gradient F y ∂(expO2NCOutputDist xSeq β n)‖) +
        D * G / (1 - β) := by
  intro u
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hterm : ∀ n ∈ Finset.range N,
      ∑ t ∈ Finset.range (n + 1), β ^ (n - t) * (1 - β) * ⟪gradient F (xSeq t), u n⟫_ℝ ≤
        -D * ‖∫ y : E, gradient F y ∂(expO2NCOutputDist xSeq β n)‖ + D * G * β ^ (n + 1) := by
    intro n _
    have hpow_pos : 0 < 1 - β ^ (n + 1) :=
      sub_pos.mpr (pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero n))
    let v : E := ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t • gradient F (xSeq t)
    have hsum_eq : ∑ t ∈ Finset.range (n + 1),
          β ^ (n - t) * (1 - β) * ⟪gradient F (xSeq t), u n⟫_ℝ =
        (1 - β ^ (n + 1)) * ⟪v, u n⟫_ℝ := by
      have h1 : ∑ t ∈ Finset.range (n + 1),
            β ^ (n - t) * (1 - β) * ⟪gradient F (xSeq t), u n⟫_ℝ =
          (1 - β ^ (n + 1)) * ∑ t ∈ Finset.range (n + 1),
            ⟪expO2NCWeight β n t • gradient F (xSeq t), u n⟫_ℝ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [real_inner_smul_left,
          expO2NCWeight_of_le β (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
        field_simp [hpow_pos.ne']
      rw [h1, ← sum_inner]
    have hv_norm : ‖v‖ ≤ G := by
      calc ‖v‖ ≤ ∑ t ∈ Finset.range (n + 1), ‖expO2NCWeight β n t • gradient F (xSeq t)‖ :=
            norm_sum_le _ _
        _ = ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t * ‖gradient F (xSeq t)‖ :=
            Finset.sum_congr rfl fun t _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (expO2NCWeight_nonneg hβ0.le hβ1 n t)]
        _ ≤ ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t * G :=
            Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hG.norm_gradient_le hF _)
              (expO2NCWeight_nonneg hβ0.le hβ1 n t)
        _ = G := by rw [← Finset.sum_mul, sum_expO2NCWeight hβ0.le hβ1 n, one_mul]
    rw [hsum_eq, inner_expO2NCComparator,
      integral_expO2NCOutputDist xSeq hβ0.le hβ1 n (gradient F)]
    have hprod_le : D * β ^ (n + 1) * ‖v‖ ≤ D * β ^ (n + 1) * G :=
      mul_le_mul_of_nonneg_left hv_norm (mul_nonneg hD (pow_nonneg hβ0.le _))
    linarith [show (1 - β ^ (n + 1)) * (-D * ‖v‖) = -D * ‖v‖ + D * β ^ (n + 1) * ‖v‖ by ring,
      show -D * ‖v‖ + D * β ^ (n + 1) * G = -D * ‖v‖ + D * G * β ^ (n + 1) by ring]
  have hgeom_le : ∑ n ∈ Finset.range N, D * G * β ^ (n + 1) ≤ D * G / (1 - β) := by
    have hsum_pow : ∑ n ∈ Finset.range N, β ^ (n + 1) ≤ 1 / (1 - β) := by
      have h1 : (1 - β) * ∑ n ∈ Finset.range N, β ^ (n + 1) = β * (1 - β ^ N) := by
        have h2 : ∑ n ∈ Finset.range N, β ^ (n + 1) = β * ∑ n ∈ Finset.range N, β ^ n := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ']
        rw [h2]; have hg := geom_sum_mul β N; nlinarith
      rw [le_div_iff₀ h1β, mul_comm, h1]; linarith [mul_nonneg hβ0.le (pow_nonneg hβ0.le N)]
    calc ∑ n ∈ Finset.range N, D * G * β ^ (n + 1)
        = (D * G) * ∑ n ∈ Finset.range N, β ^ (n + 1) := by rw [← Finset.mul_sum]
      _ ≤ (D * G) * (1 / (1 - β)) := mul_le_mul_of_nonneg_left hsum_pow (mul_nonneg hD hG.nonneg)
      _ = D * G / (1 - β) := by ring
  calc ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        β ^ (n - t) * (1 - β) * ⟪gradient F (xSeq t), u n⟫_ℝ
      ≤ ∑ n ∈ Finset.range N,
          (-D * ‖∫ y : E, gradient F y ∂(expO2NCOutputDist xSeq β n)‖ +
            D * G * β ^ (n + 1)) := Finset.sum_le_sum hterm
    _ = -D * (∑ n ∈ Finset.range N, ‖∫ y : E, gradient F y ∂(expO2NCOutputDist xSeq β n)‖) +
          ∑ n ∈ Finset.range N, D * G * β ^ (n + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ -D * (∑ n ∈ Finset.range N, ‖∫ y : E, gradient F y ∂(expO2NCOutputDist xSeq β n)‖) +
          D * G / (1 - β) := by linarith

/-- Quadratic regularizer cancellation across all `N` rounds (`\eqref{eq:exp-4a}`) under the
schedule `μ_t = (24 * c * D / (1 - β)^2) * β^{-(t + 1)}` and comparator norm bound
`‖u_n‖ ≤ D`. -/
theorem sum_regularizer_combine
    {E : Type*} [NormedAddCommGroup E]
    {D c β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 0 < D) (hc : 0 ≤ c)
    (Δ u : ℕ → E) (hu : ∀ n : ℕ, ‖u n‖ ≤ D) (N : ℕ) :
    let α : ℝ := 1 - β
    let μ : ℕ → ℝ := fun t ↦ (24 * c * D / α ^ 2) * β ^ (-(t + 1 : ℤ))
    (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        α * β ^ (n + 1) * (-(μ t / 2) * ‖Δ t‖ ^ 2 + (μ t / 2) * ‖u n‖ ^ 2)) +
      ∑ t ∈ Finset.range N,
        β ^ (N + 1) * (-(μ t / 2) * ‖Δ t‖ ^ 2 + (μ t / 2) * ‖u (N - 1)‖ ^ 2) ≤
      -(12 * c * D / α ^ 2) * (∑ t ∈ Finset.range N, ‖Δ t‖ ^ 2) +
        (12 * c * D ^ 3 * N) / α ^ 2 := by
  intro α μ
  have hα : 0 < α := sub_pos.mpr hβ1
  have hμ_nn : ∀ t : ℕ, 0 ≤ μ t := fun t ↦ mul_nonneg (by positivity) (zpow_nonneg hβ0.le _)
  have hu_sq : ∀ n : ℕ, ‖u n‖ ^ 2 ≤ D ^ 2 := fun n ↦
    sq_le_sq' (by linarith [norm_nonneg (u n), hD]) (hu n)
  let q : ℕ → ℝ := fun t ↦ -(μ t / 2) * ‖Δ t‖ ^ 2 + (μ t / 2) * D ^ 2
  have hdouble_le : ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        α * β ^ (n + 1) * (-(μ t / 2) * ‖Δ t‖ ^ 2 + (μ t / 2) * ‖u n‖ ^ 2) ≤
      ∑ t ∈ Finset.range N, (β ^ (t + 1) - β ^ (N + 1)) * q t := by
    have hstep1 : ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
          α * β ^ (n + 1) * (-(μ t / 2) * ‖Δ t‖ ^ 2 + (μ t / 2) * ‖u n‖ ^ 2) ≤
        ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1), (α * β ^ (n + 1)) * q t := by
      refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hα.le (pow_nonneg hβ0.le _))
      dsimp only [q]
      linarith [mul_le_mul_of_nonneg_left (hu_sq n) (div_nonneg (hμ_nn t) zero_le_two)]
    refine hstep1.trans_eq ?_
    rw [sum_triangular_swap (fun n t ↦ (α * β ^ (n + 1)) * q t) N]
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [← Finset.sum_mul, sum_geom_Ico_succ β (Finset.mem_range.mp ht)]
  have htail_le : ∑ t ∈ Finset.range N,
        β ^ (N + 1) * (-(μ t / 2) * ‖Δ t‖ ^ 2 + (μ t / 2) * ‖u (N - 1)‖ ^ 2) ≤
      ∑ t ∈ Finset.range N, β ^ (N + 1) * q t := by
    refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ0.le _)
    dsimp only [q]
    linarith [mul_le_mul_of_nonneg_left (hu_sq (N - 1)) (div_nonneg (hμ_nn t) zero_le_two)]
  have hcancel : ∀ t : ℕ, β ^ (t + 1) * q t =
      -(12 * c * D / α ^ 2) * ‖Δ t‖ ^ 2 + 12 * c * D ^ 3 / α ^ 2 := fun t ↦ by
    have hzp : β ^ (-(t + 1 : ℤ)) = (β ^ (t + 1))⁻¹ := by
      rw [zpow_neg]; exact congrArg Inv.inv (by norm_cast)
    have hprod : β ^ (t + 1) * (μ t / 2) = 12 * c * D / α ^ 2 := by
      dsimp only [μ]; rw [hzp]
      calc β ^ (t + 1) * ((24 * c * D / α ^ 2) * (β ^ (t + 1))⁻¹ / 2)
          = (β ^ (t + 1) * (β ^ (t + 1))⁻¹) * (24 * c * D / α ^ 2 / 2) := by ring
        _ = 12 * c * D / α ^ 2 := by rw [mul_inv_cancel₀ (pow_ne_zero _ hβ0.ne')]; ring
    dsimp only [q]
    calc β ^ (t + 1) * (-(μ t / 2) * ‖Δ t‖ ^ 2 + (μ t / 2) * D ^ 2)
        = -(β ^ (t + 1) * (μ t / 2)) * ‖Δ t‖ ^ 2 + (β ^ (t + 1) * (μ t / 2)) * D ^ 2 := by ring
      _ = -(12 * c * D / α ^ 2) * ‖Δ t‖ ^ 2 + 12 * c * D ^ 3 / α ^ 2 := by rw [hprod]; ring
  calc (∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
          α * β ^ (n + 1) * (-(μ t / 2) * ‖Δ t‖ ^ 2 + (μ t / 2) * ‖u n‖ ^ 2)) +
        ∑ t ∈ Finset.range N,
          β ^ (N + 1) * (-(μ t / 2) * ‖Δ t‖ ^ 2 + (μ t / 2) * ‖u (N - 1)‖ ^ 2)
      ≤ ∑ t ∈ Finset.range N, ((β ^ (t + 1) - β ^ (N + 1)) * q t + β ^ (N + 1) * q t) := by
          rw [Finset.sum_add_distrib]; exact add_le_add hdouble_le htail_le
    _ = ∑ t ∈ Finset.range N, β ^ (t + 1) * q t := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ t ∈ Finset.range N, (-(12 * c * D / α ^ 2) * ‖Δ t‖ ^ 2 + 12 * c * D ^ 3 / α ^ 2) :=
          Finset.sum_congr rfl fun t _ ↦ hcancel t
    _ = -(12 * c * D / α ^ 2) * (∑ t ∈ Finset.range N, ‖Δ t‖ ^ 2) +
          (12 * c * D ^ 3 * N) / α ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]; ring

end DeterministicAlgebra

/-! ### Joint measurability and single-coordinate `Measure.pi` splitting -/

section CoordinateIndependence

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] : Nonempty α := by
  by_contra hne; rw [not_nonempty_iff] at hne
  have h1 := measure_univ (μ := ν)
  rw [Set.univ_eq_empty_iff.mpr hne, measure_empty] at h1; exact zero_ne_one h1

/-- Measurability of the real inner product `ω ↦ ⟪f ω, g ω⟫_ℝ` for measurable maps `f, g` into
a second-countable real inner product space. -/
theorem measurable_inner_pair {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] {f g : Ω → E} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω : Ω ↦ ⟪f ω, g ω⟫_ℝ) :=
  continuous_inner.measurable.comp (hf.prodMk hg)

/-- Joint measurability of `expO2NCIterate`, `expO2NCAction`, and `expO2NCGrad` at every step `t`
on the finite product space `(Fin N → ℝ) × (Fin N → Z)`. -/
theorem measurable_expO2NC_joint
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Z] [Nonempty Z]
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (gradEst : E → Z → E) (x₀ : E)
    (hoco : ∀ t : ℕ, Measurable (ocoStep t))
    (hgrad : Measurable (Function.uncurry gradEst)) (N : ℕ) (t : ℕ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      expO2NCIterate ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t) ∧
    Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      expO2NCAction ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t) ∧
    Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      expO2NCGrad ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t) := by
  have hs_m : ∀ k : ℕ, Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      expO2NCExtendScale N p.1 k) := fun k ↦ by
    dsimp only [expO2NCExtendScale]; by_cases hk : k < N
    · simp only [dite_eq_left_of_eq_true (eq_true hk)]
      exact (measurable_pi_apply (⟨k, hk⟩ : Fin N)).comp measurable_fst
    · simp [hk]
  have hz_m : ∀ k : ℕ, Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      expO2NCExtendNoise N p.2 k) := fun k ↦ by
    dsimp only [expO2NCExtendNoise]; by_cases hk : k < N
    · simp only [dite_eq_left_of_eq_true (eq_true hk)]
      exact (measurable_pi_apply (⟨k, hk⟩ : Fin N)).comp measurable_snd
    · simp [hk]
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      have hiter : Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
          expO2NCIterate ocoStep gradEst x₀
            (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t) := by
        cases t with
        | zero => simp only [expO2NCIterate_zero]; exact measurable_const
        | succ k =>
            simp_rw [expO2NCIterate_succ]
            exact (ih k (Nat.lt_succ_self k)).1.add
              ((hs_m k).smul (ih k (Nat.lt_succ_self k)).2.1)
      have hact : Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
          expO2NCAction ocoStep gradEst x₀
            (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t) := by
        simp_rw [expO2NCAction_def]; refine (hoco t).comp ?_
        rw [measurable_pi_iff]; intro i; simp only [expO2NCTrace_snd_apply]
        exact (ih i.1 i.2).2.2
      have hiter_succ : Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
          expO2NCIterate ocoStep gradEst x₀
            (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) (t + 1)) := by
        simp_rw [expO2NCIterate_succ]; exact hiter.add ((hs_m t).smul hact)
      have hgrad_t : Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
          expO2NCGrad ocoStep gradEst x₀
            (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t) := by
        simp_rw [expO2NCGrad_def]; exact hgrad.comp (hiter_succ.prodMk (hz_m t))
      exact ⟨hiter, hact, hgrad_t⟩

/-- Updating the `t`-th noise coordinate `w ⟨t, htN⟩` to `a` preserves all prior noise entries
`i < t`, the `t`-th action `Δ_t`, and the `(t + 1)`-st iterate `x_{t+1}`, while replacing `g_t`
by `gradEst x_{t+1} a`. -/
theorem expO2NC_update_z
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nonempty Z]
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (gradEst : E → Z → E) (x₀ : E)
    {N t : ℕ} (htN : t < N) (s : Fin N → ℝ) (w : Fin N → Z) (a : Z) :
    (∀ i < t, expO2NCExtendNoise N (Function.update w (⟨t, htN⟩ : Fin N) a) i =
      expO2NCExtendNoise N w i) ∧
    expO2NCIterate ocoStep gradEst x₀ (expO2NCExtendScale N s)
      (expO2NCExtendNoise N (Function.update w (⟨t, htN⟩ : Fin N) a)) (t + 1) =
      expO2NCIterate ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N w) (t + 1) ∧
    expO2NCAction ocoStep gradEst x₀ (expO2NCExtendScale N s)
      (expO2NCExtendNoise N (Function.update w (⟨t, htN⟩ : Fin N) a)) t =
      expO2NCAction ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N w) t ∧
    expO2NCGrad ocoStep gradEst x₀ (expO2NCExtendScale N s)
      (expO2NCExtendNoise N (Function.update w (⟨t, htN⟩ : Fin N) a)) t =
      gradEst (expO2NCIterate ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N w) (t + 1)) a := by
  have hlt : ∀ i < t, expO2NCExtendNoise N (Function.update w (⟨t, htN⟩ : Fin N) a) i =
      expO2NCExtendNoise N w i := by
    intro i hi; have hiN : i < N := hi.trans htN
    have hne : (⟨i, hiN⟩ : Fin N) ≠ ⟨t, htN⟩ := by
      intro h; have hval := congrArg Fin.val h; change i = t at hval; omega
    dsimp only [expO2NCExtendNoise]
    rw [dite_eq_left hiN, dite_eq_left hiN, Function.update_of_ne hne]
  have hiter : expO2NCIterate ocoStep gradEst x₀ (expO2NCExtendScale N s)
      (expO2NCExtendNoise N (Function.update w (⟨t, htN⟩ : Fin N) a)) (t + 1) =
      expO2NCIterate ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N w) (t + 1) :=
    expO2NCIterate_succ_congr ocoStep gradEst x₀ (fun _ _ ↦ rfl) hlt
  have hact : expO2NCAction ocoStep gradEst x₀ (expO2NCExtendScale N s)
      (expO2NCExtendNoise N (Function.update w (⟨t, htN⟩ : Fin N) a)) t =
      expO2NCAction ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N w) t :=
    expO2NCAction_congr_lt ocoStep gradEst x₀ fun i hi ↦ ⟨rfl, hlt i hi⟩
  have hz_t : expO2NCExtendNoise N (Function.update w (⟨t, htN⟩ : Fin N) a) t = a := by
    dsimp only [expO2NCExtendNoise]; rw [dite_eq_left htN, Function.update_self]
  refine ⟨hlt, hiter, hact, ?_⟩
  rw [expO2NCGrad_def, hz_t, hiter]

private lemma piFinSuccAbove_symm_eq_update {α : Type*} [MeasurableSpace α] {M : ℕ}
    (j₀ : Fin (M + 1)) (a₀ a : α) (u : Fin M → α) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ α) j₀).symm (a, u) =
      Function.update
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ α) j₀).symm (a₀, u)) j₀ a := by
  ext k; refine Fin.succAboveCases j₀ ?_ ?_ k
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  · intro i; simp [Fin.succAbove_ne j₀ i, MeasurableEquiv.piFinSuccAbove_symm_apply]

private lemma lintegral_pi_coord_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν]
    {N : ℕ} (j₀ : Fin N) {f : (Fin N → α) → ℝ≥0∞} (hf : Measurable f)
    {C : ℝ≥0∞} (hbound : ∀ w : Fin N → α, ∫⁻ a : α, f (Function.update w j₀ a) ∂ν ≤ C) :
    ∫⁻ w : Fin N → α, f w ∂(Measure.pi fun _ : Fin N ↦ ν) ≤ C := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure ν
  have : ∀ _ : Fin N, IsProbabilityMeasure ν := fun _ ↦ inferInstance
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 :=
    ⟨N - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j₀).ne')).symm⟩
  let a₀ : α := Classical.arbitrary α
  let μPi : Measure (Fin (M + 1) → α) := Measure.pi fun _ : Fin (M + 1) ↦ ν
  let μRest : Measure (Fin M → α) := Measure.pi fun _ : Fin M ↦ ν
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ α) j₀
  have he : MeasurePreserving e μPi (ν.prod μRest) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ν) j₀
  have hcomp : ∫⁻ w : Fin (M + 1) → α, f w ∂μPi =
      ∫⁻ p : α × (Fin M → α), f (e.symm p) ∂(ν.prod μRest) := by
    simpa [Function.comp_def] using (he.symm.lintegral_comp_emb e.symm.measurableEmbedding f).symm
  rw [hcomp, lintegral_prod_symm (fun p : α × (Fin M → α) ↦ f (e.symm p))
    (hf.comp e.symm.measurable).aemeasurable]
  calc ∫⁻ u : Fin M → α, ∫⁻ a : α, f (e.symm (a, u)) ∂ν ∂μRest
      ≤ ∫⁻ _u : Fin M → α, C ∂μRest := by
        refine lintegral_mono fun u ↦ ?_
        have heq : (fun a : α ↦ f (e.symm (a, u))) =
            fun a : α ↦ f (Function.update (e.symm (a₀, u)) j₀ a) :=
          funext fun a ↦ congrArg f (piFinSuccAbove_symm_eq_update j₀ a₀ a u)
        rw [heq]; exact hbound (e.symm (a₀, u))
    _ = C := by simp [measure_univ]

/-- Conditioning / disintegrating an `i.i.d.` product integral on `Fin N → α` along a single
coordinate `j₀ : Fin N`. -/
theorem integral_pi_coord_eq {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν]
    {N : ℕ} (j₀ : Fin N) {f : (Fin N → α) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : Fin N ↦ ν)) :
    ∫ w : Fin N → α, f w ∂(Measure.pi fun _ : Fin N ↦ ν) =
      ∫ w : Fin N → α, (∫ a : α, f (Function.update w j₀ a) ∂ν)
        ∂(Measure.pi fun _ : Fin N ↦ ν) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure ν
  have : ∀ _ : Fin N, IsProbabilityMeasure ν := fun _ ↦ inferInstance
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 :=
    ⟨N - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j₀).ne')).symm⟩
  let a₀ : α := Classical.arbitrary α
  let μPi : Measure (Fin (M + 1) → α) := Measure.pi fun _ : Fin (M + 1) ↦ ν
  let μRest : Measure (Fin M → α) := Measure.pi fun _ : Fin M ↦ ν
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ α) j₀
  have he : MeasurePreserving e μPi (ν.prod μRest) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ν) j₀
  have hf_prod : Integrable (fun p : α × (Fin M → α) ↦ f (e.symm p)) (ν.prod μRest) :=
    (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  have hinner_eq : ∀ (a : α) (u : Fin M → α),
      (∫ b : α, f (Function.update (e.symm (a, u)) j₀ b) ∂ν) =
        ∫ b : α, f (e.symm (b, u)) ∂ν := fun a u ↦ by
    refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
    have h1 := piFinSuccAbove_symm_eq_update j₀ a₀ a u
    have h2 := piFinSuccAbove_symm_eq_update j₀ a₀ b u
    dsimp only [e]; rw [h1, h2, Function.update_idem]
  have hlhs : ∫ w : Fin (M + 1) → α, f w ∂μPi =
      ∫ u : Fin M → α, (∫ b : α, f (e.symm (b, u)) ∂ν) ∂μRest := by
    simpa [Function.comp_def] using
      (he.symm.integral_comp e.symm.measurableEmbedding f).symm.trans (integral_prod_symm _ hf_prod)
  have hrhs : ∫ w : Fin (M + 1) → α, (∫ b : α, f (Function.update w j₀ b) ∂ν) ∂μPi =
      ∫ u : Fin M → α, (∫ b : α, f (e.symm (b, u)) ∂ν) ∂μRest := by
    let g : (Fin (M + 1) → α) → ℝ := fun w ↦ ∫ b : α, f (Function.update w j₀ b) ∂ν
    have hprod_eq : (fun p : α × (Fin M → α) ↦ g (e.symm p)) =
        fun p ↦ ∫ b : α, f (e.symm (b, p.2)) ∂ν := funext fun ⟨a, u⟩ ↦ hinner_eq a u
    have h2 : ∫ p : α × (Fin M → α), g (e.symm p) ∂(ν.prod μRest) =
        ∫ u : Fin M → α, (∫ b : α, f (e.symm (b, u)) ∂ν) ∂μRest := by
      rw [hprod_eq,
        integral_fun_snd (f := fun u : Fin M → α ↦ ∫ b : α, f (e.symm (b, u)) ∂ν)]
      simp [Measure.real]
    simpa [Function.comp_def] using
      (he.symm.integral_comp e.symm.measurableEmbedding g).symm.trans h2
  rw [hlhs, hrhs]

end CoordinateIndependence

/-! ### Martingale-difference noise variance bound (`\eqref{eq:exp-2b}`) -/

section MartingaleNoise

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  set m : ℝ := ∫ w, f w ∂μ
  have hsub : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ ((f ω) ^ 2 - 2 * m * f ω) + m ^ 2 :=
    funext fun _ ↦ by ring
  have h1 : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * m * f ω) μ := hf2.sub (hf.const_mul (2 * m))
  rw [hexpand, integral_add h1 (integrable_const (m ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul,
    integral_const, smul_eq_mul] at hsub
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hsub
  change 0 ≤ (∫ ω, (f ω) ^ 2 ∂μ) - 2 * m * m + m ^ 2 at hsub; linarith

/-- Nonnegative measurable functions with finite `lintegral` `≤ ENNReal.ofReal C` are Bochner
integrable with integral `≤ C`. -/
theorem integrable_of_lintegral_ofReal_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω)
    {C : ℝ} (hC_nn : 0 ≤ C) (hlint : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ C := by
  have hfin : HasFiniteIntegral f μ := by
    rw [HasFiniteIntegral]
    have hnorm : (fun ω ↦ (‖f ω‖ₑ : ℝ≥0∞)) = fun ω ↦ ENNReal.ofReal (f ω) :=
      funext fun ω ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn ω)]
    rw [hnorm]; exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hf_meas.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hf_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC_nn hlint

/-- Joint integrability of the squared `t`-th exponential scaling `(s_t) ^ 2` under
`(expO2NCScaleMeasure N).prod (expO2NCNoiseMeasure μZ N)` for `t < N`. -/
theorem integrable_sExt_sq {Z : Type*} [MeasurableSpace Z]
    {μZ : Measure Z} [IsProbabilityMeasure μZ] {N t : ℕ} (htN : t < N) :
    Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦ (expO2NCExtendScale N p.1 t) ^ 2)
      ((expO2NCScaleMeasure N).prod (expO2NCNoiseMeasure μZ N)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) := fun _ ↦ inferInstance
  have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have hs_eq : (fun p : (Fin N → ℝ) × (Fin N → Z) ↦ (expO2NCExtendScale N p.1 t) ^ 2) =
      fun p ↦ (p.1 ⟨t, htN⟩) ^ 2 :=
    funext fun _ ↦ by dsimp only [expO2NCExtendScale]; rw [dite_eq_left htN]
  rw [hs_eq]
  have hm : Measurable (fun s : Fin N → ℝ ↦ (s ⟨t, htN⟩) ^ 2) :=
    (measurable_pi_apply (⟨t, htN⟩ : Fin N)).pow_const 2
  have hpi : Integrable (fun s : Fin N → ℝ ↦ (s ⟨t, htN⟩) ^ 2) (expO2NCScaleMeasure N) := by
    refine (integrable_of_lintegral_ofReal_lt_top hm (fun _ ↦ sq_nonneg _)
      (C := 2) (by norm_num) ?_).1
    refine lintegral_pi_coord_le (⟨t, htN⟩ : Fin N) hm.ennreal_ofReal fun w ↦ ?_
    have hupd :
        (fun a : ℝ ↦ ENNReal.ofReal ((Function.update w (⟨t, htN⟩ : Fin N) a ⟨t, htN⟩) ^ 2)) =
        fun a : ℝ ↦ ENNReal.ofReal (a ^ 2) := funext fun a ↦ by rw [Function.update_self]
    rw [hupd, ← ofReal_integral_eq_lintegral_ofReal integrable_sq_expMeasure_one
      (Eventually.of_forall fun _ ↦ sq_nonneg _), integral_expMeasure_one_sq]
  exact hpi.comp_fst (expO2NCNoiseMeasure μZ N)

/-- Slicewise `L^2` bound `∫⁻ z, ‖g_t(s, z)‖^2 ∂μZ^N ≤ G^2 + σ^2` for any fixed scaling
vector `s`. -/
theorem grad_sq_slice_bound
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [Nonempty Z]
    {G σ : ℝ} {F : E → ℝ} {gradEst : E → Z → E} {μZ : Measure Z}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (x₀ : E) (hoco : ∀ k : ℕ, Measurable (ocoStep k))
    {N t : ℕ} (htN : t < N) (s : Fin N → ℝ) :
    ∫⁻ z : Fin N → Z,
      ENNReal.ofReal (‖expO2NCGrad ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N z) t‖ ^ 2)
      ∂(expO2NCNoiseMeasure μZ N) ≤
      ENNReal.ofReal (G ^ 2 + σ ^ 2) := by
  have hor := horacle; rw [hasStochasticGradOracle_def] at hor
  rcases hor with ⟨_, hμZ, hgrad_m, _, _, _, _⟩
  have hmeas_g : Measurable (fun z : Fin N → Z ↦
      ‖expO2NCGrad ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N z) t‖ ^ 2) :=
    (((measurable_expO2NC_joint ocoStep gradEst x₀ hoco hgrad_m N t).2.2.comp
      (measurable_const.prodMk measurable_id)).norm).pow_const 2
  refine lintegral_pi_coord_le (⟨t, htN⟩ : Fin N) hmeas_g.ennreal_ofReal fun w ↦ ?_
  have hupd_eq : (fun a : Z ↦ ENNReal.ofReal
      (‖expO2NCGrad ocoStep gradEst x₀ (expO2NCExtendScale N s)
          (expO2NCExtendNoise N (Function.update w (⟨t, htN⟩ : Fin N) a)) t‖ ^ 2)) =
      fun a : Z ↦ ENNReal.ofReal
        (‖gradEst (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N s) (expO2NCExtendNoise N w) (t + 1)) a‖ ^ 2) :=
    funext fun a ↦ by rw [(expO2NC_update_z ocoStep gradEst x₀ htN s w a).2.2.2]
  rw [hupd_eq]
  have hsq := horacle.integral_norm_sq_le hF hG
    (expO2NCIterate ocoStep gradEst x₀ (expO2NCExtendScale N s) (expO2NCExtendNoise N w) (t + 1))
  rw [← ofReal_integral_eq_lintegral_ofReal hsq.1 (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hsq.2

/-- Joint integrability and second-moment bound `𝔼[‖g_t‖^2] ≤ G^2 + σ^2` under
`(expO2NCScaleMeasure N).prod (expO2NCNoiseMeasure μZ N)`. -/
theorem grad_sq_joint_integrable
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [Nonempty Z]
    {G σ : ℝ} {F : E → ℝ} {gradEst : E → Z → E} {μZ : Measure Z}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (x₀ : E) (hoco : ∀ k : ℕ, Measurable (ocoStep k))
    {N t : ℕ} (htN : t < N) :
    let μJoint := (expO2NCScaleMeasure N).prod (expO2NCNoiseMeasure μZ N)
    Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ‖expO2NCGrad ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖ ^ 2) μJoint ∧
    ∫ p : (Fin N → ℝ) × (Fin N → Z),
      ‖expO2NCGrad ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖ ^ 2 ∂μJoint ≤
      G ^ 2 + σ ^ 2 := by
  intro μJoint
  have hor := horacle; rw [hasStochasticGradOracle_def] at hor
  rcases hor with ⟨hσ_nn, hμZ, hgrad_m, _, _, _, _⟩
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have hG_nn : 0 ≤ G := hG.nonneg
  have hmeas_g : Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ‖expO2NCGrad ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖ ^ 2) :=
    ((measurable_expO2NC_joint ocoStep gradEst x₀ hoco hgrad_m N t).2.2.norm).pow_const 2
  refine integrable_of_lintegral_ofReal_lt_top hmeas_g (fun _ ↦ sq_nonneg _) (by positivity) ?_
  rw [lintegral_prod _ hmeas_g.ennreal_ofReal.aemeasurable]
  calc ∫⁻ s : Fin N → ℝ, ∫⁻ z : Fin N → Z,
        ENNReal.ofReal (‖expO2NCGrad ocoStep gradEst x₀
          (expO2NCExtendScale N s) (expO2NCExtendNoise N z) t‖ ^ 2)
        ∂(expO2NCNoiseMeasure μZ N) ∂(expO2NCScaleMeasure N)
      ≤ ∫⁻ _s : Fin N → ℝ, ENNReal.ofReal (G ^ 2 + σ ^ 2) ∂(expO2NCScaleMeasure N) :=
          lintegral_mono fun s ↦ grad_sq_slice_bound hF hG horacle ocoStep x₀ hoco htN s
    _ = ENNReal.ofReal (G ^ 2 + σ ^ 2) := by simp [measure_univ]

private lemma noise_sq_slice_integrable_and_le
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [Nonempty Z]
    {G σ : ℝ} {F : E → ℝ} {gradEst : E → Z → E} {μZ : Measure Z}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (x₀ : E) (hoco : ∀ k : ℕ, Measurable (ocoStep k))
    {N t : ℕ} (htN : t < N) (s : Fin N → ℝ) :
    let err : (Fin N → Z) → E := fun z ↦
      gradient F (expO2NCIterate ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N z) (t + 1)) -
      expO2NCGrad ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N z) t
    Integrable (fun z : Fin N → Z ↦ ‖err z‖ ^ 2) (expO2NCNoiseMeasure μZ N) ∧
      ∫ z : Fin N → Z, ‖err z‖ ^ 2 ∂(expO2NCNoiseMeasure μZ N) ≤ σ ^ 2 := by
  intro err
  have hor := horacle; rw [hasStochasticGradOracle_def] at hor
  rcases hor with ⟨hσ_nn, hμZ, hgrad_m, _, _, _, hvar_le⟩
  have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have hG_nn : 0 ≤ G := hG.nonneg
  have hj := measurable_expO2NC_joint ocoStep gradEst x₀ hoco hgrad_m N
  have hmeas_err : Measurable err :=
    ((gradient_measurable_of_differentiable hF).comp
      ((hj (t + 1)).1.comp (measurable_const.prodMk measurable_id))).sub
      ((hj t).2.2.comp (measurable_const.prodMk measurable_id))
  have hmeas_g : Measurable (fun z : Fin N → Z ↦
      ‖expO2NCGrad ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N z) t‖ ^ 2) :=
    (((hj t).2.2.comp (measurable_const.prodMk measurable_id)).norm).pow_const 2
  have hg_int := (integrable_of_lintegral_ofReal_lt_top hmeas_g (fun _ ↦ sq_nonneg _)
    (by positivity) (grad_sq_slice_bound hF hG horacle ocoStep x₀ hoco htN s)).1
  have herr_int : Integrable (fun z : Fin N → Z ↦ ‖err z‖ ^ 2) (expO2NCNoiseMeasure μZ N) := by
    refine ((integrable_const (2 * G ^ 2)).add (hg_int.const_mul 2)).mono'
      (hmeas_err.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖err z‖ ≤ G + ‖expO2NCGrad ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N z) t‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (hG.norm_gradient_le hF _) _)
    have hnn_g : 0 ≤ ‖expO2NCGrad ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N z) t‖ := norm_nonneg _
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (G - ‖expO2NCGrad ocoStep gradEst x₀
      (expO2NCExtendScale N s) (expO2NCExtendNoise N z) t‖), norm_nonneg (err z)]
  refine ⟨herr_int, ?_⟩
  rw [integral_pi_coord_eq (⟨t, htN⟩ : Fin N) herr_int]
  have hinner_le : ∀ w : Fin N → Z,
      (∫ a : Z, ‖err (Function.update w (⟨t, htN⟩ : Fin N) a)‖ ^ 2 ∂μZ) ≤ σ ^ 2 := fun w ↦ by
    have hupd_eq : ∀ a : Z, err (Function.update w (⟨t, htN⟩ : Fin N) a) =
        gradient F (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N s) (expO2NCExtendNoise N w) (t + 1)) -
        gradEst (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N s) (expO2NCExtendNoise N w) (t + 1)) a := fun a ↦ by
      have hu := expO2NC_update_z ocoStep gradEst x₀ htN s w a
      dsimp only [err]; rw [hu.2.1, hu.2.2.2]
    simp_rw [hupd_eq]; exact hvar_le _
  calc ∫ w : Fin N → Z, (∫ a : Z, ‖err (Function.update w (⟨t, htN⟩ : Fin N) a)‖ ^ 2 ∂μZ)
        ∂(expO2NCNoiseMeasure μZ N)
      ≤ ∫ _w : Fin N → Z, σ ^ 2 ∂(expO2NCNoiseMeasure μZ N) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (integrable_const _) (Eventually.of_forall hinner_le)
    _ = σ ^ 2 := by rw [integral_const, probReal_univ, one_smul]

private lemma noise_inner_orthog_slice
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [Nonempty Z]
    {G σ : ℝ} {F : E → ℝ} {gradEst : E → Z → E} {μZ : Measure Z}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (x₀ : E) (hoco : ∀ k : ℕ, Measurable (ocoStep k))
    {N t₁ t₂ : ℕ} (ht₁N : t₁ < N) (ht₂N : t₂ < N) (hne : t₁ ≠ t₂) (s : Fin N → ℝ) :
    let err : ℕ → (Fin N → Z) → E := fun t z ↦
      gradient F (expO2NCIterate ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N z) (t + 1)) -
      expO2NCGrad ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N z) t
    ∫ z : Fin N → Z, ⟪err t₁ z, err t₂ z⟫_ℝ ∂(expO2NCNoiseMeasure μZ N) = 0 := by
  intro err
  have hor := horacle; rw [hasStochasticGradOracle_def] at hor
  rcases hor with ⟨_, hμZ, hgrad_m, hint_g, hunb_g, _, _⟩
  have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have horth_lt : ∀ {a b : ℕ} (haN : a < N) (hbN : b < N) (hab : a < b),
      ∫ z : Fin N → Z, ⟪err a z, err b z⟫_ℝ ∂(expO2NCNoiseMeasure μZ N) = 0 := by
    intro a b haN hbN hab
    have hj := measurable_expO2NC_joint ocoStep gradEst x₀ hoco hgrad_m N
    have hmeas_err : ∀ t : ℕ, Measurable (err t) := fun t ↦
      ((gradient_measurable_of_differentiable hF).comp
        ((hj (t + 1)).1.comp (measurable_const.prodMk measurable_id))).sub
        ((hj t).2.2.comp (measurable_const.prodMk measurable_id))
    have hint_ab : Integrable (fun z : Fin N → Z ↦ ⟪err a z, err b z⟫_ℝ)
        (expO2NCNoiseMeasure μZ N) := by
      refine (((noise_sq_slice_integrable_and_le hF hG horacle ocoStep x₀ hoco haN s).1.add
        (noise_sq_slice_integrable_and_le hF hG horacle ocoStep x₀ hoco hbN s).1).div_const
          2).mono'
        (measurable_inner_pair (hmeas_err a) (hmeas_err b)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs]; have hcs := abs_real_inner_le_norm (err a z) (err b z)
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖err a z‖ - ‖err b z‖)]
    rw [integral_pi_coord_eq (⟨b, hbN⟩ : Fin N) hint_ab]
    have hinner0 : ∀ w : Fin N → Z,
        (∫ ξ : Z, ⟪err a (Function.update w (⟨b, hbN⟩ : Fin N) ξ),
          err b (Function.update w (⟨b, hbN⟩ : Fin N) ξ)⟫_ℝ ∂μZ) = 0 := fun w ↦ by
      let y : E := expO2NCIterate ocoStep gradEst x₀
        (expO2NCExtendScale N s) (expO2NCExtendNoise N w) (b + 1)
      have ha_const : ∀ ξ : Z,
          err a (Function.update w (⟨b, hbN⟩ : Fin N) ξ) = err a w := fun ξ ↦ by
        have hub := expO2NC_update_z ocoStep gradEst x₀ hbN s w ξ
        have ha_z : expO2NCExtendNoise N (Function.update w (⟨b, hbN⟩ : Fin N) ξ) a =
            expO2NCExtendNoise N w a := hub.1 a hab
        dsimp only [err]; rw [expO2NCGrad_def, expO2NCGrad_def, ha_z,
          expO2NCIterate_succ_congr ocoStep gradEst x₀ (fun _ _ ↦ rfl) fun i hi ↦
            hub.1 i (hi.trans hab)]
      have hb_eq : ∀ ξ : Z,
          err b (Function.update w (⟨b, hbN⟩ : Fin N) ξ) = gradient F y - gradEst y ξ := fun ξ ↦ by
        have hub := expO2NC_update_z ocoStep gradEst x₀ hbN s w ξ
        dsimp only [err, y]; rw [hub.2.1, hub.2.2.2]
      simp_rw [ha_const, hb_eq]
      rw [integral_inner (μ := μZ) (𝕜 := ℝ) (c := err a w)
        (f := fun ξ : Z ↦ gradient F y - gradEst y ξ) ((integrable_const _).sub (hint_g y))]
      have hmean0 : ∫ ξ : Z, (gradient F y - gradEst y ξ) ∂μZ = 0 := by
        rw [integral_sub (integrable_const _) (hint_g y), integral_const]
        simp [Measure.real, hunb_g y]
      rw [hmean0, inner_zero_right]
    simp_rw [hinner0, integral_zero]
  rcases hne.lt_or_gt with hlt | hgt
  · exact horth_lt ht₁N ht₂N hlt
  · have hcomm : (fun z : Fin N → Z ↦ ⟪err t₁ z, err t₂ z⟫_ℝ) =
        fun z ↦ ⟪err t₂ z, err t₁ z⟫_ℝ := funext fun z ↦ real_inner_comm _ _
    rw [hcomm]; exact horth_lt ht₂N ht₁N hgt

/-- Martingale-difference noise variance bound (`\eqref{eq:exp-2b}`):
`(1 - β) * 𝔼[∑_{t ≤ n} β^{n-t} ⟪∇F(x_{t+1}) - g_t, -u_n⟫] ≤ σ * D * √(1 - β)`. -/
theorem integral_inner_noise_comparator_le
    {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] [Nonempty Z]
    {G σ D β : ℝ} {F : E → ℝ} {gradEst : E → Z → E} {μZ : Measure Z}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (horacle : HasStochasticGradOracle F gradEst μZ σ)
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (x₀ : E) (hoco : ∀ k : ℕ, Measurable (ocoStep k))
    (hβ0 : 0 < β) (hβ1 : β < 1) (hD : 0 ≤ D) {N n : ℕ} (hnN : n < N) :
    let μJoint := (expO2NCScaleMeasure N).prod (expO2NCNoiseMeasure μZ N)
    let u : (Fin N → ℝ) → (Fin N → Z) → ℕ → E := fun s z m ↦
      expO2NCComparator D β
        (fun t ↦ gradient F (expO2NCIterate ocoStep gradEst x₀
          (expO2NCExtendScale N s) (expO2NCExtendNoise N z) (t + 1))) m
    (1 - β) * ∫ p : (Fin N → ℝ) × (Fin N → Z),
      ∑ t ∈ Finset.range (n + 1),
        β ^ (n - t) *
          ⟪gradient F (expO2NCIterate ocoStep gradEst x₀
              (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) (t + 1)) -
            expO2NCGrad ocoStep gradEst x₀
              (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t, -u p.1 p.2 n⟫_ℝ
      ∂μJoint ≤ σ * D * Real.sqrt (1 - β) := by
  intro μJoint u
  have hor := horacle; rw [hasStochasticGradOracle_def] at hor
  rcases hor with ⟨hσ_nn, hμZ, hgrad_m, _, _, _, _⟩
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin N, IsProbabilityMeasure μZ := fun _ ↦ inferInstance
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  let err : ℕ → (Fin N → ℝ) × (Fin N → Z) → E := fun t p ↦
    gradient F (expO2NCIterate ocoStep gradEst x₀
      (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) (t + 1)) -
    expO2NCGrad ocoStep gradEst x₀
      (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t
  let X : (Fin N → ℝ) × (Fin N → Z) → E := fun p ↦
    ∑ t ∈ Finset.range (n + 1), β ^ (n - t) • err t p
  have hj := measurable_expO2NC_joint ocoStep gradEst x₀ hoco hgrad_m N
  have hmeas_err : ∀ t : ℕ, Measurable (err t) := fun t ↦
    ((gradient_measurable_of_differentiable hF).comp (hj (t + 1)).1).sub (hj t).2.2
  have hmeas_X : Measurable X := Finset.measurable_sum _ fun t _ ↦ (hmeas_err t).const_smul _
  have hslice_sq : ∀ s : Fin N → ℝ,
      ∫ z : Fin N → Z, ‖X (s, z)‖ ^ 2 ∂(expO2NCNoiseMeasure μZ N) ≤ σ ^ 2 / (1 - β) := by
    intro s
    have hexpand : ∀ z : Fin N → Z, ‖X (s, z)‖ ^ 2 =
        ∑ t₁ ∈ Finset.range (n + 1), ∑ t₂ ∈ Finset.range (n + 1),
          β ^ (n - t₁) * β ^ (n - t₂) * ⟪err t₁ (s, z), err t₂ (s, z)⟫_ℝ := fun z ↦ by
      dsimp only [X]; rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun t₁ _ ↦ ?_; rw [inner_sum]
      exact Finset.sum_congr rfl fun t₂ _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right]; ring
    have hint_pair : ∀ t₁ ∈ Finset.range (n + 1), ∀ t₂ ∈ Finset.range (n + 1),
        Integrable (fun z : Fin N → Z ↦
          β ^ (n - t₁) * β ^ (n - t₂) * ⟪err t₁ (s, z), err t₂ (s, z)⟫_ℝ)
          (expO2NCNoiseMeasure μZ N) := by
      intro t₁ ht₁ t₂ ht₂
      have ht₁N : t₁ < N := (Finset.mem_range.mp ht₁).trans_le hnN
      have ht₂N : t₂ < N := (Finset.mem_range.mp ht₂).trans_le hnN
      refine ((((noise_sq_slice_integrable_and_le hF hG horacle ocoStep x₀ hoco ht₁N s).1.add
        (noise_sq_slice_integrable_and_le hF hG horacle ocoStep x₀ hoco ht₂N s).1).div_const
          2).const_mul (β ^ (n - t₁) * β ^ (n - t₂))).mono'
        ((measurable_inner_pair ((hmeas_err t₁).comp (measurable_const.prodMk measurable_id))
          ((hmeas_err t₂).comp (measurable_const.prodMk measurable_id))).const_mul
            _).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (pow_nonneg hβ0.le _) (pow_nonneg hβ0.le _))]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hβ0.le _) (pow_nonneg hβ0.le _))
      have hcs := abs_real_inner_le_norm (err t₁ (s, z)) (err t₂ (s, z))
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖err t₁ (s, z)‖ - ‖err t₂ (s, z)‖)]
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun t₁ ht₁ ↦
      integrable_finsetSum _ fun t₂ ht₂ ↦ hint_pair t₁ ht₁ t₂ ht₂]
    have hdiag : ∀ t₁ ∈ Finset.range (n + 1),
        (∫ z : Fin N → Z, ∑ t₂ ∈ Finset.range (n + 1),
          β ^ (n - t₁) * β ^ (n - t₂) * ⟪err t₁ (s, z), err t₂ (s, z)⟫_ℝ
          ∂(expO2NCNoiseMeasure μZ N)) ≤
          (β ^ (n - t₁)) ^ 2 * σ ^ 2 := by
      intro t₁ ht₁; have ht₁N : t₁ < N := (Finset.mem_range.mp ht₁).trans_le hnN
      rw [integral_finsetSum _ fun t₂ ht₂ ↦ hint_pair t₁ ht₁ t₂ ht₂, Finset.sum_eq_single t₁]
      · simp_rw [real_inner_self_eq_norm_sq]; rw [integral_const_mul, ← sq]
        exact mul_le_mul_of_nonneg_left
          (noise_sq_slice_integrable_and_le hF hG horacle ocoStep x₀ hoco ht₁N s).2 (sq_nonneg _)
      · intro t₂ ht₂ hne; have ht₂N : t₂ < N := (Finset.mem_range.mp ht₂).trans_le hnN
        rw [integral_const_mul,
          noise_inner_orthog_slice hF hG horacle ocoStep x₀ hoco ht₁N ht₂N (Ne.symm hne) s,
          mul_zero]
      · intro hnot; exact absurd ht₁ hnot
    have hgeom_sq : ∑ t ∈ Finset.range (n + 1), (β ^ (n - t)) ^ 2 ≤ 1 / (1 - β) := by
      have hrev : ∑ t ∈ Finset.range (n + 1), (β ^ (n - t)) ^ 2 =
          ∑ k ∈ Finset.range (n + 1), (β ^ 2) ^ k := by
        have h1 : ∑ t ∈ Finset.range (n + 1), (β ^ (n - t)) ^ 2 =
            ∑ t ∈ Finset.range (n + 1), (β ^ 2) ^ (n - t) :=
          Finset.sum_congr rfl fun t _ ↦ by rw [← pow_mul, mul_comm, pow_mul]
        rw [h1]; exact Finset.sum_range_reflect (fun k ↦ (β ^ 2) ^ k) (n + 1)
      rw [hrev]
      have h1β2 : 0 < 1 - β ^ 2 := sub_pos.mpr (pow_lt_one₀ hβ0.le hβ1 (by norm_num))
      have hle1 : ∑ k ∈ Finset.range (n + 1), (β ^ 2) ^ k ≤ 1 / (1 - β ^ 2) := by
        rw [le_div_iff₀ h1β2]; have hg := geom_sum_mul (β ^ 2) (n + 1)
        nlinarith [pow_nonneg (sq_nonneg β) (n + 1)]
      exact hle1.trans (div_le_div_of_nonneg_left zero_le_one h1β (by nlinarith [hβ0.le, hβ1.le]))
    calc ∑ t₁ ∈ Finset.range (n + 1), ∫ z : Fin N → Z, ∑ t₂ ∈ Finset.range (n + 1),
          β ^ (n - t₁) * β ^ (n - t₂) * ⟪err t₁ (s, z), err t₂ (s, z)⟫_ℝ
          ∂(expO2NCNoiseMeasure μZ N)
        ≤ ∑ t₁ ∈ Finset.range (n + 1), (β ^ (n - t₁)) ^ 2 * σ ^ 2 := Finset.sum_le_sum hdiag
      _ = (∑ t₁ ∈ Finset.range (n + 1), (β ^ (n - t₁)) ^ 2) * σ ^ 2 := by rw [← Finset.sum_mul]
      _ ≤ (1 / (1 - β)) * σ ^ 2 := mul_le_mul_of_nonneg_right hgeom_sq (sq_nonneg σ)
      _ = σ ^ 2 / (1 - β) := by ring
  have hX_sq_int : Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦ ‖X p‖ ^ 2) μJoint ∧
      ∫ p : (Fin N → ℝ) × (Fin N → Z), ‖X p‖ ^ 2 ∂μJoint ≤ σ ^ 2 / (1 - β) := by
    have hdom : ∀ p : (Fin N → ℝ) × (Fin N → Z),
        ‖X p‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * ∑ t ∈ Finset.range (n + 1), ‖err t p‖ ^ 2 := fun p ↦ by
      have hcs : ‖X p‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) *
          ∑ t ∈ Finset.range (n + 1), ‖β ^ (n - t) • err t p‖ ^ 2 := by
        set m : ℝ := ∑ t ∈ Finset.range (n + 1), ‖β ^ (n - t) • err t p‖
        have hm_nn : 0 ≤ m := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hsq1 : ‖X p‖ ^ 2 ≤ m ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (X p)]) (norm_sum_le _ _)
        have hvar : 0 ≤ ∑ t ∈ Finset.range (n + 1),
            (‖β ^ (n - t) • err t p‖ - m / ((n + 1 : ℕ) : ℝ)) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hexp : ∑ t ∈ Finset.range (n + 1),
              (‖β ^ (n - t) • err t p‖ - m / ((n + 1 : ℕ) : ℝ)) ^ 2 =
            (∑ t ∈ Finset.range (n + 1), ‖β ^ (n - t) • err t p‖ ^ 2) -
              m ^ 2 / ((n + 1 : ℕ) : ℝ) := by
          have h1 : ∀ t ∈ Finset.range (n + 1),
              (‖β ^ (n - t) • err t p‖ - m / ((n + 1 : ℕ) : ℝ)) ^ 2 =
              ‖β ^ (n - t) • err t p‖ ^ 2 -
                (2 * m / ((n + 1 : ℕ) : ℝ)) * ‖β ^ (n - t) • err t p‖ +
                (m / ((n + 1 : ℕ) : ℝ)) ^ 2 := fun _ _ ↦ by ring
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          change (∑ t ∈ Finset.range (n + 1), ‖β ^ (n - t) • err t p‖ ^ 2) -
            (2 * m / ((n + 1 : ℕ) : ℝ)) * m +
            ((n + 1 : ℕ) : ℝ) * (m / ((n + 1 : ℕ) : ℝ)) ^ 2 = _
          field_simp [hn1_pos.ne']; ring
        rw [hexp] at hvar
        have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hvar) hn1_pos.le
        rw [mul_div_cancel₀ _ hn1_pos.ne'] at hmul; exact hsq1.trans hmul
      refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity))
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hβ0.le _), mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (pow_nonneg hβ0.le _) (pow_le_one₀ hβ0.le hβ1.le))
    have herr_joint_int : ∀ t ∈ Finset.range (n + 1),
        Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦ ‖err t p‖ ^ 2) μJoint := by
      intro t ht; have htN : t < N := (Finset.mem_range.mp ht).trans_le hnN
      refine ((integrable_const (2 * G ^ 2)).add
        ((grad_sq_joint_integrable hF hG horacle ocoStep x₀ hoco htN).1.const_mul 2)).mono'
        ((hmeas_err t).norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖err t p‖ ≤ G + ‖expO2NCGrad ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (hG.norm_gradient_le hF _) _)
      have hnn_g : 0 ≤ ‖expO2NCGrad ocoStep gradEst x₀
          (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖ := norm_nonneg _
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (G - ‖expO2NCGrad ocoStep gradEst x₀
        (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) t‖), norm_nonneg (err t p)]
    have hX2_int := ((integrable_finsetSum _ herr_joint_int).const_mul ((n + 1 : ℕ) : ℝ)).mono'
      (hmeas_X.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom p)
    refine ⟨hX2_int, ?_⟩; rw [integral_prod _ hX2_int]
    calc ∫ s : Fin N → ℝ, ∫ z : Fin N → Z, ‖X (s, z)‖ ^ 2
          ∂(expO2NCNoiseMeasure μZ N) ∂(expO2NCScaleMeasure N)
        ≤ ∫ _s : Fin N → ℝ, (σ ^ 2 / (1 - β)) ∂(expO2NCScaleMeasure N) :=
            integral_mono_of_nonneg
              (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
              (integrable_const _) (Eventually.of_forall hslice_sq)
      _ = σ ^ 2 / (1 - β) := by simp [Measure.real]
  have hX_norm_int : Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦ ‖X p‖) μJoint := by
    refine ((integrable_const (1 : ℝ)).add hX_sq_int.1).mono'
      hmeas_X.norm.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖X p‖ - 1)]
  have hX_norm_le : ∫ p : (Fin N → ℝ) × (Fin N → Z), ‖X p‖ ∂μJoint ≤ σ / Real.sqrt (1 - β) := by
    have hjensen := (sq_integral_le_integral_sq hX_norm_int hX_sq_int.1).trans hX_sq_int.2
    have hnn_int : 0 ≤ ∫ p : (Fin N → ℝ) × (Fin N → Z), ‖X p‖ ∂μJoint :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hnn_rhs : 0 ≤ σ / Real.sqrt (1 - β) := div_nonneg hσ_nn (Real.sqrt_pos.mpr h1β).le
    have hsq_rhs : (σ / Real.sqrt (1 - β)) ^ 2 = σ ^ 2 / (1 - β) := by
      rw [div_pow, Real.sq_sqrt h1β.le]
    nlinarith
  have hsum_inner_eq : (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
      ∑ t ∈ Finset.range (n + 1), β ^ (n - t) * ⟪err t p, -u p.1 p.2 n⟫_ℝ) =
      fun p ↦ ⟪X p, -u p.1 p.2 n⟫_ℝ := funext fun p ↦ by
    dsimp only [X]; rw [sum_inner]
    exact Finset.sum_congr rfl fun _ _ ↦ (real_inner_smul_left _ _ _).symm
  have hu_meas : Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦ u p.1 p.2 n) := by
    dsimp only [u]; simp_rw [expO2NCComparator_def]
    have hv_meas : Measurable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦
        ∑ t ∈ Finset.range (n + 1), expO2NCWeight β n t •
          gradient F (expO2NCIterate ocoStep gradEst x₀
            (expO2NCExtendScale N p.1) (expO2NCExtendNoise N p.2) (t + 1))) :=
      Finset.measurable_sum _ fun t _ ↦
        ((gradient_measurable_of_differentiable hF).comp (hj (t + 1)).1).const_smul _
    exact (measurable_const.div hv_meas.norm).smul hv_meas
  have hinner_int :
      Integrable (fun p : (Fin N → ℝ) × (Fin N → Z) ↦ ⟪X p, -u p.1 p.2 n⟫_ℝ) μJoint := by
    refine (hX_norm_int.const_mul D).mono'
      (measurable_inner_pair hmeas_X hu_meas.neg).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪X p, -u p.1 p.2 n⟫_ℝ| ≤ ‖X p‖ * ‖-u p.1 p.2 n‖ := abs_real_inner_le_norm _ _
      _ = ‖u p.1 p.2 n‖ * ‖X p‖ := by rw [norm_neg, mul_comm]
      _ ≤ D * ‖X p‖ :=
          mul_le_mul_of_nonneg_right (norm_expO2NCComparator_le hD β _ n) (norm_nonneg _)
  have hinner_le :
      ∫ p : (Fin N → ℝ) × (Fin N → Z), ⟪X p, -u p.1 p.2 n⟫_ℝ ∂μJoint ≤
        D * (σ / Real.sqrt (1 - β)) := by
    calc ∫ p : (Fin N → ℝ) × (Fin N → Z), ⟪X p, -u p.1 p.2 n⟫_ℝ ∂μJoint
        ≤ ∫ p : (Fin N → ℝ) × (Fin N → Z), D * ‖X p‖ ∂μJoint :=
            integral_mono hinner_int (hX_norm_int.const_mul D) fun p ↦
              (real_inner_le_norm _ _).trans (by
                rw [norm_neg, mul_comm]
                exact mul_le_mul_of_nonneg_right
                  (norm_expO2NCComparator_le hD β _ n) (norm_nonneg _))
      _ = D * ∫ p : (Fin N → ℝ) × (Fin N → Z), ‖X p‖ ∂μJoint := integral_const_mul D _
      _ ≤ D * (σ / Real.sqrt (1 - β)) := mul_le_mul_of_nonneg_left hX_norm_le hD
  rw [hsum_inner_eq]; have hsqrt_pos : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr h1β
  calc (1 - β) * ∫ p : (Fin N → ℝ) × (Fin N → Z), ⟪X p, -u p.1 p.2 n⟫_ℝ ∂μJoint
      ≤ (1 - β) * (D * (σ / Real.sqrt (1 - β))) := mul_le_mul_of_nonneg_left hinner_le h1β.le
    _ = σ * D * ((1 - β) / Real.sqrt (1 - β)) := by ring
    _ = σ * D * Real.sqrt (1 - β) := by
          congr 1; rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt h1β.le]

end MartingaleNoise

end Papers.arxiv_2405_09742
end
end

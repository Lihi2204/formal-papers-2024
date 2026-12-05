module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Gasnikov, M. S. Alkousa, A. V.
   Lobanov, Y. V. Dorn, F. S. Stonyakin, I. A. Kuruzov, S. R. Singh, "On quasi-convex smooth
   optimization problems by a comparison oracle", arXiv:2411.16745,
   https://arxiv.org/abs/2411.16745. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16745.Basic

/-!
# Approximation Adaptive Normalized Gradient Descent (`ApproxAdapt-NGD`)

This module formalizes Algorithm 4 (`alg:ApproxAdap`) and its convergence bound Lemma 4.2
(`lem:alg-ApproxAdap`) from Section 4 of A. V. Gasnikov, M. S. Alkousa, A. V. Lobanov, Y. V. Dorn,
F. S. Stonyakin, I. A. Kuruzov, and S. R. Singh, *On quasi-convex smooth optimization problems by
a comparison oracle*, `arXiv:2411.16745`. All results are proved under standard Lean axioms.

## Main declarations

- `adaptiveStep`: the adaptive step-size schedule `h_{k+1} = D / √(2(k + 1))` (0-indexed).
- `approxAdaptNGD`: the iterative scheme `x_{k+1} = x_k - h_k • g̃_k` for Algorithm 4.
- `sum_inv_sqrt_le`: elementary bound `∑_{k < N} 1 / √(k + 1) ≤ 2 √N`.
- `sum_adaptiveStep_le`: step-size sum bound `∑_{k < N} h_k ≤ √2 D √N`.
- `sum_inv_two_adaptiveStep_mul_sq_sub_le`: Abel summation bound for the weighted telescoping
  distance-squared differences.
- `approxAdaptNGD_step_nesterovV_le`: single-iteration upper bound on `nesterovV`.
- `approxAdaptNGD_min_nesterovV_le_sharp`: sharp convergence rate `√2 D / √N + δ D` for the
  minimum of `nesterovV` over the first `N` iterates, proved for any vector field `g` and `0 ≤ δ`
  (the paper's proof does not use `L`-smoothness or `δ ≤ 1`).
- `approxAdaptNGD_min_nesterovV_le` and `exists_approxAdaptNGD_nesterovV_le`: the paper's exact
  `3 D / √(2N) + δ D` convergence guarantee (Lemma 4.2), derived directly from the sharp bound.

## Source correspondence

- `mainFullpaper.tex` (`arXiv:2411.16745`), Section 4:
  - Algorithm 4 (`alg:ApproxAdap`) → `adaptiveStep`, `approxAdaptNGD`.
  - Lemma 4.2 (`lem:alg-ApproxAdap`) → `approxAdaptNGD_min_nesterovV_le_sharp`,
    `approxAdaptNGD_min_nesterovV_le`, `exists_approxAdaptNGD_nesterovV_le`.
- Note on the Abel summation step in the proof of Lemma 4.2: the telescoping boundary term
  `-‖x_{N+1} - x_*‖² / (2 h_N)` is nonpositive (fixing a sign slip in the intermediate display),
  which yields the sharper leading constant `√2 / √N = 2 / √(2N) ≤ 3 / √(2N)`.
-/

public section

noncomputable section

open Finset
open scoped RealInnerProductSpace

namespace Papers.arxiv_2411_16745

section AdaptiveStep

/-- Adaptive step size `D / √(2(k + 1))` at 0-indexed iteration `k` (corresponding to 1-indexed
step `k + 1`). -/
def adaptiveStep (D : ℝ) (k : ℕ) : ℝ :=
  D / Real.sqrt (2 * (k + 1 : ℝ))

/-- Defining formula for `adaptiveStep`. -/
theorem adaptiveStep_def (D : ℝ) (k : ℕ) :
    adaptiveStep D k = D / Real.sqrt (2 * (k + 1 : ℝ)) := by rfl

/-- Positivity of `adaptiveStep D k` when `0 < D`. -/
theorem adaptiveStep_pos {D : ℝ} (hD : 0 < D) (k : ℕ) :
    0 < adaptiveStep D k := by
  rw [adaptiveStep_def]
  exact div_pos hD (Real.sqrt_pos.2 (by positivity))

/-- Nonnegativity of `adaptiveStep D k` when `0 ≤ D`. -/
theorem adaptiveStep_nonneg {D : ℝ} (hD : 0 ≤ D) (k : ℕ) :
    0 ≤ adaptiveStep D k := by
  rw [adaptiveStep_def]
  exact div_nonneg hD (Real.sqrt_nonneg _)

/-- Reciprocal of `adaptiveStep D k`. -/
theorem inv_adaptiveStep (D : ℝ) (k : ℕ) :
    (adaptiveStep D k)⁻¹ = Real.sqrt (2 * (k + 1 : ℝ)) / D := by
  rw [adaptiveStep_def, inv_div]

/-- For `0 ≤ D`, `adaptiveStep D` is antitone in the iteration index. -/
theorem adaptiveStep_antitone {D : ℝ} (hD : 0 ≤ D) :
    Antitone (adaptiveStep D) := by
  intro i j hij
  rw [adaptiveStep_def, adaptiveStep_def]
  have hsqrt_pos : 0 < Real.sqrt (2 * (i + 1 : ℝ)) :=
    Real.sqrt_pos.2 (by positivity)
  have hle : Real.sqrt (2 * (i + 1 : ℝ)) ≤ Real.sqrt (2 * (j + 1 : ℝ)) := by
    apply Real.sqrt_le_sqrt
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.2 hij
    linarith
  exact div_le_div_of_nonneg_left hD hsqrt_pos hle

end AdaptiveStep

section Algorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Iterates of Approximation Adaptive Normalized Gradient Descent (`ApproxAdapt-NGD`) starting at
`x₁` with diameter parameter `D` and normalized gradient-direction oracle `gEst`. -/
def approxAdaptNGD (x₁ : E) (D : ℝ) (gEst : ℕ → E → E) : ℕ → E
  | 0 => x₁
  | k + 1 =>
    approxAdaptNGD x₁ D gEst k - adaptiveStep D k • gEst k (approxAdaptNGD x₁ D gEst k)

/-- Initial iterate of `approxAdaptNGD`. -/
@[simp]
theorem approxAdaptNGD_zero (x₁ : E) (D : ℝ) (gEst : ℕ → E → E) :
    approxAdaptNGD x₁ D gEst 0 = x₁ := by rfl

/-- Step recurrence of `approxAdaptNGD`. -/
@[simp]
theorem approxAdaptNGD_succ (x₁ : E) (D : ℝ) (gEst : ℕ → E → E) (k : ℕ) :
    approxAdaptNGD x₁ D gEst (k + 1) =
      approxAdaptNGD x₁ D gEst k - adaptiveStep D k • gEst k (approxAdaptNGD x₁ D gEst k) := by
  rfl

end Algorithm

section HelperSummations

/-- Elementary upper bound on partial sums of reciprocal square roots:
`∑_{k < N} 1 / √(k + 1) ≤ 2 √N`. -/
theorem sum_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / Real.sqrt (k + 1 : ℝ) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    set a : ℝ := Real.sqrt ((n : ℝ) + 1)
    set b : ℝ := Real.sqrt (n : ℝ)
    have ha_pos : 0 < a := Real.sqrt_pos.2 (by positivity)
    have ha_sq : a ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hstep : (1 : ℝ) / a ≤ 2 * (a - b) := by
      rw [div_le_iff₀ ha_pos]
      nlinarith [sq_nonneg (a - b), ha_sq, hb_sq]
    have hcast : Real.sqrt ((n + 1 : ℕ) : ℝ) = a := by
      simp [a]
    rw [hcast]
    linarith

/-- Upper bound on the cumulative adaptive step sizes:
`∑_{k < N} adaptiveStep D k ≤ √2 * D * √N` for `0 ≤ D`. -/
theorem sum_adaptiveStep_le {D : ℝ} (hD : 0 ≤ D) (N : ℕ) :
    ∑ k ∈ Finset.range N, adaptiveStep D k ≤ Real.sqrt 2 * D * Real.sqrt N := by
  have hfactor : ∀ k : ℕ,
      adaptiveStep D k = (D / Real.sqrt 2) * ((1 : ℝ) / Real.sqrt (k + 1 : ℝ)) := by
    intro k
    rw [adaptiveStep_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  calc ∑ k ∈ Finset.range N, adaptiveStep D k
      = ∑ k ∈ Finset.range N, (D / Real.sqrt 2) * ((1 : ℝ) / Real.sqrt (k + 1 : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ ↦ hfactor k
    _ = (D / Real.sqrt 2) * ∑ k ∈ Finset.range N, (1 : ℝ) / Real.sqrt (k + 1 : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (D / Real.sqrt 2) * (2 * Real.sqrt N) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_le N) (div_nonneg hD (Real.sqrt_nonneg 2))
    _ = Real.sqrt 2 * D * Real.sqrt N := by
        have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
        have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hsqrt2_ne]
        rw [hsqrt2_sq]

/-- Abel summation inequality for weighted differences of squared distances along the adaptive
step-size schedule: if `0 < D` and `0 ≤ d k ≤ D` for all `k < N`, then
`∑_{k < N} (1 / (2 * adaptiveStep D k)) * (d k ^ 2 - d (k + 1) ^ 2) ≤ D * √(2 N) / 2`. -/
theorem sum_inv_two_adaptiveStep_mul_sq_sub_le {D : ℝ} (hD : 0 < D) (d : ℕ → ℝ) (N : ℕ)
    (hd : ∀ k ∈ Finset.range N, 0 ≤ d k ∧ d k ≤ D) :
    ∑ k ∈ Finset.range N, (1 / (2 * adaptiveStep D k)) * (d k ^ 2 - d (k + 1) ^ 2) ≤
      D * Real.sqrt (2 * (N : ℝ)) / 2 := by
  let a : ℕ → ℝ := fun k ↦ Real.sqrt (2 * (k : ℝ)) / D
  have ha_succ : ∀ k : ℕ, (adaptiveStep D k)⁻¹ = a (k + 1) := by
    intro k
    rw [inv_adaptiveStep]
    simp [a]
  have ha_zero : a 0 = 0 := by
    simp [a]
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ div_nonneg (Real.sqrt_nonneg _) hD.le
  have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := by
    intro k
    apply div_le_div_of_nonneg_right _ hD.le
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have hrewrite :
      ∑ k ∈ Finset.range N, (1 / (2 * adaptiveStep D k)) * (d k ^ 2 - d (k + 1) ^ 2) =
        (1 / 2 : ℝ) *
          ∑ k ∈ Finset.range N, a (k + 1) * (d k ^ 2 - d (k + 1) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← ha_succ k]
    ring
  have hsplit :
      ∑ k ∈ Finset.range N, a (k + 1) * (d k ^ 2 - d (k + 1) ^ 2) =
        (∑ k ∈ Finset.range N, (a (k + 1) - a k) * d k ^ 2) +
          ∑ k ∈ Finset.range N, (a k * d k ^ 2 - a (k + 1) * d (k + 1) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have htele :
      ∑ k ∈ Finset.range N, (a k * d k ^ 2 - a (k + 1) * d (k + 1) ^ 2) =
        a 0 * d 0 ^ 2 - a N * d N ^ 2 :=
    Finset.sum_range_sub' (fun k ↦ a k * d k ^ 2) N
  have htele_nonpos :
      ∑ k ∈ Finset.range N, (a k * d k ^ 2 - a (k + 1) * d (k + 1) ^ 2) ≤ 0 := by
    rw [htele, ha_zero, zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_nonneg (ha_nonneg N) (sq_nonneg _))
  have hmain_le :
      ∑ k ∈ Finset.range N, (a (k + 1) - a k) * d k ^ 2 ≤
        ∑ k ∈ Finset.range N, (a (k + 1) - a k) * D ^ 2 := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hdiff_nonneg : 0 ≤ a (k + 1) - a k := sub_nonneg.2 (ha_mono k)
    have hsq_le : d k ^ 2 ≤ D ^ 2 := by
      have hdk := hd k hk
      nlinarith [hdk.1, hdk.2]
    exact mul_le_mul_of_nonneg_left hsq_le hdiff_nonneg
  have hmain_eq :
      ∑ k ∈ Finset.range N, (a (k + 1) - a k) * D ^ 2 = D * Real.sqrt (2 * (N : ℝ)) := by
    rw [← Finset.sum_mul, Finset.sum_range_sub a N, ha_zero, sub_zero]
    simp only [a]
    field_simp [hD.ne']
  rw [hrewrite, hsplit]
  linarith [htele_nonpos, hmain_le, hmain_eq]

end HelperSummations

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-iteration upper bound on `nesterovV` along `approxAdaptNGD`: if `0 < D`, `0 ≤ δ`,
`‖x_k - x_*‖ ≤ D`, `‖g̃_k‖ = 1`, and `‖g̃_k - ‖g(x_k)‖⁻¹ • g(x_k)‖ ≤ δ`, then
`nesterovV g x_k x_* ≤ (1 / (2 h_k)) (‖x_k - x_*‖² - ‖x_{k+1} - x_*‖²) + h_k / 2 + δ D`. -/
theorem approxAdaptNGD_step_nesterovV_le
    (g : E → E) (x₁ xStar : E) {D δ : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ)
    (gEst : ℕ → E → E) (k : ℕ)
    (hbound : ‖approxAdaptNGD x₁ D gEst k - xStar‖ ≤ D)
    (hunit : ‖gEst k (approxAdaptNGD x₁ D gEst k)‖ = 1)
    (happrox : ‖gEst k (approxAdaptNGD x₁ D gEst k) -
      ‖g (approxAdaptNGD x₁ D gEst k)‖⁻¹ • g (approxAdaptNGD x₁ D gEst k)‖ ≤ δ) :
    nesterovV g (approxAdaptNGD x₁ D gEst k) xStar ≤
      (1 / (2 * adaptiveStep D k)) *
        (‖approxAdaptNGD x₁ D gEst k - xStar‖ ^ 2 -
          ‖approxAdaptNGD x₁ D gEst (k + 1) - xStar‖ ^ 2) +
        adaptiveStep D k / 2 + δ * D := by
  set xk : E := approxAdaptNGD x₁ D gEst k
  set gk : E := gEst k xk
  set hk : ℝ := adaptiveStep D k
  set uk : E := ‖g xk‖⁻¹ • g xk
  have hhk_pos : 0 < hk := adaptiveStep_pos hD k
  have hnext : approxAdaptNGD x₁ D gEst (k + 1) - xStar = (xk - xStar) - hk • gk := by
    rw [approxAdaptNGD_succ]
    abel
  have hnorm_smul : ‖hk • gk‖ = hk := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hhk_pos, hunit, mul_one]
  have hexpand :
      ‖approxAdaptNGD x₁ D gEst (k + 1) - xStar‖ ^ 2 =
        ‖xk - xStar‖ ^ 2 - 2 * hk * ⟪gk, xk - xStar⟫ + hk ^ 2 := by
    rw [hnext, norm_sub_sq_real, hnorm_smul, inner_smul_right, real_inner_comm (xk - xStar) gk]
    ring
  have hinner_gk :
      ⟪gk, xk - xStar⟫ =
        (1 / (2 * hk)) * (‖xk - xStar‖ ^ 2 - ‖approxAdaptNGD x₁ D gEst (k + 1) - xStar‖ ^ 2) +
          hk / 2 := by
    have h2hk_ne : 2 * hk ≠ 0 := by positivity
    field_simp [h2hk_ne]
    linarith [hexpand]
  have hsplit_inner :
      nesterovV g xk xStar = ⟪gk, xk - xStar⟫ + ⟪uk - gk, xk - xStar⟫ := by
    rw [nesterovV_def, ← inner_add_left]
    have hsum : gk + (uk - gk) = uk := by abel
    rw [hsum]
  have herr_le : ⟪uk - gk, xk - xStar⟫ ≤ δ * D := by
    calc ⟪uk - gk, xk - xStar⟫
        ≤ ‖uk - gk‖ * ‖xk - xStar‖ := real_inner_le_norm _ _
      _ = ‖gk - uk‖ * ‖xk - xStar‖ := by rw [norm_sub_rev]
      _ ≤ δ * D := mul_le_mul happrox hbound (norm_nonneg _) hδ
  rw [hsplit_inner, hinner_gk]
  linarith

/-- Sharp convergence bound for `ApproxAdapt-NGD`: under bounded distance to `xStar`, unit-norm
gradient direction estimates, and `δ`-accuracy at non-stationary iterates, the minimum of
`nesterovV g (x_k) xStar` over `k < N` is at most `√2 D / √N + δ D`. This holds for any vector
field `g` and `0 ≤ δ` without requiring smoothness of an objective or `δ ≤ 1`. -/
theorem approxAdaptNGD_min_nesterovV_le_sharp
    (g : E → E) (x₁ xStar : E) {D δ : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ)
    (gEst : ℕ → E → E) {N : ℕ} (hN : 1 ≤ N)
    (hbound : ∀ k < N, ‖approxAdaptNGD x₁ D gEst k - xStar‖ ≤ D)
    (hunit : ∀ k < N, ‖gEst k (approxAdaptNGD x₁ D gEst k)‖ = 1)
    (happrox : ∀ k < N, g (approxAdaptNGD x₁ D gEst k) ≠ 0 →
      ‖gEst k (approxAdaptNGD x₁ D gEst k) -
        ‖g (approxAdaptNGD x₁ D gEst k)‖⁻¹ • g (approxAdaptNGD x₁ D gEst k)‖ ≤ δ) :
    (Finset.range N).inf' (Finset.nonempty_range_iff.2 (by omega))
        (fun k ↦ nesterovV g (approxAdaptNGD x₁ D gEst k) xStar) ≤
      Real.sqrt 2 * D / Real.sqrt N + δ * D := by
  set hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  set m : ℝ := (Finset.range N).inf' hne
    (fun k ↦ nesterovV g (approxAdaptNGD x₁ D gEst k) xStar)
  by_cases hzero : ∃ k ∈ Finset.range N, g (approxAdaptNGD x₁ D gEst k) = 0
  · obtain ⟨k, hk, hgk⟩ := hzero
    have hm_le : m ≤ nesterovV g (approxAdaptNGD x₁ D gEst k) xStar :=
      Finset.inf'_le (f := fun j ↦ nesterovV g (approxAdaptNGD x₁ D gEst j) xStar) hk
    rw [nesterovV_of_grad_eq_zero hgk] at hm_le
    have hrhs_nonneg : 0 ≤ Real.sqrt 2 * D / Real.sqrt N + δ * D := by
      have h1 : 0 ≤ Real.sqrt 2 * D / Real.sqrt N :=
        div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hD.le) (Real.sqrt_nonneg _)
      have h2 : 0 ≤ δ * D := mul_nonneg hδ hD.le
      linarith
    exact hm_le.trans hrhs_nonneg
  · push Not at hzero
    have hstep : ∀ k ∈ Finset.range N,
        nesterovV g (approxAdaptNGD x₁ D gEst k) xStar ≤
          (1 / (2 * adaptiveStep D k)) *
            (‖approxAdaptNGD x₁ D gEst k - xStar‖ ^ 2 -
              ‖approxAdaptNGD x₁ D gEst (k + 1) - xStar‖ ^ 2) +
            adaptiveStep D k / 2 + δ * D := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.1 hk
      exact approxAdaptNGD_step_nesterovV_le g x₁ xStar hD hδ gEst k
        (hbound k hk_lt) (hunit k hk_lt) (happrox k hk_lt (hzero k hk))
    have hmin_sum :
        (N : ℝ) * m ≤ ∑ k ∈ Finset.range N, nesterovV g (approxAdaptNGD x₁ D gEst k) xStar := by
      calc (N : ℝ) * m
          = ∑ _k ∈ Finset.range N, m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range N, nesterovV g (approxAdaptNGD x₁ D gEst k) xStar :=
            Finset.sum_le_sum fun k hk ↦
              Finset.inf'_le (f := fun j ↦ nesterovV g (approxAdaptNGD x₁ D gEst j) xStar) hk
    have hsum_le :
        ∑ k ∈ Finset.range N, nesterovV g (approxAdaptNGD x₁ D gEst k) xStar ≤
          (∑ k ∈ Finset.range N, (1 / (2 * adaptiveStep D k)) *
            (‖approxAdaptNGD x₁ D gEst k - xStar‖ ^ 2 -
              ‖approxAdaptNGD x₁ D gEst (k + 1) - xStar‖ ^ 2)) +
          (1 / 2 : ℝ) * (∑ k ∈ Finset.range N, adaptiveStep D k) +
          (N : ℝ) * (δ * D) := by
      calc ∑ k ∈ Finset.range N, nesterovV g (approxAdaptNGD x₁ D gEst k) xStar
          ≤ ∑ k ∈ Finset.range N,
              ((1 / (2 * adaptiveStep D k)) *
                (‖approxAdaptNGD x₁ D gEst k - xStar‖ ^ 2 -
                  ‖approxAdaptNGD x₁ D gEst (k + 1) - xStar‖ ^ 2) +
                adaptiveStep D k / 2 + δ * D) := Finset.sum_le_sum hstep
        _ = (∑ k ∈ Finset.range N, (1 / (2 * adaptiveStep D k)) *
              (‖approxAdaptNGD x₁ D gEst k - xStar‖ ^ 2 -
                ‖approxAdaptNGD x₁ D gEst (k + 1) - xStar‖ ^ 2)) +
            (∑ k ∈ Finset.range N, adaptiveStep D k / 2) +
            ∑ _k ∈ Finset.range N, (δ * D) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (∑ k ∈ Finset.range N, (1 / (2 * adaptiveStep D k)) *
              (‖approxAdaptNGD x₁ D gEst k - xStar‖ ^ 2 -
                ‖approxAdaptNGD x₁ D gEst (k + 1) - xStar‖ ^ 2)) +
            (1 / 2 : ℝ) * (∑ k ∈ Finset.range N, adaptiveStep D k) +
            (N : ℝ) * (δ * D) := by
            congr 1
            · congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have habel :=
      sum_inv_two_adaptiveStep_mul_sq_sub_le hD
        (fun k ↦ ‖approxAdaptNGD x₁ D gEst k - xStar‖) N
        (fun k hk ↦ ⟨norm_nonneg _, hbound k (Finset.mem_range.1 hk)⟩)
    have hstep_sum := sum_adaptiveStep_le hD.le N
    have hsqrt_mul : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * Real.sqrt N :=
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (N : ℝ)
    have hNm_le : (N : ℝ) * m ≤ Real.sqrt 2 * D * Real.sqrt N + (N : ℝ) * (δ * D) := by
      rw [hsqrt_mul] at habel
      linarith [hmin_sum, hsum_le, habel, hstep_sum]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 hN_pos
    have hsqrtN_sq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hdiv_eq :
        (Real.sqrt 2 * D * Real.sqrt N + (N : ℝ) * (δ * D)) / (N : ℝ) =
          Real.sqrt 2 * D / Real.sqrt N + δ * D := by
      rw [add_div, mul_div_cancel_left₀ _ hN_pos.ne']
      congr 1
      field_simp [hN_pos.ne', hsqrtN_pos.ne']
      rw [hsqrtN_sq]
    have hm_le : m ≤ (Real.sqrt 2 * D * Real.sqrt N + (N : ℝ) * (δ * D)) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]
      linarith
    linarith [hm_le, hdiv_eq]

/-- Convergence bound for `ApproxAdapt-NGD` with the paper's constant `3 D / √(2N) + δ D`,
obtained directly from `approxAdaptNGD_min_nesterovV_le_sharp`. -/
theorem approxAdaptNGD_min_nesterovV_le
    (g : E → E) (x₁ xStar : E) {D δ : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ)
    (gEst : ℕ → E → E) {N : ℕ} (hN : 1 ≤ N)
    (hbound : ∀ k < N, ‖approxAdaptNGD x₁ D gEst k - xStar‖ ≤ D)
    (hunit : ∀ k < N, ‖gEst k (approxAdaptNGD x₁ D gEst k)‖ = 1)
    (happrox : ∀ k < N, g (approxAdaptNGD x₁ D gEst k) ≠ 0 →
      ‖gEst k (approxAdaptNGD x₁ D gEst k) -
        ‖g (approxAdaptNGD x₁ D gEst k)‖⁻¹ • g (approxAdaptNGD x₁ D gEst k)‖ ≤ δ) :
    (Finset.range N).inf' (Finset.nonempty_range_iff.2 (by omega))
        (fun k ↦ nesterovV g (approxAdaptNGD x₁ D gEst k) xStar) ≤
      3 * D / Real.sqrt (2 * (N : ℝ)) + δ * D := by
  have hsharp :=
    approxAdaptNGD_min_nesterovV_le_sharp g x₁ xStar hD hδ gEst hN hbound hunit happrox
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 hN_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt2N_pos : 0 < Real.sqrt (2 * (N : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_mul : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * Real.sqrt N :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (N : ℝ)
  have hconst_eq : Real.sqrt 2 * D / Real.sqrt N = 2 * D / Real.sqrt (2 * (N : ℝ)) := by
    rw [hsqrt_mul]
    field_simp [hsqrtN_pos.ne', hsqrt2_pos.ne']
    nlinarith [hsqrt2_sq]
  have hconst_le : 2 * D / Real.sqrt (2 * (N : ℝ)) ≤ 3 * D / Real.sqrt (2 * (N : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith) hsqrt2N_pos.le
  linarith

/-- Existential form of the `ApproxAdapt-NGD` convergence guarantee: there exists an iterate
`k < N` satisfying `nesterovV g (x_k) xStar ≤ 3 D / √(2N) + δ D`. -/
theorem exists_approxAdaptNGD_nesterovV_le
    (g : E → E) (x₁ xStar : E) {D δ : ℝ} (hD : 0 < D) (hδ : 0 ≤ δ)
    (gEst : ℕ → E → E) {N : ℕ} (hN : 1 ≤ N)
    (hbound : ∀ k < N, ‖approxAdaptNGD x₁ D gEst k - xStar‖ ≤ D)
    (hunit : ∀ k < N, ‖gEst k (approxAdaptNGD x₁ D gEst k)‖ = 1)
    (happrox : ∀ k < N, g (approxAdaptNGD x₁ D gEst k) ≠ 0 →
      ‖gEst k (approxAdaptNGD x₁ D gEst k) -
        ‖g (approxAdaptNGD x₁ D gEst k)‖⁻¹ • g (approxAdaptNGD x₁ D gEst k)‖ ≤ δ) :
    ∃ k < N, nesterovV g (approxAdaptNGD x₁ D gEst k) xStar ≤
      3 * D / Real.sqrt (2 * (N : ℝ)) + δ * D := by
  have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  obtain ⟨k, hk, hkeq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun j ↦ nesterovV g (approxAdaptNGD x₁ D gEst j) xStar)
  have hmin :=
    approxAdaptNGD_min_nesterovV_le g x₁ xStar hD hδ gEst hN hbound hunit happrox
  exact ⟨k, Finset.mem_range.1 hk, hkeq ▸ hmin⟩

end Convergence

end Papers.arxiv_2411_16745

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2407_13564.Algorithms
public import Papers.arxiv_2407_13564.PerronVec

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Strongly Convex Gradient-Step Lemmas and Theorem 2.3 (Case 1)

Formalizes the strongly convex local-cost analysis from Sections 2 and 3 of
`Gradient_push_v33.tex` (`arXiv:2407.13564v1`):

- **Lemma 3.1**: Nesterov's strong-convexity–smoothness interpolation
  inequality (`nesterov_interpolation`).
- **Lemma 3.2**: single-agent gradient step contraction
  `‖x - y - α (∇g(x) - ∇g(y))‖ ≤ (1 - (μ L / (μ + L)) α) ‖x - y‖` for
  `α ∈ [0, 2 / (μ + L)]` (`gradStep_contraction_nesterov`).
- **Lemma 3.30**: block-weighted gradient step contraction in
  `‖·‖_{π ⊗ 1_d}` (`blockGradStep_contraction`).
- Case 1 stepsize bound `case1StepBound` and rate `case1Rate`, with positivity, `C α ≤ 1 / 2`,
  aggregate step-bound implication `case1StepBound_div_n_le_avg`, and $O(1/L)$ lower bound
  `case1StepBound_ge_div_L`.
- **Theorem 2.3 (Case 1)**: contraction of $T_\alpha$ with rate `1 - C α` in
  `‖·‖_{π ⊗ 1_d}` (`gradPushOp_contraction_case1`).

## Main declarations

- `Papers.arxiv_2407_13564.nesterov_interpolation` (Lemma `\label{lem-3-1}`)
- `Papers.arxiv_2407_13564.gradStep_contraction_nesterov` (Lemma `\label{lem-3-2}`)
- `Papers.arxiv_2407_13564.case1StepBound`, `Papers.arxiv_2407_13564.case1StepBound_def`
- `Papers.arxiv_2407_13564.case1Rate`, `Papers.arxiv_2407_13564.case1Rate_def`
- `Papers.arxiv_2407_13564.case1Rate_mul_le_half`,
  `Papers.arxiv_2407_13564.case1StepBound_div_n_le_avg`,
  `Papers.arxiv_2407_13564.case1StepBound_ge_div_L`
- `Papers.arxiv_2407_13564.blockGradStep_contraction` (Lemma `\label{lem-3-30}`)
- `Papers.arxiv_2407_13564.gradPushOp_contraction_case1` (Theorem `\label{thm-2-3}` Case 1)

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 2 (`\label{thm-2-3}` Case 1).
- Section 3 (`\label{lem-3-1}`, proof of `\label{thm-2-3}`
  Case 1).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace InnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section Case1Lemmas

variable {d : ℕ}

/-- Nesterov's strong-convexity–smoothness interpolation inequality for a `μ`-strongly convex and
`L`-smooth function `g` with gradient `grad` (`μ, L > 0`). -/
theorem nesterov_interpolation {μ L : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hL : 0 < L)
    (hg_sc : StrongConvexOn Set.univ μ g) (hg_sm : TauCeti.HasLipschitzGrad L g grad)
    (x y : EuclideanSpace ℝ (Fin d)) :
    μ * L / (μ + L) * ‖x - y‖ ^ 2 + 1 / (μ + L) * ‖grad x - grad y‖ ^ 2 ≤
      ⟪x - y, grad x - grad y⟫_ℝ := by
  rw [real_inner_comm]
  exact TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hμ hL hg_sc hg_sm x y

/-- Single-agent gradient step contraction: for a `μ`-strongly convex and `L`-smooth function `g`
(`0 < μ`, `0 < L`) and step size `α ∈ [0, 2 / (μ + L)]`,
`‖x - y - α (grad(x) - grad(y))‖ ≤ (1 - (μ L / (μ + L)) α) ‖x - y‖`. -/
theorem gradStep_contraction_nesterov {μ L α : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hL : 0 < L)
    (hg_sc : StrongConvexOn Set.univ μ g) (hg_sm : TauCeti.HasLipschitzGrad L g grad)
    (hα0 : 0 ≤ α) (hα : α ≤ 2 / (μ + L))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - y - α • (grad x - grad y)‖ ≤ (1 - μ * L / (μ + L) * α) * ‖x - y‖ := by
  have hsum : 0 < μ + L := add_pos hμ hL
  have hnesterov := nesterov_interpolation hμ hL hg_sc hg_sm x y
  have hcoeff_nonpos : α ^ 2 - 2 * α / (μ + L) ≤ 0 := by
    have h1 : α * (μ + L) ≤ 2 := (le_div_iff₀ hsum).mp hα
    have h2 : α ^ 2 * (μ + L) ≤ 2 * α := by nlinarith
    have h3 : α ^ 2 ≤ 2 * α / (μ + L) := (le_div_iff₀ hsum).mpr h2
    linarith
  have hγ_bound : μ * L / (μ + L) * α ≤ 1 := by
    have h1 : α * (μ + L) ≤ 2 := (le_div_iff₀ hsum).mp hα
    have h5 : 2 * (μ * L) ≤ (μ + L) ^ 2 := by nlinarith [sq_nonneg (μ - L), mul_pos hμ hL]
    have h6 : μ * L * α ≤ μ + L := by
      have h7 : α * (μ + L) * (μ * L) ≤ 2 * (μ * L) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hμ.le hL.le)
      have h8 : α * (μ + L) * (μ * L) ≤ (μ + L) ^ 2 := h7.trans h5
      nlinarith
    rw [div_mul_eq_mul_div]
    exact (div_le_one hsum).mpr h6
  have hrhs_nn : 0 ≤ (1 - μ * L / (μ + L) * α) * ‖x - y‖ :=
    mul_nonneg (sub_nonneg.mpr hγ_bound) (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, mul_pow]
  have hexp : ‖x - y - α • (grad x - grad y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * α * ⟪x - y, grad x - grad y⟫_ℝ + α ^ 2 * ‖grad x - grad y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα0, real_inner_smul_right, mul_pow]
    ring
  rw [hexp]
  have hmul_in : (1 - 2 * α * (μ * L / (μ + L))) * ‖x - y‖ ^ 2 ≤
      (1 - μ * L / (μ + L) * α) ^ 2 * ‖x - y‖ ^ 2 := by
    have hsq : 1 - 2 * (μ * L / (μ + L) * α) ≤ (1 - μ * L / (μ + L) * α) ^ 2 := by
      nlinarith [sq_nonneg (μ * L / (μ + L) * α)]
    nlinarith [sq_nonneg ‖x - y‖]
  have hstep1 : ‖x - y‖ ^ 2 - 2 * α * ⟪x - y, grad x - grad y⟫_ℝ +
        α ^ 2 * ‖grad x - grad y‖ ^ 2 ≤
      (1 - 2 * α * (μ * L / (μ + L))) * ‖x - y‖ ^ 2 +
        (α ^ 2 - 2 * α / (μ + L)) * ‖grad x - grad y‖ ^ 2 := by
    have h2α : 0 ≤ 2 * α := by linarith
    have hnesterov_mul := mul_le_mul_of_nonneg_left hnesterov h2α
    linarith [show 2 * α * (1 / (μ + L) * ‖grad x - grad y‖ ^ 2) =
        2 * α / (μ + L) * ‖grad x - grad y‖ ^ 2 by ring,
      show 2 * α * (μ * L / (μ + L) * ‖x - y‖ ^ 2) =
        2 * α * (μ * L / (μ + L)) * ‖x - y‖ ^ 2 by ring]
  have hdrop : (α ^ 2 - 2 * α / (μ + L)) * ‖grad x - grad y‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos (sq_nonneg _)
  linarith

/-- Step-size upper bound $\alpha_0 = \min_{1 \le k \le n} \frac{2 n \pi_k}{L_k + \mu_k}$
for strongly convex smooth local costs. -/
noncomputable def case1StepBound {n : ℕ} [NeZero n] (π μ L : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k ↦ 2 * ((n : ℝ) * π k) / (L k + μ k))

/-- Definitional unfolding of `case1StepBound`. -/
theorem case1StepBound_def {n : ℕ} [NeZero n] (π μ L : Fin n → ℝ) :
    case1StepBound π μ L =
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ 2 * ((n : ℝ) * π k) / (L k + μ k)) := rfl

/-- Contraction coefficient $C = \min_{1 \le k \le n} \frac{\mu_k L_k}{n \pi_k (\mu_k + L_k)}$
for strongly convex smooth local costs. -/
noncomputable def case1Rate {n : ℕ} [NeZero n] (π μ L : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k ↦ μ k * L k / ((n : ℝ) * π k * (μ k + L k)))

/-- Definitional unfolding of `case1Rate`. -/
theorem case1Rate_def {n : ℕ} [NeZero n] (π μ L : Fin n → ℝ) :
    case1Rate π μ L =
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ μ k * L k / ((n : ℝ) * π k * (μ k + L k))) :=
  rfl

/-- Strict positivity of `case1StepBound` when `π, μ, L > 0`. -/
theorem case1StepBound_pos {n : ℕ} [NeZero n] {π μ L : Fin n → ℝ}
    (hπ : ∀ k, 0 < π k) (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k) :
    0 < case1StepBound π μ L := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [case1StepBound_def]
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
    div_pos (mul_pos two_pos (mul_pos hn_pos (hπ k))) (add_pos (hL k) (hμ k))

/-- Strict positivity of `case1Rate` when `π, μ, L > 0`. -/
theorem case1Rate_pos {n : ℕ} [NeZero n] {π μ L : Fin n → ℝ}
    (hπ : ∀ k, 0 < π k) (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k) :
    0 < case1Rate π μ L := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [case1Rate_def]
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
    div_pos (mul_pos (hμ k) (hL k)) (mul_pos (mul_pos hn_pos (hπ k)) (add_pos (hμ k) (hL k)))

/-- Product `case1Rate π μ L * α ≤ 1 / 2` (and hence `< 1`) whenever `0 ≤ α ≤ case1StepBound π μ L`.
This follows from `(2 μ₀ L₀) / (μ₀ + L₀)^2 ≤ 1 / 2` by AM–GM `(μ₀ - L₀)^2 ≥ 0`. -/
theorem case1Rate_mul_le_half {n : ℕ} [NeZero n] {π μ L : Fin n → ℝ}
    (hπ : ∀ k, 0 < π k) (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ case1StepBound π μ L) :
    case1Rate π μ L * α ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hk : case1Rate π μ L ≤ μ 0 * L 0 / ((n : ℝ) * π 0 * (μ 0 + L 0)) := by
    rw [case1Rate_def]
    exact Finset.inf'_le (fun j : Fin n ↦ μ j * L j / ((n : ℝ) * π j * (μ j + L j)))
      (Finset.mem_univ (0 : Fin n))
  have hα0' : α ≤ 2 * ((n : ℝ) * π 0) / (L 0 + μ 0) := by
    rw [case1StepBound_def] at hα
    exact hα.trans (Finset.inf'_le (fun j : Fin n ↦ 2 * ((n : ℝ) * π j) / (L j + μ j))
      (Finset.mem_univ (0 : Fin n)))
  have hsum_pos : 0 < μ 0 + L 0 := add_pos (hμ 0) (hL 0)
  have h1 : α * (μ 0 + L 0) ≤ 2 * ((n : ℝ) * π 0) := by
    have := (le_div_iff₀ (add_pos (hL 0) (hμ 0))).mp hα0'
    linarith
  have hnπ_pos : 0 < (n : ℝ) * π 0 := mul_pos hn_pos (hπ 0)
  have h3 : (μ 0 * L 0 / ((n : ℝ) * π 0 * (μ 0 + L 0))) * α ≤ 1 / 2 := by
    have hmul_num : 2 * (μ 0 * L 0 * α) ≤ (n : ℝ) * π 0 * (μ 0 + L 0) := by
      have hα_bd : μ 0 * L 0 * α * (μ 0 + L 0) ≤ μ 0 * L 0 * (2 * ((n : ℝ) * π 0)) := by
        have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hμ 0).le (hL 0).le)
        linarith
      have hamgm : 4 * (μ 0 * L 0) ≤ (μ 0 + L 0) ^ 2 := by nlinarith [sq_nonneg (μ 0 - L 0)]
      have hmid : 2 * (μ 0 * L 0 * α) * (μ 0 + L 0) ≤ (n : ℝ) * π 0 * (μ 0 + L 0) ^ 2 := by
        have : 2 * (μ 0 * L 0 * α) * (μ 0 + L 0) ≤ 4 * (μ 0 * L 0) * ((n : ℝ) * π 0) := by
          linarith
        have hstep : 4 * (μ 0 * L 0) * ((n : ℝ) * π 0) ≤ (μ 0 + L 0) ^ 2 * ((n : ℝ) * π 0) :=
          mul_le_mul_of_nonneg_right hamgm hnπ_pos.le
        linarith
      nlinarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hnπ_pos hsum_pos) two_pos]
    linarith
  exact (mul_le_mul_of_nonneg_right hk hα0).trans h3

/-- Product `case1Rate π μ L * α ≤ 1` whenever `0 ≤ α ≤ case1StepBound π μ L`. -/
theorem case1Rate_mul_le_one {n : ℕ} [NeZero n] {π μ L : Fin n → ℝ}
    (hπ : ∀ k, 0 < π k) (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ case1StepBound π μ L) :
    case1Rate π μ L * α ≤ 1 :=
  (case1Rate_mul_le_half hπ hμ hL hα0 hα).trans (by norm_num)

/-- Step-size bound implication for Case 1: if `∑ k, π k = 1` and `α ≤ case1StepBound π μ L`, then
`α / n ≤ 2 / (μ_avg + L_avg)`. -/
theorem case1StepBound_div_n_le_avg {n : ℕ} [NeZero n] {π μ L : Fin n → ℝ}
    (hsum : ∑ k : Fin n, π k = 1) (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {α : ℝ} (hα : α ≤ case1StepBound π μ L) :
    α / (n : ℝ) ≤ 2 / (((n : ℝ)⁻¹ * ∑ k : Fin n, μ k) + ((n : ℝ)⁻¹ * ∑ k : Fin n, L k)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum_pos : 0 < ∑ k : Fin n, (L k + μ k) :=
    Finset.sum_pos (fun k _ ↦ add_pos (hL k) (hμ k)) Finset.univ_nonempty
  have hk_bd : ∀ k : Fin n, α * (L k + μ k) ≤ 2 * ((n : ℝ) * π k) := fun k ↦ by
    rw [case1StepBound_def] at hα
    have hk := hα.trans (Finset.inf'_le (fun j : Fin n ↦ 2 * ((n : ℝ) * π j) / (L j + μ j))
      (Finset.mem_univ k))
    exact (le_div_iff₀ (add_pos (hL k) (hμ k))).mp hk
  have hsum_le : α * ∑ k : Fin n, (L k + μ k) ≤ 2 * (n : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ k : Fin n, α * (L k + μ k)
        ≤ ∑ k : Fin n, 2 * ((n : ℝ) * π k) := Finset.sum_le_sum fun k _ ↦ hk_bd k
      _ = 2 * (n : ℝ) * ∑ k : Fin n, π k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 2 * (n : ℝ) := by rw [hsum, mul_one]
  have havg_pos : 0 < ((n : ℝ)⁻¹ * ∑ k : Fin n, μ k) + ((n : ℝ)⁻¹ * ∑ k : Fin n, L k) := by
    have h1 : ((n : ℝ)⁻¹ * ∑ k : Fin n, μ k) + ((n : ℝ)⁻¹ * ∑ k : Fin n, L k) =
        (n : ℝ)⁻¹ * ∑ k : Fin n, (L k + μ k) := by
      rw [Finset.sum_add_distrib]
      ring
    rw [h1]
    exact mul_pos (inv_pos.mpr hn_pos) hsum_pos
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  rw [div_le_div_iff₀ hn_pos havg_pos]
  have h1 : ((n : ℝ)⁻¹ * ∑ k : Fin n, μ k) + ((n : ℝ)⁻¹ * ∑ k : Fin n, L k) =
      (n : ℝ)⁻¹ * ∑ k : Fin n, (L k + μ k) := by
    rw [Finset.sum_add_distrib]
    ring
  rw [h1]
  calc α * ((n : ℝ)⁻¹ * ∑ k : Fin n, (L k + μ k))
      = (n : ℝ)⁻¹ * (α * ∑ k : Fin n, (L k + μ k)) := by ring
    _ ≤ (n : ℝ)⁻¹ * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
    _ = 2 := by field_simp [hn_pos.ne']
    _ ≤ 2 * (n : ℝ) := by nlinarith

/-- $O(1 / L)$ lower bound for `case1StepBound`: whenever `0 < d`, each `f k` is `μ k`-strongly
convex and `L k`-smooth (`μ k > 0`, `L k > 0`) with `L k ≤ Lmax`, and `πmin ≤ π k` (`0 < πmin`),
we have `n * πmin / Lmax ≤ case1StepBound π μ L`. -/
theorem case1StepBound_ge_div_L {n d : ℕ} [NeZero n] [NeZero d]
    {π μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {πmin Lmax : ℝ} (hπmin : 0 < πmin) (hπ_ge : ∀ k, πmin ≤ π k)
    (hLmax : 0 < Lmax) (hL_le : ∀ k, L k ≤ Lmax) :
    ((n : ℝ) * πmin) / Lmax ≤ case1StepBound π μ L := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [case1StepBound_def, Finset.le_inf'_iff]
  intro k _
  have hμ_le_L : μ k ≤ L k := (hf_sc k).le_of_hasLipschitzGrad (hf_sm k)
  have hsum_le : L k + μ k ≤ 2 * Lmax := by linarith [hL_le k]
  have hnum_le : 2 * ((n : ℝ) * πmin) ≤ 2 * ((n : ℝ) * π k) := by
    gcongr; exact hπ_ge k
  have hdiv1 : ((n : ℝ) * πmin) / Lmax = (2 * ((n : ℝ) * πmin)) / (2 * Lmax) := by
    field_simp
  rw [hdiv1]
  have hnum_nn : 0 ≤ 2 * ((n : ℝ) * π k) :=
    mul_nonneg two_pos.le (mul_nonneg hn_pos.le (hπmin.le.trans (hπ_ge k)))
  exact div_le_div₀ hnum_nn hnum_le (add_pos (hL k) (hμ k)) hsum_le

/-- Block-weighted gradient step contraction in the $(\pi \otimes \mathbf{1}_d)$-norm when each
local cost $f_k$ is $\mu_k$-strongly convex and $L_k$-smooth ($\mu_k, L_k > 0$):
$\|w - v - \alpha (\nabla F(w/(n\pi)) - \nabla F(v/(n\pi)))\|_{\pi \otimes \mathbf{1}_d}
\le (1 - C \alpha) \|w - v\|_{\pi \otimes \mathbf{1}_d}$
for $\alpha \in [0, \alpha_0]$ where $\alpha_0 = \min_k \frac{2 n \pi_k}{L_k + \mu_k}$ and
$C = \min_k \frac{\mu_k L_k}{n \pi_k (\mu_k + L_k)}$. -/
theorem blockGradStep_contraction {n d : ℕ} [NeZero n]
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ case1StepBound π μ L)
    (w v : Fin n → EuclideanSpace ℝ (Fin d)) :
    piVecNorm π ((w - α • scaledBlockGrad π g w) - (v - α • scaledBlockGrad π g v)) ≤
      (1 - case1Rate π μ L * α) * piVecNorm π (w - v) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hC_le : ∀ k : Fin n, case1Rate π μ L ≤ μ k * L k / ((n : ℝ) * π k * (μ k + L k)) := by
    intro k
    rw [case1Rate_def]
    exact Finset.inf'_le (fun j ↦ μ j * L j / ((n : ℝ) * π j * (μ j + L j))) (Finset.mem_univ k)
  have hα_k : ∀ k : Fin n, α ≤ 2 * ((n : ℝ) * π k) / (L k + μ k) := by
    intro k
    rw [case1StepBound_def] at hα
    exact hα.trans (Finset.inf'_le (fun j ↦ 2 * ((n : ℝ) * π j) / (L j + μ j)) (Finset.mem_univ k))
  have hblock : ∀ k : Fin n,
      ‖(w k - α • scaledBlockGrad π g w k) - (v k - α • scaledBlockGrad π g v k)‖ ≤
        (1 - (μ k * L k / ((n : ℝ) * π k * (μ k + L k))) * α) * ‖w k - v k‖ := by
    intro k
    have hnπ_pos : 0 < (n : ℝ) * π k := mul_pos hn_pos (hπ k)
    have hαk : α / ((n : ℝ) * π k) ≤ 2 / (μ k + L k) := by
      rw [div_le_div_iff₀ hnπ_pos (add_pos (hμ k) (hL k))]
      have h1 := (le_div_iff₀ (add_pos (hL k) (hμ k))).mp (hα_k k)
      linarith
    have hlem := gradStep_contraction_nesterov (hμ k) (hL k) (hf_sc k) (hf_sm k)
      (div_nonneg hα0 hnπ_pos.le) hαk (((n : ℝ) * π k)⁻¹ • w k) (((n : ℝ) * π k)⁻¹ • v k)
    have hscale : ((n : ℝ) * π k) •
        ((((n : ℝ) * π k)⁻¹ • w k - ((n : ℝ) * π k)⁻¹ • v k) -
          (α / ((n : ℝ) * π k)) • (scaledBlockGrad π g w k - scaledBlockGrad π g v k)) =
        (w k - α • scaledBlockGrad π g w k) - (v k - α • scaledBlockGrad π g v k) := by
      simp only [scaledBlockGrad_apply, smul_sub, smul_smul,
        mul_inv_cancel₀ hnπ_pos.ne', one_smul, mul_div_cancel₀ _ hnπ_pos.ne']
      abel
    have hLHS : ‖(w k - α • scaledBlockGrad π g w k) - (v k - α • scaledBlockGrad π g v k)‖ =
        ((n : ℝ) * π k) *
          ‖(((n : ℝ) * π k)⁻¹ • w k - ((n : ℝ) * π k)⁻¹ • v k) -
            (α / ((n : ℝ) * π k)) • (scaledBlockGrad π g w k - scaledBlockGrad π g v k)‖ := by
      rw [← hscale, norm_smul, Real.norm_of_nonneg hnπ_pos.le]
    have hRHS : ‖((n : ℝ) * π k)⁻¹ • w k - ((n : ℝ) * π k)⁻¹ • v k‖ =
        ((n : ℝ) * π k)⁻¹ * ‖w k - v k‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnπ_pos.le)]
    rw [hLHS]
    have hmul := mul_le_mul_of_nonneg_left hlem hnπ_pos.le
    rw [hRHS] at hmul
    refine hmul.trans_eq ?_
    have hne1 : (n : ℝ) * π k ≠ 0 := hnπ_pos.ne'
    have hne2 : μ k + L k ≠ 0 := (add_pos (hμ k) (hL k)).ne'
    have hpi0 : π k ≠ 0 := (hπ k).ne'
    field_simp
  have h1_nn : 0 ≤ 1 - case1Rate π μ L * α :=
    sub_nonneg.mpr (case1Rate_mul_le_one hπ hμ hL hα0 hα)
  rw [← sq_le_sq₀ (piVecNorm_nonneg _ _) (mul_nonneg h1_nn (piVecNorm_nonneg _ _)), mul_pow,
    piVecNorm_sq hπ, piVecNorm_sq hπ, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_bd : ‖(w k - α • scaledBlockGrad π g w k) - (v k - α • scaledBlockGrad π g v k)‖ ≤
      (1 - case1Rate π μ L * α) * ‖w k - v k‖ := by
    refine (hblock k).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    nlinarith [hC_le k]
  have hk_sq : ‖(w k - α • scaledBlockGrad π g w k) - (v k - α • scaledBlockGrad π g v k)‖ ^ 2 ≤
      (1 - case1Rate π μ L * α) ^ 2 * ‖w k - v k‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hk_bd 2
    simpa [mul_pow] using this
  have hmul := mul_le_mul_of_nonneg_left hk_sq (div_nonneg zero_le_one (hπ k).le)
  have hwvk : ‖(w - v) k‖ = ‖w k - v k‖ := rfl
  rw [hwvk]
  refine hmul.trans_eq ?_
  ring

/-- Contraction of $T_\alpha$ for strongly convex smooth local costs: if `W` is column-stochastic
with positive stationary vector `π` (`W *ᵥ π = π`), and each local cost $f_k$ is $\mu_k$-strongly
convex and $L_k$-smooth ($\mu_k, L_k > 0$), then for $\alpha \in [0, \alpha_0]$ with
$\alpha_0 = \min_k \frac{2 n \pi_k}{L_k + \mu_k}$, $T_\alpha$ is a $(1 - C \alpha)$-contraction
in $\|\cdot\|_{\pi \otimes \mathbf{1}_d}$, where
$C = \min_k \frac{\mu_k L_k}{n \pi_k (\mu_k + L_k)} > 0$. -/
theorem gradPushOp_contraction_case1 {n d : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.colStochastic ℝ (Fin n))
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k) (hWπ : W *ᵥ π = π)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ case1StepBound π μ L)
    (w v : Fin n → EuclideanSpace ℝ (Fin d)) :
    piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
      (1 - case1Rate π μ L * α) * piVecNorm π (w - v) := by
  have hTdiff : gradPushOp W π g α w - gradPushOp W π g α v =
      mixOp W ((w - α • scaledBlockGrad π g w) - (v - α • scaledBlockGrad π g v)) := by
    rw [gradPushOp_def, gradPushOp_def, ← mixOp_sub]
  rw [hTdiff]
  exact (piVecNorm_mixOp_le hW hπ hWπ _).trans
    (blockGradStep_contraction hπ hμ hL hf_sc hf_sm hα0 hα w v)

end Case1Lemmas

end Papers.arxiv_2407_13564

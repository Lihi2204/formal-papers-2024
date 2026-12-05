/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. S. Savchuk, M. S. Alkousa, A. S.
   Shushko, A. A. Vyguzov, F. S. Stonyakin, D. A. Pasechnyuk, A. V. Gasnikov, "Accelerated
   Bregman gradient methods for relatively smooth and relatively Lipschitz continuous
   minimization problems", arXiv:2411.16743, https://arxiv.org/abs/2411.16743. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16743.Defs

import TauCeti.Analysis.Convex.Strong

/-!
# Adaptive Fast Gradient Method with Inexact Oracle (Section 3)

Formalization of Section `\ref{sect:FGM}` (`main.tex`,
lines 258--488) of `arXiv:2411.16743`:
- Algorithm `\ref{alg:cap}` (`\eqref{eq_10}`--`\eqref{eq_14}`): Adaptive Fast Gradient Method
  with Inexact Oracle (`AdapFGM`) and iterate feasibility (`x_k ∈ Q`, `u_k ∈ Q`, `y_{k+1} ∈ Q`).
- Lemma `\ref{lem}`: quadratic lower bound `((k + 1)^2) / (8 * L) ≤ A_k` on the cumulative
  step-size weights `A_k`.
- Lemma `\ref{def3}` (`\eqref{eq:lemmafund}`): fundamental one-step energy inequality for
  `AdapFGM` under the triangular scaling property with `γ = 2` and a `(δ_k, L)`-inexact oracle.
- Theorem `\ref{theo:FGM}` (`\eqref{eq_16}`): accelerated `O(1 / (N + 1)^2)` convergence rate
  with accumulated oracle error.
- Remark 1 (`\eqref{1111}`): universality of `AdapFGM` for relatively Lipschitz continuous
  minimization problems with exact first-order information `(f, ∇f)` and tolerance `2 * δ`.

## Main declarations

- `Papers.arxiv_2411_16743.AdapFGMIterates`, `Papers.arxiv_2411_16743.AdapFGMIterates.A_nonneg`,
  `Papers.arxiv_2411_16743.AdapFGMIterates.A_succ_pos`,
  `Papers.arxiv_2411_16743.AdapFGMIterates.u_mem`,
  `Papers.arxiv_2411_16743.AdapFGMIterates.x_mem`,
  `Papers.arxiv_2411_16743.AdapFGMIterates.y_mem`: Algorithm `\ref{alg:cap}` iterates and
  convexity-based feasibility.
- `Papers.arxiv_2411_16743.adapFGM_A_growth`: Lemma `\ref{lem}`.
- `Papers.arxiv_2411_16743.adapFGM_one_step`: Lemma `\ref{def3}` (`\eqref{eq:lemmafund}`).
- `Papers.arxiv_2411_16743.adapFGM_convergence`: Theorem `\ref{theo:FGM}` (`\eqref{eq_16}`).
- `Papers.arxiv_2411_16743.IsPaperRelativelyLipschitzOn`,
  `Papers.arxiv_2411_16743.isPaperRelativelyLipschitzOn_iff`,
  `Papers.arxiv_2411_16743.adapFGM_universal_relLipschitz`: Remark 1 (`\eqref{1111}`).
- `Papers.arxiv_2411_16743.exists_adapFGM_nontrivial_witness`: nontrivial joint witness for
  Algorithm `\ref{alg:cap}` and Theorem `\ref{theo:FGM}` on `ℝ`.

## Source correspondence (`main.tex`)

- `\label{sect:FGM}`, `\eqref{eq_10}`--`\eqref{eq_14}`: `AdapFGMIterates`,
  `AdapFGMIterates.A_nonneg`, `AdapFGMIterates.A_succ_pos`, `AdapFGMIterates.u_mem`,
  `AdapFGMIterates.x_mem`, `AdapFGMIterates.y_mem`.
- `\label{lem}` (`main.tex:315-324`): `adapFGM_A_growth`.
- `\label{def3}`, `\eqref{eq:lemmafund}` (`main.tex:327-422`): `adapFGM_one_step`.
- `\label{theo:FGM}`, `\eqref{eq_16}` (`main.tex:293-300`, `426-438`): `adapFGM_convergence`.
- `\label{1111}` (`main.tex:440-487`): `IsPaperRelativelyLipschitzOn`,
  `adapFGM_universal_relLipschitz`.

## Formalization Notes

None.
-/

public section

open Filter Set Finset BigOperators
open scoped InnerProductSpace

namespace Papers.arxiv_2411_16743

/-! ### Algorithm 1: Adaptive Fast Gradient Method with Inexact Oracle -/

section Algorithm1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterate trajectory of the Adaptive Fast Gradient Method with Inexact Oracle (`AdapFGM`,
Algorithm `\ref{alg:cap}`, `\eqref{eq_10}`--`\eqref{eq_14}`). The oracle values and dual
gradients at iteration `k` may depend on `k` via `fδ k` and `gδ k` (`(f_{δ_k}, ∇f_{δ_k})`). -/
structure AdapFGMIterates (Q : Set E) (f d : E → ℝ) (fδ : ℕ → E → ℝ)
    (gδ : ℕ → E → StrongDual ℝ E) where
  /-- Primal iterate sequence `x_k`. -/
  x : ℕ → E
  /-- Extrapolated query-point sequence `y_k`. -/
  y : ℕ → E
  /-- Mirror/proximal iterate sequence `u_k`. -/
  u : ℕ → E
  /-- Step-size weight sequence `α_k`. -/
  α : ℕ → ℝ
  /-- Cumulative weight sequence `A_k`. -/
  A : ℕ → ℝ
  /-- Adaptive smoothness parameter sequence `L_k`. -/
  LSeq : ℕ → ℝ
  /-- Inexactness tolerance sequence `δ_k`. -/
  δSeq : ℕ → ℝ
  /-- Initial point feasibility `x_0 ∈ Q`. -/
  hx0 : x 0 ∈ Q
  /-- Initialization `y_0 = x_0`. -/
  hy0 : y 0 = x 0
  /-- Initialization `u_0 = x_0`. -/
  hu0 : u 0 = x 0
  /-- Initialization `α_0 = 0`. -/
  hα0 : α 0 = 0
  /-- Initialization `A_0 = 0` (`A_0 := α_0`). -/
  hA0 : A 0 = 0
  /-- Positivity of step-size weights `α_{k+1} > 0`. -/
  hα_pos : ∀ k, 0 < α (k + 1)
  /-- Positivity of adaptive smoothness estimates `L_{k+1} > 0`. -/
  hL_pos : ∀ k, 0 < LSeq (k + 1)
  /-- Cumulative weight recursion `A_{k+1} = A_k + α_{k+1}` (`\eqref{eq_11}`). -/
  hA_rec : ∀ k, A (k + 1) = A k + α (k + 1)
  /-- Quadratic scaling relation `A_{k+1} = L_{k+1} * α_{k+1}^2` (`\eqref{eq_11}`). -/
  hA_quad : ∀ k, A (k + 1) = LSeq (k + 1) * α (k + 1) ^ 2
  /-- Coupling update `y_{k+1} = (α_{k+1} / A_{k+1}) • u_k + (A_k / A_{k+1}) • x_k`
  (`\eqref{eq_12}`). -/
  hy_step : ∀ k,
    y (k + 1) = (α (k + 1) / A (k + 1)) • u k + (A k / A (k + 1)) • x k
  /-- Feasibility of proximal iterates `u_{k+1} ∈ Q` (`\eqref{eq_13}`). -/
  hu_mem : ∀ k, u (k + 1) ∈ Q
  /-- Proximal subproblem optimality `u_{k+1} ∈ argmin_{z ∈ Q} {α_{k+1} ⟪∇f_{δ_k}(y_{k+1}),`
  `z - y_{k+1}⟫ + V(z, u_k)}` (`\eqref{eq_13}`). -/
  hu_min : ∀ k,
    IsMinOn (fun z ↦ α (k + 1) * gδ k (y (k + 1)) (z - y (k + 1)) + bregmanDiv d z (u k))
      Q (u (k + 1))
  /-- Primal convex combination update
  `x_{k+1} = (α_{k+1} / A_{k+1}) • u_{k+1} + (A_k / A_{k+1}) • x_k` (`\eqref{eq_14}`). -/
  hx_step : ∀ k,
    x (k + 1) = (α (k + 1) / A (k + 1)) • u (k + 1) + (A k / A (k + 1)) • x k
  /-- Adaptive line-search exit criterion `\eqref{eq_10}`. -/
  hexit : ∀ k,
    fδ k (x (k + 1)) ≤
      oracleLin (gδ k) (fδ k) (y (k + 1)) (x (k + 1)) +
        LSeq (k + 1) * bregmanDiv d (x (k + 1)) (y (k + 1)) + δSeq k

namespace AdapFGMIterates

variable {Q : Set E} {f d : E → ℝ} {fδ : ℕ → E → ℝ} {gδ : ℕ → E → StrongDual ℝ E}

/-- Nonnegativity of all step-size weights `α_k ≥ 0`. -/
theorem α_nonneg (it : AdapFGMIterates Q f d fδ gδ) (k : ℕ) : 0 ≤ it.α k := by
  cases k with
  | zero => simp [it.hα0]
  | succ n => exact (it.hα_pos n).le

/-- Nonnegativity of all cumulative weights `A_k ≥ 0`. -/
theorem A_nonneg (it : AdapFGMIterates Q f d fδ gδ) (k : ℕ) : 0 ≤ it.A k := by
  induction k with
  | zero => simp [it.hA0]
  | succ n ih =>
    rw [it.hA_rec n]
    linarith [it.hα_pos n]

/-- Strict positivity of `A_{k+1}` for all `k : ℕ`. -/
theorem A_succ_pos (it : AdapFGMIterates Q f d fδ gδ) (k : ℕ) : 0 < it.A (k + 1) := by
  rw [it.hA_rec k]
  linarith [it.A_nonneg k, it.hα_pos k]

/-- Every mirror iterate `u_k` belongs to `Q`. -/
theorem u_mem (it : AdapFGMIterates Q f d fδ gδ) (k : ℕ) : it.u k ∈ Q := by
  cases k with
  | zero =>
    rw [it.hu0]
    exact it.hx0
  | succ n => exact it.hu_mem n

/-- Every primal iterate `x_k` belongs to `Q` when `Q` is convex. -/
theorem x_mem (it : AdapFGMIterates Q f d fδ gδ) (hQ : Convex ℝ Q) (k : ℕ) :
    it.x k ∈ Q := by
  induction k with
  | zero => exact it.hx0
  | succ n ih =>
    rw [it.hx_step n]
    have hApos : 0 < it.A (n + 1) := it.A_succ_pos n
    have ha : 0 ≤ it.α (n + 1) / it.A (n + 1) :=
      div_nonneg (it.hα_pos n).le hApos.le
    have hb : 0 ≤ it.A n / it.A (n + 1) :=
      div_nonneg (it.A_nonneg n) hApos.le
    have hab : it.α (n + 1) / it.A (n + 1) + it.A n / it.A (n + 1) = 1 := by
      rw [← add_div, add_comm, ← it.hA_rec n, div_self hApos.ne']
    exact hQ (it.hu_mem n) ih ha hb hab

/-- Every extrapolated iterate `y_{k+1}` belongs to `Q` when `Q` is convex. -/
theorem y_succ_mem (it : AdapFGMIterates Q f d fδ gδ) (hQ : Convex ℝ Q) (k : ℕ) :
    it.y (k + 1) ∈ Q := by
  rw [it.hy_step k]
  have hApos : 0 < it.A (k + 1) := it.A_succ_pos k
  have ha : 0 ≤ it.α (k + 1) / it.A (k + 1) :=
    div_nonneg (it.hα_pos k).le hApos.le
  have hb : 0 ≤ it.A k / it.A (k + 1) :=
    div_nonneg (it.A_nonneg k) hApos.le
  have hab : it.α (k + 1) / it.A (k + 1) + it.A k / it.A (k + 1) = 1 := by
    rw [← add_div, add_comm, ← it.hA_rec k, div_self hApos.ne']
  exact hQ (it.u_mem k) (it.x_mem hQ k) ha hb hab

/-- Every extrapolated iterate `y_k` belongs to `Q` when `Q` is convex. -/
theorem y_mem (it : AdapFGMIterates Q f d fδ gδ) (hQ : Convex ℝ Q) (k : ℕ) :
    it.y k ∈ Q := by
  cases k with
  | zero =>
    rw [it.hy0]
    exact it.hx0
  | succ n => exact it.y_succ_mem hQ n

end AdapFGMIterates

end Algorithm1

/-! ### Lemma 3.2: Quadratic Growth of Cumulative Step-Size Weights -/

section GrowthLemma

/-- **Lemma 3.2 (`\label{lem}`, `main.tex:315-324`)**: if `α 0 = 0`, `A 0 = 0`,
`A (k + 1) = A k + α (k + 1)` (`A_k = ∑_{i=0}^k α_i`), `A (k + 1) = LSeq (k + 1) * α (k + 1) ^ 2`
with `α (k + 1) > 0`, `0 < L`, and `LSeq (k + 1) ≤ 2 * L` for all `k`, then
`((k + 1 : ℝ) ^ 2) / (8 * L) ≤ A k` for all `k ≥ 1`. -/
theorem adapFGM_A_growth {α A LSeq : ℕ → ℝ} {L : ℝ}
    (hA0 : A 0 = 0) (hα_pos : ∀ k, 0 < α (k + 1))
    (hA_rec : ∀ k, A (k + 1) = A k + α (k + 1))
    (hA_quad : ∀ k, A (k + 1) = LSeq (k + 1) * α (k + 1) ^ 2)
    (hL : 0 < L) (hL_le : ∀ k, LSeq (k + 1) ≤ 2 * L) :
    ∀ k : ℕ, 1 ≤ k → ((k + 1 : ℝ) ^ 2) / (8 * L) ≤ A k := by
  have hA_nonneg : ∀ n : ℕ, 0 ≤ A n := by
    intro n
    induction n with
    | zero => simp [hA0]
    | succ m ih =>
      rw [hA_rec m]
      linarith [hα_pos m]
  have hsqrt_step : ∀ m : ℕ, 1 ≤ m →
      (m + 1 : ℝ) / (2 * Real.sqrt (2 * L)) ≤ Real.sqrt (A m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hα1 : 0 < α 1 := hα_pos 0
      have hA1_eq : A 1 = α 1 := by
        have h := hA_rec 0
        rw [hA0] at h
        linarith
      have hquad1 : α 1 = LSeq 1 * α 1 ^ 2 := by
        have hq := hA_quad 0
        linarith
      have hle1 : α 1 ≤ 2 * L * α 1 ^ 2 := by
        have hmul : LSeq 1 * α 1 ^ 2 ≤ 2 * L * α 1 ^ 2 :=
          mul_le_mul_of_nonneg_right (hL_le 0) (sq_nonneg (α 1))
        linarith
      have hα1_ge : 1 / (2 * L) ≤ α 1 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hA1_ge : (2 : ℝ) ^ 2 / (8 * L) ≤ A 1 := by
        rw [hA1_eq]
        have hnum : (2 : ℝ) ^ 2 / (8 * L) = 1 / (2 * L) := by ring
        linarith
      have h2L_pos : 0 < 2 * L := by positivity
      have hsq_lhs : (((1 : ℕ) + 1 : ℝ) / (2 * Real.sqrt (2 * L))) ^ 2 =
          (2 : ℝ) ^ 2 / (8 * L) := by
        push_cast
        rw [div_pow, mul_pow, Real.sq_sqrt h2L_pos.le]
        ring
      have hlhs_nonneg : 0 ≤ ((1 : ℕ) + 1 : ℝ) / (2 * Real.sqrt (2 * L)) := by positivity
      rw [← Real.sqrt_sq hlhs_nonneg, hsq_lhs]
      exact Real.sqrt_le_sqrt hA1_ge
    | succ n hn ih =>
      have h2L_pos : 0 < 2 * L := by positivity
      have hAn_nonneg : 0 ≤ A n := hA_nonneg n
      have hAn1_pos : 0 < A (n + 1) := by
        rw [hA_rec n]
        linarith [hα_pos n]
      have hquad : A (n + 1) ≤ 2 * L * α (n + 1) ^ 2 := by
        rw [hA_quad n]
        exact mul_le_mul_of_nonneg_right (hL_le n) (sq_nonneg (α (n + 1)))
      have hα_ge : Real.sqrt (A (n + 1)) / Real.sqrt (2 * L) ≤ α (n + 1) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr h2L_pos)]
        have hmul_sq :
            (Real.sqrt (A (n + 1))) ^ 2 ≤ (α (n + 1) * Real.sqrt (2 * L)) ^ 2 := by
          rw [Real.sq_sqrt hAn1_pos.le, mul_pow, Real.sq_sqrt h2L_pos.le]
          linarith
        have hrhs_nonneg : 0 ≤ α (n + 1) * Real.sqrt (2 * L) :=
          mul_nonneg (hα_pos n).le (Real.sqrt_nonneg _)
        have h := Real.sqrt_le_sqrt hmul_sq
        rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq hrhs_nonneg] at h
      have hdiff_sq :
          (Real.sqrt (A (n + 1)) + Real.sqrt (A n)) *
            (Real.sqrt (A (n + 1)) - Real.sqrt (A n)) = α (n + 1) := by
        have hsq :
            (Real.sqrt (A (n + 1)) + Real.sqrt (A n)) *
              (Real.sqrt (A (n + 1)) - Real.sqrt (A n)) = A (n + 1) - A n := by
          nlinarith [Real.sq_sqrt hAn1_pos.le, Real.sq_sqrt hAn_nonneg]
        linarith [hA_rec n]
      have hAn_le : A n ≤ A (n + 1) := by
        rw [hA_rec n]
        linarith [hα_pos n]
      have hsqrt_le : Real.sqrt (A n) ≤ Real.sqrt (A (n + 1)) := Real.sqrt_le_sqrt hAn_le
      have hsum_le :
          Real.sqrt (A (n + 1)) + Real.sqrt (A n) ≤ 2 * Real.sqrt (A (n + 1)) := by
        linarith
      have hprod_le :
          α (n + 1) ≤ 2 * Real.sqrt (A (n + 1)) *
            (Real.sqrt (A (n + 1)) - Real.sqrt (A n)) := by
        rw [← hdiff_sq]
        exact mul_le_mul_of_nonneg_right hsum_le (sub_nonneg.mpr hsqrt_le)
      have hstep : 1 / (2 * Real.sqrt (2 * L)) ≤ Real.sqrt (A (n + 1)) - Real.sqrt (A n) := by
        have hcomb :
            Real.sqrt (A (n + 1)) / Real.sqrt (2 * L) ≤
              2 * Real.sqrt (A (n + 1)) * (Real.sqrt (A (n + 1)) - Real.sqrt (A n)) :=
          hα_ge.trans hprod_le
        have hsqrt_An1_pos : 0 < Real.sqrt (A (n + 1)) := Real.sqrt_pos.mpr hAn1_pos
        rw [div_le_iff₀ (by positivity)] at hcomb ⊢
        have hcomb' :
            Real.sqrt (A (n + 1)) * 1 ≤
              Real.sqrt (A (n + 1)) *
                ((Real.sqrt (A (n + 1)) - Real.sqrt (A n)) * (2 * Real.sqrt (2 * L))) := by
          linarith
        exact le_of_mul_le_mul_left hcomb' hsqrt_An1_pos
      have hcast :
          ((n + 1 : ℕ) + 1 : ℝ) / (2 * Real.sqrt (2 * L)) =
            (n + 1 : ℝ) / (2 * Real.sqrt (2 * L)) + 1 / (2 * Real.sqrt (2 * L)) := by
        push_cast
        ring
      rw [hcast]
      linarith
  intro k hk
  have hsqrt := hsqrt_step k hk
  have h2L_pos : 0 < 2 * L := by positivity
  have hlhs_nonneg : 0 ≤ (k + 1 : ℝ) / (2 * Real.sqrt (2 * L)) := by positivity
  have hsq := mul_self_le_mul_self hlhs_nonneg hsqrt
  have hrhs : Real.sqrt (A k) * Real.sqrt (A k) = A k := Real.mul_self_sqrt (hA_nonneg k)
  have hlhs :
      ((k + 1 : ℝ) / (2 * Real.sqrt (2 * L))) * ((k + 1 : ℝ) / (2 * Real.sqrt (2 * L))) =
        ((k + 1 : ℝ) ^ 2) / (8 * L) := by
    have h1 :
        ((k + 1 : ℝ) / (2 * Real.sqrt (2 * L))) * ((k + 1 : ℝ) / (2 * Real.sqrt (2 * L))) =
          ((k + 1 : ℝ) ^ 2) / ((2 * Real.sqrt (2 * L)) ^ 2) := by
      ring
    rw [h1, mul_pow, Real.sq_sqrt h2L_pos.le]
    ring
  linarith

end GrowthLemma

/-! ### Lemma 3.3 and Theorem 3.4: One-Step Energy Bound and Convergence Rate -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Auxiliary triangular scaling bound `\eqref{re124}` (`main.tex:355-358`): under
`HasTriangularScaling Q 2 d`, the Bregman divergence between `x_{k+1}` and `y_{k+1}` (and its
reversed counterpart) is bounded by `(α_{k+1}^2 / A_{k+1}^2) * V(u_{k+1}, u_k)`. -/
private lemma adapFGM_bregmanDiv_xy_le {Q : Set E} {f d : E → ℝ} {fδ : ℕ → E → ℝ}
    {gδ : ℕ → E → StrongDual ℝ E} (it : AdapFGMIterates Q f d fδ gδ)
    (hQ : Convex ℝ Q) (htsp : HasTriangularScaling Q 2 d) (k : ℕ) :
    bregmanDiv d (it.x (k + 1)) (it.y (k + 1)) ≤
      (it.α (k + 1) ^ 2 / it.A (k + 1) ^ 2) * bregmanDiv d (it.u (k + 1)) (it.u k) ∧
    bregmanDiv d (it.y (k + 1)) (it.x (k + 1)) ≤
      (it.α (k + 1) ^ 2 / it.A (k + 1) ^ 2) * bregmanDiv d (it.u k) (it.u (k + 1)) := by
  have hApos : 0 < it.A (k + 1) := it.A_succ_pos k
  set θ : ℝ := it.α (k + 1) / it.A (k + 1)
  have hθ_nonneg : 0 ≤ θ := div_nonneg (it.hα_pos k).le hApos.le
  have hθ_le_one : θ ≤ 1 := by
    rw [div_le_one hApos, it.hA_rec k]
    linarith [it.A_nonneg k]
  have h1mθ : 1 - θ = it.A k / it.A (k + 1) := by
    dsimp [θ]
    rw [sub_eq_iff_eq_add, ← add_div, ← it.hA_rec k, div_self hApos.ne']
  have hx_eq : it.x (k + 1) = (1 - θ) • it.x k + θ • it.u (k + 1) := by
    rw [it.hx_step k, h1mθ, add_comm]
  have hy_eq : it.y (k + 1) = (1 - θ) • it.x k + θ • it.u k := by
    rw [it.hy_step k, h1mθ, add_comm]
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ_nonneg, hθ_le_one⟩
  have hx_mem : it.x k ∈ Q := it.x_mem hQ k
  have hu_mem : it.u k ∈ Q := it.u_mem k
  have hu1_mem : it.u (k + 1) ∈ Q := it.hu_mem k
  have hpow : θ ^ (2 : ℝ) = it.α (k + 1) ^ 2 / it.A (k + 1) ^ 2 := by
    rw [Real.rpow_two, div_pow]
  have htsp' := Optimization.hasTriangularScalingOn_iff.mp htsp
  constructor
  · have h1 := htsp' (it.x k) hx_mem (it.u (k + 1)) hu1_mem (it.u k) hu_mem θ hθ_mem
    rw [← hx_eq, ← hy_eq, hpow] at h1
    exact h1
  · have h2 := htsp' (it.x k) hx_mem (it.u k) hu_mem (it.u (k + 1)) hu1_mem θ hθ_mem
    rw [← hx_eq, ← hy_eq, hpow] at h2
    exact h2

/-- **Lemma 3.3 (`\label{def3}`, `\eqref{eq:lemmafund}`, `main.tex:327-422`)**: for Algorithm 1
under `Convex ℝ Q`, `ConvexOn ℝ Q d`, `∀ z ∈ Q, DifferentiableAt ℝ d z`,
`HasTriangularScaling Q 2 d`, and a `(δ_k, L)`-inexact oracle `(fδ k, gδ k)` at each step `k`,
every point `x ∈ Q` satisfies
`A (k + 1) * f (x (k + 1)) - A k * f (x k) + bregmanDiv d x (u (k + 1)) - bregmanDiv d x (u k)`
`≤ α (k + 1) * f x + 2 * δSeq k * A (k + 1)`. -/
theorem adapFGM_one_step {Q : Set E} {f d : E → ℝ} {fδ : ℕ → E → ℝ}
    {gδ : ℕ → E → StrongDual ℝ E} {L : ℝ} (it : AdapFGMIterates Q f d fδ gδ)
    (hQ : Convex ℝ Q) (hd_conv : ConvexOn ℝ Q d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (htsp : HasTriangularScaling Q 2 d)
    (hor : ∀ k, IsInexactOracle Q (it.δSeq k) L d f (fδ k) (gδ k))
    (k : ℕ) {x : E} (hx : x ∈ Q) :
    it.A (k + 1) * f (it.x (k + 1)) - it.A k * f (it.x k) +
        bregmanDiv d x (it.u (k + 1)) - bregmanDiv d x (it.u k) ≤
      it.α (k + 1) * f x + 2 * it.δSeq k * it.A (k + 1) := by
  have hx_mem : it.x k ∈ Q := it.x_mem hQ k
  have hx1_mem : it.x (k + 1) ∈ Q := it.x_mem hQ (k + 1)
  have hy1_mem : it.y (k + 1) ∈ Q := it.y_succ_mem hQ k
  have hu1_mem : it.u (k + 1) ∈ Q := it.hu_mem k
  have hApos : 0 < it.A (k + 1) := it.A_succ_pos k
  have hαpos : 0 < it.α (k + 1) := it.hα_pos k
  -- Step 1: Combine oracle lower bound at `x_{k+1}` with exit criterion `\eqref{eq_10}`
  have hor_val : f (it.x (k + 1)) - it.δSeq k ≤ fδ k (it.x (k + 1)) :=
    oracle_val_sub_le (hor k) hx1_mem
  have hexit := it.hexit k
  have hstep1 :
      f (it.x (k + 1)) ≤
        oracleLin (gδ k) (fδ k) (it.y (k + 1)) (it.x (k + 1)) +
          it.LSeq (k + 1) * bregmanDiv d (it.x (k + 1)) (it.y (k + 1)) + 2 * it.δSeq k := by
    linarith
  -- Step 2: Apply triangular scaling `\eqref{re124}` and `A_{k+1} = L_{k+1} * α_{k+1}^2`
  have htsp_xy := (adapFGM_bregmanDiv_xy_le it hQ htsp k).1
  have hL_tsp :
      it.LSeq (k + 1) * bregmanDiv d (it.x (k + 1)) (it.y (k + 1)) ≤
        (1 / it.A (k + 1)) * bregmanDiv d (it.u (k + 1)) (it.u k) := by
    have hmul := mul_le_mul_of_nonneg_left htsp_xy (it.hL_pos k).le
    have hcoeff :
        it.LSeq (k + 1) * (it.α (k + 1) ^ 2 / it.A (k + 1) ^ 2) = 1 / it.A (k + 1) := by
      have hquad := it.hA_quad k
      field_simp [hApos.ne']
      linarith
    rwa [← mul_assoc, hcoeff] at hmul
  -- Step 3: Affine decomposition of `oracleLin` along `x_{k+1}`
  have hlin_split :
      it.A (k + 1) * oracleLin (gδ k) (fδ k) (it.y (k + 1)) (it.x (k + 1)) =
        it.A k * oracleLin (gδ k) (fδ k) (it.y (k + 1)) (it.x k) +
          it.α (k + 1) * oracleLin (gδ k) (fδ k) (it.y (k + 1)) (it.u (k + 1)) := by
    rw [oracleLin_def, oracleLin_def, oracleLin_def, it.hx_step k]
    have hvec :
        ((it.α (k + 1) / it.A (k + 1)) • it.u (k + 1) + (it.A k / it.A (k + 1)) • it.x k) -
          it.y (k + 1) =
        (it.α (k + 1) / it.A (k + 1)) • (it.u (k + 1) - it.y (k + 1)) +
          (it.A k / it.A (k + 1)) • (it.x k - it.y (k + 1)) := by
      have h1 :
          (it.α (k + 1) / it.A (k + 1) + it.A k / it.A (k + 1)) • it.y (k + 1) =
            it.y (k + 1) := by
        rw [← add_div, add_comm, ← it.hA_rec k, div_self hApos.ne', one_smul]
      calc
        ((it.α (k + 1) / it.A (k + 1)) • it.u (k + 1) + (it.A k / it.A (k + 1)) • it.x k) -
            it.y (k + 1) =
          ((it.α (k + 1) / it.A (k + 1)) • it.u (k + 1) + (it.A k / it.A (k + 1)) • it.x k) -
            (it.α (k + 1) / it.A (k + 1) + it.A k / it.A (k + 1)) • it.y (k + 1) := by
              rw [h1]
        _ = (it.α (k + 1) / it.A (k + 1)) • (it.u (k + 1) - it.y (k + 1)) +
              (it.A k / it.A (k + 1)) • (it.x k - it.y (k + 1)) := by
              rw [add_smul, smul_sub, smul_sub]
              abel
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hrec := it.hA_rec k
    have hA_ne : it.A (k + 1) ≠ 0 := hApos.ne'
    have h1 :
        it.A (k + 1) * (fδ k (it.y (k + 1)) +
          (it.α (k + 1) / it.A (k + 1) * gδ k (it.y (k + 1)) (it.u (k + 1) - it.y (k + 1)) +
            it.A k / it.A (k + 1) * gδ k (it.y (k + 1)) (it.x k - it.y (k + 1)))) =
          it.A (k + 1) * fδ k (it.y (k + 1)) +
            it.α (k + 1) * gδ k (it.y (k + 1)) (it.u (k + 1) - it.y (k + 1)) +
            it.A k * gδ k (it.y (k + 1)) (it.x k - it.y (k + 1)) := by
      field_simp [hA_ne]
      ring
    rw [h1, hrec]
    ring
  -- Step 4: Multiply `hstep1` by `A_{k+1}` and apply oracle lower bound at `x_k`
  have hA_step1 :
      it.A (k + 1) * f (it.x (k + 1)) ≤
        it.A k * f (it.x k) +
          it.α (k + 1) * oracleLin (gδ k) (fδ k) (it.y (k + 1)) (it.u (k + 1)) +
          bregmanDiv d (it.u (k + 1)) (it.u k) + 2 * it.δSeq k * it.A (k + 1) := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith [hstep1, hL_tsp] :
      f (it.x (k + 1)) ≤
        oracleLin (gδ k) (fδ k) (it.y (k + 1)) (it.x (k + 1)) +
          (1 / it.A (k + 1)) * bregmanDiv d (it.u (k + 1)) (it.u k) + 2 * it.δSeq k) hApos.le
    have hcancel :
        it.A (k + 1) * ((1 / it.A (k + 1)) * bregmanDiv d (it.u (k + 1)) (it.u k)) =
          bregmanDiv d (it.u (k + 1)) (it.u k) := by
      field_simp [hApos.ne']
    have hor_xk : oracleLin (gδ k) (fδ k) (it.y (k + 1)) (it.x k) ≤ f (it.x k) :=
      oracleLin_le_self (hor k) hx_mem hy1_mem
    have hAk_le :
        it.A k * oracleLin (gδ k) (fδ k) (it.y (k + 1)) (it.x k) ≤ it.A k * f (it.x k) :=
      mul_le_mul_of_nonneg_left hor_xk (it.A_nonneg k)
    linarith
  -- Step 5: Apply Lemma 3.1 (`bregman_three_point_linear_min`) to `\eqref{eq_13}`
  have hmin_clm :
      IsMinOn (fun z ↦ (it.α (k + 1) • gδ k (it.y (k + 1))) (z - it.y (k + 1)) +
        bregmanDiv d z (it.u k)) Q (it.u (k + 1)) := by
    intro z hz
    simpa [smul_apply, smul_eq_mul] using it.hu_min k hz
  have h3pt := bregman_three_point_linear_min hd_conv hu1_mem hx hmin_clm
    (hd_diff (it.u (k + 1)) hu1_mem)
  simp only [smul_apply, smul_eq_mul] at h3pt
  -- Step 6: Combine `h3pt` with oracle lower bound at `x`
  have hor_x : oracleLin (gδ k) (fδ k) (it.y (k + 1)) x ≤ f x :=
    oracleLin_le_self (hor k) hx hy1_mem
  have hα_or_x :
      it.α (k + 1) * oracleLin (gδ k) (fδ k) (it.y (k + 1)) x ≤ it.α (k + 1) * f x :=
    mul_le_mul_of_nonneg_left hor_x hαpos.le
  rw [oracleLin_def] at hA_step1 hα_or_x
  linarith

/-- Telescoping bound `\eqref{eq_20}` (`main.tex:428-430`): summing Lemma 3.3 from `0` to `N - 1`
yields `A N * f (x N) ≤ A N * f x + bregmanDiv d x (u 0) - bregmanDiv d x (u N)`
`+ 2 * ∑ k ∈ Finset.range N, A (k + 1) * δSeq k`. -/
theorem adapFGM_telescope {Q : Set E} {f d : E → ℝ} {fδ : ℕ → E → ℝ}
    {gδ : ℕ → E → StrongDual ℝ E} {L : ℝ} (it : AdapFGMIterates Q f d fδ gδ)
    (hQ : Convex ℝ Q) (hd_conv : ConvexOn ℝ Q d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (htsp : HasTriangularScaling Q 2 d)
    (hor : ∀ k, IsInexactOracle Q (it.δSeq k) L d f (fδ k) (gδ k))
    (N : ℕ) {x : E} (hx : x ∈ Q) :
    it.A N * f (it.x N) ≤
      it.A N * f x + bregmanDiv d x (it.u 0) - bregmanDiv d x (it.u N) +
        2 * ∑ k ∈ Finset.range N, it.A (k + 1) * it.δSeq k := by
  induction N with
  | zero =>
    simp [it.hA0]
  | succ n ih =>
    have hstep := adapFGM_one_step it hQ hd_conv hd_diff htsp hor n hx
    have hrec : it.A (n + 1) * f x = it.A n * f x + it.α (n + 1) * f x := by
      rw [it.hA_rec n, add_mul]
    rw [Finset.sum_range_succ]
    linarith

/-- **Theorem 3.4 (`\label{theo:FGM}`, `\eqref{eq_16}`, `main.tex:293-300`, `426-438`)**: under
`1`-strong convexity of `d` on `Q` (or convexity + differentiability so `V(x_*, u_N) ≥ 0`),
triangular scaling with `γ = 2`, `(δ_k, L)`-inexact oracles, `0 < L`, `LSeq (k + 1) ≤ 2 * L`,
and `bregmanDiv d xStar (x 0) ≤ R ^ 2`, after `N ≥ 1` iterations of Algorithm 1:
`f (x N) - f xStar ≤ 8 * L * R ^ 2 / ((N + 1 : ℝ) ^ 2)`
`+ (2 * ∑ k ∈ Finset.range N, A (k + 1) * δSeq k) / A N`. -/
theorem adapFGM_convergence {Q : Set E} {f d : E → ℝ} {fδ : ℕ → E → ℝ}
    {gδ : ℕ → E → StrongDual ℝ E} {L R : ℝ} (it : AdapFGMIterates Q f d fδ gδ)
    (hQ : Convex ℝ Q) (hd_sc : StrongConvexOn Q 1 d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (htsp : HasTriangularScaling Q 2 d)
    (hor : ∀ k, IsInexactOracle Q (it.δSeq k) L d f (fδ k) (gδ k))
    (hL : 0 < L) (hL_le : ∀ k, it.LSeq (k + 1) ≤ 2 * L)
    (hR_nonneg : 0 ≤ R) (hδ_nonneg : ∀ k, 0 ≤ it.δSeq k)
    {xStar : E} (hxStar : xStar ∈ Q) (hR : bregmanDiv d xStar (it.x 0) ≤ R ^ 2)
    {N : ℕ} (hN : 1 ≤ N) :
    f (it.x N) - f xStar ≤
      8 * L * R ^ 2 / ((N + 1 : ℝ) ^ 2) +
        (2 * ∑ k ∈ Finset.range N, it.A (k + 1) * it.δSeq k) / it.A N := by
  have hd_conv : ConvexOn ℝ Q d := strongConvexOn_zero.mp (hd_sc.mono zero_le_one)
  have htel := adapFGM_telescope it hQ hd_conv hd_diff htsp hor N hxStar
  have hdiv_nonneg : 0 ≤ bregmanDiv d xStar (it.u N) :=
    bregmanDiv_nonneg hd_sc hd_diff hxStar (it.u_mem N)
  rw [it.hu0] at htel
  have hAN_bound :
      it.A N * (f (it.x N) - f xStar) ≤
        R ^ 2 + 2 * ∑ k ∈ Finset.range N, it.A (k + 1) * it.δSeq k := by
    linarith
  have hAN_ge : ((N + 1 : ℝ) ^ 2) / (8 * L) ≤ it.A N :=
    adapFGM_A_growth it.hA0 it.hα_pos it.hA_rec it.hA_quad hL hL_le N hN
  have hlow_pos : 0 < ((N + 1 : ℝ) ^ 2) / (8 * L) := by positivity
  have hAN_pos : 0 < it.A N := lt_of_lt_of_le hlow_pos hAN_ge
  have hdiv_AN :
      f (it.x N) - f xStar ≤
        R ^ 2 / it.A N + (2 * ∑ k ∈ Finset.range N, it.A (k + 1) * it.δSeq k) / it.A N := by
    rw [← add_div, le_div_iff₀ hAN_pos]
    linarith
  have hR2_nonneg : 0 ≤ R ^ 2 := pow_nonneg hR_nonneg 2
  have hterm1 : R ^ 2 / it.A N ≤ 8 * L * R ^ 2 / ((N + 1 : ℝ) ^ 2) := by
    have h1 : R ^ 2 / it.A N ≤ R ^ 2 / (((N + 1 : ℝ) ^ 2) / (8 * L)) :=
      div_le_div_of_nonneg_left hR2_nonneg hlow_pos hAN_ge
    have h2 : R ^ 2 / (((N + 1 : ℝ) ^ 2) / (8 * L)) = 8 * L * R ^ 2 / ((N + 1 : ℝ) ^ 2) := by
      field_simp [hL.ne']
    rwa [h2] at h1
  have hsum_nonneg : 0 ≤ (2 * ∑ k ∈ Finset.range N, it.A (k + 1) * it.δSeq k) / it.A N := by
    refine div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)) hAN_pos.le
    exact mul_nonneg (it.A_succ_pos k).le (hδ_nonneg k)
  linarith [hterm1, hdiv_AN, hsum_nonneg]

end Convergence

/-! ### Remark 1: Universality for Relatively Lipschitz Continuous Problems -/

section Universality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Relaxed `(L, δ)`-relative smoothness inequalities characterizing a relatively Lipschitz
continuous function `f` on `Q` (`main.tex:445, 479`):
1. `f x ≤ f y + ⟪∇f(y), x - y⟫ + L * V(x, y) + L * V(y, x) + δ` for all `x, y ∈ Q`, and
2. `0 ≤ ⟪∇f(y), x - y⟫ + L * V(x, y) + δ` for all `x, y ∈ Q`. -/
def IsPaperRelativelyLipschitzOn (Q : Set E) (L δ : ℝ) (d f : E → ℝ) : Prop :=
  (∀ x ∈ Q, ∀ y ∈ Q,
    f x ≤ f y + fderiv ℝ f y (x - y) + L * bregmanDiv d x y + L * bregmanDiv d y x + δ) ∧
  (∀ x ∈ Q, ∀ y ∈ Q,
    0 ≤ fderiv ℝ f y (x - y) + L * bregmanDiv d x y + δ)

@[simp, grind =]
theorem isPaperRelativelyLipschitzOn_iff {Q : Set E} {L δ : ℝ} {d f : E → ℝ} :
    IsPaperRelativelyLipschitzOn Q L δ d f ↔
      (∀ x ∈ Q, ∀ y ∈ Q,
        f x ≤ f y + fderiv ℝ f y (x - y) + L * bregmanDiv d x y + L * bregmanDiv d y x + δ) ∧
      (∀ x ∈ Q, ∀ y ∈ Q,
        0 ≤ fderiv ℝ f y (x - y) + L * bregmanDiv d x y + δ) :=
  Iff.rfl

/-- **Remark 1 (`\label{1111}`, `main.tex:440-487`)**: if `f` satisfies
`IsPaperRelativelyLipschitzOn Q L δ d f` and step `k` of Algorithm 1 uses exact first-order
information `(f, fderiv ℝ f)` with `L ≤ LSeq (k + 1)`, then `f (x (k + 1)) ≤ f (y (k + 1)) + δ`
and the adaptive line-search exit criterion `\eqref{eq_10}` holds whenever `2 * δ ≤ δ_k`. -/
theorem adapFGM_universal_relLipschitz {Q : Set E} {d f : E → ℝ} {L δ : ℝ}
    {x y u : ℕ → E} {α A LSeq : ℕ → ℝ} {k : ℕ}
    (hrel : IsPaperRelativelyLipschitzOn Q L δ d f)
    (hd_conv : ConvexOn ℝ Q d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (htsp : HasTriangularScaling Q 2 d)
    (hx_mem : x k ∈ Q) (hu_mem : u k ∈ Q) (hu1_mem : u (k + 1) ∈ Q)
    (hx1_mem : x (k + 1) ∈ Q) (hy1_mem : y (k + 1) ∈ Q)
    (hα_pos : 0 < α (k + 1)) (hA_nonneg : 0 ≤ A k) (hL_pos : 0 < LSeq (k + 1))
    (hA_rec : A (k + 1) = A k + α (k + 1))
    (hA_quad : A (k + 1) = LSeq (k + 1) * α (k + 1) ^ 2)
    (hy_step : y (k + 1) = (α (k + 1) / A (k + 1)) • u k + (A k / A (k + 1)) • x k)
    (hx_step : x (k + 1) = (α (k + 1) / A (k + 1)) • u (k + 1) + (A k / A (k + 1)) • x k)
    (hu_min : IsMinOn
      (fun z ↦ α (k + 1) * fderiv ℝ f (y (k + 1)) (z - y (k + 1)) + bregmanDiv d z (u k))
      Q (u (k + 1)))
    (hL_le : L ≤ LSeq (k + 1)) :
    f (x (k + 1)) ≤ f (y (k + 1)) + δ ∧
    f (x (k + 1)) ≤
      oracleLin (fderiv ℝ f) f (y (k + 1)) (x (k + 1)) +
        LSeq (k + 1) * bregmanDiv d (x (k + 1)) (y (k + 1)) + 2 * δ := by
  have hApos : 0 < A (k + 1) := by linarith
  have hdiv_nonneg : ∀ z₁ ∈ Q, ∀ z₂ ∈ Q, 0 ≤ bregmanDiv d z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂
    have htan := (strongConvexOn_zero.mpr hd_conv).add_add_le_of_hasFDerivWithinAt hz₂ hz₁
      (hd_diff z₂ hz₂).hasFDerivAt.hasFDerivWithinAt
    change 0 ≤ bregmanDivergence d z₁ z₂
    rw [bregmanDivergence_def]
    linarith
  have hdiv_xy_nonneg : 0 ≤ bregmanDiv d (x (k + 1)) (y (k + 1)) :=
    hdiv_nonneg (x (k + 1)) hx1_mem (y (k + 1)) hy1_mem
  have hdiv_yx_nonneg : 0 ≤ bregmanDiv d (y (k + 1)) (x (k + 1)) :=
    hdiv_nonneg (y (k + 1)) hy1_mem (x (k + 1)) hx1_mem
  -- Upper inequality with `LSeq (k + 1) ≥ L`
  have hup0 := hrel.1 (x (k + 1)) hx1_mem (y (k + 1)) hy1_mem
  have hL1 : L * bregmanDiv d (x (k + 1)) (y (k + 1)) ≤
      LSeq (k + 1) * bregmanDiv d (x (k + 1)) (y (k + 1)) :=
    mul_le_mul_of_nonneg_right hL_le hdiv_xy_nonneg
  have hL2 : L * bregmanDiv d (y (k + 1)) (x (k + 1)) ≤
      LSeq (k + 1) * bregmanDiv d (y (k + 1)) (x (k + 1)) :=
    mul_le_mul_of_nonneg_right hL_le hdiv_yx_nonneg
  -- Triangular scaling on both `(x_{k+1}, y_{k+1})` and `(y_{k+1}, x_{k+1})`
  set θ : ℝ := α (k + 1) / A (k + 1)
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hα_pos.le hApos.le, ?_⟩
    rw [div_le_one hApos]
    linarith
  have h1mθ : 1 - θ = A k / A (k + 1) := by
    dsimp [θ]
    rw [sub_eq_iff_eq_add, ← add_div, ← hA_rec, div_self hApos.ne']
  have hx_eq : x (k + 1) = (1 - θ) • x k + θ • u (k + 1) := by
    rw [hx_step, h1mθ, add_comm]
  have hy_eq : y (k + 1) = (1 - θ) • x k + θ • u k := by
    rw [hy_step, h1mθ, add_comm]
  have htsp' := Optimization.hasTriangularScalingOn_iff.mp htsp
  have htsp1 := htsp' (x k) hx_mem (u (k + 1)) hu1_mem (u k) hu_mem θ hθ_mem
  have htsp2 := htsp' (x k) hx_mem (u k) hu_mem (u (k + 1)) hu1_mem θ hθ_mem
  rw [← hx_eq, ← hy_eq, Real.rpow_two, div_pow] at htsp1 htsp2
  have hcoeff : LSeq (k + 1) * (α (k + 1) ^ 2 / A (k + 1) ^ 2) = 1 / A (k + 1) := by
    field_simp [hApos.ne']
    linarith
  have hLtsp1 :
      LSeq (k + 1) * bregmanDiv d (x (k + 1)) (y (k + 1)) ≤
        (1 / A (k + 1)) * bregmanDiv d (u (k + 1)) (u k) := by
    have h := mul_le_mul_of_nonneg_left htsp1 hL_pos.le
    rwa [← mul_assoc, hcoeff] at h
  have hLtsp2 :
      LSeq (k + 1) * bregmanDiv d (y (k + 1)) (x (k + 1)) ≤
        (1 / A (k + 1)) * bregmanDiv d (u k) (u (k + 1)) := by
    have h := mul_le_mul_of_nonneg_left htsp2 hL_pos.le
    rwa [← mul_assoc, hcoeff] at h
  -- Difference `x_{k+1} - y_{k+1} = (α_{k+1} / A_{k+1}) • (u_{k+1} - u_k)`
  have hdiff_xy : x (k + 1) - y (k + 1) = (α (k + 1) / A (k + 1)) • (u (k + 1) - u k) := by
    rw [hx_step, hy_step, smul_sub]
    abel
  have hgrad_xy :
      fderiv ℝ f (y (k + 1)) (x (k + 1) - y (k + 1)) =
        (1 / A (k + 1)) * (α (k + 1) * fderiv ℝ f (y (k + 1)) (u (k + 1) - u k)) := by
    rw [hdiff_xy, map_smul, smul_eq_mul]
    ring
  -- Inequality `\eqref{1111}`
  have heq1111 :
      f (x (k + 1)) ≤
        f (y (k + 1)) +
          (1 / A (k + 1)) *
            (α (k + 1) * fderiv ℝ f (y (k + 1)) (u (k + 1) - u k) +
              bregmanDiv d (u (k + 1)) (u k) + bregmanDiv d (u k) (u (k + 1))) + δ := by
    linarith
  -- Apply Lemma 3.1 (`bregman_three_point_linear_min`) at `x = u_k`
  have hmin_clm :
      IsMinOn (fun z ↦ (α (k + 1) • fderiv ℝ f (y (k + 1))) (z - y (k + 1)) +
        bregmanDiv d z (u k)) Q (u (k + 1)) := by
    intro z hz
    simpa [smul_apply, smul_eq_mul] using hu_min hz
  have h3pt := bregman_three_point_linear_min hd_conv hu1_mem hu_mem hmin_clm
    (hd_diff (u (k + 1)) hu1_mem)
  simp only [smul_apply, smul_eq_mul, bregmanDivergence_self, add_zero] at h3pt
  have hlin_diff :
      fderiv ℝ f (y (k + 1)) (u (k + 1) - y (k + 1)) -
        fderiv ℝ f (y (k + 1)) (u k - y (k + 1)) =
      fderiv ℝ f (y (k + 1)) (u (k + 1) - u k) := by
    rw [← map_sub]
    congr 1
    abel
  have hinner_nonpos :
      α (k + 1) * fderiv ℝ f (y (k + 1)) (u (k + 1) - u k) +
        bregmanDiv d (u (k + 1)) (u k) + bregmanDiv d (u k) (u (k + 1)) ≤ 0 := by
    nlinarith [h3pt, hlin_diff]
  have hscaled_nonpos :
      (1 / A (k + 1)) *
        (α (k + 1) * fderiv ℝ f (y (k + 1)) (u (k + 1) - u k) +
          bregmanDiv d (u (k + 1)) (u k) + bregmanDiv d (u k) (u (k + 1))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hinner_nonpos
  have hfirst : f (x (k + 1)) ≤ f (y (k + 1)) + δ := by linarith
  -- Second inequality using `0 ≤ ⟪∇f(y_{k+1}), x_{k+1} - y_{k+1}⟫ + L * V(x_{k+1}, y_{k+1}) + δ`
  have hlow := hrel.2 (x (k + 1)) hx1_mem (y (k + 1)) hy1_mem
  have hsecond :
      f (x (k + 1)) ≤
        oracleLin (fderiv ℝ f) f (y (k + 1)) (x (k + 1)) +
          LSeq (k + 1) * bregmanDiv d (x (k + 1)) (y (k + 1)) + 2 * δ := by
    rw [oracleLin_def]
    linarith
  exact ⟨hfirst, hsecond⟩

end Universality

/-! ### Nontrivial Joint Witness -/

section Witness

/-- Joint nontrivial witness for Algorithm 1 (`AdapFGMIterates`) and Theorem 3.4 on `Q = Set.univ`
in `ℝ` with `f(x) = (1 / 2) * x ^ 2`, `d(x) = (1 / 2) * x ^ 2`, `x 0 = 1`, `L = 1`, and
`δSeq k = 0`, exhibiting a genuine step `x 1 ≠ x 0` (`x 1 = 0`, `x 0 = 1`). -/
theorem exists_adapFGM_nontrivial_witness :
    let Q : Set ℝ := Set.univ
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let d : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    ∃ it : AdapFGMIterates Q f d (fun _ ↦ f) (fun _ ↦ fderiv ℝ f),
      it.x 0 = 1 ∧ it.x 1 ≠ it.x 0 ∧ (∀ k, it.δSeq k = 0) ∧ (∀ k, it.LSeq (k + 1) ≤ 2 * 1) ∧
      Convex ℝ Q ∧ StrongConvexOn Q 1 d ∧ (∀ z ∈ Q, DifferentiableAt ℝ d z) ∧
      HasTriangularScaling Q 2 d ∧
      (∀ k, IsInexactOracle Q (it.δSeq k) 1 d f (f) (fderiv ℝ f)) ∧
      bregmanDiv d 0 (it.x 0) ≤ (1 : ℝ) ^ 2 ∧
      f (it.x 1) - f 0 ≤
        8 * 1 * (1 : ℝ) ^ 2 / ((1 + 1 : ℝ) ^ 2) +
          (2 * ∑ k ∈ Finset.range 1, it.A (k + 1) * it.δSeq k) / it.A 1 := by
  let Q : Set ℝ := Set.univ
  let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
  let d : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
  have hd_norm : d = fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    ext x
    simp [d, Real.norm_eq_abs]
  have hf_apply : ∀ y v : ℝ, fderiv ℝ f y v = y * v := by
    intro y v
    have hd1 : HasDerivAt f y y := by
      have hid : HasDerivAt (fun x : ℝ ↦ x) 1 y := hasDerivAt_id y
      have hmul : HasDerivAt (fun x : ℝ ↦ x * x) (1 * y + y * 1) y := hid.mul hid
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * y) y := by
        simpa only [pow_two, one_mul, mul_one, two_mul] using hmul
      simpa [f] using hsq.const_mul (1 / 2 : ℝ)
    rw [hd1.hasFDerivAt.fderiv]
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  have hbreg : ∀ x y : ℝ, bregmanDiv d x y = (1 / 2 : ℝ) * (x - y) ^ 2 := by
    intro x y
    change bregmanDivergence d x y = (1 / 2 : ℝ) * (x - y) ^ 2
    rw [bregmanDivergence_def, hf_apply]
    dsimp [d]
    ring
  -- Define explicit constant-step sequence with `LSeq k = 1`:
  -- `A 0 = 0`, `α (k + 1) = (1 + Real.sqrt (1 + 4 * A k)) / 2`, `A (k + 1) = A k + α (k + 1)`
  -- and after step 0 (`x 0 = 1`, `α 1 = 1`, `A 1 = 1`, `y 1 = 1`, `u 1 = 0`, `x 1 = 0`),
  -- all subsequent iterates stay at the minimizer `0`!
  let pairSeq : ℕ → ℝ × ℝ := fun k ↦
    Nat.rec (0, 0)
      (fun _ p ↦
        let Ak := p.2
        let αk1 := (1 + Real.sqrt (1 + 4 * Ak)) / 2
        (αk1, Ak + αk1)) k
  let αSeq : ℕ → ℝ := fun k ↦ (pairSeq k).1
  let ASeq : ℕ → ℝ := fun k ↦ (pairSeq k).2
  have hα0 : αSeq 0 = 0 := rfl
  have hA0 : ASeq 0 = 0 := rfl
  have hα_succ : ∀ k, αSeq (k + 1) = (1 + Real.sqrt (1 + 4 * ASeq k)) / 2 := fun _ ↦ rfl
  have hA_rec : ∀ k, ASeq (k + 1) = ASeq k + αSeq (k + 1) := fun _ ↦ rfl
  have hα_pos : ∀ k, 0 < αSeq (k + 1) := by
    intro k
    rw [hα_succ k]
    have h := Real.sqrt_nonneg (1 + 4 * ASeq k)
    linarith
  have hA_nonneg : ∀ k, 0 ≤ ASeq k := by
    intro k
    induction k with
    | zero => simp [hA0]
    | succ n ih =>
      rw [hA_rec n]
      linarith [hα_pos n]
  have hA_quad : ∀ k, ASeq (k + 1) = (1 : ℝ) * αSeq (k + 1) ^ 2 := by
    intro k
    rw [one_mul, hA_rec k, hα_succ k]
    have hdisc : 0 ≤ 1 + 4 * ASeq k := by linarith [hA_nonneg k]
    have hsq := Real.sq_sqrt hdisc
    nlinarith
  have hα1 : αSeq 1 = 1 := by
    have h := hα_succ 0
    rw [hA0] at h
    norm_num at h
    exact h
  have hA1 : ASeq 1 = 1 := by
    have h : ASeq 1 = ASeq 0 + αSeq 1 := hA_rec 0
    rw [hA0, hα1, zero_add] at h
    exact h
  let xSeq : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let ySeq : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else 0
  let uSeq : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
  let it : AdapFGMIterates Q f d (fun _ ↦ f) (fun _ ↦ fderiv ℝ f) :=
    { x := xSeq
      y := ySeq
      u := uSeq
      α := αSeq
      A := ASeq
      LSeq := fun _ ↦ 1
      δSeq := fun _ ↦ 0
      hx0 := Set.mem_univ _
      hy0 := rfl
      hu0 := rfl
      hα0 := hα0
      hA0 := hA0
      hα_pos := hα_pos
      hL_pos := fun _ ↦ zero_lt_one
      hA_rec := hA_rec
      hA_quad := hA_quad
      hy_step := by
        intro k
        cases k with
        | zero =>
          simp [ySeq, uSeq, xSeq, hα1, hA1, hA0]
        | succ n =>
          simp [ySeq, uSeq, xSeq]
      hu_mem := fun _ ↦ Set.mem_univ _
      hu_min := by
        intro k z _
        cases k with
        | zero =>
          change αSeq 1 * fderiv ℝ f (ySeq 1) (uSeq 1 - ySeq 1) +
              bregmanDiv d (uSeq 1) (uSeq 0) ≤
            αSeq 1 * fderiv ℝ f (ySeq 1) (z - ySeq 1) + bregmanDiv d z (uSeq 0)
          have hy1 : ySeq 1 = 1 := rfl
          have hu1 : uSeq 1 = 0 := rfl
          have hu0 : uSeq 0 = 1 := rfl
          rw [hy1, hu1, hu0, hα1, hf_apply, hf_apply, hbreg, hbreg]
          nlinarith [sq_nonneg z]
        | succ n =>
          change αSeq (n + 2) * fderiv ℝ f (ySeq (n + 2)) (uSeq (n + 2) - ySeq (n + 2)) +
              bregmanDiv d (uSeq (n + 2)) (uSeq (n + 1)) ≤
            αSeq (n + 2) * fderiv ℝ f (ySeq (n + 2)) (z - ySeq (n + 2)) +
              bregmanDiv d z (uSeq (n + 1))
          have hyn : ySeq (n + 2) = 0 := by simp [ySeq]
          have hun1 : uSeq (n + 1) = 0 := by simp [uSeq]
          have hun2 : uSeq (n + 2) = 0 := by simp [uSeq]
          rw [hyn, hun1, hun2, hf_apply, hf_apply, hbreg, hbreg]
          nlinarith [sq_nonneg z]
      hx_step := by
        intro k
        cases k with
        | zero =>
          simp [xSeq, uSeq, hA0, hA1]
        | succ n =>
          simp [xSeq, uSeq]
      hexit := by
        intro k
        rw [oracleLin_def, hf_apply, hbreg]
        dsimp [f]
        nlinarith }
  have hsc : StrongConvexOn Q 1 d := by
    rw [hd_norm]
    exact Optimization.strongConvexOn_half_norm_sq convex_univ
  have hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z := by
    intro z _
    have hsq : DifferentiableAt ℝ (fun w : ℝ ↦ w ^ 2) z := by
      have hmul : DifferentiableAt ℝ (fun w : ℝ ↦ w * w) z :=
        (differentiableAt_id : DifferentiableAt ℝ (fun w : ℝ ↦ w) z).mul
          (differentiableAt_id : DifferentiableAt ℝ (fun w : ℝ ↦ w) z)
      simpa only [pow_two] using hmul
    exact hsq.const_mul (1 / 2 : ℝ)
  have htsp : HasTriangularScaling Q 2 d := by
    rw [hd_norm]
    exact Optimization.hasTriangularScalingOn_half_norm_sq Q
  have hor : ∀ k : ℕ, IsInexactOracle Q (it.δSeq k) 1 d f f (fderiv ℝ f) := by
    intro k
    have hδ : it.δSeq k = 0 := rfl
    rw [hδ]
    have hconv : ConvexOn ℝ Q f := strongConvexOn_zero.mp (hsc.mono zero_le_one)
    have hsm : Optimization.IsRelativelySmoothOn Q 1 d f := by
      intro x _ y _
      change f x - f y - fderiv ℝ f y (x - y) ≤ 1 * bregmanDiv d x y
      rw [hf_apply, hbreg]
      dsimp [f]
      linarith
    exact Optimization.IsInexactBregmanOracleOn.of_isRelativelySmoothOn hconv hdiff hsm
  have hconv_bound := adapFGM_convergence it convex_univ hsc hdiff htsp hor one_pos
    (fun _ ↦ by norm_num) zero_le_one (fun _ ↦ le_rfl) (Set.mem_univ (0 : ℝ))
    (by change bregmanDiv d 0 1 ≤ (1 : ℝ) ^ 2; rw [hbreg]; norm_num) (le_refl 1)
  refine ⟨it, rfl, ?_, fun _ ↦ rfl, fun _ ↦ by norm_num, convex_univ, hsc, hdiff, htsp,
    hor, ?_, ?_⟩
  · change xSeq 1 ≠ xSeq 0
    simp [xSeq]
  · change bregmanDiv d 0 1 ≤ (1 : ℝ) ^ 2
    rw [hbreg]
    norm_num
  · simpa [f] using hconv_bound

end Witness

end Papers.arxiv_2411_16743

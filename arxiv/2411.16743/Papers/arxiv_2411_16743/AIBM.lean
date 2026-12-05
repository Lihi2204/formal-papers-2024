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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Adaptive Intermediate Bregman Method for Relatively Smooth Functions

Formalization of Section 5 of `arXiv:2411.16743`
(`main.tex`, lines 830–1121):
- Accumulated affine estimate sequence `Ψ_k(x)` (`\eqref{Psi_smooth_case}`) and its Bregman
  three-point proximal lower bound (`\label{ineq:psi_smooth}`, Lemma 5.5.1 of Ben-Tal and
  Nemirovski 2001).
- Adaptive Intermediate Bregman Method (`AIBMIterates`, Algorithm 4 `\label{alg:AIBM}`) with
  step-size ordering `\eqref{eq:order}`, intermediate parameter `p ∈ [1, 2]`, and triangular
  scaling exponent `γ ∈ (1, 2]`.
- Repaired invariant `d(x_0) + A_k f(y_k) - 2 E_k ≤ Ψ_k^*`
  (Lemma `\label{lemma_upper_bound_Ak_fk}`, `\eqref{upper_bound_Ak_fk}`) and adaptive rate bound
  (Corollary `\label{corr_rate_adaptive}`, `\eqref{adaptive_estimate}`).
- Power-integral step-size sum bound via `intervalIntegral.integral_rpow` and repaired adaptive
  convergence rate (Theorem `\label{the:rate_adaptive_alg}`, `\eqref{rate:AIBM}`).
- Euclidean specialization, variable-`p` AIBM update rule
  (`\label{rem:alg_with_var_p}`, Algorithm 5 `\label{Adap_Lp:AIBM}`), and exact-oracle
  specialization (`δ_k = 0`).

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2411_16743.psiEst`, `Papers.arxiv_2411_16743.psiEst_lower_bound`:
  accumulated model `Ψ_k(x)` (`\eqref{Psi_smooth_case}`) and Lemma 5.1.
- `Papers.arxiv_2411_16743.AIBMIterates`: iterate and parameter trajectory of Algorithm 4.
- `Papers.arxiv_2411_16743.aibm_psiStar_lower_bound`,
  `Papers.arxiv_2411_16743.aibm_psiStar_lower_bound_zero`: repaired Lemma 5.2.
- `Papers.arxiv_2411_16743.aibm_adaptive_estimate`: repaired Corollary 5.3.
- `Papers.arxiv_2411_16743.aibm_alpha_sum_integral_bound`,
  `Papers.arxiv_2411_16743.aibm_convergence`: power-integral bound and repaired Theorem 5.4.
- `Papers.arxiv_2411_16743.aibm_euclidean_rate`,
  `Papers.arxiv_2411_16743.varPAIBMEstimate`,
  `Papers.arxiv_2411_16743.VarPAIBMUpdate`,
  `Papers.arxiv_2411_16743.varPAIBM_step_spec`,
  `Papers.arxiv_2411_16743.aibm_exact_oracle_rate`: Remarks 3–5.
- `Papers.arxiv_2411_16743.exists_aibm_nontrivial_witness`: non-vacuity witness for
  `AIBMIterates`.

## Source correspondence (`main.tex`)

- `\eqref{Psi_smooth_case}`: `psiEst`, `psiEst_def`, `psiEst_apply`, `psiEst_zero`, `psiEst_succ`.
- `\label{ineq:psi_smooth}`: `psiEst_lower_bound`.
- `\label{alg:AIBM}`, `\eqref{eq:order}`: `AIBMIterates`, `AIBMIterates.sum_alpha`,
  `AIBMIterates.y_mem`, `AIBMIterates.w_mem`, `AIBMIterates.A_pos`, `AIBMIterates.B_pos`.
- `\label{lemma_upper_bound_Ak_fk}`, `\eqref{upper_bound_Ak_fk}`: `aibm_psiStar_lower_bound`,
  `aibm_psiStar_lower_bound_zero`.
- `\label{corr_rate_adaptive}`, `\eqref{adaptive_estimate}`: `aibm_adaptive_estimate`.
- `main.tex:1051-1060`: `aibm_alpha_sum_integral_bound`.
- `\label{the:rate_adaptive_alg}`, `\eqref{rate:AIBM}`: `aibm_convergence`.
- `\label{rem:exact_setting}`: `aibm_euclidean_rate`.
- `\label{rem:alg_with_var_p}`, `\label{Adap_Lp:AIBM}`: `varPAIBMEstimate`, `VarPAIBMUpdate`,
  `varPAIBM_step_spec`.
- `main.tex:1114-1120`: `aibm_exact_oracle_rate`.

## Formalization Notes

- In Lemma `\ref{lemma_upper_bound_Ak_fk}` (`\eqref{upper_bound_Ak_fk}`, `main.tex:920,931-932,
  980-986`), Corollary `\ref{corr_rate_adaptive}` (`\eqref{adaptive_estimate}`, `main.tex:994`),
  and Theorem `\ref{the:rate_adaptive_alg}` (`\eqref{rate:AIBM}`, `main.tex:1028`) of
  `arXiv:2411.16743v1`, passing from the line-search exit inequalities on `f_{\delta_0}(y_0)` and
  `f_{\delta_k}(w_k)` to true objective values `f(y_0)` and `f(w_k)` via the `(δ_i, L)`-oracle
  bound `f(u) - δ_i ≤ f_{\delta_i}(u)` incurs an additional `B_i δ_i` error at each step,
  giving `2 E_k = 2 ∑_{i=0}^k B_i δ_i` rather than `E_k`, and correspondingly a factor of `2` in
  front of `(k + 2 p)^{p - 1} max_{0 ≤ i ≤ k} δ_i` (and in Remark `\ref{rem:exact_setting}`).
- In Algorithm `\ref{alg:AIBM}` (`main.tex:894,897,905,941`), Line 2 sets `z_0 = x_0` before
  Line 5 computes `y_0 = \arg\min_{x ∈ Q} Ψ_0(x)`, whereas the `k = 1` induction step of Lemma
  `\ref{lemma_upper_bound_Ak_fk}` (`main.tex:941`) applies Lemma `\ref{ineq:psi_smooth}` (`Ψ_0`
  minimality) at `z_0`, requiring `z_0 = y_0 = \arg\min_{x ∈ Q} Ψ_0(x)` (matching Algorithm 1 of
  Kamzolov, Gasnikov & Dvurechensky 2021); `AIBMIterates` records `hz0_eq : z 0 = y 0` so
  `z_k = \arg\min_{x ∈ Q} Ψ_k(x)` holds uniformly for all `k ≥ 0`.
- At `k = 0` (`main.tex:930`), `d(y_0) = V(y_0, x_0)` uses `d(x_0) = 0` alongside first-order
  optimality of `x_0 = \arg\min_{x ∈ Q} d(x)` (`V(y_0, x_0) ≤ d(y_0) - d(x_0)`).
  `aibm_psiStar_lower_bound` proves `d(x_0) + A_k f(y_k) - 2 E_k ≤ Ψ_k^*` unconditionally, while
  `aibm_psiStar_lower_bound_zero`, `aibm_adaptive_estimate`, and `aibm_convergence` specialize to
  `d(x_0) = 0` as assumed in Theorem `\ref{the:rate_adaptive_alg}` (`V(x_*, x_0) = d(x_*)`).
-/

public section

open Filter Set Finset BigOperators MeasureTheory

namespace Papers.arxiv_2411_16743

/-! ### Estimate function and Lemma 5.1 -/

section EstimateFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper proving `ConvexOn ℝ Q` for any continuous-linear affine map `w ↦ c + ℓ (w - x₀)`. -/
private theorem convexOn_const_add_clm_sub {Q : Set E} (hQ : Convex ℝ Q) (c : ℝ)
    (ℓ : StrongDual ℝ E) (x₀ : E) :
    ConvexOn ℝ Q (fun w ↦ c + ℓ (w - x₀)) := by
  refine ⟨hQ, fun u _ v _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsub : a • u + b • v - x₀ = a • (u - x₀) + b • (v - x₀) := by
    calc
      a • u + b • v - x₀ = a • u + b • v - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (u - x₀) + b • (v - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hc : (a + b) * c = c := by rw [hab, one_mul]
  linarith

/-- Accumulated affine estimate function `Ψ_k(x) = d(x) + ∑_{i=0}^k α_i l_{δ_i}(x_i, x)` for
time-varying inexact oracles `(fδ i, gδ i)` (`\eqref{Psi_smooth_case}`, `main.tex:878`). -/
noncomputable def psiEst (d : E → ℝ) (fδ : ℕ → E → ℝ) (gδ : ℕ → E → StrongDual ℝ E)
    (α : ℕ → ℝ) (xSeq : ℕ → E) (k : ℕ) (x : E) : ℝ :=
  d x + ∑ i ∈ Finset.range (k + 1), α i * oracleLin (gδ i) (fδ i) (xSeq i) x

/-- Unapplied definitional equality for `psiEst`. -/
theorem psiEst_def (d : E → ℝ) (fδ : ℕ → E → ℝ) (gδ : ℕ → E → StrongDual ℝ E)
    (α : ℕ → ℝ) (xSeq : ℕ → E) (k : ℕ) :
    psiEst d fδ gδ α xSeq k =
      fun x ↦ d x + ∑ i ∈ Finset.range (k + 1), α i * oracleLin (gδ i) (fδ i) (xSeq i) x := by
  ext x; rfl

/-- Pointwise evaluation of `psiEst`. -/
@[simp, grind =]
theorem psiEst_apply (d : E → ℝ) (fδ : ℕ → E → ℝ) (gδ : ℕ → E → StrongDual ℝ E)
    (α : ℕ → ℝ) (xSeq : ℕ → E) (k : ℕ) (x : E) :
    psiEst d fδ gδ α xSeq k x =
      d x + ∑ i ∈ Finset.range (k + 1), α i * oracleLin (gδ i) (fδ i) (xSeq i) x := by rfl

/-- Initial estimate function `Ψ_0(x) = d(x) + α_0 l_{δ_0}(x_0, x)`. -/
theorem psiEst_zero (d : E → ℝ) (fδ : ℕ → E → ℝ) (gδ : ℕ → E → StrongDual ℝ E)
    (α : ℕ → ℝ) (xSeq : ℕ → E) (x : E) :
    psiEst d fδ gδ α xSeq 0 x = d x + α 0 * oracleLin (gδ 0) (fδ 0) (xSeq 0) x := by
  simp [psiEst_apply]

/-- Recursive step `Ψ_{k+1}(x) = Ψ_k(x) + α_{k+1} l_{δ_{k+1}}(x_{k+1}, x)`. -/
theorem psiEst_succ (d : E → ℝ) (fδ : ℕ → E → ℝ) (gδ : ℕ → E → StrongDual ℝ E)
    (α : ℕ → ℝ) (xSeq : ℕ → E) (k : ℕ) (x : E) :
    psiEst d fδ gδ α xSeq (k + 1) x =
      psiEst d fδ gδ α xSeq k x + α (k + 1) * oracleLin (gδ (k + 1)) (fδ (k + 1))
        (xSeq (k + 1)) x := by
  simp [psiEst_apply, Finset.sum_range_succ, add_assoc]

/-- **Lemma 5.1 (`\label{ineq:psi_smooth}`, Lemma 5.5.1 of Ben-Tal & Nemirovski 2001)**:
if `x ∈ Q` minimizes `Ψ_k` over a convex set `Q` for a convex differentiable prox-function `d`,
then `Ψ_k(x) + V(y, x) ≤ Ψ_k(y)` for all `y ∈ Q`. -/
theorem psiEst_lower_bound {Q : Set E} {d : E → ℝ} {fδ : ℕ → E → ℝ}
    {gδ : ℕ → E → StrongDual ℝ E} {α : ℕ → ℝ} {xSeq : ℕ → E} {k : ℕ} {x y : E}
    (hQ : Convex ℝ Q) (hd_conv : ConvexOn ℝ Q d) (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hx : x ∈ Q) (hy : y ∈ Q)
    (hmin : IsMinOn (psiEst d fδ gδ α xSeq k) Q x) :
    psiEst d fδ gδ α xSeq k x + bregmanDiv d y x ≤ psiEst d fδ gδ α xSeq k y := by
  let φ : E → ℝ := fun w ↦
    ∑ i ∈ Finset.range (k + 1), α i * oracleLin (gδ i) (fδ i) (xSeq i) w +
      (d x + fderiv ℝ d x (w - x))
  have hφ_conv : ConvexOn ℝ Q φ := by
    refine ⟨hQ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    simp only [φ, oracleLin_def, smul_eq_mul]
    have hsum :
        ∑ i ∈ Finset.range (k + 1),
          α i * (fδ i (xSeq i) + gδ i (xSeq i) (a • u + b • v - xSeq i)) =
        a * ∑ i ∈ Finset.range (k + 1), α i * (fδ i (xSeq i) + gδ i (xSeq i) (u - xSeq i)) +
        b * ∑ i ∈ Finset.range (k + 1), α i * (fδ i (xSeq i) + gδ i (xSeq i) (v - xSeq i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : a • u + b • v - xSeq i = a • (u - xSeq i) + b • (v - xSeq i) := by
        calc
          a • u + b • v - xSeq i = a • u + b • v - (a + b) • xSeq i := by rw [hab, one_smul]
          _ = a • (u - xSeq i) + b • (v - xSeq i) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 : (a + b) * (α i * fδ i (xSeq i)) = α i * fδ i (xSeq i) := by rw [hab, one_mul]
      linarith
    have hsubx : a • u + b • v - x = a • (u - x) + b • (v - x) := by
      calc
        a • u + b • v - x = a • u + b • v - (a + b) • x := by rw [hab, one_smul]
        _ = a • (u - x) + b • (v - x) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsum, hsubx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : (a + b) * d x = d x := by rw [hab, one_mul]
    linarith
  have hφ_diff : DifferentiableAt ℝ φ x := by
    refine DifferentiableAt.add (DifferentiableAt.fun_sum fun i _ ↦ ?_) ?_
    · exact ((differentiableAt_const _).add ((gδ i (xSeq i)).differentiableAt.comp x
        (differentiableAt_id.sub (differentiableAt_const _)))).const_mul (α i)
    · exact (differentiableAt_const _).add ((fderiv ℝ d x).differentiableAt.comp x
        (differentiableAt_id.sub (differentiableAt_const _)))
  have hpsi_eq : ∀ w : E, psiEst d fδ gδ α xSeq k w = φ w + bregmanDiv d w x := by
    intro w
    have hb : bregmanDiv d w x = d w - d x - fderiv ℝ d x (w - x) := bregmanDivergence_def d w x
    rw [psiEst_apply, hb]
    dsimp only [φ]
    ring
  have hmin' : IsMinOn (fun w ↦ φ w + bregmanDiv d w x) Q x := fun w hw ↦ by
    change φ x + bregmanDiv d x x ≤ φ w + bregmanDiv d w x
    have hw_le : psiEst d fδ gδ α xSeq k x ≤ psiEst d fδ gδ α xSeq k w := hmin hw
    linarith [hpsi_eq x, hpsi_eq w]
  have h3 := bregman_three_point_convex_min hφ_conv hd_conv hx hy hmin' hφ_diff (hd_diff x hx)
  have hb0 : bregmanDiv d x x = 0 := bregmanDivergence_self d x
  linarith [hpsi_eq x, hpsi_eq y]

end EstimateFunction

/-! ### Algorithm 4 (AIBM), Lemma 5.2, and Corollary 5.3 -/

section AlgorithmAndInvariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterate and parameter trajectory generated by Algorithm 4 (`\label{alg:AIBM}`, AIBM) under
the standing step-size order condition `\eqref{eq:order}` (`0 < α_k ≤ B_k ≤ A_k`). -/
structure AIBMIterates (Q : Set E) (d : E → ℝ) (fδ : ℕ → E → ℝ)
    (gδ : ℕ → E → StrongDual ℝ E) where
  /-- Auxiliary query iterates `x_k`. -/
  x : ℕ → E
  /-- Primal output iterates `y_k`. -/
  y : ℕ → E
  /-- Mirror/estimate minimizer iterates `z_k`. -/
  z : ℕ → E
  /-- Extrapolated trial iterates `w_k`. -/
  w : ℕ → E
  /-- Step-size weights `α_k`. -/
  α : ℕ → ℝ
  /-- Cumulative weights `A_k`. -/
  A : ℕ → ℝ
  /-- Scaling weights `B_k`. -/
  B : ℕ → ℝ
  /-- Adaptive relative smoothness estimates `L_k`. -/
  LSeq : ℕ → ℝ
  /-- Per-iteration oracle inexactness tolerances `δ_k`. -/
  δSeq : ℕ → ℝ
  /-- Intermediate parameter `p ∈ [1, 2]`. -/
  p : ℝ
  /-- Triangular scaling exponent `γ ∈ (1, 2]`. -/
  γ : ℝ
  /-- `p ∈ [1, 2]`. -/
  hp_mem : p ∈ Set.Icc 1 2
  /-- `γ ∈ (1, 2]`. -/
  hγ_mem : γ ∈ Set.Ioc 1 2
  /-- Feasibility of `x_0`. -/
  hx0_mem : x 0 ∈ Q
  /-- `x_0 = \arg\min_{x ∈ Q} d(x)` (Line 2). -/
  hx0_min : IsMinOn d Q (x 0)
  /-- Positivity of initial smoothness estimate `L_0 > 0`. -/
  hL0_pos : 0 < LSeq 0
  /-- Initial weight `α_0 = 1 / L_0` (Lines 4, 7). -/
  hα0 : α 0 = 1 / LSeq 0
  /-- Initial scaling `B_0 = α_0` (Line 7). -/
  hB0 : B 0 = α 0
  /-- Initial cumulative weight `A_0 = α_0` (Line 7). -/
  hA0 : A 0 = α 0
  /-- Feasibility of `y_0`. -/
  hy0_mem : y 0 ∈ Q
  /-- `y_0 = \arg\min_{x ∈ Q} Ψ_0(x)` (Line 5). -/
  hy0_min : IsMinOn (psiEst d fδ gδ α x 0) Q (y 0)
  /-- Initial estimate minimizer `z_0 = y_0` so `z_k = \arg\min_{x ∈ Q} Ψ_k(x)` for all `k ≥ 0`
  (`main.tex:941`, repairing the Line 2 typo `z_0 = x_0`). -/
  hz0_eq : z 0 = y 0
  /-- Line-search exit condition at `k = 0` (Line 3). -/
  hexit0 : fδ 0 (y 0) ≤ oracleLin (gδ 0) (fδ 0) (x 0) (y 0) +
    LSeq 0 * bregmanDiv d (y 0) (x 0) + δSeq 0
  /-- Positivity of `L_k` for `k ≥ 1`. -/
  hLk_pos : ∀ k ≥ 1, 0 < LSeq k
  /-- Formula for `α_k` for `k ≥ 1` (Line 11). -/
  hαk : ∀ k ≥ 1, α k = (1 / LSeq k) * (1 + (k : ℝ) / (2 * p)) ^ ((p - 1) * (γ - 1))
  /-- Formula for `B_k` for `k ≥ 1` (Line 12). -/
  hBk : ∀ k ≥ 1, B k = (LSeq k * α k ^ γ) ^ (1 / (γ - 1))
  /-- Standing order inequality `0 < α_k ≤ B_k ≤ A_k` (`\eqref{eq:order}`). -/
  horder : ∀ k ≥ 1, 0 < α k ∧ α k ≤ B k ∧ B k ≤ A k
  /-- Coupling update `x_k` for `k ≥ 1` (Line 13). -/
  hxk : ∀ k ≥ 1, x k = (α k / B k) • z (k - 1) + (1 - α k / B k) • y (k - 1)
  /-- Feasibility of `z_k` for `k ≥ 1`. -/
  hzk_mem : ∀ k ≥ 1, z k ∈ Q
  /-- `z_k = \arg\min_{x ∈ Q} Ψ_k(x)` for `k ≥ 1` (Line 14). -/
  hzk_min : ∀ k ≥ 1, IsMinOn (psiEst d fδ gδ α x k) Q (z k)
  /-- Extrapolated point `w_k` for `k ≥ 1` (Line 15). -/
  hwk : ∀ k ≥ 1, w k = (α k / B k) • z k + (1 - α k / B k) • y (k - 1)
  /-- Line-search exit condition for `k ≥ 1` (Line 10). -/
  hexitk : ∀ k ≥ 1, fδ k (w k) ≤ oracleLin (gδ k) (fδ k) (x k) (w k) +
    LSeq k * bregmanDiv d (w k) (x k) + δSeq k
  /-- Cumulative update `A_k = A_{k-1} + α_k` for `k ≥ 1` (Line 17). -/
  hAk : ∀ k ≥ 1, A k = A (k - 1) + α k
  /-- Output convex combination `y_k` for `k ≥ 1` (Line 18). -/
  hyk : ∀ k ≥ 1, y k = (B k / A k) • w k + (1 - B k / A k) • y (k - 1)

namespace AIBMIterates

variable {Q : Set E} {d : E → ℝ} {fδ : ℕ → E → ℝ} {gδ : ℕ → E → StrongDual ℝ E}

/-- Positivity of `L_k` for all `k : ℕ`. -/
theorem LSeq_pos (it : AIBMIterates Q d fδ gδ) (k : ℕ) : 0 < it.LSeq k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact it.hL0_pos
  · exact it.hLk_pos k hk

/-- Positivity of `α_k` for all `k : ℕ`. -/
theorem α_pos (it : AIBMIterates Q d fδ gδ) (k : ℕ) : 0 < it.α k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [it.hα0]; exact one_div_pos.mpr it.hL0_pos
  · exact (it.horder k hk).1

/-- Nonnegativity of `α_k` for all `k : ℕ`. -/
theorem α_nonneg (it : AIBMIterates Q d fδ gδ) (k : ℕ) : 0 ≤ it.α k := (it.α_pos k).le

/-- Positivity of `B_k` for all `k : ℕ`. -/
theorem B_pos (it : AIBMIterates Q d fδ gδ) (k : ℕ) : 0 < it.B k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [it.hB0]; exact it.α_pos 0
  · exact lt_of_lt_of_le (it.horder k hk).1 (it.horder k hk).2.1

/-- Positivity of `A_k` for all `k : ℕ`. -/
theorem A_pos (it : AIBMIterates Q d fδ gδ) (k : ℕ) : 0 < it.A k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [it.hA0]; exact it.α_pos 0
  · exact lt_of_lt_of_le (it.B_pos k) (it.horder k hk).2.2

/-- Cumulative weight identity `A_k = ∑_{i=0}^k α_i`. -/
theorem sum_alpha (it : AIBMIterates Q d fδ gδ) (k : ℕ) :
    it.A k = ∑ i ∈ Finset.range (k + 1), it.α i := by
  induction k with
  | zero => simp [it.hA0]
  | succ k ih =>
    rw [it.hAk (k + 1) (Nat.succ_pos k), Nat.add_sub_cancel, ih,
      Finset.sum_range_succ (it.α) (k + 1)]

/-- Feasibility of `z_k` for all `k : ℕ`. -/
theorem z_mem (it : AIBMIterates Q d fδ gδ) (k : ℕ) : it.z k ∈ Q := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [it.hz0_eq]; exact it.hy0_mem
  · exact it.hzk_mem k hk

/-- Minimality of `z_k` for `Ψ_k` over `Q` for all `k : ℕ`. -/
theorem z_min (it : AIBMIterates Q d fδ gδ) (k : ℕ) :
    IsMinOn (psiEst d fδ gδ it.α it.x k) Q (it.z k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [it.hz0_eq]; exact it.hy0_min
  · exact it.hzk_min k hk

/-- Joint feasibility of `x_k`, `w_k` (`k ≥ 1`), and `y_k` in a convex set `Q`. -/
theorem x_w_y_mem (it : AIBMIterates Q d fδ gδ) (hQ : Convex ℝ Q) :
    ∀ k : ℕ, it.x k ∈ Q ∧ (1 ≤ k → it.w k ∈ Q) ∧ it.y k ∈ Q := by
  intro k
  induction k with
  | zero => exact ⟨it.hx0_mem, fun h ↦ absurd h (by omega), it.hy0_mem⟩
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hord := it.horder (k + 1) hk1
    have hBpos : 0 < it.B (k + 1) := lt_of_lt_of_le hord.1 hord.2.1
    have hApos : 0 < it.A (k + 1) := lt_of_lt_of_le hBpos hord.2.2
    have hθ0 : 0 ≤ it.α (k + 1) / it.B (k + 1) := div_nonneg hord.1.le hBpos.le
    have hθ1 : 0 ≤ 1 - it.α (k + 1) / it.B (k + 1) :=
      sub_nonneg.mpr ((div_le_one hBpos).mpr hord.2.1)
    have hx_mem : it.x (k + 1) ∈ Q := by
      rw [it.hxk (k + 1) hk1, Nat.add_sub_cancel]
      exact hQ (it.z_mem k) ih.2.2 hθ0 hθ1 (by ring)
    have hw_mem : it.w (k + 1) ∈ Q := by
      rw [it.hwk (k + 1) hk1, Nat.add_sub_cancel]
      exact hQ (it.hzk_mem (k + 1) hk1) ih.2.2 hθ0 hθ1 (by ring)
    have hτ0 : 0 ≤ it.B (k + 1) / it.A (k + 1) := div_nonneg hBpos.le hApos.le
    have hτ1 : 0 ≤ 1 - it.B (k + 1) / it.A (k + 1) :=
      sub_nonneg.mpr ((div_le_one hApos).mpr hord.2.2)
    have hy_mem : it.y (k + 1) ∈ Q := by
      rw [it.hyk (k + 1) hk1, Nat.add_sub_cancel]
      exact hQ hw_mem ih.2.2 hτ0 hτ1 (by ring)
    exact ⟨hx_mem, fun _ ↦ hw_mem, hy_mem⟩

/-- Feasibility of `x_k` in `Q`. -/
theorem x_mem (it : AIBMIterates Q d fδ gδ) (hQ : Convex ℝ Q) (k : ℕ) : it.x k ∈ Q :=
  (it.x_w_y_mem hQ k).1

/-- Feasibility of `w_k` in `Q` for `k ≥ 1`. -/
theorem w_mem (it : AIBMIterates Q d fδ gδ) (hQ : Convex ℝ Q) {k : ℕ} (hk : 1 ≤ k) :
    it.w k ∈ Q := (it.x_w_y_mem hQ k).2.1 hk

/-- Feasibility of `y_k` in `Q`. -/
theorem y_mem (it : AIBMIterates Q d fδ gδ) (hQ : Convex ℝ Q) (k : ℕ) : it.y k ∈ Q :=
  (it.x_w_y_mem hQ k).2.2

/-- Exact algebraic expression `B_i = (1 + i / (2 p)) ^ (p - 1) * α_i` (`main.tex:1065-1066`). -/
theorem B_eq_factor_mul_α (it : AIBMIterates Q d fδ gδ) (i : ℕ) :
    it.B i = (1 + (i : ℝ) / (2 * it.p)) ^ (it.p - 1) * it.α i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [it.hB0]; simp
  · have hγ1_ne : it.γ - 1 ≠ 0 := (sub_pos.mpr it.hγ_mem.1).ne'
    have hLi : 0 < it.LSeq i := it.hLk_pos i hi
    have hαi : 0 < it.α i := (it.horder i hi).1
    have hp_pos : 0 < it.p := lt_of_lt_of_le zero_lt_one it.hp_mem.1
    have hbase : 0 < 1 + (i : ℝ) / (2 * it.p) := by positivity
    rw [it.hBk i hi]
    have hpow : it.α i ^ it.γ = it.α i * it.α i ^ (it.γ - 1) := by
      conv_lhs => rw [show it.γ = 1 + (it.γ - 1) by ring]
      rw [Real.rpow_add hαi, Real.rpow_one]
    have hLα : it.LSeq i * it.α i ^ it.γ = (it.LSeq i * it.α i) * it.α i ^ (it.γ - 1) := by
      rw [hpow]; ring
    rw [hLα, Real.mul_rpow (mul_pos hLi hαi).le (Real.rpow_nonneg hαi.le _)]
    have hcancel_α : (it.α i ^ (it.γ - 1)) ^ (1 / (it.γ - 1)) = it.α i := by
      rw [← Real.rpow_mul hαi.le, mul_one_div_cancel hγ1_ne, Real.rpow_one]
    have hLα_eq : it.LSeq i * it.α i =
        (1 + (i : ℝ) / (2 * it.p)) ^ ((it.p - 1) * (it.γ - 1)) := by
      rw [it.hαk i hi]; field_simp [hLi.ne']
    rw [hcancel_α, hLα_eq, ← Real.rpow_mul hbase.le]
    have hexp : (it.p - 1) * (it.γ - 1) * (1 / (it.γ - 1)) = it.p - 1 := by field_simp [hγ1_ne]
    rw [hexp]

/-- Algebraic relation `1 / B_k = L_k * (α_k / B_k) ^ γ` (`main.tex:964`). -/
theorem inv_B_eq_L_mul_div_rpow (it : AIBMIterates Q d fδ gδ) {k : ℕ} (hk : 1 ≤ k) :
    1 / it.B k = it.LSeq k * (it.α k / it.B k) ^ it.γ := by
  have hγ1_ne : it.γ - 1 ≠ 0 := (sub_pos.mpr it.hγ_mem.1).ne'
  have hLk : 0 < it.LSeq k := it.hLk_pos k hk
  have hαk : 0 < it.α k := (it.horder k hk).1
  have hBk : 0 < it.B k := it.B_pos k
  have hBk_pow : it.B k ^ (it.γ - 1) = it.LSeq k * it.α k ^ it.γ := by
    rw [it.hBk k hk, ← Real.rpow_mul (mul_pos hLk (Real.rpow_pos_of_pos hαk _)).le,
      one_div_mul_cancel hγ1_ne, Real.rpow_one]
  have hBk_γ : it.B k ^ it.γ = it.B k * it.B k ^ (it.γ - 1) := by
    conv_lhs => rw [show it.γ = 1 + (it.γ - 1) by ring]
    rw [Real.rpow_add hBk, Real.rpow_one]
  rw [Real.div_rpow hαk.le hBk.le, hBk_γ, hBk_pow]
  field_simp [hBk.ne', hLk.ne', (Real.rpow_pos_of_pos hαk it.γ).ne']

end AIBMIterates

/-- First-order optimality consequence for `x_0 = \arg\min_{x ∈ Q} d(x)`:
`V(y, x_0) ≤ d(y) - d(x_0)` for all `y ∈ Q`. -/
private theorem bregmanDiv_le_sub_of_isMinOn {Q : Set E} {d : E → ℝ} {x₀ y : E}
    (hQ : Convex ℝ Q) (hd_conv : ConvexOn ℝ Q d) (hx₀ : x₀ ∈ Q) (hy : y ∈ Q)
    (hmin : IsMinOn d Q x₀) (hd_diff : DifferentiableAt ℝ d x₀) :
    bregmanDiv d y x₀ ≤ d y - d x₀ := by
  let φ : E → ℝ := fun w ↦ 0 + fderiv ℝ d x₀ (w - x₀)
  have hφ_conv : ConvexOn ℝ Q φ := convexOn_const_add_clm_sub hQ 0 (fderiv ℝ d x₀) x₀
  have hφ_diff : DifferentiableAt ℝ φ x₀ :=
    (differentiableAt_const 0).add ((fderiv ℝ d x₀).differentiableAt.comp x₀
      (differentiableAt_id.sub (differentiableAt_const _)))
  have hsum_eq : ∀ w : E, φ w + bregmanDiv d w x₀ = d w - d x₀ := by
    intro w
    have hb : bregmanDiv d w x₀ = d w - d x₀ - fderiv ℝ d x₀ (w - x₀) :=
      bregmanDivergence_def d w x₀
    rw [hb]; dsimp only [φ]; ring
  have hmin' : IsMinOn (fun w ↦ φ w + bregmanDiv d w x₀) Q x₀ := fun w hw ↦ by
    change φ x₀ + bregmanDiv d x₀ x₀ ≤ φ w + bregmanDiv d w x₀
    have hw_le : d x₀ ≤ d w := hmin hw
    linarith [hsum_eq x₀, hsum_eq w]
  have h3 := bregman_three_point_convex_min hφ_conv hd_conv hx₀ hy hmin' hφ_diff hd_diff
  have hφ0 : φ x₀ = 0 := by simp [φ]
  have hb0 : bregmanDiv d x₀ x₀ = 0 := bregmanDivergence_self d x₀
  linarith [hsum_eq y]

/-- **Repaired Lemma 5.2 (`\label{lemma_upper_bound_Ak_fk}`, `\eqref{upper_bound_Ak_fk}`)**:
for any iterate sequence of AIBM on a convex objective `f` equipped with `(δ_i, L)`-inexact
oracles and a prox-function `d` satisfying the triangular scaling property with exponent `γ`,
`d(x_0) + A_k f(y_k) - 2 ∑_{i=0}^k B_i δ_i ≤ Ψ_k(z_k) = Ψ_k^*` for all `k ≥ 0`. -/
theorem aibm_psiStar_lower_bound {Q : Set E} {d f : E → ℝ} {L : ℝ}
    {fδ : ℕ → E → ℝ} {gδ : ℕ → E → StrongDual ℝ E}
    (hQ : Convex ℝ Q) (hf_conv : ConvexOn ℝ Q f) (hd_conv : ConvexOn ℝ Q d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (it : AIBMIterates Q d fδ gδ) (htsp : HasTriangularScaling Q it.γ d)
    (horacle : ∀ i : ℕ, IsInexactOracle Q (it.δSeq i) L d f (fδ i) (gδ i)) (k : ℕ) :
    d (it.x 0) + it.A k * f (it.y k) -
      2 * ∑ i ∈ Finset.range (k + 1), it.B i * it.δSeq i ≤
      psiEst d fδ gδ it.α it.x k (if k = 0 then it.y 0 else it.z k) := by
  have hz_eq : ∀ m : ℕ, (if m = 0 then it.y 0 else it.z m) = it.z m := fun m ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [it.hz0_eq]
    · simp [hm.ne']
  rw [hz_eq k]
  induction k with
  | zero =>
    rw [it.hz0_eq, zero_add, Finset.sum_range_one, psiEst_zero, it.hA0, it.hB0]
    have hV_le := bregmanDiv_le_sub_of_isMinOn hQ hd_conv it.hx0_mem it.hy0_mem it.hx0_min
      (hd_diff (it.x 0) it.hx0_mem)
    have hαL : it.α 0 * it.LSeq 0 = 1 := by rw [it.hα0, one_div_mul_cancel it.hL0_pos.ne']
    have hα0_pos : 0 < it.α 0 := it.α_pos 0
    have hexit_mul := mul_le_mul_of_nonneg_left (by linarith [it.hexit0] :
      fδ 0 (it.y 0) - it.δSeq 0 ≤
        oracleLin (gδ 0) (fδ 0) (it.x 0) (it.y 0) + it.LSeq 0 * bregmanDiv d (it.y 0) (it.x 0))
      hα0_pos.le
    have hor0 := oracle_val_sub_le (horacle 0) it.hy0_mem
    have hf_mul := mul_le_mul_of_nonneg_left
      (by linarith : f (it.y 0) - 2 * it.δSeq 0 ≤ fδ 0 (it.y 0) - it.δSeq 0) hα0_pos.le
    have hLV : it.α 0 * (it.LSeq 0 * bregmanDiv d (it.y 0) (it.x 0)) =
        bregmanDiv d (it.y 0) (it.x 0) := by
      calc
        it.α 0 * (it.LSeq 0 * bregmanDiv d (it.y 0) (it.x 0)) =
            (it.α 0 * it.LSeq 0) * bregmanDiv d (it.y 0) (it.x 0) := by ring
        _ = bregmanDiv d (it.y 0) (it.x 0) := by rw [hαL, one_mul]
    linarith
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hord := it.horder (k + 1) hk1
    have hα_pos : 0 < it.α (k + 1) := hord.1
    have hα_le_B : it.α (k + 1) ≤ it.B (k + 1) := hord.2.1
    have hB_le_A : it.B (k + 1) ≤ it.A (k + 1) := hord.2.2
    have hB_pos : 0 < it.B (k + 1) := lt_of_lt_of_le hα_pos hα_le_B
    have hA_pos : 0 < it.A (k + 1) := lt_of_lt_of_le hB_pos hB_le_A
    have hzk_mem : it.z k ∈ Q := it.z_mem k
    have hzk1_mem : it.z (k + 1) ∈ Q := it.hzk_mem (k + 1) hk1
    have hyk_mem : it.y k ∈ Q := it.y_mem hQ k
    have hxk1_mem : it.x (k + 1) ∈ Q := it.x_mem hQ (k + 1)
    have hwk1_mem : it.w (k + 1) ∈ Q := it.w_mem hQ hk1
    have hpsi_lb := psiEst_lower_bound hQ hd_conv hd_diff
      hzk_mem hzk1_mem (it.z_min k)
    have hAk_eq : it.A k = it.A (k + 1) - it.α (k + 1) := by
      have h := it.hAk (k + 1) hk1; rw [Nat.add_sub_cancel] at h; linarith
    have hBα_mul := mul_le_mul_of_nonneg_left
      (oracleLin_le_self (horacle (k + 1)) hyk_mem hxk1_mem) (sub_nonneg.mpr hα_le_B)
    have hlin_comb :
        (it.B (k + 1) - it.α (k + 1)) *
          oracleLin (gδ (k + 1)) (fδ (k + 1)) (it.x (k + 1)) (it.y k) +
          it.α (k + 1) * oracleLin (gδ (k + 1)) (fδ (k + 1)) (it.x (k + 1)) (it.z (k + 1)) =
        it.B (k + 1) * oracleLin (gδ (k + 1)) (fδ (k + 1)) (it.x (k + 1)) (it.w (k + 1)) := by
      simp only [oracleLin_def]
      have hvec :
          (it.B (k + 1) - it.α (k + 1)) • (it.y k - it.x (k + 1)) +
            it.α (k + 1) • (it.z (k + 1) - it.x (k + 1)) =
          it.B (k + 1) • (it.w (k + 1) - it.x (k + 1)) := by
        have hwk1 := it.hwk (k + 1) hk1; rw [Nat.add_sub_cancel] at hwk1
        have hBw : it.B (k + 1) • it.w (k + 1) =
            it.α (k + 1) • it.z (k + 1) + (it.B (k + 1) - it.α (k + 1)) • it.y k := by
          rw [hwk1, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hB_pos.ne']
          have hc : it.B (k + 1) * (1 - it.α (k + 1) / it.B (k + 1)) =
              it.B (k + 1) - it.α (k + 1) := by field_simp [hB_pos.ne']
          rw [hc]
        rw [smul_sub, smul_sub, smul_sub, hBw]
        have hx_split :
            (it.B (k + 1) - it.α (k + 1)) • it.x (k + 1) + it.α (k + 1) • it.x (k + 1) =
            it.B (k + 1) • it.x (k + 1) := by rw [← add_smul]; congr 1; ring
        calc
          ((it.B (k + 1) - it.α (k + 1)) • it.y k -
              (it.B (k + 1) - it.α (k + 1)) • it.x (k + 1)) +
              (it.α (k + 1) • it.z (k + 1) - it.α (k + 1) • it.x (k + 1))
            = (it.α (k + 1) • it.z (k + 1) + (it.B (k + 1) - it.α (k + 1)) • it.y k) -
                ((it.B (k + 1) - it.α (k + 1)) • it.x (k + 1) +
                  it.α (k + 1) • it.x (k + 1)) := by abel
          _ = (it.α (k + 1) • it.z (k + 1) + (it.B (k + 1) - it.α (k + 1)) • it.y k) -
                it.B (k + 1) • it.x (k + 1) := by rw [hx_split]
      have hmap := congrArg (gδ (k + 1) (it.x (k + 1))) hvec
      rw [map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hmap
      linarith
    have htsp_step :
        bregmanDiv d (it.w (k + 1)) (it.x (k + 1)) ≤
          (it.α (k + 1) / it.B (k + 1)) ^ it.γ * bregmanDiv d (it.z (k + 1)) (it.z k) := by
      have hθ_mem : it.α (k + 1) / it.B (k + 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hα_pos.le hB_pos.le, (div_le_one hB_pos).mpr hα_le_B⟩
      have h1 := Optimization.hasTriangularScalingOn_iff.mp htsp
        (it.y k) hyk_mem (it.z (k + 1)) hzk1_mem (it.z k) hzk_mem
        (it.α (k + 1) / it.B (k + 1)) hθ_mem
      have hwk1 := it.hwk (k + 1) hk1; have hxk1 := it.hxk (k + 1) hk1
      rw [Nat.add_sub_cancel] at hwk1 hxk1
      rw [show (1 - it.α (k + 1) / it.B (k + 1)) • it.y k +
            (it.α (k + 1) / it.B (k + 1)) • it.z (k + 1) = it.w (k + 1) by rw [hwk1, add_comm],
          show (1 - it.α (k + 1) / it.B (k + 1)) • it.y k +
            (it.α (k + 1) / it.B (k + 1)) • it.z k = it.x (k + 1) by rw [hxk1, add_comm]] at h1
      exact h1
    have hV_scale :
        it.B (k + 1) * (it.LSeq (k + 1) * bregmanDiv d (it.w (k + 1)) (it.x (k + 1))) ≤
          bregmanDiv d (it.z (k + 1)) (it.z k) := by
      have hLpos : 0 < it.LSeq (k + 1) := it.hLk_pos (k + 1) hk1
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htsp_step hLpos.le) hB_pos.le
      have hinv := it.inv_B_eq_L_mul_div_rpow hk1
      have hBinv :
          it.B (k + 1) * (it.LSeq (k + 1) *
            ((it.α (k + 1) / it.B (k + 1)) ^ it.γ * bregmanDiv d (it.z (k + 1)) (it.z k))) =
          bregmanDiv d (it.z (k + 1)) (it.z k) := by
        calc
          it.B (k + 1) * (it.LSeq (k + 1) *
              ((it.α (k + 1) / it.B (k + 1)) ^ it.γ * bregmanDiv d (it.z (k + 1)) (it.z k)))
            = it.B (k + 1) * (it.LSeq (k + 1) * (it.α (k + 1) / it.B (k + 1)) ^ it.γ) *
                bregmanDiv d (it.z (k + 1)) (it.z k) := by ring
          _ = it.B (k + 1) * (1 / it.B (k + 1)) * bregmanDiv d (it.z (k + 1)) (it.z k) := by
            rw [← hinv]
          _ = bregmanDiv d (it.z (k + 1)) (it.z k) := by
            rw [mul_one_div_cancel hB_pos.ne', one_mul]
      linarith
    have hB_exit :
        it.B (k + 1) * (f (it.w (k + 1)) - 2 * it.δSeq (k + 1)) ≤
          it.B (k + 1) * oracleLin (gδ (k + 1)) (fδ (k + 1)) (it.x (k + 1)) (it.w (k + 1)) +
          it.B (k + 1) * (it.LSeq (k + 1) * bregmanDiv d (it.w (k + 1)) (it.x (k + 1))) := by
      have hexit := it.hexitk (k + 1) hk1
      have hor_wk := oracle_val_sub_le (horacle (k + 1)) hwk1_mem
      have h2 := mul_le_mul_of_nonneg_left (by linarith :
        f (it.w (k + 1)) - 2 * it.δSeq (k + 1) ≤
          oracleLin (gδ (k + 1)) (fδ (k + 1)) (it.x (k + 1)) (it.w (k + 1)) +
            it.LSeq (k + 1) * bregmanDiv d (it.w (k + 1)) (it.x (k + 1))) hB_pos.le
      linarith
    have hy_conv :
        it.A (k + 1) * f (it.y (k + 1)) ≤
          it.B (k + 1) * f (it.w (k + 1)) + (it.A (k + 1) - it.B (k + 1)) * f (it.y k) := by
      have hc := hf_conv.2 hwk1_mem hyk_mem (div_nonneg hB_pos.le hA_pos.le)
        (sub_nonneg.mpr ((div_le_one hA_pos).mpr hB_le_A)) (by ring)
      have hyk1 := it.hyk (k + 1) hk1; rw [Nat.add_sub_cancel] at hyk1
      rw [← hyk1, smul_eq_mul, smul_eq_mul] at hc
      have hmul := mul_le_mul_of_nonneg_left hc hA_pos.le
      have hA1 : it.A (k + 1) * (it.B (k + 1) / it.A (k + 1) * f (it.w (k + 1))) =
          it.B (k + 1) * f (it.w (k + 1)) := by field_simp [hA_pos.ne']
      have hA2 : it.A (k + 1) * ((1 - it.B (k + 1) / it.A (k + 1)) * f (it.y k)) =
          (it.A (k + 1) - it.B (k + 1)) * f (it.y k) := by field_simp [hA_pos.ne']
      linarith
    rw [psiEst_succ, Finset.sum_range_succ (fun i ↦ it.B i * it.δSeq i) (k + 1)]
    have hA_split : it.A k * f (it.y k) =
        (it.A (k + 1) - it.B (k + 1)) * f (it.y k) +
          (it.B (k + 1) - it.α (k + 1)) * f (it.y k) := by rw [hAk_eq]; ring
    linarith

/-- Normalized specialization of repaired Lemma 5.2 under
`d(x_0) = 0`: `A_k f(y_k) - 2 ∑_{i=0}^k B_i δ_i ≤ Ψ_k^*`. -/
theorem aibm_psiStar_lower_bound_zero {Q : Set E} {d f : E → ℝ} {L : ℝ}
    {fδ : ℕ → E → ℝ} {gδ : ℕ → E → StrongDual ℝ E}
    (hQ : Convex ℝ Q) (hf_conv : ConvexOn ℝ Q f) (hd_conv : ConvexOn ℝ Q d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (it : AIBMIterates Q d fδ gδ) (hd0 : d (it.x 0) = 0)
    (htsp : HasTriangularScaling Q it.γ d)
    (horacle : ∀ i : ℕ, IsInexactOracle Q (it.δSeq i) L d f (fδ i) (gδ i)) (k : ℕ) :
    it.A k * f (it.y k) - 2 * ∑ i ∈ Finset.range (k + 1), it.B i * it.δSeq i ≤
      psiEst d fδ gδ it.α it.x k (if k = 0 then it.y 0 else it.z k) := by
  linarith [aibm_psiStar_lower_bound hQ hf_conv hd_conv hd_diff it htsp horacle k]

/-- **Repaired Corollary 5.3 (`\label{corr_rate_adaptive}`, `\eqref{adaptive_estimate}`)**:
under `d(x_0) = 0`, for any reference point `x_* ∈ Q`,
`f(y_k) - f(x_*) ≤ d(x_*) / A_k + (2 / A_k) ∑_{i=0}^k B_i δ_i`. -/
theorem aibm_adaptive_estimate {Q : Set E} {d f : E → ℝ} {L : ℝ}
    {fδ : ℕ → E → ℝ} {gδ : ℕ → E → StrongDual ℝ E} {xStar : E}
    (hQ : Convex ℝ Q) (hf_conv : ConvexOn ℝ Q f) (hd_conv : ConvexOn ℝ Q d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (it : AIBMIterates Q d fδ gδ) (hd0 : d (it.x 0) = 0)
    (htsp : HasTriangularScaling Q it.γ d)
    (horacle : ∀ i : ℕ, IsInexactOracle Q (it.δSeq i) L d f (fδ i) (gδ i))
    (hxStar : xStar ∈ Q) (k : ℕ) :
    f (it.y k) - f xStar ≤
      d xStar / it.A k +
        (2 / it.A k) * ∑ i ∈ Finset.range (k + 1), it.B i * it.δSeq i := by
  have hlow := aibm_psiStar_lower_bound_zero hQ hf_conv hd_conv hd_diff it hd0 htsp horacle k
  have hz_eq : (if k = 0 then it.y 0 else it.z k) = it.z k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [it.hz0_eq]
    · simp [hk.ne']
  rw [hz_eq] at hlow
  have hmin_le : psiEst d fδ gδ it.α it.x k (it.z k) ≤ psiEst d fδ gδ it.α it.x k xStar :=
    it.z_min k hxStar
  have hpsi_ub : psiEst d fδ gδ it.α it.x k xStar ≤ d xStar + it.A k * f xStar := by
    rw [psiEst_apply, it.sum_alpha k, Finset.sum_mul]
    have hsum :
        ∑ i ∈ Finset.range (k + 1), it.α i * oracleLin (gδ i) (fδ i) (it.x i) xStar ≤
        ∑ i ∈ Finset.range (k + 1), it.α i * f xStar :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (oracleLin_le_self (horacle i) hxStar (it.x_mem hQ i)) (it.α_nonneg i)
    linarith
  have hA_pos : 0 < it.A k := it.A_pos k
  have hdiv : f (it.y k) - f xStar ≤
      (d xStar + 2 * ∑ i ∈ Finset.range (k + 1), it.B i * it.δSeq i) / it.A k :=
    (le_div_iff₀ hA_pos).mpr (by linarith)
  calc
    f (it.y k) - f xStar ≤
        (d xStar + 2 * ∑ i ∈ Finset.range (k + 1), it.B i * it.δSeq i) / it.A k := hdiv
    _ = d xStar / it.A k +
          (2 / it.A k) * ∑ i ∈ Finset.range (k + 1), it.B i * it.δSeq i := by ring

end AlgorithmAndInvariant

/-! ### Power-integral step-size bound, Theorem 5.4, and Remarks 3–5 -/

section ConvergenceAndRemarks

/-- **Power-integral step-size sum bound (`main.tex:1051-1060`)**: for `p ∈ [1, 2]`, `γ ∈ (1, 2]`,
and `k : ℕ`,
`((k + 2) / 4) ^ ((p - 1) * (γ - 1) + 1) ≤ ∑_{i=0}^k (1 + i / (2 p)) ^ ((p - 1) * (γ - 1))`,
proved by bounding the Riemann sum from below by `∫ t in (0 : ℝ)..k, ((t + 2 p) / (2 p)) ^ r` and
evaluating via `integral_rpow`. -/
theorem aibm_alpha_sum_integral_bound {p γ : ℝ} (hp : p ∈ Set.Icc 1 2)
    (hγ : γ ∈ Set.Ioc 1 2) (k : ℕ) :
    (((k : ℝ) + 2) / 4) ^ ((p - 1) * (γ - 1) + 1) ≤
      ∑ i ∈ Finset.range (k + 1), (1 + (i : ℝ) / (2 * p)) ^ ((p - 1) * (γ - 1)) := by
  set r : ℝ := (p - 1) * (γ - 1)
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.1
  have hp2 : p - 1 ≤ 1 := by linarith [hp.2]
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ.1
  have hγ2 : γ - 1 ≤ 1 := by linarith [hγ.2]
  have hr_nonneg : 0 ≤ r := mul_nonneg hp1 hγ1.le
  have hr_le_one : r ≤ 1 := by
    calc r = (p - 1) * (γ - 1) := rfl
      _ ≤ 1 * 1 := mul_le_mul hp2 hγ2 hγ1.le zero_le_one
      _ = 1 := one_mul 1
  have hr1_pos : 0 < r + 1 := by linarith
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp.1
  have h2p_pos : 0 < 2 * p := by positivity
  let g : ℝ → ℝ := fun t ↦ (t / (2 * p) + 1) ^ r
  have hg_cont : ContinuousOn g (Set.Icc 0 (k : ℝ)) :=
    ((continuous_id.div_const (2 * p)).add continuous_const).continuousOn.rpow_const
      (fun _ _ ↦ Or.inr hr_nonneg)
  have hint_le_sum : (∫ t in (0 : ℝ)..(k : ℝ), g t) ≤ ∑ j ∈ Finset.range k, g ((j : ℝ) + 1) := by
    induction k with
    | zero => simp
    | succ m ihm =>
      have hm_sub : Set.Icc 0 (m : ℝ) ⊆ Set.Icc 0 ((m + 1 : ℕ) : ℝ) :=
        Set.Icc_subset_Icc_right (by exact_mod_cast Nat.le_succ m)
      have hsub1 : IntervalIntegrable g volume (0 : ℝ) (m : ℝ) :=
        (hg_cont.mono hm_sub).intervalIntegrable_of_Icc (Nat.cast_nonneg m)
      have hsub2 : IntervalIntegrable g volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
        (hg_cont.mono (Set.Icc_subset_Icc_left (Nat.cast_nonneg m))).intervalIntegrable_of_Icc
          (by exact_mod_cast Nat.le_succ m)
      rw [← intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2, Finset.sum_range_succ]
      have ihm' := ihm (hg_cont.mono hm_sub)
      have hpiece : (∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t) ≤ g ((m : ℝ) + 1) := by
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
        rw [hcast]
        have hmono : ∀ t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), g t ≤ g ((m : ℝ) + 1) := fun t ht ↦ by
          refine Real.rpow_le_rpow ?_ ?_ hr_nonneg
          · have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg m) ht.1; positivity
          · exact add_le_add_left ((div_le_div_iff_of_pos_right h2p_pos).mpr ht.2) 1
        have hint_g : IntervalIntegrable g volume (m : ℝ) ((m : ℝ) + 1) := hcast ▸ hsub2
        have hle := intervalIntegral.integral_mono_on (by linarith) hint_g
          intervalIntegrable_const hmono
        simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
          one_mul] at hle
        exact hle
      linarith
  have hint_eval : (∫ t in (0 : ℝ)..(k : ℝ), g t) =
      (2 * p / (r + 1)) * ((1 + (k : ℝ) / (2 * p)) ^ (r + 1) - 1) := by
    have hcomp := intervalIntegral.integral_comp_div_add (f := fun u : ℝ ↦ u ^ r)
      (a := (0 : ℝ)) (b := (k : ℝ)) h2p_pos.ne' (1 : ℝ)
    simp only [g]
    rw [hcomp, zero_div, zero_add, smul_eq_mul, integral_rpow (Or.inl (by linarith)),
      Real.one_rpow, add_comm ((k : ℝ) / (2 * p)) 1]
    ring
  have hsum_split : ∑ i ∈ Finset.range (k + 1), (1 + (i : ℝ) / (2 * p)) ^ r =
      1 + ∑ j ∈ Finset.range k, g ((j : ℝ) + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_div, add_zero, Real.one_rpow, Nat.cast_add, Nat.cast_one, g]
    have hcongr : ∑ x ∈ Finset.range k, (1 + ((x : ℝ) + 1) / (2 * p)) ^ r =
        ∑ j ∈ Finset.range k, (((j : ℝ) + 1) / (2 * p) + 1) ^ r :=
      Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 (((j : ℝ) + 1) / (2 * p))]
    linarith
  have hX_ge_one : 1 ≤ (1 + (k : ℝ) / (2 * p)) ^ (r + 1) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (r + 1) := (Real.one_rpow _).symm
      _ ≤ (1 + (k : ℝ) / (2 * p)) ^ (r + 1) := Real.rpow_le_rpow zero_le_one
          (by linarith [div_nonneg (Nat.cast_nonneg k) h2p_pos.le]) hr1_pos.le
  have hcoeff_ge_one : 1 ≤ 2 * p / (r + 1) := (one_le_div hr1_pos).mpr (by linarith [hp.1])
  have halg : (1 + (k : ℝ) / (2 * p)) ^ (r + 1) ≤
      1 + (2 * p / (r + 1)) * ((1 + (k : ℝ) / (2 * p)) ^ (r + 1) - 1) := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff_ge_one (sub_nonneg.mpr hX_ge_one)
    linarith
  have hbase_le : ((k : ℝ) + 2) / 4 ≤ 1 + (k : ℝ) / (2 * p) := by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdiv1 : ((k : ℝ) + 2) / 4 ≤ (2 * p + (k : ℝ)) / (2 * p) :=
      (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) h2p_pos).mpr (by nlinarith [hp.1, hp.2])
    have hdiv2 : (2 * p + (k : ℝ)) / (2 * p) = 1 + (k : ℝ) / (2 * p) := by
      field_simp [h2p_pos.ne']
    linarith
  have hrpow_le : (((k : ℝ) + 2) / 4) ^ (r + 1) ≤ (1 + (k : ℝ) / (2 * p)) ^ (r + 1) :=
    Real.rpow_le_rpow (by positivity) hbase_le hr1_pos.le
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Repaired Theorem 5.4 (`\label{the:rate_adaptive_alg}`, `\eqref{rate:AIBM}`)**:
adaptive convergence rate of Algorithm 4 (AIBM) for a convex relatively smooth function `f`
equipped with `(δ_i, L)`-inexact oracles and a prox-function `d` satisfying `d(x_0) = 0`,
`d(x_*) ≤ R_0`, and triangular scaling with exponent `γ ∈ (1, 2]`:
`f(y_k) - f(x_*) ≤ 16 R_0 / (k + 2)^{(p - 1)(γ - 1) + 1} * Lmax + 2 (k + 2 p)^{p - 1} δmax`. -/
theorem aibm_convergence {Q : Set E} {d f : E → ℝ} {L R₀ Lmax δmax : ℝ}
    {fδ : ℕ → E → ℝ} {gδ : ℕ → E → StrongDual ℝ E} {xStar : E} {k : ℕ}
    (hQ : Convex ℝ Q) (hf_conv : ConvexOn ℝ Q f) (hd_conv : ConvexOn ℝ Q d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (it : AIBMIterates Q d fδ gδ) (hd0 : d (it.x 0) = 0)
    (htsp : HasTriangularScaling Q it.γ d)
    (horacle : ∀ i : ℕ, IsInexactOracle Q (it.δSeq i) L d f (fδ i) (gδ i))
    (hxStar : xStar ∈ Q) (hR₀ : d xStar ≤ R₀) (hR₀_nonneg : 0 ≤ R₀)
    (hLmax_pos : 0 < Lmax) (hL_le : ∀ i ≤ k, it.LSeq i ≤ Lmax)
    (hδmax_nonneg : 0 ≤ δmax) (hδ_bounds : ∀ i ≤ k, 0 ≤ it.δSeq i ∧ it.δSeq i ≤ δmax) :
    f (it.y k) - f xStar ≤
      16 * R₀ / ((k : ℝ) + 2) ^ ((it.p - 1) * (it.γ - 1) + 1) * Lmax +
        2 * ((k : ℝ) + 2 * it.p) ^ (it.p - 1) * δmax := by
  have hcorr := aibm_adaptive_estimate hQ hf_conv hd_conv hd_diff it hd0 htsp horacle hxStar k
  set r : ℝ := (it.p - 1) * (it.γ - 1)
  have hp1 : 0 ≤ it.p - 1 := sub_nonneg.mpr it.hp_mem.1
  have hp2 : it.p - 1 ≤ 1 := by linarith [it.hp_mem.2]
  have hγ1 : 0 < it.γ - 1 := sub_pos.mpr it.hγ_mem.1
  have hγ2 : it.γ - 1 ≤ 1 := by linarith [it.hγ_mem.2]
  have hr_nonneg : 0 ≤ r := mul_nonneg hp1 hγ1.le
  have hr_le_one : r ≤ 1 := by
    calc r = (it.p - 1) * (it.γ - 1) := rfl
      _ ≤ 1 * 1 := mul_le_mul hp2 hγ2 hγ1.le zero_le_one
      _ = 1 := one_mul 1
  have hp_pos : 0 < it.p := lt_of_lt_of_le zero_lt_one it.hp_mem.1
  have h2p_pos : 0 < 2 * it.p := by positivity
  have hAk_lb : (1 / Lmax) * (((k : ℝ) + 2) / 4) ^ (r + 1) ≤ it.A k := by
    have hsum_α :
        (1 / Lmax) * ∑ i ∈ Finset.range (k + 1), (1 + (i : ℝ) / (2 * it.p)) ^ r ≤ it.A k := by
      rw [it.sum_alpha k, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hinv := one_div_le_one_div_of_le (it.LSeq_pos i) (hL_le i hi_le)
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · simp only [Nat.cast_zero, zero_div, add_zero, Real.one_rpow, mul_one]
        rw [it.hα0]; exact hinv
      · rw [it.hαk i hi_pos]; exact mul_le_mul_of_nonneg_right hinv (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_left
      (aibm_alpha_sum_integral_bound it.hp_mem it.hγ_mem k) (by positivity)) hsum_α
  have hterm1 : d xStar / it.A k ≤ 16 * R₀ / ((k : ℝ) + 2) ^ (r + 1) * Lmax := by
    have hpos_lb : 0 < (1 / Lmax) * (((k : ℝ) + 2) / 4) ^ (r + 1) := by positivity
    have hdiv1 := div_le_div_of_nonneg_right hR₀ (it.A_pos k).le
    have hdiv2 := div_le_div_of_nonneg_left hR₀_nonneg hpos_lb hAk_lb
    have h4pow : (4 : ℝ) ^ (r + 1) ≤ 16 := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hrw : R₀ / ((1 / Lmax) * (((k : ℝ) + 2) / 4) ^ (r + 1)) =
        (4 : ℝ) ^ (r + 1) * R₀ / ((k : ℝ) + 2) ^ (r + 1) * Lmax := by
      rw [Real.div_rpow (by positivity) (by norm_num)]
      have hk2_ne : (((k : ℝ) + 2) ^ (r + 1)) ≠ 0 := by positivity
      have h4_ne : ((4 : ℝ) ^ (r + 1)) ≠ 0 := by positivity
      field_simp [hLmax_pos.ne', hk2_ne, h4_ne]
    have h4_le_16 : (4 : ℝ) ^ (r + 1) * R₀ / ((k : ℝ) + 2) ^ (r + 1) * Lmax ≤
        16 * R₀ / ((k : ℝ) + 2) ^ (r + 1) * Lmax := by
      have hden_pos : 0 < ((k : ℝ) + 2) ^ (r + 1) := by positivity
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h4pow hR₀_nonneg) hden_pos.le) hLmax_pos.le
    linarith
  have hterm2 : (2 / it.A k) * ∑ i ∈ Finset.range (k + 1), it.B i * it.δSeq i ≤
      2 * ((k : ℝ) + 2 * it.p) ^ (it.p - 1) * δmax := by
    have hsum_Bδ : ∑ i ∈ Finset.range (k + 1), it.B i * it.δSeq i ≤
        (1 + (k : ℝ) / (2 * it.p)) ^ (it.p - 1) * δmax * it.A k := by
      rw [it.sum_alpha k, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hδi := hδ_bounds i hi_le
      rw [it.B_eq_factor_mul_α i]
      have hfac_le : (1 + (i : ℝ) / (2 * it.p)) ^ (it.p - 1) ≤
          (1 + (k : ℝ) / (2 * it.p)) ^ (it.p - 1) :=
        Real.rpow_le_rpow (by positivity) (add_le_add_right
          ((div_le_div_iff_of_pos_right h2p_pos).mpr (Nat.cast_le.mpr hi_le)) 1) hp1
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul hfac_le hδi.2 hδi.1 (by positivity)) (it.α_nonneg i)
      linarith
    have hA_pos : 0 < it.A k := it.A_pos k
    have hdiv_A : (2 / it.A k) * ∑ i ∈ Finset.range (k + 1), it.B i * it.δSeq i ≤
        2 * (1 + (k : ℝ) / (2 * it.p)) ^ (it.p - 1) * δmax := by
      have hmul := mul_le_mul_of_nonneg_left hsum_Bδ (div_nonneg zero_le_two hA_pos.le)
      have hcancel : (2 / it.A k) * ((1 + (k : ℝ) / (2 * it.p)) ^ (it.p - 1) * δmax * it.A k) =
          2 * (1 + (k : ℝ) / (2 * it.p)) ^ (it.p - 1) * δmax := by field_simp [hA_pos.ne']
      linarith
    have hfrac_le : 1 + (k : ℝ) / (2 * it.p) ≤ (k : ℝ) + 2 * it.p := by
      rw [show 1 + (k : ℝ) / (2 * it.p) = ((k : ℝ) + 2 * it.p) / (2 * it.p) by
        field_simp [h2p_pos.ne']; ring]
      exact div_le_self (by positivity) (by linarith [it.hp_mem.1])
    have hrpow_le := Real.rpow_le_rpow (by positivity) hfrac_le hp1
    have hδ_le := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_le zero_le_two) hδmax_nonneg
    linarith
  linarith

/-- **Remark 3 (`\label{rem:exact_setting}`, `main.tex:1085-1090`)**:
Euclidean setting specialization (`d(x) = (1 / 2) ‖x‖^2`, `γ = 2`) of repaired Theorem 5.4,
yielding the rate `16 R_0 / (k + 2)^p * Lmax + 2 (k + 2 p)^{p - 1} δmax`. -/
theorem aibm_euclidean_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : Set H} {f : H → ℝ} {L R₀ Lmax δmax : ℝ}
    {fδ : ℕ → H → ℝ} {gδ : ℕ → H → StrongDual ℝ H} {xStar : H} {k : ℕ}
    (hQ : Convex ℝ Q) (hf_conv : ConvexOn ℝ Q f)
    (hd_conv : ConvexOn ℝ Q euclideanProxPotential)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ euclideanProxPotential z)
    (it : AIBMIterates Q euclideanProxPotential fδ gδ)
    (hγ2 : it.γ = 2) (hd0 : euclideanProxPotential (it.x 0) = 0)
    (horacle : ∀ i : ℕ, IsInexactOracle Q (it.δSeq i) L euclideanProxPotential f (fδ i) (gδ i))
    (hxStar : xStar ∈ Q) (hR₀ : euclideanProxPotential xStar ≤ R₀) (hR₀_nonneg : 0 ≤ R₀)
    (hLmax_pos : 0 < Lmax) (hL_le : ∀ i ≤ k, it.LSeq i ≤ Lmax)
    (hδmax_nonneg : 0 ≤ δmax) (hδ_bounds : ∀ i ≤ k, 0 ≤ it.δSeq i ∧ it.δSeq i ≤ δmax) :
    f (it.y k) - f xStar ≤
      16 * R₀ / ((k : ℝ) + 2) ^ it.p * Lmax +
        2 * ((k : ℝ) + 2 * it.p) ^ (it.p - 1) * δmax := by
  have htsp : HasTriangularScaling Q it.γ euclideanProxPotential :=
    hγ2 ▸ hasTriangularScaling_euclidean Q
  have hconv := aibm_convergence hQ hf_conv hd_conv hd_diff it hd0 htsp horacle
    hxStar hR₀ hR₀_nonneg hLmax_pos hL_le hδmax_nonneg hδ_bounds
  rwa [show (it.p - 1) * (it.γ - 1) + 1 = it.p by rw [hγ2]; ring] at hconv

/-- Surrogate rate functional `S_{k+1}` monitored by Algorithm 5 (`\label{Adap_Lp:AIBM}`,
`main.tex:1106`) with the repaired factor of `2` on the inexactness
term. -/
noncomputable def varPAIBMEstimate (R₀ γ pₖ LmaxNext δmaxNext : ℝ) (k : ℕ) : ℝ :=
  16 * R₀ / ((k : ℝ) + 3) ^ ((pₖ - 1) * (γ - 1) + 1) * LmaxNext +
    2 * ((k : ℝ) + 1 + 2 * pₖ) ^ (pₖ - 1) * δmaxNext

/-- Unapplied definitional equality for `varPAIBMEstimate`. -/
theorem varPAIBMEstimate_def (R₀ γ pₖ LmaxNext δmaxNext : ℝ) :
    varPAIBMEstimate R₀ γ pₖ LmaxNext δmaxNext =
      fun k : ℕ ↦ 16 * R₀ / ((k : ℝ) + 3) ^ ((pₖ - 1) * (γ - 1) + 1) * LmaxNext +
        2 * ((k : ℝ) + 1 + 2 * pₖ) ^ (pₖ - 1) * δmaxNext := by ext k; rfl

/-- Pointwise evaluation of `varPAIBMEstimate`. -/
@[simp, grind =]
theorem varPAIBMEstimate_apply (R₀ γ pₖ LmaxNext δmaxNext : ℝ) (k : ℕ) :
    varPAIBMEstimate R₀ γ pₖ LmaxNext δmaxNext k =
      16 * R₀ / ((k : ℝ) + 3) ^ ((pₖ - 1) * (γ - 1) + 1) * LmaxNext +
        2 * ((k : ℝ) + 1 + 2 * pₖ) ^ (pₖ - 1) * δmaxNext := by rfl

/-- Variable-`p` decision rule of Algorithm 5 (`\label{Adap_Lp:AIBM}`, `main.tex:1108`):
keep `p_k` and advance when `S_{k+1} ≤ S_k`, otherwise decrement `p_k` by `η` (clamped to
`[1, 2]`). -/
noncomputable def VarPAIBMUpdate (Sₖ Sₖ₁ pₖ η : ℝ) : ℝ :=
  if Sₖ₁ ≤ Sₖ then pₖ else max 1 (pₖ - η)

/-- Pointwise evaluation of `VarPAIBMUpdate`. -/
@[simp, grind =]
theorem varPAIBMUpdate_apply (Sₖ Sₖ₁ pₖ η : ℝ) :
    VarPAIBMUpdate Sₖ Sₖ₁ pₖ η = if Sₖ₁ ≤ Sₖ then pₖ else max 1 (pₖ - η) := by rfl

/-- **Remark 4 (`\label{rem:alg_with_var_p}`, Algorithm 5 `\label{Adap_Lp:AIBM}`)**:
if `p_k ∈ [1, 2]` and `0 ≤ η`, the updated parameter `VarPAIBMUpdate S_k S_{k+1} p_k η`
remains in `[1, 2]`, equals `p_k` when `S_{k+1} ≤ S_k`, and decreases to `max 1 (p_k - η) ≤ p_k`
when `S_k < S_{k+1}`. -/
theorem varPAIBM_step_spec {Sₖ Sₖ₁ pₖ η : ℝ} (hp : pₖ ∈ Set.Icc 1 2) (hη : 0 ≤ η) :
    VarPAIBMUpdate Sₖ Sₖ₁ pₖ η ∈ Set.Icc 1 2 ∧
      VarPAIBMUpdate Sₖ Sₖ₁ pₖ η ≤ pₖ ∧
      (Sₖ₁ ≤ Sₖ → VarPAIBMUpdate Sₖ Sₖ₁ pₖ η = pₖ) ∧
      (Sₖ < Sₖ₁ → VarPAIBMUpdate Sₖ Sₖ₁ pₖ η = max 1 (pₖ - η)) := by
  simp only [varPAIBMUpdate_apply]
  split_ifs with hle
  · exact ⟨hp, le_rfl, fun _ ↦ rfl, fun hlt ↦ absurd hlt (not_lt.mpr hle)⟩
  · refine ⟨⟨le_max_left 1 (pₖ - η), max_le (by norm_num) (by linarith [hp.2])⟩,
      max_le hp.1 (by linarith), fun hle' ↦ absurd hle' hle, fun _ ↦ rfl⟩

/-- **Remark 5 (`main.tex:1114-1120`)**:
exact-oracle specialization (`δ_i = 0` for all `i ≤ k`, i.e. `δmax = 0`) of Theorem 5.4,
giving `f(y_k) - f(x_*) ≤ 16 R_0 / (k + 2)^{(p - 1)(γ - 1) + 1} * Lmax`. -/
theorem aibm_exact_oracle_rate {Q : Set E} {d f : E → ℝ} {L R₀ Lmax : ℝ}
    {fδ : ℕ → E → ℝ} {gδ : ℕ → E → StrongDual ℝ E} {xStar : E} {k : ℕ}
    (hQ : Convex ℝ Q) (hf_conv : ConvexOn ℝ Q f) (hd_conv : ConvexOn ℝ Q d)
    (hd_diff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (it : AIBMIterates Q d fδ gδ) (hd0 : d (it.x 0) = 0)
    (htsp : HasTriangularScaling Q it.γ d)
    (horacle : ∀ i : ℕ, IsInexactOracle Q (it.δSeq i) L d f (fδ i) (gδ i))
    (hxStar : xStar ∈ Q) (hR₀ : d xStar ≤ R₀) (hR₀_nonneg : 0 ≤ R₀)
    (hLmax_pos : 0 < Lmax) (hL_le : ∀ i ≤ k, it.LSeq i ≤ Lmax)
    (hδ_zero : ∀ i ≤ k, it.δSeq i = 0) :
    f (it.y k) - f xStar ≤
      16 * R₀ / ((k : ℝ) + 2) ^ ((it.p - 1) * (it.γ - 1) + 1) * Lmax := by
  have hδ_bounds : ∀ i ≤ k, 0 ≤ it.δSeq i ∧ it.δSeq i ≤ 0 := fun i hi ↦ by
    rw [hδ_zero i hi]; exact ⟨le_rfl, le_rfl⟩
  linarith [aibm_convergence hQ hf_conv hd_conv hd_diff it hd0 htsp horacle
    hxStar hR₀ hR₀_nonneg hLmax_pos hL_le le_rfl hδ_bounds]

end ConvergenceAndRemarks

/-! ### Non-vacuity witness for AIBM -/

section Witness

private noncomputable def quadObj (x : ℝ) : ℝ := (1 / 2 : ℝ) * (x - 1) ^ 2

private noncomputable def quadProx (x : ℝ) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2

private noncomputable def quadGrad (x : ℝ) : StrongDual ℝ ℝ :=
  (x - 1) • ContinuousLinearMap.id ℝ ℝ

/-- Non-vacuity witness instantiating `AIBMIterates` on `Q = Set.univ : Set ℝ` for
`f(x) = (1 / 2) * (x - 1)^2`, `d(x) = (1 / 2) * x^2`, `p = 2`, `γ = 2`, `L_k = 1`, `δ_k = 0`,
with `x_0 = 0`, `y_0 = 1 ≠ x_0`, and all hypotheses of `aibm_convergence` jointly satisfied. -/
theorem exists_aibm_nontrivial_witness :
    ∃ (f d : ℝ → ℝ) (fδ : ℕ → ℝ → ℝ) (gδ : ℕ → ℝ → StrongDual ℝ ℝ)
      (it : AIBMIterates (Set.univ : Set ℝ) d fδ gδ),
      Convex ℝ (Set.univ : Set ℝ) ∧ ConvexOn ℝ (Set.univ : Set ℝ) f ∧
      StrongConvexOn (Set.univ : Set ℝ) 1 d ∧
      HasTriangularScaling (Set.univ : Set ℝ) it.γ d ∧
      (∀ i : ℕ, IsInexactOracle (Set.univ : Set ℝ) (it.δSeq i) 1 d f (fδ i) (gδ i)) ∧
      d (it.x 0) = 0 ∧ it.x 0 = 0 ∧ it.y 0 = 1 ∧ it.y 0 ≠ it.x 0 := by
  let αSeq : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 1 + (k : ℝ) / 4
  let ASeq : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1), αSeq i
  let BSeq : ℕ → ℝ := fun k ↦ if k = 0 then 1 else (αSeq k) ^ (2 : ℝ)
  have hα_pos : ∀ k : ℕ, 0 < αSeq k := fun k ↦ by
    by_cases hk : k = 0
    · simp [αSeq, hk]
    · simp only [αSeq, hk, ↓reduceIte]; positivity
  have hα_ge_one : ∀ k : ℕ, 1 ≤ αSeq k := fun k ↦ by
    by_cases hk : k = 0
    · simp [αSeq, hk]
    · simp only [αSeq, hk, ↓reduceIte]; linarith [show (0 : ℝ) ≤ (k : ℝ) / 4 by positivity]
  have hB_eq_sq : ∀ k ≥ 1, BSeq k = (αSeq k) ^ 2 := fun k hk ↦ by
    have hne : k ≠ 0 := by omega
    simp only [BSeq, hne, ↓reduceIte, Real.rpow_two]
  have hB_le_A : ∀ k ≥ 1, BSeq k ≤ ASeq k := by
    intro k hk; rw [hB_eq_sq k hk]
    induction k with
    | zero => omega
    | succ m ihm =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [show ASeq 1 = αSeq 0 + αSeq 1 by simp [ASeq, Finset.sum_range_succ]]
        simp only [αSeq]; norm_num
      · have ihm' := ihm hm_pos
        rw [show ASeq (m + 1) = ASeq m + αSeq (m + 1) by simp [ASeq, Finset.sum_range_succ]]
        have hαm : αSeq m = 1 + (m : ℝ) / 4 := by simp [αSeq, show m ≠ 0 by omega]
        have hαm1 : αSeq (m + 1) = 1 + ((m : ℝ) + 1) / 4 := by
          simp [αSeq, Nat.cast_add, Nat.cast_one]
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [hαm] at ihm'; rw [hαm1]; nlinarith
  have hquadProx : ∀ u : ℝ, quadProx u = (1 / 2 : ℝ) * u ^ 2 := fun u ↦ by
    simp [quadProx, Real.norm_eq_abs, sq_abs]
  have hbreg : ∀ x y : ℝ, bregmanDiv quadProx x y = (1 / 2 : ℝ) * (x - y) ^ 2 := fun x y ↦ by
    change bregmanDivergence (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y = (1 / 2 : ℝ) * (x - y) ^ 2
    rw [bregmanDivergence_half_norm_sq, Real.norm_eq_abs, sq_abs]
  have hor_quad : IsInexactOracle (Set.univ : Set ℝ) 0 1 quadProx quadObj quadObj quadGrad := by
    refine Optimization.isInexactBregmanOracleOn_iff.mpr fun x _ y _ ↦ ?_
    have hlin : quadObj y + quadGrad y (x - y) =
        (1 / 2 : ℝ) * (y - 1) ^ 2 + (y - 1) * (x - y) := by simp [quadObj, quadGrad]
    have hV : bregmanDivergence quadProx x y = (1 / 2 : ℝ) * (x - y) ^ 2 := hbreg x y
    rw [hlin, show quadObj x = (1 / 2 : ℝ) * (x - 1) ^ 2 from rfl, hV]
    constructor <;> nlinarith [sq_nonneg (x - y)]
  let xSeq : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
  have hpsi_val : ∀ (k : ℕ) (w : ℝ),
      psiEst quadProx (fun _ ↦ quadObj) (fun _ ↦ quadGrad) αSeq xSeq k w =
        (1 / 2 : ℝ) * (w - 1) ^ 2 := fun k w ↦ by
    rw [psiEst_apply]
    induction k with
    | zero => rw [hquadProx w]; simp [αSeq, xSeq, oracleLin_def, quadObj, quadGrad]; ring
    | succ m ihm =>
      rw [Finset.sum_range_succ, ← add_assoc, ihm]
      simp [xSeq, oracleLin_def, quadObj, quadGrad]
  let it : AIBMIterates (Set.univ : Set ℝ) quadProx (fun _ ↦ quadObj) (fun _ ↦ quadGrad) :=
    { x := xSeq, y := fun _ ↦ 1, z := fun _ ↦ 1, w := fun _ ↦ 1
      α := αSeq, A := ASeq, B := BSeq, LSeq := fun _ ↦ 1, δSeq := fun _ ↦ 0, p := 2, γ := 2
      hp_mem := ⟨by norm_num, by norm_num⟩, hγ_mem := ⟨by norm_num, by norm_num⟩
      hx0_mem := Set.mem_univ _
      hx0_min := fun w _ ↦ by
        change quadProx (xSeq 0) ≤ quadProx w
        rw [hquadProx (xSeq 0), hquadProx w]; simp only [xSeq, ↓reduceIte]
        linarith [show 0 ≤ (1 / 2 : ℝ) * w ^ 2 by positivity]
      hL0_pos := zero_lt_one, hα0 := by simp [αSeq]
      hB0 := by simp [BSeq, αSeq], hA0 := by simp [ASeq, αSeq]
      hy0_mem := Set.mem_univ _
      hy0_min := fun w _ ↦ by
        change psiEst quadProx (fun _ ↦ quadObj) (fun _ ↦ quadGrad) αSeq xSeq 0 1 ≤
          psiEst quadProx (fun _ ↦ quadObj) (fun _ ↦ quadGrad) αSeq xSeq 0 w
        rw [hpsi_val 0 1, hpsi_val 0 w]
        linarith [show 0 ≤ (1 / 2 : ℝ) * (w - 1) ^ 2 by positivity]
      hz0_eq := rfl
      hexit0 := by rw [hbreg]; simp [xSeq, oracleLin_def, quadObj, quadGrad]; norm_num
      hLk_pos := fun _ _ ↦ zero_lt_one
      hαk := fun k hk ↦ by simp only [αSeq, show k ≠ 0 by omega, ↓reduceIte]; norm_num
      hBk := fun k hk ↦ by simp only [BSeq, show k ≠ 0 by omega, ↓reduceIte]; norm_num
      horder := fun k hk ↦
        ⟨hα_pos k, by rw [hB_eq_sq k hk]; nlinarith [hα_ge_one k], hB_le_A k hk⟩
      hxk := fun k hk ↦ by simp only [xSeq, show k ≠ 0 by omega, ↓reduceIte, smul_eq_mul]; ring
      hzk_mem := fun _ _ ↦ Set.mem_univ _
      hzk_min := fun k _ w _ ↦ by
        change psiEst quadProx (fun _ ↦ quadObj) (fun _ ↦ quadGrad) αSeq xSeq k 1 ≤
          psiEst quadProx (fun _ ↦ quadObj) (fun _ ↦ quadGrad) αSeq xSeq k w
        rw [hpsi_val k 1, hpsi_val k w]
        linarith [show 0 ≤ (1 / 2 : ℝ) * (w - 1) ^ 2 by positivity]
      hwk := fun _ _ ↦ by simp only [smul_eq_mul]; ring
      hexitk := fun k hk ↦ by rw [hbreg]; simp [xSeq, show k ≠ 0 by omega, quadObj]
      hAk := fun k hk ↦ by
        rcases k with _ | m
        · omega
        · simp [ASeq, Finset.sum_range_succ]
      hyk := fun _ _ ↦ by simp only [smul_eq_mul]; ring }
  refine ⟨quadObj, quadProx, fun _ ↦ quadObj, fun _ ↦ quadGrad, it,
    convex_univ, ?_, Optimization.strongConvexOn_half_norm_sq convex_univ,
    Optimization.hasTriangularScalingOn_half_norm_sq Set.univ,
    fun _ ↦ hor_quad, by simp [quadProx, it, xSeq], rfl, rfl, one_ne_zero⟩
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [quadObj, smul_eq_mul]
  have hdiff : a * (u - 1) ^ 2 + b * (v - 1) ^ 2 - (a * u + b * v - 1) ^ 2 =
      a * b * (u - v) ^ 2 := by
    rw [show a * u + b * v - 1 = a * (u - 1) + b * (v - 1) by linarith]
    calc a * (u - 1) ^ 2 + b * (v - 1) ^ 2 - (a * (u - 1) + b * (v - 1)) ^ 2
        = a * (1 - a) * (u - 1) ^ 2 + b * (1 - b) * (v - 1) ^ 2 -
            2 * a * b * (u - 1) * (v - 1) := by ring
      _ = a * b * (u - 1) ^ 2 + b * a * (v - 1) ^ 2 -
            2 * a * b * (u - 1) * (v - 1) := by
          rw [show 1 - a = b by linarith, show 1 - b = a by linarith]
      _ = a * b * (u - v) ^ 2 := by ring
  linarith [show 0 ≤ a * b * (u - v) ^ 2 by positivity]

end Witness

end Papers.arxiv_2411_16743

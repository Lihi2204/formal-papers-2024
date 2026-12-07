module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alkousa, Fedor Stonyakin,
   Alexander Gasnikov, Asmaa Abdo, Mohammad Alcheikh, "Higher Degree Inexact Model for
   Optimization problems", arXiv:2405.16140, https://arxiv.org/abs/2405.16140. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16140.Defs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Adaptive Inexact Gradient Method with $(\delta, L, q)$-Model

Formalizes the adaptive inexact gradient method, finite line-search termination, zero-degree
Gasnikov–Tyurin rate, counterexamples, and repaired $O(1/N + \delta / N^{q/2})$ rates for
`arXiv:2405.16140v3` under standard Lean axioms.

## Main declarations
- `AdapGMExitCond`, `AdapGMStepOn`, `exists_adapGM_lineSearch`, `IsAdapGMTraj`,
  `exists_isAdapGMTraj`, `adapGMAvg`, `adapGMAvg_mem`, `adapGM_one_step_le`,
  `adapGM_rate_zero_deg`, `counterexample_adapGM_large_L0`,
  `counterexample_adapGM_literal_lineSearch`, `adapGMOptRho`, `adapGM_optRho_eval_eq`,
  `inf_rho_adapGM_bound`, `theo_Adaptive_GM_reduced`, `IsRegAdapGMTraj`,
  `exists_isRegAdapGMTraj`, `theo_Adaptive_GM_regularized`, `exists_adapGM_euclidean_witness`.

## Source correspondence
Section 4 (`\label{sect_adaptiveGM}`, `\label{alg_AdapGM}`, `\label{exitLDL_G_S}`,
`\label{equmir2DL_G_S}`, `\label{theo_Adaptive_GM}`, `\label{rate_GM}`, `\label{eq_11}`) of
`main_arxiv.tex` (`arXiv:2405.16140v3`).

## Formalization notes
1. Omitting $L_0 \le 2L$ (or $L_0 \le 2\widehat{L}$) invalidates Theorem 4.1, Eq. (4.3) at $N = 1$
   (`counterexample_adapGM_large_L0`).
2. Unregularized $L_{k+1}$-proximal steps under the literal $\delta \|x_{k+1} - x_k\|^q$ slack in
   Algorithm 1, Eq. (4.1) allow an oscillatory trajectory violating Eq. (4.3)
   (`counterexample_adapGM_literal_lineSearch`). Using $(\widehat{\delta}(\rho^*), 0)$-reduced
   tolerance under $L_0 \le 2\widehat{L}(\rho^*)$ (`theo_Adaptive_GM_reduced`) or
   $(L_{k+1} + q\rho^*)$-regularized steps under $L_0 \le 2L$ (`theo_Adaptive_GM_regularized`)
   restores Eq. (4.3).
-/
public section
noncomputable section
namespace Papers.arxiv_2405_16140
open Set Filter Topology BigOperators
open scoped InnerProductSpace
/-! ### 1. Adaptive line search, trajectories, and ergodic average -/
section NormedDefs
variable {E : Type*} [NormedAddCommGroup E]

/-- Backtracking line-search exit inequality for the adaptive inexact gradient method. -/
def AdapGMExitCond (fModel : E → ℝ) (ψ : E → E → ℝ) (δ q Lnext : ℝ) (xk xNext : E) : Prop :=
  fModel xNext ≤ fModel xk + ψ xNext xk + Lnext / 2 * ‖xNext - xk‖ ^ 2 + δ * ‖xNext - xk‖ ^ q
theorem adapGMExitCond_def (fModel : E → ℝ) (ψ : E → E → ℝ) (δ q Lnext : ℝ) (xk xNext : E) :
    AdapGMExitCond fModel ψ δ q Lnext xk xNext = (fModel xNext ≤
      fModel xk + ψ xNext xk + Lnext / 2 * ‖xNext - xk‖ ^ 2 + δ * ‖xNext - xk‖ ^ q) := by rfl
@[simp, grind =] theorem adapGMExitCond_iff {fModel : E → ℝ} {ψ : E → E → ℝ} {δ q Lnext : ℝ}
    {xk xNext : E} : AdapGMExitCond fModel ψ δ q Lnext xk xNext ↔ fModel xNext ≤
      fModel xk + ψ xNext xk + Lnext / 2 * ‖xNext - xk‖ ^ 2 + δ * ‖xNext - xk‖ ^ q := by rfl

/-- Single adaptive backtracking step with proximal regularization shift `shift`. -/
def AdapGMStepOn (Q : Set E) (fModel : E → ℝ) (ψ : E → E → ℝ) (δ q shift Lk Lnext : ℝ) (ik : ℕ)
    (xk xNext : E) : Prop := Lnext = (2 : ℝ) ^ ((ik : ℤ) - 1) * Lk ∧ xNext ∈ Q ∧
      IsMinOn (proxModelObj (fun z ↦ ψ z xk) (Lnext + shift) xk) Q xNext ∧
      AdapGMExitCond fModel ψ δ q Lnext xk xNext ∧ ∀ j < ik, ∃ xCand ∈ Q,
        IsMinOn (proxModelObj (fun z ↦ ψ z xk) ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk + shift) xk) Q
          xCand ∧ ¬ AdapGMExitCond fModel ψ δ q ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) xk xCand
theorem adapGMStepOn_def (Q : Set E) (fModel : E → ℝ) (ψ : E → E → ℝ) (δ q shift Lk Lnext : ℝ)
    (ik : ℕ) (xk xNext : E) : AdapGMStepOn Q fModel ψ δ q shift Lk Lnext ik xk xNext =
      (Lnext = (2 : ℝ) ^ ((ik : ℤ) - 1) * Lk ∧ xNext ∈ Q ∧
        IsMinOn (proxModelObj (fun z ↦ ψ z xk) (Lnext + shift) xk) Q xNext ∧
        AdapGMExitCond fModel ψ δ q Lnext xk xNext ∧ ∀ j < ik, ∃ xCand ∈ Q,
          IsMinOn (proxModelObj (fun z ↦ ψ z xk) ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk + shift) xk) Q
            xCand ∧ ¬ AdapGMExitCond fModel ψ δ q ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) xk xCand) := by
  rfl
@[simp, grind =] theorem adapGMStepOn_iff {Q : Set E} {fModel : E → ℝ} {ψ : E → E → ℝ}
    {δ q shift Lk Lnext : ℝ} {ik : ℕ} {xk xNext : E} :
    AdapGMStepOn Q fModel ψ δ q shift Lk Lnext ik xk xNext ↔
      Lnext = (2 : ℝ) ^ ((ik : ℤ) - 1) * Lk ∧ xNext ∈ Q ∧
        IsMinOn (proxModelObj (fun z ↦ ψ z xk) (Lnext + shift) xk) Q xNext ∧
        AdapGMExitCond fModel ψ δ q Lnext xk xNext ∧ ∀ j < ik, ∃ xCand ∈ Q,
          IsMinOn (proxModelObj (fun z ↦ ψ z xk) ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk + shift) xk) Q
            xCand ∧ ¬ AdapGMExitCond fModel ψ δ q ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) xk xCand := by
  rfl

/-- Full trajectory predicate for the adaptive inexact gradient method on $Q$. -/
def IsAdapGMTraj (Q : Set E) (fModel : E → ℝ) (ψ : E → E → ℝ) (δ q L0 : ℝ) (x : ℕ → E)
    (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ) : Prop := 0 < L0 ∧ x 0 ∈ Q ∧ Lseq 0 = L0 ∧
      ∀ k : ℕ, AdapGMStepOn Q fModel ψ δ q 0 (Lseq k) (Lseq (k + 1)) (iseq k) (x k) (x (k + 1))
theorem isAdapGMTraj_def (Q : Set E) (fModel : E → ℝ) (ψ : E → E → ℝ) (δ q L0 : ℝ)
    (x : ℕ → E) (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ) :
    IsAdapGMTraj Q fModel ψ δ q L0 x Lseq iseq = (0 < L0 ∧ x 0 ∈ Q ∧ Lseq 0 = L0 ∧ ∀ k : ℕ,
      AdapGMStepOn Q fModel ψ δ q 0 (Lseq k) (Lseq (k + 1)) (iseq k) (x k) (x (k + 1))) := by rfl
@[simp, grind =] theorem isAdapGMTraj_iff {Q : Set E} {fModel : E → ℝ} {ψ : E → E → ℝ}
    {δ q L0 : ℝ} {x : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} :
    IsAdapGMTraj Q fModel ψ δ q L0 x Lseq iseq ↔ 0 < L0 ∧ x 0 ∈ Q ∧ Lseq 0 = L0 ∧ ∀ k : ℕ,
      AdapGMStepOn Q fModel ψ δ q 0 (Lseq k) (Lseq (k + 1)) (iseq k) (x k) (x (k + 1)) := by rfl

/-- Regularized adaptive gradient trajectory with $(L_{k+1} + q\rho)$-proximal steps. -/
def IsRegAdapGMTraj (Q : Set E) (fModel : E → ℝ) (ψ : E → E → ℝ) (δ q L0 ρ : ℝ) (x : ℕ → E)
    (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ) : Prop := 0 < L0 ∧ 0 ≤ ρ ∧ x 0 ∈ Q ∧ Lseq 0 = L0 ∧ ∀ k : ℕ,
      AdapGMStepOn Q fModel ψ δ q (q * ρ) (Lseq k) (Lseq (k + 1)) (iseq k) (x k) (x (k + 1))
theorem isRegAdapGMTraj_def (Q : Set E) (fModel : E → ℝ) (ψ : E → E → ℝ) (δ q L0 ρ : ℝ)
    (x : ℕ → E) (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ) :
    IsRegAdapGMTraj Q fModel ψ δ q L0 ρ x Lseq iseq = (0 < L0 ∧ 0 ≤ ρ ∧ x 0 ∈ Q ∧ Lseq 0 = L0 ∧
      ∀ k : ℕ, AdapGMStepOn Q fModel ψ δ q (q * ρ) (Lseq k) (Lseq (k + 1))
        (iseq k) (x k) (x (k + 1))) := by rfl
@[simp, grind =] theorem isRegAdapGMTraj_iff {Q : Set E} {fModel : E → ℝ} {ψ : E → E → ℝ}
    {δ q L0 ρ : ℝ} {x : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} :
    IsRegAdapGMTraj Q fModel ψ δ q L0 ρ x Lseq iseq ↔ 0 < L0 ∧ 0 ≤ ρ ∧ x 0 ∈ Q ∧ Lseq 0 = L0 ∧
      ∀ k : ℕ, AdapGMStepOn Q fModel ψ δ q (q * ρ) (Lseq k) (Lseq (k + 1))
        (iseq k) (x k) (x (k + 1)) := by rfl
private theorem step_seq_mem_and_pos {Q : Set E} {fModel : E → ℝ} {ψ : E → E → ℝ}
    {δ q shift L0 : ℝ} {x : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} (hL0 : 0 < L0) (hx0 : x 0 ∈ Q)
    (h0 : Lseq 0 = L0) (hs : ∀ k, AdapGMStepOn Q fModel ψ δ q shift (Lseq k) (Lseq (k + 1))
      (iseq k) (x k) (x (k + 1))) (k : ℕ) : x k ∈ Q ∧ 0 < Lseq k :=
  ⟨Nat.casesOn k hx0 fun m ↦ (adapGMStepOn_iff.mp (hs m)).2.1,
    Nat.recOn k (h0.symm ▸ hL0) fun m ih ↦
      (adapGMStepOn_iff.mp (hs m)).1.symm ▸ mul_pos (zpow_pos (by norm_num) _) ih⟩
end NormedDefs

section ErgodicAvg
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Step-weighted ergodic average $\widehat{x}_N$ of iterates $x_1, \dots, x_N$. -/
def adapGMAvg (N : ℕ) (x : ℕ → E) (Lseq : ℕ → ℝ) : E :=
  (∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹)⁻¹ • ∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹ • x (k + 1)
theorem adapGMAvg_def (N : ℕ) (x : ℕ → E) (Lseq : ℕ → ℝ) : adapGMAvg N x Lseq =
    (∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹)⁻¹ •
      ∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹ • x (k + 1) := by rfl
@[simp, grind =] theorem adapGMAvg_apply (N : ℕ) (x : ℕ → E) (Lseq : ℕ → ℝ) : adapGMAvg N x Lseq =
    (∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹)⁻¹ •
      ∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹ • x (k + 1) := by rfl
/-- Feasibility of `adapGMAvg N x Lseq ∈ Q` for $N \ge 1$ on convex $Q$. -/
theorem adapGMAvg_mem {Q : Set E} (hQ : Convex ℝ Q) {N : ℕ} (hN : 1 ≤ N) {x : ℕ → E}
    {Lseq : ℕ → ℝ} (hL : ∀ k, 0 < Lseq (k + 1)) (hx : ∀ k, x (k + 1) ∈ Q) :
    adapGMAvg N x Lseq ∈ Q := by
  rw [adapGMAvg_def, Finset.smul_sum]; set S : ℝ := ∑ k ∈ Finset.range N, (Lseq (k + 1))⁻¹
  have hS : 0 < S := Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hL k))
    (Finset.nonempty_range_iff.mpr (by omega))
  simpa only [smul_smul] using hQ.sum_mem (fun k _ ↦ mul_nonneg (inv_nonneg.mpr hS.le)
    (inv_nonneg.mpr (hL k).le)) (by rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']) fun k _ ↦ hx k
end ErgodicAvg

/-! ### 2. Optimal $\rho^*$ scalar minimization -/
/-- Optimal Young-reduction trade-off $\rho^* = (\sqrt{2} R)^{q - 2} N^{(2 - q) / 2} \delta$. -/
def adapGMOptRho (R q δ : ℝ) (N : ℕ) : ℝ :=
  (Real.sqrt 2 * R) ^ (q - 2) * (N : ℝ) ^ ((2 - q) / 2) * δ
theorem adapGMOptRho_def (R q δ : ℝ) (N : ℕ) :
    adapGMOptRho R q δ N = (Real.sqrt 2 * R) ^ (q - 2) * (N : ℝ) ^ ((2 - q) / 2) * δ := by rfl
@[simp, grind =] theorem adapGMOptRho_apply (R q δ : ℝ) (N : ℕ) :
    adapGMOptRho R q δ N = (Real.sqrt 2 * R) ^ (q - 2) * (N : ℝ) ^ ((2 - q) / 2) * δ := by rfl
/-- Strict positivity of `adapGMOptRho R q δ N` when $R > 0$, $\delta > 0$, and $N \ge 1$. -/
theorem adapGMOptRho_pos {R q δ : ℝ} {N : ℕ} (hR : 0 < R) (hδ : 0 < δ) (hN : 1 ≤ N) :
    0 < adapGMOptRho R q δ N := by
  rw [adapGMOptRho_def]; have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); positivity

/-- Exact evaluation of $2\widehat{L}(\rho^*) R^2 / N + 2\widehat{\delta}(\rho^*)$ at $\rho^*$. -/
theorem adapGM_optRho_eval_eq {L R q δ : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hq : q ∈ Ico (0 : ℝ) 2)
    (hR : 0 < R) (hN : 1 ≤ N) : 2 * reducedLip L q (adapGMOptRho R q δ N) * R ^ 2 / (N : ℝ) +
      2 * reducedDelta δ q (adapGMOptRho R q δ N) =
        2 * L * R ^ 2 / (N : ℝ) + 2 * (Real.sqrt 2 * R) ^ q / (N : ℝ) ^ (q / 2) * δ := by
  have h2q : 0 < 2 - q := sub_pos.mpr hq.2
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp only [adapGMOptRho_apply, reducedLip_apply, reducedDelta_apply,
      Real.zero_rpow (show (2 : ℝ) / (2 - q) ≠ 0 by positivity)]; ring
  · set A : ℝ := Real.sqrt 2 * R; set B : ℝ := (N : ℝ); set ρ : ℝ := adapGMOptRho R q δ N
    have hA : 0 < A := by positivity
    have hB : 0 < B := Nat.cast_pos.mpr (by omega)
    have hA2 : 2 * R ^ 2 = A ^ (2 : ℝ) := by
      rw [Real.rpow_two]; simp [A, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hterm1 : 2 * (q * ρ) * R ^ 2 / B = q * (A ^ q / B ^ (q / 2) * δ) := by
      rw [show 2 * (q * ρ) * R ^ 2 / B = q * ((A ^ (q - 2) * (2 * R ^ 2)) *
        (B ^ ((2 - q) / 2) / B ^ (1 : ℝ)) * δ) by
          simp only [ρ, adapGMOptRho_def, Real.rpow_one]; ring,
        hA2, ← Real.rpow_add hA, ← Real.rpow_sub hB, sub_add_cancel,
        show (2 - q) / 2 - 1 = -(q / 2) by ring, Real.rpow_neg hB.le]; ring
    have hρp : ρ ^ (q / (2 - q)) = (A ^ q)⁻¹ * B ^ (q / 2) * δ ^ (q / (2 - q)) := by
      simp only [ρ, adapGMOptRho_def]; rw [Real.mul_rpow (by positivity) hδ_pos.le,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA.le,
        ← Real.rpow_mul hB.le, show (q - 2) * (q / (2 - q)) = -q by field_simp [h2q.ne']; ring,
        show (2 - q) / 2 * (q / (2 - q)) = q / 2 by field_simp [h2q.ne'], Real.rpow_neg hA.le]
    have hδp : δ ^ (2 / (2 - q)) / δ ^ (q / (2 - q)) = δ := by
      rw [← Real.rpow_sub hδ_pos, show 2 / (2 - q) - q / (2 - q) = 1 by field_simp [h2q.ne'],
        Real.rpow_one]
    have hAq := (Real.rpow_pos_of_pos hA q).ne'; have hBq := (Real.rpow_pos_of_pos hB (q / 2)).ne'
    have hδq := (Real.rpow_pos_of_pos hδ_pos (q / (2 - q))).ne'
    have hterm2 : 2 * reducedDelta δ q ρ = (2 - q) * (A ^ q / B ^ (q / 2) * δ) :=
      calc 2 * reducedDelta δ q ρ
          = (2 - q) * (A ^ q / B ^ (q / 2) * (δ ^ (2 / (2 - q)) / δ ^ (q / (2 - q)))) := by
            rw [reducedDelta_def, hρp]; field_simp [hAq, hBq, hδq]
        _ = (2 - q) * (A ^ q / B ^ (q / 2) * δ) := by rw [hδp]
    rw [show 2 * reducedLip L q ρ * R ^ 2 / B + 2 * reducedDelta δ q ρ =
      2 * L * R ^ 2 / B + (2 * (q * ρ) * R ^ 2 / B) + 2 * reducedDelta δ q ρ by
        rw [reducedLip_def]; ring, hterm1, hterm2]; ring

/-- Infimum over $\rho > 0$ of $2(L + q\rho) R^2 / N + 2\widehat{\delta}(\delta, q, \rho)$. -/
theorem inf_rho_adapGM_bound {gap δ L q R : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hq : q ∈ Ico (0 : ℝ) 2)
    (hR : 0 < R) (hN : 1 ≤ N)
    (hbound : ∀ ρ > 0, gap ≤ 2 * reducedLip L q ρ * R ^ 2 / (N : ℝ) + 2 * reducedDelta δ q ρ) :
    gap ≤ 2 * L * R ^ 2 / (N : ℝ) + 2 * (Real.sqrt 2 * R) ^ q / (N : ℝ) ^ (q / 2) * δ := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · have h2q : (2 : ℝ) / (2 - q) ≠ 0 := by have := sub_pos.mpr hq.2; positivity
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [mul_zero, add_zero]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set D : ℝ := 2 * (q + 1) * R ^ 2 / (N : ℝ); have hD : 0 < D := by have := hq.1; positivity
    have hb := hbound (ε / D) (div_pos hε hD)
    rw [show reducedDelta 0 q (ε / D) = 0 by simp [Real.zero_rpow h2q], reducedLip_def] at hb
    have hqD : 2 * q * R ^ 2 / (N : ℝ) ≤ D :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg R]) hN_pos.le
    linarith [mul_le_mul_of_nonneg_right hqD (div_pos hε hD).le, mul_div_cancel₀ ε hD.ne',
      show 2 * (L + q * (ε / D)) * R ^ 2 / (N : ℝ) =
        2 * L * R ^ 2 / (N : ℝ) + 2 * q * R ^ 2 / (N : ℝ) * (ε / D) by ring]
  · exact (hbound _ (adapGMOptRho_pos hR hδ_pos hN)).trans_eq (adapGM_optRho_eval_eq hδ hq hR hN)

/-! ### 3. Line-search termination, zero-degree rate, and repaired convergence theorems -/
section InnerProductTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem model_psi_convexOn {Q : Set E} {δ L q : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ}
    (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ) {y : E} (hy : y ∈ Q) :
    ConvexOn ℝ Q (fun z ↦ ψ z y) := (isInexactModelAt_iff.mp (isConvexInexactModelAt_iff.mp
      ((isConvexInexactModelOn_iff.mp hmod).2.2.2.2 y hy)).2.1).2.2.2.2.1

/-- `AdapGMExitCond` holds for $x_k, x_{\mathrm{cand}} \in Q$ when $L \le L_{\mathrm{cand}}$. -/
theorem adapGMExitCond_of_le {Q : Set E} {δ L q Lcand : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ}
    (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ) {xk xCand : E} (hxk : xk ∈ Q)
    (hxCand : xCand ∈ Q) (hL : L ≤ Lcand) : AdapGMExitCond fModel ψ δ q Lcand xk xCand := by
  rw [adapGMExitCond_iff]; have hm := isConvexInexactModelOn_iff.mp hmod
  have hub := (isInexactModelAt_iff.mp (isConvexInexactModelAt_iff.mp (hm.2.2.2.2 xk hxk)).2.1
    ).2.2.2.2.2.2 xCand hxCand
  linarith [(hm.2.2.2.2 xCand hxCand).fy_le,
    mul_le_mul_of_nonneg_right (show L / 2 ≤ Lcand / 2 by linarith) (sq_nonneg ‖xCand - xk‖)]

private theorem step_lseq_le_two_mul {Q : Set E} {δ L q shift Lk Lnext : ℝ} {ik : ℕ}
    {f fModel : E → ℝ} {ψ : E → E → ℝ} {xk xNext : E}
    (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ) (hxk : xk ∈ Q)
    (hstep : AdapGMStepOn Q fModel ψ δ q shift Lk Lnext ik xk xNext) (hLk : Lk ≤ 2 * L) :
    Lnext ≤ 2 * L := by
  have hL_pos : 0 < L := (isConvexInexactModelOn_iff.mp hmod).2.2.1
  have hs := adapGMStepOn_iff.mp hstep; rw [hs.1]
  rcases eq_or_ne ik 0 with rfl | hipos
  · norm_num; linarith
  · obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero hipos
    obtain ⟨xCand, hc_mem, _, hnot⟩ := hs.2.2.2.2 j (by omega)
    have hMj_lt : (2 : ℝ) ^ ((j : ℤ) - 1) * Lk < L := by
      by_contra hge; exact hnot (adapGMExitCond_of_le hmod hxk hc_mem (le_of_not_gt hge))
    rw [show ((ik : ℤ) - 1) = 1 + ((j : ℤ) - 1) by omega, zpow_add₀ (by norm_num), zpow_one,
      mul_assoc]; linarith

private theorem seq_lseq_le_two_mul {Q : Set E} {δ L q shift L0 : ℝ} {f fModel : E → ℝ}
    {ψ : E → E → ℝ} {x : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ}
    (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ) (hL0_pos : 0 < L0) (hx0 : x 0 ∈ Q)
    (h0 : Lseq 0 = L0) (hs : ∀ k, AdapGMStepOn Q fModel ψ δ q shift (Lseq k) (Lseq (k + 1))
      (iseq k) (x k) (x (k + 1))) (hL0 : L0 ≤ 2 * L) (k : ℕ) : Lseq k ≤ 2 * L :=
  Nat.recOn k (h0.symm ▸ hL0) fun m ih ↦
    step_lseq_le_two_mul hmod (step_seq_mem_and_pos hL0_pos hx0 h0 hs m).1 (hs m) ih

/-- Along any adaptive gradient trajectory, $L_0 \le 2L$ implies $L_k \le 2L$ for all $k$. -/
theorem IsAdapGMTraj.lseq_le_two_mul {Q : Set E} {δ L q L0 : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ}
    {x : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ)
    (htraj : IsAdapGMTraj Q fModel ψ δ q L0 x Lseq iseq) (hL0 : L0 ≤ 2 * L) (k : ℕ) :
    Lseq k ≤ 2 * L :=
  let hi := isAdapGMTraj_iff.mp htraj
  seq_lseq_le_two_mul hmod hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 hL0 k

private theorem exists_shifted_lineSearch {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    {δ L q Lk shift : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ}
    (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ) {xk : E} (hxk : xk ∈ Q)
    (hψ_cont : ContinuousOn (fun z ↦ ψ z xk) Q) (hLk : 0 < Lk) (hshift : 0 ≤ shift) :
    ∃ (ik : ℕ) (xNext : E),
      AdapGMStepOn Q fModel ψ δ q shift Lk ((2 : ℝ) ^ ((ik : ℤ) - 1) * Lk) ik xk xNext := by
  classical
  have hψ_conv := model_psi_convexOn hmod hxk
  have hM_pos (i : ℕ) : 0 < (2 : ℝ) ^ ((i : ℤ) - 1) * Lk + shift :=
    add_pos_of_pos_of_nonneg (mul_pos (zpow_pos (by norm_num) _) hLk) hshift
  let m := Nat.ceil (L / Lk) + 1
  have hm : L ≤ (2 : ℝ) ^ ((m : ℤ) - 1) * Lk := by
    rw [show ((m : ℤ) - 1) = (Nat.ceil (L / Lk) : ℤ) by omega, zpow_natCast]
    exact (div_le_iff₀ hLk).mp ((Nat.le_ceil _).trans
      (by exact_mod_cast (Nat.ceil (L / Lk)).lt_two_pow_self.le))
  obtain ⟨xm, ⟨hxm_mem, hxm_min⟩, _⟩ := existsUnique_proxModel_min hQ_ne hQ_comp hψ_conv hψ_cont
    (hM_pos m) xk
  have hexP : ∃ i : ℕ, ∃ xNext ∈ Q,
      IsMinOn (proxModelObj (fun z ↦ ψ z xk) ((2 : ℝ) ^ ((i : ℤ) - 1) * Lk + shift) xk) Q xNext ∧
      AdapGMExitCond fModel ψ δ q ((2 : ℝ) ^ ((i : ℤ) - 1) * Lk) xk xNext :=
    ⟨m, xm, hxm_mem, hxm_min, adapGMExitCond_of_le hmod hxk hxm_mem hm⟩
  obtain ⟨xNext, hx_mem, hx_min, hx_exit⟩ := Nat.find_spec hexP
  refine ⟨Nat.find hexP, xNext,
    adapGMStepOn_iff.mpr ⟨rfl, hx_mem, hx_min, hx_exit, fun j hj ↦ ?_⟩⟩
  obtain ⟨xCand, ⟨hc_mem, hc_min⟩, _⟩ := existsUnique_proxModel_min hQ_ne hQ_comp hψ_conv hψ_cont
    (hM_pos j) xk
  exact ⟨xCand, hc_mem, hc_min, fun hexit ↦ Nat.find_min hexP hj ⟨xCand, hc_mem, hc_min, hexit⟩⟩

/-- Finite termination and step-size bound for the adaptive backtracking line search on $Q$. -/
theorem exists_adapGM_lineSearch {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    {δ L q Lk : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ}
    (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ) {xk : E} (hxk : xk ∈ Q)
    (hψ_cont : ContinuousOn (fun z ↦ ψ z xk) Q) (hLk : 0 < Lk) :
    (∀ Lcand ≥ L, ∃! xCand, xCand ∈ Q ∧ IsMinOn (proxModelObj (fun z ↦ ψ z xk) Lcand xk) Q xCand ∧
      AdapGMExitCond fModel ψ δ q Lcand xk xCand) ∧
    ∃ ik : ℕ, ∃ xNext ∈ Q, let Lnext := (2 : ℝ) ^ ((ik : ℤ) - 1) * Lk
      IsMinOn (proxModelObj (fun z ↦ ψ z xk) Lnext xk) Q xNext ∧
      AdapGMExitCond fModel ψ δ q Lnext xk xNext ∧ (∀ j < ik, ∃ xCand ∈ Q,
        IsMinOn (proxModelObj (fun z ↦ ψ z xk) ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) xk) Q xCand ∧
        ¬ AdapGMExitCond fModel ψ δ q ((2 : ℝ) ^ ((j : ℤ) - 1) * Lk) xk xCand) ∧
      (Lk ≤ 2 * L → Lnext ≤ 2 * L) := by
  have hL_pos : 0 < L := (isConvexInexactModelOn_iff.mp hmod).2.2.1
  refine ⟨fun Lcand hLcand ↦ ?_, ?_⟩
  · obtain ⟨xCand, ⟨hx_mem, hx_min⟩, huniq⟩ := existsUnique_proxModel_min hQ_ne hQ_comp
      (model_psi_convexOn hmod hxk) hψ_cont (hL_pos.trans_le hLcand) xk
    exact ⟨xCand, ⟨hx_mem, hx_min, adapGMExitCond_of_le hmod hxk hx_mem hLcand⟩,
      fun y ⟨hy_mem, hy_min, _⟩ ↦ huniq y ⟨hy_mem, hy_min⟩⟩
  · obtain ⟨ik, xNext, hstep⟩ :=
      exists_shifted_lineSearch hQ_ne hQ_comp hmod hxk hψ_cont hLk le_rfl
    have hs := adapGMStepOn_iff.mp hstep; simp only [add_zero] at hs
    exact ⟨ik, xNext, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2,
      step_lseq_le_two_mul hmod hxk hstep⟩
private theorem exists_shifted_traj {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    {δ L q L0 shift : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ}
    (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ)
    (hψ_cont : ∀ y ∈ Q, ContinuousOn (fun z ↦ ψ z y) Q) {x0 : E} (hx0 : x0 ∈ Q) (hL0 : 0 < L0)
    (hshift : 0 ≤ shift) : ∃ (x : ℕ → E) (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ), x 0 = x0 ∧ Lseq 0 = L0 ∧
      ∀ k, AdapGMStepOn Q fModel ψ δ q shift (Lseq k) (Lseq (k + 1)) (iseq k)
        (x k) (x (k + 1)) := by
  let hex (p : {p : E × ℝ // p.1 ∈ Q ∧ 0 < p.2}) :=
    exists_shifted_lineSearch hQ_ne hQ_comp hmod p.2.1 (hψ_cont p.1.1 p.2.1) p.2.2 hshift
  let ik (p : {p : E × ℝ // p.1 ∈ Q ∧ 0 < p.2}) : ℕ := Classical.choose (hex p)
  let xN (p : {p : E × ℝ // p.1 ∈ Q ∧ 0 < p.2}) : E :=
    Classical.choose (Classical.choose_spec (hex p))
  have hs (p : {p : E × ℝ // p.1 ∈ Q ∧ 0 < p.2}) :=
    Classical.choose_spec (Classical.choose_spec (hex p))
  let st : ℕ → {p : E × ℝ // p.1 ∈ Q ∧ 0 < p.2} := Nat.rec ⟨(x0, L0), hx0, hL0⟩ fun _ p ↦
    ⟨(xN p, (2 : ℝ) ^ ((ik p : ℤ) - 1) * p.1.2), (adapGMStepOn_iff.mp (hs p)).2.1,
      mul_pos (zpow_pos (by norm_num) _) p.2.2⟩
  exact ⟨fun k ↦ (st k).1.1, fun k ↦ (st k).1.2, fun k ↦ ik (st k), rfl, rfl, fun k ↦ hs (st k)⟩

/-- Existence of a full adaptive gradient trajectory starting from $x_0 \in Q$ and $L_0 > 0$. -/
theorem exists_isAdapGMTraj {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    {δ L q L0 : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ}
    (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ)
    (hψ_cont : ∀ y ∈ Q, ContinuousOn (fun z ↦ ψ z y) Q) {x0 : E} (hx0 : x0 ∈ Q) (hL0 : 0 < L0) :
    ∃ (x : ℕ → E) (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ), x 0 = x0 ∧ IsAdapGMTraj Q fModel ψ δ q L0 x Lseq
      iseq ∧ (L0 ≤ 2 * L → ∀ k, Lseq k ≤ 2 * L) := by
  obtain ⟨x, Lseq, iseq, hx0_eq, hL0_eq, hsteps⟩ :=
    exists_shifted_traj hQ_ne hQ_comp hmod hψ_cont hx0 hL0 le_rfl
  have htraj := isAdapGMTraj_iff.mpr ⟨hL0, hx0_eq ▸ hx0, hL0_eq, hsteps⟩
  exact ⟨x, Lseq, iseq, hx0_eq, htraj, fun hle k ↦ htraj.lseq_le_two_mul hmod hle k⟩
private theorem prox_exit_one_step_le {Q : Set E} {δ L q M δStep qStep : ℝ} {f fModel : E → ℝ}
    {ψ : E → E → ℝ} {xk xNext xStar : E} (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ)
    (hxk : xk ∈ Q) (hxNext : xNext ∈ Q) (hxStar : xStar ∈ Q) (hM : 0 < M)
    (hmin : IsMinOn (proxModelObj (fun z ↦ ψ z xk) M xk) Q xNext)
    (hexit : AdapGMExitCond fModel ψ δStep qStep M xk xNext) :
    M⁻¹ * (fModel xNext - f xStar) ≤ 1 / 2 * ‖xStar - xk‖ ^ 2 -
      1 / 2 * ‖xStar - xNext‖ ^ 2 + δStep / M * ‖xNext - xk‖ ^ qStep := by
  have hlo := (isConvexInexactModelAt_iff.mp
    ((isConvexInexactModelOn_iff.mp hmod).2.2.2.2 xk hxk)).2.2 xStar hxStar
  have h3pt := proxModel_three_point_le (model_psi_convexOn hmod hxk) hM.le hxNext hmin hxStar
  have hmul := mul_le_mul_of_nonneg_left (show fModel xNext - f xStar ≤
    M / 2 * ‖xStar - xk‖ ^ 2 - M / 2 * ‖xStar - xNext‖ ^ 2 + δStep * ‖xNext - xk‖ ^ qStep by
      linarith [adapGMExitCond_iff.mp hexit]) (inv_nonneg.mpr hM.le)
  linarith [show M⁻¹ * (M / 2 * ‖xStar - xk‖ ^ 2 - M / 2 * ‖xStar - xNext‖ ^ 2 +
      δStep * ‖xNext - xk‖ ^ qStep) = 1 / 2 * ‖xStar - xk‖ ^ 2 - 1 / 2 * ‖xStar - xNext‖ ^ 2 +
        δStep / M * ‖xNext - xk‖ ^ qStep by field_simp [hM.ne']]

/-- One-step telescoping progress bound for any adaptive gradient trajectory. -/
theorem adapGM_one_step_le {Q : Set E} {δ L q L0 : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ}
    {x : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ)
    (htraj : IsAdapGMTraj Q fModel ψ δ q L0 x Lseq iseq) {xStar : E} (hxStar : xStar ∈ Q)
    (k : ℕ) : (Lseq (k + 1))⁻¹ * (fModel (x (k + 1)) - f xStar) ≤ 1 / 2 * ‖xStar - x k‖ ^ 2 -
      1 / 2 * ‖xStar - x (k + 1)‖ ^ 2 + δ / Lseq (k + 1) * ‖x (k + 1) - x k‖ ^ q := by
  have hi := isAdapGMTraj_iff.mp htraj; have hs := adapGMStepOn_iff.mp (hi.2.2.2 k)
  exact prox_exit_one_step_le hmod (step_seq_mem_and_pos hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 k).1
    hs.2.1 hxStar (step_seq_mem_and_pos hi.1 hi.2.1 hi.2.2.1 hi.2.2.2 (k + 1)).2
    (by simpa only [add_zero] using hs.2.2.1) hs.2.2.2.1
private theorem ergodic_gap_le_of_zero_deg_steps {Q : Set E} {δHat LHat R : ℝ}
    {f fModel : E → ℝ} {ψ : E → E → ℝ} (x : ℕ → E) (Mseq : ℕ → ℝ) {xStar : E} {N : ℕ}
    (hmod : IsConvexInexactModelOn Q δHat LHat 0 f fModel ψ) (hx_mem : ∀ k, x k ∈ Q)
    (hM_pos : ∀ k, 0 < Mseq (k + 1)) (hM_le : ∀ k, Mseq (k + 1) ≤ 2 * LHat)
    (hmin : ∀ k, IsMinOn (proxModelObj (fun z ↦ ψ z (x k)) (Mseq (k + 1)) (x k)) Q (x (k + 1)))
    (hexit : ∀ k, AdapGMExitCond fModel ψ δHat 0 (Mseq (k + 1)) (x k) (x (k + 1)))
    (hxStar : xStar ∈ Q) (hR : 0 < R) (hR0 : 1 / 2 * ‖xStar - x 0‖ ^ 2 ≤ R ^ 2) (hN : 1 ≤ N) :
    f (adapGMAvg N x Mseq) - f xStar ≤ 2 * LHat * R ^ 2 / (N : ℝ) + 2 * δHat := by
  have hm := isConvexInexactModelOn_iff.mp hmod; have hLHat_pos : 0 < LHat := hm.2.2.1
  set S : ℝ := ∑ k ∈ Finset.range N, (Mseq (k + 1))⁻¹
  have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hM_pos k))
    (Finset.nonempty_range_iff.mpr (by omega))
  have hsum_step : ∑ k ∈ Finset.range N, (Mseq (k + 1))⁻¹ * (f (x (k + 1)) - f xStar) ≤
      R ^ 2 + S * (2 * δHat) := by
    have hs := Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ show
        (Mseq (k + 1))⁻¹ * (f (x (k + 1)) - f xStar) ≤ (1 / 2 * ‖xStar - x k‖ ^ 2 -
          1 / 2 * ‖xStar - x (k + 1)‖ ^ 2) + (Mseq (k + 1))⁻¹ * (2 * δHat) from by
      have h1 := prox_exit_one_step_le hmod (hx_mem k) (hx_mem (k + 1)) hxStar (hM_pos k) (hmin k)
        (hexit k)
      have hfy := (hm.2.2.2.2 (x (k + 1)) (hx_mem (k + 1))).sub_fy_le_rpow hR.le
      rw [Real.rpow_zero, mul_one] at h1 hfy
      linarith [mul_le_mul_of_nonneg_left hfy (inv_nonneg.mpr (hM_pos k).le), show
        δHat / Mseq (k + 1) + (Mseq (k + 1))⁻¹ * δHat = (Mseq (k + 1))⁻¹ * (2 * δHat) by ring]
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ 1 / 2 * ‖xStar - x k‖ ^ 2),
      ← Finset.sum_mul] at hs; linarith [show (0 : ℝ) ≤ 1 / 2 * ‖xStar - x N‖ ^ 2 by positivity]
  have hw_sum : ∑ k ∈ Finset.range N, S⁻¹ * (Mseq (k + 1))⁻¹ = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']
  have hjensen : f (adapGMAvg N x Mseq) - f xStar ≤
      S⁻¹ * ∑ k ∈ Finset.range N, (Mseq (k + 1))⁻¹ * (f (x (k + 1)) - f xStar) :=
    calc f (adapGMAvg N x Mseq) - f xStar ≤ (∑ k ∈ Finset.range N, S⁻¹ * (Mseq (k + 1))⁻¹ *
            f (x (k + 1))) - (∑ k ∈ Finset.range N, S⁻¹ * (Mseq (k + 1))⁻¹) * f xStar := by
          rw [hw_sum, one_mul, adapGMAvg_def, Finset.smul_sum]; refine sub_le_sub_right ?_ _
          simpa only [smul_smul, smul_eq_mul] using hm.1.map_sum_le (fun k _ ↦ mul_nonneg
            (inv_nonneg.mpr hS_pos.le) (inv_nonneg.mpr (hM_pos k).le)) hw_sum
            (fun k _ ↦ hx_mem (k + 1))
      _ = S⁻¹ * ∑ k ∈ Finset.range N, (Mseq (k + 1))⁻¹ * (f (x (k + 1)) - f xStar) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS_ge : (N : ℝ) / (2 * LHat) ≤ S := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv] using
      Finset.sum_le_sum (s := Finset.range N) (fun k _ ↦ inv_anti₀ (hM_pos k) (hM_le k))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  linarith [mul_le_mul_of_nonneg_left hsum_step (inv_nonneg.mpr hS_pos.le),
    show S⁻¹ * (R ^ 2 + S * (2 * δHat)) = R ^ 2 / S + 2 * δHat by field_simp [hS_pos.ne'],
    div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) hS_ge,
    show R ^ 2 / ((N : ℝ) / (2 * LHat)) = 2 * LHat * R ^ 2 / (N : ℝ) by
      field_simp [hN_pos.ne', hLHat_pos.ne']]

/-- Ergodic convergence rate for the zero-degree ($q = 0$) adaptive gradient method. -/
theorem adapGM_rate_zero_deg {Q : Set E} {δHat LHat L0 R : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ}
    {x : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} {xStar : E} {N : ℕ}
    (hmod : IsConvexInexactModelOn Q δHat LHat 0 f fModel ψ)
    (htraj : IsAdapGMTraj Q fModel ψ δHat 0 L0 x Lseq iseq) (hL0 : L0 ≤ 2 * LHat)
    (hxStar : xStar ∈ Q) (hR : 0 < R) (hR0 : 1 / 2 * ‖xStar - x 0‖ ^ 2 ≤ R ^ 2) (hN : 1 ≤ N) :
    f (adapGMAvg N x Lseq) - f xStar ≤ 2 * LHat * R ^ 2 / (N : ℝ) + 2 * δHat := by
  have hi := isAdapGMTraj_iff.mp htraj; have hmp := step_seq_mem_and_pos hi.1 hi.2.1 hi.2.2.1
    hi.2.2.2
  exact ergodic_gap_le_of_zero_deg_steps x Lseq hmod (fun k ↦ (hmp k).1)
    (fun k ↦ (hmp (k + 1)).2) (fun k ↦ htraj.lseq_le_two_mul hmod hL0 (k + 1))
    (fun k ↦ by simpa only [add_zero] using (adapGMStepOn_iff.mp (hi.2.2.2 k)).2.2.1)
    (fun k ↦ (adapGMStepOn_iff.mp (hi.2.2.2 k)).2.2.2.1) hxStar hR hR0 hN
private theorem isConvexInexactModelOn_zero_deg_of_optRho {Q : Set E} {δ L q R : ℝ} {N : ℕ}
    {f fModel : E → ℝ} {ψ : E → E → ℝ} (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ)
    (hR : 0 < R) (hN : 1 ≤ N) : IsConvexInexactModelOn Q (reducedDelta δ q (adapGMOptRho R q δ N))
      (reducedLip L q (adapGMOptRho R q δ N)) 0 f fModel ψ := by
  have hiff := isConvexInexactModelOn_iff.mp hmod
  rcases eq_or_lt_of_le hiff.2.1 with rfl | hδ_pos
  · have h2q : (2 : ℝ) / (2 - q) ≠ 0 := by have := sub_pos.mpr hiff.2.2.2.1.2; positivity
    simp only [adapGMOptRho_apply, mul_zero, reducedDelta_apply, Real.zero_rpow h2q, zero_div,
      reducedLip_apply, add_zero, isConvexInexactModelOn_iff, isConvexInexactModelAt_iff,
      isInexactModelAt_iff] at hiff ⊢
    exact ⟨hiff.1, le_rfl, hiff.2.2.1, ⟨le_rfl, zero_lt_two⟩, fun y hy ↦ ⟨hiff.1, ⟨le_rfl,
      hiff.2.2.1, ⟨le_rfl, zero_lt_two⟩, hy, (hiff.2.2.2.2 y hy).2.1.2.2.2.2.1,
      (hiff.2.2.2.2 y hy).2.1.2.2.2.2.2.1, fun u hu ↦ by
        simpa using (hiff.2.2.2.2 y hy).2.1.2.2.2.2.2.2 u hu⟩, (hiff.2.2.2.2 y hy).2.2⟩⟩
  · exact hmod.to_zero_deg (adapGMOptRho_pos hR hδ_pos hN)
/-- Repaired adaptive gradient rate via zero-degree Young reduction at $\rho^*$. -/
theorem theo_Adaptive_GM_reduced {Q : Set E} {δ L q L0 R : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ}
    {x : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} {xStar : E} {N : ℕ}
    (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ)
    (htraj : IsAdapGMTraj Q fModel ψ (reducedDelta δ q (adapGMOptRho R q δ N)) 0 L0 x Lseq iseq)
    (hL0 : L0 ≤ 2 * reducedLip L q (adapGMOptRho R q δ N)) (hxStar : xStar ∈ Q) (hR : 0 < R)
    (hR0 : 1 / 2 * ‖xStar - x 0‖ ^ 2 ≤ R ^ 2) (hN : 1 ≤ N) : f (adapGMAvg N x Lseq) - f xStar ≤
      2 * L * R ^ 2 / (N : ℝ) + 2 * (Real.sqrt 2 * R) ^ q / (N : ℝ) ^ (q / 2) * δ := by
  have hiff := isConvexInexactModelOn_iff.mp hmod
  exact (adapGM_rate_zero_deg (isConvexInexactModelOn_zero_deg_of_optRho hmod hR hN)
    htraj hL0 hxStar hR hR0 hN).trans_eq (adapGM_optRho_eval_eq hiff.2.1 hiff.2.2.2.1 hR hN)
/-- Existence of a $(L_{k+1} + q\rho)$-regularized adaptive gradient trajectory on $Q$. -/
theorem exists_isRegAdapGMTraj {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    {δ L q L0 ρ : ℝ} {f fModel : E → ℝ} {ψ : E → E → ℝ}
    (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ)
    (hψ_cont : ∀ y ∈ Q, ContinuousOn (fun z ↦ ψ z y) Q) {x0 : E} (hx0 : x0 ∈ Q) (hL0 : 0 < L0)
    (hρ : 0 ≤ ρ) : ∃ (x : ℕ → E) (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ),
      x 0 = x0 ∧ IsRegAdapGMTraj Q fModel ψ δ q L0 ρ x Lseq iseq := by
  obtain ⟨x, Lseq, iseq, hx0_eq, hL0_eq, hsteps⟩ := exists_shifted_traj hQ_ne hQ_comp hmod
    hψ_cont hx0 hL0 (mul_nonneg (isConvexInexactModelOn_iff.mp hmod).2.2.2.1.1 hρ)
  exact ⟨x, Lseq, iseq, hx0_eq, isRegAdapGMTraj_iff.mpr ⟨hL0, hρ, hx0_eq ▸ hx0, hL0_eq, hsteps⟩⟩
/-- Repaired rate under $(L_{k+1} + q\rho^*)$-regularized steps and $L_0 \le 2L$. -/
theorem theo_Adaptive_GM_regularized {Q : Set E} {δ L q L0 R : ℝ} {f fModel : E → ℝ}
    {ψ : E → E → ℝ} {x : ℕ → E} {Lseq : ℕ → ℝ} {iseq : ℕ → ℕ} {xStar : E} {N : ℕ}
    (hmod : IsConvexInexactModelOn Q δ L q f fModel ψ)
    (htraj : IsRegAdapGMTraj Q fModel ψ δ q L0 (adapGMOptRho R q δ N) x Lseq iseq)
    (hL0 : L0 ≤ 2 * L) (hxStar : xStar ∈ Q) (hR : 0 < R) (hR0 : 1 / 2 * ‖xStar - x 0‖ ^ 2 ≤ R ^ 2)
    (hN : 1 ≤ N) : f (adapGMAvg N x (fun k ↦ Lseq k + q * adapGMOptRho R q δ N)) - f xStar ≤
      2 * L * R ^ 2 / (N : ℝ) + 2 * (Real.sqrt 2 * R) ^ q / (N : ℝ) ^ (q / 2) * δ := by
  have hm := isConvexInexactModelOn_iff.mp hmod; have hδ : 0 ≤ δ := hm.2.1
  have hq : q ∈ Ico (0 : ℝ) 2 := hm.2.2.2.1; have hreg := isRegAdapGMTraj_iff.mp htraj
  set ρ : ℝ := adapGMOptRho R q δ N
  have hmp := step_seq_mem_and_pos hreg.1 hreg.2.2.1 hreg.2.2.2.1 hreg.2.2.2.2
  have hLseq_le := seq_lseq_le_two_mul hmod hreg.1 hreg.2.2.1 hreg.2.2.2.1 hreg.2.2.2.2 hL0
  have hexit0 (k : ℕ) : AdapGMExitCond fModel ψ (reducedDelta δ q ρ) 0
      (Lseq (k + 1) + q * ρ) (x k) (x (k + 1)) := by
    have hex := adapGMExitCond_iff.mp (adapGMStepOn_iff.mp (hreg.2.2.2.2 k)).2.2.2.1
    rw [adapGMExitCond_iff, Real.rpow_zero, mul_one]
    rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · have h2q : (2 : ℝ) / (2 - q) ≠ 0 := by have := sub_pos.mpr hq.2; positivity
      rw [show ρ = 0 by simp [ρ], show reducedDelta 0 q 0 = 0 by simp [Real.zero_rpow h2q]]
      simpa only [mul_zero, add_zero, zero_mul] using hex
    · linarith [young_rpow_norm_le hδ (adapGMOptRho_pos (q := q) hR hδ_pos hN) hq (x (k + 1))
        (x k)]
  exact (ergodic_gap_le_of_zero_deg_steps x (fun k ↦ Lseq k + q * ρ)
    (isConvexInexactModelOn_zero_deg_of_optRho hmod hR hN) (fun k ↦ (hmp k).1)
    (fun k ↦ add_pos_of_pos_of_nonneg (hmp (k + 1)).2 (mul_nonneg hq.1 hreg.2.1))
    (fun k ↦ by rw [reducedLip_def]; linarith [hLseq_le (k + 1), mul_nonneg hq.1 hreg.2.1])
    (fun k ↦ (adapGMStepOn_iff.mp (hreg.2.2.2.2 k)).2.2.1) hexit0 hxStar hR hR0 hN).trans_eq
    (adapGM_optRho_eval_eq hδ hq hR hN)
end InnerProductTheory

/-! ### 4. Counterexamples and Euclidean intended-domain witness -/
section CounterexamplesAndWitness
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private def pt1 (t : ℝ) : E1 := WithLp.toLp 2 ![t]
private def unitIntervalE1 : Set E1 := {x | x 0 ∈ Icc (0 : ℝ) 1}
@[simp] private theorem pt1_apply (t : ℝ) : pt1 t 0 = t := rfl
private theorem norm_sq_e1 (v : E1) : ‖v‖ ^ 2 = v 0 ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
private theorem norm_e1 (v : E1) : ‖v‖ = |v 0| := by
  rw [← Real.sqrt_sq_eq_abs, ← norm_sq_e1, Real.sqrt_sq (norm_nonneg v)]
private theorem inner_pt1 (c : ℝ) (v : E1) : ⟪pt1 c, v⟫_ℝ = c * v 0 := by
  simp [pt1, PiLp.inner_apply, mul_comm]
private theorem unitIntervalE1_eq_closedBall :
    unitIntervalE1 = Metric.closedBall (pt1 (1 / 2)) (1 / 2) := by
  ext x; change x 0 ∈ Icc (0 : ℝ) 1 ↔ _; simp only [mem_Icc, Metric.mem_closedBall, dist_eq_norm,
    norm_e1, PiLp.sub_apply, pt1_apply, abs_le]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
private theorem convex_unitIntervalE1 : Convex ℝ unitIntervalE1 :=
  unitIntervalE1_eq_closedBall ▸ convex_closedBall _ _
private theorem compact_unitIntervalE1 : IsCompact unitIntervalE1 :=
  unitIntervalE1_eq_closedBall ▸ isCompact_closedBall _ _
private theorem linear_smooth_convex_e1 {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ unitIntervalE1 (fun x : E1 ↦ c * x 0) ∧
      IsSmoothOn unitIntervalE1 1 (fun x : E1 ↦ c * x 0) (fun _ ↦ pt1 c) ∧
      IsMinOn (fun x : E1 ↦ c * x 0) unitIntervalE1 (pt1 0) :=
  ⟨⟨convex_unitIntervalE1, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩,
    isSmoothOn_iff.mpr ⟨zero_lt_one, fun u _ v _ ↦ by
      simp only [inner_pt1, PiLp.sub_apply]; nlinarith [sq_nonneg ‖u - v‖]⟩,
    fun u hu ↦ by
      change c * (pt1 0) 0 ≤ c * u 0
      simp only [Fin.isValue, pt1_apply, mul_zero]; exact mul_nonneg hc hu.1⟩
private theorem half_norm_sub_sq_le_e1 {u v : E1} (hu : u ∈ unitIntervalE1)
    (hv : v ∈ unitIntervalE1) : 1 / 2 * ‖u - v‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
  rw [norm_sq_e1, div_pow, Real.sq_sqrt (by norm_num)]; simp only [PiLp.sub_apply]
  nlinarith [hu.1, hu.2, hv.1, hv.2]
/-- Counterexample: omitting $L_0 \le 2L$ breaks the bound at $N = 1$ even when $\delta = 0$. -/
theorem counterexample_adapGM_large_L0 :
    let V := EuclideanSpace ℝ (Fin 1); ∃ (Q : Set V) (f : V → ℝ) (g : V → V) (ψ : V → V → ℝ)
      (x0 xStar : V) (R L0 : ℝ) (x : ℕ → V) (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ),
      Q.Nonempty ∧ IsCompact Q ∧ Convex ℝ Q ∧ IsSmoothOn Q 1 f g ∧
      IsConvexInexactModelOn Q 0 1 1 f f ψ ∧ IsMinOn f Q xStar ∧ xStar ∈ Q ∧ x0 ∈ Q ∧ x 0 = x0 ∧
      0 < R ∧ 1 / 2 * ‖xStar - x0‖ ^ 2 ≤ R ^ 2 ∧ 0 < L0 ∧ IsAdapGMTraj Q f ψ 0 1 L0 x Lseq iseq ∧
      2 * 1 * R ^ 2 / (1 : ℝ) + 2 * (Real.sqrt 2 * R) ^ (1 : ℝ) / (1 : ℝ) ^ ((1 : ℝ) / 2) * 0 <
        f (adapGMAvg 1 x Lseq) - f xStar := by
  let Q := unitIntervalE1; let f : E1 → ℝ := fun x ↦ 10 * x 0; let g : E1 → E1 := fun _ ↦ pt1 10
  let ψ : E1 → E1 → ℝ := fun x y ↦ ⟪g y, x - y⟫_ℝ; let x0 : E1 := pt1 1
  let xStar : E1 := pt1 0; let R : ℝ := 1 / Real.sqrt 2
  have hx0 : x0 ∈ Q := ⟨zero_le_one, le_rfl⟩; have hxStar : xStar ∈ Q := ⟨le_rfl, zero_le_one⟩
  obtain ⟨hf_conv, hsmooth, hmin0⟩ := linear_smooth_convex_e1 (c := 10) (by norm_num)
  have hmod : IsConvexInexactModelOn Q 0 1 1 f f ψ := by
    rw [isConvexInexactOracleOn_iff_isConvexInexactModelOn.symm, isConvexInexactOracleOn_iff]
    refine ⟨hf_conv, le_rfl, zero_lt_one, ⟨zero_le_one, one_lt_two⟩, fun y _ ↦ ⟨?_, ?_⟩⟩ <;>
      intro u _ <;> simp only [g, inner_pt1, f, PiLp.sub_apply, zero_mul, add_zero] <;>
      nlinarith [sq_nonneg ‖u - y‖]
  obtain ⟨x, Lseq, iseq, hx_init, htraj, _⟩ := exists_isAdapGMTraj ⟨xStar, hxStar⟩
    compact_unitIntervalE1 hmod (fun y _ ↦ ((innerSL ℝ (g y)).continuous.comp
      (continuous_id.sub continuous_const)).continuousOn) hx0 (L0 := 100) (by norm_num)
  refine ⟨Q, f, g, ψ, x0, xStar, R, 100, x, Lseq, iseq, ⟨xStar, hxStar⟩, compact_unitIntervalE1,
    convex_unitIntervalE1, hsmooth, hmod, hmin0, hxStar, hx0, hx_init, by positivity,
    half_norm_sub_sq_le_e1 hxStar hx0, by norm_num, htraj, ?_⟩
  have hi := isAdapGMTraj_iff.mp htraj; have hstep0 := adapGMStepOn_iff.mp (hi.2.2.2 0)
  have hi0 : iseq 0 = 0 := by
    by_contra hne; obtain ⟨xCand, hc_mem, _, hnot⟩ := hstep0.2.2.2.2 0 (Nat.pos_of_ne_zero hne)
    exact hnot (adapGMExitCond_of_le hmod hi.2.1 hc_mem (by rw [hi.2.2.1]; norm_num))
  have hL1 : Lseq 1 = 50 := by rw [hstep0.1, hi0, hi.2.2.1]; norm_num
  have hp45_min : IsMinOn (proxModelObj (fun z ↦ ψ z (x 0)) (Lseq 1) (x 0)) Q (pt1 (4 / 5)) :=
    fun u _ ↦ by change proxModelObj _ _ _ (pt1 (4 / 5)) ≤ proxModelObj _ _ _ u; simp only
      [proxModelObj_def, ψ, g, hx_init, hL1, inner_pt1, norm_sq_e1, x0, PiLp.sub_apply, pt1_apply]
                 nlinarith [sq_nonneg (u 0 - 4 / 5)]
  have hx1_eq : x 1 = pt1 (4 / 5) := eq_of_isMinOn_strongConvexOn
    (strongConvexOn_proxModelObj (convexOn_inner_sub convex_unitIntervalE1 _ _)
      (by rw [hL1]; norm_num) (x 0)) (by rw [hL1]; norm_num) hstep0.2.1
    (by simpa only [add_zero] using hstep0.2.2.1) ⟨by norm_num, by norm_num⟩ hp45_min
  have havg : adapGMAvg 1 x Lseq = pt1 (4 / 5) := by
    rw [adapGMAvg_def]; simp [hx1_eq, hL1, smul_smul]
  rw [havg]; simp only [f, xStar, pt1_apply, R, mul_zero, add_zero, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
/-- Counterexample: unregularized $L_{k+1}$-proximal steps under the literal
$\delta \|x_{k+1} - x_k\|^q$ exit slack violate the claimed rate at $N = 100$ ($3 > 2.01$). -/
theorem counterexample_adapGM_literal_lineSearch :
    let V := EuclideanSpace ℝ (Fin 1); ∃ (Q : Set V) (f : V → ℝ) (g : V → V) (ψ : V → V → ℝ)
      (x0 xStar : V) (R : ℝ) (x : ℕ → V) (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ),
      Q.Nonempty ∧ IsCompact Q ∧ Convex ℝ Q ∧ IsSmoothOn Q 1 f g ∧
      IsConvexInexactModelOn Q 10 1 1 f f ψ ∧ IsMinOn f Q xStar ∧ xStar ∈ Q ∧ x0 ∈ Q ∧ x 0 = x0 ∧
      0 < R ∧ (∀ u ∈ Q, ∀ v ∈ Q, 1 / 2 * ‖u - v‖ ^ 2 ≤ R ^ 2) ∧ Lseq 0 ≤ 2 * 1 ∧
      IsAdapGMTraj Q f ψ 10 1 1 x Lseq iseq ∧
      (∀ m ≥ 1, f (adapGMAvg (2 * m) x Lseq) - f xStar = 3) ∧
      2 * 1 * R ^ 2 / (100 : ℝ) +
        2 * (Real.sqrt 2 * R) ^ (1 : ℝ) / (100 : ℝ) ^ ((1 : ℝ) / 2) * 10 <
          f (adapGMAvg 100 x Lseq) - f xStar := by
  classical
  let Q := unitIntervalE1; let f : E1 → ℝ := fun x ↦ 9 * x 0
  let gInexact : E1 → E1 := fun y ↦ pt1 (if y 0 = 0 then -1 else if y 0 = 1 then 19 else 9)
  let ψ : E1 → E1 → ℝ := fun x y ↦ ⟪gInexact y, x - y⟫_ℝ; let xStar : E1 := pt1 0
  let R : ℝ := 1 / Real.sqrt 2; let x : ℕ → E1 := fun k ↦ if k % 2 = 0 then pt1 0 else pt1 1
  let Lseq : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ)); let iseq : ℕ → ℕ := fun _ ↦ 0
  have hxStar : xStar ∈ Q := ⟨le_rfl, zero_le_one⟩; have hp1 : pt1 1 ∈ Q := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hf_conv, hsmooth, hmin0⟩ := linear_smooth_convex_e1 (c := 9) (by norm_num)
  have hmod : IsConvexInexactModelOn Q 10 1 1 f f ψ := by
    rw [isConvexInexactOracleOn_iff_isConvexInexactModelOn.symm, isConvexInexactOracleOn_iff]
    refine ⟨hf_conv, by norm_num, zero_lt_one, ⟨zero_le_one, one_lt_two⟩, fun y _ ↦ ⟨?_, ?_⟩⟩
    · intro u hu; simp only [gInexact, inner_pt1, f, PiLp.sub_apply]
      split_ifs with hy0 hy1 <;> linarith [hu.1, hu.2]
    · intro u hu; simp only [gInexact, inner_pt1, f, PiLp.sub_apply, Real.rpow_one, norm_e1]
      split_ifs with hy0 hy1
      · rw [hy0, sub_zero, abs_of_nonneg hu.1]; nlinarith
      · rw [hy1, abs_of_nonpos (by linarith [hu.2])]; nlinarith
      · nlinarith [abs_nonneg (u 0 - y 0)]
  have htraj : IsAdapGMTraj Q f ψ 10 1 1 x Lseq iseq := by
    rw [isAdapGMTraj_iff]; refine ⟨zero_lt_one, hxStar, by simp [Lseq], fun k ↦
      adapGMStepOn_iff.mpr ?_⟩
    have hLstep : Lseq (k + 1) = (2 : ℝ) ^ ((iseq k : ℤ) - 1) * Lseq k := by
      simp only [Lseq, iseq, Nat.cast_zero]; rw [show (-((k + 1 : ℕ) : ℤ)) = ((0 : ℤ) - 1) +
        (-(k : ℤ)) by omega, zpow_add₀ (by norm_num)]
    have hM_le : Lseq (k + 1) ≤ 1 / 2 := (zpow_le_zpow_right₀ (by norm_num)
      (by omega : (-((k + 1 : ℕ) : ℤ)) ≤ -1)).trans_eq (by norm_num)
    have hM_pos : 0 < Lseq (k + 1) := zpow_pos (by norm_num) _
    refine ⟨hLstep, by dsimp only [x]; split_ifs <;> assumption, fun z hz ↦ ?_, ?_,
      fun j hj ↦ by simp [iseq] at hj⟩
    · change proxModelObj _ _ _ (x (k + 1)) ≤ proxModelObj _ _ _ z
      simp only [proxModelObj_def, add_zero, ψ, gInexact, inner_pt1, norm_sq_e1, PiLp.sub_apply]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · simp only [x, hk0, show (k + 1) % 2 = 1 by omega, ↓reduceIte, one_ne_zero, pt1_apply]
        norm_num; linarith [mul_nonneg (by linarith [hz.2] : 0 ≤ 1 - z 0)
          (by nlinarith [hz.1, hz.2, hM_le, hM_pos] : 0 ≤ 1 - Lseq (k + 1) / 2 * (1 + z 0))]
      · simp only [x, hk1, show (k + 1) % 2 = 0 by omega, ↓reduceIte, one_ne_zero, pt1_apply]
        norm_num; linarith [mul_nonneg hz.1
          (by nlinarith [hz.1, hz.2, hM_le, hM_pos] : 0 ≤ 19 - Lseq (k + 1) / 2 * (2 - z 0))]
    · rw [adapGMExitCond_iff]; simp only [ψ, gInexact, inner_pt1, f, Real.rpow_one, norm_e1]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · simp only [x, hk0, show (k + 1) % 2 = 1 by omega, ↓reduceIte, one_ne_zero,
          PiLp.sub_apply, pt1_apply]; norm_num; linarith
      · simp only [x, hk1, show (k + 1) % 2 = 0 by omega, ↓reduceIte, one_ne_zero,
          PiLp.sub_apply, pt1_apply]; norm_num; linarith
  have hpair_sum (m : ℕ) : (∑ k ∈ Finset.range (2 * m), (Lseq (k + 1))⁻¹ • x (k + 1)) 0 =
      1 / 3 * ∑ k ∈ Finset.range (2 * m), (Lseq (k + 1))⁻¹ :=
    Nat.recOn m (by simp) fun n ih ↦ by
      have hLinv : (Lseq (2 * n + 1 + 1))⁻¹ = 2 * (Lseq (2 * n + 1))⁻¹ := by
        simp only [Lseq, ← zpow_neg]; rw [show -(-((2 * n + 1 + 1 : ℕ) : ℤ)) =
          1 + -(-((2 * n + 1 : ℕ) : ℤ)) by omega, zpow_add₀ (by norm_num), zpow_one]
      simp only [Nat.mul_succ, Finset.sum_range_succ, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, ih, x, show (2 * n + 1) % 2 = 1 by omega,
        show (2 * n + 1 + 1) % 2 = 0 by omega, one_ne_zero, ↓reduceIte, pt1_apply, hLinv]; ring
  have havg_3 : ∀ m ≥ 1, f (adapGMAvg (2 * m) x Lseq) - f xStar = 3 := fun m hm ↦ by
    have hS_pos : 0 < ∑ k ∈ Finset.range (2 * m), (Lseq (k + 1))⁻¹ :=
      Finset.sum_pos (fun _ _ ↦ inv_pos.mpr (zpow_pos (by norm_num) _))
        (Finset.nonempty_range_iff.mpr (by omega))
    simp only [f, adapGMAvg_def, PiLp.smul_apply, smul_eq_mul, xStar, pt1_apply, mul_zero,
      sub_zero, hpair_sum m]; field_simp [hS_pos.ne']; ring
  refine ⟨Q, f, fun _ ↦ pt1 9, ψ, xStar, xStar, R, x, Lseq, iseq, ⟨xStar, hxStar⟩,
    compact_unitIntervalE1, convex_unitIntervalE1, hsmooth, hmod, hmin0, hxStar, hxStar, rfl,
    by positivity, fun _ hu _ hv ↦ half_norm_sub_sq_le_e1 hu hv, by simp [Lseq], htraj,
    havg_3, ?_⟩
  rw [havg_3 50 (by omega), show (100 : ℝ) ^ ((1 : ℝ) / 2) = 10 by
    rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num]
  simp only [R, Real.rpow_one]; rw [div_pow, Real.sq_sqrt (by norm_num),
    mul_one_div_cancel (Real.sqrt_pos.mpr (by norm_num)).ne']; norm_num
/-- Non-degenerate Euclidean witness on $\bar{B}(0, 2) \subseteq \mathbb{R}^2$ ($x_0 \ne 0$,
$\delta = 1/10 > 0$, $q = 1$). -/
theorem exists_adapGM_euclidean_witness (N : ℕ) (hN : 1 ≤ N) :
    let V := EuclideanSpace ℝ (Fin 2); let Q : Set V := Metric.closedBall 0 2
    let f : V → ℝ := fun x ↦ 1 / 2 * ‖x‖ ^ 2; let ψ : V → V → ℝ := fun x y ↦ ⟪y, x - y⟫_ℝ
    let x0 : V := WithLp.toLp 2 ![1, 0]; x0 ≠ 0 ∧ IsConvexInexactModelOn Q (1 / 10) 1 1 f f ψ ∧
      ∃ (x : ℕ → V) (Lseq : ℕ → ℝ) (iseq : ℕ → ℕ),
        x 0 = x0 ∧ IsRegAdapGMTraj Q f ψ (1 / 10) 1 1 (adapGMOptRho 1 1 (1 / 10) N) x Lseq iseq ∧
        f (adapGMAvg N x (fun k ↦ Lseq k + 1 * adapGMOptRho 1 1 (1 / 10) N)) - f 0 ≤
          2 * 1 * (1 : ℝ) ^ 2 / (N : ℝ) +
            2 * (Real.sqrt 2 * 1) ^ (1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 2) * (1 / 10) := by
  intro V Q f ψ x0
  have hx0_ne : x0 ≠ 0 := fun h0 ↦ by have h := congr_arg (fun v ↦ v 0) h0; simp [x0] at h
  have hnorm_x0 : ‖x0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, x0]
  have hx0_mem : x0 ∈ Q := by
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x0]
  have h0_mem : (0 : V) ∈ Q := Metric.mem_closedBall_self (by norm_num)
  have hf_conv : ConvexOn ℝ Q f := ⟨convex_closedBall 0 2, fun u _ v _ a b ha hb _ ↦ by
    simp only [f, smul_eq_mul]; have htri := (norm_add_le (a • u) (b • v)).trans_eq
      (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
    nlinarith [norm_nonneg (a • u + b • v), show 0 ≤ a * b * (‖u‖ - ‖v‖) ^ 2 by positivity]⟩
  have hmod : IsConvexInexactModelOn Q (1 / 10) 1 1 f f ψ := by
    rw [isConvexInexactOracleOn_iff_isConvexInexactModelOn.symm, isConvexInexactOracleOn_iff]
    refine ⟨hf_conv, by norm_num, zero_lt_one, ⟨zero_le_one, one_lt_two⟩, fun y _ ↦ ?_⟩
    have hid (u : V) : f u - (f y + ⟪y, u - y⟫_ℝ) = 1 / 2 * ‖u - y‖ ^ 2 := by
      simp only [f]; have hsq := norm_sub_sq_real u y
      rw [inner_sub_right, real_inner_comm u y, real_inner_self_eq_norm_sq]; linarith
    exact ⟨fun u _ ↦ by rw [hid u]; positivity,
      fun u _ ↦ by rw [hid u, Real.rpow_one]; linarith [norm_nonneg (u - y)]⟩
  have hρ_pos := adapGMOptRho_pos (R := 1) (q := 1) (δ := 1 / 10) zero_lt_one (by norm_num) hN
  obtain ⟨x, Lseq, iseq, hx_init, htraj⟩ := exists_isRegAdapGMTraj ⟨0, h0_mem⟩
    (isCompact_closedBall 0 2) hmod (fun y _ ↦ ((innerSL ℝ y).continuous.comp
      (continuous_id.sub continuous_const)).continuousOn) hx0_mem zero_lt_one hρ_pos.le
  exact ⟨hx0_ne, hmod, x, Lseq, iseq, hx_init, htraj, theo_Adaptive_GM_regularized hmod htraj
    (by norm_num) h0_mem zero_lt_one (by rw [hx_init, zero_sub, norm_neg, hnorm_x0]; norm_num) hN⟩
end CounterexamplesAndWitness
end Papers.arxiv_2405_16140

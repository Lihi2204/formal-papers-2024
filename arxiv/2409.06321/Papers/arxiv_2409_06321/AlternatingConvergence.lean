module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Core-Conditioned
   Regularized Matrix Tri-Factorization for High-Dimensional Structured Systems",
   arXiv:2409.06321, https://arxiv.org/abs/2409.06321. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import Papers.arxiv_2409_06321.BlockUpdatesAndConditioning
public import Papers.arxiv_2409_06321.Defs

import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Convergence of Exact Alternating Minimization for Full-Data Quadratic Tri-Factorization

This module formalizes the exact cyclic block-minimization scheme and full convergence theorem
(Theorem 3) for the unconstrained quadratic regularized matrix tri-factorization objective
`Φ_A(P, D, Q)` of `arXiv:2409.06321`:

1. **Exact alternating minimization scheme**: defines `altSweepStep` and the iterate sequence
   `altSeq`, and proves `altSeq_matches_exact_updates` showing that each block update is the
   unique global minimizer of the corresponding block slice.
2. **Monotonicity, boundedness, and square-summability**: proves blockwise and sweepwise
   monotonicity, the sufficient-decrease inequality with rate `min αP (min αD αQ) / 2`, explicit
   uniform Frobenius norm bounds and `Bornology.IsBounded (Set.range (altSeq ...))`, and
   summability of squared successive differences.
3. **Smoothness, semialgebraic KL property, and global convergence**: proves `C^∞` smoothness and
   the explicit Frobenius-trace Fréchet derivative formula for `quadObjFun`, establishes
   `VariationalAnalysis.IsSubdiffKLFun (quadObjEReal ...)` via a continuous linear coordinate
   equivalence and `MvPolynomial`, proves the H2 gradient relative-error bound, and invokes
   `TauCeti.summable_norm_sub_and_tendsto_of_kl_descent` to deduce cluster-point criticality,
   finite-length summability, and full-sequence convergence to a critical point.

## Main declarations

* `Papers.arxiv_2409_06321.altSweepStep`, `Papers.arxiv_2409_06321.altSeq`,
  `Papers.arxiv_2409_06321.altSeq_matches_exact_updates`.
* `Papers.arxiv_2409_06321.altSeq_block_monotone`,
  `Papers.arxiv_2409_06321.altSeq_objective_succ_le`,
  `Papers.arxiv_2409_06321.altSeq_objective_antitone`,
  `Papers.arxiv_2409_06321.altSeq_sufficient_decrease`,
  `Papers.arxiv_2409_06321.altSeq_norm_sq_sum_le`,
  `Papers.arxiv_2409_06321.altSeq_factor_norm_le`,
  `Papers.arxiv_2409_06321.isBounded_range_altSeq`,
  `Papers.arxiv_2409_06321.summable_altSeq_diff_norm_sq`.
* `Papers.arxiv_2409_06321.quadObjFun`, `Papers.arxiv_2409_06321.quadObjEReal`,
  `Papers.arxiv_2409_06321.contDiff_quadObjFun`,
  `Papers.arxiv_2409_06321.fderiv_quadObjFun_apply`,
  `Papers.arxiv_2409_06321.isSubdiffKLFun_quadObjEReal`,
  `Papers.arxiv_2409_06321.altSeq_relative_error`,
  `Papers.arxiv_2409_06321.alternating_convergence_full_data_quadratic`.

## Source correspondence

Corresponds to `preprint.tex`, Section 3.3:
`\label{eq:P_exact_update}`–`\label{eq:Q_exact_update}` and Theorem 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_06321

open Filter Matrix Set Topology

section ExactAlternatingScheme

/-- One cyclic exact alternating-minimization sweep `(P, D, Q) ↦ (P', D', Q')` for
`quadraticObjective A αP αD αQ`. -/
noncomputable def altSweepStep {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ :=
  let P' := pUpdateMat A αP z.2.1 z.2.2
  let D' := dUpdateMat A αD P' z.2.2
  let Q' := qUpdateMat A αQ P' D'
  (P', D', Q')

/-- Definitional formula for `altSweepStep`. -/
theorem altSweepStep_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    altSweepStep A αP αD αQ z =
      let P' := pUpdateMat A αP z.2.1 z.2.2
      let D' := dUpdateMat A αD P' z.2.2
      let Q' := qUpdateMat A αQ P' D'
      (P', D', Q') := by
  rfl

/-- First block (`P`) coordinate of `altSweepStep`. -/
@[simp]
theorem altSweepStep_fst {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    (altSweepStep A αP αD αQ z).1 = pUpdateMat A αP z.2.1 z.2.2 := by
  rfl

/-- Second block (`D`) coordinate of `altSweepStep`. -/
@[simp]
theorem altSweepStep_snd_fst {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    (altSweepStep A αP αD αQ z).2.1 =
      dUpdateMat A αD (pUpdateMat A αP z.2.1 z.2.2) z.2.2 := by
  rfl

/-- Third block (`Q`) coordinate of `altSweepStep`. -/
@[simp]
theorem altSweepStep_snd_snd {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    (altSweepStep A αP αD αQ z).2.2 =
      qUpdateMat A αQ (pUpdateMat A αP z.2.1 z.2.2)
        (dUpdateMat A αD (pUpdateMat A αP z.2.1 z.2.2) z.2.2) := by
  rfl

/-- Iterate sequence generated by repeating `altSweepStep` from initial triple `z₀`. -/
noncomputable def altSeq {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    ℕ → Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ :=
  fun t ↦ (altSweepStep A αP αD αQ)^[t] z₀

/-- Definitional formula for `altSeq`. -/
theorem altSeq_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    altSeq A αP αD αQ z₀ = fun t ↦ (altSweepStep A αP αD αQ)^[t] z₀ := by
  rfl

/-- Base iterate of `altSeq` at `t = 0`. -/
@[simp]
theorem altSeq_zero {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    altSeq A αP αD αQ z₀ 0 = z₀ := by
  rfl

/-- Recurrence relation for `altSeq` at `t + 1`. -/
@[simp]
theorem altSeq_succ {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (t : ℕ) :
    altSeq A αP αD αQ z₀ (t + 1) =
      altSweepStep A αP αD αQ (altSeq A αP αD αQ z₀ t) := by
  rw [altSeq_def]
  exact Function.iterate_succ_apply' (altSweepStep A αP αD αQ) t z₀

/-- Each iterate of `altSeq` attains the unique exact minimizer of each sequential block
subproblem. -/
theorem altSeq_matches_exact_updates {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (t : ℕ) :
    (IsMinOn (fun P ↦ quadraticObjective A αP αD αQ P
        (altSeq A αP αD αQ z₀ t).2.1 (altSeq A αP αD αQ z₀ t).2.2)
      Set.univ (altSeq A αP αD αQ z₀ (t + 1)).1 ∧
      (∀ P, IsMinOn (fun X ↦ quadraticObjective A αP αD αQ X
          (altSeq A αP αD αQ z₀ t).2.1 (altSeq A αP αD αQ z₀ t).2.2) Set.univ P →
        P = (altSeq A αP αD αQ z₀ (t + 1)).1)) ∧
    (IsMinOn (fun D ↦ quadraticObjective A αP αD αQ
        (altSeq A αP αD αQ z₀ (t + 1)).1 D (altSeq A αP αD αQ z₀ t).2.2)
      Set.univ (altSeq A αP αD αQ z₀ (t + 1)).2.1 ∧
      (∀ D, IsMinOn (fun X ↦ quadraticObjective A αP αD αQ
          (altSeq A αP αD αQ z₀ (t + 1)).1 X (altSeq A αP αD αQ z₀ t).2.2) Set.univ D →
        D = (altSeq A αP αD αQ z₀ (t + 1)).2.1)) ∧
    (IsMinOn (fun Q ↦ quadraticObjective A αP αD αQ
        (altSeq A αP αD αQ z₀ (t + 1)).1 (altSeq A αP αD αQ z₀ (t + 1)).2.1 Q)
      Set.univ (altSeq A αP αD αQ z₀ (t + 1)).2.2 ∧
      (∀ Q, IsMinOn (fun X ↦ quadraticObjective A αP αD αQ
          (altSeq A αP αD αQ z₀ (t + 1)).1 (altSeq A αP αD αQ z₀ (t + 1)).2.1 X)
          Set.univ Q →
        Q = (altSeq A αP αD αQ z₀ (t + 1)).2.2)) := by
  let z := altSeq A αP αD αQ z₀ t
  have hP_uniq := existsUnique_isMin_pBlock A αD αQ hαP z.2.1 z.2.2
  have hD_uniq := existsUnique_isMin_dBlock A αP αQ hαD (pUpdateMat A αP z.2.1 z.2.2) z.2.2
  have hQ_uniq := existsUnique_isMin_qBlock A αP αD hαQ (pUpdateMat A αP z.2.1 z.2.2)
    (dUpdateMat A αD (pUpdateMat A αP z.2.1 z.2.2) z.2.2)
  have hP_min := isMinOn_pUpdateMat A αD αQ hαP z.2.1 z.2.2
  have hD_min := isMinOn_dUpdateMat A αP αQ hαD (pUpdateMat A αP z.2.1 z.2.2) z.2.2
  have hQ_min := isMinOn_qUpdateMat A αP αD hαQ (pUpdateMat A αP z.2.1 z.2.2)
    (dUpdateMat A αD (pUpdateMat A αP z.2.1 z.2.2) z.2.2)
  simp only [altSeq_succ, altSweepStep_fst, altSweepStep_snd_fst, altSweepStep_snd_snd]
  refine ⟨⟨hP_min, fun P hP ↦ hP_uniq.unique hP hP_min⟩,
    ⟨hD_min, fun D hD ↦ hD_uniq.unique hD hD_min⟩,
    ⟨hQ_min, fun Q hQ ↦ hQ_uniq.unique hQ hQ_min⟩⟩

end ExactAlternatingScheme

section FrobeniusConvergence

open scoped Matrix.Norms.Frobenius

/-- The three intermediate block-descent inequalities within one exact alternating sweep. -/
theorem altSeq_block_monotone {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (t : ℕ) :
    quadraticObjective A αP αD αQ (altSeq A αP αD αQ z₀ (t + 1)).1
        (altSeq A αP αD αQ z₀ t).2.1 (altSeq A αP αD αQ z₀ t).2.2 ≤
      quadraticObjective A αP αD αQ (altSeq A αP αD αQ z₀ t).1
        (altSeq A αP αD αQ z₀ t).2.1 (altSeq A αP αD αQ z₀ t).2.2 ∧
    quadraticObjective A αP αD αQ (altSeq A αP αD αQ z₀ (t + 1)).1
        (altSeq A αP αD αQ z₀ (t + 1)).2.1 (altSeq A αP αD αQ z₀ t).2.2 ≤
      quadraticObjective A αP αD αQ (altSeq A αP αD αQ z₀ (t + 1)).1
        (altSeq A αP αD αQ z₀ t).2.1 (altSeq A αP αD αQ z₀ t).2.2 ∧
    quadraticObjective A αP αD αQ (altSeq A αP αD αQ z₀ (t + 1)).1
        (altSeq A αP αD αQ z₀ (t + 1)).2.1 (altSeq A αP αD αQ z₀ (t + 1)).2.2 ≤
      quadraticObjective A αP αD αQ (altSeq A αP αD αQ z₀ (t + 1)).1
        (altSeq A αP αD αQ z₀ (t + 1)).2.1 (altSeq A αP αD αQ z₀ t).2.2 := by
  have h := altSeq_matches_exact_updates A hαP hαD hαQ z₀ t
  exact ⟨h.1.1 (Set.mem_univ _), h.2.1.1 (Set.mem_univ _), h.2.2.1 (Set.mem_univ _)⟩

/-- Theorem 3(a): one-step monotonicity of `quadraticObjective` along `altSeq`. -/
theorem altSeq_objective_succ_le {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (t : ℕ) :
    quadraticObjective A αP αD αQ (altSeq A αP αD αQ z₀ (t + 1)).1
        (altSeq A αP αD αQ z₀ (t + 1)).2.1 (altSeq A αP αD αQ z₀ (t + 1)).2.2 ≤
      quadraticObjective A αP αD αQ (altSeq A αP αD αQ z₀ t).1
        (altSeq A αP αD αQ z₀ t).2.1 (altSeq A αP αD αQ z₀ t).2.2 := by
  obtain ⟨h1, h2, h3⟩ := altSeq_block_monotone A hαP hαD hαQ z₀ t
  exact h3.trans (h2.trans h1)

/-- Theorem 3(a): the objective sequence along `altSeq` is antitone. -/
theorem altSeq_objective_antitone {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    Antitone (fun t ↦ quadraticObjective A αP αD αQ
      (altSeq A αP αD αQ z₀ t).1 (altSeq A αP αD αQ z₀ t).2.1
      (altSeq A αP αD αQ z₀ t).2.2) :=
  antitone_nat_of_succ_le (altSeq_objective_succ_le A hαP hαD hαQ z₀)

/-- Sufficient-decrease inequality for `altSeq` in Frobenius norms with constant
`c = min αP (min αD αQ) / 2`. -/
theorem altSeq_sufficient_decrease {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (t : ℕ) :
    (min αP (min αD αQ) / 2) *
        (‖(altSeq A αP αD αQ z₀ (t + 1)).1 - (altSeq A αP αD αQ z₀ t).1‖ ^ 2 +
          ‖(altSeq A αP αD αQ z₀ (t + 1)).2.1 - (altSeq A αP αD αQ z₀ t).2.1‖ ^ 2 +
          ‖(altSeq A αP αD αQ z₀ (t + 1)).2.2 - (altSeq A αP αD αQ z₀ t).2.2‖ ^ 2) ≤
      quadraticObjective A αP αD αQ (altSeq A αP αD αQ z₀ t).1
          (altSeq A αP αD αQ z₀ t).2.1 (altSeq A αP αD αQ z₀ t).2.2 -
        quadraticObjective A αP αD αQ (altSeq A αP αD αQ z₀ (t + 1)).1
          (altSeq A αP αD αQ z₀ (t + 1)).2.1 (altSeq A αP αD αQ z₀ (t + 1)).2.2 := by
  let z := altSeq A αP αD αQ z₀ t
  let P' := pUpdateMat A αP z.2.1 z.2.2
  let D' := dUpdateMat A αD P' z.2.2
  let Q' := qUpdateMat A αQ P' D'
  have hP := quadraticObjective_sub_pUpdateMat A αD αQ hαP z.1 z.2.1 z.2.2
  have hD := quadraticObjective_sub_dUpdateMat A αP αQ hαD P' z.2.1 z.2.2
  have hQ := quadraticObjective_sub_qUpdateMat A αP αD hαQ P' D' z.2.2
  have hP_ge : (αP / 2) * ‖P' - z.1‖ ^ 2 ≤
      quadraticObjective A αP αD αQ z.1 z.2.1 z.2.2 -
        quadraticObjective A αP αD αQ P' z.2.1 z.2.2 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖(z.1 - P') * (z.2.1 * z.2.2)‖ ^ 2 := by positivity
    have hrev : ‖z.1 - P'‖ = ‖P' - z.1‖ := norm_sub_rev z.1 P'
    dsimp only [P'] at hP hnn hrev ⊢
    rw [hrev] at hP
    linarith [hP, hnn]
  have hD_ge : (αD / 2) * ‖D' - z.2.1‖ ^ 2 ≤
      quadraticObjective A αP αD αQ P' z.2.1 z.2.2 -
        quadraticObjective A αP αD αQ P' D' z.2.2 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖P' * (z.2.1 - D') * z.2.2‖ ^ 2 := by positivity
    have hrev : ‖z.2.1 - D'‖ = ‖D' - z.2.1‖ := norm_sub_rev z.2.1 D'
    dsimp only [D'] at hD hnn hrev ⊢
    rw [hrev] at hD
    linarith [hD, hnn]
  have hQ_ge : (αQ / 2) * ‖Q' - z.2.2‖ ^ 2 ≤
      quadraticObjective A αP αD αQ P' D' z.2.2 -
        quadraticObjective A αP αD αQ P' D' Q' := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖(P' * D') * (z.2.2 - Q')‖ ^ 2 := by positivity
    have hrev : ‖z.2.2 - Q'‖ = ‖Q' - z.2.2‖ := norm_sub_rev z.2.2 Q'
    dsimp only [Q'] at hQ hnn hrev ⊢
    rw [hrev] at hQ
    linarith [hQ, hnn]
  have hcP : min αP (min αD αQ) / 2 ≤ αP / 2 := by
    gcongr; exact min_le_left _ _
  have hcD : min αP (min αD αQ) / 2 ≤ αD / 2 := by
    gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcQ : min αP (min αD αQ) / 2 ≤ αQ / 2 := by
    gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
  have h1 : (min αP (min αD αQ) / 2) * ‖P' - z.1‖ ^ 2 ≤
      (αP / 2) * ‖P' - z.1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcP (sq_nonneg _)
  have h2 : (min αP (min αD αQ) / 2) * ‖D' - z.2.1‖ ^ 2 ≤
      (αD / 2) * ‖D' - z.2.1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcD (sq_nonneg _)
  have h3 : (min αP (min αD αQ) / 2) * ‖Q' - z.2.2‖ ^ 2 ≤
      (αQ / 2) * ‖Q' - z.2.2‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcQ (sq_nonneg _)
  simp only [altSeq_succ, altSweepStep_fst, altSweepStep_snd_fst, altSweepStep_snd_snd]
  change (min αP (min αD αQ) / 2) *
      (‖P' - z.1‖ ^ 2 + ‖D' - z.2.1‖ ^ 2 + ‖Q' - z.2.2‖ ^ 2) ≤
    quadraticObjective A αP αD αQ z.1 z.2.1 z.2.2 -
      quadraticObjective A αP αD αQ P' D' Q'
  linarith

/-- Theorem 3(b) quadratic norm bound: every iterate of `altSeq` lies in the initial sublevel
ball. -/
theorem altSeq_norm_sq_sum_le {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (t : ℕ) :
    (min αP (min αD αQ) / 2) *
        (‖(altSeq A αP αD αQ z₀ t).1‖ ^ 2 + ‖(altSeq A αP αD αQ z₀ t).2.1‖ ^ 2 +
          ‖(altSeq A αP αD αQ z₀ t).2.2‖ ^ 2) ≤
      quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2 := by
  have hanti := altSeq_objective_antitone A hαP hαD hαQ z₀ (Nat.zero_le t)
  dsimp only at hanti
  rw [altSeq_zero] at hanti
  let z := altSeq A αP αD αQ z₀ t
  have hres_nn : 0 ≤ (1 / 2 : ℝ) * ‖A - z.1 * z.2.1 * z.2.2‖ ^ 2 := by positivity
  have hcP : min αP (min αD αQ) / 2 ≤ αP / 2 := by gcongr; exact min_le_left _ _
  have hcD : min αP (min αD αQ) / 2 ≤ αD / 2 := by
    gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcQ : min αP (min αD αQ) / 2 ≤ αQ / 2 := by
    gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
  have h1 : (min αP (min αD αQ) / 2) * ‖z.1‖ ^ 2 ≤ (αP / 2) * ‖z.1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcP (sq_nonneg _)
  have h2 : (min αP (min αD αQ) / 2) * ‖z.2.1‖ ^ 2 ≤ (αD / 2) * ‖z.2.1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcD (sq_nonneg _)
  have h3 : (min αP (min αD αQ) / 2) * ‖z.2.2‖ ^ 2 ≤ (αQ / 2) * ‖z.2.2‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcQ (sq_nonneg _)
  rw [quadraticObjective_def, quadraticReg_def] at hanti
  linarith

/-- Explicit uniform Frobenius norm bound on every factor along `altSeq`. -/
theorem altSeq_factor_norm_le {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ)
    (t : ℕ) :
    let R₀ := Real.sqrt
      (2 * quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2 / min αP (min αD αQ))
    ‖(altSeq A αP αD αQ z₀ t).1‖ ≤ R₀ ∧
      ‖(altSeq A αP αD αQ z₀ t).2.1‖ ≤ R₀ ∧
      ‖(altSeq A αP αD αQ z₀ t).2.2‖ ≤ R₀ := by
  intro R₀
  have hc_pos : 0 < min αP (min αD αQ) := lt_min hαP (lt_min hαD hαQ)
  have hsum := altSeq_norm_sq_sum_le A hαP hαD hαQ z₀ t
  have hP_sq : ‖(altSeq A αP αD αQ z₀ t).1‖ ^ 2 ≤ R₀ ^ 2 := by
    have hnn1 : 0 ≤ (min αP (min αD αQ) / 2) * ‖(altSeq A αP αD αQ z₀ t).2.1‖ ^ 2 := by
      positivity
    have hnn2 : 0 ≤ (min αP (min αD αQ) / 2) * ‖(altSeq A αP αD αQ z₀ t).2.2‖ ^ 2 := by
      positivity
    have hmul : (min αP (min αD αQ) / 2) * ‖(altSeq A αP αD αQ z₀ t).1‖ ^ 2 ≤
        quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2 := by linarith
    have hR0_nn : 0 ≤ 2 * quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2 /
        min αP (min αD αQ) :=
      div_nonneg (mul_nonneg (by norm_num)
        (quadraticObjective_nonneg A hαP.le hαD.le hαQ.le z₀.1 z₀.2.1 z₀.2.2)) hc_pos.le
    rw [Real.sq_sqrt hR0_nn, le_div_iff₀ hc_pos]
    linarith
  have hD_sq : ‖(altSeq A αP αD αQ z₀ t).2.1‖ ^ 2 ≤ R₀ ^ 2 := by
    have hnn1 : 0 ≤ (min αP (min αD αQ) / 2) * ‖(altSeq A αP αD αQ z₀ t).1‖ ^ 2 := by
      positivity
    have hnn2 : 0 ≤ (min αP (min αD αQ) / 2) * ‖(altSeq A αP αD αQ z₀ t).2.2‖ ^ 2 := by
      positivity
    have hmul : (min αP (min αD αQ) / 2) * ‖(altSeq A αP αD αQ z₀ t).2.1‖ ^ 2 ≤
        quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2 := by linarith
    have hR0_nn : 0 ≤ 2 * quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2 /
        min αP (min αD αQ) :=
      div_nonneg (mul_nonneg (by norm_num)
        (quadraticObjective_nonneg A hαP.le hαD.le hαQ.le z₀.1 z₀.2.1 z₀.2.2)) hc_pos.le
    rw [Real.sq_sqrt hR0_nn, le_div_iff₀ hc_pos]
    linarith
  have hQ_sq : ‖(altSeq A αP αD αQ z₀ t).2.2‖ ^ 2 ≤ R₀ ^ 2 := by
    have hnn1 : 0 ≤ (min αP (min αD αQ) / 2) * ‖(altSeq A αP αD αQ z₀ t).1‖ ^ 2 := by
      positivity
    have hnn2 : 0 ≤ (min αP (min αD αQ) / 2) * ‖(altSeq A αP αD αQ z₀ t).2.1‖ ^ 2 := by
      positivity
    have hmul : (min αP (min αD αQ) / 2) * ‖(altSeq A αP αD αQ z₀ t).2.2‖ ^ 2 ≤
        quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2 := by linarith
    have hR0_nn : 0 ≤ 2 * quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2 /
        min αP (min αD αQ) :=
      div_nonneg (mul_nonneg (by norm_num)
        (quadraticObjective_nonneg A hαP.le hαD.le hαQ.le z₀.1 z₀.2.1 z₀.2.2)) hc_pos.le
    rw [Real.sq_sqrt hR0_nn, le_div_iff₀ hc_pos]
    linarith
  have hR0_sqrt_nn : 0 ≤ R₀ := Real.sqrt_nonneg _
  exact ⟨(abs_le_of_sq_le_sq' hP_sq hR0_sqrt_nn).2,
    (abs_le_of_sq_le_sq' hD_sq hR0_sqrt_nn).2,
    (abs_le_of_sq_le_sq' hQ_sq hR0_sqrt_nn).2⟩

/-- Theorem 3(b): boundedness of the iterate sequence `Set.range (altSeq A αP αD αQ z₀)`. -/
theorem isBounded_range_altSeq {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    Bornology.IsBounded (Set.range (altSeq A αP αD αQ z₀)) := by
  let R₀ := Real.sqrt
    (2 * quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2 / min αP (min αD αQ))
  rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix (Fin m) (Fin r) ℝ ×
    Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ)]
  refine ⟨R₀, ?_⟩
  rintro z ⟨t, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨hP, hD, hQ⟩ := altSeq_factor_norm_le A hαP hαD hαQ z₀ t
  simp only [Prod.norm_def]
  exact max_le hP (max_le hD hQ)

/-- Theorem 3(c): summability of squared successive block differences along `altSeq`. -/
theorem summable_altSeq_diff_norm_sq {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    Summable (fun t ↦
      ‖(altSeq A αP αD αQ z₀ (t + 1)).1 - (altSeq A αP αD αQ z₀ t).1‖ ^ 2 +
        ‖(altSeq A αP αD αQ z₀ (t + 1)).2.1 - (altSeq A αP αD αQ z₀ t).2.1‖ ^ 2 +
        ‖(altSeq A αP αD αQ z₀ (t + 1)).2.2 - (altSeq A αP αD αQ z₀ t).2.2‖ ^ 2) := by
  let c : ℝ := min αP (min αD αQ) / 2
  have hc_pos : 0 < c := by positivity
  let d : ℕ → ℝ := fun t ↦
    ‖(altSeq A αP αD αQ z₀ (t + 1)).1 - (altSeq A αP αD αQ z₀ t).1‖ ^ 2 +
      ‖(altSeq A αP αD αQ z₀ (t + 1)).2.1 - (altSeq A αP αD αQ z₀ t).2.1‖ ^ 2 +
      ‖(altSeq A αP αD αQ z₀ (t + 1)).2.2 - (altSeq A αP αD αQ z₀ t).2.2‖ ^ 2
  let e : ℕ → ℝ := fun t ↦ quadraticObjective A αP αD αQ (altSeq A αP αD αQ z₀ t).1
    (altSeq A αP αD αQ z₀ t).2.1 (altSeq A αP αD αQ z₀ t).2.2
  have hsum_cd : Summable (fun t ↦ c * d t) := by
    refine summable_of_sum_range_le (c := e 0) (fun t ↦ by positivity) fun N ↦ ?_
    have htel : ∑ t ∈ Finset.range N, (e t - e (t + 1)) = e 0 - e N := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    have heN_nn : 0 ≤ e N :=
      quadraticObjective_nonneg A hαP.le hαD.le hαQ.le _ _ _
    calc ∑ t ∈ Finset.range N, c * d t
        ≤ ∑ t ∈ Finset.range N, (e t - e (t + 1)) :=
          Finset.sum_le_sum fun t _ ↦ altSeq_sufficient_decrease A hαP hαD hαQ z₀ t
      _ = e 0 - e N := htel
      _ ≤ e 0 := by linarith
  have hmul := hsum_cd.mul_left c⁻¹
  refine hmul.congr fun t ↦ ?_
  dsimp only [d]
  rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]

end FrobeniusConvergence

section SmoothnessKLAndTheorem3

open scoped Matrix.Norms.Frobenius

/-- Uncurried quadratic objective on the product space of factor triples `(P, D, Q)`. -/
noncomputable def quadObjFun {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ)
    (αP αD αQ : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    ℝ :=
  quadraticObjective A αP αD αQ z.1 z.2.1 z.2.2

/-- Definitional formula for `quadObjFun`. -/
theorem quadObjFun_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) (αP αD αQ : ℝ) :
    quadObjFun A r αP αD αQ =
      fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
          Matrix (Fin r) (Fin n) ℝ ↦
        quadraticObjective A αP αD αQ z.1 z.2.1 z.2.2 := by
  rfl

/-- Evaluation formula for `quadObjFun`. -/
@[simp]
theorem quadObjFun_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) (αP αD αQ : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    quadObjFun A r αP αD αQ z = quadraticObjective A αP αD αQ z.1 z.2.1 z.2.2 := by
  rfl

/-- Extended-real lift of `quadObjFun`. -/
noncomputable def quadObjEReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ)
    (αP αD αQ : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    EReal :=
  (quadObjFun A r αP αD αQ z : EReal)

/-- Definitional formula for `quadObjEReal`. -/
theorem quadObjEReal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) (αP αD αQ : ℝ) :
    quadObjEReal A r αP αD αQ =
      fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
          Matrix (Fin r) (Fin n) ℝ ↦
        (quadObjFun A r αP αD αQ z : EReal) := by
  rfl

/-- Evaluation formula for `quadObjEReal`. -/
@[simp]
theorem quadObjEReal_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) (αP αD αQ : ℝ)
    (z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) :
    quadObjEReal A r αP αD αQ z = (quadObjFun A r αP αD αQ z : EReal) := by
  rfl

/-- Continuity of `quadObjFun`. -/
theorem continuous_quadObjFun {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) (αP αD αQ : ℝ) :
    Continuous (quadObjFun A r αP αD αQ) :=
  continuous_quadraticObjective A αP αD αQ

private noncomputable def entryCLM {a b : ℕ} (i : Fin a) (j : Fin b) :
    Matrix (Fin a) (Fin b) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M : Matrix (Fin a) (Fin b) ℝ ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      simpa using Matrix.norm_apply_le_frobenius_norm M i j

/-- `quadObjFun` is `C^∞` on the Frobenius-normed factor product space. -/
theorem contDiff_quadObjFun {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) (αP αD αQ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (quadObjFun A r αP αD αQ) := by
  let πP : (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) →L[ℝ] Matrix (Fin m) (Fin r) ℝ :=
    ContinuousLinearMap.fst ℝ _ _
  let πD : (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let πQ : (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) →L[ℝ] Matrix (Fin r) (Fin n) ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hPij : ∀ i j, ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
          Matrix (Fin r) (Fin n) ℝ ↦ z.1 i j) := fun i j ↦
    ((entryCLM i j).comp πP).contDiff
  have hDij : ∀ i j, ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
          Matrix (Fin r) (Fin n) ℝ ↦ z.2.1 i j) := fun i j ↦
    ((entryCLM i j).comp πD).contDiff
  have hQij : ∀ i j, ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
          Matrix (Fin r) (Fin n) ℝ ↦ z.2.2 i j) := fun i j ↦
    ((entryCLM i j).comp πQ).contDiff
  have hform : quadObjFun A r αP αD αQ =
      fun z : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
          Matrix (Fin r) (Fin n) ℝ ↦
        (1 / 2 : ℝ) *
            (∑ i : Fin m, ∑ j : Fin n,
              (A i j - ∑ k : Fin r, ∑ l : Fin r, z.1 i k * z.2.1 k l * z.2.2 l j) ^ 2) +
          ((αP / 2) * (∑ i : Fin m, ∑ j : Fin r, z.1 i j ^ 2) +
            (αD / 2) * (∑ i : Fin r, ∑ j : Fin r, z.2.1 i j ^ 2) +
            (αQ / 2) * (∑ i : Fin r, ∑ j : Fin n, z.2.2 i j ^ 2)) := by
    ext z
    rw [quadObjFun_apply, quadraticObjective_def, quadraticReg_def,
      frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq,
      frob_norm_sq_eq_sum_sq]
    congr 1
    refine congrArg ((1 / 2 : ℝ) * ·) ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hform]
  refine ContDiff.add
    (ContDiff.mul contDiff_const (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      ContDiff.pow (ContDiff.sub contDiff_const (ContDiff.sum fun k _ ↦
        ContDiff.sum fun l _ ↦ ((hPij i k).mul (hDij k l)).mul (hQij l j))) 2))
    (((ContDiff.mul contDiff_const (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
        ContDiff.pow (hPij i j) 2)).add
      (ContDiff.mul contDiff_const (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
        ContDiff.pow (hDij i j) 2))).add
      (ContDiff.mul contDiff_const (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
        ContDiff.pow (hQij i j) 2)))

private lemma trace_transpose_mul_eq_sum {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) ℝ) :
    (Xᵀ * Y).trace = ∑ p : Fin a × Fin b, X p.1 p.2 * Y p.1 p.2 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma abs_trace_transpose_mul_le {a b : ℕ} (X Δ : Matrix (Fin a) (Fin b) ℝ) :
    |(Xᵀ * Δ).trace| ≤ ‖X‖ * ‖Δ‖ := by
  rw [trace_transpose_mul_eq_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin a × Fin b))
    (fun p ↦ X p.1 p.2) (fun p ↦ Δ p.1 p.2)
  have hX : ∑ p : Fin a × Fin b, X p.1 p.2 ^ 2 = ‖X‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← frob_norm_sq_eq_sum_sq]
  have hΔ : ∑ p : Fin a × Fin b, Δ p.1 p.2 ^ 2 = ‖Δ‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← frob_norm_sq_eq_sum_sq]
  rw [hX, hΔ, ← mul_pow] at hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' hcs (mul_nonneg (norm_nonneg X) (norm_nonneg Δ)))

private noncomputable def quadObjGradCLM {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ) (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) →L[ℝ] ℝ :=
  let gP := P * (D * Q) * (D * Q)ᵀ + αP • P - A * Qᵀ * Dᵀ
  let gD := Pᵀ * P * D * Q * Qᵀ + αD • D - Pᵀ * A * Qᵀ
  let gQ := Dᵀ * Pᵀ * P * D * Q + αQ • Q - Dᵀ * Pᵀ * A
  LinearMap.mkContinuous
    { toFun := fun Δ ↦ (gPᵀ * Δ.1).trace + (gDᵀ * Δ.2.1).trace + (gQᵀ * Δ.2.2).trace
      map_add' := fun Δ₁ Δ₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.trace_add]
        ring
      map_smul' := fun c Δ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.trace_smul,
          RingHom.id_apply, smul_eq_mul]
        ring }
    (‖gP‖ + ‖gD‖ + ‖gQ‖)
    fun Δ ↦ by
      change |(gPᵀ * Δ.1).trace + (gDᵀ * Δ.2.1).trace + (gQᵀ * Δ.2.2).trace| ≤
        (‖gP‖ + ‖gD‖ + ‖gQ‖) * ‖Δ‖
      have h1 : ‖Δ.1‖ ≤ ‖Δ‖ := norm_fst_le Δ
      have h2 : ‖Δ.2.1‖ ≤ ‖Δ‖ := (norm_fst_le Δ.2).trans (norm_snd_le Δ)
      have h3 : ‖Δ.2.2‖ ≤ ‖Δ‖ := (norm_snd_le Δ.2).trans (norm_snd_le Δ)
      calc |(gPᵀ * Δ.1).trace + (gDᵀ * Δ.2.1).trace + (gQᵀ * Δ.2.2).trace|
          ≤ |(gPᵀ * Δ.1).trace| + |(gDᵀ * Δ.2.1).trace| + |(gQᵀ * Δ.2.2).trace| := by
            grw [abs_add_le, abs_add_le]
        _ ≤ ‖gP‖ * ‖Δ.1‖ + ‖gD‖ * ‖Δ.2.1‖ + ‖gQ‖ * ‖Δ.2.2‖ := by
            gcongr
            · exact abs_trace_transpose_mul_le gP Δ.1
            · exact abs_trace_transpose_mul_le gD Δ.2.1
            · exact abs_trace_transpose_mul_le gQ Δ.2.2
        _ ≤ ‖gP‖ * ‖Δ‖ + ‖gD‖ * ‖Δ‖ + ‖gQ‖ * ‖Δ‖ := by gcongr
        _ = (‖gP‖ + ‖gD‖ + ‖gQ‖) * ‖Δ‖ := by ring

private lemma quadObjGradCLM_apply {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ) (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (ΔP : Matrix (Fin m) (Fin r) ℝ)
    (ΔD : Matrix (Fin r) (Fin r) ℝ) (ΔQ : Matrix (Fin r) (Fin n) ℝ) :
    quadObjGradCLM A αP αD αQ P D Q (ΔP, ΔD, ΔQ) =
      ((P * (D * Q) * (D * Q)ᵀ + αP • P - A * Qᵀ * Dᵀ)ᵀ * ΔP).trace +
        ((Pᵀ * P * D * Q * Qᵀ + αD • D - Pᵀ * A * Qᵀ)ᵀ * ΔD).trace +
        ((Dᵀ * Pᵀ * P * D * Q + αQ • Q - Dᵀ * Pᵀ * A)ᵀ * ΔQ).trace :=
  rfl

private lemma hasFDerivAt_quadObjFun {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ) (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    HasFDerivAt (quadObjFun A r αP αD αQ) (quadObjGradCLM A αP αD αQ P D Q) (P, D, Q) := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  let R := A - P * D * Q
  let C₁ := ‖D‖ * ‖Q‖ + ‖P‖ * ‖Q‖ + ‖P‖ * ‖D‖ + (‖Q‖ + ‖D‖ + ‖P‖ + 1)
  let C : ℝ := ‖R‖ * (‖Q‖ + ‖D‖ + ‖P‖ + 1) + (1 / 2 : ℝ) * C₁ ^ 2 +
    (|αP| / 2 + |αD| / 2 + |αQ| / 2)
  have hC_nn : 0 ≤ C := by positivity
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hδ_pos : 0 < min (1 : ℝ) (c / (C + 1)) := lt_min one_pos (div_pos hc (by positivity))
  filter_upwards [Metric.ball_mem_nhds
    (0 : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ)
    hδ_pos] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh1 : ‖h‖ ≤ 1 := hh.le.trans (min_le_left _ _)
  have hhC : ‖h‖ ≤ c / (C + 1) := hh.le.trans (min_le_right _ _)
  have h1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
  have h2 : ‖h.2.1‖ ≤ ‖h‖ := (norm_fst_le h.2).trans (norm_snd_le h)
  have h3 : ‖h.2.2‖ ≤ ‖h‖ := (norm_snd_le h.2).trans (norm_snd_le h)
  let L := h.1 * D * Q + P * h.2.1 * Q + P * D * h.2.2
  let M₂ := h.1 * h.2.1 * Q + h.1 * D * h.2.2 + P * h.2.1 * h.2.2 + h.1 * h.2.1 * h.2.2
  have hprod : (P + h.1) * (D + h.2.1) * (Q + h.2.2) = P * D * Q + (L + M₂) := by
    dsimp only [L, M₂]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hres : A - (P + h.1) * (D + h.2.1) * (Q + h.2.2) = R + (-(L + M₂)) := by
    rw [hprod]
    dsimp only [R]
    abel
  have hfrobR : ‖A - (P + h.1) * (D + h.2.1) * (Q + h.2.2)‖ ^ 2 =
      ‖R‖ ^ 2 - 2 * (Rᵀ * L).trace - 2 * (Rᵀ * M₂).trace + ‖L + M₂‖ ^ 2 := by
    rw [hres, frob_norm_add_sq, norm_neg, Matrix.mul_neg, Matrix.trace_neg,
      Matrix.mul_add, Matrix.trace_add]
    ring
  have hfrobP : ‖P + h.1‖ ^ 2 = ‖P‖ ^ 2 + 2 * (Pᵀ * h.1).trace + ‖h.1‖ ^ 2 :=
    frob_norm_add_sq P h.1
  have hfrobD : ‖D + h.2.1‖ ^ 2 = ‖D‖ ^ 2 + 2 * (Dᵀ * h.2.1).trace + ‖h.2.1‖ ^ 2 :=
    frob_norm_add_sq D h.2.1
  have hfrobQ : ‖Q + h.2.2‖ ^ 2 = ‖Q‖ ^ 2 + 2 * (Qᵀ * h.2.2).trace + ‖h.2.2‖ ^ 2 :=
    frob_norm_add_sq Q h.2.2
  have hsplitL : (Rᵀ * L).trace =
      (Rᵀ * (h.1 * (D * Q))).trace + (Rᵀ * (P * h.2.1 * Q)).trace +
        (Rᵀ * (P * D * h.2.2)).trace := by
    dsimp only [L]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add]
    simp only [Matrix.mul_assoc]
  have htrP : -(Rᵀ * (h.1 * (D * Q))).trace + αP * (Pᵀ * h.1).trace =
      ((P * (D * Q) * (D * Q)ᵀ + αP • P - A * Qᵀ * Dᵀ)ᵀ * h.1).trace := by
    have hcP : (Rᵀ * (h.1 * (D * Q))).trace = ((D * Q) * Rᵀ * h.1).trace := by
      calc (Rᵀ * (h.1 * (D * Q))).trace
          = ((Rᵀ * h.1) * (D * Q)).trace := by simp only [Matrix.mul_assoc]
        _ = ((D * Q) * (Rᵀ * h.1)).trace := Matrix.trace_mul_comm _ _
        _ = ((D * Q) * Rᵀ * h.1).trace := by simp only [Matrix.mul_assoc]
    have hmat : (P * (D * Q) * (D * Q)ᵀ + αP • P - A * Qᵀ * Dᵀ)ᵀ =
        -((D * Q) * Rᵀ) + αP • Pᵀ := by
      dsimp only [R]
      simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [hcP, hmat, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  have htrD : -(Rᵀ * (P * h.2.1 * Q)).trace + αD * (Dᵀ * h.2.1).trace =
      ((Pᵀ * P * D * Q * Qᵀ + αD • D - Pᵀ * A * Qᵀ)ᵀ * h.2.1).trace := by
    have hcD : (Rᵀ * (P * h.2.1 * Q)).trace = (Q * Rᵀ * P * h.2.1).trace := by
      calc (Rᵀ * (P * h.2.1 * Q)).trace
          = ((Rᵀ * P * h.2.1) * Q).trace := by simp only [Matrix.mul_assoc]
        _ = (Q * (Rᵀ * P * h.2.1)).trace := Matrix.trace_mul_comm _ _
        _ = (Q * Rᵀ * P * h.2.1).trace := by simp only [Matrix.mul_assoc]
    have hmat : (Pᵀ * P * D * Q * Qᵀ + αD • D - Pᵀ * A * Qᵀ)ᵀ =
        -(Q * Rᵀ * P) + αD • Dᵀ := by
      dsimp only [R]
      simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc]
      abel
    rw [hcD, hmat, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  have htrQ : -(Rᵀ * (P * D * h.2.2)).trace + αQ * (Qᵀ * h.2.2).trace =
      ((Dᵀ * Pᵀ * P * D * Q + αQ • Q - Dᵀ * Pᵀ * A)ᵀ * h.2.2).trace := by
    have hmat : (Dᵀ * Pᵀ * P * D * Q + αQ • Q - Dᵀ * Pᵀ * A)ᵀ =
        -(Rᵀ * P * D) + αQ • Qᵀ := by
      dsimp only [R]
      simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [show (Rᵀ * (P * D * h.2.2)).trace = ((Rᵀ * P * D) * h.2.2).trace by
      simp only [Matrix.mul_assoc]]
    rw [hmat, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  have hrem_eq : quadObjFun A r αP αD αQ ((P, D, Q) + h) -
      quadObjFun A r αP αD αQ (P, D, Q) - quadObjGradCLM A αP αD αQ P D Q h =
      -(Rᵀ * M₂).trace + (1 / 2 : ℝ) * ‖L + M₂‖ ^ 2 +
        (αP / 2) * ‖h.1‖ ^ 2 + (αD / 2) * ‖h.2.1‖ ^ 2 + (αQ / 2) * ‖h.2.2‖ ^ 2 := by
    have hclm : quadObjGradCLM A αP αD αQ P D Q h =
        ((P * (D * Q) * (D * Q)ᵀ + αP • P - A * Qᵀ * Dᵀ)ᵀ * h.1).trace +
          ((Pᵀ * P * D * Q * Qᵀ + αD • D - Pᵀ * A * Qᵀ)ᵀ * h.2.1).trace +
          ((Dᵀ * Pᵀ * P * D * Q + αQ • Q - Dᵀ * Pᵀ * A)ᵀ * h.2.2).trace := rfl
    simp only [quadObjFun_apply, Prod.fst_add, Prod.snd_add, quadraticObjective_def,
      quadraticReg_def]
    rw [hclm, hfrobR, hfrobP, hfrobD, hfrobQ, hsplitL]
    linarith only [htrP, htrD, htrQ]
  have hM₂ : ‖M₂‖ ≤ (‖Q‖ + ‖D‖ + ‖P‖ + 1) * ‖h‖ ^ 2 := by
    have ha : ‖h.1 * h.2.1 * Q‖ ≤ ‖Q‖ * ‖h‖ ^ 2 := by
      calc ‖h.1 * h.2.1 * Q‖
          ≤ ‖h.1 * h.2.1‖ * ‖Q‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖h.1‖ * ‖h.2.1‖) * ‖Q‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ (‖h‖ * ‖h‖) * ‖Q‖ := by gcongr
        _ = ‖Q‖ * ‖h‖ ^ 2 := by ring
    have hb : ‖h.1 * D * h.2.2‖ ≤ ‖D‖ * ‖h‖ ^ 2 := by
      calc ‖h.1 * D * h.2.2‖
          ≤ ‖h.1 * D‖ * ‖h.2.2‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖h.1‖ * ‖D‖) * ‖h.2.2‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ (‖h‖ * ‖D‖) * ‖h‖ := by gcongr
        _ = ‖D‖ * ‖h‖ ^ 2 := by ring
    have hc_m : ‖P * h.2.1 * h.2.2‖ ≤ ‖P‖ * ‖h‖ ^ 2 := by
      calc ‖P * h.2.1 * h.2.2‖
          ≤ ‖P * h.2.1‖ * ‖h.2.2‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖P‖ * ‖h.2.1‖) * ‖h.2.2‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ (‖P‖ * ‖h‖) * ‖h‖ := by gcongr
        _ = ‖P‖ * ‖h‖ ^ 2 := by ring
    have hd_m : ‖h.1 * h.2.1 * h.2.2‖ ≤ ‖h‖ ^ 2 := by
      calc ‖h.1 * h.2.1 * h.2.2‖
          ≤ ‖h.1 * h.2.1‖ * ‖h.2.2‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖h.1‖ * ‖h.2.1‖) * ‖h.2.2‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ (‖h‖ * ‖h‖) * 1 := by gcongr; exact h3.trans hh1
        _ = ‖h‖ ^ 2 := by ring
    dsimp only [M₂]
    calc ‖h.1 * h.2.1 * Q + h.1 * D * h.2.2 + P * h.2.1 * h.2.2 + h.1 * h.2.1 * h.2.2‖
        ≤ ‖h.1 * h.2.1 * Q + h.1 * D * h.2.2 + P * h.2.1 * h.2.2‖ + ‖h.1 * h.2.1 * h.2.2‖ :=
          norm_add_le _ _
      _ ≤ ‖h.1 * h.2.1 * Q + h.1 * D * h.2.2‖ + ‖P * h.2.1 * h.2.2‖ + ‖h.1 * h.2.1 * h.2.2‖ := by
          grw [norm_add_le]
      _ ≤ ‖h.1 * h.2.1 * Q‖ + ‖h.1 * D * h.2.2‖ + ‖P * h.2.1 * h.2.2‖ +
            ‖h.1 * h.2.1 * h.2.2‖ := by
          grw [norm_add_le]
      _ ≤ ‖Q‖ * ‖h‖ ^ 2 + ‖D‖ * ‖h‖ ^ 2 + ‖P‖ * ‖h‖ ^ 2 + ‖h‖ ^ 2 := by gcongr
      _ = (‖Q‖ + ‖D‖ + ‖P‖ + 1) * ‖h‖ ^ 2 := by ring
  have hL : ‖L‖ ≤ (‖D‖ * ‖Q‖ + ‖P‖ * ‖Q‖ + ‖P‖ * ‖D‖) * ‖h‖ := by
    have ha : ‖h.1 * D * Q‖ ≤ (‖D‖ * ‖Q‖) * ‖h‖ := by
      calc ‖h.1 * D * Q‖
          ≤ ‖h.1 * D‖ * ‖Q‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖h.1‖ * ‖D‖) * ‖Q‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ (‖h‖ * ‖D‖) * ‖Q‖ := by gcongr
        _ = (‖D‖ * ‖Q‖) * ‖h‖ := by ring
    have hb : ‖P * h.2.1 * Q‖ ≤ (‖P‖ * ‖Q‖) * ‖h‖ := by
      calc ‖P * h.2.1 * Q‖
          ≤ ‖P * h.2.1‖ * ‖Q‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖P‖ * ‖h.2.1‖) * ‖Q‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ (‖P‖ * ‖h‖) * ‖Q‖ := by gcongr
        _ = (‖P‖ * ‖Q‖) * ‖h‖ := by ring
    have hc_l : ‖P * D * h.2.2‖ ≤ (‖P‖ * ‖D‖) * ‖h‖ := by
      calc ‖P * D * h.2.2‖
          ≤ ‖P * D‖ * ‖h.2.2‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖P‖ * ‖D‖) * ‖h.2.2‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ (‖P‖ * ‖D‖) * ‖h‖ := by gcongr
    dsimp only [L]
    calc ‖h.1 * D * Q + P * h.2.1 * Q + P * D * h.2.2‖
        ≤ ‖h.1 * D * Q + P * h.2.1 * Q‖ + ‖P * D * h.2.2‖ := norm_add_le _ _
      _ ≤ ‖h.1 * D * Q‖ + ‖P * h.2.1 * Q‖ + ‖P * D * h.2.2‖ := by grw [norm_add_le]
      _ ≤ (‖D‖ * ‖Q‖) * ‖h‖ + (‖P‖ * ‖Q‖) * ‖h‖ + (‖P‖ * ‖D‖) * ‖h‖ := by gcongr
      _ = (‖D‖ * ‖Q‖ + ‖P‖ * ‖Q‖ + ‖P‖ * ‖D‖) * ‖h‖ := by ring
  have hδ_sq : ‖L + M₂‖ ^ 2 ≤ C₁ ^ 2 * ‖h‖ ^ 2 := by
    have hsq_le : ‖h‖ ^ 2 ≤ ‖h‖ := by
      rw [sq]
      exact mul_le_of_le_one_right (norm_nonneg h) hh1
    have hδ : ‖L + M₂‖ ≤ C₁ * ‖h‖ := by
      calc ‖L + M₂‖ ≤ ‖L‖ + ‖M₂‖ := norm_add_le _ _
        _ ≤ (‖D‖ * ‖Q‖ + ‖P‖ * ‖Q‖ + ‖P‖ * ‖D‖) * ‖h‖ +
              (‖Q‖ + ‖D‖ + ‖P‖ + 1) * ‖h‖ ^ 2 := add_le_add hL hM₂
        _ ≤ (‖D‖ * ‖Q‖ + ‖P‖ * ‖Q‖ + ‖P‖ * ‖D‖) * ‖h‖ +
              (‖Q‖ + ‖D‖ + ‖P‖ + 1) * ‖h‖ := by gcongr
        _ = C₁ * ‖h‖ := by dsimp only [C₁]; ring
    calc ‖L + M₂‖ ^ 2 ≤ (C₁ * ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδ 2
      _ = C₁ ^ 2 * ‖h‖ ^ 2 := by ring
  have hrem_norm :
      ‖quadObjFun A r αP αD αQ ((P, D, Q) + h) - quadObjFun A r αP αD αQ (P, D, Q) -
          quadObjGradCLM A αP αD αQ P D Q h‖ ≤ C * ‖h‖ ^ 2 := by
    rw [hrem_eq, Real.norm_eq_abs]
    have ht1 : |-(Rᵀ * M₂).trace| ≤ ‖R‖ * ((‖Q‖ + ‖D‖ + ‖P‖ + 1) * ‖h‖ ^ 2) := by
      rw [abs_neg]
      exact (abs_trace_transpose_mul_le R M₂).trans
        (mul_le_mul_of_nonneg_left hM₂ (norm_nonneg _))
    have ht2 : |(1 / 2 : ℝ) * ‖L + M₂‖ ^ 2| ≤ (1 / 2 : ℝ) * C₁ ^ 2 * ‖h‖ ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      calc (1 / 2 : ℝ) * ‖L + M₂‖ ^ 2
          ≤ (1 / 2 : ℝ) * (C₁ ^ 2 * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hδ_sq (by positivity)
        _ = (1 / 2 : ℝ) * C₁ ^ 2 * ‖h‖ ^ 2 := by ring
    have htP : |(αP / 2) * ‖h.1‖ ^ 2| ≤ (|αP| / 2) * ‖h‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖h.1‖), abs_div, show |(2 : ℝ)| = 2 by norm_num]
      gcongr
    have htD : |(αD / 2) * ‖h.2.1‖ ^ 2| ≤ (|αD| / 2) * ‖h‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖h.2.1‖), abs_div, show |(2 : ℝ)| = 2 by norm_num]
      gcongr
    have htQ : |(αQ / 2) * ‖h.2.2‖ ^ 2| ≤ (|αQ| / 2) * ‖h‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖h.2.2‖), abs_div, show |(2 : ℝ)| = 2 by norm_num]
      gcongr
    calc |-(Rᵀ * M₂).trace + (1 / 2 : ℝ) * ‖L + M₂‖ ^ 2 +
            (αP / 2) * ‖h.1‖ ^ 2 + (αD / 2) * ‖h.2.1‖ ^ 2 + (αQ / 2) * ‖h.2.2‖ ^ 2|
        ≤ |-(Rᵀ * M₂).trace| + |(1 / 2 : ℝ) * ‖L + M₂‖ ^ 2| +
            |(αP / 2) * ‖h.1‖ ^ 2| + |(αD / 2) * ‖h.2.1‖ ^ 2| + |(αQ / 2) * ‖h.2.2‖ ^ 2| := by
          grw [abs_add_le, abs_add_le, abs_add_le, abs_add_le]
      _ ≤ ‖R‖ * ((‖Q‖ + ‖D‖ + ‖P‖ + 1) * ‖h‖ ^ 2) + (1 / 2 : ℝ) * C₁ ^ 2 * ‖h‖ ^ 2 +
            (|αP| / 2) * ‖h‖ ^ 2 + (|αD| / 2) * ‖h‖ ^ 2 + (|αQ| / 2) * ‖h‖ ^ 2 := by
          gcongr
      _ = C * ‖h‖ ^ 2 := by dsimp only [C]; ring
  calc ‖quadObjFun A r αP αD αQ ((P, D, Q) + h) - quadObjFun A r αP αD αQ (P, D, Q) -
          quadObjGradCLM A αP αD αQ P D Q h‖
      ≤ C * ‖h‖ ^ 2 := hrem_norm
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ (C * (c / (C + 1))) * ‖h‖ := by gcongr
    _ ≤ c * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hC1 : 0 < C + 1 := by positivity
        rw [← mul_div_assoc, div_le_iff₀ hC1]
        calc C * c ≤ (C + 1) * c := by gcongr; linarith only []
          _ = c * (C + 1) := by ring

/-- Explicit Frobenius-trace formula for the Fréchet derivative of `quadObjFun`. -/
theorem fderiv_quadObjFun_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ)
    (αP αD αQ : ℝ) (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (ΔP : Matrix (Fin m) (Fin r) ℝ)
    (ΔD : Matrix (Fin r) (Fin r) ℝ) (ΔQ : Matrix (Fin r) (Fin n) ℝ) :
    fderiv ℝ (quadObjFun A r αP αD αQ) (P, D, Q) (ΔP, ΔD, ΔQ) =
      ((P * (D * Q) * (D * Q)ᵀ + αP • P - A * Qᵀ * Dᵀ)ᵀ * ΔP).trace +
        ((Pᵀ * P * D * Q * Qᵀ + αD • D - Pᵀ * A * Qᵀ)ᵀ * ΔD).trace +
        ((Dᵀ * Pᵀ * P * D * Q + αQ • Q - Dᵀ * Pᵀ * A)ᵀ * ΔQ).trace :=
  DFunLike.congr_fun (hasFDerivAt_quadObjFun A αP αD αQ P D Q).fderiv (ΔP, ΔD, ΔQ)

private def idxEquiv (m r n : ℕ) :
    ((Fin m × Fin r) ⊕ (Fin r × Fin r)) ⊕ (Fin r × Fin n) ≃
      Fin (m * r + r * r + r * n) :=
  (((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv).sumCongr
    finProdFinEquiv).trans finSumFinEquiv

private def coordEquiv (m r n : ℕ) :
    (Fin (m * r + r * r + r * n) → ℝ) ≃L[ℝ]
      (Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ × Matrix (Fin r) (Fin n) ℝ) where
  toFun x :=
    (Matrix.of fun i j ↦ x (idxEquiv m r n (Sum.inl (Sum.inl (i, j)))),
     Matrix.of fun i j ↦ x (idxEquiv m r n (Sum.inl (Sum.inr (i, j)))),
     Matrix.of fun i j ↦ x (idxEquiv m r n (Sum.inr (i, j))))
  invFun z k :=
    Sum.elim
      (Sum.elim (fun p ↦ z.1 p.1 p.2) (fun p ↦ z.2.1 p.1 p.2))
      (fun p ↦ z.2.2 p.1 p.2)
      ((idxEquiv m r n).symm k)
  left_inv x := by
    ext k
    rcases hk : (idxEquiv m r n).symm k with (⟨i, j⟩ | ⟨i, j⟩) | ⟨i, j⟩
    · have h : k = idxEquiv m r n (Sum.inl (Sum.inl (i, j))) := by
        simpa [hk] using ((idxEquiv m r n).apply_symm_apply k).symm
      subst h
      simp [hk]
    · have h : k = idxEquiv m r n (Sum.inl (Sum.inr (i, j))) := by
        simpa [hk] using ((idxEquiv m r n).apply_symm_apply k).symm
      subst h
      simp [hk]
    · have h : k = idxEquiv m r n (Sum.inr (i, j)) := by
        simpa [hk] using ((idxEquiv m r n).apply_symm_apply k).symm
      subst h
      simp [hk]
  right_inv z := by
    rcases z with ⟨P, D, Q⟩
    ext i j <;> simp
  map_add' x y := by
    ext i j <;> rfl
  map_smul' c x := by
    ext i j <;> rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_) <;>
    · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      exact continuous_apply _
  continuous_invFun := by
    refine continuous_pi fun k ↦ ?_
    rcases (idxEquiv m r n).symm k with (⟨i, j⟩ | ⟨i, j⟩) | ⟨i, j⟩
    · exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    · exact (continuous_apply j).comp
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    · exact (continuous_apply j).comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))

private noncomputable def quadObjPoly {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ : ℝ) : MvPolynomial (Fin (m * r + r * r + r * n)) ℝ :=
  let idxP : Fin m → Fin r → Fin (m * r + r * r + r * n) :=
    fun i j ↦ idxEquiv m r n (Sum.inl (Sum.inl (i, j)))
  let idxD : Fin r → Fin r → Fin (m * r + r * r + r * n) :=
    fun i j ↦ idxEquiv m r n (Sum.inl (Sum.inr (i, j)))
  let idxQ : Fin r → Fin n → Fin (m * r + r * r + r * n) :=
    fun i j ↦ idxEquiv m r n (Sum.inr (i, j))
  let pdq : Fin m → Fin n → MvPolynomial (Fin (m * r + r * r + r * n)) ℝ :=
    fun i j ↦ ∑ k : Fin r, ∑ l : Fin r,
      MvPolynomial.X (idxP i k) * MvPolynomial.X (idxD k l) * MvPolynomial.X (idxQ l j)
  MvPolynomial.C (1 / 2 : ℝ) *
      (∑ i : Fin m, ∑ j : Fin n, (MvPolynomial.C (A i j) - pdq i j) ^ 2) +
    MvPolynomial.C (αP / 2) *
      (∑ i : Fin m, ∑ j : Fin r, MvPolynomial.X (idxP i j) ^ 2) +
    MvPolynomial.C (αD / 2) *
      (∑ i : Fin r, ∑ j : Fin r, MvPolynomial.X (idxD i j) ^ 2) +
    MvPolynomial.C (αQ / 2) *
      (∑ i : Fin r, ∑ j : Fin n, MvPolynomial.X (idxQ i j) ^ 2)

private lemma eval_quadObjPoly {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP αD αQ : ℝ)
    (x : Fin (m * r + r * r + r * n) → ℝ) :
    MvPolynomial.eval x (quadObjPoly A αP αD αQ) =
      quadObjFun A r αP αD αQ (coordEquiv m r n x) := by
  let z := coordEquiv m r n x
  have hmul : ∀ (i : Fin m) (j : Fin n),
      (z.1 * z.2.1 * z.2.2) i j =
        ∑ k : Fin r, ∑ l : Fin r,
          x (idxEquiv m r n (Sum.inl (Sum.inl (i, k)))) *
            x (idxEquiv m r n (Sum.inl (Sum.inr (k, l)))) *
            x (idxEquiv m r n (Sum.inr (l, j))) := fun i j ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ rfl
  rw [quadObjFun_apply, quadraticObjective_def, quadraticReg_def,
    frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq, frob_norm_sq_eq_sum_sq,
    frob_norm_sq_eq_sum_sq]
  dsimp only [quadObjPoly]
  simp only [map_add, map_mul, map_sum, map_pow, map_sub, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.sub_apply, add_assoc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hmul i j]

/-- `quadObjEReal` is a subdifferential Kurdyka–Łojasiewicz functional because it is a
polynomial in the matrix entries after linear coordinate identification. -/
theorem isSubdiffKLFun_quadObjEReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ)
    (αP αD αQ : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun (quadObjEReal A r αP αD αQ) := by
  refine VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp
    (coordEquiv m r n) ?_
  convert VariationalAnalysis.isSemialgebraicEReal_mvPolynomial (quadObjPoly A αP αD αQ) using 1
  ext x
  simp [quadObjEReal_apply, eval_quadObjPoly]
  rfl

/-- Theorem 3 relative-error estimate (H2): the operator norm of the Fréchet gradient of
`quadObjFun` at `altSeq ... (t + 1)` is bounded by a uniform multiple of
`‖altSeq ... (t + 1) - altSeq ... t‖`. -/
theorem altSeq_relative_error {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    ∃ b > (0 : ℝ), ∀ t : ℕ,
      (fderiv ℝ (quadObjFun A r αP αD αQ) (altSeq A αP αD αQ z₀ (t + 1))).opNorm ≤
        b * ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖ := by
  let R₀ := Real.sqrt
    (2 * quadraticObjective A αP αD αQ z₀.1 z₀.2.1 z₀.2.2 / min αP (min αD αQ))
  have hR0_nn : 0 ≤ R₀ := Real.sqrt_nonneg _
  let b : ℝ := 6 * R₀ ^ 4 + 3 * R₀ * ‖A‖ + 1
  have hb_pos : 0 < b := by positivity
  refine ⟨b, hb_pos, fun t ↦ ?_⟩
  let z := altSeq A αP αD αQ z₀ t
  let P := z.1
  let D := z.2.1
  let Q := z.2.2
  let P' := (altSeq A αP αD αQ z₀ (t + 1)).1
  let D' := (altSeq A αP αD αQ z₀ (t + 1)).2.1
  let Q' := (altSeq A αP αD αQ z₀ (t + 1)).2.2
  have hP'_eq : P' = pUpdateMat A αP D Q := by simp [P', z, D, Q]
  have hD'_eq : D' = dUpdateMat A αD P' Q := by simp [D', P', z, Q]
  have hQ'_eq : Q' = qUpdateMat A αQ P' D' := by simp [Q', P', D']
  obtain ⟨hPn, hDn, hQn⟩ := altSeq_factor_norm_le A hαP hαD hαQ z₀ t
  obtain ⟨hP'n, hD'n, hQ'n⟩ := altSeq_factor_norm_le A hαP hαD hαQ z₀ (t + 1)
  let gP := P' * (D' * Q') * (D' * Q')ᵀ + αP • P' - A * Q'ᵀ * D'ᵀ
  let gD := P'ᵀ * P' * D' * Q' * Q'ᵀ + αD • D' - P'ᵀ * A * Q'ᵀ
  let gQ := D'ᵀ * P'ᵀ * P' * D' * Q' + αQ • Q' - D'ᵀ * P'ᵀ * A
  have hgQ_zero : gQ = 0 := by
    have hq := qUpdateNormalMat_mul_qUpdateMat A αQ P' D' hαQ
    rw [← hQ'_eq, qUpdateNormalMat_def, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hq
    dsimp only [gQ]
    have hsub := sub_eq_zero.mpr hq
    simpa only [Matrix.mul_assoc] using hsub
  have hgD_eq : gD =
      P'ᵀ * P' * D' * ((Q' - Q) * Q'ᵀ + Q * (Q' - Q)ᵀ) - P'ᵀ * A * (Q' - Q)ᵀ := by
    have hd := sylvesterCoreOp_dUpdateMat A αD P' Q hαD
    rw [← hD'_eq, sylvesterCoreOp_apply] at hd
    have hqq : Q' * Q'ᵀ - Q * Qᵀ = (Q' - Q) * Q'ᵀ + Q * (Q' - Q)ᵀ := by
      rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
      abel
    have heq0 : P'ᵀ * P' * D' * (Q * Qᵀ) + αD • D' - P'ᵀ * A * Qᵀ = 0 := by
      rw [sub_eq_zero]
      simpa only [Matrix.mul_assoc] using hd
    calc gD = (P'ᵀ * P' * D' * (Q' * Q'ᵀ) + αD • D' - P'ᵀ * A * Q'ᵀ) -
            (P'ᵀ * P' * D' * (Q * Qᵀ) + αD • D' - P'ᵀ * A * Qᵀ) := by
          rw [heq0, sub_zero]
          dsimp only [gD]
          simp only [Matrix.mul_assoc]
      _ = P'ᵀ * P' * D' * (Q' * Q'ᵀ - Q * Qᵀ) - P'ᵀ * A * (Q' - Q)ᵀ := by
          rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.mul_sub]
          abel
      _ = P'ᵀ * P' * D' * ((Q' - Q) * Q'ᵀ + Q * (Q' - Q)ᵀ) - P'ᵀ * A * (Q' - Q)ᵀ := by
          rw [hqq]
  have hgP_eq : gP =
      P' * (((D' - D) * Q' + D * (Q' - Q)) * (D' * Q')ᵀ +
          (D * Q) * ((D' - D) * Q' + D * (Q' - Q))ᵀ) -
        A * ((D' - D) * Q' + D * (Q' - Q))ᵀ := by
    have hp := pUpdateMat_mul_pUpdateNormalMat A αP D Q hαP
    rw [← hP'_eq, pUpdateNormalMat_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] at hp
    let U' := D' * Q'
    let U := D * Q
    have heq0_U : P' * U * Uᵀ + αP • P' - A * Uᵀ = 0 := by
      rw [sub_eq_zero]
      dsimp only [U]
      simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hp
    have hU_diff : U' - U = (D' - D) * Q' + D * (Q' - Q) := by
      dsimp only [U', U]
      rw [Matrix.sub_mul, Matrix.mul_sub]
      abel
    have hUU : U' * U'ᵀ - U * Uᵀ = (U' - U) * U'ᵀ + U * (U' - U)ᵀ := by
      rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]
      abel
    have hP_sub : gP = P' * (U' * U'ᵀ - U * Uᵀ) - A * (U' - U)ᵀ := by
      calc gP = (P' * U' * U'ᵀ + αP • P' - A * U'ᵀ) -
              (P' * U * Uᵀ + αP • P' - A * Uᵀ) := by
            rw [heq0_U, sub_zero]
            dsimp only [gP, U']
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = P' * (U' * U'ᵀ - U * Uᵀ) - A * (U' - U)ᵀ := by
            rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.mul_sub]
            simp only [Matrix.mul_assoc]
            abel
    rw [hP_sub, hUU, hU_diff]
  have hgD_norm : ‖gD‖ ≤ (2 * R₀ ^ 4 + R₀ * ‖A‖) * ‖Q' - Q‖ := by
    have hqq_norm : ‖(Q' - Q) * Q'ᵀ + Q * (Q' - Q)ᵀ‖ ≤ (2 * R₀) * ‖Q' - Q‖ := by
      calc ‖(Q' - Q) * Q'ᵀ + Q * (Q' - Q)ᵀ‖
          ≤ ‖(Q' - Q) * Q'ᵀ‖ + ‖Q * (Q' - Q)ᵀ‖ := norm_add_le _ _
        _ ≤ ‖Q' - Q‖ * ‖Q'ᵀ‖ + ‖Q‖ * ‖(Q' - Q)ᵀ‖ :=
            add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
        _ = ‖Q' - Q‖ * ‖Q'‖ + ‖Q‖ * ‖Q' - Q‖ := by
            rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]
        _ ≤ ‖Q' - Q‖ * R₀ + R₀ * ‖Q' - Q‖ := by gcongr
        _ = (2 * R₀) * ‖Q' - Q‖ := by ring
    have hterm1 : ‖P'ᵀ * P' * D' * ((Q' - Q) * Q'ᵀ + Q * (Q' - Q)ᵀ)‖ ≤
        R₀ ^ 3 * ((2 * R₀) * ‖Q' - Q‖) := by
      calc ‖P'ᵀ * P' * D' * ((Q' - Q) * Q'ᵀ + Q * (Q' - Q)ᵀ)‖
          ≤ ‖P'ᵀ * P' * D'‖ * ‖(Q' - Q) * Q'ᵀ + Q * (Q' - Q)ᵀ‖ :=
            Matrix.frobenius_norm_mul _ _
        _ ≤ (‖P'ᵀ * P'‖ * ‖D'‖) * ‖(Q' - Q) * Q'ᵀ + Q * (Q' - Q)ᵀ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ ((‖P'ᵀ‖ * ‖P'‖) * ‖D'‖) * ‖(Q' - Q) * Q'ᵀ + Q * (Q' - Q)ᵀ‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
              (norm_nonneg _)
        _ = (‖P'‖ * ‖P'‖ * ‖D'‖) * ‖(Q' - Q) * Q'ᵀ + Q * (Q' - Q)ᵀ‖ := by
            rw [Matrix.frobenius_norm_transpose]
        _ ≤ (R₀ * R₀ * R₀) * ((2 * R₀) * ‖Q' - Q‖) := by gcongr
        _ = R₀ ^ 3 * ((2 * R₀) * ‖Q' - Q‖) := by ring
    have hterm2 : ‖P'ᵀ * A * (Q' - Q)ᵀ‖ ≤ (R₀ * ‖A‖) * ‖Q' - Q‖ := by
      calc ‖P'ᵀ * A * (Q' - Q)ᵀ‖
          ≤ ‖P'ᵀ * A‖ * ‖(Q' - Q)ᵀ‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖P'ᵀ‖ * ‖A‖) * ‖(Q' - Q)ᵀ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ = (‖P'‖ * ‖A‖) * ‖Q' - Q‖ := by
            rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]
        _ ≤ (R₀ * ‖A‖) * ‖Q' - Q‖ := by gcongr
    rw [hgD_eq]
    calc ‖P'ᵀ * P' * D' * ((Q' - Q) * Q'ᵀ + Q * (Q' - Q)ᵀ) - P'ᵀ * A * (Q' - Q)ᵀ‖
        ≤ ‖P'ᵀ * P' * D' * ((Q' - Q) * Q'ᵀ + Q * (Q' - Q)ᵀ)‖ + ‖P'ᵀ * A * (Q' - Q)ᵀ‖ :=
          norm_sub_le _ _
      _ ≤ R₀ ^ 3 * ((2 * R₀) * ‖Q' - Q‖) + (R₀ * ‖A‖) * ‖Q' - Q‖ := add_le_add hterm1 hterm2
      _ = (2 * R₀ ^ 4 + R₀ * ‖A‖) * ‖Q' - Q‖ := by ring
  have hgP_norm : ‖gP‖ ≤ (2 * R₀ ^ 4 + R₀ * ‖A‖) * (‖D' - D‖ + ‖Q' - Q‖) := by
    let δU := (D' - D) * Q' + D * (Q' - Q)
    have hδU_norm : ‖δU‖ ≤ R₀ * (‖D' - D‖ + ‖Q' - Q‖) := by
      calc ‖δU‖ ≤ ‖(D' - D) * Q'‖ + ‖D * (Q' - Q)‖ := norm_add_le _ _
        _ ≤ ‖D' - D‖ * ‖Q'‖ + ‖D‖ * ‖Q' - Q‖ :=
            add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
        _ ≤ ‖D' - D‖ * R₀ + R₀ * ‖Q' - Q‖ := by gcongr
        _ = R₀ * (‖D' - D‖ + ‖Q' - Q‖) := by ring
    have hU' : ‖D' * Q'‖ ≤ R₀ ^ 2 := by
      calc ‖D' * Q'‖ ≤ ‖D'‖ * ‖Q'‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ R₀ * R₀ := by gcongr
        _ = R₀ ^ 2 := (sq R₀).symm
    have hU : ‖D * Q‖ ≤ R₀ ^ 2 := by
      calc ‖D * Q‖ ≤ ‖D‖ * ‖Q‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ R₀ * R₀ := by gcongr
        _ = R₀ ^ 2 := (sq R₀).symm
    have hUU_norm : ‖δU * (D' * Q')ᵀ + D * Q * δUᵀ‖ ≤ (2 * R₀ ^ 2) * ‖δU‖ := by
      calc ‖δU * (D' * Q')ᵀ + D * Q * δUᵀ‖
          ≤ ‖δU * (D' * Q')ᵀ‖ + ‖D * Q * δUᵀ‖ := norm_add_le _ _
        _ ≤ ‖δU‖ * ‖(D' * Q')ᵀ‖ + ‖D * Q‖ * ‖δUᵀ‖ :=
            add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
        _ = ‖δU‖ * ‖D' * Q'‖ + ‖D * Q‖ * ‖δU‖ := by
            rw [Matrix.frobenius_norm_transpose, Matrix.frobenius_norm_transpose]
        _ ≤ ‖δU‖ * R₀ ^ 2 + R₀ ^ 2 * ‖δU‖ := by gcongr
        _ = (2 * R₀ ^ 2) * ‖δU‖ := by ring
    have hterm1 : ‖P' * (δU * (D' * Q')ᵀ + D * Q * δUᵀ)‖ ≤
        (2 * R₀ ^ 4) * (‖D' - D‖ + ‖Q' - Q‖) := by
      calc ‖P' * (δU * (D' * Q')ᵀ + D * Q * δUᵀ)‖
          ≤ ‖P'‖ * ‖δU * (D' * Q')ᵀ + D * Q * δUᵀ‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ R₀ * ((2 * R₀ ^ 2) * (R₀ * (‖D' - D‖ + ‖Q' - Q‖))) := by
            gcongr
            exact hUU_norm.trans (mul_le_mul_of_nonneg_left hδU_norm (by positivity))
        _ = (2 * R₀ ^ 4) * (‖D' - D‖ + ‖Q' - Q‖) := by ring
    have hterm2 : ‖A * δUᵀ‖ ≤ (R₀ * ‖A‖) * (‖D' - D‖ + ‖Q' - Q‖) := by
      calc ‖A * δUᵀ‖ ≤ ‖A‖ * ‖δUᵀ‖ := Matrix.frobenius_norm_mul _ _
        _ = ‖A‖ * ‖δU‖ := by rw [Matrix.frobenius_norm_transpose]
        _ ≤ ‖A‖ * (R₀ * (‖D' - D‖ + ‖Q' - Q‖)) := by gcongr
        _ = (R₀ * ‖A‖) * (‖D' - D‖ + ‖Q' - Q‖) := by ring
    rw [hgP_eq]
    calc ‖P' * (δU * (D' * Q')ᵀ + D * Q * δUᵀ) - A * δUᵀ‖
        ≤ ‖P' * (δU * (D' * Q')ᵀ + D * Q * δUᵀ)‖ + ‖A * δUᵀ‖ := norm_sub_le _ _
      _ ≤ (2 * R₀ ^ 4) * (‖D' - D‖ + ‖Q' - Q‖) + (R₀ * ‖A‖) * (‖D' - D‖ + ‖Q' - Q‖) :=
          add_le_add hterm1 hterm2
      _ = (2 * R₀ ^ 4 + R₀ * ‖A‖) * (‖D' - D‖ + ‖Q' - Q‖) := by ring
  refine (fderiv ℝ (quadObjFun A r αP αD αQ) (altSeq A αP αD αQ z₀ (t + 1))).opNorm_le_bound
    (by positivity) fun Δ ↦ ?_
  rcases Δ with ⟨ΔP, ΔD, ΔQ⟩
  have hval : fderiv ℝ (quadObjFun A r αP αD αQ) (altSeq A αP αD αQ z₀ (t + 1)) (ΔP, ΔD, ΔQ) =
      (gPᵀ * ΔP).trace + (gDᵀ * ΔD).trace + (gQᵀ * ΔQ).trace := by
    change fderiv ℝ (quadObjFun A r αP αD αQ) (P', D', Q') (ΔP, ΔD, ΔQ) = _
    exact fderiv_quadObjFun_apply A r αP αD αQ P' D' Q' ΔP ΔD ΔQ
  have hΔP : ‖ΔP‖ ≤ ‖(ΔP, ΔD, ΔQ)‖ := norm_fst_le (ΔP, ΔD, ΔQ)
  have hΔD : ‖ΔD‖ ≤ ‖(ΔP, ΔD, ΔQ)‖ := (norm_fst_le (ΔD, ΔQ)).trans (norm_snd_le (ΔP, ΔD, ΔQ))
  have hΔQ : ‖ΔQ‖ ≤ ‖(ΔP, ΔD, ΔQ)‖ := (norm_snd_le (ΔD, ΔQ)).trans (norm_snd_le (ΔP, ΔD, ΔQ))
  have hD_step : ‖D' - D‖ ≤ ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖ :=
    (norm_fst_le (altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t).2).trans
      (norm_snd_le (altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t))
  have hQ_step : ‖Q' - Q‖ ≤ ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖ :=
    (norm_snd_le (altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t).2).trans
      (norm_snd_le (altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t))
  rw [Real.norm_eq_abs]
  calc |fderiv ℝ (quadObjFun A r αP αD αQ) (altSeq A αP αD αQ z₀ (t + 1)) (ΔP, ΔD, ΔQ)|
      = |(gPᵀ * ΔP).trace + (gDᵀ * ΔD).trace + (gQᵀ * ΔQ).trace| := congrArg abs hval
    _ ≤ |(gPᵀ * ΔP).trace| + |(gDᵀ * ΔD).trace| + |(gQᵀ * ΔQ).trace| := by
        grw [abs_add_le, abs_add_le]
    _ ≤ ‖gP‖ * ‖ΔP‖ + ‖gD‖ * ‖ΔD‖ + ‖gQ‖ * ‖ΔQ‖ := by
        gcongr
        · exact abs_trace_transpose_mul_le gP ΔP
        · exact abs_trace_transpose_mul_le gD ΔD
        · exact abs_trace_transpose_mul_le gQ ΔQ
    _ = ‖gP‖ * ‖ΔP‖ + ‖gD‖ * ‖ΔD‖ := by rw [hgQ_zero, norm_zero, zero_mul, add_zero]
    _ ≤ ‖gP‖ * ‖(ΔP, ΔD, ΔQ)‖ + ‖gD‖ * ‖(ΔP, ΔD, ΔQ)‖ := by gcongr
    _ = (‖gP‖ + ‖gD‖) * ‖(ΔP, ΔD, ΔQ)‖ := by ring
    _ ≤ (b * ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖) *
          ‖(ΔP, ΔD, ΔQ)‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hsum_le : ‖gP‖ + ‖gD‖ ≤
            (2 * R₀ ^ 4 + R₀ * ‖A‖) * (‖D' - D‖ + ‖Q' - Q‖) +
              (2 * R₀ ^ 4 + R₀ * ‖A‖) * ‖Q' - Q‖ :=
          add_le_add hgP_norm hgD_norm
        have hstep_le : (2 * R₀ ^ 4 + R₀ * ‖A‖) * (‖D' - D‖ + ‖Q' - Q‖) +
            (2 * R₀ ^ 4 + R₀ * ‖A‖) * ‖Q' - Q‖ ≤
            b * ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖ := by
          have h1 : ‖D' - D‖ + ‖Q' - Q‖ ≤
              2 * ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖ := by
            linarith
          have h2 : (2 * R₀ ^ 4 + R₀ * ‖A‖) *
                (2 * ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖) +
              (2 * R₀ ^ 4 + R₀ * ‖A‖) *
                ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖ =
              (6 * R₀ ^ 4 + 3 * R₀ * ‖A‖) *
                ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖ := by
            ring
          have hc_nn : 0 ≤ 2 * R₀ ^ 4 + R₀ * ‖A‖ := by positivity
          calc (2 * R₀ ^ 4 + R₀ * ‖A‖) * (‖D' - D‖ + ‖Q' - Q‖) +
                (2 * R₀ ^ 4 + R₀ * ‖A‖) * ‖Q' - Q‖
              ≤ (2 * R₀ ^ 4 + R₀ * ‖A‖) *
                  (2 * ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖) +
                (2 * R₀ ^ 4 + R₀ * ‖A‖) *
                  ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖ := by gcongr
            _ = (6 * R₀ ^ 4 + 3 * R₀ * ‖A‖) *
                  ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖ := h2
            _ ≤ b * ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖ := by
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                dsimp only [b]
                linarith only []
        exact hsum_le.trans hstep_le

/-- **Theorem 3 (Descent and critical-point convergence for the full-data quadratic case)**:
for any `A : Matrix (Fin m) (Fin n) ℝ`, `αP, αD, αQ > 0`, and initial triple `z₀`:
(a) the objective values `quadObjFun A αP αD αQ (altSeq A αP αD αQ z₀ t)` are nonincreasing;
(b) the iterate sequence `altSeq A αP αD αQ z₀` is bounded;
(c) the squared successive block differences are summable;
(d) every cluster point in `TauCeti.omegaLimitSet (altSeq A αP αD αQ z₀)` is a critical point;
(e) the step norms `‖z^{t+1} - z^t‖` are summable (finite length), and the whole sequence
converges to a critical point `z_star` of `quadObjFun A αP αD αQ`. -/
theorem alternating_convergence_full_data_quadratic {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    (∀ t : ℕ, quadObjFun A r αP αD αQ (altSeq A αP αD αQ z₀ (t + 1)) ≤
        quadObjFun A r αP αD αQ (altSeq A αP αD αQ z₀ t)) ∧
      Bornology.IsBounded (Set.range (altSeq A αP αD αQ z₀)) ∧
      Summable (fun t ↦
        ‖(altSeq A αP αD αQ z₀ (t + 1)).1 - (altSeq A αP αD αQ z₀ t).1‖ ^ 2 +
          ‖(altSeq A αP αD αQ z₀ (t + 1)).2.1 - (altSeq A αP αD αQ z₀ t).2.1‖ ^ 2 +
          ‖(altSeq A αP αD αQ z₀ (t + 1)).2.2 - (altSeq A αP αD αQ z₀ t).2.2‖ ^ 2) ∧
      (∀ x ∈ PaperLib.Optimization.omegaLimitSet (altSeq A αP αD αQ z₀),
        fderiv ℝ (quadObjFun A r αP αD αQ) x = 0) ∧
      (Summable (fun t ↦ ‖altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t‖) ∧
        ∃ z_star, Tendsto (altSeq A αP αD αQ z₀) atTop (𝓝 z_star) ∧
          fderiv ℝ (quadObjFun A r αP αD αQ) z_star = 0) := by
  let φ := fun y ↦ (quadObjFun A r αP αD αQ y : EReal)
  let z := altSeq A αP αD αQ z₀
  have hc1 : ∀ x, ContDiffAt ℝ 1 (quadObjFun A r αP αD αQ) x := fun x ↦
    (contDiff_quadObjFun A r αP αD αQ).contDiffAt.of_le (by norm_cast)
  have hsubdiff_eq (x) :=
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt (hc1 x)
  have hH1 : ∃ a > (0 : ℝ), ∀ t : ℕ,
      φ (z (t + 1)) + ((a * ‖z (t + 1) - z t‖ ^ 2 : ℝ) : EReal) ≤ φ (z t) := by
    refine ⟨min αP (min αD αQ) / 2, by positivity, fun t ↦ ?_⟩
    rw [show φ (z (t + 1)) = (quadObjFun A r αP αD αQ (z (t + 1)) : EReal) from rfl,
      show φ (z t) = (quadObjFun A r αP αD αQ (z t) : EReal) from rfl,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hnorm_sq : ‖z (t + 1) - z t‖ ^ 2 ≤
        ‖(z (t + 1)).1 - (z t).1‖ ^ 2 + ‖(z (t + 1)).2.1 - (z t).2.1‖ ^ 2 +
          ‖(z (t + 1)).2.2 - (z t).2.2‖ ^ 2 := by
      have hmax : ‖z (t + 1) - z t‖ = max ‖(z (t + 1)).1 - (z t).1‖
          (max ‖(z (t + 1)).2.1 - (z t).2.1‖ ‖(z (t + 1)).2.2 - (z t).2.2‖) := by
        simp [Prod.norm_def]
      have h1 : ‖(z (t + 1)).1 - (z t).1‖ ^ 2 ≤
          ‖(z (t + 1)).1 - (z t).1‖ ^ 2 + ‖(z (t + 1)).2.1 - (z t).2.1‖ ^ 2 +
            ‖(z (t + 1)).2.2 - (z t).2.2‖ ^ 2 := by
        linarith [sq_nonneg ‖(z (t + 1)).2.1 - (z t).2.1‖,
          sq_nonneg ‖(z (t + 1)).2.2 - (z t).2.2‖]
      have h2 : ‖(z (t + 1)).2.1 - (z t).2.1‖ ^ 2 ≤
          ‖(z (t + 1)).1 - (z t).1‖ ^ 2 + ‖(z (t + 1)).2.1 - (z t).2.1‖ ^ 2 +
            ‖(z (t + 1)).2.2 - (z t).2.2‖ ^ 2 := by
        linarith [sq_nonneg ‖(z (t + 1)).1 - (z t).1‖,
          sq_nonneg ‖(z (t + 1)).2.2 - (z t).2.2‖]
      have h3 : ‖(z (t + 1)).2.2 - (z t).2.2‖ ^ 2 ≤
          ‖(z (t + 1)).1 - (z t).1‖ ^ 2 + ‖(z (t + 1)).2.1 - (z t).2.1‖ ^ 2 +
            ‖(z (t + 1)).2.2 - (z t).2.2‖ ^ 2 := by
        linarith [sq_nonneg ‖(z (t + 1)).1 - (z t).1‖,
          sq_nonneg ‖(z (t + 1)).2.1 - (z t).2.1‖]
      rcases max_cases ‖(z (t + 1)).1 - (z t).1‖
          (max ‖(z (t + 1)).2.1 - (z t).2.1‖ ‖(z (t + 1)).2.2 - (z t).2.2‖) with
          ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hmax, hm]; exact h1
      · rcases max_cases ‖(z (t + 1)).2.1 - (z t).2.1‖
            ‖(z (t + 1)).2.2 - (z t).2.2‖ with ⟨hm2, _⟩ | ⟨hm2, _⟩
        · rw [hmax, hm, hm2]; exact h2
        · rw [hmax, hm, hm2]; exact h3
    have hdec := altSeq_sufficient_decrease A hαP hαD hαQ z₀ t
    have hc_nn : 0 ≤ min αP (min αD αQ) / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hnorm_sq hc_nn
    simp only [z, quadObjFun_apply]
    linarith [hdec, hmul]
  have hH2 : ∃ b > (0 : ℝ), ∀ t : ℕ,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (t + 1)), ‖w‖ ≤ b * ‖z (t + 1) - z t‖ := by
    obtain ⟨b, hb_pos, hb_le⟩ := altSeq_relative_error A hαP hαD hαQ z₀
    refine ⟨b, hb_pos, fun t ↦ ⟨fderiv ℝ (quadObjFun A r αP αD αQ) (z (t + 1)), ?_, ?_⟩⟩
    · rw [hsubdiff_eq]
      exact Set.mem_singleton _
    · exact hb_le t
  have hH3 : ∀ (x : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) (σ : ℕ → ℕ),
      StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
        φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal) := by
    intro x σ _ hlim
    refine ⟨EReal.coe_ne_top _, ?_⟩
    simp only [φ, EReal.toReal_coe]
    exact ((continuous_quadObjFun A r αP αD αQ).continuousAt (x := x)).tendsto.comp hlim
  obtain ⟨hΩ_crit, -, hsumm, z_star, hz_lim, hz_crit⟩ :=
    PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent
      (fun _ ↦ EReal.coe_ne_bot _)
      (isSubdiffKLFun_quadObjEReal A r αP αD αQ)
      (isBounded_range_altSeq A hαP hαD hαQ z₀)
      (fun _ ↦ EReal.coe_ne_top _)
      hH1 hH2 hH3
  have hΩ_fderiv : ∀ x ∈ PaperLib.Optimization.omegaLimitSet z,
      fderiv ℝ (quadObjFun A r αP αD αQ) x = 0 := by
    intro x hx
    have hx0 := hΩ_crit x hx
    rw [hsubdiff_eq] at hx0
    exact (Set.mem_singleton_iff.mp hx0).symm
  have hz_fderiv : fderiv ℝ (quadObjFun A r αP αD αQ) z_star = 0 := by
    rw [hsubdiff_eq] at hz_crit
    exact (Set.mem_singleton_iff.mp hz_crit).symm
  exact ⟨altSeq_objective_succ_le A hαP hαD hαQ z₀,
    isBounded_range_altSeq A hαP hαD hαQ z₀,
    summable_altSeq_diff_norm_sq A hαP hαD hαQ z₀,
    hΩ_fderiv, hsumm, z_star, hz_lim, hz_fderiv⟩

/-- Componentwise summability of successive Frobenius step differences (`‖P^{t+1} - P^t‖_F`,
`‖D^{t+1} - D^t‖_F`, `‖Q^{t+1} - Q^t‖_F`) along `altSeq`. -/
theorem summable_altSeq_factor_diff_norms {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP αD αQ : ℝ} (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    (z₀ : Matrix (Fin m) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ ×
      Matrix (Fin r) (Fin n) ℝ) :
    Summable (fun t ↦ ‖(altSeq A αP αD αQ z₀ (t + 1)).1 - (altSeq A αP αD αQ z₀ t).1‖) ∧
      Summable (fun t ↦
        ‖(altSeq A αP αD αQ z₀ (t + 1)).2.1 - (altSeq A αP αD αQ z₀ t).2.1‖) ∧
      Summable (fun t ↦
        ‖(altSeq A αP αD αQ z₀ (t + 1)).2.2 - (altSeq A αP αD αQ z₀ t).2.2‖) := by
  have hsumm := (alternating_convergence_full_data_quadratic A hαP hαD hαQ z₀).2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · exact hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_fst_le (altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t))
  · exact hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun t ↦ (norm_fst_le _).trans
        (norm_snd_le (altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t)))
  · exact hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun t ↦ (norm_snd_le _).trans
        (norm_snd_le (altSeq A αP αD αQ z₀ (t + 1) - altSeq A αP αD αQ z₀ t)))

end SmoothnessKLAndTheorem3

end Papers.arxiv_2409_06321

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingrong Wei, Long Chen, "Accelerated
   Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
   Generalization", arXiv:2406.09772 (v2), https://arxiv.org/abs/2406.09772v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09772.BregmanLemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Non-Strongly Convex AOR-HB Method (`AOR-HB-0`) and HNAG Convergence Analysis

Formalization of the non-strongly convex (`μ = 0`) Accelerated Over-Relaxation Heavy-Ball method
(`AOR-HB-0`) and its convergence rate from Jingrong Wei and Long Chen, *Accelerated
Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
Generalization* (`arXiv:2406.09772`, staged revision `arXiv:2406.09772v2`, Section 1 and
Appendix D).

## Main declarations

* `Papers.arxiv_2406_09772.nonStrongAlpha`, `nonStrongGamma`, `nonStrongBeta`,
  `nonStrongGammaTilde`: dynamic step-size and rescaling parameter sequences for `AOR-HB-0` and
  the Hessian-driven Nesterov accelerated gradient (HNAG) reformulation, together with positivity,
  cancellation, discrete decay, and telescoping product identities.
* `Papers.arxiv_2406_09772.IsAORHB0TwoVarStep`, `IsAORHB0RecurrenceStep`,
  `aorhb0CompanionY`, `aorhb0TwoVarSeq`, `aorhb0RecurrenceSeq`, `IsHNAGStep`: the coupled
  two-variable `AOR-HB-0` discretization, the three-term `AOR-HB-0` recurrence, the HNAG scheme,
  and exact bidirectional equivalences between them.
* `Papers.arxiv_2406_09772.hnagLyapunov`, `hnagFlowField`, `hnagLyapunovGrad`,
  `hasFDerivAt_hnagLyapunov`, `hnagFlow_strong_lyapunov`, `hnagFlow_lyapunov_decay`:
  the HNAG Lyapunov functional, continuous-time differential inclusion vector field, strong Lyapunov
  inequality, and `O(exp (-t))` continuous-time decay.
* `Papers.arxiv_2406_09772.hnag_one_step_lyapunov_diff_le`, `hnag_one_step_descent`,
  `hnag_convergence_rate`, `aorhb0_twoVar_convergence_rate`,
  `aorhb0_recurrence_convergence_rate`, `aorhb0_recurrence_convergence_rate_of_grad_eq_zero`:
  one-step Lyapunov descent and global `O(1 / k ^ 2)` objective suboptimality convergence rates
  under standard Lean axioms.
* `Papers.arxiv_2406_09772.exists_nontrivial_hnagFlow_witness`,
  `Papers.arxiv_2406_09772.exists_nontrivial_aorhb0_convergence_witness`: non-vacuity
  witnesses on any nontrivial real inner product space.

## Source correspondence

From `AOR-HB-ICLR.tex` (`arXiv:2406.09772`, `arXiv:2406.09772v2`,
Section 1 and Appendix D):

* Section 1 & Appendix D.1 (`eq:AOR-HB-0`, `eq:xyk`): `nonStrongAlpha`, `nonStrongGamma`,
  `IsAORHB0TwoVarStep`, `IsAORHB0RecurrenceStep`, `isAORHB0TwoVarStep_forall_iff_recurrence`.
* Appendix D.2 (`eq:vy`, `eq:xvksimplify`, `eq:gamma update`, `eq: ineq HNAG`): `nonStrongBeta`,
  `nonStrongGammaTilde`, `nonStrongGammaTilde_sub_div_alpha_le`, `IsHNAGStep`,
  `isAORHB0TwoVarStep_iff_isHNAGStep`, `hnagFlowField`.
* Appendix D.3 (Strong Lyapunov property and discrete convergence theorem): `hnagLyapunov`,
  `hnagFlow_strong_lyapunov`, `hnagFlow_lyapunov_decay`, `hnag_one_step_descent`,
  `hnag_convergence_rate`, `aorhb0_twoVar_convergence_rate`, `aorhb0_recurrence_convergence_rate`.

## Formalization notes

At `k = 0`, the ratio `(k + 1) / k` in the formula for `nonStrongGammaTilde` has a zero denominator
(`k = 0`), so all statements involving `nonStrongGammaTilde L k` require `1 ≤ k` (or index from
`k + 1`), matching the paper's `k ≥ 1` domain for the HNAG system.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2406_09772

/-! ### Dynamic parameter sequences and algebraic bounds -/

section Parameters

/-- Dynamic step-size sequence `α_k = 2 / (k + 1)` for non-strongly convex `AOR-HB-0`. -/
def nonStrongAlpha (k : ℕ) : ℝ :=
  2 / ((k : ℝ) + 1)

/-- Defining formula for `nonStrongAlpha`. -/
theorem nonStrongAlpha_def (k : ℕ) :
    nonStrongAlpha k = 2 / ((k : ℝ) + 1) :=
  rfl

/-- At `k = 0`, `nonStrongAlpha 0 = 2`. -/
@[simp, grind =]
theorem nonStrongAlpha_zero : nonStrongAlpha 0 = 2 := by
  simp [nonStrongAlpha_def]

/-- At `k = 1`, `nonStrongAlpha 1 = 1`. -/
@[simp, grind =]
theorem nonStrongAlpha_one : nonStrongAlpha 1 = 1 := by
  norm_num [nonStrongAlpha_def]

/-- Positivity of `nonStrongAlpha k` for every `k : ℕ`. -/
theorem nonStrongAlpha_pos (k : ℕ) : 0 < nonStrongAlpha k := by
  rw [nonStrongAlpha_def]
  positivity

/-- `nonStrongAlpha k` is nonzero for every `k : ℕ`. -/
theorem nonStrongAlpha_ne_zero (k : ℕ) : nonStrongAlpha k ≠ 0 :=
  (nonStrongAlpha_pos k).ne'

/-- Upper bound `nonStrongAlpha k ≤ 1` for `k ≥ 1`. -/
theorem nonStrongAlpha_le_one {k : ℕ} (hk : 1 ≤ k) : nonStrongAlpha k ≤ 1 := by
  rw [nonStrongAlpha_def, div_le_one (by positivity)]
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-- Reciprocal formula `(nonStrongAlpha k)⁻¹ = (k + 1) / 2`. -/
theorem inv_nonStrongAlpha (k : ℕ) : (nonStrongAlpha k)⁻¹ = ((k : ℝ) + 1) / 2 := by
  rw [nonStrongAlpha_def, inv_div]

/-- Shifted factor `1 + nonStrongAlpha k = (k + 3) / (k + 1)`. -/
theorem one_add_nonStrongAlpha (k : ℕ) :
    1 + nonStrongAlpha k = ((k : ℝ) + 3) / ((k : ℝ) + 1) := by
  rw [nonStrongAlpha_def]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Positivity of `1 + nonStrongAlpha k`. -/
theorem one_add_nonStrongAlpha_pos (k : ℕ) : 0 < 1 + nonStrongAlpha k := by
  linarith [nonStrongAlpha_pos k]

/-- Contraction factor formula `1 / (1 + nonStrongAlpha k) = (k + 1) / (k + 3)`. -/
theorem one_div_one_add_nonStrongAlpha (k : ℕ) :
    1 / (1 + nonStrongAlpha k) = ((k : ℝ) + 1) / ((k : ℝ) + 3) := by
  rw [one_add_nonStrongAlpha, one_div_div]

/-- Time-rescaling sequence `γ_k = α_k ^ 2 * L` for `AOR-HB-0`. -/
def nonStrongGamma (L : ℝ) (k : ℕ) : ℝ :=
  (nonStrongAlpha k) ^ 2 * L

/-- Defining formula for `nonStrongGamma`. -/
theorem nonStrongGamma_def (L : ℝ) (k : ℕ) :
    nonStrongGamma L k = (nonStrongAlpha k) ^ 2 * L :=
  rfl

/-- Explicit rational formula `nonStrongGamma L k = 4 * L / (k + 1) ^ 2`. -/
theorem nonStrongGamma_eq (L : ℝ) (k : ℕ) :
    nonStrongGamma L k = 4 * L / ((k : ℝ) + 1) ^ 2 := by
  rw [nonStrongGamma_def, nonStrongAlpha_def]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Positivity of `nonStrongGamma L k` for `0 < L`. -/
theorem nonStrongGamma_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < nonStrongGamma L k := by
  rw [nonStrongGamma_def]
  exact mul_pos (sq_pos_of_pos (nonStrongAlpha_pos k)) hL

/-- Nonvanishing of `nonStrongGamma L k` for `L ≠ 0`. -/
theorem nonStrongGamma_ne_zero {L : ℝ} (hL : L ≠ 0) (k : ℕ) : nonStrongGamma L k ≠ 0 := by
  rw [nonStrongGamma_def]
  exact mul_ne_zero (pow_ne_zero 2 (nonStrongAlpha_ne_zero k)) hL

/-- Auxiliary sequence `β_k = 1 / (α_k * L)` linking `AOR-HB-0` and HNAG iterates. -/
def nonStrongBeta (L : ℝ) (k : ℕ) : ℝ :=
  1 / (nonStrongAlpha k * L)

/-- Defining formula for `nonStrongBeta`. -/
theorem nonStrongBeta_def (L : ℝ) (k : ℕ) :
    nonStrongBeta L k = 1 / (nonStrongAlpha k * L) :=
  rfl

/-- Explicit formula `nonStrongBeta L k = (k + 1) / (2 * L)`. -/
theorem nonStrongBeta_eq (L : ℝ) (k : ℕ) :
    nonStrongBeta L k = ((k : ℝ) + 1) / (2 * L) := by
  rw [nonStrongBeta_def, nonStrongAlpha_def]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  by_cases hL : L = 0
  · subst hL
    simp
  · field_simp

/-- Positivity of `nonStrongBeta L k` for `0 < L`. -/
theorem nonStrongBeta_pos {L : ℝ} (hL : 0 < L) (k : ℕ) : 0 < nonStrongBeta L k := by
  rw [nonStrongBeta_def]
  exact one_div_pos.mpr (mul_pos (nonStrongAlpha_pos k) hL)

/-- Ratio formula `nonStrongBeta L k = α_k / γ_k` (valid for all `L : ℝ`, including `L = 0` via
totalized division). -/
theorem nonStrongBeta_eq_alpha_div_gamma (L : ℝ) (k : ℕ) :
    nonStrongBeta L k = nonStrongAlpha k / nonStrongGamma L k := by
  rw [nonStrongBeta_def, nonStrongGamma_def]
  have hα : nonStrongAlpha k ≠ 0 := nonStrongAlpha_ne_zero k
  by_cases hL : L = 0
  · subst hL
    simp
  · field_simp

/-- Fundamental step-size balance `α_k * β_k = 1 / L` for `L ≠ 0`. -/
theorem nonStrongAlpha_mul_nonStrongBeta {L : ℝ} (hL : L ≠ 0) (k : ℕ) :
    nonStrongAlpha k * nonStrongBeta L k = 1 / L := by
  rw [nonStrongBeta_def]
  have hα : nonStrongAlpha k ≠ 0 := nonStrongAlpha_ne_zero k
  field_simp

/-- Modified HNAG time-rescaling sequence `γ̃_k = ((k + 1) / k) * α_k ^ 2 * L` (intended for
`k ≥ 1`; at `k = 0`, real division by zero totalizes to `0`). -/
def nonStrongGammaTilde (L : ℝ) (k : ℕ) : ℝ :=
  (((k : ℝ) + 1) / (k : ℝ)) * (nonStrongAlpha k) ^ 2 * L

/-- Defining formula for `nonStrongGammaTilde`. -/
theorem nonStrongGammaTilde_def (L : ℝ) (k : ℕ) :
    nonStrongGammaTilde L k = (((k : ℝ) + 1) / (k : ℝ)) * (nonStrongAlpha k) ^ 2 * L :=
  rfl

/-- At `k = 1`, `nonStrongGammaTilde L 1 = 2 * L`. -/
@[simp, grind =]
theorem nonStrongGammaTilde_one (L : ℝ) : nonStrongGammaTilde L 1 = 2 * L := by
  norm_num [nonStrongGammaTilde_def, nonStrongAlpha_def]

/-- Simplified rational formula `nonStrongGammaTilde L k = 4 * L / (k * (k + 1))` for `k ≥ 1`. -/
theorem nonStrongGammaTilde_eq_div {L : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    nonStrongGammaTilde L k = 4 * L / ((k : ℝ) * ((k : ℝ) + 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [nonStrongGammaTilde_def, nonStrongAlpha_def]
  field_simp
  ring

/-- Expression `nonStrongGammaTilde L k = ((k + 1) / k) * nonStrongGamma L k`. -/
theorem nonStrongGammaTilde_eq_mul_gamma (L : ℝ) (k : ℕ) :
    nonStrongGammaTilde L k = (((k : ℝ) + 1) / (k : ℝ)) * nonStrongGamma L k := by
  rw [nonStrongGammaTilde_def, nonStrongGamma_def, mul_assoc]

/-- Over-relaxation factor representation
`nonStrongGammaTilde L k = (2 - α_k / α_{k+1})⁻¹ * nonStrongGamma L k` for `k ≥ 1`. -/
theorem nonStrongGammaTilde_eq_factor_mul_gamma (L : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    nonStrongGammaTilde L k =
      (2 - nonStrongAlpha k / nonStrongAlpha (k + 1))⁻¹ * nonStrongGamma L k := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [nonStrongGammaTilde_eq_mul_gamma, nonStrongAlpha_def, nonStrongAlpha_def]
  push_cast
  have hfac : (2 : ℝ) - 2 / ((k : ℝ) + 1) / (2 / ((k : ℝ) + 1 + 1)) =
      (k : ℝ) / ((k : ℝ) + 1) := by
    field_simp
    ring
  rw [hfac, inv_div]

/-- Reciprocal formula `(nonStrongGammaTilde L k)⁻¹ = (2 / γ_k - β_{k+1} / α_k)` for `k ≥ 1`
and `L ≠ 0`. -/
theorem inv_nonStrongGammaTilde_eq {L : ℝ} (hL : L ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (nonStrongGammaTilde L k)⁻¹ =
      2 / nonStrongGamma L k - nonStrongBeta L (k + 1) / nonStrongAlpha k := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [nonStrongGammaTilde_eq_div hk, inv_div, nonStrongGamma_eq, nonStrongBeta_eq,
    nonStrongAlpha_def]
  push_cast
  field_simp
  ring

/-- Positivity of `nonStrongGammaTilde L k` for `0 < L` and `k ≥ 1`. -/
theorem nonStrongGammaTilde_pos {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    0 < nonStrongGammaTilde L k := by
  rw [nonStrongGammaTilde_eq_div hk]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  positivity

/-- Nonvanishing of `nonStrongGammaTilde L k` for `L ≠ 0` and `k ≥ 1`. -/
theorem nonStrongGammaTilde_ne_zero {L : ℝ} (hL : L ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    nonStrongGammaTilde L k ≠ 0 := by
  rw [nonStrongGammaTilde_eq_div hk]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero (by norm_num) hL) (mul_ne_zero hk0 hk1)

/-- Exact excess `nonStrongGammaTilde L k - nonStrongGamma L k = α_k ^ 2 * L / k` for `k ≥ 1`. -/
theorem nonStrongGammaTilde_sub_nonStrongGamma (L : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    nonStrongGammaTilde L k - nonStrongGamma L k = (nonStrongAlpha k) ^ 2 * L / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [nonStrongGammaTilde_def, nonStrongGamma_def]
  field_simp
  ring

/-- Strict inequality `nonStrongGamma L k < nonStrongGammaTilde L k` for `0 < L` and `k ≥ 1`. -/
theorem nonStrongGamma_lt_nonStrongGammaTilde {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 1 ≤ k) :
    nonStrongGamma L k < nonStrongGammaTilde L k := by
  have hex : 0 < (nonStrongAlpha k) ^ 2 * L / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact div_pos (mul_pos (sq_pos_of_pos (nonStrongAlpha_pos k)) hL) hk_pos
  linarith [nonStrongGammaTilde_sub_nonStrongGamma L hk]

/-- Discrete rescaling decay `γ̃_{k+1} ≤ (1 / (1 + α_k)) * γ̃_k` for `0 ≤ L` and `k ≥ 1`. -/
theorem nonStrongGammaTilde_succ_le {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : 1 ≤ k) :
    nonStrongGammaTilde L (k + 1) ≤
      (1 / (1 + nonStrongAlpha k)) * nonStrongGammaTilde L k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  rw [nonStrongGammaTilde_eq_div (Nat.le_add_left 1 k), nonStrongGammaTilde_eq_div hk,
    one_div_one_add_nonStrongAlpha]
  push_cast
  have hdiff : ((k : ℝ) + 1) / ((k : ℝ) + 3) * (4 * L / ((k : ℝ) * ((k : ℝ) + 1))) -
      4 * L / (((k : ℝ) + 1) * ((k : ℝ) + 1 + 1)) =
      8 * L / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
    field_simp
    ring
  have hnn : 0 ≤ 8 * L / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
    positivity
  linarith

/-- Discrete derivative inequality `(γ̃_{k+1} - γ̃_k) / α_k ≤ -γ̃_{k+1}` for `0 ≤ L` and
`k ≥ 1`. -/
theorem nonStrongGammaTilde_sub_div_alpha_le {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : 1 ≤ k) :
    (nonStrongGammaTilde L (k + 1) - nonStrongGammaTilde L k) / nonStrongAlpha k ≤
      -nonStrongGammaTilde L (k + 1) := by
  have hle := nonStrongGammaTilde_succ_le hL hk
  have h1α : 0 < 1 + nonStrongAlpha k := one_add_nonStrongAlpha_pos k
  have hmul : (1 + nonStrongAlpha k) * nonStrongGammaTilde L (k + 1) ≤ nonStrongGammaTilde L k := by
    have h := mul_le_mul_of_nonneg_left hle h1α.le
    rwa [← mul_assoc, mul_one_div_cancel h1α.ne', one_mul] at h
  exact (div_le_iff₀ (nonStrongAlpha_pos k)).mpr (by linarith)

/-- Cleared-denominator discrete rescaling inequality `γ̃_{k+1} - γ̃_k ≤ -α_k * γ̃_{k+1}` for
`0 ≤ L` and `k ≥ 1`. -/
theorem nonStrongGammaTilde_sub_le {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : 1 ≤ k) :
    nonStrongGammaTilde L (k + 1) - nonStrongGammaTilde L k ≤
      -nonStrongAlpha k * nonStrongGammaTilde L (k + 1) := by
  have hdiv := nonStrongGammaTilde_sub_div_alpha_le hL hk
  have hmul := mul_le_mul_of_nonneg_right hdiv (nonStrongAlpha_pos k).le
  rwa [div_mul_cancel₀ _ (nonStrongAlpha_ne_zero k), neg_mul, mul_comm _ (nonStrongAlpha k),
    ← neg_mul] at hmul

/-- Exact telescoping product formula
`∏ j ∈ Icc 1 k, 1 / (1 + α_j) = 6 / ((k + 3) * (k + 2))` for all `k : ℕ`. -/
theorem prod_one_div_one_add_nonStrongAlpha (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, 1 / (1 + nonStrongAlpha j)) =
      6 / (((k : ℝ) + 3) * ((k : ℝ) + 2)) := by
  induction k with
  | zero =>
    norm_num
  | succ k ih =>
    have hmem : k + 1 ∉ Finset.Icc 1 k := by
      simp
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.prod_insert hmem, ih, one_div_one_add_nonStrongAlpha]
    push_cast
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have hk4 : (k : ℝ) + 4 ≠ 0 := by positivity
    field_simp
    ring

end Parameters

/-! ### `AOR-HB-0` coupled scheme, three-term recurrence, and HNAG equivalence -/

section Schemes

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single step of the coupled two-variable `AOR-HB-0` scheme at index `k`:
`α_k⁻¹ • (x_{k+1} - x_k) = y_k - x_{k+1}` and
`α_k⁻¹ • (y_{k+1} - y_k) = -γ_k⁻¹ • (2 • gradf x_{k+1} - gradf x_k)`. -/
def IsAORHB0TwoVarStep (L : ℝ) (gradf : E → E) (x y : ℕ → E) (k : ℕ) : Prop :=
  (nonStrongAlpha k)⁻¹ • (x (k + 1) - x k) = y k - x (k + 1) ∧
    (nonStrongAlpha k)⁻¹ • (y (k + 1) - y k) =
      -(nonStrongGamma L k)⁻¹ • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))

/-- Explicit update equivalence for `IsAORHB0TwoVarStep`. -/
theorem isAORHB0TwoVarStep_iff_explicit (L : ℝ) (gradf : E → E) (x y : ℕ → E) (k : ℕ) :
    IsAORHB0TwoVarStep L gradf x y k ↔
      x (k + 1) = (1 + nonStrongAlpha k)⁻¹ • (x k + nonStrongAlpha k • y k) ∧
      y (k + 1) = y k - nonStrongBeta L k • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) := by
  have hα : nonStrongAlpha k ≠ 0 := nonStrongAlpha_ne_zero k
  have h1α : 1 + nonStrongAlpha k ≠ 0 := (one_add_nonStrongAlpha_pos k).ne'
  have hβ : nonStrongAlpha k * (nonStrongGamma L k)⁻¹ = nonStrongBeta L k := by
    rw [nonStrongBeta_eq_alpha_div_gamma, div_eq_mul_inv]
  constructor
  · rintro ⟨hx, hy⟩
    constructor
    · have h1 : x (k + 1) - x k = nonStrongAlpha k • (y k - x (k + 1)) := by
        have h := congrArg (nonStrongAlpha k • ·) hx
        rwa [smul_smul, mul_inv_cancel₀ hα, one_smul] at h
      have h2 : (1 + nonStrongAlpha k) • x (k + 1) = x k + nonStrongAlpha k • y k := by
        rw [add_smul, one_smul]
        calc x (k + 1) + nonStrongAlpha k • x (k + 1)
            = x k + (x (k + 1) - x k) + nonStrongAlpha k • x (k + 1) := by abel
          _ = x k + nonStrongAlpha k • (y k - x (k + 1)) + nonStrongAlpha k • x (k + 1) := by
              rw [h1]
          _ = x k + nonStrongAlpha k • y k := by rw [smul_sub]; abel
      have h3 := congrArg ((1 + nonStrongAlpha k)⁻¹ • ·) h2
      rwa [smul_smul, inv_mul_cancel₀ h1α, one_smul] at h3
    · have h1 : y (k + 1) - y k =
          -(nonStrongAlpha k * (nonStrongGamma L k)⁻¹) •
            ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) := by
        have h := congrArg (nonStrongAlpha k • ·) hy
        rw [smul_smul, mul_inv_cancel₀ hα, one_smul] at h
        rw [h, neg_smul, smul_neg, smul_smul, ← neg_smul]
      rw [hβ] at h1
      calc y (k + 1) = y k + (y (k + 1) - y k) := by abel
        _ = y k - nonStrongBeta L k • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) := by
            rw [h1, neg_smul, ← sub_eq_add_neg]
  · rintro ⟨hx, hy⟩
    constructor
    · have h1 : (1 + nonStrongAlpha k) • x (k + 1) = x k + nonStrongAlpha k • y k := by
        have h := congrArg ((1 + nonStrongAlpha k) • ·) hx
        rwa [smul_smul, mul_inv_cancel₀ h1α, one_smul] at h
      have h1' : x (k + 1) + nonStrongAlpha k • x (k + 1) = x k + nonStrongAlpha k • y k := by
        rwa [add_smul, one_smul] at h1
      have h2 : x (k + 1) - x k = nonStrongAlpha k • (y k - x (k + 1)) := by
        calc x (k + 1) - x k
            = (x (k + 1) + nonStrongAlpha k • x (k + 1)) - x k -
                nonStrongAlpha k • x (k + 1) := by abel
          _ = (x k + nonStrongAlpha k • y k) - x k - nonStrongAlpha k • x (k + 1) := by rw [h1']
          _ = nonStrongAlpha k • (y k - x (k + 1)) := by rw [smul_sub]; abel
      have h3 := congrArg ((nonStrongAlpha k)⁻¹ • ·) h2
      rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at h3
    · have hsub : y (k + 1) - y k =
          -nonStrongBeta L k • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) := by
        rw [hy]
        module
      have hsub' : y (k + 1) - y k =
          nonStrongAlpha k • (-(nonStrongGamma L k)⁻¹ •
            ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) := by
        rw [hsub, ← hβ]
        module
      have h3 := congrArg ((nonStrongAlpha k)⁻¹ • ·) hsub'
      rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at h3

/-- Constructive explicit sequence `(x_k, y_k)` generated by the coupled `AOR-HB-0` scheme from
initial values `(x₀, y₀)`. -/
def aorhb0TwoVarSeq (L : ℝ) (gradf : E → E) (x₀ y₀ : E) : ℕ → E × E
  | 0 => (x₀, y₀)
  | k + 1 =>
    let xy := aorhb0TwoVarSeq L gradf x₀ y₀ k
    let xNext := (1 + nonStrongAlpha k)⁻¹ • (xy.1 + nonStrongAlpha k • xy.2)
    let yNext := xy.2 - nonStrongBeta L k • ((2 : ℝ) • gradf xNext - gradf xy.1)
    (xNext, yNext)

/-- The constructive sequence `aorhb0TwoVarSeq` satisfies `IsAORHB0TwoVarStep` at every `k : ℕ`.
-/
theorem aorhb0TwoVarSeq_isAORHB0TwoVarStep (L : ℝ) (gradf : E → E) (x₀ y₀ : E) (k : ℕ) :
    IsAORHB0TwoVarStep L gradf (fun j ↦ (aorhb0TwoVarSeq L gradf x₀ y₀ j).1)
      (fun j ↦ (aorhb0TwoVarSeq L gradf x₀ y₀ j).2) k := by
  rw [isAORHB0TwoVarStep_iff_explicit]
  exact ⟨rfl, rfl⟩

/-- Single step of the three-term `AOR-HB-0` recurrence at index `k` (for `k ≥ 1`):
`x_{k+1} = x_k - (k / (k + 3)) • ((1 / L) • (2 • gradf x_k - gradf x_{k-1})) +`
`(k / (k + 3)) • (x_k - x_{k-1})`. -/
def IsAORHB0RecurrenceStep (L : ℝ) (gradf : E → E) (x : ℕ → E) (k : ℕ) : Prop :=
  x (k + 1) =
    x k - ((k : ℝ) / ((k : ℝ) + 3)) • ((1 / L) • ((2 : ℝ) • gradf (x k) - gradf (x (k - 1)))) +
      ((k : ℝ) / ((k : ℝ) + 3)) • (x k - x (k - 1))

/-- Companion `y_k` sequence reconstructed from `x : ℕ → E` via
`y_k = x_{k+1} + α_k⁻¹ • (x_{k+1} - x_k)`. -/
def aorhb0CompanionY (x : ℕ → E) (k : ℕ) : E :=
  x (k + 1) + (nonStrongAlpha k)⁻¹ • (x (k + 1) - x k)

/-- Rewriting `aorhb0CompanionY x k` as `((k + 3) / 2) • x_{k+1} - ((k + 1) / 2) • x_k`. -/
theorem aorhb0CompanionY_eq (x : ℕ → E) (k : ℕ) :
    aorhb0CompanionY x k =
      (((k : ℝ) + 3) / 2) • x (k + 1) - (((k : ℝ) + 1) / 2) • x k := by
  rw [aorhb0CompanionY, inv_nonStrongAlpha, smul_sub]
  have h1 : (1 : ℝ) + ((k : ℝ) + 1) / 2 = ((k : ℝ) + 3) / 2 := by ring
  rw [← h1, add_smul, one_smul]
  abel

/-- Eliminating `y_k` and `y_{k+1}` from the coupled `AOR-HB-0` scheme at steps `k` and `k + 1`
produces the three-term `AOR-HB-0` recurrence at `k + 1`. -/
theorem isAORHB0TwoVarStep_implies_recurrence {L : ℝ} (hL : L ≠ 0) {gradf : E → E} {x y : ℕ → E}
    {k : ℕ} (hxy_k : IsAORHB0TwoVarStep L gradf x y k)
    (hxy_succ_x : (nonStrongAlpha (k + 1))⁻¹ • (x (k + 2) - x (k + 1)) = y (k + 1) - x (k + 2)) :
    IsAORHB0RecurrenceStep L gradf x (k + 1) := by
  have hy_k : y k = x (k + 1) + (nonStrongAlpha k)⁻¹ • (x (k + 1) - x k) := by
    calc y k = x (k + 1) + (y k - x (k + 1)) := by abel
      _ = x (k + 1) + (nonStrongAlpha k)⁻¹ • (x (k + 1) - x k) := by rw [hxy_k.1]
  have hy_succ : y (k + 1) = x (k + 2) + (nonStrongAlpha (k + 1))⁻¹ • (x (k + 2) - x (k + 1)) := by
    calc y (k + 1) = x (k + 2) + (y (k + 1) - x (k + 2)) := by abel
      _ = x (k + 2) + (nonStrongAlpha (k + 1))⁻¹ • (x (k + 2) - x (k + 1)) := by
          rw [hxy_succ_x]
  have hdiff : y (k + 1) - y k =
      -(((k : ℝ) + 1) / (2 * L)) • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) := by
    have h1 := congrArg (nonStrongAlpha k • ·) hxy_k.2
    have hα : nonStrongAlpha k ≠ 0 := nonStrongAlpha_ne_zero k
    have hcoef : nonStrongAlpha k * (nonStrongGamma L k)⁻¹ = ((k : ℝ) + 1) / (2 * L) := by
      rw [← div_eq_mul_inv, ← nonStrongBeta_eq_alpha_div_gamma, nonStrongBeta_eq]
    rw [smul_smul, mul_inv_cancel₀ hα, one_smul] at h1
    rw [h1, neg_smul, smul_neg, smul_smul, hcoef, neg_smul]
  have hdiff_x : y (k + 1) - y k =
      (((k : ℝ) + 4) / 2) • (x (k + 2) - x (k + 1)) -
        (((k : ℝ) + 1) / 2) • (x (k + 1) - x k) := by
    rw [hy_succ, hy_k, inv_nonStrongAlpha, inv_nonStrongAlpha]
    push_cast
    have hleft : x (k + 2) + (((k : ℝ) + 1 + 1) / 2) • (x (k + 2) - x (k + 1)) -
        (x (k + 1) + (((k : ℝ) + 1) / 2) • (x (k + 1) - x k)) =
        (1 + (((k : ℝ) + 1 + 1) / 2)) • (x (k + 2) - x (k + 1)) -
          (((k : ℝ) + 1) / 2) • (x (k + 1) - x k) := by
      rw [add_smul, one_smul]
      abel
    rw [hleft]
    have hnum : (1 : ℝ) + ((k : ℝ) + 1 + 1) / 2 = ((k : ℝ) + 4) / 2 := by ring
    rw [hnum]
  have hscaled : (((k : ℝ) + 4) / 2) • (x (k + 2) - x (k + 1)) =
      -(((k : ℝ) + 1) / (2 * L)) • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) +
        (((k : ℝ) + 1) / 2) • (x (k + 1) - x k) := by
    have heq := hdiff_x.symm.trans hdiff
    exact eq_add_of_sub_eq heq
  have hk4 : ((k : ℝ) + 4) / 2 ≠ 0 := by positivity
  have hstep_sub : x (k + 2) - x (k + 1) =
      -((2 / ((k : ℝ) + 4)) * (((k : ℝ) + 1) / (2 * L))) •
          ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) +
        ((2 / ((k : ℝ) + 4)) * (((k : ℝ) + 1) / 2)) • (x (k + 1) - x k) := by
    have h := congrArg ((2 / ((k : ℝ) + 4)) • ·) hscaled
    have hmul : (2 / ((k : ℝ) + 4)) * (((k : ℝ) + 4) / 2) = 1 := by
      field_simp
    rw [smul_smul, hmul, one_smul] at h
    rw [h]
    module
  have hc1 : (2 / ((k : ℝ) + 4)) * (((k : ℝ) + 1) / (2 * L)) =
      (((k : ℝ) + 1) / ((k : ℝ) + 4)) * (1 / L) := by
    field_simp
  have hc2 : (2 / ((k : ℝ) + 4)) * (((k : ℝ) + 1) / 2) = ((k : ℝ) + 1) / ((k : ℝ) + 4) := by
    field_simp
  rw [hc1, hc2] at hstep_sub
  rw [IsAORHB0RecurrenceStep]
  simp only [Nat.add_sub_cancel]
  push_cast
  have hadd : (k : ℝ) + 1 + 3 = (k : ℝ) + 4 := by ring
  rw [hadd]
  have hx2 : x (k + 2) = x (k + 1) + (x (k + 2) - x (k + 1)) := by abel
  rw [hx2, hstep_sub]
  module

/-- Conversely, if `x` satisfies the three-term `AOR-HB-0` recurrence at step `k + 1` and `L ≠ 0`,
then `(x, aorhb0CompanionY x)` satisfies the coupled two-variable `AOR-HB-0` scheme at step `k`. -/
theorem isAORHB0Recurrence_implies_twoVarStep {L : ℝ} (hL : L ≠ 0) {gradf : E → E} {x : ℕ → E}
    {k : ℕ} (hrec : IsAORHB0RecurrenceStep L gradf x (k + 1)) :
    IsAORHB0TwoVarStep L gradf x (aorhb0CompanionY x) k := by
  constructor
  · rw [aorhb0CompanionY]
    abel
  · have hk4 : ((k : ℝ) + 4) ≠ 0 := by positivity
    rw [IsAORHB0RecurrenceStep, Nat.add_sub_cancel] at hrec
    have hrec_diff : x (k + 2) - x (k + 1) =
        -(((k : ℝ) + 1) / ((k : ℝ) + 4)) •
            ((1 / L) • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) +
          (((k : ℝ) + 1) / ((k : ℝ) + 4)) • (x (k + 1) - x k) := by
      have hsub := congrArg (· - x (k + 1)) hrec
      rw [show x (k + 2) = x (k + 1 + 1) from rfl, hsub]
      push_cast
      have hadd : (k : ℝ) + 1 + 3 = (k : ℝ) + 4 := by ring
      rw [hadd]
      module
    have hy_diff : aorhb0CompanionY x (k + 1) - aorhb0CompanionY x k =
        (((k : ℝ) + 4) / 2) • (x (k + 2) - x (k + 1)) -
          (((k : ℝ) + 1) / 2) • (x (k + 1) - x k) := by
      rw [aorhb0CompanionY, aorhb0CompanionY, inv_nonStrongAlpha, inv_nonStrongAlpha]
      push_cast
      have hleft : x (k + 2) + (((k : ℝ) + 1 + 1) / 2) • (x (k + 2) - x (k + 1)) -
          (x (k + 1) + (((k : ℝ) + 1) / 2) • (x (k + 1) - x k)) =
          (1 + (((k : ℝ) + 1 + 1) / 2)) • (x (k + 2) - x (k + 1)) -
            (((k : ℝ) + 1) / 2) • (x (k + 1) - x k) := by
        rw [add_smul, one_smul]
        abel
      rw [hleft]
      have hnum : (1 : ℝ) + ((k : ℝ) + 1 + 1) / 2 = ((k : ℝ) + 4) / 2 := by ring
      rw [hnum]
    have hc1 : (((k : ℝ) + 4) / 2) * (((k : ℝ) + 1) / ((k : ℝ) + 4)) * (1 / L) =
        nonStrongAlpha k * (nonStrongGamma L k)⁻¹ := by
      rw [nonStrongAlpha_def, nonStrongGamma_eq]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      norm_num
    have hc2 : (((k : ℝ) + 4) / 2) * (((k : ℝ) + 1) / ((k : ℝ) + 4)) = ((k : ℝ) + 1) / 2 := by
      field_simp
    have hy_step : aorhb0CompanionY x (k + 1) - aorhb0CompanionY x k =
        -((nonStrongAlpha k * (nonStrongGamma L k)⁻¹) •
          ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) := by
      rw [hy_diff, hrec_diff]
      have hvec : (((k : ℝ) + 4) / 2) •
            (-(((k : ℝ) + 1) / ((k : ℝ) + 4)) •
                ((1 / L) • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) +
              (((k : ℝ) + 1) / ((k : ℝ) + 4)) • (x (k + 1) - x k)) -
          (((k : ℝ) + 1) / 2) • (x (k + 1) - x k) =
          -((((((k : ℝ) + 4) / 2) * (((k : ℝ) + 1) / ((k : ℝ) + 4)) * (1 / L)) •
            ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)))) +
          ((((k : ℝ) + 4) / 2) * (((k : ℝ) + 1) / ((k : ℝ) + 4)) - ((k : ℝ) + 1) / 2) •
            (x (k + 1) - x k) := by
        module
      rw [hvec, hc1, hc2, sub_self, zero_smul, add_zero]
    have hscaled := congrArg ((nonStrongAlpha k)⁻¹ • ·) hy_step
    have hα : nonStrongAlpha k ≠ 0 := nonStrongAlpha_ne_zero k
    rwa [smul_neg, smul_smul, inv_mul_cancel_left₀ hα, ← neg_smul] at hscaled

/-- Bidirectional equivalence across all steps `k : ℕ`: `(x, y)` satisfies the coupled two-variable
`AOR-HB-0` scheme at every step `k` (with `L ≠ 0`) if and only if `y = aorhb0CompanionY x` and
`x` satisfies the three-term `AOR-HB-0` recurrence at every step `k + 1`. -/
theorem isAORHB0TwoVarStep_forall_iff_recurrence {L : ℝ} (hL : L ≠ 0) (gradf : E → E)
    (x y : ℕ → E) :
    (∀ k : ℕ, IsAORHB0TwoVarStep L gradf x y k) ↔
      (∀ k : ℕ, y k = aorhb0CompanionY x k) ∧
      (∀ k : ℕ, IsAORHB0RecurrenceStep L gradf x (k + 1)) := by
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, fun k ↦ isAORHB0TwoVarStep_implies_recurrence hL (h k) (h (k + 1)).1⟩
    calc y k = x (k + 1) + (y k - x (k + 1)) := by abel
      _ = x (k + 1) + (nonStrongAlpha k)⁻¹ • (x (k + 1) - x k) := by rw [(h k).1]
      _ = aorhb0CompanionY x k := rfl
  · rintro ⟨hy, hrec⟩ k
    rw [show y = aorhb0CompanionY x from funext hy]
    exact isAORHB0Recurrence_implies_twoVarStep hL (hrec k)

/-- At `k = 0`, if `y 0 = x 0` and `(x, y)` satisfies `IsAORHB0TwoVarStep` at step `0`, then
`x 1 = x 0` and the `k = 0` recurrence step holds automatically. -/
theorem isAORHB0TwoVarStep_zero_of_eq {L : ℝ} {gradf : E → E} {x y : ℕ → E}
    (h0 : IsAORHB0TwoVarStep L gradf x y 0) (hxy0 : y 0 = x 0) :
    x 1 = x 0 ∧ IsAORHB0RecurrenceStep L gradf x 0 := by
  have hx1_eq : (1 + nonStrongAlpha 0) • (x 1 - x 0) = 0 := by
    have h := h0.1
    rw [hxy0] at h
    have h' := congrArg (nonStrongAlpha 0 • ·) h
    have hα : nonStrongAlpha 0 ≠ 0 := nonStrongAlpha_ne_zero 0
    rw [smul_smul, mul_inv_cancel₀ hα, one_smul, smul_sub] at h'
    calc (1 + nonStrongAlpha 0) • (x 1 - x 0)
        = (x 1 - x 0) + nonStrongAlpha 0 • (x 1 - x 0) := by rw [add_smul, one_smul]
      _ = (x 1 - x 0) + (nonStrongAlpha 0 • x 1 - nonStrongAlpha 0 • x 0) := by rw [smul_sub]
      _ = (x 1 - x 0) - (nonStrongAlpha 0 • x 0 - nonStrongAlpha 0 • x 1) := by abel
      _ = (x 1 - x 0) - (x 1 - x 0) := by rw [← h']
      _ = 0 := sub_self _
  have h1α : 1 + nonStrongAlpha 0 ≠ 0 := (one_add_nonStrongAlpha_pos 0).ne'
  have hx10 : x 1 - x 0 = 0 := by
    have h := congrArg ((1 + nonStrongAlpha 0)⁻¹ • ·) hx1_eq
    rwa [smul_smul, inv_mul_cancel₀ h1α, one_smul, smul_zero] at h
  have hx1 : x 1 = x 0 := sub_eq_zero.mp hx10
  refine ⟨hx1, ?_⟩
  simp [IsAORHB0RecurrenceStep, hx1]

/-- Constructive three-term `AOR-HB-0` iterate sequence starting from `(x₀, x₁)`. -/
def aorhb0RecurrenceSeq (L : ℝ) (gradf : E → E) (x₀ x₁ : E) : ℕ → E
  | 0 => x₀
  | 1 => x₁
  | k + 2 =>
    let cur := aorhb0RecurrenceSeq L gradf x₀ x₁ (k + 1)
    let prev := aorhb0RecurrenceSeq L gradf x₀ x₁ k
    let c : ℝ := (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 3))
    cur - c • ((1 / L) • ((2 : ℝ) • gradf cur - gradf prev)) + c • (cur - prev)

/-- `aorhb0RecurrenceSeq` satisfies `IsAORHB0RecurrenceStep` at every step `k + 1`. -/
theorem aorhb0RecurrenceSeq_isStep (L : ℝ) (gradf : E → E) (x₀ x₁ : E) (k : ℕ) :
    IsAORHB0RecurrenceStep L gradf (aorhb0RecurrenceSeq L gradf x₀ x₁) (k + 1) := by
  simp [IsAORHB0RecurrenceStep, aorhb0RecurrenceSeq]

/-- The primal iterates `(aorhb0TwoVarSeq L gradf x₀ y₀ k).1` agree with `aorhb0RecurrenceSeq`
starting from `(x₀, (1 + nonStrongAlpha 0)⁻¹ • (x₀ + nonStrongAlpha 0 • y₀))` when `L ≠ 0`. -/
theorem aorhb0TwoVarSeq_fst_eq_recurrenceSeq {L : ℝ} (hL : L ≠ 0) (gradf : E → E)
    (x₀ y₀ : E) (k : ℕ) :
    (aorhb0TwoVarSeq L gradf x₀ y₀ k).1 =
      aorhb0RecurrenceSeq L gradf x₀
        ((1 + nonStrongAlpha 0)⁻¹ • (x₀ + nonStrongAlpha 0 • y₀)) k := by
  let x₁ : E := (1 + nonStrongAlpha 0)⁻¹ • (x₀ + nonStrongAlpha 0 • y₀)
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      have hstep := aorhb0TwoVarSeq_isAORHB0TwoVarStep L gradf x₀ y₀ m
      have hsucc := aorhb0TwoVarSeq_isAORHB0TwoVarStep L gradf x₀ y₀ (m + 1)
      have hrec := isAORHB0TwoVarStep_implies_recurrence hL hstep hsucc.1
      rw [IsAORHB0RecurrenceStep, Nat.add_sub_cancel] at hrec
      rw [hrec, ih m (by omega), ih (m + 1) (by omega)]
      rfl

/-- Single step of the Hessian-driven Nesterov accelerated gradient (HNAG) reformulation at index
`k` (intended for `k ≥ 1`):
`α_k⁻¹ • (x (k + 1) - x k) = v k - x (k + 1) - β_k • gradf (x k)` and
`α_k⁻¹ • (v (k + 1) - v k) = -(γ̃_k)⁻¹ • gradf (x (k + 1))`. -/
def IsHNAGStep (L : ℝ) (gradf : E → E) (x v : ℕ → E) (k : ℕ) : Prop :=
  (nonStrongAlpha k)⁻¹ • (x (k + 1) - x k) =
      v k - x (k + 1) - nonStrongBeta L k • gradf (x k) ∧
    (nonStrongAlpha k)⁻¹ • (v (k + 1) - v k) =
      -(nonStrongGammaTilde L k)⁻¹ • gradf (x (k + 1))

/-- Exact equivalence between `AOR-HB-0` and HNAG for `k ≥ 1` and `L ≠ 0` under the change of
variables `y j = v j - β_j • gradf (x j)`. -/
theorem isAORHB0TwoVarStep_iff_isHNAGStep {L : ℝ} (hL : L ≠ 0) (gradf : E → E)
    (x y : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    IsAORHB0TwoVarStep L gradf x y k ↔
      IsHNAGStep L gradf x (fun j ↦ y j + nonStrongBeta L j • gradf (x j)) k := by
  have hα : nonStrongAlpha k ≠ 0 := nonStrongAlpha_ne_zero k
  have hβ_eq : nonStrongBeta L k / nonStrongAlpha k = (nonStrongGamma L k)⁻¹ := by
    rw [nonStrongBeta_eq_alpha_div_gamma, div_div, mul_comm (nonStrongGamma L k), ← div_div,
      div_self hα, one_div]
  have hγt : (nonStrongGammaTilde L k)⁻¹ =
      2 / nonStrongGamma L k - nonStrongBeta L (k + 1) / nonStrongAlpha k :=
    inv_nonStrongGammaTilde_eq hL hk
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨?_, ?_⟩
    · rw [hx]
      module
    · have hv_diff : (y (k + 1) + nonStrongBeta L (k + 1) • gradf (x (k + 1))) -
          (y k + nonStrongBeta L k • gradf (x k)) =
          (y (k + 1) - y k) + nonStrongBeta L (k + 1) • gradf (x (k + 1)) -
            nonStrongBeta L k • gradf (x k) := by abel
      rw [hv_diff, smul_sub, smul_add, hy, smul_smul, smul_smul, ← div_eq_inv_mul,
        ← div_eq_inv_mul, hβ_eq]
      have hsplit : -(nonStrongGamma L k)⁻¹ • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) +
          (nonStrongBeta L (k + 1) / nonStrongAlpha k) • gradf (x (k + 1)) -
          (nonStrongGamma L k)⁻¹ • gradf (x k) =
          -(2 / nonStrongGamma L k - nonStrongBeta L (k + 1) / nonStrongAlpha k) •
            gradf (x (k + 1)) := by
        have h2 : 2 / nonStrongGamma L k = (nonStrongGamma L k)⁻¹ * 2 := by ring
        rw [h2]
        module
      rw [hsplit, ← hγt]
  · rintro ⟨hx, hv⟩
    refine ⟨?_, ?_⟩
    · simp only at hx
      rw [sub_right_comm, add_sub_cancel_right] at hx
      exact hx
    · have hy_diff : y (k + 1) - y k =
          ((y (k + 1) + nonStrongBeta L (k + 1) • gradf (x (k + 1))) -
            (y k + nonStrongBeta L k • gradf (x k))) -
            nonStrongBeta L (k + 1) • gradf (x (k + 1)) +
            nonStrongBeta L k • gradf (x k) := by abel
      rw [hy_diff, smul_add, smul_sub, hv, smul_smul, smul_smul, ← div_eq_inv_mul,
        ← div_eq_inv_mul, hβ_eq, hγt]
      have h2 : 2 / nonStrongGamma L k = (nonStrongGamma L k)⁻¹ * 2 := by ring
      rw [h2]
      module

/-- At step `k = 0`, the HNAG velocity variable `v j = y j + β_j • gradf (x j)` remains invariant:
`v 1 = v 0`. -/
theorem aorhb0TwoVarStep_zero_v_eq {L : ℝ} (hL : L ≠ 0) {gradf : E → E} {x y : ℕ → E}
    (h0 : IsAORHB0TwoVarStep L gradf x y 0) :
    y 1 + nonStrongBeta L 1 • gradf (x 1) = y 0 + nonStrongBeta L 0 • gradf (x 0) := by
  have h1 := congrArg (nonStrongAlpha 0 • ·) h0.2
  have hα0 : nonStrongAlpha 0 ≠ 0 := nonStrongAlpha_ne_zero 0
  have hy1 : y 1 - y 0 =
      -nonStrongBeta L 0 • ((2 : ℝ) • gradf (x 1) - gradf (x 0)) := by
    have hcoef : nonStrongAlpha 0 * (nonStrongGamma L 0)⁻¹ = nonStrongBeta L 0 := by
      rw [nonStrongBeta_eq_alpha_div_gamma, div_eq_mul_inv]
    rw [smul_smul, mul_inv_cancel₀ hα0, one_smul] at h1
    rw [h1, neg_smul, smul_neg, smul_smul, hcoef, ← neg_smul]
  have hβ0 : nonStrongBeta L 0 = 1 / (2 * L) := by simp [nonStrongBeta_eq]
  have hβ1 : nonStrongBeta L 1 = 1 / L := by
    rw [nonStrongBeta_eq]
    push_cast
    ring
  have hy1' : y 1 = y 0 - (1 / (2 * L)) • ((2 : ℝ) • gradf (x 1) - gradf (x 0)) := by
    rw [← hβ0]
    have hy1_eq : y 1 = y 0 + (y 1 - y 0) := by abel
    rw [hy1_eq, hy1]
    module
  rw [hy1', hβ0, hβ1]
  have h2 : (1 / (2 * L)) * 2 = 1 / L := by field_simp
  rw [smul_sub, smul_smul, h2]
  abel

end Schemes

/-! ### Continuous-time HNAG Lyapunov flow -/

section ContinuousHNAG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- HNAG Lyapunov energy `E(x, v, γ̃) = f x - f xStar + (γ̃ / 2) * ‖v - xStar‖ ^ 2`. -/
def hnagLyapunov (f : E → ℝ) (xStar x v : E) (γTilde : ℝ) : ℝ :=
  f x - f xStar + (γTilde / 2) * ‖v - xStar‖ ^ 2

omit [InnerProductSpace ℝ E] in
/-- Defining formula for `hnagLyapunov`. -/
theorem hnagLyapunov_def (f : E → ℝ) (xStar x v : E) (γTilde : ℝ) :
    hnagLyapunov f xStar x v γTilde = f x - f xStar + (γTilde / 2) * ‖v - xStar‖ ^ 2 :=
  rfl

omit [InnerProductSpace ℝ E] in
/-- Nonnegativity of `hnagLyapunov` when `xStar` minimizes `f` globally and `0 ≤ γ̃`. -/
theorem hnagLyapunov_nonneg {f : E → ℝ} {xStar : E} (hmin : IsMinOn f univ xStar)
    {γTilde : ℝ} (hγ : 0 ≤ γTilde) (x v : E) :
    0 ≤ hnagLyapunov f xStar x v γTilde := by
  have hf : 0 ≤ f x - f xStar := sub_nonneg.mpr (hmin (mem_univ x))
  rw [hnagLyapunov_def]
  positivity

/-- Vector field `G(x, v, γ̃) = (v - x - β • gradf x, -(γ̃)⁻¹ • gradf x, γDot)` for the
variant HNAG flow. -/
def hnagFlowField (gradf : E → E) (β γTilde γDot : ℝ) (x v : E) : E × E × ℝ :=
  (v - x - β • gradf x, -(γTilde)⁻¹ • gradf x, γDot)

/-- Defining formula for `hnagFlowField`. -/
theorem hnagFlowField_def (gradf : E → E) (β γTilde γDot : ℝ) (x v : E) :
    hnagFlowField gradf β γTilde γDot x v =
      (v - x - β • gradf x, -(γTilde)⁻¹ • gradf x, γDot) :=
  rfl

/-- Gradient vector `(gradf x, γ̃ • (v - xStar), (1 / 2) * ‖v - xStar‖ ^ 2)` of the HNAG Lyapunov
function `hnagLyapunov` with respect to `(x, v, γ̃)`. -/
def hnagLyapunovGrad (gradf : E → E) (xStar x v : E) (γTilde : ℝ) : E × E × ℝ :=
  (gradf x, γTilde • (v - xStar), (1 / 2) * ‖v - xStar‖ ^ 2)

/-- Defining formula for `hnagLyapunovGrad`. -/
theorem hnagLyapunovGrad_def (gradf : E → E) (xStar x v : E) (γTilde : ℝ) :
    hnagLyapunovGrad gradf xStar x v γTilde =
      (gradf x, γTilde • (v - xStar), (1 / 2) * ‖v - xStar‖ ^ 2) :=
  rfl

/-- Fréchet differentiability of `(x, v, γ̃) ↦ hnagLyapunov f xStar x v γ̃` on `E × E × ℝ` with
directional derivative given by the canonical product pairing against `hnagLyapunovGrad`. -/
theorem hasFDerivAt_hnagLyapunov {f : E → ℝ} {gradf : E → E} {xStar x v : E} {γTilde : ℝ}
    (hx : HasFDerivAt f (innerSL ℝ (gradf x)) x) :
    HasFDerivAt (fun p : E × E × ℝ ↦ hnagLyapunov f xStar p.1 p.2.1 p.2.2)
      ((innerSL ℝ (gradf x)).comp (ContinuousLinearMap.fst ℝ E (E × ℝ)) +
        ((innerSL ℝ (γTilde • (v - xStar))).comp (ContinuousLinearMap.fst ℝ E ℝ)).comp
          (ContinuousLinearMap.snd ℝ E (E × ℝ)) +
        ((((1 / 2) * ‖v - xStar‖ ^ 2) • ContinuousLinearMap.id ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ E ℝ)).comp (ContinuousLinearMap.snd ℝ E (E × ℝ)))
      (x, v, γTilde) := by
  have hf_comp : HasFDerivAt (fun p : E × E × ℝ ↦ f p.1 - f xStar)
      ((innerSL ℝ (gradf x)).comp (ContinuousLinearMap.fst ℝ E (E × ℝ))) (x, v, γTilde) :=
    (hx.comp (x, v, γTilde) (ContinuousLinearMap.fst ℝ E (E × ℝ)).hasFDerivAt).sub_const _
  have hv_comp : HasFDerivAt (fun p : E × E × ℝ ↦ ‖p.2.1 - xStar‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ (v - xStar)).comp
        ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))))
      (x, v, γTilde) := by
    have hns := (hasStrictFDerivAt_norm_sq (v - xStar)).hasFDerivAt
    have hsub : HasFDerivAt (fun p : E × E × ℝ ↦ p.2.1 - xStar)
        ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ)))
        (x, v, γTilde) :=
      ((ContinuousLinearMap.fst ℝ E ℝ).comp
        (ContinuousLinearMap.snd ℝ E (E × ℝ))).hasFDerivAt.sub_const _
    refine (hns.comp (x, v, γTilde) hsub).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dx, dv, dγ⟩
    simp [innerSL_apply_apply, two_smul]
  have hγ_comp : HasFDerivAt (fun p : E × E × ℝ ↦ p.2.2 / 2)
      (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))))
      (x, v, γTilde) := by
    have hsnd : HasFDerivAt (fun p : E × E × ℝ ↦ p.2.2)
        ((ContinuousLinearMap.snd ℝ E ℝ).comp
          (ContinuousLinearMap.snd ℝ E (E × ℝ))) (x, v, γTilde) :=
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E (E × ℝ))).hasFDerivAt
    have hdiv : (fun p : E × E × ℝ ↦ p.2.2 / 2) = fun p ↦ (1 / 2 : ℝ) • p.2.2 := by
      funext p
      simp [smul_eq_mul, div_eq_inv_mul, mul_comm]
    rw [hdiv]
    refine (hsnd.const_smul (1 / 2 : ℝ)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dx, dv, dγ⟩
    simp
  have hprod := hγ_comp.mul hv_comp
  refine (hf_comp.add hprod).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨dx, dv, dγ⟩
  simp [innerSL_apply_apply]
  ring

/-- **Strong Lyapunov inequality for the continuous-time HNAG flow**: for convex `f` differentiable
at `x` with `0 ≤ β`, `0 < γTilde`, and `γDot ≤ -γTilde`,
`-(⟪gradf x, v - x - β • gradf x⟫_ℝ + ⟪γTilde • (v - xStar), -(γTilde)⁻¹ • gradf x⟫_ℝ +`
`(1 / 2 * ‖v - xStar‖ ^ 2) * γDot) ≥ hnagLyapunov f xStar x v γTilde + β * ‖gradf x‖ ^ 2`. -/
theorem hnagFlow_strong_lyapunov {f : E → ℝ} {gradf : E → E} {xStar x v : E}
    {β γTilde γDot : ℝ} (hf : ConvexOn ℝ univ f)
    (hx : HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hγ : γTilde ≠ 0) (hγDot : γDot ≤ -γTilde) :
    hnagLyapunov f xStar x v γTilde + β * ‖gradf x‖ ^ 2 ≤
      -(⟪gradf x, (hnagFlowField gradf β γTilde γDot x v).1⟫_ℝ +
        ⟪(hnagLyapunovGrad gradf xStar x v γTilde).2.1,
          (hnagFlowField gradf β γTilde γDot x v).2.1⟫_ℝ +
        (hnagLyapunovGrad gradf xStar x v γTilde).2.2 *
          (hnagFlowField gradf β γTilde γDot x v).2.2) := by
  have htan : f x + ⟪gradf x, xStar - x⟫_ℝ ≤ f xStar := hf.add_inner_le_of_hasFDerivAt hx xStar
  have hconv : f x - f xStar ≤ ⟪gradf x, x - xStar⟫_ℝ := by
    have hneg : ⟪gradf x, xStar - x⟫_ℝ = -⟪gradf x, x - xStar⟫_ℝ := by
      rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
    linarith
  have hdot : (hnagLyapunovGrad gradf xStar x v γTilde).2.2 *
      (hnagFlowField gradf β γTilde γDot x v).2.2 ≤
      -(γTilde / 2) * ‖v - xStar‖ ^ 2 := by
    rw [hnagLyapunovGrad_def, hnagFlowField_def]
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖v - xStar‖ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hγDot hnn
    linarith
  have hinner1 : ⟪gradf x, v - x - β • gradf x⟫_ℝ =
      ⟪gradf x, v - xStar⟫_ℝ - ⟪gradf x, x - xStar⟫_ℝ - β * ‖gradf x‖ ^ 2 := by
    rw [show v - x - β • gradf x = (v - xStar) - (x - xStar) - β • gradf x by abel,
      inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hinner2 : ⟪γTilde • (v - xStar), -(γTilde)⁻¹ • gradf x⟫_ℝ =
      -⟪gradf x, v - xStar⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (v - xStar) (gradf x)]
    have hmul : γTilde * -(γTilde)⁻¹ = -1 := by
      rw [mul_neg, mul_inv_cancel₀ hγ]
    rw [← mul_assoc, hmul]
    ring
  rw [hnagLyapunov_def]
  rw [hnagFlowField_def, hnagLyapunovGrad_def] at hdot ⊢
  rw [hinner1, hinner2]
  linarith

/-- **Continuous-time exponential decay of the HNAG flow**: along any trajectory `(x, v, γTilde)`
differentiable on `[0, ∞)` satisfying `x' t = v t - x t - β t • gradf (x t)`,
`v' t = -(γTilde t)⁻¹ • gradf (x t)`, and `γTilde' t ≤ -γTilde t` (`γTilde t ≠ 0`, `0 ≤ β t`),
`hnagLyapunov f xStar (x t) (v t) (γTilde t) ≤`
`Real.exp (-t) * hnagLyapunov f xStar (x 0) (v 0) (γTilde 0)` for all `t ≥ 0`. -/
theorem hnagFlow_lyapunov_decay {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hf : ConvexOn ℝ univ f) (hfg : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    {x v : ℝ → E} {β γTilde : ℝ → ℝ} {γDot : ℝ → ℝ}
    (hβ : ∀ t ≥ (0 : ℝ), 0 ≤ β t) (hγ_ne : ∀ t ≥ (0 : ℝ), γTilde t ≠ 0)
    (hγDot : ∀ t ≥ (0 : ℝ), γDot t ≤ -γTilde t)
    (hx_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt x (v t - x t - β t • gradf (x t)) t)
    (hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v (-(γTilde t)⁻¹ • gradf (x t)) t)
    (hγ_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt γTilde (γDot t) t) :
    ∀ t ≥ (0 : ℝ), hnagLyapunov f xStar (x t) (v t) (γTilde t) ≤
      Real.exp (-t) * hnagLyapunov f xStar (x 0) (v 0) (γTilde 0) := by
  intro t ht
  let φ : ℝ → ℝ := fun s ↦ hnagLyapunov f xStar (x s) (v s) (γTilde s)
  have hcont_x : ContinuousOn x (Icc 0 t) :=
    fun s hs ↦ (hx_deriv s hs.1).continuousAt.continuousWithinAt
  have hcont_v : ContinuousOn v (Icc 0 t) :=
    fun s hs ↦ (hv_deriv s hs.1).continuousAt.continuousWithinAt
  have hcont_γ : ContinuousOn γTilde (Icc 0 t) :=
    fun s hs ↦ (hγ_deriv s hs.1).continuousAt.continuousWithinAt
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hfg z).continuousAt
  have hφ_cont : ContinuousOn φ (Icc 0 t) := by
    refine ((hf_cont.comp_continuousOn hcont_x).sub continuousOn_const).add ?_
    exact (hcont_γ.div_const 2).mul ((hcont_v.sub continuousOn_const).norm.pow 2)
  have hφ_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt φ (⟪gradf (x s), v s - x s - β s • gradf (x s)⟫_ℝ +
        ⟪γTilde s • (v s - xStar), -(γTilde s)⁻¹ • gradf (x s)⟫_ℝ +
        (1 / 2 * ‖v s - xStar‖ ^ 2) * γDot s) s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    have h1 := (hfg (x s)).comp_hasDerivAt s (hx_deriv s hs0)
    have h2 : HasDerivAt (fun r ↦ (γTilde r / 2) * ‖v r - xStar‖ ^ 2)
        ((γDot s / 2) * ‖v s - xStar‖ ^ 2 +
          (γTilde s / 2) * (2 * ⟪v s - xStar, -(γTilde s)⁻¹ • gradf (x s)⟫_ℝ)) s := by
      have hγs := (hγ_deriv s hs0).div_const 2
      have hns : HasDerivAt (fun r ↦ ‖v r - xStar‖ ^ 2)
          (2 * ⟪v s - xStar, -(γTilde s)⁻¹ • gradf (x s)⟫_ℝ) s := by
        have hsub := (hv_deriv s hs0).sub_const xStar
        have hcomp :=
          ((hasStrictFDerivAt_norm_sq (v s - xStar)).hasFDerivAt).comp_hasDerivAt s hsub
        refine hcomp.congr_deriv ?_
        simp [innerSL_apply_apply, two_smul, inner_sub_left]
        ring
      exact hγs.mul hns
    have hsum := (h1.sub_const (f xStar)).add h2
    refine hsum.congr_deriv ?_
    simp only [innerSL_apply_apply, real_inner_smul_left]
    ring
  have hineq : ∀ s ∈ Ioo 0 t,
      ⟪gradf (x s), v s - x s - β s • gradf (x s)⟫_ℝ +
        ⟪γTilde s • (v s - xStar), -(γTilde s)⁻¹ • gradf (x s)⟫_ℝ +
        (1 / 2 * ‖v s - xStar‖ ^ 2) * γDot s ≤ (-1 : ℝ) * φ s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    have hly := hnagFlow_strong_lyapunov (xStar := xStar) (x := x s) (v := v s)
      (β := β s) (γTilde := γTilde s) (γDot := γDot s) hf (hfg (x s)) (hγ_ne s hs0) (hγDot s hs0)
    have hβ_nn : 0 ≤ β s * ‖gradf (x s)‖ ^ 2 := mul_nonneg (hβ s hs0) (sq_nonneg _)
    rw [hnagLyapunovGrad_def, hnagFlowField_def] at hly
    dsimp only at hly
    change hnagLyapunov f xStar (x s) (v s) (γTilde s) + β s * ‖gradf (x s)‖ ^ 2 ≤ _ at hly
    linarith
  have hbound := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht hφ_cont
    continuousOn_const intervalIntegrable_const hφ_deriv hineq
  have hint : ∫ _s in (0 : ℝ)..t, (-1 : ℝ) = -t := by
    simp [intervalIntegral.integral_const]
  rw [hint, mul_comm (φ 0) (Real.exp (-t))] at hbound
  exact hbound

end ContinuousHNAG

/-! ### Discrete `O(1 / k ^ 2)` convergence of HNAG and `AOR-HB-0` -/

section DiscreteConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One-step HNAG Lyapunov descent inequality** (`k ≥ 1`, `0 < L`): for a convex `L`-smooth
function `f` with gradient `gradf`, minimizer `xStar`, and any `(x, v)` satisfying `IsHNAGStep`
at step `k ≥ 1`,
`hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1)) -`
`hnagLyapunov f xStar (x k) (v k) (nonStrongGammaTilde L k) ≤`
`-nonStrongAlpha k * hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1))`.
-/
theorem hnag_one_step_lyapunov_diff_le {L : ℝ} (hL : 0 < L) {f : E → ℝ} {gradf : E → E}
    {xStar : E} (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {x v : ℕ → E} {k : ℕ} (hk : 1 ≤ k) (hstep : IsHNAGStep L gradf x v k) :
    hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1)) -
        hnagLyapunov f xStar (x k) (v k) (nonStrongGammaTilde L k) ≤
      -nonStrongAlpha k *
        hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1)) := by
  set α := nonStrongAlpha k
  set β := nonStrongBeta L k
  set γt := nonStrongGammaTilde L k
  set γt1 := nonStrongGammaTilde L (k + 1)
  have hα_pos : 0 < α := nonStrongAlpha_pos k
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hγt_ne : γt ≠ 0 := nonStrongGammaTilde_ne_zero hL.ne' hk
  have hαβ : α * β = 1 / L := nonStrongAlpha_mul_nonStrongBeta hL.ne' k
  have hI3 : ((γt1 - γt) / 2) * ‖v (k + 1) - xStar‖ ^ 2 ≤
      -α * ((γt1 / 2) * ‖v (k + 1) - xStar‖ ^ 2) := by
    have hle := nonStrongGammaTilde_sub_le hL.le hk
    have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle zero_le_two)
      (sq_nonneg ‖v (k + 1) - xStar‖)
    linarith
  have hI2 : (γt / 2) * (‖v (k + 1) - xStar‖ ^ 2 - ‖v k - xStar‖ ^ 2) =
      -α * ⟪gradf (x (k + 1)), v (k + 1) - xStar⟫_ℝ - (γt / 2) * ‖v (k + 1) - v k‖ ^ 2 := by
    have hsq : ‖v k - xStar‖ ^ 2 =
        ‖v (k + 1) - xStar‖ ^ 2 - 2 * ⟪v (k + 1) - xStar, v (k + 1) - v k⟫_ℝ +
          ‖v (k + 1) - v k‖ ^ 2 := by
      have hsub : v k - xStar = (v (k + 1) - xStar) - (v (k + 1) - v k) := by abel
      rw [hsub, norm_sub_sq_real]
    have hv_diff : v (k + 1) - v k = -(α / γt) • gradf (x (k + 1)) := by
      have h := congrArg (α • ·) hstep.2
      rw [smul_smul, mul_inv_cancel₀ hα_ne, one_smul] at h
      rw [h, neg_smul, smul_neg, smul_smul, ← div_eq_mul_inv, ← neg_smul]
    have hin : γt * ⟪v (k + 1) - xStar, v (k + 1) - v k⟫_ℝ =
        -α * ⟪gradf (x (k + 1)), v (k + 1) - xStar⟫_ℝ := by
      rw [hv_diff, real_inner_smul_right, real_inner_comm (v (k + 1) - xStar) (gradf (x (k + 1)))]
      have hmul : γt * -(α / γt) = -α := by field_simp
      rw [← mul_assoc, hmul]
    rw [hsq]
    have hprod : γt / 2 * (2 * ⟪v (k + 1) - xStar, v (k + 1) - v k⟫_ℝ) =
        -α * ⟪gradf (x (k + 1)), v (k + 1) - xStar⟫_ℝ := by
      calc γt / 2 * (2 * ⟪v (k + 1) - xStar, v (k + 1) - v k⟫_ℝ)
          = γt * ⟪v (k + 1) - xStar, v (k + 1) - v k⟫_ℝ := by ring
        _ = -α * ⟪gradf (x (k + 1)), v (k + 1) - xStar⟫_ℝ := hin
    calc γt / 2 * (‖v (k + 1) - xStar‖ ^ 2 -
          (‖v (k + 1) - xStar‖ ^ 2 - 2 * ⟪v (k + 1) - xStar, v (k + 1) - v k⟫_ℝ +
            ‖v (k + 1) - v k‖ ^ 2))
        = γt / 2 * (2 * ⟪v (k + 1) - xStar, v (k + 1) - v k⟫_ℝ) -
            γt / 2 * ‖v (k + 1) - v k‖ ^ 2 := by ring
      _ = -α * ⟪gradf (x (k + 1)), v (k + 1) - xStar⟫_ℝ - γt / 2 * ‖v (k + 1) - v k‖ ^ 2 := by
          rw [hprod]
  have hI1 : f (x (k + 1)) - f (x k) ≤
      ⟪gradf (x (k + 1)), x (k + 1) - x k⟫_ℝ -
        (1 / (2 * L)) * ‖gradf (x (k + 1)) - gradf (x k)‖ ^ 2 := by
    have hbd := div_two_mul_norm_grad_sub_sq_le_bregmanDivergence hL hf hsmooth (x (k + 1)) (x k)
    rw [bregmanDivergence_eq_sub_inner (hsmooth.hasFDerivAt (x (k + 1))) (x k)] at hbd
    have hin : ⟪gradf (x (k + 1)), x k - x (k + 1)⟫_ℝ =
        -⟪gradf (x (k + 1)), x (k + 1) - x k⟫_ℝ := by
      rw [show x k - x (k + 1) = -(x (k + 1) - x k) by abel, inner_neg_right]
    linarith
  have hx_diff : x (k + 1) - x k = α • (v k - x (k + 1) - β • gradf (x k)) := by
    have h := congrArg (α • ·) hstep.1
    rwa [smul_smul, mul_inv_cancel₀ hα_ne, one_smul] at h
  have hdecomp : v k - x (k + 1) - β • gradf (x k) =
      ((v (k + 1) - xStar) - (x (k + 1) - xStar)) + (v k - v (k + 1)) -
        β • gradf (x (k + 1)) + β • (gradf (x (k + 1)) - gradf (x k)) := by
    rw [smul_sub]
    abel
  have hgrad_x : ⟪gradf (x (k + 1)), x (k + 1) - x k⟫_ℝ =
      α * ⟪gradf (x (k + 1)), v (k + 1) - xStar⟫_ℝ -
        α * ⟪gradf (x (k + 1)), x (k + 1) - xStar⟫_ℝ +
        α * ⟪gradf (x (k + 1)), v k - v (k + 1)⟫_ℝ -
        (α * β) * ‖gradf (x (k + 1))‖ ^ 2 +
        (α * β) * ⟪gradf (x (k + 1)), gradf (x (k + 1)) - gradf (x k)⟫_ℝ := by
    rw [hx_diff, hdecomp, real_inner_smul_right, inner_add_right, inner_sub_right,
      inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have hconv : f (x (k + 1)) - f xStar ≤ ⟪gradf (x (k + 1)), x (k + 1) - xStar⟫_ℝ := by
    have htan := hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (x (k + 1))) xStar
    have hin : ⟪gradf (x (k + 1)), xStar - x (k + 1)⟫_ℝ =
        -⟪gradf (x (k + 1)), x (k + 1) - xStar⟫_ℝ := by
      rw [show xStar - x (k + 1) = -(x (k + 1) - xStar) by abel, inner_neg_right]
    linarith
  have hcs_v : α * ⟪gradf (x (k + 1)), v k - v (k + 1)⟫_ℝ ≤
      (1 / (2 * L)) * ‖gradf (x (k + 1))‖ ^ 2 +
        ((α ^ 2 * L) / 2) * ‖v (k + 1) - v k‖ ^ 2 := by
    have hsq_nn : 0 ≤ (Real.sqrt L⁻¹ * ‖gradf (x (k + 1))‖ -
        α * Real.sqrt L * ‖v (k + 1) - v k‖) ^ 2 := sq_nonneg _
    have hL_ne : L ≠ 0 := hL.ne'
    have hrt : Real.sqrt L⁻¹ * Real.sqrt L = 1 := by
      rw [← Real.sqrt_mul (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL_ne, Real.sqrt_one]
    have hquad : 2 * (α * (‖gradf (x (k + 1))‖ * ‖v (k + 1) - v k‖)) ≤
        L⁻¹ * ‖gradf (x (k + 1))‖ ^ 2 + α ^ 2 * L * ‖v (k + 1) - v k‖ ^ 2 := by
      have hexp : (Real.sqrt L⁻¹ * ‖gradf (x (k + 1))‖ -
          α * Real.sqrt L * ‖v (k + 1) - v k‖) ^ 2 =
          (Real.sqrt L⁻¹) ^ 2 * ‖gradf (x (k + 1))‖ ^ 2 -
            2 * (α * (Real.sqrt L⁻¹ * Real.sqrt L) *
              (‖gradf (x (k + 1))‖ * ‖v (k + 1) - v k‖)) +
            α ^ 2 * (Real.sqrt L) ^ 2 * ‖v (k + 1) - v k‖ ^ 2 := by ring
      rw [hexp, Real.sq_sqrt (inv_nonneg.mpr hL.le), Real.sq_sqrt hL.le, hrt] at hsq_nn
      linarith
    have hcs := mul_le_mul_of_nonneg_left
      ((real_inner_le_norm (gradf (x (k + 1))) (v k - v (k + 1))).trans_eq
        (by rw [norm_sub_rev (v k) (v (k + 1))])) hα_pos.le
    have hdivL : L⁻¹ / 2 = 1 / (2 * L) := by
      field_simp
    calc α * ⟪gradf (x (k + 1)), v k - v (k + 1)⟫_ℝ
        ≤ α * (‖gradf (x (k + 1))‖ * ‖v (k + 1) - v k‖) := hcs
      _ ≤ (L⁻¹ / 2) * ‖gradf (x (k + 1))‖ ^ 2 + ((α ^ 2 * L) / 2) * ‖v (k + 1) - v k‖ ^ 2 := by
          linarith
      _ = (1 / (2 * L)) * ‖gradf (x (k + 1))‖ ^ 2 +
            ((α ^ 2 * L) / 2) * ‖v (k + 1) - v k‖ ^ 2 := by rw [hdivL]
  have hgrad_id : (α * β) * ⟪gradf (x (k + 1)), gradf (x (k + 1)) - gradf (x k)⟫_ℝ =
      (1 / (2 * L)) * ‖gradf (x (k + 1))‖ ^ 2 +
        (1 / (2 * L)) * ‖gradf (x (k + 1)) - gradf (x k)‖ ^ 2 -
        (1 / (2 * L)) * ‖gradf (x k)‖ ^ 2 := by
    have h2 : 2 * ⟪gradf (x (k + 1)), gradf (x (k + 1)) - gradf (x k)⟫_ℝ =
        ‖gradf (x (k + 1))‖ ^ 2 + ‖gradf (x (k + 1)) - gradf (x k)‖ ^ 2 -
          ‖gradf (x k)‖ ^ 2 := by
      have hns := norm_sub_sq_real (gradf (x (k + 1))) (gradf (x k))
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    rw [hαβ]
    have halg : 1 / L * ⟪gradf (x (k + 1)), gradf (x (k + 1)) - gradf (x k)⟫_ℝ =
        (1 / (2 * L)) * (2 * ⟪gradf (x (k + 1)), gradf (x (k + 1)) - gradf (x k)⟫_ℝ) := by
      ring
    rw [halg, h2]
    ring
  have hγ_le : α ^ 2 * L ≤ γt := by
    have hlt := nonStrongGamma_lt_nonStrongGammaTilde hL hk
    rw [nonStrongGamma_def] at hlt
    exact hlt.le
  have hv_drop : 0 ≤ (γt / 2 - (α ^ 2 * L) / 2) * ‖v (k + 1) - v k‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hg0_drop : 0 ≤ (1 / (2 * L)) * ‖gradf (x k)‖ ^ 2 := by positivity
  have hα_conv : -α * ⟪gradf (x (k + 1)), x (k + 1) - xStar⟫_ℝ ≤
      -α * (f (x (k + 1)) - f xStar) :=
    mul_le_mul_of_nonpos_left hconv (by linarith : -α ≤ 0)
  have hrewrite : -(α * β) * ‖gradf (x (k + 1))‖ ^ 2 =
      -2 * ((1 / (2 * L)) * ‖gradf (x (k + 1))‖ ^ 2) := by
    rw [hαβ]
    ring
  rw [hnagLyapunov_def, hnagLyapunov_def]
  have hsum_step : (f (x (k + 1)) - f (x k)) +
      (γt / 2) * (‖v (k + 1) - xStar‖ ^ 2 - ‖v k - xStar‖ ^ 2) ≤
      -α * (f (x (k + 1)) - f xStar) := by
    have hv_drop' : (α ^ 2 * L) / 2 * ‖v (k + 1) - v k‖ ^ 2 ≤
        (γt / 2) * ‖v (k + 1) - v k‖ ^ 2 := by
      linarith
    linarith
  have hsum_split :
      (f (x (k + 1)) - f xStar + γt1 / 2 * ‖v (k + 1) - xStar‖ ^ 2) -
        (f (x k) - f xStar + γt / 2 * ‖v k - xStar‖ ^ 2) =
      (f (x (k + 1)) - f (x k)) +
        (γt / 2) * (‖v (k + 1) - xStar‖ ^ 2 - ‖v k - xStar‖ ^ 2) +
        ((γt1 - γt) / 2) * ‖v (k + 1) - xStar‖ ^ 2 := by ring
  have hrhs : -α * (f (x (k + 1)) - f xStar + γt1 / 2 * ‖v (k + 1) - xStar‖ ^ 2) =
      -α * (f (x (k + 1)) - f xStar) + -α * ((γt1 / 2) * ‖v (k + 1) - xStar‖ ^ 2) := by ring
  rw [hsum_split, hrhs]
  exact add_le_add hsum_step hI3

/-- One-step contractive decay of the HNAG Lyapunov energy for `k ≥ 1` and `0 < L`:
`hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1)) ≤`
`(1 / (1 + nonStrongAlpha k)) * hnagLyapunov f xStar (x k) (v k) (nonStrongGammaTilde L k)`. -/
theorem hnag_one_step_descent {L : ℝ} (hL : 0 < L) {f : E → ℝ} {gradf : E → E}
    {xStar : E} (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {x v : ℕ → E} {k : ℕ} (hk : 1 ≤ k) (hstep : IsHNAGStep L gradf x v k) :
    hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1)) ≤
      (1 / (1 + nonStrongAlpha k)) *
        hnagLyapunov f xStar (x k) (v k) (nonStrongGammaTilde L k) := by
  have hdiff := hnag_one_step_lyapunov_diff_le hL hf hsmooth (xStar := xStar) hk hstep
  have h1α : 0 < 1 + nonStrongAlpha k := one_add_nonStrongAlpha_pos k
  have hmul : (1 + nonStrongAlpha k) *
      hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1)) ≤
      hnagLyapunov f xStar (x k) (v k) (nonStrongGammaTilde L k) := by linarith
  calc hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1))
      ≤ hnagLyapunov f xStar (x k) (v k) (nonStrongGammaTilde L k) / (1 + nonStrongAlpha k) :=
        (le_div_iff₀' h1α).mpr hmul
    _ = (1 / (1 + nonStrongAlpha k)) *
          hnagLyapunov f xStar (x k) (v k) (nonStrongGammaTilde L k) := by ring

/-- **Global `O(1 / k ^ 2)` convergence theorem for the HNAG scheme**: for `(x, v)` satisfying
`IsHNAGStep` for every `j ∈ Finset.Icc 1 k`,
`hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1)) ≤`
`(∏ j ∈ Finset.Icc 1 k, 1 / (1 + nonStrongAlpha j)) *`
`hnagLyapunov f xStar (x 1) (v 1) (nonStrongGammaTilde L 1)`
`= (6 / ((k + 3) * (k + 2))) * hnagLyapunov f xStar (x 1) (v 1) (2 * L)`. -/
theorem hnag_convergence_rate {L : ℝ} (hL : 0 < L) {f : E → ℝ} {gradf : E → E}
    {xStar : E} (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {x v : ℕ → E} (hsteps : ∀ j : ℕ, 1 ≤ j → IsHNAGStep L gradf x v j) (k : ℕ) :
    hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1)) ≤
        (∏ j ∈ Finset.Icc 1 k, 1 / (1 + nonStrongAlpha j)) *
          hnagLyapunov f xStar (x 1) (v 1) (nonStrongGammaTilde L 1) ∧
      (∏ j ∈ Finset.Icc 1 k, 1 / (1 + nonStrongAlpha j)) *
          hnagLyapunov f xStar (x 1) (v 1) (nonStrongGammaTilde L 1) =
        (6 / (((k : ℝ) + 3) * ((k : ℝ) + 2))) *
          hnagLyapunov f xStar (x 1) (v 1) (2 * L) := by
  have hprod_bound : hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1)) ≤
      (∏ j ∈ Finset.Icc 1 k, 1 / (1 + nonStrongAlpha j)) *
        hnagLyapunov f xStar (x 1) (v 1) (nonStrongGammaTilde L 1) := by
    induction k with
    | zero =>
      simp
    | succ m ih =>
      have hmem : m + 1 ∉ Finset.Icc 1 m := by simp
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.prod_insert hmem, mul_assoc]
      have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
      have hstep := hnag_one_step_descent hL hf hsmooth (xStar := xStar) hm1 (hsteps (m + 1) hm1)
      have hfac : 0 ≤ 1 / (1 + nonStrongAlpha (m + 1)) :=
        one_div_nonneg.mpr (one_add_nonStrongAlpha_pos (m + 1)).le
      exact hstep.trans (mul_le_mul_of_nonneg_left ih hfac)
  refine ⟨hprod_bound, ?_⟩
  rw [prod_one_div_one_add_nonStrongAlpha k, nonStrongGammaTilde_one]

/-- **Global `O(1 / k ^ 2)` objective and Lyapunov convergence for the two-variable `AOR-HB-0`
method**: for any `(x, y)` satisfying `IsAORHB0TwoVarStep L gradf x y j` for all `j : ℕ`, with
`v j := y j + nonStrongBeta L j • gradf (x j)` (where `v 1 = v 0`),
`f (x (k + 1)) - f xStar ≤ (6 / ((k + 3) * (k + 2))) * (f (x 1) - f xStar + L * ‖v 0 - xStar‖ ^ 2)`.
In particular, when `y 0 = x 0`, `x 1 = x 0` and the right-hand side evaluates directly at
`(x 0, y 0)`. -/
theorem aorhb0_twoVar_convergence_rate {L : ℝ} (hL : 0 < L) {f : E → ℝ} {gradf : E → E}
    {xStar : E} (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {x y : ℕ → E} (hsteps : ∀ j : ℕ, IsAORHB0TwoVarStep L gradf x y j) (k : ℕ) :
    let v : ℕ → E := fun j ↦ y j + nonStrongBeta L j • gradf (x j)
    hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1)) ≤
        (6 / (((k : ℝ) + 3) * ((k : ℝ) + 2))) *
          (f (x 1) - f xStar + L * ‖v 0 - xStar‖ ^ 2) ∧
      f (x (k + 1)) - f xStar ≤
        (6 / (((k : ℝ) + 3) * ((k : ℝ) + 2))) *
          (f (x 1) - f xStar + L * ‖v 0 - xStar‖ ^ 2) := by
  intro v
  have hnag_steps : ∀ j : ℕ, 1 ≤ j → IsHNAGStep L gradf x v j := fun j hj ↦
    (isAORHB0TwoVarStep_iff_isHNAGStep hL.ne' gradf x y hj).mp (hsteps j)
  have hv1 : v 1 = v 0 := aorhb0TwoVarStep_zero_v_eq hL.ne' (hsteps 0)
  have hrate := hnag_convergence_rate hL hf hsmooth (xStar := xStar) hnag_steps k
  have hlyap : hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1)) ≤
      (6 / (((k : ℝ) + 3) * ((k : ℝ) + 2))) *
        (f (x 1) - f xStar + L * ‖v 0 - xStar‖ ^ 2) := by
    have hE1 : hnagLyapunov f xStar (x 1) (v 1) (2 * L) =
        f (x 1) - f xStar + L * ‖v 0 - xStar‖ ^ 2 := by
      rw [hnagLyapunov_def, hv1]
      ring
    rw [← hE1]
    exact hrate.1.trans_eq hrate.2
  have hγ_nn : 0 ≤ nonStrongGammaTilde L (k + 1) :=
    (nonStrongGammaTilde_pos hL (Nat.le_add_left 1 k)).le
  have hobj : f (x (k + 1)) - f xStar ≤
      hnagLyapunov f xStar (x (k + 1)) (v (k + 1)) (nonStrongGammaTilde L (k + 1)) := by
    rw [hnagLyapunov_def]
    linarith [show 0 ≤ (nonStrongGammaTilde L (k + 1) / 2) * ‖v (k + 1) - xStar‖ ^ 2 by
      positivity]
  exact ⟨hlyap, hobj.trans hlyap⟩

/-- **Global `O(1 / k ^ 2)` convergence rate for the three-term `AOR-HB-0` recurrence**: if `x`
satisfies `IsAORHB0RecurrenceStep L gradf x (j + 1)` for all `j : ℕ`, then with companion
variables `y j = aorhb0CompanionY x j` and `v₁ = y 1 + (1 / L) • gradf (x 1)`,
`f (x (k + 1)) - f xStar ≤ (6 / ((k + 3) * (k + 2))) * (f (x 1) - f xStar + L * ‖v₁ - xStar‖ ^ 2)`
for all `k : ℕ`. -/
theorem aorhb0_recurrence_convergence_rate {L : ℝ} (hL : 0 < L) {f : E → ℝ} {gradf : E → E}
    {xStar : E} (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {x : ℕ → E} (hrec : ∀ j : ℕ, IsAORHB0RecurrenceStep L gradf x (j + 1)) (k : ℕ) :
    let v₁ : E := aorhb0CompanionY x 1 + nonStrongBeta L 1 • gradf (x 1)
    f (x (k + 1)) - f xStar ≤
      (6 / (((k : ℝ) + 3) * ((k : ℝ) + 2))) *
        (f (x 1) - f xStar + L * ‖v₁ - xStar‖ ^ 2) := by
  intro v₁
  have htwo : ∀ j : ℕ, IsAORHB0TwoVarStep L gradf x (aorhb0CompanionY x) j := fun j ↦
    isAORHB0Recurrence_implies_twoVarStep hL.ne' (hrec j)
  have hrate := aorhb0_twoVar_convergence_rate hL hf hsmooth (xStar := xStar) htwo k
  have hv1 : aorhb0CompanionY x 0 + nonStrongBeta L 0 • gradf (x 0) = v₁ :=
    (aorhb0TwoVarStep_zero_v_eq hL.ne' (htwo 0)).symm
  simpa only [hv1] using hrate.2

/-- Bregman-divergence variant of `aorhb0_recurrence_convergence_rate` for a stationary point
`gradf xStar = 0` and initial condition `x 1 = x 0` (matching `(x₁, v₁) = (x₀, v₀)`). -/
theorem aorhb0_recurrence_convergence_rate_of_grad_eq_zero {L : ℝ} (hL : 0 < L)
    {f : E → ℝ} {gradf : E → E} {xStar : E} (hf : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hxStar : gradf xStar = 0)
    {x : ℕ → E} (hx1 : x 1 = x 0)
    (hrec : ∀ j : ℕ, IsAORHB0RecurrenceStep L gradf x (j + 1)) (k : ℕ) :
    let v₀ : E := aorhb0CompanionY x 0 + nonStrongBeta L 0 • gradf (x 0)
    bregmanDivergence f (x (k + 1)) xStar ≤
      (6 / (((k : ℝ) + 3) * ((k : ℝ) + 2))) *
        (bregmanDivergence f (x 0) xStar + L * ‖v₀ - xStar‖ ^ 2) := by
  intro v₀
  have htwo : ∀ j : ℕ, IsAORHB0TwoVarStep L gradf x (aorhb0CompanionY x) j := fun j ↦
    isAORHB0Recurrence_implies_twoVarStep hL.ne' (hrec j)
  have hrate := (aorhb0_twoVar_convergence_rate hL hf hsmooth (xStar := xStar) htwo k).2
  rw [bregmanDivergence_eq_sub_of_grad_eq_zero (hsmooth.hasFDerivAt xStar) hxStar,
    bregmanDivergence_eq_sub_of_grad_eq_zero (hsmooth.hasFDerivAt xStar) hxStar]
  simpa only [hx1] using hrate

end DiscreteConvergence

/-! ### Non-vacuity witnesses on nontrivial inner product spaces -/

section Witnesses

/-- Non-vacuity witness for continuous-time HNAG Lyapunov decay on any nontrivial real inner
product space `E`: `f x = (1 / 2) * ‖x‖ ^ 2`, `x t = Real.exp (-2 * t) • x₀`,
`v t = (Real.exp (-t) + 1) • x₀`, `β t = Real.exp t + 1 + Real.exp (2 * t)`,
`γ̃ t = Real.exp (-t)`, and `γDot t = -Real.exp (-t)`. -/
theorem exists_nontrivial_hnagFlow_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ) (gradf : E → E) (xStar : E) (x v : ℝ → E) (β γTilde γDot : ℝ → ℝ),
      ConvexOn ℝ univ f ∧ (∀ z : E, HasFDerivAt f (innerSL ℝ (gradf z)) z) ∧
      x 0 ≠ xStar ∧ (∀ t ≥ (0 : ℝ), 0 ≤ β t ∧ γTilde t ≠ 0 ∧ γDot t ≤ -γTilde t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt x (v t - x t - β t • gradf (x t)) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt v (-(γTilde t)⁻¹ • gradf (x t)) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt γTilde (γDot t) t) ∧
      ∀ t ≥ (0 : ℝ), hnagLyapunov f xStar (x t) (v t) (γTilde t) ≤
        Real.exp (-t) * hnagLyapunov f xStar (x 0) (v 0) (γTilde 0) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let f : E → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
  let gradf : E → E := fun z ↦ z
  have hf_conv : ConvexOn ℝ univ f := by
    have hsc : StrongConvexOn univ 1 f := by
      refine (strongConvexOn_univ_iff_bregmanDivergence_ge (f := f) (g := gradf)
        fun z ↦ ?_).mpr fun a b ↦ ?_
      · simpa [f, gradf, one_div] using hasFDerivAt_half_norm_sq z
      · rw [bregmanDivergence_half_norm_sq, norm_sub_rev]
    exact hsc.convexOn (fun _ ↦ by positivity)
  have hfg : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradf z)) z := fun z ↦ by
    simpa [f, gradf, one_div] using hasFDerivAt_half_norm_sq z
  let x : ℝ → E := fun t ↦ Real.exp (-2 * t) • x₀
  let v : ℝ → E := fun t ↦ (Real.exp (-t) + 1) • x₀
  let β : ℝ → ℝ := fun t ↦ Real.exp t + 1 + Real.exp (2 * t)
  let γTilde : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let γDot : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  have hβ_nn : ∀ t ≥ (0 : ℝ), 0 ≤ β t := fun t _ ↦ by
    dsimp [β]
    positivity
  have hγ_ne : ∀ t ≥ (0 : ℝ), γTilde t ≠ 0 := fun t _ ↦ (Real.exp_pos (-t)).ne'
  have hγ_dot : ∀ t ≥ (0 : ℝ), γDot t ≤ -γTilde t := fun t _ ↦ by
    dsimp [γTilde, γDot]
    linarith
  have hx_d : ∀ t ≥ (0 : ℝ), HasDerivAt x (v t - x t - β t • gradf (x t)) t := by
    intro t _
    have hderiv_s : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * t)) t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      simpa [mul_comm] using h1.exp
    refine (hderiv_s.smul_const x₀).congr_deriv ?_
    dsimp [x, v, β, gradf]
    have hexp1 : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp2 : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [smul_smul, show (Real.exp t + 1 + Real.exp (2 * t)) * Real.exp (-2 * t) =
        Real.exp (-t) + Real.exp (-2 * t) + 1 by
      rw [add_mul, add_mul, one_mul, hexp1, hexp2]]
    module
  have hv_d : ∀ t ≥ (0 : ℝ), HasDerivAt v (-(γTilde t)⁻¹ • gradf (x t)) t := by
    intro t _
    have hderiv_s : HasDerivAt (fun r : ℝ ↦ Real.exp (-r) + 1) (-Real.exp (-t)) t := by
      have h1 : HasDerivAt (fun r : ℝ ↦ -r) (-1) t := (hasDerivAt_id t).neg
      simpa using (h1.exp).add_const (1 : ℝ)
    refine (hderiv_s.smul_const x₀).congr_deriv ?_
    dsimp [x, γTilde, gradf]
    have hinv : (Real.exp (-t))⁻¹ * Real.exp (-2 * t) = Real.exp (-t) := by
      rw [← Real.exp_neg, neg_neg, ← Real.exp_add]
      congr 1
      ring
    rw [smul_smul]
    congr 1
    rw [neg_mul, hinv]
  have hγ_d : ∀ t ≥ (0 : ℝ), HasDerivAt γTilde (γDot t) t := by
    intro t _
    have h1 : HasDerivAt (fun r : ℝ ↦ -r) (-1) t := (hasDerivAt_id t).neg
    simpa [γTilde, γDot] using h1.exp
  refine ⟨f, gradf, 0, x, v, β, γTilde, γDot, hf_conv, hfg, by simpa [x],
    fun t ht ↦ ⟨hβ_nn t ht, hγ_ne t ht, hγ_dot t ht⟩, hx_d, hv_d, hγ_d, ?_⟩
  exact hnagFlow_lyapunov_decay (xStar := 0) hf_conv hfg hβ_nn hγ_ne hγ_dot hx_d hv_d hγ_d

/-- Non-vacuity witness for discrete `AOR-HB-0` convergence on any nontrivial real inner product
space `E` (`f x = (1 / 2) * ‖x‖ ^ 2`, `L = 1`, `x₀ = y₀ ≠ 0`, `xStar = 0`). -/
theorem exists_nontrivial_aorhb0_convergence_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ) (gradf : E → E) (xStar x₀ : E) (L : ℝ),
      0 < L ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L f gradf ∧
      IsMinOn f univ xStar ∧ x₀ ≠ xStar ∧
      ∀ k : ℕ,
        let xy := aorhb0TwoVarSeq L gradf x₀ x₀
        let x := fun j ↦ (xy j).1
        let v₀ := x₀ + nonStrongBeta L 0 • gradf x₀
        f (x (k + 1)) - f xStar ≤
          (6 / (((k : ℝ) + 3) * ((k : ℝ) + 2))) *
            (f (x 1) - f xStar + L * ‖v₀ - xStar‖ ^ 2) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let f : E → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
  let gradf : E → E := fun z ↦ z
  have hsc : StrongConvexOn univ 1 f := by
    refine (strongConvexOn_univ_iff_bregmanDivergence_ge (f := f) (g := gradf)
      fun z ↦ ?_).mpr fun a b ↦ ?_
    · simpa [f, gradf, one_div] using hasFDerivAt_half_norm_sq z
    · rw [bregmanDivergence_half_norm_sq, norm_sub_rev]
  have hf_conv : ConvexOn ℝ univ f := hsc.convexOn (fun _ ↦ by positivity)
  have hsmooth : TauCeti.HasLipschitzGrad 1 f gradf := by
    refine ⟨one_pos.le, fun z ↦ ?_, fun a b ↦ ?_⟩
    · simpa [f, gradf, one_div] using hasFDerivAt_half_norm_sq z
    · simp [gradf]
  have hmin : IsMinOn f univ 0 := fun z _ ↦ by
    simp [f]
  refine ⟨f, gradf, 0, x₀, 1, one_pos, hf_conv, hsmooth, hmin, hx₀, fun k ↦ ?_⟩
  have hsteps : ∀ j : ℕ,
      IsAORHB0TwoVarStep 1 gradf (fun m ↦ (aorhb0TwoVarSeq 1 gradf x₀ x₀ m).1)
        (fun m ↦ (aorhb0TwoVarSeq 1 gradf x₀ x₀ m).2) j :=
    aorhb0TwoVarSeq_isAORHB0TwoVarStep 1 gradf x₀ x₀
  have hrate := (aorhb0_twoVar_convergence_rate one_pos hf_conv hsmooth (xStar := 0) hsteps k).2
  exact hrate

end Witnesses

end Papers.arxiv_2406_09772

end

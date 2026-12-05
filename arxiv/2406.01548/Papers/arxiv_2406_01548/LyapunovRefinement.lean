module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadek Belamfedel Alaoui, Adnane Saoud, "How
   to discretize continuous state-action spaces in Q-learning: A symbolic control approach",
   arXiv:2406.01548 (v1), https://arxiv.org/abs/2406.01548. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01548.ApproximationBounds

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Stein Lyapunov Stability of Lipschitz Recurrences and Closed-Loop Controller Refinement

Formalization of the asymptotic Lipschitz-gain stability theorem (Section VI) and symbolic
controller refinement with closed-loop performance guarantees (Section VII) of
`main.tex` (`arXiv:2406.01548v1`) under standard Lean axioms:

1. **Stein discrete Lyapunov stability for the Lipschitz recurrence (Section VI, Eq. (20) &
   repaired Eq. (37))**:
   - Matrix-vector form of the coupled Lipschitz gain recurrence (`lipGainMatrix`,
     `lipTransitionMatrix`, `rewardLipVec`, `qLipVec`, `qLipVec_succ`).
   - Exact rank-1 power formula `lipTransitionMatrix_pow_succ` and spectral-contraction
     equivalence `isSchurStable_lipTransitionMatrix_iff`.
   - Stein discrete-time Lyapunov criterion `isSchurStable_lipTransitionMatrix_of_stein`,
     affine convergence of `(contQLipState, contQLipAction)` to the equilibrium `qLipEq`
     (`qLipEq_fixed`, `qLipVec_tendsto`), uniform upper bounds from zero initialization
     (`contQLip_le_qLipEq_of_zero_init`), and the horizon-independent steady-state error guarantee
     `repaired_thm6_stein_uniform_precision`.
2. **Symbolic controller refinement and closed-loop guarantees (Section VII)**:
   - Piecewise-constant state-feedback controller refinement `refinedController`, together with the
     minimally and maximally optimal symbolic controllers `refinedMinController` and
     `refinedMaxController`.
   - Admissibility and reachable-ball containment `refinedController_enabled`, explicit closed-loop
     trajectory correspondence `refinedController_closedLoop_bridge`, infinite-horizon discounted
     return bracketing `refinedController_return_bounds`, worst-case return lower bound
     `refinedMinController_worstCase_guarantee`, quantitative near-optimality
     `refinedController_suboptimality_bound`, and a complete end-to-end benchmark witness
     `plant2D_refinement_witness` on `plant2DDyn`.

## Main declarations

* Stein stability & uniform precision: `lipGainMatrix`, `lipTransitionMatrix`, `rewardLipVec`,
  `qLipVec`, `qLipVec_succ`, `lipTransitionMatrix_sq`, `lipTransitionMatrix_pow_succ`,
  `isSchurStable_lipTransitionMatrix_iff`, `isSchurStable_lipTransitionMatrix_of_stein`, `qLipEq`,
  `qLipEq_fixed`, `qLipVec_sub_qLipEq`, `qLipVec_tendsto`, `qLipEq_nonneg`,
  `contQLip_le_qLipEq_of_zero_init`, `repaired_thm6_stein_uniform_precision`.
* Controller refinement & closed-loop guarantees: `refinedController`, `refinedMinController`,
  `refinedMaxController`, `contOptValue`, `refinedController_enabled`,
  `refinedController_closedLoop_bridge`, `refinedController_return_bounds`,
  `refinedMinController_worstCase_guarantee`, `refinedController_suboptimality_bound`,
  `plant2D_refinement_witness`.

## Source correspondence

* Section VI, Eq. (20) & repaired Eq. (37): `lipGainMatrix`, `lipTransitionMatrix`, `qLipVec`,
  `qLipVec_succ`, `isSchurStable_lipTransitionMatrix_of_stein`, `qLipEq`, `qLipVec_tendsto`,
  `contQLip_le_qLipEq_of_zero_init`, `repaired_thm6_stein_uniform_precision`.
* Section VII (Controller refinement and closed-loop performance): `refinedController`,
  `refinedMinController`, `refinedMaxController`, `refinedController_enabled`,
  `refinedController_closedLoop_bridge`, `refinedController_return_bounds`,
  `refinedMinController_worstCase_guarantee`, `refinedController_suboptimality_bound`.

## Formalization Notes

* In Section VI (`\label{Eq37}` of `arXiv:2406.01548v1`), the discrete-time Lyapunov matrix
  inequality writes the state-action Lipschitz recurrence matrix as
  $\bigl(\begin{smallmatrix} L_{f\xi} & L_{\mathcal{A}} \\
  L_{f\xi} & L_{\mathcal{A}} \end{smallmatrix}\bigr)$ rather than the actual transition matrix
  $M = \bigl(\begin{smallmatrix} L_{f\xi} & L_{\mathcal{A}} L_{f\xi} \\
  L_{fv} & L_{\mathcal{A}} L_{fv} \end{smallmatrix}\bigr)$ of Eq. (20), whose spectral radius is
  $|L_{f\xi} + L_{\mathcal{A}} L_{fv}|$, and states the steady-state limit of Eq. (20) as
  $[L_{g\xi}, L_{gv}]^\top$ rather than the affine fixed point
  $(I_2 - \gamma M)^{-1} [L_{g\xi}, L_{gv}]^\top$. Here `lipGainMatrix` and
  `lipTransitionMatrix` formalize the exact matrix $\gamma M$, `qLipEq` formalizes
  $(I_2 - \gamma M)^{-1} [L_{g\xi}, L_{gv}]^\top$, `qLipVec_tendsto` proves convergence to
  `qLipEq`, and `repaired_thm6_stein_uniform_precision` establishes the resulting
  horizon-independent discretization error bounds.
-/

@[expose] public section
noncomputable section

open Filter Finset PaperLib
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2406_01548

/-! ### Section VI: Stein Discrete Lyapunov Stability of the Lipschitz Recurrence -/

section SteinLipschitzStability

/-- Gain matrix $M = \begin{pmatrix} L_{f\xi} & L_{\mathcal{A}} L_{f\xi} \\
L_{fv} & L_{\mathcal{A}} L_{fv} \end{pmatrix}$ governing the coupled Lipschitz recurrence. -/
def lipGainMatrix (Lfξ Lfv LA : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Lfξ else LA * Lfξ)
    else (if j = 0 then Lfv else LA * Lfv)

/-- Definitional unfolding of `lipGainMatrix`. -/
theorem lipGainMatrix_def (Lfξ Lfv LA : ℝ) :
    lipGainMatrix Lfξ Lfv LA = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Lfξ else LA * Lfξ)
      else (if j = 0 then Lfv else LA * Lfv) := rfl

/-- Entrywise evaluation of `lipGainMatrix`. -/
@[simp, grind =]
theorem lipGainMatrix_apply (Lfξ Lfv LA : ℝ) (i j : Fin 2) :
    lipGainMatrix Lfξ Lfv LA i j =
      if i = 0 then (if j = 0 then Lfξ else LA * Lfξ)
      else (if j = 0 then Lfv else LA * Lfv) := rfl

/-- Discounted transition matrix $\gamma M$ for the coupled Lipschitz recurrence. -/
def lipTransitionMatrix (γ Lfξ Lfv LA : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  γ • lipGainMatrix Lfξ Lfv LA

/-- Definitional unfolding of `lipTransitionMatrix`. -/
theorem lipTransitionMatrix_def (γ Lfξ Lfv LA : ℝ) :
    lipTransitionMatrix γ Lfξ Lfv LA = γ • lipGainMatrix Lfξ Lfv LA := rfl

/-- Entrywise evaluation of `lipTransitionMatrix`. -/
@[simp, grind =]
theorem lipTransitionMatrix_apply (γ Lfξ Lfv LA : ℝ) (i j : Fin 2) :
    lipTransitionMatrix γ Lfξ Lfv LA i j = γ * lipGainMatrix Lfξ Lfv LA i j := rfl

/-- Stage-reward Lipschitz vector $[L_{g\xi}, L_{gv}]^\top \in \mathbb{R}^2$. -/
def rewardLipVec (Lgξ Lgv : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then Lgξ else Lgv

/-- Definitional unfolding of `rewardLipVec`. -/
theorem rewardLipVec_def (Lgξ Lgv : ℝ) :
    rewardLipVec Lgξ Lgv = fun i ↦ if i = 0 then Lgξ else Lgv := rfl

/-- Entrywise evaluation of `rewardLipVec`. -/
@[simp, grind =]
theorem rewardLipVec_apply (Lgξ Lgv : ℝ) (i : Fin 2) :
    rewardLipVec Lgξ Lgv i = if i = 0 then Lgξ else Lgv := rfl

/-- Two-dimensional vector $[L_\xi^{(k)}, L_v^{(k)}]^\top \in \mathbb{R}^2$ of continuous
Q-iteration Lipschitz constants at step `k`. -/
def qLipVec (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ) (k : ℕ) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k
    else contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k

/-- Definitional unfolding of `qLipVec`. -/
theorem qLipVec_def (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ) (k : ℕ) :
    qLipVec γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k = fun i ↦
      if i = 0 then contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k
      else contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k := rfl

/-- Entrywise evaluation of `qLipVec`. -/
@[simp, grind =]
theorem qLipVec_apply (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ) (k : ℕ) (i : Fin 2) :
    qLipVec γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k i =
      if i = 0 then contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k
      else contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k := rfl

/-- Exact affine matrix-vector recurrence for `qLipVec`:
$q_{\mathrm{Lip}}(k + 1) = (\gamma M) q_{\mathrm{Lip}}(k) + [L_{g\xi}, L_{gv}]^\top$. -/
theorem qLipVec_succ (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ) (k : ℕ) :
    qLipVec γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) =
      lipTransitionMatrix γ Lfξ Lfv LA *ᵥ qLipVec γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
        rewardLipVec Lgξ Lgv := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- Rank-1 square identity for `lipTransitionMatrix`:
$(\gamma M)^2 = \gamma (L_{f\xi} + L_{\mathcal{A}} L_{fv}) \cdot (\gamma M)$. -/
theorem lipTransitionMatrix_sq (γ Lfξ Lfv LA : ℝ) :
    lipTransitionMatrix γ Lfξ Lfv LA * lipTransitionMatrix γ Lfξ Lfv LA =
      (γ * (Lfξ + LA * Lfv)) • lipTransitionMatrix γ Lfξ Lfv LA := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Closed-form positive powers of `lipTransitionMatrix`:
$(\gamma M)^{k + 1} = (\gamma (L_{f\xi} + L_{\mathcal{A}} L_{fv}))^k \cdot (\gamma M)$. -/
theorem lipTransitionMatrix_pow_succ (γ Lfξ Lfv LA : ℝ) (k : ℕ) :
    lipTransitionMatrix γ Lfξ Lfv LA ^ (k + 1) =
      (γ * (Lfξ + LA * Lfv)) ^ k • lipTransitionMatrix γ Lfξ Lfv LA := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, Matrix.smul_mul, lipTransitionMatrix_sq, smul_smul, pow_succ]

/-- `lipTransitionMatrix γ Lfξ Lfv LA` is Schur stable if and only if
$|\gamma (L_{f\xi} + L_{\mathcal{A}} L_{fv})| < 1$. -/
theorem isSchurStable_lipTransitionMatrix_iff (γ Lfξ Lfv LA : ℝ) :
    (lipTransitionMatrix γ Lfξ Lfv LA).IsSchurStable ↔ |γ * (Lfξ + LA * Lfv)| < 1 := by
  set A := lipTransitionMatrix γ Lfξ Lfv LA
  set r := γ * (Lfξ + LA * Lfv)
  rw [Matrix.isSchurStable_iff]
  constructor
  · intro hA
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hγ0 : γ ≠ 0 := fun h ↦ hr0 (by simp [r, h])
      have hsum0 : Lfξ + LA * Lfv ≠ 0 := fun h ↦ hr0 (by simp [r, h])
      have hpow_lim : Tendsto (fun k : ℕ ↦ A ^ (k + 1)) atTop (𝓝 0) :=
        hA.comp (tendsto_add_atTop_nat 1)
      have hr_pow : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) := by
        by_cases hξ : Lfξ ≠ 0
        · have hc : γ * Lfξ ≠ 0 := mul_ne_zero hγ0 hξ
          have h00 : Tendsto (fun k : ℕ ↦ (A ^ (k + 1)) 0 0) atTop (𝓝 0) := by
            have hcont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) := by fun_prop
            exact (hcont.tendsto 0).comp hpow_lim
          have h00' : Tendsto (fun k : ℕ ↦ r ^ k * (γ * Lfξ)) atTop (𝓝 0) :=
            h00.congr fun k ↦ by
              simp [A, r, lipTransitionMatrix_pow_succ]
          have h00'' := h00'.mul_const (γ * Lfξ)⁻¹
          rw [zero_mul] at h00''
          exact h00''.congr fun k ↦ by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
        · have hv : Lfv ≠ 0 := by
            push Not at hξ
            intro hv0
            exact hsum0 (by simp [hξ, hv0])
          have hc : γ * Lfv ≠ 0 := mul_ne_zero hγ0 hv
          have h10 : Tendsto (fun k : ℕ ↦ (A ^ (k + 1)) 1 0) atTop (𝓝 0) := by
            have hcont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) := by fun_prop
            exact (hcont.tendsto 0).comp hpow_lim
          have h10' : Tendsto (fun k : ℕ ↦ r ^ k * (γ * Lfv)) atTop (𝓝 0) :=
            h10.congr fun k ↦ by
              simp [A, r, lipTransitionMatrix_pow_succ]
          have h10'' := h10'.mul_const (γ * Lfv)⁻¹
          rw [zero_mul] at h10''
          exact h10''.congr fun k ↦ by rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
      simpa [Real.norm_eq_abs] using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hr_pow
  · intro hr
    rw [← tendsto_add_atTop_iff_nat 1]
    have hr_pow : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr (by simpa [Real.norm_eq_abs] using hr)
    have hsmul : Tendsto (fun k : ℕ ↦ r ^ k • A) atTop (𝓝 ((0 : ℝ) • A)) :=
      hr_pow.smul_const A
    rw [zero_smul] at hsmul
    exact hsmul.congr fun k ↦ (lipTransitionMatrix_pow_succ γ Lfξ Lfv LA k).symm

/-- Repaired Eq. (37): existence of positive-definite matrices `P, Q` satisfying Stein's
discrete-time Lyapunov equation `Matrix.steinLinearMap (lipTransitionMatrix γ Lfξ Lfv LA) P = Q`
implies that `lipTransitionMatrix γ Lfξ Lfv LA` is Schur stable. -/
theorem isSchurStable_lipTransitionMatrix_of_stein {γ Lfξ Lfv LA : ℝ}
    (hstein : ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧ Q.PosDef ∧
      Matrix.steinLinearMap (lipTransitionMatrix γ Lfξ Lfv LA) P = Q) :
    (lipTransitionMatrix γ Lfξ Lfv LA).IsSchurStable :=
  Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr hstein

/-- Stein's positive-definite Lyapunov equation implies the spectral contraction bound
$|\gamma (L_{f\xi} + L_{\mathcal{A}} L_{fv})| < 1$. -/
theorem abs_mul_add_lt_one_of_stein {γ Lfξ Lfv LA : ℝ}
    (hstein : ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧ Q.PosDef ∧
      Matrix.steinLinearMap (lipTransitionMatrix γ Lfξ Lfv LA) P = Q) :
    |γ * (Lfξ + LA * Lfv)| < 1 :=
  (isSchurStable_lipTransitionMatrix_iff γ Lfξ Lfv LA).mp
    (isSchurStable_lipTransitionMatrix_of_stein hstein)

/-- Equilibrium Lipschitz gain vector $(I_2 - \gamma M)^{-1} [L_{g\xi}, L_{gv}]^\top$ for the
coupled continuous Q-iteration Lipschitz recurrence. -/
def qLipEq (γ Lfξ Lfv LA Lgξ Lgv : ℝ) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then
      ((1 - γ * LA * Lfv) * Lgξ + γ * LA * Lfξ * Lgv) / (1 - γ * (Lfξ + LA * Lfv))
    else
      (γ * Lfv * Lgξ + (1 - γ * Lfξ) * Lgv) / (1 - γ * (Lfξ + LA * Lfv))

/-- Definitional unfolding of `qLipEq`. -/
theorem qLipEq_def (γ Lfξ Lfv LA Lgξ Lgv : ℝ) :
    qLipEq γ Lfξ Lfv LA Lgξ Lgv = fun i ↦
      if i = 0 then
        ((1 - γ * LA * Lfv) * Lgξ + γ * LA * Lfξ * Lgv) / (1 - γ * (Lfξ + LA * Lfv))
      else
        (γ * Lfv * Lgξ + (1 - γ * Lfξ) * Lgv) / (1 - γ * (Lfξ + LA * Lfv)) := rfl

/-- Entrywise evaluation of `qLipEq`. -/
@[simp, grind =]
theorem qLipEq_apply (γ Lfξ Lfv LA Lgξ Lgv : ℝ) (i : Fin 2) :
    qLipEq γ Lfξ Lfv LA Lgξ Lgv i =
      if i = 0 then
        ((1 - γ * LA * Lfv) * Lgξ + γ * LA * Lfξ * Lgv) / (1 - γ * (Lfξ + LA * Lfv))
      else
        (γ * Lfv * Lgξ + (1 - γ * Lfξ) * Lgv) / (1 - γ * (Lfξ + LA * Lfv)) := rfl

/-- Fixed-point identity for `qLipEq`: whenever $\gamma (L_{f\xi} + L_{\mathcal{A}} L_{fv}) \ne 1$,
$(\gamma M) q_{\mathrm{Lip}}^\star + [L_{g\xi}, L_{gv}]^\top = q_{\mathrm{Lip}}^\star$. -/
theorem qLipEq_fixed {γ Lfξ Lfv LA : ℝ} (h : γ * (Lfξ + LA * Lfv) ≠ 1) (Lgξ Lgv : ℝ) :
    lipTransitionMatrix γ Lfξ Lfv LA *ᵥ qLipEq γ Lfξ Lfv LA Lgξ Lgv + rewardLipVec Lgξ Lgv =
      qLipEq γ Lfξ Lfv LA Lgξ Lgv := by
  have hd : 1 - γ * (Lfξ + LA * Lfv) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, lipTransitionMatrix_apply, lipGainMatrix_apply, ↓reduceIte,
      rewardLipVec_apply, qLipEq_apply, one_ne_zero]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, eq_div_iff hd, add_mul,
      div_mul_cancel₀ _ hd]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, lipTransitionMatrix_apply, lipGainMatrix_apply, one_ne_zero, ↓reduceIte,
      rewardLipVec_apply, qLipEq_apply]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, eq_div_iff hd, add_mul,
      div_mul_cancel₀ _ hd]
    ring

/-- Centered error propagation for `qLipVec` relative to `qLipEq`:
$q_{\mathrm{Lip}}(k) - q_{\mathrm{Lip}}^\star =
(\gamma M)^k (q_{\mathrm{Lip}}(0) - q_{\mathrm{Lip}}^\star)$. -/
theorem qLipVec_sub_qLipEq {γ Lfξ Lfv LA : ℝ} (h : γ * (Lfξ + LA * Lfv) ≠ 1)
    (Lgξ Lgv Lξ₀ Lv₀ : ℝ) (k : ℕ) :
    qLipVec γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k - qLipEq γ Lfξ Lfv LA Lgξ Lgv =
      (lipTransitionMatrix γ Lfξ Lfv LA ^ k) *ᵥ
        (qLipVec γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ 0 - qLipEq γ Lfξ Lfv LA Lgξ Lgv) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [qLipVec_succ]
      conv_lhs => rw [← qLipEq_fixed h Lgξ Lgv]
      have hdiff :
          (lipTransitionMatrix γ Lfξ Lfv LA *ᵥ qLipVec γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
            rewardLipVec Lgξ Lgv) -
          (lipTransitionMatrix γ Lfξ Lfv LA *ᵥ qLipEq γ Lfξ Lfv LA Lgξ Lgv +
            rewardLipVec Lgξ Lgv) =
          lipTransitionMatrix γ Lfξ Lfv LA *ᵥ
            (qLipVec γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k - qLipEq γ Lfξ Lfv LA Lgξ Lgv) := by
        rw [Matrix.mulVec_sub]
        abel
      rw [hdiff, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Asymptotic convergence of the continuous Q-iteration Lipschitz constants
$(L_\xi^{(k)}, L_v^{(k)})$ to the equilibrium `qLipEq` whenever `lipTransitionMatrix` is
Schur stable. -/
theorem qLipVec_tendsto {γ Lfξ Lfv LA : ℝ}
    (hA : (lipTransitionMatrix γ Lfξ Lfv LA).IsSchurStable) (Lgξ Lgv Lξ₀ Lv₀ : ℝ) :
    Tendsto (qLipVec γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀) atTop
      (𝓝 (qLipEq γ Lfξ Lfv LA Lgξ Lgv)) := by
  have hr : |γ * (Lfξ + LA * Lfv)| < 1 :=
    (isSchurStable_lipTransitionMatrix_iff γ Lfξ Lfv LA).mp hA
  have hne : γ * (Lfξ + LA * Lfv) ≠ 1 := by linarith [(abs_lt.mp hr).2]
  set x₀ := qLipVec γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ 0 - qLipEq γ Lfξ Lfv LA Lgξ Lgv
  have heq : qLipVec γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ =
      fun k ↦ (lipTransitionMatrix γ Lfξ Lfv LA ^ k) *ᵥ x₀ + qLipEq γ Lfξ Lfv LA Lgξ Lgv := by
    ext k i
    have hk := congr_fun (qLipVec_sub_qLipEq hne Lgξ Lgv Lξ₀ Lv₀ k) i
    simp only [Pi.sub_apply] at hk
    simp only [Pi.add_apply]
    linarith
  rw [heq]
  have hcont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M *ᵥ x₀) := by fun_prop
  have hlim : Tendsto (fun k ↦ (lipTransitionMatrix γ Lfξ Lfv LA ^ k) *ᵥ x₀) atTop (𝓝 0) := by
    have hcomp := (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hA)
    rwa [Matrix.zero_mulVec] at hcomp
  simpa using hlim.add tendsto_const_nhds

/-- Nonnegativity of the equilibrium vector `qLipEq` when all Lipschitz parameters and `γ` are
nonnegative and `lipTransitionMatrix γ Lfξ Lfv LA` is Schur stable. -/
theorem qLipEq_nonneg {γ Lfξ Lfv LA Lgξ Lgv : ℝ}
    (hγ : 0 ≤ γ) (hLfξ : 0 ≤ Lfξ) (hLfv : 0 ≤ Lfv) (hLA : 0 ≤ LA)
    (hLgξ : 0 ≤ Lgξ) (hLgv : 0 ≤ Lgv)
    (hA : (lipTransitionMatrix γ Lfξ Lfv LA).IsSchurStable) :
    0 ≤ qLipEq γ Lfξ Lfv LA Lgξ Lgv 0 ∧ 0 ≤ qLipEq γ Lfξ Lfv LA Lgξ Lgv 1 := by
  have hr : |γ * (Lfξ + LA * Lfv)| < 1 :=
    (isSchurStable_lipTransitionMatrix_iff γ Lfξ Lfv LA).mp hA
  have hlt : γ * (Lfξ + LA * Lfv) < 1 := (abs_lt.mp hr).2
  have hd : 0 < 1 - γ * (Lfξ + LA * Lfv) := sub_pos.mpr hlt
  have h1 : 0 ≤ 1 - γ * LA * Lfv := by
    have : 0 ≤ γ * Lfξ := by positivity
    linarith
  have h2 : 0 ≤ 1 - γ * Lfξ := by
    have : 0 ≤ γ * LA * Lfv := by positivity
    linarith
  simp only [qLipEq_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
  exact ⟨div_nonneg (by positivity) hd.le, div_nonneg (by positivity) hd.le⟩

/-- Uniform global upper bound on zero-initialized continuous Q-iteration Lipschitz constants:
for every `k : ℕ`, `contQLipState ... 0 0 k ≤ qLipEq ... 0` and
`contQLipAction ... 0 0 k ≤ qLipEq ... 1`. -/
theorem contQLip_le_qLipEq_of_zero_init {γ Lfξ Lfv LA Lgξ Lgv : ℝ}
    (hγ : 0 ≤ γ) (hLfξ : 0 ≤ Lfξ) (hLfv : 0 ≤ Lfv) (hLA : 0 ≤ LA)
    (hLgξ : 0 ≤ Lgξ) (hLgv : 0 ≤ Lgv)
    (hA : (lipTransitionMatrix γ Lfξ Lfv LA).IsSchurStable) :
    ∀ k : ℕ,
      contQLipState γ Lfξ Lfv LA Lgξ Lgv 0 0 k ≤ qLipEq γ Lfξ Lfv LA Lgξ Lgv 0 ∧
      contQLipAction γ Lfξ Lfv LA Lgξ Lgv 0 0 k ≤ qLipEq γ Lfξ Lfv LA Lgξ Lgv 1 := by
  have hr : |γ * (Lfξ + LA * Lfv)| < 1 :=
    (isSchurStable_lipTransitionMatrix_iff γ Lfξ Lfv LA).mp hA
  have hne : γ * (Lfξ + LA * Lfv) ≠ 1 := by linarith [(abs_lt.mp hr).2]
  obtain ⟨hq0, hq1⟩ := qLipEq_nonneg hγ hLfξ hLfv hLA hLgξ hLgv hA
  have hfix0 := congr_fun (qLipEq_fixed hne Lgξ Lgv) 0
  have hfix1 := congr_fun (qLipEq_fixed hne Lgξ Lgv) 1
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, lipTransitionMatrix_apply,
    lipGainMatrix_apply, ↓reduceIte, Fin.isValue, rewardLipVec_apply,
    one_ne_zero] at hfix0 hfix1
  intro k
  induction k with
  | zero =>
      simp only [contQLipState_zero, contQLipAction_zero]
      exact ⟨hq0, hq1⟩
  | succ k ih =>
      rw [contQLipState_succ, contQLipAction_succ]
      have hcomb :
          contQLipState γ Lfξ Lfv LA Lgξ Lgv 0 0 k +
            contQLipAction γ Lfξ Lfv LA Lgξ Lgv 0 0 k * LA ≤
          qLipEq γ Lfξ Lfv LA Lgξ Lgv 0 + qLipEq γ Lfξ Lfv LA Lgξ Lgv 1 * LA :=
        add_le_add ih.1 (mul_le_mul_of_nonneg_right ih.2 hLA)
      have hstep0 :
          γ * (contQLipState γ Lfξ Lfv LA Lgξ Lgv 0 0 k +
            contQLipAction γ Lfξ Lfv LA Lgξ Lgv 0 0 k * LA) * Lfξ + Lgξ ≤
          γ * (qLipEq γ Lfξ Lfv LA Lgξ Lgv 0 + qLipEq γ Lfξ Lfv LA Lgξ Lgv 1 * LA) * Lfξ + Lgξ :=
        add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb hγ) hLfξ) Lgξ
      have hstep1 :
          γ * (contQLipState γ Lfξ Lfv LA Lgξ Lgv 0 0 k +
            contQLipAction γ Lfξ Lfv LA Lgξ Lgv 0 0 k * LA) * Lfv + Lgv ≤
          γ * (qLipEq γ Lfξ Lfv LA Lgξ Lgv 0 + qLipEq γ Lfξ Lfv LA Lgξ Lgv 1 * LA) * Lfv + Lgv :=
        add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb hγ) hLfv) Lgv
      refine ⟨hstep0.trans_eq ?_, hstep1.trans_eq ?_⟩
      · convert hfix0 using 1; ring
      · convert hfix1 using 1; ring

variable {n m : ℕ} {ιS ιA : Type*}

/-- Repaired Theorem 6 (Stein discrete Lyapunov stability and horizon-independent uniform
precision): under `0 ≤ γ < 1` and Stein's positive-definite Lyapunov equation
`Matrix.steinLinearMap (lipTransitionMatrix γ Lfξ Lfv LA) P = Q`, the discretization-gap gains
`symQGapState` and `symQGapAction` are uniformly bounded for all `k : ℕ` by
`2 * qLipEq ... 0 / (1 - γ)` and `2 * qLipEq ... 1 / (1 - γ)`, yielding horizon-independent
finite-horizon and infinite-horizon optimal Q-value error bounds. -/
theorem repaired_thm6_stein_uniform_precision [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lfξ Lfv LA Lgξ Lgv η μ γ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hS : IsCompact S) (hAcomp : IsCompact A)
    (hsub : ∀ ξ ∈ S, A_adm ξ ⊆ A) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne_adm : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp_adm : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv)
    (hsubS : ∀ i, cellState i ⊆ S) (hcompS : ∀ i, IsCompact (cellState i))
    (hcompA : ∀ j, IsCompact (cellAction j))
    (hsubA : ∀ i j, ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    (hcenterS : ∀ i, centerState i ∈ cellState i)
    (hcenterA : ∀ j, centerAction j ∈ cellAction j)
    (hradS : ∀ i, ∀ ξ ∈ cellState i, ‖ξ - centerState i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    (hstep_cov :
      ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          ∃ i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1,
            f ξ v ∈ cellState i')
    (hact_cov : ∀ i', ∀ ξ' ∈ cellState i', ∀ v' ∈ A_adm ξ',
      ∃ j' ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i', v' ∈ cellAction j')
    (hη : 0 ≤ η) (hμ : 0 ≤ μ)
    (hstein : ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧ Q.PosDef ∧
      Matrix.steinLinearMap (lipTransitionMatrix γ Lfξ Lfv LA) P = Q) :
    let LξEq := qLipEq γ Lfξ Lfv LA Lgξ Lgv 0
    let LvEq := qLipEq γ Lfξ Lfv LA Lgξ Lgv 1
    (∀ k : ℕ,
      symQGapState γ Lfξ Lfv LA Lgξ Lgv 0 0 0 k ≤ 2 * LξEq / (1 - γ) ∧
      symQGapAction γ Lfξ Lfv LA Lgξ Lgv 0 0 0 k ≤ 2 * LvEq / (1 - γ)) ∧
    (∀ k : ℕ, ∀ i : ιS,
      ∀ j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i},
        |symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩ -
          symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩| ≤
          2 * ((2 * LξEq / (1 - γ)) * η + (2 * LvEq / (1 - γ)) * μ) ∧
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          |contQIter f g A_adm γ (fun _ _ ↦ 0) k ξ v -
            symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩| ≤
            2 * ((2 * LξEq / (1 - γ)) * η + (2 * LvEq / (1 - γ)) * μ) ∧
          |symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩ -
            contQIter f g A_adm γ (fun _ _ ↦ 0) k ξ v| ≤
            2 * ((2 * LξEq / (1 - γ)) * η + (2 * LvEq / (1 - γ)) * μ)) ∧
    (∃ qStar : (Fin n → ℝ) → (Fin m → ℝ) → ℝ,
      (∀ ξ ∈ S, ContinuousOn (fun v ↦ qStar ξ v) (A_adm ξ)) ∧
      (∀ ξ ∈ S, ∃ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ, qStar ξ v' ≤ qStar ξ v) ∧
      (∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
        qStar ξ v = g ξ v + γ * sSup ((fun v' ↦ qStar (f ξ v) v') '' A_adm (f ξ v))) ∧
      (∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        |symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ hγ₀ hγ₁ ⟨i, j⟩ -
          symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ hγ₀ hγ₁ ⟨i, j⟩| ≤
          2 * ((2 * LξEq / (1 - γ)) * η + (2 * LvEq / (1 - γ)) * μ) ∧
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          |qStar ξ v - symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState
              centerAction hE hΔ hγ₀ hγ₁ ⟨i, j⟩| ≤
            (2 * LξEq / (1 - γ)) * η + (2 * LvEq / (1 - γ)) * μ ∧
          |symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ hγ₀ hγ₁ ⟨i, j⟩ - qStar ξ v| ≤
            (2 * LξEq / (1 - γ)) * η + (2 * LvEq / (1 - γ)) * μ)) := by
  intro LξEq LvEq
  have hschur := isSchurStable_lipTransitionMatrix_of_stein hstein
  have hnonneg_eq := qLipEq_nonneg hγ₀ hf.nonneg_state hf.nonneg_action hA.nonneg
    hg.nonneg_state hg.nonneg_action hschur
  have hlip_eq := contQLip_le_qLipEq_of_zero_init hγ₀ hf.nonneg_state hf.nonneg_action hA.nonneg
    hg.nonneg_state hg.nonneg_action hschur
  have hgap_bd : ∀ k : ℕ,
      symQGapState γ Lfξ Lfv LA Lgξ Lgv 0 0 0 k ≤ 2 * LξEq / (1 - γ) ∧
      symQGapAction γ Lfξ Lfv LA Lgξ Lgv 0 0 0 k ≤ 2 * LvEq / (1 - γ) := fun k ↦
    ⟨symQGapState_le_div hγ₀ hγ₁ hnonneg_eq.1 (fun t ↦ (hlip_eq t).1) k,
     symQGapAction_le_div hγ₀ hγ₁ hnonneg_eq.2 (fun t ↦ (hlip_eq t).2) k⟩
  have hcor : ∀ k : ℕ, ∀ i : ιS,
      ∀ j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i},
        |symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩ -
          symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩| ≤
          2 * ((2 * LξEq / (1 - γ)) * η + (2 * LvEq / (1 - γ)) * μ) ∧
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          |contQIter f g A_adm γ (fun _ _ ↦ 0) k ξ v -
            symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩| ≤
            2 * ((2 * LξEq / (1 - γ)) * η + (2 * LvEq / (1 - γ)) * μ) ∧
          |symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩ -
            contQIter f g A_adm γ (fun _ _ ↦ 0) k ξ v| ≤
            2 * ((2 * LξEq / (1 - γ)) * η + (2 * LvEq / (1 - γ)) * μ) := by
    intro k
    exact repaired_cor3_precision hγ₀ hinv hne_adm hcomp_adm hf hA hg
      (isQInitLipschitz_zero S A_adm) hsubS hcompS hcompA hsubA hcenterS hcenterA hradS hradA
      hE hΔ hstep_cov hact_cov
      (isQInitOrdered_zero S cellState cellAction f Lfξ Lfv η μ centerState centerAction)
      (fun _ _ ↦ by norm_num) k hη hμ le_rfl (fun t _ ↦ hgap_bd t) k le_rfl
  have hopt := repaired_thm5_optQGap_bound hγ₀ hγ₁ hS hAcomp hsub hinv hne_adm hcomp_adm hf hA hg
    hsubS hcompS hcompA hsubA hcenterS hcenterA hradS hradA hE hΔ hstep_cov hact_cov
    hη hμ hnonneg_eq.1 hnonneg_eq.2 (fun t ↦ (hlip_eq t).1) (fun t ↦ (hlip_eq t).2)
  exact ⟨hgap_bd, hcor, hopt⟩

end SteinLipschitzStability

/-! ### Section VII: Symbolic Controller Refinement and Closed-Loop Guarantees -/

section ControllerRefinement

variable {n m : ℕ} {ιS ιA : Type*}

/-- Piecewise-constant state-feedback controller $\pi_{\mathrm{ref}}(\xi) =
a_{\mathrm{center}}(\pi(\mathrm{selectCell}(\xi)))$ refined from a stationary symbolic policy
$\pi$. -/
def refinedController (centerAction : ιA → Fin m → ℝ) (selectCell : (Fin n → ℝ) → ιS)
    {E : ιS → Finset ιA} (π : ∀ i : ιS, {j : ιA // j ∈ E i}) (ξ : Fin n → ℝ) : Fin m → ℝ :=
  centerAction (π (selectCell ξ)).1

/-- Definitional unfolding of `refinedController`. -/
theorem refinedController_def (centerAction : ιA → Fin m → ℝ) (selectCell : (Fin n → ℝ) → ιS)
    {E : ιS → Finset ιA} (π : ∀ i : ιS, {j : ιA // j ∈ E i}) (ξ : Fin n → ℝ) :
    refinedController centerAction selectCell π ξ = centerAction (π (selectCell ξ)).1 := rfl

/-- Evaluation formula for `refinedController`. -/
@[simp, grind =]
theorem refinedController_apply (centerAction : ιA → Fin m → ℝ) (selectCell : (Fin n → ℝ) → ιS)
    {E : ιS → Finset ιA} (π : ∀ i : ιS, {j : ιA // j ∈ E i}) (ξ : Fin n → ℝ) :
    refinedController centerAction selectCell π ξ = centerAction (π (selectCell ξ)).1 := rfl

/-- Refined state-feedback controller induced by the minimally optimal symbolic policy
$\underline{\pi}^\star$ (`symMinGreedyPolicy`). -/
def refinedMinController [Fintype ιS] [Fintype ιA]
    (S : Set (Fin n → ℝ)) (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (Lfξ Lfv η μ : ℝ) (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (selectCell : (Fin n → ℝ) → ιS) : (Fin n → ℝ) → Fin m → ℝ :=
  refinedController centerAction selectCell
    (symMinGreedyPolicy S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ
      hγ₀ hγ₁)

/-- Definitional unfolding of `refinedMinController`. -/
theorem refinedMinController_def [Fintype ιS] [Fintype ιA]
    (S : Set (Fin n → ℝ)) (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (Lfξ Lfv η μ : ℝ) (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (selectCell : (Fin n → ℝ) → ιS) :
    refinedMinController S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ
        hγ₀ hγ₁ selectCell =
      refinedController centerAction selectCell
        (symMinGreedyPolicy S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ
          hγ₀ hγ₁) := rfl

/-- Evaluation formula for `refinedMinController`. -/
@[simp, grind =]
theorem refinedMinController_apply [Fintype ιS] [Fintype ιA]
    (S : Set (Fin n → ℝ)) (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (Lfξ Lfv η μ : ℝ) (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (selectCell : (Fin n → ℝ) → ιS) (ξ : Fin n → ℝ) :
    refinedMinController S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ
        hγ₀ hγ₁ selectCell ξ =
      centerAction
        (symMinGreedyPolicy S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ
          hγ₀ hγ₁ (selectCell ξ)).1 := rfl

/-- Refined state-feedback controller induced by the maximally optimal symbolic policy
$\overline{\pi}^\star$ (`symMaxGreedyPolicy`). -/
def refinedMaxController [Fintype ιS] [Fintype ιA]
    (S : Set (Fin n → ℝ)) (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (Lfξ Lfv η μ : ℝ) (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (selectCell : (Fin n → ℝ) → ιS) : (Fin n → ℝ) → Fin m → ℝ :=
  refinedController centerAction selectCell
    (symMaxGreedyPolicy S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ
      hγ₀ hγ₁)

/-- Definitional unfolding of `refinedMaxController`. -/
theorem refinedMaxController_def [Fintype ιS] [Fintype ιA]
    (S : Set (Fin n → ℝ)) (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (Lfξ Lfv η μ : ℝ) (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (selectCell : (Fin n → ℝ) → ιS) :
    refinedMaxController S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ
        hγ₀ hγ₁ selectCell =
      refinedController centerAction selectCell
        (symMaxGreedyPolicy S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ
          hγ₀ hγ₁) := rfl

/-- Evaluation formula for `refinedMaxController`. -/
@[simp, grind =]
theorem refinedMaxController_apply [Fintype ιS] [Fintype ιA]
    (S : Set (Fin n → ℝ)) (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (Lfξ Lfv η μ : ℝ) (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (selectCell : (Fin n → ℝ) → ιS) (ξ : Fin n → ℝ) :
    refinedMaxController S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ
        hγ₀ hγ₁ selectCell ξ =
      centerAction
        (symMaxGreedyPolicy S cellState cellAction f g Lfξ Lfv η μ centerState centerAction hE hΔ
          hγ₀ hγ₁ (selectCell ξ)).1 := rfl

/-- Continuous optimal state value $v^\star(\xi) = \sup_{v \in A} q^\star(\xi, v)$ associated with
an optimal continuous action-value function `qStar`. -/
def contOptValue (A : Set (Fin m → ℝ)) (qStar : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (ξ : Fin n → ℝ) : ℝ :=
  sSup ((fun v ↦ qStar ξ v) '' A)

/-- Definitional unfolding of `contOptValue`. -/
theorem contOptValue_def (A : Set (Fin m → ℝ)) (qStar : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (ξ : Fin n → ℝ) :
    contOptValue A qStar ξ = sSup ((fun v ↦ qStar ξ v) '' A) := rfl

/-- Pointwise evaluation of `contOptValue`. -/
@[simp, grind =]
theorem contOptValue_apply (A : Set (Fin m → ℝ)) (qStar : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (ξ : Fin n → ℝ) :
    contOptValue A qStar ξ = sSup ((fun v ↦ qStar ξ v) '' A) := rfl

/-- One-step admissibility and reachable-ball containment for `refinedController`: at every
$\xi \in S$, the refined action belongs to `enabledInputs S A f ξ` and drives `f ξ (...)` into
`reachBall ... (selectCell ξ) (π (selectCell ξ)).1`. -/
theorem refinedController_enabled [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hsubS : ∀ i, cellState i ⊆ S) (hcenterS : ∀ i, centerState i ∈ cellState i)
    (hcenterA : ∀ j, centerAction j ∈ cellAction j) (hsubA : ∀ j, cellAction j ⊆ A)
    (hradS : ∀ i, ∀ ξ ∈ cellState i, ‖ξ - centerState i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ)
    (selectCell : (Fin n → ℝ) → ιS) (hsel : ∀ ξ ∈ S, ξ ∈ cellState (selectCell ξ))
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i})
    {ξ : Fin n → ℝ} (hξ : ξ ∈ S) :
    refinedController centerAction selectCell π ξ ∈ enabledInputs S A f ξ ∧
      f ξ (refinedController centerAction selectCell π ξ) ∈
        reachBall f Lfξ Lfv η μ centerState centerAction
          (selectCell ξ) (π (selectCell ξ)).1 :=
  mem_enabledInputs_of_mem_symEnabled hf (hsubS (selectCell ξ)) (hcenterS (selectCell ξ))
    (hcenterA (π (selectCell ξ)).1) (hsubA (π (selectCell ξ)).1)
    (hradS (selectCell ξ)) (hradA (π (selectCell ξ)).1)
    (π (selectCell ξ)).2 (hsel ξ hξ)

/-- Closed-loop trajectory correspondence between the continuous plant under
`c₂ := refinedController centerAction selectCell π` and the symbolic abstraction under `π`:
starting from any $\xi_0 \in S$, the continuous trajectory stays in `S`, applies admissible
controls in `A`, forms a closed-loop run of `concreteTransRel S A f`, and induces an admissible
symbolic run $s_t = \mathrm{selectCell}(\xi_t)$ related via `symAltRel S cellState`. -/
theorem refinedController_closedLoop_bridge [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hsubS : ∀ i, cellState i ⊆ S) (hcenterS : ∀ i, centerState i ∈ cellState i)
    (hcenterA : ∀ j, centerAction j ∈ cellAction j) (hsubA : ∀ j, cellAction j ⊆ A)
    (hradS : ∀ i, ∀ ξ ∈ cellState i, ‖ξ - centerState i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ)
    (selectCell : (Fin n → ℝ) → ιS) (hsel : ∀ ξ ∈ S, ξ ∈ cellState (selectCell ξ))
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i})
    {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ S) :
    let c₂ := refinedController centerAction selectCell π
    let ξ : ℕ → Fin n → ℝ := fun t ↦ closedLoopTraj f c₂ t ξ₀
    ∃ s : ℕ → ιS,
      s 0 = selectCell ξ₀ ∧
      (∀ t : ℕ, s t = selectCell (ξ t)) ∧
      (∀ t : ℕ, ξ t ∈ S) ∧
      (∀ t : ℕ, c₂ (ξ t) ∈ A) ∧
      SetRel.IsClosedLoopRun (concreteTransRel S A f) c₂ ξ ∧
      (∀ t : ℕ,
        s (t + 1) ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction (s t) (π (s t)).1) ∧
      SetRel.IsClosedLoopRun
        (symTransRel cellState f Lfξ Lfv η μ centerState centerAction) (fun i ↦ (π i).1) s ∧
      ProbabilityTheory.IsAdmissibleRun
        (symEnabled S f Lfξ Lfv η μ centerState centerAction)
        (symTrans cellState f Lfξ Lfv η μ centerState centerAction) s (fun t ↦ (π (s t)).1) ∧
      (∀ t : ℕ, (s t, ξ t) ∈ symAltRel S cellState) := by
  intro c₂ ξ
  have hen : ∀ x ∈ S, c₂ x ∈ enabledInputs S A f x := fun x hx ↦
    (refinedController_enabled hf hsubS hcenterS hcenterA hsubA hradS hradA selectCell hsel π hx).1
  have hξ_mem : ∀ t : ℕ, ξ t ∈ S := fun t ↦ closedLoopTraj_mem_of_enabled hξ₀ hen t
  have hξ_run : SetRel.IsClosedLoopRun (concreteTransRel S A f) c₂ ξ :=
    fun t ↦ closedLoopTraj_concreteTransRel hξ₀ hen t
  let s : ℕ → ιS := fun t ↦ selectCell (ξ t)
  have hs_step : ∀ t : ℕ,
      s (t + 1) ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction (s t) (π (s t)).1 := by
    intro t
    have hreach :=
      (refinedController_enabled hf hsubS hcenterS hcenterA hsubA hradS hradA selectCell hsel π
        (hξ_mem t)).2
    have hcell : ξ (t + 1) ∈ cellState (s (t + 1)) := hsel (ξ (t + 1)) (hξ_mem (t + 1))
    exact mem_symTrans_iff.mpr ⟨ξ (t + 1), hcell, hreach⟩
  exact ⟨s, rfl, fun _ ↦ rfl, hξ_mem, fun t ↦ (hen (ξ t) (hξ_mem t)).1, hξ_run, hs_step,
    fun t ↦ mem_symTransRel_iff.mpr (hs_step t),
    ProbabilityTheory.isAdmissibleRun_iff.mpr fun t ↦ ⟨(π (s t)).2, hs_step t⟩,
    fun t ↦ mem_symAltRel_iff.mpr ⟨hξ_mem t, hsel (ξ t) (hξ_mem t)⟩⟩

/-- Infinite-horizon discounted return bracketing for `refinedController`: for any stationary
symbolic policy `π` and initial state $\xi_0 \in S$, the closed-loop discounted return
`contDiscountedReturn` is bracketed between `symMinPolicyValue ... (selectCell ξ₀)` and
`symMaxPolicyValue ... (selectCell ξ₀)`. -/
theorem refinedController_return_bounds [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lfξ Lfv Lgξ Lgv η μ γ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hS : IsCompact S) (hAcomp : IsCompact A)
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv)
    (hsubS : ∀ i, cellState i ⊆ S) (hcompS : ∀ i, IsCompact (cellState i))
    (hcompA : ∀ j, IsCompact (cellAction j)) (hsubA : ∀ j, cellAction j ⊆ A)
    (hcenterS : ∀ i, centerState i ∈ cellState i) (hcenterA : ∀ j, centerAction j ∈ cellAction j)
    (hradS : ∀ i, ∀ ξ ∈ cellState i, ‖ξ - centerState i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    (selectCell : (Fin n → ℝ) → ιS) (hsel : ∀ ξ ∈ S, ξ ∈ cellState (selectCell ξ))
    (π : ∀ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i})
    {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ S) :
    let c₂ := refinedController centerAction selectCell π
    let ξ : ℕ → Fin n → ℝ := fun t ↦ closedLoopTraj f c₂ t ξ₀
    let v : ℕ → Fin m → ℝ := fun t ↦ c₂ (ξ t)
    symMinPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hΔ hγ₀ hγ₁ π (selectCell ξ₀) ≤ contDiscountedReturn g γ ξ v ∧
      contDiscountedReturn g γ ξ v ≤
        symMaxPolicyValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
          hΔ hγ₀ hγ₁ π (selectCell ξ₀) := by
  intro c₂ ξ v
  obtain ⟨s, hs₀, hs_eq, hξ_mem, hc₂_adm, _, hs_step, _, _, _⟩ :=
    refinedController_closedLoop_bridge hf hsubS hcenterS hcenterA hsubA hradS hradA
      selectCell hsel π hξ₀
  obtain ⟨Mg, _, hMg⟩ := exists_reward_bound_of_compact hS hAcomp hg
  have hγabs : |γ| < 1 := abs_lt.mpr ⟨by linarith, hγ₁⟩
  have hsum_cont : Summable (fun t : ℕ ↦ γ ^ t * g (ξ t) (v t)) :=
    summable_contDiscountedReturn g hγabs fun t ↦ hMg (ξ t) (hξ_mem t) (v t) (hc₂_adm t)
  have hsum_min : Summable (fun t : ℕ ↦
      γ ^ t * symRewardMin cellState cellAction g (s (0 + t)) (π (s (0 + t))).1) :=
    ProbabilityTheory.summable_ndReturn_policy
      (symEnabled S f Lfξ Lfv η μ centerState centerAction)
      (symRewardMin cellState cellAction g) hγabs π s 0
  have hsum_max : Summable (fun t : ℕ ↦
      γ ^ t * symRewardMax cellState cellAction g (s (0 + t)) (π (s (0 + t))).1) :=
    ProbabilityTheory.summable_ndReturn_policy
      (symEnabled S f Lfξ Lfv η μ centerState centerAction)
      (symRewardMax cellState cellAction g) hγabs π s 0
  have hrew : ∀ t : ℕ,
      symRewardMin cellState cellAction g (s t) (π (s t)).1 ≤ g (ξ t) (v t) ∧
      g (ξ t) (v t) ≤ symRewardMax cellState cellAction g (s t) (π (s t)).1 := by
    intro t
    have hcell_s : ξ t ∈ cellState (s t) := hs_eq t ▸ hsel (ξ t) (hξ_mem t)
    have hact_s : v t ∈ cellAction (π (s t)).1 := by
      dsimp [v, c₂, refinedController]
      rw [← hs_eq t]
      exact hcenterA (π (s t)).1
    exact symRewardMin_le_reward_le_symRewardMax hg (hcompS (s t)) (hcompA (π (s t)).1)
      (hsubS (s t)) (fun _ _ ↦ hsubA (π (s t)).1) hcell_s hact_s
  have htsum_lo :
      ProbabilityTheory.ndReturn (symRewardMin cellState cellAction g) γ s
          (fun t ↦ (π (s t)).1) 0 ≤ contDiscountedReturn g γ ξ v := by
    rw [ProbabilityTheory.ndReturn_def, contDiscountedReturn_def]
    refine hsum_min.tsum_le_tsum (fun t ↦ ?_) hsum_cont
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (hrew t).1 (pow_nonneg hγ₀ t)
  have htsum_hi :
      contDiscountedReturn g γ ξ v ≤
        ProbabilityTheory.ndReturn (symRewardMax cellState cellAction g) γ s
          (fun t ↦ (π (s t)).1) 0 := by
    rw [contDiscountedReturn_def, ProbabilityTheory.ndReturn_def]
    refine hsum_cont.tsum_le_tsum (fun t ↦ ?_) hsum_max
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (hrew t).2 (pow_nonneg hγ₀ t)
  have hpol_lo := ProbabilityTheory.ndMinPolicyValue_le_ndReturn
    (symEnabled S f Lfξ Lfv η μ centerState centerAction)
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
    (symRewardMin cellState cellAction g) hγ₀ hγ₁ π hs_step 0
  have hpol_hi := ProbabilityTheory.ndReturn_le_ndMaxPolicyValue
    (symEnabled S f Lfξ Lfv η μ centerState centerAction)
    (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
    (symRewardMax cellState cellAction g) hγ₀ hγ₁ π hs_step 0
  rw [hs₀] at hpol_lo hpol_hi
  exact ⟨hpol_lo.trans htsum_lo, htsum_hi.trans hpol_hi⟩

/-- Worst-case closed-loop return guarantee for `refinedMinController`: starting from any
$\xi_0 \in S$, the closed-loop return is bounded below by the minimal optimal symbolic value
$\underline{v}^\star(\mathrm{selectCell}(\xi_0))$ and above by
$\overline{v}^\star(\mathrm{selectCell}(\xi_0))$. -/
theorem refinedMinController_worstCase_guarantee [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lfξ Lfv Lgξ Lgv η μ γ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hS : IsCompact S) (hAcomp : IsCompact A)
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv)
    (hsubS : ∀ i, cellState i ⊆ S) (hcompS : ∀ i, IsCompact (cellState i))
    (hcompA : ∀ j, IsCompact (cellAction j)) (hsubA : ∀ j, cellAction j ⊆ A)
    (hcenterS : ∀ i, centerState i ∈ cellState i) (hcenterA : ∀ j, centerAction j ∈ cellAction j)
    (hradS : ∀ i, ∀ ξ ∈ cellState i, ‖ξ - centerState i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    (selectCell : (Fin n → ℝ) → ιS) (hsel : ∀ ξ ∈ S, ξ ∈ cellState (selectCell ξ))
    {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ S) :
    let cMin := refinedMinController S cellState cellAction f g Lfξ Lfv η μ
      centerState centerAction hE hΔ hγ₀ hγ₁ selectCell
    let ξ : ℕ → Fin n → ℝ := fun t ↦ closedLoopTraj f cMin t ξ₀
    let v : ℕ → Fin m → ℝ := fun t ↦ cMin (ξ t)
    symMinOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ hγ₀ hγ₁ (selectCell ξ₀) ≤ contDiscountedReturn g γ ξ v ∧
      contDiscountedReturn g γ ξ v ≤
        symMaxOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
          hE hΔ hγ₀ hγ₁ (selectCell ξ₀) := by
  intro cMin ξ v
  let piMin := symMinGreedyPolicy S cellState cellAction f g Lfξ Lfv η μ
    centerState centerAction hE hΔ hγ₀ hγ₁
  have hret := refinedController_return_bounds hγ₀ hγ₁ hS hAcomp hf hg hsubS hcompS hcompA hsubA
    hcenterS hcenterA hradS hradA hΔ selectCell hsel piMin hξ₀
  have hcor := cor2_symGreedyPolicies S cellState cellAction f g Lfξ Lfv η μ
    centerState centerAction hE hΔ hγ₀ hγ₁
  have hmin_eq : symMinPolicyValue S cellState cellAction f g Lfξ Lfv η μ
      centerState centerAction hΔ hγ₀ hγ₁ piMin (selectCell ξ₀) =
      symMinOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ hγ₀ hγ₁ (selectCell ξ₀) :=
    congr_fun hcor.2.1 (selectCell ξ₀)
  have hmax_le : symMaxPolicyValue S cellState cellAction f g Lfξ Lfv η μ
      centerState centerAction hΔ hγ₀ hγ₁ piMin (selectCell ξ₀) ≤
      symMaxOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ hγ₀ hγ₁ (selectCell ξ₀) :=
    ProbabilityTheory.ndMaxPolicyValue_le_ndMaxOptValue
      (symEnabled S f Lfξ Lfv η μ centerState centerAction) hE
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction) hΔ
      (symRewardMax cellState cellAction g) hγ₀ hγ₁ piMin (selectCell ξ₀)
  exact ⟨hmin_eq ▸ hret.1, hret.2.trans hmax_le⟩

/-- Quantitative suboptimality bound for `refinedMinController` and `refinedMaxController`:
combining Theorem 3 (`thm3_optQValue_sandwich`), Repaired Theorem 5
(`repaired_thm5_optQGap_bound`), Repaired Theorem 6 (`repaired_thm6_stein_uniform_precision`),
and `refinedMinController_worstCase_guarantee`, for any $\xi_0 \in S$, the closed-loop return of
`refinedMinController` lies within
$B := \bigl(\frac{2 L_\xi^\star}{1 - \gamma}\bigr) \eta +
\bigl(\frac{2 L_v^\star}{1 - \gamma}\bigr) \mu$
of the continuous optimal value $v^\star(\xi_0)$, and the closed-loop return of
`refinedMaxController` lies within $B / (1 - \gamma)$ of $v^\star(\xi_0)$. -/
theorem refinedController_suboptimality_bound [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lfξ Lfv Lgξ Lgv η μ γ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hS : IsCompact S) (hAcomp : IsCompact A) (hneA : A.Nonempty)
    (hf : IsDynamicsLipschitz S (fun _ ↦ A) f Lfξ Lfv)
    (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv)
    (hsubS : ∀ i, cellState i ⊆ S) (hcompS : ∀ i, IsCompact (cellState i))
    (hcompA : ∀ j, IsCompact (cellAction j)) (hsubA : ∀ j, cellAction j ⊆ A)
    (hcenterS : ∀ i, centerState i ∈ cellState i) (hcenterA : ∀ j, centerAction j ∈ cellAction j)
    (hradS : ∀ i, ∀ ξ ∈ cellState i, ‖ξ - centerState i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    (hstep_cov :
      ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          ∃ i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1,
            f ξ v ∈ cellState i')
    (hact_cov : ∀ i', ∀ ξ' ∈ cellState i', ∀ v' ∈ A,
      ∃ j' ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i', v' ∈ cellAction j')
    (hη : 0 ≤ η) (hμ : 0 ≤ μ)
    (hstein : ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧ Q.PosDef ∧
      Matrix.steinLinearMap (lipTransitionMatrix γ Lfξ Lfv 0) P = Q)
    (selectCell : (Fin n → ℝ) → ιS) (hsel : ∀ ξ ∈ S, ξ ∈ cellState (selectCell ξ)) :
    let LξEq := qLipEq γ Lfξ Lfv 0 Lgξ Lgv 0
    let LvEq := qLipEq γ Lfξ Lfv 0 Lgξ Lgv 1
    let B := (2 * LξEq / (1 - γ)) * η + (2 * LvEq / (1 - γ)) * μ
    let cMin := refinedMinController S cellState cellAction f g Lfξ Lfv η μ
      centerState centerAction hE hΔ hγ₀ hγ₁ selectCell
    let cMax := refinedMaxController S cellState cellAction f g Lfξ Lfv η μ
      centerState centerAction hE hΔ hγ₀ hγ₁ selectCell
    ∃ qStar : (Fin n → ℝ) → (Fin m → ℝ) → ℝ,
      (∀ ξ ∈ S, ContinuousOn (fun v ↦ qStar ξ v) A) ∧
      (∀ ξ ∈ S, ∀ v ∈ A,
        qStar ξ v = g ξ v + γ * sSup ((fun v' ↦ qStar (f ξ v) v') '' A)) ∧
      (∀ ξ₀ ∈ S,
        |contOptValue A qStar ξ₀ -
          contDiscountedReturn g γ (fun t ↦ closedLoopTraj f cMin t ξ₀)
            (fun t ↦ cMin (closedLoopTraj f cMin t ξ₀))| ≤ B ∧
        |contOptValue A qStar ξ₀ -
          contDiscountedReturn g γ (fun t ↦ closedLoopTraj f cMax t ξ₀)
            (fun t ↦ cMax (closedLoopTraj f cMax t ξ₀))| ≤ B / (1 - γ)) := by
  intro LξEq LvEq B cMin cMax
  have hinv : ∀ ξ ∈ S, ∀ v ∈ A, f ξ v ∈ S := by
    intro ξ hξ v hv
    obtain ⟨j, hj, hvj⟩ := hact_cov (selectCell ξ) ξ (hsel ξ hξ) v hv
    obtain ⟨i', _, hfx⟩ := hstep_cov (selectCell ξ) ⟨j, hj⟩ ξ (hsel ξ hξ) v hvj
    exact hsubS i' hfx
  obtain ⟨_, _, qStar, hcont, hattain, hbell, hopt_gap⟩ :=
    repaired_thm6_stein_uniform_precision (A_adm := fun _ ↦ A)
      hγ₀ hγ₁ hS hAcomp (fun _ _ ↦ Set.Subset.rfl) hinv (fun _ _ ↦ hneA) (fun _ _ ↦ hAcomp)
      hf (isAdmissibleHausdorffLipschitz_const S A) hg hsubS hcompS hcompA
      (fun _ j _ _ ↦ hsubA j) hcenterS hcenterA hradS hradA hE hΔ hstep_cov hact_cov
      hη hμ hstein
  obtain ⟨Mg, hMg_nonneg, hMg⟩ := exists_reward_bound_of_compact hS hAcomp hg
  have hbdd_qStar : ∀ ξ ∈ S, BddAbove ((fun v ↦ qStar ξ v) '' A) :=
    fun ξ hξ ↦ hAcomp.bddAbove_image (hcont ξ hξ)
  have hqStar_bdd : ∃ Mq : ℝ, 0 ≤ Mq ∧ ∀ ξ ∈ S, ∀ v ∈ A, |qStar ξ v| ≤ Mq := by
    by_cases hSne : ∃ ξ₀, ξ₀ ∈ S
    · obtain ⟨ξ₀, hξ₀⟩ := hSne
      obtain ⟨j₀, hj₀⟩ := hE (selectCell ξ₀)
      let qMaxStar := symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ
        centerState centerAction hE hΔ hγ₀ hγ₁
      have hne_idx :
          (Finset.univ : Finset ((i : ιS) × {j : ιA //
            j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i})).Nonempty :=
        ⟨⟨selectCell ξ₀, ⟨j₀, hj₀⟩⟩, Finset.mem_univ _⟩
      let M₀ : ℝ := Finset.univ.sup' hne_idx (fun p ↦ |qMaxStar p|)
      refine ⟨max (M₀ + B) 0, le_max_right _ _, fun ξ hξ v hv ↦ ?_⟩
      obtain ⟨j, hj, hvj⟩ := hact_cov (selectCell ξ) ξ (hsel ξ hξ) v hv
      have h1 := ((hopt_gap (selectCell ξ) ⟨j, hj⟩).2 ξ (hsel ξ hξ) v hvj).1
      have h2 : |qMaxStar ⟨selectCell ξ, ⟨j, hj⟩⟩| ≤ M₀ :=
        Finset.le_sup' (fun p ↦ |qMaxStar p|) (Finset.mem_univ _)
      have habs : |qStar ξ v| ≤ |qStar ξ v - qMaxStar ⟨selectCell ξ, ⟨j, hj⟩⟩| +
          |qMaxStar ⟨selectCell ξ, ⟨j, hj⟩⟩| := by
        simpa using abs_add_le (qStar ξ v - qMaxStar ⟨selectCell ξ, ⟨j, hj⟩⟩)
          (qMaxStar ⟨selectCell ξ, ⟨j, hj⟩⟩)
      exact (by linarith : |qStar ξ v| ≤ M₀ + B).trans (le_max_left _ _)
    · push Not at hSne
      exact ⟨0, le_rfl, fun ξ hξ ↦ False.elim (hSne ξ hξ)⟩
  obtain ⟨Mq, _, hMq⟩ := hqStar_bdd
  have hsand := thm3_optQValue_sandwich_of_bellman
    (S := S) (A := A) (A_adm := fun _ ↦ A) (cellState := cellState) (cellAction := cellAction)
    (f := f) (g := g) (qStar := qStar) (Lfξ := Lfξ) (Lfv := Lfv) (LA := 0)
    (Lgξ := Lgξ) (Lgv := Lgv) (η := η) (μ := μ) (γ := γ)
    (centerState := centerState) (centerAction := centerAction)
    hγ₀ hγ₁ hS hAcomp (fun _ _ ↦ Set.Subset.rfl) hinv (fun _ _ ↦ hneA) (fun _ _ ↦ hAcomp)
    hf (isAdmissibleHausdorffLipschitz_const S A) hg hsubS hcompS
    (fun j ↦ ⟨centerAction j, hcenterA j⟩) hcompA (fun _ j _ _ ↦ hsubA j)
    hE hΔ hstep_cov hact_cov ⟨Mq, hMq⟩ hbell
  let vStar : (Fin n → ℝ) → ℝ := contOptValue A qStar
  have hvStar_bd : ∀ x ∈ S, |vStar x| ≤ Mq := by
    intro x hx
    have hup : vStar x ≤ Mq := csSup_le (hneA.image _)
      (by rintro _ ⟨v, hv, rfl⟩; exact (le_abs_self _).trans (hMq x hx v hv))
    obtain ⟨v₀, hv₀⟩ := hneA
    have hlo : -Mq ≤ vStar x := by
      have h1 : qStar x v₀ ≤ vStar x := le_csSup (hbdd_qStar x hx) ⟨v₀, hv₀, rfl⟩
      have h2 := (neg_le_abs (qStar x v₀)).trans (hMq x hx v₀ hv₀)
      linarith
    exact abs_le.mpr ⟨hlo, hup⟩
  have hschur := isSchurStable_lipTransitionMatrix_of_stein hstein
  have hnonneg_eq := qLipEq_nonneg hγ₀ hf.nonneg_state hf.nonneg_action le_rfl
    hg.nonneg_state hg.nonneg_action hschur
  have hB_nonneg : 0 ≤ B := by
    have h1 : 0 ≤ 2 * LξEq / (1 - γ) :=
      div_nonneg (mul_nonneg (by norm_num) hnonneg_eq.1) (sub_pos.mpr hγ₁).le
    have h2 : 0 ≤ 2 * LvEq / (1 - γ) :=
      div_nonneg (mul_nonneg (by norm_num) hnonneg_eq.2) (sub_pos.mpr hγ₁).le
    exact add_nonneg (mul_nonneg h1 hη) (mul_nonneg h2 hμ)
  have hthm2 := thm2_symOptimalValues S cellState cellAction f g Lfξ Lfv η μ
    centerState centerAction hE hΔ hγ₀ hγ₁
  have hcor2 := cor2_symGreedyPolicies S cellState cellAction f g Lfξ Lfv η μ
    centerState centerAction hE hΔ hγ₀ hγ₁
  have hvStar_min : ∀ x ∈ S, vStar x - B ≤
      symMinOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ hγ₀ hγ₁ (selectCell x) := by
    intro x hx
    obtain ⟨vOpt, hvOpt, hvOpt_max⟩ := hattain x hx
    have hvStar_eq : vStar x = qStar x vOpt := le_antisymm
      (csSup_le (hneA.image _) (by rintro _ ⟨v', hv', rfl⟩; exact hvOpt_max v' hv'))
      (le_csSup (hbdd_qStar x hx) ⟨vOpt, hvOpt, rfl⟩)
    obtain ⟨jOpt, hjOpt, hvOpt_cell⟩ := hact_cov (selectCell x) x (hsel x hx) vOpt hvOpt
    have hgap_lo := ((hopt_gap (selectCell x) ⟨jOpt, hjOpt⟩).2 x (hsel x hx) vOpt hvOpt_cell).2
    have hq_sub : qStar x vOpt - symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ
        centerState centerAction hE hΔ hγ₀ hγ₁ ⟨selectCell x, ⟨jOpt, hjOpt⟩⟩ ≤ B :=
      (le_abs_self _).trans (by rw [abs_sub_comm]; exact hgap_lo)
    have hq_le_v : symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ
        centerState centerAction hE hΔ hγ₀ hγ₁ ⟨selectCell x, ⟨jOpt, hjOpt⟩⟩ ≤
        symMinOptValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
          hE hΔ hγ₀ hγ₁ (selectCell x) := by
      rw [hthm2.2.2.2.2.2.2.2 (selectCell x)]
      exact Finset.le_sup'
        (fun j'' ↦ symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ
          centerState centerAction hE hΔ hγ₀ hγ₁ ⟨selectCell x, j''⟩)
        (Finset.mem_attach _ ⟨jOpt, hjOpt⟩)
    linarith
  have hvStar_step_max : ∀ x ∈ S, vStar x - γ * vStar (f x (cMax x)) ≤ g x (cMax x) + B := by
    intro x hx
    obtain ⟨vOpt, hvOpt, hvOpt_max⟩ := hattain x hx
    have hvStar_eq : vStar x = qStar x vOpt := le_antisymm
      (csSup_le (hneA.image _) (by rintro _ ⟨v', hv', rfl⟩; exact hvOpt_max v' hv'))
      (le_csSup (hbdd_qStar x hx) ⟨vOpt, hvOpt, rfl⟩)
    obtain ⟨jOpt, hjOpt, hvOpt_cell⟩ := hact_cov (selectCell x) x (hsel x hx) vOpt hvOpt
    have hsand_opt :=
      (hsand (selectCell x) ⟨jOpt, hjOpt⟩ x (hsel x hx) vOpt hvOpt_cell).2
    let piMax := symMaxGreedyPolicy S cellState cellAction f g Lfξ Lfv η μ
      centerState centerAction hE hΔ hγ₀ hγ₁
    have hgreedy := hcor2.2.2.2.2.1 (selectCell x) ⟨jOpt, hjOpt⟩
    have hcMax_cell : cMax x ∈ cellAction (piMax (selectCell x)).1 :=
      hcenterA (piMax (selectCell x)).1
    have hgap_cMax :=
      ((hopt_gap (selectCell x) (piMax (selectCell x))).2 x (hsel x hx) (cMax x) hcMax_cell).1
    have hq_sub : symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ
        centerState centerAction hE hΔ hγ₀ hγ₁ ⟨selectCell x, piMax (selectCell x)⟩ -
        qStar x (cMax x) ≤ B :=
      (le_abs_self _).trans (by rw [abs_sub_comm]; exact hgap_cMax)
    have hbell_x := hbell x hx (cMax x) (hsubA _ hcMax_cell)
    change qStar x (cMax x) = g x (cMax x) + γ * vStar (f x (cMax x)) at hbell_x
    linarith
  refine ⟨qStar, hcont, hbell, fun ξ₀ hξ₀ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨_, _, _, _, hcMin_adm, _, _, _, _, _⟩ :=
      refinedController_closedLoop_bridge hf hsubS hcenterS hcenterA hsubA hradS hradA
        selectCell hsel
        (symMinGreedyPolicy S cellState cellAction f g Lfξ Lfv η μ
          centerState centerAction hE hΔ hγ₀ hγ₁)
        hξ₀
    have hupper : contDiscountedReturn g γ (fun t ↦ closedLoopTraj f cMin t ξ₀)
        (fun t ↦ cMin (closedLoopTraj f cMin t ξ₀)) ≤ vStar ξ₀ :=
      (contDiscountedReturn_le_of_bellman hγ₀ hγ₁ hinv hbdd_qStar hMq hbell hξ₀ hcMin_adm
        fun _ ↦ rfl).trans
        (le_csSup (hbdd_qStar ξ₀ hξ₀) ⟨cMin ξ₀, hcMin_adm 0, rfl⟩)
    have hwc := (refinedMinController_worstCase_guarantee hγ₀ hγ₁ hS hAcomp hf hg
      hsubS hcompS hcompA hsubA hcenterS hcenterA hradS hradA hE hΔ selectCell hsel hξ₀).1
    have hlow := hvStar_min ξ₀ hξ₀
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · let ξ : ℕ → Fin n → ℝ := fun t ↦ closedLoopTraj f cMax t ξ₀
    let v : ℕ → Fin m → ℝ := fun t ↦ cMax (ξ t)
    obtain ⟨_, _, _, hξ_mem, hcMax_adm, _, _, _, _, _⟩ :=
      refinedController_closedLoop_bridge hf hsubS hcenterS hcenterA hsubA hradS hradA
        selectCell hsel
        (symMaxGreedyPolicy S cellState cellAction f g Lfξ Lfv η μ
          centerState centerAction hE hΔ hγ₀ hγ₁)
        hξ₀
    have hupper : contDiscountedReturn g γ ξ v ≤ vStar ξ₀ :=
      (contDiscountedReturn_le_of_bellman hγ₀ hγ₁ hinv hbdd_qStar hMq hbell hξ₀ hcMax_adm
        fun _ ↦ rfl).trans
        (le_csSup (hbdd_qStar ξ₀ hξ₀) ⟨cMax ξ₀, hcMax_adm 0, rfl⟩)
    have hfin : ∀ T : ℕ, vStar ξ₀ - γ ^ T * vStar (ξ T) ≤
        (∑ t ∈ Finset.range T, γ ^ t * g (ξ t) (v t)) +
          ∑ t ∈ Finset.range T, γ ^ t * B := by
      intro T
      induction T with
      | zero => simp [ξ]
      | succ T ih =>
          have hstep := hvStar_step_max (ξ T) (hξ_mem T)
          have hpow := mul_le_mul_of_nonneg_left hstep (pow_nonneg hγ₀ T)
          have hξ_succ : ξ (T + 1) = f (ξ T) (cMax (ξ T)) := closedLoopTraj_succ f cMax T ξ₀
          have hring1 : γ ^ T * (vStar (ξ T) - γ * vStar (f (ξ T) (cMax (ξ T)))) =
              γ ^ T * vStar (ξ T) - γ ^ (T + 1) * vStar (ξ (T + 1)) := by
            rw [hξ_succ, pow_succ']; ring
          have hring2 : γ ^ T * (g (ξ T) (cMax (ξ T)) + B) =
              γ ^ T * g (ξ T) (v T) + γ ^ T * B := by
            dsimp [v]; ring
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          linarith
    have hrem : Tendsto (fun T : ℕ ↦ γ ^ T * vStar (ξ T)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun T : ℕ ↦ γ ^ T * Mq) atTop (𝓝 0) := by
        simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const Mq
      refine squeeze_zero_norm (fun T ↦ ?_) hpow
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ T)]
      exact mul_le_mul_of_nonneg_left (hvStar_bd (ξ T) (hξ_mem T)) (pow_nonneg hγ₀ T)
    have ht_lhs : Tendsto (fun T : ℕ ↦ vStar ξ₀ - γ ^ T * vStar (ξ T)) atTop (𝓝 (vStar ξ₀)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hrem
    have hsum_cont : Summable (fun t : ℕ ↦ γ ^ t * g (ξ t) (v t)) :=
      summable_contDiscountedReturn g (abs_lt.mpr ⟨by linarith, hγ₁⟩)
        fun t ↦ hMg (ξ t) (hξ_mem t) (v t) (hcMax_adm t)
    have hsum_B : Summable (fun t : ℕ ↦ γ ^ t * B) :=
      (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right B
    have htsum_B : (∑' t : ℕ, γ ^ t * B) = B / (1 - γ) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, inv_mul_eq_div]
    have ht_rhs : Tendsto (fun T : ℕ ↦
        (∑ t ∈ Finset.range T, γ ^ t * g (ξ t) (v t)) + ∑ t ∈ Finset.range T, γ ^ t * B)
        atTop (𝓝 (contDiscountedReturn g γ ξ v + B / (1 - γ))) :=
      hsum_cont.hasSum.tendsto_sum_nat.add (htsum_B ▸ hsum_B.hasSum.tendsto_sum_nat)
    have hlow : vStar ξ₀ ≤ contDiscountedReturn g γ ξ v + B / (1 - γ) :=
      le_of_tendsto_of_tendsto' ht_lhs ht_rhs hfin
    have hBdiv : 0 ≤ B / (1 - γ) := div_nonneg hB_nonneg (sub_pos.mpr hγ₁).le
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end ControllerRefinement

/-! ### Two-Dimensional Nonlinear Control Plant End-to-End Witness -/

section BenchmarkWitness

private lemma plant2DDyn_norm_le_bound' {ξ : Fin 2 → ℝ} (hξ : ξ ∈ plant2DState)
    {v : Fin 1 → ℝ} (hv : v ∈ plant2DAction) : ‖plant2DDyn ξ v‖ ≤ 3 / 5 := by
  have hξ0 := abs_le.mpr (Set.mem_univ_pi.mp hξ 0)
  have hξ1 := abs_le.mpr (Set.mem_univ_pi.mp hξ 1)
  have hv0 := abs_le.mpr (Set.mem_univ_pi.mp hv 0)
  have hcos := Real.abs_cos_le_one (3 * ξ 1)
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
  fin_cases i
  · change |1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)| ≤ 3 / 5
    linarith [show |1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)| ≤
      1 / 2 * |ξ 0| + 1 / 10 * |Real.cos (3 * ξ 1)| by
        simpa [abs_mul] using abs_add_le (1 / 2 * ξ 0) (1 / 10 * Real.cos (3 * ξ 1))]
  · change |1 / 2 * ξ 1 + 1 / 100 * v 0| ≤ 3 / 5
    linarith [show |1 / 2 * ξ 1 + 1 / 100 * v 0| ≤ 1 / 2 * |ξ 1| + 1 / 100 * |v 0| by
      simpa [abs_mul] using abs_add_le (1 / 2 * ξ 1) (1 / 100 * v 0)]

private lemma plant2DDyn_lipschitz_witness :
    IsDynamicsLipschitz plant2DState (fun _ ↦ plant2DAction) plant2DDyn (4 / 5) (1 / 100) := by
  refine ⟨by norm_num, by norm_num, fun ξ _ ξ' _ v _ v' _ ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have h0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
  have h1 : |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 1
  have hu : |v 0 - v' 0| ≤ ‖v - v'‖ := by simpa using norm_le_pi_norm (v - v') 0
  fin_cases i
  · have hcos : |Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)| ≤ 3 * |ξ 1 - ξ' 1| := by
      simpa [← mul_sub, abs_mul] using Real.abs_cos_sub_cos_le (3 * ξ 1) (3 * ξ' 1)
    have habs : |1 / 2 * (ξ 0 - ξ' 0) + 1 / 10 * (Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1))| ≤
        1 / 2 * |ξ 0 - ξ' 0| + 1 / 10 * |Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)| := by
      simpa [abs_mul] using abs_add_le (1 / 2 * (ξ 0 - ξ' 0))
        (1 / 10 * (Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)))
    change |(1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)) -
        (1 / 2 * ξ' 0 + 1 / 10 * Real.cos (3 * ξ' 1))| ≤ 4 / 5 * ‖ξ - ξ'‖ + 1 / 100 * ‖v - v'‖
    rw [show (1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)) -
        (1 / 2 * ξ' 0 + 1 / 10 * Real.cos (3 * ξ' 1)) =
        1 / 2 * (ξ 0 - ξ' 0) + 1 / 10 * (Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)) by ring]
    nlinarith [norm_nonneg (v - v')]
  · have habs : |1 / 2 * (ξ 1 - ξ' 1) + 1 / 100 * (v 0 - v' 0)| ≤
        1 / 2 * |ξ 1 - ξ' 1| + 1 / 100 * |v 0 - v' 0| := by
      simpa [abs_mul] using abs_add_le (1 / 2 * (ξ 1 - ξ' 1)) (1 / 100 * (v 0 - v' 0))
    change |(1 / 2 * ξ 1 + 1 / 100 * v 0) - (1 / 2 * ξ' 1 + 1 / 100 * v' 0)| ≤
      4 / 5 * ‖ξ - ξ'‖ + 1 / 100 * ‖v - v'‖
    rw [show (1 / 2 * ξ 1 + 1 / 100 * v 0) - (1 / 2 * ξ' 1 + 1 / 100 * v' 0) =
        1 / 2 * (ξ 1 - ξ' 1) + 1 / 100 * (v 0 - v' 0) by ring]
    nlinarith [norm_nonneg (ξ - ξ')]

private lemma plant2DReward_lipschitz_witness :
    IsRewardLipschitz plant2DState (fun _ ↦ plant2DAction) plant2DReward 4 0 := by
  refine ⟨by norm_num, le_rfl, fun ξ hξ ξ' hξ' v _ v' _ ↦ ?_⟩
  have hξ0 := abs_le.mpr (Set.mem_univ_pi.mp hξ 0)
  have hξ1 := abs_le.mpr (Set.mem_univ_pi.mp hξ 1)
  have hξ'0 := abs_le.mpr (Set.mem_univ_pi.mp hξ' 0)
  have hξ'1 := abs_le.mpr (Set.mem_univ_pi.mp hξ' 1)
  have hd0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
  have hd1 : |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 1
  have ha0 : |ξ' 0 + ξ 0| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have ha1 : |ξ' 1 + ξ 1| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have habs := abs_add_le ((ξ' 0 - ξ 0) * (ξ' 0 + ξ 0)) ((ξ' 1 - ξ 1) * (ξ' 1 + ξ 1))
  rw [abs_mul, abs_mul, abs_sub_comm (ξ' 0), abs_sub_comm (ξ' 1)] at habs
  have hm0 := mul_le_mul hd0 ha0 (abs_nonneg _) (norm_nonneg _)
  have hm1 := mul_le_mul hd1 ha1 (abs_nonneg _) (norm_nonneg _)
  change |-(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2)| ≤ 4 * ‖ξ - ξ'‖ + 0 * ‖v - v'‖
  rw [show -(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2) =
      (ξ' 0 - ξ 0) * (ξ' 0 + ξ 0) + (ξ' 1 - ξ 1) * (ξ' 1 + ξ 1) by ring]
  linarith

private lemma plant2D_stein_witness :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧ Q.PosDef ∧
      Matrix.steinLinearMap (lipTransitionMatrix (1 / 2) (4 / 5) (1 / 100) 0) P = Q := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    if i = j then (if i = 0 then (33599 / 40000 : ℝ) else 1) else 0
  have hQ_herm : Q.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ_pos : Q.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hQ_herm fun x hx ↦ ?_
    have hdot : star x ⬝ᵥ Q *ᵥ x = (33599 / 40000 : ℝ) * (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [Q, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hdot]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · have hsq : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1)]
    · have hsq : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0)]
  refine ⟨P, Q, Matrix.PosDef.one, hQ_pos, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Q, Matrix.steinLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- Non-vacuity witness instantiating `isSchurStable_lipTransitionMatrix_of_stein`,
`repaired_thm6_stein_uniform_precision`, `refinedController_closedLoop_bridge`,
`refinedMinController_worstCase_guarantee`, and `refinedController_suboptimality_bound` on the
two-dimensional nonlinear benchmark plant `plant2DDyn` with uniform box discretization
(`η = 1 / 4`, `μ = 1 / 2`, `γ = 1 / 2`). -/
theorem plant2D_refinement_witness :
    let loS : Fin 2 → ℝ := fun _ ↦ -1
    let hiS : Fin 2 → ℝ := fun _ ↦ 1
    let NS : Fin 2 → ℕ := fun _ ↦ 4
    let loA : Fin 1 → ℝ := fun _ ↦ -1
    let hiA : Fin 1 → ℝ := fun _ ↦ 1
    let NA : Fin 1 → ℕ := fun _ ↦ 2
    let cellS := uniformBoxCell loS hiS NS
    let centerS := uniformBoxCenter loS hiS NS
    let cellA := uniformBoxCell loA hiA NA
    let centerA := uniformBoxCenter loA hiA NA
    let E := symEnabled plant2DState plant2DDyn (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA
    let Δ := symTrans cellS plant2DDyn (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA
    (lipTransitionMatrix (1 / 2) (4 / 5) (1 / 100) 0).IsSchurStable ∧
    qLipEq (1 / 2) (4 / 5) (1 / 100) 0 4 0 0 = 20 / 3 ∧
    qLipEq (1 / 2) (4 / 5) (1 / 100) 0 4 0 1 = 1 / 30 ∧
    ∃ (hE : ∀ i, (E i).Nonempty) (hΔ : ∀ i, ∀ j ∈ E i, (Δ i j).Nonempty)
      (selectCell : (Fin 2 → ℝ) → (∀ k : Fin 2, Fin (NS k)))
      (qStar : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ),
      let cMin := refinedMinController plant2DState cellS cellA plant2DDyn plant2DReward
        (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
        (γ := 1 / 2) (by norm_num) (by norm_num) selectCell
      let cMax := refinedMaxController plant2DState cellS cellA plant2DDyn plant2DReward
        (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
        (γ := 1 / 2) (by norm_num) (by norm_num) selectCell
      (∀ ξ ∈ plant2DState, ξ ∈ cellS (selectCell ξ)) ∧
      (∀ ξ₀ ∈ plant2DState,
        (∀ t : ℕ, closedLoopTraj plant2DDyn cMin t ξ₀ ∈ plant2DState ∧
          closedLoopTraj plant2DDyn cMax t ξ₀ ∈ plant2DState) ∧
        symMinOptValue plant2DState cellS cellA plant2DDyn plant2DReward
            (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
            (γ := 1 / 2) (by norm_num) (by norm_num) (selectCell ξ₀) ≤
          contDiscountedReturn plant2DReward (1 / 2)
            (fun t ↦ closedLoopTraj plant2DDyn cMin t ξ₀)
            (fun t ↦ cMin (closedLoopTraj plant2DDyn cMin t ξ₀)) ∧
        |contOptValue plant2DAction qStar ξ₀ -
          contDiscountedReturn plant2DReward (1 / 2)
            (fun t ↦ closedLoopTraj plant2DDyn cMin t ξ₀)
            (fun t ↦ cMin (closedLoopTraj plant2DDyn cMin t ξ₀))| ≤ 101 / 15 ∧
        |contOptValue plant2DAction qStar ξ₀ -
          contDiscountedReturn plant2DReward (1 / 2)
            (fun t ↦ closedLoopTraj plant2DDyn cMax t ξ₀)
            (fun t ↦ cMax (closedLoopTraj plant2DDyn cMax t ξ₀))| ≤ 202 / 15) := by
  intro loS hiS NS loA hiA NA cellS centerS cellA centerA E Δ
  have hschur : (lipTransitionMatrix (1 / 2) (4 / 5) (1 / 100) 0).IsSchurStable :=
    isSchurStable_lipTransitionMatrix_of_stein plant2D_stein_witness
  have hq0 : qLipEq (1 / 2) (4 / 5) (1 / 100) 0 4 0 0 = 20 / 3 := by
    simp [qLipEq_apply]; norm_num
  have hq1 : qLipEq (1 / 2) (4 / 5) (1 / 100) 0 4 0 1 = 1 / 30 := by
    simp [qLipEq_apply]; norm_num
  have hboxS : ∀ k : Fin 2, loS k ≤ hiS k := fun _ ↦ by norm_num [loS, hiS]
  have hboxA : ∀ k : Fin 1, loA k ≤ hiA k := fun _ ↦ by norm_num [loA, hiA]
  have hNS : ∀ k : Fin 2, 0 < NS k := fun _ ↦ by decide
  have hNA : ∀ k : Fin 1, 0 < NA k := fun _ ↦ by decide
  have hsubS : ∀ i, cellS i ⊆ plant2DState :=
    fun i ↦ uniformBoxCell_subset_box loS hiS NS i hNS hboxS
  have hsubA : ∀ j, cellA j ⊆ plant2DAction :=
    fun j ↦ uniformBoxCell_subset_box loA hiA NA j hNA hboxA
  have hcovS : plant2DState = ⋃ i, cellS i :=
    iUnion_uniformBoxCell_eq_box loS hiS NS hNS hboxS
  have hcovA : plant2DAction = ⋃ j, cellA j :=
    iUnion_uniformBoxCell_eq_box loA hiA NA hNA hboxA
  have hcenterS : ∀ i, centerS i ∈ cellS i :=
    fun i ↦ uniformBoxCenter_mem_uniformBoxCell loS hiS NS i hboxS
  have hcenterA : ∀ j, centerA j ∈ cellA j :=
    fun j ↦ uniformBoxCenter_mem_uniformBoxCell loA hiA NA j hboxA
  have hradS : ∀ i, ∀ ξ ∈ cellS i, ‖ξ - centerS i‖ ≤ 1 / 4 :=
    fun i ξ hξ ↦ norm_sub_uniformBoxCenter_le loS hiS NS i (by norm_num)
      (fun _ ↦ by norm_num [loS, hiS, NS]) hξ
  have hradA : ∀ j, ∀ v ∈ cellA j, ‖v - centerA j‖ ≤ 1 / 2 :=
    fun j v hv ↦ norm_sub_uniformBoxCenter_le loA hiA NA j (by norm_num)
      (fun _ ↦ by norm_num [loA, hiA, NA]) hv
  have hreach_sub : ∀ i j,
      reachBall plant2DDyn (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA i j ⊆
        plant2DState := by
    intro i j y hy; rw [mem_reachBall_iff_norm] at hy
    have hc_norm := plant2DDyn_norm_le_bound' (hsubS i (hcenterS i)) (hsubA j (hcenterA j))
    have hy_norm : ‖y‖ ≤ 1 := by
      have htri := norm_add_le (y - plant2DDyn (centerS i) (centerA j))
        (plant2DDyn (centerS i) (centerA j))
      rw [sub_add_cancel] at htri; linarith
    refine Set.mem_univ_pi.mpr fun k ↦ ?_
    rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]; exact (norm_le_pi_norm y k).trans hy_norm
  have hE : ∀ i, (E i).Nonempty := symEnabled_nonempty_of_invariant hreach_sub
  have hΔ : ∀ i, ∀ j ∈ E i, (Δ i j).Nonempty :=
    fun _ _ hj ↦ symTrans_nonempty_of_enabled (by norm_num) hcovS hj
  have hstep_cov := symTrans_step_cov_of_lipschitz plant2DDyn_lipschitz_witness hcovS
    (fun _ j _ _ ↦ hsubA j) hcenterS hcenterA hradS hradA
  have hact_cov := symEnabled_act_cov_of_const hsubS (fun _ _ ↦ rfl) hcovA
    (symEnabled_eq_univ_of_invariant hreach_sub)
  have hScomp : IsCompact plant2DState := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hAcomp : IsCompact plant2DAction := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hneA_set : (plant2DAction).Nonempty :=
    ⟨0, Set.mem_univ_pi.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  classical
  let selectCell : (Fin 2 → ℝ) → (∀ k : Fin 2, Fin (NS k)) := fun ξ ↦
    if h : ξ ∈ plant2DState then (Set.mem_iUnion.mp (hcovS ▸ h)).choose
    else fun _ ↦ ⟨0, by decide⟩
  have hsel : ∀ ξ ∈ plant2DState, ξ ∈ cellS (selectCell ξ) := by
    intro ξ hξ
    by_cases h : ξ ∈ plant2DState
    · simp only [selectCell, h, ↓reduceDIte]
      exact (Set.mem_iUnion.mp (hcovS ▸ h)).choose_spec
    · exact False.elim (h hξ)
  obtain ⟨qStar, _, _, hsubopt⟩ := refinedController_suboptimality_bound
    (S := plant2DState) (A := plant2DAction) (cellState := cellS) (cellAction := cellA)
    (f := plant2DDyn) (g := plant2DReward)
    (Lfξ := 4 / 5) (Lfv := 1 / 100) (Lgξ := 4) (Lgv := 0)
    (η := 1 / 4) (μ := 1 / 2) (γ := 1 / 2)
    (centerState := centerS) (centerAction := centerA)
    (by norm_num) (by norm_num) hScomp hAcomp hneA_set
    plant2DDyn_lipschitz_witness plant2DReward_lipschitz_witness hsubS
    (fun i ↦ isCompact_uniformBoxCell loS hiS NS i)
    (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
    hsubA hcenterS hcenterA hradS hradA hE hΔ hstep_cov hact_cov
    (by norm_num) (by norm_num) plant2D_stein_witness selectCell hsel
  refine ⟨hschur, hq0, hq1, hE, hΔ, selectCell, qStar, hsel, fun ξ₀ hξ₀ ↦ ?_⟩
  let cMin := refinedMinController plant2DState cellS cellA plant2DDyn plant2DReward
    (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
    (γ := 1 / 2) (by norm_num) (by norm_num) selectCell
  let cMax := refinedMaxController plant2DState cellS cellA plant2DDyn plant2DReward
    (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
    (γ := 1 / 2) (by norm_num) (by norm_num) selectCell
  obtain ⟨_, _, _, hmin_mem, _, _, _, _, _, _⟩ := refinedController_closedLoop_bridge
    plant2DDyn_lipschitz_witness hsubS hcenterS hcenterA hsubA hradS hradA selectCell hsel
    (symMinGreedyPolicy plant2DState cellS cellA plant2DDyn plant2DReward
      (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
      (γ := 1 / 2) (by norm_num) (by norm_num))
    hξ₀
  obtain ⟨_, _, _, hmax_mem, _, _, _, _, _, _⟩ := refinedController_closedLoop_bridge
    plant2DDyn_lipschitz_witness hsubS hcenterS hcenterA hsubA hradS hradA selectCell hsel
    (symMaxGreedyPolicy plant2DState cellS cellA plant2DDyn plant2DReward
      (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
      (γ := 1 / 2) (by norm_num) (by norm_num))
    hξ₀
  have hwc := (refinedMinController_worstCase_guarantee
    (S := plant2DState) (A := plant2DAction) (cellState := cellS) (cellAction := cellA)
    (f := plant2DDyn) (g := plant2DReward)
    (Lfξ := 4 / 5) (Lfv := 1 / 100) (Lgξ := 4) (Lgv := 0)
    (η := 1 / 4) (μ := 1 / 2) (γ := 1 / 2)
    (centerState := centerS) (centerAction := centerA)
    (by norm_num) (by norm_num) hScomp hAcomp
    plant2DDyn_lipschitz_witness plant2DReward_lipschitz_witness hsubS
    (fun i ↦ isCompact_uniformBoxCell loS hiS NS i)
    (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
    hsubA hcenterS hcenterA hradS hradA hE hΔ selectCell hsel hξ₀).1
  obtain ⟨hb_min, hb_max⟩ := hsubopt ξ₀ hξ₀
  have hB1 : (2 * qLipEq (1 / 2) (4 / 5) (1 / 100) 0 4 0 0 / (1 - 1 / 2 : ℝ)) * (1 / 4) +
      (2 * qLipEq (1 / 2) (4 / 5) (1 / 100) 0 4 0 1 / (1 - 1 / 2 : ℝ)) * (1 / 2) = 101 / 15 := by
    rw [hq0, hq1]; norm_num
  have hB2 : ((2 * qLipEq (1 / 2) (4 / 5) (1 / 100) 0 4 0 0 / (1 - 1 / 2 : ℝ)) * (1 / 4) +
      (2 * qLipEq (1 / 2) (4 / 5) (1 / 100) 0 4 0 1 / (1 - 1 / 2 : ℝ)) * (1 / 2)) /
      (1 - 1 / 2 : ℝ) = 202 / 15 := by
    rw [hq0, hq1]; norm_num
  rw [hB1] at hb_min
  rw [hB2] at hb_max
  exact ⟨fun t ↦ ⟨hmin_mem t, hmax_mem t⟩, hwc, hb_min, hb_max⟩

end BenchmarkWitness

end Papers.arxiv_2406_01548

end
end


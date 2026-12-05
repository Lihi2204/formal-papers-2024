module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Christine M.
   Isborn, "Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory",
   arXiv:2412.03672, https://arxiv.org/abs/2412.03672v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Papers.arxiv_2412_03672.ContinuousTDHF
public import Papers.arxiv_2412_03672.DipoleControl
public import Papers.arxiv_2412_03672.DiscreteMMUT
public import Papers.arxiv_2412_03672.FrobeniusAndTensors
public import Papers.arxiv_2412_03672.RealRepresentation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Discrete-Time Optimal Control Objective and Lagrangian

This module formalizes the discrete-time TDHF optimal control objective, its rescaled variant,
the real-valued Lagrangian with adjoint multipliers, and equivalence between adjoint stationarity
and MMUT feasibility (Bhat, Bassi, and Isborn, 2024, Sections 3.2 and 3.3).

## Main declarations

* `Papers.arxiv_2412_03672.stateSeq`, `Papers.arxiv_2412_03672.adjointSeq`,
  `Papers.arxiv_2412_03672.feasibleStateSeq`: indexing maps extending finite state and adjoint
  sequences on `Fin K` to `ℕ`.
* `Papers.arxiv_2412_03672.discreteObjective`,
  `Papers.arxiv_2412_03672.rescaledDiscreteObjective`,
  `Papers.arxiv_2412_03672.discreteObjective_ge_neg_bound`,
  `Papers.arxiv_2412_03672.rescaledDiscreteObjective_ge_neg_bound`: discrete-time optimal control
  objective, its rescaled variant, and sharp lower bounds.
* `Papers.arxiv_2412_03672.lagrangian`, `Papers.arxiv_2412_03672.mmutResidual`,
  `Papers.arxiv_2412_03672.lagrangian_eq_discreteObjective_of_feasible`,
  `Papers.arxiv_2412_03672.hasDerivAt_lagrangian_adjoint`,
  `Papers.arxiv_2412_03672.adjoint_stationarity_iff_eq_feasibleStateSeq`: discrete-time
  Lagrangian, agreement with the objective on feasible trajectories, directional derivative with
  respect to adjoint multipliers, and equivalence between adjoint stationarity and feasibility.
* `Papers.arxiv_2412_03672.twoLevelP0`, `Papers.arxiv_2412_03672.twoLevelPT`,
  `Papers.arxiv_2412_03672.twoLevel_discreteObjective_bound`: two-level benchmark density
  matrices and objective lower bound witness.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_03672

section OptimalControl

variable {N M : ℕ}

/-- Extend a finite state sequence `P : Fin K → Matrix (Fin N) (Fin N) ℂ` to `ℕ → Matrix ...` by
prepending `P0` at `0` and padding with `0` beyond `K`. -/
@[expose]
def stateSeq (P0 : Matrix (Fin N) (Fin N) ℂ) {K : ℕ}
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) : ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => P0
  | k + 1 => if hk : k < K then P ⟨k, hk⟩ else 0

/-- Unfolding lemma for `stateSeq`. -/
theorem stateSeq_def (P0 : Matrix (Fin N) (Fin N) ℂ) {K : ℕ}
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    stateSeq P0 P = fun
      | 0 => P0
      | k + 1 => if hk : k < K then P ⟨k, hk⟩ else 0 :=
  rfl

/-- Initial entry `stateSeq P0 P 0 = P0`. -/
@[simp]
theorem stateSeq_zero (P0 : Matrix (Fin N) (Fin N) ℂ) {K : ℕ}
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    stateSeq P0 P 0 = P0 :=
  rfl

/-- Evaluation of `stateSeq P0 P (k + 1)` for `k < K`. -/
theorem stateSeq_succ_of_lt (P0 : Matrix (Fin N) (Fin N) ℂ) {K : ℕ}
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) {k : ℕ} (hk : k < K) :
    stateSeq P0 P (k + 1) = P ⟨k, hk⟩ :=
  dite_eq_left hk

/-- Evaluation of `stateSeq P0 P` at `k.1 + 1` for `k : Fin K`. -/
@[simp]
theorem stateSeq_castSucc (P0 : Matrix (Fin N) (Fin N) ℂ) {K : ℕ}
    (P : Fin K → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    stateSeq P0 P (k.1 + 1) = P k :=
  dite_eq_left k.2

/-- Extend a finite adjoint multiplier sequence `Λ : Fin K → Matrix (Fin N) (Fin N) ℂ` to
`ℕ → Matrix ...` with `0` at `0` and `0` beyond `K`. -/
@[expose]
def adjointSeq {K : ℕ} (Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => 0
  | k + 1 => if hk : k < K then Λ ⟨k, hk⟩ else 0

/-- Unfolding lemma for `adjointSeq`. -/
theorem adjointSeq_def {K : ℕ} (Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    adjointSeq Λ = fun
      | 0 => 0
      | k + 1 => if hk : k < K then Λ ⟨k, hk⟩ else 0 :=
  rfl

/-- Initial entry `adjointSeq Λ 0 = 0`. -/
@[simp]
theorem adjointSeq_zero {K : ℕ} (Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    adjointSeq Λ 0 = 0 :=
  rfl

/-- Evaluation of `adjointSeq Λ (k + 1)` for `k < K`. -/
theorem adjointSeq_succ_of_lt {K : ℕ} (Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    {k : ℕ} (hk : k < K) :
    adjointSeq Λ (k + 1) = Λ ⟨k, hk⟩ :=
  dite_eq_left hk

/-- Terminal padded entry `adjointSeq Λ (K + 1) = 0`. -/
@[simp]
theorem adjointSeq_succ_eq_zero {K : ℕ} (Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) :
    adjointSeq Λ (K + 1) = 0 :=
  dite_eq_right (lt_irrefl K)

/-- Evaluation of `adjointSeq Λ` at `k.1 + 1` for `k : Fin K`. -/
@[simp]
theorem adjointSeq_castSucc {K : ℕ} (Λ : Fin K → Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    adjointSeq Λ (k.1 + 1) = Λ k :=
  dite_eq_left k.2

/-- Discrete-time TDHF optimal control objective combining running control effort and terminal
fidelity penalty. -/
@[expose]
def discreteObjective (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (1 / 2 : ℝ) *
      ∑ k ∈ Finset.range K,
        ‖externalPotential model (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 k) θ‖ ^ 2 -
    (ρ / 2) *
      (fidelity (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 K) PT) ^ 2

/-- Unfolding lemma for `discreteObjective`. -/
theorem discreteObjective_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin M)) :
    discreteObjective H0 model dt P0 PT K ρ θ =
      (1 / 2 : ℝ) *
          ∑ k ∈ Finset.range K,
            ‖externalPotential model
              (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 k) θ‖ ^ 2 -
        (ρ / 2) *
          (fidelity (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 K) PT) ^ 2 :=
  rfl

/-- Rescaled discrete-time optimal control objective dividing the running-cost sum by
`((N * N : ℝ) * K)`. -/
@[expose]
def rescaledDiscreteObjective (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ((1 / 2 : ℝ) *
      ∑ k ∈ Finset.range K,
        ‖externalPotential model (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 k) θ‖ ^ 2) /
      ((N * N : ℝ) * K) -
    (ρ / 2) *
      (fidelity (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 K) PT) ^ 2

/-- Unfolding lemma for `rescaledDiscreteObjective`. -/
theorem rescaledDiscreteObjective_def
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin M)) :
    rescaledDiscreteObjective H0 model dt P0 PT K ρ θ =
      ((1 / 2 : ℝ) *
          ∑ k ∈ Finset.range K,
            ‖externalPotential model
              (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 k) θ‖ ^ 2) /
          ((N * N : ℝ) * K) -
        (ρ / 2) *
          (fidelity (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 K) PT) ^ 2 :=
  rfl

/-- Lower bound `-(ρ / 2) * (Ne / 2)^2 ≤ discreteObjective H0 model dt P0 PT K ρ θ` for an
`Ne`-electron Hermitian idempotent initial state `P0`, Hermitian idempotent target `PT`, and
Hermiticity-preserving `H0`. -/
theorem discreteObjective_ge_neg_bound
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hH0 : ∀ Q, Q.IsHermitian → (H0 Q).IsHermitian)
    {model : DipoleControlModel N M} {dt : ℝ} {P0 PT : Matrix (Fin N) (Fin N) ℂ}
    {K : ℕ} {ρ : ℝ} (Ne : ℕ) (hρ : 0 ≤ ρ)
    (hP0_herm : P0.IsHermitian) (hP0_idem : P0 * P0 = P0)
    (hP0_tr : P0.trace.re = (Ne : ℝ) / 2)
    (hPT_herm : PT.IsHermitian) (hPT_idem : PT * PT = PT)
    {θ : EuclideanSpace ℝ (Fin M)} :
    -(ρ / 2) * ((Ne : ℝ) / 2) ^ 2 ≤ discreteObjective H0 model dt P0 PT K ρ θ := by
  rw [discreteObjective_def]
  have hrun :
      0 ≤ (1 / 2 : ℝ) *
        ∑ k ∈ Finset.range K,
          ‖externalPotential model
            (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 k) θ‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  obtain ⟨hPK_herm, hPK_idem, hPK_tr⟩ :=
    mmutTrajectory_totalHamiltonian_invariants hH0 model θ dt hP0_herm hP0_idem K
  have hPK_tr_re :
      (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 K).trace.re = (Ne : ℝ) / 2 := by
    rw [hPK_tr, hP0_tr]
  obtain ⟨hf_nonneg, hf_le⟩ :=
    fidelity_bounds Ne hPK_herm hPK_idem hPK_tr_re hPT_herm hPT_idem
  have hsq :
      (fidelity (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 K) PT) ^ 2 ≤
        ((Ne : ℝ) / 2) ^ 2 := by
    gcongr
  have hpen :
      (ρ / 2) * (fidelity (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 K) PT) ^ 2 ≤
        (ρ / 2) * ((Ne : ℝ) / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

/-- Lower bound `-(ρ / 2) * (Ne / 2)^2 ≤ rescaledDiscreteObjective H0 model dt P0 PT K ρ θ`
for `1 ≤ N` and `1 ≤ K`. -/
theorem rescaledDiscreteObjective_ge_neg_bound
    {H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hH0 : ∀ Q, Q.IsHermitian → (H0 Q).IsHermitian)
    {model : DipoleControlModel N M} {dt : ℝ} {P0 PT : Matrix (Fin N) (Fin N) ℂ}
    {K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) {ρ : ℝ} (Ne : ℕ) (hρ : 0 ≤ ρ)
    (hP0_herm : P0.IsHermitian) (hP0_idem : P0 * P0 = P0)
    (hP0_tr : P0.trace.re = (Ne : ℝ) / 2)
    (hPT_herm : PT.IsHermitian) (hPT_idem : PT * PT = PT)
    {θ : EuclideanSpace ℝ (Fin M)} :
    -(ρ / 2) * ((Ne : ℝ) / 2) ^ 2 ≤ rescaledDiscreteObjective H0 model dt P0 PT K ρ θ := by
  rw [rescaledDiscreteObjective_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hdenom : (0 : ℝ) ≤ (N * N : ℝ) * K := by positivity
  have hrun :
      0 ≤ ((1 / 2 : ℝ) *
        ∑ k ∈ Finset.range K,
          ‖externalPotential model
            (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 k) θ‖ ^ 2) /
        ((N * N : ℝ) * K) :=
    div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)) hdenom
  obtain ⟨hPK_herm, hPK_idem, hPK_tr⟩ :=
    mmutTrajectory_totalHamiltonian_invariants hH0 model θ dt hP0_herm hP0_idem K
  have hPK_tr_re :
      (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 K).trace.re = (Ne : ℝ) / 2 := by
    rw [hPK_tr, hP0_tr]
  obtain ⟨hf_nonneg, hf_le⟩ :=
    fidelity_bounds Ne hPK_herm hPK_idem hPK_tr_re hPT_herm hPT_idem
  have hsq :
      (fidelity (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 K) PT) ^ 2 ≤
        ((Ne : ℝ) / 2) ^ 2 := by
    gcongr
  have hpen :
      (ρ / 2) * (fidelity (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 K) PT) ^ 2 ≤
        (ρ / 2) * ((Ne : ℝ) / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

/-- Real-valued discrete-time optimal control Lagrangian `L(P, Λ, θ)` enforcing the MMUT
dynamics via Frobenius inner products with adjoint multipliers `Λ`. -/
@[expose]
def lagrangian (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (ρ : ℝ) (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) : ℝ :=
  let Pseq := stateSeq P0 P
  let Λseq := adjointSeq Λ
  let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
  (1 / 2 : ℝ) * ∑ k ∈ Finset.range K, ‖externalPotential model (Pseq k) θ‖ ^ 2 -
    (ρ / 2) * (fidelity (Pseq K) PT) ^ 2 -
    (if 0 < K then (frobeniusInner (Λseq 1) (Pseq 1 - U 0 * P0 * (U 0)ᴴ)).re else 0) -
    ∑ k ∈ Finset.Ico 1 K,
      (frobeniusInner (Λseq (k + 1)) (Pseq (k + 1) - U k * Pseq (k - 1) * (U k)ᴴ)).re

/-- Unfolding lemma for `lagrangian`. -/
theorem lagrangian_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (ρ : ℝ) (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    lagrangian H0 model dt P0 PT K ρ P Λ θ =
      let Pseq := stateSeq P0 P
      let Λseq := adjointSeq Λ
      let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range K, ‖externalPotential model (Pseq k) θ‖ ^ 2 -
        (ρ / 2) * (fidelity (Pseq K) PT) ^ 2 -
        (if 0 < K then (frobeniusInner (Λseq 1) (Pseq 1 - U 0 * P0 * (U 0)ᴴ)).re else 0) -
        ∑ k ∈ Finset.Ico 1 K,
          (frobeniusInner (Λseq (k + 1)) (Pseq (k + 1) - U k * Pseq (k - 1) * (U k)ᴴ)).re :=
  rfl

/-- MMUT constraint residual at time index `k : Fin K`:
`P^1 - U^0 P_0 (U^0)ᴴ` for `k = 0`, and `P^{k+1} - U^k P^{k-1} (U^k)ᴴ` for `k = m + 1`. -/
@[expose]
def mmutResidual (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    {K : ℕ} (P : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (k : Fin K) : Matrix (Fin N) (Fin N) ℂ :=
  let Pseq := stateSeq P0 P
  let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
  match k.1 with
  | 0 => P k - U 0 * P0 * (U 0)ᴴ
  | m + 1 => P k - U (m + 1) * Pseq m * (U (m + 1))ᴴ

/-- Unfolding lemma for `mmutResidual`. -/
theorem mmutResidual_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    {K : ℕ} (P : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (k : Fin K) :
    mmutResidual H0 model dt P0 P θ k =
      let Pseq := stateSeq P0 P
      let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
      match k.1 with
      | 0 => P k - U 0 * P0 * (U 0)ᴴ
      | m + 1 => P k - U (m + 1) * Pseq m * (U (m + 1))ᴴ :=
  rfl

/-- Expression for `mmutResidual` in terms of the padded state sequence `stateSeq P0 P`. -/
theorem mmutResidual_eq_stateSeq (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    {K : ℕ} (P : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (k : Fin K) :
    mmutResidual H0 model dt P0 P θ k =
      let Pseq := stateSeq P0 P
      let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
      Pseq (k.1 + 1) - U k.1 * Pseq (k.1 - 1) * (U k.1)ᴴ := by
  obtain ⟨k, hk⟩ := k
  dsimp only [mmutResidual]
  cases k with
  | zero =>
      rw [stateSeq_succ_of_lt P0 P hk, stateSeq_zero]
  | succ m =>
      rw [stateSeq_succ_of_lt P0 P hk]
      rfl

private theorem sum_adjoint_residual_eq (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    (let Pseq := stateSeq P0 P
     let Λseq := adjointSeq Λ
     let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
     (if 0 < K then (frobeniusInner (Λseq 1) (Pseq 1 - U 0 * P0 * (U 0)ᴴ)).re else 0) +
       ∑ k ∈ Finset.Ico 1 K,
         (frobeniusInner (Λseq (k + 1)) (Pseq (k + 1) - U k * Pseq (k - 1) * (U k)ᴴ)).re) =
      ∑ k : Fin K, (frobeniusInner (Λ k) (mmutResidual H0 model dt P0 P θ k)).re := by
  dsimp only
  let Pseq := stateSeq P0 P
  let Λseq := adjointSeq Λ
  let U := mmutPropagator (totalHamiltonian H0 model θ) dt Pseq
  let f : ℕ → ℝ := fun k ↦
    (frobeniusInner (Λseq (k + 1)) (Pseq (k + 1) - U k * Pseq (k - 1) * (U k)ᴴ)).re
  have hsum_fin :
      (∑ k : Fin K, (frobeniusInner (Λ k) (mmutResidual H0 model dt P0 P θ k)).re) =
        ∑ k ∈ Finset.range K, f k := by
    rw [← Fin.sum_univ_eq_sum_range f K]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mmutResidual_eq_stateSeq]
    simp [f, Pseq, Λseq, U]
  rw [hsum_fin]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · rw [ite_eq_left hK, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hK f]
    simp [f, Pseq, Λseq, U]

/-- Express `lagrangian` via the sum over `Fin K` of `frobeniusInner (Λ k) (mmutResidual ... k)`. -/
theorem lagrangian_eq_sub_sum_residual
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (ρ : ℝ) (P Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    lagrangian H0 model dt P0 PT K ρ P Λ θ =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range K, ‖externalPotential model (stateSeq P0 P k) θ‖ ^ 2 -
        (ρ / 2) * (fidelity (stateSeq P0 P K) PT) ^ 2 -
        ∑ k : Fin K, (frobeniusInner (Λ k) (mmutResidual H0 model dt P0 P θ k)).re := by
  rw [lagrangian_def, ← sum_adjoint_residual_eq H0 model dt P0 K P Λ θ]
  ring

/-- The feasible MMUT state trajectory `m ↦ P^{m+1}` for `m : Fin K`. -/
@[expose]
def feasibleStateSeq (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (θ : EuclideanSpace ℝ (Fin M)) : Fin K → Matrix (Fin N) (Fin N) ℂ :=
  fun m ↦ mmutTrajectory (totalHamiltonian H0 model θ) dt P0 (m.1 + 1)

/-- Unfolding lemma for `feasibleStateSeq`. -/
theorem feasibleStateSeq_def (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (θ : EuclideanSpace ℝ (Fin M)) (m : Fin K) :
    feasibleStateSeq H0 model dt P0 K θ m =
      mmutTrajectory (totalHamiltonian H0 model θ) dt P0 (m.1 + 1) :=
  rfl

/-- Extending `feasibleStateSeq` via `stateSeq P0` recovers `mmutTrajectory` for all `k ≤ K`. -/
theorem stateSeq_feasibleStateSeq
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (θ : EuclideanSpace ℝ (Fin M)) :
    ∀ k ≤ K,
      stateSeq P0 (feasibleStateSeq H0 model dt P0 K θ) k =
        mmutTrajectory (totalHamiltonian H0 model θ) dt P0 k := by
  intro k hk
  cases k with
  | zero =>
      rw [stateSeq_zero, mmutTrajectory_zero]
  | succ m =>
      have hm : m < K := Nat.succ_le_iff.mp hk
      rw [stateSeq_succ_of_lt P0 _ hm, feasibleStateSeq_def]

private theorem mmutResidual_feasibleStateSeq
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (θ : EuclideanSpace ℝ (Fin M)) (k : Fin K) :
    mmutResidual H0 model dt P0 (feasibleStateSeq H0 model dt P0 K θ) θ k = 0 := by
  obtain ⟨k, hk⟩ := k
  rw [mmutResidual_eq_stateSeq]
  dsimp only
  have hseq :
      ∀ j ≤ K,
        stateSeq P0 (feasibleStateSeq H0 model dt P0 K θ) j =
          mmutTrajectory (totalHamiltonian H0 model θ) dt P0 j :=
    stateSeq_feasibleStateSeq H0 model dt P0 K θ
  cases k with
  | zero =>
      rw [zero_add, Nat.zero_sub, hseq 1 hk, hseq 0 (Nat.zero_le K), mmutTrajectory_zero]
      exact sub_eq_zero.mpr (mmutTrajectory_one (totalHamiltonian H0 model θ) dt P0)
  | succ m =>
      have hm_lt : m < K := by omega
      have hm1_lt : m + 1 < K := by omega
      rw [mmutPropagator_succ, Nat.add_sub_cancel, hseq (m + 2) hk, hseq m (le_of_lt hm_lt),
        hseq (m + 1) (le_of_lt hm1_lt)]
      have hstep := mmutTrajectory_add_two (totalHamiltonian H0 model θ) dt P0 m
      exact sub_eq_zero.mpr hstep

/-- All MMUT constraint residuals vanish if and only if
`P = feasibleStateSeq H0 model dt P0 K θ`. -/
theorem mmutResidual_eq_zero_iff
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (P : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    (∀ k : Fin K, mmutResidual H0 model dt P0 P θ k = 0) ↔
      P = feasibleStateSeq H0 model dt P0 K θ := by
  constructor
  · intro hres
    let H := totalHamiltonian H0 model θ
    have hind : ∀ m : ℕ, ∀ hm : m < K, P ⟨m, hm⟩ = mmutTrajectory H dt P0 (m + 1) := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
          intro hm
          have hmk := hres ⟨m, hm⟩
          rw [mmutResidual_eq_stateSeq, sub_eq_zero] at hmk
          dsimp only at hmk
          rcases m with _ | _ | j
          · rw [zero_add, Nat.zero_sub, stateSeq_succ_of_lt P0 P hm, stateSeq_zero,
              mmutPropagator_zero, stateSeq_zero] at hmk
            rw [hmk]
            exact (mmutTrajectory_one (totalHamiltonian H0 model θ) dt P0).symm
          · rw [stateSeq_succ_of_lt P0 P hm, Nat.add_sub_cancel, stateSeq_zero,
              mmutPropagator_succ, stateSeq_succ_of_lt P0 P (by omega),
              ih 0 (by omega) (by omega)] at hmk
            rw [hmk]
            exact (mmutTrajectory_add_two (totalHamiltonian H0 model θ) dt P0 0).symm
          · rw [stateSeq_succ_of_lt P0 P hm, Nat.add_sub_cancel, mmutPropagator_succ,
              stateSeq_succ_of_lt P0 P (by omega), stateSeq_succ_of_lt P0 P (by omega),
              ih j (by omega) (by omega), ih (j + 1) (by omega) (by omega)] at hmk
            rw [hmk]
            exact (mmutTrajectory_add_two (totalHamiltonian H0 model θ) dt P0 (j + 1)).symm
    ext k i j
    exact congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) (hind k.1 k.2)
  · rintro rfl k
    exact mmutResidual_feasibleStateSeq H0 model dt P0 K θ k

/-- On a feasible MMUT trajectory `feasibleStateSeq H0 model dt P0 K θ` (with `0 < K`), the
Lagrangian equals `discreteObjective H0 model dt P0 PT K ρ θ` for every adjoint sequence `Λ`. -/
theorem lagrangian_eq_discreteObjective_of_feasible
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (hK : 0 < K) (ρ : ℝ) (Λ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    lagrangian H0 model dt P0 PT K ρ (feasibleStateSeq H0 model dt P0 K θ) Λ θ =
      discreteObjective H0 model dt P0 PT K ρ θ := by
  rw [lagrangian_def, discreteObjective_def]
  dsimp only
  rw [ite_eq_left hK]
  have h0 :
      (frobeniusInner (adjointSeq Λ 1)
        (stateSeq P0 (feasibleStateSeq H0 model dt P0 K θ) 1 -
          mmutPropagator (totalHamiltonian H0 model θ) dt
            (stateSeq P0 (feasibleStateSeq H0 model dt P0 K θ)) 0 * P0 *
            (mmutPropagator (totalHamiltonian H0 model θ) dt
              (stateSeq P0 (feasibleStateSeq H0 model dt P0 K θ)) 0)ᴴ)).re = 0 := by
    have hr0 := mmutResidual_feasibleStateSeq H0 model dt P0 K θ ⟨0, hK⟩
    rw [mmutResidual_eq_stateSeq] at hr0
    dsimp only at hr0
    rw [zero_add, Nat.zero_sub, stateSeq_zero] at hr0
    rw [hr0, frobeniusInner_zero_right, Complex.zero_re]
  have hico :
      (∑ k ∈ Finset.Ico 1 K,
        (frobeniusInner (adjointSeq Λ (k + 1))
          (stateSeq P0 (feasibleStateSeq H0 model dt P0 K θ) (k + 1) -
            mmutPropagator (totalHamiltonian H0 model θ) dt
              (stateSeq P0 (feasibleStateSeq H0 model dt P0 K θ)) k *
              stateSeq P0 (feasibleStateSeq H0 model dt P0 K θ) (k - 1) *
              (mmutPropagator (totalHamiltonian H0 model θ) dt
                (stateSeq P0 (feasibleStateSeq H0 model dt P0 K θ)) k)ᴴ)).re) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hk1, hkK⟩ := Finset.mem_Ico.mp hk
    have hrk := mmutResidual_feasibleStateSeq H0 model dt P0 K θ ⟨k, hkK⟩
    rw [mmutResidual_eq_stateSeq] at hrk
    dsimp only at hrk
    rw [hrk, frobeniusInner_zero_right, Complex.zero_re]
  have hsum :
      (∑ k ∈ Finset.range K,
        ‖externalPotential model
          (stateSeq P0 (feasibleStateSeq H0 model dt P0 K θ) k) θ‖ ^ 2) =
        ∑ k ∈ Finset.range K,
          ‖externalPotential model
            (mmutTrajectory (totalHamiltonian H0 model θ) dt P0 k) θ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [stateSeq_feasibleStateSeq H0 model dt P0 K θ k (le_of_lt (Finset.mem_range.mp hk))]
  rw [h0, hico, sub_zero, sub_zero, hsum,
    stateSeq_feasibleStateSeq H0 model dt P0 K θ K le_rfl]

/-- Affine dependence of `lagrangian` on real perturbations `Λ + ε • δΛ` of the adjoint
multipliers. -/
theorem lagrangian_add_smul_adjoint
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (ρ : ℝ) (P Λ δΛ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (ε : ℝ) :
    lagrangian H0 model dt P0 PT K ρ P (Λ + ε • δΛ) θ =
      lagrangian H0 model dt P0 PT K ρ P Λ θ -
        ε * ∑ k : Fin K, (frobeniusInner (δΛ k) (mmutResidual H0 model dt P0 P θ k)).re := by
  rw [lagrangian_eq_sub_sum_residual, lagrangian_eq_sub_sum_residual]
  have hsum :
      (∑ k : Fin K,
        (frobeniusInner ((Λ + ε • δΛ) k) (mmutResidual H0 model dt P0 P θ k)).re) =
        (∑ k : Fin K, (frobeniusInner (Λ k) (mmutResidual H0 model dt P0 P θ k)).re) +
          ε * ∑ k : Fin K, (frobeniusInner (δΛ k) (mmutResidual H0 model dt P0 P θ k)).re := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.add_apply, Pi.smul_apply, frobeniusInner_add_left, Complex.add_re,
      re_frobeniusInner_real_smul_left]
  rw [hsum]
  ring

/-- Directional derivative of `ε ↦ lagrangian H0 model dt P0 PT K ρ P (Λ + ε • δΛ) θ` with
respect to the adjoint multipliers `Λ` in direction `δΛ` at any `ε₀ : ℝ`. -/
theorem hasDerivAt_lagrangian_adjoint
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (ρ : ℝ) (P Λ δΛ : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) (ε₀ : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ lagrangian H0 model dt P0 PT K ρ P (Λ + ε • δΛ) θ)
      (- ∑ k : Fin K, (frobeniusInner (δΛ k) (mmutResidual H0 model dt P0 P θ k)).re)
      ε₀ := by
  simp_rw [lagrangian_add_smul_adjoint]
  let c := lagrangian H0 model dt P0 PT K ρ P Λ θ
  let d := ∑ k : Fin K, (frobeniusInner (δΛ k) (mmutResidual H0 model dt P0 P θ k)).re
  have hsub : HasDerivAt (fun ε : ℝ ↦ c - ε * d) (0 - 1 * d) ε₀ :=
    (hasDerivAt_const ε₀ c).fun_sub ((hasDerivAt_id ε₀).mul_const d)
  simpa [c, d] using hsub

/-- For `0 < K`, directional stationarity of `lagrangian H0 model dt P0 PT K ρ P · θ` with respect
to all adjoint variations `Λ, δΛ` holds if and only if `P` is the feasible MMUT trajectory
`feasibleStateSeq H0 model dt P0 K θ`. -/
theorem adjoint_stationarity_iff_eq_feasibleStateSeq
    (H0 : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
    (model : DipoleControlModel N M) (dt : ℝ) (P0 PT : Matrix (Fin N) (Fin N) ℂ)
    (K : ℕ) (hK : 0 < K) (ρ : ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℂ)
    (θ : EuclideanSpace ℝ (Fin M)) :
    (∀ Λ δΛ : Fin K → Matrix (Fin N) (Fin N) ℂ,
        HasDerivAt (fun ε : ℝ ↦ lagrangian H0 model dt P0 PT K ρ P (Λ + ε • δΛ) θ) 0 0) ↔
      P = feasibleStateSeq H0 model dt P0 K θ := by
  rw [← mmutResidual_eq_zero_iff]
  constructor
  · intro hstat
    have hvanish : ∀ j : Fin K, mmutResidual H0 model dt P0 P θ j = 0 := by
      intro j
      refine eq_zero_of_forall_re_frobeniusInner_eq_zero fun Y ↦ ?_
      let δΛ : Fin K → Matrix (Fin N) (Fin N) ℂ := Pi.single j Y
      have hd := hasDerivAt_lagrangian_adjoint H0 model dt P0 PT K ρ P 0 δΛ θ 0
      have huniq := (hstat 0 δΛ).unique hd
      have hsum :
          (∑ i : Fin K,
            (frobeniusInner (δΛ i) (mmutResidual H0 model dt P0 P θ i)).re) =
            (frobeniusInner Y (mmutResidual H0 model dt P0 P θ j)).re := by
        rw [Finset.sum_eq_single j]
        · simp [δΛ]
        · intro i _ hi
          simp [δΛ, Pi.single_eq_of_ne hi]
        · intro hjmem
          exact False.elim (hjmem (Finset.mem_univ j))
      rw [hsum] at huniq
      rw [re_frobeniusInner_swap]
      linarith [huniq]
    intro k
    rcases Nat.eq_zero_or_pos k.1 with hk0 | _
    · have hk' : k = ⟨0, hK⟩ := Fin.ext hk0
      rw [hk']
      exact hvanish ⟨0, hK⟩
    · exact hvanish k
  · intro hres Λ δΛ
    have hsum :
        (- ∑ k : Fin K, (frobeniusInner (δΛ k) (mmutResidual H0 model dt P0 P θ k)).re) = 0 := by
      simp [hres]
    simpa [hsum] using hasDerivAt_lagrangian_adjoint H0 model dt P0 PT K ρ P Λ δΛ θ 0

end OptimalControl

section TwoLevelBenchmark

/-- Ground-state density matrix `P_0 = diag(0, 1)` for the two-level `2`-electron benchmark. -/
def twoLevelP0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![0, 1]

/-- Unfolding lemma for `twoLevelP0`. -/
theorem twoLevelP0_def :
    twoLevelP0 = Matrix.diagonal ![0, 1] := by
  unfold twoLevelP0
  rfl

/-- Excited target density matrix `P_T = diag(1, 0)` for the two-level `2`-electron benchmark. -/
def twoLevelPT : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, 0]

/-- Unfolding lemma for `twoLevelPT`. -/
theorem twoLevelPT_def :
    twoLevelPT = Matrix.diagonal ![1, 0] := by
  unfold twoLevelPT
  rfl

/-- `twoLevelP0` is Hermitian. -/
theorem isHermitian_twoLevelP0 : twoLevelP0.IsHermitian := by
  rw [twoLevelP0_def, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp

/-- `twoLevelP0` is idempotent. -/
theorem twoLevelP0_idem : twoLevelP0 * twoLevelP0 = twoLevelP0 := by
  rw [twoLevelP0_def, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `twoLevelP0` has real trace equal to `1`. -/
theorem trace_re_twoLevelP0 : twoLevelP0.trace.re = (2 : ℝ) / 2 := by
  rw [twoLevelP0_def, Matrix.trace_diagonal]
  simp

/-- `twoLevelPT` is Hermitian. -/
theorem isHermitian_twoLevelPT : twoLevelPT.IsHermitian := by
  rw [twoLevelPT_def, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp

/-- `twoLevelPT` is idempotent. -/
theorem twoLevelPT_idem : twoLevelPT * twoLevelPT = twoLevelPT := by
  rw [twoLevelPT_def, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Joint non-vacuity witness on the two-level `2`-electron dipole control system: the discrete
objective is bounded below by `-(ρ / 2)` for any field-free Hermiticity-preserving `H0`. -/
theorem twoLevel_discreteObjective_bound
    {H0 : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hH0 : ∀ Q, Q.IsHermitian → (H0 Q).IsHermitian)
    (dt : ℝ) (K : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : EuclideanSpace ℝ (Fin 1)) :
    -(ρ / 2) ≤ discreteObjective H0 twoLevelModel dt twoLevelP0 twoLevelPT K ρ θ := by
  have hbound :=
    discreteObjective_ge_neg_bound (H0 := H0) hH0 (model := twoLevelModel) (dt := dt)
      (P0 := twoLevelP0) (PT := twoLevelPT) (K := K) (ρ := ρ) 2 hρ
      isHermitian_twoLevelP0 twoLevelP0_idem trace_re_twoLevelP0
      isHermitian_twoLevelPT twoLevelPT_idem (θ := θ)
  norm_num at hbound
  exact hbound

end TwoLevelBenchmark

end Papers.arxiv_2412_03672

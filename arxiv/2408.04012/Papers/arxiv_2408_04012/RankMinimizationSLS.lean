module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Laurent Bako, Necmiye Ozay,
   "Minimal L2-Consistent Data-Transmission", arXiv:2408.04012 (v1),
   https://arxiv.org/abs/2408.04012v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04012.ApproxCausalFactorization
public import Papers.arxiv_2408_04012.Robustness

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# Rank Minimization Reformulations, System Level Synthesis, and 4-Step Synthesis Procedure

This module formalizes Section III-A (Lemma 1), Section III-B (Lemma 2 and Theorem 1), and the
4-step controller synthesis procedure of Section IV-B in Aspeel, Bako, and Ozay:

- `IsFeasibleFeedbackGain`, `IsOptimalFeedbackGain`, `feasibleFeedbackGain_of_feasibleController`,
  `feasibleController_of_feasibleFeedbackGain`, and `lemma1_rank_minimization_equivalence`:
  equivalence between the minimal transmission count problem (Problem 1) and rank minimization
  over causal block-lower-triangular state-feedback gains `K` (Lemma 1).
- `IsFeasibleSLSResponse`, `IsOptimalSLSResponse`, and `lemma2_sls_parameterization`:
  finite-horizon System Level Synthesis (SLS) parameterization of causal state-feedback laws and
  rank preservation `rank Φ_u = rank K` (Lemma 2).
- `feasibleFeedbackGain_iff_feasibleSLSResponse` and `theorem1_min_rank_SLS`:
  equivalence between minimal transmission count synthesis and rank minimization of `Φ_u` over the
  convex SLS feasibility set (Theorem 1).
- `four_step_synthesis_procedure` and `four_step_synthesis_exact_rank`:
  end-to-end guarantee for the 4-step synthesis pipeline combining SLS feasibility under the
  tightened gain threshold `robustGammaEps`, greedy approximate causal factorization (Algorithm 1),
  and encoder-decoder controller realization.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2408_04012

open scoped _root_.Matrix _root_.MatrixOrder _root_.Matrix.Norms.L2Operator

/-! ### 1. Feasible Feedback Gains and Lemma 1 (`thm:prob:K`) -/

section FeedbackGainRankMinimization

/-- A block-lower-triangular state-feedback gain `K` is feasible over horizon `T` for
$\ell_2$-gain bound `γ` if the feedback law `u t = (K *ᵥ stackVec x) (t, ·)` achieves
`HasL2GainBound A B D Q R γ`. -/
@[expose]
def IsFeasibleFeedbackGain {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ)
    (K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) : Prop :=
  K.IsBlockLowerTriangular ∧
    HasL2GainBound A B D Q R γ (fun x t i ↦ (K *ᵥ Matrix.stackVec x) (t, i))

/-- Definitional unfolding of `IsFeasibleFeedbackGain`. -/
lemma isFeasibleFeedbackGain_def {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ)
    (K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    IsFeasibleFeedbackGain A B D Q R γ K =
      (K.IsBlockLowerTriangular ∧
        HasL2GainBound A B D Q R γ (fun x t i ↦ (K *ᵥ Matrix.stackVec x) (t, i))) :=
  rfl

/-- Characterization of `IsFeasibleFeedbackGain`. -/
@[simp]
lemma isFeasibleFeedbackGain_iff {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {γ : ℝ}
    {K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ} :
    IsFeasibleFeedbackGain A B D Q R γ K ↔
      (K.IsBlockLowerTriangular ∧
        HasL2GainBound A B D Q R γ (fun x t i ↦ (K *ᵥ Matrix.stackVec x) (t, i))) :=
  Iff.rfl

/-- A block-lower-triangular state-feedback gain `K` is rank-optimal over horizon `T` for
$\ell_2$-gain bound `γ` if it is feasible and has minimum rank among all feasible feedback gains.
-/
@[expose]
def IsOptimalFeedbackGain {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ)
    (K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) : Prop :=
  IsFeasibleFeedbackGain A B D Q R γ K ∧
    ∀ K' : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ,
      IsFeasibleFeedbackGain A B D Q R γ K' → K.rank ≤ K'.rank

/-- Definitional unfolding of `IsOptimalFeedbackGain`. -/
lemma isOptimalFeedbackGain_def {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ)
    (K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    IsOptimalFeedbackGain A B D Q R γ K =
      (IsFeasibleFeedbackGain A B D Q R γ K ∧
        ∀ K' : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ,
          IsFeasibleFeedbackGain A B D Q R γ K' → K.rank ≤ K'.rank) :=
  rfl

/-- Characterization of `IsOptimalFeedbackGain`. -/
@[simp]
lemma isOptimalFeedbackGain_iff {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {γ : ℝ}
    {K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ} :
    IsOptimalFeedbackGain A B D Q R γ K ↔
      (IsFeasibleFeedbackGain A B D Q R γ K ∧
        ∀ K' : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ,
          IsFeasibleFeedbackGain A B D Q R γ K' → K.rank ≤ K'.rank) :=
  Iff.rfl

private lemma controller_control_eq_gainMatrix_mulVec {T r : ℕ} {n_x n_u : Type*}
    [Fintype n_x] (ctrl : EncoderDecoderController T n_x n_u r) :
    ctrl.control = fun x t i ↦ (ctrl.gainMatrix *ᵥ Matrix.stackVec x) (t, i) := by
  ext x t i
  exact congrFun (ctrl.stackVec_control_eq x) (t, i)

/-- Any `r`-message encoder-decoder controller achieving finite-horizon $\ell_2$-gain bound `γ`
induces a feasible block-lower-triangular state-feedback gain `ctrl.gainMatrix` of rank at most
`r`. -/
theorem feasibleFeedbackGain_of_feasibleController {T r : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {γ : ℝ}
    {ctrl : EncoderDecoderController T n_x n_u r}
    (hctrl : HasL2GainBound A B D Q R γ ctrl.control) :
    IsFeasibleFeedbackGain A B D Q R γ ctrl.gainMatrix ∧ ctrl.gainMatrix.rank ≤ r := by
  rw [controller_control_eq_gainMatrix_mulVec] at hctrl
  exact ⟨⟨ctrl.isBlockLowerTriangular_gainMatrix, hctrl⟩,
    rank_le_band_of_isCausalFactorization ctrl.isCausalFactorization_gainMatrix⟩

/-- Any exact causal factorization `(D_mat, E_mat)` of a feasible feedback gain `K` yields an
encoder-decoder controller `EncoderDecoderController.ofCausalConstraint` with gain matrix `K` and
finite-horizon $\ell_2$-gain at most `γ`. -/
theorem hasL2GainBound_of_isCausalFactorization {T r : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {γ : ℝ}
    {K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    {D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ}
    (hK : IsFeasibleFeedbackGain A B D Q R γ K)
    (hc : IsCausalFactorization K D_mat E_mat) :
    (EncoderDecoderController.ofCausalConstraint hc.2.2).gainMatrix = K ∧
      HasL2GainBound A B D Q R γ
        (EncoderDecoderController.ofCausalConstraint hc.2.2).control := by
  rcases hc with ⟨_, hmul, hcons⟩
  have hgain_eq :
      (EncoderDecoderController.ofCausalConstraint hcons).gainMatrix = K := by
    rw [EncoderDecoderController.gainMatrix_ofCausalConstraint, ← hmul]
  refine ⟨hgain_eq, ?_⟩
  rw [controller_control_eq_gainMatrix_mulVec, hgain_eq]
  exact hK.2

/-- Every feasible feedback gain `K` is realized by an encoder-decoder controller of
transmission count `K.rank` achieving `HasL2GainBound A B D Q R γ`, so `K.rank` is a feasible
transmission count. -/
theorem feasibleController_of_feasibleFeedbackGain {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {γ : ℝ}
    {K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    (hK : IsFeasibleFeedbackGain A B D Q R γ K) :
    (∃ ctrl : EncoderDecoderController T n_x n_u K.rank,
      ctrl.gainMatrix = K ∧ HasL2GainBound A B D Q R γ ctrl.control) ∧
      IsFeasibleTransmissionCount T A B D Q R γ K.rank := by
  obtain ⟨D_mat, E_mat, hc⟩ := exists_exact_causal_factorization hK.1
  obtain ⟨hgain_eq, hgain_ctrl⟩ := hasL2GainBound_of_isCausalFactorization hK hc
  let ctrl := EncoderDecoderController.ofCausalConstraint hc.2.2
  exact ⟨⟨ctrl, hgain_eq, hgain_ctrl⟩, ⟨ctrl, hgain_ctrl⟩⟩

/-- **Lemma 1** (`thm:prob:K`):
1. A transmission count `r` is feasible for Problem 1 if and only if there exists a feasible
   block-lower-triangular feedback gain `K` with `K.rank ≤ r`.
2. If `K_star` is rank-optimal among feasible feedback gains and `(D_mat, E_mat)` is an exact
   causal factorization of `K_star` with band `K_star.rank`, then `K_star.rank` is optimal for
   Problem 1 and the induced encoder-decoder controller achieves `HasL2GainBound A B D Q R γ`.
3. Conversely, any optimal `(r, ctrl)` for Problem 1 satisfies `r = ctrl.gainMatrix.rank` and
   `IsOptimalFeedbackGain A B D Q R γ ctrl.gainMatrix`. -/
theorem lemma1_rank_minimization_equivalence {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ) :
    (∀ r : ℕ, IsFeasibleTransmissionCount T A B D Q R γ r ↔
      ∃ K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ,
        IsFeasibleFeedbackGain A B D Q R γ K ∧ K.rank ≤ r) ∧
    (∀ {K_star : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
      {D_mat : Matrix (Fin (T + 1) × n_u) (Fin K_star.rank) ℝ}
      {E_mat : Matrix (Fin K_star.rank) (Fin (T + 1) × n_x) ℝ},
      IsOptimalFeedbackGain A B D Q R γ K_star →
      ∀ (hc : IsCausalFactorization K_star D_mat E_mat),
        IsOptimalTransmissionCount T A B D Q R γ K_star.rank ∧
          (EncoderDecoderController.ofCausalConstraint hc.2.2).gainMatrix = K_star ∧
          HasL2GainBound A B D Q R γ
            (EncoderDecoderController.ofCausalConstraint hc.2.2).control) ∧
    (∀ {r : ℕ} {ctrl : EncoderDecoderController T n_x n_u r},
      IsOptimalTransmissionCount T A B D Q R γ r →
      HasL2GainBound A B D Q R γ ctrl.control →
      r = ctrl.gainMatrix.rank ∧ IsOptimalFeedbackGain A B D Q R γ ctrl.gainMatrix) := by
  have hpart1 :
      ∀ r : ℕ, IsFeasibleTransmissionCount T A B D Q R γ r ↔
        ∃ K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ,
          IsFeasibleFeedbackGain A B D Q R γ K ∧ K.rank ≤ r := by
    intro r
    constructor
    · rintro ⟨ctrl, hctrl⟩
      obtain ⟨hK, hrank⟩ := feasibleFeedbackGain_of_feasibleController hctrl
      exact ⟨ctrl.gainMatrix, hK, hrank⟩
    · rintro ⟨K, hK, hrank⟩
      obtain ⟨⟨ctrl, _, hctrl⟩, _⟩ := feasibleController_of_feasibleFeedbackGain hK
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrank
      let ctrl' : EncoderDecoderController T n_x n_u (K.rank + m) :=
        { txTime := fun k ↦
            if hk : k.val < K.rank then ctrl.txTime ⟨k.val, hk⟩ else ⟨T, Nat.lt_succ_self T⟩
          mono_txTime := fun a b hab ↦ by
            dsimp only
            split_ifs with ha hb hb
            · exact ctrl.mono_txTime hab
            · exact Fin.le_last _
            · exact False.elim (ha (lt_of_le_of_lt hab hb))
            · exact le_rfl
          enc := fun k τ j ↦ if hk : k.val < K.rank then ctrl.enc ⟨k.val, hk⟩ τ j else 0
          dec := fun t k i ↦ if hk : k.val < K.rank then ctrl.dec t ⟨k.val, hk⟩ i else 0 }
      have hgain_eq : ctrl'.gainMatrix = ctrl.gainMatrix := by
        ext p q
        simp only [EncoderDecoderController.gainMatrix_apply, Matrix.mul_apply,
          EncoderDecoderController.decMatrix_apply, EncoderDecoderController.encMatrix_apply,
          ctrl', Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd]
        have hleft :
            (∑ k : Fin K.rank,
              (if (if hk : k.val < K.rank then ctrl.txTime ⟨k.val, hk⟩
                    else ⟨T, Nat.lt_succ_self T⟩) ≤ p.1 then
                if hk : k.val < K.rank then ctrl.dec p.1 ⟨k.val, hk⟩ p.2 else 0
              else 0) *
              if q.1 ≤ (if hk : k.val < K.rank then ctrl.txTime ⟨k.val, hk⟩
                    else ⟨T, Nat.lt_succ_self T⟩) then
                if hk : k.val < K.rank then ctrl.enc ⟨k.val, hk⟩ q.1 q.2 else 0
              else 0) =
            ∑ k : Fin K.rank,
              (if ctrl.txTime k ≤ p.1 then ctrl.dec p.1 k p.2 else 0) *
                if q.1 ≤ ctrl.txTime k then ctrl.enc k q.1 q.2 else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [k.isLt]
        have hright :
            (∑ k : Fin m,
              (if (if hk : K.rank + k.val < K.rank then ctrl.txTime ⟨K.rank + k.val, hk⟩
                    else ⟨T, Nat.lt_succ_self T⟩) ≤ p.1 then
                if hk : K.rank + k.val < K.rank then
                  ctrl.dec p.1 ⟨K.rank + k.val, hk⟩ p.2
                else 0
              else 0) *
              if q.1 ≤ (if hk : K.rank + k.val < K.rank then ctrl.txTime ⟨K.rank + k.val, hk⟩
                    else ⟨T, Nat.lt_succ_self T⟩) then
                if hk : K.rank + k.val < K.rank then
                  ctrl.enc ⟨K.rank + k.val, hk⟩ q.1 q.2
                else 0
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hnot : ¬ K.rank + k.val < K.rank := by omega
          simp [hnot]
        rw [hleft, hright, add_zero]
      have hctrl_eq : ctrl'.control = ctrl.control := by
        rw [controller_control_eq_gainMatrix_mulVec, controller_control_eq_gainMatrix_mulVec,
          hgain_eq]
      exact ⟨ctrl', hctrl_eq ▸ hctrl⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro K_star D_mat E_mat ⟨hK_star, hmin⟩ hc
    obtain ⟨hgain_eq, hgain_ctrl⟩ := hasL2GainBound_of_isCausalFactorization hK_star hc
    refine ⟨⟨(feasibleController_of_feasibleFeedbackGain hK_star).2, fun r' hr' ↦ ?_⟩,
      hgain_eq, hgain_ctrl⟩
    obtain ⟨K', hK', hrank'⟩ := (hpart1 r').mp hr'
    exact (hmin K' hK').trans hrank'
  · intro r ctrl ⟨_, hmin_r⟩ hctrl
    obtain ⟨hK, hrank_le⟩ := feasibleFeedbackGain_of_feasibleController hctrl
    have hfeas_rank : IsFeasibleTransmissionCount T A B D Q R γ ctrl.gainMatrix.rank :=
      (feasibleController_of_feasibleFeedbackGain hK).2
    have hr_eq : r = ctrl.gainMatrix.rank := le_antisymm (hmin_r _ hfeas_rank) hrank_le
    refine ⟨hr_eq, ⟨hK, fun K' hK' ↦ ?_⟩⟩
    have hfeas' : IsFeasibleTransmissionCount T A B D Q R γ K'.rank :=
      (feasibleController_of_feasibleFeedbackGain hK').2
    calc ctrl.gainMatrix.rank
        = r := hr_eq.symm
      _ ≤ K'.rank := hmin_r _ hfeas'

end FeedbackGainRankMinimization

/-! ### 2. System Level Synthesis Parameterization and Lemma 2 (`thm:SLS`) -/

section SLSParameterization

/-- A pair of system-response matrices `(Φ_x, Φ_u)` is SLS-feasible over horizon `T` for
$\ell_2$-gain bound `γ` if it satisfies `Matrix.IsSLSAchievable T A B Φ_x Φ_u` and the weighted
disturbance-to-response Euclidean operator norm bound `≤ γ`. -/
@[expose]
def IsFeasibleSLSResponse {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    [Fintype n_w] [DecidableEq n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ)
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) : Prop :=
  Matrix.IsSLSAchievable T A B Φ_x Φ_u ∧
    ‖slsPerfWeightMatrix T Q R * slsStackedResponse Φ_x Φ_u *
      Matrix.disturbanceInputLift T D‖ ≤ γ

/-- Definitional unfolding of `IsFeasibleSLSResponse`. -/
lemma isFeasibleSLSResponse_def {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    [Fintype n_w] [DecidableEq n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ)
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    IsFeasibleSLSResponse A B D Q R γ Φ_x Φ_u =
      (Matrix.IsSLSAchievable T A B Φ_x Φ_u ∧
        ‖slsPerfWeightMatrix T Q R * slsStackedResponse Φ_x Φ_u *
          Matrix.disturbanceInputLift T D‖ ≤ γ) :=
  rfl

/-- Characterization of `IsFeasibleSLSResponse`. -/
@[simp]
lemma isFeasibleSLSResponse_iff {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    [Fintype n_w] [DecidableEq n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {γ : ℝ}
    {Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ}
    {Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ} :
    IsFeasibleSLSResponse A B D Q R γ Φ_x Φ_u ↔
      (Matrix.IsSLSAchievable T A B Φ_x Φ_u ∧
        ‖slsPerfWeightMatrix T Q R * slsStackedResponse Φ_x Φ_u *
          Matrix.disturbanceInputLift T D‖ ≤ γ) :=
  Iff.rfl

/-- A pair of system-response matrices `(Φ_x, Φ_u)` is rank-optimal over horizon `T` for
$\ell_2$-gain bound `γ` if it is SLS-feasible and minimizes `Φ_u.rank` among all SLS-feasible
pairs. -/
@[expose]
def IsOptimalSLSResponse {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    [Fintype n_w] [DecidableEq n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ)
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) : Prop :=
  IsFeasibleSLSResponse A B D Q R γ Φ_x Φ_u ∧
    ∀ (Φ_x' : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
      (Φ_u' : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ),
      IsFeasibleSLSResponse A B D Q R γ Φ_x' Φ_u' → Φ_u.rank ≤ Φ_u'.rank

/-- Definitional unfolding of `IsOptimalSLSResponse`. -/
lemma isOptimalSLSResponse_def {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    [Fintype n_w] [DecidableEq n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) (γ : ℝ)
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    IsOptimalSLSResponse A B D Q R γ Φ_x Φ_u =
      (IsFeasibleSLSResponse A B D Q R γ Φ_x Φ_u ∧
        ∀ (Φ_x' : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
          (Φ_u' : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ),
          IsFeasibleSLSResponse A B D Q R γ Φ_x' Φ_u' → Φ_u.rank ≤ Φ_u'.rank) :=
  rfl

/-- Characterization of `IsOptimalSLSResponse`. -/
@[simp]
lemma isOptimalSLSResponse_iff {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    [Fintype n_w] [DecidableEq n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} {R : Matrix n_u n_u ℝ} {γ : ℝ}
    {Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ}
    {Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ} :
    IsOptimalSLSResponse A B D Q R γ Φ_x Φ_u ↔
      (IsFeasibleSLSResponse A B D Q R γ Φ_x Φ_u ∧
        ∀ (Φ_x' : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
          (Φ_u' : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ),
          IsFeasibleSLSResponse A B D Q R γ Φ_x' Φ_u' → Φ_u.rank ≤ Φ_u'.rank) :=
  Iff.rfl

private lemma rank_mul_eq_left_of_isUnit {m n R : Type*}
    [CommRing R] [Fintype n] [DecidableEq n]
    (B : Matrix m n R) {A : Matrix n n R} (hu : IsUnit A) :
    (B * A).rank = B.rank :=
  Matrix.rank_mul_eq_left_of_isUnit_det A B ((Matrix.isUnit_iff_isUnit_det A).mp hu)

private lemma rank_mul_inv_eq_left_of_isUnit {m n R : Type*}
    [CommRing R] [Fintype n] [DecidableEq n]
    (B : Matrix m n R) {A : Matrix n n R} (hu : IsUnit A) :
    (B * A⁻¹).rank = B.rank := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  have hdet_inv : IsUnit A⁻¹.det :=
    isUnit_iff_exists_inv.mpr
      ⟨A.det, by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul A hdet, Matrix.det_one]⟩
  exact Matrix.rank_mul_eq_left_of_isUnit_det A⁻¹ B hdet_inv

private lemma isUnit_slsStateResponse {n_x n_u R : Type*}
    [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    {K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R}
    (hK : K.IsBlockLowerTriangular) :
    IsUnit (Matrix.slsStateResponse T A B K) :=
  (Matrix.sls_feedback_of_achievable T A B (0 : Matrix n_x n_x R)
    (Matrix.sls_achievable_of_feedback T A B (0 : Matrix n_x n_x R) hK).1).1

private lemma slsInputResponse_mul_slsStateResponse_inv {n_x n_u R : Type*}
    [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    {K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R}
    (hK : K.IsBlockLowerTriangular) :
    Matrix.slsInputResponse T A B K * (Matrix.slsStateResponse T A B K)⁻¹ = K := by
  have hdet : IsUnit (Matrix.slsStateResponse T A B K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_slsStateResponse T A B hK)
  rw [Matrix.slsInputResponse_def, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
    Matrix.mul_one]

private lemma rank_slsInputResponse_eq {n_x n_u R : Type*}
    [CommRing R] [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    (T : ℕ) (A : Matrix n_x n_x R) (B : Matrix n_x n_u R)
    {K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) R}
    (hK : K.IsBlockLowerTriangular) :
    (Matrix.slsInputResponse T A B K).rank = K.rank := by
  rw [Matrix.slsInputResponse_def]
  exact rank_mul_eq_left_of_isUnit K (isUnit_slsStateResponse T A B hK)

/-- **Lemma 2** (`thm:SLS`):
1. For every block-lower-triangular feedback gain `K`, the system responses
   `(Φ_x, Φ_u) := (Matrix.slsStateResponse T A B K, Matrix.slsInputResponse T A B K)` satisfy
   `Matrix.IsSLSAchievable T A B Φ_x Φ_u`, realize the closed-loop trajectory response
   `[x; u] = [Φ_x; Φ_u] *ᵥ (disturbanceInputLift T D *ᵥ [x₀; w])`, and obey
   `Φ_u * Φ_x⁻¹ = K` with `Φ_u.rank = K.rank`.
2. Conversely, for any SLS-achievable pair `(Φ_x, Φ_u)`, `Φ_x` is invertible (`IsUnit Φ_x`),
   `K := Φ_u * Φ_x⁻¹` is block lower triangular, realizes the closed-loop system response, and
   satisfies `Φ_u.rank = K.rank`. -/
theorem lemma2_sls_parameterization {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [Fintype n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ) :
    (∀ {K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ},
      K.IsBlockLowerTriangular →
      Matrix.IsSLSAchievable T A B
        (Matrix.slsStateResponse T A B K) (Matrix.slsInputResponse T A B K) ∧
      (∀ (x : Fin (T + 1) → n_x → ℝ) (u : Fin (T + 1) → n_u → ℝ) (w : Fin T → n_w → ℝ),
        IsStateTrajectory A B D x u w →
        Matrix.stackVec u = K *ᵥ Matrix.stackVec x →
        Matrix.stackVec x =
          Matrix.slsStateResponse T A B K *ᵥ
            (Matrix.disturbanceInputLift T D *ᵥ Sum.elim (x 0) (Matrix.stackVec w)) ∧
        Matrix.stackVec u =
          Matrix.slsInputResponse T A B K *ᵥ
            (Matrix.disturbanceInputLift T D *ᵥ Sum.elim (x 0) (Matrix.stackVec w))) ∧
      Matrix.slsInputResponse T A B K * (Matrix.slsStateResponse T A B K)⁻¹ = K ∧
      (Matrix.slsInputResponse T A B K).rank = K.rank) ∧
    (∀ {Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ}
      {Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ},
      Matrix.IsSLSAchievable T A B Φ_x Φ_u →
      IsUnit Φ_x ∧
      (Φ_u * Φ_x⁻¹).IsBlockLowerTriangular ∧
      (∀ (x₀ : n_x → ℝ) (w : Fin T → n_w → ℝ),
        let d := Matrix.disturbanceInputLift T D *ᵥ Sum.elim x₀ (Matrix.stackVec w)
        let xVec := Φ_x *ᵥ d
        let uVec := Φ_u *ᵥ d
        uVec = (Φ_u * Φ_x⁻¹) *ᵥ xVec ∧
          (fun i ↦ xVec (0, i)) = x₀ ∧
          IsStateTrajectory A B D (fun t i ↦ xVec (t, i)) (fun t i ↦ uVec (t, i)) w) ∧
      Φ_u.rank = (Φ_u * Φ_x⁻¹).rank) := by
  refine ⟨?_, ?_⟩
  · intro K hK
    obtain ⟨hach, hresp⟩ := Matrix.sls_achievable_of_feedback T A B D hK
    exact ⟨hach, fun x u w htraj huK ↦ hresp x u w (isStateTrajectory_iff.mp htraj) huK,
      slsInputResponse_mul_slsStateResponse_inv T A B hK, rank_slsInputResponse_eq T A B hK⟩
  · intro Φ_x Φ_u hΦ
    obtain ⟨huΦx, hK_blt, hconv⟩ := Matrix.sls_feedback_of_achievable T A B D hΦ
    refine ⟨huΦx, hK_blt, fun x₀ w ↦ ?_, (rank_mul_inv_eq_left_of_isUnit Φ_u huΦx).symm⟩
    obtain ⟨hu_eq, hx0_eq, hdyn⟩ := hconv x₀ w
    exact ⟨hu_eq, hx0_eq, isStateTrajectory_iff.mpr hdyn⟩

end SLSParameterization

/-! ### 3. Minimal-Rank SLS Reformulation and Theorem 1 (`thm:min_rank_SLS`) -/

section MinRankSLS

/-- Equivalence between feasible state-feedback gains `K` and feasible SLS system responses
`(Φ_x, Φ_u)` with `Φ_u.rank = K.rank` for positive semidefinite weights `Q`, `R` and `γ ≥ 0`. -/
theorem feasibleFeedbackGain_iff_feasibleSLSResponse {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    [Fintype n_w] [DecidableEq n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} (hQ : Q.PosSemidef)
    {R : Matrix n_u n_u ℝ} (hR : R.PosSemidef)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ {K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ},
      IsFeasibleFeedbackGain A B D Q R γ K →
      IsFeasibleSLSResponse A B D Q R γ
        (Matrix.slsStateResponse T A B K) (Matrix.slsInputResponse T A B K) ∧
      (Matrix.slsInputResponse T A B K).rank = K.rank) ∧
    (∀ {Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ}
      {Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ},
      IsFeasibleSLSResponse A B D Q R γ Φ_x Φ_u →
      IsFeasibleFeedbackGain A B D Q R γ (Φ_u * Φ_x⁻¹) ∧
      (Φ_u * Φ_x⁻¹).rank = Φ_u.rank) := by
  refine ⟨?_, ?_⟩
  · rintro K ⟨hK_blt, hK_gain⟩
    have hach : Matrix.IsSLSAchievable T A B
        (Matrix.slsStateResponse T A B K) (Matrix.slsInputResponse T A B K) :=
      (Matrix.sls_achievable_of_feedback T A B D hK_blt).1
    have hK_eq : Matrix.slsInputResponse T A B K * (Matrix.slsStateResponse T A B K)⁻¹ = K :=
      slsInputResponse_mul_slsStateResponse_inv T A B hK_blt
    have hnorm :
        ‖slsPerfWeightMatrix T Q R *
          slsStackedResponse (Matrix.slsStateResponse T A B K) (Matrix.slsInputResponse T A B K) *
          Matrix.disturbanceInputLift T D‖ ≤ γ := by
      refine (sls_norm_le_iff_l2GainBound hQ hR hγ hach).mpr ?_
      simpa [hK_eq] using hK_gain
    exact ⟨⟨hach, hnorm⟩, rank_slsInputResponse_eq T A B hK_blt⟩
  · rintro Φ_x Φ_u ⟨hach, hnorm⟩
    obtain ⟨huΦx, hK_blt, _⟩ := Matrix.sls_feedback_of_achievable T A B D hach
    have hK_gain := (sls_norm_le_iff_l2GainBound hQ hR hγ hach).mp hnorm
    exact ⟨⟨hK_blt, hK_gain⟩, rank_mul_inv_eq_left_of_isUnit Φ_u huΦx⟩

/-- **Theorem 1** (`thm:min_rank_SLS`): for positive semidefinite weights `Q`, `R` and `γ ≥ 0`,
1. A transmission count `r` is feasible for Problem 1 if and only if there exists an
   SLS-feasible pair `(Φ_x, Φ_u)` with `Φ_u.rank ≤ r`.
2. If `(Φ_x_star, Φ_u_star)` is rank-optimal among SLS-feasible pairs and `(D_mat, E_mat)` is an
   exact causal factorization of `K_star := Φ_u_star * Φ_x_star⁻¹` with band `Φ_u_star.rank`,
   then `Φ_u_star.rank` is optimal for Problem 1 and the induced encoder-decoder controller
   achieves `HasL2GainBound A B D Q R γ`.
3. Conversely, any optimal `(r, ctrl)` for Problem 1 induces rank-optimal SLS system responses
   `(Matrix.slsStateResponse T A B ctrl.gainMatrix, Matrix.slsInputResponse T A B ctrl.gainMatrix)`
   with `(Matrix.slsInputResponse T A B ctrl.gainMatrix).rank = r`. -/
theorem theorem1_min_rank_SLS {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    [Fintype n_w] [DecidableEq n_w]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ)
    {Q : Matrix n_x n_x ℝ} (hQ : Q.PosSemidef)
    {R : Matrix n_u n_u ℝ} (hR : R.PosSemidef)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ r : ℕ, IsFeasibleTransmissionCount T A B D Q R γ r ↔
      ∃ (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
        (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ),
        IsFeasibleSLSResponse A B D Q R γ Φ_x Φ_u ∧ Φ_u.rank ≤ r) ∧
    (∀ {Φ_x_star : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ}
      {Φ_u_star : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
      {D_mat : Matrix (Fin (T + 1) × n_u) (Fin Φ_u_star.rank) ℝ}
      {E_mat : Matrix (Fin Φ_u_star.rank) (Fin (T + 1) × n_x) ℝ},
      IsOptimalSLSResponse A B D Q R γ Φ_x_star Φ_u_star →
      ∀ (hc : IsCausalFactorization (Φ_u_star * Φ_x_star⁻¹) D_mat E_mat),
        IsOptimalTransmissionCount T A B D Q R γ Φ_u_star.rank ∧
          (EncoderDecoderController.ofCausalConstraint hc.2.2).gainMatrix =
            Φ_u_star * Φ_x_star⁻¹ ∧
          HasL2GainBound A B D Q R γ
            (EncoderDecoderController.ofCausalConstraint hc.2.2).control) ∧
    (∀ {r : ℕ} {ctrl : EncoderDecoderController T n_x n_u r},
      IsOptimalTransmissionCount T A B D Q R γ r →
      HasL2GainBound A B D Q R γ ctrl.control →
      IsOptimalSLSResponse A B D Q R γ
        (Matrix.slsStateResponse T A B ctrl.gainMatrix)
        (Matrix.slsInputResponse T A B ctrl.gainMatrix) ∧
      (Matrix.slsInputResponse T A B ctrl.gainMatrix).rank = r) := by
  obtain ⟨hlem1_1, _, hlem1_3⟩ := lemma1_rank_minimization_equivalence A B D Q R γ
  obtain ⟨hK_to_SLS, hSLS_to_K⟩ :=
    feasibleFeedbackGain_iff_feasibleSLSResponse (T := T) (A := A) (B := B) (D := D) hQ hR hγ
  have hpart1 :
      ∀ r : ℕ, IsFeasibleTransmissionCount T A B D Q R γ r ↔
        ∃ (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
          (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ),
          IsFeasibleSLSResponse A B D Q R γ Φ_x Φ_u ∧ Φ_u.rank ≤ r := by
    intro r
    rw [hlem1_1 r]
    constructor
    · rintro ⟨K, hK, hrank⟩
      obtain ⟨hΦ, hrank_eq⟩ := hK_to_SLS hK
      exact ⟨Matrix.slsStateResponse T A B K, Matrix.slsInputResponse T A B K, hΦ,
        hrank_eq.symm ▸ hrank⟩
    · rintro ⟨Φ_x, Φ_u, hΦ, hrank⟩
      obtain ⟨hK, hrank_eq⟩ := hSLS_to_K hΦ
      exact ⟨Φ_u * Φ_x⁻¹, hK, hrank_eq.symm ▸ hrank⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro Φ_x_star Φ_u_star D_mat E_mat ⟨hΦ_star, hmin_SLS⟩ hc
    obtain ⟨hK_star, _⟩ := hSLS_to_K hΦ_star
    obtain ⟨hgain_eq, hgain_ctrl⟩ := hasL2GainBound_of_isCausalFactorization hK_star hc
    let ctrl := EncoderDecoderController.ofCausalConstraint hc.2.2
    refine ⟨⟨⟨ctrl, hgain_ctrl⟩, fun r' hr' ↦ ?_⟩, hgain_eq, hgain_ctrl⟩
    obtain ⟨Φ_x', Φ_u', hΦ', hrank'⟩ := (hpart1 r').mp hr'
    exact (hmin_SLS Φ_x' Φ_u' hΦ').trans hrank'
  · intro r ctrl hopt_r hctrl
    obtain ⟨hr_eq, ⟨hK, hmin_K⟩⟩ := hlem1_3 hopt_r hctrl
    obtain ⟨hΦ, hrank_eq⟩ := hK_to_SLS hK
    refine ⟨⟨hΦ, fun Φ_x' Φ_u' hΦ' ↦ ?_⟩, hrank_eq.trans hr_eq.symm⟩
    obtain ⟨hK', hrank'⟩ := hSLS_to_K hΦ'
    calc (Matrix.slsInputResponse T A B ctrl.gainMatrix).rank
        = ctrl.gainMatrix.rank := hrank_eq
      _ ≤ (Φ_u' * Φ_x'⁻¹).rank := hmin_K _ hK'
      _ = Φ_u'.rank := hrank'

end MinRankSLS

/-! ### 4. 4-Step Controller Synthesis Procedure (Section IV-B) -/

section SynthesisProcedure

/-- **4-Step Synthesis Procedure** (Section IV-B): given `ε ≥ 0`, `γ ≥ 0`, positive semidefinite
weights `Q`, `R`, and an SLS-achievable pair `(Φ_x, Φ_u)` satisfying the tightened response bound
`‖slsPerfWeightMatrix T Q R * slsStackedResponse Φ_x Φ_u‖ ≤ robustGammaEps T B D R γ ε`,
running Algorithm 1 (`approxCausalDec T ε Φ_u`, `approxCausalEnc T ε Φ_u`) and forming
`(D_K, E_K) := (approxCausalDec T ε Φ_u, approxCausalEnc T ε Φ_u * Φ_x⁻¹)` yields an exact causal
factorization of `K := approxCausalDec T ε Φ_u * approxCausalEnc T ε Φ_u * Φ_x⁻¹` with band
`approxCausalBand T ε Φ_u` whose encoder-decoder controller achieves `HasL2GainBound A B D Q R γ`.
-/
theorem four_step_synthesis_procedure {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    [Fintype n_w] [DecidableEq n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} (hQ : Q.PosSemidef)
    {R : Matrix n_u n_u ℝ} (hR : R.PosSemidef)
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    {Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ}
    {Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    (hSLS : Matrix.IsSLSAchievable T A B Φ_x Φ_u)
    (hRobust : ‖slsPerfWeightMatrix T Q R * slsStackedResponse Φ_x Φ_u‖ ≤
      robustGammaEps T B D R γ ε) :
    ∃ hc : IsCausalFactorization
        (approxCausalDec T ε Φ_u * approxCausalEnc T ε Φ_u * Φ_x⁻¹)
        (approxCausalDec T ε Φ_u) (approxCausalEnc T ε Φ_u * Φ_x⁻¹),
      HasL2GainBound A B D Q R γ
        (EncoderDecoderController.ofCausalConstraint hc.2.2).control ∧
      IsFeasibleTransmissionCount T A B D Q R γ (approxCausalBand T ε Φ_u) := by
  have hFacto :
      IsEpsCausalFactorization ε Φ_u (approxCausalDec T ε Φ_u) (approxCausalEnc T ε Φ_u) :=
    theorem2_eps_causal hSLS.2.1 hε
  obtain ⟨hc, hgain⟩ := theorem3_robustness_bound hQ hR hγ hε hSLS hRobust hFacto
  exact ⟨hc, hgain, ⟨EncoderDecoderController.ofCausalConstraint hc.2.2, hgain⟩⟩

/-- Special case `ε = 0` of the 4-step synthesis procedure: when `(Φ_x, Φ_u)` satisfies the
zero-perturbation threshold `robustGammaEps T B D R γ 0`, Algorithm 1 produces an exact causal
factorization of `K := approxCausalDec T 0 Φ_u * approxCausalEnc T 0 Φ_u * Φ_x⁻¹` with
transmission count `Φ_u.rank` achieving `HasL2GainBound A B D Q R γ`. -/
theorem four_step_synthesis_exact_rank {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    [Fintype n_w] [DecidableEq n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} (hQ : Q.PosSemidef)
    {R : Matrix n_u n_u ℝ} (hR : R.PosSemidef)
    {γ : ℝ} (hγ : 0 ≤ γ)
    {Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ}
    {Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    (hSLS : Matrix.IsSLSAchievable T A B Φ_x Φ_u)
    (hRobust : ‖slsPerfWeightMatrix T Q R * slsStackedResponse Φ_x Φ_u‖ ≤
      robustGammaEps T B D R γ 0) :
    approxCausalBand T 0 Φ_u = Φ_u.rank ∧
      IsFeasibleTransmissionCount T A B D Q R γ Φ_u.rank := by
  have hrank : approxCausalBand T 0 Φ_u = Φ_u.rank := theorem2_rank_of_zero Φ_u
  obtain ⟨_, _, hfeas⟩ := four_step_synthesis_procedure hQ hR hγ le_rfl hSLS hRobust
  exact ⟨hrank, hrank ▸ hfeas⟩

end SynthesisProcedure

end Papers.arxiv_2408_04012

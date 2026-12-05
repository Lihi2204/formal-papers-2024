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

public import Papers.arxiv_2408_04012.Defs
public import PaperLib.Optimization.Control.SystemLevelSynthesis

import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Tactic.Linarith

/-!
# System Level Synthesis $\ell_2$-Gain Equivalence and Robustness to Factorization Error

This module formalizes the finite-horizon $\ell_2$-gain operator-norm equivalence for
System Level Synthesis (SLS) responses and the robustness results for approximate causal
factorizations in Section III-B and Section IV-B of Aspeel, Bako, and Ozay:

- `slsPerfWeightMatrix` and `slsStackedResponse`: block-diagonal performance weighting
  $\mathrm{diag}(I_{T+1} \otimes Q^{1/2}, I_{T+1} \otimes R^{1/2})$ and stacked closed-loop
  response $[\Phi_x^\top \;\; \Phi_u^\top]^\top$.
- `sls_norm_le_iff_l2GainBound`: equivalence between the induced Euclidean operator-norm
  constraint on the weighted SLS response and the finite-horizon $\ell_2$-gain bound
  `HasL2GainBound`.
- `lemma3_causal_factorization_SLS`: an $\epsilon$-causal factorization `(D_Φu, E_Φu)` of `Φ_u`
  with block-lower-triangular invertible `Φ_x` yields an exact causal factorization
  `(D_Φu, E_Φu * Φ_x⁻¹)` of `K := D_Φu * E_Φu * Φ_x⁻¹` with the same band `r`.
- `robustAlpha`, `robustBeta`, `robustGammaEps`, and `theorem3_robustness_bound`: explicit
  $\ell_2$-gain robustness bound under $\epsilon$-causal factorization of `Φ_u`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2408_04012

open scoped _root_.Matrix _root_.MatrixOrder _root_.Matrix.Norms.L2Operator

/-! ### 1. SLS Performance Weighting and $\ell_2$-Gain Equivalence -/

section SLSL2Gain

/-- Block-diagonal finite-horizon performance weight matrix
`diag(I_{T + 1} ⊗ Q^{1/2}, I_{T + 1} ⊗ R^{1/2})`. -/
@[expose]
noncomputable def slsPerfWeightMatrix (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) :
    Matrix ((Fin (T + 1) × n_x) ⊕ (Fin (T + 1) × n_u))
      ((Fin (T + 1) × n_x) ⊕ (Fin (T + 1) × n_u)) ℝ :=
  Matrix.fromBlocks (Matrix.perfLiftMatrix T (CFC.sqrt Q)) 0 0
    (Matrix.perfLiftMatrix T (CFC.sqrt R))

/-- Definitional unfolding of `slsPerfWeightMatrix`. -/
lemma slsPerfWeightMatrix_def (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ) :
    slsPerfWeightMatrix T Q R =
      Matrix.fromBlocks (Matrix.perfLiftMatrix T (CFC.sqrt Q)) 0 0
        (Matrix.perfLiftMatrix T (CFC.sqrt R)) :=
  rfl

/-- Top-left block evaluation of `slsPerfWeightMatrix`. -/
@[simp]
lemma slsPerfWeightMatrix_apply_inl_inl (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ)
    (p q : Fin (T + 1) × n_x) :
    slsPerfWeightMatrix T Q R (Sum.inl p) (Sum.inl q) =
      Matrix.perfLiftMatrix T (CFC.sqrt Q) p q :=
  rfl

/-- Top-right off-diagonal block evaluation of `slsPerfWeightMatrix`. -/
@[simp]
lemma slsPerfWeightMatrix_apply_inl_inr (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ)
    (p : Fin (T + 1) × n_x) (q : Fin (T + 1) × n_u) :
    slsPerfWeightMatrix T Q R (Sum.inl p) (Sum.inr q) = 0 :=
  rfl

/-- Bottom-left off-diagonal block evaluation of `slsPerfWeightMatrix`. -/
@[simp]
lemma slsPerfWeightMatrix_apply_inr_inl (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ)
    (p : Fin (T + 1) × n_u) (q : Fin (T + 1) × n_x) :
    slsPerfWeightMatrix T Q R (Sum.inr p) (Sum.inl q) = 0 :=
  rfl

/-- Bottom-right block evaluation of `slsPerfWeightMatrix`. -/
@[simp]
lemma slsPerfWeightMatrix_apply_inr_inr (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ)
    (p q : Fin (T + 1) × n_u) :
    slsPerfWeightMatrix T Q R (Sum.inr p) (Sum.inr q) =
      Matrix.perfLiftMatrix T (CFC.sqrt R) p q :=
  rfl

/-- Stacked closed-loop SLS response `[Φ_x; Φ_u]`. -/
@[expose]
def slsStackedResponse {T : ℕ} {n_x n_u : Type*}
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    Matrix ((Fin (T + 1) × n_x) ⊕ (Fin (T + 1) × n_u)) (Fin (T + 1) × n_x) ℝ :=
  Matrix.fromRows Φ_x Φ_u

/-- Definitional unfolding of `slsStackedResponse`. -/
lemma slsStackedResponse_def {T : ℕ} {n_x n_u : Type*}
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    slsStackedResponse Φ_x Φ_u = Matrix.fromRows Φ_x Φ_u :=
  rfl

/-- Top block-row evaluation of `slsStackedResponse`. -/
@[simp]
lemma slsStackedResponse_apply_inl {T : ℕ} {n_x n_u : Type*}
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ)
    (p q : Fin (T + 1) × n_x) :
    slsStackedResponse Φ_x Φ_u (Sum.inl p) q = Φ_x p q :=
  rfl

/-- Bottom block-row evaluation of `slsStackedResponse`. -/
@[simp]
lemma slsStackedResponse_apply_inr {T : ℕ} {n_x n_u : Type*}
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ)
    (p : Fin (T + 1) × n_u) (q : Fin (T + 1) × n_x) :
    slsStackedResponse Φ_x Φ_u (Sum.inr p) q = Φ_u p q :=
  rfl

/-- Block-row product `slsPerfWeightMatrix T Q R * slsStackedResponse Φ_x Φ_u`. -/
theorem slsPerfWeightMatrix_mul_slsStackedResponse (T : ℕ) {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (Q : Matrix n_x n_x ℝ) (R : Matrix n_u n_u ℝ)
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ) :
    slsPerfWeightMatrix T Q R * slsStackedResponse Φ_x Φ_u =
      Matrix.fromRows (Matrix.perfLiftMatrix T (CFC.sqrt Q) * Φ_x)
        (Matrix.perfLiftMatrix T (CFC.sqrt R) * Φ_u) := by
  ext (p | p) q <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

private lemma sum_sq_sum_elim_stackVec {T : ℕ} {n_x n_w : Type*} [Fintype n_x] [Fintype n_w]
    (x₀ : n_x → ℝ) (w : Fin T → n_w → ℝ) :
    ∑ q : n_x ⊕ (Fin T × n_w), (Sum.elim x₀ (Matrix.stackVec w) q) ^ 2 =
      dotProduct x₀ x₀ + ∑ t : Fin T, dotProduct (w t) (w t) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [dotProduct, sq]

private lemma sum_sq_weighted_sls_mulVec {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u] [Fintype n_w]
    {Q : Matrix n_x n_x ℝ} (hQ : Q.PosSemidef)
    {R : Matrix n_u n_u ℝ} (hR : R.PosSemidef)
    (D : Matrix n_x n_w ℝ)
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ)
    (w_ext : n_x ⊕ (Fin T × n_w) → ℝ) :
    let d := Matrix.disturbanceInputLift T D *ᵥ w_ext
    let x : Fin (T + 1) → n_x → ℝ := fun t i ↦ (Φ_x *ᵥ d) (t, i)
    let u : Fin (T + 1) → n_u → ℝ := fun t i ↦ (Φ_u *ᵥ d) (t, i)
    ∑ p : (Fin (T + 1) × n_x) ⊕ (Fin (T + 1) × n_u),
      (((slsPerfWeightMatrix T Q R * slsStackedResponse Φ_x Φ_u *
        Matrix.disturbanceInputLift T D) *ᵥ w_ext) p) ^ 2 =
      ∑ t : Fin (T + 1), (quadForm Q (x t) + quadForm R (u t)) := by
  dsimp only
  set d := Matrix.disturbanceInputLift T D *ᵥ w_ext
  set x : Fin (T + 1) → n_x → ℝ := fun t i ↦ (Φ_x *ᵥ d) (t, i)
  set u : Fin (T + 1) → n_u → ℝ := fun t i ↦ (Φ_u *ᵥ d) (t, i)
  have hx : Matrix.stackVec x = Φ_x *ᵥ d := rfl
  have hu : Matrix.stackVec u = Φ_u *ᵥ d := rfl
  rw [slsPerfWeightMatrix_mul_slsStackedResponse, Fintype.sum_sum_type]
  have htop :
      ∑ p : Fin (T + 1) × n_x,
        (((Matrix.fromRows (Matrix.perfLiftMatrix T (CFC.sqrt Q) * Φ_x)
          (Matrix.perfLiftMatrix T (CFC.sqrt R) * Φ_u) *
          Matrix.disturbanceInputLift T D) *ᵥ w_ext) (Sum.inl p)) ^ 2 =
        ∑ t : Fin (T + 1), quadForm Q (x t) := by
    have hvec :
        ∀ p : Fin (T + 1) × n_x,
          ((Matrix.fromRows (Matrix.perfLiftMatrix T (CFC.sqrt Q) * Φ_x)
            (Matrix.perfLiftMatrix T (CFC.sqrt R) * Φ_u) *
            Matrix.disturbanceInputLift T D) *ᵥ w_ext) (Sum.inl p) =
            (Matrix.perfLiftMatrix T (CFC.sqrt Q) *ᵥ Matrix.stackVec x) p := by
      intro p
      rw [← Matrix.mulVec_mulVec]
      have hrow :
          (Matrix.fromRows (Matrix.perfLiftMatrix T (CFC.sqrt Q) * Φ_x)
            (Matrix.perfLiftMatrix T (CFC.sqrt R) * Φ_u) *ᵥ d) (Sum.inl p) =
            ((Matrix.perfLiftMatrix T (CFC.sqrt Q) * Φ_x) *ᵥ d) p := by
        simp [Matrix.mulVec, dotProduct]
      rw [hrow, ← Matrix.mulVec_mulVec, ← hx]
    simp_rw [hvec]
    exact sum_sq_perfLiftMatrix_sqrt_mulVec hQ x
  have hbot :
      ∑ p : Fin (T + 1) × n_u,
        (((Matrix.fromRows (Matrix.perfLiftMatrix T (CFC.sqrt Q) * Φ_x)
          (Matrix.perfLiftMatrix T (CFC.sqrt R) * Φ_u) *
          Matrix.disturbanceInputLift T D) *ᵥ w_ext) (Sum.inr p)) ^ 2 =
        ∑ t : Fin (T + 1), quadForm R (u t) := by
    have hvec :
        ∀ p : Fin (T + 1) × n_u,
          ((Matrix.fromRows (Matrix.perfLiftMatrix T (CFC.sqrt Q) * Φ_x)
            (Matrix.perfLiftMatrix T (CFC.sqrt R) * Φ_u) *
            Matrix.disturbanceInputLift T D) *ᵥ w_ext) (Sum.inr p) =
            (Matrix.perfLiftMatrix T (CFC.sqrt R) *ᵥ Matrix.stackVec u) p := by
      intro p
      rw [← Matrix.mulVec_mulVec]
      have hrow :
          (Matrix.fromRows (Matrix.perfLiftMatrix T (CFC.sqrt Q) * Φ_x)
            (Matrix.perfLiftMatrix T (CFC.sqrt R) * Φ_u) *ᵥ d) (Sum.inr p) =
            ((Matrix.perfLiftMatrix T (CFC.sqrt R) * Φ_u) *ᵥ d) p := by
        simp [Matrix.mulVec, dotProduct]
      rw [hrow, ← Matrix.mulVec_mulVec, ← hu]
    simp_rw [hvec]
    exact sum_sq_perfLiftMatrix_sqrt_mulVec hR u
  rw [htop, hbot, ← Finset.sum_add_distrib]

private lemma causal_feedback_trajectory_unique {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [Fintype n_u] [Fintype n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {K : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    (hK : K.IsBlockLowerTriangular)
    {x₁ x₂ : Fin (T + 1) → n_x → ℝ} {w : Fin T → n_w → ℝ}
    (hx0 : x₁ 0 = x₂ 0)
    (h₁ : IsStateTrajectory A B D x₁ (fun t i ↦ (K *ᵥ Matrix.stackVec x₁) (t, i)) w)
    (h₂ : IsStateTrajectory A B D x₂ (fun t i ↦ (K *ᵥ Matrix.stackVec x₂) (t, i)) w) :
    x₁ = x₂ := by
  funext t
  obtain ⟨k, hk⟩ := t
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => exact hx0
    | succ k' =>
      let t' : Fin T := ⟨k', Nat.lt_of_succ_lt_succ hk⟩
      have ht'_succ : (⟨k' + 1, hk⟩ : Fin (T + 1)) = t'.succ := rfl
      have hu_eq :
          (fun i ↦ (K *ᵥ Matrix.stackVec x₁) (t'.castSucc, i)) =
            (fun i ↦ (K *ᵥ Matrix.stackVec x₂) (t'.castSucc, i)) := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.stackVec_apply]
        refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hlt : t'.castSucc < τ
        · rw [Matrix.isBlockLowerTriangular_iff.mp hK t'.castSucc τ i j hlt, zero_mul, zero_mul]
        · have hle : τ.val ≤ k' := not_lt.mp hlt
          have hlt_succ : τ.val < k' + 1 := Nat.lt_succ_of_le hle
          have hτ : τ = ⟨τ.val, τ.isLt⟩ := rfl
          rw [hτ, ih τ.val hlt_succ τ.isLt]
      have hih_cast : x₁ t'.castSucc = x₂ t'.castSucc :=
        ih k' (Nat.lt_succ_self k') (Nat.lt_of_succ_lt hk)
      rw [ht'_succ, isStateTrajectory_iff.mp h₁ t', isStateTrajectory_iff.mp h₂ t', hih_cast,
        hu_eq]

/-- **SLS $\ell_2$-gain equivalence**: for positive semidefinite weights `Q`, `R`, bound `γ ≥ 0`,
and an SLS-achievable pair `(Φ_x, Φ_u)`, the induced Euclidean operator norm of the weighted
closed-loop response is at most `γ` if and only if the induced state-feedback controller
`K := Φ_u * Φ_x⁻¹` achieves `HasL2GainBound A B D Q R γ`. -/
theorem sls_norm_le_iff_l2GainBound {T : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u] [Fintype n_w] [DecidableEq n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} (hQ : Q.PosSemidef)
    {R : Matrix n_u n_u ℝ} (hR : R.PosSemidef)
    {γ : ℝ} (hγ : 0 ≤ γ)
    {Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ}
    {Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    (hΦ : Matrix.IsSLSAchievable T A B Φ_x Φ_u) :
    ‖slsPerfWeightMatrix T Q R * slsStackedResponse Φ_x Φ_u *
        Matrix.disturbanceInputLift T D‖ ≤ γ ↔
      HasL2GainBound A B D Q R γ (fun x t i ↦ ((Φ_u * Φ_x⁻¹) *ᵥ Matrix.stackVec x) (t, i)) := by
  rw [l2_opNorm_le_iff_mulVec _ hγ, hasL2GainBound_iff]
  obtain ⟨_, hK_blt, hconv⟩ := Matrix.sls_feedback_of_achievable T A B D hΦ
  constructor
  · intro hnorm x w htraj
    let d := Matrix.disturbanceInputLift T D *ᵥ Sum.elim (x 0) (Matrix.stackVec w)
    let x_sls : Fin (T + 1) → n_x → ℝ := fun t i ↦ (Φ_x *ᵥ d) (t, i)
    let u_sls : Fin (T + 1) → n_u → ℝ := fun t i ↦ (Φ_u *ᵥ d) (t, i)
    obtain ⟨hu_sls, hx0_sls, hdyn_sls⟩ := hconv (x 0) w
    have hu_sls_fb :
        u_sls = fun t i ↦ ((Φ_u * Φ_x⁻¹) *ᵥ Matrix.stackVec x_sls) (t, i) := by
      ext t i
      exact congrFun hu_sls (t, i)
    have hx_eq : x = x_sls := by
      refine causal_feedback_trajectory_unique hK_blt hx0_sls.symm htraj ?_
      rw [isStateTrajectory_iff]
      intro t
      have hu_t :
          (fun i ↦ ((Φ_u * Φ_x⁻¹) *ᵥ Matrix.stackVec x_sls) (t.castSucc, i)) =
            u_sls t.castSucc :=
        (congrFun hu_sls_fb t.castSucc).symm
      rw [hu_t]
      exact hdyn_sls t
    have hu_eq :
        u_sls = fun t i ↦ ((Φ_u * Φ_x⁻¹) *ᵥ Matrix.stackVec x) (t, i) := by
      rw [hx_eq]
      exact hu_sls_fb
    calc ∑ t : Fin (T + 1),
            (quadForm Q (x t) +
              quadForm R (fun i ↦ ((Φ_u * Φ_x⁻¹) *ᵥ Matrix.stackVec x) (t, i)))
        = ∑ t : Fin (T + 1), (quadForm Q (x_sls t) + quadForm R (u_sls t)) := by
            simp only [hx_eq, hu_eq]
      _ = ∑ p : (Fin (T + 1) × n_x) ⊕ (Fin (T + 1) × n_u),
            (((slsPerfWeightMatrix T Q R * slsStackedResponse Φ_x Φ_u *
              Matrix.disturbanceInputLift T D) *ᵥ Sum.elim (x 0) (Matrix.stackVec w)) p) ^ 2 :=
            (sum_sq_weighted_sls_mulVec hQ hR D Φ_x Φ_u
              (Sum.elim (x 0) (Matrix.stackVec w))).symm
      _ ≤ γ ^ 2 * ∑ q : n_x ⊕ (Fin T × n_w), (Sum.elim (x 0) (Matrix.stackVec w) q) ^ 2 :=
            hnorm (Sum.elim (x 0) (Matrix.stackVec w))
      _ = γ ^ 2 * (dotProduct (x 0) (x 0) + ∑ t : Fin T, dotProduct (w t) (w t)) := by
            rw [sum_sq_sum_elim_stackVec]
  · intro hgain w_ext
    let x₀ : n_x → ℝ := fun i ↦ w_ext (Sum.inl i)
    let w : Fin T → n_w → ℝ := fun t j ↦ w_ext (Sum.inr (t, j))
    have hw_ext : Sum.elim x₀ (Matrix.stackVec w) = w_ext := by
      ext (i | ⟨t, j⟩) <;> rfl
    obtain ⟨hu_sls, hx0_sls, hdyn_sls⟩ := hconv x₀ w
    let d := Matrix.disturbanceInputLift T D *ᵥ Sum.elim x₀ (Matrix.stackVec w)
    let x : Fin (T + 1) → n_x → ℝ := fun t i ↦ (Φ_x *ᵥ d) (t, i)
    have htraj :
        IsStateTrajectory A B D x
          (fun t i ↦ ((Φ_u * Φ_x⁻¹) *ᵥ Matrix.stackVec x) (t, i)) w := by
      rw [isStateTrajectory_iff]
      intro t
      have hu_t :
          (fun i ↦ ((Φ_u * Φ_x⁻¹) *ᵥ Matrix.stackVec x) (t.castSucc, i)) =
            fun i ↦ (Φ_u *ᵥ d) (t.castSucc, i) := by
        ext i
        exact (congrFun hu_sls (t.castSucc, i)).symm
      rw [hu_t]
      exact hdyn_sls t
    have hbound := hgain x w htraj
    have hx0_eq : x 0 = x₀ := hx0_sls
    rw [hx0_eq, ← sum_sq_sum_elim_stackVec x₀ w, hw_ext] at hbound
    have hmain :
        ∑ p : (Fin (T + 1) × n_x) ⊕ (Fin (T + 1) × n_u),
          (((slsPerfWeightMatrix T Q R * slsStackedResponse Φ_x Φ_u *
            Matrix.disturbanceInputLift T D) *ᵥ Sum.elim x₀ (Matrix.stackVec w)) p) ^ 2 =
          ∑ t : Fin (T + 1), (quadForm Q (x t) + quadForm R (fun i ↦ (Φ_u *ᵥ d) (t, i))) :=
      sum_sq_weighted_sls_mulVec hQ hR D Φ_x Φ_u (Sum.elim x₀ (Matrix.stackVec w))
    have hu_d :
        (fun t i ↦ ((Φ_u * Φ_x⁻¹) *ᵥ Matrix.stackVec x) (t, i)) =
          fun t i ↦ (Φ_u *ᵥ d) (t, i) := by
      ext t i
      exact (congrFun hu_sls (t, i)).symm
    simp_rw [congrFun hu_d] at hbound
    rw [hw_ext] at hmain
    rw [hmain]
    exact hbound

end SLSL2Gain

/-! ### 2. Exact Causal Factorization of `K` from Approximate Factorization of `Φ_u` -/

section Lemma3

/-- Right-multiplying a causal matrix pair `(D_mat, E_mat)` by a block-lower-triangular matrix `M`
preserves `CausalConstraint`. -/
theorem causalConstraint_mul_right {T : ℕ} {n_x n_u : Type*} {r : ℕ} [Fintype n_x]
    {D_mat : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_mat : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ}
    {M : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ}
    (hc : CausalConstraint D_mat E_mat) (hM : M.IsBlockLowerTriangular) :
    CausalConstraint D_mat (E_mat * M) := by
  rcases causalConstraint_iff.mp hc with ⟨t, hmono, hD, hE⟩
  rw [causalConstraint_iff]
  refine ⟨t, hmono, hD, fun k τ j htτ ↦ ?_⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hts : t k < s
  · rw [hE k s i hts, zero_mul]
  · have hsτ : s < τ := lt_of_le_of_lt (not_lt.mp hts) htτ
    rw [Matrix.isBlockLowerTriangular_iff.mp hM s τ i j hsτ, mul_zero]

/-- **Lemma 3** (`thm:causalFactorization:SLS`): if `(D_Φu, E_Φu)` is an `ε`-causal factorization of
`Φ_u` with band `r` and `Φ_x` is block lower triangular and invertible, then `(D_Φu, E_Φu * Φ_x⁻¹)`
is an exact causal factorization of `K := D_Φu * E_Φu * Φ_x⁻¹` with the same band `r`. -/
theorem lemma3_causal_factorization_SLS {T r : ℕ} {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    {ε : ℝ}
    {Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ}
    {Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    {D_Φu : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_Φu : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ}
    (hFacto : IsEpsCausalFactorization ε Φ_u D_Φu E_Φu)
    (hΦx : Φ_x.IsBlockLowerTriangular) (hu : IsUnit Φ_x) :
    IsCausalFactorization (D_Φu * E_Φu * Φ_x⁻¹) D_Φu (E_Φu * Φ_x⁻¹) := by
  have hc : CausalConstraint D_Φu (E_Φu * Φ_x⁻¹) :=
    causalConstraint_mul_right (isEpsCausalFactorization_iff.mp hFacto).2.2
      (hΦx.inv_of_isUnit hu)
  have hblt : (D_Φu * (E_Φu * Φ_x⁻¹)).IsBlockLowerTriangular :=
    causalConstraint_mul_isBlockLowerTriangular hc
  rw [← Matrix.mul_assoc] at hblt
  rw [isCausalFactorization_iff]
  exact ⟨hblt, Matrix.mul_assoc D_Φu E_Φu Φ_x⁻¹, hc⟩

end Lemma3

/-! ### 3. Robustness of $\ell_2$-Gain to Factorization Error (Theorem 3) -/

section Theorem3

/-- Additive $\ell_2$-gain margin `α_ε := ‖(I_{T + 1} ⊗ R^{1/2})‖ * ε` in Theorem 3. -/
@[expose]
noncomputable def robustAlpha (T : ℕ) {n_u : Type*} [Fintype n_u] [DecidableEq n_u]
    (R : Matrix n_u n_u ℝ) (ε : ℝ) : ℝ :=
  ‖Matrix.perfLiftMatrix T (CFC.sqrt R)‖ * ε

/-- Definitional unfolding of `robustAlpha`. -/
lemma robustAlpha_def (T : ℕ) {n_u : Type*} [Fintype n_u] [DecidableEq n_u]
    (R : Matrix n_u n_u ℝ) (ε : ℝ) :
    robustAlpha T R ε = ‖Matrix.perfLiftMatrix T (CFC.sqrt R)‖ * ε :=
  rfl

/-- Evaluation of `robustAlpha`. -/
@[simp]
lemma robustAlpha_apply (T : ℕ) {n_u : Type*} [Fintype n_u] [DecidableEq n_u]
    (R : Matrix n_u n_u ℝ) (ε : ℝ) :
    robustAlpha T R ε = ‖Matrix.perfLiftMatrix T (CFC.sqrt R)‖ * ε :=
  rfl

/-- Multiplicative amplification factor
`β_ε := ‖D_lift‖ * ∑ t ∈ Finset.range (T + 1), (‖Z * (I_{T + 1} ⊗ B)‖ * ε) ^ t` in Theorem 3. -/
@[expose]
noncomputable def robustBeta (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u] [Fintype n_w] [DecidableEq n_w]
    (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ) (ε : ℝ) : ℝ :=
  ‖Matrix.disturbanceInputLift T D‖ *
    ∑ t ∈ Finset.range (T + 1),
      (‖Matrix.blockDownshift T n_x ℝ * Matrix.perfLiftMatrix T B‖ * ε) ^ t

/-- Definitional unfolding of `robustBeta`. -/
lemma robustBeta_def (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u] [Fintype n_w] [DecidableEq n_w]
    (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ) (ε : ℝ) :
    robustBeta T B D ε =
      ‖Matrix.disturbanceInputLift T D‖ *
        ∑ t ∈ Finset.range (T + 1),
          (‖Matrix.blockDownshift T n_x ℝ * Matrix.perfLiftMatrix T B‖ * ε) ^ t :=
  rfl

/-- Evaluation of `robustBeta`. -/
@[simp]
lemma robustBeta_apply (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u] [Fintype n_w] [DecidableEq n_w]
    (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ) (ε : ℝ) :
    robustBeta T B D ε =
      ‖Matrix.disturbanceInputLift T D‖ *
        ∑ t ∈ Finset.range (T + 1),
          (‖Matrix.blockDownshift T n_x ℝ * Matrix.perfLiftMatrix T B‖ * ε) ^ t :=
  rfl

/-- Tightened $\ell_2$-gain threshold `γ_ε := γ / β_ε - α_ε` in Theorem 3. -/
@[expose]
noncomputable def robustGammaEps (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u] [Fintype n_w] [DecidableEq n_w]
    (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ) (R : Matrix n_u n_u ℝ)
    (γ ε : ℝ) : ℝ :=
  γ / robustBeta T B D ε - robustAlpha T R ε

/-- Definitional unfolding of `robustGammaEps`. -/
lemma robustGammaEps_def (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u] [Fintype n_w] [DecidableEq n_w]
    (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ) (R : Matrix n_u n_u ℝ)
    (γ ε : ℝ) :
    robustGammaEps T B D R γ ε = γ / robustBeta T B D ε - robustAlpha T R ε :=
  rfl

/-- Evaluation of `robustGammaEps`. -/
@[simp]
lemma robustGammaEps_apply (T : ℕ) {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u] [Fintype n_w] [DecidableEq n_w]
    (B : Matrix n_x n_u ℝ) (D : Matrix n_x n_w ℝ) (R : Matrix n_u n_u ℝ)
    (γ ε : ℝ) :
    robustGammaEps T B D R γ ε = γ / robustBeta T B D ε - robustAlpha T R ε :=
  rfl

private lemma l2_opNorm_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (k : ℕ) :
    ‖M ^ k‖ ≤ ‖M‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Matrix.l2_opNorm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul (M ^ k) M).trans
      (mul_le_mul_of_nonneg_right ih (norm_nonneg M))

private lemma slsStackedResponse_mul_right {T : ℕ} {n_x n_u : Type*} [Fintype n_x]
    (Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ)
    (Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ)
    (M : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ) :
    slsStackedResponse (Φ_x * M) (Φ_u * M) = slsStackedResponse Φ_x Φ_u * M := by
  ext (p | p) q <;> rfl

/-- **Theorem 3** (`thm:bound`): if `(Φ_x, Φ_u)` is SLS-achievable and satisfies the tightened
weighted response bound `‖W * [Φ_x; Φ_u]‖ ≤ γ_ε`, and `(D_Φu, E_Φu)` is an `ε`-causal
factorization of `Φ_u` with band `r`, then `(D_Φu, E_Φu * Φ_x⁻¹)` is an exact causal
factorization of `K := D_Φu * E_Φu * Φ_x⁻¹` with band `r` and the induced encoder-decoder
controller reaches finite-horizon $\ell_2$-gain at most `γ`. -/
theorem theorem3_robustness_bound {T r : ℕ} {n_x n_u n_w : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u] [Fintype n_w] [DecidableEq n_w]
    {A : Matrix n_x n_x ℝ} {B : Matrix n_x n_u ℝ} {D : Matrix n_x n_w ℝ}
    {Q : Matrix n_x n_x ℝ} (hQ : Q.PosSemidef)
    {R : Matrix n_u n_u ℝ} (hR : R.PosSemidef)
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    {Φ_x : Matrix (Fin (T + 1) × n_x) (Fin (T + 1) × n_x) ℝ}
    {Φ_u : Matrix (Fin (T + 1) × n_u) (Fin (T + 1) × n_x) ℝ}
    (hSLS : Matrix.IsSLSAchievable T A B Φ_x Φ_u)
    (hRobust : ‖slsPerfWeightMatrix T Q R * slsStackedResponse Φ_x Φ_u‖ ≤
      robustGammaEps T B D R γ ε)
    {D_Φu : Matrix (Fin (T + 1) × n_u) (Fin r) ℝ}
    {E_Φu : Matrix (Fin r) (Fin (T + 1) × n_x) ℝ}
    (hFacto : IsEpsCausalFactorization ε Φ_u D_Φu E_Φu) :
    ∃ hc : IsCausalFactorization (D_Φu * E_Φu * Φ_x⁻¹) D_Φu (E_Φu * Φ_x⁻¹),
      HasL2GainBound A B D Q R γ
        (EncoderDecoderController.ofCausalConstraint hc.2.2).control := by
  obtain ⟨huΦx, _, _⟩ := Matrix.sls_feedback_of_achievable T A B D hSLS
  have hcf : IsCausalFactorization (D_Φu * E_Φu * Φ_x⁻¹) D_Φu (E_Φu * Φ_x⁻¹) :=
    lemma3_causal_factorization_SLS hFacto hSLS.1 huΦx
  refine ⟨hcf, ?_⟩
  let ΦuTilde := D_Φu * E_Φu
  let Δ := ΦuTilde - Φ_u
  have hΦuTilde_blt : ΦuTilde.IsBlockLowerTriangular :=
    causalConstraint_mul_isBlockLowerTriangular (isEpsCausalFactorization_iff.mp hFacto).2.2
  have hΔ_blt : Δ.IsBlockLowerTriangular := by
    have hsub : Δ = ΦuTilde + (-Φ_u) := sub_eq_add_neg ΦuTilde Φ_u
    rw [hsub]
    exact hΦuTilde_blt.add hSLS.2.1.neg
  have hΔ_norm : ‖Δ‖ ≤ ε := by
    have hneg : Δ = -(Φ_u - ΦuTilde) := (neg_sub Φ_u ΦuTilde).symm
    rw [hneg, norm_neg]
    exact (isEpsCausalFactorization_iff.mp hFacto).2.1
  have hΦuTilde_eq : Φ_u + Δ = ΦuTilde := add_sub_cancel Φ_u ΦuTilde
  obtain ⟨_, _, hinvN, hSLS', _, hK'_eq, _, _⟩ :=
    Matrix.sls_perturbed_closedLoop T A B D hSLS hΔ_blt
  let Z := Matrix.blockDownshift T n_x ℝ
  let Bb := Matrix.perfLiftMatrix T B
  let N := Z * Bb * Δ
  let M := (1 - N)⁻¹
  let W := slsPerfWeightMatrix T Q R
  let Dlift := Matrix.disturbanceInputLift T D
  have hsplit :
      W * slsStackedResponse Φ_x (Φ_u + Δ) =
        W * slsStackedResponse Φ_x Φ_u +
          Matrix.fromRows 0 (Matrix.perfLiftMatrix T (CFC.sqrt R) * Δ) := by
    dsimp only [W]
    rw [slsPerfWeightMatrix_mul_slsStackedResponse, slsPerfWeightMatrix_mul_slsStackedResponse]
    ext (p | p) q <;> simp [Matrix.mul_add]
  have hleft_norm :
      ‖W * slsStackedResponse Φ_x (Φ_u + Δ)‖ ≤
        robustGammaEps T B D R γ ε + robustAlpha T R ε := by
    calc ‖W * slsStackedResponse Φ_x (Φ_u + Δ)‖
        = ‖W * slsStackedResponse Φ_x Φ_u +
            Matrix.fromRows 0 (Matrix.perfLiftMatrix T (CFC.sqrt R) * Δ)‖ := by rw [hsplit]
      _ ≤ ‖W * slsStackedResponse Φ_x Φ_u‖ +
            ‖Matrix.fromRows 0 (Matrix.perfLiftMatrix T (CFC.sqrt R) * Δ)‖ := norm_add_le _ _
      _ = ‖W * slsStackedResponse Φ_x Φ_u‖ +
            ‖Matrix.perfLiftMatrix T (CFC.sqrt R) * Δ‖ := by
          rw [l2_opNorm_fromRows_zero_top]
      _ ≤ robustGammaEps T B D R γ ε +
            ‖Matrix.perfLiftMatrix T (CFC.sqrt R)‖ * ‖Δ‖ :=
          add_le_add hRobust (Matrix.l2_opNorm_mul _ _)
      _ ≤ robustGammaEps T B D R γ ε +
            ‖Matrix.perfLiftMatrix T (CFC.sqrt R)‖ * ε := by
          gcongr
      _ = robustGammaEps T B D R γ ε + robustAlpha T R ε := rfl
  have hN_norm : ‖N‖ ≤ ‖Z * Bb‖ * ε :=
    (Matrix.l2_opNorm_mul (Z * Bb) Δ).trans
      (mul_le_mul_of_nonneg_left hΔ_norm (norm_nonneg (Z * Bb)))
  have hM_norm : ‖M‖ ≤ ∑ t ∈ Finset.range (T + 1), (‖Z * Bb‖ * ε) ^ t := by
    have hM_sum : M = ∑ t ∈ Finset.range (T + 1), N ^ t := by
      have hinvN' : M = N.neumannSum := hinvN
      rw [hinvN', Matrix.neumannSum_def]
    rw [hM_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    exact (l2_opNorm_pow_le N t).trans (pow_le_pow_left₀ (norm_nonneg N) hN_norm t)
  have hright_norm : ‖M * Dlift‖ ≤ robustBeta T B D ε := by
    calc ‖M * Dlift‖ ≤ ‖M‖ * ‖Dlift‖ := Matrix.l2_opNorm_mul M Dlift
      _ ≤ (∑ t ∈ Finset.range (T + 1), (‖Z * Bb‖ * ε) ^ t) * ‖Dlift‖ :=
          mul_le_mul_of_nonneg_right hM_norm (norm_nonneg Dlift)
      _ = robustBeta T B D ε := by
          rw [robustBeta_apply, mul_comm]
  have htot_norm : ‖W * slsStackedResponse (Φ_x * M) ((Φ_u + Δ) * M) * Dlift‖ ≤ γ := by
    by_cases hβ : robustBeta T B D ε = 0
    · have hsum_pos :
          0 < ∑ t ∈ Finset.range (T + 1), (‖Z * Bb‖ * ε) ^ t := by
        have h0 : 1 ≤ ∑ t ∈ Finset.range (T + 1), (‖Z * Bb‖ * ε) ^ t := by
          have hmem : 0 ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.succ_pos T)
          calc (1 : ℝ) = (‖Z * Bb‖ * ε) ^ 0 := (pow_zero _).symm
            _ ≤ ∑ t ∈ Finset.range (T + 1), (‖Z * Bb‖ * ε) ^ t :=
              Finset.single_le_sum
                (fun t _ ↦ pow_nonneg (mul_nonneg (norm_nonneg _) hε) t) hmem
        linarith
      have hD0 : ‖Dlift‖ = 0 := by
        rw [robustBeta_apply] at hβ
        exact (mul_eq_zero.mp hβ).resolve_right (ne_of_gt hsum_pos)
      have hDlift0 : Dlift = 0 := norm_eq_zero.mp hD0
      simp [hDlift0, hγ]
    · have hleft_nonneg : 0 ≤ robustGammaEps T B D R γ ε + robustAlpha T R ε :=
        (norm_nonneg _).trans hleft_norm
      calc ‖W * slsStackedResponse (Φ_x * M) ((Φ_u + Δ) * M) * Dlift‖
          = ‖(W * slsStackedResponse Φ_x (Φ_u + Δ)) * (M * Dlift)‖ := by
            simp only [slsStackedResponse_mul_right, Matrix.mul_assoc]
        _ ≤ ‖W * slsStackedResponse Φ_x (Φ_u + Δ)‖ * ‖M * Dlift‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (robustGammaEps T B D R γ ε + robustAlpha T R ε) * robustBeta T B D ε :=
            mul_le_mul hleft_norm hright_norm (norm_nonneg _) hleft_nonneg
        _ = (γ / robustBeta T B D ε) * robustBeta T B D ε := by
            rw [robustGammaEps_apply, sub_add_cancel]
        _ = γ := div_mul_cancel₀ γ hβ
  have hgain_K' :
      HasL2GainBound A B D Q R γ
        (fun x t i ↦ ((((Φ_u + Δ) * M) * (Φ_x * M)⁻¹) *ᵥ Matrix.stackVec x) (t, i)) :=
    (sls_norm_le_iff_l2GainBound hQ hR hγ hSLS').mp htot_norm
  have hctrl_eq :
      (EncoderDecoderController.ofCausalConstraint hcf.2.2).control =
        fun x t i ↦ ((((Φ_u + Δ) * M) * (Φ_x * M)⁻¹) *ᵥ Matrix.stackVec x) (t, i) := by
    ext x t i
    have hstk := congrFun
      ((EncoderDecoderController.ofCausalConstraint hcf.2.2).stackVec_control_eq x) (t, i)
    simp only [Matrix.stackVec_apply,
      EncoderDecoderController.gainMatrix_ofCausalConstraint] at hstk
    have hΦuTilde_eq' : D_Φu * E_Φu = Φ_u + Δ := hΦuTilde_eq.symm
    have hK'_eq' : (Φ_u + Δ) * Φ_x⁻¹ = ((Φ_u + Δ) * M) * (Φ_x * M)⁻¹ := hK'_eq
    rw [hstk, ← Matrix.mul_assoc, hΦuTilde_eq', hK'_eq']
  rw [hctrl_eq]
  exact hgain_K'

end Theorem3

end Papers.arxiv_2408_04012

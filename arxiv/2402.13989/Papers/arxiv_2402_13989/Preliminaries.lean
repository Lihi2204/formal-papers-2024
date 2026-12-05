module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongcun Song, Ziqi Wang, and Enrique Zuazua, "FedADMM-InSa: An Inexact and Self-Adaptive ADMM
for Federated Learning", arXiv:2402.13989 (v1), https://arxiv.org/abs/2402.13989 (Neural Networks,
vol. 181, 106772, 2025, DOI: 10.1016/j.neunet.2024.106772). Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Federated Learning Formulation, Consensus Splitting, and Vanilla FedADMM

This module formalizes Section 2 of Yongcun Song, Ziqi Wang, and
Enrique Zuazua, *"FedADMM-InSa: An Inexact and Self-Adaptive ADMM for Federated Learning"*
(`arXiv:2402.13989v1`, *Neural Networks*, vol. 181, 106772, 2025):

- Canonical Euclidean carrier spaces (`ClientVec`, `DualGlobalVec`, `PrimalDualVec`,
  `ClientDualGlobal`) and block-structured linear operators (`broadcast`, `broadcastAdjoint`,
  `scaleClient`).
- The horizontal federated learning minimization problem (`flObj`, `\eqref{prob_FL_original}`),
  its consensus reformulation (`consensusObj`, `consensusSet`, `\eqref{prob_FL_consensus}`),
  and equivalence of their global minimizers.
- The two-block ADMM augmented Lagrangian and Gauss–Seidel update (`admmAugLag`, `IsADMMStep`,
  `\eqref{prob_admm_original}`–`\eqref{admm}`).
- Client and global augmented Lagrangians (`clientAugLag`, `augLag`, `\eqref{AL_sum}`,
  `\eqref{AL_client_i}`, `\eqref{aug_lag_vector}`), client gradient `clientAugLagGrad`, strong
  convexity and gradient Lipschitz bounds for client subproblems, exact closed-form server
  aggregation (`vanillaServerAgg`, `\eqref{fedadmm_vanilla_z_solution}`), and Vanilla FedADMM
  (`IsVanillaFedADMMSeq`, `vanillaFedADMMAlgoStep`, `\eqref{fedadmm_vanilla}`).

## Main declarations

- `ClientVec`, `DualGlobalVec`, `PrimalDualVec`, `ClientDualGlobal`
- `broadcast`, `broadcastAdjoint`, `scaleClient`
- `flObj`, `flGrad`, `consensusObj`, `consensusSet`,
  `isMinOn_flObj_iff_consensus`, `consensus_minimizer_eq_broadcast`
- `admmAugLag`, `IsADMMStep`
- `clientAugLag`, `clientAugLagGrad`, `hasGradientAt_clientAugLag`,
  `strongConvexOn_clientAugLag`, `hasLipschitzGrad_clientAugLag`
- `augLag`, `augLag_eq_inner`, `vanillaServerAgg`, `isMinOn_augLag_z_iff`
- `localGradStep`, `IsVanillaFedADMMSeq`, `vanillaFedADMMAlgoStep`

## Source correspondence

Formalizes Section 2 (`\label{sec_preliminaries}`, lines 77–206) and Appendix A.1 matrix notation
(`\eqref{aug_lag_vector}`–`\eqref{notations}`, lines 605–638) of
`main.tex` (`arXiv:2402.13989v1`).

## Formalization Notes

None in Section 2.
-/

@[expose] public section

noncomputable section

open Filter Finset Set Topology
open PaperLib.Optimization.FirstOrder
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2402_13989

/-! ### Canonical Euclidean Carrier Spaces and Block Linear Operators -/

/-- Concatenated client parameter space `\mathbb{R}^{mn}` realized as `PiLp 2` of `m` copies of
`EuclideanSpace ℝ (Fin n)`. -/
abbrev ClientVec (m n : ℕ) := PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin n)

/-- Product space `V = \mathbb{R}^{mn} \times \mathbb{R}^n` for pairs `v = (\lambda, z)` in
`\eqref{F_of_w}` and `\eqref{H1}`. -/
abbrev DualGlobalVec (m n : ℕ) := WithLp 2 (ClientVec m n × EuclideanSpace ℝ (Fin n))

/-- Product space `W = \mathbb{R}^{mn} \times \mathbb{R}^{mn} \times \mathbb{R}^n` for triples
`w = (u, \lambda, z)` in `\eqref{F_of_w}`. -/
abbrev PrimalDualVec (m n : ℕ) := WithLp 2 (ClientVec m n × DualGlobalVec m n)

/-- Client-level dual-global product `\mathbb{R}^{2n}` for pairs `v_i = (\lambda_i, z)` in
`\eqref{H_beta_i}`. -/
abbrev ClientDualGlobal (n : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

/-- Consensus replication operator `B = (I_n, \dots, I_n)^\top : \mathbb{R}^n \to \mathbb{R}^{mn}`
mapping a global parameter vector `z` to `(z, \dots, z)`. -/
def broadcast (m n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ClientVec m n :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 fun _ ↦ z
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl }
    (Real.sqrt m) fun z ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
      refine (Real.sqrt_le_sqrt ?_).trans_eq (by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (norm_nonneg z)])
      simp

/-- Definitional formula for `broadcast`. -/
theorem broadcast_def (m n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    broadcast m n z = WithLp.toLp 2 fun _ ↦ z := rfl

/-- Coordinate evaluation of `broadcast`. -/
@[simp, grind =]
theorem broadcast_apply (m n : ℕ) (z : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    broadcast m n z i = z := rfl

/-- Adjoint replication operator `B^\top = (I_n, \dots, I_n) : \mathbb{R}^{mn} \to \mathbb{R}^n`
summing client blocks `u \mapsto \sum_{i=1}^m u_i`. -/
def broadcastAdjoint (m n : ℕ) : ClientVec m n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∑ i : Fin m, u i
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.smul_sum] }
    (Real.sqrt m) fun u ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      refine (Real.sqrt_le_sqrt ?_).trans_eq (by
        rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq (norm_nonneg u)])
      have hu_sq : ‖u‖ ^ 2 = ∑ i : Fin m, ‖u i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 (x := u)
      rw [hu_sq]
      have hnorm := norm_sum_le (Finset.univ : Finset (Fin m)) (fun i ↦ u i)
      have hsq := (sq_le_sq₀ (norm_nonneg _)
        (Finset.sum_nonneg fun i _ ↦ norm_nonneg (u i))).mpr hnorm
      have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (‖u i‖ - ‖u j‖) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ i : Fin m, ∑ j : Fin m, (‖u i‖ - ‖u j‖) ^ 2 =
          2 * (m : ℝ) * (∑ i : Fin m, ‖u i‖ ^ 2) - 2 * (∑ i : Fin m, ‖u i‖) ^ 2 := by
        have hs1 : (∑ i : Fin m, ∑ _j : Fin m, ‖u i‖ ^ 2) =
            (m : ℝ) * ∑ i : Fin m, ‖u i‖ ^ 2 := by
          simp [Finset.mul_sum]
        have hs2 : (∑ _i : Fin m, ∑ j : Fin m, ‖u j‖ ^ 2) =
            (m : ℝ) * ∑ j : Fin m, ‖u j‖ ^ 2 := by
          rw [Finset.sum_comm]
          simp [Finset.mul_sum]
        have hs3 : (∑ i : Fin m, ∑ j : Fin m, 2 * ‖u i‖ * ‖u j‖) =
            2 * (∑ i : Fin m, ‖u i‖) ^ 2 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1, hs2, hs3]
        ring
      have hcs : (∑ i : Fin m, ‖u i‖) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, ‖u i‖ ^ 2 := by linarith
      exact hsq.trans hcs

/-- Definitional formula for `broadcastAdjoint`. -/
theorem broadcastAdjoint_def (m n : ℕ) (u : ClientVec m n) :
    broadcastAdjoint m n u = ∑ i : Fin m, u i := rfl

/-- Evaluation of `broadcastAdjoint`. -/
@[simp, grind =]
theorem broadcastAdjoint_apply (m n : ℕ) (u : ClientVec m n) :
    broadcastAdjoint m n u = ∑ i : Fin m, u i := rfl

/-- Adjointness relation `\langle B z, u \rangle = \langle z, B^\top u \rangle`. -/
theorem inner_broadcast_left {m n : ℕ} (u : ClientVec m n) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪broadcast m n z, u⟫_ℝ = ⟪z, broadcastAdjoint m n u⟫_ℝ := by
  have hpi : ⟪broadcast m n z, u⟫_ℝ = ∑ i : Fin m, ⟪broadcast m n z i, u i⟫_ℝ := by
    simp [PiLp.inner_apply]
  rw [hpi, broadcastAdjoint_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [broadcast_apply, real_inner_comm]

/-- Symmetric adjointness relation `\langle B^\top u, z \rangle = \langle u, B z \rangle`. -/
theorem inner_broadcastAdjoint_left {m n : ℕ} (u : ClientVec m n) (z : EuclideanSpace ℝ (Fin n)) :
    ⟪broadcastAdjoint m n u, z⟫_ℝ = ⟪u, broadcast m n z⟫_ℝ :=
  (real_inner_comm _ _).trans ((inner_broadcast_left u z).symm.trans (real_inner_comm _ _))

/-- Block-diagonal client scaling operator `I_w = \mathrm{diag}(w_1 I_n, \dots, w_m I_n)` on
`\mathbb{R}^{mn}`. -/
def scaleClient (m n : ℕ) (w : Fin m → ℝ) : ClientVec m n →L[ℝ] ClientVec m n :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ w i • u i
      map_add' := fun u v ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ smul_add (w i) (u i) (v i)
      map_smul' := fun c u ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
        rw [RingHom.id_apply]
        change w i • (c • u) i = (c • (WithLp.toLp 2 fun j ↦ w j • u j : ClientVec m n)) i
        rw [PiLp.smul_apply, PiLp.smul_apply]
        exact smul_comm (w i) c (u i) }
    (∑ i : Fin m, |w i|) fun u ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
      refine (Real.sqrt_le_sqrt ?_).trans_eq
        (Real.sqrt_sq (mul_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (w i)) (norm_nonneg u)))
      have hterm : ∀ i : Fin m,
          ‖(WithLp.toLp 2 (fun j ↦ w j • u j) : ClientVec m n) i‖ ^ 2 ≤
            |w i| ^ 2 * ‖u‖ ^ 2 := fun i ↦ by
        have hi : ‖u i‖ ≤ ‖u‖ := PiLp.norm_apply_le u i
        have hval : (WithLp.toLp 2 (fun j ↦ w j • u j) : ClientVec m n) i = w i • u i := rfl
        rw [hval, norm_smul, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hi)
          (sq_nonneg _)
      calc ∑ i : Fin m, ‖(WithLp.toLp 2 (fun j ↦ w j • u j) : ClientVec m n) i‖ ^ 2
          ≤ ∑ i : Fin m, |w i| ^ 2 * ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : Fin m, |w i| ^ 2) * ‖u‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ i : Fin m, |w i|) ^ 2 * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (w i)) (sq_nonneg _)
        _ = ((∑ i : Fin m, |w i|) * ‖u‖) ^ 2 := by ring

/-- Definitional formula for `scaleClient`. -/
theorem scaleClient_def (m n : ℕ) (w : Fin m → ℝ) (u : ClientVec m n) :
    scaleClient m n w u = WithLp.toLp 2 fun i ↦ w i • u i := rfl

/-- Coordinate evaluation of `scaleClient`. -/
@[simp, grind =]
theorem scaleClient_apply (m n : ℕ) (w : Fin m → ℝ) (u : ClientVec m n) (i : Fin m) :
    scaleClient m n w u i = w i • u i := rfl

/-- Inner product expansion for `scaleClient` on the right. -/
theorem inner_scaleClient_right {m n : ℕ} (w : Fin m → ℝ) (u v : ClientVec m n) :
    ⟪u, scaleClient m n w v⟫_ℝ = ∑ i : Fin m, w i * ⟪u i, v i⟫_ℝ := by
  have hpi : ⟪u, scaleClient m n w v⟫_ℝ = ∑ i : Fin m, ⟪u i, scaleClient m n w v i⟫_ℝ := by
    simp [PiLp.inner_apply]
  rw [hpi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scaleClient_apply, real_inner_smul_right]

/-- Self-adjointness of `scaleClient`. -/
theorem inner_scaleClient_comm {m n : ℕ} (w : Fin m → ℝ) (u v : ClientVec m n) :
    ⟪scaleClient m n w u, v⟫_ℝ = ⟪u, scaleClient m n w v⟫_ℝ := by
  rw [real_inner_comm, inner_scaleClient_right, inner_scaleClient_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm]

/-- Composition of two `scaleClient` operators multiplies their diagonal weights. -/
theorem scaleClient_comp {m n : ℕ} (w₁ w₂ : Fin m → ℝ) (u : ClientVec m n) :
    scaleClient m n w₁ (scaleClient m n w₂ u) = scaleClient m n (fun i ↦ w₁ i * w₂ i) u :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by
    simp [scaleClient_apply, mul_smul]

/-- Cancellation `I_w (I_{w⁻¹} u) = u` when every weight `w i` is nonzero. -/
theorem scaleClient_inv_cancel {m n : ℕ} {w : Fin m → ℝ} (hw : ∀ i : Fin m, w i ≠ 0)
    (u : ClientVec m n) :
    scaleClient m n w (scaleClient m n (fun i ↦ (w i)⁻¹) u) = u :=
  WithLp.ofLp_injective 2 <| funext fun i ↦ by
    simp [scaleClient_apply, smul_smul, mul_inv_cancel₀ (hw i)]

/-! ### Section 2.1: Horizontal FL Problem and Consensus Reformulation -/

/-- Horizontal federated learning objective `\sum_{i=1}^m \alpha_i f_i(z)`
(`\eqref{prob_FL_original}`). -/
def flObj {m n : ℕ} (α : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, α i * f i z

/-- Definitional formula for `flObj`. -/
theorem flObj_def {m n : ℕ} (α : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    flObj α f z = ∑ i : Fin m, α i * f i z := rfl

/-- Evaluation lemma for `flObj`. -/
@[simp, grind =]
theorem flObj_eq {m n : ℕ} (α : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    flObj α f z = ∑ i : Fin m, α i * f i z := rfl

/-- Gradient `\sum_{i=1}^m \alpha_i \nabla f_i(z)` of the horizontal FL objective `flObj`. -/
def flGrad {m n : ℕ} (α : Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin m, α i • g i z

/-- Definitional formula for `flGrad`. -/
theorem flGrad_def {m n : ℕ} (α : Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    flGrad α g z = ∑ i : Fin m, α i • g i z := rfl

/-- Evaluation lemma for `flGrad`. -/
@[simp, grind =]
theorem flGrad_eq {m n : ℕ} (α : Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) :
    flGrad α g z = ∑ i : Fin m, α i • g i z := rfl

/-- Differentiability and exact gradient of `flObj`. -/
theorem hasGradientAt_flObj {m n : ℕ} (α : Fin m → ℝ)
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hg : ∀ i : Fin m, HasGradientAt (f i) (g i z) z) :
    HasGradientAt (flObj α f) (flGrad α g z) z := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hsum : HasFDerivAt (fun x ↦ ∑ i : Fin m, α i • f i x)
      (∑ i : Fin m, α i • innerSL ℝ (g i z)) z :=
    HasFDerivAt.fun_sum fun i _ ↦
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg i)).const_smul (α i)
  refine hsum.congr_fderiv ?_
  ext v
  simp [flGrad_eq, smul_eq_mul]

/-- Strong convexity of `flObj` with modulus `\sum_{i=1}^m \alpha_i c_i` under
nonnegative client weights `α i` and `c i`-strongly convex local losses `f i`. -/
theorem strongConvexOn_flObj {m n : ℕ} {α c : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hα : ∀ i : Fin m, 0 ≤ α i)
    (hg : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin n)), HasGradientAt (f i) (g i x) x)
    (hf : ∀ i : Fin m, StrongConvexOn Set.univ (c i) (f i)) :
    StrongConvexOn Set.univ (∑ i : Fin m, α i * c i) (flObj α f) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_flObj α (fun i ↦ hg i x))]
  intro x _ y _
  have hmono : ∀ i : Fin m, c i * ‖y - x‖ ^ 2 ≤ ⟪g i y - g i x, y - x⟫_ℝ := fun i ↦
    (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun z _ ↦ hg i z)).mp (hf i) x (mem_univ x) y (mem_univ y)
  calc (∑ i : Fin m, α i * c i) * ‖y - x‖ ^ 2
      = ∑ i : Fin m, α i * (c i * ‖y - x‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin m, α i * ⟪g i y - g i x, y - x⟫_ℝ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hmono i) (hα i)
    _ = ⟪flGrad α g y - flGrad α g x, y - x⟫_ℝ := by
          simp only [flGrad_eq, ← Finset.sum_sub_distrib, sum_inner, ← smul_sub,
            real_inner_smul_left]

/-- Consensus objective `\sum_{i=1}^m \alpha_i f_i(u_i)` (`\eqref{prob_FL_consensus}`). -/
def consensusObj {m n : ℕ} (α : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ClientVec m n) : ℝ :=
  ∑ i : Fin m, α i * f i (u i)

/-- Definitional formula for `consensusObj`. -/
theorem consensusObj_def {m n : ℕ} (α : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ClientVec m n) :
    consensusObj α f u = ∑ i : Fin m, α i * f i (u i) := rfl

/-- Evaluation lemma for `consensusObj`. -/
@[simp, grind =]
theorem consensusObj_eq {m n : ℕ} (α : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ClientVec m n) :
    consensusObj α f u = ∑ i : Fin m, α i * f i (u i) := rfl

/-- Consensus feasible set `\{(u, z) \mid u_i = z \text{ for all } i\}` in
`\eqref{prob_FL_consensus}`. -/
def consensusSet (m n : ℕ) : Set (ClientVec m n × EuclideanSpace ℝ (Fin n)) :=
  {p | ∀ i : Fin m, p.1 i = p.2}

/-- Definitional formula for `consensusSet`. -/
theorem consensusSet_def (m n : ℕ) :
    consensusSet m n =
      {p : ClientVec m n × EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, p.1 i = p.2} := rfl

/-- Membership characterization for `consensusSet` via `broadcast`. -/
@[simp, grind =]
theorem mem_consensusSet_iff {m n : ℕ} {p : ClientVec m n × EuclideanSpace ℝ (Fin n)} :
    p ∈ consensusSet m n ↔ p.1 = broadcast m n p.2 := by
  change (∀ i : Fin m, p.1 i = p.2) ↔ p.1 = broadcast m n p.2
  rw [WithLp.ext_iff, funext_iff]
  rfl

/-- On consensus vectors `broadcast m n z`, `consensusObj` reduces to `flObj`. -/
@[simp]
theorem consensusObj_broadcast {m n : ℕ} (α : Fin m → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    consensusObj α f (broadcast m n z) = flObj α f z := by
  simp [consensusObj_eq, flObj_eq]

/-- Solution equivalence between `\eqref{prob_FL_original}` and `\eqref{prob_FL_consensus}`:
`z` globally minimizes `flObj α f` iff `(broadcast m n z, z)` minimizes `consensusObj α f` on
`consensusSet m n`. -/
theorem isMinOn_flObj_iff_consensus {m n : ℕ} (α : Fin m → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (flObj α f) Set.univ z ↔
      IsMinOn (fun p : ClientVec m n × EuclideanSpace ℝ (Fin n) ↦ consensusObj α f p.1)
        (consensusSet m n) (broadcast m n z, z) := by
  constructor
  · intro hz p hp
    rw [mem_consensusSet_iff] at hp
    change consensusObj α f (broadcast m n z) ≤ consensusObj α f p.1
    rw [hp, consensusObj_broadcast, consensusObj_broadcast]
    exact hz (mem_univ p.2)
  · intro hp z' _
    have hmem : (broadcast m n z', z') ∈ consensusSet m n := mem_consensusSet_iff.mpr rfl
    simpa [consensusObj_broadcast] using hp hmem

/-- Every optimal solution `(u*, z*)` of `\eqref{prob_FL_consensus}` satisfies
`u* = broadcast m n z*` and minimizes `\eqref{prob_FL_original}`. -/
theorem consensus_minimizer_eq_broadcast {m n : ℕ} {α : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {u : ClientVec m n}
    {z : EuclideanSpace ℝ (Fin n)} (hfeas : (u, z) ∈ consensusSet m n)
    (hmin : IsMinOn (fun p : ClientVec m n × EuclideanSpace ℝ (Fin n) ↦ consensusObj α f p.1)
      (consensusSet m n) (u, z)) :
    u = broadcast m n z ∧ IsMinOn (flObj α f) Set.univ z := by
  have hu : u = broadcast m n z := mem_consensusSet_iff.mp hfeas
  refine ⟨hu, (isMinOn_flObj_iff_consensus α f z).mpr ?_⟩
  simpa [hu] using hmin

/-! ### Section 2.2: Classical Two-Block ADMM -/

/-- Augmented Lagrangian `L_\beta(x, y, \lambda)` (`\eqref{AL_classic_admm}`) for the two-block
linearly constrained problem `\eqref{prob_admm_original}`. -/
def admmAugLag {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃]
    (θ₁ : E₁ → ℝ) (θ₂ : E₂ → ℝ) (A : E₁ →L[ℝ] E₃) (B : E₂ →L[ℝ] E₃) (b : E₃)
    (β : ℝ) (x : E₁) (y : E₂) (lam : E₃) : ℝ :=
  θ₁ x + θ₂ y - ⟪lam, A x + B y - b⟫_ℝ + (β / 2) * ‖A x + B y - b‖ ^ 2

/-- Definitional formula for `admmAugLag`. -/
theorem admmAugLag_def {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃]
    (θ₁ : E₁ → ℝ) (θ₂ : E₂ → ℝ) (A : E₁ →L[ℝ] E₃) (B : E₂ →L[ℝ] E₃) (b : E₃)
    (β : ℝ) (x : E₁) (y : E₂) (lam : E₃) :
    admmAugLag θ₁ θ₂ A B b β x y lam =
      θ₁ x + θ₂ y - ⟪lam, A x + B y - b⟫_ℝ + (β / 2) * ‖A x + B y - b‖ ^ 2 := rfl

/-- Evaluation lemma for `admmAugLag`. -/
@[simp, grind =]
theorem admmAugLag_eq {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃]
    (θ₁ : E₁ → ℝ) (θ₂ : E₂ → ℝ) (A : E₁ →L[ℝ] E₃) (B : E₂ →L[ℝ] E₃) (b : E₃)
    (β : ℝ) (x : E₁) (y : E₂) (lam : E₃) :
    admmAugLag θ₁ θ₂ A B b β x y lam =
      θ₁ x + θ₂ y - ⟪lam, A x + B y - b⟫_ℝ + (β / 2) * ‖A x + B y - b‖ ^ 2 := rfl

/-- One Gauss–Seidel iteration of classical ADMM (`\eqref{admm}`). -/
def IsADMMStep {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃]
    (θ₁ : E₁ → ℝ) (θ₂ : E₂ → ℝ) (A : E₁ →L[ℝ] E₃) (B : E₂ →L[ℝ] E₃) (b : E₃)
    (β : ℝ) (y_k : E₂) (lam_k : E₃) (x_next : E₁) (y_next : E₂) (lam_next : E₃) : Prop :=
  IsMinOn (fun x ↦ admmAugLag θ₁ θ₂ A B b β x y_k lam_k) Set.univ x_next ∧
    IsMinOn (fun y ↦ admmAugLag θ₁ θ₂ A B b β x_next y lam_k) Set.univ y_next ∧
    lam_next = lam_k - β • (A x_next + B y_next - b)

/-- Characterization of `IsADMMStep`. -/
@[simp, grind =]
theorem isADMMStep_iff {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃]
    (θ₁ : E₁ → ℝ) (θ₂ : E₂ → ℝ) (A : E₁ →L[ℝ] E₃) (B : E₂ →L[ℝ] E₃) (b : E₃)
    (β : ℝ) (y_k : E₂) (lam_k : E₃) (x_next : E₁) (y_next : E₂) (lam_next : E₃) :
    IsADMMStep θ₁ θ₂ A B b β y_k lam_k x_next y_next lam_next ↔
      IsMinOn (fun x ↦ admmAugLag θ₁ θ₂ A B b β x y_k lam_k) Set.univ x_next ∧
        IsMinOn (fun y ↦ admmAugLag θ₁ θ₂ A B b β x_next y lam_k) Set.univ y_next ∧
        lam_next = lam_k - β • (A x_next + B y_next - b) := Iff.rfl

/-! ### Section 2.3: Client and Global Augmented Lagrangians and Vanilla FedADMM -/

/-- Client-level augmented Lagrangian `L_{\beta_i}(u_i, \lambda_i, z)`
(`\eqref{AL_sum}`, `\eqref{AL_client_i}`). -/
def clientAugLag {n : ℕ} (f_i : EuclideanSpace ℝ (Fin n) → ℝ) (β_i : ℝ)
    (u_i lam_i z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f_i u_i - ⟪lam_i, u_i - z⟫_ℝ + (β_i / 2) * ‖u_i - z‖ ^ 2

/-- Definitional formula for `clientAugLag`. -/
theorem clientAugLag_def {n : ℕ} (f_i : EuclideanSpace ℝ (Fin n) → ℝ) (β_i : ℝ)
    (u_i lam_i z : EuclideanSpace ℝ (Fin n)) :
    clientAugLag f_i β_i u_i lam_i z =
      f_i u_i - ⟪lam_i, u_i - z⟫_ℝ + (β_i / 2) * ‖u_i - z‖ ^ 2 := rfl

/-- Evaluation lemma for `clientAugLag`. -/
@[simp, grind =]
theorem clientAugLag_eq {n : ℕ} (f_i : EuclideanSpace ℝ (Fin n) → ℝ) (β_i : ℝ)
    (u_i lam_i z : EuclideanSpace ℝ (Fin n)) :
    clientAugLag f_i β_i u_i lam_i z =
      f_i u_i - ⟪lam_i, u_i - z⟫_ℝ + (β_i / 2) * ‖u_i - z‖ ^ 2 := rfl

/-- Client-level partial gradient `\nabla_{u_i} L_{\beta_i}(u_i, \lambda_i, z) =
\nabla f_i(u_i) - \lambda_i + \beta_i (u_i - z)`. -/
def clientAugLagGrad {n : ℕ}
    (g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β_i : ℝ)
    (u_i lam_i z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  g_i u_i - lam_i + β_i • (u_i - z)

/-- Definitional formula for `clientAugLagGrad`. -/
theorem clientAugLagGrad_def {n : ℕ}
    (g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β_i : ℝ)
    (u_i lam_i z : EuclideanSpace ℝ (Fin n)) :
    clientAugLagGrad g_i β_i u_i lam_i z = g_i u_i - lam_i + β_i • (u_i - z) := rfl

/-- Evaluation lemma for `clientAugLagGrad`. -/
@[simp, grind =]
theorem clientAugLagGrad_eq {n : ℕ}
    (g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β_i : ℝ)
    (u_i lam_i z : EuclideanSpace ℝ (Fin n)) :
    clientAugLagGrad g_i β_i u_i lam_i z = g_i u_i - lam_i + β_i • (u_i - z) := rfl

private lemma hasGradientAt_clientAugLag_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f_i : E → ℝ} {g_i : E → E} {β_i : ℝ}
    {u_i lam_i z : E} (hg : HasGradientAt f_i (g_i u_i) u_i) :
    HasGradientAt (fun v ↦ f_i v - ⟪lam_i, v - z⟫_ℝ + (β_i / 2) * ‖v - z‖ ^ 2)
      (g_i u_i - lam_i + β_i • (u_i - z)) u_i := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hf : HasFDerivAt f_i (innerSL ℝ (g_i u_i)) u_i :=
    hasGradientAt_iff_hasFDerivAt_innerSL.mp hg
  have hsub : HasFDerivAt (fun v : E ↦ v - z) (ContinuousLinearMap.id ℝ E) u_i :=
    (hasFDerivAt_id u_i).sub_const z
  have hlin : HasFDerivAt (fun v : E ↦ ⟪lam_i, v - z⟫_ℝ) (innerSL ℝ lam_i) u_i := by
    have h := (hasFDerivAt_const lam_i u_i).inner ℝ hsub
    refine h.congr_fderiv ?_
    ext w
    simp
  have hquad : HasFDerivAt (fun v : E ↦ (β_i / 2) * ‖v - z‖ ^ 2)
      ((β_i / 2) • (2 • innerSL ℝ (u_i - z))) u_i := by
    have hns : HasFDerivAt (fun v : E ↦ ‖v - z‖ ^ 2) (2 • innerSL ℝ (u_i - z)) u_i := by
      simpa [Function.comp_def] using
        ((hasStrictFDerivAt_norm_sq (u_i - z)).hasFDerivAt.comp u_i hsub)
    exact (hns.const_mul (β_i / 2)).congr_fderiv (by ext w; simp [smul_eq_mul])
  refine ((hf.sub hlin).add hquad).congr_fderiv ?_
  ext w
  simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
    inner_add_left, inner_sub_left, real_inner_smul_left]
  ring

/-- Exact Fréchet/gradient derivative of `u_i \mapsto L_{\beta_i}(u_i, \lambda_i, z)`. -/
theorem hasGradientAt_clientAugLag {n : ℕ} {f_i : EuclideanSpace ℝ (Fin n) → ℝ}
    {g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {β_i : ℝ}
    {u_i lam_i z : EuclideanSpace ℝ (Fin n)} (hg : HasGradientAt f_i (g_i u_i) u_i) :
    HasGradientAt (fun v ↦ clientAugLag f_i β_i v lam_i z)
      (clientAugLagGrad g_i β_i u_i lam_i z) u_i :=
  hasGradientAt_clientAugLag_hilbert hg

/-- Strong convexity of `v \mapsto L_{\beta_i}(v, \lambda_i, z)` with modulus `c_i + \beta_i` when
`f_i` is `c_i`-strongly convex. -/
theorem strongConvexOn_clientAugLag {n : ℕ} {f_i : EuclideanSpace ℝ (Fin n) → ℝ}
    {g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c_i β_i : ℝ}
    (hg : ∀ x, HasGradientAt f_i (g_i x) x)
    (hf : StrongConvexOn Set.univ c_i f_i)
    (lam_i z : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn Set.univ (c_i + β_i) (fun v ↦ clientAugLag f_i β_i v lam_i z) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun v _ ↦ hasGradientAt_clientAugLag (hg v))]
  intro x _ y _
  have hmono : c_i * ‖y - x‖ ^ 2 ≤ ⟪g_i y - g_i x, y - x⟫_ℝ :=
    (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun v _ ↦ hg v)).mp hf x (mem_univ x) y (mem_univ y)
  have hdiff : clientAugLagGrad g_i β_i y lam_i z - clientAugLagGrad g_i β_i x lam_i z =
      (g_i y - g_i x) + β_i • (y - x) := by
    simp only [clientAugLagGrad_eq]
    rw [show g_i y - lam_i + β_i • (y - z) - (g_i x - lam_i + β_i • (x - z)) =
      (g_i y - g_i x) + (β_i • (y - z) - β_i • (x - z)) by abel,
      ← smul_sub, show (y - z) - (x - z) = y - x by abel]
  rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

/-- Gradient Lipschitz smoothness of `v \mapsto L_{\beta_i}(v, \lambda_i, z)` with constant
`s_i + \beta_i` when `f_i` has `s_i`-Lipschitz gradient and `0 \le \beta_i`. -/
theorem hasLipschitzGrad_clientAugLag {n : ℕ} {f_i : EuclideanSpace ℝ (Fin n) → ℝ}
    {g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {s_i β_i : ℝ}
    (hf : TauCeti.HasLipschitzGrad s_i f_i g_i) (hβ : 0 ≤ β_i)
    (lam_i z : EuclideanSpace ℝ (Fin n)) :
    TauCeti.HasLipschitzGrad (s_i + β_i)
      (fun v ↦ clientAugLag f_i β_i v lam_i z)
      (fun v ↦ clientAugLagGrad g_i β_i v lam_i z) := by
  refine ⟨add_nonneg hf.nonneg hβ, fun v ↦ ?_, fun x y ↦ ?_⟩
  · have hg : HasGradientAt f_i (g_i v) v :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hf.hasFDerivAt v)
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_clientAugLag hg)
  · have hdiff : clientAugLagGrad g_i β_i x lam_i z - clientAugLagGrad g_i β_i y lam_i z =
        (g_i x - g_i y) + β_i • (x - y) := by
      simp only [clientAugLagGrad_eq]
      rw [show g_i x - lam_i + β_i • (x - z) - (g_i y - lam_i + β_i • (y - z)) =
        (g_i x - g_i y) + (β_i • (x - z) - β_i • (y - z)) by abel,
        ← smul_sub, show (x - z) - (y - z) = x - y by abel]
    rw [hdiff]
    calc ‖(g_i x - g_i y) + β_i • (x - y)‖
        ≤ ‖g_i x - g_i y‖ + ‖β_i • (x - y)‖ := norm_add_le _ _
      _ ≤ s_i * ‖x - y‖ + β_i * ‖x - y‖ := by
          rw [norm_smul, Real.norm_of_nonneg hβ]
          exact add_le_add_left (hf.lipschitz x y) _
      _ = (s_i + β_i) * ‖x - y‖ := by ring

/-- First-order optimality condition for the client `u_i`-subproblem (`\eqref{opt_con_u_kplus1}`):
when `f_i` is `c_i`-strongly convex with `0 \le c_i + \beta_i`, `u_i` globally minimizes
`L_{\beta_i}(\cdot, \lambda_i, z)` iff `\nabla_{u_i} L_{\beta_i}(u_i, \lambda_i, z) = 0`. -/
theorem isMinOn_clientAugLag_iff {n : ℕ} {f_i : EuclideanSpace ℝ (Fin n) → ℝ}
    {g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c_i β_i : ℝ}
    (hg : ∀ x, HasGradientAt f_i (g_i x) x)
    (hf : StrongConvexOn Set.univ c_i f_i) (hcb : 0 ≤ c_i + β_i)
    (u_i lam_i z : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun v ↦ clientAugLag f_i β_i v lam_i z) Set.univ u_i ↔
      clientAugLagGrad g_i β_i u_i lam_i z = 0 :=
  isMinOn_iff_gradient_eq_zero_of_convexOn
    ((strongConvexOn_clientAugLag hg hf lam_i z).convexOn (Pi.le_def.mpr fun _ ↦ by positivity))
    (fun v ↦ hasGradientAt_clientAugLag (hg v)) u_i

/-- Existence and uniqueness of the exact client `u_i`-subproblem minimizer
(`\eqref{fedadmm_vanilla_u}`). -/
theorem existsUnique_isMinOn_clientAugLag {n : ℕ} {f_i : EuclideanSpace ℝ (Fin n) → ℝ}
    {g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c_i β_i : ℝ}
    (hg : ∀ x, HasGradientAt f_i (g_i x) x)
    (hf : StrongConvexOn Set.univ c_i f_i) (hcb : 0 < c_i + β_i)
    (lam_i z : EuclideanSpace ℝ (Fin n)) :
    ∃! u_i : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun v ↦ clientAugLag f_i β_i v lam_i z) Set.univ u_i :=
  existsUnique_isMinOn_of_strongConvexOn hcb (strongConvexOn_clientAugLag hg hf lam_i z)

/-- Global augmented Lagrangian `L_{\alpha, \beta}(u, \lambda, z) =
\sum_{i=1}^m \alpha_i L_{\beta_i}(u_i, \lambda_i, z)` (`\eqref{AL_sum}`). -/
def augLag {m n : ℕ} (α β : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ClientVec m n) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, α i * clientAugLag (f i) (β i) (u i) (lam i) z

/-- Definitional formula for `augLag`. -/
theorem augLag_def {m n : ℕ} (α β : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ClientVec m n) (z : EuclideanSpace ℝ (Fin n)) :
    augLag α β f u lam z = ∑ i : Fin m, α i * clientAugLag (f i) (β i) (u i) (lam i) z := rfl

/-- Evaluation lemma for `augLag`. -/
@[simp, grind =]
theorem augLag_eq {m n : ℕ} (α β : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ClientVec m n) (z : EuclideanSpace ℝ (Fin n)) :
    augLag α β f u lam z = ∑ i : Fin m, α i * clientAugLag (f i) (β i) (u i) (lam i) z := rfl

/-- Matrix-operator form of the augmented Lagrangian (`\eqref{aug_lag_vector}`):
`L_{\alpha,\beta}(u,\lambda,z) = \alpha^\top f(u) - \langle \lambda, I_\alpha(u - B z) \rangle
+ \frac{1}{2} \langle u - B z, I_\alpha I_\beta (u - B z) \rangle`. -/
theorem augLag_eq_inner {m n : ℕ} (α β : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ClientVec m n) (z : EuclideanSpace ℝ (Fin n)) :
    augLag α β f u lam z =
      consensusObj α f u - ⟪lam, scaleClient m n α (u - broadcast m n z)⟫_ℝ +
        (1 / 2) *
          ⟪u - broadcast m n z, scaleClient m n α (scaleClient m n β (u - broadcast m n z))⟫_ℝ := by
  rw [augLag_eq, consensusObj_eq, inner_scaleClient_right, scaleClient_comp,
    inner_scaleClient_right]
  simp only [clientAugLag_eq, PiLp.sub_apply, broadcast_apply, real_inner_self_eq_norm_sq,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Closed-form global server aggregation (`\eqref{fedadmm_vanilla_z_solution}`):
`\hat{z} = (\sum_{i=1}^m \alpha_i \beta_i)^{-1} \sum_{i=1}^m \alpha_i (\beta_i u_i - \lambda_i)`. -/
def vanillaServerAgg {m n : ℕ} (α β : Fin m → ℝ) (u lam : ClientVec m n) :
    EuclideanSpace ℝ (Fin n) :=
  (∑ i : Fin m, α i * β i)⁻¹ • ∑ i : Fin m, α i • (β i • u i - lam i)

/-- Definitional formula for `vanillaServerAgg`. -/
theorem vanillaServerAgg_def {m n : ℕ} (α β : Fin m → ℝ) (u lam : ClientVec m n) :
    vanillaServerAgg α β u lam =
      (∑ i : Fin m, α i * β i)⁻¹ • ∑ i : Fin m, α i • (β i • u i - lam i) := rfl

/-- Evaluation lemma for `vanillaServerAgg`. -/
@[simp, grind =]
theorem vanillaServerAgg_eq {m n : ℕ} (α β : Fin m → ℝ) (u lam : ClientVec m n) :
    vanillaServerAgg α β u lam =
      (∑ i : Fin m, α i * β i)⁻¹ • ∑ i : Fin m, α i • (β i • u i - lam i) := rfl

/-- First-order characteristic equation of `vanillaServerAgg α β u lam`:
`\sum_{i=1}^m \alpha_i (\lambda_i - \beta_i (u_i - \hat{z})) = 0` when
`\sum_{i=1}^m \alpha_i \beta_i \ne 0`. -/
theorem sum_alpha_sub_smul_vanillaServerAgg {m n : ℕ} {α β : Fin m → ℝ}
    (hsum : ∑ i : Fin m, α i * β i ≠ 0) (u lam : ClientVec m n) :
    ∑ i : Fin m, α i • (lam i - β i • (u i - vanillaServerAgg α β u lam)) = 0 := by
  let zhat := vanillaServerAgg α β u lam
  have h1 : ∀ i : Fin m,
      α i • (lam i - β i • (u i - zhat)) =
        (α i * β i) • zhat - α i • (β i • u i - lam i) := fun i ↦ by
    simp only [smul_sub, smul_smul]
    abel
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_sub_distrib, ← Finset.sum_smul]
  dsimp only [zhat]
  rw [vanillaServerAgg_eq, smul_smul, mul_inv_cancel₀ hsum, one_smul, sub_self]

/-- Exact quadratic completion-of-squares identity in `z` for `augLag α β f u lam z`. -/
theorem augLag_z_quad_identity {m n : ℕ} {α β : Fin m → ℝ}
    (hsum : ∑ i : Fin m, α i * β i ≠ 0) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ClientVec m n) (z : EuclideanSpace ℝ (Fin n)) :
    augLag α β f u lam z =
      augLag α β f u lam (vanillaServerAgg α β u lam) +
        ((∑ i : Fin m, α i * β i) / 2) * ‖z - vanillaServerAgg α β u lam‖ ^ 2 := by
  let zhat := vanillaServerAgg α β u lam
  have hsplit : ∀ i : Fin m,
      clientAugLag (f i) (β i) (u i) (lam i) z -
        clientAugLag (f i) (β i) (u i) (lam i) zhat =
        ⟪lam i - β i • (u i - zhat), z - zhat⟫_ℝ + (β i / 2) * ‖z - zhat‖ ^ 2 := fun i ↦ by
    simp only [clientAugLag_eq]
    have hudiff : u i - z = (u i - zhat) - (z - zhat) := by abel
    have hnsq : ‖u i - z‖ ^ 2 =
        ‖u i - zhat‖ ^ 2 - 2 * ⟪u i - zhat, z - zhat⟫_ℝ + ‖z - zhat‖ ^ 2 := by
      rw [hudiff, norm_sub_sq_real]
    have hin : ⟪lam i, u i - z⟫_ℝ = ⟪lam i, u i - zhat⟫_ℝ - ⟪lam i, z - zhat⟫_ℝ := by
      rw [hudiff, inner_sub_right]
    rw [hnsq, hin, inner_sub_left (lam i), real_inner_smul_left]
    ring
  have hdiff : augLag α β f u lam z - augLag α β f u lam zhat =
      ((∑ i : Fin m, α i * β i) / 2) * ‖z - zhat‖ ^ 2 := by
    rw [augLag_eq, augLag_eq, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, hsplit, mul_add, Finset.sum_add_distrib]
    have hzero : ∑ i : Fin m, α i * ⟪lam i - β i • (u i - zhat), z - zhat⟫_ℝ = 0 := by
      have hrew : ∀ i : Fin m,
          α i * ⟪lam i - β i • (u i - zhat), z - zhat⟫_ℝ =
            ⟪α i • (lam i - β i • (u i - zhat)), z - zhat⟫_ℝ := fun i ↦
        (real_inner_smul_left _ _ _).symm
      rw [Finset.sum_congr rfl fun i _ ↦ hrew i, ← sum_inner,
        sum_alpha_sub_smul_vanillaServerAgg hsum u lam, inner_zero_left]
    rw [hzero, zero_add]
    have hquad : ∑ i : Fin m, α i * ((β i / 2) * ‖z - zhat‖ ^ 2) =
        ((∑ i : Fin m, α i * β i) / 2) * ‖z - zhat‖ ^ 2 := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    exact hquad
  dsimp only [zhat] at hdiff
  linarith

/-- Closed-form equivalence `\eqref{fedadmm_vanilla_z}` $\iff$ `\eqref{fedadmm_vanilla_z_solution}`:
when `0 < \sum_{i=1}^m \alpha_i \beta_i`, `z` globally minimizes
`z \mapsto L_{\alpha,\beta}(u,\lambda,z)` if and only if `z = vanillaServerAgg α β u lam`. -/
theorem isMinOn_augLag_z_iff {m n : ℕ} {α β : Fin m → ℝ}
    (hsum : 0 < ∑ i : Fin m, α i * β i) (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ClientVec m n) (z : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun z' ↦ augLag α β f u lam z') Set.univ z ↔ z = vanillaServerAgg α β u lam := by
  constructor
  · intro hmin
    have hle := augLag_z_quad_identity hsum.ne' f u lam z
    have hmin_z : augLag α β f u lam z ≤ augLag α β f u lam (vanillaServerAgg α β u lam) :=
      hmin (mem_univ _)
    have hsq_nonpos :
        ((∑ i : Fin m, α i * β i) / 2) * ‖z - vanillaServerAgg α β u lam‖ ^ 2 ≤ 0 := by linarith
    have hnorm0 : ‖z - vanillaServerAgg α β u lam‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos (by positivity))
        (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl z' _
    change augLag α β f u lam (vanillaServerAgg α β u lam) ≤ augLag α β f u lam z'
    have hle := augLag_z_quad_identity hsum.ne' f u lam z'
    have hnn :
        0 ≤ ((∑ i : Fin m, α i * β i) / 2) * ‖z' - vanillaServerAgg α β u lam‖ ^ 2 := by
      positivity
    linarith

/-- Single local full-batch gradient descent step on `L_{\beta_i}(\cdot, \lambda_i, z)`
(`\eqref{fedadmm_vanilla_u_FGD}`):
`u_i^{k, e+1} = u_i^{k, e} - \eta_i \nabla_{u_i} L_{\beta_i}(u_i^{k, e}, \lambda_i^k, z^k)`. -/
def localGradStep {n : ℕ}
    (g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β_i η_i : ℝ)
    (lam_i z u_i : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  u_i - η_i • clientAugLagGrad g_i β_i u_i lam_i z

/-- Definitional formula for `localGradStep`. -/
theorem localGradStep_def {n : ℕ}
    (g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β_i η_i : ℝ)
    (lam_i z u_i : EuclideanSpace ℝ (Fin n)) :
    localGradStep g_i β_i η_i lam_i z u_i =
      u_i - η_i • clientAugLagGrad g_i β_i u_i lam_i z := rfl

/-- Evaluation lemma for `localGradStep`. -/
@[simp, grind =]
theorem localGradStep_eq {n : ℕ}
    (g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β_i η_i : ℝ)
    (lam_i z u_i : EuclideanSpace ℝ (Fin n)) :
    localGradStep g_i β_i η_i lam_i z u_i =
      u_i - η_i • clientAugLagGrad g_i β_i u_i lam_i z := rfl

/-- Exact iterative trajectory predicate for Vanilla FedADMM (`\eqref{fedadmm_vanilla}`). -/
def IsVanillaFedADMMSeq {m n : ℕ} (α β : Fin m → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ℕ → ClientVec m n) (z : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ,
    (∀ i : Fin m, IsMinOn (fun v ↦ clientAugLag (f i) (β i) v (lam k i) (z k)) Set.univ
      (u (k + 1) i)) ∧
    (∀ i : Fin m, lam (k + 1) i = lam k i - β i • (u (k + 1) i - z k)) ∧
    z (k + 1) = vanillaServerAgg α β (u (k + 1)) (lam (k + 1))

/-- Characterization of `IsVanillaFedADMMSeq`. -/
@[simp, grind =]
theorem isVanillaFedADMMSeq_iff {m n : ℕ} (α β : Fin m → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ℕ → ClientVec m n) (z : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsVanillaFedADMMSeq α β f u lam z ↔
      ∀ k : ℕ,
        (∀ i : Fin m, IsMinOn (fun v ↦ clientAugLag (f i) (β i) v (lam k i) (z k)) Set.univ
          (u (k + 1) i)) ∧
        (∀ i : Fin m, lam (k + 1) i = lam k i - β i • (u (k + 1) i - z k)) ∧
        z (k + 1) = vanillaServerAgg α β (u (k + 1)) (lam (k + 1)) := Iff.rfl

/-- One communication round of Vanilla FedADMM with partial client participation
`M_k \subseteq [m]` and `E` local gradient descent steps. -/
def vanillaFedADMMAlgoStep {m n : ℕ} (α β η : Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (E : ℕ) (M_k : Finset (Fin m))
    (u_k lam_k : ClientVec m n) (z_k : EuclideanSpace ℝ (Fin n)) :
    ClientVec m n × ClientVec m n × EuclideanSpace ℝ (Fin n) :=
  let u_next : ClientVec m n := WithLp.toLp 2 fun i ↦
    if i ∈ M_k then (localGradStep (g i) (β i) (η i) (lam_k i) z_k)^[E] z_k else u_k i
  let lam_next : ClientVec m n := WithLp.toLp 2 fun i ↦
    if i ∈ M_k then lam_k i - β i • (u_next i - z_k) else lam_k i
  let z_next : EuclideanSpace ℝ (Fin n) := vanillaServerAgg α β u_next lam_next
  (u_next, lam_next, z_next)

/-- Definitional formula for `vanillaFedADMMAlgoStep`. -/
theorem vanillaFedADMMAlgoStep_def {m n : ℕ} (α β η : Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (E : ℕ) (M_k : Finset (Fin m))
    (u_k lam_k : ClientVec m n) (z_k : EuclideanSpace ℝ (Fin n)) :
    vanillaFedADMMAlgoStep α β η g E M_k u_k lam_k z_k =
      let u_next : ClientVec m n := WithLp.toLp 2 fun i ↦
        if i ∈ M_k then (localGradStep (g i) (β i) (η i) (lam_k i) z_k)^[E] z_k else u_k i
      let lam_next : ClientVec m n := WithLp.toLp 2 fun i ↦
        if i ∈ M_k then lam_k i - β i • (u_next i - z_k) else lam_k i
      (u_next, lam_next, vanillaServerAgg α β u_next lam_next) := rfl

end Papers.arxiv_2402_13989

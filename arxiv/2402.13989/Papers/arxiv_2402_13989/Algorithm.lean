module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongcun Song, Ziqi Wang, and Enrique Zuazua, "FedADMM-InSa: An Inexact and Self-Adaptive ADMM
for Federated Learning", arXiv:2402.13989 (v1), https://arxiv.org/abs/2402.13989 (Neural Networks,
vol. 181, 106772, 2025, DOI: 10.1016/j.neunet.2024.106772). Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Papers.arxiv_2402_13989.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# FedADMM-In and FedADMM-InSa: Algorithms, Inexactness Criterion, and Self-Adaptive Penalties

This module formalizes Section 3 of Yongcun Song, Ziqi Wang,
and Enrique Zuazua, *"FedADMM-InSa: An Inexact and Self-Adaptive ADMM for Federated Learning"*
(`arXiv:2402.13989v1`, *Neural Networks*, vol. 181, 106772, 2025):

- Server aggregation with memory (`memoryServerAgg`, `\eqref{fedadmm_with_delta_z}`), proximal
  augmented Lagrangian interpretation (`proxAugLagZ`, eq. 226, `\eqref{fedadmm_in_z}`),
  closed-form optimality equivalence (`isMinOn_proxAugLagZ_iff`), and first-order variational
  inequality (`memoryServerAgg_vi`, `\eqref{opt_3}`).
- Local subproblem optimality residual (`localResidual`, `localResidualVec`, `\eqref{error_i_k}`),
  equivalent forms of the adaptive inexactness threshold (`sigmaBound_iff_div`, `\eqref{sigma}`,
  `\eqref{sigma_equi}`), and the `FedADMM-In` iterative scheme (`IsFedADMMInSeq`,
  `\eqref{fedadmm_in}`).
- Constructive finite-step gradient descent termination (`exists_localGradSteps_le`), one-round
  algorithm update (`fedADMMInAlgoStep`), and infinite trajectory
  existence (`exists_fedADMMInSeq`).
- Primal and dual residuals (`primalResidual`, `dualResidual`, `\eqref{pri_residual}`,
  `\eqref{dua_residual}`), self-adaptive penalty update (`adaptiveBetaUpdate`,
  `\eqref{self_adp_beta_rule}`), and the `FedADMM-InSa` scheme (`IsFedADMMInSaSeq`,
  `fedADMMInSaAlgoStep`, `exists_fedADMMInSaSeq`, `\eqref{fedadmm_insa}`, `\eqref{sigma_adp}`).

## Main declarations

- `memoryServerAgg`, `proxAugLagZ`, `proxAugLagZ_quad_identity`, `isMinOn_proxAugLagZ_iff`,
  `memoryServerAgg_vi_eq_zero`, `memoryServerAgg_vi`
- `localResidual`, `localResidualVec`, `sigmaBound_iff_div`, `IsFedADMMInSeq`,
  `isFedADMMInSeq_iff_argMin`
- `exists_localGradSteps_le`, `fedADMMInAlgoStep`, `exists_fedADMMInSeq`
- `primalResidual`, `dualResidual`, `adaptiveBetaUpdate`, `IsFedADMMInSaSeq`,
  `fedADMMInSaAlgoStep`, `exists_fedADMMInSaSeq`

## Source correspondence

Formalizes Section 3 (`\label{sec_our_algorithm_design}`, lines 207–428) and the optimality
conditions `\eqref{opt_1}`–`\eqref{opt_3}` (lines 675–683) of
`main.tex` (`arXiv:2402.13989v1`).

## Formalization Notes

See `README.md#formalization-notes` for the cold-start `while`-loop initialization issue in
Algorithm 2 and Algorithm 3 when
`e_i^k(u_i^k) = 0 ≠ e_i^k(z^k)`, the subscript `L_{\beta_i}` vs. `L_{\beta_i^k}` in Algorithm 3
(line 404), and the equality `\sigma_i^{k+1} = \frac{\sqrt{2}}{\sqrt{2} + \sqrt{\beta_i^{k+1}/c_i}}`
(line 417) vs. the strict inequality `\eqref{sigma_adp}`.
-/

@[expose] public section

noncomputable section

open Filter Finset Set Topology
open PaperLib.Optimization.FirstOrder
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2402_13989

/-! ### Section 3.1: Server's Aggregation with Memory -/

/-- Server aggregation with memory (`\eqref{fedadmm_with_delta_z}`):
`z^{k+1} = \frac{1}{1+\delta} \hat{z}^{k+1} + \frac{\delta}{1+\delta} z^k`, where
`\hat{z}^{k+1} = vanillaServerAgg α β u lam`. -/
def memoryServerAgg {m n : ℕ} (α β : Fin m → ℝ) (δ : ℝ)
    (u lam : ClientVec m n) (z_k : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 / (1 + δ)) • vanillaServerAgg α β u lam + (δ / (1 + δ)) • z_k

/-- Definitional formula for `memoryServerAgg`. -/
theorem memoryServerAgg_def {m n : ℕ} (α β : Fin m → ℝ) (δ : ℝ)
    (u lam : ClientVec m n) (z_k : EuclideanSpace ℝ (Fin n)) :
    memoryServerAgg α β δ u lam z_k =
      (1 / (1 + δ)) • vanillaServerAgg α β u lam + (δ / (1 + δ)) • z_k := rfl

/-- Evaluation lemma for `memoryServerAgg`. -/
@[simp, grind =]
theorem memoryServerAgg_eq {m n : ℕ} (α β : Fin m → ℝ) (δ : ℝ)
    (u lam : ClientVec m n) (z_k : EuclideanSpace ℝ (Fin n)) :
    memoryServerAgg α β δ u lam z_k =
      (1 / (1 + δ)) • vanillaServerAgg α β u lam + (δ / (1 + δ)) • z_k := rfl

/-- Factoring `(1 + δ)⁻¹` out of `memoryServerAgg`. -/
theorem memoryServerAgg_eq_inv_smul {m n : ℕ} (α β : Fin m → ℝ) (δ : ℝ)
    (u lam : ClientVec m n) (z_k : EuclideanSpace ℝ (Fin n)) :
    memoryServerAgg α β δ u lam z_k =
      (1 + δ)⁻¹ • (vanillaServerAgg α β u lam + δ • z_k) := by
  simp only [memoryServerAgg_eq, div_eq_inv_mul, ← smul_smul, ← smul_add, one_smul]

/-- Characteristic relation `(z_next - zhat) + δ • (z_next - z_k) = 0` for
`z_next = memoryServerAgg α β δ u lam z_k`. -/
theorem memoryServerAgg_sub_add_smul {m n : ℕ} {α β : Fin m → ℝ} {δ : ℝ} (hδ : 1 + δ ≠ 0)
    (u lam : ClientVec m n) (z_k : EuclideanSpace ℝ (Fin n)) :
    (memoryServerAgg α β δ u lam z_k - vanillaServerAgg α β u lam) +
      δ • (memoryServerAgg α β δ u lam z_k - z_k) = 0 := by
  ext j
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    memoryServerAgg_eq]
  field_simp
  ring

/-- Proximal-regularized global augmented Lagrangian subproblem (`\eqref{fedadmm_in_z}` / eq. 226):
`L_{\alpha,\beta}(u, \lambda, z) + \frac{\delta}{2} \sum_{i=1}^m \alpha_i \beta_i \|z - z^k\|^2`. -/
def proxAugLagZ {m n : ℕ} (α β : Fin m → ℝ) (δ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ClientVec m n) (z_k z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  augLag α β f u lam z + (δ / 2) * (∑ i : Fin m, α i * β i) * ‖z - z_k‖ ^ 2

/-- Definitional formula for `proxAugLagZ`. -/
theorem proxAugLagZ_def {m n : ℕ} (α β : Fin m → ℝ) (δ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ClientVec m n) (z_k z : EuclideanSpace ℝ (Fin n)) :
    proxAugLagZ α β δ f u lam z_k z =
      augLag α β f u lam z + (δ / 2) * (∑ i : Fin m, α i * β i) * ‖z - z_k‖ ^ 2 := rfl

/-- Evaluation lemma for `proxAugLagZ`. -/
@[simp, grind =]
theorem proxAugLagZ_eq {m n : ℕ} (α β : Fin m → ℝ) (δ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ClientVec m n) (z_k z : EuclideanSpace ℝ (Fin n)) :
    proxAugLagZ α β δ f u lam z_k z =
      augLag α β f u lam z + (δ / 2) * (∑ i : Fin m, α i * β i) * ‖z - z_k‖ ^ 2 := rfl

/-- Quadratic form identity for `B x` under `I_\alpha I_\beta`:
`\langle B x, I_\alpha I_\beta B x \rangle = (\sum_{i=1}^m \alpha_i \beta_i) \|x\|^2`. -/
theorem inner_broadcast_scaleClient_broadcast {m n : ℕ} (α β : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪broadcast m n x, scaleClient m n α (scaleClient m n β (broadcast m n x))⟫_ℝ =
      (∑ i : Fin m, α i * β i) * ‖x‖ ^ 2 := by
  rw [scaleClient_comp, inner_scaleClient_right, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [broadcast_apply, real_inner_self_eq_norm_sq]

/-- Operator-norm form of `proxAugLagZ` matching `\eqref{fedadmm_z}`:
`L_{\alpha,\beta}(u, \lambda, z) + \frac{\delta}{2} \|B(z - z^k)\|_{I_\alpha I_\beta}^2`. -/
theorem proxAugLagZ_eq_broadcast {m n : ℕ} (α β : Fin m → ℝ) (δ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ClientVec m n) (z_k z : EuclideanSpace ℝ (Fin n)) :
    proxAugLagZ α β δ f u lam z_k z =
      augLag α β f u lam z +
        (δ / 2) * ⟪broadcast m n (z - z_k),
          scaleClient m n α (scaleClient m n β (broadcast m n (z - z_k)))⟫_ℝ := by
  rw [proxAugLagZ_eq, inner_broadcast_scaleClient_broadcast, mul_assoc]

/-- Exact quadratic completion-of-squares identity in `z` for `proxAugLagZ α β δ f u lam z_k z`. -/
theorem proxAugLagZ_quad_identity {m n : ℕ} {α β : Fin m → ℝ} {δ : ℝ}
    (hsum : ∑ i : Fin m, α i * β i ≠ 0) (hδ : 1 + δ ≠ 0)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ClientVec m n) (z_k z : EuclideanSpace ℝ (Fin n)) :
    proxAugLagZ α β δ f u lam z_k z =
      proxAugLagZ α β δ f u lam z_k (memoryServerAgg α β δ u lam z_k) +
        ((1 + δ) * (∑ i : Fin m, α i * β i) / 2) *
          ‖z - memoryServerAgg α β δ u lam z_k‖ ^ 2 := by
  set S := ∑ i : Fin m, α i * β i
  set zhat := vanillaServerAgg α β u lam
  set zt := memoryServerAgg α β δ u lam z_k
  have hz1 : augLag α β f u lam z = augLag α β f u lam zhat + (S / 2) * ‖z - zhat‖ ^ 2 :=
    augLag_z_quad_identity hsum f u lam z
  have hz2 : augLag α β f u lam zt = augLag α β f u lam zhat + (S / 2) * ‖zt - zhat‖ ^ 2 :=
    augLag_z_quad_identity hsum f u lam zt
  have hsplit1 : ‖z - zhat‖ ^ 2 =
      ‖z - zt‖ ^ 2 + 2 * ⟪z - zt, zt - zhat⟫_ℝ + ‖zt - zhat‖ ^ 2 := by
    have hadd : z - zhat = (z - zt) + (zt - zhat) := by abel
    rw [hadd, norm_add_sq_real]
  have hsplit2 : ‖z - z_k‖ ^ 2 =
      ‖z - zt‖ ^ 2 + 2 * ⟪z - zt, zt - z_k⟫_ℝ + ‖zt - z_k‖ ^ 2 := by
    have hadd : z - z_k = (z - zt) + (zt - z_k) := by abel
    rw [hadd, norm_add_sq_real]
  have hzero : ⟪z - zt, zt - zhat⟫_ℝ + δ * ⟪z - zt, zt - z_k⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← inner_add_right,
      memoryServerAgg_sub_add_smul hδ u lam z_k, inner_zero_right]
  rw [proxAugLagZ_eq, proxAugLagZ_eq, hz1, hz2, hsplit1, hsplit2]
  calc augLag α β f u lam zhat +
          S / 2 * (‖z - zt‖ ^ 2 + 2 * ⟪z - zt, zt - zhat⟫_ℝ + ‖zt - zhat‖ ^ 2) +
          δ / 2 * S * (‖z - zt‖ ^ 2 + 2 * ⟪z - zt, zt - z_k⟫_ℝ + ‖zt - z_k‖ ^ 2)
      = augLag α β f u lam zhat + S / 2 * ‖zt - zhat‖ ^ 2 + δ / 2 * S * ‖zt - z_k‖ ^ 2 +
          (1 + δ) * S / 2 * ‖z - zt‖ ^ 2 +
          S * (⟪z - zt, zt - zhat⟫_ℝ + δ * ⟪z - zt, zt - z_k⟫_ℝ) := by ring
    _ = augLag α β f u lam zhat + S / 2 * ‖zt - zhat‖ ^ 2 + δ / 2 * S * ‖zt - z_k‖ ^ 2 +
          (1 + δ) * S / 2 * ‖z - zt‖ ^ 2 := by rw [hzero, mul_zero, add_zero]

/-- Closed-form equivalence `\eqref{fedadmm_in_z}` $\iff$ `\eqref{fedadmm_with_delta_z}`:
when `0 < \sum_{i=1}^m \alpha_i \beta_i` and `0 < 1 + \delta`, `z` globally minimizes
`proxAugLagZ α β δ f u lam z_k` iff `z = memoryServerAgg α β δ u lam z_k`. -/
theorem isMinOn_proxAugLagZ_iff {m n : ℕ} {α β : Fin m → ℝ} {δ : ℝ}
    (hsum : 0 < ∑ i : Fin m, α i * β i) (hδ : 0 < 1 + δ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (u lam : ClientVec m n) (z_k z : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (proxAugLagZ α β δ f u lam z_k) Set.univ z ↔
      z = memoryServerAgg α β δ u lam z_k := by
  constructor
  · intro hmin
    have hle := proxAugLagZ_quad_identity hsum.ne' hδ.ne' f u lam z_k z
    have hmin_z : proxAugLagZ α β δ f u lam z_k z ≤
        proxAugLagZ α β δ f u lam z_k (memoryServerAgg α β δ u lam z_k) :=
      hmin (mem_univ (memoryServerAgg α β δ u lam z_k))
    have hsq_nonpos :
        ((1 + δ) * (∑ i : Fin m, α i * β i) / 2) *
          ‖z - memoryServerAgg α β δ u lam z_k‖ ^ 2 ≤ 0 := by linarith
    have hnorm0 : ‖z - memoryServerAgg α β δ u lam z_k‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos (by positivity))
        (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl
    intro z' _
    change proxAugLagZ α β δ f u lam z_k (memoryServerAgg α β δ u lam z_k) ≤
      proxAugLagZ α β δ f u lam z_k z'
    have hle := proxAugLagZ_quad_identity hsum.ne' hδ.ne' f u lam z_k z'
    have hnn :
        0 ≤ ((1 + δ) * (∑ i : Fin m, α i * β i) / 2) *
          ‖z' - memoryServerAgg α β δ u lam z_k‖ ^ 2 := by positivity
    linarith

/-- Exact first-order optimality vector identity (`\eqref{opt_3}`) for `memoryServerAgg`:
`B^\top I_\alpha \lambda^{k+1} - B^\top I_\alpha I_\beta (u^{k+1} - B z^{k+1}) +
\delta B^\top I_\alpha I_\beta B (z^{k+1} - z^k) = 0`. -/
theorem memoryServerAgg_vi_eq_zero {m n : ℕ} {α β : Fin m → ℝ} {δ : ℝ}
    (hsum : ∑ i : Fin m, α i * β i ≠ 0) (hδ : 1 + δ ≠ 0)
    (u_next lam_next : ClientVec m n) (z_k : EuclideanSpace ℝ (Fin n)) :
    let z_next := memoryServerAgg α β δ u_next lam_next z_k
    broadcastAdjoint m n (scaleClient m n α lam_next) -
      broadcastAdjoint m n (scaleClient m n α
        (scaleClient m n β (u_next - broadcast m n z_next))) +
      δ • broadcastAdjoint m n (scaleClient m n α
        (scaleClient m n β (broadcast m n (z_next - z_k)))) = 0 := by
  intro z_next
  set S := ∑ i : Fin m, α i * β i
  set zhat := vanillaServerAgg α β u_next lam_next
  have h1 : broadcastAdjoint m n (scaleClient m n α lam_next) -
      broadcastAdjoint m n (scaleClient m n α
        (scaleClient m n β (u_next - broadcast m n z_next))) =
      S • (z_next - zhat) := by
    simp only [broadcastAdjoint_apply, scaleClient_apply, PiLp.sub_apply, broadcast_apply]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin m,
        α i • lam_next i - α i • (β i • (u_next i - z_next)) =
          (α i * β i) • z_next - α i • (β i • u_next i - lam_next i) := fun i ↦ by
      simp only [smul_sub, smul_smul]
      abel
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have hzhat_sum : ∑ i : Fin m, α i • (β i • u_next i - lam_next i) = S • zhat := by
      dsimp only [zhat]
      rw [vanillaServerAgg_eq, smul_smul, mul_inv_cancel₀ hsum, one_smul]
    rw [hzhat_sum, ← smul_sub]
  have h2 : broadcastAdjoint m n (scaleClient m n α
      (scaleClient m n β (broadcast m n (z_next - z_k)))) = S • (z_next - z_k) := by
    simp only [broadcastAdjoint_apply, scaleClient_apply, broadcast_apply, smul_smul,
      ← Finset.sum_smul]
    rfl
  rw [h1, h2, smul_comm δ S (z_next - z_k), ← smul_add,
    memoryServerAgg_sub_add_smul hδ u_next lam_next z_k, smul_zero]

/-- Variational inequality form (`\eqref{opt_3}`) of `memoryServerAgg_vi_eq_zero` for all
`z : EuclideanSpace ℝ (Fin n)`. -/
theorem memoryServerAgg_vi {m n : ℕ} {α β : Fin m → ℝ} {δ : ℝ}
    (hsum : ∑ i : Fin m, α i * β i ≠ 0) (hδ : 1 + δ ≠ 0)
    (u_next lam_next : ClientVec m n) (z_k z : EuclideanSpace ℝ (Fin n)) :
    let z_next := memoryServerAgg α β δ u_next lam_next z_k
    0 ≤ ⟪z - z_next,
      broadcastAdjoint m n (scaleClient m n α lam_next) -
        broadcastAdjoint m n (scaleClient m n α
          (scaleClient m n β (u_next - broadcast m n z_next))) +
        δ • broadcastAdjoint m n (scaleClient m n α
          (scaleClient m n β (broadcast m n (z_next - z_k))))⟫_ℝ := by
  intro z_next
  rw [memoryServerAgg_vi_eq_zero hsum hδ u_next lam_next z_k, inner_zero_right]

/-! ### Section 3.2: Inexactness Criterion and `FedADMM-In` -/

/-- Local subproblem optimality residual `e_i^k(u_i) = \nabla f_i(u_i) - \lambda_i^k +
\beta_i (u_i - z^k)` (`\eqref{error_i_k}`). -/
def localResidual {n : ℕ}
    (g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β_i : ℝ)
    (lam_i z u_i : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  g_i u_i - lam_i + β_i • (u_i - z)

/-- Definitional formula for `localResidual`. -/
theorem localResidual_def {n : ℕ}
    (g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β_i : ℝ)
    (lam_i z u_i : EuclideanSpace ℝ (Fin n)) :
    localResidual g_i β_i lam_i z u_i = g_i u_i - lam_i + β_i • (u_i - z) := rfl

/-- Evaluation lemma for `localResidual`. -/
@[simp, grind =]
theorem localResidual_eq {n : ℕ}
    (g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β_i : ℝ)
    (lam_i z u_i : EuclideanSpace ℝ (Fin n)) :
    localResidual g_i β_i lam_i z u_i = g_i u_i - lam_i + β_i • (u_i - z) := rfl

/-- Identification `e_i^k(u_i) = \nabla_{u_i} L_{\beta_i}(u_i, \lambda_i^k, z^k)`
(`\eqref{opt_1}`). -/
theorem localResidual_eq_clientAugLagGrad {n : ℕ}
    (g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (β_i : ℝ)
    (lam_i z u_i : EuclideanSpace ℝ (Fin n)) :
    localResidual g_i β_i lam_i z u_i = clientAugLagGrad g_i β_i u_i lam_i z := rfl

/-- Concatenated client residual vector `e^k(u) = (e_1^k(u_1), \dots, e_m^k(u_m))^\top \in
\mathbb{R}^{mn}` (`\eqref{notations}`). -/
def localResidualVec {m n : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (β : Fin m → ℝ) (lam : ClientVec m n) (z : EuclideanSpace ℝ (Fin n))
    (u : ClientVec m n) : ClientVec m n :=
  WithLp.toLp 2 fun i ↦ localResidual (g i) (β i) (lam i) z (u i)

/-- Definitional formula for `localResidualVec`. -/
theorem localResidualVec_def {m n : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (β : Fin m → ℝ) (lam : ClientVec m n) (z : EuclideanSpace ℝ (Fin n))
    (u : ClientVec m n) :
    localResidualVec g β lam z u =
      WithLp.toLp 2 fun i ↦ localResidual (g i) (β i) (lam i) z (u i) := rfl

/-- Coordinate evaluation for `localResidualVec`. -/
@[simp, grind =]
theorem localResidualVec_apply {m n : ℕ}
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (β : Fin m → ℝ) (lam : ClientVec m n) (z : EuclideanSpace ℝ (Fin n))
    (u : ClientVec m n) (i : Fin m) :
    localResidualVec g β lam z u i = localResidual (g i) (β i) (lam i) z (u i) := rfl

/-- Equivalence between `\eqref{sigma}` and `\eqref{sigma_equi}`:
`\frac{\sqrt{2 c_i}}{\sqrt{2 c_i} + \sqrt{\beta_i}} =
\frac{\sqrt{2}}{\sqrt{2} + \sqrt{\beta_i / c_i}}` for `0 < c_i` and `0 ≤ \beta_i`. -/
theorem sigmaBound_eq_div {c_i β_i : ℝ} (hc : 0 < c_i) (hβ : 0 ≤ β_i) :
    Real.sqrt (2 * c_i) / (Real.sqrt (2 * c_i) + Real.sqrt β_i) =
      Real.sqrt 2 / (Real.sqrt 2 + Real.sqrt (β_i / c_i)) := by
  have hsc_pos : 0 < Real.sqrt c_i := Real.sqrt_pos.mpr hc
  have h1 : Real.sqrt (2 * c_i) = Real.sqrt 2 * Real.sqrt c_i :=
    Real.sqrt_mul zero_le_two c_i
  have h2 : Real.sqrt β_i = Real.sqrt (β_i / c_i) * Real.sqrt c_i := by
    rw [← Real.sqrt_mul (div_nonneg hβ hc.le), div_mul_cancel₀ _ hc.ne']
  rw [h1, h2, ← add_mul, mul_div_mul_right _ _ hsc_pos.ne']

/-- Equivalence of strict inexactness upper bounds `\eqref{sigma}` and `\eqref{sigma_equi}`. -/
theorem sigmaBound_iff_div {σ_i c_i β_i : ℝ} (hc : 0 < c_i) (hβ : 0 ≤ β_i) :
    σ_i < Real.sqrt (2 * c_i) / (Real.sqrt (2 * c_i) + Real.sqrt β_i) ↔
      σ_i < Real.sqrt 2 / (Real.sqrt 2 + Real.sqrt (β_i / c_i)) := by
  rw [sigmaBound_eq_div hc hβ]

/-- Strict upper bound `\frac{\sqrt{2 c_i}}{\sqrt{2 c_i} + \sqrt{\beta_i}} < 1` in `\eqref{sigma}`
when `0 < c_i` and `0 < \beta_i`. -/
theorem sigmaBound_lt_one {c_i β_i : ℝ} (hc : 0 < c_i) (hβ : 0 < β_i) :
    Real.sqrt (2 * c_i) / (Real.sqrt (2 * c_i) + Real.sqrt β_i) < 1 := by
  have hnum : 0 < Real.sqrt (2 * c_i) := Real.sqrt_pos.mpr (by positivity)
  have hsb : 0 < Real.sqrt β_i := Real.sqrt_pos.mpr hβ
  exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ hsb)

/-- Iterative trajectory predicate for `FedADMM-In` (`\eqref{fedadmm_in}`) under the inexactness
criterion `\eqref{inexact}`. -/
def IsFedADMMInSeq {m n : ℕ} (α β σ : Fin m → ℝ) (δ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u lam : ℕ → ClientVec m n) (z : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ k : ℕ,
    (∀ i : Fin m,
      ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖ ≤
        σ i * ‖localResidual (g i) (β i) (lam k i) (z k) (u k i)‖) ∧
    (∀ i : Fin m, lam (k + 1) i = lam k i - β i • (u (k + 1) i - z k)) ∧
    z (k + 1) = memoryServerAgg α β δ (u (k + 1)) (lam (k + 1)) (z k)

/-- Characterization of `IsFedADMMInSeq`. -/
@[simp, grind =]
theorem isFedADMMInSeq_iff {m n : ℕ} (α β σ : Fin m → ℝ) (δ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u lam : ℕ → ClientVec m n) (z : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsFedADMMInSeq α β σ δ g u lam z ↔
      ∀ k : ℕ,
        (∀ i : Fin m,
          ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖ ≤
            σ i * ‖localResidual (g i) (β i) (lam k i) (z k) (u k i)‖) ∧
        (∀ i : Fin m, lam (k + 1) i = lam k i - β i • (u (k + 1) i - z k)) ∧
        z (k + 1) = memoryServerAgg α β δ (u (k + 1)) (lam (k + 1)) (z k) := Iff.rfl

/-- Equivalence between `IsFedADMMInSeq` and the variational `arg min` formulation
`\eqref{fedadmm_in_z}` of `FedADMM-In`. -/
theorem isFedADMMInSeq_iff_argMin {m n : ℕ} {α β σ : Fin m → ℝ} {δ : ℝ}
    (hsum : 0 < ∑ i : Fin m, α i * β i) (hδ : 0 < 1 + δ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u lam : ℕ → ClientVec m n) (z : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsFedADMMInSeq α β σ δ g u lam z ↔
      ∀ k : ℕ,
        (∀ i : Fin m,
          ‖localResidual (g i) (β i) (lam k i) (z k) (u (k + 1) i)‖ ≤
            σ i * ‖localResidual (g i) (β i) (lam k i) (z k) (u k i)‖) ∧
        (∀ i : Fin m, lam (k + 1) i = lam k i - β i • (u (k + 1) i - z k)) ∧
        IsMinOn (proxAugLagZ α β δ f (u (k + 1)) (lam (k + 1)) (z k)) Set.univ
          (z (k + 1)) := by
  simp only [isFedADMMInSeq_iff, isMinOn_proxAugLagZ_iff hsum hδ]

private lemma exists_gradSteps_le_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E → ℝ} {G : E → E} {m M η ε : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hη_pos : 0 < η) (hη_le : η ≤ 2 / (m + M)) (hε : 0 < ε)
    (hg : ∀ x : E, HasGradientAt F (G x) x)
    (hconv : StrongConvexOn Set.univ m F) (hsmooth : TauCeti.HasLipschitzGrad M F G)
    (u_init : E) :
    ∃ k : ℕ, ‖G ((fun u ↦ u - η • G u)^[k] u_init)‖ ≤ ε := by
  obtain ⟨u_star, hu_star, _⟩ := existsUnique_isMinOn_of_strongConvexOn hm hconv
  have hgrad0 : G u_star = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn (hconv.convexOn (Pi.le_def.mpr fun _ ↦ by positivity))
      hg u_star).mp hu_star
  let step : E → E := fun u ↦ u - η • G u
  have hfix : step u_star = u_star := by
    dsimp only [step]
    rw [hgrad0, smul_zero, sub_zero]
  set q : ℝ := 1 - m * η
  have hq_nonneg : 0 ≤ q := by
    have hmM : m ≤ M := hconv.le_of_hasLipschitzGrad hsmooth
    have hsum_pos : 0 < m + M := add_pos hm hM
    have hmul : η * (m + M) ≤ 2 := (le_div_iff₀ hsum_pos).1 hη_le
    dsimp only [q]
    nlinarith
  have hq_lt_one : q < 1 := by
    dsimp only [q]
    nlinarith
  have hstep_dist : ∀ k : ℕ, ‖step^[k] u_init - u_star‖ ≤ q ^ k * ‖u_init - u_star‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hstep1 : ‖step (step^[k] u_init) - u_star‖ ≤ q * ‖step^[k] u_init - u_star‖ := by
        simpa [step, q, hfix] using
          TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
            hm hM hconv hsmooth hη_pos.le hη_le (step^[k] u_init) u_star
      calc ‖step (step^[k] u_init) - u_star‖
          ≤ q * ‖step^[k] u_init - u_star‖ := hstep1
        _ ≤ q * (q ^ k * ‖u_init - u_star‖) := mul_le_mul_of_nonneg_left ih hq_nonneg
        _ = q ^ (k + 1) * ‖u_init - u_star‖ := by ring
  have hlim : Tendsto (fun k : ℕ ↦ M * (q ^ k * ‖u_init - u_star‖)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
    simpa using (tendsto_const_nhds.mul (hpow.mul tendsto_const_nhds))
  obtain ⟨k, hk⟩ := (hlim.eventually (eventually_le_nhds hε)).exists
  refine ⟨k, ?_⟩
  have hres_le : ‖G (step^[k] u_init)‖ ≤ M * ‖step^[k] u_init - u_star‖ := by
    have hsub := hsmooth.lipschitz (step^[k] u_init) u_star
    simpa [hgrad0] using hsub
  exact hres_le.trans ((mul_le_mul_of_nonneg_left (hstep_dist k) hM.le).trans hk)

/-- Constructive finite-step termination of local gradient descent on
`L_{\beta_i}(\cdot, \lambda_i, z)` (`\eqref{fedadmm_vanilla_u_FGD}`): for any positive tolerance
`ε > 0`, initial point `u_init`, strong convexity modulus `c_i > 0`, Lipschitz smoothness
constant `s_i ≥ 0`, penalty `β_i > 0`, and learning rate `0 < η_i ≤ 2 / (c_i + s_i + 2 * β_i)`,
there exists `E : ℕ` such that `E` steps of `localGradStep` reach residual norm `≤ ε`. -/
theorem exists_localGradSteps_le {n : ℕ} {f_i : EuclideanSpace ℝ (Fin n) → ℝ}
    {g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c_i s_i β_i η_i ε : ℝ}
    (hc : 0 < c_i) (hβ : 0 < β_i) (hη_pos : 0 < η_i)
    (hη_le : η_i ≤ 2 / ((c_i + β_i) + (s_i + β_i))) (hε : 0 < ε)
    (hsmooth : TauCeti.HasLipschitzGrad s_i f_i g_i)
    (hconv : StrongConvexOn Set.univ c_i f_i)
    (lam_i z u_init : EuclideanSpace ℝ (Fin n)) :
    ∃ E : ℕ,
      ‖localResidual g_i β_i lam_i z ((localGradStep g_i β_i η_i lam_i z)^[E] u_init)‖ ≤ ε := by
  by_cases hn : n = 0
  · subst hn
    have hg : ∀ x, HasGradientAt f_i (g_i x) x := fun x ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hsmooth.hasFDerivAt x)
    have hcb : 0 < c_i + β_i := by positivity
    obtain ⟨u_star, hu_star, _⟩ :=
      existsUnique_isMinOn_clientAugLag hg hconv hcb lam_i z
    have hres0 : localResidual g_i β_i lam_i z u_star = 0 :=
      (isMinOn_clientAugLag_iff hg hconv hcb.le u_star lam_i z).mp hu_star
    have hu_eq : u_init = u_star := Subsingleton.elim u_init u_star
    refine ⟨0, ?_⟩
    simp only [Function.iterate_zero, id_eq, hu_eq, hres0, norm_zero]
    exact hε.le
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      ⟨⟨EuclideanSpace.single ⟨0, hn_pos⟩ 1, 0, fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn_pos⟩) h
        simp at h0⟩⟩
    have hg : ∀ x, HasGradientAt f_i (g_i x) x := fun x ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hsmooth.hasFDerivAt x)
    exact exists_gradSteps_le_hilbert (by positivity : 0 < c_i + β_i)
      (add_pos_of_nonneg_of_pos hsmooth.nonneg hβ) hη_pos hη_le hε
      (fun v ↦ hasGradientAt_clientAugLag (hg v))
      (strongConvexOn_clientAugLag (β_i := β_i) hg hconv lam_i z)
      (hasLipschitzGrad_clientAugLag hsmooth hβ.le lam_i z) u_init

/-- Constructive local inexact update on client `i` satisfying `\eqref{inexact}`: starting from
`z`, if `‖e_i^k(u_i^k)‖ = 0` it keeps `u_i^k` (`0` residual), and otherwise selects the minimal
number `E` of `localGradStep` iterations achieving `‖e_i^k(u_hat)‖ ≤ σ_i ‖e_i^k(u_i^k)‖`. -/
noncomputable def inexactClientUpdate {n : ℕ}
    (g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (β_i σ_i η_i : ℝ) (lam_i z u_k : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if h : ∃ E : ℕ,
      ‖localResidual g_i β_i lam_i z ((localGradStep g_i β_i η_i lam_i z)^[E] z)‖ ≤
        σ_i * ‖localResidual g_i β_i lam_i z u_k‖
    then (localGradStep g_i β_i η_i lam_i z)^[Nat.find h] z
    else u_k

/-- Residual contraction guarantee for `inexactClientUpdate`: under strong convexity,
Lipschitz gradient, `0 < σ_i`, and `0 < η_i ≤ 2 / (c_i + s_i + 2 * β_i)`,
`‖e_i^k(u_{k+1})‖ ≤ σ_i ‖e_i^k(u_k)‖` holds unconditionally (both when `e_i^k(u_k) ≠ 0`,
where the cold-start `z` loop in `\label{alg_FedADMM_in}` terminates at `Nat.find`, and when
`e_i^k(u_k) = 0`, where `u_k` already has zero residual). -/
theorem norm_localResidual_inexactClientUpdate_le {n : ℕ}
    {f_i : EuclideanSpace ℝ (Fin n) → ℝ}
    {g_i : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c_i s_i β_i σ_i η_i : ℝ} (hc : 0 < c_i) (hβ : 0 < β_i) (hσ : 0 < σ_i)
    (hη_pos : 0 < η_i) (hη_le : η_i ≤ 2 / ((c_i + β_i) + (s_i + β_i)))
    (hsmooth : TauCeti.HasLipschitzGrad s_i f_i g_i)
    (hconv : StrongConvexOn Set.univ c_i f_i)
    (lam_i z u_k : EuclideanSpace ℝ (Fin n)) :
    ‖localResidual g_i β_i lam_i z (inexactClientUpdate g_i β_i σ_i η_i lam_i z u_k)‖ ≤
      σ_i * ‖localResidual g_i β_i lam_i z u_k‖ := by
  classical
  dsimp only [inexactClientUpdate]
  split_ifs with hex
  · exact Nat.find_spec hex
  · by_cases hzero : ‖localResidual g_i β_i lam_i z u_k‖ = 0
    · rw [hzero, mul_zero]
    · have hpos : 0 < σ_i * ‖localResidual g_i β_i lam_i z u_k‖ :=
        mul_pos hσ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))
      exact absurd (exists_localGradSteps_le hc hβ hη_pos hη_le hpos hsmooth hconv lam_i z z) hex

/-- One communication round of `FedADMM-In` with partial client participation
`M_k \subseteq [m]`. -/
noncomputable def fedADMMInAlgoStep {m n : ℕ} (α β σ η : Fin m → ℝ) (δ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M_k : Finset (Fin m)) (u_k lam_k : ClientVec m n) (z_k : EuclideanSpace ℝ (Fin n)) :
    ClientVec m n × ClientVec m n × EuclideanSpace ℝ (Fin n) :=
  let u_next : ClientVec m n := WithLp.toLp 2 fun i ↦
    if i ∈ M_k then inexactClientUpdate (g i) (β i) (σ i) (η i) (lam_k i) z_k (u_k i)
    else u_k i
  let lam_next : ClientVec m n := WithLp.toLp 2 fun i ↦
    if i ∈ M_k then lam_k i - β i • (u_next i - z_k) else lam_k i
  let z_next : EuclideanSpace ℝ (Fin n) := memoryServerAgg α β δ u_next lam_next z_k
  (u_next, lam_next, z_next)

/-- Definitional formula for `fedADMMInAlgoStep`. -/
theorem fedADMMInAlgoStep_def {m n : ℕ} (α β σ η : Fin m → ℝ) (δ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M_k : Finset (Fin m)) (u_k lam_k : ClientVec m n) (z_k : EuclideanSpace ℝ (Fin n)) :
    fedADMMInAlgoStep α β σ η δ g M_k u_k lam_k z_k =
      let u_next : ClientVec m n := WithLp.toLp 2 fun i ↦
        if i ∈ M_k then inexactClientUpdate (g i) (β i) (σ i) (η i) (lam_k i) z_k (u_k i)
        else u_k i
      let lam_next : ClientVec m n := WithLp.toLp 2 fun i ↦
        if i ∈ M_k then lam_k i - β i • (u_next i - z_k) else lam_k i
      (u_next, lam_next, memoryServerAgg α β δ u_next lam_next z_k) := rfl

/-- Constructive existence of an infinite `FedADMM-In` trajectory (`\eqref{fedadmm_in}`) starting
from any initial state `(u⁰, \lambda⁰, z⁰)` under positive weights `\alpha_i > 0`
(`\sum_{i=1}^m \alpha_i = 1`), `\beta_i > 0`, `\delta > 0`, `\sigma_i > 0`, strong convexity,
Lipschitz smoothness, and admissible local step sizes, also satisfying the variational
`arg min` characterization for the global iterate `z (k + 1)`. -/
theorem exists_fedADMMInSeq {m n : ℕ} {α β σ c s η : Fin m → ℝ} {δ : ℝ}
    (hα : ∀ i : Fin m, 0 < α i) (hα_sum : ∑ i : Fin m, α i = 1)
    (hc : ∀ i : Fin m, 0 < c i) (hβ : ∀ i : Fin m, 0 < β i) (hδ : 0 < δ)
    (hσ : ∀ i : Fin m, 0 < σ i) (hη_pos : ∀ i : Fin m, 0 < η i)
    (hη_le : ∀ i : Fin m, η i ≤ 2 / ((c i + β i) + (s i + β i)))
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsmooth : ∀ i : Fin m, TauCeti.HasLipschitzGrad (s i) (f i) (g i))
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ (c i) (f i))
    (u₀ lam₀ : ClientVec m n) (z₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ (u lam : ℕ → ClientVec m n) (z : ℕ → EuclideanSpace ℝ (Fin n)),
      u 0 = u₀ ∧ lam 0 = lam₀ ∧ z 0 = z₀ ∧
        IsFedADMMInSeq α β σ δ g u lam z ∧
        (∀ k : ℕ, IsMinOn (proxAugLagZ α β δ f (u (k + 1)) (lam (k + 1)) (z k)) Set.univ
          (z (k + 1))) := by
  have hne : Nonempty (Fin m) := by
    by_cases hm : m = 0
    · subst hm; simp at hα_sum
    · exact ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  have hden_pos : 0 < ∑ i : Fin m, α i * β i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hα i) (hβ i)) Finset.univ_nonempty
  have h1δ_pos : 0 < 1 + δ := by linarith
  let step : ClientVec m n × ClientVec m n × EuclideanSpace ℝ (Fin n) →
      ClientVec m n × ClientVec m n × EuclideanSpace ℝ (Fin n) :=
    fun st ↦ fedADMMInAlgoStep α β σ η δ g Finset.univ st.1 st.2.1 st.2.2
  let seq : ℕ → ClientVec m n × ClientVec m n × EuclideanSpace ℝ (Fin n) :=
    fun k ↦ step^[k] (u₀, lam₀, z₀)
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2, rfl, rfl, rfl,
    ?_, ?_⟩
  · intro k
    have hseq_succ : seq (k + 1) = step (seq k) :=
      Function.iterate_succ_apply' step k (u₀, lam₀, z₀)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · have hui : (seq (k + 1)).1 i =
          inexactClientUpdate (g i) (β i) (σ i) (η i) ((seq k).2.1 i)
            (seq k).2.2 ((seq k).1 i) := by
        rw [hseq_succ]
        simp [step, fedADMMInAlgoStep_def]
      rw [hui]
      exact norm_localResidual_inexactClientUpdate_le (hc i) (hβ i) (hσ i) (hη_pos i) (hη_le i)
        (hsmooth i) (hconv i) ((seq k).2.1 i) (seq k).2.2 ((seq k).1 i)
    · dsimp only
      rw [hseq_succ]
      simp [step, fedADMMInAlgoStep_def]
    · dsimp only
      rw [hseq_succ]
      simp [step, fedADMMInAlgoStep_def]
  · intro k
    have hseq_succ : seq (k + 1) = step (seq k) :=
      Function.iterate_succ_apply' step k (u₀, lam₀, z₀)
    have hz : (seq (k + 1)).2.2 =
        memoryServerAgg α β δ (seq (k + 1)).1 (seq (k + 1)).2.1 (seq k).2.2 := by
      rw [hseq_succ]
      simp [step, fedADMMInAlgoStep_def]
    exact (isMinOn_proxAugLagZ_iff hden_pos h1δ_pos f (seq (k + 1)).1 (seq (k + 1)).2.1
      (seq k).2.2 (seq (k + 1)).2.2).mpr hz

/-! ### Section 3.3: Self-Adaptive Penalty Parameter `β_i^k` and `FedADMM-InSa` -/

/-- Client primal residual `p_i^k = \|u_i^{k+1} - u_i^k\|` (`\eqref{pri_residual}`). -/
def primalResidual {n : ℕ} (u_next u_k : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖u_next - u_k‖

/-- Definitional formula for `primalResidual`. -/
theorem primalResidual_def {n : ℕ} (u_next u_k : EuclideanSpace ℝ (Fin n)) :
    primalResidual u_next u_k = ‖u_next - u_k‖ := rfl

/-- Evaluation lemma for `primalResidual`. -/
@[simp, grind =]
theorem primalResidual_eq {n : ℕ} (u_next u_k : EuclideanSpace ℝ (Fin n)) :
    primalResidual u_next u_k = ‖u_next - u_k‖ := rfl

/-- Client dual residual `d_i^k = \|u_i^{k+1} - z^k\|` (`\eqref{dua_residual}`). -/
def dualResidual {n : ℕ} (u_next z_k : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖u_next - z_k‖

/-- Definitional formula for `dualResidual`. -/
theorem dualResidual_def {n : ℕ} (u_next z_k : EuclideanSpace ℝ (Fin n)) :
    dualResidual u_next z_k = ‖u_next - z_k‖ := rfl

/-- Evaluation lemma for `dualResidual`. -/
@[simp, grind =]
theorem dualResidual_eq {n : ℕ} (u_next z_k : EuclideanSpace ℝ (Fin n)) :
    dualResidual u_next z_k = ‖u_next - z_k‖ := rfl

/-- Self-adaptive penalty parameter update rule (`\eqref{self_adp_beta_rule}`):
`\beta_i^{k+1} = \beta_i^k \tau` if `d_i^k > \mu p_i^k`, `\beta_i^k / \tau` if `p_i^k > \mu d_i^k`,
and `\beta_i^k` otherwise. -/
def adaptiveBetaUpdate (β_k μ τ p_k d_k : ℝ) : ℝ :=
  if d_k > μ * p_k then β_k * τ
  else if p_k > μ * d_k then β_k / τ
  else β_k

/-- Definitional formula for `adaptiveBetaUpdate`. -/
theorem adaptiveBetaUpdate_def (β_k μ τ p_k d_k : ℝ) :
    adaptiveBetaUpdate β_k μ τ p_k d_k =
      if d_k > μ * p_k then β_k * τ
      else if p_k > μ * d_k then β_k / τ
      else β_k := rfl

/-- Evaluation lemma for `adaptiveBetaUpdate`. -/
@[simp, grind =]
theorem adaptiveBetaUpdate_eq (β_k μ τ p_k d_k : ℝ) :
    adaptiveBetaUpdate β_k μ τ p_k d_k =
      if d_k > μ * p_k then β_k * τ
      else if p_k > μ * d_k then β_k / τ
      else β_k := rfl

/-- Positivity preservation of `adaptiveBetaUpdate` for `0 < β_k` and `0 < τ`. -/
theorem adaptiveBetaUpdate_pos {β_k μ τ p_k d_k : ℝ} (hβ : 0 < β_k) (hτ : 0 < τ) :
    0 < adaptiveBetaUpdate β_k μ τ p_k d_k := by
  dsimp only [adaptiveBetaUpdate]
  split_ifs <;> positivity

/-- Multiplicative envelope `β_k / τ ≤ adaptiveBetaUpdate β_k μ τ p_k d_k ≤ β_k * τ` when
`0 ≤ β_k` and `1 ≤ τ`. -/
theorem adaptiveBetaUpdate_bounds {β_k μ τ p_k d_k : ℝ} (hβ : 0 ≤ β_k) (hτ : 1 ≤ τ) :
    β_k / τ ≤ adaptiveBetaUpdate β_k μ τ p_k d_k ∧
      adaptiveBetaUpdate β_k μ τ p_k d_k ≤ β_k * τ := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have hdiv_le : β_k / τ ≤ β_k := div_le_self hβ hτ
  have hle_mul : β_k ≤ β_k * τ := le_mul_of_one_le_right hβ hτ
  dsimp only [adaptiveBetaUpdate]
  split_ifs
  · exact ⟨hdiv_le.trans hle_mul, le_rfl⟩
  · exact ⟨le_rfl, hdiv_le.trans hle_mul⟩
  · exact ⟨hdiv_le, hle_mul⟩

/-- Iterative trajectory predicate for `FedADMM-InSa` (`\eqref{fedadmm_insa}`,
`\eqref{self_adp_beta_rule}`, `\eqref{inexact_adp}`, `\eqref{sigma_adp}`). -/
def IsFedADMMInSaSeq {m n : ℕ} (α c : Fin m → ℝ) (δ μ τ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u lam : ℕ → ClientVec m n) (z : ℕ → EuclideanSpace ℝ (Fin n))
    (beta sigma : ℕ → Fin m → ℝ) : Prop :=
  ∀ k : ℕ,
    (∀ i : Fin m,
      0 < beta k i ∧
      0 < sigma k i ∧
      sigma k i < Real.sqrt 2 / (Real.sqrt 2 + Real.sqrt (beta k i / c i)) ∧
      ‖localResidual (g i) (beta k i) (lam k i) (z k) (u (k + 1) i)‖ ≤
        sigma k i * ‖localResidual (g i) (beta k i) (lam k i) (z k) (u k i)‖) ∧
    (∀ i : Fin m, lam (k + 1) i = lam k i - beta k i • (u (k + 1) i - z k)) ∧
    z (k + 1) = memoryServerAgg α (beta k) δ (u (k + 1)) (lam (k + 1)) (z k) ∧
    (∀ i : Fin m,
      beta (k + 1) i = adaptiveBetaUpdate (beta k i) μ τ
        (primalResidual (u (k + 1) i) (u k i))
        (dualResidual (u (k + 1) i) (z k)))

/-- Characterization of `IsFedADMMInSaSeq`. -/
@[simp, grind =]
theorem isFedADMMInSaSeq_iff {m n : ℕ} (α c : Fin m → ℝ) (δ μ τ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u lam : ℕ → ClientVec m n) (z : ℕ → EuclideanSpace ℝ (Fin n))
    (beta sigma : ℕ → Fin m → ℝ) :
    IsFedADMMInSaSeq α c δ μ τ g u lam z beta sigma ↔
      ∀ k : ℕ,
        (∀ i : Fin m,
          0 < beta k i ∧
          0 < sigma k i ∧
          sigma k i < Real.sqrt 2 / (Real.sqrt 2 + Real.sqrt (beta k i / c i)) ∧
          ‖localResidual (g i) (beta k i) (lam k i) (z k) (u (k + 1) i)‖ ≤
            sigma k i * ‖localResidual (g i) (beta k i) (lam k i) (z k) (u k i)‖) ∧
        (∀ i : Fin m, lam (k + 1) i = lam k i - beta k i • (u (k + 1) i - z k)) ∧
        z (k + 1) = memoryServerAgg α (beta k) δ (u (k + 1)) (lam (k + 1)) (z k) ∧
        (∀ i : Fin m,
          beta (k + 1) i = adaptiveBetaUpdate (beta k i) μ τ
            (primalResidual (u (k + 1) i) (u k i))
            (dualResidual (u (k + 1) i) (z k))) := Iff.rfl

/-- One communication round of `FedADMM-InSa` with partial client participation `M_k \subseteq [m]`,
round-`k` adaptive penalty `beta_k`, and strictly interior adaptive inexactness factor
`\sigma_i^{k+1} = \frac{1}{2}\frac{\sqrt{2}}{\sqrt{2} + \sqrt{\beta_i^{k+1} / c_i}}`. -/
noncomputable def fedADMMInSaAlgoStep {m n : ℕ} (α c η : Fin m → ℝ) (δ μ τ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M_k : Finset (Fin m)) (u_k lam_k : ClientVec m n) (z_k : EuclideanSpace ℝ (Fin n))
    (beta_k sigma_k : Fin m → ℝ) :
    ClientVec m n × ClientVec m n × EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) × (Fin m → ℝ) :=
  let u_next : ClientVec m n := WithLp.toLp 2 fun i ↦
    if i ∈ M_k then inexactClientUpdate (g i) (beta_k i) (sigma_k i) (η i) (lam_k i) z_k (u_k i)
    else u_k i
  let lam_next : ClientVec m n := WithLp.toLp 2 fun i ↦
    if i ∈ M_k then lam_k i - beta_k i • (u_next i - z_k) else lam_k i
  let beta_next : Fin m → ℝ := fun i ↦
    if i ∈ M_k then
      adaptiveBetaUpdate (beta_k i) μ τ
        (primalResidual (u_next i) (u_k i)) (dualResidual (u_next i) z_k)
    else beta_k i
  let sigma_next : Fin m → ℝ := fun i ↦
    if i ∈ M_k then
      Real.sqrt 2 / (2 * (Real.sqrt 2 + Real.sqrt (beta_next i / c i)))
    else sigma_k i
  let z_next : EuclideanSpace ℝ (Fin n) := memoryServerAgg α beta_k δ u_next lam_next z_k
  (u_next, lam_next, z_next, beta_next, sigma_next)

/-- Definitional formula for `fedADMMInSaAlgoStep`. -/
theorem fedADMMInSaAlgoStep_def {m n : ℕ} (α c η : Fin m → ℝ) (δ μ τ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M_k : Finset (Fin m)) (u_k lam_k : ClientVec m n) (z_k : EuclideanSpace ℝ (Fin n))
    (beta_k sigma_k : Fin m → ℝ) :
    fedADMMInSaAlgoStep α c η δ μ τ g M_k u_k lam_k z_k beta_k sigma_k =
      let u_next : ClientVec m n := WithLp.toLp 2 fun i ↦
        if i ∈ M_k then
          inexactClientUpdate (g i) (beta_k i) (sigma_k i) (η i) (lam_k i) z_k (u_k i)
        else u_k i
      let lam_next : ClientVec m n := WithLp.toLp 2 fun i ↦
        if i ∈ M_k then lam_k i - beta_k i • (u_next i - z_k) else lam_k i
      let beta_next : Fin m → ℝ := fun i ↦
        if i ∈ M_k then
          adaptiveBetaUpdate (beta_k i) μ τ
            (primalResidual (u_next i) (u_k i)) (dualResidual (u_next i) z_k)
        else beta_k i
      let sigma_next : Fin m → ℝ := fun i ↦
        if i ∈ M_k then
          Real.sqrt 2 / (2 * (Real.sqrt 2 + Real.sqrt (beta_next i / c i)))
        else sigma_k i
      (u_next, lam_next, memoryServerAgg α beta_k δ u_next lam_next z_k,
        beta_next, sigma_next) := rfl

/-- Constructive existence of an infinite `FedADMM-InSa` trajectory (`\eqref{fedadmm_insa}`)
starting from any initial state `(u⁰, \lambda⁰, z⁰)` and positive penalties `\beta⁰` under positive
weights `\alpha_i > 0` (`\sum_{i=1}^m \alpha_i = 1`), `\delta > 0`, and adaptive parameters
`\mu > 1`, `\tau > 1`, using round-adaptive local gradient step sizes
`\eta_i^k = 1 / (c_i + s_i + 2 \beta_i^k)`, while establishing the proximal `arg min`
characterization for `z (k + 1)` and adaptive penalty envelope `beta k i / τ ≤ beta (k + 1) i ≤
beta k i * τ`. -/
theorem exists_fedADMMInSaSeq {m n : ℕ} {α c s : Fin m → ℝ} {δ μ τ : ℝ}
    (hα : ∀ i : Fin m, 0 < α i) (hα_sum : ∑ i : Fin m, α i = 1)
    (hc : ∀ i : Fin m, 0 < c i) (hδ : 0 < δ) (hμ : 1 < μ) (hτ : 1 < τ)
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsmooth : ∀ i : Fin m, TauCeti.HasLipschitzGrad (s i) (f i) (g i))
    (hconv : ∀ i : Fin m, StrongConvexOn Set.univ (c i) (f i))
    (u₀ lam₀ : ClientVec m n) (z₀ : EuclideanSpace ℝ (Fin n))
    {beta₀ : Fin m → ℝ} (hβ₀ : ∀ i : Fin m, 0 < beta₀ i) :
    ∃ (u lam : ℕ → ClientVec m n) (z : ℕ → EuclideanSpace ℝ (Fin n))
      (beta sigma : ℕ → Fin m → ℝ),
      u 0 = u₀ ∧ lam 0 = lam₀ ∧ z 0 = z₀ ∧ beta 0 = beta₀ ∧
        IsFedADMMInSaSeq α c δ μ τ g u lam z beta sigma ∧
        (∀ k : ℕ, IsMinOn (proxAugLagZ α (beta k) δ f (u (k + 1)) (lam (k + 1)) (z k)) Set.univ
          (z (k + 1))) ∧
        (∀ k : ℕ, ∀ i : Fin m,
          beta k i / τ ≤ beta (k + 1) i ∧ beta (k + 1) i ≤ beta k i * τ ∧
          (dualResidual (u (k + 1) i) (z k) > μ * primalResidual (u (k + 1) i) (u k i) →
            beta (k + 1) i = beta k i * τ ∧ beta k i < beta (k + 1) i) ∧
          (primalResidual (u (k + 1) i) (u k i) > μ * dualResidual (u (k + 1) i) (z k) →
            beta (k + 1) i = beta k i / τ ∧ beta (k + 1) i < beta k i)) := by
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hne : Nonempty (Fin m) := by
    by_cases hm : m = 0
    · subst hm; simp at hα_sum
    · exact ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  have h1δ_pos : 0 < 1 + δ := by linarith
  let sigma0 : Fin m → ℝ := fun i ↦
    Real.sqrt 2 / (2 * (Real.sqrt 2 + Real.sqrt (beta₀ i / c i)))
  let step : ClientVec m n × ClientVec m n × EuclideanSpace ℝ (Fin n) ×
      (Fin m → ℝ) × (Fin m → ℝ) →
      ClientVec m n × ClientVec m n × EuclideanSpace ℝ (Fin n) ×
      (Fin m → ℝ) × (Fin m → ℝ) := fun st ↦
    let eta_k : Fin m → ℝ := fun i ↦ 1 / ((c i + st.2.2.2.1 i) + (s i + st.2.2.2.1 i))
    fedADMMInSaAlgoStep α c eta_k δ μ τ g Finset.univ st.1 st.2.1 st.2.2.1
      st.2.2.2.1 st.2.2.2.2
  let seq : ℕ → ClientVec m n × ClientVec m n × EuclideanSpace ℝ (Fin n) ×
      (Fin m → ℝ) × (Fin m → ℝ) := fun k ↦ step^[k] (u₀, lam₀, z₀, beta₀, sigma0)
  have hinv : ∀ k : ℕ, ∀ i : Fin m,
      0 < (seq k).2.2.2.1 i ∧
      0 < (seq k).2.2.2.2 i ∧
      (seq k).2.2.2.2 i <
        Real.sqrt 2 / (Real.sqrt 2 + Real.sqrt ((seq k).2.2.2.1 i / c i)) := by
    intro k
    induction k with
    | zero =>
      intro i
      have hci := hc i
      have hbi := hβ₀ i
      have hden : 0 < Real.sqrt 2 + Real.sqrt (beta₀ i / c i) := by positivity
      refine ⟨hbi, ?_, ?_⟩
      · change 0 < sigma0 i
        dsimp only [sigma0]
        positivity
      · change sigma0 i < Real.sqrt 2 / (Real.sqrt 2 + Real.sqrt (beta₀ i / c i))
        dsimp only [sigma0]
        rw [div_lt_div_iff₀ (by positivity) hden]
        nlinarith [Real.sqrt_pos.mpr zero_lt_two]
    | succ k ih =>
      intro i
      have hsucc : seq (k + 1) = step (seq k) :=
        Function.iterate_succ_apply' step k (u₀, lam₀, z₀, beta₀, sigma0)
      have hb_next : (seq (k + 1)).2.2.2.1 i =
          adaptiveBetaUpdate ((seq k).2.2.2.1 i) μ τ
            (primalResidual ((seq (k + 1)).1 i) ((seq k).1 i))
            (dualResidual ((seq (k + 1)).1 i) (seq k).2.2.1) := by
        rw [hsucc]
        simp [step, fedADMMInSaAlgoStep_def]
      have hb_pos : 0 < (seq (k + 1)).2.2.2.1 i := by
        rw [hb_next]
        exact adaptiveBetaUpdate_pos (ih i).1 hτ_pos
      have hs_next : (seq (k + 1)).2.2.2.2 i =
          Real.sqrt 2 / (2 * (Real.sqrt 2 + Real.sqrt ((seq (k + 1)).2.2.2.1 i / c i))) := by
        rw [hsucc]
        simp [step, fedADMMInSaAlgoStep_def]
      have hci := hc i
      have hden : 0 < Real.sqrt 2 + Real.sqrt ((seq (k + 1)).2.2.2.1 i / c i) := by positivity
      refine ⟨hb_pos, ?_, ?_⟩
      · rw [hs_next]
        positivity
      · rw [hs_next, div_lt_div_iff₀ (by positivity) hden]
        nlinarith [Real.sqrt_pos.mpr zero_lt_two]
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2.1,
    fun k ↦ (seq k).2.2.2.1, fun k ↦ (seq k).2.2.2.2, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro k
    have hseq_succ : seq (k + 1) = step (seq k) :=
      Function.iterate_succ_apply' step k (u₀, lam₀, z₀, beta₀, sigma0)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · refine ⟨(hinv k i).1, (hinv k i).2.1, (hinv k i).2.2, ?_⟩
      set bk := (seq k).2.2.2.1 i
      set sk := (seq k).2.2.2.2 i
      set etak := 1 / ((c i + bk) + (s i + bk))
      have hbk_pos : 0 < bk := (hinv k i).1
      have hsk_pos : 0 < sk := (hinv k i).2.1
      have hci := hc i
      have hsi := (hsmooth i).nonneg
      have heta_pos : 0 < etak := by positivity
      have heta_le : etak ≤ 2 / ((c i + bk) + (s i + bk)) := by
        dsimp only [etak]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have hui : (seq (k + 1)).1 i =
          inexactClientUpdate (g i) bk sk etak ((seq k).2.1 i) (seq k).2.2.1 ((seq k).1 i) := by
        rw [hseq_succ]
        simp [step, fedADMMInSaAlgoStep_def, bk, sk, etak]
      rw [hui]
      exact norm_localResidual_inexactClientUpdate_le hci hbk_pos hsk_pos heta_pos heta_le
        (hsmooth i) (hconv i) ((seq k).2.1 i) (seq k).2.2.1 ((seq k).1 i)
    · dsimp only
      rw [hseq_succ]
      simp [step, fedADMMInSaAlgoStep_def]
    · dsimp only
      rw [hseq_succ]
      simp [step, fedADMMInSaAlgoStep_def]
    · dsimp only
      rw [hseq_succ]
      simp [step, fedADMMInSaAlgoStep_def]
  · intro k
    have hseq_succ : seq (k + 1) = step (seq k) :=
      Function.iterate_succ_apply' step k (u₀, lam₀, z₀, beta₀, sigma0)
    have hsum_pos : 0 < ∑ i : Fin m, α i * (seq k).2.2.2.1 i :=
      Finset.sum_pos (fun i _ ↦ mul_pos (hα i) (hinv k i).1) Finset.univ_nonempty
    have hz : (seq (k + 1)).2.2.1 =
        memoryServerAgg α ((seq k).2.2.2.1) δ (seq (k + 1)).1 (seq (k + 1)).2.1
          (seq k).2.2.1 := by
      rw [hseq_succ]
      simp [step, fedADMMInSaAlgoStep_def]
    exact (isMinOn_proxAugLagZ_iff hsum_pos h1δ_pos f (seq (k + 1)).1 (seq (k + 1)).2.1
      (seq k).2.2.1 (seq (k + 1)).2.2.1).mpr hz
  · intro k i
    have hseq_succ : seq (k + 1) = step (seq k) :=
      Function.iterate_succ_apply' step k (u₀, lam₀, z₀, beta₀, sigma0)
    have hb_eq : (seq (k + 1)).2.2.2.1 i =
        adaptiveBetaUpdate ((seq k).2.2.2.1 i) μ τ
          (primalResidual ((seq (k + 1)).1 i) ((seq k).1 i))
          (dualResidual ((seq (k + 1)).1 i) (seq k).2.2.1) := by
      rw [hseq_succ]
      simp [step, fedADMMInSaAlgoStep_def]
    have hbk_pos : 0 < (seq k).2.2.2.1 i := (hinv k i).1
    have hbounds := adaptiveBetaUpdate_bounds
      (μ := μ)
      (p_k := primalResidual ((seq (k + 1)).1 i) ((seq k).1 i))
      (d_k := dualResidual ((seq (k + 1)).1 i) (seq k).2.2.1)
      hbk_pos.le hτ.le
    rw [← hb_eq] at hbounds
    refine ⟨hbounds.1, hbounds.2, fun hd ↦ ?_, fun hp ↦ ?_⟩
    · have hval : (seq (k + 1)).2.2.2.1 i = (seq k).2.2.2.1 i * τ := by
        rw [hb_eq, adaptiveBetaUpdate_eq]
        split_ifs with h1
        · rfl
        · exact absurd hd h1
      exact ⟨hval, by dsimp only; rw [hval]; exact lt_mul_of_one_lt_right hbk_pos hτ⟩
    · have hp_nonneg : 0 ≤ primalResidual ((seq (k + 1)).1 i) ((seq k).1 i) := norm_nonneg _
      have hd_nonneg : 0 ≤ dualResidual ((seq (k + 1)).1 i) (seq k).2.2.1 := norm_nonneg _
      have hnotd : ¬ (dualResidual ((seq (k + 1)).1 i) (seq k).2.2.1 >
          μ * primalResidual ((seq (k + 1)).1 i) ((seq k).1 i)) := by
        have hμ_ge : 1 ≤ μ := hμ.le
        have hmul1 : μ * dualResidual ((seq (k + 1)).1 i) (seq k).2.2.1 <
            primalResidual ((seq (k + 1)).1 i) ((seq k).1 i) := hp
        have hmul2 : dualResidual ((seq (k + 1)).1 i) (seq k).2.2.1 ≤
            μ * dualResidual ((seq (k + 1)).1 i) (seq k).2.2.1 :=
          le_mul_of_one_le_left hd_nonneg hμ_ge
        have hmul3 : primalResidual ((seq (k + 1)).1 i) ((seq k).1 i) ≤
            μ * primalResidual ((seq (k + 1)).1 i) ((seq k).1 i) :=
          le_mul_of_one_le_left hp_nonneg hμ_ge
        linarith
      have hval : (seq (k + 1)).2.2.2.1 i = (seq k).2.2.2.1 i / τ := by
        rw [hb_eq, adaptiveBetaUpdate_eq]
        simp only [hnotd, hp, ↓reduceIte]
      exact ⟨hval, by dsimp only; rw [hval]; exact div_lt_self hbk_pos hτ⟩

end Papers.arxiv_2402_13989

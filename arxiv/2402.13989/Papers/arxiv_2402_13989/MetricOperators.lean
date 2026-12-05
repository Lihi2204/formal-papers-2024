module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongcun Song, Ziqi Wang, and Enrique Zuazua, "FedADMM-InSa: An Inexact and Self-Adaptive ADMM
for Federated Learning", arXiv:2402.13989 (v1), https://arxiv.org/abs/2402.13989 (Neural Networks,
vol. 181, 106772, 2025, DOI: 10.1016/j.neunet.2024.106772). Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import Papers.arxiv_2402_13989.Algorithm

/-!
# Variational Inequality Operator and Block Metric Operators for FedADMM-In

This module formalizes the variational-inequality reformulation and symmetric positive-definite
metric operators from Appendix A.1 (`\label{sec_convergence}`, lines 639–719 and 830–839) of
Yongcun Song, Ziqi Wang, and Enrique Zuazua, *"FedADMM-InSa: An Inexact and Self-Adaptive ADMM for
Federated Learning"* (`arXiv:2402.13989v1`, *Neural Networks*, vol. 181, 106772, 2025):

- The monotone variational inequality operator `viOp` (`F(w)`, `\eqref{F_of_w}`), inner product
  expansion (`inner_viOp`, `\eqref{lemma1_VI_tmp1}`), skew-symmetric cancellation
  (`inner_sub_viOp_sub`, `\eqref{strongly_convex2}`), and unique primal-dual solution
  `existsUnique_viZero` (`F(w^*) = 0`, `\eqref{VI_opt}`).
- Symmetric positive-definite metric operators `clientMetricOp` (`H_{\beta_i}`, `\eqref{H_beta_i}`)
  and `globalMetricOp` (`H_1`, `\eqref{H1}`) instantiating `MonotoneOperator.IsMetricOperator`,
  together with their block-diagonal metric-norm decomposition (`metricNorm_globalMetricOp_sq`).

## Main declarations

- `viOp`, `viOp_def`, `viOp_eq`, `inner_viOp`, `inner_sub_viOp_sub`, `viOp_eq_zero_iff`,
  `existsUnique_viZero`
- `clientMetricOp`, `clientMetricOp_def`, `clientMetricOp_apply`, `inner_clientMetricOp_apply`,
  `inner_clientMetricOp_self`, `isMetricOperator_clientMetricOp`
- `globalMetricOp`, `globalMetricOp_def`, `globalMetricOp_apply`, `dualGlobalSlice`,
  `dualGlobalSlice_def`, `dualGlobalSlice_apply`, `dualGlobalSlice_sub`,
  `inner_globalMetricOp_eq_sum`, `isMetricOperator_globalMetricOp`, `metricNorm_globalMetricOp_sq`

## Source correspondence

Formalizes Appendix A.1.1 (`subsec_preparations`, lines 639–663) and the metric-operator
definitions `\eqref{H1}` and `\eqref{H_beta_i}` of `main.tex`
(`arXiv:2402.13989v1`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Set Topology
open PaperLib.Optimization.FirstOrder
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2402_13989

/-! ### Variational Inequality Operator and Unique Saddle Solution -/

/-- Variational inequality operator `F(w)` (`\eqref{F_of_w}`) on
`W = \mathbb{R}^{mn} \times \mathbb{R}^{mn} \times \mathbb{R}^n`:
`F(u, \lambda, z) =
(I_\alpha(\nabla f(u) - \lambda), I_\alpha(u - B z), B^\top I_\alpha \lambda)`. -/
def viOp {m n : ℕ} (α : Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : PrimalDualVec m n) : PrimalDualVec m n :=
  let u : ClientVec m n := w.ofLp.1
  let lam : ClientVec m n := w.ofLp.2.ofLp.1
  let z : EuclideanSpace ℝ (Fin n) := w.ofLp.2.ofLp.2
  let gradU : ClientVec m n := WithLp.toLp 2 fun i ↦ g i (u i)
  WithLp.toLp 2
    (scaleClient m n α (gradU - lam),
      WithLp.toLp 2
        (scaleClient m n α (u - broadcast m n z),
          broadcastAdjoint m n (scaleClient m n α lam)))

/-- Definitional formula for `viOp`. -/
theorem viOp_def {m n : ℕ} (α : Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : PrimalDualVec m n) :
    viOp α g w =
      let u : ClientVec m n := w.ofLp.1
      let lam : ClientVec m n := w.ofLp.2.ofLp.1
      let z : EuclideanSpace ℝ (Fin n) := w.ofLp.2.ofLp.2
      WithLp.toLp 2
        (scaleClient m n α ((WithLp.toLp 2 fun i ↦ g i (u i)) - lam),
          WithLp.toLp 2
            (scaleClient m n α (u - broadcast m n z),
              broadcastAdjoint m n (scaleClient m n α lam))) := rfl

/-- Evaluation lemma for `viOp`. -/
@[simp, grind =]
theorem viOp_eq {m n : ℕ} (α : Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : PrimalDualVec m n) :
    viOp α g w =
      WithLp.toLp 2
        (scaleClient m n α ((WithLp.toLp 2 fun i ↦ g i (w.ofLp.1 i)) - w.ofLp.2.ofLp.1),
          WithLp.toLp 2
            (scaleClient m n α (w.ofLp.1 - broadcast m n w.ofLp.2.ofLp.2),
              broadcastAdjoint m n (scaleClient m n α w.ofLp.2.ofLp.1))) := rfl

/-- Inner product expansion `\langle w₁ - w₂, F(w₁) \rangle` (`\eqref{lemma1_VI_tmp1}`). -/
theorem inner_viOp {m n : ℕ} (α : Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w₁ w₂ : PrimalDualVec m n) :
    ⟪w₁ - w₂, viOp α g w₁⟫_ℝ =
      ⟪w₁.ofLp.1 - w₂.ofLp.1,
        scaleClient m n α ((WithLp.toLp 2 fun i ↦ g i (w₁.ofLp.1 i)) - w₁.ofLp.2.ofLp.1)⟫_ℝ +
      ⟪w₁.ofLp.2.ofLp.1 - w₂.ofLp.2.ofLp.1,
        scaleClient m n α (w₁.ofLp.1 - broadcast m n w₁.ofLp.2.ofLp.2)⟫_ℝ +
      ⟪w₁.ofLp.2.ofLp.2 - w₂.ofLp.2.ofLp.2,
        broadcastAdjoint m n (scaleClient m n α w₁.ofLp.2.ofLp.1)⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, viOp_eq]
  simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  ring

/-- Skew-symmetric cancellation identity for `viOp` (`\eqref{strongly_convex2}`):
`\langle w₁ - w₂, F(w₁) - F(w₂) \rangle =
\sum_{i=1}^m \alpha_i \langle u_{1,i} - u_{2,i}, \nabla f_i(u_{1,i}) -
\nabla f_i(u_{2,i}) \rangle`. -/
theorem inner_sub_viOp_sub {m n : ℕ} (α : Fin m → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w₁ w₂ : PrimalDualVec m n) :
    ⟪w₁ - w₂, viOp α g w₁ - viOp α g w₂⟫_ℝ =
      ∑ i : Fin m, α i * ⟪w₁.ofLp.1 i - w₂.ofLp.1 i, g i (w₁.ofLp.1 i) - g i (w₂.ofLp.1 i)⟫_ℝ := by
  have hsub : ⟪w₁ - w₂, viOp α g w₁ - viOp α g w₂⟫_ℝ =
      ⟪w₁ - w₂, viOp α g w₁⟫_ℝ + ⟪w₂ - w₁, viOp α g w₂⟫_ℝ := by
    rw [inner_sub_right, sub_eq_add_neg, ← inner_neg_left, neg_sub]
  rw [hsub, inner_viOp, inner_viOp]
  set u₁ := w₁.ofLp.1
  set u₂ := w₂.ofLp.1
  set lam₁ := w₁.ofLp.2.ofLp.1
  set lam₂ := w₂.ofLp.2.ofLp.1
  set z₁ := w₁.ofLp.2.ofLp.2
  set z₂ := w₂.ofLp.2.ofLp.2
  have hneg : ∀ (a b c : ClientVec m n),
      ⟪a - b, scaleClient m n α c⟫_ℝ = -⟪b - a, scaleClient m n α c⟫_ℝ := fun a b c ↦ by
    rw [← inner_neg_left, neg_sub]
  have h1 : ⟪u₁ - u₂, scaleClient m n α ((WithLp.toLp 2 fun i ↦ g i (u₁ i)) - lam₁)⟫_ℝ +
      ⟪u₂ - u₁, scaleClient m n α ((WithLp.toLp 2 fun i ↦ g i (u₂ i)) - lam₂)⟫_ℝ =
      (∑ i : Fin m, α i * ⟪u₁ i - u₂ i, g i (u₁ i) - g i (u₂ i)⟫_ℝ) -
        ⟪u₁ - u₂, scaleClient m n α (lam₁ - lam₂)⟫_ℝ := by
    rw [hneg u₂ u₁, ← sub_eq_add_neg, ← inner_sub_right, ← map_sub]
    have hmap : ((WithLp.toLp 2 fun i ↦ g i (u₁ i)) - lam₁) -
        ((WithLp.toLp 2 fun i ↦ g i (u₂ i)) - lam₂) =
        ((WithLp.toLp 2 fun i ↦ g i (u₁ i)) - (WithLp.toLp 2 fun i ↦ g i (u₂ i))) -
          (lam₁ - lam₂) :=
      WithLp.ofLp_injective 2 (funext fun i ↦ by simp only [PiLp.sub_apply]; abel)
    rw [hmap, map_sub, inner_sub_right, inner_scaleClient_right]
    rfl
  have h2 : ⟪lam₁ - lam₂, scaleClient m n α (u₁ - broadcast m n z₁)⟫_ℝ +
      ⟪lam₂ - lam₁, scaleClient m n α (u₂ - broadcast m n z₂)⟫_ℝ =
      ⟪u₁ - u₂, scaleClient m n α (lam₁ - lam₂)⟫_ℝ -
        ⟪z₁ - z₂, broadcastAdjoint m n (scaleClient m n α (lam₁ - lam₂))⟫_ℝ := by
    rw [hneg lam₂ lam₁, ← sub_eq_add_neg, ← inner_sub_right, ← map_sub]
    have hmap : (u₁ - broadcast m n z₁) - (u₂ - broadcast m n z₂) =
        (u₁ - u₂) - broadcast m n (z₁ - z₂) :=
      WithLp.ofLp_injective 2 (funext fun i ↦ by
        simp only [PiLp.sub_apply, broadcast_apply]; abel)
    rw [hmap, map_sub, inner_sub_right,
      real_inner_comm (scaleClient m n α (u₁ - u₂)) (lam₁ - lam₂),
      real_inner_comm (scaleClient m n α (broadcast m n (z₁ - z₂))) (lam₁ - lam₂),
      inner_scaleClient_comm, inner_scaleClient_comm, inner_broadcast_left]
  have h3 : ⟪z₁ - z₂, broadcastAdjoint m n (scaleClient m n α lam₁)⟫_ℝ +
      ⟪z₂ - z₁, broadcastAdjoint m n (scaleClient m n α lam₂)⟫_ℝ =
      ⟪z₁ - z₂, broadcastAdjoint m n (scaleClient m n α (lam₁ - lam₂))⟫_ℝ := by
    have hnegz : z₂ - z₁ = -(z₁ - z₂) := by abel
    rw [hnegz, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right, ← map_sub, ← map_sub]
  linarith

/-- Characterization of zeros `F(w) = 0` (`\eqref{VI_opt}`) when `α_i ≠ 0` for all `i`:
`F(u, \lambda, z) = 0` iff `u_i = z`, `\lambda_i = \nabla f_i(z)`, and
`\sum_{i=1}^m \alpha_i \nabla f_i(z) = 0`. -/
theorem viOp_eq_zero_iff {m n : ℕ} {α : Fin m → ℝ} (hα : ∀ i : Fin m, α i ≠ 0)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : PrimalDualVec m n) :
    viOp α g w = 0 ↔
      (∀ i : Fin m, w.ofLp.1 i = w.ofLp.2.ofLp.2) ∧
      (∀ i : Fin m, w.ofLp.2.ofLp.1 i = g i (w.ofLp.2.ofLp.2)) ∧
      flGrad α g w.ofLp.2.ofLp.2 = 0 := by
  have hzero : (0 : PrimalDualVec m n) = WithLp.toLp 2 (0, WithLp.toLp 2 (0, 0)) := rfl
  rw [viOp_eq, hzero, (WithLp.toLp_injective 2).eq_iff, Prod.ext_iff]
  dsimp only
  rw [and_congr_right fun _ ↦ by rw [(WithLp.toLp_injective 2).eq_iff, Prod.ext_iff]]
  have h1 : scaleClient m n α ((WithLp.toLp 2 fun i ↦ g i (w.ofLp.1 i)) - w.ofLp.2.ofLp.1) = 0 ↔
      ∀ i : Fin m, g i (w.ofLp.1 i) = w.ofLp.2.ofLp.1 i := by
    rw [← (WithLp.ofLp_injective 2).eq_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    change α i • (g i (w.ofLp.1 i) - w.ofLp.2.ofLp.1 i) = 0 ↔ _
    rw [smul_eq_zero, or_iff_right (hα i), sub_eq_zero]
  have h2 : scaleClient m n α (w.ofLp.1 - broadcast m n w.ofLp.2.ofLp.2) = 0 ↔
      ∀ i : Fin m, w.ofLp.1 i = w.ofLp.2.ofLp.2 := by
    rw [← (WithLp.ofLp_injective 2).eq_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    change α i • (w.ofLp.1 i - w.ofLp.2.ofLp.2) = 0 ↔ _
    rw [smul_eq_zero, or_iff_right (hα i), sub_eq_zero]
  rw [h1, h2]
  constructor
  · rintro ⟨hg_lam, hu_z, hsum⟩
    have hlam : ∀ i : Fin m, w.ofLp.2.ofLp.1 i = g i w.ofLp.2.ofLp.2 := fun i ↦ by
      rw [← hg_lam i, hu_z i]
    refine ⟨hu_z, hlam, ?_⟩
    rw [flGrad_eq]
    rw [broadcastAdjoint_apply] at hsum
    have hsum' : ∑ i : Fin m, α i • w.ofLp.2.ofLp.1 i = 0 := by
      simpa [scaleClient_apply] using hsum
    exact (Finset.sum_congr rfl fun i _ ↦ congrArg (α i • ·) (hlam i)).symm.trans hsum'
  · rintro ⟨hu_z, hlam, hgrad0⟩
    refine ⟨fun i ↦ by rw [hu_z i, hlam i], hu_z, ?_⟩
    rw [broadcastAdjoint_apply]
    rw [flGrad_eq] at hgrad0
    have hsum' : ∑ i : Fin m, α i • w.ofLp.2.ofLp.1 i = 0 :=
      (Finset.sum_congr rfl fun i _ ↦ congrArg (α i • ·) (hlam i)).trans hgrad0
    simpa [scaleClient_apply] using hsum'

/-- Existence and uniqueness of the primal-dual variational solution `w^* = (u^*, \lambda^*, z^*)`
satisfying `F(w^*) = 0` (`\eqref{VI_opt}`). -/
theorem existsUnique_viZero {m n : ℕ} {α c : Fin m → ℝ}
    (hα : ∀ i : Fin m, 0 < α i) (hα_sum : ∑ i : Fin m, α i = 1)
    (hc : ∀ i : Fin m, 0 < c i)
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin n)), HasGradientAt (f i) (g i x) x)
    (hf : ∀ i : Fin m, StrongConvexOn Set.univ (c i) (f i)) :
    ∃! w_star : PrimalDualVec m n, viOp α g w_star = 0 := by
  have hne : Nonempty (Fin m) := by
    by_cases hm : m = 0
    · subst hm; simp at hα_sum
    · exact ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  have hmod_pos : 0 < ∑ i : Fin m, α i * c i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hα i) (hc i)) Finset.univ_nonempty
  have hfl_sconv : StrongConvexOn Set.univ (∑ i : Fin m, α i * c i) (flObj α f) :=
    strongConvexOn_flObj (fun i ↦ (hα i).le) hg hf
  have hfl_conv : ConvexOn ℝ Set.univ (flObj α f) :=
    hfl_sconv.convexOn (Pi.le_def.mpr fun _ ↦ by positivity)
  have hfl_grad : ∀ x : EuclideanSpace ℝ (Fin n), HasGradientAt (flObj α f) (flGrad α g x) x :=
    fun x ↦ hasGradientAt_flObj α (fun i ↦ hg i x)
  obtain ⟨z_star, hz_min, hz_uniq⟩ := existsUnique_isMinOn_of_strongConvexOn hmod_pos hfl_sconv
  have hz_grad : flGrad α g z_star = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn hfl_conv hfl_grad z_star).mp hz_min
  let u_star : ClientVec m n := broadcast m n z_star
  let lam_star : ClientVec m n := WithLp.toLp 2 fun i ↦ g i z_star
  let w_star : PrimalDualVec m n := WithLp.toLp 2 (u_star, WithLp.toLp 2 (lam_star, z_star))
  have hα_ne : ∀ i : Fin m, α i ≠ 0 := fun i ↦ (hα i).ne'
  refine ⟨w_star, ?_, ?_⟩
  · change viOp α g w_star = 0
    rw [viOp_eq_zero_iff hα_ne]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, hz_grad⟩
  · intro w hw
    rw [viOp_eq_zero_iff hα_ne] at hw
    rcases hw with ⟨hu_z, hlam_z, hgrad_z⟩
    have hz_min' : IsMinOn (flObj α f) Set.univ w.ofLp.2.ofLp.2 :=
      (isMinOn_iff_gradient_eq_zero_of_convexOn hfl_conv hfl_grad w.ofLp.2.ofLp.2).mpr hgrad_z
    have hz_eq : w.ofLp.2.ofLp.2 = z_star := hz_uniq w.ofLp.2.ofLp.2 hz_min'
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ hz_eq)))
    · exact WithLp.ofLp_injective 2 (funext fun i ↦ (hu_z i).trans hz_eq)
    · exact WithLp.ofLp_injective 2 (funext fun i ↦ (hlam_z i).trans (congrArg (g i) hz_eq))

/-! ### Metric Operators `H_{\beta_i}` and `H_1` -/

/-- Client-level symmetric positive-definite metric operator `H_{\beta_i}` (`\eqref{H_beta_i}`) on
`\mathbb{R}^{2n}`: `H_{\beta_i}(\lambda_i, z) = (\beta_i^{-1} \lambda_i + z,
\lambda_i + (1 + \delta)\beta_i z)`. -/
def clientMetricOp (n : ℕ) (β_i δ : ℝ) : ClientDualGlobal n →L[ℝ] ClientDualGlobal n :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let p1 : ClientDualGlobal n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).comp
      e.toContinuousLinearMap
  let p2 : ClientDualGlobal n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).comp
      e.toContinuousLinearMap
  e.symm.toContinuousLinearMap.comp ((β_i⁻¹ • p1 + p2).prod (p1 + ((1 + δ) * β_i) • p2))

/-- Definitional formula for `clientMetricOp`. -/
theorem clientMetricOp_def (n : ℕ) (β_i δ : ℝ) (v : ClientDualGlobal n) :
    clientMetricOp n β_i δ v =
      WithLp.toLp 2 (β_i⁻¹ • v.ofLp.1 + v.ofLp.2, v.ofLp.1 + ((1 + δ) * β_i) • v.ofLp.2) := rfl

/-- Evaluation lemma for `clientMetricOp`. -/
@[simp, grind =]
theorem clientMetricOp_apply (n : ℕ) (β_i δ : ℝ) (v : ClientDualGlobal n) :
    clientMetricOp n β_i δ v =
      WithLp.toLp 2 (β_i⁻¹ • v.ofLp.1 + v.ofLp.2, v.ofLp.1 + ((1 + δ) * β_i) • v.ofLp.2) := rfl

/-- Bilinear form expansion `\langle v_1, H_{\beta_i} v_2 \rangle`. -/
theorem inner_clientMetricOp_apply (n : ℕ) (β_i δ : ℝ) (v₁ v₂ : ClientDualGlobal n) :
    ⟪v₁, clientMetricOp n β_i δ v₂⟫_ℝ =
      β_i⁻¹ * ⟪v₁.ofLp.1, v₂.ofLp.1⟫_ℝ + ⟪v₁.ofLp.1, v₂.ofLp.2⟫_ℝ +
        ⟪v₁.ofLp.2, v₂.ofLp.1⟫_ℝ + (1 + δ) * β_i * ⟪v₁.ofLp.2, v₂.ofLp.2⟫_ℝ := by
  rw [WithLp.prod_inner_apply, clientMetricOp_apply]
  simp only [inner_add_right, real_inner_smul_right]
  ring

/-- Quadratic form formula (`\eqref{ineq_h_beta}`):
`\langle v_i, H_{\beta_i} v_i \rangle = \frac{1}{\beta_i}\|\lambda_i\|^2 +
2\langle \lambda_i, z \rangle + (1 + \delta)\beta_i \|z\|^2`. -/
theorem inner_clientMetricOp_self (n : ℕ) (β_i δ : ℝ) (v : ClientDualGlobal n) :
    ⟪v, clientMetricOp n β_i δ v⟫_ℝ =
      (1 / β_i) * ‖v.ofLp.1‖ ^ 2 + 2 * ⟪v.ofLp.1, v.ofLp.2⟫_ℝ +
        (1 + δ) * β_i * ‖v.ofLp.2‖ ^ 2 := by
  rw [inner_clientMetricOp_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm v.ofLp.2 v.ofLp.1, one_div]
  ring

/-- Positive-definiteness (`H_{\beta_i} \succ 0`) of `clientMetricOp` when `0 < \beta_i` and
`0 < \delta`, instantiating `MonotoneOperator.IsMetricOperator`. -/
theorem isMetricOperator_clientMetricOp (n : ℕ) {β_i δ : ℝ} (hβ : 0 < β_i) (hδ : 0 < δ) :
    MonotoneOperator.IsMetricOperator (clientMetricOp n β_i δ)
      ((max (2 * β_i) (2 * β_i / δ) + 1 / (δ * β_i))⁻¹)
      (1 / β_i + 1 + (1 + δ) * β_i) := by
  have hsymm : (clientMetricOp n β_i δ).toLinearMap.IsSymmetric := fun v₁ v₂ ↦ by
    change ⟪clientMetricOp n β_i δ v₁, v₂⟫_ℝ = ⟪v₁, clientMetricOp n β_i δ v₂⟫_ℝ
    rw [real_inner_comm, inner_clientMetricOp_apply, inner_clientMetricOp_apply,
      real_inner_comm v₂.ofLp.1 v₁.ofLp.1, real_inner_comm v₂.ofLp.1 v₁.ofLp.2,
      real_inner_comm v₂.ofLp.2 v₁.ofLp.1, real_inner_comm v₂.ofLp.2 v₁.ofLp.2]
    ring
  set C : ℝ := max (2 * β_i) (2 * β_i / δ) + 1 / (δ * β_i)
  have hC_pos : 0 < C := by positivity
  refine ⟨hsymm, inv_pos.mpr hC_pos, fun v ↦ ?_, fun v ↦ ?_⟩
  · set lam_i := v.ofLp.1
    set z := v.ofLp.2
    set sβ := Real.sqrt β_i
    have hsβ_pos : 0 < sβ := Real.sqrt_pos.mpr hβ
    have hsβ_sq : sβ ^ 2 = β_i := Real.sq_sqrt hβ.le
    set w : EuclideanSpace ℝ (Fin n) := (1 / sβ) • lam_i + sβ • z
    have hquad_eq : ⟪v, clientMetricOp n β_i δ v⟫_ℝ = ‖w‖ ^ 2 + δ * β_i * ‖z‖ ^ 2 := by
      rw [inner_clientMetricOp_self]
      dsimp only [w, lam_i, z]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg hsβ_pos.le, real_inner_smul_left, real_inner_smul_right, mul_pow,
        mul_pow, one_div_pow, hsβ_sq, ← mul_assoc (1 / sβ) sβ, one_div_mul_cancel hsβ_pos.ne',
        one_mul]
      ring
    have hlam_sq : ‖lam_i‖ ^ 2 ≤ 2 * β_i * ‖w‖ ^ 2 + 2 * β_i ^ 2 * ‖z‖ ^ 2 := by
      have hlam_eq : (1 / sβ) • lam_i = w - sβ • z := by dsimp only [w]; abel
      have hsub_sq : ‖w - sβ • z‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖sβ • z‖ ^ 2 := by
        rw [norm_sub_sq_real]
        have hcs : -⟪w, sβ • z⟫_ℝ ≤ ‖w‖ * ‖sβ • z‖ :=
          (neg_le_abs ⟪w, sβ • z⟫_ℝ).trans (abs_real_inner_le_norm w (sβ • z))
        nlinarith [sq_nonneg (‖w‖ - ‖sβ • z‖)]
      rw [← hlam_eq, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg hsβ_pos.le, mul_pow, mul_pow, one_div_pow, hsβ_sq] at hsub_sq
      have hmul := mul_le_mul_of_nonneg_left hsub_sq hβ.le
      have hsimp : β_i * ((1 / β_i) * ‖lam_i‖ ^ 2) = ‖lam_i‖ ^ 2 := by field_simp
      linarith
    have hlam_bound :
        ‖lam_i‖ ^ 2 ≤ max (2 * β_i) (2 * β_i / δ) * (‖w‖ ^ 2 + δ * β_i * ‖z‖ ^ 2) := by
      have h2' : 2 * β_i ^ 2 ≤ max (2 * β_i) (2 * β_i / δ) * (δ * β_i) := by
        have hmul := mul_le_mul_of_nonneg_right
          (le_max_right (2 * β_i) (2 * β_i / δ)) (mul_pos hδ hβ).le
        have hdiv : (2 * β_i / δ) * (δ * β_i) = 2 * β_i ^ 2 := by field_simp
        linarith
      nlinarith [le_max_left (2 * β_i) (2 * β_i / δ), sq_nonneg ‖w‖, sq_nonneg ‖z‖]
    have hz_bound : ‖z‖ ^ 2 ≤ (1 / (δ * β_i)) * (‖w‖ ^ 2 + δ * β_i * ‖z‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (sq_nonneg ‖w‖) : δ * β_i * ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 + δ * β_i * ‖z‖ ^ 2)
        (by positivity : 0 ≤ 1 / (δ * β_i))
      have hsimp : (1 / (δ * β_i)) * (δ * β_i * ‖z‖ ^ 2) = ‖z‖ ^ 2 := by field_simp
      linarith
    have hv_sq : ‖v‖ ^ 2 = ‖lam_i‖ ^ 2 + ‖z‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 v
    have hle_C : ‖v‖ ^ 2 ≤ C * ⟪v, clientMetricOp n β_i δ v⟫_ℝ := by
      rw [hv_sq, hquad_eq]; dsimp only [C]; linarith
    exact (inv_mul_le_iff₀ hC_pos).mpr hle_C
  · have hv_sq : ‖v‖ ^ 2 = ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 v
    rw [inner_clientMetricOp_self, hv_sq]
    have hcs : 2 * ⟪v.ofLp.1, v.ofLp.2⟫_ℝ ≤ ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v.ofLp.1‖ - ‖v.ofLp.2‖), real_inner_le_norm v.ofLp.1 v.ofLp.2]
    have hnonneg1 : 0 ≤ (1 / β_i) * ‖v.ofLp.2‖ ^ 2 := by positivity
    have hnonneg2 : 0 ≤ ((1 + δ) * β_i) * ‖v.ofLp.1‖ ^ 2 := by positivity
    linarith

/-- Global symmetric positive-definite metric operator `H_1` (`\eqref{H1}`) on
`V = \mathbb{R}^{mn} \times \mathbb{R}^n`:
`H_1(\lambda, z) = (I_\alpha I_\beta^{-1} \lambda + I_\alpha B z,
B^\top I_\alpha \lambda + (1 + \delta) B^\top I_\alpha I_\beta B z)`. -/
def globalMetricOp (m n : ℕ) (α β : Fin m → ℝ) (δ : ℝ) :
    DualGlobalVec m n →L[ℝ] DualGlobalVec m n :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (ClientVec m n) (EuclideanSpace ℝ (Fin n))
  let p1 : DualGlobalVec m n →L[ℝ] ClientVec m n :=
    (ContinuousLinearMap.fst ℝ (ClientVec m n) (EuclideanSpace ℝ (Fin n))).comp
      e.toContinuousLinearMap
  let p2 : DualGlobalVec m n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ (ClientVec m n) (EuclideanSpace ℝ (Fin n))).comp
      e.toContinuousLinearMap
  let top : DualGlobalVec m n →L[ℝ] ClientVec m n :=
    (scaleClient m n (fun i ↦ α i / β i)).comp p1 +
      (scaleClient m n α).comp ((broadcast m n).comp p2)
  let bot : DualGlobalVec m n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (broadcastAdjoint m n).comp ((scaleClient m n α).comp p1) +
      (1 + δ) • ((broadcastAdjoint m n).comp
        ((scaleClient m n α).comp ((scaleClient m n β).comp ((broadcast m n).comp p2))))
  e.symm.toContinuousLinearMap.comp (top.prod bot)

/-- Definitional formula for `globalMetricOp`. -/
theorem globalMetricOp_def (m n : ℕ) (α β : Fin m → ℝ) (δ : ℝ) (v : DualGlobalVec m n) :
    globalMetricOp m n α β δ v =
      WithLp.toLp 2
        (scaleClient m n (fun i ↦ α i / β i) v.ofLp.1 +
            scaleClient m n α (broadcast m n v.ofLp.2),
          broadcastAdjoint m n (scaleClient m n α v.ofLp.1) +
            (1 + δ) • broadcastAdjoint m n
              (scaleClient m n α (scaleClient m n β (broadcast m n v.ofLp.2)))) := rfl

/-- Evaluation lemma for `globalMetricOp`. -/
@[simp, grind =]
theorem globalMetricOp_apply (m n : ℕ) (α β : Fin m → ℝ) (δ : ℝ) (v : DualGlobalVec m n) :
    globalMetricOp m n α β δ v =
      WithLp.toLp 2
        (scaleClient m n (fun i ↦ α i / β i) v.ofLp.1 +
            scaleClient m n α (broadcast m n v.ofLp.2),
          broadcastAdjoint m n (scaleClient m n α v.ofLp.1) +
            (1 + δ) • broadcastAdjoint m n
              (scaleClient m n α (scaleClient m n β (broadcast m n v.ofLp.2)))) := rfl

/-- Client-`i` slice `v_i = (\lambda_i, z) \in \mathbb{R}^{2n}` of a global dual-consensus vector
`v = (\lambda, z) \in V`. -/
def dualGlobalSlice {m n : ℕ} (v : DualGlobalVec m n) (i : Fin m) : ClientDualGlobal n :=
  WithLp.toLp 2 (v.ofLp.1 i, v.ofLp.2)

/-- Definitional formula for `dualGlobalSlice`. -/
theorem dualGlobalSlice_def {m n : ℕ} (v : DualGlobalVec m n) (i : Fin m) :
    dualGlobalSlice v i = WithLp.toLp 2 (v.ofLp.1 i, v.ofLp.2) := rfl

/-- Evaluation lemma for `dualGlobalSlice`. -/
@[simp, grind =]
theorem dualGlobalSlice_apply {m n : ℕ} (v : DualGlobalVec m n) (i : Fin m) :
    dualGlobalSlice v i = WithLp.toLp 2 (v.ofLp.1 i, v.ofLp.2) := rfl

/-- Linearity of `dualGlobalSlice` under subtraction. -/
theorem dualGlobalSlice_sub {m n : ℕ} (v₁ v₂ : DualGlobalVec m n) (i : Fin m) :
    dualGlobalSlice (v₁ - v₂) i = dualGlobalSlice v₁ i - dualGlobalSlice v₂ i := rfl

/-- Block-diagonal decomposition of `globalMetricOp` (`H_1`) in terms of `clientMetricOp`
(`H_{\beta_i}`): `\langle v_1, H_1 v_2 \rangle = \sum_{i=1}^m \alpha_i
\langle v_{1,i}, H_{\beta_i} v_{2,i} \rangle`. -/
theorem inner_globalMetricOp_eq_sum {m n : ℕ} (α β : Fin m → ℝ) (δ : ℝ)
    (v₁ v₂ : DualGlobalVec m n) :
    ⟪v₁, globalMetricOp m n α β δ v₂⟫_ℝ =
      ∑ i : Fin m, α i *
        ⟪dualGlobalSlice v₁ i, clientMetricOp n (β i) δ (dualGlobalSlice v₂ i)⟫_ℝ := by
  rw [WithLp.prod_inner_apply, globalMetricOp_apply]
  simp only [inner_add_right, real_inner_smul_right, inner_scaleClient_right,
    broadcast_apply, broadcastAdjoint_apply, scaleClient_apply, inner_sum,
    inner_clientMetricOp_apply, dualGlobalSlice_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv]
  ring

/-- Positive-definiteness (`H_1 \succ 0`) of `globalMetricOp` when `0 < \alpha_i`,
`\sum_{i=1}^m \alpha_i = 1`, `0 < \beta_i`, and `0 < \delta`, instantiating
`MonotoneOperator.IsMetricOperator`. -/
theorem isMetricOperator_globalMetricOp {m n : ℕ} {α β : Fin m → ℝ} {δ : ℝ}
    (hα : ∀ i : Fin m, 0 < α i) (hα_sum : ∑ i : Fin m, α i = 1)
    (hβ : ∀ i : Fin m, 0 < β i) (hδ : 0 < δ) :
    let lMin_i : Fin m → ℝ := fun i ↦ (max (2 * β i) (2 * β i / δ) + 1 / (δ * β i))⁻¹
    let lMax_i : Fin m → ℝ := fun i ↦ 1 / β i + 1 + (1 + δ) * β i
    MonotoneOperator.IsMetricOperator (globalMetricOp m n α β δ)
      ((∑ i : Fin m, (α i * lMin_i i)⁻¹)⁻¹)
      (∑ i : Fin m, α i * lMax_i i) := by
  intro lMin_i lMax_i
  have hi_metric := fun i ↦ isMetricOperator_clientMetricOp n (hβ i) hδ
  have hsymm : (globalMetricOp m n α β δ).toLinearMap.IsSymmetric := fun v₁ v₂ ↦ by
    change ⟪globalMetricOp m n α β δ v₁, v₂⟫_ℝ = ⟪v₁, globalMetricOp m n α β δ v₂⟫_ℝ
    rw [real_inner_comm, inner_globalMetricOp_eq_sum, inner_globalMetricOp_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (α i * ·) ((hi_metric i).inner_comm _ _)
  have hne : Nonempty (Fin m) := by
    by_cases hm : m = 0
    · subst hm; simp at hα_sum
    · exact ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
  have hC_pos : 0 < ∑ i : Fin m, (α i * lMin_i i)⁻¹ :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (mul_pos (hα i) (hi_metric i).pos_lower))
      Finset.univ_nonempty
  refine ⟨hsymm, inv_pos.mpr hC_pos, fun v ↦ ?_, fun v ↦ ?_⟩
  · have hcoord : ∀ j : Fin m,
        ‖v.ofLp.1 j‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 ≤
          (α j * lMin_i j)⁻¹ * ⟪v, globalMetricOp m n α β δ v⟫_ℝ := fun j ↦ by
      have hterm_le : α j * ⟪dualGlobalSlice v j,
          clientMetricOp n (β j) δ (dualGlobalSlice v j)⟫_ℝ ≤
          ⟪v, globalMetricOp m n α β δ v⟫_ℝ := by
        rw [inner_globalMetricOp_eq_sum]
        exact Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (hα i).le ((hi_metric i).inner_nonneg (dualGlobalSlice v i)))
          (Finset.mem_univ j)
      have hslice_sq : ‖dualGlobalSlice v j‖ ^ 2 = ‖v.ofLp.1 j‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 (dualGlobalSlice v j)
      have hlow : α j * (lMin_i j * (‖v.ofLp.1 j‖ ^ 2 + ‖v.ofLp.2‖ ^ 2)) ≤
          ⟪v, globalMetricOp m n α β δ v⟫_ℝ := by
        rw [← hslice_sq]
        exact (mul_le_mul_of_nonneg_left ((hi_metric j).lower_le _) (hα j).le).trans hterm_le
      have haj_pos : 0 < α j * lMin_i j := mul_pos (hα j) (hi_metric j).pos_lower
      exact (le_inv_mul_iff₀ haj_pos).mpr (by linarith)
    have hsum_le : (∑ j : Fin m, ‖v.ofLp.1 j‖ ^ 2) + (m : ℝ) * ‖v.ofLp.2‖ ^ 2 ≤
        (∑ j : Fin m, (α j * lMin_i j)⁻¹) * ⟪v, globalMetricOp m n α β δ v⟫_ℝ := by
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul] at hs
    have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by
      obtain ⟨j₀⟩ := hne
      exact Nat.one_le_cast.mpr j₀.pos
    have hz_le : ‖v.ofLp.2‖ ^ 2 ≤ (m : ℝ) * ‖v.ofLp.2‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hm_ge_one
    have hlam_sq : ‖v.ofLp.1‖ ^ 2 = ∑ j : Fin m, ‖v.ofLp.1 j‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 (x := v.ofLp.1)
    have hv_sq : ‖v‖ ^ 2 = ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 v
    exact (inv_mul_le_iff₀ hC_pos).mpr (by linarith)
  · rw [inner_globalMetricOp_eq_sum, WithLp.prod_norm_sq_eq_of_L2 v, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hup := (hi_metric i).le_upper (dualGlobalSlice v i)
    have hslice_sq : ‖dualGlobalSlice v i‖ ^ 2 = ‖v.ofLp.1 i‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (dualGlobalSlice v i)
    have hcoord_le : ‖v.ofLp.1 i‖ ^ 2 ≤ ‖v.ofLp.1‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le v.ofLp.1 i)
    have hlMax_pos : 0 < lMax_i i :=
      add_pos (add_pos (one_div_pos.mpr (hβ i)) zero_lt_one) (mul_pos (by linarith) (hβ i))
    have h1 : lMax_i i * ‖dualGlobalSlice v i‖ ^ 2 ≤ lMax_i i * (‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hlMax_pos.le
    calc α i * ⟪dualGlobalSlice v i, clientMetricOp n (β i) δ (dualGlobalSlice v i)⟫_ℝ
        ≤ α i * (lMax_i i * ‖dualGlobalSlice v i‖ ^ 2) := mul_le_mul_of_nonneg_left hup (hα i).le
      _ ≤ α i * (lMax_i i * (‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (hα i).le
      _ = α i * lMax_i i * (‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2) := by ring

/-- Metric-norm decomposition `\|v\|_{H_1}^2 = \sum_{i=1}^m \alpha_i \|v_i\|_{H_{\beta_i}}^2`
under `0 ≤ \alpha_i`, `0 < \beta_i`, `0 < \delta`. -/
theorem metricNorm_globalMetricOp_sq {m n : ℕ} {α β : Fin m → ℝ} {δ : ℝ}
    (hα : ∀ i : Fin m, 0 ≤ α i) (hβ : ∀ i : Fin m, 0 < β i) (hδ : 0 < δ)
    (v : DualGlobalVec m n) :
    MonotoneOperator.metricNorm (globalMetricOp m n α β δ) v ^ 2 =
      ∑ i : Fin m, α i *
        MonotoneOperator.metricNorm (clientMetricOp n (β i) δ) (dualGlobalSlice v i) ^ 2 := by
  have hi_nn : ∀ i : Fin m,
      0 ≤ ⟪dualGlobalSlice v i, clientMetricOp n (β i) δ (dualGlobalSlice v i)⟫_ℝ := fun i ↦
    (isMetricOperator_clientMetricOp n (hβ i) hδ).inner_nonneg (dualGlobalSlice v i)
  have hsum_nn : 0 ≤ ⟪v, globalMetricOp m n α β δ v⟫_ℝ := by
    rw [inner_globalMetricOp_eq_sum]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (hi_nn i)
  rw [MonotoneOperator.metricNorm_def, Real.sq_sqrt hsum_nn, inner_globalMetricOp_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MonotoneOperator.metricNorm_def, Real.sq_sqrt (hi_nn i)]

end Papers.arxiv_2402_13989

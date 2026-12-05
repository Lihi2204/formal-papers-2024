module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Nicola
   Bastianello, Karl H. Johansson, Viktoria Fodor, "Hierarchical Federated ADMM",
   arXiv:2409.18796 (v1), https://arxiv.org/abs/2409.18796v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_18796/README.md.
-/

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2409_18796.HierF2ADMM

/-!
# Section VI Inexact Top-Layer ADMM Convergence Analysis

This module formalizes Section VI ("Convergence Analysis", Equation (24) and the Eckstein–Yao
summable-error inexact top-layer ADMM convergence framework underlying Proposition 1) of
Azimi-Abarghouyi, Bastianello, Johansson, and Fodor, *Hierarchical Federated ADMM*
(`arXiv:2409.18796v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_18796.inexactADMMError`, `Papers.arxiv_2409_18796.inexactADMMGlobalStep`,
  `Papers.arxiv_2409_18796.hierFADMMGlobalStep_eq_inexactADMMGlobalStep`,
  `Papers.arxiv_2409_18796.hierF2ADMMGlobalStep_eq_inexactADMMGlobalStep`,
  `Papers.arxiv_2409_18796.hierFADMMCloudAgg_after_dualUpdate_eq`,
  `Papers.arxiv_2409_18796.tendsto_hierFADMMCloudAgg_of_tendsto_clusters`:
  Inexact top-layer ADMM formulation (Equation (24)), decomposition of `HierFADMM` and
  `HierF2ADMM` global iterations, two-step cloud aggregation identity, and cloud convergence.
* `Papers.arxiv_2409_18796.IsTopLayerKKT`,
  `Papers.arxiv_2409_18796.piStar_eq_neg_scaled_gradient_of_isTopLayerKKT`,
  `Papers.arxiv_2409_18796.gradient_intraSetAugLagrangian_wc_eq_zero_of_isTopLayerKKT`,
  `Papers.arxiv_2409_18796.intraSetObj_sub_gradient_inner_ge_of_firstOrderConvex`,
  `Papers.arxiv_2409_18796.globalObj_sub_ge_of_firstOrderConvex_of_isTopLayerKKT`,
  `Papers.arxiv_2409_18796.isGlobalMinimizer_of_isTopLayerKKT`,
  `Papers.arxiv_2409_18796.isTopConsensusSolution_of_isTopLayerKKT`,
  `Papers.arxiv_2409_18796.eq_wStar_of_isGlobalMinimizer_of_strongConvex`:
  First-order KKT stationarity for Problem (8), equilibrium stationarity, and global optimality.
* `Papers.arxiv_2409_18796.admmClusterLyapunov`, `Papers.arxiv_2409_18796.admmLyapunov`,
  `Papers.arxiv_2409_18796.admmClusterLyapunov_exact_step_sub`,
  `Papers.arxiv_2409_18796.admmLyapunov_exact_step_sub`,
  `Papers.arxiv_2409_18796.hierFADMMDualUpdate_add_error`,
  `Papers.arxiv_2409_18796.norm_sub_add_sigma_mul_norm_sub_le_sqrt_admmClusterLyapunov`,
  `Papers.arxiv_2409_18796.admmClusterLyapunov_inexact_step_sub_le`,
  `Papers.arxiv_2409_18796.admmLyapunov_inexact_step_le_sq`,
  `Papers.arxiv_2409_18796.sqrt_admmLyapunov_inexact_step_le`,
  `Papers.arxiv_2409_18796.hierFADMMDualUpdate_eq_neg_scaled_gradient_of_stationary`,
  `Papers.arxiv_2409_18796.inner_hierFADMMDualUpdate_sub_piStar_le_of_strongMonotone`,
  `Papers.arxiv_2409_18796.admmLyapunov_exact_step_le_of_strongMonotone`,
  `Papers.arxiv_2409_18796.inexactADMM_convergence_of_summable_error`:
  ADMM Lyapunov functions, exact one-step Lyapunov identities, inexact Lyapunov perturbation bounds,
  strong-monotonicity descent, and Eckstein–Yao summable-error convergence for Equation (24).
-/

@[expose] public section

namespace Papers.arxiv_2409_18796

open Finset Filter Topology InnerProductSpace
open scoped RealInnerProductSpace Gradient

variable {C : ℕ} {N : Fin C → ℕ} {E : Type*}

/-! ### Section VI, Equation (24): Inexact ADMM Formulation and Decomposition -/

section InexactADMM

variable [NormedAddCommGroup E]

/-- Additive inexactness error $\mathbf{e}_c^t = \mathbf{w}_c^{t+1} -
\mathbf{w}_{c,\mathrm{exact}}^{t+1}$ in Equation (24). -/
def inexactADMMError (WNext WExact : Fin C → E) (c : Fin C) : E := WNext c - WExact c

/-- Definitional expansion of `inexactADMMError`. -/
theorem inexactADMMError_def (WNext WExact : Fin C → E) (c : Fin C) :
    inexactADMMError WNext WExact c = WNext c - WExact c := rfl

/-- Adding `inexactADMMError WNext WExact c` to `WExact c` recovers `WNext c`. -/
@[simp] theorem exact_add_inexactADMMError (WNext WExact : Fin C → E) (c : Fin C) :
    WExact c + inexactADMMError WNext WExact c = WNext c := add_sub_cancel _ _

/-- The inexactness error at cluster $c$ vanishes iff $\mathbf{w}_c^{t+1} =
\mathbf{w}_{c,\mathrm{exact}}^{t+1}$. -/
theorem inexactADMMError_eq_zero_iff (WNext WExact : Fin C → E) (c : Fin C) :
    inexactADMMError WNext WExact c = 0 ↔ WNext c = WExact c := sub_eq_zero

/-- If $\mathbf{w}_{c,\mathrm{exact}}^{t+1} \to \mathbf{w}^*$ and $\mathbf{e}_c^t \to \mathbf{0}$,
then $\mathbf{w}_c^t$ satisfying $\mathbf{w}_c^{t+1} = \mathbf{w}_{c,\mathrm{exact}}^{t+1} +
\mathbf{e}_c^t$ converges to $\mathbf{w}^*$. -/
theorem tendsto_clusters_of_tendsto_exact_of_tendsto_error (W WExact e : ℕ → Fin C → E) (wStar : E)
    (hW : ∀ t c, W (t + 1) c = WExact t c + e t c)
    (hExact : ∀ c, Tendsto (fun t ↦ WExact t c) atTop (𝓝 wStar))
    (he : ∀ c, Tendsto (fun t ↦ e t c) atTop (𝓝 0)) (c : Fin C) :
    Tendsto (fun t ↦ W t c) atTop (𝓝 wStar) := by
  rw [← tendsto_add_atTop_iff_nat 1, (funext fun t ↦ hW t c : (fun t ↦ W (t + 1) c) = _),
    ← add_zero wStar]
  exact (hExact c).add (he c)

/-- When $\lim_{t \to \infty} \tau^t = \infty$ and the intra-set solver error after $k$ iterations
is bounded by $\varepsilon(k) \to 0$, the error $\mathbf{e}_c^t$ converges to $\mathbf{0}$. -/
theorem tendsto_error_zero_of_tendsto_schedule_atTop (τ : ℕ → ℕ) (ε : ℕ → ℝ) (e : ℕ → Fin C → E)
    (hτ : Tendsto τ atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (he : ∀ t c, ‖e t c‖ ≤ ε (τ t)) (c : Fin C) : Tendsto (fun t ↦ e t c) atTop (𝓝 0) :=
  squeeze_zero_norm (fun t ↦ he t c) (hε.comp hτ)

variable [InnerProductSpace ℝ E]

/-- One global iteration $t \mapsto t + 1$ of the top-layer inexact ADMM scheme (Equation (24)). -/
noncomputable def inexactADMMGlobalStep (σ : Fin C → ℝ) (W Pi WExact e : Fin C → E) :
    E × (Fin C → E) × (Fin C → E) :=
  let wNext := hierFADMMCloudAgg σ W Pi
  let WNext := fun c ↦ WExact c + e c
  (wNext, WNext, fun c ↦ hierFADMMDualUpdate σ c wNext (WNext c) (Pi c))

/-- Definitional expansion of `inexactADMMGlobalStep`. -/
theorem inexactADMMGlobalStep_def (σ : Fin C → ℝ) (W Pi WExact e : Fin C → E) :
    inexactADMMGlobalStep σ W Pi WExact e =
      let wNext := hierFADMMCloudAgg σ W Pi
      let WNext := fun c ↦ WExact c + e c
      (wNext, WNext, fun c ↦ hierFADMMDualUpdate σ c wNext (WNext c) (Pi c)) := rfl

section Decomposition

variable [CompleteSpace E]

/-- Equation (24) decomposition of `HierFADMM`: `hierFADMMGlobalStep` coincides with
`inexactADMMGlobalStep` with additive error `inexactADMMError`. -/
theorem hierFADMMGlobalStep_eq_inexactADMMGlobalStep
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (μ : ℝ) (L τ : ℕ) (W Pi WExact : Fin C → E) :
    hierFADMMGlobalStep D_kc f σ μ L τ W Pi =
      inexactADMMGlobalStep σ W Pi WExact
        (inexactADMMError (fun c ↦ hierFADMMIntraSetRollout D_kc f σ μ L τ c
          (hierFADMMCloudAgg σ W Pi) (Pi c) (hierFADMMCloudAgg σ W Pi)) WExact) := by
  simp only [hierFADMMGlobalStep_def, inexactADMMGlobalStep_def, exact_add_inexactADMMError]

/-- Equation (24) decomposition of `HierF2ADMM`: the top-layer components of `hierF2ADMMGlobalStep`
coincide with `inexactADMMGlobalStep` with additive error `inexactADMMError`. -/
theorem hierF2ADMMGlobalStep_eq_inexactADMMGlobalStep
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (σ_kc : ∀ c : Fin C, Fin (N c) → ℝ) (μ : ℝ) (L τ : ℕ)
    (W Pi WExact : Fin C → E) (Pi_client : ∀ c : Fin C, Fin (N c) → E) :
    let step := hierF2ADMMGlobalStep D_kc f σ σ_kc μ L τ W Pi Pi_client
    (step.1, step.2.1, step.2.2.1) =
      inexactADMMGlobalStep σ W Pi WExact
        (inexactADMMError (fun c ↦ (hierF2ADMMIntraSetRollout D_kc f σ σ_kc μ L τ c
          (hierFADMMCloudAgg σ W Pi) (Pi c) (hierFADMMCloudAgg σ W Pi) (Pi_client c)).1)
          WExact) := by
  simp only [hierF2ADMMGlobalStep_def, inexactADMMGlobalStep_def, exact_add_inexactADMMError]

end Decomposition

/-- Two-step cloud aggregation identity eliminating the dual multipliers: when
$\sum_{c=1}^{C} \sigma_c \neq 0$ and $\boldsymbol{\pi}_c^{t+1} =
\mathrm{hierFADMMDualUpdate}(\sigma, c, \mathbf{w}^{t+1}, \mathbf{w}_c^{t+1},
\boldsymbol{\pi}_c^t)$, $\mathbf{w}^{t+2} = \frac{1}{\sum_{c=1}^{C} \sigma_c}
\sum_{c=1}^{C} \sigma_c (2\mathbf{w}_c^{t+1} - \mathbf{w}_c^t)$. -/
theorem hierFADMMCloudAgg_after_dualUpdate_eq (σ : Fin C → ℝ) (hσ : ∑ c : Fin C, σ c ≠ 0)
    (W WNext Pi PiNext : Fin C → E) (hPi : ∀ c,
      PiNext c = hierFADMMDualUpdate σ c (hierFADMMCloudAgg σ W Pi) (WNext c) (Pi c)) :
    hierFADMMCloudAgg σ WNext PiNext =
      (1 / ∑ c : Fin C, σ c) • ∑ c : Fin C, σ c • ((2 : ℝ) • WNext c - W c) := by
  rw [hierFADMMCloudAgg_def]; congr 1; simp_rw [hPi]
  rw [Finset.sum_add_distrib, sum_hierFADMMDualUpdate_eq_sum_sigma_smul_sub σ hσ W WNext Pi,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [← smul_add, two_smul, add_sub_assoc]

omit [InnerProductSpace ℝ E] in
private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {u : ι → ℕ → E} {v : ι → E}
    (hu : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 (v i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, u i t) atTop (𝓝 (∑ i ∈ s, v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hu a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-- If the intra-set cluster sequences $\mathbf{w}_c^t$ converge to $\mathbf{w}^*$ for every
$c \in \mathcal{C}$ and the dual multipliers satisfy the top-layer ADMM dual update, then the cloud
aggregates $\mathbf{w}^{t+1} = \mathrm{hierFADMMCloudAgg}(\sigma, \mathbf{W}^t, \boldsymbol{\Pi}^t)$
also converge to $\mathbf{w}^*$. -/
theorem tendsto_hierFADMMCloudAgg_of_tendsto_clusters (σ : Fin C → ℝ)
    (hσ : ∑ c : Fin C, σ c ≠ 0) (W Pi : ℕ → Fin C → E) (wStar : E)
    (hPi : ∀ t c, Pi (t + 1) c =
      hierFADMMDualUpdate σ c (hierFADMMCloudAgg σ (W t) (Pi t)) (W (t + 1) c) (Pi t c))
    (hW : ∀ c, Tendsto (fun t ↦ W t c) atTop (𝓝 wStar)) :
    Tendsto (fun t ↦ hierFADMMCloudAgg σ (W t) (Pi t)) atTop (𝓝 wStar) := by
  rw [← tendsto_add_atTop_iff_nat 1, (funext fun t ↦
    hierFADMMCloudAgg_after_dualUpdate_eq σ hσ (W t) (W (t + 1)) (Pi t) (Pi (t + 1)) (hPi t) :
    (fun t ↦ hierFADMMCloudAgg σ (W (t + 1)) (Pi (t + 1))) = _)]
  have hlim : (1 / ∑ c : Fin C, σ c) • (∑ c : Fin C, σ c • ((2 : ℝ) • wStar - wStar)) = wStar := by
    have h2 : (2 : ℝ) • wStar - wStar = wStar := by rw [two_smul, add_sub_cancel_right]
    simp_rw [h2]; rw [← Finset.sum_smul, smul_smul, one_div_mul_cancel hσ, one_smul]
  rw [← hlim]
  refine Tendsto.const_smul (tendsto_sum_finset Finset.univ fun c _ ↦ ?_) (1 / ∑ c : Fin C, σ c)
  exact ((((tendsto_add_atTop_iff_nat 1).mpr (hW c)).const_smul (2 : ℝ)).sub (hW c)).const_smul
    (σ c)

end InexactADMM

/-! ### Top-Layer KKT Stationarity and Saddle-Point Optimality for Problem (8) -/

section KKTOptimality

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First-order KKT stationarity conditions for the top-layer consensus reformulation (Problem (8)):
$\sum_{c=1}^{C} \boldsymbol{\pi}_c^* = \mathbf{0}$ and
$\frac{D_c}{D} \nabla F_c(\mathbf{w}^*) + \boldsymbol{\pi}_c^* = \mathbf{0}$ for all $c$. -/
def IsTopLayerKKT (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (wStar : E) (PiStar : Fin C → E) : Prop :=
  (∑ c : Fin C, PiStar c = 0) ∧ ∀ c : Fin C,
    (clusterSize D_kc c / totalSize D_kc) • gradient (intraSetObj D_kc f c) wStar + PiStar c = 0

/-- Definitional expansion of `IsTopLayerKKT`. -/
theorem isTopLayerKKT_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (wStar : E) (PiStar : Fin C → E) :
    IsTopLayerKKT D_kc f wStar PiStar = ((∑ c : Fin C, PiStar c = 0) ∧ ∀ c : Fin C,
      (clusterSize D_kc c / totalSize D_kc) • gradient (intraSetObj D_kc f c) wStar +
        PiStar c = 0) := rfl

/-- Logical characterization of `IsTopLayerKKT`. -/
@[simp, grind =] theorem isTopLayerKKT_iff (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (wStar : E) (PiStar : Fin C → E) :
    IsTopLayerKKT D_kc f wStar PiStar ↔ (∑ c : Fin C, PiStar c = 0) ∧ ∀ c : Fin C,
      (clusterSize D_kc c / totalSize D_kc) • gradient (intraSetObj D_kc f c) wStar +
        PiStar c = 0 := Iff.rfl

/-- Under `IsTopLayerKKT`, $\boldsymbol{\pi}_c^* = -\frac{D_c}{D} \nabla F_c(\mathbf{w}^*)$. -/
theorem piStar_eq_neg_scaled_gradient_of_isTopLayerKKT
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    {wStar : E} {PiStar : Fin C → E} (hKKT : IsTopLayerKKT D_kc f wStar PiStar) (c : Fin C) :
    PiStar c = -((clusterSize D_kc c / totalSize D_kc) • gradient (intraSetObj D_kc f c) wStar) :=
  eq_neg_of_add_eq_zero_right (hKKT.2 c)

/-- At any top-layer KKT point $(\mathbf{w}^*, \boldsymbol{\Pi}^*)$, the Fréchet gradient of
$\mathbf{u} \mapsto \mathcal{L}_c(\mathbf{w}^*, \mathbf{u}, \boldsymbol{\pi}_c^*)$ vanishes at
$\mathbf{w}^*$. -/
theorem gradient_intraSetAugLagrangian_wc_eq_zero_of_isTopLayerKKT
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ)
    (c : Fin C) {wStar : E} {PiStar : Fin C → E} (hKKT : IsTopLayerKKT D_kc f wStar PiStar)
    (hf : ∀ k, DifferentiableAt ℝ (f c k) wStar) :
    gradient (fun u ↦ intraSetAugLagrangian D_kc f σ c wStar u (PiStar c)) wStar = 0 := by
  rw [gradient_intraSetAugLagrangian_wc D_kc f σ c wStar wStar (PiStar c) hf,
    sub_self, smul_zero, add_zero]
  exact hKKT.2 c

/-- First-order $\alpha$-strong convexity lower bound for the intra-set objective $F_c$. -/
theorem intraSetObj_sub_gradient_inner_ge_of_firstOrderConvex
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (c : Fin C) (α : ℝ) (wStar w : E) (hD_nonneg : ∀ k, 0 ≤ D_kc c k)
    (hDc : clusterSize D_kc c ≠ 0) (hf_diff : ∀ k, DifferentiableAt ℝ (f c k) wStar)
    (hf_conv : ∀ k, f c k w - f c k wStar - ⟪gradient (f c k) wStar, w - wStar⟫ ≥
      (α / 2) * ‖w - wStar‖ ^ 2) :
    intraSetObj D_kc f c w - intraSetObj D_kc f c wStar -
        ⟪gradient (intraSetObj D_kc f c) wStar, w - wStar⟫ ≥ (α / 2) * ‖w - wStar‖ ^ 2 := by
  have hDc_nonneg : 0 ≤ clusterSize D_kc c := clusterSize_nonneg D_kc c hD_nonneg
  have hdecomp : intraSetObj D_kc f c w - intraSetObj D_kc f c wStar -
      ⟪gradient (intraSetObj D_kc f c) wStar, w - wStar⟫ =
      ∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) *
        (f c k w - f c k wStar - ⟪gradient (f c k) wStar, w - wStar⟫) := by
    rw [intraSetObj_def, intraSetObj_def, gradient_intraSetObj D_kc f c wStar hf_diff,
      sum_inner, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left]; ring
  rw [hdecomp, ← one_mul ((α / 2) * ‖w - wStar‖ ^ 2), ← sum_client_weight_eq_one D_kc c hDc,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_left (hf_conv k) (div_nonneg (hD_nonneg k) hDc_nonneg)

/-- Under `IsTopLayerKKT` and first-order $\alpha$-strong convexity of the client objectives around
$\mathbf{w}^*$, $F(\mathbf{w}) - F(\mathbf{w}^*) \ge \frac{\alpha}{2} \|\mathbf{w} -
\mathbf{w}^*\|^2$ for all $\mathbf{w} \in E$. -/
theorem globalObj_sub_ge_of_firstOrderConvex_of_isTopLayerKKT
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (α : ℝ)
    {wStar : E} {PiStar : Fin C → E} (hKKT : IsTopLayerKKT D_kc f wStar PiStar)
    (hD_nonneg : ∀ c k, 0 ≤ D_kc c k) (hDc : ∀ c, clusterSize D_kc c ≠ 0) (hD : totalSize D_kc ≠ 0)
    (hf_diff : ∀ c k, DifferentiableAt ℝ (f c k) wStar)
    (hf_conv : ∀ c k w, f c k w - f c k wStar - ⟪gradient (f c k) wStar, w - wStar⟫ ≥
      (α / 2) * ‖w - wStar‖ ^ 2) (w : E) :
    globalObj D_kc f w - globalObj D_kc f wStar ≥ (α / 2) * ‖w - wStar‖ ^ 2 := by
  have htot_nonneg : 0 ≤ totalSize D_kc := totalSize_nonneg D_kc hD_nonneg
  have hsum_inner : ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) *
      ⟪gradient (intraSetObj D_kc f c) wStar, w - wStar⟫ = 0 := by
    have hterm : ∀ c : Fin C, (clusterSize D_kc c / totalSize D_kc) *
        ⟪gradient (intraSetObj D_kc f c) wStar, w - wStar⟫ = -⟪PiStar c, w - wStar⟫ := fun c ↦ by
      rw [← real_inner_smul_left, piStar_eq_neg_scaled_gradient_of_isTopLayerKKT D_kc f hKKT c,
        inner_neg_left, neg_neg]
    simp_rw [hterm]; rw [Finset.sum_neg_distrib, ← sum_inner, hKKT.1, inner_zero_left, neg_zero]
  have hdecomp : globalObj D_kc f w - globalObj D_kc f wStar =
      ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) *
        (intraSetObj D_kc f c w - intraSetObj D_kc f c wStar -
          ⟪gradient (intraSetObj D_kc f c) wStar, w - wStar⟫) := by
    rw [globalObj_def, globalObj_def, ← sub_zero (∑ c : Fin C, _ - _), ← hsum_inner,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hdecomp, ← one_mul ((α / 2) * ‖w - wStar‖ ^ 2), ← sum_cluster_weight_eq_one D_kc hD,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
    (intraSetObj_sub_gradient_inner_ge_of_firstOrderConvex D_kc f c α wStar w
      (hD_nonneg c) (hDc c) (hf_diff c) fun k ↦ hf_conv c k w)
    (div_nonneg (clusterSize_nonneg D_kc c (hD_nonneg c)) htot_nonneg)

/-- Any top-layer KKT point $\mathbf{w}^*$ of convex differentiable client objectives is a global
minimizer of the global objective $F$. -/
theorem isGlobalMinimizer_of_isTopLayerKKT
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    {wStar : E} {PiStar : Fin C → E} (hKKT : IsTopLayerKKT D_kc f wStar PiStar)
    (hD_nonneg : ∀ c k, 0 ≤ D_kc c k) (hDc : ∀ c, clusterSize D_kc c ≠ 0) (hD : totalSize D_kc ≠ 0)
    (hf_diff : ∀ c k, DifferentiableAt ℝ (f c k) wStar)
    (hf_conv : ∀ c k w, 0 ≤ f c k w - f c k wStar - ⟪gradient (f c k) wStar, w - wStar⟫) :
    IsGlobalMinimizer D_kc f wStar := by
  rw [isGlobalMinimizer_iff]; intro w
  have hge := globalObj_sub_ge_of_firstOrderConvex_of_isTopLayerKKT D_kc f 0 hKKT
    hD_nonneg hDc hD hf_diff (fun c k u ↦ by simpa using hf_conv c k u) w
  linarith

/-- Any top-layer KKT point $(\mathbf{w}^*, \boldsymbol{\Pi}^*)$ of convex differentiable client
objectives induces an optimal solution $(\mathbf{w}^*, c \mapsto \mathbf{w}^*)$ of Problem (8). -/
theorem isTopConsensusSolution_of_isTopLayerKKT
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    {wStar : E} {PiStar : Fin C → E} (hKKT : IsTopLayerKKT D_kc f wStar PiStar)
    (hD_nonneg : ∀ c k, 0 ≤ D_kc c k) (hDc : ∀ c, clusterSize D_kc c ≠ 0) (hD : totalSize D_kc ≠ 0)
    (hf_diff : ∀ c k, DifferentiableAt ℝ (f c k) wStar)
    (hf_conv : ∀ c k w, 0 ≤ f c k w - f c k wStar - ⟪gradient (f c k) wStar, w - wStar⟫) :
    IsTopConsensusSolution D_kc f wStar (fun _ ↦ wStar) := by
  rw [isTopConsensusSolution_iff_isGlobalMinimizer]
  exact ⟨fun _ ↦ rfl, isGlobalMinimizer_of_isTopLayerKKT D_kc f hKKT hD_nonneg hDc hD hf_diff
    hf_conv⟩

/-- Under first-order $\alpha$-strong convexity ($\alpha > 0$) and `IsTopLayerKKT`, $\mathbf{w}^*$
is the unique global minimizer of $F$. -/
theorem eq_wStar_of_isGlobalMinimizer_of_strongConvex
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (α : ℝ) (hα : 0 < α)
    {wStar w : E} {PiStar : Fin C → E} (hKKT : IsTopLayerKKT D_kc f wStar PiStar)
    (hD_nonneg : ∀ c k, 0 ≤ D_kc c k) (hDc : ∀ c, clusterSize D_kc c ≠ 0) (hD : totalSize D_kc ≠ 0)
    (hf_diff : ∀ c k, DifferentiableAt ℝ (f c k) wStar)
    (hf_conv : ∀ c k u, f c k u - f c k wStar - ⟪gradient (f c k) wStar, u - wStar⟫ ≥
      (α / 2) * ‖u - wStar‖ ^ 2) (hMin : IsGlobalMinimizer D_kc f w) : w = wStar := by
  have hge := globalObj_sub_ge_of_firstOrderConvex_of_isTopLayerKKT D_kc f α hKKT
    hD_nonneg hDc hD hf_diff hf_conv w
  have hle := (isGlobalMinimizer_iff D_kc f w).mp hMin wStar
  have hsq : ‖w - wStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (half_pos hα)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

end KKTOptimality

/-! ### Multi-Cluster ADMM Variational / Lyapunov Theory and Repaired Proposition 1 -/

section LyapunovTheory

variable [NormedAddCommGroup E]

/-- Per-cluster ADMM Lyapunov function
$V_c(\mathbf{w}_c, \boldsymbol{\pi}_c) = \frac{1}{\sigma_c} \|\boldsymbol{\pi}_c -
\boldsymbol{\pi}_c^*\|^2 + \sigma_c \|\mathbf{w}_c - \mathbf{w}^*\|^2$. -/
noncomputable def admmClusterLyapunov (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E)
    (c : Fin C) (w_c π_c : E) : ℝ :=
  (1 / σ c) * ‖π_c - PiStar c‖ ^ 2 + σ c * ‖w_c - wStar‖ ^ 2

/-- Definitional expansion of `admmClusterLyapunov`. -/
theorem admmClusterLyapunov_def (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E)
    (c : Fin C) (w_c π_c : E) : admmClusterLyapunov σ wStar PiStar c w_c π_c =
      (1 / σ c) * ‖π_c - PiStar c‖ ^ 2 + σ c * ‖w_c - wStar‖ ^ 2 := rfl

/-- At the KKT equilibrium $(\mathbf{w}^*, \boldsymbol{\pi}_c^*)$, `admmClusterLyapunov`
vanishes. -/
@[simp] theorem admmClusterLyapunov_self (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E)
    (c : Fin C) : admmClusterLyapunov σ wStar PiStar c wStar (PiStar c) = 0 := by
  simp [admmClusterLyapunov_def]

/-- For $\sigma_c > 0$, `admmClusterLyapunov` is non-negative. -/
theorem admmClusterLyapunov_nonneg (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E)
    (c : Fin C) (hσc : 0 < σ c) (w_c π_c : E) :
    0 ≤ admmClusterLyapunov σ wStar PiStar c w_c π_c := by rw [admmClusterLyapunov_def]; positivity

/-- For $\sigma_c > 0$, `admmClusterLyapunov` vanishes iff $\mathbf{w}_c = \mathbf{w}^*$ and
$\boldsymbol{\pi}_c = \boldsymbol{\pi}_c^*$. -/
theorem admmClusterLyapunov_eq_zero_iff (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E)
    (c : Fin C) (hσc : 0 < σ c) (w_c π_c : E) :
    admmClusterLyapunov σ wStar PiStar c w_c π_c = 0 ↔ w_c = wStar ∧ π_c = PiStar c := by
  constructor
  · intro h; rw [admmClusterLyapunov_def] at h
    have h1 : 0 ≤ (1 / σ c) * ‖π_c - PiStar c‖ ^ 2 := by positivity
    have h2 : 0 ≤ σ c * ‖w_c - wStar‖ ^ 2 := by positivity
    have hw_sq : ‖w_c - wStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hσc
    have hpi_sq : ‖π_c - PiStar c‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) (one_div_pos.mpr hσc)
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hw_sq (sq_nonneg _)))),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hpi_sq (sq_nonneg _))))⟩
  · rintro ⟨rfl, rfl⟩; exact admmClusterLyapunov_self σ w_c PiStar c

/-- Global top-layer ADMM Lyapunov function
$V(\mathbf{W}, \boldsymbol{\Pi}) = \sum_{c=1}^{C} V_c(\mathbf{w}_c, \boldsymbol{\pi}_c)$. -/
noncomputable def admmLyapunov (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E)
    (W Pi : Fin C → E) : ℝ := ∑ c : Fin C, admmClusterLyapunov σ wStar PiStar c (W c) (Pi c)

/-- Definitional expansion of `admmLyapunov`. -/
theorem admmLyapunov_def (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E) (W Pi : Fin C → E) :
    admmLyapunov σ wStar PiStar W Pi =
      ∑ c : Fin C, admmClusterLyapunov σ wStar PiStar c (W c) (Pi c) := rfl

/-- At the global KKT equilibrium $(c \mapsto \mathbf{w}^*, \boldsymbol{\Pi}^*)$, `admmLyapunov`
vanishes. -/
@[simp] theorem admmLyapunov_self (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E) :
    admmLyapunov σ wStar PiStar (fun _ ↦ wStar) PiStar = 0 := by simp [admmLyapunov_def]

/-- Under positive penalty parameters $\sigma_c > 0$, `admmLyapunov` is non-negative. -/
theorem admmLyapunov_nonneg (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E)
    (hσ : ∀ c, 0 < σ c) (W Pi : Fin C → E) : 0 ≤ admmLyapunov σ wStar PiStar W Pi :=
  Finset.sum_nonneg fun c _ ↦ admmClusterLyapunov_nonneg σ wStar PiStar c (hσ c) (W c) (Pi c)

/-- Under positive penalty parameters $\sigma_c > 0$, `admmLyapunov` vanishes iff
$\mathbf{w}_c = \mathbf{w}^*$ and $\boldsymbol{\pi}_c = \boldsymbol{\pi}_c^*$ for all $c$. -/
theorem admmLyapunov_eq_zero_iff (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E)
    (hσ : ∀ c, 0 < σ c) (W Pi : Fin C → E) : admmLyapunov σ wStar PiStar W Pi = 0 ↔
      (∀ c, W c = wStar) ∧ (∀ c, Pi c = PiStar c) := by
  rw [admmLyapunov_def, Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
    admmClusterLyapunov_nonneg σ wStar PiStar c (hσ c) (W c) (Pi c)]
  refine ⟨fun h ↦ ⟨fun c ↦ ((admmClusterLyapunov_eq_zero_iff σ wStar PiStar c (hσ c) (W c)
    (Pi c)).mp (h c (Finset.mem_univ c))).1, fun c ↦ ((admmClusterLyapunov_eq_zero_iff σ wStar
    PiStar c (hσ c) (W c) (Pi c)).mp (h c (Finset.mem_univ c))).2⟩,
    fun ⟨hW, hPi⟩ c _ ↦ (admmClusterLyapunov_eq_zero_iff σ wStar PiStar c (hσ c) (W c)
      (Pi c)).mpr ⟨hW c, hPi c⟩⟩

variable [InnerProductSpace ℝ E]

private theorem norm_smul_sq_real (a : ℝ) (u : E) : ‖a • u‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]; ring

/-- Exact single-cluster one-step ADMM Lyapunov algebraic identity. -/
theorem admmClusterLyapunov_exact_step_sub (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E)
    (c : Fin C) (hσc : σ c ≠ 0) (wNext w_c wExact π_c : E) :
    let πExact := hierFADMMDualUpdate σ c wNext wExact π_c
    admmClusterLyapunov σ wStar PiStar c wExact πExact -
        admmClusterLyapunov σ wStar PiStar c w_c π_c =
      2 * ⟪πExact - PiStar c, wExact - wStar⟫ - σ c * ‖w_c - wNext‖ ^ 2 -
        2 * ⟪π_c + σ c • (w_c - wNext) - PiStar c, wNext - wStar⟫ := by
  intro πExact; rw [admmClusterLyapunov_def, admmClusterLyapunov_def]
  have hpi_sub : π_c - PiStar c = (πExact - PiStar c) - σ c • (wExact - wNext) := by
    dsimp [πExact]; rw [hierFADMMDualUpdate_def]; abel
  have hpi_norm : ‖π_c - PiStar c‖ ^ 2 =
      ‖πExact - PiStar c‖ ^ 2 - 2 * σ c * ⟪πExact - PiStar c, wExact - wNext⟫ +
        (σ c) ^ 2 * ‖wExact - wNext‖ ^ 2 := by
    rw [hpi_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul_sq_real]; ring
  have hpi_div : (1 / σ c) * ‖πExact - PiStar c‖ ^ 2 - (1 / σ c) * ‖π_c - PiStar c‖ ^ 2 =
      2 * ⟪πExact - PiStar c, wExact - wNext⟫ - σ c * ‖wExact - wNext‖ ^ 2 := by
    rw [hpi_norm]; field_simp [hσc]; ring
  have hsplit1 : wExact - wNext = (wExact - wStar) - (wNext - wStar) := by abel
  have hinner1 : ⟪πExact - PiStar c, wExact - wNext⟫ =
      ⟪πExact - PiStar c, wExact - wStar⟫ - ⟪πExact - PiStar c, wNext - wStar⟫ := by
    rw [hsplit1, inner_sub_right]
  have hsplit2 : πExact - PiStar c =
      (π_c + σ c • (w_c - wNext) - PiStar c) + σ c • ((wExact - wNext) - (w_c - wNext)) := by
    dsimp [πExact]; rw [hierFADMMDualUpdate_def]; simp only [smul_sub]; abel
  have hinner2 : ⟪πExact - PiStar c, wNext - wStar⟫ =
      ⟪π_c + σ c • (w_c - wNext) - PiStar c, wNext - wStar⟫ +
        σ c * ⟪wExact - wNext, wNext - wStar⟫ - σ c * ⟪w_c - wNext, wNext - wStar⟫ := by
    have hsub_inner : ⟪(wExact - wNext) - (w_c - wNext), wNext - wStar⟫ =
        ⟪wExact - wNext, wNext - wStar⟫ - ⟪w_c - wNext, wNext - wStar⟫ := inner_sub_left _ _ _
    rw [hsplit2, inner_add_left, real_inner_smul_left, hsub_inner]; ring
  have hw1 : wExact - wStar = (wExact - wNext) + (wNext - wStar) := by abel
  have hw2 : w_c - wStar = (w_c - wNext) + (wNext - wStar) := by abel
  have hnorm_diff : σ c * ‖wExact - wStar‖ ^ 2 - σ c * ‖w_c - wStar‖ ^ 2 =
      σ c * ‖wExact - wNext‖ ^ 2 - σ c * ‖w_c - wNext‖ ^ 2 +
        2 * σ c * ⟪wExact - wNext, wNext - wStar⟫ - 2 * σ c * ⟪w_c - wNext, wNext - wStar⟫ := by
    rw [hw1, hw2, norm_add_sq_real, norm_add_sq_real]; ring
  linarith [hpi_div, hinner1, hinner2, hnorm_diff]

/-- Exact global one-step ADMM Lyapunov algebraic identity: when $\mathbf{w}^{t+1} =
\mathrm{hierFADMMCloudAgg}(\sigma, \mathbf{W}^t, \boldsymbol{\Pi}^t)$,
$\sigma_c \neq 0$ for all $c$, $\sum_{c=1}^{C} \sigma_c \neq 0$, and
$\sum_{c=1}^{C} \boldsymbol{\pi}_c^* = \mathbf{0}$, the cloud-stationarity cross-terms cancel. -/
theorem admmLyapunov_exact_step_sub (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E)
    (hσc : ∀ c, σ c ≠ 0) (hσ : ∑ c : Fin C, σ c ≠ 0)
    (hPiStar : ∑ c : Fin C, PiStar c = 0) (W Pi WExact : Fin C → E) :
    admmLyapunov σ wStar PiStar WExact
        (fun c ↦ hierFADMMDualUpdate σ c (hierFADMMCloudAgg σ W Pi) (WExact c) (Pi c)) -
        admmLyapunov σ wStar PiStar W Pi =
      2 * ∑ c : Fin C,
          ⟪hierFADMMDualUpdate σ c (hierFADMMCloudAgg σ W Pi) (WExact c) (Pi c) - PiStar c,
            WExact c - wStar⟫ - ∑ c : Fin C, σ c * ‖W c - hierFADMMCloudAgg σ W Pi‖ ^ 2 := by
  rw [admmLyapunov_def, admmLyapunov_def, ← Finset.sum_sub_distrib]
  simp_rw [admmClusterLyapunov_exact_step_sub σ wStar PiStar _ (hσc _)
    (hierFADMMCloudAgg σ W Pi) (W _) (WExact _) (Pi _)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← sum_inner, Finset.sum_sub_distrib, sum_pi_add_sigma_smul_sub_eq_zero σ hσ W Pi,
    hPiStar, sub_self, inner_zero_left, mul_zero, sub_zero]

/-- Under an additive primal inexactness error $\mathbf{w}_c = \mathbf{w}_{c,\mathrm{exact}} +
\mathbf{e}_c$, the top-layer dual update decomposes as $\boldsymbol{\pi}_c^{t+1} =
\boldsymbol{\pi}_{c,\mathrm{exact}}^{t+1} + \sigma_c \mathbf{e}_c$. -/
theorem hierFADMMDualUpdate_add_error (σ : Fin C → ℝ) (c : Fin C) (wNext wExact e_c π_c : E) :
    hierFADMMDualUpdate σ c wNext (wExact + e_c) π_c =
      hierFADMMDualUpdate σ c wNext wExact π_c + σ c • e_c := by
  rw [hierFADMMDualUpdate_def, hierFADMMDualUpdate_def]; simp only [smul_sub, smul_add]; abel

omit [InnerProductSpace ℝ E] in
/-- Single-cluster Lyapunov bound on the dual error $\|\boldsymbol{\pi}_c - \boldsymbol{\pi}_c^*\|$
and scaled primal error $\sigma_c \|\mathbf{w}_c - \mathbf{w}^*\|$. -/
theorem norm_sub_add_sigma_mul_norm_sub_le_sqrt_admmClusterLyapunov
    (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E) (c : Fin C) (hσc : 0 < σ c) (w_c π_c : E) :
    ‖π_c - PiStar c‖ + σ c * ‖w_c - wStar‖ ≤
      2 * Real.sqrt (σ c) * Real.sqrt (admmClusterLyapunov σ wStar PiStar c w_c π_c) := by
  set Vc := admmClusterLyapunov σ wStar PiStar c w_c π_c
  have hpi_sq : ‖π_c - PiStar c‖ ^ 2 ≤ σ c * Vc := by
    have h1 : (1 / σ c) * ‖π_c - PiStar c‖ ^ 2 ≤ Vc := by
      dsimp [Vc]; rw [admmClusterLyapunov_def]
      linarith [mul_nonneg hσc.le (sq_nonneg ‖w_c - wStar‖)]
    have h2 := mul_le_mul_of_nonneg_left h1 hσc.le
    rwa [← mul_assoc, mul_one_div_cancel hσc.ne', one_mul] at h2
  have hw_sq : (σ c * ‖w_c - wStar‖) ^ 2 ≤ σ c * Vc := by
    have h1 : σ c * ‖w_c - wStar‖ ^ 2 ≤ Vc := by
      dsimp [Vc]; rw [admmClusterLyapunov_def]
      linarith [mul_nonneg (one_div_pos.mpr hσc).le (sq_nonneg ‖π_c - PiStar c‖)]
    have h2 := mul_le_mul_of_nonneg_left h1 hσc.le
    linarith [show (σ c * ‖w_c - wStar‖) ^ 2 = σ c * (σ c * ‖w_c - wStar‖ ^ 2) by ring]
  have hpi : ‖π_c - PiStar c‖ ≤ Real.sqrt (σ c) * Real.sqrt Vc := by
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hσc.le] using Real.sqrt_le_sqrt hpi_sq
  have hw : σ c * ‖w_c - wStar‖ ≤ Real.sqrt (σ c) * Real.sqrt Vc := by
    simpa [Real.sqrt_sq (mul_nonneg hσc.le (norm_nonneg _)), Real.sqrt_mul hσc.le] using
      Real.sqrt_le_sqrt hw_sq
  linarith

/-- Single-cluster one-step inexact ADMM Lyapunov perturbation bound under primal error
$\mathbf{e}_c$ and induced dual error $\sigma_c \mathbf{e}_c$. -/
theorem admmClusterLyapunov_inexact_step_sub_le (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E)
    (c : Fin C) (hσc : 0 < σ c) (wExact πExact e_c : E) :
    admmClusterLyapunov σ wStar PiStar c (wExact + e_c) (πExact + σ c • e_c) -
        admmClusterLyapunov σ wStar PiStar c wExact πExact ≤
      2 * Real.sqrt (admmClusterLyapunov σ wStar PiStar c wExact πExact) *
          (2 * Real.sqrt (σ c) * ‖e_c‖) + (2 * Real.sqrt (σ c) * ‖e_c‖) ^ 2 := by
  set Vc := admmClusterLyapunov σ wStar PiStar c wExact πExact
  have hpi_eq : πExact + σ c • e_c - PiStar c = (πExact - PiStar c) + σ c • e_c := by abel
  have hw_eq : wExact + e_c - wStar = (wExact - wStar) + e_c := by abel
  have hpi_inner : ⟪πExact - PiStar c, σ c • e_c⟫ ≤ σ c * (‖πExact - PiStar c‖ * ‖e_c‖) := by
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hσc.le
  have hw_inner : ⟪wExact - wStar, e_c⟫ ≤ ‖wExact - wStar‖ * ‖e_c‖ := real_inner_le_norm _ _
  have hdiff : admmClusterLyapunov σ wStar PiStar c (wExact + e_c) (πExact + σ c • e_c) - Vc =
      (1 / σ c) * (2 * ⟪πExact - PiStar c, σ c • e_c⟫ + (σ c) ^ 2 * ‖e_c‖ ^ 2) +
        σ c * (2 * ⟪wExact - wStar, e_c⟫ + ‖e_c‖ ^ 2) := by
    dsimp [Vc]; rw [admmClusterLyapunov_def, admmClusterLyapunov_def, hpi_eq, hw_eq,
      norm_add_sq_real, norm_add_sq_real, norm_smul_sq_real]; ring
  have hstep1 : admmClusterLyapunov σ wStar PiStar c (wExact + e_c) (πExact + σ c • e_c) - Vc ≤
      2 * (‖πExact - PiStar c‖ + σ c * ‖wExact - wStar‖) * ‖e_c‖ + 2 * σ c * ‖e_c‖ ^ 2 := by
    have h1 : (1 / σ c) * (2 * ⟪πExact - PiStar c, σ c • e_c⟫ + (σ c) ^ 2 * ‖e_c‖ ^ 2) ≤
        2 * ‖πExact - PiStar c‖ * ‖e_c‖ + σ c * ‖e_c‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left hpi_inner zero_le_two) ((σ c) ^ 2 * ‖e_c‖ ^ 2))
        (one_div_pos.mpr hσc).le
      have hring :
          (1 / σ c) * (2 * (σ c * (‖πExact - PiStar c‖ * ‖e_c‖)) + (σ c) ^ 2 * ‖e_c‖ ^ 2) =
          2 * ‖πExact - PiStar c‖ * ‖e_c‖ + σ c * ‖e_c‖ ^ 2 := by field_simp [hσc.ne']
      linarith
    have h2 : σ c * (2 * ⟪wExact - wStar, e_c⟫ + ‖e_c‖ ^ 2) ≤
        2 * (σ c * ‖wExact - wStar‖) * ‖e_c‖ + σ c * ‖e_c‖ ^ 2 := by
      nlinarith [hσc.le, hw_inner]
    linarith
  have hbound := mul_le_mul_of_nonneg_right
    (norm_sub_add_sigma_mul_norm_sub_le_sqrt_admmClusterLyapunov σ wStar PiStar c hσc wExact
      πExact) (norm_nonneg e_c)
  have hprod : 2 * ((2 * Real.sqrt (σ c) * Real.sqrt Vc) * ‖e_c‖) =
      2 * Real.sqrt Vc * (2 * Real.sqrt (σ c) * ‖e_c‖) := by ring
  have hsq : (2 * Real.sqrt (σ c) * ‖e_c‖) ^ 2 = 4 * σ c * ‖e_c‖ ^ 2 := by
    calc (2 * Real.sqrt (σ c) * ‖e_c‖) ^ 2 = 4 * Real.sqrt (σ c) ^ 2 * ‖e_c‖ ^ 2 := by ring
      _ = 4 * σ c * ‖e_c‖ ^ 2 := by rw [Real.sq_sqrt hσc.le]
  have hnonneg : 0 ≤ σ c * ‖e_c‖ ^ 2 := mul_nonneg hσc.le (sq_nonneg _)
  linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s' hxs ih =>
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs]
    have hx : 0 ≤ a x := ha x (Finset.mem_insert_self x s')
    have hs' : 0 ≤ ∑ i ∈ s', a i :=
      Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hih : ∑ i ∈ s', a i ^ 2 ≤ (∑ i ∈ s', a i) ^ 2 :=
      ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Global one-step inexact ADMM Lyapunov perturbation bound: for $\mathbf{w}_c^{t+1} =
\mathbf{w}_{c,\mathrm{exact}}^{t+1} + \mathbf{e}_c^t$ and $\boldsymbol{\pi}_c^{t+1} =
\boldsymbol{\pi}_{c,\mathrm{exact}}^{t+1} + \sigma_c \mathbf{e}_c^t$,
$V(\mathbf{W}^{t+1}, \boldsymbol{\Pi}^{t+1}) \le V_{\mathrm{exact}} + 2\sqrt{V_{\mathrm{exact}}}\,R
+ R^2 = (\sqrt{V_{\mathrm{exact}}} + R)^2$, where $R = \sum_{c=1}^{C} 2\sqrt{\sigma_c}
\|\mathbf{e}_c^t\|$. -/
theorem admmLyapunov_inexact_step_le_sq (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E)
    (hσ : ∀ c, 0 < σ c) (WExact PiExact e : Fin C → E) :
    admmLyapunov σ wStar PiStar (fun c ↦ WExact c + e c) (fun c ↦ PiExact c + σ c • e c) ≤
      admmLyapunov σ wStar PiStar WExact PiExact +
        2 * Real.sqrt (admmLyapunov σ wStar PiStar WExact PiExact) *
          (∑ c : Fin C, 2 * Real.sqrt (σ c) * ‖e c‖) +
        (∑ c : Fin C, 2 * Real.sqrt (σ c) * ‖e c‖) ^ 2 := by
  set V := admmLyapunov σ wStar PiStar WExact PiExact
  set a : Fin C → ℝ := fun c ↦ 2 * Real.sqrt (σ c) * ‖e c‖
  have ha_nonneg : ∀ c, 0 ≤ a c := fun c ↦ by dsimp [a]; positivity
  have hcluster : ∀ c : Fin C,
      admmClusterLyapunov σ wStar PiStar c (WExact c + e c) (PiExact c + σ c • e c) -
        admmClusterLyapunov σ wStar PiStar c (WExact c) (PiExact c) ≤
      2 * Real.sqrt V * a c + a c ^ 2 := fun c ↦ by
    have h1 := admmClusterLyapunov_inexact_step_sub_le σ wStar PiStar c (hσ c)
      (WExact c) (PiExact c) (e c)
    have hVc_le : admmClusterLyapunov σ wStar PiStar c (WExact c) (PiExact c) ≤ V :=
      Finset.single_le_sum
        (f := fun c' ↦ admmClusterLyapunov σ wStar PiStar c' (WExact c') (PiExact c'))
        (fun c' _ ↦ admmClusterLyapunov_nonneg σ wStar PiStar c' (hσ c') (WExact c') (PiExact c'))
        (Finset.mem_univ c)
    have h2 : 2 * Real.sqrt (admmClusterLyapunov σ wStar PiStar c (WExact c) (PiExact c)) * a c ≤
        2 * Real.sqrt V * a c :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVc_le) zero_le_two) (ha_nonneg c)
    linarith
  have hsum : admmLyapunov σ wStar PiStar (fun c ↦ WExact c + e c)
      (fun c ↦ PiExact c + σ c • e c) - V ≤
      2 * Real.sqrt V * (∑ c : Fin C, a c) + ∑ c : Fin C, a c ^ 2 := by
    rw [admmLyapunov_def, show V = ∑ c : Fin C,
      admmClusterLyapunov σ wStar PiStar c (WExact c) (PiExact c) from rfl,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ ↦ hcluster c
  have hsq := sum_sq_le_sq_sum Finset.univ a fun c _ ↦ ha_nonneg c
  linarith

/-- Square-root form of the global one-step inexact ADMM Lyapunov perturbation bound:
$\sqrt{V(\mathbf{W}^{t+1}, \boldsymbol{\Pi}^{t+1})} \le
\sqrt{V(\mathbf{W}_{\mathrm{exact}}^{t+1}, \boldsymbol{\Pi}_{\mathrm{exact}}^{t+1})} +
\sum_{c=1}^{C} 2\sqrt{\sigma_c}\|\mathbf{e}_c^t\|$. -/
theorem sqrt_admmLyapunov_inexact_step_le (σ : Fin C → ℝ) (wStar : E) (PiStar : Fin C → E)
    (hσ : ∀ c, 0 < σ c) (WExact PiExact e : Fin C → E) :
    Real.sqrt (admmLyapunov σ wStar PiStar
        (fun c ↦ WExact c + e c) (fun c ↦ PiExact c + σ c • e c)) ≤
      Real.sqrt (admmLyapunov σ wStar PiStar WExact PiExact) +
        ∑ c : Fin C, 2 * Real.sqrt (σ c) * ‖e c‖ := by
  set V := admmLyapunov σ wStar PiStar WExact PiExact
  set R := ∑ c : Fin C, 2 * Real.sqrt (σ c) * ‖e c‖
  have hV : 0 ≤ V := admmLyapunov_nonneg σ wStar PiStar hσ WExact PiExact
  have hR : 0 ≤ R := Finset.sum_nonneg fun c _ ↦ by positivity
  have hle : admmLyapunov σ wStar PiStar
      (fun c ↦ WExact c + e c) (fun c ↦ PiExact c + σ c • e c) ≤ (Real.sqrt V + R) ^ 2 := by
    have h1 := admmLyapunov_inexact_step_le_sq σ wStar PiStar hσ WExact PiExact e
    have h2 : (Real.sqrt V + R) ^ 2 = V + 2 * Real.sqrt V * R + R ^ 2 := by
      calc (Real.sqrt V + R) ^ 2 = Real.sqrt V ^ 2 + 2 * Real.sqrt V * R + R ^ 2 := by ring
        _ = V + 2 * Real.sqrt V * R + R ^ 2 := by rw [Real.sq_sqrt hV]
    linarith
  simpa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg V) hR)] using Real.sqrt_le_sqrt hle

section SubproblemStationarity

variable [CompleteSpace E]

/-- If $\mathbf{w}_{c,\mathrm{exact}}$ is a first-order stationary point of
$\mathbf{u} \mapsto \mathcal{L}_c(\mathbf{w}_{\mathrm{next}}, \mathbf{u}, \boldsymbol{\pi}_c)$,
then $\boldsymbol{\pi}_{c,\mathrm{exact}} =
-\frac{D_c}{D} \nabla F_c(\mathbf{w}_{c,\mathrm{exact}})$. -/
theorem hierFADMMDualUpdate_eq_neg_scaled_gradient_of_stationary
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (c : Fin C) (wNext wExact π_c : E)
    (hf : ∀ k, DifferentiableAt ℝ (f c k) wExact)
    (hStat : gradient (fun u ↦ intraSetAugLagrangian D_kc f σ c wNext u π_c) wExact = 0) :
    hierFADMMDualUpdate σ c wNext wExact π_c =
      -((clusterSize D_kc c / totalSize D_kc) • gradient (intraSetObj D_kc f c) wExact) := by
  rw [gradient_intraSetAugLagrangian_wc D_kc f σ c wNext wExact π_c hf, add_assoc,
    ← hierFADMMDualUpdate_def] at hStat
  exact eq_neg_of_add_eq_zero_right hStat

/-- Under exact subproblem stationarity at $\mathbf{w}_{c,\mathrm{exact}}$, `IsTopLayerKKT` at
$(\mathbf{w}^*, \boldsymbol{\Pi}^*)$, and $\alpha$-strong monotonicity of the client gradients at
cluster $c$, $\langle \boldsymbol{\pi}_{c,\mathrm{exact}} - \boldsymbol{\pi}_c^*,
\mathbf{w}_{c,\mathrm{exact}} - \mathbf{w}^* \rangle \le
-\alpha \frac{D_c}{D} \|\mathbf{w}_{c,\mathrm{exact}} - \mathbf{w}^*\|^2$. -/
theorem inner_hierFADMMDualUpdate_sub_piStar_le_of_strongMonotone
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (c : Fin C) (α : ℝ) {wStar : E} {PiStar : Fin C → E}
    (hKKT : IsTopLayerKKT D_kc f wStar PiStar)
    (hD_nonneg : ∀ k, 0 ≤ D_kc c k) (hDc : clusterSize D_kc c ≠ 0)
    (htot_nonneg : 0 ≤ totalSize D_kc) (wNext wExact π_c : E)
    (hf_star : ∀ k, DifferentiableAt ℝ (f c k) wStar)
    (hf_exact : ∀ k, DifferentiableAt ℝ (f c k) wExact)
    (hStat : gradient (fun u ↦ intraSetAugLagrangian D_kc f σ c wNext u π_c) wExact = 0)
    (hMono : ∀ k, ⟪gradient (f c k) wExact - gradient (f c k) wStar, wExact - wStar⟫ ≥
      α * ‖wExact - wStar‖ ^ 2) :
    ⟪hierFADMMDualUpdate σ c wNext wExact π_c - PiStar c, wExact - wStar⟫ ≤
      -(α * (clusterSize D_kc c / totalSize D_kc) * ‖wExact - wStar‖ ^ 2) := by
  have hDc_nonneg : 0 ≤ clusterSize D_kc c := clusterSize_nonneg D_kc c hD_nonneg
  have hpiExact := hierFADMMDualUpdate_eq_neg_scaled_gradient_of_stationary D_kc f σ c
    wNext wExact π_c hf_exact hStat
  have hpiStar := piStar_eq_neg_scaled_gradient_of_isTopLayerKKT D_kc f hKKT c
  have hdiff : hierFADMMDualUpdate σ c wNext wExact π_c - PiStar c =
      -((clusterSize D_kc c / totalSize D_kc) •
        (gradient (intraSetObj D_kc f c) wExact - gradient (intraSetObj D_kc f c) wStar)) := by
    rw [hpiExact, hpiStar, smul_sub]; abel
  have hgrad_inner :
      ⟪gradient (intraSetObj D_kc f c) wExact - gradient (intraSetObj D_kc f c) wStar,
        wExact - wStar⟫ ≥ α * ‖wExact - wStar‖ ^ 2 := by
    rw [gradient_intraSetObj D_kc f c wExact hf_exact,
      gradient_intraSetObj D_kc f c wStar hf_star, ← Finset.sum_sub_distrib, sum_inner]
    have hsum : ∑ k : Fin (N c), ⟪(D_kc c k / clusterSize D_kc c) • gradient (f c k) wExact -
        (D_kc c k / clusterSize D_kc c) • gradient (f c k) wStar, wExact - wStar⟫ =
        ∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) *
          ⟪gradient (f c k) wExact - gradient (f c k) wStar, wExact - wStar⟫ :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub, real_inner_smul_left]
    rw [hsum, ← one_mul (α * ‖wExact - wStar‖ ^ 2), ← sum_client_weight_eq_one D_kc c hDc,
      Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hMono k) (div_nonneg (hD_nonneg k) hDc_nonneg)
  rw [hdiff, inner_neg_left, real_inner_smul_left, neg_le_neg_iff]
  have hmul := mul_le_mul_of_nonneg_left hgrad_inner (div_nonneg hDc_nonneg htot_nonneg)
  linarith

/-- One-step exact ADMM Lyapunov descent inequality under $\alpha$-strong monotonicity of the client
gradients. -/
theorem admmLyapunov_exact_step_le_of_strongMonotone
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (α : ℝ) {wStar : E} {PiStar : Fin C → E}
    (hKKT : IsTopLayerKKT D_kc f wStar PiStar)
    (hσc : ∀ c, σ c ≠ 0) (hσ : ∑ c : Fin C, σ c ≠ 0) (hD_nonneg : ∀ c k, 0 ≤ D_kc c k)
    (hDc : ∀ c, clusterSize D_kc c ≠ 0) (W Pi WExact : Fin C → E)
    (hf_star : ∀ c k, DifferentiableAt ℝ (f c k) wStar)
    (hf_exact : ∀ c k, DifferentiableAt ℝ (f c k) (WExact c))
    (hStat : ∀ c, gradient (fun u ↦ intraSetAugLagrangian D_kc f σ c
      (hierFADMMCloudAgg σ W Pi) u (Pi c)) (WExact c) = 0)
    (hMono : ∀ c k, ⟪gradient (f c k) (WExact c) - gradient (f c k) wStar, WExact c - wStar⟫ ≥
      α * ‖WExact c - wStar‖ ^ 2) :
    admmLyapunov σ wStar PiStar WExact
        (fun c ↦ hierFADMMDualUpdate σ c (hierFADMMCloudAgg σ W Pi) (WExact c) (Pi c)) +
      2 * α * ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) * ‖WExact c - wStar‖ ^ 2 +
      ∑ c : Fin C, σ c * ‖W c - hierFADMMCloudAgg σ W Pi‖ ^ 2 ≤
      admmLyapunov σ wStar PiStar W Pi := by
  have htot_nonneg : 0 ≤ totalSize D_kc := totalSize_nonneg D_kc hD_nonneg
  have hid := admmLyapunov_exact_step_sub σ wStar PiStar hσc hσ hKKT.1 W Pi WExact
  have hsum_inner : ∑ c : Fin C,
      ⟪hierFADMMDualUpdate σ c (hierFADMMCloudAgg σ W Pi) (WExact c) (Pi c) - PiStar c,
        WExact c - wStar⟫ ≤
      -(α * ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) * ‖WExact c - wStar‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hle := inner_hierFADMMDualUpdate_sub_piStar_le_of_strongMonotone D_kc f σ c α hKKT
      (hD_nonneg c) (hDc c) htot_nonneg (hierFADMMCloudAgg σ W Pi) (WExact c) (Pi c)
      (hf_star c) (hf_exact c) (hStat c) (hMono c)
    linarith
  linarith

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem tendsto_of_summable_norm_sub_sq {u : ℕ → E} {wStar : E}
    (hsum : Summable (fun t ↦ ‖u t - wStar‖ ^ 2)) : Tendsto u atTop (𝓝 wStar) := by
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖u t - wStar‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
  have hnorm_zero : Tendsto (fun t ↦ ‖u t - wStar‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  simpa [sub_add_cancel] using (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero).add_const wStar

/-- Summable-error convergence for the Equation (24) top-layer inexact ADMM recursion: under
positive dataset sizes and penalty parameters, top-layer KKT stationarity at
$(\mathbf{w}^*, \boldsymbol{\Pi}^*)$, $\alpha$-strong monotonicity ($\alpha > 0$) and first-order
convexity of the client objectives, and summable inexactness errors
$\sum_{t=0}^{\infty} \|\mathbf{e}_c^t\| < \infty$ for all clusters $c$, the exact subproblem errors
are square-summable, both $\mathbf{w}_c^t$ and $\mathbf{w}^{t+1}$ converge to $\mathbf{w}^*$, and
$(\mathbf{w}^*, c \mapsto \mathbf{w}^*)$ solves Problem (8). -/
theorem inexactADMM_convergence_of_summable_error
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (α : ℝ) (hC : 0 < C) (hN : ∀ c, 0 < N c) (hD : ∀ c k, 0 < D_kc c k)
    (hσ : ∀ c, 0 < σ c) (hα : 0 < α) {wStar : E} {PiStar : Fin C → E}
    (hKKT : IsTopLayerKKT D_kc f wStar PiStar) (hf_star : ∀ c k, DifferentiableAt ℝ (f c k) wStar)
    (hf_conv : ∀ c k w, 0 ≤ f c k w - f c k wStar - ⟪gradient (f c k) wStar, w - wStar⟫)
    (W Pi WExact e : ℕ → Fin C → E)
    (hf_exact : ∀ t c k, DifferentiableAt ℝ (f c k) (WExact t c))
    (hStat : ∀ t c, gradient (fun u ↦ intraSetAugLagrangian D_kc f σ c
      (hierFADMMCloudAgg σ (W t) (Pi t)) u (Pi t c)) (WExact t c) = 0)
    (hMono : ∀ t c k,
      ⟪gradient (f c k) (WExact t c) - gradient (f c k) wStar, WExact t c - wStar⟫ ≥
        α * ‖WExact t c - wStar‖ ^ 2)
    (hW : ∀ t c, W (t + 1) c = WExact t c + e t c)
    (hPi : ∀ t c, Pi (t + 1) c =
      hierFADMMDualUpdate σ c (hierFADMMCloudAgg σ (W t) (Pi t)) (W (t + 1) c) (Pi t c))
    (he_sum : ∀ c, Summable (fun t ↦ ‖e t c‖)) :
    (∀ c, Summable (fun t ↦ ‖WExact t c - wStar‖ ^ 2)) ∧
      (∀ c, Tendsto (fun t ↦ WExact t c) atTop (𝓝 wStar)) ∧
      (∀ c, Tendsto (fun t ↦ W t c) atTop (𝓝 wStar)) ∧
      Tendsto (fun t ↦ hierFADMMCloudAgg σ (W t) (Pi t)) atTop (𝓝 wStar) ∧
      IsTopConsensusSolution D_kc f wStar (fun _ ↦ wStar) := by
  have hD_nonneg : ∀ c k, 0 ≤ D_kc c k := fun c k ↦ (hD c k).le
  have hDc_pos : ∀ c, 0 < clusterSize D_kc c := fun c ↦ clusterSize_pos D_kc c (hN c) (hD c)
  have hDc_ne : ∀ c, clusterSize D_kc c ≠ 0 := fun c ↦ (hDc_pos c).ne'
  have htot_pos : 0 < totalSize D_kc := totalSize_pos D_kc hC hN hD
  have htot_ne : totalSize D_kc ≠ 0 := htot_pos.ne'
  have hσ_ne : ∀ c, σ c ≠ 0 := fun c ↦ (hσ c).ne'
  have hsum_σ_ne : ∑ c : Fin C, σ c ≠ 0 := sum_sigma_ne_zero σ hC hσ
  set PiExact : ℕ → Fin C → E := fun t c ↦
    hierFADMMDualUpdate σ c (hierFADMMCloudAgg σ (W t) (Pi t)) (WExact t c) (Pi t c)
  set R : ℕ → ℝ := fun t ↦ ∑ c : Fin C, 2 * Real.sqrt (σ c) * ‖e t c‖
  have hR_nonneg : ∀ t, 0 ≤ R t := fun t ↦ Finset.sum_nonneg fun c _ ↦ by positivity
  have hR_sum : Summable R := summable_sum fun c _ ↦ (he_sum c).mul_left (2 * Real.sqrt (σ c))
  have hW_eq : ∀ t, W (t + 1) = fun c ↦ WExact t c + e t c := fun t ↦ funext (hW t)
  have hPi_eq : ∀ t, Pi (t + 1) = fun c ↦ PiExact t c + σ c • e t c := fun t ↦
    funext fun c ↦ by rw [hPi t c, hW t c, hierFADMMDualUpdate_add_error]
  have hVExact_le : ∀ t, admmLyapunov σ wStar PiStar (WExact t) (PiExact t) ≤
      admmLyapunov σ wStar PiStar (W t) (Pi t) := fun t ↦ by
    have hexact := admmLyapunov_exact_step_le_of_strongMonotone D_kc f σ α hKKT hσ_ne hsum_σ_ne
      hD_nonneg hDc_ne (W t) (Pi t) (WExact t) hf_star (hf_exact t) (hStat t) (hMono t)
    have h1 : 0 ≤ 2 * α *
        ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) * ‖WExact t c - wStar‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ ↦
        mul_nonneg (div_nonneg (hDc_pos c).le htot_pos.le) (sq_nonneg _))
    have h2 : 0 ≤ ∑ c : Fin C, σ c * ‖W t c - hierFADMMCloudAgg σ (W t) (Pi t)‖ ^ 2 :=
      Finset.sum_nonneg fun c _ ↦ mul_nonneg (hσ c).le (sq_nonneg _)
    linarith
  have hsqrt_range : ∀ t : ℕ, Real.sqrt (admmLyapunov σ wStar PiStar (W t) (Pi t)) ≤
      Real.sqrt (admmLyapunov σ wStar PiStar (W 0) (Pi 0)) + ∑ s ∈ Finset.range t, R s := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, hW_eq t, hPi_eq t]
      have hstep := sqrt_admmLyapunov_inexact_step_le σ wStar PiStar hσ (WExact t) (PiExact t) (e t)
      linarith [Real.sqrt_le_sqrt (hVExact_le t)]
  set M : ℝ := Real.sqrt (admmLyapunov σ wStar PiStar (W 0) (Pi 0)) + ∑' s, R s
  have hM_nonneg : 0 ≤ M := add_nonneg (Real.sqrt_nonneg _) (tsum_nonneg hR_nonneg)
  have hsqrt_exact_le_M : ∀ t,
      Real.sqrt (admmLyapunov σ wStar PiStar (WExact t) (PiExact t)) ≤ M := fun t ↦ by
    have htsum := hR_sum.sum_le_tsum (Finset.range t) (fun s _ ↦ hR_nonneg s)
    linarith [Real.sqrt_le_sqrt (hVExact_le t), hsqrt_range t]
  set δ : ℕ → ℝ := fun t ↦ 2 * M * R t + R t ^ 2
  have hδ_nonneg : ∀ t, 0 ≤ δ t := fun t ↦ by
    dsimp [δ]; exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two hM_nonneg) (hR_nonneg t))
      (sq_nonneg _)
  have hR_sq_sum : Summable (fun t ↦ R t ^ 2) := by
    refine Summable.of_nonneg_of_le (fun t ↦ sq_nonneg (R t)) (fun t ↦ ?_)
      (hR_sum.mul_left (∑' s, R s))
    rw [sq]; exact mul_le_mul_of_nonneg_right (hR_sum.le_tsum t (fun s _ ↦ hR_nonneg s))
      (hR_nonneg t)
  have hδ_sum : Summable δ := (hR_sum.mul_left (2 * M)).add hR_sq_sum
  have hPerturb : ∀ t, admmLyapunov σ wStar PiStar (W (t + 1)) (Pi (t + 1)) ≤
      admmLyapunov σ wStar PiStar (WExact t) (PiExact t) + δ t := fun t ↦ by
    rw [hW_eq t, hPi_eq t]
    have hstep := admmLyapunov_inexact_step_le_sq σ wStar PiStar hσ (WExact t) (PiExact t) (e t)
    have hmul : 2 * Real.sqrt (admmLyapunov σ wStar PiStar (WExact t) (PiExact t)) * R t ≤
        2 * M * R t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsqrt_exact_le_M t) zero_le_two)
        (hR_nonneg t)
    dsimp [δ]; linarith
  have htele : ∀ T : ℕ, admmLyapunov σ wStar PiStar (W T) (Pi T) +
      ∑ t ∈ Finset.range T, 2 * α *
        ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) * ‖WExact t c - wStar‖ ^ 2 ≤
      admmLyapunov σ wStar PiStar (W 0) (Pi 0) + ∑ t ∈ Finset.range T, δ t := by
    intro T; induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hexact := admmLyapunov_exact_step_le_of_strongMonotone D_kc f σ α hKKT hσ_ne hsum_σ_ne
        hD_nonneg hDc_ne (W T) (Pi T) (WExact T) hf_star (hf_exact T) (hStat T) (hMono T)
      have hres : 0 ≤ ∑ c : Fin C, σ c * ‖W T c - hierFADMMCloudAgg σ (W T) (Pi T)‖ ^ 2 :=
        Finset.sum_nonneg fun c _ ↦ mul_nonneg (hσ c).le (sq_nonneg _)
      linarith [hPerturb T]
  have hweighted_sum : Summable (fun t ↦ 2 * α *
      ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) * ‖WExact t c - wStar‖ ^ 2) := by
    refine summable_of_sum_range_le (c := admmLyapunov σ wStar PiStar (W 0) (Pi 0) + ∑' t, δ t)
      (fun t ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ ↦
        mul_nonneg (div_nonneg (hDc_pos c).le htot_pos.le) (sq_nonneg _))) (fun T ↦ ?_)
    have hVT := admmLyapunov_nonneg σ wStar PiStar hσ (W T) (Pi T)
    linarith [htele T, hδ_sum.sum_le_tsum (Finset.range T) (fun t _ ↦ hδ_nonneg t)]
  have hsum_cluster : ∀ c, Summable (fun t ↦ ‖WExact t c - wStar‖ ^ 2) := by
    intro c; set coeff : ℝ := 2 * α * (clusterSize D_kc c / totalSize D_kc)
    have hcoeff_pos : 0 < coeff := mul_pos (by positivity) (div_pos (hDc_pos c) htot_pos)
    have hscaled : Summable (fun t ↦ coeff * ‖WExact t c - wStar‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun t ↦ by positivity) (fun t ↦ ?_) hweighted_sum
      dsimp [coeff]; rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.single_le_sum
        (f := fun c' ↦ (clusterSize D_kc c' / totalSize D_kc) * ‖WExact t c' - wStar‖ ^ 2)
        (fun c' _ ↦ mul_nonneg (div_nonneg (hDc_pos c').le htot_pos.le) (sq_nonneg _))
        (Finset.mem_univ c)
    have hinv := hscaled.mul_left (1 / coeff)
    have heq : (fun t ↦ (1 / coeff) * (coeff * ‖WExact t c - wStar‖ ^ 2)) =
        fun t ↦ ‖WExact t c - wStar‖ ^ 2 := by
      ext t; rw [← mul_assoc, one_div_mul_cancel hcoeff_pos.ne', one_mul]
    rwa [heq] at hinv
  have hExact_tendsto : ∀ c, Tendsto (fun t ↦ WExact t c) atTop (𝓝 wStar) :=
    fun c ↦ tendsto_of_summable_norm_sub_sq (hsum_cluster c)
  have he_tendsto : ∀ c, Tendsto (fun t ↦ e t c) atTop (𝓝 0) :=
    fun c ↦ tendsto_zero_iff_norm_tendsto_zero.mpr (he_sum c).tendsto_atTop_zero
  have hW_tendsto : ∀ c, Tendsto (fun t ↦ W t c) atTop (𝓝 wStar) :=
    tendsto_clusters_of_tendsto_exact_of_tendsto_error W WExact e wStar hW hExact_tendsto
      he_tendsto
  exact ⟨hsum_cluster, hExact_tendsto, hW_tendsto,
    tendsto_hierFADMMCloudAgg_of_tendsto_clusters σ hsum_σ_ne W Pi wStar hPi hW_tendsto,
    isTopConsensusSolution_of_isTopLayerKKT D_kc f hKKT hD_nonneg hDc_ne htot_ne hf_star hf_conv⟩

end SubproblemStationarity

end LyapunovTheory

end Papers.arxiv_2409_18796

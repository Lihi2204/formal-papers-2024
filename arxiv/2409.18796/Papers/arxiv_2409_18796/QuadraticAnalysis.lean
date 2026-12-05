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

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2409_18796.HierFADMM
public import Papers.arxiv_2409_18796.LogisticRegression

/-!
# Quadratic Convergence Analysis for `HierFADMM`

This module formalizes the exact closed-form intra-set subproblem minimizer, linear contraction
factor, vanishing subproblem approximation error as $\tau^t \to \infty$, end-to-end global
convergence for quadratic client objectives, and benchmark contraction-condition verification for
`HierFADMM` from Sections VI–VII of Azimi-Abarghouyi, Bastianello, Johansson, and Fodor,
*Hierarchical Federated ADMM* (`arXiv:2409.18796v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_18796.quadraticClientObj`,
  `Papers.arxiv_2409_18796.isClosed_epigraph_quadraticClientObj`,
  `Papers.arxiv_2409_18796.convexOn_quadraticClientObj`,
  `Papers.arxiv_2409_18796.strongConvexOn_quadraticClientObj`,
  `Papers.arxiv_2409_18796.hasGradientAt_quadraticClientObj`,
  `Papers.arxiv_2409_18796.gradient_quadraticClientObj`: Quadratic client objective
  $f_{kc}(\mathbf{w}) = \frac{\alpha}{2}\|\mathbf{w} - \mathbf{w}^*\|^2$ and its regularity,
  strong convexity, and Fréchet gradient.
* `Papers.arxiv_2409_18796.quadraticIntraSetExactMin`,
  `Papers.arxiv_2409_18796.gradient_intraSetAugLagrangian_quadraticIntraSetExactMin`,
  `Papers.arxiv_2409_18796.isMin_intraSetAugLagrangian_iff_eq_quadraticIntraSetExactMin`: Exact
  minimizer $\hat{\mathbf{w}}_c$ of the intra-set augmented Lagrangian $\mathcal{L}_c$ and its
  stationarity and unique global optimality characterizations.
* `Papers.arxiv_2409_18796.quadraticIntraSetStepRate`,
  `Papers.arxiv_2409_18796.hierFADMMIntraSetStep_quadratic_sub_exactMin`,
  `Papers.arxiv_2409_18796.hierFADMMIntraSetRollout_quadratic_sub_exactMin`,
  `Papers.arxiv_2409_18796.tendsto_hierFADMMIntraSetRollout_quadraticIntraSetExactMin`,
  `Papers.arxiv_2409_18796.tendsto_pow_comp_atTop_zero`: Closed-form one-step and $\tau$-step
  intra-set linear contraction of `HierFADMM` ($L = 1$) and vanishing subproblem error as
  $\tau^t \to \infty$ under $|1 - \eta_c| < 1$.
* `Papers.arxiv_2409_18796.quadraticIntraSetExactMin_cloudAgg_sub_wStar`,
  `Papers.arxiv_2409_18796.hierFADMMGlobalStep_quadratic_sub_wStar`,
  `Papers.arxiv_2409_18796.tendsto_quadraticExactADMM_wStar`,
  `Papers.arxiv_2409_18796.tendsto_quadraticHierFADMM_zeroDual_wStar`: End-to-end global
  recurrence and geometric convergence to $\mathbf{w}^*$.
* `Papers.arxiv_2409_18796.table1LearningRate_quadratic_contraction`: Verification that the
  Table I benchmark parameters satisfy the gradient-descent stability bound $|1 - \eta_c| < 1$.

## Source correspondence

* Section VI, Proposition 1 and Equation (24) (lines 470–478): `quadraticIntraSetExactMin`,
  `quadraticIntraSetStepRate`, `hierFADMMIntraSetRollout_quadratic_sub_exactMin`,
  `tendsto_quadraticIntraSetError_zero_of_tendsto_atTop`,
  `hierFADMMGlobalStep_quadratic_sub_wStar`, `tendsto_quadraticHierFADMM_zeroDual_wStar`.
* Section VII, Table I (lines 496–511): `table1LearningRate_quadratic_contraction`.
-/

public section

namespace Papers.arxiv_2409_18796

open Real Set Finset Filter Topology InnerProductSpace
open scoped RealInnerProductSpace Gradient

variable {C : ℕ} {N : Fin C → ℕ} {E : Type*} [NormedAddCommGroup E]

/-! ### Section 1: Quadratic Client Objective and Closed-Form Intra-Set Subproblem Minimizer -/

/-- Quadratic client objective $f_{kc}(\mathbf{w}) = \frac{\alpha}{2}\|\mathbf{w} -
\mathbf{w}^*\|^2$ with curvature $\alpha \in \mathbb{R}$ centered at $\mathbf{w}^* \in E$. -/
noncomputable def quadraticClientObj (α : ℝ) (wStar w : E) : ℝ := (α / 2) * ‖w - wStar‖ ^ 2

/-- Definitional expansion of `quadraticClientObj`. -/
theorem quadraticClientObj_def (α : ℝ) (wStar w : E) :
    quadraticClientObj α wStar w = (α / 2) * ‖w - wStar‖ ^ 2 := by rfl

/-- At $\mathbf{w} = \mathbf{w}^*$, the quadratic client objective evaluates to $0$. -/
@[simp]
theorem quadraticClientObj_self (α : ℝ) (wStar : E) : quadraticClientObj α wStar wStar = 0 := by
  simp [quadraticClientObj_def]

/-- For $\alpha \ge 0$, the quadratic client objective is nonnegative everywhere on $E$. -/
theorem quadraticClientObj_nonneg {α : ℝ} (hα : 0 ≤ α) (wStar w : E) :
    0 ≤ quadraticClientObj α wStar w := mul_nonneg (div_nonneg hα zero_le_two) (sq_nonneg _)

/-- For $\alpha > 0$, `quadraticClientObj α wStar w` vanishes iff $\mathbf{w} = \mathbf{w}^*$. -/
theorem quadraticClientObj_eq_zero_iff {α : ℝ} (hα : 0 < α) (wStar w : E) :
    quadraticClientObj α wStar w = 0 ↔ w = wStar := by
  rw [quadraticClientObj_def, mul_eq_zero, or_iff_right (half_pos hα).ne', sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero]

/-- The quadratic client objective is continuous on $E$. -/
theorem continuous_quadraticClientObj (α : ℝ) (wStar : E) :
    Continuous (quadraticClientObj α wStar) :=
  continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)

/-- The epigraph of `quadraticClientObj α wStar` is closed in $E \times \mathbb{R}$. -/
theorem isClosed_epigraph_quadraticClientObj (α : ℝ) (wStar : E) :
    IsClosed {p : E × ℝ | quadraticClientObj α wStar p.1 ≤ p.2} :=
  isClosed_le ((continuous_quadraticClientObj α wStar).comp continuous_fst) continuous_snd

/-- When every client in cluster $c$ has objective `quadraticClientObj α wStar` and $D_c \neq 0$,
the intra-set objective $F_c$ coincides with `quadraticClientObj α wStar`. -/
@[simp]
theorem intraSetObj_quadraticClientObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α : ℝ) (wStar : E) (c : Fin C) (hDc : clusterSize D_kc c ≠ 0) (w : E) :
    intraSetObj D_kc (fun _ _ ↦ quadraticClientObj α wStar) c w = quadraticClientObj α wStar w := by
  rw [intraSetObj_def, ← Finset.sum_mul, sum_client_weight_eq_one D_kc c hDc, one_mul]

/-- When every client across all clusters has objective `quadraticClientObj α wStar` and dataset
sizes are positive, the global objective $F$ coincides with `quadraticClientObj α wStar`. -/
theorem globalObj_quadraticClientObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (hC : 0 < C) (hN : ∀ c : Fin C, 0 < N c)
    (hD : ∀ c : Fin C, ∀ k : Fin (N c), 0 < D_kc c k) (α : ℝ) (wStar w : E) :
    globalObj D_kc (fun _ _ ↦ quadraticClientObj α wStar) w = quadraticClientObj α wStar w := by
  have hDc : ∀ c : Fin C, clusterSize D_kc c ≠ 0 := fun c ↦ clusterSize_ne_zero D_kc c (hN c) (hD c)
  have htot : totalSize D_kc ≠ 0 := totalSize_ne_zero D_kc hC hN hD
  rw [globalObj_def]; simp_rw [intraSetObj_quadraticClientObj D_kc α wStar _ (hDc _)]
  rw [← Finset.sum_mul, sum_cluster_weight_eq_one D_kc htot, one_mul]

/-- Under positive dataset sizes and $\alpha > 0$, $\mathbf{w}$ minimizes the global quadratic
objective if and only if $\mathbf{w} = \mathbf{w}^*$. -/
theorem isGlobalMinimizer_quadraticClientObj_iff (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (hC : 0 < C) (hN : ∀ c : Fin C, 0 < N c)
    (hD : ∀ c : Fin C, ∀ k : Fin (N c), 0 < D_kc c k) {α : ℝ} (hα : 0 < α) (wStar w : E) :
    IsGlobalMinimizer D_kc (fun _ _ ↦ quadraticClientObj α wStar) w ↔ w = wStar := by
  rw [isGlobalMinimizer_iff]; simp_rw [globalObj_quadraticClientObj D_kc hC hN hD α wStar]
  refine ⟨fun hmin ↦ ?_, fun h u ↦ ?_⟩
  · have hle : quadraticClientObj α wStar w ≤ 0 := by
      simpa [quadraticClientObj_self] using hmin wStar
    exact (quadraticClientObj_eq_zero_iff hα wStar w).mp
      (le_antisymm hle (quadraticClientObj_nonneg hα.le wStar w))
  · rw [h, quadraticClientObj_self]; exact quadraticClientObj_nonneg hα.le wStar u

/-- Under positive dataset sizes and $\alpha > 0$, $(\mathbf{w}, \mathbf{W})$ solves the top-layer
consensus problem for quadratic client objectives iff $\mathbf{w} = \mathbf{w}^*$ and
$\mathbf{W}_c = \mathbf{w}^*$ for all $c$. -/
theorem isTopConsensusSolution_quadraticClientObj_iff_all (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (hC : 0 < C) (hN : ∀ c : Fin C, 0 < N c)
    (hD : ∀ c : Fin C, ∀ k : Fin (N c), 0 < D_kc c k) {α : ℝ} (hα : 0 < α)
    (wStar w : E) (W : Fin C → E) :
    IsTopConsensusSolution D_kc (fun _ _ ↦ quadraticClientObj α wStar) w W ↔
      w = wStar ∧ ∀ c : Fin C, W c = wStar := by
  rw [isTopConsensusSolution_iff_isGlobalMinimizer,
    isGlobalMinimizer_quadraticClientObj_iff D_kc hC hN hD hα wStar w, and_comm]
  exact ⟨fun ⟨rfl, hW⟩ ↦ ⟨rfl, hW⟩, fun ⟨rfl, hW⟩ ↦ ⟨rfl, hW⟩⟩

/-- Diagonal top-layer consensus optimality characterization for quadratic client losses:
$(\mathbf{w}, c \mapsto \mathbf{w})$ solves the top-layer consensus problem iff
$\mathbf{w} = \mathbf{w}^*$. -/
theorem isTopConsensusSolution_quadraticClientObj_iff (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (hC : 0 < C) (hN : ∀ c : Fin C, 0 < N c)
    (hD : ∀ c : Fin C, ∀ k : Fin (N c), 0 < D_kc c k) {α : ℝ} (hα : 0 < α) (wStar w : E) :
    IsTopConsensusSolution D_kc (fun _ _ ↦ quadraticClientObj α wStar) w (fun _ ↦ w) ↔
      w = wStar := by
  rw [isTopConsensusSolution_quadraticClientObj_iff_all D_kc hC hN hD hα wStar w (fun _ ↦ w)]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ h⟩⟩

variable [InnerProductSpace ℝ E]

/-- `quadraticClientObj α wStar` is $\alpha$-strongly convex on $E$. -/
theorem strongConvexOn_quadraticClientObj (α : ℝ) (wStar : E) :
    StrongConvexOn Set.univ α (quadraticClientObj α wStar) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [quadraticClientObj_def, smul_eq_mul]
  have hshift : a • u + b • v - wStar = a • (u - wStar) + b • (v - wStar) := by
    calc
      a • u + b • v - wStar = a • u + b • v - (a + b) • wStar := by rw [hab, one_smul]
      _ = a • (u - wStar) + b • (v - wStar) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hid := half_lam_norm_sq_combo_sub α (u - wStar) (v - wStar) hab
  rw [← hshift, sub_sub_sub_cancel_right u v wStar] at hid; linarith

/-- For $\alpha \ge 0$, `quadraticClientObj α wStar` is convex on $E$. -/
theorem convexOn_quadraticClientObj {α : ℝ} (hα : 0 ≤ α) (wStar : E) :
    ConvexOn ℝ Set.univ (quadraticClientObj α wStar) := by
  refine ⟨convex_univ, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hsc := (strongConvexOn_quadraticClientObj α wStar).2 hu hv ha hb hab
  have hnonneg : 0 ≤ a * b * (α / 2 * ‖u - v‖ ^ 2) :=
    mul_nonneg (mul_nonneg ha hb) (mul_nonneg (div_nonneg hα zero_le_two) (sq_nonneg _))
  linarith

/-- Exact minimizer $\hat{\mathbf{w}}_c = \mathbf{w}^* + \bigl(\frac{D_c}{D}\alpha +
\sigma_c\bigr)^{-1} \bigl(\sigma_c (\mathbf{w} - \mathbf{w}^*) - \boldsymbol{\pi}_c\bigr)$ of
$\mathbf{u} \mapsto \mathcal{L}_c(\mathbf{w}, \mathbf{u}, \boldsymbol{\pi}_c)$ for quadratic client
objectives. -/
noncomputable def quadraticIntraSetExactMin (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α : ℝ) (wStar : E) (σ : Fin C → ℝ) (c : Fin C) (w π_c : E) : E :=
  wStar + (1 / ((clusterSize D_kc c / totalSize D_kc) * α + σ c)) • (σ c • (w - wStar) - π_c)

/-- Definitional expansion of `quadraticIntraSetExactMin`. -/
theorem quadraticIntraSetExactMin_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α : ℝ) (wStar : E) (σ : Fin C → ℝ) (c : Fin C) (w π_c : E) :
    quadraticIntraSetExactMin D_kc α wStar σ c w π_c =
      wStar +
        (1 / ((clusterSize D_kc c / totalSize D_kc) * α + σ c)) • (σ c • (w - wStar) - π_c) := by
  rfl

/-- Linear stationarity relation for `quadraticIntraSetExactMin`: when
$\gamma_c = \frac{D_c}{D}\alpha + \sigma_c \neq 0$,
$\gamma_c (\hat{\mathbf{w}}_c - \mathbf{w}^*) = \sigma_c (\mathbf{w} - \mathbf{w}^*) -
\boldsymbol{\pi}_c$. -/
theorem smul_quadraticIntraSetExactMin_sub_wStar (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α : ℝ) (wStar : E) (σ : Fin C → ℝ) (c : Fin C)
    (hγ : (clusterSize D_kc c / totalSize D_kc) * α + σ c ≠ 0) (w π_c : E) :
    ((clusterSize D_kc c / totalSize D_kc) * α + σ c) •
        (quadraticIntraSetExactMin D_kc α wStar σ c w π_c - wStar) =
      σ c • (w - wStar) - π_c := by
  rw [quadraticIntraSetExactMin_def, add_sub_cancel_left, smul_smul, mul_one_div_cancel hγ,
    one_smul]

/-- Completing-the-square identity for the intra-set augmented Lagrangian $\mathcal{L}_c$ with
quadratic client objectives around `quadraticIntraSetExactMin`. -/
theorem intraSetAugLagrangian_quadratic_sub_exactMin (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α : ℝ) (wStar : E) (σ : Fin C → ℝ) (c : Fin C) (hDc : clusterSize D_kc c ≠ 0)
    (hγ : (clusterSize D_kc c / totalSize D_kc) * α + σ c ≠ 0) (w π_c u : E) :
    intraSetAugLagrangian D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ c w u π_c -
        intraSetAugLagrangian D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ c w
          (quadraticIntraSetExactMin D_kc α wStar σ c w π_c) π_c =
      (((clusterSize D_kc c / totalSize D_kc) * α + σ c) / 2) *
        ‖u - quadraticIntraSetExactMin D_kc α wStar σ c w π_c‖ ^ 2 := by
  set wHat := quadraticIntraSetExactMin D_kc α wStar σ c w π_c
  set β := (clusterSize D_kc c / totalSize D_kc) * α
  have hstat := smul_quadraticIntraSetExactMin_sub_wStar D_kc α wStar σ c hγ w π_c
  have hzero : β • (wHat - wStar) + σ c • (wHat - w) + π_c = 0 := by
    have hsplit : σ c • (wHat - w) = σ c • (wHat - wStar) - σ c • (w - wStar) := by
      rw [← smul_sub, sub_sub_sub_cancel_right]
    have hsum : β • (wHat - wStar) + (σ c • (wHat - wStar) - σ c • (w - wStar)) + π_c =
        (β + σ c) • (wHat - wStar) - (σ c • (w - wStar) - π_c) := by rw [add_smul]; abel
    rw [hsplit, hsum, hstat, sub_self]
  rw [intraSetAugLagrangian_def, intraSetAugLagrangian_def,
    intraSetObj_quadraticClientObj D_kc α wStar c hDc u,
    intraSetObj_quadraticClientObj D_kc α wStar c hDc wHat,
    quadraticClientObj_def, quadraticClientObj_def]
  have hn1 : ‖u - wStar‖ ^ 2 =
      ‖u - wHat‖ ^ 2 + 2 * ⟪u - wHat, wHat - wStar⟫ + ‖wHat - wStar‖ ^ 2 := by
    rw [show u - wStar = (u - wHat) + (wHat - wStar) by abel, norm_add_sq_real]
  have hn2 : ‖u - w‖ ^ 2 = ‖u - wHat‖ ^ 2 + 2 * ⟪u - wHat, wHat - w⟫ + ‖wHat - w‖ ^ 2 := by
    rw [show u - w = (u - wHat) + (wHat - w) by abel, norm_add_sq_real]
  have hpi : ⟪u - w, π_c⟫ - ⟪wHat - w, π_c⟫ = ⟪u - wHat, π_c⟫ := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  have hinner_zero :
      β * ⟪u - wHat, wHat - wStar⟫ + σ c * ⟪u - wHat, wHat - w⟫ + ⟪u - wHat, π_c⟫ = 0 := by
    have hinner : ⟪u - wHat, β • (wHat - wStar) + σ c • (wHat - w) + π_c⟫ =
        β * ⟪u - wHat, wHat - wStar⟫ + σ c * ⟪u - wHat, wHat - w⟫ + ⟪u - wHat, π_c⟫ := by
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [← hinner, hzero, inner_zero_right]
  rw [hn1, hn2]
  change (clusterSize D_kc c / totalSize D_kc) *
      (α / 2 * (‖u - wHat‖ ^ 2 + 2 * ⟪u - wHat, wHat - wStar⟫ + ‖wHat - wStar‖ ^ 2)) +
      ⟪u - w, π_c⟫ + σ c / 2 * (‖u - wHat‖ ^ 2 + 2 * ⟪u - wHat, wHat - w⟫ + ‖wHat - w‖ ^ 2) -
      ((clusterSize D_kc c / totalSize D_kc) * (α / 2 * ‖wHat - wStar‖ ^ 2) +
        ⟪wHat - w, π_c⟫ + σ c / 2 * ‖wHat - w‖ ^ 2) = ((β + σ c) / 2) * ‖u - wHat‖ ^ 2
  have hβ : (clusterSize D_kc c / totalSize D_kc) * (α / 2) = β / 2 := by ring
  linarith [hpi, hinner_zero]

/-- When $D_c \neq 0$ and $\frac{D_c}{D}\alpha + \sigma_c > 0$, `quadraticIntraSetExactMin` is the
unique global minimizer of $\mathbf{u} \mapsto \mathcal{L}_c(\mathbf{w}, \mathbf{u},
\boldsymbol{\pi}_c)$ for quadratic client objectives. -/
theorem isMin_intraSetAugLagrangian_iff_eq_quadraticIntraSetExactMin
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (α : ℝ) (wStar : E) (σ : Fin C → ℝ) (c : Fin C)
    (hDc : clusterSize D_kc c ≠ 0)
    (hγ : 0 < (clusterSize D_kc c / totalSize D_kc) * α + σ c) (w π_c uStar : E) :
    (∀ u : E,
      intraSetAugLagrangian D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ c w uStar π_c ≤
        intraSetAugLagrangian D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ c w u π_c) ↔
      uStar = quadraticIntraSetExactMin D_kc α wStar σ c w π_c := by
  set wHat := quadraticIntraSetExactMin D_kc α wStar σ c w π_c
  constructor
  · intro hmin
    have hle := hmin wHat
    have hdiff :=
      intraSetAugLagrangian_quadratic_sub_exactMin D_kc α wStar σ c hDc hγ.ne' w π_c uStar
    have hnonpos :
        (((clusterSize D_kc c / totalSize D_kc) * α + σ c) / 2) * ‖uStar - wHat‖ ^ 2 ≤ 0 := by
      linarith
    have hsq := nonpos_of_mul_nonpos_right hnonpos (half_pos hγ)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
  · rintro rfl u
    have hdiff := intraSetAugLagrangian_quadratic_sub_exactMin D_kc α wStar σ c hDc hγ.ne' w π_c u
    have hnonneg := mul_nonneg (half_pos hγ).le (sq_nonneg ‖u - wHat‖)
    linarith

section QuadraticCalculus

variable [CompleteSpace E]

/-- `quadraticClientObj α wStar` has Fréchet gradient $\alpha (\mathbf{w} - \mathbf{w}^*)$ at
$\mathbf{w} \in E$. -/
theorem hasGradientAt_quadraticClientObj (α : ℝ) (wStar w : E) :
    HasGradientAt (quadraticClientObj α wStar) (α • (w - wStar)) w := by
  have hf : HasFDerivAt (fun v : E ↦ v - wStar) (ContinuousLinearMap.id ℝ E) w :=
    (hasFDerivAt_id w).sub_const wStar
  have heq : toDual ℝ E ((2 : ℝ) • (w - wStar)) =
      (2 : ℕ) • (innerSL ℝ (w - wStar)).comp (ContinuousLinearMap.id ℝ E) := by
    ext v; simp [two_smul]
  have hsq : HasGradientAt (fun v : E ↦ ‖v - wStar‖ ^ 2) ((2 : ℝ) • (w - wStar)) w := by
    rw [hasGradientAt_iff_hasFDerivAt, heq]; exact hf.norm_sq
  have hmul : HasGradientAt (quadraticClientObj α wStar) ((α / 2) • ((2 : ℝ) • (w - wStar))) w := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]; exact hsq.hasFDerivAt.fun_const_smul (α / 2)
  rwa [smul_smul, div_mul_cancel₀ α two_ne_zero] at hmul

/-- Explicit formula for the Fréchet `gradient` of `quadraticClientObj α wStar` at $\mathbf{w}$. -/
@[simp]
theorem gradient_quadraticClientObj (α : ℝ) (wStar w : E) :
    gradient (quadraticClientObj α wStar) w = α • (w - wStar) :=
  (hasGradientAt_quadraticClientObj α wStar w).gradient

/-- `quadraticClientObj α wStar` is Fréchet differentiable at every point $\mathbf{w} \in E$. -/
theorem differentiableAt_quadraticClientObj (α : ℝ) (wStar w : E) :
    DifferentiableAt ℝ (quadraticClientObj α wStar) w :=
  (hasGradientAt_quadraticClientObj α wStar w).differentiableAt

/-- For quadratic client objectives, the Fréchet gradient of $\mathbf{u} \mapsto
\mathcal{L}_c(\mathbf{w}, \mathbf{u}, \boldsymbol{\pi}_c)$ at $\mathbf{u}$ equals
$\bigl(\frac{D_c}{D}\alpha + \sigma_c\bigr)(\mathbf{u} - \hat{\mathbf{w}}_c)$. -/
theorem gradient_intraSetAugLagrangian_quadratic_eq (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α : ℝ) (wStar : E) (σ : Fin C → ℝ) (c : Fin C) (hDc : clusterSize D_kc c ≠ 0)
    (hγ : (clusterSize D_kc c / totalSize D_kc) * α + σ c ≠ 0) (w π_c u : E) :
    gradient
        (fun v ↦ intraSetAugLagrangian D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ c w v π_c) u =
      ((clusterSize D_kc c / totalSize D_kc) * α + σ c) •
        (u - quadraticIntraSetExactMin D_kc α wStar σ c w π_c) := by
  have hf : ∀ k : Fin (N c), DifferentiableAt ℝ (quadraticClientObj α wStar) u :=
    fun _ ↦ differentiableAt_quadraticClientObj α wStar u
  rw [gradient_intraSetAugLagrangian_wc D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ c w u π_c hf,
    gradient_intraSetObj D_kc (fun _ _ ↦ quadraticClientObj α wStar) c u hf]
  have hsum :
      (∑ k : Fin (N c),
          (D_kc c k / clusterSize D_kc c) • gradient (quadraticClientObj α wStar) u) =
        α • (u - wStar) := by
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [gradient_quadraticClientObj],
      ← Finset.sum_smul, sum_client_weight_eq_one D_kc c hDc, one_smul]
  rw [hsum, smul_smul]
  set wHat := quadraticIntraSetExactMin D_kc α wStar σ c w π_c
  set β := (clusterSize D_kc c / totalSize D_kc) * α
  have hstat := smul_quadraticIntraSetExactMin_sub_wStar D_kc α wStar σ c hγ w π_c
  have hsub : u - wHat = (u - wStar) - (wHat - wStar) := by abel
  have hsub_w : u - w = (u - wStar) - (w - wStar) := by abel
  rw [hsub, smul_sub (β + σ c), hstat, hsub_w, smul_sub (σ c), add_smul]; abel

/-- The Fréchet gradient of $\mathbf{u} \mapsto \mathcal{L}_c(\mathbf{w}, \mathbf{u},
\boldsymbol{\pi}_c)$ vanishes at `quadraticIntraSetExactMin D_kc α wStar σ c w π_c`. -/
theorem gradient_intraSetAugLagrangian_quadraticIntraSetExactMin
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (α : ℝ) (wStar : E) (σ : Fin C → ℝ) (c : Fin C)
    (hDc : clusterSize D_kc c ≠ 0)
    (hγ : (clusterSize D_kc c / totalSize D_kc) * α + σ c ≠ 0) (w π_c : E) :
    gradient
        (fun v ↦ intraSetAugLagrangian D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ c w v π_c)
        (quadraticIntraSetExactMin D_kc α wStar σ c w π_c) = 0 := by
  rw [gradient_intraSetAugLagrangian_quadratic_eq D_kc α wStar σ c hDc hγ w π_c, sub_self,
    smul_zero]

/-! ### Section 2: Closed-Form `HierFADMM` Intra-Set Contraction and Vanishing Error -/

/-- Effective intra-set step rate $\eta_c = \mu \bigl(\alpha + \sigma_c \frac{D}{D_c}\bigr)$ for
`HierFADMM` ($L = 1$) on quadratic client objectives at cluster $c$. -/
noncomputable def quadraticIntraSetStepRate (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α : ℝ) (σ : Fin C → ℝ) (μ : ℝ) (c : Fin C) : ℝ :=
  μ * (α + σ c * (totalSize D_kc / clusterSize D_kc c))

/-- Definitional expansion of `quadraticIntraSetStepRate`. -/
theorem quadraticIntraSetStepRate_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α : ℝ) (σ : Fin C → ℝ) (μ : ℝ) (c : Fin C) :
    quadraticIntraSetStepRate D_kc α σ μ c =
      μ * (α + σ c * (totalSize D_kc / clusterSize D_kc c)) := by rfl

/-- Equivalence between the contraction condition $|1 - \eta_c| < 1$ and $0 < \eta_c < 2$. -/
theorem abs_one_sub_quadraticIntraSetStepRate_lt_one_iff
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (α : ℝ) (σ : Fin C → ℝ) (μ : ℝ) (c : Fin C) :
    |1 - quadraticIntraSetStepRate D_kc α σ μ c| < 1 ↔
      0 < quadraticIntraSetStepRate D_kc α σ μ c ∧
        quadraticIntraSetStepRate D_kc α σ μ c < 2 := by
  rw [abs_lt]; constructor <;> intro h <;> constructor <;> linarith

/-- One-step linear contraction identity for `HierFADMM` ($L = 1$) on quadratic client losses:
$\mathrm{hierFADMMIntraSetStep}(\mathbf{w}_c) - \hat{\mathbf{w}}_c = (1 - \eta_c)(\mathbf{w}_c -
\hat{\mathbf{w}}_c)$. -/
theorem hierFADMMIntraSetStep_quadratic_sub_exactMin (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α : ℝ) (wStar : E) (σ : Fin C → ℝ) (μ : ℝ) (c : Fin C) (hN : 0 < N c)
    (hDkc : ∀ k : Fin (N c), D_kc c k ≠ 0) (hDc : clusterSize D_kc c ≠ 0)
    (hD : totalSize D_kc ≠ 0) (hγ : (clusterSize D_kc c / totalSize D_kc) * α + σ c ≠ 0)
    (w π_c w_c : E) :
    hierFADMMIntraSetStep D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ μ 1 c w π_c w_c -
        quadraticIntraSetExactMin D_kc α wStar σ c w π_c =
      (1 - quadraticIntraSetStepRate D_kc α σ μ c) •
        (w_c - quadraticIntraSetExactMin D_kc α wStar σ c w π_c) := by
  have hf : ∀ k : Fin (N c), DifferentiableAt ℝ (quadraticClientObj α wStar) w_c :=
    fun _ ↦ differentiableAt_quadraticClientObj α wStar w_c
  rw [hierFADMMIntraSetStep_one_eq_sub_gradient_intraSetAugLagrangian D_kc
      (fun _ _ ↦ quadraticClientObj α wStar) σ μ c hN hDkc hDc hD w π_c w_c hf,
    gradient_intraSetAugLagrangian_quadratic_eq D_kc α wStar σ c hDc hγ w π_c w_c]
  have hrate :
      (μ * (totalSize D_kc / clusterSize D_kc c)) *
          ((clusterSize D_kc c / totalSize D_kc) * α + σ c) =
        quadraticIntraSetStepRate D_kc α σ μ c := by
    rw [quadraticIntraSetStepRate_def]; field_simp
  rw [smul_smul, hrate, sub_right_comm, sub_smul, one_smul]

/-- Closed-form $\tau$-step linear contraction formula for `HierFADMM` ($L = 1$) on quadratic
client losses: $\mathbf{w}_c^{\tau} - \hat{\mathbf{w}}_c = (1 - \eta_c)^\tau
(\mathbf{w}_{\mathrm{init}} - \hat{\mathbf{w}}_c)$. -/
theorem hierFADMMIntraSetRollout_quadratic_sub_exactMin (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α : ℝ) (wStar : E) (σ : Fin C → ℝ) (μ : ℝ) (τ : ℕ) (c : Fin C) (hN : 0 < N c)
    (hDkc : ∀ k : Fin (N c), D_kc c k ≠ 0) (hDc : clusterSize D_kc c ≠ 0)
    (hD : totalSize D_kc ≠ 0) (hγ : (clusterSize D_kc c / totalSize D_kc) * α + σ c ≠ 0)
    (w π_c wInit : E) :
    hierFADMMIntraSetRollout D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ μ 1 τ c w π_c wInit -
        quadraticIntraSetExactMin D_kc α wStar σ c w π_c =
      (1 - quadraticIntraSetStepRate D_kc α σ μ c) ^ τ •
        (wInit - quadraticIntraSetExactMin D_kc α wStar σ c w π_c) := by
  induction τ with
  | zero => simp [hierFADMMIntraSetRollout_zero]
  | succ τ ih =>
    rw [hierFADMMIntraSetRollout_succ,
      hierFADMMIntraSetStep_quadratic_sub_exactMin D_kc α wStar σ μ c hN hDkc hDc hD hγ w π_c,
      ih, smul_smul, pow_succ']

/-- Under $|1 - \eta_c| < 1$, `hierFADMMIntraSetRollout` converges to `quadraticIntraSetExactMin`
as $\tau \to \infty$. -/
theorem tendsto_hierFADMMIntraSetRollout_quadraticIntraSetExactMin
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (α : ℝ) (wStar : E) (σ : Fin C → ℝ) (μ : ℝ) (c : Fin C)
    (hN : 0 < N c) (hDkc : ∀ k : Fin (N c), D_kc c k ≠ 0) (hDc : clusterSize D_kc c ≠ 0)
    (hD : totalSize D_kc ≠ 0) (hγ : (clusterSize D_kc c / totalSize D_kc) * α + σ c ≠ 0)
    (hη : |1 - quadraticIntraSetStepRate D_kc α σ μ c| < 1) (w π_c wInit : E) :
    Tendsto
      (fun τ : ℕ ↦
        hierFADMMIntraSetRollout D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ μ 1 τ c w π_c wInit)
      atTop (nhds (quadraticIntraSetExactMin D_kc α wStar σ c w π_c)) := by
  set wHat := quadraticIntraSetExactMin D_kc α wStar σ c w π_c
  set r := 1 - quadraticIntraSetStepRate D_kc α σ μ c
  have hpow : Tendsto (fun τ : ℕ ↦ r ^ τ) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hη
  have hsmul : Tendsto (fun τ : ℕ ↦ wHat + r ^ τ • (wInit - wHat)) atTop (nhds (wHat + 0)) := by
    simpa [zero_smul] using tendsto_const_nhds.add (hpow.smul_const (wInit - wHat))
  rw [add_zero] at hsmul
  refine hsmul.congr fun τ ↦ ?_
  have hsub :=
    hierFADMMIntraSetRollout_quadratic_sub_exactMin D_kc α wStar σ μ τ c hN hDkc hDc hD hγ
      w π_c wInit
  rw [← hsub, add_sub_cancel]

/-- For $|r| < 1$ and $\tau(t) \to \infty$, $r^{\tau(t)} \to 0$ as $t \to \infty$. -/
theorem tendsto_pow_comp_atTop_zero {r : ℝ} (hr : |r| < 1) {τ : ℕ → ℕ}
    (hτ : Tendsto τ atTop atTop) : Tendsto (fun t : ℕ ↦ r ^ (τ t)) atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).comp hτ

/-- Under $|1 - \eta_c| < 1$, $\tau(t) \to \infty$, and uniformly bounded initial distance
$\|w(t) - \hat{w}_c(t)\| \le M$, the additive subproblem error $\mathbf{e}_c^t =
\mathbf{w}_c^{t+1} - \hat{\mathbf{w}}_c^{t+1}$ converges to $\mathbf{0}$ as $t \to \infty$. -/
theorem tendsto_quadraticIntraSetError_zero_of_tendsto_atTop
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (α : ℝ) (wStar : E) (σ : Fin C → ℝ) (μ : ℝ) (c : Fin C)
    (hN : 0 < N c) (hDkc : ∀ k : Fin (N c), D_kc c k ≠ 0) (hDc : clusterSize D_kc c ≠ 0)
    (hD : totalSize D_kc ≠ 0) (hγ : (clusterSize D_kc c / totalSize D_kc) * α + σ c ≠ 0)
    (hη : |1 - quadraticIntraSetStepRate D_kc α σ μ c| < 1)
    {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop) (w π_c : ℕ → E) {M : ℝ}
    (hM : ∀ t : ℕ, ‖w t - quadraticIntraSetExactMin D_kc α wStar σ c (w t) (π_c t)‖ ≤ M) :
    Tendsto
      (fun t : ℕ ↦
        hierFADMMIntraSetRollout D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ μ 1 (τ t) c
            (w t) (π_c t) (w t) -
          quadraticIntraSetExactMin D_kc α wStar σ c (w t) (π_c t))
      atTop (nhds 0) := by
  set r := 1 - quadraticIntraSetStepRate D_kc α σ μ c
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hr : |(|r|)| < 1 := by rwa [abs_abs]
  have hpow : Tendsto (fun t : ℕ ↦ |r| ^ (τ t) * M) atTop (nhds 0) := by
    simpa using (tendsto_pow_comp_atTop_zero hr hτ).mul_const M
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hpow
  rw [hierFADMMIntraSetRollout_quadratic_sub_exactMin D_kc α wStar σ μ (τ t) c hN hDkc hDc hD hγ
      (w t) (π_c t) (w t), norm_smul, Real.norm_eq_abs, abs_pow]
  exact mul_le_mul_of_nonneg_left (hM t) (pow_nonneg (abs_nonneg r) _)

/-! ### End-to-End Closed-Form Global Recurrence and Convergence ($C = 1$) -/

omit [CompleteSpace E] in
/-- When $C = 1$ and $\sigma_0 \neq 0$, cloud aggregation evaluates to
$\mathbf{w}^{t+1} = \mathbf{w}_0^t + \frac{1}{\sigma_0}\boldsymbol{\pi}_0^t$. -/
theorem hierFADMMCloudAgg_fin_one {σ : Fin 1 → ℝ} (hσ : σ 0 ≠ 0) (W Pi : Fin 1 → E) :
    hierFADMMCloudAgg σ W Pi = W 0 + (1 / σ 0) • Pi 0 := by
  rw [hierFADMMCloudAgg_def, Fin.sum_univ_one, Fin.sum_univ_one, smul_add, smul_smul,
    one_div_mul_cancel hσ, one_smul]

/-- When $C = 1$, the global dataset size equals the single cluster dataset size $D_0$. -/
@[simp]
theorem totalSize_fin_one {N : Fin 1 → ℕ} (D_kc : ∀ c : Fin 1, Fin (N c) → ℝ) :
    totalSize D_kc = clusterSize D_kc 0 := by rw [totalSize_def, Fin.sum_univ_one]

omit [CompleteSpace E] in
/-- When $C = 1$, after cloud aggregation $\mathbf{w}^{t+1} = \mathrm{hierFADMMCloudAgg}(\sigma,
\mathbf{W}^t, \boldsymbol{\Pi}^t)$, the exact intra-set subproblem minimizer satisfies
$\hat{\mathbf{w}}_0^{t+1} - \mathbf{w}^* = \frac{\sigma_0}{\alpha + \sigma_0}(\mathbf{w}_0^t -
\mathbf{w}^*)$. -/
theorem quadraticIntraSetExactMin_cloudAgg_sub_wStar {N : Fin 1 → ℕ}
    (D_kc : ∀ c : Fin 1, Fin (N c) → ℝ) (hDc : clusterSize D_kc 0 ≠ 0)
    (α : ℝ) (wStar : E) (σ : Fin 1 → ℝ) (hσ : σ 0 ≠ 0) (W Pi : Fin 1 → E) :
    quadraticIntraSetExactMin D_kc α wStar σ 0 (hierFADMMCloudAgg σ W Pi) (Pi 0) - wStar =
      (σ 0 / (α + σ 0)) • (W 0 - wStar) := by
  rw [quadraticIntraSetExactMin_def, totalSize_fin_one, div_self hDc, one_mul,
    add_sub_cancel_left, hierFADMMCloudAgg_fin_one hσ W Pi]
  have hcancel : σ 0 • (W 0 + (1 / σ 0) • Pi 0 - wStar) - Pi 0 = σ 0 • (W 0 - wStar) := by
    rw [show W 0 + (1 / σ 0) • Pi 0 - wStar = (W 0 - wStar) + (1 / σ 0) • Pi 0 by abel,
      smul_add, smul_smul, mul_one_div_cancel hσ, one_smul, add_sub_cancel_right]
  rw [hcancel, smul_smul, one_div_mul_eq_div]

/-- Exact one-step global recurrence of `HierFADMM` ($C = 1$, $L = 1$, $\tau$ intra-set steps) on
quadratic client objectives: $\mathbf{w}_0^{t+1} - \mathbf{w}^* =
\frac{\sigma_0}{\alpha + \sigma_0}(\mathbf{w}_0^t - \mathbf{w}^*) + (1 - \eta_0)^\tau
(\mathbf{w}^{t+1} - \hat{\mathbf{w}}_0^{t+1})$. -/
theorem hierFADMMGlobalStep_quadratic_sub_wStar {N : Fin 1 → ℕ}
    (D_kc : ∀ c : Fin 1, Fin (N c) → ℝ) (hN : 0 < N 0)
    (hDkc : ∀ k : Fin (N 0), D_kc 0 k ≠ 0) (hDc : clusterSize D_kc 0 ≠ 0)
    (α : ℝ) (wStar : E) (σ : Fin 1 → ℝ) (hσ : σ 0 ≠ 0) (hγ : α + σ 0 ≠ 0)
    (μ : ℝ) (τ : ℕ) (W Pi : Fin 1 → E) :
    (hierFADMMGlobalStep D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ μ 1 τ W Pi).2.1 0 - wStar =
      (σ 0 / (α + σ 0)) • (W 0 - wStar) +
        (1 - quadraticIntraSetStepRate D_kc α σ μ 0) ^ τ •
          (hierFADMMCloudAgg σ W Pi -
            quadraticIntraSetExactMin D_kc α wStar σ 0 (hierFADMMCloudAgg σ W Pi) (Pi 0)) := by
  set wNext := hierFADMMCloudAgg σ W Pi
  set wHat := quadraticIntraSetExactMin D_kc α wStar σ 0 wNext (Pi 0)
  have hD : totalSize D_kc ≠ 0 := by rwa [totalSize_fin_one]
  have hγ' : (clusterSize D_kc 0 / totalSize D_kc) * α + σ 0 ≠ 0 := by
    rwa [totalSize_fin_one, div_self hDc, one_mul]
  have hroll :=
    hierFADMMIntraSetRollout_quadratic_sub_exactMin D_kc α wStar σ μ τ 0 hN hDkc hDc hD hγ'
      wNext (Pi 0) wNext
  have hexact := quadraticIntraSetExactMin_cloudAgg_sub_wStar D_kc hDc α wStar σ hσ W Pi
  change hierFADMMIntraSetRollout D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ μ 1 τ 0
      wNext (Pi 0) wNext - wStar =
    (σ 0 / (α + σ 0)) • (W 0 - wStar) +
      (1 - quadraticIntraSetStepRate D_kc α σ μ 0) ^ τ • (wNext - wHat)
  rw [show hierFADMMIntraSetRollout D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ μ 1 τ 0
      wNext (Pi 0) wNext - wStar =
    (wHat - wStar) + (hierFADMMIntraSetRollout D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ μ 1 τ 0
      wNext (Pi 0) wNext - wHat) by abel, hexact, hroll]

omit [CompleteSpace E] in
/-- End-to-end geometric convergence of the exact-subproblem top-layer ADMM trajectory
$\mathbf{w}_0^{t+1} = \hat{\mathbf{w}}_0^{t+1}$ to $\mathbf{w}^*$ when $\alpha > 0$ and
$\sigma_0 > 0$. -/
theorem tendsto_quadraticExactADMM_wStar {α σ₀ : ℝ} (hα : 0 < α) (hσ : 0 < σ₀)
    (wStar wInit : E) :
    Tendsto (fun t : ℕ ↦ wStar + (σ₀ / (α + σ₀)) ^ t • (wInit - wStar)) atTop (nhds wStar) := by
  have hden : 0 < α + σ₀ := add_pos hα hσ
  have hr : |σ₀ / (α + σ₀)| < 1 := by rw [abs_of_pos (div_pos hσ hden), div_lt_one hden]; linarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
  have hsmul :
      Tendsto (fun t : ℕ ↦ wStar + (σ₀ / (α + σ₀)) ^ t • (wInit - wStar)) atTop
        (nhds (wStar + 0)) := by
    simpa [zero_smul] using tendsto_const_nhds.add (hpow.smul_const (wInit - wStar))
  rwa [add_zero] at hsmul

/-- Closed-form one-step contraction of `HierFADMM` ($C = 1$, $L = 1$, $\tau$ intra-set steps) with
$\boldsymbol{\pi}_0 = \mathbf{0}$: $\mathbf{w}_0^{t+1} - \mathbf{w}^* =
\frac{\sigma_0 + (1 - \eta_0)^\tau \alpha}{\alpha + \sigma_0}(\mathbf{w}_0^t - \mathbf{w}^*)$. -/
theorem hierFADMMGlobalStep_zeroDual_sub_wStar {N : Fin 1 → ℕ}
    (D_kc : ∀ c : Fin 1, Fin (N c) → ℝ) (hN : 0 < N 0)
    (hDkc : ∀ k : Fin (N 0), D_kc 0 k ≠ 0) (hDc : clusterSize D_kc 0 ≠ 0)
    (α : ℝ) (wStar : E) (σ : Fin 1 → ℝ) (hσ : σ 0 ≠ 0) (hγ : α + σ 0 ≠ 0)
    (μ : ℝ) (τ : ℕ) (W : Fin 1 → E) :
    (hierFADMMGlobalStep D_kc (fun _ _ ↦ quadraticClientObj α wStar) σ μ 1 τ W (fun _ ↦ 0)).2.1 0 -
        wStar =
      ((σ 0 + (1 - quadraticIntraSetStepRate D_kc α σ μ 0) ^ τ * α) / (α + σ 0)) •
        (W 0 - wStar) := by
  rw [hierFADMMGlobalStep_quadratic_sub_wStar D_kc hN hDkc hDc α wStar σ hσ hγ μ τ W (fun _ ↦ 0)]
  have hcloud : hierFADMMCloudAgg σ W (fun _ ↦ 0) = W 0 := by
    rw [hierFADMMCloudAgg_fin_one hσ, smul_zero, add_zero]
  have hdiff :
      hierFADMMCloudAgg σ W (fun _ ↦ 0) -
          quadraticIntraSetExactMin D_kc α wStar σ 0 (hierFADMMCloudAgg σ W (fun _ ↦ 0)) 0 =
        (α / (α + σ 0)) • (W 0 - wStar) := by
    have hexact := quadraticIntraSetExactMin_cloudAgg_sub_wStar D_kc hDc α wStar σ hσ W (fun _ ↦ 0)
    have hsub :
        hierFADMMCloudAgg σ W (fun _ ↦ 0) -
            quadraticIntraSetExactMin D_kc α wStar σ 0 (hierFADMMCloudAgg σ W (fun _ ↦ 0)) 0 =
          (W 0 - wStar) -
            (quadraticIntraSetExactMin D_kc α wStar σ 0 (hierFADMMCloudAgg σ W (fun _ ↦ 0)) 0 -
              wStar) := by rw [hcloud]; abel
    have hcoeff : 1 - σ 0 / (α + σ 0) = α / (α + σ 0) := by field_simp; ring
    rw [hsub, hexact, ← hcoeff, sub_smul, one_smul]
  rw [hdiff, smul_smul, ← add_smul]; congr 1; ring

omit [CompleteSpace E] in
/-- When $\alpha > 0$, $\sigma_0 > 0$, $\tau \ge 1$, and $|1 - \eta_0| < 1$, the global contraction
factor $\rho = \frac{\sigma_0 + (1 - \eta_0)^\tau \alpha}{\alpha + \sigma_0}$ satisfies
$|\rho| < 1$, guaranteeing geometric convergence to $\mathbf{w}^*$. -/
theorem tendsto_quadraticHierFADMM_zeroDual_wStar {N : Fin 1 → ℕ}
    (D_kc : ∀ c : Fin 1, Fin (N c) → ℝ) {α : ℝ} (hα : 0 < α) (wStar : E)
    (σ : Fin 1 → ℝ) (hσ : 0 < σ 0) (μ : ℝ) {τ : ℕ} (hτ : 0 < τ)
    (hη : |1 - quadraticIntraSetStepRate D_kc α σ μ 0| < 1) (wInit : E) :
    Tendsto
      (fun t : ℕ ↦
        wStar +
          (((σ 0 + (1 - quadraticIntraSetStepRate D_kc α σ μ 0) ^ τ * α) / (α + σ 0)) ^ t) •
            (wInit - wStar))
      atTop (nhds wStar) := by
  set r := 1 - quadraticIntraSetStepRate D_kc α σ μ 0
  set ρ := (σ 0 + r ^ τ * α) / (α + σ 0)
  have hden : 0 < α + σ 0 := add_pos hα hσ
  have hr_pow : |r ^ τ| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg r) hη hτ.ne'
  have hρ : |ρ| < 1 := by
    rw [abs_div, abs_of_pos hden, div_lt_one hden]
    have htri : |σ 0 + r ^ τ * α| ≤ |σ 0| + |r ^ τ * α| := abs_add_le _ _
    rw [abs_of_pos hσ, abs_mul, abs_of_pos hα] at htri; nlinarith
  have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ
  have hsmul :
      Tendsto (fun t : ℕ ↦ wStar + ρ ^ t • (wInit - wStar)) atTop (nhds (wStar + 0)) := by
    simpa [zero_smul] using tendsto_const_nhds.add (hpow.smul_const (wInit - wStar))
  rwa [add_zero] at hsmul

end QuadraticCalculus

/-- Under the benchmark hyperparameters ($\mu = 0.01$, $\sigma_c = 0.1$, $\alpha = \lambda = 0.001$,
$C = 5$, $N_c = 30$) with uniform client dataset sizes $d > 0$, the effective intra-set step rate
satisfies the contraction condition $|1 - \eta_c| < 1$. -/
theorem table1LearningRate_quadratic_contraction {d : ℝ} (hd : 0 < d)
    (c : Fin table1NumClusters) :
    |1 -
        quadraticIntraSetStepRate
          (fun (_ : Fin table1NumClusters) (_ : Fin table1ClientsPerCluster) ↦ d)
          table1RegPenalty (fun _ ↦ table1ClusterPenalty) table1LearningRate c| < 1 := by
  have hNC : (table1ClientsPerCluster : ℝ) = 30 := rfl
  have hC : (table1NumClusters : ℝ) = 5 := rfl
  have hμ : table1LearningRate = 0.01 := rfl
  have hσ : table1ClusterPenalty = 0.1 := rfl
  have hα : table1RegPenalty = 0.001 := rfl
  have hDc :
      clusterSize (fun (_ : Fin table1NumClusters) (_ : Fin table1ClientsPerCluster) ↦ d) c =
        30 * d := by
    rw [clusterSize_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hNC]
  have hD :
      totalSize (fun (_ : Fin table1NumClusters) (_ : Fin table1ClientsPerCluster) ↦ d) =
        150 * d := by
    rw [totalSize_def, Finset.sum_congr rfl fun c' _ ↦ by
      rw [clusterSize_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hNC], Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hC]
    ring
  have hdiv : (150 * d) / (30 * d) = 5 := by
    have hd_ne : d ≠ 0 := hd.ne'; field_simp; norm_num
  rw [quadraticIntraSetStepRate_def, hD, hDc, hdiv, hμ, hσ, hα]; norm_num

end Papers.arxiv_2409_18796

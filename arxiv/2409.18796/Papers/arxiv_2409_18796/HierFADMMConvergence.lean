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

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2409_18796.ConvergenceAnalysis
public import Papers.arxiv_2409_18796.LogisticRegression

/-!
# End-to-End Convergence of `HierFADMM` ($L = 1$) and Logistic Regression Instantiation

This module proves end-to-end convergence of the actual `HierFADMM` ($L = 1$) algorithm from
Azimi-Abarghouyi, Bastianello, Johansson, and Fodor, *Hierarchical Federated ADMM*
(`arXiv:2409.18796v1`), under standard Lean axioms and without any assumed KKT point, assumed
subproblem minimizers, assumed error bounds, or Lyapunov perturbation bridges.

## Main declarations

* `Papers.arxiv_2409_18796.max_abs_one_sub_lt_one`,
  `Papers.arxiv_2409_18796.norm_gradStep_sub_le_max_of_strongConvexOn_of_hasLipschitzGrad`,
  `Papers.arxiv_2409_18796.existsUnique_grad_eq_zero_of_strongConvexOn_of_hasLipschitzGrad`:
  Sharp Hilbert-space gradient-descent contraction for `0 < η < 2 / M` and Banach fixed-point
  existence and uniqueness of stationary points for strongly convex smooth objectives.
* `Papers.arxiv_2409_18796.strongConvexOn_globalObj`,
  `Papers.arxiv_2409_18796.hasLipschitzGrad_globalObj`,
  `Papers.arxiv_2409_18796.exists_isTopLayerKKT_of_strongConvexOn_of_hasLipschitzGrad`,
  `Papers.arxiv_2409_18796.strongConvexOn_intraSetAugLagrangian_wc`,
  `Papers.arxiv_2409_18796.hasLipschitzGrad_intraSetAugLagrangian_wc`,
  `Papers.arxiv_2409_18796.existsUnique_intraSetAugLagrangian_stationary`,
  `Papers.arxiv_2409_18796.hierFADMMContractionRate`,
  `Papers.arxiv_2409_18796.hierFADMMIntraSetRollout_dist_le`:
  Strong convexity, gradient Lipschitzness, KKT and subproblem minimizer existence, and linear
  contraction of the `HierFADMM` ($L = 1$) intra-set rollout.
* `Papers.arxiv_2409_18796.norm_hierFADMMCloudAgg_sub_wStar_le`,
  `Papers.arxiv_2409_18796.norm_exactMin_sub_wStar_le`,
  `Papers.arxiv_2409_18796.proposition_1_hierFADMM_repaired_convergence`,
  `Papers.arxiv_2409_18796.proposition_1_hierFADMM_repaired_convergence_of_linear_schedule`,
  `Papers.arxiv_2409_18796.proposition_1_hierFADMM_logisticRegression_convergence`,
  `Papers.arxiv_2409_18796.proposition_1_hierFADMM_logisticRegression_table1_convergence`,
  `Papers.arxiv_2409_18796.table1_logisticRegression_nonvacuity_witness`:
  A priori Lyapunov bounds, automatic error summability via an exponential Gronwall bound,
  end-to-end `HierFADMM` ($L = 1$) convergence under summable and linear intra-set schedules,
  Section VII regularized logistic regression and Table I specializations, and a concrete
  intended-domain non-vacuity witness on $\mathbb{R}^2$.
-/

public section

namespace Papers.arxiv_2409_18796

open Finset Filter Topology InnerProductSpace
open scoped RealInnerProductSpace Gradient NNReal

/-! ### Sharp Gradient-Descent Contraction and Banach Fixed-Point Existence -/

section GradientContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `0 < m ≤ M` and step size `0 < η < 2 / M`, the sharp gradient-descent contraction factor
`max |1 - η * m| |1 - η * M|` is strictly less than `1`. -/
theorem max_abs_one_sub_lt_one {m M η : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hη : 0 < η)
    (hηM : η < 2 / M) : max |1 - η * m| |1 - η * M| < 1 := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hηM_lt : η * M < 2 := (lt_div_iff₀ hM).mp hηM
  have hηm_pos : 0 < η * m := mul_pos hη hm
  have hηm_le : η * m ≤ η * M := mul_le_mul_of_nonneg_left hmM hη.le
  rw [max_lt_iff, abs_lt, abs_lt]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Sharp Hilbert-space gradient-descent contraction for `m`-strongly convex, `M`-smooth
potentials across the entire stability range `0 < η < 2 / M`. -/
theorem norm_gradStep_sub_le_max_of_strongConvexOn_of_hasLipschitzGrad {m M η : ℝ} {φ : E → ℝ}
    {g : E → E} (hm : 0 < m) (hM : 0 < M) (hmM : m ≤ M) (hf : StrongConvexOn Set.univ m φ)
    (hsmooth : TauCeti.HasLipschitzGrad M φ g) (hη : 0 < η) (hηM : η < 2 / M) (x y : E) :
    ‖(x - η • g x) - (y - η • g y)‖ ≤ max |1 - η * m| |1 - η * M| * ‖x - y‖ := by
  have _ := hmM; have _ := hηM
  by_cases hle : η ≤ 2 / (m + M)
  · have hsq := TauCeti.norm_gradStep_sub_sq_le_of_strongConvexOn_of_hasLipschitzGrad
      hm hM hf hsmooth hη.le hle x y
    have hsq' : ‖(x - η • g x) - (y - η • g y)‖ ^ 2 ≤ (|1 - η * m| * ‖x - y‖) ^ 2 := by
      have habs : (1 - m * η) ^ 2 = |1 - η * m| ^ 2 := by rw [sq_abs]; ring
      simpa only [mul_pow, habs] using hsq
    have h1 : ‖(x - η • g x) - (y - η • g y)‖ ≤ |1 - η * m| * ‖x - y‖ := by
      simpa [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (mul_nonneg (abs_nonneg _) (norm_nonneg _))] using Real.sqrt_le_sqrt hsq'
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hge : 2 / (m + M) ≤ η := le_of_not_ge hle
    have hsum_pos : 0 < m + M := add_pos hm hM
    have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
      hm hM hf hsmooth x y
    have hstep_eq : (x - η • g x) - (y - η • g y) = (x - y) - η • (g x - g y) := by
      rw [smul_sub]; abel
    have hexp : ‖(x - η • g x) - (y - η • g y)‖ ^ 2 =
        ‖x - y‖ ^ 2 - 2 * η * ⟪g x - g y, x - y⟫ + η ^ 2 * ‖g x - g y‖ ^ 2 := by
      rw [hstep_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le,
        real_inner_smul_right, real_inner_comm, mul_pow]
      ring
    have hlip_sq : ‖g x - g y‖ ^ 2 ≤ M ^ 2 * ‖x - y‖ ^ 2 := by
      have hl := hsmooth.lipschitz x y
      have hnn : 0 ≤ M * ‖x - y‖ := mul_nonneg hM.le (norm_nonneg _)
      nlinarith [norm_nonneg (g x - g y)]
    have hcoeff_nonneg : 0 ≤ η * (η - 2 / (m + M)) := mul_nonneg hη.le (sub_nonneg.mpr hge)
    have h1 : 2 * η * (m * M / (m + M) * ‖x - y‖ ^ 2 + 1 / (m + M) * ‖g x - g y‖ ^ 2) ≤
        2 * η * ⟪g x - g y, x - y⟫ := mul_le_mul_of_nonneg_left hnest (by positivity)
    have h2 : η * (η - 2 / (m + M)) * ‖g x - g y‖ ^ 2 ≤
        η * (η - 2 / (m + M)) * (M ^ 2 * ‖x - y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hlip_sq hcoeff_nonneg
    have halg : (1 - 2 * η * m * M / (m + M)) * ‖x - y‖ ^ 2 +
        η * (η - 2 / (m + M)) * (M ^ 2 * ‖x - y‖ ^ 2) = (1 - η * M) ^ 2 * ‖x - y‖ ^ 2 := by
      have hne : m + M ≠ 0 := hsum_pos.ne'
      field_simp
      ring
    have hcombine : ‖x - y‖ ^ 2 - 2 * η * ⟪g x - g y, x - y⟫ + η ^ 2 * ‖g x - g y‖ ^ 2 ≤
        (1 - 2 * η * m * M / (m + M)) * ‖x - y‖ ^ 2 +
          η * (η - 2 / (m + M)) * ‖g x - g y‖ ^ 2 := by
      have hne : m + M ≠ 0 := hsum_pos.ne'
      have hsub : 2 * η * (m * M / (m + M) * ‖x - y‖ ^ 2 + 1 / (m + M) * ‖g x - g y‖ ^ 2) =
          2 * η * m * M / (m + M) * ‖x - y‖ ^ 2 + 2 * η / (m + M) * ‖g x - g y‖ ^ 2 := by
        field_simp
      have hsub2 : η ^ 2 * ‖g x - g y‖ ^ 2 - 2 * η / (m + M) * ‖g x - g y‖ ^ 2 =
          η * (η - 2 / (m + M)) * ‖g x - g y‖ ^ 2 := by ring
      linarith
    have hsq : ‖(x - η • g x) - (y - η • g y)‖ ^ 2 ≤ (|1 - η * M| * ‖x - y‖) ^ 2 := by
      have habs : (1 - η * M) ^ 2 = |1 - η * M| ^ 2 := by rw [sq_abs]
      rw [hexp, mul_pow, ← habs]
      linarith
    have hbound : ‖(x - η • g x) - (y - η • g y)‖ ≤ |1 - η * M| * ‖x - y‖ := by
      simpa [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (mul_nonneg (abs_nonneg _) (norm_nonneg _))] using Real.sqrt_le_sqrt hsq
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- On a real Hilbert space, every `m`-strongly convex (`m > 0`), `M`-smooth potential has a unique
stationary point `xStar` with `g xStar = 0`, proved via Banach's contraction mapping theorem on
the `1 / M` gradient step. -/
theorem existsUnique_grad_eq_zero_of_strongConvexOn_of_hasLipschitzGrad [CompleteSpace E]
    {m M : ℝ} {φ : E → ℝ} {g : E → E} (hm : 0 < m) (hM : 0 < M) (hmM : m ≤ M)
    (hf : StrongConvexOn Set.univ m φ) (hsmooth : TauCeti.HasLipschitzGrad M φ g) :
    ∃! xStar : E, g xStar = 0 := by
  let T : E → E := fun x ↦ x - (1 / M) • g x
  have hdiv_le : m / M ≤ 1 := (div_le_one hM).mpr hmM
  have hdiv_pos : 0 < m / M := div_pos hm hM
  let K : ℝ≥0 := ⟨1 - m / M, by linarith⟩
  have hK_lt : K < 1 := by
    change (1 - m / M : ℝ) < 1
    linarith
  have hη_le : 1 / M ≤ 2 / (m + M) := by
    rw [div_le_div_iff₀ hM (add_pos hm hM)]
    linarith
  have hlip : LipschitzWith K T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsq := TauCeti.norm_gradStep_sub_sq_le_of_strongConvexOn_of_hasLipschitzGrad
      hm hM hf hsmooth (by positivity) hη_le x y
    have h1m : 1 - m * (1 / M) = (K : ℝ) := by
      change 1 - m * (1 / M) = 1 - m / M
      ring
    rw [h1m] at hsq
    have hsq' : ‖T x - T y‖ ^ 2 ≤ ((K : ℝ) * ‖x - y‖) ^ 2 := by
      simpa only [T, mul_pow] using hsq
    simpa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg K.coe_nonneg (norm_nonneg _))] using Real.sqrt_le_sqrt hsq'
  have hcon : ContractingWith K T := ⟨hK_lt, hlip⟩
  obtain ⟨xStar, hfix, _, _⟩ := hcon.exists_fixedPoint (0 : E) (edist_ne_top 0 (T 0))
  have hgx : g xStar = 0 := by
    have hsub : xStar - (1 / M) • g xStar = xStar := hfix
    have hsmul : (1 / M) • g xStar = 0 := by
      have := sub_eq_zero.mpr hsub
      simpa [sub_sub_cancel_left] using this
    exact (smul_eq_zero.mp hsmul).resolve_left (one_div_ne_zero hM.ne')
  refine ⟨xStar, hgx, fun y hy ↦ ?_⟩
  have hcoer := TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn hf hsmooth.hasFDerivAt y xStar
  rw [hy, hgx, sub_zero, norm_zero] at hcoer
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hcoer hm)
    (norm_nonneg _)))

end GradientContraction

/-! ### Strong Convexity, Smoothness, KKT Existence, and Intra-Set Contraction -/

section ObjectiveProperties

variable {C : ℕ} {N : Fin C → ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem strongConvexOn_const_mul {m a : ℝ} {φ : E → ℝ} (ha : 0 ≤ a)
    (hφ : StrongConvexOn Set.univ m φ) : StrongConvexOn Set.univ (a * m) (fun x ↦ a * φ x) := by
  rw [strongConvexOn_iff_convex] at hφ ⊢
  have heq : (fun x : E ↦ a * φ x - a * m / 2 * ‖x‖ ^ 2) =
      fun x : E ↦ a * (φ x - m / 2 * ‖x‖ ^ 2) := by ext x; ring
  rw [heq]
  exact hφ.smul ha

private theorem strongConvexOn_add {m₁ m₂ : ℝ} {φ₁ φ₂ : E → ℝ}
    (h₁ : StrongConvexOn Set.univ m₁ φ₁) (h₂ : StrongConvexOn Set.univ m₂ φ₂) :
    StrongConvexOn Set.univ (m₁ + m₂) (fun x ↦ φ₁ x + φ₂ x) := by
  rw [strongConvexOn_iff_convex] at h₁ h₂ ⊢
  have heq : (fun x : E ↦ φ₁ x + φ₂ x - (m₁ + m₂) / 2 * ‖x‖ ^ 2) =
      fun x : E ↦ (φ₁ x - m₁ / 2 * ‖x‖ ^ 2) + (φ₂ x - m₂ / 2 * ‖x‖ ^ 2) := by ext x; ring
  rw [heq]
  exact h₁.add h₂

private theorem strongConvexOn_sum_finset {ι : Type*} (s : Finset ι) (m : ι → ℝ)
    (φ : ι → E → ℝ) (hφ : ∀ i ∈ s, StrongConvexOn Set.univ (m i) (φ i)) :
    StrongConvexOn Set.univ (∑ i ∈ s, m i) (fun x ↦ ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [strongConvexOn_iff_convex] using convexOn_const (0 : ℝ) convex_univ
  | insert a s' has ih =>
    simp_rw [Finset.sum_insert has]
    exact strongConvexOn_add (hφ a (Finset.mem_insert_self a s'))
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

private theorem strongConvexOn_intraSetObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (c : Fin C) (α : ℝ)
    (hD_nonneg : ∀ k, 0 ≤ D_kc c k) (hDc : clusterSize D_kc c ≠ 0)
    (hf : ∀ k, StrongConvexOn Set.univ α (f c k)) :
    StrongConvexOn Set.univ α (intraSetObj D_kc f c) := by
  have hDc_nonneg : 0 ≤ clusterSize D_kc c := clusterSize_nonneg D_kc c hD_nonneg
  have hsum := strongConvexOn_sum_finset Finset.univ
    (fun k : Fin (N c) ↦ (D_kc c k / clusterSize D_kc c) * α)
    (fun k w ↦ (D_kc c k / clusterSize D_kc c) * f c k w) fun k _ ↦
      strongConvexOn_const_mul (div_nonneg (hD_nonneg k) hDc_nonneg) (hf k)
  have hparam : ∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) * α = α := by
    rw [← Finset.sum_mul, sum_client_weight_eq_one D_kc c hDc, one_mul]
  have hfun : (fun w ↦ ∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) * f c k w) =
      intraSetObj D_kc f c := funext fun w ↦ (intraSetObj_def D_kc f c w).symm
  rwa [hparam, hfun] at hsum

/-- If all client dataset sizes are positive and every client objective $f_{kc}$ is
$\alpha$-strongly convex on $E$, then the global objective $F$ is $\alpha$-strongly convex on
$E$. -/
theorem strongConvexOn_globalObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (α : ℝ) (hC : 0 < C) (hN : ∀ c, 0 < N c)
    (hD : ∀ c k, 0 < D_kc c k) (hf : ∀ c k, StrongConvexOn Set.univ α (f c k)) :
    StrongConvexOn Set.univ α (globalObj D_kc f) := by
  have hD_nonneg : ∀ c k, 0 ≤ D_kc c k := fun c k ↦ (hD c k).le
  have hDc_pos : ∀ c, 0 < clusterSize D_kc c := fun c ↦ clusterSize_pos D_kc c (hN c) (hD c)
  have htot_pos : 0 < totalSize D_kc := totalSize_pos D_kc hC hN hD
  have hsum := strongConvexOn_sum_finset Finset.univ
    (fun c : Fin C ↦ (clusterSize D_kc c / totalSize D_kc) * α)
    (fun c w ↦ (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c w) fun c _ ↦
      strongConvexOn_const_mul (div_nonneg (hDc_pos c).le htot_pos.le)
        (strongConvexOn_intraSetObj D_kc f c α (hD_nonneg c) (hDc_pos c).ne' (hf c))
  have hparam : ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) * α = α := by
    rw [← Finset.sum_mul, sum_cluster_weight_eq_one D_kc htot_pos.ne', one_mul]
  have hfun :
      (fun w ↦ ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c w) =
      globalObj D_kc f := funext fun w ↦ (globalObj_def D_kc f w).symm
  rwa [hparam, hfun] at hsum

private theorem convexOn_inner_const_right (v : E) :
    ConvexOn ℝ Set.univ (fun u : E ↦ ⟪u, v⟫) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_left, real_inner_smul_left, le_refl]

/-- The intra-set augmented Lagrangian $\mathbf{u} \mapsto \mathcal{L}_c(\mathbf{w}, \mathbf{u},
\boldsymbol{\pi}_c)$ is $((D_c / D)\alpha + \sigma_c)$-strongly convex on $E$. -/
theorem strongConvexOn_intraSetAugLagrangian_wc (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C) (α : ℝ)
    (hC : 0 < C) (hN : ∀ c', 0 < N c') (hD : ∀ c' k, 0 < D_kc c' k)
    (hf : ∀ k, StrongConvexOn Set.univ α (f c k)) (w π_c : E) :
    StrongConvexOn Set.univ ((clusterSize D_kc c / totalSize D_kc) * α + σ c)
      (fun u ↦ intraSetAugLagrangian D_kc f σ c w u π_c) := by
  have hDc_pos : 0 < clusterSize D_kc c := clusterSize_pos D_kc c (hN c) (hD c)
  have htot_pos : 0 < totalSize D_kc := totalSize_pos D_kc hC hN hD
  have h1 : StrongConvexOn Set.univ ((clusterSize D_kc c / totalSize D_kc) * α)
      (fun u ↦ (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c u) :=
    strongConvexOn_const_mul (div_nonneg hDc_pos.le htot_pos.le)
      (strongConvexOn_intraSetObj D_kc f c α (fun k ↦ (hD c k).le) hDc_pos.ne' hf)
  have h2 : StrongConvexOn Set.univ (σ c)
      (fun u ↦ ⟪u - w, π_c⟫ + (σ c / 2) * ‖u - w‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    have heq : (fun u : E ↦ ⟪u - w, π_c⟫ + (σ c / 2) * ‖u - w‖ ^ 2 - σ c / 2 * ‖u‖ ^ 2) =
        fun u : E ↦ ⟪u, π_c - σ c • w⟫ + (-⟪w, π_c⟫ + (σ c / 2) * ‖w‖ ^ 2) := by
      ext u
      rw [inner_sub_left, norm_sub_sq_real, inner_sub_right, real_inner_smul_right]
      ring
    rw [heq]
    exact (convexOn_inner_const_right (π_c - σ c • w)).add (convexOn_const _ convex_univ)
  have hadd := strongConvexOn_add h1 h2
  have heq : (fun u : E ↦ intraSetAugLagrangian D_kc f σ c w u π_c) =
      fun u : E ↦ (clusterSize D_kc c / totalSize D_kc) * intraSetObj D_kc f c u +
        (⟪u - w, π_c⟫ + (σ c / 2) * ‖u - w‖ ^ 2) := by
    ext u; rw [intraSetAugLagrangian_def]; ring
  rwa [heq]

variable [CompleteSpace E]

private theorem hasFDerivAt_innerSL_iff_hasGradientAt {φ : E → ℝ} {v x : E} :
    HasFDerivAt φ (innerSL ℝ v) x ↔ HasGradientAt φ v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : innerSL ℝ v = toDual ℝ E v := by ext u; simp [toDual_apply_apply]
  rw [h]

private theorem hasLipschitzGrad_intraSetObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (c : Fin C) (M : ℝ)
    (hN : 0 < N c) (hD : ∀ k, 0 < D_kc c k)
    (hf : ∀ k, TauCeti.HasLipschitzGrad M (f c k) (gradient (f c k))) :
    TauCeti.HasLipschitzGrad M (intraSetObj D_kc f c) (gradient (intraSetObj D_kc f c)) := by
  have hDc_pos : 0 < clusterSize D_kc c := clusterSize_pos D_kc c hN hD
  have hM : 0 ≤ M := (hf ⟨0, hN⟩).nonneg
  have hdiff : ∀ k x, DifferentiableAt ℝ (f c k) x := fun k x ↦
    ((hf k).hasFDerivAt x).differentiableAt
  refine ⟨hM, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hasFDerivAt_innerSL_iff_hasGradientAt, gradient_intraSetObj D_kc f c x (fun k ↦ hdiff k x)]
    exact hasGradientAt_intraSetObj D_kc f c x (fun k ↦ gradient (f c k) x)
      fun k ↦ (hdiff k x).hasGradientAt
  · rw [gradient_intraSetObj D_kc f c x (fun k ↦ hdiff k x),
      gradient_intraSetObj D_kc f c y (fun k ↦ hdiff k y), ← Finset.sum_sub_distrib]
    have hsum : ‖∑ k : Fin (N c),
        ((D_kc c k / clusterSize D_kc c) • gradient (f c k) x -
          (D_kc c k / clusterSize D_kc c) • gradient (f c k) y)‖ ≤
        ∑ k : Fin (N c), (D_kc c k / clusterSize D_kc c) * (M * ‖x - y‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (div_nonneg (hD k).le hDc_pos.le)]
      exact mul_le_mul_of_nonneg_left ((hf k).lipschitz x y) (div_nonneg (hD k).le hDc_pos.le)
    rw [← Finset.sum_mul, sum_client_weight_eq_one D_kc c hDc_pos.ne', one_mul] at hsum
    exact hsum

/-- If all client dataset sizes are positive and every client objective $f_{kc}$ has
$M$-Lipschitz Fréchet gradient, then the global objective $F$ has $M$-Lipschitz Fréchet
gradient. -/
theorem hasLipschitzGrad_globalObj (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (M : ℝ) (hC : 0 < C) (hN : ∀ c, 0 < N c)
    (hD : ∀ c k, 0 < D_kc c k)
    (hf : ∀ c k, TauCeti.HasLipschitzGrad M (f c k) (gradient (f c k))) :
    TauCeti.HasLipschitzGrad M (globalObj D_kc f) (gradient (globalObj D_kc f)) := by
  have hDc_pos : ∀ c, 0 < clusterSize D_kc c := fun c ↦ clusterSize_pos D_kc c (hN c) (hD c)
  have htot_pos : 0 < totalSize D_kc := totalSize_pos D_kc hC hN hD
  have hFc : ∀ c, TauCeti.HasLipschitzGrad M (intraSetObj D_kc f c)
      (gradient (intraSetObj D_kc f c)) :=
    fun c ↦ hasLipschitzGrad_intraSetObj D_kc f c M (hN c) (hD c) (hf c)
  have hM : 0 ≤ M := (hFc ⟨0, hC⟩).nonneg
  have hdiff : ∀ c k x, DifferentiableAt ℝ (f c k) x := fun c k x ↦
    ((hf c k).hasFDerivAt x).differentiableAt
  refine ⟨hM, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hasFDerivAt_innerSL_iff_hasGradientAt, gradient_globalObj D_kc f x (fun c k ↦ hdiff c k x)]
    have hg := hasGradientAt_globalObj D_kc f x (fun c k ↦ gradient (f c k) x)
      fun c k ↦ (hdiff c k x).hasGradientAt
    simpa only [gradient_intraSetObj D_kc f _ x (fun k ↦ hdiff _ k x)] using hg
  · rw [gradient_globalObj D_kc f x (fun c k ↦ hdiff c k x),
      gradient_globalObj D_kc f y (fun c k ↦ hdiff c k y), ← Finset.sum_sub_distrib]
    have hsum : ‖∑ c : Fin C,
        ((clusterSize D_kc c / totalSize D_kc) • gradient (intraSetObj D_kc f c) x -
          (clusterSize D_kc c / totalSize D_kc) • gradient (intraSetObj D_kc f c) y)‖ ≤
        ∑ c : Fin C, (clusterSize D_kc c / totalSize D_kc) * (M * ‖x - y‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (div_nonneg (hDc_pos c).le htot_pos.le)]
      exact mul_le_mul_of_nonneg_left ((hFc c).lipschitz x y)
        (div_nonneg (hDc_pos c).le htot_pos.le)
    rw [← Finset.sum_mul, sum_cluster_weight_eq_one D_kc htot_pos.ne', one_mul] at hsum
    exact hsum

/-- Existence of a top-layer KKT equilibrium $(\mathbf{w}^*, \boldsymbol{\Pi}^*)$ for strongly
convex, smooth client objectives on a real Hilbert space. -/
theorem exists_isTopLayerKKT_of_strongConvexOn_of_hasLipschitzGrad
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (α M : ℝ)
    (hC : 0 < C) (hN : ∀ c, 0 < N c) (hD : ∀ c k, 0 < D_kc c k) (hα : 0 < α) (hαM : α ≤ M)
    (hf_sc : ∀ c k, StrongConvexOn Set.univ α (f c k))
    (hf_lip : ∀ c k, TauCeti.HasLipschitzGrad M (f c k) (gradient (f c k))) :
    ∃ wStar : E, ∃ PiStar : Fin C → E, IsTopLayerKKT D_kc f wStar PiStar := by
  have hM : 0 < M := lt_of_lt_of_le hα hαM
  obtain ⟨wStar, hwStar, _⟩ := existsUnique_grad_eq_zero_of_strongConvexOn_of_hasLipschitzGrad
    hα hM hαM (strongConvexOn_globalObj D_kc f α hC hN hD hf_sc)
    (hasLipschitzGrad_globalObj D_kc f M hC hN hD hf_lip)
  refine ⟨wStar, fun c ↦ -((clusterSize D_kc c / totalSize D_kc) •
    gradient (intraSetObj D_kc f c) wStar), ?_, fun c ↦ add_neg_cancel _⟩
  rw [Finset.sum_neg_distrib, ← gradient_globalObj D_kc f wStar
    (fun c k ↦ ((hf_lip c k).hasFDerivAt wStar).differentiableAt), hwStar, neg_zero]

/-- The intra-set augmented Lagrangian $\mathbf{u} \mapsto \mathcal{L}_c(\mathbf{w}, \mathbf{u},
\boldsymbol{\pi}_c)$ has $((D_c / D)M + \sigma_c)$-Lipschitz Fréchet gradient whenever
$\sigma_c \ge 0$ and all client objectives in cluster $c$ have $M$-Lipschitz Fréchet gradient. -/
theorem hasLipschitzGrad_intraSetAugLagrangian_wc (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C) (M : ℝ)
    (hC : 0 < C) (hN : ∀ c', 0 < N c') (hD : ∀ c' k, 0 < D_kc c' k) (hσc : 0 ≤ σ c)
    (hf : ∀ k, TauCeti.HasLipschitzGrad M (f c k) (gradient (f c k))) (w π_c : E) :
    TauCeti.HasLipschitzGrad ((clusterSize D_kc c / totalSize D_kc) * M + σ c)
      (fun u ↦ intraSetAugLagrangian D_kc f σ c w u π_c)
      (gradient (fun u ↦ intraSetAugLagrangian D_kc f σ c w u π_c)) := by
  have hDc_pos : 0 < clusterSize D_kc c := clusterSize_pos D_kc c (hN c) (hD c)
  have htot_pos : 0 < totalSize D_kc := totalSize_pos D_kc hC hN hD
  have hFc := hasLipschitzGrad_intraSetObj D_kc f c M (hN c) (hD c) hf
  have hM : 0 ≤ M := hFc.nonneg
  have hdiff : ∀ k x, DifferentiableAt ℝ (f c k) x := fun k x ↦
    ((hf k).hasFDerivAt x).differentiableAt
  refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hasFDerivAt_innerSL_iff_hasGradientAt,
      gradient_intraSetAugLagrangian_wc D_kc f σ c w x π_c (fun k ↦ hdiff k x)]
    have hg := hasGradientAt_intraSetAugLagrangian_wc D_kc f σ c w x π_c
      (fun k ↦ gradient (f c k) x) fun k ↦ (hdiff k x).hasGradientAt
    simpa only [gradient_intraSetObj D_kc f c x (fun k ↦ hdiff k x)] using hg
  · rw [gradient_intraSetAugLagrangian_wc D_kc f σ c w x π_c (fun k ↦ hdiff k x),
      gradient_intraSetAugLagrangian_wc D_kc f σ c w y π_c (fun k ↦ hdiff k y)]
    have hsub : ((clusterSize D_kc c / totalSize D_kc) • gradient (intraSetObj D_kc f c) x +
          π_c + σ c • (x - w)) -
        ((clusterSize D_kc c / totalSize D_kc) • gradient (intraSetObj D_kc f c) y +
          π_c + σ c • (y - w)) =
        (clusterSize D_kc c / totalSize D_kc) •
          (gradient (intraSetObj D_kc f c) x - gradient (intraSetObj D_kc f c) y) +
          σ c • (x - y) := by
      simp only [smul_sub]; abel
    rw [hsub]
    calc
      ‖(clusterSize D_kc c / totalSize D_kc) •
          (gradient (intraSetObj D_kc f c) x - gradient (intraSetObj D_kc f c) y) +
          σ c • (x - y)‖
          ≤ ‖(clusterSize D_kc c / totalSize D_kc) •
              (gradient (intraSetObj D_kc f c) x - gradient (intraSetObj D_kc f c) y)‖ +
            ‖σ c • (x - y)‖ := norm_add_le _ _
      _ = (clusterSize D_kc c / totalSize D_kc) *
            ‖gradient (intraSetObj D_kc f c) x - gradient (intraSetObj D_kc f c) y‖ +
            σ c * ‖x - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hDc_pos.le htot_pos.le),
          Real.norm_of_nonneg hσc]
      _ ≤ (clusterSize D_kc c / totalSize D_kc) * (M * ‖x - y‖) + σ c * ‖x - y‖ := by
        gcongr; exact hFc.lipschitz x y
      _ = ((clusterSize D_kc c / totalSize D_kc) * M + σ c) * ‖x - y‖ := by ring

/-- Existence and uniqueness of the exact intra-set augmented Lagrangian stationary point
$\widehat{\mathbf{w}}_c$ at cluster $c$. -/
theorem existsUnique_intraSetAugLagrangian_stationary (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (c : Fin C) (α M : ℝ)
    (hC : 0 < C) (hN : ∀ c', 0 < N c') (hD : ∀ c' k, 0 < D_kc c' k) (hσc : 0 < σ c)
    (hα : 0 < α) (hαM : α ≤ M) (hf_sc : ∀ k, StrongConvexOn Set.univ α (f c k))
    (hf_lip : ∀ k, TauCeti.HasLipschitzGrad M (f c k) (gradient (f c k))) (w π_c : E) :
    ∃! wHat : E, gradient (fun u ↦ intraSetAugLagrangian D_kc f σ c w u π_c) wHat = 0 := by
  have hDc_pos : 0 < clusterSize D_kc c := clusterSize_pos D_kc c (hN c) (hD c)
  have htot_pos : 0 < totalSize D_kc := totalSize_pos D_kc hC hN hD
  have hM : 0 < M := lt_of_lt_of_le hα hαM
  have hm_pos : 0 < (clusterSize D_kc c / totalSize D_kc) * α + σ c := by positivity
  have hM_pos : 0 < (clusterSize D_kc c / totalSize D_kc) * M + σ c := by positivity
  have hmM : (clusterSize D_kc c / totalSize D_kc) * α + σ c ≤
      (clusterSize D_kc c / totalSize D_kc) * M + σ c := by
    gcongr
  exact existsUnique_grad_eq_zero_of_strongConvexOn_of_hasLipschitzGrad hm_pos hM_pos hmM
    (strongConvexOn_intraSetAugLagrangian_wc D_kc f σ c α hC hN hD hf_sc w π_c)
    (hasLipschitzGrad_intraSetAugLagrangian_wc D_kc f σ c M hC hN hD hσc.le hf_lip w π_c)

/-- Sharp per-cluster intra-set contraction factor for `HierFADMM` ($L = 1$):
$q_c = \max\bigl(|1 - \mu(\alpha + \sigma_c D / D_c)|,\,|1 - \mu(M + \sigma_c D / D_c)|\bigr)$. -/
@[expose] noncomputable def hierFADMMContractionRate (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α M : ℝ) (σ : Fin C → ℝ) (μ : ℝ) (c : Fin C) : ℝ :=
  max |1 - μ * (α + σ c * (totalSize D_kc / clusterSize D_kc c))|
    |1 - μ * (M + σ c * (totalSize D_kc / clusterSize D_kc c))|

/-- Definitional expansion of `hierFADMMContractionRate`. -/
theorem hierFADMMContractionRate_def (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α M : ℝ) (σ : Fin C → ℝ) (μ : ℝ) (c : Fin C) :
    hierFADMMContractionRate D_kc α M σ μ c =
      max |1 - μ * (α + σ c * (totalSize D_kc / clusterSize D_kc c))|
        |1 - μ * (M + σ c * (totalSize D_kc / clusterSize D_kc c))| := rfl

/-- `hierFADMMContractionRate` is always non-negative. -/
theorem hierFADMMContractionRate_nonneg (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α M : ℝ) (σ : Fin C → ℝ) (μ : ℝ) (c : Fin C) :
    0 ≤ hierFADMMContractionRate D_kc α M σ μ c :=
  le_max_of_le_left (abs_nonneg _)

/-- Under `0 < α ≤ M`, `0 < σ c`, `0 < μ`, and the stability condition
`μ * (M + σ c * (D / D_c)) < 2`, `hierFADMMContractionRate` is strictly less than `1`. -/
theorem hierFADMMContractionRate_lt_one (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (α M : ℝ) (σ : Fin C → ℝ) (μ : ℝ) (c : Fin C) (hC : 0 < C) (hN : ∀ c', 0 < N c')
    (hD : ∀ c' k, 0 < D_kc c' k) (hσc : 0 < σ c) (hα : 0 < α) (hαM : α ≤ M) (hμ : 0 < μ)
    (hμ_stab : μ * (M + σ c * (totalSize D_kc / clusterSize D_kc c)) < 2) :
    hierFADMMContractionRate D_kc α M σ μ c < 1 := by
  have hDc_pos : 0 < clusterSize D_kc c := clusterSize_pos D_kc c (hN c) (hD c)
  have htot_pos : 0 < totalSize D_kc := totalSize_pos D_kc hC hN hD
  have hm_pos : 0 < α + σ c * (totalSize D_kc / clusterSize D_kc c) := by positivity
  have hmM : α + σ c * (totalSize D_kc / clusterSize D_kc c) ≤
      M + σ c * (totalSize D_kc / clusterSize D_kc c) := by linarith
  have hM_pos : 0 < M + σ c * (totalSize D_kc / clusterSize D_kc c) := lt_of_lt_of_le hm_pos hmM
  exact max_abs_one_sub_lt_one hm_pos hmM hμ ((lt_div_iff₀ hM_pos).mpr hμ_stab)

/-- Geometric contraction of the $\tau$-step `HierFADMM` ($L = 1$) intra-set rollout toward the
exact stationary point $\widehat{\mathbf{w}}_c$ of $\mathcal{L}_c(\mathbf{w}, \cdot,
\boldsymbol{\pi}_c)$. -/
theorem hierFADMMIntraSetRollout_dist_le (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (μ α M : ℝ) (τ : ℕ) (c : Fin C)
    (hC : 0 < C) (hN : ∀ c', 0 < N c') (hD : ∀ c' k, 0 < D_kc c' k) (hσc : 0 < σ c)
    (hα : 0 < α) (hαM : α ≤ M) (hf_sc : ∀ k, StrongConvexOn Set.univ α (f c k))
    (hf_lip : ∀ k, TauCeti.HasLipschitzGrad M (f c k) (gradient (f c k)))
    (hμ : 0 < μ) (hμ_stab : μ * (M + σ c * (totalSize D_kc / clusterSize D_kc c)) < 2)
    (w π_c wInit wHat : E)
    (hStat : gradient (fun u ↦ intraSetAugLagrangian D_kc f σ c w u π_c) wHat = 0) :
    ‖hierFADMMIntraSetRollout D_kc f σ μ 1 τ c w π_c wInit - wHat‖ ≤
      hierFADMMContractionRate D_kc α M σ μ c ^ τ * ‖wInit - wHat‖ := by
  have hDc_pos : 0 < clusterSize D_kc c := clusterSize_pos D_kc c (hN c) (hD c)
  have htot_pos : 0 < totalSize D_kc := totalSize_pos D_kc hC hN hD
  have hM : 0 < M := lt_of_lt_of_le hα hαM
  set m_c : ℝ := (clusterSize D_kc c / totalSize D_kc) * α + σ c
  set M_c : ℝ := (clusterSize D_kc c / totalSize D_kc) * M + σ c
  set η_c : ℝ := μ * (totalSize D_kc / clusterSize D_kc c)
  have hm_pos : 0 < m_c := by dsimp [m_c]; positivity
  have hM_pos : 0 < M_c := by dsimp [M_c]; positivity
  have hmM : m_c ≤ M_c := by dsimp [m_c, M_c]; gcongr
  have hη_pos : 0 < η_c := by dsimp [η_c]; positivity
  have hηm_eq : η_c * m_c = μ * (α + σ c * (totalSize D_kc / clusterSize D_kc c)) := by
    dsimp [η_c, m_c]; field_simp [hDc_pos.ne', htot_pos.ne']
  have hηM_eq : η_c * M_c = μ * (M + σ c * (totalSize D_kc / clusterSize D_kc c)) := by
    dsimp [η_c, M_c]; field_simp [hDc_pos.ne', htot_pos.ne']
  have hη_lt : η_c < 2 / M_c := (lt_div_iff₀ hM_pos).mpr (by rw [hηM_eq]; exact hμ_stab)
  have hstep_eq : ∀ u : E, hierFADMMIntraSetStep D_kc f σ μ 1 c w π_c u =
      u - η_c • gradient (fun v ↦ intraSetAugLagrangian D_kc f σ c w v π_c) u := fun u ↦
    hierFADMMIntraSetStep_one_eq_sub_gradient_intraSetAugLagrangian D_kc f σ μ c (hN c)
      (fun k ↦ (hD c k).ne') hDc_pos.ne' htot_pos.ne' w π_c u
      fun k ↦ ((hf_lip k).hasFDerivAt u).differentiableAt
  have hstep_le : ∀ u : E, ‖hierFADMMIntraSetStep D_kc f σ μ 1 c w π_c u - wHat‖ ≤
      hierFADMMContractionRate D_kc α M σ μ c * ‖u - wHat‖ := fun u ↦ by
    have hfix : wHat = wHat - η_c •
        gradient (fun v ↦ intraSetAugLagrangian D_kc f σ c w v π_c) wHat := by
      rw [hStat, smul_zero, sub_zero]
    rw [hstep_eq u]
    conv_lhs => rw [hfix]
    have hcon := norm_gradStep_sub_le_max_of_strongConvexOn_of_hasLipschitzGrad hm_pos hM_pos hmM
      (strongConvexOn_intraSetAugLagrangian_wc D_kc f σ c α hC hN hD hf_sc w π_c)
      (hasLipschitzGrad_intraSetAugLagrangian_wc D_kc f σ c M hC hN hD hσc.le hf_lip w π_c)
      hη_pos hη_lt u wHat
    simpa only [hierFADMMContractionRate_def, hηm_eq, hηM_eq] using hcon
  induction τ with
  | zero => simp
  | succ τ ih =>
    rw [hierFADMMIntraSetRollout_succ, pow_succ']
    calc
      ‖hierFADMMIntraSetStep D_kc f σ μ 1 c w π_c
          (hierFADMMIntraSetRollout D_kc f σ μ 1 τ c w π_c wInit) - wHat‖
          ≤ hierFADMMContractionRate D_kc α M σ μ c *
              ‖hierFADMMIntraSetRollout D_kc f σ μ 1 τ c w π_c wInit - wHat‖ := hstep_le _
      _ ≤ hierFADMMContractionRate D_kc α M σ μ c *
            (hierFADMMContractionRate D_kc α M σ μ c ^ τ * ‖wInit - wHat‖) :=
        mul_le_mul_of_nonneg_left ih (hierFADMMContractionRate_nonneg D_kc α M σ μ c)
      _ = hierFADMMContractionRate D_kc α M σ μ c *
            hierFADMMContractionRate D_kc α M σ μ c ^ τ * ‖wInit - wHat‖ := by ring

end ObjectiveProperties

/-! ### A Priori Lyapunov Bounds and End-to-End `HierFADMM` ($L = 1$) Convergence -/

section EndToEndConvergence

variable {C : ℕ} {N : Fin C → ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A priori Lyapunov bound on the cloud aggregate distance to $\mathbf{w}^*$: when
$\sum_{c=1}^{C} \boldsymbol{\pi}_c^* = \mathbf{0}$,
$\|\mathrm{hierFADMMCloudAgg}(\sigma, \mathbf{W}, \boldsymbol{\Pi}) - \mathbf{w}^*\| \le
\frac{2 \sum_{c} \sqrt{\sigma_c}}{\sum_{c} \sigma_c}
\sqrt{V(\mathbf{W}, \boldsymbol{\Pi})}$. -/
theorem norm_hierFADMMCloudAgg_sub_wStar_le (σ : Fin C → ℝ) (hC : 0 < C) (hσ : ∀ c, 0 < σ c)
    (wStar : E) (PiStar : Fin C → E) (hPiStar : ∑ c : Fin C, PiStar c = 0) (W Pi : Fin C → E) :
    ‖hierFADMMCloudAgg σ W Pi - wStar‖ ≤
      ((2 * ∑ c : Fin C, Real.sqrt (σ c)) / (∑ c : Fin C, σ c)) *
        Real.sqrt (admmLyapunov σ wStar PiStar W Pi) := by
  have hsum_pos : 0 < ∑ c : Fin C, σ c := sum_sigma_pos σ hC hσ
  have hdiff : hierFADMMCloudAgg σ W Pi - wStar =
      (1 / ∑ c : Fin C, σ c) • ∑ c : Fin C, (σ c • (W c - wStar) + (Pi c - PiStar c)) := by
    rw [hierFADMMCloudAgg_def]
    have h1 : ∑ c : Fin C, (σ c • (W c - wStar) + (Pi c - PiStar c)) =
        (∑ c : Fin C, (σ c • W c + Pi c)) - (∑ c : Fin C, σ c) • wStar := by
      simp_rw [smul_sub]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hPiStar,
        sub_zero, ← Finset.sum_smul, Finset.sum_add_distrib]
      abel
    rw [h1, smul_sub, smul_smul, one_div_mul_cancel hsum_pos.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hsum_pos.le)]
  have hterm : ∀ c : Fin C, ‖σ c • (W c - wStar) + (Pi c - PiStar c)‖ ≤
      2 * Real.sqrt (σ c) * Real.sqrt (admmLyapunov σ wStar PiStar W Pi) := fun c ↦ by
    have hVc_le : admmClusterLyapunov σ wStar PiStar c (W c) (Pi c) ≤
        admmLyapunov σ wStar PiStar W Pi :=
      Finset.single_le_sum
        (f := fun c' ↦ admmClusterLyapunov σ wStar PiStar c' (W c') (Pi c'))
        (fun c' _ ↦ admmClusterLyapunov_nonneg σ wStar PiStar c' (hσ c') (W c') (Pi c'))
        (Finset.mem_univ c)
    have htri : ‖σ c • (W c - wStar) + (Pi c - PiStar c)‖ ≤
        ‖Pi c - PiStar c‖ + σ c * ‖W c - wStar‖ := by
      have h1 := norm_add_le (σ c • (W c - wStar)) (Pi c - PiStar c)
      rw [norm_smul, Real.norm_of_nonneg (hσ c).le] at h1
      linarith
    have hbound := norm_sub_add_sigma_mul_norm_sub_le_sqrt_admmClusterLyapunov
      σ wStar PiStar c (hσ c) (W c) (Pi c)
    have hsqrt : Real.sqrt (admmClusterLyapunov σ wStar PiStar c (W c) (Pi c)) ≤
        Real.sqrt (admmLyapunov σ wStar PiStar W Pi) := Real.sqrt_le_sqrt hVc_le
    have hmul := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 * Real.sqrt (σ c))
    linarith
  have hsum_le : ‖∑ c : Fin C, (σ c • (W c - wStar) + (Pi c - PiStar c))‖ ≤
      (2 * ∑ c : Fin C, Real.sqrt (σ c)) * Real.sqrt (admmLyapunov σ wStar PiStar W Pi) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ ↦ hterm c).trans ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  calc
    (1 / ∑ c : Fin C, σ c) * ‖∑ c : Fin C, (σ c • (W c - wStar) + (Pi c - PiStar c))‖
        ≤ (1 / ∑ c : Fin C, σ c) *
            ((2 * ∑ c : Fin C, Real.sqrt (σ c)) * Real.sqrt (admmLyapunov σ wStar PiStar W Pi)) :=
      mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hsum_pos.le)
    _ = ((2 * ∑ c : Fin C, Real.sqrt (σ c)) / (∑ c : Fin C, σ c)) *
          Real.sqrt (admmLyapunov σ wStar PiStar W Pi) := by ring

variable [CompleteSpace E]

/-- A priori Lyapunov bound on the exact intra-set subproblem minimizer distance to $\mathbf{w}^*$:
$\|\mathbf{w}_{c,\mathrm{exact}} - \mathbf{w}^*\| \le
\frac{1}{\sqrt{\sigma_c}} \sqrt{V(\mathbf{W}, \boldsymbol{\Pi})}$. -/
theorem norm_exactMin_sub_wStar_le (D_kc : ∀ c : Fin C, Fin (N c) → ℝ)
    (f : ∀ c : Fin C, Fin (N c) → E → ℝ) (σ : Fin C → ℝ) (α : ℝ)
    (hC : 0 < C) (hN : ∀ c, 0 < N c) (hD : ∀ c k, 0 < D_kc c k) (hσ : ∀ c, 0 < σ c)
    (hα : 0 ≤ α) {wStar : E} {PiStar : Fin C → E} (hKKT : IsTopLayerKKT D_kc f wStar PiStar)
    (W Pi WExact : Fin C → E) (hf_star : ∀ c k, DifferentiableAt ℝ (f c k) wStar)
    (hf_exact : ∀ c k, DifferentiableAt ℝ (f c k) (WExact c))
    (hStat : ∀ c, gradient (fun u ↦ intraSetAugLagrangian D_kc f σ c
      (hierFADMMCloudAgg σ W Pi) u (Pi c)) (WExact c) = 0)
    (hMono : ∀ c k, ⟪gradient (f c k) (WExact c) - gradient (f c k) wStar, WExact c - wStar⟫ ≥
      α * ‖WExact c - wStar‖ ^ 2) (c : Fin C) :
    ‖WExact c - wStar‖ ≤ (1 / Real.sqrt (σ c)) * Real.sqrt (admmLyapunov σ wStar PiStar W Pi) := by
  have hD_nonneg : ∀ c' k, 0 ≤ D_kc c' k := fun c' k ↦ (hD c' k).le
  have hDc_pos : ∀ c', 0 < clusterSize D_kc c' := fun c' ↦ clusterSize_pos D_kc c' (hN c') (hD c')
  have htot_pos : 0 < totalSize D_kc := totalSize_pos D_kc hC hN hD
  set PiExact : Fin C → E := fun c' ↦
    hierFADMMDualUpdate σ c' (hierFADMMCloudAgg σ W Pi) (WExact c') (Pi c')
  have hexact := admmLyapunov_exact_step_le_of_strongMonotone D_kc f σ α hKKT
    (fun c' ↦ (hσ c').ne') (sum_sigma_ne_zero σ hC hσ) hD_nonneg (fun c' ↦ (hDc_pos c').ne')
    W Pi WExact hf_star hf_exact hStat hMono
  have h1 : 0 ≤ 2 * α *
      ∑ c' : Fin C, (clusterSize D_kc c' / totalSize D_kc) * ‖WExact c' - wStar‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun c' _ ↦
      mul_nonneg (div_nonneg (hDc_pos c').le htot_pos.le) (sq_nonneg _))
  have h2 : 0 ≤ ∑ c' : Fin C, σ c' * ‖W c' - hierFADMMCloudAgg σ W Pi‖ ^ 2 :=
    Finset.sum_nonneg fun c' _ ↦ mul_nonneg (hσ c').le (sq_nonneg _)
  have hV_le : admmLyapunov σ wStar PiStar WExact PiExact ≤ admmLyapunov σ wStar PiStar W Pi := by
    linarith
  have hVc_le : admmClusterLyapunov σ wStar PiStar c (WExact c) (PiExact c) ≤
      admmLyapunov σ wStar PiStar WExact PiExact :=
    Finset.single_le_sum
      (f := fun c' ↦ admmClusterLyapunov σ wStar PiStar c' (WExact c') (PiExact c'))
      (fun c' _ ↦ admmClusterLyapunov_nonneg σ wStar PiStar c' (hσ c') (WExact c') (PiExact c'))
      (Finset.mem_univ c)
  have hterm_le : σ c * ‖WExact c - wStar‖ ^ 2 ≤ admmLyapunov σ wStar PiStar W Pi := by
    have hcl : σ c * ‖WExact c - wStar‖ ^ 2 ≤
        admmClusterLyapunov σ wStar PiStar c (WExact c) (PiExact c) := by
      rw [admmClusterLyapunov_def]
      linarith [mul_nonneg (one_div_pos.mpr (hσ c)).le (sq_nonneg ‖PiExact c - PiStar c‖)]
    linarith
  have hsq_le : ‖WExact c - wStar‖ ^ 2 ≤ (1 / σ c) * admmLyapunov σ wStar PiStar W Pi := by
    have hmul := mul_le_mul_of_nonneg_left hterm_le (one_div_pos.mpr (hσ c)).le
    rwa [← mul_assoc, one_div_mul_cancel (hσ c).ne', one_mul] at hmul
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (one_div_nonneg.mpr (hσ c).le),
    Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
  exact hsqrt

/-- End-to-end zero-by-fiat repaired Proposition 1 for `HierFADMM` ($L = 1$): for positive dataset
sizes and penalty parameters, $\alpha$-strongly convex ($\alpha > 0$) and $M$-smooth client
objectives on a real Hilbert space, stable step size $\mu > 0$ with
$\mu (M + \sigma_c D / D_c) < 2$, and any intra-set iteration schedule $\tau : \mathbb{N} \to
\mathbb{N}$ satisfying $\sum_{t=0}^{\infty} q^{\tau(t)} < \infty$ for a uniform contraction bound
$q \in [0, 1)$, the actual `HierFADMM` ($L = 1$) iterates $(\mathbf{W}^t, \boldsymbol{\Pi}^t)$
converge to the unique optimal consensus solution $(\mathbf{w}^*, c \mapsto \mathbf{w}^*)$ of
Problem (8). -/
theorem proposition_1_hierFADMM_repaired_convergence
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (μ α M : ℝ) (hC : 0 < C) (hN : ∀ c, 0 < N c) (hD : ∀ c k, 0 < D_kc c k)
    (hσ : ∀ c, 0 < σ c) (hα : 0 < α) (hαM : α ≤ M)
    (hf_sc : ∀ c k, StrongConvexOn Set.univ α (f c k))
    (hf_lip : ∀ c k, TauCeti.HasLipschitzGrad M (f c k) (gradient (f c k)))
    (hμ_pos : 0 < μ)
    (hμ_stab : ∀ c, μ * (M + σ c * (totalSize D_kc / clusterSize D_kc c)) < 2)
    (q : ℝ) (hq_nonneg : 0 ≤ q) (hq_lt_one : q < 1)
    (hq : ∀ c, hierFADMMContractionRate D_kc α M σ μ c ≤ q)
    (τ : ℕ → ℕ) (hτ_sum : Summable (fun t ↦ q ^ (τ t)))
    (W Pi : ℕ → Fin C → E)
    (hW : ∀ t, W (t + 1) = (hierFADMMGlobalStep D_kc f σ μ 1 (τ t) (W t) (Pi t)).2.1)
    (hPi : ∀ t, Pi (t + 1) = (hierFADMMGlobalStep D_kc f σ μ 1 (τ t) (W t) (Pi t)).2.2) :
    ∃ wStar : E,
      IsTopConsensusSolution D_kc f wStar (fun _ ↦ wStar) ∧
      (∀ c : Fin C, Tendsto (fun t ↦ W t c) atTop (𝓝 wStar)) ∧
      Tendsto (fun t ↦ hierFADMMCloudAgg σ (W t) (Pi t)) atTop (𝓝 wStar) := by
  have _ := hq_lt_one
  obtain ⟨wStar, PiStar, hKKT⟩ := exists_isTopLayerKKT_of_strongConvexOn_of_hasLipschitzGrad
    D_kc f α M hC hN hD hα hαM hf_sc hf_lip
  have hdiff : ∀ c k u, DifferentiableAt ℝ (f c k) u := fun c k u ↦
    ((hf_lip c k).hasFDerivAt u).differentiableAt
  have hconv : ∀ c k u, 0 ≤ f c k u - f c k wStar - ⟪gradient (f c k) wStar, u - wStar⟫ := by
    intro c k u
    have hle := (hf_sc c k).add_inner_add_half_le_of_hasFDerivAt ((hf_lip c k).hasFDerivAt wStar) u
    have hnn : 0 ≤ α / 2 * ‖u - wStar‖ ^ 2 := by positivity
    linarith
  have hmono_all : ∀ c k u,
      ⟪gradient (f c k) u - gradient (f c k) wStar, u - wStar⟫ ≥ α * ‖u - wStar‖ ^ 2 :=
    fun c k u ↦ TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
      (hf_sc c k) (hf_lip c k).hasFDerivAt u wStar
  have hex : ∀ t c, ∃ wHat : E, gradient (fun u ↦ intraSetAugLagrangian D_kc f σ c
      (hierFADMMCloudAgg σ (W t) (Pi t)) u (Pi t c)) wHat = 0 := fun t c ↦
    (existsUnique_intraSetAugLagrangian_stationary D_kc f σ c α M hC hN hD (hσ c) hα hαM
      (hf_sc c) (hf_lip c) (hierFADMMCloudAgg σ (W t) (Pi t)) (Pi t c)).exists
  let WExact : ℕ → Fin C → E := fun t c ↦ Classical.choose (hex t c)
  have hStat : ∀ t c, gradient (fun u ↦ intraSetAugLagrangian D_kc f σ c
      (hierFADMMCloudAgg σ (W t) (Pi t)) u (Pi t c)) (WExact t c) = 0 :=
    fun t c ↦ Classical.choose_spec (hex t c)
  let e : ℕ → Fin C → E := fun t c ↦ W (t + 1) c - WExact t c
  have hW_step : ∀ t c, W (t + 1) c = hierFADMMIntraSetRollout D_kc f σ μ 1 (τ t) c
      (hierFADMMCloudAgg σ (W t) (Pi t)) (Pi t c) (hierFADMMCloudAgg σ (W t) (Pi t)) := by
    intro t c
    have ht := congr_fun (hW t) c
    simpa only [hierFADMMGlobalStep_def] using ht
  have hPi_step : ∀ t c, Pi (t + 1) c =
      hierFADMMDualUpdate σ c (hierFADMMCloudAgg σ (W t) (Pi t)) (W (t + 1) c) (Pi t c) := by
    intro t c
    have ht := congr_fun (hPi t) c
    simpa only [hierFADMMGlobalStep_def, hW_step t c] using ht
  have hW_decomp : ∀ t c, W (t + 1) c = WExact t c + e t c := fun t c ↦ by
    dsimp [e]; abel
  set V : ℕ → ℝ := fun t ↦ admmLyapunov σ wStar PiStar (W t) (Pi t)
  set PiExact : ℕ → Fin C → E := fun t c ↦
    hierFADMMDualUpdate σ c (hierFADMMCloudAgg σ (W t) (Pi t)) (WExact t c) (Pi t c)
  set K₁ : ℝ := (2 * ∑ c : Fin C, Real.sqrt (σ c)) / (∑ c : Fin C, σ c)
  have hK₁_nonneg : 0 ≤ K₁ := by
    dsimp [K₁]
    exact div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun c _ ↦ Real.sqrt_nonneg _))
      (sum_sigma_pos σ hC hσ).le
  set K₂ : ℝ := ∑ c : Fin C, 2 * Real.sqrt (σ c) * (K₁ + 1 / Real.sqrt (σ c))
  have hK₂_nonneg : 0 ≤ K₂ := Finset.sum_nonneg fun c _ ↦ by positivity
  have he_bound : ∀ t c, ‖e t c‖ ≤
      q ^ (τ t) * (K₁ + 1 / Real.sqrt (σ c)) * Real.sqrt (V t) := fun t c ↦ by
    have hdist := hierFADMMIntraSetRollout_dist_le D_kc f σ μ α M (τ t) c hC hN hD (hσ c) hα hαM
      (hf_sc c) (hf_lip c) hμ_pos (hμ_stab c) (hierFADMMCloudAgg σ (W t) (Pi t)) (Pi t c)
      (hierFADMMCloudAgg σ (W t) (Pi t)) (WExact t c) (hStat t c)
    have hpow : hierFADMMContractionRate D_kc α M σ μ c ^ (τ t) ≤ q ^ (τ t) :=
      pow_le_pow_left₀ (hierFADMMContractionRate_nonneg D_kc α M σ μ c) (hq c) (τ t)
    have hcloud := norm_hierFADMMCloudAgg_sub_wStar_le σ hC hσ wStar PiStar hKKT.1 (W t) (Pi t)
    have hexact := norm_exactMin_sub_wStar_le D_kc f σ α hC hN hD hσ hα.le hKKT
      (W t) (Pi t) (WExact t) (fun c' k ↦ hdiff c' k wStar) (fun c' k ↦ hdiff c' k (WExact t c'))
      (hStat t) (fun c' k ↦ hmono_all c' k (WExact t c')) c
    have hinit : ‖hierFADMMCloudAgg σ (W t) (Pi t) - WExact t c‖ ≤
        (K₁ + 1 / Real.sqrt (σ c)) * Real.sqrt (V t) := by
      have htri : ‖hierFADMMCloudAgg σ (W t) (Pi t) - WExact t c‖ ≤
          ‖hierFADMMCloudAgg σ (W t) (Pi t) - wStar‖ + ‖WExact t c - wStar‖ := by
        have hsub : hierFADMMCloudAgg σ (W t) (Pi t) - WExact t c =
            (hierFADMMCloudAgg σ (W t) (Pi t) - wStar) - (WExact t c - wStar) := by abel
        rw [hsub]; exact norm_sub_le _ _
      dsimp [K₁, V]; linarith
    dsimp [e]; rw [hW_step t c]
    calc
      ‖hierFADMMIntraSetRollout D_kc f σ μ 1 (τ t) c (hierFADMMCloudAgg σ (W t) (Pi t)) (Pi t c)
          (hierFADMMCloudAgg σ (W t) (Pi t)) - WExact t c‖
          ≤ hierFADMMContractionRate D_kc α M σ μ c ^ (τ t) *
              ‖hierFADMMCloudAgg σ (W t) (Pi t) - WExact t c‖ := hdist
      _ ≤ q ^ (τ t) * ((K₁ + 1 / Real.sqrt (σ c)) * Real.sqrt (V t)) :=
        mul_le_mul hpow hinit (norm_nonneg _) (pow_nonneg hq_nonneg _)
      _ = q ^ (τ t) * (K₁ + 1 / Real.sqrt (σ c)) * Real.sqrt (V t) := by ring
  have hVExact_le : ∀ t, admmLyapunov σ wStar PiStar (WExact t) (PiExact t) ≤ V t := fun t ↦ by
    have hD_nonneg : ∀ c' k, 0 ≤ D_kc c' k := fun c' k ↦ (hD c' k).le
    have hDc_pos : ∀ c', 0 < clusterSize D_kc c' := fun c' ↦ clusterSize_pos D_kc c' (hN c') (hD c')
    have htot_pos : 0 < totalSize D_kc := totalSize_pos D_kc hC hN hD
    have hdesc := admmLyapunov_exact_step_le_of_strongMonotone D_kc f σ α hKKT
      (fun c' ↦ (hσ c').ne') (sum_sigma_ne_zero σ hC hσ) hD_nonneg (fun c' ↦ (hDc_pos c').ne')
      (W t) (Pi t) (WExact t) (fun c' k ↦ hdiff c' k wStar) (fun c' k ↦ hdiff c' k (WExact t c'))
      (hStat t) (fun c' k ↦ hmono_all c' k (WExact t c'))
    have h1 : 0 ≤ 2 * α *
        ∑ c' : Fin C, (clusterSize D_kc c' / totalSize D_kc) * ‖WExact t c' - wStar‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun c' _ ↦
        mul_nonneg (div_nonneg (hDc_pos c').le htot_pos.le) (sq_nonneg _))
    have h2 : 0 ≤ ∑ c' : Fin C, σ c' * ‖W t c' - hierFADMMCloudAgg σ (W t) (Pi t)‖ ^ 2 :=
      Finset.sum_nonneg fun c' _ ↦ mul_nonneg (hσ c').le (sq_nonneg _)
    dsimp [V, PiExact]; linarith
  have hsqrt_step : ∀ t, Real.sqrt (V (t + 1)) ≤
      Real.exp (K₂ * q ^ (τ t)) * Real.sqrt (V t) := fun t ↦ by
    have hW_eq : W (t + 1) = fun c ↦ WExact t c + e t c := funext (hW_decomp t)
    have hPi_eq : Pi (t + 1) = fun c ↦ PiExact t c + σ c • e t c := funext fun c ↦ by
      rw [hPi_step t c, hW_decomp t c, hierFADMMDualUpdate_add_error]
    have hstep : Real.sqrt (V (t + 1)) ≤
        Real.sqrt (admmLyapunov σ wStar PiStar (WExact t) (PiExact t)) +
          ∑ c : Fin C, 2 * Real.sqrt (σ c) * ‖e t c‖ := by
      dsimp [V]; rw [hW_eq, hPi_eq]
      exact sqrt_admmLyapunov_inexact_step_le σ wStar PiStar hσ (WExact t) (PiExact t) (e t)
    have hsum_e : ∑ c : Fin C, 2 * Real.sqrt (σ c) * ‖e t c‖ ≤
        (K₂ * q ^ (τ t)) * Real.sqrt (V t) := by
      calc
        ∑ c : Fin C, 2 * Real.sqrt (σ c) * ‖e t c‖
            ≤ ∑ c : Fin C, 2 * Real.sqrt (σ c) *
                (q ^ (τ t) * (K₁ + 1 / Real.sqrt (σ c)) * Real.sqrt (V t)) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (he_bound t c) (by positivity)
        _ = (∑ c : Fin C, 2 * Real.sqrt (σ c) * (K₁ + 1 / Real.sqrt (σ c))) *
              q ^ (τ t) * Real.sqrt (V t) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun c _ ↦ by ring
        _ = (K₂ * q ^ (τ t)) * Real.sqrt (V t) := rfl
    have hlin : Real.sqrt (V (t + 1)) ≤ (1 + K₂ * q ^ (τ t)) * Real.sqrt (V t) := by
      have hle := Real.sqrt_le_sqrt (hVExact_le t)
      linarith
    have hexp : 1 + K₂ * q ^ (τ t) ≤ Real.exp (K₂ * q ^ (τ t)) := by
      linarith [Real.add_one_le_exp (K₂ * q ^ (τ t))]
    exact hlin.trans (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
  have hsqrt_range : ∀ t : ℕ, Real.sqrt (V t) ≤
      Real.exp (∑ s ∈ Finset.range t, K₂ * q ^ (τ s)) * Real.sqrt (V 0) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, Real.exp_add, mul_comm (Real.exp _), mul_assoc]
      exact (hsqrt_step t).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
  set B : ℝ := Real.exp (K₂ * ∑' s, q ^ (τ s)) * Real.sqrt (V 0)
  have hB_bound : ∀ t, Real.sqrt (V t) ≤ B := fun t ↦ by
    have hsum_le : ∑ s ∈ Finset.range t, K₂ * q ^ (τ s) ≤ K₂ * ∑' s, q ^ (τ s) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hτ_sum.sum_le_tsum (Finset.range t) fun s _ ↦ pow_nonneg hq_nonneg _) hK₂_nonneg
    exact (hsqrt_range t).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_le)
      (Real.sqrt_nonneg _))
  have he_sum : ∀ c, Summable (fun t ↦ ‖e t c‖) := fun c ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (hτ_sum.mul_left ((K₁ + 1 / Real.sqrt (σ c)) * B))
    calc
      ‖e t c‖ ≤ q ^ (τ t) * (K₁ + 1 / Real.sqrt (σ c)) * Real.sqrt (V t) := he_bound t c
      _ ≤ q ^ (τ t) * (K₁ + 1 / Real.sqrt (σ c)) * B :=
        mul_le_mul_of_nonneg_left (hB_bound t) (by positivity)
      _ = (K₁ + 1 / Real.sqrt (σ c)) * B * q ^ (τ t) := by ring
  obtain ⟨_, _, hW_tendsto, hCloud_tendsto, hSol⟩ :=
    inexactADMM_convergence_of_summable_error D_kc f σ α hC hN hD hσ hα hKKT
      (fun c k ↦ hdiff c k wStar) hconv W Pi WExact e (fun t c k ↦ hdiff c k (WExact t c))
      hStat (fun t c k ↦ hmono_all c k (WExact t c)) hW_decomp hPi_step he_sum
  exact ⟨wStar, hSol, hW_tendsto, hCloud_tendsto⟩

/-- End-to-end repaired Proposition 1 for `HierFADMM` ($L = 1$) under any at-least-linear
intra-set iteration schedule $\tau(t) \ge t$, automatically constructing the uniform contraction
rate $q = \max_c q_c < 1$ and proving $\sum_{t=0}^{\infty} q^{\tau(t)} < \infty$. -/
theorem proposition_1_hierFADMM_repaired_convergence_of_linear_schedule
    (D_kc : ∀ c : Fin C, Fin (N c) → ℝ) (f : ∀ c : Fin C, Fin (N c) → E → ℝ)
    (σ : Fin C → ℝ) (μ α M : ℝ) (hC : 0 < C) (hN : ∀ c, 0 < N c) (hD : ∀ c k, 0 < D_kc c k)
    (hσ : ∀ c, 0 < σ c) (hα : 0 < α) (hαM : α ≤ M)
    (hf_sc : ∀ c k, StrongConvexOn Set.univ α (f c k))
    (hf_lip : ∀ c k, TauCeti.HasLipschitzGrad M (f c k) (gradient (f c k)))
    (hμ_pos : 0 < μ)
    (hμ_stab : ∀ c, μ * (M + σ c * (totalSize D_kc / clusterSize D_kc c)) < 2)
    (τ : ℕ → ℕ) (hτ : ∀ t, t ≤ τ t) (W Pi : ℕ → Fin C → E)
    (hW : ∀ t, W (t + 1) = (hierFADMMGlobalStep D_kc f σ μ 1 (τ t) (W t) (Pi t)).2.1)
    (hPi : ∀ t, Pi (t + 1) = (hierFADMMGlobalStep D_kc f σ μ 1 (τ t) (W t) (Pi t)).2.2) :
    ∃ wStar : E,
      IsTopConsensusSolution D_kc f wStar (fun _ ↦ wStar) ∧
      (∀ c : Fin C, Tendsto (fun t ↦ W t c) atTop (𝓝 wStar)) ∧
      Tendsto (fun t ↦ hierFADMMCloudAgg σ (W t) (Pi t)) atTop (𝓝 wStar) := by
  have hne : (Finset.univ : Finset (Fin C)).Nonempty := by
    have : Nonempty (Fin C) := Fin.pos_iff_nonempty.mp hC
    exact Finset.univ_nonempty
  set q : ℝ := Finset.univ.sup' hne (hierFADMMContractionRate D_kc α M σ μ)
  have hq : ∀ c, hierFADMMContractionRate D_kc α M σ μ c ≤ q := fun c ↦
    Finset.le_sup' (hierFADMMContractionRate D_kc α M σ μ) (Finset.mem_univ c)
  have hq_nonneg : 0 ≤ q :=
    (hierFADMMContractionRate_nonneg D_kc α M σ μ ⟨0, hC⟩).trans (hq ⟨0, hC⟩)
  have hq_lt_one : q < 1 := (Finset.sup'_lt_iff hne).mpr fun c _ ↦
    hierFADMMContractionRate_lt_one D_kc α M σ μ c hC hN hD (hσ c) hα hαM hμ_pos (hμ_stab c)
  have hτ_sum : Summable (fun t ↦ q ^ (τ t)) :=
    Summable.of_nonneg_of_le (fun t ↦ pow_nonneg hq_nonneg _)
      (fun t ↦ pow_le_pow_of_le_one hq_nonneg hq_lt_one.le (hτ t))
      (summable_geometric_of_lt_one hq_nonneg hq_lt_one)
  exact proposition_1_hierFADMM_repaired_convergence D_kc f σ μ α M hC hN hD hσ hα hαM
    hf_sc hf_lip hμ_pos hμ_stab q hq_nonneg hq_lt_one hq τ hτ_sum W Pi hW hPi

/-! ### Section VII: Regularized Logistic Regression, Table I, and Non-Vacuity Witness -/

/-- End-to-end zero-by-fiat convergence of `HierFADMM` ($L = 1$) on Section VII $\ell_2$-regularized
logistic regression (Equation (25)) under bounded features $\|\mathbf{a}_{kc}^j\| \le R$, stable
step size $\mu (R^2 / 4 + \lambda + \sigma_c D / D_c) < 2$, and linear intra-set schedule
$\tau(t) \ge t$. -/
theorem proposition_1_hierFADMM_logisticRegression_convergence
    (d : ∀ c : Fin C, Fin (N c) → ℕ)
    (a : ∀ c : Fin C, ∀ k : Fin (N c), Fin (d c k) → E)
    (b : ∀ c : Fin C, ∀ k : Fin (N c), Fin (d c k) → ℝ)
    (lam R : ℝ) (σ : Fin C → ℝ) (μ : ℝ)
    (hC : 0 < C) (hN : ∀ c, 0 < N c) (hd : ∀ c k, 0 < d c k) (hσ : ∀ c, 0 < σ c)
    (hlam : 0 < lam) (hR : 0 ≤ R) (ha : ∀ c k j, ‖a c k j‖ ≤ R) (hμ : 0 < μ)
    (hμ_stab : ∀ c, μ * (R ^ 2 / 4 + lam +
      σ c * (totalSize (fun c' k' ↦ (d c' k' : ℝ)) /
        clusterSize (fun c' k' ↦ (d c' k' : ℝ)) c)) < 2)
    (τ : ℕ → ℕ) (hτ : ∀ t, t ≤ τ t) (W Pi : ℕ → Fin C → E)
    (hW : ∀ t, W (t + 1) = (hierFADMMGlobalStep (fun c k ↦ (d c k : ℝ))
      (fun c k ↦ logisticClientObj (d c k) (a c k) (b c k) lam) σ μ 1 (τ t) (W t) (Pi t)).2.1)
    (hPi : ∀ t, Pi (t + 1) = (hierFADMMGlobalStep (fun c k ↦ (d c k : ℝ))
      (fun c k ↦ logisticClientObj (d c k) (a c k) (b c k) lam) σ μ 1 (τ t) (W t) (Pi t)).2.2) :
    ∃ wStar : E,
      IsTopConsensusSolution (fun c k ↦ (d c k : ℝ))
        (fun c k ↦ logisticClientObj (d c k) (a c k) (b c k) lam) wStar (fun _ ↦ wStar) ∧
      (∀ c : Fin C, Tendsto (fun t ↦ W t c) atTop (𝓝 wStar)) ∧
      Tendsto (fun t ↦ hierFADMMCloudAgg σ (W t) (Pi t)) atTop (𝓝 wStar) := by
  have _ := hR
  exact proposition_1_hierFADMM_repaired_convergence_of_linear_schedule
    (fun c k ↦ (d c k : ℝ)) (fun c k ↦ logisticClientObj (d c k) (a c k) (b c k) lam)
    σ μ lam (R ^ 2 / 4 + lam) hC hN (fun c k ↦ Nat.cast_pos.mpr (hd c k)) hσ hlam
    (by linarith [div_nonneg (sq_nonneg R) (by norm_num : (0 : ℝ) ≤ 4)])
    (fun c k ↦ strongConvexOn_logisticClientObj (d c k) (a c k) (b c k) lam)
    (fun c k ↦ hasLipschitzGrad_logisticClientObj_of_norm_le (hd c k) (a c k) (b c k) hlam.le
      (ha c k))
    hμ hμ_stab τ hτ W Pi hW hPi

/-- Specialization of `proposition_1_hierFADMM_logisticRegression_convergence` to the Section VII
Table I benchmark parameters ($C = 5$, $N_c = 30$, $\mu = 0.01$, $\sigma_c = 0.1$,
$\lambda = 0.001$) with uniform client sample count $d > 0$ and feature norm bound
$\|\mathbf{a}_{kc}^j\| \le 25$. -/
theorem proposition_1_hierFADMM_logisticRegression_table1_convergence
    (d : ℕ) (hd : 0 < d)
    (a : Fin table1NumClusters → Fin table1ClientsPerCluster → Fin d → E)
    (b : Fin table1NumClusters → Fin table1ClientsPerCluster → Fin d → ℝ)
    (ha : ∀ c k j, ‖a c k j‖ ≤ 25)
    (τ : ℕ → ℕ) (hτ : ∀ t, t ≤ τ t) (W Pi : ℕ → Fin table1NumClusters → E)
    (hW : ∀ t, W (t + 1) = (hierFADMMGlobalStep (fun _ _ ↦ (d : ℝ))
      (fun c k ↦ logisticClientObj d (a c k) (b c k) table1RegPenalty)
      (fun _ ↦ table1ClusterPenalty) table1LearningRate 1 (τ t) (W t) (Pi t)).2.1)
    (hPi : ∀ t, Pi (t + 1) = (hierFADMMGlobalStep (fun _ _ ↦ (d : ℝ))
      (fun c k ↦ logisticClientObj d (a c k) (b c k) table1RegPenalty)
      (fun _ ↦ table1ClusterPenalty) table1LearningRate 1 (τ t) (W t) (Pi t)).2.2) :
    ∃ wStar : E,
      IsTopConsensusSolution (fun _ _ ↦ (d : ℝ))
        (fun c k ↦ logisticClientObj d (a c k) (b c k) table1RegPenalty) wStar (fun _ ↦ wStar) ∧
      (∀ c : Fin table1NumClusters, Tendsto (fun t ↦ W t c) atTop (𝓝 wStar)) ∧
      Tendsto (fun t ↦ hierFADMMCloudAgg (fun _ ↦ table1ClusterPenalty) (W t) (Pi t))
        atTop (𝓝 wStar) := by
  have hratio : ∀ c : Fin table1NumClusters,
      totalSize (fun (_ : Fin table1NumClusters) (_ : Fin table1ClientsPerCluster) ↦ (d : ℝ)) /
        clusterSize
          (fun (_ : Fin table1NumClusters) (_ : Fin table1ClientsPerCluster) ↦ (d : ℝ)) c =
        5 := by
    intro c
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hcl : clusterSize
        (fun (_ : Fin table1NumClusters) (_ : Fin table1ClientsPerCluster) ↦ (d : ℝ)) c =
        30 * (d : ℝ) := by
      simp [clusterSize_def, table1ClientsPerCluster_def]
    have htot : totalSize
        (fun (_ : Fin table1NumClusters) (_ : Fin table1ClientsPerCluster) ↦ (d : ℝ)) =
        5 * (30 * (d : ℝ)) := by
      simp [totalSize_def, clusterSize_def, table1NumClusters_def, table1ClientsPerCluster_def]
    rw [hcl, htot]
    field_simp
  refine proposition_1_hierFADMM_logisticRegression_convergence
    (fun _ _ ↦ d) a b table1RegPenalty 25 (fun _ ↦ table1ClusterPenalty) table1LearningRate
    table1NumClusters_pos (fun _ ↦ table1ClientsPerCluster_pos) (fun _ _ ↦ hd)
    (fun _ ↦ table1ClusterPenalty_pos) table1RegPenalty_pos (by norm_num) ha
    table1LearningRate_pos (fun c ↦ ?_) τ hτ W Pi hW hPi
  rw [hratio c]
  norm_num [table1LearningRate_def, table1RegPenalty_def, table1ClusterPenalty_def]

/-- Intended-domain joint non-vacuity witness for
`proposition_1_hierFADMM_logisticRegression_table1_convergence` on
$E = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;2)$ with Table I parameters
($C = 5$, $N_c = 30$, $d = 2$), distinct non-zero feature vectors satisfying
$\|\mathbf{a}_{kc}^j\| \le 25$, binary labels $b_{kc}^j \in \{0, 1\}$, and linear intra-set
schedule $\tau(t) = t + 1$. -/
theorem table1_logisticRegression_nonvacuity_witness :
    ∃ (a : Fin table1NumClusters → Fin table1ClientsPerCluster → Fin 2 →
        EuclideanSpace ℝ (Fin 2))
      (b : Fin table1NumClusters → Fin table1ClientsPerCluster → Fin 2 → ℝ)
      (W Pi : ℕ → Fin table1NumClusters → EuclideanSpace ℝ (Fin 2))
      (wStar : EuclideanSpace ℝ (Fin 2)),
      (∀ c k j, a c k j ≠ 0 ∧ ‖a c k j‖ ≤ 25) ∧
      (∀ c k, a c k 0 ≠ a c k 1) ∧
      (∀ c k j, b c k j = 0 ∨ b c k j = 1) ∧
      (∀ t, W (t + 1) = (hierFADMMGlobalStep (fun _ _ ↦ (2 : ℝ))
        (fun c k ↦ logisticClientObj 2 (a c k) (b c k) table1RegPenalty)
        (fun _ ↦ table1ClusterPenalty) table1LearningRate 1 (t + 1) (W t) (Pi t)).2.1) ∧
      (∀ t, Pi (t + 1) = (hierFADMMGlobalStep (fun _ _ ↦ (2 : ℝ))
        (fun c k ↦ logisticClientObj 2 (a c k) (b c k) table1RegPenalty)
        (fun _ ↦ table1ClusterPenalty) table1LearningRate 1 (t + 1) (W t) (Pi t)).2.2) ∧
      IsTopConsensusSolution (fun _ _ ↦ (2 : ℝ))
        (fun c k ↦ logisticClientObj 2 (a c k) (b c k) table1RegPenalty) wStar (fun _ ↦ wStar) ∧
      (∀ c : Fin table1NumClusters, Tendsto (fun t ↦ W t c) atTop (𝓝 wStar)) ∧
      Tendsto (fun t ↦ hierFADMMCloudAgg (fun _ ↦ table1ClusterPenalty) (W t) (Pi t))
        atTop (𝓝 wStar) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  let a : Fin table1NumClusters → Fin table1ClientsPerCluster → Fin 2 →
      EuclideanSpace ℝ (Fin 2) := fun c k j ↦
    (((c.1 + 1 : ℕ) : ℝ) / 5 + (j.1 : ℝ)) • e0 + (((k.1 + 1 : ℕ) : ℝ) / 30) • e1
  let b : Fin table1NumClusters → Fin table1ClientsPerCluster → Fin 2 → ℝ :=
    fun _ _ j ↦ (j.1 : ℝ)
  let step : ℕ → (Fin table1NumClusters → EuclideanSpace ℝ (Fin 2)) ×
      (Fin table1NumClusters → EuclideanSpace ℝ (Fin 2)) →
      (Fin table1NumClusters → EuclideanSpace ℝ (Fin 2)) ×
      (Fin table1NumClusters → EuclideanSpace ℝ (Fin 2)) := fun t st ↦
    let res := hierFADMMGlobalStep (fun _ _ ↦ (2 : ℝ))
      (fun c k ↦ logisticClientObj 2 (a c k) (b c k) table1RegPenalty)
      (fun _ ↦ table1ClusterPenalty) table1LearningRate 1 (t + 1) st.1 st.2
    (res.2.1, res.2.2)
  let traj : ℕ → (Fin table1NumClusters → EuclideanSpace ℝ (Fin 2)) ×
      (Fin table1NumClusters → EuclideanSpace ℝ (Fin 2)) :=
    Nat.rec (fun _ ↦ 0, fun _ ↦ 0) step
  let W : ℕ → Fin table1NumClusters → EuclideanSpace ℝ (Fin 2) := fun t ↦ (traj t).1
  let Pi : ℕ → Fin table1NumClusters → EuclideanSpace ℝ (Fin 2) := fun t ↦ (traj t).2
  have ha_norm : ∀ c k j, ‖a c k j‖ ≤ 25 := fun c k j ↦ by
    have hc : ((c.1 + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast c.2
    have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ 30 := by exact_mod_cast k.2
    have hj : (j.1 : ℝ) ≤ 1 := by
      have : j.1 ≤ 1 := Nat.le_of_lt_succ j.2
      exact_mod_cast this
    have h0 : ‖e0‖ = 1 := by simp [e0]
    have h1 : ‖e1‖ = 1 := by simp [e1]
    have htri := norm_add_le
      ((((c.1 + 1 : ℕ) : ℝ) / 5 + (j.1 : ℝ)) • e0) ((((k.1 + 1 : ℕ) : ℝ) / 30) • e1)
    rw [norm_smul, norm_smul, h0, h1, mul_one, mul_one,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at htri
    dsimp [a]
    linarith
  have ha_ne : ∀ c k j, a c k j ≠ 0 := fun c k j h ↦ by
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have hk_pos : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) / 30 := by positivity
    simp [a, e0, e1] at hcoord
    linarith
  have ha_dist : ∀ c k, a c k 0 ≠ a c k 1 := fun c k h ↦ by
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [a, e0, e1] at hcoord
  have hb_bin : ∀ c k j, b c k j = 0 ∨ b c k j = 1 := fun _ _ j ↦ by
    fin_cases j <;> simp [b]
  have hW : ∀ t, W (t + 1) = (hierFADMMGlobalStep (fun _ _ ↦ (2 : ℝ))
      (fun c k ↦ logisticClientObj 2 (a c k) (b c k) table1RegPenalty)
      (fun _ ↦ table1ClusterPenalty) table1LearningRate 1 (t + 1) (W t) (Pi t)).2.1 :=
    fun _ ↦ rfl
  have hPi : ∀ t, Pi (t + 1) = (hierFADMMGlobalStep (fun _ _ ↦ (2 : ℝ))
      (fun c k ↦ logisticClientObj 2 (a c k) (b c k) table1RegPenalty)
      (fun _ ↦ table1ClusterPenalty) table1LearningRate 1 (t + 1) (W t) (Pi t)).2.2 :=
    fun _ ↦ rfl
  obtain ⟨wStar, hSol, hW_lim, hCloud_lim⟩ :=
    proposition_1_hierFADMM_logisticRegression_table1_convergence 2 (by decide) a b ha_norm
      (fun t ↦ t + 1) Nat.le_succ W Pi hW hPi
  exact ⟨a, b, W, Pi, wStar, fun c k j ↦ ⟨ha_ne c k j, ha_norm c k j⟩, ha_dist, hb_bin,
    hW, hPi, hSol, hW_lim, hCloud_lim⟩

end EndToEndConvergence

end Papers.arxiv_2409_18796

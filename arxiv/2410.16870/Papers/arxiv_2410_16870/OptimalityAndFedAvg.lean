module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Khellaf, Aurélien Bellet, Julie Josse,
   "Federated Causal Inference: Multi-Study ATE Estimation beyond Meta-Analysis",
   arXiv:2410.16870 (v1), https://arxiv.org/abs/2410.16870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2410_16870.Estimators

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Meta-IVW Optimality, Non-Asymptotic Loewner Dominance, and Full-Batch FedAvg Convergence

Formalization of three core results from `arXiv:2410.16870v1`:
1. **Proposition 1 (`prop:meta_ivw_min_var`, `appendix.tex:133-167`)**: minimum-variance optimality
   and uniqueness of Meta-IVW on `ProbabilityTheory.variance`.
2. **Joint/Loewner inverse convexity and non-asymptotic OLS covariance dominance
   (`appendix.tex:196-250`)**: `quadForm_inv_sum_le`, `posDef_inv_loewner_convex`, conditional OLS
   covariance (`covariance_multipleOlsEstimate`), and conditional/unconditional Loewner ordering.
3. **Full-batch FedAvg, Weyl max-eigenvalue subadditivity, and linear convergence (`alg:FedAvg`,
   `par:eta_gd`, `app:choice_of_learning_rate`, `appendix.tex:2161-2197`)**: $E = 1$ equivalence,
   `maxEig_sum_le`, spectral contraction, and convergence to `pooledOlsTheta`/`pooledATE`
   ($E = 1, T \to \infty$) and `oneShotSWTheta`/`oneShotSWATE` ($T = 1, E \to \infty$).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2410_16870

/-! ### 1. Proposition 1: Minimum-Variance Optimality of Meta-IVW -/

section MetaIVWOptimality

variable {κ : Type*} [Fintype κ]

/-- Normalized inverse-variance weights $u_k^{\mathrm{IVW}} = v_k^{-1} / \sum_l v_l^{-1}$. -/
noncomputable def ivwWeights (v : κ → ℝ) (k : κ) : ℝ := (v k)⁻¹ / ∑ l : κ, (v l)⁻¹

lemma metaIVWATE_eq_metaWeightedATE (v T : κ → ℝ) :
    metaIVWATE v T = metaWeightedATE (ivwWeights v) T := by
  simp only [metaIVWATE_def, metaWeightedATE_def, ivwWeights, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Inverse-variance weights sum to `1` whenever all variances `v k` are positive. -/
theorem sum_ivwWeights_eq_one [Nonempty κ] {v : κ → ℝ} (hv : ∀ k, 0 < v k) :
    ∑ k : κ, ivwWeights v k = 1 := by
  simp_rw [ivwWeights, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hv k)) Finset.univ_nonempty).ne'

private lemma sum_sq_mul_sub_inv_sum_inv [Nonempty κ] {v u : κ → ℝ} (hv : ∀ k, 0 < v k)
    (hu : ∑ k : κ, u k = 1) :
    (∑ k : κ, (u k) ^ 2 * v k) - (∑ k : κ, (v k)⁻¹)⁻¹ =
      ∑ k : κ, (u k - ivwWeights v k) ^ 2 * v k := by
  set S : ℝ := ∑ k : κ, (v k)⁻¹
  have hS : S ≠ 0 := (Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hv k)) Finset.univ_nonempty).ne'
  have hterm : ∀ k : κ, (u k - ivwWeights v k) ^ 2 * v k =
      (u k) ^ 2 * v k - 2 * S⁻¹ * u k + (S⁻¹) ^ 2 * (v k)⁻¹ := fun k ↦ by
    change (u k - (v k)⁻¹ / S) ^ 2 * v k = _; field_simp [(hv k).ne', hS]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hu, mul_one]
  rw [show (∑ x : κ, (v x)⁻¹) = S from rfl]; field_simp [hS]; ring

/-- Completion-of-square lower bound: $(\sum_k v_k^{-1})^{-1} \le \sum_k u_k^2 v_k$. -/
theorem sum_sq_mul_ge_inv_sum_inv [Nonempty κ] {v u : κ → ℝ} (hv : ∀ k, 0 < v k)
    (hu : ∑ k : κ, u k = 1) : (∑ k : κ, (v k)⁻¹)⁻¹ ≤ ∑ k : κ, (u k) ^ 2 * v k := by
  have hnn : 0 ≤ ∑ k : κ, (u k - ivwWeights v k) ^ 2 * v k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hv k).le
  linarith [sum_sq_mul_sub_inv_sum_inv hv hu]

/-- Uniqueness of optimal inverse-variance weights: equality holds iff `u = ivwWeights v`. -/
theorem sum_sq_mul_eq_inv_sum_inv_iff [Nonempty κ] {v u : κ → ℝ} (hv : ∀ k, 0 < v k)
    (hu : ∑ k : κ, u k = 1) :
    ∑ k : κ, (u k) ^ 2 * v k = (∑ k : κ, (v k)⁻¹)⁻¹ ↔ u = ivwWeights v := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; linarith [sum_sq_mul_sub_inv_sum_inv hv hu,
      show ∑ k : κ, (ivwWeights v k - ivwWeights v k) ^ 2 * v k = 0 by simp]⟩
  have h0 : ∑ k : κ, (u k - ivwWeights v k) ^ 2 * v k = 0 := by
    linarith [sum_sq_mul_sub_inv_sum_inv hv hu]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hv k).le] at h0
  exact funext fun k ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (h0 k (mem_univ k))).resolve_right (hv k).ne'))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {τHat : κ → Ω → ℝ}

/-- Unbiasedness of affine aggregations with common mean `τ` (`proof:meta_ivw_min_var`). -/
theorem integral_weighted_estimators {u : κ → ℝ} {τ : ℝ} (hInt : ∀ k, Integrable (τHat k) μ)
    (hmean : ∀ k, ∫ ω, τHat k ω ∂μ = τ) (hu : ∑ k : κ, u k = 1) :
    ∫ ω, (∑ k : κ, u k * τHat k ω) ∂μ = τ := by
  rw [integral_finsetSum _ fun k _ ↦ (hInt k).const_mul (u k)]
  simp_rw [integral_const_mul, hmean, ← Finset.sum_mul, hu, one_mul]

/-- Exact variance of a linear combination of independent `L²` estimators (`appendix.tex:137`). -/
theorem variance_weighted_estimators (u : κ → ℝ) (hindep : iIndepFun τHat μ)
    (hLp : ∀ k, MemLp (τHat k) 2 μ) :
    variance (fun ω ↦ ∑ k : κ, u k * τHat k ω) μ = ∑ k : κ, (u k) ^ 2 * variance (τHat k) μ := by
  rw [show (fun ω ↦ ∑ k : κ, u k * τHat k ω) = ∑ k : κ, fun ω ↦ u k * τHat k ω by ext; simp,
    IndepFun.variance_sum (fun k _ ↦ (hLp k).const_mul (u k)) fun k _ l _ hkl ↦
      (hindep.indepFun hkl).comp (measurable_const.mul measurable_id)
        (measurable_const.mul measurable_id)]
  exact Finset.sum_congr rfl fun k _ ↦ variance_const_mul (u k) (τHat k) μ

/-- Exact variance of Meta-IVW (`appendix.tex:161-165`). -/
theorem variance_ivw_estimators [Nonempty κ] (hindep : iIndepFun τHat μ)
    (hLp : ∀ k, MemLp (τHat k) 2 μ) (hvar : ∀ k, 0 < variance (τHat k) μ) :
    variance (fun ω ↦ ∑ k : κ, ivwWeights (fun l ↦ variance (τHat l) μ) k * τHat k ω) μ =
      (∑ k : κ, (variance (τHat k) μ)⁻¹)⁻¹ :=
  (variance_weighted_estimators _ hindep hLp).trans <|
    (sum_sq_mul_eq_inv_sum_inv_iff hvar (sum_ivwWeights_eq_one hvar)).mpr rfl

/-- **Proposition 1** (`prop:meta_ivw_min_var`, `appendix.tex:133-167`): Meta-IVW minimizes
variance among normalized linear aggregations ($\sum_k u_k = 1$) of independent `L²` estimators. -/
theorem meta_ivw_min_variance [Nonempty κ] {u : κ → ℝ} (hindep : iIndepFun τHat μ)
    (hLp : ∀ k, MemLp (τHat k) 2 μ) (hvar : ∀ k, 0 < variance (τHat k) μ)
    (hu : ∑ k : κ, u k = 1) :
    variance (fun ω ↦ ∑ k : κ, ivwWeights (fun l ↦ variance (τHat l) μ) k * τHat k ω) μ ≤
      variance (fun ω ↦ ∑ k : κ, u k * τHat k ω) μ := by
  rw [variance_ivw_estimators hindep hLp hvar, variance_weighted_estimators u hindep hLp]
  exact sum_sq_mul_ge_inv_sum_inv hvar hu

/-- Uniqueness in Proposition 1: equality holds iff `u = ivwWeights (Var[τHat ·])`. -/
theorem meta_ivw_min_variance_eq_iff [Nonempty κ] {u : κ → ℝ} (hindep : iIndepFun τHat μ)
    (hLp : ∀ k, MemLp (τHat k) 2 μ) (hvar : ∀ k, 0 < variance (τHat k) μ)
    (hu : ∑ k : κ, u k = 1) :
    variance (fun ω ↦ ∑ k : κ, u k * τHat k ω) μ =
      variance (fun ω ↦ ∑ k : κ, ivwWeights (fun l ↦ variance (τHat l) μ) k * τHat k ω) μ ↔
      u = ivwWeights (fun l ↦ variance (τHat l) μ) := by
  rw [variance_weighted_estimators u hindep hLp, variance_ivw_estimators hindep hLp hvar]
  exact sum_sq_mul_eq_inv_sum_inv_iff hvar hu

/-- Unnormalized Proposition 1 (`appendix.tex:135`): `metaIVWATE` dominates
$(\sum_k w_k \hat\tau_k) / \sum_k w_k$ whenever `∑ k, w k ≠ 0`. -/
theorem meta_ivw_min_variance_unnorm [Nonempty κ] {w : κ → ℝ} (hindep : iIndepFun τHat μ)
    (hLp : ∀ k, MemLp (τHat k) 2 μ) (hvar : ∀ k, 0 < variance (τHat k) μ)
    (hw : ∑ k : κ, w k ≠ 0) :
    variance (fun ω ↦ metaIVWATE (fun l ↦ variance (τHat l) μ) (fun l ↦ τHat l ω)) μ ≤
      variance (fun ω ↦ (∑ k : κ, w k * τHat k ω) / ∑ k : κ, w k) μ := by
  rw [show (fun ω ↦ metaIVWATE (fun l ↦ variance (τHat l) μ) (fun l ↦ τHat l ω)) = _ from
        funext fun _ ↦ metaIVWATE_eq_metaWeightedATE _ _,
    show (fun ω ↦ (∑ k : κ, w k * τHat k ω) / ∑ k : κ, w k) =
      fun ω ↦ ∑ k : κ, (w k / ∑ l : κ, w l) * τHat k ω from funext fun _ ↦ by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact meta_ivw_min_variance hindep hLp hvar (by rw [← Finset.sum_div, div_self hw])

end MetaIVWOptimality

/-! ### 2. Joint Convexity, Loewner Inverse Convexity, and OLS Covariance Dominance -/

section LoewnerConvexity

variable {κ α : Type*} [Fintype κ]

private lemma posDef_weighted_sum {w : κ → ℝ} {M : κ → Matrix α α ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw_pos : ∃ k, 0 < w k) (hM : ∀ k, (M k).PosDef) : (∑ k : κ, w k • M k).PosDef := by
  classical
  obtain ⟨k₀, hk₀⟩ := hw_pos; rw [← Finset.add_sum_erase _ _ (mem_univ k₀)]
  exact ((hM k₀).smul hk₀).add_posSemidef <|
    posSemidef_finset_sum fun k _ ↦ (hM k).posSemidef.smul (hw k)

variable [Fintype α] [DecidableEq α]

private lemma inv_smul_of_posDef {c : ℝ} (hc : c ≠ 0) {M : Matrix α α ℝ} (hM : M.PosDef) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hM_u := isUnit_det_of_posDef hM
  have hcM_u : IsUnit (c • M).det := by
    rw [Matrix.det_smul]; exact ((IsUnit.mk0 c hc).pow _).mul hM_u
  rw [← Matrix.mul_one (c • M)⁻¹, ← show (c • M) * (c⁻¹ • M⁻¹) = 1 by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        Matrix.mul_nonsing_inv M hM_u],
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hcM_u, Matrix.one_mul]

/-- Joint convexity of $(v, M) \mapsto v^{\mathsf{T}} M^{-1} v$ on positive definite matrices. -/
theorem quadForm_inv_sum_le {w : κ → ℝ} {M : κ → Matrix α α ℝ} (hw : ∀ k, 0 ≤ w k)
    (hw_pos : ∃ k, 0 < w k) (hM : ∀ k, (M k).PosDef) (v : κ → α → ℝ) :
    (∑ k : κ, w k • v k) ⬝ᵥ ((∑ k : κ, w k • M k)⁻¹ *ᵥ (∑ k : κ, w k • v k)) ≤
      ∑ k : κ, w k * (v k ⬝ᵥ ((M k)⁻¹ *ᵥ v k)) := by
  set S := ∑ k : κ, w k • M k; set V := ∑ k : κ, w k • v k; set u := S⁻¹ *ᵥ V
  have hSu : S *ᵥ u = V := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S
      (isUnit_det_of_posDef (posDef_weighted_sum hw hw_pos hM)), Matrix.one_mulVec]
  have hterm : ∀ k : κ, ((M k)⁻¹ *ᵥ v k - u) ⬝ᵥ (M k *ᵥ ((M k)⁻¹ *ᵥ v k - u)) =
      v k ⬝ᵥ ((M k)⁻¹ *ᵥ v k) - 2 * (u ⬝ᵥ v k) + u ⬝ᵥ (M k *ᵥ u) := fun k ↦ by
    have hMk : M k *ᵥ ((M k)⁻¹ *ᵥ v k) = v k := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef (hM k)),
        Matrix.one_mulVec]
    have hcross : ((M k)⁻¹ *ᵥ v k) ⬝ᵥ (M k *ᵥ u) = u ⬝ᵥ v k := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        show (M k)ᵀ = M k by simpa [Matrix.IsHermitian] using (hM k).isHermitian, hMk,
        dotProduct_comm]
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hMk, hcross,
      dotProduct_comm ((M k)⁻¹ *ᵥ v k) (v k)]; ring
  have hnn : 0 ≤ ∑ k : κ, w k * (((M k)⁻¹ *ᵥ v k - u) ⬝ᵥ (M k *ᵥ ((M k)⁻¹ *ᵥ v k - u))) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (quadForm_nonneg (hM k).posSemidef _)
  have hexp : ∑ k : κ, w k * (((M k)⁻¹ *ᵥ v k - u) ⬝ᵥ (M k *ᵥ ((M k)⁻¹ *ᵥ v k - u))) =
      (∑ k : κ, w k * (v k ⬝ᵥ ((M k)⁻¹ *ᵥ v k))) - V ⬝ᵥ u := by
    simp_rw [hterm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [show ∑ k : κ, w k * (2 * (u ⬝ᵥ v k)) = 2 * (u ⬝ᵥ V) by
        rw [show (∑ k : κ, w k * (2 * (u ⬝ᵥ v k))) = 2 * ∑ k : κ, w k * (u ⬝ᵥ v k) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        congr 1; simp_rw [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_sum]; rfl,
      show ∑ k : κ, w k * (u ⬝ᵥ (M k *ᵥ u)) = u ⬝ᵥ (S *ᵥ u) by
        simp only [S, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
          smul_eq_mul], hSu, dotProduct_comm u V]; ring
  linarith

/-- Unweighted joint convexity on positive definite matrices. -/
theorem quadForm_inv_sum_le_of_posDef [Nonempty κ] {M : κ → Matrix α α ℝ} (hM : ∀ k, (M k).PosDef)
    (v : κ → α → ℝ) :
    (∑ k : κ, v k) ⬝ᵥ ((∑ k : κ, M k)⁻¹ *ᵥ (∑ k : κ, v k)) ≤ ∑ k : κ, v k ⬝ᵥ ((M k)⁻¹ *ᵥ v k) := by
  simpa using quadForm_inv_sum_le (w := fun _ : κ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    ⟨Classical.arbitrary κ, zero_lt_one⟩ hM v

/-- Loewner convexity of matrix inverse (`appendix.tex:244`). -/
theorem posDef_inv_loewner_convex {w : κ → ℝ} {M : κ → Matrix α α ℝ} (hw : ∀ k, 0 ≤ w k)
    (hwsum : ∑ k : κ, w k = 1) (hM : ∀ k, (M k).PosDef) :
    ((∑ k : κ, w k • (M k)⁻¹) - (∑ k : κ, w k • M k)⁻¹).PosSemidef := by
  have hw_pos : ∃ k, 0 < w k := by
    by_contra hall; push Not at hall; simp [fun k ↦ le_antisymm (hall k) (hw k)] at hwsum
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(posSemidef_finset_sum fun k _ ↦ (hM k).inv.posSemidef.smul (hw k)).isHermitian.sub
      (posDef_weighted_sum hw hw_pos hM).inv.isHermitian, fun x ↦ ?_⟩
  have hq := quadForm_inv_sum_le hw hw_pos hM (fun _ ↦ x)
  rw [show (∑ k : κ, w k • x) = x by rw [← Finset.sum_smul, hwsum, one_smul]] at hq
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec,
    Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]; linarith

private lemma inv_sum_posDef_loewner_le {G : κ → Matrix α α ℝ} {c : κ → ℝ} {n : ℝ}
    (hG : ∀ k, (G k).PosDef) (hc : ∀ k, 0 < c k) (hcsum : ∑ k : κ, c k = n) (hn : 0 < n) :
    ((∑ k : κ, (c k / n) ^ 2 • (G k)⁻¹) - (∑ k : κ, G k)⁻¹).PosSemidef := by
  have hne : Nonempty κ := by
    by_contra h; have : IsEmpty κ := not_nonempty_iff.mp h; simp at hcsum; linarith
  have hGsum : (∑ k : κ, G k).PosDef := by
    simpa using posDef_weighted_sum (w := fun _ : κ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
      ⟨Classical.arbitrary κ, zero_lt_one⟩ hG
  have hconv := (posDef_inv_loewner_convex (w := fun k ↦ c k / n) (M := fun k ↦ (c k)⁻¹ • G k)
    (fun k ↦ div_nonneg (hc k).le hn.le) (by rw [← Finset.sum_div, hcsum, div_self hn.ne'])
    (fun k ↦ (hG k).smul (inv_pos.mpr (hc k)))).smul (inv_nonneg.mpr hn.le)
  rwa [show ∑ k : κ, (c k / n) • ((c k)⁻¹ • G k)⁻¹ = ∑ k : κ, ((c k) ^ 2 / n) • (G k)⁻¹ from
      Finset.sum_congr rfl fun k _ ↦ by
        rw [inv_smul_of_posDef (inv_ne_zero (hc k).ne') (hG k), inv_inv, smul_smul]; congr 1; ring,
    show (∑ k : κ, (c k / n) • ((c k)⁻¹ • G k))⁻¹ = n • (∑ k : κ, G k)⁻¹ by
      rw [show ∑ k : κ, (c k / n) • ((c k)⁻¹ • G k) = n⁻¹ • ∑ k : κ, G k by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
            rw [smul_smul]; congr 1; field_simp [(hc k).ne'],
        inv_smul_of_posDef (inv_ne_zero hn.ne') hGsum, inv_inv],
    smul_sub, Finset.smul_sum, smul_smul, inv_mul_cancel₀ hn.ne', one_smul,
    show ∑ k : κ, n⁻¹ • ((c k) ^ 2 / n) • (G k)⁻¹ = ∑ k : κ, (c k / n) ^ 2 • (G k)⁻¹ from
      Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]; congr 1; ring] at hconv

end LoewnerConvexity

section OLSCovarianceOrdering

variable {ι α Ω : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

private lemma multipleOlsEstimate_add_noise_eq {A : Matrix ι α ℝ} (hA : IsUnit (gramMatrix A).det)
    (θ : α → ℝ) (ε : ι → Ω → ℝ) (c : α) :
    (fun ω ↦ multipleOlsEstimate A (fun i ↦ (A *ᵥ θ) i + ε i ω) c) =
      fun ω ↦ θ c + ∑ i : ι, ((gramMatrix A)⁻¹ * Aᵀ) c i * ε i ω := funext fun ω ↦ by
  rw [show (fun i ↦ (A *ᵥ θ) i + ε i ω) = A *ᵥ θ + fun i ↦ ε i ω from rfl,
    multipleOlsEstimate_mulVec_add hA θ, Pi.add_apply, multipleOlsEstimate_def,
    Matrix.mulVec_mulVec]; rfl

/-- Finite-sample unbiasedness of `multipleOlsEstimate` (`proof:no_bias_pool`). -/
theorem integral_multipleOlsEstimate [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix ι α ℝ} (hA : IsUnit (gramMatrix A).det) (θ : α → ℝ) {ε : ι → Ω → ℝ}
    (hInt : ∀ i, Integrable (ε i) μ) (hmean : ∀ i, ∫ ω, ε i ω ∂μ = 0) (a : α) :
    ∫ ω, multipleOlsEstimate A (fun i ↦ (A *ᵥ θ) i + ε i ω) a ∂μ = θ a := by
  rw [multipleOlsEstimate_add_noise_eq hA θ ε a,
    integral_add (integrable_const _) (integrable_finsetSum _ fun i _ ↦ (hInt i).const_mul _),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun i _ ↦ (hInt i).const_mul _]
  simp [integral_const_mul, hmean]

/-- Conditional OLS covariance identity (`appendix.tex:221-228`):
$\mathrm{Cov}(\hat\theta_{\mathrm{OLS}}) = \sigma^2 (A^{\mathsf{T}} A)^{-1}$. -/
theorem covariance_multipleOlsEstimate [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Matrix ι α ℝ} (hA : IsUnit (gramMatrix A).det) (θ : α → ℝ) {ε : ι → Ω → ℝ} {σ : ℝ}
    (hindep : iIndepFun ε μ) (hLp : ∀ i, MemLp (ε i) 2 μ) (hvar : ∀ i, variance (ε i) μ = σ ^ 2)
    (a b : α) :
    covariance (fun ω ↦ multipleOlsEstimate A (fun i ↦ (A *ᵥ θ) i + ε i ω) a)
      (fun ω ↦ multipleOlsEstimate A (fun i ↦ (A *ᵥ θ) i + ε i ω) b) μ =
      σ ^ 2 * (gramMatrix A)⁻¹ a b := by
  set B : Matrix α ι ℝ := (gramMatrix A)⁻¹ * Aᵀ
  have hIntB : ∀ c : α, Integrable (fun ω ↦ ∑ i : ι, B c i * ε i ω) μ := fun c ↦
    integrable_finsetSum _ fun i _ ↦ ((hLp i).integrable one_le_two).const_mul _
  rw [multipleOlsEstimate_add_noise_eq hA θ ε a, multipleOlsEstimate_add_noise_eq hA θ ε b,
    covariance_const_add_left (hIntB a) (θ a), covariance_const_add_right (hIntB b) (θ b),
    covariance_fun_sum_fun_sum (fun i ↦ (hLp i).const_mul _) (fun j ↦ (hLp j).const_mul _)]
  have hinner : ∀ i : ι, ∑ j : ι, cov[fun ω ↦ B a i * ε i ω, fun ω ↦ B b j * ε j ω; μ] =
      B a i * (B b i * σ ^ 2) := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_self (hLp i).aemeasurable, hvar i]
    · exact fun j _ hji ↦ by
        rw [covariance_const_mul_left, covariance_const_mul_right,
          (hindep.indepFun hji.symm).covariance_eq_zero (hLp i) (hLp j), mul_zero, mul_zero]
    · exact fun hi ↦ absurd (mem_univ i) hi
  have hBBt : B * Bᵀ = (gramMatrix A)⁻¹ := by
    rw [show B * Bᵀ = ((gramMatrix A)⁻¹ * (Aᵀ * A)) * (gramMatrix A)⁻¹ by
      simp [B, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, gramMatrix_transpose,
        Matrix.mul_assoc], ← gramMatrix_def, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
  simp_rw [hinner]; rw [← hBBt, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.transpose_apply]; ring

/-- Non-asymptotic conditional Loewner variance comparison (`appendix.tex:242-247`). -/
theorem nonasymp_ols_cov_loewner_le {κ γ : Type*} [Fintype κ] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} (hfull : IsLocalFullRank H W X)
    (w : Bool) (σ : ℝ) {c : κ → ℝ} {n : ℝ} (hc : ∀ k, 0 < c k) (hcsum : ∑ k : κ, c k = n)
    (hn : 0 < n) :
    ((∑ k : κ, (c k / n) ^ 2 • (σ ^ 2 • (gramMatrix (localArmDesign H W X k w))⁻¹)) -
      σ ^ 2 • (gramMatrix (pooledArmDesign W X w))⁻¹).PosSemidef := by
  have hbase := (inv_sum_posDef_loewner_le
    (fun k ↦ (isLocalFullRank_iff_posDef H W X).mp hfull k w) hc hcsum hn).smul (sq_nonneg σ)
  rwa [smul_sub, Finset.smul_sum, Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _,
    ← gramMatrix_pooledArmDesign_eq_sum H W X w] at hbase

end OLSCovarianceOrdering

/-- Entrywise Bochner expectation of a random matrix `F : Ω → Matrix α α ℝ`. -/
noncomputable def matrixExpectation {α Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → Matrix α α ℝ) : Matrix α α ℝ := Matrix.of fun a b ↦ ∫ ω, F ω a b ∂μ

/-- Expectation preserves positive semidefiniteness of entrywise-integrable random matrices. -/
theorem posSemidef_matrixExpectation {α Ω : Type*} [Finite α] [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → Matrix α α ℝ} (hInt : ∀ a b, Integrable (fun ω ↦ F ω a b) μ)
    (hpsd : ∀ ω, (F ω).PosSemidef) : (matrixExpectation μ F).PosSemidef := by
  have : Fintype α := Fintype.ofFinite α
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
      ext a b; simp only [Matrix.conjTranspose_apply, star_trivial, matrixExpectation,
        Matrix.of_apply]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (hpsd ω).isHermitian a) b),
    fun x ↦ ?_⟩
  rw [show star x ⬝ᵥ (matrixExpectation μ F *ᵥ x) = ∫ ω, (x ⬝ᵥ (F ω *ᵥ x)) ∂μ by
    simp only [star_trivial, dotProduct, mulVec, matrixExpectation, Matrix.of_apply]
    rw [integral_finsetSum _ fun a _ ↦
      (integrable_finsetSum _ fun b _ ↦ (hInt a b).mul_const (x b)).const_mul (x a)]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [integral_const_mul, integral_finsetSum _ fun b _ ↦ (hInt a b).mul_const (x b)]
      congr 1; exact Finset.sum_congr rfl fun b _ ↦ (integral_mul_const _ _).symm]
  exact integral_nonneg fun ω ↦ quadForm_nonneg (hpsd ω) x

/-- Unconditional non-asymptotic Loewner parameter variance dominance (`appendix.tex:246-250`):
$\sigma^2 \mathbb{E}[(\sum_k G_k)^{-1}] \preceq
\sigma^2 \sum_k (\mathbb{E}[N_k^2] / n^2) \mathbb{E}[G_k^{-1}]$. -/
theorem unconditional_ols_cov_loewner_le {κ α Ω : Type*} [Fintype κ] [Fintype α] [DecidableEq α]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {G : κ → Ω → Matrix α α ℝ}
    {N : κ → Ω → ℝ} {n : ℝ} (σ : ℝ) (hG : ∀ k ω, (G k ω).PosDef)
    (hIntG : ∀ k a b, Integrable (fun ω ↦ (G k ω)⁻¹ a b) μ)
    (hIntSum : ∀ a b, Integrable (fun ω ↦ (∑ k : κ, G k ω)⁻¹ a b) μ)
    (hLpN : ∀ k, MemLp (N k) 2 μ) (hmean_pos : ∀ k, 0 < ∫ ω, N k ω ∂μ)
    (hsum_mean : ∑ k : κ, ∫ ω, N k ω ∂μ = n) (hn : 0 < n) :
    ((∑ k : κ, ((∫ ω, (N k ω) ^ 2 ∂μ) / n ^ 2) •
        (σ ^ 2 • matrixExpectation μ (fun ω ↦ (G k ω)⁻¹))) -
      σ ^ 2 • matrixExpectation μ (fun ω ↦ (∑ k : κ, G k ω)⁻¹)).PosSemidef := by
  set c := fun k ↦ ∫ ω, N k ω ∂μ; set m2 := fun k ↦ (∫ ω, (N k ω) ^ 2 ∂μ) / n ^ 2
  set E := fun k ↦ matrixExpectation μ (fun ω ↦ (G k ω)⁻¹)
  set Esum := matrixExpectation μ (fun ω ↦ (∑ k : κ, G k ω)⁻¹)
  have hstep1 : ((∑ k : κ, (c k / n) ^ 2 • E k) - Esum).PosSemidef := by
    rw [show (∑ k : κ, (c k / n) ^ 2 • E k) - Esum = matrixExpectation μ (fun ω ↦
        (∑ k : κ, (c k / n) ^ 2 • (G k ω)⁻¹) - (∑ k : κ, G k ω)⁻¹) by
      ext a b; simp only [E, Esum, matrixExpectation, Matrix.of_apply, Matrix.sub_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [integral_sub (integrable_finsetSum _ fun k _ ↦ (hIntG k a b).const_mul _) (hIntSum a b),
        integral_finsetSum _ fun k _ ↦ (hIntG k a b).const_mul _]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm]
    refine posSemidef_matrixExpectation (fun a b ↦ ?_) fun ω ↦
      inv_sum_posDef_loewner_le (fun k ↦ hG k ω) hmean_pos hsum_mean hn
    convert (integrable_finsetSum Finset.univ fun k _ ↦
      (hIntG k a b).const_mul ((c k / n) ^ 2)).sub (hIntSum a b) using 1
    ext; simp [Matrix.sum_apply]
  have hstep2 : (∑ k : κ, (m2 k - (c k / n) ^ 2) • E k).PosSemidef :=
    posSemidef_finset_sum fun k _ ↦ by
      have hv := variance_eq_sub (hLpN k); have hnn := variance_nonneg (N k) μ
      simp only [Pi.pow_apply] at hv
      exact (posSemidef_matrixExpectation (hIntG k) fun ω ↦ (hG k ω).inv.posSemidef).smul <| by
        rw [div_pow, ← sub_div]; exact div_nonneg (by linarith) (sq_nonneg n)
  have hcomb := (hstep1.add hstep2).smul (sq_nonneg σ)
  rwa [sub_add_eq_add_sub, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun k _ ↦ by rw [← add_smul, add_sub_cancel],
    smul_sub, Finset.smul_sum, Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _] at hcomb

/-! ### 3. Weyl Eigenvalue Bounds, Spectral Contraction, and Full-Batch FedAvg Convergence -/

section SpectralAndEigenvalues

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Maximum eigenvalue of a real Hermitian matrix `A` (`0` on an empty index type). -/
noncomputable def maxEig {A : Matrix α α ℝ} (hA : A.IsHermitian) : ℝ :=
  if h : (Finset.univ : Finset α).Nonempty then Finset.univ.sup' h hA.eigenvalues else 0

/-- Minimum eigenvalue of a real Hermitian matrix `A` (`0` on an empty index type). -/
noncomputable def minEig {A : Matrix α α ℝ} (hA : A.IsHermitian) : ℝ :=
  if h : (Finset.univ : Finset α).Nonempty then Finset.univ.inf' h hA.eigenvalues else 0

lemma eigenvalues_le_maxEig {A : Matrix α α ℝ} (hA : A.IsHermitian) (i : α) :
    hA.eigenvalues i ≤ maxEig hA := by
  simp only [maxEig, show (Finset.univ : Finset α).Nonempty from ⟨i, mem_univ i⟩, ↓reduceDIte]
  exact Finset.le_sup' hA.eigenvalues (mem_univ i)

lemma minEig_le_eigenvalues {A : Matrix α α ℝ} (hA : A.IsHermitian) (i : α) :
    minEig hA ≤ hA.eigenvalues i := by
  simp only [minEig, show (Finset.univ : Finset α).Nonempty from ⟨i, mem_univ i⟩, ↓reduceDIte]
  exact Finset.inf'_le hA.eigenvalues (mem_univ i)

lemma maxEig_nonneg_of_posSemidef {A : Matrix α α ℝ} (hA : A.PosSemidef) :
    0 ≤ maxEig hA.isHermitian := by
  by_cases hne : (Finset.univ : Finset α).Nonempty
  · exact (hA.eigenvalues_nonneg hne.choose).trans (eigenvalues_le_maxEig _ _)
  · simp [maxEig, hne]

lemma minEig_pos_of_posDef [Nonempty α] {A : Matrix α α ℝ} (hA : A.PosDef) :
    0 < minEig hA.isHermitian := by
  simpa [minEig, Finset.univ_nonempty] using fun i ↦ hA.eigenvalues_pos i

lemma maxEig_pos_of_posDef [Nonempty α] {A : Matrix α α ℝ} (hA : A.PosDef) :
    0 < maxEig hA.isHermitian :=
  (minEig_pos_of_posDef hA).trans_le <|
    (minEig_le_eigenvalues _ (Classical.arbitrary α)).trans (eigenvalues_le_maxEig _ _)

private lemma eigenvectorBasis_repr_mulVec {A : Matrix α α ℝ} (hA : A.IsHermitian) (x : α → ℝ)
    (i : α) : hA.eigenvectorBasis.repr (WithLp.toLp 2 (A *ᵥ x)) i =
      hA.eigenvalues i * hA.eigenvectorBasis.repr (WithLp.toLp 2 x) i := by
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (A *ᵥ x) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = hA.eigenvalues i * (x ⬝ᵥ ⇑(hA.eigenvectorBasis i))
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    show Aᵀ = A by simpa [Matrix.IsHermitian] using hA, hA.mulVec_eigenvectorBasis i,
    smul_dotProduct, smul_eq_mul, dotProduct_comm]

private lemma norm_sq_toLp_eq_sum_repr_sq {A : Matrix α α ℝ} (hA : A.IsHermitian) (x : α → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : α, (hA.eigenvectorBasis.repr (WithLp.toLp 2 x) i) ^ 2 := by
  rw [← hA.eigenvectorBasis.repr.norm_map (WithLp.toLp 2 x), PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma dotProduct_self_eq_norm_sq {β : Type*} [Fintype β] (x : β → ℝ) :
    x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [Real.norm_eq_abs, sq]

/-- Rayleigh upper bound: $x^{\mathsf{T}} A x \le \lambda_{\max}(A) \|x\|_2^2$. -/
theorem dotProduct_mulVec_le_maxEig {A : Matrix α α ℝ} (hA : A.IsHermitian) (x : α → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ maxEig hA * (x ⬝ᵥ x) := by
  rw [show x ⬝ᵥ (A *ᵥ x) =
        ∑ i : α, hA.eigenvalues i * (hA.eigenvectorBasis.repr (WithLp.toLp 2 x) i) ^ 2 by
      rw [show x ⬝ᵥ (A *ᵥ x) = inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (A *ᵥ x)) by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm],
        ← hA.eigenvectorBasis.repr.inner_map_map, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [eigenvectorBasis_repr_mulVec hA x i]
        simp only [RCLike.inner_apply, conj_trivial]; ring,
    dotProduct_self_eq_norm_sq, norm_sq_toLp_eq_sum_repr_sq hA x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (eigenvalues_le_maxEig hA i) (sq_nonneg _)

private lemma maxEig_le_of_dotProduct_le {A : Matrix α α ℝ} (hA : A.IsHermitian) {C : ℝ}
    (hC0 : 0 ≤ C) (hbound : ∀ x : α → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ C * (x ⬝ᵥ x)) : maxEig hA ≤ C := by
  by_cases hne : (Finset.univ : Finset α).Nonempty
  · simp only [maxEig, hne, ↓reduceDIte, Finset.sup'_le_iff]; intro i _
    have hx := hbound ⇑(hA.eigenvectorBasis i)
    rwa [show ⇑(hA.eigenvectorBasis i) ⬝ᵥ (A *ᵥ ⇑(hA.eigenvectorBasis i)) = hA.eigenvalues i by
        simpa [star_trivial] using (hA.eigenvalues_eq i).symm,
      show ⇑(hA.eigenvectorBasis i) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 1 by
        rw [dotProduct_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i, one_pow],
      mul_one] at hx
  · simp [maxEig, hne, hC0]

/-- Weyl max-eigenvalue subadditivity (`appendix.tex:2190`). -/
theorem maxEig_sum_le {κ : Type*} [Fintype κ] {G : κ → Matrix α α ℝ}
    (hG : ∀ k, (G k).PosSemidef) :
    maxEig (posSemidef_finset_sum fun k (_ : k ∈ Finset.univ) ↦ hG k).isHermitian ≤
      ∑ k : κ, maxEig (hG k).isHermitian := by
  refine maxEig_le_of_dotProduct_le _
    (Finset.sum_nonneg fun k _ ↦ maxEig_nonneg_of_posSemidef (hG k)) fun x ↦ ?_
  simp only [Matrix.sum_mulVec, dotProduct_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ dotProduct_mulVec_le_maxEig (hG k).isHermitian x

lemma maxEig_smul_le {A : Matrix α α ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    maxEig (hA.smul hc).isHermitian ≤ c * maxEig hA.isHermitian := by
  refine maxEig_le_of_dotProduct_le _ (mul_nonneg hc (maxEig_nonneg_of_posSemidef hA)) fun x ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (dotProduct_mulVec_le_maxEig hA.isHermitian x) hc

/-- Exact spectral contraction (`app:choice_of_learning_rate`):
$\|(I - \eta H) v\|_2 \le \max(|1 - \eta \lambda_{\min}(H)|, |1 - \eta \lambda_{\max}(H)|) \|v\|_2$.
-/
theorem norm_sub_smul_mulVec_le {H : Matrix α α ℝ} (hH : H.PosDef) {η : ℝ} (hη : 0 ≤ η)
    (v : α → ℝ) :
    ‖WithLp.toLp 2 (((1 : Matrix α α ℝ) - η • H) *ᵥ v)‖ ≤
      max |1 - η * minEig hH.isHermitian| |1 - η * maxEig hH.isHermitian| *
        ‖WithLp.toLp 2 v‖ := by
  set e := hH.isHermitian.eigenvalues
  set q := max |1 - η * minEig hH.isHermitian| |1 - η * maxEig hH.isHermitian|
  refine le_of_sq_le_sq ?_ (mul_nonneg ((abs_nonneg _).trans (le_max_left _ _)) (norm_nonneg _))
  rw [norm_sq_toLp_eq_sum_repr_sq hH.isHermitian, mul_pow,
    norm_sq_toLp_eq_sum_repr_sq hH.isHermitian v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show hH.isHermitian.eigenvectorBasis.repr
        (WithLp.toLp 2 (((1 : Matrix α α ℝ) - η • H) *ᵥ v)) i =
      (1 - η * e i) * hH.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 v) i by
    rw [show WithLp.toLp 2 (((1 : Matrix α α ℝ) - η • H) *ᵥ v) =
        WithLp.toLp 2 v - η • WithLp.toLp 2 (H *ᵥ v) by
      ext; simp [Matrix.sub_mulVec, Matrix.smul_mulVec],
      map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      eigenvectorBasis_repr_mulVec hH.isHermitian v i]; ring, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hlo : 1 - η * maxEig hH.isHermitian ≤ 1 - η * e i := by
    nlinarith [eigenvalues_le_maxEig hH.isHermitian i]
  have hhi : 1 - η * e i ≤ 1 - η * minEig hH.isHermitian := by
    nlinarith [minEig_le_eigenvalues hH.isHermitian i]
  have habs : |1 - η * e i| ≤ q := abs_le.mpr
    ⟨by linarith [neg_abs_le (1 - η * maxEig hH.isHermitian),
        le_max_right |1 - η * minEig hH.isHermitian| |1 - η * maxEig hH.isHermitian|],
     by linarith [le_abs_self (1 - η * minEig hH.isHermitian),
        le_max_left |1 - η * minEig hH.isHermitian| |1 - η * maxEig hH.isHermitian|]⟩
  simpa [sq, sq_abs] using mul_self_le_mul_self (abs_nonneg _) habs

private lemma linear_iterate_tendsto [Nonempty α] {H : Matrix α α ℝ} (hH : H.PosDef) {η : ℝ}
    (hη0 : 0 < η) (hη_ub : η < 2 / maxEig hH.isHermitian) (step : (α → ℝ) → (α → ℝ))
    (θStar θ₀ : α → ℝ)
    (hstep : ∀ θ, step θ - θStar = ((1 : Matrix α α ℝ) - η • H) *ᵥ (θ - θStar)) :
    Tendsto (fun t ↦ step^[t] θ₀) atTop (nhds θStar) := by
  set q := max |1 - η * minEig hH.isHermitian| |1 - η * maxEig hH.isHermitian|
  have hq0 : 0 ≤ q := (abs_nonneg _).trans (le_max_left _ _)
  have hq1 : q < 1 := by
    have hmin := minEig_pos_of_posDef hH; have hmax := maxEig_pos_of_posDef hH
    have hle : minEig hH.isHermitian ≤ maxEig hH.isHermitian :=
      (minEig_le_eigenvalues _ (Classical.arbitrary α)).trans (eigenvalues_le_maxEig _ _)
    have hηmax : η * maxEig hH.isHermitian < 2 := (lt_div_iff₀ hmax).mp hη_ub
    exact max_lt (abs_lt.mpr ⟨by nlinarith, by linarith [mul_pos hη0 hmin]⟩)
      (abs_lt.mpr ⟨by linarith, by linarith [mul_pos hη0 hmax]⟩)
  have hbound : ∀ t : ℕ,
      ‖WithLp.toLp 2 (step^[t] θ₀ - θStar)‖ ≤ q ^ t * ‖WithLp.toLp 2 (θ₀ - θStar)‖ := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', hstep (step^[t] θ₀)]
      exact (norm_sub_smul_mulVec_le hH hη0.le _).trans <|
        (mul_le_mul_of_nonneg_left ih hq0).trans_eq (by ring)
  have hnorm0 : Tendsto (fun t : ℕ ↦ ‖WithLp.toLp 2 (step^[t] θ₀ - θStar)‖) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hbound <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const
        ‖WithLp.toLp 2 (θ₀ - θStar)‖
  rw [tendsto_pi_nhds]; intro a; rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ by simpa using PiLp.norm_apply_le (WithLp.toLp 2 (step^[t] θ₀ - θStar)) a) hnorm0

end SpectralAndEigenvalues

section FedAvg

variable {ι κ γ : Type*} [Fintype ι]

/-- Normalized pooled OLS Hessian $\frac{2}{n^{(w)}} {X'^{(w)}}^{\mathsf{T}} X'^{(w)}$. -/
noncomputable def pooledOlsHessian (W : ι → Bool) (X : ι → γ → ℝ) (w : Bool) :
    Matrix (Option γ) (Option γ) ℝ :=
  (2 / (Fintype.card {i : ι // W i = w} : ℝ)) • gramMatrix (pooledArmDesign W X w)

/-- Normalized local OLS Hessian $\frac{2}{n_k^{(w)}} {X'_k^{(w)}}^{\mathsf{T}} X'_k^{(w)}$. -/
noncomputable def localOlsHessian [DecidableEq κ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ)
    (k : κ) (w : Bool) : Matrix (Option γ) (Option γ) ℝ :=
  (2 / (Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ)) • gramMatrix (localArmDesign H W X k w)

lemma pooledOlsHessian_posSemidef [Finite γ] (W : ι → Bool) (X : ι → γ → ℝ) (w : Bool) :
    (pooledOlsHessian W X w).PosSemidef := (gramMatrix_posSemidef _).smul (by positivity)

lemma localOlsHessian_posSemidef [DecidableEq κ] [Finite γ] (H : ι → κ) (W : ι → Bool)
    (X : ι → γ → ℝ) (k : κ) (w : Bool) : (localOlsHessian H W X k w).PosSemidef :=
  (gramMatrix_posSemidef _).smul (by positivity)

variable [Fintype γ]

/-- Full-batch pooled OLS gradient in arm `w`. -/
noncomputable def pooledOlsGrad (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (w : Bool)
    (θ : Option γ → ℝ) : Option γ → ℝ :=
  -(2 / (Fintype.card {i : ι // W i = w} : ℝ)) •
    ((pooledArmDesign W X w)ᵀ *ᵥ (pooledArmOutcome W Y w - pooledArmDesign W X w *ᵥ θ))

/-- One full-batch pooled GD step in arm `w`. -/
noncomputable def pooledGdStep (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (w : Bool) (η : ℝ)
    (θ : Option γ → ℝ) : Option γ → ℝ := θ - η • pooledOlsGrad W X Y w θ

variable [DecidableEq κ]

/-- Full-batch local OLS gradient in study `k` and arm `w` (Algorithm 1, line 14). -/
noncomputable def localOlsGrad (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (k : κ)
    (w : Bool) (θ : Option γ → ℝ) : Option γ → ℝ :=
  -(2 / (Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ)) • ((localArmDesign H W X k w)ᵀ *ᵥ
    (localArmOutcome H W Y k w - localArmDesign H W X k w *ᵥ θ))

/-- One full-batch local GD step in study `k` and arm `w` (Algorithm 1, line 15). -/
noncomputable def localGdStep (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (k : κ)
    (w : Bool) (η : ℝ) (θ : Option γ → ℝ) : Option γ → ℝ := θ - η • localOlsGrad H W X Y k w θ

/-- `E` full-batch local GD steps in study `k` and arm `w` (Algorithm 1, lines 12–16). -/
noncomputable def localGdSteps (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (k : κ)
    (w : Bool) (η : ℝ) (E : ℕ) (θ : Option γ → ℝ) : Option γ → ℝ :=
  (localGdStep H W X Y k w η)^[E] θ

variable [Fintype κ]

/-- One communication round of full-batch FedAvg (Algorithm 1, lines 5–9). -/
noncomputable def fedAvgStep (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (w : Bool)
    (η : κ → ℝ) (E : ℕ) (θ : Option γ → ℝ) : Option γ → ℝ :=
  ∑ k : κ, ((Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) /
    (Fintype.card {i : ι // W i = w} : ℝ)) • localGdSteps H W X Y k w (η k) E θ

/-- `T` communication rounds of full-batch FedAvg (Algorithm 1) starting from `θ₀`. -/
noncomputable def fedAvgIterate (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (w : Bool)
    (η : κ → ℝ) (T E : ℕ) (θ₀ : Option γ → ℝ) : Option γ → ℝ := (fedAvgStep H W X Y w η E)^[T] θ₀

/-- Exact $E = 1$ equivalence (`main_aistats.tex:724-732`): one round of full-batch FedAvg with
`E = 1` and shared step size `η` equals one pooled full-batch GD step whenever $n^{(w)} \ne 0$. -/
theorem fedAvgStep_one_eq_pooledGdStep (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ)
    (w : Bool) (η : ℝ) (hne : Fintype.card {i : ι // W i = w} ≠ 0) (θ : Option γ → ℝ) :
    fedAvgStep H W X Y w (fun _ ↦ η) 1 θ = pooledGdStep W X Y w η θ := by
  let nw : ℝ := (Fintype.card {i : ι // W i = w} : ℝ)
  let nk : κ → ℝ := fun k ↦ (Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ)
  have hnw : nw ≠ 0 := Nat.cast_ne_zero.mpr hne
  have hterm : ∀ k : κ, (nk k / nw) • localGdStep H W X Y k w η θ =
      (nk k / nw) • θ + (2 * η / nw) • ((localArmDesign H W X k w)ᵀ *ᵥ
        (localArmOutcome H W Y k w - localArmDesign H W X k w *ᵥ θ)) := fun k ↦ by
    by_cases hk : Fintype.card {i : ι // H i = k ∧ W i = w} = 0
    · have : IsEmpty {i : ι // H i = k ∧ W i = w} := Fintype.card_eq_zero_iff.mp hk
      have h0 : (localArmDesign H W X k w)ᵀ *ᵥ
          (localArmOutcome H W Y k w - localArmDesign H W X k w *ᵥ θ) = 0 := by
        ext; simp [mulVec, dotProduct]
      simp [nk, h0]
    · rw [localGdStep, localOlsGrad, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2; dsimp only [nk, nw]; field_simp [Nat.cast_ne_zero.mpr hk, hnw]
  have hsum_w : ∑ k : κ, nk k / nw = 1 := by
    rw [← Finset.sum_div, show ∑ k : κ, nk k = nw from (card_pooledArm_eq_sum_localArm H W w).symm,
      div_self hnw]
  have hsum_grad : ∑ k : κ, (localArmDesign H W X k w)ᵀ *ᵥ
        (localArmOutcome H W Y k w - localArmDesign H W X k w *ᵥ θ) =
      (pooledArmDesign W X w)ᵀ *ᵥ (pooledArmOutcome W Y w - pooledArmDesign W X w *ᵥ θ) := by
    simp_rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← gramMatrix_def, Finset.sum_sub_distrib,
      ← Matrix.sum_mulVec, ← gramMatrix_pooledArmDesign_eq_sum H W X w,
      ← transpose_mulVec_pooledArmOutcome_eq_sum H W X Y w]
  simp only [fedAvgStep, localGdSteps, Function.iterate_one, show ∀ k,
      ((Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) / (Fintype.card {i : ι // W i = w} : ℝ)) =
        nk k / nw from fun _ ↦ rfl,
    hterm, Finset.sum_add_distrib, ← Finset.sum_smul, hsum_w, one_smul, ← Finset.smul_sum,
    pooledGdStep, pooledOlsGrad, smul_smul]
  rw [hsum_grad, mul_neg, neg_smul, sub_neg_eq_add]; congr 2; ring

private lemma tendsto_fedSWATE (H : ι → κ) (X : ι → γ → ℝ) {θSeq : ℕ → Bool → Option γ → ℝ}
    {θLim : Bool → Option γ → ℝ} (hlim : ∀ w, Tendsto (fun t ↦ θSeq t w) atTop (nhds (θLim w))) :
    Tendsto (fun t ↦ fedSWATE H X (θSeq t)) atTop (nhds (fedSWATE H X θLim)) := by
  simp_rw [fedSWATE_eq_plugInGFormula, plugInGFormula_linear_eq_dotProduct, dotProduct,
    Pi.sub_apply]
  exact tendsto_finsetSum _ fun o _ ↦ tendsto_const_nhds.mul
    (((tendsto_pi_nhds.mp (hlim true)) o).sub ((tendsto_pi_nhds.mp (hlim false)) o))

variable [DecidableEq γ]

/-- Weyl max-eigenvalue subadditivity for pooled vs. local arm Gram matrices (`appendix.tex:2190`).
-/
theorem maxEig_pooledArmGram_le_sum (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (w : Bool) :
    maxEig (gramMatrix_posSemidef (pooledArmDesign W X w)).isHermitian ≤
      ∑ k : κ, maxEig (gramMatrix_posSemidef (localArmDesign H W X k w)).isHermitian := by
  simpa [(gramMatrix_pooledArmDesign_eq_sum H W X w).symm] using
    maxEig_sum_le fun k : κ ↦ gramMatrix_posSemidef (localArmDesign H W X k w)

/-- Smoothness constant upper bound for the normalized pooled OLS Hessian (`appendix.tex:2190`). -/
theorem maxEig_pooledOlsHessian_le_sum (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (w : Bool) :
    maxEig (pooledOlsHessian_posSemidef W X w).isHermitian ≤
      ∑ k : κ, maxEig (localOlsHessian_posSemidef H W X k w).isHermitian := by
  let wt : κ → ℝ := fun k ↦ (Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) /
    (Fintype.card {i : ι // W i = w} : ℝ)
  have hwnn : ∀ k : κ, 0 ≤ wt k := fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdecomp : pooledOlsHessian W X w = ∑ k : κ, wt k • localOlsHessian H W X k w := by
    rw [pooledOlsHessian, gramMatrix_pooledArmDesign_eq_sum H W X w, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : Fintype.card {i : ι // H i = k ∧ W i = w} = 0
    · have : IsEmpty {i : ι // H i = k ∧ W i = w} := Fintype.card_eq_zero_iff.mp hk
      have h0 : gramMatrix (localArmDesign H W X k w) = 0 := by ext; simp [gramMatrix_apply]
      simp [wt, h0]
    · rw [localOlsHessian, smul_smul]; congr 1; simp only [wt]; field_simp [Nat.cast_ne_zero.mpr hk]
  have h1 : maxEig (pooledOlsHessian_posSemidef W X w).isHermitian ≤
      ∑ k : κ, maxEig ((localOlsHessian_posSemidef H W X k w).smul (hwnn k)).isHermitian := by
    simpa [hdecomp] using maxEig_sum_le fun k : κ ↦
      (localOlsHessian_posSemidef H W X k w).smul (hwnn k)
  refine h1.trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hL := localOlsHessian_posSemidef H W X k w
  refine (maxEig_smul_le hL (hwnn k)).trans <|
    mul_le_of_le_one_left (maxEig_nonneg_of_posSemidef hL) ?_
  by_cases hnw : Fintype.card {i : ι // W i = w} = 0
  · simp [wt, hnw]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnw))]
    exact Nat.cast_le.mpr (Fintype.card_le_of_injective
      (fun x : {i : ι // H i = k ∧ W i = w} ↦ (⟨x.1, x.2.2⟩ : {i : ι // W i = w}))
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

private lemma olsGdStep_sub_eq {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix ι α ℝ}
    (hA : IsUnit (gramMatrix A).det) (y : ι → ℝ) (c η : ℝ) (θ : α → ℝ) :
    (θ - η • (-c • (Aᵀ *ᵥ (y - A *ᵥ θ)))) - multipleOlsEstimate A y =
      ((1 : Matrix α α ℝ) - η • (c • gramMatrix A)) *ᵥ (θ - multipleOlsEstimate A y) := by
  have hg : -c • (Aᵀ *ᵥ (y - A *ᵥ θ)) = (c • gramMatrix A) *ᵥ (θ - multipleOlsEstimate A y) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← gramMatrix_def,
      ← gramMatrix_mulVec_multipleOlsEstimate hA y, ← Matrix.mulVec_sub,
      Matrix.smul_mulVec, neg_smul, ← smul_neg, ← Matrix.mulVec_neg, neg_sub]
  rw [hg, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec η]; abel

variable {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ}

/-- Linear convergence of $E = 1$ full-batch FedAvg (`app:choice_of_learning_rate`) to
`pooledOlsTheta W X Y w` as $T \to \infty$ under `IsFederatedFullRank`. -/
theorem fedAvg_one_step_tendsto_pooledOlsTheta (Y : ι → ℝ) (hfull : IsFederatedFullRank W X)
    (w : Bool) {η : ℝ} (hη0 : 0 < η)
    (hη_ub : η < 2 / maxEig (pooledOlsHessian_posSemidef W X w).isHermitian) (θ₀ : Option γ → ℝ) :
    Tendsto (fun T ↦ fedAvgIterate H W X Y w (fun _ ↦ η) T 1 θ₀) atTop
      (nhds (pooledOlsTheta W X Y w)) := by
  have hpos : 0 < Fintype.card {i : ι // W i = w} :=
    lt_of_lt_of_le Fintype.card_pos (hfull.card_le w)
  rw [show (fun T ↦ fedAvgIterate H W X Y w (fun _ ↦ η) T 1 θ₀) =
      fun T ↦ (pooledGdStep W X Y w η)^[T] θ₀ by
    ext T a; rw [fedAvgIterate, funext (fedAvgStep_one_eq_pooledGdStep H W X Y w η hpos.ne')]]
  have hpd : (pooledOlsHessian W X w).PosDef :=
    ((isFederatedFullRank_iff_posDef W X).mp hfull w).smul (div_pos two_pos (Nat.cast_pos.mpr hpos))
  exact linear_iterate_tendsto hpd hη0 hη_ub _ (pooledOlsTheta W X Y w) θ₀ fun θ ↦
    olsGdStep_sub_eq ((isFederatedFullRank_iff_isUnit_det W X).mp hfull w)
      (pooledArmOutcome W Y w) _ η θ

/-- Federated step-size corollary (`par:eta_gd`, `appendix.tex:2190`): $0 < \eta < 2 / \sum_k L_k$
ensures $E = 1$ FedAvg converges to `pooledOlsTheta` as $T \to \infty$. -/
theorem fedAvg_one_step_tendsto_pooledOlsTheta_of_sum_bound (Y : ι → ℝ)
    (hfull : IsFederatedFullRank W X) (w : Bool) {η : ℝ} (hη0 : 0 < η)
    (hη_ub : η < 2 / ∑ k : κ, maxEig (localOlsHessian_posSemidef H W X k w).isHermitian)
    (θ₀ : Option γ → ℝ) :
    Tendsto (fun T ↦ fedAvgIterate H W X Y w (fun _ ↦ η) T 1 θ₀) atTop
      (nhds (pooledOlsTheta W X Y w)) := by
  have hpd : (pooledOlsHessian W X w).PosDef :=
    ((isFederatedFullRank_iff_posDef W X).mp hfull w).smul (div_pos two_pos
      (Nat.cast_pos.mpr (lt_of_lt_of_le Fintype.card_pos (hfull.card_le w))))
  exact fedAvg_one_step_tendsto_pooledOlsTheta Y hfull w hη0
    (hη_ub.trans_le (div_le_div_of_nonneg_left two_pos.le (maxEig_pos_of_posDef hpd)
      (maxEig_pooledOlsHessian_le_sum H W X w))) θ₀

/-- Convergence of $E = 1$ full-batch FedAvg ATE `gdATE` to `pooledATE` as $T \to \infty$. -/
theorem gdATE_fedAvg_one_step_tendsto_pooledATE (Y : ι → ℝ) (hfull : IsFederatedFullRank W X)
    {η : Bool → ℝ} (hη0 : ∀ w, 0 < η w)
    (hη_ub : ∀ w, η w < 2 / maxEig (pooledOlsHessian_posSemidef W X w).isHermitian)
    (θ₀ : Bool → Option γ → ℝ) :
    Tendsto (fun T ↦ gdATE H X (fun w ↦ fedAvgIterate H W X Y w (fun _ ↦ η w) T 1 (θ₀ w)))
      atTop (nhds (pooledATE W X Y)) := by
  rw [show pooledATE W X Y = fedSWATE H X (pooledOlsTheta W X Y) by
    rw [fedSWATE_eq_plugInGFormula, pooledATE_def]]
  exact tendsto_fedSWATE H X fun w ↦
    fedAvg_one_step_tendsto_pooledOlsTheta Y hfull w (hη0 w) (hη_ub w) (θ₀ w)

/-- Convergence of single-round ($T = 1$) full-batch FedAvg to `oneShotSWTheta` as $E \to \infty$
(`par:eta_gd`, `appendix.tex:2188`) under `IsLocalFullRank` and $0 < \eta_k < 2 / L_k$. -/
theorem fedAvg_one_round_tendsto_oneShotSWTheta (Y : ι → ℝ) (hfull : IsLocalFullRank H W X)
    (w : Bool) {η : κ → ℝ} (hη0 : ∀ k, 0 < η k)
    (hη_ub : ∀ k, η k < 2 / maxEig (localOlsHessian_posSemidef H W X k w).isHermitian)
    (θ₀ : Option γ → ℝ) :
    Tendsto (fun E ↦ fedAvgIterate H W X Y w η 1 E θ₀) atTop
      (nhds (oneShotSWTheta H W X Y w)) := by
  simp only [fedAvgIterate, Function.iterate_one, fedAvgStep, oneShotSWTheta_def]
  refine tendsto_finsetSum _ fun k _ ↦ (?_ : Tendsto _ atTop _).const_smul _
  have := hfull.nonempty_localArm k w
  exact linear_iterate_tendsto
    (((isLocalFullRank_iff_posDef H W X).mp hfull k w).smul
      (div_pos two_pos (Nat.cast_pos.mpr Fintype.card_pos)))
    (hη0 k) (hη_ub k) _ (localOlsTheta H W X Y k w) θ₀ fun θ ↦
      olsGdStep_sub_eq ((isLocalFullRank_iff_isUnit_det H W X).mp hfull k w)
        (localArmOutcome H W Y k w) _ (η k) θ

/-- Convergence of single-round ($T = 1$) full-batch FedAvg ATE `gdATE` to `oneShotSWATE`. -/
theorem gdATE_fedAvg_one_round_tendsto_oneShotSWATE (Y : ι → ℝ) (hfull : IsLocalFullRank H W X)
    {η : Bool → κ → ℝ} (hη0 : ∀ w k, 0 < η w k)
    (hη_ub : ∀ w k, η w k < 2 / maxEig (localOlsHessian_posSemidef H W X k w).isHermitian)
    (θ₀ : Bool → Option γ → ℝ) :
    Tendsto (fun E ↦ gdATE H X (fun w ↦ fedAvgIterate H W X Y w (η w) 1 E (θ₀ w))) atTop
      (nhds (oneShotSWATE H W X Y)) :=
  tendsto_fedSWATE H X fun w ↦
    fedAvg_one_round_tendsto_oneShotSWTheta Y hfull w (hη0 w) (hη_ub w) (θ₀ w)

end FedAvg

end Papers.arxiv_2410_16870

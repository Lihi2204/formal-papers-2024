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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_16870.Framework

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Federated, Meta-Analysis, and Adjusted Linear G-Formula ATE Estimators

This module defines all finite-sample outcome-model and ATE estimators studied in
`arXiv:2410.16870v1` directly on `ProbabilityTheory.multipleOlsEstimate`
(`PaperLib.Statistics.LinearModel.MultipleOLS`) and proves their exact finite-sample algebraic
properties:

1. **Outcome model parameter estimators**: `localOlsTheta`, `pooledOlsTheta`, `oneShotSWTheta`
   (`eq:theta_1s_sw`), `oneShotIVWTheta` (`eq:theta_1s_ivw`), and **Theorem 1**
   (`oneShotIVWTheta_eq_pooledOlsTheta`, `prop:1S_ivw_thetas_equal_pool`).
2. **ATE estimators**: `localATE` (`eq:tauk`), `pooledATE` (`eq:pool`), `metaSWATE` (`def:meta_sw`),
   `metaWeightedATE`, `metaIVWATE` (`def:meta_ivw`), `fedLocalATE`, `fedSWATE`, `oneShotSWATE`
   (`def:1SSSSS`), `oneShotIVWATE` (`def:1SIVWSS`), `gdATE` (`def:GDSW`), exact equality
   `oneShotIVWATE_eq_pooledATE`, and the gradient-descent ATE error bound
   `sq_pooledATE_sub_gdATE_le` (`main_aistats.tex:735-736`).
3. **Study-effect adjusted estimators**: `adjustedPooledOlsTheta`, `adjustedPooledATE`
   (`def:GD_adj`), `oneHotPooledOlsTheta`, `oneHotPooledATE`, exact invariance
   `adjustedPooledATE_eq_oneHotPooledATE` (proving the reference-study choice in
   `appendix.tex:888` is without loss of generality), centered within-study Gram matrices, the
   intercept-slope OLS identity (`paramIntercept_localOlsTheta`), and adjusted one-shot estimators
   `adjustedOneShotSWSlope`, `adjustedOneShotIVWSlope`, `adjustedOneShotSWATE`,
   `adjustedOneShotIVWATE` (`def:1S_adj`) together with a finite-sample separation witness showing
   `adjustedOneShotIVWSlope ≠ paramSlope (oneShotIVWTheta ...)` (`main_aistats.tex:1323`).

## Main declarations

- `Papers.arxiv_2410_16870.localOlsTheta`, `Papers.arxiv_2410_16870.pooledOlsTheta`,
  `Papers.arxiv_2410_16870.oneShotSWTheta`, `Papers.arxiv_2410_16870.oneShotIVWTheta`,
  `Papers.arxiv_2410_16870.oneShotIVWTheta_eq_pooledOlsTheta`.
- `Papers.arxiv_2410_16870.localATE`, `Papers.arxiv_2410_16870.pooledATE`,
  `Papers.arxiv_2410_16870.metaSWATE`, `Papers.arxiv_2410_16870.metaIVWATE`,
  `Papers.arxiv_2410_16870.oneShotSWATE`, `Papers.arxiv_2410_16870.oneShotIVWATE`,
  `Papers.arxiv_2410_16870.gdATE`, `Papers.arxiv_2410_16870.oneShotIVWATE_eq_pooledATE`,
  `Papers.arxiv_2410_16870.sq_pooledATE_sub_gdATE_le`.
- `Papers.arxiv_2410_16870.adjustedPooledOlsTheta`, `Papers.arxiv_2410_16870.adjustedPooledATE`,
  `Papers.arxiv_2410_16870.adjustedPooledATE_eq_oneHotPooledATE`,
  `Papers.arxiv_2410_16870.paramIntercept_localOlsTheta`,
  `Papers.arxiv_2410_16870.adjustedOneShotSWATE`,
  `Papers.arxiv_2410_16870.adjustedOneShotIVWATE`,
  `Papers.arxiv_2410_16870.exists_adjustedOneShotIVWSlope_ne_oneShotIVWSlope`.

## Source correspondence

Source: `main_aistats.tex` (`arXiv:2410.16870v1`) and
`appendix.tex`:

- Section 3 (`main_aistats.tex:508-774`): `pooledATE`, `localATE`, `metaSWATE`, `metaIVWATE`,
  `oneShotSWTheta`, `oneShotIVWTheta`,
  `oneShotIVWTheta_eq_pooledOlsTheta`, `oneShotSWATE`, `oneShotIVWATE`, `gdATE`,
  `sq_pooledATE_sub_gdATE_le`
  (`main_aistats.tex:735-736`).
- Section 4.2 (`main_aistats.tex:1286-1323`) and Appendix B.4.2 (`appendix.tex:888-908`):
  `adjustedPooledATE`, `adjustedPooledATE_eq_oneHotPooledATE`,
  `adjustedOneShotSWATE` / `adjustedOneShotIVWATE`,
  `exists_adjustedOneShotIVWSlope_ne_oneShotIVWSlope` (`main_aistats.tex:1323`).
-/

@[expose] public section

open ProbabilityTheory Matrix Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2410_16870

/-! ### 1. Outcome Model Parameter Estimators and Theorem 1 -/

section ParameterEstimators

/-- Local OLS outcome-model parameter estimator $\hat\theta_k^{(w)} =
({X'_k^{(w)}}^{\mathsf{T}} X'_k^{(w)})^{-1} {X'_k^{(w)}}^{\mathsf{T}} Y_k^{(w)}$ (`eq:tauk`). -/
noncomputable def localOlsTheta {ι κ γ : Type*} [Fintype ι] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (k : κ) (w : Bool) :
    Option γ → ℝ :=
  multipleOlsEstimate (localArmDesign H W X k w) (localArmOutcome H W Y k w)

lemma localOlsTheta_def {ι κ γ : Type*} [Fintype ι] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (k : κ) (w : Bool) :
    localOlsTheta H W X Y k w =
      multipleOlsEstimate (localArmDesign H W X k w) (localArmOutcome H W Y k w) := rfl

/-- Pooled OLS outcome-model parameter estimator $\hat\theta_{\mathrm{pool}}^{(w)}$ (`eq:pool`). -/
noncomputable def pooledOlsTheta {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]
    (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (w : Bool) : Option γ → ℝ :=
  multipleOlsEstimate (pooledArmDesign W X w) (pooledArmOutcome W Y w)

lemma pooledOlsTheta_def {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]
    (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (w : Bool) :
    pooledOlsTheta W X Y w =
      multipleOlsEstimate (pooledArmDesign W X w) (pooledArmOutcome W Y w) := rfl

/-- One-Shot Sample-Size Weighted (SW) federated parameter estimator (`eq:theta_1s_sw`):
$\hat\theta_{\mathrm{1S\text{-}SW}}^{(w)} = \sum_{k \in \kappa}
\frac{n_k^{(w)}}{n^{(w)}} \hat\theta_k^{(w)}$. -/
noncomputable def oneShotSWTheta {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ)
    (w : Bool) : Option γ → ℝ :=
  ∑ k : κ, ((Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) /
    (Fintype.card {i : ι // W i = w} : ℝ)) • localOlsTheta H W X Y k w

lemma oneShotSWTheta_def {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (w : Bool) :
    oneShotSWTheta H W X Y w =
      ∑ k : κ, ((Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) /
        (Fintype.card {i : ι // W i = w} : ℝ)) • localOlsTheta H W X Y k w := rfl

/-- One-Shot Inverse-Variance Weighted (IVW) federated parameter estimator (`eq:theta_1s_ivw`):
$\hat\theta_{\mathrm{1S\text{-}IVW}}^{(w)} = V^{-1} \sum_{k \in \kappa} V_k \hat\theta_k^{(w)}$
with $V_k = \sigma^{-2} {X'_k^{(w)}}^{\mathsf{T}} X'_k^{(w)}$ and $V = \sum_k V_k$. -/
noncomputable def oneShotIVWTheta {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ)
    (σ : ℝ) (w : Bool) : Option γ → ℝ :=
  let V : Matrix (Option γ) (Option γ) ℝ :=
    ∑ k : κ, (σ ^ 2)⁻¹ • gramMatrix (localArmDesign H W X k w)
  V⁻¹ *ᵥ ∑ k : κ, ((σ ^ 2)⁻¹ • gramMatrix (localArmDesign H W X k w)) *ᵥ localOlsTheta H W X Y k w

lemma oneShotIVWTheta_def {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (σ : ℝ) (w : Bool) :
    oneShotIVWTheta H W X Y σ w =
      (∑ k : κ, (σ ^ 2)⁻¹ • gramMatrix (localArmDesign H W X k w))⁻¹ *ᵥ
        ∑ k : κ, ((σ ^ 2)⁻¹ • gramMatrix (localArmDesign H W X k w)) *ᵥ
          localOlsTheta H W X Y k w := rfl

/-- **Theorem 1** (`prop:1S_ivw_thetas_equal_pool`, `proof:min_var_ivw_thetas`):
under Local Full Rank (Condition 1) and nonzero noise scale `σ ≠ 0`, the finite-sample one-shot
IVW federated outcome parameter estimator equals the pooled OLS estimator identically:
$\hat\theta_{\mathrm{1S\text{-}IVW}}^{(w)} = \hat\theta_{\mathrm{pool}}^{(w)}$. -/
theorem oneShotIVWTheta_eq_pooledOlsTheta {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] [Fintype γ] [DecidableEq γ] {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ}
    (Y : ι → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (hfull : IsLocalFullRank H W X) (w : Bool) :
    oneShotIVWTheta H W X Y σ w = pooledOlsTheta W X Y w := by
  have hσ2 : (σ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hσ)
  have hloc_unit : ∀ k : κ, IsUnit (gramMatrix (localArmDesign H W X k w)).det :=
    fun k ↦ (isLocalFullRank_iff_isUnit_det H W X).mp hfull k w
  have hV : (∑ k : κ, (σ ^ 2)⁻¹ • gramMatrix (localArmDesign H W X k w)) =
      (σ ^ 2)⁻¹ • gramMatrix (pooledArmDesign W X w) := by
    rw [← Finset.smul_sum, gramMatrix_pooledArmDesign_eq_sum H W X w]
  have hRHS : (∑ k : κ, ((σ ^ 2)⁻¹ • gramMatrix (localArmDesign H W X k w)) *ᵥ
      localOlsTheta H W X Y k w) =
      (σ ^ 2)⁻¹ • ((pooledArmDesign W X w)ᵀ *ᵥ pooledArmOutcome W Y w) := by
    have hterm : ∀ k : κ, ((σ ^ 2)⁻¹ • gramMatrix (localArmDesign H W X k w)) *ᵥ
        localOlsTheta H W X Y k w =
        (σ ^ 2)⁻¹ • ((localArmDesign H W X k w)ᵀ *ᵥ localArmOutcome H W Y k w) := fun k ↦ by
      rw [Matrix.smul_mulVec, localOlsTheta_def,
        gramMatrix_mulVec_multipleOlsEstimate (hloc_unit k)]
    simp_rw [hterm, ← Finset.smul_sum, transpose_mulVec_pooledArmOutcome_eq_sum H W X Y w]
  have hinv_smul : ((σ ^ 2)⁻¹ • gramMatrix (pooledArmDesign W X w))⁻¹ =
      σ ^ 2 • (gramMatrix (pooledArmDesign W X w))⁻¹ := by
    have hG_unit : IsUnit (gramMatrix (pooledArmDesign W X w)).det :=
      (isFederatedFullRank_iff_isUnit_det W X).mp hfull.isFederatedFullRank w
    have hG_mul : (gramMatrix (pooledArmDesign W X w)) *
        (gramMatrix (pooledArmDesign W X w))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hG_unit
    have hsmul_unit : IsUnit ((σ ^ 2)⁻¹ • gramMatrix (pooledArmDesign W X w)).det := by
      rw [Matrix.det_smul]
      exact (IsUnit.mk0 _ hσ2).pow _ |>.mul hG_unit
    have hleft : ((σ ^ 2)⁻¹ • gramMatrix (pooledArmDesign W X w))⁻¹ *
        ((σ ^ 2)⁻¹ • gramMatrix (pooledArmDesign W X w)) = 1 :=
      Matrix.nonsing_inv_mul _ hsmul_unit
    have hright : ((σ ^ 2)⁻¹ • gramMatrix (pooledArmDesign W X w)) *
        (σ ^ 2 • (gramMatrix (pooledArmDesign W X w))⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hσ),
        one_smul, hG_mul]
    calc
      ((σ ^ 2)⁻¹ • gramMatrix (pooledArmDesign W X w))⁻¹
          = ((σ ^ 2)⁻¹ • gramMatrix (pooledArmDesign W X w))⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = ((σ ^ 2)⁻¹ • gramMatrix (pooledArmDesign W X w))⁻¹ *
            (((σ ^ 2)⁻¹ • gramMatrix (pooledArmDesign W X w)) *
              (σ ^ 2 • (gramMatrix (pooledArmDesign W X w))⁻¹)) := by rw [hright]
      _ = (((σ ^ 2)⁻¹ • gramMatrix (pooledArmDesign W X w))⁻¹ *
            ((σ ^ 2)⁻¹ • gramMatrix (pooledArmDesign W X w))) *
            (σ ^ 2 • (gramMatrix (pooledArmDesign W X w))⁻¹) := (Matrix.mul_assoc _ _ _).symm
      _ = σ ^ 2 • (gramMatrix (pooledArmDesign W X w))⁻¹ := by rw [hleft, Matrix.one_mul]
  rw [oneShotIVWTheta_def, hV, hRHS, hinv_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hσ), one_smul, pooledOlsTheta_def,
    multipleOlsEstimate_def]

end ParameterEstimators

/-! ### 2. ATE Estimators and Finite-Sample Algebraic Identities -/

section ATEEStimators

/-- Local linear G-formula ATE estimator in study `k` (`eq:tauk`):
$\hat\tau_k = \frac{1}{n_k} \sum_{i : H_i = k} (X'_{k,i} \hat\theta_k^{(1)} -
X'_{k,i} \hat\theta_k^{(0)})$. -/
noncomputable def localATE {ι κ γ : Type*} [Fintype ι] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (k : κ) : ℝ :=
  plugInGFormula (fun i : {i : ι // H i = k} ↦ X i.1)
    (fun w x ↦ augmentVec x ⬝ᵥ localOlsTheta H W X Y k w)

lemma localATE_def {ι κ γ : Type*} [Fintype ι] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (k : κ) :
    localATE H W X Y k =
      plugInGFormula (fun i : {i : ι // H i = k} ↦ X i.1)
        (fun w x ↦ augmentVec x ⬝ᵥ localOlsTheta H W X Y k w) := rfl

/-- Pooled linear G-formula ATE estimator (`eq:pool`):
$\hat\tau_{\mathrm{pool}} = \frac{1}{n} \sum_{i=1}^n (X'_i \hat\theta_{\mathrm{pool}}^{(1)} -
X'_i \hat\theta_{\mathrm{pool}}^{(0)})$. -/
noncomputable def pooledATE {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]
    (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) : ℝ :=
  plugInGFormula X (fun w x ↦ augmentVec x ⬝ᵥ pooledOlsTheta W X Y w)

lemma pooledATE_def {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]
    (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) :
    pooledATE W X Y = plugInGFormula X (fun w x ↦ augmentVec x ⬝ᵥ pooledOlsTheta W X Y w) := rfl

/-- Meta-Analysis Sample-Size Weighted (Meta-SW) ATE estimator (`def:meta_sw`, `eq:meta_sw`):
$\hat\tau_{\mathrm{Meta\text{-}SW}} = \sum_{k \in \kappa} \frac{n_k}{n} \hat\tau_k$. -/
noncomputable def metaSWATE {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) : ℝ :=
  ∑ k : κ, ((Fintype.card {i : ι // H i = k} : ℝ) / (Fintype.card ι : ℝ)) * localATE H W X Y k

lemma metaSWATE_def {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) :
    metaSWATE H W X Y =
      ∑ k : κ, ((Fintype.card {i : ι // H i = k} : ℝ) / (Fintype.card ι : ℝ)) *
        localATE H W X Y k := rfl

/-- General weighted aggregation of local ATE estimates: $\sum_k u_k \hat\tau_k$. -/
def metaWeightedATE {κ : Type*} [Fintype κ] (u T : κ → ℝ) : ℝ := ∑ k : κ, u k * T k

lemma metaWeightedATE_def {κ : Type*} [Fintype κ] (u T : κ → ℝ) :
    metaWeightedATE u T = ∑ k : κ, u k * T k := rfl

/-- Meta-Analysis Inverse-Variance Weighted (Meta-IVW) ATE estimator (`def:meta_ivw`,
`eq:meta_ivw`): $\hat\tau_{\mathrm{Meta\text{-}IVW}} = \frac{\sum_k v_k^{-1} \hat\tau_k}{\sum_k
v_k^{-1}}$. -/
noncomputable def metaIVWATE {κ : Type*} [Fintype κ] (v T : κ → ℝ) : ℝ :=
  (∑ k : κ, (v k)⁻¹ * T k) / (∑ k : κ, (v k)⁻¹)

lemma metaIVWATE_def {κ : Type*} [Fintype κ] (v T : κ → ℝ) :
    metaIVWATE v T = (∑ k : κ, (v k)⁻¹ * T k) / (∑ k : κ, (v k)⁻¹) := rfl

/-- Local ATE evaluated with a shared federated outcome parameter $\hat\theta_{\mathrm{fed}}$
(`eq:theta_1S`, `eq:tauGDk`). -/
noncomputable def fedLocalATE {ι κ γ : Type*} [Fintype ι] [DecidableEq κ] [Fintype γ]
    (H : ι → κ) (X : ι → γ → ℝ) (θFed : Bool → Option γ → ℝ) (k : κ) : ℝ :=
  plugInGFormula (fun i : {i : ι // H i = k} ↦ X i.1) (fun w x ↦ augmentVec x ⬝ᵥ θFed w)

lemma fedLocalATE_def {ι κ γ : Type*} [Fintype ι] [DecidableEq κ] [Fintype γ]
    (H : ι → κ) (X : ι → γ → ℝ) (θFed : Bool → Option γ → ℝ) (k : κ) :
    fedLocalATE H X θFed k =
      plugInGFormula (fun i : {i : ι // H i = k} ↦ X i.1)
        (fun w x ↦ augmentVec x ⬝ᵥ θFed w) := rfl

/-- Sample-size weighted aggregation of local ATEs built from a shared federated parameter
$\hat\theta_{\mathrm{fed}}$. -/
noncomputable def fedSWATE {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    (H : ι → κ) (X : ι → γ → ℝ) (θFed : Bool → Option γ → ℝ) : ℝ :=
  ∑ k : κ, ((Fintype.card {i : ι // H i = k} : ℝ) / (Fintype.card ι : ℝ)) *
    fedLocalATE H X θFed k

lemma fedSWATE_def {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    (H : ι → κ) (X : ι → γ → ℝ) (θFed : Bool → Option γ → ℝ) :
    fedSWATE H X θFed =
      ∑ k : κ, ((Fintype.card {i : ι // H i = k} : ℝ) / (Fintype.card ι : ℝ)) *
        fedLocalATE H X θFed k := rfl

/-- One-Shot SW Federation – SW Aggregation ATE estimator (`def:1SSSSS`, `eq:1SSSSS`). -/
noncomputable def oneShotSWATE {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) : ℝ :=
  fedSWATE H X (oneShotSWTheta H W X Y)

lemma oneShotSWATE_def {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) :
    oneShotSWATE H W X Y = fedSWATE H X (oneShotSWTheta H W X Y) := rfl

/-- One-Shot IVW Federation – SW Aggregation ATE estimator (`def:1SIVWSS`, `eq:1SIVWSS`). -/
noncomputable def oneShotIVWATE {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ)
    (σ : ℝ) : ℝ :=
  fedSWATE H X (oneShotIVWTheta H W X Y σ)

lemma oneShotIVWATE_def {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (σ : ℝ) :
    oneShotIVWATE H W X Y σ = fedSWATE H X (oneShotIVWTheta H W X Y σ) := rfl

/-- Gradient-Descent Federation – SW Aggregation ATE estimator (`def:GDSW`, `eq:GDSW`). -/
noncomputable def gdATE {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    (H : ι → κ) (X : ι → γ → ℝ) (θGD : Bool → Option γ → ℝ) : ℝ :=
  fedSWATE H X θGD

lemma gdATE_def {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    (H : ι → κ) (X : ι → γ → ℝ) (θGD : Bool → Option γ → ℝ) :
    gdATE H X θGD = fedSWATE H X θGD := rfl

/-- Linear plug-in G-formula equals the dot product of the sample average augmented covariate vector
with $\theta^{(1)} - \theta^{(0)}$. -/
lemma plugInGFormula_linear_eq_dotProduct {ι γ : Type*} [Fintype ι] [Fintype γ]
    (X : ι → γ → ℝ) (θ : Bool → Option γ → ℝ) :
    plugInGFormula X (fun w x ↦ augmentVec x ⬝ᵥ θ w) =
      vecMean (fun i ↦ augmentVec (X i)) ⬝ᵥ (θ true - θ false) := by
  simp only [plugInGFormula_def, scalarMean_def, vecMean_def, dotProduct, Pi.sub_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact finite-sample cancellation identity (`appendix.tex:508-510`):
sample-size weighted aggregation of local federated ATE estimates equals the pooled plug-in
G-formula evaluated with $\hat\theta_{\mathrm{fed}}$. -/
theorem fedSWATE_eq_plugInGFormula {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] (H : ι → κ) (X : ι → γ → ℝ) (θFed : Bool → Option γ → ℝ) :
    fedSWATE H X θFed = plugInGFormula X (fun w x ↦ augmentVec x ⬝ᵥ θFed w) := by
  rw [fedSWATE_def, plugInGFormula_def, scalarMean_def, sum_univ_eq_sum_study H, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fedLocalATE_def, plugInGFormula_def, scalarMean_def]
  by_cases hk : Fintype.card {i : ι // H i = k} = 0
  · have : IsEmpty {i : ι // H i = k} := Fintype.card_eq_zero_iff.mp hk
    simp
  · have hknz : (Fintype.card {i : ι // H i = k} : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    field_simp [hknz]

/-- Corollary of Theorem 1: under Local Full Rank and `σ ≠ 0`, the finite-sample one-shot IVW ATE
estimator equals the pooled ATE estimator identically. -/
theorem oneShotIVWATE_eq_pooledATE {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] [Fintype γ] [DecidableEq γ] {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ}
    (Y : ι → ℝ) {σ : ℝ} (hσ : σ ≠ 0) (hfull : IsLocalFullRank H W X) :
    oneShotIVWATE H W X Y σ = pooledATE W X Y := by
  rw [oneShotIVWATE_def, fedSWATE_eq_plugInGFormula, pooledATE_def]
  congr 1
  ext w x
  rw [oneShotIVWTheta_eq_pooledOlsTheta Y hσ hfull w]

/-- If the federated gradient-descent outcome parameter estimator equals the pooled OLS estimator,
then $\hat\tau_{\mathrm{GD}} = \hat\tau_{\mathrm{pool}}$ identically (`main_aistats.tex:742`). -/
theorem gdATE_eq_pooledATE_of_theta_eq {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ)
    {θGD : Bool → Option γ → ℝ} (hθ : ∀ w, θGD w = pooledOlsTheta W X Y w) :
    gdATE H X θGD = pooledATE W X Y := by
  rw [gdATE_def, fedSWATE_eq_plugInGFormula, pooledATE_def]
  congr 1; ext w x; rw [hθ w]

/-- Sharper quadratic ATE approximation bound for $\hat\tau_{\mathrm{GD}}$ relative to
$\hat\tau_{\mathrm{pool}}$:
$(\hat\tau_{\mathrm{pool}} - \hat\tau_{\mathrm{GD}})^2 \le
2 \|\overline{X'}\|_2^2 (\epsilon^{(1)} + \epsilon^{(0)})$. -/
theorem sq_pooledATE_sub_gdATE_le_two {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ)
    (θGD : Bool → Option γ → ℝ) :
    (pooledATE W X Y - gdATE H X θGD) ^ 2 ≤
      2 * ‖WithLp.toLp 2 (vecMean fun i ↦ augmentVec (X i))‖ ^ 2 *
        (‖WithLp.toLp 2 (pooledOlsTheta W X Y true - θGD true)‖ ^ 2 +
          ‖WithLp.toLp 2 (pooledOlsTheta W X Y false - θGD false)‖ ^ 2) := by
  set xbar := vecMean fun i ↦ augmentVec (X i)
  set d1 := pooledOlsTheta W X Y true - θGD true
  set d0 := pooledOlsTheta W X Y false - θGD false
  have hdiff : pooledATE W X Y - gdATE H X θGD = xbar ⬝ᵥ (d1 - d0) := by
    rw [pooledATE_def, gdATE_def, fedSWATE_eq_plugInGFormula,
      plugInGFormula_linear_eq_dotProduct, plugInGFormula_linear_eq_dotProduct,
      ← dotProduct_sub]
    congr 1; ext o; simp only [d1, d0, Pi.sub_apply]; ring
  rw [hdiff]
  have hcs : (xbar ⬝ᵥ (d1 - d0)) ^ 2 ≤
      ‖WithLp.toLp 2 xbar‖ ^ 2 * ‖WithLp.toLp 2 (d1 - d0)‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm (WithLp.toLp 2 xbar) (WithLp.toLp 2 (d1 - d0))
    have hinner : inner ℝ (WithLp.toLp 2 xbar) (WithLp.toLp 2 (d1 - d0)) = xbar ⬝ᵥ (d1 - d0) := by
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun o _ ↦ by simp [mul_comm]
    rw [hinner] at h1
    have hsq := mul_self_le_mul_self (abs_nonneg _) h1
    simpa [sq, sq_abs, mul_mul_mul_comm] using hsq
  have hnorm_sub : ‖WithLp.toLp 2 (d1 - d0)‖ ^ 2 ≤
      2 * (‖WithLp.toLp 2 d1‖ ^ 2 + ‖WithLp.toLp 2 d0‖ ^ 2) := by
    have heq : ∀ v : Option γ → ℝ, ‖WithLp.toLp 2 v‖ ^ 2 = ∑ o : Option γ, v o ^ 2 := fun v ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun o _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [heq, heq, heq, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun o _ ↦ ?_
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (d1 o + d0 o)]
  have hnn : 0 ≤ ‖WithLp.toLp 2 xbar‖ ^ 2 := sq_nonneg _
  calc
    (xbar ⬝ᵥ (d1 - d0)) ^ 2
        ≤ ‖WithLp.toLp 2 xbar‖ ^ 2 * ‖WithLp.toLp 2 (d1 - d0)‖ ^ 2 := hcs
    _ ≤ ‖WithLp.toLp 2 xbar‖ ^ 2 * (2 * (‖WithLp.toLp 2 d1‖ ^ 2 + ‖WithLp.toLp 2 d0‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm_sub hnn
    _ = 2 * ‖WithLp.toLp 2 xbar‖ ^ 2 * (‖WithLp.toLp 2 d1‖ ^ 2 + ‖WithLp.toLp 2 d0‖ ^ 2) := by
        ring

/-- Gradient-descent ATE estimation error bound (`main_aistats.tex:735-736`):
$$(\hat\tau_{\mathrm{pool}} - \hat\tau_{\mathrm{GD}})^2 \le
  \left\|\frac{2}{n}\sum_{i \in \iota} X'_i\right\|_2^2 (\epsilon^{(1)} + \epsilon^{(0)}),$$
where $\epsilon^{(w)} = \|\hat\theta_{\mathrm{pool}}^{(w)} - \hat\theta_{\mathrm{GD}}^{(w)}\|_2^2$.
-/
theorem sq_pooledATE_sub_gdATE_le {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ)
    (θGD : Bool → Option γ → ℝ) :
    (pooledATE W X Y - gdATE H X θGD) ^ 2 ≤
      ‖(2 : ℝ) • WithLp.toLp 2 (vecMean fun i ↦ augmentVec (X i))‖ ^ 2 *
        (‖WithLp.toLp 2 (pooledOlsTheta W X Y true - θGD true)‖ ^ 2 +
          ‖WithLp.toLp 2 (pooledOlsTheta W X Y false - θGD false)‖ ^ 2) := by
  have h2 := sq_pooledATE_sub_gdATE_le_two H W X Y θGD
  have h4 : ‖(2 : ℝ) • WithLp.toLp 2 (vecMean fun i ↦ augmentVec (X i))‖ ^ 2 =
      4 * ‖WithLp.toLp 2 (vecMean fun i ↦ augmentVec (X i))‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]; ring
  rw [h4]
  have hnn : 0 ≤ ‖WithLp.toLp 2 (vecMean fun i ↦ augmentVec (X i))‖ ^ 2 *
      (‖WithLp.toLp 2 (pooledOlsTheta W X Y true - θGD true)‖ ^ 2 +
        ‖WithLp.toLp 2 (pooledOlsTheta W X Y false - θGD false)‖ ^ 2) := by positivity
  linarith

end ATEEStimators

/-! ### 3. Study-Effect Adjusted Estimators and Frisch-Waugh / Intercept Identities -/

section StudyEffectEstimators

/-- Adjusted pooled OLS parameter estimator with $K - 1$ study membership dummies relative to
reference study `k₀` (`def:GD_adj`). -/
noncomputable def adjustedPooledOlsTheta {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (k₀ : κ) (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ)
    (Y : ι → ℝ) (w : Bool) : Option (γ ⊕ {k : κ // k ≠ k₀}) → ℝ :=
  multipleOlsEstimate (adjustedArmDesign k₀ H W X w) (pooledArmOutcome W Y w)

/-- Adjusted pooled / GD ATE estimator (`def:GD_adj`):
$\hat\tau_{\mathrm{GD}\circ} = \frac{1}{n} \sum_{i \in \iota}
\tilde X'_i (\hat\theta_{\mathrm{GD}\circ}^{(1)} - \hat\theta_{\mathrm{GD}\circ}^{(0)})$. -/
noncomputable def adjustedPooledATE {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (k₀ : κ) (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ)
    (Y : ι → ℝ) : ℝ :=
  scalarMean fun i ↦
    adjustedAugmentVec k₀ (H i) (X i) ⬝ᵥ
      (adjustedPooledOlsTheta k₀ H W X Y true - adjustedPooledOlsTheta k₀ H W X Y false)

/-- One-hot study + covariate pooled OLS parameter estimator (equivalent basis without choosing
a reference study). -/
noncomputable def oneHotPooledOlsTheta {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ)
    (Y : ι → ℝ) (w : Bool) : κ ⊕ γ → ℝ :=
  multipleOlsEstimate (oneHotArmDesign H W X w) (pooledArmOutcome W Y w)

/-- One-hot study + covariate adjusted pooled ATE estimator. -/
noncomputable def oneHotPooledATE {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) : ℝ :=
  scalarMean fun i ↦
    oneHotStudyVec (H i) (X i) ⬝ᵥ
      (oneHotPooledOlsTheta H W X Y true - oneHotPooledOlsTheta H W X Y false)

lemma adjustedToOneHot_mul_oneHotToAdjusted {κ γ : Type*} [Fintype κ] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] (k₀ : κ) :
    adjustedToOneHotMatrix (γ := γ) k₀ * oneHotToAdjustedMatrix (γ := γ) k₀ = 1 := by
  rw [adjustedToOneHotMatrix_def, oneHotToAdjustedMatrix_def]
  ext a b
  cases a with
  | inl ka =>
    cases b with
    | inl kb =>
      simp only [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_sum_type,
        Matrix.of_apply, one_mul, mul_zero,
        Finset.sum_const_zero, zero_add, Matrix.one_apply, Sum.inl.injEq]
      by_cases hka : ka = k₀
      · subst hka
        have hzero : ∀ x : {k : κ // k ≠ ka},
            (if ka = x.1 then (1 : ℝ) else 0) *
              (if kb = x.1 then 1 else if kb = ka then -1 else 0) = 0 := fun x ↦ by
          simp [x.2.symm]
        simp_rw [hzero, Finset.sum_const_zero, add_zero, eq_comm]
      · have hsum : ∑ x : {k : κ // k ≠ k₀},
            (if ka = x.1 then (1 : ℝ) else 0) *
              (if kb = x.1 then 1 else if kb = k₀ then -1 else 0) =
            if kb = ka then 1 else if kb = k₀ then -1 else 0 := by
          have hmem : (⟨ka, hka⟩ : {k : κ // k ≠ k₀}) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ hmem]
          have hrest : ∑ x ∈ Finset.univ.erase (⟨ka, hka⟩ : {k : κ // k ≠ k₀}),
              (if ka = x.1 then (1 : ℝ) else 0) *
                (if kb = x.1 then 1 else if kb = k₀ then -1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hne : ka ≠ x.1 := fun heq ↦
              (Finset.mem_erase.mp hx).1 (Subtype.ext heq.symm)
            simp [hne]
          rw [hrest, add_zero]; simp
        rw [hsum]
        by_cases hkb : kb = k₀
        · subst hkb; simp [hka, Ne.symm hka]
        · simp [hkb, eq_comm]
    | inr jb =>
      simp [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_sum_type]
  | inr ja =>
    cases b with
    | inl kb =>
      simp [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_sum_type]
    | inr jb =>
      simp [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_sum_type, Matrix.one_apply]

/-- Change-of-basis identity: under full column rank of `oneHotArmDesign`, the reference-study
dummy OLS estimator (`def:GD_adj`) transforms linearly into the one-hot study OLS estimator,
confirming that the choice of reference study `k₀` is without loss of generality
(`appendix.tex:888`). -/
theorem adjustedToOneHot_mulVec_adjustedPooledOlsTheta {ι κ γ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Fintype γ] [DecidableEq γ] (k₀ : κ) {H : ι → κ} {W : ι → Bool}
    {X : ι → γ → ℝ} (Y : ι → ℝ) (w : Bool)
    (hfull : Function.Injective (oneHotArmDesign H W X w).mulVec) :
    adjustedToOneHotMatrix (γ := γ) k₀ *ᵥ adjustedPooledOlsTheta k₀ H W X Y w =
      oneHotPooledOlsTheta H W X Y w := by
  set P := adjustedToOneHotMatrix (γ := γ) k₀
  set Q := oneHotToAdjustedMatrix (γ := γ) k₀
  set A := oneHotArmDesign H W X w
  set y := pooledArmOutcome W Y w
  have hQP : Q * P = 1 := oneHotToAdjusted_mul_adjustedToOneHot k₀
  have hPQ : P * Q = 1 := adjustedToOneHot_mul_oneHotToAdjusted k₀
  have hAP_inj : Function.Injective (A * P).mulVec := by
    intro u v huv
    have hPu : P *ᵥ u = P *ᵥ v := hfull (by simpa [Matrix.mulVec_mulVec] using huv)
    have hQPu := congr_arg (Q *ᵥ ·) hPu
    simpa [Matrix.mulVec_mulVec, hQP] using hQPu
  have hAP_unit : IsUnit (gramMatrix (A * P)).det :=
    (isUnit_det_gramMatrix_iff_injective (A * P)).mpr hAP_inj
  have hA_unit : IsUnit (gramMatrix A).det :=
    (isUnit_det_gramMatrix_iff_injective A).mpr hfull
  have hnorm_adj : gramMatrix (A * P) *ᵥ adjustedPooledOlsTheta k₀ H W X Y w = (A * P)ᵀ *ᵥ y := by
    rw [adjustedPooledOlsTheta, adjustedArmDesign_eq_oneHotArmDesign_mul]
    exact gramMatrix_mulVec_multipleOlsEstimate hAP_unit y
  have hnorm_oh : gramMatrix A *ᵥ (P *ᵥ adjustedPooledOlsTheta k₀ H W X Y w) = Aᵀ *ᵥ y := by
    have h1 : Pᵀ *ᵥ (gramMatrix A *ᵥ (P *ᵥ adjustedPooledOlsTheta k₀ H W X Y w)) =
        Pᵀ *ᵥ (Aᵀ *ᵥ y) := by
      simpa [gramMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        using hnorm_adj
    have hQtPt : Qᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
    calc
      gramMatrix A *ᵥ (P *ᵥ adjustedPooledOlsTheta k₀ H W X Y w)
          = (Qᵀ * Pᵀ) *ᵥ (gramMatrix A *ᵥ (P *ᵥ adjustedPooledOlsTheta k₀ H W X Y w)) := by
            rw [hQtPt, Matrix.one_mulVec]
      _ = Qᵀ *ᵥ (Pᵀ *ᵥ (gramMatrix A *ᵥ (P *ᵥ adjustedPooledOlsTheta k₀ H W X Y w))) := by
            rw [← Matrix.mulVec_mulVec]
      _ = Qᵀ *ᵥ (Pᵀ *ᵥ (Aᵀ *ᵥ y)) := by rw [h1]
      _ = (Qᵀ * Pᵀ) *ᵥ (Aᵀ *ᵥ y) := by rw [Matrix.mulVec_mulVec]
      _ = Aᵀ *ᵥ y := by rw [hQtPt, Matrix.one_mulVec]
  have hnorm_orig : gramMatrix A *ᵥ oneHotPooledOlsTheta H W X Y w = Aᵀ *ᵥ y :=
    gramMatrix_mulVec_multipleOlsEstimate hA_unit y
  have hdiff : gramMatrix A *ᵥ (P *ᵥ adjustedPooledOlsTheta k₀ H W X Y w) =
      gramMatrix A *ᵥ oneHotPooledOlsTheta H W X Y w := hnorm_oh.trans hnorm_orig.symm
  exact (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hA_unit))
    hdiff

/-- Reference-study invariance (`appendix.tex:888`): under full column rank of `oneHotArmDesign`,
`adjustedPooledATE k₀` equals `oneHotPooledATE` identically for every choice of reference study
`k₀`. -/
theorem adjustedPooledATE_eq_oneHotPooledATE {ι κ γ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Fintype γ] [DecidableEq γ] (k₀ : κ) {H : ι → κ} {W : ι → Bool}
    {X : ι → γ → ℝ} (Y : ι → ℝ) (hfull : ∀ w, Function.Injective (oneHotArmDesign H W X w).mulVec) :
    adjustedPooledATE k₀ H W X Y = oneHotPooledATE H W X Y := by
  rw [adjustedPooledATE, oneHotPooledATE, scalarMean_def, scalarMean_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← oneHotStudyVec_eq_mulVec_adjusted k₀ (H i) (X i), Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub,
    adjustedToOneHot_mulVec_adjustedPooledOlsTheta k₀ Y true (hfull true),
    adjustedToOneHot_mulVec_adjustedPooledOlsTheta k₀ Y false (hfull false)]

/-- First normal equation (intercept identity, `appendix.tex:727`, `790`): under full column rank,
the local OLS intercept satisfies $\hat a_k^{(w)} = \overline{Y_k^{(w)}} -
\overline{X_k^{(w)}} \cdot \hat\beta_k^{(w)}$. -/
theorem paramIntercept_localOlsTheta {ι κ γ : Type*} [Fintype ι] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} (Y : ι → ℝ)
    (hfull : IsLocalFullRank H W X) (k : κ) (w : Bool) :
    paramIntercept (localOlsTheta H W X Y k w) =
      scalarMean (localArmOutcome H W Y k w) -
        vecMean (fun i : {i : ι // H i = k ∧ W i = w} ↦ X i.1) ⬝ᵥ
          paramSlope (localOlsTheta H W X Y k w) := by
  have hunit : IsUnit (gramMatrix (localArmDesign H W X k w)).det :=
    (isLocalFullRank_iff_isUnit_det H W X).mp hfull k w
  have hnorm := congr_fun (gramMatrix_mulVec_multipleOlsEstimate (y := localArmOutcome H W Y k w)
    hunit) none
  have hne : (Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) ≠ 0 := by
    have := hfull.nonempty_localArm k w
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hLHS : (gramMatrix (localArmDesign H W X k w) *ᵥ localOlsTheta H W X Y k w) none =
      (Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) *
        (paramIntercept (localOlsTheta H W X Y k w) +
          vecMean (fun i : {i : ι // H i = k ∧ W i = w} ↦ X i.1) ⬝ᵥ
            paramSlope (localOlsTheta H W X Y k w)) := by
    simp only [mulVec, dotProduct, gramMatrix_apply, localArmDesign_apply, augmentVec_none,
      one_mul, Fintype.sum_option, augmentVec_some, paramIntercept_def, paramSlope_def,
      vecMean_apply]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hswap : ∑ j : γ, (∑ i : {i : ι // H i = k ∧ W i = w}, X i.1 j) *
        localOlsTheta H W X Y k w (some j) =
        (Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) *
          ∑ j : γ, ((Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ)⁻¹ *
            ∑ i : {i : ι // H i = k ∧ W i = w}, X i.1 j) *
            localOlsTheta H W X Y k w (some j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hne]
    rw [hswap]; ring
  have hRHS : ((localArmDesign H W X k w)ᵀ *ᵥ localArmOutcome H W Y k w) none =
      (Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) * scalarMean (localArmOutcome H W Y k w) := by
    simp only [mulVec, dotProduct, Matrix.transpose_apply, localArmDesign_apply, augmentVec_none,
      one_mul, scalarMean_def]
    field_simp [hne]
  rw [← localOlsTheta_def] at hnorm
  rw [hLHS, hRHS] at hnorm
  have hcancel := mul_left_cancel₀ hne hnorm
  linarith

/-- Centered within-study covariate Gram matrix
$S_k^{(w)} = (X_k^{(w)} - \overline{X_k^{(w)}})^{\mathsf{T}}(X_k^{(w)} - \overline{X_k^{(w)}})$.
-/
noncomputable def localCenteredGram {ι κ γ : Type*} [Fintype ι] [DecidableEq κ] (H : ι → κ)
    (W : ι → Bool) (X : ι → γ → ℝ) (k : κ) (w : Bool) : Matrix γ γ ℝ :=
  let xbar := vecMean (fun i : {i : ι // H i = k ∧ W i = w} ↦ X i.1)
  gramMatrix (Matrix.of fun (i : {i : ι // H i = k ∧ W i = w}) (j : γ) ↦ X i.1 j - xbar j)

/-- Adjusted One-Shot SW federated slope estimator (`def:1S_adj`):
$\hat\beta_{\mathrm{SW}\circ}^{(w)} = \sum_k \frac{n_k^{(w)}}{n^{(w)}} \hat\beta_k^{(w)}$. -/
noncomputable def adjustedOneShotSWSlope {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ)
    (w : Bool) : γ → ℝ :=
  ∑ k : κ, ((Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) /
    (Fintype.card {i : ι // W i = w} : ℝ)) • paramSlope (localOlsTheta H W X Y k w)

/-- Adjusted One-Shot IVW federated slope estimator (`def:1S_adj`):
$\hat\beta_{\mathrm{IVW}\circ}^{(w)} = (\sum_l \sigma^{-2} S_l^{(w)})^{-1}
\sum_k (\sigma^{-2} S_k^{(w)}) \hat\beta_k^{(w)}$. -/
noncomputable def adjustedOneShotIVWSlope {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ)
    (σ : ℝ) (w : Bool) : γ → ℝ :=
  (∑ k : κ, (σ ^ 2)⁻¹ • localCenteredGram H W X k w)⁻¹ *ᵥ
    ∑ k : κ, ((σ ^ 2)⁻¹ • localCenteredGram H W X k w) *ᵥ paramSlope (localOlsTheta H W X Y k w)

/-- Adjusted One-Shot SW ATE estimator (`def:1S_adj`). -/
noncomputable def adjustedOneShotSWATE {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) : ℝ :=
  scalarMean fun i ↦
    (paramIntercept (localOlsTheta H W X Y (H i) true) -
      paramIntercept (localOlsTheta H W X Y (H i) false)) +
      X i ⬝ᵥ (adjustedOneShotSWSlope H W X Y true - adjustedOneShotSWSlope H W X Y false)

/-- Adjusted One-Shot IVW ATE estimator (`def:1S_adj`). -/
noncomputable def adjustedOneShotIVWATE {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ)
    (σ : ℝ) : ℝ :=
  scalarMean fun i ↦
    (paramIntercept (localOlsTheta H W X Y (H i) true) -
      paramIntercept (localOlsTheta H W X Y (H i) false)) +
      X i ⬝ᵥ (adjustedOneShotIVWSlope H W X Y σ true - adjustedOneShotIVWSlope H W X Y σ false)

private lemma sum_subtype_fin4 (p : Fin 4 → Prop) [DecidablePred p] (f : Fin 4 → ℝ) :
    (∑ i : {i : Fin 4 // p i}, f i.1) = ∑ i : Fin 4, if p i then f i else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) f, Finset.sum_filter]

/-- Concrete separation witness (`main_aistats.tex:1323`): in the presence of study effects and
distinct study covariate means, the adjusted one-shot IVW slope
$\hat\beta_{\mathrm{IVW}\circ}^{(w)}$ strictly differs from the unadjusted one-shot IVW slope
$\hat\beta_{\mathrm{1S\text{-}IVW}}^{(w)}$. -/
theorem exists_adjustedOneShotIVWSlope_ne_oneShotIVWSlope :
    ∃ (H : Fin 4 → Fin 2) (W : Fin 4 → Bool) (X : Fin 4 → Fin 1 → ℝ) (Y : Fin 4 → ℝ),
      (∀ k, Function.Injective (localArmDesign H W X k true).mulVec) ∧
        adjustedOneShotIVWSlope H W X Y 1 true ≠ paramSlope (oneShotIVWTheta H W X Y 1 true) := by
  let H : Fin 4 → Fin 2 := fun i ↦ if i.1 < 2 then 0 else 1
  let W : Fin 4 → Bool := fun _ ↦ true
  let Xv : Fin 4 → ℝ := fun i ↦ if i.1 < 2 then (i.1 : ℝ) else 10 + ((i.1 - 2 : ℕ) : ℝ)
  let X : Fin 4 → Fin 1 → ℝ := fun i _ ↦ Xv i
  let Y : Fin 4 → ℝ := fun i ↦ if i.1 < 2 then (i.1 : ℝ) else 100 + ((i.1 - 2 : ℕ) : ℝ)
  have hinj0 : Function.Injective (localArmDesign H W X 0 true).mulVec := by
    intro u v huv
    have h0 := congr_fun huv ⟨0, by simp [H, W]⟩
    have h1 := congr_fun huv ⟨1, by simp [H, W]⟩
    norm_num [mulVec, dotProduct, Fintype.sum_option, Fin.sum_univ_one, localArmDesign_apply,
      augmentVec_none, augmentVec_some, X, Xv] at h0 h1
    ext o; cases o with
    | none => exact h0
    | some j =>
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj; linarith
  have hinj1 : Function.Injective (localArmDesign H W X 1 true).mulVec := by
    intro u v huv
    have h0 := congr_fun huv ⟨2, by simp [H, W]⟩
    have h1 := congr_fun huv ⟨3, by simp [H, W]⟩
    norm_num [mulVec, dotProduct, Fintype.sum_option, Fin.sum_univ_one, localArmDesign_apply,
      augmentVec_none, augmentVec_some, X, Xv] at h0 h1
    ext o; cases o with
    | none => linarith
    | some j =>
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj; linarith
  refine ⟨H, W, X, Y, fun k ↦ by fin_cases k <;> [exact hinj0; exact hinj1], ?_⟩
  intro heq
  have hval := congr_fun heq 0
  have hloc0 : localOlsTheta H W X Y 0 true = paramVec 0 (fun _ ↦ 1) := by
    have hy : localArmOutcome H W Y 0 true =
        localArmDesign H W X 0 true *ᵥ paramVec 0 (fun _ ↦ 1) := by
      ext ⟨i, hi⟩
      fin_cases i
      · norm_num [X, Xv, Y, localArmOutcome_apply, localArmDesign_apply, mulVec, dotProduct,
          Fintype.sum_option]
      · norm_num [X, Xv, Y, localArmOutcome_apply, localArmDesign_apply, mulVec, dotProduct,
          Fintype.sum_option]
      · exfalso; norm_num [H] at hi
      · exfalso; norm_num [H] at hi
    rw [localOlsTheta_def, hy,
      multipleOlsEstimate_mulVec ((isUnit_det_gramMatrix_iff_injective _).mpr hinj0)]
  have hloc1 : localOlsTheta H W X Y 1 true = paramVec 90 (fun _ ↦ 1) := by
    have hy : localArmOutcome H W Y 1 true =
        localArmDesign H W X 1 true *ᵥ paramVec 90 (fun _ ↦ 1) := by
      ext ⟨i, hi⟩
      fin_cases i
      · exfalso; norm_num [H] at hi
      · exfalso; norm_num [H] at hi
      · norm_num [X, Xv, Y, localArmOutcome_apply, localArmDesign_apply, mulVec, dotProduct,
          Fintype.sum_option]
      · norm_num [X, Xv, Y, localArmOutcome_apply, localArmDesign_apply, mulVec, dotProduct,
          Fintype.sum_option]
    rw [localOlsTheta_def, hy,
      multipleOlsEstimate_mulVec ((isUnit_det_gramMatrix_iff_injective _).mpr hinj1)]
  have hL : adjustedOneShotIVWSlope H W X Y 1 true 0 = 1 := by
    have hS0 : localCenteredGram H W X 0 true = Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) := by
      ext a b
      have ha : a = 0 := Subsingleton.elim a 0
      have hb : b = 0 := Subsingleton.elim b 0
      subst ha; subst hb
      have hcard : Fintype.card {i : Fin 4 // H i = 0 ∧ W i = true} = 2 := by decide
      have hm : vecMean (fun i : {i : Fin 4 // H i = 0 ∧ W i = true} ↦ X i.1) 0 = 1 / 2 := by
        rw [vecMean_apply, hcard,
          sum_subtype_fin4 (fun i : Fin 4 ↦ H i = 0 ∧ W i = true) (fun i ↦ X i 0)]
        norm_num [Fin.sum_univ_four, H, W, X, Xv]
      simp only [localCenteredGram, gramMatrix_apply, Matrix.of_apply]
      rw [hm, sum_subtype_fin4 (fun i : Fin 4 ↦ H i = 0 ∧ W i = true)
        (fun i ↦ (X i 0 - 1 / 2) * (X i 0 - 1 / 2))]
      norm_num [Fin.sum_univ_four, H, W, X, Xv]
    have hS1 : localCenteredGram H W X 1 true = Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) := by
      ext a b
      have ha : a = 0 := Subsingleton.elim a 0
      have hb : b = 0 := Subsingleton.elim b 0
      subst ha; subst hb
      have hcard : Fintype.card {i : Fin 4 // H i = 1 ∧ W i = true} = 2 := by decide
      have hm : vecMean (fun i : {i : Fin 4 // H i = 1 ∧ W i = true} ↦ X i.1) 0 = 21 / 2 := by
        rw [vecMean_apply, hcard,
          sum_subtype_fin4 (fun i : Fin 4 ↦ H i = 1 ∧ W i = true) (fun i ↦ X i 0)]
        norm_num [Fin.sum_univ_four, H, W, X, Xv]
      simp only [localCenteredGram, gramMatrix_apply, Matrix.of_apply]
      rw [hm, sum_subtype_fin4 (fun i : Fin 4 ↦ H i = 1 ∧ W i = true)
        (fun i ↦ (X i 0 - 21 / 2) * (X i 0 - 21 / 2))]
      norm_num [Fin.sum_univ_four, H, W, X, Xv]
    rw [adjustedOneShotIVWSlope, Fin.sum_univ_two, Fin.sum_univ_two, hS0, hS1, hloc0, hloc1]
    simp only [one_pow, inv_one, one_smul, paramSlope_paramVec]
    set M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    have hsumM : M + M = 1 := by ext a b; fin_cases a; fin_cases b; norm_num [M]
    have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (mul_one 1)
    change ((M + M)⁻¹ *ᵥ (M *ᵥ (fun _ ↦ 1) + M *ᵥ (fun _ ↦ 1))) 0 = 1
    rw [hsumM, hinv1, Matrix.one_mulVec]
    norm_num [M, mulVec, dotProduct]
  have hR : paramSlope (oneShotIVWTheta H W X Y 1 true) 0 ≠ 1 := by
    have hnorm : gramMatrix (pooledArmDesign W X true) *ᵥ oneShotIVWTheta H W X Y 1 true =
        (pooledArmDesign W X true)ᵀ *ᵥ pooledArmOutcome W Y true := by
      have hloc_unit : ∀ k : Fin 2, IsUnit (gramMatrix (localArmDesign H W X k true)).det :=
        fun k ↦ (isUnit_det_gramMatrix_iff_injective _).mpr
          (by fin_cases k <;> [exact hinj0; exact hinj1])
      have hpool_unit : IsUnit (gramMatrix (pooledArmDesign W X true)).det := by
        rw [← Matrix.isUnit_iff_isUnit_det, gramMatrix_pooledArmDesign_eq_sum H W X true,
          Fin.sum_univ_two]
        have h0 := ((gramMatrix_posSemidef _).posDef_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det _).mpr (hloc_unit 0)))
        exact (h0.add_posSemidef (gramMatrix_posSemidef _)).isUnit
      rw [oneShotIVWTheta_def]
      simp only [one_pow, inv_one, one_smul]
      rw [← gramMatrix_pooledArmDesign_eq_sum H W X true, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hpool_unit, Matrix.one_mulVec]
      have hterm : ∀ k : Fin 2, gramMatrix (localArmDesign H W X k true) *ᵥ
          localOlsTheta H W X Y k true =
          (localArmDesign H W X k true)ᵀ *ᵥ localArmOutcome H W Y k true :=
        fun k ↦ gramMatrix_mulVec_multipleOlsEstimate (hloc_unit k) (localArmOutcome H W Y k true)
      simp_rw [hterm, ← transpose_mulVec_pooledArmOutcome_eq_sum H W X Y true]
    intro hslope1
    have h0 := congr_fun hnorm none
    have h1 := congr_fun hnorm (some 0)
    have hs : oneShotIVWTheta H W X Y 1 true (some 0) = 1 := hslope1
    simp only [mulVec, dotProduct, Fintype.sum_option, Fin.sum_univ_one, gramMatrix_apply,
      Matrix.transpose_apply, pooledArmDesign_apply, pooledArmOutcome_apply, augmentVec_none,
      augmentVec_some, hs, one_mul, mul_one] at h0 h1
    have hsub : ∀ f : Fin 4 → ℝ, (∑ i : {i : Fin 4 // W i = true}, f i.1) = ∑ i : Fin 4, f i :=
      fun f ↦ by
        rw [sum_subtype_fin4 (fun i : Fin 4 ↦ W i = true) f]
        simp [W]
    have hcard : Fintype.card {i : Fin 4 // W i = true} = 4 := by decide
    have hs1 : (∑ i : {i : Fin 4 // W i = true}, (1 : ℝ)) = 4 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]; norm_num
    have hsX : (∑ i : {i : Fin 4 // W i = true}, X i.1 0) = 22 := by
      rw [hsub (fun i ↦ X i 0)]; norm_num [Fin.sum_univ_four, X, Xv]
    have hsX2 : (∑ i : {i : Fin 4 // W i = true}, X i.1 0 * X i.1 0) = 222 := by
      rw [hsub (fun i ↦ X i 0 * X i 0)]; norm_num [Fin.sum_univ_four, X, Xv]
    have hsY : (∑ i : {i : Fin 4 // W i = true}, Y i.1) = 202 := by
      rw [hsub Y]; norm_num [Fin.sum_univ_four, Y]
    have hsXY : (∑ i : {i : Fin 4 // W i = true}, X i.1 0 * Y i.1) = 2112 := by
      rw [hsub (fun i ↦ X i 0 * Y i)]; norm_num [Fin.sum_univ_four, X, Xv, Y]
    rw [hs1, hsX, hsY] at h0
    rw [hsX, hsX2, hsXY] at h1
    linarith
  exact hR (hval.symm.trans hL)

end StudyEffectEstimators

end Papers.arxiv_2410_16870

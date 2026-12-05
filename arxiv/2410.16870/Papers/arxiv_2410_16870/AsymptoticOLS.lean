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

public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_16870.Estimators

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Strong Laws, Eventual Full Rank, and Multivariate CLTs for Outcome-Model Estimators

Asymptotic theory for all linear outcome-model parameter estimators in `arXiv:2410.16870v1`
(`appendix.tex`, B.2.3 lines 252-292 / Table 2, B.2.5 lines 373-384, B.4.2 lines 880-926):
1. Multi-study i.i.d. model (`MultiStudySample`), `pooledArmSecondMoment`, `oneHotParam`, and
   derived population moment identities.
2. Strong laws for arm proportions, sample means, and empirical Gram matrices, yielding eventual
   a.s. `IsLocalFullRank`, `IsFederatedFullRank`, and full column rank of `oneHotArmDesign`.
3. Outcome-model parameter CLTs (`TendstoInDistribution` to `multivariateGaussian`) for
   `localOlsTheta` (`√n` and `√(n_k^{(w)})` scalings), `pooledOlsTheta`, `oneShotIVWTheta`,
   `oneShotSWTheta`, and `oneHotPooledOlsTheta`.
4. Block-diagonal joint CLTs pairing local/one-hot arm scores with centered covariate effects.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Matrix Function

namespace Papers.arxiv_2410_16870

/-! ### 1. Moment Helpers, Matrix Utilities, and Generic Slutsky -/

section Helpers

/-- Arm-specific pooled augmented second-moment matrix
$A^{(w)} = \sum_{k \in \kappa} \rho_k^{(w)} A(\mu_k, S_k)$. -/
noncomputable def pooledArmSecondMoment {κ γ : Type*} [Fintype κ] (ρ p : κ → ℝ) (μ : κ → γ → ℝ)
    (S : κ → Matrix γ γ ℝ) (w : Bool) : Matrix (Option γ) (Option γ) ℝ :=
  ∑ k : κ, armStudyWeight ρ p w k • augmentedSecondMomentMatrix (μ k) (S k)

lemma pooledArmSecondMoment_eq {κ γ : Type*} [Fintype κ] [Nonempty κ] {ρ p : κ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (μ : κ → γ → ℝ) (S : κ → Matrix γ γ ℝ) (w : Bool) :
    pooledArmSecondMoment ρ p μ S w = augmentedSecondMomentMatrix
      (mixtureMean (armStudyWeight ρ p w) μ) (mixtureCov (armStudyWeight ρ p w) μ S) :=
  sum_augmentedSecondMomentMatrix_eq (sum_armStudyWeight hρ hρsum hp0 hp1 w) μ S

lemma pooledArmSecondMoment_posDef {κ γ : Type*} [Fintype κ] [Nonempty κ] [Finite γ] {ρ p : κ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (μ : κ → γ → ℝ) {S : κ → Matrix γ γ ℝ} (hS : ∀ k, (S k).PosDef) (w : Bool) :
    (pooledArmSecondMoment ρ p μ S w).PosDef :=
  pooledArmSecondMoment_eq hρ hρsum hp0 hp1 μ S w ▸ augmentedSecondMomentMatrix_posDef _
    (mixtureCov_posDef (armStudyWeight_pos hρ hρsum hp0 hp1 w) μ hS)

lemma pooledArmSecondMoment_const {κ γ : Type*} [Fintype κ] [Nonempty κ] {ρ p : κ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    {μ : κ → γ → ℝ} {S : κ → Matrix γ γ ℝ} {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, μ k = μ₀) (hS : ∀ k, S k = S₀) (w : Bool) :
    pooledArmSecondMoment ρ p μ S w = augmentedSecondMomentMatrix μ₀ S₀ := by
  simp only [pooledArmSecondMoment, hμ, hS, ← Finset.sum_smul,
    sum_armStudyWeight hρ hρsum hp0 hp1 w, one_smul]

/-- One-hot study + covariate true parameter vector `(c^{(w)} + h_k, β^{(w)})` under Model (2). -/
def oneHotParam {κ γ : Type*} (c : Bool → ℝ) (h : κ → ℝ) (β : Bool → γ → ℝ) (w : Bool) :
    κ ⊕ γ → ℝ := Sum.elim (fun k ↦ c w + h k) (β w)

@[simp, grind =] lemma oneHotParam_inl {κ γ : Type*} (c : Bool → ℝ) (h : κ → ℝ) (β : Bool → γ → ℝ)
    (w : Bool) (k : κ) : oneHotParam c h β w (Sum.inl k) = c w + h k := rfl
@[simp, grind =] lemma oneHotParam_inr {κ γ : Type*} (c : Bool → ℝ) (h : κ → ℝ) (β : Bool → γ → ℝ)
    (w : Bool) (j : γ) : oneHotParam c h β w (Sum.inr j) = β w j := rfl

private lemma oneHotStudyVec_inl {κ γ : Type*} [DecidableEq κ] (h : κ) (x : γ → ℝ) (k : κ) :
    oneHotStudyVec h x (Sum.inl k) = if h = k then 1 else 0 := rfl
private lemma oneHotStudyVec_inr {κ γ : Type*} [DecidableEq κ] (h : κ) (x : γ → ℝ) (j : γ) :
    oneHotStudyVec h x (Sum.inr j) = x j := rfl

lemma dotProduct_oneHotStudyVec_oneHotParam {κ γ : Type*} [Fintype κ] [DecidableEq κ] [Fintype γ]
    (c : Bool → ℝ) (h : κ → ℝ) (β : Bool → γ → ℝ) (k : κ) (x : γ → ℝ) (w : Bool) :
    oneHotStudyVec k x ⬝ᵥ oneHotParam c h β w = c w + h k + x ⬝ᵥ β w := by
  simp [dotProduct, Fintype.sum_sum_type, oneHotStudyVec_inl, oneHotStudyVec_inr]

private lemma sum_subtype_fin {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (f : Fin n → ℝ) :
    (∑ i : {i : Fin n // p i}, f i.1) = ∑ i : Fin n, if p i then f i else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) f, Finset.sum_filter]
private lemma card_subtype_fin {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (Fintype.card {i : Fin n // p i} : ℝ) = ∑ i : Fin n, if p i then (1 : ℝ) else 0 := by
  simpa using sum_subtype_fin p (fun _ ↦ (1 : ℝ))
private lemma meas_base_augment {κ γ : Type*} [MeasurableSpace κ] (a : Option γ) :
    Measurable fun t : κ × Bool × (γ → ℝ) ↦ augmentVec t.2.2 a := by
  cases a with
  | none => exact measurable_const
  | some j => exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
private lemma meas_base_h {κ γ : Type*} [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (k : κ) :
    MeasurableSet {t : κ × Bool × (γ → ℝ) | t.1 = k} :=
  measurable_fst (MeasurableSet.of_discrete (s := {k}))
private lemma meas_base_w {κ γ : Type*} [MeasurableSpace κ] (w : Bool) :
    MeasurableSet {t : κ × Bool × (γ → ℝ) | t.2.1 = w} :=
  (measurable_fst.comp measurable_snd) (MeasurableSet.of_discrete (s := {w}))
private lemma meas_base_hw {κ γ : Type*} [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (k : κ) (w : Bool) : MeasurableSet {t : κ × Bool × (γ → ℝ) | t.1 = k ∧ t.2.1 = w} :=
  (meas_base_h k).inter (meas_base_w w)
private lemma meas_base_oneHot {κ γ : Type*} [DecidableEq κ] [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] (s : κ ⊕ γ) :
    Measurable fun t : κ × Bool × (γ → ℝ) ↦ oneHotStudyVec t.1 t.2.2 s := by
  cases s with
  | inl k => exact Measurable.ite (meas_base_h k) measurable_const measurable_const
  | inr j => exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
private lemma meas_obsBase {κ γ : Type*} [MeasurableSpace κ] :
    Measurable fun z : κ × Bool × (γ → ℝ) × ℝ ↦ (z.1, z.2.1, z.2.2.1) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd)))
private lemma measurable_inv_mulVec {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {M : Ω → Matrix ι ι ℝ} {v : Ω → ι → ℝ} (hM : Measurable M) (hv : ∀ a, Measurable (v · a)) :
    Measurable fun ω ↦ (M ω)⁻¹ *ᵥ v ω :=
  measurable_pi_iff.mpr fun _ ↦ Finset.measurable_sum _ fun b _ ↦
    (Matrix.measurable_apply.comp (TauCeti.measurable_matrix_inv.comp hM)).mul (hv b)
private lemma memLp_ite_pred {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω}) (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ if p ω then f ω else 0) 2 P :=
  (show (fun ω ↦ if p ω then f ω else 0) = {ω | p ω}.indicator f by
    ext ω; simp [Set.indicator]) ▸ hf.indicator hp.nullMeasurableSet
private lemma integrable_ite_pred {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω}) (hf : Integrable f P) :
    Integrable (fun ω ↦ if p ω then f ω else 0) P :=
  (hf.indicator hp).congr (ae_of_all _ fun _ ↦ by simp [Set.indicator])
private lemma inv_smul_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hu := isUnit_det_of_posDef hM
  have hs : IsUnit (c • M).det := by
    rw [Matrix.det_smul]; exact ((isUnit_iff_ne_zero.mpr hc).pow _).mul hu
  have hr : (c • M) * (c⁻¹ • M⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ hu]
  calc (c • M)⁻¹ = (c • M)⁻¹ * ((c • M) * (c⁻¹ • M⁻¹)) := by rw [hr, Matrix.mul_one]
    _ = c⁻¹ • M⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hs, Matrix.one_mul]
private lemma inv_smul_mul_smul_mul_inv_smul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c σ : ℝ} (hc : c ≠ 0) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (c • M)⁻¹ * ((σ ^ 2 * c) • M) * (c • M)⁻¹ᵀ = (σ ^ 2 / c) • M⁻¹ := by
  have hT : M⁻¹ᵀ = M⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.inv.isHermitian
  simp only [inv_smul_of_posDef hc hM, Matrix.transpose_smul, hT, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef hM), Matrix.one_mul]
  congr 1; field_simp [hc]
private lemma toEuclideanLin_toLp {α β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (v : β → ℝ) :
    A.toEuclideanLin (WithLp.toLp 2 v) = WithLp.toLp 2 (A *ᵥ v) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
private lemma normalEq_ols_rescaled {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {D : Matrix ι α ℝ} {θ : α → ℝ} {e : ι → ℝ} (hD : IsUnit (gramMatrix D).det) {n : ℕ}
    (hn : 1 ≤ n) :
    ((n : ℝ)⁻¹ • gramMatrix D) *ᵥ (Real.sqrt n • (multipleOlsEstimate D (D *ᵥ θ + e) - θ)) =
      (Real.sqrt n)⁻¹ • (Dᵀ *ᵥ e) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsc : (n : ℝ)⁻¹ * Real.sqrt n = (Real.sqrt n)⁻¹ := by
    have hrt : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
    calc (n : ℝ)⁻¹ * Real.sqrt n = (Real.sqrt n * Real.sqrt n)⁻¹ * Real.sqrt n := by
          rw [Real.mul_self_sqrt hnpos.le]
      _ = (Real.sqrt n)⁻¹ := by field_simp [hrt]
  rw [multipleOlsEstimate_mulVec_add hD θ e, add_sub_cancel_left, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, hsc, gramMatrix_mulVec_multipleOlsEstimate hD]
private lemma eventually_gram_posDef_of_tendsto {ι : Type*} [Finite ι]
    {G : ℕ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hpsd : ∀ n, (G n).PosSemidef) (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • G n) atTop (𝓝 M)) :
    ∀ᶠ n : ℕ in atTop, (G n).PosDef := by
  have hherm : ∀ᶠ n : ℕ in atTop, ((n : ℝ)⁻¹ • G n).IsHermitian :=
    Eventually.of_forall fun n ↦ ((hpsd n).smul (inv_nonneg.mpr (Nat.cast_nonneg n))).isHermitian
  filter_upwards [hM.eventually_posDef_of_isHermitian hlim hherm, eventually_ge_atTop 1]
    with n hn h1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  simpa [smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul] using hn.smul hnpos

/-- General inverse-matrix Slutsky theorem for `C_n V_n = U_n` with positive semidefinite score
covariance `S_U` and positive definite limit `M⋆` (valid for all `σ ≥ 0`). -/
theorem tendstoInDistribution_of_ae_eventually_mulVec_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {M_star S_U : Matrix ι ι ℝ} (hM : M_star.PosDef) (hSU : S_U.PosSemidef)
    {V U : ℕ → Ω → EuclideanSpace ℝ ι} {C : ℕ → Ω → Matrix ι ι ℝ}
    (hV : ∀ n, AEMeasurable (V n) P) (hC : ∀ n, AEMeasurable (C n) P)
    (hC_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ C n ω) atTop (𝓝 M_star))
    (heq : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (C n ω).toEuclideanLin (V n ω) = U n ω)
    (hU_clt : TendstoInDistribution U atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun _ ↦ P) (multivariateGaussian 0 S_U)) :
    TendstoInDistribution V atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun _ ↦ P) (multivariateGaussian 0 (M_star⁻¹ * S_U * M_star⁻¹ᵀ)) := by
  have hAU := tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    hSU hU_clt HasLaw.id (fun n ↦ TauCeti.measurable_matrix_inv.comp_aemeasurable (hC n))
    (hC_lim.mono fun _ hω ↦ hM.tendsto_inv hω) HasLaw.id
  refine hAU.congr_ae_eventually_eq hV ?_
  filter_upwards [hC_lim, heq] with ω hω hω_eq
  filter_upwards [hM.eventually_isUnit hω, hω_eq] with n hn_unit hn_eq
  rw [← hn_eq]; ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hn_unit)]

private def oneShotSW_score {κ γ : Type*} [DecidableEq κ] (w : Bool)
    (z : κ × Bool × (γ → ℝ) × ℝ) : EuclideanSpace ℝ (κ × Option γ) :=
  WithLp.toLp 2 fun p ↦ z.2.2.2 * if z.1 = p.1 ∧ z.2.1 = w then augmentVec z.2.2.1 p.2 else 0

end Helpers

/-! ### 2. Multi-Study Sampling Model and Derived Moment Identities -/

/-- Genuine i.i.d. multi-study RCT sampling model on `(Ω, P)` with study membership `H_n ∈ κ`,
binary treatment `W_n ∈ Bool`, square-integrable covariates `X_n ∈ ℝ^γ`, and independent zero-mean
noise `ε_n` of variance `σ^2`. Covers homogeneous RCTs, covariate shift, and Model (2). -/
structure MultiStudySample (Ω κ γ : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [Fintype κ] [DecidableEq κ] [Nonempty κ] [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] [Fintype γ] [DecidableEq γ] where
  /-- Sequence of i.i.d. multi-study observations `(H_n, W_n, X_n, ε_n)`. -/
  obs : ℕ → Ω → κ × Bool × (γ → ℝ) × ℝ
  meas_obs : ∀ n, Measurable (obs n)
  indep_obs : iIndepFun obs P
  ident_obs : ∀ n, IdentDistrib (obs n) (obs 0) P P
  indep_eps : IndepFun (fun ω ↦ (obs 0 ω).2.2.2)
    (fun ω ↦ ((obs 0 ω).1, (obs 0 ω).2.1, (obs 0 ω).2.2.1)) P
  memLp_eps : MemLp (fun ω ↦ (obs 0 ω).2.2.2) 2 P
  memLp_X : ∀ j : γ, MemLp (fun ω ↦ (obs 0 ω).2.2.1 j) 2 P
  /-- Outcome noise standard deviation $\sigma \ge 0$. -/
  σ : ℝ
  hσ_nonneg : 0 ≤ σ
  mean_eps : ∫ ω, (obs 0 ω).2.2.2 ∂P = 0
  sq_eps : ∫ ω, ((obs 0 ω).2.2.2) ^ 2 ∂P = σ ^ 2
  /-- Study sampling probabilities $\rho_k > 0$ summing to $1$. -/
  ρ : κ → ℝ
  hρ_pos : ∀ k, 0 < ρ k
  hρ_sum : ∑ k : κ, ρ k = 1
  /-- Study-specific treatment assignment probabilities $p_k \in (0, 1)$. -/
  p : κ → ℝ
  hp_pos : ∀ k, 0 < p k
  hp_lt_one : ∀ k, p k < 1
  /-- Study-specific covariate means $\mu_k$. -/
  μ : κ → γ → ℝ
  /-- Study-specific positive-definite covariate covariance matrices $S_k$. -/
  S : κ → Matrix γ γ ℝ
  hS_posDef : ∀ k, (S k).PosDef
  integral_ind_arm_augment_mul : ∀ k w a b,
    ∫ ω, (if (obs 0 ω).1 = k ∧ (obs 0 ω).2.1 = w
      then augmentVec (obs 0 ω).2.2.1 a * augmentVec (obs 0 ω).2.2.1 b else 0) ∂P =
      (ρ k * armProb (p k) w) * augmentedSecondMomentMatrix (μ k) (S k) a b

namespace MultiStudySample

variable {Ω κ γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
  [Fintype γ] [DecidableEq γ]

/-- Study membership $H_n$. -/
abbrev H (ms : MultiStudySample Ω κ γ P) (n : ℕ) (ω : Ω) : κ := (ms.obs n ω).1
/-- Treatment assignment $W_n$. -/
abbrev W (ms : MultiStudySample Ω κ γ P) (n : ℕ) (ω : Ω) : Bool := (ms.obs n ω).2.1
/-- Covariate vector $X_n$. -/
abbrev X (ms : MultiStudySample Ω κ γ P) (n : ℕ) (ω : Ω) : γ → ℝ := (ms.obs n ω).2.2.1
/-- Outcome noise $\varepsilon_n$. -/
abbrev ε (ms : MultiStudySample Ω κ γ P) (n : ℕ) (ω : Ω) : ℝ := (ms.obs n ω).2.2.2
private abbrev base (ms : MultiStudySample Ω κ γ P) (n : ℕ) (ω : Ω) : κ × Bool × (γ → ℝ) :=
  (ms.H n ω, ms.W n ω, ms.X n ω)
/-- Prefix of study memberships on `Fin n`. -/
abbrev Hn (ms : MultiStudySample Ω κ γ P) (n : ℕ) (ω : Ω) : Fin n → κ := fun i ↦ ms.H i.1 ω
/-- Prefix of treatment assignments on `Fin n`. -/
abbrev Wn (ms : MultiStudySample Ω κ γ P) (n : ℕ) (ω : Ω) : Fin n → Bool := fun i ↦ ms.W i.1 ω
/-- Prefix of covariates on `Fin n`. -/
abbrev Xn (ms : MultiStudySample Ω κ γ P) (n : ℕ) (ω : Ω) : Fin n → γ → ℝ := fun i ↦ ms.X i.1 ω
/-- Prefix of noise terms on `Fin n`. -/
abbrev εn (ms : MultiStudySample Ω κ γ P) (n : ℕ) (ω : Ω) : Fin n → ℝ := fun i ↦ ms.ε i.1 ω

/-- Realized outcomes under Model (1): $Y_i = c^{(W_i)} + X_i \cdot \beta^{(W_i)} + \varepsilon_i$.
-/
def model1Y (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (β : Bool → γ → ℝ)
    (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ c (ms.W i.1 ω) + ms.X i.1 ω ⬝ᵥ β (ms.W i.1 ω) + ms.ε i.1 ω

/-- Realized outcomes under Model (2):
$Y_i = c^{(W_i)} + h_{H_i} + X_i \cdot \beta^{(W_i)} + \varepsilon_i$. -/
def model2Y (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (h : κ → ℝ) (β : Bool → γ → ℝ)
    (n : ℕ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ c (ms.W i.1 ω) + h (ms.H i.1 ω) + ms.X i.1 ω ⬝ᵥ β (ms.W i.1 ω) + ms.ε i.1 ω

lemma model1Y_eq_model2Y_zero (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (β : Bool → γ → ℝ)
    (n : ℕ) (ω : Ω) : ms.model1Y c β n ω = ms.model2Y c 0 β n ω := by ext i; simp [model1Y, model2Y]

lemma armProb_p_pos (ms : MultiStudySample Ω κ γ P) (k : κ) (w : Bool) :
    0 < armProb (ms.p k) w := by
  cases w with | true => exact ms.hp_pos k | false => exact sub_pos.mpr (ms.hp_lt_one k)

lemma armProb_pooled_pos (ms : MultiStudySample Ω κ γ P) (w : Bool) :
    0 < armProb (pooledTreatProb ms.ρ ms.p) w := by
  cases w with
  | true => exact pooledTreatProb_pos ms.hρ_pos ms.hp_pos
  | false => exact sub_pos.mpr (pooledTreatProb_lt_one ms.hρ_pos ms.hρ_sum ms.hp_lt_one)

lemma localArmWeight_pos (ms : MultiStudySample Ω κ γ P) (k : κ) (w : Bool) :
    0 < ms.ρ k * armProb (ms.p k) w := mul_pos (ms.hρ_pos k) (ms.armProb_p_pos k w)

lemma memLp_augmentVec (ms : MultiStudySample Ω κ γ P) (a : Option γ) :
    MemLp (fun ω ↦ augmentVec (ms.X 0 ω) a) 2 P := by
  cases a with | none => exact memLp_const (1 : ℝ) | some j => exact ms.memLp_X j

lemma integrable_augmentVec_mul (ms : MultiStudySample Ω κ γ P) (a b : Option γ) :
    Integrable (fun ω ↦ augmentVec (ms.X 0 ω) a * augmentVec (ms.X 0 ω) b) P :=
  (ms.memLp_augmentVec a).integrable_mul (ms.memLp_augmentVec b)

private lemma meas_base (ms : MultiStudySample Ω κ γ P) (n : ℕ) : Measurable (ms.base n) :=
  meas_obsBase.comp (ms.meas_obs n)
private lemma meas_hw (ms : MultiStudySample Ω κ γ P) (n : ℕ) (k : κ) (w : Bool) :
    MeasurableSet {ω | ms.H n ω = k ∧ ms.W n ω = w} := ms.meas_base n (meas_base_hw k w)
private lemma meas_h (ms : MultiStudySample Ω κ γ P) (n : ℕ) (k : κ) :
    MeasurableSet {ω | ms.H n ω = k} := ms.meas_base n (meas_base_h k)
private lemma meas_w (ms : MultiStudySample Ω κ γ P) (n : ℕ) (w : Bool) :
    MeasurableSet {ω | ms.W n ω = w} := ms.meas_base n (meas_base_w w)
private lemma memLp_eps_mul_indep (ms : MultiStudySample Ω κ γ P) {φ : κ × Bool × (γ → ℝ) → ℝ}
    (hφm : Measurable φ) (hφLp : MemLp (fun ω ↦ φ (ms.base 0 ω)) 2 P) :
    MemLp (fun ω ↦ ms.ε 0 ω * φ (ms.base 0 ω)) 2 P := by
  have hind := ms.indep_eps.comp (measurable_id.pow_const 2) ((measurable_id.pow_const 2).comp hφm)
  have hm : AEStronglyMeasurable (fun ω ↦ ms.ε 0 ω * φ (ms.base 0 ω)) P :=
    ms.memLp_eps.aestronglyMeasurable.mul hφLp.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm, show (fun ω ↦ (ms.ε 0 ω * φ (ms.base 0 ω)) ^ 2) =
    (fun ω ↦ (ms.ε 0 ω) ^ 2) * (fun ω ↦ (φ (ms.base 0 ω)) ^ 2) by ext ω; simp [mul_pow]]
  exact hind.integrable_mul ms.memLp_eps.integrable_sq hφLp.integrable_sq
private lemma integral_eps_mul_indep_eq_zero (ms : MultiStudySample Ω κ γ P)
    {φ : κ × Bool × (γ → ℝ) → ℝ} (hφm : Measurable φ) :
    ∫ ω, ms.ε 0 ω * φ (ms.base 0 ω) ∂P = 0 := by
  have h := (ms.indep_eps.comp measurable_id hφm).integral_fun_mul_eq_mul_integral
    ms.memLp_eps.aestronglyMeasurable (hφm.comp (ms.meas_base 0)).aestronglyMeasurable
  simp only [Function.comp_apply, id_eq] at h; rw [h, ms.mean_eps, zero_mul]
private lemma integral_eps_sq_mul_indep (ms : MultiStudySample Ω κ γ P)
    {φ : κ × Bool × (γ → ℝ) → ℝ} (hφm : Measurable φ) :
    ∫ ω, (ms.ε 0 ω) ^ 2 * φ (ms.base 0 ω) ∂P = ms.σ ^ 2 * ∫ ω, φ (ms.base 0 ω) ∂P := by
  have h := (ms.indep_eps.comp (measurable_id.pow_const 2) hφm).integral_fun_mul_eq_mul_integral
    ((measurable_id.pow_const 2).comp (ms.meas_obs 0).snd.snd.snd).aestronglyMeasurable
    (hφm.comp (ms.meas_base 0)).aestronglyMeasurable
  simp only [Function.comp_apply, id_eq] at h; rw [h, ms.sq_eps]

lemma integral_ind_arm (ms : MultiStudySample Ω κ γ P) (k : κ) (w : Bool) :
    ∫ ω, (if ms.H 0 ω = k ∧ ms.W 0 ω = w then (1 : ℝ) else 0) ∂P = ms.ρ k * armProb (ms.p k) w :=
  by simpa only [augmentVec_none, mul_one, augmentedSecondMomentMatrix_none_none] using
    ms.integral_ind_arm_augment_mul k w none none

lemma integral_ind_arm_augment (ms : MultiStudySample Ω κ γ P) (k : κ) (w : Bool) (a : Option γ) :
    ∫ ω, (if ms.H 0 ω = k ∧ ms.W 0 ω = w then augmentVec (ms.X 0 ω) a else 0) ∂P =
      (ms.ρ k * armProb (ms.p k) w) * augmentVec (ms.μ k) a := by
  cases a with
  | none => simpa only [augmentVec_none, mul_one] using ms.integral_ind_arm k w
  | some j => simpa only [augmentVec_none, one_mul, augmentVec_some,
      augmentedSecondMomentMatrix_none_some] using ms.integral_ind_arm_augment_mul k w none (some j)

lemma integral_ind_study_augment_mul (ms : MultiStudySample Ω κ γ P) (k : κ) (a b : Option γ) :
    ∫ ω, (if ms.H 0 ω = k then augmentVec (ms.X 0 ω) a * augmentVec (ms.X 0 ω) b else 0) ∂P =
      ms.ρ k * augmentedSecondMomentMatrix (ms.μ k) (ms.S k) a b := by
  rw [show (fun ω ↦ if ms.H 0 ω = k then augmentVec (ms.X 0 ω) a * augmentVec (ms.X 0 ω) b else 0) =
    fun ω ↦ ∑ w : Bool, if ms.H 0 ω = k ∧ ms.W 0 ω = w then
      augmentVec (ms.X 0 ω) a * augmentVec (ms.X 0 ω) b else 0 from funext fun ω ↦ by
        rw [Fintype.sum_bool]; cases ms.W 0 ω <;> by_cases hk : ms.H 0 ω = k <;> simp [hk]]
  rw [integral_finsetSum _ fun w _ ↦ integrable_ite_pred (ms.meas_hw 0 k w)
    (ms.integrable_augmentVec_mul a b)]
  simp_rw [ms.integral_ind_arm_augment_mul, Fintype.sum_bool, armProb_true, armProb_false]; ring

lemma integral_ind_study (ms : MultiStudySample Ω κ γ P) (k : κ) :
    ∫ ω, (if ms.H 0 ω = k then (1 : ℝ) else 0) ∂P = ms.ρ k := by
  simpa only [augmentVec_none, mul_one, augmentedSecondMomentMatrix_none_none] using
    ms.integral_ind_study_augment_mul k none none

lemma integral_ind_study_augment (ms : MultiStudySample Ω κ γ P) (k : κ) (a : Option γ) :
    ∫ ω, (if ms.H 0 ω = k then augmentVec (ms.X 0 ω) a else 0) ∂P =
      ms.ρ k * augmentVec (ms.μ k) a := by
  cases a with
  | none => simpa only [augmentVec_none, mul_one] using ms.integral_ind_study k
  | some j => simpa only [augmentVec_none, one_mul, augmentVec_some,
      augmentedSecondMomentMatrix_none_some] using ms.integral_ind_study_augment_mul k none (some j)

lemma integral_ind_pooledArm (ms : MultiStudySample Ω κ γ P) (w : Bool) :
    ∫ ω, (if ms.W 0 ω = w then (1 : ℝ) else 0) ∂P = armProb (pooledTreatProb ms.ρ ms.p) w := by
  rw [show (fun ω ↦ if ms.W 0 ω = w then (1 : ℝ) else 0) =
    fun ω ↦ ∑ k : κ, if ms.H 0 ω = k ∧ ms.W 0 ω = w then (1 : ℝ) else 0 from funext fun ω ↦ by
      by_cases hw : ms.W 0 ω = w <;> simp [hw],
    integral_finsetSum _ fun k _ ↦ integrable_ite_pred (ms.meas_hw 0 k w) (integrable_const 1),
    armProb_pooledTreatProb ms.hρ_sum w]
  exact Finset.sum_congr rfl fun k _ ↦ ms.integral_ind_arm k w

lemma integral_ind_pooledArm_augment_mul (ms : MultiStudySample Ω κ γ P) (w : Bool)
    (a b : Option γ) :
    ∫ ω, (if ms.W 0 ω = w then augmentVec (ms.X 0 ω) a * augmentVec (ms.X 0 ω) b else 0) ∂P =
      armProb (pooledTreatProb ms.ρ ms.p) w * pooledArmSecondMoment ms.ρ ms.p ms.μ ms.S w a b := by
  rw [show (fun ω ↦ if ms.W 0 ω = w then augmentVec (ms.X 0 ω) a * augmentVec (ms.X 0 ω) b else 0) =
    fun ω ↦ ∑ k : κ, if ms.H 0 ω = k ∧ ms.W 0 ω = w then
      augmentVec (ms.X 0 ω) a * augmentVec (ms.X 0 ω) b else 0 from funext fun ω ↦ by
        by_cases hw : ms.W 0 ω = w <;> simp [hw],
    integral_finsetSum _ fun k _ ↦ integrable_ite_pred (ms.meas_hw 0 k w)
      (ms.integrable_augmentVec_mul a b)]
  simp only [ms.integral_ind_arm_augment_mul, pooledArmSecondMoment, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [armStudyWeight_def]; field_simp [(ms.armProb_pooled_pos w).ne']

lemma integral_augment_mul (ms : MultiStudySample Ω κ γ P) (a b : Option γ) :
    ∫ ω, augmentVec (ms.X 0 ω) a * augmentVec (ms.X 0 ω) b ∂P =
      augmentedSecondMomentMatrix (mixtureMean ms.ρ ms.μ) (mixtureCov ms.ρ ms.μ ms.S) a b := by
  rw [show (fun ω ↦ augmentVec (ms.X 0 ω) a * augmentVec (ms.X 0 ω) b) =
    fun ω ↦ ∑ k : κ, if ms.H 0 ω = k then augmentVec (ms.X 0 ω) a * augmentVec (ms.X 0 ω) b
      else 0 from funext fun ω ↦ by rw [Finset.sum_ite_eq]; simp,
    integral_finsetSum _ fun k _ ↦ integrable_ite_pred (ms.meas_h 0 k)
      (ms.integrable_augmentVec_mul a b)]
  simp_rw [ms.integral_ind_study_augment_mul]
  simpa [Matrix.sum_apply] using
    congr_fun (congr_fun (sum_augmentedSecondMomentMatrix_eq ms.hρ_sum ms.μ ms.S) a) b

lemma integral_augment (ms : MultiStudySample Ω κ γ P) (a : Option γ) :
    ∫ ω, augmentVec (ms.X 0 ω) a ∂P = augmentVec (mixtureMean ms.ρ ms.μ) a := by
  cases a with
  | none => simp
  | some j => simpa only [augmentVec_none, one_mul, augmentVec_some,
      augmentedSecondMomentMatrix_none_some] using ms.integral_augment_mul none (some j)

lemma integral_ind_oneHot_mul (ms : MultiStudySample Ω κ γ P) {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀) (w : Bool) (a b : κ ⊕ γ) :
    ∫ ω, (if ms.W 0 ω = w then oneHotStudyVec (ms.H 0 ω) (ms.X 0 ω) a *
        oneHotStudyVec (ms.H 0 ω) (ms.X 0 ω) b else 0) ∂P =
      armProb (pooledTreatProb ms.ρ ms.p) w *
        studyOneHotSecondMoment (armStudyWeight ms.ρ ms.p w) μ₀ S₀ a b := by
  have hpw := (ms.armProb_pooled_pos w).ne'
  have hcross (k : κ) (j : γ) :
      ∫ ω, (if ms.W 0 ω = w then oneHotStudyVec (ms.H 0 ω) (ms.X 0 ω) (Sum.inl k) *
          oneHotStudyVec (ms.H 0 ω) (ms.X 0 ω) (Sum.inr j) else 0) ∂P =
        armProb (pooledTreatProb ms.ρ ms.p) w * (armStudyWeight ms.ρ ms.p w k * μ₀ j) := by
    rw [show (fun ω ↦ if ms.W 0 ω = w then oneHotStudyVec (ms.H 0 ω) (ms.X 0 ω) (Sum.inl k) *
        oneHotStudyVec (ms.H 0 ω) (ms.X 0 ω) (Sum.inr j) else 0) =
      fun ω ↦ if ms.H 0 ω = k ∧ ms.W 0 ω = w then augmentVec (ms.X 0 ω) (some j) else 0 from
      funext fun ω ↦ by by_cases hk : ms.H 0 ω = k <;> by_cases hw : ms.W 0 ω = w <;>
        simp [oneHotStudyVec_inl, oneHotStudyVec_inr, hk, hw],
      ms.integral_ind_arm_augment, hμ k, augmentVec_some, armStudyWeight_def]; field_simp [hpw]
  cases a with
  | inl k => cases b with
    | inl l =>
      by_cases hkl : k = l
      · subst hkl
        rw [show (fun ω ↦ if ms.W 0 ω = w then oneHotStudyVec (ms.H 0 ω) (ms.X 0 ω) (Sum.inl k) *
            oneHotStudyVec (ms.H 0 ω) (ms.X 0 ω) (Sum.inl k) else 0) =
          fun ω ↦ if ms.H 0 ω = k ∧ ms.W 0 ω = w then (1 : ℝ) else 0 from funext fun ω ↦ by
            by_cases hk : ms.H 0 ω = k <;> by_cases hw : ms.W 0 ω = w <;>
              simp [oneHotStudyVec_inl, hk, hw], ms.integral_ind_arm]
        simp [studyOneHotSecondMoment_def, armStudyWeight_def, mul_div_cancel₀ _ hpw]
      · simp [show ∀ ω, (if ms.W 0 ω = w then oneHotStudyVec (ms.H 0 ω) (ms.X 0 ω) (Sum.inl k) *
          oneHotStudyVec (ms.H 0 ω) (ms.X 0 ω) (Sum.inl l) else 0) = 0 from fun ω ↦ by
            by_cases hk : ms.H 0 ω = k <;> simp [oneHotStudyVec_inl, hk, hkl],
          studyOneHotSecondMoment_def, hkl]
    | inr j => simpa [studyOneHotSecondMoment_def] using hcross k j
  | inr i => cases b with
    | inl k => simp_rw [mul_comm (oneHotStudyVec _ _ (Sum.inr i))]; exact hcross k i
    | inr j =>
      simpa [oneHotStudyVec_inr, pooledArmSecondMoment_const ms.hρ_pos ms.hρ_sum ms.hp_pos
        ms.hp_lt_one hμ hS w, studyOneHotSecondMoment_def] using
        ms.integral_ind_pooledArm_augment_mul w (some i) (some j)

/-! ### 3. Strong Laws of Large Numbers and Eventual Almost-Sure Full Rank -/

/-- Generic strong law of large numbers for measurable `L¹` functions of the i.i.d. observations. -/
theorem strong_law_ae_comp (ms : MultiStudySample Ω κ γ P) {φ : κ × Bool × (γ → ℝ) × ℝ → ℝ}
    (hφ : Measurable φ) (hint : Integrable (fun ω ↦ φ (ms.obs 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ (ms.obs i.1 ω))
      atTop (𝓝 (∫ ω, φ (ms.obs 0 ω) ∂P)) := by
  filter_upwards [ProbabilityTheory.strong_law_ae (fun n ω ↦ φ (ms.obs n ω)) hint
    (fun _ _ hij ↦ (ms.indep_obs.indepFun hij).comp hφ hφ)
    (fun n ↦ (ms.ident_obs n).comp hφ)] with ω hω
  exact hω.congr fun n ↦ by
    simp only [smul_eq_mul]; rw [Fin.sum_univ_eq_sum_range (fun i ↦ φ (ms.obs i ω))]

private lemma strong_law_card_sub (ms : MultiStudySample Ω κ γ P)
    {p : κ × Bool × (γ → ℝ) → Prop} [DecidablePred p] (hp : MeasurableSet {t | p t}) {c : ℝ}
    (hc : ∫ ω, (if p (ms.base 0 ω) then (1 : ℝ) else 0) ∂P = c) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * (Fintype.card {i : Fin n // p (ms.base i.1 ω)} : ℝ))
      atTop (𝓝 c) := by
  have hφ : Measurable fun z : κ × Bool × (γ → ℝ) × ℝ ↦
      if p (z.1, z.2.1, z.2.2.1) then (1 : ℝ) else 0 :=
    Measurable.ite (meas_obsBase hp) measurable_const measurable_const
  filter_upwards [ms.strong_law_ae_comp hφ
    (integrable_ite_pred (ms.meas_base 0 hp) (integrable_const 1))] with ω hω
  rw [hc] at hω; exact hω.congr fun n ↦ by simp [card_subtype_fin]

/-- Strong law for local study-arm sample proportions $n_k^{(w)} / n \to \rho_k p_k^{(w)}$ a.s. -/
theorem tendsto_localArmProp_ae (ms : MultiStudySample Ω κ γ P) (k : κ) (w : Bool) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      (Fintype.card {i : Fin n // ms.Hn n ω i = k ∧ ms.Wn n ω i = w} : ℝ))
      atTop (𝓝 (ms.ρ k * armProb (ms.p k) w)) :=
  ms.strong_law_card_sub (p := fun t ↦ t.1 = k ∧ t.2.1 = w) (meas_base_hw k w)
    (ms.integral_ind_arm k w)

/-- Strong law for study sample proportions $n_k / n \to \rho_k$ a.s. -/
theorem tendsto_studyProp_ae (ms : MultiStudySample Ω κ γ P) (k : κ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ))
      atTop (𝓝 (ms.ρ k)) :=
  ms.strong_law_card_sub (p := fun t ↦ t.1 = k) (meas_base_h k) (ms.integral_ind_study k)

/-- Strong law for pooled arm proportions $n^{(w)} / n \to p^{(w)}$ a.s. -/
theorem tendsto_pooledArmProp_ae (ms : MultiStudySample Ω κ γ P) (w : Bool) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (Fintype.card {i : Fin n // ms.Wn n ω i = w} : ℝ))
      atTop (𝓝 (armProb (pooledTreatProb ms.ρ ms.p) w)) :=
  ms.strong_law_card_sub (p := fun t ↦ t.2.1 = w) (meas_base_w w) (ms.integral_ind_pooledArm w)

/-- Strong law for within-arm study share $n_k^{(w)} / n^{(w)} \to \rho_k^{(w)}$ a.s. -/
theorem tendsto_localArmRatio_ae (ms : MultiStudySample Ω κ γ P) (k : κ) (w : Bool) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (Fintype.card {i : Fin n // ms.Hn n ω i = k ∧ ms.Wn n ω i = w} : ℝ) /
        (Fintype.card {i : Fin n // ms.Wn n ω i = w} : ℝ))
      atTop (𝓝 (armStudyWeight ms.ρ ms.p w k)) := by
  filter_upwards [ms.tendsto_localArmProp_ae k w, ms.tendsto_pooledArmProp_ae w] with ω h1 h2
  refine (h1.div h2 (ms.armProb_pooled_pos w).ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply]; field_simp [hn0]

/-- Strong law for the pooled augmented covariate sample mean $\overline{X'_n} \to (1, \bar\mu)$.
-/
theorem tendsto_sampleMean_ae (ms : MultiStudySample Ω κ γ P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ vecMean (fun i : Fin n ↦ augmentVec (ms.Xn n ω i)))
      atTop (𝓝 (augmentVec (mixtureMean ms.ρ ms.μ))) := by
  have hc (a : Option γ) : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ vecMean (fun i : Fin n ↦ augmentVec (ms.Xn n ω i)) a)
      atTop (𝓝 (augmentVec (mixtureMean ms.ρ ms.μ) a)) :=
    (ms.strong_law_ae_comp ((meas_base_augment a).comp meas_obsBase)
      ((ms.memLp_augmentVec a).integrable one_le_two)).mono fun ω hω ↦
        (ms.integral_augment a ▸ hω).congr fun n ↦ by simp [vecMean_apply]
  exact (ae_all_iff.mpr hc).mono fun _ hω ↦ tendsto_pi_nhds.mpr hω

/-- Strong law for the local study-$k$ augmented covariate sample mean
$\overline{X'_{k,n}} \to (1, \mu_k)$ a.s. -/
theorem tendsto_localSampleMean_ae (ms : MultiStudySample Ω κ γ P) (k : κ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ vecMean (fun i : {i : Fin n // ms.Hn n ω i = k} ↦ augmentVec (ms.Xn n ω i.1)))
      atTop (𝓝 (augmentVec (ms.μ k))) := by
  have hc (a : Option γ) : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ vecMean (fun i : {i : Fin n // ms.Hn n ω i = k} ↦ augmentVec (ms.Xn n ω i.1)) a)
      atTop (𝓝 (augmentVec (ms.μ k) a)) := by
    have hφ : Measurable fun z : κ × Bool × (γ → ℝ) × ℝ ↦
        if z.1 = k then augmentVec z.2.2.1 a else 0 :=
      Measurable.ite (meas_obsBase (meas_base_h k))
        ((meas_base_augment a).comp meas_obsBase) measurable_const
    filter_upwards [ms.strong_law_ae_comp hφ (integrable_ite_pred (ms.meas_h 0 k)
      ((ms.memLp_augmentVec a).integrable one_le_two)), ms.tendsto_studyProp_ae k] with ω hnum hden
    have hdiv := (ms.integral_ind_study_augment k a ▸ hnum).div hden (ms.hρ_pos k).ne'
    rw [mul_div_cancel_left₀ _ (ms.hρ_pos k).ne'] at hdiv
    refine hdiv.congr' ?_; filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Pi.div_apply]; rw [vecMean_apply, sum_subtype_fin (fun i : Fin n ↦ ms.H i.1 ω = k)
      (fun i ↦ augmentVec (ms.X i.1 ω) a)]; field_simp [hn0]
  exact (ae_all_iff.mpr hc).mono fun _ hω ↦ tendsto_pi_nhds.mpr hω

private lemma strong_law_gram_sub {α : Type*} [Finite α] (ms : MultiStudySample Ω κ γ P)
    {p : κ × Bool × (γ → ℝ) → Prop} [DecidablePred p] (hp : MeasurableSet {t | p t})
    {row : κ × Bool × (γ → ℝ) → α → ℝ} (hrow : ∀ a, Measurable (row · a))
    (hLp : ∀ a, MemLp (fun ω ↦ row (ms.base 0 ω) a) 2 P) {M : Matrix α α ℝ}
    (hint : ∀ a b, ∫ ω, (if p (ms.base 0 ω) then row (ms.base 0 ω) a * row (ms.base 0 ω) b
      else 0) ∂P = M a b) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ •
      gramMatrix (Matrix.of fun (i : {i : Fin n // p (ms.base i.1 ω)}) a ↦ row (ms.base i.1 ω) a))
      atTop (𝓝 M) := by
  have he (a b : α) : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ • gramMatrix
      (Matrix.of fun (i : {i : Fin n // p (ms.base i.1 ω)}) c ↦ row (ms.base i.1 ω) c)) a b)
      atTop (𝓝 (M a b)) := by
    have hφ : Measurable fun z : κ × Bool × (γ → ℝ) × ℝ ↦
        if p (z.1, z.2.1, z.2.2.1) then row (z.1, z.2.1, z.2.2.1) a * row (z.1, z.2.1, z.2.2.1) b
        else 0 :=
      Measurable.ite (meas_obsBase hp)
        (((hrow a).comp meas_obsBase).mul ((hrow b).comp meas_obsBase)) measurable_const
    filter_upwards [ms.strong_law_ae_comp hφ
      (integrable_ite_pred (ms.meas_base 0 hp) ((hLp a).integrable_mul (hLp b)))] with ω hω
    rw [hint a b] at hω; exact hω.congr fun n ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, gramMatrix_apply, Matrix.of_apply]
      congr 1; exact (sum_subtype_fin (fun i : Fin n ↦ p (ms.base i.1 ω))
        (fun i ↦ row (ms.base i.1 ω) a * row (ms.base i.1 ω) b)).symm
  exact (ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦ he a b).mono fun _ hω ↦
    tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ hω a b

/-- Strong law for normalized local arm Gram matrices (`appendix.tex:254-258`):
$n^{-1} {X'_k^{(w)}}^{\mathsf{T}} X'_k^{(w)} \to \rho_k p_k^{(w)} A(\mu_k, S_k)$ a.s. -/
theorem tendsto_localArmGram_ae (ms : MultiStudySample Ω κ γ P) (k : κ) (w : Bool) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ •
      gramMatrix (localArmDesign (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) k w))
      atTop (𝓝 ((ms.ρ k * armProb (ms.p k) w) •
        augmentedSecondMomentMatrix (ms.μ k) (ms.S k))) :=
  ms.strong_law_gram_sub (p := fun t ↦ t.1 = k ∧ t.2.1 = w) (meas_base_hw k w)
    (row := fun t ↦ augmentVec t.2.2) meas_base_augment ms.memLp_augmentVec
    (fun a b ↦ by simpa using ms.integral_ind_arm_augment_mul k w a b)

/-- Strong law for normalized pooled arm Gram matrices:
$n^{-1} {X'^{(w)}}^{\mathsf{T}} X'^{(w)} \to p^{(w)} A^{(w)}$ a.s. -/
theorem tendsto_pooledArmGram_ae (ms : MultiStudySample Ω κ γ P) (w : Bool) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • gramMatrix (pooledArmDesign (ms.Wn n ω) (ms.Xn n ω) w))
      atTop (𝓝 (armProb (pooledTreatProb ms.ρ ms.p) w •
        pooledArmSecondMoment ms.ρ ms.p ms.μ ms.S w)) :=
  ms.strong_law_gram_sub (p := fun t ↦ t.2.1 = w) (meas_base_w w)
    (row := fun t ↦ augmentVec t.2.2) meas_base_augment ms.memLp_augmentVec
    (fun a b ↦ by simpa using ms.integral_ind_pooledArm_augment_mul w a b)

private lemma memLp_oneHotStudyVec (ms : MultiStudySample Ω κ γ P) (s : κ ⊕ γ) :
    MemLp (fun ω ↦ oneHotStudyVec (ms.H 0 ω) (ms.X 0 ω) s) 2 P := by
  cases s with
  | inl k => exact memLp_ite_pred (ms.meas_h 0 k) (memLp_const 1)
  | inr j => exact ms.memLp_X j

/-- Strong law for normalized one-hot arm Gram matrices under $X \perp\!\!\!\perp H$
($\mu_k = \mu_0, S_k = S_0$). -/
theorem tendsto_oneHotArmGram_ae (ms : MultiStudySample Ω κ γ P) {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀) (w : Bool) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • gramMatrix (oneHotArmDesign (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) w))
      atTop (𝓝 (armProb (pooledTreatProb ms.ρ ms.p) w •
        studyOneHotSecondMoment (armStudyWeight ms.ρ ms.p w) μ₀ S₀)) :=
  ms.strong_law_gram_sub (p := fun t ↦ t.2.1 = w) (meas_base_w w)
    (row := fun t ↦ oneHotStudyVec t.1 t.2.2) meas_base_oneHot ms.memLp_oneHotStudyVec
    (fun a b ↦ by simpa using ms.integral_ind_oneHot_mul hμ hS w a b)

/-- Local Full Rank (Condition 1) holds eventually almost surely. -/
theorem eventually_isLocalFullRank_ae (ms : MultiStudySample Ω κ γ P) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, IsLocalFullRank (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) := by
  have hkw (k : κ) (w : Bool) := (ms.tendsto_localArmGram_ae k w).mono fun _ hω ↦
    eventually_gram_posDef_of_tendsto
      ((augmentedSecondMomentMatrix_posDef (ms.μ k) (ms.hS_posDef k)).smul
        (ms.localArmWeight_pos k w)) (fun _ ↦ gramMatrix_posSemidef _) hω
  exact (ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun w ↦ hkw k w).mono fun _ hω ↦
    (eventually_all.mpr fun k ↦ eventually_all.mpr fun w ↦ hω k w).mono fun _ hn ↦
      (isLocalFullRank_iff_posDef _ _ _).mpr hn

/-- Federated Full Rank (Condition 2) holds eventually almost surely. -/
theorem eventually_isFederatedFullRank_ae (ms : MultiStudySample Ω κ γ P) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, IsFederatedFullRank (ms.Wn n ω) (ms.Xn n ω) :=
  ms.eventually_isLocalFullRank_ae.mono fun _ hω ↦ hω.mono fun _ hn ↦ hn.isFederatedFullRank

/-- Under $X \perp\!\!\!\perp H$, `oneHotArmDesign` has full column rank eventually a.s. -/
theorem eventually_oneHotArmDesign_injective_ae (ms : MultiStudySample Ω κ γ P) {μ₀ : γ → ℝ}
    {S₀ : Matrix γ γ ℝ} (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ w : Bool,
      Function.Injective (oneHotArmDesign (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) w).mulVec := by
  have hS₀ : S₀.PosDef := hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)
  have hw (w : Bool) := (ms.tendsto_oneHotArmGram_ae hμ hS w).mono fun _ hω ↦
    (eventually_gram_posDef_of_tendsto
      ((studyOneHotSecondMoment_posDef
        (armStudyWeight_pos ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one w)
        (sum_armStudyWeight ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one w) μ₀ hS₀).smul
        (ms.armProb_pooled_pos w))
      (fun _ ↦ gramMatrix_posSemidef _) hω).mono fun _ ↦ (posDef_gramMatrix_iff_injective _).mp
  exact (ae_all_iff.mpr hw).mono fun _ hω ↦ eventually_all.mpr hω

/-! ### 4. Multivariate CLT Engine and Outcome-Model Parameter CLTs -/

/-- Generic centered i.i.d. multivariate CLT on `MultiStudySample` with `S_mat.PosSemidef`. -/
theorem tendstoInDistribution_inv_sqrt_sum_and_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ms : MultiStudySample Ω κ γ P) {φ : κ × Bool × (γ → ℝ) × ℝ → EuclideanSpace ℝ ι}
    {S_mat : Matrix ι ι ℝ} (hφ : Measurable φ)
    (hLp : ∀ a : ι, MemLp (fun ω ↦ φ (ms.obs 0 ω) a) 2 P)
    (hmean : ∀ a : ι, ∫ ω, φ (ms.obs 0 ω) a ∂P = 0)
    (hcov : ∀ a b : ι, ∫ ω, φ (ms.obs 0 ω) a * φ (ms.obs 0 ω) b ∂P = S_mat a b) :
    TendstoInDistribution (fun n : ℕ ↦ fun ω ↦ (Real.sqrt n)⁻¹ • ∑ i : Fin n, φ (ms.obs i.1 ω))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun _ ↦ P) (multivariateGaussian 0 S_mat) ∧ S_mat.PosSemidef := by
  let Z : ℕ → Ω → EuclideanSpace ℝ ι := fun n ω ↦ φ (ms.obs n ω)
  have hZ_Lp : MemLp (Z 0) 2 P := by
    change MemLp (φ ∘ ms.obs 0) 2 P
    rw [memLp_two_iff_integrable_sq_norm (hφ.comp (ms.meas_obs 0)).aestronglyMeasurable]
    have hsq (ω : Ω) : ‖φ (ms.obs 0 ω)‖ ^ 2 = ∑ a : ι, (φ (ms.obs 0 ω) a) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs]
    simpa only [Function.comp_apply, hsq] using
      integrable_finsetSum _ fun a _ ↦ (hLp a).integrable_sq
  have hZ_mean : ∫ ω, Z 0 ω ∂P = 0 := by
    ext a; simpa [Z, hmean a] using
      ((EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_comm (hZ_Lp.integrable one_le_two)).symm
  have hZ_cov : TauCeti.covMatrix (P.map (Z 0)) = S_mat := by
    ext a b; rw [covMatrix_map_apply hZ_Lp a b, covariance_eq_sub (hLp a) (hLp b), hmean a,
      hmean b, mul_zero, sub_zero]; exact hcov a b
  have hlaw : HasLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map (Z 0))))
      (multivariateGaussian 0 S_mat) := by rw [hZ_cov]; exact HasLaw.id
  refine ⟨?_, hZ_cov ▸ posSemidef_covMatrix_map hZ_Lp⟩
  simpa only [Z, Function.comp_apply, hZ_mean, smul_zero, sub_zero, ← Fin.sum_univ_eq_sum_range]
    using tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      (ms.indep_obs.comp (fun _ ↦ φ) (fun _ ↦ hφ)) (fun n ↦ (ms.ident_obs n).comp hφ) hZ_Lp hlaw

/-- Local study-arm score vector `ε_n · 1_{H_n = k, W_n = w} · X'_n`. -/
def localArmScore (ms : MultiStudySample Ω κ γ P) (k : κ) (w : Bool) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Option γ) := WithLp.toLp 2 fun a ↦
  ms.ε n ω * if ms.H n ω = k ∧ ms.W n ω = w then augmentVec (ms.X n ω) a else 0
/-- Pooled arm score vector `ε_n · 1_{W_n = w} · X'_n`. -/
def armScore (ms : MultiStudySample Ω κ γ P) (w : Bool) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Option γ) :=
  WithLp.toLp 2 fun a ↦ ms.ε n ω * if ms.W n ω = w then augmentVec (ms.X n ω) a else 0
/-- One-hot study + covariate arm score vector `ε_n · 1_{W_n = w} · (H_n, X_n)`. -/
def oneHotArmScore (ms : MultiStudySample Ω κ γ P) (w : Bool) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (κ ⊕ γ) := WithLp.toLp 2 fun s ↦
  ms.ε n ω * if ms.W n ω = w then oneHotStudyVec (ms.H n ω) (ms.X n ω) s else 0

private lemma measurable_gram_sub {α : Type*} (ms : MultiStudySample Ω κ γ P)
    {p : κ × Bool × (γ → ℝ) → Prop} [DecidablePred p] (hp : MeasurableSet {t | p t})
    {row : κ × Bool × (γ → ℝ) → α → ℝ} (hrow : ∀ a, Measurable (row · a)) (n : ℕ) :
    Measurable fun ω ↦ gramMatrix
      (Matrix.of fun (i : {i : Fin n // p (ms.base i.1 ω)}) a ↦ row (ms.base i.1 ω) a) :=
  Matrix.measurable_iff.mpr fun a b ↦ by
    rw [show (fun ω ↦ gramMatrix (Matrix.of fun (i : {i : Fin n // p (ms.base i.1 ω)}) c ↦
        row (ms.base i.1 ω) c) a b) = fun ω ↦ ∑ i : Fin n, if p (ms.base i.1 ω) then
          row (ms.base i.1 ω) a * row (ms.base i.1 ω) b else 0 from funext fun ω ↦ by
      simpa only [gramMatrix_apply, Matrix.of_apply] using sum_subtype_fin
        (fun i : Fin n ↦ p (ms.base i.1 ω)) (fun i ↦ row (ms.base i.1 ω) a * row (ms.base i.1 ω) b)]
    exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite (ms.meas_base i.1 hp)
      (((hrow a).comp (ms.meas_base i.1)).mul ((hrow b).comp (ms.meas_base i.1))) measurable_const
private lemma measurable_ols_sub {α : Type*} [Fintype α] [DecidableEq α]
    (ms : MultiStudySample Ω κ γ P) {p : κ × Bool × (γ → ℝ) → Prop} [DecidablePred p]
    (hp : MeasurableSet {t | p t}) {row : κ × Bool × (γ → ℝ) → α → ℝ}
    (hrow : ∀ a, Measurable (row · a)) {n : ℕ} {Y : Ω → Fin n → ℝ} (hY : ∀ i, Measurable (Y · i)) :
    Measurable fun ω ↦ multipleOlsEstimate
      (Matrix.of fun (i : {i : Fin n // p (ms.base i.1 ω)}) a ↦ row (ms.base i.1 ω) a)
      (fun i ↦ Y ω i.1) :=
  measurable_inv_mulVec (ms.measurable_gram_sub hp hrow n) fun b ↦ by
    rw [show (fun ω ↦ ((Matrix.of fun (i : {i : Fin n // p (ms.base i.1 ω)}) c ↦
        row (ms.base i.1 ω) c)ᵀ *ᵥ fun i ↦ Y ω i.1) b) = fun ω ↦ ∑ i : Fin n,
          if p (ms.base i.1 ω) then row (ms.base i.1 ω) b * Y ω i else 0 from funext fun ω ↦ by
      simpa only [mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply] using
        sum_subtype_fin (fun i : Fin n ↦ p (ms.base i.1 ω)) (fun i ↦ row (ms.base i.1 ω) b * Y ω i)]
    exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite (ms.meas_base i.1 hp)
      (((hrow b).comp (ms.meas_base i.1)).mul (hY i)) measurable_const
private lemma measurable_card_sub (ms : MultiStudySample Ω κ γ P)
    {p : κ × Bool × (γ → ℝ) → Prop} [DecidablePred p] (hp : MeasurableSet {t | p t}) (n : ℕ) :
    Measurable fun ω ↦ (Fintype.card {i : Fin n // p (ms.base i.1 ω)} : ℝ) := by
  rw [show (fun ω ↦ (Fintype.card {i : Fin n // p (ms.base i.1 ω)} : ℝ)) =
    fun ω ↦ ∑ i : Fin n, if p (ms.base i.1 ω) then (1 : ℝ) else 0 from
      funext fun ω ↦ card_subtype_fin (fun i : Fin n ↦ p (ms.base i.1 ω))]
  exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (ms.meas_base i.1 hp) measurable_const measurable_const

lemma measurable_model2Y (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (h : κ → ℝ)
    (β : Bool → γ → ℝ) (n : ℕ) (i : Fin n) : Measurable fun ω ↦ ms.model2Y c h β n ω i :=
  ((((measurable_of_finite c).comp (ms.meas_obs i.1).snd.fst).add
    ((measurable_of_finite h).comp (ms.meas_obs i.1).fst)).add
    (Finset.measurable_sum _ fun j _ ↦ ((meas_base_augment (some j)).comp
      (ms.meas_base i.1)).mul ((measurable_of_finite (β · j)).comp
      (ms.meas_obs i.1).snd.fst))).add (ms.meas_obs i.1).snd.snd.snd
lemma measurable_localArmGram (ms : MultiStudySample Ω κ γ P) (k : κ) (w : Bool) (n : ℕ) :
    Measurable fun ω ↦ gramMatrix (localArmDesign (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) k w) :=
  ms.measurable_gram_sub (p := fun t ↦ t.1 = k ∧ t.2.1 = w) (meas_base_hw k w) meas_base_augment n
lemma measurable_localOlsTheta (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (h : κ → ℝ)
    (β : Bool → γ → ℝ) (k : κ) (w : Bool) (n : ℕ) :
    Measurable fun ω ↦
      localOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k w :=
  ms.measurable_ols_sub (p := fun t ↦ t.1 = k ∧ t.2.1 = w) (meas_base_hw k w) meas_base_augment
    (ms.measurable_model2Y c h β n)
lemma measurable_card_localArm (ms : MultiStudySample Ω κ γ P) (k : κ) (w : Bool) (n : ℕ) :
    Measurable fun ω ↦ (Fintype.card {i : Fin n // ms.Hn n ω i = k ∧ ms.Wn n ω i = w} : ℝ) :=
  ms.measurable_card_sub (p := fun t ↦ t.1 = k ∧ t.2.1 = w) (meas_base_hw k w) n
lemma measurable_card_pooledArm (ms : MultiStudySample Ω κ γ P) (w : Bool) (n : ℕ) :
    Measurable fun ω ↦ (Fintype.card {i : Fin n // ms.Wn n ω i = w} : ℝ) :=
  ms.measurable_card_sub (p := fun t ↦ t.2.1 = w) (meas_base_w w) n

private lemma memLp_localArmScore_coord (ms : MultiStudySample Ω κ γ P) (k : κ) (w : Bool)
    (a : Option γ) : MemLp (fun ω ↦ ms.localArmScore k w 0 ω a) 2 P :=
  ms.memLp_eps_mul_indep (Measurable.ite (meas_base_hw k w) (meas_base_augment a) measurable_const)
    (memLp_ite_pred (ms.meas_hw 0 k w) (ms.memLp_augmentVec a))
private lemma mean_localArmScore_coord (ms : MultiStudySample Ω κ γ P) (k : κ) (w : Bool)
    (a : Option γ) : ∫ ω, ms.localArmScore k w 0 ω a ∂P = 0 :=
  ms.integral_eps_mul_indep_eq_zero
    (Measurable.ite (meas_base_hw k w) (meas_base_augment a) measurable_const)
private lemma cov_localArmScore_coord (ms : MultiStudySample Ω κ γ P) (k l : κ) (w w' : Bool)
    (a b : Option γ) :
    ∫ ω, ms.localArmScore k w 0 ω a * ms.localArmScore l w' 0 ω b ∂P =
      if k = l ∧ w = w' then (ms.σ ^ 2 * (ms.ρ k * armProb (ms.p k) w)) *
        augmentedSecondMomentMatrix (ms.μ k) (ms.S k) a b else 0 := by
  by_cases hkw : k = l ∧ w = w'
  · rcases hkw with ⟨rfl, rfl⟩
    have hψm : Measurable fun t : κ × Bool × (γ → ℝ) ↦
        if t.1 = k ∧ t.2.1 = w then augmentVec t.2.2 a * augmentVec t.2.2 b else 0 :=
      Measurable.ite (meas_base_hw k w) ((meas_base_augment a).mul (meas_base_augment b))
        measurable_const
    rw [show (fun ω ↦ ms.localArmScore k w 0 ω a * ms.localArmScore k w 0 ω b) =
      fun ω ↦ (ms.ε 0 ω) ^ 2 * if ms.H 0 ω = k ∧ ms.W 0 ω = w then
        augmentVec (ms.X 0 ω) a * augmentVec (ms.X 0 ω) b else 0 from
      funext fun ω ↦ by dsimp [localArmScore]; split_ifs <;> ring]
    simp only [and_self, ↓reduceIte]
    rw [ms.integral_eps_sq_mul_indep hψm, ms.integral_ind_arm_augment_mul]; ring
  · have h0 (ω : Ω) : ms.localArmScore k w 0 ω a * ms.localArmScore l w' 0 ω b = 0 := by
      dsimp [localArmScore]; split_ifs with h1 h2
      · exact absurd ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩ hkw
      all_goals ring
    simp [h0, hkw]
private lemma memLp_oneHotArmScore_coord (ms : MultiStudySample Ω κ γ P) (w : Bool) (s : κ ⊕ γ) :
    MemLp (fun ω ↦ ms.oneHotArmScore w 0 ω s) 2 P :=
  ms.memLp_eps_mul_indep (Measurable.ite (meas_base_w w) (meas_base_oneHot s) measurable_const)
    (memLp_ite_pred (ms.meas_w 0 w) (ms.memLp_oneHotStudyVec s))
private lemma cov_oneHotArmScore_coord (ms : MultiStudySample Ω κ γ P) {μ₀ : γ → ℝ}
    {S₀ : Matrix γ γ ℝ} (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀)
    (w w' : Bool) (a b : κ ⊕ γ) :
    ∫ ω, ms.oneHotArmScore w 0 ω a * ms.oneHotArmScore w' 0 ω b ∂P =
      if w = w' then (ms.σ ^ 2 * armProb (pooledTreatProb ms.ρ ms.p) w) *
        studyOneHotSecondMoment (armStudyWeight ms.ρ ms.p w) μ₀ S₀ a b else 0 := by
  by_cases hww : w = w'
  · subst hww
    have hψm : Measurable fun t : κ × Bool × (γ → ℝ) ↦
        if t.2.1 = w then oneHotStudyVec t.1 t.2.2 a * oneHotStudyVec t.1 t.2.2 b else 0 :=
      Measurable.ite (meas_base_w w) ((meas_base_oneHot a).mul (meas_base_oneHot b))
        measurable_const
    rw [show (fun ω ↦ ms.oneHotArmScore w 0 ω a * ms.oneHotArmScore w 0 ω b) =
      fun ω ↦ (ms.ε 0 ω) ^ 2 * if ms.W 0 ω = w then
        oneHotStudyVec (ms.H 0 ω) (ms.X 0 ω) a * oneHotStudyVec (ms.H 0 ω) (ms.X 0 ω) b else 0 from
      funext fun ω ↦ by dsimp [oneHotArmScore]; split_ifs <;> ring]
    simp only [↓reduceIte]
    rw [ms.integral_eps_sq_mul_indep hψm, ms.integral_ind_oneHot_mul hμ hS w a b]; ring
  · have h0 (ω : Ω) : ms.oneHotArmScore w 0 ω a * ms.oneHotArmScore w' 0 ω b = 0 := by
      dsimp [oneHotArmScore]; split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hww
      all_goals ring
    simp [hww, h0]

private lemma sub_normalEq {α : Type*} [Fintype α] [DecidableEq α]
    (ms : MultiStudySample Ω κ γ P) {p : κ × Bool × (γ → ℝ) → Prop} [DecidablePred p]
    {row : κ × Bool × (γ → ℝ) → α → ℝ} {Y : (n : ℕ) → Ω → Fin n → ℝ} {θ : α → ℝ}
    (hY : ∀ n ω (i : Fin n), p (ms.base i.1 ω) → Y n ω i = row (ms.base i.1 ω) ⬝ᵥ θ + ms.ε i.1 ω)
    {n : ℕ} (h1 : 1 ≤ n) {ω : Ω}
    (hunit : IsUnit (gramMatrix
      (Matrix.of fun (i : {i : Fin n // p (ms.base i.1 ω)}) a ↦ row (ms.base i.1 ω) a)).det) :
    ((n : ℝ)⁻¹ • gramMatrix
        (Matrix.of fun (i : {i : Fin n // p (ms.base i.1 ω)}) a ↦ row (ms.base i.1 ω) a)) *ᵥ
      (Real.sqrt n • (multipleOlsEstimate
        (Matrix.of fun (i : {i : Fin n // p (ms.base i.1 ω)}) a ↦ row (ms.base i.1 ω) a)
        (fun i ↦ Y n ω i.1) - θ)) =
      (Real.sqrt n)⁻¹ • fun a ↦ ∑ i : Fin n,
        ms.ε i.1 ω * if p (ms.base i.1 ω) then row (ms.base i.1 ω) a else 0 := by
  let D := Matrix.of fun (i : {i : Fin n // p (ms.base i.1 ω)}) a ↦ row (ms.base i.1 ω) a
  have hy : (fun i : {i : Fin n // p (ms.base i.1 ω)} ↦ Y n ω i.1) =
      D *ᵥ θ + fun i ↦ ms.ε i.1.1 ω := by ext ⟨i, hi⟩; exact hY n ω i hi
  rw [hy, normalEq_ols_rescaled hunit h1]; ext a
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply]
  congr 1; rw [sum_subtype_fin (fun i : Fin n ↦ p (ms.base i.1 ω))
    (fun i ↦ row (ms.base i.1 ω) a * ms.ε i.1 ω)]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Exact rescaled normal equation for `localOlsTheta` under Model (2). -/
lemma localArm_normalEq (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (h : κ → ℝ)
    (β : Bool → γ → ℝ) (k : κ) (w : Bool) {n : ℕ} (h1 : 1 ≤ n) {ω : Ω}
    (hunit : IsUnit (gramMatrix (localArmDesign (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) k w)).det) :
    ((n : ℝ)⁻¹ • gramMatrix (localArmDesign (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) k w)) *ᵥ
      (Real.sqrt n • (localOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k w -
        paramVec (c w + h k) (β w))) =
      (Real.sqrt n)⁻¹ • fun a ↦ ∑ i : Fin n, ms.localArmScore k w i.1 ω a :=
  ms.sub_normalEq (p := fun t ↦ t.1 = k ∧ t.2.1 = w) (row := fun t ↦ augmentVec t.2.2)
    (Y := ms.model2Y c h β) (θ := paramVec (c w + h k) (β w))
    (fun _ _ _ ⟨hk, hw⟩ ↦ by
      dsimp only [base] at hk hw; simp [model2Y, dotProduct_augmentVec_paramVec, hk, hw]) h1 hunit

private lemma tendstoInDistribution_ols_sub {α : Type*} [Fintype α] [DecidableEq α]
    (ms : MultiStudySample Ω κ γ P) {p : κ × Bool × (γ → ℝ) → Prop} [DecidablePred p]
    (hp : MeasurableSet {t | p t}) {row : κ × Bool × (γ → ℝ) → α → ℝ}
    (hrow : ∀ a, Measurable (row · a)) (hLp : ∀ a, MemLp (fun ω ↦ row (ms.base 0 ω) a) 2 P)
    {w₀ : ℝ} (hw₀ : 0 < w₀) {A₀ : Matrix α α ℝ} (hA₀ : A₀.PosDef)
    (hint : ∀ a b, ∫ ω, (if p (ms.base 0 ω) then row (ms.base 0 ω) a * row (ms.base 0 ω) b
      else 0) ∂P = w₀ * A₀ a b)
    {Y : (n : ℕ) → Ω → Fin n → ℝ} (hYm : ∀ n i, Measurable (Y n · i)) {θ : α → ℝ}
    (hY : ∀ n ω (i : Fin n), p (ms.base i.1 ω) → Y n ω i = row (ms.base i.1 ω) ⬝ᵥ θ + ms.ε i.1 ω) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ WithLp.toLp 2 (Real.sqrt n • (multipleOlsEstimate
        (Matrix.of fun (i : {i : Fin n // p (ms.base i.1 ω)}) a ↦ row (ms.base i.1 ω) a)
        (fun i ↦ Y n ω i.1) - θ)))
      atTop (id : EuclideanSpace ℝ α → EuclideanSpace ℝ α) (fun _ ↦ P)
      (multivariateGaussian 0 ((ms.σ ^ 2 / w₀) • A₀⁻¹)) := by
  let φ : κ × Bool × (γ → ℝ) × ℝ → EuclideanSpace ℝ α := fun z ↦ WithLp.toLp 2 fun a ↦
    z.2.2.2 * if p (z.1, z.2.1, z.2.2.1) then row (z.1, z.2.1, z.2.2.1) a else 0
  have hφ : Measurable φ := (WithLp.measurable_toLp 2 _).comp <| measurable_pi_iff.mpr fun a ↦
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).mul
      (Measurable.ite (meas_obsBase hp) ((hrow a).comp meas_obsBase) measurable_const)
  have hgram := ms.strong_law_gram_sub hp hrow hLp (M := w₀ • A₀)
    (fun a b ↦ by simpa [Matrix.smul_apply] using hint a b)
  obtain ⟨hU, hSU⟩ := ms.tendstoInDistribution_inv_sqrt_sum_and_posSemidef
    (S_mat := (ms.σ ^ 2 * w₀) • A₀) hφ
    (fun a ↦ ms.memLp_eps_mul_indep (Measurable.ite hp (hrow a) measurable_const)
      (memLp_ite_pred (ms.meas_base 0 hp) (hLp a)))
    (fun a ↦ ms.integral_eps_mul_indep_eq_zero (Measurable.ite hp (hrow a) measurable_const))
    (fun a b ↦ by
      have hψm : Measurable fun t : κ × Bool × (γ → ℝ) ↦ if p t then row t a * row t b else 0 :=
        Measurable.ite hp ((hrow a).mul (hrow b)) measurable_const
      rw [show (fun ω ↦ φ (ms.obs 0 ω) a * φ (ms.obs 0 ω) b) =
        fun ω ↦ (ms.ε 0 ω) ^ 2 * if p (ms.base 0 ω) then row (ms.base 0 ω) a * row (ms.base 0 ω) b
          else 0 from funext fun ω ↦ by dsimp [φ]; split_ifs <;> ring,
        ms.integral_eps_sq_mul_indep hψm, hint a b]; simp [mul_assoc])
  refine (inv_smul_mul_smul_mul_inv_smul_transpose (σ := ms.σ) hw₀.ne' hA₀) ▸
    tendstoInDistribution_of_ae_eventually_mulVec_eq (hA₀.smul hw₀) hSU
      (fun n ↦ ((WithLp.measurable_toLp 2 _).comp ((measurable_const_smul (Real.sqrt n)).comp
        ((ms.measurable_ols_sub hp hrow (hYm n)).sub measurable_const))).aemeasurable)
      (fun n ↦ ((measurable_const_smul (n : ℝ)⁻¹).comp
        (ms.measurable_gram_sub hp hrow n)).aemeasurable) hgram ?_ hU
  filter_upwards [hgram] with ω hω
  filter_upwards [eventually_gram_posDef_of_tendsto (hA₀.smul hw₀) (fun _ ↦ gramMatrix_posSemidef _)
    hω, eventually_ge_atTop 1] with n hn h1
  dsimp only [Function.comp_apply]
  rw [toEuclideanLin_toLp, ms.sub_normalEq hY h1 (isUnit_det_of_posDef hn)]; ext a; simp [φ]

/-- **Local OLS CLT (`appendix.tex:269`, `376`)**: under Model (2) (hence Model (1) with `h = 0`),
$\sqrt{n}(\hat\theta_k^{(w)} - (c^{(w)} + h_k, \beta^{(w)})) \xrightarrow{d}
\mathcal{N}(0, \frac{\sigma^2}{\rho_k p_k^{(w)}} A_k^{-1})$. -/
theorem tendstoInDistribution_localOlsTheta (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (h : κ → ℝ) (β : Bool → γ → ℝ) (k : κ) (w : Bool) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ WithLp.toLp 2 (Real.sqrt n •
        (localOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k w -
          paramVec (c w + h k) (β w))))
      atTop (id : EuclideanSpace ℝ (Option γ) → EuclideanSpace ℝ (Option γ)) (fun _ ↦ P)
      (multivariateGaussian 0 ((ms.σ ^ 2 / (ms.ρ k * armProb (ms.p k) w)) •
        (augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹)) :=
  ms.tendstoInDistribution_ols_sub (p := fun t ↦ t.1 = k ∧ t.2.1 = w) (meas_base_hw k w)
    meas_base_augment ms.memLp_augmentVec (ms.localArmWeight_pos k w)
    (augmentedSecondMomentMatrix_posDef (ms.μ k) (ms.hS_posDef k))
    (ms.integral_ind_arm_augment_mul k w) (ms.measurable_model2Y c h β)
    (fun _ _ _ ⟨hk, hw⟩ ↦ by
      dsimp only [base] at hk hw; simp [model2Y, dotProduct_augmentVec_paramVec, hk, hw])

/-- **Local OLS arm-size-scaled CLT (`appendix.tex:376`)**:
$\sqrt{n_k^{(w)}}(\hat\theta_k^{(w)} - (c^{(w)} + h_k, \beta^{(w)})) \xrightarrow{d}
\mathcal{N}(0, \sigma^2 A_k^{-1})$. -/
theorem tendstoInDistribution_localOlsTheta_armScaled (ms : MultiStudySample Ω κ γ P)
    (c : Bool → ℝ) (h : κ → ℝ) (β : Bool → γ → ℝ) (k : κ) (w : Bool) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ WithLp.toLp 2
        (Real.sqrt (Fintype.card {i : Fin n // ms.Hn n ω i = k ∧ ms.Wn n ω i = w} : ℝ) •
          (localOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k w -
            paramVec (c w + h k) (β w))))
      atTop (id : EuclideanSpace ℝ (Option γ) → EuclideanSpace ℝ (Option γ)) (fun _ ↦ P)
      (multivariateGaussian 0 (ms.σ ^ 2 • (augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹)) := by
  have hAk := augmentedSecondMomentMatrix_posDef (ms.μ k) (ms.hS_posDef k)
  let r : ℕ → Ω → ℝ := fun n ω ↦
    Real.sqrt ((n : ℝ)⁻¹ * (Fintype.card {i : Fin n // ms.Hn n ω i = k ∧ ms.Wn n ω i = w} : ℝ))
  let r₀ : ℝ := Real.sqrt (ms.ρ k * armProb (ms.p k) w)
  have hcov : (r₀ • (1 : Matrix (Option γ) (Option γ) ℝ)) *
      ((ms.σ ^ 2 / (ms.ρ k * armProb (ms.p k) w)) •
        (augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹) *
      (r₀ • (1 : Matrix (Option γ) (Option γ) ℝ))ᵀ =
      ms.σ ^ 2 • (augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹ := by
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul]; congr 1
    rw [← mul_assoc, mul_comm r₀, mul_assoc, Real.mul_self_sqrt (ms.localArmWeight_pos k w).le,
      div_mul_cancel₀ _ (ms.localArmWeight_pos k w).ne']
  have hY_law : HasLaw (id : EuclideanSpace ℝ (Option γ) → EuclideanSpace ℝ (Option γ))
      (multivariateGaussian 0 ((r₀ • (1 : Matrix (Option γ) (Option γ) ℝ)) *
        ((ms.σ ^ 2 / (ms.ρ k * armProb (ms.p k) w)) •
          (augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹) *
        (r₀ • (1 : Matrix (Option γ) (Option γ) ℝ))ᵀ))
      (multivariateGaussian 0 (ms.σ ^ 2 • (augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹)) := by
    rw [hcov]; exact HasLaw.id
  have hfwd := tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    (hAk.inv.posSemidef.smul (div_nonneg (sq_nonneg ms.σ) (ms.localArmWeight_pos k w).le))
    (ms.tendstoInDistribution_localOlsTheta c h β k w) HasLaw.id
    (A := fun n ω ↦ r n ω • (1 : Matrix (Option γ) (Option γ) ℝ))
    (fun n ↦ ((continuous_id.smul continuous_const).measurable.comp
      (Real.continuous_sqrt.measurable.comp ((measurable_const_mul (n : ℝ)⁻¹).comp
        (ms.measurable_card_localArm k w n)))).aemeasurable)
    ((ms.tendsto_localArmProp_ae k w).mono fun _ hω ↦
      (Real.continuous_sqrt.continuousAt.tendsto.comp hω).smul tendsto_const_nhds) hY_law
  refine hfwd.congr_ae_eventually_eq (fun n ↦ ((WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun a ↦ (Real.continuous_sqrt.measurable.comp
      (ms.measurable_card_localArm k w n)).mul (((measurable_pi_apply a).comp
      (ms.measurable_localOlsTheta c h β k w n)).sub measurable_const))).aemeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  filter_upwards [eventually_ge_atTop 1] with n h1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : r n ω * Real.sqrt n =
      Real.sqrt (Fintype.card {i : Fin n // ms.Hn n ω i = k ∧ ms.Wn n ω i = w} : ℝ) := by
    rw [← Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr hnpos.le) (Nat.cast_nonneg _)),
      mul_comm ((n : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hnpos.ne', mul_one]
  rw [toEuclideanLin_toLp, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, hmul]

/-- **Pooled OLS CLT (`appendix.tex:277`, Table 2)**: under Model (1),
$\sqrt{n}(\hat\theta_{\mathrm{pool}}^{(w)} - \theta^{(w)}) \xrightarrow{d}
\mathcal{N}(0, \frac{\sigma^2}{p^{(w)}} (A^{(w)})^{-1})$. -/
theorem tendstoInDistribution_pooledOlsTheta (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (β : Bool → γ → ℝ) (w : Bool) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ WithLp.toLp 2 (Real.sqrt n •
        (pooledOlsTheta (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) w - paramVec (c w) (β w))))
      atTop (id : EuclideanSpace ℝ (Option γ) → EuclideanSpace ℝ (Option γ)) (fun _ ↦ P)
      (multivariateGaussian 0 ((ms.σ ^ 2 / armProb (pooledTreatProb ms.ρ ms.p) w) •
        (pooledArmSecondMoment ms.ρ ms.p ms.μ ms.S w)⁻¹)) :=
  ms.tendstoInDistribution_ols_sub (p := fun t ↦ t.2.1 = w) (meas_base_w w)
    meas_base_augment ms.memLp_augmentVec (ms.armProb_pooled_pos w)
    (pooledArmSecondMoment_posDef ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one ms.μ ms.hS_posDef w)
    (ms.integral_ind_pooledArm_augment_mul w)
    (fun n i ↦ by simpa only [ms.model1Y_eq_model2Y_zero] using ms.measurable_model2Y c 0 β n i)
    (fun _ _ _ hw ↦ by dsimp only [base] at hw; simp [model1Y, dotProduct_augmentVec_paramVec, hw])

/-- **One-Shot IVW CLT (`appendix.tex:284-289`, Table 2)**: under Model (1) with `σ ≠ 0`,
$\sqrt{n}(\hat\theta_{\mathrm{1S\text{-}IVW}}^{(w)} - \theta^{(w)})$ matches Pooled OLS. -/
theorem tendstoInDistribution_oneShotIVWTheta (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (β : Bool → γ → ℝ) (hσ : ms.σ ≠ 0) (w : Bool) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ WithLp.toLp 2 (Real.sqrt n •
        (oneShotIVWTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) ms.σ w -
          paramVec (c w) (β w))))
      atTop (id : EuclideanSpace ℝ (Option γ) → EuclideanSpace ℝ (Option γ)) (fun _ ↦ P)
      (multivariateGaussian 0 ((ms.σ ^ 2 / armProb (pooledTreatProb ms.ρ ms.p) w) •
        (pooledArmSecondMoment ms.ρ ms.p ms.μ ms.S w)⁻¹)) := by
  have hY_meas (n : ℕ) : AEMeasurable (fun ω ↦ WithLp.toLp 2 (Real.sqrt n •
      (oneShotIVWTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) ms.σ w -
        paramVec (c w) (β w)))) P := by
    have hV : Measurable fun ω ↦ ∑ k : κ, (ms.σ ^ 2)⁻¹ •
        gramMatrix (localArmDesign (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) k w) :=
      Matrix.measurable_iff.mpr fun _ _ ↦ by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact Finset.measurable_sum _ fun k _ ↦
          (Matrix.measurable_apply.comp (ms.measurable_localArmGram k w n)).const_mul _
    have hR (a : Option γ) : Measurable fun ω ↦ (∑ k : κ, ((ms.σ ^ 2)⁻¹ •
        gramMatrix (localArmDesign (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) k w)) *ᵥ
        localOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) k w) a := by
      simp_rw [Finset.sum_apply, ms.model1Y_eq_model2Y_zero]
      exact Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun b _ ↦
        ((Matrix.measurable_apply.comp (ms.measurable_localArmGram k w n)).const_mul _).mul
          ((measurable_pi_apply b).comp (ms.measurable_localOlsTheta c 0 β k w n))
    exact ((WithLp.measurable_toLp 2 _).comp ((measurable_const_smul (Real.sqrt n)).comp
      ((measurable_inv_mulVec hV hR).sub measurable_const))).aemeasurable
  refine (ms.tendstoInDistribution_pooledOlsTheta c β w).congr_ae_eventually_eq hY_meas ?_
  filter_upwards [ms.eventually_isLocalFullRank_ae] with ω hfull
  exact hfull.mono fun _ hn ↦ by rw [oneShotIVWTheta_eq_pooledOlsTheta _ hσ hn w]

private def oneShotSW_S (ms : MultiStudySample Ω κ γ P) (w : Bool) :
    Matrix (κ × Option γ) (κ × Option γ) ℝ := Matrix.of fun p q ↦
  if p.1 = q.1 then (ms.σ ^ 2 * (ms.ρ p.1 * armProb (ms.p p.1) w)) *
    augmentedSecondMomentMatrix (ms.μ p.1) (ms.S p.1) p.2 q.2 else 0
private noncomputable def oneShotSW_A₀ (ms : MultiStudySample Ω κ γ P) (w : Bool) :
    Matrix (Option γ) (κ × Option γ) ℝ := Matrix.of fun a p ↦
  (armProb (pooledTreatProb ms.ρ ms.p) w)⁻¹ *
    (augmentedSecondMomentMatrix (ms.μ p.1) (ms.S p.1))⁻¹ a p.2
private noncomputable def oneShotSW_A (ms : MultiStudySample Ω κ γ P) (w : Bool) (n : ℕ) (ω : Ω) :
    Matrix (Option γ) (κ × Option γ) ℝ := Matrix.of fun a p ↦
  ((Fintype.card {i : Fin n // ms.Hn n ω i = p.1 ∧ ms.Wn n ω i = w} : ℝ) /
    (Fintype.card {i : Fin n // ms.Wn n ω i = w} : ℝ)) *
    ((n : ℝ)⁻¹ • gramMatrix (localArmDesign (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) p.1 w))⁻¹ a p.2

private lemma oneShotSW_cov_eq (ms : MultiStudySample Ω κ γ P) (w : Bool) :
    ms.oneShotSW_A₀ w * ms.oneShotSW_S w * (ms.oneShotSW_A₀ w)ᵀ =
      (ms.σ ^ 2 / armProb (pooledTreatProb ms.ρ ms.p) w) •
        ∑ k : κ, armStudyWeight ms.ρ ms.p w k •
          (augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹ := by
  have hpw := (ms.armProb_pooled_pos w).ne'
  have hAS (a : Option γ) (k : κ) (b : Option γ) :
      (ms.oneShotSW_A₀ w * ms.oneShotSW_S w) a (k, b) =
        (ms.σ ^ 2 * armStudyWeight ms.ρ ms.p w k) *
          (1 : Matrix (Option γ) (Option γ) ℝ) a b := by
    have hAk := augmentedSecondMomentMatrix_posDef (ms.μ k) (ms.hS_posDef k)
    have hmul := congr_fun (congr_fun (Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef hAk)) a) b
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, oneShotSW_A₀, oneShotSW_S,
      Matrix.of_apply] at hmul ⊢
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, ← hmul, Finset.mul_sum, armStudyWeight_def]
      exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hpw]
    · intro l _ hlk; simp [hlk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  ext a c
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hAS]
  simp only [Matrix.transpose_apply, oneShotSW_A₀, Matrix.of_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hAk := augmentedSecondMomentMatrix_posDef (ms.μ k) (ms.hS_posDef k)
  have hsym : (augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹ c a =
      (augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹ a c := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hAk.inv.isHermitian a) c
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.one_apply_eq, mul_one, hsym]; ring
  · intro b _ hba; simp [Matrix.one_apply_ne (Ne.symm hba)]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma oneShotSW_A_tendsto_ae (ms : MultiStudySample Ω κ γ P) (w : Bool) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ms.oneShotSW_A w n ω) atTop (𝓝 (ms.oneShotSW_A₀ w)) := by
  filter_upwards [ae_all_iff.mpr fun k ↦ ms.tendsto_localArmRatio_ae k w,
    ae_all_iff.mpr fun k ↦ ms.tendsto_localArmGram_ae k w] with ω hrat hgram
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun ⟨k, b⟩ ↦ ?_
  have hAk := augmentedSecondMomentMatrix_posDef (ms.μ k) (ms.hS_posDef k)
  have hinv := (Continuous.matrix_elem continuous_id a b).continuousAt.tendsto.comp
    ((hAk.smul (ms.localArmWeight_pos k w)).tendsto_inv (hgram k))
  have hval : armStudyWeight ms.ρ ms.p w k *
      ((ms.ρ k * armProb (ms.p k) w) • augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹ a b =
      ms.oneShotSW_A₀ w a (k, b) := by
    rw [inv_smul_of_posDef (ms.localArmWeight_pos k w).ne' hAk, Matrix.smul_apply, smul_eq_mul,
      armStudyWeight_def]; dsimp [oneShotSW_A₀]
    field_simp [(ms.hρ_pos k).ne', (ms.armProb_p_pos k w).ne', (ms.armProb_pooled_pos w).ne']
  simpa [oneShotSW_A, hval] using (hrat k).mul hinv

private lemma oneShotSW_eq_matrix_mulVec (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (β : Bool → γ → ℝ) (w : Bool) {n : ℕ} (h1 : 1 ≤ n) {ω : Ω}
    (hn : IsLocalFullRank (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)) :
    (ms.oneShotSW_A w n ω).toEuclideanLin
      ((Real.sqrt n)⁻¹ • ∑ i : Fin n, oneShotSW_score w (ms.obs i.1 ω)) =
      WithLp.toLp 2 (Real.sqrt n •
        (oneShotSWTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) w -
          paramVec (c w) (β w))) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnw_pos : (0 : ℝ) < (Fintype.card {i : Fin n // ms.Wn n ω i = w} : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Fintype.card_pos (hn.isFederatedFullRank.card_le w))
  have hsum_w : ∑ k : κ, (Fintype.card {i : Fin n // ms.Hn n ω i = k ∧ ms.Wn n ω i = w} : ℝ) /
      (Fintype.card {i : Fin n // ms.Wn n ω i = w} : ℝ) = 1 := by
    rw [← Finset.sum_div, ← card_pooledArm_eq_sum_localArm (ms.Hn n ω) (ms.Wn n ω) w,
      div_self hnw_pos.ne']
  have hsub : oneShotSWTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) w -
      paramVec (c w) (β w) =
      ∑ k : κ, ((Fintype.card {i : Fin n // ms.Hn n ω i = k ∧ ms.Wn n ω i = w} : ℝ) /
        (Fintype.card {i : Fin n // ms.Wn n ω i = w} : ℝ)) •
        (localOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) k w -
          paramVec (c w) (β w)) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w, one_smul]; rfl
  have hU : ((Real.sqrt n)⁻¹ • ∑ i : Fin n, oneShotSW_score w (ms.obs i.1 ω)) =
      WithLp.toLp 2 fun p : κ × Option γ ↦
        (Real.sqrt n)⁻¹ * ∑ i : Fin n, ms.localArmScore p.1 w i.1 ω p.2 := by
    ext p; simp [oneShotSW_score, localArmScore]
  rw [hU, toEuclideanLin_toLp, hsub, Finset.smul_sum]; congr 1; ext a
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, oneShotSW_A, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hGk_pd := (isLocalFullRank_iff_posDef _ _ _).mp hn k w
  have hloc : Real.sqrt n •
      (localOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) k w -
        paramVec (c w) (β w)) =
      ((n : ℝ)⁻¹ • gramMatrix (localArmDesign (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) k w))⁻¹ *ᵥ
        ((Real.sqrt n)⁻¹ • fun b ↦ ∑ i : Fin n, ms.localArmScore k w i.1 ω b) := by
    rw [ms.model1Y_eq_model2Y_zero, show c w = c w + (0 : κ → ℝ) k by simp,
      ← ms.localArm_normalEq c 0 β k w h1 (isUnit_det_of_posDef hGk_pd),
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_of_posDef
        (hGk_pd.smul (inv_pos.mpr hnpos))), Matrix.one_mulVec]
  have hloc_a := congr_fun hloc a
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at hloc_a
  rw [mul_left_comm, hloc_a, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma oneShotSW_score_clt (ms : MultiStudySample Ω κ γ P) (w : Bool) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ (Real.sqrt n)⁻¹ • ∑ i : Fin n, oneShotSW_score w (ms.obs i.1 ω))
      atTop (id : EuclideanSpace ℝ (κ × Option γ) → EuclideanSpace ℝ (κ × Option γ))
      (fun _ ↦ P) (multivariateGaussian 0 (ms.oneShotSW_S w)) ∧ (ms.oneShotSW_S w).PosSemidef := by
  have hφ : Measurable (oneShotSW_score (κ := κ) (γ := γ) w) :=
    (WithLp.measurable_toLp 2 _).comp <| measurable_pi_iff.mpr fun p ↦
      (measurable_snd.comp (measurable_snd.comp measurable_snd)).mul
        (Measurable.ite (meas_obsBase (meas_base_hw p.1 w))
          ((meas_base_augment p.2).comp meas_obsBase) measurable_const)
  exact ms.tendstoInDistribution_inv_sqrt_sum_and_posSemidef (S_mat := ms.oneShotSW_S w) hφ
    (fun p ↦ ms.memLp_localArmScore_coord p.1 w p.2) (fun p ↦ ms.mean_localArmScore_coord p.1 w p.2)
    (fun p q ↦ by
      simpa [oneShotSW_S, localArmScore, oneShotSW_score] using
        ms.cov_localArmScore_coord p.1 q.1 w w p.2 q.2)

private lemma oneShotSW_A_meas (ms : MultiStudySample Ω κ γ P) (w : Bool) (n : ℕ) :
    Measurable (ms.oneShotSW_A w n) :=
  Matrix.measurable_iff.mpr fun _ p ↦
    ((ms.measurable_card_localArm p.1 w n).div (ms.measurable_card_pooledArm w n)).mul
      (Matrix.measurable_apply.comp (TauCeti.measurable_matrix_inv.comp
        ((measurable_const_smul (n : ℝ)⁻¹).comp (ms.measurable_localArmGram p.1 w n))))

private lemma oneShotSWTheta_meas (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (β : Bool → γ → ℝ) (w : Bool) (n : ℕ) :
    Measurable fun ω ↦ WithLp.toLp 2 (Real.sqrt n •
      (oneShotSWTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) w -
        paramVec (c w) (β w))) :=
  (WithLp.measurable_toLp 2 _).comp ((measurable_const_smul (Real.sqrt n)).comp
    ((measurable_pi_iff.mpr fun a ↦ by
      simp only [oneShotSWTheta_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ms.model1Y_eq_model2Y_zero]
      exact Finset.measurable_sum _ fun k _ ↦
        ((ms.measurable_card_localArm k w n).div (ms.measurable_card_pooledArm w n)).mul
          ((measurable_pi_apply a).comp (ms.measurable_localOlsTheta c 0 β k w n))).sub
      measurable_const))

/-- **One-Shot SW CLT (`appendix.tex:279-283`, Table 2, and covariate-shift extension)**:
under Model (1), $\sqrt{n}(\hat\theta_{\mathrm{1S\text{-}SW}}^{(w)} - \theta^{(w)}) \xrightarrow{d}
\mathcal{N}\!\left(0, \frac{\sigma^2}{p^{(w)}} \sum_k \rho_k^{(w)} A_k^{-1}\right)$. -/
theorem tendstoInDistribution_oneShotSWTheta (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (β : Bool → γ → ℝ) (w : Bool) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ WithLp.toLp 2 (Real.sqrt n •
        (oneShotSWTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) w -
          paramVec (c w) (β w))))
      atTop (id : EuclideanSpace ℝ (Option γ) → EuclideanSpace ℝ (Option γ)) (fun _ ↦ P)
      (multivariateGaussian 0 ((ms.σ ^ 2 / armProb (pooledTreatProb ms.ρ ms.p) w) •
        ∑ k : κ, armStudyWeight ms.ρ ms.p w k •
          (augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹)) := by
  obtain ⟨hU, hSU⟩ := ms.oneShotSW_score_clt w
  have hY_law : HasLaw (id : EuclideanSpace ℝ (Option γ) → EuclideanSpace ℝ (Option γ))
      (multivariateGaussian 0 (ms.oneShotSW_A₀ w * ms.oneShotSW_S w * (ms.oneShotSW_A₀ w)ᵀ))
      (multivariateGaussian 0 ((ms.σ ^ 2 / armProb (pooledTreatProb ms.ρ ms.p) w) •
        ∑ k : κ, armStudyWeight ms.ρ ms.p w k •
          (augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹)) := by
    rw [ms.oneShotSW_cov_eq w]; exact HasLaw.id
  have hfwd := tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae hSU hU HasLaw.id
    (A := ms.oneShotSW_A w) (fun n ↦ (ms.oneShotSW_A_meas w n).aemeasurable)
    (ms.oneShotSW_A_tendsto_ae w) hY_law
  refine hfwd.congr_ae_eventually_eq (fun n ↦ (ms.oneShotSWTheta_meas c β w n).aemeasurable) ?_
  filter_upwards [ms.eventually_isLocalFullRank_ae] with ω hfull
  filter_upwards [hfull, eventually_ge_atTop 1] with n hn h1
  exact (ms.oneShotSW_eq_matrix_mulVec c β w h1 hn).symm

/-- **Adjusted (One-Hot) Pooled OLS CLT (`appendix.tex:880-926`)**: under Model (2) with
$X \perp\!\!\!\perp H$ ($\mu_k = \mu_0, S_k = S_0$),
$\sqrt{n}(\hat\theta_{\mathrm{oh}}^{(w)} - (c^{(w)} + h, \beta^{(w)})) \xrightarrow{d}
\mathcal{N}(0, \frac{\sigma^2}{p^{(w)}} \tilde A(\rho^{(w)}, \mu_0, S_0)^{-1})$. -/
theorem tendstoInDistribution_oneHotPooledOlsTheta (ms : MultiStudySample Ω κ γ P)
    (c : Bool → ℝ) (h : κ → ℝ) (β : Bool → γ → ℝ) {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀) (w : Bool) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ WithLp.toLp 2 (Real.sqrt n •
        (oneHotPooledOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) w -
          oneHotParam c h β w)))
      atTop (id : EuclideanSpace ℝ (κ ⊕ γ) → EuclideanSpace ℝ (κ ⊕ γ)) (fun _ ↦ P)
      (multivariateGaussian 0 ((ms.σ ^ 2 / armProb (pooledTreatProb ms.ρ ms.p) w) •
        (studyOneHotSecondMoment (armStudyWeight ms.ρ ms.p w) μ₀ S₀)⁻¹)) :=
  ms.tendstoInDistribution_ols_sub (p := fun t ↦ t.2.1 = w) (meas_base_w w)
    meas_base_oneHot ms.memLp_oneHotStudyVec (ms.armProb_pooled_pos w)
    (studyOneHotSecondMoment_posDef
      (armStudyWeight_pos ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one w)
      (sum_armStudyWeight ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one w) μ₀
      (hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)))
    (ms.integral_ind_oneHot_mul hμ hS w) (ms.measurable_model2Y c h β)
    (fun _ _ _ hw ↦ by
      dsimp only [base] at hw; simp [model2Y, dotProduct_oneHotStudyVec_oneHotParam, hw])

/-! ### 5. Joint Score-and-Covariate CLTs for ATE Asymptotics -/

/-- Centered pooled covariate effect score `(X_n - μ̄) · Δβ`. -/
def pooledCovScore (ms : MultiStudySample Ω κ γ P) (Δβ : γ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (ms.X n ω - mixtureMean ms.ρ ms.μ) ⬝ᵥ Δβ
/-- Centered within-study covariate effect score `1_{H_n = k} (X_n - μ_k) · Δβ`. -/
def localCovScore (ms : MultiStudySample Ω κ γ P) (Δβ : γ → ℝ) (k : κ) (n : ℕ) (ω : Ω) : ℝ :=
  if ms.H n ω = k then (ms.X n ω - ms.μ k) ⬝ᵥ Δβ else 0

/-- Block-diagonal covariance matrix on `(κ × Bool × Option γ) ⊕ Unit` pairing local arm scores
with `pooledCovScore Δβ`. -/
def jointPooledCovMatrix (ms : MultiStudySample Ω κ γ P) (Δβ : γ → ℝ) :
    Matrix ((κ × Bool × Option γ) ⊕ Unit) ((κ × Bool × Option γ) ⊕ Unit) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun (a b : κ × Bool × Option γ) ↦ if a.1 = b.1 ∧ a.2.1 = b.2.1 then
      (ms.σ ^ 2 * (ms.ρ a.1 * armProb (ms.p a.1) a.2.1)) *
        augmentedSecondMomentMatrix (ms.μ a.1) (ms.S a.1) a.2.2 b.2.2 else 0)
    0 0 (Matrix.of fun (_ _ : Unit) ↦ quadForm (mixtureCov ms.ρ ms.μ ms.S) Δβ)

/-- Block-diagonal covariance matrix on `(κ × Bool × Option γ) ⊕ κ` pairing local arm scores
with study-level `localCovScore Δβ k`. -/
def jointLocalCovMatrix (ms : MultiStudySample Ω κ γ P) (Δβ : γ → ℝ) :
    Matrix ((κ × Bool × Option γ) ⊕ κ) ((κ × Bool × Option γ) ⊕ κ) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun (a b : κ × Bool × Option γ) ↦ if a.1 = b.1 ∧ a.2.1 = b.2.1 then
      (ms.σ ^ 2 * (ms.ρ a.1 * armProb (ms.p a.1) a.2.1)) *
        augmentedSecondMomentMatrix (ms.μ a.1) (ms.S a.1) a.2.2 b.2.2 else 0)
    0 0 (Matrix.of fun (k l : κ) ↦ if k = l then ms.ρ k * quadForm (ms.S k) Δβ else 0)

/-- Block-diagonal covariance matrix on `(Bool × (κ ⊕ γ)) ⊕ Unit` pairing one-hot arm scores with
the centered covariate effect under $X \perp\!\!\!\perp H$. -/
noncomputable def jointOneHotCovMatrix (ms : MultiStudySample Ω κ γ P) (μ₀ : γ → ℝ)
    (S₀ : Matrix γ γ ℝ) (Δβ : γ → ℝ) :
    Matrix ((Bool × (κ ⊕ γ)) ⊕ Unit) ((Bool × (κ ⊕ γ)) ⊕ Unit) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun (a b : Bool × (κ ⊕ γ)) ↦ if a.1 = b.1 then
      (ms.σ ^ 2 * armProb (pooledTreatProb ms.ρ ms.p) a.1) *
        studyOneHotSecondMoment (armStudyWeight ms.ρ ms.p a.1) μ₀ S₀ a.2 b.2 else 0)
    0 0 (Matrix.of fun (_ _ : Unit) ↦ quadForm S₀ Δβ)

private lemma tendstoInDistribution_eps_blockJoint {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (ms : MultiStudySample Ω κ γ P)
    {f : α → κ × Bool × (γ → ℝ) → ℝ} {g : β → κ × Bool × (γ → ℝ) → ℝ}
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (hf : ∀ a, Measurable (f a)) (hg : ∀ j, Measurable (g j))
    (hfLp : ∀ a, MemLp (fun ω ↦ ms.ε 0 ω * f a (ms.base 0 ω)) 2 P)
    (hgLp : ∀ j, MemLp (fun ω ↦ g j (ms.base 0 ω)) 2 P)
    (hg0 : ∀ j, ∫ ω, g j (ms.base 0 ω) ∂P = 0)
    (hfCov : ∀ a b, ∫ ω, (ms.ε 0 ω * f a (ms.base 0 ω)) *
      (ms.ε 0 ω * f b (ms.base 0 ω)) ∂P = S₁ a b)
    (hgCov : ∀ j l, ∫ ω, g j (ms.base 0 ω) * g l (ms.base 0 ω) ∂P = S₂ j l) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ (Real.sqrt n)⁻¹ • ∑ i : Fin n, WithLp.toLp 2 (Sum.elim
        (fun a : α ↦ ms.ε i.1 ω * f a (ms.base i.1 ω)) (fun j : β ↦ g j (ms.base i.1 ω))))
      atTop (id : EuclideanSpace ℝ (α ⊕ β) → EuclideanSpace ℝ (α ⊕ β))
      (fun _ ↦ P) (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)) ∧
      (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  let φ : κ × Bool × (γ → ℝ) × ℝ → EuclideanSpace ℝ (α ⊕ β) := fun z ↦
    WithLp.toLp 2 <| Sum.elim (fun a ↦ z.2.2.2 * f a (z.1, z.2.1, z.2.2.1))
      (fun j ↦ g j (z.1, z.2.1, z.2.2.1))
  have hφ : Measurable φ := (WithLp.measurable_toLp 2 _).comp <| measurable_pi_iff.mpr fun s ↦ by
    cases s with
    | inl a =>
      change Measurable fun z : κ × Bool × (γ → ℝ) × ℝ ↦ z.2.2.2 * f a (z.1, z.2.1, z.2.2.1)
      exact (measurable_snd.comp (measurable_snd.comp measurable_snd)).mul
        ((hf a).comp meas_obsBase)
    | inr j =>
      change Measurable fun z : κ × Bool × (γ → ℝ) × ℝ ↦ g j (z.1, z.2.1, z.2.2.1)
      exact (hg j).comp meas_obsBase
  exact ms.tendstoInDistribution_inv_sqrt_sum_and_posSemidef (S_mat := Matrix.fromBlocks S₁ 0 0 S₂)
    hφ (fun s ↦ by cases s with | inl a => exact hfLp a | inr j => exact hgLp j)
    (fun s ↦ by cases s with
      | inl a => exact ms.integral_eps_mul_indep_eq_zero (hf a)
      | inr j => exact hg0 j)
    (fun s₁ s₂ ↦ by cases s₁ with
      | inl a => cases s₂ with
        | inl b => simpa [φ] using hfCov a b
        | inr j => simpa [φ, mul_assoc] using ms.integral_eps_mul_indep_eq_zero ((hf a).mul (hg j))
      | inr j => cases s₂ with
        | inl b =>
          have hpt (ω : Ω) : g j (ms.base 0 ω) * (ms.ε 0 ω * f b (ms.base 0 ω)) =
              ms.ε 0 ω * (f b (ms.base 0 ω) * g j (ms.base 0 ω)) := by ring
          simp only [φ, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
          simp_rw [hpt]; exact ms.integral_eps_mul_indep_eq_zero ((hf b).mul (hg j))
        | inr l => simpa [φ] using hgCov j l)

private lemma integral_centered_dot_moments (ms : MultiStudySample Ω κ γ P)
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω}) {w : ℝ} {v : γ → ℝ}
    {M : Matrix γ γ ℝ} (h1 : ∫ ω, (if p ω then (1 : ℝ) else 0) ∂P = w)
    (hx : ∀ j, ∫ ω, (if p ω then augmentVec (ms.X 0 ω) (some j) else 0) ∂P = w * v j)
    (hxx : ∀ i j, ∫ ω, (if p ω then augmentVec (ms.X 0 ω) (some i) *
      augmentVec (ms.X 0 ω) (some j) else 0) ∂P = w * (M i j + v i * v j)) (Δβ : γ → ℝ) :
    (∫ ω, (if p ω then (ms.X 0 ω - v) ⬝ᵥ Δβ else 0) ∂P = 0) ∧
    (∫ ω, (if p ω then (ms.X 0 ω - v) ⬝ᵥ Δβ else 0) ^ 2 ∂P = w * quadForm M Δβ) := by
  let f (j : γ) (ω : Ω) : ℝ := if p ω then ms.X 0 ω j - v j else 0
  have hfLp (j : γ) : MemLp (f j) 2 P := memLp_ite_pred hp ((ms.memLp_X j).sub (memLp_const _))
  have ha (j : γ) := integrable_ite_pred hp ((ms.memLp_augmentVec (some j)).integrable one_le_two)
  have hc := integrable_ite_pred hp (integrable_const (1 : ℝ) (μ := P))
  have hf0 (j : γ) : ∫ ω, f j ω ∂P = 0 := by
    rw [show f j = fun ω ↦ (if p ω then augmentVec (ms.X 0 ω) (some j) else 0) -
      v j * (if p ω then (1 : ℝ) else 0) from funext fun ω ↦ by
        dsimp [f]; split_ifs <;> simp,
      integral_sub (ha j) (hc.const_mul (v j)), integral_const_mul, hx j, h1]; ring
  have hff (i j : γ) : ∫ ω, f i ω * f j ω ∂P = w * M i j := by
    have h0 := integrable_ite_pred hp (ms.integrable_augmentVec_mul (some i) (some j))
    have h0i : Integrable (fun ω ↦ (if p ω then augmentVec (ms.X 0 ω) (some i) *
        augmentVec (ms.X 0 ω) (some j) else 0) -
        v j * (if p ω then augmentVec (ms.X 0 ω) (some i) else 0)) P :=
      h0.sub ((ha i).const_mul (v j))
    have h0ij : Integrable (fun ω ↦ (if p ω then augmentVec (ms.X 0 ω) (some i) *
        augmentVec (ms.X 0 ω) (some j) else 0) -
        v j * (if p ω then augmentVec (ms.X 0 ω) (some i) else 0) -
        v i * (if p ω then augmentVec (ms.X 0 ω) (some j) else 0)) P :=
      h0i.sub ((ha j).const_mul (v i))
    rw [show (fun ω ↦ f i ω * f j ω) = fun ω ↦
      (if p ω then augmentVec (ms.X 0 ω) (some i) * augmentVec (ms.X 0 ω) (some j) else 0) -
      v j * (if p ω then augmentVec (ms.X 0 ω) (some i) else 0) -
      v i * (if p ω then augmentVec (ms.X 0 ω) (some j) else 0) +
      (v i * v j) * (if p ω then (1 : ℝ) else 0) from funext fun ω ↦ by
        dsimp [f]; split_ifs <;> simp; ring,
      integral_add h0ij (hc.const_mul (v i * v j)), integral_sub h0i ((ha j).const_mul (v i)),
      integral_sub h0 ((ha i).const_mul (v j)), integral_const_mul, integral_const_mul,
      integral_const_mul, hxx i j, hx i, hx j, h1]; ring
  have hdot (ω : Ω) : (if p ω then (ms.X 0 ω - v) ⬝ᵥ Δβ else 0) = ∑ j : γ, Δβ j * f j ω := by
    by_cases hω : p ω
    · simp only [hω, ↓reduceIte, dotProduct, Pi.sub_apply, f]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · simp [hω, f]
  refine ⟨?_, ?_⟩
  · rw [show (fun ω ↦ if p ω then (ms.X 0 ω - v) ⬝ᵥ Δβ else 0) = fun ω ↦ ∑ j : γ, Δβ j * f j ω
      from funext hdot,
      integral_finsetSum _ fun j _ ↦ ((hfLp j).integrable one_le_two).const_mul (Δβ j)]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hf0 j, mul_zero]
  · have hint (i j : γ) : Integrable (fun ω ↦ (Δβ i * Δβ j) * (f i ω * f j ω)) P :=
      ((hfLp i).integrable_mul (hfLp j)).const_mul (Δβ i * Δβ j)
    rw [show (fun ω ↦ (if p ω then (ms.X 0 ω - v) ⬝ᵥ Δβ else 0) ^ 2) = fun ω ↦
      ∑ i : γ, ∑ j : γ, (Δβ i * Δβ j) * (f i ω * f j ω) from funext fun ω ↦ by
        rw [hdot ω, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    have hinner (i : γ) : ∫ ω, (∑ j : γ, (Δβ i * Δβ j) * (f i ω * f j ω)) ∂P =
        ∑ j : γ, (Δβ i * Δβ j) * (w * M i j) := by
      rw [integral_finsetSum _ fun j _ ↦ hint i j]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hff i j]
    simp_rw [hinner]; simp only [quadForm_def, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Joint CLT for local arm scores and pooled covariate effect** on `(κ × Bool × Option γ) ⊕ Unit`
(together with `PosSemidef` of `jointPooledCovMatrix`). -/
theorem tendstoInDistribution_jointLocalScoresAndPooledCov (ms : MultiStudySample Ω κ γ P)
    (Δβ : γ → ℝ) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ (Real.sqrt n)⁻¹ • ∑ i : Fin n, WithLp.toLp 2 (Sum.elim
        (fun p : κ × Bool × Option γ ↦ ms.localArmScore p.1 p.2.1 i.1 ω p.2.2)
        (fun _ : Unit ↦ ms.pooledCovScore Δβ i.1 ω)))
      atTop (id : EuclideanSpace ℝ ((κ × Bool × Option γ) ⊕ Unit) →
        EuclideanSpace ℝ ((κ × Bool × Option γ) ⊕ Unit))
      (fun _ ↦ P) (multivariateGaussian 0 (ms.jointPooledCovMatrix Δβ)) ∧
      (ms.jointPooledCovMatrix Δβ).PosSemidef := by
  have hm := ms.integral_centered_dot_moments (p := fun _ ↦ True) MeasurableSet.univ (w := 1)
    (v := mixtureMean ms.ρ ms.μ) (M := mixtureCov ms.ρ ms.μ ms.S) (by simp)
    (fun j ↦ by simpa using ms.integral_augment (some j))
    (fun i j ↦ by simpa using ms.integral_augment_mul (some i) (some j)) Δβ
  exact ms.tendstoInDistribution_eps_blockJoint
    (f := fun p : κ × Bool × Option γ ↦ fun t ↦
      if t.1 = p.1 ∧ t.2.1 = p.2.1 then augmentVec t.2.2 p.2.2 else 0)
    (g := fun _ : Unit ↦ fun t ↦ (t.2.2 - mixtureMean ms.ρ ms.μ) ⬝ᵥ Δβ)
    (fun p ↦ Measurable.ite (meas_base_hw p.1 p.2.1) (meas_base_augment p.2.2) measurable_const)
    (fun _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((meas_base_augment (some j)).sub measurable_const).mul measurable_const)
    (fun p ↦ ms.memLp_localArmScore_coord p.1 p.2.1 p.2.2)
    (fun _ ↦ memLp_finsetSum _ fun j _ ↦ ((ms.memLp_X j).sub (memLp_const _)).mul_const _)
    (fun _ ↦ by simpa using hm.1)
    (fun p q ↦ ms.cov_localArmScore_coord p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2)
    (fun _ _ ↦ by simpa [sq] using hm.2)

/-- **Joint CLT for local arm scores and study-level covariate effects** on
`(κ × Bool × Option γ) ⊕ κ` (together with `PosSemidef` of `jointLocalCovMatrix`). -/
theorem tendstoInDistribution_jointLocalScoresAndLocalCov (ms : MultiStudySample Ω κ γ P)
    (Δβ : γ → ℝ) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ (Real.sqrt n)⁻¹ • ∑ i : Fin n, WithLp.toLp 2 (Sum.elim
        (fun p : κ × Bool × Option γ ↦ ms.localArmScore p.1 p.2.1 i.1 ω p.2.2)
        (fun k : κ ↦ ms.localCovScore Δβ k i.1 ω)))
      atTop (id : EuclideanSpace ℝ ((κ × Bool × Option γ) ⊕ κ) →
        EuclideanSpace ℝ ((κ × Bool × Option γ) ⊕ κ))
      (fun _ ↦ P) (multivariateGaussian 0 (ms.jointLocalCovMatrix Δβ)) ∧
      (ms.jointLocalCovMatrix Δβ).PosSemidef := by
  have hm (k : κ) := ms.integral_centered_dot_moments (p := fun ω ↦ ms.H 0 ω = k)
    (ms.meas_h 0 k) (w := ms.ρ k) (v := ms.μ k) (M := ms.S k) (ms.integral_ind_study k)
    (fun j ↦ by simpa using ms.integral_ind_study_augment k (some j))
    (fun i j ↦ by simpa using ms.integral_ind_study_augment_mul k (some i) (some j)) Δβ
  exact ms.tendstoInDistribution_eps_blockJoint
    (f := fun p : κ × Bool × Option γ ↦ fun t ↦
      if t.1 = p.1 ∧ t.2.1 = p.2.1 then augmentVec t.2.2 p.2.2 else 0)
    (g := fun k : κ ↦ fun t ↦ if t.1 = k then (t.2.2 - ms.μ k) ⬝ᵥ Δβ else 0)
    (fun p ↦ Measurable.ite (meas_base_hw p.1 p.2.1) (meas_base_augment p.2.2) measurable_const)
    (fun k ↦ Measurable.ite (meas_base_h k) (Finset.measurable_sum _ fun j _ ↦
      ((meas_base_augment (some j)).sub measurable_const).mul measurable_const) measurable_const)
    (fun p ↦ ms.memLp_localArmScore_coord p.1 p.2.1 p.2.2)
    (fun k ↦ memLp_ite_pred (ms.meas_h 0 k)
      (memLp_finsetSum _ fun j _ ↦ ((ms.memLp_X j).sub (memLp_const _)).mul_const _))
    (fun k ↦ (hm k).1)
    (fun p q ↦ ms.cov_localArmScore_coord p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2)
    (fun k l ↦ by
      by_cases hkl : k = l
      · subst hkl; simpa only [Matrix.of_apply, ↓reduceIte, ← sq] using (hm k).2
      · have h0 (ω : Ω) : (if ms.H 0 ω = k then (ms.X 0 ω - ms.μ k) ⬝ᵥ Δβ else 0) *
            (if ms.H 0 ω = l then (ms.X 0 ω - ms.μ l) ⬝ᵥ Δβ else 0) = 0 := by
          split_ifs with h1 h2
          · exact absurd (h1.symm.trans h2) hkl
          all_goals ring
        simp_rw [h0]; simp [hkl])

/-- **Joint CLT for one-hot arm scores and pooled covariate effect** on `(Bool × (κ ⊕ γ)) ⊕ Unit`
under $X \perp\!\!\!\perp H$ ($\mu_k = \mu_0, S_k = S_0$). -/
theorem tendstoInDistribution_jointOneHotScoresAndPooledCov (ms : MultiStudySample Ω κ γ P)
    {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ} (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀)
    (Δβ : γ → ℝ) :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ (Real.sqrt n)⁻¹ • ∑ i : Fin n, WithLp.toLp 2 (Sum.elim
        (fun p : Bool × (κ ⊕ γ) ↦ ms.oneHotArmScore p.1 i.1 ω p.2)
        (fun _ : Unit ↦ (ms.X i.1 ω - μ₀) ⬝ᵥ Δβ)))
      atTop (id : EuclideanSpace ℝ ((Bool × (κ ⊕ γ)) ⊕ Unit) →
        EuclideanSpace ℝ ((Bool × (κ ⊕ γ)) ⊕ Unit))
      (fun _ ↦ P) (multivariateGaussian 0 (ms.jointOneHotCovMatrix μ₀ S₀ Δβ)) ∧
      (ms.jointOneHotCovMatrix μ₀ S₀ Δβ).PosSemidef := by
  have hμbar : mixtureMean ms.ρ ms.μ = μ₀ := by
    ext j; simp [mixtureMean_apply, hμ, ← Finset.sum_mul, ms.hρ_sum]
  have hSbar : mixtureCov ms.ρ ms.μ ms.S = S₀ := by
    ext i j; simp [mixtureCov_def, withinStudyCov_def, betweenStudyCov_def, hμ, hS, hμbar,
      Matrix.sum_apply, ← Finset.sum_mul, ms.hρ_sum]
  have hm := ms.integral_centered_dot_moments (p := fun _ ↦ True) MeasurableSet.univ (w := 1)
    (v := μ₀) (M := S₀) (by simp)
    (fun j ↦ by simpa [hμbar] using ms.integral_augment (some j))
    (fun i j ↦ by simpa [hμbar, hSbar] using ms.integral_augment_mul (some i) (some j)) Δβ
  exact ms.tendstoInDistribution_eps_blockJoint
    (f := fun p : Bool × (κ ⊕ γ) ↦ fun t ↦ if t.2.1 = p.1 then oneHotStudyVec t.1 t.2.2 p.2 else 0)
    (g := fun _ : Unit ↦ fun t ↦ (t.2.2 - μ₀) ⬝ᵥ Δβ)
    (fun p ↦ Measurable.ite (meas_base_w p.1) (meas_base_oneHot p.2) measurable_const)
    (fun _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((meas_base_augment (some j)).sub measurable_const).mul measurable_const)
    (fun p ↦ ms.memLp_oneHotArmScore_coord p.1 p.2)
    (fun _ ↦ memLp_finsetSum _ fun j _ ↦ ((ms.memLp_X j).sub (memLp_const _)).mul_const _)
    (fun _ ↦ by simpa using hm.1)
    (fun p q ↦ ms.cov_oneHotArmScore_coord hμ hS p.1 q.1 p.2 q.2)
    (fun _ _ ↦ by simpa [sq] using hm.2)

end MultiStudySample

end Papers.arxiv_2410_16870

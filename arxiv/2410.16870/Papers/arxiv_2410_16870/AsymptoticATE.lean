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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_16870.AsymptoticOLS

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Asymptotic Normality of Federated, Meta-Analysis, and Adjusted ATE Estimators

Univariate Gaussian CLTs (`TendstoInDistribution` to `ProbabilityTheory.gaussianReal 0 V`) for all
ATE estimators in `arXiv:2410.16870v1` on the i.i.d. multi-study model `MultiStudySample`:

1. **Scalar Slutsky projection engine** (`tendstoInDistribution_dotProduct_of_tendsto_ae`,
   `tendstoInDistribution_mul_of_tendsto_ae`) and variance nonnegativity lemmas
   (`aVarLocal_nonneg`, `aVarPooledHomog_nonneg`, `aVarMetaSW_nonneg`, `aVarMetaIVW_nonneg`,
   `aVarPooledHetero_nonneg`, `aVarOneShotSWHetero_nonneg`, `aVarAdjustedPooled_nonneg`).
2. **Local ATE (`eq:avar_local`, `appendix.tex:386-417`)** under Model (2):
   `tendstoInDistribution_localATE` and `tendstoInDistribution_localATE_studyScaled`.
3. **Meta-SW, Meta-Weighted, & Meta-IVW ATE (`prop:meta_study_effects_intercepts`,
   `appendix.tex:484-499, 707-721`)** under Model (2): `tendstoInDistribution_metaSWATE`,
   `tendstoInDistribution_metaSWATE_homog`, `tendstoInDistribution_metaWeightedATE_homog`, and
   `tendstoInDistribution_metaIVWATE_homog`.
4. **Pooled, One-Shot IVW, & One-Shot SW ATE (`eq:asymp_ols`, Table 1, `prop:1s_diff_means_var`,
   `appendix.tex:428-437, 505-514, 723-725`)** under Model (1): `tendstoInDistribution_pooledATE`,
   `tendstoInDistribution_pooledATE_homog`, `tendstoInDistribution_oneShotIVWATE`,
   `tendstoInDistribution_oneShotIVWATE_homog`, `tendstoInDistribution_oneShotSWATE`, and
   `tendstoInDistribution_oneShotSWATE_homog`.
5. **Adjusted Pooled / GD ATE (`def:GD_adj`, `appendix.tex:878-929`)** under Model (2) with
   $X \perp\!\!\!\perp H$: `tendstoInDistribution_oneHotPooledATE`,
   `tendstoInDistribution_adjustedPooledATE`, and
   `tendstoInDistribution_adjustedPooledATE_eq_metaSW`.
6. **Federated local ATE (`appendix.tex:451-480`, `prop:sw_ivw_same_weights`)** under Model (1) with
   $X \perp\!\!\!\perp H$: `tendstoInDistribution_fedLocalATE_pooled`.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators Matrix Function RealInnerProductSpace

namespace Papers.arxiv_2410_16870

/-! ### 1. Scalar Slutsky Projection Engine and Variance Functional Lemmas -/

section ScalarSlutskyAndVariances

private def armSign : Bool → ℝ | true => 1 | false => -1
private lemma armSign_sq (w : Bool) : armSign w ^ 2 = 1 := by cases w <;> norm_num [armSign]

/-- Scalar linear-projection Slutsky theorem: if `U n → N(0, M)` (`M.PosSemidef`), random weights
`C n → c` a.s., `Z n = C n ⬝ᵥ (U n).ofLp` eventually a.s., and `c ⬝ᵥ (M *ᵥ c) = V`, then
`Z n → N(0, V)` in distribution. -/
theorem tendstoInDistribution_dotProduct_of_tendsto_ae {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {U : ℕ → Ω → EuclideanSpace ℝ ι}
    {C : ℕ → Ω → ι → ℝ} {c : ι → ℝ} {Z : ℕ → Ω → ℝ} {V : ℝ}
    (hU : TendstoInDistribution U atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun _ ↦ P) (multivariateGaussian 0 M))
    (hC : ∀ n, ∀ i, Measurable (C n · i))
    (hC_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ C n ω) atTop (𝓝 c))
    (hZ : ∀ n, AEMeasurable (Z n) P)
    (heq : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Z n ω = C n ω ⬝ᵥ (U n ω).ofLp)
    (hV : c ⬝ᵥ (M *ᵥ c) = V) :
    TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk V (hV ▸ hM.dotProduct_mulVec_nonneg c))) := by
  let A : ℕ → Ω → Matrix Unit ι ℝ := fun n ω _ i ↦ C n ω i
  let A₀ : Matrix Unit ι ℝ := fun _ i ↦ c i
  have hproj := (hU.matrix_toEuclideanLin_of_tendsto_ae
    (fun n ↦ (Matrix.measurable_iff.mpr fun _ i ↦ hC n i).aemeasurable)
    (hC_lim.mono fun _ hω ↦ tendsto_pi_nhds.mpr fun _ ↦ hω)).continuous_comp
    (g := fun v : EuclideanSpace ℝ Unit ↦ v ()) (EuclideanSpace.proj (𝕜 := ℝ) ()).continuous
  have hpm : (⟨(multivariateGaussian 0 M).map (fun z : EuclideanSpace ℝ ι ↦
      (A₀.toEuclideanLin z) ()), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (NNReal.mk V (hV ▸ hM.dotProduct_mulVec_nonneg c))).map id,
        inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    have hfn : (fun z : EuclideanSpace ℝ ι ↦ (A₀.toEuclideanLin z) ()) =
        fun z ↦ ⟪z, WithLp.toLp 2 c⟫ := by
      ext z; rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simp [A₀, mulVec, dotProduct, PiLp.inner_apply]
    change (multivariateGaussian 0 M).map _ = (gaussianReal 0 _).map id
    rw [hfn, map_inner_right_multivariateGaussian 0 (WithLp.toLp 2 c) hM, inner_zero_left,
      Measure.map_id]; congr 1; exact NNReal.coe_injective hV
  refine (⟨hproj.forall_aemeasurable, aemeasurable_id, hpm ▸ hproj.tendsto⟩ :
    TendstoInDistribution (fun n ↦ (fun v : EuclideanSpace ℝ Unit ↦ v ()) ∘
      fun ω ↦ (A n ω).toEuclideanLin (U n ω)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk V (hV ▸ hM.dotProduct_mulVec_nonneg c)))).congr_ae_eventually_eq
    hZ (heq.mono fun ω hω ↦ hω.mono fun n hn ↦ ?_)
  rw [hn]; change _ = ((A n ω).toEuclideanLin (U n ω)) ()
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]; simp [A, mulVec, dotProduct]

/-- Scalar multiplicative Slutsky theorem: if `X n → N(0, V)` and `r n → r₀` a.s., then
`r n * X n → N(0, r₀ ^ 2 * V)` in distribution. -/
theorem tendstoInDistribution_mul_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X r Z : ℕ → Ω → ℝ} {V : NNReal} {r₀ : ℝ}
    (hX : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 V))
    (hr : ∀ n, Measurable (r n)) (hr_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ r n ω) atTop (𝓝 r₀))
    (hZ : ∀ n, AEMeasurable (Z n) P)
    (heq : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Z n ω = r n ω * X n ω) :
    TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (r₀ ^ 2 * (V : ℝ)) (mul_nonneg (sq_nonneg r₀) V.coe_nonneg))) := by
  have hmul := hX.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (continuous_snd.mul continuous_fst)
    (fun n ↦ (hr n).aemeasurable)
    (fun _ hε ↦ tendsto_measureReal_dist_ge_of_tendsto_ae (fun n ↦ (hr n).aemeasurable) hr_lim hε)
  have hpm : (⟨(gaussianReal 0 V).map (fun x : ℝ ↦ r₀ * x), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (NNReal.mk (r₀ ^ 2 * (V : ℝ))
        (mul_nonneg (sq_nonneg r₀) V.coe_nonneg))).map id, inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    change (gaussianReal 0 V).map (fun x : ℝ ↦ r₀ * x) = (gaussianReal 0 _).map id
    rw [gaussianReal_map_const_mul, mul_zero, Measure.map_id]; congr 1
  exact (⟨hmul.forall_aemeasurable, aemeasurable_id, hpm ▸ hmul.tendsto⟩ :
    TendstoInDistribution (fun n ω ↦ r n ω * X n ω) atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (r₀ ^ 2 * (V : ℝ))
        (mul_nonneg (sq_nonneg r₀) V.coe_nonneg)))).congr_ae_eventually_eq hZ heq

private lemma tid_gaussian_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} {v₁ v₂ : ℝ} {h₁ : 0 ≤ v₁} {h₂ : 0 ≤ v₂}
    (hX : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk v₁ h₁)))
    (hXY : X = Y) (hv : v₁ = v₂) :
    TendstoInDistribution Y atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk v₂ h₂)) := by
  subst hXY; rwa [show NNReal.mk v₁ h₁ = NNReal.mk v₂ h₂ from NNReal.coe_injective hv] at hX

lemma aVarLocal_nonneg {γ : Type*} [Fintype γ] (σ : ℝ) {p_k : ℝ} (hp0 : 0 < p_k) (hp1 : p_k < 1)
    {S_k : Matrix γ γ ℝ} (hS : S_k.PosSemidef) (dβ : γ → ℝ) : 0 ≤ aVarLocal σ p_k S_k dβ :=
  add_nonneg (div_nonneg (sq_nonneg σ) (mul_pos hp0 (sub_pos.mpr hp1)).le) (quadForm_nonneg hS dβ)
lemma aVarPooledHomog_nonneg {γ : Type*} [Fintype γ] (σ : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {S : Matrix γ γ ℝ} (hS : S.PosSemidef) (dβ : γ → ℝ) : 0 ≤ aVarPooledHomog σ p S dβ :=
  aVarLocal_nonneg σ hp0 hp1 hS dβ
lemma aVarMetaSW_nonneg {κ γ : Type*} [Fintype κ] [Fintype γ] (σ : ℝ) {ρ p : κ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    {S : Matrix γ γ ℝ} (hS : S.PosSemidef) (dβ : γ → ℝ) : 0 ≤ aVarMetaSW σ ρ p S dβ :=
  add_nonneg (mul_nonneg (sq_nonneg σ) <| Finset.sum_nonneg fun k _ ↦
    div_nonneg (hρ k).le (mul_pos (hp0 k) (sub_pos.mpr (hp1 k))).le) (quadForm_nonneg hS dβ)
lemma aVarMetaIVW_nonneg {κ γ : Type*} [Fintype κ] [Fintype γ] (σ : ℝ) {ρ p : κ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    {S : Matrix γ γ ℝ} (hS : S.PosSemidef) (dβ : γ → ℝ) : 0 ≤ aVarMetaIVW σ ρ p S dβ :=
  inv_nonneg.mpr <| Finset.sum_nonneg fun k _ ↦
    div_nonneg (hρ k).le (aVarLocal_nonneg σ (hp0 k) (hp1 k) hS dβ)
lemma aVarPooledHetero_nonneg {κ γ : Type*} [Fintype κ] [Nonempty κ] [Fintype γ] [DecidableEq γ]
    (σ : ℝ) {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1)
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (μ : κ → γ → ℝ) {S : κ → Matrix γ γ ℝ}
    (hS : ∀ k, (S k).PosDef) (dβ : γ → ℝ) : 0 ≤ aVarPooledHetero σ ρ p μ S dβ :=
  add_nonneg (add_nonneg (mul_nonneg (div_nonneg (sq_nonneg σ) (pooledTreatProb_pos hρ hp0).le)
    ((pooledArmSecondMoment_posDef hρ hρsum hp0 hp1 μ hS
      true).inv.posSemidef.dotProduct_mulVec_nonneg _))
    (mul_nonneg (div_nonneg (sq_nonneg σ) (sub_pos.mpr (pooledTreatProb_lt_one hρ hρsum hp1)).le)
      ((pooledArmSecondMoment_posDef hρ hρsum hp0 hp1 μ hS
        false).inv.posSemidef.dotProduct_mulVec_nonneg _)))
    (quadForm_nonneg (mixtureCov_posDef hρ μ hS).posSemidef dβ)
lemma aVarOneShotSWHetero_nonneg {κ γ : Type*} [Fintype κ] [Nonempty κ] [Fintype γ] [DecidableEq γ]
    (σ : ℝ) {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1)
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (μ : κ → γ → ℝ) {S : κ → Matrix γ γ ℝ}
    (hS : ∀ k, (S k).PosDef) (dβ : γ → ℝ) : 0 ≤ aVarOneShotSWHetero σ ρ p μ S dβ := by
  have hM (w : Bool) : (∑ k : κ, armStudyWeight ρ p w k •
      (augmentedSecondMomentMatrix (μ k) (S k))⁻¹).PosSemidef :=
    posSemidef_finset_sum fun k _ ↦ ((augmentedSecondMomentMatrix_posDef (μ k)
      (hS k)).inv.posSemidef).smul (armStudyWeight_pos hρ hρsum hp0 hp1 w k).le
  exact add_nonneg (add_nonneg
    (mul_nonneg (div_nonneg (sq_nonneg σ) (pooledTreatProb_pos hρ hp0).le)
      ((hM true).dotProduct_mulVec_nonneg _))
    (mul_nonneg (div_nonneg (sq_nonneg σ) (sub_pos.mpr (pooledTreatProb_lt_one hρ hρsum hp1)).le)
      ((hM false).dotProduct_mulVec_nonneg _)))
    (quadForm_nonneg (mixtureCov_posDef hρ μ hS).posSemidef dβ)
lemma aVarAdjustedPooled_nonneg {κ γ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype γ]
    [DecidableEq γ] (σ : ℝ) {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1)
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (μ : γ → ℝ) {S : Matrix γ γ ℝ} (hS : S.PosDef)
    (dβ : γ → ℝ) : 0 ≤ aVarAdjustedPooled σ ρ p μ S dβ := by
  rw [aVarAdjustedPooled_eq_aVarMetaSW σ hρ hρsum hp0 hp1 μ hS dβ]
  exact aVarMetaSW_nonneg σ hρ hp0 hp1 hS.posSemidef dβ

private lemma mixtureMean_const {κ γ : Type*} [Fintype κ] {ρ : κ → ℝ} (hρsum : ∑ k : κ, ρ k = 1)
    {μ : κ → γ → ℝ} {μ₀ : γ → ℝ} (hμ : ∀ k, μ k = μ₀) : mixtureMean ρ μ = μ₀ := by
  ext j; simp [mixtureMean_apply, hμ, ← Finset.sum_mul, hρsum]
private lemma mixtureCov_const {κ γ : Type*} [Fintype κ] {ρ : κ → ℝ} (hρsum : ∑ k : κ, ρ k = 1)
    {μ : κ → γ → ℝ} {S : κ → Matrix γ γ ℝ} {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, μ k = μ₀) (hS : ∀ k, S k = S₀) : mixtureCov ρ μ S = S₀ := by
  ext i j; simp [mixtureCov_def, withinStudyCov_def, betweenStudyCov_def, hμ, hS,
    mixtureMean_const hρsum hμ, Matrix.sum_apply, ← Finset.sum_mul, hρsum]
private lemma aVarHetero_const_aux {κ γ : Type*} [Fintype κ] [Nonempty κ] [Fintype γ]
    [DecidableEq γ] (σ : ℝ) {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1)
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) {μ : κ → γ → ℝ} {S : κ → Matrix γ γ ℝ}
    {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ} (hμ : ∀ k, μ k = μ₀) (hS : ∀ k, S k = S₀)
    (hS₀ : S₀.PosDef) (dβ : γ → ℝ) :
    aVarPooledHetero σ ρ p μ S dβ = aVarPooledHomog σ (pooledTreatProb ρ p) S₀ dβ ∧
    aVarOneShotSWHetero σ ρ p μ S dβ = aVarPooledHomog σ (pooledTreatProb ρ p) S₀ dβ := by
  have hp := (pooledTreatProb_pos hρ hp0).ne'
  have h1p := (sub_pos.mpr (pooledTreatProb_lt_one hρ hρsum hp1)).ne'
  have hA (w : Bool) := pooledArmSecondMoment_const hρ hρsum hp0 hp1 hμ hS w
  have hM (w : Bool) : ∑ k : κ, armStudyWeight ρ p w k •
      (augmentedSecondMomentMatrix (μ k) (S k))⁻¹ = (augmentedSecondMomentMatrix μ₀ S₀)⁻¹ := by
    simp only [hμ, hS, ← Finset.sum_smul, sum_armStudyWeight hρ hρsum hp0 hp1 w, one_smul]
  constructor
  · rw [aVarPooledHetero_def, aVarPooledHomog_def, mixtureMean_const hρsum hμ,
      mixtureCov_const hρsum hμ hS, show (∑ k, armStudyWeight ρ p true k • _) = _ from hA true,
      show (∑ k, armStudyWeight ρ p false k • _) = _ from hA false,
      dotProduct_augmentedSecondMomentMatrix_inv_self μ₀ hS₀, mul_one, mul_one]
    congr 1; field_simp [hp, h1p]; ring
  · rw [aVarOneShotSWHetero_def, aVarPooledHomog_def, mixtureMean_const hρsum hμ,
      mixtureCov_const hρsum hμ hS, hM true, hM false,
      dotProduct_augmentedSecondMomentMatrix_inv_self μ₀ hS₀, mul_one, mul_one]
    congr 1; field_simp [hp, h1p]; ring

private lemma sum_subtype_fin {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (f : Fin n → ℝ) :
    (∑ i : {i : Fin n // p i}, f i.1) = ∑ i : Fin n, if p i then f i else 0 := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) f, Finset.sum_filter]
private lemma ofLp_smul_sum_elim {α β γ : Type*} [Fintype α] (c : ℝ) (f : α → β → ℝ)
    (g : α → γ → ℝ) :
    (c • ∑ i : α, WithLp.toLp 2 (Sum.elim (f i) (g i))).ofLp =
      Sum.elim (fun b ↦ c * ∑ i : α, f i b) (fun d ↦ c * ∑ i : α, g i d) := by
  ext s; change (c • ∑ i : α, WithLp.toLp 2 (Sum.elim (f i) (g i))) s = _
  cases s <;> simp [Finset.sum_apply]
private lemma sqrt_mul_inv_eq_inv_sqrt {n : ℕ} (h1 : 1 ≤ n) :
    Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrt : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
  calc Real.sqrt n * (n : ℝ)⁻¹ = Real.sqrt n * (Real.sqrt n * Real.sqrt n)⁻¹ := by
        rw [Real.mul_self_sqrt hnpos.le]
    _ = (Real.sqrt n)⁻¹ := by field_simp [hrt]
private lemma dotProduct_fromBlocks_diag {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (u : α → ℝ) (v : β → ℝ) :
    Sum.elim u v ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ Sum.elim u v) =
      u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (B *ᵥ v) := by
  simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
private lemma dotProduct_armSign_elim {α β : Type*} [Fintype α] [Fintype β]
    (v u : Bool × α → ℝ) (w z : β → ℝ) :
    Sum.elim (fun p : Bool × α ↦ armSign p.1 * v p) w ⬝ᵥ Sum.elim u z =
      ((fun a ↦ v (true, a)) ⬝ᵥ (fun a ↦ u (true, a)) -
        (fun a ↦ v (false, a)) ⬝ᵥ (fun a ↦ u (false, a))) + w ⬝ᵥ z := by
  simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, armSign, sub_eq_add_neg,
    Finset.sum_neg_distrib]
private lemma dotProduct_localArmSign_elim {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]
    (v u : κ × Bool × α → ℝ) (w z : β → ℝ) :
    Sum.elim (fun p : κ × Bool × α ↦ armSign p.2.1 * v p) w ⬝ᵥ Sum.elim u z =
      (∑ k : κ, ((fun a ↦ v (k, true, a)) ⬝ᵥ (fun a ↦ u (k, true, a)) -
        (fun a ↦ v (k, false, a)) ⬝ᵥ (fun a ↦ u (k, false, a)))) + w ⬝ᵥ z := by
  simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, armSign, sub_eq_add_neg,
    Finset.sum_neg_distrib]
private lemma dotProduct_blockDiag {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (c : ι → ℝ) (M : ι → Matrix α α ℝ) (v : ι → α → ℝ) :
    (fun p : ι × α ↦ v p.1 p.2) ⬝ᵥ
      ((Matrix.of fun a b : ι × α ↦ if a.1 = b.1 then c a.1 * M a.1 a.2 b.2 else 0) *ᵥ
        fun p : ι × α ↦ v p.1 p.2) = ∑ i : ι, c i * (v i ⬝ᵥ (M i *ᵥ v i)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Ne.symm h])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma inv_smul_posDef {α : Type*} [Fintype α] [DecidableEq α] {c : ℝ} (hc : c ≠ 0)
    {M : Matrix α α ℝ} (hM : M.PosDef) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hu := isUnit_det_of_posDef hM
  have hs : IsUnit (c • M).det := by
    rw [Matrix.det_smul]; exact ((isUnit_iff_ne_zero.mpr hc).pow _).mul hu
  have hr : (c • M) * (c⁻¹ • M⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv _ hu]
  calc (c • M)⁻¹ = (c • M)⁻¹ * ((c • M) * (c⁻¹ • M⁻¹)) := by rw [hr, Matrix.mul_one]
    _ = c⁻¹ • M⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hs, Matrix.one_mul]
private lemma dotProduct_inv_mulVec_comm {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.PosDef) (u v : α → ℝ) :
    (M⁻¹ *ᵥ u) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ v)) = u ⬝ᵥ (M⁻¹ *ᵥ v) := by
  have hsym : M⁻¹ᵀ = M⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.inv.isHermitian
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef hM), Matrix.one_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
private lemma dotProduct_armSign_inv_smul {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.PosDef) {σ q : ℝ} (hq : q ≠ 0) (w : Bool) (x : α → ℝ) :
    (σ ^ 2 * q) * ((fun a ↦ armSign w * ((q • M)⁻¹ *ᵥ x) a) ⬝ᵥ
      (M *ᵥ fun a ↦ armSign w * ((q • M)⁻¹ *ᵥ x) a)) = (σ ^ 2 / q) * (x ⬝ᵥ (M⁻¹ *ᵥ x)) := by
  change (σ ^ 2 * q) * ((armSign w • ((q • M)⁻¹ *ᵥ x)) ⬝ᵥ
    (M *ᵥ (armSign w • ((q • M)⁻¹ *ᵥ x)))) = _
  rw [inv_smul_posDef hq hM, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, dotProduct_inv_mulVec_comm hM]
  calc _ = armSign w ^ 2 * (σ ^ 2 * q * q⁻¹ * q⁻¹) * (x ⬝ᵥ (M⁻¹ *ᵥ x)) := by ring
    _ = _ := by rw [armSign_sq, one_mul]; field_simp [hq]
private lemma dotProduct_inv_mulVec_of_mulVec_eq {α : Type*} [Fintype α] [DecidableEq α]
    {G : Matrix α α ℝ} (hG : G.PosDef) {x v u : α → ℝ} (heq : G *ᵥ v = u) :
    x ⬝ᵥ v = (G⁻¹ *ᵥ x) ⬝ᵥ u := by
  have hGt : Gᵀ = G := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian
  rw [← heq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGt, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_of_posDef hG), Matrix.one_mulVec]
private lemma tendsto_inv_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    {G : ℕ → Matrix α α ℝ} {G₀ : Matrix α α ℝ} {x : ℕ → α → ℝ} {x₀ : α → ℝ}
    (hG₀ : G₀.PosDef) (hG : Tendsto G atTop (𝓝 G₀)) (hx : Tendsto x atTop (𝓝 x₀)) (a : α) :
    Tendsto (fun n ↦ ((G n)⁻¹ *ᵥ x n) a) atTop (𝓝 ((G₀⁻¹ *ᵥ x₀) a)) :=
  tendsto_finsetSum Finset.univ fun b _ ↦
    ((Continuous.matrix_elem continuous_id a b).continuousAt.tendsto.comp (hG₀.tendsto_inv hG)).mul
      ((continuous_apply b).continuousAt.tendsto.comp hx)
private lemma vecMean_dotProduct_sub {ι γ : Type*} [Fintype ι] [Nonempty ι] [Fintype γ]
    (x : ι → γ → ℝ) (μ Δβ : γ → ℝ) :
    vecMean x ⬝ᵥ Δβ - μ ⬝ᵥ Δβ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (x i - μ) ⬝ᵥ Δβ := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (x i - μ) ⬝ᵥ Δβ =
      ∑ j : γ, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (x i j - μ j) * Δβ j := by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [h1, ← sub_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.sub_apply, vecMean_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_sub]
  field_simp [hne]; rw [mul_sub, Finset.mul_sum]; ring
private lemma augment_dot_sub_ate {γ : Type*} [Fintype γ] (xbar : Option γ → ℝ) (hx : xbar none = 1)
    (θ : Bool → Option γ → ℝ) (c : Bool → ℝ) (h_k : ℝ) (β : Bool → γ → ℝ) (μ : γ → ℝ) :
    xbar ⬝ᵥ (θ true - θ false) - ((c true - c false) + μ ⬝ᵥ (β true - β false)) =
      (xbar ⬝ᵥ (θ true - paramVec (c true + h_k) (β true)) -
        xbar ⬝ᵥ (θ false - paramVec (c false + h_k) (β false))) +
      ((fun j ↦ xbar (some j)) ⬝ᵥ (β true - β false) - μ ⬝ᵥ (β true - β false)) := by
  simp only [dotProduct, Fintype.sum_option, hx, Pi.sub_apply, paramVec_none, paramVec_some,
    one_mul, mul_sub, Finset.sum_sub_distrib]; ring

private lemma oneHotStudyVec_inl' {κ γ : Type*} [DecidableEq κ] (h : κ) (x : γ → ℝ) (k : κ) :
    oneHotStudyVec h x (Sum.inl k) = if h = k then 1 else 0 := rfl
private lemma oneHotStudyVec_inr' {κ γ : Type*} [DecidableEq κ] (h : κ) (x : γ → ℝ) (j : γ) :
    oneHotStudyVec h x (Sum.inr j) = x j := rfl
private lemma oneHotPooledATE_eq' {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) :
    oneHotPooledATE H W X Y = scalarMean fun i : ι ↦ oneHotStudyVec (H i) (X i) ⬝ᵥ
      (oneHotPooledOlsTheta H W X Y true - oneHotPooledOlsTheta H W X Y false) := rfl
private lemma pooledArmSecondMoment_def' {κ γ : Type*} [Fintype κ] (ρ p : κ → ℝ) (μ : κ → γ → ℝ)
    (S : κ → Matrix γ γ ℝ) (w : Bool) : pooledArmSecondMoment ρ p μ S w =
      ∑ k : κ, armStudyWeight ρ p w k • augmentedSecondMomentMatrix (μ k) (S k) := rfl
private lemma aVarAdjustedPooled_def' {κ γ : Type*} [Fintype κ] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] (σ : ℝ) (ρ p : κ → ℝ) (μ : γ → ℝ) (S : Matrix γ γ ℝ) (dβ : γ → ℝ) :
    aVarAdjustedPooled σ ρ p μ S dβ =
      (σ ^ 2 / pooledTreatProb ρ p) * (Sum.elim ρ μ ⬝ᵥ
        ((studyOneHotSecondMoment (armStudyWeight ρ p true) μ S)⁻¹ *ᵥ Sum.elim ρ μ)) +
      (σ ^ 2 / (1 - pooledTreatProb ρ p)) * (Sum.elim ρ μ ⬝ᵥ
        ((studyOneHotSecondMoment (armStudyWeight ρ p false) μ S)⁻¹ *ᵥ Sum.elim ρ μ)) +
      quadForm S dβ := rfl

end ScalarSlutskyAndVariances

/-! ### 2. Measurability, Normal Equations, and Unified Master CLT Reductions -/

namespace MultiStudySample

variable {Ω κ γ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
  [Fintype γ] [DecidableEq γ]

private noncomputable def localXbar (ms : MultiStudySample Ω κ γ P) (k : κ) (n : ℕ) (ω : Ω) :
    Option γ → ℝ := vecMean fun i : {i : Fin n // ms.Hn n ω i = k} ↦ augmentVec (ms.Xn n ω i.1)
private noncomputable def pooledXbar (ms : MultiStudySample Ω κ γ P) (n : ℕ) (ω : Ω) :
    Option γ → ℝ := vecMean fun i : Fin n ↦ augmentVec (ms.Xn n ω i)

private lemma model1Y_apply' (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (β : Bool → γ → ℝ)
    (n : ℕ) (ω : Ω) (i : Fin n) :
    ms.model1Y c β n ω i = c (ms.W i.1 ω) + ms.X i.1 ω ⬝ᵥ β (ms.W i.1 ω) + ms.ε i.1 ω := rfl
private lemma model2Y_apply' (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (h : κ → ℝ)
    (β : Bool → γ → ℝ) (n : ℕ) (ω : Ω) (i : Fin n) :
    ms.model2Y c h β n ω i =
      c (ms.W i.1 ω) + h (ms.H i.1 ω) + ms.X i.1 ω ⬝ᵥ β (ms.W i.1 ω) + ms.ε i.1 ω := rfl
private lemma localArmScore_apply' (ms : MultiStudySample Ω κ γ P) (k : κ) (w : Bool) (n : ℕ)
    (ω : Ω) (a : Option γ) : ms.localArmScore k w n ω a =
      ms.ε n ω * if ms.H n ω = k ∧ ms.W n ω = w then augmentVec (ms.X n ω) a else 0 := rfl
private lemma jointPooledCovMatrix_eq' (ms : MultiStudySample Ω κ γ P) (Δβ : γ → ℝ) :
    ms.jointPooledCovMatrix Δβ = Matrix.fromBlocks (Matrix.of fun (a b : κ × Bool × Option γ) ↦
      if a.1 = b.1 ∧ a.2.1 = b.2.1 then (ms.σ ^ 2 * (ms.ρ a.1 * armProb (ms.p a.1) a.2.1)) *
        augmentedSecondMomentMatrix (ms.μ a.1) (ms.S a.1) a.2.2 b.2.2 else 0) 0 0
      (Matrix.of fun (_ _ : Unit) ↦ quadForm (mixtureCov ms.ρ ms.μ ms.S) Δβ) := rfl
private lemma jointLocalCovMatrix_eq' (ms : MultiStudySample Ω κ γ P) (Δβ : γ → ℝ) :
    ms.jointLocalCovMatrix Δβ = Matrix.fromBlocks (Matrix.of fun (a b : κ × Bool × Option γ) ↦
      if a.1 = b.1 ∧ a.2.1 = b.2.1 then (ms.σ ^ 2 * (ms.ρ a.1 * armProb (ms.p a.1) a.2.1)) *
        augmentedSecondMomentMatrix (ms.μ a.1) (ms.S a.1) a.2.2 b.2.2 else 0) 0 0
      (Matrix.of fun (k l : κ) ↦ if k = l then ms.ρ k * quadForm (ms.S k) Δβ else 0) := rfl
private lemma jointOneHotCovMatrix_eq' (ms : MultiStudySample Ω κ γ P) (μ₀ : γ → ℝ)
    (S₀ : Matrix γ γ ℝ) (Δβ : γ → ℝ) :
    ms.jointOneHotCovMatrix μ₀ S₀ Δβ = Matrix.fromBlocks
      (Matrix.of fun (a b : Bool × (κ ⊕ γ)) ↦ if a.1 = b.1 then
        (ms.σ ^ 2 * armProb (pooledTreatProb ms.ρ ms.p) a.1) *
          studyOneHotSecondMoment (armStudyWeight ms.ρ ms.p a.1) μ₀ S₀ a.2 b.2 else 0) 0 0
      (Matrix.of fun (_ _ : Unit) ↦ quadForm S₀ Δβ) := rfl

private lemma meas_base_h' (ms : MultiStudySample Ω κ γ P) (i : ℕ) (k : κ) :
    MeasurableSet {ω | ms.H i ω = k} := (ms.meas_obs i).fst (MeasurableSet.of_discrete (s := {k}))
private lemma meas_base_w' (ms : MultiStudySample Ω κ γ P) (i : ℕ) (w : Bool) :
    MeasurableSet {ω | ms.W i ω = w} :=
  (ms.meas_obs i).snd.fst (MeasurableSet.of_discrete (s := {w}))
private lemma meas_augment_X (ms : MultiStudySample Ω κ γ P) (i : ℕ) (a : Option γ) :
    Measurable fun ω ↦ augmentVec (ms.X i ω) a := by
  cases a with
  | none => exact measurable_const
  | some j => exact (measurable_pi_apply j).comp (ms.meas_obs i).snd.snd.fst
private lemma meas_oneHot_X (ms : MultiStudySample Ω κ γ P) (i : ℕ) (s : κ ⊕ γ) :
    Measurable fun ω ↦ oneHotStudyVec (ms.H i ω) (ms.X i ω) s := by
  cases s with
  | inl k => exact Measurable.ite (ms.meas_base_h' i k) measurable_const measurable_const
  | inr j => exact (measurable_pi_apply j).comp (ms.meas_obs i).snd.snd.fst
private lemma measurable_card_study (ms : MultiStudySample Ω κ γ P) (k : κ) (n : ℕ) :
    Measurable fun ω ↦ (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ) := by
  rw [show (fun ω ↦ (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ)) =
      fun ω ↦ ∑ i : Fin n, if ms.H i.1 ω = k then (1 : ℝ) else 0 from funext fun ω ↦ by
    simpa using sum_subtype_fin (fun i : Fin n ↦ ms.H i.1 ω = k) (fun _ ↦ (1 : ℝ))]
  exact Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (ms.meas_base_h' i.1 k) measurable_const measurable_const
private lemma measurable_pooledXbar (ms : MultiStudySample Ω κ γ P) (n : ℕ) (a : Option γ) :
    Measurable fun ω ↦ ms.pooledXbar n ω a :=
  (Finset.measurable_sum _ fun i _ ↦ ms.meas_augment_X i.1 a).const_mul _
private lemma measurable_localXbar (ms : MultiStudySample Ω κ γ P) (k : κ) (n : ℕ) (a : Option γ) :
    Measurable fun ω ↦ ms.localXbar k n ω a := by
  rw [show (fun ω ↦ ms.localXbar k n ω a) = fun ω ↦
      (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ)⁻¹ *
        ∑ i : Fin n, if ms.H i.1 ω = k then augmentVec (ms.X i.1 ω) a else 0 from funext fun ω ↦ by
    rw [localXbar, vecMean_apply, sum_subtype_fin (fun i : Fin n ↦ ms.H i.1 ω = k)
      (fun i ↦ augmentVec (ms.X i.1 ω) a)]]
  exact (ms.measurable_card_study k n).inv.mul <| Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (ms.meas_base_h' i.1 k) (ms.meas_augment_X i.1 a) measurable_const
private lemma measurable_inv_mulVec_local {α : Type*} [Fintype α] [DecidableEq α]
    {M : Ω → Matrix α α ℝ} {v : Ω → α → ℝ} (hM : Measurable M) (hv : ∀ a, Measurable (v · a))
    (a : α) : Measurable fun ω ↦ ((M ω)⁻¹ *ᵥ v ω) a :=
  Finset.measurable_sum _ fun b _ ↦
    (Matrix.measurable_apply.comp (TauCeti.measurable_matrix_inv.comp hM)).mul (hv b)
private lemma measurable_pooledRow_gram {α : Type*} (ms : MultiStudySample Ω κ γ P)
    {row : κ → (γ → ℝ) → α → ℝ} (hrow : ∀ i a, Measurable fun ω ↦ row (ms.H i ω) (ms.X i ω) a)
    (w : Bool) (n : ℕ) :
    Measurable fun ω ↦ gramMatrix (Matrix.of fun (i : {i : Fin n // ms.Wn n ω i = w}) a ↦
      row (ms.Hn n ω i.1) (ms.Xn n ω i.1) a) :=
  Matrix.measurable_iff.mpr fun a b ↦ by
    have heq : (fun ω ↦ gramMatrix (Matrix.of fun (i : {i : Fin n // ms.Wn n ω i = w}) c ↦
        row (ms.Hn n ω i.1) (ms.Xn n ω i.1) c) a b) = fun ω ↦ ∑ i : Fin n, if ms.W i.1 ω = w then
          row (ms.H i.1 ω) (ms.X i.1 ω) a * row (ms.H i.1 ω) (ms.X i.1 ω) b else 0 :=
      funext fun ω ↦ by
        simpa only [gramMatrix_apply, Matrix.of_apply] using sum_subtype_fin
          (fun i : Fin n ↦ ms.W i.1 ω = w) (fun i ↦ row (ms.H i.1 ω) (ms.X i.1 ω) a *
            row (ms.H i.1 ω) (ms.X i.1 ω) b)
    rw [heq]; exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite (ms.meas_base_w' i.1 w)
      ((hrow i.1 a).mul (hrow i.1 b)) measurable_const
private lemma measurable_pooledRow_ols {α : Type*} [Fintype α] [DecidableEq α]
    (ms : MultiStudySample Ω κ γ P) {row : κ → (γ → ℝ) → α → ℝ}
    (hrow : ∀ i a, Measurable fun ω ↦ row (ms.H i ω) (ms.X i ω) a) {n : ℕ} {Y : Ω → Fin n → ℝ}
    (hY : ∀ i, Measurable (Y · i)) (w : Bool) :
    Measurable fun ω ↦ multipleOlsEstimate
      (Matrix.of fun (i : {i : Fin n // ms.Wn n ω i = w}) a ↦
        row (ms.Hn n ω i.1) (ms.Xn n ω i.1) a) (pooledArmOutcome (ms.Wn n ω) (Y ω) w) := by
  refine measurable_pi_iff.mpr fun a ↦
    measurable_inv_mulVec_local (ms.measurable_pooledRow_gram hrow w n) (fun b ↦ ?_) a
  rw [show (fun ω ↦ ((Matrix.of fun (i : {i : Fin n // ms.Wn n ω i = w}) c ↦
      row (ms.Hn n ω i.1) (ms.Xn n ω i.1) c)ᵀ *ᵥ pooledArmOutcome (ms.Wn n ω) (Y ω) w) b) =
      fun ω ↦ ∑ i : Fin n, if ms.W i.1 ω = w then row (ms.H i.1 ω) (ms.X i.1 ω) b * Y ω i else 0
    from funext fun ω ↦ by
      simp only [mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        pooledArmOutcome_apply]
      exact sum_subtype_fin (fun i : Fin n ↦ ms.W i.1 ω = w)
        (fun i ↦ row (ms.H i.1 ω) (ms.X i.1 ω) b * Y ω i)]
  exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite (ms.meas_base_w' i.1 w)
    ((hrow i.1 b).mul (hY i)) measurable_const
private lemma measurable_localATE (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (h : κ → ℝ)
    (β : Bool → γ → ℝ) (k : κ) (n : ℕ) :
    Measurable fun ω ↦ localATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k := by
  simp_rw [localATE_def, plugInGFormula_linear_eq_dotProduct, dotProduct, Pi.sub_apply]
  exact Finset.measurable_sum _ fun a _ ↦ (ms.measurable_localXbar k n a).mul
    (((measurable_pi_apply a).comp (ms.measurable_localOlsTheta c h β k true n)).sub
      ((measurable_pi_apply a).comp (ms.measurable_localOlsTheta c h β k false n)))
private lemma measurable_pooledOlsTheta' (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (β : Bool → γ → ℝ) (w : Bool) (n : ℕ) :
    Measurable fun ω ↦ pooledOlsTheta (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) w := by
  simp_rw [pooledOlsTheta_def, ms.model1Y_eq_model2Y_zero]
  exact ms.measurable_pooledRow_ols (row := fun _ x ↦ augmentVec x)
    (fun i a ↦ ms.meas_augment_X i a) (ms.measurable_model2Y c 0 β n) w
private lemma measurable_indStudyInv (ms : MultiStudySample Ω κ γ P) (k : κ) (n : ℕ) (l : κ) :
    Measurable fun ω ↦ if l = k then ((n : ℝ)⁻¹ *
      (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ))⁻¹ else 0 := by
  by_cases hlk : l = k
  · simp only [hlk, ↓reduceIte]; exact ((ms.measurable_card_study k n).const_mul _).inv
  · simp only [hlk, ↓reduceIte]; exact measurable_const
private lemma tendsto_indStudyInv_ae (ms : MultiStudySample Ω κ γ P) (k l : κ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ if l = k then ((n : ℝ)⁻¹ *
      (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ))⁻¹ else 0) atTop
      (𝓝 (if l = k then (ms.ρ k)⁻¹ else 0)) := by
  by_cases hlk : l = k
  · simp only [hlk, ↓reduceIte]
    exact (ms.tendsto_studyProp_ae k).mono fun _ hω ↦ hω.inv₀ (ms.hρ_pos k).ne'
  · simp only [hlk, ↓reduceIte]; exact ae_of_all _ fun _ ↦ tendsto_const_nhds

private lemma pooledRow_normalEq {α : Type*} [Fintype α] [DecidableEq α]
    (ms : MultiStudySample Ω κ γ P) {row : κ → (γ → ℝ) → α → ℝ} {Y : (n : ℕ) → Ω → Fin n → ℝ}
    {θ : α → ℝ} (w : Bool) {n : ℕ} (h1 : 1 ≤ n) {ω : Ω}
    (hY : ∀ i : Fin n, ms.W i.1 ω = w → Y n ω i = row (ms.H i.1 ω) (ms.X i.1 ω) ⬝ᵥ θ + ms.ε i.1 ω)
    (hunit : IsUnit (gramMatrix (Matrix.of fun (i : {i : Fin n // ms.Wn n ω i = w}) a ↦
      row (ms.Hn n ω i.1) (ms.Xn n ω i.1) a)).det) :
    ((n : ℝ)⁻¹ • gramMatrix (Matrix.of fun (i : {i : Fin n // ms.Wn n ω i = w}) a ↦
        row (ms.Hn n ω i.1) (ms.Xn n ω i.1) a)) *ᵥ
      (Real.sqrt n • (multipleOlsEstimate (Matrix.of fun (i : {i : Fin n // ms.Wn n ω i = w}) a ↦
        row (ms.Hn n ω i.1) (ms.Xn n ω i.1) a) (pooledArmOutcome (ms.Wn n ω) (Y n ω) w) - θ)) =
      (Real.sqrt n)⁻¹ • fun a ↦ ∑ i : Fin n,
        ms.ε i.1 ω * if ms.W i.1 ω = w then row (ms.H i.1 ω) (ms.X i.1 ω) a else 0 := by
  let D := Matrix.of fun (i : {i : Fin n // ms.Wn n ω i = w}) a ↦
    row (ms.Hn n ω i.1) (ms.Xn n ω i.1) a
  have hy : pooledArmOutcome (ms.Wn n ω) (Y n ω) w = D *ᵥ θ + fun i ↦ ms.ε i.1.1 ω := by
    ext ⟨i, hi⟩; exact hY i hi
  rw [hy, multipleOlsEstimate_mulVec_add hunit, add_sub_cancel_left, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, mul_comm ((n : ℝ)⁻¹), sqrt_mul_inv_eq_inv_sqrt h1,
    gramMatrix_mulVec_multipleOlsEstimate hunit]
  ext a; simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.of_apply]
  congr 1; rw [sum_subtype_fin (fun i : Fin n ↦ ms.W i.1 ω = w)
    (fun i ↦ row (ms.H i.1 ω) (ms.X i.1 ω) a * ms.ε i.1 ω)]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma localCov_scaled_eq (ms : MultiStudySample Ω κ γ P) (Δβ : γ → ℝ) (k : κ) {n : ℕ}
    (h1 : 1 ≤ n) {ω : Ω} (hne : Nonempty {i : Fin n // ms.Hn n ω i = k}) :
    Real.sqrt n * ((fun j ↦ ms.localXbar k n ω (some j)) ⬝ᵥ Δβ - ms.μ k ⬝ᵥ Δβ) =
      ((n : ℝ)⁻¹ * (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ))⁻¹ *
        ((Real.sqrt n)⁻¹ * ∑ i : Fin n, ms.localCovScore Δβ k i.1 ω) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  change Real.sqrt n * (vecMean (fun i : {i : Fin n // ms.Hn n ω i = k} ↦ ms.X i.1.1 ω) ⬝ᵥ Δβ -
    ms.μ k ⬝ᵥ Δβ) = _
  rw [vecMean_dotProduct_sub, sum_subtype_fin (fun i : Fin n ↦ ms.H i.1 ω = k)
    (fun i ↦ (ms.X i.1 ω - ms.μ k) ⬝ᵥ Δβ), mul_inv, inv_inv]
  calc _ = (Real.sqrt n * (n : ℝ)⁻¹) * (n : ℝ) *
          ((Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ)⁻¹ *
            ∑ i : Fin n, ms.localCovScore Δβ k i.1 ω) := by
          rw [mul_assoc (Real.sqrt n), inv_mul_cancel₀ hnpos.ne', mul_one]; rfl
    _ = _ := by rw [sqrt_mul_inv_eq_inv_sqrt h1]; ring

private lemma pooledCov_scaled_eq (ms : MultiStudySample Ω κ γ P) (Δβ : γ → ℝ) {n : ℕ}
    (h1 : 1 ≤ n) (ω : Ω) :
    Real.sqrt n * ((fun j ↦ ms.pooledXbar n ω (some j)) ⬝ᵥ Δβ - mixtureMean ms.ρ ms.μ ⬝ᵥ Δβ) =
      (Real.sqrt n)⁻¹ * ∑ i : Fin n, ms.pooledCovScore Δβ i.1 ω := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  change Real.sqrt n * (vecMean (ms.Xn n ω) ⬝ᵥ Δβ - mixtureMean ms.ρ ms.μ ⬝ᵥ Δβ) = _
  rw [vecMean_dotProduct_sub, Fintype.card_fin, ← mul_assoc, sqrt_mul_inv_eq_inv_sqrt h1]; rfl

private lemma localATE_scaled_decomp (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (h : κ → ℝ)
    (β : Bool → γ → ℝ) (k : κ) {n : ℕ} (h1 : 1 ≤ n) {ω : Ω}
    (hn : IsLocalFullRank (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)) :
    Real.sqrt n * (localATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k -
      ((c true - c false) + ms.μ k ⬝ᵥ (β true - β false))) =
      (ms.localXbar k n ω ⬝ᵥ (Real.sqrt n • (localOlsTheta (ms.Hn n ω) (ms.Wn n ω)
          (ms.Xn n ω) (ms.model2Y c h β n ω) k true - paramVec (c true + h k) (β true))) -
       ms.localXbar k n ω ⬝ᵥ (Real.sqrt n • (localOlsTheta (ms.Hn n ω) (ms.Wn n ω)
          (ms.Xn n ω) (ms.model2Y c h β n ω) k false - paramVec (c false + h k) (β false)))) +
      ((n : ℝ)⁻¹ * (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ))⁻¹ *
        ((Real.sqrt n)⁻¹ * ∑ i : Fin n, ms.localCovScore (β true - β false) k i.1 ω) := by
  have hne := hn.nonempty_study k
  have hx : ms.localXbar k n ω none = 1 := by
    simp [localXbar, vecMean_apply, (Nat.cast_pos.mpr Fintype.card_pos).ne']
  rw [localATE_def, plugInGFormula_linear_eq_dotProduct]
  change Real.sqrt n * (ms.localXbar k n ω ⬝ᵥ _ - _) = _
  rw [augment_dot_sub_ate (ms.localXbar k n ω) hx _ c (h k) β (ms.μ k), mul_add, mul_sub,
    ← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_smul,
    ms.localCov_scaled_eq (β true - β false) k h1 hne]

private lemma dotProduct_localBlock (ms : MultiStudySample Ω κ γ P) (v : κ → Bool → Option γ → ℝ) :
    (fun p : κ × Bool × Option γ ↦ v p.1 p.2.1 p.2.2) ⬝ᵥ
      ((Matrix.of fun (a b : κ × Bool × Option γ) ↦ if a.1 = b.1 ∧ a.2.1 = b.2.1 then
        (ms.σ ^ 2 * (ms.ρ a.1 * armProb (ms.p a.1) a.2.1)) *
          augmentedSecondMomentMatrix (ms.μ a.1) (ms.S a.1) a.2.2 b.2.2 else 0) *ᵥ
        fun p : κ × Bool × Option γ ↦ v p.1 p.2.1 p.2.2) =
      ∑ k : κ, ∑ w : Bool, (ms.σ ^ 2 * (ms.ρ k * armProb (ms.p k) w)) *
        (v k w ⬝ᵥ (augmentedSecondMomentMatrix (ms.μ k) (ms.S k) *ᵥ v k w)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun w _ ↦
    Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [Ne.symm h])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single w (fun _ _ h ↦ by simp [Ne.symm h])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [and_self, ↓reduceIte]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Master CLT for local-Gram arm estimators paired with covariate-effect score block `g`. -/
private lemma tendstoInDistribution_localArm_block {β' : Type*} [Fintype β'] [DecidableEq β']
    (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (h : κ → ℝ) (β : Bool → γ → ℝ)
    {g : β' → ℕ → Ω → ℝ} {S₂ : Matrix β' β' ℝ}
    (hU : TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ (Real.sqrt n)⁻¹ • ∑ i : Fin n, WithLp.toLp 2 (Sum.elim
        (fun p : κ × Bool × Option γ ↦ ms.localArmScore p.1 p.2.1 i.1 ω p.2.2)
        (fun j : β' ↦ g j i.1 ω)))
      atTop (id : EuclideanSpace ℝ ((κ × Bool × Option γ) ⊕ β') →
        EuclideanSpace ℝ ((κ × Bool × Option γ) ⊕ β')) (fun _ ↦ P)
      (multivariateGaussian 0 (Matrix.fromBlocks (Matrix.of fun (a b : κ × Bool × Option γ) ↦
        if a.1 = b.1 ∧ a.2.1 = b.2.1 then (ms.σ ^ 2 * (ms.ρ a.1 * armProb (ms.p a.1) a.2.1)) *
          augmentedSecondMomentMatrix (ms.μ a.1) (ms.S a.1) a.2.2 b.2.2 else 0) 0 0 S₂)))
    (hM : (Matrix.fromBlocks (Matrix.of fun (a b : κ × Bool × Option γ) ↦
      if a.1 = b.1 ∧ a.2.1 = b.2.1 then (ms.σ ^ 2 * (ms.ρ a.1 * armProb (ms.p a.1) a.2.1)) *
        augmentedSecondMomentMatrix (ms.μ a.1) (ms.S a.1) a.2.2 b.2.2 else 0) 0 0 S₂).PosSemidef)
    {w : κ → Bool → ℕ → Ω → ℝ} {w₀ : κ → Bool → ℝ}
    {x : κ → ℕ → Ω → Option γ → ℝ} {x₀ : κ → Option γ → ℝ}
    {v : ℕ → Ω → β' → ℝ} {v₀ : β' → ℝ} {Z : ℕ → Ω → ℝ} {V : ℝ} (hV0 : 0 ≤ V)
    (hw : ∀ k b n, Measurable (w k b n)) (hx : ∀ k n a, Measurable (x k n · a))
    (hv : ∀ n j, Measurable (v n · j))
    (hw_lim : ∀ k b, ∀ᵐ ω ∂P, Tendsto (fun n ↦ w k b n ω) atTop (𝓝 (w₀ k b)))
    (hx_lim : ∀ k, ∀ᵐ ω ∂P, Tendsto (fun n ↦ x k n ω) atTop (𝓝 (x₀ k)))
    (hv_lim : ∀ j, ∀ᵐ ω ∂P, Tendsto (fun n ↦ v n ω j) atTop (𝓝 (v₀ j)))
    (hZ : ∀ n, AEMeasurable (Z n) P)
    (heq_Z : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Z n ω =
      (∑ k : κ, (w k true n ω * (x k n ω ⬝ᵥ (Real.sqrt n • (localOlsTheta (ms.Hn n ω) (ms.Wn n ω)
          (ms.Xn n ω) (ms.model2Y c h β n ω) k true - paramVec (c true + h k) (β true)))) -
       w k false n ω * (x k n ω ⬝ᵥ (Real.sqrt n • (localOlsTheta (ms.Hn n ω) (ms.Wn n ω)
          (ms.Xn n ω) (ms.model2Y c h β n ω) k false - paramVec (c false + h k) (β false)))))) +
      v n ω ⬝ᵥ fun j : β' ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, g j i.1 ω)
    (hV : (∑ k : κ, ∑ b : Bool, (ms.σ ^ 2 * w₀ k b ^ 2 / (ms.ρ k * armProb (ms.p k) b)) *
        (x₀ k ⬝ᵥ ((augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹ *ᵥ x₀ k))) +
      v₀ ⬝ᵥ (S₂ *ᵥ v₀) = V) :
    TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk V hV0)) := by
  let C : ℕ → Ω → (κ × Bool × Option γ) ⊕ β' → ℝ := fun n ω ↦ Sum.elim
    (fun p ↦ armSign p.2.1 * (w p.1 p.2.1 n ω * (((n : ℝ)⁻¹ • gramMatrix (localArmDesign
      (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) p.1 p.2.1))⁻¹ *ᵥ x p.1 n ω) p.2.2)) (v n ω)
  let c₀ : (κ × Bool × Option γ) ⊕ β' → ℝ := Sum.elim
    (fun p ↦ (armSign p.2.1 * w₀ p.1 p.2.1) * (((ms.ρ p.1 * armProb (ms.p p.1) p.2.1) •
      augmentedSecondMomentMatrix (ms.μ p.1) (ms.S p.1))⁻¹ *ᵥ x₀ p.1) p.2.2) v₀
  have hC_meas (n : ℕ) (s : (κ × Bool × Option γ) ⊕ β') : Measurable (C n · s) := by
    cases s with
    | inl p => exact ((hw p.1 p.2.1 n).mul (measurable_inv_mulVec_local
        ((measurable_const_smul (n : ℝ)⁻¹).comp (ms.measurable_localArmGram p.1 p.2.1 n))
        (hx p.1 n) p.2.2)).const_mul _
    | inr j => exact hv n j
  have hC_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ C n ω) atTop (𝓝 c₀) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun b ↦ hw_lim k b,
      ae_all_iff.mpr hx_lim, ae_all_iff.mpr hv_lim,
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun b ↦ ms.tendsto_localArmGram_ae k b]
      with ω hwl hxl hvl hgram
    refine tendsto_pi_nhds.mpr fun s ↦ ?_
    cases s with
    | inl p =>
      have hAk := (augmentedSecondMomentMatrix_posDef (ms.μ p.1) (ms.hS_posDef p.1)).smul
        (ms.localArmWeight_pos p.1 p.2.1)
      simpa only [C, c₀, Sum.elim_inl, mul_assoc] using (((hwl p.1 p.2.1).mul
        (tendsto_inv_mulVec hAk (hgram p.1 p.2.1) (hxl p.1) p.2.2)).const_mul (armSign p.2.1))
    | inr j => exact hvl j
  have heq : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Z n ω = C n ω ⬝ᵥ
      ((Real.sqrt n)⁻¹ • ∑ i : Fin n, WithLp.toLp 2 (Sum.elim
        (fun p : κ × Bool × Option γ ↦ ms.localArmScore p.1 p.2.1 i.1 ω p.2.2)
        (fun j : β' ↦ g j i.1 ω))).ofLp := by
    filter_upwards [heq_Z, ms.eventually_isLocalFullRank_ae] with ω hZω hfull
    filter_upwards [hZω, hfull, eventually_ge_atTop 1] with n hnZ hn h1
    have harm (k : κ) (b : Bool) := dotProduct_inv_mulVec_of_mulVec_eq
      (((isLocalFullRank_iff_posDef _ _ _).mp hn k b).smul
        (inv_pos.mpr (Nat.cast_pos.mpr (by omega))))
      (ms.localArm_normalEq c h β k b h1 (isUnit_det_of_posDef
        ((isLocalFullRank_iff_posDef _ _ _).mp hn k b))) (x := x k n ω)
    rw [hnZ, ofLp_smul_sum_elim]; dsimp only [C]; rw [dotProduct_localArmSign_elim]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [harm k true, harm k false]; simp only [← smul_eq_mul, ← smul_dotProduct]; rfl
  have hvar : c₀ ⬝ᵥ (Matrix.fromBlocks (Matrix.of fun (a b : κ × Bool × Option γ) ↦
      if a.1 = b.1 ∧ a.2.1 = b.2.1 then (ms.σ ^ 2 * (ms.ρ a.1 * armProb (ms.p a.1) a.2.1)) *
        augmentedSecondMomentMatrix (ms.μ a.1) (ms.S a.1) a.2.2 b.2.2 else 0) 0 0 S₂ *ᵥ c₀) =
      V := by
    rw [← hV, dotProduct_fromBlocks_diag, ms.dotProduct_localBlock (v := fun k b a ↦
      (armSign b * w₀ k b) * (((ms.ρ k * armProb (ms.p k) b) •
        augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹ *ᵥ x₀ k) a)]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hsc := dotProduct_armSign_inv_smul (augmentedSecondMomentMatrix_posDef (ms.μ k)
      (ms.hS_posDef k)) (σ := ms.σ) (ms.localArmWeight_pos k b).ne' b (x₀ k)
    have hvec : (fun a ↦ (armSign b * w₀ k b) * (((ms.ρ k * armProb (ms.p k) b) •
        augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹ *ᵥ x₀ k) a) =
        w₀ k b • fun a ↦ armSign b * (((ms.ρ k * armProb (ms.p k) b) •
          augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹ *ᵥ x₀ k) a := by
      ext a; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hvec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    calc _ = w₀ k b ^ 2 * ((ms.σ ^ 2 * (ms.ρ k * armProb (ms.p k) b)) *
          ((fun a ↦ armSign b * (((ms.ρ k * armProb (ms.p k) b) •
            augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹ *ᵥ x₀ k) a) ⬝ᵥ
          (_ *ᵥ fun a ↦ armSign b * (((ms.ρ k * armProb (ms.p k) b) •
            augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹ *ᵥ x₀ k) a))) := by ring
      _ = _ := by rw [hsc]; ring
  exact tendstoInDistribution_dotProduct_of_tendsto_ae hM hU hC_meas hC_lim hZ heq hvar

/-- Master CLT for pooled-OLS-parameter estimators (`pooledATE` and `fedLocalATE_pooled`). -/
private lemma tendstoInDistribution_pooledArm_block {β' : Type*} [Fintype β'] [DecidableEq β']
    (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (β : Bool → γ → ℝ)
    {g : β' → ℕ → Ω → ℝ} {S₂ : Matrix β' β' ℝ}
    (hU : TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ (Real.sqrt n)⁻¹ • ∑ i : Fin n, WithLp.toLp 2 (Sum.elim
        (fun p : κ × Bool × Option γ ↦ ms.localArmScore p.1 p.2.1 i.1 ω p.2.2)
        (fun j : β' ↦ g j i.1 ω)))
      atTop (id : EuclideanSpace ℝ ((κ × Bool × Option γ) ⊕ β') →
        EuclideanSpace ℝ ((κ × Bool × Option γ) ⊕ β')) (fun _ ↦ P)
      (multivariateGaussian 0 (Matrix.fromBlocks (Matrix.of fun (a b : κ × Bool × Option γ) ↦
        if a.1 = b.1 ∧ a.2.1 = b.2.1 then (ms.σ ^ 2 * (ms.ρ a.1 * armProb (ms.p a.1) a.2.1)) *
          augmentedSecondMomentMatrix (ms.μ a.1) (ms.S a.1) a.2.2 b.2.2 else 0) 0 0 S₂)))
    (hM : (Matrix.fromBlocks (Matrix.of fun (a b : κ × Bool × Option γ) ↦
      if a.1 = b.1 ∧ a.2.1 = b.2.1 then (ms.σ ^ 2 * (ms.ρ a.1 * armProb (ms.p a.1) a.2.1)) *
        augmentedSecondMomentMatrix (ms.μ a.1) (ms.S a.1) a.2.2 b.2.2 else 0) 0 0 S₂).PosSemidef)
    {x : ℕ → Ω → Option γ → ℝ} {x₀ : Option γ → ℝ} {v : ℕ → Ω → β' → ℝ} {v₀ : β' → ℝ}
    {Z : ℕ → Ω → ℝ} {V : ℝ} (hV0 : 0 ≤ V)
    (hx : ∀ n a, Measurable (x n · a)) (hv : ∀ n j, Measurable (v n · j))
    (hx_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ x n ω) atTop (𝓝 x₀))
    (hv_lim : ∀ j, ∀ᵐ ω ∂P, Tendsto (fun n ↦ v n ω j) atTop (𝓝 (v₀ j)))
    (hZ : ∀ n, AEMeasurable (Z n) P)
    (heq_Z : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Z n ω =
      (x n ω ⬝ᵥ (Real.sqrt n • (pooledOlsTheta (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) true -
          paramVec (c true) (β true))) -
       x n ω ⬝ᵥ (Real.sqrt n • (pooledOlsTheta (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) false -
          paramVec (c false) (β false)))) +
      v n ω ⬝ᵥ fun j : β' ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, g j i.1 ω)
    (hV : (∑ b : Bool, (ms.σ ^ 2 / armProb (pooledTreatProb ms.ρ ms.p) b) *
        (x₀ ⬝ᵥ ((pooledArmSecondMoment ms.ρ ms.p ms.μ ms.S b)⁻¹ *ᵥ x₀))) +
      v₀ ⬝ᵥ (S₂ *ᵥ v₀) = V) :
    TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (NNReal.mk V hV0)) := by
  let C : ℕ → Ω → (κ × Bool × Option γ) ⊕ β' → ℝ := fun n ω ↦ Sum.elim
    (fun p ↦ armSign p.2.1 * (((n : ℝ)⁻¹ •
      gramMatrix (pooledArmDesign (ms.Wn n ω) (ms.Xn n ω) p.2.1))⁻¹ *ᵥ x n ω) p.2.2) (v n ω)
  let c₀ : (κ × Bool × Option γ) ⊕ β' → ℝ := Sum.elim
    (fun p ↦ armSign p.2.1 * ((armProb (pooledTreatProb ms.ρ ms.p) p.2.1 •
      pooledArmSecondMoment ms.ρ ms.p ms.μ ms.S p.2.1)⁻¹ *ᵥ x₀) p.2.2) v₀
  have hC_meas (n : ℕ) (s : (κ × Bool × Option γ) ⊕ β') : Measurable (C n · s) := by
    cases s with
    | inl p => exact (measurable_inv_mulVec_local ((measurable_const_smul (n : ℝ)⁻¹).comp
        (ms.measurable_pooledRow_gram (row := fun _ x ↦ augmentVec x)
          (fun i a ↦ ms.meas_augment_X i a) p.2.1 n)) (hx n) p.2.2).const_mul _
    | inr j => exact hv n j
  have hC_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ C n ω) atTop (𝓝 c₀) := by
    filter_upwards [hx_lim, ae_all_iff.mpr hv_lim,
      ae_all_iff.mpr fun w ↦ ms.tendsto_pooledArmGram_ae w] with ω hxl hvl hgram
    refine tendsto_pi_nhds.mpr fun s ↦ ?_
    cases s with
    | inl p =>
      have hAw := (pooledArmSecondMoment_posDef ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one ms.μ
        ms.hS_posDef p.2.1).smul (ms.armProb_pooled_pos p.2.1)
      exact (tendsto_inv_mulVec hAw (hgram p.2.1) hxl p.2.2).const_mul _
    | inr j => exact hvl j
  have heq : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, Z n ω = C n ω ⬝ᵥ
      ((Real.sqrt n)⁻¹ • ∑ i : Fin n, WithLp.toLp 2 (Sum.elim
        (fun p : κ × Bool × Option γ ↦ ms.localArmScore p.1 p.2.1 i.1 ω p.2.2)
        (fun j : β' ↦ g j i.1 ω))).ofLp := by
    filter_upwards [heq_Z, ms.eventually_isFederatedFullRank_ae] with ω hZω hfull
    filter_upwards [hZω, hfull, eventually_ge_atTop 1] with n hnZ hn h1
    have harm (w : Bool) : x n ω ⬝ᵥ (Real.sqrt n • (pooledOlsTheta (ms.Wn n ω) (ms.Xn n ω)
        (ms.model1Y c β n ω) w - paramVec (c w) (β w))) =
        ∑ k : κ, (((n : ℝ)⁻¹ • gramMatrix (pooledArmDesign (ms.Wn n ω) (ms.Xn n ω) w))⁻¹ *ᵥ
          x n ω) ⬝ᵥ ((Real.sqrt n)⁻¹ • fun a ↦ ∑ i : Fin n, ms.localArmScore k w i.1 ω a) := by
      have hne := ms.pooledRow_normalEq (row := fun _ x ↦ augmentVec x) (Y := ms.model1Y c β)
        (θ := paramVec (c w) (β w)) w h1
        (fun i hi ↦ by simp [ms.model1Y_apply', dotProduct_augmentVec_paramVec, hi])
        (isUnit_det_of_posDef ((isFederatedFullRank_iff_posDef _ _).mp hn w))
      have hsum : ((Real.sqrt n)⁻¹ • fun a ↦ ∑ i : Fin n, ms.ε i.1 ω * if ms.W i.1 ω = w then
          augmentVec (ms.X i.1 ω) a else 0) = (Real.sqrt n)⁻¹ • fun a ↦
          ∑ k : κ, ∑ i : Fin n, ms.localArmScore k w i.1 ω a := by
        ext a; simp only [Pi.smul_apply, smul_eq_mul]; congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (ms.H i.1 ω)
          (fun _ _ h ↦ by simp [ms.localArmScore_apply', Ne.symm h])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [ms.localArmScore_apply']
      rw [hsum] at hne
      have hd := dotProduct_inv_mulVec_of_mulVec_eq
        (((isFederatedFullRank_iff_posDef _ _).mp hn w).smul
          (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))) hne (x := x n ω)
      rw [pooledOlsTheta_def, pooledArmDesign_def, hd]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]; rfl
    rw [hnZ, ofLp_smul_sum_elim]; dsimp only [C]
    rw [dotProduct_localArmSign_elim, harm true, harm false, ← Finset.sum_sub_distrib]; rfl
  have hvar : c₀ ⬝ᵥ (Matrix.fromBlocks (Matrix.of fun (a b : κ × Bool × Option γ) ↦
      if a.1 = b.1 ∧ a.2.1 = b.2.1 then (ms.σ ^ 2 * (ms.ρ a.1 * armProb (ms.p a.1) a.2.1)) *
        augmentedSecondMomentMatrix (ms.μ a.1) (ms.S a.1) a.2.2 b.2.2 else 0) 0 0 S₂ *ᵥ c₀) =
      V := by
    rw [← hV, dotProduct_fromBlocks_diag, ms.dotProduct_localBlock (v := fun _ w a ↦ armSign w *
      ((armProb (pooledTreatProb ms.ρ ms.p) w •
        pooledArmSecondMoment ms.ρ ms.p ms.μ ms.S w)⁻¹ *ᵥ x₀) a), Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hAw := pooledArmSecondMoment_posDef ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one ms.μ
      ms.hS_posDef w
    have hpw := (ms.armProb_pooled_pos w).ne'
    set u := (armProb (pooledTreatProb ms.ρ ms.p) w •
      pooledArmSecondMoment ms.ρ ms.p ms.μ ms.S w)⁻¹ *ᵥ x₀
    have hstep (k : κ) : (ms.σ ^ 2 * (ms.ρ k * armProb (ms.p k) w)) * ((fun a ↦ armSign w * u a) ⬝ᵥ
        (augmentedSecondMomentMatrix (ms.μ k) (ms.S k) *ᵥ fun a ↦ armSign w * u a)) =
        (ms.σ ^ 2 * armProb (pooledTreatProb ms.ρ ms.p) w) * (u ⬝ᵥ ((armStudyWeight ms.ρ ms.p w k •
          augmentedSecondMomentMatrix (ms.μ k) (ms.S k)) *ᵥ u)) := by
      change _ * ((armSign w • u) ⬝ᵥ (_ *ᵥ (armSign w • u))) = _
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, Matrix.smul_mulVec, dotProduct_smul]
      simp only [smul_eq_mul, armStudyWeight_def]
      calc _ = armSign w ^ 2 * (ms.σ ^ 2 * (ms.ρ k * armProb (ms.p k) w)) *
              (u ⬝ᵥ (augmentedSecondMomentMatrix (ms.μ k) (ms.S k) *ᵥ u)) := by ring
        _ = _ := by rw [armSign_sq, one_mul]; field_simp [hpw]
    simp_rw [hstep, ← Finset.mul_sum, ← dotProduct_sum, ← Matrix.sum_mulVec]
    change (ms.σ ^ 2 * armProb (pooledTreatProb ms.ρ ms.p) w) *
      (u ⬝ᵥ (pooledArmSecondMoment ms.ρ ms.p ms.μ ms.S w *ᵥ u)) = _
    dsimp only [u]
    rw [inv_smul_posDef hpw hAw, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_inv_mulVec_comm hAw]; field_simp [hpw]
  exact tendstoInDistribution_dotProduct_of_tendsto_ae hM hU hC_meas hC_lim hZ heq hvar

/-! ### 3. Local, Meta-SW, Meta-Weighted, and Meta-IVW ATE CLTs -/

/-- **Local ATE CLT ($\sqrt{n}$-scaled, `eq:avar_local`, `appendix.tex:386-417`)** under Model (2):
$\sqrt{n}(\hat\tau_k - \tau_k) \xrightarrow{d} \mathcal{N}(0, \rho_k^{-1} V_{\mathrm{local},k})$. -/
theorem tendstoInDistribution_localATE (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (h : κ → ℝ)
    (β : Bool → γ → ℝ) (k : κ) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (localATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k -
          ((c true - c false) + ms.μ k ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk ((ms.ρ k)⁻¹ * aVarLocal ms.σ (ms.p k) (ms.S k) (β true - β false))
        (mul_nonneg (inv_nonneg.mpr (ms.hρ_pos k).le)
          (aVarLocal_nonneg ms.σ (ms.hp_pos k) (ms.hp_lt_one k)
            (ms.hS_posDef k).posSemidef _)))) := by
  obtain ⟨hU, hM⟩ := ms.tendstoInDistribution_jointLocalScoresAndLocalCov (β true - β false)
  rw [ms.jointLocalCovMatrix_eq'] at hU hM
  refine ms.tendstoInDistribution_localArm_block c h β (g := ms.localCovScore (β true - β false))
    hU hM _ (w := fun l _ _ _ ↦ if l = k then 1 else 0) (w₀ := fun l _ ↦ if l = k then 1 else 0)
    (x := ms.localXbar) (x₀ := fun l ↦ augmentVec (ms.μ l))
    (v := fun n ω l ↦ if l = k then ((n : ℝ)⁻¹ *
      (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ))⁻¹ else 0)
    (v₀ := fun l ↦ if l = k then (ms.ρ k)⁻¹ else 0) (fun _ _ _ ↦ measurable_const)
    ms.measurable_localXbar (ms.measurable_indStudyInv k)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ tendsto_const_nhds) ms.tendsto_localSampleMean_ae
    (ms.tendsto_indStudyInv_ae k)
    (fun n ↦ ((ms.measurable_localATE c h β k n).sub measurable_const).const_mul _ |>.aemeasurable)
    ?_ ?_
  · filter_upwards [ms.eventually_isLocalFullRank_ae] with ω hfull
    filter_upwards [hfull, eventually_ge_atTop 1] with n hn h1
    rw [ms.localATE_scaled_decomp c h β k h1 hn]; simp [dotProduct]
  · rw [Finset.sum_eq_single k (fun l _ hne ↦ by simp [hne])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [↓reduceIte, one_pow, mul_one,
      dotProduct_augmentedSecondMomentMatrix_inv_self _ (ms.hS_posDef k), Fintype.sum_bool,
      armProb_true, armProb_false, aVarLocal_def]
    simp only [dotProduct, mulVec, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hρ := (ms.hρ_pos k).ne'; have h1 := (ms.hp_pos k).ne'
    have h2 := (sub_pos.mpr (ms.hp_lt_one k)).ne'; field_simp [hρ, h1, h2]; ring

/-- **Local ATE study-size-scaled CLT (`eq:avar_local`, `appendix.tex:416`)** under Model (2):
$\sqrt{n_k}(\hat\tau_k - \tau_k) \xrightarrow{d} \mathcal{N}(0, V_{\mathrm{local},k})$. -/
theorem tendstoInDistribution_localATE_studyScaled (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (h : κ → ℝ) (β : Bool → γ → ℝ) (k : κ) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        Real.sqrt (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ) *
        (localATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k -
          ((c true - c false) + ms.μ k ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (aVarLocal ms.σ (ms.p k) (ms.S k) (β true - β false))
        (aVarLocal_nonneg ms.σ (ms.hp_pos k) (ms.hp_lt_one k) (ms.hS_posDef k).posSemidef _))) := by
  refine tid_gaussian_congr (tendstoInDistribution_mul_of_tendsto_ae
    (ms.tendstoInDistribution_localATE c h β k)
    (r := fun n ω ↦ Real.sqrt ((n : ℝ)⁻¹ * (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ)))
    (r₀ := Real.sqrt (ms.ρ k))
    (fun n ↦ Real.continuous_sqrt.measurable.comp ((ms.measurable_card_study k n).const_mul _))
    ((ms.tendsto_studyProp_ae k).mono fun _ hω ↦ Real.continuous_sqrt.continuousAt.tendsto.comp hω)
    (fun n ↦ ((Real.continuous_sqrt.measurable.comp (ms.measurable_card_study k n)).mul
      ((ms.measurable_localATE c h β k n).sub measurable_const)).aemeasurable)
    (ae_of_all _ fun ω ↦ by
      filter_upwards [eventually_ge_atTop 1] with n h1
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr hnpos.le) (Nat.cast_nonneg _)),
        mul_comm ((n : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ hnpos.ne', mul_one]; rfl)) rfl ?_
  change Real.sqrt (ms.ρ k) ^ 2 * ((ms.ρ k)⁻¹ * _) = _
  rw [Real.sq_sqrt (ms.hρ_pos k).le, ← mul_assoc, mul_inv_cancel₀ (ms.hρ_pos k).ne', one_mul]

/-- **Meta-SW ATE CLT (`appendix.tex:484-490, 707-721`, `prop:meta_study_effects_intercepts`)**
under Model (2) with arbitrary heterogeneous `(μ_k, S_k, p_k)` and study effects `h`. -/
theorem tendstoInDistribution_metaSWATE (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ) (h : κ → ℝ)
    (β : Bool → γ → ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (metaSWATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) -
          ((c true - c false) + mixtureMean ms.ρ ms.μ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (aVarMetaSW ms.σ ms.ρ ms.p (mixtureCov ms.ρ ms.μ ms.S)
          (β true - β false))
        (aVarMetaSW_nonneg ms.σ ms.hρ_pos ms.hp_pos ms.hp_lt_one
          (mixtureCov_posDef ms.hρ_pos ms.μ ms.hS_posDef).posSemidef _))) := by
  let Δβ := β true - β false
  obtain ⟨hU, hM⟩ := ms.tendstoInDistribution_jointLocalScoresAndPooledCov Δβ
  rw [ms.jointPooledCovMatrix_eq'] at hU hM
  refine ms.tendstoInDistribution_localArm_block c h β (g := fun _ ↦ ms.pooledCovScore Δβ) hU hM _
    (w := fun k _ n ω ↦ (n : ℝ)⁻¹ * (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ))
    (w₀ := fun k _ ↦ ms.ρ k) (x := ms.localXbar) (x₀ := fun k ↦ augmentVec (ms.μ k))
    (v := fun _ _ _ ↦ 1) (v₀ := fun _ ↦ 1) (fun k _ n ↦ (ms.measurable_card_study k n).const_mul _)
    ms.measurable_localXbar (fun _ _ ↦ measurable_const) (fun k _ ↦ ms.tendsto_studyProp_ae k)
    ms.tendsto_localSampleMean_ae (fun _ ↦ ae_of_all _ fun _ ↦ tendsto_const_nhds)
    (fun n ↦ (((Finset.measurable_sum _ fun k _ ↦ ((ms.measurable_card_study k n).div
      measurable_const).mul (ms.measurable_localATE c h β k n)).sub
      measurable_const).const_mul _).aemeasurable) ?_ ?_
  · filter_upwards [ms.eventually_isLocalFullRank_ae] with ω hfull
    filter_upwards [hfull, eventually_ge_atTop 1] with n hn h1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_k : ∑ k : κ, (n : ℝ)⁻¹ * (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ) = 1 := by
      rw [← Finset.mul_sum, ← card_univ_eq_sum_study (ms.Hn n ω), Fintype.card_fin,
        inv_mul_cancel₀ hnpos.ne']
    have hXsum : ∑ k : κ, ((n : ℝ)⁻¹ * (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ)) *
        ((fun j ↦ ms.localXbar k n ω (some j)) ⬝ᵥ Δβ) =
        (fun j ↦ ms.pooledXbar n ω (some j)) ⬝ᵥ Δβ := by
      have hterm (k : κ) : ((n : ℝ)⁻¹ * (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ)) *
          ((fun j ↦ ms.localXbar k n ω (some j)) ⬝ᵥ Δβ) =
          (n : ℝ)⁻¹ * ∑ i : {i : Fin n // ms.Hn n ω i = k}, ms.X i.1.1 ω ⬝ᵥ Δβ := by
        have hnk : (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ) ≠ 0 := by
          have := hn.nonempty_study k; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp only [localXbar, vecMean_apply, augmentVec_some, dotProduct, Finset.mul_sum,
          Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by field_simp [hnk]
      simp_rw [hterm, ← Finset.mul_sum,
        ← sum_univ_eq_sum_study (ms.Hn n ω) (fun i ↦ ms.X i.1 ω ⬝ᵥ Δβ)]
      simp only [pooledXbar, vecMean_apply, augmentVec_some, dotProduct, Fintype.card_fin,
        Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hloc (k : κ) : localATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k =
        (ms.localXbar k n ω ⬝ᵥ (localOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)
            (ms.model2Y c h β n ω) k true - paramVec (c true + h k) (β true)) -
         ms.localXbar k n ω ⬝ᵥ (localOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)
            (ms.model2Y c h β n ω) k false - paramVec (c false + h k) (β false))) +
        ((c true - c false) + (fun j ↦ ms.localXbar k n ω (some j)) ⬝ᵥ Δβ) := by
      have hnk : (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ) ≠ 0 := by
        have := hn.nonempty_study k; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have ha := augment_dot_sub_ate (ms.localXbar k n ω) (by simp [localXbar, vecMean_apply, hnk])
        (localOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k) c (h k) β 0
      rw [localATE_def, plugInGFormula_linear_eq_dotProduct]; change ms.localXbar k n ω ⬝ᵥ _ = _
      simp only [zero_dotProduct, add_zero, sub_zero] at ha; linarith
    have hlhs : ∑ k : κ, ((n : ℝ)⁻¹ * (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ)) *
        localATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k =
        (∑ k : κ, ((n : ℝ)⁻¹ * (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ)) *
          (ms.localXbar k n ω ⬝ᵥ (localOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)
              (ms.model2Y c h β n ω) k true - paramVec (c true + h k) (β true)) -
           ms.localXbar k n ω ⬝ᵥ (localOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)
              (ms.model2Y c h β n ω) k false - paramVec (c false + h k) (β false)))) +
        ((c true - c false) + (fun j ↦ ms.pooledXbar n ω (some j)) ⬝ᵥ Δβ) := by
      simp_rw [hloc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_k, one_mul, hXsum]
    simp_rw [dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, Fintype.sum_unique, one_mul, ← ms.pooledCov_scaled_eq Δβ h1 ω,
      metaSWATE_def, Fintype.card_fin, div_eq_inv_mul, hlhs]
    rw [show ∀ a b d e : ℝ, a + (b + d) - (b + e) = a + (d - e) by intros; ring,
      mul_add, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · simp_rw [dotProduct_augmentedSecondMomentMatrix_inv_self _ (ms.hS_posDef _), mul_one,
      Fintype.sum_bool, armProb_true, armProb_false]
    rw [aVarMetaSW_def]; simp only [dotProduct, mulVec, Fintype.sum_unique, Matrix.of_apply,
      one_mul, mul_one]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hρ := (ms.hρ_pos k).ne'; have h1 := (ms.hp_pos k).ne'
    have h2 := (sub_pos.mpr (ms.hp_lt_one k)).ne'; field_simp [hρ, h1, h2]; ring

/-- **Homogeneous Meta-SW ATE CLT** under Model (2) with $X \perp\!\!\!\perp H$. -/
theorem tendstoInDistribution_metaSWATE_homog (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (h : κ → ℝ) (β : Bool → γ → ℝ) {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (metaSWATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) -
          ((c true - c false) + μ₀ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (aVarMetaSW ms.σ ms.ρ ms.p S₀ (β true - β false))
        (aVarMetaSW_nonneg ms.σ ms.hρ_pos ms.hp_pos ms.hp_lt_one
          (hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)).posSemidef _))) :=
  tid_gaussian_congr (ms.tendstoInDistribution_metaSWATE c h β)
    (by simp only [mixtureMean_const ms.hρ_sum hμ]) (by rw [mixtureCov_const ms.hρ_sum hμ hS])

/-- **Weighted Meta-Analysis ATE CLT (`prop:meta_study_effects_intercepts`)** under Model (2) with
$X \perp\!\!\!\perp H$: for a.s.-convergent weights `u n → u₀` summing to `1` eventually a.s.,
$\sqrt{n}(\sum_k u_{n,k}\hat\tau_k - \tau) \xrightarrow{d}
\mathcal{N}(0, \sum_k u_{0,k}^2 \rho_k^{-1} V_{\mathrm{local},k})$. -/
theorem tendstoInDistribution_metaWeightedATE_homog (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (h : κ → ℝ) (β : Bool → γ → ℝ) {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀)
    {u : ℕ → Ω → κ → ℝ} {u₀ : κ → ℝ} (hu : ∀ n k, Measurable (u n · k))
    (hu_sum : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∑ k : κ, u n ω k = 1)
    (hu_lim : ∀ k, ∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω k) atTop (𝓝 (u₀ k))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (metaWeightedATE (u n ω)
            (fun k ↦ localATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k) -
          ((c true - c false) + μ₀ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk
        (∑ k : κ, u₀ k ^ 2 * (ms.ρ k)⁻¹ * aVarLocal ms.σ (ms.p k) S₀ (β true - β false))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
          (inv_nonneg.mpr (ms.hρ_pos k).le)) (aVarLocal_nonneg ms.σ (ms.hp_pos k) (ms.hp_lt_one k)
            (hS (Classical.arbitrary κ) ▸
              ms.hS_posDef (Classical.arbitrary κ)).posSemidef _)))) := by
  let Δβ := β true - β false
  obtain ⟨hU, hM⟩ := ms.tendstoInDistribution_jointLocalScoresAndLocalCov Δβ
  rw [ms.jointLocalCovMatrix_eq'] at hU hM
  refine ms.tendstoInDistribution_localArm_block c h β (g := ms.localCovScore Δβ) hU hM _
    (w := fun k _ n ω ↦ u n ω k) (w₀ := fun k _ ↦ u₀ k)
    (x := ms.localXbar) (x₀ := fun k ↦ augmentVec (ms.μ k))
    (v := fun n ω k ↦ u n ω k * ((n : ℝ)⁻¹ *
      (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ))⁻¹)
    (v₀ := fun k ↦ u₀ k * (ms.ρ k)⁻¹) (fun k _ n ↦ hu n k) ms.measurable_localXbar
    (fun n k ↦ (hu n k).mul ((ms.measurable_card_study k n).const_mul _).inv)
    (fun k _ ↦ hu_lim k) ms.tendsto_localSampleMean_ae
    (fun k ↦ by
      filter_upwards [hu_lim k, ms.tendsto_studyProp_ae k] with ω hl hp
      exact hl.mul (hp.inv₀ (ms.hρ_pos k).ne'))
    (fun n ↦ (((Finset.measurable_sum _ fun k _ ↦ (hu n k).mul
      (ms.measurable_localATE c h β k n)).sub measurable_const).const_mul _).aemeasurable) ?_ ?_
  · filter_upwards [hu_sum, ms.eventually_isLocalFullRank_ae] with ω hsum hfull
    filter_upwards [hsum, hfull, eventually_ge_atTop 1] with n hnsum hn h1
    set τ := (c true - c false) + μ₀ ⬝ᵥ Δβ
    have hsub : Real.sqrt n * (metaWeightedATE (u n ω) (fun k ↦ localATE (ms.Hn n ω) (ms.Wn n ω)
        (ms.Xn n ω) (ms.model2Y c h β n ω) k) - τ) = ∑ k : κ, u n ω k * (Real.sqrt n *
          (localATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k -
            ((c true - c false) + ms.μ k ⬝ᵥ Δβ))) := by
      rw [metaWeightedATE_def, ← one_mul τ, ← hnsum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [τ, hμ k]; ring
    rw [hsub]; dsimp only [Δβ]
    simp_rw [ms.localATE_scaled_decomp c h β _ h1 hn, mul_add, Finset.sum_add_distrib,
      mul_sub, dotProduct, mul_assoc]
  · simp_rw [dotProduct_augmentedSecondMomentMatrix_inv_self _ (ms.hS_posDef _), mul_one,
      Fintype.sum_bool, armProb_true, armProb_false]
    simp only [dotProduct, mulVec, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [hS k, aVarLocal_def]
    have hρ := (ms.hρ_pos k).ne'; have h1 := (ms.hp_pos k).ne'
    have h2 := (sub_pos.mpr (ms.hp_lt_one k)).ne'; field_simp [hρ, h1, h2]; ring

/-- **Meta-IVW ATE CLT (`appendix.tex:492-499`, `prop:meta_study_effects_intercepts`)** under
Model (2) with $X \perp\!\!\!\perp H$ and `0 < σ`. -/
theorem tendstoInDistribution_metaIVWATE_homog (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (h : κ → ℝ) (β : Bool → γ → ℝ) (hσ : 0 < ms.σ) {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (metaIVWATE (fun k ↦ (ms.ρ k)⁻¹ * aVarLocal ms.σ (ms.p k) S₀ (β true - β false))
            (fun k ↦ localATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) k) -
          ((c true - c false) + μ₀ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (aVarMetaIVW ms.σ ms.ρ ms.p S₀ (β true - β false))
        (aVarMetaIVW_nonneg ms.σ ms.hρ_pos ms.hp_pos ms.hp_lt_one
          (hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)).posSemidef _))) := by
  let Δβ := β true - β false
  have hS₀ : S₀.PosDef := hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)
  let v (k : κ) : ℝ := (ms.ρ k)⁻¹ * aVarLocal ms.σ (ms.p k) S₀ Δβ
  have hv_pos (k : κ) : 0 < v k := mul_pos (inv_pos.mpr (ms.hρ_pos k)) <|
    add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_pos hσ) (mul_pos (ms.hp_pos k)
      (sub_pos.mpr (ms.hp_lt_one k)))) (quadForm_nonneg hS₀.posSemidef Δβ)
  have hS_pos : 0 < ∑ k : κ, (v k)⁻¹ :=
    Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hv_pos k)) Finset.univ_nonempty
  let u₀ (k : κ) : ℝ := (v k)⁻¹ / ∑ l : κ, (v l)⁻¹
  refine tid_gaussian_congr (ms.tendstoInDistribution_metaWeightedATE_homog c h β hμ hS
    (u := fun _ _ ↦ u₀) (u₀ := u₀) (fun _ _ ↦ measurable_const)
    (ae_of_all _ fun _ ↦ Eventually.of_forall fun _ ↦ by
      rw [← Finset.sum_div, div_self hS_pos.ne'])
    (fun _ ↦ ae_of_all _ fun _ ↦ tendsto_const_nhds)) ?_ ?_
  · ext n ω; congr 2; rw [metaWeightedATE_def, metaIVWATE_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp [u₀]; ring
  · have hterm (k : κ) : u₀ k ^ 2 * (ms.ρ k)⁻¹ * aVarLocal ms.σ (ms.p k) S₀ Δβ =
        (v k)⁻¹ / (∑ l : κ, (v l)⁻¹) ^ 2 := by
      have hvk := (hv_pos k).ne'; dsimp [u₀, v]; field_simp [hvk, hS_pos.ne']
    have hsum_v : ∑ k : κ, (v k)⁻¹ = ∑ k : κ, ms.ρ k / aVarLocal ms.σ (ms.p k) S₀ Δβ :=
      Finset.sum_congr rfl fun k _ ↦ by simp [v, div_eq_mul_inv, mul_comm]
    change ∑ k : κ, u₀ k ^ 2 * (ms.ρ k)⁻¹ * aVarLocal ms.σ (ms.p k) S₀ Δβ = _
    simp_rw [hterm, ← Finset.sum_div, sq, div_mul_eq_div_div, div_self hS_pos.ne', one_div,
      hsum_v, aVarMetaIVW_def]; rfl

/-! ### 4. Pooled, One-Shot IVW, and One-Shot SW ATE CLTs -/

/-- **Pooled ATE CLT under general covariate shift (`eq:asymp_ols`, `appendix.tex:428-437,
723-725`)** under Model (1). -/
theorem tendstoInDistribution_pooledATE (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (β : Bool → γ → ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (pooledATE (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) -
          ((c true - c false) + mixtureMean ms.ρ ms.μ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (aVarPooledHetero ms.σ ms.ρ ms.p ms.μ ms.S (β true - β false))
        (aVarPooledHetero_nonneg ms.σ ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one ms.μ
          ms.hS_posDef _))) := by
  let Δβ := β true - β false
  obtain ⟨hU, hM⟩ := ms.tendstoInDistribution_jointLocalScoresAndPooledCov Δβ
  rw [ms.jointPooledCovMatrix_eq'] at hU hM
  refine ms.tendstoInDistribution_pooledArm_block c β (g := fun _ ↦ ms.pooledCovScore Δβ) hU hM _
    (x := ms.pooledXbar) (x₀ := augmentVec (mixtureMean ms.ρ ms.μ))
    (v := fun _ _ _ ↦ 1) (v₀ := fun _ ↦ 1) ms.measurable_pooledXbar (fun _ _ ↦ measurable_const)
    ms.tendsto_sampleMean_ae (fun _ ↦ ae_of_all _ fun _ ↦ tendsto_const_nhds) (fun n ↦ by
      have hate : Measurable fun ω ↦ pooledATE (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) := by
        simp_rw [pooledATE_def, plugInGFormula_linear_eq_dotProduct, dotProduct, Pi.sub_apply]
        exact Finset.measurable_sum _ fun a _ ↦ (ms.measurable_pooledXbar n a).mul
          (((measurable_pi_apply a).comp (ms.measurable_pooledOlsTheta' c β true n)).sub
            ((measurable_pi_apply a).comp (ms.measurable_pooledOlsTheta' c β false n)))
      exact ((hate.sub measurable_const).const_mul _).aemeasurable) ?_ ?_
  · refine ae_of_all _ fun ω ↦ by
      filter_upwards [eventually_ge_atTop 1] with n h1
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [pooledATE_def, plugInGFormula_linear_eq_dotProduct]
      change Real.sqrt n * (ms.pooledXbar n ω ⬝ᵥ _ - _) = _
      rw [augment_dot_sub_ate (ms.pooledXbar n ω) (by simp [pooledXbar, vecMean_apply, hnpos.ne'])
          _ c 0 β (mixtureMean ms.ρ ms.μ), show c true + 0 = c true from add_zero _,
        show c false + 0 = c false from add_zero _, mul_add, mul_sub, ← smul_eq_mul, ← smul_eq_mul,
        ← dotProduct_smul, ← dotProduct_smul, ms.pooledCov_scaled_eq Δβ h1 ω]; simp [dotProduct]
  · simp [aVarPooledHetero_def, pooledArmSecondMoment_def', armProb_true, armProb_false,
      dotProduct, mulVec]; rfl

/-- **Homogeneous Pooled ATE CLT (`eq:asymp_ols`, Table 1)** under Model (1) with
$X \perp\!\!\!\perp H$. -/
theorem tendstoInDistribution_pooledATE_homog (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (β : Bool → γ → ℝ) {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (pooledATE (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) -
          ((c true - c false) + μ₀ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) S₀
        (β true - β false)) (aVarPooledHomog_nonneg ms.σ (pooledTreatProb_pos ms.hρ_pos ms.hp_pos)
          (pooledTreatProb_lt_one ms.hρ_pos ms.hρ_sum ms.hp_lt_one)
          (hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)).posSemidef _))) :=
  tid_gaussian_congr (ms.tendstoInDistribution_pooledATE c β)
    (by simp only [mixtureMean_const ms.hρ_sum hμ])
    (aVarHetero_const_aux ms.σ ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one hμ hS
      (hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)) _).1

/-- **One-Shot IVW ATE CLT (`appendix.tex:428-437, 723-725`)**: under Model (1) with `σ ≠ 0`,
matches the `pooledATE` Gaussian limit. -/
theorem tendstoInDistribution_oneShotIVWATE (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (β : Bool → γ → ℝ) (hσ : ms.σ ≠ 0) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (oneShotIVWATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) ms.σ -
          ((c true - c false) + mixtureMean ms.ρ ms.μ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (aVarPooledHetero ms.σ ms.ρ ms.p ms.μ ms.S (β true - β false))
        (aVarPooledHetero_nonneg ms.σ ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one ms.μ
          ms.hS_posDef _))) := by
  refine (ms.tendstoInDistribution_pooledATE c β).congr_ae_eventually_eq (fun n ↦ by
    have hθ (w : Bool) (a : Option γ) : Measurable fun ω ↦
        oneShotIVWTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) ms.σ w a :=
      measurable_inv_mulVec_local (Matrix.measurable_iff.mpr fun _ _ ↦ by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact Finset.measurable_sum _ fun k _ ↦
          (Matrix.measurable_apply.comp (ms.measurable_localArmGram k w n)).const_mul _)
        (fun b ↦ by
          simp_rw [Finset.sum_apply, ms.model1Y_eq_model2Y_zero]
          exact Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun j _ ↦
            ((Matrix.measurable_apply.comp (ms.measurable_localArmGram k w n)).const_mul _).mul
              ((measurable_pi_apply j).comp (ms.measurable_localOlsTheta c 0 β k w n))) a
    have hate : Measurable fun ω ↦
        oneShotIVWATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) ms.σ := by
      simp_rw [oneShotIVWATE_def, fedSWATE_eq_plugInGFormula, plugInGFormula_linear_eq_dotProduct,
        dotProduct, Pi.sub_apply]
      exact Finset.measurable_sum _ fun a _ ↦
        (ms.measurable_pooledXbar n a).mul ((hθ true a).sub (hθ false a))
    exact ((hate.sub measurable_const).const_mul _).aemeasurable) ?_
  filter_upwards [ms.eventually_isLocalFullRank_ae] with ω hfull
  exact hfull.mono fun _ hn ↦ by rw [oneShotIVWATE_eq_pooledATE _ hσ hn]

/-- **Homogeneous One-Shot IVW ATE CLT** under Model (1) with $X \perp\!\!\!\perp H$ and
`σ ≠ 0`. -/
theorem tendstoInDistribution_oneShotIVWATE_homog (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (β : Bool → γ → ℝ) (hσ : ms.σ ≠ 0) {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (oneShotIVWATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) ms.σ -
          ((c true - c false) + μ₀ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) S₀
        (β true - β false)) (aVarPooledHomog_nonneg ms.σ (pooledTreatProb_pos ms.hρ_pos ms.hp_pos)
          (pooledTreatProb_lt_one ms.hρ_pos ms.hρ_sum ms.hp_lt_one)
          (hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)).posSemidef _))) :=
  tid_gaussian_congr (ms.tendstoInDistribution_oneShotIVWATE c β hσ)
    (by simp only [mixtureMean_const ms.hρ_sum hμ])
    (aVarHetero_const_aux ms.σ ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one hμ hS
      (hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)) _).1

/-- **One-Shot SW ATE CLT under general covariate shift (`appendix.tex:505-514`,
`prop:1s_diff_means_var`)** under Model (1). -/
theorem tendstoInDistribution_oneShotSWATE (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (β : Bool → γ → ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (oneShotSWATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) -
          ((c true - c false) + mixtureMean ms.ρ ms.μ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (aVarOneShotSWHetero ms.σ ms.ρ ms.p ms.μ ms.S (β true - β false))
        (aVarOneShotSWHetero_nonneg ms.σ ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one ms.μ
          ms.hS_posDef _))) := by
  let Δβ := β true - β false
  let wRat (k : κ) (b : Bool) (n : ℕ) (ω : Ω) : ℝ :=
    (Fintype.card {i : Fin n // ms.Hn n ω i = k ∧ ms.Wn n ω i = b} : ℝ) /
      (Fintype.card {i : Fin n // ms.Wn n ω i = b} : ℝ)
  obtain ⟨hU, hM⟩ := ms.tendstoInDistribution_jointLocalScoresAndPooledCov Δβ
  rw [ms.jointPooledCovMatrix_eq'] at hU hM
  refine ms.tendstoInDistribution_localArm_block c 0 β (g := fun _ ↦ ms.pooledCovScore Δβ) hU hM _
    (w := wRat) (w₀ := fun k b ↦ armStudyWeight ms.ρ ms.p b k) (x := fun _ ↦ ms.pooledXbar)
    (x₀ := fun _ ↦ augmentVec (mixtureMean ms.ρ ms.μ)) (v := fun _ _ _ ↦ 1) (v₀ := fun _ ↦ 1)
    (fun k b n ↦ (ms.measurable_card_localArm k b n).div (ms.measurable_card_pooledArm b n))
    (fun _ n a ↦ ms.measurable_pooledXbar n a) (fun _ _ ↦ measurable_const)
    (fun k b ↦ ms.tendsto_localArmRatio_ae k b) (fun _ ↦ ms.tendsto_sampleMean_ae)
    (fun _ ↦ ae_of_all _ fun _ ↦ tendsto_const_nhds) (fun n ↦ by
      have hθ (b : Bool) (a : Option γ) : Measurable fun ω ↦
          oneShotSWTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) b a := by
        simp_rw [oneShotSWTheta_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          ms.model1Y_eq_model2Y_zero]
        exact Finset.measurable_sum _ fun k _ ↦ ((ms.measurable_card_localArm k b n).div
          (ms.measurable_card_pooledArm b n)).mul
            ((measurable_pi_apply a).comp (ms.measurable_localOlsTheta c 0 β k b n))
      have hate : Measurable fun ω ↦
          oneShotSWATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) := by
        simp_rw [oneShotSWATE_def, fedSWATE_eq_plugInGFormula, plugInGFormula_linear_eq_dotProduct,
          dotProduct, Pi.sub_apply]
        exact Finset.measurable_sum _ fun a _ ↦
          (ms.measurable_pooledXbar n a).mul ((hθ true a).sub (hθ false a))
      exact ((hate.sub measurable_const).const_mul _).aemeasurable) ?_ ?_
  · filter_upwards [ms.eventually_isLocalFullRank_ae] with ω hfull
    filter_upwards [hfull, eventually_ge_atTop 1] with n hn h1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_w (b : Bool) : ∑ k : κ, wRat k b n ω = 1 := by
      have hnw : (0 : ℝ) < (Fintype.card {i : Fin n // ms.Wn n ω i = b} : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Fintype.card_pos (hn.isFederatedFullRank.card_le b))
      rw [← Finset.sum_div, ← card_pooledArm_eq_sum_localArm (ms.Hn n ω) (ms.Wn n ω) b,
        div_self hnw.ne']
    have harm (b : Bool) : ms.pooledXbar n ω ⬝ᵥ (Real.sqrt n • (oneShotSWTheta (ms.Hn n ω)
        (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) b - paramVec (c b) (β b))) =
        ∑ k : κ, wRat k b n ω * (ms.pooledXbar n ω ⬝ᵥ (Real.sqrt n • (localOlsTheta (ms.Hn n ω)
          (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c 0 β n ω) k b - paramVec (c b + 0) (β b)))) := by
      have hsub : oneShotSWTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) b -
          paramVec (c b) (β b) = ∑ k : κ, wRat k b n ω • (localOlsTheta (ms.Hn n ω) (ms.Wn n ω)
            (ms.Xn n ω) (ms.model2Y c 0 β n ω) k b - paramVec (c b + 0) (β b)) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_w b, one_smul, add_zero,
          ← ms.model1Y_eq_model2Y_zero]; rfl
      rw [hsub, Finset.smul_sum, dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_comm, dotProduct_smul, smul_eq_mul]
    rw [oneShotSWATE_def, fedSWATE_eq_plugInGFormula, plugInGFormula_linear_eq_dotProduct]
    change Real.sqrt n * (ms.pooledXbar n ω ⬝ᵥ _ - _) = _
    rw [augment_dot_sub_ate (ms.pooledXbar n ω) (by simp [pooledXbar, vecMean_apply, hnpos.ne']) _ c
        0 β (mixtureMean ms.ρ ms.μ), show c true + 0 = c true from add_zero _,
      show c false + 0 = c false from add_zero _, mul_add, mul_sub, ← smul_eq_mul, ← smul_eq_mul,
      ← dotProduct_smul, ← dotProduct_smul, harm true, harm false,
      ms.pooledCov_scaled_eq Δβ h1 ω, ← Finset.sum_sub_distrib]; simp [dotProduct]
  · rw [aVarOneShotSWHetero_def, Finset.sum_comm, Fintype.sum_bool]
    have hterm (b : Bool) : ∑ k : κ, (ms.σ ^ 2 * armStudyWeight ms.ρ ms.p b k ^ 2 /
        (ms.ρ k * armProb (ms.p k) b)) * (augmentVec (mixtureMean ms.ρ ms.μ) ⬝ᵥ
          ((augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹ *ᵥ
            augmentVec (mixtureMean ms.ρ ms.μ))) =
        (ms.σ ^ 2 / armProb (pooledTreatProb ms.ρ ms.p) b) * (augmentVec (mixtureMean ms.ρ ms.μ) ⬝ᵥ
          ((∑ k : κ, armStudyWeight ms.ρ ms.p b k •
            (augmentedSecondMomentMatrix (ms.μ k) (ms.S k))⁻¹) *ᵥ
              augmentVec (mixtureMean ms.ρ ms.μ))) := by
      rw [Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, armStudyWeight_def]
      have h1 := (ms.hρ_pos k).ne'; have h2 := (ms.armProb_p_pos k b).ne'
      have h3 := (ms.armProb_pooled_pos b).ne'; field_simp [h1, h2, h3]
    simp_rw [hterm, armProb_true, armProb_false]; simp [dotProduct, mulVec]; rfl

/-- **Homogeneous One-Shot SW ATE CLT** under Model (1) with $X \perp\!\!\!\perp H$. -/
theorem tendstoInDistribution_oneShotSWATE_homog (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (β : Bool → γ → ℝ) {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (oneShotSWATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω) -
          ((c true - c false) + μ₀ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (aVarPooledHomog ms.σ (pooledTreatProb ms.ρ ms.p) S₀
        (β true - β false)) (aVarPooledHomog_nonneg ms.σ (pooledTreatProb_pos ms.hρ_pos ms.hp_pos)
          (pooledTreatProb_lt_one ms.hρ_pos ms.hρ_sum ms.hp_lt_one)
          (hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)).posSemidef _))) :=
  tid_gaussian_congr (ms.tendstoInDistribution_oneShotSWATE c β)
    (by simp only [mixtureMean_const ms.hρ_sum hμ])
    (aVarHetero_const_aux ms.σ ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one hμ hS
      (hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)) _).2

/-! ### 5. Study-Effect Adjusted Pooled / GD ATE and Federated Local ATE CLTs -/

/-- **One-Hot Adjusted Pooled ATE CLT (`def:GD_adj`, `appendix.tex:878-929`)** under Model (2)
with $X \perp\!\!\!\perp H$. -/
theorem tendstoInDistribution_oneHotPooledATE (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (h : κ → ℝ) (β : Bool → γ → ℝ) {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (oneHotPooledATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) -
          ((c true - c false) + μ₀ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (aVarAdjustedPooled ms.σ ms.ρ ms.p μ₀ S₀ (β true - β false))
        (aVarAdjustedPooled_nonneg ms.σ ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one μ₀
          (hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)) _))) := by
  let Δβ := β true - β false
  have hS₀ : S₀.PosDef := hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)
  obtain ⟨hU, hM⟩ := ms.tendstoInDistribution_jointOneHotScoresAndPooledCov hμ hS Δβ
  let zbar (n : ℕ) (ω : Ω) : κ ⊕ γ → ℝ :=
    vecMean fun i : Fin n ↦ oneHotStudyVec (ms.Hn n ω i) (ms.Xn n ω i)
  let C : ℕ → Ω → (Bool × (κ ⊕ γ)) ⊕ Unit → ℝ := fun n ω ↦ Sum.elim
    (fun p ↦ armSign p.1 * (((n : ℝ)⁻¹ •
      gramMatrix (oneHotArmDesign (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) p.1))⁻¹ *ᵥ zbar n ω) p.2)
    (fun _ ↦ 1)
  let c₀ : (Bool × (κ ⊕ γ)) ⊕ Unit → ℝ := Sum.elim
    (fun p ↦ armSign p.1 * ((armProb (pooledTreatProb ms.ρ ms.p) p.1 •
      studyOneHotSecondMoment (armStudyWeight ms.ρ ms.p p.1) μ₀ S₀)⁻¹ *ᵥ Sum.elim ms.ρ μ₀) p.2)
    (fun _ ↦ 1)
  refine tendstoInDistribution_dotProduct_of_tendsto_ae hM hU (C := C) (c := c₀) (fun n s ↦ by
    cases s with
    | inl p => exact (measurable_inv_mulVec_local ((measurable_const_smul (n : ℝ)⁻¹).comp
        (ms.measurable_pooledRow_gram (row := oneHotStudyVec) ms.meas_oneHot_X p.1 n))
        (fun s ↦ (Finset.measurable_sum _ fun i _ ↦ ms.meas_oneHot_X i.1 s).const_mul _)
        p.2).const_mul _
    | inr _ => exact measurable_const) ?_ (fun n ↦ by
      have hθ (w : Bool) := ms.measurable_pooledRow_ols (row := oneHotStudyVec) ms.meas_oneHot_X
        (ms.measurable_model2Y c h β n) w
      have hate : Measurable fun ω ↦
          oneHotPooledATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) :=
        (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun s _ ↦
          (ms.meas_oneHot_X i.1 s).mul (((measurable_pi_apply s).comp (hθ true)).sub
            ((measurable_pi_apply s).comp (hθ false)))).const_mul _
      exact ((hate.sub measurable_const).const_mul _).aemeasurable) ?_ ?_
  · filter_upwards [ae_all_iff.mpr ms.tendsto_studyProp_ae, ms.tendsto_sampleMean_ae,
      ae_all_iff.mpr fun w ↦ ms.tendsto_oneHotArmGram_ae hμ hS w] with ω hprop hxbar hgram
    have hz_lim : Tendsto (fun n ↦ zbar n ω) atTop (𝓝 (Sum.elim ms.ρ μ₀)) := by
      refine tendsto_pi_nhds.mpr fun s ↦ ?_
      cases s with
      | inl k =>
        exact (hprop k).congr fun n ↦ by
          dsimp only [zbar]; rw [vecMean_apply, Fintype.card_fin]; congr 1
          simpa [oneHotStudyVec_inl'] using
            sum_subtype_fin (fun i : Fin n ↦ ms.Hn n ω i = k) (fun _ ↦ (1 : ℝ))
      | inr j =>
        have hlim := (continuous_apply (some j)).continuousAt.tendsto.comp hxbar
        rw [mixtureMean_const ms.hρ_sum hμ, augmentVec_some] at hlim
        exact hlim.congr fun n ↦ by simp [zbar, vecMean_apply, oneHotStudyVec_inr']
    refine tendsto_pi_nhds.mpr fun s ↦ ?_
    cases s with
    | inl p =>
      have hAw := (studyOneHotSecondMoment_posDef
        (armStudyWeight_pos ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one p.1)
        (sum_armStudyWeight ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one p.1) μ₀ hS₀).smul
        (ms.armProb_pooled_pos p.1)
      exact (tendsto_inv_mulVec hAw (hgram p.1) hz_lim p.2).const_mul _
    | inr _ => exact tendsto_const_nhds
  · filter_upwards [ms.eventually_oneHotArmDesign_injective_ae hμ hS] with ω hinj
    filter_upwards [hinj, eventually_ge_atTop 1] with n hn h1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hate : oneHotPooledATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) =
        zbar n ω ⬝ᵥ (oneHotPooledOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)
          (ms.model2Y c h β n ω) true - oneHotPooledOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)
          (ms.model2Y c h β n ω) false) := by
      simp only [oneHotPooledATE_eq', scalarMean_def, zbar, vecMean_apply, dotProduct,
        Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpar : zbar n ω ⬝ᵥ (oneHotParam c h β true - oneHotParam c h β false) =
        (c true - c false) + vecMean (ms.Xn n ω) ⬝ᵥ Δβ := by
      simp only [zbar, dotProduct, Fintype.sum_sum_type, Pi.sub_apply, oneHotParam_inl,
        oneHotParam_inr, vecMean_apply, oneHotStudyVec_inl', oneHotStudyVec_inr',
        Fintype.card_fin]; congr 1
      have hstep (k : κ) : ((n : ℝ)⁻¹ * ∑ i : Fin n, if ms.H i.1 ω = k then (1 : ℝ) else 0) *
          (c true + h k - (c false + h k)) =
          ((n : ℝ)⁻¹ * (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ)) * (c true - c false) := by
        rw [← sum_subtype_fin (fun i : Fin n ↦ ms.H i.1 ω = k) (fun _ ↦ (1 : ℝ))]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; ring
      simp_rw [hstep, ← Finset.sum_mul, ← Finset.mul_sum, ← card_univ_eq_sum_study (ms.Hn n ω),
        Fintype.card_fin, inv_mul_cancel₀ hnpos.ne', one_mul]
    have harm (w : Bool) : zbar n ω ⬝ᵥ (Real.sqrt n • (oneHotPooledOlsTheta (ms.Hn n ω)
        (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) w - oneHotParam c h β w)) =
        (((n : ℝ)⁻¹ • gramMatrix (oneHotArmDesign (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) w))⁻¹ *ᵥ
          zbar n ω) ⬝ᵥ ((Real.sqrt n)⁻¹ • fun s ↦ ∑ i : Fin n, ms.oneHotArmScore w i.1 ω s) :=
      dotProduct_inv_mulVec_of_mulVec_eq
        (((posDef_gramMatrix_iff_injective _).mpr (hn w)).smul (inv_pos.mpr hnpos))
        (ms.pooledRow_normalEq (row := oneHotStudyVec) (Y := ms.model2Y c h β)
          (θ := oneHotParam c h β w) w h1
          (fun i hi ↦ by simp [ms.model2Y_apply', dotProduct_oneHotStudyVec_oneHotParam, hi])
          (isUnit_det_of_posDef ((posDef_gramMatrix_iff_injective _).mpr (hn w)))) (x := zbar n ω)
    have hsplit : Real.sqrt n * (oneHotPooledATE (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)
        (ms.model2Y c h β n ω) - ((c true - c false) + μ₀ ⬝ᵥ Δβ)) =
        (zbar n ω ⬝ᵥ (Real.sqrt n • (oneHotPooledOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)
            (ms.model2Y c h β n ω) true - oneHotParam c h β true)) -
         zbar n ω ⬝ᵥ (Real.sqrt n • (oneHotPooledOlsTheta (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω)
            (ms.model2Y c h β n ω) false - oneHotParam c h β false))) +
        Real.sqrt n * (vecMean (ms.Xn n ω) ⬝ᵥ Δβ - μ₀ ⬝ᵥ Δβ) := by
      have hp := congrArg (Real.sqrt n * ·) hpar
      simp only [hate, dotProduct_smul, smul_eq_mul, dotProduct_sub]
      simp only [dotProduct_sub] at hp; linarith
    rw [hsplit, harm true, harm false, vecMean_dotProduct_sub, Fintype.card_fin, ← mul_assoc,
      sqrt_mul_inv_eq_inv_sqrt h1, ofLp_smul_sum_elim]
    dsimp only [C]; rw [dotProduct_armSign_elim]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fintype.sum_unique, one_mul]
  · rw [ms.jointOneHotCovMatrix_eq', dotProduct_fromBlocks_diag, dotProduct_blockDiag
      (c := fun w ↦ ms.σ ^ 2 * armProb (pooledTreatProb ms.ρ ms.p) w)
      (M := fun w ↦ studyOneHotSecondMoment (armStudyWeight ms.ρ ms.p w) μ₀ S₀)
      (v := fun w s ↦ armSign w * ((armProb (pooledTreatProb ms.ρ ms.p) w •
        studyOneHotSecondMoment (armStudyWeight ms.ρ ms.p w) μ₀ S₀)⁻¹ *ᵥ Sum.elim ms.ρ μ₀) s),
      aVarAdjustedPooled_def']
    have hL (w : Bool) := dotProduct_armSign_inv_smul (studyOneHotSecondMoment_posDef
      (armStudyWeight_pos ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one w)
      (sum_armStudyWeight ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one w) μ₀ hS₀)
      (σ := ms.σ) (ms.armProb_pooled_pos w).ne' w (Sum.elim ms.ρ μ₀)
    simp_rw [hL, Fintype.sum_bool, armProb_true, armProb_false]; simp [dotProduct, mulVec]; rfl

/-- **Adjusted Pooled / GD ATE CLT (`def:GD_adj`, `appendix.tex:878-929`)** under Model (2) with
$X \perp\!\!\!\perp H$: matches `oneHotPooledATE` for every reference study `k₀`. -/
theorem tendstoInDistribution_adjustedPooledATE (ms : MultiStudySample Ω κ γ P) (k₀ : κ)
    (c : Bool → ℝ) (h : κ → ℝ) (β : Bool → γ → ℝ) {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (adjustedPooledATE k₀ (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) -
          ((c true - c false) + μ₀ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (aVarAdjustedPooled ms.σ ms.ρ ms.p μ₀ S₀ (β true - β false))
        (aVarAdjustedPooled_nonneg ms.σ ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one μ₀
          (hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)) _))) := by
  refine (ms.tendstoInDistribution_oneHotPooledATE c h β hμ hS).congr_ae_eventually_eq (fun n ↦ by
    have hrow (i : ℕ) (o : Option (γ ⊕ {k : κ // k ≠ k₀})) :
        Measurable fun ω ↦ adjustedAugmentVec k₀ (ms.H i ω) (ms.X i ω) o := by
      cases o with
      | none => exact measurable_const
      | some s => cases s with
        | inl j => exact (measurable_pi_apply j).comp (ms.meas_obs i).snd.snd.fst
        | inr k => exact Measurable.ite (ms.meas_base_h' i k.1) measurable_const measurable_const
    have hθ (w : Bool) := ms.measurable_pooledRow_ols (row := adjustedAugmentVec k₀) hrow
      (ms.measurable_model2Y c h β n) w
    have hate : Measurable fun ω ↦
        adjustedPooledATE k₀ (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) :=
      (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun o _ ↦ (hrow i.1 o).mul
        (((measurable_pi_apply o).comp (hθ true)).sub
          ((measurable_pi_apply o).comp (hθ false)))).const_mul _
    exact ((hate.sub measurable_const).const_mul _).aemeasurable) ?_
  filter_upwards [ms.eventually_oneHotArmDesign_injective_ae hμ hS] with ω hinj
  exact hinj.mono fun _ hn ↦ by rw [adjustedPooledATE_eq_oneHotPooledATE k₀ _ hn]

/-- **Adjusted Pooled / GD ATE equals Meta-SW asymptotically under Model (2)**. -/
theorem tendstoInDistribution_adjustedPooledATE_eq_metaSW (ms : MultiStudySample Ω κ γ P) (k₀ : κ)
    (c : Bool → ℝ) (h : κ → ℝ) (β : Bool → γ → ℝ) {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (adjustedPooledATE k₀ (ms.Hn n ω) (ms.Wn n ω) (ms.Xn n ω) (ms.model2Y c h β n ω) -
          ((c true - c false) + μ₀ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (aVarMetaSW ms.σ ms.ρ ms.p S₀ (β true - β false))
        (aVarMetaSW_nonneg ms.σ ms.hρ_pos ms.hp_pos ms.hp_lt_one
          (hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)).posSemidef _))) :=
  tid_gaussian_congr (ms.tendstoInDistribution_adjustedPooledATE k₀ c h β hμ hS) rfl
    (aVarAdjustedPooled_eq_aVarMetaSW ms.σ ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one μ₀
      (hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)) _)

/-- **Federated local ATE CLT (`appendix.tex:451-480`, `prop:sw_ivw_same_weights`)** under
Model (1) with $X \perp\!\!\!\perp H$:
$\sqrt{n}(\hat\tau_k^{\mathrm{fed}} - \tau) \xrightarrow{d}
\mathcal{N}(0, \frac{\sigma^2}{p(1-p)} + \rho_k^{-1}\|\Delta\beta\|_{S_0}^2)$. -/
theorem tendstoInDistribution_fedLocalATE_pooled (ms : MultiStudySample Ω κ γ P) (c : Bool → ℝ)
    (β : Bool → γ → ℝ) {μ₀ : γ → ℝ} {S₀ : Matrix γ γ ℝ}
    (hμ : ∀ k, ms.μ k = μ₀) (hS : ∀ k, ms.S k = S₀) (k : κ) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n *
        (fedLocalATE (ms.Hn n ω) (ms.Xn n ω)
            (pooledOlsTheta (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω)) k -
          ((c true - c false) + μ₀ ⬝ᵥ (β true - β false))))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk
        (ms.σ ^ 2 / (pooledTreatProb ms.ρ ms.p * (1 - pooledTreatProb ms.ρ ms.p)) +
          (ms.ρ k)⁻¹ * quadForm S₀ (β true - β false))
        (add_nonneg (div_nonneg (sq_nonneg ms.σ) (mul_pos (pooledTreatProb_pos ms.hρ_pos ms.hp_pos)
            (sub_pos.mpr (pooledTreatProb_lt_one ms.hρ_pos ms.hρ_sum ms.hp_lt_one))).le)
          (mul_nonneg (inv_nonneg.mpr (ms.hρ_pos k).le)
            (quadForm_nonneg (hS (Classical.arbitrary κ) ▸ ms.hS_posDef
              (Classical.arbitrary κ)).posSemidef _))))) := by
  let Δβ := β true - β false
  have hS₀ : S₀.PosDef := hS (Classical.arbitrary κ) ▸ ms.hS_posDef (Classical.arbitrary κ)
  obtain ⟨hU, hM⟩ := ms.tendstoInDistribution_jointLocalScoresAndLocalCov Δβ
  rw [ms.jointLocalCovMatrix_eq'] at hU hM
  refine ms.tendstoInDistribution_pooledArm_block c β (g := ms.localCovScore Δβ) hU hM _
    (x := ms.localXbar k) (x₀ := augmentVec μ₀)
    (v := fun n ω l ↦ if l = k then ((n : ℝ)⁻¹ *
      (Fintype.card {i : Fin n // ms.Hn n ω i = k} : ℝ))⁻¹ else 0)
    (v₀ := fun l ↦ if l = k then (ms.ρ k)⁻¹ else 0)
    (ms.measurable_localXbar k) (ms.measurable_indStudyInv k)
    (hμ k ▸ ms.tendsto_localSampleMean_ae k) (ms.tendsto_indStudyInv_ae k) (fun n ↦ by
      have hate : Measurable fun ω ↦ fedLocalATE (ms.Hn n ω) (ms.Xn n ω)
          (pooledOlsTheta (ms.Wn n ω) (ms.Xn n ω) (ms.model1Y c β n ω)) k := by
        simp_rw [fedLocalATE_def, plugInGFormula_linear_eq_dotProduct, dotProduct, Pi.sub_apply]
        exact Finset.measurable_sum _ fun a _ ↦ (ms.measurable_localXbar k n a).mul
          (((measurable_pi_apply a).comp (ms.measurable_pooledOlsTheta' c β true n)).sub
            ((measurable_pi_apply a).comp (ms.measurable_pooledOlsTheta' c β false n)))
      exact ((hate.sub measurable_const).const_mul _).aemeasurable) ?_ ?_
  · filter_upwards [ms.eventually_isLocalFullRank_ae] with ω hfull
    filter_upwards [hfull, eventually_ge_atTop 1] with n hn h1
    have hne := hn.nonempty_study k
    have hx : ms.localXbar k n ω none = 1 := by
      simp [localXbar, vecMean_apply, (Nat.cast_pos.mpr Fintype.card_pos).ne']
    rw [fedLocalATE_def, plugInGFormula_linear_eq_dotProduct]
    change Real.sqrt n * (ms.localXbar k n ω ⬝ᵥ _ - _) = _
    rw [augment_dot_sub_ate (ms.localXbar k n ω) hx _ c 0 β μ₀,
      show c true + 0 = c true from add_zero _, show c false + 0 = c false from add_zero _,
      mul_add, mul_sub, ← smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_smul,
      ← hμ k, ms.localCov_scaled_eq Δβ k h1 hne]; simp [dotProduct]
  · simp_rw [pooledArmSecondMoment_const ms.hρ_pos ms.hρ_sum ms.hp_pos ms.hp_lt_one hμ hS,
      dotProduct_augmentedSecondMomentMatrix_inv_self μ₀ hS₀, mul_one, Fintype.sum_bool,
      armProb_true, armProb_false]
    simp only [dotProduct, mulVec, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hS k]
    have h1 := (pooledTreatProb_pos ms.hρ_pos ms.hp_pos).ne'
    have h2 := (sub_pos.mpr (pooledTreatProb_lt_one ms.hρ_pos ms.hρ_sum ms.hp_lt_one)).ne'
    have hρ := (ms.hρ_pos k).ne'; congr 1 <;> [field_simp [h1, h2]; field_simp [hρ]] <;> ring

end MultiStudySample

end Papers.arxiv_2410_16870

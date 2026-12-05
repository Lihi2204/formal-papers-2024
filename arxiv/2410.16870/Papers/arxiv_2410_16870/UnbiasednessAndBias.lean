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

public import Papers.arxiv_2410_16870.AsymptoticOLS
public import Papers.arxiv_2410_16870.Estimators

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Sample Error Decompositions, Unbiasedness, and Confounding Bias

Formalizes the finite-sample error decompositions, fixed- and random-design unbiasedness theorems,
and covariate-shift / study-effect bias results of `arXiv:2410.16870v1`:
1. Model (1) error identities & fixed- and random-design unbiasedness (`proof:no_bias_pool`,
   `proof:no_bias_estimators`, `appendix.tex:194-218,314-346,707-724`).
2. Meta-IVW & Difference-in-Means covariate-shift bias (`bias_metaWeightedATE`,
   `exists_metaIVW_bias_ne_zero`, `diffInMeans_pop_bias_covariateShift`,
   `main_aistats.tex:1158,1209`, `appendix.tex:126`).
3. Study-effects Model (2) (`appendix.tex:784-919`): study-effect meta unbiasedness
   (`prop:meta_study_effects_intercepts`), unadjusted pooled OLS & DM confounding bias
   (`proof:bias_ols_study_effect_intercepts`), and unbiasedness of adjusted pooled (`def:GD_adj`)
   and adjusted one-shot (`def:1S_adj`) estimators.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2410_16870

/-! ### 1. Linear-Noise Weights, Measurability, and Master Integration Helpers -/

section Helpers

variable {ι κ γ : Type*}

private lemma oneHotArmDesign_apply [DecidableEq κ] {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ}
    {w : Bool} (i : {i : ι // W i = w}) (o : κ ⊕ γ) :
    oneHotArmDesign H W X w i o = oneHotStudyVec (H i.1) (X i.1) o := rfl
private lemma oneHotStudyVec_inl [DecidableEq κ] (h k : κ) (x : γ → ℝ) :
    oneHotStudyVec h x (Sum.inl k) = if h = k then 1 else 0 := rfl
private lemma oneHotStudyVec_inr [DecidableEq κ] (h : κ) (x : γ → ℝ) (j : γ) :
    oneHotStudyVec h x (Sum.inr j) = x j := rfl

variable [Fintype ι]

/-- Hat-matrix weight `((Mᵀ M)⁻¹ Mᵀ) j i` padded by `0` outside the active subset `p`. -/
noncomputable def olsSubtypeWeight {α : Type*} [Fintype α] [DecidableEq α] (p : ι → Prop)
    [DecidablePred p] (M : Matrix {i : ι // p i} α ℝ) (j : α) (i : ι) : ℝ :=
  if h : p i then ((gramMatrix M)⁻¹ * Mᵀ) j ⟨i, h⟩ else 0

/-- Local arm OLS noise weight for study `k`, arm `w`, coordinate `o`, and sample unit `i`. -/
noncomputable def localOlsWeight [DecidableEq κ] [Fintype γ] [DecidableEq γ] (H : ι → κ)
    (W : ι → Bool) (X : ι → γ → ℝ) (k : κ) (w : Bool) (o : Option γ) (i : ι) : ℝ :=
  olsSubtypeWeight (fun r ↦ H r = k ∧ W r = w) (localArmDesign H W X k w) o i

/-- Pooled arm OLS noise weight for arm `w`, coordinate `o`, and sample unit `i`. -/
noncomputable def pooledOlsWeight [Fintype γ] [DecidableEq γ] (W : ι → Bool) (X : ι → γ → ℝ)
    (w : Bool) (o : Option γ) (i : ι) : ℝ :=
  olsSubtypeWeight (fun r ↦ W r = w) (pooledArmDesign W X w) o i

/-- One-hot study-adjusted pooled OLS noise weight for arm `w`, coordinate `s`, and unit `i`. -/
noncomputable def oneHotOlsWeight [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (w : Bool) (s : κ ⊕ γ) (i : ι) : ℝ :=
  olsSubtypeWeight (fun r ↦ W r = w) (oneHotArmDesign H W X w) s i

/-- One-shot sample-weighted noise weight combining local OLS weights across studies. -/
noncomputable def oneShotSWWeight [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (w : Bool) (o : Option γ) (i : ι) : ℝ :=
  ∑ k : κ, ((Fintype.card {r : ι // H r = k ∧ W r = w} : ℝ) /
    (Fintype.card {r : ι // W r = w} : ℝ)) * localOlsWeight H W X k w o i

/-- Adjusted one-shot IVW slope noise weight mapping unit noise `ε i` into coordinate `j`. -/
noncomputable def adjustedIVWSlopeWeight [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (σ : ℝ) (w : Bool) (j : γ) (i : ι) : ℝ :=
  let Msum := ∑ l : κ, (σ ^ 2)⁻¹ • localCenteredGram H W X l w
  ∑ k : κ, ∑ r : γ, (Msum⁻¹ * ((σ ^ 2)⁻¹ • localCenteredGram H W X k w)) j r *
    localOlsWeight H W X k w (some r) i

/-- Sample-averaged local intercept noise weight `(1/n) ∑ r, localOlsWeight ... (H r) w none i`. -/
noncomputable def localInterceptMeanWeight [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (w : Bool) (i : ι) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ r : ι, localOlsWeight H W X (H r) w none i

private lemma sum_localArm_prop_eq_one [Fintype κ] [DecidableEq κ] (H : ι → κ) (W : ι → Bool)
    (w : Bool) (hne : Nonempty {i : ι // W i = w}) :
    ∑ k : κ, (Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) /
      (Fintype.card {i : ι // W i = w} : ℝ) = 1 := by
  rw [← Finset.sum_div, ← card_pooledArm_eq_sum_localArm H W w]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma scalarMean_dotProduct [Fintype γ] (x : ι → γ → ℝ) (v : γ → ℝ) :
    scalarMean (fun i ↦ x i ⬝ᵥ v) = vecMean x ⬝ᵥ v := by
  simp only [scalarMean_def, vecMean_apply, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_mul_sum_mul [Fintype κ] (a : κ → ℝ) (b : κ → ι → ℝ) (e : ι → ℝ) :
    (∑ k : κ, a k * ∑ i : ι, b k i * e i) = ∑ i : ι, (∑ k : κ, a k * b k i) * e i := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma multipleOlsEstimate_subtype_apply {α : Type*} [Fintype α] [DecidableEq α]
    (p : ι → Prop) [DecidablePred p] (M : Matrix {i : ι // p i} α ℝ) (e : ι → ℝ) (j : α) :
    multipleOlsEstimate M (fun r ↦ e r.1) j = ∑ i : ι, olsSubtypeWeight p M j i * e i := by
  rw [multipleOlsEstimate_apply, Matrix.mulVec_mulVec]; simp only [mulVec, dotProduct]
  have h1 : (∑ r : {i : ι // p i}, ((gramMatrix M)⁻¹ * Mᵀ) j r * e r.1) =
      ∑ r : {i : ι // p i}, olsSubtypeWeight p M j r.1 * e r.1 :=
    Finset.sum_congr rfl fun r _ ↦ by simp [olsSubtypeWeight, r.2]
  rw [h1, ← Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp)
    (fun i ↦ olsSubtypeWeight p M j i * e i), Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : p i <;> simp [olsSubtypeWeight, h]

private lemma ols_apply_eq {α : Type*} [Fintype α] [DecidableEq α] {p : ι → Prop} [DecidablePred p]
    {M : Matrix {i : ι // p i} α ℝ} {θHat θ : α → ℝ} {e : ι → ℝ} (j : α)
    (hsub : θHat - θ = (gramMatrix M)⁻¹ *ᵥ (Mᵀ *ᵥ fun r ↦ e r.1)) :
    θHat j = θ j + ∑ i : ι, olsSubtypeWeight p M j i * e i := by
  have hs := congr_fun hsub j; rw [Pi.sub_apply] at hs
  exact eq_add_of_sub_eq' (hs.trans <|
    (multipleOlsEstimate_apply M _ j).symm.trans (multipleOlsEstimate_subtype_apply p M e j))

private lemma dotProduct_ols_eq {α : Type*} [Fintype α] [DecidableEq α] {p : ι → Prop}
    [DecidablePred p] {M : Matrix {i : ι // p i} α ℝ} {θHat θ : α → ℝ} {e : ι → ℝ} (u : α → ℝ)
    (hsub : θHat - θ = (gramMatrix M)⁻¹ *ᵥ (Mᵀ *ᵥ fun r ↦ e r.1)) :
    u ⬝ᵥ θHat = u ⬝ᵥ θ + ∑ i : ι, (∑ j : α, u j * olsSubtypeWeight p M j i) * e i := by
  simp only [dotProduct, ols_apply_eq _ hsub, mul_add, Finset.sum_add_distrib]; rw [sum_mul_sum_mul]

private lemma measurable_matrix_det {α β : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace β]
    {M : β → Matrix α α ℝ} (hM : ∀ a b, Measurable fun x ↦ M x a b) :
    Measurable fun x ↦ (M x).det := by
  simp_rw [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ ↦
    (Finset.measurable_prod _ fun a _ ↦ hM (σ a) a).const_mul _

private lemma measurable_matrix_inv_apply {α β : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace β] {M : β → Matrix α α ℝ} (hM : ∀ a b, Measurable fun x ↦ M x a b)
    (a b : α) : Measurable fun x ↦ (M x)⁻¹ a b := by
  have hrew : (fun x ↦ (M x)⁻¹ a b) =
      fun x ↦ (M x).det⁻¹ * ((M x).updateRow b (Pi.single a 1)).det := funext fun x ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  rw [hrew]; refine (measurable_matrix_det hM).inv.mul (measurable_matrix_det fun r c ↦ ?_)
  by_cases hr : r = b
  · subst hr; simp only [Matrix.updateRow_self]; exact measurable_const
  · simp only [Matrix.updateRow_ne hr]; exact hM r c

private lemma measurable_olsSubtypeWeight {α β : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace β] (p : ι → Prop) [DecidablePred p] {M : β → Matrix {i : ι // p i} α ℝ}
    (hM : ∀ r j, Measurable fun x ↦ M x r j) (j : α) (i : ι) :
    Measurable fun x ↦ olsSubtypeWeight p (M x) j i := by
  by_cases h : p i
  · simp only [olsSubtypeWeight, dite_eq_left, h, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.measurable_sum _ fun a _ ↦ (measurable_matrix_inv_apply (fun u v ↦ ?_) j a).mul
      (hM ⟨i, h⟩ a)
    simp only [gramMatrix_apply]; exact Finset.measurable_sum _ fun r _ ↦ (hM r u).mul (hM r v)
  · simp only [olsSubtypeWeight, h, ↓reduceDIte]; exact measurable_const

private lemma measurableSet_singleton_pi {ι' α : Type*} [Finite ι'] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (g : ι' → α) : MeasurableSet ({g} : Set (ι' → α)) := by
  rw [show ({g} : Set (ι' → α)) = ⋂ i : ι', (fun f : ι' → α ↦ f i) ⁻¹' {g i} by
    ext f; simp [funext_iff]]
  exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i .of_discrete

private lemma measurable_of_finite_fst {α β δ : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace δ] (hsng : ∀ a : α, MeasurableSet ({a} : Set α))
    {f : α × β → δ} (hf : ∀ a, Measurable fun b ↦ f (a, b)) : Measurable f := by
  intro s hs; have : Countable α := Finite.to_countable
  rw [show f ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ {b : β | f (a, b) ∈ s} by ext ⟨a, b⟩; simp]
  exact MeasurableSet.iUnion fun a ↦ (hsng a).prod (hf a hs)

private lemma indep_W {Ω ι' β : Type*} [MeasurableSpace Ω] [Finite ι'] [MeasurableSpace β]
    {P : Measure Ω} {W : Ω → ι' → Bool} {X : Ω → β} {ε : Ω → ι' → ℝ}
    (hIndep : (fun ω ↦ (W ω, X ω)) ⟂ᵢ[P] ε) (f : (ι' → Bool) → β → ℝ)
    (hf : ∀ W₀, Measurable (f W₀)) (i : ι') :
    (fun ω ↦ f (W ω) (X ω)) ⟂ᵢ[P] (fun ω ↦ ε ω i) :=
  hIndep.comp (measurable_of_finite_fst measurableSet_singleton_pi (f := fun z ↦ f z.1 z.2) hf)
    (measurable_pi_apply i)

private lemma indep_HW {Ω ι' κ' β : Type*} [MeasurableSpace Ω] [Finite ι'] [Finite κ']
    [MeasurableSpace κ'] [DiscreteMeasurableSpace κ'] [MeasurableSpace β] {P : Measure Ω}
    {H : Ω → ι' → κ'} {W : Ω → ι' → Bool} {X : Ω → β} {ε : Ω → ι' → ℝ}
    (hIndep : (fun ω ↦ ((H ω, W ω), X ω)) ⟂ᵢ[P] ε) (f : (ι' → κ') → (ι' → Bool) → β → ℝ)
    (hf : ∀ H₀ W₀, Measurable (f H₀ W₀)) (i : ι') :
    (fun ω ↦ f (H ω) (W ω) (X ω)) ⟂ᵢ[P] (fun ω ↦ ε ω i) :=
  hIndep.comp (measurable_of_finite_fst (fun p : (ι' → κ') × (ι' → Bool) ↦ by
    rw [show ({p} : Set ((ι' → κ') × (ι' → Bool))) = ({p.1} : Set _) ×ˢ {p.2} by
      ext x; simp [Prod.ext_iff]]
    exact (measurableSet_singleton_pi p.1).prod (measurableSet_singleton_pi p.2))
    (f := fun z ↦ f z.1.1 z.1.2 z.2) fun p ↦ hf p.1 p.2) (measurable_pi_apply i)

private lemma measurable_augmentVec_X {ι' : Type*} (i : ι') (o : Option γ) :
    Measurable fun X : ι' → γ → ℝ ↦ augmentVec (X i) o := by
  cases o with
  | none => exact measurable_const
  | some j => exact (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma measurable_vecMean_X (j : γ) : Measurable fun X : ι → γ → ℝ ↦ vecMean X j := by
  simp only [vecMean_apply]
  exact (Finset.measurable_sum _ fun r _ ↦
    (measurable_pi_apply j).comp (measurable_pi_apply r)).const_mul _

private lemma measurable_localOlsWeight_X [DecidableEq κ] [Fintype γ] [DecidableEq γ] (H : ι → κ)
    (W : ι → Bool) (k : κ) (w : Bool) (o : Option γ) (i : ι) :
    Measurable fun X : ι → γ → ℝ ↦ localOlsWeight H W X k w o i :=
  measurable_olsSubtypeWeight _ (M := fun X ↦ localArmDesign H W X k w)
    (fun r o' ↦ measurable_augmentVec_X r.1 o') o i

private lemma measurable_pooledOlsWeight_X [Fintype γ] [DecidableEq γ] (W : ι → Bool) (w : Bool)
    (o : Option γ) (i : ι) : Measurable fun X : ι → γ → ℝ ↦ pooledOlsWeight W X w o i :=
  measurable_olsSubtypeWeight _ (M := fun X ↦ pooledArmDesign W X w)
    (fun r o' ↦ measurable_augmentVec_X r.1 o') o i

private lemma measurable_oneHotOlsWeight_X [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    (H : ι → κ) (W : ι → Bool) (w : Bool) (s : κ ⊕ γ) (i : ι) :
    Measurable fun X : ι → γ → ℝ ↦ oneHotOlsWeight H W X w s i :=
  measurable_olsSubtypeWeight _ (M := fun X ↦ oneHotArmDesign H W X w) (fun r s' ↦ by
    cases s' with
    | inl _ => exact measurable_const
    | inr j => exact (measurable_pi_apply j).comp (measurable_pi_apply r.1)) s i

private lemma integral_sum_mul_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A ε : Ω → ι → ℝ} (hIndep : ∀ i, (fun ω ↦ A ω i) ⟂ᵢ[P] (fun ω ↦ ε ω i))
    (hA_int : ∀ i, Integrable (fun ω ↦ A ω i) P) (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P)
    (hε0 : ∀ i, ∫ ω, ε ω i ∂P = 0) :
    Integrable (fun ω ↦ ∑ i : ι, A ω i * ε ω i) P ∧ ∫ ω, (∑ i : ι, A ω i * ε ω i) ∂P = 0 := by
  have hi : ∀ i, Integrable (fun ω ↦ A ω i * ε ω i) P :=
    fun i ↦ (hIndep i).integrable_mul (hA_int i) (hε_int i)
  refine ⟨integrable_finsetSum _ fun i _ ↦ hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [(hIndep i).integral_fun_mul_eq_mul_integral (hA_int i).aestronglyMeasurable
      (hε_int i).aestronglyMeasurable, hε0 i, mul_zero]

private lemma integral_const_fixed_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (v : ℝ) (a : ι → ℝ) {ε : Ω → ι → ℝ}
    (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P) (hε0 : ∀ i, ∫ ω, ε ω i ∂P = 0)
    (hf : ∀ ω, f ω = v + ∑ i : ι, a i * ε ω i) : ∫ ω, f ω ∂P = v := by
  simp_rw [hf]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ ↦ (hε_int i).const_mul _),
    integral_const, probReal_univ, one_smul, integral_finsetSum _ fun i _ ↦ (hε_int i).const_mul _]
  simp_rw [integral_const_mul, hε0, mul_zero, Finset.sum_const_zero, add_zero]

private lemma integral_add_indep_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A ε : Ω → ι → ℝ} {f sig : Ω → ℝ} (hIndep : ∀ i, (fun ω ↦ A ω i) ⟂ᵢ[P] (fun ω ↦ ε ω i))
    (hsig : Integrable sig P) (hA_int : ∀ i, Integrable (fun ω ↦ A ω i) P)
    (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P) (hε0 : ∀ i, ∫ ω, ε ω i ∂P = 0)
    (hf : ∀ ω, f ω = sig ω + ∑ i : ι, A ω i * ε ω i) : ∫ ω, f ω ∂P = ∫ ω, sig ω ∂P := by
  obtain ⟨hni, hn0⟩ := integral_sum_mul_zero hIndep hA_int hε_int hε0
  simp_rw [hf]; rw [integral_add hsig hni, hn0, add_zero]

private lemma integral_const_of_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A ε : Ω → ι → ℝ} {f : Ω → ℝ} (v : ℝ)
    (hIndep : ∀ i, (fun ω ↦ A ω i) ⟂ᵢ[P] (fun ω ↦ ε ω i))
    (hA_int : ∀ i, Integrable (fun ω ↦ A ω i) P) (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P)
    (hε0 : ∀ i, ∫ ω, ε ω i ∂P = 0) (hf : ∀ ω, f ω = v + ∑ i : ι, A ω i * ε ω i) :
    ∫ ω, f ω ∂P = v := by
  rw [integral_add_indep_noise (sig := fun _ ↦ v) hIndep (integrable_const _) hA_int hε_int hε0 hf,
    integral_const, probReal_univ, one_smul]

private lemma integral_add_noise_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Bool → Ω → ι → ℝ} {ε : Ω → ι → ℝ} {f sig : Ω → ℝ}
    (hIndep : ∀ w i, (fun ω ↦ A w ω i) ⟂ᵢ[P] (fun ω ↦ ε ω i)) (hsig : Integrable sig P)
    (hA_int : ∀ w i, Integrable (fun ω ↦ A w ω i) P) (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P)
    (hε0 : ∀ i, ∫ ω, ε ω i ∂P = 0) (hf : ∀ ω, f ω = sig ω + ((∑ i : ι, A true ω i * ε ω i) -
      ∑ i : ι, A false ω i * ε ω i)) : ∫ ω, f ω ∂P = ∫ ω, sig ω ∂P := by
  obtain ⟨ht, ht0⟩ := integral_sum_mul_zero (hIndep true) (hA_int true) hε_int hε0
  obtain ⟨hf', hf0⟩ := integral_sum_mul_zero (hIndep false) (hA_int false) hε_int hε0
  have hd : Integrable (fun ω ↦ (∑ i : ι, A true ω i * ε ω i) - ∑ i : ι, A false ω i * ε ω i) P :=
    ht.sub hf'
  simp_rw [hf]; rw [integral_add hsig hd, integral_sub ht hf', ht0, hf0, sub_self, add_zero]

private lemma integral_ate_of_noise_diff {Ω : Type*} [MeasurableSpace Ω] [Nonempty ι] [Fintype γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ι → γ → ℝ} {c : Bool → ℝ} {β : Bool → γ → ℝ}
    {μ : γ → ℝ} {A : Bool → Ω → ι → ℝ} {ε : Ω → ι → ℝ} {f : Ω → ℝ}
    (hIndep : ∀ w i, (fun ω ↦ A w ω i) ⟂ᵢ[P] (fun ω ↦ ε ω i))
    (hX_int : ∀ i j, Integrable (fun ω ↦ X ω i j) P) (hX_mean : ∀ i j, ∫ ω, X ω i j ∂P = μ j)
    (hA_int : ∀ w i, Integrable (fun ω ↦ A w ω i) P) (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P)
    (hε0 : ∀ i, ∫ ω, ε ω i ∂P = 0)
    (hf : ∀ ω, f ω = ((c true - c false) + vecMean (X ω) ⬝ᵥ (β true - β false)) +
      ((∑ i : ι, A true ω i * ε ω i) - ∑ i : ι, A false ω i * ε ω i)) :
    ∫ ω, f ω ∂P = (c true - c false) + μ ⬝ᵥ (β true - β false) := by
  have hjm : ∀ j : γ, Integrable (fun ω ↦ vecMean (X ω) j * (β true - β false) j) P :=
    fun j ↦ ((integrable_finsetSum _ fun i _ ↦ hX_int i j).const_mul _).mul_const _
  have hdot : Integrable (fun ω ↦ vecMean (X ω) ⬝ᵥ (β true - β false)) P :=
    integrable_finsetSum _ fun j _ ↦ hjm j
  have hsig : Integrable (fun ω ↦ (c true - c false) + vecMean (X ω) ⬝ᵥ (β true - β false)) P :=
    (integrable_const _).add hdot
  rw [integral_add_noise_diff hIndep hsig hA_int hε_int hε0 hf,
    integral_add (integrable_const _) hdot, integral_const, probReal_univ, one_smul]
  congr 1; simp only [dotProduct]; rw [integral_finsetSum _ fun j _ ↦ hjm j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const]; simp_rw [vecMean_apply]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hX_int i j]
  simp_rw [hX_mean _ j, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hne]

end Helpers

/-! ### 2. Exact Error Decompositions and Fixed-Design Unbiasedness under Model (1) -/

section Model1AlgebraAndFixedDesign

variable {Ω ι κ γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]

/-- Exact Model (2) (and Model (1) for `h = 0`) error decomposition for `localOlsTheta`. -/
theorem localOlsTheta_model2_sub [DecidableEq κ] {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ}
    {Y ε : ι → ℝ} {c : Bool → ℝ} {h : κ → ℝ} {β : Bool → γ → ℝ}
    (hY : ∀ i, Y i = c (W i) + h (H i) + X i ⬝ᵥ β (W i) + ε i)
    (hfull : IsLocalFullRank H W X) (k : κ) (w : Bool) :
    localOlsTheta H W X Y k w - paramVec (c w + h k) (β w) =
      (gramMatrix (localArmDesign H W X k w))⁻¹ *ᵥ
        ((localArmDesign H W X k w)ᵀ *ᵥ localArmOutcome H W ε k w) := by
  have hy : localArmOutcome H W Y k w =
      localArmDesign H W X k w *ᵥ paramVec (c w + h k) (β w) + localArmOutcome H W ε k w := by
    ext ⟨i, hik, hiw⟩
    simp only [localArmOutcome_apply, Pi.add_apply, mulVec, localArmDesign_apply,
      dotProduct_augmentVec_paramVec, hY i, hik, hiw]
  rw [localOlsTheta_def, hy,
    multipleOlsEstimate_mulVec_add ((isLocalFullRank_iff_isUnit_det H W X).mp hfull k w),
    add_sub_cancel_left, multipleOlsEstimate_def]

/-- Exact finite-sample algebraic error decomposition for `localOlsTheta` under Model (1). -/
theorem localOlsTheta_model1_sub [DecidableEq κ] {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ}
    {Y ε : ι → ℝ} {θ : Bool → Option γ → ℝ}
    (hY : ∀ i, Y i = augmentVec (X i) ⬝ᵥ θ (W i) + ε i) (hfull : IsLocalFullRank H W X)
    (k : κ) (w : Bool) :
    localOlsTheta H W X Y k w - θ w =
      (gramMatrix (localArmDesign H W X k w))⁻¹ *ᵥ
        ((localArmDesign H W X k w)ᵀ *ᵥ localArmOutcome H W ε k w) := by
  simpa using localOlsTheta_model2_sub (c := fun w ↦ paramIntercept (θ w)) (h := fun _ ↦ 0)
    (β := fun w ↦ paramSlope (θ w)) (fun i ↦ by rw [hY i, dotProduct_augmentVec]; ring) hfull k w

/-- Exact finite-sample algebraic error decomposition for `pooledOlsTheta` under Model (1). -/
theorem pooledOlsTheta_model1_sub {W : ι → Bool} {X : ι → γ → ℝ} {Y ε : ι → ℝ}
    {θ : Bool → Option γ → ℝ} (hY : ∀ i, Y i = augmentVec (X i) ⬝ᵥ θ (W i) + ε i)
    (hfull : IsFederatedFullRank W X) (w : Bool) :
    pooledOlsTheta W X Y w - θ w =
      (gramMatrix (pooledArmDesign W X w))⁻¹ *ᵥ
        ((pooledArmDesign W X w)ᵀ *ᵥ pooledArmOutcome W ε w) := by
  have hy : pooledArmOutcome W Y w = pooledArmDesign W X w *ᵥ θ w + pooledArmOutcome W ε w := by
    ext ⟨i, hiw⟩
    simp only [pooledArmOutcome_apply, Pi.add_apply, mulVec, pooledArmDesign_apply, hY i, hiw]
  rw [pooledOlsTheta_def, hy,
    multipleOlsEstimate_mulVec_add ((isFederatedFullRank_iff_isUnit_det W X).mp hfull w),
    add_sub_cancel_left, multipleOlsEstimate_def]

/-- Exact finite-sample algebraic error decomposition for `oneShotIVWTheta` under Model (1). -/
theorem oneShotIVWTheta_model1_sub [Fintype κ] [DecidableEq κ] [Nonempty κ] {H : ι → κ}
    {W : ι → Bool} {X : ι → γ → ℝ} {Y ε : ι → ℝ} {θ : Bool → Option γ → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (hY : ∀ i, Y i = augmentVec (X i) ⬝ᵥ θ (W i) + ε i) (hfull : IsLocalFullRank H W X)
    (w : Bool) :
    oneShotIVWTheta H W X Y σ w - θ w =
      (gramMatrix (pooledArmDesign W X w))⁻¹ *ᵥ
        ((pooledArmDesign W X w)ᵀ *ᵥ pooledArmOutcome W ε w) := by
  rw [oneShotIVWTheta_eq_pooledOlsTheta Y hσ hfull w]
  exact pooledOlsTheta_model1_sub hY hfull.isFederatedFullRank w

/-- Exact finite-sample algebraic error decomposition for `oneShotSWTheta` under Model (1). -/
theorem oneShotSWTheta_model1_sub [Fintype κ] [DecidableEq κ] [Nonempty κ] {H : ι → κ}
    {W : ι → Bool} {X : ι → γ → ℝ} {Y ε : ι → ℝ} {θ : Bool → Option γ → ℝ}
    (hY : ∀ i, Y i = augmentVec (X i) ⬝ᵥ θ (W i) + ε i) (hfull : IsLocalFullRank H W X)
    (w : Bool) :
    oneShotSWTheta H W X Y w - θ w =
      ∑ k : κ, ((Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) /
        (Fintype.card {i : ι // W i = w} : ℝ)) •
          ((gramMatrix (localArmDesign H W X k w))⁻¹ *ᵥ
            ((localArmDesign H W X k w)ᵀ *ᵥ localArmOutcome H W ε k w)) := by
  have hne : Nonempty {i : ι // W i = w} := by
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    obtain ⟨⟨i, _, hiw⟩⟩ := hfull.nonempty_localArm k₀ w; exact ⟨⟨i, hiw⟩⟩
  have hθ : θ w = ∑ k : κ, ((Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) /
      (Fintype.card {i : ι // W i = w} : ℝ)) • θ w := by
    rw [← Finset.sum_smul, sum_localArm_prop_eq_one H W w hne, one_smul]
  rw [oneShotSWTheta_def]; conv_lhs => rw [hθ]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub, localOlsTheta_model1_sub hY hfull k w]

private lemma oneShotSWTheta_model1_apply_eq [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} {Y ε : ι → ℝ} {θ : Bool → Option γ → ℝ}
    (hY : ∀ i, Y i = augmentVec (X i) ⬝ᵥ θ (W i) + ε i) (hfull : IsLocalFullRank H W X)
    (w : Bool) (o : Option γ) :
    oneShotSWTheta H W X Y w o = θ w o + ∑ i : ι, oneShotSWWeight H W X w o i * ε i := by
  have hs := congr_fun (oneShotSWTheta_model1_sub hY hfull w) o
  have hloc : ∀ k, ((gramMatrix (localArmDesign H W X k w))⁻¹ *ᵥ
      ((localArmDesign H W X k w)ᵀ *ᵥ localArmOutcome H W ε k w)) o =
      ∑ i : ι, localOlsWeight H W X k w o i * ε i := fun k ↦
    multipleOlsEstimate_subtype_apply (fun r ↦ H r = k ∧ W r = w) _ ε o
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hloc] at hs
  rw [sum_mul_sum_mul] at hs; exact eq_add_of_sub_eq' hs

section FixedDesign

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : ι → κ} {W : ι → Bool}
  {X : ι → γ → ℝ} {Y ε : Ω → ι → ℝ} {θ : Bool → Option γ → ℝ}
  (hY : ∀ ω i, Y ω i = augmentVec (X i) ⬝ᵥ θ (W i) + ε ω i)
  (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P) (hε0 : ∀ i, ∫ ω, ε ω i ∂P = 0)
include hY hε_int hε0

/-- Fixed-design (conditional) unbiasedness of `localOlsTheta` under Model (1). -/
theorem integral_localOlsTheta_fixedDesign [DecidableEq κ] (hfull : IsLocalFullRank H W X)
    (k : κ) (w : Bool) (o : Option γ) : ∫ ω, localOlsTheta H W X (Y ω) k w o ∂P = θ w o :=
  integral_const_fixed_noise (θ w o) (fun i ↦ localOlsWeight H W X k w o i) hε_int hε0
    fun ω ↦ ols_apply_eq o (localOlsTheta_model1_sub (hY ω) hfull k w)

/-- Fixed-design (conditional) unbiasedness of `pooledOlsTheta` under Model (1). -/
theorem integral_pooledOlsTheta_fixedDesign (hfull : IsFederatedFullRank W X) (w : Bool)
    (o : Option γ) : ∫ ω, pooledOlsTheta W X (Y ω) w o ∂P = θ w o :=
  integral_const_fixed_noise (θ w o) (fun i ↦ pooledOlsWeight W X w o i) hε_int hε0
    fun ω ↦ ols_apply_eq o (pooledOlsTheta_model1_sub (hY ω) hfull w)

/-- Fixed-design (conditional) unbiasedness of `oneShotIVWTheta` under Model (1). -/
theorem integral_oneShotIVWTheta_fixedDesign [Fintype κ] [DecidableEq κ] [Nonempty κ] {σ : ℝ}
    (hσ : σ ≠ 0) (hfull : IsLocalFullRank H W X) (w : Bool) (o : Option γ) :
    ∫ ω, oneShotIVWTheta H W X (Y ω) σ w o ∂P = θ w o := by
  simp_rw [oneShotIVWTheta_eq_pooledOlsTheta _ hσ hfull w]
  exact integral_pooledOlsTheta_fixedDesign hY hε_int hε0 hfull.isFederatedFullRank w o

/-- Fixed-design (conditional) unbiasedness of `oneShotSWTheta` under Model (1). -/
theorem integral_oneShotSWTheta_fixedDesign [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (hfull : IsLocalFullRank H W X) (w : Bool) (o : Option γ) :
    ∫ ω, oneShotSWTheta H W X (Y ω) w o ∂P = θ w o :=
  integral_const_fixed_noise (θ w o) (fun i ↦ oneShotSWWeight H W X w o i) hε_int hε0
    fun ω ↦ oneShotSWTheta_model1_apply_eq (hY ω) hfull w o

end FixedDesign

end Model1AlgebraAndFixedDesign

/-! ### 3. Random-Design Unbiasedness under Model (1) (and Model (2) for Local / Meta-SW) -/

section RandomDesignPooled

variable {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype γ] [DecidableEq γ]
  {P : Measure Ω} {W : Ω → ι → Bool} {X : Ω → ι → γ → ℝ} {Y ε : Ω → ι → ℝ}
  (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P) (hε0 : ∀ i, ∫ ω, ε ω i ∂P = 0)
include hε_int hε0

/-- Master random-design dot-product unbiasedness lemma (`appendix.tex:317-322`):
$\mathbb{E}[U \cdot \hat\theta_{\mathrm{pool}}^{(w)}] = \mathbb{E}[U] \cdot \theta^{(w)}$
whenever zero-mean noise `ε` is independent of `(U, W, X)`. -/
theorem integral_dotProduct_olsTheta {U : Ω → Option γ → ℝ} {θ : Bool → Option γ → ℝ} (w : Bool)
    (hY : ∀ ω i, Y ω i = augmentVec (X ω i) ⬝ᵥ θ (W ω i) + ε ω i)
    (hfull : ∀ ω, IsFederatedFullRank (W ω) (X ω)) (hIndep : (fun ω ↦ (U ω, (W ω, X ω))) ⟂ᵢ[P] ε)
    (hU_int : ∀ o, Integrable (fun ω ↦ U ω o) P)
    (hW_int : ∀ i, Integrable (fun ω ↦
      ∑ o : Option γ, U ω o * pooledOlsWeight (W ω) (X ω) w o i) P) :
    ∫ ω, U ω ⬝ᵥ pooledOlsTheta (W ω) (X ω) (Y ω) w ∂P = (fun o ↦ ∫ ω, U ω o ∂P) ⬝ᵥ θ w := by
  have hInd : (fun ω ↦ (W ω, (U ω, X ω))) ⟂ᵢ[P] ε :=
    hIndep.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) measurable_id
  have hA := fun i ↦ indep_W hInd (fun W₀ ux ↦ ∑ o, ux.1 o * pooledOlsWeight W₀ ux.2 w o i)
    (fun W₀ ↦ Finset.measurable_sum _ fun o _ ↦
      ((measurable_pi_apply o).comp measurable_fst).mul
        ((measurable_pooledOlsWeight_X W₀ w o i).comp measurable_snd)) i
  rw [integral_add_indep_noise (sig := fun ω ↦ U ω ⬝ᵥ θ w) hA
    (integrable_finsetSum _ fun o _ ↦ (hU_int o).mul_const _) hW_int hε_int hε0
    fun ω ↦ dotProduct_ols_eq (U ω) (pooledOlsTheta_model1_sub (hY ω) (hfull ω) w)]
  simp only [dotProduct]; rw [integral_finsetSum _ fun o _ ↦ (hU_int o).mul_const _]
  exact Finset.sum_congr rfl fun o _ ↦ integral_mul_const _ _

/-- Random-design unbiasedness of `pooledOlsTheta` under Model (1) (`proof:no_bias_pool`). -/
theorem integral_pooledOlsTheta_eq [IsProbabilityMeasure P] {θ : Bool → Option γ → ℝ} (w : Bool)
    (o : Option γ) (hY : ∀ ω i, Y ω i = augmentVec (X ω i) ⬝ᵥ θ (W ω i) + ε ω i)
    (hfull : ∀ ω, IsFederatedFullRank (W ω) (X ω)) (hIndep : (fun ω ↦ (W ω, X ω)) ⟂ᵢ[P] ε)
    (hW_int : ∀ i, Integrable (fun ω ↦ pooledOlsWeight (W ω) (X ω) w o i) P) :
    ∫ ω, pooledOlsTheta (W ω) (X ω) (Y ω) w o ∂P = θ w o :=
  integral_const_of_noise (θ w o)
    (fun i ↦ indep_W hIndep (fun W₀ X₀ ↦ pooledOlsWeight W₀ X₀ w o i)
      (fun W₀ ↦ measurable_pooledOlsWeight_X W₀ w o i) i)
    hW_int hε_int hε0 fun ω ↦ ols_apply_eq o (pooledOlsTheta_model1_sub (hY ω) (hfull ω) w)

/-- Random-design unbiasedness of `pooledATE` under Model (1) (homogeneous & covariate shift). -/
theorem integral_pooledATE_eq [Nonempty ι] [IsProbabilityMeasure P] {c : Bool → ℝ}
    {β : Bool → γ → ℝ} {μ : γ → ℝ}
    (hY : ∀ ω i, Y ω i = c (W ω i) + X ω i ⬝ᵥ β (W ω i) + ε ω i)
    (hfull : ∀ ω, IsFederatedFullRank (W ω) (X ω)) (hIndep : (fun ω ↦ (W ω, X ω)) ⟂ᵢ[P] ε)
    (hX_int : ∀ i j, Integrable (fun ω ↦ X ω i j) P) (hX_mean : ∀ i j, ∫ ω, X ω i j ∂P = μ j)
    (hW_int : ∀ w i, Integrable (fun ω ↦ ∑ o : Option γ,
      augmentVec (vecMean (X ω)) o * pooledOlsWeight (W ω) (X ω) w o i) P) :
    ∫ ω, pooledATE (W ω) (X ω) (Y ω) ∂P = (c true - c false) + μ ⬝ᵥ (β true - β false) := by
  let θ : Bool → Option γ → ℝ := fun w ↦ paramVec (c w) (β w)
  have hY1 : ∀ ω i, Y ω i = augmentVec (X ω i) ⬝ᵥ θ (W ω i) + ε ω i :=
    fun ω i ↦ by rw [dotProduct_augmentVec_paramVec, hY ω i]
  refine integral_ate_of_noise_diff (fun w i ↦ indep_W hIndep
    (fun W₀ X₀ ↦ ∑ o, augmentVec (vecMean X₀) o * pooledOlsWeight W₀ X₀ w o i)
    (fun W₀ ↦ Finset.measurable_sum _ fun o _ ↦ Measurable.mul (by
      cases o with | none => exact measurable_const | some j => exact measurable_vecMean_X j)
      (measurable_pooledOlsWeight_X W₀ w o i)) i) hX_int hX_mean hW_int hε_int hε0 fun ω ↦ ?_
  have h1 := dotProduct_ols_eq (augmentVec (vecMean (X ω)))
    (pooledOlsTheta_model1_sub (θ := θ) (hY1 ω) (hfull ω) true)
  have h0 := dotProduct_ols_eq (augmentVec (vecMean (X ω)))
    (pooledOlsTheta_model1_sub (θ := θ) (hY1 ω) (hfull ω) false)
  simp only [pooledATE_def, plugInGFormula_linear_eq_dotProduct, vecMean_augmentVec, dotProduct_sub,
    h1, h0, θ, dotProduct_augmentVec_paramVec, pooledOlsWeight]; ring

end RandomDesignPooled

section RandomDesignLocal

variable {Ω ι κ γ : Type*} [MeasurableSpace Ω] [Fintype ι] [Finite κ] [DecidableEq κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Fintype γ] [DecidableEq γ]
  {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → ι → κ} {W : Ω → ι → Bool}
  {X : Ω → ι → γ → ℝ} {Y ε : Ω → ι → ℝ}
  (hfull : ∀ ω, IsLocalFullRank (H ω) (W ω) (X ω))
  (hIndep : (fun ω ↦ ((H ω, W ω), X ω)) ⟂ᵢ[P] ε)
  (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P) (hε0 : ∀ i, ∫ ω, ε ω i ∂P = 0)
include hfull hIndep hε_int hε0

/-- Random-design unbiasedness of `localOlsTheta` under Model (2). -/
theorem integral_localOlsTheta_model2_eq {c : Bool → ℝ} {h : κ → ℝ} {β : Bool → γ → ℝ} (k : κ)
    (w : Bool) (o : Option γ)
    (hY : ∀ ω i, Y ω i = c (W ω i) + h (H ω i) + X ω i ⬝ᵥ β (W ω i) + ε ω i)
    (hW_int : ∀ i, Integrable (fun ω ↦ localOlsWeight (H ω) (W ω) (X ω) k w o i) P) :
    ∫ ω, localOlsTheta (H ω) (W ω) (X ω) (Y ω) k w o ∂P = paramVec (c w + h k) (β w) o :=
  integral_const_of_noise (paramVec (c w + h k) (β w) o)
    (fun i ↦ indep_HW hIndep (fun H₀ W₀ X₀ ↦ localOlsWeight H₀ W₀ X₀ k w o i)
      (fun H₀ W₀ ↦ measurable_localOlsWeight_X H₀ W₀ k w o i) i)
    hW_int hε_int hε0 fun ω ↦ ols_apply_eq o (localOlsTheta_model2_sub (hY ω) (hfull ω) k w)

/-- Random-design unbiasedness of `localOlsTheta` under Model (1) (`proof:no_bias_pool`). -/
theorem integral_localOlsTheta_eq {θ : Bool → Option γ → ℝ} (k : κ) (w : Bool) (o : Option γ)
    (hY : ∀ ω i, Y ω i = augmentVec (X ω i) ⬝ᵥ θ (W ω i) + ε ω i)
    (hW_int : ∀ i, Integrable (fun ω ↦ localOlsWeight (H ω) (W ω) (X ω) k w o i) P) :
    ∫ ω, localOlsTheta (H ω) (W ω) (X ω) (Y ω) k w o ∂P = θ w o := by
  simpa using integral_localOlsTheta_model2_eq hfull hIndep hε_int hε0
    (c := fun w ↦ paramIntercept (θ w)) (h := fun _ ↦ 0) (β := fun w ↦ paramSlope (θ w)) k w o
    (fun ω i ↦ by rw [hY ω i, dotProduct_augmentVec]; ring) hW_int

/-- Random-design unbiasedness of `localATE k` under Model (2)
(`prop:meta_study_effects_intercepts`). -/
theorem integral_localATE_model2_eq {c : Bool → ℝ} {h : κ → ℝ} {β : Bool → γ → ℝ} {μ_k : γ → ℝ}
    (k : κ) (hY : ∀ ω i, Y ω i = c (W ω i) + h (H ω i) + X ω i ⬝ᵥ β (W ω i) + ε ω i)
    (hX_int : ∀ j, Integrable (fun ω ↦ vecMean (fun i : {i : ι // H ω i = k} ↦ X ω i.1) j) P)
    (hX_mean : ∀ j, ∫ ω, vecMean (fun i : {i : ι // H ω i = k} ↦ X ω i.1) j ∂P = μ_k j)
    (hW_int : ∀ w i, Integrable (fun ω ↦ ∑ o : Option γ,
      augmentVec (vecMean (fun r : {r : ι // H ω r = k} ↦ X ω r.1)) o *
        localOlsWeight (H ω) (W ω) (X ω) k w o i) P) :
    ∫ ω, localATE (H ω) (W ω) (X ω) (Y ω) k ∂P =
      (c true - c false) + μ_k ⬝ᵥ (β true - β false) := by
  have hA := fun w i ↦ indep_HW hIndep (fun H₀ W₀ X₀ ↦ ∑ o,
    augmentVec (vecMean (fun r : {r : ι // H₀ r = k} ↦ X₀ r.1)) o * localOlsWeight H₀ W₀ X₀ k w o i)
    (fun H₀ W₀ ↦ Finset.measurable_sum _ fun o _ ↦ Measurable.mul (by
      cases o with
      | none => exact measurable_const
      | some j =>
        simp only [augmentVec_some, vecMean_apply]
        exact (Finset.measurable_sum (Finset.univ : Finset {r : ι // H₀ r = k}) fun r _ ↦
          measurable_augmentVec_X r.1 (some j)).const_mul _)
      (measurable_localOlsWeight_X H₀ W₀ k w o i)) i
  have hdot : Integrable (fun ω ↦ vecMean (fun r : {r : ι // H ω r = k} ↦ X ω r.1) ⬝ᵥ
      (β true - β false)) P := integrable_finsetSum _ fun j _ ↦ (hX_int j).mul_const _
  have hsig : Integrable (fun ω ↦ (c true - c false) +
      vecMean (fun r : {r : ι // H ω r = k} ↦ X ω r.1) ⬝ᵥ (β true - β false)) P :=
    (integrable_const _).add hdot
  rw [integral_add_noise_diff hA hsig hW_int hε_int hε0 fun ω ↦ by
      have := (hfull ω).nonempty_study k
      have h1 := dotProduct_ols_eq (augmentVec (vecMean (fun r : {r : ι // H ω r = k} ↦ X ω r.1)))
        (localOlsTheta_model2_sub (hY ω) (hfull ω) k true)
      have h0 := dotProduct_ols_eq (augmentVec (vecMean (fun r : {r : ι // H ω r = k} ↦ X ω r.1)))
        (localOlsTheta_model2_sub (hY ω) (hfull ω) k false)
      simp only [localATE_def, plugInGFormula_linear_eq_dotProduct, vecMean_augmentVec,
        dotProduct_sub, h1, h0, dotProduct_augmentVec_paramVec, localOlsWeight]; ring]
  rw [integral_add (integrable_const _) hdot, integral_const, probReal_univ, one_smul]
  congr 1; simp only [dotProduct]; rw [integral_finsetSum _ fun j _ ↦ (hX_int j).mul_const _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, hX_mean j]

/-- Random-design unbiasedness of `localATE k` under Model (1) (`appendix.tex:324-329`). -/
theorem integral_localATE_eq {c : Bool → ℝ} {β : Bool → γ → ℝ} {μ_k : γ → ℝ} (k : κ)
    (hY : ∀ ω i, Y ω i = c (W ω i) + X ω i ⬝ᵥ β (W ω i) + ε ω i)
    (hX_int : ∀ j, Integrable (fun ω ↦ vecMean (fun i : {i : ι // H ω i = k} ↦ X ω i.1) j) P)
    (hX_mean : ∀ j, ∫ ω, vecMean (fun i : {i : ι // H ω i = k} ↦ X ω i.1) j ∂P = μ_k j)
    (hW_int : ∀ w i, Integrable (fun ω ↦ ∑ o : Option γ,
      augmentVec (vecMean (fun r : {r : ι // H ω r = k} ↦ X ω r.1)) o *
        localOlsWeight (H ω) (W ω) (X ω) k w o i) P) :
    ∫ ω, localATE (H ω) (W ω) (X ω) (Y ω) k ∂P =
      (c true - c false) + μ_k ⬝ᵥ (β true - β false) :=
  integral_localATE_model2_eq hfull hIndep hε_int hε0 (h := fun _ ↦ 0) k
    (fun ω i ↦ by simpa using hY ω i) hX_int hX_mean hW_int

end RandomDesignLocal

section RandomDesignMultiStudy

variable {Ω ι κ γ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [Fintype γ] [DecidableEq γ] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : Ω → ι → κ} {W : Ω → ι → Bool} {X : Ω → ι → γ → ℝ} {Y ε : Ω → ι → ℝ}
  (hfull : ∀ ω, IsLocalFullRank (H ω) (W ω) (X ω))
  (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P) (hε0 : ∀ i, ∫ ω, ε ω i ∂P = 0)
include hfull hε_int hε0

/-- Random-design unbiasedness of `oneShotIVWTheta` under Model (1). -/
theorem integral_oneShotIVWTheta_eq [Nonempty κ] {θ : Bool → Option γ → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (w : Bool) (o : Option γ) (hY : ∀ ω i, Y ω i = augmentVec (X ω i) ⬝ᵥ θ (W ω i) + ε ω i)
    (hIndep : (fun ω ↦ (W ω, X ω)) ⟂ᵢ[P] ε)
    (hW_int : ∀ i, Integrable (fun ω ↦ pooledOlsWeight (W ω) (X ω) w o i) P) :
    ∫ ω, oneShotIVWTheta (H ω) (W ω) (X ω) (Y ω) σ w o ∂P = θ w o := by
  simp_rw [fun ω ↦ congr_fun (oneShotIVWTheta_eq_pooledOlsTheta (Y ω) hσ (hfull ω) w) o]
  exact integral_pooledOlsTheta_eq hε_int hε0 w o hY (fun ω ↦ (hfull ω).isFederatedFullRank) hIndep
    hW_int

/-- Random-design unbiasedness of `oneShotIVWATE` under Model (1). -/
theorem integral_oneShotIVWATE_eq [Nonempty ι] [Nonempty κ] {c : Bool → ℝ} {β : Bool → γ → ℝ}
    {μ : γ → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (hY : ∀ ω i, Y ω i = c (W ω i) + X ω i ⬝ᵥ β (W ω i) + ε ω i)
    (hIndep : (fun ω ↦ (W ω, X ω)) ⟂ᵢ[P] ε)
    (hX_int : ∀ i j, Integrable (fun ω ↦ X ω i j) P) (hX_mean : ∀ i j, ∫ ω, X ω i j ∂P = μ j)
    (hW_int : ∀ w i, Integrable (fun ω ↦ ∑ o : Option γ,
      augmentVec (vecMean (X ω)) o * pooledOlsWeight (W ω) (X ω) w o i) P) :
    ∫ ω, oneShotIVWATE (H ω) (W ω) (X ω) (Y ω) σ ∂P =
      (c true - c false) + μ ⬝ᵥ (β true - β false) := by
  simp_rw [fun ω ↦ oneShotIVWATE_eq_pooledATE (Y ω) hσ (hfull ω)]
  exact integral_pooledATE_eq hε_int hε0 hY (fun ω ↦ (hfull ω).isFederatedFullRank) hIndep hX_int
    hX_mean hW_int

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
  (hIndep : (fun ω ↦ ((H ω, W ω), X ω)) ⟂ᵢ[P] ε)
include hIndep

/-- Random-design unbiasedness of `oneShotSWTheta` under Model (1) (`appendix.tex:211-218`). -/
theorem integral_oneShotSWTheta_eq [Nonempty κ] {θ : Bool → Option γ → ℝ} (w : Bool) (o : Option γ)
    (hY : ∀ ω i, Y ω i = augmentVec (X ω i) ⬝ᵥ θ (W ω i) + ε ω i)
    (hW_int : ∀ i, Integrable (fun ω ↦ oneShotSWWeight (H ω) (W ω) (X ω) w o i) P) :
    ∫ ω, oneShotSWTheta (H ω) (W ω) (X ω) (Y ω) w o ∂P = θ w o :=
  integral_const_of_noise (θ w o)
    (fun i ↦ indep_HW hIndep (fun H₀ W₀ X₀ ↦ oneShotSWWeight H₀ W₀ X₀ w o i)
      (fun H₀ W₀ ↦ Finset.measurable_sum _ fun k _ ↦
        (measurable_localOlsWeight_X H₀ W₀ k w o i).const_mul _) i)
    hW_int hε_int hε0 fun ω ↦ oneShotSWTheta_model1_apply_eq (hY ω) (hfull ω) w o

/-- Random-design unbiasedness of `oneShotSWATE` under Model (1) (`appendix.tex:339-346`). -/
theorem integral_oneShotSWATE_eq [Nonempty ι] [Nonempty κ] {c : Bool → ℝ} {β : Bool → γ → ℝ}
    {μ : γ → ℝ} (hY : ∀ ω i, Y ω i = c (W ω i) + X ω i ⬝ᵥ β (W ω i) + ε ω i)
    (hX_int : ∀ i j, Integrable (fun ω ↦ X ω i j) P) (hX_mean : ∀ i j, ∫ ω, X ω i j ∂P = μ j)
    (hW_int : ∀ w i, Integrable (fun ω ↦ ∑ o : Option γ,
      augmentVec (vecMean (X ω)) o * oneShotSWWeight (H ω) (W ω) (X ω) w o i) P) :
    ∫ ω, oneShotSWATE (H ω) (W ω) (X ω) (Y ω) ∂P =
      (c true - c false) + μ ⬝ᵥ (β true - β false) := by
  let θ : Bool → Option γ → ℝ := fun w ↦ paramVec (c w) (β w)
  have hY1 : ∀ ω i, Y ω i = augmentVec (X ω i) ⬝ᵥ θ (W ω i) + ε ω i :=
    fun ω i ↦ by rw [dotProduct_augmentVec_paramVec, hY ω i]
  refine integral_ate_of_noise_diff (fun w i ↦ indep_HW hIndep
    (fun H₀ W₀ X₀ ↦ ∑ o, augmentVec (vecMean X₀) o * oneShotSWWeight H₀ W₀ X₀ w o i)
    (fun H₀ W₀ ↦ Finset.measurable_sum _ fun o _ ↦ Measurable.mul (by
      cases o with | none => exact measurable_const | some j => exact measurable_vecMean_X j)
      (Finset.measurable_sum _ fun k _ ↦
        (measurable_localOlsWeight_X H₀ W₀ k w o i).const_mul _)) i)
    hX_int hX_mean hW_int hε_int hε0 fun ω ↦ ?_
  have harm : ∀ w, augmentVec (vecMean (X ω)) ⬝ᵥ oneShotSWTheta (H ω) (W ω) (X ω) (Y ω) w =
      c w + vecMean (X ω) ⬝ᵥ β w + ∑ i : ι, (∑ o : Option γ,
        augmentVec (vecMean (X ω)) o * oneShotSWWeight (H ω) (W ω) (X ω) w o i) * ε ω i := by
    intro w; have hpt := fun o ↦ oneShotSWTheta_model1_apply_eq (θ := θ) (hY1 ω) (hfull ω) w o
    simp only [dotProduct, hpt, mul_add, Finset.sum_add_distrib]
    rw [sum_mul_sum_mul]; congr 1
    simp [θ]
  rw [oneShotSWATE_def, fedSWATE_eq_plugInGFormula, plugInGFormula_linear_eq_dotProduct,
    vecMean_augmentVec, dotProduct_sub, harm true, harm false, dotProduct_sub]; ring

/-- Random-design unbiasedness of `metaSWATE` under Model (2)
(`prop:meta_study_effects_intercepts`), covering homogeneous and covariate-shift sampling. -/
theorem integral_metaSWATE_model2_eq [Nonempty ι] {c : Bool → ℝ} {h : κ → ℝ} {β : Bool → γ → ℝ}
    {μ : γ → ℝ} (hY : ∀ ω i, Y ω i = c (W ω i) + h (H ω i) + X ω i ⬝ᵥ β (W ω i) + ε ω i)
    (hX_int : ∀ i j, Integrable (fun ω ↦ X ω i j) P) (hX_mean : ∀ i j, ∫ ω, X ω i j ∂P = μ j)
    (hW_int : ∀ w i, Integrable (fun ω ↦ ∑ k : κ, (Fintype.card ι : ℝ)⁻¹ * ∑ o : Option γ,
      (∑ r : {r : ι // H ω r = k}, augmentVec (X ω r.1) o) *
        localOlsWeight (H ω) (W ω) (X ω) k w o i) P) :
    ∫ ω, metaSWATE (H ω) (W ω) (X ω) (Y ω) ∂P =
      (c true - c false) + μ ⬝ᵥ (β true - β false) := by
  refine integral_ate_of_noise_diff (fun w i ↦ indep_HW hIndep
    (fun H₀ W₀ X₀ ↦ ∑ k : κ, (Fintype.card ι : ℝ)⁻¹ * ∑ o : Option γ,
      (∑ r : {r : ι // H₀ r = k}, augmentVec (X₀ r.1) o) * localOlsWeight H₀ W₀ X₀ k w o i)
    (fun H₀ W₀ ↦ Finset.measurable_sum _ fun k _ ↦ (Finset.measurable_sum _ fun o _ ↦
      (Finset.measurable_sum _ fun r _ ↦ measurable_augmentVec_X r.1 o).mul
        (measurable_localOlsWeight_X H₀ W₀ k w o i)).const_mul _) i)
    hX_int hX_mean hW_int hε_int hε0 fun ω ↦ ?_
  have hterm : ∀ k, ((Fintype.card {i : ι // H ω i = k} : ℝ) / (Fintype.card ι : ℝ)) *
      localATE (H ω) (W ω) (X ω) (Y ω) k =
      ((Fintype.card ι : ℝ)⁻¹ * ∑ r : {r : ι // H ω r = k},
        ((c true - c false) + X ω r.1 ⬝ᵥ (β true - β false))) +
      (((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∑ o : Option γ, (∑ r : {r : ι // H ω r = k},
          augmentVec (X ω r.1) o) * localOlsWeight (H ω) (W ω) (X ω) k true o i) * ε ω i) -
       ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∑ o : Option γ, (∑ r : {r : ι // H ω r = k},
          augmentVec (X ω r.1) o) * localOlsWeight (H ω) (W ω) (X ω) k false o i) * ε ω i)) := by
    intro k
    have hnk : (Fintype.card {i : ι // H ω i = k} : ℝ) ≠ 0 := by
      have := (hfull ω).nonempty_study k; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let u : Option γ → ℝ := fun o ↦ ∑ r : {r : ι // H ω r = k}, augmentVec (X ω r.1) o
    have hcancel : ∀ v : Option γ → ℝ, ((Fintype.card {i : ι // H ω i = k} : ℝ) /
        (Fintype.card ι : ℝ)) * (vecMean (fun r : {r : ι // H ω r = k} ↦
          augmentVec (X ω r.1)) ⬝ᵥ v) = (Fintype.card ι : ℝ)⁻¹ * (u ⬝ᵥ v) := fun v ↦ by
      simp only [vecMean_apply, dotProduct, u]; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ ↦ by field_simp [hnk]
    have h1 := dotProduct_ols_eq u (localOlsTheta_model2_sub (hY ω) (hfull ω) k true)
    have h0 := dotProduct_ols_eq u (localOlsTheta_model2_sub (hY ω) (hfull ω) k false)
    have hu : u ⬝ᵥ paramVec (c true + h k) (β true) - u ⬝ᵥ paramVec (c false + h k) (β false) =
        ∑ r : {r : ι // H ω r = k}, ((c true - c false) + X ω r.1 ⬝ᵥ (β true - β false)) := by
      have hdot : ∀ c' β', u ⬝ᵥ paramVec c' β' =
          ∑ r : {r : ι // H ω r = k}, (c' + X ω r.1 ⬝ᵥ β') := fun c' β' ↦ by
        simp only [u, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ dotProduct_augmentVec_paramVec (X ω r.1) c' β'
      rw [hdot, hdot, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [dotProduct_sub]; ring
    rw [localATE_def, plugInGFormula_linear_eq_dotProduct, hcancel, dotProduct_sub, h1, h0, ← hu]
    simp only [localOlsWeight, u]; ring
  rw [metaSWATE_def]; simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_mul_sum_mul, sum_mul_sum_mul]
  congr 1; rw [← Finset.mul_sum,
    ← sum_univ_eq_sum_study (H ω) (fun r ↦ (c true - c false) + X ω r ⬝ᵥ (β true - β false)),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
    ← scalarMean_def, scalarMean_dotProduct]
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  congr 1; field_simp [hne]

/-- Random-design unbiasedness of `metaSWATE` under Model (1) (homogeneous & covariate shift). -/
theorem integral_metaSWATE_eq [Nonempty ι] {c : Bool → ℝ} {β : Bool → γ → ℝ} {μ : γ → ℝ}
    (hY : ∀ ω i, Y ω i = c (W ω i) + X ω i ⬝ᵥ β (W ω i) + ε ω i)
    (hX_int : ∀ i j, Integrable (fun ω ↦ X ω i j) P) (hX_mean : ∀ i j, ∫ ω, X ω i j ∂P = μ j)
    (hW_int : ∀ w i, Integrable (fun ω ↦ ∑ k : κ, (Fintype.card ι : ℝ)⁻¹ * ∑ o : Option γ,
      (∑ r : {r : ι // H ω r = k}, augmentVec (X ω r.1) o) *
        localOlsWeight (H ω) (W ω) (X ω) k w o i) P) :
    ∫ ω, metaSWATE (H ω) (W ω) (X ω) (Y ω) ∂P =
      (c true - c false) + μ ⬝ᵥ (β true - β false) :=
  integral_metaSWATE_model2_eq hfull hε_int hε0 hIndep (h := fun _ ↦ 0)
    (fun ω i ↦ by simpa using hY ω i) hX_int hX_mean hW_int

end RandomDesignMultiStudy

/-! ### 4. Bias of `metaIVWATE` and `diffInMeans` under Covariate Shift -/

section MetaIVWAndDMBias

/-- Expectation of a deterministically weighted meta-analysis estimator. -/
theorem integral_metaWeightedATE_eq {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] {P : Measure Ω}
    (u : κ → ℝ) {T : κ → Ω → ℝ} {τ : κ → ℝ} (hT_int : ∀ k, Integrable (T k) P)
    (hT_mean : ∀ k, ∫ ω, T k ω ∂P = τ k) :
    ∫ ω, metaWeightedATE u (fun k ↦ T k ω) ∂P = ∑ k : κ, u k * τ k := by
  simp only [metaWeightedATE_def]; rw [integral_finsetSum _ fun k _ ↦ (hT_int k).const_mul (u k)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, hT_mean k]

/-- Exact bias formula for a weighted meta-analysis estimator under covariate shift. -/
theorem bias_metaWeightedATE {κ : Type*} [Fintype κ] (u ρ τ : κ → ℝ) :
    (∑ k : κ, u k * τ k) - (∑ k : κ, ρ k * τ k) = ∑ k : κ, (u k - ρ k) * τ k := by
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Concrete 2-study witness of nonzero Meta-IVW bias under covariate shift. -/
theorem exists_metaIVW_bias_ne_zero :
    ∃ (ρ p : Fin 2 → ℝ) (μ : Fin 2 → Fin 1 → ℝ) (S : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (σ : ℝ) (c : Bool → ℝ) (β : Bool → Fin 1 → ℝ),
      (∀ k, 0 < ρ k) ∧ (∑ k, ρ k = 1) ∧ (∀ k, 0 < p k ∧ p k < 1) ∧ (∀ k, (S k).PosDef) ∧
      0 < σ ∧ μ 0 ≠ μ 1 ∧ p 0 ≠ p 1 ∧
      let dβ := β true - β false
      let τ : Fin 2 → ℝ := fun k ↦ (c true - c false) + μ k ⬝ᵥ dβ
      let v : Fin 2 → ℝ := fun k ↦ aVarLocal σ (p k) (S k) dβ / ρ k
      let ω_IVW : Fin 2 → ℝ := fun k ↦ (v k)⁻¹ / ∑ l, (v l)⁻¹
      metaIVWATE v τ - ∑ k, ρ k * τ k ≠ 0 ∧ ∑ k, (ω_IVW k - ρ k) * τ k ≠ 0 := by
  let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let p : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  let μ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 0 else 1
  let S : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let c : Bool → ℝ := fun _ ↦ 0; let β : Bool → Fin 1 → ℝ := fun w _ ↦ if w then 1 else 0
  refine ⟨ρ, p, μ, S, 1, c, β, fun k ↦ by fin_cases k <;> norm_num [ρ],
    by norm_num [Fin.sum_univ_two, ρ], fun k ↦ by fin_cases k <;> norm_num [p],
    fun _ ↦ Matrix.PosDef.one, by norm_num, fun h ↦ by have := congr_fun h 0; norm_num [μ] at this,
    by norm_num [p], ?_⟩
  constructor <;> norm_num [metaIVWATE_def, aVarLocal_def, quadForm_def, Fin.sum_univ_two,
    Fin.sum_univ_one, dotProduct, mulVec, ρ, p, μ, S, c, β]

/-- Under equal treatment probabilities $p_k = p_0$, posterior study weights equal prior weights. -/
lemma armStudyWeight_of_const_p {κ : Type*} [Fintype κ] {ρ p : κ → ℝ} {p₀ : ℝ}
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hp : ∀ k, p k = p₀)
    (w : Bool) (k : κ) : armStudyWeight ρ p w k = ρ k := by
  have hpool : pooledTreatProb ρ p = p₀ := by
    rw [pooledTreatProb_def]; simp_rw [hp, ← Finset.sum_mul, hρsum, one_mul]
  rw [armStudyWeight_def, hp k, hpool]
  cases w with
  | true => exact mul_div_cancel_right₀ (ρ k) hp0.ne'
  | false => exact mul_div_cancel_right₀ (ρ k) (sub_pos.mpr hp1).ne'

/-- Population Difference-in-Means bias decomposition under covariate shift (`appendix.tex:126`). -/
theorem diffInMeans_pop_bias_covariateShift {κ γ : Type*} [Fintype κ] [Fintype γ]
    (ρ p : κ → ℝ) (μ : κ → γ → ℝ) (c : Bool → ℝ) (β : Bool → γ → ℝ) :
    ((c true + mixtureMean (armStudyWeight ρ p true) μ ⬝ᵥ β true) -
      (c false + mixtureMean (armStudyWeight ρ p false) μ ⬝ᵥ β false)) -
      ((c true - c false) + mixtureMean ρ μ ⬝ᵥ (β true - β false)) =
      (mixtureMean (armStudyWeight ρ p true) μ - mixtureMean ρ μ) ⬝ᵥ β true -
        (mixtureMean (armStudyWeight ρ p false) μ - mixtureMean ρ μ) ⬝ᵥ β false := by
  rw [sub_dotProduct, sub_dotProduct, dotProduct_sub]; ring

/-- Population Difference-in-Means bias vanishes when $p_k = p_0$ for all $k$. -/
theorem diffInMeans_pop_bias_eq_zero_of_const_p {κ γ : Type*} [Fintype κ] [Fintype γ]
    {ρ p : κ → ℝ} {p₀ : ℝ} (hρsum : ∑ k : κ, ρ k = 1) (hp0 : 0 < p₀) (hp1 : p₀ < 1)
    (hp : ∀ k, p k = p₀) (μ : κ → γ → ℝ) (c : Bool → ℝ) (β : Bool → γ → ℝ) :
    ((c true + mixtureMean (armStudyWeight ρ p true) μ ⬝ᵥ β true) -
      (c false + mixtureMean (armStudyWeight ρ p false) μ ⬝ᵥ β false)) -
      ((c true - c false) + mixtureMean ρ μ ⬝ᵥ (β true - β false)) = 0 := by
  rw [diffInMeans_pop_bias_covariateShift,
    funext (armStudyWeight_of_const_p hρsum hp0 hp1 hp true),
    funext (armStudyWeight_of_const_p hρsum hp0 hp1 hp false)]; simp

/-- Population Difference-in-Means bias vanishes when $\mu_k = \mu_0$ for all $k$. -/
theorem diffInMeans_pop_bias_eq_zero_of_const_mean {κ γ : Type*} [Fintype κ] [Nonempty κ]
    [Fintype γ] {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1)
    (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) {μ : κ → γ → ℝ} {μ₀ : γ → ℝ}
    (hμ : ∀ k, μ k = μ₀) (c : Bool → ℝ) (β : Bool → γ → ℝ) :
    ((c true + mixtureMean (armStudyWeight ρ p true) μ ⬝ᵥ β true) -
      (c false + mixtureMean (armStudyWeight ρ p false) μ ⬝ᵥ β false)) -
      ((c true - c false) + mixtureMean ρ μ ⬝ᵥ (β true - β false)) = 0 := by
  have hm : ∀ w : κ → ℝ, (∑ k : κ, w k = 1) → mixtureMean w μ = μ₀ := fun w hw ↦ by
    ext j; simp only [mixtureMean_apply, hμ, ← Finset.sum_mul, hw, one_mul]
  rw [diffInMeans_pop_bias_covariateShift, hm _ hρsum,
    hm _ (sum_armStudyWeight hρ hρsum hp0 hp1 true),
    hm _ (sum_armStudyWeight hρ hρsum hp0 hp1 false)]; simp

/-- Concrete 2-study witness of nonzero Difference-in-Means bias under covariate shift. -/
theorem exists_diffInMeans_pop_bias_ne_zero :
    ∃ (ρ p : Fin 2 → ℝ) (μ : Fin 2 → Fin 1 → ℝ) (c : Bool → ℝ) (β : Bool → Fin 1 → ℝ),
      (∀ k, 0 < ρ k) ∧ (∑ k, ρ k = 1) ∧ (∀ k, 0 < p k ∧ p k < 1) ∧ p 0 ≠ p 1 ∧ μ 0 ≠ μ 1 ∧
      ((c true + mixtureMean (armStudyWeight ρ p true) μ ⬝ᵥ β true) -
        (c false + mixtureMean (armStudyWeight ρ p false) μ ⬝ᵥ β false)) -
        ((c true - c false) + mixtureMean ρ μ ⬝ᵥ (β true - β false)) ≠ 0 := by
  let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let μ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 0 else 1
  let c : Bool → ℝ := fun _ ↦ 0; let β : Bool → Fin 1 → ℝ := fun _ _ ↦ 1
  refine ⟨ρ, p, μ, c, β, fun k ↦ by fin_cases k <;> norm_num [ρ],
    by norm_num [Fin.sum_univ_two, ρ], fun k ↦ by fin_cases k <;> norm_num [p],
    by norm_num [p], fun h ↦ by have := congr_fun h 0; norm_num [μ] at this, ?_⟩
  norm_num [mixtureMean_apply, armStudyWeight_def, pooledTreatProb_def, Fin.sum_univ_two,
    Fin.sum_univ_one, dotProduct, ρ, p, μ, c, β]

end MetaIVWAndDMBias

/-! ### 5. Study-Effects Model (2): Meta, Unadjusted Pooled Bias, and Adjusted Estimators -/

section StudyEffectsModel2Algebra

variable {Ω ι κ γ : Type*}

/-- Under Model (2), `h k` cancels identically in $\hat\theta_k^{(1)} - \hat\theta_k^{(0)}$. -/
theorem localOlsTheta_model2_diff [Fintype ι] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} {Y ε : ι → ℝ} {c : Bool → ℝ} {h : κ → ℝ}
    {β : Bool → γ → ℝ} (hY : ∀ i, Y i = c (W i) + h (H i) + X i ⬝ᵥ β (W i) + ε i)
    (hfull : IsLocalFullRank H W X) (k : κ) :
    localOlsTheta H W X Y k true - localOlsTheta H W X Y k false =
      paramVec (c true - c false) (β true - β false) +
        (multipleOlsEstimate (localArmDesign H W X k true) (localArmOutcome H W ε k true) -
          multipleOlsEstimate (localArmDesign H W X k false) (localArmOutcome H W ε k false)) := by
  have h1 := localOlsTheta_model2_sub hY hfull k true
  have h0 := localOlsTheta_model2_sub hY hfull k false
  ext o; have h1o := congr_fun h1 o; have h0o := congr_fun h0 o
  simp only [Pi.sub_apply, Pi.add_apply, multipleOlsEstimate_def] at h1o h0o ⊢
  cases o <;> simp only [paramVec_none, paramVec_some, Pi.sub_apply] at h1o h0o ⊢ <;> linarith

/-- **Study-effect meta unbiasedness** (`prop:meta_study_effects_intercepts`,
`appendix.tex:787-808`): under Model (2) with common local ATE $\tau$, any weighted meta estimator
with weights summing to `1` is unbiased for $\tau$. -/
theorem integral_metaWeightedATE_model2_eq [MeasurableSpace Ω] [Fintype κ] {P : Measure Ω}
    {u : κ → ℝ} (hu : ∑ k : κ, u k = 1) {T : κ → Ω → ℝ} {τ : ℝ}
    (hT_int : ∀ k, Integrable (T k) P) (hT_mean : ∀ k, ∫ ω, T k ω ∂P = τ) :
    ∫ ω, metaWeightedATE u (fun k ↦ T k ω) ∂P = τ := by
  rw [integral_metaWeightedATE_eq u hT_int hT_mean, ← Finset.sum_mul, hu, one_mul]

/-- Unbiasedness of `metaIVWATE` under Model (2) when all local ATEs equal $\tau$. -/
theorem integral_metaIVWATE_model2_eq [MeasurableSpace Ω] [Fintype κ] [Nonempty κ] {P : Measure Ω}
    {v : κ → ℝ} (hv : ∀ k, 0 < v k) {T : κ → Ω → ℝ} {τ : ℝ}
    (hT_int : ∀ k, Integrable (T k) P) (hT_mean : ∀ k, ∫ ω, T k ω ∂P = τ) :
    ∫ ω, metaIVWATE v (fun k ↦ T k ω) ∂P = τ := by
  have hpos : 0 < ∑ k : κ, (v k)⁻¹ :=
    Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hv k)) Finset.univ_nonempty
  have heq : ∀ ω, metaIVWATE v (fun k ↦ T k ω) =
      metaWeightedATE (fun k ↦ (v k)⁻¹ / ∑ l : κ, (v l)⁻¹) (fun k ↦ T k ω) := fun ω ↦ by
    rw [metaIVWATE_def, metaWeightedATE_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [heq]
  exact integral_metaWeightedATE_model2_eq
    (by rw [← Finset.sum_div, div_self hpos.ne']) hT_int hT_mean

/-- Exact finite-sample pooled intercept identity under Model (2) (`appendix.tex:827-830`). -/
theorem paramIntercept_pooledOlsTheta_model2 [Fintype ι] [Fintype γ] [DecidableEq γ]
    {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} {Y ε : ι → ℝ} {c : Bool → ℝ} {h : κ → ℝ}
    {β : Bool → γ → ℝ} (hY : ∀ i, Y i = c (W i) + h (H i) + X i ⬝ᵥ β (W i) + ε i)
    (hfull : IsFederatedFullRank W X) (w : Bool) :
    paramIntercept (pooledOlsTheta W X Y w) =
      c w + scalarMean (fun i : {i : ι // W i = w} ↦ h (H i.1)) +
        scalarMean (pooledArmOutcome W ε w) +
        vecMean (fun i : {i : ι // W i = w} ↦ X i.1) ⬝ᵥ
          (β w - paramSlope (pooledOlsTheta W X Y w)) := by
  have hne : (Fintype.card {i : ι // W i = w} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_of_lt_of_le Fintype.card_pos (hfull.card_le w)).ne'
  have hnorm := congr_fun (gramMatrix_mulVec_multipleOlsEstimate (y := pooledArmOutcome W Y w)
    ((isFederatedFullRank_iff_isUnit_det W X).mp hfull w)) none
  have h1st : paramIntercept (pooledOlsTheta W X Y w) = scalarMean (pooledArmOutcome W Y w) -
      vecMean (fun i : {i : ι // W i = w} ↦ X i.1) ⬝ᵥ paramSlope (pooledOlsTheta W X Y w) := by
    have hL : (gramMatrix (pooledArmDesign W X w) *ᵥ pooledOlsTheta W X Y w) none =
        (Fintype.card {i : ι // W i = w} : ℝ) * (paramIntercept (pooledOlsTheta W X Y w) +
          vecMean (fun i : {i : ι // W i = w} ↦ X i.1) ⬝ᵥ paramSlope (pooledOlsTheta W X Y w)) := by
      simp only [mulVec, dotProduct, gramMatrix_apply, pooledArmDesign_apply, augmentVec_none,
        one_mul, Fintype.sum_option, augmentVec_some, paramIntercept_def, paramSlope_def,
        vecMean_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hsw : ∑ j : γ, (∑ i : {i : ι // W i = w}, X i.1 j) * pooledOlsTheta W X Y w (some j) =
          (Fintype.card {i : ι // W i = w} : ℝ) * ∑ j : γ,
            ((Fintype.card {i : ι // W i = w} : ℝ)⁻¹ * ∑ i : {i : ι // W i = w}, X i.1 j) *
              pooledOlsTheta W X Y w (some j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hne]
      rw [hsw]; ring
    have hR : ((pooledArmDesign W X w)ᵀ *ᵥ pooledArmOutcome W Y w) none =
        (Fintype.card {i : ι // W i = w} : ℝ) * scalarMean (pooledArmOutcome W Y w) := by
      simp only [mulVec, dotProduct, Matrix.transpose_apply, pooledArmDesign_apply, augmentVec_none,
        one_mul, scalarMean_def]; field_simp [hne]
    rw [← pooledOlsTheta_def] at hnorm; rw [hL, hR] at hnorm; linarith [mul_left_cancel₀ hne hnorm]
  rw [h1st, dotProduct_sub]
  have hYpt : ∀ i : {i : ι // W i = w}, Y i.1 = c w + h (H i.1) + X i.1 ⬝ᵥ β w + ε i.1 :=
    fun i ↦ by rw [hY i.1, i.2]
  have hYm : scalarMean (pooledArmOutcome W Y w) =
      c w + scalarMean (fun i : {i : ι // W i = w} ↦ h (H i.1)) +
        vecMean (fun i : {i : ι // W i = w} ↦ X i.1) ⬝ᵥ β w +
        scalarMean (pooledArmOutcome W ε w) := by
    rw [← scalarMean_dotProduct (fun i : {i : ι // W i = w} ↦ X i.1) (β w)]
    simp only [scalarMean_def, pooledArmOutcome_apply, hYpt, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
    congr 2; congr 1; field_simp [hne]
  rw [hYm]; ring

/-- Exact finite-sample unadjusted `pooledATE` decomposition under Model (2). -/
theorem pooledATE_model2_eq [Fintype ι] [Nonempty ι] [Fintype γ] [DecidableEq γ]
    {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} {Y ε : ι → ℝ} {c : Bool → ℝ} {h : κ → ℝ}
    {β : Bool → γ → ℝ} (hY : ∀ i, Y i = c (W i) + h (H i) + X i ⬝ᵥ β (W i) + ε i)
    (hfull : IsFederatedFullRank W X) :
    pooledATE W X Y =
      ((c true - c false) + vecMean X ⬝ᵥ (β true - β false)) +
        (scalarMean (fun i : {i : ι // W i = true} ↦ h (H i.1)) -
          scalarMean (fun i : {i : ι // W i = false} ↦ h (H i.1))) +
        (scalarMean (pooledArmOutcome W ε true) - scalarMean (pooledArmOutcome W ε false)) +
        ((vecMean X - vecMean (fun i : {i : ι // W i = true} ↦ X i.1)) ⬝ᵥ
          (paramSlope (pooledOlsTheta W X Y true) - β true) -
         (vecMean X - vecMean (fun i : {i : ι // W i = false} ↦ X i.1)) ⬝ᵥ
          (paramSlope (pooledOlsTheta W X Y false) - β false)) := by
  have harm : ∀ w, augmentVec (vecMean X) ⬝ᵥ pooledOlsTheta W X Y w =
      c w + vecMean X ⬝ᵥ β w + scalarMean (fun i : {i : ι // W i = w} ↦ h (H i.1)) +
        scalarMean (pooledArmOutcome W ε w) +
        (vecMean X - vecMean (fun i : {i : ι // W i = w} ↦ X i.1)) ⬝ᵥ
          (paramSlope (pooledOlsTheta W X Y w) - β w) := fun w ↦ by
    rw [dotProduct_augmentVec, paramIntercept_pooledOlsTheta_model2 hY hfull w]
    simp only [sub_dotProduct, dotProduct_sub]; ring
  rw [pooledATE_def, plugInGFormula_linear_eq_dotProduct, vecMean_augmentVec, dotProduct_sub,
    harm true, harm false]; simp only [dotProduct_sub]; ring

/-- When study effects are constant (`∀ k, h k = h₀`), unadjusted `pooledATE` is unbiased. -/
theorem integral_pooledATE_model2_of_const_h [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    [Fintype γ] [DecidableEq γ] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → ι → κ}
    {W : Ω → ι → Bool} {X : Ω → ι → γ → ℝ} {Y ε : Ω → ι → ℝ} {c : Bool → ℝ} {h : κ → ℝ} {h₀ : ℝ}
    (hh : ∀ k, h k = h₀) {β : Bool → γ → ℝ} {μ : γ → ℝ}
    (hY : ∀ ω i, Y ω i = c (W ω i) + h (H ω i) + X ω i ⬝ᵥ β (W ω i) + ε ω i)
    (hfull : ∀ ω, IsFederatedFullRank (W ω) (X ω)) (hIndep : (fun ω ↦ (W ω, X ω)) ⟂ᵢ[P] ε)
    (hX_int : ∀ i j, Integrable (fun ω ↦ X ω i j) P) (hX_mean : ∀ i j, ∫ ω, X ω i j ∂P = μ j)
    (hW_int : ∀ w i, Integrable (fun ω ↦ ∑ o : Option γ,
      augmentVec (vecMean (X ω)) o * pooledOlsWeight (W ω) (X ω) w o i) P)
    (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P) (hε0 : ∀ i, ∫ ω, ε ω i ∂P = 0) :
    ∫ ω, pooledATE (W ω) (X ω) (Y ω) ∂P = (c true - c false) + μ ⬝ᵥ (β true - β false) := by
  simpa using integral_pooledATE_eq hε_int hε0 (c := fun w ↦ c w + h₀)
    (fun ω i ↦ by rw [hY ω i, hh (H ω i)]) hfull hIndep hX_int hX_mean hW_int

/-- Population confounding bias of unadjusted pooled OLS and Difference-in-Means under Model (2)
(`proof:bias_ols_study_effect_intercepts`, `appendix.tex:126,853-872`). -/
noncomputable def unadjustedPooledStudyBias [Fintype κ] (ρ p h : κ → ℝ) : ℝ :=
  ∑ k : κ, (armStudyWeight ρ p true k - armStudyWeight ρ p false k) * h k

/-- Covariance-weighted form of `unadjustedPooledStudyBias`. -/
theorem unadjustedPooledStudyBias_eq [Fintype κ] [Nonempty κ] {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (h : κ → ℝ) :
    unadjustedPooledStudyBias ρ p h =
      ∑ k : κ, ρ k * (p k - pooledTreatProb ρ p) /
        (pooledTreatProb ρ p * (1 - pooledTreatProb ρ p)) * h k := by
  have hpp : pooledTreatProb ρ p ≠ 0 := (pooledTreatProb_pos hρ hp0).ne'
  have h1pp : 1 - pooledTreatProb ρ p ≠ 0 := (sub_pos.mpr (pooledTreatProb_lt_one hρ hρsum hp1)).ne'
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [armStudyWeight_def, armStudyWeight_def, armProb_true, armProb_true, armProb_false,
    armProb_false]; field_simp [hpp, h1pp]; ring

/-- Under equal treatment probabilities ($p_k = p_0$), `unadjustedPooledStudyBias` vanishes. -/
theorem unadjustedPooledStudyBias_eq_zero_of_const_p [Fintype κ] {ρ p : κ → ℝ} {p₀ : ℝ}
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hp : ∀ k, p k = p₀) (h : κ → ℝ) :
    unadjustedPooledStudyBias ρ p h = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by
    rw [armStudyWeight_of_const_p hρsum hp0 hp1 hp true k,
      armStudyWeight_of_const_p hρsum hp0 hp1 hp false k, sub_self, zero_mul]

/-- Under Model (2) with homogeneous covariates, Difference-in-Means suffers the exact same
confounding bias `unadjustedPooledStudyBias ρ p h` (`appendix.tex:126`). -/
theorem diffInMeans_pop_bias_model2 [Fintype κ] [Fintype γ] (ρ p h : κ → ℝ) (μ : γ → ℝ)
    (c : Bool → ℝ) (β : Bool → γ → ℝ) :
    ((c true + (∑ k, armStudyWeight ρ p true k * h k) + μ ⬝ᵥ β true) -
      (c false + (∑ k, armStudyWeight ρ p false k * h k) + μ ⬝ᵥ β false)) -
      ((c true - c false) + μ ⬝ᵥ (β true - β false)) = unadjustedPooledStudyBias ρ p h := by
  rw [dotProduct_sub, unadjustedPooledStudyBias]
  have : (∑ k : κ, armStudyWeight ρ p true k * h k) - ∑ k : κ, armStudyWeight ρ p false k * h k =
      ∑ k : κ, (armStudyWeight ρ p true k - armStudyWeight ρ p false k) * h k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Concrete 2-study witness of nonzero `unadjustedPooledStudyBias`. -/
theorem exists_unadjustedPooledStudyBias_ne_zero :
    ∃ (ρ p h : Fin 2 → ℝ), (∀ k, 0 < ρ k) ∧ (∑ k, ρ k = 1) ∧ (∀ k, 0 < p k ∧ p k < 1) ∧
      p 0 ≠ p 1 ∧ h 0 ≠ h 1 ∧ unadjustedPooledStudyBias ρ p h ≠ 0 := by
  let ρ : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let h : Fin 2 → ℝ := ![0, 1]
  refine ⟨ρ, p, h, fun k ↦ by fin_cases k <;> norm_num [ρ], by norm_num [Fin.sum_univ_two, ρ],
    fun k ↦ by fin_cases k <;> norm_num [p], by norm_num [p], by norm_num [h], ?_⟩
  norm_num [unadjustedPooledStudyBias, armStudyWeight_def, pooledTreatProb_def, Fin.sum_univ_two,
    ρ, p, h]

/-- Finite-sample expectation bias witness under Model (2) on `(Bool, P)` with Rademacher noise:
under `IsLocalFullRank` and unequal treatment probabilities, $\mathbb{E}[\hat\tau_{\mathrm{pool}}]
\ne \tau$ (`proof:bias_ols_study_effect_intercepts`). -/
theorem exists_integral_pooledATE_model2_ne_tau :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (H : Fin 10 → Fin 2) (W : Fin 10 → Bool)
      (X : Fin 10 → Fin 1 → ℝ) (Y ε : Bool → Fin 10 → ℝ) (c : Bool → ℝ) (h : Fin 2 → ℝ)
      (β : Bool → Fin 1 → ℝ),
      IsLocalFullRank H W X ∧ (∀ ω i, Y ω i = c (W i) + h (H i) + X i ⬝ᵥ β (W i) + ε ω i) ∧
      (∀ i, Integrable (fun ω ↦ ε ω i) P) ∧ (∀ i, ∫ ω, ε ω i ∂P = 0) ∧
      (∫ ω, pooledATE W X (Y ω) ∂P) ≠ (c true - c false) + vecMean X ⬝ᵥ (β true - β false) := by
  let P : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true +
    (1 / 2 : ENNReal) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]⟩
  let H : Fin 10 → Fin 2 := fun i ↦ if i.1 < 5 then 0 else 1
  let W : Fin 10 → Bool := fun i ↦ decide (i.1 < 3 ∨ (5 ≤ i.1 ∧ i.1 < 7))
  let xv : Fin 10 → ℝ := ![-1, 0, 1, -1, 1, -1, 1, -1, 0, 1]
  let X : Fin 10 → Fin 1 → ℝ := fun i _ ↦ xv i
  let c : Bool → ℝ := fun _ ↦ 0; let h : Fin 2 → ℝ := ![0, 1]
  let β : Bool → Fin 1 → ℝ := fun _ _ ↦ 1
  let ε : Bool → Fin 10 → ℝ := fun ω _ ↦ if ω then 1 else -1
  let Y : Bool → Fin 10 → ℝ := fun ω i ↦ c (W i) + h (H i) + X i ⬝ᵥ β (W i) + ε ω i
  have hfull : IsLocalFullRank H W X := fun k w u v huv ↦ by
    have hp (i j : Fin 10) (h : H i = k ∧ W i = w ∧ H j = k ∧ W j = w)
        (h5 : xv i = -1) (h6 : xv j = 1) : u = v := by
      have ha := congr_fun huv ⟨i, h.1, h.2.1⟩; have hb := congr_fun huv ⟨j, h.2.2.1, h.2.2.2⟩
      simp only [mulVec, dotProduct, Fintype.sum_option, Fin.sum_univ_one, localArmDesign_apply,
        augmentVec_none, augmentVec_some, X, h5, h6] at ha hb
      ext o; cases o with | none => linarith | some a => rw [Subsingleton.elim a 0]; linarith
    fin_cases k <;> cases w
    · exact hp 3 4 (by decide) (by norm_num [xv]) (by norm_num [xv])
    · exact hp 0 2 (by decide) (by norm_num [xv]) (by norm_num [xv])
    · exact hp 7 9 (by decide) (by norm_num [xv]) (by norm_num [xv])
    · exact hp 5 6 (by decide) (by norm_num [xv]) (by norm_num [xv])
  have hsub : ∀ (p : Fin 10 → Prop) [DecidablePred p] (f : Fin 10 → ℝ),
      (∑ i : {i : Fin 10 // p i}, f i.1) = ∑ i : Fin 10, if p i then f i else 0 := fun p _ f ↦ by
    rw [← Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) f, Finset.sum_filter]
  have hXm : vecMean X = 0 := by
    ext j; rw [Subsingleton.elim j 0, vecMean_apply]; norm_num [Fin.sum_univ_succ, X, xv]
  have hXw : ∀ w, vecMean (fun i : {i : Fin 10 // W i = w} ↦ X i.1) = 0 := fun w ↦ by
    ext j; rw [Subsingleton.elim j 0, vecMean_apply, hsub (fun i ↦ W i = w) (fun i ↦ X i 0)]
    cases w <;> norm_num [Fin.sum_univ_succ, W, X, xv]
  refine ⟨P, hP, H, W, X, Y, ε, c, h, β, hfull, fun _ _ ↦ rfl, fun _ ↦ Integrable.of_finite,
    fun i ↦ by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
      simp [P, Measure.real, Measure.dirac_apply' _ (MeasurableSet.singleton _), ε], ?_⟩
  have hval : ∀ ω, pooledATE W X (Y ω) = -1 / 5 := fun ω ↦ by
    have hc1 : Fintype.card {i : Fin 10 // W i = true} = 5 := by decide
    have hc0 : Fintype.card {i : Fin 10 // W i = false} = 5 := by decide
    rw [pooledATE_model2_eq (hY := fun _ ↦ rfl) hfull.isFederatedFullRank, hXm, hXw true, hXw false]
    have hh1 : scalarMean (fun i : {i : Fin 10 // W i = true} ↦ h (H i.1)) = 2 / 5 := by
      rw [scalarMean_def, hc1, hsub _ (fun i ↦ h (H i))]; norm_num [Fin.sum_univ_succ, H, W, h]
    have hh0 : scalarMean (fun i : {i : Fin 10 // W i = false} ↦ h (H i.1)) = 3 / 5 := by
      rw [scalarMean_def, hc0, hsub _ (fun i ↦ h (H i))]; norm_num [Fin.sum_univ_succ, H, W, h]
    have he : ∀ w, scalarMean (pooledArmOutcome W (ε ω) w) = if ω then 1 else -1 := fun w ↦ by
      rw [scalarMean_def]; simp only [pooledArmOutcome_apply, ε, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      cases w <;> [rw [hc0]; rw [hc1]] <;> norm_num
    rw [hh1, hh0, he true, he false]; norm_num [c, β]
  simp_rw [hval, integral_const, probReal_univ]; norm_num [c, β]

/-- Exact finite-sample algebraic error decomposition for `oneHotPooledOlsTheta` under Model (2). -/
theorem oneHotPooledOlsTheta_model2_sub [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} {Y ε : ι → ℝ} {c : Bool → ℝ}
    {h : κ → ℝ} {β : Bool → γ → ℝ} (w : Bool)
    (hY : ∀ i, Y i = c (W i) + h (H i) + X i ⬝ᵥ β (W i) + ε i)
    (hfull : Function.Injective (oneHotArmDesign H W X w).mulVec) :
    oneHotPooledOlsTheta H W X Y w - oneHotParam c h β w =
      (gramMatrix (oneHotArmDesign H W X w))⁻¹ *ᵥ
        ((oneHotArmDesign H W X w)ᵀ *ᵥ pooledArmOutcome W ε w) := by
  have hy : pooledArmOutcome W Y w =
      oneHotArmDesign H W X w *ᵥ oneHotParam c h β w + pooledArmOutcome W ε w := by
    ext ⟨i, hiw⟩
    simp only [pooledArmOutcome_apply, Pi.add_apply, mulVec, oneHotArmDesign_apply, dotProduct,
      Fintype.sum_sum_type, oneHotStudyVec_inl, oneHotStudyVec_inr, oneHotParam_inl,
      oneHotParam_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      hY i, hiw]
  change multipleOlsEstimate (oneHotArmDesign H W X w) (pooledArmOutcome W Y w) - _ = _
  rw [hy, multipleOlsEstimate_mulVec_add ((isUnit_det_gramMatrix_iff_injective _).mpr hfull),
    add_sub_cancel_left, multipleOlsEstimate_def]

/-- Exact finite-sample algebraic error decomposition for `adjustedPooledOlsTheta k₀` under
Model (2) (`def:GD_adj`, `proof:gd_intercepts`). -/
theorem adjustedPooledOlsTheta_model2_sub [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] (k₀ : κ) {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} {Y ε : ι → ℝ}
    {c : Bool → ℝ} {h : κ → ℝ} {β : Bool → γ → ℝ} (w : Bool)
    (hY : ∀ i, Y i = c (W i) + h (H i) + X i ⬝ᵥ β (W i) + ε i)
    (hfull : Function.Injective (oneHotArmDesign H W X w).mulVec) :
    adjustedPooledOlsTheta k₀ H W X Y w -
        oneHotToAdjustedMatrix (γ := γ) k₀ *ᵥ oneHotParam c h β w =
      oneHotToAdjustedMatrix (γ := γ) k₀ *ᵥ ((gramMatrix (oneHotArmDesign H W X w))⁻¹ *ᵥ
        ((oneHotArmDesign H W X w)ᵀ *ᵥ pooledArmOutcome W ε w)) := by
  rw [← oneHotPooledOlsTheta_model2_sub w hY hfull, Matrix.mulVec_sub,
    ← adjustedToOneHot_mulVec_adjustedPooledOlsTheta k₀ Y w hfull, Matrix.mulVec_mulVec,
    oneHotToAdjusted_mul_adjustedToOneHot, Matrix.one_mulVec]

/-- Under `IsLocalFullRank`, the centered within-study Gram matrix is positive definite. -/
theorem localCenteredGram_posDef [Fintype ι] [DecidableEq κ] [Fintype γ]
    {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} (hfull : IsLocalFullRank H W X) (k : κ) (w : Bool) :
    (localCenteredGram H W X k w).PosDef := by
  set xbar := vecMean (fun i : {i : ι // H i = k ∧ W i = w} ↦ X i.1)
  change (gramMatrix (Matrix.of fun (i : {i : ι // H i = k ∧ W i = w}) (j : γ) ↦
    X i.1 j - xbar j)).PosDef
  rw [posDef_gramMatrix_iff_injective]
  intro u v huv
  have hzero : localArmDesign H W X k w *ᵥ paramVec (-(xbar ⬝ᵥ (u - v))) (u - v) =
      localArmDesign H W X k w *ᵥ 0 := by
    ext i; have hi := congr_fun huv i
    simp only [mulVec, Matrix.of_apply, localArmDesign_apply] at hi ⊢
    simp only [dotProduct] at hi
    rw [dotProduct_augmentVec_paramVec, dotProduct_zero]
    have hsub : ∑ j : γ, (X i.1 j - xbar j) * (u j - v j) = 0 := by
      have h0 := sub_eq_zero.mpr hi; rw [← Finset.sum_sub_distrib] at h0
      convert h0 using 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hexp : ∑ j : γ, (X i.1 j - xbar j) * (u j - v j) =
        X i.1 ⬝ᵥ (u - v) - xbar ⬝ᵥ (u - v) := by
      simp only [dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  ext j; simpa [paramVec_some, sub_eq_zero] using congr_fun (hfull k w hzero) (some j)

/-- Exact Model (2) algebraic error decomposition for `adjustedOneShotSWSlope` (`def:1S_adj`). -/
theorem adjustedOneShotSWSlope_model2_sub [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype γ] [DecidableEq γ] {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} {Y ε : ι → ℝ}
    {c : Bool → ℝ} {h : κ → ℝ} {β : Bool → γ → ℝ}
    (hY : ∀ i, Y i = c (W i) + h (H i) + X i ⬝ᵥ β (W i) + ε i)
    (hfull : IsLocalFullRank H W X) (w : Bool) :
    adjustedOneShotSWSlope H W X Y w - β w =
      ∑ k : κ, ((Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) /
        (Fintype.card {i : ι // W i = w} : ℝ)) •
          paramSlope (multipleOlsEstimate (localArmDesign H W X k w)
            (localArmOutcome H W ε k w)) := by
  have hne : Nonempty {i : ι // W i = w} := by
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    obtain ⟨⟨i, _, hiw⟩⟩ := hfull.nonempty_localArm k₀ w; exact ⟨⟨i, hiw⟩⟩
  have hβ : β w = ∑ k : κ, ((Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) /
      (Fintype.card {i : ι // W i = w} : ℝ)) • β w := by
    rw [← Finset.sum_smul, sum_localArm_prop_eq_one H W w hne, one_smul]
  change (∑ k : κ, ((Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) /
    (Fintype.card {i : ι // W i = w} : ℝ)) • paramSlope (localOlsTheta H W X Y k w)) - β w = _
  conv_lhs => rw [hβ]
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_sub]; congr 1; ext j
  simpa [paramSlope_def, multipleOlsEstimate_def] using
    congr_fun (localOlsTheta_model2_sub hY hfull k w) (some j)

/-- Exact Model (2) algebraic error decomposition for `adjustedOneShotIVWSlope` (`def:1S_adj`). -/
theorem adjustedOneShotIVWSlope_model2_sub [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype γ] [DecidableEq γ] {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} {Y ε : ι → ℝ}
    {c : Bool → ℝ} {h : κ → ℝ} {β : Bool → γ → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (hY : ∀ i, Y i = c (W i) + h (H i) + X i ⬝ᵥ β (W i) + ε i)
    (hfull : IsLocalFullRank H W X) (w : Bool) :
    adjustedOneShotIVWSlope H W X Y σ w - β w =
      (∑ k : κ, (σ ^ 2)⁻¹ • localCenteredGram H W X k w)⁻¹ *ᵥ
        ∑ k : κ, ((σ ^ 2)⁻¹ • localCenteredGram H W X k w) *ᵥ
          paramSlope (multipleOlsEstimate (localArmDesign H W X k w)
            (localArmOutcome H W ε k w)) := by
  let M : κ → Matrix γ γ ℝ := fun k ↦ (σ ^ 2)⁻¹ • localCenteredGram H W X k w
  have hpos : ∀ k, (M k).PosDef := fun k ↦
    (localCenteredGram_posDef hfull k w).smul (inv_pos.mpr (sq_pos_of_ne_zero hσ))
  have hunit : IsUnit (∑ k : κ, M k).det := isUnit_det_of_posDef <| by
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    exact (hpos k₀).add_posSemidef (posSemidef_finset_sum fun k _ ↦ (hpos k).posSemidef)
  have hloc : ∀ k, paramSlope (localOlsTheta H W X Y k w) =
      β w + paramSlope (multipleOlsEstimate (localArmDesign H W X k w)
        (localArmOutcome H W ε k w)) := fun k ↦ by
    ext j; have hs := congr_fun (localOlsTheta_model2_sub hY hfull k w) (some j)
    simp only [Pi.sub_apply, paramVec_some, ← multipleOlsEstimate_def] at hs
    simp only [Pi.add_apply, paramSlope_def]; linarith
  change (∑ k : κ, M k)⁻¹ *ᵥ (∑ k : κ, M k *ᵥ paramSlope (localOlsTheta H W X Y k w)) - β w = _
  simp_rw [hloc, Matrix.mulVec_add, Finset.sum_add_distrib, ← Matrix.sum_mulVec, Matrix.mulVec_add]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, add_sub_cancel_left]

private lemma adjustedOneShotIVWSlope_noise_apply [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] [Fintype γ] [DecidableEq γ] {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ}
    {Y ε : ι → ℝ} {c : Bool → ℝ} {h : κ → ℝ} {β : Bool → γ → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (hY : ∀ i, Y i = c (W i) + h (H i) + X i ⬝ᵥ β (W i) + ε i) (hfull : IsLocalFullRank H W X)
    (w : Bool) (j : γ) :
    adjustedOneShotIVWSlope H W X Y σ w j - β w j =
      ∑ i : ι, adjustedIVWSlopeWeight H W X σ w j i * ε i := by
  have hs := congr_fun (adjustedOneShotIVWSlope_model2_sub hσ hY hfull w) j
  rw [Pi.sub_apply, Matrix.mulVec_sum] at hs
  have hloc : ∀ k r, paramSlope (multipleOlsEstimate (localArmDesign H W X k w)
      (localArmOutcome H W ε k w)) r = ∑ i : ι, localOlsWeight H W X k w (some r) i * ε i :=
    fun k r ↦ multipleOlsEstimate_subtype_apply (fun t ↦ H t = k ∧ W t = w) _ ε (some r)
  simp only [Finset.sum_apply, Matrix.mulVec_mulVec, mulVec, dotProduct, hloc] at hs
  rw [hs]; simp_rw [sum_mul_sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [adjustedIVWSlopeWeight, Finset.sum_mul]

private lemma adjustedOneShotATE_pointwise_decomp [Fintype ι] [Nonempty ι] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] {H₀ : ι → κ} {W₀ : ι → Bool} {X₀ : ι → γ → ℝ} {Y₀ ε₀ : ι → ℝ}
    {c : Bool → ℝ} {h : κ → ℝ} {β βHat : Bool → γ → ℝ} (B : Bool → ι → ℝ)
    (hY : ∀ i, Y₀ i = c (W₀ i) + h (H₀ i) + X₀ i ⬝ᵥ β (W₀ i) + ε₀ i)
    (hfull : IsLocalFullRank H₀ W₀ X₀)
    (hβ_err : ∀ w, vecMean X₀ ⬝ᵥ (βHat w - β w) = ∑ i : ι, B w i * ε₀ i) :
    scalarMean (fun r : ι ↦
      (paramIntercept (localOlsTheta H₀ W₀ X₀ Y₀ (H₀ r) true) -
        paramIntercept (localOlsTheta H₀ W₀ X₀ Y₀ (H₀ r) false)) +
        X₀ r ⬝ᵥ (βHat true - βHat false)) =
      ((c true - c false) + vecMean X₀ ⬝ᵥ (β true - β false)) +
        ((∑ i : ι, (localInterceptMeanWeight H₀ W₀ X₀ true i + B true i) * ε₀ i) -
         ∑ i : ι, (localInterceptMeanWeight H₀ W₀ X₀ false i + B false i) * ε₀ i) := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hint_diff : ∀ r, paramIntercept (localOlsTheta H₀ W₀ X₀ Y₀ (H₀ r) true) -
      paramIntercept (localOlsTheta H₀ W₀ X₀ Y₀ (H₀ r) false) = (c true - c false) +
      ((∑ i : ι, localOlsWeight H₀ W₀ X₀ (H₀ r) true none i * ε₀ i) -
       ∑ i : ι, localOlsWeight H₀ W₀ X₀ (H₀ r) false none i * ε₀ i) := fun r ↦ by
    have h1 := ols_apply_eq none (localOlsTheta_model2_sub hY hfull (H₀ r) true)
    have h0 := ols_apply_eq none (localOlsTheta_model2_sub hY hfull (H₀ r) false)
    simp only [paramIntercept_def, paramVec_none, localOlsWeight] at h1 h0 ⊢; linarith
  have hI : ∀ w, (Fintype.card ι : ℝ)⁻¹ * ∑ r : ι, ∑ i : ι,
      localOlsWeight H₀ W₀ X₀ (H₀ r) w none i * ε₀ i =
      ∑ i : ι, localInterceptMeanWeight H₀ W₀ X₀ w i * ε₀ i := fun w ↦ by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [localInterceptMeanWeight]; rw [← Finset.sum_mul]; ring
  have hmean : scalarMean (fun r : ι ↦
      paramIntercept (localOlsTheta H₀ W₀ X₀ Y₀ (H₀ r) true) -
        paramIntercept (localOlsTheta H₀ W₀ X₀ Y₀ (H₀ r) false)) = (c true - c false) +
      ((∑ i : ι, localInterceptMeanWeight H₀ W₀ X₀ true i * ε₀ i) -
       ∑ i : ι, localInterceptMeanWeight H₀ W₀ X₀ false i * ε₀ i) := by
    simp_rw [hint_diff]; rw [scalarMean_def, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Finset.sum_sub_distrib, mul_add]
    simp_rw [mul_sub]; rw [hI true, hI false]; congr 1; field_simp [hne]
  have hsplit : scalarMean (fun r : ι ↦
      (paramIntercept (localOlsTheta H₀ W₀ X₀ Y₀ (H₀ r) true) -
        paramIntercept (localOlsTheta H₀ W₀ X₀ Y₀ (H₀ r) false)) +
        X₀ r ⬝ᵥ (βHat true - βHat false)) =
      scalarMean (fun r : ι ↦ paramIntercept (localOlsTheta H₀ W₀ X₀ Y₀ (H₀ r) true) -
        paramIntercept (localOlsTheta H₀ W₀ X₀ Y₀ (H₀ r) false)) +
      vecMean X₀ ⬝ᵥ (βHat true - βHat false) := by
    rw [← scalarMean_dotProduct]; simp only [scalarMean_def, Finset.sum_add_distrib, mul_add]
  have hβ_split : vecMean X₀ ⬝ᵥ (βHat true - βHat false) = vecMean X₀ ⬝ᵥ (β true - β false) +
      (vecMean X₀ ⬝ᵥ (βHat true - β true) - vecMean X₀ ⬝ᵥ (βHat false - β false)) := by
    simp only [dotProduct_sub]; ring
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsplit, hmean, hβ_split, hβ_err true, hβ_err false]; ring

end StudyEffectsModel2Algebra

section StudyEffectsModel2RandomDesign

private lemma measurable_adjustedIVWSlopeWeight_X {ι κ γ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Fintype γ] [DecidableEq γ] (H₀ : ι → κ) (W₀ : ι → Bool) (σ : ℝ) (w : Bool)
    (j : γ) (i : ι) : Measurable fun X₀ : ι → γ → ℝ ↦ adjustedIVWSlopeWeight H₀ W₀ X₀ σ w j i := by
  have hpt : ∀ (s : ι) (c' : γ), Measurable fun X₀ : ι → γ → ℝ ↦ X₀ s c' :=
    fun s c' ↦ (measurable_pi_apply c').comp (measurable_pi_apply s)
  have hcent : ∀ k (r : {t : ι // H₀ t = k ∧ W₀ t = w}) (c' : γ),
      Measurable fun X₀ : ι → γ → ℝ ↦ X₀ r.1 c' -
        vecMean (fun t : {t : ι // H₀ t = k ∧ W₀ t = w} ↦ X₀ t.1) c' := fun k r c' ↦ by
    simp only [vecMean_apply]
    exact (hpt r.1 c').sub ((Finset.measurable_sum _ fun t _ ↦ hpt t.1 c').const_mul _)
  have hgram : ∀ k a b, Measurable fun X₀ : ι → γ → ℝ ↦ localCenteredGram H₀ W₀ X₀ k w a b :=
    fun k a b ↦ by
      change Measurable fun X₀ : ι → γ → ℝ ↦ gramMatrix (Matrix.of fun
        (r : {t : ι // H₀ t = k ∧ W₀ t = w}) (c' : γ) ↦
          X₀ r.1 c' - vecMean (fun t : {t : ι // H₀ t = k ∧ W₀ t = w} ↦ X₀ t.1) c') a b
      simp only [gramMatrix_apply, Matrix.of_apply]
      exact Finset.measurable_sum _ fun r _ ↦ (hcent k r a).mul (hcent k r b)
  exact Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun r _ ↦
    (Finset.measurable_sum _ fun a _ ↦ (measurable_matrix_inv_apply (fun u v ↦ by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.measurable_sum _ fun l _ ↦ (hgram l u v).const_mul _) j a).mul
      ((hgram k a r).const_mul _)).mul (measurable_localOlsWeight_X H₀ W₀ k w (some r) i)

variable {Ω ι κ γ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Fintype γ] [DecidableEq γ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {H : Ω → ι → κ} {W : Ω → ι → Bool} {X : Ω → ι → γ → ℝ} {Y ε : Ω → ι → ℝ}
  {c : Bool → ℝ} {h : κ → ℝ} {β : Bool → γ → ℝ}
  (hY : ∀ ω i, Y ω i = c (W ω i) + h (H ω i) + X ω i ⬝ᵥ β (W ω i) + ε ω i)
  (hIndep : (fun ω ↦ ((H ω, W ω), X ω)) ⟂ᵢ[P] ε)
  (hε_int : ∀ i, Integrable (fun ω ↦ ε ω i) P) (hε0 : ∀ i, ∫ ω, ε ω i ∂P = 0)
include hY hIndep hε_int hε0

/-- Random-design unbiasedness of `oneHotPooledOlsTheta` under Model (2). -/
theorem integral_oneHotPooledOlsTheta_model2_eq (w : Bool) (s : κ ⊕ γ)
    (hfull : ∀ ω, Function.Injective (oneHotArmDesign (H ω) (W ω) (X ω) w).mulVec)
    (hW_int : ∀ i, Integrable (fun ω ↦ oneHotOlsWeight (H ω) (W ω) (X ω) w s i) P) :
    ∫ ω, oneHotPooledOlsTheta (H ω) (W ω) (X ω) (Y ω) w s ∂P = oneHotParam c h β w s :=
  integral_const_of_noise (oneHotParam c h β w s)
    (fun i ↦ indep_HW hIndep (fun H₀ W₀ X₀ ↦ oneHotOlsWeight H₀ W₀ X₀ w s i)
      (fun H₀ W₀ ↦ measurable_oneHotOlsWeight_X H₀ W₀ w s i) i) hW_int hε_int hε0
    fun ω ↦ ols_apply_eq s (oneHotPooledOlsTheta_model2_sub w (hY ω) (hfull ω))

/-- Random-design unbiasedness of `adjustedPooledOlsTheta k₀` under Model (2). -/
theorem integral_adjustedPooledOlsTheta_model2_eq (k₀ : κ) (w : Bool)
    (o : Option (γ ⊕ {k : κ // k ≠ k₀}))
    (hfull : ∀ ω, Function.Injective (oneHotArmDesign (H ω) (W ω) (X ω) w).mulVec)
    (hW_int : ∀ s i, Integrable (fun ω ↦ oneHotOlsWeight (H ω) (W ω) (X ω) w s i) P) :
    ∫ ω, adjustedPooledOlsTheta k₀ (H ω) (W ω) (X ω) (Y ω) w o ∂P =
      (oneHotToAdjustedMatrix (γ := γ) k₀ *ᵥ oneHotParam c h β w) o :=
  integral_const_of_noise ((oneHotToAdjustedMatrix (γ := γ) k₀ *ᵥ oneHotParam c h β w) o)
    (fun i ↦ indep_HW hIndep
      (fun H₀ W₀ X₀ ↦ ∑ s : κ ⊕ γ, oneHotToAdjustedMatrix (γ := γ) k₀ o s *
        oneHotOlsWeight H₀ W₀ X₀ w s i)
      (fun H₀ W₀ ↦ Finset.measurable_sum _ fun s _ ↦
        (measurable_oneHotOlsWeight_X H₀ W₀ w s i).const_mul _) i)
    (fun i ↦ integrable_finsetSum _ fun s _ ↦ (hW_int s i).const_mul _) hε_int hε0 fun ω ↦ by
    have h1 := dotProduct_ols_eq (oneHotToAdjustedMatrix (γ := γ) k₀ o)
      (oneHotPooledOlsTheta_model2_sub w (hY ω) (hfull ω))
    have h2 := congr_fun (congr_arg (oneHotToAdjustedMatrix (γ := γ) k₀).mulVec
      (adjustedToOneHot_mulVec_adjustedPooledOlsTheta k₀ (Y ω) w (hfull ω))) o
    simp only [Matrix.mulVec_mulVec, oneHotToAdjusted_mul_adjustedToOneHot, Matrix.one_mulVec] at h2
    exact h2.trans h1

/-- Random-design unbiasedness of `oneHotPooledATE` under Model (2) (`proof:gd_intercepts`),
even under simultaneous distinct $h_k$, unequal $p_k$, and covariate shift. -/
theorem integral_oneHotPooledATE_model2_eq [Nonempty ι] {μ : γ → ℝ}
    (hfull : ∀ ω w, Function.Injective (oneHotArmDesign (H ω) (W ω) (X ω) w).mulVec)
    (hX_int : ∀ i j, Integrable (fun ω ↦ X ω i j) P) (hX_mean : ∀ i j, ∫ ω, X ω i j ∂P = μ j)
    (hW_int : ∀ w i, Integrable (fun ω ↦ ∑ s : κ ⊕ γ,
      vecMean (fun r : ι ↦ oneHotStudyVec (H ω r) (X ω r)) s *
        oneHotOlsWeight (H ω) (W ω) (X ω) w s i) P) :
    ∫ ω, oneHotPooledATE (H ω) (W ω) (X ω) (Y ω) ∂P =
      (c true - c false) + μ ⬝ᵥ (β true - β false) := by
  refine integral_ate_of_noise_diff (fun w i ↦ indep_HW hIndep
    (fun H₀ W₀ X₀ ↦ ∑ s : κ ⊕ γ, vecMean (fun r : ι ↦ oneHotStudyVec (H₀ r) (X₀ r)) s *
      oneHotOlsWeight H₀ W₀ X₀ w s i)
    (fun H₀ W₀ ↦ Finset.measurable_sum _ fun s _ ↦ Measurable.mul (by
      simp only [vecMean_apply]
      exact (Finset.measurable_sum _ fun r _ ↦ by
        cases s with
        | inl _ => exact measurable_const
        | inr j => exact (measurable_pi_apply j).comp (measurable_pi_apply r)).const_mul _)
      (measurable_oneHotOlsWeight_X H₀ W₀ w s i)) i)
    hX_int hX_mean hW_int hε_int hε0 fun ω ↦ ?_
  have h1 := dotProduct_ols_eq (vecMean (fun r : ι ↦ oneHotStudyVec (H ω r) (X ω r)))
    (oneHotPooledOlsTheta_model2_sub true (hY ω) (hfull ω true))
  have h0 := dotProduct_ols_eq (vecMean (fun r : ι ↦ oneHotStudyVec (H ω r) (X ω r)))
    (oneHotPooledOlsTheta_model2_sub false (hY ω) (hfull ω false))
  have hsig : vecMean (fun r : ι ↦ oneHotStudyVec (H ω r) (X ω r)) ⬝ᵥ oneHotParam c h β true -
      vecMean (fun r : ι ↦ oneHotStudyVec (H ω r) (X ω r)) ⬝ᵥ oneHotParam c h β false =
      (c true - c false) + vecMean (X ω) ⬝ᵥ (β true - β false) := by
    rw [← dotProduct_sub, ← scalarMean_dotProduct]
    have hpt : ∀ r : ι, oneHotStudyVec (H ω r) (X ω r) ⬝ᵥ
        (oneHotParam c h β true - oneHotParam c h β false) =
        (c true - c false) + X ω r ⬝ᵥ (β true - β false) := fun r ↦ by
      simp only [dotProduct, Pi.sub_apply, Fintype.sum_sum_type, oneHotStudyVec_inl,
        oneHotStudyVec_inr, oneHotParam_inl, oneHotParam_inr, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    simp_rw [hpt]; rw [scalarMean_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_add, ← scalarMean_def, scalarMean_dotProduct]
    have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    congr 1; field_simp [hne]
  change scalarMean (fun r : ι ↦ oneHotStudyVec (H ω r) (X ω r) ⬝ᵥ
    (oneHotPooledOlsTheta (H ω) (W ω) (X ω) (Y ω) true -
      oneHotPooledOlsTheta (H ω) (W ω) (X ω) (Y ω) false)) = _
  rw [scalarMean_dotProduct, dotProduct_sub, h1, h0]; simp only [oneHotOlsWeight]; linarith

/-- Random-design unbiasedness of `adjustedPooledATE k₀` (`def:GD_adj`, `proof:gd_intercepts`)
under Model (2). -/
theorem integral_adjustedPooledATE_model2_eq [Nonempty ι] (k₀ : κ) {μ : γ → ℝ}
    (hfull : ∀ ω w, Function.Injective (oneHotArmDesign (H ω) (W ω) (X ω) w).mulVec)
    (hX_int : ∀ i j, Integrable (fun ω ↦ X ω i j) P) (hX_mean : ∀ i j, ∫ ω, X ω i j ∂P = μ j)
    (hW_int : ∀ w i, Integrable (fun ω ↦ ∑ s : κ ⊕ γ,
      vecMean (fun r : ι ↦ oneHotStudyVec (H ω r) (X ω r)) s *
        oneHotOlsWeight (H ω) (W ω) (X ω) w s i) P) :
    ∫ ω, adjustedPooledATE k₀ (H ω) (W ω) (X ω) (Y ω) ∂P =
      (c true - c false) + μ ⬝ᵥ (β true - β false) := by
  simp_rw [fun ω ↦ adjustedPooledATE_eq_oneHotPooledATE k₀ (Y ω) (hfull ω)]
  exact integral_oneHotPooledATE_model2_eq hY hIndep hε_int hε0 hfull hX_int hX_mean hW_int

/-- Random-design unbiasedness of `adjustedOneShotSWSlope` under Model (2) (`def:1S_adj`). -/
theorem integral_adjustedOneShotSWSlope_model2_eq [Nonempty κ] (w : Bool) (j : γ)
    (hfull : ∀ ω, IsLocalFullRank (H ω) (W ω) (X ω))
    (hW_int : ∀ i, Integrable (fun ω ↦ oneShotSWWeight (H ω) (W ω) (X ω) w (some j) i) P) :
    ∫ ω, adjustedOneShotSWSlope (H ω) (W ω) (X ω) (Y ω) w j ∂P = β w j :=
  integral_const_of_noise (β w j)
    (fun i ↦ indep_HW hIndep (fun H₀ W₀ X₀ ↦ oneShotSWWeight H₀ W₀ X₀ w (some j) i)
      (fun H₀ W₀ ↦ Finset.measurable_sum _ fun k _ ↦
        (measurable_localOlsWeight_X H₀ W₀ k w (some j) i).const_mul _) i)
    hW_int hε_int hε0 fun ω ↦ by
      have hs := congr_fun (adjustedOneShotSWSlope_model2_sub (hY ω) (hfull ω) w) j
      have hloc : ∀ k, paramSlope (multipleOlsEstimate (localArmDesign (H ω) (W ω) (X ω) k w)
          (localArmOutcome (H ω) (W ω) (ε ω) k w)) j =
          ∑ i : ι, localOlsWeight (H ω) (W ω) (X ω) k w (some j) i * ε ω i :=
        fun k ↦ multipleOlsEstimate_subtype_apply (fun r ↦ H ω r = k ∧ W ω r = w) _ (ε ω) (some j)
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hloc] at hs
      rw [sum_mul_sum_mul] at hs; exact eq_add_of_sub_eq' hs

/-- Random-design unbiasedness of `adjustedOneShotIVWSlope` under Model (2) (`def:1S_adj`). -/
theorem integral_adjustedOneShotIVWSlope_model2_eq [Nonempty κ] {σ : ℝ} (hσ : σ ≠ 0) (w : Bool)
    (j : γ) (hfull : ∀ ω, IsLocalFullRank (H ω) (W ω) (X ω))
    (hW_int : ∀ i, Integrable (fun ω ↦ adjustedIVWSlopeWeight (H ω) (W ω) (X ω) σ w j i) P) :
    ∫ ω, adjustedOneShotIVWSlope (H ω) (W ω) (X ω) (Y ω) σ w j ∂P = β w j :=
  integral_const_of_noise (β w j)
    (fun i ↦ indep_HW hIndep (fun H₀ W₀ X₀ ↦ adjustedIVWSlopeWeight H₀ W₀ X₀ σ w j i)
      (fun H₀ W₀ ↦ measurable_adjustedIVWSlopeWeight_X H₀ W₀ σ w j i) i)
    hW_int hε_int hε0 fun ω ↦
      eq_add_of_sub_eq' (adjustedOneShotIVWSlope_noise_apply hσ (hY ω) (hfull ω) w j)

/-- Random-design unbiasedness of `adjustedOneShotSWATE` under Model (2) (`def:1S_adj`). -/
theorem integral_adjustedOneShotSWATE_model2_eq [Nonempty ι] [Nonempty κ] {μ : γ → ℝ}
    (hfull : ∀ ω, IsLocalFullRank (H ω) (W ω) (X ω))
    (hX_int : ∀ i j, Integrable (fun ω ↦ X ω i j) P) (hX_mean : ∀ i j, ∫ ω, X ω i j ∂P = μ j)
    (hIntW_int : ∀ w i, Integrable (fun ω ↦ localInterceptMeanWeight (H ω) (W ω) (X ω) w i) P)
    (hB_int : ∀ w i, Integrable (fun ω ↦ ∑ j : γ,
      vecMean (X ω) j * oneShotSWWeight (H ω) (W ω) (X ω) w (some j) i) P) :
    ∫ ω, adjustedOneShotSWATE (H ω) (W ω) (X ω) (Y ω) ∂P =
      (c true - c false) + μ ⬝ᵥ (β true - β false) :=
  integral_ate_of_noise_diff (fun w i ↦ indep_HW hIndep
    (fun H₀ W₀ X₀ ↦ localInterceptMeanWeight H₀ W₀ X₀ w i +
      ∑ j : γ, vecMean X₀ j * oneShotSWWeight H₀ W₀ X₀ w (some j) i)
    (fun H₀ W₀ ↦ by
      simp only [localInterceptMeanWeight, oneShotSWWeight]
      exact ((Finset.measurable_sum _ fun r _ ↦
        measurable_localOlsWeight_X H₀ W₀ (H₀ r) w none i).const_mul _).add
        (Finset.measurable_sum _ fun j _ ↦ (measurable_vecMean_X j).mul
          (Finset.measurable_sum _ fun k _ ↦
            (measurable_localOlsWeight_X H₀ W₀ k w (some j) i).const_mul _))) i)
    hX_int hX_mean (fun w i ↦ (hIntW_int w i).add (hB_int w i)) hε_int hε0 fun ω ↦
      adjustedOneShotATE_pointwise_decomp
        (fun w i ↦ ∑ j : γ, vecMean (X ω) j * oneShotSWWeight (H ω) (W ω) (X ω) w (some j) i)
        (hY ω) (hfull ω) fun w ↦ by
          rw [adjustedOneShotSWSlope_model2_sub (hY ω) (hfull ω) w, dotProduct_sum]
          have hloc : ∀ k j, paramSlope (multipleOlsEstimate (localArmDesign (H ω) (W ω) (X ω) k w)
              (localArmOutcome (H ω) (W ω) (ε ω) k w)) j =
              ∑ i : ι, localOlsWeight (H ω) (W ω) (X ω) k w (some j) i * ε ω i := fun k j ↦
            multipleOlsEstimate_subtype_apply (fun r ↦ H ω r = k ∧ W ω r = w) _ (ε ω) (some j)
          simp_rw [dotProduct_smul, smul_eq_mul, dotProduct, hloc, sum_mul_sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1; simp_rw [oneShotSWWeight, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Random-design unbiasedness of `adjustedOneShotIVWATE` under Model (2) (`def:1S_adj`). -/
theorem integral_adjustedOneShotIVWATE_model2_eq [Nonempty ι] [Nonempty κ] {μ : γ → ℝ} {σ : ℝ}
    (hσ : σ ≠ 0) (hfull : ∀ ω, IsLocalFullRank (H ω) (W ω) (X ω))
    (hX_int : ∀ i j, Integrable (fun ω ↦ X ω i j) P) (hX_mean : ∀ i j, ∫ ω, X ω i j ∂P = μ j)
    (hIntW_int : ∀ w i, Integrable (fun ω ↦ localInterceptMeanWeight (H ω) (W ω) (X ω) w i) P)
    (hB_int : ∀ w i, Integrable (fun ω ↦ ∑ j : γ,
      vecMean (X ω) j * adjustedIVWSlopeWeight (H ω) (W ω) (X ω) σ w j i) P) :
    ∫ ω, adjustedOneShotIVWATE (H ω) (W ω) (X ω) (Y ω) σ ∂P =
      (c true - c false) + μ ⬝ᵥ (β true - β false) :=
  integral_ate_of_noise_diff (fun w i ↦ indep_HW hIndep
    (fun H₀ W₀ X₀ ↦ localInterceptMeanWeight H₀ W₀ X₀ w i +
      ∑ j : γ, vecMean X₀ j * adjustedIVWSlopeWeight H₀ W₀ X₀ σ w j i)
    (fun H₀ W₀ ↦ by
      simp only [localInterceptMeanWeight]
      exact ((Finset.measurable_sum _ fun r _ ↦
        measurable_localOlsWeight_X H₀ W₀ (H₀ r) w none i).const_mul _).add
        (Finset.measurable_sum _ fun j _ ↦ (measurable_vecMean_X j).mul
          (measurable_adjustedIVWSlopeWeight_X H₀ W₀ σ w j i))) i)
    hX_int hX_mean (fun w i ↦ (hIntW_int w i).add (hB_int w i)) hε_int hε0 fun ω ↦
      adjustedOneShotATE_pointwise_decomp
        (fun w i ↦ ∑ j : γ, vecMean (X ω) j * adjustedIVWSlopeWeight (H ω) (W ω) (X ω) σ w j i)
        (hY ω) (hfull ω) fun w ↦ by
          have hsub := adjustedOneShotIVWSlope_noise_apply hσ (hY ω) (hfull ω) w
          simp_rw [dotProduct, Pi.sub_apply, hsub]; exact sum_mul_sum_mul _ _ (ε ω)

end StudyEffectsModel2RandomDesign

end Papers.arxiv_2410_16870

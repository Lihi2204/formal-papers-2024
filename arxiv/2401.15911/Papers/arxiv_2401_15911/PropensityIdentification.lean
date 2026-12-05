module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heyang Gong, Chaochao Lu, Yu Zhang,
   "Distribution-consistency Structural Causal Models", arXiv:2401.15911 (v1),
   https://arxiv.org/abs/2401.15911. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15911.Defs
public import PaperLib.Statistics.Causal.PotentialOutcome
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Propensity Score Conditional Independence and IPW Identification

This module formalizes the first part of the causal identification theory for the unit selection
variable `U` in Heyang Gong, Chaochao Lu, and Yu Zhang, *Distribution-consistency Structural
Causal Models* (`arXiv:2401.15911v1`), under standard Lean axioms inside
`namespace Papers.«arxiv-2401.15911»`:

1. **Propensity score conditional independence**:
   unit-level propensity functions (`unitPropensity` and `TwoVarDiscoSCM.propensity`), the
   canonical joint sample-space distribution `TwoVarDiscoSCM.jointPMF`, the tower-law conditional
   probability identity $P(T = 1 \mid e(U) = p, Y(t) = y) = p$, full discrete conditional
   independence $Y(t) \perp\!\!\!\perp T \mid e(U)$ on `TwoVarDiscoSCM`, and the zero-assumption
   measure-theoretic bridge deriving `ProbabilityTheory.IsUnconfounded` and `CondIndepFun`
   given `propensityScore` and `TwoVarDiscoSCM.propensity` directly from `TwoVarDiscoSCM`.
2. **Inverse-propensity-weighted counterfactual expectation identification**:
   $\mathbb{E}[Y(t^*)] = \mathbb{E}[Y \mathbf{1}_{T = t^*} / P(T = t^* \mid U)]$ on both
   `TwoVarDiscoSCM` (via structural unit propensities `TwoVarDiscoSCM.trtProb`, sample-space
   conditional probabilities `discreteCondProb`, and measure-theoretic `horvitzThompsonContrast`
   identification of `avgTreatmentEffect`) and `DiscoSCM.ofTwoVar` under product exogenous noise.

## Source correspondence

- `main.tex` (lines 1009–1036):
  `unitPropensity`, `TwoVarDiscoSCM.propensity`, `TwoVarDiscoSCM.jointPMF`,
  `TwoVarDiscoSCM.isProbDist_jointPMF`, `TwoVarDiscoSCM.condProb_trt_jointPMF_eq_trtProb`,
  `TwoVarDiscoSCM.unitPropensity_jointPMF_eq_propensity`,
  `condProb_trt_one_given_propensity_counterfactual_eq`,
  `condIndep_counterfactual_trt_given_propensity`,
  `condProb_trt_one_given_unitPropensity_counterfactual_eq`,
  `condIndep_counterfactual_trt_given_unitPropensity`,
  `TwoVarDiscoSCM.propensityScore_ae_eq`, `TwoVarDiscoSCM.isUnconfounded`,
  `TwoVarDiscoSCM.isUnconfounded_binary`,
  `TwoVarDiscoSCM.condIndepFun_counterfactual_pair_comap_propensityScore`,
  `TwoVarDiscoSCM.condIndepFun_counterfactual_trt_comap_propensityScore`,
  `TwoVarDiscoSCM.condIndepFun_counterfactual_trt_comap_propensity`.
- `main.tex` (`\label{lemma6}`, lines 1038–1063):
  `TwoVarDiscoSCM.exp_counterfactual_eq_ipw`,
  `TwoVarDiscoSCM.exp_counterfactual_eq_ipw_of_pos`,
  `TwoVarDiscoSCM.exp_counterfactual_eq_ipw_of_isProbDist`,
  `TwoVarDiscoSCM.exp_counterfactual_eq_ipw_condProb`,
  `TwoVarDiscoSCM.integral_horvitzThompsonContrast_eq_avgTreatmentEffect`,
  `TwoVarDiscoSCM.integral_ipw_factual_eq_counterfactual`,
  `discoJointPMF_prob_cf_factual_unit`, `discoJointPMF_prob_factual_unit`,
  `discoJointPMF_prob_unit`, `exp_counterfactual_eq_ipw_ofTwoVar`.
-/

namespace Papers.arxiv_2401_15911

open ProbabilityTheory
open scoped BigOperators

universe u

public section

/-! ### Propensity Functions and Canonical Joint Sample-Space Weights -/

/-- Unit-level propensity function $e(u) := P(T = 1 \mid U = u)$ on a finite sample space
$\Omega$. -/
noncomputable def unitPropensity {Ω U : Type*} [Fintype Ω]
    (P : Ω → ℝ) (U_var : Ω → U) (T_var : Ω → ℝ) (u : U) : ℝ :=
  discreteCondProb P (fun ω ↦ T_var ω = 1) (fun ω ↦ U_var ω = u)

/-- Definitional unfolding of `unitPropensity`. -/
theorem unitPropensity_def {Ω U : Type*} [Fintype Ω]
    (P : Ω → ℝ) (U_var : Ω → U) (T_var : Ω → ℝ) :
    unitPropensity P U_var T_var =
      fun u ↦ discreteCondProb P (fun ω ↦ T_var ω = 1) (fun ω ↦ U_var ω = u) := by rfl

/-- Pointwise evaluation of `unitPropensity` at unit `u`. -/
@[simp, grind =]
theorem unitPropensity_apply {Ω U : Type*} [Fintype Ω]
    (P : Ω → ℝ) (U_var : Ω → U) (T_var : Ω → ℝ) (u : U) :
    unitPropensity P U_var T_var u =
      discreteCondProb P (fun ω ↦ T_var ω = 1) (fun ω ↦ U_var ω = u) := by rfl

/-- Structural unit propensity score $e(u) := P(f_1(E_1; u) = 1)$ of a real-treatment
`TwoVarDiscoSCM`. -/
noncomputable def TwoVarDiscoSCM.propensity {U E₁ E₂ : Type*} {α : Type}
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α) [Fintype E₁] (u : U) : ℝ :=
  D.trtProb u 1

/-- Definitional unfolding of `TwoVarDiscoSCM.propensity`. -/
theorem TwoVarDiscoSCM.propensity_def {U E₁ E₂ : Type*} {α : Type}
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α) [Fintype E₁] :
    D.propensity = fun u ↦ D.trtProb u 1 := by rfl

/-- Pointwise evaluation of `TwoVarDiscoSCM.propensity` at unit `u`. -/
@[simp, grind =]
theorem TwoVarDiscoSCM.propensity_apply {U E₁ E₂ : Type*} {α : Type}
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α) [Fintype E₁] (u : U) :
    D.propensity u = D.trtProb u 1 := by rfl

/-- Canonical joint probability mass function on `U × (E₁ × E₂) × E₂` pairing unit selection,
factual treatment-outcome noise `(e₁, e₂)`, and independent counterfactual outcome noise `e₂'`. -/
def TwoVarDiscoSCM.jointPMF {U E₁ E₂ : Type*} {τ α : Type u}
    (D : TwoVarDiscoSCM U E₁ E₂ τ α) (ω : U × (E₁ × E₂) × E₂) : ℝ :=
  D.unitDist ω.1 * (D.trtNoiseDist ω.2.1.1 * D.outNoiseDist ω.2.1.2 * D.outNoiseDist ω.2.2)

/-- Definitional unfolding of `TwoVarDiscoSCM.jointPMF`. -/
theorem TwoVarDiscoSCM.jointPMF_def {U E₁ E₂ : Type*} {τ α : Type u}
    (D : TwoVarDiscoSCM U E₁ E₂ τ α) :
    D.jointPMF = fun ω ↦
      D.unitDist ω.1 *
        (D.trtNoiseDist ω.2.1.1 * D.outNoiseDist ω.2.1.2 * D.outNoiseDist ω.2.2) := by rfl

/-- Pointwise evaluation of `TwoVarDiscoSCM.jointPMF`. -/
@[simp, grind =]
theorem TwoVarDiscoSCM.jointPMF_apply {U E₁ E₂ : Type*} {τ α : Type u}
    (D : TwoVarDiscoSCM U E₁ E₂ τ α) (ω : U × (E₁ × E₂) × E₂) :
    D.jointPMF ω =
      D.unitDist ω.1 *
        (D.trtNoiseDist ω.2.1.1 * D.outNoiseDist ω.2.1.2 * D.outNoiseDist ω.2.2) := by rfl

/-! ### Internal Finite-Sum Factorization Helpers -/

private theorem twoVar_jointPMF_factor {U E₁ E₂ : Type*} {τ α : Type u}
    [Fintype U] [Fintype E₁] [Fintype E₂] (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    (hE₂ : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1)
    (pU : U → Prop) [DecidablePred pU]
    (pT : E₁ → U → Prop) [∀ u, DecidablePred (fun e₁ ↦ pT e₁ u)]
    (pYcf : E₂ → U → Prop) [∀ u, DecidablePred (fun e₂' ↦ pYcf e₂' u)] :
    discreteProb D.jointPMF (fun ω ↦ pU ω.1 ∧ pT ω.2.1.1 ω.1 ∧ pYcf ω.2.2 ω.1) =
      ∑ u ∈ Finset.univ.filter pU,
        D.unitDist u *
          (∑ e₁ ∈ Finset.univ.filter (fun e₁ ↦ pT e₁ u), D.trtNoiseDist e₁) *
          (∑ e₂' ∈ Finset.univ.filter (fun e₂' ↦ pYcf e₂' u), D.outNoiseDist e₂') := by
  rw [discreteProb_def, Finset.sum_filter]
  simp only [TwoVarDiscoSCM.jointPMF_apply]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans (Finset.sum_filter pU _).symm
  rw [Fintype.sum_prod_type]
  by_cases hu : pU u
  · simp only [hu, true_and, ↓reduceIte]
    have h1 :
        ∑ p : E₁ × E₂,
          (∑ e₂' : E₂,
            if pT p.1 u ∧ pYcf e₂' u then
              D.unitDist u * (D.trtNoiseDist p.1 * D.outNoiseDist p.2 * D.outNoiseDist e₂')
            else 0) =
          D.unitDist u *
            ((∑ e₁ : E₁, if pT e₁ u then D.trtNoiseDist e₁ else 0) *
              ((∑ e₂ : E₂, D.outNoiseDist e₂) *
                (∑ e₂' : E₂, if pYcf e₂' u then D.outNoiseDist e₂' else 0))) := by
      rw [Fintype.sum_prod_type, sum_univ_mul_sum_univ3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂' _ ↦ ?_
      by_cases h1t : pT e₁ u
      · by_cases h2y : pYcf e₂' u
        · simp only [h1t, h2y, and_self, ↓reduceIte]; ring
        · simp [h1t, h2y]
      · simp [h1t]
    rw [h1, hE₂, one_mul, ← Finset.sum_filter, ← Finset.sum_filter, mul_assoc]
  · simp [hu]

private theorem trtProb_zero_of_binary {U E₁ E₂ : Type*} {α : Type}
    [Fintype E₁]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α) (hE₁ : ∑ e₁ : E₁, D.trtNoiseDist e₁ = 1)
    (hT : ∀ e₁ u, D.f₁ e₁ u = 0 ∨ D.f₁ e₁ u = 1) (u : U) :
    D.trtProb u 0 = 1 - D.trtProb u 1 := by
  classical
  rw [TwoVarDiscoSCM.trtProb_def, TwoVarDiscoSCM.trtProb_def, eq_sub_iff_add_eq,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun e₁ _ ↦ ?_).trans hE₁
  rcases hT e₁ u with h | h <;> norm_num [h]

private theorem trtProb_other_of_binary {U E₁ E₂ : Type*} {α : Type}
    [Fintype E₁]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hT : ∀ e₁ u, D.f₁ e₁ u = 0 ∨ D.f₁ e₁ u = 1) (u : U) {b : ℝ}
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    D.trtProb u b = 0 := by
  classical
  rw [TwoVarDiscoSCM.trtProb_def, Finset.sum_filter]
  refine Finset.sum_eq_zero fun e₁ _ ↦ ?_
  rcases hT e₁ u with h | h <;> simp [h, hb0.symm, hb1.symm]

/-! ### Propensity Score Conditional Independence -/

/-- When `D.unitDist`, `D.trtNoiseDist`, and `D.outNoiseDist` are valid probability distributions,
the induced joint sample-space distribution `D.jointPMF` satisfies `IsProbDist`. -/
theorem TwoVarDiscoSCM.isProbDist_jointPMF {U E₁ E₂ : Type*} {τ α : Type u}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    (hU : IsProbDist D.unitDist) (hE₁ : IsProbDist D.trtNoiseDist)
    (hE₂ : IsProbDist D.outNoiseDist) :
    IsProbDist D.jointPMF := by
  rw [isProbDist_iff]
  refine ⟨fun ω ↦ ?_, ?_⟩
  · rw [TwoVarDiscoSCM.jointPMF_apply]
    exact mul_nonneg (hU.nonneg ω.1)
      (mul_nonneg (mul_nonneg (hE₁.nonneg ω.2.1.1) (hE₂.nonneg ω.2.1.2)) (hE₂.nonneg ω.2.2))
  · have hsum : discreteProb D.jointPMF (fun _ ↦ True) = ∑ ω, D.jointPMF ω := by
      rw [discreteProb_def]; simp
    rw [← hsum]
    refine (discreteProb_congr D.jointPMF
      (A' := fun _ ↦ True ∧ True ∧ True) fun _ ↦ by simp).trans ?_
    rw [twoVar_jointPMF_factor D hE₂.sum_eq_one (fun _ ↦ True) (fun _ _ ↦ True)
      (fun _ _ ↦ True)]
    simp [hE₁.sum_eq_one, hE₂.sum_eq_one, hU.sum_eq_one]

/-- On any unit `u` with nonzero selection weight `D.unitDist u ≠ 0`, the sample-space conditional
treatment probability $P(T = t \mid U = u)$ under `D.jointPMF` coincides with `D.trtProb u t`. -/
theorem TwoVarDiscoSCM.condProb_trt_jointPMF_eq_trtProb {U E₁ E₂ : Type*} {τ α : Type u}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ τ α)
    (hE₁ : ∑ e₁ : E₁, D.trtNoiseDist e₁ = 1)
    (hE₂ : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1)
    {u : U} (hu : D.unitDist u ≠ 0) (t : τ) :
    discreteCondProb D.jointPMF (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = t) (fun ω ↦ ω.1 = u) =
      D.trtProb u t := by
  classical
  rw [discreteCondProb_eq_div_discreteProb]
  have hnum :
      discreteProb D.jointPMF (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = t ∧ ω.1 = u) =
        D.unitDist u * D.trtProb u t := by
    refine (discreteProb_congr D.jointPMF
      (A' := fun ω ↦ ω.1 = u ∧ D.f₁ ω.2.1.1 ω.1 = t ∧ True) fun _ ↦ by tauto).trans ?_
    rw [twoVar_jointPMF_factor D hE₂ (fun u' ↦ u' = u) (fun e₁ u' ↦ D.f₁ e₁ u' = t)
      (fun _ _ ↦ True)]
    simp [Finset.sum_filter, hE₂, TwoVarDiscoSCM.trtProb_def]
  have hden : discreteProb D.jointPMF (fun ω ↦ ω.1 = u) = D.unitDist u := by
    refine (discreteProb_congr D.jointPMF
      (A' := fun ω ↦ ω.1 = u ∧ True ∧ True) fun _ ↦ by tauto).trans ?_
    rw [twoVar_jointPMF_factor D hE₂ (fun u' ↦ u' = u) (fun _ _ ↦ True) (fun _ _ ↦ True)]
    simp [Finset.sum_filter, hE₁, hE₂]
  rw [hnum, hden, mul_div_cancel_left₀ _ hu]

/-- On any unit `u` with nonzero selection weight `D.unitDist u ≠ 0`, the sample-space
`unitPropensity` of `D.jointPMF` coincides with `D.propensity u`. -/
theorem TwoVarDiscoSCM.unitPropensity_jointPMF_eq_propensity {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hE₁ : ∑ e₁ : E₁, D.trtNoiseDist e₁ = 1)
    (hE₂ : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1)
    {u : U} (hu : D.unitDist u ≠ 0) :
    unitPropensity D.jointPMF Prod.fst (fun ω ↦ D.f₁ ω.2.1.1 ω.1) u = D.propensity u := by
  rw [unitPropensity_apply, TwoVarDiscoSCM.propensity_apply]
  exact D.condProb_trt_jointPMF_eq_trtProb hE₁ hE₂ hu 1

private theorem condProb_trt_one_given_score_counterfactual_aux {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hE₁ : ∑ e₁ : E₁, D.trtNoiseDist e₁ = 1)
    (hE₂ : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1)
    (e : U → ℝ) (he : ∀ u, D.unitDist u ≠ 0 → e u = D.trtProb u 1)
    (t p : ℝ) (y : α)
    (hden : discreteProb D.jointPMF (fun ω ↦ e ω.1 = p ∧ D.f₂ t ω.2.2 ω.1 = y) ≠ 0) :
    discreteCondProb D.jointPMF (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = 1)
      (fun ω ↦ e ω.1 = p ∧ D.f₂ t ω.2.2 ω.1 = y) = p := by
  classical
  rw [discreteCondProb_eq_div_discreteProb]
  have hnum_eq :
      discreteProb D.jointPMF
          (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = 1 ∧ (e ω.1 = p ∧ D.f₂ t ω.2.2 ω.1 = y)) =
        p * discreteProb D.jointPMF (fun ω ↦ e ω.1 = p ∧ D.f₂ t ω.2.2 ω.1 = y) := by
    have hL : discreteProb D.jointPMF
        (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = 1 ∧ (e ω.1 = p ∧ D.f₂ t ω.2.2 ω.1 = y)) = _ :=
      (discreteProb_congr D.jointPMF
        (A' := fun ω ↦ e ω.1 = p ∧ D.f₁ ω.2.1.1 ω.1 = 1 ∧ D.f₂ t ω.2.2 ω.1 = y)
        fun _ ↦ by tauto).trans
        (twoVar_jointPMF_factor D hE₂ (fun u ↦ e u = p)
          (fun e₁ u ↦ D.f₁ e₁ u = 1) (fun e₂' u ↦ D.f₂ t e₂' u = y))
    have hR : discreteProb D.jointPMF (fun ω ↦ e ω.1 = p ∧ D.f₂ t ω.2.2 ω.1 = y) = _ :=
      (discreteProb_congr D.jointPMF
        (A' := fun ω ↦ e ω.1 = p ∧ True ∧ D.f₂ t ω.2.2 ω.1 = y)
        fun _ ↦ by tauto).trans
        (twoVar_jointPMF_factor D hE₂ (fun u ↦ e u = p)
          (fun _ _ ↦ True) (fun e₂' u ↦ D.f₂ t e₂' u = y))
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu_mem ↦ ?_
    have hep : e u = p := (Finset.mem_filter.mp hu_mem).2
    rw [Finset.filter_true, hE₁, mul_one, ← TwoVarDiscoSCM.trtProb_def]
    by_cases hu0 : D.unitDist u = 0
    · simp [hu0]
    · rw [← he u hu0, hep]; ring
  rw [hnum_eq, mul_div_cancel_right₀ _ hden]

private theorem condIndep_counterfactual_trt_given_score_aux {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hE₁ : ∑ e₁ : E₁, D.trtNoiseDist e₁ = 1)
    (hE₂ : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1)
    (hT : ∀ e₁ u, D.f₁ e₁ u = 0 ∨ D.f₁ e₁ u = 1)
    (e : U → ℝ) (he : ∀ u, D.unitDist u ≠ 0 → e u = D.trtProb u 1)
    (t p b : ℝ) (y : α) :
    discreteCondProb D.jointPMF (fun ω ↦ D.f₂ t ω.2.2 ω.1 = y ∧ D.f₁ ω.2.1.1 ω.1 = b)
        (fun ω ↦ e ω.1 = p) =
      discreteCondProb D.jointPMF (fun ω ↦ D.f₂ t ω.2.2 ω.1 = y) (fun ω ↦ e ω.1 = p) *
        discreteCondProb D.jointPMF (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = b) (fun ω ↦ e ω.1 = p) := by
  classical
  simp only [discreteCondProb_eq_div_discreteProb]
  set Z := discreteProb D.jointPMF (fun ω ↦ e ω.1 = p)
  by_cases hZ : Z = 0
  · simp [Z, hZ]
  · have hZ_sum : Z = ∑ u ∈ Finset.univ.filter (fun u ↦ e u = p), D.unitDist u := by
      dsimp only [Z]
      refine (discreteProb_congr D.jointPMF
        (A' := fun ω ↦ e ω.1 = p ∧ True ∧ True) fun _ ↦ by tauto).trans ?_
      rw [twoVar_jointPMF_factor D hE₂ (fun u ↦ e u = p) (fun _ _ ↦ True) (fun _ _ ↦ True)]
      simp [hE₁, hE₂]
    have hJoint :
        discreteProb D.jointPMF
            (fun ω ↦ (D.f₂ t ω.2.2 ω.1 = y ∧ D.f₁ ω.2.1.1 ω.1 = b) ∧ e ω.1 = p) =
          ∑ u ∈ Finset.univ.filter (fun u ↦ e u = p),
            D.unitDist u * D.trtProb u b * D.indivOutcomeProb u t y := by
      refine (discreteProb_congr D.jointPMF
        (A' := fun ω ↦ e ω.1 = p ∧ D.f₁ ω.2.1.1 ω.1 = b ∧ D.f₂ t ω.2.2 ω.1 = y)
        fun _ ↦ by tauto).trans ?_
      rw [twoVar_jointPMF_factor D hE₂ (fun u ↦ e u = p)
        (fun e₁ u ↦ D.f₁ e₁ u = b) (fun e₂' u ↦ D.f₂ t e₂' u = y)]
      simp [TwoVarDiscoSCM.trtProb_def, TwoVarDiscoSCM.indivOutcomeProb_def]
    have hY :
        discreteProb D.jointPMF (fun ω ↦ D.f₂ t ω.2.2 ω.1 = y ∧ e ω.1 = p) =
          ∑ u ∈ Finset.univ.filter (fun u ↦ e u = p),
            D.unitDist u * D.indivOutcomeProb u t y := by
      refine (discreteProb_congr D.jointPMF
        (A' := fun ω ↦ e ω.1 = p ∧ True ∧ D.f₂ t ω.2.2 ω.1 = y)
        fun _ ↦ by tauto).trans ?_
      rw [twoVar_jointPMF_factor D hE₂ (fun u ↦ e u = p)
        (fun _ _ ↦ True) (fun e₂' u ↦ D.f₂ t e₂' u = y)]
      simp [hE₁, TwoVarDiscoSCM.indivOutcomeProb_def]
    have hB :
        discreteProb D.jointPMF (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = b ∧ e ω.1 = p) =
          ∑ u ∈ Finset.univ.filter (fun u ↦ e u = p), D.unitDist u * D.trtProb u b := by
      refine (discreteProb_congr D.jointPMF
        (A' := fun ω ↦ e ω.1 = p ∧ D.f₁ ω.2.1.1 ω.1 = b ∧ True)
        fun _ ↦ by tauto).trans ?_
      rw [twoVar_jointPMF_factor D hE₂ (fun u ↦ e u = p)
        (fun e₁ u ↦ D.f₁ e₁ u = b) (fun _ _ ↦ True)]
      simp [hE₂, TwoVarDiscoSCM.trtProb_def]
    rw [hJoint, hY, hB]
    have hfactor : ∀ c : ℝ,
        (∀ u, e u = p → D.unitDist u ≠ 0 → D.trtProb u b = c) →
        (∑ u ∈ Finset.univ.filter (fun u ↦ e u = p),
            D.unitDist u * D.trtProb u b * D.indivOutcomeProb u t y) / Z =
          (∑ u ∈ Finset.univ.filter (fun u ↦ e u = p),
            D.unitDist u * D.indivOutcomeProb u t y) / Z *
          ((∑ u ∈ Finset.univ.filter (fun u ↦ e u = p), D.unitDist u * D.trtProb u b) / Z) := by
      intro c hc
      have h1 :
          (∑ u ∈ Finset.univ.filter (fun u ↦ e u = p),
              D.unitDist u * D.trtProb u b * D.indivOutcomeProb u t y) =
            c * ∑ u ∈ Finset.univ.filter (fun u ↦ e u = p),
              D.unitDist u * D.indivOutcomeProb u t y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu_mem ↦ ?_
        by_cases hu0 : D.unitDist u = 0
        · simp [hu0]
        · rw [hc u (Finset.mem_filter.mp hu_mem).2 hu0]; ring
      have h2 :
          (∑ u ∈ Finset.univ.filter (fun u ↦ e u = p), D.unitDist u * D.trtProb u b) = c * Z := by
        rw [hZ_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu_mem ↦ ?_
        by_cases hu0 : D.unitDist u = 0
        · simp [hu0]
        · rw [hc u (Finset.mem_filter.mp hu_mem).2 hu0]; ring
      rw [h1, h2]
      by_cases hc0 : c = 0
      · simp [hc0]
      · rw [mul_div_cancel_right₀ _ hZ]; ring
    by_cases hb1 : b = 1
    · subst hb1; exact hfactor p fun u hep hu0 ↦ (he u hu0).symm.trans hep
    · by_cases hb0 : b = 0
      · subst hb0
        exact hfactor (1 - p) fun u hep hu0 ↦ by
          rw [trtProb_zero_of_binary D hE₁ hT u, ← he u hu0, hep]
      · exact hfactor 0 fun u _ _ ↦ trtProb_other_of_binary D hT u hb0 hb1

/-- Tower-law propensity identity: in a binary-treatment `TwoVarDiscoSCM`, conditioned on
$e(U) = p$ and $Y(t) = y$ (with nonzero joint probability), the conditional probability of
$T = 1$ equals $p$ independently of $y$. -/
theorem condProb_trt_one_given_propensity_counterfactual_eq {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hE₁ : IsProbDist D.trtNoiseDist) (hE₂ : IsProbDist D.outNoiseDist)
    (t p : ℝ) (y : α)
    (hden : discreteProb D.jointPMF (fun ω ↦ D.propensity ω.1 = p ∧ D.f₂ t ω.2.2 ω.1 = y) ≠ 0) :
    discreteCondProb D.jointPMF (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = 1)
      (fun ω ↦ D.propensity ω.1 = p ∧ D.f₂ t ω.2.2 ω.1 = y) = p := by
  classical
  exact condProb_trt_one_given_score_counterfactual_aux D hE₁.sum_eq_one hE₂.sum_eq_one
    D.propensity (fun _ _ ↦ rfl) t p y hden

/-- Propensity score conditional independence $Y(t) \perp\!\!\!\perp T \mid e(U)$ in a
binary-treatment `TwoVarDiscoSCM` using `D.propensity`. -/
theorem condIndep_counterfactual_trt_given_propensity {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hE₁ : IsProbDist D.trtNoiseDist) (hE₂ : IsProbDist D.outNoiseDist)
    (hT : ∀ e₁ u, D.f₁ e₁ u = 0 ∨ D.f₁ e₁ u = 1)
    (t p b : ℝ) (y : α) :
    discreteCondProb D.jointPMF (fun ω ↦ D.f₂ t ω.2.2 ω.1 = y ∧ D.f₁ ω.2.1.1 ω.1 = b)
        (fun ω ↦ D.propensity ω.1 = p) =
      discreteCondProb D.jointPMF (fun ω ↦ D.f₂ t ω.2.2 ω.1 = y)
          (fun ω ↦ D.propensity ω.1 = p) *
        discreteCondProb D.jointPMF (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = b)
          (fun ω ↦ D.propensity ω.1 = p) := by
  classical
  exact condIndep_counterfactual_trt_given_score_aux D hE₁.sum_eq_one hE₂.sum_eq_one hT
    D.propensity (fun _ _ ↦ rfl) t p b y

/-- Tower-law propensity identity formulated directly in terms of sample-space
`unitPropensity`. -/
theorem condProb_trt_one_given_unitPropensity_counterfactual_eq {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hE₁ : IsProbDist D.trtNoiseDist) (hE₂ : IsProbDist D.outNoiseDist)
    (t p : ℝ) (y : α)
    (hden : discreteProb D.jointPMF
      (fun ω ↦ unitPropensity D.jointPMF Prod.fst (fun ω' ↦ D.f₁ ω'.2.1.1 ω'.1) ω.1 = p ∧
        D.f₂ t ω.2.2 ω.1 = y) ≠ 0) :
    discreteCondProb D.jointPMF (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = 1)
      (fun ω ↦ unitPropensity D.jointPMF Prod.fst (fun ω' ↦ D.f₁ ω'.2.1.1 ω'.1) ω.1 = p ∧
        D.f₂ t ω.2.2 ω.1 = y) = p := by
  classical
  exact condProb_trt_one_given_score_counterfactual_aux D hE₁.sum_eq_one hE₂.sum_eq_one
    (unitPropensity D.jointPMF Prod.fst (fun ω' ↦ D.f₁ ω'.2.1.1 ω'.1))
    (fun _ hu ↦ D.unitPropensity_jointPMF_eq_propensity hE₁.sum_eq_one hE₂.sum_eq_one hu)
    t p y hden

/-- Propensity score conditional independence $Y(t) \perp\!\!\!\perp T \mid e(U)$ formulated
directly in terms of sample-space `unitPropensity`. -/
theorem condIndep_counterfactual_trt_given_unitPropensity {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hE₁ : IsProbDist D.trtNoiseDist) (hE₂ : IsProbDist D.outNoiseDist)
    (hT : ∀ e₁ u, D.f₁ e₁ u = 0 ∨ D.f₁ e₁ u = 1)
    (t p b : ℝ) (y : α) :
    discreteCondProb D.jointPMF (fun ω ↦ D.f₂ t ω.2.2 ω.1 = y ∧ D.f₁ ω.2.1.1 ω.1 = b)
        (fun ω ↦ unitPropensity D.jointPMF Prod.fst (fun ω' ↦ D.f₁ ω'.2.1.1 ω'.1) ω.1 = p) =
      discreteCondProb D.jointPMF (fun ω ↦ D.f₂ t ω.2.2 ω.1 = y)
          (fun ω ↦ unitPropensity D.jointPMF Prod.fst (fun ω' ↦ D.f₁ ω'.2.1.1 ω'.1) ω.1 = p) *
        discreteCondProb D.jointPMF (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = b)
          (fun ω ↦ unitPropensity D.jointPMF Prod.fst (fun ω' ↦ D.f₁ ω'.2.1.1 ω'.1) ω.1 = p) := by
  classical
  exact condIndep_counterfactual_trt_given_score_aux D hE₁.sum_eq_one hE₂.sum_eq_one hT
    (unitPropensity D.jointPMF Prod.fst (fun ω' ↦ D.f₁ ω'.2.1.1 ω'.1))
    (fun _ hu ↦ D.unitPropensity_jointPMF_eq_propensity hE₁.sum_eq_one hE₂.sum_eq_one hu)
    t p b y

/-! ### Finite-Measure Integral Helpers and Measure-Theoretic Propensity Bridge -/

section MeasureTheoreticPropensity

open MeasureTheory

private theorem toPMF_toMeasure_real_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : Ω → ℝ} (hP : IsProbDist P) (ω : Ω) :
    (hP.toPMF.toMeasure).real {ω} = P ω := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
    hP.toReal_toPMF_apply]

private theorem integral_toPMF_toMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : Ω → ℝ} (hP : IsProbDist P) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(hP.toPMF.toMeasure) = discreteExp P f := by
  rw [integral_fintype Integrable.of_finite, discreteExp_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, toPMF_toMeasure_real_singleton hP ω]

private theorem setIntegral_toPMF_toMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : Ω → ℝ} (hP : IsProbDist P) (s : Set Ω)
    [DecidablePred (· ∈ s)] (f : Ω → ℝ) :
    ∫ ω in s, f ω ∂(hP.toPMF.toMeasure) =
      ∑ ω ∈ Finset.univ.filter (· ∈ s), P ω * f ω := by
  rw [← integral_indicator s.toFinite.measurableSet, integral_toPMF_toMeasure hP,
    discreteExp_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : ω ∈ s <;> simp [hω]

private theorem ae_iff_of_toPMF_toMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : Ω → ℝ} (hP : IsProbDist P) {p : Ω → Prop} :
    (∀ᵐ ω ∂(hP.toPMF.toMeasure), p ω) ↔ ∀ ω, P ω ≠ 0 → p ω := by
  classical
  rw [ae_iff]
  refine ⟨fun h0 ω hPω ↦ by_contra fun hn ↦ hPω ?_, fun h ↦ ?_⟩
  · have hle : hP.toPMF.toMeasure {ω} ≤ hP.toPMF.toMeasure {ω' | ¬p ω'} :=
      measure_mono fun _ hmem ↦ by rwa [Set.mem_singleton_iff.mp hmem]
    rw [h0, nonpos_iff_eq_zero] at hle
    have hr := congrArg ENNReal.toReal hle
    rwa [← measureReal_def, toPMF_toMeasure_real_singleton hP, ENNReal.toReal_zero] at hr
  · rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    by_cases hω : p ω
    · simp [hω]
    · have h0 : P ω = 0 := by_contra fun hne ↦ hω (h ω hne)
      simp [hω, IsProbDist.toPMF_apply, h0]

/-- The measure-theoretic propensity score $\mathbb{E}_\mu[\mathbf{1}_{\{T = 1\}} \mid \sigma(U)]$
on the canonical joint product measure $\mu$ of a `TwoVarDiscoSCM` agrees $\mu$-almost everywhere
with the structural unit propensity `D.propensity ω.1`. -/
theorem TwoVarDiscoSCM.propensityScore_ae_eq {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E₁] [DiscreteMeasurableSpace E₁]
    [MeasurableSpace E₂] [DiscreteMeasurableSpace E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hU : IsProbDist D.unitDist) (hE₁ : IsProbDist D.trtNoiseDist)
    (hE₂ : IsProbDist D.outNoiseDist) :
    let Ω := U × (E₁ × E₂) × E₂
    let μ := (D.isProbDist_jointPMF hU hE₁ hE₂).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ @decide (D.f₁ ω.2.1.1 ω.1 = 1) (Classical.propDecidable _)
    propensityScore T (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ =ᵐ[μ]
      fun ω ↦ D.propensity ω.1 := by
  classical
  intro Ω μ T
  rw [propensityScore_def]
  have hgm :
      AEStronglyMeasurable[MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance]
        (fun ω : Ω ↦ D.propensity ω.1) μ :=
    ((Measurable.of_discrete : Measurable D.propensity).comp
      (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable
  refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
    (measurable_fst : Measurable (Prod.fst : Ω → U))
    Integrable.of_finite Integrable.of_finite hgm fun u ↦ ?_).symm
  rw [setIntegral_toPMF_toMeasure, setIntegral_toPMF_toMeasure]
  have hL :
      ∑ ω ∈ Finset.univ.filter (· ∈ (Prod.fst : Ω → U) ⁻¹' {u}),
          D.jointPMF ω * D.propensity ω.1 =
        D.unitDist u * D.propensity u := by
    have hmul :
        ∑ ω ∈ Finset.univ.filter (· ∈ (Prod.fst : Ω → U) ⁻¹' {u}),
            D.jointPMF ω * D.propensity ω.1 =
          discreteProb D.jointPMF (fun ω ↦ ω.1 = u ∧ True ∧ True) * D.propensity u := by
      rw [discreteProb_def, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : ω.1 = u <;> simp [hω]
    rw [hmul, twoVar_jointPMF_factor D hE₂.sum_eq_one (fun u' ↦ u' = u)
      (fun _ _ ↦ True) (fun _ _ ↦ True)]
    simp [Finset.sum_filter, hE₁.sum_eq_one, hE₂.sum_eq_one]
  have hR :
      ∑ ω ∈ Finset.univ.filter (· ∈ (Prod.fst : Ω → U) ⁻¹' {u}),
          D.jointPMF ω * {ω' | T ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω =
        D.unitDist u * D.propensity u := by
    have hev :
        ∑ ω ∈ Finset.univ.filter (· ∈ (Prod.fst : Ω → U) ⁻¹' {u}),
            D.jointPMF ω * {ω' | T ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω =
          discreteProb D.jointPMF (fun ω ↦ ω.1 = u ∧ D.f₁ ω.2.1.1 ω.1 = 1 ∧ True) := by
      rw [discreteProb_def, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : ω.1 = u
      · by_cases ht : D.f₁ ω.2.1.1 u = 1 <;> simp [T, hω, ht]
      · simp [hω]
    rw [hev, twoVar_jointPMF_factor D hE₂.sum_eq_one (fun u' ↦ u' = u)
      (fun e₁ u' ↦ D.f₁ e₁ u' = 1) (fun _ _ ↦ True)]
    simp [Finset.sum_filter, hE₂.sum_eq_one, TwoVarDiscoSCM.trtProb_def,
      TwoVarDiscoSCM.propensity_apply]
  exact hL.trans hR.symm

private theorem twoVar_condExp_indicator_true_comap_u_e2 {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E₁] [DiscreteMeasurableSpace E₁]
    [MeasurableSpace E₂] [DiscreteMeasurableSpace E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hU : IsProbDist D.unitDist) (hE₁ : IsProbDist D.trtNoiseDist)
    (hE₂ : IsProbDist D.outNoiseDist) :
    let Ω := U × (E₁ × E₂) × E₂
    let μ := (D.isProbDist_jointPMF hU hE₁ hE₂).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ @decide (D.f₁ ω.2.1.1 ω.1 = 1) (Classical.propDecidable _)
    let πU₂ : Ω → U × E₂ := fun ω ↦ (ω.1, ω.2.2)
    μ[{ω | T ω = true}.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap πU₂ inferInstance] =ᵐ[μ] fun ω ↦ D.propensity ω.1 := by
  classical
  intro Ω μ T πU₂
  have hgm :
      AEStronglyMeasurable[MeasurableSpace.comap πU₂ inferInstance]
        (fun ω : Ω ↦ D.propensity ω.1) μ :=
    ((Measurable.of_discrete : Measurable (fun p : U × E₂ ↦ D.propensity p.1)).comp
      (comap_measurable πU₂)).stronglyMeasurable.aestronglyMeasurable
  refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
    (Measurable.of_discrete : Measurable πU₂)
    Integrable.of_finite Integrable.of_finite hgm fun p ↦ ?_).symm
  rw [setIntegral_toPMF_toMeasure, setIntegral_toPMF_toMeasure]
  have hL :
      ∑ ω ∈ Finset.univ.filter (· ∈ πU₂ ⁻¹' {p}), D.jointPMF ω * D.propensity ω.1 =
        D.unitDist p.1 * D.outNoiseDist p.2 * D.propensity p.1 := by
    have hmul :
        ∑ ω ∈ Finset.univ.filter (· ∈ πU₂ ⁻¹' {p}), D.jointPMF ω * D.propensity ω.1 =
          discreteProb D.jointPMF (fun ω ↦ ω.1 = p.1 ∧ True ∧ ω.2.2 = p.2) *
            D.propensity p.1 := by
      rw [discreteProb_def, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : πU₂ ω = p
      · have h1 : ω.1 = p.1 := congrArg Prod.fst hω
        have h2 : ω.2.2 = p.2 := congrArg Prod.snd hω
        simp [hω, h1, h2]
      · have hne : ¬(ω.1 = p.1 ∧ ω.2.2 = p.2) := fun ⟨h1, h2⟩ ↦ hω (Prod.ext h1 h2)
        simp [hω, hne]
    rw [hmul, twoVar_jointPMF_factor D hE₂.sum_eq_one (fun u' ↦ u' = p.1)
      (fun _ _ ↦ True) (fun e₂' _ ↦ e₂' = p.2)]
    simp [Finset.sum_filter, hE₁.sum_eq_one, mul_right_comm]
  have hR :
      ∑ ω ∈ Finset.univ.filter (· ∈ πU₂ ⁻¹' {p}),
          D.jointPMF ω * {ω' | T ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω =
        D.unitDist p.1 * D.outNoiseDist p.2 * D.propensity p.1 := by
    have hev :
        ∑ ω ∈ Finset.univ.filter (· ∈ πU₂ ⁻¹' {p}),
            D.jointPMF ω * {ω' | T ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω =
          discreteProb D.jointPMF
            (fun ω ↦ ω.1 = p.1 ∧ D.f₁ ω.2.1.1 ω.1 = 1 ∧ ω.2.2 = p.2) := by
      rw [discreteProb_def, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : πU₂ ω = p
      · have h1 : ω.1 = p.1 := congrArg Prod.fst hω
        have h2 : ω.2.2 = p.2 := congrArg Prod.snd hω
        by_cases ht : D.f₁ ω.2.1.1 p.1 = 1 <;> simp [T, hω, h1, h2, ht]
      · have hne : ¬(ω.1 = p.1 ∧ D.f₁ ω.2.1.1 ω.1 = 1 ∧ ω.2.2 = p.2) := fun ⟨h1, _, h2⟩ ↦
          hω (Prod.ext h1 h2)
        simp [hω, hne]
    rw [hev, twoVar_jointPMF_factor D hE₂.sum_eq_one (fun u' ↦ u' = p.1)
      (fun e₁ u' ↦ D.f₁ e₁ u' = 1) (fun e₂' _ ↦ e₂' = p.2)]
    simp only [Finset.sum_filter, TwoVarDiscoSCM.propensity_apply, TwoVarDiscoSCM.trtProb_def]
    simp [mul_right_comm]
  exact hL.trans hR.symm

private theorem twoVar_condIndep_of_condExp_eq_propensity
    {U E₁ E₂ : Type*} {α : Type} {β γ : Type*}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E₁] [DiscreteMeasurableSpace E₁]
    [MeasurableSpace E₂] [DiscreteMeasurableSpace E₂]
    [MeasurableSpace β] [MeasurableSpace γ]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hU : IsProbDist D.unitDist) (hE₁ : IsProbDist D.trtNoiseDist)
    (hE₂ : IsProbDist D.outNoiseDist)
    (G : U × (E₁ × E₂) × E₂ → β) (M : U × (E₁ × E₂) × E₂ → γ)
    (hmGU : MeasurableSpace.comap G inferInstance ≤
      MeasurableSpace.comap (Prod.fst : U × (E₁ × E₂) × E₂ → U) inferInstance)
    (hmMU₂ : MeasurableSpace.comap M inferInstance ≤
      MeasurableSpace.comap (fun ω : U × (E₁ × E₂) × E₂ ↦ (ω.1, ω.2.2)) inferInstance)
    (hG_eq :
      (D.isProbDist_jointPMF hU hE₁ hE₂).toPMF.toMeasure[
          {ω : U × (E₁ × E₂) × E₂ |
            @decide (D.f₁ ω.2.1.1 ω.1 = 1) (Classical.propDecidable _) = true}.indicator
            (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap G inferInstance] =ᵐ[
          (D.isProbDist_jointPMF hU hE₁ hE₂).toPMF.toMeasure]
        fun ω ↦ D.propensity ω.1) :
    let Ω := U × (E₁ × E₂) × E₂
    let μ := (D.isProbDist_jointPMF hU hE₁ hE₂).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ @decide (D.f₁ ω.2.1.1 ω.1 = 1) (Classical.propDecidable _)
    CondIndep (MeasurableSpace.comap G inferInstance)
      (MeasurableSpace.comap M inferInstance) (MeasurableSpace.comap T inferInstance)
      (hmGU.trans measurable_fst.comap_le) μ := by
  intro Ω μ T
  let πU₂ : Ω → U × E₂ := fun ω ↦ (ω.1, ω.2.2)
  have hmU₂ : MeasurableSpace.comap πU₂ inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    Measurable.of_discrete.comap_le
  have hmUU₂ :
      MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance ≤
        MeasurableSpace.comap πU₂ inferInstance := by
    change MeasurableSpace.comap (Prod.fst ∘ πU₂) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hmG :
      MeasurableSpace.comap G inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hmGU.trans measurable_fst.comap_le
  have hmM :
      MeasurableSpace.comap M inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hmMU₂.trans hmU₂
  have hmT :
      MeasurableSpace.comap T inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    Measurable.of_discrete.comap_le
  have hm_sup :
      MeasurableSpace.comap M inferInstance ⊔ MeasurableSpace.comap G inferInstance ≤
        MeasurableSpace.comap πU₂ inferInstance :=
    sup_le hmMU₂ (hmGU.trans hmUU₂)
  have htrue :
      μ[{ω | T ω = true}.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap M inferInstance ⊔ MeasurableSpace.comap G inferInstance] =ᵐ[μ]
        μ[{ω | T ω = true}.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap G inferInstance] :=
    TauCeti.MeasureTheory.condExp_ae_eq_of_le_of_le le_sup_right hm_sup hmU₂
      ((twoVar_condExp_indicator_true_comap_u_e2 D hU hE₁ hE₂).trans hG_eq.symm)
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hmM hmG hmT fun H hH ↦ ?_
  rcases hH with ⟨s, _, rfl⟩
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have huniv : T ⁻¹' s = Set.univ := by
      ext ω; cases h : T ω <;> simp only [Set.mem_preimage, Set.mem_univ, h, ht, hf]
    rw [huniv]
    have h1 :
        μ[Set.univ.indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap M inferInstance ⊔ MeasurableSpace.comap G inferInstance] =
          fun _ ↦ (1 : ℝ) := by
      simpa only [Set.indicator_univ] using condExp_const (sup_le hmM hmG) (1 : ℝ)
    have h2 :
        μ[Set.univ.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap G inferInstance] =
          fun _ ↦ (1 : ℝ) := by
      simpa only [Set.indicator_univ] using condExp_const hmG (1 : ℝ)
    rw [h1, h2]
  · have htr : T ⁻¹' s = {ω | T ω = true} := by
      ext ω; cases h : T ω <;>
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, h, ht, hf, Bool.false_eq_true]
    rwa [htr]
  · have hfl : T ⁻¹' s = {ω | T ω = false} := by
      ext ω; cases h : T ω <;>
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, h, ht, hf, Bool.true_eq_false]
    rw [hfl]
    have hT_meas : Measurable T := Measurable.of_discrete
    refine (condExp_indicator_false_ae_eq_one_sub_propensityScore
      (sup_le hmM hmG) hT_meas).trans ?_
    refine Filter.EventuallyEq.trans ?_
      (condExp_indicator_false_ae_eq_one_sub_propensityScore hmG hT_meas).symm
    rw [propensityScore_def, propensityScore_def]
    exact Filter.EventuallyEq.sub Filter.EventuallyEq.rfl htrue
  · have hemp : T ⁻¹' s = ∅ := by
      ext ω; cases h : T ω <;>
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, h, ht, hf]
    rw [hemp]; simp

/-- Conditional unconfoundedness given the unit-selection $\sigma$-algebra `mU = σ(U)` derived
from the structural product factorization of `TwoVarDiscoSCM.jointPMF` with no external
unconfoundedness hypothesis. -/
theorem TwoVarDiscoSCM.isUnconfounded {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E₁] [DiscreteMeasurableSpace E₁]
    [MeasurableSpace E₂] [DiscreteMeasurableSpace E₂] [MeasurableSpace α]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hU : IsProbDist D.unitDist) (hE₁ : IsProbDist D.trtNoiseDist)
    (hE₂ : IsProbDist D.outNoiseDist) (t₀ t₁ : ℝ) :
    let Ω := U × (E₁ × E₂) × E₂
    let μ := (D.isProbDist_jointPMF hU hE₁ hE₂).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ @decide (D.f₁ ω.2.1.1 ω.1 = 1) (Classical.propDecidable _)
    IsUnconfounded T (fun ω ↦ D.f₂ t₀ ω.2.2 ω.1) (fun ω ↦ D.f₂ t₁ ω.2.2 ω.1)
      (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) measurable_fst.comap_le μ := by
  intro Ω μ T
  let πU₂ : Ω → U × E₂ := fun ω ↦ (ω.1, ω.2.2)
  let Ypair : Ω → α × α := fun ω ↦ (D.f₂ t₀ ω.2.2 ω.1, D.f₂ t₁ ω.2.2 ω.1)
  have hmYU₂ :
      MeasurableSpace.comap Ypair inferInstance ≤ MeasurableSpace.comap πU₂ inferInstance := by
    change MeasurableSpace.comap
      ((fun p : U × E₂ ↦ (D.f₂ t₀ p.2 p.1, D.f₂ t₁ p.2 p.1)) ∘ πU₂) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  have hU_eq :
      μ[{ω | T ω = true}.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance] =ᵐ[μ]
        fun ω ↦ D.propensity ω.1 := by
    simpa only [propensityScore_def] using D.propensityScore_ae_eq hU hE₁ hE₂
  rw [isUnconfounded_iff]
  exact (twoVar_condIndep_of_condExp_eq_propensity D hU hE₁ hE₂ Prod.fst Ypair le_rfl hmYU₂
    hU_eq).symm

/-- Binary specialization (`t₀ = 0`, `t₁ = 1`) of `TwoVarDiscoSCM.isUnconfounded`. -/
theorem TwoVarDiscoSCM.isUnconfounded_binary {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E₁] [DiscreteMeasurableSpace E₁]
    [MeasurableSpace E₂] [DiscreteMeasurableSpace E₂] [MeasurableSpace α]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hU : IsProbDist D.unitDist) (hE₁ : IsProbDist D.trtNoiseDist)
    (hE₂ : IsProbDist D.outNoiseDist) :
    let Ω := U × (E₁ × E₂) × E₂
    let μ := (D.isProbDist_jointPMF hU hE₁ hE₂).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ @decide (D.f₁ ω.2.1.1 ω.1 = 1) (Classical.propDecidable _)
    IsUnconfounded T (fun ω ↦ D.f₂ 0 ω.2.2 ω.1) (fun ω ↦ D.f₂ 1 ω.2.2 ω.1)
      (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) measurable_fst.comap_le μ :=
  D.isUnconfounded hU hE₁ hE₂ 0 1

/-- Measure-theoretic propensity sufficiency for a `TwoVarDiscoSCM`: binary treatment `T` and the
counterfactual pair `(Y(t₀), Y(t₁))` are conditionally independent given
$\sigma(\mathrm{propensityScore}\, T\, m_U\, \mu)$, proved directly from `TwoVarDiscoSCM` via
`IsUnconfounded.comap_propensityScore`. -/
theorem TwoVarDiscoSCM.condIndepFun_counterfactual_pair_comap_propensityScore
    {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E₁] [DiscreteMeasurableSpace E₁]
    [MeasurableSpace E₂] [DiscreteMeasurableSpace E₂] [MeasurableSpace α]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hU : IsProbDist D.unitDist) (hE₁ : IsProbDist D.trtNoiseDist)
    (hE₂ : IsProbDist D.outNoiseDist) (t₀ t₁ : ℝ) :
    let Ω := U × (E₁ × E₂) × E₂
    let μ := (D.isProbDist_jointPMF hU hE₁ hE₂).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ @decide (D.f₁ ω.2.1.1 ω.1 = 1) (Classical.propDecidable _)
    CondIndepFun
      (MeasurableSpace.comap
        (propensityScore T (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ)
        inferInstance)
      ((measurable_propensityScore T
        (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ).comap_le.trans
        measurable_fst.comap_le)
      T (fun ω ↦ (D.f₂ t₀ ω.2.2 ω.1, D.f₂ t₁ ω.2.2 ω.1)) μ := by
  intro Ω μ T
  rw [condIndepFun_iff_condIndep, ← isUnconfounded_iff]
  exact (D.isUnconfounded hU hE₁ hE₂ t₀ t₁).comap_propensityScore measurable_fst.comap_le
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete

/-- Single-arm measure-theoretic conditional independence $Y(t) \perp\!\!\!\perp T \mid e(U)$
for a `TwoVarDiscoSCM` given $\sigma(e_\mu(T \mid m_U))$, derived with no external
unconfoundedness hypothesis. -/
theorem TwoVarDiscoSCM.condIndepFun_counterfactual_trt_comap_propensityScore
    {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E₁] [DiscreteMeasurableSpace E₁]
    [MeasurableSpace E₂] [DiscreteMeasurableSpace E₂] [MeasurableSpace α]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hU : IsProbDist D.unitDist) (hE₁ : IsProbDist D.trtNoiseDist)
    (hE₂ : IsProbDist D.outNoiseDist) (t : ℝ) :
    let Ω := U × (E₁ × E₂) × E₂
    let μ := (D.isProbDist_jointPMF hU hE₁ hE₂).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ @decide (D.f₁ ω.2.1.1 ω.1 = 1) (Classical.propDecidable _)
    CondIndepFun
      (MeasurableSpace.comap
        (propensityScore T (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ)
        inferInstance)
      ((measurable_propensityScore T
        (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ).comap_le.trans
        measurable_fst.comap_le)
      (fun ω ↦ D.f₂ t ω.2.2 ω.1) T μ := by
  intro Ω μ T
  have hJoint := D.condIndepFun_counterfactual_pair_comap_propensityScore hU hE₁ hE₂ t t
  rw [condIndepFun_iff_condIndep] at hJoint ⊢
  refine CondIndep.symm ?_
  refine condIndep_of_condIndep_of_le_right hJoint ?_
  change MeasurableSpace.comap (Prod.fst ∘ fun ω : Ω ↦ (D.f₂ t ω.2.2 ω.1, D.f₂ t ω.2.2 ω.1))
    inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

/-- Direct single-arm measure-theoretic conditional independence
$Y(t) \perp\!\!\!\perp T \mid \sigma(D.\mathrm{propensity}(U))$ for a `TwoVarDiscoSCM` with
conditioning $\sigma$-algebra generated by `fun ω ↦ D.propensity ω.1`. -/
theorem TwoVarDiscoSCM.condIndepFun_counterfactual_trt_comap_propensity
    {U E₁ E₂ : Type*} {α : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E₁] [DiscreteMeasurableSpace E₁]
    [MeasurableSpace E₂] [DiscreteMeasurableSpace E₂] [MeasurableSpace α]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ α)
    (hU : IsProbDist D.unitDist) (hE₁ : IsProbDist D.trtNoiseDist)
    (hE₂ : IsProbDist D.outNoiseDist) (t : ℝ) :
    let Ω := U × (E₁ × E₂) × E₂
    let μ := (D.isProbDist_jointPMF hU hE₁ hE₂).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ @decide (D.f₁ ω.2.1.1 ω.1 = 1) (Classical.propDecidable _)
    CondIndepFun (MeasurableSpace.comap (fun ω : Ω ↦ D.propensity ω.1) inferInstance)
      (Measurable.of_discrete (f := fun ω : Ω ↦ D.propensity ω.1)).comap_le
      (fun ω ↦ D.f₂ t ω.2.2 ω.1) T μ := by
  intro Ω μ T
  let πU₂ : Ω → U × E₂ := fun ω ↦ (ω.1, ω.2.2)
  let eU : Ω → ℝ := fun ω ↦ D.propensity ω.1
  let Yt : Ω → α := fun ω ↦ D.f₂ t ω.2.2 ω.1
  have hmEU :
      MeasurableSpace.comap eU inferInstance ≤
        MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance := by
    change MeasurableSpace.comap (D.propensity ∘ Prod.fst) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  have hmYU₂ :
      MeasurableSpace.comap Yt inferInstance ≤ MeasurableSpace.comap πU₂ inferInstance := by
    change MeasurableSpace.comap ((fun p : U × E₂ ↦ D.f₂ t p.2 p.1) ∘ πU₂) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  have hE_eq :
      μ[{ω | T ω = true}.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap eU inferInstance] =ᵐ[μ] eU := by
    have hmE :
        MeasurableSpace.comap eU inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
      hmEU.trans measurable_fst.comap_le
    have htower :
        μ[{ω | T ω = true}.indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap eU inferInstance] =ᵐ[μ]
          μ[μ[{ω | T ω = true}.indicator (fun _ ↦ (1 : ℝ)) |
              MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance] |
            MeasurableSpace.comap eU inferInstance] :=
      (condExp_condExp_of_le hmEU measurable_fst.comap_le).symm
    have hsm : StronglyMeasurable[MeasurableSpace.comap eU inferInstance] eU :=
      (measurable_id.comp (comap_measurable eU)).stronglyMeasurable
    have hfixed : μ[eU | MeasurableSpace.comap eU inferInstance] = eU :=
      condExp_of_stronglyMeasurable hmE hsm Integrable.of_finite
    refine htower.trans ((condExp_congr_ae ?_).trans (Filter.EventuallyEq.of_eq hfixed))
    simpa only [propensityScore_def] using D.propensityScore_ae_eq hU hE₁ hE₂
  rw [condIndepFun_iff_condIndep]
  exact twoVar_condIndep_of_condExp_eq_propensity D hU hE₁ hE₂ eU Yt hmEU hmYU₂ hE_eq

end MeasureTheoreticPropensity


/-! ### Inverse-Propensity-Weighted Counterfactual Expectation Identification -/

/-- Inverse-propensity-weighted counterfactual expectation identification on a `TwoVarDiscoSCM`:
$\mathbb{E}[Y(t^*)] = \mathbb{E}[Y \mathbf{1}_{T = t^*} / P(T = t^* \mid U)]$ whenever every
active unit ($P(U = u) \neq 0$) has positive propensity $P(T = t^* \mid U = u) > 0$. -/
theorem TwoVarDiscoSCM.exp_counterfactual_eq_ipw {U E₁ E₂ : Type*} {τ : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂] [DecidableEq τ]
    (D : TwoVarDiscoSCM U E₁ E₂ τ ℝ)
    (hE₁ : ∑ e₁ : E₁, D.trtNoiseDist e₁ = 1)
    (hE₂ : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1)
    (t_star : τ) (hpos : ∀ u : U, D.unitDist u ≠ 0 → 0 < D.trtProb u t_star) :
    discreteExp D.jointPMF (fun ω ↦ D.f₂ t_star ω.2.2 ω.1) =
      discreteExp D.jointPMF (fun ω ↦
        (if D.f₁ ω.2.1.1 ω.1 = t_star then D.f₂ (D.f₁ ω.2.1.1 ω.1) ω.2.1.2 ω.1 else 0) /
          D.trtProb ω.1 t_star) := by
  rw [discreteExp_def, discreteExp_def]
  simp only [TwoVarDiscoSCM.jointPMF_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : D.unitDist u = 0
  · simp [hu]
  · have htp : D.trtProb u t_star ≠ 0 := ne_of_gt (hpos u hu)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    have hL :
        (∑ e₁ : E₁, ∑ e₂ : E₂, ∑ e₂' : E₂,
          D.unitDist u * (D.trtNoiseDist e₁ * D.outNoiseDist e₂ * D.outNoiseDist e₂') *
            D.f₂ t_star e₂' u) =
          D.unitDist u *
            ((∑ e₁ : E₁, D.trtNoiseDist e₁) *
              ((∑ e₂ : E₂, D.outNoiseDist e₂) *
                (∑ e₂' : E₂, D.outNoiseDist e₂' * D.f₂ t_star e₂' u))) := by
      rw [sum_univ_mul_sum_univ3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂' _ ↦ by ring
    have hR :
        (∑ e₁ : E₁, ∑ e₂ : E₂, ∑ e₂' : E₂,
          D.unitDist u * (D.trtNoiseDist e₁ * D.outNoiseDist e₂ * D.outNoiseDist e₂') *
            ((if D.f₁ e₁ u = t_star then D.f₂ (D.f₁ e₁ u) e₂ u else 0) /
              D.trtProb u t_star)) =
          D.unitDist u *
            ((∑ e₁ : E₁,
                (if D.f₁ e₁ u = t_star then D.trtNoiseDist e₁ else 0) / D.trtProb u t_star) *
              ((∑ e₂ : E₂, D.outNoiseDist e₂ * D.f₂ t_star e₂ u) *
                (∑ e₂' : E₂, D.outNoiseDist e₂'))) := by
      rw [sum_univ_mul_sum_univ3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂' _ ↦ ?_
      by_cases ht : D.f₁ e₁ u = t_star
      · simp only [ht, ↓reduceIte]; ring
      · simp [ht]
    rw [hL, hR, ← Finset.sum_div, hE₁, hE₂, ← Finset.sum_filter, ← TwoVarDiscoSCM.trtProb_def,
      div_self htp]
    ring

/-- Direct specialization of `TwoVarDiscoSCM.exp_counterfactual_eq_ipw` under uniform positivity
`∀ u, 0 < D.trtProb u t_star`. -/
theorem TwoVarDiscoSCM.exp_counterfactual_eq_ipw_of_pos {U E₁ E₂ : Type*} {τ : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂] [DecidableEq τ]
    (D : TwoVarDiscoSCM U E₁ E₂ τ ℝ)
    (hE₁ : ∑ e₁ : E₁, D.trtNoiseDist e₁ = 1)
    (hE₂ : ∑ e₂ : E₂, D.outNoiseDist e₂ = 1)
    (t_star : τ) (hpos : ∀ u : U, 0 < D.trtProb u t_star) :
    discreteExp D.jointPMF (fun ω ↦ D.f₂ t_star ω.2.2 ω.1) =
      discreteExp D.jointPMF (fun ω ↦
        (if D.f₁ ω.2.1.1 ω.1 = t_star then D.f₂ (D.f₁ ω.2.1.1 ω.1) ω.2.1.2 ω.1 else 0) /
          D.trtProb ω.1 t_star) :=
  D.exp_counterfactual_eq_ipw hE₁ hE₂ t_star fun u _ ↦ hpos u

/-- Sample-space conditional-probability form of `TwoVarDiscoSCM.exp_counterfactual_eq_ipw`:
$\mathbb{E}[Y(t^*)] = \mathbb{E}[Y \mathbf{1}_{T = t^*} / P(T = t^* \mid U)]$ with denominator
expressed directly via `discreteCondProb` on `D.jointPMF`. -/
theorem TwoVarDiscoSCM.exp_counterfactual_eq_ipw_condProb {U E₁ E₂ : Type*} {τ : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂] [DecidableEq τ]
    (D : TwoVarDiscoSCM U E₁ E₂ τ ℝ)
    (hE₁ : IsProbDist D.trtNoiseDist) (hE₂ : IsProbDist D.outNoiseDist)
    (t_star : τ)
    (hpos : ∀ u : U, D.unitDist u ≠ 0 →
      0 < discreteCondProb D.jointPMF
        (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = t_star) (fun ω ↦ ω.1 = u)) :
    discreteExp D.jointPMF (fun ω ↦ D.f₂ t_star ω.2.2 ω.1) =
      discreteExp D.jointPMF (fun ω ↦
        (if D.f₁ ω.2.1.1 ω.1 = t_star then D.f₂ (D.f₁ ω.2.1.1 ω.1) ω.2.1.2 ω.1 else 0) /
          discreteCondProb D.jointPMF
            (fun ω' ↦ D.f₁ ω'.2.1.1 ω'.1 = t_star) (fun ω' ↦ ω'.1 = ω.1)) := by
  have hpos_trt : ∀ u : U, D.unitDist u ≠ 0 → 0 < D.trtProb u t_star := fun u hu ↦ by
    have h := hpos u hu
    rwa [D.condProb_trt_jointPMF_eq_trtProb hE₁.sum_eq_one hE₂.sum_eq_one hu t_star] at h
  rw [D.exp_counterfactual_eq_ipw hE₁.sum_eq_one hE₂.sum_eq_one t_star hpos_trt,
    discreteExp_def, discreteExp_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hu : D.unitDist ω.1 = 0
  · simp [TwoVarDiscoSCM.jointPMF_apply, hu]
  · rw [D.condProb_trt_jointPMF_eq_trtProb hE₁.sum_eq_one hE₂.sum_eq_one hu t_star]

/-- `IsProbDist` specialization of `TwoVarDiscoSCM.exp_counterfactual_eq_ipw`. -/
theorem TwoVarDiscoSCM.exp_counterfactual_eq_ipw_of_isProbDist {U E₁ E₂ : Type*} {τ : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂] [DecidableEq τ]
    (D : TwoVarDiscoSCM U E₁ E₂ τ ℝ)
    (hE₁ : IsProbDist D.trtNoiseDist) (hE₂ : IsProbDist D.outNoiseDist)
    (t_star : τ) (hpos : ∀ u : U, D.unitDist u ≠ 0 → 0 < D.trtProb u t_star) :
    discreteExp D.jointPMF (fun ω ↦ D.f₂ t_star ω.2.2 ω.1) =
      discreteExp D.jointPMF (fun ω ↦
        (if D.f₁ ω.2.1.1 ω.1 = t_star then D.f₂ (D.f₁ ω.2.1.1 ω.1) ω.2.1.2 ω.1 else 0) /
          D.trtProb ω.1 t_star) :=
  D.exp_counterfactual_eq_ipw hE₁.sum_eq_one hE₂.sum_eq_one t_star hpos

section MeasureTheoreticIPW

open MeasureTheory

/-- Measure-theoretic Horvitz--Thompson contrast identification of the average treatment effect
for a binary-treatment `TwoVarDiscoSCM` under unit-level overlap, derived directly via
`ProbabilityTheory.integral_horvitzThompsonContrast` and
`TwoVarDiscoSCM.isUnconfounded_binary`. -/
theorem TwoVarDiscoSCM.integral_horvitzThompsonContrast_eq_avgTreatmentEffect
    {U E₁ E₂ : Type*} [Fintype U] [Fintype E₁] [Fintype E₂]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E₁] [DiscreteMeasurableSpace E₁]
    [MeasurableSpace E₂] [DiscreteMeasurableSpace E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ ℝ)
    (hU : IsProbDist D.unitDist) (hE₁ : IsProbDist D.trtNoiseDist)
    (hE₂ : IsProbDist D.outNoiseDist)
    (hoverlap : ∀ u, D.unitDist u ≠ 0 → 0 < D.propensity u ∧ D.propensity u < 1) :
    let Ω := U × (E₁ × E₂) × E₂
    let μ := (D.isProbDist_jointPMF hU hE₁ hE₂).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ @decide (D.f₁ ω.2.1.1 ω.1 = 1) (Classical.propDecidable _)
    let Y : Bool → Ω → ℝ := fun b ω ↦ D.f₂ (if b then 1 else 0) ω.2.2 ω.1
    ∫ ω, horvitzThompsonContrast T (realizedOutcome T Y)
        (propensityScore T (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ) ω ∂μ =
        avgTreatmentEffect Y μ ∧
      avgTreatmentEffect Y μ =
        discreteExp D.jointPMF (fun ω ↦ D.f₂ 1 ω.2.2 ω.1 - D.f₂ 0 ω.2.2 ω.1) := by
  intro Ω μ T Y
  let S : Finset U := Finset.univ.filter fun u ↦ D.unitDist u ≠ 0
  obtain ⟨u₀, hu₀⟩ := hU.exists_pos
  have hS : S.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀.ne'⟩⟩
  let δ : ℝ := S.inf' hS fun u ↦ min (D.propensity u) (1 - D.propensity u)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS).mpr fun u hu ↦ by
    have hov := hoverlap u (Finset.mem_filter.mp hu).2
    exact lt_min hov.1 (sub_pos.mpr hov.2)
  have h_ae_D : ∀ᵐ ω ∂μ, δ ≤ D.propensity ω.1 ∧ D.propensity ω.1 ≤ 1 - δ := by
    refine (ae_iff_of_toPMF_toMeasure (D.isProbDist_jointPMF hU hE₁ hE₂)).mpr fun ω hω ↦ ?_
    have hu : D.unitDist ω.1 ≠ 0 := fun hu0 ↦ hω (by simp [TwoVarDiscoSCM.jointPMF_apply, hu0])
    have hmem : ω.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ ω.1, hu⟩
    have hle : δ ≤ min (D.propensity ω.1) (1 - D.propensity ω.1) := Finset.inf'_le _ hmem
    exact ⟨hle.trans (min_le_left _ _), le_sub_comm.mp (hle.trans (min_le_right _ _))⟩
  have h_ae_overlap :
      ∀ᵐ ω ∂μ,
        δ ≤ propensityScore T (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ ω ∧
        propensityScore T (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ ω ≤ 1 - δ := by
    filter_upwards [D.propensityScore_ae_eq hU hE₁ hE₂, h_ae_D] with ω hpe hD
    rwa [hpe]
  refine ⟨?_, ?_⟩
  · exact ProbabilityTheory.integral_horvitzThompsonContrast measurable_fst.comap_le
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
      Integrable.of_finite Integrable.of_finite
      (D.isUnconfounded_binary hU hE₁ hE₂) hδ_pos h_ae_overlap
  · rw [avgTreatmentEffect_def, integral_toPMF_toMeasure]
    rfl

/-- Measure-theoretic factual IPW identification bridge for a binary-treatment `TwoVarDiscoSCM`:
for each arm `b : Bool`, the factual IPW integral using `D.propensity` equals the counterfactual
outcome integral and `discreteExp`, and the factual `horvitzThompsonContrast` using
`propensityScore T (comap Prod.fst) μ` identifies `avgTreatmentEffect Y μ`. -/
theorem TwoVarDiscoSCM.integral_ipw_factual_eq_counterfactual
    {U E₁ E₂ : Type*} [Fintype U] [Fintype E₁] [Fintype E₂]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E₁] [DiscreteMeasurableSpace E₁]
    [MeasurableSpace E₂] [DiscreteMeasurableSpace E₂]
    (D : TwoVarDiscoSCM U E₁ E₂ ℝ ℝ)
    (hU : IsProbDist D.unitDist) (hE₁ : IsProbDist D.trtNoiseDist)
    (hE₂ : IsProbDist D.outNoiseDist)
    (hT : ∀ e₁ u, D.f₁ e₁ u = 0 ∨ D.f₁ e₁ u = 1)
    (hoverlap : ∀ u, D.unitDist u ≠ 0 → 0 < D.propensity u ∧ D.propensity u < 1) :
    let Ω := U × (E₁ × E₂) × E₂
    let μ := (D.isProbDist_jointPMF hU hE₁ hE₂).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ @decide (D.f₁ ω.2.1.1 ω.1 = 1) (Classical.propDecidable _)
    let Y : Bool → Ω → ℝ := fun b ω ↦ D.f₂ (if b then 1 else 0) ω.2.2 ω.1
    (∀ b : Bool,
      (∫ ω, (if T ω = b then D.f₂ (D.f₁ ω.2.1.1 ω.1) ω.2.1.2 ω.1 else 0) /
          (if b then D.propensity ω.1 else 1 - D.propensity ω.1) ∂μ =
        ∫ ω, D.f₂ (if b then 1 else 0) ω.2.2 ω.1 ∂μ) ∧
      (∫ ω, D.f₂ (if b then 1 else 0) ω.2.2 ω.1 ∂μ =
        discreteExp D.jointPMF (fun ω ↦ D.f₂ (if b then 1 else 0) ω.2.2 ω.1))) ∧
    ∫ ω, horvitzThompsonContrast T (fun ω ↦ D.f₂ (D.f₁ ω.2.1.1 ω.1) ω.2.1.2 ω.1)
      (propensityScore T (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ) ω ∂μ =
      avgTreatmentEffect Y μ := by
  intro Ω μ T Y
  have harm : ∀ b : Bool,
      (∫ ω, (if T ω = b then D.f₂ (D.f₁ ω.2.1.1 ω.1) ω.2.1.2 ω.1 else 0) /
          (if b then D.propensity ω.1 else 1 - D.propensity ω.1) ∂μ =
        ∫ ω, D.f₂ (if b then 1 else 0) ω.2.2 ω.1 ∂μ) ∧
      (∫ ω, D.f₂ (if b then 1 else 0) ω.2.2 ω.1 ∂μ =
        discreteExp D.jointPMF (fun ω ↦ D.f₂ (if b then 1 else 0) ω.2.2 ω.1)) := by
    intro b
    have hdisc : ∫ ω, D.f₂ (if b then 1 else 0) ω.2.2 ω.1 ∂μ =
        discreteExp D.jointPMF (fun ω ↦ D.f₂ (if b then 1 else 0) ω.2.2 ω.1) :=
      integral_toPMF_toMeasure (D.isProbDist_jointPMF hU hE₁ hE₂) _
    refine ⟨?_, hdisc⟩
    rw [integral_toPMF_toMeasure, hdisc]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpos0 : ∀ u : U, D.unitDist u ≠ 0 → 0 < D.trtProb u 0 := fun u hu ↦ by
        rw [trtProb_zero_of_binary D hE₁.sum_eq_one hT u, ← TwoVarDiscoSCM.propensity_apply]
        exact sub_pos.mpr (hoverlap u hu).2
      rw [D.exp_counterfactual_eq_ipw hE₁.sum_eq_one hE₂.sum_eq_one 0 hpos0,
        discreteExp_def, discreteExp_def]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hcond : (T ω = false) ↔ D.f₁ ω.2.1.1 ω.1 = 0 := by
        simp only [T, decide_eq_false_iff_not]
        rcases hT ω.2.1.1 ω.1 with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [trtProb_zero_of_binary D hE₁.sum_eq_one hT ω.1, ← TwoVarDiscoSCM.propensity_apply]
      by_cases hω : T ω = false
      · simp [hω, hcond.mp hω]
      · have hne : D.f₁ ω.2.1.1 ω.1 ≠ 0 := mt hcond.mpr hω
        simp [hω, hne]
    · simp only [↓reduceIte]
      have hpos1 : ∀ u : U, D.unitDist u ≠ 0 → 0 < D.trtProb u 1 := fun u hu ↦ by
        rw [← TwoVarDiscoSCM.propensity_apply]
        exact (hoverlap u hu).1
      rw [D.exp_counterfactual_eq_ipw hE₁.sum_eq_one hE₂.sum_eq_one 1 hpos1,
        discreteExp_def, discreteExp_def]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hcond : (T ω = true) ↔ D.f₁ ω.2.1.1 ω.1 = 1 := by simp [T]
      rw [← TwoVarDiscoSCM.propensity_apply]
      by_cases hω : T ω = true
      · simp [hω, hcond.mp hω]
      · have hne : D.f₁ ω.2.1.1 ω.1 ≠ 1 := mt hcond.mpr hω
        simp [hω, hne]
  refine ⟨harm, ?_⟩
  let Yobs : Ω → ℝ := fun ω ↦ D.f₂ (D.f₁ ω.2.1.1 ω.1) ω.2.1.2 ω.1
  have hcongr :
      horvitzThompsonContrast T Yobs
          (propensityScore T (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ) =ᵐ[μ]
        horvitzThompsonContrast T Yobs (fun ω ↦ D.propensity ω.1) := by
    filter_upwards [D.propensityScore_ae_eq hU hE₁ hE₂] with ω hω
    simp only [horvitzThompsonContrast_apply]
    rw [hω]
  rw [integral_congr_ae hcongr]
  have hsplit :
      (fun ω ↦ horvitzThompsonContrast T Yobs (fun ω' ↦ D.propensity ω'.1) ω) =
        fun ω ↦
          (if T ω = true then Yobs ω else 0) / D.propensity ω.1 -
          (if T ω = false then Yobs ω else 0) / (1 - D.propensity ω.1) := by
    ext ω
    simp only [horvitzThompsonContrast_apply]
    cases h : T ω <;> simp [h]
  rw [hsplit, integral_sub Integrable.of_finite Integrable.of_finite]
  have h1 := (harm true).1
  have h0 := (harm false).1
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
  rw [h1, h0, ← integral_sub Integrable.of_finite Integrable.of_finite, avgTreatmentEffect_def]
  rfl

end MeasureTheoreticIPW

/-- Unit-slice factorization of a joint counterfactual-factual event under `discoJointPMF` and
`IsIndepCounterfactualNoise`. -/
theorem discoJointPMF_prob_cf_factual_unit {U E : Type*} [Fintype U] [Fintype E]
    (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (q_cf : U → E → Prop) [∀ u, DecidablePred (q_cf u)]
    (q_f : U → E → Prop) [∀ u, DecidablePred (q_f u)] (u : U) :
    discreteProb (discoJointPMF P_U P_noise)
        (fun ω ↦ q_cf ω.1 ω.2.2 ∧ (q_f ω.1 ω.2.1 ∧ ω.1 = u)) =
      (P_U u * ∑ e ∈ Finset.univ.filter (q_f u), P_E e) *
        ∑ e_cf ∈ Finset.univ.filter (q_cf u), P_E e_cf := by
  classical
  rw [discreteProb_def, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    Fintype.sum_prod_type]
  have hrow : ∀ u' : U,
      (∑ p : E × E,
          if q_cf u' p.2 ∧ (q_f u' p.1 ∧ u' = u) then discoJointPMF P_U P_noise (u', p) else 0) =
        if u' = u then
          P_U u * ((∑ e : E, if q_f u e then P_E e else 0) *
            ∑ e_cf : E, if q_cf u e_cf then P_E e_cf else 0)
        else 0 := fun u' ↦ by
    by_cases hu' : u' = u
    · subst hu'
      simp only [and_true, ↓reduceIte, discoJointPMF_apply]
      rw [Fintype.sum_prod_type, sum_univ_mul_sum_univ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e_cf _ ↦ ?_
      simp only [isIndepCounterfactualNoise_iff.mp hIndep]
      by_cases hcf : q_cf u' e_cf
      · by_cases hf : q_f u' e
        · simp only [hcf, hf, and_self, ↓reduceIte]
        · simp [hcf, hf]
      · simp [hcf]
    · simp only [hu', and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun _ _ ↦ rfl
  simp_rw [hrow]; simp [mul_assoc]

/-- Unit-slice factorization of a factual event under `discoJointPMF` and
`IsIndepCounterfactualNoise`. -/
theorem discoJointPMF_prob_factual_unit {U E : Type*} [Fintype U] [Fintype E]
    (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : ∑ e : E, P_E e = 1) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (q : U → E → Prop) [∀ u, DecidablePred (q u)] (u : U) :
    discreteProb (discoJointPMF P_U P_noise) (fun ω ↦ q ω.1 ω.2.1 ∧ ω.1 = u) =
      P_U u * ∑ e ∈ Finset.univ.filter (q u), P_E e := by
  refine (discreteProb_congr _
    (A' := fun ω ↦ True ∧ (q ω.1 ω.2.1 ∧ ω.1 = u)) fun _ ↦ by tauto).trans ?_
  rw [discoJointPMF_prob_cf_factual_unit P_U hIndep (fun _ _ ↦ True) q u]
  simp [hPE]

/-- Marginal unit probability $P(U = u) = P_U(u)$ under `discoJointPMF` and
`IsIndepCounterfactualNoise`. -/
theorem discoJointPMF_prob_unit {U E : Type*} [Fintype U] [Fintype E]
    (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : ∑ e : E, P_E e = 1) (hIndep : IsIndepCounterfactualNoise P_E P_noise) (u : U) :
    discreteProb (discoJointPMF P_U P_noise) (fun ω ↦ ω.1 = u) = P_U u := by
  refine (discreteProb_congr _
    (A' := fun ω ↦ True ∧ ω.1 = u) fun _ ↦ by tauto).trans ?_
  rw [discoJointPMF_prob_factual_unit P_U hPE hIndep (fun _ _ ↦ True) u]
  simp [hPE]

/-- Inverse-propensity-weighted counterfactual expectation identification on a two-variable
`DiscoSCM.ofTwoVar f₁ f₂` under product exogenous noise `P_E₁ * P_E₂`:
$\mathbb{E}[Y^d(t^*)] = \mathbb{E}[Y \mathbf{1}_{T = t^*} / P(T = t^* \mid U)]$. -/
theorem exp_counterfactual_eq_ipw_ofTwoVar {U E₁ E₂ : Type*} {τ : Type}
    [Fintype U] [Fintype E₁] [Fintype E₂] [DecidableEq τ]
    (f₁ : E₁ → U → τ) (f₂ : τ → E₂ → U → ℝ)
    (P_U : U → ℝ) {P_E₁ : E₁ → ℝ} {P_E₂ : E₂ → ℝ}
    (hE₁ : IsProbDist P_E₁) (hE₂ : IsProbDist P_E₂)
    (t_star : τ)
    (hpos : ∀ u : U, P_U u ≠ 0 →
      0 < ∑ e₁ ∈ Finset.univ.filter (fun e₁ ↦ f₁ e₁ u = t_star), P_E₁ e₁) :
    let M := DiscoSCM.ofTwoVar f₁ f₂
    let P := discoProdPMF P_U (fun p : E₁ × E₂ ↦ P_E₁ p.1 * P_E₂ p.2)
    discreteExp P
        (fun ω ↦ M.counterfactualOutcome {.trt} (TwoVar.mkVal t_star 0) ω.1 ω.2.2 .out) =
      discreteExp P (fun ω ↦
        (if M.sol ω.1 ω.2.1 .trt = t_star then M.sol ω.1 ω.2.1 .out else 0) /
          discreteCondProb P
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t_star) (fun ω' ↦ ω'.1 = ω.1)) := by
  intro M P
  rw [discreteExp_def, discreteExp_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : P_U u = 0
  · simp [P, discoProdPMF_apply, hu]
  · set pT := ∑ e₁ ∈ Finset.univ.filter (fun e₁ ↦ f₁ e₁ u = t_star), P_E₁ e₁
    have htp : pT ≠ 0 := ne_of_gt (hpos u hu)
    let P_E : E₁ × E₂ → ℝ := fun p ↦ P_E₁ p.1 * P_E₂ p.2
    have hcf_one : ∑ p : E₁ × E₂, P_E p = 1 := by
      dsimp only [P_E]
      rw [Fintype.sum_prod_type, ← sum_univ_mul_sum_univ, hE₁.sum_eq_one, hE₂.sum_eq_one, mul_one]
    have hIndep : IsIndepCounterfactualNoise P_E (fun q ↦ P_E q.1 * P_E q.2) :=
      isIndepCounterfactualNoise_iff.mpr fun _ _ ↦ rfl
    have hcond :
        discreteCondProb P
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t_star) (fun ω' ↦ ω'.1 = u) = pT := by
      dsimp only [P]
      rw [discoProdPMF_eq_discoJointPMF, discreteCondProb_eq_div_discreteProb,
        discoJointPMF_prob_factual_unit P_U hcf_one hIndep
          (fun u' p ↦ M.sol u' p .trt = t_star) u,
        discoJointPMF_prob_unit P_U hcf_one hIndep u, mul_div_cancel_left₀ _ hu]
      dsimp only [pT]
      simp only [M, DiscoSCM.sol_ofTwoVar_trt, Finset.sum_filter, Fintype.sum_prod_type, P_E]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      by_cases ht : f₁ e₁ u = t_star
      · simp [ht, ← Finset.mul_sum, hE₂.sum_eq_one]
      · simp [ht]
    simp_rw [hcond]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [M, P, DiscoSCM.counterfactualOutcome_ofTwoVar_out,
      DiscoSCM.sol_ofTwoVar_trt, DiscoSCM.sol_ofTwoVar_out, discoProdPMF_apply]
    have hL :
        (∑ p : E₁ × E₂, ∑ p' : E₁ × E₂,
          P_U u * (P_E₁ p.1 * P_E₂ p.2 * (P_E₁ p'.1 * P_E₂ p'.2)) * f₂ t_star p'.2 u) =
          P_U u *
            ((∑ p : E₁ × E₂, P_E₁ p.1 * P_E₂ p.2) *
              ((∑ e₁' : E₁, P_E₁ e₁') * (∑ e₂' : E₂, P_E₂ e₂' * f₂ t_star e₂' u))) := by
      rw [sum_univ_mul_sum_univ3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂' _ ↦ by ring
    have hR :
        (∑ p : E₁ × E₂, ∑ p' : E₁ × E₂,
          P_U u * (P_E₁ p.1 * P_E₂ p.2 * (P_E₁ p'.1 * P_E₂ p'.2)) *
            ((if f₁ p.1 u = t_star then f₂ (f₁ p.1 u) p.2 u else 0) / pT)) =
          P_U u *
            (((∑ e₁ : E₁, (if f₁ e₁ u = t_star then P_E₁ e₁ else 0) / pT) *
              ((∑ e₂ : E₂, P_E₂ e₂ * f₂ t_star e₂ u) *
                (∑ p' : E₁ × E₂, P_E₁ p'.1 * P_E₂ p'.2)))) := by
      rw [Fintype.sum_prod_type, sum_univ_mul_sum_univ3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      by_cases ht : f₁ e₁ u = t_star
      · simp only [ht, ↓reduceIte]; ring
      · simp [ht]
    rw [hL, hR, ← Finset.sum_div, hcf_one, hE₁.sum_eq_one, ← Finset.sum_filter, div_self htp]
    ring

end

end Papers.arxiv_2401_15911

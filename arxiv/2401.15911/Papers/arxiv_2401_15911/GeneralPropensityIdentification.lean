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

public import Papers.arxiv_2401_15911.LayerValuations
public import Papers.arxiv_2401_15911.PropensityIdentification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# General `DiscoSCM` Propensity Score and IPW Identification (Theorems 5 and 6)

Generalizes Theorems 5 and 6 of Gong, Lu, and Zhang (`arXiv:2401.15911v1`) from `TwoVarDiscoSCM`
to arbitrary `M : DiscoSCM ι Val U E` under standard Lean axioms in `Papers.«arxiv-2401.15911»`:
`isProbDist_discoJointPMF`, discrete and measure-theoretic Theorem 5 propensity score conditional
independence, discrete/Markovian/`FeatureTrtOutVar`/measure-theoretic Theorem 6 IPW identification,
and the non-vacuous witness `exists_featureTrtOut_generalPropensity_witness`.
-/

namespace Papers.arxiv_2401_15911

open ProbabilityTheory
open scoped BigOperators

universe u

public section

/-- When `P_U`, `P_E` are probability distributions and `IsIndepCounterfactualNoise P_E P_noise`
holds, `discoJointPMF P_U P_noise` satisfies `IsProbDist`. -/
theorem isProbDist_discoJointPMF {U E : Type*} [Fintype U] [Fintype E]
    {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hU : IsProbDist P_U) (hPE : IsProbDist P_E)
    (hIndep : IsIndepCounterfactualNoise P_E P_noise) :
    IsProbDist (discoJointPMF P_U P_noise) := by
  rw [isProbDist_iff]
  refine ⟨fun ω ↦ ?_, ?_⟩
  · rw [discoJointPMF_apply, isIndepCounterfactualNoise_iff.mp hIndep]
    exact mul_nonneg (hU.nonneg ω.1) (mul_nonneg (hPE.nonneg ω.2.1) (hPE.nonneg ω.2.2))
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, discoJointPMF_apply, isIndepCounterfactualNoise_iff.mp hIndep]
    rw [← sum_univ_mul_sum_univ3, hU.sum_eq_one, hPE.sum_eq_one, mul_one, mul_one]

private theorem discoJointPMF_factor {U E : Type*} [Fintype U] [Fintype E]
    (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (pU : U → Prop) [DecidablePred pU] (pF : E → U → Prop) [∀ u, DecidablePred (pF · u)]
    (pCF : E → U → Prop) [∀ u, DecidablePred (pCF · u)] :
    discreteProb (discoJointPMF P_U P_noise)
        (fun ω ↦ pU ω.1 ∧ pF ω.2.1 ω.1 ∧ pCF ω.2.2 ω.1) =
      ∑ u ∈ Finset.univ.filter pU, P_U u * (∑ e ∈ Finset.univ.filter (pF · u), P_E e) *
        (∑ e_cf ∈ Finset.univ.filter (pCF · u), P_E e_cf) := by
  rw [discreteProb_eq_sum_fiber _ Prod.fst, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : pU u
  · simp only [hu, ↓reduceIte]
    exact (discreteProb_congr _ (A' := fun ω ↦ pCF ω.2.2 ω.1 ∧ (pF ω.2.1 ω.1 ∧ ω.1 = u))
      fun ω ↦ ⟨fun ⟨⟨_, hf, hcf⟩, hω⟩ ↦ ⟨hcf, hf, hω⟩,
        fun ⟨hcf, hf, hω⟩ ↦ ⟨⟨hω.symm ▸ hu, hf, hcf⟩, hω⟩⟩).trans
      (discoJointPMF_prob_cf_factual_unit P_U hIndep (fun u' e_cf ↦ pCF e_cf u')
        (fun u' e ↦ pF e u') u)
  · simp only [hu, ↓reduceIte]
    exact (discreteProb_congr _ (A' := fun _ ↦ False) fun ω ↦
      ⟨fun ⟨⟨hp, _, _⟩, hω⟩ ↦ hu (hω ▸ hp), False.elim⟩).trans (by rw [discreteProb_def]; simp)

private theorem unitPropensity_discoJointPMF_eq {ι : Type*} {Val : ι → Type*} {U E : Type*}
    [Fintype U] [Fintype E] (M : DiscoSCM ι Val U E) (P_U : U → ℝ)
    {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : ∑ e : E, P_E e = 1) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (t_idx : ι) (isOne : Val t_idx → Bool) {u : U} (hu : P_U u ≠ 0) :
    unitPropensity (discoJointPMF P_U P_noise) Prod.fst
        (fun ω ↦ if isOne (M.sol ω.1 ω.2.1 t_idx) then 1 else 0) u =
      ∑ e ∈ Finset.univ.filter (fun e ↦ isOne (M.sol u e t_idx) = true), P_E e := by
  classical
  rw [unitPropensity_apply, discreteCondProb_eq_div_discreteProb,
    discoJointPMF_prob_unit P_U hPE hIndep u,
    discreteProb_congr _ (A' := fun ω ↦ isOne (M.sol ω.1 ω.2.1 t_idx) = true ∧ ω.1 = u)
      (fun ω ↦ by cases isOne (M.sol ω.1 ω.2.1 t_idx) <;> simp),
    discoJointPMF_prob_factual_unit P_U hPE hIndep
      (fun u' e ↦ isOne (M.sol u' e t_idx) = true) u, mul_div_cancel_left₀ _ hu]

private theorem mul_unitPropensity_discoJointPMF_eq {ι : Type*} {Val : ι → Type*} {U E : Type*}
    [Fintype U] [Fintype E] (M : DiscoSCM ι Val U E) (P_U : U → ℝ)
    {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : ∑ e : E, P_E e = 1) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (t_idx : ι) (isOne : Val t_idx → Bool) (u : U) :
    P_U u * unitPropensity (discoJointPMF P_U P_noise) Prod.fst
        (fun ω ↦ if isOne (M.sol ω.1 ω.2.1 t_idx) then 1 else 0) u =
      P_U u * ∑ e ∈ Finset.univ.filter (fun e ↦ isOne (M.sol u e t_idx) = true), P_E e := by
  by_cases hu : P_U u = 0
  · simp [hu]
  · rw [unitPropensity_discoJointPMF_eq M P_U hPE hIndep t_idx isOne hu]

private theorem sum_filter_isOne_false {ι : Type*} {Val : ι → Type*} {U E : Type*} [Fintype E]
    (M : DiscoSCM ι Val U E) {P_E : E → ℝ} (hPE : ∑ e : E, P_E e = 1)
    (t_idx : ι) (isOne : Val t_idx → Bool) (u : U) :
    ∑ e ∈ Finset.univ.filter (fun e ↦ isOne (M.sol u e t_idx) = false), P_E e =
      1 - ∑ e ∈ Finset.univ.filter (fun e ↦ isOne (M.sol u e t_idx) = true), P_E e := by
  rw [eq_sub_iff_add_eq, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun e _ ↦ by cases isOne (M.sol u e t_idx) <;> simp).trans hPE

/-! ### General `DiscoSCM` Theorem 5 (Discrete Propensity Conditional Independence) -/

/-- Tower-law propensity identity for a general `DiscoSCM`: conditioned on $e(U) = p$ and
$Y(t) = y$ (with nonzero joint probability), $P(T_{\mathrm{ind}} = 1 \mid e(U) = p, Y(t) = y) = p$.
-/
theorem DiscoSCM.condProb_trt_one_given_unitPropensity_counterfactual_eq
    {ι : Type*} {Val : ι → Type*} {U E : Type*} [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : IsProbDist P_E) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (t_idx y_idx : ι) (isOne : Val t_idx → Bool) (t_cf : Val t_idx → ∀ i, Val i)
    (t : Val t_idx) (p : ℝ) (y : Val y_idx)
    (hden : discreteProb (discoJointPMF P_U P_noise) (fun ω ↦
      unitPropensity (discoJointPMF P_U P_noise) Prod.fst
        (fun ω' ↦ if isOne (M.sol ω'.1 ω'.2.1 t_idx) then 1 else 0) ω.1 = p ∧
      M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y) ≠ 0) :
    let P := discoJointPMF P_U P_noise
    let T_ind : U × (E × E) → ℝ := fun ω ↦ if isOne (M.sol ω.1 ω.2.1 t_idx) then 1 else 0
    let e : U → ℝ := unitPropensity P Prod.fst T_ind
    discreteCondProb P (fun ω ↦ T_ind ω = 1)
      (fun ω ↦ e ω.1 = p ∧ M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y) = p := by
  classical
  intro P T_ind e
  rw [discreteCondProb_eq_div_discreteProb]
  have hnum : discreteProb P (fun ω ↦ T_ind ω = 1 ∧
        (e ω.1 = p ∧ M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y)) =
      p * discreteProb P (fun ω ↦
        e ω.1 = p ∧ M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y) := by
    have hL := (discreteProb_congr P
      (A := fun ω ↦ T_ind ω = 1 ∧
        (e ω.1 = p ∧ M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y))
      (A' := fun ω ↦ e ω.1 = p ∧ isOne (M.sol ω.1 ω.2.1 t_idx) = true ∧
        M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y)
      fun ω ↦ by cases h : isOne (M.sol ω.1 ω.2.1 t_idx) <;> simp [T_ind, h]).trans
      (discoJointPMF_factor P_U hIndep (fun u ↦ e u = p)
        (fun ef u ↦ isOne (M.sol u ef t_idx) = true)
        (fun e_cf u ↦ M.counterfactualOutcome {t_idx} (t_cf t) u e_cf y_idx = y))
    have hR := (discreteProb_congr P
      (A := fun ω ↦ e ω.1 = p ∧ M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y)
      (A' := fun ω ↦ e ω.1 = p ∧ True ∧
        M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y) fun _ ↦ by tauto).trans
      (discoJointPMF_factor P_U hIndep (fun u ↦ e u = p) (fun _ _ ↦ True)
        (fun e_cf u ↦ M.counterfactualOutcome {t_idx} (t_cf t) u e_cf y_idx = y))
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.filter_true, hPE.sum_eq_one, mul_one,
      ← mul_unitPropensity_discoJointPMF_eq M P_U hPE.sum_eq_one hIndep t_idx isOne u]
    change P_U u * e u * _ = _; rw [(Finset.mem_filter.mp hu).2]; ring
  rw [hnum, mul_div_cancel_right₀ _ hden]

/-- Discrete propensity score conditional independence $Y(t) \perp\!\!\!\perp T \mid e(U)$ for a
general `DiscoSCM` with dichotomous treatment indicator `isOne` and `unitPropensity`. -/
theorem DiscoSCM.condIndep_counterfactual_trt_given_unitPropensity
    {ι : Type*} {Val : ι → Type*} {U E : Type*} [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : IsProbDist P_E) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (t_idx y_idx : ι) (isOne : Val t_idx → Bool) (t_cf : Val t_idx → ∀ i, Val i)
    (t : Val t_idx) (p : ℝ) (b : Bool) (y : Val y_idx) :
    let P := discoJointPMF P_U P_noise
    let T_ind : U × (E × E) → ℝ := fun ω ↦ if isOne (M.sol ω.1 ω.2.1 t_idx) then 1 else 0
    let e : U → ℝ := unitPropensity P Prod.fst T_ind
    discreteCondProb P (fun ω ↦ M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y ∧
        isOne (M.sol ω.1 ω.2.1 t_idx) = b) (fun ω ↦ e ω.1 = p) =
      discreteCondProb P (fun ω ↦ M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y)
          (fun ω ↦ e ω.1 = p) *
        discreteCondProb P (fun ω ↦ isOne (M.sol ω.1 ω.2.1 t_idx) = b) (fun ω ↦ e ω.1 = p) := by
  classical
  intro P T_ind e
  simp only [discreteCondProb_eq_div_discreteProb]
  set Z := discreteProb P (fun ω ↦ e ω.1 = p)
  by_cases hZ : Z = 0
  · simp [Z, hZ]
  · have hZ_sum : Z = ∑ u ∈ Finset.univ.filter (fun u ↦ e u = p), P_U u := by
      refine (discreteProb_congr P (A' := fun ω ↦ e ω.1 = p ∧ True ∧ True) fun _ ↦ by tauto).trans
        ?_
      rw [discoJointPMF_factor P_U hIndep (fun u ↦ e u = p) (fun _ _ ↦ True) (fun _ _ ↦ True)]
      simp [hPE.sum_eq_one]
    have hJoint := (discreteProb_congr P
      (A := fun ω ↦ (M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y ∧
        isOne (M.sol ω.1 ω.2.1 t_idx) = b) ∧ e ω.1 = p)
      (A' := fun ω ↦ e ω.1 = p ∧ isOne (M.sol ω.1 ω.2.1 t_idx) = b ∧
        M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y) fun _ ↦ by tauto).trans
      (discoJointPMF_factor P_U hIndep (fun u ↦ e u = p) (fun ef u ↦ isOne (M.sol u ef t_idx) = b)
        (fun e_cf u ↦ M.counterfactualOutcome {t_idx} (t_cf t) u e_cf y_idx = y))
    have hY := (discreteProb_congr P
      (A := fun ω ↦ M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y ∧ e ω.1 = p)
      (A' := fun ω ↦ e ω.1 = p ∧ True ∧
        M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx = y) fun _ ↦ by tauto).trans
      (discoJointPMF_factor P_U hIndep (fun u ↦ e u = p) (fun _ _ ↦ True)
        (fun e_cf u ↦ M.counterfactualOutcome {t_idx} (t_cf t) u e_cf y_idx = y))
    have hB := (discreteProb_congr P
      (A := fun ω ↦ isOne (M.sol ω.1 ω.2.1 t_idx) = b ∧ e ω.1 = p)
      (A' := fun ω ↦ e ω.1 = p ∧ isOne (M.sol ω.1 ω.2.1 t_idx) = b ∧ True)
      fun _ ↦ by tauto).trans
      (discoJointPMF_factor P_U hIndep (fun u ↦ e u = p)
        (fun ef u ↦ isOne (M.sol u ef t_idx) = b) (fun _ _ ↦ True))
    let c : ℝ := if b then p else 1 - p
    have hT_const : ∀ u, e u = p →
        P_U u * ∑ ef ∈ Finset.univ.filter (fun ef ↦ isOne (M.sol u ef t_idx) = b), P_E ef =
          P_U u * c := fun u hep ↦ by
      cases b
      · simp only [c, Bool.false_eq_true, ↓reduceIte]
        rw [sum_filter_isOne_false M hPE.sum_eq_one t_idx isOne u, mul_sub, mul_one,
          ← mul_unitPropensity_discoJointPMF_eq M P_U hPE.sum_eq_one hIndep t_idx isOne u]
        change P_U u - P_U u * e u = _; rw [hep]; ring
      · simp only [c, ↓reduceIte]
        rw [← mul_unitPropensity_discoJointPMF_eq M P_U hPE.sum_eq_one hIndep t_idx isOne u]
        change P_U u * e u = _; rw [hep]
    rw [hJoint, hY, hB]
    have hnum1 :
        (∑ u ∈ Finset.univ.filter (fun u ↦ e u = p),
          P_U u * (∑ ef ∈ Finset.univ.filter (fun ef ↦ isOne (M.sol u ef t_idx) = b), P_E ef) *
            ∑ e_cf ∈ Finset.univ.filter (fun e_cf ↦
              M.counterfactualOutcome {t_idx} (t_cf t) u e_cf y_idx = y), P_E e_cf) =
          c * ∑ u ∈ Finset.univ.filter (fun u ↦ e u = p),
            P_U u * (∑ e_f ∈ Finset.univ.filter (fun _ : E ↦ True), P_E e_f) *
              ∑ e_cf ∈ Finset.univ.filter (fun e_cf ↦
                M.counterfactualOutcome {t_idx} (t_cf t) u e_cf y_idx = y), P_E e_cf := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hT_const u (Finset.mem_filter.mp hu).2]; simp [hPE.sum_eq_one]; ring
    have hnum2 :
        (∑ u ∈ Finset.univ.filter (fun u ↦ e u = p),
          P_U u * (∑ ef ∈ Finset.univ.filter (fun ef ↦ isOne (M.sol u ef t_idx) = b), P_E ef) *
            ∑ e_f ∈ Finset.univ.filter (fun _ : E ↦ True), P_E e_f) = c * Z := by
      rw [hZ_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.filter_true, hPE.sum_eq_one, mul_one, hT_const u (Finset.mem_filter.mp hu).2]; ring
    rw [hnum1, hnum2, mul_div_cancel_right₀ _ hZ]; ring

/-! ### Measure-Theoretic Propensity Bridge for General `DiscoSCM` -/

section MeasureTheoreticGeneralPropensity

open MeasureTheory

private theorem integral_toPMF_toMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : Ω → ℝ} (hP : IsProbDist P) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(hP.toPMF.toMeasure) = discreteExp P f := by
  rw [integral_fintype Integrable.of_finite, discreteExp_def]
  exact Finset.sum_congr rfl fun ω _ ↦ by
    rw [smul_eq_mul, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω),
      hP.toReal_toPMF_apply]

private theorem setIntegral_toPMF_toMeasure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : Ω → ℝ} (hP : IsProbDist P) (s : Set Ω)
    [DecidablePred (· ∈ s)] (f : Ω → ℝ) :
    ∫ ω in s, f ω ∂(hP.toPMF.toMeasure) = ∑ ω ∈ Finset.univ.filter (· ∈ s), P ω * f ω := by
  rw [← integral_indicator s.toFinite.measurableSet, integral_toPMF_toMeasure hP,
    discreteExp_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω ∈ s <;> simp [hω]

/-- The measure-theoretic propensity score $\mathbb{E}_\mu[\mathbf{1}_{\{T = 1\}} \mid \sigma(U)]$
agrees $\mu$-a.e. with `unitPropensity` on the joint measure $\mu$ of a general `DiscoSCM`. -/
theorem DiscoSCM.propensityScore_ae_eq {ι : Type*} {Val : ι → Type*} {U E : Type*}
    [Fintype U] [Fintype E] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (M : DiscoSCM ι Val U E) {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hU : IsProbDist P_U) (hPE : IsProbDist P_E)
    (hIndep : IsIndepCounterfactualNoise P_E P_noise) (t_idx : ι) (isOne : Val t_idx → Bool) :
    let Ω := U × (E × E)
    let μ := (isProbDist_discoJointPMF hU hPE hIndep).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ isOne (M.sol ω.1 ω.2.1 t_idx)
    let T_ind : Ω → ℝ := fun ω ↦ if T ω then 1 else 0
    let e : U → ℝ := unitPropensity (discoJointPMF P_U P_noise) Prod.fst T_ind
    propensityScore T (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ =ᵐ[μ]
      fun ω ↦ e ω.1 := by
  classical
  intro Ω μ T T_ind e
  rw [propensityScore_def]
  have hgm : AEStronglyMeasurable[MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance]
      (fun ω : Ω ↦ e ω.1) μ :=
    ((Measurable.of_discrete : Measurable e).comp
      (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable
  refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
    (measurable_fst : Measurable (Prod.fst : Ω → U))
    Integrable.of_finite Integrable.of_finite hgm fun u ↦ ?_).symm
  rw [setIntegral_toPMF_toMeasure, setIntegral_toPMF_toMeasure]
  have hL : ∑ ω ∈ Finset.univ.filter (· ∈ (Prod.fst : Ω → U) ⁻¹' {u}),
      discoJointPMF P_U P_noise ω * e ω.1 = P_U u * e u := by
    rw [show ∑ ω ∈ Finset.univ.filter (· ∈ (Prod.fst : Ω → U) ⁻¹' {u}),
        discoJointPMF P_U P_noise ω * e ω.1 =
        discreteProb (discoJointPMF P_U P_noise) (fun ω ↦ ω.1 = u) * e u from by
      rw [discreteProb_def, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : ω.1 = u <;> simp [hω],
      discoJointPMF_prob_unit P_U hPE.sum_eq_one hIndep u]
  have hR : ∑ ω ∈ Finset.univ.filter (· ∈ (Prod.fst : Ω → U) ⁻¹' {u}),
      discoJointPMF P_U P_noise ω * {ω' | T ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω =
      P_U u * e u := by
    rw [show ∑ ω ∈ Finset.univ.filter (· ∈ (Prod.fst : Ω → U) ⁻¹' {u}),
        discoJointPMF P_U P_noise ω * {ω' | T ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω =
        discreteProb (discoJointPMF P_U P_noise)
          (fun ω ↦ isOne (M.sol ω.1 ω.2.1 t_idx) = true ∧ ω.1 = u) from by
      rw [discreteProb_def, Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        by_cases hω : ω.1 = u
        · by_cases ht : isOne (M.sol u ω.2.1 t_idx) = true <;> simp [T, hω, ht]
        · simp [hω],
      discoJointPMF_prob_factual_unit P_U hPE.sum_eq_one hIndep
        (fun u' ef ↦ isOne (M.sol u' ef t_idx) = true) u,
      ← mul_unitPropensity_discoJointPMF_eq M P_U hPE.sum_eq_one hIndep t_idx isOne u]
  exact hL.trans hR.symm

private theorem disco_condExp_indicator_true_comap_u_e2 {ι : Type*} {Val : ι → Type*}
    {U E : Type*} [Fintype U] [Fintype E]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (M : DiscoSCM ι Val U E) {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hU : IsProbDist P_U) (hPE : IsProbDist P_E)
    (hIndep : IsIndepCounterfactualNoise P_E P_noise) (t_idx : ι) (isOne : Val t_idx → Bool) :
    let Ω := U × (E × E)
    let μ := (isProbDist_discoJointPMF hU hPE hIndep).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ isOne (M.sol ω.1 ω.2.1 t_idx)
    let e : U → ℝ := unitPropensity (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ if T ω then 1 else 0)
    let πU₂ : Ω → U × E := fun ω ↦ (ω.1, ω.2.2)
    μ[{ω | T ω = true}.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap πU₂ inferInstance] =ᵐ[μ]
      fun ω ↦ e ω.1 := by
  classical
  intro Ω μ T e πU₂
  have hgm : AEStronglyMeasurable[MeasurableSpace.comap πU₂ inferInstance] (fun ω : Ω ↦ e ω.1) μ :=
    ((Measurable.of_discrete : Measurable (fun p : U × E ↦ e p.1)).comp
      (comap_measurable πU₂)).stronglyMeasurable.aestronglyMeasurable
  refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
    (Measurable.of_discrete : Measurable πU₂)
    Integrable.of_finite Integrable.of_finite hgm fun p ↦ ?_).symm
  rw [setIntegral_toPMF_toMeasure, setIntegral_toPMF_toMeasure]
  have hL : ∑ ω ∈ Finset.univ.filter (· ∈ πU₂ ⁻¹' {p}), discoJointPMF P_U P_noise ω * e ω.1 =
      P_U p.1 * P_E p.2 * e p.1 := by
    rw [show ∑ ω ∈ Finset.univ.filter (· ∈ πU₂ ⁻¹' {p}), discoJointPMF P_U P_noise ω * e ω.1 =
        discreteProb (discoJointPMF P_U P_noise) (fun ω ↦ ω.1 = p.1 ∧ True ∧ ω.2.2 = p.2) *
          e p.1 from by
      rw [discreteProb_def, Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : πU₂ ω = p
      · have h1 : ω.1 = p.1 := congrArg Prod.fst hω
        have h2 : ω.2.2 = p.2 := congrArg Prod.snd hω
        simp [hω, h1, h2]
      · have hne : ¬(ω.1 = p.1 ∧ ω.2.2 = p.2) := fun ⟨h1, h2⟩ ↦ hω (Prod.ext h1 h2)
        simp [hω, hne],
      discoJointPMF_factor P_U hIndep (· = p.1) (fun _ _ ↦ True) (fun e_cf _ ↦ e_cf = p.2)]
    simp [Finset.sum_filter, hPE.sum_eq_one]
  have hR : ∑ ω ∈ Finset.univ.filter (· ∈ πU₂ ⁻¹' {p}),
      discoJointPMF P_U P_noise ω * {ω' | T ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω =
      P_U p.1 * P_E p.2 * e p.1 := by
    rw [show ∑ ω ∈ Finset.univ.filter (· ∈ πU₂ ⁻¹' {p}),
        discoJointPMF P_U P_noise ω * {ω' | T ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω =
        discreteProb (discoJointPMF P_U P_noise)
          (fun ω ↦ ω.1 = p.1 ∧ isOne (M.sol ω.1 ω.2.1 t_idx) = true ∧ ω.2.2 = p.2) from by
      rw [discreteProb_def, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : πU₂ ω = p
      · have h1 : ω.1 = p.1 := congrArg Prod.fst hω
        have h2 : ω.2.2 = p.2 := congrArg Prod.snd hω
        by_cases ht : isOne (M.sol p.1 ω.2.1 t_idx) = true <;>
          simp [T, hω, h1, h2, ht]
      · have hne : ¬(ω.1 = p.1 ∧ isOne (M.sol ω.1 ω.2.1 t_idx) = true ∧ ω.2.2 = p.2) :=
          fun ⟨h1, _, h2⟩ ↦ hω (Prod.ext h1 h2)
        simp [hω, hne],
      discoJointPMF_factor P_U hIndep (· = p.1)
        (fun ef u' ↦ isOne (M.sol u' ef t_idx) = true) (fun e_cf _ ↦ e_cf = p.2)]
    simp only [Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_filter,
      ← mul_unitPropensity_discoJointPMF_eq M P_U hPE.sum_eq_one hIndep t_idx isOne p.1]
    change P_U p.1 * e p.1 * P_E p.2 = _; ring
  exact hL.trans hR.symm

private theorem disco_condIndep_of_condExp_eq_unitPropensity
    {ι : Type*} {Val : ι → Type*} {U E β γ : Type*} [Fintype U] [Fintype E]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace β] [MeasurableSpace γ]
    (M : DiscoSCM ι Val U E) {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hU : IsProbDist P_U) (hPE : IsProbDist P_E)
    (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (t_idx : ι) (isOne : Val t_idx → Bool) (G : U × (E × E) → β) (N : U × (E × E) → γ)
    (hmGU : MeasurableSpace.comap G inferInstance ≤
      MeasurableSpace.comap (Prod.fst : U × (E × E) → U) inferInstance)
    (hmNU₂ : MeasurableSpace.comap N inferInstance ≤
      MeasurableSpace.comap (fun ω : U × (E × E) ↦ (ω.1, ω.2.2)) inferInstance)
    (hG_eq :
      (isProbDist_discoJointPMF hU hPE hIndep).toPMF.toMeasure[
          {ω : U × (E × E) | isOne (M.sol ω.1 ω.2.1 t_idx) = true}.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap G inferInstance] =ᵐ[
          (isProbDist_discoJointPMF hU hPE hIndep).toPMF.toMeasure]
        fun ω ↦ unitPropensity (discoJointPMF P_U P_noise) Prod.fst
          (fun ω' ↦ if isOne (M.sol ω'.1 ω'.2.1 t_idx) then 1 else 0) ω.1) :
    let Ω := U × (E × E)
    let μ := (isProbDist_discoJointPMF hU hPE hIndep).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ isOne (M.sol ω.1 ω.2.1 t_idx)
    CondIndep (MeasurableSpace.comap G inferInstance)
      (MeasurableSpace.comap N inferInstance) (MeasurableSpace.comap T inferInstance)
      (hmGU.trans measurable_fst.comap_le) μ := by
  intro Ω μ T
  let πU₂ : Ω → U × E := fun ω ↦ (ω.1, ω.2.2)
  have hmU₂ : MeasurableSpace.comap πU₂ inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    Measurable.of_discrete.comap_le
  have hmUU₂ : MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance ≤
      MeasurableSpace.comap πU₂ inferInstance := by
    change MeasurableSpace.comap (Prod.fst ∘ πU₂) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hmG : MeasurableSpace.comap G inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hmGU.trans measurable_fst.comap_le
  have hmN := hmNU₂.trans hmU₂
  have htrue : μ[{ω | T ω = true}.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap N inferInstance ⊔ MeasurableSpace.comap G inferInstance] =ᵐ[μ]
      μ[{ω | T ω = true}.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap G inferInstance] :=
    TauCeti.MeasureTheory.condExp_ae_eq_of_le_of_le le_sup_right
      (sup_le hmNU₂ (hmGU.trans hmUU₂)) hmU₂
      ((disco_condExp_indicator_true_comap_u_e2 M hU hPE hIndep t_idx isOne).trans hG_eq.symm)
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hmN hmG
    (Measurable.of_discrete (f := T)).comap_le fun H ⟨s, _, hs⟩ ↦ ?_
  subst hs
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have huniv : T ⁻¹' s = Set.univ := by
      ext ω; cases h : T ω <;> simp only [Set.mem_preimage, Set.mem_univ, h, ht, hf]
    rw [huniv]
    simpa only [Set.indicator_univ, condExp_const (sup_le hmN hmG) (1 : ℝ),
      condExp_const hmG (1 : ℝ)] using Filter.EventuallyEq.rfl
  · rwa [show T ⁻¹' s = {ω | T ω = true} from by
      ext ω; cases h : T ω <;>
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, h, ht, hf, Bool.false_eq_true]]
  · rw [show T ⁻¹' s = {ω | T ω = false} from by
      ext ω; cases h : T ω <;>
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, h, ht, hf, Bool.true_eq_false]]
    refine (condExp_indicator_false_ae_eq_one_sub_propensityScore (sup_le hmN hmG)
      Measurable.of_discrete).trans (Filter.EventuallyEq.trans ?_
      (condExp_indicator_false_ae_eq_one_sub_propensityScore hmG Measurable.of_discrete).symm)
    rw [propensityScore_def, propensityScore_def]
    exact Filter.EventuallyEq.sub Filter.EventuallyEq.rfl htrue
  · rw [show T ⁻¹' s = ∅ from by
      ext ω; cases h : T ω <;> simp only [Set.mem_preimage, Set.mem_empty_iff_false, h, ht, hf]]
    simp

/-- Conditional unconfoundedness given `σ(U)` derived for an arbitrary `DiscoSCM` under
`IsIndepCounterfactualNoise` with no external unconfoundedness hypothesis. -/
theorem DiscoSCM.isUnconfounded {ι : Type*} {Val : ι → Type*} {U E : Type*}
    [Fintype U] [Fintype E] [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (M : DiscoSCM ι Val U E) {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hU : IsProbDist P_U) (hPE : IsProbDist P_E)
    (hIndep : IsIndepCounterfactualNoise P_E P_noise) (t_idx y_idx : ι)
      [MeasurableSpace (Val y_idx)]
    (isOne : Val t_idx → Bool) (t_cf : Val t_idx → ∀ i, Val i) (t₀ t₁ : Val t_idx) :
    let Ω := U × (E × E)
    let μ := (isProbDist_discoJointPMF hU hPE hIndep).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ isOne (M.sol ω.1 ω.2.1 t_idx)
    IsUnconfounded T (fun ω ↦ M.counterfactualOutcome {t_idx} (t_cf t₀) ω.1 ω.2.2 y_idx)
      (fun ω ↦ M.counterfactualOutcome {t_idx} (t_cf t₁) ω.1 ω.2.2 y_idx)
      (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) measurable_fst.comap_le μ := by
  intro Ω μ T
  let πU₂ : Ω → U × E := fun ω ↦ (ω.1, ω.2.2)
  let Ypair : Ω → Val y_idx × Val y_idx := fun ω ↦
    (M.counterfactualOutcome {t_idx} (t_cf t₀) ω.1 ω.2.2 y_idx,
     M.counterfactualOutcome {t_idx} (t_cf t₁) ω.1 ω.2.2 y_idx)
  have hmYU₂ : MeasurableSpace.comap Ypair inferInstance ≤
      MeasurableSpace.comap πU₂ inferInstance := by
    change MeasurableSpace.comap ((fun p : U × E ↦
      (M.counterfactualOutcome {t_idx} (t_cf t₀) p.1 p.2 y_idx,
       M.counterfactualOutcome {t_idx} (t_cf t₁) p.1 p.2 y_idx)) ∘ πU₂) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  have hU_eq := M.propensityScore_ae_eq hU hPE hIndep t_idx isOne
  dsimp only at hU_eq
  rw [propensityScore_def] at hU_eq; rw [isUnconfounded_iff]
  exact (disco_condIndep_of_condExp_eq_unitPropensity M hU hPE hIndep t_idx isOne Prod.fst Ypair
    le_rfl hmYU₂ hU_eq).symm

/-- Propensity sufficiency for a general `DiscoSCM`: binary treatment `T` and `(Y(t₀), Y(t₁))`
are conditionally independent given $\sigma(e_\mu(T \mid m_U))$. -/
theorem DiscoSCM.condIndepFun_counterfactual_pair_comap_propensityScore
    {ι : Type*} {Val : ι → Type*} {U E : Type*} [Fintype U] [Fintype E]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (M : DiscoSCM ι Val U E) {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hU : IsProbDist P_U) (hPE : IsProbDist P_E)
    (hIndep : IsIndepCounterfactualNoise P_E P_noise) (t_idx y_idx : ι)
      [MeasurableSpace (Val y_idx)]
    (isOne : Val t_idx → Bool) (t_cf : Val t_idx → ∀ i, Val i) (t₀ t₁ : Val t_idx) :
    let Ω := U × (E × E)
    let μ := (isProbDist_discoJointPMF hU hPE hIndep).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ isOne (M.sol ω.1 ω.2.1 t_idx)
    CondIndepFun (MeasurableSpace.comap
        (propensityScore T (MeasurableSpace.comap (Prod.fst : Ω →
          U) inferInstance) μ) inferInstance)
      ((measurable_propensityScore T
        (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ).comap_le.trans
        measurable_fst.comap_le)
      T (fun ω ↦ (M.counterfactualOutcome {t_idx} (t_cf t₀) ω.1 ω.2.2 y_idx,
        M.counterfactualOutcome {t_idx} (t_cf t₁) ω.1 ω.2.2 y_idx)) μ := by
  intro Ω μ T; rw [condIndepFun_iff_condIndep, ← isUnconfounded_iff]
  exact (M.isUnconfounded hU hPE hIndep t_idx y_idx isOne t_cf t₀ t₁).comap_propensityScore
    measurable_fst.comap_le Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete

/-- Single-arm conditional independence $Y(t) \perp\!\!\!\perp T \mid \sigma(e_\mu(T \mid m_U))$
for a general `DiscoSCM`. -/
theorem DiscoSCM.condIndepFun_counterfactual_trt_comap_propensityScore
    {ι : Type*} {Val : ι → Type*} {U E : Type*} [Fintype U] [Fintype E]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (M : DiscoSCM ι Val U E) {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hU : IsProbDist P_U) (hPE : IsProbDist P_E)
    (hIndep : IsIndepCounterfactualNoise P_E P_noise) (t_idx y_idx : ι)
      [MeasurableSpace (Val y_idx)]
    (isOne : Val t_idx → Bool) (t_cf : Val t_idx → ∀ i, Val i) (t : Val t_idx) :
    let Ω := U × (E × E)
    let μ := (isProbDist_discoJointPMF hU hPE hIndep).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ isOne (M.sol ω.1 ω.2.1 t_idx)
    CondIndepFun (MeasurableSpace.comap
        (propensityScore T (MeasurableSpace.comap (Prod.fst : Ω →
          U) inferInstance) μ) inferInstance)
      ((measurable_propensityScore T
        (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ).comap_le.trans
        measurable_fst.comap_le)
      (fun ω ↦ M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx) T μ := by
  intro Ω μ T
  have hJoint := M.condIndepFun_counterfactual_pair_comap_propensityScore hU hPE hIndep t_idx y_idx
    isOne t_cf t t
  rw [condIndepFun_iff_condIndep] at hJoint ⊢
  refine CondIndep.symm (condIndep_of_condIndep_of_le_right hJoint ?_)
  change MeasurableSpace.comap
    (Prod.fst ∘ fun ω : Ω ↦ (M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx,
      M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx)) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le

/-- Direct single-arm conditional independence $Y(t) \perp\!\!\!\perp T \mid
\sigma(\mathrm{unitPropensity}(U))$ for a general `DiscoSCM`. -/
theorem DiscoSCM.condIndepFun_counterfactual_trt_comap_unitPropensity
    {ι : Type*} {Val : ι → Type*} {U E : Type*} [Fintype U] [Fintype E]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (M : DiscoSCM ι Val U E) {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hU : IsProbDist P_U) (hPE : IsProbDist P_E)
    (hIndep : IsIndepCounterfactualNoise P_E P_noise) (t_idx y_idx : ι)
      [MeasurableSpace (Val y_idx)]
    (isOne : Val t_idx → Bool) (t_cf : Val t_idx → ∀ i, Val i) (t : Val t_idx) :
    let Ω := U × (E × E)
    let μ := (isProbDist_discoJointPMF hU hPE hIndep).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ isOne (M.sol ω.1 ω.2.1 t_idx)
    let e : U → ℝ := unitPropensity (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ if T ω then 1 else 0)
    CondIndepFun (MeasurableSpace.comap (fun ω : Ω ↦ e ω.1) inferInstance)
      (Measurable.of_discrete (f := fun ω : Ω ↦ e ω.1)).comap_le
      (fun ω ↦ M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx) T μ := by
  intro Ω μ T e
  let πU₂ : Ω → U × E := fun ω ↦ (ω.1, ω.2.2)
  let eU : Ω → ℝ := fun ω ↦ e ω.1
  let Yt : Ω → Val y_idx := fun ω ↦ M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx
  have hmEU : MeasurableSpace.comap eU inferInstance ≤
      MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance := by
    change MeasurableSpace.comap (e ∘ Prod.fst) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  have hmYU₂ : MeasurableSpace.comap Yt inferInstance ≤
      MeasurableSpace.comap πU₂ inferInstance := by
    change MeasurableSpace.comap ((fun p : U × E ↦
      M.counterfactualOutcome {t_idx} (t_cf t) p.1 p.2 y_idx) ∘ πU₂) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le
  have hE_eq : μ[{ω | T ω = true}.indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap eU inferInstance] =ᵐ[μ] eU := by
    have htower := (condExp_condExp_of_le (μ := μ) hmEU measurable_fst.comap_le
      (f := {ω | T ω = true}.indicator (fun _ ↦ (1 : ℝ)))).symm
    have hsm : StronglyMeasurable[MeasurableSpace.comap eU inferInstance] eU :=
      (measurable_id.comp (comap_measurable eU)).stronglyMeasurable
    have hfixed : μ[eU | MeasurableSpace.comap eU inferInstance] = eU :=
      condExp_of_stronglyMeasurable (hmEU.trans measurable_fst.comap_le) hsm Integrable.of_finite
    refine htower.trans ((condExp_congr_ae ?_).trans (Filter.EventuallyEq.of_eq hfixed))
    simpa only [propensityScore_def] using M.propensityScore_ae_eq hU hPE hIndep t_idx isOne
  rw [condIndepFun_iff_condIndep]
  exact disco_condIndep_of_condExp_eq_unitPropensity M hU hPE hIndep t_idx isOne eU Yt
    hmEU hmYU₂ hE_eq

end MeasureTheoreticGeneralPropensity

/-! ### General `DiscoSCM` Theorem 6 (Discrete IPW, Markovian, FeatureTrtOut, Factual Bridge) -/

/-- Inverse-propensity-weighted counterfactual expectation identification for a general `DiscoSCM`:
$\mathbb{E}[Y(t^*)] = \mathbb{E}[Y \mathbf{1}_{T = t^*} / P(T = t^* \mid U)]$. -/
theorem DiscoSCM.exp_counterfactual_eq_ipw
    {ι : Type*} {Val : ι → Type*} {U E : Type*} [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : ∑ e : E, P_E e = 1) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (t_idx y_idx : ι) [DecidableEq (Val t_idx)] (toReal : Val y_idx → ℝ)
    (t_cf : Val t_idx → ∀ i, Val i)
    (hDC : IsDistConsistent (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 t_idx) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx)
      (fun t₀ ω ↦ M.counterfactualOutcome {t_idx} (t_cf t₀) ω.1 ω.2.2 y_idx))
    (t_star : Val t_idx) (hpos : ∀ u : U, P_U u ≠ 0 → 0 < discreteCondProb
      (discoJointPMF P_U P_noise) (fun ω ↦ M.sol ω.1 ω.2.1 t_idx = t_star) (fun ω ↦ ω.1 = u)) :
    let P := discoJointPMF P_U P_noise
    discreteExp P
        (fun ω ↦ toReal (M.counterfactualOutcome {t_idx} (t_cf t_star) ω.1 ω.2.2 y_idx)) =
      discreteExp P (fun ω ↦
        (if M.sol ω.1 ω.2.1 t_idx = t_star then toReal (M.sol ω.1 ω.2.1 y_idx) else 0) /
          discreteCondProb P
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 t_idx = t_star) (fun ω' ↦ ω'.1 = ω.1)) := by
  classical
  intro P
  rw [discreteExp_def, discreteExp_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : P_U u = 0
  · simp [P, discoJointPMF_apply, hu]
  · set pT := ∑ e ∈ Finset.univ.filter (fun e ↦ M.sol u e t_idx = t_star), P_E e
    have hcond : discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 t_idx = t_star)
        (fun ω' ↦ ω'.1 = u) = pT := by
      rw [discreteCondProb_eq_div_discreteProb, discoJointPMF_prob_unit P_U hPE hIndep u,
        discoJointPMF_prob_factual_unit P_U hPE hIndep (fun u' e ↦ M.sol u' e t_idx = t_star) u,
        mul_div_cancel_left₀ _ hu]
    have htp : pT ≠ 0 := by have hp := hpos u hu; rw [hcond] at hp; exact ne_of_gt hp
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hL : (∑ e : E, ∑ e_cf : E, P (u, (e, e_cf)) *
          toReal (M.counterfactualOutcome {t_idx} (t_cf t_star) u e_cf y_idx)) =
        P_U u * ((∑ e : E, P_E e) * ∑ e_cf : E,
          P_E e_cf * toReal (M.counterfactualOutcome {t_idx} (t_cf t_star) u e_cf y_idx)) := by
      rw [sum_univ_mul_sum_univ, Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e_cf _ ↦ ?_
      simp only [P, discoJointPMF_apply, isIndepCounterfactualNoise_iff.mp hIndep]; ring
    have hR : (∑ e : E, ∑ e_cf : E, P (u, (e, e_cf)) *
          ((if M.sol u e t_idx = t_star then toReal (M.sol u e y_idx) else 0) /
            discreteCondProb P
              (fun ω' ↦ M.sol ω'.1 ω'.2.1 t_idx = t_star) (fun ω' ↦ ω'.1 = u))) =
        P_U u * (((∑ e : E, if M.sol u e t_idx = t_star then
          P_E e * toReal (M.sol u e y_idx) else 0) / pT) * ∑ e_cf : E, P_E e_cf) := by
      rw [Finset.sum_div, sum_univ_mul_sum_univ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e_cf _ ↦ ?_
      simp only [hcond, P, discoJointPMF_apply, isIndepCounterfactualNoise_iff.mp hIndep]
      by_cases ht : M.sol u e t_idx = t_star
      · simp only [ht, ↓reduceIte]; ring
      · simp [ht]
    rw [hL, hR, hPE, one_mul, mul_one]; congr 1
    let S : Finset (Val y_idx) :=
      Finset.univ.image (fun e_cf ↦ M.counterfactualOutcome {t_idx} (t_cf t_star) u e_cf y_idx) ∪
        Finset.univ.image (fun e ↦ M.sol u e y_idx)
    have hpoint : ∀ y : Val y_idx,
        ∑ e_cf ∈ Finset.univ.filter (fun e_cf ↦
          M.counterfactualOutcome {t_idx} (t_cf t_star) u e_cf y_idx = y), P_E e_cf =
        (∑ e ∈ Finset.univ.filter (fun e ↦ M.sol u e t_idx = t_star ∧ M.sol u e y_idx = y),
          P_E e) / pT := fun y ↦ by
      have hdc := (isDistConsistent_iff.mp hDC) u t_star y
      simp only [discreteCondProb_eq_div_discreteProb] at hdc
      have hnum_f : discreteProb P (fun ω ↦ M.sol ω.1 ω.2.1 y_idx = y ∧
            (M.sol ω.1 ω.2.1 t_idx = t_star ∧ ω.1 = u)) =
          P_U u * ∑ e ∈ Finset.univ.filter
            (fun e ↦ M.sol u e t_idx = t_star ∧ M.sol u e y_idx = y), P_E e :=
        (discreteProb_congr P
          (A' := fun ω ↦ (M.sol ω.1 ω.2.1 t_idx = t_star ∧ M.sol ω.1 ω.2.1 y_idx = y) ∧ ω.1 = u)
          fun _ ↦ by tauto).trans <| discoJointPMF_prob_factual_unit P_U hPE hIndep
            (fun u' e ↦ M.sol u' e t_idx = t_star ∧ M.sol u' e y_idx = y) u
      rw [discoJointPMF_prob_cf_factual_unit P_U hIndep
          (fun u' e_cf ↦ M.counterfactualOutcome {t_idx} (t_cf t_star) u' e_cf y_idx = y)
          (fun u' e ↦ M.sol u' e t_idx = t_star) u, hnum_f,
        discoJointPMF_prob_factual_unit P_U hPE hIndep (fun u' e ↦ M.sol u' e t_idx = t_star) u,
        mul_div_cancel_left₀ _ (mul_ne_zero hu htp), mul_div_mul_left _ _ hu] at hdc
      exact hdc
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e_cf ↦
        M.counterfactualOutcome {t_idx} (t_cf t_star) u e_cf y_idx)
        (fun e_cf _ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e_cf)))
        (f := fun e_cf ↦ P_E e_cf *
          toReal (M.counterfactualOutcome {t_idx} (t_cf t_star) u e_cf y_idx)),
      ← Finset.sum_fiberwise_of_maps_to (g := fun e ↦ M.sol u e y_idx)
        (fun e _ ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
        (f := fun e ↦ if M.sol u e t_idx = t_star then P_E e * toReal (M.sol u e y_idx) else 0),
      Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hL_y : (∑ e_cf : E, if M.counterfactualOutcome {t_idx} (t_cf t_star) u e_cf y_idx = y then
        P_E e_cf * toReal (M.counterfactualOutcome {t_idx} (t_cf t_star) u e_cf y_idx) else 0) =
        ∑ e_cf : E, toReal y * if M.counterfactualOutcome {t_idx} (t_cf t_star) u e_cf y_idx = y
          then P_E e_cf else 0 :=
      Finset.sum_congr rfl fun e_cf _ ↦ by
        by_cases hy : M.counterfactualOutcome {t_idx} (t_cf t_star) u e_cf y_idx = y
        · simp [hy, mul_comm]
        · simp [hy]
    have hR_y : (∑ e : E, if M.sol u e y_idx = y then if M.sol u e t_idx = t_star then
        P_E e * toReal (M.sol u e y_idx) else 0 else 0) =
        toReal y * ∑ e : E, if M.sol u e t_idx = t_star ∧
          M.sol u e y_idx = y then P_E e else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by
        by_cases ht : M.sol u e t_idx = t_star <;> by_cases hy : M.sol u e y_idx = y <;>
          simp [ht, hy, mul_comm]
    rw [Finset.sum_filter, Finset.sum_filter, hL_y, hR_y, ← Finset.mul_sum, ← Finset.sum_filter,
      ← Finset.sum_filter, hpoint y, mul_div_assoc']

/-- Unconditional IPW counterfactual expectation identification for any Markovian `DiscoSCM`,
deriving `IsDistConsistent` via `DiscoSCM.isDistConsistent_of_markovian`. -/
theorem DiscoSCM.exp_counterfactual_eq_ipw_of_markovian
    {ι : Type*} {Val : ι → Type*} {U E_rest E_y : Type*}
    [Fintype U] [Fintype E_rest] [Fintype E_y]
    (M : DiscoSCM ι Val U (E_rest × E_y)) (P_U : U → ℝ) {P_rest : E_rest → ℝ} {P_y : E_y → ℝ}
    {P_noise : (E_rest × E_y) × (E_rest × E_y) → ℝ}
    (hrest_sum : ∑ e₁ : E_rest, P_rest e₁ = 1) (hy_sum : ∑ e₂ : E_y, P_y e₂ = 1)
    (hindep : IsIndepCounterfactualNoise (fun e ↦ P_rest e.1 * P_y e.2) P_noise)
    {t_idx y_idx : ι} [DecidableEq (Val t_idx)] (hpa_y : M.parents y_idx ⊆ {t_idx})
    (hno_anc : ¬ Relation.ReflTransGen (fun j k ↦ j ∈ M.parents k) y_idx t_idx)
    (hmech_rest : ∀ i ≠ y_idx, ∀ pa e₁ e₂ e₂' u,
      M.mech i pa (e₁, e₂) u = M.mech i pa (e₁, e₂') u)
    (hmech_y : ∀ pa e₁ e₁' e₂ u, M.mech y_idx pa (e₁, e₂) u = M.mech y_idx pa (e₁', e₂) u)
    (toReal : Val y_idx → ℝ) (t_cf : Val t_idx → ∀ i, Val i)
    (ht_cf : ∀ tv, t_cf tv t_idx = tv) (t_star : Val t_idx)
    (hpos : ∀ u : U, P_U u ≠ 0 → 0 < discreteCondProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 t_idx = t_star) (fun ω ↦ ω.1 = u)) :
    let P := discoJointPMF P_U P_noise
    discreteExp P
        (fun ω ↦ toReal (M.counterfactualOutcome {t_idx} (t_cf t_star) ω.1 ω.2.2 y_idx)) =
      discreteExp P (fun ω ↦
        (if M.sol ω.1 ω.2.1 t_idx = t_star then toReal (M.sol ω.1 ω.2.1 y_idx) else 0) /
          discreteCondProb P
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 t_idx = t_star) (fun ω' ↦ ω'.1 = ω.1)) :=
  M.exp_counterfactual_eq_ipw P_U (sum_prod2_pmf hrest_sum hy_sum) hindep t_idx y_idx toReal t_cf
    (M.isDistConsistent_of_markovian P_U hrest_sum hy_sum hindep hpa_y hno_anc hmech_rest hmech_y
      t_cf ht_cf)
    t_star hpos

section MeasureTheoreticGeneralIPW

open MeasureTheory

/-- Measure-theoretic factual IPW bridge for a binary-treatment `DiscoSCM` (`t₀ ≠ t₁`): both
factual IPW arm integrals equal counterfactual expectations, and factual `horvitzThompsonContrast`
identifies `avgTreatmentEffect Y μ`. -/
theorem DiscoSCM.integral_ipw_factual_eq_counterfactual
    {ι : Type*} {Val : ι → Type*} {U E : Type*} [Fintype U] [Fintype E]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (M : DiscoSCM ι Val U E) {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hU : IsProbDist P_U) (hPE : IsProbDist P_E)
    (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (t_idx y_idx : ι) [DecidableEq (Val t_idx)] (toReal : Val y_idx → ℝ)
    (t_cf : Val t_idx → ∀ i, Val i)
    (hDC : IsDistConsistent (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 t_idx) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx)
      (fun xv ω ↦ M.counterfactualOutcome {t_idx} (t_cf xv) ω.1 ω.2.2 y_idx))
    (t₀ t₁ : Val t_idx) (ht_ne : t₀ ≠ t₁) (hT : ∀ u e, M.sol u e t_idx = t₀ ∨ M.sol u e t_idx = t₁)
    (hoverlap : ∀ u, P_U u ≠ 0 →
      0 < unitPropensity (discoJointPMF P_U P_noise) Prod.fst
        (fun ω ↦ if M.sol ω.1 ω.2.1 t_idx = t₁ then 1 else 0) u ∧
      unitPropensity (discoJointPMF P_U P_noise) Prod.fst
        (fun ω ↦ if M.sol ω.1 ω.2.1 t_idx = t₁ then 1 else 0) u < 1) :
    let P := discoJointPMF P_U P_noise
    let Ω := U × (E × E)
    let μ := (isProbDist_discoJointPMF hU hPE hIndep).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ decide (M.sol ω.1 ω.2.1 t_idx = t₁)
    let e : U → ℝ := unitPropensity P Prod.fst
      (fun ω ↦ if M.sol ω.1 ω.2.1 t_idx = t₁ then 1 else 0)
    let Y : Bool → Ω → ℝ := fun b ω ↦
      toReal (M.counterfactualOutcome {t_idx} (t_cf (if b then t₁ else t₀)) ω.1 ω.2.2 y_idx)
    (∀ b : Bool,
      (∫ ω, (if T ω = b then toReal (M.sol ω.1 ω.2.1 y_idx) else 0) /
          (if b then e ω.1 else 1 - e ω.1) ∂μ = ∫ ω, Y b ω ∂μ) ∧
      (∫ ω, Y b ω ∂μ = discreteExp P (Y b))) ∧
    ∫ ω, horvitzThompsonContrast T (fun ω ↦ toReal (M.sol ω.1 ω.2.1 y_idx))
      (propensityScore T (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ) ω ∂μ =
      avgTreatmentEffect Y μ := by
  intro P Ω μ T e Y
  have hP := isProbDist_discoJointPMF hU hPE hIndep
  have he_cond : ∀ u, P_U u ≠ 0 →
      e u = discreteCondProb P (fun ω ↦ M.sol ω.1 ω.2.1 t_idx = t₁) (fun ω ↦ ω.1 = u) :=
    fun u _ ↦ by
      dsimp only [e]; rw [unitPropensity_apply]
      exact discreteCondProb_congr P
        (fun ω ↦ by by_cases h : M.sol ω.1 ω.2.1 t_idx = t₁ <;> simp [h]) (fun _ ↦ Iff.rfl)
  have hcomp_cond : ∀ u, P_U u ≠ 0 →
      1 - e u = discreteCondProb P (fun ω ↦ M.sol ω.1 ω.2.1 t_idx = t₀) (fun ω ↦ ω.1 = u) :=
    fun u hu ↦ by
      rw [he_cond u hu, discreteCondProb_eq_div_discreteProb, discreteCondProb_eq_div_discreteProb,
        discoJointPMF_prob_unit P_U hPE.sum_eq_one hIndep u,
        discoJointPMF_prob_factual_unit P_U hPE.sum_eq_one hIndep
          (fun u' ef ↦ M.sol u' ef t_idx = t₁) u,
        discoJointPMF_prob_factual_unit P_U hPE.sum_eq_one hIndep
          (fun u' ef ↦ M.sol u' ef t_idx = t₀) u,
        mul_div_cancel_left₀ _ hu, mul_div_cancel_left₀ _ hu, sub_eq_iff_eq_add, eq_comm,
        Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun ef _ ↦ ?_).trans hPE.sum_eq_one
      rcases hT u ef with h0 | h1 <;> [simp [h0, ht_ne]; simp [h1, ht_ne.symm]]
  have harm : ∀ b : Bool,
      (∫ ω, (if T ω = b then toReal (M.sol ω.1 ω.2.1 y_idx) else 0) /
          (if b then e ω.1 else 1 - e ω.1) ∂μ = ∫ ω, Y b ω ∂μ) ∧
      (∫ ω, Y b ω ∂μ = discreteExp P (Y b)) := fun b ↦ by
    have hdisc : ∫ ω, Y b ω ∂μ = discreteExp P (Y b) := integral_toPMF_toMeasure hP _
    refine ⟨?_, hdisc⟩; rw [integral_toPMF_toMeasure hP, hdisc]
    have hstep : ∀ (t' : Val t_idx) (w : U → ℝ),
        (∀ u, P_U u ≠ 0 → w u =
          discreteCondProb P (fun ω ↦ M.sol ω.1 ω.2.1 t_idx = t') (fun ω ↦ ω.1 = u)) →
        (∀ u, P_U u ≠ 0 → 0 < w u) → (∀ ω, (T ω = b) ↔ M.sol ω.1 ω.2.1 t_idx = t') →
        discreteExp P (fun ω ↦
          (if T ω = b then toReal (M.sol ω.1 ω.2.1 y_idx) else 0) / w ω.1) =
          discreteExp P (fun ω ↦
            toReal (M.counterfactualOutcome {t_idx} (t_cf t') ω.1 ω.2.2 y_idx)) := by
      intro t' w hw hpos hiff
      rw [M.exp_counterfactual_eq_ipw P_U hPE.sum_eq_one hIndep t_idx y_idx toReal t_cf hDC t'
          (fun u hu ↦ by rw [← hw u hu]; exact hpos u hu), discreteExp_def, discreteExp_def]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hu : P_U ω.1 = 0
      · simp [P, discoJointPMF_apply, hu]
      · rw [hw ω.1 hu]; dsimp only [P]; by_cases hω : T ω = b
        · simp [hω, (hiff ω).mp hω]
        · simp [hω, mt (hiff ω).mpr hω]
    cases b
    · simpa only [Y, Bool.false_eq_true, ↓reduceIte] using hstep t₀ (fun u ↦ 1 - e u) hcomp_cond
        (fun u hu ↦ sub_pos.mpr (hoverlap u hu).2) fun ω ↦ by
          simp only [T, decide_eq_false_iff_not]
          rcases hT ω.1 ω.2.1 with h0 | h1 <;> [simp [h0, ht_ne]; simp [h1, ht_ne.symm]]
    · simpa only [Y, ↓reduceIte] using hstep t₁ e he_cond (fun u hu ↦ (hoverlap u hu).1)
        fun ω ↦ by simp [T]
  refine ⟨harm, ?_⟩
  let Yobs : Ω → ℝ := fun ω ↦ toReal (M.sol ω.1 ω.2.1 y_idx)
  have he_eq : unitPropensity P Prod.fst (fun ω ↦ if T ω then 1 else 0) = e := by
    ext u; dsimp only [e]; rw [unitPropensity_apply, unitPropensity_apply]
    exact discreteCondProb_congr P
      (fun ω ↦ by by_cases h : M.sol ω.1 ω.2.1 t_idx = t₁ <;> simp [T, h]) (fun _ ↦ Iff.rfl)
  have hcongr : horvitzThompsonContrast T Yobs
        (propensityScore T (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ) =ᵐ[μ]
      horvitzThompsonContrast T Yobs (fun ω ↦ e ω.1) := by
    filter_upwards [M.propensityScore_ae_eq hU hPE hIndep t_idx (fun x ↦ decide (x = t₁))] with ω hω
    simp only [horvitzThompsonContrast_apply]; rw [hω, he_eq]
  have hsplit : (fun ω ↦ horvitzThompsonContrast T Yobs (fun ω' ↦ e ω'.1) ω) =
      fun ω ↦ (if T ω = true then Yobs ω else 0) / e ω.1 -
        (if T ω = false then Yobs ω else 0) / (1 - e ω.1) := by
    ext ω; simp only [horvitzThompsonContrast_apply]; cases h : T ω <;> simp [h]
  rw [integral_congr_ae hcongr, hsplit, integral_sub Integrable.of_finite Integrable.of_finite]
  have h1 := (harm true).1; have h0 := (harm false).1
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
  rw [h1, h0, ← integral_sub Integrable.of_finite Integrable.of_finite, avgTreatmentEffect_def]

end MeasureTheoreticGeneralIPW

/-! ### `FeatureTrtOutVar` Specializations and Non-Vacuous Multi-Variable Witness -/

/-- Product of three finite probability distributions on `E_X × E_T × E_Y` satisfies
`IsProbDist`. -/
theorem isProbDist_prod3 {E_X E_T E_Y : Type*} [Fintype E_X] [Fintype E_T] [Fintype E_Y]
    {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ}
    (hEX : IsProbDist P_EX) (hET : IsProbDist P_ET) (hEY : IsProbDist P_EY) :
    IsProbDist (fun e : E_X × E_T × E_Y ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2) := by
  have h := isProbDist_prod2 hEX (isProbDist_prod2 hET hEY)
  exact isProbDist_iff.mpr ⟨fun e ↦ by rw [mul_assoc]; exact h.nonneg e,
    by simp_rw [mul_assoc]; exact h.sum_eq_one⟩

private theorem prob_ofFeatureTrtOut_trt_eq {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    [Fintype E_X] [Fintype E_T] [Fintype E_Y]
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α)
    {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ}
    (hEX : IsProbDist P_EX) (hEY : IsProbDist P_EY) (u : U) (t : τ) :
    ∑ e ∈ @Finset.filter (E_X × E_T × E_Y)
        (fun e ↦ (DiscoSCM.ofFeatureTrtOut fX fT fY).sol u e .trt = t)
        (Classical.decPred _) Finset.univ, P_EX e.1 * P_ET e.2.1 * P_EY e.2.2 =
      ∑ eT ∈ @Finset.filter E_T (fun eT ↦ fT eT u = t) (Classical.decPred _) Finset.univ,
        P_ET eT := by
  classical
  rw [show (@Finset.filter (E_X × E_T × E_Y)
      (fun e ↦ (DiscoSCM.ofFeatureTrtOut fX fT fY).sol u e .trt = t) _ Finset.univ) =
      Finset.univ.filter (fun e ↦ fT e.2.1 u = t) from by ext e; simp]
  simp_rw [mul_assoc]
  exact (prod2_filter_snd (P₂ := fun p : E_T × E_Y ↦ P_ET p.1 * P_EY p.2)
    hEX.sum_eq_one (fun p ↦ fT p.1 u = t)).trans
    (prod2_filter_fst hEY.sum_eq_one (fun eT ↦ fT eT u = t))

private theorem isDistConsistent_ofFeatureTrtOut_aux {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    [Fintype U] [Fintype E_X] [Fintype E_T] [Fintype E_Y]
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α) (P_U : U → ℝ)
    {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ}
    (hEX : IsProbDist P_EX) (hET : IsProbDist P_ET) (hEY : IsProbDist P_EY) (x₀ : χ) (y₀ : α) :
    let M := DiscoSCM.ofFeatureTrtOut fX fT fY
    let P_E : E_X × E_T × E_Y → ℝ := fun e ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2
    IsDistConsistent (discoJointPMF P_U (fun p ↦ P_E p.1 * P_E p.2)) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 .trt) (fun ω ↦ M.sol ω.1 ω.2.1 .out)
      (fun t ω ↦
        M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal x₀ t y₀) ω.1 ω.2.2 .out) := by
  intro M P_E; classical
  have hPE_sum := (isProbDist_prod3 hEX hET hEY).sum_eq_one
  have hIndep := isIndepCounterfactualNoise_prod P_E
  rw [isDistConsistent_iff]; intro u t y
  rw [discreteCondProb_eq_div_discreteProb, discreteCondProb_eq_div_discreteProb]; congr 1
  simp only [M, DiscoSCM.counterfactualOutcome_ofFeatureTrtOut_out, FeatureTrtOutVar.mkVal_trt,
    DiscoSCM.sol_ofFeatureTrtOut_trt, DiscoSCM.sol_ofFeatureTrtOut_out]
  rw [discoJointPMF_prob_cf_factual_unit P_U hIndep
    (fun u' e_cf ↦ fY t e_cf.2.2 u' = y) (fun u' e ↦ fT e.2.1 u' = t) u]
  have hL_f : ∑ e ∈ Finset.univ.filter (fun e : E_X × E_T × E_Y ↦ fT e.2.1 u = t), P_E e =
      ∑ eT ∈ Finset.univ.filter (fun eT ↦ fT eT u = t), P_ET eT := by
    simpa [M] using prob_ofFeatureTrtOut_trt_eq fX fT fY hEX hEY u t
  have hL_cf : ∑ e_cf ∈ Finset.univ.filter (fun e_cf : E_X × E_T × E_Y ↦ fY t e_cf.2.2 u = y),
      P_E e_cf = ∑ eY ∈ Finset.univ.filter (fun eY ↦ fY t eY u = y), P_EY eY := by
    simp_rw [P_E, mul_assoc]
    exact (prod2_filter_snd (P₂ := fun p : E_T × E_Y ↦ P_ET p.1 * P_EY p.2)
      hEX.sum_eq_one (fun p ↦ fY t p.2 u = y)).trans
      (prod2_filter_snd hET.sum_eq_one (fun eY ↦ fY t eY u = y))
  have hR_ev : discreteProb (discoJointPMF P_U (fun p ↦ P_E p.1 * P_E p.2))
      (fun ω ↦ fY (fT ω.2.1.2.1 ω.1) ω.2.1.2.2 ω.1 = y ∧ (fT ω.2.1.2.1 ω.1 = t ∧ ω.1 = u)) =
      P_U u * ((∑ eT ∈ Finset.univ.filter (fun eT ↦ fT eT u = t), P_ET eT) *
        ∑ eY ∈ Finset.univ.filter (fun eY ↦ fY t eY u = y), P_EY eY) := by
    refine (discreteProb_congr _
      (A' := fun ω ↦ (fT ω.2.1.2.1 ω.1 = t ∧ fY t ω.2.1.2.2 ω.1 = y) ∧ ω.1 = u)
      fun ω ↦ ⟨fun ⟨hy, ht, hu⟩ ↦ ⟨⟨ht, ht ▸ hy⟩, hu⟩,
        fun ⟨⟨ht, hy⟩, hu⟩ ↦ ⟨ht.symm ▸ hy, ht, hu⟩⟩).trans ?_
    rw [discoJointPMF_prob_factual_unit P_U hPE_sum hIndep
      (fun u' e ↦ fT e.2.1 u' = t ∧ fY t e.2.2 u' = y) u]
    congr 1; simp_rw [mul_assoc]
    exact (prod2_filter_snd (P₂ := fun p : E_T × E_Y ↦ P_ET p.1 * P_EY p.2)
      hEX.sum_eq_one (fun p ↦ fT p.1 u = t ∧ fY t p.2 u = y)).trans
      (prod2_filter_all P_ET P_EY (fun eT ↦ fT eT u = t) (fun eY ↦ fY t eY u = y))
  rw [hL_f, hL_cf, hR_ev, mul_assoc]

/-- Unconditional discrete IPW identification specialized to `DiscoSCM.ofFeatureTrtOut`. -/
theorem exp_counterfactual_eq_ipw_ofFeatureTrtOut {U E_X E_T E_Y : Type*} {χ τ : Type}
    [Fintype U] [Fintype E_X] [Fintype E_T] [Fintype E_Y] [DecidableEq τ]
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → ℝ)
    (P_U : U → ℝ) {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ}
    (hEX : IsProbDist P_EX) (hET : IsProbDist P_ET) (hEY : IsProbDist P_EY)
    (x₀ : χ) (t_star : τ) (hpos : ∀ u : U, P_U u ≠ 0 →
      0 < ∑ eT ∈ Finset.univ.filter (fun eT ↦ fT eT u = t_star), P_ET eT) :
    let M := DiscoSCM.ofFeatureTrtOut fX fT fY
    let P := discoProdPMF P_U (fun e : E_X × E_T × E_Y ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2)
    discreteExp P (fun ω ↦ M.counterfactualOutcome {.trt}
        (FeatureTrtOutVar.mkVal x₀ t_star 0) ω.1 ω.2.2 .out) =
      discreteExp P (fun ω ↦
        (if M.sol ω.1 ω.2.1 .trt = t_star then M.sol ω.1 ω.2.1 .out else 0) /
          discreteCondProb P
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t_star) (fun ω' ↦ ω'.1 = ω.1)) := by
  intro M P
  let P_E : E_X × E_T × E_Y → ℝ := fun e ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2
  have hPE := isProbDist_prod3 hEX hET hEY
  have hIndep := isIndepCounterfactualNoise_prod P_E
  have hpos' : ∀ u, P_U u ≠ 0 → 0 < discreteCondProb (discoJointPMF P_U (fun p ↦ P_E p.1 * P_E p.2))
      (fun ω ↦ M.sol ω.1 ω.2.1 .trt = t_star) (fun ω ↦ ω.1 = u) := fun u hu ↦ by
    rw [discreteCondProb_eq_div_discreteProb, discoJointPMF_prob_unit P_U hPE.sum_eq_one hIndep u,
      discoJointPMF_prob_factual_unit P_U hPE.sum_eq_one hIndep
        (fun u' e ↦ M.sol u' e .trt = t_star) u, mul_div_cancel_left₀ _ hu]
    have hsum : ∑ e ∈ Finset.univ.filter (fun e ↦ M.sol u e .trt = t_star), P_E e =
        ∑ eT ∈ Finset.univ.filter (fun eT ↦ fT eT u = t_star), P_ET eT := by
      dsimp only [M, P_E]
      convert prob_ofFeatureTrtOut_trt_eq fX fT fY (P_ET := P_ET) hEX hEY u t_star
    rw [hsum]; exact hpos u hu
  dsimp only [P]; rw [discoProdPMF_eq_discoJointPMF]
  exact M.exp_counterfactual_eq_ipw P_U hPE.sum_eq_one hIndep .trt .out id
    (fun t₀ ↦ FeatureTrtOutVar.mkVal x₀ t₀ 0)
    (isDistConsistent_ofFeatureTrtOut_aux fX fT fY P_U hEX hET hEY x₀ 0) t_star hpos'

/-- Unconditional measure-theoretic factual IPW bridge specialized to `DiscoSCM.ofFeatureTrtOut`. -/
theorem integral_ipw_factual_eq_counterfactual_ofFeatureTrtOut
    {U E_X E_T E_Y : Type*} {χ τ : Type}
    [Fintype U] [Fintype E_X] [Fintype E_T] [Fintype E_Y] [DecidableEq τ]
    [MeasurableSpace U] [DiscreteMeasurableSpace U]
    [MeasurableSpace E_X] [DiscreteMeasurableSpace E_X]
    [MeasurableSpace E_T] [DiscreteMeasurableSpace E_T]
    [MeasurableSpace E_Y] [DiscreteMeasurableSpace E_Y]
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → ℝ)
    {P_U : U → ℝ} {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ}
    (hU : IsProbDist P_U) (hEX : IsProbDist P_EX) (hET : IsProbDist P_ET) (hEY : IsProbDist P_EY)
    (x₀ : χ) (t₀ t₁ : τ) (ht_ne : t₀ ≠ t₁) (hT : ∀ u eT, fT eT u = t₀ ∨ fT eT u = t₁)
    (hoverlap : ∀ u, P_U u ≠ 0 →
      0 < ∑ eT ∈ Finset.univ.filter (fun eT ↦ fT eT u = t₁), P_ET eT ∧
      ∑ eT ∈ Finset.univ.filter (fun eT ↦ fT eT u = t₁), P_ET eT < 1) :
    let M := DiscoSCM.ofFeatureTrtOut fX fT fY
    let P_E : E_X × E_T × E_Y → ℝ := fun e ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2
    let P := discoJointPMF P_U (fun p ↦ P_E p.1 * P_E p.2)
    let Ω := U × ((E_X × E_T × E_Y) × (E_X × E_T × E_Y))
    let μ := (isProbDist_discoJointPMF hU (isProbDist_prod3 hEX hET hEY)
      (isIndepCounterfactualNoise_prod P_E)).toPMF.toMeasure
    let T : Ω → Bool := fun ω ↦ decide (M.sol ω.1 ω.2.1 .trt = t₁)
    let e : U → ℝ := unitPropensity P Prod.fst
      (fun ω ↦ if M.sol ω.1 ω.2.1 .trt = t₁ then 1 else 0)
    let Y : Bool → Ω → ℝ := fun b ω ↦ M.counterfactualOutcome {.trt}
      (FeatureTrtOutVar.mkVal x₀ (if b then t₁ else t₀) 0) ω.1 ω.2.2 .out
    (∀ b : Bool,
      (∫ ω, (if T ω = b then M.sol ω.1 ω.2.1 .out else 0) /
          (if b then e ω.1 else 1 - e ω.1) ∂μ = ∫ ω, Y b ω ∂μ) ∧
      (∫ ω, Y b ω ∂μ = discreteExp P (Y b))) ∧
    ∫ ω, horvitzThompsonContrast T (fun ω ↦ M.sol ω.1 ω.2.1 .out)
      (propensityScore T (MeasurableSpace.comap (Prod.fst : Ω → U) inferInstance) μ) ω ∂μ =
      avgTreatmentEffect Y μ := by
  intro M P_E P Ω μ T e Y
  have hPE := isProbDist_prod3 hEX hET hEY
  have hIndep := isIndepCounterfactualNoise_prod P_E
  have he_eq : ∀ u, P_U u ≠ 0 →
      e u = ∑ eT ∈ Finset.univ.filter (fun eT ↦ fT eT u = t₁), P_ET eT := fun u hu ↦ by
    dsimp only [e]
    rw [unitPropensity_apply, discreteCondProb_eq_div_discreteProb,
      discoJointPMF_prob_unit P_U hPE.sum_eq_one hIndep u,
      discreteProb_congr P (A' := fun ω ↦ M.sol ω.1 ω.2.1 .trt = t₁ ∧ ω.1 = u)
        (fun ω ↦ by by_cases h : M.sol ω.1 ω.2.1 .trt = t₁ <;> simp [h]),
      discoJointPMF_prob_factual_unit P_U hPE.sum_eq_one hIndep
        (fun u' ev ↦ M.sol u' ev .trt = t₁) u, mul_div_cancel_left₀ _ hu]
    dsimp only [M, P_E]
    convert prob_ofFeatureTrtOut_trt_eq fX fT fY (P_ET := P_ET) hEX hEY u t₁
  exact M.integral_ipw_factual_eq_counterfactual hU hPE hIndep .trt .out id
    (fun t ↦ FeatureTrtOutVar.mkVal x₀ t 0)
    (isDistConsistent_ofFeatureTrtOut_aux fX fT fY P_U hEX hET hEY x₀ 0) t₀ t₁ ht_ne
    (fun u ev ↦ by simpa [M] using hT u ev.2.1)
    (fun u hu ↦ by
      have h := he_eq u hu; dsimp only [e] at h; rw [h]; exact hoverlap u hu)

open MeasureTheory in
/-- Non-vacuous 3-variable `DiscoSCM.ofFeatureTrtOut` witness verifying general `DiscoSCM`
propensity conditional independence, `IsUnconfounded`, `CondIndepFun`, IPW identification, and
factual `horvitzThompsonContrast = avgTreatmentEffect` (`1/3`, `2/3`, `7/6`, `5/2`, `11/3`). -/
theorem exists_featureTrtOut_generalPropensity_witness :
    ∃ (fX : Bool → Bool → Bool) (fT : Bool → Bool → ℝ) (fY : ℝ → Bool → Bool → ℝ)
      (P_U P_EX P_ET P_EY : Bool → ℝ) (hU : IsProbDist P_U)
      (hPE : IsProbDist (fun e : Bool × Bool × Bool ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2)),
      let M := DiscoSCM.ofFeatureTrtOut fX fT fY
      let P_E : Bool × Bool × Bool → ℝ := fun e ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2
      let P := discoJointPMF P_U (fun q ↦ P_E q.1 * P_E q.2)
      let Ω := Bool × (Bool × Bool × Bool) × (Bool × Bool × Bool)
      let μ :=
        (isProbDist_discoJointPMF hU hPE (isIndepCounterfactualNoise_prod P_E)).toPMF.toMeasure
      let T : Ω → Bool := fun ω ↦ decide (M.sol ω.1 ω.2.1 .trt = 1)
      let T_ind : Ω → ℝ := fun ω ↦ if decide (M.sol ω.1 ω.2.1 .trt = 1) then 1 else 0
      let e : Bool → ℝ := unitPropensity P Prod.fst T_ind
      let Y : Bool → Ω → ℝ := fun b ω ↦ M.counterfactualOutcome {.trt}
        (FeatureTrtOutVar.mkVal true (if b then 1 else 0) 0) ω.1 ω.2.2 .out
      IsProbDist P_EX ∧ IsProbDist P_ET ∧ IsProbDist P_EY ∧
      e false = 2 / 3 ∧ e true = 1 / 3 ∧
      discreteProb P (fun ω ↦ e ω.1 = 2 / 3 ∧ Y true ω = 3) = 1 / 3 ∧
      discreteCondProb P (fun ω ↦ T_ind ω = 1) (fun ω ↦ e ω.1 = 2 / 3 ∧ Y true ω = 3) = 2 / 3 ∧
      (∀ p b y,
        discreteCondProb P (fun ω ↦ Y true ω = y ∧ decide (M.sol ω.1 ω.2.1 .trt = 1) = b)
            (fun ω ↦ e ω.1 = p) =
          discreteCondProb P (fun ω ↦ Y true ω = y) (fun ω ↦ e ω.1 = p) *
            discreteCondProb P (fun ω ↦ decide (M.sol ω.1 ω.2.1 .trt = 1) = b)
              (fun ω ↦ e ω.1 = p)) ∧
      IsUnconfounded T (Y false) (Y true)
        (MeasurableSpace.comap (Prod.fst : Ω → Bool) inferInstance) measurable_fst.comap_le μ ∧
      CondIndepFun (MeasurableSpace.comap (fun ω : Ω ↦ e ω.1) inferInstance)
        (Measurable.of_discrete (f := fun ω : Ω ↦ e ω.1)).comap_le (Y true) T μ ∧
      discreteExp P (Y true) = 11 / 3 ∧
      discreteExp P (fun ω ↦
        (if M.sol ω.1 ω.2.1 .trt = 1 then M.sol ω.1 ω.2.1 .out else 0) /
          discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = 1) (fun ω' ↦ ω'.1 = ω.1)) =
        11 / 3 ∧
      discreteExp P (Y false) = 7 / 6 ∧
      discreteExp P (fun ω ↦
        (if M.sol ω.1 ω.2.1 .trt = 0 then M.sol ω.1 ω.2.1 .out else 0) /
          discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = 0) (fun ω' ↦ ω'.1 = ω.1)) =
        7 / 6 ∧
      ∫ ω, horvitzThompsonContrast T (fun ω ↦ M.sol ω.1 ω.2.1 .out)
        (propensityScore T (MeasurableSpace.comap (Prod.fst : Ω → Bool) inferInstance) μ) ω ∂μ =
        avgTreatmentEffect Y μ ∧
      avgTreatmentEffect Y μ = 5 / 2 := by
  classical
  let fX : Bool → Bool → Bool := fun eX u ↦ xor eX u
  let fT : Bool → Bool → ℝ :=
    fun eT u ↦ if u then (if eT then 0 else 1) else (if eT then 1 else 0)
  let fY : ℝ → Bool → Bool → ℝ :=
    fun t eY u ↦ (if u then 3 else 2) * t + (if u then 1 else 0) + (if eY then 1 else 0)
  let P_U : Bool → ℝ := fun _ ↦ 1 / 2
  let P_EX : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
  let P_ET : Bool → ℝ := fun b ↦ if b then 2 / 3 else 1 / 3
  let P_EY : Bool → ℝ := fun b ↦ if b then 2 / 3 else 1 / 3
  have hU : IsProbDist P_U :=
    isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [P_U], by simp [P_U]⟩
  have hEX : IsProbDist P_EX :=
    isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [P_EX], by simp [P_EX]; norm_num⟩
  have hET : IsProbDist P_ET :=
    isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [P_ET], by simp [P_ET]; norm_num⟩
  have hEY : IsProbDist P_EY :=
    isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [P_EY], by simp [P_EY]; norm_num⟩
  have hPE := isProbDist_prod3 hEX hET hEY
  refine ⟨fX, fT, fY, P_U, P_EX, P_ET, P_EY, hU, hPE, ?_⟩
  dsimp only
  let M := DiscoSCM.ofFeatureTrtOut fX fT fY
  let P_E : Bool × Bool × Bool → ℝ := fun e ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2
  let P := discoJointPMF P_U (fun q ↦ P_E q.1 * P_E q.2)
  let Ω := Bool × (Bool × Bool × Bool) × (Bool × Bool × Bool)
  let μ := (isProbDist_discoJointPMF hU hPE (isIndepCounterfactualNoise_prod P_E)).toPMF.toMeasure
  let T : Ω → Bool := fun ω ↦ decide (M.sol ω.1 ω.2.1 .trt = 1)
  let T_ind : Ω → ℝ := fun ω ↦ if decide (M.sol ω.1 ω.2.1 .trt = 1) then 1 else 0
  let e : Bool → ℝ := unitPropensity P Prod.fst T_ind
  let Y : Bool → Ω → ℝ := fun b ω ↦ M.counterfactualOutcome {.trt}
    (FeatureTrtOutVar.mkVal true (if b then 1 else 0) 0) ω.1 ω.2.2 .out
  have hIndep := isIndepCounterfactualNoise_prod P_E
  have he_sum : ∀ u, e u = ∑ eT ∈ Finset.univ.filter (fun eT ↦ fT eT u = 1), P_ET eT := fun u ↦ by
    have h1 := unitPropensity_discoJointPMF_eq M P_U hPE.sum_eq_one hIndep .trt
      (fun x : ℝ ↦ decide (x = 1)) (u := u) (by norm_num [P_U])
    change e u = _ at h1; rw [h1]
    simpa [M, P_E, decide_eq_true_eq] using prob_ofFeatureTrtOut_trt_eq fX fT fY hEX hEY u 1
  have heF : e false = 2 / 3 := by
    rw [he_sum false, Finset.sum_filter, Fintype.sum_bool]; norm_num [fT, P_ET]
  have heT : e true = 1 / 3 := by
    rw [he_sum true, Finset.sum_filter, Fintype.sum_bool]; norm_num [fT, P_ET]
  have hprob_stratum : discreteProb P (fun ω ↦ e ω.1 = 2 / 3 ∧ Y true ω = 3) = 1 / 3 := by
    dsimp only [P]
    refine (discreteProb_congr _
      (A' := fun ω ↦ e ω.1 = 2 / 3 ∧ True ∧ fY 1 ω.2.2.2.2 ω.1 = 3)
      fun ω ↦ by simp [Y, M]).trans ?_
    rw [discoJointPMF_factor P_U hIndep (fun u ↦ e u = 2 / 3) (fun _ _ ↦ True)
      (fun e_cf u ↦ fY 1 e_cf.2.2 u = 3)]
    simp only [Finset.filter_true, hPE.sum_eq_one, mul_one, Finset.sum_filter, Fintype.sum_bool,
      heF, heT, P_E, Fintype.sum_prod_type, P_EX, P_ET, P_EY, P_U, fY]
    norm_num
  have hY_fac : ∀ t' : ℝ, discreteExp P (fun ω ↦ M.counterfactualOutcome {.trt}
      (FeatureTrtOutVar.mkVal true t' 0) ω.1 ω.2.2 .out) =
      ∑ u : Bool, P_U u * ∑ e₂ : Bool × Bool × Bool, P_E e₂ * fY t' e₂.2.2 u := fun t' ↦ by
    rw [discreteExp_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_prod_type]
    have hfac : ∀ e₁ : Bool × Bool × Bool, (∑ e₂ : Bool × Bool × Bool,
        P (u, (e₁, e₂)) * M.counterfactualOutcome {.trt}
          (FeatureTrtOutVar.mkVal true t' 0) u e₂ .out) =
        P_E e₁ * (P_U u * ∑ e₂ : Bool × Bool × Bool, P_E e₂ * fY t' e₂.2.2 u) := fun e₁ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      simp only [P, M, discoJointPMF_apply,
        DiscoSCM.counterfactualOutcome_ofFeatureTrtOut_out, FeatureTrtOutVar.mkVal_trt]; ring
    dsimp only
    simp_rw [hfac, ← Finset.sum_mul]
    rw [show ∑ e₁ : Bool × Bool × Bool, P_E e₁ = 1 from hPE.sum_eq_one, one_mul]
  have hY1 : discreteExp P (Y true) = 11 / 3 := by
    simpa [Y, M] using (hY_fac 1).trans (by
      simp only [P_E, Fintype.sum_prod_type, Fintype.sum_bool, P_U, P_EX, P_ET, P_EY, fY]; norm_num)
  have hY0 : discreteExp P (Y false) = 7 / 6 := by
    simpa [Y, M] using (hY_fac 0).trans (by
      simp only [P_E, Fintype.sum_prod_type, Fintype.sum_bool, P_U, P_EX, P_ET, P_EY, fY]; norm_num)
  have hpos_et : ∀ t' : ℝ, t' = 0 ∨ t' = 1 → ∀ u : Bool,
      0 < ∑ eT ∈ Finset.univ.filter (fun eT ↦ fT eT u = t'), P_ET eT := by
    rintro _ (rfl | rfl) u <;> cases u <;> rw [Finset.sum_filter, Fintype.sum_bool] <;>
      norm_num [fT, P_ET]
  have hIp1 := exp_counterfactual_eq_ipw_ofFeatureTrtOut fX fT fY P_U hEX hET hEY true 1
    fun u _ ↦ hpos_et 1 (Or.inr rfl) u
  have hIp0 := exp_counterfactual_eq_ipw_ofFeatureTrtOut fX fT fY P_U hEX hET hEY true 0
    fun u _ ↦ hpos_et 0 (Or.inl rfl) u
  have hHT := integral_ipw_factual_eq_counterfactual_ofFeatureTrtOut fX fT fY hU hEX hET hEY
    true 0 1 (by norm_num) (fun u eT ↦ by cases u <;> cases eT <;> simp [fT])
    (fun u _ ↦ ⟨hpos_et 1 (Or.inr rfl) u,
      by cases u <;> rw [Finset.sum_filter, Fintype.sum_bool] <;> norm_num [fT, P_ET]⟩)
  have hATE : avgTreatmentEffect Y μ = 5 / 2 := by
    rw [avgTreatmentEffect_def, integral_sub Integrable.of_finite Integrable.of_finite,
      integral_toPMF_toMeasure (isProbDist_discoJointPMF hU hPE hIndep),
      integral_toPMF_toMeasure (isProbDist_discoJointPMF hU hPE hIndep), hY1, hY0]; norm_num
  refine ⟨hEX, hET, hEY, heF, heT, hprob_stratum, ?_, ?_, ?_, ?_, hY1, ?_, hY0, ?_, hHT.2, hATE⟩
  · exact M.condProb_trt_one_given_unitPropensity_counterfactual_eq P_U hPE hIndep .trt .out
      (fun x ↦ decide (x = 1)) (fun t₀ ↦ FeatureTrtOutVar.mkVal true t₀ 0) 1 (2 / 3) 3
      (by
        have h := hprob_stratum; dsimp only [P, e, Y] at h; simp only [↓reduceIte] at h
        rw [h]; norm_num)
  · exact fun p b y ↦ M.condIndep_counterfactual_trt_given_unitPropensity P_U hPE hIndep .trt .out
      (fun x ↦ decide (x = 1)) (fun t₀ ↦ FeatureTrtOutVar.mkVal true t₀ 0) 1 p b y
  · exact M.isUnconfounded hU hPE hIndep .trt .out (fun x ↦ decide (x = 1))
      (fun t₀ ↦ FeatureTrtOutVar.mkVal true t₀ 0) 0 1
  · exact M.condIndepFun_counterfactual_trt_comap_unitPropensity hU hPE hIndep .trt .out
      (fun x ↦ decide (x = 1)) (fun t₀ ↦ FeatureTrtOutVar.mkVal true t₀ 0) 1
  · have h1 := hIp1; dsimp only at h1; rw [discoProdPMF_eq_discoJointPMF] at h1
    have h1' := hY1; dsimp only [P, P_E, Y] at h1'; simp only [↓reduceIte] at h1'
    exact h1.symm.trans h1'
  · have h0 := hIp0; dsimp only at h0; rw [discoProdPMF_eq_discoJointPMF] at h0
    have h0' := hY0; dsimp only [P, P_E, Y] at h0'
    simp only [Bool.false_eq_true, ↓reduceIte] at h0'
    exact h0.symm.trans h0'

end

end Papers.arxiv_2401_15911

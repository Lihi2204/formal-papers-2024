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

public import Papers.arxiv_2401_15911.PropensityIdentification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Feature-Conditioned and Trace-Conditioned Causal Identification

This module formalizes the second part of the causal identification theory for the unit selection
variable `U` in Heyang Gong, Chaochao Lu, and Yu Zhang, *Distribution-consistency Structural
Causal Models* (`arXiv:2401.15911v1`), under standard Lean axioms inside
`namespace Papers.«arxiv-2401.15911»`:

1. **General `DiscoSCM` feature-conditioned and trace-conditioned identification (Theorems 7–8)**:
   - `DiscoSCM.condExp_counterfactual_given_feature_eq_ipw` (and `_of_isProbDist`,
     `_featureTrtOut`): $\mathbb{E}[Y(t') \mid X = x'] = \mathbb{E}[Y \mathbf{1}_{T = t', X = x'} /
     (P(T = t' \mid U) P(X = x'))]$ for any `M : DiscoSCM ι Val U E` under
     `IsIndepCounterfactualNoise`, `IsDistConsistent`, and `IsFeatureCondIndepGivenUnit`.
   - `DiscoSCM.condExp_counterfactual_given_trace_eq_ipw` (and `_of_isProbDist`, `_featureTrtOut`):
     $\mathbb{E}[Y(t) \mid X = x, T = t, Y = y] = \mathbb{E}[(Y \mathbf{1}_{T = t, X = x} /
     P(T = t, X = x)) \cdot (P(Y = y \mid T = t, U) / P(Y = y \mid T = t, X = x))]$ for any
     `M : DiscoSCM ι Val U E`.
2. **Coupled feature-treatment-outcome `DiscoSCM` (`DiscoSCM.ofCoupledFeatureTrtOut`)**:
   structural models $X = f_X(E_{XT}; U)$, $T = f_T(X, E_{XT}; U)$, $Y = f_Y(T, E_Y; U)$ where
   $(X, T)$ may share noise $E_{XT}$ and $T$ may depend on $X$, with automatic distribution
   consistency `isDistConsistent_ofCoupledFeatureTrtOut` under product noise $P_{XT} \otimes P_Y$,
   plus `condExp_counterfactual_given_feature_eq_ipw` and
   `condExp_counterfactual_given_trace_eq_ipw`.
3. **Independent three-noise specializations (`DiscoSCM.ofFeatureTrtOut`)**:
   automatic `isDistConsistent_ofFeatureTrtOut` and `isFeatureCondIndepGivenUnit_ofFeatureTrtOut`,
   yielding unconditional `condExp_counterfactual_given_feature_ofFeatureTrtOut` and
   `condExp_counterfactual_given_trace_ofFeatureTrtOut`.
4. **Multi-unit joint non-vacuity witness**: an explicit two-unit model instantiating all
   identification theorems with distinct rational expectations (`19 / 6`, `35 / 12`, `107 / 39`).

## Source correspondence

- `main.tex` (first `\label{thm:iden_y_t_x}`, lines 1065–1095):
  `DiscoSCM.condExp_counterfactual_given_feature_eq_ipw`,
  `DiscoSCM.condExp_counterfactual_given_feature_eq_ipw_of_isProbDist`,
  `DiscoSCM.condExp_counterfactual_given_feature_eq_ipw_featureTrtOut`,
  `DiscoSCM.ofCoupledFeatureTrtOut`, `isDistConsistent_ofCoupledFeatureTrtOut`,
  `condExp_counterfactual_given_feature_eq_ipw`, `isDistConsistent_ofFeatureTrtOut`,
  `isFeatureCondIndepGivenUnit_ofFeatureTrtOut`,
  `condExp_counterfactual_given_feature_ofFeatureTrtOut`.
- `main.tex` (second `\label{thm:iden_y_t_x}`, lines 1098–1128):
  `DiscoSCM.condExp_counterfactual_given_trace_eq_ipw`,
  `DiscoSCM.condExp_counterfactual_given_trace_eq_ipw_of_isProbDist`,
  `DiscoSCM.condExp_counterfactual_given_trace_eq_ipw_featureTrtOut`,
  `condExp_counterfactual_given_trace_eq_ipw`,
  `condExp_counterfactual_given_trace_ofFeatureTrtOut`,
  `exists_multiUnit_unitSelection_witness`.
-/

namespace Papers.arxiv_2401_15911

open ProbabilityTheory
open scoped BigOperators

universe u

public section

/-! ### Internal Unit-Level Factorization and Reduction Helpers -/

private theorem sum_fiberwise_real {E : Type*} [Fintype E] [DecidableEq ℝ] (S : Finset ℝ)
    (g w : E → ℝ) (hS : ∀ e, g e ∈ S) :
    ∑ y ∈ S, y * (∑ e ∈ Finset.univ.filter (fun e ↦ g e = y), w e) = ∑ e : E, w e * g e := by
  have h1 : ∑ y ∈ S, y * (∑ e ∈ Finset.univ.filter (fun e ↦ g e = y), w e) =
      ∑ y ∈ S, ∑ e ∈ Finset.univ.filter (fun e ↦ g e = y), w e * g e :=
    Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).trans <|
      Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]; ring
  rw [h1, Finset.sum_fiberwise_of_maps_to (fun e _ ↦ hS e)]

private theorem discreteProb_comp_eq_sum_fiber {Ω α : Type*} [Fintype Ω]
    (P : Ω → ℝ) (f : Ω → α) (toReal : α → ℝ) (r : ℝ) (B : Ω → Prop)
    (S : Finset α) (hS : ∀ ω, f ω ∈ S) :
    discreteProb P (fun ω ↦ toReal (f ω) = r ∧ B ω) =
      ∑ y ∈ S.filter (fun y ↦ toReal y = r), discreteProb P (fun ω ↦ f ω = y ∧ B ω) := by
  classical
  rw [discreteProb_def, Finset.sum_filter]
  trans ∑ y ∈ S.filter (fun y ↦ toReal y = r),
      ∑ ω : Ω, if f ω = y ∧ B ω then P ω else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hB : B ω
    · by_cases hr : toReal (f ω) = r
      · have hmem : f ω ∈ S.filter (fun y ↦ toReal y = r) :=
          Finset.mem_filter.mpr ⟨hS ω, hr⟩
        rw [Finset.sum_eq_single (f ω)]
        · simp [hB, hr]
        · intro y _ hy
          simp [Ne.symm hy]
        · intro hnot
          exact absurd hmem hnot
      · simp only [hr, hB, and_true, ↓reduceIte]
        refine (Finset.sum_eq_zero fun y hy ↦ ?_).symm
        have hyr : toReal y = r := (Finset.mem_filter.mp hy).2
        have hne : f ω ≠ y := fun h ↦ hr (h ▸ hyr)
        simp [hne]
    · simp [hB]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [discreteProb_def, Finset.sum_filter]

private theorem isDistConsistent_comp_real {Ω U τ α : Type*} [Fintype Ω]
    (P : Ω → ℝ) (U_var : Ω → U) (T_var : Ω → τ) (Y_var : Ω → α) (Y_cf : τ → Ω → α)
    (toReal : α → ℝ)
    (hDC : IsDistConsistent P U_var T_var Y_var Y_cf) :
    IsDistConsistent P U_var T_var (fun ω ↦ toReal (Y_var ω)) (fun t ω ↦ toReal (Y_cf t ω)) := by
  classical
  rw [isDistConsistent_iff] at hDC ⊢
  intro u t r
  let S : Finset α := Finset.univ.image Y_var ∪ Finset.univ.image (Y_cf t)
  have hS_f : ∀ ω, Y_var ω ∈ S := fun ω ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω))
  have hS_cf : ∀ ω, Y_cf t ω ∈ S := fun ω ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω))
  rw [discreteCondProb_eq_div_discreteProb, discreteCondProb_eq_div_discreteProb,
    discreteProb_comp_eq_sum_fiber P (Y_cf t) toReal r (fun ω ↦ T_var ω = t ∧ U_var ω = u)
      S hS_cf,
    discreteProb_comp_eq_sum_fiber P Y_var toReal r (fun ω ↦ T_var ω = t ∧ U_var ω = u) S hS_f,
    Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy := hDC u t y
  rwa [discreteCondProb_eq_div_discreteProb, discreteCondProb_eq_div_discreteProb] at hy

private theorem isFeatureCondIndepGivenUnit_comp_real {Ω U χ τ α : Type*} [Fintype Ω]
    (P : Ω → ℝ) (U_var : Ω → U) (X_var : Ω → χ) (T_var : Ω → τ) (Y_var : Ω → α)
    (toReal : α → ℝ)
    (hCI : IsFeatureCondIndepGivenUnit P U_var X_var T_var Y_var) :
    IsFeatureCondIndepGivenUnit P U_var X_var T_var (fun ω ↦ toReal (Y_var ω)) := by
  classical
  rw [isFeatureCondIndepGivenUnit_iff] at hCI ⊢
  intro u x t r
  let S : Finset α := Finset.univ.image Y_var
  have hS : ∀ ω, Y_var ω ∈ S := fun ω ↦ Finset.mem_image_of_mem _ (Finset.mem_univ ω)
  have hL :
      discreteProb P (fun ω ↦ (X_var ω = x ∧ T_var ω = t ∧ toReal (Y_var ω) = r) ∧
        U_var ω = u) =
        ∑ y ∈ S.filter (fun y ↦ toReal y = r),
          discreteProb P (fun ω ↦ Y_var ω = y ∧ (X_var ω = x ∧ T_var ω = t ∧ U_var ω = u)) := by
    refine (discreteProb_congr P
      (A' := fun ω ↦ toReal (Y_var ω) = r ∧ (X_var ω = x ∧ T_var ω = t ∧ U_var ω = u))
      fun _ ↦ by tauto).trans ?_
    exact discreteProb_comp_eq_sum_fiber P Y_var toReal r
      (fun ω ↦ X_var ω = x ∧ T_var ω = t ∧ U_var ω = u) S hS
  have hR :
      discreteProb P (fun ω ↦ (T_var ω = t ∧ toReal (Y_var ω) = r) ∧ U_var ω = u) =
        ∑ y ∈ S.filter (fun y ↦ toReal y = r),
          discreteProb P (fun ω ↦ Y_var ω = y ∧ (T_var ω = t ∧ U_var ω = u)) := by
    refine (discreteProb_congr P
      (A' := fun ω ↦ toReal (Y_var ω) = r ∧ (T_var ω = t ∧ U_var ω = u))
      fun _ ↦ by tauto).trans ?_
    exact discreteProb_comp_eq_sum_fiber P Y_var toReal r
      (fun ω ↦ T_var ω = t ∧ U_var ω = u) S hS
  rw [discreteCondProb_eq_div_discreteProb, discreteCondProb_eq_div_discreteProb,
    discreteCondProb_eq_div_discreteProb, hL, hR, Finset.sum_div, Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy := hCI u x t y
  simp only [discreteCondProb_eq_div_discreteProb] at hy
  rw [discreteProb_congr P
      (A := fun ω ↦ (X_var ω = x ∧ T_var ω = t ∧ Y_var ω = y) ∧ U_var ω = u)
      (A' := fun ω ↦ Y_var ω = y ∧ (X_var ω = x ∧ T_var ω = t ∧ U_var ω = u))
      (fun _ ↦ by tauto),
    discreteProb_congr P
      (A := fun ω ↦ (T_var ω = t ∧ Y_var ω = y) ∧ U_var ω = u)
      (A' := fun ω ↦ Y_var ω = y ∧ (T_var ω = t ∧ U_var ω = u))
      (fun _ ↦ by tauto)] at hy
  exact hy

private theorem unit_cf_exp_eq_factual_cond_exp {U E τ : Type*}
    [Fintype U] [Fintype E] [DecidableEq τ]
    (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : ∑ e : E, P_E e = 1) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (T_fn : U → E → τ) (Y_fn : U → E → ℝ) (Ycf_fn : τ → U → E → ℝ)
    (hDC : IsDistConsistent (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ T_fn ω.1 ω.2.1) (fun ω ↦ Y_fn ω.1 ω.2.1) (fun t ω ↦ Ycf_fn t ω.1 ω.2.2))
    {u : U} {t : τ} (hu : P_U u ≠ 0)
    (htp : ∑ e ∈ Finset.univ.filter (fun e ↦ T_fn u e = t), P_E e ≠ 0) :
    ∑ e_cf : E, P_E e_cf * Ycf_fn t u e_cf =
      (∑ e : E, if T_fn u e = t then P_E e * Y_fn u e else 0) /
        ∑ e ∈ Finset.univ.filter (fun e ↦ T_fn u e = t), P_E e := by
  classical
  set pT := ∑ e ∈ Finset.univ.filter (fun e ↦ T_fn u e = t), P_E e
  have hpoint : ∀ y : ℝ, ∑ e_cf ∈ Finset.univ.filter (fun e_cf ↦ Ycf_fn t u e_cf = y), P_E e_cf =
      (∑ e ∈ Finset.univ.filter (fun e ↦ T_fn u e = t ∧ Y_fn u e = y), P_E e) / pT := fun y ↦ by
    have hdc_y := (isDistConsistent_iff.mp hDC) u t y
    simp only [discreteCondProb_eq_div_discreteProb] at hdc_y
    have hnum_f : discreteProb (discoJointPMF P_U P_noise)
        (fun ω ↦ Y_fn ω.1 ω.2.1 = y ∧ (T_fn ω.1 ω.2.1 = t ∧ ω.1 = u)) =
        P_U u * ∑ e ∈ Finset.univ.filter (fun e ↦ T_fn u e = t ∧ Y_fn u e = y), P_E e :=
      (discreteProb_congr _ (A' := fun ω ↦ (T_fn ω.1 ω.2.1 = t ∧ Y_fn ω.1 ω.2.1 = y) ∧ ω.1 = u)
        fun _ ↦ by tauto).trans <| discoJointPMF_prob_factual_unit P_U hPE hIndep
          (fun u' e ↦ T_fn u' e = t ∧ Y_fn u' e = y) u
    rw [discoJointPMF_prob_cf_factual_unit P_U hIndep
        (fun u' e_cf ↦ Ycf_fn t u' e_cf = y) (fun u' e ↦ T_fn u' e = t) u, hnum_f,
      discoJointPMF_prob_factual_unit P_U hPE hIndep (fun u' e ↦ T_fn u' e = t) u,
      mul_div_cancel_left₀ _ (mul_ne_zero hu htp), mul_div_mul_left _ _ hu] at hdc_y
    exact hdc_y
  let S := Finset.univ.image (fun e_cf ↦ Ycf_fn t u e_cf) ∪ Finset.univ.image (fun e ↦ Y_fn u e)
  have hS_cf : ∀ e_cf, Ycf_fn t u e_cf ∈ S := fun e_cf ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e_cf))
  have hS_f : ∀ e, Y_fn u e ∈ S := fun e ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  rw [← sum_fiberwise_real S (fun e_cf ↦ Ycf_fn t u e_cf) P_E hS_cf]
  have hstep : (∑ y ∈ S, y * ∑ e_cf ∈ Finset.univ.filter (fun e ↦ Ycf_fn t u e = y), P_E e_cf) =
      (∑ y ∈ S, y * ∑ e ∈ Finset.univ.filter (fun e ↦ Y_fn u e = y),
        if T_fn u e = t then P_E e else 0) / pT := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hpoint y, mul_div_assoc]; congr 2; rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ ↦ by
      by_cases ht : T_fn u e = t <;> by_cases hy : Y_fn u e = y <;> simp [ht, hy]
  rw [hstep, sum_fiberwise_real S (fun e ↦ Y_fn u e) (fun e ↦ if T_fn u e = t then P_E e else 0)
    hS_f]
  congr 1; exact Finset.sum_congr rfl fun e _ ↦ by by_cases ht : T_fn u e = t <;> simp [ht]

private theorem unit_feat_condIndep_pointwise {U E χ τ α : Type*}
    [Fintype U] [Fintype E] [DecidableEq χ] [DecidableEq τ] [DecidableEq α]
    (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : ∑ e : E, P_E e = 1) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (X_fn : U → E → χ) (T_fn : U → E → τ) (Y_fn : U → E → α)
    (hCI : IsFeatureCondIndepGivenUnit (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ X_fn ω.1 ω.2.1) (fun ω ↦ T_fn ω.1 ω.2.1) (fun ω ↦ Y_fn ω.1 ω.2.1))
    {u : U} (hu : P_U u ≠ 0) (x : χ) (t : τ) (y : α) :
    ∑ e ∈ Finset.univ.filter (fun e ↦ X_fn u e = x ∧ T_fn u e = t ∧ Y_fn u e = y), P_E e =
      (∑ e ∈ Finset.univ.filter (fun e ↦ X_fn u e = x), P_E e) *
        ∑ e ∈ Finset.univ.filter (fun e ↦ T_fn u e = t ∧ Y_fn u e = y), P_E e := by
  have h := (isFeatureCondIndepGivenUnit_iff.mp hCI) u x t y
  simp only [discreteCondProb_eq_div_discreteProb] at h
  rw [discoJointPMF_prob_unit P_U hPE hIndep u,
    discoJointPMF_prob_factual_unit P_U hPE hIndep
      (fun u' e ↦ X_fn u' e = x ∧ T_fn u' e = t ∧ Y_fn u' e = y) u,
    discoJointPMF_prob_factual_unit P_U hPE hIndep (fun u' e ↦ X_fn u' e = x) u,
    discoJointPMF_prob_factual_unit P_U hPE hIndep (fun u' e ↦ T_fn u' e = t ∧ Y_fn u' e = y) u,
    mul_div_cancel_left₀ _ hu, mul_div_cancel_left₀ _ hu, mul_div_cancel_left₀ _ hu] at h
  exact h

private theorem unit_feat_mul_trt_out_sum_eq {U E χ τ : Type*}
    [Fintype U] [Fintype E] [DecidableEq χ] [DecidableEq τ]
    (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : ∑ e : E, P_E e = 1) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (X_fn : U → E → χ) (T_fn : U → E → τ) (Y_fn : U → E → ℝ)
    (hCI : IsFeatureCondIndepGivenUnit (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ X_fn ω.1 ω.2.1) (fun ω ↦ T_fn ω.1 ω.2.1) (fun ω ↦ Y_fn ω.1 ω.2.1))
    {u : U} (hu : P_U u ≠ 0) (x : χ) (t : τ) :
    (∑ e ∈ Finset.univ.filter (fun e ↦ X_fn u e = x), P_E e) *
        (∑ e : E, if T_fn u e = t then P_E e * Y_fn u e else 0) =
      ∑ e : E, if T_fn u e = t ∧ X_fn u e = x then P_E e * Y_fn u e else 0 := by
  classical
  let S : Finset ℝ := Finset.univ.image (fun e ↦ Y_fn u e)
  have hS : ∀ e, Y_fn u e ∈ S := fun e ↦ Finset.mem_image_of_mem _ (Finset.mem_univ e)
  have hfib : ∀ (q : E → Prop) [DecidablePred q],
      (∑ e : E, if q e then P_E e * Y_fn u e else 0) =
        ∑ y ∈ S, y * ∑ e ∈ Finset.univ.filter (fun e ↦ q e ∧ Y_fn u e = y), P_E e := fun q _ ↦ by
    have hmul : (∑ e : E, if q e then P_E e * Y_fn u e else 0) =
        ∑ e : E, (if q e then P_E e else 0) * Y_fn u e :=
      Finset.sum_congr rfl fun e _ ↦ by by_cases hq : q e <;> simp [hq]
    rw [hmul, ← sum_fiberwise_real S (fun e ↦ Y_fn u e) (fun e ↦ if q e then P_E e else 0) hS]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; congr 1; rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun e _ ↦ by
      by_cases hq : q e <;> by_cases hy : Y_fn u e = y <;> simp [hq, hy]
  rw [hfib (fun e ↦ T_fn u e = t), hfib (fun e ↦ T_fn u e = t ∧ X_fn u e = x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have heq : Finset.univ.filter (fun e ↦ (T_fn u e = t ∧ X_fn u e = x) ∧ Y_fn u e = y) =
      Finset.univ.filter (fun e ↦ X_fn u e = x ∧ T_fn u e = t ∧ Y_fn u e = y) := by
    ext e; simp [and_assoc, and_left_comm]
  rw [heq, unit_feat_condIndep_pointwise P_U hPE hIndep X_fn T_fn Y_fn hCI hu x t y]; ring

private theorem condExp_counterfactual_given_feature_aux {U E χ τ α : Type*}
    [Fintype U] [Fintype E] [DecidableEq χ] [DecidableEq τ]
    (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : ∑ e : E, P_E e = 1) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (X_fn : U → E → χ) (T_fn : U → E → τ) (Y_fn : U → E → α) (Ycf_fn : τ → U → E → α)
    (toReal : α → ℝ)
    (hDC : IsDistConsistent (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ T_fn ω.1 ω.2.1) (fun ω ↦ Y_fn ω.1 ω.2.1) (fun t ω ↦ Ycf_fn t ω.1 ω.2.2))
    (hCI : IsFeatureCondIndepGivenUnit (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ X_fn ω.1 ω.2.1) (fun ω ↦ T_fn ω.1 ω.2.1) (fun ω ↦ Y_fn ω.1 ω.2.1))
    (x' : χ) (t' : τ)
    (hpos : ∀ u : U, P_U u ≠ 0 → 0 < discreteCondProb (discoJointPMF P_U P_noise)
      (fun ω ↦ T_fn ω.1 ω.2.1 = t') (fun ω ↦ ω.1 = u))
    (hX : discreteProb (discoJointPMF P_U P_noise) (fun ω ↦ X_fn ω.1 ω.2.1 = x') ≠ 0) :
    discreteCondExp (discoJointPMF P_U P_noise)
        (fun ω ↦ toReal (Ycf_fn t' ω.1 ω.2.2)) (fun ω ↦ X_fn ω.1 ω.2.1 = x') =
      discreteExp (discoJointPMF P_U P_noise) (fun ω ↦
        (if T_fn ω.1 ω.2.1 = t' ∧ X_fn ω.1 ω.2.1 = x' then toReal (Y_fn ω.1 ω.2.1) else 0) /
          (discreteCondProb (discoJointPMF P_U P_noise)
              (fun ω' ↦ T_fn ω'.1 ω'.2.1 = t') (fun ω' ↦ ω'.1 = ω.1) *
            discreteProb (discoJointPMF P_U P_noise) (fun ω' ↦ X_fn ω'.1 ω'.2.1 = x'))) := by
  classical
  have hDC_real := isDistConsistent_comp_real (discoJointPMF P_U P_noise) Prod.fst
    (fun ω ↦ T_fn ω.1 ω.2.1) (fun ω ↦ Y_fn ω.1 ω.2.1) (fun t ω ↦ Ycf_fn t ω.1 ω.2.2)
    toReal hDC
  have hCI_real := isFeatureCondIndepGivenUnit_comp_real (discoJointPMF P_U P_noise) Prod.fst
    (fun ω ↦ X_fn ω.1 ω.2.1) (fun ω ↦ T_fn ω.1 ω.2.1) (fun ω ↦ Y_fn ω.1 ω.2.1) toReal hCI
  set P := discoJointPMF P_U P_noise
  set PX := discreteProb P (fun ω ↦ X_fn ω.1 ω.2.1 = x')
  rw [discreteCondExp_def, ← discreteProb_def P]
  change (∑ ω ∈ Finset.univ.filter (fun ω ↦ X_fn ω.1 ω.2.1 = x'),
      P ω * toReal (Ycf_fn t' ω.1 ω.2.2)) / PX = _
  rw [div_eq_iff hX, discreteExp_def, Finset.sum_mul, Finset.sum_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : P_U u = 0
  · simp [P, discoJointPMF_apply, hu]
  · have hcond : discreteCondProb P (fun ω' ↦ T_fn ω'.1 ω'.2.1 = t') (fun ω' ↦ ω'.1 = u) =
        ∑ e ∈ Finset.univ.filter (fun e ↦ T_fn u e = t'), P_E e := by
      rw [discreteCondProb_eq_div_discreteProb, discoJointPMF_prob_unit P_U hPE hIndep u,
        discoJointPMF_prob_factual_unit P_U hPE hIndep (fun u' e ↦ T_fn u' e = t') u,
        mul_div_cancel_left₀ _ hu]
    have htp : ∑ e ∈ Finset.univ.filter (fun e ↦ T_fn u e = t'), P_E e ≠ 0 := by
      have hp := hpos u hu; rw [hcond] at hp; exact ne_of_gt hp
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hL : (∑ e : E, ∑ e_cf : E,
          if X_fn u e = x' then P (u, (e, e_cf)) * toReal (Ycf_fn t' u e_cf) else 0) =
        P_U u * ((∑ e ∈ Finset.univ.filter (fun e ↦ X_fn u e = x'), P_E e) *
          ∑ e_cf : E, P_E e_cf * toReal (Ycf_fn t' u e_cf)) := by
      rw [Finset.sum_filter, sum_univ_mul_sum_univ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e_cf _ ↦ ?_
      simp only [P, discoJointPMF_apply, isIndepCounterfactualNoise_iff.mp hIndep]
      by_cases hx : X_fn u e = x'
      · simp only [hx, ↓reduceIte]; ring
      · simp [hx]
    have hR : (∑ e : E, ∑ e_cf : E, P (u, (e, e_cf)) *
          ((if T_fn u e = t' ∧ X_fn u e = x' then toReal (Y_fn u e) else 0) /
            (discreteCondProb P (fun ω' ↦ T_fn ω'.1 ω'.2.1 = t') (fun ω' ↦ ω'.1 = u) * PX)) *
            PX) =
        P_U u * (((∑ e : E,
            if T_fn u e = t' ∧ X_fn u e = x' then P_E e * toReal (Y_fn u e) else 0) /
          ∑ e ∈ Finset.univ.filter (fun e ↦ T_fn u e = t'), P_E e) * ∑ e_cf : E, P_E e_cf) := by
      rw [Finset.sum_div, sum_univ_mul_sum_univ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e_cf _ ↦ ?_
      simp only [hcond, P, discoJointPMF_apply, isIndepCounterfactualNoise_iff.mp hIndep]
      by_cases htx : T_fn u e = t' ∧ X_fn u e = x'
      · simp only [htx, and_self, ↓reduceIte]; field_simp [htp, hX]
      · simp [htx]
    rw [hL, hR, hPE, mul_one,
      unit_cf_exp_eq_factual_cond_exp P_U hPE hIndep T_fn (fun u e ↦ toReal (Y_fn u e))
        (fun t₀ u e_cf ↦ toReal (Ycf_fn t₀ u e_cf)) hDC_real hu htp, ← mul_div_assoc,
      unit_feat_mul_trt_out_sum_eq P_U hPE hIndep X_fn T_fn
        (fun u e ↦ toReal (Y_fn u e)) hCI_real hu x' t']

private theorem condExp_counterfactual_given_trace_aux {U E χ τ α : Type*}
    [Fintype U] [Fintype E] [DecidableEq χ] [DecidableEq τ]
    {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPU : ∀ u, 0 ≤ P_U u) (hPE : IsProbDist P_E) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (X_fn : U → E → χ) (T_fn : U → E → τ) (Y_fn : U → E → α) (Ycf_fn : τ → U → E → α)
    (toReal : α → ℝ)
    (hDC : IsDistConsistent (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ T_fn ω.1 ω.2.1) (fun ω ↦ Y_fn ω.1 ω.2.1) (fun t₀ ω ↦ Ycf_fn t₀ ω.1 ω.2.2))
    (hCI : IsFeatureCondIndepGivenUnit (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ X_fn ω.1 ω.2.1) (fun ω ↦ T_fn ω.1 ω.2.1) (fun ω ↦ Y_fn ω.1 ω.2.1))
    (x : χ) (t : τ) (y : α)
    (hTrace : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ X_fn ω.1 ω.2.1 = x ∧ T_fn ω.1 ω.2.1 = t ∧ Y_fn ω.1 ω.2.1 = y) ≠ 0) :
    discreteCondExp (discoJointPMF P_U P_noise) (fun ω ↦ toReal (Ycf_fn t ω.1 ω.2.2))
        (fun ω ↦ X_fn ω.1 ω.2.1 = x ∧ T_fn ω.1 ω.2.1 = t ∧ Y_fn ω.1 ω.2.1 = y) =
      discreteExp (discoJointPMF P_U P_noise) (fun ω ↦
        ((if T_fn ω.1 ω.2.1 = t ∧ X_fn ω.1 ω.2.1 = x then toReal (Y_fn ω.1 ω.2.1) else 0) /
          discreteProb (discoJointPMF P_U P_noise)
            (fun ω' ↦ T_fn ω'.1 ω'.2.1 = t ∧ X_fn ω'.1 ω'.2.1 = x)) *
        (discreteCondProb (discoJointPMF P_U P_noise) (fun ω' ↦ Y_fn ω'.1 ω'.2.1 = y)
            (fun ω' ↦ T_fn ω'.1 ω'.2.1 = t ∧ ω'.1 = ω.1) /
          discreteCondProb (discoJointPMF P_U P_noise) (fun ω' ↦ Y_fn ω'.1 ω'.2.1 = y)
            (fun ω' ↦ T_fn ω'.1 ω'.2.1 = t ∧ X_fn ω'.1 ω'.2.1 = x))) := by
  classical
  have hDC_real := isDistConsistent_comp_real (discoJointPMF P_U P_noise) Prod.fst
    (fun ω ↦ T_fn ω.1 ω.2.1) (fun ω ↦ Y_fn ω.1 ω.2.1) (fun t₀ ω ↦ Ycf_fn t₀ ω.1 ω.2.2)
    toReal hDC
  have hCI_real := isFeatureCondIndepGivenUnit_comp_real (discoJointPMF P_U P_noise) Prod.fst
    (fun ω ↦ X_fn ω.1 ω.2.1) (fun ω ↦ T_fn ω.1 ω.2.1) (fun ω ↦ Y_fn ω.1 ω.2.1) toReal hCI
  set P := discoJointPMF P_U P_noise
  set P_XTY := discreteProb P (fun ω ↦ X_fn ω.1 ω.2.1 = x ∧ T_fn ω.1 ω.2.1 = t ∧ Y_fn ω.1 ω.2.1 = y)
  set P_TX := discreteProb P (fun ω ↦ T_fn ω.1 ω.2.1 = t ∧ X_fn ω.1 ω.2.1 = x)
  have hP_nonneg : ∀ ω, 0 ≤ P ω := fun ω ↦ by
    dsimp only [P]; rw [discoJointPMF_apply, isIndepCounterfactualNoise_iff.mp hIndep]
    exact mul_nonneg (hPU ω.1) (mul_nonneg (hPE.nonneg ω.2.1) (hPE.nonneg ω.2.2))
  have hXTY_le_TX : P_XTY ≤ P_TX := by
    dsimp only [P_XTY, P_TX]; rw [discreteProb_def, discreteProb_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ ?_) (fun ω _ _ ↦ hP_nonneg ω)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact ⟨hω.2.1, hω.1⟩
  have hPTX : P_TX ≠ 0 := by
    have h0 : 0 ≤ P_XTY := by
      dsimp only [P_XTY]; rw [discreteProb_def]; exact Finset.sum_nonneg fun ω _ ↦ hP_nonneg ω
    exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne h0 hTrace.symm) hXTY_le_TX)
  have hCondYX : discreteCondProb P (fun ω' ↦ Y_fn ω'.1 ω'.2.1 = y)
      (fun ω' ↦ T_fn ω'.1 ω'.2.1 = t ∧ X_fn ω'.1 ω'.2.1 = x) = P_XTY / P_TX := by
    rw [discreteCondProb_eq_div_discreteProb]; congr 1; exact discreteProb_congr P fun _ ↦ by tauto
  rw [discreteCondExp_def, ← discreteProb_def P]
  change (∑ ω ∈ Finset.univ.filter
      (fun ω ↦ X_fn ω.1 ω.2.1 = x ∧ T_fn ω.1 ω.2.1 = t ∧ Y_fn ω.1 ω.2.1 = y),
      P ω * toReal (Ycf_fn t ω.1 ω.2.2)) / P_XTY = _
  rw [div_eq_iff hTrace, discreteExp_def, Finset.sum_mul, Finset.sum_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : P_U u = 0
  · simp [P, discoJointPMF_apply, hu]
  · set pT := ∑ e ∈ Finset.univ.filter (fun e ↦ T_fn u e = t), P_E e
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    by_cases hpT : pT = 0
    · have he_zero : ∀ e : E, T_fn u e = t → P_E e = 0 := fun e he ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ hPE.nonneg e)).mp hpT e
          (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)
      have hL0 : (∑ e : E, ∑ e_cf : E,
          if X_fn u e = x ∧ T_fn u e = t ∧ Y_fn u e = y then
            P (u, (e, e_cf)) * toReal (Ycf_fn t u e_cf) else 0) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          by_cases hc : X_fn u e = x ∧ T_fn u e = t ∧ Y_fn u e = y
          · simp [hc, P, discoJointPMF_apply, isIndepCounterfactualNoise_iff.mp hIndep,
              he_zero e hc.2.1]
          · simp [hc]
      have hR0 : (∑ e : E, ∑ e_cf : E, P (u, (e, e_cf)) *
            (((if T_fn u e = t ∧ X_fn u e = x then toReal (Y_fn u e) else 0) / P_TX) *
              (discreteCondProb P (fun ω' ↦ Y_fn ω'.1 ω'.2.1 = y)
                  (fun ω' ↦ T_fn ω'.1 ω'.2.1 = t ∧ ω'.1 = u) /
                discreteCondProb P (fun ω' ↦ Y_fn ω'.1 ω'.2.1 = y)
                  (fun ω' ↦ T_fn ω'.1 ω'.2.1 = t ∧ X_fn ω'.1 ω'.2.1 = x))) * P_XTY) = 0 :=
        Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          by_cases htx : T_fn u e = t ∧ X_fn u e = x
          · simp [htx, P, discoJointPMF_apply, isIndepCounterfactualNoise_iff.mp hIndep,
              he_zero e htx.1]
          · simp [htx]
      rw [hL0, hR0]
    · set pTY := ∑ e ∈ Finset.univ.filter (fun e ↦ T_fn u e = t ∧ Y_fn u e = y), P_E e
      have hcondYu : discreteCondProb P (fun ω' ↦ Y_fn ω'.1 ω'.2.1 = y)
          (fun ω' ↦ T_fn ω'.1 ω'.2.1 = t ∧ ω'.1 = u) = pTY / pT := by
        dsimp only [P]; rw [discreteCondProb_eq_div_discreteProb]
        have hnum : discreteProb (discoJointPMF P_U P_noise)
            (fun ω' ↦ Y_fn ω'.1 ω'.2.1 = y ∧ (T_fn ω'.1 ω'.2.1 = t ∧ ω'.1 = u)) = P_U u * pTY :=
          (discreteProb_congr _
            (A' := fun ω' ↦ (T_fn ω'.1 ω'.2.1 = t ∧ Y_fn ω'.1 ω'.2.1 = y) ∧ ω'.1 = u)
            fun _ ↦ by tauto).trans <|
            discoJointPMF_prob_factual_unit P_U hPE.sum_eq_one hIndep
              (fun u' e ↦ T_fn u' e = t ∧ Y_fn u' e = y) u
        rw [hnum, discoJointPMF_prob_factual_unit P_U hPE.sum_eq_one hIndep
          (fun u' e ↦ T_fn u' e = t) u, mul_div_mul_left _ _ hu]
      have hL : (∑ e : E, ∑ e_cf : E,
          if X_fn u e = x ∧ T_fn u e = t ∧ Y_fn u e = y then
            P (u, (e, e_cf)) * toReal (Ycf_fn t u e_cf) else 0) =
          P_U u * ((∑ e ∈ Finset.univ.filter
              (fun e ↦ X_fn u e = x ∧ T_fn u e = t ∧ Y_fn u e = y), P_E e) *
            ∑ e_cf : E, P_E e_cf * toReal (Ycf_fn t u e_cf)) := by
        rw [Finset.sum_filter, sum_univ_mul_sum_univ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e_cf _ ↦ ?_
        simp only [P, discoJointPMF_apply, isIndepCounterfactualNoise_iff.mp hIndep]
        by_cases hc : X_fn u e = x ∧ T_fn u e = t ∧ Y_fn u e = y
        · simp only [hc, and_self, ↓reduceIte]; ring
        · simp [hc]
      have hR : (∑ e : E, ∑ e_cf : E, P (u, (e, e_cf)) *
            (((if T_fn u e = t ∧ X_fn u e = x then toReal (Y_fn u e) else 0) / P_TX) *
              (discreteCondProb P (fun ω' ↦ Y_fn ω'.1 ω'.2.1 = y)
                  (fun ω' ↦ T_fn ω'.1 ω'.2.1 = t ∧ ω'.1 = u) /
                discreteCondProb P (fun ω' ↦ Y_fn ω'.1 ω'.2.1 = y)
                  (fun ω' ↦ T_fn ω'.1 ω'.2.1 = t ∧ X_fn ω'.1 ω'.2.1 = x))) * P_XTY) =
          P_U u * ((pTY / pT) * ((∑ e : E,
            if T_fn u e = t ∧ X_fn u e = x then P_E e * toReal (Y_fn u e) else 0) *
            ∑ e_cf : E, P_E e_cf)) := by
        rw [sum_univ_mul_sum_univ, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e_cf _ ↦ ?_
        simp only [hCondYX, hcondYu, P, discoJointPMF_apply,
          isIndepCounterfactualNoise_iff.mp hIndep]
        by_cases htx : T_fn u e = t ∧ X_fn u e = x
        · simp only [htx, and_self, ↓reduceIte]; field_simp [hPTX, hTrace, hpT]
        · simp [htx]
      rw [hL, hR, hPE.sum_eq_one, mul_one,
        unit_feat_condIndep_pointwise P_U hPE.sum_eq_one hIndep X_fn T_fn Y_fn hCI hu x t y,
        unit_cf_exp_eq_factual_cond_exp P_U hPE.sum_eq_one hIndep T_fn
          (fun u e ↦ toReal (Y_fn u e)) (fun t₀ u e_cf ↦ toReal (Ycf_fn t₀ u e_cf))
          hDC_real hu hpT]
      have hfeat_sum :=
        unit_feat_mul_trt_out_sum_eq P_U hPE.sum_eq_one hIndep X_fn T_fn
          (fun u e ↦ toReal (Y_fn u e)) hCI_real hu x t
      change P_U u * ((∑ e ∈ Finset.univ.filter (fun e ↦ X_fn u e = x), P_E e) * pTY *
          ((∑ e : E, if T_fn u e = t then P_E e * toReal (Y_fn u e) else 0) / pT)) =
        P_U u * ((pTY / pT) *
          ∑ e : E, if T_fn u e = t ∧ X_fn u e = x then P_E e * toReal (Y_fn u e) else 0)
      rw [← hfeat_sum]; ring

private theorem prod3_filter_all {E_X E_T E_Y : Type*} [Fintype E_X] [Fintype E_T] [Fintype E_Y]
    (P_EX : E_X → ℝ) (P_ET : E_T → ℝ) (P_EY : E_Y → ℝ)
    (pX : E_X → Prop) [DecidablePred pX] (pTY : E_T × E_Y → Prop) [DecidablePred pTY] :
    ∑ e ∈ (Finset.univ : Finset (E_X × E_T × E_Y)).filter (fun e ↦ pX e.1 ∧ pTY e.2),
        P_EX e.1 * P_ET e.2.1 * P_EY e.2.2 =
      (∑ eX ∈ Finset.univ.filter pX, P_EX eX) *
        ∑ p ∈ (Finset.univ : Finset (E_T × E_Y)).filter pTY, P_ET p.1 * P_EY p.2 := by
  simp_rw [mul_assoc]; exact prod2_filter_all P_EX (fun p ↦ P_ET p.1 * P_EY p.2) pX pTY

private theorem prod3_filter_fst {E_X E_T E_Y : Type*} [Fintype E_X] [Fintype E_T] [Fintype E_Y]
    {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ} (hET : ∑ eT : E_T, P_ET eT = 1)
    (hEY : ∑ eY : E_Y, P_EY eY = 1) (pX : E_X → Prop) [DecidablePred pX] :
    ∑ e ∈ (Finset.univ : Finset (E_X × E_T × E_Y)).filter (fun e ↦ pX e.1),
        P_EX e.1 * P_ET e.2.1 * P_EY e.2.2 = ∑ eX ∈ Finset.univ.filter pX, P_EX eX := by
  simp_rw [mul_assoc]; exact prod2_filter_fst (sum_prod2_pmf hET hEY) pX

private theorem prod3_filter_snd {E_X E_T E_Y : Type*} [Fintype E_X] [Fintype E_T] [Fintype E_Y]
    {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ} (hEX : ∑ eX : E_X, P_EX eX = 1)
    (hEY : ∑ eY : E_Y, P_EY eY = 1) (pT : E_T → Prop) [DecidablePred pT] :
    ∑ e ∈ (Finset.univ : Finset (E_X × E_T × E_Y)).filter (fun e ↦ pT e.2.1),
        P_EX e.1 * P_ET e.2.1 * P_EY e.2.2 = ∑ eT ∈ Finset.univ.filter pT, P_ET eT := by
  simp_rw [mul_assoc]; exact (prod2_filter_snd (P₂ := fun p : E_T × E_Y ↦ P_ET p.1 * P_EY p.2)
    hEX (fun p ↦ pT p.1)).trans (prod2_filter_fst hEY pT)

private theorem prod3_filter_thd {E_X E_T E_Y : Type*} [Fintype E_X] [Fintype E_T] [Fintype E_Y]
    {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ} (hEX : ∑ eX : E_X, P_EX eX = 1)
    (hET : ∑ eT : E_T, P_ET eT = 1) (pY : E_Y → Prop) [DecidablePred pY] :
    ∑ e ∈ (Finset.univ : Finset (E_X × E_T × E_Y)).filter (fun e ↦ pY e.2.2),
        P_EX e.1 * P_ET e.2.1 * P_EY e.2.2 = ∑ eY ∈ Finset.univ.filter pY, P_EY eY := by
  simp_rw [mul_assoc]; exact (prod2_filter_snd (P₂ := fun p : E_T × E_Y ↦ P_ET p.1 * P_EY p.2)
    hEX (fun p ↦ pY p.2)).trans (prod2_filter_snd hET pY)

private theorem sum_prod3_pmf {E_X E_T E_Y : Type*} [Fintype E_X] [Fintype E_T] [Fintype E_Y]
    {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ} (hEX : ∑ eX : E_X, P_EX eX = 1)
    (hET : ∑ eT : E_T, P_ET eT = 1) (hEY : ∑ eY : E_Y, P_EY eY = 1) :
    ∑ e : E_X × E_T × E_Y, P_EX e.1 * P_ET e.2.1 * P_EY e.2.2 = 1 := by
  simp_rw [mul_assoc]; exact sum_prod2_pmf hEX (sum_prod2_pmf hET hEY)

private theorem isProbDist_prod3 {E_X E_T E_Y : Type*} [Fintype E_X] [Fintype E_T] [Fintype E_Y]
    {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ}
    (hEX : IsProbDist P_EX) (hET : IsProbDist P_ET) (hEY : IsProbDist P_EY) :
    IsProbDist (fun e : E_X × E_T × E_Y ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2) :=
  isProbDist_iff.mpr ⟨fun e ↦ mul_nonneg (mul_nonneg (hEX.nonneg e.1) (hET.nonneg e.2.1))
    (hEY.nonneg e.2.2), sum_prod3_pmf hEX.sum_eq_one hET.sum_eq_one hEY.sum_eq_one⟩

/-! ### General `DiscoSCM` Feature- and Trace-Conditioned Identification (Theorems 7–8) -/

/-- Feature-conditioned counterfactual expectation identification for a general `DiscoSCM`:
under counterfactual-noise independence (`IsIndepCounterfactualNoise`), distribution-consistency
(`IsDistConsistent`), and conditional independence $X \perp\!\!\!\perp (T, Y) \mid U$
(`IsFeatureCondIndepGivenUnit`),
$\mathbb{E}[Y(t') \mid X = x'] =
\mathbb{E}[Y \mathbf{1}_{T = t', X = x'} / (P(T = t' \mid U) P(X = x'))]$. -/
theorem DiscoSCM.condExp_counterfactual_given_feature_eq_ipw
    {ι : Type*} {Val : ι → Type*} {U E : Type*} [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : ∑ e : E, P_E e = 1) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (x_idx t_idx y_idx : ι) [DecidableEq (Val x_idx)] [DecidableEq (Val t_idx)]
    (toReal : Val y_idx → ℝ) (t_cf : Val t_idx → ∀ i, Val i)
    (hDC : IsDistConsistent (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 t_idx) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx)
      (fun t₀ ω ↦ M.counterfactualOutcome {t_idx} (t_cf t₀) ω.1 ω.2.2 y_idx))
    (hCI : IsFeatureCondIndepGivenUnit (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx) (fun ω ↦ M.sol ω.1 ω.2.1 t_idx)
      (fun ω ↦ M.sol ω.1 ω.2.1 y_idx))
    (x' : Val x_idx) (t' : Val t_idx)
    (hpos : ∀ u : U, P_U u ≠ 0 → 0 < discreteCondProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 t_idx = t') (fun ω ↦ ω.1 = u))
    (hX : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x') ≠ 0) :
    let P := discoJointPMF P_U P_noise
    discreteCondExp P
        (fun ω ↦ toReal (M.counterfactualOutcome {t_idx} (t_cf t') ω.1 ω.2.2 y_idx))
        (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x') =
      discreteExp P (fun ω ↦
        (if M.sol ω.1 ω.2.1 t_idx = t' ∧ M.sol ω.1 ω.2.1 x_idx = x'
          then toReal (M.sol ω.1 ω.2.1 y_idx) else 0) /
          (discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 t_idx = t')
              (fun ω' ↦ ω'.1 = ω.1) *
            discreteProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 x_idx = x'))) :=
  condExp_counterfactual_given_feature_aux P_U hPE hIndep
    (fun u e ↦ M.sol u e x_idx) (fun u e ↦ M.sol u e t_idx) (fun u e ↦ M.sol u e y_idx)
    (fun t₀ u e_cf ↦ M.counterfactualOutcome {t_idx} (t_cf t₀) u e_cf y_idx) toReal
    hDC hCI x' t' hpos hX

/-- `IsProbDist` specialization of `DiscoSCM.condExp_counterfactual_given_feature_eq_ipw`. -/
theorem DiscoSCM.condExp_counterfactual_given_feature_eq_ipw_of_isProbDist
    {ι : Type*} {Val : ι → Type*} {U E : Type*} [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : IsProbDist P_E) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (x_idx t_idx y_idx : ι) [DecidableEq (Val x_idx)] [DecidableEq (Val t_idx)]
    (toReal : Val y_idx → ℝ) (t_cf : Val t_idx → ∀ i, Val i)
    (hDC : IsDistConsistent (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 t_idx) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx)
      (fun t₀ ω ↦ M.counterfactualOutcome {t_idx} (t_cf t₀) ω.1 ω.2.2 y_idx))
    (hCI : IsFeatureCondIndepGivenUnit (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx) (fun ω ↦ M.sol ω.1 ω.2.1 t_idx)
      (fun ω ↦ M.sol ω.1 ω.2.1 y_idx))
    (x' : Val x_idx) (t' : Val t_idx)
    (hpos : ∀ u : U, P_U u ≠ 0 → 0 < discreteCondProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 t_idx = t') (fun ω ↦ ω.1 = u))
    (hX : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x') ≠ 0) :
    let P := discoJointPMF P_U P_noise
    discreteCondExp P
        (fun ω ↦ toReal (M.counterfactualOutcome {t_idx} (t_cf t') ω.1 ω.2.2 y_idx))
        (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x') =
      discreteExp P (fun ω ↦
        (if M.sol ω.1 ω.2.1 t_idx = t' ∧ M.sol ω.1 ω.2.1 x_idx = x'
          then toReal (M.sol ω.1 ω.2.1 y_idx) else 0) /
          (discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 t_idx = t')
              (fun ω' ↦ ω'.1 = ω.1) *
            discreteProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 x_idx = x'))) :=
  M.condExp_counterfactual_given_feature_eq_ipw P_U hPE.sum_eq_one hIndep x_idx t_idx y_idx
    toReal t_cf hDC hCI x' t' hpos hX

/-- Feature-conditioned counterfactual expectation identification for an arbitrary
three-variable `DiscoSCM` on `FeatureTrtOutVar` with real outcome under
`IsProbDist P_E`, `IsIndepCounterfactualNoise`, `IsDistConsistent`, and
`IsFeatureCondIndepGivenUnit`. -/
theorem DiscoSCM.condExp_counterfactual_given_feature_eq_ipw_featureTrtOut
    {U E : Type*} {χ τ : Type} [Fintype U] [Fintype E] [DecidableEq χ] [DecidableEq τ]
    (M : DiscoSCM FeatureTrtOutVar (FeatureTrtOutVar.Val χ τ ℝ) U E)
    (P_U : U → ℝ) {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPE : IsProbDist P_E) (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (x' : χ) (t' : τ)
    (hDC : IsDistConsistent (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 .trt) (fun ω ↦ M.sol ω.1 ω.2.1 .out)
      (fun t₀ ω ↦
        M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal x' t₀ 0) ω.1 ω.2.2 .out))
    (hCI : IsFeatureCondIndepGivenUnit (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 .feat) (fun ω ↦ M.sol ω.1 ω.2.1 .trt)
      (fun ω ↦ M.sol ω.1 ω.2.1 .out))
    (hpos : ∀ u : U, P_U u ≠ 0 → 0 < discreteCondProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 .trt = t') (fun ω ↦ ω.1 = u))
    (hX : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 .feat = x') ≠ 0) :
    let P := discoJointPMF P_U P_noise
    discreteCondExp P
      (fun ω ↦ M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal x' t' 0) ω.1 ω.2.2 .out)
      (fun ω ↦ M.sol ω.1 ω.2.1 .feat = x') =
    discreteExp P (fun ω ↦
      (if M.sol ω.1 ω.2.1 .trt = t' ∧ M.sol ω.1 ω.2.1 .feat = x' then
        M.sol ω.1 ω.2.1 .out else 0) /
        (discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t') (fun ω' ↦ ω'.1 = ω.1) *
          discreteProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .feat = x'))) :=
  M.condExp_counterfactual_given_feature_eq_ipw_of_isProbDist P_U hPE hIndep
    .feat .trt .out id (fun t₀ ↦ FeatureTrtOutVar.mkVal x' t₀ 0) hDC hCI x' t' hpos hX

/-- Factual-trace-conditioned counterfactual expectation identification for a general `DiscoSCM`:
under nonnegative `P_U`, `IsProbDist P_E`, `IsIndepCounterfactualNoise`, `IsDistConsistent`,
and $X \perp\!\!\!\perp (T, Y) \mid U$ (`IsFeatureCondIndepGivenUnit`),
$\mathbb{E}[Y(t) \mid X = x, T = t, Y = y] =
\mathbb{E}[(Y \mathbf{1}_{T = t, X = x} / P(T = t, X = x)) \cdot
(P(Y = y \mid T = t, U) / P(Y = y \mid T = t, X = x))]$. -/
theorem DiscoSCM.condExp_counterfactual_given_trace_eq_ipw
    {ι : Type*} {Val : ι → Type*} {U E : Type*} [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPU : ∀ u, 0 ≤ P_U u) (hPE : IsProbDist P_E)
    (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (x_idx t_idx y_idx : ι) [DecidableEq (Val x_idx)] [DecidableEq (Val t_idx)]
    (toReal : Val y_idx → ℝ) (t_cf : Val t_idx → ∀ i, Val i)
    (hDC : IsDistConsistent (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 t_idx) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx)
      (fun t₀ ω ↦ M.counterfactualOutcome {t_idx} (t_cf t₀) ω.1 ω.2.2 y_idx))
    (hCI : IsFeatureCondIndepGivenUnit (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx) (fun ω ↦ M.sol ω.1 ω.2.1 t_idx)
      (fun ω ↦ M.sol ω.1 ω.2.1 y_idx))
    (x : Val x_idx) (t : Val t_idx) (y : Val y_idx)
    (hTrace : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x ∧ M.sol ω.1 ω.2.1 t_idx = t ∧
        M.sol ω.1 ω.2.1 y_idx = y) ≠ 0) :
    let P := discoJointPMF P_U P_noise
    discreteCondExp P
        (fun ω ↦ toReal (M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx))
        (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x ∧ M.sol ω.1 ω.2.1 t_idx = t ∧
          M.sol ω.1 ω.2.1 y_idx = y) =
      discreteExp P (fun ω ↦
        ((if M.sol ω.1 ω.2.1 t_idx = t ∧ M.sol ω.1 ω.2.1 x_idx = x
          then toReal (M.sol ω.1 ω.2.1 y_idx) else 0) /
          discreteProb P
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 t_idx = t ∧ M.sol ω'.1 ω'.2.1 x_idx = x)) *
        (discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 y_idx = y)
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 t_idx = t ∧ ω'.1 = ω.1) /
          discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 y_idx = y)
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 t_idx = t ∧ M.sol ω'.1 ω'.2.1 x_idx = x))) := by
  classical
  exact condExp_counterfactual_given_trace_aux hPU hPE hIndep
    (fun u e ↦ M.sol u e x_idx) (fun u e ↦ M.sol u e t_idx) (fun u e ↦ M.sol u e y_idx)
    (fun t₀ u e_cf ↦ M.counterfactualOutcome {t_idx} (t_cf t₀) u e_cf y_idx) toReal
    hDC hCI x t y hTrace

/-- `IsProbDist P_U` specialization of `DiscoSCM.condExp_counterfactual_given_trace_eq_ipw`. -/
theorem DiscoSCM.condExp_counterfactual_given_trace_eq_ipw_of_isProbDist
    {ι : Type*} {Val : ι → Type*} {U E : Type*} [Fintype U] [Fintype E]
    (M : DiscoSCM ι Val U E) {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPU : IsProbDist P_U) (hPE : IsProbDist P_E)
    (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (x_idx t_idx y_idx : ι) [DecidableEq (Val x_idx)] [DecidableEq (Val t_idx)]
    (toReal : Val y_idx → ℝ) (t_cf : Val t_idx → ∀ i, Val i)
    (hDC : IsDistConsistent (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 t_idx) (fun ω ↦ M.sol ω.1 ω.2.1 y_idx)
      (fun t₀ ω ↦ M.counterfactualOutcome {t_idx} (t_cf t₀) ω.1 ω.2.2 y_idx))
    (hCI : IsFeatureCondIndepGivenUnit (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx) (fun ω ↦ M.sol ω.1 ω.2.1 t_idx)
      (fun ω ↦ M.sol ω.1 ω.2.1 y_idx))
    (x : Val x_idx) (t : Val t_idx) (y : Val y_idx)
    (hTrace : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x ∧ M.sol ω.1 ω.2.1 t_idx = t ∧
        M.sol ω.1 ω.2.1 y_idx = y) ≠ 0) :
    let P := discoJointPMF P_U P_noise
    discreteCondExp P
        (fun ω ↦ toReal (M.counterfactualOutcome {t_idx} (t_cf t) ω.1 ω.2.2 y_idx))
        (fun ω ↦ M.sol ω.1 ω.2.1 x_idx = x ∧ M.sol ω.1 ω.2.1 t_idx = t ∧
          M.sol ω.1 ω.2.1 y_idx = y) =
      discreteExp P (fun ω ↦
        ((if M.sol ω.1 ω.2.1 t_idx = t ∧ M.sol ω.1 ω.2.1 x_idx = x
          then toReal (M.sol ω.1 ω.2.1 y_idx) else 0) /
          discreteProb P
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 t_idx = t ∧ M.sol ω'.1 ω'.2.1 x_idx = x)) *
        (discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 y_idx = y)
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 t_idx = t ∧ ω'.1 = ω.1) /
          discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 y_idx = y)
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 t_idx = t ∧ M.sol ω'.1 ω'.2.1 x_idx = x))) :=
  M.condExp_counterfactual_given_trace_eq_ipw hPU.nonneg hPE hIndep x_idx t_idx y_idx
    toReal t_cf hDC hCI x t y hTrace

/-- Factual-trace-conditioned counterfactual expectation identification for an arbitrary
three-variable `DiscoSCM` on `FeatureTrtOutVar` with real outcome under `IsProbDist P_U`,
`IsProbDist P_E`, `IsIndepCounterfactualNoise`, `IsDistConsistent`, and
`IsFeatureCondIndepGivenUnit`. -/
theorem DiscoSCM.condExp_counterfactual_given_trace_eq_ipw_featureTrtOut
    {U E : Type*} {χ τ : Type} [Fintype U] [Fintype E] [DecidableEq χ] [DecidableEq τ]
    (M : DiscoSCM FeatureTrtOutVar (FeatureTrtOutVar.Val χ τ ℝ) U E)
    {P_U : U → ℝ} {P_E : E → ℝ} {P_noise : E × E → ℝ}
    (hPU : IsProbDist P_U) (hPE : IsProbDist P_E)
    (hIndep : IsIndepCounterfactualNoise P_E P_noise)
    (x : χ) (t : τ) (y : ℝ)
    (hDC : IsDistConsistent (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 .trt) (fun ω ↦ M.sol ω.1 ω.2.1 .out)
      (fun t₀ ω ↦
        M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal x t₀ 0) ω.1 ω.2.2 .out))
    (hCI : IsFeatureCondIndepGivenUnit (discoJointPMF P_U P_noise) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 .feat) (fun ω ↦ M.sol ω.1 ω.2.1 .trt)
      (fun ω ↦ M.sol ω.1 ω.2.1 .out))
    (hTrace : discreteProb (discoJointPMF P_U P_noise)
      (fun ω ↦ M.sol ω.1 ω.2.1 .feat = x ∧ M.sol ω.1 ω.2.1 .trt = t ∧
        M.sol ω.1 ω.2.1 .out = y) ≠ 0) :
    let P := discoJointPMF P_U P_noise
    discreteCondExp P
      (fun ω ↦ M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal x t 0) ω.1 ω.2.2 .out)
      (fun ω ↦
        M.sol ω.1 ω.2.1 .feat = x ∧ M.sol ω.1 ω.2.1 .trt = t ∧ M.sol ω.1 ω.2.1 .out = y) =
    discreteExp P (fun ω ↦
      ((if M.sol ω.1 ω.2.1 .trt = t ∧ M.sol ω.1 ω.2.1 .feat = x then
        M.sol ω.1 ω.2.1 .out else 0) /
        discreteProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t ∧ M.sol ω'.1 ω'.2.1 .feat = x)) *
      (discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .out = y)
          (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t ∧ ω'.1 = ω.1) /
        discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .out = y)
          (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t ∧ M.sol ω'.1 ω'.2.1 .feat = x))) :=
  M.condExp_counterfactual_given_trace_eq_ipw_of_isProbDist hPU hPE hIndep
    .feat .trt .out id (fun t₀ ↦ FeatureTrtOutVar.mkVal x t₀ 0) hDC hCI x t y hTrace

/-! ### Coupled Feature-Treatment-Outcome `DiscoSCM` and Conditional Identification -/

/-- Construct a three-variable feature-treatment-outcome `DiscoSCM` on noise space `E_XT × E_Y`
with structural equations $X = f_X(E_{XT}; U)$, $T = f_T(X, E_{XT}; U)$, and
$Y = f_Y(T, E_Y; U)$, where $(X, T)$ may share exogenous noise $E_{XT}$ and $T$ may depend on $X$,
while outcome noise $E_Y$ enters only $Y$. -/
def DiscoSCM.ofCoupledFeatureTrtOut {U E_XT E_Y : Type*} {χ τ α : Type u}
    (fX : E_XT → U → χ) (fT : χ → E_XT → U → τ) (fY : τ → E_Y → U → α) :
    DiscoSCM FeatureTrtOutVar (FeatureTrtOutVar.Val χ τ α) U (E_XT × E_Y) where
  parents v := match v with | .feat => ∅ | .trt => {.feat} | .out => {.trt}
  hwf := Subrelation.wf (fun {j i} hj ↦ by cases i <;> cases j <;> simp_all [InvImage])
    (InvImage.wf (fun | .feat => (0 : ℕ) | .trt => 1 | .out => 2) wellFounded_lt)
  mech v pa e u := match v with
    | .feat => fX e.1 u
    | .trt => fT (pa .feat (Set.mem_singleton FeatureTrtOutVar.feat)) e.1 u
    | .out => fY (pa .trt (Set.mem_singleton FeatureTrtOutVar.trt)) e.2 u

/-- Definitional unfolding of `DiscoSCM.ofCoupledFeatureTrtOut`. -/
theorem DiscoSCM.ofCoupledFeatureTrtOut_def {U E_XT E_Y : Type*} {χ τ α : Type u}
    (fX : E_XT → U → χ) (fT : χ → E_XT → U → τ) (fY : τ → E_Y → U → α) :
    DiscoSCM.ofCoupledFeatureTrtOut fX fT fY =
      { parents := fun v ↦ match v with
          | .feat => ∅ | .trt => {FeatureTrtOutVar.feat} | .out => {FeatureTrtOutVar.trt}
        hwf := Subrelation.wf (fun {j i} hj ↦ by cases i <;> cases j <;> simp_all [InvImage])
          (InvImage.wf (fun | .feat => (0 : ℕ) | .trt => 1 | .out => 2) wellFounded_lt)
        mech := fun v pa e u ↦ match v with
          | .feat => fX e.1 u
          | .trt => fT (pa .feat (Set.mem_singleton FeatureTrtOutVar.feat)) e.1 u
          | .out => fY (pa .trt (Set.mem_singleton FeatureTrtOutVar.trt)) e.2 u } := by rfl

/-- Factual feature coordinate in `DiscoSCM.ofCoupledFeatureTrtOut fX fT fY`. -/
@[simp, grind =]
theorem DiscoSCM.sol_ofCoupledFeatureTrtOut_feat {U E_XT E_Y : Type*} {χ τ α : Type u}
    (fX : E_XT → U → χ) (fT : χ → E_XT → U → τ) (fY : τ → E_Y → U → α) (u : U) (p : E_XT × E_Y) :
    (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol u p .feat = fX p.1 u := by
  rw [DiscoSCM.sol_eq]; rfl

/-- Factual treatment coordinate in `DiscoSCM.ofCoupledFeatureTrtOut fX fT fY`. -/
@[simp, grind =]
theorem DiscoSCM.sol_ofCoupledFeatureTrtOut_trt {U E_XT E_Y : Type*} {χ τ α : Type u}
    (fX : E_XT → U → χ) (fT : χ → E_XT → U → τ) (fY : τ → E_Y → U → α) (u : U) (p : E_XT × E_Y) :
    (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol u p .trt = fT (fX p.1 u) p.1 u := by
  rw [DiscoSCM.sol_eq]
  exact congrArg (fun z ↦ fT z p.1 u) (DiscoSCM.sol_ofCoupledFeatureTrtOut_feat fX fT fY u p)

/-- Factual outcome coordinate in `DiscoSCM.ofCoupledFeatureTrtOut fX fT fY`. -/
@[simp, grind =]
theorem DiscoSCM.sol_ofCoupledFeatureTrtOut_out {U E_XT E_Y : Type*} {χ τ α : Type u}
    (fX : E_XT → U → χ) (fT : χ → E_XT → U → τ) (fY : τ → E_Y → U → α) (u : U) (p : E_XT × E_Y) :
    (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol u p .out = fY (fT (fX p.1 u) p.1 u) p.2 u := by
  rw [DiscoSCM.sol_eq]
  exact congrArg (fun z ↦ fY z p.2 u) (DiscoSCM.sol_ofCoupledFeatureTrtOut_trt fX fT fY u p)

/-- Counterfactual outcome coordinate in `DiscoSCM.ofCoupledFeatureTrtOut fX fT fY` under
$\mathrm{do}(T = v(\mathrm{trt}))$. -/
@[simp, grind =]
theorem DiscoSCM.counterfactualOutcome_ofCoupledFeatureTrtOut_out {U E_XT E_Y : Type*}
    {χ τ α : Type u} (fX : E_XT → U → χ) (fT : χ → E_XT → U → τ) (fY : τ → E_Y → U → α)
    (v : ∀ i : FeatureTrtOutVar, FeatureTrtOutVar.Val χ τ α i) (u : U) (p : E_XT × E_Y) :
    (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).counterfactualOutcome {.trt} v u p .out =
      fY (v .trt) p.2 u := by
  have hout : FeatureTrtOutVar.out ∉ ({FeatureTrtOutVar.trt} : Set FeatureTrtOutVar) := by simp
  rw [DiscoSCM.counterfactualOutcome_of_notMem _ _ _ _ _ hout]
  exact congrArg (fun z ↦ fY z p.2 u)
    (DiscoSCM.counterfactualOutcome_of_mem _ _ _ _ _ (Set.mem_singleton FeatureTrtOutVar.trt))

/-- For `DiscoSCM.ofCoupledFeatureTrtOut fX fT fY` under product exogenous noise `P_XT * P_Y`,
distribution-consistency `IsDistConsistent` between `T` and `Y` holds automatically regardless of
coupling between `X` and `T`. -/
theorem isDistConsistent_ofCoupledFeatureTrtOut {U E_XT E_Y : Type*} {χ τ α : Type u}
    [Fintype U] [Fintype E_XT] [Fintype E_Y]
    (fX : E_XT → U → χ) (fT : χ → E_XT → U → τ) (fY : τ → E_Y → U → α) (P_U : U → ℝ)
    {P_XT : E_XT → ℝ} {P_Y : E_Y → ℝ} (hXT : IsProbDist P_XT) (hY : IsProbDist P_Y)
    (x₀ : χ) (y₀ : α) :
    let M := DiscoSCM.ofCoupledFeatureTrtOut fX fT fY
    let P_E : E_XT × E_Y → ℝ := fun p ↦ P_XT p.1 * P_Y p.2
    IsDistConsistent (discoProdPMF P_U P_E) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 .trt) (fun ω ↦ M.sol ω.1 ω.2.1 .out)
      (fun t ω ↦
        M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal x₀ t y₀) ω.1 ω.2.2 .out) := by
  intro M P_E; classical
  rw [discoProdPMF_eq_discoJointPMF, isDistConsistent_iff]
  have hPE_sum : ∑ p : E_XT × E_Y, P_E p = 1 := sum_prod2_pmf hXT.sum_eq_one hY.sum_eq_one
  have hIndep := isIndepCounterfactualNoise_prod P_E
  intro u t y; simp only [discreteCondProb_eq_div_discreteProb]; congr 1
  have h2 : ∑ p ∈ (Finset.univ : Finset (E_XT × E_Y)).filter
        (fun p ↦ fT (fX p.1 u) p.1 u = t ∧ fY (fT (fX p.1 u) p.1 u) p.2 u = y), P_E p =
      (∑ eXT ∈ Finset.univ.filter (fun eXT ↦ fT (fX eXT u) eXT u = t), P_XT eXT) *
        (∑ eY ∈ Finset.univ.filter (fun eY ↦ fY t eY u = y), P_Y eY) := by
    have heq : (Finset.univ : Finset (E_XT × E_Y)).filter
        (fun p ↦ fT (fX p.1 u) p.1 u = t ∧ fY (fT (fX p.1 u) p.1 u) p.2 u = y) =
      Finset.univ.filter (fun p ↦ fT (fX p.1 u) p.1 u = t ∧ fY t p.2 u = y) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨ht, hy⟩ ↦ ⟨ht, ht ▸ hy⟩, fun ⟨ht, hy⟩ ↦ ⟨ht, ht.symm ▸ hy⟩⟩
    dsimp only [P_E]; rw [heq, prod2_filter_all P_XT P_Y (fun eXT ↦ fT (fX eXT u) eXT u = t)
      (fun eY ↦ fY t eY u = y)]
  simp only [M, DiscoSCM.counterfactualOutcome_ofCoupledFeatureTrtOut_out,
    FeatureTrtOutVar.mkVal_trt, DiscoSCM.sol_ofCoupledFeatureTrtOut_trt,
    DiscoSCM.sol_ofCoupledFeatureTrtOut_out]
  rw [discoJointPMF_prob_cf_factual_unit P_U hIndep
    (fun u' e_cf ↦ fY t e_cf.2 u' = y) (fun u' p ↦ fT (fX p.1 u') p.1 u' = t) u]
  dsimp only [P_E] at h2 ⊢
  rw [prod2_filter_fst hY.sum_eq_one (fun eXT ↦ fT (fX eXT u) eXT u = t),
    prod2_filter_snd hXT.sum_eq_one (fun eY ↦ fY t eY u = y)]
  symm; refine (discreteProb_congr _
    (A' := fun ω ↦ (fT (fX ω.2.1.1 ω.1) ω.2.1.1 ω.1 = t ∧
      fY (fT (fX ω.2.1.1 ω.1) ω.2.1.1 ω.1) ω.2.1.2 ω.1 = y) ∧ ω.1 = u)
    fun _ ↦ by tauto).trans ?_
  rw [discoJointPMF_prob_factual_unit P_U hPE_sum hIndep
    (fun u' p ↦ fT (fX p.1 u') p.1 u' = t ∧ fY (fT (fX p.1 u') p.1 u') p.2 u' = y) u]
  dsimp only [P_E]; rw [h2, mul_assoc]

/-- Feature-conditioned counterfactual expectation identification under
$X \perp\!\!\!\perp (T, Y) \mid U$:
$\mathbb{E}[Y(t') \mid X = x'] =
\mathbb{E}[Y \mathbf{1}_{T = t', X = x'} / (P(T = t' \mid U) P(X = x'))]$. -/
theorem condExp_counterfactual_given_feature_eq_ipw {U E_XT E_Y : Type*} {χ τ : Type}
    [Fintype U] [Fintype E_XT] [Fintype E_Y]
    [DecidableEq χ] [DecidableEq τ]
    (fX : E_XT → U → χ) (fT : χ → E_XT → U → τ) (fY : τ → E_Y → U → ℝ)
    (P_U : U → ℝ) {P_XT : E_XT → ℝ} {P_Y : E_Y → ℝ} (hXT : IsProbDist P_XT) (hY : IsProbDist P_Y)
    (hCI : IsFeatureCondIndepGivenUnit
      (discoProdPMF P_U (fun p : E_XT × E_Y ↦ P_XT p.1 * P_Y p.2)) Prod.fst
      (fun ω ↦ (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol ω.1 ω.2.1 .feat)
      (fun ω ↦ (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol ω.1 ω.2.1 .trt)
      (fun ω ↦ (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol ω.1 ω.2.1 .out))
    (x' : χ) (t' : τ)
    (hpos : ∀ u : U, P_U u ≠ 0 →
      0 < discreteCondProb (discoProdPMF P_U (fun p : E_XT × E_Y ↦ P_XT p.1 * P_Y p.2))
        (fun ω ↦ (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol ω.1 ω.2.1 .trt = t')
        (fun ω ↦ ω.1 = u))
    (hX : discreteProb (discoProdPMF P_U (fun p : E_XT × E_Y ↦ P_XT p.1 * P_Y p.2))
      (fun ω ↦ (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol ω.1 ω.2.1 .feat = x') ≠ 0) :
    let M := DiscoSCM.ofCoupledFeatureTrtOut fX fT fY
    let P := discoProdPMF P_U (fun p : E_XT × E_Y ↦ P_XT p.1 * P_Y p.2)
    discreteCondExp P
        (fun ω ↦ M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal x' t' 0) ω.1 ω.2.2 .out)
        (fun ω ↦ M.sol ω.1 ω.2.1 .feat = x') =
      discreteExp P (fun ω ↦
        (if M.sol ω.1 ω.2.1 .trt = t' ∧ M.sol ω.1 ω.2.1 .feat = x'
          then M.sol ω.1 ω.2.1 .out else 0) /
          (discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t') (fun ω' ↦ ω'.1 = ω.1) *
            discreteProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .feat = x'))) := by
  intro M P
  let P_E : E_XT × E_Y → ℝ := fun p ↦ P_XT p.1 * P_Y p.2
  have hPE : IsProbDist P_E := isProbDist_prod2 hXT hY
  have hIndep := isIndepCounterfactualNoise_prod P_E
  have hDC := isDistConsistent_ofCoupledFeatureTrtOut fX fT fY P_U hXT hY x' 0
  dsimp only [M, P] at hDC hCI hpos hX ⊢
  rw [discoProdPMF_eq_discoJointPMF] at hDC hCI hpos hX ⊢
  exact M.condExp_counterfactual_given_feature_eq_ipw_of_isProbDist P_U hPE hIndep
    .feat .trt .out id (fun t₀ ↦ FeatureTrtOutVar.mkVal x' t₀ 0) hDC hCI x' t' hpos hX

/-- Factual-trace-conditioned counterfactual expectation identification under
$X \perp\!\!\!\perp (T, Y) \mid U$:
$\mathbb{E}[Y(t) \mid X = x, T = t, Y = y] =
\mathbb{E}[(Y \mathbf{1}_{T = t, X = x} / P(T = t, X = x)) \cdot
(P(Y = y \mid T = t, U) / P(Y = y \mid T = t, X = x))]$. -/
theorem condExp_counterfactual_given_trace_eq_ipw {U E_XT E_Y : Type*} {χ τ : Type}
    [Fintype U] [Fintype E_XT] [Fintype E_Y]
    [DecidableEq χ] [DecidableEq τ]
    (fX : E_XT → U → χ) (fT : χ → E_XT → U → τ) (fY : τ → E_Y → U → ℝ)
    {P_U : U → ℝ} {P_XT : E_XT → ℝ} {P_Y : E_Y → ℝ}
    (hPU : ∀ u, 0 ≤ P_U u) (hXT : IsProbDist P_XT) (hY : IsProbDist P_Y)
    (hCI : IsFeatureCondIndepGivenUnit
      (discoProdPMF P_U (fun p : E_XT × E_Y ↦ P_XT p.1 * P_Y p.2)) Prod.fst
      (fun ω ↦ (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol ω.1 ω.2.1 .feat)
      (fun ω ↦ (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol ω.1 ω.2.1 .trt)
      (fun ω ↦ (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol ω.1 ω.2.1 .out))
    (x : χ) (t : τ) (y : ℝ)
    (hTrace : discreteProb (discoProdPMF P_U (fun p : E_XT × E_Y ↦ P_XT p.1 * P_Y p.2))
      (fun ω ↦ (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol ω.1 ω.2.1 .feat = x ∧
        (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol ω.1 ω.2.1 .trt = t ∧
        (DiscoSCM.ofCoupledFeatureTrtOut fX fT fY).sol ω.1 ω.2.1 .out = y) ≠ 0) :
    let M := DiscoSCM.ofCoupledFeatureTrtOut fX fT fY
    let P := discoProdPMF P_U (fun p : E_XT × E_Y ↦ P_XT p.1 * P_Y p.2)
    discreteCondExp P
        (fun ω ↦ M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal x t 0) ω.1 ω.2.2 .out)
        (fun ω ↦ M.sol ω.1 ω.2.1 .feat = x ∧
          M.sol ω.1 ω.2.1 .trt = t ∧ M.sol ω.1 ω.2.1 .out = y) =
      discreteExp P (fun ω ↦
        ((if M.sol ω.1 ω.2.1 .trt = t ∧ M.sol ω.1 ω.2.1 .feat = x
          then M.sol ω.1 ω.2.1 .out else 0) /
          discreteProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t ∧ M.sol ω'.1 ω'.2.1 .feat = x)) *
        (discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .out = y)
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t ∧ ω'.1 = ω.1) /
          discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .out = y)
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t ∧ M.sol ω'.1 ω'.2.1 .feat = x))) := by
  intro M P
  let P_E : E_XT × E_Y → ℝ := fun p ↦ P_XT p.1 * P_Y p.2
  have hPE : IsProbDist P_E := isProbDist_prod2 hXT hY
  have hIndep := isIndepCounterfactualNoise_prod P_E
  have hDC := isDistConsistent_ofCoupledFeatureTrtOut fX fT fY P_U hXT hY x 0
  dsimp only [M, P] at hDC hCI hTrace ⊢
  rw [discoProdPMF_eq_discoJointPMF] at hDC hCI hTrace ⊢
  exact M.condExp_counterfactual_given_trace_eq_ipw hPU hPE hIndep
    .feat .trt .out id (fun t₀ ↦ FeatureTrtOutVar.mkVal x t₀ 0) hDC hCI x t y hTrace

/-! ### Independent Three-Noise Specializations on `DiscoSCM.ofFeatureTrtOut` -/

/-- For `DiscoSCM.ofFeatureTrtOut fX fT fY` driven by independent exogenous noise distributions
`P_EX`, `P_ET`, and `P_EY`, distribution-consistency `IsDistConsistent` between `T` and `Y`
holds automatically. -/
theorem isDistConsistent_ofFeatureTrtOut {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    [Fintype U] [Fintype E_X] [Fintype E_T] [Fintype E_Y]
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α) (P_U : U → ℝ)
    {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ}
    (hEX : IsProbDist P_EX) (hET : IsProbDist P_ET) (hEY : IsProbDist P_EY) (x₀ : χ) (y₀ : α) :
    let M := DiscoSCM.ofFeatureTrtOut fX fT fY
    let P_E : E_X × E_T × E_Y → ℝ := fun e ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2
    IsDistConsistent (discoProdPMF P_U P_E) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 .trt) (fun ω ↦ M.sol ω.1 ω.2.1 .out)
      (fun t ω ↦
        M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal x₀ t y₀) ω.1 ω.2.2 .out) := by
  intro M P_E; classical
  rw [discoProdPMF_eq_discoJointPMF, isDistConsistent_iff]
  have hPE_sum := sum_prod3_pmf hEX.sum_eq_one hET.sum_eq_one hEY.sum_eq_one
  have hIndep := isIndepCounterfactualNoise_prod P_E
  intro u t y; simp only [discreteCondProb_eq_div_discreteProb]; congr 1
  have h3 : ∑ e ∈ (Finset.univ : Finset (E_X × E_T × E_Y)).filter
        (fun e ↦ fT e.2.1 u = t ∧ fY (fT e.2.1 u) e.2.2 u = y), P_E e =
      (∑ eT ∈ Finset.univ.filter (fun eT ↦ fT eT u = t), P_ET eT) *
        (∑ eY ∈ Finset.univ.filter (fun eY ↦ fY t eY u = y), P_EY eY) := by
    have heq : (Finset.univ : Finset (E_X × E_T × E_Y)).filter
        (fun e ↦ fT e.2.1 u = t ∧ fY (fT e.2.1 u) e.2.2 u = y) =
      Finset.univ.filter (fun e ↦ True ∧ (fT e.2.1 u = t ∧ fY t e.2.2 u = y)) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨ht, hy⟩ ↦ ⟨ht, ht ▸ hy⟩, fun ⟨ht, hy⟩ ↦ ⟨ht, ht.symm ▸ hy⟩⟩
    dsimp only [P_E]
    rw [heq, prod3_filter_all P_EX P_ET P_EY (fun _ ↦ True)
        (fun p ↦ fT p.1 u = t ∧ fY t p.2 u = y),
      prod2_filter_all P_ET P_EY (fun eT ↦ fT eT u = t) (fun eY ↦ fY t eY u = y),
      Finset.filter_true, hEX.sum_eq_one, one_mul]
  simp only [M, DiscoSCM.counterfactualOutcome_ofFeatureTrtOut_out, FeatureTrtOutVar.mkVal_trt,
    DiscoSCM.sol_ofFeatureTrtOut_trt, DiscoSCM.sol_ofFeatureTrtOut_out]
  rw [discoJointPMF_prob_cf_factual_unit P_U hIndep
    (fun u' e_cf ↦ fY t e_cf.2.2 u' = y) (fun u' e ↦ fT e.2.1 u' = t) u]
  dsimp only [P_E] at h3 ⊢
  rw [prod3_filter_snd hEX.sum_eq_one hEY.sum_eq_one (fun eT ↦ fT eT u = t),
    prod3_filter_thd hEX.sum_eq_one hET.sum_eq_one (fun eY ↦ fY t eY u = y)]
  symm; refine (discreteProb_congr _
    (A' := fun ω ↦ (fT ω.2.1.2.1 ω.1 = t ∧
      fY (fT ω.2.1.2.1 ω.1) ω.2.1.2.2 ω.1 = y) ∧ ω.1 = u)
    fun _ ↦ by tauto).trans ?_
  rw [discoJointPMF_prob_factual_unit P_U hPE_sum hIndep
    (fun u' e ↦ fT e.2.1 u' = t ∧ fY (fT e.2.1 u') e.2.2 u' = y) u, h3, mul_assoc]

/-- For `DiscoSCM.ofFeatureTrtOut fX fT fY` driven by independent exogenous noise distributions
`P_EX`, `P_ET`, and `P_EY`, conditional independence $X \perp\!\!\!\perp (T, Y) \mid U$
(`IsFeatureCondIndepGivenUnit`) holds automatically. -/
theorem isFeatureCondIndepGivenUnit_ofFeatureTrtOut {U E_X E_T E_Y : Type*} {χ τ α : Type u}
    [Fintype U] [Fintype E_X] [Fintype E_T] [Fintype E_Y]
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → α)
    (P_U : U → ℝ) {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ}
    (hEX : IsProbDist P_EX) (hET : IsProbDist P_ET) (hEY : IsProbDist P_EY) :
    let M := DiscoSCM.ofFeatureTrtOut fX fT fY
    let P_E : E_X × E_T × E_Y → ℝ := fun e ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2
    IsFeatureCondIndepGivenUnit (discoProdPMF P_U P_E) Prod.fst
      (fun ω ↦ M.sol ω.1 ω.2.1 .feat) (fun ω ↦ M.sol ω.1 ω.2.1 .trt)
      (fun ω ↦ M.sol ω.1 ω.2.1 .out) := by
  intro M P_E; classical
  rw [discoProdPMF_eq_discoJointPMF, isFeatureCondIndepGivenUnit_iff]
  have hPE_sum := sum_prod3_pmf hEX.sum_eq_one hET.sum_eq_one hEY.sum_eq_one
  have hIndep := isIndepCounterfactualNoise_prod P_E
  intro u x t y
  simp only [discreteCondProb_eq_div_discreteProb, M, DiscoSCM.sol_ofFeatureTrtOut_feat,
    DiscoSCM.sol_ofFeatureTrtOut_trt, DiscoSCM.sol_ofFeatureTrtOut_out]
  rw [discoJointPMF_prob_unit P_U hPE_sum hIndep u,
    discoJointPMF_prob_factual_unit P_U hPE_sum hIndep
      (fun u' e ↦ fX e.1 u' = x ∧ fT e.2.1 u' = t ∧ fY (fT e.2.1 u') e.2.2 u' = y) u,
    discoJointPMF_prob_factual_unit P_U hPE_sum hIndep (fun u' e ↦ fX e.1 u' = x) u,
    discoJointPMF_prob_factual_unit P_U hPE_sum hIndep
      (fun u' e ↦ fT e.2.1 u' = t ∧ fY (fT e.2.1 u') e.2.2 u' = y) u]
  by_cases hu : P_U u = 0
  · simp [hu]
  · rw [mul_div_cancel_left₀ _ hu, mul_div_cancel_left₀ _ hu, mul_div_cancel_left₀ _ hu]
    have hTY_eq : (Finset.univ : Finset (E_X × E_T × E_Y)).filter
          (fun e ↦ fT e.2.1 u = t ∧ fY (fT e.2.1 u) e.2.2 u = y) =
        Finset.univ.filter (fun e ↦ True ∧ (fT e.2.1 u = t ∧ fY (fT e.2.1 u) e.2.2 u = y)) := by
      ext e; simp
    rw [prod3_filter_all P_EX P_ET P_EY (fun eX ↦ fX eX u = x)
        (fun p ↦ fT p.1 u = t ∧ fY (fT p.1 u) p.2 u = y),
      prod3_filter_fst hET.sum_eq_one hEY.sum_eq_one (fun eX ↦ fX eX u = x),
      hTY_eq, prod3_filter_all P_EX P_ET P_EY (fun _ ↦ True)
        (fun p ↦ fT p.1 u = t ∧ fY (fT p.1 u) p.2 u = y),
      Finset.filter_true, hEX.sum_eq_one, one_mul]

/-- Unconditional specialization of feature-conditioned counterfactual expectation identification
to `DiscoSCM.ofFeatureTrtOut fX fT fY` under independent exogenous noise distributions. -/
theorem condExp_counterfactual_given_feature_ofFeatureTrtOut {U E_X E_T E_Y : Type*} {χ τ : Type}
    [Fintype U] [Fintype E_X] [Fintype E_T] [Fintype E_Y]
    [DecidableEq χ] [DecidableEq τ]
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → ℝ)
    (P_U : U → ℝ) {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ}
    (hEX : IsProbDist P_EX) (hET : IsProbDist P_ET) (hEY : IsProbDist P_EY) (x' : χ) (t' : τ)
    (hpos : ∀ u : U, P_U u ≠ 0 → 0 < ∑ eT ∈ Finset.univ.filter (fun eT ↦ fT eT u = t'), P_ET eT)
    (hX : discreteProb
      (discoProdPMF P_U (fun e : E_X × E_T × E_Y ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2))
      (fun ω ↦ fX ω.2.1.1 ω.1 = x') ≠ 0) :
    let M := DiscoSCM.ofFeatureTrtOut fX fT fY
    let P := discoProdPMF P_U (fun e : E_X × E_T × E_Y ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2)
    discreteCondExp P
        (fun ω ↦ M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal x' t' 0) ω.1 ω.2.2 .out)
        (fun ω ↦ M.sol ω.1 ω.2.1 .feat = x') =
      discreteExp P (fun ω ↦
        (if M.sol ω.1 ω.2.1 .trt = t' ∧ M.sol ω.1 ω.2.1 .feat = x'
          then M.sol ω.1 ω.2.1 .out else 0) /
          (discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t') (fun ω' ↦ ω'.1 = ω.1) *
            discreteProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .feat = x'))) := by
  intro M P; classical
  let P_E : E_X × E_T × E_Y → ℝ := fun e ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2
  have hPE : IsProbDist P_E := isProbDist_prod3 hEX hET hEY
  have hPE_sum := hPE.sum_eq_one
  have hIndep := isIndepCounterfactualNoise_prod P_E
  have hDC := isDistConsistent_ofFeatureTrtOut fX fT fY P_U hEX hET hEY x' 0
  have hCI := isFeatureCondIndepGivenUnit_ofFeatureTrtOut fX fT fY P_U hEX hET hEY
  dsimp only [P] at hDC hCI ⊢; rw [discoProdPMF_eq_discoJointPMF] at hDC hCI ⊢
  have hX' : discreteProb (discoJointPMF P_U (fun p ↦ P_E p.1 * P_E p.2))
      (fun ω ↦ M.sol ω.1 ω.2.1 .feat = x') ≠ 0 := by
    rw [← discoProdPMF_eq_discoJointPMF,
      discreteProb_congr P (A' := fun ω ↦ fX ω.2.1.1 ω.1 = x') fun _ ↦ by simp [M]]
    exact hX
  refine M.condExp_counterfactual_given_feature_eq_ipw_featureTrtOut P_U hPE hIndep
    x' t' hDC hCI (fun u hu ↦ ?_) hX'
  rw [discreteCondProb_eq_div_discreteProb, discoJointPMF_prob_unit P_U hPE_sum hIndep u,
    discoJointPMF_prob_factual_unit P_U hPE_sum hIndep (fun u' e ↦ M.sol u' e .trt = t') u,
    mul_div_cancel_left₀ _ hu]
  have hflt : (Finset.univ : Finset (E_X × E_T × E_Y)).filter (fun e ↦ M.sol u e .trt = t') =
      Finset.univ.filter (fun e ↦ fT e.2.1 u = t') := by ext e; simp [M]
  rw [hflt, prod3_filter_snd hEX.sum_eq_one hEY.sum_eq_one (fun eT ↦ fT eT u = t')]
  exact hpos u hu

/-- Unconditional specialization of factual-trace-conditioned counterfactual expectation
identification to `DiscoSCM.ofFeatureTrtOut fX fT fY` under independent exogenous noise. -/
theorem condExp_counterfactual_given_trace_ofFeatureTrtOut {U E_X E_T E_Y : Type*} {χ τ : Type}
    [Fintype U] [Fintype E_X] [Fintype E_T] [Fintype E_Y]
    [DecidableEq χ] [DecidableEq τ]
    (fX : E_X → U → χ) (fT : E_T → U → τ) (fY : τ → E_Y → U → ℝ)
    {P_U : U → ℝ} {P_EX : E_X → ℝ} {P_ET : E_T → ℝ} {P_EY : E_Y → ℝ}
    (hPU : IsProbDist P_U) (hEX : IsProbDist P_EX) (hET : IsProbDist P_ET)
    (hEY : IsProbDist P_EY) (x : χ) (t : τ) (y : ℝ)
    (hTrace : discreteProb
      (discoProdPMF P_U (fun e : E_X × E_T × E_Y ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2))
      (fun ω ↦ fX ω.2.1.1 ω.1 = x ∧ fT ω.2.1.2.1 ω.1 = t ∧
        fY (fT ω.2.1.2.1 ω.1) ω.2.1.2.2 ω.1 = y) ≠ 0) :
    let M := DiscoSCM.ofFeatureTrtOut fX fT fY
    let P := discoProdPMF P_U (fun e : E_X × E_T × E_Y ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2)
    discreteCondExp P
        (fun ω ↦ M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal x t 0) ω.1 ω.2.2 .out)
        (fun ω ↦ M.sol ω.1 ω.2.1 .feat = x ∧
          M.sol ω.1 ω.2.1 .trt = t ∧ M.sol ω.1 ω.2.1 .out = y) =
      discreteExp P (fun ω ↦
        ((if M.sol ω.1 ω.2.1 .trt = t ∧ M.sol ω.1 ω.2.1 .feat = x
          then M.sol ω.1 ω.2.1 .out else 0) /
          discreteProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t ∧ M.sol ω'.1 ω'.2.1 .feat = x)) *
        (discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .out = y)
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t ∧ ω'.1 = ω.1) /
          discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .out = y)
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = t ∧ M.sol ω'.1 ω'.2.1 .feat = x))) := by
  intro M P; classical
  let P_E : E_X × E_T × E_Y → ℝ := fun e ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2
  have hPE : IsProbDist P_E := isProbDist_prod3 hEX hET hEY
  have hIndep := isIndepCounterfactualNoise_prod P_E
  have hDC := isDistConsistent_ofFeatureTrtOut fX fT fY P_U hEX hET hEY x 0
  have hCI := isFeatureCondIndepGivenUnit_ofFeatureTrtOut fX fT fY P_U hEX hET hEY
  dsimp only [P] at hDC hCI ⊢; rw [discoProdPMF_eq_discoJointPMF] at hDC hCI ⊢
  refine M.condExp_counterfactual_given_trace_eq_ipw_featureTrtOut hPU hPE hIndep
    x t y hDC hCI ?_
  simpa [M, P_E, discoProdPMF_eq_discoJointPMF] using hTrace

/-! ### Joint Multi-Unit Non-Vacuity Witness -/

/-- Concrete two-unit (`U = Bool`) `DiscoSCM.ofFeatureTrtOut`, `DiscoSCM.ofCoupledFeatureTrtOut`,
and `TwoVarDiscoSCM` simultaneously satisfying all identification hypotheses with distinct
rational expectations (`19 / 6`, `35 / 12`, and `107 / 39 ≠ 3`). -/
theorem exists_multiUnit_unitSelection_witness :
    ∃ (fX : Bool → Bool → Bool) (fT : Bool → Bool → ℝ) (fY : ℝ → Bool → Bool → ℝ)
      (P_U P_EX P_ET P_EY : Bool → ℝ),
      let M := DiscoSCM.ofFeatureTrtOut fX fT fY
      let P := discoProdPMF P_U (fun e : Bool × Bool × Bool ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2)
      let Mc := DiscoSCM.ofCoupledFeatureTrtOut (fun q : Bool × Bool ↦ fX q.1)
        (fun _ q ↦ fT q.2) fY
      let Pc := discoProdPMF P_U
        (fun p : (Bool × Bool) × Bool ↦ (P_EX p.1.1 * P_ET p.1.2) * P_EY p.2)
      let D : TwoVarDiscoSCM Bool Bool Bool ℝ ℝ :=
        { unitDist := P_U, trtNoiseDist := P_ET, outNoiseDist := P_EY, f₁ := fT, f₂ := fY }
      IsProbDist P_U ∧ IsProbDist P_EX ∧ IsProbDist P_ET ∧ IsProbDist P_EY ∧
      (∀ eT u, fT eT u = 0 ∨ fT eT u = 1) ∧
      IsFeatureCondIndepGivenUnit Pc Prod.fst (fun ω ↦ Mc.sol ω.1 ω.2.1 .feat)
        (fun ω ↦ Mc.sol ω.1 ω.2.1 .trt) (fun ω ↦ Mc.sol ω.1 ω.2.1 .out) ∧
      D.propensity false = 2 / 3 ∧ D.propensity true = 1 / 3 ∧
      discreteProb D.jointPMF (fun ω ↦ D.propensity ω.1 = 2 / 3 ∧ D.f₂ 1 ω.2.2 ω.1 = 3) = 1 / 3 ∧
      discreteCondProb D.jointPMF (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = 1)
        (fun ω ↦ D.propensity ω.1 = 2 / 3 ∧ D.f₂ 1 ω.2.2 ω.1 = 3) = 2 / 3 ∧
      (∀ p b y,
        discreteCondProb D.jointPMF (fun ω ↦ D.f₂ 1 ω.2.2 ω.1 = y ∧ D.f₁ ω.2.1.1 ω.1 = b)
            (fun ω ↦ D.propensity ω.1 = p) =
          discreteCondProb D.jointPMF (fun ω ↦ D.f₂ 1 ω.2.2 ω.1 = y)
              (fun ω ↦ D.propensity ω.1 = p) *
            discreteCondProb D.jointPMF (fun ω ↦ D.f₁ ω.2.1.1 ω.1 = b)
              (fun ω ↦ D.propensity ω.1 = p)) ∧
      discreteExp D.jointPMF (fun ω ↦ D.f₂ 1 ω.2.2 ω.1) = 19 / 6 ∧
      discreteExp D.jointPMF (fun ω ↦
        (if D.f₁ ω.2.1.1 ω.1 = 1 then D.f₂ (D.f₁ ω.2.1.1 ω.1) ω.2.1.2 ω.1 else 0) /
          D.trtProb ω.1 1) = 19 / 6 ∧
      discreteProb P (fun ω ↦ M.sol ω.1 ω.2.1 .feat = true) = 1 / 2 ∧
      discreteCondExp P
        (fun ω ↦ M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal true 1 0) ω.1 ω.2.2 .out)
        (fun ω ↦ M.sol ω.1 ω.2.1 .feat = true) = 35 / 12 ∧
      discreteCondExp Pc
        (fun ω ↦ Mc.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal true 1 0) ω.1 ω.2.2 .out)
        (fun ω ↦ Mc.sol ω.1 ω.2.1 .feat = true) = 35 / 12 ∧
      discreteExp P (fun ω ↦
        (if M.sol ω.1 ω.2.1 .trt = 1 ∧ M.sol ω.1 ω.2.1 .feat = true
          then M.sol ω.1 ω.2.1 .out else 0) /
          (discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = 1) (fun ω' ↦ ω'.1 = ω.1) *
            discreteProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .feat = true))) = 35 / 12 ∧
      discreteProb P (fun ω ↦ M.sol ω.1 ω.2.1 .feat = true ∧ M.sol ω.1 ω.2.1 .trt = 1 ∧
        M.sol ω.1 ω.2.1 .out = 3) = 13 / 72 ∧
      discreteCondExp P
        (fun ω ↦ M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal true 1 0) ω.1 ω.2.2 .out)
        (fun ω ↦ M.sol ω.1 ω.2.1 .feat = true ∧ M.sol ω.1 ω.2.1 .trt = 1 ∧
          M.sol ω.1 ω.2.1 .out = 3) = 107 / 39 ∧
      discreteExp P (fun ω ↦
        ((if M.sol ω.1 ω.2.1 .trt = 1 ∧ M.sol ω.1 ω.2.1 .feat = true
          then M.sol ω.1 ω.2.1 .out else 0) /
          discreteProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = 1 ∧ M.sol ω'.1 ω'.2.1 .feat = true)) *
        (discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .out = 3)
            (fun ω' ↦ M.sol ω'.1 ω'.2.1 .trt = 1 ∧ ω'.1 = ω.1) /
          discreteCondProb P (fun ω' ↦ M.sol ω'.1 ω'.2.1 .out = 3)
            (fun ω' ↦
              M.sol ω'.1 ω'.2.1 .trt = 1 ∧ M.sol ω'.1 ω'.2.1 .feat = true))) = 107 / 39 := by
  classical
  let fX : Bool → Bool → Bool := fun eX u ↦ xor eX u
  let fT : Bool → Bool → ℝ :=
    fun eT u ↦ if u then (if eT then 0 else 1) else (if eT then 1 else 0)
  let fY : ℝ → Bool → Bool → ℝ :=
    fun t eY u ↦ 2 * t + (if u then 1 else 0) + (if eY then 1 else 0)
  let P_U : Bool → ℝ := fun _ ↦ 1 / 2
  let P_EX : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
  let P_ET : Bool → ℝ := fun b ↦ if b then 2 / 3 else 1 / 3
  let P_EY : Bool → ℝ := fun b ↦ if b then 2 / 3 else 1 / 3
  refine ⟨fX, fT, fY, P_U, P_EX, P_ET, P_EY, ?_⟩; dsimp only
  have hPU : IsProbDist P_U :=
    isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [P_U], by simp [P_U]⟩
  have hEX : IsProbDist P_EX :=
    isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [P_EX], by simp [P_EX]; norm_num⟩
  have hET : IsProbDist P_ET :=
    isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [P_ET], by simp [P_ET]; norm_num⟩
  have hEY : IsProbDist P_EY :=
    isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [P_EY], by simp [P_EY]; norm_num⟩
  have hT_bin : ∀ eT u, fT eT u = 0 ∨ fT eT u = 1 :=
    fun eT u ↦ by cases eT <;> cases u <;> simp [fT]
  let Mc := DiscoSCM.ofCoupledFeatureTrtOut (fun q : Bool × Bool ↦ fX q.1) (fun _ q ↦ fT q.2) fY
  let Pc := discoProdPMF P_U
    (fun p : (Bool × Bool) × Bool ↦ (P_EX p.1.1 * P_ET p.1.2) * P_EY p.2)
  have hCI_c : IsFeatureCondIndepGivenUnit Pc Prod.fst (fun ω ↦ Mc.sol ω.1 ω.2.1 .feat)
      (fun ω ↦ Mc.sol ω.1 ω.2.1 .trt) (fun ω ↦ Mc.sol ω.1 ω.2.1 .out) := by
    rw [isFeatureCondIndepGivenUnit_iff]; intro u x t y
    have hXT : IsProbDist (fun q : Bool × Bool ↦ P_EX q.1 * P_ET q.2) := isProbDist_prod2 hEX hET
    have hPE_c := sum_prod2_pmf hXT.sum_eq_one hEY.sum_eq_one
    have hInd_c := isIndepCounterfactualNoise_prod
      (fun p : (Bool × Bool) × Bool ↦ (P_EX p.1.1 * P_ET p.1.2) * P_EY p.2)
    have hPU_ne : P_U u ≠ 0 := by cases u <;> norm_num [P_U]
    dsimp only [Pc]; rw [discoProdPMF_eq_discoJointPMF, discreteCondProb_eq_div_discreteProb,
      discreteCondProb_eq_div_discreteProb, discreteCondProb_eq_div_discreteProb,
      discoJointPMF_prob_unit P_U hPE_c hInd_c u,
      discoJointPMF_prob_factual_unit P_U hPE_c hInd_c
        (fun u' p ↦ Mc.sol u' p .feat = x ∧ Mc.sol u' p .trt = t ∧ Mc.sol u' p .out = y) u,
      discoJointPMF_prob_factual_unit P_U hPE_c hInd_c (fun u' p ↦ Mc.sol u' p .feat = x) u,
      discoJointPMF_prob_factual_unit P_U hPE_c hInd_c
        (fun u' p ↦ Mc.sol u' p .trt = t ∧ Mc.sol u' p .out = y) u,
      mul_div_cancel_left₀ _ hPU_ne, mul_div_cancel_left₀ _ hPU_ne, mul_div_cancel_left₀ _ hPU_ne]
    simp only [Mc, DiscoSCM.sol_ofCoupledFeatureTrtOut_feat,
      DiscoSCM.sol_ofCoupledFeatureTrtOut_trt, DiscoSCM.sol_ofCoupledFeatureTrtOut_out,
      Finset.sum_filter, Fintype.sum_prod_type]
    have hfac : ∀ (q : Bool → Prop) [DecidablePred q] (r : Bool → Bool → Prop)
        [∀ b₂, DecidablePred (r b₂)],
        (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
          if q b₁ ∧ r b₂ b₃ then P_EX b₁ * P_ET b₂ * P_EY b₃ else 0) =
        (∑ b₁ : Bool, if q b₁ then P_EX b₁ else 0) *
          (∑ b₂ : Bool, ∑ b₃ : Bool, if r b₂ b₃ then P_ET b₂ * P_EY b₃ else 0) := by
      intro q _ r _; rw [sum_univ_mul_sum_univ]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      refine Finset.sum_congr rfl fun b₂ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₃ _ ↦ ?_
      by_cases hq : q b₁ <;> by_cases hr : r b₂ b₃ <;> simp [hq, hr]; ring
    rw [hfac (fun b₁ ↦ fX b₁ u = x) (fun b₂ b₃ ↦ fT b₂ u = t ∧ fY (fT b₂ u) b₃ u = y)]; congr 1
    · simp only [Fintype.sum_bool, P_ET, P_EY]; cases u <;> cases x <;> simp [fX] <;> ring
    · have h := hfac (fun _ ↦ True) (fun b₂ b₃ ↦ fT b₂ u = t ∧ fY (fT b₂ u) b₃ u = y)
      simp only [true_and, ↓reduceIte] at h; rw [h, hEX.sum_eq_one, one_mul]
  let D : TwoVarDiscoSCM Bool Bool Bool ℝ ℝ :=
    { unitDist := P_U, trtNoiseDist := P_ET, outNoiseDist := P_EY, f₁ := fT, f₂ := fY }
  have hpropF : D.propensity false = 2 / 3 := by
    rw [TwoVarDiscoSCM.propensity_apply, TwoVarDiscoSCM.trtProb_def, Finset.sum_filter,
      Fintype.sum_bool]; norm_num [D, fT, P_ET]
  have hpropT : D.propensity true = 1 / 3 := by
    rw [TwoVarDiscoSCM.propensity_apply, TwoVarDiscoSCM.trtProb_def, Finset.sum_filter,
      Fintype.sum_bool]; norm_num [D, fT, P_ET]
  have hprob_stratum : discreteProb D.jointPMF
      (fun ω ↦ D.propensity ω.1 = 2 / 3 ∧ D.f₂ 1 ω.2.2 ω.1 = 3) = 1 / 3 := by
    rw [discreteProb_def, Finset.sum_filter, Fintype.sum_prod_type]; simp only [
      Fintype.sum_prod_type, Fintype.sum_bool, hpropF, hpropT, TwoVarDiscoSCM.jointPMF_apply]
    norm_num [D, fY, P_U, P_ET, P_EY]
  have hexp_cf : discreteExp D.jointPMF (fun ω ↦ D.f₂ 1 ω.2.2 ω.1) = 19 / 6 := by
    rw [discreteExp_def, Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type,
      Fintype.sum_bool, TwoVarDiscoSCM.jointPMF_apply]; norm_num [D, fY, P_U, P_ET, P_EY]
  have hpos_D : ∀ u : Bool, 0 < D.trtProb u 1 := fun u ↦ by
    cases u <;> [rw [← TwoVarDiscoSCM.propensity_apply, hpropF];
      rw [← TwoVarDiscoSCM.propensity_apply, hpropT]] <;> norm_num
  let M := DiscoSCM.ofFeatureTrtOut fX fT fY
  let P := discoProdPMF P_U (fun e : Bool × Bool × Bool ↦ P_EX e.1 * P_ET e.2.1 * P_EY e.2.2)
  have hprob_X : discreteProb P (fun ω ↦ M.sol ω.1 ω.2.1 .feat = true) = 1 / 2 := by
    rw [discreteProb_def, Finset.sum_filter, Fintype.sum_prod_type]; simp only [
      Fintype.sum_prod_type, Fintype.sum_bool, M, P, DiscoSCM.sol_ofFeatureTrtOut_feat,
      discoProdPMF_apply]; norm_num [fX, P_U, P_EX, P_ET, P_EY]
  have hcondExp_X : discreteCondExp P
      (fun ω ↦ M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal true 1 0) ω.1 ω.2.2 .out)
      (fun ω ↦ M.sol ω.1 ω.2.1 .feat = true) = 35 / 12 := by
    rw [discreteCondExp_def, ← discreteProb_def P, hprob_X, Finset.sum_filter,
      Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, M, P,
      DiscoSCM.sol_ofFeatureTrtOut_feat, DiscoSCM.counterfactualOutcome_ofFeatureTrtOut_out,
      FeatureTrtOutVar.mkVal_trt, discoProdPMF_apply]; norm_num [fX, fY, P_U, P_EX, P_ET, P_EY]
  have hprob_trace : discreteProb P (fun ω ↦ M.sol ω.1 ω.2.1 .feat = true ∧
      M.sol ω.1 ω.2.1 .trt = 1 ∧ M.sol ω.1 ω.2.1 .out = 3) = 13 / 72 := by
    rw [discreteProb_def, Finset.sum_filter, Fintype.sum_prod_type]; simp only [
      Fintype.sum_prod_type, Fintype.sum_bool, M, P, DiscoSCM.sol_ofFeatureTrtOut_feat,
      DiscoSCM.sol_ofFeatureTrtOut_trt, DiscoSCM.sol_ofFeatureTrtOut_out, discoProdPMF_apply]
    norm_num [fX, fT, fY, P_U, P_EX, P_ET, P_EY]
  have hcondExp_trace : discreteCondExp P
      (fun ω ↦ M.counterfactualOutcome {.trt} (FeatureTrtOutVar.mkVal true 1 0) ω.1 ω.2.2 .out)
      (fun ω ↦ M.sol ω.1 ω.2.1 .feat = true ∧ M.sol ω.1 ω.2.1 .trt = 1 ∧
        M.sol ω.1 ω.2.1 .out = 3) = 107 / 39 := by
    rw [discreteCondExp_def, ← discreteProb_def P, hprob_trace, Finset.sum_filter,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, M, P,
      DiscoSCM.sol_ofFeatureTrtOut_feat, DiscoSCM.sol_ofFeatureTrtOut_trt,
      DiscoSCM.sol_ofFeatureTrtOut_out, DiscoSCM.counterfactualOutcome_ofFeatureTrtOut_out,
      FeatureTrtOutVar.mkVal_trt, discoProdPMF_apply]
    norm_num [fX, fT, fY, P_U, P_EX, P_ET, P_EY]
  refine ⟨hPU, hEX, hET, hEY, hT_bin, hCI_c, hpropF, hpropT, hprob_stratum,
    condProb_trt_one_given_propensity_counterfactual_eq D hET hEY 1 (2 / 3) 3
      (by rw [hprob_stratum]; norm_num),
    condIndep_counterfactual_trt_given_propensity D hET hEY hT_bin 1, hexp_cf, ?_, hprob_X,
    hcondExp_X, ?_, ?_, hprob_trace, hcondExp_trace, ?_⟩
  · rw [← D.exp_counterfactual_eq_ipw_of_pos hET.sum_eq_one hEY.sum_eq_one 1 hpos_D, hexp_cf]
  · rw [discreteCondExp_def, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type,
      Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type, Fintype.sum_bool,
      DiscoSCM.sol_ofCoupledFeatureTrtOut_feat,
      DiscoSCM.counterfactualOutcome_ofCoupledFeatureTrtOut_out, FeatureTrtOutVar.mkVal_trt,
      discoProdPMF_apply]; norm_num [fX, fY, P_U, P_EX, P_ET, P_EY]
  · have hX_ne : discreteProb P (fun ω ↦ fX ω.2.1.1 ω.1 = true) ≠ 0 := by
      have h : discreteProb P (fun ω ↦ fX ω.2.1.1 ω.1 = true) = 1 / 2 := by
        simpa [M] using hprob_X
      rw [h]; norm_num
    have hpos_T : ∀ u : Bool, 0 < ∑ eT ∈ Finset.univ.filter (fun eT ↦ fT eT u = 1), P_ET eT := by
      intro u; have h := hpos_D u; rwa [TwoVarDiscoSCM.trtProb_def] at h
    have hEq := condExp_counterfactual_given_feature_ofFeatureTrtOut fX fT fY P_U
      hEX hET hEY true 1 (fun u _ ↦ hpos_T u) hX_ne
    dsimp only at hEq; rw [← hEq, hcondExp_X]
  · have htr_ne : discreteProb P (fun ω ↦ fX ω.2.1.1 ω.1 = true ∧ fT ω.2.1.2.1 ω.1 = 1 ∧
        fY (fT ω.2.1.2.1 ω.1) ω.2.1.2.2 ω.1 = 3) ≠ 0 := by
      have h : discreteProb P (fun ω ↦ fX ω.2.1.1 ω.1 = true ∧ fT ω.2.1.2.1 ω.1 = 1 ∧
          fY (fT ω.2.1.2.1 ω.1) ω.2.1.2.2 ω.1 = 3) = 13 / 72 := by simpa [M] using hprob_trace
      rw [h]; norm_num
    have hEq := condExp_counterfactual_given_trace_ofFeatureTrtOut fX fT fY
      hPU hEX hET hEY true 1 3 htr_ne
    dsimp only at hEq; rw [← hEq, hcondExp_trace]

end

end Papers.arxiv_2401_15911

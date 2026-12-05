module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, Zhi-Quan Luo, "Prior-dependent
   analysis of posterior sampling reinforcement learning with function approximation",
   arXiv:2403.11175 (v1), https://arxiv.org/abs/2403.11175v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11175.MDP
public import Papers.arxiv_2403_11175.PSRLProcess
public import Papers.arxiv_2403_11175.PSRLCondIndep
public import Papers.arxiv_2403_11175.CumulativePotential

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint Inhabitation Witness for Linear Mixture PSRL

Formalization in Lean with standard axioms of a concrete two-episode, two-stage, two-dimensional
linear mixture PSRL process (`L = 2`, `H = 2`, `d = 2`, `B = 2`) witnessing joint satisfiability
of `IsLinearMixturePSRL`, `AsmpFeature`, `AsmpMutualIndependence`, `AsmpBoundedNorm`,
square-integrability of `θStar`, and non-zero stagewise prior covariances `priorCov ... h ≠ 0`
for Yingru Li and Zhi-Quan Luo, *"Prior-dependent analysis of posterior sampling reinforcement
learning with function approximation"* (`arXiv:2403.11175v1`).

## Main declarations

- `Papers.arxiv_2403_11175.psrl_hypotheses_jointly_inhabited`: non-degenerate joint witness
  satisfying all PSRL process, feature, mutual-independence, bounded-norm, square-integrability,
  and non-vanishing prior covariance assumptions simultaneously.

## Source correspondence

- `sections/pre.tex`: PSRL interaction model, linear mixture
  MDPs, and feature regularity.
- `sections/statement.tex`: ,
  , , `\boldsymbol{\Gamma}_{1, h}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11175

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

section JointWitnessConstruction

private abbrev JwΩ := (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

private def jwPMF1 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
    (by rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1)

private abbrev jwP1 : Measure (Fin 2) := jwPMF1.toMeasure
private abbrev jwP2 : Measure (Fin 2 × Fin 2) := jwP1.prod jwP1
private abbrev jwP : Measure JwΩ := jwP2.prod (jwP2.prod jwP2)

private lemma integral_jwP1 (f : Fin 2 → ℝ) :
    ∫ x : Fin 2, f x ∂jwP1 = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1 := by
  rw [PMF.integral_eq_sum, Fin.sum_univ_two]; simp [jwPMF1, smul_eq_mul]

private lemma integral_jwP_11 (f : Fin 2 → ℝ) :
    ∫ ω : JwΩ, f ω.1.1 ∂jwP = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1 := by
  rw [integral_prod _ Integrable.of_finite]; simp_rw [integral_const, probReal_univ, one_smul]
  rw [integral_prod _ Integrable.of_finite]; simp_rw [integral_const, probReal_univ, one_smul]
  exact integral_jwP1 f

private lemma integral_jwP_12 (f : Fin 2 → ℝ) :
    ∫ ω : JwΩ, f ω.1.2 ∂jwP = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1 := by
  rw [integral_prod _ Integrable.of_finite]; simp_rw [integral_const, probReal_univ, one_smul]
  rw [integral_prod _ Integrable.of_finite]; dsimp only
  rw [integral_const, probReal_univ, one_smul]; exact integral_jwP1 f

private def jwPhi (_ _ a s' : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if a = 0 then (if s' = 0 then WithLp.toLp 2 ![1 / 2, 0] else WithLp.toLp 2 ![0, 1 / 2])
  else (if s' = 0 then WithLp.toLp 2 ![0, 1 / 2] else WithLp.toLp 2 ![1 / 2, 0])

private def jwVec (c : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if c = 0 then WithLp.toLp 2 ![2, 0] else WithLp.toLp 2 ![0, 2]

private def jwParam (c₀ c₁ h : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if h.1 = 0 then jwVec c₀ else jwVec c₁

private def jwθStar (h : Fin 2) (ω : JwΩ) : EuclideanSpace ℝ (Fin 2) :=
  jwParam ω.1.1 ω.1.2 h

private lemma jwVec_norm (c : Fin 2) : ‖jwVec c‖ = 2 := by
  fin_cases c <;> simp [jwVec, PiLp.norm_eq_of_L2, Fin.sum_univ_two]

private lemma jwVec_inner_jwPhi (c h s a s' : Fin 2) :
    ⟪jwVec c, jwPhi h s a s'⟫_ℝ = if s' = c + a then 1 else 0 := by
  fin_cases c <;> fin_cases a <;> fin_cases s' <;>
    simp [jwVec, jwPhi, PiLp.inner_apply, Fin.sum_univ_two]

private def jwWeight (Θ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (h s a s' : Fin 2) : ℝ :=
  max 0 ⟪Θ h, jwPhi h s a s'⟫_ℝ

private def jwM_lin (Θ : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    FiniteHorizonMDP (Fin 2) (Fin 2) 2 where
  transition h s a :=
    if (∑ s' : Fin 2, jwWeight Θ h s a s') = 1 then
      Measure.count.withDensity (fun s' ↦ ENNReal.ofReal (jwWeight Θ h s a s'))
    else Measure.dirac 0
  isProbabilityMeasure_transition h s a := by
    by_cases hsum : (∑ s' : Fin 2, jwWeight Θ h s a s') = 1
    · simp only [hsum, ↓reduceIte]; refine ⟨?_⟩
      have hnn : ∀ s' : Fin 2, 0 ≤ jwWeight Θ h s a s' := fun s' ↦ le_max_left _ _
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_count,
        tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun s' _ ↦ hnn s'), hsum,
        ENNReal.ofReal_one]
    · simp only [hsum, ↓reduceIte]; infer_instance
  measurable_transition _ := measurable_of_finite _
  reward h s _ := if h.1 = 1 ∧ s = 1 then 1 else 0
  measurable_reward _ := measurable_of_finite _
  reward_mem_Icc _ _ _ := by split_ifs <;> simp
  initDist := Measure.dirac 0
  isProbabilityMeasure_initDist := inferInstance

private lemma jwM_lin_param_transition (c₀ c₁ h s a : Fin 2) :
    (jwM_lin (jwParam c₀ c₁)).transition h s a =
      Measure.dirac ((if h.1 = 0 then c₀ else c₁) + a) := by
  let t : Fin 2 := (if h.1 = 0 then c₀ else c₁) + a
  have hwt : ∀ s' : Fin 2, jwWeight (jwParam c₀ c₁) h s a s' = if s' = t then 1 else 0 :=
    fun s' ↦ by
      by_cases hh : h.1 = 0 <;>
      · simp only [jwWeight, jwParam, hh, ↓reduceIte, jwVec_inner_jwPhi, t]
        split_ifs <;> norm_num
  have hsum : (∑ s' : Fin 2, jwWeight (jwParam c₀ c₁) h s a s') = 1 := by simp_rw [hwt]; simp
  ext u _
  dsimp only [jwM_lin]; simp only [hsum, ↓reduceIte]
  rw [withDensity_apply _ MeasurableSet.of_discrete,
    ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype,
    Finset.sum_eq_single t (fun b _ hb ↦ by simp [hwt b, hb]) (by simp)]
  change u.indicator (fun s' ↦ ENNReal.ofReal (jwWeight (jwParam c₀ c₁) h s a s')) t =
    Measure.dirac t u
  rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases ht : t ∈ u <;> simp [ht, hwt t]

private lemma jwM_lin_isLinearMixture (c₀ c₁ : Fin 2) :
    IsLinearMixtureKernel Measure.count jwPhi (jwM_lin (jwParam c₀ c₁)) (jwParam c₀ c₁) := by
  intro h s a V _ _
  rw [valueCorFeat_apply, integral_count, Fin.sum_univ_two, inner_add_right, inner_smul_right,
    inner_smul_right, jwM_lin_param_transition, integral_dirac]
  by_cases hh : h.1 = 0
  · simp only [jwParam, hh, ↓reduceIte, jwVec_inner_jwPhi]; fin_cases c₀ <;> fin_cases a <;> simp
  · simp only [jwParam, hh, ↓reduceIte, jwVec_inner_jwPhi]; fin_cases c₁ <;> fin_cases a <;> simp

private lemma jwPhi_asmpFeature : AsmpFeature Measure.count jwPhi := by
  intro h s a V _ hV_Icc
  rw [valueCorFeat_apply, integral_count, Fin.sum_univ_two]
  have h0 := (Set.mem_Icc).mp (hV_Icc 0)
  have h1 := (Set.mem_Icc).mp (hV_Icc 1)
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  by_cases ha : a = 0 <;>
  · simp [ha, jwPhi, abs_of_nonneg h0.1, abs_of_nonneg h1.1]; nlinarith [h0.2, h1.2]

private def jwEvalPol (p : Fin 2) : DetPolicy (Fin 2) (Fin 2) 2 where
  act h _ := if h.1 = 0 then p + 1 else 0
  measurable_act _ := measurable_of_finite _

private def jwOptPol (Θ : Fin 2 → EuclideanSpace ℝ (Fin 2)) : Fin 2 :=
  if ((jwM_lin Θ).transition 0 0 0).real {1} <
      ((jwM_lin Θ).transition 0 0 1).real {1} then 0 else 1

private lemma jwM_lin_valFun_one (Θ : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (π' : DetPolicy (Fin 2) (Fin 2) 2) (s : Fin 2) :
    valFun (jwM_lin Θ) π' 1 s = if s = 1 then 1 else 0 := by
  rw [valFun_succ_of_lt _ _ (by decide : 1 < 2) s, show (1 + 1 : ℕ) = 2 from rfl,
    show valFun (jwM_lin Θ) π' 2 = 0 from funext fun s' ↦ valFun_horizon _ _ s',
    kernelOp_zero, add_zero]
  simp [jwM_lin]

private lemma jwOptPol_isOptimal (Θ : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    IsOptimalPolicy (jwM_lin Θ) (jwEvalPol (jwOptPol Θ)) := by
  refine isOptimalPolicy_of_bellman_greedy (jwM_lin Θ) (jwEvalPol (jwOptPol Θ)) fun h s a ↦ ?_
  by_cases hh : h = 0
  · subst hh
    rw [qValFun_apply, valFun_eq_qValFun, qValFun_apply]
    simp only [Fin.val_zero, zero_add, jwM_lin_valFun_one, kernelOp_apply]
    rw [show (jwM_lin Θ).reward 0 s a = 0 by simp [jwM_lin],
      show (jwM_lin Θ).reward 0 s _ = 0 by simp [jwM_lin], zero_add, zero_add,
      show (jwM_lin Θ).transition 0 s a = (jwM_lin Θ).transition 0 0 a from rfl,
      show (jwM_lin Θ).transition 0 s _ = (jwM_lin Θ).transition 0 0 _ from rfl]
    have hint_eq : ∀ a' : Fin 2,
        (∫ s' : Fin 2, (if s' = 1 then (1 : ℝ) else 0) ∂((jwM_lin Θ).transition 0 0 a')) =
          ((jwM_lin Θ).transition 0 0 a').real {1} := fun a' ↦ by
      rw [integral_fintype .of_finite, Fin.sum_univ_two]; simp [smul_eq_mul]
    rw [show (jwEvalPol (jwOptPol Θ)).act 0 s = jwOptPol Θ + 1 from rfl,
      hint_eq a, hint_eq (jwOptPol Θ + 1)]
    dsimp only [jwOptPol]
    split_ifs with hlt <;> fin_cases a <;>
      first | exact le_rfl | exact hlt.le | exact not_lt.mp hlt
  · have hh1 : h = 1 := by omega
    subst hh1
    rw [qValFun_apply, valFun_eq_qValFun, qValFun_apply,
      show ((1 : Fin 2).1 + 1 : ℕ) = 2 from rfl,
      show valFun (jwM_lin Θ) (jwEvalPol (jwOptPol Θ)) 2 = 0 from
        funext fun s' ↦ valFun_horizon _ _ s']
    simp_rw [kernelOp_zero, add_zero]; rfl

private lemma measurable_jwReal_transition (h s a s' : Fin 2) :
    Measurable (fun Θ : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
      ((jwM_lin Θ).transition h s a).real {s'}) := by
  have hwt : ∀ t : Fin 2, Measurable (fun Θ : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
      jwWeight Θ h s a t) := fun t ↦
    (continuous_const.max ((continuous_apply h).inner continuous_const)).measurable
  let S1 : Set (Fin 2 → EuclideanSpace ℝ (Fin 2)) := {Θ | (∑ t : Fin 2, jwWeight Θ h s a t) = 1}
  have hS1 : MeasurableSet S1 :=
    measurableSet_eq_fun (Finset.measurable_sum _ fun t _ ↦ hwt t) measurable_const
  have heq : (fun Θ : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
      ((jwM_lin Θ).transition h s a).real {s'}) =
      fun Θ ↦ if Θ ∈ S1 then jwWeight Θ h s a s' else if s' = 0 then 1 else 0 := by
    ext Θ; dsimp only [jwM_lin]; simp only [S1, Set.mem_ofPred_eq]
    by_cases hsum : (∑ t : Fin 2, jwWeight Θ h s a t) = 1
    · simp only [hsum, ↓reduceIte, measureReal_def]
      rw [withDensity_apply _ (MeasurableSet.singleton s'), lintegral_singleton,
        Measure.count_singleton, mul_one]
      exact ENNReal.toReal_ofReal (le_max_left _ _)
    · simp only [hsum, ↓reduceIte, measureReal_def,
        Measure.dirac_apply' _ (MeasurableSet.singleton s')]
      by_cases hs0 : s' = 0 <;> simp [hs0]
  rw [heq]; exact Measurable.ite hS1 (hwt s') measurable_const

private lemma measurable_jwOptPol : Measurable jwOptPol :=
  Measurable.ite (measurableSet_lt (measurable_jwReal_transition 0 0 0 1)
    (measurable_jwReal_transition 0 0 1 1)) measurable_const measurable_const

private lemma jwParam_isOptimal (c₀ c₁ : Fin 2) :
    IsOptimalPolicy (jwM_lin (jwParam c₀ c₁)) (jwEvalPol c₀) := by
  have hopt : jwOptPol (jwParam c₀ c₁) = c₀ := by
    dsimp only [jwOptPol]; rw [jwM_lin_param_transition, jwM_lin_param_transition]
    fin_cases c₀ <;>
      simp [measureReal_def, Measure.dirac_apply' _ (MeasurableSet.singleton (1 : Fin 2))]
  have h := jwOptPol_isOptimal (jwParam c₀ c₁)
  rwa [hopt] at h

private lemma jwθStar_asmpMutualIndep : AsmpMutualIndependence jwP jwθStar := by
  have h11_12 : IndepFun (fun ω : JwΩ ↦ ω.1.1) (fun ω : JwΩ ↦ ω.1.2) jwP := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B _ _
    have hfst : ∀ S : Set (Fin 2 × Fin 2), jwP (Prod.fst ⁻¹' S) = jwP2 S := fun S ↦ by
      rw [show (Prod.fst : JwΩ → Fin 2 × Fin 2) ⁻¹' S = S ×ˢ Set.univ by ext ω; simp,
        Measure.prod_prod, measure_univ, mul_one]
    rw [show (fun ω : JwΩ ↦ ω.1.1) ⁻¹' A ∩ (fun ω : JwΩ ↦ ω.1.2) ⁻¹' B =
        Prod.fst ⁻¹' (A ×ˢ B) by ext ω; simp,
      show (fun ω : JwΩ ↦ ω.1.1) ⁻¹' A = Prod.fst ⁻¹' (A ×ˢ Set.univ) by ext ω; simp,
      show (fun ω : JwΩ ↦ ω.1.2) ⁻¹' B = Prod.fst ⁻¹' (Set.univ ×ˢ B) by ext ω; simp,
      hfst, hfst, hfst, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
      mul_one, one_mul]
  have h01 : IndepFun (jwθStar 0) (jwθStar 1) jwP :=
    h11_12.comp (measurable_of_finite jwVec) (measurable_of_finite jwVec)
  rw [asmpMutualIndependence_iff, iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S u hu
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · rw [show S = {0, 1} by ext i; fin_cases i <;> simp [h0, h1]]
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.iInter_iInter_eq_or_left,
      Set.iInter_iInter_eq_left, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    exact h01.measure_inter_preimage_eq_mul _ _ (hu 0 h0) (hu 1 h1)
  · rw [show S = {0} by ext i; fin_cases i <;> simp [h0, h1]]; simp
  · rw [show S = {1} by ext i; fin_cases i <;> simp [h0, h1]]; simp
  · rw [show S = ∅ by ext i; fin_cases i <;> simp [h0, h1]]; simp

private lemma integral_jwθStar_zero (h : Fin 2) (f : ℝ → ℝ) :
    ∫ ω, f (jwθStar h ω 0) ∂jwP = (1 / 2 : ℝ) * f 2 + (1 / 2 : ℝ) * f 0 := by
  have hf (c : Fin 2) : f (jwVec c 0) = if c = 0 then f 2 else f 0 := by
    by_cases hc : c = 0 <;> simp [jwVec, hc]
  by_cases hh : h = 0
  · subst hh; simp only [jwθStar, jwParam, Fin.val_zero, ↓reduceIte, hf]
    exact integral_jwP_11 (fun c : Fin 2 ↦ if c = 0 then f 2 else f 0)
  · have hh1 : h = 1 := by omega
    subst hh1; simp only [jwθStar, jwParam, Fin.val_one, one_ne_zero, ↓reduceIte, hf]
    exact integral_jwP_12 (fun c : Fin 2 ↦ if c = 0 then f 2 else f 0)

private lemma jw_priorCov_ne_zero (h : Fin 2) : priorCov jwP jwθStar h ≠ 0 := by
  have hproj : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hmem : MemLp ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ∘ jwθStar h) 2 jwP :=
    MemLp.of_bound (measurable_of_finite (α := JwΩ) _).aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ (PiLp.norm_apply_le (jwθStar h ω) 0).trans_eq (by
        by_cases hh : h = 0 <;> simp [jwθStar, jwParam, hh, jwVec_norm]))
  have hcov00 : priorCov jwP jwθStar h 0 0 = 1 := by
    rw [priorCov_apply, covariance_map hproj.aestronglyMeasurable hproj.aestronglyMeasurable
      (measurable_of_finite (jwθStar h)).aemeasurable, covariance_eq_sub hmem hmem]
    dsimp only [Function.comp_apply, Pi.mul_apply]
    have hm1 : ∫ ω, jwθStar h ω 0 ∂jwP = 1 := by simpa using integral_jwθStar_zero h id
    have hm2 : ∫ ω, jwθStar h ω 0 * jwθStar h ω 0 ∂jwP = 2 := by
      simpa using integral_jwθStar_zero h (fun x ↦ x * x)
    rw [hm1, hm2]; norm_num
  intro heq; have h00 := congrFun (congrFun heq 0) 0
  rw [hcov00, Matrix.zero_apply] at h00; exact one_ne_zero h00

private def jwU (ℓ : Fin 2) (ω : JwΩ) : Fin 2 × Fin 2 := if ℓ.1 = 0 then ω.2.1 else ω.2.2
private def jwa_aux (p h : Fin 2) : Fin 2 := if h.1 = 0 then p + 1 else 0
private def jws0 (j : Fin 3) (ω : JwΩ) : Fin 2 :=
  if j.1 = 0 then 0 else if j.1 = 1 then ω.1.1 + jwa_aux ω.2.1.1 0
  else ω.1.2 + jwa_aux ω.2.1.1 1
private def jwπ (ℓ : Fin 2) (ω : JwΩ) : Fin 2 :=
  if ℓ.1 = 0 then ω.2.1.1 else jws0 1 ω + jwa_aux ω.2.1.1 0
private def jws (ℓ : Fin 2) (j : Fin 3) (ω : JwΩ) : Fin 2 :=
  if j.1 = 0 then 0 else if j.1 = 1 then ω.1.1 + jwa_aux (jwπ ℓ ω) 0
  else ω.1.2 + jwa_aux (jwπ ℓ ω) 1
private def jwa (ℓ h : Fin 2) (ω : JwΩ) : Fin 2 :=
  (jwEvalPol (jwπ ℓ ω)).act h (jws ℓ h.castSucc ω)
private def jwθHat (ℓ h : Fin 2) (ω : JwΩ) : EuclideanSpace ℝ (Fin 2) :=
  if ℓ.1 = 0 then jwParam ω.2.1.1 ω.2.1.2 h
  else jwParam (jws 0 1 ω + jwa 0 0 ω) (jws 0 2 ω + jwa 0 1 ω) h
private def jwVhat (ℓ : Fin 2) (j : Fin 4) (ω : JwΩ) : Fin 2 → ℝ :=
  fun s' ↦ valFun (jwM_lin (fun h ↦ jwθHat ℓ h ω)) (jwEvalPol (jwπ ℓ ω)) j.1 s'

private lemma jw_fin2_add_cancel (x y : Fin 2) : (x + y) + y = x := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma jwθHat_one_eq_jwθStar (h : Fin 2) (ω : JwΩ) : jwθHat 1 h ω = jwθStar h ω := by
  simp only [jwθHat, show (1 : Fin 2).1 ≠ 0 by decide, ↓reduceIte,
    show jws 0 1 ω = ω.1.1 + jwa_aux ω.2.1.1 0 from rfl,
    show jws 0 2 ω = ω.1.2 + jwa_aux ω.2.1.1 1 from rfl,
    show jwa 0 0 ω = jwa_aux ω.2.1.1 0 from rfl,
    show jwa 0 1 ω = jwa_aux ω.2.1.1 1 from rfl, jw_fin2_add_cancel, jwθStar]

private lemma jw_indep_one :
    IndepFun (fun ω : JwΩ ↦ ω.2.2) (fun ω : JwΩ ↦ (ω.1, ω.2.1)) jwP := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
  let f1 : JwΩ → Fin 2 × Fin 2 := fun ω ↦ ω.2.2
  let f2 : JwΩ → (Fin 2 × Fin 2) × (Fin 2 × Fin 2) := fun ω ↦ (ω.1, ω.2.1)
  have h12 : jwP (f1 ⁻¹' A ∩ f2 ⁻¹' B) =
      ∫⁻ x : Fin 2 × Fin 2, jwP2 (Prod.mk x ⁻¹' B) * jwP2 A ∂jwP2 := by
    rw [Measure.prod_apply ((hA.preimage (measurable_of_finite _)).inter
      (hB.preimage (measurable_of_finite _)))]
    refine lintegral_congr fun x ↦ ?_
    rw [show Prod.mk x ⁻¹' (f1 ⁻¹' A ∩ f2 ⁻¹' B) = (Prod.mk x ⁻¹' B) ×ˢ A by
      ext y; simp [f1, f2, and_comm], Measure.prod_prod]
  have hB_meas : ∫⁻ x : Fin 2 × Fin 2, jwP2 (Prod.mk x ⁻¹' B) ∂jwP2 = jwP (f2 ⁻¹' B) := by
    rw [Measure.prod_apply (hB.preimage (measurable_of_finite _))]
    refine lintegral_congr fun x ↦ ?_
    rw [show Prod.mk x ⁻¹' (f2 ⁻¹' B) = (Prod.mk x ⁻¹' B) ×ˢ Set.univ by ext y; simp [f2],
      Measure.prod_prod, measure_univ, mul_one]
  have hA_meas : jwP (f1 ⁻¹' A) = jwP2 A := by
    rw [show f1 ⁻¹' A = Set.univ ×ˢ (Set.univ ×ˢ A) by ext ω; simp [f1],
      Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, one_mul]
  rw [h12, lintegral_mul_const _ (measurable_measure_prodMk_left hB), hB_meas, hA_meas, mul_comm]

private lemma jws_succ_formula (ℓ h : Fin 2) (ω : JwΩ) :
    jws ℓ h.succ ω = (if (jwθStar h ω) 0 = 2 then (0 : Fin 2) else 1) + jwa ℓ h ω := by
  have hcoord : ∀ c : Fin 2, (if (jwVec c) 0 = 2 then (0 : Fin 2) else 1) = c := fun c ↦ by
    fin_cases c <;> simp [jwVec]
  by_cases hh : h = 0
  · subst hh; simp [jws, jwa, jwEvalPol, jwa_aux, jwθStar, jwParam, hcoord]
  · have hh1 : h = 1 := by omega
    subst hh1; simp [jws, jwa, jwEvalPol, jwa_aux, jwθStar, jwParam, hcoord]

private lemma jw_isLinearMixturePSRL :
    IsLinearMixturePSRL Measure.count jwPhi jwM_lin jwEvalPol (fun v ↦ v) jwP
      jwθStar jwU jwθHat jwπ jwVhat jws jwa := by
  refine ⟨fun _ ↦ measurable_of_finite _, fun _ ↦ measurable_of_finite _, ?_,
    fun _ ↦ measurable_of_finite _, fun _ ↦ measurable_of_finite _,
    fun _ _ ↦ measurable_of_finite _, fun _ ↦ measurable_of_finite _,
    fun _ _ ↦ measurable_of_finite _, fun _ _ ↦ measurable_of_finite _,
    fun _ _ ↦ measurable_of_finite _, fun _ _ ↦ ⟨rfl, rfl⟩,
    fun ω ↦ jwM_lin_isLinearMixture ω.1.1 ω.1.2, fun ℓ ω ↦ ?_,
    ⟨jwOptPol, jwOptPol_isOptimal, measurable_jwOptPol⟩,
    fun ℓ ω ↦ ?_, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun ℓ ↦ ?_, fun ℓ h ↦ ?_, fun ℓ ↦ ?_, fun ℓ j ↦ ?_,
    fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ _ ↦ ?_, fun ℓ h hm ↦ ?_, fun ℓ h g _ _ ↦ ?_⟩
  · have heq : (fun q : (Fin 2 → ℝ) × Fin 2 ↦ q.1 q.2) =
        fun q ↦ if q.2 = 0 then q.1 0 else q.1 1 :=
      funext fun ⟨_, q2⟩ ↦ by fin_cases q2 <;> rfl
    rw [heq]
    exact Measurable.ite (measurable_snd (MeasurableSet.singleton 0))
      ((measurable_pi_apply 0).comp measurable_fst) ((measurable_pi_apply 1).comp measurable_fst)
  · by_cases hℓ : ℓ = 0
    · subst hℓ; exact jwM_lin_isLinearMixture ω.2.1.1 ω.2.1.2
    · have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      rw [show (fun h ↦ jwθHat 1 h ω) = jwParam ω.1.1 ω.1.2 from
        funext fun h ↦ jwθHat_one_eq_jwθStar h ω]
      exact jwM_lin_isLinearMixture ω.1.1 ω.1.2
  · by_cases hℓ : ℓ = 0
    · subst hℓ; exact jwParam_isOptimal ω.2.1.1 ω.2.1.2
    · have hℓ1 : ℓ = 1 := by omega
      subst hℓ1; exact jwParam_isOptimal (jwπ 1 ω) (jws 0 2 ω + jwa 0 1 ω)
  · by_cases hℓ : ℓ = 0
    · subst hℓ
      have h0 : (fun ω : JwΩ ↦ (fun h ↦ jwθStar h ω, obsHistMap jws jwa (0 : Fin 2).castSucc ω,
          algHistMap jwU (0 : Fin 2).castSucc ω)) =
          (fun x : Fin 2 × Fin 2 ↦ (jwParam x.1 x.2,
            obsHistMap jws jwa 0 ((0, 0), (0, 0), (0, 0)),
            algHistMap jwU 0 ((0, 0), (0, 0), (0, 0)))) ∘ Prod.fst := by
        funext ω; refine Prod.ext rfl (Prod.ext ?_ ?_) <;> exact funext fun i ↦ Fin.elim0 i
      have hf : Measurable (fun x : Fin 2 × Fin 2 ↦ (jwParam x.1 x.2,
          obsHistMap jws jwa 0 ((0, 0), (0, 0), (0, 0)),
          algHistMap jwU 0 ((0, 0), (0, 0), (0, 0)))) := measurable_of_finite _
      change jwU 0 ⟂ᵢ[jwP] _; rw [h0, show jwU 0 = Prod.fst ∘ Prod.snd from rfl]
      exact (indepFun_prod hf measurable_fst).symm
    · have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      have h1 : (fun ω : JwΩ ↦ (fun h ↦ jwθStar h ω, obsHistMap jws jwa (1 : Fin 2).castSucc ω,
          algHistMap jwU (1 : Fin 2).castSucc ω)) =
          (fun p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ↦ (jwParam p.1.1 p.1.2,
            fun (_ : Fin 1) ↦ (fun j : Fin 3 ↦ jws0 j ((p.1, p.2, (0, 0)) : JwΩ),
              fun h : Fin 2 ↦ jwa_aux p.2.1 h), fun (_ : Fin 1) ↦ p.2)) ∘
            (fun ω : JwΩ ↦ (ω.1, ω.2.1)) := by
        funext ω; refine Prod.ext rfl (Prod.ext ?_ ?_)
        · funext i; rcases Fin.eq_zero i with rfl
          exact Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
        · funext i; rcases Fin.eq_zero i with rfl; rfl
      change jwU 1 ⟂ᵢ[jwP] _; rw [h1, show jwU 1 = fun ω ↦ ω.2.2 from rfl]
      exact jw_indep_one.comp measurable_id (measurable_of_finite _)
  · by_cases hℓ : ℓ = 0
    · subst hℓ
      rw [show jwθHat 0 h = (fun x : Fin 2 × Fin 2 ↦ jwParam x.1 x.2 h) ∘ jwU 0 from rfl]
      exact ((measurable_of_finite _).comp (comap_measurable (jwU 0))).mono le_sup_right le_rfl
    · have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      rw [show jwθHat 1 h = (fun H : Fin 1 → (Fin 3 → Fin 2) × (Fin 2 → Fin 2) ↦
          jwParam ((H 0).1 1 + (H 0).2 0) ((H 0).1 2 + (H 0).2 1) h) ∘
          obsHistMap jws jwa (1 : Fin 2).castSucc from rfl]
      exact ((measurable_of_finite _).comp (comap_measurable _)).mono le_sup_left le_rfl
  · by_cases hℓ : ℓ = 0
    · subst hℓ; rw [show jwπ 0 = Prod.fst ∘ jwU 0 from rfl]
      exact (measurable_fst.comp (comap_measurable (jwU 0))).mono le_sup_right le_rfl
    · have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      rw [show jwπ 1 = (fun H : Fin 1 → (Fin 3 → Fin 2) × (Fin 2 → Fin 2) ↦
          (H 0).1 1 + (H 0).2 0) ∘ obsHistMap jws jwa (1 : Fin 2).castSucc from rfl]
      exact ((measurable_of_finite _).comp (comap_measurable _)).mono
        (le_sup_left.trans le_sup_left) le_rfl
  · by_cases hℓ : ℓ = 0
    · subst hℓ
      rw [show jwVhat 0 j = (fun x : Fin 2 × Fin 2 ↦ fun s' ↦
          valFun (jwM_lin (jwParam x.1 x.2)) (jwEvalPol x.1) j.1 s') ∘ jwU 0 from rfl]
      exact ((measurable_of_finite _).comp (comap_measurable (jwU 0))).mono le_sup_right le_rfl
    · have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      rw [show jwVhat 1 j = (fun H : Fin 1 → (Fin 3 → Fin 2) × (Fin 2 → Fin 2) ↦ fun s' ↦
          valFun (jwM_lin (fun h ↦ jwParam ((H 0).1 1 + (H 0).2 0)
            ((H 0).1 2 + (H 0).2 1) h)) (jwEvalPol ((H 0).1 1 + (H 0).2 0)) j.1 s') ∘
          obsHistMap jws jwa (1 : Fin 2).castSucc from rfl]
      exact ((measurable_of_finite _).comp (comap_measurable _)).mono
        (le_sup_left.trans le_sup_left) le_rfl
  · by_cases hℓ : ℓ = 0
    · subst hℓ
      have hmap_fst : jwP.map (Prod.fst : JwΩ → Fin 2 × Fin 2) = jwP2 := by
        dsimp only [jwP]; rw [Measure.map_fst_prod, measure_univ, one_smul]
      have hmap_u0 : jwP.map ((Prod.fst ∘ Prod.snd) : JwΩ → Fin 2 × Fin 2) = jwP2 := by
        rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
      have hmap : jwP.map (fun ω h ↦ jwθHat 0 h ω) = jwP.map (fun ω h ↦ jwθStar h ω) := by
        rw [show (fun ω h ↦ jwθHat 0 h ω) =
            (fun x : Fin 2 × Fin 2 ↦ jwParam x.1 x.2) ∘ (Prod.fst ∘ Prod.snd) from rfl,
          show (fun ω h ↦ jwθStar h ω) =
            (fun x : Fin 2 × Fin 2 ↦ jwParam x.1 x.2) ∘ Prod.fst from rfl,
          ← Measure.map_map (measurable_of_finite _) (measurable_fst.comp measurable_snd),
          ← Measure.map_map (measurable_of_finite _) measurable_fst, hmap_u0, hmap_fst]
      let H₀ := obsHistMap jws jwa (0 : Fin 2).castSucc
      let c₀ := obsHistMap jws jwa 0 ((0, 0), (0, 0), (0, 0))
      have hH₀ : ∀ ω : JwΩ, H₀ ω = c₀ := fun _ ↦ funext fun i ↦ Fin.elim0 i
      let mk : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → _ := fun y ↦ (c₀, y)
      have hmk : Measurable mk := measurable_const.prodMk measurable_id
      have hjoint : jwP.map (fun ω ↦ (H₀ ω, fun h ↦ jwθHat 0 h ω)) =
          jwP.map (fun ω ↦ (H₀ ω, fun h ↦ jwθStar h ω)) := by
        rw [show (fun ω ↦ (H₀ ω, fun h ↦ jwθHat 0 h ω)) = mk ∘ (fun ω h ↦ jwθHat 0 h ω) from
            funext fun ω ↦ Prod.ext (hH₀ ω) rfl,
          show (fun ω ↦ (H₀ ω, fun h ↦ jwθStar h ω)) = mk ∘ (fun ω h ↦ jwθStar h ω) from
            funext fun ω ↦ Prod.ext (hH₀ ω) rfl,
          ← Measure.map_map hmk (measurable_of_finite _),
          ← Measure.map_map hmk (measurable_of_finite _), hmap]
      have hcomp := (condDistrib_ae_eq_iff_measure_eq_compProd (μ := jwP)
        (measurable_of_finite H₀).aemeasurable
        (measurable_of_finite (fun ω h ↦ jwθStar h ω)).aemeasurable
        (condDistrib (fun ω h ↦ jwθStar h ω) H₀ jwP)).mp EventuallyEq.rfl
      exact condDistrib_ae_eq_of_measure_eq_compProd (measurable_of_finite H₀).aemeasurable
        (measurable_of_finite (fun ω h ↦ jwθHat 0 h ω)).aemeasurable (hjoint.trans hcomp)
    · have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      rw [show (fun ω h ↦ jwθHat 1 h ω) = fun ω h ↦ jwθStar h ω from
        funext fun ω ↦ funext fun h ↦ jwθHat_one_eq_jwθStar h ω]
  · rw [show jws ℓ 0 = fun _ ↦ (0 : Fin 2) from rfl]; exact indepFun_const_left 0 _
  · rw [show jws ℓ 0 = fun _ ↦ (0 : Fin 2) from rfl, Measure.map_const, measure_univ, one_smul]
    rfl
  · have hm_sub : MeasurableSpace.comap (jws ℓ h.succ) inferInstance ≤
        MeasurableSpace.comap (fun ω ↦ (jwθStar h ω, jws ℓ h.castSucc ω, jwa ℓ h ω))
          inferInstance := by
      let f : EuclideanSpace ℝ (Fin 2) × Fin 2 × Fin 2 → Fin 2 :=
        fun q ↦ (if q.1 0 = 2 then (0 : Fin 2) else 1) + q.2.2
      have hproj : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
      have hf_meas : Measurable f := (Measurable.ite (measurableSet_eq_fun
        (hproj.comp measurable_fst) measurable_const) measurable_const measurable_const).add
        (measurable_snd.comp measurable_snd)
      rw [show jws ℓ h.succ = f ∘ (fun ω ↦ (jwθStar h ω, jws ℓ h.castSucc ω, jwa ℓ h ω)) from
        funext (jws_succ_formula ℓ h), ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hf_meas.comap_le
    exact (condIndep_self_right hm (measurable_of_finite _).comap_le hm_sub).symm
  · let F := fun ω : JwΩ ↦ (fun j ↦ jwθStar j ω, obsHistMap jws jwa ℓ.castSucc ω,
      algHistMap jwU ℓ.castSucc ω, jwU ℓ ω, stageObsMap jws jwa jwVhat ℓ h.castSucc ω)
    let T := (Fin 2 → EuclideanSpace ℝ (Fin 2)) ×
      ((i : Fin ℓ.castSucc.1) → (Fin 3 → Fin 2) × (Fin 2 → Fin 2)) ×
      ((i : Fin ℓ.castSucc.1) → Fin 2 × Fin 2) × (Fin 2 × Fin 2) ×
      ((j : Fin (h.castSucc.1 + 1)) → Fin 2 × (Unit ⊕ Fin 2) × (Fin 2 → ℝ))
    let f_next : T → Fin 2 := fun z ↦ (if (z.1 h) 0 = 2 then (0 : Fin 2) else 1) +
      Sum.elim (fun _ ↦ (0 : Fin 2)) id (z.2.2.2.2 ⟨h.1, Nat.lt_succ_self h.1⟩).2.1
    have hf_next_meas : Measurable f_next := by
      have hproj : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
      have hθ : Measurable (fun z : T ↦ (z.1 h) 0) :=
        hproj.comp ((measurable_pi_apply h).comp measurable_fst)
      have hact : Measurable (fun z : T ↦ (z.2.2.2.2 ⟨h.1, Nat.lt_succ_self h.1⟩).2.1) :=
        (measurable_fst.comp measurable_snd).comp ((measurable_pi_apply _).comp
          (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
      exact (Measurable.ite (measurableSet_eq_fun hθ measurable_const) measurable_const
        measurable_const).add ((measurable_const.sumElim measurable_id).comp hact)
    have hnext_eq : jws ℓ h.succ = f_next ∘ F := by
      funext ω
      dsimp only [Function.comp_apply, f_next, F, stageObsMap_def, stageStepMap_def,
        Fin.val_castSucc]
      simp only [h.isLt, ↓reduceDIte, Sum.elim_inr, id_eq, Fin.eta]
      exact jws_succ_formula ℓ h ω
    have hsm : StronglyMeasurable[MeasurableSpace.comap F inferInstance]
        (fun ω ↦ g (jws ℓ h.succ ω)) := by
      rw [show (fun ω ↦ g (jws ℓ h.succ ω)) = (g ∘ f_next) ∘ F by ext ω; simp [hnext_eq]]
      exact ((measurable_of_finite g).comp hf_next_meas).comp (comap_measurable F)
        |>.stronglyMeasurable
    change jwP[fun ω ↦ g (jws ℓ h.succ ω) | MeasurableSpace.comap F inferInstance] =ᵐ[jwP] _
    rw [condExp_of_stronglyMeasurable (measurable_of_finite F).comap_le hsm Integrable.of_finite]
    refine EventuallyEq.of_eq (funext fun ω ↦ ?_)
    rw [show (fun j ↦ jwθStar j ω) = jwParam ω.1.1 ω.1.2 from rfl,
      jwM_lin_param_transition, integral_dirac]
    fin_cases ℓ <;> fin_cases h <;> simp [jws, jwa, jwEvalPol, jwa_aux]

end JointWitnessConstruction

/-- Non-degenerate joint inhabitation witness (`L = 2`, `H = 2`, `d = 2`, `B = 2`) showing that
`IsLinearMixturePSRL`, `AsmpFeature`, `AsmpMutualIndependence`, `AsmpBoundedNorm`,
square-integrability of `θStar`, and non-zero prior covariances (`priorCov ... h ≠ 0` for every
`h : Fin H`) hold simultaneously without vacuity. -/
theorem psrl_hypotheses_jointly_inhabited :
    ∃ (S A Ω 𝒰 Pol 𝒱 : Type)
      (_ : MeasurableSpace S) (_ : MeasurableSpace A)
      (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (_ : MeasurableSpace 𝒰) (_ : MeasurableSpace Pol) (_ : MeasurableSpace 𝒱)
      (L H d : ℕ) (ν : Measure S) (_ : SFinite ν)
      (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
      (M_lin : (Fin H → EuclideanSpace ℝ (Fin d)) → FiniteHorizonMDP S A H)
      (evalPol : Pol → DetPolicy S A H) (evalVal : 𝒱 → S → ℝ)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (θStar : Fin H → Ω → EuclideanSpace ℝ (Fin d))
      (U : Fin L → Ω → 𝒰)
      (θHat : Fin L → Fin H → Ω → EuclideanSpace ℝ (Fin d))
      (π : Fin L → Ω → Pol)
      (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
      (s : Fin L → Fin (H + 1) → Ω → S)
      (a : Fin L → Fin H → Ω → A)
      (B : ℝ),
      0 < L ∧ 0 < H ∧ 0 < d ∧ 0 < B ∧
      IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a ∧
      AsmpFeature ν φ ∧
      AsmpMutualIndependence P θStar ∧
      AsmpBoundedNorm P θStar B ∧
      (∀ h : Fin H, MemLp (θStar h) 2 P) ∧
      (∀ h : Fin H, priorCov P θStar h ≠ 0) := by
  refine ⟨Fin 2, Fin 2, JwΩ, Fin 2 × Fin 2, Fin 2, (Fin 2 → ℝ),
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    2, 2, 2, Measure.count, inferInstance,
    jwPhi, jwM_lin, jwEvalPol, (fun v ↦ v),
    jwP, inferInstance,
    jwθStar, jwU, jwθHat, jwπ, jwVhat, jws, jwa, (2 : ℝ),
    by decide, by decide, by decide, by norm_num,
    jw_isLinearMixturePSRL, jwPhi_asmpFeature, jwθStar_asmpMutualIndep, ?_, ?_,
    jw_priorCov_ne_zero⟩
  · exact fun h ↦ Eventually.of_forall fun ω ↦ by
      by_cases hh : h.1 = 0 <;> simp [jwθStar, jwParam, hh, jwVec_norm]
  · exact fun h ↦ MemLp.of_bound (measurable_of_finite (α := JwΩ) _).aestronglyMeasurable 2
      (Eventually.of_forall fun ω ↦ by
        by_cases hh : h.1 = 0 <;> simp [jwθStar, jwParam, hh, jwVec_norm])

end Papers.arxiv_2403_11175

end
end

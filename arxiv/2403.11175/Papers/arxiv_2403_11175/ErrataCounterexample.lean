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
# Counterexample to Unrepaired Clipped Conditional Decoupling in `arXiv:2403.11175v1`

Formalization in Lean with standard axioms of a concrete finite PSRL counterexample refuting the
literal clipped conditional decoupling inequality
(`sections/regret_decompose.tex:157-161`) when $\sigma_{\min} = H / \sqrt{d}$.

With $L = 1$, $H = 25$, $d = 64$, $|\mathcal{S}| = 2$, $|\mathcal{A}| = 64$,
$\sigma_{\min} = 25 / 8 = H / \sqrt{d}$, $\sigma_{0, 0}^2 = 0$, and non-uniform prior weights
$w_0 = 1 / 8$ and $w_k = 1 / 72$ for $k \neq 0$, all standing assumptions
(`IsLinearMixturePSRL`, `AsmpFeature`, `AsmpMutualIndependence`, square-integrable `θStar`) hold,
while the squared right-hand side evaluates to $37433 / 72 < 39200 / 72 = (70 / 3)^2$, strictly
violating the literal $\sqrt{d}$ bound almost surely.

## Main declarations

- `Papers.arxiv_2403_11175.one_episode_upper_bound_counterexample`

## Source correspondence

- `sections/regret_decompose.tex` (, lines 157–161).

## Formalization notes

See `Papers/arxiv_2403_11175/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11175

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

section CounterexampleConstruction

private abbrev CxΩ := Fin 64 × Fin 64

private def cxWR (k : Fin 64) : ℝ :=
  if k = 0 then (1 / 8 : ℝ) else (1 / 72 : ℝ)

private lemma cxWR_nonneg (k : Fin 64) : 0 ≤ cxWR k := by
  dsimp [cxWR]; split_ifs <;> norm_num

private lemma cxWR_sum : (∑ k : Fin 64, cxWR k) = 1 := by
  rw [← Finset.add_sum_erase Finset.univ cxWR (Finset.mem_univ (0 : Fin 64))]
  have hrest : (∑ k ∈ Finset.univ.erase (0 : Fin 64), cxWR k) = (63 : ℝ) * (1 / 72 : ℝ) := by
    have hcongr : ∑ k ∈ Finset.univ.erase (0 : Fin 64), cxWR k =
        ∑ _k ∈ Finset.univ.erase (0 : Fin 64), (1 / 72 : ℝ) :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [cxWR, Finset.mem_erase.mp hk |>.1]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin, nsmul_eq_mul]
    norm_num
  rw [hrest]
  simp only [cxWR, ↓reduceIte]
  norm_num

private def cxW (k : Fin 64) : ℝ≥0∞ := ENNReal.ofReal (cxWR k)

private lemma cxW_sum : (∑ k : Fin 64, cxW k) = 1 := by
  simp only [cxW]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ cxWR_nonneg k), cxWR_sum, ENNReal.ofReal_one]

private def cxPMF1 : PMF (Fin 64) := PMF.ofFintype cxW cxW_sum

private abbrev cxP : Measure CxΩ := cxPMF1.toMeasure.prod cxPMF1.toMeasure

private lemma cxPMF1_toReal (k : Fin 64) : (cxPMF1 k).toReal = cxWR k := by
  simp [cxPMF1, cxW, ENNReal.toReal_ofReal (cxWR_nonneg k)]

private lemma integral_cxP_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 64 → E) :
    ∫ ω : CxΩ, f ω.1 ∂cxP = ∑ i : Fin 64, cxWR i • f i := by
  rw [integral_prod (fun ω : CxΩ ↦ f ω.1) Integrable.of_finite]
  have hin (i : Fin 64) : (∫ _ : Fin 64, f i ∂cxPMF1.toMeasure) = f i := by
    rw [integral_const, probReal_univ, one_smul]
  simp_rw [hin]
  rw [PMF.integral_eq_sum]
  simp only [cxPMF1_toReal]

private lemma integral_cxP_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin 64 → E) :
    ∫ ω : CxΩ, f ω.2 ∂cxP = ∑ j : Fin 64, cxWR j • f j := by
  rw [integral_prod (fun ω : CxΩ ↦ f ω.2) Integrable.of_finite]
  dsimp only
  rw [integral_const, probReal_univ, one_smul, PMF.integral_eq_sum]
  simp only [cxPMF1_toReal]

private def cxTheta (i : Fin 64) : EuclideanSpace ℝ (Fin 64) :=
  (8 : ℝ) • PiLp.single 2 i (1 : ℝ)

private def cxParam (i : Fin 64) (h : Fin 25) : EuclideanSpace ℝ (Fin 64) :=
  if h.1 = 0 then cxTheta i else cxTheta 0

private def cxθStar (h : Fin 25) (ω : CxΩ) : EuclideanSpace ℝ (Fin 64) :=
  cxParam ω.1 h

private def cxU (_ : Fin 1) (ω : CxΩ) : Fin 64 := ω.2

private def cxθHat (_ : Fin 1) (h : Fin 25) (ω : CxΩ) : EuclideanSpace ℝ (Fin 64) :=
  cxParam ω.2 h

private def cxPhi (h : Fin 25) (s : Fin 2) (a : Fin 64) (s' : Fin 2) :
    EuclideanSpace ℝ (Fin 64) :=
  WithLp.toLp 2 fun j : Fin 64 ↦
    if h.1 = 0 then
      if s' = 1 then (if j = a then (1 / 8 : ℝ) else 0)
      else (if j = a then 0 else (1 / 8 : ℝ))
    else
      if s' = s then (1 / 8 : ℝ) else 0

private lemma cxTheta_apply (i j : Fin 64) :
    cxTheta i j = if j = i then (8 : ℝ) else 0 := by
  simp only [cxTheta, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs <;> norm_num

private lemma cxTheta_inner_cxPhi (i : Fin 64) (h : Fin 25) (s : Fin 2) (a : Fin 64)
    (s' : Fin 2) :
    ⟪cxTheta i, cxPhi h s a s'⟫_ℝ = (8 : ℝ) * (cxPhi h s a s' i) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [cxTheta_apply, mul_comm]
  · intro j _ hj
    simp [cxTheta_apply, hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma cxTheta_inner_cxPhi_zero (i : Fin 64) (s : Fin 2) (a : Fin 64) (s' : Fin 2) :
    ⟪cxTheta i, cxPhi 0 s a s'⟫_ℝ = if s' = (if i = a then (1 : Fin 2) else 0) then 1 else 0 := by
  rw [cxTheta_inner_cxPhi]
  simp only [cxPhi, WithLp.ofLp_toLp, Fin.val_zero, ↓reduceIte]
  fin_cases s' <;> by_cases hia : i = a <;> simp [hia]

private lemma cxTheta_inner_cxPhi_succ (i : Fin 64) {h : Fin 25} (hh : h.1 ≠ 0)
    (s : Fin 2) (a : Fin 64) (s' : Fin 2) :
    ⟪cxTheta i, cxPhi h s a s'⟫_ℝ = if s' = s then 1 else 0 := by
  rw [cxTheta_inner_cxPhi]
  simp only [cxPhi, WithLp.ofLp_toLp, hh, ↓reduceIte]
  split_ifs <;> norm_num

private def cxWeight (Θ : Fin 25 → EuclideanSpace ℝ (Fin 64)) (h : Fin 25)
    (s : Fin 2) (a : Fin 64) (s' : Fin 2) : ℝ :=
  max 0 ⟪Θ h, cxPhi h s a s'⟫_ℝ

private def cxM_lin (Θ : Fin 25 → EuclideanSpace ℝ (Fin 64)) :
    FiniteHorizonMDP (Fin 2) (Fin 64) 25 where
  transition h s a :=
    if h.1 = 0 then
      if (∑ s' : Fin 2, cxWeight Θ h s a s') = 1 then
        Measure.count.withDensity (fun s' ↦ ENNReal.ofReal (cxWeight Θ h s a s'))
      else Measure.dirac 0
    else Measure.dirac s
  isProbabilityMeasure_transition h s a := by
    by_cases hh : h.1 = 0
    · simp only [hh, ↓reduceIte]
      by_cases hsum : (∑ s' : Fin 2, cxWeight Θ h s a s') = 1
      · simp only [hsum, ↓reduceIte]
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_count,
          tsum_fintype]
        have hnn : ∀ s' : Fin 2, 0 ≤ cxWeight Θ h s a s' := fun s' ↦ le_max_left _ _
        rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ ↦ hnn s'), hsum, ENNReal.ofReal_one]
      · simp only [hsum, ↓reduceIte]
        infer_instance
    · simp only [hh, ↓reduceIte]
      infer_instance
  measurable_transition _ := measurable_of_finite _
  reward h s _ := if h.1 = 0 then 0 else if s = 1 then 1 else 0
  measurable_reward _ := measurable_of_finite _
  reward_mem_Icc _ _ _ := by
    split_ifs <;> simp
  initDist := Measure.dirac 0
  isProbabilityMeasure_initDist := inferInstance

private lemma cxM_lin_transition_zero_indep_s (Θ : Fin 25 → EuclideanSpace ℝ (Fin 64))
    (s : Fin 2) (a : Fin 64) :
    (cxM_lin Θ).transition 0 s a = (cxM_lin Θ).transition 0 0 a := by
  have hphi : ∀ s', cxPhi 0 s a s' = cxPhi 0 0 a s' := fun s' ↦ by
    ext j; simp [cxPhi]
  dsimp only [cxM_lin]
  simp only [Fin.val_zero, ↓reduceIte, cxWeight, hphi]
  rfl

private lemma cxM_lin_transition_succ_indep_a (Θ : Fin 25 → EuclideanSpace ℝ (Fin 64))
    {h : Fin 25} (hh : h.1 ≠ 0) (s : Fin 2) (a : Fin 64) :
    (cxM_lin Θ).transition h s a = Measure.dirac s := by
  dsimp only [cxM_lin]
  simp [hh]

private lemma cxM_lin_param_transition_zero (i : Fin 64) (s : Fin 2) (a : Fin 64) :
    (cxM_lin (cxParam i)).transition 0 s a = Measure.dirac (if i = a then (1 : Fin 2) else 0) := by
  have hwt : ∀ s' : Fin 2,
      cxWeight (cxParam i) 0 s a s' = if s' = (if i = a then (1 : Fin 2) else 0) then 1 else 0 := by
    intro s'
    simp only [cxWeight, cxParam, Fin.val_zero, ↓reduceIte, cxTheta_inner_cxPhi_zero]
    split_ifs <;> norm_num
  have hsum : (∑ s' : Fin 2, cxWeight (cxParam i) 0 s a s') = 1 := by
    simp only [hwt, Fin.sum_univ_two]
    by_cases hia : i = a <;> simp [hia]
  ext u _
  simp only [cxM_lin, Fin.val_zero, ↓reduceIte, hsum]
  rw [withDensity_apply _ MeasurableSet.of_discrete,
    ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, tsum_fintype,
    Fin.sum_univ_two, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  simp only [Set.indicator, hwt]
  by_cases h0 : (0 : Fin 2) ∈ u <;> by_cases h1 : (1 : Fin 2) ∈ u <;> by_cases hia : i = a <;>
    simp [h0, h1, hia]

private lemma cxM_lin_isLinearMixture (i : Fin 64) :
    IsLinearMixtureKernel Measure.count cxPhi (cxM_lin (cxParam i)) (cxParam i) := by
  intro h s a V _ _
  have hvcf : valueCorFeat Measure.count cxPhi V h s a =
      V 0 • cxPhi h s a 0 + V 1 • cxPhi h s a 1 := by
    rw [valueCorFeat_apply, integral_count, Fin.sum_univ_two]
  rw [hvcf, inner_add_right, inner_smul_right, inner_smul_right]
  by_cases hh : h.1 = 0
  · have hh0 : h = 0 := Fin.ext hh
    subst hh0
    rw [cxM_lin_param_transition_zero, integral_dirac]
    simp only [cxParam, Fin.val_zero, ↓reduceIte, cxTheta_inner_cxPhi_zero]
    by_cases hia : i = a <;> simp [hia]
  · rw [cxM_lin_transition_succ_indep_a (cxParam i) hh s a, integral_dirac]
    simp only [cxParam, hh, ↓reduceIte, cxTheta_inner_cxPhi_succ 0 hh]
    by_cases hs : s = 0
    · subst hs; simp
    · have hs1 : s = 1 := by omega
      subst hs1; simp

private lemma cxPhi_asmpFeature : AsmpFeature Measure.count cxPhi := by
  intro h s a V _ hV_Icc
  have hvcf : valueCorFeat Measure.count cxPhi V h s a =
      V 0 • cxPhi h s a 0 + V 1 • cxPhi h s a 1 := by
    rw [valueCorFeat_apply, integral_count, Fin.sum_univ_two]
  rw [hvcf]
  have h0 := hV_Icc 0
  have h1 := hV_Icc 1
  simp only [Set.mem_Icc] at h0 h1
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ j : Fin 64,
      ‖(V 0 • cxPhi h s a 0 + V 1 • cxPhi h s a 1) j‖ ^ 2 ≤ (1 / 64 : ℝ) := by
    intro j
    rw [Real.norm_eq_abs, sq_abs]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cxPhi]
    by_cases hh : h.1 = 0
    · simp only [hh, ↓reduceIte]
      by_cases hj : j = a
      · simp only [hj, ↓reduceIte, Fin.isValue, zero_ne_one, mul_zero, zero_add]
        nlinarith [h1.1, h1.2]
      · simp only [hj, ↓reduceIte, Fin.isValue, zero_ne_one, mul_zero, add_zero]
        nlinarith [h0.1, h0.2]
    · simp only [hh, ↓reduceIte]
      by_cases hs : s = 0
      · subst hs; simp only [Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, add_zero]
        nlinarith [h0.1, h0.2]
      · have hs1 : s = 1 := by omega
        subst hs1; simp only [Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, zero_add]
        nlinarith [h1.1, h1.2]
  calc ∑ j : Fin 64, ‖(V 0 • cxPhi h s a 0 + V 1 • cxPhi h s a 1) j‖ ^ 2
      ≤ ∑ _j : Fin 64, (1 / 64 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 1 := by simp

private def cxEvalPol (a₀ : Fin 64) : DetPolicy (Fin 2) (Fin 64) 25 where
  act h _ := if h.1 = 0 then a₀ else 0
  measurable_act _ := measurable_of_finite _

private lemma cxM_lin_valFun_succ_indep_pol (Θ : Fin 25 → EuclideanSpace ℝ (Fin 64))
    (π' : DetPolicy (Fin 2) (Fin 64) 25) :
    ∀ (n k : ℕ), 25 - k = n → 1 ≤ k → ∀ s : Fin 2,
      valFun (cxM_lin Θ) π' k s = valFun (cxM_lin Θ) (cxEvalPol 0) k s
  | 0, k, hk, _, s => by
    have hk25 : 25 ≤ k := by omega
    rw [valFun_ge_horizon _ _ hk25, valFun_ge_horizon _ _ hk25]
  | n + 1, k, hk, hk1, s => by
    have hk_lt : k < 25 := by omega
    have hk0 : (⟨k, hk_lt⟩ : Fin 25).1 ≠ 0 := by dsimp; omega
    rw [valFun_succ_of_lt _ _ hk_lt s, valFun_succ_of_lt _ _ hk_lt s]
    have hrew : (cxM_lin Θ).reward ⟨k, hk_lt⟩ s (π'.act ⟨k, hk_lt⟩ s) =
        (cxM_lin Θ).reward ⟨k, hk_lt⟩ s ((cxEvalPol 0).act ⟨k, hk_lt⟩ s) := rfl
    have htr1 : (cxM_lin Θ).transition ⟨k, hk_lt⟩ s (π'.act ⟨k, hk_lt⟩ s) = Measure.dirac s :=
      cxM_lin_transition_succ_indep_a Θ hk0 s _
    have htr2 : (cxM_lin Θ).transition ⟨k, hk_lt⟩ s ((cxEvalPol 0).act ⟨k, hk_lt⟩ s) =
        Measure.dirac s :=
      cxM_lin_transition_succ_indep_a Θ hk0 s _
    have ih := cxM_lin_valFun_succ_indep_pol Θ π' n (k + 1) (by omega) (by omega) s
    simp only [kernelOp_apply, htr1, htr2, integral_dirac, hrew, ih]

private lemma cxM_lin_valFun_param (i a₀ : Fin 64) :
    ∀ (n k : ℕ), 25 - k = n → 1 ≤ k → ∀ s : Fin 2,
      valFun (cxM_lin (cxParam i)) (cxEvalPol a₀) k s =
        if s = 1 then ((25 - k : ℕ) : ℝ) else 0
  | 0, k, hk, _, s => by
    have hk25 : 25 ≤ k := by omega
    rw [valFun_ge_horizon _ _ hk25]
    have hsub : 25 - k = 0 := by omega
    simp [hsub]
  | n + 1, k, hk, hk1, s => by
    have hk_lt : k < 25 := by omega
    have hk0 : (⟨k, hk_lt⟩ : Fin 25).1 ≠ 0 := by dsimp; omega
    have hk0_nat : k ≠ 0 := by omega
    rw [valFun_succ_of_lt _ _ hk_lt s]
    have htr : (cxM_lin (cxParam i)).transition ⟨k, hk_lt⟩ s ((cxEvalPol a₀).act ⟨k, hk_lt⟩ s) =
        Measure.dirac s :=
      cxM_lin_transition_succ_indep_a (cxParam i) hk0 s _
    rw [kernelOp_apply, htr, integral_dirac,
      cxM_lin_valFun_param i a₀ n (k + 1) (by omega) (by omega) s]
    have hsub : 25 - k = (25 - (k + 1)) + 1 := by omega
    by_cases hs : s = 0
    · subst hs; simp [cxM_lin, hk0_nat]
    · have hs1 : s = 1 := by omega
      subst hs1; simp [cxM_lin, hk0_nat, hsub, Nat.cast_add]; ring

private lemma cxM_lin_valFun_param_one (i a₀ : Fin 64) (s : Fin 2) :
    valFun (cxM_lin (cxParam i)) (cxEvalPol a₀) 1 s = if s = 1 then 24 else 0 := by
  simpa using cxM_lin_valFun_param i a₀ 24 1 rfl le_rfl s

private def cxQ0 (Θ : Fin 25 → EuclideanSpace ℝ (Fin 64)) (a : Fin 64) : ℝ :=
  kernelOp (cxM_lin Θ) (valFun (cxM_lin Θ) (cxEvalPol 0) 1) 0 0 a

private def cxArgmaxList (g : Fin 64 → ℝ) : List (Fin 64) → Fin 64
  | [] => 0
  | a :: l => let b := cxArgmaxList g l; if g b < g a then a else b

private lemma le_cxArgmaxList_of_mem (g : Fin 64 → ℝ) (l : List (Fin 64))
    {x : Fin 64} (hx : x ∈ l) : g x ≤ g (cxArgmaxList g l) := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [cxArgmaxList]
    split_ifs with hlt
    · rcases List.mem_cons.mp hx with rfl | hxl
      · exact le_rfl
      · exact (ih hxl).trans hlt.le
    · rcases List.mem_cons.mp hx with rfl | hxl
      · exact not_lt.mp hlt
      · exact ih hxl

private def cxOptPol (Θ : Fin 25 → EuclideanSpace ℝ (Fin 64)) : Fin 64 :=
  cxArgmaxList (cxQ0 Θ) (List.finRange 64)

private lemma cxOptPol_isOptimal (Θ : Fin 25 → EuclideanSpace ℝ (Fin 64)) :
    IsOptimalPolicy (cxM_lin Θ) (cxEvalPol (cxOptPol Θ)) := by
  refine isOptimalPolicy_of_bellman_greedy (cxM_lin Θ) (cxEvalPol (cxOptPol Θ)) fun h s a ↦ ?_
  by_cases hh : h.1 = 0
  · have hh0 : h = 0 := Fin.ext hh
    subst hh0
    rw [qValFun_apply, valFun_eq_qValFun, qValFun_apply, kernelOp_apply, kernelOp_apply,
      cxM_lin_transition_zero_indep_s Θ s a,
      cxM_lin_transition_zero_indep_s Θ s ((cxEvalPol (cxOptPol Θ)).act 0 s)]
    have hact : (cxEvalPol (cxOptPol Θ)).act 0 s = cxOptPol Θ := rfl
    have hval1 : valFun (cxM_lin Θ) (cxEvalPol (cxOptPol Θ)) 1 =
        valFun (cxM_lin Θ) (cxEvalPol 0) 1 :=
      funext fun s' ↦ cxM_lin_valFun_succ_indep_pol Θ (cxEvalPol (cxOptPol Θ)) 24 1 rfl le_rfl s'
    simp only [Fin.val_zero, zero_add, hact, hval1]
    exact add_le_add le_rfl
      (le_cxArgmaxList_of_mem (cxQ0 Θ) (List.finRange 64) (List.mem_finRange a))
  · rw [qValFun_apply, valFun_eq_qValFun, qValFun_apply]
    have hrew : (cxM_lin Θ).reward h s a =
        (cxM_lin Θ).reward h s ((cxEvalPol (cxOptPol Θ)).act h s) := rfl
    rw [hrew, kernelOp_apply, kernelOp_apply, cxM_lin_transition_succ_indep_a Θ hh s a,
      cxM_lin_transition_succ_indep_a Θ hh s _]

private lemma measurable_cxReal_transition (h : Fin 25) (s : Fin 2) (a : Fin 64) (s' : Fin 2) :
    Measurable (fun Θ : Fin 25 → EuclideanSpace ℝ (Fin 64) ↦
      ((cxM_lin Θ).transition h s a).real {s'}) := by
  have hwt_meas : ∀ t : Fin 2, Measurable (fun Θ : Fin 25 → EuclideanSpace ℝ (Fin 64) ↦
      cxWeight Θ h s a t) := fun t ↦
    (continuous_const.max
      (((continuous_apply h).inner continuous_const))).measurable
  by_cases hh : h.1 = 0
  · let S1 : Set (Fin 25 → EuclideanSpace ℝ (Fin 64)) :=
      {Θ | (∑ t : Fin 2, cxWeight Θ h s a t) = 1}
    have hS1 : MeasurableSet S1 :=
      measurableSet_eq_fun (Finset.measurable_sum _ fun t _ ↦ hwt_meas t) measurable_const
    have heq : (fun Θ : Fin 25 → EuclideanSpace ℝ (Fin 64) ↦
          ((cxM_lin Θ).transition h s a).real {s'}) =
        fun Θ ↦ if Θ ∈ S1 then cxWeight Θ h s a s' else if s' = 0 then 1 else 0 := by
      ext Θ
      dsimp only [cxM_lin]
      simp only [hh, ↓reduceIte, S1, Set.mem_ofPred_eq]
      by_cases hsum : (∑ t : Fin 2, cxWeight Θ h s a t) = 1
      · simp only [hsum, ↓reduceIte, measureReal_def]
        have hnn : 0 ≤ cxWeight Θ h s a s' := le_max_left 0 _
        rw [withDensity_apply _ (MeasurableSet.singleton s'), lintegral_singleton,
          Measure.count_singleton, mul_one, ENNReal.toReal_ofReal hnn]
      · simp only [hsum, ↓reduceIte, measureReal_def,
          Measure.dirac_apply' _ (MeasurableSet.singleton s')]
        by_cases hs0 : s' = 0 <;> simp [hs0]
    rw [heq]
    exact Measurable.ite hS1 (hwt_meas s') measurable_const
  · have heq : (fun Θ : Fin 25 → EuclideanSpace ℝ (Fin 64) ↦
          ((cxM_lin Θ).transition h s a).real {s'}) =
        fun _ ↦ if s' = s then 1 else 0 := by
      ext Θ
      dsimp only [cxM_lin]
      simp only [hh, ↓reduceIte, measureReal_def,
        Measure.dirac_apply' _ (MeasurableSet.singleton s')]
      by_cases hss : s' = s <;> simp [hss]
    rw [heq]
    exact measurable_const

private lemma measurable_cxValFun_zero :
    ∀ (n k : ℕ) (_ : 25 - k = n) (s : Fin 2),
      Measurable (fun Θ : Fin 25 → EuclideanSpace ℝ (Fin 64) ↦
        valFun (cxM_lin Θ) (cxEvalPol 0) k s)
  | 0, k, hk, s => by
    have hk25 : 25 ≤ k := by omega
    have heq : (fun Θ : Fin 25 → EuclideanSpace ℝ (Fin 64) ↦
        valFun (cxM_lin Θ) (cxEvalPol 0) k s) = fun _ ↦ 0 := by
      ext Θ; exact valFun_ge_horizon _ _ hk25 s
    rw [heq]; exact measurable_const
  | n + 1, k, hk, s => by
    have hk_lt : k < 25 := by omega
    have heq : (fun Θ : Fin 25 → EuclideanSpace ℝ (Fin 64) ↦
          valFun (cxM_lin Θ) (cxEvalPol 0) k s) =
        fun Θ ↦ (cxM_lin Θ).reward ⟨k, hk_lt⟩ s ((cxEvalPol 0).act ⟨k, hk_lt⟩ s) +
          ∑ s' : Fin 2, ((cxM_lin Θ).transition ⟨k, hk_lt⟩ s
            ((cxEvalPol 0).act ⟨k, hk_lt⟩ s)).real {s'} *
              valFun (cxM_lin Θ) (cxEvalPol 0) (k + 1) s' := by
      ext Θ
      rw [valFun_succ_of_lt _ _ hk_lt s, kernelOp_apply, integral_fintype .of_finite]
      simp [smul_eq_mul]
    rw [heq]
    refine measurable_const.add (Finset.measurable_sum _ fun s' _ ↦ ?_)
    exact (measurable_cxReal_transition ⟨k, hk_lt⟩ s _ s').mul
      (measurable_cxValFun_zero n (k + 1) (by omega) s')

private lemma measurable_cxQ0 (a : Fin 64) : Measurable (fun Θ ↦ cxQ0 Θ a) := by
  have heq : (fun Θ ↦ cxQ0 Θ a) =
      fun Θ ↦ ∑ s' : Fin 2, ((cxM_lin Θ).transition 0 0 a).real {s'} *
        valFun (cxM_lin Θ) (cxEvalPol 0) 1 s' := by
    ext Θ
    rw [cxQ0, kernelOp_apply, integral_fintype .of_finite]
    simp [smul_eq_mul]
  rw [heq]
  exact Finset.measurable_sum _ fun s' _ ↦
    (measurable_cxReal_transition 0 0 a s').mul (measurable_cxValFun_zero 24 1 rfl s')

private lemma measurable_cxArgmaxList {α : Type*} [MeasurableSpace α]
    (g : α → Fin 64 → ℝ) (hg : ∀ a : Fin 64, Measurable (fun x ↦ g x a)) (l : List (Fin 64)) :
    Measurable (fun x ↦ cxArgmaxList (g x) l) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    have hcomp : Measurable (fun x ↦ g x (cxArgmaxList (g x) l)) := by
      have heq : (fun x ↦ g x (cxArgmaxList (g x) l)) =
          fun x ↦ ∑ c : Fin 64, if cxArgmaxList (g x) l = c then g x c else 0 := by
        ext x
        rw [Finset.sum_eq_single (cxArgmaxList (g x) l)]
        · simp
        · intro c _ hc
          simp [Ne.symm hc]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [heq]
      exact Finset.measurable_sum _ fun c _ ↦
        Measurable.ite (measurableSet_eq_fun ih measurable_const) (hg c) measurable_const
    exact Measurable.ite (measurableSet_lt hcomp (hg a)) measurable_const ih

private lemma measurable_cxOptPol : Measurable cxOptPol :=
  measurable_cxArgmaxList cxQ0 measurable_cxQ0 (List.finRange 64)

private lemma cxParam_isOptimal (i : Fin 64) :
    IsOptimalPolicy (cxM_lin (cxParam i)) (cxEvalPol i) := by
  refine isOptimalPolicy_of_bellman_greedy (cxM_lin (cxParam i)) (cxEvalPol i) fun h s a ↦ ?_
  by_cases hh : h.1 = 0
  · have hh0 : h = 0 := Fin.ext hh
    subst hh0
    rw [qValFun_apply, valFun_eq_qValFun, qValFun_apply, kernelOp_apply, kernelOp_apply,
      cxM_lin_param_transition_zero, cxM_lin_param_transition_zero, integral_dirac, integral_dirac]
    simp only [Fin.val_zero, Nat.zero_add, cxM_lin_valFun_param_one]
    have hact : (cxEvalPol i).act 0 s = i := rfl
    rw [hact]
    dsimp only [cxM_lin]
    by_cases hia : i = a <;> simp [hia]
  · rw [qValFun_apply, valFun_eq_qValFun, qValFun_apply]
    have hrew : (cxM_lin (cxParam i)).reward h s a =
        (cxM_lin (cxParam i)).reward h s ((cxEvalPol i).act h s) := rfl
    rw [hrew, kernelOp_apply, kernelOp_apply, cxM_lin_transition_succ_indep_a _ hh s a,
      cxM_lin_transition_succ_indep_a _ hh s _]

private def cxπ (_ : Fin 1) (ω : CxΩ) : Fin 64 := ω.2

private def cxVhat (_ : Fin 1) (j : Fin 27) (ω : CxΩ) : Fin 2 → ℝ :=
  fun s' ↦ valFun (cxM_lin (fun k ↦ cxθHat 0 k ω)) (cxEvalPol (cxπ 0 ω)) j.1 s'

private def cxs (_ : Fin 1) (j : Fin 26) (ω : CxΩ) : Fin 2 :=
  if j.1 = 0 then 0 else if ω.1 = ω.2 then 1 else 0

private def cxa (_ : Fin 1) (h : Fin 25) (ω : CxΩ) : Fin 64 :=
  if h.1 = 0 then ω.2 else 0

private lemma cx_isLinearMixturePSRL :
    IsLinearMixturePSRL Measure.count cxPhi cxM_lin cxEvalPol (fun v ↦ v) cxP
      cxθStar cxU cxθHat cxπ cxVhat cxs cxa := by
  refine ⟨fun _ ↦ measurable_of_finite _, fun _ ↦ measurable_of_finite _, ?_,
    fun _ ↦ measurable_of_finite _, fun _ ↦ measurable_of_finite _,
    fun _ _ ↦ measurable_of_finite _, fun _ ↦ measurable_of_finite _,
    fun _ _ ↦ measurable_of_finite _, fun _ _ ↦ measurable_of_finite _,
    fun _ _ ↦ measurable_of_finite _, fun _ _ ↦ ⟨rfl, rfl⟩,
    fun ω ↦ cxM_lin_isLinearMixture ω.1, fun ℓ ω ↦ ?_,
    ⟨cxOptPol, cxOptPol_isOptimal, measurable_cxOptPol⟩,
    fun ℓ ω ↦ ?_, fun ℓ j ω s' ↦ ?_, fun ℓ h ω ↦ ?_,
    fun ℓ ↦ ?_, fun ℓ h ↦ ?_, fun ℓ ↦ ?_, fun ℓ j ↦ ?_,
    fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ _ ↦ ?_, fun ℓ h hm ↦ ?_, fun ℓ h g _ _ ↦ ?_⟩
  · have heq : (fun q : (Fin 2 → ℝ) × Fin 2 ↦ q.1 q.2) =
        fun q ↦ if q.2 = 0 then q.1 0 else q.1 1 := by
      ext q
      rcases Fin.eq_zero_or_eq_succ q.2 with hq | ⟨k, hq⟩
      · simp [hq]
      · have hk1 : q.2 = 1 := by rw [hq, Fin.eq_zero k]; rfl
        simp [hk1]
    rw [heq]
    exact Measurable.ite (measurable_snd (MeasurableSet.singleton 0))
      ((measurable_pi_apply 0).comp measurable_fst)
      ((measurable_pi_apply 1).comp measurable_fst)
  · rcases Fin.eq_zero ℓ with rfl; exact cxM_lin_isLinearMixture ω.2
  · rcases Fin.eq_zero ℓ with rfl; exact cxParam_isOptimal ω.2
  · rcases Fin.eq_zero ℓ with rfl; rfl
  · rcases Fin.eq_zero ℓ with rfl; rfl
  · rcases Fin.eq_zero ℓ with rfl
    have h0 : (fun ω : CxΩ ↦ (fun h ↦ cxθStar h ω, obsHistMap cxs cxa (0 : Fin 1).castSucc ω,
        algHistMap cxU (0 : Fin 1).castSucc ω)) =
        (fun x : Fin 64 ↦ (cxParam x, obsHistMap cxs cxa 0 (0, 0), algHistMap cxU 0 (0, 0))) ∘
          Prod.fst := by
      funext ω
      refine Prod.ext (by simp [cxθStar]) (Prod.ext ?_ ?_)
      · exact funext fun i ↦ Fin.elim0 i
      · exact funext fun i ↦ Fin.elim0 i
    have hf : Measurable (fun x : Fin 64 ↦
        (cxParam x, obsHistMap cxs cxa 0 (0, 0), algHistMap cxU 0 (0, 0))) :=
      measurable_of_finite _
    change cxU 0 ⟂ᵢ[cxP] _
    rw [h0]
    exact (indepFun_prod hf measurable_id).symm
  · rcases Fin.eq_zero ℓ with rfl
    have hfac : cxθHat 0 h = (fun x : Fin 64 ↦ cxParam x h) ∘ cxU 0 := rfl
    rw [hfac]
    exact ((measurable_of_finite _).comp (comap_measurable (cxU 0))).mono le_sup_right le_rfl
  · rcases Fin.eq_zero ℓ with rfl
    have hfac : cxπ 0 = id ∘ cxU 0 := rfl
    rw [hfac]
    exact (measurable_id.comp (comap_measurable (cxU 0))).mono le_sup_right le_rfl
  · rcases Fin.eq_zero ℓ with rfl
    have hfac : cxVhat 0 j =
        (fun x : Fin 64 ↦ fun s' ↦ valFun (cxM_lin (cxParam x)) (cxEvalPol x) j.1 s') ∘
          cxU 0 := rfl
    rw [hfac]
    exact ((measurable_of_finite _).comp (comap_measurable (cxU 0))).mono le_sup_right le_rfl
  · rcases Fin.eq_zero ℓ with rfl
    have hmap : cxP.map (fun ω h ↦ cxθHat 0 h ω) = cxP.map (fun ω h ↦ cxθStar h ω) := by
      have h1 : (fun ω h ↦ cxθHat 0 h ω) = cxParam ∘ Prod.snd := rfl
      have h2 : (fun ω h ↦ cxθStar h ω) = cxParam ∘ Prod.fst := rfl
      rw [h1, h2, ← Measure.map_map (measurable_of_finite _) measurable_snd,
        ← Measure.map_map (measurable_of_finite _) measurable_fst, Measure.map_fst_prod,
        Measure.map_snd_prod, measure_univ, one_smul]
    let H₀ := obsHistMap cxs cxa (0 : Fin 1).castSucc
    have hH₀_const : ∀ ω : CxΩ, H₀ ω = obsHistMap cxs cxa 0 (0, 0) := fun _ ↦
      funext fun i ↦ Fin.elim0 i
    have hjoint : cxP.map (fun ω ↦ (H₀ ω, fun h ↦ cxθHat 0 h ω)) =
        cxP.map (fun ω ↦ (H₀ ω, fun h ↦ cxθStar h ω)) := by
      have he1 : (fun ω ↦ (H₀ ω, fun h ↦ cxθHat 0 h ω)) =
          (fun y ↦ (obsHistMap cxs cxa 0 (0, 0), y)) ∘ (fun ω h ↦ cxθHat 0 h ω) :=
        funext fun ω ↦ Prod.ext (hH₀_const ω) rfl
      have he2 : (fun ω ↦ (H₀ ω, fun h ↦ cxθStar h ω)) =
          (fun y ↦ (obsHistMap cxs cxa 0 (0, 0), y)) ∘ (fun ω h ↦ cxθStar h ω) :=
        funext fun ω ↦ Prod.ext (hH₀_const ω) rfl
      have hk : Measurable (fun y : Fin 25 → EuclideanSpace ℝ (Fin 64) ↦
          (obsHistMap cxs cxa 0 (0, 0), y)) :=
        measurable_const.prodMk measurable_id
      rw [he1, he2, ← Measure.map_map hk (measurable_of_finite _),
        ← Measure.map_map hk (measurable_of_finite _), hmap]
    have hcomp_star := (condDistrib_ae_eq_iff_measure_eq_compProd (μ := cxP)
      (measurable_of_finite H₀).aemeasurable
      (measurable_of_finite (fun ω h ↦ cxθStar h ω)).aemeasurable
      (condDistrib (fun ω h ↦ cxθStar h ω) H₀ cxP)).mp EventuallyEq.rfl
    exact condDistrib_ae_eq_of_measure_eq_compProd (measurable_of_finite H₀).aemeasurable
      (measurable_of_finite (fun ω h ↦ cxθHat 0 h ω)).aemeasurable (hjoint.trans hcomp_star)
  · rcases Fin.eq_zero ℓ with rfl
    have hconst : cxs 0 0 = fun _ ↦ (0 : Fin 2) := by ext ω; simp [cxs]
    rw [hconst]
    exact indepFun_const_left 0 _
  · rcases Fin.eq_zero ℓ with rfl
    have hconst : cxs 0 0 = fun _ ↦ (0 : Fin 2) := by ext ω; simp [cxs]
    rw [hconst, Measure.map_const, measure_univ, one_smul]
    rfl
  · rcases Fin.eq_zero ℓ with rfl
    have hm_sub : MeasurableSpace.comap (cxs 0 h.succ) inferInstance ≤
        MeasurableSpace.comap (fun ω ↦ (cxθStar h ω, cxs 0 h.castSucc ω, cxa 0 h ω))
          inferInstance := by
      by_cases hh : h.1 = 0
      · have hh0 : h = 0 := Fin.ext hh
        subst hh0
        let f : EuclideanSpace ℝ (Fin 64) × Fin 2 × Fin 64 → Fin 2 :=
          fun q ↦ if q.1 q.2.2 = 8 then 1 else 0
        have heq : cxs 0 (0 : Fin 25).succ =
            f ∘ (fun ω ↦ (cxθStar 0 ω, cxs 0 (0 : Fin 25).castSucc ω, cxa 0 0 ω)) := by
          ext ω
          simp only [Function.comp_apply, f, cxs, cxa, cxθStar, cxParam, Fin.val_succ, Fin.val_zero,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, cxTheta_apply]
          by_cases h12 : ω.1 = ω.2 <;> simp [h12, eq_comm]
        have hf_meas : Measurable f := by
          have hcoord : Measurable (fun q : EuclideanSpace ℝ (Fin 64) × Fin 2 × Fin 64 ↦
              q.1 q.2.2) := by
            have heq_coord : (fun q : EuclideanSpace ℝ (Fin 64) × Fin 2 × Fin 64 ↦ q.1 q.2.2) =
                fun q ↦ ∑ c : Fin 64, if q.2.2 = c then q.1 c else 0 := by
              ext q
              rw [Finset.sum_eq_single q.2.2]
              · simp
              · intro c _ hc; simp [Ne.symm hc]
              · intro hc; exact absurd (Finset.mem_univ _) hc
            rw [heq_coord]
            exact Finset.measurable_sum _ fun c _ ↦ Measurable.ite
              (measurableSet_eq_fun (measurable_snd.comp measurable_snd) measurable_const)
              ((EuclideanSpace.proj (𝕜 := ℝ) c).measurable.comp measurable_fst) measurable_const
          exact Measurable.ite (measurableSet_eq_fun hcoord measurable_const)
            measurable_const measurable_const
        rw [heq, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hf_meas.comap_le
      · have heq : cxs 0 h.succ = cxs 0 h.castSucc := by
          ext ω; simp [cxs, hh]
        rw [heq]
        have heq2 : cxs 0 h.castSucc =
            (fun q : EuclideanSpace ℝ (Fin 64) × Fin 2 × Fin 64 ↦ q.2.1) ∘
              (fun ω ↦ (cxθStar h ω, cxs 0 h.castSucc ω, cxa 0 h ω)) := rfl
        rw [heq2, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_fst.comp measurable_snd).comap_le
    exact (condIndep_self_right hm (measurable_of_finite _).comap_le hm_sub).symm
  · rcases Fin.eq_zero ℓ with rfl
    let F := fun ω : CxΩ ↦ (fun j ↦ cxθStar j ω, obsHistMap cxs cxa (0 : Fin 1).castSucc ω,
      algHistMap cxU (0 : Fin 1).castSucc ω, cxU 0 ω, stageObsMap cxs cxa cxVhat 0 h.castSucc ω)
    have hsm : StronglyMeasurable[MeasurableSpace.comap F inferInstance]
        (fun ω ↦ g (cxs 0 h.succ ω)) := by
      have hs_meas : Measurable[MeasurableSpace.comap F inferInstance] (cxs 0 h.succ) := by
        by_cases hh : h.1 = 0
        · have hh0 : h = 0 := Fin.ext hh
          subst hh0
          have hθ0 : Measurable[MeasurableSpace.comap F inferInstance] (cxθStar 0) :=
            (measurable_pi_apply 0).comp (measurable_fst.comp (comap_measurable F))
          have hU0 : Measurable[MeasurableSpace.comap F inferInstance] (cxU 0) :=
            (measurable_fst.comp (measurable_snd.comp
              (measurable_snd.comp measurable_snd))).comp (comap_measurable F)
          have hcoord : Measurable[MeasurableSpace.comap F inferInstance]
              (fun ω ↦ cxθStar 0 ω (cxU 0 ω)) := by
            have heqc : (fun ω ↦ cxθStar 0 ω (cxU 0 ω)) =
                fun ω ↦ ∑ c : Fin 64, if cxU 0 ω = c then cxθStar 0 ω c else 0 := by
              ext ω
              rw [Finset.sum_eq_single (cxU 0 ω)]
              · simp
              · intro c _ hc; simp [Ne.symm hc]
              · intro hc; exact absurd (Finset.mem_univ _) hc
            rw [heqc]
            let : MeasurableSpace CxΩ := MeasurableSpace.comap F inferInstance
            exact Finset.measurable_sum _ fun c _ ↦ Measurable.ite
              (measurableSet_eq_fun hU0 measurable_const)
              ((EuclideanSpace.proj (𝕜 := ℝ) c).measurable.comp hθ0) measurable_const
          have heq : cxs 0 (0 : Fin 25).succ =
              fun ω ↦ if cxθStar 0 ω (cxU 0 ω) = 8 then (1 : Fin 2) else 0 := by
            ext ω
            simp only [cxs, cxU, cxθStar, cxParam, Fin.val_succ, Fin.val_zero,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, cxTheta_apply]
            by_cases h12 : ω.1 = ω.2 <;> simp [h12, eq_comm]
          rw [heq]
          let : MeasurableSpace CxΩ := MeasurableSpace.comap F inferInstance
          exact Measurable.ite (measurableSet_eq_fun hcoord measurable_const)
            measurable_const measurable_const
        · have heq : cxs 0 h.succ =
              (fun z ↦ (z.2.2.2.2 ⟨h.1, Nat.lt_succ_self h.1⟩).1) ∘ F := by
            ext ω
            simp [F, cxs, stageObsMap_def, stageStepMap_def, hh]
          rw [heq]
          exact ((measurable_fst.comp ((measurable_pi_apply _).comp
            (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp
            (comap_measurable F))
      exact (Measurable.comp (measurable_of_finite g) hs_meas).stronglyMeasurable
    change cxP[fun ω ↦ g (cxs 0 h.succ ω) | MeasurableSpace.comap F inferInstance] =ᵐ[cxP] _
    rw [condExp_of_stronglyMeasurable (measurable_of_finite F).comap_le hsm Integrable.of_finite]
    refine EventuallyEq.of_eq (funext fun ω ↦ ?_)
    by_cases hh : h.1 = 0
    · have hh0 : h = 0 := Fin.ext hh
      subst hh0
      have hθ0 : (fun j ↦ cxθStar j ω) = cxParam ω.1 := rfl
      have hs0 : cxs 0 (0 : Fin 25).castSucc ω = 0 := by simp [cxs]
      have ha0 : cxa 0 0 ω = ω.2 := by simp [cxa]
      rw [hθ0, hs0, ha0, cxM_lin_param_transition_zero, integral_dirac]
      simp [cxs]
    · rw [cxM_lin_transition_succ_indep_a _ hh, integral_dirac]
      simp [cxs, hh]

private lemma cxθStar_asmpMutualIndep : AsmpMutualIndependence cxP cxθStar := by
  rw [asmpMutualIndependence_iff, iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S u _
  by_cases hbad : ∃ h ∈ S, h.1 ≠ 0 ∧ cxTheta 0 ∉ u h
  · obtain ⟨h, hhS, hh0, hnot⟩ := hbad
    have hemp : cxθStar h ⁻¹' u h = ∅ := by
      ext ω; simp [cxθStar, cxParam, hh0, hnot]
    have hinter : (⋂ j ∈ S, cxθStar j ⁻¹' u j) = ∅ :=
      Set.eq_empty_of_subset_empty ((Set.biInter_subset_of_mem hhS).trans hemp.subset)
    rw [hinter, measure_empty, Finset.prod_eq_zero hhS (by rw [hemp, measure_empty])]
  · push Not at hbad
    have hrest : ∀ h ∈ S, h.1 ≠ 0 → cxθStar h ⁻¹' u h = Set.univ := fun h hhS hh0 ↦ by
      ext ω; simp [cxθStar, cxParam, hh0, hbad h hhS hh0]
    by_cases h0S : (0 : Fin 25) ∈ S
    · have hinter : (⋂ h ∈ S, cxθStar h ⁻¹' u h) = cxθStar 0 ⁻¹' u 0 := by
        refine Set.Subset.antisymm (Set.biInter_subset_of_mem h0S)
          (Set.subset_iInter₂ fun h hhS ↦ ?_)
        by_cases hh0 : h.1 = 0
        · rw [show h = 0 from Fin.ext hh0]
        · rw [hrest h hhS hh0]; exact Set.subset_univ _
      rw [hinter, ← Finset.mul_prod_erase S _ h0S, Finset.prod_eq_one (fun h hh ↦ ?_), mul_one]
      have hh0 : h.1 ≠ 0 := fun hz ↦ (Finset.mem_erase.mp hh).1 (Fin.ext hz)
      rw [hrest h (Finset.mem_erase.mp hh).2 hh0, measure_univ]
    · have hinter : (⋂ h ∈ S, cxθStar h ⁻¹' u h) = Set.univ := by
        refine Set.eq_univ_of_forall fun ω ↦ Set.mem_iInter₂.mpr fun h hhS ↦ ?_
        have hh0 : h.1 ≠ 0 := fun hz ↦ h0S ((show h = 0 from Fin.ext hz) ▸ hhS)
        rw [hrest h hhS hh0]; exact Set.mem_univ _
      rw [hinter, measure_univ, Finset.prod_eq_one fun h hhS ↦ ?_]
      have hh0 : h.1 ≠ 0 := fun hz ↦ h0S ((show h = 0 from Fin.ext hz) ▸ hhS)
      rw [hrest h hhS hh0, measure_univ]

private lemma cx_stageVar_zero :
    stageVar cxP cxθStar (fun v ↦ v) cxVhat cxπ cxs cxa 0 0 = 0 := by
  have hint_resp :
      Integrable (responseHist (fun v ↦ v) cxVhat cxs 0 0) cxP := Integrable.of_finite
  let m : Unit → MeasurableSpace CxΩ := fun _ ↦
    MeasurableSpace.comap (fun ω' j ↦ cxθStar j ω') inferInstance ⊔
      stageHist cxs cxa cxπ cxVhat 0 0
  have hθ_meas : Measurable (fun ω' : CxΩ ↦ fun j ↦ cxθStar j ω') := measurable_of_finite _
  have hm_le : m () ≤ (inferInstance : MeasurableSpace CxΩ) :=
    sup_le hθ_meas.comap_le (cx_isLinearMixturePSRL.stageHist_le 0 0)
  have hsm : StronglyMeasurable[m ()] (responseHist (fun v ↦ v) cxVhat cxs 0 0) := by
    have hm1 : Measurable[m ()] (fun ω ↦ cxVhat 0 1 ω) :=
      (measurable_Vhat_stageHist cxs cxa cxπ cxVhat 0 (j := 0) le_rfl).mono
        le_sup_right le_rfl
    have hm2 : Measurable[m ()] (cxs 0 1) := by
      have hθ0 : Measurable[m ()] (cxθStar 0) :=
        ((measurable_pi_apply (0 : Fin 25)).comp
          (comap_measurable (fun ω' j ↦ cxθStar j ω'))).mono le_sup_left le_rfl
      have ha0 : Measurable[m ()] (cxa 0 0) :=
        (measurable_a_stageHist_castSucc cxs cxa cxπ cxVhat 0 0).mono le_sup_right le_rfl
      have heq : cxs 0 1 =
          fun ω ↦ if cxθStar 0 ω (cxa 0 0 ω) = 8 then (1 : Fin 2) else 0 := by
        ext ω
        simp only [cxs, cxa, cxθStar, cxParam, Fin.val_one, one_ne_zero, ↓reduceIte,
          Fin.val_zero, cxTheta_apply]
        by_cases h12 : ω.1 = ω.2 <;> simp [h12, eq_comm]
      have hcoord : Measurable[m ()] (fun ω ↦ cxθStar 0 ω (cxa 0 0 ω)) := by
        have heqc : (fun ω ↦ cxθStar 0 ω (cxa 0 0 ω)) =
            fun ω ↦ ∑ c : Fin 64, if cxa 0 0 ω = c then cxθStar 0 ω c else 0 := by
          ext ω
          rw [Finset.sum_eq_single (cxa 0 0 ω)]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [heqc]
        let : MeasurableSpace CxΩ := m ()
        exact Finset.measurable_sum _ fun c _ ↦ Measurable.ite
          (measurableSet_eq_fun ha0 measurable_const)
          ((EuclideanSpace.proj (𝕜 := ℝ) c).measurable.comp hθ0) measurable_const
      rw [heq]
      let : MeasurableSpace CxΩ := m ()
      exact Measurable.ite (measurableSet_eq_fun hcoord measurable_const)
        measurable_const measurable_const
    have hresp : responseHist (fun v ↦ v) cxVhat cxs 0 0 =
        fun ω ↦ (fun q : (Fin 2 → ℝ) × Fin 2 ↦ q.1 q.2) (cxVhat 0 1 ω, cxs 0 1 ω) := rfl
    rw [hresp]
    have hm_prod : Measurable[m ()] (fun ω ↦ (cxVhat 0 1 ω, cxs 0 1 ω)) := hm1.prodMk hm2
    exact (cx_isLinearMixturePSRL.measurable_evalVal.comp hm_prod).stronglyMeasurable
  exact condVar_of_stronglyMeasurable_eq_zero (m := m ()) (hm := hm_le) hsm hint_resp

private lemma cx_valueCorFeatHist_eq (ω : CxΩ) :
    valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω =
      (3 : ℝ) • PiLp.single 2 ω.2 (1 : ℝ) := by
  rw [valueCorFeatHist_def, valueCorFeat_apply, integral_count, Fin.sum_univ_two]
  have hv : ∀ s' : Fin 2, cxVhat 0 (0 : Fin 25).castSucc.succ ω s' = if s' = 1 then 24 else 0 := by
    intro s'
    exact cxM_lin_valFun_param_one ω.2 ω.2 s'
  simp only [hv, Fin.isValue, zero_ne_one, ↓reduceIte, zero_smul, zero_add]
  ext j
  simp only [PiLp.smul_apply, smul_eq_mul, cxPhi, Fin.val_zero, ↓reduceIte,
    Fin.isValue, PiLp.single_apply, cxa]
  split_ifs <;> norm_num

private lemma cx_priorCov_diag (j : Fin 64) :
    priorCov cxP cxθStar 0 j j = (64 : ℝ) * cxWR j * (1 - cxWR j) := by
  rw [priorCov_apply]
  have hθ0_meas : Measurable (cxθStar 0) := measurable_of_finite _
  have hproj_meas : Measurable (fun z : EuclideanSpace ℝ (Fin 64) ↦ z j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).measurable
  have hmap := covariance_map (μ := cxP) (X := fun z : EuclideanSpace ℝ (Fin 64) ↦ z j)
    (Y := fun z : EuclideanSpace ℝ (Fin 64) ↦ z j) (Z := cxθStar 0)
    hproj_meas.aestronglyMeasurable hproj_meas.aestronglyMeasurable hθ0_meas.aemeasurable
  have hcomp_memLp : MemLp ((fun z : EuclideanSpace ℝ (Fin 64) ↦ z j) ∘ cxθStar 0) 2 cxP :=
    MemLp.of_bound (measurable_of_finite (α := CxΩ) _).aestronglyMeasurable 8
      (ae_of_all _ fun ω ↦ by
        simp only [Function.comp_apply, cxθStar, cxParam, Fin.val_zero, ↓reduceIte,
          cxTheta_apply, Real.norm_eq_abs]
        split_ifs <;> norm_num)
  rw [hmap, covariance_eq_sub hcomp_memLp hcomp_memLp]
  dsimp only [Function.comp_apply]
  have hm1 : ∫ ω, cxθStar 0 ω j ∂cxP = cxWR j * 8 := by
    have heq : (fun ω : CxΩ ↦ cxθStar 0 ω j) = fun ω ↦ if ω.1 = j then (8 : ℝ) else 0 := by
      ext ω; simp [cxθStar, cxParam, cxTheta_apply, eq_comm]
    rw [heq, integral_cxP_fst (fun x : Fin 64 ↦ if x = j then (8 : ℝ) else 0),
      Finset.sum_eq_single j]
    · simp [smul_eq_mul]
    · intro i _ hi; simp [hi]
    · intro hi; exact absurd (Finset.mem_univ j) hi
  have hm2 : ∫ ω, cxθStar 0 ω j * cxθStar 0 ω j ∂cxP = cxWR j * 64 := by
    have heq : (fun ω : CxΩ ↦ cxθStar 0 ω j * cxθStar 0 ω j) =
        fun ω ↦ if ω.1 = j then (64 : ℝ) else 0 := by
      ext ω; simp only [cxθStar, cxParam, Fin.val_zero, ↓reduceIte, cxTheta_apply, eq_comm]
      split_ifs <;> norm_num
    rw [heq, integral_cxP_fst (fun x : Fin 64 ↦ if x = j then (64 : ℝ) else 0),
      Finset.sum_eq_single j]
    · simp [smul_eq_mul]
    · intro i _ hi; simp [hi]
    · intro hi; exact absurd (Finset.mem_univ j) hi
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [hm1, hm2]
  ring

private lemma cx_lhs_eq (ω : CxΩ) :
    cxP[fun ω' ↦ |⟪cxθHat 0 0 ω' - cxP[cxθHat 0 0 | augHist cxs cxa cxπ cxVhat 0] ω',
        valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω'⟫_ℝ| |
        augHist cxs cxa cxπ cxVhat 0] ω = (70 / 3 : ℝ) := by
  have heq : augHist cxs cxa cxπ cxVhat 0 = ⊥ := augHist_zero _ _ _ _
  rw [heq, condExp_bot' (cxθHat 0 0), condExp_bot' _, probReal_univ, inv_one]
  dsimp only
  simp only [one_smul]
  have hint_inner : ∀ ω' : CxΩ,
      ⟪∫ x, cxθHat 0 0 x ∂cxP, valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat
          cxs cxa 0 0 ω'⟫_ℝ = cxWR ω'.2 * 24 := by
    intro ω'
    rw [real_inner_comm, ← integral_inner Integrable.of_finite]
    have hpt : (fun x : CxΩ ↦
        ⟪valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω',
          cxθHat 0 0 x⟫_ℝ) = fun x ↦ if x.2 = ω'.2 then (24 : ℝ) else 0 := by
      ext x
      rw [real_inner_comm, cx_valueCorFeatHist_eq, PiLp.inner_apply,
        Finset.sum_eq_single ω'.2]
      · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one,
          cxθHat, cxParam, Fin.val_zero, cxTheta_apply, RCLike.inner_apply, conj_trivial]
        by_cases hx : x.2 = ω'.2
        · simp [hx]; norm_num
        · simp [hx, Ne.symm hx]
      · intro i _ hi
        simp [hi]
      · intro hi
        exact absurd (Finset.mem_univ ω'.2) hi
    rw [hpt, integral_cxP_snd (fun j : Fin 64 ↦ if j = ω'.2 then (24 : ℝ) else 0),
      Finset.sum_eq_single ω'.2]
    · simp [smul_eq_mul]
    · intro j _ hj; simp [hj]
    · intro hj; exact absurd (Finset.mem_univ ω'.2) hj
  have hpt_abs : (fun ω' : CxΩ ↦
      |⟪cxθHat 0 0 ω' - ∫ x, cxθHat 0 0 x ∂cxP,
        valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω'⟫_ℝ|) =
      fun ω' ↦ if ω'.2 = 0 then (21 : ℝ) else (71 / 3 : ℝ) := by
    ext ω'
    rw [inner_sub_left, hint_inner]
    have hself : ⟪cxθHat 0 0 ω',
        valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω'⟫_ℝ = 24 := by
      rw [cx_valueCorFeatHist_eq, PiLp.inner_apply, Finset.sum_eq_single ω'.2]
      · simp [cxθHat, cxParam, cxTheta_apply]; norm_num
      · intro i _ hi; simp [hi]
      · intro hi; exact absurd (Finset.mem_univ ω'.2) hi
    rw [hself]
    by_cases h0 : ω'.2 = 0
    · simp [h0, cxWR]; norm_num
    · simp [h0, cxWR]; norm_num
  rw [hpt_abs,
    integral_cxP_snd (fun j : Fin 64 ↦ if j = 0 then (21 : ℝ) else (71 / 3 : ℝ)),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 64))]
  have hrest : (∑ j ∈ Finset.univ.erase (0 : Fin 64),
      cxWR j • (if j = 0 then (21 : ℝ) else (71 / 3 : ℝ))) =
      63 * ((1 / 72 : ℝ) * (71 / 3)) := by
    have hcongr : ∑ j ∈ Finset.univ.erase (0 : Fin 64),
          cxWR j • (if j = 0 then (21 : ℝ) else (71 / 3 : ℝ)) =
        ∑ _j ∈ Finset.univ.erase (0 : Fin 64), (1 / 72 : ℝ) * (71 / 3 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [cxWR, Finset.mem_erase.mp hj |>.1, smul_eq_mul]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin, nsmul_eq_mul]
    norm_num
  rw [hrest]
  simp only [cxWR, ↓reduceIte, smul_eq_mul]
  norm_num

private lemma cx_rhs_sq_ae :
    ∀ᵐ ω ∂cxP,
      (64 : ℝ) * cxP[fun ω' ↦ clippedStageStdSq cxP cxθStar (fun v ↦ v) cxVhat cxπ cxs cxa
          ((25 : ℝ) / 8) 0 0 ω' *
        min 1 (((valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω').ofLp ⬝ᵥ
          ((postCov cxP cxθStar cxs cxa cxπ cxVhat (0 : Fin 1).castSucc 0 ω').mulVec
            (valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω').ofLp)) /
          clippedStageStdSq cxP cxθStar (fun v ↦ v) cxVhat cxπ cxs cxa ((25 : ℝ) / 8) 0 0 ω') |
        augHist cxs cxa cxπ cxVhat (0 : Fin 1).castSucc] ω = (37433 / 72 : ℝ) := by
  have hσ2 : clippedStageStdSq cxP cxθStar (fun v ↦ v) cxVhat cxπ cxs cxa ((25 : ℝ) / 8) 0 0 =
      fun _ ↦ ((25 : ℝ) / 8) ^ 2 := by
    ext ω'
    rw [clippedStageStdSq_def, cx_stageVar_zero, condExp_zero, Pi.zero_apply]
    norm_num
  have hpcov := postCov_zero_ae_eq_priorCov cxP cxθStar cxs cxa cxπ cxVhat 0
    (measurable_of_finite _)
  have hquad : ∀ ω' : CxΩ,
      (valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω').ofLp ⬝ᵥ
        ((priorCov cxP cxθStar 0).mulVec
          (valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω').ofLp) =
      if ω'.2 = 0 then (63 : ℝ) else (71 / 9 : ℝ) := by
    intro ω'
    rw [cx_valueCorFeatHist_eq, dotProduct, Finset.sum_eq_single ω'.2]
    · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one,
        Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single ω'.2]
      · simp only [↓reduceIte, cx_priorCov_diag]
        by_cases h0 : ω'.2 = 0 <;> simp [h0, cxWR] <;> norm_num
      · intro k _ hk; simp [hk]
      · intro hk; exact absurd (Finset.mem_univ ω'.2) hk
    · intro j _ hj; simp [hj]
    · intro hj; exact absurd (Finset.mem_univ ω'.2) hj
  have hae_integrand :
      (fun ω' : CxΩ ↦
        clippedStageStdSq cxP cxθStar (fun v ↦ v) cxVhat cxπ cxs cxa ((25 : ℝ) / 8) 0 0 ω' *
          min 1 (((valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω').ofLp
              ⬝ᵥ ((postCov cxP cxθStar cxs cxa cxπ cxVhat (0 : Fin 1).castSucc 0 ω').mulVec
                (valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat
                  cxs cxa 0 0 ω').ofLp)) /
            clippedStageStdSq cxP cxθStar (fun v ↦ v) cxVhat cxπ cxs cxa
              ((25 : ℝ) / 8) 0 0 ω'))
      =ᵐ[cxP] fun ω' ↦ if ω'.2 = 0 then (625 / 64 : ℝ) else (71 / 9 : ℝ) := by
    filter_upwards [hpcov] with ω' hω'
    rw [hσ2, show (0 : Fin 1).castSucc = 0 from rfl, hω', hquad]
    by_cases h0 : ω'.2 = 0 <;> simp [h0] <;> norm_num
  have hce := condExp_congr_ae (m := augHist cxs cxa cxπ cxVhat (0 : Fin 1).castSucc) hae_integrand
  filter_upwards [hce] with ω hω
  rw [show (0 : Fin 1).castSucc = 0 from rfl] at hω ⊢
  rw [hω, augHist_zero, condExp_bot' _, probReal_univ, inv_one]
  dsimp only
  rw [one_smul,
    integral_cxP_snd (fun j : Fin 64 ↦ if j = 0 then (625 / 64 : ℝ) else (71 / 9 : ℝ)),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 64))]
  have hrest : (∑ j ∈ Finset.univ.erase (0 : Fin 64),
      cxWR j • (if j = 0 then (625 / 64 : ℝ) else (71 / 9 : ℝ))) =
      63 * ((1 / 72 : ℝ) * (71 / 9)) := by
    have hcongr : ∑ j ∈ Finset.univ.erase (0 : Fin 64),
          cxWR j • (if j = 0 then (625 / 64 : ℝ) else (71 / 9 : ℝ)) =
        ∑ _j ∈ Finset.univ.erase (0 : Fin 64), (1 / 72 : ℝ) * (71 / 9 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [cxWR, Finset.mem_erase.mp hj |>.1, smul_eq_mul]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin, nsmul_eq_mul]
    norm_num
  rw [hrest]
  simp only [cxWR, ↓reduceIte, smul_eq_mul]
  norm_num

end CounterexampleConstruction

/-- **Counterexample refuting literal **
(`sections/regret_decompose.tex:157-161`) when $\sigma_{\min} = H / \sqrt{d}$: with $L = 1$,
$H = 25$, $d = 64$, $\mathcal{S} = \mathrm{Fin}\,2$, $\mathcal{A} = \mathrm{Fin}\,64$, and
$\sigma_{\min} = 25 / 8$, all hypotheses (`IsLinearMixturePSRL`, `AsmpFeature`,
`AsmpMutualIndependence`, square-integrable `θStar`) hold with `stageVar = 0`, yet
`(RHS)^2 = 37433 / 72 < 39200 / 72 = (LHS)^2`, strictly violating the $\sqrt{d}$ bound almost
surely. -/
theorem one_episode_upper_bound_counterexample :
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
      (π : Fin L → Ω → Pol) (Vhat : Fin L → Fin (H + 2) → Ω → 𝒱)
      (s : Fin L → Fin (H + 1) → Ω → S) (a : Fin L → Fin H → Ω → A)
      (σMin : ℝ) (ℓ : Fin L) (h : Fin H),
      0 < L ∧ 0 < H ∧ 0 < d ∧ 0 < σMin ∧ (H : ℝ) / Real.sqrt d ≤ σMin ∧
        IsLinearMixturePSRL ν φ M_lin evalPol evalVal P θStar U θHat π Vhat s a ∧
        AsmpFeature ν φ ∧
        AsmpMutualIndependence P θStar ∧
        (∀ j, MemLp (θStar j) 2 P) ∧
        stageVar P θStar evalVal Vhat π s a ℓ h =ᵐ[P] 0 ∧
        (∀ᵐ ω ∂P,
          Real.sqrt (d : ℝ) * Real.sqrt
            (P[fun ω' ↦ clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω' *
              min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp ⬝ᵥ
                ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
                  (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp)) /
                clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω') |
              augHist s a π Vhat ℓ.castSucc] ω) <
            P[fun ω' ↦ |⟪θHat ℓ h ω' - P[θHat ℓ h | augHist s a π Vhat ℓ.castSucc] ω',
              valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω'⟫_ℝ| |
              augHist s a π Vhat ℓ.castSucc] ω) ∧
        ¬ (P[fun ω' ↦ |⟪θHat ℓ h ω' - P[θHat ℓ h | augHist s a π Vhat ℓ.castSucc] ω',
              valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω'⟫_ℝ| |
              augHist s a π Vhat ℓ.castSucc] ≤ᵐ[P]
          fun ω ↦ Real.sqrt ((d : ℝ) *
            P[fun ω' ↦ clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω' *
              min 1 (((valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp ⬝ᵥ
                ((postCov P θStar s a π Vhat ℓ.castSucc h ω').mulVec
                  (valueCorFeatHist ν φ evalVal Vhat s a ℓ h ω').ofLp)) /
                clippedStageStdSq P θStar evalVal Vhat π s a σMin ℓ h ω') |
              augHist s a π Vhat ℓ.castSucc] ω)) := by
  refine ⟨Fin 2, Fin 64, CxΩ, Fin 64, Fin 64, (Fin 2 → ℝ),
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    1, 25, 64, Measure.count, inferInstance,
    cxPhi, cxM_lin, cxEvalPol, (fun v ↦ v),
    cxP, inferInstance,
    cxθStar, cxU, cxθHat, cxπ, cxVhat, cxs, cxa,
    (25 : ℝ) / 8, 0, 0, ?_, ?_, ?_, ?_, ?_,
    cx_isLinearMixturePSRL, cxPhi_asmpFeature, cxθStar_asmpMutualIndep,
    fun j ↦ MemLp.of_bound (measurable_of_finite (α := CxΩ) _).aestronglyMeasurable 8
      (ae_of_all _ fun ω ↦ by
        rw [PiLp.norm_eq_of_L2]
        have hsum : ∑ i : Fin 64, ‖cxθStar j ω i‖ ^ 2 = 64 := by
          by_cases h0 : j.1 = 0
          · simp only [cxθStar, cxParam, h0, ↓reduceIte, cxTheta_apply, Real.norm_eq_abs]
            rw [Finset.sum_eq_single ω.1]
            · norm_num
            · intro b _ hb; simp [hb]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · simp only [cxθStar, cxParam, h0, ↓reduceIte, cxTheta_apply, Real.norm_eq_abs]
            rw [Finset.sum_eq_single 0]
            · norm_num
            · intro b _ hb; simp [hb]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum, show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]),
    EventuallyEq.of_eq cx_stageVar_zero, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have hsq : Real.sqrt (64 : ℝ) = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hsq]
  · filter_upwards [cx_rhs_sq_ae] with ω hω
    change Real.sqrt (64 : ℝ) * Real.sqrt _ < _
    rw [show (0 : Fin 1).castSucc = 0 from rfl] at hω ⊢
    rw [cx_lhs_eq ω, ← Real.sqrt_mul (by norm_num)]
    have hω' : (64 : ℝ) * cxP[fun ω' ↦
        clippedStageStdSq cxP cxθStar (fun v ↦ v) cxVhat cxπ cxs cxa ((25 : ℝ) / 8) 0 0 ω' *
          min 1 (((valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω').ofLp
            ⬝ᵥ ((postCov cxP cxθStar cxs cxa cxπ cxVhat 0 0 ω').mulVec
              (valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω').ofLp)) /
            clippedStageStdSq cxP cxθStar (fun v ↦ v) cxVhat cxπ cxs cxa
              ((25 : ℝ) / 8) 0 0 ω') |
        augHist cxs cxa cxπ cxVhat 0] ω = (37433 / 72 : ℝ) := hω
    rw [hω', Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro hle
    have hbad : ∀ᵐ ω ∂cxP, False := by
      filter_upwards [hle, cx_rhs_sq_ae] with ω hleω hω
      rw [show (0 : Fin 1).castSucc = 0 from rfl] at hω hleω
      have hl := cx_lhs_eq ω
      change _ ≤ Real.sqrt ((64 : ℝ) * _) at hleω
      rw [hl] at hleω
      have hω' : (64 : ℝ) * cxP[fun ω' ↦
          clippedStageStdSq cxP cxθStar (fun v ↦ v) cxVhat cxπ cxs cxa ((25 : ℝ) / 8) 0 0 ω' *
            min 1 (((valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω').ofLp
              ⬝ᵥ ((postCov cxP cxθStar cxs cxa cxπ cxVhat 0 0 ω').mulVec
                (valueCorFeatHist Measure.count cxPhi (fun v ↦ v) cxVhat cxs cxa 0 0 ω').ofLp)) /
              clippedStageStdSq cxP cxθStar (fun v ↦ v) cxVhat cxπ cxs cxa
                ((25 : ℝ) / 8) 0 0 ω') |
          augHist cxs cxa cxπ cxVhat 0] ω = (37433 / 72 : ℝ) := hω
      rw [hω'] at hleω
      have hsq : (70 / 3 : ℝ) ^ 2 ≤ (37433 / 72 : ℝ) := by
        calc (70 / 3 : ℝ) ^ 2 ≤ (Real.sqrt (37433 / 72 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (by norm_num) hleω 2
          _ = 37433 / 72 := Real.sq_sqrt (by norm_num)
      norm_num at hsq
    exact absurd (ae_iff.mp hbad) (by simp)

end Papers.arxiv_2403_11175

end
end

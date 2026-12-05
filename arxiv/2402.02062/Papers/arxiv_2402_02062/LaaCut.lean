module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Parsimonious Learning-Augmented Approximations for Dense Instances of
   $\mathcal{NP}$-hard Problems", arXiv:2402.02062, https://arxiv.org/abs/2402.02062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_02062.MaxCut
import CslibFrontier.Foundations.Analysis.SpecialFunctions.GoemansWilliamson
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.5: Algorithm `\textsc{LAA-Cut}` and Theorem `MaxcutTime` (`arXiv:2402.02062`)

This module formalizes Section 3.5 (`\label{maxcut_time}`, `main.tex:123-125, 354-376`) of
`arXiv:2402.02062`: combining `\textsc{LA-PTAS-Cut}` with boosted Goemans–Williamson random
hyperplane rounding (imported from `CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson` and
`CslibFrontier.Foundations.Analysis.SpecialFunctions.GoemansWilliamson`) to obtain an algorithm
`\textsc{LAA-Cut}` that is simultaneously `(1 - ε)`-consistent,
`(1 - ε - 8 * error / (δ * |S|))`-smooth, and `0.878`-robust with high probability in time
`O(n^{3.5})`.

## Main definitions

* `Papers.arxiv_2402_02062.gwSuccessProb`, `Papers.arxiv_2402_02062.maxCutSDPOpt`,
  `Papers.arxiv_2402_02062.gwBoostedVal`: Goemans–Williamson SDP optimum and `k`-trial boosted
  random hyperplane cut value.
* `Papers.arxiv_2402_02062.LaaCutSpace`, `Papers.arxiv_2402_02062.laaCutMeasure`,
  `Papers.arxiv_2402_02062.laaCutVal`, `Papers.arxiv_2402_02062.laaCutErr`:
  joint probability space and output of `\textsc{LAA-Cut}`.

## Main results

* `Papers.arxiv_2402_02062.gwSingleTrial_prob`, `Papers.arxiv_2402_02062.gwBoosted_fail_prob`:
  constant single-trial success probability for Goemans–Williamson rounding achieving `0.878` and
  exponential amplification over `k` independent trials (`main.tex:375`).
* `Papers.arxiv_2402_02062.laaCut_guarantee`, `Papers.arxiv_2402_02062.laaCut_runtime`:
  Theorem `MaxcutTime` (`main.tex:123-125, 367-376`).
-/

public section

namespace Papers.arxiv_2402_02062

open Cslib.Algorithms.Lean.MaxCut
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- Constant single-trial success-probability lower bound `τ_GW = (0.87856 - 0.878) / (1 - 0.878)`
for Goemans–Williamson hyperplane rounding achieving ratio `0.878`. -/
noncomputable def gwSuccessProb : ℝ :=
  (0.87856 - 0.878) / (1 - 0.878)

/-- `gwSuccessProb` is strictly positive. -/
theorem gwSuccessProb_pos : 0 < gwSuccessProb := by
  norm_num [gwSuccessProb]

/-- `gwSuccessProb ≤ 1`. -/
theorem gwSuccessProb_le_one : gwSuccessProb ≤ 1 := by
  norm_num [gwSuccessProb]

/-- Optimal SDP unit-vector assignment for `G` in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), obtained
via `Cslib.Algorithms.Lean.MaxCut.exists_isMaxOn_sdpValue`. -/
noncomputable def maxCutSDPOpt {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) :
    Fin n → EuclideanSpace ℝ (Fin n) := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, 0, fun h ↦ ?_⟩⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, NeZero.pos n⟩) h
    simp at this
  exact (exists_isMaxOn_sdpValue (F := EuclideanSpace ℝ (Fin n))
    (fun e : G.edgeFinset ↦ edgeEndpoints e.1) (fun _ ↦ (1 : ℝ))).choose

/-- Helper: real measure of `Set.univ` under a probability measure is `1`. -/
private theorem measureReal_univ_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : μ.real Set.univ = 1 := by
  rw [measureReal_def, measure_univ, ENNReal.toReal_one]

/-- Helper: real measure of any set under a probability measure is at most `1`. -/
private theorem measureReal_le_one_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (s := s))).trans_eq ENNReal.toReal_one

/-- Measurability of `r ↦ maxCutCutVal G (hyperplaneSide v r)` on `EuclideanSpace ℝ (Fin n)`. -/
private theorem measurable_maxCutCutVal_hyperplane {n : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    Measurable (fun r : EuclideanSpace ℝ (Fin n) ↦ maxCutCutVal G (hyperplaneSide v r)) := by
  classical
  have heq : (fun r : EuclideanSpace ℝ (Fin n) ↦ maxCutCutVal G (hyperplaneSide v r)) =
      fun r ↦ ∑ e : G.edgeFinset,
        if hyperplaneSide v r (edgeEndpoints e.1).1 ≠
            hyperplaneSide v r (edgeEndpoints e.1).2
        then (1 : ℝ) else 0 :=
    funext fun r ↦ by rw [maxCutCutVal_eq_cslibCutValue]; rfl
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun e _ ↦ ?_
  exact Measurable.ite (measurableSet_hyperplaneSide_ne v _ _) measurable_const measurable_const

/-- Single-trial Goemans–Williamson success probability via reverse Markov on `stdGaussian`:
for any graph `G` on `n ≥ 1` vertices, a single standard Gaussian hyperplane cut achieves value
at least `0.878 * maxCutOpt G` with probability at least `gwSuccessProb > 0` (`main.tex:375`). -/
theorem gwSingleTrial_prob {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) :
    gwSuccessProb ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {r | (0.878 : ℝ) * maxCutOpt G ≤
              maxCutCutVal G (hyperplaneSide (maxCutSDPOpt G) r)} := by
  classical
  set F := EuclideanSpace ℝ (Fin n)
  have : Nontrivial F := by
    refine ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, 0, fun h ↦ ?_⟩⟩
    have := congrArg (fun v : F ↦ v ⟨0, NeZero.pos n⟩) h
    simp at this
  set ends : G.edgeFinset → Fin n × Fin n := fun e ↦ edgeEndpoints e.1
  set v : Fin n → F := maxCutSDPOpt G
  have hv_spec : (∀ i, ‖v i‖ = 1) ∧
      IsMaxOn (sdpValue ends (fun _ ↦ (1 : ℝ))) {v' : Fin n → F | ∀ i, ‖v' i‖ = 1} v :=
    (exists_isMaxOn_sdpValue (F := F) ends (fun _ ↦ (1 : ℝ))).choose_spec
  let X : F → ℝ := fun r ↦ maxCutCutVal G (hyperplaneSide v r)
  have hX_eq : ∀ r : F, X r = cutValue ends (fun _ ↦ (1 : ℝ)) (hyperplaneSide v r) := fun r ↦
    maxCutCutVal_eq_cslibCutValue G (hyperplaneSide v r)
  have hX_le : ∀ r : F, X r ≤ maxCutOpt G := fun r ↦ maxCutCutVal_le_maxCutOpt G _
  rcases eq_or_lt_of_le (maxCutOpt_nonneg G) with hopt0 | hopt_pos
  · have huniv : {r : F | (0.878 : ℝ) * maxCutOpt G ≤ X r} = Set.univ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ← hopt0, mul_zero]
      exact maxCutCutVal_nonneg G _
    rw [huniv, measureReal_univ_one]
    exact gwSuccessProb_le_one
  · obtain ⟨aOpt, haOpt⟩ := exists_maxCutOpt G
    have hgw := goemansWilliamsonConstant_mul_cutValue_le_integral (F := F) ends
      (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) hv_spec.1 hv_spec.2 aOpt
    have hint_eq : ∫ r : F, cutValue ends (fun _ ↦ (1 : ℝ)) (hyperplaneSide v r) ∂stdGaussian F =
        ∫ r : F, X r ∂stdGaussian F :=
      integral_congr_ae (Filter.Eventually.of_forall fun r ↦ (hX_eq r).symm)
    rw [← maxCutCutVal_eq_cslibCutValue G aOpt, haOpt, hint_eq] at hgw
    have hX_int : Integrable X (stdGaussian F) := by
      have : X = fun r ↦ cutValue ends (fun _ ↦ (1 : ℝ)) (hyperplaneSide v r) := funext hX_eq
      rw [this]
      exact integrable_cutValue_hyperplaneSide ends (fun _ ↦ (1 : ℝ)) v (stdGaussian F)
    have hX_meas : Measurable X := measurable_maxCutCutVal_hyperplane G v
    let A : Set F := {r | (0.878 : ℝ) * maxCutOpt G ≤ X r}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const hX_meas
    have hsplit : ∫ r : F, X r ∂stdGaussian F =
        (∫ r in A, X r ∂stdGaussian F) + (∫ r in Aᶜ, X r ∂stdGaussian F) := by
      rw [← setIntegral_union disjoint_compl_right hA_meas.compl hX_int.integrableOn
        hX_int.integrableOn, Set.union_compl_self, setIntegral_univ]
    have hA_ub : ∫ r in A, X r ∂stdGaussian F ≤
        maxCutOpt G * (stdGaussian F).real A := by
      calc
        ∫ r in A, X r ∂stdGaussian F
          ≤ ∫ _r in A, maxCutOpt G ∂stdGaussian F :=
            setIntegral_mono_on hX_int.integrableOn (integrableOn_const (by simp)) hA_meas
              fun r _ ↦ hX_le r
        _ = (stdGaussian F).real A * maxCutOpt G := by
            rw [setIntegral_const, smul_eq_mul]
        _ = maxCutOpt G * (stdGaussian F).real A := mul_comm _ _
    have hAc_ub : ∫ r in Aᶜ, X r ∂stdGaussian F ≤
        (0.878 : ℝ) * maxCutOpt G * (stdGaussian F).real Aᶜ := by
      calc
        ∫ r in Aᶜ, X r ∂stdGaussian F
          ≤ ∫ _r in Aᶜ, ((0.878 : ℝ) * maxCutOpt G) ∂stdGaussian F :=
            setIntegral_mono_on hX_int.integrableOn (integrableOn_const (by simp)) hA_meas.compl
              fun r hr ↦ le_of_lt (not_le.mp hr)
        _ = (stdGaussian F).real Aᶜ * ((0.878 : ℝ) * maxCutOpt G) := by
            rw [setIntegral_const, smul_eq_mul]
        _ = (0.878 : ℝ) * maxCutOpt G * (stdGaussian F).real Aᶜ := mul_comm _ _
    have hcompl : (stdGaussian F).real Aᶜ = 1 - (stdGaussian F).real A := by
      rw [measureReal_compl hA_meas, measureReal_univ_one]
    have hα : (0.87856 : ℝ) < Real.goemansWilliamsonConstant := Real.lt_goemansWilliamsonConstant
    have h1 : (0.87856 : ℝ) * maxCutOpt G ≤ Real.goemansWilliamsonConstant * maxCutOpt G :=
      mul_le_mul_of_nonneg_right hα.le hopt_pos.le
    have hAc_ub' : ∫ r in Aᶜ, X r ∂stdGaussian F ≤
        (0.878 : ℝ) * maxCutOpt G * (1 - (stdGaussian F).real A) := by
      rwa [hcompl] at hAc_ub
    have hcomb : (0.87856 : ℝ) * maxCutOpt G ≤
        maxCutOpt G * (stdGaussian F).real A +
          (0.878 : ℝ) * maxCutOpt G * (1 - (stdGaussian F).real A) := by
      linarith
    have hdiv : (0.87856 - 0.878 : ℝ) * maxCutOpt G ≤
        (1 - 0.878 : ℝ) * maxCutOpt G * (stdGaussian F).real A := by linarith
    have hfin : (0.87856 - 0.878 : ℝ) ≤ (1 - 0.878 : ℝ) * (stdGaussian F).real A := by
      nlinarith
    change gwSuccessProb ≤ (stdGaussian F).real A
    rw [gwSuccessProb, div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 0.878)]
    linarith

/-- Best cut value among `k` independent Goemans–Williamson hyperplane trials (`k ≥ 1`). -/
noncomputable def gwBoostedVal {n k : ℕ} [NeZero n] [NeZero k] (G : SimpleGraph (Fin n))
    (rs : Fin k → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin k ↦
    maxCutCutVal G (hyperplaneSide (maxCutSDPOpt G) (rs j))

/-- Failure probability of `k` independent Goemans–Williamson hyperplane trials:
the best of `k` cuts falls below `0.878 * maxCutOpt G` with probability at most
`Real.exp (-gwSuccessProb * k)` (`main.tex:375`). -/
theorem gwBoosted_fail_prob {n k : ℕ} [NeZero n] [NeZero k] (G : SimpleGraph (Fin n)) :
    (Measure.pi fun _ : Fin k ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {rs | gwBoostedVal G rs < (0.878 : ℝ) * maxCutOpt G} ≤
      Real.exp (-gwSuccessProb * (k : ℝ)) := by
  classical
  set F := EuclideanSpace ℝ (Fin n)
  set μ := stdGaussian F
  let bad1 : Set F := {r | maxCutCutVal G (hyperplaneSide (maxCutSDPOpt G) r) <
    (0.878 : ℝ) * maxCutOpt G}
  have hmeas_cut : Measurable (fun r : F ↦ maxCutCutVal G (hyperplaneSide (maxCutSDPOpt G) r)) :=
    measurable_maxCutCutVal_hyperplane G (maxCutSDPOpt G)
  have hset_eq : {rs : Fin k → F | gwBoostedVal G rs < (0.878 : ℝ) * maxCutOpt G} =
      Set.univ.pi fun _ : Fin k ↦ bad1 := by
    ext rs
    simp only [Set.mem_ofPred_eq, gwBoostedVal, Finset.sup'_lt_iff, Finset.mem_univ,
      forall_true_left, Set.mem_univ_pi, bad1]
  rw [hset_eq, measureReal_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  have hsingle : (μ bad1).toReal ≤ 1 - gwSuccessProb := by
    have hgood := gwSingleTrial_prob G
    have hcompl : bad1 = {r : F | (0.878 : ℝ) * maxCutOpt G ≤
        maxCutCutVal G (hyperplaneSide (maxCutSDPOpt G) r)}ᶜ := by
      ext r
      simp [bad1]
    have hgood_meas : MeasurableSet {r : F | (0.878 : ℝ) * maxCutOpt G ≤
        maxCutCutVal G (hyperplaneSide (maxCutSDPOpt G) r)} :=
      measurableSet_le measurable_const hmeas_cut
    have hadd := measureReal_compl (μ := μ) hgood_meas
    rw [measureReal_univ_one] at hadd
    rw [hcompl, ← measureReal_def, hadd]
    linarith
  have hnonneg : 0 ≤ (μ bad1).toReal := ENNReal.toReal_nonneg
  have hexp : 1 - gwSuccessProb ≤ Real.exp (-gwSuccessProb) := by
    linarith [Real.add_one_le_exp (-gwSuccessProb)]
  calc
    (μ bad1).toReal ^ k ≤ (1 - gwSuccessProb) ^ k :=
      pow_le_pow_left₀ hnonneg hsingle k
    _ ≤ (Real.exp (-gwSuccessProb)) ^ k :=
      pow_le_pow_left₀ (by linarith [gwSuccessProb_le_one]) hexp k
    _ = Real.exp (-gwSuccessProb * (k : ℝ)) := by
      rw [← Real.exp_nat_mul]
      ring_nf

/-- Success probability lower bound of `k` independent Goemans–Williamson hyperplane trials:
the best of `k` cuts achieves at least `0.878 * maxCutOpt G` with probability at least
`1 - Real.exp (-gwSuccessProb * k)`. -/
theorem gwBoosted_good_prob {n k : ℕ} [NeZero n] [NeZero k] (G : SimpleGraph (Fin n)) :
    1 - Real.exp (-gwSuccessProb * (k : ℝ)) ≤
      (Measure.pi fun _ : Fin k ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {rs | (0.878 : ℝ) * maxCutOpt G ≤ gwBoostedVal G rs} := by
  set F := EuclideanSpace ℝ (Fin n)
  set μ₂ : Measure (Fin k → F) := Measure.pi fun _ : Fin k ↦ stdGaussian F
  let bad1 : Set F := {r | maxCutCutVal G (hyperplaneSide (maxCutSDPOpt G) r) <
    (0.878 : ℝ) * maxCutOpt G}
  let good₂ : Set (Fin k → F) :=
    {rs | (0.878 : ℝ) * maxCutOpt G ≤ gwBoostedVal G rs}
  have hfail : μ₂.real {rs | gwBoostedVal G rs < (0.878 : ℝ) * maxCutOpt G} ≤
      Real.exp (-gwSuccessProb * (k : ℝ)) := gwBoosted_fail_prob (k := k) G
  have hcompl : {rs : Fin k → F | gwBoostedVal G rs < (0.878 : ℝ) * maxCutOpt G} = good₂ᶜ := by
    ext rs; simp [good₂]
  have hbad_eq : good₂ᶜ = Set.univ.pi fun _ : Fin k ↦ bad1 := by
    ext rs
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, good₂, not_le, gwBoostedVal,
      Finset.sup'_lt_iff, Finset.mem_univ, forall_true_left, Set.mem_univ_pi, bad1]
  have hbad1_meas : MeasurableSet bad1 :=
    measurableSet_lt (measurable_maxCutCutVal_hyperplane G (maxCutSDPOpt G)) measurable_const
  have hgood₂_meas : MeasurableSet good₂ := by
    rw [← compl_compl good₂, hbad_eq]
    exact (MeasurableSet.univ_pi fun _ ↦ hbad1_meas).compl
  rw [hcompl, measureReal_compl hgood₂_meas, measureReal_univ_one] at hfail
  change 1 - Real.exp (-gwSuccessProb * (k : ℝ)) ≤ μ₂.real good₂
  linarith

/-- Product probability space for `\textsc{LAA-Cut}`: joint randomness of `\textsc{LA-PTAS-Cut}`
and `k` independent Goemans–Williamson hyperplane draws (`main.tex:361-376`). -/
abbrev LaaCutSpace (n s k : ℕ) : Type :=
  ((Fin s → Fin n) × (Fin n → Bool)) × (Fin k → EuclideanSpace ℝ (Fin n))

/-- Joint probability measure of `\textsc{LAA-Cut}` for a given predictor `aHat`. -/
noncomputable def laaCutMeasure {n s k : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (ε' : ℝ) (aHat : Fin n → Bool) : Measure (LaaCutSpace n s k) :=
  (laPtasCutPMF (s := s) G aHat ε').toMeasure.prod
    (Measure.pi fun _ : Fin k ↦ stdGaussian (EuclideanSpace ℝ (Fin n)))

/-- `laaCutMeasure` is a probability measure. -/
theorem isProbabilityMeasure_laaCutMeasure {n s k : ℕ} [NeZero n] (G : SimpleGraph (Fin n))
    (ε' : ℝ) (aHat : Fin n → Bool) :
    IsProbabilityMeasure (laaCutMeasure (s := s) (k := k) G ε' aHat) :=
  Measure.prod.instIsProbabilityMeasure _ _

/-- Objective value output by `\textsc{LAA-Cut}`: the maximum of `\textsc{LA-PTAS-Cut}` and
`k` boosted Goemans–Williamson trials (`main.tex:361-365`). -/
noncomputable def laaCutVal {n s k : ℕ} [NeZero n] [NeZero k] (G : SimpleGraph (Fin n))
    (ω : LaaCutSpace n s k) : ℝ :=
  max (maxCutCutVal G ω.1.2) (gwBoostedVal G ω.2)

/-- Observed prediction error on the sample `S` drawn by `\textsc{LAA-Cut}`. -/
def laaCutErr {n s k : ℕ} (a aHat : Fin n → Bool) (ω : LaaCutSpace n s k) : ℝ :=
  predictionError ω.1.1 a aHat

/-- **Theorem `MaxcutTime`** (`main.tex:123-125, 367-376`): for a `δ`-dense graph `G` on `n ≥ 2`
vertices (`δ > 0`), any `ε > 0`, sample size `s = Θ(ln n / (ε³ δ⁴))`, and `k ≥ 1` boosted
Goemans–Williamson trials, `\textsc{LAA-Cut}` simultaneously satisfies with probability at least
`p = 1 - 3 / n^2 - Real.exp (-gwSuccessProb * k)`:
1. `(1 - ε)`-consistency (`IsConsistent`),
2. `(1 - ε - 8 * error / (δ * s))`-smoothness (`IsSmoothApprox`),
3. `0.878`-robustness (`IsRobust`), and
4. the joint approximation ratio `max (1 - ε - 8 * error / (δ * s)) 0.878`. -/
theorem laaCut_guarantee {n s k : ℕ} [NeZero n] [NeZero k] (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) {δ ε : ℝ} (hδ_dense : IsDenseGraph G δ) (hδ : 0 < δ) (hε : 0 < ε)
    (a : Fin n → Bool) (ha_opt : maxCutCutVal G a = maxCutOpt G)
    (hs : 36 * Real.log n / (min (min ε 1 * δ / 64) 1 ^ 2 * δ) ≤ (s : ℝ))
    (hn_round : 2 * Real.sqrt (3 * (n : ℝ) * Real.log n) ≤ min ε 1 * δ * (n : ℝ) / 16)
    (hn_parity : 32 ≤ min ε 1 * δ * (n : ℝ) ^ 2) :
    let ε' : ℝ := min ε 1 * δ / 64
    let μ := laaCutMeasure (s := s) (k := k) G ε'
    let val : (Fin n → Bool) → LaaCutSpace n s k → ℝ := fun _ ω ↦ laaCutVal G ω
    let p : ℝ := 1 - 3 / (n : ℝ) ^ 2 - Real.exp (-gwSuccessProb * (k : ℝ))
    let γ : ℝ → ℝ := fun e ↦ 1 - ε - 8 * e / (δ * (s : ℝ))
    IsConsistent μ val a (maxCutOpt G) (1 - ε) p ∧
    IsSmoothApprox μ val (laaCutErr a) (maxCutOpt G) γ p ∧
    IsRobust μ val (maxCutOpt G) 0.878 p ∧
    ∀ aHat : Fin n → Bool,
      p ≤ (μ aHat).real
        {ω | max (γ (laaCutErr a aHat ω)) 0.878 * maxCutOpt G ≤ laaCutVal G ω} := by
  set ε' : ℝ := min ε 1 * δ / 64
  set μ := laaCutMeasure (s := s) (k := k) G ε'
  set p : ℝ := 1 - 3 / (n : ℝ) ^ 2 - Real.exp (-gwSuccessProb * (k : ℝ))
  set γ : ℝ → ℝ := fun e ↦ 1 - ε - 8 * e / (δ * (s : ℝ))
  have hprob : ∀ aHat, IsProbabilityMeasure (μ aHat) :=
    fun aHat ↦ isProbabilityMeasure_laaCutMeasure G ε' aHat
  have hjoint : ∀ aHat : Fin n → Bool,
      p ≤ (μ aHat).real
        {ω | max (γ (laaCutErr a aHat ω)) 0.878 * maxCutOpt G ≤ laaCutVal G ω} := by
    intro aHat
    have := hprob aHat
    set μ₁ : Measure ((Fin s → Fin n) × (Fin n → Bool)) :=
      (laPtasCutPMF (s := s) G aHat ε').toMeasure
    set μ₂ : Measure (Fin k → EuclideanSpace ℝ (Fin n)) :=
      Measure.pi fun _ : Fin k ↦ stdGaussian (EuclideanSpace ℝ (Fin n))
    let good₁ : Set ((Fin s → Fin n) × (Fin n → Bool)) :=
      {q | γ (predictionError q.1 a aHat) * maxCutOpt G ≤ maxCutCutVal G q.2}
    let good₂ : Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
      {rs | (0.878 : ℝ) * maxCutOpt G ≤ gwBoostedVal G rs}
    let target : Set (LaaCutSpace n s k) :=
      {ω | max (γ (laaCutErr a aHat ω)) 0.878 * maxCutOpt G ≤ laaCutVal G ω}
    have hprod_sub : good₁ ×ˢ good₂ ⊆ target := by
      intro ⟨q, rs⟩ ⟨hq, hrs⟩
      change max (γ (predictionError q.1 a aHat)) 0.878 * maxCutOpt G ≤
        max (maxCutCutVal G q.2) (gwBoostedVal G rs)
      rw [max_mul_of_nonneg _ _ (maxCutOpt_nonneg G)]
      exact max_le_max hq hrs
    have hμ₁_good : 1 - 3 / (n : ℝ) ^ 2 ≤ μ₁.real good₁ := by
      rw [measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
        (Set.to_countable good₁).measurableSet]
      exact laPtasCut_approx hn G hδ_dense hδ hε a aHat ha_opt hs hn_round hn_parity
    have hμ₂_good : 1 - Real.exp (-gwSuccessProb * (k : ℝ)) ≤ μ₂.real good₂ :=
      gwBoosted_good_prob (k := k) G
    have hprod_val : (μ aHat).real (good₁ ×ˢ good₂) = μ₁.real good₁ * μ₂.real good₂ := by
      change (μ₁.prod μ₂).real (good₁ ×ˢ good₂) = μ₁.real good₁ * μ₂.real good₂
      rw [measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    have hmono : (μ aHat).real (good₁ ×ˢ good₂) ≤ (μ aHat).real target :=
      measureReal_mono hprod_sub
    have h1le1 : μ₁.real good₁ ≤ 1 := measureReal_le_one_of_prob μ₁ good₁
    have h2le1 : μ₂.real good₂ ≤ 1 := measureReal_le_one_of_prob μ₂ good₂
    have hprod_ge : μ₁.real good₁ + μ₂.real good₂ - 1 ≤ μ₁.real good₁ * μ₂.real good₂ := by
      nlinarith
    change p ≤ (μ aHat).real target
    linarith
  refine ⟨?_, ?_, ?_, hjoint⟩
  · rw [isConsistent_iff]
    have := hprob a
    have hsub : {ω : LaaCutSpace n s k | max (γ (laaCutErr a a ω)) 0.878 * maxCutOpt G ≤
        laaCutVal G ω} ⊆
        {ω : LaaCutSpace n s k | (1 - ε) * maxCutOpt G ≤ laaCutVal G ω} := by
      intro ω hω
      have herr0 : laaCutErr a a ω = 0 := predictionError_eq_zero_of_eq fun _ ↦ rfl
      have hγ0 : γ (laaCutErr a a ω) = 1 - ε := by simp [γ, herr0]
      have hle : (1 - ε) * maxCutOpt G ≤ max (γ (laaCutErr a a ω)) 0.878 * maxCutOpt G :=
        mul_le_mul_of_nonneg_right (hγ0 ▸ le_max_left _ _) (maxCutOpt_nonneg G)
      exact hle.trans hω
    exact (hjoint a).trans (measureReal_mono hsub)
  · rw [isSmoothApprox_iff]
    refine ⟨by dsimp only [γ]; fun_prop, fun aHat ↦ ?_⟩
    have := hprob aHat
    have hsub : {ω : LaaCutSpace n s k | max (γ (laaCutErr a aHat ω)) 0.878 * maxCutOpt G ≤
        laaCutVal G ω} ⊆
        {ω : LaaCutSpace n s k | γ (laaCutErr a aHat ω) * maxCutOpt G ≤ laaCutVal G ω} := by
      intro ω hω
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (maxCutOpt_nonneg G)).trans hω
    exact (hjoint aHat).trans (measureReal_mono hsub)
  · rw [isRobust_iff]
    intro aHat
    have := hprob aHat
    have hsub : {ω : LaaCutSpace n s k | max (γ (laaCutErr a aHat ω)) 0.878 * maxCutOpt G ≤
        laaCutVal G ω} ⊆
        {ω : LaaCutSpace n s k | (0.878 : ℝ) * maxCutOpt G ≤ laaCutVal G ω} := by
      intro ω hω
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (maxCutOpt_nonneg G)).trans hω
    exact (hjoint aHat).trans (measureReal_mono hsub)

/-- Running-time bound for `\textsc{LAA-Cut}` (`main.tex:124, 362-364`): running
`\textsc{LA-PTAS-Cut}` and a parallel `O(n^{3.5})` Goemans–Williamson routine takes total time
`O(n^{3.5})`. -/
theorem laaCut_runtime {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n)
    (T_LP : ℕ → ℕ → ℝ) (T_GW : ℕ → ℝ) {C_LP C_GW : ℝ} (hC_LP : 0 ≤ C_LP)
    (hLP : ∀ v c : ℕ, T_LP v c ≤ C_LP * (max v c : ℝ) ^ ((5 : ℝ) / 2))
    (hGW : T_GW n ≤ C_GW * (n : ℝ) ^ ((7 : ℝ) / 2)) :
    ((s + 1 : ℕ) : ℝ) * T_LP n (2 * n) + T_GW n ≤
      (12 * C_LP + C_GW) * (n : ℝ) ^ ((7 : ℝ) / 2) := by
  have h1 := laPtasCut_runtime hn hs T_LP hC_LP hLP
  linarith

end Papers.arxiv_2402_02062

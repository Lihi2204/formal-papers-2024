module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Flood, Sayed Mostafa, "Survey Data
   Integration for Distribution Function Estimation", arXiv:2409.14284,
   https://arxiv.org/abs/2409.14284. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14284.Asymptotics
public import Papers.arxiv_2409_14284.VarianceQuantiles

import PaperLib.Statistics.Nonparametric.EmpiricalCdf
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Uniform
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Joint Non-Degenerate Intended-Domain Witness for Survey Data Integration

This module constructs a single non-degenerate, covariate-dependent linear Gaussian
survey-integration sequence under standard Lean axioms on which all finite-sample and asymptotic
regularity hypotheses and conclusions of Flood and Mostafa, *Survey Data Integration for
Distribution Function Estimation* (`arXiv:2409.14284`), hold simultaneously while the unweighted
nonprobability empirical distribution estimator is strictly biased at every finite population size.

## Main declarations

* `Papers.arxiv_2409_14284.exists_intendedDomain_surveyIntegration_witness`: joint intended-domain
  witness with genuinely varying covariates, nonzero true regression parameter, simple random
  sampling for sample `A`, covariate-stratified unequal-probability missing-at-random selection for
  sample `B`, and an exact root of the sample estimating equation satisfying all finite-sample and
  asymptotic regularity conditions and main conclusions together with strict selection bias of
  `naiveCdfEst`.

## Source correspondence

Source file: `manuscript.tex`.

* `\label{sup_mod}`, `\label{asymp}`--`\label{a6}`, `\label{lemma_1}`,
  `\label{theorem_1}`--`\label{theorem_4}`, `\label{asymp_bias_naive}`:
  `exists_intendedDomain_surveyIntegration_witness`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_14284

section IntendedDomainWitness

/-! ### 1. Finite-Population Strata, Covariates, and Linear Location-Scale Model -/

private abbrev WitU (k : ℕ) : Type := Fin (12 * (k + 1))

private instance instNeZeroWitUCard (k : ℕ) : NeZero (12 * (k + 1)) := ⟨by omega⟩

private def witNA (k : ℕ) : ℕ := 4 * (k + 1)
private def witNB (k : ℕ) : ℕ := 4 * (k + 1)

private def finInterval (N a len : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun u : Fin N ↦ a ≤ u.1 ∧ u.1 < a + len

private lemma mem_finInterval {N a len : ℕ} {u : Fin N} :
    u ∈ finInterval N a len ↔ a ≤ u.1 ∧ u.1 < a + len := by simp [finInterval]

private lemma card_finInterval {N a len : ℕ} (h : a + len ≤ N) : #(finInterval N a len) = len := by
  have hmap : Finset.map ⟨Fin.val, Fin.val_injective⟩ (finInterval N a len) =
      Finset.Ico a (a + len) := by
    ext n; simp only [Finset.mem_map, Finset.mem_Ico, mem_finInterval, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u, hu, hval⟩ ↦ hval ▸ hu, fun hn ↦ ⟨⟨n, by omega⟩, hn, rfl⟩⟩
  have hc := congrArg Finset.card hmap
  rwa [Finset.card_map, Nat.card_Ico, Nat.add_sub_cancel_left] at hc

private def witS1 (k : ℕ) : Finset (WitU k) := finInterval (12 * (k + 1)) 0 (6 * (k + 1))

private def witS2 (k : ℕ) : Finset (WitU k) :=
  finInterval (12 * (k + 1)) (6 * (k + 1)) (6 * (k + 1))

private lemma mem_witS1 {k : ℕ} {u : WitU k} : u ∈ witS1 k ↔ u.1 < 6 * (k + 1) := by
  simp [witS1, mem_finInterval]

private lemma mem_witS2 {k : ℕ} {u : WitU k} : u ∈ witS2 k ↔ 6 * (k + 1) ≤ u.1 := by
  rw [witS2, mem_finInterval]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩

private lemma disjoint_witS1_witS2 (k : ℕ) : Disjoint (witS1 k) (witS2 k) := by
  rw [Finset.disjoint_left]; intro u h1 h2; rw [mem_witS1] at h1; rw [mem_witS2] at h2; omega

private lemma union_witS1_witS2 (k : ℕ) : witS1 k ∪ witS2 k = Finset.univ := by
  ext u; simp only [Finset.mem_union, mem_witS1, mem_witS2, Finset.mem_univ, iff_true]; omega

private lemma card_witS1 (k : ℕ) : #(witS1 k) = 6 * (k + 1) := card_finInterval (by omega)
private lemma card_witS2 (k : ℕ) : #(witS2 k) = 6 * (k + 1) := card_finInterval (by omega)

private def witBlock1 (k : ℕ) (i₁ : Fin 6) : Finset (WitU k) :=
  finInterval (12 * (k + 1)) (i₁.1 * (k + 1)) (k + 1)

private def witBlock2 (k : ℕ) (i₂ : Fin 2) : Finset (WitU k) :=
  finInterval (12 * (k + 1)) (6 * (k + 1) + i₂.1 * (3 * (k + 1))) (3 * (k + 1))

private lemma card_witBlock1 (k : ℕ) (i₁ : Fin 6) : #(witBlock1 k i₁) = k + 1 :=
  card_finInterval (by fin_cases i₁ <;> dsimp <;> omega)

private lemma card_witBlock2 (k : ℕ) (i₂ : Fin 2) : #(witBlock2 k i₂) = 3 * (k + 1) :=
  card_finInterval (by fin_cases i₂ <;> dsimp <;> omega)

private lemma disjoint_witBlock1_witBlock2 (k : ℕ) (i₁ : Fin 6) (i₂ : Fin 2) :
    Disjoint (witBlock1 k i₁) (witBlock2 k i₂) := by
  rw [Finset.disjoint_left]; intro u h1 h2
  rw [witBlock1, mem_finInterval] at h1; rw [witBlock2, mem_finInterval] at h2
  have : u.1 < 6 * (k + 1) := by fin_cases i₁ <;> dsimp at h1 <;> omega
  omega

private def witSampleBSet (k : ℕ) (p : Fin 6 × Fin 2) : Finset (WitU k) :=
  witBlock1 k p.1 ∪ witBlock2 k p.2

private lemma card_witSampleBSet (k : ℕ) (p : Fin 6 × Fin 2) : #(witSampleBSet k p) = witNB k := by
  rw [witSampleBSet, Finset.card_union_of_disjoint (disjoint_witBlock1_witBlock2 k p.1 p.2),
    card_witBlock1, card_witBlock2, witNB]; omega

private lemma ext_fin1 {u v : EuclideanSpace ℝ (Fin 1)} (h : u 0 = v 0) : u = v := by
  ext i; fin_cases i; exact h

private lemma fin1_sum_apply {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 1))
    (i : Fin 1) : (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, PiLp.zero_apply]
  | cons a t hat ih => simp only [Finset.sum_cons, PiLp.add_apply, ih]

private lemma norm_sq_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp

private lemma norm_fin1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_fin1, Real.sqrt_sq_eq_abs]

private noncomputable def witX (k : ℕ) (u : WitU k) : EuclideanSpace ℝ (Fin 1) :=
  if u.1 < 6 * (k + 1) then EuclideanSpace.single 0 (-1) else EuclideanSpace.single 0 1

private noncomputable def witM (x b : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0 * b 0
private noncomputable def witNu (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := 1
private noncomputable def witW (x _ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := x
private noncomputable def witBeta : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
private noncomputable def witFLim (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := 1 / 2

private lemma witBeta_apply : witBeta 0 = 1 := by simp [witBeta]

private lemma witBeta_ne_zero : witBeta ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v ↦ v 0) h; simp [witBeta_apply] at h0

private lemma witX_apply_of_lt {k : ℕ} {u : WitU k} (hu : u.1 < 6 * (k + 1)) :
    witX k u 0 = -1 := by simp [witX, hu]

private lemma witX_apply_of_ge {k : ℕ} {u : WitU k} (hu : 6 * (k + 1) ≤ u.1) :
    witX k u 0 = 1 := by simp [witX, not_lt.mpr hu]

private lemma witX_sq (k : ℕ) (u : WitU k) : (witX k u 0) ^ 2 = 1 := by
  by_cases hu : u.1 < 6 * (k + 1)
  · rw [witX_apply_of_lt hu]; norm_num
  · rw [witX_apply_of_ge (not_lt.mp hu)]; norm_num

private lemma norm_witX (k : ℕ) (u : WitU k) : ‖witX k u‖ = 1 := by
  rw [norm_fin1]
  by_cases hu : u.1 < 6 * (k + 1)
  · rw [witX_apply_of_lt hu]; norm_num
  · rw [witX_apply_of_ge (not_lt.mp hu)]; norm_num

private lemma exists_witX_ne (k : ℕ) : ∃ u₁ u₂ : WitU k, witX k u₁ ≠ witX k u₂ := by
  refine ⟨⟨0, by omega⟩, ⟨6 * (k + 1), by omega⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun v ↦ v 0) h
  rw [witX_apply_of_lt (by dsimp; omega), witX_apply_of_ge (by dsimp; omega)] at h0
  norm_num at h0

/-! ### 2. Product Probability Spaces, Sample Designs, and Estimating-Equation Root -/

private abbrev WitDesign (k : ℕ) : Type := Finset (WitU k) × (Fin 6 × Fin 2)
private abbrev WitΩ (k : ℕ) : Type := WitDesign k × (WitU k → ℝ)

private noncomputable def witMuB : Measure (Fin 6 × Fin 2) := Measure.uniformOfFinset Finset.univ

private instance instIsProbabilityMeasureWitMuB : IsProbabilityMeasure witMuB := ⟨by
  rw [witMuB, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, filter_true, card_univ, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat]
  exact ENNReal.div_self (by norm_num) (by norm_num)⟩

private noncomputable def witMuA (k : ℕ) : Measure (Finset (WitU k)) :=
  uniformSubsetMeasure (WitU k) (witNA k)

private instance instIsProbabilityMeasureWitMuA (k : ℕ) : IsProbabilityMeasure (witMuA k) :=
  isProbabilityMeasure_uniformSubsetMeasure (by rw [Fintype.card_fin]; dsimp [witNA]; omega)

private noncomputable def witMuDesign (k : ℕ) : Measure (WitDesign k) := (witMuA k).prod witMuB

private instance instIsProbabilityMeasureWitMuDesign (k : ℕ) :
    IsProbabilityMeasure (witMuDesign k) := by unfold witMuDesign; infer_instance

private noncomputable def witMuEps (k : ℕ) : Measure (WitU k → ℝ) :=
  Measure.pi fun _ : WitU k ↦ gaussianReal 0 1

private instance instIsProbabilityMeasureWitMuEps (k : ℕ) : IsProbabilityMeasure (witMuEps k) := by
  unfold witMuEps; infer_instance

private noncomputable def witMu (k : ℕ) : Measure (WitΩ k) := (witMuDesign k).prod (witMuEps k)

private instance instIsProbabilityMeasureWitMu (k : ℕ) : IsProbabilityMeasure (witMu k) := by
  unfold witMu; infer_instance

private def witA (k : ℕ) (ω : WitΩ k) : Finset (WitU k) := ω.1.1
private def witB (k : ℕ) (ω : WitΩ k) : Finset (WitU k) := witSampleBSet k ω.1.2
private def witEps (k : ℕ) (ω : WitΩ k) : WitU k → ℝ := ω.2

private noncomputable def witY (k : ℕ) (ω : WitΩ k) (u : WitU k) : ℝ :=
  witM (witX k u) witBeta + witNu (witX k u) * witEps k ω u

private noncomputable def witBetaHat (k : ℕ) (ω : WitΩ k) : EuclideanSpace ℝ (Fin 1) :=
  (witNB k : ℝ)⁻¹ • ∑ j ∈ witB k ω, witY k ω j • witX k j

private lemma card_witB (k : ℕ) (ω : WitΩ k) : #(witB k ω) = witNB k := card_witSampleBSet k ω.1.2

private lemma measurableSet_witA (k : ℕ) (u : WitU k) : MeasurableSet {ω : WitΩ k | u ∈ witA k ω} :=
  (measurable_fst.comp measurable_fst) (measurableSet_mem_finset u)

private lemma measurableSet_witB (k : ℕ) (u : WitU k) : MeasurableSet {ω : WitΩ k | u ∈ witB k ω} :=
  (measurable_snd.comp measurable_fst)
    (MeasurableSet.of_discrete : MeasurableSet {p : Fin 6 × Fin 2 | u ∈ witSampleBSet k p})

private lemma measurable_witEps (k : ℕ) (u : WitU k) : Measurable fun ω : WitΩ k ↦ witEps k ω u :=
  (measurable_pi_apply u).comp measurable_snd

private lemma measurable_witY (k : ℕ) (u : WitU k) : Measurable fun ω : WitΩ k ↦ witY k ω u :=
  measurable_const.add (measurable_const.mul (measurable_witEps k u))

private lemma continuous_witM_uncurry :
    Continuous fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ witM z.1 z.2 :=
  ((PiLp.continuous_apply 2 _ 0).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)

private lemma measurable_witM (x : EuclideanSpace ℝ (Fin 1)) : Measurable (witM x) :=
  (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).measurable

private lemma measurable_witBetaHat (k : ℕ) : Measurable (witBetaHat k) := by
  have hrew : witBetaHat k = fun ω ↦ (witNB k : ℝ)⁻¹ • ∑ u : WitU k,
      {ω' : WitΩ k | u ∈ witB k ω'}.indicator (fun ω' ↦ witY k ω' u • witX k u) ω := by
    ext ω i; simp only [witBetaHat, PiLp.smul_apply, fin1_sum_apply, smul_eq_mul]; congr 1
    rw [sum_sample_eq_sum_indicator_dep (witB k) (fun ω' u ↦ witY k ω' u * witX k u i) ω]
    exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ witB k ω <;> simp [hu]
  rw [hrew]
  exact (measurable_const (a := (witNB k : ℝ)⁻¹)).smul (Finset.measurable_sum Finset.univ fun u _ ↦
    ((measurable_witY k u).smul_const (witX k u)).indicator (measurableSet_witB k u))

private lemma sampleEstimatingFun_witBetaHat (k : ℕ) (ω : WitΩ k) :
    sampleEstimatingFun (witB k ω) (witY k ω) (witX k) witM witW (witBetaHat k ω) = 0 := by
  apply ext_fin1
  have hnB : (witNB k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [witNB]; omega)
  simp only [sampleEstimatingFun_apply, witM, witW, witBetaHat, card_witB, PiLp.smul_apply,
    fin1_sum_apply, PiLp.zero_apply, smul_eq_mul]
  have hterm : ∀ j ∈ witB k ω,
      (witY k ω j - witX k j 0 * ((witNB k : ℝ)⁻¹ * ∑ l ∈ witB k ω, witY k ω l * witX k l 0)) *
        witX k j 0 =
      witY k ω j * witX k j 0 - (witNB k : ℝ)⁻¹ * ∑ l ∈ witB k ω, witY k ω l * witX k l 0 := by
    intro j _; linear_combination
      -((witNB k : ℝ)⁻¹ * ∑ l ∈ witB k ω, witY k ω l * witX k l 0) * witX_sq k j
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, card_witB,
    nsmul_eq_mul, mul_inv_cancel_left₀ hnB, sub_self, mul_zero]

private lemma hasLaw_witEps_snd (k : ℕ) : HasLaw (witEps k) (witMuEps k) (witMu k) :=
  MeasureTheory.measurePreserving_snd.hasLaw

private lemma hasLaw_witEps (k : ℕ) (u : WitU k) :
    HasLaw (fun ω ↦ witEps k ω u) (gaussianReal 0 1) (witMu k) :=
  ((MeasureTheory.measurePreserving_eval (fun _ : WitU k ↦ gaussianReal 0 1) u).comp
    MeasureTheory.measurePreserving_snd).hasLaw

private lemma memLp_witEps (k : ℕ) (u : WitU k) :
    MemLp (fun ω ↦ witEps k ω u) 2 (witMu k) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving
    ((MeasureTheory.measurePreserving_eval (fun _ : WitU k ↦ gaussianReal 0 1) u).comp
      MeasureTheory.measurePreserving_snd)

private lemma iIndepFun_witEps (k : ℕ) : iIndepFun (fun u ω ↦ witEps k ω u) (witMu k) :=
  (iIndepFun_iff_hasLaw_pi_pi (hasLaw_witEps k)).mpr (hasLaw_witEps_snd k)

private lemma indepFun_witAB_witEps (k : ℕ) :
    IndepFun (fun ω ↦ (witA k ω, witB k ω)) (witEps k) (witMu k) := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t _ ht ↦ ?_
  let S : Set (WitDesign k) := (fun d : WitDesign k ↦ (d.1, witSampleBSet k d.2)) ⁻¹' s
  have hpre₁ : (fun ω : WitΩ k ↦ (witA k ω, witB k ω)) ⁻¹' s = S ×ˢ Set.univ := by
    ext ω; simp [S, witA, witB]
  have hpre₂ : (witEps k) ⁻¹' t = Set.univ ×ˢ t := by ext ω; simp [witEps]
  unfold witMu
  rw [hpre₁, hpre₂, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    mul_one, one_mul]

private lemma indepFun_witB_witEps (k : ℕ) : IndepFun (witB k) (witEps k) (witMu k) :=
  (indepFun_witAB_witEps k).comp measurable_snd measurable_id

private lemma integral_popEstimatingFun_wit (k : ℕ) :
    ∫ ω, popEstimatingFun (witY k ω) (witX k) witM witW witBeta ∂(witMu k) = 0 := by
  refine integral_popEstimatingFun_eq_zero (witX k) witM witNu witW witBeta (fun _ _ ↦ rfl)
    (fun u ↦ (memLp_witEps k u).integrable one_le_two) (fun u ↦ ?_)
  have hmap := integral_map (measurable_witEps k u).aemeasurable
    (aestronglyMeasurable_id (μ := (witMu k).map (fun ω ↦ witEps k ω u)))
  rw [(hasLaw_witEps k u).map_eq] at hmap
  simpa using hmap.symm.trans (integral_id_gaussianReal (μ := 0) (v := 1))

/-! ### 3. Design Regularity for Samples `A` and `B` -/

private lemma map_witA_eq (k : ℕ) :
    (witMu k).map (witA k) = uniformSubsetMeasure (WitU k) (witNA k) :=
  (MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_fst).map_eq

private lemma map_designB_eq (k : ℕ) : (witMu k).map (fun ω : WitΩ k ↦ ω.1.2) = witMuB :=
  (MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_fst).map_eq

private lemma hasSamplingFractionLimits_wit : HasSamplingFractionLimits WitU witNA witNB := by
  refine ⟨?_, 1 / 3, ⟨by norm_num, by norm_num⟩, 1 / 3, ⟨by norm_num, by norm_num⟩,
    2 / 3, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · simp only [Fintype.card_fin]
    refine tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ?_
    obtain ⟨K, hK⟩ := exists_nat_gt b
    refine ⟨K, fun k hk ↦ hK.le.trans ?_⟩
    exact_mod_cast (by omega : K ≤ 12 * (k + 1))
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [witNA, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp [hk]; norm_num
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [witNB, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp [hk]; norm_num
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [witNA, witNB, Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    field_simp [hk]; norm_num

private lemma hasInclusionProbBounds_wit : HasInclusionProbBounds witMu witA witNA :=
  hasInclusionProbBounds_of_map_eq_uniformSubsetMeasure witMu witA witNA measurableSet_witA
    map_witA_eq (fun k ↦ by dsimp [witNA]; omega)
    (fun k ↦ by rw [Fintype.card_fin]; dsimp [witNA]; omega)

private lemma hasHTVarianceBound_wit : HasHTVarianceBound witMu witA witNA :=
  hasHTVarianceBound_of_map_eq_uniformSubsetMeasure witMu witA witNA measurableSet_witA
    map_witA_eq (fun k ↦ by rw [Fintype.card_fin]; omega) (fun k ↦ by dsimp [witNA]; omega)
    (fun k ↦ by rw [Fintype.card_fin]; dsimp [witNA]; omega)

private lemma inclusionProb_witA_eq (k : ℕ) (u : WitU k) :
    inclusionProb (witMu k) (witA k) u = 1 / 3 := by
  have hA : Measurable (witA k) := measurable_finset_of_mem (measurableSet_witA k)
  rw [inclusionProb_def,
    show {ω : WitΩ k | u ∈ witA k ω} = (witA k) ⁻¹' {s : Finset (WitU k) | u ∈ s} from rfl,
    ← map_measureReal_apply hA (measurableSet_mem_finset u), map_witA_eq k]
  change inclusionProb (uniformSubsetMeasure (WitU k) (witNA k)) id u = 1 / 3
  rw [inclusionProb_uniformSubsetMeasure (by dsimp [witNA]; omega)
    (by rw [Fintype.card_fin]; dsimp [witNA]; omega) u]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  simp only [witNA, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  field_simp [hk]; norm_num

private lemma jointInclusionProb_uniformSubsetMeasure_ne {U : Type*} [Fintype U]
    {q : ℕ} (hq2 : 2 ≤ q) (hqN : q ≤ Fintype.card U) {h i : U} (hhi : h ≠ i) :
    jointInclusionProb (uniformSubsetMeasure U q) id h i =
      ((q : ℝ) * ((q : ℝ) - 1)) / ((Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1)) := by
  classical
  have hN2 : 2 ≤ Fintype.card U := hq2.trans hqN
  have hN1 : 1 ≤ Fintype.card U := by omega
  have hq1 : 1 ≤ q := by omega
  have hN_ne : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1_ne : (Fintype.card U : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast hN2
    linarith
  have hch_ne : (Nat.choose (Fintype.card U) q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hqN).ne'
  have hc1 := Nat.add_one_mul_choose_eq (Fintype.card U - 2) (q - 2)
  rw [show Fintype.card U - 2 + 1 = Fintype.card U - 1 by omega,
    show q - 2 + 1 = q - 1 by omega] at hc1
  have hc2 := Nat.add_one_mul_choose_eq (Fintype.card U - 1) (q - 1)
  rw [Nat.sub_add_cancel hN1, Nat.sub_add_cancel hq1] at hc2
  have hchoose_nat : Fintype.card U * (Fintype.card U - 1) *
      Nat.choose (Fintype.card U - 2) (q - 2) = q * (q - 1) * Nat.choose (Fintype.card U) q := by
    nlinarith
  have hchooseR : (Fintype.card U : ℝ) * ((Fintype.card U : ℝ) - 1) *
      (Nat.choose (Fintype.card U - 2) (q - 2) : ℝ) =
      (q : ℝ) * ((q : ℝ) - 1) * (Nat.choose (Fintype.card U) q : ℝ) := by
    have hcast : ((Fintype.card U * (Fintype.card U - 1) *
        Nat.choose (Fintype.card U - 2) (q - 2) : ℕ) : ℝ) =
        ((q * (q - 1) * Nat.choose (Fintype.card U) q : ℕ) : ℝ) := by exact_mod_cast hchoose_nat
    simpa [Nat.cast_mul, Nat.cast_sub hN1, Nat.cast_sub hq1] using hcast
  have hset : {S : Finset U | h ∈ S ∧ i ∈ S} =
      ((Finset.univ.filter (fun S : Finset U ↦ h ∈ S ∧ i ∈ S) : Finset (Finset U)) :
        Set (Finset U)) := by ext S; simp
  have hinter : ((Finset.univ : Finset U).powersetCard q) ∩
      Finset.univ.filter (fun S : Finset U ↦ h ∈ S ∧ i ∈ S) =
      ((Finset.univ : Finset U).powersetCard q).filter ({h, i} ⊆ ·) := by
    ext S; simp [Finset.insert_subset_iff]
  have hcard_num : #(((Finset.univ : Finset U).powersetCard q).filter ({h, i} ⊆ ·)) =
      Nat.choose (Fintype.card U - 2) (q - 2) := by
    rw [Finset.card_filter_powersetCard_subset {h, i} Finset.univ q (Finset.subset_univ _)
      (by rw [Finset.card_pair hhi]; omega), Finset.card_pair hhi, Finset.card_univ]
  rw [jointInclusionProb_apply]
  change (uniformSubsetMeasure U q).real {S : Finset U | h ∈ S ∧ i ∈ S} = _
  rw [uniformSubsetMeasure_def, Measure.real, hset, uniformOn_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, hinter, hcard_num, Finset.card_powersetCard,
    Finset.card_univ]
  field_simp [hN_ne, hN1_ne, hch_ne]; linarith

private lemma jointInclusionProb_witA_bounds :
    ∃ M₁ M₂ : ℝ, ∀ k (h i : WitU k), 0 < jointInclusionProb (witMu k) (witA k) h i ∧
      M₁ ≤ (jointInclusionProb (witMu k) (witA k) h i - inclusionProb (witMu k) (witA k) h *
        inclusionProb (witMu k) (witA k) i) / jointInclusionProb (witMu k) (witA k) h i ∧
      (jointInclusionProb (witMu k) (witA k) h i - inclusionProb (witMu k) (witA k) h *
        inclusionProb (witMu k) (witA k) i) / jointInclusionProb (witMu k) (witA k) h i ≤ M₂ := by
  refine ⟨-1, 1, fun k h i ↦ ?_⟩
  have hA : Measurable (witA k) := measurable_finset_of_mem (measurableSet_witA k)
  have hm_hi : MeasurableSet {S : Finset (WitU k) | h ∈ S ∧ i ∈ S} :=
    (measurableSet_mem_finset h).inter (measurableSet_mem_finset i)
  have hjoint_map : jointInclusionProb (witMu k) (witA k) h i =
      jointInclusionProb (uniformSubsetMeasure (WitU k) (witNA k)) id h i := by
    rw [jointInclusionProb_apply, jointInclusionProb_apply,
      show {ω : WitΩ k | h ∈ witA k ω ∧ i ∈ witA k ω} =
        (witA k) ⁻¹' {S : Finset (WitU k) | h ∈ S ∧ i ∈ S} from rfl,
      ← map_measureReal_apply hA hm_hi, map_witA_eq k]; rfl
  have hπh := inclusionProb_witA_eq k h
  have hπi := inclusionProb_witA_eq k i
  have hge : (1 : ℝ) / 11 ≤ jointInclusionProb (witMu k) (witA k) h i := by
    by_cases hhi : h = i
    · subst hhi; rw [jointInclusionProb_self, hπh]; norm_num
    · rw [hjoint_map, jointInclusionProb_uniformSubsetMeasure_ne
        (by dsimp [witNA]; omega) (by rw [Fintype.card_fin]; dsimp [witNA]; omega) hhi]
      simp only [witNA, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hden : 0 < (12 * ((k : ℝ) + 1)) * (12 * ((k : ℝ) + 1) - 1) := by nlinarith
      rw [div_le_div_iff₀ (by norm_num) hden]; nlinarith
  have hpos : 0 < jointInclusionProb (witMu k) (witA k) h i := by linarith
  exact ⟨hpos, (le_div_iff₀ hpos).mpr (by rw [hπh, hπi]; linarith),
    (div_le_iff₀ hpos).mpr (by rw [hπh, hπi]; linarith)⟩

private lemma card_filter_witSampleBSet_of_lt {k : ℕ} {u : WitU k} (hu : u.1 < 6 * (k + 1)) :
    #(Finset.univ.filter fun p : Fin 6 × Fin 2 ↦ u ∈ witSampleBSet k p) = 2 := by
  have hnot2 (i₂ : Fin 2) : u ∉ witBlock2 k i₂ := by rw [witBlock2, mem_finInterval]; omega
  have hex : ∃ i₁ : Fin 6, ∀ p : Fin 6 × Fin 2, u ∈ witSampleBSet k p ↔ p.1 = i₁ := by
    by_cases h0 : u.1 < 1 * (k + 1)
    · refine ⟨0, fun ⟨j₁, j₂⟩ ↦ ?_⟩
      simp only [witSampleBSet, Finset.mem_union, hnot2 j₂, or_false, witBlock1, mem_finInterval]
      fin_cases j₁ <;> simp <;> omega
    · by_cases h1 : u.1 < 2 * (k + 1)
      · refine ⟨1, fun ⟨j₁, j₂⟩ ↦ ?_⟩
        simp only [witSampleBSet, Finset.mem_union, hnot2 j₂, or_false, witBlock1, mem_finInterval]
        fin_cases j₁ <;> simp <;> omega
      · by_cases h2 : u.1 < 3 * (k + 1)
        · refine ⟨2, fun ⟨j₁, j₂⟩ ↦ ?_⟩
          simp only [witSampleBSet, Finset.mem_union, hnot2 j₂, or_false, witBlock1,
            mem_finInterval]
          fin_cases j₁ <;> simp <;> omega
        · by_cases h3 : u.1 < 4 * (k + 1)
          · refine ⟨3, fun ⟨j₁, j₂⟩ ↦ ?_⟩
            simp only [witSampleBSet, Finset.mem_union, hnot2 j₂, or_false, witBlock1,
              mem_finInterval]
            fin_cases j₁ <;> simp <;> omega
          · by_cases h4 : u.1 < 5 * (k + 1)
            · refine ⟨4, fun ⟨j₁, j₂⟩ ↦ ?_⟩
              simp only [witSampleBSet, Finset.mem_union, hnot2 j₂, or_false, witBlock1,
                mem_finInterval]
              fin_cases j₁ <;> simp <;> omega
            · refine ⟨5, fun ⟨j₁, j₂⟩ ↦ ?_⟩
              simp only [witSampleBSet, Finset.mem_union, hnot2 j₂, or_false, witBlock1,
                mem_finInterval]
              fin_cases j₁ <;> simp <;> omega
  obtain ⟨i₁, hi₁⟩ := hex
  have hfeq : (Finset.univ.filter fun p : Fin 6 × Fin 2 ↦ u ∈ witSampleBSet k p) =
      ({i₁} : Finset (Fin 6)) ×ˢ (Finset.univ : Finset (Fin 2)) := by
    ext ⟨j₁, j₂⟩; simp [hi₁ (j₁, j₂), eq_comm]
  rw [hfeq, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, one_mul]

private lemma card_filter_witSampleBSet_of_ge {k : ℕ} {u : WitU k} (hu : 6 * (k + 1) ≤ u.1) :
    #(Finset.univ.filter fun p : Fin 6 × Fin 2 ↦ u ∈ witSampleBSet k p) = 6 := by
  have hnot1 (i₁ : Fin 6) : u ∉ witBlock1 k i₁ := by
    rw [witBlock1, mem_finInterval]; fin_cases i₁ <;> dsimp <;> omega
  have hex : ∃ i₂ : Fin 2, ∀ p : Fin 6 × Fin 2, u ∈ witSampleBSet k p ↔ p.2 = i₂ := by
    by_cases h0 : u.1 < 9 * (k + 1)
    · refine ⟨0, fun ⟨j₁, j₂⟩ ↦ ?_⟩
      simp only [witSampleBSet, Finset.mem_union, hnot1 j₁, false_or, witBlock2, mem_finInterval]
      fin_cases j₂ <;> simp <;> omega
    · refine ⟨1, fun ⟨j₁, j₂⟩ ↦ ?_⟩
      simp only [witSampleBSet, Finset.mem_union, hnot1 j₁, false_or, witBlock2, mem_finInterval]
      fin_cases j₂ <;> simp <;> omega
  obtain ⟨i₂, hi₂⟩ := hex
  have hfeq : (Finset.univ.filter fun p : Fin 6 × Fin 2 ↦ u ∈ witSampleBSet k p) =
      (Finset.univ : Finset (Fin 6)) ×ˢ ({i₂} : Finset (Fin 2)) := by
    ext ⟨j₁, j₂⟩; simp [hi₂ (j₁, j₂), eq_comm]
  rw [hfeq, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_singleton, mul_one]

private lemma inclusionProb_witB_of_lt {k : ℕ} {u : WitU k} (hu : u.1 < 6 * (k + 1)) :
    inclusionProb (witMu k) (witB k) u = 1 / 6 := by
  have hm : Measurable (fun ω : WitΩ k ↦ ω.1.2) := measurable_snd.comp measurable_fst
  rw [inclusionProb_def,
    show {ω : WitΩ k | u ∈ witB k ω} =
      (fun ω : WitΩ k ↦ ω.1.2) ⁻¹' {p : Fin 6 × Fin 2 | u ∈ witSampleBSet k p} from rfl,
    ← map_measureReal_apply hm MeasurableSet.of_discrete,
    map_designB_eq k, witMuB, Measure.real, Measure.uniformOfFinset_apply]
  simp only [Set.mem_ofPred_eq, card_filter_witSampleBSet_of_lt hu, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]
  norm_num

private lemma inclusionProb_witB_of_ge {k : ℕ} {u : WitU k} (hu : 6 * (k + 1) ≤ u.1) :
    inclusionProb (witMu k) (witB k) u = 1 / 2 := by
  have hm : Measurable (fun ω : WitΩ k ↦ ω.1.2) := measurable_snd.comp measurable_fst
  rw [inclusionProb_def,
    show {ω : WitΩ k | u ∈ witB k ω} =
      (fun ω : WitΩ k ↦ ω.1.2) ⁻¹' {p : Fin 6 × Fin 2 | u ∈ witSampleBSet k p} from rfl,
    ← map_measureReal_apply hm MeasurableSet.of_discrete,
    map_designB_eq k, witMuB, Measure.real, Measure.uniformOfFinset_apply]
  simp only [Set.mem_ofPred_eq, card_filter_witSampleBSet_of_ge hu, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin]
  norm_num

private lemma hasPositiveSelectionSeq_wit : HasPositiveSelectionSeq witMu witB := fun k u ↦ by
  by_cases hu : u.1 < 6 * (k + 1)
  · rw [inclusionProb_witB_of_lt hu]; norm_num
  · rw [inclusionProb_witB_of_ge (not_lt.mp hu)]; norm_num

/-! ### 4. Root-`n_B` Consistency, Conditional i.i.d. Pseudo-Residuals, and Regression Modulus -/

private lemma witBetaHat_sub_apply (k : ℕ) (ω : WitΩ k) :
    (witBetaHat k ω - witBeta) 0 =
      (witNB k : ℝ)⁻¹ * ∑ j ∈ witB k ω, witEps k ω j * witX k j 0 := by
  have hnB : (witNB k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [witNB]; omega)
  simp only [PiLp.sub_apply, witBetaHat, witBeta_apply, PiLp.smul_apply, fin1_sum_apply,
    smul_eq_mul, witY, witM, witNu, one_mul, add_mul]
  have hterm : ∀ j ∈ witB k ω,
      witX k j 0 * 1 * witX k j 0 + witEps k ω j * witX k j 0 =
        1 + witEps k ω j * witX k j 0 := fun j _ ↦ by linear_combination witX_sq k j
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, card_witB,
    nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ hnB, add_sub_cancel_left]

private lemma integral_sq_sum_witMuEps (k : ℕ) (s : Finset (WitU k)) :
    ∫ e, (∑ j ∈ s, e j * witX k j 0) ^ 2 ∂(witMuEps k) = (#s : ℝ) := by
  let Z : WitU k → (WitU k → ℝ) → ℝ := fun j e ↦ witX k j 0 * e j
  have hLawE : ∀ j : WitU k, HasLaw (fun e : WitU k → ℝ ↦ e j) (gaussianReal 0 1) (witMuEps k) :=
    fun j ↦ (MeasureTheory.measurePreserving_eval (fun _ : WitU k ↦ gaussianReal 0 1) j).hasLaw
  have hiIndepE : iIndepFun (fun (j : WitU k) (e : WitU k → ℝ) ↦ e j) (witMuEps k) :=
    (iIndepFun_iff_hasLaw_pi_pi hLawE).mpr ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hZ_lp : ∀ j : WitU k, MemLp (Z j) 2 (witMuEps k) := fun j ↦
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (MeasureTheory.measurePreserving_eval (fun _ : WitU k ↦ gaussianReal 0 1) j)).const_mul _
  have hZ_mean : ∀ j : WitU k, ∫ e, Z j e ∂(witMuEps k) = 0 := fun j ↦ by
    dsimp only [Z]; rw [integral_const_mul]
    have hmap := integral_map (μ := witMuEps k) (measurable_pi_apply j).aemeasurable
      (aestronglyMeasurable_id (μ := (witMuEps k).map (fun e : WitU k → ℝ ↦ e j)))
    rw [(hLawE j).map_eq] at hmap
    dsimp only [id] at hmap
    rw [← hmap, integral_id_gaussianReal, mul_zero]
  have hZ_var : ∀ j : WitU k, Var[Z j; witMuEps k] = 1 := fun j ↦ by
    dsimp only [Z]; rw [variance_const_mul, witX_sq k j, one_mul]
    have hv := variance_map (μ := witMuEps k) aemeasurable_id (measurable_pi_apply j).aemeasurable
    rw [(hLawE j).map_eq, variance_id_gaussianReal] at hv
    exact hv.symm.trans (by simp)
  have hZ_indep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) (witMuEps k) := fun i j hij ↦
    (hiIndepE.indepFun hij).comp (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)
  have hsum_lp : MemLp (∑ j ∈ s, Z j) 2 (witMuEps k) := memLp_finsetSum' s fun j _ ↦ hZ_lp j
  have hsum_mean : ∫ e, (∑ j ∈ s, Z j) e ∂(witMuEps k) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum s fun j _ ↦ (hZ_lp j).integrable one_le_two]
    exact Finset.sum_eq_zero fun j _ ↦ hZ_mean j
  have hvar_sum : Var[∑ j ∈ s, Z j; witMuEps k] = (#s : ℝ) := by
    rw [IndepFun.variance_sum (fun j _ ↦ hZ_lp j) (fun i _ j _ hij ↦ hZ_indep hij)]; simp [hZ_var]
  have hvar_eq := variance_eq_sub hsum_lp
  rw [hvar_sum, hsum_mean, zero_pow two_ne_zero, sub_zero] at hvar_eq
  have hcongr : (fun e : WitU k → ℝ ↦ (∑ j ∈ s, e j * witX k j 0) ^ 2) =
      ((∑ j ∈ s, Z j) ^ 2 : (WitU k → ℝ) → ℝ) := by
    ext e; simp only [Pi.pow_apply, Finset.sum_apply, Z, mul_comm]
  rw [hcongr, ← hvar_eq]

private lemma integrable_and_integral_norm_witBetaHat_sub_sq (k : ℕ) :
    Integrable (fun ω : WitΩ k ↦ ‖witBetaHat k ω - witBeta‖ ^ 2) (witMu k) ∧
      ∫ ω, ‖witBetaHat k ω - witBeta‖ ^ 2 ∂(witMu k) = (witNB k : ℝ)⁻¹ := by
  have hnB : (witNB k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [witNB]; omega)
  have hfun : (fun ω : WitΩ k ↦ ‖witBetaHat k ω - witBeta‖ ^ 2) = fun ω ↦ ((witNB k : ℝ)⁻¹) ^ 2 *
      (∑ j ∈ witSampleBSet k ω.1.2, ω.2 j * witX k j 0) ^ 2 := by
    ext ω; rw [norm_sq_fin1, witBetaHat_sub_apply, mul_pow]; rfl
  have hint : Integrable (fun ω : WitΩ k ↦ ‖witBetaHat k ω - witBeta‖ ^ 2) (witMu k) := by
    rw [hfun]
    let g : WitU k → WitΩ k → ℝ := fun u ↦ {ω' : WitΩ k | u ∈ witB k ω'}.indicator
      (fun ω' ↦ witEps k ω' u * witX k u 0)
    have hsum : (fun ω : WitΩ k ↦ ∑ j ∈ witSampleBSet k ω.1.2, ω.2 j * witX k j 0) =
        ∑ u ∈ Finset.univ, g u := by
      ext ω; rw [Finset.sum_apply]
      exact sum_sample_eq_sum_indicator_dep (witB k) (fun ω' u ↦ witEps k ω' u * witX k u 0) ω
    have hlp : MemLp (fun ω : WitΩ k ↦ ∑ j ∈ witSampleBSet k ω.1.2, ω.2 j * witX k j 0)
        2 (witMu k) := by
      rw [hsum]; exact memLp_finsetSum' Finset.univ fun u _ ↦
        MemLp.indicator (measurableSet_witB k u).nullMeasurableSet
          ((memLp_witEps k u).mul_const (witX k u 0))
    exact hlp.integrable_sq.const_mul _
  refine ⟨hint, ?_⟩
  have hint' : Integrable (fun ω : WitΩ k ↦ ‖witBetaHat k ω - witBeta‖ ^ 2)
      ((witMuDesign k).prod (witMuEps k)) := hint
  change ∫ ω, ‖witBetaHat k ω - witBeta‖ ^ 2 ∂((witMuDesign k).prod (witMuEps k)) = (witNB k : ℝ)⁻¹
  rw [integral_prod _ hint']
  have hinner : ∀ d : WitDesign k,
      ∫ e, ‖witBetaHat k (d, e) - witBeta‖ ^ 2 ∂(witMuEps k) = (witNB k : ℝ)⁻¹ := fun d ↦ by
    have hd : (fun e : WitU k → ℝ ↦ ‖witBetaHat k (d, e) - witBeta‖ ^ 2) = fun e ↦
        ((witNB k : ℝ)⁻¹) ^ 2 * (∑ j ∈ witSampleBSet k d.2, e j * witX k j 0) ^ 2 :=
      funext fun e ↦ by simpa using congrFun hfun (d, e)
    rw [hd, integral_const_mul, integral_sq_sum_witMuEps k (witSampleBSet k d.2),
      card_witSampleBSet]
    field_simp [hnB]
  simp_rw [hinner, integral_const, probReal_univ, one_smul]

private lemma hasRootConsistentParam_wit :
    HasRootConsistentParam witMu witNB witBetaHat witBeta (Metric.closedBall witBeta 1) := by
  refine ⟨isCompact_closedBall witBeta 1, Metric.mem_closedBall_self zero_le_one, ?_⟩
  rw [isBigOInProb_iff]; intro η hη
  let M : ℝ := Real.sqrt (2 / η) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, Eventually.of_forall fun k ↦ ?_⟩
  have hnB_pos : (0 : ℝ) < witNB k := Nat.cast_pos.mpr (by dsimp [witNB]; omega)
  have hM_sq_gt : 1 / η < M ^ 2 := by
    have h1 : Real.sqrt (2 / η) < M := by dsimp [M]; linarith
    have h2 : (Real.sqrt (2 / η)) ^ 2 < M ^ 2 :=
      pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at h2
    linarith [div_lt_div_of_pos_right one_lt_two hη]
  have hsub : {ω : WitΩ k | M * (Real.sqrt (witNB k : ℝ))⁻¹ < ‖witBetaHat k ω - witBeta‖} ⊆
      {ω : WitΩ k | M ^ 2 * (witNB k : ℝ)⁻¹ ≤ ‖witBetaHat k ω - witBeta‖ ^ 2} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsq := (pow_lt_pow_left₀ hω (by positivity) two_ne_zero).le
    rwa [mul_pow, inv_pow, Real.sq_sqrt hnB_pos.le] at hsq
  obtain ⟨hint_sq, hval_sq⟩ := integrable_and_integral_norm_witBetaHat_sub_sq k
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    hint_sq (M ^ 2 * (witNB k : ℝ)⁻¹)
  rw [hval_sq] at hmark
  have hle : (witMu k).real
      {ω : WitΩ k | M ^ 2 * (witNB k : ℝ)⁻¹ ≤ ‖witBetaHat k ω - witBeta‖ ^ 2} ≤ (M ^ 2)⁻¹ :=
    ((le_div_iff₀' (by positivity)).mpr hmark).trans_eq (by field_simp [hnB_pos.ne', hM_pos.ne'])
  have hinv_lt : (M ^ 2)⁻¹ < η :=
    (inv_lt_comm₀ (sq_pos_of_pos hM_pos) hη).mpr (by simpa [one_div] using hM_sq_gt)
  exact (measureReal_mono hsub).trans_lt (hle.trans_lt hinv_lt)

private lemma hasCondIIDPseudoResiduals_wit (k : ℕ) :
    HasCondIIDPseudoResiduals (witMu k) (witA k) (witB k) (witY k) (witX k) witM witNu witBeta
      (gaussianReal 0 1) :=
  hasCondIIDPseudoResiduals_of_indepFun (witX k) witM witNu witBeta
    (indepFun_witAB_witEps k) (iIndepFun_witEps k) (hasLaw_witEps k)
    (fun _ ↦ zero_lt_one) (fun _ _ ↦ rfl)

private lemma hasAsymptoticIIDPseudoResiduals_wit :
    HasAsymptoticIIDPseudoResiduals witMu witA witB witY witX witM witNu witNB witBeta
      (gaussianReal 0 1) :=
  ⟨card_witB, by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; exact withDensity_absolutelyContinuous _ _,
    fun k ↦ hasCondIIDPseudoResiduals_wit k⟩

private lemma hasLocalRegressionModulus_wit :
    HasLocalRegressionModulus witX witM witNu witBeta :=
  hasLocalRegressionModulus_of_continuous_of_bounded witX witM witNu witBeta
    continuous_witM_uncurry continuous_const (fun _ ↦ zero_lt_one)
    ⟨1, zero_le_one, fun k u ↦ (norm_witX k u).le⟩

/-! ### 5. Smooth Pseudo-CDF Limit (Assumption 6) and Local Variation (Assumption 7) -/

private lemma abs_cdf_gaussianReal_sub_le (x y : ℝ) :
    |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y| ≤ |x - y| := by
  have hderiv : ∀ t : ℝ, HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t :=
    fun t ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
  have hbound : ∀ t : ℝ, ‖gaussianPDFReal 0 1 t‖ ≤ 1 := fun t ↦ by
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t), gaussianPDFReal]
    have hexp : Real.exp (-(t - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div]
      exact neg_nonpos.mpr (by positivity)
    have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * (1 : ℝ≥0)) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      have hpi := Real.two_le_pi; norm_num; linarith
    exact (mul_le_mul (inv_le_one_of_one_le₀ hsqrt) hexp (Real.exp_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  simpa [Real.norm_eq_abs] using
    (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) (fun t _ ↦ hbound t) (mem_univ y) (mem_univ x))

private lemma cdf_gaussianReal_add_neg (x : ℝ) :
    cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) (-x) = 1 := by
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg x]; ring

private noncomputable def witSubEmpCdf (k : ℕ) (S : Finset (WitU k)) (ω : WitΩ k) (r : ℝ) : ℝ :=
  (#S : ℝ)⁻¹ * ∑ v ∈ S, if witEps k ω v ≤ r then 1 else 0

private lemma witSubEmpCdf_eq_empiricalCdfOfFintype {k : ℕ} {S : Finset (WitU k)}
    (hS : S.Nonempty) (ω : WitΩ k) (r : ℝ) :
    let _ : Nonempty S := hS.coe_sort
    witSubEmpCdf k S ω r = empiricalCdfOfFintype (fun v : S ↦ witEps k ω v.1) r := by
  intro _
  rw [witSubEmpCdf, empiricalCdfOfFintype_apply, Fintype.card_coe, ← Finset.sum_coe_sort S]
  exact congrArg _ (Finset.sum_congr rfl fun v _ ↦ by
    by_cases hv : witEps k ω v.1 ≤ r <;> simp [hv])

private lemma monotone_witSubEmpCdf (k : ℕ) (S : Finset (WitU k)) (ω : WitΩ k) :
    Monotone (witSubEmpCdf k S ω) := fun _ _ hr ↦
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ ↦ by
      split_ifs with h1 h2; exacts [le_rfl, absurd (h1.trans hr) h2, zero_le_one, le_rfl])
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma measureReal_witSubEmpCdf_sub_ge_le {k : ℕ} {S : Finset (WitU k)}
    (hS : S.Nonempty) (r : ℝ) {η : ℝ} (hη : 0 < η) :
    (witMu k).real {ω | η ≤ |witSubEmpCdf k S ω r - cdf (gaussianReal 0 1) r|} ≤
      (4 * (#S : ℝ) * η ^ 2)⁻¹ := by
  let _ : Nonempty S := hS.coe_sort
  have hcard_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hX_meas : ∀ v : S, Measurable (fun ω : WitΩ k ↦ witEps k ω v.1) :=
    fun v ↦ measurable_witEps k v.1
  have hmap : ∀ v : S, (witMu k).map (fun ω : WitΩ k ↦ witEps k ω v.1) = gaussianReal 0 1 :=
    fun v ↦ (hasLaw_witEps k v.1).map_eq
  have hindep : Pairwise fun u v : S ↦
      IndepFun (fun ω ↦ witEps k ω u.1) (fun ω ↦ witEps k ω v.1) (witMu k) :=
    fun u v huv ↦ (iIndepFun_witEps k).indepFun (Subtype.coe_ne_coe.mpr huv)
  have hsq_le := integral_sq_empiricalCdfOfFintype_sub_cdf_le hX_meas hmap hindep r
  rw [Fintype.card_coe] at hsq_le
  have hint_sq : Integrable
      (fun ω : WitΩ k ↦ (empiricalCdfOfFintype (fun v : S ↦ witEps k ω v.1) r -
        cdf (gaussianReal 0 1) r) ^ 2) (witMu k) :=
    ((memLp_empiricalCdfOfFintype hX_meas r).sub (memLp_const _)).integrable_sq
  have hsub : {ω : WitΩ k | η ≤ |witSubEmpCdf k S ω r - cdf (gaussianReal 0 1) r|} ⊆
      {ω : WitΩ k | η ^ 2 ≤ (empiricalCdfOfFintype (fun v : S ↦ witEps k ω v.1) r -
        cdf (gaussianReal 0 1) r) ^ 2} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, witSubEmpCdf_eq_empiricalCdfOfFintype hS ω r] at hω ⊢
    simpa [sq_abs] using pow_le_pow_left₀ hη.le hω 2
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    hint_sq (η ^ 2)
  exact (measureReal_mono hsub).trans (((le_div_iff₀' (sq_pos_of_pos hη)).mpr
    (hmark.trans hsq_le)).trans_eq (by field_simp [hcard_pos.ne', hη.ne']))

private lemma modelResidual_le_stdThreshold_wit (k : ℕ) (ω : WitΩ k) (u v : WitU k)
    (b : EuclideanSpace ℝ (Fin 1)) :
    (modelResidual (witY k ω) (witX k) witM witNu v b ≤
        stdThreshold (witX k) witM witNu u 0 b) ↔
      witEps k ω v ≤
        (if u.1 < 6 * (k + 1) then
          if v.1 < 6 * (k + 1) then 1 else 1 + 2 * (b 0 - 1)
        else
          if v.1 < 6 * (k + 1) then -1 - 2 * (b 0 - 1) else -1) := by
  simp only [modelResidual_apply, stdThreshold_apply, witY, witM, witNu, witBeta_apply,
    div_one, mul_one, one_mul]
  by_cases hu : u.1 < 6 * (k + 1) <;> by_cases hv : v.1 < 6 * (k + 1)
  · simp only [hu, hv, ↓reduceIte, witX_apply_of_lt hu, witX_apply_of_lt hv]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · simp only [hu, hv, ↓reduceIte, witX_apply_of_lt hu, witX_apply_of_ge (not_lt.mp hv)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · simp only [hu, hv, ↓reduceIte, witX_apply_of_ge (not_lt.mp hu), witX_apply_of_lt hv]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · simp only [hu, hv, ↓reduceIte, witX_apply_of_ge (not_lt.mp hu),
      witX_apply_of_ge (not_lt.mp hv)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma popPseudoCdf_wit_eq (k : ℕ) (ω : WitΩ k) (b : EuclideanSpace ℝ (Fin 1)) :
    popPseudoCdf (witY k ω) (witX k) witM witNu b 0 =
      4⁻¹ * witSubEmpCdf k (witS1 k) ω 1 +
      4⁻¹ * witSubEmpCdf k (witS2 k) ω (-1) +
      4⁻¹ * witSubEmpCdf k (witS2 k) ω (1 + 2 * (b 0 - 1)) +
      4⁻¹ * witSubEmpCdf k (witS1 k) ω (-1 - 2 * (b 0 - 1)) := by
  have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hinner1 : ∀ u ∈ witS1 k,
      (Fintype.card (WitU k) : ℝ)⁻¹ * ∑ v : WitU k,
          (if modelResidual (witY k ω) (witX k) witM witNu v b ≤
              stdThreshold (witX k) witM witNu u 0 b then (1 : ℝ) else 0) =
        2⁻¹ * witSubEmpCdf k (witS1 k) ω 1 +
          2⁻¹ * witSubEmpCdf k (witS2 k) ω (1 + 2 * (b 0 - 1)) := fun u hu ↦ by
    have hu' := mem_witS1.mp hu
    conv_lhs => rw [← union_witS1_witS2 k, Finset.sum_union (disjoint_witS1_witS2 k)]
    have hs1 : ∑ v ∈ witS1 k, (if modelResidual (witY k ω) (witX k) witM witNu v b ≤
          stdThreshold (witX k) witM witNu u 0 b then (1 : ℝ) else 0) =
        ∑ v ∈ witS1 k, if witEps k ω v ≤ 1 then 1 else 0 :=
      Finset.sum_congr rfl fun v hv ↦ by
        simp only [modelResidual_le_stdThreshold_wit k ω u v b, hu', mem_witS1.mp hv, ↓reduceIte]
    have hs2 : ∑ v ∈ witS2 k, (if modelResidual (witY k ω) (witX k) witM witNu v b ≤
          stdThreshold (witX k) witM witNu u 0 b then (1 : ℝ) else 0) =
        ∑ v ∈ witS2 k, if witEps k ω v ≤ 1 + 2 * (b 0 - 1) then 1 else 0 :=
      Finset.sum_congr rfl fun v hv ↦ by
        simp only [modelResidual_le_stdThreshold_wit k ω u v b, hu',
          not_lt.mpr (mem_witS2.mp hv), ↓reduceIte]
    rw [hs1, hs2, witSubEmpCdf, witSubEmpCdf, card_witS1, card_witS2]
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp [hk_ne]; ring
  have hinner2 : ∀ u ∈ witS2 k,
      (Fintype.card (WitU k) : ℝ)⁻¹ * ∑ v : WitU k,
          (if modelResidual (witY k ω) (witX k) witM witNu v b ≤
              stdThreshold (witX k) witM witNu u 0 b then (1 : ℝ) else 0) =
        2⁻¹ * witSubEmpCdf k (witS1 k) ω (-1 - 2 * (b 0 - 1)) +
          2⁻¹ * witSubEmpCdf k (witS2 k) ω (-1) := fun u hu ↦ by
    have hu' : ¬ u.1 < 6 * (k + 1) := not_lt.mpr (mem_witS2.mp hu)
    conv_lhs => rw [← union_witS1_witS2 k, Finset.sum_union (disjoint_witS1_witS2 k)]
    have hs1 : ∑ v ∈ witS1 k, (if modelResidual (witY k ω) (witX k) witM witNu v b ≤
          stdThreshold (witX k) witM witNu u 0 b then (1 : ℝ) else 0) =
        ∑ v ∈ witS1 k, if witEps k ω v ≤ -1 - 2 * (b 0 - 1) then 1 else 0 :=
      Finset.sum_congr rfl fun v hv ↦ by
        simp only [modelResidual_le_stdThreshold_wit k ω u v b, hu', mem_witS1.mp hv, ↓reduceIte]
    have hs2 : ∑ v ∈ witS2 k, (if modelResidual (witY k ω) (witX k) witM witNu v b ≤
          stdThreshold (witX k) witM witNu u 0 b then (1 : ℝ) else 0) =
        ∑ v ∈ witS2 k, if witEps k ω v ≤ -1 then 1 else 0 :=
      Finset.sum_congr rfl fun v hv ↦ by
        simp only [modelResidual_le_stdThreshold_wit k ω u v b, hu',
          not_lt.mpr (mem_witS2.mp hv), ↓reduceIte]
    rw [hs1, hs2, witSubEmpCdf, witSubEmpCdf, card_witS1, card_witS2]
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp [hk_ne]; ring
  have hsplit : (∑ u : WitU k, (Fintype.card (WitU k) : ℝ)⁻¹ * ∑ v : WitU k,
      (if modelResidual (witY k ω) (witX k) witM witNu v b ≤
          stdThreshold (witX k) witM witNu u 0 b then (1 : ℝ) else 0)) =
      (∑ u ∈ witS1 k, (Fintype.card (WitU k) : ℝ)⁻¹ * ∑ v : WitU k,
        (if modelResidual (witY k ω) (witX k) witM witNu v b ≤
            stdThreshold (witX k) witM witNu u 0 b then (1 : ℝ) else 0)) +
      (∑ u ∈ witS2 k, (Fintype.card (WitU k) : ℝ)⁻¹ * ∑ v : WitU k,
        (if modelResidual (witY k ω) (witX k) witM witNu v b ≤
            stdThreshold (witX k) witM witNu u 0 b then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_union (disjoint_witS1_witS2 k), union_witS1_witS2 k]
  rw [popPseudoCdf_eq_double_sum, hsplit, Finset.sum_congr rfl hinner1,
    Finset.sum_congr rfl hinner2, Finset.sum_const, Finset.sum_const, card_witS1, card_witS2,
    nsmul_eq_mul, nsmul_eq_mul]
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  field_simp [hk_ne]; ring

private lemma grid_bracket_Icc_three {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr : r ∈ Set.Icc (-3 : ℝ) 3) :
    ∃ m : Fin M, -3 + 6 * (m.castSucc.1 : ℝ) / (M : ℝ) ≤ r ∧
      r ≤ -3 + 6 * (m.succ.1 : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · refine ⟨⟨M - 1, by omega⟩, ?_, ?_⟩
    · simp only [Fin.val_castSucc, Nat.cast_sub hM, Nat.cast_one]
      have hle : 6 * ((M : ℝ) - 1) / (M : ℝ) ≤ 6 := (div_le_iff₀ hM_pos).mpr (by linarith)
      linarith
    · simp only [Fin.val_succ, Nat.sub_add_cancel hM, mul_div_cancel_right₀ _ hM_pos.ne']
      linarith
  · let s : ℝ := (r + 3) * (M : ℝ) / 6
    have hs0 : 0 ≤ s := div_nonneg (mul_nonneg (by linarith [hr.1]) hM_pos.le) (by norm_num)
    have hsM : s < M := by dsimp [s]; rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 6)]; nlinarith
    refine ⟨⟨⌊s⌋₊, (Nat.floor_lt hs0).mpr hsM⟩, ?_, ?_⟩
    · simp only [Fin.val_castSucc]
      have hle : (⌊s⌋₊ : ℝ) ≤ s := Nat.floor_le hs0
      dsimp [s] at hle; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)] at hle
      have hdiv : 6 * (⌊s⌋₊ : ℝ) / (M : ℝ) ≤ r + 3 := (div_le_iff₀ hM_pos).mpr (by linarith)
      linarith
    · simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have hlt' : s ≤ (⌊s⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one s).le
      dsimp [s] at hlt'; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)] at hlt'
      have hdiv : r + 3 ≤ 6 * ((⌊s⌋₊ : ℝ) + 1) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr (by linarith)
      linarith

private lemma abs_sub_cdf_le_of_grid {G : ℝ → ℝ} (hmono : Monotone G) {M : ℕ} (hM : 1 ≤ M)
    {η : ℝ} (hgrid : ∀ j : Fin (M + 1),
      |G (-3 + 6 * (j.1 : ℝ) / (M : ℝ)) -
        cdf (gaussianReal 0 1) (-3 + 6 * (j.1 : ℝ) / (M : ℝ))| < η)
    {r : ℝ} (hr : r ∈ Set.Icc (-3 : ℝ) 3) :
    |G r - cdf (gaussianReal 0 1) r| < η + 6 / (M : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h6M_nonneg : 0 ≤ 6 / (M : ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg M)
  obtain ⟨m, hm1, hm2⟩ := grid_bracket_Icc_three hM hr
  set a := -3 + 6 * (m.castSucc.1 : ℝ) / (M : ℝ)
  set b := -3 + 6 * (m.succ.1 : ℝ) / (M : ℝ)
  have hab : b - a = 6 / (M : ℝ) := by
    dsimp [a, b]; simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hM_ne]; ring
  have hPhi_mono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
  have hPhi_lip : cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a ≤ 6 / (M : ℝ) := by
    have h := abs_cdf_gaussianReal_sub_le b a
    rw [hab, abs_of_nonneg h6M_nonneg] at h
    exact (le_abs_self _).trans h
  obtain ⟨la, ua⟩ := abs_lt.mp (hgrid m.castSucc)
  obtain ⟨lb, ub⟩ := abs_lt.mp (hgrid m.succ)
  exact abs_lt.mpr ⟨by linarith [hmono hm1, hPhi_mono hm2], by linarith [hmono hm2, hPhi_mono hm1]⟩

private lemma hasSmoothPseudoCdfLimit_wit :
    HasSmoothPseudoCdfLimit witMu witY witX witM witNu
      (Metric.closedBall witBeta 1) witFLim 0 := by
  refine ⟨?_, Set.univ, Filter.univ_mem, uniformContinuous_const.uniformContinuousOn,
    contDiffOn_const⟩
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (12 / ε)
  let M : ℕ := M₀ + 1
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := by positivity
  have hstep : 6 / (M : ℝ) ≤ ε / 2 := by
    have hgt : 12 / ε < (M : ℝ) := hM₀.trans (by dsimp [M]; norm_num)
    rw [div_lt_iff₀ hε] at hgt; rw [div_le_iff₀ hM_pos]; linarith
  let g : Fin (M + 1) → ℝ := fun j ↦ -3 + 6 * (j.1 : ℝ) / (M : ℝ)
  have hη : 0 < ε / 2 := half_pos hε
  have hbound : ∀ k : ℕ,
      (witMu k).real {ω | ∃ b ∈ Metric.closedBall witBeta 1,
        ε ≤ |popPseudoCdf (witY k ω) (witX k) witM witNu b 0 - witFLim 0 b|} ≤
      ((M + 1 : ℕ) : ℝ) * (12 * ((k : ℝ) + 1) * (ε / 2) ^ 2)⁻¹ := fun k ↦ by
    have hS1_ne : (witS1 k).Nonempty := Finset.card_pos.mp (by rw [card_witS1]; positivity)
    have hS2_ne : (witS2 k).Nonempty := Finset.card_pos.mp (by rw [card_witS2]; positivity)
    let U₁ : Fin (M + 1) → Set (WitΩ k) :=
      fun j ↦ {ω | ε / 2 ≤ |witSubEmpCdf k (witS1 k) ω (g j) - cdf (gaussianReal 0 1) (g j)|}
    let U₂ : Fin (M + 1) → Set (WitΩ k) :=
      fun j ↦ {ω | ε / 2 ≤ |witSubEmpCdf k (witS2 k) ω (g j) - cdf (gaussianReal 0 1) (g j)|}
    have hsub : {ω : WitΩ k | ∃ b ∈ Metric.closedBall witBeta 1,
          ε ≤ |popPseudoCdf (witY k ω) (witX k) witM witNu b 0 - witFLim 0 b|} ⊆
        (⋃ j ∈ (Finset.univ : Finset (Fin (M + 1))), U₁ j) ∪
          (⋃ j ∈ (Finset.univ : Finset (Fin (M + 1))), U₂ j) := by
      intro ω ⟨b, hb, hε_le⟩
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, U₁, U₂,
        Set.mem_ofPred_eq, not_le] at hnot
      have hg1 : ∀ j : Fin (M + 1),
          |witSubEmpCdf k (witS1 k) ω (g j) - cdf (gaussianReal 0 1) (g j)| < ε / 2 :=
        fun j ↦ hnot.1 j (Finset.mem_univ j)
      have hg2 : ∀ j : Fin (M + 1),
          |witSubEmpCdf k (witS2 k) ω (g j) - cdf (gaussianReal 0 1) (g j)| < ε / 2 :=
        fun j ↦ hnot.2 j (Finset.mem_univ j)
      have hG1 : ∀ r ∈ Set.Icc (-3 : ℝ) 3,
          |witSubEmpCdf k (witS1 k) ω r - cdf (gaussianReal 0 1) r| < ε := fun r hr ↦
        (abs_sub_cdf_le_of_grid (monotone_witSubEmpCdf k (witS1 k) ω) hM1 hg1 hr).trans_le
          (by linarith)
      have hG2 : ∀ r ∈ Set.Icc (-3 : ℝ) 3,
          |witSubEmpCdf k (witS2 k) ω r - cdf (gaussianReal 0 1) r| < ε := fun r hr ↦
        (abs_sub_cdf_le_of_grid (monotone_witSubEmpCdf k (witS2 k) ω) hM1 hg2 hr).trans_le
          (by linarith)
      have hδ : |b 0 - 1| ≤ 1 := by
        have hd : ‖b - witBeta‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hb
        rwa [norm_fin1, PiLp.sub_apply, witBeta_apply] at hd
      obtain ⟨hd1, hd2⟩ := abs_le.mp hδ
      obtain ⟨l1, u1⟩ := abs_lt.mp (hG1 1 ⟨by norm_num, by norm_num⟩)
      obtain ⟨l2, u2⟩ := abs_lt.mp (hG2 (-1) ⟨by norm_num, by norm_num⟩)
      obtain ⟨l3, u3⟩ := abs_lt.mp (hG2 (1 + 2 * (b 0 - 1)) ⟨by linarith, by linarith⟩)
      obtain ⟨l4, u4⟩ := abs_lt.mp (hG1 (-1 - 2 * (b 0 - 1)) ⟨by linarith, by linarith⟩)
      have hc1 := cdf_gaussianReal_add_neg 1
      have hc2 := cdf_gaussianReal_add_neg (1 + 2 * (b 0 - 1))
      rw [show -(1 + 2 * (b 0 - 1)) = -1 - 2 * (b 0 - 1) by ring] at hc2
      rw [popPseudoCdf_wit_eq k ω b, witFLim] at hε_le
      exact (abs_lt.mpr ⟨by linarith, by linarith⟩).not_ge hε_le
    have h1_le (j : Fin (M + 1)) :
        (witMu k).real (U₁ j) ≤ (24 * ((k : ℝ) + 1) * (ε / 2) ^ 2)⁻¹ := by
      have hm := measureReal_witSubEmpCdf_sub_ge_le hS1_ne (g j) hη
      rw [card_witS1] at hm; exact hm.trans_eq (by push_cast; ring)
    have h2_le (j : Fin (M + 1)) :
        (witMu k).real (U₂ j) ≤ (24 * ((k : ℝ) + 1) * (ε / 2) ^ 2)⁻¹ := by
      have hm := measureReal_witSubEmpCdf_sub_ge_le hS2_ne (g j) hη
      rw [card_witS2] at hm; exact hm.trans_eq (by push_cast; ring)
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    calc (witMu k).real {ω | ∃ b ∈ Metric.closedBall witBeta 1,
            ε ≤ |popPseudoCdf (witY k ω) (witX k) witM witNu b 0 - witFLim 0 b|}
        ≤ (witMu k).real (⋃ j ∈ (Finset.univ : Finset (Fin (M + 1))), U₁ j) +
            (witMu k).real (⋃ j ∈ (Finset.univ : Finset (Fin (M + 1))), U₂ j) :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ (∑ j ∈ Finset.univ, (witMu k).real (U₁ j)) +
            (∑ j ∈ Finset.univ, (witMu k).real (U₂ j)) :=
          add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
      _ ≤ (∑ _j : Fin (M + 1), (24 * ((k : ℝ) + 1) * (ε / 2) ^ 2)⁻¹) +
            (∑ _j : Fin (M + 1), (24 * ((k : ℝ) + 1) * (ε / 2) ^ 2)⁻¹) :=
          add_le_add (Finset.sum_le_sum fun j _ ↦ h1_le j) (Finset.sum_le_sum fun j _ ↦ h2_le j)
      _ = ((M + 1 : ℕ) : ℝ) * (12 * ((k : ℝ) + 1) * (ε / 2) ^ 2)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hk_ne, hη.ne']; ring
  have hlim : Tendsto (fun k : ℕ ↦ ((M + 1 : ℕ) : ℝ) * (12 * ((k : ℝ) + 1) * (ε / 2) ^ 2)⁻¹)
      atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.div_atTop
      (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num : (0 : ℝ) < 12)).atTop_mul_const (sq_pos_of_pos hη))
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hbound hlim

private noncomputable def indStepDiff (r₁ r₂ x : ℝ) : ℝ :=
  (if x ≤ r₁ then 1 else 0) - if x ≤ r₂ then 1 else 0

private lemma measurable_indStepDiff (r₁ r₂ : ℝ) : Measurable (indStepDiff r₁ r₂) := by
  have heq : indStepDiff r₁ r₂ = fun x ↦
      (Set.Iic r₁).indicator (fun _ ↦ (1 : ℝ)) x -
        (Set.Iic r₂).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x; by_cases h1 : x ≤ r₁ <;> by_cases h2 : x ≤ r₂ <;> simp [indStepDiff, h1, h2]
  rw [heq]
  exact (measurable_const.indicator measurableSet_Iic).sub
    (measurable_const.indicator measurableSet_Iic)

private lemma abs_indStepDiff_le_one (r₁ r₂ x : ℝ) : |indStepDiff r₁ r₂ x| ≤ 1 := by
  dsimp [indStepDiff]; split_ifs <;> norm_num

private lemma sq_indStepDiff_eq_abs (r₁ r₂ x : ℝ) :
    (indStepDiff r₁ r₂ x) ^ 2 = |indStepDiff r₁ r₂ x| := by
  dsimp [indStepDiff]; split_ifs <;> norm_num

private lemma memLp_indStepDiff_witEps (k : ℕ) (v : WitU k) (r₁ r₂ : ℝ) :
    MemLp (fun ω ↦ indStepDiff r₁ r₂ (witEps k ω v)) 2 (witMu k) :=
  MemLp.of_bound ((measurable_indStepDiff r₁ r₂).comp (measurable_witEps k v)).aestronglyMeasurable
    1 (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using abs_indStepDiff_le_one r₁ r₂ _)

private lemma integral_indStepDiff_witEps (k : ℕ) (v : WitU k) (r₁ r₂ : ℝ) :
    ∫ ω, indStepDiff r₁ r₂ (witEps k ω v) ∂(witMu k) =
      cdf (gaussianReal 0 1) r₁ - cdf (gaussianReal 0 1) r₂ := by
  have hind (r : ℝ) : Integrable (fun ω : WitΩ k ↦ if witEps k ω v ≤ r then (1 : ℝ) else 0)
      (witMu k) ∧ ∫ ω, (if witEps k ω v ≤ r then (1 : ℝ) else 0) ∂(witMu k) =
        cdf (gaussianReal 0 1) r := by
    have heq : (fun ω : WitΩ k ↦ if witEps k ω v ≤ r then (1 : ℝ) else 0) =
        fun ω ↦ (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) (witEps k ω v) := by
      ext ω; by_cases h : witEps k ω v ≤ r <;> simp [h]
    rw [heq]
    refine ⟨Integrable.of_mem_Icc 0 1
      ((measurable_const.indicator measurableSet_Iic).comp (measurable_witEps k v)).aemeasurable
      (ae_of_all _ fun ω ↦ by by_cases h : witEps k ω v ≤ r <;> simp [h]), ?_⟩
    rw [← integral_map (hasLaw_witEps k v).aemeasurable
      (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable,
      (hasLaw_witEps k v).map_eq, integral_indicator_const _ measurableSet_Iic,
      smul_eq_mul, mul_one, cdf_eq_real]
  simp_rw [indStepDiff]; rw [integral_sub (hind r₁).1 (hind r₂).1, (hind r₁).2, (hind r₂).2]

private lemma integral_abs_indStepDiff_witEps_le (k : ℕ) (v : WitU k) (r₁ r₂ : ℝ) :
    ∫ ω, |indStepDiff r₁ r₂ (witEps k ω v)| ∂(witMu k) ≤ |r₁ - r₂| := by
  rcases le_total r₁ r₂ with hle | hge
  · have hpt : ∀ x, |indStepDiff r₁ r₂ x| = indStepDiff r₂ r₁ x := fun x ↦ by
      dsimp [indStepDiff]
      by_cases h1 : x ≤ r₁ <;> by_cases h2 : x ≤ r₂ <;> simp [h1, h2]; linarith
    simp_rw [hpt, integral_indStepDiff_witEps k v r₂ r₁]
    exact (le_abs_self _).trans ((abs_cdf_gaussianReal_sub_le r₂ r₁).trans_eq (abs_sub_comm _ _))
  · have hpt : ∀ x, |indStepDiff r₁ r₂ x| = indStepDiff r₁ r₂ x := fun x ↦ by
      dsimp [indStepDiff]
      by_cases h1 : x ≤ r₁ <;> by_cases h2 : x ≤ r₂ <;> simp [h1, h2]; linarith
    simp_rw [hpt, integral_indStepDiff_witEps k v r₁ r₂]
    exact (le_abs_self _).trans (abs_cdf_gaussianReal_sub_le r₁ r₂)

private lemma memLp_witSubEmpCdf_sub (k : ℕ) (S : Finset (WitU k)) (r₁ r₂ : ℝ) :
    MemLp (fun ω ↦ witSubEmpCdf k S ω r₁ - witSubEmpCdf k S ω r₂) 2 (witMu k) := by
  have hrew : (fun ω : WitΩ k ↦ witSubEmpCdf k S ω r₁ - witSubEmpCdf k S ω r₂) =
      (#S : ℝ)⁻¹ • ∑ v ∈ S, fun ω ↦ indStepDiff r₁ r₂ (witEps k ω v) := by
    ext ω; simp only [witSubEmpCdf, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sub,
      ← Finset.sum_sub_distrib, indStepDiff]
  rw [hrew]; exact (memLp_finsetSum' S fun v _ ↦ memLp_indStepDiff_witEps k v r₁ r₂).const_smul _

private lemma integral_sq_witSubEmpCdf_sub_mean_le {k : ℕ} {S : Finset (WitU k)} (hS : S.Nonempty)
    (r₁ r₂ : ℝ) :
    ∫ ω, (witSubEmpCdf k S ω r₁ - witSubEmpCdf k S ω r₂ -
      (cdf (gaussianReal 0 1) r₁ - cdf (gaussianReal 0 1) r₂)) ^ 2 ∂(witMu k) ≤
      |r₁ - r₂| / (#S : ℝ) := by
  have hcard_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  let Z : WitU k → WitΩ k → ℝ := fun v ω ↦ indStepDiff r₁ r₂ (witEps k ω v)
  have hmean : ∫ ω, (witSubEmpCdf k S ω r₁ - witSubEmpCdf k S ω r₂) ∂(witMu k) =
      cdf (gaussianReal 0 1) r₁ - cdf (gaussianReal 0 1) r₂ := by
    have hrew : (fun ω : WitΩ k ↦ witSubEmpCdf k S ω r₁ - witSubEmpCdf k S ω r₂) =
        fun ω ↦ (#S : ℝ)⁻¹ * ∑ v ∈ S, Z v ω := by
      ext ω; simp only [witSubEmpCdf, ← mul_sub, ← Finset.sum_sub_distrib, Z, indStepDiff]
    rw [hrew, integral_const_mul,
      integral_finsetSum S fun v _ ↦ (memLp_indStepDiff_witEps k v r₁ r₂).integrable one_le_two]
    have hsum : (∑ v ∈ S, ∫ ω, Z v ω ∂(witMu k)) =
        (#S : ℝ) * (cdf (gaussianReal 0 1) r₁ - cdf (gaussianReal 0 1) r₂) := by
      rw [Finset.sum_congr rfl fun v _ ↦ integral_indStepDiff_witEps k v r₁ r₂,
        Finset.sum_const, nsmul_eq_mul]
    rw [hsum, inv_mul_cancel_left₀ hcard_pos.ne']
  rw [← hmean, ← variance_eq_integral (memLp_witSubEmpCdf_sub k S r₁ r₂).aemeasurable]
  have hrew : (fun ω : WitΩ k ↦ witSubEmpCdf k S ω r₁ - witSubEmpCdf k S ω r₂) =
      (#S : ℝ)⁻¹ • ∑ v ∈ S, Z v := by
    ext ω; simp only [witSubEmpCdf, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← mul_sub,
      ← Finset.sum_sub_distrib, Z, indStepDiff]
  have hindep : Pairwise fun u v : WitU k ↦ IndepFun (Z u) (Z v) (witMu k) := fun u v huv ↦
    ((iIndepFun_witEps k).indepFun huv).comp (measurable_indStepDiff r₁ r₂)
      (measurable_indStepDiff r₁ r₂)
  have hvar_single : ∀ v ∈ S, Var[Z v; witMu k] ≤ |r₁ - r₂| := fun v _ ↦ by
    rw [variance_eq_sub (memLp_indStepDiff_witEps k v r₁ r₂)]
    have hsq : (∫ ω, (Z v ^ 2) ω ∂(witMu k)) =
        ∫ ω, |indStepDiff r₁ r₂ (witEps k ω v)| ∂(witMu k) :=
      integral_congr_ae (ae_of_all _ fun ω ↦ sq_indStepDiff_eq_abs r₁ r₂ _)
    linarith [hsq, sq_nonneg (∫ ω, Z v ω ∂(witMu k)),
      integral_abs_indStepDiff_witEps_le k v r₁ r₂]
  rw [hrew, variance_smul, IndepFun.variance_sum (fun v _ ↦ memLp_indStepDiff_witEps k v r₁ r₂)
    (fun u _ v _ huv ↦ hindep huv)]
  calc ((#S : ℝ)⁻¹) ^ 2 * ∑ v ∈ S, Var[Z v; witMu k]
      ≤ ((#S : ℝ)⁻¹) ^ 2 * ∑ _v ∈ S, |r₁ - r₂| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hvar_single) (sq_nonneg _)
    _ = |r₁ - r₂| / (#S : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']

private lemma hasLocalPseudoCdfVariation_wit :
    HasLocalPseudoCdfVariation witMu witY witX witM witNu witNB witBeta witFLim 0 := by
  rw [hasLocalPseudoCdfVariation_iff]
  intro α hα C_s _ s _
  let b : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ witBeta + ((witNB k : ℝ) ^ (-α)) • s
  let δ : ℕ → ℝ := fun k ↦ (witNB k : ℝ) ^ (-α) * s 0
  have hb0 (k : ℕ) : (b k) 0 - 1 = δ k := by simp [b, δ, witBeta_apply]
  refine ⟨?_, 2 * |s 0|, by positivity, Eventually.of_forall fun k ↦ ?_⟩
  · intro ε hε
    let Z : (k : ℕ) → WitΩ k → ℝ := fun k ω ↦ (witNB k : ℝ) ^ α *
      |popPseudoCdf (witY k ω) (witX k) witM witNu (b k) 0 -
        popPseudoCdf (witY k ω) (witX k) witM witNu witBeta 0 -
        witFLim 0 (b k) + witFLim 0 witBeta|
    have hZ_sq (k : ℕ) : Integrable (fun ω ↦ (Z k ω) ^ 2) (witMu k) ∧
        ∫ ω, (Z k ω) ^ 2 ∂(witMu k) ≤ |s 0| * (witNB k : ℝ) ^ (α - 1) := by
      have hS1_ne : (witS1 k).Nonempty := Finset.card_pos.mp (by rw [card_witS1]; positivity)
      have hS2_ne : (witS2 k).Nonempty := Finset.card_pos.mp (by rw [card_witS2]; positivity)
      let H₂ : WitΩ k → ℝ :=
        fun ω ↦ witSubEmpCdf k (witS2 k) ω (1 + 2 * δ k) - witSubEmpCdf k (witS2 k) ω 1
      let H₁ : WitΩ k → ℝ :=
        fun ω ↦ witSubEmpCdf k (witS1 k) ω (-1 - 2 * δ k) - witSubEmpCdf k (witS1 k) ω (-1)
      let m₂ : ℝ := cdf (gaussianReal 0 1) (1 + 2 * δ k) - cdf (gaussianReal 0 1) 1
      let m₁ : ℝ := cdf (gaussianReal 0 1) (-1 - 2 * δ k) - cdf (gaussianReal 0 1) (-1)
      have hm12 : m₂ + m₁ = 0 := by
        dsimp only [m₂, m₁]
        have hc1 := cdf_gaussianReal_add_neg 1
        have hc2 := cdf_gaussianReal_add_neg (1 + 2 * δ k)
        rw [show -(1 + 2 * δ k) = -1 - 2 * δ k by ring] at hc2
        linarith
      have hlp₂ : MemLp (fun ω ↦ H₂ ω - m₂) 2 (witMu k) :=
        (memLp_witSubEmpCdf_sub k (witS2 k) _ _).sub (memLp_const m₂)
      have hlp₁ : MemLp (fun ω ↦ H₁ ω - m₁) 2 (witMu k) :=
        (memLp_witSubEmpCdf_sub k (witS1 k) _ _).sub (memLp_const m₁)
      have hlpΔ : MemLp (fun ω ↦ (witNB k : ℝ) ^ α * (4⁻¹ * (H₂ ω - m₂) + 4⁻¹ * (H₁ ω - m₁)))
          2 (witMu k) :=
        ((hlp₂.const_mul 4⁻¹).add (hlp₁.const_mul 4⁻¹)).const_mul ((witNB k : ℝ) ^ α)
      have hfun_sq : (fun ω ↦ (Z k ω) ^ 2) =
          fun ω ↦ ((witNB k : ℝ) ^ α * (4⁻¹ * (H₂ ω - m₂) + 4⁻¹ * (H₁ ω - m₁))) ^ 2 := by
        ext ω; dsimp only [Z]
        have hΔ : popPseudoCdf (witY k ω) (witX k) witM witNu (b k) 0 -
            popPseudoCdf (witY k ω) (witX k) witM witNu witBeta 0 -
            witFLim 0 (b k) + witFLim 0 witBeta = 4⁻¹ * (H₂ ω - m₂) + 4⁻¹ * (H₁ ω - m₁) := by
          rw [popPseudoCdf_wit_eq k ω (b k), popPseudoCdf_wit_eq k ω witBeta, hb0 k,
            witBeta_apply, witFLim, witFLim]
          dsimp only [H₂, H₁]; linarith [hm12]
        rw [hΔ, mul_pow, sq_abs, mul_pow]
      refine ⟨hfun_sq ▸ hlpΔ.integrable_sq, ?_⟩
      have hv₂ : ∫ ω, (H₂ ω - m₂) ^ 2 ∂(witMu k) ≤ 2 * |δ k| / (6 * ((k : ℝ) + 1)) :=
        (integral_sq_witSubEmpCdf_sub_mean_le hS2_ne (1 + 2 * δ k) 1).trans_eq (by
          rw [card_witS2, show (1 + 2 * δ k) - 1 = 2 * δ k by ring, abs_mul,
            abs_of_nonneg zero_le_two]; push_cast; rfl)
      have hv₁ : ∫ ω, (H₁ ω - m₁) ^ 2 ∂(witMu k) ≤ 2 * |δ k| / (6 * ((k : ℝ) + 1)) :=
        (integral_sq_witSubEmpCdf_sub_mean_le hS1_ne (-1 - 2 * δ k) (-1)).trans_eq (by
          rw [card_witS1, show (-1 - 2 * δ k) - (-1) = -(2 * δ k) by ring, abs_neg, abs_mul,
            abs_of_nonneg zero_le_two]; push_cast; rfl)
      have hnB_pos : (0 : ℝ) < witNB k := Nat.cast_pos.mpr (by dsimp [witNB]; omega)
      have h6_ge : (witNB k : ℝ) ≤ 6 * ((k : ℝ) + 1) := by
        simp only [witNB, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]; linarith
      have hdiv_le : 2 * |δ k| / (6 * ((k : ℝ) + 1)) ≤ 2 * (|δ k| / (witNB k : ℝ)) := by
        rw [← mul_div_assoc]
        by_cases hδ0 : |δ k| = 0
        · simp [hδ0]
        · exact div_le_div_of_nonneg_left (by positivity) hnB_pos h6_ge
      have hdiv_nonneg : 0 ≤ |δ k| / (witNB k : ℝ) := div_nonneg (abs_nonneg _) hnB_pos.le
      have hrpow : ((witNB k : ℝ) ^ α) ^ 2 * (|δ k| / (witNB k : ℝ)) =
          |s 0| * (witNB k : ℝ) ^ (α - 1) := by
        have hδ_abs : |δ k| = (witNB k : ℝ) ^ (-α) * |s 0| := by
          dsimp only [δ]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hnB_pos (-α))]
        have hexp : ((witNB k : ℝ) ^ (α * (2 : ℕ))) *
            ((witNB k : ℝ) ^ (-α) * |s 0| / (witNB k : ℝ)) =
            |s 0| * ((witNB k : ℝ) ^ (α * 2) * (witNB k : ℝ) ^ (-α) *
              (witNB k : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one, Nat.cast_ofNat]; ring
        rw [hδ_abs, ← Real.rpow_natCast ((witNB k : ℝ) ^ α) 2, ← Real.rpow_mul hnB_pos.le,
          hexp, ← Real.rpow_add hnB_pos, ← Real.rpow_add hnB_pos,
          show α * 2 + -α + (-1 : ℝ) = α - 1 by ring]
      rw [hfun_sq]
      calc ∫ ω, ((witNB k : ℝ) ^ α * (4⁻¹ * (H₂ ω - m₂) + 4⁻¹ * (H₁ ω - m₁))) ^ 2 ∂(witMu k)
          ≤ ∫ ω, ((witNB k : ℝ) ^ α) ^ 2 *
              (8⁻¹ * (H₂ ω - m₂) ^ 2 + 8⁻¹ * (H₁ ω - m₁) ^ 2) ∂(witMu k) :=
            integral_mono hlpΔ.integrable_sq
              (((hlp₂.integrable_sq.const_mul 8⁻¹).add
                (hlp₁.integrable_sq.const_mul 8⁻¹)).const_mul _)
              fun ω ↦ by
                rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                nlinarith [sq_nonneg ((H₂ ω - m₂) - (H₁ ω - m₁))]
        _ = ((witNB k : ℝ) ^ α) ^ 2 *
              (8⁻¹ * (∫ ω, (H₂ ω - m₂) ^ 2 ∂(witMu k)) +
                8⁻¹ * (∫ ω, (H₁ ω - m₁) ^ 2 ∂(witMu k))) := by
            rw [integral_const_mul, integral_add (hlp₂.integrable_sq.const_mul _)
              (hlp₁.integrable_sq.const_mul _), integral_const_mul, integral_const_mul]
        _ ≤ ((witNB k : ℝ) ^ α) ^ 2 * (|δ k| / (witNB k : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = |s 0| * (witNB k : ℝ) ^ (α - 1) := hrpow
    have hprob (k : ℕ) : (witMu k).real {ω | ε ≤ dist (Z k ω) 0} ≤
        (ε ^ 2)⁻¹ * (|s 0| * (witNB k : ℝ) ^ (α - 1)) := by
      have hnB_pos : (0 : ℝ) < witNB k := Nat.cast_pos.mpr (by dsimp [witNB]; omega)
      have hsub : {ω : WitΩ k | ε ≤ dist (Z k ω) 0} ⊆ {ω : WitΩ k | ε ^ 2 ≤ (Z k ω) ^ 2} :=
        fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, Z,
            abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hnB_pos.le _) (abs_nonneg _))] at hω ⊢
          exact pow_le_pow_left₀ hε.le hω 2
      have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hZ_sq k).1 (ε ^ 2)
      exact (measureReal_mono hsub).trans ((le_inv_mul_iff₀ (sq_pos_of_pos hε)).mpr
        (by simpa [mul_comm] using hmark.trans (hZ_sq k).2))
    have hrpow_lim : Tendsto (fun k : ℕ ↦ (witNB k : ℝ) ^ (α - 1)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith [hα.2] : 0 < -(α - 1))).comp
        hasSamplingFractionLimits_wit.tendsto_nB |>.congr fun k ↦ by simp
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hprob
      (by simpa using (hrpow_lim.const_mul |s 0|).const_mul (ε ^ 2)⁻¹)
  · have hnB_pos : (0 : ℝ) < witNB k := Nat.cast_pos.mpr (by dsimp [witNB]; omega)
    have hN_ne : (Fintype.card (WitU k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let F : WitU k → WitU k → WitΩ k → ℝ := fun u v ω ↦
      |(if modelResidual (witY k ω) (witX k) witM witNu v (b k) ≤
          stdThreshold (witX k) witM witNu u 0 (b k) then (1 : ℝ) else 0) -
        (if modelResidual (witY k ω) (witX k) witM witNu v witBeta ≤
          stdThreshold (witX k) witM witNu u 0 witBeta then 1 else 0)|
    have hF_term (u v : WitU k) : Integrable (F u v) (witMu k) ∧
        ∫ ω, F u v ω ∂(witMu k) ≤ 2 * |s 0| * (witNB k : ℝ) ^ (-α) := by
      have hδ_abs : 2 * |δ k| = 2 * |s 0| * (witNB k : ℝ) ^ (-α) := by
        dsimp only [δ]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hnB_pos (-α))]; ring
      by_cases hu : u.1 < 6 * (k + 1) <;> by_cases hv : v.1 < 6 * (k + 1)
      · have heq : F u v = fun _ ↦ 0 := funext fun ω ↦ by
          dsimp only [F]
          simp only [modelResidual_le_stdThreshold_wit k ω u v (b k),
            modelResidual_le_stdThreshold_wit k ω u v witBeta, hu, hv, ↓reduceIte, sub_self,
            abs_zero]
        rw [heq]; exact ⟨integrable_zero _ _ _, by rw [integral_zero]; positivity⟩
      · have heq : F u v = fun ω ↦ |indStepDiff (1 + 2 * δ k) 1 (witEps k ω v)| := funext fun ω ↦ by
          dsimp only [F, indStepDiff]
          simp only [modelResidual_le_stdThreshold_wit k ω u v (b k),
            modelResidual_le_stdThreshold_wit k ω u v witBeta, hu, hv, ↓reduceIte, hb0 k,
            witBeta_apply, sub_self, mul_zero, add_zero]
        rw [heq]; refine ⟨((memLp_indStepDiff_witEps k v _ _).integrable one_le_two).abs, ?_⟩
        exact (integral_abs_indStepDiff_witEps_le k v (1 + 2 * δ k) 1).trans_eq
          (by rw [show (1 + 2 * δ k) - 1 = 2 * δ k by ring, abs_mul,
            abs_of_nonneg zero_le_two, hδ_abs])
      · have heq : F u v = fun ω ↦ |indStepDiff (-1 - 2 * δ k) (-1) (witEps k ω v)| :=
          funext fun ω ↦ by
            dsimp only [F, indStepDiff]
            simp only [modelResidual_le_stdThreshold_wit k ω u v (b k),
              modelResidual_le_stdThreshold_wit k ω u v witBeta, hu, hv, ↓reduceIte, hb0 k,
              witBeta_apply, sub_self, mul_zero, sub_zero]
        rw [heq]; refine ⟨((memLp_indStepDiff_witEps k v _ _).integrable one_le_two).abs, ?_⟩
        exact (integral_abs_indStepDiff_witEps_le k v (-1 - 2 * δ k) (-1)).trans_eq
          (by rw [show (-1 - 2 * δ k) - (-1) = -(2 * δ k) by ring, abs_neg, abs_mul,
            abs_of_nonneg zero_le_two, hδ_abs])
      · have heq : F u v = fun _ ↦ 0 := funext fun ω ↦ by
          dsimp only [F]
          simp only [modelResidual_le_stdThreshold_wit k ω u v (b k),
            modelResidual_le_stdThreshold_wit k ω u v witBeta, hu, hv, ↓reduceIte, sub_self,
            abs_zero]
        rw [heq]; exact ⟨integrable_zero _ _ _, by rw [integral_zero]; positivity⟩
    change ∫ ω, ((Fintype.card (WitU k) : ℝ)⁻¹ * ∑ u : WitU k,
      (Fintype.card (WitU k) : ℝ)⁻¹ * ∑ v : WitU k, F u v ω) ∂(witMu k) ≤
      2 * |s 0| * (witNB k : ℝ) ^ (-α)
    rw [integral_const_mul, integral_finsetSum Finset.univ fun u _ ↦
      (integrable_finsetSum Finset.univ fun v _ ↦ (hF_term u v).1).const_mul _]
    have hinner_le (u : WitU k) :
        ∫ ω, (Fintype.card (WitU k) : ℝ)⁻¹ * ∑ v : WitU k, F u v ω ∂(witMu k) ≤
          2 * |s 0| * (witNB k : ℝ) ^ (-α) := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun v _ ↦ (hF_term u v).1]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ (hF_term u v).2)
        (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN_ne])
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hinner_le u)
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN_ne])

/-! ### 6. Strict Selection Bias of the Naive Empirical CDF Estimator -/

private lemma bias_naiveCdfEst_wit_ne_zero (k : ℕ) :
    ∫ ω, (naiveCdfEst (witB k ω) (witY k ω) 0 - popCdf (witY k ω) 0) ∂(witMu k) ≠ 0 := by
  have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [bias_naiveCdfEst_eq (witX k) witM witNu witBeta 0 (by dsimp [witNB]; omega) (card_witB k)
    (measurableSet_witB k) (measurable_witY k) (indepFun_witB_witEps k) (hasLaw_witEps k)
    (fun _ ↦ zero_lt_one) (fun _ _ ↦ rfl),
    ← union_witS1_witS2 k, Finset.sum_union (disjoint_witS1_witS2 k)]
  have hs1 : ∀ u ∈ witS1 k,
      (((Fintype.card (WitU k) : ℝ) / (witNB k : ℝ)) * inclusionProb (witMu k) (witB k) u - 1) *
        cdf (gaussianReal 0 1) (stdThreshold (witX k) witM witNu u 0 witBeta) =
        (-1 / 2) * cdf (gaussianReal 0 1) 1 := fun u hu ↦ by
    have hu' := mem_witS1.mp hu
    rw [inclusionProb_witB_of_lt hu', stdThreshold_apply, witM, witNu, witBeta_apply,
      witX_apply_of_lt hu']
    simp only [Fintype.card_fin, witNB, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp [hk_ne]; ring_nf
  have hs2 : ∀ u ∈ witS2 k,
      (((Fintype.card (WitU k) : ℝ) / (witNB k : ℝ)) * inclusionProb (witMu k) (witB k) u - 1) *
        cdf (gaussianReal 0 1) (stdThreshold (witX k) witM witNu u 0 witBeta) =
        (1 / 2) * cdf (gaussianReal 0 1) (-1) := fun u hu ↦ by
    have hu' := mem_witS2.mp hu
    rw [inclusionProb_witB_of_ge hu', stdThreshold_apply, witM, witNu, witBeta_apply,
      witX_apply_of_ge hu']
    simp only [Fintype.card_fin, witNB, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp [hk_ne]; ring_nf
  rw [Finset.sum_congr rfl hs1, Finset.sum_congr rfl hs2, Finset.sum_const, Finset.sum_const,
    card_witS1, card_witS2, nsmul_eq_mul, nsmul_eq_mul]
  have hval : (Fintype.card (WitU k) : ℝ)⁻¹ *
      (((6 * (k + 1) : ℕ) : ℝ) * ((-1 / 2) * cdf (gaussianReal 0 1) 1) +
        ((6 * (k + 1) : ℕ) : ℝ) * ((1 / 2) * cdf (gaussianReal 0 1) (-1))) =
      4⁻¹ * (cdf (gaussianReal 0 1) (-1) - cdf (gaussianReal 0 1) 1) := by
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    field_simp [hk_ne]; ring
  rw [hval]
  have hlt : cdf (gaussianReal 0 1) (-1) < cdf (gaussianReal 0 1) 1 :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  linarith

/-! ### 7. Joint Intended-Domain Witness Theorem -/

/-- Joint non-degenerate intended-domain witness for survey data integration: there exists a single
covariate-dependent linear Gaussian superpopulation and two-sample survey design sequence (`p = 1`,
`q = 1`, `r = 1`, nonzero true parameter `β = β_star`, genuinely varying covariates `X k`, simple
random sampling without replacement for `A k`, unequal-probability covariate-stratified selection
for `B k`, and an exact sample estimating-equation root `β_hat k`) simultaneously satisfying all
finite-sample and asymptotic regularity assumptions and all main finite-sample and asymptotic
conclusions while `naiveCdfEst` is strictly biased at every `k`. -/
theorem exists_intendedDomain_surveyIntegration_witness :
    ∃ (U Ω : ℕ → Type) (_ : ∀ k, Fintype (U k)) (_ : ∀ k, Nonempty (U k))
      (_ : ∀ k, MeasurableSpace (Ω k)) (p q r : ℕ)
      (μ : (k : ℕ) → Measure (Ω k)) (_ : ∀ k, IsProbabilityMeasure (μ k))
      (μ_ε μ_ε_star : Measure ℝ) (_ : IsProbabilityMeasure μ_ε)
      (_ : IsProbabilityMeasure μ_ε_star)
      (A B : (k : ℕ) → Ω k → Finset (U k))
      (Y ε : (k : ℕ) → Ω k → U k → ℝ)
      (X : (k : ℕ) → U k → EuclideanSpace ℝ (Fin p))
      (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
      (ν : EuclideanSpace ℝ (Fin p) → ℝ)
      (W : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r))
      (nA nB : ℕ → ℕ) (β β_star : EuclideanSpace ℝ (Fin q))
      (β_hat : (k : ℕ) → Ω k → EuclideanSpace ℝ (Fin q))
      (C_β : Set (EuclideanSpace ℝ (Fin q)))
      (F_lim : ℝ → EuclideanSpace ℝ (Fin q) → ℝ) (t : ℝ),
      p = 1 ∧ q = 1 ∧ r = 1 ∧ t = 0 ∧
      β ≠ 0 ∧ β_star = β ∧ μ_ε_star = μ_ε ∧
      (∀ k, ∃ u₁ u₂ : U k, X k u₁ ≠ X k u₂) ∧
      (∀ k u, 0 < ν (X k u)) ∧
      (∀ k ω u, Y k ω u = m (X k u) β + ν (X k u) * ε k ω u) ∧
      (∀ k u, HasLaw (fun ω ↦ ε k ω u) μ_ε (μ k)) ∧
      (∀ k, iIndepFun (fun u ω ↦ ε k ω u) (μ k)) ∧
      (∀ k, IndepFun (fun ω ↦ (A k ω, B k ω)) (ε k) (μ k)) ∧
      (∀ k u, MeasurableSet {ω | u ∈ A k ω}) ∧
      (∀ k u, MeasurableSet {ω | u ∈ B k ω}) ∧
      (∀ k u, Measurable (fun ω ↦ Y k ω u)) ∧
      (∀ k, Measurable (β_hat k)) ∧
      (∀ x, Measurable (m x)) ∧
      (∀ k ω, sampleEstimatingFun (B k ω) (Y k ω) (X k) m W (β_hat k ω) = 0) ∧
      (∀ k, ∫ ω, popEstimatingFun (Y k ω) (X k) m W β ∂(μ k) = 0) ∧
      HasSamplingFractionLimits U nA nB ∧
      HasInclusionProbBounds μ A nA ∧
      HasHTVarianceBound μ A nA ∧
      HasPositiveSelectionSeq μ B ∧
      HasRootConsistentParam μ nB β_hat β_star C_β ∧
      HasAsymptoticIIDPseudoResiduals μ A B Y X m ν nB β_star μ_ε_star ∧
      (∀ k, HasCondIIDPseudoResiduals (μ k) (A k) (B k) (Y k) (X k) m ν β_star μ_ε_star) ∧
      HasSmoothPseudoCdfLimit μ Y X m ν C_β F_lim t ∧
      HasLocalPseudoCdfVariation μ Y X m ν nB β_star F_lim t ∧
      HasLocalRegressionModulus X m ν β_star ∧
      (∃ M₁ M₂ : ℝ, ∀ k (h i : U k), 0 < jointInclusionProb (μ k) (A k) h i ∧
        M₁ ≤ (jointInclusionProb (μ k) (A k) h i - inclusionProb (μ k) (A k) h *
          inclusionProb (μ k) (A k) i) / jointInclusionProb (μ k) (A k) h i ∧
        (jointInclusionProb (μ k) (A k) h i - inclusionProb (μ k) (A k) h *
          inclusionProb (μ k) (A k) i) / jointInclusionProb (μ k) (A k) h i ≤ M₂) ∧
      (∀ k, ∫ ω, (residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω -
        popCdf (Y k ω) t) ∂(μ k) = 0) ∧
      (∀ k, Var[fun ω ↦ residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω; μ k] =
        residualCdfVarComp1 (μ k) (A k) (X k) m ν (cdf μ_ε) β t +
          residualCdfVarComp2 (μ k) (A k) (X k) m ν (nB k) (cdf μ_ε) β t) ∧
      (∀ k, ∫ ω, varEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω ∂(μ k) =
        Var[fun ω ↦ residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω; μ k]) ∧
      TendstoInProb μ (fun k ω ↦
        residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω -
          residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω -
          F_lim t (β_hat k ω) + F_lim t β_star) 0 ∧
      Tendsto (fun k ↦
        (∫ ω, residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω ∂(μ k)) -
          ∫ ω, residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω ∂(μ k))
        atTop (nhds 0) ∧
      Tendsto (fun k ↦
        Var[residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t; μ k] -
          Var[residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t; μ k])
        atTop (nhds 0) ∧
      TendstoInProb μ (fun k ω ↦
        varEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω -
          varEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω) 0 ∧
      (∀ k, ∫ ω, (naiveCdfEst (B k ω) (Y k ω) t - popCdf (Y k ω) t) ∂(μ k) ≠ 0) := by
  have hπA_pos : ∀ k (u : WitU k), 0 < inclusionProb (witMu k) (witA k) u := fun k u ↦ by
    rw [inclusionProb_witA_eq k u]; norm_num
  obtain ⟨M₁, M₂, hM_wit⟩ := jointInclusionProb_witA_bounds
  have hπ2A_pos : ∀ k (h i : WitU k), 0 < jointInclusionProb (witMu k) (witA k) h i :=
    fun k h i ↦ (hM_wit k h i).1
  refine ⟨WitU, WitΩ, inferInstance, inferInstance, inferInstance, 1, 1, 1,
    witMu, inferInstance, gaussianReal 0 1, gaussianReal 0 1, inferInstance, inferInstance,
    witA, witB, witY, witEps, witX, witM, witNu, witW, witNA, witNB, witBeta, witBeta,
    witBetaHat, Metric.closedBall witBeta 1, witFLim, 0,
    rfl, rfl, rfl, rfl, witBeta_ne_zero, rfl, rfl, exists_witX_ne,
    fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ rfl, hasLaw_witEps, iIndepFun_witEps,
    indepFun_witAB_witEps, measurableSet_witA, measurableSet_witB, measurable_witY,
    measurable_witBetaHat, measurable_witM, sampleEstimatingFun_witBetaHat,
    integral_popEstimatingFun_wit, hasSamplingFractionLimits_wit, hasInclusionProbBounds_wit,
    hasHTVarianceBound_wit, hasPositiveSelectionSeq_wit, hasRootConsistentParam_wit,
    hasAsymptoticIIDPseudoResiduals_wit, hasCondIIDPseudoResiduals_wit,
    hasSmoothPseudoCdfLimit_wit, hasLocalPseudoCdfVariation_wit, hasLocalRegressionModulus_wit,
    ⟨M₁, M₂, hM_wit⟩,
    fun k ↦ bias_residualCdfEstAt_eq_zero (witX k) witM witNu witBeta witBeta 0
      (by dsimp [witNB]; omega) (card_witB k) (hπA_pos k) (measurableSet_witA k)
      (measurableSet_witB k) (measurable_witY k) (hasCondIIDPseudoResiduals_wit k)
      (fun _ _ ↦ rfl) (fun _ ↦ zero_lt_one) (hasLaw_witEps k) rfl rfl,
    fun k ↦ variance_residualCdfEstAt_eq_of_true_param (witX k) witM witNu witBeta witBeta 0
      (by dsimp [witNB]; omega) (card_witB k) (hπA_pos k) (measurableSet_witA k)
      (measurableSet_witB k) (measurable_witY k) (hasCondIIDPseudoResiduals_wit k) rfl rfl,
    fun k ↦ integral_varEstAt_eq_variance_residualCdfEstAt (witX k) witM witNu witBeta 0
      (by dsimp [witNB]; omega) (card_witB k) (hπ2A_pos k) (measurableSet_witA k)
      (measurableSet_witB k) (measurable_witY k) (hasCondIIDPseudoResiduals_wit k),
    tendstoInProb_residualCdfEst_quadDiff witMu witA witB witY witX witM witNu witNA witNB
      witBetaHat witBeta (Metric.closedBall witBeta 1) (gaussianReal 0 1) witFLim 0
      measurableSet_witA measurableSet_witB hasSamplingFractionLimits_wit
      hasInclusionProbBounds_wit hasRootConsistentParam_wit hasAsymptoticIIDPseudoResiduals_wit
      hasSmoothPseudoCdfLimit_wit hasLocalRegressionModulus_wit,
    tendsto_integral_residualCdfEst_sub witMu witA witB witY witX witM witNu witNA witNB
      witBetaHat witBeta (Metric.closedBall witBeta 1) (gaussianReal 0 1) 0
      measurableSet_witA measurableSet_witB measurable_witY measurable_witBetaHat measurable_witM
      hasSamplingFractionLimits_wit hasInclusionProbBounds_wit hasRootConsistentParam_wit
      hasAsymptoticIIDPseudoResiduals_wit hasLocalRegressionModulus_wit,
    tendsto_variance_residualCdfEst_sub witMu witA witB witY witX witM witNu witNA witNB
      witBetaHat witBeta (Metric.closedBall witBeta 1) (gaussianReal 0 1) 0
      measurableSet_witA measurableSet_witB measurable_witY measurable_witBetaHat measurable_witM
      hasSamplingFractionLimits_wit hasInclusionProbBounds_wit hasRootConsistentParam_wit
      hasAsymptoticIIDPseudoResiduals_wit hasLocalRegressionModulus_wit,
    tendstoInProb_varEst_sub witMu witA witB witY witX witM witNu witNA witNB
      witBetaHat witBeta (Metric.closedBall witBeta 1) (gaussianReal 0 1) 0
      measurableSet_witA measurableSet_witB hasSamplingFractionLimits_wit
      hasInclusionProbBounds_wit hasRootConsistentParam_wit hasAsymptoticIIDPseudoResiduals_wit
      hasLocalRegressionModulus_wit ⟨M₁, M₂, fun k _ h _ i _ ↦ (hM_wit k h i).2⟩,
    bias_naiveCdfEst_wit_ne_zero⟩

end IntendedDomainWitness

end Papers.arxiv_2409_14284

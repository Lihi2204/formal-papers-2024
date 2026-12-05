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

import PaperLib.Statistics.Nonparametric.EmpiricalCdf
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Uniform
import Papers.arxiv_2409_14284.FiniteSampleMoments
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Smooth Asymptotic Counterexample Without Local Regression Modulus

This module constructs an explicit sequence of finite populations, survey-integration sampling
designs, and smooth (`C^∞`) location-scale superpopulation models under standard Lean axioms
showing that `HasLocalRegressionModulus` cannot be omitted from the asymptotic equivalence results
of Section 3.2 and Appendix A of Flood and Mostafa, *Survey Data Integration for Distribution
Function Estimation* (`arXiv:2409.14284`).

## Main declarations

* `Papers.arxiv_2409_14284.exists_counterexample_lemma1_and_theorem2_without_modulus`:
  existence of a smooth (`ContDiff ℝ (⊤ : ℕ∞)`) homoscedastic Gaussian superpopulation sequence
  with simple random sampling for `A` and stratified block sampling for `B` satisfying all
  standing measurability and superpopulation hypotheses, all seven literal regularity conditions
  (`HasSamplingFractionLimits`, `HasInclusionProbBounds`, `HasHTVarianceBound`,
  `HasPositiveSelectionSeq`, `HasRootConsistentParam`, `HasAsymptoticIIDPseudoResiduals`,
  `HasSmoothPseudoCdfLimit`, `HasLocalPseudoCdfVariation`), and the second-order inclusion ratio
  bounds, for which both convergence in probability of `residualCdfEst - residualCdfEstAt` and
  convergence of expectations `𝔼[residualCdfEst] - 𝔼[residualCdfEstAt]` to zero fail.

## Source correspondence

Source file: `manuscript.tex`.

* `\label{lemma_1}`, `\label{theorem_2}`, `\label{a6}`:
  `exists_counterexample_lemma1_and_theorem2_without_modulus`.

## Formalization Notes

In `manuscript.tex` (`arXiv:2409.14284`, Section 3.2 and
Appendix A), Lemma 1 and Theorem 2 rely on Assumption 7
evaluated only along deterministic local perturbations `\beta^* + n_B^{-\alpha} s`
without an equicontinuity modulus on `(m(X_u; \beta) - m(X_u; \beta^*)) / \nu(X_u)`. When a
subpopulation carries growing covariates `L_k \gg n_B^{1/2}` and `m(x; b)` is a smooth bump around
`x b = 2`, every deterministic ray `n_B^{-\alpha} s` (`1/4 < \alpha \le 1/2`) eventually leaves the
bump support while a root-`n_B` consistent estimator `\hat{\beta}_k \approx 2 / L_k` remains inside
the unit plateau, producing a constant positive asymptotic bias in `residualCdfEst`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_14284

/-! ### 1. Smooth Bump Regression Function and Unit Basis Helper -/

private noncomputable def ceUnit : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private lemma norm_ceUnit : ‖ceUnit‖ = 1 := by simp [ceUnit]

private lemma smul_ceUnit_apply_zero (c : ℝ) : (c • ceUnit) 0 = c := by simp [ceUnit]

private lemma norm_smul_ceUnit (c : ℝ) : ‖c • ceUnit‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, norm_ceUnit, mul_one]

private noncomputable def ceBump : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def ceReg (x b : EuclideanSpace ℝ (Fin 1)) : ℝ := 2 * ceBump (x 0 * b 0)

private def ceScale : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1

private lemma contDiff_ceReg :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ ceReg z.1 z.2) := by
  let coord : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap
  exact contDiff_const.mul (ceBump.contDiff.comp
    ((coord.contDiff.comp contDiff_fst).mul (coord.contDiff.comp contDiff_snd)))

private lemma contDiff_ceScale : ContDiff ℝ (⊤ : ℕ∞) ceScale := contDiff_const

private lemma ceBump_zero : ceBump 0 = 0 :=
  ceBump.zero_of_le_dist (by rw [Real.dist_eq]; norm_num [ceBump])

private lemma ceReg_zero_left (b : EuclideanSpace ℝ (Fin 1)) : ceReg 0 b = 0 := by
  simp [ceReg, ceBump_zero]

private lemma ceReg_zero_right (x : EuclideanSpace ℝ (Fin 1)) : ceReg x 0 = 0 := by
  simp [ceReg, ceBump_zero]

private lemma ceReg_nonneg (x b : EuclideanSpace ℝ (Fin 1)) : 0 ≤ ceReg x b :=
  mul_nonneg zero_le_two ceBump.nonneg

private lemma ceReg_le_two (x b : EuclideanSpace ℝ (Fin 1)) : ceReg x b ≤ 2 := by
  have h : ceBump (x 0 * b 0) ≤ 1 := ContDiffBump.le_one ceBump
  unfold ceReg; linarith

private lemma ceBump_eq_one_of_abs_sub_le {z : ℝ} (hz : |z - 2| ≤ 1 / 2) : ceBump z = 1 :=
  ceBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, ceBump] using hz)

private lemma ceBump_eq_zero_of_one_le_abs_sub {z : ℝ} (hz : 1 ≤ |z - 2|) : ceBump z = 0 :=
  ceBump.zero_of_le_dist (by simpa [Real.dist_eq, ceBump] using hz)

/-! ### 2. Finite Populations, Strata, Block Partitions, and Covariates -/

private abbrev cePop (k : ℕ) : Type := Fin (12 * (k + 1))
private def ceNA (k : ℕ) : ℕ := 4 * (k + 1)
private def ceNB (k : ℕ) : ℕ := 4 * (k + 1)

private def embS₁ (k : ℕ) : Fin (6 * (k + 1)) ↪ cePop k :=
  ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private def embS₂ (k : ℕ) : Fin (6 * (k + 1)) ↪ cePop k :=
  ⟨fun j ↦ ⟨6 * (k + 1) + j.1, by omega⟩,
    fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

@[simp] private lemma embS₁_val (k : ℕ) (j : Fin (6 * (k + 1))) : (embS₁ k j).1 = j.1 := rfl
@[simp] private lemma embS₂_val (k : ℕ) (j : Fin (6 * (k + 1))) :
    (embS₂ k j).1 = 6 * (k + 1) + j.1 := rfl

private def stratum₁ (k : ℕ) : Finset (cePop k) := Finset.univ.map (embS₁ k)
private def stratum₂ (k : ℕ) : Finset (cePop k) := Finset.univ.map (embS₂ k)

private lemma mem_stratum₁_iff (k : ℕ) (u : cePop k) : u ∈ stratum₁ k ↔ u.1 < 6 * (k + 1) := by
  simp only [stratum₁, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hu ↦ ⟨⟨u.1, hu⟩, Fin.ext rfl⟩⟩

private lemma mem_stratum₂_iff (k : ℕ) (u : cePop k) : u ∈ stratum₂ k ↔ 6 * (k + 1) ≤ u.1 := by
  simp only [stratum₂, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ ↦ by rw [← hj, embS₂_val]; omega,
    fun hu ↦ ⟨⟨u.1 - 6 * (k + 1), by omega⟩, Fin.ext (Nat.add_sub_of_le hu)⟩⟩

private lemma disjoint_stratum₁_stratum₂ (k : ℕ) : Disjoint (stratum₁ k) (stratum₂ k) :=
  Finset.disjoint_left.mpr fun u h1 h2 ↦ by
    have := (mem_stratum₁_iff k u).mp h1; have := (mem_stratum₂_iff k u).mp h2; omega

private lemma stratum₁_union_stratum₂ (k : ℕ) : stratum₁ k ∪ stratum₂ k = Finset.univ :=
  Finset.ext fun u ↦ iff_of_true
    ((Finset.mem_union.mpr ((lt_or_ge u.1 (6 * (k + 1))).imp (mem_stratum₁_iff k u).mpr
      (mem_stratum₂_iff k u).mpr))) (Finset.mem_univ u)

private lemma card_stratum₁ (k : ℕ) : #(stratum₁ k) = 6 * (k + 1) := by simp [stratum₁]
private lemma card_stratum₂ (k : ℕ) : #(stratum₂ k) = 6 * (k + 1) := by simp [stratum₂]

private def embBlock₁ (k : ℕ) (i₁ : Fin 6) : Fin (k + 1) ↪ cePop k :=
  ⟨fun j ↦ ⟨i₁.1 * (k + 1) + j.1, by have := i₁.2; have := j.2; nlinarith⟩,
    fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private def embBlock₂ (k : ℕ) (i₂ : Fin 2) : Fin (3 * (k + 1)) ↪ cePop k :=
  ⟨fun j ↦ ⟨6 * (k + 1) + i₂.1 * (3 * (k + 1)) + j.1, by have := i₂.2; have := j.2; nlinarith⟩,
    fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

@[simp] private lemma embBlock₁_val (k : ℕ) (i₁ : Fin 6) (j : Fin (k + 1)) :
    (embBlock₁ k i₁ j).1 = i₁.1 * (k + 1) + j.1 := rfl
@[simp] private lemma embBlock₂_val (k : ℕ) (i₂ : Fin 2) (j : Fin (3 * (k + 1))) :
    (embBlock₂ k i₂ j).1 = 6 * (k + 1) + i₂.1 * (3 * (k + 1)) + j.1 := rfl

private def block₁ (k : ℕ) (i₁ : Fin 6) : Finset (cePop k) := Finset.univ.map (embBlock₁ k i₁)
private def block₂ (k : ℕ) (i₂ : Fin 2) : Finset (cePop k) := Finset.univ.map (embBlock₂ k i₂)

private lemma block₁_subset_stratum₁ (k : ℕ) (i₁ : Fin 6) : block₁ k i₁ ⊆ stratum₁ k := by
  intro u hu; rw [mem_stratum₁_iff]
  simp only [block₁, Finset.mem_map, Finset.mem_univ, true_and] at hu
  rcases hu with ⟨j, rfl⟩; rw [embBlock₁_val]; have := i₁.2; have := j.2; nlinarith

private lemma block₂_subset_stratum₂ (k : ℕ) (i₂ : Fin 2) : block₂ k i₂ ⊆ stratum₂ k := by
  intro u hu; rw [mem_stratum₂_iff]
  simp only [block₂, Finset.mem_map, Finset.mem_univ, true_and] at hu
  rcases hu with ⟨j, rfl⟩; rw [embBlock₂_val]; omega

private lemma disjoint_block₁_block₂ (k : ℕ) (i₁ : Fin 6) (i₂ : Fin 2) :
    Disjoint (block₁ k i₁) (block₂ k i₂) :=
  (disjoint_stratum₁_stratum₂ k).mono (block₁_subset_stratum₁ k i₁) (block₂_subset_stratum₂ k i₂)

private lemma card_block₁ (k : ℕ) (i₁ : Fin 6) : #(block₁ k i₁) = k + 1 := by simp [block₁]
private lemma card_block₂ (k : ℕ) (i₂ : Fin 2) : #(block₂ k i₂) = 3 * (k + 1) := by simp [block₂]

private lemma exists_mem_block₁_or_block₂ (k : ℕ) (u : cePop k) :
    (∃ i₁ : Fin 6, u ∈ block₁ k i₁) ∨ (∃ i₂ : Fin 2, u ∈ block₂ k i₂) := by
  by_cases hu : u.1 < 6 * (k + 1)
  · left
    have hdiv : u.1 / (k + 1) < 6 := Nat.div_lt_of_lt_mul (by linarith)
    have hmod : u.1 % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
    refine ⟨⟨u.1 / (k + 1), hdiv⟩, Finset.mem_map.mpr ⟨⟨u.1 % (k + 1), hmod⟩, Finset.mem_univ _,
      Fin.ext ?_⟩⟩
    rw [embBlock₁_val]; dsimp; have hdm := Nat.div_add_mod u.1 (k + 1); nlinarith
  · right
    let r := u.1 - 6 * (k + 1)
    have hr : r < 2 * (3 * (k + 1)) := by have := u.2; omega
    have hdiv : r / (3 * (k + 1)) < 2 := Nat.div_lt_of_lt_mul (by linarith)
    have hmod : r % (3 * (k + 1)) < 3 * (k + 1) := Nat.mod_lt _ (by omega)
    refine ⟨⟨r / (3 * (k + 1)), hdiv⟩,
      Finset.mem_map.mpr ⟨⟨r % (3 * (k + 1)), hmod⟩, Finset.mem_univ _, Fin.ext ?_⟩⟩
    rw [embBlock₂_val]; dsimp
    rw [Nat.add_assoc, Nat.mul_comm (r / (3 * (k + 1))) (3 * (k + 1)), Nat.div_add_mod]
    exact Nat.add_sub_of_le (not_lt.mp hu)

private noncomputable def ceL (k : ℕ) : ℝ := ((k : ℝ) + 2) * Real.sqrt (ceNB k : ℝ)
private lemma ceL_pos (k : ℕ) : 0 < ceL k :=
  mul_pos (by positivity) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by dsimp [ceNB]; omega)))

private noncomputable def ceX (k : ℕ) (u : cePop k) : EuclideanSpace ℝ (Fin 1) :=
  if u.1 < 6 * (k + 1) then 0 else ceL k • ceUnit
private lemma ceX_of_lt {k : ℕ} {u : cePop k} (hu : u.1 < 6 * (k + 1)) : ceX k u = 0 :=
  ite_eq_left hu
private lemma ceX_of_ge {k : ℕ} {u : cePop k} (hu : 6 * (k + 1) ≤ u.1) :
    ceX k u = ceL k • ceUnit := ite_eq_right (not_lt.mpr hu)

/-! ### 3. Probability Space, Designs, Inclusion Ratios, and Conditional i.i.d. Residuals -/

private abbrev ceOmega (k : ℕ) : Type := (Finset (cePop k) × (Fin 6 × Fin 2)) × (cePop k → ℝ)
private noncomputable def ceMuA (k : ℕ) : Measure (Finset (cePop k)) :=
  uniformSubsetMeasure (cePop k) (ceNA k)
private instance instIsProbCeMuA (k : ℕ) : IsProbabilityMeasure (ceMuA k) :=
  isProbabilityMeasure_uniformSubsetMeasure (by simp only [ceNA, Fintype.card_fin]; omega)

private noncomputable def ceMuB : Measure (Fin 6 × Fin 2) := Measure.uniformOfFinset Finset.univ
private instance instIsProbCeMuB : IsProbabilityMeasure ceMuB := ⟨by
  rw [ceMuB, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, filter_true, card_univ, Fintype.card_prod, Fintype.card_fin]
  exact ENNReal.div_self (by norm_num) (by norm_num)⟩

private noncomputable def ceMuEps (k : ℕ) : Measure (cePop k → ℝ) :=
  Measure.pi fun _ : cePop k ↦ gaussianReal 0 1
private instance instIsProbCeMuEps (k : ℕ) : IsProbabilityMeasure (ceMuEps k) := by
  unfold ceMuEps; infer_instance

private noncomputable def ceMu (k : ℕ) : Measure (ceOmega k) :=
  ((ceMuA k).prod ceMuB).prod (ceMuEps k)
private instance instIsProbCeMu (k : ℕ) : IsProbabilityMeasure (ceMu k) := by
  unfold ceMu; infer_instance

private def ceA (k : ℕ) (ω : ceOmega k) : Finset (cePop k) := ω.1.1
private def ceB (k : ℕ) (ω : ceOmega k) : Finset (cePop k) := block₁ k ω.1.2.1 ∪ block₂ k ω.1.2.2
private def ceEps (k : ℕ) (ω : ceOmega k) : cePop k → ℝ := ω.2

private lemma card_ceB (k : ℕ) (ω : ceOmega k) : #(ceB k ω) = ceNB k := by
  rw [ceB, Finset.card_union_of_disjoint (disjoint_block₁_block₂ k ω.1.2.1 ω.1.2.2),
    card_block₁, card_block₂, ceNB]; ring

private lemma measurableSet_mem_ceA (k : ℕ) (u : cePop k) :
    MeasurableSet {ω : ceOmega k | u ∈ ceA k ω} :=
  (measurable_fst.comp measurable_fst) (measurableSet_mem_finset u)

private lemma measurableSet_mem_ceB (k : ℕ) (u : cePop k) :
    MeasurableSet {ω : ceOmega k | u ∈ ceB k ω} :=
  (measurable_snd.comp measurable_fst) (MeasurableSet.of_discrete :
    MeasurableSet {idx : Fin 6 × Fin 2 | u ∈ block₁ k idx.1 ∪ block₂ k idx.2})

private lemma measurable_ceEps_apply (k : ℕ) (u : cePop k) :
    Measurable (fun ω : ceOmega k ↦ ceEps k ω u) := (measurable_pi_apply u).comp measurable_snd

private lemma hasLaw_ceEps (k : ℕ) (u : cePop k) :
    HasLaw (fun ω ↦ ceEps k ω u) (gaussianReal 0 1) (ceMu k) :=
  ((MeasureTheory.measurePreserving_eval (fun _ : cePop k ↦ gaussianReal 0 1) u).comp
    MeasureTheory.measurePreserving_snd).hasLaw

private lemma iIndepFun_ceEps (k : ℕ) : iIndepFun (fun u ω ↦ ceEps k ω u) (ceMu k) :=
  (ProbabilityTheory.iIndepFun_iff_hasLaw_pi_pi (hasLaw_ceEps k)).mpr
    MeasureTheory.measurePreserving_snd.hasLaw

private lemma indepFun_ceAB_ceEps (k : ℕ) :
    IndepFun (fun ω ↦ (ceA k ω, ceB k ω)) (ceEps k) (ceMu k) := by
  refine ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t _ ht ↦ ?_
  let g : Finset (cePop k) × (Fin 6 × Fin 2) → Finset (cePop k) × Finset (cePop k) :=
    fun ab ↦ (ab.1, block₁ k ab.2.1 ∪ block₂ k ab.2.2)
  have hpre₁ : (fun ω : ceOmega k ↦ (ceA k ω, ceB k ω)) ⁻¹' s = (g ⁻¹' s) ×ˢ Set.univ := by
    ext ω; simp [g, ceA, ceB]
  have hpre₂ : (ceEps k) ⁻¹' t = Set.univ ×ˢ t := by ext ω; simp [ceEps]
  rw [ceMu, hpre₁, hpre₂, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    mul_one, one_mul]

private lemma map_ceA_eq (k : ℕ) : (ceMu k).map (ceA k) = uniformSubsetMeasure (cePop k) (ceNA k) :=
  (MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_fst).map_eq

private lemma inclusionProb_ceA_eq (k : ℕ) (u : cePop k) :
    inclusionProb (ceMu k) (ceA k) u = 1 / 3 := by
  have hmA : Measurable (ceA k) := measurable_fst.comp measurable_fst
  rw [inclusionProb_def,
    show {ω : ceOmega k | u ∈ ceA k ω} = (ceA k) ⁻¹' {S : Finset (cePop k) | u ∈ S} from rfl,
    ← map_measureReal_apply hmA (measurableSet_mem_finset u), map_ceA_eq k]
  change inclusionProb (uniformSubsetMeasure (cePop k) (ceNA k)) id u = 1 / 3
  rw [inclusionProb_uniformSubsetMeasure (by dsimp [ceNA]; omega)
    (by simp only [ceNA, Fintype.card_fin]; omega) u]
  simp only [ceNA, Fintype.card_fin]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hk]; ring

private lemma jointInclusionProb_ceA_ne (k : ℕ) {h i : cePop k} (hne : h ≠ i) :
    jointInclusionProb (ceMu k) (ceA k) h i =
      ((4 * (k + 1) - 1 : ℕ) : ℝ) / (3 * ((12 * (k + 1) - 1 : ℕ) : ℝ)) := by
  classical
  let N := 12 * (k + 1); let q := 4 * (k + 1)
  have hq2 : 2 ≤ q := by dsimp [q]; omega
  have hqN : q ≤ N := by dsimp [q, N]; omega
  have hmA : Measurable (ceA k) := measurable_fst.comp measurable_fst
  have hmeas_ev : MeasurableSet {S : Finset (cePop k) | h ∈ S ∧ i ∈ S} :=
    (measurableSet_mem_finset h).inter (measurableSet_mem_finset i)
  have hmap : jointInclusionProb (ceMu k) (ceA k) h i =
      (uniformSubsetMeasure (cePop k) q).real {S : Finset (cePop k) | h ∈ S ∧ i ∈ S} := by
    rw [jointInclusionProb_apply,
      show {ω : ceOmega k | h ∈ ceA k ω ∧ i ∈ ceA k ω} =
        (ceA k) ⁻¹' {S : Finset (cePop k) | h ∈ S ∧ i ∈ S} from rfl,
      ← map_measureReal_apply hmA hmeas_ev, map_ceA_eq k]; rfl
  have hset : {S : Finset (cePop k) | h ∈ S ∧ i ∈ S} =
      ((Finset.univ.filter (fun S : Finset (cePop k) ↦ h ∈ S ∧ i ∈ S) :
        Finset (Finset (cePop k))) : Set (Finset (cePop k))) := by ext S; simp
  have hinter : ((Finset.univ : Finset (cePop k)).powersetCard q) ∩
      Finset.univ.filter (fun S : Finset (cePop k) ↦ h ∈ S ∧ i ∈ S) =
      ((Finset.univ : Finset (cePop k)).powersetCard q).filter ({h, i} ⊆ ·) := by
    ext S; simp [Finset.insert_subset_iff]
  have hcard_pair : #({h, i} : Finset (cePop k)) = 2 := Finset.card_pair hne
  have hcard_num : #(((Finset.univ : Finset (cePop k)).powersetCard q).filter ({h, i} ⊆ ·)) =
      Nat.choose (N - 2) (q - 2) := by
    rw [Finset.card_filter_powersetCard_subset {h, i} Finset.univ q (Finset.subset_univ _)
      (by rw [hcard_pair]; exact hq2), hcard_pair, Finset.card_univ, Fintype.card_fin]
  have hchoose_nat : N * (N - 1) * Nat.choose (N - 2) (q - 2) = q * (q - 1) * Nat.choose N q := by
    have h1 := Nat.add_one_mul_choose_eq (N - 2) (q - 2)
    have h1' : (N - 1) * Nat.choose (N - 2) (q - 2) = Nat.choose (N - 1) (q - 1) * (q - 1) := by
      rwa [show N - 2 + 1 = N - 1 by omega, show q - 2 + 1 = q - 1 by omega] at h1
    have h2 := Nat.add_one_mul_choose_eq (N - 1) (q - 1)
    rw [show N - 1 + 1 = N by omega, show q - 1 + 1 = q by omega] at h2
    calc N * (N - 1) * Nat.choose (N - 2) (q - 2)
        = N * (Nat.choose (N - 1) (q - 1) * (q - 1)) := by rw [mul_assoc, h1']
      _ = (N * Nat.choose (N - 1) (q - 1)) * (q - 1) := by ring
      _ = q * (q - 1) * Nat.choose N q := by rw [h2]; ring
  have hchooseR : (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (Nat.choose (N - 2) (q - 2) : ℝ) =
      (q : ℝ) * ((q - 1 : ℕ) : ℝ) * (Nat.choose N q : ℝ) := by exact_mod_cast hchoose_nat
  have hch_ne : (Nat.choose N q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hqN).ne'
  have hN1_ne : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNq : (N : ℝ) = 3 * (q : ℝ) := by dsimp [N, q]; push_cast; ring
  rw [hmap, uniformSubsetMeasure_def, Measure.real, hset, uniformOn_apply_finset,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, hinter, hcard_num,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  change (Nat.choose (N - 2) (q - 2) : ℝ) / (Nat.choose N q : ℝ) =
    ((q - 1 : ℕ) : ℝ) / (3 * ((N - 1 : ℕ) : ℝ))
  rw [div_eq_div_iff hch_ne (mul_ne_zero (by norm_num) hN1_ne)]
  apply mul_left_cancel₀ hq_ne
  linear_combination (norm := ring) hchooseR +
    ((Nat.choose (N - 2) (q - 2) : ℝ) * ((N - 1 : ℕ) : ℝ)) * hNq.symm

private lemma hasSamplingFractionLimits_ce : HasSamplingFractionLimits cePop ceNA ceNB := by
  refine ⟨?_, 1 / 3, by constructor <;> norm_num, 1 / 3, by constructor <;> norm_num,
    2 / 3, by constructor <;> norm_num, ?_, ?_, ?_⟩
  · exact (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop
      (by norm_num : (0 : ℝ) < 12)).congr fun k ↦ by simp only [Fintype.card_fin]; push_cast; ring
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [ceNA, Fintype.card_fin]; push_cast; field_simp [hk]; ring
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [ceNB, Fintype.card_fin]; push_cast; field_simp [hk]; ring
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [ceNA, ceNB, Fintype.card_fin]; push_cast; field_simp [hk]; ring

private lemma hasInclusionProbBounds_ce : HasInclusionProbBounds ceMu ceA ceNA :=
  hasInclusionProbBounds_of_map_eq_uniformSubsetMeasure ceMu ceA ceNA measurableSet_mem_ceA
    map_ceA_eq (fun k ↦ by dsimp [ceNA]; omega)
    (fun k ↦ by simp only [ceNA, Fintype.card_fin]; omega)

private lemma hasHTVarianceBound_ce : HasHTVarianceBound ceMu ceA ceNA :=
  hasHTVarianceBound_of_map_eq_uniformSubsetMeasure ceMu ceA ceNA measurableSet_mem_ceA map_ceA_eq
    (fun k ↦ by simp only [Fintype.card_fin]; omega) (fun k ↦ by dsimp [ceNA]; omega)
    (fun k ↦ by simp only [ceNA, Fintype.card_fin]; omega)

private lemma hasPositiveSelectionSeq_ce : HasPositiveSelectionSeq ceMu ceB := by
  intro k u
  rcases exists_mem_block₁_or_block₂ k u with ⟨i₁, hi₁⟩ | ⟨i₂, hi₂⟩
  · have hsub : (Set.univ ×ˢ ({(i₁, (0 : Fin 2))} : Set (Fin 6 × Fin 2))) ×ˢ Set.univ ⊆
        {ω : ceOmega k | u ∈ ceB k ω} := fun ω ⟨⟨_, hidx⟩, _⟩ ↦ by
      rw [Set.mem_singleton_iff] at hidx; simpa [ceB, hidx] using Or.inl hi₁
    have hpos : (0 : ℝ≥0∞) <
        (ceMu k) ((Set.univ ×ˢ ({(i₁, (0 : Fin 2))} : Set (Fin 6 × Fin 2))) ×ˢ Set.univ) := by
      rw [ceMu, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one,
        ceMuB, Measure.uniformOfFinset_apply_singleton]; simp
    exact ENNReal.toReal_pos ((hpos.trans_le (measure_mono hsub)).ne') (measure_ne_top _ _)
  · have hsub : (Set.univ ×ˢ ({((0 : Fin 6), i₂)} : Set (Fin 6 × Fin 2))) ×ˢ Set.univ ⊆
        {ω : ceOmega k | u ∈ ceB k ω} := fun ω ⟨⟨_, hidx⟩, _⟩ ↦ by
      rw [Set.mem_singleton_iff] at hidx; simpa [ceB, hidx] using Or.inr hi₂
    have hpos : (0 : ℝ≥0∞) <
        (ceMu k) ((Set.univ ×ˢ ({((0 : Fin 6), i₂)} : Set (Fin 6 × Fin 2))) ×ˢ Set.univ) := by
      rw [ceMu, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one,
        ceMuB, Measure.uniformOfFinset_apply_singleton]; simp
    exact ENNReal.toReal_pos ((hpos.trans_le (measure_mono hsub)).ne') (measure_ne_top _ _)

private lemma jointInclusionRatio_bounds_ce :
    ∃ M₁ M₂ : ℝ, ∀ k (h i : cePop k),
      0 < jointInclusionProb (ceMu k) (ceA k) h i ∧
      M₁ ≤ (jointInclusionProb (ceMu k) (ceA k) h i -
          inclusionProb (ceMu k) (ceA k) h * inclusionProb (ceMu k) (ceA k) i) /
        jointInclusionProb (ceMu k) (ceA k) h i ∧
      (jointInclusionProb (ceMu k) (ceA k) h i -
          inclusionProb (ceMu k) (ceA k) h * inclusionProb (ceMu k) (ceA k) i) /
        jointInclusionProb (ceMu k) (ceA k) h i ≤ M₂ := by
  refine ⟨-1, 1, fun k h i ↦ ?_⟩
  by_cases hhi : h = i
  · subst hhi; rw [jointInclusionProb_self, inclusionProb_ceA_eq]; norm_num
  · rw [jointInclusionProb_ceA_ne k hhi, inclusionProb_ceA_eq, inclusionProb_ceA_eq]
    have hnum_eq : ((4 * (k + 1) - 1 : ℕ) : ℝ) = 4 * (k : ℝ) + 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hden_eq : ((12 * (k + 1) - 1 : ℕ) : ℝ) = 12 * (k : ℝ) + 11 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hnum_eq, hden_eq]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpos1 : 0 < 4 * (k : ℝ) + 3 := by linarith
    have hpos2 : 0 < 3 * (12 * (k : ℝ) + 11) := by linarith
    have hrat : ((4 * (k : ℝ) + 3) / (3 * (12 * (k : ℝ) + 11)) - 1 / 3 * (1 / 3)) /
        ((4 * (k : ℝ) + 3) / (3 * (12 * (k : ℝ) + 11))) = -2 / (3 * (4 * (k : ℝ) + 3)) := by
      field_simp [hpos1.ne', (by linarith : 12 * (k : ℝ) + 11 ≠ 0)]; ring
    rw [hrat]
    exact ⟨div_pos hpos1 hpos2, (le_div_iff₀ (by positivity)).mpr (by linarith),
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private lemma hasCondIID_ce (k : ℕ) :
    HasCondIIDPseudoResiduals (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale 0
      (gaussianReal 0 1) :=
  hasCondIIDPseudoResiduals_of_indepFun (ceX k) ceReg ceScale 0 (indepFun_ceAB_ceEps k)
    (iIndepFun_ceEps k) (hasLaw_ceEps k) (fun _ ↦ zero_lt_one)
    (fun _ _ ↦ by simp [ceReg_zero_right, ceScale])

private lemma hasAsymptoticIIDPseudoResiduals_ce :
    HasAsymptoticIIDPseudoResiduals ceMu ceA ceB ceEps ceX ceReg ceScale ceNB 0
      (gaussianReal 0 1) :=
  ⟨card_ceB, gaussianReal_absolutelyContinuous 0 one_ne_zero, fun k ↦ hasCondIID_ce k⟩

/-! ### 4. Smooth Root-`n_B` Consistent Estimator Reaching the Bump Plateau -/

private noncomputable def ceBetaHat (k : ℕ) (ω : ceOmega k) : EuclideanSpace ℝ (Fin 1) :=
  ((2 + 4⁻¹ * Real.sin (ceEps k ω ⟨0, by positivity⟩)) / ceL k) • ceUnit
private noncomputable def ceBetaRef (k : ℕ) : EuclideanSpace ℝ (Fin 1) := (2 / ceL k) • ceUnit

private lemma measurable_ceBetaHat (k : ℕ) : Measurable (ceBetaHat k) := by
  have h1 : Measurable (fun ω : ceOmega k ↦
      (2 + 4⁻¹ * Real.sin (ceEps k ω ⟨0, by positivity⟩)) / ceL k) :=
    (measurable_const.add (measurable_const.mul (Real.continuous_sin.measurable.comp
      (measurable_ceEps_apply k ⟨0, by positivity⟩)))).div_const _
  exact (continuous_id.smul continuous_const).measurable.comp h1

private lemma hasRootConsistentParam_ce :
    HasRootConsistentParam ceMu ceNB ceBetaHat 0 (Metric.closedBall 0 1) := by
  refine ⟨isCompact_closedBall 0 1, Metric.mem_closedBall_self zero_le_one, fun η hη ↦
    ⟨2, zero_lt_two, Eventually.of_forall fun k ↦ ?_⟩⟩
  have hemp : {ω : ceOmega k | 2 * (Real.sqrt (ceNB k : ℝ))⁻¹ < ‖ceBetaHat k ω - 0‖} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, sub_zero,
      ceBetaHat, norm_smul_ceUnit]
    have hL_pos := ceL_pos k
    have hnB_pos : 0 < Real.sqrt (ceNB k : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by dsimp [ceNB]; omega))
    have hsin := abs_le.mp (Real.abs_sin_le_one (ceEps k ω ⟨0, by positivity⟩))
    have hnum_nonneg : 0 ≤ 2 + 4⁻¹ * Real.sin (ceEps k ω ⟨0, by positivity⟩) := by linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [abs_of_nonneg (div_nonneg hnum_nonneg hL_pos.le), div_le_iff₀ hL_pos, ceL]
    calc 2 + 4⁻¹ * Real.sin (ceEps k ω ⟨0, by positivity⟩) ≤ 9 / 4 := by linarith
      _ ≤ 2 * ((k : ℝ) + 2) := by linarith
      _ = 2 * (Real.sqrt (ceNB k : ℝ))⁻¹ * (((k : ℝ) + 2) * Real.sqrt (ceNB k : ℝ)) := by
          field_simp [hnB_pos.ne']
  rw [hemp, measureReal_empty]; exact hη

private lemma ceReg_ceBetaHat_eq_ceBetaRef (k : ℕ) (ω : ceOmega k) (u : cePop k) :
    ceReg (ceX k u) (ceBetaHat k ω) = ceReg (ceX k u) (ceBetaRef k) := by
  by_cases hu : u.1 < 6 * (k + 1)
  · rw [ceX_of_lt hu, ceReg_zero_left, ceReg_zero_left]
  · rw [ceX_of_ge (not_lt.mp hu)]
    have hL_ne : ceL k ≠ 0 := (ceL_pos k).ne'
    have h1 : (ceL k • ceUnit) 0 * (ceBetaHat k ω) 0 =
        2 + 4⁻¹ * Real.sin (ceEps k ω ⟨0, by positivity⟩) := by
      rw [ceBetaHat, smul_ceUnit_apply_zero, smul_ceUnit_apply_zero, mul_div_cancel₀ _ hL_ne]
    have h2 : (ceL k • ceUnit) 0 * (ceBetaRef k) 0 = 2 := by
      rw [ceBetaRef, smul_ceUnit_apply_zero, smul_ceUnit_apply_zero, mul_div_cancel₀ _ hL_ne]
    have hb1 : ceBump (2 + 4⁻¹ * Real.sin (ceEps k ω ⟨0, by positivity⟩)) = 1 := by
      apply ceBump_eq_one_of_abs_sub_le
      have hsin := Real.abs_sin_le_one (ceEps k ω ⟨0, by positivity⟩)
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]; linarith
    have hb2 : ceBump 2 = 1 := ceBump_eq_one_of_abs_sub_le (z := 2) (by norm_num)
    simp only [ceReg, h1, h2, hb1, hb2]

private lemma residualCdfEst_ceBetaHat_eq_ceBetaRef (k : ℕ) (ω : ceOmega k) :
    residualCdfEst (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale (ceBetaHat k) 0 ω =
      residualCdfEstAt (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale
        (ceBetaRef k) 0 ω := by
  have hres (j : cePop k) : modelResidual (ceEps k ω) (ceX k) ceReg ceScale j (ceBetaHat k ω) =
      modelResidual (ceEps k ω) (ceX k) ceReg ceScale j (ceBetaRef k) := by
    simp only [modelResidual_apply, ceReg_ceBetaHat_eq_ceBetaRef k ω j]
  have hstd (i : cePop k) : stdThreshold (ceX k) ceReg ceScale i 0 (ceBetaHat k ω) =
      stdThreshold (ceX k) ceReg ceScale i 0 (ceBetaRef k) := by
    simp only [stdThreshold_apply, ceReg_ceBetaHat_eq_ceBetaRef k ω i]
  rw [residualCdfEst_apply, residualCdfEstAt_apply, residualCdfEstAt_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hstd i]; congr 1; rw [empResidualCdf_apply, empResidualCdf_apply]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hres j]

/-! ### 5. Uniform Pseudo-CDF Convergence in Probability (`HasSmoothPseudoCdfLimit`) -/

private lemma cdf_gaussianReal_sub_le {a b : ℝ} (hab : a ≤ b) :
    cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a ≤ b - a := by
  have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ 1 := fun x ↦ by
    rw [gaussianPDFReal]
    have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
      rw [NNReal.coe_one, mul_one]; exact Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    exact (mul_le_mul (inv_le_one_of_one_le₀ hsqrt) hexp (Real.exp_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  rw [← (gaussianReal 0 1).measureReal_Ioc_eq_cdf_sub hab, Measure.real,
    gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioc a b),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
      fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)]
  calc ∫ x in Set.Ioc a b, gaussianPDFReal 0 1 x
      ≤ ∫ _x in Set.Ioc a b, (1 : ℝ) :=
        setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x _ ↦ hpdf_le x
    _ = b - a := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, mul_one]

private lemma abs_sub_lt_of_monotone_grid {G Φ : ℝ → ℝ} (hG : Monotone G) (hΦ : Monotone Φ)
    (hLip : ∀ a b, a ≤ b → Φ b - Φ a ≤ b - a) {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 8 / ε < (m : ℝ))
    (hgrid : ∀ j ∈ Finset.range (m + 1),
      |G (-2 + 4 * (j : ℝ) / m) - Φ (-2 + 4 * (j : ℝ) / m)| < ε / 2)
    {r : ℝ} (hr : r ∈ Set.Icc (-2 : ℝ) 2) : |G r - Φ r| < ε := by
  have hm_pos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hstep : 4 / (m : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hε] at hm; rw [div_lt_iff₀ hm_pos]; linarith
  rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
  · have hg := hgrid m (Finset.mem_range.mpr (by omega))
    rw [show -2 + 4 * (m : ℝ) / m = 2 by field_simp [hm_pos.ne']; ring] at hg; linarith
  · let y : ℝ := (r + 2) * (m : ℝ) / 4
    have hy_nonneg : 0 ≤ y := div_nonneg (mul_nonneg (by linarith [hr.1]) hm_pos.le) (by norm_num)
    have hy_lt : y < m := by dsimp [y]; rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)]; nlinarith
    let j : ℕ := Nat.floor y
    have hj_lt : j < m := (Nat.floor_lt hy_nonneg).mpr hy_lt
    have hj_le : (j : ℝ) ≤ y := Nat.floor_le hy_nonneg
    have hy_lt_succ : y < (j : ℝ) + 1 := Nat.lt_floor_add_one y
    let g₀ : ℝ := -2 + 4 * (j : ℝ) / m
    let g₁ : ℝ := -2 + 4 * ((j + 1 : ℕ) : ℝ) / m
    have hg₀_le : g₀ ≤ r := by
      have h1 : 4 * (j : ℝ) ≤ (r + 2) * (m : ℝ) := by
        dsimp [y] at hj_le; linarith [(le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hj_le]
      have h2 : 4 * (j : ℝ) / m ≤ r + 2 := (div_le_iff₀ hm_pos).mpr h1
      dsimp [g₀]; linarith
    have hr_le : r ≤ g₁ := by
      have h1 : (r + 2) * (m : ℝ) ≤ 4 * ((j + 1 : ℕ) : ℝ) := by
        dsimp [y] at hy_lt_succ; push_cast
        linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hy_lt_succ]
      have h2 : r + 2 ≤ 4 * ((j + 1 : ℕ) : ℝ) / m := (le_div_iff₀ hm_pos).mpr h1
      dsimp [g₁]; linarith
    have hg_diff : Φ g₁ - Φ g₀ < ε / 2 := (hLip g₀ g₁ (hg₀_le.trans hr_le)).trans_lt (by
      have hsub : g₁ - g₀ = 4 / (m : ℝ) := by
        dsimp [g₀, g₁]; push_cast; field_simp [hm_pos.ne']; ring
      rwa [hsub])
    have hj0 := abs_lt.mp (hgrid j (Finset.mem_range.mpr (by omega)))
    have hj1 := abs_lt.mp (hgrid (j + 1) (Finset.mem_range.mpr (by omega)))
    have hGr0 := hG hg₀_le; have hGr1 := hG hr_le; have hΦr0 := hΦ hg₀_le; have hΦr1 := hΦ hr_le
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private noncomputable def stratumEmpCdf (s : Bool) (k : ℕ) (ω : ceOmega k) : StieltjesFunction ℝ :=
  ProbabilityTheory.empiricalCdfOfFintype fun j : Fin (6 * (k + 1)) ↦
    ceEps k ω (if s then embS₁ k j else embS₂ k j)

private lemma tendsto_prob_stratumEmpCdf_sub (s : Bool) (r : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k ↦ (ceMu k).real
      {ω | η ≤ |stratumEmpCdf s k ω r - cdf (gaussianReal 0 1) r|}) atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) (by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa using h1.const_mul ((24 * η ^ 2)⁻¹))
  let emb : Fin (6 * (k + 1)) ↪ cePop k := if s then embS₁ k else embS₂ k
  have hX_meas : ∀ j : Fin (6 * (k + 1)), Measurable (fun ω : ceOmega k ↦ ceEps k ω (emb j)) :=
    fun j ↦ measurable_ceEps_apply k (emb j)
  have hX_map : ∀ j : Fin (6 * (k + 1)),
      (ceMu k).map (fun ω ↦ ceEps k ω (emb j)) = gaussianReal 0 1 :=
    fun j ↦ (hasLaw_ceEps k (emb j)).map_eq
  have hX_indep : Pairwise fun i j : Fin (6 * (k + 1)) ↦
      IndepFun (fun ω ↦ ceEps k ω (emb i)) (fun ω ↦ ceEps k ω (emb j)) (ceMu k) :=
    fun i j hij ↦ ((iIndepFun_ceEps k).precomp emb.injective).indepFun hij
  have hZ_eq : ∀ ω, stratumEmpCdf s k ω r =
      ProbabilityTheory.empiricalCdfOfFintype (fun j ↦ ceEps k ω (emb j)) r := fun _ ↦ by
    cases s <;> rfl
  have hmse := ProbabilityTheory.integral_sq_empiricalCdfOfFintype_sub_cdf_le
    (μ := ceMu k) (Q := gaussianReal 0 1) hX_meas hX_map hX_indep r
  simp only [Fintype.card_fin] at hmse
  have hint_sq : Integrable (fun ω ↦
      (ProbabilityTheory.empiricalCdfOfFintype (fun j ↦ ceEps k ω (emb j)) r -
        cdf (gaussianReal 0 1) r) ^ 2) (ceMu k) :=
    ((ProbabilityTheory.memLp_empiricalCdfOfFintype (μ := ceMu k) hX_meas r).sub
      (memLp_const _)).integrable_sq
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq (η ^ 2)
  have hset : {ω : ceOmega k | η ≤ |stratumEmpCdf s k ω r - cdf (gaussianReal 0 1) r|} ⊆
      {ω : ceOmega k | η ^ 2 ≤
        (ProbabilityTheory.empiricalCdfOfFintype (fun j ↦ ceEps k ω (emb j)) r -
          cdf (gaussianReal 0 1) r) ^ 2} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, hZ_eq] at hω ⊢
    exact (pow_le_pow_left₀ hη.le hω 2).trans_eq (sq_abs _)
  have hprob_le : (ceMu k).real {ω | η ≤ |stratumEmpCdf s k ω r - cdf (gaussianReal 0 1) r|} ≤
      (η ^ 2)⁻¹ * (1 / (4 * ((6 * (k + 1) : ℕ) : ℝ))) :=
    (measureReal_mono hset).trans ((le_inv_mul_iff₀ (sq_pos_of_pos hη)).mpr
      (by linarith [mul_comm (η ^ 2) ((ceMu k).real _) ▸ hmark, hmse]))
  refine hprob_le.trans_eq ?_
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp [hη.ne', hk_ne]; ring

private lemma popPseudoCdf_ce_eq (k : ℕ) (ω : ceOmega k) (b : EuclideanSpace ℝ (Fin 1)) :
    popPseudoCdf (ceEps k ω) (ceX k) ceReg ceScale b 0 =
      4⁻¹ * stratumEmpCdf true k ω 0 + 4⁻¹ * stratumEmpCdf false k ω 0 +
        4⁻¹ * stratumEmpCdf false k ω (ceReg (ceL k • ceUnit) b) +
        4⁻¹ * stratumEmpCdf true k ω (-ceReg (ceL k • ceUnit) b) := by
  let c : ℝ := ceReg (ceL k • ceUnit) b
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum1 (r : ℝ) : (∑ v ∈ stratum₁ k, if ceEps k ω v ≤ r then (1 : ℝ) else 0) =
      (6 * ((k + 1 : ℕ) : ℝ)) * stratumEmpCdf true k ω r := by
    rw [stratum₁, Finset.sum_map, stratumEmpCdf, ProbabilityTheory.empiricalCdfOfFintype_apply,
      Fintype.card_fin]
    simp only [ite_true, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    push_cast; field_simp [hk_ne]
  have hsum2 (r : ℝ) : (∑ v ∈ stratum₂ k, if ceEps k ω v ≤ r then (1 : ℝ) else 0) =
      (6 * ((k + 1 : ℕ) : ℝ)) * stratumEmpCdf false k ω r := by
    rw [stratum₂, Finset.sum_map, stratumEmpCdf, ProbabilityTheory.empiricalCdfOfFintype_apply,
      Fintype.card_fin]
    simp only [Bool.false_eq_true, ↓reduceIte, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    push_cast; field_simp [hk_ne]
  have hres1 {v : cePop k} (hv : v ∈ stratum₁ k) :
      modelResidual (ceEps k ω) (ceX k) ceReg ceScale v b = ceEps k ω v := by
    rw [modelResidual_apply, ceX_of_lt ((mem_stratum₁_iff k v).mp hv), ceReg_zero_left, ceScale]
    ring
  have hres2 {v : cePop k} (hv : v ∈ stratum₂ k) :
      modelResidual (ceEps k ω) (ceX k) ceReg ceScale v b = ceEps k ω v - c := by
    rw [modelResidual_apply, ceX_of_ge ((mem_stratum₂_iff k v).mp hv), ceScale]; dsimp [c]; ring
  have hstd1 {u : cePop k} (hu : u ∈ stratum₁ k) :
      stdThreshold (ceX k) ceReg ceScale u 0 b = 0 := by
    rw [stdThreshold_apply, ceX_of_lt ((mem_stratum₁_iff k u).mp hu), ceReg_zero_left, ceScale]
    ring
  have hstd2 {u : cePop k} (hu : u ∈ stratum₂ k) :
      stdThreshold (ceX k) ceReg ceScale u 0 b = -c := by
    rw [stdThreshold_apply, ceX_of_ge ((mem_stratum₂_iff k u).mp hu), ceScale]; dsimp [c]; ring
  have hinner (r : ℝ) : (∑ v : cePop k,
      if modelResidual (ceEps k ω) (ceX k) ceReg ceScale v b ≤ r then (1 : ℝ) else 0) =
      (6 * ((k + 1 : ℕ) : ℝ)) * (stratumEmpCdf true k ω r + stratumEmpCdf false k ω (r + c)) := by
    rw [← stratum₁_union_stratum₂ k, Finset.sum_union (disjoint_stratum₁_stratum₂ k)]
    have hs1 : (∑ v ∈ stratum₁ k,
        if modelResidual (ceEps k ω) (ceX k) ceReg ceScale v b ≤ r then (1 : ℝ) else 0) =
        ∑ v ∈ stratum₁ k, if ceEps k ω v ≤ r then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hres1 hv]
    have hs2 : (∑ v ∈ stratum₂ k,
        if modelResidual (ceEps k ω) (ceX k) ceReg ceScale v b ≤ r then (1 : ℝ) else 0) =
        ∑ v ∈ stratum₂ k, if ceEps k ω v ≤ r + c then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun v hv ↦ by simp only [hres2 hv, sub_le_iff_le_add]
    rw [hs1, hs2, hsum1 r, hsum2 (r + c), mul_add]
  rw [popPseudoCdf_eq_double_sum]
  simp_rw [hinner]
  rw [← stratum₁_union_stratum₂ k, Finset.sum_union (disjoint_stratum₁_stratum₂ k)]
  have hu1 : (∑ u ∈ stratum₁ k, (Fintype.card (cePop k) : ℝ)⁻¹ * ((6 * ((k + 1 : ℕ) : ℝ)) *
      (stratumEmpCdf true k ω (stdThreshold (ceX k) ceReg ceScale u 0 b) +
        stratumEmpCdf false k ω (stdThreshold (ceX k) ceReg ceScale u 0 b + c)))) =
      #(stratum₁ k) * ((Fintype.card (cePop k) : ℝ)⁻¹ * ((6 * ((k + 1 : ℕ) : ℝ)) *
        (stratumEmpCdf true k ω 0 + stratumEmpCdf false k ω c))) := by
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [hstd1 hu, zero_add], Finset.sum_const, nsmul_eq_mul]
  have hu2 : (∑ u ∈ stratum₂ k, (Fintype.card (cePop k) : ℝ)⁻¹ * ((6 * ((k + 1 : ℕ) : ℝ)) *
      (stratumEmpCdf true k ω (stdThreshold (ceX k) ceReg ceScale u 0 b) +
        stratumEmpCdf false k ω (stdThreshold (ceX k) ceReg ceScale u 0 b + c)))) =
      #(stratum₂ k) * ((Fintype.card (cePop k) : ℝ)⁻¹ * ((6 * ((k + 1 : ℕ) : ℝ)) *
        (stratumEmpCdf true k ω (-c) + stratumEmpCdf false k ω 0))) := by
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [hstd2 hu, neg_add_cancel], Finset.sum_const,
      nsmul_eq_mul]
  rw [hu1, hu2, card_stratum₁, card_stratum₂]
  simp only [Fintype.card_fin]; push_cast; field_simp [hk_ne]; ring

private lemma hasSmoothPseudoCdfLimit_ce :
    HasSmoothPseudoCdfLimit ceMu ceEps ceX ceReg ceScale (Metric.closedBall 0 1)
      (fun _ _ ↦ 1 / 2) 0 := by
  refine ⟨fun ε hε ↦ ?_, Set.univ, Filter.univ_mem,
    uniformContinuous_const.uniformContinuousOn, contDiffOn_const⟩
  obtain ⟨r_nat, hr_nat⟩ := exists_nat_gt (8 / ε)
  let m : ℕ := max 1 r_nat
  have hm_gt : 8 / ε < (m : ℝ) := hr_nat.trans_le (by exact_mod_cast le_max_right 1 r_nat)
  let grid : ℕ → ℝ := fun j ↦ -2 + 4 * (j : ℝ) / m
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  have hgrid_tend (s : Bool) : Tendsto (fun k ↦ ∑ j ∈ Finset.range (m + 1),
      (ceMu k).real {ω | ε / 2 ≤ |stratumEmpCdf s k ω (grid j) - Φ (grid j)|}) atTop (nhds 0) := by
    induction (Finset.range (m + 1)) using Finset.induction_on with
    | empty => simp
    | insert j s_fin hj ih =>
      simp_rw [Finset.sum_insert hj]
      simpa using (tendsto_prob_stratumEmpCdf_sub s (grid j) (half_pos hε)).add ih
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
    (by simpa using (hgrid_tend true).add (hgrid_tend false))
  have hsub : {ω : ceOmega k | ∃ b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      ε ≤ |popPseudoCdf (ceEps k ω) (ceX k) ceReg ceScale b 0 - 1 / 2|} ⊆
      (⋃ j ∈ Finset.range (m + 1),
        {ω : ceOmega k | ε / 2 ≤ |stratumEmpCdf true k ω (grid j) - Φ (grid j)|}) ∪
      (⋃ j ∈ Finset.range (m + 1),
        {ω : ceOmega k | ε / 2 ≤ |stratumEmpCdf false k ω (grid j) - Φ (grid j)|}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, exists_prop] at hω ⊢
    by_contra! hnot
    obtain ⟨b, _, hb_ge⟩ := hω
    have hG1 : ∀ r ∈ Set.Icc (-2 : ℝ) 2, |stratumEmpCdf true k ω r - Φ r| < ε := fun r hr ↦
      abs_sub_lt_of_monotone_grid (stratumEmpCdf true k ω).mono (cdf (gaussianReal 0 1)).mono
        (fun _ _ hxy ↦ cdf_gaussianReal_sub_le hxy) hε hm_gt (fun j hj ↦ hnot.1 j hj) hr
    have hG2 : ∀ r ∈ Set.Icc (-2 : ℝ) 2, |stratumEmpCdf false k ω r - Φ r| < ε := fun r hr ↦
      abs_sub_lt_of_monotone_grid (stratumEmpCdf false k ω).mono (cdf (gaussianReal 0 1)).mono
        (fun _ _ hxy ↦ cdf_gaussianReal_sub_le hxy) hε hm_gt (fun j hj ↦ hnot.2 j hj) hr
    let c : ℝ := ceReg (ceL k • ceUnit) b
    have hc0 : 0 ≤ c := ceReg_nonneg _ _; have hc2 : c ≤ 2 := ceReg_le_two _ _
    have hΦ_id : (1 / 2 : ℝ) = 4⁻¹ * Φ 0 + 4⁻¹ * Φ 0 + 4⁻¹ * Φ c + 4⁻¹ * Φ (-c) := by
      rw [show Φ 0 = 1 / 2 from TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
        show Φ (-c) = 1 - Φ c from TauCeti.Probability.cdf_gaussianReal_zero_one_neg c]; ring
    rw [popPseudoCdf_ce_eq k ω b, hΦ_id] at hb_ge
    let d₁ := stratumEmpCdf true k ω 0 - Φ 0
    let d₂ := stratumEmpCdf false k ω 0 - Φ 0
    let d₃ := stratumEmpCdf false k ω c - Φ c
    let d₄ := stratumEmpCdf true k ω (-c) - Φ (-c)
    have hrew : 4⁻¹ * stratumEmpCdf true k ω 0 + 4⁻¹ * stratumEmpCdf false k ω 0 +
        4⁻¹ * stratumEmpCdf false k ω c + 4⁻¹ * stratumEmpCdf true k ω (-c) -
        (4⁻¹ * Φ 0 + 4⁻¹ * Φ 0 + 4⁻¹ * Φ c + 4⁻¹ * Φ (-c)) =
        4⁻¹ * d₁ + 4⁻¹ * d₂ + 4⁻¹ * d₃ + 4⁻¹ * d₄ := by dsimp [d₁, d₂, d₃, d₄]; ring
    rw [hrew] at hb_ge
    have htri : |4⁻¹ * d₁ + 4⁻¹ * d₂ + 4⁻¹ * d₃ + 4⁻¹ * d₄| ≤
        4⁻¹ * |d₁| + 4⁻¹ * |d₂| + 4⁻¹ * |d₃| + 4⁻¹ * |d₄| := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
    linarith [hG1 0 ⟨by norm_num, by norm_num⟩, hG2 0 ⟨by norm_num, by norm_num⟩,
      hG2 c ⟨by linarith, hc2⟩, hG1 (-c) ⟨by linarith, by linarith⟩]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)))

/-! ### 6. Local Perturbation Vanishing (`HasLocalPseudoCdfVariation`) -/

private lemma eventually_ceReg_ray_eq_zero {α : ℝ} (hα : α ∈ Set.Ioc ((1 : ℝ) / 4) (1 / 2))
    (s : EuclideanSpace ℝ (Fin 1)) :
    ∀ᶠ k in atTop, ∀ u : cePop k, ceReg (ceX k u) (0 + ((ceNB k : ℝ) ^ (-α)) • s) = 0 := by
  by_cases hs : s 0 ≤ 0
  · refine Eventually.of_forall fun k u ↦ ?_
    by_cases hu : u.1 < 6 * (k + 1)
    · rw [ceX_of_lt hu, ceReg_zero_left]
    · rw [ceX_of_ge (not_lt.mp hu), zero_add, ceReg]
      have hprod_nonpos : (ceL k • ceUnit) 0 * (((ceNB k : ℝ) ^ (-α)) • s) 0 ≤ 0 := by
        rw [smul_ceUnit_apply_zero, PiLp.smul_apply, smul_eq_mul, ← mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (ceL_pos k).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hs
      rw [ceBump_eq_zero_of_one_le_abs_sub (by rw [abs_of_neg (by linarith)]; linarith), mul_zero]
  · push Not at hs
    filter_upwards [eventually_ge_atTop (Nat.ceil (3 / s 0))] with k hk u
    by_cases hu : u.1 < 6 * (k + 1)
    · rw [ceX_of_lt hu, ceReg_zero_left]
    · rw [ceX_of_ge (not_lt.mp hu), zero_add, ceReg]
      have hnB1 : (1 : ℝ) ≤ ceNB k := by exact_mod_cast (by dsimp [ceNB]; omega : 1 ≤ ceNB k)
      have hrpow_ge_one : 1 ≤ Real.sqrt (ceNB k : ℝ) * (ceNB k : ℝ) ^ (-α) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith : (0 : ℝ) < ceNB k)]
        exact Real.one_le_rpow hnB1 (by linarith [hα.2])
      have hk_ge : 3 / s 0 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
      have hks : 3 ≤ ((k : ℝ) + 2) * s 0 := by have := (div_le_iff₀ hs).mp hk_ge; nlinarith
      have hprod_ge : 3 ≤ (ceL k • ceUnit) 0 * (((ceNB k : ℝ) ^ (-α)) • s) 0 := by
        rw [smul_ceUnit_apply_zero, PiLp.smul_apply, smul_eq_mul, ceL]
        calc 3 ≤ ((k : ℝ) + 2) * s 0 * 1 := by linarith
          _ ≤ ((k : ℝ) + 2) * s 0 * (Real.sqrt (ceNB k : ℝ) * (ceNB k : ℝ) ^ (-α)) :=
              mul_le_mul_of_nonneg_left hrpow_ge_one (by positivity)
          _ = ((k : ℝ) + 2) * Real.sqrt (ceNB k : ℝ) * ((ceNB k : ℝ) ^ (-α) * s 0) := by ring
      rw [ceBump_eq_zero_of_one_le_abs_sub (by rw [abs_of_nonneg (by linarith)]; linarith),
        mul_zero]

private lemma hasLocalPseudoCdfVariation_ce :
    HasLocalPseudoCdfVariation ceMu ceEps ceX ceReg ceScale ceNB 0 (fun _ _ ↦ 1 / 2) 0 := by
  intro α hα C_s _ s _
  have hev := eventually_ceReg_ray_eq_zero hα s
  refine ⟨fun ε hε ↦ ?_, 0, le_rfl, ?_⟩
  · refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
    have hemp : {ω : ceOmega k | ε ≤ dist ((ceNB k : ℝ) ^ α *
        |popPseudoCdf (ceEps k ω) (ceX k) ceReg ceScale (0 + ((ceNB k : ℝ) ^ (-α)) • s) 0 -
          popPseudoCdf (ceEps k ω) (ceX k) ceReg ceScale 0 0 - (1 / 2) + (1 / 2)|) 0} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hpop : popPseudoCdf (ceEps k ω) (ceX k) ceReg ceScale
            (0 + ((ceNB k : ℝ) ^ (-α)) • s) 0 =
          popPseudoCdf (ceEps k ω) (ceX k) ceReg ceScale 0 0 := by
        rw [popPseudoCdf_eq_double_sum, popPseudoCdf_eq_double_sum]
        congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [modelResidual_apply, stdThreshold_apply, hk u, hk v, ceReg_zero_right]
      rw [hpop, sub_self, sub_add_cancel, abs_zero, mul_zero, dist_self]; exact hε
    dsimp only; rw [hemp, measureReal_empty]
  · filter_upwards [hev] with k hk
    have hzero : (fun ω : ceOmega k ↦ (Fintype.card (cePop k) : ℝ)⁻¹ * ∑ u : cePop k,
        (Fintype.card (cePop k) : ℝ)⁻¹ * ∑ v : cePop k,
          |(if modelResidual (ceEps k ω) (ceX k) ceReg ceScale v (0 + ((ceNB k : ℝ) ^ (-α)) • s) ≤
              stdThreshold (ceX k) ceReg ceScale u 0 (0 + ((ceNB k : ℝ) ^ (-α)) • s)
              then (1 : ℝ) else 0) -
            (if modelResidual (ceEps k ω) (ceX k) ceReg ceScale v 0 ≤
              stdThreshold (ceX k) ceReg ceScale u 0 0 then 1 else 0)|) = fun _ ↦ 0 := by
      ext ω
      simp only [modelResidual_apply, stdThreshold_apply, hk, ceReg_zero_right, sub_self, abs_zero,
        Finset.sum_const_zero, mul_zero]
    rw [hzero, integral_zero, zero_mul]

/-! ### 7. Exact Expectations and Simultaneous Failure of Asymptotic Equivalence -/

private lemma integral_indicator_ceMuEps (k : ℕ) (j : cePop k) (r : ℝ) :
    ∫ e, (if e j ≤ r then (1 : ℝ) else 0) ∂(ceMuEps k) = cdf (gaussianReal 0 1) r := by
  have hm : Measurable (Function.eval j : (cePop k → ℝ) → ℝ) := measurable_pi_apply j
  have hpre : (fun e : cePop k → ℝ ↦ if e j ≤ r then (1 : ℝ) else 0) =
      ((Function.eval j) ⁻¹' Set.Iic r).indicator 1 := by
    ext e; by_cases h : e j ≤ r <;> simp [Function.eval, h]
  rw [hpre, integral_indicator_one (hm measurableSet_Iic),
    ← map_measureReal_apply hm measurableSet_Iic, ceMuEps,
    (MeasureTheory.measurePreserving_eval (fun _ : cePop k ↦ gaussianReal 0 1) j).map_eq,
    cdf_eq_real]

private lemma integrable_indicator_ceMuEps (k : ℕ) (j : cePop k) (r : ℝ) :
    Integrable (fun e : cePop k → ℝ ↦ if e j ≤ r then (1 : ℝ) else 0) (ceMuEps k) := by
  have hm : Measurable (Function.eval j : (cePop k → ℝ) → ℝ) := measurable_pi_apply j
  have hpre : (fun e : cePop k → ℝ ↦ if e j ≤ r then (1 : ℝ) else 0) =
      ((Function.eval j) ⁻¹' Set.Iic r).indicator 1 := by
    ext e; by_cases h : e j ≤ r <;> simp [Function.eval, h]
  rw [hpre]; exact (integrable_const (1 : ℝ)).indicator (hm measurableSet_Iic)

private lemma integral_residualCdfEst_ceBetaHat_eq (k : ℕ) :
    ∫ ω, residualCdfEst (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale
        (ceBetaHat k) 0 ω ∂(ceMu k) = 3 / 8 + 4⁻¹ * cdf (gaussianReal 0 1) 2 := by
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  let ψ : ℝ → ℝ := fun r ↦ 4⁻¹ * Φ r + (3 / 4) * Φ (r + 2)
  let R : cePop k → ℝ := fun i ↦ stdThreshold (ceX k) ceReg ceScale i 0 (ceBetaRef k)
  let f : ceOmega k → ℝ := residualCdfEstAt (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k)
    ceReg ceScale (ceBetaRef k) 0
  have hf_int : Integrable f (ceMu k) :=
    integrable_residualCdfEstAt (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale (ceBetaRef k) 0
      (measurableSet_mem_ceA k) (measurableSet_mem_ceB k) (measurable_ceEps_apply k)
  have hL_ne : ceL k ≠ 0 := (ceL_pos k).ne'
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hreg_ref1 {u : cePop k} (hu : u ∈ stratum₁ k) : ceReg (ceX k u) (ceBetaRef k) = 0 := by
    rw [ceX_of_lt ((mem_stratum₁_iff k u).mp hu), ceReg_zero_left]
  have hreg_ref2 {u : cePop k} (hu : u ∈ stratum₂ k) : ceReg (ceX k u) (ceBetaRef k) = 2 := by
    rw [ceX_of_ge ((mem_stratum₂_iff k u).mp hu), ceReg, ceBetaRef, smul_ceUnit_apply_zero,
      smul_ceUnit_apply_zero, mul_div_cancel₀ _ hL_ne,
      ceBump_eq_one_of_abs_sub_le (by norm_num), mul_one]
  have hemp_int (idx : Fin 6 × Fin 2) (r : ℝ) :
      ∫ e, empResidualCdf (block₁ k idx.1 ∪ block₂ k idx.2) e (ceX k) ceReg ceScale
        (ceBetaRef k) r ∂(ceMuEps k) = ψ r := by
    simp only [empResidualCdf_apply,
      Finset.card_union_of_disjoint (disjoint_block₁_block₂ k idx.1 idx.2),
      card_block₁, card_block₂]
    simp_rw [Finset.sum_union (disjoint_block₁_block₂ k idx.1 idx.2)]
    rw [integral_const_mul]
    have hb1_eq : ∀ j ∈ block₁ k idx.1, (fun e : cePop k → ℝ ↦
        if modelResidual e (ceX k) ceReg ceScale j (ceBetaRef k) ≤ r then (1 : ℝ) else 0) =
        fun e ↦ if e j ≤ r then 1 else 0 := fun j hj ↦ by
      ext e; rw [modelResidual_apply, hreg_ref1 (block₁_subset_stratum₁ k idx.1 hj), ceScale]; simp
    have hb2_eq : ∀ j ∈ block₂ k idx.2, (fun e : cePop k → ℝ ↦
        if modelResidual e (ceX k) ceReg ceScale j (ceBetaRef k) ≤ r then (1 : ℝ) else 0) =
        fun e ↦ if e j ≤ r + 2 then 1 else 0 := fun j hj ↦ by
      ext e; simp only [modelResidual_apply, hreg_ref2 (block₂_subset_stratum₂ k idx.2 hj),
        ceScale, div_one, sub_le_iff_le_add]
    have hint1 : Integrable (fun e : cePop k → ℝ ↦ ∑ j ∈ block₁ k idx.1,
        if modelResidual e (ceX k) ceReg ceScale j (ceBetaRef k) ≤ r then (1 : ℝ) else 0)
        (ceMuEps k) :=
      integrable_finsetSum _ fun j hj ↦ (hb1_eq j hj).symm ▸ integrable_indicator_ceMuEps k j r
    have hint2 : Integrable (fun e : cePop k → ℝ ↦ ∑ j ∈ block₂ k idx.2,
        if modelResidual e (ceX k) ceReg ceScale j (ceBetaRef k) ≤ r then (1 : ℝ) else 0)
        (ceMuEps k) :=
      integrable_finsetSum _ fun j hj ↦
        (hb2_eq j hj).symm ▸ integrable_indicator_ceMuEps k j (r + 2)
    have hsum_b1 : (∑ j ∈ block₁ k idx.1, ∫ e,
        (if modelResidual e (ceX k) ceReg ceScale j (ceBetaRef k) ≤ r then (1 : ℝ) else 0)
        ∂(ceMuEps k)) = #(block₁ k idx.1) * Φ r := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ Φ r) fun j hj ↦ by
        rw [show (fun e ↦ if modelResidual e (ceX k) ceReg ceScale j (ceBetaRef k) ≤ r
          then (1 : ℝ) else 0) = fun e ↦ if e j ≤ r then 1 else 0 from hb1_eq j hj,
          integral_indicator_ceMuEps k j r], Finset.sum_const, nsmul_eq_mul]
    have hsum_b2 : (∑ j ∈ block₂ k idx.2, ∫ e,
        (if modelResidual e (ceX k) ceReg ceScale j (ceBetaRef k) ≤ r then (1 : ℝ) else 0)
        ∂(ceMuEps k)) = #(block₂ k idx.2) * Φ (r + 2) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ Φ (r + 2)) fun j hj ↦ by
        rw [show (fun e ↦ if modelResidual e (ceX k) ceReg ceScale j (ceBetaRef k) ≤ r
          then (1 : ℝ) else 0) = fun e ↦ if e j ≤ r + 2 then 1 else 0 from hb2_eq j hj,
          integral_indicator_ceMuEps k j (r + 2)], Finset.sum_const, nsmul_eq_mul]
    rw [integral_add hint1 hint2,
      integral_finsetSum (block₁ k idx.1) (fun j hj ↦
        (hb1_eq j hj).symm ▸ integrable_indicator_ceMuEps k j r),
      integral_finsetSum (block₂ k idx.2) (fun j hj ↦
        (hb2_eq j hj).symm ▸ integrable_indicator_ceMuEps k j (r + 2)),
      hsum_b1, hsum_b2, card_block₁, card_block₂]
    dsimp [ψ, Φ]; push_cast; field_simp [hk_ne]; ring
  have hinner (ab : Finset (cePop k) × (Fin 6 × Fin 2)) :
      ∫ e, f (ab, e) ∂(ceMuEps k) = (Fintype.card (cePop k) : ℝ)⁻¹ *
        ∑ i ∈ ab.1, (inclusionProb (ceMu k) (ceA k) i)⁻¹ * ψ (R i) := by
    have hemp_integrable (r : ℝ) : Integrable (fun e : cePop k → ℝ ↦
        empResidualCdf (block₁ k ab.2.1 ∪ block₂ k ab.2.2) e (ceX k) ceReg ceScale
          (ceBetaRef k) r) (ceMuEps k) := by
      simp_rw [empResidualCdf_apply]
      refine (integrable_finsetSum _ fun j _ ↦ ?_).const_mul _
      let mr : (cePop k → ℝ) → ℝ := fun e ↦ modelResidual e (ceX k) ceReg ceScale j (ceBetaRef k)
      have hm : Measurable mr := ((measurable_pi_apply j).sub measurable_const).div_const _
      have hpre : (fun e ↦ if mr e ≤ r then (1 : ℝ) else 0) = (mr ⁻¹' Set.Iic r).indicator 1 := by
        ext e; by_cases h : mr e ≤ r <;> simp [h]
      exact hpre ▸ (integrable_const (1 : ℝ)).indicator (hm measurableSet_Iic)
    simp only [f, residualCdfEstAt_apply, ceA, ceB, ceEps]
    rw [integral_const_mul, integral_finsetSum ab.1 fun i _ ↦ (hemp_integrable (R i)).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hemp_int ab.2 (R i)]
  let g : ceOmega k → ℝ := fun ω ↦ (Fintype.card (cePop k) : ℝ)⁻¹ *
    ∑ i ∈ ceA k ω, (inclusionProb (ceMu k) (ceA k) i)⁻¹ * ψ (R i)
  have hg_int : Integrable g (ceMu k) :=
    (integrable_sum_sample (measurableSet_mem_ceA k)
      fun i ↦ (inclusionProb (ceMu k) (ceA k) i)⁻¹ * ψ (R i)).const_mul _
  have hg_eq : ∫ ω, f ω ∂(ceMu k) = ∫ ω, g ω ∂(ceMu k) := by
    have h1 : ∫ ω, f ω ∂(ceMu k) = ∫ ab, (∫ e, f (ab, e) ∂(ceMuEps k)) ∂((ceMuA k).prod ceMuB) :=
      integral_prod f hf_int
    have h2 : ∫ ω, g ω ∂(ceMu k) = ∫ ab, (∫ e, g (ab, e) ∂(ceMuEps k)) ∂((ceMuA k).prod ceMuB) :=
      integral_prod g hg_int
    rw [h1, h2]
    refine integral_congr_ae (ae_of_all _ fun ab ↦ ?_)
    dsimp only; rw [hinner ab]; dsimp [g, ceA]; rw [integral_const, probReal_univ, one_smul]
  simp_rw [residualCdfEst_ceBetaHat_eq_ceBetaRef k]
  change ∫ ω, f ω ∂(ceMu k) = _
  rw [hg_eq]; dsimp [g]
  rw [integral_const_mul, integral_sum_sample_eq (measurableSet_mem_ceA k)]
  have hcancel : (∑ u : cePop k, inclusionProb (ceMu k) (ceA k) u *
      ((inclusionProb (ceMu k) (ceA k) u)⁻¹ * ψ (R u))) = ∑ u : cePop k, ψ (R u) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ (by rw [inclusionProb_ceA_eq]; norm_num), one_mul]
  rw [hcancel, ← stratum₁_union_stratum₂ k, Finset.sum_union (disjoint_stratum₁_stratum₂ k)]
  have hs1 : ∑ u ∈ stratum₁ k, ψ (R u) = #(stratum₁ k) * ψ 0 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ ψ 0) fun u hu ↦ by
      simp [R, stdThreshold_apply, hreg_ref1 hu, ceScale], Finset.sum_const, nsmul_eq_mul]
  have hs2 : ∑ u ∈ stratum₂ k, ψ (R u) = #(stratum₂ k) * ψ (-2) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ ψ (-2)) fun u hu ↦ by
      simp [R, stdThreshold_apply, hreg_ref2 hu, ceScale], Finset.sum_const, nsmul_eq_mul]
  rw [hs1, hs2, card_stratum₁, card_stratum₂]
  have hΦ0 : Φ 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hΦneg2 : Φ (-2) = 1 - Φ 2 := TauCeti.Probability.cdf_gaussianReal_zero_one_neg 2
  dsimp [ψ]; rw [hΦ0, hΦneg2, show (-2 : ℝ) + 2 = 0 by ring, hΦ0]
  dsimp [Φ]; simp only [cePop, Fintype.card_fin]; push_cast; field_simp [hk_ne]; ring

private lemma integral_residualCdfEstAt_zero_eq (k : ℕ) :
    ∫ ω, residualCdfEstAt (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale 0 0 ω
      ∂(ceMu k) = 1 / 2 := by
  rw [integral_residualCdfEstAt_eq (ceX k) ceReg ceScale 0 0 (by dsimp [ceNB]; omega)
    (card_ceB k) (fun u ↦ by rw [inclusionProb_ceA_eq]; norm_num)
    (measurableSet_mem_ceA k) (measurableSet_mem_ceB k) (measurable_ceEps_apply k)
    (hasCondIID_ce k)]
  have hR0 : ∀ u : cePop k, stdThreshold (ceX k) ceReg ceScale u 0 0 = 0 := fun _ ↦ by
    simp [stdThreshold_apply, ceReg_zero_right, ceScale]
  simp_rw [hR0, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hk_ne]

private lemma abs_residualCdfEstAt_ce_le_three (k : ℕ) (b : EuclideanSpace ℝ (Fin 1))
    (ω : ceOmega k) :
    |residualCdfEstAt (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale b 0 ω| ≤ 3 := by
  have hnonneg : 0 ≤ residualCdfEstAt (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k)
      ceReg ceScale b 0 ω := by
    rw [residualCdfEstAt_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (inv_nonneg.mpr (inclusionProb_nonneg _ _ _)) (empResidualCdf_nonneg _ _ _ _ _ _ _))
  rw [abs_of_nonneg hnonneg, residualCdfEstAt_apply]
  have hsum_le : ∑ i ∈ ceA k ω, (inclusionProb (ceMu k) (ceA k) i)⁻¹ *
      empResidualCdf (ceB k ω) (ceEps k ω) (ceX k) ceReg ceScale b
        (stdThreshold (ceX k) ceReg ceScale i 0 b) ≤
      (Fintype.card (cePop k) : ℝ) * 3 := by
    calc ∑ i ∈ ceA k ω, _
        ≤ ∑ _i ∈ ceA k ω, (3 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [inclusionProb_ceA_eq]
          linarith [empResidualCdf_le_one (ceB k ω) (ceEps k ω) (ceX k) ceReg ceScale b
            (stdThreshold (ceX k) ceReg ceScale i 0 b)]
      _ = (#(ceA k ω) : ℝ) * 3 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (cePop k) : ℝ) * 3 := by
          gcongr; exact_mod_cast Finset.card_le_univ (ceA k ω)
  have hN_pos : (0 : ℝ) < Fintype.card (cePop k) :=
    Nat.cast_pos.mpr (by simp only [Fintype.card_fin]; omega)
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hN_pos.ne' 3)

/-- Concrete smooth (`ContDiff ℝ (⊤ : ℕ∞)`) Gaussian location-scale superpopulation sequence and
survey-integration sampling designs satisfying all standing measurability and superpopulation
hypotheses, `HasSamplingFractionLimits`, `HasInclusionProbBounds`, `HasHTVarianceBound`,
`HasPositiveSelectionSeq`, `HasRootConsistentParam`, `HasAsymptoticIIDPseudoResiduals`,
`HasSmoothPseudoCdfLimit`, `HasLocalPseudoCdfVariation`, and uniform second-order inclusion ratio
bounds while omitting `HasLocalRegressionModulus`, for which `residualCdfEst` fails to converge to
`residualCdfEstAt` both in probability and in expectation. -/
theorem exists_counterexample_lemma1_and_theorem2_without_modulus :
    ∃ (U Ω : ℕ → Type) (_ : ∀ k, Fintype (U k)) (_ : ∀ k, Nonempty (U k))
      (_ : ∀ k, MeasurableSpace (Ω k)) (p q : ℕ)
      (μ : (k : ℕ) → Measure (Ω k)) (_ : ∀ k, IsProbabilityMeasure (μ k))
      (μ_ε μ_ε_star : Measure ℝ) (_ : IsProbabilityMeasure μ_ε)
      (_ : IsProbabilityMeasure μ_ε_star)
      (A B : (k : ℕ) → Ω k → Finset (U k))
      (Y ε : (k : ℕ) → Ω k → U k → ℝ)
      (X : (k : ℕ) → U k → EuclideanSpace ℝ (Fin p))
      (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
      (ν : EuclideanSpace ℝ (Fin p) → ℝ)
      (nA nB : ℕ → ℕ)
      (β_hat : (k : ℕ) → Ω k → EuclideanSpace ℝ (Fin q))
      (β β_star : EuclideanSpace ℝ (Fin q))
      (C_β : Set (EuclideanSpace ℝ (Fin q)))
      (F_lim : ℝ → EuclideanSpace ℝ (Fin q) → ℝ) (t : ℝ),
      ContDiff ℝ (⊤ : ℕ∞)
        (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ m z.1 z.2) ∧
      ContDiff ℝ (⊤ : ℕ∞) ν ∧ (∀ x, 0 < ν x) ∧
      (∀ k ω u, Y k ω u = m (X k u) β + ν (X k u) * ε k ω u) ∧
      (∀ k u, HasLaw (fun ω ↦ ε k ω u) μ_ε (μ k)) ∧
      (∀ k, iIndepFun (fun u ω ↦ ε k ω u) (μ k)) ∧
      (∀ k, IndepFun (fun ω ↦ (A k ω, B k ω)) (ε k) (μ k)) ∧
      (∀ k u, MeasurableSet {ω | u ∈ A k ω}) ∧
      (∀ k u, MeasurableSet {ω | u ∈ B k ω}) ∧
      (∀ k u, Measurable (fun ω ↦ Y k ω u)) ∧
      (∀ k, Measurable (β_hat k)) ∧
      HasSamplingFractionLimits U nA nB ∧
      HasInclusionProbBounds μ A nA ∧
      HasHTVarianceBound μ A nA ∧
      HasPositiveSelectionSeq μ B ∧
      HasRootConsistentParam μ nB β_hat β_star C_β ∧
      HasAsymptoticIIDPseudoResiduals μ A B Y X m ν nB β_star μ_ε_star ∧
      HasSmoothPseudoCdfLimit μ Y X m ν C_β F_lim t ∧
      HasLocalPseudoCdfVariation μ Y X m ν nB β_star F_lim t ∧
      (∃ M₁ M₂ : ℝ, ∀ k (h i : U k), 0 < jointInclusionProb (μ k) (A k) h i ∧
        M₁ ≤ (jointInclusionProb (μ k) (A k) h i -
            inclusionProb (μ k) (A k) h * inclusionProb (μ k) (A k) i) /
          jointInclusionProb (μ k) (A k) h i ∧
        (jointInclusionProb (μ k) (A k) h i -
            inclusionProb (μ k) (A k) h * inclusionProb (μ k) (A k) i) /
          jointInclusionProb (μ k) (A k) h i ≤ M₂) ∧
      ¬ TendstoInProb μ (fun k ω ↦
        residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω -
          residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω) 0 ∧
      ¬ TendstoInProb μ (fun k ω ↦
        residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω -
          residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω -
          F_lim t (β_hat k ω) + F_lim t β_star) 0 ∧
      ¬ Tendsto (fun k ↦
        (∫ ω, residualCdfEst (μ k) (A k) (B k) (Y k) (X k) m ν (β_hat k) t ω ∂(μ k)) -
          ∫ ω, residualCdfEstAt (μ k) (A k) (B k) (Y k) (X k) m ν β_star t ω ∂(μ k))
        atTop (nhds 0) := by
  have hnot_exp : ¬ Tendsto (fun k ↦
      (∫ ω, residualCdfEst (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale
          (ceBetaHat k) 0 ω ∂(ceMu k)) -
        ∫ ω, residualCdfEstAt (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale 0 0 ω
          ∂(ceMu k)) atTop (nhds 0) := by
    intro htend
    let Δ : ℝ := 4⁻¹ * (cdf (gaussianReal 0 1) 2 - 1 / 2)
    have hconst : (fun k ↦
        (∫ ω, residualCdfEst (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale
            (ceBetaHat k) 0 ω ∂(ceMu k)) -
          ∫ ω, residualCdfEstAt (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale 0 0 ω
            ∂(ceMu k)) = fun _ ↦ Δ := by
      ext k; rw [integral_residualCdfEst_ceBetaHat_eq k, integral_residualCdfEstAt_zero_eq k]
      dsimp [Δ]; ring
    rw [hconst] at htend
    have hΔ_zero : Δ = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    have hΦ_gt : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) 2 := by
      rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
    linarith [show 0 < Δ by dsimp [Δ]; linarith]
  have hnot_prob : ¬ TendstoInProb ceMu (fun k ω ↦
      residualCdfEst (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale (ceBetaHat k) 0 ω -
        residualCdfEstAt (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale 0 0 ω) 0 := by
    intro hprob
    have hm_meas : ∀ x, Measurable (ceReg x) := fun _ ↦
      (contDiff_ceReg.continuous.comp (continuous_const.prodMk continuous_id)).measurable
    exact hnot_exp (tendsto_integral_sub_of_tendstoInProb ceMu
      (fun k ↦ residualCdfEst (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale
        (ceBetaHat k) 0)
      (fun k ↦ residualCdfEstAt (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale 0 0)
      (fun k ↦ (measurable_residualCdfEst (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale
        (ceBetaHat k) 0 (measurableSet_mem_ceA k) (measurableSet_mem_ceB k)
        (measurable_ceEps_apply k) (measurable_ceBetaHat k)
        fun u ↦ hm_meas (ceX k u)).aestronglyMeasurable)
      (fun k ↦ (measurable_residualCdfEstAt (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg
        ceScale 0 0 (measurableSet_mem_ceA k) (measurableSet_mem_ceB k)
        (measurable_ceEps_apply k)).aestronglyMeasurable)
      ⟨3, by norm_num, Eventually.of_forall fun k ω ↦
        ⟨abs_residualCdfEstAt_ce_le_three k (ceBetaHat k ω) ω,
         abs_residualCdfEstAt_ce_le_three k 0 ω⟩⟩ hprob)
  have hnot_quad : ¬ TendstoInProb ceMu (fun k ω ↦
      residualCdfEst (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale (ceBetaHat k) 0 ω -
        residualCdfEstAt (ceMu k) (ceA k) (ceB k) (ceEps k) (ceX k) ceReg ceScale 0 0 ω -
        (1 / 2) + (1 / 2)) 0 := by
    simpa only [sub_add_cancel] using hnot_prob
  exact ⟨cePop, ceOmega, inferInstance, fun _ ↦ ⟨⟨0, by positivity⟩⟩, inferInstance, 1, 1,
    ceMu, inferInstance, gaussianReal 0 1, gaussianReal 0 1, inferInstance, inferInstance,
    ceA, ceB, ceEps, ceEps, ceX, ceReg, ceScale, ceNA, ceNB, ceBetaHat, 0, 0,
    Metric.closedBall 0 1, fun _ _ ↦ 1 / 2, 0, contDiff_ceReg, contDiff_ceScale,
    fun _ ↦ zero_lt_one, fun _ _ _ ↦ by simp [ceReg_zero_right, ceScale],
    hasLaw_ceEps, iIndepFun_ceEps, indepFun_ceAB_ceEps, measurableSet_mem_ceA,
    measurableSet_mem_ceB, measurable_ceEps_apply, measurable_ceBetaHat,
    hasSamplingFractionLimits_ce, hasInclusionProbBounds_ce, hasHTVarianceBound_ce,
    hasPositiveSelectionSeq_ce, hasRootConsistentParam_ce, hasAsymptoticIIDPseudoResiduals_ce,
    hasSmoothPseudoCdfLimit_ce, hasLocalPseudoCdfVariation_ce, jointInclusionRatio_bounds_ce,
    hnot_prob, hnot_quad, hnot_exp⟩

end Papers.arxiv_2409_14284

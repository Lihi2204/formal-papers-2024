module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Li Tuobang, "Robust estimations from distribution
structures: II. Central Moments", arXiv:2403.14570v4 (2024-09-11),
https://arxiv.org/abs/2403.14570. Original paper copyright (c) 2024 Li Tuobang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Probability.Distributions.Unimodal.Basic
public import PaperLib.Probability.Distributions.Unimodal.HodgesLehmann
public import PaperLib.Statistics.Estimation.CentralMomentKernel.Basic
public import PaperLib.Statistics.Estimation.CentralMomentKernel.Extrema
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import PaperLib.Statistics.Estimation.CentralMomentKernel.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Quantile

/-!
# Central Moment Kernel Distributions, $LU$-Statistics, and Location-Scale Invariance

This module formalizes the section *Robust Estimations of the Central Moments* of Li Tuobang,
*Robust estimations from distribution structures: II. Central Moments* (`arXiv:2403.14570v4`):

- **Central moment kernel distribution $\Xi_k$** (`centralMomentKernelLaw`): pushforward of the
  product measure $\mu^{\otimes k}$ under Heffernan's symmetric $U$-statistic kernel
  `heffernanKernel k`, its unbiasedness for the $k$th central moment, and its exact coincidence
  with the conditional law given the strictly increasing simplex `{x : Fin k → ℝ | StrictMono x}`
  of probability `1 / k!` for every atomless probability measure `μ`.
- **$LU$-statistics, breakdown-point conversion, and `WHLkm` / `WHLskm`**: the sorted kernel
  pseudosample `sortedKernelTuple`, breakdown-point conversion
  `luBreakdownPoint k ε₀ = 1 - (1 - ε₀) ^ (1 / k)` and its inverse, general `luStatistic`,
  `whlCentralMoment`, Serfling's concrete trimmed $U$-statistic central moment
  `trimmedUCentralMoment`, and standardized `whlStdCentralMoment` / `trimmedUStdCentralMoment`.
- **Quasi-mixture slice decomposition and open-interval support**:
  - Formal/discrete fiber representation: the ordered kernel-density pair set
    `orderedKernelPairSet` ($T$), span slice `orderedKernelSliceSet` ($T_\Delta$), component
    fiber density `quasiComponentDensity` ($f_{\xi_\Delta}$), exact two-point boundary evaluation,
    exact open-interval support
    `Ioo (-(k.choose (heffernanModeIndex k))⁻¹ * (-Δ) ^ k) ((1 / k) * (-Δ) ^ k)` for `k > 2`,
    fiber-sum identity (`tsum_quasiComponentDensity_eq_slice_sum`) with a finite-support
    non-vacuity witness (`tsum_quasiComponentDensity_eq_slice_sum_discrete_witness`),
    even-`k` (`4 ≤ k`) span-reciprocal density comparison, and degree-`3` middle-coordinate
    partial derivative identity, bounds, and strict antitonicity.
  - Continuous measure-theoretic disintegration: `orderedKernelSpanJointLaw`, exact mixture
    disintegration `centralMomentKernelLaw_eq_bind_condKernel`, almost-sure open-interval
    support `ae_condKernel_orderedKernelSpanJointLaw_mem_Ioo` of each conditional fiber law
    `ρ.condKernel Δ` (`3 ≤ k`), and `k = 2` identification with the conditioned pairwise
    difference law (`fst_orderedKernelSpanJointLaw_two`,
    `integral_two_ordered_density_eq_condDiff`).
- **Affine equivariance and standardization invariance**: pointwise and measure-level affine
  equivariance (`centralMomentKernelLaw_map_affine`), exact location invariance of $\Xi_k$
  (`centralMomentKernelLaw_map_add_const`), and location-scale invariance of standardized central
  moment estimators (`whlStdCentralMoment_affine`, `trimmedUStdCentralMoment_affine`).

## Main declarations

- `centralMomentKernelLaw`, `integral_centralMomentKernelLaw`,
  `measure_pi_strictMono_eq_inv_factorial`, `map_cond_strictMono_heffernanKernel_eq`.
- `luBreakdownPoint`, `one_sub_pow_luBreakdownPoint`, `sortedKernelTuple`, `luStatistic`,
  `whlCentralMoment`, `trimmedMeanFunctional`, `trimmedUCentralMoment`, `whlStdCentralMoment`,
  `trimmedUStdCentralMoment`.
- `orderedKernelPairSet`, `orderedKernelSliceSet`, `quasiComponentDensity`,
  `fst_image_orderedKernelSliceSet_eq_Ioo`, `tsum_quasiComponentDensity_eq_slice_sum`,
  `tsum_quasiComponentDensity_eq_slice_sum_discrete_witness`, `orderedKernelSpanJointLaw`,
  `centralMomentKernelLaw_eq_bind_condKernel`,
  `ae_condKernel_orderedKernelSpanJointLaw_mem_Ioo`,
  `fst_orderedKernelSpanJointLaw_two`, `even_span_reciprocal_gt`,
  `strictAntiOn_heffernanKernel_three_mid`.
- `centralMomentKernelLaw_map_affine`, `centralMomentKernelLaw_map_add_const`,
  `whlStdCentralMoment_affine`, `trimmedUStdCentralMoment_affine`.

## Source correspondence

- `PNAS-template-main.tex`:
  - Section *Robust Estimations of the Central Moments* (lines 147–208):
    `luBreakdownPoint`, `luStatistic`, `whlCentralMoment`, `trimmedUCentralMoment`,
    `centralMomentKernelLaw`.
  - Theorem 0.2 (lines 154–167): `orderedKernelPairSet`, `orderedKernelSliceSet`,
    `quasiComponentDensity`, `heffernanKernel_twoPoint_quantile`,
    `fst_image_orderedKernelSliceSet_eq_Ioo`, `measure_pi_strictMono_eq_inv_factorial`,
    `map_cond_strictMono_heffernanKernel_eq`, `orderedKernelSpanJointLaw`,
    `centralMomentKernelLaw_eq_bind_condKernel`, `ae_condKernel_orderedKernelSpanJointLaw_mem_Ioo`.
  - Post-theorem analysis (line 169): `tsum_quasiComponentDensity_eq_slice_sum`,
    `tsum_quasiComponentDensity_eq_slice_sum_discrete_witness`,
    `fst_orderedKernelSpanJointLaw_two`, `integral_two_ordered_density_eq_condDiff`,
    `even_span_reciprocal_gt`, `hasDerivAt_heffernanKernel_three_mid`,
    `heffernanKernel_three_mid_deriv_bounds`, `strictAntiOn_heffernanKernel_three_mid`.
  - Theorem 0.3 and standardization (lines 175–200): `heffernanKernel_affine`,
    `centralMomentKernelLaw_map_affine`, `centralMomentKernelLaw_map_add_const`,
    `whlStdCentralMoment`, `whlStdCentralMoment_affine`, `trimmedUStdCentralMoment_affine`.
-/

public section

noncomputable section

open MeasureTheory Set Finset Filter ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2403_14570

/-! ### 1. Central Moment Kernel Distribution $\Xi_k$ and Ordered-Simplex Conditioning -/

section KernelDistribution

/-- The **$k$th central moment kernel distribution** $\Xi_k$ generated from a base measure `μ` on
`ℝ`, defined as the pushforward of the product measure $\mu^{\otimes k}$ under Heffernan's
symmetric $U$-statistic kernel `heffernanKernel k`. -/
def centralMomentKernelLaw (μ : Measure ℝ) (k : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin k ↦ μ).map (heffernanKernel k)

lemma centralMomentKernelLaw_def (μ : Measure ℝ) (k : ℕ) :
    centralMomentKernelLaw μ k = (Measure.pi fun _ : Fin k ↦ μ).map (heffernanKernel k) := by rfl

scoped instance isProbabilityMeasure_centralMomentKernelLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ℕ) : IsProbabilityMeasure (centralMomentKernelLaw μ k) := by
  rw [centralMomentKernelLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_heffernanKernel k).measurable.aemeasurable).mpr inferInstance

/-- Under a probability measure `μ` with finite `k`th moment (`2 ≤ k`), the expectation of the
central moment kernel distribution `centralMomentKernelLaw μ k` equals `centralMoment id k μ`. -/
theorem integral_centralMomentKernelLaw {μ : Measure ℝ} [IsProbabilityMeasure μ] {k : ℕ}
    (hk : 2 ≤ k) (hmem : MemLp id k μ) :
    ∫ z : ℝ, z ∂centralMomentKernelLaw μ k = centralMoment id k μ := by
  rw [centralMomentKernelLaw_def]
  change ∫ z : ℝ, id z ∂((Measure.pi fun _ : Fin k ↦ μ).map (heffernanKernel k)) = _
  rw [integral_map (continuous_heffernanKernel k).measurable.aemeasurable aestronglyMeasurable_id]
  exact integral_pi_heffernanKernel hk hmem

private lemma measurableSet_strictMono (k : ℕ) :
    MeasurableSet {x : Fin k → ℝ | StrictMono x} := by
  have heq : {x : Fin k → ℝ | StrictMono x} =
      ⋂ (i : Fin k) (j : Fin k) (_ : i < j), {x : Fin k → ℝ | x i < x j} := by
    ext x
    simp [StrictMono]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private lemma measure_prod_diag_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  let L : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let G : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hL_meas : MeasurableSet L := measurableSet_lt measurable_fst measurable_snd
  have hG_meas : MeasurableSet G := measurableSet_lt measurable_snd measurable_fst
  have hD_meas : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hL : (μ.prod μ) L = 1 / 2 := measure_prod_lt_eq_one_half μ
  have hG : (μ.prod μ) G = 1 / 2 := by
    have hswap : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
    have hpre : Prod.swap ⁻¹' L = G := by ext ⟨a, b⟩; rfl
    rw [← hpre, hswap.measure_preimage hL_meas.nullMeasurableSet, hL]
  have hdisj_LG : Disjoint L G := Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
    change p.1 < p.2 at hp1
    change p.2 < p.1 at hp2
    exact lt_asymm hp1 hp2
  have hdisj_LD : Disjoint (L ∪ G) D := by
    refine Set.disjoint_left.mpr fun p hp hpD ↦ ?_
    change p.1 = p.2 at hpD
    rcases hp with h1 | h2
    · exact (ne_of_lt h1) hpD
    · exact (ne_of_gt h2) hpD
  have huniv : (L ∪ G) ∪ D = Set.univ := by
    ext ⟨a, b⟩
    simp only [Set.mem_union, Set.mem_univ, iff_true, L, G, D, Set.mem_ofPred_eq]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot : (μ.prod μ) ((L ∪ G) ∪ D) = 1 := by rw [huniv, measure_univ]
  rw [measure_union hdisj_LD hD_meas, measure_union hdisj_LG hG_meas, hL, hG,
    ENNReal.add_halves 1] at htot
  refine (ENNReal.add_right_inj ENNReal.one_ne_top).mp ?_
  change 1 + (μ.prod μ) D = 1 + 0
  rw [htot, add_zero]

private lemma pi_fin_two_map_pair (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin 2 ↦ μ).map (fun y : Fin 2 → ℝ ↦ (y 0, y 1)) = μ.prod μ := by
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  have hm : Measurable (fun y : Fin 2 → ℝ ↦ (y 0, y 1)) := by fun_prop
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (fun y : Fin 2 → ℝ ↦ (y 0, y 1)) ⁻¹' (s ×ˢ t) = Set.univ.pi ![s, t] := by
    ext y
    simp [Fin.forall_fin_two]
  rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
  rfl

private lemma measure_pi_eq_coords_zero {k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {i j : Fin k} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin k ↦ μ) {x : Fin k → ℝ | x i = x j} = 0 := by
  let e : Fin 2 ↪ Fin k :=
    ⟨![i, j], fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hij hab).elim
      · exact (hij.symm hab).elim
      · rfl⟩
  have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin k ↦ μ) e
  have hm_pair : Measurable (fun y : Fin 2 → ℝ ↦ (y 0, y 1)) := by fun_prop
  have hd_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : (fun x (r : Fin 2) ↦ x (e r)) ⁻¹'
      ((fun y : Fin 2 → ℝ ↦ (y 0, y 1)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) =
      {x : Fin k → ℝ | x i = x j} := by
    ext x
    rfl
  rw [← hpre, hmp.measure_preimage (hm_pair hd_meas).nullMeasurableSet,
    ← Measure.map_apply hm_pair hd_meas, pi_fin_two_map_pair μ]
  exact measure_prod_diag_eq_zero μ

private lemma measure_pi_not_injective_zero {k : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    (Measure.pi fun _ : Fin k ↦ μ) {x : Fin k → ℝ | ¬ Function.Injective x} = 0 := by
  have hsub : {x : Fin k → ℝ | ¬ Function.Injective x} ⊆
      ⋃ i : Fin k, ⋃ j : Fin k, ⋃ (_ : i ≠ j), {x : Fin k → ℝ | x i = x j} := by
    intro x hx
    simp only [Function.Injective, Set.mem_ofPred_eq] at hx
    push Not at hx
    rcases hx with ⟨i, j, heq, hne⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hne, heq⟩⟩⟩
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦ measure_iUnion_null fun hij ↦
    measure_pi_eq_coords_zero μ hij

/-- For any atomless probability measure `μ` on `ℝ`, the strictly increasing simplex
`{x : Fin k → ℝ | StrictMono x}` has measure `(k!)⁻¹` under `μ^{\otimes k}`. -/
theorem measure_pi_strictMono_eq_inv_factorial (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ μ) {x : Fin k → ℝ | StrictMono x} =
      ((k.factorial : ℝ≥0∞))⁻¹ := by
  let P := Measure.pi fun _ : Fin k ↦ μ
  let S : Equiv.Perm (Fin k) → Set (Fin k → ℝ) := fun σ ↦ {x | StrictMono (x ∘ σ)}
  have hS_meas : ∀ σ, MeasurableSet (S σ) := fun σ ↦
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin k ↦ μ)
      σ.toEmbedding).measurable (measurableSet_strictMono k)
  have hS_eq : ∀ σ, P (S σ) = P (S 1) := fun σ ↦ by
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin k ↦ μ) σ.toEmbedding
    have hpre : (fun x (i : Fin k) ↦ x (σ.toEmbedding i)) ⁻¹' (S 1) = S σ := by
      ext x; simp [S, Function.comp_def]
    rw [← hpre, hmp.measure_preimage (hS_meas 1).nullMeasurableSet]
  have hdisj : Pairwise fun σ₁ σ₂ ↦ Disjoint (S σ₁) (S σ₂) := by
    intro σ₁ σ₂ hne
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ hne ?_
    have hcomp_eq : x ∘ σ₁ = x ∘ σ₂ := Tuple.unique_monotone hx1.monotone hx2.monotone
    have hinj : Function.Injective x := by
      intro a b hab
      have h1 : (x ∘ σ₁) (σ₁.symm a) = (x ∘ σ₁) (σ₁.symm b) := by simp [hab]
      exact σ₁.symm.injective (hx1.injective h1)
    ext i
    exact congrArg Fin.val (hinj (congrFun hcomp_eq i))
  have hunion_eq : (⋃ σ : Equiv.Perm (Fin k), S σ) = {x : Fin k → ℝ | Function.Injective x} := by
    ext x
    simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hmono⟩ a b hab
      have h1 : (x ∘ σ) (σ.symm a) = (x ∘ σ) (σ.symm b) := by simp [hab]
      exact σ.symm.injective (hmono.injective h1)
    · intro hinj
      exact ⟨Tuple.sort x,
        (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp (Tuple.sort x).injective)⟩
  have hprob_inj : P {x : Fin k → ℝ | Function.Injective x} = 1 := by
    have hcompl : {x : Fin k → ℝ | Function.Injective x}ᶜ =
        {x : Fin k → ℝ | ¬ Function.Injective x} := by ext x; simp
    have hnull : P {x : Fin k → ℝ | Function.Injective x}ᶜ = 0 := by
      rw [hcompl]; exact measure_pi_not_injective_zero μ
    have hmeas_inj : MeasurableSet {x : Fin k → ℝ | Function.Injective x} := by
      rw [← hunion_eq]; exact MeasurableSet.iUnion hS_meas
    have hadd := measure_add_measure_compl hmeas_inj (μ := P)
    rw [hnull, add_zero, measure_univ] at hadd
    exact hadd
  have hsum : P (⋃ σ : Equiv.Perm (Fin k), S σ) = ∑ σ : Equiv.Perm (Fin k), P (S σ) := by
    rw [measure_iUnion hdisj hS_meas, tsum_fintype]
  rw [hunion_eq, hprob_inj] at hsum
  simp_rw [hS_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hfac_ne0 : (k.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'
  have hfac_top : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hS1 : S 1 = {x : Fin k → ℝ | StrictMono x} := by ext x; simp [S]
  rw [← hS1]
  calc
    P (S 1) = ((k.factorial : ℝ≥0∞))⁻¹ * ((k.factorial : ℝ≥0∞) * P (S 1)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hfac_ne0 hfac_top, one_mul]
    _ = ((k.factorial : ℝ≥0∞))⁻¹ := by rw [← hsum, mul_one]

/-- **Ordered-simplex conditioning equivalence**: for every atomless probability measure `μ` on `ℝ`
and every `k : ℕ`, conditioning `μ^{\otimes k}` on the strictly increasing simplex
`{x : Fin k → ℝ | StrictMono x}` leaves the law of `heffernanKernel k` unchanged. -/
theorem map_cond_strictMono_heffernanKernel_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (k : ℕ) :
    (((Measure.pi fun _ : Fin k ↦ μ)[|{x : Fin k → ℝ | StrictMono x}]).map
        (heffernanKernel k)) = centralMomentKernelLaw μ k := by
  let P := Measure.pi fun _ : Fin k ↦ μ
  let S₀ : Set (Fin k → ℝ) := {x | StrictMono x}
  let S : Equiv.Perm (Fin k) → Set (Fin k → ℝ) := fun σ ↦ {x | StrictMono (x ∘ σ)}
  have hψ_meas : Measurable (heffernanKernel k) := (continuous_heffernanKernel k).measurable
  have hS0_meas : MeasurableSet S₀ := measurableSet_strictMono k
  have hS_meas : ∀ σ, MeasurableSet (S σ) := fun σ ↦
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin k ↦ μ)
      σ.toEmbedding).measurable hS0_meas
  have hP_S0 : P S₀ = ((k.factorial : ℝ≥0∞))⁻¹ := measure_pi_strictMono_eq_inv_factorial μ k
  have hinv_P : (P S₀)⁻¹ = (k.factorial : ℝ≥0∞) := by rw [hP_S0, inv_inv]
  ext E hE
  rw [centralMomentKernelLaw_def, Measure.map_apply hψ_meas hE, Measure.map_apply hψ_meas hE,
    ProbabilityTheory.cond, _root_.smul_apply, smul_eq_mul, hinv_P,
    Measure.restrict_apply (hψ_meas hE)]
  have hdisj : Pairwise fun σ₁ σ₂ ↦ Disjoint (S σ₁ ∩ heffernanKernel k ⁻¹' E)
      (S σ₂ ∩ heffernanKernel k ⁻¹' E) := by
    intro σ₁ σ₂ hne
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ hne ?_
    have hcomp_eq : x ∘ σ₁ = x ∘ σ₂ := Tuple.unique_monotone hx1.1.monotone hx2.1.monotone
    have hinj : Function.Injective x := by
      intro a b hab
      have h1 : (x ∘ σ₁) (σ₁.symm a) = (x ∘ σ₁) (σ₁.symm b) := by simp [hab]
      exact σ₁.symm.injective (hx1.1.injective h1)
    ext i
    exact congrArg Fin.val (hinj (congrFun hcomp_eq i))
  have heach : ∀ σ : Equiv.Perm (Fin k),
      P (S σ ∩ heffernanKernel k ⁻¹' E) = P (heffernanKernel k ⁻¹' E ∩ S₀) := by
    intro σ
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin k ↦ μ) σ.toEmbedding
    have hpre : (fun x (i : Fin k) ↦ x (σ.toEmbedding i)) ⁻¹'
        (heffernanKernel k ⁻¹' E ∩ S₀) = S σ ∩ heffernanKernel k ⁻¹' E := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, S, S₀, Set.mem_ofPred_eq]
      have hsym := isSymmetricKernel_heffernanKernel k σ x
      change heffernanKernel k (x ∘ σ) ∈ E ∧ StrictMono (x ∘ σ) ↔
        StrictMono (x ∘ σ) ∧ heffernanKernel k x ∈ E
      rw [hsym, and_comm]
    rw [← hpre, hmp.measure_preimage ((hψ_meas hE).inter hS0_meas).nullMeasurableSet]
  have hunion_sub : heffernanKernel k ⁻¹' E \ {x | ¬ Function.Injective x} ⊆
      ⋃ σ : Equiv.Perm (Fin k), (S σ ∩ heffernanKernel k ⁻¹' E) := by
    rintro x ⟨hxE, hx_inj⟩
    simp only [Set.mem_ofPred_eq, Classical.not_not] at hx_inj
    exact Set.mem_iUnion.mpr ⟨Tuple.sort x,
      ⟨(Tuple.monotone_sort x).strictMono_of_injective (hx_inj.comp (Tuple.sort x).injective),
        hxE⟩⟩
  have hunion_sup : (⋃ σ : Equiv.Perm (Fin k), (S σ ∩ heffernanKernel k ⁻¹' E)) ⊆
      heffernanKernel k ⁻¹' E :=
    Set.iUnion_subset fun _ ↦ Set.inter_subset_right
  have hP_union : P (⋃ σ : Equiv.Perm (Fin k), (S σ ∩ heffernanKernel k ⁻¹' E)) =
      P (heffernanKernel k ⁻¹' E) := by
    refine le_antisymm (measure_mono hunion_sup) ?_
    have hle1 : P (heffernanKernel k ⁻¹' E) ≤
        P (heffernanKernel k ⁻¹' E \ {x | ¬ Function.Injective x}) +
          P {x | ¬ Function.Injective x} :=
      (measure_mono (Set.subset_sdiff_union _ _)).trans (measure_union_le _ _)
    rw [measure_pi_not_injective_zero μ, add_zero] at hle1
    exact hle1.trans (measure_mono hunion_sub)
  rw [← hP_union, measure_iUnion hdisj (fun σ ↦ (hS_meas σ).inter (hψ_meas hE)), tsum_fintype]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rfl

end KernelDistribution

/-! ### 2. $LU$-Statistics, Breakdown Conversion, and `WHLkm` / `WHLskm` -/

section LUStatistics

/-- Breakdown-point conversion formula $\varepsilon = 1 - (1 - \varepsilon_0)^{1 / k}$ linking a
base location-estimator breakdown point $\varepsilon_0$ on the $\binom{n}{k}$-pseudosample to the
sample breakdown point $\varepsilon$ of a degree-$k$ $LU$-statistic. -/
def luBreakdownPoint (k : ℕ) (ε₀ : ℝ) : ℝ :=
  1 - (1 - ε₀) ^ ((k : ℝ)⁻¹)

lemma luBreakdownPoint_def (k : ℕ) (ε₀ : ℝ) :
    luBreakdownPoint k ε₀ = 1 - (1 - ε₀) ^ ((k : ℝ)⁻¹) := by rfl

@[simp]
lemma luBreakdownPoint_zero_right (k : ℕ) : luBreakdownPoint k 0 = 0 := by
  simp [luBreakdownPoint_def]

@[simp]
lemma luBreakdownPoint_one_right {k : ℕ} (hk : 1 ≤ k) : luBreakdownPoint k 1 = 1 := by
  have hpos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hk)
  simp [luBreakdownPoint_def, Real.zero_rpow hpos.ne']

/-- Exact inversion of `luBreakdownPoint`: for `1 ≤ k` and `ε₀ ∈ [0, 1]`,
`1 - (1 - luBreakdownPoint k ε₀) ^ k = ε₀`. -/
theorem one_sub_pow_luBreakdownPoint {k : ℕ} (hk : 1 ≤ k) {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Icc 0 1) :
    1 - (1 - luBreakdownPoint k ε₀) ^ k = ε₀ := by
  rw [luBreakdownPoint_def, sub_sub_cancel]
  have hnonneg : 0 ≤ 1 - ε₀ := sub_nonneg.mpr hε₀.2
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg, inv_mul_cancel₀ hk_ne, Real.rpow_one]
  ring

/-- Canonical equivalence between `Fin (n.choose k)` and `Fin k ↪o Fin n`. -/
def orderEmbIndexEquiv (k n : ℕ) : Fin (n.choose k) ≃ (Fin k ↪o Fin n) :=
  (Fintype.equivFinOfCardEq (card_orderEmbedding_fin k n)).symm

lemma orderEmbIndexEquiv_def (k n : ℕ) :
    orderEmbIndexEquiv k n = (Fintype.equivFinOfCardEq (card_orderEmbedding_fin k n)).symm := by
  rfl

/-- Canonical nondecreasing sorted vector of all $\binom{n}{k}$ increasing-$k$-tuple evaluations
`h (X ∘ e)` (`e : Fin k ↪o Fin n`) of a kernel `h : (Fin k → ℝ) → ℝ` on a sample `X : Fin n → ℝ`. -/
def sortedKernelTuple {k n : ℕ} (h : (Fin k → ℝ) → ℝ) (X : Fin n → ℝ) :
    Fin (n.choose k) → ℝ :=
  let raw : Fin (n.choose k) → ℝ := fun r ↦ h (X ∘ orderEmbIndexEquiv k n r)
  raw ∘ Tuple.sort raw

lemma sortedKernelTuple_def {k n : ℕ} (h : (Fin k → ℝ) → ℝ) (X : Fin n → ℝ) :
    sortedKernelTuple h X =
      (let raw : Fin (n.choose k) → ℝ := fun r ↦ h (X ∘ orderEmbIndexEquiv k n r)
       raw ∘ Tuple.sort raw) := by rfl

/-- `sortedKernelTuple h X` is monotone nondecreasing. -/
theorem monotone_sortedKernelTuple {k n : ℕ} (h : (Fin k → ℝ) → ℝ) (X : Fin n → ℝ) :
    Monotone (sortedKernelTuple h X) := by
  rw [sortedKernelTuple_def]
  exact Tuple.monotone_sort _

/-- Sum of `sortedKernelTuple h X` equals the sum over all `e : Fin k ↪o Fin n` of `h (X ∘ e)`. -/
theorem sum_sortedKernelTuple_eq {k n : ℕ} (h : (Fin k → ℝ) → ℝ) (X : Fin n → ℝ) :
    ∑ r : Fin (n.choose k), sortedKernelTuple h X r =
      ∑ e : Fin k ↪o Fin n, h (X ∘ e) := by
  dsimp [sortedKernelTuple]
  let raw : Fin (n.choose k) → ℝ := fun r ↦ h (X ∘ orderEmbIndexEquiv k n r)
  calc
    ∑ r : Fin (n.choose k), raw (Tuple.sort raw r) = ∑ r : Fin (n.choose k), raw r :=
      Equiv.Perm.sum_comp (Tuple.sort raw) Finset.univ raw (by simp)
    _ = ∑ e : Fin k ↪o Fin n, h (X ∘ e) :=
      Fintype.sum_equiv (orderEmbIndexEquiv k n) raw (fun e ↦ h (X ∘ e)) (fun _ ↦ rfl)

/-- For any symmetric kernel `h`, `sortedKernelTuple h` is invariant under sample permutations. -/
theorem sortedKernelTuple_comp_perm {k n : ℕ} {h : (Fin k → ℝ) → ℝ} (hsym : IsSymmetricKernel h)
    (X : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sortedKernelTuple h (X ∘ σ) = sortedKernelTuple h X := by
  let mapEmb (τ : Equiv.Perm (Fin n)) (e : Fin k ↪o Fin n) : Fin k ↪o Fin n :=
    (Finset.univ.image (τ ∘ e)).orderEmbOfFin (by
      rw [Finset.card_image_of_injective _ (τ.injective.comp e.injective),
        Finset.card_univ, Fintype.card_fin])
  have hrange_mapEmb : ∀ (τ : Equiv.Perm (Fin n)) (e : Fin k ↪o Fin n),
      Set.range (mapEmb τ e) = Set.range (τ ∘ e) := by
    intro τ e
    have hc : (Finset.univ.image (τ ∘ e)).card = k := by
      rw [Finset.card_image_of_injective _ (τ.injective.comp e.injective),
        Finset.card_univ, Fintype.card_fin]
    dsimp [mapEmb]
    rw [Finset.range_orderEmbOfFin (Finset.univ.image (τ ∘ e)) hc, Finset.coe_image,
      Finset.coe_univ, Set.image_univ]
  have hleft_inv : Function.LeftInverse (mapEmb σ.symm) (mapEmb σ) := by
    intro e
    have hr : Set.range (mapEmb σ.symm (mapEmb σ e)) = Set.range e := by
      rw [hrange_mapEmb, Set.range_comp, hrange_mapEmb, Set.range_comp,
        ← Set.image_comp, Equiv.symm_comp_self, Set.image_id]
    have hcard : (Finset.univ.image e).card = k := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
    have hmem : ∀ i, mapEmb σ.symm (mapEmb σ e) i ∈ Finset.univ.image e := by
      intro i
      rcases hr ▸ Set.mem_range_self i with ⟨j, hj⟩
      exact hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have h1 := Finset.orderEmbOfFin_unique' hcard hmem
    have h2 := Finset.orderEmbOfFin_unique' hcard
      (fun i ↦ Finset.mem_image_of_mem e (Finset.mem_univ i))
    exact h1.trans h2.symm
  have hright_inv : Function.RightInverse (mapEmb σ.symm) (mapEmb σ) := by
    intro e
    have hr : Set.range (mapEmb σ (mapEmb σ.symm e)) = Set.range e := by
      rw [hrange_mapEmb, Set.range_comp, hrange_mapEmb, Set.range_comp,
        ← Set.image_comp, Equiv.self_comp_symm, Set.image_id]
    have hcard : (Finset.univ.image e).card = k := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
    have hmem : ∀ i, mapEmb σ (mapEmb σ.symm e) i ∈ Finset.univ.image e := by
      intro i
      rcases hr ▸ Set.mem_range_self i with ⟨j, hj⟩
      exact hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have h1 := Finset.orderEmbOfFin_unique' hcard hmem
    have h2 := Finset.orderEmbOfFin_unique' hcard
      (fun i ↦ Finset.mem_image_of_mem e (Finset.mem_univ i))
    exact h1.trans h2.symm
  let embPerm : Equiv.Perm (Fin k ↪o Fin n) := ⟨mapEmb σ, mapEmb σ.symm, hleft_inv, hright_inv⟩
  let idxPerm : Equiv.Perm (Fin (n.choose k)) :=
    (orderEmbIndexEquiv k n).trans (embPerm.trans (orderEmbIndexEquiv k n).symm)
  have hraw_eq : (fun r ↦ h ((X ∘ σ) ∘ orderEmbIndexEquiv k n r)) =
      (fun r ↦ h (X ∘ orderEmbIndexEquiv k n r)) ∘ idxPerm := by
    ext r
    dsimp [idxPerm, embPerm]
    rw [Equiv.apply_symm_apply]
    let e := orderEmbIndexEquiv k n r
    have hrange : Set.range (σ ∘ e) = Set.range (mapEmb σ e) := (hrange_mapEmb σ e).symm
    let e1 : Fin k ≃ Set.range (σ ∘ e) := Equiv.ofInjective (σ ∘ e) (σ.injective.comp e.injective)
    let e2 : Fin k ≃ Set.range (mapEmb σ e) := Equiv.ofInjective (mapEmb σ e) (mapEmb σ e).injective
    let π : Equiv.Perm (Fin k) :=
      { toFun := fun i ↦ e2.symm ⟨σ (e i), hrange.subset (Set.mem_range_self i)⟩
        invFun := fun i ↦ e1.symm ⟨mapEmb σ e i, hrange.symm.subset (Set.mem_range_self i)⟩
        left_inv := fun i ↦ by
          dsimp only
          have h2 : (e2 (e2.symm ⟨σ (e i), hrange.subset (Set.mem_range_self i)⟩)).1 = σ (e i) := by
            rw [Equiv.apply_symm_apply]
          have hsub : (⟨mapEmb σ e (e2.symm ⟨σ (e i), hrange.subset (Set.mem_range_self i)⟩),
              hrange.symm.subset (Set.mem_range_self _)⟩ : Set.range (σ ∘ e)) = e1 i :=
            Subtype.ext h2
          rw [hsub, Equiv.symm_apply_apply]
        right_inv := fun i ↦ by
          dsimp only
          have h1 : (e1 (e1.symm ⟨mapEmb σ e i, hrange.symm.subset (Set.mem_range_self i)⟩)).1 =
              mapEmb σ e i := by
            rw [Equiv.apply_symm_apply]
          have hsub : (⟨σ (e (e1.symm ⟨mapEmb σ e i, hrange.symm.subset (Set.mem_range_self i)⟩)),
              hrange.subset (Set.mem_range_self _)⟩ : Set.range (mapEmb σ e)) = e2 i :=
            Subtype.ext h1
          rw [hsub, Equiv.symm_apply_apply] }
    have hcomp_π : (X ∘ σ) ∘ e = (X ∘ mapEmb σ e) ∘ π := by
      ext i
      have hπ : mapEmb σ e (π i) = σ (e i) := by
        change (e2 (e2.symm ⟨σ (e i), hrange.subset (Set.mem_range_self i)⟩)).1 = σ (e i)
        rw [Equiv.apply_symm_apply]
      simp [Function.comp_apply, hπ]
    rw [hcomp_π, hsym π (X ∘ mapEmb σ e)]
  dsimp [sortedKernelTuple]
  rw [hraw_eq]
  exact Tuple.comp_perm_comp_sort_eq_comp_sort

/-- Under affine transformation `X i ↦ lam * X i + mu` with `0 ≤ lam ^ k` (`1 ≤ k`),
`sortedKernelTuple (heffernanKernel k)` scales by `lam ^ k` and is invariant to `mu`. -/
theorem sortedKernelTuple_heffernanKernel_affine_of_pow_nonneg {k n : ℕ} (hk : 1 ≤ k)
    {lam : ℝ} (hlam : 0 ≤ lam ^ k) (mu : ℝ) (X : Fin n → ℝ) :
    sortedKernelTuple (heffernanKernel k) (fun i ↦ lam * X i + mu) =
      fun r ↦ lam ^ k * sortedKernelTuple (heffernanKernel k) X r := by
  let raw : Fin (n.choose k) → ℝ := fun r ↦ heffernanKernel k (X ∘ orderEmbIndexEquiv k n r)
  have hraw_aff :
      (fun r ↦ heffernanKernel k ((fun i ↦ lam * X i + mu) ∘ orderEmbIndexEquiv k n r)) =
        fun r ↦ lam ^ k * raw r := by
    ext r
    exact heffernanKernel_affine hk lam mu (X ∘ orderEmbIndexEquiv k n r)
  dsimp [sortedKernelTuple]
  rw [hraw_aff]
  let σ := Tuple.sort raw
  have hmono : Monotone ((fun r ↦ lam ^ k * raw r) ∘ σ) := fun _ _ hab ↦
    mul_le_mul_of_nonneg_left (Tuple.monotone_sort raw hab) hlam
  exact (Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono).symm

/-- Serfling–Li **$LU$-statistic** applying a sorted-sample location functional
`L : (Fin (n.choose k) → ℝ) → ℝ` to the sorted $\binom{n}{k}$ evaluations of a degree-`k` kernel
`h` on a sample `X : Fin n → ℝ`. -/
def luStatistic {k n : ℕ} (L : (Fin (n.choose k) → ℝ) → ℝ) (h : (Fin k → ℝ) → ℝ)
    (X : Fin n → ℝ) : ℝ :=
  L (sortedKernelTuple h X)

lemma luStatistic_def {k n : ℕ} (L : (Fin (n.choose k) → ℝ) → ℝ) (h : (Fin k → ℝ) → ℝ)
    (X : Fin n → ℝ) :
    luStatistic L h X = L (sortedKernelTuple h X) := by rfl

/-- Sample permutation invariance of `luStatistic` for any symmetric kernel `h`. -/
theorem luStatistic_comp_perm {k n : ℕ} (L : (Fin (n.choose k) → ℝ) → ℝ)
    {h : (Fin k → ℝ) → ℝ} (hsym : IsSymmetricKernel h) (X : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    luStatistic L h (X ∘ σ) = luStatistic L h X := by
  rw [luStatistic_def, luStatistic_def, sortedKernelTuple_comp_perm hsym]

/-- The **weighted H–L `k`th central moment** estimator `WHLkm`, defined as `luStatistic` applied
with Heffernan's kernel `heffernanKernel k` and location functional `L`. -/
def whlCentralMoment (k : ℕ) {n : ℕ} (L : (Fin (n.choose k) → ℝ) → ℝ) (X : Fin n → ℝ) : ℝ :=
  luStatistic L (heffernanKernel k) X

lemma whlCentralMoment_def (k : ℕ) {n : ℕ} (L : (Fin (n.choose k) → ℝ) → ℝ) (X : Fin n → ℝ) :
    whlCentralMoment k L X = luStatistic L (heffernanKernel k) X := by rfl

/-- Concrete asymmetric `(ε₀, γ)`-trimmed mean functional `TM_{ε₀, γ}` on a sorted tuple
`Y : Fin m → ℝ`, averaging `1`-indexed entries `m * γ * ε₀ ≤ i ≤ m * (1 - ε₀)`. -/
def trimmedMeanFunctional (ε₀ γ : ℝ) {m : ℕ} (Y : Fin m → ℝ) : ℝ :=
  let window := Finset.univ.filter fun r : Fin m ↦
    (m : ℝ) * γ * ε₀ ≤ ((r : ℕ) + 1 : ℝ) ∧ ((r : ℕ) + 1 : ℝ) ≤ (m : ℝ) * (1 - ε₀)
  (window.card : ℝ)⁻¹ * ∑ r ∈ window, Y r

lemma trimmedMeanFunctional_def (ε₀ γ : ℝ) {m : ℕ} (Y : Fin m → ℝ) :
    trimmedMeanFunctional ε₀ γ Y =
      (let window := Finset.univ.filter fun r : Fin m ↦
        (m : ℝ) * γ * ε₀ ≤ ((r : ℕ) + 1 : ℝ) ∧ ((r : ℕ) + 1 : ℝ) ≤ (m : ℝ) * (1 - ε₀)
       (window.card : ℝ)⁻¹ * ∑ r ∈ window, Y r) := by rfl

/-- Linear homogeneity of `trimmedMeanFunctional` under scalar multiplication. -/
theorem trimmedMeanFunctional_const_mul (ε₀ γ c : ℝ) {m : ℕ} (Y : Fin m → ℝ) :
    trimmedMeanFunctional ε₀ γ (fun r ↦ c * Y r) = c * trimmedMeanFunctional ε₀ γ Y := by
  simp only [trimmedMeanFunctional_def, ← Finset.mul_sum]
  ring

/-- Nonnegativity preservation of `trimmedMeanFunctional` on nonnegative inputs. -/
theorem trimmedMeanFunctional_nonneg (ε₀ γ : ℝ) {m : ℕ} {Y : Fin m → ℝ}
    (hY : ∀ r, 0 ≤ Y r) :
    0 ≤ trimmedMeanFunctional ε₀ γ Y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ hY r)

/-- Serfling's **trimmed $U$-statistic central moment** (`WHLkm` specialized to
`trimmedMeanFunctional ε₀ γ`). -/
def trimmedUCentralMoment (k : ℕ) (ε₀ γ : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  whlCentralMoment k (trimmedMeanFunctional ε₀ γ) X

lemma trimmedUCentralMoment_def (k : ℕ) (ε₀ γ : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    trimmedUCentralMoment k ε₀ γ X = whlCentralMoment k (trimmedMeanFunctional ε₀ γ) X := by rfl

/-- At `ε₀ = 0`, `trimmedUCentralMoment k 0 γ X` recovers Heffernan's exact minimum-variance
unbiased $U$-statistic `empiricalUStat k (heffernanKernel k) X`. -/
theorem trimmedUCentralMoment_zero {k n : ℕ} (γ : ℝ) (X : Fin n → ℝ) :
    trimmedUCentralMoment k 0 γ X = empiricalUStat k (heffernanKernel k) X := by
  rw [trimmedUCentralMoment_def, whlCentralMoment_def, luStatistic_def, trimmedMeanFunctional_def]
  have hwin : (Finset.univ.filter fun r : Fin (n.choose k) ↦
      (n.choose k : ℝ) * γ * 0 ≤ ((r : ℕ) + 1 : ℝ) ∧
        ((r : ℕ) + 1 : ℝ) ≤ (n.choose k : ℝ) * (1 - 0)) = Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_zero, sub_zero, mul_one, iff_true]
    exact ⟨by positivity, by exact_mod_cast Nat.succ_le_of_lt r.2⟩
  dsimp only
  rw [hwin, Finset.card_univ, Fintype.card_fin, sum_sortedKernelTuple_eq, empiricalUStat_def]

/-- The **weighted H–L standardized `k`th central moment** `WHLskm`, dividing `whlCentralMoment k`
by `(whlCentralMoment 2) ^ (k / 2)`. -/
def whlStdCentralMoment (k : ℕ) {n : ℕ} (L₁ : (Fin (n.choose k) → ℝ) → ℝ)
    (L₂ : (Fin (n.choose 2) → ℝ) → ℝ) (X : Fin n → ℝ) : ℝ :=
  whlCentralMoment k L₁ X / (whlCentralMoment 2 L₂ X) ^ ((k : ℝ) / 2)

lemma whlStdCentralMoment_def (k : ℕ) {n : ℕ} (L₁ : (Fin (n.choose k) → ℝ) → ℝ)
    (L₂ : (Fin (n.choose 2) → ℝ) → ℝ) (X : Fin n → ℝ) :
    whlStdCentralMoment k L₁ L₂ X =
      whlCentralMoment k L₁ X / (whlCentralMoment 2 L₂ X) ^ ((k : ℝ) / 2) := by rfl

/-- Concrete trimmed standardized `k`th central moment using `trimmedMeanFunctional`. -/
def trimmedUStdCentralMoment (k : ℕ) (ε₁ γ₁ ε₂ γ₂ : ℝ) {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  whlStdCentralMoment k (trimmedMeanFunctional ε₁ γ₁) (trimmedMeanFunctional ε₂ γ₂) X

lemma trimmedUStdCentralMoment_def (k : ℕ) (ε₁ γ₁ ε₂ γ₂ : ℝ) {n : ℕ} (X : Fin n → ℝ) :
    trimmedUStdCentralMoment k ε₁ γ₁ ε₂ γ₂ X =
      whlStdCentralMoment k (trimmedMeanFunctional ε₁ γ₁) (trimmedMeanFunctional ε₂ γ₂) X := by rfl

end LUStatistics

/-! ### 3. Quasi-Mixture Slice Structure, Open-Interval Support, and Degree-`3` / Even-`k` -/

section QuasiMixtureStructure

/-- Set $T$ of ordered kernel-density pairs
$(\psi_k(Q(p_1), \dots, Q(p_k)),\, k! \prod_i f(Q(p_i)))$ over probability levels
$p_1, \dots, p_k \in (0, 1)$ with $Q(p_1) < \dots < Q(p_k)$. -/
def orderedKernelPairSet (k : ℕ) (Q f : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {pair | ∃ p : Fin k → ℝ, (∀ i, p i ∈ Set.Ioo 0 1) ∧ StrictMono (Q ∘ p) ∧
    pair = (heffernanKernel k (Q ∘ p), (k.factorial : ℝ) * ∏ i : Fin k, f (Q (p i)))}

lemma orderedKernelPairSet_def (k : ℕ) (Q f : ℝ → ℝ) :
    orderedKernelPairSet k Q f =
      {pair | ∃ p : Fin k → ℝ, (∀ i, p i ∈ Set.Ioo 0 1) ∧ StrictMono (Q ∘ p) ∧
        pair = (heffernanKernel k (Q ∘ p), (k.factorial : ℝ) * ∏ i : Fin k, f (Q (p i)))} := by rfl

/-- Span slice $T_\Delta \subseteq T$ (`1 ≤ k`) where $Q(p_1) - Q(p_k) = \Delta$. -/
def orderedKernelSliceSet {k : ℕ} (hk : 1 ≤ k) (Q f : ℝ → ℝ) (Δ : ℝ) : Set (ℝ × ℝ) :=
  {pair | ∃ p : Fin k → ℝ, (∀ i, p i ∈ Set.Ioo 0 1) ∧ StrictMono (Q ∘ p) ∧
    Q (p ⟨0, hk⟩) - Q (p ⟨k - 1, by omega⟩) = Δ ∧
    pair = (heffernanKernel k (Q ∘ p), (k.factorial : ℝ) * ∏ i : Fin k, f (Q (p i)))}

lemma orderedKernelSliceSet_def {k : ℕ} (hk : 1 ≤ k) (Q f : ℝ → ℝ) (Δ : ℝ) :
    orderedKernelSliceSet hk Q f Δ =
      {pair | ∃ p : Fin k → ℝ, (∀ i, p i ∈ Set.Ioo 0 1) ∧ StrictMono (Q ∘ p) ∧
        Q (p ⟨0, hk⟩) - Q (p ⟨k - 1, by omega⟩) = Δ ∧
        pair = (heffernanKernel k (Q ∘ p), (k.factorial : ℝ) * ∏ i : Fin k, f (Q (p i)))} := by
  rfl

lemma orderedKernelSliceSet_subset {k : ℕ} (hk : 1 ≤ k) (Q f : ℝ → ℝ) (Δ : ℝ) :
    orderedKernelSliceSet hk Q f Δ ⊆ orderedKernelPairSet k Q f := by
  rintro _ ⟨p, hp, hmono, _, rfl⟩
  exact ⟨p, hp, hmono, rfl⟩

/-- Formal/discrete component quasi-pdf $f_{\xi_\Delta}(\bar\Delta)$, summing
$k! \prod_i f(v_i)$ over all ordered value tuples $v$ in the $\Delta$-slice of $Q((0, 1))$ with
$\psi_k(v) = \bar\Delta$ (finite/summable on countable or discrete slices; for continuous laws, see
the conditional disintegration `orderedKernelSpanJointLaw` and
`centralMomentKernelLaw_eq_bind_condKernel`). -/
def quasiComponentDensity {k : ℕ} (hk : 1 ≤ k) (Q f : ℝ → ℝ) (Δ Δbar : ℝ) : ℝ :=
  ∑' v : {v : Fin k → ℝ | StrictMono v ∧ (∀ i, v i ∈ Q '' Set.Ioo 0 1) ∧
      v ⟨0, hk⟩ - v ⟨k - 1, by omega⟩ = Δ ∧ heffernanKernel k v = Δbar},
    (k.factorial : ℝ) * ∏ i : Fin k, f (v.1 i)

lemma quasiComponentDensity_def {k : ℕ} (hk : 1 ≤ k) (Q f : ℝ → ℝ) (Δ Δbar : ℝ) :
    quasiComponentDensity hk Q f Δ Δbar =
      ∑' v : {v : Fin k → ℝ | StrictMono v ∧ (∀ i, v i ∈ Q '' Set.Ioo 0 1) ∧
          v ⟨0, hk⟩ - v ⟨k - 1, by omega⟩ = Δ ∧ heffernanKernel k v = Δbar},
        (k.factorial : ℝ) * ∏ i : Fin k, f (v.1 i) := by rfl

/-- Quantile-form two-point boundary evaluation of `heffernanKernel k` (`2 ≤ k`, `1 ≤ i < k`). -/
theorem heffernanKernel_twoPoint_quantile {k i : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i) (hik : i < k)
    (Q : ℝ → ℝ) (p₁ pₖ : ℝ) :
    heffernanKernel k (fun m : Fin k ↦ if (m : ℕ) < i then Q p₁ else Q pₖ) =
      (-1 : ℝ) ^ (1 + i) * (k.choose i : ℝ)⁻¹ * (Q p₁ - Q pₖ) ^ k :=
  heffernanKernel_twoPoint_prefix hk hi hik (Q p₁) (Q pₖ)

/-- **Exact Open-Interval Support of $T_\Delta$ (`3 ≤ k`)**: for any quantile function
`Q : ℝ → ℝ` that is continuous on `(0, 1)`, whenever `p₁, pₖ ∈ (0, 1)` satisfy
`Q p₁ < Q pₖ` and `Q p₁ - Q pₖ = Δ` (`Δ < 0`), the first-coordinate projection (support of kernel
values) of `orderedKernelSliceSet` is the exact open interval
`Ioo (-(k.choose (heffernanModeIndex k))⁻¹ * (-Δ) ^ k) ((1 / k) * (-Δ) ^ k)`. -/
theorem fst_image_orderedKernelSliceSet_eq_Ioo {k : ℕ} (hk : 3 ≤ k) {Q : ℝ → ℝ} (f : ℝ → ℝ)
    (hQ_cont : ContinuousOn Q (Set.Ioo 0 1)) {Δ : ℝ}
    (hΔ_attain : ∃ p₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ pₖ ∈ Set.Ioo (0 : ℝ) 1,
      Q p₁ < Q pₖ ∧ Q p₁ - Q pₖ = Δ) :
    Prod.fst '' orderedKernelSliceSet (by omega : 1 ≤ k) Q f Δ =
      Set.Ioo (-((k.choose (heffernanModeIndex k) : ℝ)⁻¹) * (-Δ) ^ k) ((k : ℝ)⁻¹ * (-Δ) ^ k) := by
  rw [← heffernanLowerCoeff_def]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨p, _, hmono, hpΔ, rfl⟩, rfl⟩
    exact heffernanKernel_strictMono_mem_Ioo hk (Q ∘ p) hmono hpΔ
  · intro z hz
    rcases hΔ_attain with ⟨p₁, hp₁, pₖ, hpₖ, hQlt, hQΔ⟩
    have himg := image_heffernanKernel_strictMono_endpoints_eq_Ioo hk hQlt
    have hz_in : z ∈ Set.Ioo (heffernanLowerCoeff k * (Q pₖ - Q p₁) ^ k)
        ((k : ℝ)⁻¹ * (Q pₖ - Q p₁) ^ k) := by
      rwa [show Q pₖ - Q p₁ = -Δ by linarith]
    rw [← himg] at hz_in
    rcases hz_in with ⟨v, ⟨hv_mono, hv0, hvk⟩, rfl⟩
    have hseg_sub : Set.uIcc p₁ pₖ ⊆ Set.Ioo (0 : ℝ) 1 := by
      rintro u ⟨hu1, hu2⟩
      exact ⟨lt_of_lt_of_le (lt_min hp₁.1 hpₖ.1) hu1, lt_of_le_of_lt hu2 (max_lt hp₁.2 hpₖ.2)⟩
    have hQ_seg : ContinuousOn Q (Set.uIcc p₁ pₖ) := hQ_cont.mono hseg_sub
    have h_ivt : ∀ i : Fin k, ∃ u ∈ Set.Ioo (0 : ℝ) 1, Q u = v i := by
      intro i
      have hvi_ge : Q p₁ ≤ v i := by
        rw [← hv0]
        exact hv_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hvi_le : v i ≤ Q pₖ := by
        rw [← hvk]
        exact hv_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.2))
      rcases le_total p₁ pₖ with hle | hle
      · obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hle
          (by simpa [Set.uIcc_of_le hle] using hQ_seg) ⟨hvi_ge, hvi_le⟩
        exact ⟨u, hseg_sub (by simpa [Set.uIcc_of_le hle] using hu_mem), hu_eq⟩
      · obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc' hle
          (by simpa [Set.uIcc_of_ge hle] using hQ_seg) ⟨hvi_ge, hvi_le⟩
        exact ⟨u, hseg_sub (by simpa [Set.uIcc_of_ge hle] using hu_mem), hu_eq⟩
    choose p hp_mem hp_eq using h_ivt
    have hQp : Q ∘ p = v := funext hp_eq
    refine ⟨(heffernanKernel k v, (k.factorial : ℝ) * ∏ i : Fin k, f (Q (p i))),
      ⟨p, hp_mem, hQp.symm ▸ hv_mono, ?_, ?_⟩, rfl⟩
    · rw [hp_eq, hp_eq, hv0, hvk, hQΔ]
    · rw [hQp]

/-- Fiberwise summation identity for `quasiComponentDensity` over its support when the slice family
is summable (e.g., on discrete/finite-support slices; see
`tsum_quasiComponentDensity_eq_slice_sum_discrete_witness`). -/
theorem tsum_quasiComponentDensity_eq_slice_sum {k : ℕ} (hk : 1 ≤ k) (Q f : ℝ → ℝ) (Δ : ℝ)
    (hsum : Summable (fun v : {v : Fin k → ℝ | StrictMono v ∧ (∀ i, v i ∈ Q '' Set.Ioo 0 1) ∧
        v ⟨0, hk⟩ - v ⟨k - 1, by omega⟩ = Δ} ↦
      (k.factorial : ℝ) * ∏ i : Fin k, f (v.1 i))) :
    (∑' Δbar : ℝ, quasiComponentDensity hk Q f Δ Δbar) =
      ∑' v : {v : Fin k → ℝ | StrictMono v ∧ (∀ i, v i ∈ Q '' Set.Ioo 0 1) ∧
          v ⟨0, hk⟩ - v ⟨k - 1, by omega⟩ = Δ},
        (k.factorial : ℝ) * ∏ i : Fin k, f (v.1 i) := by
  let S := {v : Fin k → ℝ | StrictMono v ∧ (∀ i, v i ∈ Q '' Set.Ioo 0 1) ∧
    v ⟨0, hk⟩ - v ⟨k - 1, by omega⟩ = Δ}
  let g : S → ℝ := fun v ↦ (k.factorial : ℝ) * ∏ i : Fin k, f (v.1 i)
  let φ : S → ℝ := fun v ↦ heffernanKernel k v.1
  have hfib : (∑' Δbar : ℝ, ∑' v : φ ⁻¹' {Δbar}, g v.1) = ∑' v : S, g v := by
    apply HasSum.tsum_eq
    let eqv := Equiv.sigmaFiberEquiv φ
    exact (eqv.hasSum_iff.mpr hsum.hasSum).sigma fun _ ↦
      (hsum.comp_injective Subtype.val_injective).hasSum
  rw [← hfib]
  refine tsum_congr fun Δbar ↦ ?_
  dsimp [quasiComponentDensity, S, g, φ]
  let e : {v : S // v ∈ φ ⁻¹' {Δbar}} ≃
      {v : Fin k → ℝ | StrictMono v ∧ (∀ i, v i ∈ Q '' Set.Ioo 0 1) ∧
        v ⟨0, hk⟩ - v ⟨k - 1, by omega⟩ = Δ ∧ heffernanKernel k v = Δbar} :=
    { toFun := fun ⟨⟨v, hv1, hv2, hv3⟩, hv4⟩ ↦ ⟨v, hv1, hv2, hv3, hv4⟩
      invFun := fun ⟨v, hv1, hv2, hv3, hv4⟩ ↦ ⟨⟨v, hv1, hv2, hv3⟩, hv4⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }
  exact (Equiv.tsum_eq e (fun v ↦ (k.factorial : ℝ) * ∏ i : Fin k, f (v.1 i))).symm

/-- Non-vacuity discrete witness for `tsum_quasiComponentDensity_eq_slice_sum`: for the uniform
4-atom quantile function on `{0, 1, 2, 3}` at `k = 3` and `Δ = -3`, the slice sum is finite
(hence unconditionally summable) and both sides evaluate to `3 / 16`. -/
theorem tsum_quasiComponentDensity_eq_slice_sum_discrete_witness :
    let Q : ℝ → ℝ :=
      fun p ↦ if p < 1 / 4 then 0 else if p < 1 / 2 then 1 else if p < 3 / 4 then 2 else 3
    let f : ℝ → ℝ := fun x ↦ if x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 then 1 / 4 else 0
    (∑' Δbar : ℝ, quasiComponentDensity (by decide : 1 ≤ 3) Q f (-3) Δbar) = 3 / 16 ∧
      (∑' v : {v : Fin 3 → ℝ | StrictMono v ∧ (∀ i, v i ∈ Q '' Set.Ioo 0 1) ∧
          v ⟨0, by decide⟩ - v ⟨3 - 1, by decide⟩ = (-3 : ℝ)},
        ((3 : ℕ).factorial : ℝ) * ∏ i : Fin 3, f (v.1 i)) = 3 / 16 := by
  dsimp only
  let Q : ℝ → ℝ :=
    fun p ↦ if p < 1 / 4 then 0 else if p < 1 / 2 then 1 else if p < 3 / 4 then 2 else 3
  let f : ℝ → ℝ := fun x ↦ if x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 then 1 / 4 else 0
  have hQ_img : Q '' Set.Ioo 0 1 = ({0, 1, 2, 3} : Set ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff, Q]
    constructor
    · rintro ⟨p, _, rfl⟩
      split_ifs <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1 / 8, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨3 / 8, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨5 / 8, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      · exact ⟨7 / 8, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  let S := {v : Fin 3 → ℝ | StrictMono v ∧ (∀ i, v i ∈ Q '' Set.Ioo 0 1) ∧
    v ⟨0, by decide⟩ - v ⟨3 - 1, by decide⟩ = (-3 : ℝ)}
  have hS_eq : S = ({![(0 : ℝ), 1, 3], ![(0 : ℝ), 2, 3]} : Set (Fin 3 → ℝ)) := by
    ext v
    simp only [S, hQ_img, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hmono, hv_mem, hdiff⟩
      have h01 : v 0 < v 1 := hmono (by decide : (0 : Fin 3) < 1)
      have h12 : v 1 < v 2 := hmono (by decide : (1 : Fin 3) < 2)
      have hdiff' : v 0 - v 2 = -3 := hdiff
      have hv0 := hv_mem 0
      have hv1 := hv_mem 1
      have hv2 := hv_mem 2
      have hv0_eq : v 0 = 0 := by
        rcases hv0 with h | h | h | h <;> rcases hv2 with h' | h' | h' | h' <;> linarith
      have hv2_eq : v 2 = 3 := by linarith
      rw [hv0_eq] at h01
      rw [hv2_eq] at h12
      rcases hv1 with h1 | h1 | h1 | h1
      · linarith
      · left; ext i; fin_cases i <;> simp [hv0_eq, h1, hv2_eq]
      · right; ext i; fin_cases i <;> simp [hv0_eq, h1, hv2_eq]
      · linarith
    · rintro (rfl | rfl)
      · refine ⟨?_, fun i ↦ ?_, by norm_num⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        · fin_cases i <;> simp
      · refine ⟨?_, fun i ↦ ?_, by norm_num⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all; norm_num
        · fin_cases i <;> simp
  have hv1_mem : (![(0 : ℝ), 1, 3]) ∈ S := by rw [hS_eq]; simp
  have hv2_mem : (![(0 : ℝ), 2, 3]) ∈ S := by rw [hS_eq]; simp
  let e2 : Fin 2 ≃ S :=
    { toFun := fun i ↦ if i = 0 then ⟨![0, 1, 3], hv1_mem⟩ else ⟨![0, 2, 3], hv2_mem⟩
      invFun := fun v ↦ if v.1 1 = 1 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> norm_num
      right_inv := fun ⟨v, hv⟩ ↦ by
        have hv' : v ∈ ({![(0 : ℝ), 1, 3], ![(0 : ℝ), 2, 3]} : Set (Fin 3 → ℝ)) := hS_eq ▸ hv
        rcases hv' with rfl | rfl <;> norm_num }
  let g : S → ℝ := fun v ↦ ((3 : ℕ).factorial : ℝ) * ∏ i : Fin 3, f (v.1 i)
  have hsum : Summable g := (Equiv.summable_iff e2).mp (Summable.of_finite)
  have heq := tsum_quasiComponentDensity_eq_slice_sum (by decide : 1 ≤ 3) Q f (-3) hsum
  have hg0 : g (e2 0) = 3 / 32 := by
    simp only [g, e2, Fin.prod_univ_three, Nat.factorial_succ, Nat.factorial_zero, f]
    norm_num
  have hg1 : g (e2 1) = 3 / 32 := by
    simp only [g, e2, Fin.prod_univ_three, Nat.factorial_succ, Nat.factorial_zero, f]
    norm_num
  have hrhs : (∑' v : S, g v) = 3 / 16 := by
    rw [← e2.tsum_eq g, tsum_fintype, Fin.sum_univ_two, hg0, hg1]
    norm_num
  exact ⟨heq.trans hrhs, hrhs⟩

/-- Continuous counterpart of the slice-to-difference relation at `k = 2`: for any density `f` and
`Δ < 0`, integrating the ordered pair density `2 * f x₀ * f (x₀ - Δ)` (`x₁ = x₀ - Δ > x₀`) over
`x₀ : ℝ` recovers `2 * diffConvDensity f Δ`, the conditional pairwise-difference density
$f_{\Xi_\Delta}(\Delta)$ on `(-∞, 0)`. -/
theorem integral_two_ordered_density_eq_condDiff (f : ℝ → ℝ) {Δ : ℝ} (hΔ : Δ < 0) :
    ∫ x₀ : ℝ, (2 : ℝ) * (f x₀ * f (x₀ - Δ)) =
      if Δ < 0 then 2 * diffConvDensity f Δ else 0 := by
  rw [ite_eq_left_iff.mpr (fun h ↦ (h hΔ).elim), integral_const_mul, diffConvDensity_apply]

/-- The **ordered-simplex conditional law** `(μ^{\otimes k})[|{x | StrictMono x}]` on
`Fin k → ℝ`. -/
def orderedSimplexLaw (μ : Measure ℝ) (k : ℕ) : Measure (Fin k → ℝ) :=
  (Measure.pi fun _ : Fin k ↦ μ)[|{x : Fin k → ℝ | StrictMono x}]

lemma orderedSimplexLaw_def (μ : Measure ℝ) (k : ℕ) :
    orderedSimplexLaw μ k = (Measure.pi fun _ : Fin k ↦ μ)[|{x : Fin k → ℝ | StrictMono x}] := by
  rfl

/-- For any atomless probability measure `μ` on `ℝ`, `orderedSimplexLaw μ k` is a probability
measure. -/
scoped instance isProbabilityMeasure_orderedSimplexLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (k : ℕ) :
    IsProbabilityMeasure (orderedSimplexLaw μ k) := by
  rw [orderedSimplexLaw_def]
  have hpos : (Measure.pi fun _ : Fin k ↦ μ) {x : Fin k → ℝ | StrictMono x} ≠ 0 := by
    rw [measure_pi_strictMono_eq_inv_factorial]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  exact cond_isProbabilityMeasure hpos

/-- Joint distribution of `(x 0 - x (k - 1), heffernanKernel k x)` under the ordered-simplex
conditional law `orderedSimplexLaw μ k` (`1 ≤ k`), serving as the continuous measure-theoretic
counterpart of `orderedKernelPairSet` and `orderedKernelSliceSet` in Theorem `tfkumo`. -/
def orderedKernelSpanJointLaw {k : ℕ} (hk : 1 ≤ k) (μ : Measure ℝ) : Measure (ℝ × ℝ) :=
  (orderedSimplexLaw μ k).map
    (fun x : Fin k → ℝ ↦ (x ⟨0, hk⟩ - x ⟨k - 1, by omega⟩, heffernanKernel k x))

lemma orderedKernelSpanJointLaw_def {k : ℕ} (hk : 1 ≤ k) (μ : Measure ℝ) :
    orderedKernelSpanJointLaw hk μ = (orderedSimplexLaw μ k).map
      (fun x : Fin k → ℝ ↦ (x ⟨0, hk⟩ - x ⟨k - 1, by omega⟩, heffernanKernel k x)) := by rfl

/-- For any atomless probability measure `μ` on `ℝ` and `1 ≤ k`, `orderedKernelSpanJointLaw hk μ`
is a probability measure. -/
scoped instance isProbabilityMeasure_orderedKernelSpanJointLaw {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    IsProbabilityMeasure (orderedKernelSpanJointLaw hk μ) := by
  rw [orderedKernelSpanJointLaw_def]
  have hm : Measurable
      (fun x : Fin k → ℝ ↦ (x ⟨0, hk⟩ - x ⟨k - 1, by omega⟩, heffernanKernel k x)) :=
    ((continuous_apply ⟨0, hk⟩).sub (continuous_apply ⟨k - 1, by omega⟩)).measurable.prodMk
      (continuous_heffernanKernel k).measurable
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- The second marginal of `orderedKernelSpanJointLaw hk μ` equals `centralMomentKernelLaw μ k`. -/
theorem snd_orderedKernelSpanJointLaw {k : ℕ} (hk : 1 ≤ k) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (orderedKernelSpanJointLaw hk μ).snd = centralMomentKernelLaw μ k := by
  have hm : Measurable
      (fun x : Fin k → ℝ ↦ (x ⟨0, hk⟩ - x ⟨k - 1, by omega⟩, heffernanKernel k x)) :=
    ((continuous_apply ⟨0, hk⟩).sub (continuous_apply ⟨k - 1, by omega⟩)).measurable.prodMk
      (continuous_heffernanKernel k).measurable
  rw [orderedKernelSpanJointLaw_def, Measure.snd, Measure.map_map measurable_snd hm]
  exact map_cond_strictMono_heffernanKernel_eq μ k

/-- At `k = 2`, the first marginal of `orderedKernelSpanJointLaw` coincides with the
`{p : ℝ × ℝ | p.1 < p.2}`-conditioned pairwise-difference law `Ξ_Δ`. -/
theorem fst_orderedKernelSpanJointLaw_two (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (orderedKernelSpanJointLaw (by decide : 1 ≤ 2) μ).fst =
      ((μ.prod μ)[|{p : ℝ × ℝ | p.1 < p.2}]).map (fun p : ℝ × ℝ ↦ p.1 - p.2) := by
  have hm : Measurable
      (fun x : Fin 2 → ℝ ↦ (x ⟨0, by decide⟩ - x ⟨1, by decide⟩, heffernanKernel 2 x)) :=
    ((continuous_apply ⟨0, by decide⟩).sub (continuous_apply ⟨1, by decide⟩)).measurable.prodMk
      (continuous_heffernanKernel 2).measurable
  rw [orderedKernelSpanJointLaw_def, Measure.fst, Measure.map_map measurable_fst hm,
    orderedSimplexLaw_def]
  have hstrict : {x : Fin 2 → ℝ | StrictMono x} = {x : Fin 2 → ℝ | x 0 < x 1} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h; exact h (by decide)
    · intro h a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hmp : (Measure.pi fun _ : Fin 2 ↦ μ).map MeasurableEquiv.finTwoArrow = μ.prod μ :=
    (measurePreserving_finTwoArrow μ).map_eq
  have heqv : ((Measure.pi fun _ : Fin 2 ↦ μ)[|{x : Fin 2 → ℝ | x 0 < x 1}]).map
      MeasurableEquiv.finTwoArrow = (μ.prod μ)[|{p : ℝ × ℝ | p.1 < p.2}] := by
    have hpre : MeasurableEquiv.finTwoArrow ⁻¹' {p : ℝ × ℝ | p.1 < p.2} =
        {x : Fin 2 → ℝ | x 0 < x 1} := rfl
    have hmeas_lt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
      measurableSet_lt measurable_fst measurable_snd
    ext s hs
    rw [Measure.map_apply MeasurableEquiv.finTwoArrow.measurable hs,
      ProbabilityTheory.cond_apply
        (by rw [← hpre]; exact MeasurableEquiv.finTwoArrow.measurable hmeas_lt),
      ProbabilityTheory.cond_apply hmeas_lt, ← hmp,
      Measure.map_apply MeasurableEquiv.finTwoArrow.measurable hmeas_lt,
      Measure.map_apply MeasurableEquiv.finTwoArrow.measurable (hmeas_lt.inter hs),
      hpre, Set.preimage_inter, hpre]
  have hcomp :
      (Prod.fst ∘ fun x : Fin 2 → ℝ ↦ (x ⟨0, by decide⟩ - x ⟨1, by decide⟩, heffernanKernel 2 x)) =
        (fun p : ℝ × ℝ ↦ p.1 - p.2) ∘ MeasurableEquiv.finTwoArrow := by rfl
  rw [hstrict, hcomp, ← Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.measurable, heqv]

/-- **Continuous mixture disintegration of `centralMomentKernelLaw` (`tfkumo`)**: for every
atomless probability measure `μ` on `ℝ` and `1 ≤ k`, `centralMomentKernelLaw μ k` decomposes as the
mixture `ρ.fst.bind ρ.condKernel` of the conditional slice distributions `ρ.condKernel Δ` over the
span law `ρ.fst` (`ρ = orderedKernelSpanJointLaw hk μ`). -/
theorem centralMomentKernelLaw_eq_bind_condKernel {k : ℕ} (hk : 1 ≤ k) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    let ρ := orderedKernelSpanJointLaw hk μ
    centralMomentKernelLaw μ k = ρ.fst.bind ρ.condKernel := by
  dsimp only
  rw [← snd_orderedKernelSpanJointLaw hk μ]
  have hdis := Measure.disintegrate (orderedKernelSpanJointLaw hk μ)
    (orderedKernelSpanJointLaw hk μ).condKernel
  exact (congrArg Measure.snd hdis).symm.trans (Measure.snd_compProd _ _)

/-- **Almost-sure open-interval support of the continuous component laws (`3 ≤ k`)**: for every
atomless probability measure `μ` on `ℝ` and `3 ≤ k`, for `ρ.fst`-almost every span `Δ`, we have
`Δ < 0` and the conditional fiber distribution `ρ.condKernel Δ` assigns probability `1` to the
exact open interval `Ioo (-(k.choose (heffernanModeIndex k))⁻¹ * (-Δ) ^ k) ((1 / k) * (-Δ) ^ k)`. -/
theorem ae_condKernel_orderedKernelSpanJointLaw_mem_Ioo {k : ℕ} (hk : 3 ≤ k) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    let ρ := orderedKernelSpanJointLaw (by omega : 1 ≤ k) μ
    ∀ᵐ Δ ∂ρ.fst, Δ < 0 ∧
      ρ.condKernel Δ
        (Set.Ioo (-((k.choose (heffernanModeIndex k) : ℝ)⁻¹) * (-Δ) ^ k)
          ((k : ℝ)⁻¹ * (-Δ) ^ k)) = 1 := by
  dsimp only
  let ρ := orderedKernelSpanJointLaw (by omega : 1 ≤ k) μ
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 0 ∧
    p.2 ∈ Set.Ioo (-((k.choose (heffernanModeIndex k) : ℝ)⁻¹) * (-p.1) ^ k)
      ((k : ℝ)⁻¹ * (-p.1) ^ k)}
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.1 < 0} :=
      measurableSet_lt measurable_fst measurable_const
    have h2 : MeasurableSet {p : ℝ × ℝ |
        -((k.choose (heffernanModeIndex k) : ℝ)⁻¹) * (-p.1) ^ k < p.2} :=
      measurableSet_lt (measurable_const.mul ((measurable_fst.neg).pow_const k)) measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ | p.2 < (k : ℝ)⁻¹ * (-p.1) ^ k} :=
      measurableSet_lt measurable_snd (measurable_const.mul ((measurable_fst.neg).pow_const k))
    exact h1.inter (h2.inter h3)
  have hm : Measurable
      (fun x : Fin k → ℝ ↦ (x ⟨0, by omega⟩ - x ⟨k - 1, by omega⟩, heffernanKernel k x)) :=
    ((continuous_apply ⟨0, by omega⟩).sub (continuous_apply ⟨k - 1, by omega⟩)).measurable.prodMk
      (continuous_heffernanKernel k).measurable
  have hρ_Ec : ρ Eᶜ = 0 := by
    rw [show ρ = orderedKernelSpanJointLaw (by omega : 1 ≤ k) μ from rfl,
      orderedKernelSpanJointLaw_def, Measure.map_apply hm hE_meas.compl, orderedSimplexLaw_def,
      ProbabilityTheory.cond_apply (measurableSet_strictMono k)]
    have hempty : {x : Fin k → ℝ | StrictMono x} ∩
        ((fun x : Fin k → ℝ ↦
          (x ⟨0, by omega⟩ - x ⟨k - 1, by omega⟩, heffernanKernel k x)) ⁻¹' Eᶜ) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
        iff_false, not_and, Classical.not_not]
      intro hx_mono
      have hΔ_neg : x ⟨0, by omega⟩ - x ⟨k - 1, by omega⟩ < 0 := by
        have hlt : (⟨0, by omega⟩ : Fin k) < ⟨k - 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
        linarith [hx_mono hlt]
      have hmem := heffernanKernel_strictMono_mem_Ioo hk x hx_mono rfl
      rw [heffernanLowerCoeff_def] at hmem
      exact ⟨hΔ_neg, hmem⟩
    rw [hempty, measure_empty, mul_zero]
  have hfst_neg : ∀ᵐ Δ ∂ρ.fst, Δ < 0 := by
    rw [ae_iff]
    have hmeas0 : MeasurableSet {Δ : ℝ | ¬ Δ < 0} :=
      (measurableSet_lt measurable_id measurable_const).compl
    rw [Measure.fst, Measure.map_apply measurable_fst hmeas0]
    have hsub : Prod.fst ⁻¹' {Δ : ℝ | ¬ Δ < 0} ⊆ Eᶜ := fun p hp hpE ↦ hp hpE.1
    exact measure_mono_null hsub hρ_Ec
  have hae_Ec : ∀ᵐ Δ ∂ρ.fst, ρ.condKernel Δ (Prod.mk Δ ⁻¹' Eᶜ) = 0 := by
    have hlint : ∫⁻ Δ, ρ.condKernel Δ (Prod.mk Δ ⁻¹' Eᶜ) ∂ρ.fst = 0 := by
      change ∫⁻ Δ, ρ.condKernel Δ {y | (Δ, y) ∈ Eᶜ} ∂ρ.fst = 0
      rw [Measure.lintegral_condKernel_mem hE_meas.compl, hρ_Ec]
    exact (lintegral_eq_zero_iff
      (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hE_meas.compl)).mp hlint
  filter_upwards [hfst_neg, hae_Ec] with Δ hΔ hcond0
  refine ⟨hΔ, ?_⟩
  have hpre : Prod.mk Δ ⁻¹' Eᶜ =
      (Set.Ioo (-((k.choose (heffernanModeIndex k) : ℝ)⁻¹) * (-Δ) ^ k)
        ((k : ℝ)⁻¹ * (-Δ) ^ k))ᶜ := by
    ext Δbar
    simp [E, hΔ]
  rw [hpre] at hcond0
  have hIoo_meas : MeasurableSet
      (Set.Ioo (-((k.choose (heffernanModeIndex k) : ℝ)⁻¹) * (-Δ) ^ k)
        ((k : ℝ)⁻¹ * (-Δ) ^ k)) := measurableSet_Ioo
  have hadd := measure_add_measure_compl hIoo_meas (μ := ρ.condKernel Δ)
  rw [hcond0, add_zero, measure_univ] at hadd
  exact hadd

/-- **Even-degree left-vs-right span reciprocal inequality**: for every even `k ≥ 4` and `Δ ≠ 0`,
the left-side reciprocal span `(1 / 2) / (\binom{k}{2}^{-1} * Δ ^ k)` strictly exceeds the
right-side reciprocal span `(1 / 2) / ((1 / k) * Δ ^ k)`. -/
theorem even_span_reciprocal_gt {k : ℕ} (he : Even k) (hk : 4 ≤ k) {Δ : ℝ} (hΔ : Δ ≠ 0) :
    (1 / 2 : ℝ) / ((k : ℝ)⁻¹ * Δ ^ k) < (1 / 2 : ℝ) / ((k.choose 2 : ℝ)⁻¹ * Δ ^ k) := by
  have hpow_pos : 0 < Δ ^ k := he.pow_pos hΔ
  have hk_lt_ch2 : (k : ℝ) < (k.choose 2 : ℝ) := by
    have hch2 : (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) / 2 := by
      rw [Nat.choose_two_right]
      have hdiv : 2 ∣ k * (k - 1) := by
        rcases he with ⟨m, rfl⟩
        exact ⟨m * (m + m - 1), by ring⟩
      rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul, Nat.cast_ofNat]
    have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_r : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hch2, hk1_r]
    nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hch2_pos : (0 : ℝ) < (k.choose 2 : ℝ) := lt_trans hk_pos hk_lt_ch2
  have hinv_lt : (k.choose 2 : ℝ)⁻¹ < (k : ℝ)⁻¹ := inv_strictAnti₀ hk_pos hk_lt_ch2
  have hden_lt : (k.choose 2 : ℝ)⁻¹ * Δ ^ k < (k : ℝ)⁻¹ * Δ ^ k :=
    mul_lt_mul_of_pos_right hinv_lt hpow_pos
  have hden_pos : 0 < (k.choose 2 : ℝ)⁻¹ * Δ ^ k := mul_pos (inv_pos.mpr hch2_pos) hpow_pos
  exact div_lt_div_of_pos_left (by norm_num) hden_pos hden_lt

/-- **Strict middle-coordinate antitonicity of `heffernanKernel 3`**: for `x₀ < x₂`, the map
`t ↦ heffernanKernel 3 ![x₀, t, x₂]` is strictly decreasing on `[x₀, x₂]`. -/
theorem strictAntiOn_heffernanKernel_three_mid {x₀ x₂ : ℝ} (hlt : x₀ < x₂) :
    StrictAntiOn (fun t ↦ heffernanKernel 3 ![x₀, t, x₂]) (Set.Icc x₀ x₂) := by
  have hcont : ContinuousOn (fun t ↦ heffernanKernel 3 ![x₀, t, x₂]) (Set.Icc x₀ x₂) :=
    ((continuous_heffernanKernel 3).comp (continuous_pi fun i ↦ by
      fin_cases i <;> fun_prop)).continuousOn
  refine strictAntiOn_of_deriv_neg (convex_Icc x₀ x₂) hcont fun t ht ↦ ?_
  rw [interior_Icc] at ht
  let v : Fin 3 → ℝ := ![x₀, t, x₂]
  have hfn : (fun s ↦ heffernanKernel 3 ![x₀, s, x₂]) =
      fun s ↦ heffernanKernel 3 (Function.update v 1 s) := by
    ext s
    congr 1
    ext i
    fin_cases i <;> rfl
  have hd := hasDerivAt_heffernanKernel_three_mid v
  have hvt : v 1 = t := rfl
  rw [hfn, ← hvt, hd.deriv]
  have hb := (heffernanKernel_three_mid_deriv_bounds (x := v) ht.1.le ht.2.le).2.1
  have hneg : -(1 / 2 : ℝ) * (v 0 - v 2) ^ 2 < 0 := by
    have hsq_pos : 0 < (x₀ - x₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)
    change -(1 / 2 : ℝ) * (x₀ - x₂) ^ 2 < 0
    linarith
  exact lt_of_le_of_lt hb hneg

end QuasiMixtureStructure

/-! ### 4. Affine Equivariance of $\Xi_k$ and Location-Scale Invariance of `WHLskm` -/

section AffineAndStandardization

/-- **Affine equivariance of `centralMomentKernelLaw`**: for `1 ≤ k` and any probability measure
`μ` on `ℝ`, pushing `μ` forward by `x ↦ lam * x + m` pushes `centralMomentKernelLaw μ k` forward by
`z ↦ lam ^ k * z`. -/
theorem centralMomentKernelLaw_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ}
    (hk : 1 ≤ k) (lam m : ℝ) :
    centralMomentKernelLaw (μ.map fun x ↦ lam * x + m) k =
      (centralMomentKernelLaw μ k).map (fun z ↦ lam ^ k * z) := by
  have hm_ψ : Measurable (heffernanKernel k) := (continuous_heffernanKernel k).measurable
  rw [centralMomentKernelLaw_def, centralMomentKernelLaw_def,
    ← Measure.pi_map_pi (fun _ : Fin k ↦ (by fun_prop : AEMeasurable (fun x ↦ lam * x + m) μ)),
    Measure.map_map hm_ψ (by fun_prop),
    Measure.map_map (by fun_prop) hm_ψ]
  congr 1
  ext x
  exact heffernanKernel_affine hk lam m x

/-- **Location invariance of $\Xi_k$**: translating `μ` by `m` leaves `centralMomentKernelLaw μ k`
strictly unchanged (`1 ≤ k`). -/
@[simp]
theorem centralMomentKernelLaw_map_add_const (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ}
    (hk : 1 ≤ k) (m : ℝ) :
    centralMomentKernelLaw (μ.map fun x ↦ x + m) k = centralMomentKernelLaw μ k := by
  have h := centralMomentKernelLaw_map_affine μ hk 1 m
  simp only [one_mul, one_pow] at h
  simpa using h

/-- Positive-scale equivariance and location invariance of `whlCentralMoment` for positively
homogeneous location functionals (`1 ≤ k`, `0 ≤ lam`). -/
theorem whlCentralMoment_affine_nonneg {k n : ℕ} (hk : 1 ≤ k)
    {L : (Fin (n.choose k) → ℝ) → ℝ}
    (hL : ∀ c : ℝ, 0 ≤ c → ∀ Y, L (fun r ↦ c * Y r) = c * L Y)
    {lam : ℝ} (hlam : 0 ≤ lam) (mu : ℝ) (X : Fin n → ℝ) :
    whlCentralMoment k L (fun i ↦ lam * X i + mu) = lam ^ k * whlCentralMoment k L X := by
  rw [whlCentralMoment_def, whlCentralMoment_def, luStatistic_def, luStatistic_def,
    sortedKernelTuple_heffernanKernel_affine_of_pow_nonneg hk (pow_nonneg hlam k) mu X,
    hL (lam ^ k) (pow_nonneg hlam k)]

/-- **Location and positive-scale invariance of `whlStdCentralMoment`** (`WHLskm`) for positively
homogeneous location functionals (`2 ≤ k`, `0 < lam`, `0 ≤ whlCentralMoment 2 L₂ X`). -/
theorem whlStdCentralMoment_affine {k n : ℕ} (hk : 2 ≤ k)
    {L₁ : (Fin (n.choose k) → ℝ) → ℝ} {L₂ : (Fin (n.choose 2) → ℝ) → ℝ}
    (hL₁ : ∀ c : ℝ, 0 ≤ c → ∀ Y, L₁ (fun r ↦ c * Y r) = c * L₁ Y)
    (hL₂ : ∀ c : ℝ, 0 ≤ c → ∀ Y, L₂ (fun r ↦ c * Y r) = c * L₂ Y)
    {lam : ℝ} (hlam : 0 < lam) (mu : ℝ) {X : Fin n → ℝ}
    (hvar_nonneg : 0 ≤ whlCentralMoment 2 L₂ X) :
    whlStdCentralMoment k L₁ L₂ (fun i ↦ lam * X i + mu) = whlStdCentralMoment k L₁ L₂ X := by
  rw [whlStdCentralMoment_def, whlStdCentralMoment_def,
    whlCentralMoment_affine_nonneg (by omega) hL₁ hlam.le mu X,
    whlCentralMoment_affine_nonneg (by decide) hL₂ hlam.le mu X,
    Real.mul_rpow (pow_nonneg hlam.le 2) hvar_nonneg]
  have hpow : (lam ^ 2) ^ ((k : ℝ) / 2) = lam ^ k := by
    rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam.le,
      Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
  rw [hpow]
  exact mul_div_mul_left _ _ (pow_ne_zero k hlam.ne')

/-- **Unconditional location and positive-scale invariance of `trimmedUStdCentralMoment`**:
because `heffernanKernel 2` is everywhere nonnegative, `trimmedUStdCentralMoment` is invariant under
every positive affine transformation `X i ↦ lam * X i + mu` (`0 < lam`, `2 ≤ k`) without any
auxiliary nonnegativity assumption on the sample. -/
theorem trimmedUStdCentralMoment_affine {k n : ℕ} (hk : 2 ≤ k)
    (ε₁ γ₁ ε₂ γ₂ : ℝ) {lam : ℝ} (hlam : 0 < lam) (mu : ℝ) (X : Fin n → ℝ) :
    trimmedUStdCentralMoment k ε₁ γ₁ ε₂ γ₂ (fun i ↦ lam * X i + mu) =
      trimmedUStdCentralMoment k ε₁ γ₁ ε₂ γ₂ X := by
  rw [trimmedUStdCentralMoment_def, trimmedUStdCentralMoment_def]
  refine whlStdCentralMoment_affine hk
    (fun c _ Y ↦ trimmedMeanFunctional_const_mul ε₁ γ₁ c Y)
    (fun c _ Y ↦ trimmedMeanFunctional_const_mul ε₂ γ₂ c Y) hlam mu ?_
  rw [whlCentralMoment_def, luStatistic_def]
  refine trimmedMeanFunctional_nonneg ε₂ γ₂ fun r ↦ ?_
  dsimp [sortedKernelTuple]
  rw [heffernanKernel_two]
  positivity

end AffineAndStandardization

/-! ### 5. Concrete Intended-Domain Instantiations on `expMeasure 1` -/

section ExponentialWitnesses

/-- On the asymmetric unimodal law `expMeasure 1`, conditioning `(expMeasure 1)^{\otimes k}` on the
strictly increasing simplex `{x : Fin k → ℝ | StrictMono x}` yields `centralMomentKernelLaw`
exactly. -/
theorem map_cond_strictMono_heffernanKernel_expMeasure_one (k : ℕ) :
    (((Measure.pi fun _ : Fin k ↦ expMeasure 1)[|{x : Fin k → ℝ | StrictMono x}]).map
        (heffernanKernel k)) = centralMomentKernelLaw (expMeasure 1) k := by
  have : IsProbabilityMeasure (expMeasure 1) :=
    isUnimodalMeasure_expMeasure_one.isProbabilityMeasure
  have : NullSingletonClass (expMeasure 1) := isUnimodalMeasure_expMeasure_one.nullSingletonClass
  exact map_cond_strictMono_heffernanKernel_eq (expMeasure 1) k

/-- On `expMeasure 1`, for every `3 ≤ k` and every span `Δ < 0`, the first-coordinate image of the
ordered quantile-density slice `orderedKernelSliceSet` equals the open interval
`Ioo (-(k.choose (heffernanModeIndex k))⁻¹ * (-Δ) ^ k) ((1 / k) * (-Δ) ^ k)` unconditionally. -/
theorem fst_image_orderedKernelSliceSet_expMeasure_one {k : ℕ} (hk : 3 ≤ k) {Δ : ℝ}
    (hΔ : Δ < 0) :
    Prod.fst '' orderedKernelSliceSet (by omega : 1 ≤ k)
        (expMeasure 1).quantile (exponentialPDFReal 1) Δ =
      Set.Ioo (-((k.choose (heffernanModeIndex k) : ℝ)⁻¹) * (-Δ) ^ k) ((k : ℝ)⁻¹ * (-Δ) ^ k) := by
  have hcont : ContinuousOn (expMeasure 1).quantile (Set.Ioo 0 1) := by
    have hc : ContinuousOn (fun u : ℝ ↦ -Real.log (1 - u) / (1 : ℝ)) (Set.Ioo 0 1) :=
      ((ContinuousOn.log (s := Set.Ioo (0 : ℝ) 1) (continuousOn_const.sub continuousOn_id)
        fun u hu ↦ sub_ne_zero.mpr hu.2.ne').neg).div_const 1
    exact hc.congr fun u hu ↦ TauCeti.Probability.quantile_expMeasure one_pos hu
  refine fst_image_orderedKernelSliceSet_eq_Ioo hk (exponentialPDFReal 1) hcont ?_
  let p₁ : ℝ := 1 / 2
  let pₖ : ℝ := 1 - (1 / 2) * Real.exp Δ
  have hexp_pos : 0 < Real.exp Δ := Real.exp_pos Δ
  have hexp_lt1 : Real.exp Δ < 1 := Real.exp_lt_one_iff.mpr hΔ
  have hp₁ : p₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpₖ : pₖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [pₖ]; linarith, by dsimp [pₖ]; linarith⟩
  have hQ₁ : (expMeasure 1).quantile p₁ = -Real.log (1 / 2) := by
    rw [TauCeti.Probability.quantile_expMeasure one_pos hp₁]
    dsimp [p₁]; norm_num
  have hQₖ : (expMeasure 1).quantile pₖ = -Real.log (1 / 2) - Δ := by
    rw [TauCeti.Probability.quantile_expMeasure one_pos hpₖ]
    have hsub : 1 - pₖ = (1 / 2 : ℝ) * Real.exp Δ := by dsimp [pₖ]; ring
    rw [hsub, div_one, Real.log_mul (by norm_num) hexp_pos.ne', Real.log_exp]
    ring
  exact ⟨p₁, hp₁, pₖ, hpₖ, by linarith, by linarith⟩

end ExponentialWitnesses

end Papers.arxiv_2403_14570

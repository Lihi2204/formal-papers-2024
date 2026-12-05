module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2403_16328.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Multi-Sample Kernel Location Setup and Hájek Projection Identity

This module formalizes the multi-sample kernel-based location test framework of Section 3 of
`arXiv:2403.16328`, the null location shift model,
group-mean kernel rank expectations, and the algebraic Hoeffding / Hájek decomposition identity
separating the centered group-mean rank vectors into linear Hájek terms and degenerate U-statistic
remainders under standard Lean axioms.

## Main declarations

* `MultiSampleSpace`, `multiSampleMeasure`: canonical independent multi-sample product space and
  probability measure for `K` groups of sizes `nk k` in `EuclideanSpace ℝ (Fin p)`.
* `IsAntisymmetricKernel`, `empRankVec`, `groupMeanRankVec`, `multiSampleStat`,
  `centeredMultiSampleStat`, `NullLocationHyp`, `shiftedMeasure`: kernel-based multi-sample
  location test definitions, plus `integral_groupMeanRankVec` and
  `integral_groupMeanRankVec_eq_zero_of_eq`.
* `pairKernelMean`, `centeredKernel`, `condKernelLeft`, `condKernelRight`, `degenerateKernel`,
  `hajekTerm`, `uStatRemainder`: Hoeffding / Hájek decomposition components, antisymmetry swap
  identities, `uStatRemainder_self_eq_zero`, and `groupMeanRankVec_sub_expectation_eq`.

## Source correspondence

Formalizes Section `\label{sec:multisample}` (`R_p`, `R̄_{p,k}`, `S_{n,p}`) and the
algebraic Hoeffding / Hájek decomposition in the proof of `\label{thm:1}` from `arXiv:2403.16328`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16328

/-! ### 1. Multi-Sample Product Space and Test Statistic Definitions -/

section MultiSampleSetup

/-- Independent multi-sample observation space for `K` groups of sizes `nk : Fin K → ℕ` in
`EuclideanSpace ℝ (Fin p)`. -/
abbrev MultiSampleSpace (p K : ℕ) (nk : Fin K → ℕ) : Type :=
  (k : Fin K) → Fin (nk k) → EuclideanSpace ℝ (Fin p)

/-- Canonical independent product probability measure on `MultiSampleSpace p K nk` with group `k`
distributed i.i.d. according to `ν k`. -/
def multiSampleMeasure {p K : ℕ} (nk : Fin K → ℕ)
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))) : Measure (MultiSampleSpace p K nk) :=
  Measure.pi fun k : Fin K ↦ Measure.pi fun _ : Fin (nk k) ↦ ν k

/-- Definitional unfolding of `multiSampleMeasure`. -/
theorem multiSampleMeasure_def {p K : ℕ} (nk : Fin K → ℕ)
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))) :
    multiSampleMeasure nk ν = Measure.pi fun k : Fin K ↦ Measure.pi fun _ : Fin (nk k) ↦ ν k :=
  by rfl

/-- Probability measure instance for `multiSampleMeasure nk ν`. -/
instance isProbabilityMeasure_multiSampleMeasure {p K : ℕ} (nk : Fin K → ℕ)
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))) [∀ k, IsProbabilityMeasure (ν k)] :
    IsProbabilityMeasure (multiSampleMeasure nk ν) := by
  rw [multiSampleMeasure_def]
  infer_instance

/-- Antisymmetry condition `h x y = -h y x` for a vector-valued two-sample kernel `h`. -/
def IsAntisymmetricKernel {E : Type*} [Neg E] (h : E → E → E) : Prop :=
  ∀ x y, h x y = -h y x

/-- Definitional unfolding of `IsAntisymmetricKernel`. -/
theorem isAntisymmetricKernel_def {E : Type*} [Neg E] (h : E → E → E) :
    IsAntisymmetricKernel h ↔ ∀ x y, h x y = -h y x := by
  rfl

/-- An antisymmetric kernel into a real vector space vanishes on the diagonal. -/
theorem IsAntisymmetricKernel.self_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → E → E} (hh : IsAntisymmetricKernel h) (x : E) : h x x = 0 := by
  have h1 : h x x = -h x x := hh x x
  have h2 : (2 : ℝ) • h x x = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [h1]
    exact add_neg_cancel (h x x)
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Empirical kernel rank vector `R_p(y) = N⁻¹ • ∑ k, ∑ i, h y (Y k i)` evaluated at `y`. -/
def empRankVec {p K : ℕ} (nk : Fin K → ℕ)
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Y : MultiSampleSpace p K nk) (y : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  ((∑ k : Fin K, nk k : ℕ) : ℝ)⁻¹ • ∑ k : Fin K, ∑ i : Fin (nk k), h y (Y k i)

/-- Group mean kernel rank vector `R̄_{p,k} = (nk k)⁻¹ • ∑ i, R_p(Y k i)`. -/
def groupMeanRankVec {p K : ℕ} (nk : Fin K → ℕ)
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Y : MultiSampleSpace p K nk) (k : Fin K) : EuclideanSpace ℝ (Fin p) :=
  (nk k : ℝ)⁻¹ • ∑ i : Fin (nk k), empRankVec nk h Y (Y k i)

/-- Multi-sample kernel location test statistic `S_{n,p} = ∑ k, nk k * ‖R̄_{p,k}‖²`. -/
def multiSampleStat {p K : ℕ} (nk : Fin K → ℕ)
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Y : MultiSampleSpace p K nk) : ℝ :=
  ∑ k : Fin K, (nk k : ℝ) * ‖groupMeanRankVec nk h Y k‖ ^ 2

/-- Centered multi-sample quadratic statistic `∑ k, nk k * ‖R̄_{p,k} - E[R̄_{p,k}]‖²`. -/
def centeredMultiSampleStat {p K : ℕ} (nk : Fin K → ℕ)
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Y : MultiSampleSpace p K nk) : ℝ :=
  ∑ k : Fin K, (nk k : ℝ) *
    ‖groupMeanRankVec nk h Y k -
      ∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)‖ ^ 2

/-- Definitional unfolding of `empRankVec`. -/
theorem empRankVec_def {p K : ℕ} (nk : Fin K → ℕ)
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Y : MultiSampleSpace p K nk) (y : EuclideanSpace ℝ (Fin p)) :
    empRankVec nk h Y y =
      ((∑ k : Fin K, nk k : ℕ) : ℝ)⁻¹ • ∑ k : Fin K, ∑ i : Fin (nk k), h y (Y k i) := by
  rfl

/-- Definitional unfolding of `groupMeanRankVec`. -/
theorem groupMeanRankVec_def {p K : ℕ} (nk : Fin K → ℕ)
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Y : MultiSampleSpace p K nk) (k : Fin K) :
    groupMeanRankVec nk h Y k =
      (nk k : ℝ)⁻¹ • ∑ i : Fin (nk k), empRankVec nk h Y (Y k i) := by
  rfl

/-- Definitional unfolding of `multiSampleStat`. -/
theorem multiSampleStat_def {p K : ℕ} (nk : Fin K → ℕ)
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Y : MultiSampleSpace p K nk) :
    multiSampleStat nk h Y = ∑ k : Fin K, (nk k : ℝ) * ‖groupMeanRankVec nk h Y k‖ ^ 2 := by
  rfl

/-- Definitional unfolding of `centeredMultiSampleStat`. -/
theorem centeredMultiSampleStat_def {p K : ℕ} (nk : Fin K → ℕ)
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Y : MultiSampleSpace p K nk) :
    centeredMultiSampleStat nk ν h Y = ∑ k : Fin K, (nk k : ℝ) *
      ‖groupMeanRankVec nk h Y k -
        ∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)‖ ^ 2 := by
  rfl

/-- Null location hypothesis `H₀ : a₁ = a₂ = ... = a_K`. -/
def NullLocationHyp {p K : ℕ} (_ν₀ : Measure (EuclideanSpace ℝ (Fin p)))
    (a : Fin K → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ k₁ k₂, a k₁ = a k₂

/-- Definitional unfolding of `NullLocationHyp`. -/
theorem nullLocationHyp_def {p K : ℕ} (ν₀ : Measure (EuclideanSpace ℝ (Fin p)))
    (a : Fin K → EuclideanSpace ℝ (Fin p)) :
    NullLocationHyp ν₀ a ↔ ∀ k₁ k₂, a k₁ = a k₂ := by
  rfl

/-- Shifted measure obtained by translating `ν₀` by vector `a`. -/
def shiftedMeasure {E : Type*} [Add E] [MeasurableSpace E] (ν₀ : Measure E) (a : E) :
    Measure E :=
  ν₀.map (· + a)

/-- Definitional unfolding of `shiftedMeasure`. -/
theorem shiftedMeasure_def {E : Type*} [Add E] [MeasurableSpace E] (ν₀ : Measure E) (a : E) :
    shiftedMeasure ν₀ a = ν₀.map (· + a) := by
  rfl

/-- Probability measure instance for `shiftedMeasure ν₀ a`. -/
instance isProbabilityMeasure_shiftedMeasure {E : Type*} [Add E] [TopologicalSpace E]
    [ContinuousAdd E] [MeasurableSpace E] [BorelSpace E]
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (a : E) :
    IsProbabilityMeasure (shiftedMeasure ν₀ a) := by
  rw [shiftedMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (continuous_id.add continuous_const).aemeasurable).mpr
    inferInstance

/-- Under `NullLocationHyp ν₀ a`, all shifted group measures `shiftedMeasure ν₀ (a k)` coincide. -/
theorem NullLocationHyp.shiftedMeasure_eq {p K : ℕ} {ν₀ : Measure (EuclideanSpace ℝ (Fin p))}
    {a : Fin K → EuclideanSpace ℝ (Fin p)} (ha : NullLocationHyp ν₀ a) (k₁ k₂ : Fin K) :
    shiftedMeasure ν₀ (a k₁) = shiftedMeasure ν₀ (a k₂) := by
  rw [shiftedMeasure_def, shiftedMeasure_def, ha k₁ k₂]

/-! ### 2. Product-Space Independence and Expectation Identities -/

/-- Coordinate evaluation `(Y ↦ Y k i)` on `MultiSampleSpace p K nk` is measure-preserving onto
`ν k`. -/
theorem measurePreserving_eval_sample {p K : ℕ} {nk : Fin K → ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    (k : Fin K) (i : Fin (nk k)) :
    MeasurePreserving (fun Y : MultiSampleSpace p K nk ↦ Y k i) (multiSampleMeasure nk ν) (ν k) :=
  (measurePreserving_eval (fun _ : Fin (nk k) ↦ ν k) i).comp
    (measurePreserving_eval (fun r : Fin K ↦ Measure.pi fun _ : Fin (nk r) ↦ ν r) k)

/-- Uncurrying `MultiSampleSpace p K nk` to a flat `Σ k, Fin (nk k)`-indexed product space is
measure-preserving. -/
theorem measurePreserving_uncurry_multiSample {p K : ℕ} {nk : Fin K → ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)] :
    MeasurePreserving
      (MeasurableEquiv.piCurry (fun (k : Fin K) (_ : Fin (nk k)) ↦ EuclideanSpace ℝ (Fin p))).symm
      (multiSampleMeasure nk ν)
      (Measure.pi fun idx : Σ k : Fin K, Fin (nk k) ↦ ν idx.1) := by
  let e : MultiSampleSpace p K nk ≃ᵐ
      ((idx : Σ k : Fin K, Fin (nk k)) → EuclideanSpace ℝ (Fin p)) :=
    (MeasurableEquiv.piCurry (fun (k : Fin K) (_ : Fin (nk k)) ↦ EuclideanSpace ℝ (Fin p))).symm
  refine ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [e.measurableEmbedding.map_apply]
  have hpre : e ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun k : Fin K ↦ Set.univ.pi fun i : Fin (nk k) ↦ s ⟨k, i⟩ := by
    ext Y
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, e,
      MeasurableEquiv.coe_piCurry_symm, Sigma.uncurry]
    exact ⟨fun h k i ↦ h ⟨k, i⟩, fun h ⟨k, i⟩ ↦ h k i⟩
  rw [hpre, multiSampleMeasure_def, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_sigma' fun k i ↦ ν k (s ⟨k, i⟩)).symm

/-- Mutual independence of all observations `Y k i` under `multiSampleMeasure nk ν`. -/
theorem iIndepFun_multiSample {p K : ℕ} {nk : Fin K → ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)] :
    iIndepFun (fun idx : Σ k : Fin K, Fin (nk k) ↦ fun Y : MultiSampleSpace p K nk ↦
        Y idx.1 idx.2)
      (multiSampleMeasure nk ν) := by
  have hm : ∀ idx : Σ k : Fin K, Fin (nk k),
      AEMeasurable (fun Y : MultiSampleSpace p K nk ↦ Y idx.1 idx.2)
        (multiSampleMeasure nk ν) := fun idx ↦
    (measurePreserving_eval_sample (nk := nk) (ν := ν) idx.1 idx.2).measurable.aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  have hfun : (fun Y : MultiSampleSpace p K nk ↦ fun idx : Σ k, Fin (nk k) ↦ Y idx.1 idx.2) =
      ⇑(MeasurableEquiv.piCurry
        (fun (k : Fin K) (_ : Fin (nk k)) ↦ EuclideanSpace ℝ (Fin p))).symm := rfl
  rw [hfun, (measurePreserving_uncurry_multiSample (nk := nk) (ν := ν)).map_eq]
  congr with idx
  rw [(measurePreserving_eval_sample (nk := nk) (ν := ν) idx.1 idx.2).map_eq]

/-- Any two distinct observation indices `idx₁ ≠ idx₂` project to the product measure
`(ν idx₁.1).prod (ν idx₂.1)`. -/
theorem measurePreserving_pair_sample {p K : ℕ} {nk : Fin K → ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {idx₁ idx₂ : Σ k : Fin K, Fin (nk k)} (hne : idx₁ ≠ idx₂) :
    MeasurePreserving (fun Y : MultiSampleSpace p K nk ↦ (Y idx₁.1 idx₁.2, Y idx₂.1 idx₂.2))
      (multiSampleMeasure nk ν) ((ν idx₁.1).prod (ν idx₂.1)) := by
  have hind : IndepFun (fun Y : MultiSampleSpace p K nk ↦ Y idx₁.1 idx₁.2)
      (fun Y : MultiSampleSpace p K nk ↦ Y idx₂.1 idx₂.2) (multiSampleMeasure nk ν) :=
    (iIndepFun_multiSample (nk := nk) (ν := ν)).indepFun hne
  have hmp1 := measurePreserving_eval_sample (nk := nk) (ν := ν) idx₁.1 idx₁.2
  have hmp2 := measurePreserving_eval_sample (nk := nk) (ν := ν) idx₂.1 idx₂.2
  refine ⟨hmp1.measurable.prodMk hmp2.measurable, ?_⟩
  rw [hind.map_prod_eq_prod_map_map hmp1.measurable.aemeasurable hmp2.measurable.aemeasurable,
    hmp1.map_eq, hmp2.map_eq]

private lemma integrable_kernel_sample {p K : ℕ} {nk : Fin K → ℕ}
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_int : ∀ k l, Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) (k l : Fin K) (i : Fin (nk k)) (j : Fin (nk l)) :
    Integrable (fun Y : MultiSampleSpace p K nk ↦ h (Y k i) (Y l j)) (multiSampleMeasure nk ν) ∧
      ∫ Y : MultiSampleSpace p K nk, h (Y k i) (Y l j) ∂(multiSampleMeasure nk ν) =
        if (⟨k, i⟩ : Σ r, Fin (nk r)) = ⟨l, j⟩ then 0
        else ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p), h z.1 z.2
          ∂((ν k).prod (ν l)) := by
  by_cases hEq : (⟨k, i⟩ : Σ r, Fin (nk r)) = ⟨l, j⟩
  · have hkl : k = l := congrArg Sigma.fst hEq
    subst hkl
    have hij : i = j := by simpa using hEq
    subst hij
    have h0 : (fun Y : MultiSampleSpace p K nk ↦ h (Y k i) (Y k i)) = 0 := by
      ext Y r; simp [hh_anti.self_eq_zero (Y k i)]
    simp [h0]
  · have hmp := measurePreserving_pair_sample (nk := nk) (ν := ν) hEq
    have hint : Integrable (fun Y : MultiSampleSpace p K nk ↦ h (Y k i) (Y l j))
        (multiSampleMeasure nk ν) :=
      hmp.integrable_comp_of_integrable (hh_int k l)
    have heq : ∫ Y, h (Y k i) (Y l j) ∂(multiSampleMeasure nk ν) =
        ∫ z, h z.1 z.2 ∂((ν k).prod (ν l)) := by
      have hm := (hh_int k l).aestronglyMeasurable
      rw [← hmp.map_eq] at hm ⊢
      exact (integral_map hmp.measurable.aemeasurable hm).symm
    simp [hEq, hint, heq]

/-- Integral of an antisymmetric map over `μ.prod μ` vanishes identically. -/
theorem integral_antisymm_self_prod {p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure μ]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → E}
    (hh_anti : ∀ x y, h x y = -h y x) :
    ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p), h z.1 z.2 ∂(μ.prod μ) = 0 := by
  let f : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → E := fun z ↦ h z.1 z.2
  have hswap : ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p), f z.swap ∂(μ.prod μ) =
      ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p), f z ∂(μ.prod μ) :=
    integral_prod_swap f
  have hneg : ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p), f z.swap ∂(μ.prod μ) =
      -∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p), f z ∂(μ.prod μ) := by
    rw [show (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ f z.swap) =
        fun z ↦ -f z from funext fun z ↦ hh_anti z.2 z.1, integral_neg]
  rw [hswap] at hneg
  have h2 : (2 : ℝ) • ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p), f z ∂(μ.prod μ) =
      0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [hneg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Expectation of the group mean rank vector `R̄_{p,k}` under `multiSampleMeasure nk ν`. -/
theorem integral_groupMeanRankVec {p K : ℕ} {nk : Fin K → ℕ} (hnk : ∀ k, 0 < nk k)
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_int : ∀ k l, Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) (k : Fin K) :
    ∫ Y, groupMeanRankVec nk h Y k ∂(multiSampleMeasure nk ν) =
      ((∑ l : Fin K, nk l : ℕ) : ℝ)⁻¹ •
        ∑ l : Fin K, (nk l : ℝ) •
          ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p), h z.1 z.2
            ∂((ν k).prod (ν l)) := by
  let N : ℝ := ((∑ l : Fin K, nk l : ℕ) : ℝ)
  have hsum_int : ∀ i : Fin (nk k),
      Integrable (fun Y : MultiSampleSpace p K nk ↦ empRankVec nk h Y (Y k i))
        (multiSampleMeasure nk ν) := fun i ↦ by
    simp only [empRankVec_def]
    exact (integrable_finsetSum (Finset.univ : Finset (Fin K)) fun l _ ↦
      integrable_finsetSum (Finset.univ : Finset (Fin (nk l))) fun j _ ↦
        (integrable_kernel_sample hh_int hh_anti k l i j).1).smul N⁻¹
  have hinner : ∀ i : Fin (nk k),
      ∫ Y : MultiSampleSpace p K nk, empRankVec nk h Y (Y k i) ∂(multiSampleMeasure nk ν) =
        N⁻¹ • ∑ l : Fin K, (nk l : ℝ) •
          ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p), h z.1 z.2
            ∂((ν k).prod (ν l)) := by
    intro i
    simp only [empRankVec_def]
    rw [integral_smul (μ := multiSampleMeasure nk ν) N⁻¹ _,
      integral_finsetSum (Finset.univ : Finset (Fin K)) fun l _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          (integrable_kernel_sample hh_int hh_anti k l i j).1]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrable_kernel_sample hh_int hh_anti k l i j).1]
    by_cases hlk : l = k
    · subst hlk
      have hself := integral_antisymm_self_prod (ν l) hh_anti
      rw [hself, smul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [(integrable_kernel_sample hh_int hh_anti l l i j).2]
      split_ifs <;> simp [hself]
    · have heach : ∀ j : Fin (nk l),
          ∫ Y, h (Y k i) (Y l j) ∂(multiSampleMeasure nk ν) =
            ∫ z, h z.1 z.2 ∂((ν k).prod (ν l)) := fun j ↦ by
        rw [(integrable_kernel_sample hh_int hh_anti k l i j).2]
        have hne : (⟨k, i⟩ : Σ r, Fin (nk r)) ≠ ⟨l, j⟩ := fun hEq ↦
          hlk (congrArg Sigma.fst hEq).symm
        simp [hne]
      simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [groupMeanRankVec_def]
  rw [integral_smul (μ := multiSampleMeasure nk ν) (nk k : ℝ)⁻¹ _,
    integral_finsetSum _ fun i _ ↦ hsum_int i]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hnk_ne : (nk k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hnk k).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hnk_ne, one_mul]

/-- Under equality of all group distributions `∀ k l, ν k = ν l`, the expectation of every group
mean rank vector `R̄_{p,k}` vanishes identically. -/
theorem integral_groupMeanRankVec_eq_zero_of_eq {p K : ℕ} {nk : Fin K → ℕ}
    (hnk : ∀ k, 0 < nk k) {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))}
    [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_int : ∀ k l, Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) (h_eq : ∀ k l, ν k = ν l) (k : Fin K) :
    ∫ Y, groupMeanRankVec nk h Y k ∂(multiSampleMeasure nk ν) = 0 := by
  rw [integral_groupMeanRankVec hnk hh_int hh_anti k]
  refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun l _ ↦ ?_))
  rw [h_eq k l, integral_antisymm_self_prod (ν l) hh_anti, smul_zero]

/-- Under `NullLocationHyp ν₀ a`, `centeredMultiSampleStat` coincides identically with
`multiSampleStat`. -/
theorem centeredMultiSampleStat_eq_multiSampleStat_of_null {p K : ℕ} {nk : Fin K → ℕ}
    (hnk : ∀ k, 0 < nk k) {ν₀ : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure ν₀]
    {a : Fin K → EuclideanSpace ℝ (Fin p)} (ha : NullLocationHyp ν₀ a)
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_int : ∀ k l, Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) ((shiftedMeasure ν₀ (a k)).prod (shiftedMeasure ν₀ (a l))))
    (hh_anti : IsAntisymmetricKernel h) (Y : MultiSampleSpace p K nk) :
    centeredMultiSampleStat nk (fun k ↦ shiftedMeasure ν₀ (a k)) h Y =
      multiSampleStat nk h Y := by
  rw [centeredMultiSampleStat_def, multiSampleStat_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_groupMeanRankVec_eq_zero_of_eq hnk hh_int hh_anti ha.shiftedMeasure_eq k, sub_zero]

end MultiSampleSetup

/-! ### 3. Hoeffding / Hájek Projection Components and Decomposition Identity -/

section HoeffdingComponents

/-- Pairwise kernel expectation `μ_{k,l} = E[h(X_k, X_l)]` under `ν k × ν l`. -/
def pairKernelMean {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) : EuclideanSpace ℝ (Fin p) :=
  ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p), h z.1 z.2 ∂((ν k).prod (ν l))

/-- Centered kernel `h̃_{k,l}(x, y) = h(x, y) - E[h(X_k, X_l)]`. -/
def centeredKernel {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) (x y : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  h x y - pairKernelMean ν h k l

/-- Left conditional expectation `h_{1;k,l}(x) = ∫ h̃_{k,l}(x, y) dν_l(y)`. -/
def condKernelLeft {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  ∫ y, centeredKernel ν h k l x y ∂(ν l)

/-- Right conditional expectation `h_{2;k,l}(y) = ∫ h̃_{k,l}(x, y) dν_k(x)`. -/
def condKernelRight {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) (y : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  ∫ x, centeredKernel ν h k l x y ∂(ν k)

/-- Degenerate Hoeffding remainder kernel
`h̄_{k,l}(x, y) = h̃_{k,l}(x, y) - condKernelLeft k l x - condKernelRight k l y`. -/
def degenerateKernel {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) (x y : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  centeredKernel ν h k l x y - condKernelLeft ν h k l x - condKernelRight ν h k l y

/-- Linear Hájek projection term `H_{p,k}` for group `k`. -/
def hajekTerm {p K : ℕ} (nk : Fin K → ℕ)
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Y : MultiSampleSpace p K nk) (k : Fin K) : EuclideanSpace ℝ (Fin p) :=
  ((∑ r : Fin K, nk r : ℕ) : ℝ)⁻¹ •
    (∑ l : Fin K, ((nk l : ℝ) / (nk k : ℝ)) • ∑ i : Fin (nk k), condKernelLeft ν h k l (Y k i) +
      ∑ l : Fin K, ∑ j : Fin (nk l), condKernelRight ν h k l (Y l j))

/-- Degenerate U-statistic remainder `G_{p,k,l}` between groups `k` and `l`. -/
def uStatRemainder {p K : ℕ} (nk : Fin K → ℕ)
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Y : MultiSampleSpace p K nk) (k l : Fin K) : EuclideanSpace ℝ (Fin p) :=
  ((nk k : ℝ) * (nk l : ℝ))⁻¹ •
    ∑ i : Fin (nk k), ∑ j : Fin (nk l), degenerateKernel ν h k l (Y k i) (Y l j)

/-- Definitional unfolding of `pairKernelMean`. -/
theorem pairKernelMean_def {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) :
    pairKernelMean ν h k l =
      ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p), h z.1 z.2 ∂((ν k).prod (ν l)) :=
  by rfl

/-- Definitional unfolding of `centeredKernel`. -/
theorem centeredKernel_def {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) (x y : EuclideanSpace ℝ (Fin p)) :
    centeredKernel ν h k l x y = h x y - pairKernelMean ν h k l := by rfl

/-- Definitional unfolding of `condKernelLeft`. -/
theorem condKernelLeft_def {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) (x : EuclideanSpace ℝ (Fin p)) :
    condKernelLeft ν h k l x = ∫ y, centeredKernel ν h k l x y ∂(ν l) := by rfl

/-- Definitional unfolding of `condKernelRight`. -/
theorem condKernelRight_def {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) (y : EuclideanSpace ℝ (Fin p)) :
    condKernelRight ν h k l y = ∫ x, centeredKernel ν h k l x y ∂(ν k) := by rfl

/-- Definitional unfolding of `degenerateKernel`. -/
theorem degenerateKernel_def {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (k l : Fin K) (x y : EuclideanSpace ℝ (Fin p)) :
    degenerateKernel ν h k l x y =
      centeredKernel ν h k l x y - condKernelLeft ν h k l x - condKernelRight ν h k l y := by rfl

/-- Definitional unfolding of `hajekTerm`. -/
theorem hajekTerm_def {p K : ℕ} (nk : Fin K → ℕ)
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Y : MultiSampleSpace p K nk) (k : Fin K) :
    hajekTerm nk ν h Y k = ((∑ r : Fin K, nk r : ℕ) : ℝ)⁻¹ •
      (∑ l : Fin K, ((nk l : ℝ) / (nk k : ℝ)) • ∑ i : Fin (nk k), condKernelLeft ν h k l (Y k i) +
        ∑ l : Fin K, ∑ j : Fin (nk l), condKernelRight ν h k l (Y l j)) := by rfl

/-- Definitional unfolding of `uStatRemainder`. -/
theorem uStatRemainder_def {p K : ℕ} (nk : Fin K → ℕ)
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    (h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (Y : MultiSampleSpace p K nk) (k l : Fin K) :
    uStatRemainder nk ν h Y k l = ((nk k : ℝ) * (nk l : ℝ))⁻¹ •
      ∑ i : Fin (nk k), ∑ j : Fin (nk l), degenerateKernel ν h k l (Y k i) (Y l j) := by rfl

/-- Under antisymmetry, `pairKernelMean ν h k l = -pairKernelMean ν h l k`. -/
theorem pairKernelMean_swap {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_anti : IsAntisymmetricKernel h) (k l : Fin K) :
    pairKernelMean ν h k l = -pairKernelMean ν h l k := by
  simp only [pairKernelMean_def]
  have hswap := integral_prod_swap (μ := ν l) (ν := ν k)
    (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦ h z.1 z.2)
  rw [← hswap]
  have hpt : (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.swap.1 z.swap.2) = fun z ↦ -h z.1 z.2 := funext fun z ↦ hh_anti z.2 z.1
  rw [hpt, integral_neg, neg_neg]

/-- Under antisymmetry, `pairKernelMean ν h k k = 0`. -/
theorem pairKernelMean_self_eq_zero {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_anti : IsAntisymmetricKernel h) (k : Fin K) :
    pairKernelMean ν h k k = 0 :=
  integral_antisymm_self_prod (ν k) hh_anti

/-- Under antisymmetry, `centeredKernel ν h k l x y = -centeredKernel ν h l k y x`. -/
theorem centeredKernel_swap {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_anti : IsAntisymmetricKernel h) (k l : Fin K) (x y : EuclideanSpace ℝ (Fin p)) :
    centeredKernel ν h k l x y = -centeredKernel ν h l k y x := by
  simp only [centeredKernel_def, hh_anti x y, pairKernelMean_swap ν hh_anti k l]
  abel

/-- Under antisymmetry, `condKernelRight ν h k l y = -condKernelLeft ν h l k y`. -/
theorem condKernelRight_eq_neg_condKernelLeft {p K : ℕ}
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))) [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_anti : IsAntisymmetricKernel h) (k l : Fin K) (y : EuclideanSpace ℝ (Fin p)) :
    condKernelRight ν h k l y = -condKernelLeft ν h l k y := by
  simp only [condKernelRight_def, condKernelLeft_def]
  simp_rw [centeredKernel_swap ν hh_anti k l _ y, integral_neg]

/-- Under antisymmetry, `degenerateKernel ν h k l x y = -degenerateKernel ν h l k y x`. -/
theorem degenerateKernel_swap {p K : ℕ} (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p)))
    [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_anti : IsAntisymmetricKernel h) (k l : Fin K) (x y : EuclideanSpace ℝ (Fin p)) :
    degenerateKernel ν h k l x y = -degenerateKernel ν h l k y x := by
  simp only [degenerateKernel_def, centeredKernel_swap ν hh_anti k l x y,
    condKernelRight_eq_neg_condKernelLeft ν hh_anti k l y,
    condKernelRight_eq_neg_condKernelLeft ν hh_anti l k x]
  abel

/-- Under antisymmetry, the diagonal degenerate U-statistic remainder `uStatRemainder nk ν h Y k k`
vanishes identically. -/
theorem uStatRemainder_self_eq_zero {p K : ℕ} (nk : Fin K → ℕ)
    (ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))) [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_anti : IsAntisymmetricKernel h) (Y : MultiSampleSpace p K nk) (k : Fin K) :
    uStatRemainder nk ν h Y k k = 0 := by
  simp only [uStatRemainder_def]
  have hsum_neg : ∑ i : Fin (nk k), ∑ j : Fin (nk k), degenerateKernel ν h k k (Y k i) (Y k j) =
      -∑ i : Fin (nk k), ∑ j : Fin (nk k), degenerateKernel ν h k k (Y k i) (Y k j) := by
    calc ∑ i : Fin (nk k), ∑ j : Fin (nk k), degenerateKernel ν h k k (Y k i) (Y k j)
      _ = ∑ j : Fin (nk k), ∑ i : Fin (nk k), degenerateKernel ν h k k (Y k i) (Y k j) :=
        Finset.sum_comm
      _ = ∑ j : Fin (nk k), ∑ i : Fin (nk k), -degenerateKernel ν h k k (Y k j) (Y k i) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        exact degenerateKernel_swap ν hh_anti k k (Y k i) (Y k j)
      _ = -∑ j : Fin (nk k), ∑ i : Fin (nk k), degenerateKernel ν h k k (Y k j) (Y k i) := by
        simp only [Finset.sum_neg_distrib]
  have h2 : (2 : ℝ) • ∑ i : Fin (nk k), ∑ j : Fin (nk k),
      degenerateKernel ν h k k (Y k i) (Y k j) = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [hsum_neg]
    exact add_neg_cancel _
  have hsum0 : ∑ i : Fin (nk k), ∑ j : Fin (nk k), degenerateKernel ν h k k (Y k i) (Y k j) = 0 :=
    (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hsum0, smul_zero]

/-- Exact Hoeffding / Hájek projection identity for the centered group mean rank vector
`R̄_{p,k} - E[R̄_{p,k}] = H_{p,k} + N⁻¹ ∑ l, nk l • G_{p,k,l}`. -/
theorem groupMeanRankVec_sub_expectation_eq {p K : ℕ} {nk : Fin K → ℕ} (hnk : ∀ k, 0 < nk k)
    {ν : Fin K → Measure (EuclideanSpace ℝ (Fin p))} [∀ k, IsProbabilityMeasure (ν k)]
    {h : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hh_int : ∀ k l, Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      h z.1 z.2) ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) (Y : MultiSampleSpace p K nk) (k : Fin K) :
    groupMeanRankVec nk h Y k - ∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν) =
      hajekTerm nk ν h Y k + ((∑ r : Fin K, nk r : ℕ) : ℝ)⁻¹ •
        ∑ l : Fin K, (nk l : ℝ) • uStatRemainder nk ν h Y k l := by
  rw [integral_groupMeanRankVec hnk hh_int hh_anti k]
  set N : ℝ := ((∑ r : Fin K, nk r : ℕ) : ℝ)
  have hnk_pos : ∀ r, (nk r : ℝ) ≠ 0 := fun r ↦ Nat.cast_ne_zero.mpr (hnk r).ne'
  have h1 : groupMeanRankVec nk h Y k = N⁻¹ • ∑ l : Fin K, (nk l : ℝ) •
      (((nk k : ℝ) * (nk l : ℝ))⁻¹ •
        ∑ i : Fin (nk k), ∑ j : Fin (nk l), h (Y k i) (Y l j)) := by
    simp only [groupMeanRankVec_def, empRankVec_def]
    rw [Finset.smul_sum]
    change (∑ i : Fin (nk k), (nk k : ℝ)⁻¹ • N⁻¹ • ∑ l : Fin K, ∑ j : Fin (nk l),
        h (Y k i) (Y l j)) = _
    simp_rw [smul_smul, mul_comm (nk k : ℝ)⁻¹ N⁻¹, ← smul_smul, ← Finset.smul_sum]
    congr 1
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (hnk_pos l), one_mul]
  have h2 : N⁻¹ • ∑ l : Fin K, (nk l : ℝ) • pairKernelMean ν h k l =
      N⁻¹ • ∑ l : Fin K, (nk l : ℝ) •
        (((nk k : ℝ) * (nk l : ℝ))⁻¹ •
          ∑ i : Fin (nk k), ∑ j : Fin (nk l), pairKernelMean ν h k l) := by
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hcoeff : ((nk k : ℝ) * (nk l : ℝ))⁻¹ * ((nk k : ℝ) * (nk l : ℝ)) = 1 := by
      field_simp [hnk_pos k, hnk_pos l]
    rw [hcoeff, one_smul]
  have hsub : groupMeanRankVec nk h Y k - N⁻¹ • ∑ l : Fin K, (nk l : ℝ) • pairKernelMean ν h k l =
      N⁻¹ • ∑ l : Fin K, (nk l : ℝ) • (((nk k : ℝ) * (nk l : ℝ))⁻¹ •
        ∑ i : Fin (nk k), ∑ j : Fin (nk l), centeredKernel ν h k l (Y k i) (Y l j)) := by
    conv_lhs => rw [h1, h2]
    simp only [← smul_sub, ← Finset.sum_sub_distrib, centeredKernel_def]
  change groupMeanRankVec nk h Y k - N⁻¹ • ∑ l : Fin K, (nk l : ℝ) • pairKernelMean ν h k l = _
  rw [hsub]
  simp only [hajekTerm_def, uStatRemainder_def, degenerateKernel_def]
  rw [← smul_add]
  congr 1
  simp_rw [Finset.sum_sub_distrib, sub_eq_add_neg, smul_add, smul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  have hleft_eq : ∑ l : Fin K, (nk l : ℝ) • (((nk k : ℝ) * (nk l : ℝ))⁻¹ •
      ∑ i : Fin (nk k), ∑ _j : Fin (nk l), condKernelLeft ν h k l (Y k i)) =
      ∑ l : Fin K, ((nk l : ℝ) / (nk k : ℝ)) •
        ∑ i : Fin (nk k), condKernelLeft ν h k l (Y k i) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum, smul_smul]
    congr 1
    field_simp [hnk_pos k, hnk_pos l]
  have hright_eq : ∑ l : Fin K, (nk l : ℝ) • (((nk k : ℝ) * (nk l : ℝ))⁻¹ •
      ∑ _i : Fin (nk k), ∑ j : Fin (nk l), condKernelRight ν h k l (Y l j)) =
      ∑ l : Fin K, ∑ j : Fin (nk l), condKernelRight ν h k l (Y l j) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    have hcoeff : (nk l : ℝ) * (((nk k : ℝ) * (nk l : ℝ))⁻¹ * (nk k : ℝ)) = 1 := by
      field_simp [hnk_pos k, hnk_pos l]
    rw [hcoeff, one_smul]
  rw [hleft_eq, hright_eq]
  abel

end HoeffdingComponents

end Papers.arxiv_2403_16328

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import PaperLib.Probability.Moments.CarlemanWeakConvergence
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Probability.Distributions.CompoundPoisson.Transforms
public import TauCeti.Probability.Distributions.Poisson.Transforms

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Order.Partition.Finpartition
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Moments.Determinacy

/-!
# Mixed Cumulants, Partition Formulas, and Cumulant-to-Limit Theorems

This module develops the mixed-cumulant calculus and method-of-cumulants limit theorems under
standard Lean axioms used to analyze walk and triangle counts on Erdős–Rényi random graphs with
large interaction radius.

## Main declarations

- `Papers.«arxiv-2407.11667».setCumulant`, `Papers.«arxiv-2407.11667».mixedCumulantOn`,
  `Papers.«arxiv-2407.11667».mixedCumulant`:
  partition Möbius formula for combinatorial set cumulants and joint cumulants, moment–cumulant
  recursion and partition expansion (`Papers.«arxiv-2407.11667».setCumulant_recursion`,
  `Papers.«arxiv-2407.11667».eq_sum_finpartition_prod_setCumulant`,
  `Papers.«arxiv-2407.11667».moment_prod_eq_sum_mixedCumulantOn`), bipartition and independence
  vanishing (`Papers.«arxiv-2407.11667».setCumulant_eq_zero_of_bipartition_mul`,
  `Papers.«arxiv-2407.11667».mixedCumulant_eq_zero_of_bipartition_factor`,
  `Papers.«arxiv-2407.11667».mixedCumulantOn_eq_zero_of_indepFun`,
  `Papers.«arxiv-2407.11667».mixedCumulantOn_eq_zero_of_iIndepFun_disjoint`), diagonal bridge to
  `ProbabilityTheory.cumulant` (`Papers.«arxiv-2407.11667».mixedCumulant_const_eq_cumulant`,
  `Papers.«arxiv-2407.11667».zero_mem_interior_integrableExpSet_of_finite`), and multilinearity
  (`Papers.«arxiv-2407.11667».mixedCumulant_finset_sum`,
  `Papers.«arxiv-2407.11667».cumulant_finset_sum_eq_sum_mixedCumulant`,
  `Papers.«arxiv-2407.11667».cumulant_fintype_sum_eq_sum_mixedCumulant`).
- `Papers.«arxiv-2407.11667».bellMoment`,
  `Papers.«arxiv-2407.11667».isMomentDeterminate_of_zero_mem_interior_integrableExpSet`,
  `Papers.«arxiv-2407.11667».tendsto_probabilityMeasure_of_tendsto_cumulant`,
  `Papers.«arxiv-2407.11667».tendsto_cumulant_centered_div_sqrt`,
  `Papers.«arxiv-2407.11667».tendsto_map_centered_div_sqrt_gaussianReal`:
  Carleman moment determinacy at `0 ∈ interior (integrableExpSet)`, method of cumulants along
  arbitrary filters, and Gaussian weak convergence under linear cumulant scaling.
- `Papers.«arxiv-2407.11667».cumulant_id_map_natCast_poissonMeasure`,
  `Papers.«arxiv-2407.11667».cumulant_id_compoundPoissonMeasure`,
  `Papers.«arxiv-2407.11667».integral_pow_compoundPoissonMeasure_eq_bellMoment`,
  `Papers.«arxiv-2407.11667».tendsto_map_poissonMeasure_of_tendsto_cumulant`,
  `Papers.«arxiv-2407.11667».tendsto_map_compoundPoissonMeasure_of_tendsto_cumulant`:
  Poisson and compound Poisson cumulants, polynomial moments without exponential-moment
  assumptions, and weak convergence theorems.
- `Papers.«arxiv-2407.11667».eventually_abs_centralMoment_le_pow_of_cumulant_le`,
  `Papers.«arxiv-2407.11667».eventually_centralMoment_even_le_pow_of_cumulant_le`,
  `Papers.«arxiv-2407.11667».eventually_prob_abs_sub_mean_ge_le_of_cumulant_le`:
  central moment growth $O(b_m^{\lfloor d/2 \rfloor})$ and uniform $(2p)$-th moment tail bounds.

## Source correspondence

- `LTWT-06-26.tex`, Sections 3.1, 3.3, 6, and 8.2.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2407_11667

/-! ### Section 1: Partition Formula, Möbius Recursion, and Mixed Cumulants -/

section PartitionMobius

/-- Combinatorial cumulant of a set function `M : Finset ι → ℝ` on `S : Finset ι`, vanishing on
`∅` and given on nonempty `S` by the partition Möbius sum over `Finpartition S`. -/
def setCumulant {ι : Type*} [DecidableEq ι] (M : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  if S = ∅ then 0
  else ∑ P : Finpartition S,
    (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) * ∏ B ∈ P.parts, M B

/-- Definitional unfolding of `setCumulant`. -/
theorem setCumulant_def {ι : Type*} [DecidableEq ι] (M : Finset ι → ℝ) (S : Finset ι) :
    setCumulant M S = if S = ∅ then 0 else ∑ P : Finpartition S,
      (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
        ∏ B ∈ P.parts, M B := rfl

/-- On the empty set, `setCumulant` vanishes. -/
@[simp, grind =]
theorem setCumulant_empty {ι : Type*} [DecidableEq ι] (M : Finset ι → ℝ) :
    setCumulant M ∅ = 0 := by simp [setCumulant]

/-- On any nonempty finite set `S`, `setCumulant M S` equals the partition Möbius sum. -/
theorem setCumulant_of_nonempty {ι : Type*} [DecidableEq ι] (M : Finset ι → ℝ)
    {S : Finset ι} (hS : S.Nonempty) :
    setCumulant M S = ∑ P : Finpartition S,
      (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
        ∏ B ∈ P.parts, M B := by
  rw [setCumulant_def, ite_eq_right hS.ne_empty]

private lemma setCumulant_eq_probSetCumulant {ι : Type*} [DecidableEq ι]
    (M : Finset ι → ℝ) {S : Finset ι} (hS : S.Nonempty) :
    setCumulant M S = ProbabilityTheory.setCumulant S M := by
  rw [setCumulant_of_nonempty M hS, ProbabilityTheory.setCumulant_eq_sum_finpartition]

/-- On a singleton `{i}`, `setCumulant M {i} = M {i}`. -/
@[simp]
theorem setCumulant_singleton {ι : Type*} [DecidableEq ι] (M : Finset ι → ℝ) (i : ι) :
    setCumulant M {i} = M {i} := by
  rw [setCumulant_eq_probSetCumulant M (Finset.singleton_nonempty i),
    ProbabilityTheory.setCumulant_singleton]

/-- **Multivariate moment-from-cumulant partition expansion**: if `M ∅ = 1`, then for every
finite set `S`, `M S = ∑ P : Finpartition S, ∏ B ∈ P.parts, setCumulant M B`. -/
theorem eq_sum_finpartition_prod_setCumulant {ι : Type*} [DecidableEq ι] {M : Finset ι → ℝ}
    (hM0 : M ∅ = 1) (S : Finset ι) :
    M S = ∑ P : Finpartition S, ∏ B ∈ P.parts, setCumulant M B := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have huniq : ∀ P : Finpartition (∅ : Finset ι), P = ⊥ := fun P ↦ by
      ext B; constructor
      · exact fun hB ↦ False.elim (P.ne_bot hB (Finset.subset_empty.mp (P.le hB)))
      · simp
    rw [Finset.sum_eq_single (⊥ : Finpartition (∅ : Finset ι))
      (fun P _ hP ↦ False.elim (hP (huniq P))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [hM0]
  · rw [ProbabilityTheory.eq_sum_finpartition_prod_setCumulant hS M]
    exact Finset.sum_congr rfl fun P _ ↦ Finset.prod_congr rfl fun B hB ↦
      (setCumulant_eq_probSetCumulant M (P.nonempty_of_mem_parts hB)).symm

private lemma parts_restrict_sdiff_of_mem {ι : Type*} [DecidableEq ι] {S C : Finset ι}
    {P : Finpartition S} (hC : C ∈ P.parts) :
    (P.restrict (Finset.sdiff_subset : S \ C ≤ S)).parts = P.parts.erase C := by
  have hDC : ∀ D ∈ P.parts, D ≠ C → D ∩ (S \ C) = D := fun D hD hne ↦
    Finset.inter_eq_left.mpr (Finset.subset_sdiff.mpr ⟨P.le hD, P.disjoint hD hC hne⟩)
  ext B
  simp only [Finpartition.parts_restrict, Finset.bot_eq_empty, Finset.mem_erase, Finset.mem_image]
  refine ⟨?_, fun ⟨hne, hB⟩ ↦ ⟨P.ne_bot hB, B, hB, hDC B hB hne⟩⟩
  rintro ⟨hBne, D, hD, rfl⟩
  rcases eq_or_ne D C with rfl | hne
  · simp at hBne
  · rw [hDC D hD hne]; exact ⟨hne, hD⟩

private lemma extend_restrict_sdiff_of_mem {ι : Type*} [DecidableEq ι] {S C : Finset ι}
    {P : Finpartition S} (hC : C ∈ P.parts) :
    (P.restrict (Finset.sdiff_subset : S \ C ≤ S)).extend (P.ne_bot hC) disjoint_sdiff_self_left
      (Finset.sdiff_union_of_subset (P.le hC)) = P := by
  ext B; rw [Finpartition.extend_parts, parts_restrict_sdiff_of_mem hC, Finset.insert_erase hC]

/-- **Partition Möbius moment–cumulant recursion**: if `M ∅ = 1` and `i₀ ∈ S`, then
`M S = ∑ A ⊆ S.erase i₀, M ((S.erase i₀) \ A) * setCumulant M (insert i₀ A)`. -/
theorem setCumulant_recursion {ι : Type*} [DecidableEq ι] {M : Finset ι → ℝ}
    (hM0 : M ∅ = 1) {S : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ S) :
    M S = ∑ A ∈ (S.erase i₀).powerset, M ((S.erase i₀) \ A) * setCumulant M (insert i₀ A) := by
  set R := S.erase i₀
  have hi₀R : i₀ ∉ R := Finset.notMem_erase i₀ S
  have hstep : ∀ A ∈ R.powerset, M (R \ A) * setCumulant M (insert i₀ A) =
      ∑ Q : Finpartition (S \ insert i₀ A),
        setCumulant M (insert i₀ A) * ∏ B ∈ Q.parts, setCumulant M B := fun A _ ↦ by
    have hset : R \ A = S \ insert i₀ A := by
      ext x; simp only [Finset.mem_sdiff, R, Finset.mem_erase, Finset.mem_insert, not_or]; tauto
    rw [hset, eq_sum_finpartition_prod_setCumulant hM0 (S \ insert i₀ A), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [eq_sum_finpartition_prod_setCumulant hM0 S, Finset.sum_congr rfl hstep,
    Finset.sum_sigma' R.powerset (fun A ↦ (Finset.univ : Finset (Finpartition (S \ insert i₀ A))))
      (fun A Q ↦ setCumulant M (insert i₀ A) * ∏ B ∈ Q.parts, setCumulant M B)]
  symm
  refine Finset.sum_nbij'
    (fun p ↦ if hA : insert i₀ p.1 ⊆ S then
      p.2.extend (Finset.insert_ne_empty i₀ p.1) disjoint_sdiff_self_left
        (Finset.sdiff_union_of_subset hA) else ⊤)
    (fun P ↦ ⟨(P.part i₀).erase i₀, P.restrict Finset.sdiff_subset⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun P _ ↦ Finset.mem_sigma.mpr
      ⟨Finset.mem_powerset.mpr (Finset.erase_subset_erase i₀ (P.le (P.part_mem.mpr hi₀))),
        Finset.mem_univ _⟩)
    ?_ ?_ ?_
  · intro p hp
    have hAR : p.1 ⊆ R := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).1
    have hinsS : insert i₀ p.1 ⊆ S :=
      Finset.insert_subset hi₀ (hAR.trans (Finset.erase_subset i₀ S))
    rw [dite_eq_left hinsS]
    set P := p.2.extend (Finset.insert_ne_empty i₀ p.1) disjoint_sdiff_self_left
      (Finset.sdiff_union_of_subset hinsS)
    have hmemP : insert i₀ p.1 ∈ P.parts := by
      rw [Finpartition.extend_parts]; exact Finset.mem_insert_self _ _
    have herase : (P.part i₀).erase i₀ = p.1 := by
      rw [P.part_eq_of_mem hmemP (Finset.mem_insert_self i₀ p.1),
        Finset.erase_insert (fun h ↦ hi₀R (hAR h))]
    refine Sigma.ext herase ?_
    have hrest : ∀ (A : Finset ι), A = p.1 →
        HEq (P.restrict (Finset.sdiff_subset : S \ insert i₀ A ≤ S)) p.2 := by
      rintro _ rfl
      exact heq_of_eq (Finpartition.restrict_extend p.2 (Finset.insert_ne_empty i₀ p.1)
        disjoint_sdiff_self_left (Finset.sdiff_union_of_subset hinsS) Finset.sdiff_subset)
    exact hrest _ herase
  · intro P _; dsimp only
    have hmem : P.part i₀ ∈ P.parts := P.part_mem.mpr hi₀
    have hins_eq : insert i₀ ((P.part i₀).erase i₀) = P.part i₀ :=
      Finset.insert_erase (P.mem_part hi₀)
    have hinsS : insert i₀ ((P.part i₀).erase i₀) ⊆ S := hins_eq.symm ▸ P.le hmem
    rw [dite_eq_left hinsS]
    have hgen : ∀ (C : Finset ι), C = P.part i₀ → ∀ (hCS : C ⊆ S) (hCne : C ≠ ⊥),
        (P.restrict (Finset.sdiff_subset : S \ C ≤ S)).extend
          hCne disjoint_sdiff_self_left (Finset.sdiff_union_of_subset hCS) = P := by
      rintro _ rfl _ _; exact extend_restrict_sdiff_of_mem hmem
    exact hgen _ hins_eq hinsS _
  · intro p hp
    have hAR : p.1 ⊆ R := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).1
    have hinsS : insert i₀ p.1 ⊆ S :=
      Finset.insert_subset hi₀ (hAR.trans (Finset.erase_subset i₀ S))
    rw [dite_eq_left hinsS, Finpartition.extend_parts, Finset.prod_insert]
    exact fun hmem ↦ (Finset.mem_sdiff.mp (p.2.le hmem (Finset.mem_insert_self i₀ p.1))).2
      (Finset.mem_insert_self i₀ p.1)

/-- **Vanishing of `setCumulant` on factorizing bipartitions**: if `A ∪ B = S` is a disjoint union
of nonempty finite sets and `M C = M (C ∩ A) * M (C ∩ B)` for every `C ⊆ S`, then
`setCumulant M S = 0`. -/
theorem setCumulant_eq_zero_of_bipartition_mul {ι : Type*} [DecidableEq ι]
    {M : Finset ι → ℝ} {S A B : Finset ι}
    (hAB : A ∪ B = S) (hdisj : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hmul : ∀ C ⊆ S, M C = M (C ∩ A) * M (C ∩ B)) :
    setCumulant M S = 0 := by
  have hS : S.Nonempty := hA.mono (hAB ▸ Finset.subset_union_left)
  rw [setCumulant_eq_probSetCumulant M hS]
  refine ProbabilityTheory.setCumulant_eq_zero_of_mul_disjoint hdisj hA hB hAB fun I hIA J hJB ↦ ?_
  have hIJS : I ∪ J ⊆ S := hAB ▸ Finset.union_subset_union hIA hJB
  have h1 : (I ∪ J) ∩ A = I := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hIA,
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hJB), Finset.union_empty]
  have h2 : (I ∪ J) ∩ B = J := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hJB,
      Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hIA), Finset.empty_union]
  simpa [h1, h2] using hmul (I ∪ J) hIJS

/-- Joint (mixed) cumulant of a family `X : ι → Ω → ℝ` over a finite index set `S : Finset ι`
with respect to `μ`, defined via the partition Möbius formula. -/
noncomputable def mixedCumulantOn {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) (S : Finset ι) : ℝ :=
  setCumulant (fun B ↦ ∫ ω, (∏ i ∈ B, X i ω) ∂μ) S

/-- Definitional unfolding of `mixedCumulantOn`. -/
theorem mixedCumulantOn_def {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) (S : Finset ι) :
    mixedCumulantOn μ X S = setCumulant (fun B ↦ ∫ ω, (∏ i ∈ B, X i ω) ∂μ) S := rfl

/-- Joint (mixed) cumulant of `k` real random variables `X : Fin k → Ω → ℝ` with respect to `μ`. -/
noncomputable def mixedCumulant {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) (X : Fin k → Ω → ℝ) : ℝ :=
  mixedCumulantOn μ X Finset.univ

/-- Definitional unfolding of `mixedCumulant`. -/
theorem mixedCumulant_def {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) (X : Fin k → Ω → ℝ) :
    mixedCumulant μ X = mixedCumulantOn μ X Finset.univ := rfl

/-- Over the empty index set, `mixedCumulantOn` vanishes. -/
@[simp, grind =]
theorem mixedCumulantOn_empty {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) : mixedCumulantOn μ X ∅ = 0 := by simp [mixedCumulantOn]

/-- Of order `k = 0`, `mixedCumulant` vanishes. -/
@[simp, grind =]
theorem mixedCumulant_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Fin 0 → Ω → ℝ) : mixedCumulant μ X = 0 := by simp [mixedCumulant]

/-- Partition Möbius formula for `mixedCumulantOn` on a nonempty index set `S`. -/
theorem mixedCumulantOn_of_nonempty {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) {S : Finset ι} (hS : S.Nonempty) :
    mixedCumulantOn μ X S = ∑ P : Finpartition S,
      (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
        ∏ B ∈ P.parts, ∫ ω, (∏ i ∈ B, X i ω) ∂μ :=
  setCumulant_of_nonempty _ hS

/-- Partition Möbius formula for `mixedCumulant` of order `k ≥ 1`. -/
theorem mixedCumulant_of_pos {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure Ω) (X : Fin k → Ω → ℝ) :
    mixedCumulant μ X = ∑ P : Finpartition (Finset.univ : Finset (Fin k)),
      (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
        ∏ B ∈ P.parts, ∫ ω, (∏ i ∈ B, X i ω) ∂μ :=
  mixedCumulantOn_of_nonempty μ X ⟨⟨0, hk⟩, Finset.mem_univ _⟩

/-- On a singleton `{i}`, `mixedCumulantOn μ X {i}` equals the expectation `∫ ω, X i ω ∂μ`. -/
@[simp, grind =]
theorem mixedCumulantOn_singleton {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) (i : ι) :
    mixedCumulantOn μ X {i} = ∫ ω, X i ω ∂μ := by simp [mixedCumulantOn]

/-- Of order `k = 1`, `mixedCumulant μ X` equals the expectation `∫ ω, X 0 ω ∂μ`. -/
@[simp, grind =]
theorem mixedCumulant_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Fin 1 → Ω → ℝ) : mixedCumulant μ X = ∫ ω, X 0 ω ∂μ := by
  rw [mixedCumulant_def, show (Finset.univ : Finset (Fin 1)) = {0} by decide,
    mixedCumulantOn_singleton]

/-- **Multivariate moment–cumulant expansion** on a probability space. -/
theorem moment_prod_eq_sum_mixedCumulantOn {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (S : Finset ι) :
    (∫ ω, (∏ i ∈ S, X i ω) ∂μ) = ∑ P : Finpartition S, ∏ B ∈ P.parts, mixedCumulantOn μ X B :=
  eq_sum_finpartition_prod_setCumulant (M := fun B ↦ ∫ ω, (∏ i ∈ B, X i ω) ∂μ)
    (by simp_rw [Finset.prod_empty]; rw [integral_const, probReal_univ, smul_eq_mul, mul_one]) S

/-- **Vanishing of `mixedCumulantOn` on factorizing bipartitions**. -/
theorem mixedCumulantOn_eq_zero_of_integral_prod_inter_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] (μ : Measure Ω) (X : ι → Ω → ℝ)
    {S A B : Finset ι} (hAB : A ∪ B = S) (hdisj : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hfac : ∀ C ⊆ S, (∫ ω, (∏ i ∈ C, X i ω) ∂μ) =
      (∫ ω, (∏ i ∈ C ∩ A, X i ω) ∂μ) * (∫ ω, (∏ i ∈ C ∩ B, X i ω) ∂μ)) :
    mixedCumulantOn μ X S = 0 :=
  setCumulant_eq_zero_of_bipartition_mul hAB hdisj hA hB hfac

/-- **Vanishing of `mixedCumulant` on factorizing bipartitions**. -/
theorem mixedCumulant_eq_zero_of_bipartition_factor {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) (X : Fin k → Ω → ℝ)
    {A B : Finset (Fin k)} (hAB : A ∪ B = Finset.univ) (hdisj : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hfac : ∀ C : Finset (Fin k), (∫ ω, (∏ i ∈ C, X i ω) ∂μ) =
      (∫ ω, (∏ i ∈ C ∩ A, X i ω) ∂μ) * (∫ ω, (∏ i ∈ C ∩ B, X i ω) ∂μ)) :
    mixedCumulant μ X = 0 :=
  mixedCumulantOn_eq_zero_of_integral_prod_inter_eq μ X hAB hdisj hA hB fun C _ ↦ hfac C

/-- **Vanishing of `mixedCumulantOn` under block independence**. -/
theorem mixedCumulantOn_eq_zero_of_indepFun {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ)
    {S A B : Finset ι} (hAB : A ∪ B = S) (hdisj : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hmeas : ∀ i ∈ S, AEMeasurable (X i) μ)
    (hindep : (fun ω (i : A) ↦ X i.1 ω) ⟂ᵢ[μ] (fun ω (i : B) ↦ X i.1 ω)) :
    mixedCumulantOn μ X S = 0 := by
  refine mixedCumulantOn_eq_zero_of_integral_prod_inter_eq μ X hAB hdisj hA hB fun C hCS ↦ ?_
  have hsplit : ∀ ω, (∏ i ∈ C, X i ω) = (∏ i ∈ C ∩ A, X i ω) * (∏ i ∈ C ∩ B, X i ω) := fun ω ↦ by
    rw [← Finset.prod_union (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, hAB, Finset.inter_eq_left.mpr hCS]
  simp_rw [hsplit]
  let fSub : ∀ (U : Finset ι), (U → ℝ) → ℝ := fun U u ↦ ∏ i : U, if i.1 ∈ C then u i else 1
  have hf_meas : ∀ U : Finset ι, Measurable (fSub U) := fun U ↦
    Finset.measurable_prod Finset.univ fun i _ ↦ by
      by_cases hi : i.1 ∈ C <;> simp [hi, measurable_pi_apply, measurable_const]
  have hprod_sub : ∀ U : Finset ι,
      (fun ω ↦ ∏ i ∈ C ∩ U, X i ω) = fSub U ∘ (fun ω (i : U) ↦ X i.1 ω) := fun U ↦ by
    ext ω; change (∏ i ∈ C ∩ U, X i ω) = ∏ i ∈ U.attach, if i.1 ∈ C then X i.1 ω else 1
    rw [Finset.prod_attach U (fun i ↦ if i ∈ C then X i ω else 1), Finset.prod_ite,
      Finset.prod_const_one, mul_one]
    congr 1; ext x; simp [and_comm]
  have h_ae : ∀ U : Finset ι, AEStronglyMeasurable (fun ω ↦ ∏ i ∈ C ∩ U, X i ω) μ := fun U ↦
    Finset.aestronglyMeasurable_fun_prod (C ∩ U) fun i hi ↦
      (hmeas i (hCS (Finset.mem_inter.mp hi).1)).aestronglyMeasurable
  have hind_prod : (fun ω ↦ ∏ i ∈ C ∩ A, X i ω) ⟂ᵢ[μ] (fun ω ↦ ∏ i ∈ C ∩ B, X i ω) := by
    rw [hprod_sub A, hprod_sub B]; exact hindep.comp (hf_meas A) (hf_meas B)
  exact hind_prod.integral_fun_mul_eq_mul_integral (h_ae A) (h_ae B)

/-- **Vanishing of `mixedCumulantOn` for observables on disjoint independent support sets**. -/
theorem mixedCumulantOn_eq_zero_of_iIndepFun_disjoint {Ω ι κ : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [DecidableEq κ] (μ : Measure Ω)
    {ξ : κ → Ω → ℝ} (hξ_indep : iIndepFun ξ μ) (hξ_meas : ∀ e, AEMeasurable (ξ e) μ)
    (E : ι → Finset κ) (g : ∀ i, (E i → ℝ) → ℝ) (hg : ∀ i, Measurable (g i))
    {X : ι → Ω → ℝ} (hX : ∀ i ω, X i ω = g i (fun e : E i ↦ ξ e.1 ω))
    {S A B : Finset ι} (hAB : A ∪ B = S) (hdisj : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hE_disj : Disjoint (A.biUnion E) (B.biUnion E)) :
    mixedCumulantOn μ X S = 0 := by
  let EA := A.biUnion E; let EB := B.biUnion E
  have hindE := iIndepFun.indepFun_finset₀ EA EB hE_disj hξ_indep hξ_meas
  let ΦA : (EA → ℝ) → (A → ℝ) := fun u i ↦
    g i.1 (fun e : E i.1 ↦ u ⟨e.1, Finset.mem_biUnion.mpr ⟨i.1, i.2, e.2⟩⟩)
  let ΦB : (EB → ℝ) → (B → ℝ) := fun v i ↦
    g i.1 (fun e : E i.1 ↦ v ⟨e.1, Finset.mem_biUnion.mpr ⟨i.1, i.2, e.2⟩⟩)
  have hΦA : Measurable ΦA := Measurable.of_eval fun i : A ↦
    (hg i.1).comp (Measurable.of_eval fun e : E i.1 ↦ measurable_pi_apply _)
  have hΦB : Measurable ΦB := Measurable.of_eval fun i : B ↦
    (hg i.1).comp (Measurable.of_eval fun e : E i.1 ↦ measurable_pi_apply _)
  have hmeasX : ∀ i ∈ S, AEMeasurable (X i) μ := fun i _ ↦ by
    rw [funext (hX i)]
    exact (hg i).comp_aemeasurable (AEMeasurable.of_eval fun e : E i ↦ hξ_meas e.1)
  refine mixedCumulantOn_eq_zero_of_indepFun μ X hAB hdisj hA hB hmeasX ?_
  rw [show (fun ω (i : A) ↦ X i.1 ω) = ΦA ∘ (fun ω (e : EA) ↦ ξ e.1 ω) by ext ω i; exact hX i.1 ω,
    show (fun ω (i : B) ↦ X i.1 ω) = ΦB ∘ (fun ω (e : EB) ↦ ξ e.1 ω) by ext ω i; exact hX i.1 ω]
  exact hindE.comp hΦA hΦB

/-! #### Finite-discrete exponential integrability and diagonal cumulant bridge -/

/-- On any finite discrete finite-measure space, `integrableExpSet X μ = Set.univ`. -/
@[simp]
theorem integrableExpSet_eq_univ_of_finite {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ) :
    integrableExpSet X μ = Set.univ := by
  ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact Integrable.of_finite

/-- On any finite discrete finite-measure space, `0 ∈ interior (integrableExpSet X μ)`. -/
theorem zero_mem_interior_integrableExpSet_of_finite {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ) :
    (0 : ℝ) ∈ interior (integrableExpSet X μ) := by simp

/-- **Diagonal identification on a finite index set**: on a probability space with
`0 ∈ interior (integrableExpSet X μ)`, `mixedCumulantOn μ (fun _ ↦ X) S = cumulant X S.card μ`. -/
theorem mixedCumulantOn_const_eq_cumulant {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) (S : Finset ι) :
    mixedCumulantOn μ (fun _ : ι ↦ X) S = cumulant X S.card μ := by
  let M : Finset ι → ℝ := fun B ↦ moment X B.card μ
  have hM_eq : mixedCumulantOn μ (fun _ : ι ↦ X) S = setCumulant M S := by
    rw [mixedCumulantOn_def]; congr 1 with B; simp [M, moment_def]
  rw [hM_eq]
  have hM0 : M ∅ = 1 := by simp [M, moment_def]
  suffices hrec : ∀ (n : ℕ) (T : Finset ι), T.card = n → setCumulant M T = cumulant X n μ from
    hrec S.card S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hT
    rcases n with _ | d
    · rw [Finset.card_eq_zero.mp hT]; simp
    · obtain ⟨i₀, hi₀⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
      set R := T.erase i₀
      have hR_card : R.card = d := by dsimp [R]; rw [Finset.card_erase_of_mem hi₀, hT]; rfl
      have hi₀R : i₀ ∉ R := Finset.notMem_erase i₀ T
      have hset_rec := setCumulant_recursion hM0 hi₀
      rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr Subset.rfl),
        Finset.sdiff_self, hM0, one_mul, Finset.insert_erase hi₀] at hset_rec
      have hpart_powerset : R.powerset.erase R =
          (Finset.range d).biUnion (fun i ↦ R.powersetCard i) := by
        ext A; simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard]
        exact ⟨fun ⟨hne, hAR⟩ ↦ ⟨A.card,
            hR_card ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAR, hne⟩), hAR, rfl⟩,
          fun ⟨i, hi, hAR, hc⟩ ↦ ⟨fun heq ↦ by rw [heq, hR_card] at hc; omega, hAR⟩⟩
      have hdisj_p : (↑(Finset.range d) : Set ℕ).PairwiseDisjoint (fun i ↦ R.powersetCard i) :=
        fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hAi hAj ↦
          hij ((Finset.mem_powersetCard.mp hAi).2.symm.trans (Finset.mem_powersetCard.mp hAj).2)
      have hsum_eq : ∑ A ∈ R.powerset.erase R, M (R \ A) * setCumulant M (insert i₀ A) =
          ∑ i ∈ Finset.range d, (d.choose i : ℝ) * moment X (d - i) μ * cumulant X (i + 1) μ := by
        rw [hpart_powerset, Finset.sum_biUnion hdisj_p]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hid : i < d := Finset.mem_range.mp hi
        have hcongr : ∀ A ∈ R.powersetCard i, M (R \ A) * setCumulant M (insert i₀ A) =
            moment X (d - i) μ * cumulant X (i + 1) μ := fun A hA ↦ by
          rcases Finset.mem_powersetCard.mp hA with ⟨hAR, hAcard⟩
          have hins_card : (insert i₀ A).card = i + 1 := by
            rw [Finset.card_insert_of_notMem (fun h ↦ hi₀R (hAR h)), hAcard]
          rw [show M (R \ A) = moment X (d - i) μ by
            simp only [M, Finset.card_sdiff_of_subset hAR, hR_card, hAcard],
            ih (i + 1) (by omega) (insert i₀ A) hins_card]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
          Finset.card_powersetCard, hR_card, mul_assoc]
      have hleib := moment_succ_eq_sum_moment_mul_cumulant hX d
      rw [Finset.sum_range_succ] at hleib
      simp only [Nat.choose_self, Nat.cast_one, tsub_self, show moment X 0 μ = 1 by
        simp [moment_def], one_mul] at hleib
      rw [show M T = moment X (d + 1) μ by simp [M, hT], hsum_eq] at hset_rec
      linarith

/-- **Diagonal bridge between `mixedCumulant` and `ProbabilityTheory.cumulant`**. -/
theorem mixedCumulant_const_eq_cumulant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) (k : ℕ) :
    mixedCumulant μ (fun _ : Fin k ↦ X) = cumulant X k μ := by
  simpa [mixedCumulant_def] using
    mixedCumulantOn_const_eq_cumulant hX (Finset.univ : Finset (Fin k))

/-- Finite-discrete specialization of `mixedCumulant_const_eq_cumulant`. -/
theorem mixedCumulant_const_eq_cumulant_of_finite {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (k : ℕ) :
    mixedCumulant μ (fun _ : Fin k ↦ X) = cumulant X k μ :=
  mixedCumulant_const_eq_cumulant (zero_mem_interior_integrableExpSet_of_finite μ X) k

/-! #### Multilinearity of mixed cumulants -/

/-- If one coordinate `X j₀` vanishes identically, then `mixedCumulant μ X = 0`. -/
theorem mixedCumulant_eq_zero_of_coord_eq_zero {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) (X : Fin k → Ω → ℝ) (j₀ : Fin k) (hj₀ : X j₀ = 0) :
    mixedCumulant μ X = 0 := by
  rw [mixedCumulant_of_pos j₀.pos]
  refine Finset.sum_eq_zero fun P _ ↦ mul_eq_zero_of_right _
    (Finset.prod_eq_zero (P.part_mem.mpr (Finset.mem_univ j₀)) ?_)
  have hprod0 : ∀ ω, (∏ j ∈ P.part j₀, X j ω) = 0 := fun ω ↦
    Finset.prod_eq_zero (P.mem_part (Finset.mem_univ j₀)) (by simp [hj₀])
  simp [hprod0]

/-- Coordinatewise scalar homogeneity of `mixedCumulant`. -/
theorem mixedCumulant_mul_const_fun {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) (c : Fin k → ℝ) (X : Fin k → Ω → ℝ) :
    mixedCumulant μ (fun j ω ↦ c j * X j ω) = (∏ j : Fin k, c j) * mixedCumulant μ X := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [mixedCumulant_of_pos hk, mixedCumulant_of_pos hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hB : ∀ B ∈ P.parts, (∫ ω, (∏ j ∈ B, (c j * X j ω)) ∂μ) =
        (∏ j ∈ B, c j) * ∫ ω, (∏ j ∈ B, X j ω) ∂μ := fun B _ ↦ by
      simp_rw [Finset.prod_mul_distrib]; exact integral_const_mul _ _
    have hprod_c : (∏ B ∈ P.parts, ∏ j ∈ B, c j) = ∏ j : Fin k, c j := by
      change (∏ B ∈ P.parts, ∏ j ∈ id B, c j) = ∏ j ∈ Finset.univ, c j
      rw [← Finset.prod_biUnion P.supIndep.pairwiseDisjoint, P.biUnion_parts]
    rw [Finset.prod_congr rfl hB, Finset.prod_mul_distrib, hprod_c]; ring

private lemma mixedCumulant_update_finset_sum {Ω β : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) (X : Fin k → Ω → ℝ) (j₀ : Fin k) (s : Finset β) (G : β → Ω → ℝ)
    (hint : ∀ (B : Finset (Fin k)), j₀ ∈ B → ∀ b ∈ s,
      Integrable (fun ω ↦ ∏ j ∈ B, Function.update X j₀ (G b) j ω) μ) :
    mixedCumulant μ (Function.update X j₀ (fun ω ↦ ∑ b ∈ s, G b ω)) =
      ∑ b ∈ s, mixedCumulant μ (Function.update X j₀ (G b)) := by
  classical
  simp_rw [mixedCumulant_of_pos j₀.pos]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  have hj₀_univ : j₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ j₀
  rw [P.prod_parts_eq_mul_prod_filter_notMem hj₀_univ]
  have hnotB : ∀ (g : Ω → ℝ) (B : Finset (Fin k)), B ∈ P.parts.filter (j₀ ∉ ·) →
      (∫ ω, (∏ j ∈ B, Function.update X j₀ g j ω) ∂μ) = ∫ ω, (∏ j ∈ B, X j ω) ∂μ := by
    intro g B hB; congr 1 with ω
    exact Finset.prod_congr rfl fun j hj ↦
      congrFun (Function.update_of_ne (fun h : j = j₀ ↦ (Finset.mem_filter.mp hB).2 (h ▸ hj)) g X) ω
  have hrhs : ∀ b ∈ s, (∏ B ∈ P.parts, ∫ ω, (∏ j ∈ B, Function.update X j₀ (G b) j ω) ∂μ) =
      (∫ ω, (∏ j ∈ P.part j₀, Function.update X j₀ (G b) j ω) ∂μ) *
        ∏ B ∈ P.parts.filter (j₀ ∉ ·), ∫ ω, (∏ j ∈ B, X j ω) ∂μ := fun b _ ↦ by
    rw [P.prod_parts_eq_mul_prod_filter_notMem hj₀_univ]
    exact congrArg _ (Finset.prod_congr rfl (hnotB (G b)))
  rw [Finset.prod_congr rfl (hnotB _), Finset.sum_congr rfl hrhs, ← Finset.sum_mul]; congr 1
  have hj₀_part : j₀ ∈ P.part j₀ := P.mem_part hj₀_univ
  have hpt : (fun ω ↦ ∏ j ∈ P.part j₀, Function.update X j₀ (fun ω' ↦ ∑ b ∈ s, G b ω') j ω) =
      fun ω ↦ ∑ b ∈ s, ∏ j ∈ P.part j₀, Function.update X j₀ (G b) j ω := by
    ext ω
    rw [← Finset.mul_prod_erase (P.part j₀) _ hj₀_part, Function.update_self,
      Finset.prod_congr rfl fun j hj ↦
        congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ X) ω, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_prod_erase (P.part j₀)
      (fun j ↦ Function.update X j₀ (G b) j ω) hj₀_part, Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦
      (congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hj) (G b) X) ω).symm)
  rw [hpt, integral_finsetSum s (fun b hb ↦ hint (P.part j₀) hj₀_part b hb)]

private lemma integrable_prod_finset_sum_of_subset {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {μ : Measure Ω} {α : Fin k → Type*}
    {I S : ∀ j : Fin k, Finset (α j)} (hSI : ∀ j, S j ⊆ I j)
    (hI_ne : ∀ j, (I j).Nonempty) {F : ∀ j : Fin k, α j → Ω → ℝ}
    (hint : ∀ (B : Finset (Fin k)) (a : ∀ j, α j),
      a ∈ Fintype.piFinset I → Integrable (fun ω ↦ ∏ j ∈ B, F j (a j) ω) μ)
    (B : Finset (Fin k)) :
    Integrable (fun ω ↦ ∏ j ∈ B, ∑ d ∈ S j, F j d ω) μ := by
  classical
  suffices hrec : ∀ (D : Finset (Fin k)), D ⊆ B → ∀ (e : ∀ j, α j), e ∈ Fintype.piFinset I →
      Integrable (fun ω ↦ (∏ j ∈ D, ∑ d ∈ S j, F j d ω) * (∏ j ∈ B \ D, F j (e j) ω)) μ by
    simpa using hrec B Subset.rfl (fun j ↦ (hI_ne j).choose)
      (Fintype.mem_piFinset.mpr fun j ↦ (hI_ne j).choose_spec)
  intro D
  induction D using Finset.induction with
  | empty => intro _ e he; simpa using hint B e he
  | insert j₁ D' hj₁D ih =>
    intro hDB e he
    have hj₁BD' : j₁ ∈ B \ D' := Finset.mem_sdiff.mpr ⟨hDB (Finset.mem_insert_self j₁ D'), hj₁D⟩
    have hsdiff : B \ insert j₁ D' = (B \ D').erase j₁ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
    have hfn : (fun ω ↦
        (∏ j ∈ insert j₁ D', ∑ d ∈ S j, F j d ω) * (∏ j ∈ B \ insert j₁ D', F j (e j) ω)) =
        fun ω ↦ ∑ d ∈ S j₁, (∏ j ∈ D', ∑ d' ∈ S j, F j d' ω) *
          (∏ j ∈ B \ D', F j (Function.update e j₁ d j) ω) := by
      ext ω
      rw [Finset.prod_insert hj₁D, hsdiff, mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [mul_left_comm]; congr 1
      rw [← Finset.mul_prod_erase (B \ D') (fun j ↦ F j (Function.update e j₁ d j) ω) hj₁BD',
        Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun j hj ↦
        congrArg (fun x ↦ F j x ω)
          (Function.update_of_ne (Finset.ne_of_mem_erase hj) d e).symm)
    rw [hfn]
    refine integrable_finsetSum (S j₁) fun d hd ↦
      ih ((Finset.subset_insert j₁ D').trans hDB) (Function.update e j₁ d) ?_
    rw [Fintype.mem_piFinset] at he ⊢
    intro j; rcases eq_or_ne j j₁ with rfl | hne
    · simpa using hSI j hd
    · simpa [hne] using he j

/-- **Multilinearity of `mixedCumulant` over finite sums**. -/
theorem mixedCumulant_finset_sum {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) {α : Fin k → Type*}
    (I : ∀ j : Fin k, Finset (α j)) (F : ∀ j : Fin k, α j → Ω → ℝ)
    (hint : ∀ (B : Finset (Fin k)) (a : ∀ j, α j),
      a ∈ Fintype.piFinset I → Integrable (fun ω ↦ ∏ j ∈ B, F j (a j) ω) μ) :
    mixedCumulant μ (fun j ω ↦ ∑ b ∈ I j, F j b ω) =
      ∑ a ∈ Fintype.piFinset I, mixedCumulant μ (fun j ↦ F j (a j)) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · by_cases hemp : ∃ j₀ : Fin k, I j₀ = ∅
    · obtain ⟨j₀, hj₀⟩ := hemp
      have hpi_emp : Fintype.piFinset I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
        have := Fintype.mem_piFinset.mp ha j₀; simp [hj₀] at this
      rw [hpi_emp, Finset.sum_empty]
      exact mixedCumulant_eq_zero_of_coord_eq_zero μ _ j₀ (by ext ω; simp [hj₀])
    · push Not at hemp
      suffices hT : ∀ (T : Finset (Fin k)) (c : ∀ j, α j), (∀ j, c j ∈ I j) →
          mixedCumulant μ (fun j ω ↦ ∑ b ∈ (if j ∈ T then I j else {c j}), F j b ω) =
            ∑ a ∈ Fintype.piFinset (fun j ↦ if j ∈ T then I j else {c j}),
              mixedCumulant μ (fun j ↦ F j (a j)) by
        simpa using hT Finset.univ (fun j ↦ (hemp j).choose) fun j ↦ (hemp j).choose_spec
      intro T
      induction T using Finset.induction with
      | empty =>
        intro c _
        have hpi_sing : Fintype.piFinset (fun j : Fin k ↦ ({c j} : Finset (α j))) = {c} := by
          ext a; simp [funext_iff]
        simp [hpi_sing]
      | insert j₀ T' hj₀T ih =>
        intro c hc
        let X₀ : Fin k → Ω → ℝ := fun j ω ↦ ∑ b ∈ (if j ∈ T' then I j else {c j}), F j b ω
        have hupd_lhs : (fun j ω ↦ ∑ b ∈ (if j ∈ insert j₀ T' then I j else {c j}), F j b ω) =
            Function.update X₀ j₀ (fun ω ↦ ∑ b ∈ I j₀, F j₀ b ω) := by
          ext j ω; rcases eq_or_ne j j₀ with rfl | hne <;> simp [X₀, *]
        have hupd_rhs : ∀ b : α j₀, Function.update X₀ j₀ (F j₀ b) =
            fun j ω ↦ ∑ d ∈ (if j ∈ T' then I j else {Function.update c j₀ b j}), F j d ω := by
          intro b; ext j ω; rcases eq_or_ne j j₀ with rfl | hne <;> simp [X₀, *]
        rw [hupd_lhs, mixedCumulant_update_finset_sum μ X₀ j₀ (I j₀) (F j₀)]
        · have hstep : ∀ b ∈ I j₀,
              mixedCumulant μ (Function.update X₀ j₀ (F j₀ b)) =
                ∑ a ∈ Fintype.piFinset (fun j ↦
                    if j ∈ T' then I j else {Function.update c j₀ b j}),
                  mixedCumulant μ (fun j ↦ F j (a j)) := fun b hb ↦ by
            rw [hupd_rhs b]
            refine ih (Function.update c j₀ b) fun j ↦ ?_
            rcases eq_or_ne j j₀ with rfl | hne
            · simpa using hb
            · simpa [hne] using hc j
          rw [Finset.sum_congr rfl hstep, Finset.sum_sigma' (I j₀)
            (fun x ↦ Fintype.piFinset fun j ↦ if j ∈ T' then I j else {Function.update c j₀ x j})
            (fun _ a ↦ mixedCumulant μ fun j ↦ F j (a j))]
          refine Finset.sum_nbij' (fun p ↦ p.2) (fun a ↦ ⟨a j₀, a⟩) ?_ ?_ ?_
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          · intro p hp
            rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
            rw [Fintype.mem_piFinset] at hp2 ⊢
            intro j; rcases eq_or_ne j j₀ with rfl | hne
            · have hpj := hp2 j
              simp only [hj₀T, ↓reduceIte, Function.update_self, Finset.mem_singleton] at hpj
              simpa [hpj] using hp1
            · simpa [hne] using hp2 j
          · intro a ha
            rw [Fintype.mem_piFinset] at ha
            refine Finset.mem_sigma.mpr ⟨by simpa using ha j₀, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
            rcases eq_or_ne j j₀ with rfl | hne
            · simp [hj₀T]
            · simpa [hne] using ha j
          · intro p hp
            have hpj := Fintype.mem_piFinset.mp (Finset.mem_sigma.mp hp).2 j₀
            simp only [hj₀T, ↓reduceIte, Function.update_self, Finset.mem_singleton] at hpj
            exact Sigma.ext hpj HEq.rfl
        · intro B _ b hb
          rw [hupd_rhs b]
          refine integrable_prod_finset_sum_of_subset (fun j ↦ ?_) hemp hint B
          by_cases hjT : j ∈ T'
          · simp [hjT]
          · simp only [hjT, ↓reduceIte, Finset.singleton_subset_iff]
            rcases eq_or_ne j j₀ with rfl | hne
            · simpa using hb
            · simpa [hne] using hc j

/-- Finite-discrete specialization of `mixedCumulant_finset_sum`. -/
theorem mixedCumulant_finset_sum_of_finite {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] {k : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    {α : Fin k → Type*} (I : ∀ j : Fin k, Finset (α j)) (F : ∀ j : Fin k, α j → Ω → ℝ) :
    mixedCumulant μ (fun j ω ↦ ∑ b ∈ I j, F j b ω) =
      ∑ a ∈ Fintype.piFinset I, mixedCumulant μ (fun j ↦ F j (a j)) :=
  mixedCumulant_finset_sum μ I F fun _ _ _ ↦ Integrable.of_finite

/-- **Expansion of classical cumulants of a finite sum into mixed cumulants**. -/
theorem cumulant_finset_sum_eq_sum_mixedCumulant {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset α) (Y : α → Ω → ℝ) (k : ℕ)
    (hsum : 0 ∈ interior (integrableExpSet (fun ω ↦ ∑ a ∈ s, Y a ω) μ))
    (hint : ∀ (B : Finset (Fin k)) (a : Fin k → α),
      a ∈ Fintype.piFinset (fun _ : Fin k ↦ s) →
        Integrable (fun ω ↦ ∏ j ∈ B, Y (a j) ω) μ) :
    cumulant (fun ω ↦ ∑ a ∈ s, Y a ω) k μ =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin k ↦ s), mixedCumulant μ (fun j ↦ Y (a j)) := by
  rw [← mixedCumulant_const_eq_cumulant hsum k]
  exact mixedCumulant_finset_sum μ (fun _ : Fin k ↦ s) (fun _ ↦ Y) hint

/-- Finite-discrete specialization of `cumulant_finset_sum_eq_sum_mixedCumulant`. -/
theorem cumulant_finset_sum_eq_sum_mixedCumulant_of_finite {Ω α : Type*} [MeasurableSpace Ω]
    [Finite Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset α) (Y : α → Ω → ℝ) (k : ℕ) :
    cumulant (fun ω ↦ ∑ a ∈ s, Y a ω) k μ =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin k ↦ s), mixedCumulant μ (fun j ↦ Y (a j)) :=
  cumulant_finset_sum_eq_sum_mixedCumulant s Y k
    (zero_mem_interior_integrableExpSet_of_finite μ _) fun _ _ _ ↦ Integrable.of_finite

/-- **Expansion of classical cumulants of a `Fintype` sum into mixed cumulants**. -/
theorem cumulant_fintype_sum_eq_sum_mixedCumulant {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : α → Ω → ℝ) (k : ℕ)
    (hsum : 0 ∈ interior (integrableExpSet (fun ω ↦ ∑ a : α, Y a ω) μ))
    (hint : ∀ (B : Finset (Fin k)) (a : Fin k → α),
      Integrable (fun ω ↦ ∏ j ∈ B, Y (a j) ω) μ) :
    cumulant (fun ω ↦ ∑ a : α, Y a ω) k μ =
      ∑ a : Fin k → α, mixedCumulant μ (fun j ↦ Y (a j)) := by
  simpa using cumulant_finset_sum_eq_sum_mixedCumulant Finset.univ Y k hsum fun B a _ ↦ hint B a

/-- Unconditional finite-discrete specialization of `cumulant_fintype_sum_eq_sum_mixedCumulant`. -/
theorem cumulant_fintype_sum_eq_sum_mixedCumulant_of_finite {Ω α : Type*} [MeasurableSpace Ω]
    [Finite Ω] [MeasurableSingletonClass Ω] [Fintype α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : α → Ω → ℝ) (k : ℕ) :
    cumulant (fun ω ↦ ∑ a : α, Y a ω) k μ =
      ∑ a : Fin k → α, mixedCumulant μ (fun j ↦ Y (a j)) :=
  cumulant_fintype_sum_eq_sum_mixedCumulant Y k
    (zero_mem_interior_integrableExpSet_of_finite μ _) fun _ _ ↦ Integrable.of_finite

end PartitionMobius

/-! ### Section 2: Method-of-Cumulants Weak Convergence and Central Moment Bounds -/

section CumulantLimits

/-- **Moment determinacy from interior exponential integrability at `0`**. -/
theorem isMomentDeterminate_of_zero_mem_interior_integrableExpSet
    {ν : ProbabilityMeasure ℝ}
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id (ν : Measure ℝ))) :
    IsMomentDeterminate ν := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hν)
  set a := r / 2
  have ha : 0 < a := half_pos hr
  have ha_pos : Integrable (fun x : ℝ ↦ Real.exp (a * x)) (ν : Measure ℝ) := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ha]
    exact half_lt_self hr)
  have ha_neg : Integrable (fun x : ℝ ↦ Real.exp ((-a) * x)) (ν : Measure ℝ) := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos ha]
    exact half_lt_self hr)
  have ha_abs : Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) (ν : Measure ℝ) :=
    (ha_pos.add ha_neg).mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx]; linarith [Real.exp_pos ((-a) * x)]
        · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (a * x)])
  have hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) :=
    integrable_pow_of_zero_mem_interior_integrableExpSet hν
  set M : ℝ := max 1 (∫ x : ℝ, Real.exp (a * |x|) ∂(ν : Measure ℝ))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  refine isMomentDeterminate_of_carleman hint
    (satisfiesCarlemanSeries_of_le_pow (m := fun k ↦ ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))
      (A := 2 * M * a⁻¹) (by positivity) fun n hn ↦ ?_)
  refine ⟨integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) n, ?_⟩
  have hpt : ∀ x : ℝ, x ^ (2 * n) ≤ (2 * a⁻¹ * (n : ℝ)) ^ (2 * n) * Real.exp (a * |x|) := by
    intro x
    have hm_pos : (0 : ℝ) < (2 * n : ℕ) := by positivity
    have h1 : a * |x| / (2 * n : ℕ) ≤ Real.exp (a * |x| / (2 * n : ℕ)) :=
      (le_add_of_nonneg_right zero_le_one).trans (by
        simpa [add_comm] using Real.add_one_le_exp (a * |x| / (2 * n : ℕ)))
    have h2 : (a * |x| / (2 * n : ℕ)) ^ (2 * n) ≤ Real.exp (a * |x|) := by
      calc (a * |x| / (2 * n : ℕ)) ^ (2 * n)
          ≤ (Real.exp (a * |x| / (2 * n : ℕ))) ^ (2 * n) :=
            pow_le_pow_left₀ (by positivity) h1 (2 * n)
        _ = Real.exp ((2 * n : ℕ) * (a * |x| / (2 * n : ℕ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (a * |x|) := by rw [mul_div_cancel₀ _ hm_pos.ne']
    have h3 := mul_le_mul_of_nonneg_left h2
      (pow_nonneg (by positivity : 0 ≤ a⁻¹ * (2 * n : ℕ)) (2 * n))
    have h4 : (a⁻¹ * (2 * n : ℕ)) ^ (2 * n) * (a * |x| / (2 * n : ℕ)) ^ (2 * n) = x ^ (2 * n) := by
      rw [← mul_pow]
      have hbase : (a⁻¹ * (2 * n : ℕ)) * (a * |x| / (2 * n : ℕ)) = |x| := by
        field_simp [ha.ne', hm_pos.ne']
      rw [hbase, (even_two_mul n).pow_abs]
    rw [h4] at h3; convert h3 using 2; push_cast; ring
  calc ∫ x : ℝ, x ^ (2 * n) ∂(ν : Measure ℝ)
      ≤ ∫ x : ℝ, (2 * a⁻¹ * (n : ℝ)) ^ (2 * n) * Real.exp (a * |x|) ∂(ν : Measure ℝ) :=
        integral_mono (hint (2 * n)) (ha_abs.const_mul _) hpt
    _ = (2 * a⁻¹ * (n : ℝ)) ^ (2 * n) * ∫ x : ℝ, Real.exp (a * |x|) ∂(ν : Measure ℝ) :=
        integral_const_mul _ _
    _ ≤ (2 * a⁻¹ * (n : ℝ)) ^ (2 * n) * M :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    _ ≤ (2 * a⁻¹ * (n : ℝ)) ^ (2 * n) * M ^ (2 * n) :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hM1 (by omega)) (by positivity)
    _ = (2 * M * a⁻¹ * (n : ℝ)) ^ (2 * n) := by rw [← mul_pow]; ring

/-- Recursive Bell polynomial sequence mapping a cumulant sequence `κ : ℕ → ℝ` (for `k ≥ 1`) to
the corresponding raw moment sequence. -/
def bellMoment (κ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | d + 1 => ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * bellMoment κ (d - i) * κ (i + 1)

/-- Base value `bellMoment κ 0 = 1`. -/
@[simp, grind =]
theorem bellMoment_zero (κ : ℕ → ℝ) : bellMoment κ 0 = 1 := by rw [bellMoment]

/-- Recursive step for `bellMoment κ (d + 1)`. -/
@[simp, grind =]
theorem bellMoment_succ (κ : ℕ → ℝ) (d : ℕ) :
    bellMoment κ (d + 1) =
      ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * bellMoment κ (d - i) * κ (i + 1) := by
  rw [bellMoment]

/-- `bellMoment κ d` depends only on `κ k` for `1 ≤ k ≤ d`. -/
theorem bellMoment_congr {κ₁ κ₂ : ℕ → ℝ} {d : ℕ}
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ d → κ₁ k = κ₂ k) :
    bellMoment κ₁ d = bellMoment κ₂ d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | m
    · simp
    · simp only [bellMoment_succ]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih (m - i) (by omega) (fun k hk1 _ ↦ h k hk1 (by omega)), h (i + 1) (by omega) (by omega)]

/-- On a probability space with `0 ∈ interior (integrableExpSet X μ)`, `moment X d μ` equals
`bellMoment (fun k ↦ cumulant X k μ) d`. -/
theorem moment_eq_bellMoment_cumulant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : 0 ∈ interior (integrableExpSet X μ)) (d : ℕ) :
    moment X d μ = bellMoment (fun k ↦ cumulant X k μ) d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | m
    · simp [moment_def]
    · rw [moment_succ_eq_sum_moment_mul_cumulant hX m, bellMoment_succ]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ih (m - i) (by omega)]

/-- Integral form of `moment_eq_bellMoment_cumulant`. -/
theorem integral_pow_eq_bellMoment_cumulant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : 0 ∈ interior (integrableExpSet X μ)) (d : ℕ) :
    (∫ ω, X ω ^ d ∂μ) = bellMoment (fun k ↦ cumulant X k μ) d := by
  simpa [moment_def] using moment_eq_bellMoment_cumulant hX d

/-- Pointwise convergence of cumulant sequences implies convergence of `bellMoment`. -/
theorem tendsto_bellMoment {ι : Type*} {l : Filter ι} {κs : ι → ℕ → ℝ} {κ : ℕ → ℝ}
    (hκ : ∀ k : ℕ, 1 ≤ k → Tendsto (fun m ↦ κs m k) l (𝓝 (κ k))) (d : ℕ) :
    Tendsto (fun m ↦ bellMoment (κs m) d) l (𝓝 (bellMoment κ d)) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | n
    · simp only [bellMoment_zero]; exact tendsto_const_nhds
    · simp only [bellMoment_succ]
      exact tendsto_finsetSum _ fun i _ ↦
        ((tendsto_const_nhds.mul (ih (n - i) (by omega))).mul (hκ (i + 1) (by omega)))

/-- Convergence of cumulants `cumulant (X m) k (μ m) → κ k` implies convergence of raw moments to
`bellMoment κ d`. -/
theorem tendsto_moment_bellMoment_of_tendsto_cumulant {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (μ m)] {X : ∀ m, Ω m → ℝ} {κ : ℕ → ℝ}
    (hX : ∀ᶠ m in l, 0 ∈ interior (integrableExpSet (X m) (μ m)))
    (hcum : ∀ k : ℕ, 1 ≤ k → Tendsto (fun m ↦ cumulant (X m) k (μ m)) l (𝓝 (κ k))) (d : ℕ) :
    Tendsto (fun m ↦ moment (X m) d (μ m)) l (𝓝 (bellMoment κ d)) :=
  (tendsto_bellMoment hcum d).congr'
    (hX.mono fun _ hm ↦ (moment_eq_bellMoment_cumulant hm d).symm)

/-- Convergence of cumulants of `(X m, μ m)` to those of `(id, ν)` implies convergence of all
polynomial moments. -/
theorem tendsto_integral_pow_of_tendsto_cumulant {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (μ m)] {X : ∀ m, Ω m → ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν))
    (hX : ∀ᶠ m in l, 0 ∈ interior (integrableExpSet (X m) (μ m)))
    (hcum : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun m ↦ cumulant (X m) k (μ m)) l (𝓝 (cumulant id k ν))) (d : ℕ) :
    Tendsto (fun m ↦ ∫ ω, X m ω ^ d ∂(μ m)) l (𝓝 (∫ x : ℝ, x ^ d ∂ν)) := by
  simpa [moment_def, ← integral_pow_eq_bellMoment_cumulant hν d] using
    tendsto_moment_bellMoment_of_tendsto_cumulant hX hcum d

private lemma tendsto_probabilityMeasure_of_tendsto_integral_pow_filter
    {ι : Type*} {l : Filter ι} {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hdet : IsMomentDeterminate ν)
    (hνs : ∀ k : ℕ, ∀ᶠ m in l, Integrable (fun x : ℝ ↦ x ^ k) (νs m : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun m ↦ ∫ x : ℝ, x ^ k ∂(νs m : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ)))) :
    Tendsto νs l (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, δ, hδ, hball⟩ :=
    exists_moment_ball_subset_integral_ball_of_isMomentDeterminate hdet f hε
  have hev_int : ∀ᶠ m in l, ∀ k ≤ 2 * K, Integrable (fun x : ℝ ↦ x ^ k) (νs m : Measure ℝ) :=
    (eventually_all_finite (Set.finite_Iic (2 * K))).mpr fun k _ ↦ hνs k
  have hev_close : ∀ᶠ m in l, ∀ k ≤ 2 * K,
      |∫ x : ℝ, x ^ k ∂(νs m : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ)| < δ :=
    (eventually_all_finite (Set.finite_Iic (2 * K))).mpr fun k _ ↦ by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hmom k) δ hδ
  filter_upwards [hev_int, hev_close] with m hm_int hm_close
  rw [Real.dist_eq]; exact hball (νs m) hm_int hm_close

/-- **Method of cumulants for probability measures along an arbitrary filter**. -/
theorem tendsto_probabilityMeasure_of_tendsto_cumulant {ι : Type*} {l : Filter ι}
    {νs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id (ν : Measure ℝ)))
    (hνs : ∀ᶠ m in l, (0 : ℝ) ∈ interior (integrableExpSet id (νs m : Measure ℝ)))
    (hcum : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun m ↦ cumulant id k (νs m : Measure ℝ)) l
        (𝓝 (cumulant id k (ν : Measure ℝ)))) :
    Tendsto νs l (𝓝 ν) :=
  tendsto_probabilityMeasure_of_tendsto_integral_pow_filter
    (isMomentDeterminate_of_zero_mem_interior_integrableExpSet hν)
    (fun k ↦ hνs.mono fun _ hm ↦ integrable_pow_of_zero_mem_interior_integrableExpSet hm k)
    (tendsto_integral_pow_of_tendsto_cumulant hν hνs hcum)

private lemma zero_mem_interior_integrableExpSet_id_map {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hmeas : AEMeasurable X μ)
    (hX : 0 ∈ interior (integrableExpSet X μ)) :
    (0 : ℝ) ∈ interior (integrableExpSet id (μ.map X)) := by
  have heq : integrableExpSet id (μ.map X) = integrableExpSet X μ := by
    ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
    exact integrable_map_measure (f := X) (g := fun y : ℝ ↦ Real.exp (t * y))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable hmeas
  rwa [heq]

/-! #### Gaussian central limit theorem from linear cumulant scaling -/

/-- Under a nontrivial filter `l` with `b m → +∞` and `(b m)⁻¹ * cumulant (U m) 2 (μ m) → φ₂`,
the limiting variance parameter satisfies `0 ≤ φ₂`. -/
theorem nonneg_of_tendsto_inv_mul_cumulant_two {ι : Type*} {l : Filter ι} [NeBot l]
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (μ m)] {U : ∀ m, Ω m → ℝ} {b : ι → ℝ} {φ₂ : ℝ}
    (hb : Tendsto b l atTop)
    (hU : ∀ᶠ m in l, 0 ∈ interior (integrableExpSet (U m) (μ m)))
    (h2 : Tendsto (fun m ↦ (b m)⁻¹ * cumulant (U m) 2 (μ m)) l (𝓝 φ₂)) :
    0 ≤ φ₂ := by
  refine ge_of_tendsto h2 ?_
  filter_upwards [hb.eventually_gt_atTop 0, hU] with m hbm hUm
  rw [cumulant_two_eq_variance hUm]
  exact mul_nonneg (inv_nonneg.mpr hbm.le) (variance_nonneg _ _)

/-- **Cumulant asymptotics under centering and `√b_m` normalization**. -/
theorem tendsto_cumulant_centered_div_sqrt {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (μ m)] {U : ∀ m, Ω m → ℝ} {b : ι → ℝ} {φ : ℕ → ℝ}
    (hb : Tendsto b l atTop)
    (hU : ∀ᶠ m in l, 0 ∈ interior (integrableExpSet (U m) (μ m)))
    (hcum : ∀ k : ℕ, 2 ≤ k →
      Tendsto (fun m ↦ (b m)⁻¹ * cumulant (U m) k (μ m)) l (𝓝 (φ k))) (k : ℕ) :
    Tendsto
      (fun m ↦ cumulant (fun ω ↦ (U m ω - ∫ ω', U m ω' ∂(μ m)) / Real.sqrt (b m)) k (μ m))
      l (𝓝 (if k = 2 then φ 2 else 0)) := by
  have hfn_eq : ∀ m, (fun ω ↦ (U m ω - ∫ ω', U m ω' ∂(μ m)) / Real.sqrt (b m)) =
      fun ω ↦ (Real.sqrt (b m))⁻¹ * (U m ω + -(∫ ω', U m ω' ∂(μ m))) := fun m ↦ by
    ext ω; rw [sub_eq_add_neg, div_eq_mul_inv, mul_comm]
  rcases k with _ | _ | _ | r
  · simpa using tendsto_const_nhds
  · simp only [Nat.reduceEqDiff, ↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hU] with m hUm
    rw [hfn_eq m, cumulant_const_mul (zero_mem_interior_integrableExpSet_add_const hUm _) _ 1,
      cumulant_add_const_one hUm, cumulant_one_eq_integral hUm]; ring
  · simp only [↓reduceIte]
    refine (hcum 2 le_rfl).congr' ?_
    filter_upwards [hb.eventually_gt_atTop 0, hU] with m hbm hUm
    rw [hfn_eq m, cumulant_const_mul (zero_mem_interior_integrableExpSet_add_const hUm _) _ 2,
      cumulant_add_const_of_two_le hUm _ le_rfl, inv_pow, Real.sq_sqrt hbm.le]
  · rw [ite_eq_right (by omega : r + 3 ≠ 2)]
    have hsqrt_atTop : Tendsto (fun m ↦ Real.sqrt (b m)) l atTop :=
      tendsto_atTop.mpr fun B ↦ (hb.eventually_ge_atTop (max B 0 ^ 2)).mono fun m hm ↦ by
        have h := Real.sqrt_le_sqrt hm
        rw [Real.sqrt_sq (le_max_right B 0)] at h
        exact (le_max_left B 0).trans h
    have hsqrt_inv : Tendsto (fun m ↦ ((Real.sqrt (b m)) ^ (r + 1))⁻¹) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (Nat.succ_ne_zero r)).comp hsqrt_atTop)
    have hprod := hsqrt_inv.mul (hcum (r + 3) (by omega))
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hb.eventually_gt_atTop 0, hU] with m hbm hUm
    rw [hfn_eq m, cumulant_const_mul (zero_mem_interior_integrableExpSet_add_const hUm _) _ (r + 3),
      cumulant_add_const_of_two_le hUm _ (by omega)]
    have hpow : ((Real.sqrt (b m))⁻¹) ^ (r + 3) =
        ((Real.sqrt (b m)) ^ (r + 1))⁻¹ * (b m)⁻¹ := by
      rw [inv_pow, show r + 3 = 2 + (r + 1) by ring, pow_add, Real.sq_sqrt hbm.le,
        mul_inv, mul_comm]
    rw [hpow, mul_assoc]

/-- **Gaussian central limit theorem under linear cumulant scaling**. -/
theorem tendsto_map_centered_div_sqrt_gaussianReal {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (μ m)] {U : ∀ m, Ω m → ℝ} {b : ι → ℝ} {φ : ℕ → ℝ}
    (hmeas : ∀ m, AEMeasurable (U m) (μ m)) (hb : Tendsto b l atTop)
    (hU : ∀ᶠ m in l, 0 ∈ interior (integrableExpSet (U m) (μ m)))
    (hcum : ∀ k : ℕ, 2 ≤ k →
      Tendsto (fun m ↦ (b m)⁻¹ * cumulant (U m) k (μ m)) l (𝓝 (φ k))) :
    Tendsto
      (fun m ↦ ((μ m).map
        (fun ω ↦ (U m ω - ∫ ω', U m ω' ∂(μ m)) / Real.sqrt (b m))).toProbabilityMeasure)
      l (𝓝 (gaussianReal 0 (Real.toNNReal (φ 2))).toProbabilityMeasure) := by
  rcases eq_or_ne l ⊥ with rfl | hl
  · exact tendsto_bot
  · have : NeBot l := ⟨hl⟩
    have hφ2_nn : 0 ≤ φ 2 := nonneg_of_tendsto_inv_mul_cumulant_two hb hU (hcum 2 le_rfl)
    set v : ℝ≥0 := Real.toNNReal (φ 2)
    have hv_coe : (v : ℝ) = φ 2 := Real.coe_toNNReal (φ 2) hφ2_nn
    refine tendsto_probabilityMeasure_of_tendsto_cumulant
      (by change (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 v)); simp) ?_ ?_
    · filter_upwards [hU] with m hUm
      refine zero_mem_interior_integrableExpSet_id_map (((hmeas m).sub_const _).div_const _) ?_
      have hfn : (fun ω ↦ (U m ω - ∫ ω', U m ω' ∂(μ m)) / Real.sqrt (b m)) =
          fun ω ↦ (Real.sqrt (b m))⁻¹ * (U m ω + -(∫ ω', U m ω' ∂(μ m))) := by
        ext ω; rw [sub_eq_add_neg, div_eq_mul_inv, mul_comm]
      rw [hfn]
      exact zero_mem_interior_integrableExpSet_const_mul
        (zero_mem_interior_integrableExpSet_add_const hUm _) _
    · intro k hk
      have hlim := tendsto_cumulant_centered_div_sqrt hb hU hcum k
      have hg : cumulant id k (gaussianReal 0 v) = if k = 2 then φ 2 else 0 := by
        rcases eq_or_ne k 1 with rfl | hk1
        · simp
        · rcases eq_or_ne k 2 with rfl | hk2
          · simp [hv_coe]
          · rw [cumulant_id_gaussianReal_of_three_le 0 v (by omega), ite_eq_right hk2]
      change Tendsto _ l (𝓝 (cumulant id k (gaussianReal 0 v)))
      rw [hg]
      exact hlim.congr fun m ↦ (cumulant_id_map (((hmeas m).sub_const _).div_const _) k).symm

/-! #### Poisson and compound Poisson cumulants, moments, and weak convergence -/

/-- The real-valued Poisson law `(poissonMeasure r).map Nat.cast` has `0` in the interior of its
exponential-integrability domain. -/
theorem zero_mem_interior_integrableExpSet_map_natCast_poissonMeasure (r : ℝ≥0) :
    (0 : ℝ) ∈ interior (integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) := by
  change (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ ↦ x) Po(ℝ, r)); simp

private lemma iteratedDeriv_exp_zero (k : ℕ) : iteratedDeriv k Real.exp 0 = 1 := by
  have heq : iteratedDeriv k Real.exp = Real.exp := by
    induction k with
    | zero => rfl
    | succ n ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
  rw [heq, Real.exp_zero]

/-- Every cumulant of order `k ≥ 1` of `(poissonMeasure r).map Nat.cast` equals `r`. -/
@[simp]
theorem cumulant_id_map_natCast_poissonMeasure (r : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    cumulant id k ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = (r : ℝ) := by
  have hcgf : cgf id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) =
      fun t ↦ (r : ℝ) * Real.exp t + -(r : ℝ) := by
    ext t; change cgf (fun x : ℝ ↦ x) Po(ℝ, r) t = _; rw [cgf_id_map_cast_poissonMeasure]; ring
  rw [cumulant_def, hcgf, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_exp_zero, iteratedDeriv_const,
    ite_eq_right (by omega : ¬ k = 0)]
  ring

/-- **Cumulant-to-Poisson weak convergence theorem**. -/
theorem tendsto_map_poissonMeasure_of_tendsto_cumulant {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (μ m)] {X : ∀ m, Ω m → ℝ}
    (hmeas : ∀ m, AEMeasurable (X m) (μ m)) (r : ℝ≥0)
    (hX : ∀ᶠ m in l, 0 ∈ interior (integrableExpSet (X m) (μ m)))
    (hcum : ∀ k : ℕ, 1 ≤ k → Tendsto (fun m ↦ cumulant (X m) k (μ m)) l (𝓝 (r : ℝ))) :
    Tendsto (fun m ↦ ((μ m).map (X m)).toProbabilityMeasure)
      l (𝓝 ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)).toProbabilityMeasure) := by
  refine tendsto_probabilityMeasure_of_tendsto_cumulant
    (zero_mem_interior_integrableExpSet_map_natCast_poissonMeasure r)
    (hX.mono fun m hm ↦ zero_mem_interior_integrableExpSet_id_map (hmeas m) hm) fun k hk ↦ ?_
  change Tendsto _ l (𝓝 (cumulant id k ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))))
  rw [cumulant_id_map_natCast_poissonMeasure r hk]
  exact (hcum k hk).congr fun m ↦ (cumulant_id_map (hmeas m) k).symm

/-- Interior exponential integrability at `0` transfers from `ν` to `compoundPoissonMeasure r ν`. -/
theorem zero_mem_interior_integrableExpSet_compoundPoissonMeasure {ν : Measure ℝ} [SFinite ν]
    (r : ℝ≥0) (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν)) :
    (0 : ℝ) ∈ interior (integrableExpSet id (compoundPoissonMeasure r ν)) := by
  have hdom := integrableExpSet_compoundPoissonMeasure (μ := ν) r
    (f := AddMonoidHom.id ℝ) measurable_id
  simp only [AddMonoidHom.coe_id] at hdom
  rw [hdom]; by_cases hr : r = 0 <;> simp [hr, hν]

/-- **Cumulants of a compound Poisson law**: for `k ≥ 1`,
`cumulant id k (compoundPoissonMeasure r ν) = r * ∫ x, x ^ k ∂ν`. -/
theorem cumulant_id_compoundPoissonMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν)) (r : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    cumulant id k (compoundPoissonMeasure r ν) = (r : ℝ) * ∫ x : ℝ, x ^ k ∂ν := by
  have hcp := zero_mem_interior_integrableExpSet_compoundPoissonMeasure r hν
  have hev : cgf id (compoundPoissonMeasure r ν) =ᶠ[𝓝 0]
      fun t ↦ (r : ℝ) * mgf id ν t + -(r : ℝ) := by
    filter_upwards [isOpen_interior.eventually_mem hcp] with t ht
    have hc := cgf_compoundPoissonMeasure (μ := ν) r (f := AddMonoidHom.id ℝ)
      measurable_id (interior_subset ht)
    simp only [AddMonoidHom.coe_id] at hc; rw [hc]; ring
  have hM : ContDiffAt ℝ k (mgf id ν) 0 := contDiffAt_mgf_of_mem_interior hν
  rw [cumulant_def, hev.iteratedDeriv_eq k,
    iteratedDeriv_fun_add ((contDiffAt_const (c := (r : ℝ))).mul hM) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_mgf_zero_eq_moment hν k, iteratedDeriv_const,
    ite_eq_right (by omega : ¬ k = 0)]
  simp [moment_def]

/-- **Cumulant-to-compound-Poisson weak convergence theorem**. -/
theorem tendsto_map_compoundPoissonMeasure_of_tendsto_cumulant {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (μ m)] {X : ∀ m, Ω m → ℝ}
    (hmeas : ∀ m, AEMeasurable (X m) (μ m)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν)) (r : ℝ≥0)
    (hX : ∀ᶠ m in l, 0 ∈ interior (integrableExpSet (X m) (μ m)))
    (hcum : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun m ↦ cumulant (X m) k (μ m)) l (𝓝 ((r : ℝ) * ∫ x : ℝ, x ^ k ∂ν))) :
    Tendsto (fun m ↦ ((μ m).map (X m)).toProbabilityMeasure)
      l (𝓝 (compoundPoissonMeasure r ν).toProbabilityMeasure) := by
  refine tendsto_probabilityMeasure_of_tendsto_cumulant
    (zero_mem_interior_integrableExpSet_compoundPoissonMeasure r hν)
    (hX.mono fun m hm ↦ zero_mem_interior_integrableExpSet_id_map (hmeas m) hm) fun k hk ↦ ?_
  change Tendsto _ l (𝓝 (cumulant id k (compoundPoissonMeasure r ν)))
  rw [cumulant_id_compoundPoissonMeasure hν r hk]
  exact (hcum k hk).congr fun m ↦ (cumulant_id_map (hmeas m) k).symm

private def symmClamp (M x : ℝ) : ℝ := max (-M) (min M x)

private lemma continuous_symmClamp (M : ℝ) : Continuous (symmClamp M) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_symmClamp_le_bound {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |symmClamp M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_symmClamp_le_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |symmClamp M x| ≤ |x| := by
  refine abs_le.mpr ⟨?_, max_le (by linarith [abs_nonneg x])
    ((min_le_right M x).trans (le_abs_self x))⟩
  rcases le_or_gt (-M) (min M x) with h | h
  · rw [symmClamp, max_eq_right h]
    exact le_min ((neg_nonpos.mpr (abs_nonneg x)).trans hM) (neg_abs_le x)
  · rw [symmClamp, max_eq_left h.le]
    have hxM : x < -M := (min_lt_iff.mp h).resolve_left (by linarith)
    linarith [neg_abs_le x]

private lemma symmClamp_eq_self_of_abs_le {M x : ℝ} (hx : |x| ≤ M) : symmClamp M x = x := by
  rcases abs_le.mp hx with ⟨h1, h2⟩; rw [symmClamp, min_eq_right h2, max_eq_right h1]

private lemma integrable_pow_of_memLp_id {μ₀ : Measure ℝ} {d : ℕ} (hd : 0 < d)
    (hLp : MemLp id (d : ℝ≥0∞) μ₀) : Integrable (fun x : ℝ ↦ x ^ d) μ₀ := by
  have h := hLp.integrable_norm_rpow (Nat.cast_ne_zero.mpr hd.ne') (ENNReal.natCast_ne_top d)
  exact (by simpa [Real.norm_eq_abs] using h : Integrable (fun x : ℝ ↦ |x| ^ d) μ₀).mono'
    (continuous_id.pow d).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_pow])

/-- **Polynomial moments of `compoundPoissonMeasure` without exponential-moment assumptions**. -/
theorem integral_pow_compoundPoissonMeasure_eq_bellMoment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ k : ℕ, 1 ≤ k → Integrable (fun x : ℝ ↦ x ^ k) ν) (r : ℝ≥0) (d : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ d) (compoundPoissonMeasure r ν) ∧
      (∫ x : ℝ, x ^ d ∂(compoundPoissonMeasure r ν)) =
        bellMoment (fun k ↦ if k = 0 then 0 else (r : ℝ) * ∫ x : ℝ, x ^ k ∂ν) d := by
  have hν_abs : ∀ k : ℕ, Integrable (fun x : ℝ ↦ |x| ^ k) ν := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · refine ((integrable_const (1 : ℝ)).add (hν (2 * k) (by omega))).mono'
        (continuous_abs.pow k).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow, abs_abs]
      have hx2 : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k
      rcases le_or_gt |x| 1 with hx | hx
      · linarith [pow_le_one₀ (abs_nonneg x) hx (n := k)]
      · have hle : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hx.le (by omega)
        rw [(even_two_mul k).pow_abs x] at hle; linarith
  have hLp_ν_of_pos : ∀ {k : ℕ}, 0 < k → MemLp id (k : ℝ≥0∞) ν := fun {k} hk ↦ by
    rw [← integrable_norm_rpow_iff aemeasurable_id.aestronglyMeasurable
      (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k)]
    simpa [Real.norm_eq_abs] using hν_abs k
  have hcp_int : Integrable (fun x : ℝ ↦ x ^ d) (compoundPoissonMeasure r ν) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact integrable_pow_of_memLp_id hd (memLp_id_compoundPoissonMeasure
        (ENNReal.natCast_ne_top d) (hLp_ν_of_pos hd) r)
  refine ⟨hcp_int, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [probReal_univ]
  · let νM : ℕ → Measure ℝ := fun M ↦ ν.map (symmClamp (M : ℝ))
    have hνM_exp : ∀ M : ℕ, (0 : ℝ) ∈ interior (integrableExpSet id (νM M)) := fun M ↦ by
      have huniv : integrableExpSet id (νM M) = Set.univ := by
        ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, id_eq, νM]
        refine (integrable_map_measure (f := symmClamp (M : ℝ)) (g := fun y : ℝ ↦ Real.exp (t * y))
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
          (continuous_symmClamp M).aemeasurable).mpr ?_
        refine (integrable_const (Real.exp (|t| * (M : ℝ)))).mono'
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_symmClamp M))).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul_of_nonneg_left (abs_symmClamp_le_bound (Nat.cast_nonneg M) x)
            (abs_nonneg t))))
      simp [huniv]
    have hM_eq : ∀ M : ℕ, (∫ x : ℝ, x ^ d ∂(compoundPoissonMeasure r (νM M))) =
        bellMoment (fun k ↦ if k = 0 then 0 else (r : ℝ) * ∫ x : ℝ, x ^ k ∂(νM M)) d := fun M ↦ by
      have hbell := integral_pow_eq_bellMoment_cumulant
        (zero_mem_interior_integrableExpSet_compoundPoissonMeasure r (hνM_exp M)) d
      simp only [id_eq] at hbell; rw [hbell]
      exact bellMoment_congr fun k hk1 _ ↦ by
        rw [ite_eq_right (by omega : ¬ k = 0), cumulant_id_compoundPoissonMeasure (hνM_exp M) r hk1]
    have hrhs_tend : Tendsto
        (fun M : ℕ ↦ bellMoment (fun k ↦ if k = 0 then 0 else (r : ℝ) * ∫ x : ℝ, x ^ k ∂(νM M)) d)
        atTop (𝓝 (bellMoment (fun k ↦ if k = 0 then 0 else (r : ℝ) * ∫ x : ℝ, x ^ k ∂ν) d)) := by
      refine tendsto_bellMoment (fun k hk1 ↦ ?_) d
      simp only [ite_eq_right (by omega : ¬ k = 0)]
      refine Tendsto.const_mul (r : ℝ) ?_
      simp_rw [show ∀ M : ℕ, (∫ x : ℝ, x ^ k ∂(νM M)) = ∫ x : ℝ, (symmClamp (M : ℝ) x) ^ k ∂ν from
        fun M ↦ integral_map (continuous_symmClamp M).aemeasurable
          (continuous_id.pow k).aestronglyMeasurable]
      refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ |x| ^ k)
        (fun M ↦ ((continuous_symmClamp M).pow k).aestronglyMeasurable) (hν_abs k)
        (fun M ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_symmClamp_le_abs (Nat.cast_nonneg M) x) k)
        (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with M hM
      rw [symmClamp_eq_self_of_abs_le ((Nat.le_ceil |x|).trans (Nat.cast_le.mpr hM))]
    have hlhs_tend : Tendsto
        (fun M : ℕ ↦ ∫ x : ℝ, x ^ d ∂(compoundPoissonMeasure r (νM M)))
        atTop (𝓝 (∫ x : ℝ, x ^ d ∂(compoundPoissonMeasure r ν))) := by
      let piMeas : ∀ n : ℕ, Measure (Fin n → ℝ) := fun n ↦ Measure.pi (fun _ : Fin n ↦ ν)
      have hconv_eq : ∀ (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] (n : ℕ),
          Integrable (fun x : ℝ ↦ x ^ d) (μ₀.convolutionPower n) →
          (∫ x : ℝ, x ^ d ∂(μ₀.convolutionPower n)) =
            ∫ y : Fin n → ℝ, (∑ i : Fin n, y i) ^ d ∂(Measure.pi fun _ : Fin n ↦ μ₀) :=
        fun μ₀ _ n hint0 ↦ ((μ₀.hasLaw_sum_pi_convolutionPower n).integral_comp
          (f := fun x : ℝ ↦ x ^ d) hint0.aestronglyMeasurable).symm
      have hpi_dom_int : ∀ n : ℕ,
          Integrable (fun y : Fin n → ℝ ↦ (∑ i : Fin n, |y i|) ^ d) (piMeas n) := fun n ↦ by
        have hLp_abs : MemLp (fun x : ℝ ↦ |x|) (d : ℝ≥0∞) ν := by
          rw [← integrable_norm_rpow_iff continuous_abs.aestronglyMeasurable
            (Nat.cast_ne_zero.mpr hd.ne') (ENNReal.natCast_ne_top d)]
          simpa [Real.norm_eq_abs] using hν_abs d
        have h := (memLp_finsetSum Finset.univ fun i _ ↦ hLp_abs.comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin n ↦ ν) i)).integrable_norm_rpow
          (Nat.cast_ne_zero.mpr hd.ne') (ENNReal.natCast_ne_top d)
        exact h.congr (ae_of_all _ fun y ↦ by
          dsimp only [Function.comp_apply, Function.eval]
          rw [ENNReal.toReal_natCast,
            Real.norm_of_nonneg (Finset.sum_nonneg fun (i : Fin n) _ ↦ abs_nonneg (y i)),
            Real.rpow_natCast])
      have hpi_dom_bound : ∀ n : ℕ, (∫ y : Fin n → ℝ, (∑ i : Fin n, |y i|) ^ d ∂(piMeas n)) ≤
          (n : ℝ) ^ d * ∫ x : ℝ, |x| ^ d ∂ν := fun n ↦ by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        have heval : ∀ i : Fin n, Integrable (fun y : Fin n → ℝ ↦ |y i| ^ d) (piMeas n) :=
          fun _ ↦ integrable_comp_eval (μ := fun _ : Fin n ↦ ν) (hν_abs d)
        calc (∫ y : Fin n → ℝ, (∑ i : Fin n, |y i|) ^ d ∂(piMeas n))
            ≤ ∫ y : Fin n → ℝ, (n : ℝ) ^ ((d : ℝ) - 1) * ∑ i : Fin n, |y i| ^ d ∂(piMeas n) :=
              integral_mono (hpi_dom_int n) ((integrable_finsetSum _ fun i _ ↦ heval i).const_mul _)
                fun y ↦ by
                  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
                    (f := fun i : Fin n ↦ |y i|) hd1 fun _ _ ↦ abs_nonneg _
                  simp only [Finset.card_univ, Fintype.card_fin, Real.rpow_natCast] at h
                  exact h
          _ = (n : ℝ) ^ d * ∫ x : ℝ, |x| ^ d ∂ν := by
              have hi_eq : ∀ i ∈ (Finset.univ : Finset (Fin n)),
                  (∫ y : Fin n → ℝ, |y i| ^ d ∂(piMeas n)) = ∫ x : ℝ, |x| ^ d ∂ν := fun i _ ↦ by
                have hmp := (measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq
                have hm := integral_map (μ := piMeas n) (measurable_pi_apply i).aemeasurable
                  (f := fun x : ℝ ↦ |x| ^ d) (by rw [hmp]; exact (hν_abs d).aestronglyMeasurable)
                rw [hmp] at hm; exact hm.symm
              rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ heval i,
                Finset.sum_congr rfl hi_eq]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc]; congr 1
              have hrp := Real.rpow_add_one' (Nat.cast_nonneg n) (by linarith : (d : ℝ) - 1 + 1 ≠ 0)
              rw [sub_add_cancel, Real.rpow_natCast] at hrp; exact hrp.symm
      have hclamp_bound : ∀ (M n : ℕ) (y : Fin n → ℝ),
          |(∑ i : Fin n, symmClamp (M : ℝ) (y i)) ^ d| ≤ (∑ i : Fin n, |y i|) ^ d := fun M _ y ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ abs_symmClamp_le_abs (Nat.cast_nonneg M) (y i))) d
      have hconvM_eq : ∀ (M n : ℕ),
          (∫ x : ℝ, x ^ d ∂((νM M).convolutionPower n)) =
            ∫ y : Fin n → ℝ, (∑ i : Fin n, symmClamp (M : ℝ) (y i)) ^ d ∂(piMeas n) :=
        fun M n ↦ by
          have hint_n := integrable_pow_of_memLp_id hd ((νM M).memLp_id_convolutionPower
            (memLp_of_mem_interior_integrableExpSet (hνM_exp M) d) n)
          have hmap_pi : Measure.pi (fun _ : Fin n ↦ νM M) =
              (piMeas n).map (fun y (i : Fin n) ↦ symmClamp (M : ℝ) (y i)) :=
            (Measure.pi_map_pi (fun _ : Fin n ↦ (continuous_symmClamp M).aemeasurable)).symm
          rw [hconv_eq (νM M) n hint_n, hmap_pi]
          exact integral_map (Measurable.of_eval fun i : Fin n ↦
              (continuous_symmClamp M).measurable.comp (measurable_pi_apply i)).aemeasurable
            ((continuous_finsetSum Finset.univ fun i _ ↦
              continuous_apply i).pow d).aestronglyMeasurable
      have hconv_lim : ∀ n : ℕ, Tendsto
          (fun M : ℕ ↦ ∫ x : ℝ, x ^ d ∂((νM M).convolutionPower n))
          atTop (𝓝 (∫ x : ℝ, x ^ d ∂(ν.convolutionPower n))) := fun n ↦ by
        simp_rw [hconvM_eq _ n, hconv_eq ν n (integrable_pow_of_memLp_id hd
          (ν.memLp_id_convolutionPower (hLp_ν_of_pos hd) n))]
        refine tendsto_integral_of_dominated_convergence
          (fun y : Fin n → ℝ ↦ (∑ i : Fin n, |y i|) ^ d)
          (fun M ↦ ((continuous_finsetSum Finset.univ fun i _ ↦
            (continuous_symmClamp M).comp (continuous_apply i)).pow d).aestronglyMeasurable)
          (hpi_dom_int n) (fun M ↦ ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs]; exact hclamp_bound M n y)
          (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ?_)
        filter_upwards [eventually_ge_atTop (Finset.univ.sup fun i : Fin n ↦ ⌈|y i|⌉₊)] with M hM
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (symmClamp_eq_self_of_abs_le ((Nat.le_ceil |y i|).trans
          (Nat.cast_le.mpr ((Finset.le_sup (Finset.mem_univ i)).trans hM)))).symm
      have hbind_M : ∀ M : ℕ, (∫ x : ℝ, x ^ d ∂(compoundPoissonMeasure r (νM M))) =
          ∫ n : ℕ, (∫ x : ℝ, x ^ d ∂((νM M).convolutionPower n)) ∂(poissonMeasure r) := fun M ↦ by
        have hint_M : Integrable (fun x : ℝ ↦ x ^ d) (compoundPoissonMeasure r (νM M)) := by
          simpa only [id_eq] using integrable_pow_of_zero_mem_interior_integrableExpSet
            (zero_mem_interior_integrableExpSet_compoundPoissonMeasure r (hνM_exp M)) d
        rw [compoundPoissonMeasure_def] at hint_M ⊢
        exact Measure.integral_bind Measurable.of_discrete.aemeasurable hint_M
      have hbind_ν : (∫ x : ℝ, x ^ d ∂(compoundPoissonMeasure r ν)) =
          ∫ n : ℕ, (∫ x : ℝ, x ^ d ∂(ν.convolutionPower n)) ∂(poissonMeasure r) := by
        have hint_ν := hcp_int
        rw [compoundPoissonMeasure_def] at hint_ν ⊢
        exact Measure.integral_bind Measurable.of_discrete.aemeasurable hint_ν
      simp_rw [hbind_M, hbind_ν]
      refine tendsto_integral_of_dominated_convergence
        (fun n : ℕ ↦ (n : ℝ) ^ d * ∫ x : ℝ, |x| ^ d ∂ν)
        (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
        (by simpa [Real.rpow_natCast] using
          (integrable_natCast_rpow_poissonMeasure r (Nat.cast_nonneg d)).mul_const _)
        (fun M ↦ ae_of_all _ fun n ↦ ?_) (ae_of_all _ hconv_lim)
      rw [hconvM_eq M n, Real.norm_eq_abs]
      have hclamp_int : Integrable
          (fun y : Fin n → ℝ ↦ |(∑ i : Fin n, symmClamp (M : ℝ) (y i)) ^ d|) (piMeas n) :=
        (hpi_dom_int n).mono'
          (((continuous_finsetSum Finset.univ fun i _ ↦
            (continuous_symmClamp M).comp (continuous_apply i)).pow d).abs).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hclamp_bound M n y)
      exact abs_integral_le_integral_abs.trans
        ((integral_mono hclamp_int (hpi_dom_int n) (hclamp_bound M n)).trans (hpi_dom_bound n))
    exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun M ↦ (hM_eq M).symm)

/-! #### Central moment growth and Markov `(2p)`-th moment tail bounds -/

private def bellCentralBound (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | d + 1 =>
      1 + ∑ i ∈ Finset.Icc 1 d,
        (d.choose i : ℝ) * bellCentralBound C (d - i) * max (C (i + 1)) 0

private lemma one_le_bellCentralBound (C : ℕ → ℝ) (n : ℕ) : 1 ≤ bellCentralBound C n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | d
    · rw [bellCentralBound]
    · rw [bellCentralBound]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun i hi ↦ ?_)
      have hid : i ≤ d := (Finset.mem_Icc.mp hi).2
      have h1 : (0 : ℝ) ≤ bellCentralBound C (d - i) :=
        (zero_le_one : (0 : ℝ) ≤ 1).trans (ih (d - i) (by omega))
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) (le_max_right (C (i + 1)) (0 : ℝ))

private lemma abs_bellMoment_le_of_one_eq_zero {κ C : ℕ → ℝ} {b : ℝ} (n : ℕ)
    (hκ1 : κ 1 = 0) (hb : 1 ≤ b) (hκ : ∀ k ∈ Finset.Icc 2 n, |κ k| ≤ C k * b) :
    |bellMoment κ n| ≤ bellCentralBound C n * b ^ (n / 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | d
    · simp [bellCentralBound]
    · have hrange : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [bellMoment_succ, hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 d),
        hκ1, mul_zero, zero_add]
      have hb0 : 0 ≤ b := (zero_le_one : (0 : ℝ) ≤ 1).trans hb
      calc |∑ i ∈ Finset.Icc 1 d, (d.choose i : ℝ) * bellMoment κ (d - i) * κ (i + 1)|
          ≤ ∑ i ∈ Finset.Icc 1 d, |(d.choose i : ℝ) * bellMoment κ (d - i) * κ (i + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Icc 1 d,
              ((d.choose i : ℝ) * bellCentralBound C (d - i) * max (C (i + 1)) 0) *
                b ^ ((d + 1) / 2) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rcases Finset.mem_Icc.mp hi with ⟨hi1, hid⟩
            rw [abs_mul, abs_mul, Nat.abs_cast]
            have hrec_i := ih (d - i) (by omega) fun k hk ↦
              hκ k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
                have := (Finset.mem_Icc.mp hk).2; omega⟩)
            have hκ_i : |κ (i + 1)| ≤ max (C (i + 1)) 0 * b :=
              (hκ (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) hb0)
            have hpow_le : b ^ ((d - i) / 2) * b ≤ b ^ ((d + 1) / 2) := by
              rw [← pow_succ]; exact pow_le_pow_right₀ hb (by omega)
            have h1_nn : (0 : ℝ) ≤ bellCentralBound C (d - i) :=
              (zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_bellCentralBound C _)
            have hfull_nn :
                (0 : ℝ) ≤ (d.choose i : ℝ) * bellCentralBound C (d - i) * max (C (i + 1)) 0 :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1_nn) (le_max_right (C (i + 1)) (0 : ℝ))
            calc (d.choose i : ℝ) * |bellMoment κ (d - i)| * |κ (i + 1)|
                ≤ (d.choose i : ℝ) * (bellCentralBound C (d - i) * b ^ ((d - i) / 2)) *
                    (max (C (i + 1)) 0 * b) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hrec_i (Nat.cast_nonneg _)) hκ_i
                    (abs_nonneg _)
                    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h1_nn (pow_nonneg hb0 _)))
              _ = ((d.choose i : ℝ) * bellCentralBound C (d - i) * max (C (i + 1)) 0) *
                    (b ^ ((d - i) / 2) * b) := by ring
              _ ≤ ((d.choose i : ℝ) * bellCentralBound C (d - i) * max (C (i + 1)) 0) *
                    b ^ ((d + 1) / 2) :=
                  mul_le_mul_of_nonneg_left hpow_le hfull_nn
        _ = (∑ i ∈ Finset.Icc 1 d,
              (d.choose i : ℝ) * bellCentralBound C (d - i) * max (C (i + 1)) 0) *
              b ^ ((d + 1) / 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ bellCentralBound C (d + 1) * b ^ ((d + 1) / 2) := by
            rw [bellCentralBound]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (pow_nonneg hb0 _)

/-- **Central moment `O(b_m^{⌊d/2⌋})` bound under linear cumulant growth**. -/
theorem eventually_abs_centralMoment_le_pow_of_cumulant_le {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (μ m)] {X : ∀ m, Ω m → ℝ} {b : ι → ℝ} {C : ℕ → ℝ} (d : ℕ)
    (hX : ∀ᶠ m in l, 0 ∈ interior (integrableExpSet (X m) (μ m))) (hb : ∀ᶠ m in l, 1 ≤ b m)
    (hcum : ∀ k ∈ Finset.Icc 2 d, ∀ᶠ m in l, |cumulant (X m) k (μ m)| ≤ C k * b m) :
    ∃ K > 0, ∀ᶠ m in l, |centralMoment (X m) d (μ m)| ≤ K * (b m) ^ (d / 2) := by
  refine ⟨bellCentralBound C d, zero_lt_one.trans_le (one_le_bellCentralBound C d), ?_⟩
  have hcum_all : ∀ᶠ m in l, ∀ k ∈ Finset.Icc 2 d, |cumulant (X m) k (μ m)| ≤ C k * b m := by
    simpa using (eventually_all_finite (Finset.Icc 2 d).finite_toSet).mpr fun k hk ↦ hcum k hk
  filter_upwards [hX, hb, hcum_all] with m hXm hbm hcm
  let Y : Ω m → ℝ := fun ω ↦ X m ω + -(∫ ω', X m ω' ∂(μ m))
  have hY_exp : 0 ∈ interior (integrableExpSet Y (μ m)) :=
    zero_mem_interior_integrableExpSet_add_const hXm _
  have hcm_eq : centralMoment (X m) d (μ m) = moment Y d (μ m) := by
    simp only [centralMoment, moment_def, Y, sub_eq_add_neg, Pi.pow_apply]; rfl
  have hY1 : cumulant Y 1 (μ m) = 0 := by
    rw [cumulant_add_const_one hXm, cumulant_one_eq_integral hXm]; ring
  rw [hcm_eq, moment_eq_bellMoment_cumulant hY_exp d]
  refine abs_bellMoment_le_of_one_eq_zero d hY1 hbm fun k hk ↦ ?_
  rw [cumulant_add_const_of_two_le hXm _ (Finset.mem_Icc.mp hk).1]
  exact hcm k hk

/-- Even-order specialization of `eventually_abs_centralMoment_le_pow_of_cumulant_le`. -/
theorem eventually_centralMoment_even_le_pow_of_cumulant_le {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (μ m)] {X : ∀ m, Ω m → ℝ} {b : ι → ℝ} {C : ℕ → ℝ} (p : ℕ)
    (hX : ∀ᶠ m in l, 0 ∈ interior (integrableExpSet (X m) (μ m))) (hb : ∀ᶠ m in l, 1 ≤ b m)
    (hcum : ∀ k ∈ Finset.Icc 2 (2 * p), ∀ᶠ m in l, |cumulant (X m) k (μ m)| ≤ C k * b m) :
    ∃ K > 0, ∀ᶠ m in l, centralMoment (X m) (2 * p) (μ m) ≤ K * (b m) ^ p := by
  obtain ⟨K, hK, hev⟩ := eventually_abs_centralMoment_le_pow_of_cumulant_le (2 * p) hX hb hcum
  refine ⟨K, hK, hev.mono fun m hm ↦ ?_⟩
  rw [Nat.mul_div_right p two_pos] at hm
  exact (le_abs_self _).trans hm

/-- **Uniform `(2p)`-th central-moment Markov tail bound**. -/
theorem eventually_prob_abs_sub_mean_ge_le_of_cumulant_le {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ m, MeasurableSpace (Ω m)] {μ : ∀ m, Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (μ m)] {X : ∀ m, Ω m → ℝ} {b : ι → ℝ} {C : ℕ → ℝ} (p : ℕ)
    (hX : ∀ᶠ m in l, 0 ∈ interior (integrableExpSet (X m) (μ m))) (hb : ∀ᶠ m in l, 1 ≤ b m)
    (hcum : ∀ k ∈ Finset.Icc 2 (2 * p), ∀ᶠ m in l, |cumulant (X m) k (μ m)| ≤ C k * b m) :
    ∃ K > 0, ∀ᶠ m in l, ∀ ⦃ε : ℝ⦄, 0 < ε →
      (μ m).real {ω | ε ≤ |X m ω - ∫ ω', X m ω' ∂(μ m)|} ≤ K * (b m) ^ p / ε ^ (2 * p) := by
  obtain ⟨K, hK, hev⟩ := eventually_centralMoment_even_le_pow_of_cumulant_le p hX hb hcum
  refine ⟨K, hK, ?_⟩
  filter_upwards [hX, hev] with m hXm hcm ε hε
  let Y : Ω m → ℝ := fun ω ↦ X m ω - ∫ ω', X m ω' ∂(μ m)
  have hY_exp : 0 ∈ interior (integrableExpSet Y (μ m)) := by
    simpa [Y, sub_eq_add_neg] using zero_mem_interior_integrableExpSet_add_const hXm
      (-(∫ ω', X m ω' ∂(μ m)))
  have hY_int : Integrable (fun ω ↦ Y ω ^ (2 * p)) (μ m) :=
    integrable_pow_of_zero_mem_interior_integrableExpSet hY_exp (2 * p)
  have hY_nn : ∀ ω, 0 ≤ Y ω ^ (2 * p) := fun ω ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) p
  have hsub : {ω | ε ≤ |Y ω|} ⊆ {ω | ε ^ (2 * p) ≤ Y ω ^ (2 * p)} := fun ω hω ↦ by
    have hpow := pow_le_pow_left₀ hε.le hω (2 * p); rwa [(even_two_mul p).pow_abs] at hpow
  have hmarkov : ε ^ (2 * p) * (μ m).real {ω | ε ≤ |Y ω|} ≤ centralMoment (X m) (2 * p) (μ m) := by
    calc ε ^ (2 * p) * (μ m).real {ω | ε ≤ |Y ω|}
        ≤ ε ^ (2 * p) * (μ m).real {ω | ε ^ (2 * p) ≤ Y ω ^ (2 * p)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg hε.le _)
      _ ≤ ∫ ω, Y ω ^ (2 * p) ∂(μ m) :=
          mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hY_nn) hY_int (ε ^ (2 * p))
      _ = centralMoment (X m) (2 * p) (μ m) := by simp [centralMoment, Y, Pi.pow_apply]
  rw [le_div_iff₀ (pow_pos hε (2 * p)), mul_comm]
  exact hmarkov.trans hcm

end CumulantLimits

end Papers.arxiv_2407_11667

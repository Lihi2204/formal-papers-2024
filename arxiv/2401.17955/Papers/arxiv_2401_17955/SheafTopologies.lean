module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Borisov, "Locally Integer Polynomial Functions", arXiv:2401.17955,
https://arxiv.org/abs/2401.17955v1. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2401_17955/README.md. -/

public import Papers.arxiv_2401_17955.SheafPresheaf
public import Mathlib.Topology.Constructions
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import PaperLib.Combinatorics.Additive.ProgressionDensity

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Locally Integer Polynomial Functions: Cofinite, Density-One, and Prime Topologies

This module formalizes Section 5 of Alexander Borisov, *Locally Integer Polynomial Functions*
(`arXiv:2401.17955`, lines 457–482): the cofinite topology `TopologicalSpace.cofinite` on infinite
subsets of `ℤ`, the natural density-one topologies on `ℕ` (via
`ProbabilityTheory.HasAsymptoticDensity`) and on `ℤ`, the sheaf equality
`ℒℐ𝒫(S, τ)(U) = LIP(U)` for these topologies on `ℕ` and `ℤ`, and the sheaf equality on the set of
primes equipped with the cofinite topology via Dirichlet's theorem on primes in arithmetic
progressions.

## Main declarations

* `Papers.arxiv_2401_17955.hasInfiniteNonemptyOpens_cofinite`: every nonempty open subset in the
  cofinite topology `TopologicalSpace.cofinite` on an infinite subset `S : Set ℤ` is infinite.
* `Papers.arxiv_2401_17955.natDensityOneTopology`, `Papers.arxiv_2401_17955.natSet`,
  `Papers.arxiv_2401_17955.hasInfiniteNonemptyOpens_natDensityOneTopology`,
  `Papers.arxiv_2401_17955.infinite_inter_ap_of_hasAsymptoticDensity_one`: the density-one
  topology on `ℕ` built on `ProbabilityTheory.HasAsymptoticDensity U 1`.
* `Papers.arxiv_2401_17955.HasIntDensityOne`,
  `Papers.arxiv_2401_17955.intDensityOneTopology`,
  `Papers.arxiv_2401_17955.hasInfiniteNonemptyOpens_intDensityOneTopology`,
  `Papers.arxiv_2401_17955.HasIntDensityOne.infinite_inter_ap`: the symmetric density-one
  topology on `ℤ`.
* `Papers.arxiv_2401_17955.locallyLIPSubring_eq_lipPresheafRing_cofinite`,
  `Papers.arxiv_2401_17955.locallyLIPSubring_eq_lipPresheafRing_nat_cofinite`,
  `Papers.arxiv_2401_17955.locallyLIPSubring_eq_lipPresheafRing_natDensityOne`,
  `Papers.arxiv_2401_17955.locallyLIPSubring_eq_lipPresheafRing_intDensityOne`: sheaf property
  for the cofinite and density-one topologies on `ℤ` and `ℕ`.
* `Papers.arxiv_2401_17955.primeSet`,
  `Papers.arxiv_2401_17955.hasInfiniteNonemptyOpens_primes_cofinite`,
  `Papers.arxiv_2401_17955.locallyLIPSubring_eq_lipPresheafRing_primes_cofinite`: sheaf property
  on the primes with the cofinite topology via Dirichlet's theorem.

## Source correspondence

All references are to Section 5 of `main.tex` (lines 457–482):

* Definition 8 (lines 459–460) -> `TopologicalSpace.cofinite`,
  `hasInfiniteNonemptyOpens_cofinite`.
* Definition 9 (lines 462–463) -> `ProbabilityTheory.HasAsymptoticDensity`,
  `ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_Iic_div`, `hasAsymptoticDensity_one_inter`,
  `hasAsymptoticDensity_one_mono`, `natDensityOneTopology`, `isOpen_natDensityOneTopology_iff`,
  `natSet`, `hasInfiniteNonemptyOpens_natDensityOneTopology`,
  `infinite_inter_ap_of_hasAsymptoticDensity_one`.
* Definition 10 (lines 465–466) -> `HasIntDensityOne`, `hasIntDensityOne_def`,
  `intDensityOneTopology`, `isOpen_intDensityOneTopology_iff`,
  `hasInfiniteNonemptyOpens_intDensityOneTopology`, `HasIntDensityOne.infinite_inter_ap`.
* Corollary 4 (lines 468–472) -> `locallyLIPSubring_eq_lipPresheafRing_cofinite`,
  `locallyLIPSubring_eq_lipPresheafRing_nat_cofinite`,
  `locallyLIPSubring_eq_lipPresheafRing_natDensityOne`,
  `locallyLIPSubring_eq_lipPresheafRing_intDensityOne`.
* Corollary 5 (lines 474–478) -> `primeSet`, `mem_primeSet_iff`, `infinite_primeSet`,
  `hasInfiniteNonemptyOpens_primes_cofinite`,
  `locallyLIPSubring_eq_lipPresheafRing_primes_cofinite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_17955

open scoped symmDiff

/-! ### Cofinite topology (Definition 8) -/

/-- **Definition 8**: when `S : Set ℤ` is infinite, every nonempty open subset in the cofinite
topology `TopologicalSpace.cofinite` on `S` is infinite. -/
theorem hasInfiniteNonemptyOpens_cofinite {S : Set ℤ} (hS : S.Infinite) :
    HasInfiniteNonemptyOpens S (TopologicalSpace.cofinite : TopologicalSpace S) := by
  rw [hasInfiniteNonemptyOpens_iff]
  intro U hU hUne
  have hUc : Uᶜ.Finite := hU hUne
  have huniv : (Set.univ : Set S).Infinite := Set.infinite_univ_iff.mpr hS.to_subtype
  rw [← Set.union_compl_self U, Set.infinite_union] at huniv
  exact huniv.resolve_right hUc.not_infinite

/-! ### Density-one topology on `ℕ` (Definition 9) -/

/-- The intersection of two subsets of `ℕ` of asymptotic density `1` has asymptotic density `1`. -/
theorem hasAsymptoticDensity_one_inter {U V : Set ℕ}
    (hU : ProbabilityTheory.HasAsymptoticDensity U 1)
    (hV : ProbabilityTheory.HasAsymptoticDensity V 1) :
    ProbabilityTheory.HasAsymptoticDensity (U ∩ V) 1 := by
  have hle : ∀ n : ℕ, ProbabilityTheory.natInitialDensity (Uᶜ ∪ Vᶜ) n ≤
      ProbabilityTheory.natInitialDensity Uᶜ n + ProbabilityTheory.natInitialDensity Vᶜ n := by
    intro n
    simp only [ProbabilityTheory.natInitialDensity_def, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    norm_cast
    simp only [ProbabilityTheory.natInitialCount_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hkU : k ∈ Uᶜ <;> by_cases hkV : k ∈ Vᶜ <;> simp [hkU, hkV]
  have hsum : Filter.Tendsto (fun n : ℕ ↦
      ProbabilityTheory.natInitialDensity Uᶜ n + ProbabilityTheory.natInitialDensity Vᶜ n)
      Filter.atTop (nhds 0) := by
    simpa using hU.compl.add hV.compl
  have hzero : ProbabilityTheory.HasAsymptoticDensity (Uᶜ ∪ Vᶜ) 0 :=
    squeeze_zero (ProbabilityTheory.natInitialDensity_nonneg _) hle hsum
  rw [← Set.compl_inter] at hzero
  simpa using hzero.compl

/-- Any superset in `ℕ` of a set of asymptotic density `1` has asymptotic density `1`. -/
theorem hasAsymptoticDensity_one_mono {U V : Set ℕ} (hUV : U ⊆ V)
    (hU : ProbabilityTheory.HasAsymptoticDensity U 1) :
    ProbabilityTheory.HasAsymptoticDensity V 1 :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hU tendsto_const_nhds
    (ProbabilityTheory.natInitialDensity_mono_set hUV)
    (ProbabilityTheory.natInitialDensity_le_one V)

/-- **Definition 9**: the density-one topology on `ℕ`, whose nonempty open sets are the subsets of
asymptotic natural density `1`. -/
@[instance_reducible]
def natDensityOneTopology : TopologicalSpace ℕ where
  IsOpen U := U = ∅ ∨ ProbabilityTheory.HasAsymptoticDensity U 1
  isOpen_univ := Or.inr ProbabilityTheory.hasAsymptoticDensity_univ
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · exact Or.inl (Set.empty_inter t)
    · rcases ht with rfl | ht
      · exact Or.inl (Set.inter_empty s)
      · exact Or.inr (hasAsymptoticDensity_one_inter hs ht)
  isOpen_sUnion S₀ hS₀ := by
    rcases Set.eq_empty_or_nonempty (⋃₀ S₀) with hemp | ⟨x, U, hUS₀, hxU⟩
    · exact Or.inl hemp
    · have hUne : U ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x, hxU⟩
      have hUd : ProbabilityTheory.HasAsymptoticDensity U 1 := (hS₀ U hUS₀).resolve_left hUne
      exact Or.inr (hasAsymptoticDensity_one_mono (Set.subset_sUnion_of_mem hUS₀) hUd)

/-- Characterization of open sets in `natDensityOneTopology`. -/
@[simp]
theorem isOpen_natDensityOneTopology_iff {U : Set ℕ} :
    natDensityOneTopology.IsOpen U ↔ U = ∅ ∨ ProbabilityTheory.HasAsymptoticDensity U 1 := by
  rfl

/-- The embedding of `ℕ` into `ℤ` as a subset `natSet : Set ℤ`. -/
@[expose]
def natSet : Set ℤ :=
  Set.range (Nat.cast : ℕ → ℤ)

/-- Definitional unfolding of `natSet`. -/
theorem natSet_def : natSet = Set.range (Nat.cast : ℕ → ℤ) := by
  rfl

/-- Membership characterization for `natSet`. -/
@[simp, grind =]
theorem mem_natSet_iff {z : ℤ} : z ∈ natSet ↔ ∃ n : ℕ, (n : ℤ) = z := by
  rfl

/-- Every nonempty open set in `natDensityOneTopology` (transferred to `natSet`) is infinite. -/
theorem hasInfiniteNonemptyOpens_natDensityOneTopology :
    HasInfiniteNonemptyOpens natSet
      (natDensityOneTopology.induced
        (Equiv.ofInjective (Nat.cast : ℕ → ℤ) Nat.cast_injective).symm) := by
  rw [hasInfiniteNonemptyOpens_iff]
  let e : ℕ ≃ natSet := Equiv.ofInjective (Nat.cast : ℕ → ℤ) Nat.cast_injective
  intro U hU hUne
  obtain ⟨V, hV, rfl⟩ :=
    (isOpen_induced_iff (t := natDensityOneTopology) (f := e.symm)).mp hU
  have hVne : V.Nonempty := by
    obtain ⟨x, hx⟩ := hUne
    exact ⟨e.symm x, hx⟩
  have hVd : ProbabilityTheory.HasAsymptoticDensity V 1 :=
    (isOpen_natDensityOneTopology_iff.mp hV).resolve_left (Set.nonempty_iff_ne_empty.mp hVne)
  rw [← e.image_eq_preimage_symm]
  exact (hVd.infinite_of_pos zero_lt_one).image e.injective.injOn

/-- A subset `U : Set ℕ` of asymptotic density `1` intersects every infinite arithmetic progression
`{a + d * k | k ∈ ℕ}` (`d > 0`) infinitely often. -/
theorem infinite_inter_ap_of_hasAsymptoticDensity_one {U : Set ℕ}
    (hU : ProbabilityTheory.HasAsymptoticDensity U 1) {a d : ℕ} (hd : 0 < d) :
    {k : ℕ | a + d * k ∈ U}.Infinite := by
  by_contra hfin
  have hFfin : {k : ℕ | a + d * k ∈ U}.Finite := Set.not_infinite.mp hfin
  let A : Set ℕ := Set.range (fun t : ℕ ↦ d * t + a)
  have hA : ProbabilityTheory.HasAsymptoticDensity A (1 / (d : ℝ)) :=
    ProbabilityTheory.hasAsymptoticDensity_range_mul_add hd.ne' a
  have hAU_eq : A ∩ U = (fun t : ℕ ↦ d * t + a) '' {k : ℕ | a + d * k ∈ U} := by
    ext n
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨t, rfl⟩, hnU⟩
      exact ⟨t, by simpa [add_comm] using hnU, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, rfl⟩, by simpa [add_comm] using ht⟩
  have hAU_fin : (A ∩ U).Finite := hAU_eq ▸ hFfin.image (fun t : ℕ ↦ d * t + a)
  have hsymm_eq : A ∆ (A \ U) = A ∩ U := by
    ext n
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hdiff : ProbabilityTheory.HasAsymptoticDensity (A \ U) (1 / (d : ℝ)) :=
    hA.congr_symmDiff (hsymm_eq ▸ hAU_fin)
  have hU_compl : ProbabilityTheory.HasAsymptoticDensity Uᶜ 0 := by simpa using hU.compl
  have hle : 1 / (d : ℝ) ≤ 0 := hdiff.le_of_subset (Set.sdiff_subset_compl A U) hU_compl
  have hpos : (0 : ℝ) < 1 / (d : ℝ) := by positivity
  linarith

/-! ### Density-one topology on `ℤ` (Definition 10) -/

/-- **Definition 10 (density condition)**: a subset `U : Set ℤ` has density `1` if
`|(U ∩ [-N, N])| / (2N + 1) → 1` as `N → ∞`. -/
def HasIntDensityOne (U : Set ℤ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ ↦ ((U ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ))
    Filter.atTop (nhds 1)

/-- Definitional unfolding of `HasIntDensityOne`. -/
theorem hasIntDensityOne_def (U : Set ℤ) :
    HasIntDensityOne U =
      Filter.Tendsto
        (fun N : ℕ ↦ ((U ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 1) := by
  rfl

private lemma ncard_Icc_neg_self (N : ℕ) : (Set.Icc (-(N : ℤ)) (N : ℤ)).ncard = 2 * N + 1 := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  omega

private lemma intDensityRatio_add_compl (U : Set ℤ) (N : ℕ) :
    ((U ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ) +
      ((Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ) = 1 := by
  have hfin : (Set.Icc (-(N : ℤ)) (N : ℤ)).Finite := Set.finite_Icc _ _
  have hdisj : Disjoint (U ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) (Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.1 h₁.1
  have hunion : (U ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) ∪ (Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) =
      Set.Icc (-(N : ℤ)) (N : ℤ) := by ext x; simp; tauto
  have hcard : (U ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard +
      (Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard = 2 * N + 1 := by
    rw [← Set.ncard_union_eq hdisj (hfin.subset Set.inter_subset_right)
      (hfin.subset Set.inter_subset_right), hunion, ncard_Icc_neg_self]
  have hsumR : ((U ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) +
      ((Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) = ((2 * N + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  rw [← add_div, hsumR, div_self (by positivity)]

private lemma hasIntDensityOne_iff_compl_tendsto_zero (U : Set ℤ) :
    HasIntDensityOne U ↔
      Filter.Tendsto
        (fun N : ℕ ↦ ((Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
  rw [hasIntDensityOne_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : (fun N : ℕ ↦
        ((Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) =
        fun N : ℕ ↦ 1 - ((U ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ) :=
      funext fun N ↦ eq_sub_of_add_eq' (intDensityRatio_add_compl U N)
    rw [h']
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  · have h' : (fun N : ℕ ↦
        ((U ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) =
        fun N : ℕ ↦ 1 - ((Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ) :=
      funext fun N ↦ eq_sub_of_add_eq (intDensityRatio_add_compl U N)
    rw [h']
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

private lemma hasIntDensityOne_univ : HasIntDensityOne Set.univ := by
  rw [hasIntDensityOne_iff_compl_tendsto_zero]; simp

private lemma hasIntDensityOne_inter {U V : Set ℤ}
    (hU : HasIntDensityOne U) (hV : HasIntDensityOne V) : HasIntDensityOne (U ∩ V) := by
  rw [hasIntDensityOne_iff_compl_tendsto_zero] at hU hV ⊢
  have hsum : Filter.Tendsto (fun N : ℕ ↦
      ((Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ) +
        ((Vᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    simpa using hU.add hV
  refine squeeze_zero (fun N ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun N ↦ ?_) hsum
  have hfin : (Set.Icc (-(N : ℤ)) (N : ℤ)).Finite := Set.finite_Icc _ _
  have hsub : (U ∩ V)ᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ) ⊆
      (Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) ∪ (Vᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) := by
    intro n hn; simp only [Set.mem_inter_iff, Set.compl_inter, Set.mem_union] at hn ⊢; tauto
  have hcard : ((U ∩ V)ᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard ≤
      (Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard + (Vᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard :=
    (Set.ncard_le_ncard hsub
      ((hfin.subset Set.inter_subset_right).union (hfin.subset Set.inter_subset_right))).trans
      (Set.ncard_union_le _ _)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

private lemma hasIntDensityOne_mono {U V : Set ℤ} (hUV : U ⊆ V) (hU : HasIntDensityOne U) :
    HasIntDensityOne V := by
  rw [hasIntDensityOne_iff_compl_tendsto_zero] at hU ⊢
  refine squeeze_zero (fun N ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun N ↦ ?_) hU
  have hle : (Vᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard ≤
      (Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_left _ (Set.compl_subset_compl.mpr hUV))
      ((Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset Set.inter_subset_right)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)

/-- **Definition 10**: the density-one topology on `ℤ`, whose nonempty open sets are the subsets of
density `1`. -/
@[instance_reducible]
def intDensityOneTopology : TopologicalSpace ℤ where
  IsOpen U := U = ∅ ∨ HasIntDensityOne U
  isOpen_univ := Or.inr hasIntDensityOne_univ
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · exact Or.inl (Set.empty_inter t)
    · rcases ht with rfl | ht
      · exact Or.inl (Set.inter_empty s)
      · exact Or.inr (hasIntDensityOne_inter hs ht)
  isOpen_sUnion S₀ hS₀ := by
    rcases Set.eq_empty_or_nonempty (⋃₀ S₀) with hemp | ⟨x, U, hUS₀, hxU⟩
    · exact Or.inl hemp
    · have hUne : U ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x, hxU⟩
      have hUd : HasIntDensityOne U := (hS₀ U hUS₀).resolve_left hUne
      exact Or.inr (hasIntDensityOne_mono (Set.subset_sUnion_of_mem hUS₀) hUd)

/-- Characterization of open sets in `intDensityOneTopology`. -/
@[simp]
theorem isOpen_intDensityOneTopology_iff {U : Set ℤ} :
    intDensityOneTopology.IsOpen U ↔ U = ∅ ∨ HasIntDensityOne U := by
  rfl

private lemma HasIntDensityOne.hasAsymptoticDensity_one_preimage_natCast {U : Set ℤ}
    (hU : HasIntDensityOne U) :
    ProbabilityTheory.HasAsymptoticDensity ((Nat.cast : ℕ → ℤ) ⁻¹' U) 1 := by
  let Upos : Set ℕ := (Nat.cast : ℕ → ℤ) ⁻¹' U
  rw [hasIntDensityOne_iff_compl_tendsto_zero] at hU
  have hzero : ProbabilityTheory.HasAsymptoticDensity Uposᶜ 0 := by
    rw [ProbabilityTheory.hasAsymptoticDensity_iff]
    refine squeeze_zero'
      (Filter.Eventually.of_forall (ProbabilityTheory.natInitialDensity_nonneg _))
      ?_ (by simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul hU :
        Filter.Tendsto (fun N : ℕ ↦ (3 : ℝ) *
          (((Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ)))
          Filter.atTop (nhds 0))
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    classical
    have hcard_le : ProbabilityTheory.natInitialCount Uposᶜ N ≤
        (Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard := by
      rw [ProbabilityTheory.natInitialCount_eq_card_filter,
        ← Set.ncard_coe_finset ((Finset.range N).filter (· ∈ Uposᶜ)),
        ← Set.ncard_image_of_injective _ Int.ofNat_injective]
      refine Set.ncard_le_ncard ?_
        ((Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset Set.inter_subset_right)
      rintro _ ⟨n, hn, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
      refine ⟨hn.2, Set.mem_Icc.mpr ⟨?_, Int.ofNat_le.mpr hn.1.le⟩⟩
      exact le_trans (neg_nonpos.mpr (Int.natCast_nonneg N)) (Int.natCast_nonneg n)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h3 : ((2 * N + 1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
      exact_mod_cast (by omega : 2 * N + 1 ≤ 3 * N)
    calc ProbabilityTheory.natInitialDensity Uposᶜ N
        = (ProbabilityTheory.natInitialCount Uposᶜ N : ℝ) / (N : ℝ) := rfl
      _ ≤ ((Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hN_pos.le
      _ ≤ (3 : ℝ) * (((Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hN_pos (by positivity)]
          nlinarith [show (0 : ℝ) ≤ (Uᶜ ∩ Set.Icc (-(N : ℤ)) (N : ℤ)).ncard from Nat.cast_nonneg _]
  simpa [Upos] using hzero.compl

/-- Every nonempty open set in `intDensityOneTopology` is infinite. -/
theorem hasInfiniteNonemptyOpens_intDensityOneTopology :
    HasInfiniteNonemptyOpens (Set.univ : Set ℤ)
      (intDensityOneTopology.induced Subtype.val) := by
  rw [hasInfiniteNonemptyOpens_iff]
  intro U hU hUne
  obtain ⟨V, hV, rfl⟩ :=
    (isOpen_induced_iff (t := intDensityOneTopology) (f := Subtype.val)).mp hU
  obtain ⟨x, hx⟩ := hUne
  have hVd : HasIntDensityOne V :=
    (isOpen_intDensityOneTopology_iff.mp hV).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x.1, hx⟩)
  have hVpos_inf : ((Nat.cast : ℕ → ℤ) ⁻¹' V).Infinite :=
    hVd.hasAsymptoticDensity_one_preimage_natCast.infinite_of_pos zero_lt_one
  let f : ℕ → (Set.univ : Set ℤ) := fun n ↦ ⟨(n : ℤ), trivial⟩
  have hf_inj : Function.Injective f := fun m n h ↦ Int.ofNat_inj.mp (congrArg Subtype.val h)
  exact (hVpos_inf.image hf_inj.injOn).mono (by rintro _ ⟨n, hn, rfl⟩; exact hn)

/-- A subset `U : Set ℤ` of density `1` intersects every nonconstant arithmetic progression
`{a + d * k | k ∈ ℤ}` (`d ≠ 0`) infinitely often. -/
theorem HasIntDensityOne.infinite_inter_ap {U : Set ℤ} (hU : HasIntDensityOne U)
    {a d : ℤ} (hd : d ≠ 0) :
    {k : ℤ | a + d * k ∈ U}.Infinite := by
  let k₀ : ℕ := a.natAbs + 1
  have hk₀_nonneg : 0 ≤ a + (d.natAbs : ℤ) * (k₀ : ℤ) := by
    have h1 : (1 : ℤ) ≤ (d.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hd
    have h2 : -(a.natAbs : ℤ) ≤ a := Int.natCast_natAbs a ▸ neg_abs_le a
    have hk₀_eq : (k₀ : ℤ) = (a.natAbs : ℤ) + 1 := by omega
    nlinarith [Int.natCast_nonneg a.natAbs]
  let a₀ : ℕ := (a + (d.natAbs : ℤ) * (k₀ : ℤ)).toNat
  have ha₀ : (a₀ : ℤ) = a + (d.natAbs : ℤ) * (k₀ : ℤ) := Int.toNat_of_nonneg hk₀_nonneg
  have hnat_inf : {m : ℕ | a₀ + d.natAbs * m ∈ (Nat.cast : ℕ → ℤ) ⁻¹' U}.Infinite :=
    infinite_inter_ap_of_hasAsymptoticDensity_one
      hU.hasAsymptoticDensity_one_preimage_natCast (Int.natAbs_pos.mpr hd)
  let σ : ℕ → ℤ := fun m ↦
    if d = (d.natAbs : ℤ) then ((k₀ + m : ℕ) : ℤ) else -((k₀ + m : ℕ) : ℤ)
  have hσ_inj : Function.Injective σ := fun m₁ m₂ hm ↦ by
    dsimp only [σ] at hm; split_ifs at hm <;> omega
  refine (hnat_inf.image hσ_inj.injOn).mono ?_
  rintro _ ⟨m, hm, rfl⟩
  change a + d * σ m ∈ U
  have ha₀' : (a₀ : ℤ) = a + |d| * (k₀ : ℤ) := by simpa [Int.natCast_natAbs] using ha₀
  have heq : a + d * σ m = ((a₀ + d.natAbs * m : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Int.natCast_natAbs, ha₀']
    dsimp only [σ]
    rcases le_or_gt 0 d with hd_nonneg | hd_neg
    · have hdeq : d = (d.natAbs : ℤ) := by rw [Int.natCast_natAbs, abs_of_nonneg hd_nonneg]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hdeq h, abs_of_nonneg hd_nonneg]
      push_cast; ring
    · have hdne : d ≠ (d.natAbs : ℤ) := by rw [Int.natCast_natAbs, abs_of_neg hd_neg]; linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdne, abs_of_neg hd_neg]
      push_cast; ring
  exact heq ▸ (hm : (((a₀ + d.natAbs * m : ℕ) : ℤ)) ∈ U)

/-! ### Sheaf property for cofinite and density-one topologies on `ℤ` and `ℕ` (Corollary 4) -/

/-- **Corollary 4 (cofinite topology on `ℤ`)**: for every open set `U` in `ℤ` with the cofinite
topology `TopologicalSpace.cofinite`,
`locallyLIPSubring TopologicalSpace.cofinite U = lipPresheafRing Set.univ U`. -/
theorem locallyLIPSubring_eq_lipPresheafRing_cofinite
    {U : Set (Set.univ : Set ℤ)}
    (hU : (TopologicalSpace.cofinite : TopologicalSpace (Set.univ : Set ℤ)).IsOpen U) :
    locallyLIPSubring (TopologicalSpace.cofinite : TopologicalSpace (Set.univ : Set ℤ)) U =
      lipPresheafRing Set.univ U := by
  refine locallyLIPSubring_eq_lipPresheafRing_of_inter_infinite_ap
    (TopologicalSpace.cofinite : TopologicalSpace (Set.univ : Set ℤ))
    (fun U₁ U₂ hU₁ hU₂ a₁ ha₁ a₂ ha₂ hab ↦ ?_) hU
  have hcompl_fin : (U₁ ∩ U₂)ᶜ.Finite :=
    Set.compl_inter U₁ U₂ ▸ (hU₁ ⟨a₁, ha₁⟩).union (hU₂ ⟨a₂, ha₂⟩)
  let φ : ℤ → (Set.univ : Set ℤ) := fun k ↦ ⟨(a₁ : ℤ) + ((a₂ : ℤ) - (a₁ : ℤ)) * k, trivial⟩
  have hφ_inj : Function.Injective φ := fun k₁ k₂ hk ↦ by
    have hval := congrArg Subtype.val hk
    dsimp only [φ] at hval
    have hmul : ((a₂ : ℤ) - (a₁ : ℤ)) * k₁ = ((a₂ : ℤ) - (a₁ : ℤ)) * k₂ := by linarith
    exact mul_left_cancel₀ (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hab.symm)) hmul
  have hbad_fin : (φ ⁻¹' (U₁ ∩ U₂)ᶜ).Finite := hcompl_fin.preimage hφ_inj.injOn
  refine (Set.infinite_univ.sdiff hbad_fin).mono fun k hk ↦ ?_
  have hmem : φ k ∈ U₁ ∩ U₂ := by by_contra hnot; exact hk.2 hnot
  exact ⟨φ k, hmem, rfl⟩

private lemma natSet_ap_coord {a₁ a₂ : natSet} (hab : a₁ ≠ a₂) :
    ∃ n₁ d : ℕ, 0 < d ∧ ∃ σ : ℕ → ℤ, Function.Injective σ ∧
      ∀ m : ℕ, ((n₁ + d * m : ℕ) : ℤ) = (a₁ : ℤ) + ((a₂ : ℤ) - (a₁ : ℤ)) * σ m := by
  obtain ⟨n₁, hn₁⟩ := mem_natSet_iff.mp a₁.2
  obtain ⟨n₂, hn₂⟩ := mem_natSet_iff.mp a₂.2
  have hn12 : n₁ ≠ n₂ := fun h ↦ hab (Subtype.ext (by rw [← hn₁, ← hn₂, h]))
  refine ⟨n₁, if n₁ < n₂ then n₂ - n₁ else n₁ - n₂, by split_ifs <;> omega,
    fun m ↦ if n₁ < n₂ then (m : ℤ) else -(m : ℤ), ?_, fun m ↦ ?_⟩
  · intro m₁ m₂ hm
    dsimp only at hm
    split_ifs at hm <;> omega
  · rw [← hn₁, ← hn₂]
    split_ifs with hlt
    · have hsub : ((n₂ - n₁ : ℕ) : ℤ) = (n₂ : ℤ) - (n₁ : ℤ) := Int.ofNat_sub hlt.le
      push_cast; rw [hsub]
    · have hgt : n₂ < n₁ := lt_of_le_of_ne (Nat.not_lt.mp hlt) hn12.symm
      have hsub : ((n₁ - n₂ : ℕ) : ℤ) = (n₁ : ℤ) - (n₂ : ℤ) := Int.ofNat_sub hgt.le
      push_cast; rw [hsub]; ring

/-- **Corollary 4 (cofinite topology on `ℕ`)**: for every open set `U` in `natSet` with the
cofinite topology `TopologicalSpace.cofinite`,
`locallyLIPSubring TopologicalSpace.cofinite U = lipPresheafRing natSet U`. -/
theorem locallyLIPSubring_eq_lipPresheafRing_nat_cofinite
    {U : Set natSet} (hU : (TopologicalSpace.cofinite : TopologicalSpace natSet).IsOpen U) :
    locallyLIPSubring (TopologicalSpace.cofinite : TopologicalSpace natSet) U =
      lipPresheafRing natSet U := by
  refine locallyLIPSubring_eq_lipPresheafRing_of_inter_infinite_ap
    (TopologicalSpace.cofinite : TopologicalSpace natSet)
    (fun U₁ U₂ hU₁ hU₂ a₁ ha₁ a₂ ha₂ hab ↦ ?_) hU
  have hcompl_fin : (U₁ ∩ U₂)ᶜ.Finite :=
    Set.compl_inter U₁ U₂ ▸ (hU₁ ⟨a₁, ha₁⟩).union (hU₂ ⟨a₂, ha₂⟩)
  obtain ⟨n₁, d, hd_pos, σ, hσ_inj, hcoord⟩ := natSet_ap_coord hab
  let ψ : ℕ → natSet := fun m ↦ ⟨((n₁ + d * m : ℕ) : ℤ), mem_natSet_iff.mpr ⟨_, rfl⟩⟩
  have hψ_inj : Function.Injective ψ := fun m₁ m₂ hm ↦ by
    have hnat : n₁ + d * m₁ = n₁ + d * m₂ := Int.ofNat_inj.mp (congrArg Subtype.val hm)
    nlinarith
  have hbad_fin : (ψ ⁻¹' (U₁ ∩ U₂)ᶜ).Finite := hcompl_fin.preimage hψ_inj.injOn
  refine ((Set.infinite_univ.sdiff hbad_fin).image hσ_inj.injOn).mono ?_
  rintro _ ⟨m, hm, rfl⟩
  have hmem : ψ m ∈ U₁ ∩ U₂ := by by_contra hnot; exact hm.2 hnot
  exact ⟨ψ m, hmem, hcoord m⟩

/-- **Corollary 4 (density-one topology on `ℕ`)**: equipping `natSet` with the topology induced from
`natDensityOneTopology`, `locallyLIPSubring _ U = lipPresheafRing natSet U` for every open subset
`U : Set natSet`. -/
theorem locallyLIPSubring_eq_lipPresheafRing_natDensityOne :
    let τNat : TopologicalSpace natSet :=
      natDensityOneTopology.induced
        (Equiv.ofInjective (Nat.cast : ℕ → ℤ) Nat.cast_injective).symm
    ∀ {U : Set natSet}, τNat.IsOpen U → locallyLIPSubring τNat U = lipPresheafRing natSet U := by
  intro τNat U hU
  let e : ℕ ≃ natSet := Equiv.ofInjective (Nat.cast : ℕ → ℤ) Nat.cast_injective
  refine locallyLIPSubring_eq_lipPresheafRing_of_inter_infinite_ap
    τNat (fun U₁ U₂ hU₁ hU₂ a₁ ha₁ a₂ ha₂ hab ↦ ?_) hU
  obtain ⟨V₁, hV₁, rfl⟩ :=
    (isOpen_induced_iff (t := natDensityOneTopology) (f := e.symm)).mp hU₁
  obtain ⟨V₂, hV₂, rfl⟩ :=
    (isOpen_induced_iff (t := natDensityOneTopology) (f := e.symm)).mp hU₂
  have hVd : ProbabilityTheory.HasAsymptoticDensity (V₁ ∩ V₂) 1 :=
    hasAsymptoticDensity_one_inter
      ((isOpen_natDensityOneTopology_iff.mp hV₁).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨e.symm a₁, ha₁⟩))
      ((isOpen_natDensityOneTopology_iff.mp hV₂).resolve_left
        (Set.nonempty_iff_ne_empty.mp ⟨e.symm a₂, ha₂⟩))
  obtain ⟨n₁, d, hd_pos, σ, hσ_inj, hcoord⟩ := natSet_ap_coord hab
  have hap := infinite_inter_ap_of_hasAsymptoticDensity_one hVd (a := n₁) hd_pos
  refine (hap.image hσ_inj.injOn).mono ?_
  rintro _ ⟨m, hm, rfl⟩
  have hmem : e (n₁ + d * m) ∈ e.symm ⁻¹' V₁ ∩ e.symm ⁻¹' V₂ := by
    change e.symm (e (n₁ + d * m)) ∈ V₁ ∩ V₂
    rw [e.symm_apply_apply]
    exact hm
  exact ⟨e (n₁ + d * m), hmem, hcoord m⟩

/-- **Corollary 4 (density-one topology on `ℤ`)**: equipping `Set.univ : Set ℤ` with the topology
induced from `intDensityOneTopology`, `locallyLIPSubring _ U = lipPresheafRing Set.univ U` for
every open subset `U : Set (Set.univ : Set ℤ)`. -/
theorem locallyLIPSubring_eq_lipPresheafRing_intDensityOne :
    let τInt : TopologicalSpace (Set.univ : Set ℤ) := intDensityOneTopology.induced Subtype.val
    ∀ {U : Set (Set.univ : Set ℤ)}, τInt.IsOpen U →
      locallyLIPSubring τInt U = lipPresheafRing Set.univ U := by
  intro τInt U hU
  refine locallyLIPSubring_eq_lipPresheafRing_of_inter_infinite_ap
    τInt (fun U₁ U₂ hU₁ hU₂ a₁ ha₁ a₂ ha₂ hab ↦ ?_) hU
  obtain ⟨V₁, hV₁, rfl⟩ :=
    (isOpen_induced_iff (t := intDensityOneTopology) (f := Subtype.val)).mp hU₁
  obtain ⟨V₂, hV₂, rfl⟩ :=
    (isOpen_induced_iff (t := intDensityOneTopology) (f := Subtype.val)).mp hU₂
  have hV₁ne : V₁ ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨a₁.1, ha₁⟩
  have hV₂ne : V₂ ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨a₂.1, ha₂⟩
  have hVd : HasIntDensityOne (V₁ ∩ V₂) :=
    hasIntDensityOne_inter
      ((isOpen_intDensityOneTopology_iff.mp hV₁).resolve_left hV₁ne)
      ((isOpen_intDensityOneTopology_iff.mp hV₂).resolve_left hV₂ne)
  have hd_ne : (a₂ : ℤ) - (a₁ : ℤ) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hab.symm)
  refine (hVd.infinite_inter_ap (a := (a₁ : ℤ)) hd_ne).mono fun k hk ↦ ?_
  exact ⟨⟨(a₁ : ℤ) + ((a₂ : ℤ) - (a₁ : ℤ)) * k, trivial⟩, hk, rfl⟩

/-! ### Primes with cofinite topology via Dirichlet's theorem (Corollary 5) -/

/-- The set of rational primes embedded in `ℤ`. -/
def primeSet : Set ℤ :=
  {z : ℤ | ∃ p : ℕ, p.Prime ∧ z = p}

/-- Definitional unfolding of `primeSet`. -/
theorem primeSet_def : primeSet = {z : ℤ | ∃ p : ℕ, p.Prime ∧ z = p} := by
  rfl

/-- Membership characterization for `primeSet`. -/
@[simp, grind =]
theorem mem_primeSet_iff {z : ℤ} : z ∈ primeSet ↔ ∃ p : ℕ, p.Prime ∧ z = p := by
  rfl

/-- The set `primeSet` of rational primes in `ℤ` is infinite. -/
theorem infinite_primeSet : primeSet.Infinite := by
  have himg : primeSet = (Nat.cast : ℕ → ℤ) '' {p : ℕ | p.Prime} := by
    ext z
    simp only [mem_primeSet_iff, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨p, hp, hzp⟩ ↦ ⟨p, hp, hzp.symm⟩, fun ⟨p, hp, hpz⟩ ↦ ⟨p, hp, hpz.symm⟩⟩
  rw [himg]
  exact Nat.infinite_setOfPred_prime.image Nat.cast_injective.injOn

/-- Every nonempty open set in `primeSet` with the cofinite topology `TopologicalSpace.cofinite`
is infinite. -/
theorem hasInfiniteNonemptyOpens_primes_cofinite :
    HasInfiniteNonemptyOpens primeSet (TopologicalSpace.cofinite : TopologicalSpace primeSet) :=
  hasInfiniteNonemptyOpens_cofinite infinite_primeSet

/-- **Corollary 5**: on the set `primeSet` of prime numbers equipped with the cofinite topology
`TopologicalSpace.cofinite`, `locallyLIPSubring TopologicalSpace.cofinite U = lipPresheafRing
primeSet U` for every open subset `U : Set primeSet`. -/
theorem locallyLIPSubring_eq_lipPresheafRing_primes_cofinite
    {U : Set primeSet} (hU : (TopologicalSpace.cofinite : TopologicalSpace primeSet).IsOpen U) :
    locallyLIPSubring (TopologicalSpace.cofinite : TopologicalSpace primeSet) U =
      lipPresheafRing primeSet U := by
  refine locallyLIPSubring_eq_lipPresheafRing_of_inter_infinite_ap
    (TopologicalSpace.cofinite : TopologicalSpace primeSet)
    (fun U₁ U₂ hU₁ hU₂ a₁ ha₁ a₂ ha₂ hab ↦ ?_) hU
  have hcompl_fin : (U₁ ∩ U₂)ᶜ.Finite :=
    Set.compl_inter U₁ U₂ ▸ (hU₁ ⟨a₁, ha₁⟩).union (hU₂ ⟨a₂, ha₂⟩)
  obtain ⟨p₁, hp₁, ha₁_eq⟩ := mem_primeSet_iff.mp a₁.2
  obtain ⟨p₂, hp₂, ha₂_eq⟩ := mem_primeSet_iff.mp a₂.2
  have hp12 : p₁ ≠ p₂ := fun h ↦ hab (Subtype.ext (by rw [ha₁_eq, ha₂_eq, h]))
  let d : ℕ := if p₁ < p₂ then p₂ - p₁ else p₁ - p₂
  have hd_pos : 0 < d := by dsimp only [d]; split_ifs <;> omega
  have hcop : Nat.Coprime p₁ d := by
    refine hp₁.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
    have hdvd_p₂ : p₁ ∣ p₂ := by
      dsimp only [d] at hdvd
      split_ifs at hdvd with hlt
      · exact Nat.add_sub_of_le hlt.le ▸ dvd_add dvd_rfl hdvd
      · have hgt : p₂ < p₁ := lt_of_le_of_ne (Nat.not_lt.mp hlt) hp12.symm
        have hadd : p₁ ∣ p₂ + (p₁ - p₂) := by rw [Nat.add_sub_of_le hgt.le]
        exact (Nat.dvd_add_left hdvd).mp hadd
    exact hp12 ((hp₂.eq_one_or_self_of_dvd p₁ hdvd_p₂).resolve_left hp₁.ne_one)
  have hdir_ge_inf : {p : ℕ | p.Prime ∧ p ≡ p₁ [MOD d] ∧ p₁ ≤ p}.Infinite := by
    refine ((Nat.infinite_setOfPred_prime_and_modEq hd_pos.ne' hcop).sdiff
      (Finset.finite_toSet (Finset.range p₁))).mono ?_
    rintro p ⟨⟨hpp, hmod⟩, hnotlt⟩
    exact ⟨hpp, hmod, not_lt.mp (by simpa using hnotlt)⟩
  let toPrime : {p : ℕ | p.Prime ∧ p ≡ p₁ [MOD d] ∧ p₁ ≤ p} → primeSet :=
    fun p ↦ ⟨(p.1 : ℤ), mem_primeSet_iff.mpr ⟨p.1, p.2.1, rfl⟩⟩
  have htoPrime_inj : Function.Injective toPrime := fun x y hxy ↦
    Subtype.ext (Int.ofNat_inj.mp (congrArg Subtype.val hxy))
  have hgood_inf : ({x : {p : ℕ | p.Prime ∧ p ≡ p₁ [MOD d] ∧ p₁ ≤ p} |
      toPrime x ∈ U₁ ∩ U₂}).Infinite := by
    have huniv : (Set.univ : Set {p : ℕ | p.Prime ∧ p ≡ p₁ [MOD d] ∧ p₁ ≤ p}).Infinite :=
      Set.infinite_univ_iff.mpr hdir_ge_inf.to_subtype
    refine (huniv.sdiff (hcompl_fin.preimage htoPrime_inj.injOn)).mono fun x hx ↦ ?_
    by_contra hnot; exact hx.2 hnot
  let kOf : {p : ℕ | p.Prime ∧ p ≡ p₁ [MOD d] ∧ p₁ ≤ p} → ℤ := fun x ↦
    if p₁ < p₂ then ((x.1 - p₁) / d : ℕ) else -(((x.1 - p₁) / d : ℕ) : ℤ)
  have hkOf_inj : Function.Injective kOf := by
    intro x y hxy
    have hdx : d ∣ x.1 - p₁ := (Nat.modEq_iff_dvd' x.2.2.2).mp x.2.2.1.symm
    have hdy : d ∣ y.1 - p₁ := (Nat.modEq_iff_dvd' y.2.2.2).mp y.2.2.1.symm
    dsimp only [kOf] at hxy
    have hm_eq : (x.1 - p₁) / d = (y.1 - p₁) / d := by split_ifs at hxy <;> omega
    have hx_eq : x.1 - p₁ = y.1 - p₁ := by
      rw [← Nat.mul_div_cancel' hdx, ← Nat.mul_div_cancel' hdy, hm_eq]
    have hx_le := x.2.2.2; have hy_le := y.2.2.2
    exact Subtype.ext (by omega)
  refine (hgood_inf.image hkOf_inj.injOn).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨toPrime x, hx, ?_⟩
  have hmulZ : (d : ℤ) * (((x.1 - p₁) / d : ℕ) : ℤ) = (x.1 : ℤ) - (p₁ : ℤ) := by
    have hx_mul := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' x.2.2.2).mp x.2.2.1.symm)
    rw [← Int.ofNat_sub x.2.2.2]
    exact_mod_cast hx_mul
  change (x.1 : ℤ) = (a₁ : ℤ) + ((a₂ : ℤ) - (a₁ : ℤ)) * kOf x
  rw [ha₁_eq, ha₂_eq]
  dsimp only [kOf, d] at hmulZ ⊢
  split_ifs at hmulZ ⊢ with hlt
  · rw [Int.ofNat_sub hlt.le] at hmulZ; linarith
  · have hgt : p₂ < p₁ := lt_of_le_of_ne (Nat.not_lt.mp hlt) hp12.symm
    rw [Int.ofNat_sub hgt.le] at hmulZ; linarith

end Papers.arxiv_2401_17955

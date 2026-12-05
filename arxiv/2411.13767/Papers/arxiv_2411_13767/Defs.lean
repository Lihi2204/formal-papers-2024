module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram Bogart, Santiago Morales,
   "Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical Semigroups",
   arXiv:2411.13767, https://arxiv.org/abs/2411.13767. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn

import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Random Models, and Apéry-Set Bounds for Erdős–Rényi Numerical Semigroups

Foundational definitions, measurable-space structures, deterministic invariant bounds, random
numerical semigroup probability measures, Apéry-set generation events, and open asymptotic-order
conjectures formalized under standard Lean axioms from Bogart and Morales,
*Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical Semigroups* (`arXiv:2411.13767`).

## Main declarations

- `instMeasurableSpaceAddSubmonoid`, `measurable_addSubmonoid_closure`,
  `measurableSet_isNumericalSemigroup`, `measurable_frobeniusNat`, `measurable_numericalGenus`,
  `measurable_embeddingDimension`: cylinder `σ`-algebra on `AddSubmonoid ℕ` and measurability.
- `frobeniusNat`, `numericalGenus_le_frobeniusNat`, `frobeniusNat_le_two_mul_numericalGenus`,
  `minimalGenerators_subset_inter_Icc_two_mul_frobeniusNat_add_one`,
  `embeddingDimension_le_two_mul_frobeniusNat`, `embeddingDimension_le_ncard_generators_Icc`,
  `frobeniusNat_eq_sSup_aperySet_sub`, `frobeniusNat_anti`,
  `frobeniusNat_closure_two_mul_consecutive`: `frobeniusNat` API, Selmer's Apéry formula,
  antimonotonicity, and consecutive-pair bounds.
- `boxModelMeasure`, `boxTuplePushforwardMeasure`, `erGeneratorMeasure`, `erSemigroupMeasure`,
  `unconstrainedErGeneratorMeasure`, `unconstrainedErSemigroupMeasure`: random semigroup laws.
- `aperyScale`, `primeWindow`, `eventD1`, `largestSelectedPrime`, `selectedBelowCount`, `eventD2`,
  `eventD2Ceil`, `aperySubsemigroupBoundProb`, `subgeneratorKernel`, `augmentedErMeasure`,
  `eventD3`, `eventAperyBounded`, `BogartMoralesConjecture`: events and open conjectures.

## Source correspondence

Source paper: `paper.tex` (`arXiv:2411.13767`).
- Section 1 (`lines 105–186`): Definitions 1.1, 1.2, and 1.5.
- Section 3 (`lines 292–315`): equations (3)–(4) and events `D₁, D₂, D₃`.
- Section 4 (`lines 416–420`, `474–477`): equation (5) and minimal-generator window bounds.
- Section 5 (`lines 491–496`): Conjecture 5.1 (`BogartMoralesConjecture`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2411_13767

/-! ### 1. Measurable Space Structure on `AddSubmonoid ℕ` -/

/-- Cylinder `σ`-algebra on `AddSubmonoid ℕ` pulled back from `Set ℕ` along `SetLike.coe`. -/
scoped instance instMeasurableSpaceAddSubmonoid : MeasurableSpace (AddSubmonoid ℕ) :=
  MeasurableSpace.comap (SetLike.coe : AddSubmonoid ℕ → Set ℕ) inferInstance

/-- Singletons are measurable in `AddSubmonoid ℕ` since `ℕ` is countable. -/
scoped instance instMeasurableSingletonClassAddSubmonoid :
    MeasurableSingletonClass (AddSubmonoid ℕ) where
  measurableSet_singleton S := ⟨{(S : Set ℕ)}, measurableSet_singleton (S : Set ℕ), by
    ext T; simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.coe_set_eq]⟩

/-- Coercion `SetLike.coe : AddSubmonoid ℕ → Set ℕ` is measurable. -/
@[fun_prop] theorem measurable_coe_addSubmonoid :
    Measurable (SetLike.coe : AddSubmonoid ℕ → Set ℕ) := comap_measurable _

/-- Pointwise membership `(n ∈ ·)` on `AddSubmonoid ℕ` is measurable. -/
@[fun_prop] theorem measurable_mem_addSubmonoid (n : ℕ) :
    Measurable (fun S : AddSubmonoid ℕ ↦ n ∈ S) :=
  (measurable_set_mem n).comp measurable_coe_addSubmonoid

/-- Membership of `n` in `AddSubmonoid.closure A` depends only on `A ∩ Set.Iic n`. -/
theorem mem_closure_iff_mem_closure_inter_Iic (A : Set ℕ) (n : ℕ) :
    n ∈ AddSubmonoid.closure A ↔ n ∈ AddSubmonoid.closure (A ∩ Set.Iic n) := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ AddSubmonoid.closure_mono Set.inter_subset_left hn⟩
  refine AddSubmonoid.closure_induction
    (fun g hg ↦ AddSubmonoid.subset_closure ⟨hg, Set.mem_Iic.mpr le_rfl⟩)
    (AddSubmonoid.zero_mem _) (fun a b _ _ ha hb ↦ ?_) hn
  exact AddSubmonoid.add_mem _
    (AddSubmonoid.closure_mono
      (Set.inter_subset_inter_right A (Set.Iic_subset_Iic.mpr (Nat.le_add_right a b))) ha)
    (AddSubmonoid.closure_mono
      (Set.inter_subset_inter_right A (Set.Iic_subset_Iic.mpr (Nat.le_add_left b a))) hb)

private lemma mem_closure_iff_exists_finset_Iic (A : Set ℕ) (n : ℕ) :
    n ∈ AddSubmonoid.closure A ↔
      ∃ B : Finset ℕ, ((B : Set ℕ) ⊆ Set.Iic n ∧ n ∈ AddSubmonoid.closure (B : Set ℕ)) ∧
        ∀ b : ℕ, b ∈ B → b ∈ A := by
  refine ⟨fun hn ↦ ?_, fun ⟨B, ⟨_, hnB⟩, hBA⟩ ↦
    AddSubmonoid.closure_mono (fun b hb ↦ hBA b hb) hnB⟩
  rw [mem_closure_iff_mem_closure_inter_Iic] at hn
  exact ⟨((Set.finite_Iic n).inter_of_right A).toFinset,
    ⟨fun _ hx ↦ ((Set.Finite.mem_toFinset _).mp hx).2, by simpa using hn⟩,
    fun _ hb ↦ ((Set.Finite.mem_toFinset _).mp hb).1⟩

/-- Forming the generated submonoid `AddSubmonoid.closure` is measurable. -/
@[fun_prop] theorem measurable_addSubmonoid_closure :
    Measurable (AddSubmonoid.closure : Set ℕ → AddSubmonoid ℕ) := by
  rw [measurable_comap_iff, measurable_set_iff]; intro n
  have h_eq : (fun x : Set ℕ ↦ n ∈ (SetLike.coe ∘ AddSubmonoid.closure) x) =
      fun A : Set ℕ ↦ ∃ B : Finset ℕ,
        ((B : Set ℕ) ⊆ Set.Iic n ∧ n ∈ AddSubmonoid.closure (B : Set ℕ)) ∧
          ∀ b : ℕ, b ∈ B → b ∈ A := by
    ext A; simp only [Function.comp_apply, SetLike.mem_coe]
    exact mem_closure_iff_exists_finset_Iic A n
  rw [h_eq]
  exact Measurable.exists fun _ ↦ measurable_const.and
    (Measurable.forall fun b ↦ measurable_const.imp (measurable_set_mem b))

/-- The event `{S : AddSubmonoid ℕ | S.IsNumericalSemigroup}` is measurable. -/
theorem measurableSet_isNumericalSemigroup :
    MeasurableSet {S : AddSubmonoid ℕ | S.IsNumericalSemigroup} := by
  simp_rw [AddSubmonoid.isNumericalSemigroup_iff_exists_bound]
  exact measurableSet_setOfPred.mpr (Measurable.exists fun _ ↦
    Measurable.forall fun n ↦ measurable_const.imp (measurable_mem_addSubmonoid n))

private lemma numericalConductor_eq_succ_iff (S : AddSubmonoid ℕ) (m : ℕ) :
    S.numericalConductor = m + 1 ↔ m ∉ S ∧ ∀ n : ℕ, m < n → n ∈ S := by
  rw [← AddSubmonoid.numericalFrobenius_eq_natCast_iff S m]
  have := AddSubmonoid.numericalFrobenius_add_one S; omega

private lemma numericalConductor_eq_zero_of_not_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : ¬ S.IsNumericalSemigroup) : S.numericalConductor = 0 := by
  by_contra hne
  obtain ⟨-, htail⟩ := (numericalConductor_eq_succ_iff S (S.numericalConductor - 1)).mp (by omega)
  exact hS ((AddSubmonoid.isNumericalSemigroup_iff_exists_bound S).mpr
    ⟨S.numericalConductor, fun n hn ↦ htail n (by omega)⟩)

/-- The conductor `AddSubmonoid.numericalConductor : AddSubmonoid ℕ → ℕ` is measurable. -/
@[fun_prop] theorem measurable_numericalConductor :
    Measurable (AddSubmonoid.numericalConductor : AddSubmonoid ℕ → ℕ) := by
  have hsucc (m : ℕ) : Measurable (fun S : AddSubmonoid ℕ ↦ S.numericalConductor = m + 1) := by
    simp_rw [numericalConductor_eq_succ_iff]
    exact (measurable_mem_addSubmonoid m).not.and
      (Measurable.forall fun n ↦ measurable_const.imp (measurable_mem_addSubmonoid n))
  refine measurable_to_countable' fun k ↦ ?_
  rcases k with _ | m
  · have h0 : AddSubmonoid.numericalConductor ⁻¹' {0} =
        {S : AddSubmonoid ℕ | ∀ m : ℕ, ¬ S.numericalConductor = m + 1} := by
      ext S; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      cases S.numericalConductor <;> simp
    rw [h0]; exact measurableSet_setOfPred.mpr (Measurable.forall fun m ↦ (hsucc m).not)
  · exact measurableSet_setOfPred.mpr (hsucc m)

/-- The integer Frobenius invariant `AddSubmonoid.numericalFrobenius` is measurable. -/
@[fun_prop] theorem measurable_numericalFrobenius :
    Measurable (AddSubmonoid.numericalFrobenius : AddSubmonoid ℕ → ℤ) := by
  rw [show AddSubmonoid.numericalFrobenius = fun S : AddSubmonoid ℕ ↦ (S.numericalConductor : ℤ) - 1
    from funext fun S ↦ eq_sub_of_add_eq (AddSubmonoid.numericalFrobenius_add_one S)]
  exact (Measurable.of_discrete (f := fun c : ℕ ↦ (c : ℤ) - 1)).comp measurable_numericalConductor

/-- The genus `AddSubmonoid.numericalGenus : AddSubmonoid ℕ → ℕ` is measurable. -/
@[fun_prop] theorem measurable_numericalGenus :
    Measurable (AddSubmonoid.numericalGenus : AddSubmonoid ℕ → ℕ) := by
  have hEq : AddSubmonoid.numericalGenus = fun S : AddSubmonoid ℕ ↦ ((S : Set ℕ)ᶜ).ncard := by
    ext S; rw [AddSubmonoid.numericalGenus_def]; congr 1; ext n
    exact AddSubmonoid.mem_numericalGaps S
  rw [hEq]; exact measurable_ncard.comp (measurable_compl.comp measurable_coe_addSubmonoid)

/-- The minimal generating set `AddSubmonoid.minimalGenerators` is measurable. -/
@[fun_prop] theorem measurable_minimalGenerators :
    Measurable (AddSubmonoid.minimalGenerators : AddSubmonoid ℕ → Set ℕ) := by
  rw [measurable_set_iff]; intro n
  simp_rw [AddSubmonoid.mem_minimalGenerators_iff, AddSubmonoid.isMinimalGenerator_iff]
  exact (measurable_mem_addSubmonoid n).and (measurable_const.and
    (Measurable.forall fun a ↦ (measurable_mem_addSubmonoid a).imp
      (Measurable.forall fun b ↦ (measurable_mem_addSubmonoid b).imp measurable_const)))

/-- The embedding dimension `AddSubmonoid.embeddingDimension : AddSubmonoid ℕ → ℕ` is measurable. -/
@[fun_prop] theorem measurable_embeddingDimension :
    Measurable (AddSubmonoid.embeddingDimension : AddSubmonoid ℕ → ℕ) :=
  measurable_ncard.comp measurable_minimalGenerators

/-! ### 2. Nonnegative Frobenius Number `frobeniusNat` and Deterministic Invariant Bounds -/

/-- Natural-number Frobenius invariant `sSup S.numericalGaps` of `S : AddSubmonoid ℕ`: equals the
largest gap when `S ≠ ⊤` is a numerical semigroup, and `0` when `S = ⊤` or has unbounded gaps. -/
@[expose] noncomputable def frobeniusNat (S : AddSubmonoid ℕ) : ℕ := sSup S.numericalGaps

/-- Definitional unfolding of `frobeniusNat`. -/
theorem frobeniusNat_def (S : AddSubmonoid ℕ) : frobeniusNat S = sSup S.numericalGaps := by rfl

/-- For the full submonoid `⊤ : AddSubmonoid ℕ`, `frobeniusNat ⊤ = 0`. -/
@[simp, grind =] theorem frobeniusNat_top : frobeniusNat ⊤ = 0 := by simp [frobeniusNat]

/-- If `S` is not a numerical semigroup, its gap set is unbounded and `frobeniusNat S = 0`. -/
theorem frobeniusNat_of_not_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (h : ¬ S.IsNumericalSemigroup) : frobeniusNat S = 0 := by
  have hnot : ¬ BddAbove S.numericalGaps := fun ⟨N, hN⟩ ↦
    h ((AddSubmonoid.isNumericalSemigroup_def S).mpr
      ((Set.finite_Iic N).subset fun x hx ↦ hN ((AddSubmonoid.mem_numericalGaps S).mpr hx)))
  rw [frobeniusNat_def, csSup_of_not_bddAbove hnot, csSup_empty]; rfl

/-- Unconditional identity `frobeniusNat S = S.numericalConductor - 1`. -/
theorem frobeniusNat_eq_numericalConductor_sub_one (S : AddSubmonoid ℕ) :
    frobeniusNat S = S.numericalConductor - 1 := by
  by_cases hS : S.IsNumericalSemigroup
  · by_cases htop : S = ⊤
    · subst htop; simp
    · have hc_mem : S.numericalConductor - 1 ∈ S.numericalGaps :=
        (AddSubmonoid.mem_numericalGaps _).mpr
          (AddSubmonoid.numericalConductor_sub_one_notMem hS htop)
      refine le_antisymm (csSup_le ⟨_, hc_mem⟩ fun g hg ↦ ?_)
        (le_csSup hS.finite_numericalGaps.bddAbove hc_mem)
      have hlt : g < S.numericalConductor :=
        AddSubmonoid.numericalGaps_subset_Iio_numericalConductor hS hg
      omega
  · rw [frobeniusNat_of_not_isNumericalSemigroup hS,
      numericalConductor_eq_zero_of_not_isNumericalSemigroup hS]

/-- Unconditional identity `frobeniusNat S = S.numericalFrobenius.toNat`. -/
theorem frobeniusNat_eq_toNat_numericalFrobenius (S : AddSubmonoid ℕ) :
    frobeniusNat S = S.numericalFrobenius.toNat := by
  rw [frobeniusNat_eq_numericalConductor_sub_one]
  have := AddSubmonoid.numericalFrobenius_add_one S; omega

/-- Measurability of `frobeniusNat : AddSubmonoid ℕ → ℕ`. -/
@[fun_prop] theorem measurable_frobeniusNat : Measurable frobeniusNat := by
  rw [funext frobeniusNat_eq_numericalConductor_sub_one]
  exact (Measurable.of_discrete (f := fun c : ℕ ↦ c - 1)).comp measurable_numericalConductor

/-- For any proper numerical semigroup `S ≠ ⊤`, `(frobeniusNat S : ℤ) = S.numericalFrobenius`. -/
theorem cast_frobeniusNat_eq_numericalFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (frobeniusNat S : ℤ) = S.numericalFrobenius := by
  rw [frobeniusNat_eq_toNat_numericalFrobenius]
  exact Int.toNat_of_nonneg (AddSubmonoid.numericalFrobenius_nonneg hS hne)

/-- Every proper numerical semigroup `S ≠ ⊤` satisfies `0 < frobeniusNat S`. -/
theorem frobeniusNat_pos {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    0 < frobeniusNat S := by
  have h1 : (1 : ℕ) ∉ S := fun h1S ↦
    hne (top_unique fun n _ ↦ by simpa using S.nsmul_mem h1S n)
  exact Nat.lt_of_lt_of_le Nat.one_pos
    (le_csSup hS.finite_numericalGaps.bddAbove ((AddSubmonoid.mem_numericalGaps _).mpr h1))

/-- For a numerical semigroup `S`, `frobeniusNat S = 0 ↔ S = ⊤`. -/
@[simp] theorem frobeniusNat_eq_zero_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    frobeniusNat S = 0 ↔ S = ⊤ :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (frobeniusNat_pos hS hne).ne' h0,
    fun htop ↦ htop ▸ frobeniusNat_top⟩

/-- For any proper numerical semigroup `S ≠ ⊤`, `frobeniusNat S ∉ S`. -/
theorem frobeniusNat_notMem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    frobeniusNat S ∉ S := by
  rw [frobeniusNat_eq_toNat_numericalFrobenius]
  exact AddSubmonoid.numericalFrobenius_toNat_notMem hS hne

/-- Every natural number strictly above `frobeniusNat S` belongs to a numerical semigroup `S`. -/
theorem mem_of_frobeniusNat_lt {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {n : ℕ}
    (hn : frobeniusNat S < n) : n ∈ S := by
  apply AddSubmonoid.mem_of_numericalConductor_le hS
  rw [frobeniusNat_eq_numericalConductor_sub_one] at hn; omega

/-- For every `S : AddSubmonoid ℕ`, `S.numericalGenus ≤ frobeniusNat S`. -/
theorem numericalGenus_le_frobeniusNat (S : AddSubmonoid ℕ) :
    S.numericalGenus ≤ frobeniusNat S := by
  by_cases hS : S.IsNumericalSemigroup
  · have hsub : S.numericalGaps ⊆ Set.Icc 1 (frobeniusNat S) := fun g hg ↦
      ⟨Nat.pos_of_ne_zero fun h0 ↦ ((AddSubmonoid.mem_numericalGaps _).mp hg) (h0 ▸ S.zero_mem),
        le_csSup hS.finite_numericalGaps.bddAbove hg⟩
    have hcard : (Set.Icc 1 (frobeniusNat S)).ncard = frobeniusNat S := by
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
    rw [AddSubmonoid.numericalGenus_def, ← hcard]
    exact Set.ncard_le_ncard hsub (Set.finite_Icc 1 (frobeniusNat S))
  · have hinf : S.numericalGaps.Infinite := fun hfin ↦
      hS ((AddSubmonoid.isNumericalSemigroup_def S).mpr
        (hfin.subset fun x hx ↦ (AddSubmonoid.mem_numericalGaps S).mpr hx))
    rw [AddSubmonoid.numericalGenus_def, hinf.ncard]; exact Nat.zero_le _

/-- For every `S : AddSubmonoid ℕ`, `frobeniusNat S ≤ 2 * S.numericalGenus`. -/
theorem frobeniusNat_le_two_mul_numericalGenus (S : AddSubmonoid ℕ) :
    frobeniusNat S ≤ 2 * S.numericalGenus := by
  by_cases hS : S.IsNumericalSemigroup
  · rw [frobeniusNat_eq_numericalConductor_sub_one]
    exact (Nat.sub_le _ 1).trans (AddSubmonoid.numericalConductor_le_two_mul_numericalGenus hS)
  · rw [frobeniusNat_of_not_isNumericalSemigroup hS]; exact Nat.zero_le _

/-- Every minimal generator of a numerical semigroup `S = AddSubmonoid.closure A` lies in
`A ∩ Set.Icc 1 (2 * frobeniusNat S + 1)`. -/
theorem minimalGenerators_subset_inter_Icc_two_mul_frobeniusNat_add_one
    {S : AddSubmonoid ℕ} {A : Set ℕ} (hclos : S = AddSubmonoid.closure A)
    (hS : S.IsNumericalSemigroup) :
    S.minimalGenerators ⊆ A ∩ Set.Icc 1 (2 * frobeniusNat S + 1) := by
  intro g hg
  have hmin := (AddSubmonoid.isMinimalGenerator_iff S g).mp
    ((AddSubmonoid.mem_minimalGenerators_iff S).mp hg)
  refine ⟨AddSubmonoid.minimalGenerators_subset_of_closure_eq hclos.symm hg, hmin.2.1, ?_⟩
  by_contra! hgt
  exact hmin.2.2 (frobeniusNat S + 1) (mem_of_frobeniusNat_lt hS (by omega))
    (g - (frobeniusNat S + 1)) (mem_of_frobeniusNat_lt hS (by omega))
    (by omega) (by omega) (by omega)

/-- For any proper numerical semigroup `S ≠ ⊤`, `S.embeddingDimension ≤ 2 * frobeniusNat S`. -/
theorem embeddingDimension_le_two_mul_frobeniusNat {S : AddSubmonoid ℕ}
    (hne : S ≠ ⊤) (hS : S.IsNumericalSemigroup) :
    S.embeddingDimension ≤ 2 * frobeniusNat S := by
  have hF_pos : 1 ≤ frobeniusNat S := frobeniusNat_pos hS hne
  let T : Finset ℕ := (Finset.Icc 1 (2 * frobeniusNat S + 1)).erase (frobeniusNat S)
  have hsub : S.minimalGenerators ⊆ (T : Set ℕ) := fun g hg ↦ by
    have hmem := minimalGenerators_subset_inter_Icc_two_mul_frobeniusNat_add_one
      S.closure_minimalGenerators.symm hS hg
    rw [Finset.coe_erase, Set.mem_sdiff, Finset.coe_Icc, Set.mem_singleton_iff]
    exact ⟨hmem.2, fun hEq ↦ frobeniusNat_notMem hS hne (hEq ▸ S.minimalGenerators_subset hg)⟩
  have hcard : (T : Set ℕ).ncard = 2 * frobeniusNat S := by
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hF_pos, by omega⟩),
      Nat.card_Icc]; omega
  rw [AddSubmonoid.embeddingDimension_def, ← hcard]
  exact Set.ncard_le_ncard hsub T.finite_toSet

/-- If `S = AddSubmonoid.closure A` is a numerical semigroup with `frobeniusNat S ≤ m`, then
`S.embeddingDimension ≤ (A ∩ Set.Icc 1 (2 * m + 1)).ncard`. -/
theorem embeddingDimension_le_ncard_generators_Icc {S : AddSubmonoid ℕ} {A : Set ℕ} {m : ℕ}
    (hclos : S = AddSubmonoid.closure A) (hS : S.IsNumericalSemigroup)
    (hF : frobeniusNat S ≤ m) :
    S.embeddingDimension ≤ (A ∩ Set.Icc 1 (2 * m + 1)).ncard :=
  Set.ncard_le_ncard
    ((minimalGenerators_subset_inter_Icc_two_mul_frobeniusNat_add_one hclos hS).trans
      (Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right (by omega))))
    ((Set.finite_Icc 1 (2 * m + 1)).inter_of_right A)

/-- Real-threshold version: if `S = AddSubmonoid.closure A` is a numerical semigroup with
`(frobeniusNat S : ℝ) ≤ u`, then `S.embeddingDimension ≤ (A ∩ Set.Icc 1 (⌊2 * u⌋₊ + 1)).ncard`. -/
theorem embeddingDimension_le_ncard_generators_Icc_floor {S : AddSubmonoid ℕ} {A : Set ℕ} {u : ℝ}
    (hclos : S = AddSubmonoid.closure A) (hS : S.IsNumericalSemigroup)
    (hF : (frobeniusNat S : ℝ) ≤ u) :
    S.embeddingDimension ≤ (A ∩ Set.Icc 1 (⌊2 * u⌋₊ + 1)).ncard := by
  have h2F : 2 * frobeniusNat S ≤ ⌊2 * u⌋₊ := Nat.le_floor (by push_cast; linarith)
  exact Set.ncard_le_ncard
    ((minimalGenerators_subset_inter_Icc_two_mul_frobeniusNat_add_one hclos hS).trans
      (Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right (by omega))))
    ((Set.finite_Icc 1 (⌊2 * u⌋₊ + 1)).inter_of_right A)

/-! ### 3. Selmer's Apéry Formula, Antimonotonicity, and Consecutive-Pair Bounds -/

/-- For any numerical semigroup `S` and positive `m ∈ S`,
`S.numericalFrobenius < (sSup (S.aperySet m) : ℤ)`. -/
private lemma numericalFrobenius_lt_sSup_aperySet {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    S.numericalFrobenius < ((sSup (S.aperySet m) : ℕ) : ℤ) := by
  rw [AddSubmonoid.numericalFrobenius_eq_sSup_aperySet_sub hS hm hm_pos]; omega

/-- Natural-number Selmer Apéry formula: for any numerical semigroup `S` (including `⊤`) and
positive `m ∈ S`, `frobeniusNat S = sSup (S.aperySet m) - m`. -/
theorem frobeniusNat_eq_sSup_aperySet_sub {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    frobeniusNat S = sSup (S.aperySet m) - m := by
  have := AddSubmonoid.numericalFrobenius_eq_sSup_aperySet_sub hS hm hm_pos
  rw [frobeniusNat_eq_toNat_numericalFrobenius]; omega

/-- Strict upper bound `frobeniusNat S < sSup (S.aperySet m)` for `S ≠ ⊤` and positive `m ∈ S`. -/
theorem frobeniusNat_lt_sSup_aperySet {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    frobeniusNat S < sSup (S.aperySet m) := by
  have := AddSubmonoid.numericalFrobenius_eq_sSup_aperySet_sub hS hm hm_pos
  have := AddSubmonoid.numericalFrobenius_nonneg hS hne
  rw [frobeniusNat_eq_sSup_aperySet_sub hS hm hm_pos]; omega

/-- Non-strict upper bound `frobeniusNat S ≤ sSup (S.aperySet m)` for any numerical semigroup `S`
and positive `m ∈ S`. -/
theorem frobeniusNat_le_sSup_aperySet {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    frobeniusNat S ≤ sSup (S.aperySet m) := by
  rw [frobeniusNat_eq_sSup_aperySet_sub hS hm hm_pos]; exact Nat.sub_le _ _

/-- Any submonoid containing a numerical semigroup is itself a numerical semigroup. -/
theorem isNumericalSemigroup_of_le {S' S : AddSubmonoid ℕ} (hle : S' ≤ S)
    (hS' : S'.IsNumericalSemigroup) : S.IsNumericalSemigroup := by
  rw [AddSubmonoid.isNumericalSemigroup_def] at hS' ⊢
  exact hS'.subset (Set.compl_subset_compl.mpr hle)

private lemma numericalConductor_anti {S' S : AddSubmonoid ℕ} (hle : S' ≤ S)
    (hS' : S'.IsNumericalSemigroup) : S.numericalConductor ≤ S'.numericalConductor :=
  (AddSubmonoid.numericalConductor_le_iff (isNumericalSemigroup_of_le hle hS')).mpr
    fun _ hn ↦ hle (AddSubmonoid.mem_of_numericalConductor_le hS' hn)

/-- Antimonotonicity of `frobeniusNat` on numerical semigroups: `S' ≤ S → F(S) ≤ F(S')`. -/
theorem frobeniusNat_anti {S' S : AddSubmonoid ℕ} (hle : S' ≤ S)
    (hS' : S'.IsNumericalSemigroup) : frobeniusNat S ≤ frobeniusNat S' := by
  rw [frobeniusNat_eq_numericalConductor_sub_one, frobeniusNat_eq_numericalConductor_sub_one]
  exact Nat.sub_le_sub_right (numericalConductor_anti hle hS') 1

/-- Antimonotonicity of the largest Apéry element for `S' ≤ S` and positive `m ∈ S'`. -/
theorem sSup_aperySet_anti {S' S : AddSubmonoid ℕ} (hle : S' ≤ S)
    (hS' : S'.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S') (hm_pos : 0 < m) :
    sSup (S.aperySet m) ≤ sSup (S'.aperySet m) := by
  have hS := isNumericalSemigroup_of_le hle hS'
  have := AddSubmonoid.numericalFrobenius_eq_sSup_aperySet_sub hS (hle hm) hm_pos
  have := AddSubmonoid.numericalFrobenius_eq_sSup_aperySet_sub hS' hm hm_pos
  have := numericalConductor_anti hle hS'
  have := AddSubmonoid.numericalFrobenius_add_one S
  have := AddSubmonoid.numericalFrobenius_add_one S'
  omega

/-- Locality of bounded Frobenius number: `AddSubmonoid.closure A` is a numerical semigroup with
`frobeniusNat ≤ m` iff the same holds for `AddSubmonoid.closure (A ∩ Set.Icc 1 (2 * m + 1))`. -/
theorem isNumericalSemigroup_and_frobeniusNat_le_iff_inter_Icc (A : Set ℕ) (m : ℕ) :
    ((AddSubmonoid.closure A).IsNumericalSemigroup ∧
        frobeniusNat (AddSubmonoid.closure A) ≤ m) ↔
      ((AddSubmonoid.closure (A ∩ Set.Icc 1 (2 * m + 1))).IsNumericalSemigroup ∧
        frobeniusNat (AddSubmonoid.closure (A ∩ Set.Icc 1 (2 * m + 1))) ≤ m) := by
  constructor
  · rintro ⟨hS, hF⟩
    have hmin : (AddSubmonoid.closure A).minimalGenerators ⊆ A ∩ Set.Icc 1 (2 * m + 1) :=
      (minimalGenerators_subset_inter_Icc_two_mul_frobeniusNat_add_one rfl hS).trans
        (Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right (by omega)))
    have hEq : AddSubmonoid.closure (A ∩ Set.Icc 1 (2 * m + 1)) = AddSubmonoid.closure A :=
      le_antisymm (AddSubmonoid.closure_mono Set.inter_subset_left)
        ((AddSubmonoid.closure_minimalGenerators _).symm.le.trans (AddSubmonoid.closure_mono hmin))
    rw [hEq]; exact ⟨hS, hF⟩
  · rintro ⟨hS₀, hF₀⟩
    have hle : AddSubmonoid.closure (A ∩ Set.Icc 1 (2 * m + 1)) ≤ AddSubmonoid.closure A :=
      AddSubmonoid.closure_mono Set.inter_subset_left
    exact ⟨isNumericalSemigroup_of_le hle hS₀, (frobeniusNat_anti hle hS₀).trans hF₀⟩

private lemma isNumericalSemigroup_closure_of_prime_mem_Icc {A : Set ℕ} {q b : ℕ}
    (hq : q.Prime) (hqA : q ∈ A) (hbA : b ∈ A) (hb1 : 1 ≤ b) (hb2 : b ≤ q - 1) :
    (AddSubmonoid.closure A).IsNumericalSemigroup := by
  have hcop : q.Coprime b := hq.coprime_iff_not_dvd.mpr fun hdvd ↦ by
    have := Nat.le_of_dvd (by omega) hdvd; have := hq.two_le; omega
  refine isNumericalSemigroup_of_le (S' := AddSubmonoid.closure ({q, b} : Set ℕ)) ?_
    ((AddSubmonoid.isNumericalSemigroup_closure_pair_iff q b).mpr hcop)
  refine AddSubmonoid.closure_mono fun x hx ↦ ?_
  rcases hx with rfl | rfl <;> assumption

/-- Deterministic bridge from `k`-subset sums in `ZMod q` to an Apéry-set bound `k * (q - 1)`. -/
theorem sSup_aperySet_le_mul_pred_of_sum_surj {q k : ℕ} (hq : q.Prime) {B : Finset ℕ}
    (hB : (B : Set ℕ) ⊆ Set.Icc 1 (q - 1)) (hk : 1 ≤ k)
    (hsurj : ∀ z : ZMod q, ∃ K ⊆ B, K.card = k ∧ (∑ x ∈ K, (x : ZMod q)) = z) :
    (AddSubmonoid.closure (insert q (B : Set ℕ))).IsNumericalSemigroup ∧
      sSup ((AddSubmonoid.closure (insert q (B : Set ℕ))).aperySet q) ≤ k * (q - 1) := by
  let S' := AddSubmonoid.closure (insert q (B : Set ℕ))
  obtain ⟨K₀, hK₀B, hK₀card, -⟩ := hsurj 0
  obtain ⟨b, hbK₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hK₀card ▸ hk))
  have hb_Icc := Set.mem_Icc.mp (hB (hK₀B hbK₀))
  refine ⟨isNumericalSemigroup_closure_of_prime_mem_Icc hq (Set.mem_insert q _)
      (Set.mem_insert_of_mem q (hK₀B hbK₀)) hb_Icc.1 hb_Icc.2,
    csSup_le ⟨0, AddSubmonoid.zero_mem_aperySet S' hq.pos⟩ fun w hw ↦ ?_⟩
  obtain ⟨K, hKB, hKcard, hKsum⟩ := hsurj (w : ZMod q)
  have hs_mem : (∑ x ∈ K, x) ∈ S' :=
    S'.sum_mem fun x hx ↦ AddSubmonoid.subset_closure (Set.mem_insert_of_mem q (hKB hx))
  have hs_mod : (∑ x ∈ K, x) ≡ w [MOD q] :=
    (ZMod.natCast_eq_natCast_iff _ _ q).mp (by simpa [Nat.cast_sum] using hKsum)
  have hw_le : w ≤ ∑ x ∈ K, x :=
    ((AddSubmonoid.mem_aperySet_iff_isLeast
      (AddSubmonoid.subset_closure (Set.mem_insert q _)) hq.pos).mp hw).2 ⟨hs_mem, hs_mod⟩
  exact hw_le.trans ((Finset.sum_le_sum fun x hx ↦ (Set.mem_Icc.mp (hB (hKB hx))).2).trans_eq
    (by simp [hKcard]))

/-- Two-generator Frobenius formula for coprime positive integers `a, b ≥ 1`. -/
theorem frobeniusNat_closure_pair {a b : ℕ} (hcop : a.Coprime b) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    frobeniusNat (AddSubmonoid.closure ({a, b} : Set ℕ)) = (a - 1) * (b - 1) - 1 := by
  rcases eq_or_lt_of_le ha with rfl | ha_gt
  · have htop : AddSubmonoid.closure ({1, b} : Set ℕ) = ⊤ := top_unique fun n _ ↦ by
      simpa using (AddSubmonoid.closure ({1, b} : Set ℕ)).nsmul_mem
        (AddSubmonoid.subset_closure (Set.mem_insert 1 {b})) n
    simp [htop]
  · rcases eq_or_lt_of_le hb with rfl | hb_gt
    · have htop : AddSubmonoid.closure ({a, 1} : Set ℕ) = ⊤ := top_unique fun n _ ↦ by
        simpa using (AddSubmonoid.closure ({a, 1} : Set ℕ)).nsmul_mem
          (AddSubmonoid.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton 1))) n
      simp [htop]
    · have hfrob := frobeniusNumber_iff.mp (frobeniusNumber_pair hcop ha_gt hb_gt)
      have hZ : (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius =
          ((a * b - a - b : ℕ) : ℤ) :=
        (AddSubmonoid.numericalFrobenius_eq_natCast_iff _ _).mpr hfrob
      have hab : a + b ≤ a * b := Nat.add_le_mul ha_gt hb_gt
      have ha_ab : a ≤ a * b := by omega
      have hb_sub : b ≤ a * b - a := by omega
      have hab1 : 1 ≤ (a - 1) * (b - 1) := Nat.mul_pos (by omega) (by omega)
      have h_alg : a * b - a - b = (a - 1) * (b - 1) - 1 := by
        zify [hb_sub, ha_ab, ha, hb, hab1]; ring
      rw [frobeniusNat_eq_toNat_numericalFrobenius, hZ, Int.toNat_natCast, h_alg]

/-- For every `m ≥ 1`, `frobeniusNat ⟨m, m + 1⟩ = (m - 1) * m - 1`. -/
theorem frobeniusNat_closure_consecutive {m : ℕ} (hm : 1 ≤ m) :
    frobeniusNat (AddSubmonoid.closure ({m, m + 1} : Set ℕ)) = (m - 1) * m - 1 := by
  simpa using frobeniusNat_closure_pair (a := m) (b := m + 1) (by simp) hm (by omega)

/-- For every `n : ℕ`, `⟨2 * n, 2 * n + 1⟩` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_two_mul_consecutive (n : ℕ) :
    (AddSubmonoid.closure ({2 * n, 2 * n + 1} : Set ℕ)).IsNumericalSemigroup :=
  (AddSubmonoid.isNumericalSemigroup_closure_pair_iff (2 * n) (2 * n + 1)).mpr (by simp)

/-- For every `n ≥ 1`, `frobeniusNat ⟨2 * n, 2 * n + 1⟩ = (2 * n - 1) * (2 * n) - 1`. -/
theorem frobeniusNat_closure_two_mul_consecutive {n : ℕ} (hn : 1 ≤ n) :
    frobeniusNat (AddSubmonoid.closure ({2 * n, 2 * n + 1} : Set ℕ)) =
      (2 * n - 1) * (2 * n) - 1 := frobeniusNat_closure_consecutive (by omega)

/-- For every `n ≥ 1`, `(2 * n - 1) * (2 * n) - 1 < 4 * n ^ 2`. -/
theorem two_mul_sub_one_mul_two_mul_sub_one_lt {n : ℕ} (hn : 1 ≤ n) :
    (2 * n - 1) * (2 * n) - 1 < 4 * n ^ 2 := by
  have h1 : (2 * n - 1) * (2 * n) < (2 * n) * (2 * n) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h2 : (2 * n) * (2 * n) = 4 * n ^ 2 := by ring
  omega

/-- Whenever `2 * n ∈ S` and `2 * n + 1 ∈ S` with `n ≥ 1`, `S` is a numerical semigroup and
`frobeniusNat S ≤ (2 * n - 1) * (2 * n) - 1 < 4 * n ^ 2`. -/
theorem frobeniusNat_lt_four_mul_sq_of_mem_consecutive {S : AddSubmonoid ℕ} {n : ℕ}
    (hn : 1 ≤ n) (h_even : 2 * n ∈ S) (h_odd : 2 * n + 1 ∈ S) :
    S.IsNumericalSemigroup ∧
      frobeniusNat S ≤ (2 * n - 1) * (2 * n) - 1 ∧ frobeniusNat S < 4 * n ^ 2 := by
  have hle : AddSubmonoid.closure ({2 * n, 2 * n + 1} : Set ℕ) ≤ S :=
    AddSubmonoid.closure_le.mpr fun x hx ↦ by rcases hx with rfl | rfl <;> assumption
  have hpair := isNumericalSemigroup_closure_two_mul_consecutive n
  have hF_le : frobeniusNat S ≤ (2 * n - 1) * (2 * n) - 1 :=
    frobeniusNat_closure_two_mul_consecutive hn ▸ frobeniusNat_anti hle hpair
  exact ⟨isNumericalSemigroup_of_le hle hpair, hF_le,
    lt_of_le_of_lt hF_le (two_mul_sub_one_mul_two_mul_sub_one_lt hn)⟩

/-! ### 4. Box Model and Erdős–Rényi Random Numerical Semigroup Measures -/

/-- Finite set `G(T) = {A ∈ ℕⁿ : gcd(A) = 1, |A|_∞ ≤ T}` of coprime `n`-tuples in `{0, …, T}ⁿ`. -/
@[expose] def boxGeneratorTuples (n T : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 0 T).filter fun A ↦ Finset.univ.gcd A = 1

/-- Definitional unfolding of `boxGeneratorTuples`. -/
theorem boxGeneratorTuples_def (n T : ℕ) :
    boxGeneratorTuples n T =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 0 T).filter fun A ↦ Finset.univ.gcd A = 1 := by
  rfl

/-- Membership characterization for `boxGeneratorTuples n T`. -/
@[simp, grind =] theorem mem_boxGeneratorTuples_iff {n T : ℕ} {A : Fin n → ℕ} :
    A ∈ boxGeneratorTuples n T ↔ (∀ i : Fin n, A i ≤ T) ∧ Finset.univ.gcd A = 1 := by
  simp [boxGeneratorTuples]

/-- When `1 ≤ n` and `1 ≤ T`, `boxGeneratorTuples n T` is nonempty (witnessed by `fun _ ↦ 1`). -/
theorem boxGeneratorTuples_nonempty {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) :
    (boxGeneratorTuples n T).Nonempty := by
  refine ⟨fun _ ↦ 1, mem_boxGeneratorTuples_iff.mpr ⟨fun _ ↦ hT, ?_⟩⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact Nat.dvd_one.mp (Finset.gcd_dvd Finset.univ_nonempty.choose_spec)

/-- Finite set of numerical semigroups generated by tuples `A ∈ boxGeneratorTuples n T`. -/
noncomputable def boxSemigroupSet (n T : ℕ) : Finset (AddSubmonoid ℕ) :=
  ((boxGeneratorTuples n T).finite_toSet.image
    fun A ↦ AddSubmonoid.closure (Set.range A)).toFinset

/-- Coercion of `boxSemigroupSet n T` to `Set (AddSubmonoid ℕ)`. -/
@[simp, grind =] theorem coe_boxSemigroupSet (n T : ℕ) :
    (boxSemigroupSet n T : Set (AddSubmonoid ℕ)) =
      (fun A ↦ AddSubmonoid.closure (Set.range A)) '' (boxGeneratorTuples n T : Set (Fin n → ℕ)) :=
  Set.Finite.coe_toFinset _

/-- Membership characterization for `boxSemigroupSet n T`. -/
@[simp] theorem mem_boxSemigroupSet_iff {n T : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ boxSemigroupSet n T ↔
      ∃ A ∈ boxGeneratorTuples n T, AddSubmonoid.closure (Set.range A) = S := by
  simp [boxSemigroupSet]

/-- Uniform probability measure over `boxSemigroupSet n T`. -/
@[expose] noncomputable def boxModelMeasure (n T : ℕ) : Measure (AddSubmonoid ℕ) :=
  ProbabilityTheory.uniformOn (boxSemigroupSet n T : Set (AddSubmonoid ℕ))

/-- Definitional unfolding of `boxModelMeasure`. -/
theorem boxModelMeasure_def (n T : ℕ) :
    boxModelMeasure n T =
      ProbabilityTheory.uniformOn (boxSemigroupSet n T : Set (AddSubmonoid ℕ)) := by rfl

/-- When `1 ≤ n` and `1 ≤ T`, `boxModelMeasure n T` is a probability measure. -/
theorem isProbabilityMeasure_boxModelMeasure {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) :
    IsProbabilityMeasure (boxModelMeasure n T) := by
  obtain ⟨A, hA⟩ := boxGeneratorTuples_nonempty hn hT
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (boxSemigroupSet n T).finite_toSet
    ⟨AddSubmonoid.closure (Set.range A), (coe_boxSemigroupSet n T).symm ▸ ⟨A, hA, rfl⟩⟩

/-- Tuple-uniform pushforward box-model law under `A ↦ AddSubmonoid.closure (Set.range A)`. -/
@[expose] noncomputable def boxTuplePushforwardMeasure (n T : ℕ) : Measure (AddSubmonoid ℕ) :=
  (ProbabilityTheory.uniformOn (boxGeneratorTuples n T : Set (Fin n → ℕ))).map
    fun A ↦ AddSubmonoid.closure (Set.range A)

/-- Definitional unfolding of `boxTuplePushforwardMeasure`. -/
theorem boxTuplePushforwardMeasure_def (n T : ℕ) :
    boxTuplePushforwardMeasure n T =
      (ProbabilityTheory.uniformOn (boxGeneratorTuples n T : Set (Fin n → ℕ))).map
        fun A ↦ AddSubmonoid.closure (Set.range A) := by rfl

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf .univ, Set.preimage_univ, measure_univ]⟩

/-- When `1 ≤ n` and `1 ≤ T`, `boxTuplePushforwardMeasure n T` is a probability measure. -/
theorem isProbabilityMeasure_boxTuplePushforwardMeasure {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) :
    IsProbabilityMeasure (boxTuplePushforwardMeasure n T) := by
  have : IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (boxGeneratorTuples n T : Set (Fin n → ℕ))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (boxGeneratorTuples n T).finite_toSet
      (Finset.coe_nonempty.mpr (boxGeneratorTuples_nonempty hn hT))
  refine isProbabilityMeasure_map_of_measurable (measurable_addSubmonoid_closure.comp ?_)
  refine measurable_set_iff.mpr fun k ↦ ?_
  simp_rw [Set.mem_range]
  exact Measurable.exists fun i ↦ (Measurable.of_discrete (f := (· = k))).comp
    (measurable_pi_apply i)

/-- Clamping `p : ℝ` into `unitInterval = Set.Icc 0 1` via `max 0 (min 1 p)`. -/
@[expose] def probClamp (p : ℝ) : unitInterval :=
  ⟨max 0 (min 1 p), by exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

/-- Definitional unfolding of `(probClamp p : ℝ)`. -/
theorem probClamp_def (p : ℝ) : (probClamp p : ℝ) = max 0 (min 1 p) := by rfl

/-- When `p ∈ Set.Icc 0 1`, `probClamp p` coerces back to `p`. -/
@[simp, grind =] theorem coe_probClamp_of_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (probClamp p : ℝ) = p := (max_eq_right (le_min zero_le_one hp.1)).trans (min_eq_right hp.2)

/-- Generator-set distribution for the bounded Erdős–Rényi model on `{1, …, M}`. -/
@[expose] noncomputable def erGeneratorMeasure (M : ℕ) (p : ℝ) : Measure (Set ℕ) :=
  ProbabilityTheory.setBernoulli (Set.Icc 1 M) (probClamp p)

/-- Definitional unfolding of `erGeneratorMeasure`. -/
theorem erGeneratorMeasure_def (M : ℕ) (p : ℝ) :
    erGeneratorMeasure M p = ProbabilityTheory.setBernoulli (Set.Icc 1 M) (probClamp p) := by rfl

/-- `erGeneratorMeasure M p` is a probability measure. -/
instance instIsProbabilityMeasureErGeneratorMeasure (M : ℕ) (p : ℝ) :
    IsProbabilityMeasure (erGeneratorMeasure M p) := by rw [erGeneratorMeasure_def]; infer_instance

/-- Generator-set distribution for the unconstrained Erdős–Rényi model on `Set.Ici 1`. -/
@[expose] noncomputable def unconstrainedErGeneratorMeasure (p : ℝ) : Measure (Set ℕ) :=
  ProbabilityTheory.setBernoulli (Set.Ici 1) (probClamp p)

/-- Definitional unfolding of `unconstrainedErGeneratorMeasure`. -/
theorem unconstrainedErGeneratorMeasure_def (p : ℝ) :
    unconstrainedErGeneratorMeasure p =
      ProbabilityTheory.setBernoulli (Set.Ici 1) (probClamp p) := by rfl

/-- `unconstrainedErGeneratorMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureUnconstrainedErGeneratorMeasure (p : ℝ) :
    IsProbabilityMeasure (unconstrainedErGeneratorMeasure p) := by
  rw [unconstrainedErGeneratorMeasure_def]; infer_instance

/-- Bounded Erdős–Rényi numerical semigroup distribution `S(M, p)`. -/
@[expose] noncomputable def erSemigroupMeasure (M : ℕ) (p : ℝ) : Measure (AddSubmonoid ℕ) :=
  (erGeneratorMeasure M p).map AddSubmonoid.closure

/-- Definitional unfolding of `erSemigroupMeasure`. -/
theorem erSemigroupMeasure_def (M : ℕ) (p : ℝ) :
    erSemigroupMeasure M p = (erGeneratorMeasure M p).map AddSubmonoid.closure := by rfl

/-- `erSemigroupMeasure M p` is a probability measure. -/
instance instIsProbabilityMeasureErSemigroupMeasure (M : ℕ) (p : ℝ) :
    IsProbabilityMeasure (erSemigroupMeasure M p) :=
  isProbabilityMeasure_map_of_measurable measurable_addSubmonoid_closure

/-- Unconstrained Erdős–Rényi numerical semigroup distribution `S(p)`. -/
@[expose] noncomputable def unconstrainedErSemigroupMeasure (p : ℝ) : Measure (AddSubmonoid ℕ) :=
  (unconstrainedErGeneratorMeasure p).map AddSubmonoid.closure

/-- Definitional unfolding of `unconstrainedErSemigroupMeasure`. -/
theorem unconstrainedErSemigroupMeasure_def (p : ℝ) :
    unconstrainedErSemigroupMeasure p =
      (unconstrainedErGeneratorMeasure p).map AddSubmonoid.closure := by rfl

/-- `unconstrainedErSemigroupMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureUnconstrainedErSemigroupMeasure (p : ℝ) :
    IsProbabilityMeasure (unconstrainedErSemigroupMeasure p) :=
  isProbabilityMeasure_map_of_measurable measurable_addSubmonoid_closure

/-- Removing `0` from a generating set does not change `AddSubmonoid.closure`. -/
@[simp] theorem closure_inter_Ici_one (A : Set ℕ) :
    AddSubmonoid.closure (A ∩ Set.Ici 1) = AddSubmonoid.closure A := by
  refine le_antisymm (AddSubmonoid.closure_mono Set.inter_subset_left)
    (AddSubmonoid.closure_le.mpr fun x hx ↦ ?_)
  rcases eq_or_ne x 0 with rfl | hx0
  · exact AddSubmonoid.zero_mem _
  · exact AddSubmonoid.subset_closure ⟨hx, Nat.pos_of_ne_zero hx0⟩

private lemma map_inter_setBernoulli (u v : Set ℕ) (q : unitInterval) :
    (ProbabilityTheory.setBernoulli u q).map (fun A : Set ℕ ↦ A ∩ v) =
      ProbabilityTheory.setBernoulli (u ∩ v) q := by
  rw [ProbabilityTheory.setBernoulli_eq_map, ProbabilityTheory.setBernoulli_eq_map,
    Measure.map_map (by fun_prop) (by fun_prop)]
  let g : ℕ → Prop → Prop := fun i b ↦ b ∧ i ∈ v
  have hg : ∀ i, Measurable (g i) := fun _ ↦ measurable_id.and measurable_const
  have h_comp : ((fun A : Set ℕ ↦ A ∩ v) ∘ fun f : ℕ → Prop ↦ {i | f i}) =
      ((fun f : ℕ → Prop ↦ {i | f i}) ∘ fun (f : ℕ → Prop) (i : ℕ) ↦ g i (f i)) := by
    ext f i; simp [g]
  rw [h_comp, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_pi _ hg]
  have hber : (fun i : ℕ ↦ (ProbabilityTheory.bernoulliMeasure (i ∈ u) False q).map (g i)) =
      fun i : ℕ ↦ ProbabilityTheory.bernoulliMeasure (i ∈ u ∩ v) False q := by
    funext i; rw [ProbabilityTheory.map_bernoulliMeasure]; congr 1; simp [g]
  rw [hber]

/-- Sampling on `Set.univ` (`ℕ` including `0`) or `Set.Ici 1` (`ℕ₊`) induces the identical law of
`AddSubmonoid.closure` on `AddSubmonoid ℕ`. -/
theorem map_closure_setBernoulli_univ_eq_Ici_one (q : unitInterval) :
    (ProbabilityTheory.setBernoulli (Set.univ : Set ℕ) q).map AddSubmonoid.closure =
      (ProbabilityTheory.setBernoulli (Set.Ici 1) q).map AddSubmonoid.closure := by
  have h1 := congrArg (Measure.map AddSubmonoid.closure)
    (map_inter_setBernoulli (Set.univ : Set ℕ) (Set.Ici 1) q)
  rw [Set.univ_inter, Measure.map_map measurable_addSubmonoid_closure (by fun_prop)] at h1
  simpa [Function.comp_def, closure_inter_Ici_one] using h1

/-- Restricting `unconstrainedErGeneratorMeasure p` to `{1, …, M}` yields
`erGeneratorMeasure M p`. -/
theorem map_inter_Icc_unconstrainedErGeneratorMeasure (M : ℕ) (p : ℝ) :
    (unconstrainedErGeneratorMeasure p).map (fun A : Set ℕ ↦ A ∩ Set.Icc 1 M) =
      erGeneratorMeasure M p := by
  have hEq : Set.Ici 1 ∩ Set.Icc 1 M = Set.Icc 1 M :=
    Set.inter_eq_right.mpr fun _ hx ↦ (Set.mem_Icc.mp hx).1
  rw [unconstrainedErGeneratorMeasure_def, erGeneratorMeasure_def, map_inter_setBernoulli, hEq]

private lemma map_mem_setBernoulli (u : Set ℕ) (q : unitInterval) (n : ℕ) :
    (ProbabilityTheory.setBernoulli u q).map (fun A : Set ℕ ↦ n ∈ A) =
      ProbabilityTheory.bernoulliMeasure (n ∈ u) False q := by
  rw [ProbabilityTheory.setBernoulli_eq_map, Measure.map_map (measurable_set_mem n) (by fun_prop)]
  simpa [Function.comp_def] using
    Measure.infinitePi_map_eval (fun i : ℕ ↦ ProbabilityTheory.bernoulliMeasure (i ∈ u) False q) n

private lemma iIndepFun_mem_setBernoulli (u : Set ℕ) (q : unitInterval) :
    ProbabilityTheory.iIndepFun (fun (n : ℕ) (A : Set ℕ) ↦ n ∈ A)
      (ProbabilityTheory.setBernoulli u q) := by
  rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_infinitePi_map measurable_set_mem]
  simp_rw [map_mem_setBernoulli]
  rw [ProbabilityTheory.setBernoulli_eq_map,
    Measure.map_map (Measurable.of_eval measurable_set_mem) (by fun_prop)]
  exact Measure.map_id

/-- Coordinate membership events `(fun A ↦ n ∈ A)` are mutually independent under
`unconstrainedErGeneratorMeasure p`. -/
theorem iIndepFun_mem_unconstrainedErGeneratorMeasure (p : ℝ) :
    ProbabilityTheory.iIndepFun (fun (n : ℕ) (A : Set ℕ) ↦ n ∈ A)
      (unconstrainedErGeneratorMeasure p) :=
  iIndepFun_mem_setBernoulli (Set.Ici 1) (probClamp p)

/-- Positive-integer membership events `(fun A ↦ n + 1 ∈ A)` (`n : ℕ`) are mutually independent
under `unconstrainedErGeneratorMeasure p`. -/
theorem iIndepFun_mem_succ_unconstrainedErGeneratorMeasure (p : ℝ) :
    ProbabilityTheory.iIndepFun (fun (n : ℕ) (A : Set ℕ) ↦ n + 1 ∈ A)
      (unconstrainedErGeneratorMeasure p) :=
  (iIndepFun_mem_unconstrainedErGeneratorMeasure p).precomp Nat.succ_injective

/-- Real-valued Bernoulli indicator variables `1_{n ∈ A}` are mutually independent under
`unconstrainedErGeneratorMeasure p`. -/
theorem iIndepFun_indicator_unconstrainedErGeneratorMeasure (p : ℝ) :
    ProbabilityTheory.iIndepFun
      (fun (n : ℕ) (A : Set ℕ) ↦ ({B : Set ℕ | n ∈ B} : Set (Set ℕ)).indicator (1 : Set ℕ → ℝ) A)
      (unconstrainedErGeneratorMeasure p) := by
  classical
  let g : Prop → ℝ := fun b ↦ if b then 1 else 0
  have hEq : (fun (n : ℕ) (A : Set ℕ) ↦
        ({B : Set ℕ | n ∈ B} : Set (Set ℕ)).indicator (1 : Set ℕ → ℝ) A) =
      fun (n : ℕ) (A : Set ℕ) ↦ g (n ∈ A) := by ext n A; simp [g, Set.indicator_apply]
  rw [hEq]
  exact (iIndepFun_mem_unconstrainedErGeneratorMeasure p).comp (fun _ ↦ g)
    (fun _ ↦ Measurable.of_discrete)

/-- Bounded-model membership events `(fun A ↦ (i : ℕ) + 1 ∈ A)` (`i : Fin M`) are mutually
independent under `erGeneratorMeasure M p`. -/
theorem iIndepFun_mem_erGeneratorMeasure (M : ℕ) (p : ℝ) :
    ProbabilityTheory.iIndepFun (fun (i : Fin M) (A : Set ℕ) ↦ (i : ℕ) + 1 ∈ A)
      (erGeneratorMeasure M p) :=
  (iIndepFun_mem_setBernoulli (Set.Icc 1 M) (probClamp p)).precomp
    fun _ _ hij ↦ Fin.ext (Nat.succ.inj hij)

private lemma setBernoulli_cylinder {u : Set ℕ} {I J : Finset ℕ} (hIu : (I : Set ℕ) ⊆ u)
    (hJu : (J : Set ℕ) ⊆ u) (hdisj : Disjoint I J) (q : unitInterval) :
    ProbabilityTheory.setBernoulli u q {A : Set ℕ | (∀ i ∈ I, i ∈ A) ∧ (∀ j ∈ J, j ∉ A)} =
      (unitInterval.toNNReal q : ℝ≥0∞) ^ I.card *
        (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) ^ J.card := by
  rw [ProbabilityTheory.setBernoulli_apply']
  let t : ℕ → Set Prop := fun k ↦ if k ∈ I then {True} else {False}
  have hpre : (fun f : ℕ → Prop ↦ {k | f k}) ⁻¹'
      {A : Set ℕ | (∀ i ∈ I, i ∈ A) ∧ (∀ j ∈ J, j ∉ A)} =
      ((I ∪ J : Finset ℕ) : Set ℕ).pi t := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.coe_union, Set.mem_pi, Set.mem_union,
      Finset.mem_coe, t]
    exact ⟨fun ⟨hI, hJ⟩ k hk ↦ hk.elim (fun hkI ↦ by simp [hkI, hI k hkI])
        (fun hkJ ↦ by simp [Finset.disjoint_right.mp hdisj hkJ, hJ k hkJ]),
      fun h ↦ ⟨fun i hi ↦ by simpa [hi] using h i (Or.inl hi),
        fun j hj ↦ by simpa [Finset.disjoint_right.mp hdisj hj] using h j (Or.inr hj)⟩⟩
  rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ .of_discrete), Finset.prod_union hdisj]
  have hprodI : (∏ i ∈ I, ProbabilityTheory.bernoulliMeasure (i ∈ u) False q (t i)) =
      (unitInterval.toNNReal q : ℝ≥0∞) ^ I.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [t, hi, hIu hi]
  have hprodJ : (∏ j ∈ J, ProbabilityTheory.bernoulliMeasure (j ∈ u) False q (t j)) =
      (unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0∞) ^ J.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj ↦ by
      simp [t, Finset.disjoint_right.mp hdisj hj, hJu hj]
  rw [hprodI, hprodJ]

private lemma setBernoulli_real_cylinder {u : Set ℕ} {I J : Finset ℕ} (hIu : (I : Set ℕ) ⊆ u)
    (hJu : (J : Set ℕ) ⊆ u) (hdisj : Disjoint I J) (q : unitInterval) :
    (ProbabilityTheory.setBernoulli u q).real
        {A : Set ℕ | (∀ i ∈ I, i ∈ A) ∧ (∀ j ∈ J, j ∉ A)} =
      (q : ℝ) ^ I.card * (1 - (q : ℝ)) ^ J.card := by
  simp [measureReal_def, setBernoulli_cylinder hIu hJu hdisj q]

/-- Real-valued cylinder probability under `unconstrainedErGeneratorMeasure p` for `p ∈ [0, 1]`. -/
theorem unconstrainedErGeneratorMeasure_real_cylinder {I J : Finset ℕ}
    (hI : ∀ i ∈ I, 1 ≤ i) (hJ : ∀ j ∈ J, 1 ≤ j) (hdisj : Disjoint I J)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (unconstrainedErGeneratorMeasure p).real
        {A : Set ℕ | (∀ i ∈ I, i ∈ A) ∧ (∀ j ∈ J, j ∉ A)} =
      p ^ I.card * (1 - p) ^ J.card := by
  rw [unconstrainedErGeneratorMeasure_def,
    setBernoulli_real_cylinder (fun i hi ↦ hI i hi) (fun j hj ↦ hJ j hj) hdisj,
    coe_probClamp_of_mem_Icc hp]

/-- For `1 ≤ n` and `p ∈ [0, 1]`, `(unconstrainedErGeneratorMeasure p).real {A | n ∈ A} = p`. -/
@[simp] theorem unconstrainedErGeneratorMeasure_real_mem {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (unconstrainedErGeneratorMeasure p).real {A : Set ℕ | n ∈ A} = p := by
  simpa using unconstrainedErGeneratorMeasure_real_cylinder (I := {n}) (J := ∅)
    (by simp [hn]) (by simp) (by simp) hp

/-- For `1 ≤ n` and `p ∈ [0, 1]`, `(unconstrainedErGeneratorMeasure p).real {A | n ∉ A} = 1 - p`. -/
@[simp] theorem unconstrainedErGeneratorMeasure_real_notMem {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (unconstrainedErGeneratorMeasure p).real {A : Set ℕ | n ∉ A} = 1 - p := by
  simpa using unconstrainedErGeneratorMeasure_real_cylinder (I := ∅) (J := {n})
    (by simp) (by simp [hn]) (by simp) hp

/-- Real-valued cylinder probability under `erGeneratorMeasure M p` for `p ∈ [0, 1]`. -/
theorem erGeneratorMeasure_real_cylinder {M : ℕ} {I J : Finset ℕ}
    (hI : (I : Set ℕ) ⊆ Set.Icc 1 M) (hJ : (J : Set ℕ) ⊆ Set.Icc 1 M) (hdisj : Disjoint I J)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (erGeneratorMeasure M p).real {A : Set ℕ | (∀ i ∈ I, i ∈ A) ∧ (∀ j ∈ J, j ∉ A)} =
      p ^ I.card * (1 - p) ^ J.card := by
  rw [erGeneratorMeasure_def, setBernoulli_real_cylinder hI hJ hdisj, coe_probClamp_of_mem_Icc hp]

/-- For `n ∈ Set.Icc 1 M` and `p ∈ [0, 1]`, `(erGeneratorMeasure M p).real {A | n ∈ A} = p`. -/
@[simp] theorem erGeneratorMeasure_real_mem {M n : ℕ} (hn : n ∈ Set.Icc 1 M)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (erGeneratorMeasure M p).real {A : Set ℕ | n ∈ A} = p := by
  simpa using erGeneratorMeasure_real_cylinder (I := {n}) (J := ∅)
    (by simpa using hn) (by simp) (by simp) hp

/-! ### 5. Target Scale `f(p)` and Typical Generation Events `D₁, D₂, D₃` -/

/-- Target scale `f(p) = (1 / p) * (Real.log (1 / p)) ^ 2` for the prime search window. -/
@[expose] noncomputable def aperyScale (p : ℝ) : ℝ := (1 / p) * (Real.log (1 / p)) ^ 2

/-- Definitional unfolding of `aperyScale`. -/
theorem aperyScale_def (p : ℝ) : aperyScale p = (1 / p) * (Real.log (1 / p)) ^ 2 := by rfl

/-- When `0 ≤ p`, `0 ≤ aperyScale p`. -/
theorem aperyScale_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ aperyScale p := by
  rw [aperyScale_def]; positivity

/-- When `0 < p < 1`, `0 < aperyScale p`. -/
theorem aperyScale_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < aperyScale p := by
  rw [aperyScale_def]
  have : 0 < Real.log (1 / p) := Real.log_pos (one_lt_one_div hp0 hp1)
  positivity

/-- Algebraic identity `p * aperyScale p = (Real.log (1 / p)) ^ 2` for `p ≠ 0`. -/
theorem mul_aperyScale {p : ℝ} (hp : p ≠ 0) :
    p * aperyScale p = (Real.log (1 / p)) ^ 2 := by
  rw [aperyScale_def, ← mul_assoc, mul_one_div_cancel hp, one_mul]

/-- Finite set of primes `q` satisfying `aperyScale p + 1 ≤ q ≤ 6 * aperyScale p`. -/
@[expose] noncomputable def primeWindow (p : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈aperyScale p + 1⌉₊ ⌊6 * aperyScale p⌋₊).filter Nat.Prime

/-- Definitional unfolding of `primeWindow`. -/
theorem primeWindow_def (p : ℝ) :
    primeWindow p = (Finset.Icc ⌈aperyScale p + 1⌉₊ ⌊6 * aperyScale p⌋₊).filter Nat.Prime := by rfl

/-- Exact real-interval characterization of `primeWindow p`, valid for all `p : ℝ` and `q : ℕ`. -/
@[simp, grind =] theorem mem_primeWindow_iff {p : ℝ} {q : ℕ} :
    q ∈ primeWindow p ↔ q.Prime ∧ aperyScale p + 1 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 6 * aperyScale p := by
  rw [primeWindow_def, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le]
  refine ⟨fun ⟨⟨hlow, hhigh⟩, hprime⟩ ↦ ?_, fun ⟨hprime, hlow, hhigh⟩ ↦
    ⟨⟨hlow, (Nat.le_floor_iff ((Nat.cast_nonneg q).trans hhigh)).mpr hhigh⟩, hprime⟩⟩
  have hq2 : 2 ≤ q := hprime.two_le
  exact ⟨hprime, hlow, (Nat.le_floor_iff (Nat.pos_of_floor_pos (by omega)).le).mp hhigh⟩

/-- Event `D₁`: at least one prime in `primeWindow p` belongs to `A`. -/
@[expose] def eventD1 (p : ℝ) : Set (Set ℕ) := {A : Set ℕ | ∃ q ∈ primeWindow p, q ∈ A}

/-- Definitional unfolding of `eventD1`. -/
theorem eventD1_def (p : ℝ) : eventD1 p = {A : Set ℕ | ∃ q ∈ primeWindow p, q ∈ A} := by rfl

/-- Membership characterization for `eventD1 p`. -/
@[simp, grind =] theorem mem_eventD1_iff {p : ℝ} {A : Set ℕ} :
    A ∈ eventD1 p ↔ ∃ q ∈ primeWindow p, q ∈ A := by rfl

/-- `eventD1 p` is measurable in `Set ℕ`. -/
theorem measurableSet_eventD1 (p : ℝ) : MeasurableSet (eventD1 p) :=
  measurableSet_setOfPred.mpr
    (Measurable.exists fun q ↦ measurable_const.and (measurable_set_mem q))

/-- Probability of `(eventD1 p)ᶜ` under `unconstrainedErGeneratorMeasure p` for `p ∈ [0, 1]`. -/
theorem unconstrainedErGeneratorMeasure_real_compl_eventD1 {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (unconstrainedErGeneratorMeasure p).real (eventD1 p)ᶜ = (1 - p) ^ (primeWindow p).card := by
  have hcompl : (eventD1 p)ᶜ =
      {A : Set ℕ | (∀ i ∈ (∅ : Finset ℕ), i ∈ A) ∧ (∀ q ∈ primeWindow p, q ∉ A)} := by
    ext A; simp [eventD1]
  rw [hcompl, unconstrainedErGeneratorMeasure_real_cylinder (by simp)
    (fun q hq ↦ (mem_primeWindow_iff.mp hq).1.one_lt.le) (by simp) hp]; simp

/-- Largest prime in `primeWindow p` belonging to `A` (`0` when `A ∉ eventD1 p`). -/
@[expose] noncomputable def largestSelectedPrime (p : ℝ) (A : Set ℕ) : ℕ :=
  sSup {q : ℕ | q ∈ primeWindow p ∧ q ∈ A}

/-- Definitional unfolding of `largestSelectedPrime`. -/
theorem largestSelectedPrime_def (p : ℝ) (A : Set ℕ) :
    largestSelectedPrime p A = sSup {q : ℕ | q ∈ primeWindow p ∧ q ∈ A} := by rfl

/-- Off `eventD1 p`, `largestSelectedPrime p A = 0`. -/
theorem largestSelectedPrime_of_notMem_eventD1 {p : ℝ} {A : Set ℕ} (hA : A ∉ eventD1 p) :
    largestSelectedPrime p A = 0 := by
  have hemp : {q : ℕ | q ∈ primeWindow p ∧ q ∈ A} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun q ⟨hq, hqA⟩ ↦ hA ⟨q, hq, hqA⟩
  rw [largestSelectedPrime_def, hemp, csSup_empty]; rfl

private lemma bddAbove_selectedPrimes (p : ℝ) (A : Set ℕ) :
    BddAbove {q : ℕ | q ∈ primeWindow p ∧ q ∈ A} := by
  refine ((primeWindow p).finite_toSet.subset ?_).bddAbove
  rintro q ⟨hq, -⟩; exact hq

/-- On `eventD1 p`, `largestSelectedPrime p A ∈ primeWindow p`. -/
theorem largestSelectedPrime_mem_primeWindow {p : ℝ} {A : Set ℕ} (hA : A ∈ eventD1 p) :
    largestSelectedPrime p A ∈ primeWindow p := by
  obtain ⟨q, hq, hqA⟩ := hA
  exact (Nat.sSup_mem (s := {r : ℕ | r ∈ primeWindow p ∧ r ∈ A}) ⟨q, hq, hqA⟩
    (bddAbove_selectedPrimes p A)).1

/-- On `eventD1 p`, `largestSelectedPrime p A` is prime. -/
theorem largestSelectedPrime_prime {p : ℝ} {A : Set ℕ} (hA : A ∈ eventD1 p) :
    (largestSelectedPrime p A).Prime :=
  (mem_primeWindow_iff.mp (largestSelectedPrime_mem_primeWindow hA)).1

/-- On `eventD1 p`, `largestSelectedPrime p A ∈ A`. -/
theorem largestSelectedPrime_mem {p : ℝ} {A : Set ℕ} (hA : A ∈ eventD1 p) :
    largestSelectedPrime p A ∈ A := by
  obtain ⟨q, hq, hqA⟩ := hA
  exact (Nat.sSup_mem (s := {r : ℕ | r ∈ primeWindow p ∧ r ∈ A}) ⟨q, hq, hqA⟩
    (bddAbove_selectedPrimes p A)).2

/-- Every prime `q ∈ primeWindow p` with `q ∈ A` satisfies `q ≤ largestSelectedPrime p A`. -/
theorem le_largestSelectedPrime {p : ℝ} {A : Set ℕ} {q : ℕ}
    (hq : q ∈ primeWindow p) (hqA : q ∈ A) : q ≤ largestSelectedPrime p A :=
  le_csSup (bddAbove_selectedPrimes p A) ⟨hq, hqA⟩

/-- Characterization of `largestSelectedPrime p A = q` for `q ∈ primeWindow p`. -/
theorem largestSelectedPrime_eq_iff {p : ℝ} {A : Set ℕ} {q : ℕ} (hq : q ∈ primeWindow p) :
    largestSelectedPrime p A = q ↔ q ∈ A ∧ ∀ r ∈ primeWindow p, q < r → r ∉ A := by
  constructor
  · rintro rfl
    have hA : A ∈ eventD1 p := by_contra fun hnot ↦
      Nat.not_prime_zero (mem_primeWindow_iff.mp
        (largestSelectedPrime_of_notMem_eventD1 hnot ▸ hq)).1
    exact ⟨largestSelectedPrime_mem hA,
      fun r hr hlt hrA ↦ Nat.not_le_of_gt hlt (le_largestSelectedPrime hr hrA)⟩
  · rintro ⟨hqA, hmax⟩
    refine le_antisymm (csSup_le ⟨q, hq, hqA⟩ fun r ⟨hr, hrA⟩ ↦ ?_)
      (le_largestSelectedPrime hq hqA)
    by_contra! hgt; exact hmax r hr hgt hrA

/-- `largestSelectedPrime p : Set ℕ → ℕ` is measurable. -/
@[fun_prop] theorem measurable_largestSelectedPrime (p : ℝ) :
    Measurable (largestSelectedPrime p) := by
  refine measurable_to_countable' fun k ↦ ?_
  rcases k with _ | m
  · have hEq : largestSelectedPrime p ⁻¹' {0} = (eventD1 p)ᶜ := by
      ext A; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
      exact ⟨fun h0 hA ↦ (largestSelectedPrime_prime hA).ne_zero h0,
        largestSelectedPrime_of_notMem_eventD1⟩
    rw [hEq]; exact (measurableSet_eventD1 p).compl
  · have hEq : largestSelectedPrime p ⁻¹' {m + 1} =
        {A : Set ℕ | m + 1 ∈ primeWindow p ∧ m + 1 ∈ A ∧
          ∀ r : ℕ, r ∈ primeWindow p → m + 1 < r → r ∉ A} := by
      ext A; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      by_cases hm : m + 1 ∈ primeWindow p
      · simp [hm, largestSelectedPrime_eq_iff hm]
      · simp only [hm, false_and, iff_false]; intro hEqA
        by_cases hA : A ∈ eventD1 p
        · exact hm (hEqA ▸ largestSelectedPrime_mem_primeWindow hA)
        · rw [largestSelectedPrime_of_notMem_eventD1 hA] at hEqA; omega
    rw [hEq]
    exact measurableSet_setOfPred.mpr (measurable_const.and ((measurable_set_mem (m + 1)).and
      (Measurable.forall fun r ↦ measurable_const.imp
        (measurable_const.imp (measurable_set_notMem r)))))

/-- Finite set `A ∩ {1, …, q - 1}` of selected generators strictly below `q`. -/
noncomputable def selectedBelowFinset (q : ℕ) (A : Set ℕ) : Finset ℕ :=
  ((Set.finite_Icc 1 (q - 1)).inter_of_right A).toFinset

/-- Membership characterization for `selectedBelowFinset q A`. -/
@[simp, grind =] theorem mem_selectedBelowFinset_iff {q x : ℕ} {A : Set ℕ} :
    x ∈ selectedBelowFinset q A ↔ x ∈ A ∧ 1 ≤ x ∧ x ≤ q - 1 := by simp [selectedBelowFinset]

/-- Coercion of `selectedBelowFinset q A` to `Set ℕ`. -/
@[simp] theorem coe_selectedBelowFinset (q : ℕ) (A : Set ℕ) :
    (selectedBelowFinset q A : Set ℕ) = A ∩ Set.Icc 1 (q - 1) := by simp [selectedBelowFinset]

/-- Count `G = |A ∩ {1, …, q - 1}|` of selected generators strictly below `q`. -/
@[expose] noncomputable def selectedBelowCount (q : ℕ) (A : Set ℕ) : ℕ :=
  (A ∩ Set.Icc 1 (q - 1)).ncard

/-- Definitional unfolding of `selectedBelowCount`. -/
theorem selectedBelowCount_def (q : ℕ) (A : Set ℕ) :
    selectedBelowCount q A = (A ∩ Set.Icc 1 (q - 1)).ncard := by rfl

/-- `(selectedBelowFinset q A).card = selectedBelowCount q A`. -/
@[simp, grind =] theorem card_selectedBelowFinset (q : ℕ) (A : Set ℕ) :
    (selectedBelowFinset q A).card = selectedBelowCount q A := by
  rw [← Set.ncard_coe_finset, coe_selectedBelowFinset, selectedBelowCount_def]

/-- Equivalence of `selectedBelowCount q A` with `((Finset.Icc 1 (q - 1)).filter (· ∈ A)).card`. -/
theorem selectedBelowCount_eq_card_filter (q : ℕ) (A : Set ℕ) [DecidablePred (· ∈ A)] :
    selectedBelowCount q A = ((Finset.Icc 1 (q - 1)).filter (· ∈ A)).card := by
  rw [← card_selectedBelowFinset]; congr 1; ext x; simp [and_comm]

/-- `A ↦ selectedBelowFinset (largestSelectedPrime p A) A` is measurable. -/
@[fun_prop] theorem measurable_selectedBelowLargestPrimeFinset (p : ℝ) :
    Measurable (fun A : Set ℕ ↦ selectedBelowFinset (largestSelectedPrime p A) A) := by
  rw [measurable_finset_iff]; intro x; simp_rw [mem_selectedBelowFinset_iff]
  refine (measurable_set_mem x).and (measurable_const.and ?_)
  exact (Measurable.of_discrete (f := fun q : ℕ ↦ x ≤ q - 1)).comp
    (measurable_largestSelectedPrime p)

/-- The random variable `G(A) = selectedBelowCount (largestSelectedPrime p A) A` is measurable. -/
@[fun_prop] theorem measurable_selectedBelowLargestPrime (p : ℝ) :
    Measurable (fun A : Set ℕ ↦ selectedBelowCount (largestSelectedPrime p A) A) := by
  have hEq : (fun A : Set ℕ ↦ selectedBelowCount (largestSelectedPrime p A) A) =
      fun A : Set ℕ ↦ (selectedBelowFinset (largestSelectedPrime p A) A).card := by ext A; simp
  rw [hEq]
  exact (Measurable.of_discrete (f := Finset.card)).comp
    (measurable_selectedBelowLargestPrimeFinset p)

/-- Event `D₂`: `D₁` holds and `12 * log₂ q ≤ selectedBelowCount q A` for
`q = largestSelectedPrime p A`. -/
@[expose] noncomputable def eventD2 (p : ℝ) : Set (Set ℕ) :=
  {A ∈ eventD1 p |
    (12 : ℝ) * Real.logb 2 (largestSelectedPrime p A) ≤
      selectedBelowCount (largestSelectedPrime p A) A}

/-- Membership characterization for `eventD2 p`. -/
@[simp, grind =] theorem mem_eventD2_iff {p : ℝ} {A : Set ℕ} :
    A ∈ eventD2 p ↔ A ∈ eventD1 p ∧
      (12 : ℝ) * Real.logb 2 (largestSelectedPrime p A) ≤
        selectedBelowCount (largestSelectedPrime p A) A := by rfl

/-- `eventD2 p` is measurable in `Set ℕ`. -/
theorem measurableSet_eventD2 (p : ℝ) : MeasurableSet (eventD2 p) :=
  (measurableSet_eventD1 p).inter <| measurableSet_setOfPred.mpr <|
    (Measurable.of_discrete (f := fun qg : ℕ × ℕ ↦ (12 : ℝ) * Real.logb 2 qg.1 ≤ qg.2)).comp
      ((measurable_largestSelectedPrime p).prodMk (measurable_selectedBelowLargestPrime p))

/-- Ceiling-rounded variant of `eventD2`: `D₁` holds and
`2 * ⌈6 * Real.logb 2 q⌉₊ ≤ selectedBelowCount q A`. -/
@[expose] noncomputable def eventD2Ceil (p : ℝ) : Set (Set ℕ) :=
  {A ∈ eventD1 p |
    2 * ⌈(6 : ℝ) * Real.logb 2 (largestSelectedPrime p A)⌉₊ ≤
      selectedBelowCount (largestSelectedPrime p A) A}

/-- Membership characterization for `eventD2Ceil p`. -/
@[simp, grind =] theorem mem_eventD2Ceil_iff {p : ℝ} {A : Set ℕ} :
    A ∈ eventD2Ceil p ↔ A ∈ eventD1 p ∧
      2 * ⌈(6 : ℝ) * Real.logb 2 (largestSelectedPrime p A)⌉₊ ≤
        selectedBelowCount (largestSelectedPrime p A) A := by rfl

/-- `eventD2Ceil p ⊆ eventD2 p`. -/
theorem eventD2Ceil_subset_eventD2 (p : ℝ) : eventD2Ceil p ⊆ eventD2 p := by
  rintro A ⟨hA1, hceil⟩
  have hle := Nat.le_ceil ((6 : ℝ) * Real.logb 2 (largestSelectedPrime p A))
  have hcast : (2 * ⌈(6 : ℝ) * Real.logb 2 (largestSelectedPrime p A)⌉₊ : ℝ) ≤
      (selectedBelowCount (largestSelectedPrime p A) A : ℝ) := by exact_mod_cast hceil
  exact ⟨hA1, by linarith⟩

/-- `eventD2Ceil p` is measurable in `Set ℕ`. -/
theorem measurableSet_eventD2Ceil (p : ℝ) : MeasurableSet (eventD2Ceil p) :=
  (measurableSet_eventD1 p).inter <| measurableSet_setOfPred.mpr <|
    (Measurable.of_discrete (f := fun qg : ℕ × ℕ ↦ 2 * ⌈(6 : ℝ) * Real.logb 2 qg.1⌉₊ ≤ qg.2)).comp
      ((measurable_largestSelectedPrime p).prodMk (measurable_selectedBelowLargestPrime p))

/-- Whenever `A ∈ eventD2 p`, `AddSubmonoid.closure A` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_of_mem_eventD2 {p : ℝ} {A : Set ℕ} (hA : A ∈ eventD2 p) :
    (AddSubmonoid.closure A).IsNumericalSemigroup := by
  obtain ⟨hA1, hG⟩ := hA
  let q := largestSelectedPrime p A
  have hq_prime : q.Prime := largestSelectedPrime_prime hA1
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.two_le
  have hlog : 1 ≤ Real.logb 2 (q : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hq_ge2
  have hG_pos : 0 < (selectedBelowFinset q A).card := by
    rw [card_selectedBelowFinset]
    exact_mod_cast (by linarith : (0 : ℝ) < (selectedBelowCount q A : ℝ))
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hG_pos
  have hb_sel := mem_selectedBelowFinset_iff.mp hb
  exact isNumericalSemigroup_closure_of_prime_mem_Icc hq_prime (largestSelectedPrime_mem hA1)
    hb_sel.1 hb_sel.2.1 hb_sel.2.2

/-- Conditional probability among `s`-element subsets `B ⊆ A ∩ {1, …, q - 1}` that the subsemigroup
`S' = ⟨B ∪ {q}⟩` satisfies `max Ap(S', q) ≤ 6 q log₂ q`. -/
@[expose] noncomputable def aperySubsemigroupBoundProb (q s : ℕ) (A : Set ℕ) : ℝ :=
  (ProbabilityTheory.uniformOn
      (Finset.powersetCard s (selectedBelowFinset q A) : Set (Finset ℕ))).real
    {B : Finset ℕ | sSup ((AddSubmonoid.closure (insert q (B : Set ℕ))).aperySet q) ≤
      ⌊(6 : ℝ) * (q : ℝ) * Real.logb 2 q⌋₊}

/-- Definitional unfolding of `aperySubsemigroupBoundProb`. -/
theorem aperySubsemigroupBoundProb_def (q s : ℕ) (A : Set ℕ) :
    aperySubsemigroupBoundProb q s A =
      (ProbabilityTheory.uniformOn
          (Finset.powersetCard s (selectedBelowFinset q A) : Set (Finset ℕ))).real
        {B : Finset ℕ | sSup ((AddSubmonoid.closure (insert q (B : Set ℕ))).aperySet q) ≤
          ⌊(6 : ℝ) * (q : ℝ) * Real.logb 2 q⌋₊} := by rfl

private noncomputable def subgeneratorKernelAux (s : ℕ → ℕ) (qf : ℕ × Finset ℕ) :
    Measure (Finset ℕ) :=
  if s qf.1 ≤ qf.2.card then
    ProbabilityTheory.uniformOn (Finset.powersetCard (s qf.1) qf.2 : Set (Finset ℕ))
  else Measure.dirac ∅

/-- Markov kernel sampling a uniformly random subset `B` of size `s q` from
`selectedBelowFinset q A` (with `q = largestSelectedPrime p A`) whenever enough generators exist. -/
noncomputable def subgeneratorKernel (p : ℝ) (s : ℕ → ℕ) : Kernel (Set ℕ) (Finset ℕ) where
  toFun A := subgeneratorKernelAux s
    (largestSelectedPrime p A, selectedBelowFinset (largestSelectedPrime p A) A)
  measurable' := by
    exact (show Measurable (subgeneratorKernelAux s) from
        fun _ _ ↦ (Set.to_countable _).measurableSet).comp
      ((measurable_largestSelectedPrime p).prodMk (measurable_selectedBelowLargestPrimeFinset p))

/-- Pointwise evaluation of `subgeneratorKernel p s` when `s q ≤ selectedBelowCount q A`. -/
theorem subgeneratorKernel_apply_of_le (p : ℝ) (s : ℕ → ℕ) {A : Set ℕ}
    (hs : s (largestSelectedPrime p A) ≤ selectedBelowCount (largestSelectedPrime p A) A) :
    subgeneratorKernel p s A =
      ProbabilityTheory.uniformOn
        (Finset.powersetCard (s (largestSelectedPrime p A))
          (selectedBelowFinset (largestSelectedPrime p A) A) : Set (Finset ℕ)) := by
  have hs' : s (largestSelectedPrime p A) ≤
      (selectedBelowFinset (largestSelectedPrime p A) A).card :=
    (card_selectedBelowFinset _ _).symm ▸ hs
  change subgeneratorKernelAux s _ = _; dsimp [subgeneratorKernelAux]
  rw [ite_eq_left_iff]; exact fun hnot ↦ absurd hs' hnot

/-- `subgeneratorKernel p s` is a Markov kernel. -/
instance instIsMarkovKernelSubgeneratorKernel (p : ℝ) (s : ℕ → ℕ) :
    IsMarkovKernel (subgeneratorKernel p s) where
  isProbabilityMeasure A := by
    change IsProbabilityMeasure (subgeneratorKernelAux s _); dsimp [subgeneratorKernelAux]
    split_ifs with h
    · exact ProbabilityTheory.isProbabilityMeasure_uniformOn
        (Finset.powersetCard _ _).finite_toSet
        (Finset.coe_nonempty.mpr (Finset.powersetCard_nonempty.mpr h))
    · infer_instance

/-- Coupled probability measure on `Set ℕ × Finset ℕ` pairing `A` with a uniformly chosen
`s(q)`-element subset `B ⊆ A ∩ {1, …, q - 1}`. -/
@[expose] noncomputable def augmentedErMeasure (p : ℝ) (s : ℕ → ℕ) :
    Measure (Set ℕ × Finset ℕ) :=
  (unconstrainedErGeneratorMeasure p).compProd (subgeneratorKernel p s)

/-- Definitional unfolding of `augmentedErMeasure`. -/
theorem augmentedErMeasure_def (p : ℝ) (s : ℕ → ℕ) :
    augmentedErMeasure p s =
      (unconstrainedErGeneratorMeasure p).compProd (subgeneratorKernel p s) := by rfl

/-- `augmentedErMeasure p s` is a probability measure. -/
instance instIsProbabilityMeasureAugmentedErMeasure (p : ℝ) (s : ℕ → ℕ) :
    IsProbabilityMeasure (augmentedErMeasure p s) := by rw [augmentedErMeasure_def]; infer_instance

/-- Event `D₃` on the coupled space `Set ℕ × Finset ℕ`: `eventD2Ceil p` holds, `B` is a
`(2 * ⌈6 * log₂ q⌉₊)`-subset of `A ∩ {1, …, q - 1}`, and `max Ap(⟨B ∪ {q}⟩, q) ≤ 6 q log₂ q`. -/
@[expose] noncomputable def eventD3 (p : ℝ) : Set (Set ℕ × Finset ℕ) :=
  {ω : Set ℕ × Finset ℕ | ω.1 ∈ eventD2Ceil p ∧
    ω.2 ∈ Finset.powersetCard (2 * ⌈(6 : ℝ) * Real.logb 2 (largestSelectedPrime p ω.1)⌉₊)
      (selectedBelowFinset (largestSelectedPrime p ω.1) ω.1) ∧
    ((sSup ((AddSubmonoid.closure
        (insert (largestSelectedPrime p ω.1) (ω.2 : Set ℕ))).aperySet
        (largestSelectedPrime p ω.1)) : ℕ) : ℝ) ≤
      (6 : ℝ) * (largestSelectedPrime p ω.1 : ℝ) * Real.logb 2 (largestSelectedPrime p ω.1)}

/-- Membership characterization for `eventD3 p`. -/
@[simp] theorem mem_eventD3_iff {p : ℝ} {ω : Set ℕ × Finset ℕ} :
    ω ∈ eventD3 p ↔ ω.1 ∈ eventD2Ceil p ∧
      ω.2 ∈ Finset.powersetCard (2 * ⌈(6 : ℝ) * Real.logb 2 (largestSelectedPrime p ω.1)⌉₊)
        (selectedBelowFinset (largestSelectedPrime p ω.1) ω.1) ∧
      ((sSup ((AddSubmonoid.closure
          (insert (largestSelectedPrime p ω.1) (ω.2 : Set ℕ))).aperySet
          (largestSelectedPrime p ω.1)) : ℕ) : ℝ) ≤
        (6 : ℝ) * (largestSelectedPrime p ω.1 : ℝ) *
          Real.logb 2 (largestSelectedPrime p ω.1) := by rfl

/-- Measurability of `eventD3 p` on `Set ℕ × Finset ℕ`. -/
theorem measurableSet_eventD3 (p : ℝ) : MeasurableSet (eventD3 p) := by
  let φ : Set ℕ × Finset ℕ → ℕ × Finset ℕ × Finset ℕ := fun ω ↦
    (largestSelectedPrime p ω.1, selectedBelowFinset (largestSelectedPrime p ω.1) ω.1, ω.2)
  have hφ : Measurable φ :=
    ((measurable_largestSelectedPrime p).comp measurable_fst).prodMk
      (((measurable_selectedBelowLargestPrimeFinset p).comp measurable_fst).prodMk measurable_snd)
  let P : ℕ × Finset ℕ × Finset ℕ → Prop := fun t ↦
    t.2.2 ∈ Finset.powersetCard (2 * ⌈(6 : ℝ) * Real.logb 2 t.1⌉₊) t.2.1 ∧
      ((sSup ((AddSubmonoid.closure (insert t.1 (t.2.2 : Set ℕ))).aperySet t.1) : ℕ) : ℝ) ≤
        (6 : ℝ) * (t.1 : ℝ) * Real.logb 2 t.1
  have hEq : eventD3 p = (Prod.fst ⁻¹' eventD2Ceil p) ∩ (φ ⁻¹' {t | P t}) := by
    ext ⟨A, B⟩; simp [eventD3, φ, P, and_assoc]
  rw [hEq]
  exact ((measurableSet_eventD2Ceil p).preimage measurable_fst).inter
    ((Set.to_countable _).measurableSet.preimage hφ)

/-- On `eventD2Ceil p`, the fiber measure of `eventD3 p` under `subgeneratorKernel` equals
`aperySubsemigroupBoundProb`. -/
theorem subgeneratorKernel_real_eventD3 {p : ℝ} {A : Set ℕ} (hA : A ∈ eventD2Ceil p) :
    (subgeneratorKernel p (fun q ↦ 2 * ⌈(6 : ℝ) * Real.logb 2 q⌉₊) A).real
        (Prod.mk A ⁻¹' eventD3 p) =
      aperySubsemigroupBoundProb (largestSelectedPrime p A)
        (2 * ⌈(6 : ℝ) * Real.logb 2 (largestSelectedPrime p A)⌉₊) A := by
  let q := largestSelectedPrime p A
  let s₀ := 2 * ⌈(6 : ℝ) * Real.logb 2 q⌉₊
  rw [subgeneratorKernel_apply_of_le p _ hA.2, aperySubsemigroupBoundProb_def]
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (largestSelectedPrime_prime hA.1).two_le
  have hlog_nn : 0 ≤ Real.logb 2 (q : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hbnd_nn : 0 ≤ (6 : ℝ) * (q : ℝ) * Real.logb 2 q := by positivity
  have hinter :
      (Finset.powersetCard s₀ (selectedBelowFinset q A) : Set (Finset ℕ)) ∩
          (Prod.mk A ⁻¹' eventD3 p) =
        (Finset.powersetCard s₀ (selectedBelowFinset q A) : Set (Finset ℕ)) ∩
          {B : Finset ℕ | sSup ((AddSubmonoid.closure (insert q (B : Set ℕ))).aperySet q) ≤
            ⌊(6 : ℝ) * (q : ℝ) * Real.logb 2 q⌋₊} := by
    ext B; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_preimage, mem_eventD3_iff, hA,
      true_and, Set.mem_ofPred_eq, q, s₀, ← Nat.le_floor_iff hbnd_nn]; tauto
  rw [measureReal_def, ← ProbabilityTheory.uniformOn_inter_self
      (Finset.powersetCard s₀ (selectedBelowFinset q A)).finite_toSet, hinter,
    ProbabilityTheory.uniformOn_inter_self
      (Finset.powersetCard s₀ (selectedBelowFinset q A)).finite_toSet, ← measureReal_def]

/-- Deterministic event on `Set ℕ` that `D₁` holds and `max Ap(⟨A⟩, q) ≤ 6 q log₂ q` for
`q = largestSelectedPrime p A`. -/
@[expose] noncomputable def eventAperyBounded (p : ℝ) : Set (Set ℕ) :=
  {A ∈ eventD1 p |
    ((sSup ((AddSubmonoid.closure A).aperySet (largestSelectedPrime p A)) : ℕ) : ℝ) ≤
      (6 : ℝ) * (largestSelectedPrime p A : ℝ) * Real.logb 2 (largestSelectedPrime p A)}

/-- Membership characterization for `eventAperyBounded p`. -/
@[simp, grind =] theorem mem_eventAperyBounded_iff {p : ℝ} {A : Set ℕ} :
    A ∈ eventAperyBounded p ↔ A ∈ eventD1 p ∧
      ((sSup ((AddSubmonoid.closure A).aperySet (largestSelectedPrime p A)) : ℕ) : ℝ) ≤
        (6 : ℝ) * (largestSelectedPrime p A : ℝ) *
          Real.logb 2 (largestSelectedPrime p A) := by rfl

private lemma measurable_sSup_aperySet (q : ℕ) :
    Measurable (fun S : AddSubmonoid ℕ ↦ sSup (S.aperySet q)) := by
  refine measurable_to_countable' fun k ↦ ?_
  rcases eq_or_ne q 0 with rfl | hq0
  · have hEq0 : (fun S : AddSubmonoid ℕ ↦ sSup (S.aperySet 0)) ⁻¹' {k} =
        if 0 = k then Set.univ else ∅ := by ext S; simp [AddSubmonoid.aperySet_zero]
    rw [hEq0]; split_ifs <;> simp
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
    have hmem_ap (m : ℕ) : Measurable (fun S : AddSubmonoid ℕ ↦ m ∈ S.aperySet q) := by
      simp_rw [AddSubmonoid.mem_aperySet_iff_sub]
      exact (measurable_mem_addSubmonoid m).and
        (measurable_const.imp (measurable_mem_addSubmonoid (m - q)).not)
    have hbdd_meas : Measurable (fun S : AddSubmonoid ℕ ↦ BddAbove (S.aperySet q)) := by
      simp_rw [BddAbove, Set.Nonempty, upperBounds, Set.mem_ofPred_eq]
      exact Measurable.exists fun N ↦ Measurable.forall fun m ↦ (hmem_ap m).imp measurable_const
    have hEq : (fun S : AddSubmonoid ℕ ↦ sSup (S.aperySet q)) ⁻¹' {k} =
        {S : AddSubmonoid ℕ |
          (BddAbove (S.aperySet q) ∧ k ∈ S.aperySet q ∧
            ∀ m : ℕ, m ∈ S.aperySet q → m ≤ k) ∨
          (¬ BddAbove (S.aperySet q) ∧ k = 0)} := by
      ext S; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      by_cases hbdd : BddAbove (S.aperySet q)
      · simp only [hbdd, true_and, not_true_eq_false, false_and, or_false]
        exact ⟨fun h ↦ h ▸ ⟨Nat.sSup_mem ⟨0, AddSubmonoid.zero_mem_aperySet S hq_pos⟩ hbdd,
            fun _ hm ↦ le_csSup hbdd hm⟩,
          fun ⟨hk, hle⟩ ↦ le_antisymm (csSup_le ⟨k, hk⟩ hle) (le_csSup hbdd hk)⟩
      · have h0 : sSup (S.aperySet q) = 0 := by rw [csSup_of_not_bddAbove hbdd, csSup_empty]; rfl
        rw [h0]; simp [hbdd, eq_comm]
    rw [hEq]
    exact measurableSet_setOfPred.mpr
      ((hbdd_meas.and ((hmem_ap k).and
          (Measurable.forall fun m ↦ (hmem_ap m).imp measurable_const))).or
        (hbdd_meas.not.and measurable_const))

/-- Measurability of `eventAperyBounded p` on `Set ℕ`. -/
theorem measurableSet_eventAperyBounded (p : ℝ) : MeasurableSet (eventAperyBounded p) := by
  have hEq : eventAperyBounded p = eventD1 p ∩
      {A : Set ℕ | ∃ q : ℕ, largestSelectedPrime p A = q ∧
        ((sSup ((AddSubmonoid.closure A).aperySet q) : ℕ) : ℝ) ≤
          (6 : ℝ) * (q : ℝ) * Real.logb 2 q} := by ext A; simp
  rw [hEq]; refine (measurableSet_eventD1 p).inter (measurableSet_setOfPred.mpr ?_)
  exact Measurable.exists fun q ↦ ((measurable_largestSelectedPrime p).eq_const q).and <|
    (Measurable.of_discrete (f := fun s : ℕ ↦
      (s : ℝ) ≤ (6 : ℝ) * (q : ℝ) * Real.logb 2 q)).comp
      ((measurable_sSup_aperySet q).comp measurable_addSubmonoid_closure)

/-- Whenever `(A, B) ∈ eventD3 p`, `(AddSubmonoid.closure A).IsNumericalSemigroup` and
`A ∈ eventAperyBounded p`. -/
theorem fst_mem_eventAperyBounded_of_mem_eventD3 {p : ℝ} {ω : Set ℕ × Finset ℕ}
    (hω : ω ∈ eventD3 p) :
    (AddSubmonoid.closure ω.1).IsNumericalSemigroup ∧ ω.1 ∈ eventAperyBounded p := by
  rcases ω with ⟨A, B⟩; obtain ⟨⟨hA1, _⟩, hB_pow, hB_apery⟩ := hω; dsimp only at *
  let q := largestSelectedPrime p A
  have hq_prime : q.Prime := largestSelectedPrime_prime hA1
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_prime.two_le
  have hlog : 1 ≤ Real.logb 2 (q : ℝ) :=
    (Real.logb_self_eq_one (b := 2) (by norm_num)).symm.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hq_ge2)
  have hceil_pos : 1 ≤ ⌈(6 : ℝ) * Real.logb 2 q⌉₊ := Nat.ceil_pos.mpr (by linarith)
  rw [Finset.mem_powersetCard] at hB_pow
  have hcard_eq : B.card = 2 * ⌈(6 : ℝ) * Real.logb 2 q⌉₊ := hB_pow.2
  obtain ⟨b, hbB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hb_sel := mem_selectedBelowFinset_iff.mp (hB_pow.1 hbB)
  let S' := AddSubmonoid.closure (insert q (B : Set ℕ))
  have hS' : S'.IsNumericalSemigroup := isNumericalSemigroup_closure_of_prime_mem_Icc hq_prime
    (Set.mem_insert q _) (Set.mem_insert_of_mem q hbB) hb_sel.2.1 hb_sel.2.2
  have hle_S : S' ≤ AddSubmonoid.closure A := AddSubmonoid.closure_le.mpr fun x hx ↦ by
    rcases hx with rfl | hxB
    · exact AddSubmonoid.subset_closure (largestSelectedPrime_mem hA1)
    · exact AddSubmonoid.subset_closure (mem_selectedBelowFinset_iff.mp (hB_pow.1 hxB)).1
  have hanti := sSup_aperySet_anti hle_S hS'
    (AddSubmonoid.subset_closure (Set.mem_insert q _)) hq_prime.pos
  exact ⟨isNumericalSemigroup_of_le hle_S hS', ⟨hA1, (Nat.cast_le.mpr hanti).trans hB_apery⟩⟩

/-- Deterministic Frobenius upper bound on `eventAperyBounded p`:
`frobeniusNat ⟨A⟩ ≤ 6 q log₂ q ≤ 36 f(p) log₂(6 f(p))`. -/
theorem frobeniusNat_le_of_mem_eventAperyBounded {p : ℝ} {A : Set ℕ}
    (hA : A ∈ eventAperyBounded p) :
    (frobeniusNat (AddSubmonoid.closure A) : ℝ) ≤
        (6 : ℝ) * (largestSelectedPrime p A : ℝ) * Real.logb 2 (largestSelectedPrime p A) ∧
      (6 : ℝ) * (largestSelectedPrime p A : ℝ) * Real.logb 2 (largestSelectedPrime p A) ≤
        (36 : ℝ) * aperyScale p * Real.logb 2 (6 * aperyScale p) := by
  obtain ⟨hA1, hapery⟩ := hA
  let q := largestSelectedPrime p A
  have hq_win := mem_primeWindow_iff.mp (largestSelectedPrime_mem_primeWindow hA1)
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_win.1.two_le
  have hlog_nn : 0 ≤ Real.logb 2 (q : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hF_le : (frobeniusNat (AddSubmonoid.closure A) : ℝ) ≤
      (6 : ℝ) * (q : ℝ) * Real.logb 2 q := by
    by_cases hS : (AddSubmonoid.closure A).IsNumericalSemigroup
    · exact (Nat.cast_le.mpr (frobeniusNat_le_sSup_aperySet hS
        (AddSubmonoid.subset_closure (largestSelectedPrime_mem hA1)) hq_win.1.pos)).trans hapery
    · rw [frobeniusNat_of_not_isNumericalSemigroup hS, Nat.cast_zero]; positivity
  have hlog_mono := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hq_win.2.2
  exact ⟨hF_le, (mul_le_mul (b := (6 : ℝ) * (6 * aperyScale p)) (by linarith [hq_win.2.2])
    hlog_mono hlog_nn (by linarith [hq_win.2.2])).trans_eq (by ring)⟩

private lemma exp_one_le_one_div {p : ℝ} (hp0 : 0 < p) (hp_le : p ≤ Real.exp (-1)) :
    Real.exp 1 ≤ 1 / p := by
  rw [Real.exp_neg] at hp_le
  exact (le_div_iff₀ hp0).mpr ((mul_le_mul_of_nonneg_left hp_le (Real.exp_pos 1).le).trans_eq
    (mul_inv_cancel₀ (Real.exp_pos 1).ne'))

/-- Explicit pointwise bound `36 * aperyScale p * Real.logb 2 (6 * aperyScale p) ≤
(216 / Real.log 2) * ((1 / p) * (Real.log (1 / p)) ^ 3)` for all `p ∈ (0, exp (-1)]`. -/
theorem aperyUpperBound_le_const_mul {p : ℝ} (hp0 : 0 < p) (hp_le : p ≤ Real.exp (-1)) :
    (36 : ℝ) * aperyScale p * Real.logb 2 (6 * aperyScale p) ≤
      (216 / Real.log 2) * ((1 / p) * (Real.log (1 / p)) ^ 3) := by
  let L := Real.log (1 / p)
  have hexp1 := exp_one_le_one_div hp0 hp_le
  have hL_ge1 : 1 ≤ L := by simpa [L] using Real.log_le_log (Real.exp_pos 1) hexp1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    simpa using Real.log_le_log (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
  have hlog6_le : Real.log 6 ≤ 3 * L := by
    have h1 := Real.log_le_log (by norm_num) (by norm_num : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ))
    rw [Real.log_pow] at h1; push_cast at h1; nlinarith
  have hlog_L2 : Real.log (L ^ 2) ≤ 2 * L := by
    rw [Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hL_pos]
  have h6f : 6 * aperyScale p = 6 * (1 / p) * L ^ 2 := by dsimp [aperyScale, L]; ring
  have hlog_6f : Real.log (6 * aperyScale p) ≤ 6 * L := by
    rw [h6f, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]; linarith
  have hlogb_6f : Real.logb 2 (6 * aperyScale p) ≤ (6 / Real.log 2) * L := by
    rw [Real.logb, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hlog_6f (inv_nonneg.mpr hlog2_pos.le)
  have h36f_nn : 0 ≤ (36 : ℝ) * aperyScale p := by have := aperyScale_nonneg hp0.le; positivity
  exact (mul_le_mul_of_nonneg_left hlogb_6f h36f_nn).trans_eq (by dsimp [aperyScale, L]; ring)

/-- Asymptotic bound `36 f(p) log₂(6 f(p)) = O((1 / p) (ln(1 / p)) ^ 3)` as `p → 0⁺`. -/
theorem aperyUpperBound_isBigO :
    (fun p : ℝ ↦ (36 : ℝ) * aperyScale p * Real.logb 2 (6 * aperyScale p))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (1 / p) * (Real.log (1 / p)) ^ 3) := by
  refine IsBigO.of_bound (216 / Real.log 2) ?_
  have hmem : Set.Ioo (0 : ℝ) (Real.exp (-1)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio (Real.exp (-1)), isOpen_Iio, Real.exp_pos (-1),
      fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with p ⟨hp0, hp_lt⟩
  have hexp1 := exp_one_le_one_div hp0 hp_lt.le
  have hL_ge1 : 1 ≤ Real.log (1 / p) := by simpa using Real.log_le_log (Real.exp_pos 1) hexp1
  have h1p_ge1 : 1 ≤ 1 / p := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hexp1
  have h6f_ge1 : 1 ≤ 6 * aperyScale p := by rw [aperyScale_def]; nlinarith
  have hf_nn := aperyScale_nonneg hp0.le
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) h6f_ge1)),
    Real.norm_of_nonneg (by positivity)]
  exact aperyUpperBound_le_const_mul hp0 hp_lt.le

/-! ### 6. Open Asymptotic-Order Conjectures (`BogartMoralesConjecture`) -/

/-- Open conjecture of Bogart and Morales (`arXiv:2411.13767`) on the expected Frobenius number:
`E[F(S(p))] = Θ((1 / p) log(1 / p))` as `p → 0⁺`. -/
@[expose] def BogartMoralesFrobeniusConjecture : Prop :=
  (fun p : ℝ ↦ ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)
    =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (1 / p) * Real.log (1 / p))

/-- Definitional unfolding of `BogartMoralesFrobeniusConjecture`. -/
theorem bogartMoralesFrobeniusConjecture_def :
    BogartMoralesFrobeniusConjecture ↔
      ((fun p : ℝ ↦ ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)
        =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (1 / p) * Real.log (1 / p))) := by rfl

/-- Upper- and lower-bound `IsBigO` characterization of `BogartMoralesFrobeniusConjecture`. -/
theorem bogartMoralesFrobeniusConjecture_iff :
    BogartMoralesFrobeniusConjecture ↔
      ((fun p : ℝ ↦ ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (1 / p) * Real.log (1 / p))) ∧
      ((fun p : ℝ ↦ (1 / p) * Real.log (1 / p)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun p : ℝ ↦ ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)) := by rfl

/-- Open conjecture of Bogart and Morales (`arXiv:2411.13767`) on the expected embedding dimension:
`E[e(S(p))] = Θ(log(1 / p))` as `p → 0⁺`. -/
@[expose] def BogartMoralesEmbeddingConjecture : Prop :=
  (fun p : ℝ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p)
    =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ Real.log (1 / p))

/-- Definitional unfolding of `BogartMoralesEmbeddingConjecture`. -/
theorem bogartMoralesEmbeddingConjecture_def :
    BogartMoralesEmbeddingConjecture ↔
      ((fun p : ℝ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p)
        =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ Real.log (1 / p))) := by rfl

/-- Upper- and lower-bound `IsBigO` characterization of `BogartMoralesEmbeddingConjecture`. -/
theorem bogartMoralesEmbeddingConjecture_iff :
    BogartMoralesEmbeddingConjecture ↔
      ((fun p : ℝ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ Real.log (1 / p))) ∧
      ((fun p : ℝ ↦ Real.log (1 / p)) =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun p : ℝ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p)) := by rfl

/-- Combined open conjecture of Bogart and Morales (`arXiv:2411.13767`) on `E[F(S(p))]` and
`E[e(S(p))]` as `p → 0⁺`. -/
@[expose] def BogartMoralesConjecture : Prop :=
  BogartMoralesFrobeniusConjecture ∧ BogartMoralesEmbeddingConjecture

/-- Definitional unfolding of `BogartMoralesConjecture`. -/
theorem bogartMoralesConjecture_def :
    BogartMoralesConjecture ↔
      BogartMoralesFrobeniusConjecture ∧ BogartMoralesEmbeddingConjecture := by rfl

/-- Explicit asymptotic equivalence unfolding of `BogartMoralesConjecture`. -/
theorem bogartMoralesConjecture_iff :
    BogartMoralesConjecture ↔
      ((fun p : ℝ ↦ ∫ S, (frobeniusNat S : ℝ) ∂unconstrainedErSemigroupMeasure p)
        =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ (1 / p) * Real.log (1 / p))) ∧
      ((fun p : ℝ ↦ ∫ S, (S.embeddingDimension : ℝ) ∂unconstrainedErSemigroupMeasure p)
        =Θ[nhdsWithin 0 (Set.Ioi 0)] (fun p : ℝ ↦ Real.log (1 / p))) := by rfl

end Papers.arxiv_2411_13767

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouni Järvinen, Sándor Radeleczki, "The
   structure of rough sets defined by reflexive relations", arXiv:2412.10863,
   https://arxiv.org/abs/2412.10863, DOI: https://doi.org/10.1016/j.ijar.2025.109471. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.CompletePrime
public import Papers.arxiv_2412_10863.RoughCompletion

import Mathlib.Tactic.TFAE

/-!
# Complete Distributivity, Complete Join-Primality, and Relational Cores

This module formalizes the complete-distributivity, complete join-primality, and relational core
results from Section 4 of Jouni Järvinen and Sándor Radeleczki, *The structure of rough sets
defined by reflexive relations* (`arXiv:2412.10863`). It establishes the complete distributivity
equivalences between `RoughDM R` and the four approximation lattices, characterizes completely
join-prime elements in `\wp(U)^\Up` and `\wp(U)^\UP` via relational neighborhoods and their cores
`nbhdCore`, proves Raney's spatial complete-distributivity equivalence for `\wp(U)^\Up` and
`\wp(U)^\UP`, verifies the separating examples on `Fin 4`, and constructs the dual order isomorphism
between the completely join-prime elements of `\wp(U)^\Up` and `\wp(U)^\UP`.

## Main declarations

- `RoughSet.roughDM_completelyDistrib_tfae` and pairwise equivalences
  `RoughSet.roughDM_completelyDistrib_iff_upperApproxSet`,
  `RoughSet.roughDM_completelyDistrib_iff_lowerApproxSet`,
  `RoughSet.roughDM_completelyDistrib_iff_upperApproxSet_flip`,
  `RoughSet.roughDM_completelyDistrib_iff_lowerApproxSet_flip`: complete distributivity of
  `RoughDM R` is equivalent to that of any of `UpperApproxSet R`, `LowerApproxSet R`,
  `UpperApproxSet (flip R)`, or `LowerApproxSet (flip R)`.
- `RoughSet.n5TolRel`: tolerance relation on `Fin 4` whose upper approximation lattice is
  non-distributive (`RoughSet.n5TolRel_not_distrib`) and admits completely join-irreducible
  elements that are not completely join-prime.
- `RoughSet.exists_relNbh_of_completeSupPrime_upperApproxSet_flip`,
  `RoughSet.completeSupPrime_upperApproxSet_flip_iff`, and
  `RoughSet.completeSupPrime_upperApproxSet_iff`: neighborhood characterizations of completely
  join-prime elements in `UpperApproxSet (flip R)` and `UpperApproxSet R`.
- `RoughSet.upperApproxSet_flip_isSupSpatial_and_completelyDistrib_iff` and
  `RoughSet.upperApproxSet_isSupSpatial_and_completelyDistrib_iff`: characterization of when
  `UpperApproxSet (flip R)` or `UpperApproxSet R` is both join-irreducibly spatial and completely
  distributive.
- `RoughSet.completeSupPrime_relNbh_tfae`, `RoughSet.nbhdCore`,
  `RoughSet.completeSupPrime_relNbh_iff_nonempty_nbhdCore`,
  `RoughSet.setOf_completeSupPrime_upperApproxSet_flip_eq`, and
  `RoughSet.setOf_completeSupPrime_upperApproxSet_eq`: core characterization of completely
  join-prime elements.
- `RoughSet.complDistrRel`: directional similarity relation on `Fin 4` illustrating spatial
  complete distributivity with `0 ∉ nbhdCore complDistrRel 0` and
  `1 ∉ nbhdCore (flip complDistrRel) 1`.
- `RoughSet.nbhdCore_eq_of_relNbh_eq`, `RoughSet.mem_nbhdCore_iff_relNbh_flip_subset`,
  `RoughSet.relNbh_flip_eq_of_mem_nbhdCore`, `RoughSet.mem_nbhdCore_flip_of_mem_nbhdCore`, and
  `RoughSet.relNbh_subset_of_mem_nbhdCore_of_refl`: fundamental properties of neighborhood cores.
- `RoughSet.coreMap`, `RoughSet.coreInvMap`, and
  `RoughSet.completeSupPrimeFlipOrderIsoDualCompleteSupPrime`: the antitone mutually inverse maps
  and resulting dual order isomorphism between completely join-prime elements of
  `UpperApproxSet (flip R)` and `UpperApproxSet R`.

## Source correspondence

- `main.tex`, Section 4 (`\label{Sec:CompleteDistributivitity}`,
  lines 1111–1151, 1330–1607, 1638–1808):
  - `prop:completely_distributive` (lines 1128–1151): `RoughSet.roughDM_completelyDistrib_tfae`,
    `RoughSet.roughDM_completelyDistrib_iff_upperApproxSet`,
    `RoughSet.roughDM_completelyDistrib_iff_lowerApproxSet`,
    `RoughSet.roughDM_completelyDistrib_iff_upperApproxSet_flip`,
    `RoughSet.roughDM_completelyDistrib_iff_lowerApproxSet_flip`.
  - `exa:completely_join_prime` (lines 1351–1364): `RoughSet.n5TolRel`,
    `RoughSet.n5TolRel_refl`, `RoughSet.n5TolRel_symm`,
    `RoughSet.n5TolRel_completeSupIrred_zero`, `RoughSet.n5TolRel_completeSupIrred_one`,
    `RoughSet.n5TolRel_not_completeSupPrime_one`, `RoughSet.n5TolRel_completeSupIrred_two`,
    `RoughSet.n5TolRel_not_completeSupPrime_two`, `RoughSet.n5TolRel_completeSupIrred_three`,
    `RoughSet.n5TolRel_not_distrib`, `RoughSet.n5TolRel_isEmpty_completelyDistribLattice`.
  - `lem:join_prime_condition` (lines 1380–1424):
    `RoughSet.exists_relNbh_of_completeSupPrime_upperApproxSet_flip`,
    `RoughSet.completeSupPrime_upperApproxSet_flip_iff`.
  - `cor:join_prime_condition2` (lines 1433–1443):
    `RoughSet.completeSupPrime_upperApproxSet_iff`.
  - `lem:compl_distri_join_prime` (lines 1450–1481):
    `RoughSet.upperApproxSet_flip_isSupSpatial_and_completelyDistrib_iff`,
    `RoughSet.upperApproxSet_isSupSpatial_and_completelyDistrib_iff`.
  - `lem:CharJoinPrime` (lines 1487–1523): `RoughSet.completeSupPrime_relNbh_tfae`.
  - Eq `(4.1)` (`\label{eq:core}`, lines 1525–1533): `RoughSet.nbhdCore`,
    `RoughSet.nbhdCore_def`, `RoughSet.mem_nbhdCore`.
  - `lem:core_irreducibles` (lines 1537–1545):
    `RoughSet.completeSupPrime_relNbh_iff_nonempty_nbhdCore`,
    `RoughSet.completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore`,
    `RoughSet.setOf_completeSupPrime_upperApproxSet_flip_eq`,
    `RoughSet.setOf_completeSupPrime_upperApproxSet_eq`.
  - `exa:compl_distr` (lines 1547–1607): `RoughSet.complDistrRel`,
    `RoughSet.complDistrRel_refl`, `RoughSet.complDistrRel_not_symm`,
    `RoughSet.complDistrRel_not_trans`, `RoughSet.complDistrRel_nbhdCore_eq`,
    `RoughSet.complDistrRel_nbhdCore_flip_eq`, `RoughSet.zero_not_mem_nbhdCore_complDistrRel`,
    `RoughSet.one_not_mem_nbhdCore_flip_complDistrRel`,
    `RoughSet.complDistrRel_isSupSpatial_and_completelyDistrib`.
  - `lem:core` (lines 1643–1704): `RoughSet.nbhdCore_eq_of_relNbh_eq`,
    `RoughSet.mem_nbhdCore_iff_relNbh_flip_subset`,
    `RoughSet.relNbh_flip_eq_of_mem_nbhdCore`,
    `RoughSet.mem_nbhdCore_flip_of_mem_nbhdCore`,
    `RoughSet.relNbh_subset_of_mem_nbhdCore_of_refl`.
  - `lem:order_reversing` (lines 1706–1786): `RoughSet.exists_ofSet_singleton_mem_nbhdCore`,
    `RoughSet.coreMap`, `RoughSet.coreInvMap`,
    `RoughSet.coreMap_eq_of_mem_nbhdCore`, `RoughSet.coreInvMap_eq_of_mem_nbhdCore`,
    `RoughSet.coreMap_antitone`, `RoughSet.coreInvMap_antitone`,
    `RoughSet.coreInvMap_coreMap`, `RoughSet.coreMap_coreInvMap`.
  - Final Proposition (lines 1790–1807):
    `RoughSet.completeSupPrimeFlipOrderIsoDualCompleteSupPrime`,
    `RoughSet.completeSupPrimeFlipOrderIsoDualCompleteSupPrime_apply`,
    `RoughSet.completeSupPrimeFlipOrderIsoDualCompleteSupPrime_symm_apply`.
-/

@[expose] public section

open Function OrderDual Set

namespace Papers.arxiv_2412_10863

namespace RoughSet

section CompleteDistributivity

private lemma nonempty_minimalAxioms_of_orderIso {α β : Type*} [CompleteLattice α]
    [CompleteLattice β] (e : α ≃o β)
    (h : Nonempty (CompletelyDistribLattice.MinimalAxioms β)) :
    Nonempty (CompletelyDistribLattice.MinimalAxioms α) := by
  rcases h with ⟨minAx⟩
  exact ⟨Function.Injective.completelyDistribLatticeMinimalAxioms minAx e e.injective
    (fun s ↦ by rw [map_sSup, sSup_image]) (fun s ↦ by rw [map_sInf, sInf_image])⟩

private lemma nonempty_minimalAxioms_iff_orderIso {α β : Type*} [CompleteLattice α]
    [CompleteLattice β] (e : α ≃o β) :
    Nonempty (CompletelyDistribLattice.MinimalAxioms α) ↔
      Nonempty (CompletelyDistribLattice.MinimalAxioms β) :=
  ⟨nonempty_minimalAxioms_of_orderIso e.symm, nonempty_minimalAxioms_of_orderIso e⟩

private lemma nonempty_minimalAxioms_dual_iff {α : Type*} [CompleteLattice α] :
    Nonempty (CompletelyDistribLattice.MinimalAxioms α) ↔
      Nonempty (CompletelyDistribLattice.MinimalAxioms αᵒᵈ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨minAx⟩
    let _ := CompletelyDistribLattice.ofMinimalAxioms minAx
    exact ⟨CompletelyDistribLattice.MinimalAxioms.of⟩
  · rintro ⟨minAx⟩
    let _ := CompletelyDistribLattice.ofMinimalAxioms minAx
    let e : α ≃o (αᵒᵈ)ᵒᵈ :=
      { toFun := fun x ↦ toDual (toDual x)
        invFun := fun x ↦ ofDual (ofDual x)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact nonempty_minimalAxioms_of_orderIso e ⟨CompletelyDistribLattice.MinimalAxioms.of⟩

/-- For any binary relation `R` on `U`, complete distributivity of `RoughDM R` is equivalent to
complete distributivity of any of `UpperApproxSet R`, `LowerApproxSet R`, `UpperApproxSet (flip R)`,
or `LowerApproxSet (flip R)`. -/
theorem roughDM_completelyDistrib_tfae {U : Type*} (R : U → U → Prop) :
    List.TFAE
      [Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM R)),
       Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet R)),
       Nonempty (CompletelyDistribLattice.MinimalAxioms (LowerApproxSet R)),
       Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet (flip R))),
       Nonempty (CompletelyDistribLattice.MinimalAxioms (LowerApproxSet (flip R)))] := by
  tfae_have 1 → 3 := by
    rintro ⟨minAx⟩
    let _ := CompletelyDistribLattice.ofMinimalAxioms minAx
    exact ⟨CompletelyDistribLattice.minimalAxioms_of_completeLatticeHom_surjective
      (RoughDM.fstHom R) (RoughDM.fstHom_surjective R)⟩
  tfae_have 2 ↔ 5 :=
    nonempty_minimalAxioms_iff_orderIso (upperApproxSetOrderIsoLowerApproxSetFlip R)
  tfae_have 4 ↔ 3 :=
    nonempty_minimalAxioms_iff_orderIso (upperApproxSetFlipOrderIsoLowerApproxSet R)
  tfae_have 2 ↔ 4 :=
    (nonempty_minimalAxioms_iff_orderIso
      (upperApproxSetOrderIsoDualUpperApproxSetFlip R)).trans
      (nonempty_minimalAxioms_dual_iff (α := UpperApproxSet (flip R))).symm
  tfae_have 3 → 1 := by
    intro hLow
    have hUp : Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet R)) :=
      tfae_2_iff_4.mpr (tfae_4_iff_3.mpr hLow)
    rcases hLow with ⟨minLow⟩
    rcases hUp with ⟨minUp⟩
    let _ := CompletelyDistribLattice.ofMinimalAxioms minLow
    let _ := CompletelyDistribLattice.ofMinimalAxioms minUp
    exact ⟨⟨fun {ι κ} g ↦ RoughDM.toProdHom_injective R (by
      simpa only [map_iInf, map_iSup] using
        iInf_iSup_eq (f := fun a b ↦ RoughDM.toProdHom R (g a b)))⟩⟩
  tfae_finish

/-- `RoughDM R` is completely distributive if and only if `UpperApproxSet R` is completely
distributive. -/
theorem roughDM_completelyDistrib_iff_upperApproxSet {U : Type*} (R : U → U → Prop) :
    Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM R)) ↔
      Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet R)) :=
  (roughDM_completelyDistrib_tfae R).out 1 2

/-- `RoughDM R` is completely distributive if and only if `LowerApproxSet R` is completely
distributive. -/
theorem roughDM_completelyDistrib_iff_lowerApproxSet {U : Type*} (R : U → U → Prop) :
    Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM R)) ↔
      Nonempty (CompletelyDistribLattice.MinimalAxioms (LowerApproxSet R)) :=
  (roughDM_completelyDistrib_tfae R).out 1 3

/-- `RoughDM R` is completely distributive if and only if `UpperApproxSet (flip R)` is
completely distributive. -/
theorem roughDM_completelyDistrib_iff_upperApproxSet_flip {U : Type*} (R : U → U → Prop) :
    Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM R)) ↔
      Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet (flip R))) :=
  (roughDM_completelyDistrib_tfae R).out 1 4

/-- `RoughDM R` is completely distributive if and only if `LowerApproxSet (flip R)` is
completely distributive. -/
theorem roughDM_completelyDistrib_iff_lowerApproxSet_flip {U : Type*} (R : U → U → Prop) :
    Nonempty (CompletelyDistribLattice.MinimalAxioms (RoughDM R)) ↔
      Nonempty (CompletelyDistribLattice.MinimalAxioms (LowerApproxSet (flip R))) :=
  (roughDM_completelyDistrib_tfae R).out 1 5

end CompleteDistributivity

section CompleteJoinPrime

variable {U : Type*}

/-- Every completely join-prime element of `UpperApproxSet (flip R)` has underlying set equal
to `relNbh R x` for some `x : U`. -/
theorem exists_relNbh_of_completeSupPrime_upperApproxSet_flip {R : U → U → Prop}
    {B : UpperApproxSet (flip R)} (hB : CompleteSupPrime B) :
    ∃ x : U, (B : Set U) = relNbh R x := by
  rcases B with ⟨_, X, rfl⟩
  have hle :
      UpperApproxSet.ofSet (flip R) X ≤
        sSup ((fun x ↦ UpperApproxSet.ofSet (flip R) {x}) '' X) := by
    rw [UpperApproxSet.ofSet_flip_eq_biSup R X, sSup_image]
  obtain ⟨C, ⟨x, hxX, rfl⟩, hleC⟩ := hB _ hle
  refine ⟨x, ?_⟩
  rw [UpperApproxSet.coe_mk, ← upperApprox_flip_singleton]
  exact subset_antisymm hleC (upperApprox_mono (flip R) (singleton_subset_iff.mpr hxX))

/-- For any binary relation `R` on `U` and `X ⊆ U`, `X^\Up` is completely join-prime in
`UpperApproxSet (flip R)` if and only if `X^\Up = R(x)` for some `x : U` such that
`R(x) ⊆ ⋃ a ∈ A, R(a)` implies `R(x) ⊆ R(b)` for some `b ∈ A`. -/
theorem completeSupPrime_upperApproxSet_flip_iff (R : U → U → Prop) (X : Set U) :
    CompleteSupPrime (UpperApproxSet.ofSet (flip R) X) ↔
      ∃ x : U, upperApprox (flip R) X = relNbh R x ∧
        ∀ A : Set U, relNbh R x ⊆ (⋃ a ∈ A, relNbh R a) →
          ∃ b ∈ A, relNbh R x ⊆ relNbh R b := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_relNbh_of_completeSupPrime_upperApproxSet_flip h
    rw [UpperApproxSet.coe_ofSet] at hx
    refine ⟨x, hx, fun A hA ↦ ?_⟩
    have hle :
        UpperApproxSet.ofSet (flip R) X ≤
          sSup ((fun a ↦ UpperApproxSet.ofSet (flip R) {a}) '' A) := by
      rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, hx, UpperApproxSet.coe_sSup]
      refine hA.trans ?_
      intro z hz
      rcases mem_iUnion₂.mp hz with ⟨a, haA, hza⟩
      refine mem_iUnion₂.mpr ⟨UpperApproxSet.ofSet (flip R) {a}, mem_image_of_mem _ haA, ?_⟩
      simpa [upperApprox_flip_singleton] using hza
    obtain ⟨B, ⟨b, hbA, rfl⟩, hleB⟩ := h _ hle
    refine ⟨b, hbA, ?_⟩
    simpa [UpperApproxSet.le_iff_subset, hx, upperApprox_flip_singleton] using hleB
  · rintro ⟨x, hx, hprime⟩ S hS
    let A : Set U := {a : U | ∃ B ∈ S, relNbh R a ⊆ (B : Set U)}
    have hsub : relNbh R x ⊆ ⋃ a ∈ A, relNbh R a := by
      have hS' : relNbh R x ⊆ ⋃ B ∈ S, (B : Set U) := by
        simpa [UpperApproxSet.le_iff_subset, hx] using hS
      refine hS'.trans (iUnion₂_subset fun B hBS ↦ ?_)
      obtain ⟨Y, hY⟩ := B.exists_upperApprox
      change upperApprox (flip R) Y = (B : Set U) at hY
      have hBY : (B : Set U) = ⋃ a ∈ Y, relNbh R a := by
        rw [← hY, upperApprox_flip_eq_biUnion_relNbh]
      rw [hBY]
      refine iUnion₂_subset fun a haY ↦ subset_biUnion_of_mem ?_
      refine ⟨B, hBS, ?_⟩
      rw [← upperApprox_flip_singleton, ← hY]
      exact upperApprox_mono (flip R) (singleton_subset_iff.mpr haY)
    obtain ⟨b, ⟨B, hBS, hbB⟩, hxb⟩ := hprime A hsub
    refine ⟨B, hBS, ?_⟩
    rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, hx]
    exact hxb.trans hbB

/-- For any binary relation `R` on `U` and `X ⊆ U`, `X^\UP` is completely join-prime in
`UpperApproxSet R` if and only if `X^\UP = \breve{R}(x)` for some `x : U` such that
`\breve{R}(x) ⊆ ⋃ a ∈ A, \breve{R}(a)` implies `\breve{R}(x) ⊆ \breve{R}(b)` for some `b ∈ A`. -/
theorem completeSupPrime_upperApproxSet_iff (R : U → U → Prop) (X : Set U) :
    CompleteSupPrime (UpperApproxSet.ofSet R X) ↔
      ∃ x : U, upperApprox R X = relNbh (flip R) x ∧
        ∀ A : Set U, relNbh (flip R) x ⊆ (⋃ a ∈ A, relNbh (flip R) a) →
          ∃ b ∈ A, relNbh (flip R) x ⊆ relNbh (flip R) b :=
  completeSupPrime_upperApproxSet_flip_iff (flip R) X

/-- For any binary relation `R` on `U`, `UpperApproxSet (flip R)` is join-irreducibly spatial and
completely distributive if and only if every `R(x)` is a union of completely join-prime elements
`R(y)` of `UpperApproxSet (flip R)`. -/
theorem upperApproxSet_flip_isSupSpatial_and_completelyDistrib_iff (R : U → U → Prop) :
    (Order.IsSupSpatial (UpperApproxSet (flip R)) ∧
        Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet (flip R)))) ↔
      ∀ x : U, ∃ Y : Set U,
        (∀ y ∈ Y, CompleteSupPrime (UpperApproxSet.ofSet (flip R) {y})) ∧
          relNbh R x = ⋃ y ∈ Y, relNbh R y := by
  rw [and_comm, ← Order.isSupDense_completeSupPrime_iff_completelyDistrib_isSupSpatial]
  constructor
  · intro hdense x
    obtain ⟨S, hS, hxS⟩ := hdense (UpperApproxSet.ofSet (flip R) {x})
    let Y : Set U := {y : U | UpperApproxSet.ofSet (flip R) {y} ∈ S}
    refine ⟨Y, fun y hy ↦ hS hy, ?_⟩
    have hcoe := congrArg SetLike.coe hxS
    rw [UpperApproxSet.coe_ofSet, upperApprox_flip_singleton, UpperApproxSet.coe_sSup] at hcoe
    rw [hcoe]
    refine subset_antisymm (iUnion₂_subset fun B hBS ↦ ?_) (iUnion₂_subset fun y hyY ↦ ?_)
    · obtain ⟨y, hy⟩ := exists_relNbh_of_completeSupPrime_upperApproxSet_flip (hS hBS)
      have hBeq : B = UpperApproxSet.ofSet (flip R) {y} := by
        apply SetLike.coe_injective
        rw [UpperApproxSet.coe_ofSet, upperApprox_flip_singleton, hy]
      have hyY : y ∈ Y := by
        change UpperApproxSet.ofSet (flip R) {y} ∈ S
        rwa [← hBeq]
      rw [hy]
      exact subset_biUnion_of_mem hyY
    · refine subset_iUnion₂_of_subset (UpperApproxSet.ofSet (flip R) {y}) hyY ?_
      rw [UpperApproxSet.coe_ofSet, upperApprox_flip_singleton]
  · intro h B
    obtain ⟨X, hX⟩ := B.exists_upperApprox
    change upperApprox (flip R) X = (B : Set U) at hX
    let S : Set (UpperApproxSet (flip R)) :=
      {p : UpperApproxSet (flip R) | CompleteSupPrime p ∧ p ≤ B}
    refine ⟨S, fun _ hp ↦ hp.1, le_antisymm ?_ (sSup_le fun _ hp ↦ hp.2)⟩
    rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_sSup, ← hX,
      upperApprox_flip_eq_biUnion_relNbh]
    refine iUnion₂_subset fun x hxX ↦ ?_
    obtain ⟨Y, hYprime, hxY⟩ := h x
    rw [hxY]
    refine iUnion₂_subset fun y hyY z hz ↦ mem_iUnion₂.mpr ⟨UpperApproxSet.ofSet (flip R) {y},
      ⟨hYprime y hyY, ?_⟩, ?_⟩
    · rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, upperApprox_flip_singleton, ← hX]
      calc
        relNbh R y ⊆ relNbh R x := hxY ▸ subset_biUnion_of_mem hyY
        _ = upperApprox (flip R) {x} := (upperApprox_flip_singleton R x).symm
        _ ⊆ upperApprox (flip R) X := upperApprox_mono (flip R) (singleton_subset_iff.mpr hxX)
    · rw [UpperApproxSet.coe_ofSet, upperApprox_flip_singleton]
      exact hz

/-- Symmetric counterpart of `upperApproxSet_flip_isSupSpatial_and_completelyDistrib_iff` for
`UpperApproxSet R`. -/
theorem upperApproxSet_isSupSpatial_and_completelyDistrib_iff (R : U → U → Prop) :
    (Order.IsSupSpatial (UpperApproxSet R) ∧
        Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet R))) ↔
      ∀ x : U, ∃ Y : Set U,
        (∀ y ∈ Y, CompleteSupPrime (UpperApproxSet.ofSet R {y})) ∧
          relNbh (flip R) x = ⋃ y ∈ Y, relNbh (flip R) y :=
  upperApproxSet_flip_isSupSpatial_and_completelyDistrib_iff (flip R)

end CompleteJoinPrime

section NeighborhoodCores

variable {U : Type*}

/-- For any binary relation `R` on `U` and `x : U`, complete join-primality of `R(x)` in
`UpperApproxSet (flip R)` is equivalent both to `R(x)` not being covered by the union of all
`R(y)` failing `R(x) ⊆ R(y)`, and to the existence of `w ∈ R(x)` such that `w ∈ R(y)` implies
`R(x) ⊆ R(y)`. -/
theorem completeSupPrime_relNbh_tfae (R : U → U → Prop) (x : U) :
    List.TFAE
      [CompleteSupPrime (UpperApproxSet.ofSet (flip R) {x}),
       ¬ relNbh R x ⊆ ⋃ y ∈ {y : U | ¬ relNbh R x ⊆ relNbh R y}, relNbh R y,
       ∃ w ∈ relNbh R x, ∀ y : U, w ∈ relNbh R y → relNbh R x ⊆ relNbh R y] := by
  tfae_have 1 → 2 := by
    intro hprime hsub
    have hle :
        UpperApproxSet.ofSet (flip R) {x} ≤
          sSup ((fun y ↦ UpperApproxSet.ofSet (flip R) {y}) ''
            {y : U | ¬ relNbh R x ⊆ relNbh R y}) := by
      rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, upperApprox_flip_singleton,
        UpperApproxSet.coe_sSup]
      refine hsub.trans ?_
      intro z hz
      rcases mem_iUnion₂.mp hz with ⟨y, hy, hzy⟩
      refine mem_iUnion₂.mpr ⟨UpperApproxSet.ofSet (flip R) {y}, mem_image_of_mem _ hy, ?_⟩
      simpa [upperApprox_flip_singleton] using hzy
    obtain ⟨B, ⟨y, hy, rfl⟩, hxy⟩ := hprime _ hle
    rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet,
      upperApprox_flip_singleton, upperApprox_flip_singleton] at hxy
    exact hy hxy
  tfae_have 2 → 3 := by
    intro hnot
    obtain ⟨w, hwx, hw_not⟩ := Set.not_subset.mp hnot
    refine ⟨w, hwx, fun y hwy ↦ ?_⟩
    by_contra hsub
    exact hw_not (mem_biUnion hsub hwy)
  tfae_have 3 → 1 := by
    rintro ⟨w, hwx, hw⟩
    rw [completeSupPrime_upperApproxSet_flip_iff]
    refine ⟨x, upperApprox_flip_singleton R x, fun A hA ↦ ?_⟩
    obtain ⟨b, hbA, hwb⟩ := mem_iUnion₂.mp (hA hwx)
    exact ⟨b, hbA, hw b hwb⟩
  tfae_finish

/-- The relational core `\mathfrak{core}R(x) = {w ∈ R(x) | ∀ y, w ∈ R(y) → R(x) ⊆ R(y)}`
of `x : U` with respect to `R`. The inverse core `\mathfrak{core}\breve{R}(x)` is
`nbhdCore (flip R) x`. -/
def nbhdCore (R : U → U → Prop) (x : U) : Set U :=
  {w ∈ relNbh R x | ∀ y : U, w ∈ relNbh R y → relNbh R x ⊆ relNbh R y}

/-- Definitional unfolding of `RoughSet.nbhdCore`. -/
theorem nbhdCore_def (R : U → U → Prop) (x : U) :
    nbhdCore R x = {w ∈ relNbh R x | ∀ y : U, w ∈ relNbh R y → relNbh R x ⊆ relNbh R y} :=
  rfl

/-- Membership characterization for `RoughSet.nbhdCore`. -/
@[simp, grind =]
theorem mem_nbhdCore {R : U → U → Prop} {x w : U} :
    w ∈ nbhdCore R x ↔ w ∈ relNbh R x ∧ ∀ y : U, w ∈ relNbh R y → relNbh R x ⊆ relNbh R y :=
  Iff.rfl

/-- `R(x)` is completely join-prime in `UpperApproxSet (flip R)` if and only if `nbhdCore R x` is
nonempty. -/
theorem completeSupPrime_relNbh_iff_nonempty_nbhdCore (R : U → U → Prop) (x : U) :
    CompleteSupPrime (UpperApproxSet.ofSet (flip R) {x}) ↔ (nbhdCore R x).Nonempty :=
  (completeSupPrime_relNbh_tfae R x).out 1 3

/-- `\breve{R}(x)` is completely join-prime in `UpperApproxSet R` if and only if
`nbhdCore (flip R) x` is nonempty. -/
theorem completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore (R : U → U → Prop) (x : U) :
    CompleteSupPrime (UpperApproxSet.ofSet R {x}) ↔ (nbhdCore (flip R) x).Nonempty :=
  completeSupPrime_relNbh_iff_nonempty_nbhdCore (flip R) x

/-- The set of completely join-prime elements of `UpperApproxSet (flip R)` equals
`{UpperApproxSet.ofSet (flip R) {x} | (nbhdCore R x).Nonempty}`. -/
theorem setOf_completeSupPrime_upperApproxSet_flip_eq (R : U → U → Prop) :
    {B : UpperApproxSet (flip R) | CompleteSupPrime B} =
      {UpperApproxSet.ofSet (flip R) {x} | (x : U) (_ : (nbhdCore R x).Nonempty)} := by
  ext B
  simp only [mem_ofPred_eq]
  constructor
  · intro hB
    obtain ⟨x, hx⟩ := exists_relNbh_of_completeSupPrime_upperApproxSet_flip hB
    have hBeq : UpperApproxSet.ofSet (flip R) {x} = B := by
      apply SetLike.coe_injective
      rw [UpperApproxSet.coe_ofSet, upperApprox_flip_singleton, hx]
    refine ⟨x, ?_, hBeq⟩
    exact (completeSupPrime_relNbh_iff_nonempty_nbhdCore R x).mp (hBeq ▸ hB)
  · rintro ⟨x, hne, rfl⟩
    exact (completeSupPrime_relNbh_iff_nonempty_nbhdCore R x).mpr hne

/-- The set of completely join-prime elements of `UpperApproxSet R` equals
`{UpperApproxSet.ofSet R {x} | (nbhdCore (flip R) x).Nonempty}`. -/
theorem setOf_completeSupPrime_upperApproxSet_eq (R : U → U → Prop) :
    {B : UpperApproxSet R | CompleteSupPrime B} =
      {UpperApproxSet.ofSet R {x} | (x : U) (_ : (nbhdCore (flip R) x).Nonempty)} :=
  setOf_completeSupPrime_upperApproxSet_flip_eq (flip R)

/-- Equal neighborhoods have equal cores. -/
theorem nbhdCore_eq_of_relNbh_eq {R : U → U → Prop} {x y : U} (h : relNbh R x = relNbh R y) :
    nbhdCore R x = nbhdCore R y := by
  ext w
  simp only [mem_nbhdCore, h]

/-- `w ∈ nbhdCore R x` if and only if `w ∈ R(x)` and `\breve{R}(w) ⊆ \breve{R}(z)` for all
`z ∈ R(x)`. -/
theorem mem_nbhdCore_iff_relNbh_flip_subset {R : U → U → Prop} {x w : U} :
    w ∈ nbhdCore R x ↔
      w ∈ relNbh R x ∧ ∀ z ∈ relNbh R x, relNbh (flip R) w ⊆ relNbh (flip R) z := by
  rw [mem_nbhdCore]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h z hz y hyw
    exact h y hyw hz
  · intro h y hyw z hzx
    exact h z hzx hyw

/-- Any two elements of `nbhdCore R x` have identical inverse neighborhoods
`\breve{R}(y₁) = \breve{R}(y₂)`. -/
theorem relNbh_flip_eq_of_mem_nbhdCore {R : U → U → Prop} {x y₁ y₂ : U}
    (hy₁ : y₁ ∈ nbhdCore R x) (hy₂ : y₂ ∈ nbhdCore R x) :
    relNbh (flip R) y₁ = relNbh (flip R) y₂ := by
  obtain ⟨h1x, h1sub⟩ := mem_nbhdCore_iff_relNbh_flip_subset.mp hy₁
  obtain ⟨h2x, h2sub⟩ := mem_nbhdCore_iff_relNbh_flip_subset.mp hy₂
  exact subset_antisymm (h1sub y₂ h2x) (h2sub y₁ h1x)

/-- If `y ∈ nbhdCore R x`, then `x ∈ nbhdCore (flip R) y`. -/
theorem mem_nbhdCore_flip_of_mem_nbhdCore {R : U → U → Prop} {x y : U} (hy : y ∈ nbhdCore R x) :
    x ∈ nbhdCore (flip R) y := by
  obtain ⟨hyx, hsub⟩ := mem_nbhdCore_iff_relNbh_flip_subset.mp hy
  refine mem_nbhdCore.mpr ⟨hyx, fun z hzx ↦ ?_⟩
  exact hsub z hzx

/-- For a reflexive relation `R`, `y ∈ nbhdCore R x` implies `R(x) ⊆ R(y)`. -/
theorem relNbh_subset_of_mem_nbhdCore_of_refl {R : U → U → Prop} [Std.Refl R] {x y : U}
    (hy : y ∈ nbhdCore R x) : relNbh R x ⊆ relNbh R y :=
  (mem_nbhdCore.mp hy).2 y (mem_relNbh_self R y)

end NeighborhoodCores

section CoreDuality

variable {U : Type*}

/-- Every completely join-prime element `b` of `UpperApproxSet (flip R)` is of the form
`UpperApproxSet.ofSet (flip R) {x}` with a witness `w ∈ nbhdCore R x`. -/
theorem exists_ofSet_singleton_mem_nbhdCore {R : U → U → Prop}
    (b : {B : UpperApproxSet (flip R) // CompleteSupPrime B}) :
    ∃ p : U × U, b.1 = UpperApproxSet.ofSet (flip R) {p.1} ∧ p.2 ∈ nbhdCore R p.1 := by
  obtain ⟨x, hx⟩ := exists_relNbh_of_completeSupPrime_upperApproxSet_flip b.2
  have hb : b.1 = UpperApproxSet.ofSet (flip R) {x} := by
    apply SetLike.coe_injective
    rw [UpperApproxSet.coe_ofSet, upperApprox_flip_singleton, hx]
  obtain ⟨w, hw⟩ := (completeSupPrime_relNbh_iff_nonempty_nbhdCore R x).mp (hb ▸ b.2)
  exact ⟨(x, w), hb, hw⟩

/-- Canonical map `\varphi` sending each completely join-prime element `R(x)` of
`UpperApproxSet (flip R)` to `\breve{R}(w)` in `UpperApproxSet R`, where `w ∈ nbhdCore R x`.
Independence of the choices of `x` and `w` is given by `RoughSet.coreMap_eq_of_mem_nbhdCore`. -/
noncomputable def coreMap (R : U → U → Prop)
    (b : {B : UpperApproxSet (flip R) // CompleteSupPrime B}) :
    {C : UpperApproxSet R // CompleteSupPrime C} :=
  ⟨UpperApproxSet.ofSet R {((Classical.choose (exists_ofSet_singleton_mem_nbhdCore b)).2)},
    (completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore R _).mpr
      ⟨(Classical.choose (exists_ofSet_singleton_mem_nbhdCore b)).1,
        mem_nbhdCore_flip_of_mem_nbhdCore
          (Classical.choose_spec (exists_ofSet_singleton_mem_nbhdCore b)).2⟩⟩

/-- Canonical inverse map `\psi` sending each completely join-prime element `\breve{R}(y)` of
`UpperApproxSet R` to `R(w)` in `UpperApproxSet (flip R)`, where `w ∈ nbhdCore (flip R) y`. -/
noncomputable def coreInvMap (R : U → U → Prop)
    (c : {C : UpperApproxSet R // CompleteSupPrime C}) :
    {B : UpperApproxSet (flip R) // CompleteSupPrime B} :=
  coreMap (flip R) c

/-- `coreMap R b` equals `UpperApproxSet.ofSet R {w}` for any `x` with
`b.1 = UpperApproxSet.ofSet (flip R) {x}` and any `w ∈ nbhdCore R x`. -/
theorem coreMap_eq_of_mem_nbhdCore {R : U → U → Prop}
    {b : {B : UpperApproxSet (flip R) // CompleteSupPrime B}} {x w : U}
    (hx : b.1 = UpperApproxSet.ofSet (flip R) {x}) (hw : w ∈ nbhdCore R x) :
    (coreMap R b).1 = UpperApproxSet.ofSet R {w} := by
  let p := Classical.choose (exists_ofSet_singleton_mem_nbhdCore b)
  have hp : b.1 = UpperApproxSet.ofSet (flip R) {p.1} ∧ p.2 ∈ nbhdCore R p.1 :=
    Classical.choose_spec (exists_ofSet_singleton_mem_nbhdCore b)
  have hnbh : relNbh R p.1 = relNbh R x := by
    have hcoe := congrArg SetLike.coe (hp.1.symm.trans hx)
    simpa [UpperApproxSet.coe_ofSet, upperApprox_flip_singleton] using hcoe
  have hp2 : p.2 ∈ nbhdCore R x := (nbhdCore_eq_of_relNbh_eq hnbh) ▸ hp.2
  apply SetLike.coe_injective
  dsimp only [coreMap]
  rw [UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet, upperApprox_singleton,
    upperApprox_singleton]
  exact relNbh_flip_eq_of_mem_nbhdCore hp2 hw

/-- `coreInvMap R c` equals `UpperApproxSet.ofSet (flip R) {w}` for any `y` with
`c.1 = UpperApproxSet.ofSet R {y}` and any `w ∈ nbhdCore (flip R) y`. -/
theorem coreInvMap_eq_of_mem_nbhdCore {R : U → U → Prop}
    {c : {C : UpperApproxSet R // CompleteSupPrime C}} {y w : U}
    (hy : c.1 = UpperApproxSet.ofSet R {y}) (hw : w ∈ nbhdCore (flip R) y) :
    (coreInvMap R c).1 = UpperApproxSet.ofSet (flip R) {w} :=
  coreMap_eq_of_mem_nbhdCore (R := flip R) hy hw

/-- `coreMap R` is order-reversing (`Antitone`). -/
theorem coreMap_antitone (R : U → U → Prop) : Antitone (coreMap R) := by
  intro b₁ b₂ hb
  obtain ⟨⟨x₁, w₁⟩, hx₁, hw₁⟩ := exists_ofSet_singleton_mem_nbhdCore b₁
  obtain ⟨⟨x₂, w₂⟩, hx₂, hw₂⟩ := exists_ofSet_singleton_mem_nbhdCore b₂
  change (coreMap R b₂).1 ≤ (coreMap R b₁).1
  rw [coreMap_eq_of_mem_nbhdCore hx₁ hw₁, coreMap_eq_of_mem_nbhdCore hx₂ hw₂,
    UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet,
    upperApprox_singleton, upperApprox_singleton]
  intro y hy
  have h12 : relNbh R x₁ ⊆ relNbh R x₂ := by
    have hsub : (b₁.1 : Set U) ⊆ (b₂.1 : Set U) := hb
    simpa [hx₁, hx₂, UpperApproxSet.coe_ofSet, upperApprox_flip_singleton] using hsub
  have hw2y : w₂ ∈ relNbh R y := hy
  have hx2y : relNbh R x₂ ⊆ relNbh R y := (mem_nbhdCore.mp hw₂).2 y hw2y
  have hw1x : w₁ ∈ relNbh R x₁ := (mem_nbhdCore.mp hw₁).1
  exact hx2y (h12 hw1x)

/-- `coreInvMap R` is order-reversing (`Antitone`). -/
theorem coreInvMap_antitone (R : U → U → Prop) : Antitone (coreInvMap R) :=
  coreMap_antitone (flip R)

/-- `coreInvMap R` is a left inverse to `coreMap R`. -/
@[simp, grind =]
theorem coreInvMap_coreMap (R : U → U → Prop)
    (b : {B : UpperApproxSet (flip R) // CompleteSupPrime B}) :
    coreInvMap R (coreMap R b) = b := by
  obtain ⟨⟨x, w⟩, hx, hw⟩ := exists_ofSet_singleton_mem_nbhdCore b
  apply Subtype.ext
  have hmap := coreMap_eq_of_mem_nbhdCore hx hw
  have hflip : x ∈ nbhdCore (flip R) w := mem_nbhdCore_flip_of_mem_nbhdCore hw
  exact (coreInvMap_eq_of_mem_nbhdCore hmap hflip).trans hx.symm

/-- `coreMap R` is a left inverse to `coreInvMap R`. -/
@[simp, grind =]
theorem coreMap_coreInvMap (R : U → U → Prop)
    (c : {C : UpperApproxSet R // CompleteSupPrime C}) :
    coreMap R (coreInvMap R c) = c :=
  coreInvMap_coreMap (flip R) c

/-- For any binary relation `R` on `U`, the poset of completely join-prime elements of
`UpperApproxSet (flip R)` is canonically order-isomorphic to the order dual of the poset of
completely join-prime elements of `UpperApproxSet R`. -/
noncomputable def completeSupPrimeFlipOrderIsoDualCompleteSupPrime (R : U → U → Prop) :
    {B : UpperApproxSet (flip R) // CompleteSupPrime B} ≃o
      {C : UpperApproxSet R // CompleteSupPrime C}ᵒᵈ where
  toFun b := toDual (coreMap R b)
  invFun c := coreInvMap R (ofDual c)
  left_inv b := coreInvMap_coreMap R b
  right_inv c := congrArg toDual (coreMap_coreInvMap R (ofDual c))
  map_rel_iff' {b₁ b₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · change coreMap R b₂ ≤ coreMap R b₁ at h
      have hinv := coreInvMap_antitone R h
      simpa only [coreInvMap_coreMap] using hinv
    · change coreMap R b₂ ≤ coreMap R b₁
      exact coreMap_antitone R h

/-- Forward evaluation of `RoughSet.completeSupPrimeFlipOrderIsoDualCompleteSupPrime`. -/
@[simp, grind =]
theorem completeSupPrimeFlipOrderIsoDualCompleteSupPrime_apply (R : U → U → Prop)
    (b : {B : UpperApproxSet (flip R) // CompleteSupPrime B}) :
    completeSupPrimeFlipOrderIsoDualCompleteSupPrime R b = toDual (coreMap R b) :=
  rfl

/-- Inverse evaluation of `RoughSet.completeSupPrimeFlipOrderIsoDualCompleteSupPrime`. -/
@[simp, grind =]
theorem completeSupPrimeFlipOrderIsoDualCompleteSupPrime_symm_apply (R : U → U → Prop)
    (c : {C : UpperApproxSet R // CompleteSupPrime C}ᵒᵈ) :
    (completeSupPrimeFlipOrderIsoDualCompleteSupPrime R).symm c =
      coreInvMap R (ofDual c) :=
  rfl

end CoreDuality

section Examples

private lemma fin4_forall_iff {P : Fin 4 → Prop} :
    (∀ x : Fin 4, P x) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ x ↦ by
    match x with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3⟩

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (x : Fin 4) : P x :=
  fin4_forall_iff.mpr ⟨h0, h1, h2, h3⟩ x

/-- Tolerance relation on `Fin 4` with neighborhoods `0 ↦ {0, 1}`, `1 ↦ {0, 1, 2}`,
`2 ↦ {1, 2, 3}`, `3 ↦ {2, 3}`. -/
def n5TolRel (x y : Fin 4) : Prop :=
  x.1 ≤ y.1 + 1 ∧ y.1 ≤ x.1 + 1

/-- Definitional unfolding of `RoughSet.n5TolRel`. -/
theorem n5TolRel_def (x y : Fin 4) : n5TolRel x y = (x.1 ≤ y.1 + 1 ∧ y.1 ≤ x.1 + 1) :=
  rfl

/-- Logical characterization of `RoughSet.n5TolRel`. -/
theorem n5TolRel_iff (x y : Fin 4) : n5TolRel x y ↔ x.1 ≤ y.1 + 1 ∧ y.1 ≤ x.1 + 1 :=
  Iff.rfl

/-- `n5TolRel` is reflexive. -/
theorem n5TolRel_refl : Std.Refl n5TolRel where
  refl x := ⟨Nat.le_succ x.1, Nat.le_succ x.1⟩

/-- `n5TolRel` is symmetric. -/
theorem n5TolRel_symm : Std.Symm n5TolRel where
  symm _ _ h := ⟨h.2, h.1⟩

private lemma flip_n5TolRel_eq : flip n5TolRel = n5TolRel := by
  funext x y
  exact propext ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

private lemma relNbh_n5TolRel_zero : relNbh n5TolRel 0 = ({0, 1} : Set (Fin 4)) := by
  ext y
  have hy := y.isLt
  simp only [mem_relNbh, n5TolRel, mem_insert_iff, mem_singleton_iff, Fin.ext_iff]
  omega

private lemma relNbh_n5TolRel_one : relNbh n5TolRel 1 = ({0, 1, 2} : Set (Fin 4)) := by
  ext y
  have hy := y.isLt
  simp only [mem_relNbh, n5TolRel, mem_insert_iff, mem_singleton_iff, Fin.ext_iff]
  omega

private lemma relNbh_n5TolRel_two : relNbh n5TolRel 2 = ({1, 2, 3} : Set (Fin 4)) := by
  ext y
  have hy := y.isLt
  simp only [mem_relNbh, n5TolRel, mem_insert_iff, mem_singleton_iff, Fin.ext_iff]
  omega

private lemma relNbh_n5TolRel_three : relNbh n5TolRel 3 = ({2, 3} : Set (Fin 4)) := by
  ext y
  have hy := y.isLt
  simp only [mem_relNbh, n5TolRel, mem_insert_iff, mem_singleton_iff, Fin.ext_iff]
  omega

/-- `{0, 1, 2}` (`ofSet n5TolRel {1}`) is completely join-irreducible in `UpperApproxSet n5TolRel`.
-/
theorem n5TolRel_completeSupIrred_one :
    CompleteSupIrred (UpperApproxSet.ofSet n5TolRel ({1} : Set (Fin 4))) := by
  intro S hS
  have h2 : (2 : Fin 4) ∈ ((sSup S : UpperApproxSet n5TolRel) : Set (Fin 4)) := by
    have hmem :
        (2 : Fin 4) ∈ (UpperApproxSet.ofSet n5TolRel ({1} : Set (Fin 4)) : Set (Fin 4)) := by
      rw [UpperApproxSet.coe_ofSet, upperApprox_singleton, flip_n5TolRel_eq, relNbh_n5TolRel_one]
      simp
    exact hS ▸ hmem
  rw [UpperApproxSet.coe_sSup] at h2
  obtain ⟨B, hBS, h2B⟩ := mem_iUnion₂.mp h2
  have hBsub : (B : Set (Fin 4)) ⊆ {0, 1, 2} := by
    have hle : B ≤ UpperApproxSet.ofSet n5TolRel {1} := hS ▸ le_sSup hBS
    simpa [UpperApproxSet.le_iff_subset, upperApprox_singleton, flip_n5TolRel_eq,
      relNbh_n5TolRel_one] using hle
  obtain ⟨X, hX⟩ := B.exists_upperApprox
  change upperApprox n5TolRel X = (B : Set (Fin 4)) at hX
  have hnot2 : (2 : Fin 4) ∉ X := by
    intro h2X
    have h3 : (3 : Fin 4) ∈ upperApprox n5TolRel {2} := by
      rw [upperApprox_singleton, flip_n5TolRel_eq, relNbh_n5TolRel_two]
      simp
    have h3B : (3 : Fin 4) ∈ (B : Set (Fin 4)) :=
      hX ▸ upperApprox_mono n5TolRel (singleton_subset_iff.mpr h2X) h3
    have h3in := hBsub h3B
    simp at h3in
  have hnot3 : (3 : Fin 4) ∉ X := by
    intro h3X
    have h3 : (3 : Fin 4) ∈ upperApprox n5TolRel {3} := by
      rw [upperApprox_singleton, flip_n5TolRel_eq, relNbh_n5TolRel_three]
      simp
    have h3B : (3 : Fin 4) ∈ (B : Set (Fin 4)) :=
      hX ▸ upperApprox_mono n5TolRel (singleton_subset_iff.mpr h3X) h3
    have h3in := hBsub h3B
    simp at h3in
  have h1X : (1 : Fin 4) ∈ X := by
    by_contra hnot1
    have hXsub : X ⊆ {0} := fun z hzX ↦ by
      revert z hzX
      refine fin4_cases (fun _ ↦ rfl) (fun h ↦ absurd h hnot1)
        (fun h ↦ absurd h hnot2) (fun h ↦ absurd h hnot3)
    have h2in0 : (2 : Fin 4) ∈ relNbh n5TolRel 0 := by
      have hsub0 : (B : Set (Fin 4)) ⊆ upperApprox n5TolRel {0} :=
        hX ▸ upperApprox_mono n5TolRel hXsub
      rw [upperApprox_singleton, flip_n5TolRel_eq] at hsub0
      exact hsub0 h2B
    rw [relNbh_n5TolRel_zero] at h2in0
    simp at h2in0
  have hBeq : B = UpperApproxSet.ofSet n5TolRel {1} := by
    apply SetLike.coe_injective
    refine subset_antisymm ?_ ?_
    · simpa [UpperApproxSet.coe_ofSet, upperApprox_singleton, flip_n5TolRel_eq,
        relNbh_n5TolRel_one] using hBsub
    · rw [UpperApproxSet.coe_ofSet, ← hX]
      exact upperApprox_mono n5TolRel (singleton_subset_iff.mpr h1X)
  exact hBeq ▸ hBS

/-- `{1, 2, 3}` (`ofSet n5TolRel {2}`) is completely join-irreducible in `UpperApproxSet n5TolRel`.
-/
theorem n5TolRel_completeSupIrred_two :
    CompleteSupIrred (UpperApproxSet.ofSet n5TolRel ({2} : Set (Fin 4))) := by
  intro S hS
  have h1 : (1 : Fin 4) ∈ ((sSup S : UpperApproxSet n5TolRel) : Set (Fin 4)) := by
    have hmem :
        (1 : Fin 4) ∈ (UpperApproxSet.ofSet n5TolRel ({2} : Set (Fin 4)) : Set (Fin 4)) := by
      rw [UpperApproxSet.coe_ofSet, upperApprox_singleton, flip_n5TolRel_eq, relNbh_n5TolRel_two]
      simp
    exact hS ▸ hmem
  rw [UpperApproxSet.coe_sSup] at h1
  obtain ⟨B, hBS, h1B⟩ := mem_iUnion₂.mp h1
  have hBsub : (B : Set (Fin 4)) ⊆ {1, 2, 3} := by
    have hle : B ≤ UpperApproxSet.ofSet n5TolRel {2} := hS ▸ le_sSup hBS
    simpa [UpperApproxSet.le_iff_subset, upperApprox_singleton, flip_n5TolRel_eq,
      relNbh_n5TolRel_two] using hle
  obtain ⟨X, hX⟩ := B.exists_upperApprox
  change upperApprox n5TolRel X = (B : Set (Fin 4)) at hX
  have hnot0 : (0 : Fin 4) ∉ X := by
    intro h0X
    have h0 : (0 : Fin 4) ∈ upperApprox n5TolRel {0} := by
      rw [upperApprox_singleton, flip_n5TolRel_eq, relNbh_n5TolRel_zero]
      simp
    have h0B : (0 : Fin 4) ∈ (B : Set (Fin 4)) :=
      hX ▸ upperApprox_mono n5TolRel (singleton_subset_iff.mpr h0X) h0
    have h0in := hBsub h0B
    simp at h0in
  have hnot1 : (1 : Fin 4) ∉ X := by
    intro h1X
    have h0 : (0 : Fin 4) ∈ upperApprox n5TolRel {1} := by
      rw [upperApprox_singleton, flip_n5TolRel_eq, relNbh_n5TolRel_one]
      simp
    have h0B : (0 : Fin 4) ∈ (B : Set (Fin 4)) :=
      hX ▸ upperApprox_mono n5TolRel (singleton_subset_iff.mpr h1X) h0
    have h0in := hBsub h0B
    simp at h0in
  have h2X : (2 : Fin 4) ∈ X := by
    by_contra hnot2
    have hXsub : X ⊆ {3} := fun z hzX ↦ by
      revert z hzX
      refine fin4_cases (fun h ↦ absurd h hnot0) (fun h ↦ absurd h hnot1)
        (fun h ↦ absurd h hnot2) (fun _ ↦ rfl)
    have h1in3 : (1 : Fin 4) ∈ relNbh n5TolRel 3 := by
      have hsub3 : (B : Set (Fin 4)) ⊆ upperApprox n5TolRel {3} :=
        hX ▸ upperApprox_mono n5TolRel hXsub
      rw [upperApprox_singleton, flip_n5TolRel_eq] at hsub3
      exact hsub3 h1B
    rw [relNbh_n5TolRel_three] at h1in3
    simp at h1in3
  have hBeq : B = UpperApproxSet.ofSet n5TolRel {2} := by
    apply SetLike.coe_injective
    refine subset_antisymm ?_ ?_
    · simpa [UpperApproxSet.coe_ofSet, upperApprox_singleton, flip_n5TolRel_eq,
        relNbh_n5TolRel_two] using hBsub
    · rw [UpperApproxSet.coe_ofSet, ← hX]
      exact upperApprox_mono n5TolRel (singleton_subset_iff.mpr h2X)
  exact hBeq ▸ hBS

/-- `{0, 1, 2}` (`ofSet n5TolRel {1}`) is not completely join-prime in `UpperApproxSet n5TolRel`.
-/
theorem n5TolRel_not_completeSupPrime_one :
    ¬ CompleteSupPrime (UpperApproxSet.ofSet n5TolRel ({1} : Set (Fin 4))) := by
  intro hprime
  let b0 := UpperApproxSet.ofSet n5TolRel ({0} : Set (Fin 4))
  let b3 := UpperApproxSet.ofSet n5TolRel ({3} : Set (Fin 4))
  have hle : UpperApproxSet.ofSet n5TolRel ({1} : Set (Fin 4)) ≤ sSup {b0, b3} := by
    rw [sSup_pair, UpperApproxSet.le_iff_subset, UpperApproxSet.coe_sup,
      UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet,
      upperApprox_singleton, upperApprox_singleton, upperApprox_singleton,
      flip_n5TolRel_eq, relNbh_n5TolRel_zero, relNbh_n5TolRel_one, relNbh_n5TolRel_three]
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff, mem_union] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  obtain ⟨B, hBmem, hleB⟩ := hprime {b0, b3} hle
  rcases hBmem with rfl | rfl
  · have h2 : (2 : Fin 4) ∈ (b0 : Set (Fin 4)) := by
      have h21 : (2 : Fin 4) ∈ relNbh n5TolRel 1 := by rw [relNbh_n5TolRel_one]; simp
      have hsub : relNbh n5TolRel 1 ⊆ (b0 : Set (Fin 4)) := by
        simpa [UpperApproxSet.le_iff_subset, upperApprox_singleton, flip_n5TolRel_eq] using hleB
      exact hsub h21
    rw [UpperApproxSet.coe_ofSet, upperApprox_singleton, flip_n5TolRel_eq,
      relNbh_n5TolRel_zero] at h2
    simp at h2
  · have h0 : (0 : Fin 4) ∈ (b3 : Set (Fin 4)) := by
      have h01 : (0 : Fin 4) ∈ relNbh n5TolRel 1 := by rw [relNbh_n5TolRel_one]; simp
      have hsub : relNbh n5TolRel 1 ⊆ (b3 : Set (Fin 4)) := by
        simpa [UpperApproxSet.le_iff_subset, upperApprox_singleton, flip_n5TolRel_eq] using hleB
      exact hsub h01
    rw [UpperApproxSet.coe_ofSet, upperApprox_singleton, flip_n5TolRel_eq,
      relNbh_n5TolRel_three] at h0
    simp at h0

/-- `{1, 2, 3}` (`ofSet n5TolRel {2}`) is not completely join-prime in `UpperApproxSet n5TolRel`.
-/
theorem n5TolRel_not_completeSupPrime_two :
    ¬ CompleteSupPrime (UpperApproxSet.ofSet n5TolRel ({2} : Set (Fin 4))) := by
  intro hprime
  let b0 := UpperApproxSet.ofSet n5TolRel ({0} : Set (Fin 4))
  let b3 := UpperApproxSet.ofSet n5TolRel ({3} : Set (Fin 4))
  have hle : UpperApproxSet.ofSet n5TolRel ({2} : Set (Fin 4)) ≤ sSup {b0, b3} := by
    rw [sSup_pair, UpperApproxSet.le_iff_subset, UpperApproxSet.coe_sup,
      UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet,
      upperApprox_singleton, upperApprox_singleton, upperApprox_singleton,
      flip_n5TolRel_eq, relNbh_n5TolRel_zero, relNbh_n5TolRel_two, relNbh_n5TolRel_three]
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff, mem_union] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  obtain ⟨B, hBmem, hleB⟩ := hprime {b0, b3} hle
  rcases hBmem with rfl | rfl
  · have h3 : (3 : Fin 4) ∈ (b0 : Set (Fin 4)) := by
      have h32 : (3 : Fin 4) ∈ relNbh n5TolRel 2 := by rw [relNbh_n5TolRel_two]; simp
      have hsub : relNbh n5TolRel 2 ⊆ (b0 : Set (Fin 4)) := by
        simpa [UpperApproxSet.le_iff_subset, upperApprox_singleton, flip_n5TolRel_eq] using hleB
      exact hsub h32
    rw [UpperApproxSet.coe_ofSet, upperApprox_singleton, flip_n5TolRel_eq,
      relNbh_n5TolRel_zero] at h3
    simp at h3
  · have h1 : (1 : Fin 4) ∈ (b3 : Set (Fin 4)) := by
      have h12 : (1 : Fin 4) ∈ relNbh n5TolRel 2 := by rw [relNbh_n5TolRel_two]; simp
      have hsub : relNbh n5TolRel 2 ⊆ (b3 : Set (Fin 4)) := by
        simpa [UpperApproxSet.le_iff_subset, upperApprox_singleton, flip_n5TolRel_eq] using hleB
      exact hsub h12
    rw [UpperApproxSet.coe_ofSet, upperApprox_singleton, flip_n5TolRel_eq,
      relNbh_n5TolRel_three] at h1
    simp at h1

/-- `{0, 1}` (`ofSet n5TolRel {0}`) is completely join-prime and completely join-irreducible in
`UpperApproxSet n5TolRel`. -/
theorem n5TolRel_completeSupIrred_zero :
    CompleteSupIrred (UpperApproxSet.ofSet n5TolRel ({0} : Set (Fin 4))) := by
  refine CompleteSupPrime.completeSupIrred ?_
  rw [completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore]
  refine ⟨0, mem_nbhdCore.mpr ⟨?_, fun y hy ↦ ?_⟩⟩
  · rw [flip_n5TolRel_eq, relNbh_n5TolRel_zero]; simp
  · rw [flip_n5TolRel_eq] at hy ⊢
    revert y hy
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp only [relNbh_n5TolRel_zero, relNbh_n5TolRel_one, relNbh_n5TolRel_two,
        relNbh_n5TolRel_three, mem_insert_iff, mem_singleton_iff, subset_def] <;>
      simp

/-- `{2, 3}` (`ofSet n5TolRel {3}`) is completely join-prime and completely join-irreducible in
`UpperApproxSet n5TolRel`. -/
theorem n5TolRel_completeSupIrred_three :
    CompleteSupIrred (UpperApproxSet.ofSet n5TolRel ({3} : Set (Fin 4))) := by
  refine CompleteSupPrime.completeSupIrred ?_
  rw [completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore]
  refine ⟨3, mem_nbhdCore.mpr ⟨?_, fun y hy ↦ ?_⟩⟩
  · rw [flip_n5TolRel_eq, relNbh_n5TolRel_three]; simp
  · rw [flip_n5TolRel_eq] at hy ⊢
    revert y hy
    refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp only [relNbh_n5TolRel_zero, relNbh_n5TolRel_one, relNbh_n5TolRel_two,
        relNbh_n5TolRel_three, mem_insert_iff, mem_singleton_iff, subset_def] <;>
      simp

/-- `UpperApproxSet n5TolRel` is not distributive: taking `a = {0, 1, 2}`, `b = {0, 1}`, and
`c = {2, 3}` gives `a ⊓ (b ⊔ c) = {0, 1, 2}` whereas `(a ⊓ b) ⊔ (a ⊓ c) = {0, 1}`. -/
theorem n5TolRel_not_distrib :
    ∃ a b c : UpperApproxSet n5TolRel, a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c) := by
  let a := UpperApproxSet.ofSet n5TolRel ({1} : Set (Fin 4))
  let b := UpperApproxSet.ofSet n5TolRel ({0} : Set (Fin 4))
  let c := UpperApproxSet.ofSet n5TolRel ({3} : Set (Fin 4))
  refine ⟨a, b, c, fun heq ↦ ?_⟩
  have hbc : b ⊔ c = ⊤ := by
    have hrefl := n5TolRel_refl
    apply SetLike.coe_injective
    rw [UpperApproxSet.coe_sup, UpperApproxSet.coe_top, upperApprox_univ_of_refl (R := n5TolRel)]
    have hbcoe : (b : Set (Fin 4)) = {0, 1} := by
      rw [UpperApproxSet.coe_ofSet, upperApprox_singleton, flip_n5TolRel_eq, relNbh_n5TolRel_zero]
    have hccoe : (c : Set (Fin 4)) = {2, 3} := by
      rw [UpperApproxSet.coe_ofSet, upperApprox_singleton, flip_n5TolRel_eq, relNbh_n5TolRel_three]
    rw [hbcoe, hccoe]
    refine eq_univ_of_forall (fin4_forall_iff.mpr ⟨by simp, by simp, by simp, by simp⟩)
  have hab : a ⊓ b = b := by
    refine inf_eq_right.mpr ?_
    rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet,
      upperApprox_singleton, upperApprox_singleton, flip_n5TolRel_eq,
      relNbh_n5TolRel_zero, relNbh_n5TolRel_one]
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hac : a ⊓ c = ⊥ := by
    apply SetLike.coe_injective
    rw [UpperApproxSet.coe_inf, UpperApproxSet.coe_bot]
    have hinter : ((a : Set (Fin 4)) ∩ c) = {2} := by
      rw [UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet, upperApprox_singleton,
        upperApprox_singleton, flip_n5TolRel_eq, relNbh_n5TolRel_one, relNbh_n5TolRel_three]
      ext x
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      revert x
      refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
    rw [hinter]
    have hlow : lowerApprox (flip n5TolRel) ({2} : Set (Fin 4)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      refine fin4_forall_iff.mpr ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [mem_lowerApprox, flip_n5TolRel_eq, subset_def, mem_singleton_iff, not_forall]
      · rw [relNbh_n5TolRel_zero]; exact ⟨0, by simp, by decide⟩
      · rw [relNbh_n5TolRel_one]; exact ⟨0, by simp, by decide⟩
      · rw [relNbh_n5TolRel_two]; exact ⟨1, by simp, by decide⟩
      · rw [relNbh_n5TolRel_three]; exact ⟨3, by simp, by decide⟩
    rw [hlow, upperApprox_empty]
  rw [hbc, inf_top_eq, hab, hac, sup_bot_eq] at heq
  have h2a : (2 : Fin 4) ∈ (a : Set (Fin 4)) := by
    rw [UpperApproxSet.coe_ofSet, upperApprox_singleton, flip_n5TolRel_eq, relNbh_n5TolRel_one]
    simp
  rw [heq, UpperApproxSet.coe_ofSet, upperApprox_singleton, flip_n5TolRel_eq,
    relNbh_n5TolRel_zero] at h2a
  simp at h2a

/-- `UpperApproxSet n5TolRel` admits no `CompletelyDistribLattice.MinimalAxioms` structure. -/
theorem n5TolRel_isEmpty_completelyDistribLattice :
    IsEmpty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet n5TolRel)) := by
  refine ⟨fun minAx ↦ ?_⟩
  let _ := CompletelyDistribLattice.ofMinimalAxioms minAx
  exact n5TolRel_not_completeSupPrime_one
    (CompleteSupPrime.of_completeSupIrred n5TolRel_completeSupIrred_one)

/-- Directional similarity relation on `Fin 4` with neighborhoods `0 ↦ {0, 1}`, `1 ↦ {0, 1, 2}`,
`2 ↦ {2}`, `3 ↦ {0, 2, 3}`. -/
def complDistrRel (x y : Fin 4) : Prop :=
  (x = 0 ∧ (y = 0 ∨ y = 1)) ∨ (x = 1 ∧ (y = 0 ∨ y = 1 ∨ y = 2)) ∨
    (x = 2 ∧ y = 2) ∨ (x = 3 ∧ (y = 0 ∨ y = 2 ∨ y = 3))

/-- Definitional unfolding of `RoughSet.complDistrRel`. -/
theorem complDistrRel_def (x y : Fin 4) :
    complDistrRel x y =
      ((x = 0 ∧ (y = 0 ∨ y = 1)) ∨ (x = 1 ∧ (y = 0 ∨ y = 1 ∨ y = 2)) ∨
        (x = 2 ∧ y = 2) ∨ (x = 3 ∧ (y = 0 ∨ y = 2 ∨ y = 3))) :=
  rfl

/-- Logical characterization of `RoughSet.complDistrRel`. -/
theorem complDistrRel_iff (x y : Fin 4) :
    complDistrRel x y ↔
      (x = 0 ∧ (y = 0 ∨ y = 1)) ∨ (x = 1 ∧ (y = 0 ∨ y = 1 ∨ y = 2)) ∨
        (x = 2 ∧ y = 2) ∨ (x = 3 ∧ (y = 0 ∨ y = 2 ∨ y = 3)) :=
  Iff.rfl

/-- `complDistrRel` is reflexive. -/
theorem complDistrRel_refl : Std.Refl complDistrRel where
  refl x := by
    revert x
    refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [complDistrRel]

/-- `complDistrRel` is not symmetric (`complDistrRel 1 2` holds, whereas `complDistrRel 2 1` fails).
-/
theorem complDistrRel_not_symm : ¬ Std.Symm complDistrRel := by
  intro h
  have h21 : complDistrRel 2 1 := symm_of complDistrRel (by simp [complDistrRel])
  simp [complDistrRel] at h21

/-- `complDistrRel` is not transitive (`complDistrRel 0 1` and `complDistrRel 1 2` hold, whereas
`complDistrRel 0 2` fails). -/
theorem complDistrRel_not_trans : ¬ IsTrans (Fin 4) complDistrRel := by
  intro h
  have h02 : complDistrRel 0 2 :=
    h.trans 0 1 2 (by simp [complDistrRel]) (by simp [complDistrRel])
  simp [complDistrRel] at h02

private lemma relNbh_complDistrRel_zero : relNbh complDistrRel 0 = ({0, 1} : Set (Fin 4)) := by
  ext y
  simp [mem_relNbh, complDistrRel]

private lemma relNbh_complDistrRel_one :
    relNbh complDistrRel 1 = ({0, 1, 2} : Set (Fin 4)) := by
  ext y
  simp [mem_relNbh, complDistrRel]

private lemma relNbh_complDistrRel_two : relNbh complDistrRel 2 = ({2} : Set (Fin 4)) := by
  ext y
  simp [mem_relNbh, complDistrRel]

private lemma relNbh_complDistrRel_three :
    relNbh complDistrRel 3 = ({0, 2, 3} : Set (Fin 4)) := by
  ext y
  simp [mem_relNbh, complDistrRel]

private lemma relNbh_flip_complDistrRel_zero :
    relNbh (flip complDistrRel) 0 = ({0, 1, 3} : Set (Fin 4)) := by
  ext y
  revert y
  refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [mem_relNbh, flip, complDistrRel]

private lemma relNbh_flip_complDistrRel_one :
    relNbh (flip complDistrRel) 1 = ({0, 1} : Set (Fin 4)) := by
  ext y
  revert y
  refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [mem_relNbh, flip, complDistrRel]

private lemma relNbh_flip_complDistrRel_two :
    relNbh (flip complDistrRel) 2 = ({1, 2, 3} : Set (Fin 4)) := by
  ext y
  revert y
  refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [mem_relNbh, flip, complDistrRel]

private lemma relNbh_flip_complDistrRel_three :
    relNbh (flip complDistrRel) 3 = ({3} : Set (Fin 4)) := by
  ext y
  revert y
  refine fin4_cases ?_ ?_ ?_ ?_ <;> simp [mem_relNbh, flip, complDistrRel]

private lemma mem_nbhdCore_fin4_iff {R : Fin 4 → Fin 4 → Prop} {x w : Fin 4} :
    w ∈ nbhdCore R x ↔
      w ∈ relNbh R x ∧
        (w ∈ relNbh R 0 → ∀ z : Fin 4, z ∈ relNbh R x → z ∈ relNbh R 0) ∧
        (w ∈ relNbh R 1 → ∀ z : Fin 4, z ∈ relNbh R x → z ∈ relNbh R 1) ∧
        (w ∈ relNbh R 2 → ∀ z : Fin 4, z ∈ relNbh R x → z ∈ relNbh R 2) ∧
        (w ∈ relNbh R 3 → ∀ z : Fin 4, z ∈ relNbh R x → z ∈ relNbh R 3) := by
  simp only [mem_nbhdCore, fin4_forall_iff, subset_def]

/-- Exact values of `nbhdCore complDistrRel`: `0 ↦ {1}`, `1 ↦ ∅`, `2 ↦ {2}`, `3 ↦ {3}`. -/
theorem complDistrRel_nbhdCore_eq :
    nbhdCore complDistrRel 0 = {1} ∧ nbhdCore complDistrRel 1 = ∅ ∧
      nbhdCore complDistrRel 2 = {2} ∧ nbhdCore complDistrRel 3 = {3} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext w
    rw [mem_nbhdCore_fin4_iff, relNbh_complDistrRel_zero, relNbh_complDistrRel_one,
      relNbh_complDistrRel_two, relNbh_complDistrRel_three]
    revert w
    refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
  · ext w
    rw [mem_nbhdCore_fin4_iff, relNbh_complDistrRel_zero, relNbh_complDistrRel_one,
      relNbh_complDistrRel_two, relNbh_complDistrRel_three]
    revert w
    refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
  · ext w
    rw [mem_nbhdCore_fin4_iff, relNbh_complDistrRel_zero, relNbh_complDistrRel_one,
      relNbh_complDistrRel_two, relNbh_complDistrRel_three]
    revert w
    refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
  · ext w
    rw [mem_nbhdCore_fin4_iff, relNbh_complDistrRel_zero, relNbh_complDistrRel_one,
      relNbh_complDistrRel_two, relNbh_complDistrRel_three]
    revert w
    refine fin4_cases ?_ ?_ ?_ ?_ <;> simp

/-- Exact values of `nbhdCore (flip complDistrRel)`:
`0 ↦ ∅`, `1 ↦ {0}`, `2 ↦ {2}`, `3 ↦ {3}`. -/
theorem complDistrRel_nbhdCore_flip_eq :
    nbhdCore (flip complDistrRel) 0 = ∅ ∧ nbhdCore (flip complDistrRel) 1 = {0} ∧
      nbhdCore (flip complDistrRel) 2 = {2} ∧ nbhdCore (flip complDistrRel) 3 = {3} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext w
    rw [mem_nbhdCore_fin4_iff, relNbh_flip_complDistrRel_zero, relNbh_flip_complDistrRel_one,
      relNbh_flip_complDistrRel_two, relNbh_flip_complDistrRel_three]
    revert w
    refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
  · ext w
    rw [mem_nbhdCore_fin4_iff, relNbh_flip_complDistrRel_zero, relNbh_flip_complDistrRel_one,
      relNbh_flip_complDistrRel_two, relNbh_flip_complDistrRel_three]
    revert w
    refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
  · ext w
    rw [mem_nbhdCore_fin4_iff, relNbh_flip_complDistrRel_zero, relNbh_flip_complDistrRel_one,
      relNbh_flip_complDistrRel_two, relNbh_flip_complDistrRel_three]
    revert w
    refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
  · ext w
    rw [mem_nbhdCore_fin4_iff, relNbh_flip_complDistrRel_zero, relNbh_flip_complDistrRel_one,
      relNbh_flip_complDistrRel_two, relNbh_flip_complDistrRel_three]
    revert w
    refine fin4_cases ?_ ?_ ?_ ?_ <;> simp

/-- `0 ∉ nbhdCore complDistrRel 0` even though `nbhdCore complDistrRel 0 = {1}` is nonempty. -/
theorem zero_not_mem_nbhdCore_complDistrRel : (0 : Fin 4) ∉ nbhdCore complDistrRel 0 := by
  rw [complDistrRel_nbhdCore_eq.1]
  decide

/-- `1 ∉ nbhdCore (flip complDistrRel) 1` even though `nbhdCore (flip complDistrRel) 1 = {0}`
is nonempty. -/
theorem one_not_mem_nbhdCore_flip_complDistrRel :
    (1 : Fin 4) ∉ nbhdCore (flip complDistrRel) 1 := by
  rw [complDistrRel_nbhdCore_flip_eq.2.1]
  decide

/-- Both `UpperApproxSet (flip complDistrRel)` and `UpperApproxSet complDistrRel` are
join-irreducibly spatial and completely distributive. -/
theorem complDistrRel_isSupSpatial_and_completelyDistrib :
    (Order.IsSupSpatial (UpperApproxSet (flip complDistrRel)) ∧
        Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet (flip complDistrRel)))) ∧
      (Order.IsSupSpatial (UpperApproxSet complDistrRel) ∧
        Nonempty (CompletelyDistribLattice.MinimalAxioms (UpperApproxSet complDistrRel))) := by
  have hcore := complDistrRel_nbhdCore_eq
  have hflip := complDistrRel_nbhdCore_flip_eq
  constructor
  · rw [upperApproxSet_flip_isSupSpatial_and_completelyDistrib_iff]
    refine fin4_forall_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨{0}, fun y hy ↦ ?_, by simp⟩
      rw [mem_singleton_iff.mp hy, completeSupPrime_relNbh_iff_nonempty_nbhdCore, hcore.1]
      exact singleton_nonempty 1
    · refine ⟨{0, 2}, fun y hy ↦ ?_, ?_⟩
      · rcases hy with rfl | rfl
        · rw [completeSupPrime_relNbh_iff_nonempty_nbhdCore, hcore.1]
          exact singleton_nonempty 1
        · rw [completeSupPrime_relNbh_iff_nonempty_nbhdCore, hcore.2.2.1]
          exact singleton_nonempty 2
      · rw [biUnion_pair, relNbh_complDistrRel_zero, relNbh_complDistrRel_one,
          relNbh_complDistrRel_two]
        ext z
        simp only [mem_insert_iff, mem_singleton_iff, mem_union]
        revert z
        refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
    · refine ⟨{2}, fun y hy ↦ ?_, by simp⟩
      rw [mem_singleton_iff.mp hy, completeSupPrime_relNbh_iff_nonempty_nbhdCore, hcore.2.2.1]
      exact singleton_nonempty 2
    · refine ⟨{3}, fun y hy ↦ ?_, by simp⟩
      rw [mem_singleton_iff.mp hy, completeSupPrime_relNbh_iff_nonempty_nbhdCore, hcore.2.2.2]
      exact singleton_nonempty 3
  · rw [upperApproxSet_isSupSpatial_and_completelyDistrib_iff]
    refine fin4_forall_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨{1, 3}, fun y hy ↦ ?_, ?_⟩
      · rcases hy with rfl | rfl
        · rw [completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore, hflip.2.1]
          exact singleton_nonempty 0
        · rw [completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore, hflip.2.2.2]
          exact singleton_nonempty 3
      · rw [biUnion_pair, relNbh_flip_complDistrRel_zero, relNbh_flip_complDistrRel_one,
          relNbh_flip_complDistrRel_three]
        ext z
        simp only [mem_insert_iff, mem_singleton_iff, mem_union]
        revert z
        refine fin4_cases ?_ ?_ ?_ ?_ <;> simp
    · refine ⟨{1}, fun y hy ↦ ?_, by simp⟩
      rw [mem_singleton_iff.mp hy, completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore, hflip.2.1]
      exact singleton_nonempty 0
    · refine ⟨{2}, fun y hy ↦ ?_, by simp⟩
      rw [mem_singleton_iff.mp hy, completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore, hflip.2.2.1]
      exact singleton_nonempty 2
    · refine ⟨{3}, fun y hy ↦ ?_, by simp⟩
      rw [mem_singleton_iff.mp hy, completeSupPrime_relNbh_flip_iff_nonempty_nbhdCore, hflip.2.2.2]
      exact singleton_nonempty 3

end Examples

end RoughSet

end Papers.arxiv_2412_10863

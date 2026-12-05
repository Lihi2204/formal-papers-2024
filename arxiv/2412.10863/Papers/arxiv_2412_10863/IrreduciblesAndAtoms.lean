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
public import PaperLib.Order.CompleteLattice.CompleteIrreducible
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.PNat.Defs
public import Mathlib.Order.Atoms
public import Papers.arxiv_2412_10863.RoughCompletion
import Mathlib.Data.Nat.Log
/-!
# Completely Join-Irreducible Elements and Atoms of Rough Set Completions
This module formalizes Section 3 (`\label{Sec:Irreducibles&Atoms}`) and the corresponding
introduction claim (lines 176–180) of Jouni Järvinen and Sándor Radeleczki,
*The structure of rough sets defined by reflexive relations* (`arXiv:2412.10863`), characterizing
the completely join-irreducible elements of `\wp(U)^\Up` and `\wp(U)^\UP`, the completely
join-irreducible elements and atoms of `RoughDM R`, the finite `Fin 2 × Fin 3` example, the
dyadic-congruence example with no irreducibles in `\wp(U)^\Up` (together with its source
discrepancies
witnesses), and the binary-prefix non-atomic `DM(RS)` example.

## Main declarations

- `RoughSet.exists_relNbh_of_completeSupIrred_upperApproxSet_flip`,
  `RoughSet.exists_relNbh_flip_of_completeSupIrred_upperApproxSet`,
  `RoughSet.completeSupIrred_upperApproxSet_flip_iff`,
  `RoughSet.completeSupIrred_upperApproxSet_iff`: characterization of completely join-irreducible
  elements of `UpperApproxSet (flip R)` and `UpperApproxSet R` for arbitrary binary relations.
- `RoughSet.eq_of_mem_upperApprox_singleton_of_mem_singletonSet`,
  `RoughSet.completeSupIrred_upperApproxSet_singleton_of_mem_singletonSet`,
  `RoughSet.completeSupIrred_upperApproxSet_flip_singleton_of_mem_singletonSet`: properties of
  singletons in `singletonSet R` under `[Std.Refl R]`.
- `RoughSet.completeSupIrred_roughDM_ofSet_singleton_of_not_mem_singletonSet`,
  `RoughSet.completeSupIrred_roughDM_ofSet_upperApprox_flip_singleton`,
  `RoughSet.setOf_completeSupIrred_roughDM_eq`, `RoughSet.setOf_isAtom_roughDM_eq`:
  exact characterizations of the completely join-irreducible elements and atoms of `RoughDM R`
  under `[Std.Refl R]`.
- `RoughSet.joinRSRel`, `RoughSet.joinRSMulOrderIso`, `RoughSet.rsToDM_joinRSRel_surjective`,
  `RoughSet.setOf_completeSupIrred_roughDM_joinRSRel`: the non-symmetric, non-transitive reflexive
  relation on `Fin 3` whose completion is order-isomorphic to `Fin 2 × Fin 3`.
- `RoughSet.noJoinIrredRel`, `RoughSet.relNbh_noJoinIrredRel_eq_union`,
  `RoughSet.setOf_completeSupIrred_upperApproxSet_flip_noJoinIrredRel_eq_empty`,
  `RoughSet.errata_exa_no_join_irreducibles_split_false`,
  `RoughSet.errata_intro_no_join_irreducibles_roughDM_atom`: the reflexive dyadic-congruence
  relation on `ℕ+`, its repaired neighborhood splitting, emptiness of irreducibles in
  `UpperApproxSet (flip noJoinIrredRel)`, and witnesses refuting the source splitting formula and
  the introduction claim that `DM(RS)` has no completely join-irreducible elements.
- `RoughSet.prefixRel`, `RoughSet.relNbh_prefixRel_eq_union`,
  `RoughSet.setOf_completeSupIrred_roughDM_prefixRel_eq_empty`,
  `RoughSet.setOf_isAtom_roughDM_prefixRel_eq_empty`, `RoughSet.not_isAtomic_roughDM_prefixRel`:
  the reflexive symmetric prefix relation on `List Bool` yielding a non-atomic `RoughDM prefixRel`.

## Source correspondence

- `main.tex`, Section 1 (lines 176–180) and Section 3
  (`\label{Sec:Irreducibles&Atoms}`, lines 575–1109):
  - `rem:join-irreducible_form` (lines 590–596):
    `RoughSet.exists_relNbh_of_completeSupIrred_upperApproxSet_flip`,
    `RoughSet.exists_relNbh_flip_of_completeSupIrred_upperApproxSet`.
  - `lem:irreducible` (lines 601–645): `RoughSet.completeSupIrred_upperApproxSet_flip_iff`.
  - `cor:irreducible` (lines 649–660): `RoughSet.completeSupIrred_upperApproxSet_iff`.
  - `lem:singleton_join_irr` (lines 673–696):
    `RoughSet.eq_of_mem_upperApprox_singleton_of_mem_singletonSet`,
    `RoughSet.completeSupIrred_upperApproxSet_singleton_of_mem_singletonSet`,
    `RoughSet.completeSupIrred_upperApproxSet_flip_singleton_of_mem_singletonSet`.
  - `prop:join_irred` (lines 704–759):
    `RoughSet.completeSupIrred_roughDM_ofSet_singleton_of_not_mem_singletonSet`,
    `RoughSet.completeSupIrred_roughDM_ofSet_upperApprox_flip_singleton`.
  - `thm:join_irreducibles` (lines 767–869): `RoughSet.setOf_completeSupIrred_roughDM_eq`.
  - `exa:JoinRS` (lines 879–943): `RoughSet.joinRSRel`, `RoughSet.joinRSRel_not_symm`,
    `RoughSet.joinRSRel_not_isTrans`, `RoughSet.singletonSet_joinRSRel`,
    `RoughSet.upperApprox_joinRSRel_singletons`,
    `RoughSet.setOf_completeSupIrred_upperApproxSet_joinRSRel`,
    `RoughSet.setOf_completeSupIrred_upperApproxSet_flip_joinRSRel`,
    `RoughSet.setOf_completeSupIrred_roughDM_joinRSRel`,
    `RoughSet.rsToDM_joinRSRel_surjective`, `RoughSet.joinRSMulOrderIso`.
  - `exa:no_join_irreducibles` (lines 945–996) and Section 1 (lines 176–180):
    `RoughSet.noJoinIrredRel`, `RoughSet.relNbh_noJoinIrredRel_eq_union`,
    `RoughSet.setOf_completeSupIrred_upperApproxSet_flip_noJoinIrredRel_eq_empty`,
    `RoughSet.errata_exa_no_join_irreducibles_split_false`,
    `RoughSet.errata_intro_no_join_irreducibles_roughDM_atom`.
  - `prop:atoms` (lines 1001–1100): `RoughSet.setOf_isAtom_roughDM_eq`.
  - Non-atomic `DM(RS)` (lines 1102–1108): `RoughSet.prefixRel`,
    `RoughSet.relNbh_prefixRel_eq_union`,
    `RoughSet.setOf_completeSupIrred_roughDM_prefixRel_eq_empty`,
    `RoughSet.setOf_isAtom_roughDM_prefixRel_eq_empty`,
    `RoughSet.not_isAtomic_roughDM_prefixRel`.
-/

@[expose] public section

open Function OrderDual Set

namespace Papers.arxiv_2412_10863

namespace RoughSet

section UpperApproxIrreducibles

variable {U : Type*} {R : U → U → Prop}

/-- Every completely join-irreducible element `B` of `UpperApproxSet (flip R)` is of the form
`UpperApproxSet.ofSet (flip R) {x}` for some `x : U`, with underlying set `relNbh R x`. -/
theorem exists_relNbh_of_completeSupIrred_upperApproxSet_flip {B : UpperApproxSet (flip R)}
    (hB : CompleteSupIrred B) :
    ∃ x : U, B = UpperApproxSet.ofSet (flip R) {x} ∧ (B : Set U) = relNbh R x := by
  have hsup :
      B = sSup ((fun x ↦ UpperApproxSet.ofSet (flip R) {x}) ''
        lowerApprox R (B : Set U)) := by
    rw [sSup_image]
    exact B.eq_biSup_ofSet_singleton
  rcases hB _ hsup with ⟨x, _, rfl⟩
  exact ⟨x, rfl, by rw [UpperApproxSet.coe_ofSet, upperApprox_flip_singleton]⟩

/-- Every completely join-irreducible element `B` of `UpperApproxSet R` is of the form
`UpperApproxSet.ofSet R {x}` for some `x : U`, with underlying set `relNbh (flip R) x`. -/
theorem exists_relNbh_flip_of_completeSupIrred_upperApproxSet {B : UpperApproxSet R}
    (hB : CompleteSupIrred B) :
    ∃ x : U, B = UpperApproxSet.ofSet R {x} ∧ (B : Set U) = relNbh (flip R) x :=
  exists_relNbh_of_completeSupIrred_upperApproxSet_flip (R := flip R) hB

/-- `UpperApproxSet.ofSet (flip R) X` is completely join-irreducible in `UpperApproxSet (flip R)`
if and only if `upperApprox (flip R) X = relNbh R x` for some `x : U` whose neighborhood
`relNbh R x` equals `relNbh R b` for some `b ∈ A` whenever `relNbh R x = ⋃ a ∈ A, relNbh R a`. -/
theorem completeSupIrred_upperApproxSet_flip_iff (R : U → U → Prop) (X : Set U) :
    CompleteSupIrred (UpperApproxSet.ofSet (flip R) X) ↔
      ∃ x : U, upperApprox (flip R) X = relNbh R x ∧
        ∀ A : Set U, relNbh R x = (⋃ a ∈ A, relNbh R a) →
          ∃ b ∈ A, relNbh R x = relNbh R b := by
  constructor
  · intro h
    obtain ⟨x, hxEq, hxCoe⟩ := exists_relNbh_of_completeSupIrred_upperApproxSet_flip h
    refine ⟨x, hxCoe, fun A hA ↦ ?_⟩
    have hsup :
        UpperApproxSet.ofSet (flip R) X =
          sSup ((fun a ↦ UpperApproxSet.ofSet (flip R) {a}) '' A) := by
      apply SetLike.coe_injective
      rw [hxCoe, hA, UpperApproxSet.coe_sSup, biUnion_image]
      simp only [UpperApproxSet.coe_ofSet, upperApprox_flip_singleton]
    rcases h _ hsup with ⟨b, hbA, hbEq⟩
    refine ⟨b, hbA, ?_⟩
    have hcoe := congrArg SetLike.coe hbEq
    rw [UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet, upperApprox_flip_singleton] at hcoe
    rw [hcoe, ← UpperApproxSet.coe_ofSet, hxCoe]
  · rintro ⟨x, hx, hA⟩ S hS
    let A : Set U := ⋃ B ∈ S, lowerApprox R (B : Set U)
    have hEq : relNbh R x = ⋃ a ∈ A, relNbh R a := by
      have hcoe :
          (UpperApproxSet.ofSet (flip R) X : Set U) =
            ((sSup S : UpperApproxSet (flip R)) : Set U) :=
        congrArg SetLike.coe hS
      rw [UpperApproxSet.coe_ofSet, hx, UpperApproxSet.coe_sSup] at hcoe
      have hS_eq : upperApprox (flip R) A = ⋃ B ∈ S, (B : Set U) := by
        dsimp only [A]
        rw [upperApprox_iUnion]
        refine iUnion_congr fun B ↦ ?_
        rw [upperApprox_iUnion]
        refine iUnion_congr fun _ ↦ ?_
        exact B.upperApprox_lowerApprox_flip_coe
      rw [hcoe, ← hS_eq, upperApprox_flip_eq_biUnion_relNbh]
    obtain ⟨b, hbA, hxb⟩ := hA A hEq
    rcases mem_iUnion₂.mp hbA with ⟨B, hBS, hbB⟩
    have hBx : B = UpperApproxSet.ofSet (flip R) X := by
      apply SetLike.coe_injective
      refine subset_antisymm ?_ ?_
      · have hsub : (B : Set U) ⊆ ((sSup S : UpperApproxSet (flip R)) : Set U) := by
          rw [UpperApproxSet.coe_sSup]
          exact subset_biUnion_of_mem hBS
        rwa [← hS, UpperApproxSet.coe_ofSet] at hsub
      · calc
          (UpperApproxSet.ofSet (flip R) X : Set U) = relNbh R x := by
            rw [UpperApproxSet.coe_ofSet, hx]
          _ = relNbh R b := hxb
          _ = upperApprox (flip R) {b} := (upperApprox_flip_singleton R b).symm
          _ ⊆ upperApprox (flip R) (lowerApprox R (B : Set U)) :=
            upperApprox_mono (flip R) (singleton_subset_iff.mpr hbB)
          _ = (B : Set U) := B.upperApprox_lowerApprox_flip_coe
    exact hBx ▸ hBS

/-- `UpperApproxSet.ofSet R X` is completely join-irreducible in `UpperApproxSet R` if and only
if `upperApprox R X = relNbh (flip R) x` for some `x : U` whose inverse neighborhood
`relNbh (flip R) x` equals `relNbh (flip R) b` for some `b ∈ A` whenever
`relNbh (flip R) x = ⋃ a ∈ A, relNbh (flip R) a`. -/
theorem completeSupIrred_upperApproxSet_iff (R : U → U → Prop) (X : Set U) :
    CompleteSupIrred (UpperApproxSet.ofSet R X) ↔
      ∃ x : U, upperApprox R X = relNbh (flip R) x ∧
        ∀ A : Set U, relNbh (flip R) x = (⋃ a ∈ A, relNbh (flip R) a) →
          ∃ b ∈ A, relNbh (flip R) x = relNbh (flip R) b :=
  completeSupIrred_upperApproxSet_flip_iff (flip R) X

private lemma exists_upperApproxSet_singleton_le_of_ne_bot {B : UpperApproxSet R} (hB : B ≠ ⊥) :
    ∃ z : U, UpperApproxSet.ofSet R {z} ≤ B := by
  have hZne : (lowerApprox (flip R) (B : Set U)).Nonempty := by
    by_contra hEmp
    rw [not_nonempty_iff_eq_empty] at hEmp
    have hB0 : (B : Set U) = ∅ := by
      rw [← B.upperApprox_lowerApprox_flip_coe, hEmp, upperApprox_empty]
    exact hB (SetLike.coe_injective (hB0.trans UpperApproxSet.coe_bot.symm))
  rcases hZne with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  calc
    UpperApproxSet.ofSet R {z}
        ≤ UpperApproxSet.ofSet R (lowerApprox (flip R) (B : Set U)) := by
      rw [UpperApproxSet.le_iff_subset, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet]
      exact upperApprox_mono R (singleton_subset_iff.mpr hz)
    _ = B := B.ofSet_lowerApprox_flip_coe

/-- For any binary relation `R`, if `UpperApproxSet.ofSet (flip R) {x}` is completely
join-irreducible in `UpperApproxSet (flip R)`, then `RoughDM.ofSet R (upperApprox (flip R) {x})`
is completely join-irreducible in `RoughDM R`. -/
theorem completeSupIrred_roughDM_ofSet_upperApprox_flip_singleton {x : U}
    (hirr : CompleteSupIrred (UpperApproxSet.ofSet (flip R) {x})) :
    CompleteSupIrred (RoughDM.ofSet R (upperApprox (flip R) {x})) := by
  let q := RoughDM.ofSet R (upperApprox (flip R) {x})
  have hqFstIrr : CompleteSupIrred q.fst := by
    have hIso :
        upperApproxSetFlipOrderIsoLowerApproxSet R (UpperApproxSet.ofSet (flip R) {x}) = q.fst :=
      rfl
    rw [← hIso, OrderIso.completeSupIrred_iff]
    exact hirr
  intro S hS
  change q = sSup S at hS
  have hS_fst : q.fst = sSup (RoughDM.fst '' S) := by
    rw [hS, RoughDM.fst_sSup]
  rcases hqFstIrr _ hS_fst with ⟨p, hpS, hpFst⟩
  have hp_le_q : p ≤ q := hS ▸ le_sSup hpS
  have hq_le_p_snd : q.snd ≤ p.snd := by
    rw [UpperApproxSet.le_iff_subset, RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet]
    have hcoeFst : (p.fst : Set U) = lowerApprox R (upperApprox (flip R) {x}) := by
      rw [hpFst, RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet]
    calc
      upperApprox R (upperApprox (flip R) {x})
          = upperApprox R (upperApprox (flip R) (lowerApprox R (upperApprox (flip R) {x}))) := by
        rw [upperApprox_flip_lowerApprox_upperApprox_flip]
      _ = upperApprox R (upperApprox (flip R) (p.fst : Set U)) := by rw [hcoeFst]
      _ ⊆ (p.snd : Set U) := p.upper_flip_upper_subset
  have hpEq : p = q := RoughDM.ext hpFst (le_antisymm hp_le_q.2 hq_le_p_snd)
  change q ∈ S
  exact hpEq ▸ hpS

end UpperApproxIrreducibles

section ReflexiveJoinIrreduciblesAndAtoms

section ReflHelpers

variable {U : Type*} {R : U → U → Prop} [Std.Refl R]

private lemma completeSupIrred_of_isAtom {α : Type*} [CompleteLattice α] {a : α}
    (ha : IsAtom a) : CompleteSupIrred a := by
  intro S hS
  by_contra haS
  have hle : S ⊆ {⊥} := fun b hb ↦ by
    have hlt : b < a := lt_of_le_of_ne (hS ▸ le_sSup hb) fun hba ↦ haS (hba ▸ hb)
    exact ha.2 b hlt
  have hs : sSup S ≤ ⊥ := sSup_le fun b hb ↦ (hle hb).le
  exact ha.ne_bot (le_bot_iff.mp (hS ▸ hs))

/-- For a reflexive relation `R`, every element `p : RoughDM R` satisfies `(p.fst : Set U) ⊆ p.snd`.
-/
theorem RoughDM.fst_subset_snd_of_refl (p : RoughDM R) : (p.fst : Set U) ⊆ p.snd :=
  (subset_upperApprox_flip_of_refl R _).trans
    ((subset_upperApprox_of_refl R _).trans p.upper_flip_upper_subset)

/-- For a reflexive relation `R` and `x ∉ singletonSet R`, `(RoughDM.ofSet R {x}).fst = ⊥`. -/
theorem RoughDM.fst_ofSet_singleton_of_not_mem_singletonSet {x : U} (hx : x ∉ singletonSet R) :
    (RoughDM.ofSet R {x}).fst = ⊥ := by
  apply SetLike.coe_injective
  rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, LowerApproxSet.coe_bot_of_refl]
  exact lowerApprox_singleton_of_not_mem_singletonSet hx

/-- For a reflexive relation `R` and `s ∈ singletonSet R`, `s ∈ upperApprox R {b}` forces
`b = s`. -/
theorem eq_of_mem_upperApprox_singleton_of_mem_singletonSet {s b : U}
    (hs : s ∈ singletonSet R) (hmem : s ∈ upperApprox R {b}) : b = s := by
  rw [upperApprox_singleton, mem_relNbh] at hmem
  have hb : b ∈ relNbh R s := hmem
  rw [mem_singletonSet_iff_refl.mp hs] at hb
  exact mem_singleton_iff.mp hb

/-- For a reflexive relation `R` and `s ∈ singletonSet R`, `UpperApproxSet.ofSet R {s}` is
completely join-irreducible in `UpperApproxSet R`. -/
theorem completeSupIrred_upperApproxSet_singleton_of_mem_singletonSet {s : U}
    (hs : s ∈ singletonSet R) : CompleteSupIrred (UpperApproxSet.ofSet R {s}) := by
  rw [completeSupIrred_upperApproxSet_iff]
  refine ⟨s, upperApprox_singleton R s, fun A hA ↦ ?_⟩
  have hsMem : s ∈ relNbh (flip R) s := mem_relNbh_flip_self R s
  rw [hA] at hsMem
  rcases mem_iUnion₂.mp hsMem with ⟨b, hbA, hsb⟩
  have hbs : b = s := by
    apply eq_of_mem_upperApprox_singleton_of_mem_singletonSet hs
    rw [upperApprox_singleton]
    exact hsb
  exact ⟨b, hbA, hbs ▸ rfl⟩

/-- For a reflexive relation `R` and `s ∈ singletonSet R`, `UpperApproxSet.ofSet (flip R) {s}` is
completely join-irreducible in `UpperApproxSet (flip R)` and has carrier `{s}`. -/
theorem completeSupIrred_upperApproxSet_flip_singleton_of_mem_singletonSet {s : U}
    (hs : s ∈ singletonSet R) :
    CompleteSupIrred (UpperApproxSet.ofSet (flip R) {s}) ∧
      (UpperApproxSet.ofSet (flip R) {s} : Set U) = {s} := by
  have hcoe : (UpperApproxSet.ofSet (flip R) {s} : Set U) = {s} := by
    rw [UpperApproxSet.coe_ofSet, upperApprox_flip_singleton]
    exact mem_singletonSet_iff_refl.mp hs
  refine ⟨?_, hcoe⟩
  rw [completeSupIrred_upperApproxSet_flip_iff]
  refine ⟨s, upperApprox_flip_singleton R s, fun A hA ↦ ?_⟩
  have hsing : relNbh R s = {s} := mem_singletonSet_iff_refl.mp hs
  have hsMem : s ∈ relNbh R s := mem_relNbh_self R s
  rw [hA] at hsMem
  rcases mem_iUnion₂.mp hsMem with ⟨b, hbA, hsb⟩
  have hbSub : relNbh R b ⊆ {s} := by
    rw [← hsing, hA]
    exact subset_biUnion_of_mem hbA
  have hbs : b = s := mem_singleton_iff.mp (hbSub (mem_relNbh_self R b))
  exact ⟨b, hbA, hbs ▸ rfl⟩

/-- For a reflexive relation `R`, if `x ∉ singletonSet R` and `UpperApproxSet.ofSet R {x}` is
completely join-irreducible in `UpperApproxSet R`, then `RoughDM.ofSet R {x}` is completely
join-irreducible in `RoughDM R`. -/
theorem completeSupIrred_roughDM_ofSet_singleton_of_not_mem_singletonSet {x : U}
    (hx : x ∉ singletonSet R) (hirr : CompleteSupIrred (UpperApproxSet.ofSet R {x})) :
    CompleteSupIrred (RoughDM.ofSet R {x}) := by
  intro S hS
  have hfstBot : (RoughDM.ofSet R {x}).fst = ⊥ :=
    RoughDM.fst_ofSet_singleton_of_not_mem_singletonSet hx
  have hS_fst : (⊥ : LowerApproxSet R) = sSup (RoughDM.fst '' S) := by
    rw [← hfstBot, hS, RoughDM.fst_sSup]
  have hS_snd : UpperApproxSet.ofSet R {x} = sSup (RoughDM.snd '' S) := by
    rw [← RoughDM.snd_ofSet, hS, RoughDM.snd_sSup]
  rcases hirr _ hS_snd with ⟨p, hpS, hpSnd⟩
  have hpFst : p.fst = ⊥ := le_bot_iff.mp (hS_fst ▸ le_sSup (mem_image_of_mem RoughDM.fst hpS))
  have hpEq : p = RoughDM.ofSet R {x} :=
    RoughDM.ext (hpFst.trans hfstBot.symm) hpSnd
  exact hpEq ▸ hpS

end ReflHelpers

section JoinIrreduciblesCharacterization

variable {U : Type*}

/-- For a reflexive relation `R`, the set of completely join-irreducible elements of `RoughDM R`
equals `{RoughDM.ofSet R (upperApprox (flip R) {x}) | x, CompleteSupIrred ({x}^\Up)} ∪
{RoughDM.ofSet R {x} | x, CompleteSupIrred ({x}^\UP) ∧ x ∉ singletonSet R}`. -/
theorem setOf_completeSupIrred_roughDM_eq (R : U → U → Prop) [Std.Refl R] :
    {p : RoughDM R | CompleteSupIrred p} =
      {RoughDM.ofSet R (upperApprox (flip R) {x}) | (x : U)
        (_ : CompleteSupIrred (UpperApproxSet.ofSet (flip R) {x}))} ∪
        {RoughDM.ofSet R {x} | (x : U)
          (_ : CompleteSupIrred (UpperApproxSet.ofSet R {x}) ∧ x ∉ singletonSet R)} := by
  ext p
  simp only [mem_ofPred_eq, mem_union]
  constructor
  · intro hp
    have hsup :
        p = sSup (((fun a ↦ RoughDM.ofSet R (upperApprox (flip R) {a})) '' (p.fst : Set U)) ∪
          ((fun b ↦ RoughDM.ofSet R {b}) '' lowerApprox (flip R) (p.snd : Set U))) := by
      rw [sSup_union, sSup_image, sSup_image]
      exact p.eq_biSup_of_refl
    rcases hp _ hsup with (⟨a, _, rfl⟩ | ⟨b, _, rfl⟩)
    · refine Or.inl ⟨a, ?_, rfl⟩
      rw [completeSupIrred_upperApproxSet_flip_iff]
      refine ⟨a, upperApprox_flip_singleton R a, fun C hC ↦ ?_⟩
      let S : Set (RoughDM R) := (fun c ↦ RoughDM.ofSet R (upperApprox (flip R) {c})) '' C
      have hpS : RoughDM.ofSet R (upperApprox (flip R) {a}) = sSup S := by
        apply RoughDM.ext
        · apply SetLike.coe_injective
          rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.fst_sSup,
            LowerApproxSet.coe_sSup, ← image_comp, biUnion_image]
          simp only [comp_apply, RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet]
          have hUp :
              upperApprox (flip R) (⋃ c ∈ C, lowerApprox R (upperApprox (flip R) {c})) =
                upperApprox (flip R) {a} := by
            rw [upperApprox_iUnion]
            simp_rw [upperApprox_iUnion, upperApprox_flip_lowerApprox_upperApprox_flip,
              upperApprox_flip_singleton, ← hC]
          rw [hUp]
        · apply SetLike.coe_injective
          rw [RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet, RoughDM.snd_sSup,
            UpperApproxSet.coe_sSup, ← image_comp, biUnion_image]
          simp only [comp_apply, RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet]
          have hBi :
              (⋃ c ∈ C, upperApprox R (upperApprox (flip R) {c})) =
                upperApprox R (upperApprox (flip R) {a}) := by
            calc
              (⋃ c ∈ C, upperApprox R (upperApprox (flip R) {c}))
                  = ⋃ c ∈ C, upperApprox R (relNbh R c) := by
                simp_rw [upperApprox_flip_singleton]
              _ = upperApprox R (⋃ c ∈ C, relNbh R c) := by
                simp_rw [← upperApprox_iUnion]
              _ = upperApprox R (upperApprox (flip R) {a}) := by
                rw [← hC, upperApprox_flip_singleton]
          rw [hBi]
      rcases hp S hpS with ⟨c, hcC, hcEq⟩
      refine ⟨c, hcC, ?_⟩
      have hfst := congrArg (fun q : RoughDM R ↦ (q.fst : Set U)) hcEq
      rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.fst_ofSet,
        LowerApproxSet.coe_ofSet] at hfst
      have hUp := congrArg (upperApprox (flip R)) hfst
      rw [upperApprox_flip_lowerApprox_upperApprox_flip,
        upperApprox_flip_lowerApprox_upperApprox_flip, upperApprox_flip_singleton,
        upperApprox_flip_singleton] at hUp
      exact hUp.symm
    · by_cases hbs : b ∈ singletonSet R
      · refine Or.inl ⟨b, ?_, ?_⟩
        · exact (completeSupIrred_upperApproxSet_flip_singleton_of_mem_singletonSet hbs).1
        · rw [upperApprox_flip_singleton, mem_singletonSet_iff_refl.mp hbs]
      · refine Or.inr ⟨b, ⟨?_, hbs⟩, rfl⟩
        rw [completeSupIrred_upperApproxSet_iff]
        refine ⟨b, upperApprox_singleton R b, fun D hD ↦ ?_⟩
        have hDnot : ∀ d ∈ D, d ∉ singletonSet R := by
          intro d hdD hds
          have hmem : d ∈ relNbh (flip R) b := by
            rw [hD]
            exact mem_iUnion₂.mpr ⟨d, hdD, mem_relNbh_flip_self R d⟩
          have hbd : b ∈ relNbh R d := hmem
          rw [mem_singletonSet_iff_refl.mp hds] at hbd
          exact hbs (mem_singleton_iff.mp hbd ▸ hds)
        let S : Set (RoughDM R) := (fun d ↦ RoughDM.ofSet R {d}) '' D
        have hpS : RoughDM.ofSet R {b} = sSup S := by
          apply RoughDM.ext
          · apply SetLike.coe_injective
            rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.fst_sSup,
              LowerApproxSet.coe_sSup, lowerApprox_singleton_of_not_mem_singletonSet hbs,
              ← image_comp, biUnion_image]
            simp only [comp_apply, RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet]
            have hEmpty : (⋃ d ∈ D, lowerApprox R {d}) = ∅ := by
              rw [eq_empty_iff_forall_notMem]
              intro y hy
              rcases mem_iUnion₂.mp hy with ⟨d, hdD, hyd⟩
              rw [lowerApprox_singleton_of_not_mem_singletonSet (hDnot d hdD)] at hyd
              exact hyd
            rw [hEmpty, upperApprox_empty, lowerApprox_empty_of_refl]
          · apply SetLike.coe_injective
            rw [RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet, RoughDM.snd_sSup,
              UpperApproxSet.coe_sSup, ← image_comp, biUnion_image]
            simp only [comp_apply, RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet,
              upperApprox_singleton]
            exact hD
        rcases hp S hpS with ⟨d, hdD, hdEq⟩
        refine ⟨d, hdD, ?_⟩
        have hsnd := congrArg (fun q : RoughDM R ↦ (q.snd : Set U)) hdEq
        rw [RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet, RoughDM.snd_ofSet,
          UpperApproxSet.coe_ofSet, upperApprox_singleton, upperApprox_singleton] at hsnd
        exact hsnd.symm
  · rintro (⟨x, hx, rfl⟩ | ⟨x, ⟨hx, hns⟩, rfl⟩)
    · exact completeSupIrred_roughDM_ofSet_upperApprox_flip_singleton hx
    · exact completeSupIrred_roughDM_ofSet_singleton_of_not_mem_singletonSet hns hx

private lemma exists_not_mem_singletonSet_lt_of_lt {R : U → U → Prop} [Std.Refl R] {x : U}
    {C : UpperApproxSet R} (hCbot : ⊥ < C) (hCx : C < UpperApproxSet.ofSet R {x}) :
    ∃ z : U, z ∉ singletonSet R ∧ UpperApproxSet.ofSet R {z} < UpperApproxSet.ofSet R {x} := by
  obtain ⟨z, hzC⟩ := exists_upperApproxSet_singleton_le_of_ne_bot hCbot.ne'
  have hzx : UpperApproxSet.ofSet R {z} < UpperApproxSet.ofSet R {x} := hzC.trans_lt hCx
  have hzns : z ∉ singletonSet R := by
    intro hzs
    have hzSelf : z ∈ (UpperApproxSet.ofSet R {z} : Set U) := by
      rw [UpperApproxSet.coe_ofSet, upperApprox_singleton]; exact mem_relNbh_flip_self R z
    have hzMem : z ∈ (UpperApproxSet.ofSet R {x} : Set U) := hzx.le hzSelf
    rw [UpperApproxSet.coe_ofSet] at hzMem
    have hxz := eq_of_mem_upperApprox_singleton_of_mem_singletonSet hzs hzMem
    subst hxz
    exact lt_irrefl _ hzx
  exact ⟨z, hzns, hzx⟩

private lemma roughDM_ofSet_singleton_ne_bot {R : U → U → Prop} [Std.Refl R] (x : U) :
    RoughDM.ofSet R {x} ≠ ⊥ := by
  intro hbot
  have hmem : x ∈ ((⊥ : RoughDM R).snd : Set U) := by
    rw [← hbot, RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet]
    exact subset_upperApprox_of_refl R {x} (mem_singleton x)
  rw [RoughDM.snd_bot, UpperApproxSet.coe_bot] at hmem
  exact hmem

private lemma isAtom_upperApproxSet_of_atom_roughDM_ofSet {R : U → U → Prop} [Std.Refl R] {x : U}
    (hp : IsAtom (RoughDM.ofSet R {x})) : IsAtom (UpperApproxSet.ofSet R {x}) := by
  refine ⟨fun hbot ↦ ?_, fun C hCx ↦ ?_⟩
  · have hmem : x ∈ ((⊥ : UpperApproxSet R) : Set U) := by
      rw [← hbot, UpperApproxSet.coe_ofSet]
      exact subset_upperApprox_of_refl R {x} (mem_singleton x)
    rw [UpperApproxSet.coe_bot] at hmem
    exact hmem
  · by_contra hCbot
    obtain ⟨z, hzns, hzx⟩ :=
      exists_not_mem_singletonSet_lt_of_lt (bot_lt_iff_ne_bot.mpr hCbot) hCx
    let q := RoughDM.ofSet R {z}
    have hqlt : q < RoughDM.ofSet R {x} := by
      refine lt_of_le_of_ne ⟨?_, hzx.le⟩ fun hEq ↦ hzx.ne (congrArg RoughDM.snd hEq)
      rw [LowerApproxSet.le_iff_subset, RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet,
        lowerApprox_singleton_of_not_mem_singletonSet hzns]
      exact empty_subset _
    exact roughDM_ofSet_singleton_ne_bot z (hp.2 q hqlt)

/-- For a reflexive relation `R`, the set of atoms of `RoughDM R` equals
`{RoughDM.ofSet R {x} | x, IsAtom (UpperApproxSet.ofSet R {x})}`. -/
theorem setOf_isAtom_roughDM_eq (R : U → U → Prop) [Std.Refl R] :
    {p : RoughDM R | IsAtom p} =
      {RoughDM.ofSet R {x} | (x : U) (_ : IsAtom (UpperApproxSet.ofSet R {x}))} := by
  ext p
  simp only [mem_ofPred_eq]
  constructor
  · intro hp
    have hpIrr : CompleteSupIrred p := completeSupIrred_of_isAtom hp
    have hpMem : p ∈ {q : RoughDM R | CompleteSupIrred q} := hpIrr
    rw [setOf_completeSupIrred_roughDM_eq] at hpMem
    rcases hpMem with (⟨x, _, rfl⟩ | ⟨x, ⟨_, _⟩, rfl⟩)
    · have hxs : x ∈ singletonSet R := by
        by_contra hns
        let q := RoughDM.ofSet R {x}
        have hqle : q ≤ RoughDM.ofSet R (upperApprox (flip R) {x}) :=
          RoughDM.ofSet_mono R (subset_upperApprox_flip_of_refl R {x})
        have hqne : q ≠ RoughDM.ofSet R (upperApprox (flip R) {x}) := by
          intro hEq
          have hfst := congrArg (fun r : RoughDM R ↦ (r.fst : Set U)) hEq
          rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.fst_ofSet,
            LowerApproxSet.coe_ofSet, lowerApprox_singleton_of_not_mem_singletonSet hns] at hfst
          have hxMem : x ∈ (∅ : Set U) :=
            hfst ▸ subset_lowerApprox_upperApprox_flip R {x} (mem_singleton x)
          exact hxMem
        exact roughDM_ofSet_singleton_ne_bot x (hp.2 q (lt_of_le_of_ne hqle hqne))
      have hsing : upperApprox (flip R) {x} = {x} := by
        rw [upperApprox_flip_singleton]
        exact mem_singletonSet_iff_refl.mp hxs
      rw [hsing] at hp ⊢
      exact ⟨x, isAtom_upperApproxSet_of_atom_roughDM_ofSet hp, rfl⟩
    · exact ⟨x, isAtom_upperApproxSet_of_atom_roughDM_ofSet hp, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [isAtom_iff_le_of_ge]
    refine ⟨fun hbot ↦ hx.ne_bot (congrArg RoughDM.snd hbot), fun q hqneBot hqle ↦ ?_⟩
    have hqSndNeBot : q.snd ≠ ⊥ := by
      intro hbot
      have hfst : q.fst = ⊥ := by
        apply SetLike.coe_injective
        rw [LowerApproxSet.coe_bot_of_refl]
        have hsub := q.fst_subset_snd_of_refl
        rw [hbot, UpperApproxSet.coe_bot] at hsub
        exact subset_antisymm hsub (empty_subset _)
      exact hqneBot (RoughDM.ext hfst hbot)
    have hqSnd : q.snd = UpperApproxSet.ofSet R {x} := (hx.le_iff_eq hqSndNeBot).mp hqle.2
    have hqFst : q.fst = (RoughDM.ofSet R {x}).fst := by
      by_cases hxs : x ∈ singletonSet R
      · apply SetLike.coe_injective
        refine subset_antisymm hqle.1 ?_
        rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet,
          lowerApprox_singleton_of_mem_singletonSet hxs, singleton_subset_iff]
        have hxSnd : x ∈ (q.snd : Set U) ∩ singletonSet R := by
          refine ⟨?_, hxs⟩
          rw [hqSnd, UpperApproxSet.coe_ofSet]
          exact subset_upperApprox_of_refl R {x} (mem_singleton x)
        rw [← q.inter_singletonSet_eq] at hxSnd
        exact hxSnd.1
      · have hbot := RoughDM.fst_ofSet_singleton_of_not_mem_singletonSet hxs
        rw [hbot]
        exact le_bot_iff.mp (hbot ▸ hqle.1)
    exact (RoughDM.le_iff (RoughDM.ofSet R {x}) q).mpr ⟨hqFst.symm.le, hqSnd.symm.le⟩

end JoinIrreduciblesCharacterization

end ReflexiveJoinIrreduciblesAndAtoms

section ExampleJoinRS

/-- The non-symmetric, non-transitive reflexive relation on `Fin 3` (`0, 1, 2` representing
`1, 2, 3`) whose rough set completion is order-isomorphic to `Fin 2 × Fin 3`. -/
def joinRSRel (x y : Fin 3) : Prop :=
  (x = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ (y = 0 ∨ y = 2))

/-- Definitional unfolding of `RoughSet.joinRSRel`. -/
theorem joinRSRel_def (x y : Fin 3) :
    joinRSRel x y = ((x = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ (y = 0 ∨ y = 2))) :=
  rfl

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (x : Fin 2) : P x := by
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (x : Fin 3) :
    P x := by
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

private lemma fin3_eq (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 :=
  fin3_cases (P := fun y ↦ y = 0 ∨ y = 1 ∨ y = 2)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) x

/-- `RoughSet.joinRSRel` is reflexive. -/
instance : Std.Refl joinRSRel where
  refl x := by
    rw [joinRSRel_def]
    rcases fin3_eq x with rfl | rfl | rfl <;> simp

private lemma relNbh_joinRSRel_zero : relNbh joinRSRel 0 = univ := by
  ext y; simp [mem_relNbh, joinRSRel_def]

private lemma relNbh_joinRSRel_one : relNbh joinRSRel 1 = {1} := by
  ext y; simp [mem_relNbh, joinRSRel_def]

private lemma relNbh_joinRSRel_two : relNbh joinRSRel 2 = {0, 2} := by
  ext y; simp [mem_relNbh, joinRSRel_def]

private lemma relNbh_flip_joinRSRel_zero : relNbh (flip joinRSRel) 0 = {0, 2} := by
  ext y; simp only [mem_relNbh, flip, joinRSRel_def, mem_insert_iff, mem_singleton_iff]
  revert y; refine fin3_cases ?_ ?_ ?_ <;> decide

private lemma relNbh_flip_joinRSRel_one : relNbh (flip joinRSRel) 1 = {0, 1} := by
  ext y; simp only [mem_relNbh, flip, joinRSRel_def, mem_insert_iff, mem_singleton_iff]
  revert y; refine fin3_cases ?_ ?_ ?_ <;> decide

private lemma relNbh_flip_joinRSRel_two : relNbh (flip joinRSRel) 2 = {0, 2} := by
  ext y; simp only [mem_relNbh, flip, joinRSRel_def, mem_insert_iff, mem_singleton_iff]
  revert y; refine fin3_cases ?_ ?_ ?_ <;> decide

/-- `RoughSet.joinRSRel` is not symmetric. -/
theorem joinRSRel_not_symm : ¬Std.Symm joinRSRel := by
  intro h
  have h10 : joinRSRel 1 0 := symm_of joinRSRel (by simp [joinRSRel_def])
  simp [joinRSRel_def] at h10

/-- `RoughSet.joinRSRel` is not transitive. -/
theorem joinRSRel_not_isTrans : ¬IsTrans (Fin 3) joinRSRel := by
  intro h
  have h21 : joinRSRel 2 1 :=
    h.trans 2 0 1 (by simp [joinRSRel_def]) (by simp [joinRSRel_def])
  simp [joinRSRel_def] at h21

/-- The singleton locus of `RoughSet.joinRSRel` is `{1}`. -/
theorem singletonSet_joinRSRel : singletonSet joinRSRel = {1} := by
  ext x
  rw [mem_singletonSet_iff_refl]
  rcases fin3_eq x with rfl | rfl | rfl
  · rw [relNbh_joinRSRel_zero]
    exact iff_of_false
      (fun h ↦ by have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ mem_univ 1; simp at h1)
      (by decide)
  · rw [relNbh_joinRSRel_one]; exact iff_of_true rfl rfl
  · rw [relNbh_joinRSRel_two]
    exact iff_of_false
      (fun h ↦ by have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := h ▸ Or.inl rfl; simp at h0)
      (by decide)

/-- The singleton `joinRSRel`-upper approximations are `{0, 2}`, `{0, 1}`, and `{0, 2}`. -/
theorem upperApprox_joinRSRel_singletons :
    upperApprox joinRSRel {0} = {0, 2} ∧
      upperApprox joinRSRel {1} = {0, 1} ∧
      upperApprox joinRSRel {2} = {0, 2} := by
  simp only [upperApprox_singleton]
  exact ⟨relNbh_flip_joinRSRel_zero, relNbh_flip_joinRSRel_one, relNbh_flip_joinRSRel_two⟩

private lemma biUnion_fin3 (S : Set (Fin 3)) (f : Fin 3 → Set (Fin 3)) :
    (⋃ x ∈ S, f x) =
      (⋃ (_ : (0 : Fin 3) ∈ S), f 0) ∪ (⋃ (_ : (1 : Fin 3) ∈ S), f 1) ∪
        (⋃ (_ : (2 : Fin 3) ∈ S), f 2) := by
  ext y
  simp only [mem_iUnion, exists_prop, mem_union]
  constructor
  · rintro ⟨x, hx, hy⟩
    revert x
    refine fin3_cases ?_ ?_ ?_
    · intro hx hy; left; left; exact ⟨hx, hy⟩
    · intro hx hy; left; right; exact ⟨hx, hy⟩
    · intro hx hy; right; exact ⟨hx, hy⟩
  · rintro ((⟨h0, hy⟩ | ⟨h1, hy⟩) | ⟨h2, hy⟩)
    · exact ⟨0, h0, hy⟩
    · exact ⟨1, h1, hy⟩
    · exact ⟨2, h2, hy⟩

private lemma fin3_univ_of {S : Set (Fin 3)} (h0 : (0 : Fin 3) ∈ S) (h1 : (1 : Fin 3) ∈ S)
    (h2 : (2 : Fin 3) ∈ S) : S = univ :=
  eq_univ_of_forall (fin3_cases h0 h1 h2)

private lemma upperApproxSet_joinRSRel_cases (B : UpperApproxSet joinRSRel) :
    (B : Set (Fin 3)) = ∅ ∨ (B : Set (Fin 3)) = {0, 1} ∨
      (B : Set (Fin 3)) = {0, 2} ∨ (B : Set (Fin 3)) = univ := by
  let X := lowerApprox (flip joinRSRel) (B : Set (Fin 3))
  have hB : (B : Set (Fin 3)) = ⋃ x ∈ X, relNbh (flip joinRSRel) x := by
    dsimp only [X]
    simpa [upperApprox_eq_biUnion_relNbh_flip] using B.upperApprox_lowerApprox_flip_coe.symm
  rw [hB, biUnion_fin3, relNbh_flip_joinRSRel_zero, relNbh_flip_joinRSRel_one,
    relNbh_flip_joinRSRel_two]
  by_cases h1 : (1 : Fin 3) ∈ X <;> by_cases h02 : (0 : Fin 3) ∈ X ∨ (2 : Fin 3) ∈ X
  · rcases h02 with h0 | h2
    · exact Or.inr (Or.inr (Or.inr (fin3_univ_of
        (by simp [h1]) (by simp [h1]) (by simp [h0]))))
    · exact Or.inr (Or.inr (Or.inr (fin3_univ_of
        (by simp [h1]) (by simp [h1]) (by simp [h2]))))
  · rcases not_or.mp h02 with ⟨h0, h2⟩; simp [h1, h0, h2]
  · rcases h02 with h0 | h2
    · refine Or.inr (Or.inr (Or.inl ?_))
      simp only [h1, h0, iUnion_true, iUnion_false, union_empty]
      ext y; rcases fin3_eq y with rfl | rfl | rfl <;> simp
    · simp [h1, h2]
  · rcases not_or.mp h02 with ⟨h0, h2⟩; simp [h1, h0, h2]

private lemma upperApproxSet_flip_joinRSRel_cases (B : UpperApproxSet (flip joinRSRel)) :
    (B : Set (Fin 3)) = ∅ ∨ (B : Set (Fin 3)) = {1} ∨
      (B : Set (Fin 3)) = {0, 2} ∨ (B : Set (Fin 3)) = univ := by
  let X := lowerApprox joinRSRel (B : Set (Fin 3))
  have hB : (B : Set (Fin 3)) = ⋃ x ∈ X, relNbh joinRSRel x := by
    dsimp only [X]
    simpa [upperApprox_flip_eq_biUnion_relNbh] using B.upperApprox_lowerApprox_flip_coe.symm
  rw [hB, biUnion_fin3, relNbh_joinRSRel_zero, relNbh_joinRSRel_one, relNbh_joinRSRel_two]
  by_cases h0 : (0 : Fin 3) ∈ X
  · exact Or.inr (Or.inr (Or.inr (fin3_univ_of (by simp [h0]) (by simp [h0]) (by simp [h0]))))
  · by_cases h1 : (1 : Fin 3) ∈ X <;> by_cases h2 : (2 : Fin 3) ∈ X
    · exact Or.inr (Or.inr (Or.inr (fin3_univ_of
        (by simp [h2]) (by simp [h1]) (by simp [h2]))))
    · simp [h0, h1, h2]
    · simp [h0, h1, h2]
    · simp [h0, h1, h2]

private lemma lowerApprox_joinRSRel_zero_two :
    lowerApprox joinRSRel ({0, 2} : Set (Fin 3)) = {2} := by
  ext y; simp only [mem_lowerApprox, subset_def, mem_insert_iff, mem_singleton_iff]
  rcases fin3_eq y with rfl | rfl | rfl
  · rw [relNbh_joinRSRel_zero]
    exact iff_of_false (fun h ↦ by have h1 := h 1 trivial; simp at h1) (by decide)
  · rw [relNbh_joinRSRel_one]
    exact iff_of_false (fun h ↦ by have h1 := h 1 rfl; simp at h1) (by decide)
  · rw [relNbh_joinRSRel_two]; exact iff_of_true (fun _ hy ↦ hy) rfl

private lemma lowerApprox_joinRSRel_zero_one :
    lowerApprox joinRSRel ({0, 1} : Set (Fin 3)) = {1} := by
  ext y; simp only [mem_lowerApprox, subset_def, mem_insert_iff, mem_singleton_iff]
  rcases fin3_eq y with rfl | rfl | rfl
  · rw [relNbh_joinRSRel_zero]
    exact iff_of_false (fun h ↦ by have h2 := h 2 trivial; simp at h2) (by decide)
  · rw [relNbh_joinRSRel_one]; exact iff_of_true (fun _ hy ↦ Or.inr hy) rfl
  · rw [relNbh_joinRSRel_two]
    exact iff_of_false (fun h ↦ by have h2 := h 2 (Or.inr rfl); simp at h2) (by decide)

private lemma lowerApprox_joinRSRel_one :
    lowerApprox joinRSRel ({1} : Set (Fin 3)) = {1} := by
  have h1s : (1 : Fin 3) ∈ singletonSet joinRSRel := by rw [singletonSet_joinRSRel]; rfl
  exact lowerApprox_singleton_of_mem_singletonSet h1s

private lemma lowerApproxSet_joinRSRel_cases (A : LowerApproxSet joinRSRel) :
    (A : Set (Fin 3)) = ∅ ∨ (A : Set (Fin 3)) = {1} ∨
      (A : Set (Fin 3)) = {2} ∨ (A : Set (Fin 3)) = univ := by
  let B : UpperApproxSet (flip joinRSRel) :=
    (upperApproxSetFlipOrderIsoLowerApproxSet joinRSRel).symm A
  have hA : (A : Set (Fin 3)) = lowerApprox joinRSRel (B : Set (Fin 3)) := by
    rw [← A.lowerApprox_upperApprox_flip_coe]; rfl
  rcases upperApproxSet_flip_joinRSRel_cases B with hB | hB | hB | hB
  · left; rw [hA, hB, lowerApprox_empty_of_refl]
  · right; left; rw [hA, hB, lowerApprox_joinRSRel_one]
  · right; right; left; rw [hA, hB, lowerApprox_joinRSRel_zero_two]
  · right; right; right; rw [hA, hB, lowerApprox_univ]

/-- The completely join-irreducible elements of `UpperApproxSet joinRSRel` are `{0, 1}` and
`{0, 2}`. -/
theorem setOf_completeSupIrred_upperApproxSet_joinRSRel :
    {B : UpperApproxSet joinRSRel | CompleteSupIrred B} =
      {UpperApproxSet.ofSet joinRSRel {1}, UpperApproxSet.ofSet joinRSRel {0}} := by
  have hirr1 : CompleteSupIrred (UpperApproxSet.ofSet joinRSRel {1}) := by
    rw [completeSupIrred_upperApproxSet_iff]
    refine ⟨1, upperApprox_singleton joinRSRel 1, fun A hA ↦ ?_⟩
    have h1 : (1 : Fin 3) ∈ relNbh (flip joinRSRel) 1 := mem_relNbh_flip_self joinRSRel 1
    rw [hA] at h1
    rcases mem_iUnion₂.mp h1 with ⟨b, hbA, h1b⟩
    refine ⟨b, hbA, ?_⟩
    rcases fin3_eq b with rfl | rfl | rfl
    · simp [relNbh_flip_joinRSRel_zero] at h1b
    · rfl
    · simp [relNbh_flip_joinRSRel_two] at h1b
  have hirr0 : CompleteSupIrred (UpperApproxSet.ofSet joinRSRel {0}) := by
    rw [completeSupIrred_upperApproxSet_iff]
    refine ⟨0, upperApprox_singleton joinRSRel 0, fun A hA ↦ ?_⟩
    have h2 : (2 : Fin 3) ∈ relNbh (flip joinRSRel) 0 := by
      rw [relNbh_flip_joinRSRel_zero]; simp
    rw [hA] at h2
    rcases mem_iUnion₂.mp h2 with ⟨b, hbA, h2b⟩
    refine ⟨b, hbA, ?_⟩
    rcases fin3_eq b with rfl | rfl | rfl
    · rfl
    · simp [relNbh_flip_joinRSRel_one] at h2b
    · rw [relNbh_flip_joinRSRel_zero, relNbh_flip_joinRSRel_two]
  ext B
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hB
    rcases upperApproxSet_joinRSRel_cases B with h0 | h1 | h2 | huniv
    · exfalso; exact hB.ne_bot (SetLike.coe_injective (h0.trans UpperApproxSet.coe_bot.symm))
    · left; apply SetLike.coe_injective
      rw [h1, UpperApproxSet.coe_ofSet, upperApprox_singleton, relNbh_flip_joinRSRel_one]
    · right; apply SetLike.coe_injective
      rw [h2, UpperApproxSet.coe_ofSet, upperApprox_singleton, relNbh_flip_joinRSRel_zero]
    · exfalso
      have hsup :
          UpperApproxSet.ofSet joinRSRel {1} ⊔ UpperApproxSet.ofSet joinRSRel {0} = B := by
        apply SetLike.coe_injective
        rw [huniv, UpperApproxSet.coe_sup, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet,
          upperApprox_singleton, upperApprox_singleton, relNbh_flip_joinRSRel_one,
          relNbh_flip_joinRSRel_zero]
        exact fin3_univ_of (by simp) (by simp) (by simp)
      rcases hB.supIrred.2 hsup with hEq | hEq
      · have hcoe := congrArg SetLike.coe hEq
        rw [huniv, UpperApproxSet.coe_ofSet, upperApprox_singleton,
          relNbh_flip_joinRSRel_one] at hcoe
        have h2mem : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hcoe.symm ▸ mem_univ 2
        simp at h2mem
      · have hcoe := congrArg SetLike.coe hEq
        rw [huniv, UpperApproxSet.coe_ofSet, upperApprox_singleton,
          relNbh_flip_joinRSRel_zero] at hcoe
        have h1mem : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := hcoe.symm ▸ mem_univ 1
        simp at h1mem
  · rintro (rfl | rfl)
    · exact hirr1
    · exact hirr0

/-- The completely join-irreducible elements of `UpperApproxSet (flip joinRSRel)` are `{1}` and
`{0, 2}`. -/
theorem setOf_completeSupIrred_upperApproxSet_flip_joinRSRel :
    {B : UpperApproxSet (flip joinRSRel) | CompleteSupIrred B} =
      {UpperApproxSet.ofSet (flip joinRSRel) {1},
        UpperApproxSet.ofSet (flip joinRSRel) {2}} := by
  have hirr1 : CompleteSupIrred (UpperApproxSet.ofSet (flip joinRSRel) {1}) := by
    have h1s : (1 : Fin 3) ∈ singletonSet joinRSRel := by rw [singletonSet_joinRSRel]; rfl
    exact (completeSupIrred_upperApproxSet_flip_singleton_of_mem_singletonSet h1s).1
  have hirr2 : CompleteSupIrred (UpperApproxSet.ofSet (flip joinRSRel) {2}) := by
    rw [completeSupIrred_upperApproxSet_flip_iff]
    refine ⟨2, upperApprox_flip_singleton joinRSRel 2, fun A hA ↦ ?_⟩
    have h0 : (0 : Fin 3) ∈ relNbh joinRSRel 2 := by rw [relNbh_joinRSRel_two]; simp
    rw [hA] at h0
    rcases mem_iUnion₂.mp h0 with ⟨b, hbA, h0b⟩
    refine ⟨b, hbA, ?_⟩
    rcases fin3_eq b with rfl | rfl | rfl
    · have h1mem : (1 : Fin 3) ∈ relNbh joinRSRel 2 := by
        rw [hA]
        exact mem_iUnion₂.mpr ⟨0, hbA, by rw [relNbh_joinRSRel_zero]; trivial⟩
      rw [relNbh_joinRSRel_two] at h1mem
      simp at h1mem
    · simp [relNbh_joinRSRel_one] at h0b
    · rfl
  ext B
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hB
    rcases upperApproxSet_flip_joinRSRel_cases B with h0 | h1 | h2 | huniv
    · exfalso; exact hB.ne_bot (SetLike.coe_injective (h0.trans UpperApproxSet.coe_bot.symm))
    · left; apply SetLike.coe_injective
      rw [h1, UpperApproxSet.coe_ofSet, upperApprox_flip_singleton, relNbh_joinRSRel_one]
    · right; apply SetLike.coe_injective
      rw [h2, UpperApproxSet.coe_ofSet, upperApprox_flip_singleton, relNbh_joinRSRel_two]
    · exfalso
      have hsup :
          UpperApproxSet.ofSet (flip joinRSRel) {1} ⊔
            UpperApproxSet.ofSet (flip joinRSRel) {2} = B := by
        apply SetLike.coe_injective
        rw [huniv, UpperApproxSet.coe_sup, UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet,
          upperApprox_flip_singleton, upperApprox_flip_singleton, relNbh_joinRSRel_one,
          relNbh_joinRSRel_two]
        exact fin3_univ_of (by simp) (by simp) (by simp)
      rcases hB.supIrred.2 hsup with hEq | hEq
      · have hcoe := congrArg SetLike.coe hEq
        rw [huniv, UpperApproxSet.coe_ofSet, upperApprox_flip_singleton,
          relNbh_joinRSRel_one] at hcoe
        have h0mem : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := hcoe.symm ▸ mem_univ 0
        simp at h0mem
      · have hcoe := congrArg SetLike.coe hEq
        rw [huniv, UpperApproxSet.coe_ofSet, upperApprox_flip_singleton,
          relNbh_joinRSRel_two] at hcoe
        have h1mem : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := hcoe.symm ▸ mem_univ 1
        simp at h1mem
  · rintro (rfl | rfl)
    · exact hirr1
    · exact hirr2

/-- The completely join-irreducible elements of `RoughDM joinRSRel` are `({1}, {0, 1})`,
`({2}, {0, 2})`, and `(∅, {0, 2})`. -/
theorem setOf_completeSupIrred_roughDM_joinRSRel :
    {p : RoughDM joinRSRel | CompleteSupIrred p} =
      {RoughDM.ofSet joinRSRel {1}, RoughDM.ofSet joinRSRel {0, 2},
        RoughDM.ofSet joinRSRel {0}} := by
  rw [setOf_completeSupIrred_roughDM_eq]
  have h1s : (1 : Fin 3) ∈ singletonSet joinRSRel := by rw [singletonSet_joinRSRel]; rfl
  have h0ns : (0 : Fin 3) ∉ singletonSet joinRSRel := by rw [singletonSet_joinRSRel]; simp
  have h2ns : (2 : Fin 3) ∉ singletonSet joinRSRel := by rw [singletonSet_joinRSRel]; simp
  have h2eq :
      RoughDM.ofSet joinRSRel (upperApprox (flip joinRSRel) {2}) =
        RoughDM.ofSet joinRSRel {0, 2} := by
    rw [upperApprox_flip_singleton, relNbh_joinRSRel_two]
  have h1eq :
      RoughDM.ofSet joinRSRel (upperApprox (flip joinRSRel) {1}) =
        RoughDM.ofSet joinRSRel {1} := by
    rw [upperApprox_flip_singleton, relNbh_joinRSRel_one]
  have h02eq : RoughDM.ofSet joinRSRel {2} = RoughDM.ofSet joinRSRel {0} := by
    apply RoughDM.ext <;> apply SetLike.coe_injective
    · rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.fst_ofSet,
        LowerApproxSet.coe_ofSet, lowerApprox_singleton_of_not_mem_singletonSet h2ns,
        lowerApprox_singleton_of_not_mem_singletonSet h0ns]
    · rw [RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet, RoughDM.snd_ofSet,
        UpperApproxSet.coe_ofSet, upperApprox_singleton, upperApprox_singleton,
        relNbh_flip_joinRSRel_two, relNbh_flip_joinRSRel_zero]
  ext p
  simp only [mem_union, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, ⟨_, hns⟩, rfl⟩)
    · have hx' : UpperApproxSet.ofSet (flip joinRSRel) {x} ∈
          {B : UpperApproxSet (flip joinRSRel) | CompleteSupIrred B} := hx
      rw [setOf_completeSupIrred_upperApproxSet_flip_joinRSRel] at hx'
      rcases hx' with hx1 | hx2
      · left
        have hx1coe := congrArg SetLike.coe hx1
        simp only [UpperApproxSet.coe_ofSet] at hx1coe
        rw [hx1coe, upperApprox_flip_singleton, relNbh_joinRSRel_one]
      · right; left
        have hx2coe := congrArg SetLike.coe hx2
        simp only [UpperApproxSet.coe_ofSet] at hx2coe
        rw [hx2coe, upperApprox_flip_singleton, relNbh_joinRSRel_two]
    · right; right
      rcases fin3_eq x with rfl | rfl | rfl
      · rfl
      · exact False.elim (hns h1s)
      · exact h02eq
  · rintro (rfl | rfl | rfl)
    · refine Or.inl ⟨1, ?_, h1eq⟩
      exact (show UpperApproxSet.ofSet (flip joinRSRel) {1} ∈
          {B : UpperApproxSet (flip joinRSRel) | CompleteSupIrred B} by
        rw [setOf_completeSupIrred_upperApproxSet_flip_joinRSRel]; simp)
    · refine Or.inl ⟨2, ?_, h2eq⟩
      exact (show UpperApproxSet.ofSet (flip joinRSRel) {2} ∈
          {B : UpperApproxSet (flip joinRSRel) | CompleteSupIrred B} by
        rw [setOf_completeSupIrred_upperApproxSet_flip_joinRSRel]; simp)
    · refine Or.inr ⟨0, ⟨?_, h0ns⟩, rfl⟩
      exact (show UpperApproxSet.ofSet joinRSRel {0} ∈
          {B : UpperApproxSet joinRSRel | CompleteSupIrred B} by
        rw [setOf_completeSupIrred_upperApproxSet_joinRSRel]; simp)

/-- Explicit coordinate pairs of the three completely join-irreducible elements in
`RoughDM joinRSRel`: `({1}, {0, 1})`, `({2}, {0, 2})`, and `(∅, {0, 2})`. -/
theorem roughDM_joinRSRel_irred_coords :
    (((RoughDM.ofSet joinRSRel {1}).fst : Set (Fin 3)),
        ((RoughDM.ofSet joinRSRel {1}).snd : Set (Fin 3))) = ({1}, {0, 1}) ∧
      (((RoughDM.ofSet joinRSRel {0, 2}).fst : Set (Fin 3)),
        ((RoughDM.ofSet joinRSRel {0, 2}).snd : Set (Fin 3))) = ({2}, {0, 2}) ∧
      (((RoughDM.ofSet joinRSRel {0}).fst : Set (Fin 3)),
        ((RoughDM.ofSet joinRSRel {0}).snd : Set (Fin 3))) = (∅, {0, 2}) := by
  have h1s : (1 : Fin 3) ∈ singletonSet joinRSRel := by rw [singletonSet_joinRSRel]; rfl
  have h0ns : (0 : Fin 3) ∉ singletonSet joinRSRel := by rw [singletonSet_joinRSRel]; simp
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet,
      lowerApprox_singleton_of_mem_singletonSet h1s]
  · rw [RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet, upperApprox_singleton,
      relNbh_flip_joinRSRel_one]
  · rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, lowerApprox_joinRSRel_zero_two]
  · rw [RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet, upperApprox_eq_biUnion_relNbh_flip]
    ext y; revert y; refine fin3_cases ?_ ?_ ?_ <;>
      simp [relNbh_flip_joinRSRel_zero, relNbh_flip_joinRSRel_two]
  · rw [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet,
      lowerApprox_singleton_of_not_mem_singletonSet h0ns]
  · rw [RoughDM.snd_ofSet, UpperApproxSet.coe_ofSet, upperApprox_singleton,
      relNbh_flip_joinRSRel_zero]

private lemma joinRS_eval_fst_snd (p : RoughDM joinRSRel) :
    ((1 : Fin 3) ∈ (p.fst : Set (Fin 3)) ↔ (1 : Fin 3) ∈ (p.snd : Set (Fin 3))) ∧
      ((2 : Fin 3) ∈ (p.fst : Set (Fin 3)) → (2 : Fin 3) ∈ (p.snd : Set (Fin 3))) := by
  refine ⟨?_, fun h2 ↦ p.fst_subset_snd_of_refl h2⟩
  have h1s : (1 : Fin 3) ∈ singletonSet joinRSRel := by rw [singletonSet_joinRSRel]; rfl
  have h := congrArg (fun S : Set (Fin 3) ↦ (1 : Fin 3) ∈ S) p.inter_singletonSet_eq
  simpa [mem_inter_iff, h1s] using h

private lemma joinRS_of_fst_snd (p : RoughDM joinRSRel) {X : Set (Fin 3)}
    (hf : (p.fst : Set (Fin 3)) = lowerApprox joinRSRel X)
    (hs : (p.snd : Set (Fin 3)) = upperApprox joinRSRel X) :
    p = RoughDM.ofSet joinRSRel X :=
  RoughDM.ext (SetLike.coe_injective hf) (SetLike.coe_injective hs)

private lemma joinRS_roughDM_cases (p : RoughDM joinRSRel) :
    p = RoughDM.ofSet joinRSRel ∅ ∨ p = RoughDM.ofSet joinRSRel {1} ∨
      p = RoughDM.ofSet joinRSRel {0} ∨ p = RoughDM.ofSet joinRSRel {0, 2} ∨
      p = RoughDM.ofSet joinRSRel {0, 1} ∨ p = RoughDM.ofSet joinRSRel univ := by
  have h1 := (joinRS_eval_fst_snd p).1
  have h2 := (joinRS_eval_fst_snd p).2
  have h0ns : (0 : Fin 3) ∉ singletonSet joinRSRel := by rw [singletonSet_joinRSRel]; simp
  rcases lowerApproxSet_joinRSRel_cases p.fst with hf | hf | hf | hf <;>
    rcases upperApproxSet_joinRSRel_cases p.snd with hs | hs | hs | hs <;>
    (rw [hf, hs] at h1; simp at h1) <;>
    (rw [hf, hs] at h2; simp at h2)
  · exact Or.inl (joinRS_of_fst_snd p (hf.trans (lowerApprox_empty_of_refl joinRSRel).symm)
      (hs.trans (upperApprox_empty joinRSRel).symm))
  · exact Or.inr (Or.inr (Or.inl (joinRS_of_fst_snd p
      (hf.trans (lowerApprox_singleton_of_not_mem_singletonSet h0ns).symm)
      (hs.trans ((upperApprox_singleton joinRSRel 0).trans relNbh_flip_joinRSRel_zero).symm))))
  · exact Or.inr (Or.inl (joinRS_of_fst_snd p (hf.trans lowerApprox_joinRSRel_one.symm)
      (hs.trans ((upperApprox_singleton joinRSRel 1).trans relNbh_flip_joinRSRel_one).symm)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (joinRS_of_fst_snd p
      (hf.trans lowerApprox_joinRSRel_zero_one.symm) (hs.trans ?_))))))
    rw [upperApprox_eq_biUnion_relNbh_flip]
    exact (fin3_univ_of
      (mem_iUnion₂.mpr ⟨(0 : Fin 3), Or.inl rfl, by rw [relNbh_flip_joinRSRel_zero]; simp⟩)
      (mem_iUnion₂.mpr ⟨(1 : Fin 3), Or.inr rfl, by rw [relNbh_flip_joinRSRel_one]; simp⟩)
      (mem_iUnion₂.mpr ⟨(0 : Fin 3), Or.inl rfl,
        by rw [relNbh_flip_joinRSRel_zero]; simp⟩)).symm
  · refine Or.inr (Or.inr (Or.inr (Or.inl (joinRS_of_fst_snd p
      (hf.trans lowerApprox_joinRSRel_zero_two.symm) (hs.trans ?_)))))
    rw [upperApprox_eq_biUnion_relNbh_flip]
    ext y; rcases fin3_eq y with rfl | rfl | rfl <;>
      simp [relNbh_flip_joinRSRel_zero, relNbh_flip_joinRSRel_two]
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (joinRS_of_fst_snd p
      (hf.trans (lowerApprox_univ joinRSRel).symm)
      (hs.trans (upperApprox_univ_of_refl joinRSRel).symm))))))

private lemma joinRS_01_mem_facts :
    ((1 : Fin 3) ∈ lowerApprox joinRSRel ({0, 1} : Set (Fin 3))) ∧
      ((2 : Fin 3) ∉ lowerApprox joinRSRel ({0, 1} : Set (Fin 3))) ∧
      ((2 : Fin 3) ∈ upperApprox joinRSRel ({0, 1} : Set (Fin 3))) ∧
      (({1} : Set (Fin 3)) ∪ {0} = {0, 1}) ∧ (({1} : Set (Fin 3)) ∪ {0, 2} = univ) := by
  refine ⟨by rw [mem_lowerApprox, relNbh_joinRSRel_one]; simp, ?_, ?_, ?_,
    fin3_univ_of (by simp) (by simp) (by simp)⟩
  · rw [mem_lowerApprox, relNbh_joinRSRel_two]; intro h; have h2 := h (Or.inr rfl); simp at h2
  · rw [upperApprox_eq_biUnion_relNbh_flip]
    exact mem_iUnion₂.mpr ⟨(0 : Fin 3), Or.inl rfl, by rw [relNbh_flip_joinRSRel_zero]; simp⟩
  · ext y; rcases fin3_eq y with rfl | rfl | rfl <;> simp

private lemma joinRS_toProd_ofSet (p : RoughDM joinRSRel) :
    let f : RoughDM joinRSRel → Fin 2 × Fin 3 := fun q ↦
      (@ite (Fin 2) ((1 : Fin 3) ∈ (q.fst : Set (Fin 3))) (Classical.propDecidable _) 1 0,
        @ite (Fin 3) ((2 : Fin 3) ∈ (q.fst : Set (Fin 3))) (Classical.propDecidable _) 2
          (@ite (Fin 3) ((2 : Fin 3) ∈ (q.snd : Set (Fin 3))) (Classical.propDecidable _) 1 0))
    let g : Fin 2 × Fin 3 → RoughDM joinRSRel := fun x ↦
      RoughDM.ofSet joinRSRel
        ((if x.1 = 1 then {1} else ∅) ∪ (if x.2 = 1 then {0} else if x.2 = 2 then {0, 2} else ∅))
    g (f p) = p := by
  classical
  have h0ns : (0 : Fin 3) ∉ singletonSet joinRSRel := by rw [singletonSet_joinRSRel]; simp
  obtain ⟨h1m01, h2m01, h2s01, h01, huniv⟩ := joinRS_01_mem_facts
  rcases joinRS_roughDM_cases p with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.snd_ofSet,
      UpperApproxSet.coe_ofSet, lowerApprox_empty_of_refl, upperApprox_empty]
  · simp [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.snd_ofSet,
      UpperApproxSet.coe_ofSet, lowerApprox_joinRSRel_one, upperApprox_singleton,
      relNbh_flip_joinRSRel_one]
  · simp [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.snd_ofSet,
      UpperApproxSet.coe_ofSet, lowerApprox_singleton_of_not_mem_singletonSet h0ns,
      upperApprox_singleton, relNbh_flip_joinRSRel_zero]
  · simp [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, lowerApprox_joinRSRel_zero_two]
  · simp [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.snd_ofSet,
      UpperApproxSet.coe_ofSet, h1m01, h2m01, h2s01, h01]
  · simp [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, lowerApprox_univ, huniv]

private lemma joinRS_inv_mono :
    Monotone (fun x : Fin 2 × Fin 3 ↦
      RoughDM.ofSet joinRSRel
        ((if x.1 = 1 then ({1} : Set (Fin 3)) else ∅) ∪
          (if x.2 = 1 then ({0} : Set (Fin 3)) else if x.2 = 2 then {0, 2} else ∅))) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
  refine RoughDM.ofSet_mono joinRSRel (union_subset_union ?_ ?_)
  · revert a₁ a₂
    refine fin2_cases (fin2_cases ?_ ?_) (fin2_cases ?_ ?_) <;> intro h <;> simp at h ⊢
  · revert b₁ b₂
    refine fin3_cases (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_) (fin3_cases ?_ ?_ ?_) <;>
      intro h <;> simp at h ⊢

/-- Explicit order isomorphism `RoughDM joinRSRel ≃o Fin 2 × Fin 3`. -/
noncomputable def joinRSMulOrderIso : RoughDM joinRSRel ≃o Fin 2 × Fin 3 where
  toFun p :=
    (@ite (Fin 2) ((1 : Fin 3) ∈ (p.fst : Set (Fin 3))) (Classical.propDecidable _) 1 0,
      @ite (Fin 3) ((2 : Fin 3) ∈ (p.fst : Set (Fin 3))) (Classical.propDecidable _) 2
        (@ite (Fin 3) ((2 : Fin 3) ∈ (p.snd : Set (Fin 3))) (Classical.propDecidable _) 1 0))
  invFun x :=
    RoughDM.ofSet joinRSRel
      ((if x.1 = 1 then {1} else ∅) ∪
        (if x.2 = 1 then {0} else if x.2 = 2 then {0, 2} else ∅))
  left_inv p := by exact joinRS_toProd_ofSet p
  right_inv x := by
    classical
    rcases x with ⟨a, b⟩
    have h0ns : (0 : Fin 3) ∉ singletonSet joinRSRel := by rw [singletonSet_joinRSRel]; simp
    obtain ⟨h1m, h2m, h2s, h01, huniv⟩ := joinRS_01_mem_facts
    revert a b
    refine fin2_cases ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_
    · simp [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.snd_ofSet,
        UpperApproxSet.coe_ofSet, lowerApprox_empty_of_refl, upperApprox_empty]
    · simp [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.snd_ofSet,
        UpperApproxSet.coe_ofSet, lowerApprox_singleton_of_not_mem_singletonSet h0ns,
        upperApprox_singleton, relNbh_flip_joinRSRel_zero]
    · have h2m2 : (2 : Fin 3) ∈ lowerApprox joinRSRel ({0, 2} : Set (Fin 3)) := by
        rw [lowerApprox_joinRSRel_zero_two]; rfl
      have h1m2 : (1 : Fin 3) ∉ lowerApprox joinRSRel ({0, 2} : Set (Fin 3)) := by
        rw [lowerApprox_joinRSRel_zero_two]; decide
      simp [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, h1m2, h2m2]
    · simp [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.snd_ofSet,
        UpperApproxSet.coe_ofSet, lowerApprox_joinRSRel_one, upperApprox_singleton,
        relNbh_flip_joinRSRel_one]
    · simp only [↓reduceIte, Prod.mk.injEq]
      rw [h01, RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, RoughDM.snd_ofSet,
        UpperApproxSet.coe_ofSet]
      simp [h1m, h2m, h2s]
    · simp [RoughDM.fst_ofSet, LowerApproxSet.coe_ofSet, huniv, lowerApprox_univ]
  map_rel_iff' {p q} := by
    classical
    have hMonoTo : ∀ {p q : RoughDM joinRSRel}, p ≤ q →
        (@ite (Fin 2) ((1 : Fin 3) ∈ (p.fst : Set (Fin 3))) (Classical.propDecidable _) 1 0,
          @ite (Fin 3) ((2 : Fin 3) ∈ (p.fst : Set (Fin 3))) (Classical.propDecidable _) 2
            (@ite (Fin 3) ((2 : Fin 3) ∈ (p.snd : Set (Fin 3))) (Classical.propDecidable _) 1 0)) ≤
        (@ite (Fin 2) ((1 : Fin 3) ∈ (q.fst : Set (Fin 3))) (Classical.propDecidable _) 1 0,
          @ite (Fin 3) ((2 : Fin 3) ∈ (q.fst : Set (Fin 3))) (Classical.propDecidable _) 2
            (@ite (Fin 3) ((2 : Fin 3) ∈ (q.snd : Set (Fin 3)))
              (Classical.propDecidable _) 1 0)) := by
      intro p q hpq
      rw [RoughDM.le_iff_coe] at hpq
      refine ⟨?_, ?_⟩
      · by_cases h1p : (1 : Fin 3) ∈ (p.fst : Set (Fin 3)) <;> simp [h1p, (fun h ↦ hpq.1 h)]
      · by_cases h2p : (2 : Fin 3) ∈ (p.fst : Set (Fin 3))
        · simp [h2p, hpq.1 h2p]
        · by_cases h2ps : (2 : Fin 3) ∈ (p.snd : Set (Fin 3))
          · by_cases h2q : (2 : Fin 3) ∈ (q.fst : Set (Fin 3)) <;>
              simp [h2p, h2ps, h2q, hpq.2 h2ps]
          · simp [h2p, h2ps]
    refine ⟨fun h ↦ ?_, hMonoTo⟩
    change
      (@ite (Fin 2) ((1 : Fin 3) ∈ (p.fst : Set (Fin 3))) (Classical.propDecidable _) 1 0,
        @ite (Fin 3) ((2 : Fin 3) ∈ (p.fst : Set (Fin 3))) (Classical.propDecidable _) 2
          (@ite (Fin 3) ((2 : Fin 3) ∈ (p.snd : Set (Fin 3))) (Classical.propDecidable _) 1 0)) ≤
      (@ite (Fin 2) ((1 : Fin 3) ∈ (q.fst : Set (Fin 3))) (Classical.propDecidable _) 1 0,
        @ite (Fin 3) ((2 : Fin 3) ∈ (q.fst : Set (Fin 3))) (Classical.propDecidable _) 2
          (@ite (Fin 3) ((2 : Fin 3) ∈ (q.snd : Set (Fin 3)))
            (Classical.propDecidable _) 1 0)) at h
    have h1 := joinRS_inv_mono h
    have hp := joinRS_toProd_ofSet p
    have hq := joinRS_toProd_ofSet q
    dsimp only at h1 hp hq
    rw [hp, hq] at h1
    exact h1

/-- Explicit forward evaluation of `RoughSet.joinRSMulOrderIso`. -/
@[simp]
theorem joinRSMulOrderIso_apply (p : RoughDM joinRSRel) :
    joinRSMulOrderIso p =
      (@ite (Fin 2) ((1 : Fin 3) ∈ (p.fst : Set (Fin 3))) (Classical.propDecidable _) 1 0,
        @ite (Fin 3) ((2 : Fin 3) ∈ (p.fst : Set (Fin 3))) (Classical.propDecidable _) 2
          (@ite (Fin 3) ((2 : Fin 3) ∈ (p.snd : Set (Fin 3))) (Classical.propDecidable _) 1 0)) :=
  rfl

/-- Explicit inverse evaluation of `RoughSet.joinRSMulOrderIso`. -/
@[simp]
theorem joinRSMulOrderIso_symm_apply (x : Fin 2 × Fin 3) :
    joinRSMulOrderIso.symm x =
      RoughDM.ofSet joinRSRel
        ((if x.1 = 1 then {1} else ∅) ∪
          (if x.2 = 1 then {0} else if x.2 = 2 then {0, 2} else ∅)) :=
  rfl

/-- The canonical embedding `rsToDM joinRSRel : RoughSet joinRSRel ↪o RoughDM joinRSRel` is
surjective. -/
theorem rsToDM_joinRSRel_surjective : Surjective (rsToDM joinRSRel) := by
  intro p
  rcases joinRS_roughDM_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨RoughSet.ofSet joinRSRel _, rfl⟩

end ExampleJoinRS

section ExampleNoJoinIrreducibles

/-- The dyadic-congruence reflexive relation on `ℕ+`: `m` is related to `n` iff
`n ≡ m [MOD 2 ^ Nat.log2 m]`. -/
def noJoinIrredRel (m n : ℕ+) : Prop :=
  n.1 ≡ m.1 [MOD 2 ^ Nat.log2 m.1]

/-- Definitional unfolding of `RoughSet.noJoinIrredRel`. -/
theorem noJoinIrredRel_def (m n : ℕ+) :
    noJoinIrredRel m n = (n.1 ≡ m.1 [MOD 2 ^ Nat.log2 m.1]) :=
  rfl

/-- `RoughSet.noJoinIrredRel` is reflexive. -/
instance : Std.Refl noJoinIrredRel where
  refl _ := Nat.ModEq.rfl

private lemma log2_add_mul_pow_log2 (n : ℕ+) {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    Nat.log2 (n.1 + c * 2 ^ Nat.log2 n.1) = Nat.log2 n.1 + 1 := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have h1 : 2 ^ Nat.log 2 n.1 ≤ n.1 := Nat.pow_log_le_self 2 n.ne_zero
  have h2 : n.1 < 2 ^ (Nat.log 2 n.1 + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n.1
  have hc1' : 2 ^ Nat.log 2 n.1 ≤ c * 2 ^ Nat.log 2 n.1 := by
    simpa using Nat.mul_le_mul_right (2 ^ Nat.log 2 n.1) hc1
  have hc2' : c * 2 ^ Nat.log 2 n.1 ≤ 2 * 2 ^ Nat.log 2 n.1 :=
    Nat.mul_le_mul_right (2 ^ Nat.log 2 n.1) hc2
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [Nat.pow_succ]; omega
  · rw [Nat.pow_succ, Nat.pow_succ] at *; omega

/-- Repaired neighborhood splitting for `noJoinIrredRel`: with `k = 2 ^ Nat.log2 n.1`, `R(n)`
splits strictly into `R(n + k)` and `R(n + 2k)`. -/
theorem relNbh_noJoinIrredRel_eq_union (n : ℕ+) :
    let k := 2 ^ Nat.log2 n.1
    let n₁ : ℕ+ := ⟨n.1 + k, Nat.add_pos_left n.pos k⟩
    let n₂ : ℕ+ := ⟨n.1 + 2 * k, Nat.add_pos_left n.pos (2 * k)⟩
    relNbh noJoinIrredRel n = relNbh noJoinIrredRel n₁ ∪ relNbh noJoinIrredRel n₂ ∧
      relNbh noJoinIrredRel n ≠ relNbh noJoinIrredRel n₁ ∧
      relNbh noJoinIrredRel n ≠ relNbh noJoinIrredRel n₂ := by
  intro k n₁ n₂
  have hkpos : 0 < k := Nat.pow_pos (by decide)
  have hlog1 : 2 ^ Nat.log2 n₁.1 = 2 * k := by
    dsimp only [n₁, k]
    rw [← Nat.one_mul (2 ^ Nat.log2 n.1), log2_add_mul_pow_log2 n le_rfl (by decide),
      Nat.pow_succ', Nat.one_mul]
  have hlog2 : 2 ^ Nat.log2 n₂.1 = 2 * k := by
    change 2 ^ Nat.log2 (n.1 + 2 * 2 ^ Nat.log2 n.1) = 2 * 2 ^ Nat.log2 n.1
    rw [log2_add_mul_pow_log2 n (by decide) le_rfl, Nat.pow_succ']
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [mem_relNbh, mem_union, noJoinIrredRel_def, hlog1, hlog2]
    change x.1 ≡ n.1 [MOD k] ↔ x.1 ≡ n.1 + k [MOD 2 * k] ∨ x.1 ≡ n.1 + 2 * k [MOD 2 * k]
    constructor
    · intro h
      have hdvd : (k : ℤ) ∣ (n.1 : ℤ) - x.1 := Nat.modEq_iff_dvd.mp h
      let q : ℤ := ((n.1 : ℤ) - x.1) / k
      have hmul : (n.1 : ℤ) - x.1 = k * q := (Int.mul_ediv_cancel' hdvd).symm
      rcases (show q % 2 = 0 ∨ q % 2 = 1 by omega) with hq | hq
      · right; rw [Nat.modEq_iff_dvd]; refine ⟨q / 2 + 1, ?_⟩
        rw [show q = 2 * (q / 2) by omega] at hmul
        have hmul2 : (n.1 : ℤ) - x.1 = (2 * (k : ℤ)) * (q / 2) := by
          rw [hmul, Int.mul_left_comm, ← Int.mul_assoc]
        push_cast; rw [show ((n.1 : ℤ) + 2 * k) - x.1 = ((n.1 : ℤ) - x.1) + 2 * k by omega,
          hmul2, Int.mul_add, Int.mul_one]
      · left; rw [Nat.modEq_iff_dvd]; refine ⟨q / 2 + 1, ?_⟩
        rw [show q = 2 * (q / 2) + 1 by omega, Int.mul_add, Int.mul_one, Int.mul_left_comm,
          ← Int.mul_assoc] at hmul
        push_cast; rw [show ((n.1 : ℤ) + k) - x.1 = ((n.1 : ℤ) - x.1) + k by omega, hmul,
          Int.add_assoc, ← Int.two_mul, Int.mul_add, Int.mul_one]
    · rintro (h | h)
      · exact (h.of_dvd (dvd_mul_left k 2)).trans (by simp [Nat.ModEq])
      · refine (h.of_dvd (dvd_mul_left k 2)).trans ?_; rw [Nat.mul_comm 2 k]; simp [Nat.ModEq]
  · intro heq
    have hn : n ∈ relNbh noJoinIrredRel n := mem_relNbh_self noJoinIrredRel n
    rw [heq, mem_relNbh, noJoinIrredRel_def, hlog1] at hn
    have h0k : 0 ≡ k [MOD 2 * k] :=
      (show n.1 + 0 ≡ n.1 + k [MOD 2 * k] from hn).add_left_cancel' n.1
    have hle := Nat.le_of_dvd hkpos (Nat.modEq_zero_iff_dvd.mp h0k.symm); omega
  · intro heq
    have hn1 : n₁ ∈ relNbh noJoinIrredRel n := by
      rw [mem_relNbh, noJoinIrredRel_def]; change n.1 + k ≡ n.1 [MOD k]; simp [Nat.ModEq]
    rw [heq, mem_relNbh, noJoinIrredRel_def, hlog2] at hn1
    have hk2k : k ≡ 2 * k [MOD 2 * k] :=
      (show n.1 + k ≡ n.1 + 2 * k [MOD 2 * k] from hn1).add_left_cancel' n.1
    have hle := Nat.le_of_dvd hkpos
      (Nat.modEq_zero_iff_dvd.mp (hk2k.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))); omega

/-- `UpperApproxSet (flip noJoinIrredRel)` has no completely join-irreducible elements. -/
theorem setOf_completeSupIrred_upperApproxSet_flip_noJoinIrredRel_eq_empty :
    {B : UpperApproxSet (flip noJoinIrredRel) | CompleteSupIrred B} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro B hB
  have hB' : CompleteSupIrred B := hB
  obtain ⟨n, hn, _⟩ := exists_relNbh_of_completeSupIrred_upperApproxSet_flip hB'
  rw [hn, completeSupIrred_upperApproxSet_flip_iff] at hB'
  obtain ⟨m, _, hmSplit⟩ := hB'
  let k := 2 ^ Nat.log2 m.1
  let m₁ : ℕ+ := ⟨m.1 + k, Nat.add_pos_left m.pos k⟩
  let m₂ : ℕ+ := ⟨m.1 + 2 * k, Nat.add_pos_left m.pos (2 * k)⟩
  obtain ⟨hEq, hne1, hne2⟩ := relNbh_noJoinIrredRel_eq_union m
  have hU : relNbh noJoinIrredRel m = ⋃ a ∈ ({m₁, m₂} : Set ℕ+), relNbh noJoinIrredRel a := by
    rw [hEq]; ext y
    simp only [mem_union, mem_iUnion, mem_insert_iff, mem_singleton_iff, exists_prop]
    exact ⟨by rintro (h | h); exacts [⟨m₁, Or.inl rfl, h⟩, ⟨m₂, Or.inr rfl, h⟩],
      by rintro ⟨b, rfl | rfl, hb⟩; exacts [Or.inl hb, Or.inr hb]⟩
  obtain ⟨b, hb, hmb⟩ := hmSplit {m₁, m₂} hU
  rcases hb with rfl | rfl <;> exact absurd hmb (by first | exact hne1 | exact hne2)

/-- Counterexample refuting the splitting formulas `R(n) = R(2n) ∪ R(2n+2)` (`n` even) and
`R(n) = R(2n-1) ∪ R(2n+1)` (`n` odd) for `noJoinIrredRel`: `R(4) ≠ R(8) ∪ R(10)` and
`R(5) ≠ R(9) ∪ R(11)`. -/
theorem errata_exa_no_join_irreducibles_split_false :
    relNbh noJoinIrredRel 4 ≠ relNbh noJoinIrredRel 8 ∪ relNbh noJoinIrredRel 10 ∧
      relNbh noJoinIrredRel 5 ≠ relNbh noJoinIrredRel 9 ∪ relNbh noJoinIrredRel 11 := by
  refine ⟨fun h4 ↦ ?_, fun h5 ↦ ?_⟩
  · have h10 : (10 : ℕ+) ∈ relNbh noJoinIrredRel 8 ∪ relNbh noJoinIrredRel 10 :=
      Or.inr (mem_relNbh_self noJoinIrredRel 10)
    rw [← h4, mem_relNbh, noJoinIrredRel_def] at h10; revert h10; decide
  · have h11 : (11 : ℕ+) ∈ relNbh noJoinIrredRel 9 ∪ relNbh noJoinIrredRel 11 :=
      Or.inr (mem_relNbh_self noJoinIrredRel 11)
    rw [← h5, mem_relNbh, noJoinIrredRel_def] at h11; revert h11; decide

/-- For `noJoinIrredRel`, `UpperApproxSet.ofSet noJoinIrredRel {1}` is an atom in
`UpperApproxSet noJoinIrredRel`. -/
theorem isAtom_upperApproxSet_noJoinIrredRel_singleton_one :
    IsAtom (UpperApproxSet.ofSet noJoinIrredRel {1}) := by
  refine ⟨fun hbot ↦ ?_, fun B hBlt ↦ ?_⟩
  · have h1 : (1 : ℕ+) ∈ ((⊥ : UpperApproxSet noJoinIrredRel) : Set ℕ+) := by
      rw [← hbot, UpperApproxSet.coe_ofSet]
      exact subset_upperApprox_of_refl noJoinIrredRel {1} (mem_singleton 1)
    rw [UpperApproxSet.coe_bot] at h1; exact h1
  · by_contra hBneBot
    obtain ⟨x, hxLeB⟩ := exists_upperApproxSet_singleton_le_of_ne_bot hBneBot
    have hxLe := hxLeB.trans_lt hBlt
    by_cases hx1 : x = 1
    · subst hx1; exact lt_irrefl _ hxLe
    · have hxGt1 : 1 < x.1 := lt_of_le_of_ne x.pos (fun h ↦ hx1 (PNat.eq h.symm))
      let e := Nat.log2 x.1 + 1
      let p := 2 ^ e
      have hxp : x.1 < p := by
        dsimp only [p, e]
        rw [Nat.log2_eq_log_two]
        exact Nat.lt_pow_succ_log_self Nat.one_lt_two x.1
      have hlogm : Nat.log2 (p + x.1) = e := by
        rw [Nat.log2_eq_log_two]
        exact Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right p x.1)
          (by rw [Nat.pow_succ]; exact (Nat.add_lt_add_left hxp p).trans_eq (Nat.mul_two p).symm)
      let m : ℕ+ := ⟨p + x.1, Nat.add_pos_left (Nat.pow_pos (by decide)) x.1⟩
      have hmInX : m ∈ (UpperApproxSet.ofSet noJoinIrredRel {x} : Set ℕ+) := by
        rw [UpperApproxSet.coe_ofSet, upperApprox_singleton, mem_relNbh]
        change noJoinIrredRel m x
        rw [noJoinIrredRel_def, show Nat.log2 m.1 = e from hlogm]
        change x.1 ≡ p + x.1 [MOD p]; simp [Nat.ModEq]
      have hmIn1 : m ∈ (UpperApproxSet.ofSet noJoinIrredRel {1} : Set ℕ+) := hxLe.le hmInX
      rw [UpperApproxSet.coe_ofSet, upperApprox_singleton, mem_relNbh] at hmIn1
      change noJoinIrredRel m 1 at hmIn1
      rw [noJoinIrredRel_def, show Nat.log2 m.1 = e from hlogm] at hmIn1
      change (1 : ℕ) ≡ p + x.1 [MOD p] at hmIn1
      have hmod : (1 : ℕ) % p = x.1 % p := by simpa [Nat.ModEq] using hmIn1
      rw [Nat.mod_eq_of_lt (hxGt1.trans hxp), Nat.mod_eq_of_lt hxp] at hmod
      exact hx1 (PNat.eq hmod.symm)

/-- Counterexample showing that `RoughDM noJoinIrredRel` still has an atom and completely
join-irreducible element `RoughDM.ofSet noJoinIrredRel {1}`. -/
theorem errata_intro_no_join_irreducibles_roughDM_atom :
    IsAtom (RoughDM.ofSet noJoinIrredRel {1}) ∧
      CompleteSupIrred (RoughDM.ofSet noJoinIrredRel {1}) ∧
      {p : RoughDM noJoinIrredRel | CompleteSupIrred p}.Nonempty := by
  have hatom : IsAtom (RoughDM.ofSet noJoinIrredRel {1}) := by
    have hmem :
        RoughDM.ofSet noJoinIrredRel {1} ∈
          {RoughDM.ofSet noJoinIrredRel {x} | (x : ℕ+)
            (_ : IsAtom (UpperApproxSet.ofSet noJoinIrredRel {x}))} :=
      ⟨1, isAtom_upperApproxSet_noJoinIrredRel_singleton_one, rfl⟩
    rw [← setOf_isAtom_roughDM_eq] at hmem; exact hmem
  have hirr : CompleteSupIrred (RoughDM.ofSet noJoinIrredRel {1}) :=
    completeSupIrred_of_isAtom hatom
  exact ⟨hatom, hirr, ⟨RoughDM.ofSet noJoinIrredRel {1}, hirr⟩⟩

end ExampleNoJoinIrreducibles

section NonAtomicExample

/-- The reflexive symmetric prefix relation on `List Bool`: `x` and `y` are related iff one is a
prefix of the other. -/
def prefixRel (x y : List Bool) : Prop :=
  x <+: y ∨ y <+: x

/-- Definitional unfolding of `RoughSet.prefixRel`. -/
theorem prefixRel_def (x y : List Bool) : prefixRel x y = (x <+: y ∨ y <+: x) :=
  rfl

/-- `RoughSet.prefixRel` is reflexive. -/
instance : Std.Refl prefixRel where
  refl x := Or.inl (List.prefix_refl x)

/-- `RoughSet.prefixRel` is symmetric. -/
instance : Std.Symm prefixRel where
  symm _ _ h := h.symm

private lemma prefix_append_singleton_cases {x y : List Bool} {b : Bool}
    (h : y <+: x ++ [b]) : y <+: x ∨ x <+: y := by
  rcases h with ⟨t, ht⟩
  cases t with
  | nil =>
    rw [List.append_nil] at ht
    exact Or.inr ⟨[b], ht.symm⟩
  | cons a t' =>
    have hlen : y.length + (t'.length + 1) = x.length + 1 := by
      simpa [List.length_append] using congrArg List.length ht
    have hle : y.length ≤ x.length := by omega
    left
    have htake : y = (x ++ [b]).take y.length := by
      have := congrArg (List.take y.length) ht
      simpa using this
    rw [htake, List.take_append_of_le_length hle]
    exact List.take_prefix y.length x

private lemma not_mem_relNbh_prefixRel_append {x : List Bool} {b₁ b₂ : Bool} (hne : b₁ ≠ b₂) :
    x ++ [b₂] ∉ relNbh prefixRel (x ++ [b₁]) := by
  rw [mem_relNbh, prefixRel_def]
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · rw [List.append_assoc] at ht
    have ht' := List.append_cancel_left ht
    cases t <;> simp_all
  · rw [List.append_assoc] at ht
    have ht' := List.append_cancel_left ht
    cases t <;> simp_all

/-- In `prefixRel`, every neighborhood `R(x)` splits strictly into `R(x ++ [false])` and
`R(x ++ [true])`. -/
theorem relNbh_prefixRel_eq_union (x : List Bool) :
    relNbh prefixRel x =
      relNbh prefixRel (x ++ [false]) ∪ relNbh prefixRel (x ++ [true]) ∧
      relNbh prefixRel x ≠ relNbh prefixRel (x ++ [false]) ∧
      relNbh prefixRel x ≠ relNbh prefixRel (x ++ [true]) := by
  refine ⟨?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · ext y
    simp only [mem_relNbh, mem_union, prefixRel_def]
    constructor
    · rintro (hxy | hyx)
      · rcases hxy with ⟨t, rfl⟩
        cases t with
        | nil => exact Or.inl (Or.inr ⟨[false], by simp⟩)
        | cons b t' =>
          cases b with
          | false => exact Or.inl (Or.inl ⟨t', by simp⟩)
          | true => exact Or.inr (Or.inl ⟨t', by simp⟩)
      · exact Or.inl (Or.inr (hyx.trans ⟨[false], rfl⟩))
    · rintro ((hfx | hxf) | (htx | hxt))
      · exact Or.inl (List.IsPrefix.trans ⟨[false], rfl⟩ hfx)
      · exact (prefix_append_singleton_cases hxf).symm
      · exact Or.inl (List.IsPrefix.trans ⟨[true], rfl⟩ htx)
      · exact (prefix_append_singleton_cases hxt).symm
  · have hmem : x ++ [true] ∈ relNbh prefixRel x := by
      rw [mem_relNbh, prefixRel_def]; exact Or.inl ⟨[true], rfl⟩
    rw [heq] at hmem
    exact not_mem_relNbh_prefixRel_append Bool.false_ne_true hmem
  · have hmem : x ++ [false] ∈ relNbh prefixRel x := by
      rw [mem_relNbh, prefixRel_def]; exact Or.inl ⟨[false], rfl⟩
    rw [heq] at hmem
    exact not_mem_relNbh_prefixRel_append Bool.false_ne_true.symm hmem

private lemma relNbh_flip_prefixRel_eq (x : List Bool) :
    relNbh (flip prefixRel) x = relNbh prefixRel x := by
  ext y; simp only [mem_relNbh, flip, prefixRel_def, or_comm]

private lemma not_completeSupIrred_upperApproxSet_flip_prefixRel (x : List Bool) :
    ¬CompleteSupIrred (UpperApproxSet.ofSet (flip prefixRel) {x}) := by
  rw [completeSupIrred_upperApproxSet_flip_iff]
  rintro ⟨y, _, hySplit⟩
  obtain ⟨hEq, hneF, hneT⟩ := relNbh_prefixRel_eq_union y
  have hU :
      relNbh prefixRel y =
        ⋃ a ∈ ({y ++ [false], y ++ [true]} : Set (List Bool)), relNbh prefixRel a := by
    rw [hEq]; ext z; simp
  obtain ⟨b, hb, hyb⟩ := hySplit {y ++ [false], y ++ [true]} hU
  rcases hb with rfl | rfl <;> exact absurd hyb (by first | exact hneF | exact hneT)

/-- `RoughDM prefixRel` has no completely join-irreducible elements. -/
theorem setOf_completeSupIrred_roughDM_prefixRel_eq_empty :
    {p : RoughDM prefixRel | CompleteSupIrred p} = ∅ := by
  rw [setOf_completeSupIrred_roughDM_eq, eq_empty_iff_forall_notMem]
  rintro p (⟨x, hx, _⟩ | ⟨x, ⟨hx, _⟩, _⟩)
  · exact not_completeSupIrred_upperApproxSet_flip_prefixRel x hx
  · rw [completeSupIrred_upperApproxSet_iff] at hx
    rcases hx with ⟨y, _, hySplit⟩
    obtain ⟨hEq, hneF, hneT⟩ := relNbh_prefixRel_eq_union y
    have hU :
        relNbh (flip prefixRel) y =
          ⋃ a ∈ ({y ++ [false], y ++ [true]} : Set (List Bool)), relNbh (flip prefixRel) a := by
      simp_rw [relNbh_flip_prefixRel_eq]; rw [hEq]; ext z; simp
    obtain ⟨b, hb, hyb⟩ := hySplit {y ++ [false], y ++ [true]} hU
    rw [relNbh_flip_prefixRel_eq, relNbh_flip_prefixRel_eq] at hyb
    rcases hb with rfl | rfl <;> exact absurd hyb (by first | exact hneF | exact hneT)

/-- `RoughDM prefixRel` has no atoms. -/
theorem setOf_isAtom_roughDM_prefixRel_eq_empty :
    {p : RoughDM prefixRel | IsAtom p} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  have hirr : p ∈ {q : RoughDM prefixRel | CompleteSupIrred q} := completeSupIrred_of_isAtom hp
  rw [setOf_completeSupIrred_roughDM_prefixRel_eq_empty] at hirr
  exact hirr

/-- `RoughDM prefixRel` is not atomic. -/
theorem not_isAtomic_roughDM_prefixRel : ¬IsAtomic (RoughDM prefixRel) := by
  intro hatomic
  have hnt : Nontrivial (RoughDM prefixRel) := by
    refine ⟨⟨⊥, ⊤, fun hbot ↦ ?_⟩⟩
    have hmem : ([] : List Bool) ∈ ((⊥ : RoughDM prefixRel).snd : Set (List Bool)) := by
      rw [hbot, RoughDM.coe_snd_top_of_refl]; trivial
    rw [RoughDM.snd_bot, UpperApproxSet.coe_bot] at hmem
    exact hmem
  rcases IsAtomic.exists_atom (α := RoughDM prefixRel) with ⟨a, ha⟩
  have hmem : a ∈ {p : RoughDM prefixRel | IsAtom p} := ha
  rw [setOf_isAtom_roughDM_prefixRel_eq_empty] at hmem
  exact hmem

end NonAtomicExample

end RoughSet

end Papers.arxiv_2412_10863

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Nordo, Saeid Jafari, Maikel Yelandi
   Leyva Vazquez, "A Python Framework Enhancement for Neutrosophic Topologies", arXiv:2412.00047
   (v1), https://arxiv.org/abs/2412.00047. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.UnitInterval

/-!
# Single-Valued Neutrosophic Sets and Complete Lattice Structure

This module formalizes single-valued neutrosophic sets (SVN-sets) over a universe `U : Type*` and
their order-theoretic and algebraic operations: neutrosophic inclusion, neutrosophic equality,
neutrosophic empty and absolute sets, binary and arbitrary neutrosophic unions and intersections,
the complete lattice and frame distributivity structure on `SVNSet U`, and the neutrosophic
complement.

## Main declarations

- `Papers.arxiv_2412_00047.SVNSet`: single-valued neutrosophic set over `U` with membership,
  indeterminacy, and non-membership grade functions into `unitInterval`.
- `Papers.arxiv_2412_00047.constUnit`: constant function `U → unitInterval`.
- `Papers.arxiv_2412_00047.IsNeutrosophicSubset`,
  `Papers.arxiv_2412_00047.IsNeutrosophicSuperset`,
  `Papers.arxiv_2412_00047.IsNeutrosophicallyEqual`: neutrosophic inclusion and equality.
- `Papers.arxiv_2412_00047.nsEmpty`, `Papers.arxiv_2412_00047.nsAbsolute`: neutrosophic empty
  and absolute sets (`⊥` and `⊤`).
- `Papers.arxiv_2412_00047.SVNSet.instCompleteLattice`: complete lattice structure on
  `SVNSet U` under pointwise `(≤, ≤, ≥)` order, together with frame distributivity lemmas
  `SVNSet.inf_sSup_eq` and `SVNSet.sSup_inf_eq`.
- `Papers.arxiv_2412_00047.nsCompl`: neutrosophic complement operation.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2412.00047v1`):

- `\label{def:singlevaluedneutrosophicset}`: `SVNSet`.
- `\label{def:neutrosophicsubset_and_neutrosophicequality}`: `IsNeutrosophicSubset`,
  `IsNeutrosophicSuperset`, `IsNeutrosophicallyEqual`, `isNeutrosophicallyEqual_iff_eq`.
- Section 2.1 Notation (`\underline{r}`): `constUnit`.
- `\label{def:neutrosophicemptyset_and_neutrosophicabsoluteset}`: `nsEmpty`, `nsAbsolute`.
- `\label{def:neutrosophic_union_and_inttersection}`: `SVNSet.instCompleteLattice` (`⊔`, `⊓`,
  `sSup`, `sInf`, `⨆`, `⨅`) and its componentwise evaluation lemmas.
- `\label{def:neutrosophiccomplement}`: `nsCompl` and `nsCompl_nsCompl`.
-/

public section

namespace Papers.arxiv_2412_00047

universe u

/-- A single-valued neutrosophic set (SVN-set) over a universe `U`, specified by its membership
grade `mem`, indeterminacy grade `indet`, and non-membership grade `nonMem` in `[0, 1]`. -/
@[ext]
structure SVNSet (U : Type u) where
  /-- Degree of membership function `μ_A : U → [0, 1]`. -/
  mem : U → unitInterval
  /-- Degree of indeterminacy function `σ_A : U → [0, 1]`. -/
  indet : U → unitInterval
  /-- Degree of non-membership function `ω_A : U → [0, 1]`. -/
  nonMem : U → unitInterval

namespace SVNSet

variable {U : Type u}

/-- Membership projection of a constructed `SVNSet.mk`. -/
@[simp]
lemma mk_mem (μ σ ω : U → unitInterval) (x : U) : (SVNSet.mk μ σ ω).mem x = μ x := rfl

/-- Indeterminacy projection of a constructed `SVNSet.mk`. -/
@[simp]
lemma mk_indet (μ σ ω : U → unitInterval) (x : U) : (SVNSet.mk μ σ ω).indet x = σ x := rfl

/-- Non-membership projection of a constructed `SVNSet.mk`. -/
@[simp]
lemma mk_nonMem (μ σ ω : U → unitInterval) (x : U) : (SVNSet.mk μ σ ω).nonMem x = ω x := rfl

/-- Reconstructing an `SVNSet` from its three grade projections yields the original set. -/
@[simp]
lemma eta (A : SVNSet U) : SVNSet.mk A.mem A.indet A.nonMem = A := rfl

/-- Componentwise neutrosophic inclusion `A ≤ B`: `μ_A ≤ μ_B`, `σ_A ≤ σ_B`, and `ω_A ≥ ω_B`. -/
instance instLE : LE (SVNSet U) where
  le A B := ∀ x, A.mem x ≤ B.mem x ∧ A.indet x ≤ B.indet x ∧ B.nonMem x ≤ A.nonMem x

/-- Characterization of `A ≤ B` on single-valued neutrosophic sets. -/
@[simp]
lemma le_iff {A B : SVNSet U} :
    A ≤ B ↔ ∀ x, A.mem x ≤ B.mem x ∧ A.indet x ≤ B.indet x ∧ B.nonMem x ≤ A.nonMem x :=
  Iff.rfl

/-- Partial order on `SVNSet U` induced by neutrosophic inclusion. -/
instance instPartialOrder : PartialOrder (SVNSet U) where
  le_refl A x := ⟨le_rfl, le_rfl, le_rfl⟩
  le_trans A B C hAB hBC x :=
    ⟨(hAB x).1.trans (hBC x).1, (hAB x).2.1.trans (hBC x).2.1, (hBC x).2.2.trans (hAB x).2.2⟩
  le_antisymm A B hAB hBA := by
    ext x
    · exact le_antisymm (hAB x).1 (hBA x).1
    · exact le_antisymm (hAB x).2.1 (hBA x).2.1
    · exact le_antisymm (hBA x).2.2 (hAB x).2.2

/-- Binary neutrosophic union `A ⊔ B`: pointwise `(μ_A ∨ μ_B, σ_A ∨ σ_B, ω_A ∧ ω_B)`. -/
instance instMax : Max (SVNSet U) where
  max A B := ⟨fun x ↦ A.mem x ⊔ B.mem x, fun x ↦ A.indet x ⊔ B.indet x,
    fun x ↦ A.nonMem x ⊓ B.nonMem x⟩

/-- Binary neutrosophic intersection `A ⊓ B`: pointwise `(μ_A ∧ μ_B, σ_A ∧ σ_B, ω_A ∨ ω_B)`. -/
instance instMin : Min (SVNSet U) where
  min A B := ⟨fun x ↦ A.mem x ⊓ B.mem x, fun x ↦ A.indet x ⊓ B.indet x,
    fun x ↦ A.nonMem x ⊔ B.nonMem x⟩

/-- Arbitrary neutrosophic union `sSup S`: pointwise `(⋁ μ, ⋁ σ, ⋀ ω)`. -/
noncomputable instance instSupSet : SupSet (SVNSet U) where
  sSup S := ⟨fun x ↦ sSup ((fun A : SVNSet U ↦ A.mem x) '' S),
    fun x ↦ sSup ((fun A : SVNSet U ↦ A.indet x) '' S),
    fun x ↦ sInf ((fun A : SVNSet U ↦ A.nonMem x) '' S)⟩

/-- Arbitrary neutrosophic intersection `sInf S`: pointwise `(⋀ μ, ⋀ σ, ⋁ ω)`. -/
noncomputable instance instInfSet : InfSet (SVNSet U) where
  sInf S := ⟨fun x ↦ sInf ((fun A : SVNSet U ↦ A.mem x) '' S),
    fun x ↦ sInf ((fun A : SVNSet U ↦ A.indet x) '' S),
    fun x ↦ sSup ((fun A : SVNSet U ↦ A.nonMem x) '' S)⟩

/-- Neutrosophic empty set `⊥`: membership `0`, indeterminacy `0`, non-membership `1`. -/
instance instBot : Bot (SVNSet U) where
  bot := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1⟩

/-- Neutrosophic absolute set `⊤`: membership `1`, indeterminacy `1`, non-membership `0`. -/
instance instTop : Top (SVNSet U) where
  top := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0⟩

/-- Membership grade of `⊥`. -/
@[simp] lemma bot_mem (x : U) : (⊥ : SVNSet U).mem x = 0 := rfl

/-- Indeterminacy grade of `⊥`. -/
@[simp] lemma bot_indet (x : U) : (⊥ : SVNSet U).indet x = 0 := rfl

/-- Non-membership grade of `⊥`. -/
@[simp] lemma bot_nonMem (x : U) : (⊥ : SVNSet U).nonMem x = 1 := rfl

/-- Membership grade of `⊤`. -/
@[simp] lemma top_mem (x : U) : (⊤ : SVNSet U).mem x = 1 := rfl

/-- Indeterminacy grade of `⊤`. -/
@[simp] lemma top_indet (x : U) : (⊤ : SVNSet U).indet x = 1 := rfl

/-- Non-membership grade of `⊤`. -/
@[simp] lemma top_nonMem (x : U) : (⊤ : SVNSet U).nonMem x = 0 := rfl

/-- Membership grade of `A ⊔ B`. -/
@[simp] lemma sup_mem (A B : SVNSet U) (x : U) : (A ⊔ B).mem x = A.mem x ⊔ B.mem x := rfl

/-- Indeterminacy grade of `A ⊔ B`. -/
@[simp] lemma sup_indet (A B : SVNSet U) (x : U) : (A ⊔ B).indet x = A.indet x ⊔ B.indet x := rfl

/-- Non-membership grade of `A ⊔ B`. -/
@[simp] lemma sup_nonMem (A B : SVNSet U) (x : U) :
    (A ⊔ B).nonMem x = A.nonMem x ⊓ B.nonMem x := rfl

/-- Membership grade of `A ⊓ B`. -/
@[simp] lemma inf_mem (A B : SVNSet U) (x : U) : (A ⊓ B).mem x = A.mem x ⊓ B.mem x := rfl

/-- Indeterminacy grade of `A ⊓ B`. -/
@[simp] lemma inf_indet (A B : SVNSet U) (x : U) : (A ⊓ B).indet x = A.indet x ⊓ B.indet x := rfl

/-- Non-membership grade of `A ⊓ B`. -/
@[simp] lemma inf_nonMem (A B : SVNSet U) (x : U) :
    (A ⊓ B).nonMem x = A.nonMem x ⊔ B.nonMem x := rfl

/-- Membership grade of `sSup S`. -/
@[simp] lemma sSup_mem (S : Set (SVNSet U)) (x : U) :
    (sSup S).mem x = sSup ((fun A : SVNSet U ↦ A.mem x) '' S) := rfl

/-- Indeterminacy grade of `sSup S`. -/
@[simp] lemma sSup_indet (S : Set (SVNSet U)) (x : U) :
    (sSup S).indet x = sSup ((fun A : SVNSet U ↦ A.indet x) '' S) := rfl

/-- Non-membership grade of `sSup S`. -/
@[simp] lemma sSup_nonMem (S : Set (SVNSet U)) (x : U) :
    (sSup S).nonMem x = sInf ((fun A : SVNSet U ↦ A.nonMem x) '' S) := rfl

/-- Membership grade of `sInf S`. -/
@[simp] lemma sInf_mem (S : Set (SVNSet U)) (x : U) :
    (sInf S).mem x = sInf ((fun A : SVNSet U ↦ A.mem x) '' S) := rfl

/-- Indeterminacy grade of `sInf S`. -/
@[simp] lemma sInf_indet (S : Set (SVNSet U)) (x : U) :
    (sInf S).indet x = sInf ((fun A : SVNSet U ↦ A.indet x) '' S) := rfl

/-- Non-membership grade of `sInf S`. -/
@[simp] lemma sInf_nonMem (S : Set (SVNSet U)) (x : U) :
    (sInf S).nonMem x = sSup ((fun A : SVNSet U ↦ A.nonMem x) '' S) := rfl

/-- Complete lattice structure on `SVNSet U`. -/
noncomputable instance instCompleteLattice : CompleteLattice (SVNSet U) where
  sup := max
  inf := min
  le_sup_left _ _ _ := ⟨le_sup_left, le_sup_left, inf_le_left⟩
  le_sup_right _ _ _ := ⟨le_sup_right, le_sup_right, inf_le_right⟩
  sup_le _ _ _ hAC hBC x :=
    ⟨sup_le (hAC x).1 (hBC x).1, sup_le (hAC x).2.1 (hBC x).2.1, le_inf (hAC x).2.2 (hBC x).2.2⟩
  inf_le_left _ _ _ := ⟨inf_le_left, inf_le_left, le_sup_left⟩
  inf_le_right _ _ _ := ⟨inf_le_right, inf_le_right, le_sup_right⟩
  le_inf _ _ _ hAB hAC x :=
    ⟨le_inf (hAB x).1 (hAC x).1, le_inf (hAB x).2.1 (hAC x).2.1, sup_le (hAB x).2.2 (hAC x).2.2⟩
  isLUB_sSup S := by
    refine ⟨fun A hA x ↦ ⟨le_sSup ⟨A, hA, rfl⟩, le_sSup ⟨A, hA, rfl⟩, sInf_le ⟨A, hA, rfl⟩⟩,
      fun B hB x ↦ ⟨sSup_le ?_, sSup_le ?_, le_sInf ?_⟩⟩
    · rintro _ ⟨A, hA, rfl⟩; exact (hB hA x).1
    · rintro _ ⟨A, hA, rfl⟩; exact (hB hA x).2.1
    · rintro _ ⟨A, hA, rfl⟩; exact (hB hA x).2.2
  isGLB_sInf S := by
    refine ⟨fun A hA x ↦ ⟨sInf_le ⟨A, hA, rfl⟩, sInf_le ⟨A, hA, rfl⟩, le_sSup ⟨A, hA, rfl⟩⟩,
      fun B hB x ↦ ⟨le_sInf ?_, le_sInf ?_, sSup_le ?_⟩⟩
    · rintro _ ⟨A, hA, rfl⟩; exact (hB hA x).1
    · rintro _ ⟨A, hA, rfl⟩; exact (hB hA x).2.1
    · rintro _ ⟨A, hA, rfl⟩; exact (hB hA x).2.2
  le_top _ _ := ⟨le_top, le_top, bot_le⟩
  bot_le _ _ := ⟨bot_le, bot_le, le_top⟩

/-- Indexed neutrosophic union `⨆ α, A α` has membership grade `⨆ α, (A α).mem x`. -/
@[simp]
lemma iSup_mem {ι : Sort*} (A : ι → SVNSet U) (x : U) :
    (⨆ α, A α).mem x = ⨆ α, (A α).mem x := by
  rw [iSup, sSup_mem, ← Set.range_comp]
  rfl

/-- Indexed neutrosophic union `⨆ α, A α` has indeterminacy grade `⨆ α, (A α).indet x`. -/
@[simp]
lemma iSup_indet {ι : Sort*} (A : ι → SVNSet U) (x : U) :
    (⨆ α, A α).indet x = ⨆ α, (A α).indet x := by
  rw [iSup, sSup_indet, ← Set.range_comp]
  rfl

/-- Indexed neutrosophic union `⨆ α, A α` has non-membership grade `⨅ α, (A α).nonMem x`. -/
@[simp]
lemma iSup_nonMem {ι : Sort*} (A : ι → SVNSet U) (x : U) :
    (⨆ α, A α).nonMem x = ⨅ α, (A α).nonMem x := by
  rw [iSup, sSup_nonMem, ← Set.range_comp]
  rfl

/-- Indexed neutrosophic intersection `⨅ α, A α` has membership grade `⨅ α, (A α).mem x`. -/
@[simp]
lemma iInf_mem {ι : Sort*} (A : ι → SVNSet U) (x : U) :
    (⨅ α, A α).mem x = ⨅ α, (A α).mem x := by
  rw [iInf, sInf_mem, ← Set.range_comp]
  rfl

/-- Indexed neutrosophic intersection `⨅ α, A α` has indeterminacy grade `⨅ α, (A α).indet x`. -/
@[simp]
lemma iInf_indet {ι : Sort*} (A : ι → SVNSet U) (x : U) :
    (⨅ α, A α).indet x = ⨅ α, (A α).indet x := by
  rw [iInf, sInf_indet, ← Set.range_comp]
  rfl

/-- Indexed neutrosophic intersection `⨅ α, A α` has non-membership grade
`⨆ α, (A α).nonMem x`. -/
@[simp]
lemma iInf_nonMem {ι : Sort*} (A : ι → SVNSet U) (x : U) :
    (⨅ α, A α).nonMem x = ⨆ α, (A α).nonMem x := by
  rw [iInf, sInf_nonMem, ← Set.range_comp]
  rfl

/-- Binary neutrosophic intersection distributes over arbitrary neutrosophic unions from the
left. -/
theorem inf_sSup_eq (A : SVNSet U) (S : Set (SVNSet U)) :
    A ⊓ sSup S = ⨆ B ∈ S, A ⊓ B := by
  ext x
  · simp [sSup_image, _root_.inf_iSup_eq]
  · simp [sSup_image, _root_.inf_iSup_eq]
  · simp [sInf_image, _root_.sup_iInf_eq]

/-- Binary neutrosophic intersection distributes over arbitrary neutrosophic unions from the
right. -/
theorem sSup_inf_eq (S : Set (SVNSet U)) (A : SVNSet U) :
    sSup S ⊓ A = ⨆ B ∈ S, B ⊓ A := by
  rw [_root_.inf_comm, inf_sSup_eq]
  simp only [_root_.inf_comm]

end SVNSet

section Operations

variable {U : Type u}

/-- Constant function `r : U → [0, 1]` sending every element of `U` to `r`. -/
def constUnit (U : Type u) (r : unitInterval) : U → unitInterval := Function.const U r

/-- Evaluating `constUnit U r` at any element `x` yields `r`. -/
@[simp]
lemma constUnit_apply (U : Type u) (r : unitInterval) (x : U) : constUnit U r x = r := by
  unfold constUnit
  rfl

/-- `A` is a neutrosophic subset of `B`. -/
def IsNeutrosophicSubset (A B : SVNSet U) : Prop := A ≤ B

/-- Characterization of `IsNeutrosophicSubset A B` as `A ≤ B`. -/
@[simp]
lemma isNeutrosophicSubset_iff {A B : SVNSet U} : IsNeutrosophicSubset A B ↔ A ≤ B := Iff.rfl

/-- `B` is a neutrosophic superset of `A`. -/
def IsNeutrosophicSuperset (B A : SVNSet U) : Prop := A ≤ B

/-- Characterization of `IsNeutrosophicSuperset B A` as `A ≤ B`. -/
@[simp]
lemma isNeutrosophicSuperset_iff {B A : SVNSet U} : IsNeutrosophicSuperset B A ↔ A ≤ B := Iff.rfl

/-- `A` and `B` are neutrosophically equal (`A ≤ B` and `B ≤ A`). -/
def IsNeutrosophicallyEqual (A B : SVNSet U) : Prop := A ≤ B ∧ B ≤ A

/-- Neutrosophic equality coincides with propositional equality on `SVNSet U`. -/
@[simp]
theorem isNeutrosophicallyEqual_iff_eq (A B : SVNSet U) :
    IsNeutrosophicallyEqual A B ↔ A = B :=
  ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- The neutrosophic empty set `⟨U, 0, 0, 1⟩` over `U`. -/
def nsEmpty (U : Type u) : SVNSet U := ⟨constUnit U 0, constUnit U 0, constUnit U 1⟩

/-- The neutrosophic absolute set `⟨U, 1, 1, 0⟩` over `U`. -/
def nsAbsolute (U : Type u) : SVNSet U := ⟨constUnit U 1, constUnit U 1, constUnit U 0⟩

/-- `nsEmpty U` coincides with the lattice bottom `⊥`. -/
@[simp]
lemma nsEmpty_eq_bot (U : Type u) : nsEmpty U = (⊥ : SVNSet U) := by
  unfold nsEmpty
  rfl

/-- `nsAbsolute U` coincides with the lattice top `⊤`. -/
@[simp]
lemma nsAbsolute_eq_top (U : Type u) : nsAbsolute U = (⊤ : SVNSet U) := by
  unfold nsAbsolute
  rfl

/-- Neutrosophic complement `Aᶜ` of an SVN-set `A`: `(ω_A, 1 - σ_A, μ_A)`. -/
def nsCompl (A : SVNSet U) : SVNSet U :=
  ⟨A.nonMem, fun x ↦ unitInterval.symm (A.indet x), A.mem⟩

/-- Membership grade of `nsCompl A`. -/
@[simp] lemma nsCompl_mem (A : SVNSet U) (x : U) : (nsCompl A).mem x = A.nonMem x := by
  unfold nsCompl
  rfl

/-- Indeterminacy grade of `nsCompl A`. -/
@[simp] lemma nsCompl_indet (A : SVNSet U) (x : U) :
    (nsCompl A).indet x = unitInterval.symm (A.indet x) := by
  unfold nsCompl
  rfl

/-- Non-membership grade of `nsCompl A`. -/
@[simp] lemma nsCompl_nonMem (A : SVNSet U) (x : U) : (nsCompl A).nonMem x = A.mem x := by
  unfold nsCompl
  rfl

/-- Neutrosophic complement is an involution. -/
@[simp]
theorem nsCompl_nsCompl (A : SVNSet U) : nsCompl (nsCompl A) = A := by
  ext x <;> simp

/-- Complement of the neutrosophic empty set is the neutrosophic absolute set. -/
@[simp]
theorem nsCompl_bot (U : Type u) : nsCompl (⊥ : SVNSet U) = ⊤ := by
  ext x <;> simp

/-- Complement of the neutrosophic absolute set is the neutrosophic empty set. -/
@[simp]
theorem nsCompl_top (U : Type u) : nsCompl (⊤ : SVNSet U) = ⊥ := by
  ext x <;> simp

end Operations

end Papers.arxiv_2412_00047

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Collapsing Constructive
   and Intuitionistic Modal Logics", arXiv:2408.16428 (v1), https://arxiv.org/abs/2408.16428v1.
   Original paper copyright (c) 2024 Leonardo Pacheco, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or licensors is implied. See
   Papers/arxiv_2408_16428/README.md.
-/


public import Papers.arxiv_2408_16428.Syntax

import Mathlib.Data.Set.Lattice.Indexed

/-!
# Constructive and Intuitionistic Modal Logics and $\mathsf{CK}$-Semantics

Hilbert proof theory (`ModalDeriv`, `MpDeriv`, `ModalLogic`, `ckLogic`..`is5Logic`), syntactic
combinators, modus-ponens closure, and Mendler–de Paiva relational semantics (`CKFrame`, `CKModel`,
`Satisfies`, confluence predicates, `CKValid`..`IKBValid`, `Validates`) for Leonardo Pacheco,
*Collapsing Constructive and Intuitionistic Modal Logics* (`arXiv:2408.16428v1`,
`collapsing-c-and-i.tex`), universe-polymorphically over
`P : Type u` and `W : Type w`.

## Main declarations

- `Arxiv240816428.ModalDeriv`, `Arxiv240816428.MpDeriv`, `Arxiv240816428.ModalLogic`,
  `Arxiv240816428.ModalLogic.generate`, `Arxiv240816428.ModalLogic.addAxioms`,
  `Arxiv240816428.ModalLogic.mpClosure`, `Arxiv240816428.ModalLogic.mem_mpClosure_insert_iff`,
  `Arxiv240816428.ModalLogic.mem_mpClosure_iff_exists_conjList`: modal logic lattice, `Λ + X`,
  and MP-closure.
- `Arxiv240816428.ModalLogic.ckLogic`, `Arxiv240816428.ModalLogic.ckbLogic`,
  `Arxiv240816428.ModalLogic.ikLogic`, `Arxiv240816428.ModalLogic.ikbLogic`,
  `Arxiv240816428.ModalLogic.ikbLogic_eq_ckbLogic_addAxioms`,
  `Arxiv240816428.ModalLogic.cdbLogic`, `Arxiv240816428.ModalLogic.idbLogic`,
  `Arxiv240816428.ModalLogic.ctbLogic`, `Arxiv240816428.ModalLogic.itbLogic`,
  `Arxiv240816428.ModalLogic.ckb5Logic`, `Arxiv240816428.ModalLogic.ikb5Logic`,
  `Arxiv240816428.ModalLogic.cs5Logic`, `Arxiv240816428.ModalLogic.is5Logic`: constructive and
  intuitionistic modal logics.
- `Arxiv240816428.CKFrame`, `Arxiv240816428.CKModel`, `Arxiv240816428.CKModel.Satisfies`,
  `Arxiv240816428.CKModel.satisfies_of_mem_fallible`, `Arxiv240816428.CKModel.Satisfies.mono`,
  `Arxiv240816428.CKModel.satisfies_of_mem_intTautologies`,
  `Arxiv240816428.CKFrame.IsForwardConfluent`, `Arxiv240816428.CKFrame.IsBackwardConfluent`,
  `Arxiv240816428.CKFrame.IsCKBFrame`, `Arxiv240816428.CKFrame.IsIKFrame`,
  `Arxiv240816428.CKFrame.IsIKBFrame`, `Arxiv240816428.CKModel.IsCKBModel`,
  `Arxiv240816428.CKModel.IsIKModel`, `Arxiv240816428.CKModel.IsIKBModel`,
  `Arxiv240816428.CKModel.isIKBModel_iff_isCKBModel_and_fallible_eq_empty`,
  `Arxiv240816428.BimodalFormula.CKValid`, `Arxiv240816428.BimodalFormula.IKValid`,
  `Arxiv240816428.BimodalFormula.CKBValid`, `Arxiv240816428.BimodalFormula.IKBValid`,
  `Arxiv240816428.CKFrame.Validates`: Mendler–de Paiva relational semantics.
- `Arxiv240816428.CKModel.SatisfiesLiteralDia`, `Arxiv240816428.CKModel.SatisfiesNoFallibleDia`,
  `Arxiv240816428.CKFrame.IsLiteralForwardConfluent`: literal printed comparison predicates from
  Section 2.

## Source correspondence

- Section 2 (`\label{sec::preliminaries}`, lines 109–145): `ModalLogic`, `ckLogic`, `addAxioms`,
  `ckbLogic`, `ikLogic`, `ikbLogic`, `ikbLogic_eq_ckbLogic_addAxioms`.
- Section 2 (lines 160–260) and Figure 1: `CKFrame`, `CKModel`,
  `CKModel.Satisfies`, `IsForwardConfluent`, `IsBackwardConfluent`, `IsCKBModel`, `IsIKModel`,
  `IsIKBModel`, `isIKBModel_iff_isCKBModel_and_fallible_eq_empty`, `CKValid`, `IKValid`,
  `CKBValid`, `IKBValid`.
- Section 3.2 (lines 456, 505): `mpClosure`.
- Section 4 (`\label{sec::conclusion}`, lines 633–649): `CKFrame.Validates`, and logics
  `cdbLogic`, `idbLogic`, `ctbLogic`, `itbLogic`, `ckb5Logic`, `ikb5Logic`, `cs5Logic`, `is5Logic`.

## Formalization Notes

1. **Satisfaction clause for `◇φ` (Section 2, line 187)**: The printed bullet writes
   `"for all v ∈ W, there is u such that v R u and M, u ⊨ φ"`, omitting both `w ⪯ v` (used in
   Proposition 6 and Lemma 14) and the fallible-world disjunct `v ∈ W^⊥` (needed when fallible
   worlds lack `R`-successors so `⊥ → ◇⊥` and fallible persistence hold). `CKModel.Satisfies`
   uses `∀ v, w ⪯ v → v ∈ W^⊥ ∨ ∃ u, v R u ∧ M, u ⊨ φ`; `SatisfiesLiteralDia` and
   `SatisfiesNoFallibleDia` record the literal printed variants.
2. **Forward confluence prose (Section 2, line 194)**: The printed prose writes
   `"v ⪯ w' R v'"` instead of `"v ⪯ v' and w' R v'"`, whereas Figure 1, Proposition 6,
   Proposition 10, and Lemma 14 use `v ⪯ v'` and `w' R v'`. `CKFrame.IsForwardConfluent` formalizes
   the standard condition and `CKFrame.IsLiteralForwardConfluent` records the literal prose.
-/

@[expose] public section

universe u v w

namespace Arxiv240816428

/-! ### Modal Derivations, Complete Lattice of Modal Logics, Logics, and Syntactic Combinators -/

/-- Inductive Hilbert derivation from an axiom set `S : Set (BimodalFormula P)` closed under
modus ponens (`mp`) and necessitation (`nec`). -/
inductive ModalDeriv {P : Type u} (S : Set (BimodalFormula P)) : BimodalFormula P → Prop where
  /-- Every formula in `S` is derivable. -/
  | ax {φ : BimodalFormula P} (h : φ ∈ S) : ModalDeriv S φ
  /-- Modus ponens: from `φ → ψ` and `φ`, derive `ψ`. -/
  | mp {φ ψ : BimodalFormula P} (himp : ModalDeriv S (φ.imp ψ))
      (hφ : ModalDeriv S φ) : ModalDeriv S ψ
  /-- Necessitation: from `φ`, derive `□φ`. -/
  | nec {φ : BimodalFormula P} (h : ModalDeriv S φ) : ModalDeriv S φ.box

/-- Transitivity (cut) of `ModalDeriv` when every generator in `S` is derivable from `T`. -/
theorem ModalDeriv.of_forall {P : Type u} {S T : Set (BimodalFormula P)} {φ : BimodalFormula P}
    (h : ModalDeriv S φ) (hST : ∀ ψ ∈ S, ModalDeriv T ψ) : ModalDeriv T φ := by
  induction h with
  | ax hm => exact hST _ hm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih

/-- Monotonicity of `ModalDeriv` with respect to set inclusion `S ⊆ T`. -/
theorem ModalDeriv.mono {P : Type u} {S T : Set (BimodalFormula P)} {φ : BimodalFormula P}
    (hST : S ⊆ T) (h : ModalDeriv S φ) : ModalDeriv T φ := h.of_forall fun _ hm ↦ .ax (hST hm)

/-- Inductive derivation from a formula set `S : Set (BimodalFormula P)` closed under modus ponens
alone (without necessitation). -/
inductive MpDeriv {P : Type u} (S : Set (BimodalFormula P)) : BimodalFormula P → Prop where
  /-- Every formula in `S` belongs to its modus-ponens closure. -/
  | hyp {φ : BimodalFormula P} (h : φ ∈ S) : MpDeriv S φ
  /-- Modus ponens: from `φ → ψ` and `φ`, infer `ψ`. -/
  | mp {φ ψ : BimodalFormula P} (himp : MpDeriv S (φ.imp ψ))
      (hφ : MpDeriv S φ) : MpDeriv S ψ

/-- Transitivity (cut) of `MpDeriv` when every generator in `S` is derivable from `T`. -/
theorem MpDeriv.of_forall {P : Type u} {S T : Set (BimodalFormula P)} {φ : BimodalFormula P}
    (h : MpDeriv S φ) (hST : ∀ ψ ∈ S, MpDeriv T ψ) : MpDeriv T φ := by
  induction h with
  | hyp hm => exact hST _ hm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Monotonicity of `MpDeriv` with respect to set inclusion `S ⊆ T`. -/
theorem MpDeriv.mono {P : Type u} {S T : Set (BimodalFormula P)} {φ : BimodalFormula P}
    (hST : S ⊆ T) (h : MpDeriv S φ) : MpDeriv T φ := h.of_forall fun _ hm ↦ .hyp (hST hm)

/-- A modal logic over propositional variables `P : Type u` is a set of bimodal formulas closed
under necessitation (`nec'`) and modus ponens (`mp'`). -/
structure ModalLogic (P : Type u) where
  /-- Underlying set of theorems of the modal logic. -/
  carrier : Set (BimodalFormula P)
  /-- Closure under necessitation (`Nec`): if `φ ∈ carrier`, then `□φ ∈ carrier`. -/
  nec' : ∀ {φ : BimodalFormula P}, φ ∈ carrier → φ.box ∈ carrier
  /-- Closure under modus ponens (`MP`): if `φ ∈ carrier` and `φ → ψ ∈ carrier`, then
  `ψ ∈ carrier`. -/
  mp' : ∀ {φ ψ : BimodalFormula P}, φ ∈ carrier → φ.imp ψ ∈ carrier → ψ ∈ carrier

namespace ModalLogic
section Lattice
variable {P : Type u}

/-- `SetLike` structure identifying a `ModalLogic P` with its set of theorems. -/
instance instSetLike : SetLike (ModalLogic P) (BimodalFormula P) where
  coe Λ := Λ.carrier
  coe_injective Λ₁ Λ₂ h := by cases Λ₁; cases Λ₂; congr
/-- Inclusion partial order on `ModalLogic P`. -/
instance instPartialOrder : PartialOrder (ModalLogic P) := .ofSetLike (ModalLogic P)
@[simp, grind =] lemma mem_carrier {Λ : ModalLogic P} {φ : BimodalFormula P} :
    φ ∈ Λ.carrier ↔ φ ∈ Λ := Iff.rfl
@[simp] lemma coe_mk (s : Set (BimodalFormula P))
    (hnec : ∀ {φ : BimodalFormula P}, φ ∈ s → φ.box ∈ s)
    (hmp : ∀ {φ ψ : BimodalFormula P}, φ ∈ s → φ.imp ψ ∈ s → ψ ∈ s) :
    ((⟨s, hnec, hmp⟩ : ModalLogic P) : Set (BimodalFormula P)) = s := rfl
@[simp, grind =] lemma mem_mk {s : Set (BimodalFormula P)}
    {hnec : ∀ {φ : BimodalFormula P}, φ ∈ s → φ.box ∈ s}
    {hmp : ∀ {φ ψ : BimodalFormula P}, φ ∈ s → φ.imp ψ ∈ s → ψ ∈ s} {φ : BimodalFormula P} :
    φ ∈ (⟨s, hnec, hmp⟩ : ModalLogic P) ↔ φ ∈ s := Iff.rfl
/-- Two modal logics are equal if and only if they contain the same formulas. -/
@[ext] theorem ext {Λ₁ Λ₂ : ModalLogic P} (h : ∀ φ : BimodalFormula P, φ ∈ Λ₁ ↔ φ ∈ Λ₂) :
    Λ₁ = Λ₂ := SetLike.ext h
/-- Closure of `Λ : ModalLogic P` under necessitation (`φ ∈ Λ → □φ ∈ Λ`). -/
theorem nec (Λ : ModalLogic P) {φ : BimodalFormula P} (h : φ ∈ Λ) : φ.box ∈ Λ := Λ.nec' h
/-- Closure of `Λ : ModalLogic P` under modus ponens (`φ ∈ Λ → φ → ψ ∈ Λ → ψ ∈ Λ`). -/
theorem mp (Λ : ModalLogic P) {φ ψ : BimodalFormula P} (hφ : φ ∈ Λ) (himp : φ.imp ψ ∈ Λ) :
    ψ ∈ Λ := Λ.mp' hφ himp
/-- The least modal logic `⊥ = ∅`. -/
instance instBot : Bot (ModalLogic P) := ⟨⟨∅, fun h ↦ h.elim, fun h _ ↦ h.elim⟩⟩
/-- The inconsistent modal logic `⊤ = Set.univ`. -/
instance instTop : Top (ModalLogic P) := ⟨⟨Set.univ, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
/-- Binary intersection of modal logics. -/
instance instInf : Min (ModalLogic P) where
  min Λ₁ Λ₂ := ⟨(Λ₁ : Set (BimodalFormula P)) ∩ Λ₂,
    fun h ↦ ⟨Λ₁.nec h.1, Λ₂.nec h.2⟩,
    fun hφ himp ↦ ⟨Λ₁.mp hφ.1 himp.1, Λ₂.mp hφ.2 himp.2⟩⟩
/-- Arbitrary intersection of modal logics. -/
instance instInfSet : InfSet (ModalLogic P) where
  sInf 𝒮 := ⟨{φ | ∀ Λ ∈ 𝒮, φ ∈ Λ},
    fun h Λ hΛ ↦ Λ.nec (h Λ hΛ),
    fun hφ himp Λ hΛ ↦ Λ.mp (hφ Λ hΛ) (himp Λ hΛ)⟩
/-- `ModalLogic P` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (ModalLogic P) := ⟨⊥⟩
@[simp, norm_cast] lemma coe_bot : ((⊥ : ModalLogic P) : Set (BimodalFormula P)) = ∅ := rfl
@[simp, norm_cast] lemma coe_top : ((⊤ : ModalLogic P) : Set (BimodalFormula P)) = Set.univ := rfl
@[simp, norm_cast] lemma coe_inf (Λ₁ Λ₂ : ModalLogic P) :
    ((Λ₁ ⊓ Λ₂ : ModalLogic P) : Set (BimodalFormula P)) = (Λ₁ : Set (BimodalFormula P)) ∩ Λ₂ :=
  rfl
@[simp, norm_cast] lemma coe_sInf (𝒮 : Set (ModalLogic P)) :
    ((sInf 𝒮 : ModalLogic P) : Set (BimodalFormula P)) =
      ⋂ Λ ∈ 𝒮, (Λ : Set (BimodalFormula P)) := Set.ext fun _ ↦ Set.mem_iInter₂.symm
@[simp] lemma notMem_bot (φ : BimodalFormula P) : φ ∉ (⊥ : ModalLogic P) := id
@[simp] lemma mem_top (φ : BimodalFormula P) : φ ∈ (⊤ : ModalLogic P) := trivial
@[simp] lemma mem_inf {Λ₁ Λ₂ : ModalLogic P} {φ : BimodalFormula P} :
    φ ∈ Λ₁ ⊓ Λ₂ ↔ φ ∈ Λ₁ ∧ φ ∈ Λ₂ := Iff.rfl
@[simp] lemma mem_sInf {𝒮 : Set (ModalLogic P)} {φ : BimodalFormula P} :
    φ ∈ sInf 𝒮 ↔ ∀ Λ ∈ 𝒮, φ ∈ Λ := Iff.rfl
/-- Complete lattice structure on `ModalLogic P` ordered by set inclusion. -/
instance instCompleteLattice : CompleteLattice (ModalLogic P) where
  bot := ⊥; bot_le _ _ h := h.elim; top := ⊤; le_top _ _ _ := trivial
  inf := (· ⊓ ·); le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  inf_le_left _ _ _ := And.left; inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (ModalLogic P) fun _ ↦
    ⟨fun Λ hΛ _ hφ ↦ (mem_sInf.mp hφ) Λ hΛ,
      fun _ hlb _ hφ ↦ mem_sInf.mpr fun _ hΜ ↦ hlb hΜ hφ⟩
/-- Least modal logic containing a generating set `S : Set (BimodalFormula P)`. -/
def generate (S : Set (BimodalFormula P)) : ModalLogic P :=
  sInf {Λ : ModalLogic P | S ⊆ (Λ : Set (BimodalFormula P))}
lemma generate_def (S : Set (BimodalFormula P)) :
    generate S = sInf {Λ : ModalLogic P | S ⊆ (Λ : Set (BimodalFormula P))} := rfl
/-- Every generating set `S` is contained in `ModalLogic.generate S`. -/
theorem subset_generate (S : Set (BimodalFormula P)) :
    S ⊆ (generate S : Set (BimodalFormula P)) := fun _ hφ ↦ mem_sInf.mpr fun _ hΛ ↦ hΛ hφ
/-- `ModalLogic.generate S` is the least modal logic containing `S`. -/
@[simp, grind =] theorem generate_le_iff {S : Set (BimodalFormula P)} {Λ : ModalLogic P} :
    generate S ≤ Λ ↔ S ⊆ (Λ : Set (BimodalFormula P)) :=
  ⟨fun h ↦ (subset_generate S).trans h, fun h _ hφ ↦ (mem_sInf.mp hφ) Λ h⟩
/-- Monotonicity of `ModalLogic.generate` with respect to set inclusion. -/
theorem generate_mono {S T : Set (BimodalFormula P)} (h : S ⊆ T) :
    generate S ≤ generate T := generate_le_iff.mpr (h.trans (subset_generate T))
@[simp] theorem generate_coe (Λ : ModalLogic P) : generate (Λ : Set (BimodalFormula P)) = Λ :=
  le_antisymm (generate_le_iff.mpr Set.Subset.rfl) (subset_generate _)
/-- Membership in `ModalLogic.generate S` coincides with inductive derivability `ModalDeriv S`. -/
theorem mem_generate_iff_modalDeriv {S : Set (BimodalFormula P)} {φ : BimodalFormula P} :
    φ ∈ generate S ↔ ModalDeriv S φ := by
  let D : ModalLogic P := ⟨{ψ | ModalDeriv S ψ}, fun h ↦ .nec h, fun hφ himp ↦ .mp himp hφ⟩
  refine ⟨fun h ↦ (generate_le_iff.mpr (fun _ hm ↦ .ax hm) : generate S ≤ D) h, fun h ↦ ?_⟩
  induction h with
  | ax hm => exact subset_generate S hm | mp _ _ ih₁ ih₂ => exact (generate S).mp ih₂ ih₁
  | nec _ ih => exact (generate S).nec ih
/-- Underlying set equality `(ModalLogic.generate S : Set _) = {φ | ModalDeriv S φ}`. -/
theorem coe_generate_eq_modalDeriv (S : Set (BimodalFormula P)) :
    (generate S : Set (BimodalFormula P)) = {φ | ModalDeriv S φ} :=
  Set.ext fun _ ↦ mem_generate_iff_modalDeriv
/-- Axiom-extension operator `Λ + X`, the least modal logic containing `Λ ∪ X`. -/
def addAxioms (Λ : ModalLogic P) (X : Set (BimodalFormula P)) : ModalLogic P :=
  generate ((Λ : Set (BimodalFormula P)) ∪ X)
lemma addAxioms_def (Λ : ModalLogic P) (X : Set (BimodalFormula P)) :
    Λ.addAxioms X = generate ((Λ : Set (BimodalFormula P)) ∪ X) := rfl
/-- `Λ` is contained in `Λ.addAxioms X`. -/
@[simp] theorem le_addAxioms_left (Λ : ModalLogic P) (X : Set (BimodalFormula P)) :
    Λ ≤ Λ.addAxioms X := Set.subset_union_left.trans (subset_generate _)
/-- `X` is contained in `Λ.addAxioms X`. -/
@[simp] theorem subset_addAxioms_right (Λ : ModalLogic P) (X : Set (BimodalFormula P)) :
    X ⊆ (Λ.addAxioms X : Set (BimodalFormula P)) := Set.subset_union_right.trans (subset_generate _)
/-- Universal property of `Λ.addAxioms X` as the least modal logic containing `Λ` and `X`. -/
@[simp, grind =] theorem addAxioms_le_iff {Λ Μ : ModalLogic P} {X : Set (BimodalFormula P)} :
    Λ.addAxioms X ≤ Μ ↔ Λ ≤ Μ ∧ X ⊆ (Μ : Set (BimodalFormula P)) := by
  rw [addAxioms_def, generate_le_iff, Set.union_subset_iff]; rfl
/-- Monotonicity of `addAxioms` in the base logic `Λ`. -/
theorem addAxioms_mono_left {Λ₁ Λ₂ : ModalLogic P} (h : Λ₁ ≤ Λ₂)
    (X : Set (BimodalFormula P)) : Λ₁.addAxioms X ≤ Λ₂.addAxioms X :=
  addAxioms_le_iff.mpr ⟨h.trans (le_addAxioms_left Λ₂ X), subset_addAxioms_right Λ₂ X⟩
/-- Monotonicity of `addAxioms` in the adjoined axiom set `X`. -/
theorem addAxioms_mono_right (Λ : ModalLogic P) {X Y : Set (BimodalFormula P)} (h : X ⊆ Y) :
    Λ.addAxioms X ≤ Λ.addAxioms Y :=
  addAxioms_le_iff.mpr ⟨le_addAxioms_left Λ Y, h.trans (subset_addAxioms_right Λ Y)⟩
@[simp] theorem addAxioms_empty (Λ : ModalLogic P) : Λ.addAxioms ∅ = Λ :=
  le_antisymm (addAxioms_le_iff.mpr ⟨le_rfl, Set.empty_subset _⟩) (le_addAxioms_left Λ ∅)
/-- Iterated axiom extension `(Λ + X) + Y` coincides with `Λ + (X ∪ Y)`. -/
@[simp] theorem addAxioms_addAxioms (Λ : ModalLogic P) (X Y : Set (BimodalFormula P)) :
    (Λ.addAxioms X).addAxioms Y = Λ.addAxioms (X ∪ Y) := by
  refine le_antisymm ?_ ?_
  · rw [addAxioms_le_iff, addAxioms_le_iff]
    exact ⟨⟨le_addAxioms_left Λ (X ∪ Y),
      Set.subset_union_left.trans (subset_addAxioms_right Λ (X ∪ Y))⟩,
      Set.subset_union_right.trans (subset_addAxioms_right Λ (X ∪ Y))⟩
  · rw [addAxioms_le_iff, Set.union_subset_iff]
    exact ⟨(le_addAxioms_left Λ X).trans (le_addAxioms_left _ Y),
      (subset_addAxioms_right Λ X).trans (le_addAxioms_left _ Y), subset_addAxioms_right _ Y⟩

end Lattice

/-! ### Constructive and Intuitionistic Modal Logics (`CK`, `CKB`, `IK`, `IKB`, and Extensions) -/

section NamedLogics
open BimodalFormula
variable (P : Type u)

/-- Mendler and de Paiva's constructive modal logic `CK`. -/
def ckLogic : ModalLogic P := generate (intTautologies P ∪ kBoxSchema P ∪ kDiaSchema P)
lemma ckLogic_def : ckLogic P = generate (intTautologies P ∪ kBoxSchema P ∪ kDiaSchema P) := rfl
/-- Constructive symmetric modal logic `CKB := CK + {B_□, B_◇}`. -/
def ckbLogic : ModalLogic P := (ckLogic P).addAxioms (bBoxSchema P ∪ bDiaSchema P)
lemma ckbLogic_def : ckbLogic P = (ckLogic P).addAxioms (bBoxSchema P ∪ bDiaSchema P) := rfl
/-- Fischer Servi's intuitionistic modal logic `IK := CK + {FS, DP, N}`. -/
def ikLogic : ModalLogic P := (ckLogic P).addAxioms (fsSchema P ∪ dpSchema P ∪ nSchema P)
lemma ikLogic_def : ikLogic P = (ckLogic P).addAxioms (fsSchema P ∪ dpSchema P ∪ nSchema P) := rfl
/-- Simpson's intuitionistic symmetric modal logic `IKB := IK + {B_□, B_◇}`. -/
def ikbLogic : ModalLogic P := (ikLogic P).addAxioms (bBoxSchema P ∪ bDiaSchema P)
lemma ikbLogic_def : ikbLogic P = (ikLogic P).addAxioms (bBoxSchema P ∪ bDiaSchema P) := rfl
/-- Equivalent presentation `IKB = CKB + {FS, DP, N}`. -/
theorem ikbLogic_eq_ckbLogic_addAxioms :
    ikbLogic P = (ckbLogic P).addAxioms (fsSchema P ∪ dpSchema P ∪ nSchema P) := by
  rw [ikbLogic_def, ikLogic_def, ckbLogic_def, addAxioms_addAxioms, addAxioms_addAxioms,
    Set.union_comm]
/-- Constructive serial-symmetric modal logic `CDB := CKB + {D}`. -/
def cdbLogic : ModalLogic P := (ckbLogic P).addAxioms (dSchema P)
lemma cdbLogic_def : cdbLogic P = (ckbLogic P).addAxioms (dSchema P) := rfl
/-- Intuitionistic serial-symmetric modal logic `IDB := IKB + {D}`. -/
def idbLogic : ModalLogic P := (ikbLogic P).addAxioms (dSchema P)
lemma idbLogic_def : idbLogic P = (ikbLogic P).addAxioms (dSchema P) := rfl
/-- Constructive reflexive-symmetric modal logic `CTB := CKB + {T_□, T_◇}`. -/
def ctbLogic : ModalLogic P := (ckbLogic P).addAxioms (tBoxSchema P ∪ tDiaSchema P)
lemma ctbLogic_def : ctbLogic P = (ckbLogic P).addAxioms (tBoxSchema P ∪ tDiaSchema P) := rfl
/-- Intuitionistic reflexive-symmetric modal logic `ITB := IKB + {T_□, T_◇}`. -/
def itbLogic : ModalLogic P := (ikbLogic P).addAxioms (tBoxSchema P ∪ tDiaSchema P)
lemma itbLogic_def : itbLogic P = (ikbLogic P).addAxioms (tBoxSchema P ∪ tDiaSchema P) := rfl
/-- Constructive symmetric-Euclidean modal logic `CKB5 := CKB + {5_□, 5_◇}`. -/
def ckb5Logic : ModalLogic P := (ckbLogic P).addAxioms (fiveBoxSchema P ∪ fiveDiaSchema P)
lemma ckb5Logic_def :
    ckb5Logic P = (ckbLogic P).addAxioms (fiveBoxSchema P ∪ fiveDiaSchema P) := rfl
/-- Intuitionistic symmetric-Euclidean modal logic `IKB5 := IKB + {5_□, 5_◇}`. -/
def ikb5Logic : ModalLogic P := (ikbLogic P).addAxioms (fiveBoxSchema P ∪ fiveDiaSchema P)
lemma ikb5Logic_def :
    ikb5Logic P = (ikbLogic P).addAxioms (fiveBoxSchema P ∪ fiveDiaSchema P) := rfl
/-- Constructive `S5` modal logic `CS5 := CKB + {T_□, T_◇, 4_□, 4_◇, 5_□, 5_◇}`. -/
def cs5Logic : ModalLogic P := (ckbLogic P).addAxioms
  (tBoxSchema P ∪ tDiaSchema P ∪ fourBoxSchema P ∪
    fourDiaSchema P ∪ fiveBoxSchema P ∪ fiveDiaSchema P)
lemma cs5Logic_def : cs5Logic P = (ckbLogic P).addAxioms
    (tBoxSchema P ∪ tDiaSchema P ∪ fourBoxSchema P ∪ fourDiaSchema P ∪
      fiveBoxSchema P ∪ fiveDiaSchema P) := rfl
/-- Intuitionistic `S5` modal logic `IS5 := IKB + {T_□, T_◇, 4_□, 4_◇, 5_□, 5_◇}`. -/
def is5Logic : ModalLogic P := (ikbLogic P).addAxioms
  (tBoxSchema P ∪ tDiaSchema P ∪ fourBoxSchema P ∪
    fourDiaSchema P ∪ fiveBoxSchema P ∪ fiveDiaSchema P)
lemma is5Logic_def : is5Logic P = (ikbLogic P).addAxioms
    (tBoxSchema P ∪ tDiaSchema P ∪ fourBoxSchema P ∪ fourDiaSchema P ∪
      fiveBoxSchema P ∪ fiveDiaSchema P) := rfl

variable {P}
@[simp] theorem ckLogic_le_ckbLogic : ckLogic P ≤ ckbLogic P := le_addAxioms_left _ _
@[simp] theorem ckLogic_le_ikLogic : ckLogic P ≤ ikLogic P := le_addAxioms_left _ _
@[simp] theorem ikLogic_le_ikbLogic : ikLogic P ≤ ikbLogic P := le_addAxioms_left _ _
@[simp] theorem ckbLogic_le_ikbLogic : ckbLogic P ≤ ikbLogic P := by
  rw [ikbLogic_eq_ckbLogic_addAxioms]; exact le_addAxioms_left _ _
@[simp] theorem ckLogic_le_ikbLogic : ckLogic P ≤ ikbLogic P :=
  ckLogic_le_ckbLogic.trans ckbLogic_le_ikbLogic
@[simp] theorem ckbLogic_le_cdbLogic : ckbLogic P ≤ cdbLogic P := le_addAxioms_left _ _
@[simp] theorem cdbLogic_le_idbLogic : cdbLogic P ≤ idbLogic P :=
  addAxioms_mono_left ckbLogic_le_ikbLogic _
@[simp] theorem ckbLogic_le_ctbLogic : ckbLogic P ≤ ctbLogic P := le_addAxioms_left _ _
@[simp] theorem ctbLogic_le_itbLogic : ctbLogic P ≤ itbLogic P :=
  addAxioms_mono_left ckbLogic_le_ikbLogic _
@[simp] theorem ckbLogic_le_ckb5Logic : ckbLogic P ≤ ckb5Logic P := le_addAxioms_left _ _
@[simp] theorem ckb5Logic_le_ikb5Logic : ckb5Logic P ≤ ikb5Logic P :=
  addAxioms_mono_left ckbLogic_le_ikbLogic _
@[simp] theorem ckbLogic_le_cs5Logic : ckbLogic P ≤ cs5Logic P := le_addAxioms_left _ _
@[simp] theorem cs5Logic_le_is5Logic : cs5Logic P ≤ is5Logic P :=
  addAxioms_mono_left ckbLogic_le_ikbLogic _
@[simp] lemma bBoxAx_mem_ckbLogic (φ : BimodalFormula P) : bBoxAx φ ∈ ckbLogic P :=
  subset_addAxioms_right _ _ (Set.mem_union_left _ (bBoxAx_mem_bBoxSchema φ))
@[simp] lemma bDiaAx_mem_ckbLogic (φ : BimodalFormula P) : bDiaAx φ ∈ ckbLogic P :=
  subset_addAxioms_right _ _ (Set.mem_union_right _ (bDiaAx_mem_bDiaSchema φ))
@[simp] lemma fsAx_mem_ikLogic (φ ψ : BimodalFormula P) : fsAx φ ψ ∈ ikLogic P :=
  subset_addAxioms_right _ _ (Set.mem_union_left _ (Set.mem_union_left _ (fsAx_mem_fsSchema φ ψ)))
@[simp] lemma dpAx_mem_ikLogic (φ ψ : BimodalFormula P) : dpAx φ ψ ∈ ikLogic P :=
  subset_addAxioms_right _ _ (Set.mem_union_left _ (Set.mem_union_right _ (dpAx_mem_dpSchema φ ψ)))
@[simp] lemma nAx_mem_ikLogic : (nAx : BimodalFormula P) ∈ ikLogic P :=
  subset_addAxioms_right _ _ (Set.mem_union_right _ rfl)
@[simp] lemma bBoxAx_mem_ikbLogic (φ : BimodalFormula P) : bBoxAx φ ∈ ikbLogic P :=
  ckbLogic_le_ikbLogic (bBoxAx_mem_ckbLogic φ)
@[simp] lemma bDiaAx_mem_ikbLogic (φ : BimodalFormula P) : bDiaAx φ ∈ ikbLogic P :=
  ckbLogic_le_ikbLogic (bDiaAx_mem_ckbLogic φ)
@[simp] lemma fsAx_mem_ikbLogic (φ ψ : BimodalFormula P) : fsAx φ ψ ∈ ikbLogic P :=
  ikLogic_le_ikbLogic (fsAx_mem_ikLogic φ ψ)
@[simp] lemma dpAx_mem_ikbLogic (φ ψ : BimodalFormula P) : dpAx φ ψ ∈ ikbLogic P :=
  ikLogic_le_ikbLogic (dpAx_mem_ikLogic φ ψ)
@[simp] lemma nAx_mem_ikbLogic : (nAx : BimodalFormula P) ∈ ikbLogic P :=
  ikLogic_le_ikbLogic nAx_mem_ikLogic

end NamedLogics

/-! ### Syntactic Combinators Over Extensions of `CK` and Modus-Ponens Closure -/

section Combinators
open BimodalFormula
variable {P : Type u} {Λ : ModalLogic P}

/-- Every intuitionistic tautology instance belongs to any modal logic `Λ ≥ ckLogic P`. -/
theorem mem_of_intTautologies (hck : ckLogic P ≤ Λ) {φ : BimodalFormula P}
    (hφ : φ ∈ intTautologies P) : φ ∈ Λ :=
  hck (subset_generate _ (Set.mem_union_left _ (Set.mem_union_left _ hφ)))
/-- Any `IntProvable ∅ τ` embeds along `σ : Q → BimodalFormula P` into any `Λ ≥ ckLogic P`. -/
theorem embedBimodal_mem {Q : Type v} (hck : ckLogic P ≤ Λ) (σ : Q → BimodalFormula P)
    {τ : IntFormula Q} (hτ : IntProvable ∅ τ) : embedBimodal σ τ ∈ Λ :=
  mem_of_intTautologies hck (embedBimodal_mem_intTautologies σ hτ)
/-- Every `K_□` instance belongs to any modal logic `Λ ≥ ckLogic P`. -/
theorem kBox_mem (hck : ckLogic P ≤ Λ) (φ ψ : BimodalFormula P) : kBoxAx φ ψ ∈ Λ :=
  hck (subset_generate _ (Set.mem_union_left _ (Set.mem_union_right _ (kBoxAx_mem_kBoxSchema φ ψ))))
/-- Every `K_◇` instance belongs to any modal logic `Λ ≥ ckLogic P`. -/
theorem kDia_mem (hck : ckLogic P ≤ Λ) (φ ψ : BimodalFormula P) : kDiaAx φ ψ ∈ Λ :=
  hck (subset_generate _ (Set.mem_union_right _ (kDiaAx_mem_kDiaSchema φ ψ)))
private lemma axI1_mem (hck : ckLogic P ≤ Λ) (φ ψ : BimodalFormula P) : φ.imp (ψ.imp φ) ∈ Λ :=
  mem_of_intTautologies hck (axI1_mem_intTautologies φ ψ)
private lemma axI2_mem (hck : ckLogic P ≤ Λ) (φ ψ χ : BimodalFormula P) :
    (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)) ∈ Λ :=
  mem_of_intTautologies hck (axI2_mem_intTautologies φ ψ χ)
private lemma axC1_mem (hck : ckLogic P ≤ Λ) (φ ψ : BimodalFormula P) : (φ.and ψ).imp φ ∈ Λ :=
  mem_of_intTautologies hck (axC1_mem_intTautologies φ ψ)
private lemma axC2_mem (hck : ckLogic P ≤ Λ) (φ ψ : BimodalFormula P) : (φ.and ψ).imp ψ ∈ Λ :=
  mem_of_intTautologies hck (axC2_mem_intTautologies φ ψ)
private lemma axC3_mem (hck : ckLogic P ≤ Λ) (φ ψ : BimodalFormula P) :
    φ.imp (ψ.imp (φ.and ψ)) ∈ Λ := mem_of_intTautologies hck (axC3_mem_intTautologies φ ψ)
private lemma axD1_mem (hck : ckLogic P ≤ Λ) (φ ψ : BimodalFormula P) : φ.imp (φ.or ψ) ∈ Λ :=
  mem_of_intTautologies hck (axD1_mem_intTautologies φ ψ)
private lemma axD2_mem (hck : ckLogic P ≤ Λ) (φ ψ : BimodalFormula P) : ψ.imp (φ.or ψ) ∈ Λ :=
  mem_of_intTautologies hck (axD2_mem_intTautologies φ ψ)
private lemma axD3_mem (hck : ckLogic P ≤ Λ) (φ ψ χ : BimodalFormula P) :
    (φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)) ∈ Λ :=
  mem_of_intTautologies hck (axD3_mem_intTautologies φ ψ χ)
/-- Ex falso quodlibet `⊥ → φ ∈ Λ` for any `Λ ≥ ckLogic P`. -/
theorem efq_mem (hck : ckLogic P ≤ Λ) (φ : BimodalFormula P) : bot.imp φ ∈ Λ :=
  mem_of_intTautologies hck (axEFQ_mem_intTautologies φ)
/-- The intuitionistic tautology `⊥ → □⊥ ∈ Λ` for any `Λ ≥ ckLogic P`. -/
theorem bot_imp_box_bot_mem (hck : ckLogic P ≤ Λ) : (bot : BimodalFormula P).imp bot.box ∈ Λ :=
  efq_mem hck bot.box
/-- Verum `⊤ ∈ Λ` for any `Λ ≥ ckLogic P`. -/
theorem top_mem (hck : ckLogic P ≤ Λ) : (top : BimodalFormula P) ∈ Λ :=
  mem_of_intTautologies hck top_mem_intTautologies
/-- Reflexivity of implication `φ → φ ∈ Λ` for any `Λ ≥ ckLogic P`. -/
theorem imp_refl_mem (hck : ckLogic P ≤ Λ) (φ : BimodalFormula P) : φ.imp φ ∈ Λ :=
  embedBimodal_mem hck id (IntProvable.imp_refl (.var φ))
/-- Internalized modus ponens under a shared antecedent `θ` in any `Λ ≥ ckLogic P`. -/
theorem imp_mp_mem (hck : ckLogic P ≤ Λ) {θ φ ψ : BimodalFormula P}
    (himp : θ.imp (φ.imp ψ) ∈ Λ) (hφ : θ.imp φ ∈ Λ) : θ.imp ψ ∈ Λ :=
  Λ.mp hφ (Λ.mp himp (axI2_mem hck θ φ ψ))
/-- Transitivity of provable implication in any `Λ ≥ ckLogic P`. -/
theorem imp_trans_mem (hck : ckLogic P ≤ Λ) {φ ψ χ : BimodalFormula P}
    (h₁ : φ.imp ψ ∈ Λ) (h₂ : ψ.imp χ ∈ Λ) : φ.imp χ ∈ Λ :=
  imp_mp_mem hck (Λ.mp h₂ (axI1_mem hck (ψ.imp χ) φ)) h₁
/-- Permutation of antecedents `φ → (ψ → χ) ∈ Λ → ψ → (φ → χ) ∈ Λ` in any `Λ ≥ ckLogic P`. -/
theorem imp_swap_mem (hck : ckLogic P ≤ Λ) {φ ψ χ : BimodalFormula P}
    (h : φ.imp (ψ.imp χ) ∈ Λ) : ψ.imp (φ.imp χ) ∈ Λ := by
  have hτ : IntProvable (∅ : Set (IntFormula (BimodalFormula P)))
      (((IntFormula.var φ).imp ((IntFormula.var ψ).imp (IntFormula.var χ))).imp
        ((IntFormula.var ψ).imp ((IntFormula.var φ).imp (IntFormula.var χ)))) := by
    rw [← IntProvable.insert_iff, ← IntProvable.insert_iff, ← IntProvable.insert_iff]
    exact .mp (.mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ ∅))))
      (.hyp (Set.mem_insert _ _))) (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  exact Λ.mp h (embedBimodal_mem hck id hτ)
/-- Conjunction introduction in any `Λ ≥ ckLogic P`. -/
theorem and_intro_mem (hck : ckLogic P ≤ Λ) {φ ψ : BimodalFormula P}
    (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) : φ.and ψ ∈ Λ := Λ.mp hψ (Λ.mp hφ (axC3_mem hck φ ψ))
/-- Conjunction membership characterization `φ ∧ ψ ∈ Λ ↔ φ ∈ Λ ∧ ψ ∈ Λ` for `Λ ≥ ckLogic P`. -/
theorem and_mem_iff (hck : ckLogic P ≤ Λ) {φ ψ : BimodalFormula P} :
    φ.and ψ ∈ Λ ↔ φ ∈ Λ ∧ ψ ∈ Λ :=
  ⟨fun h ↦ ⟨Λ.mp h (axC1_mem hck φ ψ), Λ.mp h (axC2_mem hck φ ψ)⟩,
    fun ⟨hφ, hψ⟩ ↦ and_intro_mem hck hφ hψ⟩
/-- Universal property of conjunction `θ → (φ ∧ ψ) ∈ Λ ↔ θ → φ ∈ Λ ∧ θ → ψ ∈ Λ` for
`Λ ≥ ckLogic P`. -/
theorem imp_and_mem_iff (hck : ckLogic P ≤ Λ) {θ φ ψ : BimodalFormula P} :
    θ.imp (φ.and ψ) ∈ Λ ↔ θ.imp φ ∈ Λ ∧ θ.imp ψ ∈ Λ :=
  ⟨fun h ↦ ⟨imp_trans_mem hck h (axC1_mem hck φ ψ), imp_trans_mem hck h (axC2_mem hck φ ψ)⟩,
    fun ⟨h₁, h₂⟩ ↦ imp_mp_mem hck (imp_trans_mem hck h₁ (axC3_mem hck φ ψ)) h₂⟩
/-- Currying equivalence `(χ ∧ φ) → ψ ∈ Λ ↔ χ → (φ → ψ) ∈ Λ` for `Λ ≥ ckLogic P`. -/
theorem and_imp_mem_iff (hck : ckLogic P ≤ Λ) {χ φ ψ : BimodalFormula P} :
    (χ.and φ).imp ψ ∈ Λ ↔ χ.imp (φ.imp ψ) ∈ Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hτ : IntProvable (∅ : Set (IntFormula (BimodalFormula P)))
        ((((IntFormula.var χ).and (IntFormula.var φ)).imp (IntFormula.var ψ)).imp
          ((IntFormula.var χ).imp ((IntFormula.var φ).imp (IntFormula.var ψ)))) := by
      rw [← IntProvable.insert_iff]; exact IntProvable.and_imp_iff.mp (.hyp (Set.mem_insert _ ∅))
    exact Λ.mp h (embedBimodal_mem hck id hτ)
  · have hτ : IntProvable (∅ : Set (IntFormula (BimodalFormula P)))
        (((IntFormula.var χ).imp ((IntFormula.var φ).imp (IntFormula.var ψ))).imp
          (((IntFormula.var χ).and (IntFormula.var φ)).imp (IntFormula.var ψ))) := by
      rw [← IntProvable.insert_iff]; exact IntProvable.and_imp_iff.mpr (.hyp (Set.mem_insert _ ∅))
    exact Λ.mp h (embedBimodal_mem hck id hτ)
/-- Disjunction elimination equivalence `(φ ∨ ψ) → χ ∈ Λ ↔ φ → χ ∈ Λ ∧ ψ → χ ∈ Λ` for
`Λ ≥ ckLogic P`. -/
theorem or_imp_mem_iff (hck : ckLogic P ≤ Λ) {φ ψ χ : BimodalFormula P} :
    (φ.or ψ).imp χ ∈ Λ ↔ φ.imp χ ∈ Λ ∧ ψ.imp χ ∈ Λ :=
  ⟨fun h ↦ ⟨imp_trans_mem hck (axD1_mem hck φ ψ) h, imp_trans_mem hck (axD2_mem hck φ ψ) h⟩,
    fun ⟨h₁, h₂⟩ ↦ Λ.mp h₂ (Λ.mp h₁ (axD3_mem hck φ ψ χ))⟩
/-- Intuitionistic contraposition `(φ → ψ) → (¬ψ → ¬φ) ∈ Λ` for `Λ ≥ ckLogic P`. -/
theorem contrapos_mem (hck : ckLogic P ≤ Λ) (φ ψ : BimodalFormula P) :
    (φ.imp ψ).imp (ψ.neg.imp φ.neg) ∈ Λ :=
  embedBimodal_mem hck id (IntProvable.contrapos (.var φ) (.var ψ))
/-- Double-negation introduction `φ → ¬¬φ ∈ Λ` for `Λ ≥ ckLogic P`. -/
theorem double_neg_intro_mem (hck : ckLogic P ≤ Λ) (φ : BimodalFormula P) :
    φ.imp φ.neg.neg ∈ Λ := embedBimodal_mem hck id (IntProvable.double_neg_intro (.var φ))
/-- Monotonicity of `□` (`φ → ψ ∈ Λ → □φ → □ψ ∈ Λ`) via `Nec` and `K_□`. -/
theorem box_imp_of_imp (hck : ckLogic P ≤ Λ) {φ ψ : BimodalFormula P} (h : φ.imp ψ ∈ Λ) :
    φ.box.imp ψ.box ∈ Λ := Λ.mp (Λ.nec h) (kBox_mem hck φ ψ)
/-- Monotonicity of `◇` (`φ → ψ ∈ Λ → ◇φ → ◇ψ ∈ Λ`) via `Nec` and `K_◇`. -/
theorem dia_imp_of_imp (hck : ckLogic P ≤ Λ) {φ ψ : BimodalFormula P} (h : φ.imp ψ ∈ Λ) :
    φ.dia.imp ψ.dia ∈ Λ := Λ.mp (Λ.nec h) (kDia_mem hck φ ψ)
/-- Conjunction regularity of `□`: `(□φ ∧ □ψ) → □(φ ∧ ψ) ∈ Λ` for any `Λ ≥ ckLogic P`. -/
theorem box_and_mem (hck : ckLogic P ≤ Λ) (φ ψ : BimodalFormula P) :
    (φ.box.and ψ.box).imp (φ.and ψ).box ∈ Λ :=
  (and_imp_mem_iff hck).mpr
    (imp_trans_mem hck (box_imp_of_imp hck (axC3_mem hck φ ψ)) (kBox_mem hck ψ (φ.and ψ)))
/-- Projection from `conjList l` to any member `χ ∈ l` in `Λ ≥ ckLogic P`. -/
theorem conjList_imp_of_mem (hck : ckLogic P ≤ Λ) {l : List (BimodalFormula P)}
    {χ : BimodalFormula P} (hχ : χ ∈ l) : (conjList l).imp χ ∈ Λ := by
  induction l with
  | nil => cases hχ
  | cons a rest ih =>
    rcases List.mem_cons.mp hχ with rfl | hmem
    · exact axC1_mem hck χ (conjList rest)
    · exact imp_trans_mem hck (axC2_mem hck a (conjList rest)) (ih hmem)
/-- Universal property of `conjList l`: `θ → conjList l ∈ Λ ↔ ∀ χ ∈ l, θ → χ ∈ Λ`. -/
theorem imp_conjList_iff (hck : ckLogic P ≤ Λ) {θ : BimodalFormula P}
    {l : List (BimodalFormula P)} :
    θ.imp (conjList l) ∈ Λ ↔ ∀ χ ∈ l, θ.imp χ ∈ Λ := by
  induction l with
  | nil =>
    exact ⟨fun _ _ h ↦ False.elim (List.not_mem_nil h),
      fun _ ↦ Λ.mp (top_mem hck) (axI1_mem hck top θ)⟩
  | cons a rest ih =>
    rw [conjList_cons, imp_and_mem_iff hck, ih]
    exact ⟨fun ⟨ha, hrest⟩ χ hχ ↦ (List.mem_cons.mp hχ).elim (fun h ↦ h ▸ ha) (hrest χ),
      fun hall ↦ ⟨hall a List.mem_cons_self, fun χ hχ ↦ hall χ (List.mem_cons_of_mem a hχ)⟩⟩
/-- Distributing `□` across a finite conjunction list:
`conjList (l.map box) → □(conjList l) ∈ Λ` for `Λ ≥ ckLogic P`. -/
theorem conjList_map_box_imp_box_conjList (hck : ckLogic P ≤ Λ) (l : List (BimodalFormula P)) :
    (conjList (l.map box)).imp (conjList l).box ∈ Λ := by
  induction l with
  | nil => exact Λ.mp (Λ.nec (top_mem hck)) (axI1_mem hck top.box top)
  | cons a rest ih =>
    simp only [List.map_cons, conjList_cons]
    have hpair : (a.box.and (conjList (rest.map box))).imp (a.box.and (conjList rest).box) ∈ Λ :=
      (imp_and_mem_iff hck).mpr ⟨axC1_mem hck _ _, imp_trans_mem hck (axC2_mem hck _ _) ih⟩
    exact imp_trans_mem hck hpair (box_and_mem hck a (conjList rest))
/-- Regularity of `□` over finite conjunctions: if `conjList l → ψ ∈ Λ`, then
`conjList (l.map box) → □ψ ∈ Λ` for any `Λ ≥ ckLogic P`. -/
theorem box_conjList_imp (hck : ckLogic P ≤ Λ) {l : List (BimodalFormula P)}
    {ψ : BimodalFormula P} (h : (conjList l).imp ψ ∈ Λ) :
    (conjList (l.map box)).imp ψ.box ∈ Λ :=
  imp_trans_mem hck (conjList_map_box_imp_box_conjList hck l) (box_imp_of_imp hck h)

/-- Closure of `(Λ : Set (BimodalFormula P)) ∪ S` under modus ponens (`MP`) alone, without
necessitation. -/
def mpClosure (Λ : ModalLogic P) (S : Set (BimodalFormula P)) : Set (BimodalFormula P) :=
  {φ | MpDeriv ((Λ : Set (BimodalFormula P)) ∪ S) φ}
lemma mpClosure_def (Λ : ModalLogic P) (S : Set (BimodalFormula P)) :
    Λ.mpClosure S = {φ | MpDeriv ((Λ : Set (BimodalFormula P)) ∪ S) φ} := rfl
@[grind =] lemma mem_mpClosure_iff {S : Set (BimodalFormula P)} {φ : BimodalFormula P} :
    φ ∈ Λ.mpClosure S ↔ MpDeriv ((Λ : Set (BimodalFormula P)) ∪ S) φ := Iff.rfl
/-- Every theorem of `Λ` lies in `Λ.mpClosure S`. -/
theorem subset_mpClosure_left (Λ : ModalLogic P) (S : Set (BimodalFormula P)) :
    (Λ : Set (BimodalFormula P)) ⊆ Λ.mpClosure S := fun _ hφ ↦ .hyp (Set.mem_union_left _ hφ)
/-- Every generator in `S` lies in `Λ.mpClosure S`. -/
theorem subset_mpClosure_right (Λ : ModalLogic P) (S : Set (BimodalFormula P)) :
    S ⊆ Λ.mpClosure S := fun _ hφ ↦ .hyp (Set.mem_union_right _ hφ)
/-- `Λ.mpClosure S` is closed under modus ponens. -/
theorem mp_mpClosure {S : Set (BimodalFormula P)} {φ ψ : BimodalFormula P}
    (hφ : φ ∈ Λ.mpClosure S) (himp : φ.imp ψ ∈ Λ.mpClosure S) : ψ ∈ Λ.mpClosure S :=
  .mp himp hφ
/-- Monotonicity of `Λ.mpClosure` in the set of hypotheses `S`. -/
theorem mpClosure_mono {S T : Set (BimodalFormula P)} (h : S ⊆ T) :
    Λ.mpClosure S ⊆ Λ.mpClosure T := fun _ hφ ↦ hφ.mono (Set.union_subset_union_right _ h)
/-- Universal property of `Λ.mpClosure S` as the least modus-ponens-closed set containing
`Λ` and `S`. -/
theorem mpClosure_subset_iff {S T : Set (BimodalFormula P)}
    (hmp : ∀ ⦃φ ψ : BimodalFormula P⦄, φ ∈ T → φ.imp ψ ∈ T → ψ ∈ T) :
    Λ.mpClosure S ⊆ T ↔ (Λ : Set (BimodalFormula P)) ⊆ T ∧ S ⊆ T := by
  refine ⟨fun h ↦ ⟨(subset_mpClosure_left Λ S).trans h, (subset_mpClosure_right Λ S).trans h⟩,
    fun ⟨hΛ, hS⟩ φ hφ ↦ ?_⟩
  induction hφ with
  | hyp hm => exact hm.elim (fun h ↦ hΛ h) (fun h ↦ hS h)
  | mp _ _ ihimp ihφ => exact hmp ihφ ihimp
/-- If `S` already contains `Λ` and is closed under modus ponens, then `Λ.mpClosure S = S`. -/
theorem mpClosure_eq_of_mp_closed {S : Set (BimodalFormula P)}
    (hΛ : (Λ : Set (BimodalFormula P)) ⊆ S)
    (hmp : ∀ ⦃φ ψ : BimodalFormula P⦄, φ ∈ S → φ.imp ψ ∈ S → ψ ∈ S) :
    Λ.mpClosure S = S :=
  Set.Subset.antisymm ((mpClosure_subset_iff hmp).mpr ⟨hΛ, Set.Subset.rfl⟩)
    (subset_mpClosure_right Λ S)
/-- Idempotence of `Λ.mpClosure`. -/
@[simp] theorem mpClosure_idem (Λ : ModalLogic P) (S : Set (BimodalFormula P)) :
    Λ.mpClosure (Λ.mpClosure S) = Λ.mpClosure S :=
  mpClosure_eq_of_mp_closed (subset_mpClosure_left Λ S) fun _ _ hφ himp ↦ mp_mpClosure hφ himp
/-- Deduction theorem for `Λ.mpClosure` over any modal logic `Λ ≥ ckLogic P`:
`ψ ∈ Λ.mpClosure (insert φ S) ↔ φ → ψ ∈ Λ.mpClosure S`. -/
theorem mem_mpClosure_insert_iff (hck : ckLogic P ≤ Λ) {S : Set (BimodalFormula P)}
    {φ ψ : BimodalFormula P} :
    ψ ∈ Λ.mpClosure (insert φ S) ↔ φ.imp ψ ∈ Λ.mpClosure S := by
  refine ⟨fun h ↦ ?_, fun h ↦ mp_mpClosure (subset_mpClosure_right Λ _ (Set.mem_insert φ S))
    (mpClosure_mono (Set.subset_insert φ S) h)⟩
  induction h with
  | @hyp θ hm =>
    rcases hm with hΛ | hins
    · exact subset_mpClosure_left Λ S (Λ.mp hΛ (axI1_mem hck θ φ))
    · rcases Set.mem_insert_iff.mp hins with rfl | hS
      · exact subset_mpClosure_left Λ S (imp_refl_mem hck θ)
      · exact mp_mpClosure (subset_mpClosure_right Λ S hS)
          (subset_mpClosure_left Λ S (axI1_mem hck θ φ))
  | @mp α β _ _ ihimp ihα =>
    exact mp_mpClosure ihα (mp_mpClosure ihimp (subset_mpClosure_left Λ S (axI2_mem hck φ α β)))
/-- Every finite conjunction `conjList l` of elements of `S` lies in `Λ.mpClosure S` for
`Λ ≥ ckLogic P`. -/
theorem conjList_mem_mpClosure (hck : ckLogic P ≤ Λ) {S : Set (BimodalFormula P)}
    {l : List (BimodalFormula P)} (hl : ∀ χ ∈ l, χ ∈ S) :
    conjList l ∈ Λ.mpClosure S := by
  induction l with
  | nil => exact subset_mpClosure_left Λ S (top_mem hck)
  | cons a rest ih =>
    have ha : a ∈ Λ.mpClosure S := subset_mpClosure_right Λ S (hl a List.mem_cons_self)
    have hrest : conjList rest ∈ Λ.mpClosure S :=
      ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem a hχ)
    exact mp_mpClosure hrest
      (mp_mpClosure ha (subset_mpClosure_left Λ S (axC3_mem hck a (conjList rest))))
/-- Finite-conjunction characterization of `Λ.mpClosure S` for `Λ ≥ ckLogic P`:
`ψ ∈ Λ.mpClosure S` iff there is a finite list `l` of formulas in `S` with
`conjList l → ψ ∈ Λ`. -/
theorem mem_mpClosure_iff_exists_conjList (hck : ckLogic P ≤ Λ) {S : Set (BimodalFormula P)}
    {ψ : BimodalFormula P} :
    ψ ∈ Λ.mpClosure S ↔
      ∃ l : List (BimodalFormula P), (∀ χ ∈ l, χ ∈ S) ∧ (conjList l).imp ψ ∈ Λ := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hl, himp⟩ ↦
    mp_mpClosure (conjList_mem_mpClosure hck hl) (subset_mpClosure_left Λ S himp)⟩
  induction h with
  | @hyp θ hm =>
    rcases hm with hΛ | hS
    · exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), Λ.mp hΛ (axI1_mem hck θ top)⟩
    · exact ⟨[θ], fun χ hχ ↦ (List.mem_singleton.mp hχ) ▸ hS, axC1_mem hck θ top⟩
  | @mp α β _ _ ihimp ihα =>
    rcases ihimp with ⟨l₁, hl₁, himp₁⟩; rcases ihα with ⟨l₂, hl₂, himp₂⟩
    refine ⟨l₁ ++ l₂, fun χ hχ ↦ (List.mem_append.mp hχ).elim (hl₁ χ) (hl₂ χ), ?_⟩
    have h₁ : (conjList (l₁ ++ l₂)).imp (conjList l₁) ∈ Λ :=
      (imp_conjList_iff hck).mpr fun χ hχ ↦ conjList_imp_of_mem hck (List.mem_append_left l₂ hχ)
    have h₂ : (conjList (l₁ ++ l₂)).imp (conjList l₂) ∈ Λ :=
      (imp_conjList_iff hck).mpr fun χ hχ ↦ conjList_imp_of_mem hck (List.mem_append_right l₁ hχ)
    exact imp_mp_mem hck (imp_trans_mem hck h₁ himp₁) (imp_trans_mem hck h₂ himp₂)

end Combinators
end ModalLogic

/-! ### `CK`-Frames, `CK`-Models, Satisfaction, Confluence, and Semantic Validity -/

/-- A `CK`-frame `⟨W, W^⊥, ⪯, R⟩` over world carrier `W : Type w` consists of a set `fallible` of
fallible worlds, a reflexive-transitive intuitionistic relation `le` (`⪯`), and a modal relation
`rel` (`R`) such that `fallible` persists upward along both `le` and `rel`. -/
@[ext]
structure CKFrame (W : Type w) where
  /-- Set of fallible (exploding) worlds `W^⊥ ⊆ W`. -/
  fallible : Set W
  /-- Reflexive and transitive intuitionistic relation `⪯` on `W`. -/
  le : W → W → Prop
  /-- Modal accessibility relation `R` on `W`. -/
  rel : W → W → Prop
  /-- Reflexivity of `le` (`∀ w, w ⪯ w`). -/
  le_refl : ∀ w : W, le w w
  /-- Transitivity of `le` (`w ⪯ v → v ⪯ u → w ⪯ u`). -/
  le_trans : ∀ {w v u : W}, le w v → le v u → le w u
  /-- Persistence of `fallible` along `le` (`w ∈ W^⊥ → w ⪯ v → v ∈ W^⊥`). -/
  fallible_le : ∀ {w v : W}, w ∈ fallible → le w v → v ∈ fallible
  /-- Persistence of `fallible` along `rel` (`w ∈ W^⊥ → w R v → v ∈ W^⊥`). -/
  fallible_rel : ∀ {w v : W}, w ∈ fallible → rel w v → v ∈ fallible

namespace CKFrame
section FrameProperties
variable {W : Type w}

/-- Canonical discrete `CKFrame W` with empty fallible set, `le = Eq`, and empty modal relation. -/
instance instInhabited : Inhabited (CKFrame W) :=
  ⟨{ fallible := ∅, le := Eq, rel := fun _ _ ↦ False, le_refl := fun _ ↦ rfl,
     le_trans := fun h₁ h₂ ↦ h₁.trans h₂, fallible_le := fun h _ ↦ h,
     fallible_rel := fun h _ ↦ h }⟩
/-- `Std.Refl` instance for the intuitionistic preorder `F.le` of any `CKFrame`. -/
instance instStdReflLe (F : CKFrame W) : Std.Refl F.le := ⟨F.le_refl⟩
/-- Standard forward confluence (`F1` / forth-up confluence): `w R v` and `w ⪯ w'` imply there
exists `v'` with `v ⪯ v'` and `w' R v'`. -/
def IsForwardConfluent (F : CKFrame W) : Prop :=
  ∀ ⦃w v w' : W⦄, F.rel w v → F.le w w' → ∃ v' : W, F.le v v' ∧ F.rel w' v'
lemma isForwardConfluent_def (F : CKFrame W) : F.IsForwardConfluent =
    ∀ ⦃w v w' : W⦄, F.rel w v → F.le w w' → ∃ v' : W, F.le v v' ∧ F.rel w' v' := rfl
@[grind =] lemma isForwardConfluent_iff {F : CKFrame W} : F.IsForwardConfluent ↔
    ∀ ⦃w v w' : W⦄, F.rel w v → F.le w w' → ∃ v' : W, F.le v v' ∧ F.rel w' v' := Iff.rfl
/-- Literal confluence variant requiring `v ⪯ w' ∧ w' R v'` instead of `v ⪯ v' ∧ w' R v'`,
included for formal comparison. -/
def IsLiteralForwardConfluent (F : CKFrame W) : Prop :=
  ∀ ⦃w v w' : W⦄, F.rel w v → F.le w w' → ∃ v' : W, F.le v w' ∧ F.rel w' v'
lemma isLiteralForwardConfluent_def (F : CKFrame W) : F.IsLiteralForwardConfluent =
    ∀ ⦃w v w' : W⦄, F.rel w v → F.le w w' → ∃ v' : W, F.le v w' ∧ F.rel w' v' := rfl
@[grind =] lemma isLiteralForwardConfluent_iff {F : CKFrame W} : F.IsLiteralForwardConfluent ↔
    ∀ ⦃w v w' : W⦄, F.rel w v → F.le w w' → ∃ v' : W, F.le v w' ∧ F.rel w' v' := Iff.rfl
/-- Backward confluence (`F2` / back-up confluence): `w R v` and `v ⪯ v'` imply there exists `w'`
with `w ⪯ w'` and `w' R v'`. -/
def IsBackwardConfluent (F : CKFrame W) : Prop :=
  ∀ ⦃w v v' : W⦄, F.rel w v → F.le v v' → ∃ w' : W, F.le w w' ∧ F.rel w' v'
lemma isBackwardConfluent_def (F : CKFrame W) : F.IsBackwardConfluent =
    ∀ ⦃w v v' : W⦄, F.rel w v → F.le v v' → ∃ w' : W, F.le w w' ∧ F.rel w' v' := rfl
@[grind =] lemma isBackwardConfluent_iff {F : CKFrame W} : F.IsBackwardConfluent ↔
    ∀ ⦃w v v' : W⦄, F.rel w v → F.le v v' → ∃ w' : W, F.le w w' ∧ F.rel w' v' := Iff.rfl
/-- A `CK`-frame is a `CKB`-frame if `R` is symmetric, forward confluent, and backward confluent. -/
def IsCKBFrame (F : CKFrame W) : Prop :=
  Std.Symm F.rel ∧ F.IsForwardConfluent ∧ F.IsBackwardConfluent
lemma isCKBFrame_def (F : CKFrame W) :
    F.IsCKBFrame = (Std.Symm F.rel ∧ F.IsForwardConfluent ∧ F.IsBackwardConfluent) := rfl
@[grind =] lemma isCKBFrame_iff {F : CKFrame W} :
    F.IsCKBFrame ↔ Std.Symm F.rel ∧ F.IsForwardConfluent ∧ F.IsBackwardConfluent := Iff.rfl
/-- A `CK`-frame is an `IK`-frame if `W^⊥ = ∅` and `R` is forward and backward confluent. -/
def IsIKFrame (F : CKFrame W) : Prop :=
  F.fallible = ∅ ∧ F.IsForwardConfluent ∧ F.IsBackwardConfluent
lemma isIKFrame_def (F : CKFrame W) :
    F.IsIKFrame = (F.fallible = ∅ ∧ F.IsForwardConfluent ∧ F.IsBackwardConfluent) := rfl
@[grind =] lemma isIKFrame_iff {F : CKFrame W} :
    F.IsIKFrame ↔ F.fallible = ∅ ∧ F.IsForwardConfluent ∧ F.IsBackwardConfluent := Iff.rfl
/-- A `CK`-frame is an `IKB`-frame if it is an `IK`-frame with symmetric modal relation `R`. -/
def IsIKBFrame (F : CKFrame W) : Prop := F.IsIKFrame ∧ Std.Symm F.rel
lemma isIKBFrame_def (F : CKFrame W) : F.IsIKBFrame = (F.IsIKFrame ∧ Std.Symm F.rel) := rfl
@[grind =] lemma isIKBFrame_iff {F : CKFrame W} :
    F.IsIKBFrame ↔ F.IsIKFrame ∧ Std.Symm F.rel := Iff.rfl
/-- Frame-level equivalence between `IsIKBFrame` and `IsCKBFrame ∧ fallible = ∅`. -/
theorem isIKBFrame_iff_isCKBFrame_and_fallible_eq_empty {F : CKFrame W} :
    F.IsIKBFrame ↔ F.IsCKBFrame ∧ F.fallible = ∅ := by
  rw [isIKBFrame_iff, isIKFrame_iff, isCKBFrame_iff]; tauto
/-- Symmetry extraction from `CKFrame.IsCKBFrame`. -/
lemma IsCKBFrame.rel_symm {F : CKFrame W} (h : F.IsCKBFrame) {w v : W} :
    F.rel w v → F.rel v w := h.1.symm w v
/-- Symmetry extraction from `CKFrame.IsIKBFrame`. -/
lemma IsIKBFrame.rel_symm {F : CKFrame W} (h : F.IsIKBFrame) {w v : W} :
    F.rel w v → F.rel v w := h.2.symm w v

end FrameProperties
end CKFrame

/-- A Mendler–de Paiva `CK`-model `M = ⟨W, W^⊥, ⪯, R, V⟩` over propositional variables
`P : Type u` and possible worlds `W : Type w` extends a `CKFrame W` with an intuitionistically
persistent valuation `val : P → Set W` containing `fallible` at every proposition symbol. -/
@[ext]
structure CKModel (P : Type u) (W : Type w) extends CKFrame W where
  /-- Valuation `V : Prop → P(W)` assigning a truth set to each atomic variable. -/
  val : P → Set W
  /-- Intuitionistic persistence of `val` along `le`: `w ⪯ v → w ∈ V(p) → v ∈ V(p)`. -/
  val_mono : ∀ {p : P} {w v : W}, le w v → w ∈ val p → v ∈ val p
  /-- Fallible explosion on atoms: `W^⊥ ⊆ V(p)` for every `p : P`. -/
  fallible_sub_val : ∀ (p : P), fallible ⊆ val p

namespace CKFrame
/-- Minimal `CKModel` over a `CKFrame F` sending every propositional atom to `F.fallible`. -/
def botModel (P : Type u) {W : Type w} (F : CKFrame W) : CKModel P W where
  toCKFrame := F; val _ := F.fallible; val_mono hwv hw := F.fallible_le hw hwv
  fallible_sub_val _ := Set.Subset.rfl
@[simp] lemma botModel_toCKFrame (P : Type u) {W : Type w} (F : CKFrame W) :
    (F.botModel P).toCKFrame = F := rfl
@[simp] lemma botModel_val (P : Type u) {W : Type w} (F : CKFrame W) (p : P) :
    (F.botModel P).val p = F.fallible := rfl
/-- Maximal `CKModel` over a `CKFrame F` sending every propositional atom to `Set.univ`. -/
def topModel (P : Type u) {W : Type w} (F : CKFrame W) : CKModel P W where
  toCKFrame := F; val _ := Set.univ; val_mono _ _ := trivial; fallible_sub_val _ _ _ := trivial
@[simp] lemma topModel_toCKFrame (P : Type u) {W : Type w} (F : CKFrame W) :
    (F.topModel P).toCKFrame = F := rfl
@[simp] lemma topModel_val (P : Type u) {W : Type w} (F : CKFrame W) (p : P) :
    (F.topModel P).val p = Set.univ := rfl
end CKFrame

namespace CKModel
section Satisfaction
variable {P : Type u} {W : Type w}

/-- `CKModel P W` is inhabited via `CKFrame.botModel` over the default `CKFrame W`. -/
instance instInhabited : Inhabited (CKModel P W) := ⟨CKFrame.botModel P (default : CKFrame W)⟩
/-- Mendler–de Paiva formula satisfaction `M, w ⊨ φ` in a `CKModel P W`, with the standard
intuitionistic fallible-world `◇` clause. -/
def Satisfies (M : CKModel P W) : W → BimodalFormula P → Prop
  | w, .var p => w ∈ M.val p
  | w, .bot => w ∈ M.fallible
  | w, .and φ ψ => M.Satisfies w φ ∧ M.Satisfies w ψ
  | w, .or φ ψ => M.Satisfies w φ ∨ M.Satisfies w ψ
  | w, .imp φ ψ => ∀ v : W, M.le w v → M.Satisfies v φ → M.Satisfies v ψ
  | w, .box φ => ∀ v u : W, M.le w v → M.rel v u → M.Satisfies u φ
  | w, .dia φ => ∀ v : W, M.le w v → v ∈ M.fallible ∨ ∃ u : W, M.rel v u ∧ M.Satisfies u φ
lemma satisfies_def (M : CKModel P W) (w : W) (φ : BimodalFormula P) :
    M.Satisfies w φ = match φ with
      | .var p => w ∈ M.val p | .bot => w ∈ M.fallible
      | .and a b => M.Satisfies w a ∧ M.Satisfies w b
      | .or a b => M.Satisfies w a ∨ M.Satisfies w b
      | .imp a b => ∀ v : W, M.le w v → M.Satisfies v a → M.Satisfies v b
      | .box a => ∀ v u : W, M.le w v → M.rel v u → M.Satisfies u a
      | .dia a =>
        ∀ v : W, M.le w v → v ∈ M.fallible ∨ ∃ u : W, M.rel v u ∧ M.Satisfies u a := by
  cases φ <;> rfl
@[simp, grind =] lemma satisfies_var (M : CKModel P W) (w : W) (p : P) :
    M.Satisfies w (.var p) ↔ w ∈ M.val p := Iff.rfl
@[simp, grind =] lemma satisfies_bot (M : CKModel P W) (w : W) :
    M.Satisfies w .bot ↔ w ∈ M.fallible := Iff.rfl
@[simp, grind =] lemma satisfies_and (M : CKModel P W) (w : W) (φ ψ : BimodalFormula P) :
    M.Satisfies w (φ.and ψ) ↔ M.Satisfies w φ ∧ M.Satisfies w ψ := Iff.rfl
@[simp, grind =] lemma satisfies_or (M : CKModel P W) (w : W) (φ ψ : BimodalFormula P) :
    M.Satisfies w (φ.or ψ) ↔ M.Satisfies w φ ∨ M.Satisfies w ψ := Iff.rfl
@[simp, grind =] lemma satisfies_imp (M : CKModel P W) (w : W) (φ ψ : BimodalFormula P) :
    M.Satisfies w (φ.imp ψ) ↔ ∀ v : W, M.le w v → M.Satisfies v φ → M.Satisfies v ψ := Iff.rfl
@[simp, grind =] lemma satisfies_box (M : CKModel P W) (w : W) (φ : BimodalFormula P) :
    M.Satisfies w φ.box ↔ ∀ v u : W, M.le w v → M.rel v u → M.Satisfies u φ := Iff.rfl
@[simp, grind =] lemma satisfies_dia (M : CKModel P W) (w : W) (φ : BimodalFormula P) :
    M.Satisfies w φ.dia ↔
      ∀ v : W, M.le w v → v ∈ M.fallible ∨ ∃ u : W, M.rel v u ∧ M.Satisfies u φ := Iff.rfl
@[simp, grind =] lemma satisfies_neg (M : CKModel P W) (w : W) (φ : BimodalFormula P) :
    M.Satisfies w φ.neg ↔ ∀ v : W, M.le w v → M.Satisfies v φ → v ∈ M.fallible := Iff.rfl
@[simp] lemma satisfies_top (M : CKModel P W) (w : W) : M.Satisfies w .top := fun _ _ hv ↦ hv
@[simp, grind =] lemma satisfies_biimp (M : CKModel P W) (w : W) (φ ψ : BimodalFormula P) :
    M.Satisfies w (φ.biimp ψ) ↔
      (∀ v : W, M.le w v → M.Satisfies v φ → M.Satisfies v ψ) ∧
        (∀ v : W, M.le w v → M.Satisfies v ψ → M.Satisfies v φ) := Iff.rfl
@[simp, grind =] lemma satisfies_conjList (M : CKModel P W) (w : W)
    (l : List (BimodalFormula P)) :
    M.Satisfies w (BimodalFormula.conjList l) ↔ ∀ φ ∈ l, M.Satisfies w φ := by
  induction l with | nil => simp | cons a rest ih => simp [ih]
@[simp, grind =] lemma satisfies_disjList (M : CKModel P W) (w : W)
    (l : List (BimodalFormula P)) :
    M.Satisfies w (BimodalFormula.disjList l) ↔
      w ∈ M.fallible ∨ ∃ φ ∈ l, M.Satisfies w φ := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [BimodalFormula.disjList_cons, satisfies_or, ih, List.mem_cons, exists_eq_or_imp]
    tauto
/-- Intuitionistic monotonicity of satisfaction along `le` (`w ⪯ v → M, w ⊨ φ → M, v ⊨ φ`) for
every bimodal formula `φ`. -/
theorem Satisfies.mono {M : CKModel P W} {w v : W} {φ : BimodalFormula P}
    (hwv : M.le w v) (h : M.Satisfies w φ) : M.Satisfies v φ := by
  induction φ generalizing w v with
  | var p => exact M.val_mono hwv h
  | bot => exact M.fallible_le h hwv
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hwv h.1, ih₂ hwv h.2⟩
  | or _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ hwv h₁)) (fun h₂ ↦ Or.inr (ih₂ hwv h₂))
  | imp _ _ _ _ => exact fun u hvu hu ↦ h u (M.le_trans hwv hvu) hu
  | box _ _ => exact fun u z hvu huz ↦ h u z (M.le_trans hwv hvu) huz
  | dia _ _ => exact fun u hvu ↦ h u (M.le_trans hwv hvu)
/-- Intuitionistic explosion on fallible worlds (`w ∈ W^⊥ → M, w ⊨ φ`) for every bimodal formula
`φ`. -/
theorem satisfies_of_mem_fallible {M : CKModel P W} {w : W} (hw : w ∈ M.fallible)
    (φ : BimodalFormula P) : M.Satisfies w φ := by
  induction φ generalizing w with
  | var p => exact M.fallible_sub_val p hw
  | bot => exact hw
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hw, ih₂ hw⟩
  | or _ _ ih₁ _ => exact Or.inl (ih₁ hw)
  | imp _ ψ _ ihψ => exact fun v hwv _ ↦ ihψ (M.fallible_le hw hwv)
  | box φ ihφ => exact fun v u hwv hvu ↦ ihφ (M.fallible_rel (M.fallible_le hw hwv) hvu)
  | dia _ _ => exact fun v hwv ↦ Or.inl (M.fallible_le hw hwv)
/-- Soundness of intuitionistic tautology instances: every `θ ∈ intTautologies P` is satisfied at
every world of every `CKModel P W`. -/
theorem satisfies_of_mem_intTautologies (M : CKModel P W) {θ : BimodalFormula P}
    (hθ : θ ∈ BimodalFormula.intTautologies P) (w : W) : M.Satisfies w θ := by
  have hsub : BimodalFormula.intTautologies P ⊆ {χ | ∀ u : W, M.Satisfies u χ} := by
    refine BimodalFormula.intTautologies_subset_of_hilbertAxioms
      (fun _ _ hφ himp u ↦ himp u u (M.le_refl u) (hφ u))
      (fun _ _ _ _ _ hv _ hvz _ ↦ Satisfies.mono hvz hv)
      (fun _ _ _ _ _ _ hv₁ _ hvz hv₂ s hzs hs ↦
        hv₁ s (M.le_trans hvz hzs) hs s (M.le_refl s) (hv₂ s hzs hs))
      (fun _ _ _ _ _ hv ↦ hv.1) (fun _ _ _ _ _ hv ↦ hv.2)
      (fun _ _ _ _ _ hv _ hvz hz ↦ ⟨Satisfies.mono hvz hv, hz⟩)
      (fun _ _ _ _ _ hv ↦ Or.inl hv) (fun _ _ _ _ _ hv ↦ Or.inr hv)
      (fun _ _ _ _ _ _ h₁ _ hvz h₂ s hzs h₃ ↦
        h₃.elim (fun hφ ↦ h₁ s (M.le_trans hvz hzs) hφ) (fun hψ ↦ h₂ s hzs hψ))
      (fun _ _ _ _ hv ↦ satisfies_of_mem_fallible hv _)
  exact hsub hθ w

/-- Literal `◇`-satisfaction variant omitting both the intuitionistic bound `w ⪯ v` and the
fallible-world disjunct `v ∈ W^⊥`. -/
def SatisfiesLiteralDia (M : CKModel P W) : W → BimodalFormula P → Prop
  | w, .var p => w ∈ M.val p | w, .bot => w ∈ M.fallible
  | w, .and φ ψ => M.SatisfiesLiteralDia w φ ∧ M.SatisfiesLiteralDia w ψ
  | w, .or φ ψ => M.SatisfiesLiteralDia w φ ∨ M.SatisfiesLiteralDia w ψ
  | w, .imp φ ψ => ∀ v : W, M.le w v → M.SatisfiesLiteralDia v φ → M.SatisfiesLiteralDia v ψ
  | w, .box φ => ∀ v u : W, M.le w v → M.rel v u → M.SatisfiesLiteralDia u φ
  | _, .dia φ => ∀ v : W, ∃ u : W, M.rel v u ∧ M.SatisfiesLiteralDia u φ
lemma satisfiesLiteralDia_def (M : CKModel P W) (w : W) (φ : BimodalFormula P) :
    M.SatisfiesLiteralDia w φ = match φ with
      | .var p => w ∈ M.val p | .bot => w ∈ M.fallible
      | .and a b => M.SatisfiesLiteralDia w a ∧ M.SatisfiesLiteralDia w b
      | .or a b => M.SatisfiesLiteralDia w a ∨ M.SatisfiesLiteralDia w b
      | .imp a b => ∀ v : W, M.le w v → M.SatisfiesLiteralDia v a → M.SatisfiesLiteralDia v b
      | .box a => ∀ v u : W, M.le w v → M.rel v u → M.SatisfiesLiteralDia u a
      | .dia a => ∀ v : W, ∃ u : W, M.rel v u ∧ M.SatisfiesLiteralDia u a := by
  cases φ <;> rfl
@[simp] lemma satisfiesLiteralDia_var (M : CKModel P W) (w : W) (p : P) :
    M.SatisfiesLiteralDia w (.var p) ↔ w ∈ M.val p := Iff.rfl
@[simp] lemma satisfiesLiteralDia_bot (M : CKModel P W) (w : W) :
    M.SatisfiesLiteralDia w .bot ↔ w ∈ M.fallible := Iff.rfl
@[simp] lemma satisfiesLiteralDia_and (M : CKModel P W) (w : W) (φ ψ : BimodalFormula P) :
    M.SatisfiesLiteralDia w (φ.and ψ) ↔
      M.SatisfiesLiteralDia w φ ∧ M.SatisfiesLiteralDia w ψ := Iff.rfl
@[simp] lemma satisfiesLiteralDia_or (M : CKModel P W) (w : W) (φ ψ : BimodalFormula P) :
    M.SatisfiesLiteralDia w (φ.or ψ) ↔
      M.SatisfiesLiteralDia w φ ∨ M.SatisfiesLiteralDia w ψ := Iff.rfl
@[simp] lemma satisfiesLiteralDia_imp (M : CKModel P W) (w : W) (φ ψ : BimodalFormula P) :
    M.SatisfiesLiteralDia w (φ.imp ψ) ↔
      ∀ v : W, M.le w v → M.SatisfiesLiteralDia v φ → M.SatisfiesLiteralDia v ψ := Iff.rfl
@[simp] lemma satisfiesLiteralDia_box (M : CKModel P W) (w : W) (φ : BimodalFormula P) :
    M.SatisfiesLiteralDia w φ.box ↔
      ∀ v u : W, M.le w v → M.rel v u → M.SatisfiesLiteralDia u φ := Iff.rfl
@[simp] lemma satisfiesLiteralDia_dia (M : CKModel P W) (w : W) (φ : BimodalFormula P) :
    M.SatisfiesLiteralDia w φ.dia ↔
      ∀ v : W, ∃ u : W, M.rel v u ∧ M.SatisfiesLiteralDia u φ := Iff.rfl

/-- Alternative `◇`-satisfaction clause restoring `w ⪯ v` while omitting the fallible-world
disjunct `v ∈ W^⊥` (failing explosion `⊥ → ◇⊥` when fallible worlds lack `R`-successors). -/
def SatisfiesNoFallibleDia (M : CKModel P W) : W → BimodalFormula P → Prop
  | w, .var p => w ∈ M.val p | w, .bot => w ∈ M.fallible
  | w, .and φ ψ => M.SatisfiesNoFallibleDia w φ ∧ M.SatisfiesNoFallibleDia w ψ
  | w, .or φ ψ => M.SatisfiesNoFallibleDia w φ ∨ M.SatisfiesNoFallibleDia w ψ
  | w, .imp φ ψ =>
    ∀ v : W, M.le w v → M.SatisfiesNoFallibleDia v φ → M.SatisfiesNoFallibleDia v ψ
  | w, .box φ => ∀ v u : W, M.le w v → M.rel v u → M.SatisfiesNoFallibleDia u φ
  | w, .dia φ => ∀ v : W, M.le w v → ∃ u : W, M.rel v u ∧ M.SatisfiesNoFallibleDia u φ
lemma satisfiesNoFallibleDia_def (M : CKModel P W) (w : W) (φ : BimodalFormula P) :
    M.SatisfiesNoFallibleDia w φ = match φ with
      | .var p => w ∈ M.val p | .bot => w ∈ M.fallible
      | .and a b => M.SatisfiesNoFallibleDia w a ∧ M.SatisfiesNoFallibleDia w b
      | .or a b => M.SatisfiesNoFallibleDia w a ∨ M.SatisfiesNoFallibleDia w b
      | .imp a b =>
        ∀ v : W, M.le w v → M.SatisfiesNoFallibleDia v a → M.SatisfiesNoFallibleDia v b
      | .box a => ∀ v u : W, M.le w v → M.rel v u → M.SatisfiesNoFallibleDia u a
      | .dia a =>
        ∀ v : W, M.le w v → ∃ u : W, M.rel v u ∧ M.SatisfiesNoFallibleDia u a := by
  cases φ <;> rfl
@[simp] lemma satisfiesNoFallibleDia_var (M : CKModel P W) (w : W) (p : P) :
    M.SatisfiesNoFallibleDia w (.var p) ↔ w ∈ M.val p := Iff.rfl
@[simp] lemma satisfiesNoFallibleDia_bot (M : CKModel P W) (w : W) :
    M.SatisfiesNoFallibleDia w .bot ↔ w ∈ M.fallible := Iff.rfl
@[simp] lemma satisfiesNoFallibleDia_and (M : CKModel P W) (w : W) (φ ψ : BimodalFormula P) :
    M.SatisfiesNoFallibleDia w (φ.and ψ) ↔
      M.SatisfiesNoFallibleDia w φ ∧ M.SatisfiesNoFallibleDia w ψ := Iff.rfl
@[simp] lemma satisfiesNoFallibleDia_or (M : CKModel P W) (w : W) (φ ψ : BimodalFormula P) :
    M.SatisfiesNoFallibleDia w (φ.or ψ) ↔
      M.SatisfiesNoFallibleDia w φ ∨ M.SatisfiesNoFallibleDia w ψ := Iff.rfl
@[simp] lemma satisfiesNoFallibleDia_imp (M : CKModel P W) (w : W) (φ ψ : BimodalFormula P) :
    M.SatisfiesNoFallibleDia w (φ.imp ψ) ↔
      ∀ v : W, M.le w v → M.SatisfiesNoFallibleDia v φ → M.SatisfiesNoFallibleDia v ψ := Iff.rfl
@[simp] lemma satisfiesNoFallibleDia_box (M : CKModel P W) (w : W) (φ : BimodalFormula P) :
    M.SatisfiesNoFallibleDia w φ.box ↔
      ∀ v u : W, M.le w v → M.rel v u → M.SatisfiesNoFallibleDia u φ := Iff.rfl
@[simp] lemma satisfiesNoFallibleDia_dia (M : CKModel P W) (w : W) (φ : BimodalFormula P) :
    M.SatisfiesNoFallibleDia w φ.dia ↔
      ∀ v : W, M.le w v → ∃ u : W, M.rel v u ∧ M.SatisfiesNoFallibleDia u φ := Iff.rfl

/-- A `CK`-model is a `CKB`-model iff its underlying frame is a `CKB`-frame. -/
def IsCKBModel (M : CKModel P W) : Prop := M.toCKFrame.IsCKBFrame
lemma isCKBModel_def (M : CKModel P W) : M.IsCKBModel = M.toCKFrame.IsCKBFrame := rfl
@[grind =] lemma isCKBModel_iff {M : CKModel P W} :
    M.IsCKBModel ↔
      Std.Symm M.rel ∧ M.toCKFrame.IsForwardConfluent ∧ M.toCKFrame.IsBackwardConfluent := Iff.rfl
/-- A `CK`-model is an `IK`-model iff its underlying frame is an `IK`-frame. -/
def IsIKModel (M : CKModel P W) : Prop := M.toCKFrame.IsIKFrame
lemma isIKModel_def (M : CKModel P W) : M.IsIKModel = M.toCKFrame.IsIKFrame := rfl
@[grind =] lemma isIKModel_iff {M : CKModel P W} :
    M.IsIKModel ↔
      M.fallible = ∅ ∧ M.toCKFrame.IsForwardConfluent ∧ M.toCKFrame.IsBackwardConfluent := Iff.rfl
/-- A `CK`-model is an `IKB`-model iff it is an `IK`-model and `R` is symmetric. -/
def IsIKBModel (M : CKModel P W) : Prop := M.toCKFrame.IsIKBFrame
lemma isIKBModel_def (M : CKModel P W) : M.IsIKBModel = M.toCKFrame.IsIKBFrame := rfl
@[grind =] lemma isIKBModel_iff {M : CKModel P W} :
    M.IsIKBModel ↔ M.IsIKModel ∧ Std.Symm M.rel := Iff.rfl
/-- Equivalence between `IKB`-models and `CKB`-models with empty fallible set `W^⊥ = ∅`. -/
theorem isIKBModel_iff_isCKBModel_and_fallible_eq_empty {M : CKModel P W} :
    M.IsIKBModel ↔ M.IsCKBModel ∧ M.fallible = ∅ :=
  CKFrame.isIKBFrame_iff_isCKBFrame_and_fallible_eq_empty
/-- Symmetry extraction from `CKModel.IsCKBModel`. -/
lemma IsCKBModel.rel_symm {M : CKModel P W} (h : M.IsCKBModel) {w v : W} :
    M.rel w v → M.rel v w := h.1.symm w v
/-- Symmetry extraction from `CKModel.IsIKBModel`. -/
lemma IsIKBModel.rel_symm {M : CKModel P W} (h : M.IsIKBModel) {w v : W} :
    M.rel w v → M.rel v w := h.2.symm w v

end Satisfaction
end CKModel

/-! ### Semantic Model Validity and Frame Validity -/

namespace BimodalFormula
section Validity
variable {P : Type u}

/-- Semantic validity `CK ⊨ φ`: `M, w ⊨ φ` for every `CK`-model `M` over `W : Type u` and
world `w : W`. -/
def CKValid (φ : BimodalFormula P) : Prop :=
  ∀ (W : Type u) (M : CKModel P W) (w : W), M.Satisfies w φ
lemma ckValid_def (φ : BimodalFormula P) :
    CKValid φ = ∀ (W : Type u) (M : CKModel P W) (w : W), M.Satisfies w φ := rfl
@[grind =] lemma ckValid_iff {φ : BimodalFormula P} :
    CKValid φ ↔ ∀ (W : Type u) (M : CKModel P W) (w : W), M.Satisfies w φ := Iff.rfl
/-- Semantic validity `IK ⊨ φ`: `M, w ⊨ φ` for every `IK`-model `M` over `W : Type u` and
world `w : W`. -/
def IKValid (φ : BimodalFormula P) : Prop :=
  ∀ (W : Type u) (M : CKModel P W), M.IsIKModel → ∀ w : W, M.Satisfies w φ
lemma ikValid_def (φ : BimodalFormula P) :
    IKValid φ = ∀ (W : Type u) (M : CKModel P W), M.IsIKModel → ∀ w : W, M.Satisfies w φ := rfl
@[grind =] lemma ikValid_iff {φ : BimodalFormula P} :
    IKValid φ ↔ ∀ (W : Type u) (M : CKModel P W), M.IsIKModel → ∀ w : W, M.Satisfies w φ := Iff.rfl
/-- Semantic validity `CKB ⊨ φ`: `M, w ⊨ φ` for every `CKB`-model `M` over `W : Type u` and
world `w : W`. -/
def CKBValid (φ : BimodalFormula P) : Prop :=
  ∀ (W : Type u) (M : CKModel P W), M.IsCKBModel → ∀ w : W, M.Satisfies w φ
lemma ckbValid_def (φ : BimodalFormula P) :
    CKBValid φ = ∀ (W : Type u) (M : CKModel P W), M.IsCKBModel → ∀ w : W, M.Satisfies w φ := rfl
@[grind =] lemma ckbValid_iff {φ : BimodalFormula P} :
    CKBValid φ ↔ ∀ (W : Type u) (M : CKModel P W), M.IsCKBModel → ∀ w : W, M.Satisfies w φ :=
  Iff.rfl
/-- Semantic validity `IKB ⊨ φ`: `M, w ⊨ φ` for every `IKB`-model `M` over `W : Type u` and
world `w : W`. -/
def IKBValid (φ : BimodalFormula P) : Prop :=
  ∀ (W : Type u) (M : CKModel P W), M.IsIKBModel → ∀ w : W, M.Satisfies w φ
lemma ikbValid_def (φ : BimodalFormula P) :
    IKBValid φ = ∀ (W : Type u) (M : CKModel P W), M.IsIKBModel → ∀ w : W, M.Satisfies w φ := rfl
@[grind =] lemma ikbValid_iff {φ : BimodalFormula P} :
    IKBValid φ ↔ ∀ (W : Type u) (M : CKModel P W), M.IsIKBModel → ∀ w : W, M.Satisfies w φ :=
  Iff.rfl
/-- Every `CK`-valid formula is `CKB`-valid. -/
theorem CKValid.toCKBValid {φ : BimodalFormula P} (h : CKValid φ) : CKBValid φ :=
  fun W M _ w ↦ h W M w
/-- Every `CK`-valid formula is `IK`-valid. -/
theorem CKValid.toIKValid {φ : BimodalFormula P} (h : CKValid φ) : IKValid φ :=
  fun W M _ w ↦ h W M w
/-- Every `CKB`-valid formula is `IKB`-valid. -/
theorem CKBValid.toIKBValid {φ : BimodalFormula P} (h : CKBValid φ) : IKBValid φ :=
  fun W M hM w ↦ h W M (CKModel.isIKBModel_iff_isCKBModel_and_fallible_eq_empty.mp hM).1 w
/-- Every `IK`-valid formula is `IKB`-valid. -/
theorem IKValid.toIKBValid {φ : BimodalFormula P} (h : IKValid φ) : IKBValid φ :=
  fun W M hM w ↦ h W M hM.1 w
/-- Verum `⊤` is semantically valid in all `CK`-models. -/
theorem ckValid_top : CKValid (top : BimodalFormula P) := fun _ _ _ ↦ CKModel.satisfies_top _ _
/-- Falsum `⊥` is not valid in all `IKB`-models (refuted on the discrete `PUnit` model). -/
theorem not_ikbValid_bot : ¬ IKBValid (bot : BimodalFormula P) := by
  intro h
  let F : CKFrame (ULift.{u} PUnit) := default
  have hF : F.IsIKBFrame :=
    ⟨⟨rfl, fun _ _ _ hrel ↦ False.elim hrel, fun _ _ _ hrel ↦ False.elim hrel⟩,
      ⟨fun _ _ hrel ↦ False.elim hrel⟩⟩
  exact h (ULift.{u} PUnit) (F.botModel P) hF (ULift.up PUnit.unit)

end Validity
end BimodalFormula

namespace CKFrame
/-- A `CK`-frame `F` validates a formula `φ` iff `M, w ⊨ φ` for every `CK`-model `M` obtained by
adding an admissible valuation to `F` and every world `w`. -/
def Validates {P : Type u} {W : Type w} (F : CKFrame W) (φ : BimodalFormula P) : Prop :=
  ∀ M : CKModel P W, M.toCKFrame = F → ∀ w : W, M.Satisfies w φ
lemma validates_def {P : Type u} {W : Type w} (F : CKFrame W) (φ : BimodalFormula P) :
    F.Validates φ = ∀ M : CKModel P W, M.toCKFrame = F → ∀ w : W, M.Satisfies w φ := rfl
/-- Explicit valuation characterization of `CKFrame.Validates`. -/
theorem validates_iff_forall_val {P : Type u} {W : Type w} (F : CKFrame W)
    (φ : BimodalFormula P) :
    F.Validates φ ↔
      ∀ (val : P → Set W) (hmono : ∀ {p : P} {w v : W}, F.le w v → w ∈ val p → v ∈ val p)
        (hfall : ∀ p : P, F.fallible ⊆ val p) (w : W),
        ({ toCKFrame := F, val := val, val_mono := hmono, fallible_sub_val := hfall } :
          CKModel P W).Satisfies w φ := by
  refine ⟨fun h val hmono hfall w ↦ h ⟨F, val, hmono, hfall⟩ rfl w, fun h M hM w ↦ ?_⟩
  rcases M with ⟨F', val, hmono, hfall⟩; dsimp only at hM; subst hM; exact h val hmono hfall w
end CKFrame

end Arxiv240816428

end

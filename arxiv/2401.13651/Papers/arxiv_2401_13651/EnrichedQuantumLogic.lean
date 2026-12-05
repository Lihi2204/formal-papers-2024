module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Burešová, Pavel Pták, "Quantum
   Logics that are Symmetric-difference-closed", arXiv:2401.13651,
   https://arxiv.org/abs/2401.13651v1, DOI: https://doi.org/10.1007/s10773-021-04950-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.OrthomodularPoset.StateSpace

/-!
# Enriched Quantum Logics and Compatibility Regularity

This module formalizes set-representable enriched quantum logics (EQLs), their orthomodular poset
structure and canonical bridge to `ConcreteLogic`, Boolean characterization, compatibility and
compatibility regularity (`compreg`), lattice compatibility regularity, and the counterexample on
even-cardinality subsets of a `2 ^ n`-element set (`n ≥ 3`), together with `n = 2` sharpness
(`evenCardEQL (Fin 4)`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2401_13651`:

- `EnrichedQuantumLogic`, `EnrichedQuantumLogic.closure`, `EnrichedQuantumLogic.toConcreteLogic`,
  `EnrichedQuantumLogic.ofConcreteLogic`
- `EnrichedQuantumLogic.instOrthomodularPosetCoe`, `EnrichedQuantumLogic.symmDiff`,
  `EnrichedQuantumLogic.orthogonal_iff_disjoint`, `EnrichedQuantumLogic.coe_orthJoin`
- `EnrichedQuantumLogic.IsBoolean`, `EnrichedQuantumLogic.toBooleanSubalgebra`,
  `EnrichedQuantumLogic.isBoolean_iff_inter_mem`,
  `EnrichedQuantumLogic.isBoolean_iff_isBooleanSetAlgebra`,
  `EnrichedQuantumLogic.isBoolean_iff_exists_booleanSubalgebra`,
  `EnrichedQuantumLogic.isBoolean_iff_orthomodularPoset_isBoolean`
- `EnrichedQuantumLogic.IsCompatible`, `EnrichedQuantumLogic.isCompatible_image_coe_iff`,
  `EnrichedQuantumLogic.areCompatible_iff`, `EnrichedQuantumLogic.IsCompatRegular`,
  `EnrichedQuantumLogic.isCompatRegular_iff_pairwise`,
  `EnrichedQuantumLogic.isCompatRegular_of_lattice`
- `EnrichedQuantumLogic.evenCardEQL`,
  `EnrichedQuantumLogic.exists_not_isCompatRegular_of_card_eq_two_pow`,
  `EnrichedQuantumLogic.exists_not_isCompatRegular_fin_two_pow`,
  `EnrichedQuantumLogic.evenCardEQL_fin_four_isCompatRegular`

## Source correspondence

Corresponds to Section 1 and Section 2 (through Theorem 2.1) of
`main.tex` (`arXiv:2401.13651`, lines 94–180).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_13651

open PaperLib

/-- A set-representable **enriched quantum logic** (EQL) on a nonempty base set `S` is a
collection of subsets of `S` containing `Set.univ` and closed under symmetric difference. -/
structure EnrichedQuantumLogic (S : Type*) [Nonempty S] where
  /-- The underlying collection of subsets of `S`. -/
  carrier : Set (Set S)
  /-- The full set `S` (`Set.univ`) belongs to the EQL. -/
  univ_mem' : Set.univ ∈ carrier
  /-- Closure under symmetric difference. -/
  symmDiff_mem' : ∀ {A B : Set S}, A ∈ carrier → B ∈ carrier → symmDiff A B ∈ carrier

namespace EnrichedQuantumLogic

section StructureAndClosure
variable {S : Type*} [Nonempty S]

/-- `SetLike` instance viewing an EQL on `S` as a collection of subsets of `S`. -/
@[instance_reducible]
instance instSetLike : SetLike (EnrichedQuantumLogic S) (Set S) where
  coe Δ := Δ.carrier
  coe_injective p q h := by cases p; cases q; congr

/-- Inclusion order on EQLs induced by `SetLike`. -/
@[instance_reducible]
instance instPartialOrder : PartialOrder (EnrichedQuantumLogic S) :=
  PartialOrder.ofSetLike (EnrichedQuantumLogic S)

@[simp, grind =] theorem mem_carrier {Δ : EnrichedQuantumLogic S} {A : Set S} :
    A ∈ Δ.carrier ↔ A ∈ Δ := Iff.rfl

/-- Extensionality for enriched quantum logics. -/
@[ext] theorem ext {Δ₁ Δ₂ : EnrichedQuantumLogic S} (h : ∀ A : Set S, A ∈ Δ₁ ↔ A ∈ Δ₂) :
    Δ₁ = Δ₂ := SetLike.ext h

/-- The full set `Set.univ` belongs to every EQL `Δ`. -/
theorem univ_mem (Δ : EnrichedQuantumLogic S) : (Set.univ : Set S) ∈ Δ := Δ.univ_mem'

/-- An EQL `Δ` is closed under symmetric difference. -/
theorem symmDiff_mem (Δ : EnrichedQuantumLogic S) {A B : Set S} (hA : A ∈ Δ) (hB : B ∈ Δ) :
    _root_.symmDiff A B ∈ Δ := Δ.symmDiff_mem' hA hB

/-- The empty set belongs to every EQL `Δ`. -/
theorem empty_mem (Δ : EnrichedQuantumLogic S) : (∅ : Set S) ∈ Δ :=
  (show _root_.symmDiff (Set.univ : Set S) Set.univ = ∅ from symmDiff_self Set.univ) ▸
    Δ.symmDiff_mem Δ.univ_mem Δ.univ_mem

/-- Every EQL `Δ` is closed under set complementation. -/
theorem compl_mem (Δ : EnrichedQuantumLogic S) {A : Set S} (hA : A ∈ Δ) : Aᶜ ∈ Δ :=
  (by ext x; simp [_root_.symmDiff] : Aᶜ = _root_.symmDiff A Set.univ) ▸
    Δ.symmDiff_mem hA Δ.univ_mem

@[simp, grind =] theorem compl_mem_iff (Δ : EnrichedQuantumLogic S) {A : Set S} :
    Aᶜ ∈ Δ ↔ A ∈ Δ := ⟨fun h ↦ by simpa only [compl_compl] using Δ.compl_mem h, Δ.compl_mem⟩

/-- An EQL `Δ` is closed under relative complement `B \ A` whenever `A ⊆ B`. -/
theorem sdiff_mem_of_subset (Δ : EnrichedQuantumLogic S) {A B : Set S} (hAB : A ⊆ B)
    (hA : A ∈ Δ) (hB : B ∈ Δ) : B \ A ∈ Δ := by
  have hd : B \ A = _root_.symmDiff B A := by
    ext x; simp only [Set.mem_sdiff, Set.mem_symmDiff]
    exact ⟨fun ⟨hxB, hxA⟩ ↦ Or.inl ⟨hxB, hxA⟩,
      fun h ↦ h.elim id fun ⟨hxA, hxB⟩ ↦ absurd (hAB hxA) hxB⟩
  exact hd ▸ Δ.symmDiff_mem hB hA

/-- An EQL `Δ` is closed under disjoint binary unions. -/
theorem union_mem_of_disjoint (Δ : EnrichedQuantumLogic S) {A B : Set S} (hd : Disjoint A B)
    (hA : A ∈ Δ) (hB : B ∈ Δ) : A ∪ B ∈ Δ := by
  have hu : A ∪ B = _root_.symmDiff A B := by
    ext x; simp only [Set.mem_union, Set.mem_symmDiff]
    refine ⟨?_, fun h ↦ h.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)⟩
    rintro (hxA | hxB)
    · exact Or.inl ⟨hxA, fun hxB ↦ (Set.disjoint_left.mp hd hxA) hxB⟩
    · exact Or.inr ⟨hxB, fun hxA ↦ (Set.disjoint_left.mp hd hxA) hxB⟩
  exact hu ▸ Δ.symmDiff_mem hA hB

/-- For elements `A, B ∈ Δ`, closure under intersection is equivalent to closure under union. -/
theorem inter_mem_iff_union_mem (Δ : EnrichedQuantumLogic S) {A B : Set S}
    (hA : A ∈ Δ) (hB : B ∈ Δ) : A ∩ B ∈ Δ ↔ A ∪ B ∈ Δ := by
  have h1 : A ∪ B = _root_.symmDiff (_root_.symmDiff A B) (A ∩ B) := by
    ext x; simp only [Set.mem_union, Set.mem_symmDiff, Set.mem_inter_iff]; tauto
  have h2 : A ∩ B = _root_.symmDiff (A ∪ B) (_root_.symmDiff A B) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_symmDiff, Set.mem_union]; tauto
  exact ⟨fun hinter ↦ h1 ▸ Δ.symmDiff_mem (Δ.symmDiff_mem hA hB) hinter,
    fun hunion ↦ h2 ▸ Δ.symmDiff_mem hunion (Δ.symmDiff_mem hA hB)⟩

/-- Whenever `A ∈ Δ`, closure under difference `A \ B` is equivalent to closure under `A ∩ B`. -/
theorem sdiff_mem_iff_inter_mem (Δ : EnrichedQuantumLogic S) {A B : Set S}
    (hA : A ∈ Δ) : A \ B ∈ Δ ↔ A ∩ B ∈ Δ := by
  have hd : A \ B = _root_.symmDiff A (A ∩ B) := by
    ext x; simp only [Set.mem_sdiff, Set.mem_symmDiff, Set.mem_inter_iff]; tauto
  have hi : A ∩ B = _root_.symmDiff A (A \ B) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_symmDiff, Set.mem_sdiff]; tauto
  exact ⟨fun hsdiff ↦ hi ▸ Δ.symmDiff_mem hA hsdiff,
    fun hinter ↦ hd ▸ Δ.symmDiff_mem hA hinter⟩

/-- The largest EQL on `S`, consisting of all subsets of `S`. -/
@[instance_reducible]
instance instTop : Top (EnrichedQuantumLogic S) where
  top :=
    { carrier := Set.univ, univ_mem' := Set.mem_univ _, symmDiff_mem' := fun _ _ ↦ Set.mem_univ _ }

/-- The trivial two-element EQL `{∅, S}` on `S`. -/
@[instance_reducible]
instance instBot : Bot (EnrichedQuantumLogic S) where
  bot :=
    { carrier := {∅, Set.univ}
      univ_mem' := Set.mem_insert_of_mem _ (Set.mem_singleton _)
      symmDiff_mem' := by
        rintro A B (rfl | hA) (rfl | hB)
        · simp
        · rw [Set.mem_singleton_iff.mp hB]; simp
        · rw [Set.mem_singleton_iff.mp hA]; simp
        · rw [Set.mem_singleton_iff.mp hA, Set.mem_singleton_iff.mp hB]; simp }

/-- Intersection of two EQLs on `S`. -/
@[instance_reducible]
instance instInf : Min (EnrichedQuantumLogic S) where
  min Δ₁ Δ₂ :=
    { carrier := Δ₁ ∩ Δ₂, univ_mem' := ⟨Δ₁.univ_mem, Δ₂.univ_mem⟩,
      symmDiff_mem' := fun hA hB ↦ ⟨Δ₁.symmDiff_mem hA.1 hB.1, Δ₂.symmDiff_mem hA.2 hB.2⟩ }

/-- Arbitrary intersection of EQLs on `S`. -/
@[instance_reducible]
instance instInfSet : InfSet (EnrichedQuantumLogic S) where
  sInf ℱ :=
    { carrier := ⋂ Δ ∈ ℱ, (Δ : Set (Set S))
      univ_mem' := Set.mem_iInter₂.mpr fun Δ _ ↦ Δ.univ_mem
      symmDiff_mem' := fun hA hB ↦ Set.mem_iInter₂.mpr fun Δ hΔ ↦
        Δ.symmDiff_mem (Set.mem_iInter₂.mp hA Δ hΔ) (Set.mem_iInter₂.mp hB Δ hΔ) }

/-- Default inhabited instance via `⊥ = {∅, Set.univ}`. -/
@[instance_reducible]
instance instInhabited : Inhabited (EnrichedQuantumLogic S) := ⟨⊥⟩

@[simp] theorem coe_top_eq : ((⊤ : EnrichedQuantumLogic S) : Set (Set S)) = Set.univ := rfl
@[simp] theorem coe_bot_eq : ((⊥ : EnrichedQuantumLogic S) : Set (Set S)) = {∅, Set.univ} := rfl
@[simp] theorem coe_inf_eq (Δ₁ Δ₂ : EnrichedQuantumLogic S) :
    ((Δ₁ ⊓ Δ₂ : EnrichedQuantumLogic S) : Set (Set S)) = (Δ₁ : Set (Set S)) ∩ Δ₂ := rfl
@[simp] theorem coe_sInf_eq (ℱ : Set (EnrichedQuantumLogic S)) :
    ((sInf ℱ : EnrichedQuantumLogic S) : Set (Set S)) = ⋂ Δ ∈ ℱ, (Δ : Set (Set S)) := rfl
@[simp] theorem mem_top_iff (A : Set S) : A ∈ (⊤ : EnrichedQuantumLogic S) := Set.mem_univ A
@[simp] theorem mem_bot_iff (A : Set S) :
    A ∈ (⊥ : EnrichedQuantumLogic S) ↔ A = ∅ ∨ A = Set.univ := Iff.rfl
@[simp] theorem mem_inf_iff {Δ₁ Δ₂ : EnrichedQuantumLogic S} {A : Set S} :
    A ∈ Δ₁ ⊓ Δ₂ ↔ A ∈ Δ₁ ∧ A ∈ Δ₂ := Iff.rfl
@[simp] theorem mem_sInf_iff {ℱ : Set (EnrichedQuantumLogic S)} {A : Set S} :
    A ∈ sInf ℱ ↔ ∀ Δ ∈ ℱ, A ∈ Δ := by rw [← SetLike.mem_coe, coe_sInf_eq, Set.mem_iInter₂]; rfl

/-- EQLs on a nonempty set `S` form a complete lattice under inclusion. -/
@[instance_reducible]
instance instCompleteLattice : CompleteLattice (EnrichedQuantumLogic S) where
  bot := ⊥
  bot_le Δ A hA := (mem_bot_iff A).mp hA |>.elim (· ▸ Δ.empty_mem) (· ▸ Δ.univ_mem)
  top := ⊤
  le_top _ _ _ := Set.mem_univ _
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ hA := ⟨h₁ hA, h₂ hA⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (EnrichedQuantumLogic S)
    fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

/-- The smallest EQL on `S` containing a given family of subsets `G`. -/
def closure (G : Set (Set S)) : EnrichedQuantumLogic S := sInf {Δ | G ⊆ Δ}

/-- Membership in `closure G` holds iff `A` belongs to every EQL containing `G`. -/
theorem mem_closure {G : Set (Set S)} {A : Set S} :
    A ∈ closure G ↔ ∀ ⦃Δ : EnrichedQuantumLogic S⦄, G ⊆ Δ → A ∈ Δ := by
  dsimp only [closure]; exact mem_sInf_iff

@[simp] theorem subset_closure {G : Set (Set S)} : G ⊆ closure G :=
  fun _ hA ↦ mem_closure.mpr fun _ hΔ ↦ hΔ hA

@[simp] theorem closure_le {G : Set (Set S)} {Δ : EnrichedQuantumLogic S} :
    closure G ≤ Δ ↔ G ⊆ Δ :=
  ⟨subset_closure.trans, fun h ↦ by dsimp only [closure]; exact sInf_le h⟩

/-- Structural induction principle for elements of `closure G`. -/
theorem closure_induction {G : Set (Set S)} {p : ∀ A ∈ closure G, Prop}
    (mem : ∀ A (hA : A ∈ G), p A (subset_closure hA))
    (univ : p Set.univ (univ_mem _))
    (symmDiff : ∀ A hA B hB, p A hA → p B hB → p (_root_.symmDiff A B) (symmDiff_mem _ hA hB))
    {A : Set S} (hA : A ∈ closure G) : p A hA :=
  let Δ : EnrichedQuantumLogic S :=
    { carrier := {X | ∃ hX, p X hX}, univ_mem' := ⟨univ_mem _, univ⟩,
      symmDiff_mem' := fun ⟨_, hX⟩ ⟨_, hY⟩ ↦ ⟨_, symmDiff _ _ _ _ hX hY⟩ }
  (closure_le (Δ := Δ).mpr (fun X hX ↦ ⟨subset_closure hX, mem X hX⟩) hA).elim fun _ ↦ id

/-- Canonical `ConcreteLogic S` underlying an enriched quantum logic `Δ`. -/
def toConcreteLogic (Δ : EnrichedQuantumLogic S) : ConcreteLogic S where
  carrier := Δ
  univ_mem' := Δ.univ_mem
  compl_mem' hA := Δ.compl_mem hA
  union_mem_of_disjoint' hA hB hd := Δ.union_mem_of_disjoint hd hA hB

@[simp, grind =] theorem coe_toConcreteLogic (Δ : EnrichedQuantumLogic S) :
    (Δ.toConcreteLogic : Set (Set S)) = Δ := by
  dsimp only [toConcreteLogic]; rfl

@[simp, grind =] theorem mem_toConcreteLogic (Δ : EnrichedQuantumLogic S) {A : Set S} :
    A ∈ Δ.toConcreteLogic ↔ A ∈ Δ := by
  dsimp only [toConcreteLogic]; exact Iff.rfl

/-- Every EQL viewed as a `ConcreteLogic` is symmetric-difference-closed. -/
theorem isSymmDiffClosed_toConcreteLogic (Δ : EnrichedQuantumLogic S) :
    Δ.toConcreteLogic.IsSymmDiffClosed :=
  ConcreteLogic.isSymmDiffClosed_iff.mpr fun _ _ hA hB ↦ Δ.symmDiff_mem hA hB

/-- Construct an `EnrichedQuantumLogic S` from a symmetric-difference-closed `ConcreteLogic S`. -/
def ofConcreteLogic (L : ConcreteLogic S) (h : L.IsSymmDiffClosed) : EnrichedQuantumLogic S where
  carrier := L
  univ_mem' := L.univ_mem
  symmDiff_mem' hA hB := ConcreteLogic.isSymmDiffClosed_iff.mp h hA hB

@[simp, grind =] theorem mem_ofConcreteLogic (L : ConcreteLogic S) (h : L.IsSymmDiffClosed)
    {A : Set S} : A ∈ ofConcreteLogic L h ↔ A ∈ L := by
  dsimp only [ofConcreteLogic]; exact Iff.rfl

end StructureAndClosure

section SubtypeOMP
variable {S : Type*} [Nonempty S]

/-- Bounded order structure on an EQL `Δ`, with `⊥ = ∅` and `⊤ = Set.univ`. -/
@[instance_reducible]
instance instBoundedOrderCoe (Δ : EnrichedQuantumLogic S) : BoundedOrder Δ where
  bot := ⟨∅, Δ.empty_mem⟩
  top := ⟨Set.univ, Δ.univ_mem⟩
  bot_le _ _ h := False.elim h
  le_top _ _ _ := Set.mem_univ _

/-- Orthocomplementation on an EQL `Δ`, given by set complement `Set.univ \ A`. -/
@[instance_reducible]
instance instComplCoe (Δ : EnrichedQuantumLogic S) : Compl Δ where
  compl A := ⟨(A : Set S)ᶜ, Δ.compl_mem A.2⟩

@[simp] theorem coe_bot (Δ : EnrichedQuantumLogic S) : ((⊥ : Δ) : Set S) = ∅ := rfl
@[simp] theorem coe_top (Δ : EnrichedQuantumLogic S) : ((⊤ : Δ) : Set S) = Set.univ := rfl
@[simp, grind =] theorem coe_compl {Δ : EnrichedQuantumLogic S} (A : Δ) :
    ((Aᶜ : Δ) : Set S) = (A : Set S)ᶜ := rfl
@[grind =] theorem coe_le_coe {Δ : EnrichedQuantumLogic S} {A B : Δ} :
    (A : Set S) ⊆ (B : Set S) ↔ A ≤ B := Iff.rfl
@[grind =] theorem coe_lt_coe {Δ : EnrichedQuantumLogic S} {A B : Δ} :
    (A : Set S) ⊂ (B : Set S) ↔ A < B := Iff.rfl

/-- Every EQL `Δ` on a nonempty set `S` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivialCoe (Δ : EnrichedQuantumLogic S) : Nontrivial Δ := by
  obtain ⟨s⟩ := ‹Nonempty S›
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hmem := congrArg (fun X : Δ ↦ s ∈ (X : Set S)) h
  simp at hmem

/-- Every EQL `Δ` forms an orthoposet under inclusion and set complementation. -/
@[instance_reducible]
instance instOrthoposetCoe (Δ : EnrichedQuantumLogic S) : Orthoposet Δ where
  toPartialOrder := inferInstance
  toBoundedOrder := instBoundedOrderCoe Δ
  toCompl := instComplCoe Δ
  compl_compl A := Subtype.ext (_root_.compl_compl (A : Set S))
  compl_anti h := Set.compl_subset_compl.mpr h
  isLUB_compl A := ⟨by rintro X (rfl | rfl) <;> exact le_top, fun W hW x _ ↦
    (Classical.em (x ∈ (A : Set S))).elim
      (fun hx ↦ hW (Set.mem_insert A {Aᶜ}) hx)
      (fun hx ↦ hW (Set.mem_insert_of_mem A rfl) hx)⟩
  isGLB_compl A := ⟨by rintro X (rfl | rfl) <;> exact bot_le, fun Z hZ _ hx ↦
    (hZ (Set.mem_insert_of_mem A rfl) hx) (hZ (Set.mem_insert A {Aᶜ}) hx)⟩

/-- Two elements of `Δ` are orthogonal in the orthoposet order iff they are disjoint subsets. -/
@[grind =] theorem orthogonal_iff_disjoint {Δ : EnrichedQuantumLogic S} {A B : Δ} :
    Orthoposet.Orthogonal A B ↔ Disjoint (A : Set S) (B : Set S) := by
  rw [Orthoposet.orthogonal_iff]
  exact (Set.subset_compl_iff_disjoint_right : (A : Set S) ⊆ (B : Set S)ᶜ ↔ _)

/-- Every EQL `Δ` forms an orthomodular poset: disjoint elements have union in `Δ`, and
`A ⊆ B` implies `B = A ∪ (B \ A)`. -/
@[instance_reducible]
instance instOrthomodularPosetCoe (Δ : EnrichedQuantumLogic S) : OrthomodularPoset Δ :=
  OrthomodularPoset.ofOrthogonalExists
    (fun {A B} hAB ↦
      have hd : Disjoint (A : Set S) B :=
        (orthogonal_iff_disjoint (A := A) (B := B)).mp hAB
      ⟨⟨(A : Set S) ∪ B, Δ.union_mem_of_disjoint hd A.2 B.2⟩,
        ⟨by rintro X (rfl | rfl); exacts [Set.subset_union_left, Set.subset_union_right],
          fun _ hu ↦ Set.union_subset (hu (Set.mem_insert A {B}))
            (hu (Set.mem_insert_of_mem A rfl))⟩⟩)
    (fun {A B} hAB ↦
      let D : Δ := ⟨(B : Set S) \ A, Δ.sdiff_mem_of_subset hAB A.2 B.2⟩
      have hd : Disjoint (A : Set S) D := disjoint_sdiff_self_right
      have hlub : IsLUB {A, D} B := by
        have hB : (A : Set S) ∪ D = B := Set.union_sdiff_cancel hAB
        refine ⟨by rintro X (rfl | rfl); exacts [hAB, Set.sdiff_subset], fun C hC ↦ ?_⟩
        rw [← coe_le_coe, ← hB]
        exact Set.union_subset (hC (Set.mem_insert A {D}))
          (hC (Set.mem_insert_of_mem A rfl))
      ⟨D, (orthogonal_iff_disjoint (A := A) (B := D)).mpr hd, hlub⟩)

/-- Coercion to `Set S` commutes with orthogonal joins in `Δ`. -/
@[grind =] theorem coe_orthJoin {Δ : EnrichedQuantumLogic S} {A B : Δ}
    (h : Orthoposet.Orthogonal A B) :
    ((OrthomodularPoset.orthJoin h : Δ) : Set S) = (A : Set S) ∪ B := by
  have hd : Disjoint (A : Set S) B := (orthogonal_iff_disjoint (A := A) (B := B)).mp h
  have hlub : IsLUB {A, B} ⟨(A : Set S) ∪ B, Δ.union_mem_of_disjoint hd A.2 B.2⟩ :=
    ⟨by rintro X (rfl | rfl); exacts [Set.subset_union_left, Set.subset_union_right],
      fun _ hu ↦ Set.union_subset (hu (Set.mem_insert A {B}))
        (hu (Set.mem_insert_of_mem A rfl))⟩
  exact (congrArg Subtype.val (OrthomodularPoset.eq_orthJoin_of_isLUB h hlub)).symm

/-- Symmetric difference operation on elements of an EQL `Δ`. -/
def symmDiff (Δ : EnrichedQuantumLogic S) (A B : Δ) : Δ :=
  ⟨_root_.symmDiff (A : Set S) B, Δ.symmDiff_mem A.2 B.2⟩

@[simp, grind =] theorem coe_symmDiff (Δ : EnrichedQuantumLogic S) (A B : Δ) :
    ((Δ.symmDiff A B : Δ) : Set S) = _root_.symmDiff (A : Set S) B := by
  dsimp only [symmDiff]

end SubtypeOMP

section BooleanCharacterization
variable {S : Type*} [Nonempty S]

/-- An EQL `Δ` is **Boolean** if it is closed under binary unions. -/
def IsBoolean (Δ : EnrichedQuantumLogic S) : Prop :=
  ∀ ⦃A B : Set S⦄, A ∈ Δ → B ∈ Δ → A ∪ B ∈ Δ

/-- Definitional unfolding of `EnrichedQuantumLogic.IsBoolean`. -/
lemma isBoolean_def (Δ : EnrichedQuantumLogic S) :
    Δ.IsBoolean = ∀ ⦃A B : Set S⦄, A ∈ Δ → B ∈ Δ → A ∪ B ∈ Δ := by
  dsimp only [IsBoolean]

/-- Characterization of `EnrichedQuantumLogic.IsBoolean`. -/
theorem isBoolean_iff (Δ : EnrichedQuantumLogic S) :
    Δ.IsBoolean ↔ ∀ ⦃A B : Set S⦄, A ∈ Δ → B ∈ Δ → A ∪ B ∈ Δ := by
  dsimp only [IsBoolean]; exact Iff.rfl

/-- An EQL `Δ` is Boolean iff its underlying `ConcreteLogic` is a concrete Boolean set-algebra. -/
theorem isBoolean_iff_isBooleanSetAlgebra (Δ : EnrichedQuantumLogic S) :
    Δ.IsBoolean ↔ Δ.toConcreteLogic.IsBooleanSetAlgebra := by
  simp only [isBoolean_iff, ConcreteLogic.isBooleanSetAlgebra_iff_union_mem, mem_toConcreteLogic]

/-- An EQL `Δ` is Boolean iff it is closed under binary intersections. -/
theorem isBoolean_iff_inter_mem (Δ : EnrichedQuantumLogic S) :
    Δ.IsBoolean ↔ ∀ ⦃A B : Set S⦄, A ∈ Δ → B ∈ Δ → A ∩ B ∈ Δ :=
  ⟨fun h _ _ hA hB ↦ (Δ.inter_mem_iff_union_mem hA hB).mpr (h hA hB),
    fun h _ _ hA hB ↦ (Δ.inter_mem_iff_union_mem hA hB).mp (h hA hB)⟩

/-- An EQL `Δ` is Boolean iff it is closed under set differences. -/
theorem isBoolean_iff_sdiff_mem (Δ : EnrichedQuantumLogic S) :
    Δ.IsBoolean ↔ ∀ ⦃A B : Set S⦄, A ∈ Δ → B ∈ Δ → A \ B ∈ Δ := by
  rw [isBoolean_iff_inter_mem]
  exact ⟨fun h A B hA _ ↦ (Δ.sdiff_mem_iff_inter_mem hA).mpr (h hA ‹_›),
    fun h A B hA _ ↦ (Δ.sdiff_mem_iff_inter_mem hA).mp (h hA ‹_›)⟩

/-- Package a Boolean EQL `Δ` as a `BooleanSubalgebra (Set S)`. -/
def toBooleanSubalgebra (Δ : EnrichedQuantumLogic S) (h : Δ.IsBoolean) :
    BooleanSubalgebra (Set S) where
  carrier := Δ
  supClosed' _ hA _ hB := h hA hB
  infClosed' _ hA _ hB := (Δ.isBoolean_iff_inter_mem.mp h) hA hB
  compl_mem' hA := Δ.compl_mem hA
  bot_mem' := Δ.empty_mem

@[simp, grind =] theorem coe_toBooleanSubalgebra (Δ : EnrichedQuantumLogic S)
    (h : Δ.IsBoolean) :
    ((Δ.toBooleanSubalgebra h : BooleanSubalgebra (Set S)) : Set (Set S)) = Δ := by
  dsimp only [toBooleanSubalgebra]; rfl

@[simp, grind =] theorem mem_toBooleanSubalgebra (Δ : EnrichedQuantumLogic S)
    (h : Δ.IsBoolean) {A : Set S} : A ∈ Δ.toBooleanSubalgebra h ↔ A ∈ Δ := by
  dsimp only [toBooleanSubalgebra]; exact Iff.rfl

/-- An EQL `Δ` is Boolean iff its carrier equals that of some `BooleanSubalgebra (Set S)`. -/
theorem isBoolean_iff_exists_booleanSubalgebra (Δ : EnrichedQuantumLogic S) :
    Δ.IsBoolean ↔ ∃ B : BooleanSubalgebra (Set S), (B : Set (Set S)) = (Δ : Set (Set S)) := by
  refine ⟨fun h ↦ ⟨Δ.toBooleanSubalgebra h, rfl⟩, fun ⟨B, hB⟩ A C hA hC ↦ ?_⟩
  rw [← SetLike.mem_coe, ← hB] at hA hC ⊢
  exact B.sup_mem hA hC

private lemma booleanAlgebra_orth_join_pair {B : Type*} [BooleanAlgebra B] (x y : B) :
    x ≤ (y ⊓ xᶜ)ᶜ ∧ IsLUB {x, y ⊓ xᶜ} (x ⊔ y) ∧ y ⊓ xᶜ ≤ y ∧ x ≤ x ⊔ y ∧ y ≤ x ⊔ y := by
  refine ⟨by simp [compl_inf], ?_, inf_le_left, le_sup_left, le_sup_right⟩
  have hxy : x ⊔ y = x ⊔ (y ⊓ xᶜ) := by rw [← sdiff_eq, sup_sdiff_self_right]
  rw [hxy]; exact isLUB_pair

private lemma subomp_isBoolean_union_mem (Δ : EnrichedQuantumLogic S)
    (B₀ : SuborthomodularPoset Δ) (hB₀ : B₀.IsBoolean) {x y : B₀} :
    ∃ z : B₀, ((z : Δ) : Set S) = (x : Set S) ∪ (y : Set S) := by
  rw [SuborthomodularPoset.isBoolean_def, OrthomodularPoset.isBoolean_iff] at hB₀
  obtain ⟨inst, hle, hcmp⟩ := hB₀
  let w : B₀ := @Min.min B₀ inst.toMin y (@Compl.compl B₀ inst.toCompl x)
  let z : B₀ := @Max.max B₀ inst.toMax x y
  obtain ⟨hxw_B, hz_lub_B, hwy_B, hxz_B, hyz_B⟩ := @booleanAlgebra_orth_join_pair B₀ inst x y
  have hxw_orth_B₀ : Orthoposet.Orthogonal x w := by
    have h1 : x ≤ @Compl.compl B₀ inst.toCompl w := (hle _ _).mp hxw_B
    rwa [hcmp w] at h1
  have hxw_orth : Orthoposet.Orthogonal (x : Δ) (w : Δ) := hxw_orth_B₀
  have hz_lub_B₀ : IsLUB {x, w} z :=
    ⟨fun u hu ↦ (hle _ _).mp (hz_lub_B.1 hu),
      fun u hu ↦ (hle _ _).mp (hz_lub_B.2 fun t ht ↦ (hle _ _).mpr (hu ht))⟩
  have hz_lub_Δ : IsLUB {(x : Δ), (w : Δ)} (z : Δ) :=
    (SuborthomodularPoset.isLUB_coe_iff B₀ hxw_orth_B₀).mp hz_lub_B₀
  have hz_eq_join : (z : Δ) = OrthomodularPoset.orthJoin hxw_orth :=
    OrthomodularPoset.eq_orthJoin_of_isLUB hxw_orth hz_lub_Δ
  have hz_val : ((z : Δ) : Set S) = ((x : Δ) : Set S) ∪ ((w : Δ) : Set S) := by
    rw [hz_eq_join, coe_orthJoin hxw_orth]
  have hwy : ((w : Δ) : Set S) ⊆ ((y : Δ) : Set S) := (hle _ _).mp hwy_B
  have hxz : ((x : Δ) : Set S) ⊆ ((z : Δ) : Set S) := (hle _ _).mp hxz_B
  have hyz : ((y : Δ) : Set S) ⊆ ((z : Δ) : Set S) := (hle _ _).mp hyz_B
  refine ⟨z, subset_antisymm ?_ (Set.union_subset hxz hyz)⟩
  rw [hz_val]; exact Set.union_subset_union_right _ hwy

/-- An EQL `Δ` is Boolean iff its induced orthomodular poset is Boolean. -/
theorem isBoolean_iff_orthomodularPoset_isBoolean (Δ : EnrichedQuantumLogic S) :
    Δ.IsBoolean ↔ OrthomodularPoset.IsBoolean Δ := by
  constructor
  · intro h
    let instSup : Max Δ := ⟨fun A B ↦ ⟨(A : Set S) ∪ B, h A.2 B.2⟩⟩
    let instInf : Min Δ := ⟨fun A B ↦ ⟨(A : Set S) ∩ B, (Δ.isBoolean_iff_inter_mem.mp h) A.2 B.2⟩⟩
    let instSDiff : SDiff Δ :=
      ⟨fun A B ↦ ⟨(A : Set S) \ B, (Δ.isBoolean_iff_sdiff_mem.mp h) A.2 B.2⟩⟩
    let instHImp : HImp Δ :=
      ⟨fun A B ↦ ⟨(A : Set S) ⇨ B, by rw [himp_eq]; exact h B.2 (Δ.compl_mem A.2)⟩⟩
    let instBA : BooleanAlgebra Δ :=
      Subtype.coe_injective.booleanAlgebra ((↑) : Δ → Set S) .rfl .rfl (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    exact (OrthomodularPoset.isBoolean_iff Δ).mpr ⟨instBA, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩
  · intro hOMP A B hA hB
    let eOrd : Δ ≃o (⊤ : SuborthomodularPoset Δ) :=
      { toFun := fun x ↦ ⟨x, Set.mem_univ x⟩, invFun := fun y ↦ y.1,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_rel_iff' := Iff.rfl }
    let eTop : OrthoposetIso Δ (⊤ : SuborthomodularPoset Δ) :=
      OrthoposetIso.ofOrderIsoCompl eOrd fun _ ↦ rfl
    have hTop : (⊤ : SuborthomodularPoset Δ).IsBoolean :=
      (SuborthomodularPoset.isBoolean_def (⊤ : SuborthomodularPoset Δ)).symm ▸
        (OrthomodularPoset.isBoolean_iff_of_iso eTop).mp hOMP
    obtain ⟨z, hz⟩ := subomp_isBoolean_union_mem Δ ⊤ hTop
      (x := ⟨⟨A, hA⟩, Set.mem_univ _⟩) (y := ⟨⟨B, hB⟩, Set.mem_univ _⟩)
    exact hz ▸ (z : Δ).2

end BooleanCharacterization

section CompatibilityAndRegularity
variable {S : Type*} [Nonempty S]

/-- A subset `M ⊆ Set S` is **compatible** in an EQL `Δ` if there exists a Boolean subalgebra
`B` of `Set S` with `(B : Set (Set S)) ⊆ Δ` and `M ⊆ B`. -/
def IsCompatible (Δ : EnrichedQuantumLogic S) (M : Set (Set S)) : Prop :=
  ∃ B : BooleanSubalgebra (Set S), (B : Set (Set S)) ⊆ (Δ : Set (Set S)) ∧ M ⊆ (B : Set (Set S))

/-- Definitional unfolding of `EnrichedQuantumLogic.IsCompatible`. -/
lemma isCompatible_def (Δ : EnrichedQuantumLogic S) (M : Set (Set S)) :
    Δ.IsCompatible M =
      ∃ B : BooleanSubalgebra (Set S),
        (B : Set (Set S)) ⊆ (Δ : Set (Set S)) ∧ M ⊆ (B : Set (Set S)) := by
  dsimp only [IsCompatible]

/-- Compatibility in `Δ` is downward closed under inclusion of collections. -/
theorem IsCompatible.mono {Δ : EnrichedQuantumLogic S} {M N : Set (Set S)}
    (hMN : M ⊆ N) (hN : Δ.IsCompatible N) : Δ.IsCompatible M := by
  obtain ⟨B, hBΔ, hNB⟩ := hN; exact ⟨B, hBΔ, hMN.trans hNB⟩

/-- Every compatible collection in `Δ` is a subset of `Δ`. -/
theorem IsCompatible.subset {Δ : EnrichedQuantumLogic S} {M : Set (Set S)}
    (hM : Δ.IsCompatible M) : M ⊆ (Δ : Set (Set S)) := by
  obtain ⟨B, hBΔ, hMB⟩ := hM; exact hMB.trans hBΔ

/-- Intrinsic OMP compatibility of `M : Set Δ` agrees with EQL compatibility of
`Subtype.val '' M`. -/
theorem isCompatible_image_coe_iff {Δ : EnrichedQuantumLogic S} {M : Set Δ} :
    Δ.IsCompatible (Subtype.val '' M) ↔ OrthomodularPoset.IsCompatible M := by
  constructor
  · rintro ⟨B, hBΔ, hMB⟩
    let B₀ : SuborthomodularPoset Δ :=
      { carrier := {x : Δ | (x : Set S) ∈ B}
        bot_mem' := show ((⊥ : Δ) : Set S) ∈ B by rw [coe_bot]; exact B.bot_mem
        top_mem' := show ((⊤ : Δ) : Set S) ∈ B by rw [coe_top]; exact B.top_mem
        compl_mem' := fun {x} hx ↦
          show ((xᶜ : Δ) : Set S) ∈ B by rw [coe_compl]; exact B.compl_mem hx
        orthJoin_mem' := fun {x y} hx hy hxy ↦ by
          change ((OrthomodularPoset.orthJoin hxy : Δ) : Set S) ∈ B
          rw [coe_orthJoin hxy]
          exact B.sup_mem hx hy }
    have hinj : Function.Injective (fun x : B₀ ↦ ((x : Δ) : Set S)) :=
      Subtype.coe_injective.comp Subtype.coe_injective
    let instTop : Top B₀ := inferInstance
    let instBot : Bot B₀ := inferInstance
    let instCompl : Compl B₀ := inferInstance
    let instSup : Max B₀ :=
      ⟨fun x y ↦ ⟨⟨(x : Set S) ∪ y, hBΔ (B.sup_mem x.2 y.2)⟩, B.sup_mem x.2 y.2⟩⟩
    let instInf : Min B₀ :=
      ⟨fun x y ↦ ⟨⟨(x : Set S) ∩ y, hBΔ (B.inf_mem x.2 y.2)⟩, B.inf_mem x.2 y.2⟩⟩
    let instSDiff : SDiff B₀ :=
      ⟨fun x y ↦ ⟨⟨(x : Set S) \ y, hBΔ (B.sdiff_mem x.2 y.2)⟩, B.sdiff_mem x.2 y.2⟩⟩
    let instHImp : HImp B₀ :=
      ⟨fun x y ↦ ⟨⟨(x : Set S) ⇨ y, hBΔ (B.himp_mem x.2 y.2)⟩, B.himp_mem x.2 y.2⟩⟩
    let instBA : BooleanAlgebra B₀ :=
      hinj.booleanAlgebra (fun x : B₀ ↦ ((x : Δ) : Set S)) .rfl .rfl (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) rfl rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    exact (OrthomodularPoset.isCompatible_iff M).mpr
      ⟨B₀, (SuborthomodularPoset.isBoolean_def B₀).symm ▸
        (OrthomodularPoset.isBoolean_iff B₀).mpr ⟨instBA, fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩,
        fun x hx ↦ hMB (Set.mem_image_of_mem _ hx)⟩
  · intro h
    obtain ⟨B₀, hB₀, hMB₀⟩ := (OrthomodularPoset.isCompatible_iff M).mp h
    let B : BooleanSubalgebra (Set S) :=
      { carrier := Subtype.val '' (B₀ : Set Δ)
        bot_mem' := ⟨⊥, SetLike.mem_coe.mpr B₀.bot_mem, rfl⟩
        compl_mem' := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨xᶜ, SetLike.mem_coe.mpr (B₀.compl_mem (SetLike.mem_coe.mp hx)), rfl⟩
        supClosed' := by
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          obtain ⟨z, hz⟩ := subomp_isBoolean_union_mem Δ B₀ hB₀ (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
          exact ⟨(z : Δ), z.2, hz⟩
        infClosed' := by
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          obtain ⟨z, hz⟩ := subomp_isBoolean_union_mem Δ B₀ hB₀
            (x := ⟨xᶜ, B₀.compl_mem hx⟩) (y := ⟨yᶜ, B₀.compl_mem hy⟩)
          refine ⟨(z : Δ)ᶜ, SetLike.mem_coe.mpr (B₀.compl_mem z.2), ?_⟩
          simp only [coe_compl, hz, Set.compl_union, compl_compl] }
    refine ⟨B, fun _ ⟨x, _, heq⟩ ↦ heq ▸ x.2, by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hMB₀ hx, rfl⟩⟩

/-- Binary compatibility in `Δ` coincides with `Δ.IsCompatible {(A : Set S), (B : Set S)}`. -/
theorem areCompatible_iff {Δ : EnrichedQuantumLogic S} {A B : Δ} :
    OrthomodularPoset.AreCompatible A B ↔ Δ.IsCompatible {(A : Set S), (B : Set S)} := by
  rw [OrthomodularPoset.areCompatible_def, ← isCompatible_image_coe_iff, Set.image_pair]

/-- Binary compatibility in `Δ` is equivalent to closure under set intersection. -/
theorem areCompatible_iff_inter_mem {Δ : EnrichedQuantumLogic S} {A B : Δ} :
    OrthomodularPoset.AreCompatible A B ↔ (A : Set S) ∩ (B : Set S) ∈ Δ := by
  classical
  constructor
  · intro h
    obtain ⟨B₀, hB₀Δ, hAB⟩ := areCompatible_iff.mp h
    exact hB₀Δ (B₀.inf_mem (hAB (Set.mem_insert _ _))
      (hAB (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · intro hinter
    let u : Δ := ⟨(A : Set S) ∩ B, hinter⟩
    let v : Δ := ⟨(A : Set S) \ B, (Δ.sdiff_mem_iff_inter_mem A.2).mpr hinter⟩
    let w : Δ := ⟨(B : Set S) \ A, (Δ.sdiff_mem_iff_inter_mem B.2).mpr
      (Set.inter_comm (A : Set S) B ▸ hinter)⟩
    have hA_lub : IsLUB {u, v} A := ⟨fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact Set.inter_subset_left
      · rw [Set.mem_singleton_iff.mp hz]; exact Set.sdiff_subset,
      fun z hz x hx ↦ if hxB : x ∈ (B : Set S) then hz (Set.mem_insert u _) ⟨hx, hxB⟩
        else hz (Set.mem_insert_of_mem u (Set.mem_singleton v)) ⟨hx, hxB⟩⟩
    have hB_lub : IsLUB {u, w} B := ⟨fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact Set.inter_subset_right
      · rw [Set.mem_singleton_iff.mp hz]; exact Set.sdiff_subset,
      fun z hz x hx ↦ if hxA : x ∈ (A : Set S) then hz (Set.mem_insert u _) ⟨hxA, hx⟩
        else hz (Set.mem_insert_of_mem u (Set.mem_singleton w)) ⟨hx, hxA⟩⟩
    exact OrthomodularPoset.areCompatible_iff_exists_orth_triple.mpr
      ⟨u, v, w, fun _ hx ⟨_, hB⟩ ↦ hB hx.2, fun _ hx ⟨_, hA⟩ ↦ hA hx.1,
        fun _ ⟨_, hB⟩ ⟨hB', _⟩ ↦ hB hB', hA_lub, hB_lub⟩

/-- Binary compatibility in `Δ` is equivalent to closure under set union. -/
theorem areCompatible_iff_union_mem {Δ : EnrichedQuantumLogic S} {A B : Δ} :
    OrthomodularPoset.AreCompatible A B ↔ (A : Set S) ∪ (B : Set S) ∈ Δ :=
  areCompatible_iff_inter_mem.trans (Δ.inter_mem_iff_union_mem A.2 B.2)

/-- An EQL `Δ` is **compatibility regular** (`compreg`) if every finite subcollection of `Δ` of
size at least `3` whose every proper subcollection is compatible is itself compatible in `Δ`. -/
def IsCompatRegular (Δ : EnrichedQuantumLogic S) : Prop :=
  ∀ A : Finset (Set S), (A : Set (Set S)) ⊆ (Δ : Set (Set S)) → 3 ≤ A.card →
    (∀ B : Finset (Set S), B ⊂ A → Δ.IsCompatible (B : Set (Set S))) →
    Δ.IsCompatible (A : Set (Set S))

/-- Definitional unfolding of `EnrichedQuantumLogic.IsCompatRegular`. -/
lemma isCompatRegular_def (Δ : EnrichedQuantumLogic S) :
    Δ.IsCompatRegular =
      ∀ A : Finset (Set S), (A : Set (Set S)) ⊆ (Δ : Set (Set S)) → 3 ≤ A.card →
        (∀ B : Finset (Set S), B ⊂ A → Δ.IsCompatible (B : Set (Set S))) →
        Δ.IsCompatible (A : Set (Set S)) := by
  dsimp only [IsCompatRegular]

private lemma singleton_isCompatible (Δ : EnrichedQuantumLogic S) {X : Set S} (hX : X ∈ Δ) :
    Δ.IsCompatible {X} := by
  have h := (areCompatible_iff (A := (⟨X, hX⟩ : Δ)) (B := (⟨X, hX⟩ : Δ))).mp
    (OrthomodularPoset.AreCompatible.refl (⟨X, hX⟩ : Δ))
  simpa only [Set.pair_eq_singleton] using h

/-- `Δ.IsCompatRegular` holds iff every finite subset of `Δ` of pairwise-compatible elements is
compatible in `Δ`. -/
theorem isCompatRegular_iff_pairwise (Δ : EnrichedQuantumLogic S) :
    Δ.IsCompatRegular ↔
      ∀ A : Finset (Set S), (A : Set (Set S)) ⊆ (Δ : Set (Set S)) →
        (∀ X ∈ A, ∀ Y ∈ A, Δ.IsCompatible {X, Y}) → Δ.IsCompatible (A : Set (Set S)) := by
  constructor
  · intro hreg A hA hpw
    have hstrong : ∀ n : ℕ, ∀ A : Finset (Set S), A.card = n →
        (A : Set (Set S)) ⊆ (Δ : Set (Set S)) →
        (∀ X ∈ A, ∀ Y ∈ A, Δ.IsCompatible {X, Y}) → Δ.IsCompatible (A : Set (Set S)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro A hcard hA hpw
        by_cases h0 : n = 0
        · subst h0
          rw [Finset.card_eq_zero.mp hcard]
          exact ⟨⊥, fun X hX ↦ by
            rcases hX with rfl | rfl <;> [exact Δ.empty_mem; exact Δ.univ_mem], by simp⟩
        · by_cases h1 : n = 1
          · subst h1
            obtain ⟨X, rfl⟩ := Finset.card_eq_one.mp hcard
            simpa only [Finset.coe_singleton] using
              singleton_isCompatible Δ (hA (Finset.mem_singleton_self X))
          · by_cases h2 : n = 2
            · subst h2
              obtain ⟨X, Y, hXY, rfl⟩ := Finset.card_eq_two.mp hcard
              simpa only [Finset.coe_insert, Finset.coe_singleton] using
                hpw X (Finset.mem_insert_self X _) Y
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self Y))
            · have hn3 : 3 ≤ A.card := by omega
              refine hreg A hA hn3 fun B hBA ↦ ih B.card (hcard ▸ Finset.card_lt_card hBA) B rfl
                (Set.Subset.trans (Finset.coe_subset.mpr hBA.subset) hA)
                fun X hX Y hY ↦ hpw X (hBA.subset hX) Y (hBA.subset hY)
    exact hstrong A.card A rfl hA hpw
  · intro hpw A hA hcard hprop
    refine hpw A hA fun X hX Y hY ↦ ?_
    have hpair_sub : ({X, Y} : Finset (Set S)) ⊆ A := by
      intro Z hZ
      rcases Finset.mem_insert.mp hZ with rfl | hZ
      · exact hX
      · rw [Finset.mem_singleton.mp hZ]; exact hY
    have hpair_card : ({X, Y} : Finset (Set S)).card < A.card :=
      lt_of_le_of_lt Finset.card_le_two (by omega)
    have hssub : ({X, Y} : Finset (Set S)) ⊂ A :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hpair_sub, fun h ↦ (h ▸ hpair_card).false⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hprop {X, Y} hssub

section LatticeRegularity

private def omLPiece {L : Type*} [ComplOrthomodularLattice L] {ι : Type*} [DecidableEq ι]
    (f : ι → L) (t s : Finset ι) : L :=
  t.inf fun i ↦ if i ∈ s then f i else (f i)ᶜ

private lemma omL_sup_eq_omLPiece {L : Type*} [ComplOrthomodularLattice L] {ι : Type*}
    [DecidableEq ι] (f : ι → L) (hcomm : ∀ i j, Ortholattice.Commutes (f i) (f j)) :
    ∀ (t : Finset ι) (x : L), (∀ i ∈ t, Ortholattice.Commutes x (f i)) →
      x = (t.powerset).sup fun s ↦ x ⊓ omLPiece f t s := by
  intro t
  induction t using Finset.induction_on with
  | empty => intro x _; simp [omLPiece]
  | insert a t ha ih =>
    intro x hx
    have hxa : Ortholattice.Commutes x (f a) := hx a (Finset.mem_insert_self a t)
    have hxt : ∀ i ∈ t, Ortholattice.Commutes (x ⊓ f a) (f i) := fun i hi ↦
      (hx i (Finset.mem_insert_of_mem hi)).inf_left (hcomm a i)
    have hxtc : ∀ i ∈ t, Ortholattice.Commutes (x ⊓ (f a)ᶜ) (f i) := fun i hi ↦
      (hx i (Finset.mem_insert_of_mem hi)).inf_left ((hcomm i a).compl_right.symm)
    have ih1 := ih (x ⊓ f a) hxt
    have ih2 := ih (x ⊓ (f a)ᶜ) hxtc
    have hsub1 : (t.powerset.image (insert a)).sup (fun s ↦ x ⊓ omLPiece f (insert a t) s) =
        (t.powerset).sup fun s ↦ (x ⊓ f a) ⊓ omLPiece f t s := by
      rw [Finset.sup_image]
      refine Finset.sup_congr rfl fun s hs ↦ ?_
      have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
      have hpiece : omLPiece f (insert a t) (insert a s) = f a ⊓ omLPiece f t s := by
        simp only [omLPiece, Finset.inf_insert]
        rw [show (if a ∈ insert a s then f a else (f a)ᶜ) = f a by simp [ha_mem]]
        refine congrArg (f a ⊓ ·) (Finset.inf_congr rfl fun b hb ↦ ?_)
        have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
        simp [Finset.mem_insert, hba]
      dsimp only [Function.comp_apply]; rw [hpiece, inf_assoc]
    have hsub2 : (t.powerset).sup (fun s ↦ x ⊓ omLPiece f (insert a t) s) =
        (t.powerset).sup fun s ↦ (x ⊓ (f a)ᶜ) ⊓ omLPiece f t s := by
      refine Finset.sup_congr rfl fun s hs ↦ ?_
      have ha_nmem : a ∉ s := fun h ↦ ha (Finset.mem_powerset.mp hs h)
      have hpiece : omLPiece f (insert a t) s = (f a)ᶜ ⊓ omLPiece f t s := by
        simp only [omLPiece, Finset.inf_insert]
        rw [show (if a ∈ s then f a else (f a)ᶜ) = (f a)ᶜ by simp [ha_nmem]]
      rw [hpiece, inf_assoc]
    rw [Finset.powerset_insert, Finset.sup_union, sup_comm, hsub1, hsub2, ← ih1, ← ih2]
    exact (Ortholattice.commutes_iff.mp hxa)

private lemma omLPiece_le_of_mem {L : Type*} [ComplOrthomodularLattice L] {ι : Type*}
    [DecidableEq ι] [Fintype ι] (f : ι → L) (s : Finset ι) {i : ι} (hi : i ∈ s) :
    omLPiece f Finset.univ s ≤ f i := by
  simpa [omLPiece, hi] using Finset.inf_le (f := fun j ↦ if j ∈ s then f j else (f j)ᶜ)
    (Finset.mem_univ i)

private lemma omLPiece_le_compl_of_notMem {L : Type*} [ComplOrthomodularLattice L] {ι : Type*}
    [DecidableEq ι] [Fintype ι] (f : ι → L) (s : Finset ι) {i : ι} (hi : i ∉ s) :
    omLPiece f Finset.univ s ≤ (f i)ᶜ := by
  simpa [omLPiece, hi] using Finset.inf_le (f := fun j ↦ if j ∈ s then f j else (f j)ᶜ)
    (Finset.mem_univ i)

private theorem exists_fin_orth_partition_mem_of_pairwise_commutes {L : Type*}
    [ComplOrthomodularLattice L] {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → L)
    (hcomm : ∀ i j, Ortholattice.Commutes (f i) (f j)) :
    ∃ (e : Finset ι → L), (Pairwise fun s t ↦ Orthoposet.Orthogonal (e s) (e t)) ∧
      IsLUB (Set.range e) ⊤ ∧
      ∀ i : ι, IsLUB
        (e '' (Finset.univ.filter fun s : Finset ι ↦ i ∈ s : Set (Finset ι))) (f i) := by
  let e : Finset ι → L := omLPiece f Finset.univ
  have horth : Pairwise fun s t ↦ Orthoposet.Orthogonal (e s) (e t) := by
    intro s t hst
    have hdiff : ∃ i : ι, (i ∈ s ∧ i ∉ t) ∨ (i ∈ t ∧ i ∉ s) := by
      by_contra h; push Not at h; apply hst; ext i; exact ⟨(h i).1, (h i).2⟩
    obtain ⟨i, ⟨his, hit⟩ | ⟨hit, his⟩⟩ := hdiff
    · exact (omLPiece_le_of_mem f s his).trans
        (Ortholattice.le_compl_iff_le_compl.mp (omLPiece_le_compl_of_notMem f t hit))
    · exact (omLPiece_le_compl_of_notMem f s his).trans
        (Ortholattice.compl_anti (omLPiece_le_of_mem f t hit))
  have htop_eq : (⊤ : L) = Finset.univ.sup e := by
    have h := omL_sup_eq_omLPiece f hcomm Finset.univ ⊤ fun i _ ↦ by
      simp [Ortholattice.commutes_iff]
    simpa [Finset.powerset_univ, top_inf_eq, e] using h
  have htop : IsLUB (Set.range e) ⊤ := by
    rw [htop_eq]
    exact ⟨fun _ ⟨s, hs⟩ ↦ hs ▸ Finset.le_sup (Finset.mem_univ s),
      fun u hu ↦ Finset.sup_le fun s _ ↦ hu ⟨s, rfl⟩⟩
  refine ⟨e, horth, htop, fun i ↦ ?_⟩
  have hfi_eq : f i = (Finset.univ.filter fun s : Finset ι ↦ i ∈ s).sup e := by
    have h := omL_sup_eq_omLPiece f hcomm Finset.univ (f i) fun j _ ↦ hcomm i j
    rw [show (Finset.univ.powerset.sup fun s ↦ f i ⊓ omLPiece f Finset.univ s) =
        Finset.univ.sup fun s ↦ f i ⊓ e s from by simp [Finset.powerset_univ, e]] at h
    rw [h]; refine le_antisymm (Finset.sup_le fun s _ ↦ ?_) (Finset.sup_le fun s hs ↦ ?_)
    · by_cases his : i ∈ s
      · exact inf_le_right.trans (Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ s, his⟩))
      · have hbot : f i ⊓ e s = ⊥ := le_bot_iff.mp
          ((inf_le_inf_left (f i) (omLPiece_le_compl_of_notMem f s his)).trans
            (Ortholattice.inf_compl_eq_bot _).le)
        rw [hbot]; exact bot_le
    · exact (le_inf (omLPiece_le_of_mem f s (Finset.mem_filter.mp hs).2) le_rfl).trans
        (Finset.le_sup (f := fun s ↦ f i ⊓ e s) (Finset.mem_univ s))
  rw [hfi_eq]
  exact ⟨by rintro _ ⟨s, hs, rfl⟩; exact Finset.le_sup hs,
    fun u hu ↦ Finset.sup_le fun s hs ↦ hu (Set.mem_image_of_mem e hs)⟩

end LatticeRegularity

/-- Every lattice enriched quantum logic is compatibility regular. -/
theorem isCompatRegular_of_lattice (Δ : EnrichedQuantumLogic S)
    (hlub : ∀ x y : Δ, ∃ z : Δ, IsLUB {x, y} z) : Δ.IsCompatRegular := by
  classical
  refine (isCompatRegular_iff_pairwise Δ).mpr fun A hA hpw ↦ ?_
  let ι := {X : Set S // X ∈ A}
  let f : ι → Δ := fun i ↦ ⟨i.1, hA i.2⟩
  let hlub' : ∀ x y : Δ, ∃ z : Δ, IsLUB {x, y} z := hlub
  let instL : ComplOrthomodularLattice Δ :=
    OrthomodularPoset.toComplOrthomodularLatticeOfExistsIsLUB hlub'
  have hcomm : ∀ i j : ι, @Ortholattice.Commutes Δ instL.toOrtholattice (f i) (f j) := fun i j ↦ by
    have hij_compat : OrthomodularPoset.AreCompatible (f i) (f j) :=
      areCompatible_iff.mpr (hpw i.1 i.2 j.1 j.2)
    have htr := (OrthomodularPoset.areCompatible_iff_exists_orth_triple (a := f i) (b := f j)).mp
      hij_compat
    exact (@OrthomodularPoset.areCompatible_iff_commutes Δ instL (f i) (f j)).mp
      ((@OrthomodularPoset.areCompatible_iff_exists_orth_triple Δ instL.toOrthomodularPoset
        (f i) (f j)).mpr htr)
  obtain ⟨e, horth, htop, hdecomp⟩ :=
    @exists_fin_orth_partition_mem_of_pairwise_commutes Δ instL ι _ _ f hcomm
  have horth' : Pairwise fun s t : Finset ι ↦ Orthoposet.Orthogonal (e s) (e t) := horth
  have htop' : IsLUB (Set.range e) (⊤ : Δ) := htop
  obtain ⟨B₀, hB₀, hmem⟩ :=
    OrthomodularPoset.exists_boolean_suborthomodularPoset_partition e horth' htop'
  have hM : (A : Set (Set S)) = Subtype.val '' ((Set.range f) : Set Δ) := by
    ext X
    simp only [Finset.mem_coe, Set.mem_image, Set.mem_range, f, ι]
    exact ⟨fun hX ↦ ⟨⟨X, hA hX⟩, ⟨⟨X, hX⟩, rfl⟩, rfl⟩,
      fun ⟨_, ⟨⟨Y, hY⟩, rfl⟩, hYX⟩ ↦ hYX ▸ hY⟩
  rw [hM, isCompatible_image_coe_iff, OrthomodularPoset.isCompatible_iff]
  refine ⟨B₀, hB₀, ?_⟩
  rintro _ ⟨i, rfl⟩
  let T : Finset (Finset ι) := Finset.univ.filter fun s ↦ i ∈ s
  have hfi : OrthomodularPoset.partitionJoin e horth' T = f i :=
    (OrthomodularPoset.partitionJoin_eq_iff_isLUB e horth' T (f i)).mpr (hdecomp i)
  exact hfi ▸ hmem T

end CompatibilityAndRegularity

section CounterexampleTheorem2_1

private lemma two_pow_even {k : ℕ} (hk : 1 ≤ k) : Even (2 ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact ⟨2 ^ m, by ring⟩

/-- The EQL of all even-cardinality subsets of a finite nonempty type `S` of even cardinality. -/
def evenCardEQL (S : Type*) [Fintype S] [Nonempty S] (hEven : Even (Fintype.card S)) :
    EnrichedQuantumLogic S where
  carrier := {A : Set S | Even A.ncard}
  univ_mem' := by
    simpa only [Set.mem_ofPred_eq, Set.ncard_univ, Nat.card_eq_fintype_card] using hEven
  symmDiff_mem' {A B} hA hB := by
    change Even (_root_.symmDiff A B).ncard
    have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_self_right.mono_left Set.sdiff_subset
    have hcard : (_root_.symmDiff A B).ncard = (A \ B).ncard + (B \ A).ncard := by
      rw [Set.symmDiff_def]; exact Set.ncard_union_eq hdisj
    have hA' : (A ∩ B).ncard + (A \ B).ncard = A.ncard :=
      Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
    have hB' : (A ∩ B).ncard + (B \ A).ncard = B.ncard := by
      rw [Set.inter_comm]; exact Set.ncard_inter_add_ncard_sdiff_eq_ncard B A
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    refine ⟨a + b - (A ∩ B).ncard, ?_⟩
    omega

@[simp, grind =] theorem mem_evenCardEQL_iff {S : Type*} [Fintype S] [Nonempty S]
    (hEven : Even (Fintype.card S)) {A : Set S} :
    A ∈ evenCardEQL S hEven ↔ Even A.ncard := by
  dsimp only [evenCardEQL]; exact Iff.rfl

private def boolCubeHalfSpace (n : ℕ) (i : Fin n) : Set (Fin n → Bool) := {x | x i = true}

private lemma boolCubeHalfSpace_injective (n : ℕ) : Function.Injective (boolCubeHalfSpace n) := by
  intro i j hij
  by_contra hne
  let x : Fin n → Bool := Function.update (fun _ ↦ false) i true
  have hxi : x ∈ boolCubeHalfSpace n i := by simp [x, boolCubeHalfSpace]
  have hxj : x ∈ boolCubeHalfSpace n j := hij ▸ hxi
  simp [x, boolCubeHalfSpace, Function.update_of_ne (Ne.symm hne)] at hxj

private lemma boolCube_preimage_ncard {n : ℕ} (I : Finset (Fin n)) (U : Set (↥I → Bool)) :
    ((fun x : Fin n → Bool ↦ fun i : ↥I ↦ x i.1) ⁻¹' U).ncard = U.ncard * 2 ^ (n - I.card) := by
  classical
  let π : (Fin n → Bool) → (↥I → Bool) := fun x i ↦ x i.1
  let eProd : ↥(π ⁻¹' U) ≃ (↥U × ({j : Fin n // j ∉ I} → Bool)) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨π x, hx⟩, fun j ↦ x j.1⟩
      invFun := fun ⟨⟨ε, hε⟩, ψ⟩ ↦
        ⟨fun k ↦ if hk : k ∈ I then ε ⟨k, hk⟩ else ψ ⟨k, hk⟩, by
          have hπ : π (fun k ↦ if hk : k ∈ I then ε ⟨k, hk⟩ else ψ ⟨k, hk⟩) = ε := by
            ext ⟨k, hk⟩; simp [π, hk]
          simpa only [Set.mem_preimage, hπ] using hε⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (funext fun k ↦ by by_cases hk : k ∈ I <;> simp [π, hk])
      right_inv := fun ⟨⟨ε, _⟩, ψ⟩ ↦ Prod.ext
        (Subtype.ext (funext fun ⟨k, hk⟩ ↦ by simp [π, hk]))
        (funext fun ⟨k, hk⟩ ↦ by simp [hk]) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr eProd, Nat.card_prod, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_coe, Fintype.card_fin]

private lemma evenCardEQL_boolCube_not_isCompatRegular {n : ℕ} (hn : 3 ≤ n) :
    ¬ (evenCardEQL (Fin n → Bool) (by
      simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
        two_pow_even (by omega : 1 ≤ n))).IsCompatRegular := by
  classical
  have hEven : Even (Fintype.card (Fin n → Bool)) := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      two_pow_even (by omega : 1 ≤ n)
  let Δ := evenCardEQL (Fin n → Bool) hEven
  let A : Finset (Set (Fin n → Bool)) := Finset.univ.image (boolCubeHalfSpace n)
  have hA_sub : (A : Set (Set (Fin n → Bool))) ⊆ Δ := by
    intro X hX
    rw [Finset.mem_coe, Finset.mem_image] at hX
    obtain ⟨i, _, rfl⟩ := hX
    have hpre : boolCubeHalfSpace n i =
        (fun x : Fin n → Bool ↦ fun j : ↥({i} : Finset (Fin n)) ↦ x j.1) ⁻¹'
          {fun _ ↦ true} := by
      ext x; simp [boolCubeHalfSpace, funext_iff]
    change Even (boolCubeHalfSpace n i).ncard
    rw [hpre, boolCube_preimage_ncard, Finset.card_singleton]
    exact (two_pow_even (by omega : 1 ≤ n - 1)).mul_left _
  have hA_card : 3 ≤ A.card := by
    rw [Finset.card_image_of_injective _ (boolCubeHalfSpace_injective n), Finset.card_univ,
      Fintype.card_fin]
    exact hn
  have hprop : ∀ B : Finset (Set (Fin n → Bool)), B ⊂ A → Δ.IsCompatible (B : Set _) := by
    intro B hBA
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ boolCubeHalfSpace n i ∈ B
    have hI_lt : I.card < n := by
      obtain ⟨X, hXA, hXB⟩ := Finset.exists_of_ssubset hBA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hXA
      have hi : i ∉ I := fun h ↦ hXB (Finset.mem_filter.mp h).2
      have hss : I ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h ↦ hi (h ▸ Finset.mem_univ i)
      simpa using Finset.card_lt_card hss
    let π : (Fin n → Bool) → (↥I → Bool) := fun x i ↦ x i.1
    let B₀ : BooleanSubalgebra (Set (Fin n → Bool)) :=
      { carrier := Set.range (Set.preimage π)
        bot_mem' := ⟨∅, Set.preimage_empty⟩
        compl_mem' := by rintro _ ⟨U, rfl⟩; exact ⟨Uᶜ, Set.preimage_compl⟩
        supClosed' := by rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩; exact ⟨U ∪ V, Set.preimage_union⟩
        infClosed' := by rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩; exact ⟨U ∩ V, Set.preimage_inter⟩ }
    refine ⟨B₀, ?_, ?_⟩
    · rintro _ ⟨U, rfl⟩
      change Even (π ⁻¹' U).ncard
      rw [show π ⁻¹' U = (fun x : Fin n → Bool ↦ fun i : ↥I ↦ x i.1) ⁻¹' U from rfl,
        boolCube_preimage_ncard]
      exact (two_pow_even (by omega : 1 ≤ n - I.card)).mul_left U.ncard
    · intro X hXB
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hBA.subset hXB)
      have hi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hXB⟩
      refine ⟨{ε : ↥I → Bool | ε ⟨i, hi⟩ = true}, ?_⟩
      ext x; simp [π, boolCubeHalfSpace]
  intro hreg
  obtain ⟨B₀, hB₀Δ, hAB₀⟩ := hreg A hA_sub hA_card hprop
  have hsInf_mem : sInf (A : Set (Set (Fin n → Bool))) ∈ B₀ :=
    BooleanSubalgebra.sInf_mem A.finite_toSet hAB₀
  have hsInf_eq : sInf (A : Set (Set (Fin n → Bool))) = {fun _ ↦ true} := by
    ext x
    simp only [Set.sInf_eq_sInter, Set.mem_sInter, Finset.mem_coe, Set.mem_singleton_iff, A]
    constructor
    · intro hx; funext i
      exact hx (boolCubeHalfSpace n i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · rintro rfl X hX
      rw [Finset.mem_image] at hX; obtain ⟨i, _, rfl⟩ := hX; rfl
  have h1 : Even (1 : ℕ) := by
    have hmem := hB₀Δ hsInf_mem
    change Even (sInf (A : Set (Set (Fin n → Bool)))).ncard at hmem
    rw [hsInf_eq, Set.ncard_singleton] at hmem
    exact hmem
  exact Nat.not_even_one h1

/-- For every `n ≥ 3` and every finite nonempty type `S` of cardinality `2 ^ n`, there exists an
enriched quantum logic on `S` that is not compatibility regular. -/
theorem exists_not_isCompatRegular_of_card_eq_two_pow {S : Type*} [Fintype S] [Nonempty S]
    {n : ℕ} (hn : 3 ≤ n) (hcard : Fintype.card S = 2 ^ n) :
    ∃ Δ : EnrichedQuantumLogic S, ¬ Δ.IsCompatRegular := by
  classical
  have hEven : Even (Fintype.card S) := by rw [hcard]; exact two_pow_even (by omega)
  let ΔS := evenCardEQL S hEven
  refine ⟨ΔS, fun hregS ↦ evenCardEQL_boolCube_not_isCompatRegular hn ?_⟩
  let e : S ≃ (Fin n → Bool) := Fintype.equivOfCardEq (by simp [hcard])
  have hpre_mem : ∀ {X : Set (Fin n → Bool)}, Even X.ncard → e ⁻¹' X ∈ ΔS := fun {X} hX ↦ by
    change Even (e ⁻¹' X).ncard
    rwa [Set.ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq])]
  let preHom : BoundedLatticeHom (Set (Fin n → Bool)) (Set S) :=
    { toFun := Set.preimage e, map_bot' := Set.preimage_empty, map_top' := Set.preimage_univ,
      map_sup' := fun _ _ ↦ Set.preimage_union, map_inf' := fun _ _ ↦ Set.preimage_inter }
  let symmPreHom : BoundedLatticeHom (Set S) (Set (Fin n → Bool)) :=
    { toFun := Set.preimage e.symm, map_bot' := Set.preimage_empty, map_top' := Set.preimage_univ,
      map_sup' := fun _ _ ↦ Set.preimage_union, map_inf' := fun _ _ ↦ Set.preimage_inter }
  have hpre_inj : Function.Injective (Set.preimage e) := fun _ _ h ↦
    Set.ext fun y ↦ by simpa using Set.ext_iff.mp h (e.symm y)
  intro A hA hcardA hprop
  let A_S : Finset (Set S) := A.image (Set.preimage e)
  have hA_S_sub : (A_S : Set (Set S)) ⊆ ΔS := by
    intro Y hY; rw [Finset.mem_coe, Finset.mem_image] at hY
    obtain ⟨X, hX, rfl⟩ := hY; exact hpre_mem (hA hX)
  have hA_S_card : 3 ≤ A_S.card := by rwa [Finset.card_image_of_injective _ hpre_inj]
  have hprop_S : ∀ B_S : Finset (Set S), B_S ⊂ A_S → ΔS.IsCompatible (B_S : Set _) := by
    intro B_S hBA_S
    let B : Finset (Set (Fin n → Bool)) := B_S.image (Set.preimage e.symm)
    have hB_sub : B ⊂ A := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun h ↦ ?_⟩
      · intro X hX; rw [Finset.mem_image] at hX; obtain ⟨Y, hY, rfl⟩ := hX
        obtain ⟨X₀, hXA, hXY⟩ := Finset.mem_image.mp (hBA_S.subset hY)
        exact (by ext z; simp [← hXY] : e.symm ⁻¹' Y = X₀) ▸ hXA
      · apply hBA_S.ne; ext Y; constructor
        · exact fun hY ↦ hBA_S.subset hY
        · intro hY; obtain ⟨X, hXA, rfl⟩ := Finset.mem_image.mp hY
          obtain ⟨Y', hY', hY'X⟩ := Finset.mem_image.mp (h ▸ hXA : X ∈ B)
          exact (by ext s; simpa using Set.ext_iff.mp hY'X (e s) : Y' = e ⁻¹' X) ▸ hY'
    obtain ⟨B₀, hB₀_sub, hBB₀⟩ := hprop B hB_sub
    refine ⟨B₀.comap symmPreHom, fun Y hY ↦ ?_, fun Y hY ↦ hBB₀ (Finset.mem_image_of_mem _ hY)⟩
    have hmem : Even (e.symm ⁻¹' Y).ncard := hB₀_sub hY
    rwa [Set.ncard_preimage_of_injective_subset_range e.symm.injective
      (by simp [e.symm.surjective.range_eq])] at hmem
  obtain ⟨B₁, hB₁_sub, hAB₁⟩ := hregS A_S hA_S_sub hA_S_card hprop_S
  refine ⟨B₁.comap preHom, fun X hX ↦ ?_, fun X hX ↦ hAB₁ (Finset.mem_image_of_mem _ hX)⟩
  have hmem : Even (e ⁻¹' X).ncard := hB₁_sub hX
  rwa [Set.ncard_preimage_of_injective_subset_range e.injective
    (by simp [e.surjective.range_eq])] at hmem

/-- For every `n ≥ 3`, there exists an enriched quantum logic on `Fin (2 ^ n)` that is not
compatibility regular. -/
theorem exists_not_isCompatRegular_fin_two_pow {n : ℕ} (hn : 3 ≤ n) :
    ∃ Δ : EnrichedQuantumLogic (Fin (2 ^ n)), ¬ Δ.IsCompatRegular :=
  exists_not_isCompatRegular_of_card_eq_two_pow hn (Fintype.card_fin (2 ^ n))

/-- Sharpness at `n = 2`: `evenCardEQL (Fin 4)` agrees with `ConcreteLogic.evenCard 2`, is a
lattice EQL, and hence is compatibility regular. -/
theorem evenCardEQL_fin_four_isCompatRegular :
    (evenCardEQL (Fin 4) ⟨2, by decide⟩).IsCompatRegular := by
  let Δ := evenCardEQL (Fin 4) ⟨2, by decide⟩
  refine isCompatRegular_of_lattice Δ fun A B ↦ ?_
  have hlat := (ConcreteLogic.isLatticeOrdered_evenCard_two
    ⟨A.1, ConcreteLogic.mem_evenCard_iff.mpr A.2⟩
    ⟨B.1, ConcreteLogic.mem_evenCard_iff.mpr B.2⟩).1
  obtain ⟨C, hC⟩ := hlat
  refine ⟨⟨(C : Set (Fin 4)), ConcreteLogic.mem_evenCard_iff.mp C.2⟩,
    ⟨fun Z hZ ↦ ?_, fun W hW ↦ ?_⟩⟩
  · rcases Set.mem_insert_iff.mp hZ with rfl | hZ
    · exact hC.1 (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hZ]
      exact hC.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · have hle : C ≤ ⟨W.1, ConcreteLogic.mem_evenCard_iff.mpr W.2⟩ := hC.2 (by
      rintro U (rfl | hU)
      · exact hW (Set.mem_insert _ _)
      · rw [Set.mem_singleton_iff.mp hU]
        exact hW (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact hle

end CounterexampleTheorem2_1

end EnrichedQuantumLogic

end Papers.arxiv_2401_13651

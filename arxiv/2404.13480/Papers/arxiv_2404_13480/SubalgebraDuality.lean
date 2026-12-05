module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13480.Basic
public import Papers.arxiv_2404_13480.Morphisms
public import Papers.arxiv_2404_13480.BooleanEquivalences
public import Papers.arxiv_2404_13480.Witnesses
public import Papers.arxiv_2404_13480.TFrameRepresentation
public import Papers.arxiv_2404_13480.TopologicalDuality
public import Papers.arxiv_2404_13480.Subalgebras

/-!
# Dual Order Isomorphism and Complete Lattice of C-Equivalences

This module formalizes the second half of Section 7 of *Conditional algebras* (Sergio Celani, Rafał
Gruszczyński, and Paula Menchón, `arXiv:2404.13480`, 2025-02-27):

1. **Dual order isomorphism**: defines `ConditionalSubalgebra.toCEquivalence` and
   `ConditionalSpace.CEquivalence.conditionalSubalgebra`, and proves Theorem 7.6
   (`ConditionalAlgebra.subalgebraOrderIsoCEquivalence` and spatial version
   `ConditionalSpace.subalgebraClopensOrderIsoCEquivalence`).
2. **Complete lattice structure**: proves closure of C-equivalences under arbitrary suprema
   (`ConditionalSpace.isCEquivalence_sSup`) and constructs
   `ConditionalSpace.CEquivalence.instCompleteLattice` (where `⊥`, `⊔`, and `sSup` agree with
   `BooleanEquivalence X` while `⊤`, `⊓`, and `sInf` are taken internally among C-equivalences).
3. **Concrete witnesses**: positive witnesses on `TrivialCondAlgebra (Bool × Bool)` and
   `NatPowCondAlgebra.paritySubalgebra` (realizing a strict intermediate C-equivalence
   `⊥ < E < ⊤`), together with a four-element conditional algebra `ConstCondAlgebra` witnessing
   `¬ ConditionalSpace.IsCEquivalence (⊤ : BooleanEquivalence (StoneSpectrum ConstCondAlgebra))`.

## Main declarations

- `Papers.arxiv_2404_13480.ConditionalSubalgebra.toCEquivalence`,
  `ConditionalSpace.CEquivalence.conditionalSubalgebra`,
  `ConditionalAlgebra.subalgebraOrderIsoCEquivalence`,
  `ConditionalAlgebra.isCEquivalence_sSup_stoneSpectrum`,
  `ConditionalSpace.isCEquivalence_sSup`, `ConditionalSpace.CEquivalence.instCompleteLattice`,
  `ConditionalSubalgebra.toCEquivalence_inf`, `ConditionalSubalgebra.toCEquivalence_sup`,
  `ConditionalSpace.subalgebraClopensOrderIsoCEquivalence`
- `TrivialCondAlgebra.boolProd_subalgebraOrderIsoCEquivalence_witness`,
  `NatPowCondAlgebra.paritySubalgebra_cEquivalence_witness`,
  `ConstCondAlgebra`, `ConstCondAlgebra.bot_conditionalSubalgebra_eq_top`,
  `ConstCondAlgebra.not_isCEquivalence_top`,
  `ConstCondAlgebra.top_cEquivalence_lt_top_booleanEquivalence`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27),
Section 7 (lines 1300–1305):

- Theorem 7.6 (lines 1300–1304): `ConditionalAlgebra.subalgebraOrderIsoCEquivalence`,
  `ConditionalSpace.CEquivalence.instCompleteLattice`,
  `ConditionalSpace.subalgebraClopensOrderIsoCEquivalence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

open scoped ConditionalAlgebra

/-! ### Dual order isomorphism and complete lattice structure (Theorem 7.6) -/

namespace ConditionalSubalgebra

section ToCEquivalence

variable {A : Type*} [ConditionalAlgebra A]

/-- The C-equivalence $E_L$ on `StoneSpectrum A` associated with a conditional subalgebra
`L : ConditionalSubalgebra A`. -/
def toCEquivalence (L : ConditionalSubalgebra A) :
    ConditionalSpace.CEquivalence (StoneSpectrum A) where
  toBooleanEquivalence := stoneRel L.toBooleanSubalgebra
  isCEquivalence' :=
    (ConditionalAlgebra.isCEquivalence_stoneRel_iff L.toBooleanSubalgebra).mpr
      fun _ ha _ hb ↦ L.condi_mem ha hb

/-- Definitional unfolding of `ConditionalSubalgebra.toCEquivalence`. -/
lemma toCEquivalence_def (L : ConditionalSubalgebra A) :
    L.toCEquivalence.toBooleanEquivalence = stoneRel L.toBooleanSubalgebra := rfl

@[simp, grind =]
lemma toBooleanEquivalence_toCEquivalence (L : ConditionalSubalgebra A) :
    L.toCEquivalence.toBooleanEquivalence = stoneRel L.toBooleanSubalgebra := rfl

@[simp, grind =]
lemma toCEquivalence_apply (L : ConditionalSubalgebra A) (u v : StoneSpectrum A) :
    L.toCEquivalence u v ↔ ∀ b ∈ L, b ∈ u ↔ b ∈ v := Iff.rfl

@[simp, grind =]
theorem toCEquivalence_top : (⊤ : ConditionalSubalgebra A).toCEquivalence = ⊥ :=
  ConditionalSpace.CEquivalence.toBooleanEquivalence_injective stoneRel_top

end ToCEquivalence

end ConditionalSubalgebra

namespace ConditionalSpace.CEquivalence

section ToConditionalSubalgebra

variable {A : Type*} [ConditionalAlgebra A]

/-- The conditional subalgebra $B_E$ of `A` associated with a C-equivalence `E` on
`StoneSpectrum A`. -/
def conditionalSubalgebra (E : CEquivalence (StoneSpectrum A)) : ConditionalSubalgebra A :=
  ConditionalSubalgebra.ofBooleanSubalgebra E.toBooleanEquivalence.subalgebra
    fun {a b} ha hb ↦
      (ConditionalAlgebra.isCEquivalence_iff_condi_mem_subalgebra E.toBooleanEquivalence).mp
        E.isCEquivalence a ha b hb

/-- Definitional unfolding of `ConditionalSpace.CEquivalence.conditionalSubalgebra`. -/
lemma conditionalSubalgebra_def (E : CEquivalence (StoneSpectrum A)) :
    E.conditionalSubalgebra =
      ConditionalSubalgebra.ofBooleanSubalgebra E.toBooleanEquivalence.subalgebra
        (fun {a b} ha hb ↦
          (ConditionalAlgebra.isCEquivalence_iff_condi_mem_subalgebra E.toBooleanEquivalence).mp
            E.isCEquivalence a ha b hb) := rfl

@[simp, grind =]
lemma toBooleanSubalgebra_conditionalSubalgebra (E : CEquivalence (StoneSpectrum A)) :
    E.conditionalSubalgebra.toBooleanSubalgebra = E.toBooleanEquivalence.subalgebra := rfl

@[simp, grind =]
lemma mem_conditionalSubalgebra (E : CEquivalence (StoneSpectrum A)) (a : A) :
    a ∈ E.conditionalSubalgebra ↔ IsRelClosed E (StoneSpectrum.basicSet a) := Iff.rfl

@[simp, grind =]
theorem conditionalSubalgebra_toCEquivalence (L : ConditionalSubalgebra A) :
    L.toCEquivalence.conditionalSubalgebra = L := by
  apply ConditionalSubalgebra.toBooleanSubalgebra_injective
  rw [toBooleanSubalgebra_conditionalSubalgebra,
    ConditionalSubalgebra.toBooleanEquivalence_toCEquivalence, subalgebra_stoneRel]

@[simp, grind =]
theorem toCEquivalence_conditionalSubalgebra (E : CEquivalence (StoneSpectrum A)) :
    E.conditionalSubalgebra.toCEquivalence = E := by
  apply toBooleanEquivalence_injective
  rw [ConditionalSubalgebra.toBooleanEquivalence_toCEquivalence,
    toBooleanSubalgebra_conditionalSubalgebra, BooleanEquivalence.stoneRel_subalgebra]

@[simp, grind =]
theorem conditionalSubalgebra_bot :
    (⊥ : CEquivalence (StoneSpectrum A)).conditionalSubalgebra = ⊤ := by
  rw [← ConditionalSubalgebra.toCEquivalence_top, conditionalSubalgebra_toCEquivalence]

end ToConditionalSubalgebra

end ConditionalSpace.CEquivalence

namespace ConditionalAlgebra

/-- Dual isomorphism of conditional subalgebras and C-equivalences: for any
conditional algebra `A`, `L ↦ L.toCEquivalence` establishes a dual order isomorphism
`ConditionalSubalgebra A ≃o (ConditionalSpace.CEquivalence (StoneSpectrum A))ᵒᵈ`. -/
def subalgebraOrderIsoCEquivalence (A : Type*) [ConditionalAlgebra A] :
    ConditionalSubalgebra A ≃o (ConditionalSpace.CEquivalence (StoneSpectrum A))ᵒᵈ where
  toFun L := OrderDual.toDual L.toCEquivalence
  invFun E := (OrderDual.ofDual E).conditionalSubalgebra
  left_inv L := ConditionalSpace.CEquivalence.conditionalSubalgebra_toCEquivalence L
  right_inv E := congrArg OrderDual.toDual
    (ConditionalSpace.CEquivalence.toCEquivalence_conditionalSubalgebra (OrderDual.ofDual E))
  map_rel_iff' {L₁ L₂} := by
    change L₂.toCEquivalence ≤ L₁.toCEquivalence ↔ L₁ ≤ L₂
    change stoneRel L₂.toBooleanSubalgebra ≤ stoneRel L₁.toBooleanSubalgebra ↔
      L₁.toBooleanSubalgebra ≤ L₂.toBooleanSubalgebra
    exact (subalgebraOrderIsoBooleanEquivalence A).map_rel_iff
      (a := L₁.toBooleanSubalgebra) (b := L₂.toBooleanSubalgebra)

/-- Definitional unfolding of `ConditionalAlgebra.subalgebraOrderIsoCEquivalence`. -/
lemma subalgebraOrderIsoCEquivalence_def (A : Type*) [ConditionalAlgebra A] :
    (subalgebraOrderIsoCEquivalence A :
        ConditionalSubalgebra A → (ConditionalSpace.CEquivalence (StoneSpectrum A))ᵒᵈ) =
      fun L ↦ OrderDual.toDual L.toCEquivalence := rfl

@[simp, grind =]
lemma subalgebraOrderIsoCEquivalence_apply {A : Type*} [ConditionalAlgebra A]
    (L : ConditionalSubalgebra A) :
    subalgebraOrderIsoCEquivalence A L = OrderDual.toDual L.toCEquivalence := rfl

@[simp, grind =]
lemma subalgebraOrderIsoCEquivalence_symm_apply {A : Type*} [ConditionalAlgebra A]
    (E : (ConditionalSpace.CEquivalence (StoneSpectrum A))ᵒᵈ) :
    (subalgebraOrderIsoCEquivalence A).symm E = (OrderDual.ofDual E).conditionalSubalgebra := rfl

/-- On `StoneSpectrum A`, the supremum in `BooleanEquivalence (StoneSpectrum A)` of any family of
C-equivalences is again a C-equivalence. -/
theorem isCEquivalence_sSup_stoneSpectrum {A : Type*} [ConditionalAlgebra A]
    {S : Set (BooleanEquivalence (StoneSpectrum A))}
    (hS : ∀ E ∈ S, ConditionalSpace.IsCEquivalence E) :
    ConditionalSpace.IsCEquivalence (sSup S) := by
  let T : Set (ConditionalSubalgebra A) := {L | stoneRel L.toBooleanSubalgebra ∈ S}
  have hstone : stoneRel (sInf T).toBooleanSubalgebra = sSup S := by
    refine le_antisymm ?_ (sSup_le fun E hE ↦ ?_)
    · rw [← BooleanEquivalence.stoneRel_subalgebra (sSup S), ← OrderDual.toDual_le_toDual,
        ← subalgebraOrderIsoBooleanEquivalence_apply,
        ← subalgebraOrderIsoBooleanEquivalence_apply,
        (subalgebraOrderIsoBooleanEquivalence A).le_iff_le]
      intro a ha
      rw [ConditionalSubalgebra.mem_toBooleanSubalgebra, ConditionalSubalgebra.mem_sInf]
      intro L hLT
      have hES : stoneRel L.toBooleanSubalgebra ≤ sSup S := le_sSup hLT
      rw [← BooleanEquivalence.stoneRel_subalgebra (sSup S), ← OrderDual.toDual_le_toDual,
        ← subalgebraOrderIsoBooleanEquivalence_apply,
        ← subalgebraOrderIsoBooleanEquivalence_apply,
        (subalgebraOrderIsoBooleanEquivalence A).le_iff_le] at hES
      exact hES ha
    · have hcond : ∀ a ∈ E.subalgebra, ∀ b ∈ E.subalgebra, a ▷ b ∈ E.subalgebra :=
        (isCEquivalence_iff_condi_mem_subalgebra E).mp (hS E hE)
      let L : ConditionalSubalgebra A :=
        ConditionalSubalgebra.ofBooleanSubalgebra E.subalgebra fun {a b} ha hb ↦ hcond a ha b hb
      have hLstone : stoneRel L.toBooleanSubalgebra = E := BooleanEquivalence.stoneRel_subalgebra E
      have hLT : L ∈ T := by change stoneRel L.toBooleanSubalgebra ∈ S; rwa [hLstone]
      have hle : subalgebraOrderIsoBooleanEquivalence A (sInf T).toBooleanSubalgebra ≤
          subalgebraOrderIsoBooleanEquivalence A L.toBooleanSubalgebra :=
        (subalgebraOrderIsoBooleanEquivalence A).le_iff_le.mpr (sInf_le hLT)
      rw [subalgebraOrderIsoBooleanEquivalence_apply, subalgebraOrderIsoBooleanEquivalence_apply,
        OrderDual.toDual_le_toDual] at hle
      rwa [hLstone] at hle
  rw [← hstone, isCEquivalence_stoneRel_iff]
  exact fun _ ha _ hb ↦ (sInf T).condi_mem ha hb

end ConditionalAlgebra

namespace ConditionalSpace

section CompleteLatticeStructure

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TotallyDisconnectedSpace X] [ConditionalSpace X]

/-- Arbitrary suprema of C-equivalences in `BooleanEquivalence X` are C-equivalences. -/
theorem isCEquivalence_sSup {S : Set (BooleanEquivalence X)} (hS : ∀ E ∈ S, IsCEquivalence E) :
    IsCEquivalence (sSup S) := by
  let e := evalEquiv X
  rw [← ConditionalSpaceEquiv.isCEquivalence_map_iff e (sSup S)]
  have hmap : BooleanEquivalence.map e.toHomeomorph (sSup S) =
      sSup (BooleanEquivalence.map e.toHomeomorph '' S) := by
    rw [← BooleanEquivalence.mapOrderIso_apply, OrderIso.map_sSup, ← sSup_image]
    rfl
  rw [hmap]
  refine ConditionalAlgebra.isCEquivalence_sSup_stoneSpectrum ?_
  rintro _ ⟨E, hE, rfl⟩
  exact (ConditionalSpaceEquiv.isCEquivalence_map_iff e E).mpr (hS E hE)

/-- Binary joins of C-equivalences in `BooleanEquivalence X` are C-equivalences. -/
theorem isCEquivalence_sup {E₁ E₂ : BooleanEquivalence X}
    (h₁ : IsCEquivalence E₁) (h₂ : IsCEquivalence E₂) : IsCEquivalence (E₁ ⊔ E₂) := by
  rw [← sSup_pair]
  exact isCEquivalence_sSup (by rintro E (rfl | rfl) <;> assumption)

namespace CEquivalence

/-- Supremum of a set of C-equivalences on `X`, computed as their supremum in
`BooleanEquivalence X`. -/
instance instSupSet : SupSet (CEquivalence X) where
  sSup S := ⟨sSup (toBooleanEquivalence '' S),
    isCEquivalence_sSup (by rintro _ ⟨E, _, rfl⟩; exact E.isCEquivalence)⟩

/-- Binary join of C-equivalences on `X`, computed as their join in `BooleanEquivalence X`. -/
instance instMax : Max (CEquivalence X) where
  max E₁ E₂ := ⟨E₁.toBooleanEquivalence ⊔ E₂.toBooleanEquivalence,
    isCEquivalence_sup E₁.isCEquivalence E₂.isCEquivalence⟩

/-- Complete lattice structure on `CEquivalence X` (with `⊥`, `⊔`, and `sSup` matching
`BooleanEquivalence X`, and `⊤`, `⊓`, and `sInf` taken internally within C-equivalences). -/
instance instCompleteLattice : CompleteLattice (CEquivalence X) where
  bot := ⊥
  bot_le E x y h := by
    rw [toBooleanEquivalence_bot, BooleanEquivalence.bot_apply_of_totallySeparated] at h
    subst h
    exact E.refl x
  sup := (· ⊔ ·)
  le_sup_left _ _ := le_sup_left (α := BooleanEquivalence X)
  le_sup_right _ _ := le_sup_right (α := BooleanEquivalence X)
  sup_le _ _ _ h₁ h₂ := sup_le (α := BooleanEquivalence X) h₁ h₂
  __ := completeLatticeOfSup (CEquivalence X) fun S ↦
    ⟨fun E hE ↦ le_sSup (α := BooleanEquivalence X) (Set.mem_image_of_mem toBooleanEquivalence hE),
      fun U hU ↦ sSup_le (α := BooleanEquivalence X)
        (by rintro _ ⟨E, hE, rfl⟩; exact hU hE)⟩

@[simp, grind =] lemma toBooleanEquivalence_sup (E₁ E₂ : CEquivalence X) :
    (E₁ ⊔ E₂).toBooleanEquivalence = E₁.toBooleanEquivalence ⊔ E₂.toBooleanEquivalence := rfl

@[simp, grind =] lemma toBooleanEquivalence_sSup (S : Set (CEquivalence X)) :
    (sSup S).toBooleanEquivalence = sSup (toBooleanEquivalence '' S) := rfl

/-- On `StoneSpectrum A`, the coarsest C-equivalence `⊤ : CEquivalence (StoneSpectrum A)` equals
`(⊥ : ConditionalSubalgebra A).toCEquivalence`. -/
@[simp, grind =]
theorem toCEquivalence_bot_stoneSpectrum (A : Type*) [ConditionalAlgebra A] :
    (⊥ : ConditionalSubalgebra A).toCEquivalence =
      (⊤ : CEquivalence (StoneSpectrum A)) :=
  congrArg OrderDual.ofDual (ConditionalAlgebra.subalgebraOrderIsoCEquivalence A).map_bot

/-- On `StoneSpectrum A`, `conditionalSubalgebra ⊤ = ⊥`. -/
@[simp, grind =]
theorem conditionalSubalgebra_top (A : Type*) [ConditionalAlgebra A] :
    (⊤ : CEquivalence (StoneSpectrum A)).conditionalSubalgebra = ⊥ := by
  rw [← toCEquivalence_bot_stoneSpectrum, conditionalSubalgebra_toCEquivalence]

end CEquivalence

variable (X) in
/-- Spatial dual order isomorphism between conditional subalgebras of `TopologicalSpace.Clopens X`
and C-equivalences on an arbitrary conditional space `X`. -/
noncomputable def subalgebraClopensOrderIsoCEquivalence :
    ConditionalSubalgebra (TopologicalSpace.Clopens X) ≃o (CEquivalence X)ᵒᵈ :=
  (ConditionalAlgebra.subalgebraOrderIsoCEquivalence (TopologicalSpace.Clopens X)).trans
    (OrderIso.dual (ConditionalSpaceEquiv.cEquivalenceOrderIso (evalEquiv X)).symm)

/-- Definitional unfolding of `ConditionalSpace.subalgebraClopensOrderIsoCEquivalence`. -/
lemma subalgebraClopensOrderIsoCEquivalence_def :
    (subalgebraClopensOrderIsoCEquivalence X :
        ConditionalSubalgebra (TopologicalSpace.Clopens X) → (CEquivalence X)ᵒᵈ) =
      fun L ↦ OrderDual.toDual
        ((ConditionalSpaceEquiv.cEquivalenceOrderIso (evalEquiv X)).symm L.toCEquivalence) := rfl

@[simp, grind =]
lemma subalgebraClopensOrderIsoCEquivalence_apply
    (L : ConditionalSubalgebra (TopologicalSpace.Clopens X)) :
    subalgebraClopensOrderIsoCEquivalence X L = OrderDual.toDual
      ((ConditionalSpaceEquiv.cEquivalenceOrderIso (evalEquiv X)).symm L.toCEquivalence) := rfl

@[simp, grind =]
lemma subalgebraClopensOrderIsoCEquivalence_symm_apply (E : (CEquivalence X)ᵒᵈ) :
    (subalgebraClopensOrderIsoCEquivalence X).symm E =
      (ConditionalSpaceEquiv.cEquivalenceOrderIso (evalEquiv X)
        (OrderDual.ofDual E)).conditionalSubalgebra := rfl

end CompleteLatticeStructure

end ConditionalSpace

namespace ConditionalSubalgebra

/-- Under `subalgebraOrderIsoCEquivalence`, binary meets of conditional subalgebras correspond to
binary joins of C-equivalences. -/
theorem toCEquivalence_inf {A : Type*} [ConditionalAlgebra A]
    (L₁ L₂ : ConditionalSubalgebra A) :
    (L₁ ⊓ L₂).toCEquivalence = L₁.toCEquivalence ⊔ L₂.toCEquivalence :=
  congrArg OrderDual.ofDual ((ConditionalAlgebra.subalgebraOrderIsoCEquivalence A).map_inf L₁ L₂)

/-- Under `subalgebraOrderIsoCEquivalence`, binary joins of conditional subalgebras correspond to
binary meets of C-equivalences. -/
theorem toCEquivalence_sup {A : Type*} [ConditionalAlgebra A]
    (L₁ L₂ : ConditionalSubalgebra A) :
    (L₁ ⊔ L₂).toCEquivalence = L₁.toCEquivalence ⊓ L₂.toCEquivalence :=
  congrArg OrderDual.ofDual ((ConditionalAlgebra.subalgebraOrderIsoCEquivalence A).map_sup L₁ L₂)

end ConditionalSubalgebra

/-! ### Concrete non-degenerate and separation witnesses -/

section Witnesses

namespace TrivialCondAlgebra

/-- Positive subalgebra-duality witness on `TrivialCondAlgebra (Bool × Bool)`:
`boolProdTwoElemSubalgebra = ⊥ < ⊤` corresponds to `⊤ : BooleanEquivalence` and `⊤` corresponds
to `⊥`, realizing `⊥ < ⊤` in `CEquivalence (StoneSpectrum (TrivialCondAlgebra (Bool × Bool)))`. -/
theorem boolProd_subalgebraOrderIsoCEquivalence_witness :
    boolProdTwoElemSubalgebra = (⊥ : ConditionalSubalgebra (TrivialCondAlgebra (Bool × Bool))) ∧
      boolProdTwoElemSubalgebra < ⊤ ∧
      boolProdTwoElemSubalgebra.toCEquivalence.toBooleanEquivalence =
        (⊤ : BooleanEquivalence (StoneSpectrum (TrivialCondAlgebra (Bool × Bool)))) ∧
      (⊤ : ConditionalSubalgebra (TrivialCondAlgebra (Bool × Bool))).toCEquivalence = ⊥ ∧
      (⊥ : ConditionalSpace.CEquivalence (StoneSpectrum (TrivialCondAlgebra (Bool × Bool)))) <
        ⊤ := by
  have hbotSub : boolProdTwoElemSubalgebra.toBooleanSubalgebra =
      (⊥ : BooleanSubalgebra (TrivialCondAlgebra (Bool × Bool))) := rfl
  have hbot : boolProdTwoElemSubalgebra =
      (⊥ : ConditionalSubalgebra (TrivialCondAlgebra (Bool × Bool))) := by
    refine le_antisymm (fun a ha ↦ ?_) bot_le
    rw [← ConditionalSubalgebra.mem_toBooleanSubalgebra, hbotSub, BooleanSubalgebra.mem_bot] at ha
    rcases ha with rfl | rfl
    · exact ConditionalSubalgebra.bot_mem _
    · exact ConditionalSubalgebra.top_mem _
  have htopEq : boolProdTwoElemSubalgebra.toCEquivalence.toBooleanEquivalence =
      (⊤ : BooleanEquivalence (StoneSpectrum (TrivialCondAlgebra (Bool × Bool)))) := by
    rw [ConditionalSubalgebra.toBooleanEquivalence_toCEquivalence, hbotSub, stoneRel_bot]
  have hlt : (⊥ : ConditionalSpace.CEquivalence
      (StoneSpectrum (TrivialCondAlgebra (Bool × Bool)))) < ⊤ := by
    refine lt_of_le_of_ne bot_le fun heq ↦ ?_
    have hrel : (⊥ : ConditionalSpace.CEquivalence
        (StoneSpectrum (TrivialCondAlgebra (Bool × Bool))))
        trivialBoolProdFst trivialBoolProdSnd := by
      have htop : (⊤ : ConditionalSpace.CEquivalence
          (StoneSpectrum (TrivialCondAlgebra (Bool × Bool)))) =
          boolProdTwoElemSubalgebra.toCEquivalence := by
        rw [← ConditionalSpace.CEquivalence.toCEquivalence_bot_stoneSpectrum, ← hbot]
      rw [heq, htop]
      change boolProdTwoElemSubalgebra.toCEquivalence.toBooleanEquivalence
        trivialBoolProdFst trivialBoolProdSnd
      rw [htopEq]
      trivial
    exact boolProd_ultrafilterFrame_witness.1
      ((ConditionalSpace.CEquivalence.bot_apply trivialBoolProdFst trivialBoolProdSnd).mp hrel)
  exact ⟨hbot, boolProd_witness.2.2.2, htopEq, ConditionalSubalgebra.toCEquivalence_top, hlt⟩

end TrivialCondAlgebra

namespace NatPowCondAlgebra

/-- Concrete intermediate C-equivalence witness on `NatPowCondAlgebra`: `paritySubalgebra` lies
strictly between `⊥` and `⊤`, yielding a strict chain `⊥ < E < ⊤` in
`ConditionalSpace.CEquivalence (StoneSpectrum NatPowCondAlgebra)`. -/
theorem paritySubalgebra_cEquivalence_witness :
    (⊥ : ConditionalSubalgebra NatPowCondAlgebra) < paritySubalgebra ∧
      paritySubalgebra < ⊤ ∧
      (⊥ : ConditionalSpace.CEquivalence (StoneSpectrum NatPowCondAlgebra)) <
        paritySubalgebra.toCEquivalence ∧
      paritySubalgebra.toCEquivalence < ⊤ := by
  have hevenNotBot : ofSet evenSet ∉ (⊥ : BooleanSubalgebra NatPowCondAlgebra) := by
    rw [BooleanSubalgebra.mem_bot]
    rintro (h | h)
    · have h0 : (0 : ℕ) ∈ (⊥ : NatPowCondAlgebra) := h ▸ (by decide : Even 0)
      exact h0
    · have h1 : (1 : ℕ) ∈ ofSet evenSet := h.symm ▸ (trivial : (1 : ℕ) ∈ (⊤ : NatPowCondAlgebra))
      exact (by decide : ¬ Even 1) h1
  have hevenMem : ofSet evenSet ∈ paritySubalgebra := Or.inr (Or.inl rfl)
  have hbotLt : (⊥ : ConditionalSubalgebra NatPowCondAlgebra) < paritySubalgebra := by
    refine lt_of_le_of_ne bot_le fun heq ↦ hevenNotBot ?_
    let Lbot : ConditionalSubalgebra NatPowCondAlgebra :=
      ConditionalSubalgebra.ofBooleanSubalgebra (⊥ : BooleanSubalgebra NatPowCondAlgebra)
        fun {a b} ha hb ↦ by
          rw [BooleanSubalgebra.mem_bot] at ha hb
          rcases hb with rfl | rfl
          · rcases ha with rfl | rfl
            · exact BooleanSubalgebra.mem_bot.mpr (Or.inr (natPowCond_of_subset Set.Subset.rfl))
            · exact BooleanSubalgebra.mem_bot.mpr (Or.inl
                (natPowCond_of_not_subset_of_evenSet_subset (fun h ↦ h (Set.mem_univ 0))
                  (Set.subset_univ _)))
          · exact BooleanSubalgebra.mem_bot.mpr (Or.inr (ConditionalAlgebra.condi_top a))
    exact (bot_le : (⊥ : ConditionalSubalgebra NatPowCondAlgebra) ≤ Lbot) (heq ▸ hevenMem)
  have hsingNotMem : ofSet ({0} : Set ℕ) ∉ paritySubalgebra := by
    rintro (h | h | h | h)
    · exact (h ▸ Set.mem_singleton 0 : (0 : ℕ) ∈ (⊥ : NatPowCondAlgebra))
    · exact (by decide : (2 : ℕ) ≠ 0) (h ▸ (by decide : Even 2) : (2 : ℕ) ∈ ofSet ({0} : Set ℕ))
    · exact (h ▸ Set.mem_singleton 0 : (0 : ℕ) ∈ (ofSet evenSet)ᶜ) (by decide : Even 0)
    · exact (by decide : (1 : ℕ) ≠ 0)
        (h ▸ (trivial : (1 : ℕ) ∈ (⊤ : NatPowCondAlgebra)) : (1 : ℕ) ∈ ofSet ({0} : Set ℕ))
  have hltTop : paritySubalgebra < ⊤ :=
    lt_of_le_of_ne le_top fun heq ↦ hsingNotMem (heq ▸ ConditionalSubalgebra.mem_top _)
  have hbotC : (⊥ : ConditionalSpace.CEquivalence (StoneSpectrum NatPowCondAlgebra)) <
      paritySubalgebra.toCEquivalence := by
    have h :=
      (ConditionalAlgebra.subalgebraOrderIsoCEquivalence NatPowCondAlgebra).lt_iff_lt.mpr hltTop
    rw [ConditionalAlgebra.subalgebraOrderIsoCEquivalence_apply,
      ConditionalAlgebra.subalgebraOrderIsoCEquivalence_apply, OrderDual.toDual_lt_toDual,
      ConditionalSubalgebra.toCEquivalence_top] at h
    exact h
  have htopC : paritySubalgebra.toCEquivalence < ⊤ := by
    have h :=
      (ConditionalAlgebra.subalgebraOrderIsoCEquivalence NatPowCondAlgebra).lt_iff_lt.mpr hbotLt
    rw [ConditionalAlgebra.subalgebraOrderIsoCEquivalence_apply,
      ConditionalAlgebra.subalgebraOrderIsoCEquivalence_apply, OrderDual.toDual_lt_toDual,
      ConditionalSpace.CEquivalence.toCEquivalence_bot_stoneSpectrum] at h
    exact h
  exact ⟨hbotLt, hltTop, hbotC, htopC⟩

end NatPowCondAlgebra

/-- Four-element conditional algebra on `Bool × Bool` with `a ▷ b = if b = ⊤ then ⊤ else
(true, false)`, separating `BooleanEquivalence` from `ConditionalSpace.CEquivalence`. -/
def ConstCondAlgebra : Type := Bool × Bool

namespace ConstCondAlgebra

/-- Canonical equivalence identifying `Bool × Bool` with `ConstCondAlgebra`. -/
def of : Bool × Bool ≃ ConstCondAlgebra := Equiv.refl (Bool × Bool)

/-- Power-product `BooleanAlgebra` structure on `ConstCondAlgebra`. -/
instance instBooleanAlgebra : BooleanAlgebra ConstCondAlgebra :=
  inferInstanceAs (BooleanAlgebra (Bool × Bool))

/-- `ConstCondAlgebra` is nontrivial. -/
instance instNontrivial : Nontrivial ConstCondAlgebra :=
  inferInstanceAs (Nontrivial (Bool × Bool))

/-- Conditional algebra structure on `ConstCondAlgebra` with
`a ▷ b = if of.symm b = (true, true) then ⊤ else of (true, false)`. -/
instance instConditionalAlgebra : ConditionalAlgebra ConstCondAlgebra where
  condi _ b := if of.symm b = (true, true) then ⊤ else of (true, false)
  condi_top _ := rfl
  condi_inf _ b c := by
    rw [← of.apply_symm_apply b, ← of.apply_symm_apply c]
    rcases of.symm b with ⟨b₁, b₂⟩
    rcases of.symm c with ⟨c₁, c₂⟩
    cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> rfl
  sup_condi_le _ _ _ := le_inf le_rfl le_rfl

/-- Evaluating `⊥ ▷ ⊥` in `ConstCondAlgebra` gives `of (true, false)`. -/
lemma bot_condi_bot : (⊥ : ConstCondAlgebra) ▷ ⊥ = of (true, false) := rfl

/-- Evaluating `a ▷ b` on `ConstCondAlgebra` by definition. -/
@[simp, grind =] lemma condi_eq (a b : ConstCondAlgebra) :
    a ▷ b = if of.symm b = (true, true) then ⊤ else of (true, false) := rfl

/-- In `ConstCondAlgebra`, every conditional subalgebra equals `⊤` (so `⊥ = ⊤` in
`ConditionalSubalgebra ConstCondAlgebra` and `⊥ = ⊤` in `CEquivalence`). -/
theorem bot_conditionalSubalgebra_eq_top :
    (⊥ : ConditionalSubalgebra ConstCondAlgebra) = ⊤ := by
  refine le_antisymm le_top fun x _ ↦ ?_
  have htf : of (true, false) ∈ (⊥ : ConditionalSubalgebra ConstCondAlgebra) :=
    bot_condi_bot ▸ ConditionalSubalgebra.condi_mem (ConditionalSubalgebra.bot_mem _)
      (ConditionalSubalgebra.bot_mem _)
  have hft : of (false, true) ∈ (⊥ : ConditionalSubalgebra ConstCondAlgebra) :=
    ConditionalSubalgebra.compl_mem htf
  rw [← of.apply_symm_apply x]
  rcases of.symm x with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂
  · exact ConditionalSubalgebra.bot_mem _
  · exact hft
  · exact htf
  · exact ConditionalSubalgebra.top_mem _

/-- In `ConstCondAlgebra`, the minimal Boolean subalgebra `⊥ = {⊥, ⊤}` is not closed under `▷`,
so `⊤ : BooleanEquivalence (StoneSpectrum ConstCondAlgebra)` is not a C-equivalence. -/
theorem not_isCEquivalence_top :
    ¬ ConditionalSpace.IsCEquivalence
      (⊤ : BooleanEquivalence (StoneSpectrum ConstCondAlgebra)) := by
  rw [← stoneRel_bot, ConditionalAlgebra.isCEquivalence_stoneRel_iff]
  intro hclosed
  have hmem : (⊥ : ConstCondAlgebra) ▷ ⊥ ∈ (⊥ : BooleanSubalgebra ConstCondAlgebra) :=
    hclosed ⊥ BooleanSubalgebra.bot_mem ⊥ BooleanSubalgebra.bot_mem
  rw [bot_condi_bot, BooleanSubalgebra.mem_bot] at hmem
  rcases hmem with hbot | htop
  · exact Bool.false_ne_true (congrArg (fun x ↦ (of.symm x).1) hbot).symm
  · exact Bool.false_ne_true (congrArg (fun x ↦ (of.symm x).2) htop)

/-- In `ConstCondAlgebra`, `⊥ < ⊤` holds in `BooleanEquivalence (StoneSpectrum ConstCondAlgebra)`,
whereas all C-equivalences collapse to `⊥` and `⊤ : CEquivalence` is strictly finer than
`⊤ : BooleanEquivalence`. -/
theorem top_cEquivalence_lt_top_booleanEquivalence :
    (⊥ : BooleanEquivalence (StoneSpectrum ConstCondAlgebra)) < ⊤ ∧
      (⊥ : ConditionalSpace.CEquivalence (StoneSpectrum ConstCondAlgebra)) = ⊤ ∧
      (⊤ : ConditionalSpace.CEquivalence (StoneSpectrum ConstCondAlgebra)).toBooleanEquivalence <
        (⊤ : BooleanEquivalence (StoneSpectrum ConstCondAlgebra)) := by
  have hbotTopB : (⊥ : BooleanEquivalence (StoneSpectrum ConstCondAlgebra)) < ⊤ := by
    refine lt_of_le_of_ne bot_le fun h ↦ ?_
    let φ₁ : BoundedLatticeHom ConstCondAlgebra Bool :=
      { toFun := fun x ↦ (of.symm x).1
        map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl, map_top' := rfl, map_bot' := rfl }
    let φ₂ : BoundedLatticeHom ConstCondAlgebra Bool :=
      { toFun := fun x ↦ (of.symm x).2
        map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl, map_top' := rfl, map_bot' := rfl }
    let u : StoneSpectrum ConstCondAlgebra :=
      ⟨((BooleanAlgebra.primePFilterEquivBoolHom ConstCondAlgebra).symm φ₁).1,
        ((BooleanAlgebra.primePFilterEquivBoolHom ConstCondAlgebra).symm φ₁).2⟩
    let v : StoneSpectrum ConstCondAlgebra :=
      ⟨((BooleanAlgebra.primePFilterEquivBoolHom ConstCondAlgebra).symm φ₂).1,
        ((BooleanAlgebra.primePFilterEquivBoolHom ConstCondAlgebra).symm φ₂).2⟩
    have huv : u = v :=
      (BooleanEquivalence.bot_apply_of_totallySeparated u v).mp (by rw [h]; trivial)
    have hmem : of (true, false) ∈ u :=
      (BooleanAlgebra.mem_primePFilterEquivBoolHom_symm_apply φ₁ (of (true, false))).mpr rfl
    rw [huv] at hmem
    exact Bool.false_ne_true
      ((BooleanAlgebra.mem_primePFilterEquivBoolHom_symm_apply φ₂ (of (true, false))).mp hmem)
  have hbotTopC : (⊥ : ConditionalSpace.CEquivalence (StoneSpectrum ConstCondAlgebra)) = ⊤ := by
    rw [← ConditionalSubalgebra.toCEquivalence_top,
      ← ConditionalSpace.CEquivalence.toCEquivalence_bot_stoneSpectrum,
      bot_conditionalSubalgebra_eq_top]
  exact ⟨hbotTopB, hbotTopC, lt_of_le_of_ne le_top fun h ↦
    not_isCEquivalence_top (h ▸ (⊤ : ConditionalSpace.CEquivalence _).isCEquivalence)⟩

end ConstCondAlgebra

end Witnesses

end Papers.arxiv_2404_13480

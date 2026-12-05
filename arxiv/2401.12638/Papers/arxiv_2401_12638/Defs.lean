module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Castelnovo, Marino Miculan, "On The
   Axioms Of $\mathcal{M},\mathcal{N}$-Adhesive Categories", arXiv:2401.12638,
   https://arxiv.org/abs/2401.12638, DOI: https://doi.org/10.46298/lmcs-21(1:22)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Papers.arxiv_2401_12638.Squares

/-!
# Core Definitions for $\mathcal{M}, \mathcal{N}$-Adhesive Categories

This module defines the foundational morphism-property structures, adhesivity classes,
$\mathcal{N}$-(pre)adhesive morphisms, $\mathcal{M}, \mathcal{N}$-unions, and
$\mathcal{M}, \mathcal{N}$-codiagonals studied across Sections 2–5 of `arXiv:2401.12638`, together
with pushout stability of split monomorphisms, pushout stability from Van Kampen pushouts
(`Lemma 2.12`), and pullback exactness of $\mathcal{M}, \mathcal{N}$-pushouts (`Proposition 2.16`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_12638.subobjectPosetM`: the subset $\mathsf{Sub}_{\mathcal{M}}(X)$ of
  subobjects whose underlying arrow lies in `M`.
- `Papers.arxiv_2401_12638.splitMonomorphisms`,
  `Papers.arxiv_2401_12638.isStableUnderCobaseChange_splitMonomorphisms`,
  `Papers.arxiv_2401_12638.isStableUnderCobaseChange_of_vanKampen`: split monomorphism pushout
  stability and Lack–Sobociński pushout stability from Van Kampen pushouts.
- `Papers.arxiv_2401_12638.IsPreadhesiveStructure`,
  `Papers.arxiv_2401_12638.IsMNAdhesive`,
  `Papers.arxiv_2401_12638.IsMNAdhesive.isPullback_of_isPushout`: preadhesive structures and
  $\mathcal{M}, \mathcal{N}$-adhesive categories.
- `Papers.arxiv_2401_12638.IsStableSystemOfMonos`,
  `Papers.arxiv_2401_12638.IsMAdhesive`,
  `Papers.arxiv_2401_12638.QuasiAdhesive`: stable systems of monomorphisms,
  $\mathcal{M}$-adhesive categories, and quasiadhesive (`rm-adhesive`) categories.
- `Papers.arxiv_2401_12638.IsMatchingClass`,
  `Papers.arxiv_2401_12638.npreadhesiveMorphisms`,
  `Papers.arxiv_2401_12638.nadhesiveMorphisms`,
  `Papers.arxiv_2401_12638.preadhesiveMorphisms`,
  `Papers.arxiv_2401_12638.adhesiveMorphisms`: matching classes and $\mathcal{N}$-(pre)adhesive
  morphisms.
- `Papers.arxiv_2401_12638.IsMNUnion`,
  `Papers.arxiv_2401_12638.IsClosedUnderMNUnions`,
  `Papers.arxiv_2401_12638.IsCodiagonal`,
  `Papers.arxiv_2401_12638.codiagonal`,
  `Papers.arxiv_2401_12638.isMNCodiagonal`: $\mathcal{M}, \mathcal{N}$-unions and
  $\mathcal{M}, \mathcal{N}$-codiagonals.

## Source correspondence

- Section 2 notation (`main.tex:265-272`): `subobjectPosetM`
- Section 2.2 Definition (`main.tex:406-417`): `CategoryTheory.MorphismProperty` classes
- Example `\label{ex:split}` (`main.tex:426-434`): `splitMonomorphisms`,
  `isStableUnderCobaseChange_splitMonomorphisms`
- Lemma `\label{lem:stab}` (`main.tex:438-439`): `isStableUnderCobaseChange_of_vanKampen`
- Definition `\label{def:class}` (`main.tex:455-472`): `IsPreadhesiveStructure`, `IsMNAdhesive`
- Proposition `\label{prop:pbpoad}` (`main.tex:484-486`): `IsMNAdhesive.isPullback_of_isPushout`
- Section 2.3 Definitions (`main.tex:560-622`): `IsStableSystemOfMonos`, `IsMAdhesive`,
  `QuasiAdhesive`
- Definition `\label{def:ade}` (`main.tex:664-680`): `IsMatchingClass`, `npreadhesiveMorphisms`,
  `nadhesiveMorphisms`, `preadhesiveMorphisms`, `adhesiveMorphisms`
- Section 4 Definition (`main.tex:864-867`): `IsMNUnion`, `IsClosedUnderMNUnions`
- Section 5 Definition (`main.tex:1097-1105`): `IsCodiagonal`, `codiagonal`, `isMNCodiagonal`

## Formalization Notes

None in this module (see `Constructions.lean` and `AdhesivityToUnions.lean` for documented
statement repairs in downstream sections).
-/

public section

universe v u

namespace Papers.arxiv_2401_12638

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Subobject Subposets Induced by Morphism Classes -/

section SubobjectPoset

variable {C : Type u} [Category.{v} C]

/-- Given a class of morphisms `M` on `C` and an object `X : C`, `subobjectPosetM M X` is the
subset $\mathsf{Sub}_{\mathcal{M}}(X) \subseteq \mathrm{Sub}(X)$ of subobjects whose underlying
monomorphism arrow belongs to `M`. -/
def subobjectPosetM (M : MorphismProperty C) (X : C) : Set (Subobject X) :=
  {S : Subobject X | M S.arrow}

lemma subobjectPosetM_def (M : MorphismProperty C) (X : C) :
    subobjectPosetM M X = {S : Subobject X | M S.arrow} := by rfl

@[simp]
theorem mem_subobjectPosetM_iff {M : MorphismProperty C} {X : C} {S : Subobject X} :
    S ∈ subobjectPosetM M X ↔ M S.arrow := by rfl

theorem mk_mem_subobjectPosetM_iff {M : MorphismProperty C} [M.RespectsIso] {A X : C}
    (m : A ⟶ X) [Mono m] :
    Subobject.mk m ∈ subobjectPosetM M X ↔ M m := by
  rw [mem_subobjectPosetM_iff]
  have h := M.cancel_left_of_respectsIso (Subobject.underlyingIso m).hom m
  rwa [Subobject.underlyingIso_hom_comp_eq_mk] at h

end SubobjectPoset

/-! ### 2. Split Monos, Preadhesive Structures, and $\mathcal{M}, \mathcal{N}$-Adhesivity -/

section PreadhesiveAndAdhesive

variable {C : Type u} [Category.{v} C]

/-- The morphism property of split monomorphisms in `C` (`IsSplitMono f`). -/
def splitMonomorphisms (C : Type u) [Category.{v} C] : MorphismProperty C :=
  fun _ _ f ↦ IsSplitMono f

lemma splitMonomorphisms_def (C : Type u) [Category.{v} C] :
    splitMonomorphisms C = fun _ _ f ↦ IsSplitMono f := by rfl

@[simp]
theorem mem_splitMonomorphisms_iff {X Y : C} {f : X ⟶ Y} :
    splitMonomorphisms C f ↔ IsSplitMono f := by rfl

/-- Split monomorphisms are stable under pushouts in every category. -/
theorem isStableUnderCobaseChange_splitMonomorphisms :
    (splitMonomorphisms C).IsStableUnderCobaseChange where
  of_isPushout {A C₀ B D f g n h} sq hf := by
    rw [mem_splitMonomorphisms_iff] at hf ⊢
    have _ : IsSplitMono f := hf
    exact ⟨⟨{ retraction := sq.desc (𝟙 B) (retraction f ≫ g) (by simp)
              id := sq.inl_desc _ _ _ }⟩⟩

/-- If a class of monomorphisms `M` is stable under pullbacks, contains all split monomorphisms,
and admits Van Kampen pushouts along all morphisms in `M`, then `M` is stable under pushouts. -/
theorem isStableUnderCobaseChange_of_vanKampen (M : MorphismProperty C)
    (hmono : M ≤ MorphismProperty.monomorphisms C)
    [M.IsStableUnderBaseChange]
    (hsplit : splitMonomorphisms C ≤ M)
    (hpo : ∀ ⦃X Y Z : C⦄ (m : X ⟶ Y) (f : X ⟶ Z), M m → HasPushout f m)
    (hvk : ∀ ⦃X Y Z Q : C⦄ {f : X ⟶ Z} {m : X ⟶ Y} {n : Z ⟶ Q} {g : Y ⟶ Q},
      M m → (H : IsPushout f m n g) → H.IsVanKampen) :
    M.IsStableUnderCobaseChange where
  of_isPushout {X Y Z Q m f n g} H₁ hm := by
    have _ : Mono m := hmono m hm
    have _ : HasPushout m m := hpo m m hm
    let P := pushout m m
    let p : Y ⟶ P := pushout.inl m m
    let q : Y ⟶ P := pushout.inr m m
    have H₂ : IsPushout m m p q := IsPushout.of_hasPushout m m
    have hp_split : IsSplitMono p :=
      ⟨⟨{ retraction := H₂.desc (𝟙 Y) (𝟙 Y) rfl, id := H₂.inl_desc _ _ _ }⟩⟩
    have hq_split : IsSplitMono q :=
      ⟨⟨{ retraction := H₂.desc (𝟙 Y) (𝟙 Y) rfl, id := H₂.inr_desc _ _ _ }⟩⟩
    have hqM : M q := hsplit q hq_split
    have _ : HasPushout g q := hpo q g hqM
    let A := pushout g q
    let s : Q ⟶ A := pushout.inl g q
    let h : P ⟶ A := pushout.inr g q
    have H_bot : IsPushout g q s h := IsPushout.of_hasPushout g q
    let r : Q ⟶ A := H₁.desc (n ≫ s) (p ≫ h) (by
      rw [← Category.assoc, H₁.w, Category.assoc, H_bot.w, ← Category.assoc, ← H₂.w,
        Category.assoc])
    have hr_n : n ≫ r = n ≫ s := H₁.inl_desc _ _ _
    have hr_g : g ≫ r = p ≫ h := H₁.inr_desc _ _ _
    have hback_pb : IsPullback f m n g := (hvk hm H₁).isPullback_of_mono_right
    have hleft_pb : IsPullback m m p q := (hvk hm H₂).isPullback_of_mono_right
    have hbot_vk : H_bot.IsVanKampen := hvk hqM H_bot
    obtain ⟨hright_pb, _⟩ :=
      (hbot_vk f m n g m n p r hback_pb hleft_pb ⟨hr_n⟩ ⟨hr_g⟩ H₁.toCommSq).mp H₁
    have hrect_po : IsPushout (m ≫ p) f h (n ≫ r) := by
      rw [H₂.w, hr_n]
      exact H₁.flip.paste_horiz H_bot.flip
    have hfront_po : IsPushout g p r h :=
      ((isPushout_paste_horiz_iff H₁.flip ⟨hr_g.symm⟩).mp hrect_po).flip
    have hr_split : splitMonomorphisms C r :=
      isStableUnderCobaseChange_splitMonomorphisms.of_isPushout hfront_po hp_split
    exact MorphismProperty.of_isPullback hright_pb (hsplit r hr_split)

/-- A *preadhesive structure* `(M, N)` on a category `C` consists of a class `M` of monomorphisms
and a class `N` of morphisms such that both contain all isomorphisms, are closed under composition
and decomposition, `N` is closed under `M`-decomposition, and both are stable under pullbacks and
pushouts. -/
structure IsPreadhesiveStructure (M N : MorphismProperty C) : Prop where
  /-- Every morphism in `M` is a monomorphism. -/
  mono_le : M ≤ MorphismProperty.monomorphisms C
  /-- `M` contains all isomorphisms. -/
  iso_le_left : MorphismProperty.isomorphisms C ≤ M
  /-- `N` contains all isomorphisms. -/
  iso_le_right : MorphismProperty.isomorphisms C ≤ N
  /-- `M` is closed under composition. -/
  comp_left : M.IsStableUnderComposition
  /-- `N` is closed under composition. -/
  comp_right : N.IsStableUnderComposition
  /-- `M` is closed under `M`-decomposition (`f ≫ g ∈ M → g ∈ M → f ∈ M`). -/
  decomp_left : M.HasOfPostcompProperty M
  /-- `N` is closed under `N`-decomposition (`f ≫ g ∈ N → g ∈ N → f ∈ N`). -/
  decomp_right : N.HasOfPostcompProperty N
  /-- `N` is closed under `M`-decomposition (`f ≫ g ∈ N → g ∈ M → f ∈ N`). -/
  m_decomp_right : N.HasOfPostcompProperty M
  /-- `M` is stable under pullbacks. -/
  pullback_left : M.IsStableUnderBaseChange
  /-- `M` is stable under pushouts. -/
  pushout_left : M.IsStableUnderCobaseChange
  /-- `N` is stable under pullbacks. -/
  pullback_right : N.IsStableUnderBaseChange
  /-- `N` is stable under pushouts. -/
  pushout_right : N.IsStableUnderCobaseChange

/-- A category `C` is *`M, N`-adhesive* if `(M, N)` is a preadhesive structure on `C`, pullbacks
along morphisms in `M` (`M`-pullbacks) exist, pushouts of morphisms in `M` along morphisms in `N`
(`M, N`-pushouts) exist, and all `M, N`-pushouts are Van Kampen squares. -/
structure IsMNAdhesive (M N : MorphismProperty C) : Prop where
  /-- `(M, N)` is a preadhesive structure on `C`. -/
  preadhesive : IsPreadhesiveStructure M N
  /-- `M`-pullbacks exist. -/
  hasPullback_of_mem : ∀ ⦃X Y Z : C⦄ (m : X ⟶ Y) (g : Z ⟶ Y), M m → HasPullback m g
  /-- `M, N`-pushouts exist. -/
  hasPushout_of_mem : ∀ ⦃X Y Z : C⦄ (m : X ⟶ Y) (n : X ⟶ Z), M m → N n → HasPushout n m
  /-- Every `M, N`-pushout square is a Van Kampen square. -/
  vanKampen_of_mem : ∀ ⦃X Y Z Q : C⦄ {n : X ⟶ Z} {m : X ⟶ Y} {q : Z ⟶ Q} {p : Y ⟶ Q},
    M m → N n → (H : IsPushout n m q p) → H.IsVanKampen

/-- In an `M, N`-adhesive category, every `M, N`-pushout square is also a pullback square. -/
theorem IsMNAdhesive.isPullback_of_isPushout {M N : MorphismProperty C} (hMN : IsMNAdhesive M N)
    {X Y Z Q : C} {n : X ⟶ Z} {m : X ⟶ Y} {q : Z ⟶ Q} {p : Y ⟶ Q}
    (hm : M m) (hn : N n) (H : IsPushout n m q p) :
    IsPullback n m q p := by
  have _ : Mono m := hMN.preadhesive.mono_le m hm
  exact (hMN.vanKampen_of_mem hm hn H).isPullback_of_mono_right

/-- A *stable system of monos* `M` on `C` is a class of monomorphisms closed under composition,
containing all isomorphisms, and stable under pullbacks. -/
structure IsStableSystemOfMonos (M : MorphismProperty C) : Prop where
  /-- Every morphism in `M` is a monomorphism. -/
  mono_le : M ≤ MorphismProperty.monomorphisms C
  /-- `M` contains all isomorphisms. -/
  iso_le : MorphismProperty.isomorphisms C ≤ M
  /-- `M` is closed under composition. -/
  comp : M.IsStableUnderComposition
  /-- `M` is stable under pullbacks. -/
  pullback : M.IsStableUnderBaseChange

/-- Given a stable system of monos `M` on `C`, `C` is *`M`-adhesive* if `M`-pullbacks exist,
pushouts along morphisms in `M` exist, and all pushouts along morphisms in `M` are Van Kampen
squares. -/
structure IsMAdhesive (M : MorphismProperty C) : Prop where
  /-- `M` is a stable system of monomorphisms. -/
  stableSystem : IsStableSystemOfMonos M
  /-- `M`-pullbacks exist. -/
  hasPullback_of_mem : ∀ ⦃X Y Z : C⦄ (m : X ⟶ Y) (g : Z ⟶ Y), M m → HasPullback m g
  /-- Pushouts along morphisms in `M` exist. -/
  hasPushout_of_mem : ∀ ⦃X Y Z : C⦄ (m : X ⟶ Y) (f : X ⟶ Z), M m → HasPushout f m
  /-- Every pushout square along a morphism in `M` is Van Kampen. -/
  vanKampen_of_mem : ∀ ⦃X Y Z Q : C⦄ {f : X ⟶ Z} {m : X ⟶ Y} {n : Z ⟶ Q} {g : Y ⟶ Q},
    M m → (H : IsPushout f m n g) → H.IsVanKampen

/-- A category `C` is *quasiadhesive* (`rm-adhesive`) if pullbacks and pushouts along regular
monomorphisms exist and pushouts along regular monomorphisms are Van Kampen squares. -/
structure QuasiAdhesive (C : Type u) [Category.{v} C] : Prop where
  /-- Pullbacks along regular monomorphisms exist. -/
  hasPullback_of_regularMono :
    ∀ ⦃X Y Z : C⦄ (m : X ⟶ Y) (g : Z ⟶ Y), MorphismProperty.regularMono C m → HasPullback m g
  /-- Pushouts along regular monomorphisms exist. -/
  hasPushout_of_regularMono :
    ∀ ⦃X Y Z : C⦄ (m : X ⟶ Y) (f : X ⟶ Z), MorphismProperty.regularMono C m → HasPushout f m
  /-- Pushouts along regular monomorphisms are Van Kampen squares. -/
  vanKampen_of_regularMono :
    ∀ ⦃X Y Z Q : C⦄ {f : X ⟶ Z} {m : X ⟶ Y} {n : Z ⟶ Q} {g : Y ⟶ Q},
      MorphismProperty.regularMono C m → (H : IsPushout f m n g) → H.IsVanKampen

end PreadhesiveAndAdhesive

/-! ### 3. Matching Classes, $\mathcal{N}$-(Pre)Adhesive Morphisms, Unions, and Codiagonals -/

section MatchingAndUnions

variable {C : Type u} [Category.{v} C]

/-- A class `N` of morphisms on `C` is a *matching class* if it contains all isomorphisms, is
closed under composition and decomposition, and is stable under pullbacks and pushouts. -/
structure IsMatchingClass (N : MorphismProperty C) : Prop where
  /-- `N` contains all isomorphisms. -/
  iso_le : MorphismProperty.isomorphisms C ≤ N
  /-- `N` is closed under composition. -/
  comp : N.IsStableUnderComposition
  /-- `N` is closed under decomposition (`f ≫ g ∈ N → g ∈ N → f ∈ N`). -/
  decomp : N.HasOfPostcompProperty N
  /-- `N` is stable under pullbacks. -/
  pullback : N.IsStableUnderBaseChange
  /-- `N` is stable under pushouts. -/
  pushout : N.IsStableUnderCobaseChange

/-- A morphism `m : X ⟶ Y` is *`N`-preadhesive* (`m ∈ N_pa`) if for every `n : X ⟶ Z` in `N`,
a stable pushout square `(n, m, p, q)` exists and is also a pullback square. -/
def npreadhesiveMorphisms (N : MorphismProperty C) : MorphismProperty C :=
  fun X Y m ↦ ∀ ⦃Z : C⦄ (n : X ⟶ Z), N n →
    ∃ (W : C) (p : Z ⟶ W) (q : Y ⟶ W) (H : IsPushout n m p q),
      IsStablePushout H ∧ IsPullback n m p q

lemma npreadhesiveMorphisms_def (N : MorphismProperty C) :
    npreadhesiveMorphisms N = fun X Y m ↦ ∀ ⦃Z : C⦄ (n : X ⟶ Z), N n →
      ∃ (W : C) (p : Z ⟶ W) (q : Y ⟶ W) (H : IsPushout n m p q),
        IsStablePushout H ∧ IsPullback n m p q := by rfl

@[simp]
theorem mem_npreadhesiveMorphisms_iff {N : MorphismProperty C} {X Y : C} {m : X ⟶ Y} :
    npreadhesiveMorphisms N m ↔ ∀ ⦃Z : C⦄ (n : X ⟶ Z), N n →
      ∃ (W : C) (p : Z ⟶ W) (q : Y ⟶ W) (H : IsPushout n m p q),
        IsStablePushout H ∧ IsPullback n m p q := by rfl

/-- A morphism `m : X ⟶ Y` is *`N`-adhesive* (`m ∈ N_a`) if every pullback of `m` is
`N`-preadhesive. -/
def nadhesiveMorphisms (N : MorphismProperty C) : MorphismProperty C :=
  fun X Y m ↦ ∀ ⦃X' Y' : C⦄ (g : X' ⟶ X) (m' : X' ⟶ Y') (f : Y' ⟶ Y),
    IsPullback g m' m f → npreadhesiveMorphisms N m'

lemma nadhesiveMorphisms_def (N : MorphismProperty C) :
    nadhesiveMorphisms N = fun X Y m ↦ ∀ ⦃X' Y' : C⦄ (g : X' ⟶ X) (m' : X' ⟶ Y') (f : Y' ⟶ Y),
      IsPullback g m' m f → npreadhesiveMorphisms N m' := by rfl

@[simp]
theorem mem_nadhesiveMorphisms_iff {N : MorphismProperty C} {X Y : C} {m : X ⟶ Y} :
    nadhesiveMorphisms N m ↔ ∀ ⦃X' Y' : C⦄ (g : X' ⟶ X) (m' : X' ⟶ Y') (f : Y' ⟶ Y),
      IsPullback g m' m f → npreadhesiveMorphisms N m' := by rfl

/-- Preadhesive morphisms `Mor(C)_pa := (⊤)_pa`. -/
def preadhesiveMorphisms (C : Type u) [Category.{v} C] : MorphismProperty C :=
  npreadhesiveMorphisms ⊤

lemma preadhesiveMorphisms_def (C : Type u) [Category.{v} C] :
    preadhesiveMorphisms C = npreadhesiveMorphisms ⊤ := by rfl

@[simp]
theorem mem_preadhesiveMorphisms_iff {X Y : C} {m : X ⟶ Y} :
    preadhesiveMorphisms C m ↔ npreadhesiveMorphisms ⊤ m := by rfl

/-- Adhesive morphisms `Mor(C)_a := (⊤)_a`. -/
def adhesiveMorphisms (C : Type u) [Category.{v} C] : MorphismProperty C :=
  nadhesiveMorphisms ⊤

lemma adhesiveMorphisms_def (C : Type u) [Category.{v} C] :
    adhesiveMorphisms C = nadhesiveMorphisms ⊤ := by rfl

@[simp]
theorem mem_adhesiveMorphisms_iff {X Y : C} {m : X ⟶ Y} :
    adhesiveMorphisms C m ↔ nadhesiveMorphisms ⊤ m := by rfl

/-- Given a preadhesive structure `(M, N)`, a monomorphism `u : U ⟶ X` is an *`M, N`-union* if
there exist monomorphisms `m : M₀ ⟶ X` in `M` and `n : N₀ ⟶ X` in `M ⊓ N` such that `[u]` is the
least upper bound `[m] ∨ [n]` in `(Subobject X, ≤)`. -/
def IsMNUnion (M N : MorphismProperty C) {U X : C} (u : U ⟶ X) : Prop :=
  ∃ (_ : Mono u) (M₀ N₀ : C) (m : M₀ ⟶ X) (n : N₀ ⟶ X) (_ : Mono m) (_ : Mono n),
    M m ∧ M n ∧ N n ∧ IsLUB {Subobject.mk m, Subobject.mk n} (Subobject.mk u)

lemma isMNUnion_def (M N : MorphismProperty C) {U X : C} (u : U ⟶ X) :
    IsMNUnion M N u =
      ∃ (_ : Mono u) (M₀ N₀ : C) (m : M₀ ⟶ X) (n : N₀ ⟶ X) (_ : Mono m) (_ : Mono n),
        M m ∧ M n ∧ N n ∧ IsLUB {Subobject.mk m, Subobject.mk n} (Subobject.mk u) := by rfl

@[simp]
theorem isMNUnion_iff {M N : MorphismProperty C} {U X : C} {u : U ⟶ X} :
    IsMNUnion M N u ↔
      ∃ (_ : Mono u) (M₀ N₀ : C) (m : M₀ ⟶ X) (n : N₀ ⟶ X) (_ : Mono m) (_ : Mono n),
        M m ∧ M n ∧ N n ∧ IsLUB {Subobject.mk m, Subobject.mk n} (Subobject.mk u) := by rfl

/-- A class `M` is *closed under `M, N`-unions* if every `M, N`-union belongs to `M`. -/
def IsClosedUnderMNUnions (M N : MorphismProperty C) : Prop :=
  ∀ ⦃U X : C⦄ (u : U ⟶ X), IsMNUnion M N u → M u

lemma isClosedUnderMNUnions_def (M N : MorphismProperty C) :
    IsClosedUnderMNUnions M N = ∀ ⦃U X : C⦄ (u : U ⟶ X), IsMNUnion M N u → M u := by rfl

@[simp]
theorem isClosedUnderMNUnions_iff {M N : MorphismProperty C} :
    IsClosedUnderMNUnions M N ↔ ∀ ⦃U X : C⦄ (u : U ⟶ X), IsMNUnion M N u → M u := by rfl

/-- `IsCodiagonal f y₁ y₂ υ` states that `(f, f, y₁, y₂)` is a pushout square of `f : X ⟶ Y`
along itself and `υ : Q ⟶ Y` is its codiagonal (`y₁ ≫ υ = 𝟙 Y` and `y₂ ≫ υ = 𝟙 Y`). -/
structure IsCodiagonal {X Y Q : C} (f : X ⟶ Y) (y₁ y₂ : Y ⟶ Q) (υ : Q ⟶ Y) : Prop where
  /-- `(f, f, y₁, y₂)` is a pushout square of `f` along itself. -/
  isPushout : IsPushout f f y₁ y₂
  /-- First leg identity `y₁ ≫ υ = 𝟙 Y`. -/
  inl_comp : y₁ ≫ υ = 𝟙 Y
  /-- Second leg identity `y₂ ≫ υ = 𝟙 Y`. -/
  inr_comp : y₂ ≫ υ = 𝟙 Y

@[simp]
theorem isCodiagonal_iff {X Y Q : C} {f : X ⟶ Y} {y₁ y₂ : Y ⟶ Q} {υ : Q ⟶ Y} :
    IsCodiagonal f y₁ y₂ υ ↔ IsPushout f f y₁ y₂ ∧ y₁ ≫ υ = 𝟙 Y ∧ y₂ ≫ υ = 𝟙 Y :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- The canonical codiagonal morphism `υ_f : Q ⟶ Y` induced by a pushout square `(f, f, y₁, y₂)`
of `f : X ⟶ Y` along itself. -/
noncomputable def codiagonal {X Y Q : C} {f : X ⟶ Y} {y₁ y₂ : Y ⟶ Q}
    (H : IsPushout f f y₁ y₂) : Q ⟶ Y :=
  H.desc (𝟙 Y) (𝟙 Y) rfl

@[simp]
theorem inl_codiagonal {X Y Q : C} {f : X ⟶ Y} {y₁ y₂ : Y ⟶ Q} (H : IsPushout f f y₁ y₂) :
    y₁ ≫ codiagonal H = 𝟙 Y :=
  H.inl_desc (𝟙 Y) (𝟙 Y) rfl

@[simp]
theorem inr_codiagonal {X Y Q : C} {f : X ⟶ Y} {y₁ y₂ : Y ⟶ Q} (H : IsPushout f f y₁ y₂) :
    y₂ ≫ codiagonal H = 𝟙 Y :=
  H.inr_desc (𝟙 Y) (𝟙 Y) rfl

theorem isCodiagonal_codiagonal {X Y Q : C} {f : X ⟶ Y} {y₁ y₂ : Y ⟶ Q}
    (H : IsPushout f f y₁ y₂) : IsCodiagonal f y₁ y₂ (codiagonal H) :=
  ⟨H, inl_codiagonal H, inr_codiagonal H⟩

theorem eq_codiagonal_of_isCodiagonal {X Y Q : C} {f : X ⟶ Y} {y₁ y₂ : Y ⟶ Q} {υ : Q ⟶ Y}
    (hυ : IsCodiagonal f y₁ y₂ υ) : υ = codiagonal hυ.isPushout :=
  hυ.isPushout.hom_ext (hυ.inl_comp.trans (inl_codiagonal hυ.isPushout).symm)
    (hυ.inr_comp.trans (inr_codiagonal hυ.isPushout).symm)

/-- The morphism property of *`M, N`-codiagonals*: codiagonals `υ : Q ⟶ Y` of morphisms
`n : N₀ ⟶ Y` belonging to `M ⊓ N`. -/
def isMNCodiagonal (M N : MorphismProperty C) : MorphismProperty C :=
  fun Q Y υ ↦ ∃ (N₀ : C) (n : N₀ ⟶ Y) (y₁ y₂ : Y ⟶ Q), M n ∧ N n ∧ IsCodiagonal n y₁ y₂ υ

lemma isMNCodiagonal_def (M N : MorphismProperty C) :
    isMNCodiagonal M N =
      fun Q Y υ ↦ ∃ (N₀ : C) (n : N₀ ⟶ Y) (y₁ y₂ : Y ⟶ Q), M n ∧ N n ∧ IsCodiagonal n y₁ y₂ υ := by
  rfl

@[simp]
theorem mem_isMNCodiagonal_iff {M N : MorphismProperty C} {Q Y : C} {υ : Q ⟶ Y} :
    isMNCodiagonal M N υ ↔
      ∃ (N₀ : C) (n : N₀ ⟶ Y) (y₁ y₂ : Y ⟶ Q), M n ∧ N n ∧ IsCodiagonal n y₁ y₂ υ := by rfl

end MatchingAndUnions

end Papers.arxiv_2401_12638

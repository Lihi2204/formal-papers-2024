module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Harding, Joseph McDonald, Miguel
   Peinado, "Monadic ortholattices: completions and duality", arXiv:2406.06917,
   https://arxiv.org/abs/2406.06917v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2406_06917.Preliminaries

/-!
# MacNeille Completions and Canonical Extensions of Ortholattices

This module formalizes the MacNeille-completion and ortholattice canonical-extension parts of
Section 3 ("MacNeille and canonical completions") of John Harding, Joseph McDonald, and Miguel
Peinado, *Monadic ortholattices: completions and duality* (`arXiv:2406.06917v1`), in Lean with
standard axioms: coordinatewise monotone operations on bounded lattices, MacNeille completions and
their uniqueness up to unique order isomorphism, the MacNeille extensions of orthocomplementation
and quantification, realization of the MacNeille completion of a monadic ortholattice via
MacLaren's monadic orthoframe and closure of the variety of monadic ortholattices under MacNeille
completions, canonical completions (dense and compact bounded lattice embeddings) and their
uniqueness up to unique order isomorphism, closed elements $\mathcal{K}$ and the $\sigma$-extensions
$'^\sigma$ and $\exists^\sigma$, and realization of the canonical extension of an ortholattice via
Goldblatt's orthoframe $\mathcal{F}(L)$ together with a counterexample showing non-surjectivity on
the complete Boolean algebra $\mathcal{P}(\mathbb{N})$. (Monadic canonical completions via
Goldblatt's monadic orthoframes $(\mathcal{F}(L), \perp, R)$ and $(\mathcal{F}(L), \perp, S)$ are
formalized in `Papers.arxiv_2406_06917.MonadicCompletions`.)

## Main declarations

- `Papers.arxiv_2406_06917.IsOrderPresOrRev`, `Papers.arxiv_2406_06917.IsCoordMonotone`:
  coordinatewise order-preserving-or-reversing $n$-ary operations on bounded lattices, verified for
  Heyting implication, orthocomplementation, and monadic quantification.
- `Papers.arxiv_2406_06917.IsMacNeilleCompletion`, `Papers.arxiv_2406_06917.macNeilleCompl`,
  `Papers.arxiv_2406_06917.macNeilleQuant`,
  `Papers.arxiv_2406_06917.isMacNeilleCompletion_macLarenEmb`,
  `Papers.arxiv_2406_06917.compl_eq_macNeilleCompl_macLarenEmb`,
  `Papers.arxiv_2406_06917.quant_eq_macNeilleQuant_macLarenMonadicEmb`,
  `Papers.arxiv_2406_06917.IsMacNeilleCompletion.monadicOrtholattice`,
  `Papers.arxiv_2406_06917.IsMacNeilleCompletion.monadicOrtholatticeIso`: MacNeille completions,
  uniqueness up to unique `OrderIso`, MacLaren realization, and variety closure.
- `Papers.arxiv_2406_06917.IsJoinOfMeets`, `Papers.arxiv_2406_06917.IsMeetOfJoins`,
  `Papers.arxiv_2406_06917.IsDenseCompletion`, `Papers.arxiv_2406_06917.IsCompactCompletion`,
  `Papers.arxiv_2406_06917.IsCanonicalCompletion`, `Papers.arxiv_2406_06917.closedElements`,
  `Papers.arxiv_2406_06917.sigmaCompl`, `Papers.arxiv_2406_06917.sigmaQuant`: canonical
  completions, uniqueness up to unique `OrderIso`, closed elements, and $\sigma$-extensions.
- `Papers.arxiv_2406_06917.filterCone`,
  `Papers.arxiv_2406_06917.closedElements_goldblattEmb`,
  `Papers.arxiv_2406_06917.isCanonicalCompletion_goldblattEmb`,
  `Papers.arxiv_2406_06917.compl_eq_sigmaCompl_goldblattEmb`,
  `Papers.arxiv_2406_06917.not_surjective_goldblattEmb_set_nat`: Goldblatt realization of the
  canonical extension of an ortholattice and non-surjectivity on `Set ℕ`.

## Source correspondence

Section 3 ("MacNeille and canonical completions", lines 174–236 of `AUsample.tex` in
`arXiv:2406.06917v1`):
- Monotone operations & MacNeille completions (lines 176–182): `IsOrderPresOrRev`,
  `IsCoordMonotone`, `isCoordMonotone_himp`, `isCoordMonotone_compl`, `isCoordMonotone_quant`,
  `IsMacNeilleCompletion`, `macNeilleCompl`, `macNeilleQuant`.
- Proposition 3.1 (lines 184–191): `isMacNeilleCompletion_macLarenEmb`,
  `compl_eq_macNeilleCompl_macLarenEmb`, `quant_eq_biSup_mem_macLarenMonadicEmb`,
  `quant_eq_macNeilleQuant_macLarenMonadicEmb`, `IsMacNeilleCompletion.monadicOrtholattice`,
  `IsMacNeilleCompletion.monadicOrtholatticeIso`.
- Definition 3.2 & $\sigma$-extensions (lines 193–203): `IsJoinOfMeets`, `IsMeetOfJoins`,
  `IsDenseCompletion`, `IsCompactCompletion`, `IsCanonicalCompletion`,
  `IsCanonicalCompletion.orderIso`, `closedElements`, `sigmaCompl`, `sigmaQuant`.
- Proposition 3.3 (lines 205–230): `filterCone`, `closedElements_goldblattEmb`,
  `isCanonicalCompletion_goldblattEmb`, `compl_eq_sigmaCompl_goldblattEmb`.
- Remark 3.4 (lines 232–235): `cofiniteProperFilter`, `not_surjective_goldblattEmb_set_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06917

/-! ### Coordinatewise monotone operations on bounded lattices -/

/-- A map between preorders is order-preserving-or-reversing (`Monotone` or `Antitone`). -/
def IsOrderPresOrRev {α β : Type*} [Preorder α] [Preorder β] (g : α → β) : Prop :=
  Monotone g ∨ Antitone g

/-- Definitional formula for `IsOrderPresOrRev`. -/
theorem isOrderPresOrRev_def {α β : Type*} [Preorder α] [Preorder β] (g : α → β) :
    IsOrderPresOrRev g = (Monotone g ∨ Antitone g) := rfl

/-- Characterization of `IsOrderPresOrRev g` as `Monotone g ∨ Antitone g`. -/
@[simp, grind =] theorem isOrderPresOrRev_iff {α β : Type*} [Preorder α] [Preorder β]
    {g : α → β} : IsOrderPresOrRev g ↔ Monotone g ∨ Antitone g := Iff.rfl

/-- An $n$-ary operation $f : L^n \to L$ on a lattice `L` is coordinatewise monotone if in
each coordinate it either uniformly preserves order or uniformly reverses order. -/
def IsCoordMonotone {L : Type*} [Lattice L] {n : ℕ}
    (f : (Fin n → L) → L) : Prop :=
  ∀ i : Fin n,
    (∀ v : Fin n → L, Monotone (fun a : L ↦ f (Function.update v i a))) ∨
      (∀ v : Fin n → L, Antitone (fun a : L ↦ f (Function.update v i a)))

/-- Definitional formula for `IsCoordMonotone`. -/
theorem isCoordMonotone_def {L : Type*} [Lattice L] {n : ℕ}
    (f : (Fin n → L) → L) :
    IsCoordMonotone f =
      ∀ i : Fin n,
        (∀ v : Fin n → L, Monotone (fun a : L ↦ f (Function.update v i a))) ∨
          (∀ v : Fin n → L, Antitone (fun a : L ↦ f (Function.update v i a))) := rfl

/-- Characterization of `IsCoordMonotone`. -/
@[grind =] theorem isCoordMonotone_iff {L : Type*} [Lattice L] {n : ℕ}
    {f : (Fin n → L) → L} :
    IsCoordMonotone f ↔
      ∀ i : Fin n,
        (∀ v : Fin n → L, Monotone (fun a : L ↦ f (Function.update v i a))) ∨
          (∀ v : Fin n → L, Antitone (fun a : L ↦ f (Function.update v i a))) := Iff.rfl

/-- Any unary `Monotone` operation `g : L → L` is coordinatewise monotone as a `1`-ary map. -/
theorem isCoordMonotone_of_monotone {L : Type*} [Lattice L] {g : L → L}
    (hg : Monotone g) : IsCoordMonotone (fun v : Fin 1 → L ↦ g (v 0)) := fun i ↦ by
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  exact Or.inl fun v _ _ hab ↦ by simpa only [Function.update_self] using hg hab

/-- Any unary `Antitone` operation `g : L → L` is coordinatewise monotone as a `1`-ary map. -/
theorem isCoordMonotone_of_antitone {L : Type*} [Lattice L] {g : L → L}
    (hg : Antitone g) : IsCoordMonotone (fun v : Fin 1 → L ↦ g (v 0)) := fun i ↦ by
  have hi : i = 0 := Subsingleton.elim i 0; subst hi
  exact Or.inr fun v _ _ hab ↦ by simpa only [Function.update_self] using hg hab

/-- Heyting implication `(v 0) ⇨ (v 1)` on any Heyting algebra is coordinatewise monotone. -/
theorem isCoordMonotone_himp {H : Type*} [HeytingAlgebra H] :
    IsCoordMonotone (fun v : Fin 2 → H ↦ v 0 ⇨ v 1) := fun i ↦ by
  fin_cases i
  · refine Or.inr fun v a b hab ↦ ?_
    change Function.update v 0 b 0 ⇨ Function.update v 0 b 1 ≤
      Function.update v 0 a 0 ⇨ Function.update v 0 a 1
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    rw [Function.update_self, Function.update_self,
      Function.update_of_ne h01, Function.update_of_ne h01]
    exact himp_le_himp_right hab
  · refine Or.inl fun v a b hab ↦ ?_
    change Function.update v 1 a 0 ⇨ Function.update v 1 a 1 ≤
      Function.update v 1 b 0 ⇨ Function.update v 1 b 1
    have h10 : (0 : Fin 2) ≠ 1 := by decide
    rw [Function.update_self, Function.update_self,
      Function.update_of_ne h10, Function.update_of_ne h10]
    exact himp_le_himp_left hab

/-- Orthocomplementation on an ortholattice is order-preserving-or-reversing. -/
theorem isOrderPresOrRev_compl {L : Type*} [Ortholattice L] :
    IsOrderPresOrRev (Compl.compl : L → L) := Or.inr fun _ _ h ↦ Ortholattice.compl_anti h

/-- Orthocomplementation on an ortholattice is coordinatewise monotone. -/
theorem isCoordMonotone_compl {L : Type*} [Ortholattice L] :
    IsCoordMonotone (fun v : Fin 1 → L ↦ (v 0)ᶜ) :=
  isCoordMonotone_of_antitone fun _ _ h ↦ Ortholattice.compl_anti h

/-- Quantification on a monadic ortholattice is order-preserving-or-reversing. -/
theorem isOrderPresOrRev_quant {L : Type*} [MonadicOrtholattice L] :
    IsOrderPresOrRev (quant : L → L) := Or.inl quant_mono

/-- Quantification on a monadic ortholattice is coordinatewise monotone. -/
theorem isCoordMonotone_quant {L : Type*} [MonadicOrtholattice L] :
    IsCoordMonotone (fun v : Fin 1 → L ↦ quant (v 0)) :=
  isCoordMonotone_of_monotone quant_mono

/-! ### MacNeille completions and uniqueness up to unique order isomorphism -/

/-- A map `e : L → C` into a complete lattice `C` is join-dense if every element of `C` is the
supremum of a subset of `Set.range e`. -/
def IsJoinDense {L C : Type*} [CompleteLattice C] (e : L → C) : Prop :=
  ∀ x : C, ∃ S : Set C, S ⊆ Set.range e ∧ x = sSup S

/-- A map `e : L → C` into a complete lattice `C` is meet-dense if every element of `C` is the
infimum of a subset of `Set.range e`. -/
def IsMeetDense {L C : Type*} [CompleteLattice C] (e : L → C) : Prop :=
  ∀ x : C, ∃ T : Set C, T ⊆ Set.range e ∧ x = sInf T

/-- Definitional formula for `IsJoinDense`. -/
theorem isJoinDense_def {L C : Type*} [CompleteLattice C] (e : L → C) :
    IsJoinDense e = ∀ x : C, ∃ S : Set C, S ⊆ Set.range e ∧ x = sSup S := rfl

/-- Definitional formula for `IsMeetDense`. -/
theorem isMeetDense_def {L C : Type*} [CompleteLattice C] (e : L → C) :
    IsMeetDense e = ∀ x : C, ∃ T : Set C, T ⊆ Set.range e ∧ x = sInf T := rfl

/-- Join-density implies `x = sSup {y ∈ Set.range e | y ≤ x}`. -/
theorem IsJoinDense.eq_sSup_range_le {L C : Type*} [CompleteLattice C] {e : L → C}
    (h : IsJoinDense e) (x : C) : x = sSup {y : C | y ∈ Set.range e ∧ y ≤ x} := by
  obtain ⟨S, hS, rfl⟩ := h x
  exact le_antisymm (sSup_le fun y hy ↦ le_sSup ⟨hS hy, le_sSup hy⟩) (sSup_le fun _ hy ↦ hy.2)

/-- Join-density implies `x = ⨆ (a : L) (_ : e a ≤ x), e a`. -/
theorem IsJoinDense.eq_biSup_le {L C : Type*} [CompleteLattice C] {e : L → C}
    (h : IsJoinDense e) (x : C) : x = ⨆ (a : L) (_ : e a ≤ x), e a := by
  refine le_antisymm ?_ (iSup₂_le fun _ ha ↦ ha)
  conv_lhs => rw [h.eq_sSup_range_le x]
  refine sSup_le ?_; rintro _ ⟨⟨a, rfl⟩, ha⟩
  exact le_iSup₂ (f := fun (a : L) (_ : e a ≤ x) ↦ e a) a ha

/-- Meet-density implies `x = sInf {y ∈ Set.range e | x ≤ y}`. -/
theorem IsMeetDense.eq_sInf_range_ge {L C : Type*} [CompleteLattice C] {e : L → C}
    (h : IsMeetDense e) (x : C) : x = sInf {y : C | y ∈ Set.range e ∧ x ≤ y} := by
  obtain ⟨T, hT, rfl⟩ := h x
  exact le_antisymm (le_sInf fun _ hy ↦ hy.2) (le_sInf fun y hy ↦ sInf_le ⟨hT hy, sInf_le hy⟩)

/-- Meet-density implies `x = ⨅ (a : L) (_ : x ≤ e a), e a`. -/
theorem IsMeetDense.eq_biInf_ge {L C : Type*} [CompleteLattice C] {e : L → C}
    (h : IsMeetDense e) (x : C) : x = ⨅ (a : L) (_ : x ≤ e a), e a := by
  refine le_antisymm (le_iInf₂ fun _ ha ↦ ha) ?_
  conv_rhs => rw [h.eq_sInf_range_ge x]
  refine le_sInf ?_; rintro _ ⟨⟨a, rfl⟩, ha⟩
  exact iInf₂_le (f := fun (a : L) (_ : x ≤ e a) ↦ e a) a ha

/-- A lattice homomorphism `e : LatticeHom L C` from a lattice `L` into a complete lattice
`C` is a MacNeille completion of `L` if `e` is injective, join-dense, and meet-dense. -/
def IsMacNeilleCompletion {L C : Type*} [Lattice L] [CompleteLattice C]
    (e : LatticeHom L C) : Prop :=
  Function.Injective (e : L → C) ∧ IsJoinDense (e : L → C) ∧ IsMeetDense (e : L → C)

/-- Definitional formula for `IsMacNeilleCompletion`. -/
theorem isMacNeilleCompletion_def {L C : Type*} [Lattice L] [CompleteLattice C]
    (e : LatticeHom L C) :
    IsMacNeilleCompletion e =
      (Function.Injective (e : L → C) ∧ IsJoinDense (e : L → C) ∧ IsMeetDense (e : L → C)) := rfl

/-- Characterization of `IsMacNeilleCompletion`. -/
@[grind =] theorem isMacNeilleCompletion_iff {L C : Type*} [Lattice L]
    [CompleteLattice C] {e : LatticeHom L C} :
    IsMacNeilleCompletion e ↔
      Function.Injective (e : L → C) ∧ IsJoinDense (e : L → C) ∧ IsMeetDense (e : L → C) := Iff.rfl

namespace IsMacNeilleCompletion

section Lattice

variable {L C C₁ C₂ : Type*} [Lattice L] [CompleteLattice C]
  [CompleteLattice C₁] [CompleteLattice C₂] {e : LatticeHom L C}
  {e₁ : LatticeHom L C₁} {e₂ : LatticeHom L C₂}

/-- Injectivity of a MacNeille completion embedding. -/
theorem injective (he : IsMacNeilleCompletion e) : Function.Injective e := he.1
/-- Join-density of a MacNeille completion embedding. -/
theorem isJoinDense (he : IsMacNeilleCompletion e) : IsJoinDense e := he.2.1
/-- Meet-density of a MacNeille completion embedding. -/
theorem isMeetDense (he : IsMacNeilleCompletion e) : IsMeetDense e := he.2.2

/-- A MacNeille completion embedding reflects and preserves order: `e a ≤ e b ↔ a ≤ b`. -/
theorem le_iff (he : IsMacNeilleCompletion e) {a b : L} : e a ≤ e b ↔ a ≤ b := by
  rw [← inf_eq_left, ← map_inf, he.injective.eq_iff, inf_eq_left]

/-- Every MacNeille completion of a bounded lattice preserves `⊥`. -/
theorem map_bot [BoundedOrder L] (he : IsMacNeilleCompletion e) : e ⊥ = ⊥ := by
  obtain ⟨T, hT, hbot⟩ := he.isMeetDense ⊥
  refine le_bot_iff.mp ?_; rw [hbot]
  refine le_sInf fun y hy ↦ ?_; obtain ⟨a, rfl⟩ := hT hy; exact OrderHomClass.mono e bot_le

/-- Every MacNeille completion of a bounded lattice preserves `⊤`. -/
theorem map_top [BoundedOrder L] (he : IsMacNeilleCompletion e) : e ⊤ = ⊤ := by
  obtain ⟨S, hS, htop⟩ := he.isJoinDense ⊤
  refine top_le_iff.mp ?_; rw [htop]
  refine sSup_le fun y hy ↦ ?_; obtain ⟨a, rfl⟩ := hS hy; exact OrderHomClass.mono e le_top

/-- Promote a MacNeille completion `e : LatticeHom L C` to a `BoundedLatticeHom L C`. -/
def toBoundedLatticeHom [BoundedOrder L] (he : IsMacNeilleCompletion e) :
    BoundedLatticeHom L C where
  toLatticeHom := e; map_top' := he.map_top; map_bot' := he.map_bot

/-- Coercing `he.toBoundedLatticeHom` yields `e`. -/
@[simp] theorem coe_toBoundedLatticeHom [BoundedOrder L] (he : IsMacNeilleCompletion e) :
    (he.toBoundedLatticeHom : L → C) = e := rfl

/-- Join-density representation `sSup (e '' {a : L | e a ≤ x}) = x` in a MacNeille completion. -/
theorem sSup_image_le_eq (he : IsMacNeilleCompletion e) (x : C) :
    sSup (e '' {a : L | e a ≤ x}) = x := by
  rw [sSup_image]; exact (he.isJoinDense.eq_biSup_le x).symm

/-- Meet-density representation `sInf (e '' {a : L | x ≤ e a}) = x` in a MacNeille completion. -/
theorem sInf_image_ge_eq (he : IsMacNeilleCompletion e) (x : C) :
    sInf (e '' {a : L | x ≤ e a}) = x := by
  rw [sInf_image]; exact (he.isMeetDense.eq_biInf_ge x).symm

private theorem map_sup_le_iff_le (he₁ : IsMacNeilleCompletion e₁)
    (he₂ : IsMacNeilleCompletion e₂) (x : C₁) (b : L) :
    (⨆ (a : L) (_ : e₁ a ≤ x), e₂ a) ≤ e₂ b ↔ x ≤ e₁ b := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ iSup₂_le fun a ha ↦ (he₂.le_iff).mpr ((he₁.le_iff).mp (ha.trans h))⟩
  conv_lhs => rw [he₁.isJoinDense.eq_biSup_le x]
  refine iSup₂_le fun a ha ↦ (he₁.le_iff).mpr ((he₂.le_iff).mp ?_)
  exact (le_iSup₂ (f := fun (a : L) (_ : e₁ a ≤ x) ↦ e₂ a) a ha).trans h

private theorem le_map_sup_iff_le (he₁ : IsMacNeilleCompletion e₁)
    (he₂ : IsMacNeilleCompletion e₂) (x : C₁) (a : L) :
    e₂ a ≤ (⨆ (c : L) (_ : e₁ c ≤ x), e₂ c) ↔ e₁ a ≤ x := by
  conv_lhs => rw [he₂.isMeetDense.eq_biInf_ge (⨆ (c : L) (_ : e₁ c ≤ x), e₂ c)]
  conv_rhs => rw [he₁.isMeetDense.eq_biInf_ge x]
  simp only [le_iInf_iff, map_sup_le_iff_le he₁ he₂ x, he₂.le_iff, he₁.le_iff]

/-- Canonical order isomorphism `C₁ ≃o C₂` between any two MacNeille completions `(e₁, C₁)` and
`(e₂, C₂)` of `L`, commuting with the embeddings. -/
noncomputable def orderIso (he₁ : IsMacNeilleCompletion e₁) (he₂ : IsMacNeilleCompletion e₂) :
    C₁ ≃o C₂ where
  toFun x := ⨆ (a : L) (_ : e₁ a ≤ x), e₂ a
  invFun y := ⨆ (a : L) (_ : e₂ a ≤ y), e₁ a
  left_inv x := by
    simp only [le_map_sup_iff_le he₁ he₂ x]; exact (he₁.isJoinDense.eq_biSup_le x).symm
  right_inv y := by
    simp only [le_map_sup_iff_le he₂ he₁ y]; exact (he₂.isJoinDense.eq_biSup_le y).symm
  map_rel_iff' := @fun x₁ x₂ ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ iSup₂_le fun a ha ↦
      le_iSup₂ (f := fun (c : L) (_ : e₁ c ≤ x₂) ↦ e₂ c) a (ha.trans h)⟩
    conv_lhs => rw [he₁.isJoinDense.eq_biSup_le x₁]
    refine iSup₂_le fun a ha ↦ (le_map_sup_iff_le he₁ he₂ x₂ a).mp ?_
    exact (le_iSup₂ (f := fun (c : L) (_ : e₁ c ≤ x₁) ↦ e₂ c) a ha).trans h

/-- Pointwise formula for `IsMacNeilleCompletion.orderIso`. -/
theorem orderIso_apply (he₁ : IsMacNeilleCompletion e₁) (he₂ : IsMacNeilleCompletion e₂)
    (x : C₁) : he₁.orderIso he₂ x = ⨆ (a : L) (_ : e₁ a ≤ x), e₂ a := rfl

/-- `IsMacNeilleCompletion.orderIso` commutes with the MacNeille embeddings `e₁` and `e₂`. -/
@[simp, grind =] theorem orderIso_apply_emb (he₁ : IsMacNeilleCompletion e₁)
    (he₂ : IsMacNeilleCompletion e₂) (a : L) : he₁.orderIso he₂ (e₁ a) = e₂ a := by
  rw [orderIso_apply]
  exact le_antisymm (iSup₂_le fun b hb ↦ (he₂.le_iff).mpr ((he₁.le_iff).mp hb))
    (le_iSup₂ (f := fun (b : L) (_ : e₁ b ≤ e₁ a) ↦ e₂ b) a le_rfl)

/-- Inverse of `IsMacNeilleCompletion.orderIso` is the symmetric `orderIso`. -/
@[simp] theorem orderIso_symm (he₁ : IsMacNeilleCompletion e₁) (he₂ : IsMacNeilleCompletion e₂) :
    (he₁.orderIso he₂).symm = he₂.orderIso he₁ := rfl

/-- Any order isomorphism `θ : C₁ ≃o C₂` commuting with `e₁` and `e₂` equals `he₁.orderIso he₂`.
-/
theorem orderIso_unique (he₁ : IsMacNeilleCompletion e₁) (he₂ : IsMacNeilleCompletion e₂)
    (θ : C₁ ≃o C₂) (hθ : ∀ a : L, θ (e₁ a) = e₂ a) : θ = he₁.orderIso he₂ := by
  ext x; rw [orderIso_apply]
  conv_lhs => rw [← he₁.sSup_image_le_eq x]
  rw [θ.map_sSup, iSup_image]; simp only [Set.mem_ofPred_eq, hθ]

/-- Existence and uniqueness of an order isomorphism commuting with any two MacNeille completions
of a bounded lattice `L`. -/
theorem existsUnique_orderIso (he₁ : IsMacNeilleCompletion e₁)
    (he₂ : IsMacNeilleCompletion e₂) :
    ∃! θ : C₁ ≃o C₂, ∀ a : L, θ (e₁ a) = e₂ a :=
  ⟨he₁.orderIso he₂, he₁.orderIso_apply_emb he₂,
    fun θ hθ ↦ he₁.orderIso_unique he₂ θ hθ⟩

end Lattice

end IsMacNeilleCompletion

/-! ### MacNeille operation extensions and MacLaren completion of monadic ortholattices -/

/-- The MacNeille orthocomplementation extension
$x^{\overline{'}} = \bigwedge \{e(a') : e(a) \le x\}$. -/
def macNeilleCompl {L C : Type*} [Ortholattice L] [CompleteLattice C] (e : L → C) (x : C) : C :=
  sInf {y : C | ∃ a : L, e a ≤ x ∧ y = e aᶜ}

/-- Definitional formula for `macNeilleCompl`. -/
theorem macNeilleCompl_def {L C : Type*} [Ortholattice L] [CompleteLattice C] (e : L → C)
    (x : C) : macNeilleCompl e x = sInf {y : C | ∃ a : L, e a ≤ x ∧ y = e aᶜ} := rfl

/-- Indexed-infimum representation `macNeilleCompl e x = ⨅ (a : L) (_ : e a ≤ x), e aᶜ`. -/
theorem macNeilleCompl_eq_biInf {L C : Type*} [Ortholattice L] [CompleteLattice C] (e : L → C)
    (x : C) : macNeilleCompl e x = ⨅ (a : L) (_ : e a ≤ x), e aᶜ := by
  refine le_antisymm (le_iInf₂ fun a ha ↦ sInf_le ⟨a, ha, rfl⟩) (le_sInf ?_)
  rintro _ ⟨a, ha, rfl⟩; exact iInf₂_le (f := fun (a : L) (_ : e a ≤ x) ↦ e aᶜ) a ha

/-- `macNeilleCompl e` reverses order on `C`. -/
theorem macNeilleCompl_anti {L C : Type*} [Ortholattice L] [CompleteLattice C] (e : L → C) :
    Antitone (macNeilleCompl e) := fun _ _ hx ↦ by
  simp only [macNeilleCompl_eq_biInf]
  exact le_iInf₂ fun a ha ↦ iInf₂_le (f := fun (a : L) (_ : e a ≤ _) ↦ e aᶜ) a (ha.trans hx)

/-- On elements in the image of an order-reflecting monotone map `e`, `macNeilleCompl e` extends
orthocomplementation. -/
theorem macNeilleCompl_emb {L C : Type*} [Ortholattice L] [CompleteLattice C] {e : L → C}
    (he_mono : Monotone e) (he_le : ∀ {a b : L}, e a ≤ e b ↔ a ≤ b) (a : L) :
    macNeilleCompl e (e a) = e aᶜ := by
  rw [macNeilleCompl_eq_biInf]
  exact le_antisymm (iInf₂_le (f := fun (b : L) (_ : e b ≤ e a) ↦ e bᶜ) a le_rfl)
    (le_iInf₂ fun _ hb ↦ he_mono (Ortholattice.compl_anti (he_le.mp hb)))

/-- The MacNeille quantifier extension
$\overline{\exists} x = \bigvee \{e(\exists a) : e(a) \le x\}$. -/
def macNeilleQuant {L C : Type*} [MonadicOrtholattice L] [CompleteLattice C] (e : L → C)
    (x : C) : C :=
  sSup {y : C | ∃ a : L, e a ≤ x ∧ y = e (quant a)}

/-- Definitional formula for `macNeilleQuant`. -/
theorem macNeilleQuant_def {L C : Type*} [MonadicOrtholattice L] [CompleteLattice C] (e : L → C)
    (x : C) : macNeilleQuant e x = sSup {y : C | ∃ a : L, e a ≤ x ∧ y = e (quant a)} := rfl

/-- Indexed-supremum representation
`macNeilleQuant e x = ⨆ (a : L) (_ : e a ≤ x), e (quant a)`. -/
theorem macNeilleQuant_eq_biSup {L C : Type*} [MonadicOrtholattice L] [CompleteLattice C]
    (e : L → C) (x : C) : macNeilleQuant e x = ⨆ (a : L) (_ : e a ≤ x), e (quant a) := by
  refine le_antisymm (sSup_le ?_) (iSup₂_le fun a ha ↦ le_sSup ⟨a, ha, rfl⟩)
  rintro _ ⟨a, ha, rfl⟩; exact le_iSup₂ (f := fun (a : L) (_ : e a ≤ x) ↦ e (quant a)) a ha

/-- `macNeilleQuant e` preserves order on `C`. -/
theorem macNeilleQuant_mono {L C : Type*} [MonadicOrtholattice L] [CompleteLattice C]
    (e : L → C) : Monotone (macNeilleQuant e) := fun _ _ hx ↦ by
  simp only [macNeilleQuant_eq_biSup]
  exact iSup₂_le fun a ha ↦ le_iSup₂ (f := fun (a : L) (_ : e a ≤ _) ↦ e (quant a)) a (ha.trans hx)

/-- On elements in the image of an order-reflecting monotone map `e`, `macNeilleQuant e` extends
`quant`. -/
theorem macNeilleQuant_emb {L C : Type*} [MonadicOrtholattice L] [CompleteLattice C] {e : L → C}
    (he_mono : Monotone e) (he_le : ∀ {a b : L}, e a ≤ e b ↔ a ≤ b) (a : L) :
    macNeilleQuant e (e a) = e (quant a) := by
  rw [macNeilleQuant_eq_biSup]
  exact le_antisymm (iSup₂_le fun _ hb ↦ he_mono (quant_mono (he_le.mp hb)))
    (le_iSup₂ (f := fun (b : L) (_ : e b ≤ e a) ↦ e (quant b)) a le_rfl)

/-- Every bi-orthogonally closed subset of `MacLarenFrame L` is downward closed. -/
theorem IsBiorthClosed.mem_macLarenFrame_of_le {L : Type*} [Ortholattice L]
    {S : Set (MacLarenFrame L)} (hS : IsBiorthClosed S) {a b : MacLarenFrame L} (ha : a ∈ S)
    (hba : (b : L) ≤ (a : L)) : b ∈ S := by
  rw [← hS.biorthSet_eq] at ha ⊢
  exact biorthSet_mem_of_forall_orth ha fun _ hac ↦
    MacLarenFrame.orth_iff.mpr (hba.trans (MacLarenFrame.orth_iff.mp hac))

/-- Membership `a ∈ A` in `A : BiorthClosed (MacLarenFrame L)` iff `macLarenEmb (a : L) ≤ A`. -/
@[simp] theorem macLarenEmb_coe_le_iff {L : Type*} [Ortholattice L]
    {A : BiorthClosed (MacLarenFrame L)} {a : MacLarenFrame L} :
    macLarenEmb (a : L) ≤ A ↔ a ∈ A := by
  rw [← BiorthClosed.coe_le_coe, coe_macLarenEmb]
  exact ⟨fun h ↦ h (mem_macLarenSet_iff.mpr le_rfl), fun ha _ hb ↦
    A.isBiorthClosed_coe.mem_macLarenFrame_of_le ha (mem_macLarenSet_iff.mp hb)⟩

/-- Every `A : BiorthClosed (MacLarenFrame L)` equals `⋃ a ∈ A, macLarenSet (a : L)`. -/
theorem iUnion_macLarenSet_mem_eq {L : Type*} [Ortholattice L]
    (A : BiorthClosed (MacLarenFrame L)) :
    (⋃ a ∈ A, macLarenSet (a : L)) = (A : Set (MacLarenFrame L)) := by
  ext b; simp only [Set.mem_iUnion, mem_macLarenSet_iff, SetLike.mem_coe]
  exact ⟨fun ⟨_, ha, hba⟩ ↦ A.isBiorthClosed_coe.mem_macLarenFrame_of_le ha hba,
    fun hb ↦ ⟨b, hb, le_rfl⟩⟩

/-- Every `A : BiorthClosed (MacLarenFrame L)` is `⨆ a ∈ A, macLarenEmb (a : L)`. -/
theorem eq_biSup_mem_macLarenEmb {L : Type*} [Ortholattice L]
    (A : BiorthClosed (MacLarenFrame L)) : A = ⨆ a ∈ A, macLarenEmb (a : L) := by
  apply SetLike.coe_injective
  simp only [BiorthClosed.coe_iSup, coe_macLarenEmb, biorthSet_iUnion_biorthSet]
  rw [iUnion_macLarenSet_mem_eq A, A.biorthSet_coe]

/-- MacLaren's embedding `macLarenEmb` into $\mathcal{B}(L^*, \perp)$ is a MacNeille completion. -/
theorem isMacNeilleCompletion_macLarenEmb {L : Type*} [Ortholattice L] :
    IsMacNeilleCompletion (macLarenEmb (L := L)).toLatticeHom := by
  refine ⟨macLarenEmb_injective, ?_, ?_⟩
  · intro A
    refine ⟨(fun a : MacLarenFrame L ↦ macLarenEmb (a : L)) '' (A : Set (MacLarenFrame L)),
      fun _ ⟨a, _, hx⟩ ↦ hx ▸ ⟨(a : L), rfl⟩, by rw [sSup_image]; exact eq_biSup_mem_macLarenEmb A⟩
  · intro A
    refine ⟨(fun a : MacLarenFrame L ↦ macLarenEmb (a : L)ᶜ) ''
        ((Aᶜ : BiorthClosed (MacLarenFrame L)) : Set (MacLarenFrame L)),
      fun _ ⟨a, _, hx⟩ ↦ hx ▸ ⟨(a : L)ᶜ, rfl⟩, Ortholattice.compl_injective ?_⟩
    rw [compl_sInf, iSup_image]; conv_lhs => rw [eq_biSup_mem_macLarenEmb Aᶜ]
    simp only [SetLike.mem_coe, macLarenEmb.map_compl, Ortholattice.compl_compl]

/-- Orthocomplementation on $\mathcal{B}(L^*, \perp)$ equals `macNeilleCompl macLarenEmb`. -/
theorem compl_eq_macNeilleCompl_macLarenEmb {L : Type*} [Ortholattice L]
    (A : BiorthClosed (MacLarenFrame L)) : Aᶜ = macNeilleCompl macLarenEmb A := by
  rw [macNeilleCompl_eq_biInf]
  conv_lhs => rw [← isMacNeilleCompletion_macLarenEmb.sSup_image_le_eq A]
  rw [compl_sSup_image, Set.image_image]
  simp only [BoundedLatticeHom.coe_toLatticeHom, OrtholatticeHom.coe_toBoundedLatticeHom,
    ← macLarenEmb.map_compl, sInf_image, Set.mem_ofPred_eq]

/-- On $\mathcal{B}(L^*, \perp, R)$, `quant A = ⨆ a ∈ A, quant (macLarenMonadicEmb (a : L))`. -/
theorem quant_eq_biSup_mem_macLarenMonadicEmb {L : Type*} [MonadicOrtholattice L]
    (A : BiorthClosed (MacLarenFrame L)) :
    quant A = ⨆ a ∈ A, quant (macLarenMonadicEmb (a : L)) := by
  apply SetLike.coe_injective; rw [BiorthClosed.coe_quant]
  simp only [BiorthClosed.coe_iSup, BiorthClosed.coe_quant, macLarenMonadicEmb_apply,
    coe_macLarenEmb, biorthSet_iUnion_biorthSet]
  have hunion : (⋃ (a : MacLarenFrame L) (_ : a ∈ A), relImage rel (macLarenSet (a : L))) =
      relImage rel (⋃ (a : MacLarenFrame L) (_ : a ∈ A), macLarenSet (a : L)) := by
    simp only [relImage_iUnion]
  rw [hunion, iUnion_macLarenSet_mem_eq A]

/-- For a monadic ortholattice `L`, the quantifier of $\mathcal{B}(L^*, \perp, R)$ coincides with
`macNeilleQuant macLarenMonadicEmb`. -/
theorem quant_eq_macNeilleQuant_macLarenMonadicEmb {L : Type*} [MonadicOrtholattice L]
    (A : BiorthClosed (MacLarenFrame L)) : quant A = macNeilleQuant macLarenMonadicEmb A := by
  rw [macNeilleQuant_eq_biSup]
  refine le_antisymm ?_ (iSup₂_le fun a ha ↦ ?_)
  · rw [quant_eq_biSup_mem_macLarenMonadicEmb A]
    refine iSup₂_le fun a ha ↦ ?_; rw [← macLarenMonadicEmb.map_quant]
    exact le_iSup₂ (f := fun (b : L) (_ : macLarenMonadicEmb b ≤ A) ↦ macLarenMonadicEmb (quant b))
      (a : L) (macLarenEmb_coe_le_iff.mpr ha)
  · rw [macLarenMonadicEmb.map_quant]; exact quant_mono ha

namespace IsMacNeilleCompletion

/-- An `OrderIso` between two MacNeille completions of `L` intertwines `macNeilleCompl`. -/
theorem orderIso_macNeilleCompl {L C₁ C₂ : Type*} [Ortholattice L] [CompleteLattice C₁]
    [CompleteLattice C₂] {e₁ : LatticeHom L C₁} {e₂ : LatticeHom L C₂}
    (he₁ : IsMacNeilleCompletion e₁) (he₂ : IsMacNeilleCompletion e₂) (x : C₁) :
    he₁.orderIso he₂ (macNeilleCompl e₁ x) = macNeilleCompl e₂ (he₁.orderIso he₂ x) := by
  have hle : ∀ a : L, e₁ a ≤ x ↔ e₂ a ≤ he₁.orderIso he₂ x := fun a ↦ by
    conv_lhs => rw [← (he₁.orderIso he₂).le_iff_le, he₁.orderIso_apply_emb he₂]
  simp only [macNeilleCompl_eq_biInf, (he₁.orderIso he₂).map_iInf, he₁.orderIso_apply_emb he₂, hle]

/-- An `OrderIso` between two MacNeille completions of `L` intertwines `macNeilleQuant`. -/
theorem orderIso_macNeilleQuant {L C₁ C₂ : Type*} [MonadicOrtholattice L] [CompleteLattice C₁]
    [CompleteLattice C₂] {e₁ : LatticeHom L C₁} {e₂ : LatticeHom L C₂}
    (he₁ : IsMacNeilleCompletion e₁) (he₂ : IsMacNeilleCompletion e₂) (x : C₁) :
    he₁.orderIso he₂ (macNeilleQuant e₁ x) = macNeilleQuant e₂ (he₁.orderIso he₂ x) := by
  have hle : ∀ a : L, e₁ a ≤ x ↔ e₂ a ≤ he₁.orderIso he₂ x := fun a ↦ by
    conv_lhs => rw [← (he₁.orderIso he₂).le_iff_le, he₁.orderIso_apply_emb he₂]
  simp only [macNeilleQuant_eq_biSup, (he₁.orderIso he₂).map_iSup, he₁.orderIso_apply_emb he₂, hle]

/-- Any MacNeille completion `(e, C)` of an ortholattice `L` is a `CompleteOrtholattice` under
`macNeilleCompl e`. -/
@[reducible] noncomputable def completeOrtholattice {L C : Type*} [Ortholattice L]
    [CompleteLattice C] {e : LatticeHom L C} (he : IsMacNeilleCompletion e) :
    CompleteOrtholattice C where
  __ := (inferInstance : CompleteLattice C)
  compl := macNeilleCompl e
  compl_compl x := by
    let φ : C ≃o BiorthClosed (MacLarenFrame L) := he.orderIso isMacNeilleCompletion_macLarenEmb
    have hφc : ∀ y : C, φ (macNeilleCompl e y) = (φ y)ᶜ := fun y ↦ by
      rw [he.orderIso_macNeilleCompl isMacNeilleCompletion_macLarenEmb y,
        compl_eq_macNeilleCompl_macLarenEmb]; rfl
    exact φ.injective (by rw [hφc, hφc, Ortholattice.compl_compl])
  compl_anti {_ _} hxy := macNeilleCompl_anti e hxy
  inf_compl_eq_bot x := by
    let φ : C ≃o BiorthClosed (MacLarenFrame L) := he.orderIso isMacNeilleCompletion_macLarenEmb
    have hφc : φ (macNeilleCompl e x) = (φ x)ᶜ := by
      rw [he.orderIso_macNeilleCompl isMacNeilleCompletion_macLarenEmb x,
        compl_eq_macNeilleCompl_macLarenEmb]; rfl
    exact φ.injective (by rw [map_inf, hφc, Ortholattice.inf_compl_eq_bot, φ.map_bot])
  sup_compl_eq_top x := by
    let φ : C ≃o BiorthClosed (MacLarenFrame L) := he.orderIso isMacNeilleCompletion_macLarenEmb
    have hφc : φ (macNeilleCompl e x) = (φ x)ᶜ := by
      rw [he.orderIso_macNeilleCompl isMacNeilleCompletion_macLarenEmb x,
        compl_eq_macNeilleCompl_macLarenEmb]; rfl
    exact φ.injective (by rw [map_sup, hφc, Ortholattice.sup_compl_eq_top, φ.map_top])

/-- Closure of the variety of monadic ortholattices under MacNeille completions. -/
@[reducible] noncomputable def monadicOrtholattice {L C : Type*} [MonadicOrtholattice L]
    [CompleteLattice C] {e : LatticeHom L C} (he : IsMacNeilleCompletion e) :
    MonadicOrtholattice C where
  __ := he.completeOrtholattice.toOrtholattice
  quant := macNeilleQuant e
  le_quant x := by
    let φ : C ≃o BiorthClosed (MacLarenFrame L) := he.orderIso isMacNeilleCompletion_macLarenEmb
    have hφq : φ (macNeilleQuant e x) = quant (φ x) := by
      rw [he.orderIso_macNeilleQuant isMacNeilleCompletion_macLarenEmb x,
        quant_eq_macNeilleQuant_macLarenMonadicEmb]; rfl
    exact φ.le_iff_le.mp (by rw [hφq]; exact le_quant (φ x))
  quant_mono := macNeilleQuant_mono e
  quant_idem x := by
    let φ : C ≃o BiorthClosed (MacLarenFrame L) := he.orderIso isMacNeilleCompletion_macLarenEmb
    have hφq : ∀ y : C, φ (macNeilleQuant e y) = quant (φ y) := fun y ↦ by
      rw [he.orderIso_macNeilleQuant isMacNeilleCompletion_macLarenEmb y,
        quant_eq_macNeilleQuant_macLarenMonadicEmb]; rfl
    exact φ.injective (by rw [hφq, hφq, quant_idem])
  quant_compl_closed {x} hx := by
    let φ : C ≃o BiorthClosed (MacLarenFrame L) := he.orderIso isMacNeilleCompletion_macLarenEmb
    have hφc : φ (macNeilleCompl e x) = (φ x)ᶜ := by
      rw [he.orderIso_macNeilleCompl isMacNeilleCompletion_macLarenEmb x,
        compl_eq_macNeilleCompl_macLarenEmb]; rfl
    have hφq : ∀ y : C, φ (macNeilleQuant e y) = quant (φ y) := fun y ↦ by
      rw [he.orderIso_macNeilleQuant isMacNeilleCompletion_macLarenEmb y,
        quant_eq_macNeilleQuant_macLarenMonadicEmb]; rfl
    refine φ.injective ?_
    change φ (macNeilleQuant e (macNeilleCompl e x)) = φ (macNeilleCompl e x)
    rw [hφq, hφc]; exact quant_compl_closed (by rw [← hφq, hx])

/-- Type synonym equipping a MacNeille completion carrier `C` with its canonical
`CompleteOrtholattice` and `MonadicOrtholattice` instances. -/
@[nolint unusedArguments]
def MacNeilleCompletionCarrier {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    {e : LatticeHom L C} (_ : IsMacNeilleCompletion e) : Type _ := C

namespace MacNeilleCompletionCarrier

/-- Complete lattice structure inherited from `C`. -/
instance instCompleteLattice {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    {e : LatticeHom L C} (he : IsMacNeilleCompletion e) :
    CompleteLattice (MacNeilleCompletionCarrier he) := inferInstanceAs (CompleteLattice C)

/-- Complete ortholattice structure on `MacNeilleCompletionCarrier he`. -/
noncomputable instance instCompleteOrtholattice {L C : Type*} [Ortholattice L]
    [CompleteLattice C] {e : LatticeHom L C} (he : IsMacNeilleCompletion e) :
    CompleteOrtholattice (MacNeilleCompletionCarrier he) := he.completeOrtholattice

/-- Monadic ortholattice structure on `MacNeilleCompletionCarrier he`. -/
noncomputable instance instMonadicOrtholattice {L C : Type*} [MonadicOrtholattice L]
    [CompleteLattice C] {e : LatticeHom L C} (he : IsMacNeilleCompletion e) :
    MonadicOrtholattice (MacNeilleCompletionCarrier he) := he.monadicOrtholattice

end MacNeilleCompletionCarrier

/-- Viewed as a map into `MacNeilleCompletionCarrier he`, `e` is a `MonadicOrtholatticeHom`. -/
noncomputable def monadicOrtholatticeHom {L C : Type*} [MonadicOrtholattice L]
    [CompleteLattice C] {e : LatticeHom L C} (he : IsMacNeilleCompletion e) :
    MonadicOrtholatticeHom L (MacNeilleCompletionCarrier he) where
  toFun a := (e a : C); map_sup' := e.map_sup'; map_inf' := e.map_inf'
  map_top' := he.map_top; map_bot' := he.map_bot
  map_compl' a := (macNeilleCompl_emb (OrderHomClass.mono e) he.le_iff a).symm
  map_quant' a := (macNeilleQuant_emb (OrderHomClass.mono e) he.le_iff a).symm

/-- Canonical `MonadicOrtholatticeIso` from `MacNeilleCompletionCarrier he` onto MacLaren's
completion `BiorthClosed (MacLarenFrame L)`. -/
noncomputable def monadicOrtholatticeIso {L C : Type*} [MonadicOrtholattice L]
    [CompleteLattice C] {e : LatticeHom L C} (he : IsMacNeilleCompletion e) :
    MonadicOrtholatticeIso (MacNeilleCompletionCarrier he) (BiorthClosed (MacLarenFrame L)) where
  toRelIso := he.orderIso isMacNeilleCompletion_macLarenEmb
  map_compl' x := by
    change he.orderIso isMacNeilleCompletion_macLarenEmb (macNeilleCompl e x) =
      (he.orderIso isMacNeilleCompletion_macLarenEmb x)ᶜ
    rw [he.orderIso_macNeilleCompl isMacNeilleCompletion_macLarenEmb x,
      compl_eq_macNeilleCompl_macLarenEmb]; rfl
  map_quant' x := by
    change he.orderIso isMacNeilleCompletion_macLarenEmb (macNeilleQuant e x) =
      quant (he.orderIso isMacNeilleCompletion_macLarenEmb x)
    rw [he.orderIso_macNeilleQuant isMacNeilleCompletion_macLarenEmb x,
      quant_eq_macNeilleQuant_macLarenMonadicEmb]; rfl

/-- `he.monadicOrtholatticeIso` sends `he.monadicOrtholatticeHom a` to `macLarenMonadicEmb a`. -/
@[simp, grind =] theorem monadicOrtholatticeIso_apply_emb {L C : Type*} [MonadicOrtholattice L]
    [CompleteLattice C] {e : LatticeHom L C} (he : IsMacNeilleCompletion e) (a : L) :
    he.monadicOrtholatticeIso (he.monadicOrtholatticeHom a) = macLarenMonadicEmb a :=
  he.orderIso_apply_emb isMacNeilleCompletion_macLarenEmb a

end IsMacNeilleCompletion

/-! ### Canonical completions, uniqueness, closed elements, and $\sigma$-extensions -/

/-- The set $\mathcal{K} = \{\bigwedge e[S] \mid S \subseteq L\}$ of closed elements. -/
def closedElements {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) : Set C :=
  {k : C | ∃ S : Set L, k = sInf (e '' S)}

/-- The set $\mathcal{O} = \{\bigvee e[T] \mid T \subseteq L\}$ of open elements. -/
def openElements {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) : Set C :=
  {u : C | ∃ T : Set L, u = sSup (e '' T)}

/-- Definitional formula for `closedElements`. -/
theorem closedElements_def {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) :
    closedElements e = {k : C | ∃ S : Set L, k = sInf (e '' S)} := rfl

/-- Membership characterization for `closedElements e`. -/
@[simp, grind =] theorem mem_closedElements_iff {L C : Type*} [Lattice L] [BoundedOrder L]
    [CompleteLattice C] {e : BoundedLatticeHom L C} {k : C} :
    k ∈ closedElements e ↔ ∃ S : Set L, k = sInf (e '' S) := Iff.rfl

/-- Membership characterization for `openElements e`. -/
@[simp, grind =] theorem mem_openElements_iff {L C : Type*} [Lattice L] [BoundedOrder L]
    [CompleteLattice C] {e : BoundedLatticeHom L C} {u : C} :
    u ∈ openElements e ↔ ∃ T : Set L, u = sSup (e '' T) := Iff.rfl

/-- Every element in the image of `e` is closed (`e a ∈ closedElements e`). -/
theorem emb_mem_closedElements {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (a : L) : e a ∈ closedElements e := ⟨{a}, by simp⟩

/-- Every element in the image of `e` is open (`e a ∈ openElements e`). -/
theorem emb_mem_openElements {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (a : L) : e a ∈ openElements e := ⟨{a}, by simp⟩

/-- A closed element `k ∈ closedElements e` equals `⨅ (a : L) (_ : k ≤ e a), e a`. -/
theorem closedElements_eq_biInf {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    {e : BoundedLatticeHom L C} {k : C} (hk : k ∈ closedElements e) :
    k = ⨅ (a : L) (_ : k ≤ e a), e a := by
  obtain ⟨S, rfl⟩ := hk
  refine le_antisymm (le_iInf₂ fun _ ha ↦ ha) (le_sInf ?_)
  rintro _ ⟨a, ha, rfl⟩
  exact iInf₂_le (f := fun (b : L) (_ : sInf (e '' S) ≤ e b) ↦ e b) a (sInf_le ⟨a, ha, rfl⟩)

/-- An open element `u ∈ openElements e` equals `⨆ (b : L) (_ : e b ≤ u), e b`. -/
theorem openElements_eq_biSup {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    {e : BoundedLatticeHom L C} {u : C} (hu : u ∈ openElements e) :
    u = ⨆ (b : L) (_ : e b ≤ u), e b := by
  obtain ⟨T, rfl⟩ := hu
  refine le_antisymm (sSup_le ?_) (iSup₂_le fun _ hb ↦ hb)
  rintro _ ⟨b, hb, rfl⟩
  exact le_iSup₂ (f := fun (c : L) (_ : e c ≤ sSup (e '' T)) ↦ e c) b (le_sSup ⟨b, hb, rfl⟩)

/-- An element `x : C` is a join of meets of elements of `Set.range e`. -/
def IsJoinOfMeets {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (x : C) : Prop :=
  ∃ M : Set C, (∀ k ∈ M, ∃ S : Set C, S ⊆ Set.range e ∧ k = sInf S) ∧ x = sSup M

/-- An element `x : C` is a meet of joins of elements of `Set.range e`. -/
def IsMeetOfJoins {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (x : C) : Prop :=
  ∃ J : Set C, (∀ u ∈ J, ∃ T : Set C, T ⊆ Set.range e ∧ u = sSup T) ∧ x = sInf J

/-- Subset of `Set.range e` vs `e '' S` equivalence for `sInf`. -/
theorem exists_subset_range_eq_sInf_iff {L C : Type*} [Lattice L] [BoundedOrder L]
    [CompleteLattice C] (e : BoundedLatticeHom L C) (k : C) :
    (∃ S : Set C, S ⊆ Set.range e ∧ k = sInf S) ↔ k ∈ closedElements e :=
  ⟨fun ⟨S, hS, h⟩ ↦ ⟨e ⁻¹' S, h.trans (congrArg sInf (Set.image_preimage_eq_of_subset hS).symm)⟩,
    fun ⟨S, h⟩ ↦ ⟨e '' S, Set.image_subset_range e S, h⟩⟩

/-- Subset of `Set.range e` vs `e '' T` equivalence for `sSup`. -/
theorem exists_subset_range_eq_sSup_iff {L C : Type*} [Lattice L] [BoundedOrder L]
    [CompleteLattice C] (e : BoundedLatticeHom L C) (u : C) :
    (∃ T : Set C, T ⊆ Set.range e ∧ u = sSup T) ↔ u ∈ openElements e :=
  ⟨fun ⟨T, hT, h⟩ ↦ ⟨e ⁻¹' T, h.trans (congrArg sSup (Set.image_preimage_eq_of_subset hT).symm)⟩,
    fun ⟨T, h⟩ ↦ ⟨e '' T, Set.image_subset_range e T, h⟩⟩

/-- `IsJoinOfMeets e x` holds iff `x` is the supremum of a subset of `closedElements e`. -/
theorem isJoinOfMeets_iff_subset_closedElements {L C : Type*} [Lattice L] [BoundedOrder L]
    [CompleteLattice C] (e : BoundedLatticeHom L C) (x : C) :
    IsJoinOfMeets e x ↔ ∃ M : Set C, M ⊆ closedElements e ∧ x = sSup M :=
  ⟨fun ⟨M, hM, h⟩ ↦ ⟨M, fun k hk ↦ (exists_subset_range_eq_sInf_iff e k).mp (hM k hk), h⟩,
    fun ⟨M, hM, h⟩ ↦ ⟨M, fun k hk ↦ (exists_subset_range_eq_sInf_iff e k).mpr (hM hk), h⟩⟩

/-- `IsMeetOfJoins e x` holds iff `x` is the infimum of a subset of `openElements e`. -/
theorem isMeetOfJoins_iff_subset_openElements {L C : Type*} [Lattice L] [BoundedOrder L]
    [CompleteLattice C] (e : BoundedLatticeHom L C) (x : C) :
    IsMeetOfJoins e x ↔ ∃ J : Set C, J ⊆ openElements e ∧ x = sInf J :=
  ⟨fun ⟨J, hJ, h⟩ ↦ ⟨J, fun u hu ↦ (exists_subset_range_eq_sSup_iff e u).mp (hJ u hu), h⟩,
    fun ⟨J, hJ, h⟩ ↦ ⟨J, fun u hu ↦ (exists_subset_range_eq_sSup_iff e u).mpr (hJ hu), h⟩⟩

/-- If `IsJoinOfMeets e x`, then `x = ⨆ (k ∈ closedElements e) (_ : k ≤ x), k`. -/
theorem IsJoinOfMeets.eq_biSup_closedElements {L C : Type*} [Lattice L] [BoundedOrder L]
    [CompleteLattice C] {e : BoundedLatticeHom L C} {x : C} (hx : IsJoinOfMeets e x) :
    x = ⨆ (k : C) (_ : k ∈ closedElements e ∧ k ≤ x), k := by
  obtain ⟨M, hM, rfl⟩ := (isJoinOfMeets_iff_subset_closedElements e x).mp hx
  exact le_antisymm (sSup_le fun k hk ↦ le_iSup₂
    (f := fun (k : C) (_ : k ∈ closedElements e ∧ k ≤ sSup M) ↦ k) k ⟨hM hk, le_sSup hk⟩)
    (iSup₂_le fun _ hk ↦ hk.2)

/-- If `IsMeetOfJoins e x`, then `x = ⨅ (u ∈ openElements e) (_ : x ≤ u), u`. -/
theorem IsMeetOfJoins.eq_biInf_openElements {L C : Type*} [Lattice L] [BoundedOrder L]
    [CompleteLattice C] {e : BoundedLatticeHom L C} {x : C} (hx : IsMeetOfJoins e x) :
    x = ⨅ (u : C) (_ : u ∈ openElements e ∧ x ≤ u), u := by
  obtain ⟨J, hJ, rfl⟩ := (isMeetOfJoins_iff_subset_openElements e x).mp hx
  exact le_antisymm (le_iInf₂ fun _ hu ↦ hu.2) (le_sInf fun u hu ↦ iInf₂_le
    (f := fun (u : C) (_ : u ∈ openElements e ∧ sInf J ≤ u) ↦ u) u ⟨hJ hu, sInf_le hu⟩)

/-- A bounded lattice homomorphism `e : BoundedLatticeHom L C` into a complete lattice `C` is
dense if every element of `C` is both a join of meets and a meet of joins of elements of
`Set.range e`. -/
def IsDenseCompletion {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) : Prop :=
  (∀ x : C, IsJoinOfMeets e x) ∧ (∀ x : C, IsMeetOfJoins e x)

/-- Definitional formula for `IsDenseCompletion`. -/
theorem isDenseCompletion_def {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) :
    IsDenseCompletion e = ((∀ x : C, IsJoinOfMeets e x) ∧ (∀ x : C, IsMeetOfJoins e x)) := rfl

/-- A bounded lattice homomorphism `e : BoundedLatticeHom L C` into a complete lattice `C` is
compact if `sInf (e '' S) ≤ sSup (e '' T)` implies `sInf (e '' S') ≤ sSup (e '' T')` for some
finite `S' ⊆ S` and `T' ⊆ T`. -/
def IsCompactCompletion {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) : Prop :=
  ∀ S T : Set L, sInf (e '' S) ≤ sSup (e '' T) →
    ∃ S' ⊆ S, S'.Finite ∧ ∃ T' ⊆ T, T'.Finite ∧ sInf (e '' S') ≤ sSup (e '' T')

/-- Definitional formula for `IsCompactCompletion`. -/
theorem isCompactCompletion_def {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) :
    IsCompactCompletion e =
      ∀ S T : Set L, sInf (e '' S) ≤ sSup (e '' T) →
        ∃ S' ⊆ S, S'.Finite ∧ ∃ T' ⊆ T, T'.Finite ∧ sInf (e '' S') ≤ sSup (e '' T') := rfl

private theorem map_finset_inf {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (F : Finset L) : e (F.inf id) = sInf (e '' (F : Set L)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.inf_insert, map_inf, ih, Finset.coe_insert, Set.image_insert_eq, sInf_insert]; rfl

private theorem map_finset_sup {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (G : Finset L) : e (G.sup id) = sSup (e '' (G : Set L)) := by
  classical
  induction G using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, map_sup, ih, Finset.coe_insert, Set.image_insert_eq, sSup_insert]; rfl

/-- Equivalence of `IsCompactCompletion e` with `Finset` meets and joins in `L` when `e` is
injective (`F.inf id ≤ G.sup id`). -/
theorem isCompactCompletion_iff_finset {L C : Type*} [Lattice L] [BoundedOrder L]
    [CompleteLattice C] {e : BoundedLatticeHom L C} (hinj : Function.Injective e) :
    IsCompactCompletion e ↔
      ∀ S T : Set L, sInf (e '' S) ≤ sSup (e '' T) →
        ∃ F G : Finset L, (F : Set L) ⊆ S ∧ (G : Set L) ⊆ T ∧ F.inf id ≤ G.sup id := by
  have hle : ∀ {a b : L}, e a ≤ e b ↔ a ≤ b := fun {a b} ↦ by
    rw [← inf_eq_left, ← map_inf, hinj.eq_iff, inf_eq_left]
  constructor
  · intro hcomp S T hST
    obtain ⟨S', hS', hS'fin, T', hT', hT'fin, hle'⟩ := hcomp S T hST
    refine ⟨hS'fin.toFinset, hT'fin.toFinset, ?_, ?_, hle.mp ?_⟩
    · simpa only [Set.Finite.coe_toFinset] using hS'
    · simpa only [Set.Finite.coe_toFinset] using hT'
    · rw [map_finset_inf, map_finset_sup, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact hle'
  · intro hfin S T hST
    obtain ⟨F, G, hFS, hGT, hFG⟩ := hfin S T hST
    refine ⟨(F : Set L), hFS, F.finite_toSet, (G : Set L), hGT, G.finite_toSet, ?_⟩
    rw [← map_finset_inf, ← map_finset_sup]; exact hle.mpr hFG

/-- A bounded lattice homomorphism `e : BoundedLatticeHom L C` into a complete lattice `C` is a
canonical completion of `L` if `e` is injective, dense, and compact. -/
def IsCanonicalCompletion {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) : Prop :=
  Function.Injective (e : L → C) ∧ IsDenseCompletion e ∧ IsCompactCompletion e

/-- Definitional formula for `IsCanonicalCompletion`. -/
theorem isCanonicalCompletion_def {L C : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) :
    IsCanonicalCompletion e =
      (Function.Injective (e : L → C) ∧ IsDenseCompletion e ∧ IsCompactCompletion e) := rfl

/-- Characterization of `IsCanonicalCompletion`. -/
@[grind =] theorem isCanonicalCompletion_iff {L C : Type*} [Lattice L] [BoundedOrder L]
    [CompleteLattice C] {e : BoundedLatticeHom L C} :
    IsCanonicalCompletion e ↔
      Function.Injective (e : L → C) ∧ IsDenseCompletion e ∧ IsCompactCompletion e := Iff.rfl

namespace IsCanonicalCompletion

section BoundedLattice

variable {L C C₁ C₂ : Type*} [Lattice L] [BoundedOrder L] [CompleteLattice C]
  [CompleteLattice C₁] [CompleteLattice C₂] {e : BoundedLatticeHom L C}
  {e₁ : BoundedLatticeHom L C₁} {e₂ : BoundedLatticeHom L C₂}

/-- Injectivity of a canonical completion embedding. -/
theorem injective (he : IsCanonicalCompletion e) : Function.Injective e := he.1
/-- Density of a canonical completion embedding. -/
theorem isDense (he : IsCanonicalCompletion e) : IsDenseCompletion e := he.2.1
/-- Compactness of a canonical completion embedding. -/
theorem isCompact (he : IsCanonicalCompletion e) : IsCompactCompletion e := he.2.2

/-- A canonical completion embedding reflects and preserves order: `e a ≤ e b ↔ a ≤ b`. -/
theorem le_iff (he : IsCanonicalCompletion e) {a b : L} : e a ≤ e b ↔ a ≤ b := by
  rw [← inf_eq_left, ← map_inf, he.injective.eq_iff, inf_eq_left]

/-- In any canonical completion `(e, C)`, `sInf (e '' S) ≤ sSup (e '' T)` holds iff there exist
finite `F ⊆ S` and `G ⊆ T` with `F.inf id ≤ G.sup id`. -/
theorem sInf_image_le_sSup_image_iff (he : IsCanonicalCompletion e) (S T : Set L) :
    sInf (e '' S) ≤ sSup (e '' T) ↔
      ∃ F G : Finset L, (F : Set L) ⊆ S ∧ (G : Set L) ⊆ T ∧ F.inf id ≤ G.sup id := by
  refine ⟨(isCompactCompletion_iff_finset he.injective).mp he.isCompact S T, ?_⟩
  rintro ⟨F, G, hFS, hGT, hFG⟩
  refine (sInf_le_sInf (Set.image_mono hFS)).trans ?_; rw [← map_finset_inf]
  exact (he.le_iff.mpr hFG).trans (by rw [map_finset_sup]; exact sSup_le_sSup (Set.image_mono hGT))

/-- Two canonical completions `(e₁, C₁)` and `(e₂, C₂)` of `L` satisfy the exact same inequality
theory between meets and joins of subsets of `L`. -/
theorem sInf_le_sSup_iff_sInf_le_sSup (he₁ : IsCanonicalCompletion e₁)
    (he₂ : IsCanonicalCompletion e₂) (S T : Set L) :
    sInf (e₁ '' S) ≤ sSup (e₁ '' T) ↔ sInf (e₂ '' S) ≤ sSup (e₂ '' T) := by
  rw [he₁.sInf_image_le_sSup_image_iff, he₂.sInf_image_le_sSup_image_iff]

/-- Two canonical completions satisfy `sInf (e₁ '' S) ≤ e₁ a ↔ sInf (e₂ '' S) ≤ e₂ a`. -/
theorem sInf_image_le_emb_iff (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂)
    (S : Set L) (a : L) : sInf (e₁ '' S) ≤ e₁ a ↔ sInf (e₂ '' S) ≤ e₂ a := by
  have h1 : e₁ a = sSup (e₁ '' ({a} : Set L)) := by simp
  have h2 : e₂ a = sSup (e₂ '' ({a} : Set L)) := by simp
  rw [h1, h2]; exact he₁.sInf_le_sSup_iff_sInf_le_sSup he₂ S {a}

/-- Two canonical completions satisfy `sInf (e₁ '' S₁) ≤ sInf (e₁ '' S₂)` iff
`sInf (e₂ '' S₁) ≤ sInf (e₂ '' S₂)`. -/
theorem sInf_image_le_sInf_image_iff (he₁ : IsCanonicalCompletion e₁)
    (he₂ : IsCanonicalCompletion e₂) (S₁ S₂ : Set L) :
    sInf (e₁ '' S₁) ≤ sInf (e₁ '' S₂) ↔ sInf (e₂ '' S₁) ≤ sInf (e₂ '' S₂) := by
  simp only [le_sInf_iff, Set.forall_mem_image, he₁.sInf_image_le_emb_iff he₂ S₁]

private theorem map_sup_open_iff (he₁ : IsCanonicalCompletion e₁)
    (he₂ : IsCanonicalCompletion e₂) (x : C₁) (T : Set L) :
    (⨆ (S : Set L) (_ : sInf (e₁ '' S) ≤ x), sInf (e₂ '' S)) ≤ sSup (e₂ '' T) ↔
      x ≤ sSup (e₁ '' T) := by
  rw [iSup₂_le_iff]; simp only [← he₁.sInf_le_sSup_iff_sInf_le_sSup he₂ _ T]
  refine ⟨fun h ↦ ?_, fun h _ hS ↦ hS.trans h⟩
  conv_lhs => rw [(he₁.isDense.1 x).eq_biSup_closedElements]
  refine iSup₂_le ?_; rintro _ ⟨⟨S, rfl⟩, hSx⟩; exact h S hSx

private theorem closed_le_map_sup_iff (he₁ : IsCanonicalCompletion e₁)
    (he₂ : IsCanonicalCompletion e₂) (x : C₁) (S : Set L) :
    sInf (e₂ '' S) ≤ (⨆ (R : Set L) (_ : sInf (e₁ '' R) ≤ x), sInf (e₂ '' R)) ↔
      sInf (e₁ '' S) ≤ x := by
  refine ⟨fun h ↦ ?_, fun h ↦
    le_iSup₂ (f := fun (R : Set L) (_ : sInf (e₁ '' R) ≤ x) ↦ sInf (e₂ '' R)) S h⟩
  conv_rhs => rw [(he₁.isDense.2 x).eq_biInf_openElements]
  refine le_iInf₂ ?_; rintro _ ⟨⟨T, rfl⟩, hxT⟩
  exact (he₁.sInf_le_sSup_iff_sInf_le_sSup he₂ S T).mpr
    (h.trans ((map_sup_open_iff he₁ he₂ x T).mpr hxT))

/-- Canonical order isomorphism `C₁ ≃o C₂` between any two canonical completions `(e₁, C₁)` and
`(e₂, C₂)` of a bounded lattice `L`, commuting with the embeddings. -/
noncomputable def orderIso (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂) :
    C₁ ≃o C₂ where
  toFun x := ⨆ (S : Set L) (_ : sInf (e₁ '' S) ≤ x), sInf (e₂ '' S)
  invFun y := ⨆ (S : Set L) (_ : sInf (e₂ '' S) ≤ y), sInf (e₁ '' S)
  left_inv x := by
    simp only [closed_le_map_sup_iff he₁ he₂ x]
    conv_rhs => rw [(he₁.isDense.1 x).eq_biSup_closedElements]
    refine le_antisymm (iSup₂_le fun S hS ↦ le_iSup₂
      (f := fun (k : C₁) (_ : k ∈ closedElements e₁ ∧ k ≤ x) ↦ k) (sInf (e₁ '' S)) ⟨⟨S, rfl⟩, hS⟩)
      (iSup₂_le ?_)
    rintro _ ⟨⟨S, rfl⟩, hSx⟩
    exact le_iSup₂ (f := fun (R : Set L) (_ : sInf (e₁ '' R) ≤ x) ↦ sInf (e₁ '' R)) S hSx
  right_inv y := by
    simp only [closed_le_map_sup_iff he₂ he₁ y]
    conv_rhs => rw [(he₂.isDense.1 y).eq_biSup_closedElements]
    refine le_antisymm (iSup₂_le fun S hS ↦ le_iSup₂
      (f := fun (k : C₂) (_ : k ∈ closedElements e₂ ∧ k ≤ y) ↦ k) (sInf (e₂ '' S)) ⟨⟨S, rfl⟩, hS⟩)
      (iSup₂_le ?_)
    rintro _ ⟨⟨S, rfl⟩, hSy⟩
    exact le_iSup₂ (f := fun (R : Set L) (_ : sInf (e₂ '' R) ≤ y) ↦ sInf (e₂ '' R)) S hSy
  map_rel_iff' := @fun x₁ x₂ ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ iSup₂_le fun S hS ↦
      le_iSup₂ (f := fun (R : Set L) (_ : sInf (e₁ '' R) ≤ x₂) ↦ sInf (e₂ '' R)) S (hS.trans h)⟩
    conv_lhs => rw [(he₁.isDense.1 x₁).eq_biSup_closedElements]
    refine iSup₂_le ?_; rintro _ ⟨⟨S, rfl⟩, hSx₁⟩
    refine (closed_le_map_sup_iff he₁ he₂ x₂ S).mp ?_
    exact (le_iSup₂ (f := fun (R : Set L) (_ : sInf (e₁ '' R) ≤ x₁) ↦ sInf (e₂ '' R)) S
      hSx₁).trans h

/-- Pointwise formula for `IsCanonicalCompletion.orderIso`. -/
theorem orderIso_apply (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂)
    (x : C₁) : he₁.orderIso he₂ x = ⨆ (S : Set L) (_ : sInf (e₁ '' S) ≤ x), sInf (e₂ '' S) := rfl

/-- `IsCanonicalCompletion.orderIso` maps `sInf (e₁ '' S)` to `sInf (e₂ '' S)`. -/
theorem orderIso_sInf_image (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂)
    (S : Set L) : he₁.orderIso he₂ (sInf (e₁ '' S)) = sInf (e₂ '' S) := by
  rw [orderIso_apply]
  exact le_antisymm (iSup₂_le fun R hR ↦ (he₁.sInf_image_le_sInf_image_iff he₂ R S).mp hR)
    (le_iSup₂ (f := fun (R : Set L) (_ : sInf (e₁ '' R) ≤ sInf (e₁ '' S)) ↦ sInf (e₂ '' R)) S
      le_rfl)

/-- `IsCanonicalCompletion.orderIso` commutes with the canonical completion embeddings. -/
@[simp, grind =] theorem orderIso_apply_emb (he₁ : IsCanonicalCompletion e₁)
    (he₂ : IsCanonicalCompletion e₂) (a : L) : he₁.orderIso he₂ (e₁ a) = e₂ a := by
  have h1 : e₁ a = sInf (e₁ '' ({a} : Set L)) := by simp
  have h2 : e₂ a = sInf (e₂ '' ({a} : Set L)) := by simp
  rw [h1, h2, he₁.orderIso_sInf_image he₂]

/-- Inverse of `IsCanonicalCompletion.orderIso` is the symmetric `orderIso`. -/
@[simp] theorem orderIso_symm (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂) :
    (he₁.orderIso he₂).symm = he₂.orderIso he₁ := rfl

/-- Any order isomorphism `θ : C₁ ≃o C₂` commuting with `e₁` and `e₂` equals `he₁.orderIso he₂`.
-/
theorem orderIso_unique (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂)
    (θ : C₁ ≃o C₂) (hθ : ∀ a : L, θ (e₁ a) = e₂ a) : θ = he₁.orderIso he₂ := by
  ext x
  have hθ_sInf : ∀ S : Set L, θ (sInf (e₁ '' S)) = sInf (e₂ '' S) := fun S ↦ by
    rw [θ.map_sInf, iInf_image]; simp only [hθ, sInf_image]
  conv_lhs => rw [(he₁.isDense.1 x).eq_biSup_closedElements]
  rw [θ.map_iSup]; simp only [θ.map_iSup]; rw [orderIso_apply]
  refine le_antisymm (iSup₂_le ?_) (iSup₂_le fun S hS ↦ ?_)
  · rintro _ ⟨⟨S, rfl⟩, hSx⟩; rw [hθ_sInf S]
    exact le_iSup₂ (f := fun (R : Set L) (_ : sInf (e₁ '' R) ≤ x) ↦ sInf (e₂ '' R)) S hSx
  · rw [← hθ_sInf S]
    exact le_iSup₂ (f := fun (k : C₁) (_ : k ∈ closedElements e₁ ∧ k ≤ x) ↦ θ k)
      (sInf (e₁ '' S)) ⟨⟨S, rfl⟩, hS⟩

/-- Existence and uniqueness of an order isomorphism commuting with any two canonical completions
of a bounded lattice `L`. -/
theorem existsUnique_orderIso (he₁ : IsCanonicalCompletion e₁) (he₂ : IsCanonicalCompletion e₂) :
    ∃! θ : C₁ ≃o C₂, ∀ a : L, θ (e₁ a) = e₂ a :=
  ⟨he₁.orderIso he₂, he₁.orderIso_apply_emb he₂, fun θ hθ ↦ he₁.orderIso_unique he₂ θ hθ⟩

end BoundedLattice

end IsCanonicalCompletion

/-- The $\sigma$-extension $x^{'^\sigma} = \bigwedge \{\bigvee \{e(a') : k \le e(a)\} : k \le x
\text{ and } k \in \mathcal{K}\}$ of orthocomplementation along `e : BoundedLatticeHom L C`. -/
def sigmaCompl {L C : Type*} [Ortholattice L] [CompleteLattice C] (e : BoundedLatticeHom L C)
    (x : C) : C :=
  sInf {y : C | ∃ k ∈ closedElements e, k ≤ x ∧ y = sSup {z : C | ∃ a : L, k ≤ e a ∧ z = e aᶜ}}

/-- Definitional formula for `sigmaCompl`. -/
theorem sigmaCompl_def {L C : Type*} [Ortholattice L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (x : C) :
    sigmaCompl e x =
      sInf {y : C | ∃ k ∈ closedElements e, k ≤ x ∧ y = sSup {z : C | ∃ a : L, k ≤ e a ∧ z = e aᶜ}}
    := rfl

/-- Indexed inf-sup representation of `sigmaCompl`. -/
theorem sigmaCompl_eq_biInf {L C : Type*} [Ortholattice L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (x : C) :
    sigmaCompl e x =
      ⨅ (k : C) (_ : k ∈ closedElements e ∧ k ≤ x), ⨆ (a : L) (_ : k ≤ e a), e aᶜ := by
  have hinner : ∀ k : C, sSup {z : C | ∃ a : L, k ≤ e a ∧ z = e aᶜ} =
      ⨆ (a : L) (_ : k ≤ e a), e aᶜ := fun k ↦ by
    refine le_antisymm (sSup_le ?_) (iSup₂_le fun a ha ↦ le_sSup ⟨a, ha, rfl⟩)
    rintro _ ⟨a, ha, rfl⟩; exact le_iSup₂ (f := fun (a : L) (_ : k ≤ e a) ↦ e aᶜ) a ha
  refine le_antisymm (le_iInf₂ ?_) (le_sInf ?_)
  · rintro k ⟨hk, hkx⟩; rw [← hinner k]; exact sInf_le ⟨k, hk, hkx, rfl⟩
  · rintro _ ⟨k, hk, hkx, rfl⟩; rw [hinner k]
    exact iInf₂_le (f := fun (k : C) (_ : k ∈ closedElements e ∧ k ≤ x) ↦
      ⨆ (a : L) (_ : k ≤ e a), e aᶜ) k ⟨hk, hkx⟩

/-- `sigmaCompl e` reverses order on `C`. -/
theorem sigmaCompl_anti {L C : Type*} [Ortholattice L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) : Antitone (sigmaCompl e) := fun _ _ hx ↦ by
  simp only [sigmaCompl_eq_biInf]
  exact le_iInf₂ fun k ⟨hk, hkx⟩ ↦ iInf₂_le (f := fun (k : C) (_ : k ∈ closedElements e ∧ k ≤ _) ↦
    ⨆ (a : L) (_ : k ≤ e a), e aᶜ) k ⟨hk, hkx.trans hx⟩

/-- On elements in the image of an order-reflecting `BoundedLatticeHom`, `sigmaCompl e` extends
orthocomplementation. -/
theorem sigmaCompl_emb {L C : Type*} [Ortholattice L] [CompleteLattice C]
    {e : BoundedLatticeHom L C} (he_le : ∀ {a b : L}, e a ≤ e b ↔ a ≤ b) (a : L) :
    sigmaCompl e (e a) = e aᶜ := by
  rw [sigmaCompl_eq_biInf]
  refine le_antisymm ?_ (le_iInf₂ fun _ ⟨_, hka⟩ ↦
    le_iSup₂ (f := fun (b : L) (_ : _ ≤ e b) ↦ e bᶜ) a hka)
  refine (iInf₂_le (f := fun (k : C) (_ : k ∈ closedElements e ∧ k ≤ e a) ↦
      ⨆ (b : L) (_ : k ≤ e b), e bᶜ) (e a) ⟨emb_mem_closedElements e a, le_rfl⟩).trans ?_
  exact iSup₂_le fun b hb ↦ OrderHomClass.mono e (Ortholattice.compl_anti (he_le.mp hb))

/-- The $\sigma$-extension $\exists^\sigma x = \bigvee \{\bigwedge \{e(\exists a) : k \le e(a)\} :
k \le x \text{ and } k \in \mathcal{K}\}$ of a quantifier along `e : BoundedLatticeHom L C`. -/
def sigmaQuant {L C : Type*} [MonadicOrtholattice L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (x : C) : C :=
  sSup {y : C |
    ∃ k ∈ closedElements e, k ≤ x ∧ y = sInf {z : C | ∃ a : L, k ≤ e a ∧ z = e (quant a)}}

/-- Definitional formula for `sigmaQuant`. -/
theorem sigmaQuant_def {L C : Type*} [MonadicOrtholattice L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (x : C) :
    sigmaQuant e x = sSup {y : C |
      ∃ k ∈ closedElements e, k ≤ x ∧ y = sInf {z : C | ∃ a : L, k ≤ e a ∧ z = e (quant a)}} := rfl

/-- Indexed sup-inf representation of `sigmaQuant`. -/
theorem sigmaQuant_eq_biSup {L C : Type*} [MonadicOrtholattice L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) (x : C) :
    sigmaQuant e x =
      ⨆ (k : C) (_ : k ∈ closedElements e ∧ k ≤ x), ⨅ (a : L) (_ : k ≤ e a), e (quant a) := by
  have hinner : ∀ k : C, sInf {z : C | ∃ a : L, k ≤ e a ∧ z = e (quant a)} =
      ⨅ (a : L) (_ : k ≤ e a), e (quant a) := fun k ↦ by
    refine le_antisymm (le_iInf₂ fun a ha ↦ sInf_le ⟨a, ha, rfl⟩) (le_sInf ?_)
    rintro _ ⟨a, ha, rfl⟩; exact iInf₂_le (f := fun (a : L) (_ : k ≤ e a) ↦ e (quant a)) a ha
  refine le_antisymm (sSup_le ?_) (iSup₂_le ?_)
  · rintro _ ⟨k, hk, hkx, rfl⟩; rw [hinner k]
    exact le_iSup₂ (f := fun (k : C) (_ : k ∈ closedElements e ∧ k ≤ x) ↦
      ⨅ (a : L) (_ : k ≤ e a), e (quant a)) k ⟨hk, hkx⟩
  · rintro k ⟨hk, hkx⟩; rw [← hinner k]; exact le_sSup ⟨k, hk, hkx, rfl⟩

/-- `sigmaQuant e` preserves order on `C`. -/
theorem sigmaQuant_mono {L C : Type*} [MonadicOrtholattice L] [CompleteLattice C]
    (e : BoundedLatticeHom L C) : Monotone (sigmaQuant e) := fun _ _ hx ↦ by
  simp only [sigmaQuant_eq_biSup]
  exact iSup₂_le fun k ⟨hk, hkx⟩ ↦ le_iSup₂ (f := fun (k : C) (_ : k ∈ closedElements e ∧ k ≤ _) ↦
    ⨅ (a : L) (_ : k ≤ e a), e (quant a)) k ⟨hk, hkx.trans hx⟩

/-- On `k₀ ∈ closedElements e`, `sigmaQuant e k₀` equals `⨅ (a : L) (_ : k₀ ≤ e a), e (quant a)`.
-/
theorem sigmaQuant_of_mem_closedElements {L C : Type*} [MonadicOrtholattice L] [CompleteLattice C]
    {e : BoundedLatticeHom L C} {k₀ : C} (hk₀ : k₀ ∈ closedElements e) :
    sigmaQuant e k₀ = ⨅ (a : L) (_ : k₀ ≤ e a), e (quant a) := by
  rw [sigmaQuant_eq_biSup]
  refine le_antisymm (iSup₂_le fun k ⟨_, hkk₀⟩ ↦ le_iInf₂ fun a hak₀ ↦
    iInf₂_le (f := fun (b : L) (_ : k ≤ e b) ↦ e (quant b)) a (hkk₀.trans hak₀)) ?_
  exact le_iSup₂ (f := fun (k : C) (_ : k ∈ closedElements e ∧ k ≤ k₀) ↦
    ⨅ (a : L) (_ : k ≤ e a), e (quant a)) k₀ ⟨hk₀, le_rfl⟩

/-- On elements in the image of an order-reflecting `BoundedLatticeHom`, `sigmaQuant e` extends
`quant`. -/
theorem sigmaQuant_emb {L C : Type*} [MonadicOrtholattice L] [CompleteLattice C]
    {e : BoundedLatticeHom L C} (he_le : ∀ {a b : L}, e a ≤ e b ↔ a ≤ b) (a : L) :
    sigmaQuant e (e a) = e (quant a) := by
  rw [sigmaQuant_of_mem_closedElements (emb_mem_closedElements e a)]
  exact le_antisymm (iInf₂_le (f := fun (b : L) (_ : e a ≤ e b) ↦ e (quant b)) a le_rfl)
    (le_iInf₂ fun _ hab ↦ OrderHomClass.mono e (quant_mono (he_le.mp hab)))

/-! ### Goldblatt canonical extension of an ortholattice and non-surjectivity on `Set ℕ` -/

section GoldblattCanonicalExtension

variable {L : Type*} [Ortholattice L]

/-- Underlying set of `sInf (goldblattEmb '' S)` is `{x : ProperFilter L | S ⊆ (x : Set L)}`. -/
theorem coe_sInf_image_goldblattEmb (S : Set L) :
    ((sInf (goldblattEmb.toBoundedLatticeHom '' S) : BiorthClosed (ProperFilter L)) :
      Set (ProperFilter L)) = {x : ProperFilter L | S ⊆ (x : Set L)} := by
  ext x
  simp only [SetLike.mem_coe, BiorthClosed.mem_sInf_iff, Set.forall_mem_image,
    OrtholatticeHom.toBoundedLatticeHom_apply, mem_goldblattEmb_iff, Set.mem_ofPred_eq,
    Set.subset_def]

/-- The filter cone $K_x = \{y \in \mathcal{F}(L) \mid x \le y\} = \bigwedge h[x]$. -/
def filterCone (x : ProperFilter L) : BiorthClosed (ProperFilter L) :=
  sInf (goldblattEmb.toBoundedLatticeHom '' (x : Set L))

/-- Definitional formula for `filterCone`. -/
theorem filterCone_def (x : ProperFilter L) :
    filterCone x = sInf (goldblattEmb.toBoundedLatticeHom '' (x : Set L)) := rfl

/-- Underlying set of `filterCone x` is `{y : ProperFilter L | x ≤ y}`. -/
@[simp, grind =] theorem coe_filterCone (x : ProperFilter L) :
    ((filterCone x : BiorthClosed (ProperFilter L)) : Set (ProperFilter L)) =
      {y : ProperFilter L | x ≤ y} := by rw [filterCone_def, coe_sInf_image_goldblattEmb]; rfl

/-- Membership in `filterCone x` is `x ≤ y`. -/
@[simp, grind =] theorem mem_filterCone_iff {x y : ProperFilter L} : y ∈ filterCone x ↔ x ≤ y := by
  rw [← SetLike.mem_coe, coe_filterCone, Set.mem_ofPred_eq]

/-- Every filter `x` belongs to its own cone `filterCone x`. -/
theorem self_mem_filterCone (x : ProperFilter L) : x ∈ filterCone x := mem_filterCone_iff.mpr le_rfl

/-- Every `filterCone x` is nonempty (`filterCone x ≠ ⊥`). -/
theorem filterCone_ne_bot (x : ProperFilter L) : filterCone x ≠ ⊥ := fun h ↦
  BiorthClosed.notMem_bot x (h ▸ self_mem_filterCone x)

/-- Every `filterCone x` belongs to `closedElements goldblattEmb.toBoundedLatticeHom`. -/
theorem filterCone_mem_closedElements (x : ProperFilter L) :
    filterCone x ∈ closedElements (goldblattEmb (L := L)).toBoundedLatticeHom := ⟨(x : Set L), rfl⟩

/-- `filterCone` reverses order: `filterCone x ≤ filterCone y ↔ y ≤ x`. -/
@[grind =] theorem filterCone_le_filterCone_iff {x y : ProperFilter L} :
    filterCone x ≤ filterCone y ↔ y ≤ x :=
  ⟨fun h ↦ mem_filterCone_iff.mp (h (self_mem_filterCone x)),
    fun hyx _ hz ↦ mem_filterCone_iff.mpr (hyx.trans (mem_filterCone_iff.mp hz))⟩

/-- Injectivity (uniqueness of the generating filter `x`) for `filterCone`. -/
theorem filterCone_injective : Function.Injective (filterCone (L := L)) :=
  fun _ _ h ↦ le_antisymm (filterCone_le_filterCone_iff.mp h.ge)
    (filterCone_le_filterCone_iff.mp h.le)

/-- `filterCone x ≤ goldblattEmb a` holds if and only if `a ∈ x`. -/
@[grind =] theorem filterCone_le_goldblattEmb_iff {x : ProperFilter L} {a : L} :
    filterCone x ≤ goldblattEmb a ↔ a ∈ x := by
  rw [← BiorthClosed.coe_le_coe]
  exact ⟨fun h ↦ mem_goldblattEmb_iff.mp (h (self_mem_filterCone x)),
    fun hax _ hy ↦ mem_goldblattEmb_iff.mpr ((mem_filterCone_iff.mp hy) hax)⟩

/-- `filterCone x ≤ A` holds for `A : BiorthClosed (ProperFilter L)` iff `x ∈ A`. -/
@[simp, grind =] theorem filterCone_le_iff {x : ProperFilter L}
    {A : BiorthClosed (ProperFilter L)} : filterCone x ≤ A ↔ x ∈ A := by
  rw [← BiorthClosed.coe_le_coe]
  exact ⟨fun h ↦ h (self_mem_filterCone x),
    fun hx _ hy ↦ A.mem_of_le hx (mem_filterCone_iff.mp hy)⟩

/-- Dichotomy for `sInf (goldblattEmb '' S)`: proper filter cone vs `⊥`. -/
theorem sInf_image_goldblattEmb_eq (S : Set L) :
    (∃ hprop : (pfilterGen S).IsProper,
      sInf (goldblattEmb.toBoundedLatticeHom '' S) =
        filterCone (ProperFilter.mk (pfilterGen S) hprop)) ∨
    (¬ (pfilterGen S).IsProper ∧ sInf (goldblattEmb.toBoundedLatticeHom '' S) = ⊥) := by
  by_cases hprop : (pfilterGen S).IsProper
  · refine Or.inl ⟨hprop, SetLike.coe_injective ?_⟩
    rw [coe_sInf_image_goldblattEmb, coe_filterCone]; ext y; simp only [Set.mem_ofPred_eq]
    exact ⟨fun hS ↦ pfilterGen_le_iff.mpr hS, fun hle ↦ pfilterGen_le_iff.mp hle⟩
  · refine Or.inr ⟨hprop, SetLike.coe_injective ?_⟩
    rw [coe_sInf_image_goldblattEmb, BiorthClosed.coe_bot]
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hprop ?_
    exact Order.PFilter.isProper_iff_bot_notMem.mpr fun hbot ↦
      y.bot_notMem ((pfilterGen_le_iff.mpr hy) hbot)

/-- Exact characterization of the closed elements $\mathcal{K}$ of Goldblatt's completion:
$\mathcal{K} = \{\bot\} \cup \{K_x \mid x \in \mathcal{F}(L)\}$. -/
theorem closedElements_goldblattEmb :
    closedElements (goldblattEmb (L := L)).toBoundedLatticeHom =
      insert ⊥ (Set.range (filterCone (L := L))) := by
  ext K; simp only [mem_closedElements_iff, Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro ⟨S, rfl⟩
    rcases sInf_image_goldblattEmb_eq S with ⟨hprop, hcone⟩ | ⟨_, hbot⟩
    · exact Or.inr ⟨ProperFilter.mk (pfilterGen S) hprop, hcone.symm⟩
    · exact Or.inl hbot
  · rintro (rfl | ⟨x, rfl⟩)
    · exact ⟨{⊥}, by simp⟩
    · exact ⟨(x : Set L), rfl⟩

/-- Every nonempty closed element of Goldblatt's completion equals `filterCone x` for a unique
proper filter `x`. -/
theorem existsUnique_filterCone_of_mem_closedElements {K : BiorthClosed (ProperFilter L)}
    (hK : K ∈ closedElements (goldblattEmb (L := L)).toBoundedLatticeHom) (hne : K ≠ ⊥) :
    ∃! x : ProperFilter L, K = filterCone x := by
  rw [closedElements_goldblattEmb, Set.mem_insert_iff] at hK
  rcases hK with rfl | ⟨x, rfl⟩
  · exact (hne rfl).elim
  · exact ⟨x, rfl, fun _ hy ↦ (filterCone_injective hy).symm⟩

/-- Every `A : BiorthClosed (ProperFilter L)` equals `⋃ x ∈ A, (filterCone x : Set _)`. -/
theorem iUnion_coe_filterCone_mem_eq (A : BiorthClosed (ProperFilter L)) :
    (⋃ x ∈ A, ((filterCone x : BiorthClosed (ProperFilter L)) : Set (ProperFilter L))) =
      (A : Set (ProperFilter L)) := by
  ext y; simp only [Set.mem_iUnion, SetLike.mem_coe, mem_filterCone_iff]
  exact ⟨fun ⟨_, hx, hxy⟩ ↦ A.mem_of_le hx hxy, fun hy ↦ ⟨y, hy, le_rfl⟩⟩

/-- Supremum representation `A = ⨆ x ∈ A, filterCone x` in $\mathcal{B}(\mathcal{F}(L), \perp)$. -/
theorem eq_biSup_mem_filterCone (A : BiorthClosed (ProperFilter L)) :
    A = ⨆ x ∈ A, filterCone x := by
  apply SetLike.coe_injective
  simp only [BiorthClosed.coe_iSup, biorthSet_iUnion_biorthSet]
  rw [iUnion_coe_filterCone_mem_eq A, A.biorthSet_coe]

/-- Generalized De Morgan representation of joins of images in $\mathcal{B}(\mathcal{F}(L), \perp)$.
-/
theorem sSup_image_goldblattEmb_eq_compl_sInf (T : Set L) :
    sSup (goldblattEmb.toBoundedLatticeHom '' T) =
      (sInf (goldblattEmb.toBoundedLatticeHom '' (Compl.compl '' T)))ᶜ := by
  apply Ortholattice.compl_injective
  rw [Ortholattice.compl_compl, compl_sSup_image, Set.image_image, Set.image_image]
  congr 1; ext x
  simp only [Set.mem_image, OrtholatticeHom.toBoundedLatticeHom_apply, ← goldblattEmb.map_compl]

private def idealGenCarrier (T : Set L) : Set L :=
  {a : L | ∃ G : Finset L, (G : Set L) ⊆ T ∧ a ≤ G.sup id}

private theorem mem_pfilterGen_compl_image_iff {T : Set L} {c : L} :
    c ∈ pfilterGen (Compl.compl '' T) ↔ cᶜ ∈ idealGenCarrier T := by
  rw [mem_pfilterGen_iff]; unfold idealGenCarrier; simp only [Set.mem_ofPred_eq]
  classical
  have hcompl_inf : ∀ F : Finset L, (F.inf id)ᶜ = (F.image Compl.compl).sup id := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => simp
    | insert d s _ ih =>
      rw [Finset.inf_insert, Ortholattice.compl_inf, ih, Finset.image_insert, Finset.sup_insert]
      rfl
  have hinf_compl : ∀ G : Finset L, (G.image Compl.compl).inf id = (G.sup id)ᶜ := fun G ↦ by
    induction G using Finset.induction_on with
    | empty => simp
    | insert t s _ ih =>
      rw [Finset.image_insert, Finset.inf_insert, ih, Finset.sup_insert, Ortholattice.compl_sup]
      rfl
  constructor
  · rintro ⟨F, hFT, hFc⟩
    refine ⟨F.image Compl.compl, fun b hb ↦ ?_,
      (Ortholattice.compl_anti hFc).trans_eq (hcompl_inf F)⟩
    obtain ⟨d, hdF, rfl⟩ := Finset.mem_image.mp hb; obtain ⟨t, htT, rfl⟩ := hFT hdF
    simpa only [Ortholattice.compl_compl] using htT
  · rintro ⟨G, hGT, hcG⟩
    refine ⟨G.image Compl.compl, fun d hd ↦ ?_, ?_⟩
    · obtain ⟨t, htG, rfl⟩ := Finset.mem_image.mp hd; exact ⟨t, hGT htG, rfl⟩
    · rw [hinf_compl]; exact Ortholattice.compl_le_iff_compl_le.mp hcG

/-- Goldblatt's ortholattice embedding $h : L \to \mathcal{B}(\mathcal{F}(L), \perp)$ is a
canonical completion of `L` (injective, dense, and compact). -/
theorem isCanonicalCompletion_goldblattEmb :
    IsCanonicalCompletion (goldblattEmb (L := L)).toBoundedLatticeHom := by
  refine ⟨goldblattEmb_injective, ⟨?_, ?_⟩, ?_⟩
  · intro A; rw [isJoinOfMeets_iff_subset_closedElements]
    refine ⟨filterCone '' (A : Set (ProperFilter L)), fun _ ⟨x, _, hx⟩ ↦
      hx ▸ filterCone_mem_closedElements x, by rw [sSup_image]; exact eq_biSup_mem_filterCone A⟩
  · intro A; rw [isMeetOfJoins_iff_subset_openElements]
    refine ⟨(fun x : ProperFilter L ↦ (filterCone x)ᶜ) ''
        ((Aᶜ : BiorthClosed (ProperFilter L)) : Set (ProperFilter L)), ?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩; refine ⟨Compl.compl '' (x : Set L), ?_⟩; dsimp only
      rw [filterCone_def, compl_sInf_image, Set.image_image, Set.image_image]
      congr 1; ext Y
      simp only [Set.mem_image, OrtholatticeHom.toBoundedLatticeHom_apply, ← goldblattEmb.map_compl]
    · apply Ortholattice.compl_injective; rw [compl_sInf, iSup_image]
      conv_lhs => rw [eq_biSup_mem_filterCone Aᶜ]
      simp only [SetLike.mem_coe, Ortholattice.compl_compl]
  · rw [isCompactCompletion_iff_finset goldblattEmb_injective]; intro S T hST
    by_cases hS : (pfilterGen S).IsProper
    · by_cases hT : (pfilterGen (Compl.compl '' T)).IsProper
      · let x : ProperFilter L := ProperFilter.mk (pfilterGen S) hS
        let z : ProperFilter L := ProperFilter.mk (pfilterGen (Compl.compl '' T)) hT
        have hxS : x ∈ sInf (goldblattEmb.toBoundedLatticeHom '' S) := by
          rw [← SetLike.mem_coe, coe_sInf_image_goldblattEmb]; exact subset_pfilterGen S
        have hzT : z ∈ sInf (goldblattEmb.toBoundedLatticeHom '' (Compl.compl '' T)) := by
          rw [← SetLike.mem_coe, coe_sInf_image_goldblattEmb]
          exact subset_pfilterGen (Compl.compl '' T)
        have hxsup : x ∈ sSup (goldblattEmb.toBoundedLatticeHom '' T) := hST hxS
        rw [sSup_image_goldblattEmb_eq_compl_sInf, BiorthClosed.mem_compl_iff] at hxsup
        obtain ⟨b, hb_x, hbc_z⟩ := ProperFilter.orth_iff_exists.mp (orth_symm (hxsup z hzT))
        obtain ⟨F, hFS, hFb⟩ := mem_pfilterGen_iff.mp hb_x
        obtain ⟨G, hGT, hbG⟩ := mem_pfilterGen_compl_image_iff.mp hbc_z
        rw [Ortholattice.compl_compl] at hbG
        exact ⟨F, G, hFS, hGT, hFb.trans hbG⟩
      · rw [Order.PFilter.isProper_iff_bot_notMem, not_not, mem_pfilterGen_compl_image_iff] at hT
        obtain ⟨G, hGT, htopG⟩ := hT; rw [Ortholattice.compl_bot] at htopG
        exact ⟨∅, G, by simp, hGT, le_top.trans htopG⟩
    · rw [Order.PFilter.isProper_iff_bot_notMem, not_not, mem_pfilterGen_iff] at hS
      obtain ⟨F, hFS, hFbot⟩ := hS; exact ⟨F, ∅, hFS, by simp, hFbot.trans bot_le⟩

/-- On a closed element `K`, `Kᶜ = ⨆ (a : L) (_ : K ≤ goldblattEmb a), goldblattEmb aᶜ`. -/
theorem compl_closedElement_goldblattEmb {K : BiorthClosed (ProperFilter L)}
    (hK : K ∈ closedElements (goldblattEmb (L := L)).toBoundedLatticeHom) :
    Kᶜ = ⨆ (a : L) (_ : K ≤ goldblattEmb.toBoundedLatticeHom a),
      goldblattEmb.toBoundedLatticeHom aᶜ := by
  conv_lhs => rw [closedElements_eq_biInf hK, compl_iInf]
  simp only [compl_iInf, OrtholatticeHom.toBoundedLatticeHom_apply, ← goldblattEmb.map_compl]

/-- Orthocomplementation on $\mathcal{B}(\mathcal{F}(L), \perp)$ equals
`sigmaCompl goldblattEmb.toBoundedLatticeHom`. -/
theorem compl_eq_sigmaCompl_goldblattEmb (A : BiorthClosed (ProperFilter L)) :
    Aᶜ = sigmaCompl (goldblattEmb (L := L)).toBoundedLatticeHom A := by
  rw [sigmaCompl_eq_biInf]
  conv_lhs =>
    rw [(isCanonicalCompletion_goldblattEmb.isDense.1 A).eq_biSup_closedElements, compl_iSup]
  simp only [compl_iSup]
  refine le_antisymm (le_iInf₂ fun K hKA ↦ ?_) (le_iInf₂ fun K hKA ↦ ?_)
  · rw [← compl_closedElement_goldblattEmb hKA.1]
    exact iInf₂_le (f := fun (K : BiorthClosed (ProperFilter L))
      (_ : K ∈ closedElements (goldblattEmb (L := L)).toBoundedLatticeHom ∧ K ≤ A) ↦ Kᶜ) K hKA
  · rw [compl_closedElement_goldblattEmb hKA.1]
    exact iInf₂_le (f := fun (K : BiorthClosed (ProperFilter L))
      (_ : K ∈ closedElements (goldblattEmb (L := L)).toBoundedLatticeHom ∧ K ≤ A) ↦
        ⨆ (a : L) (_ : K ≤ goldblattEmb.toBoundedLatticeHom a),
          goldblattEmb.toBoundedLatticeHom aᶜ) K hKA

end GoldblattCanonicalExtension

/-! ### Counterexample to surjectivity of Goldblatt's embedding on a complete Boolean algebra -/

/-- The Fréchet cofinite filter on `Set ℕ` as a `ProperFilter (Set ℕ)`. -/
def cofiniteProperFilter : ProperFilter (Set ℕ) :=
  ProperFilter.ofSet {S : Set ℕ | Sᶜ.Finite} (by simp)
    (by change ¬ (∅ : Set ℕ)ᶜ.Finite; rw [Set.compl_empty]; exact Set.infinite_univ)
    (fun {S₁ S₂} h₁ h₂ ↦ by change (S₁ ∩ S₂)ᶜ.Finite; rw [Set.compl_inter]; exact h₁.union h₂)
    (fun {S₁ S₂} h₁₂ h₁ ↦ h₁.subset (Set.compl_subset_compl.mpr h₁₂))

/-- Membership in `cofiniteProperFilter` is finiteness of the set-theoretic complement. -/
@[simp, grind =] theorem mem_cofiniteProperFilter_iff {S : Set ℕ} :
    S ∈ cofiniteProperFilter ↔ Sᶜ.Finite := Iff.rfl

/-- Goldblatt's embedding on the complete Boolean algebra `Set ℕ` is not surjective. -/
theorem not_surjective_goldblattEmb_set_nat :
    ¬ Function.Surjective (goldblattEmb (L := Set ℕ)) := by
  intro hsurj; obtain ⟨S, hS⟩ := hsurj (filterCone cofiniteProperFilter)
  have hSc_fin : Sᶜ.Finite := by
    rw [← mem_cofiniteProperFilter_iff, ← filterCone_le_goldblattEmb_iff, ← hS]
  have hS_inf : S.Infinite := fun hS_fin ↦
    Set.infinite_univ (by rw [← S.union_compl_self]; exact hS_fin.union hSc_fin)
  obtain ⟨n, _⟩ := hS_inf.nonempty
  obtain ⟨m, hmS, hmn⟩ := (hS_inf.sdiff (Set.finite_singleton n)).nonempty
  have hne : S \ {n} ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨m, hmS, hmn⟩
  have hprinc_mem : ProperFilter.principal (L := Set ℕ) hne ∈ goldblattEmb S := by
    rw [mem_goldblattEmb_iff, ProperFilter.mem_principal_iff]; exact Set.sdiff_subset
  rw [hS, mem_filterCone_iff] at hprinc_mem
  have hmcofin : ({m}ᶜ : Set ℕ) ∈ cofiniteProperFilter := by
    rw [mem_cofiniteProperFilter_iff, compl_compl]; exact Set.finite_singleton m
  exact (ProperFilter.mem_principal_iff hne).mp (hprinc_mem hmcofin) ⟨hmS, hmn⟩ rfl


end Papers.arxiv_2406_06917

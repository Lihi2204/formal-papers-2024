module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio J. Calderón Martín and José M. Sánchez Delgado, "On the Structure of Graded Lie
Superalgebras", arXiv:2403.08494 (v1, 2024-03-13; DOI 10.1142/S0217732312501428),
https://arxiv.org/abs/2403.08494. Original paper copyright (c) 2012/2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2403.08494/README.md. -/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Algebra.Module.Submodule.Bilinear

/-!
# Group-Graded Lie Superalgebras, Symmetric Supports, and Graded Ideals

This module formalizes Section 1 of Antonio J. Calderón Martín and José M. Sánchez Delgado,
*On the Structure of Graded Lie Superalgebras* (`arXiv:2403.08494v1`,
`main.tex`), building on `PaperLib.Algebra.LieSuperalgebra.Basic`.

## Main declarations

- `Papers.arxiv_2403_08494.IsGroupGraded`: compatibility of an abelian group grading `𝔏`
  with the `ZMod 2`-grading `ℒ` (`\label{separa}`) and the superbracket.
- `Papers.arxiv_2403_08494.support`, `Papers.arxiv_2403_08494.paritySupport`: the
  `G`-support `Σ_G` and parity supports `Σ_G^{\bar 0}`, `Σ_G^{\bar 1}`.
- `Papers.arxiv_2403_08494.IsSymmetricSupport`: symmetry on parity supports
  (`g ∈ Σ_G^{\bar i} → g⁻¹ ∈ Σ_G^{\bar i}`).
- `Papers.arxiv_2403_08494.bracketSubmodule`,
  `Papers.arxiv_2403_08494.supportOneSubmodule`: submodule superbrackets `[A, B]` and
  `∑_{g ∈ Σ_G} [𝔏 g, 𝔏 g⁻¹]`.
- `Papers.arxiv_2403_08494.IsGradedIdeal`: graded ideals splitting across `G` and `ZMod 2`
  (`\label{idealpartio}`).
- `Papers.arxiv_2403_08494.IsGrSimple`: gr-simple graded Lie superalgebras.
- `Papers.arxiv_2403_08494.subGroupGrading`,
  `Papers.arxiv_2403_08494.decompositionSubGroupGrading`,
  `Papers.arxiv_2403_08494.isGroupGraded_subalgebra`: induced group-graded Lie superalgebra
  structure on graded ideals and graded subalgebras.

## Source correspondence

- `main.tex`, Section 1:
  `\label{separa}`, `\label{idealpartio}`, definition of `Σ_G`, `Σ_G^{\bar i}`, symmetric
  `G`-support, and gr-simplicity.
-/

@[expose] public section

namespace Papers.arxiv_2403_08494

open Superalgebra

/-! ### Compatibility of abelian group gradings with Lie superalgebras -/

section GroupPieceDisjoint

variable {R L G : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) (𝔏 : G → Submodule R L)
variable [DirectSum.Decomposition ℒ]

/-- The even and odd components `𝔏 g ⊓ ℒ 0` and `𝔏 g ⊓ ℒ 1` are disjoint. -/
theorem IsGroupGraded.piece_disjoint (g : G) : Disjoint (𝔏 g ⊓ ℒ 0) (𝔏 g ⊓ ℒ 1) :=
  (Superalgebra.isCompl ℒ).disjoint.mono inf_le_right inf_le_right

end GroupPieceDisjoint

section GroupGraded

variable {R L G : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [CommGroup G]
variable (ℒ : ZMod 2 → Submodule R L) (𝔏 : G → Submodule R L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- An abelian group grading `𝔏 : G → Submodule R L` is compatible with a Lie superalgebra
`(ℒ, [·, ·])` if each `𝔏 g` splits as `(𝔏 g ∩ ℒ 0) ⊕ (𝔏 g ∩ ℒ 1)` and the superbracket maps
`𝔏 g × 𝔏 g'` into `𝔏 (g * g')`. -/
class IsGroupGraded : Prop where
  /-- Each `𝔏 g` is a `ZMod 2`-graded submodule of `(L, ℒ)`. -/
  graded_piece : ∀ g : G, Superalgebra.IsGradedSubmodule ℒ (𝔏 g)
  /-- The superbracket preserves the `G`-grading multiplicatively. -/
  bracket_mem : ∀ ⦃g g' : G⦄ ⦃x y : L⦄,
    x ∈ 𝔏 g → y ∈ 𝔏 g' → LieSuperalgebra.bracket ℒ x y ∈ 𝔏 (g * g')

theorem isGroupGraded_def :
    IsGroupGraded ℒ 𝔏 =
      ((∀ g : G, Superalgebra.IsGradedSubmodule ℒ (𝔏 g)) ∧
        ∀ ⦃g g' : G⦄ ⦃x y : L⦄,
          x ∈ 𝔏 g → y ∈ 𝔏 g' → LieSuperalgebra.bracket ℒ x y ∈ 𝔏 (g * g')) := by
  ext
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

@[simp, grind =]
theorem isGroupGraded_iff :
    IsGroupGraded ℒ 𝔏 ↔
      (∀ g : G, Superalgebra.IsGradedSubmodule ℒ (𝔏 g)) ∧
        ∀ (g g' : G) (x y : L),
          x ∈ 𝔏 g → y ∈ 𝔏 g' → LieSuperalgebra.bracket ℒ x y ∈ 𝔏 (g * g') :=
  ⟨fun h ↦ ⟨h.1, fun _ _ _ _ hx hy ↦ h.2 hx hy⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ _ _ _ hx hy ↦ h₂ _ _ _ _ hx hy⟩⟩

variable {ℒ 𝔏} [IsGroupGraded ℒ 𝔏]

/-- The homogeneous projection `proj ℒ i x` of an element `x ∈ 𝔏 g` lies in `𝔏 g ⊓ ℒ i`. -/
theorem IsGroupGraded.proj_mem_piece {g : G} {i : ZMod 2} {x : L} (hx : x ∈ 𝔏 g) :
    proj ℒ i x ∈ 𝔏 g ⊓ ℒ i :=
  ⟨IsGroupGraded.graded_piece g i x hx, proj_mem ℒ i x⟩

/-- Every `𝔏 g` is the supremum of its even and odd components `𝔏 g ⊓ ℒ 0` and `𝔏 g ⊓ ℒ 1`. -/
theorem IsGroupGraded.piece_zero_sup_one (g : G) : (𝔏 g ⊓ ℒ 0) ⊔ (𝔏 g ⊓ ℒ 1) = 𝔏 g := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ ?_
  rw [← proj_zero_add_proj_one ℒ x]
  exact Submodule.add_mem_sup
    (IsGroupGraded.proj_mem_piece (ℒ := ℒ) (𝔏 := 𝔏) hx)
    (IsGroupGraded.proj_mem_piece (ℒ := ℒ) (𝔏 := 𝔏) hx)

/-- Every `𝔏 g` splits as the internal direct sum `(𝔏 g ∩ ℒ 0) ⊕ (𝔏 g ∩ ℒ 1)`
(`\label{separa}`). -/
theorem IsGroupGraded.piece_sub_isCompl (g : G) :
    IsCompl ((𝔏 g ⊓ ℒ 0).comap (𝔏 g).subtype) ((𝔏 g ⊓ ℒ 1).comap (𝔏 g).subtype) := by
  constructor
  · rw [disjoint_iff_inf_le]
    intro x ⟨hx0, hx1⟩
    exact Subtype.ext <| (Submodule.mem_bot R).mp <|
      (Superalgebra.inf_eq_bot ℒ ▸ Submodule.mem_inf.mpr ⟨hx0.2, hx1.2⟩)
  · rw [codisjoint_iff_le_sup]
    intro x _
    have hx : (x : L) ∈ (𝔏 g ⊓ ℒ 0) ⊔ (𝔏 g ⊓ ℒ 1) := by
      rw [IsGroupGraded.piece_zero_sup_one]; exact x.2
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, hab⟩
    exact Submodule.mem_sup.mpr
      ⟨⟨a, ha.1⟩, ha, ⟨b, hb.1⟩, hb, Subtype.ext hab⟩

/-- On doubly homogeneous elements, the superbracket adds both the `G`-degree and the
`ZMod 2`-parity. -/
theorem IsGroupGraded.bracket_mem_piece {g g' : G} {i j : ZMod 2} {x y : L}
    (hx : x ∈ 𝔏 g ⊓ ℒ i) (hy : y ∈ 𝔏 g' ⊓ ℒ j) :
    LieSuperalgebra.bracket ℒ x y ∈ 𝔏 (g * g') ⊓ ℒ (i + j) :=
  ⟨IsGroupGraded.bracket_mem hx.1 hy.1, LieSuperalgebra.bracket_mem_grading hx.2 hy.2⟩

end GroupGraded

section GroupDecomposition

variable {R L G : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [DecidableEq G]
variable (𝔏 : G → Submodule R L) [DirectSum.Decomposition 𝔏]

/-- Elements lying in distinct `G`-homogeneous pieces `𝔏 g` and `𝔏 g'` are zero. -/
theorem eq_zero_of_mem_of_mem_ne {g g' : G} (hne : g ≠ g') {x : L}
    (hx : x ∈ 𝔏 g) (hx' : x ∈ 𝔏 g') : x = 0 := by
  by_contra h0
  exact hne (DirectSum.degree_eq_of_mem_mem 𝔏 hx hx' h0)

end GroupDecomposition

/-! ### Support, parity supports, and symmetric G-support -/

section Support

variable {R L G : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [CommGroup G]
variable (ℒ : ZMod 2 → Submodule R L) (𝔏 : G → Submodule R L)

/-- The `G`-support `Σ_G = {g ∈ G \ {1} | 𝔏 g ≠ ⊥}` of a `G`-graded module. -/
def support : Set G := {g : G | g ≠ 1 ∧ 𝔏 g ≠ ⊥}

theorem support_def : support 𝔏 = {g : G | g ≠ 1 ∧ 𝔏 g ≠ ⊥} := rfl

@[simp, grind =]
theorem mem_support_iff {g : G} : g ∈ support 𝔏 ↔ g ≠ 1 ∧ 𝔏 g ≠ ⊥ := Iff.rfl

/-- The parity-`i` `G`-support `Σ_G^{\bar i} = {g ∈ G \ {1} | 𝔏 g ∩ ℒ i ≠ ⊥}`. -/
def paritySupport (i : ZMod 2) : Set G := {g : G | g ≠ 1 ∧ 𝔏 g ⊓ ℒ i ≠ ⊥}

theorem paritySupport_def (i : ZMod 2) :
    paritySupport ℒ 𝔏 i = {g : G | g ≠ 1 ∧ 𝔏 g ⊓ ℒ i ≠ ⊥} := rfl

@[simp, grind =]
theorem mem_paritySupport_iff {i : ZMod 2} {g : G} :
    g ∈ paritySupport ℒ 𝔏 i ↔ g ≠ 1 ∧ 𝔏 g ⊓ ℒ i ≠ ⊥ := Iff.rfl

/-- Every parity support `Σ_G^{\bar i}` is contained in the total support `Σ_G`. -/
theorem paritySupport_subset_support (i : ZMod 2) :
    paritySupport ℒ 𝔏 i ⊆ support 𝔏 := fun _ ⟨hg1, hne⟩ ↦
  ⟨hg1, fun hbot ↦ hne (by rw [hbot, bot_inf_eq])⟩

/-- Symmetry of the `G`-support: `g ∈ Σ_G^{\bar i}` implies `g⁻¹ ∈ Σ_G^{\bar i}` for every
`i : ZMod 2`. -/
class IsSymmetricSupport : Prop where
  /-- Inversion preserves each parity support `Σ_G^{\bar i}`. -/
  inv_mem : ∀ ⦃i : ZMod 2⦄ ⦃g : G⦄, g ∈ paritySupport ℒ 𝔏 i → g⁻¹ ∈ paritySupport ℒ 𝔏 i

theorem isSymmetricSupport_def :
    IsSymmetricSupport ℒ 𝔏 =
      (∀ ⦃i : ZMod 2⦄ ⦃g : G⦄, g ∈ paritySupport ℒ 𝔏 i → g⁻¹ ∈ paritySupport ℒ 𝔏 i) := by
  ext
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isSymmetricSupport_iff :
    IsSymmetricSupport ℒ 𝔏 ↔
      ∀ (i : ZMod 2) (g : G), g ∈ paritySupport ℒ 𝔏 i → g⁻¹ ∈ paritySupport ℒ 𝔏 i :=
  ⟨fun h _ _ hg ↦ h.inv_mem hg, fun h ↦ ⟨fun _ _ hg ↦ h _ _ hg⟩⟩

variable {ℒ 𝔏}

/-- Under `IsGroupGraded ℒ 𝔏`, the total support `Σ_G` is the union of `Σ_G^0` and `Σ_G^1`. -/
theorem support_eq_union_paritySupport [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [IsGroupGraded ℒ 𝔏] :
    support 𝔏 = paritySupport ℒ 𝔏 0 ∪ paritySupport ℒ 𝔏 1 := by
  ext g
  simp only [mem_support_iff, Set.mem_union, mem_paritySupport_iff]
  constructor
  · rintro ⟨hg1, hg⟩
    by_contra hnot
    push Not at hnot
    have h0 : 𝔏 g ⊓ ℒ 0 = ⊥ := hnot.1 hg1
    have h1 : 𝔏 g ⊓ ℒ 1 = ⊥ := hnot.2 hg1
    apply hg
    rw [← IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g, h0, h1, sup_idem]
  · rintro (⟨hg1, h0⟩ | ⟨hg1, h1⟩)
    · exact ⟨hg1, fun hbot ↦ h0 (by rw [hbot, bot_inf_eq])⟩
    · exact ⟨hg1, fun hbot ↦ h1 (by rw [hbot, bot_inf_eq])⟩

/-- Every element `g ∈ Σ_G` belongs to `Σ_G^{\bar i}` for some `i : ZMod 2`. -/
theorem exists_mem_paritySupport_of_mem_support [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    [IsGroupGraded ℒ 𝔏] {g : G} (hg : g ∈ support 𝔏) :
    ∃ i : ZMod 2, g ∈ paritySupport ℒ 𝔏 i := by
  rw [support_eq_union_paritySupport (ℒ := ℒ) (𝔏 := 𝔏)] at hg
  rcases hg with h0 | h1
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩

/-- If `Σ_G` is symmetric, then `g ∈ Σ_G^{\bar i}` implies `g⁻¹ ∈ Σ_G^{\bar i}`. -/
theorem IsSymmetricSupport.inv_mem_paritySupport [IsSymmetricSupport ℒ 𝔏] {i : ZMod 2} {g : G}
    (hg : g ∈ paritySupport ℒ 𝔏 i) : g⁻¹ ∈ paritySupport ℒ 𝔏 i :=
  IsSymmetricSupport.inv_mem hg

/-- If `Σ_G` is symmetric, then `g ∈ Σ_G` implies `g⁻¹ ∈ Σ_G`. -/
theorem IsSymmetricSupport.inv_mem_support (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra R ℒ] [IsGroupGraded ℒ 𝔏] [IsSymmetricSupport ℒ 𝔏] {g : G}
    (hg : g ∈ support 𝔏) :
    g⁻¹ ∈ support 𝔏 := by
  rcases exists_mem_paritySupport_of_mem_support (ℒ := ℒ) (𝔏 := 𝔏) hg with ⟨i, hi⟩
  exact paritySupport_subset_support ℒ 𝔏 i (IsSymmetricSupport.inv_mem hi)

/-- For a symmetric `G`-support, `g⁻¹ ∈ Σ_G` if and only if `g ∈ Σ_G`. -/
theorem IsSymmetricSupport.inv_mem_support_iff (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] [IsGroupGraded ℒ 𝔏]
    [IsSymmetricSupport ℒ 𝔏] {g : G} :
    g⁻¹ ∈ support 𝔏 ↔ g ∈ support 𝔏 :=
  ⟨fun h ↦ by simpa using IsSymmetricSupport.inv_mem_support ℒ h,
    IsSymmetricSupport.inv_mem_support ℒ⟩

end Support

/-! ### Submodule superbrackets and the `[L_g, L_{g⁻¹}]` span in `L_1` -/

section BracketSubmodule

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The `R`-submodule `[A, B]` spanned by all superbrackets `[x, y]` with `x ∈ A` and `y ∈ B`. -/
def bracketSubmodule (A B : Submodule R L) : Submodule R L :=
  Submodule.map₂ (LieSuperalgebra.bracket ℒ) A B

theorem bracketSubmodule_def (A B : Submodule R L) :
    bracketSubmodule ℒ A B = Submodule.map₂ (LieSuperalgebra.bracket ℒ) A B := rfl

@[simp, grind =]
theorem bracketSubmodule_le_iff {A B C : Submodule R L} :
    bracketSubmodule ℒ A B ≤ C ↔ ∀ x ∈ A, ∀ y ∈ B, LieSuperalgebra.bracket ℒ x y ∈ C :=
  Submodule.map₂_le

theorem bracket_mem_bracketSubmodule {A B : Submodule R L} {x y : L} (hx : x ∈ A) (hy : y ∈ B) :
    LieSuperalgebra.bracket ℒ x y ∈ bracketSubmodule ℒ A B :=
  Submodule.apply_mem_map₂ _ hx hy

@[simp, grind =]
theorem bracketSubmodule_bot_left (B : Submodule R L) : bracketSubmodule ℒ ⊥ B = ⊥ :=
  Submodule.map₂_bot_left _ B

@[simp, grind =]
theorem bracketSubmodule_bot_right (A : Submodule R L) : bracketSubmodule ℒ A ⊥ = ⊥ :=
  Submodule.map₂_bot_right _ A

theorem bracketSubmodule_mono {A₁ A₂ B₁ B₂ : Submodule R L} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    bracketSubmodule ℒ A₁ B₁ ≤ bracketSubmodule ℒ A₂ B₂ :=
  Submodule.map₂_le_map₂ hA hB

theorem bracketSubmodule_sup_left (A₁ A₂ B : Submodule R L) :
    bracketSubmodule ℒ (A₁ ⊔ A₂) B = bracketSubmodule ℒ A₁ B ⊔ bracketSubmodule ℒ A₂ B :=
  Submodule.map₂_sup_left _ A₁ A₂ B

theorem bracketSubmodule_sup_right (A B₁ B₂ : Submodule R L) :
    bracketSubmodule ℒ A (B₁ ⊔ B₂) = bracketSubmodule ℒ A B₁ ⊔ bracketSubmodule ℒ A B₂ :=
  Submodule.map₂_sup_right _ A B₁ B₂

theorem bracketSubmodule_iSup_left {ι : Sort*} (A : ι → Submodule R L) (B : Submodule R L) :
    bracketSubmodule ℒ (⨆ i, A i) B = ⨆ i, bracketSubmodule ℒ (A i) B :=
  Submodule.map₂_iSup_left _ A B

theorem bracketSubmodule_iSup_right {ι : Sort*} (A : Submodule R L) (B : ι → Submodule R L) :
    bracketSubmodule ℒ A (⨆ i, B i) = ⨆ i, bracketSubmodule ℒ A (B i) :=
  Submodule.map₂_iSup_right _ A B

/-- The derived submodule `[L, L]` equals `bracketSubmodule ℒ ⊤ ⊤`. -/
theorem bracketSubmodule_top_top : bracketSubmodule ℒ ⊤ ⊤ = LieSuperalgebra.derivedSubmodule ℒ := by
  apply le_antisymm
  · rw [bracketSubmodule_le_iff]
    intro x _ y _
    exact LieSuperalgebra.bracket_mem_derivedSubmodule ℒ x y
  · rw [LieSuperalgebra.derivedSubmodule_le_iff]
    intro x y
    exact bracket_mem_bracketSubmodule ℒ trivial trivial

/-- For `ZMod 2`-graded submodules `A` and `B`, `[A, B] = [B, A]` by graded skew-symmetry. -/
theorem bracketSubmodule_comm {A B : Submodule R L}
    (hA : Superalgebra.IsGradedSubmodule ℒ A) (hB : Superalgebra.IsGradedSubmodule ℒ B) :
    bracketSubmodule ℒ A B = bracketSubmodule ℒ B A := by
  have hle : ∀ {P Q : Submodule R L},
      Superalgebra.IsGradedSubmodule ℒ P → Superalgebra.IsGradedSubmodule ℒ Q →
      bracketSubmodule ℒ P Q ≤ bracketSubmodule ℒ Q P := fun {P Q} hP hQ ↦ by
    rw [bracketSubmodule_le_iff]
    intro x hx y hy
    rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply]
    have hcell : ∀ i j : ZMod 2,
        LieSuperalgebra.bracket ℒ (proj ℒ i x) (proj ℒ j y) ∈ bracketSubmodule ℒ Q P := by
      intro i j
      rw [LieSuperalgebra.bracket_skew (proj_mem ℒ i x) (proj_mem ℒ j y)]
      have hm := bracket_mem_bracketSubmodule ℒ (hQ j y hy) (hP i x hx)
      rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, hm]
    exact add_mem (add_mem (hcell 0 0) (hcell 1 0)) (add_mem (hcell 0 1) (hcell 1 1))
  exact le_antisymm (hle hA hB) (hle hB hA)

/-- The superbracket of two `ZMod 2`-graded submodules is a `ZMod 2`-graded submodule. -/
theorem isGradedSubmodule_bracketSubmodule {A B : Submodule R L}
    (hA : Superalgebra.IsGradedSubmodule ℒ A) (hB : Superalgebra.IsGradedSubmodule ℒ B) :
    Superalgebra.IsGradedSubmodule ℒ (bracketSubmodule ℒ A B) := by
  intro i
  change bracketSubmodule ℒ A B ≤ (bracketSubmodule ℒ A B).comap (proj ℒ i)
  rw [bracketSubmodule_le_iff]
  intro x hx y hy
  change proj ℒ i (LieSuperalgebra.bracket ℒ x y) ∈ bracketSubmodule ℒ A B
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  have hcell : ∀ p q : ZMod 2,
      proj ℒ i (LieSuperalgebra.bracket ℒ (proj ℒ p x) (proj ℒ q y)) ∈
        bracketSubmodule ℒ A B := by
    intro p q
    have hmem : LieSuperalgebra.bracket ℒ (proj ℒ p x) (proj ℒ q y) ∈ ℒ (p + q) :=
      LieSuperalgebra.bracket_mem_grading (proj_mem ℒ p x) (proj_mem ℒ q y)
    by_cases hpq : p + q = i
    · rw [proj_of_mem_same ℒ (hpq ▸ hmem)]
      exact bracket_mem_bracketSubmodule ℒ (hA p x hx) (hB q y hy)
    · rw [proj_of_mem_ne ℒ hmem hpq]
      exact zero_mem _
  exact add_mem (add_mem (hcell 0 0) (hcell 1 0)) (add_mem (hcell 0 1) (hcell 1 1))

/-- Super-Jacobi inclusion `[A, [B, C]] ≤ [[A, B], C] ⊔ [B, [A, C]]` for `ZMod 2`-graded
submodules `A` and `B`. -/
theorem bracketSubmodule_jacobi_le {A B : Submodule R L}
    (hA : Superalgebra.IsGradedSubmodule ℒ A) (hB : Superalgebra.IsGradedSubmodule ℒ B)
    (C : Submodule R L) :
    bracketSubmodule ℒ A (bracketSubmodule ℒ B C) ≤
      bracketSubmodule ℒ (bracketSubmodule ℒ A B) C ⊔
        bracketSubmodule ℒ B (bracketSubmodule ℒ A C) := by
  rw [bracketSubmodule_le_iff]
  intro x hx w hw
  have hsub : bracketSubmodule ℒ B C ≤
      (bracketSubmodule ℒ (bracketSubmodule ℒ A B) C ⊔
        bracketSubmodule ℒ B (bracketSubmodule ℒ A C)).comap (LieSuperalgebra.bracket ℒ x) := by
    rw [bracketSubmodule_le_iff]
    intro y hy z hz
    change LieSuperalgebra.bracket ℒ x (LieSuperalgebra.bracket ℒ y z) ∈
      bracketSubmodule ℒ (bracketSubmodule ℒ A B) C ⊔
        bracketSubmodule ℒ B (bracketSubmodule ℒ A C)
    rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply]
    have hcell : ∀ i j : ZMod 2,
        LieSuperalgebra.bracket ℒ (proj ℒ i x) (LieSuperalgebra.bracket ℒ (proj ℒ j y) z) ∈
          bracketSubmodule ℒ (bracketSubmodule ℒ A B) C ⊔
            bracketSubmodule ℒ B (bracketSubmodule ℒ A C) := by
      intro i j
      rw [LieSuperalgebra.bracket_jacobi z (proj_mem ℒ i x) (proj_mem ℒ j y)]
      refine Submodule.add_mem_sup ?_ ?_
      · exact bracket_mem_bracketSubmodule ℒ
          (bracket_mem_bracketSubmodule ℒ (hA i x hx) (hB j y hy)) hz
      · have hbc := bracket_mem_bracketSubmodule ℒ (hB j y hy)
          (bracket_mem_bracketSubmodule ℒ (hA i x hx) hz)
        rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, hbc]
    exact add_mem (add_mem (hcell 0 0) (hcell 1 0)) (add_mem (hcell 0 1) (hcell 1 1))
  exact hsub hw

/-- Left-nested super-Jacobi inclusion `[[A, B], C] ≤ [A, [B, C]] ⊔ [B, [A, C]]` for
`ZMod 2`-graded submodules `A` and `B`. -/
theorem bracketSubmodule_jacobi_right_le {A B : Submodule R L}
    (hA : Superalgebra.IsGradedSubmodule ℒ A) (hB : Superalgebra.IsGradedSubmodule ℒ B)
    (C : Submodule R L) :
    bracketSubmodule ℒ (bracketSubmodule ℒ A B) C ≤
      bracketSubmodule ℒ A (bracketSubmodule ℒ B C) ⊔
        bracketSubmodule ℒ B (bracketSubmodule ℒ A C) := by
  rw [bracketSubmodule_le_iff]
  intro w hw z hz
  have hsub : bracketSubmodule ℒ A B ≤
      (bracketSubmodule ℒ A (bracketSubmodule ℒ B C) ⊔
        bracketSubmodule ℒ B (bracketSubmodule ℒ A C)).comap
        ((LieSuperalgebra.bracket ℒ).flip z) := by
    rw [bracketSubmodule_le_iff]
    intro x hx y hy
    change LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ x y) z ∈
      bracketSubmodule ℒ A (bracketSubmodule ℒ B C) ⊔
        bracketSubmodule ℒ B (bracketSubmodule ℒ A C)
    rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
    simp only [map_add, LinearMap.add_apply]
    have hcell : ∀ i j : ZMod 2,
        LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ (proj ℒ i x) (proj ℒ j y)) z ∈
          bracketSubmodule ℒ A (bracketSubmodule ℒ B C) ⊔
            bracketSubmodule ℒ B (bracketSubmodule ℒ A C) := by
      intro i j
      rw [LieSuperalgebra.bracket_bracket_left ℒ z (proj_mem ℒ i x) (proj_mem ℒ j y)]
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.mem_sup_left <| bracket_mem_bracketSubmodule ℒ (hA i x hx)
          (bracket_mem_bracketSubmodule ℒ (hB j y hy) hz)
      · have hbc := bracket_mem_bracketSubmodule ℒ (hB j y hy)
          (bracket_mem_bracketSubmodule ℒ (hA i x hx) hz)
        rcases Int.units_eq_one_or (koszulSign i j) with h | h <;>
          simp [h, Submodule.mem_sup_right, hbc]
    exact add_mem (add_mem (hcell 0 0) (hcell 1 0)) (add_mem (hcell 0 1) (hcell 1 1))
  exact hsub hw

end BracketSubmodule

section SupportOneSubmodule

variable {R L G : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [CommGroup G]
variable (ℒ : ZMod 2 → Submodule R L) (𝔏 : G → Submodule R L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The submodule `∑_{g ∈ Σ_G} [𝔏 g, 𝔏 g⁻¹]` inside `𝔏 1`. -/
def supportOneSubmodule : Submodule R L :=
  ⨆ g ∈ support 𝔏, bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹)

theorem supportOneSubmodule_def :
    supportOneSubmodule ℒ 𝔏 = ⨆ g ∈ support 𝔏, bracketSubmodule ℒ (𝔏 g) (𝔏 g⁻¹) := rfl

/-- `[𝔏 g, 𝔏 g'] ≤ 𝔏 (g * g')` for a group-graded Lie superalgebra. -/
theorem bracketSubmodule_grading_le [IsGroupGraded ℒ 𝔏] (g g' : G) :
    bracketSubmodule ℒ (𝔏 g) (𝔏 g') ≤ 𝔏 (g * g') := by
  rw [bracketSubmodule_le_iff]
  intro _ hx _ hy
  exact IsGroupGraded.bracket_mem hx hy

/-- `[𝔏 g ⊓ ℒ i, 𝔏 g' ⊓ ℒ j] ≤ 𝔏 (g * g') ⊓ ℒ (i + j)`. -/
theorem bracketSubmodule_piece_le [IsGroupGraded ℒ 𝔏] (g g' : G) (i j : ZMod 2) :
    bracketSubmodule ℒ (𝔏 g ⊓ ℒ i) (𝔏 g' ⊓ ℒ j) ≤ 𝔏 (g * g') ⊓ ℒ (i + j) := by
  rw [bracketSubmodule_le_iff]
  intro _ hx _ hy
  exact IsGroupGraded.bracket_mem_piece hx hy

/-- `supportOneSubmodule ℒ 𝔏` is contained in `𝔏 1`. -/
theorem supportOneSubmodule_le_one [IsGroupGraded ℒ 𝔏] :
    supportOneSubmodule ℒ 𝔏 ≤ 𝔏 1 := by
  refine iSup₂_le fun g _ ↦ ?_
  simpa only [mul_inv_cancel] using bracketSubmodule_grading_le ℒ 𝔏 g g⁻¹

/-- `supportOneSubmodule ℒ 𝔏` is a `ZMod 2`-graded submodule of `(L, ℒ)`. -/
theorem isGradedSubmodule_supportOneSubmodule [IsGroupGraded ℒ 𝔏] :
    Superalgebra.IsGradedSubmodule ℒ (supportOneSubmodule ℒ 𝔏) := by
  intro i
  change supportOneSubmodule ℒ 𝔏 ≤ (supportOneSubmodule ℒ 𝔏).comap (proj ℒ i)
  refine iSup₂_le fun g hg ↦ ?_
  intro x hx
  change proj ℒ i x ∈ supportOneSubmodule ℒ 𝔏
  exact Submodule.mem_iSup_of_mem g <| Submodule.mem_iSup_of_mem hg <|
    isGradedSubmodule_bracketSubmodule ℒ (IsGroupGraded.graded_piece g)
      (IsGroupGraded.graded_piece g⁻¹) i x hx

end SupportOneSubmodule

/-! ### Graded ideals and gr-simple graded Lie superalgebras -/

section GradedIdeal

variable {R L G : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [DecidableEq G]
variable (ℒ : ZMod 2 → Submodule R L) (𝔏 : G → Submodule R L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] [DirectSum.Decomposition 𝔏]

/-- A submodule `I ≤ L` is a graded ideal of `(L, ℒ, 𝔏)` if it is closed under `[·, ·]` and splits
compatibly across both the `G`-grading `𝔏` and the `ZMod 2`-grading `ℒ` (`\label{idealpartio}`). -/
def IsGradedIdeal (I : Submodule R L) : Prop :=
  (∀ x ∈ I, ∀ y : L, LieSuperalgebra.bracket ℒ x y ∈ I) ∧
    DirectSum.SetLike.IsHomogeneous 𝔏 I ∧ Superalgebra.IsGradedSubmodule ℒ I

theorem isGradedIdeal_def (I : Submodule R L) :
    IsGradedIdeal ℒ 𝔏 I =
      ((∀ x ∈ I, ∀ y : L, LieSuperalgebra.bracket ℒ x y ∈ I) ∧
        DirectSum.SetLike.IsHomogeneous 𝔏 I ∧ Superalgebra.IsGradedSubmodule ℒ I) := rfl

@[simp, grind =]
theorem isGradedIdeal_iff {I : Submodule R L} :
    IsGradedIdeal ℒ 𝔏 I ↔
      (∀ x ∈ I, ∀ y : L, LieSuperalgebra.bracket ℒ x y ∈ I) ∧
        DirectSum.SetLike.IsHomogeneous 𝔏 I ∧ Superalgebra.IsGradedSubmodule ℒ I :=
  Iff.rfl

/-- The trivial submodule `⊥` is a graded ideal. -/
theorem isGradedIdeal_bot : IsGradedIdeal ℒ 𝔏 ⊥ := by
  refine ⟨fun x hx y ↦ ?_, fun g x hx ↦ ?_, fun i x hx ↦ ?_⟩
  · rw [Submodule.mem_bot] at hx; simp [hx]
  · rw [Submodule.mem_bot] at hx; simp [hx]
  · rw [Submodule.mem_bot] at hx; simp [hx]

/-- The whole space `⊤` is a graded ideal. -/
theorem isGradedIdeal_top : IsGradedIdeal ℒ 𝔏 ⊤ :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

variable {ℒ 𝔏}

/-- Right bracket closure `[I, L] ⊆ I` for a graded ideal `I`. -/
theorem IsGradedIdeal.bracket_mem_right {I : Submodule R L} (hI : IsGradedIdeal ℒ 𝔏 I)
    {x : L} (hx : x ∈ I) (y : L) : LieSuperalgebra.bracket ℒ x y ∈ I :=
  hI.1 x hx y

/-- Left bracket closure `[L, I] ⊆ I` for a graded ideal `I` via graded skew-symmetry. -/
theorem IsGradedIdeal.bracket_mem_left {I : Submodule R L} (hI : IsGradedIdeal ℒ 𝔏 I)
    (x : L) {y : L} (hy : y ∈ I) : LieSuperalgebra.bracket ℒ x y ∈ I := by
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  have hcell : ∀ i j : ZMod 2,
      LieSuperalgebra.bracket ℒ (proj ℒ i x) (proj ℒ j y) ∈ I := fun i j ↦ by
    rw [LieSuperalgebra.bracket_skew (proj_mem ℒ i x) (proj_mem ℒ j y)]
    have hm := hI.1 _ (hI.2.2 j y hy) (proj ℒ i x)
    rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simp [h, hm]
  exact add_mem (add_mem (hcell 0 0) (hcell 1 0)) (add_mem (hcell 0 1) (hcell 1 1))

theorem IsGradedIdeal.isHomogeneous {I : Submodule R L} (hI : IsGradedIdeal ℒ 𝔏 I) :
    DirectSum.SetLike.IsHomogeneous 𝔏 I :=
  hI.2.1

theorem IsGradedIdeal.isGradedSubmodule {I : Submodule R L} (hI : IsGradedIdeal ℒ 𝔏 I) :
    Superalgebra.IsGradedSubmodule ℒ I :=
  hI.2.2

theorem IsGradedIdeal.bracketSubmodule_le_left {I : Submodule R L} (hI : IsGradedIdeal ℒ 𝔏 I)
    (B : Submodule R L) : bracketSubmodule ℒ I B ≤ I :=
  (bracketSubmodule_le_iff ℒ).mpr fun _ hx y _ ↦ hI.bracket_mem_right hx y

theorem IsGradedIdeal.bracketSubmodule_le_right {I : Submodule R L} (hI : IsGradedIdeal ℒ 𝔏 I)
    (A : Submodule R L) : bracketSubmodule ℒ A I ≤ I :=
  (bracketSubmodule_le_iff ℒ).mpr fun x _ _ hy ↦ hI.bracket_mem_left x hy

/-- Any graded ideal `I` equals `⨆ g : G, (I ⊓ 𝔏 g ⊓ ℒ 0) ⊔ (I ⊓ 𝔏 g ⊓ ℒ 1)`
(`\label{idealpartio}`). -/
theorem IsGradedIdeal.eq_iSup_pieces [CommGroup G] {I : Submodule R L} (hI : IsGradedIdeal ℒ 𝔏 I)
    [IsGroupGraded ℒ 𝔏] :
    I = ⨆ g : G, (I ⊓ 𝔏 g ⊓ ℒ 0) ⊔ (I ⊓ 𝔏 g ⊓ ℒ 1) := by
  refine le_antisymm ?_ (iSup_le fun g ↦ sup_le
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_left))
  intro x hx
  classical
  rw [← DirectSum.sum_support_decompose 𝔏 x]
  refine sum_mem fun g _ ↦ Submodule.mem_iSup_of_mem g ?_
  have hxg : (DirectSum.decompose 𝔏 x g : L) ∈ I ⊓ 𝔏 g :=
    ⟨hI.isHomogeneous g hx, (DirectSum.decompose 𝔏 x g).2⟩
  rw [← proj_zero_add_proj_one ℒ (DirectSum.decompose 𝔏 x g : L)]
  exact Submodule.add_mem_sup
    ⟨⟨hI.isGradedSubmodule 0 _ hxg.1, IsGroupGraded.graded_piece g 0 _ hxg.2⟩, proj_mem ℒ 0 _⟩
    ⟨⟨hI.isGradedSubmodule 1 _ hxg.1, IsGroupGraded.graded_piece g 1 _ hxg.2⟩, proj_mem ℒ 1 _⟩

/-- A `G`-homogeneous and `ZMod 2`-graded submodule `I` is a graded ideal provided `[I, 𝔏 g] ≤ I`
for every `g : G`. -/
theorem isGradedIdeal_of_bracketSubmodule_grading_le {I : Submodule R L}
    (hG : DirectSum.SetLike.IsHomogeneous 𝔏 I)
    (hZ : Superalgebra.IsGradedSubmodule ℒ I)
    (hbr : ∀ g : G, bracketSubmodule ℒ I (𝔏 g) ≤ I) :
    IsGradedIdeal ℒ 𝔏 I := by
  refine ⟨fun x hx y ↦ ?_, hG, hZ⟩
  classical
  rw [← DirectSum.sum_support_decompose 𝔏 y, map_sum]
  exact sum_mem fun g _ ↦ (bracketSubmodule_le_iff ℒ).mp (hbr g) x hx _
    (DirectSum.decompose 𝔏 y g).2

variable (ℒ 𝔏)

/-- A graded Lie superalgebra `(ℒ, 𝔏)` is gr-simple if `[L, L] ≠ ⊥` and its only graded ideals
are `⊥` and `⊤`. -/
class IsGrSimple : Prop where
  /-- The derived subalgebra `[L, L]` is nonzero. -/
  derived_ne_bot : LieSuperalgebra.derivedSubmodule ℒ ≠ ⊥
  /-- Every graded ideal is trivial or the whole space. -/
  eq_bot_or_eq_top : ∀ I : Submodule R L, IsGradedIdeal ℒ 𝔏 I → I = ⊥ ∨ I = ⊤

theorem isGrSimple_def :
    IsGrSimple ℒ 𝔏 =
      (LieSuperalgebra.derivedSubmodule ℒ ≠ ⊥ ∧
        ∀ I : Submodule R L, IsGradedIdeal ℒ 𝔏 I → I = ⊥ ∨ I = ⊤) := by
  ext
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

@[simp, grind =]
theorem isGrSimple_iff :
    IsGrSimple ℒ 𝔏 ↔
      LieSuperalgebra.derivedSubmodule ℒ ≠ ⊥ ∧
        ∀ I : Submodule R L, IsGradedIdeal ℒ 𝔏 I → I = ⊥ ∨ I = ⊤ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

end GradedIdeal

/-! ### Induced group grading and Lie superalgebra structure on graded ideals -/

section SubGroupGradingDefs

variable {R L G : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (𝔏 : G → Submodule R L)

/-- The induced `G`-grading `g ↦ (𝔏 g).comap S.subtype` on a submodule `S ≤ L`. -/
def subGroupGrading (S : Submodule R L) (g : G) : Submodule R ↥S :=
  (𝔏 g).comap S.subtype

theorem subGroupGrading_def (S : Submodule R L) (g : G) :
    subGroupGrading 𝔏 S g = (𝔏 g).comap S.subtype := rfl

@[simp, grind =]
theorem mem_subGroupGrading_iff {S : Submodule R L} {g : G} {x : ↥S} :
    x ∈ subGroupGrading 𝔏 S g ↔ (x : L) ∈ 𝔏 g := Iff.rfl

end SubGroupGradingDefs

section SubGroupGradingDecomp

variable {R L G : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [DecidableEq G]
variable (𝔏 : G → Submodule R L)

/-- Every `G`-homogeneous submodule `S` of `(L, 𝔏)` inherits an internal `G`-decomposition along
`subGroupGrading 𝔏 S`. -/
@[instance_reducible]
noncomputable def decompositionSubGroupGrading [DirectSum.Decomposition 𝔏]
    {S : Submodule R L} (hS : DirectSum.SetLike.IsHomogeneous 𝔏 S) :
    DirectSum.Decomposition (subGroupGrading 𝔏 S) := by
  classical
  let p (g : G) : ↥S →ₗ[R] ↥(subGroupGrading 𝔏 S g) :=
    { toFun := fun x ↦ ⟨⟨(DirectSum.decompose 𝔏 (x : L) g : L), hS g x.2⟩,
        (DirectSum.decompose 𝔏 (x : L) g).2⟩
      map_add' := fun x y ↦ Subtype.ext <| Subtype.ext <| by
        simp [Submodule.coe_add, DirectSum.decompose_add]
      map_smul' := fun r x ↦ Subtype.ext <| Subtype.ext <| by
        simp [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul] }
  let toFun : ↥S → DirectSum G (fun g ↦ ↥(subGroupGrading 𝔏 S g)) := fun x ↦
    ∑ g ∈ (DirectSum.decompose 𝔏 (x : L)).support,
      DirectSum.of (fun g ↦ ↥(subGroupGrading 𝔏 S g)) g (p g x)
  have hcoe (z : ↥S) (g : G) :
      ((toFun z g : ↥(subGroupGrading 𝔏 S g)) : L) = (DirectSum.decompose 𝔏 (z : L) g : L) := by
    have hsum : ∀ (s : Finset G) (f : G → DirectSum G (fun g ↦ ↥(subGroupGrading 𝔏 S g))),
        (∑ h ∈ s, f h) g = ∑ h ∈ s, f h g := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, DirectSum.add_apply, ih]
    dsimp only [toFun]
    rw [hsum]
    by_cases hg : g ∈ (DirectSum.decompose 𝔏 (z : L)).support
    · rw [Finset.sum_eq_single g]
      · simp [p]
      · intro h _ hne
        simp [DirectSum.of_apply, hne]
      · intro hnot
        exact absurd hg hnot
    · rw [Finset.sum_eq_zero]
      · have hz0 : DirectSum.decompose 𝔏 (z : L) g = 0 := DFinsupp.notMem_support_iff.mp hg
        simp [hz0]
      · intro h hh
        have hne : h ≠ g := fun heq ↦ hg (heq ▸ hh)
        simp [DirectSum.of_apply, hne]
  let toSum : ↥S →ₗ[R] DirectSum G (fun g ↦ ↥(subGroupGrading 𝔏 S g)) :=
    { toFun := toFun
      map_add' := fun x y ↦ by
        ext g
        change ((toFun (x + y) g : ↥(subGroupGrading 𝔏 S g)) : L) =
          (((toFun x + toFun y) g : ↥(subGroupGrading 𝔏 S g)) : L)
        simp only [DirectSum.add_apply, Submodule.coe_add, hcoe, DirectSum.decompose_add]
      map_smul' := fun r x ↦ by
        ext g
        change ((toFun (r • x) g : ↥(subGroupGrading 𝔏 S g)) : L) =
          (((r • toFun x) g : ↥(subGroupGrading 𝔏 S g)) : L)
        simp only [DirectSum.smul_apply, SetLike.val_smul, hcoe, DirectSum.decompose_smul] }
  exact DirectSum.Decomposition.ofLinearMap (subGroupGrading 𝔏 S) toSum
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toSum, LinearMap.coe_mk,
        AddHom.coe_mk, toFun, map_sum, DirectSum.coeLinearMap_of,
        AddSubmonoidClass.coe_finsetSum]
      exact DirectSum.sum_support_decompose 𝔏 (x : L))
    (DirectSum.linearMap_ext R fun g ↦ LinearMap.ext fun y ↦ by
      ext g'
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
        LinearMap.id_apply, toSum, LinearMap.coe_mk, AddHom.coe_mk]
      change ((toFun (y : ↥S) g' : ↥(subGroupGrading 𝔏 S g')) : L) =
        ((DirectSum.of (fun g ↦ ↥(subGroupGrading 𝔏 S g)) g y g' :
          ↥(subGroupGrading 𝔏 S g')) : L)
      rw [hcoe]
      have hyL : ((y : ↥S) : L) ∈ 𝔏 g := y.2
      by_cases hgg : g = g'
      · subst hgg
        rw [DirectSum.decompose_of_mem_same 𝔏 hyL]
        simp
      · rw [DirectSum.decompose_of_mem_ne 𝔏 hyL hgg]
        simp [DirectSum.of_apply, hgg])

/-- Coercing the `g`-component of `DirectSum.decompose (subGroupGrading 𝔏 S) x` back to `L`
yields the `g`-component of `(x : L)` with respect to `𝔏`. -/
@[simp, grind =]
theorem coe_decompose_subGroupGrading [DirectSum.Decomposition 𝔏] (S : Submodule R L)
    [DirectSum.Decomposition (subGroupGrading 𝔏 S)] (g : G) (x : ↥S) :
    ((DirectSum.decompose (subGroupGrading 𝔏 S) x g : ↥S) : L) =
      (DirectSum.decompose 𝔏 (x : L) g : L) := by
  classical
  have hx : (x : L) = ∑ h ∈ (DirectSum.decompose (subGroupGrading 𝔏 S) x).support,
      ((DirectSum.decompose (subGroupGrading 𝔏 S) x h : ↥S) : L) := by
    have hsum := congrArg Subtype.val
      (DirectSum.sum_support_decompose (subGroupGrading 𝔏 S) x)
    simpa [AddSubmonoidClass.coe_finsetSum] using hsum.symm
  conv_rhs => rw [hx, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
    AddSubmonoidClass.coe_finsetSum]
  by_cases hg : g ∈ (DirectSum.decompose (subGroupGrading 𝔏 S) x).support
  · rw [Finset.sum_eq_single g]
    · exact (DirectSum.decompose_of_mem_same 𝔏
        (DirectSum.decompose (subGroupGrading 𝔏 S) x g).2).symm
    · intro h _ hne
      exact DirectSum.decompose_of_mem_ne 𝔏
        (DirectSum.decompose (subGroupGrading 𝔏 S) x h).2 hne
    · intro hnot; exact absurd hg hnot
  · have hzero : ((DirectSum.decompose (subGroupGrading 𝔏 S) x g : ↥S) : L) = 0 := by
      have hg' := DFinsupp.notMem_support_iff.mp hg
      simp [hg']
    rw [hzero, Finset.sum_eq_zero]
    intro h hh
    have hne : h ≠ g := fun heq ↦ hg (heq ▸ hh)
    exact DirectSum.decompose_of_mem_ne 𝔏
      (DirectSum.decompose (subGroupGrading 𝔏 S) x h).2 hne

end SubGroupGradingDecomp

section SubGroupGradingSupport

variable {R L G : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [CommGroup G]
variable (ℒ : ZMod 2 → Submodule R L) (𝔏 : G → Submodule R L)

/-- If a graded ideal `I` of `L` is preserved under inversion on each parity piece, its induced
grading has symmetric support. -/
theorem isSymmetricSupport_subalgebra {I : Submodule R L}
    (hinv : ∀ (i : ZMod 2) (g : G), I ⊓ 𝔏 g ⊓ ℒ i ≠ ⊥ → I ⊓ 𝔏 g⁻¹ ⊓ ℒ i ≠ ⊥) :
    IsSymmetricSupport (Superalgebra.subGrading ℒ I) (subGroupGrading 𝔏 I) := by
  refine ⟨fun i g ⟨hg1, hne⟩ ↦ ⟨inv_ne_one.mpr hg1, fun hbot ↦ hne ?_⟩⟩
  have hnon : I ⊓ 𝔏 g⁻¹ ⊓ ℒ i ≠ ⊥ := by
    apply hinv i g
    intro hzero
    apply hne
    rw [Submodule.eq_bot_iff]
    intro ⟨x, hxI⟩ hxGZ
    exact Subtype.ext <| (Submodule.mem_bot R).mp <|
      hzero ▸ (⟨⟨hxI, hxGZ.1⟩, hxGZ.2⟩ : x ∈ I ⊓ 𝔏 g ⊓ ℒ i)
  exfalso
  apply hnon
  rw [Submodule.eq_bot_iff]
  intro x ⟨⟨hxI, hxG⟩, hxZ⟩
  have hmem : (⟨x, hxI⟩ : ↥I) ∈ subGroupGrading 𝔏 I g⁻¹ ⊓ Superalgebra.subGrading ℒ I i :=
    ⟨hxG, hxZ⟩
  have hbot' : (⟨x, hxI⟩ : ↥I) = 0 := by
    rw [← Submodule.mem_bot R, ← hbot]
    exact hmem
  exact congrArg Subtype.val hbot'

/-- Support of `subGroupGrading 𝔏 S` expressed in terms of `S ⊓ 𝔏 g`. -/
theorem mem_support_subGroupGrading_iff {S : Submodule R L} {g : G} :
    g ∈ support (subGroupGrading 𝔏 S) ↔ g ≠ 1 ∧ S ⊓ 𝔏 g ≠ ⊥ := by
  simp only [mem_support_iff, ne_eq, and_congr_right_iff]
  intro _
  constructor
  · intro h hbot
    apply h
    rw [Submodule.eq_bot_iff]
    intro ⟨x, hxS⟩ hxG
    have hx0 : x = 0 := (Submodule.mem_bot R).mp (hbot ▸ (⟨hxS, hxG⟩ : x ∈ S ⊓ 𝔏 g))
    exact Subtype.ext hx0
  · intro h hbot
    apply h
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxS, hxG⟩
    have hx0 : (⟨x, hxS⟩ : ↥S) = 0 :=
      (Submodule.mem_bot R).mp (hbot ▸ (hxG : (⟨x, hxS⟩ : ↥S) ∈ subGroupGrading 𝔏 S g))
    exact congrArg Subtype.val hx0

/-- Parity support of `subGrading ℒ S` and `subGroupGrading 𝔏 S` expressed in `L`. -/
theorem mem_paritySupport_subGroupGrading_iff {S : Submodule R L} {i : ZMod 2} {g : G} :
    g ∈ paritySupport (Superalgebra.subGrading ℒ S) (subGroupGrading 𝔏 S) i ↔
      g ≠ 1 ∧ S ⊓ 𝔏 g ⊓ ℒ i ≠ ⊥ := by
  simp only [mem_paritySupport_iff, ne_eq, and_congr_right_iff]
  intro _
  constructor
  · intro h hbot
    apply h
    rw [Submodule.eq_bot_iff]
    intro ⟨x, hxS⟩ ⟨hxG, hxZ⟩
    have hx0 : x = 0 :=
      (Submodule.mem_bot R).mp (hbot ▸ (⟨⟨hxS, hxG⟩, hxZ⟩ : x ∈ S ⊓ 𝔏 g ⊓ ℒ i))
    exact Subtype.ext hx0
  · intro h hbot
    apply h
    rw [Submodule.eq_bot_iff]
    intro x ⟨⟨hxS, hxG⟩, hxZ⟩
    have hx0 : (⟨x, hxS⟩ : ↥S) = 0 := (Submodule.mem_bot R).mp
      (hbot ▸ (⟨hxG, hxZ⟩ :
        (⟨x, hxS⟩ : ↥S) ∈ subGroupGrading 𝔏 S g ⊓ Superalgebra.subGrading ℒ S i))
    exact congrArg Subtype.val hx0

end SubGroupGradingSupport

section SubGroupGradingAlgebra

variable {R L G : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [CommGroup G]
variable (ℒ : ZMod 2 → Submodule R L) (𝔏 : G → Submodule R L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- A `ZMod 2`-graded and `G`-homogeneous subalgebra `S ≤ L` satisfies `IsGroupGraded` with
respect to `subGrading ℒ S` and `subGroupGrading 𝔏 S`. -/
theorem isGroupGraded_subalgebra [IsGroupGraded ℒ 𝔏] {S : Submodule R L}
    (hS_Z : Superalgebra.IsGradedSubmodule ℒ S)
    (hbr : ∀ x ∈ S, ∀ y ∈ S, LieSuperalgebra.bracket ℒ x y ∈ S) :
    let _ := Superalgebra.decompositionSubGrading ℒ hS_Z
    let _ := LieSuperalgebra.subalgebra ℒ hS_Z hbr
    IsGroupGraded (Superalgebra.subGrading ℒ S) (subGroupGrading 𝔏 S) := by
  let _ := Superalgebra.decompositionSubGrading ℒ hS_Z
  let _ := LieSuperalgebra.subalgebra ℒ hS_Z hbr
  refine ⟨fun g i x hx ↦ ?_, fun g g' x y hx hy ↦ ?_⟩
  · change (proj (Superalgebra.subGrading ℒ S) i x : L) ∈ 𝔏 g
    rw [Superalgebra.coe_proj_subGrading]
    exact IsGroupGraded.graded_piece g i (x : L) hx
  · change ((LieSuperalgebra.subalgebra ℒ hS_Z hbr).bracket x y : L) ∈ 𝔏 (g * g')
    rw [LieSuperalgebra.coe_subalgebra_bracket]
    exact IsGroupGraded.bracket_mem hx hy

end SubGroupGradingAlgebra

section SubGroupGradingIdeal

variable {R L G : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [DecidableEq G]
variable (ℒ : ZMod 2 → Submodule R L) (𝔏 : G → Submodule R L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] [DirectSum.Decomposition 𝔏]

/-- If `I` is a graded ideal of `L`, then `I` has trivial center as a Lie superalgebra whenever
`centerSubmodule ℒ = ⊥` and `I` admits a commuting ideal complement `J` with `I ⊔ J = ⊤` and
`[I, J] = ⊥`. -/
theorem centerSubmodule_subalgebra_eq_bot
    {I J : Submodule R L} (hI : IsGradedIdeal ℒ 𝔏 I)
    (hsup : I ⊔ J = ⊤) (hcomm : bracketSubmodule ℒ I J = ⊥)
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥) :
    let _ := Superalgebra.decompositionSubGrading ℒ hI.isGradedSubmodule
    let hbr : ∀ x ∈ I, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I :=
      fun _ hx y _ ↦ hI.bracket_mem_right hx y
    let _ := LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbr
    LieSuperalgebra.centerSubmodule (Superalgebra.subGrading ℒ I) = ⊥ := by
  let _ := Superalgebra.decompositionSubGrading ℒ hI.isGradedSubmodule
  let hbr : ∀ x ∈ I, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I :=
    fun _ hx y _ ↦ hI.bracket_mem_right hx y
  let _ := LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbr
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LieSuperalgebra.mem_centerSubmodule_iff] at hx
  have hxZ : (x : L) ∈ LieSuperalgebra.centerSubmodule ℒ := by
    rw [LieSuperalgebra.mem_centerSubmodule_iff]
    intro y
    have hy : y ∈ I ⊔ J := hsup ▸ trivial
    rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    have h1 : LieSuperalgebra.bracket ℒ (x : L) a = 0 :=
      congrArg Subtype.val (hx ⟨a, ha⟩)
    have h2 : LieSuperalgebra.bracket ℒ (x : L) b = 0 :=
      (Submodule.mem_bot R).mp <| hcomm ▸ bracket_mem_bracketSubmodule ℒ x.2 hb
    rw [h1, h2, add_zero]
  exact Subtype.ext <| (Submodule.mem_bot R).mp (hZ ▸ hxZ)

/-- When `L = I ⊔ J` with `[I, J] = ⊥`, any graded ideal of `I` pushes forward to a graded ideal
of `L`. -/
theorem isGradedIdeal_map_subtype_of_bracket_eq_bot
    {I J : Submodule R L} (hI : IsGradedIdeal ℒ 𝔏 I) (hsup : I ⊔ J = ⊤)
    (hcomm : bracketSubmodule ℒ I J = ⊥) {K : Submodule R ↥I} :
    let _ := Superalgebra.decompositionSubGrading ℒ hI.isGradedSubmodule
    let _ := decompositionSubGroupGrading 𝔏 hI.isHomogeneous
    let hbr : ∀ x ∈ I, ∀ y ∈ I, LieSuperalgebra.bracket ℒ x y ∈ I :=
      fun _ hx y _ ↦ hI.bracket_mem_right hx y
    let _ := LieSuperalgebra.subalgebra ℒ hI.isGradedSubmodule hbr
    IsGradedIdeal (Superalgebra.subGrading ℒ I) (subGroupGrading 𝔏 I) K →
      IsGradedIdeal ℒ 𝔏 (K.map I.subtype) := by
  intro _ _ _ _ hK
  refine ⟨fun x hx y ↦ ?_, fun g x hx ↦ ?_, fun i x hx ↦ ?_⟩
  · rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
    have hy : y ∈ I ⊔ J := hsup ▸ trivial
    rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    have h1 : LieSuperalgebra.bracket ℒ (x' : L) a ∈ K.map I.subtype :=
      Submodule.mem_map.mpr ⟨_, hK.1 x' hx' ⟨a, ha⟩, rfl⟩
    have h2 : LieSuperalgebra.bracket ℒ (x' : L) b = 0 :=
      (Submodule.mem_bot R).mp <| hcomm ▸ bracket_mem_bracketSubmodule ℒ x'.2 hb
    simp only [Submodule.coe_subtype]
    rw [h2, add_zero]
    exact h1
  · rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
    refine Submodule.mem_map.mpr
      ⟨(DirectSum.decompose (subGroupGrading 𝔏 I) x' g : ↥I), hK.isHomogeneous g hx', ?_⟩
    exact coe_decompose_subGroupGrading 𝔏 I g x'
  · rcases Submodule.mem_map.mp hx with ⟨x', hx', rfl⟩
    refine Submodule.mem_map.mpr ⟨proj (Superalgebra.subGrading ℒ I) i x',
      hK.isGradedSubmodule i x' hx', ?_⟩
    exact Superalgebra.coe_proj_subGrading ℒ i x'

end SubGroupGradingIdeal

end Papers.arxiv_2403_08494

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kishan Dayaram, Amartya Goswami, Zurab
   Janelidze, "Isbell's subfactor projections in a noetherian form", arXiv:2408.05731,
   https://arxiv.org/abs/2408.05731. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.NoetherianForm.HomomorphismInduction
public import Papers.arxiv_2408_05731.Subfactors
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Preliminaries on Noetherian Forms (`DGJ`, Section 2)

This module formalizes the Section 2 background material, axioms, and observations from Dayaram,
Goswami, and Janelidze, *Isbell's subfactor projections in a noetherian form* (`arXiv:2408.05731`,
Section 2, `SecA`), on the canonical `PaperLib.CategoryTheory.NoetherianForm` carriers inside
`namespace Papers.arxiv_2408_05731`:

1. **Forms, Axiom (D), kernels/images, duality, and Axiom (A)**:
   - `subRel_trans`: transitivity of `SubRel` along composition (`W ⊆_g X ⊆_f Y → W ⊆_{g ≫ f} Y`).
   - `axD_galois`, `axD_galoisConnection`, `axD_dirImage_unique`, `axD_invImage_unique`,
     `axD_comp`, `axD_id`: Axiom (D) and derived inverse-image composition/identity identities.
   - `ker_of_isIso`, `im_of_isIso`: kernels and images of isomorphisms derived from Axiom (D).
   - `dual_subRel_iff`, `dual_fiber_le_iff`, `dual_dirImage_op`, `dual_invImage_op`,
     `dual_ker_op`, `dual_im_op`, `dual_isNormal_op_iff`, `dual_isConormal_op_iff`: functorial
     duality (`Table 1`).
   - `axA_modularity`: modular reciprocity identities of Axiom (A).
2. **Lattice Isomorphism Theorem, Frobenius reciprocity, RML, and subset modular law**:
   - `lit_orderIso`, sublattice closure (`lit_Icc_ker_closed`, `lit_Icc_im_closed`), and order
     preservation (`lit_dirImage_*`, `lit_invImage_*`).
   - `frobenius_reciprocity_conormal` (`EquB`) and `dual_frobenius_reciprocity_normal`.
   - `rml_left`, `rml_right`: Restricted Modular Law (`Theorem RML`).
   - `subset_modular_law` (`EquC`): `X ⊆ Z → X * (Y ∩ Z) = (X * Y) ∩ Z` for subsets `X, Y` and
     subgroup `Z` of a group `G`.
3. **Axiom (F), Axiom (B), embeddings/projections, `HIT`, and `UIT`**:
   - `axF_factorization`, `axB_normal_sup`, `axB_conormal_inf`, `isEmbed_equivalences`,
     `isProj_equivalences`, `isConormal_invImage_of_isEmbed`, `isNormal_dirImage_of_isProj`.
   - `hit_unique`, `hit_iff`, `hit` (`Theorem HIT`) and `uit_unique`, `uit_iff`, `uit`
     (`Corollary UIT`).
4. **Relative normality lemmas and Less Restricted Modular Law (`RML2`)**:
   - `lem_meet_nor`, `lem_meet_nor_of_le`, `lem_join_nor`, `lem_join_nor_of_le`.
   - `rml2_left`, `rml2_right` (`Corollary RML2`).

(The subfactor quotient zigzag `EquH` and subgroup-chasing lemma `LemA` from Section 2 are
formalized in `Papers.arxiv_2408_05731.Subfactors`.)
-/

public section

namespace Papers.arxiv_2408_05731

open CategoryTheory CategoryTheory.Functor CategoryTheory.NoetherianForm Category Opposite
open scoped CategoryTheory.NoetherianForm

universe v₁ u₁ v₂ u₂ u

/-! ### 1. Forms, Axiom (D), Kernels/Images, Functorial Duality, and Axiom (A) -/

section FormAndAxD

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞] (F : 𝒳 ⥤ 𝒞)

/-- Composition transitivity of `SubRel`: `W ⊆_g X → X ⊆_f Y → W ⊆_{g ≫ f} Y`. -/
lemma subRel_trans {E G H : 𝒞} {g : E ⟶ G} {f : G ⟶ H}
    {W : Fiber F E} {X : Fiber F G} {Y : Fiber F H}
    (hg : F.SubRel g W X) (hf : F.SubRel f X Y) : F.SubRel (g ≫ f) W Y :=
  SubRel.comp hg hf

/-- Functorial duality for `SubRel` (`Table 1`):
`X ⊆_{f.op} Y ↔ (fiberOfOp Y) ⊆_f (fiberOfOp X)`. -/
lemma dual_subRel_iff {G H : 𝒞} (f : H ⟶ G)
    (X : Fiber F.op (op G)) (Y : Fiber F.op (op H)) :
    F.op.SubRel f.op X Y ↔ F.SubRel f (fiberOfOp Y) (fiberOfOp X) :=
  subRel_op_iff F f X Y

section FaithfulAmnestic

variable [F.Faithful] [F.IsAmnestic]

/-- Functorial duality reverses fiber inclusion (`Table 1`). -/
lemma dual_fiber_le_iff {G : 𝒞} {X Y : Fiber F G} :
    fiberToOp Y ≤ fiberToOp X ↔ X ≤ Y :=
  (fiberOpOrderIso F G).symm.le_iff_le (x := OrderDual.toDual Y) (y := OrderDual.toDual X)

end FaithfulAmnestic

section GaloisFormSection

variable [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm]

/-- **Axiom (D)** (`AxD`): characterizing equivalences for `dirImage` and `invImage`. -/
theorem axD_galois {G H : 𝒞} (f : G ⟶ H) (X : Fiber F G) (Y : Fiber F H) :
    (F.dirImage f X ≤ Y ↔ F.SubRel f X Y) ∧ (F.SubRel f X Y ↔ X ≤ F.invImage f Y) :=
  ⟨F.dirImage_le_iff, F.le_invImage_iff.symm⟩

/-- Monotone Galois connection `F.dirImage f ⊣ F.invImage f` induced by Axiom (D). -/
lemma axD_galoisConnection {G H : 𝒞} (f : G ⟶ H) :
    GaloisConnection (F.dirImage f) (F.invImage f) :=
  F.galoisConnection_dirImage_invImage f

/-- Uniqueness of direct image from the Axiom (D) characterizing equivalence. -/
lemma axD_dirImage_unique {G H : 𝒞} (f : G ⟶ H) (d : Fiber F G → Fiber F H)
    (hd : ∀ X Y, d X ≤ Y ↔ F.SubRel f X Y) : d = F.dirImage f :=
  F.dirImage_unique f d hd

/-- Uniqueness of inverse image from the Axiom (D) characterizing equivalence. -/
lemma axD_invImage_unique {G H : 𝒞} (f : G ⟶ H) (u : Fiber F H → Fiber F G)
    (hu : ∀ X Y, F.SubRel f X Y ↔ X ≤ u Y) : u = F.invImage f :=
  F.invImage_unique f u hu

/-- **Axiom (D)** composition law for direct images and derived composition law for inverse
images. -/
theorem axD_comp {E G H : 𝒞} (g : E ⟶ G) (f : G ⟶ H) (W : Fiber F E) (Y : Fiber F H) :
    F.dirImage (g ≫ f) W = F.dirImage f (F.dirImage g W) ∧
      F.invImage (g ≫ f) Y = F.invImage g (F.invImage f Y) :=
  ⟨F.dirImage_comp g f W, F.invImage_comp g f Y⟩

/-- **Axiom (D)** identity law for direct images and derived identity law for inverse images. -/
theorem axD_id (G : 𝒞) (X : Fiber F G) :
    F.dirImage (𝟙 G) X = X ∧ F.invImage (𝟙 G) X = X :=
  ⟨F.dirImage_id X, F.invImage_id X⟩

/-- Dual direct image under `F.op` corresponds to inverse image under `F`. -/
lemma dual_dirImage_op {G H : 𝒞} (f : H ⟶ G) (X : Fiber F G) :
    F.op.dirImage f.op (fiberToOp X) = fiberToOp (F.invImage f X) :=
  dirImage_op F f X

/-- Dual inverse image under `F.op` corresponds to direct image under `F`. -/
lemma dual_invImage_op {G H : 𝒞} (f : H ⟶ G) (Y : Fiber F H) :
    F.op.invImage f.op (fiberToOp Y) = fiberToOp (F.dirImage f Y) :=
  invImage_op F f Y

section BoundedLatticeSection

variable [F.IsBoundedLatticeFibers]

/-- Direct image preserves binary joins (`AxD` Galois connection property). -/
lemma axD_dirImage_sup {G H : 𝒞} (f : G ⟶ H) (X₁ X₂ : Fiber F G) :
    F.dirImage f (X₁ ⊔ X₂) = F.dirImage f X₁ ⊔ F.dirImage f X₂ :=
  F.dirImage_sup f X₁ X₂

/-- Inverse image preserves binary meets (`AxD` Galois connection property). -/
lemma axD_invImage_inf {G H : 𝒞} (f : G ⟶ H) (Y₁ Y₂ : Fiber F H) :
    F.invImage f (Y₁ ⊓ Y₂) = F.invImage f Y₁ ⊓ F.invImage f Y₂ :=
  F.invImage_inf f Y₁ Y₂

/-- The kernel of an isomorphism is `⊥`, derived directly from Axiom (D) without modularity. -/
theorem ker_of_isIso {G H : 𝒞} (e : G ⟶ H) [IsIso e] : F.ker e = ⊥ := by
  refine le_bot_iff.1 ?_
  have hle : (⊥ : Fiber F H) ≤ F.invImage (CategoryTheory.inv e) ⊥ := bot_le
  have hmono := F.invImage_mono e hle
  rwa [← F.invImage_comp, IsIso.hom_inv_id, F.invImage_id] at hmono

/-- The image of an isomorphism is `⊤`, derived directly from Axiom (D) without modularity. -/
theorem im_of_isIso {G H : 𝒞} (e : G ⟶ H) [IsIso e] : F.im e = ⊤ := by
  refine top_le_iff.1 ?_
  have hle : F.dirImage (CategoryTheory.inv e) ⊤ ≤ (⊤ : Fiber F G) := le_top
  have hmono := F.dirImage_mono e hle
  rwa [← F.dirImage_comp, IsIso.inv_hom_id, F.dirImage_id] at hmono

/-- Kernel under functorial duality `F.op` swaps with image under `F`. -/
lemma dual_ker_op {G H : 𝒞} (f : H ⟶ G) : F.op.ker f.op = fiberToOp (F.im f) :=
  ker_op F f

/-- Image under functorial duality `F.op` swaps with kernel under `F`. -/
lemma dual_im_op {G H : 𝒞} (f : H ⟶ G) : F.op.im f.op = fiberToOp (F.ker f) :=
  im_op F f

/-- Normality in `F.op` corresponds to conormality in `F`. -/
lemma dual_isNormal_op_iff {G : 𝒞} (X : Fiber F G) :
    F.op.IsNormal (fiberToOp X) ↔ F.IsConormal X :=
  isNormal_op_iff F X

/-- Conormality in `F.op` corresponds to normality in `F`. -/
lemma dual_isConormal_op_iff {G : 𝒞} (X : Fiber F G) :
    F.op.IsConormal (fiberToOp X) ↔ F.IsNormal X :=
  isConormal_op_iff F X

/-- An embedding associated to a conormal subgroup `X` has image `X`. -/
lemma isEmbedAt_im_eq {G D : 𝒞} {X : Fiber F G} {ι : D ⟶ G}
    (hι : F.IsEmbedAt X ι) (hX : F.IsConormal X) : F.im ι = X :=
  hι.im_eq F hX

/-- A projection associated to a normal subgroup `X` has kernel `X`. -/
lemma isProjAt_ker_eq {G Q : 𝒞} {X : Fiber F G} {π : G ⟶ Q}
    (hπ : F.IsProjAt X π) (hX : F.IsNormal X) : F.ker π = X :=
  hπ.ker_eq F hX

end BoundedLatticeSection

end GaloisFormSection

end FormAndAxD

/-! ### 2. Axiom (A), Lattice Isomorphism Theorem, Frobenius Reciprocity, RML, and `EquC` -/

section ModularFormSection

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞] (F : 𝒳 ⥤ 𝒞)
  [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers] [F.IsModularForm]

/-- **Axiom (A)** (`AxA`): modular reciprocity identities for every morphism `f : G ⟶ H`. -/
theorem axA_modularity {G H : 𝒞} (f : G ⟶ H) (X : Fiber F G) (Y : Fiber F H) :
    F.invImage f (F.dirImage f X) = X ⊔ F.ker f ∧
      F.dirImage f (F.invImage f Y) = Y ⊓ F.im f :=
  ⟨F.invImage_dirImage f X, F.dirImage_invImage f Y⟩

/-- **Lattice Isomorphism Theorem** (`Theorem LIT`): `F.dirImage f` and `F.invImage f` induce an
order isomorphism between `Set.Icc (F.ker f) ⊤` and `Set.Icc (⊥ : Fiber F H) (F.im f)`. -/
@[expose]
noncomputable def lit_orderIso {G H : 𝒞} (f : G ⟶ H) :
    Set.Icc (F.ker f) ⊤ ≃o Set.Icc (⊥ : Fiber F H) (F.im f) :=
  F.fiberIntervalOrderIso f

/-- Evaluation of `lit_orderIso`. -/
@[simp]
lemma lit_orderIso_apply {G H : 𝒞} (f : G ⟶ H) (X : Set.Icc (F.ker f) ⊤) :
    (lit_orderIso F f X : Fiber F H) = F.dirImage f X.1 := rfl

/-- Evaluation of `(lit_orderIso F f).symm`. -/
@[simp]
lemma lit_orderIso_symm_apply {G H : 𝒞} (f : G ⟶ H)
    (Y : Set.Icc (⊥ : Fiber F H) (F.im f)) :
    ((lit_orderIso F f).symm Y : Fiber F G) = F.invImage f Y.1 := rfl

omit [F.IsModularForm] in
/-- The upper interval `[F.ker f, ⊤]` is closed under meets and joins. -/
lemma lit_Icc_ker_closed {G H : 𝒞} (f : G ⟶ H) {X₁ X₂ : Fiber F G}
    (h₁ : X₁ ∈ Set.Icc (F.ker f) ⊤) (h₂ : X₂ ∈ Set.Icc (F.ker f) ⊤) :
    X₁ ⊓ X₂ ∈ Set.Icc (F.ker f) ⊤ ∧ X₁ ⊔ X₂ ∈ Set.Icc (F.ker f) ⊤ :=
  ⟨⟨le_inf h₁.1 h₂.1, le_top⟩, ⟨h₁.1.trans le_sup_left, le_top⟩⟩

omit [F.IsModularForm] in
/-- The lower interval `[⊥, F.im f]` is closed under meets and joins. -/
lemma lit_Icc_im_closed {G H : 𝒞} (f : G ⟶ H) {Y₁ Y₂ : Fiber F H}
    (h₁ : Y₁ ∈ Set.Icc (⊥ : Fiber F H) (F.im f))
    (h₂ : Y₂ ∈ Set.Icc (⊥ : Fiber F H) (F.im f)) :
    Y₁ ⊓ Y₂ ∈ Set.Icc (⊥ : Fiber F H) (F.im f) ∧
      Y₁ ⊔ Y₂ ∈ Set.Icc (⊥ : Fiber F H) (F.im f) :=
  ⟨⟨bot_le, inf_le_left.trans h₁.2⟩, ⟨bot_le, sup_le h₁.2 h₂.2⟩⟩

/-- In `Theorem LIT`, `F.dirImage f` preserves binary meets on `[F.ker f, ⊤]`. -/
lemma lit_dirImage_inf {G H : 𝒞} (f : G ⟶ H) {X₁ X₂ : Fiber F G}
    (h₁ : F.ker f ≤ X₁) (h₂ : F.ker f ≤ X₂) :
    F.dirImage f (X₁ ⊓ X₂) = F.dirImage f X₁ ⊓ F.dirImage f X₂ :=
  F.dirImage_inf_of_ker_le f h₁ h₂

omit [F.IsModularForm] in
/-- In `Theorem LIT`, `F.dirImage f` preserves binary joins. -/
lemma lit_dirImage_sup {G H : 𝒞} (f : G ⟶ H) (X₁ X₂ : Fiber F G) :
    F.dirImage f (X₁ ⊔ X₂) = F.dirImage f X₁ ⊔ F.dirImage f X₂ :=
  F.dirImage_sup f X₁ X₂

omit [F.IsModularForm] in
/-- In `Theorem LIT`, `F.invImage f` preserves binary meets. -/
lemma lit_invImage_inf {G H : 𝒞} (f : G ⟶ H) (Y₁ Y₂ : Fiber F H) :
    F.invImage f (Y₁ ⊓ Y₂) = F.invImage f Y₁ ⊓ F.invImage f Y₂ :=
  F.invImage_inf f Y₁ Y₂

/-- In `Theorem LIT`, `F.invImage f` preserves binary joins on `[⊥, F.im f]`. -/
lemma lit_invImage_sup {G H : 𝒞} (f : G ⟶ H) {Y₁ Y₂ : Fiber F H}
    (h₁ : Y₁ ≤ F.im f) (h₂ : Y₂ ≤ F.im f) :
    F.invImage f (Y₁ ⊔ Y₂) = F.invImage f Y₁ ⊔ F.invImage f Y₂ :=
  F.invImage_sup_of_le_im f h₁ h₂

/-- **Frobenius reciprocity** (`EquB`) for a conormal subgroup `X`. -/
theorem frobenius_reciprocity_conormal {G H : 𝒞} (f : G ⟶ H)
    {X : Fiber F G} (hX : F.IsConormal X) (Y : Fiber F H) :
    F.dirImage f (F.invImage f Y ⊓ X) = Y ⊓ F.dirImage f X :=
  F.dirImage_invImage_inf_of_isConormal f hX Y

/-- **Dual Frobenius reciprocity** for a normal subgroup `Y`. -/
theorem dual_frobenius_reciprocity_normal {G H : 𝒞} (f : G ⟶ H)
    (X : Fiber F G) {Y : Fiber F H} (hY : F.IsNormal Y) :
    F.invImage f (F.dirImage f X ⊔ Y) = X ⊔ F.invImage f Y :=
  F.invImage_dirImage_sup_of_isNormal f X hY

/-- **Restricted Modular Law** (`Theorem RML`, first half): if `Y` is normal and `Z` is conormal,
then `X ≤ Z → (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z)`. -/
theorem rml_left {G : 𝒞} {X Y Z : Fiber F G}
    (hY : F.IsNormal Y) (hZ : F.IsConormal Z) (hXZ : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) :=
  F.restrictedModularLaw_left hY hZ hXZ

/-- **Restricted Modular Law** (`Theorem RML`, second half): if `Y` is conormal and `X` is normal,
then `X ≤ Z → (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z)`. -/
theorem rml_right {G : 𝒞} {X Y Z : Fiber F G}
    (hY : F.IsConormal Y) (hX : F.IsNormal X) (hXZ : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) :=
  F.restrictedModularLaw_right hY hX hXZ

end ModularFormSection

section SubsetModularLaw

open scoped Pointwise

/-- **Subset modular law** (`EquC`): for subsets `X, Y : Set G` and a subgroup `Z : Subgroup G`
with `X ⊆ Z`, we have `X * (Y ∩ Z) = (X * Y) ∩ Z`. -/
theorem subset_modular_law {G : Type u} [Group G] {X Y : Set G} {Z : Subgroup G}
    (hXZ : X ⊆ (Z : Set G)) : X * (Y ∩ (Z : Set G)) = (X * Y) ∩ (Z : Set G) := by
  ext g
  simp only [Set.mem_inter_iff, Set.mem_mul, SetLike.mem_coe]
  constructor
  · rintro ⟨x, hx, y, ⟨hyY, hyZ⟩, rfl⟩
    exact ⟨⟨x, hx, y, hyY, rfl⟩, Z.mul_mem (hXZ hx) hyZ⟩
  · rintro ⟨⟨x, hx, y, hyY, rfl⟩, hxyZ⟩
    exact ⟨x, hx, y, ⟨hyY, (Z.mul_mem_cancel_left (hXZ hx)).1 hxyZ⟩, rfl⟩

end SubsetModularLaw

/-! ### 3. Axiom (F), Axiom (B), Embeddings/Projections, `HIT`, and `UIT` -/

section NoetherianFormSection

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞] (F : 𝒳 ⥤ 𝒞)
  [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers] [F.IsModularForm]
  [F.IsNoetherianForm]

/-- **Axiom (F)** (`AxF`): every morphism `f : G ⟶ H` factorizes as `π ≫ h.hom ≫ ι = f` through
a projection `π` associated to `F.ker f`, an isomorphism `h`, and an embedding `ι` associated to
`F.im f`. -/
theorem axF_factorization {G H : 𝒞} (f : G ⟶ H) :
    ∃ (Q I : 𝒞) (π : G ⟶ Q) (h : Q ≅ I) (ι : I ⟶ H),
      F.IsProjAt (F.ker f) π ∧ F.IsEmbedAt (F.im f) ι ∧ π ≫ h.hom ≫ ι = f :=
  IsNoetherianForm.exists_factorization (F := F) f

/-- **Axiom (B)** (`AxB`, first half): the join of two normal subgroups is normal. -/
theorem axB_normal_sup {G : 𝒞} {X Y : Fiber F G}
    (hX : F.IsNormal X) (hY : F.IsNormal Y) : F.IsNormal (X ⊔ Y) :=
  IsNoetherianForm.isNormal_sup hX hY

/-- **Axiom (B)** (`AxB`, second half): the meet of two conormal subgroups is conormal. -/
theorem axB_conormal_inf {G : 𝒞} {X Y : Fiber F G}
    (hX : F.IsConormal X) (hY : F.IsConormal Y) : F.IsConormal (X ⊓ Y) :=
  IsNoetherianForm.isConormal_inf hX hY

/-- Equivalent characterizations of an embedding `ι : D ⟶ G` (`DGJ`, Section 2): `F.ker ι = ⊥`,
injectivity of `F.dirImage ι`, surjectivity of `F.invImage ι`, and `F.dirImage ι` being right
inverse to `F.invImage ι`. -/
lemma isEmbed_iff_invImage_dirImage_eq {D G : 𝒞} (ι : D ⟶ G) :
    F.IsEmbed ι ↔ ∀ X : Fiber F D, F.invImage ι (F.dirImage ι X) = X :=
  ⟨fun h X ↦ h.invImage_dirImage_eq F X,
    fun h ↦ (F.isEmbed_iff_dirImage_injective ι).2 (Function.LeftInverse.injective h)⟩

theorem isEmbed_equivalences {D G : 𝒞} (ι : D ⟶ G) :
    (F.IsEmbed ι ↔ F.ker ι = ⊥) ∧
      (F.IsEmbed ι ↔ Function.Injective (F.dirImage ι)) ∧
      (F.IsEmbed ι ↔ Function.Surjective (F.invImage ι)) ∧
      (F.IsEmbed ι ↔ ∀ X : Fiber F D, F.invImage ι (F.dirImage ι X) = X) :=
  ⟨F.isEmbed_iff_ker_eq_bot ι, F.isEmbed_iff_dirImage_injective ι,
    F.isEmbed_iff_invImage_surjective ι, isEmbed_iff_invImage_dirImage_eq F ι⟩

/-- Equivalent characterizations of a projection `π : G ⟶ Q` (`DGJ`, Section 2): `F.im π = ⊤`,
surjectivity of `F.dirImage π`, injectivity of `F.invImage π`, and `F.dirImage π` being left
inverse to `F.invImage π`. -/
lemma isProj_iff_dirImage_invImage_eq {G Q : 𝒞} (π : G ⟶ Q) :
    F.IsProj π ↔ ∀ Y : Fiber F Q, F.dirImage π (F.invImage π Y) = Y :=
  ⟨fun h Y ↦ h.dirImage_invImage_eq F Y,
    fun h ↦ (F.isProj_iff_invImage_injective π).2 (Function.LeftInverse.injective h)⟩

theorem isProj_equivalences {G Q : 𝒞} (π : G ⟶ Q) :
    (F.IsProj π ↔ F.im π = ⊤) ∧
      (F.IsProj π ↔ Function.Surjective (F.dirImage π)) ∧
      (F.IsProj π ↔ Function.Injective (F.invImage π)) ∧
      (F.IsProj π ↔ ∀ Y : Fiber F Q, F.dirImage π (F.invImage π Y) = Y) :=
  ⟨F.isProj_iff_im_eq_top π, F.isProj_iff_dirImage_surjective π,
    F.isProj_iff_invImage_injective π, isProj_iff_dirImage_invImage_eq F π⟩

omit [F.IsModularForm] [F.IsNoetherianForm] in
/-- Every isomorphism is both an embedding and a projection. -/
lemma isEmbed_and_isProj_of_isIso {G H : 𝒞} (e : G ⟶ H) [IsIso e] :
    F.IsEmbed e ∧ F.IsProj e :=
  ⟨F.isEmbed_of_isIso e, F.isProj_of_isIso e⟩

/-- Embeddings and projections are closed under composition. -/
lemma isEmbed_and_isProj_comp {A B C : 𝒞} {f : A ⟶ B} {g : B ⟶ C} :
    (F.IsEmbed f → F.IsEmbed g → F.IsEmbed (f ≫ g)) ∧
      (F.IsProj f → F.IsProj g → F.IsProj (f ≫ g)) :=
  ⟨fun h₁ h₂ ↦ h₁.comp F h₂, fun h₁ h₂ ↦ h₁.comp F h₂⟩

/-- The inverse image of a conormal subgroup along an embedding is conormal. -/
theorem isConormal_invImage_of_isEmbed {D G : 𝒞} {ι : D ⟶ G}
    (hι : F.IsEmbed ι) {Y : Fiber F G} (hY : F.IsConormal Y) :
    F.IsConormal (F.invImage ι Y) :=
  hY.invImage_of_isEmbed F hι

/-- The direct image of a normal subgroup along a projection is normal. -/
theorem isNormal_dirImage_of_isProj {G Q : 𝒞} {π : G ⟶ Q}
    (hπ : F.IsProj π) {X : Fiber F G} (hX : F.IsNormal X) :
    F.IsNormal (F.dirImage π X) :=
  hX.dirImage_of_isProj F hπ

/-- Uniqueness of morphisms induced by a zigzag. -/
theorem hit_unique {G H : 𝒞} {z : Zigzag 𝒞 G H} {φ₁ φ₂ : G ⟶ H}
    (h₁ : z.Induces F φ₁) (h₂ : z.Induces F φ₂) : φ₁ = φ₂ :=
  Zigzag.induces_unique F h₁ h₂

/-- **Homomorphism Induction Theorem** (`Theorem HIT`, existence criterion): a zigzag `z` induces
a morphism if and only if forward chasing `⊥` gives `⊥` and backward chasing `⊤` gives `⊤`. -/
theorem hit_iff {G H : 𝒞} (z : Zigzag 𝒞 G H) :
    (∃ φ : G ⟶ H, z.Induces F φ) ↔
      Zigzag.chaseFwd F z ⊥ = ⊥ ∧ Zigzag.chaseBwd F z ⊤ = ⊤ :=
  Zigzag.exists_induces_iff F z

/-- **Homomorphism Induction Theorem** (`Theorem HIT`): if forward chasing `⊥` gives `⊥` and
backward chasing `⊤` gives `⊤`, then `z` induces a unique morphism `φ : G ⟶ H`, and forward and
backward chasing along `z` coincide with `F.dirImage φ` and `F.invImage φ`. -/
theorem hit {G H : 𝒞} (z : Zigzag 𝒞 G H)
    (hbot : Zigzag.chaseFwd F z ⊥ = ⊥) (htop : Zigzag.chaseBwd F z ⊤ = ⊤) :
    ∃! φ : G ⟶ H, z.Induces F φ ∧
      (∀ X : Fiber F G, Zigzag.chaseFwd F z X = F.dirImage φ X) ∧
      (∀ Y : Fiber F H, Zigzag.chaseBwd F z Y = F.invImage φ Y) :=
  Zigzag.homomorphismInduction F z hbot htop

/-- Uniqueness of isomorphisms induced by a zigzag. -/
theorem uit_unique {G H : 𝒞} {z : Zigzag 𝒞 G H} {e₁ e₂ : G ≅ H}
    (h₁ : z.InducesIso F e₁) (h₂ : z.InducesIso F e₂) : e₁ = e₂ :=
  Zigzag.inducesIso_unique F h₁ h₂

/-- **Universal Isomorphism Theorem** (`Corollary UIT`, existence criterion): a zigzag `z` induces
an isomorphism if and only if forward and backward chasing preserve `[⊥, ⊤]` endpoints. -/
theorem uit_iff {G H : 𝒞} (z : Zigzag 𝒞 G H) :
    (∃ e : G ≅ H, z.InducesIso F e) ↔
      (Zigzag.chaseFwd F z ⊥ = ⊥ ∧ Zigzag.chaseFwd F z ⊤ = ⊤) ∧
      (Zigzag.chaseBwd F z ⊥ = ⊥ ∧ Zigzag.chaseBwd F z ⊤ = ⊤) :=
  Zigzag.exists_inducesIso_iff F z

/-- **Universal Isomorphism Theorem** (`Corollary UIT`): if forward and backward chasing along `z`
preserve both `⊥` and `⊤`, then `z` induces a unique isomorphism `e : G ≅ H`. -/
theorem uit {G H : 𝒞} (z : Zigzag 𝒞 G H)
    (hfwd : Zigzag.chaseFwd F z ⊥ = ⊥ ∧ Zigzag.chaseFwd F z ⊤ = ⊤)
    (hbwd : Zigzag.chaseBwd F z ⊥ = ⊥ ∧ Zigzag.chaseBwd F z ⊤ = ⊤) :
    ∃! e : G ≅ H, z.InducesIso F e :=
  Zigzag.universalIsomorphism F z hfwd hbwd

/-! ### 4. Relative Normality Lemmas and Less Restricted Modular Law (`RML2`) -/

/-- `Lemma meet nor`: if `W ◁ X` and `Y` is conormal, then `W ⊓ Y ◁ X ⊓ Y`. -/
theorem lem_meet_nor {G : 𝒞} {W X Y : Fiber F G}
    (hWX : F.IsRelNormal W X) (hY : F.IsConormal Y) :
    F.IsRelNormal (W ⊓ Y) (X ⊓ Y) :=
  hWX.inf_left F hY

/-- `Lemma meet nor` specialization: if `W ◁ X`, `W ≤ Y ≤ X`, and `Y` is conormal, then
`W ◁ Y`. -/
theorem lem_meet_nor_of_le {G : 𝒞} {W X Y : Fiber F G}
    (hWX : F.IsRelNormal W X) (hWY : W ≤ Y) (hYX : Y ≤ X) (hY : F.IsConormal Y) :
    F.IsRelNormal W Y :=
  hWX.of_le F hWY hYX hY

/-- `Lemma join nor`: if `W ◁ X` and `Y ◁ X ⊔ Y`, then `W ⊔ Y ◁ X ⊔ Y`. -/
theorem lem_join_nor {G : 𝒞} {W X Y : Fiber F G}
    (hWX : F.IsRelNormal W X) (hY : F.IsRelNormal Y (X ⊔ Y)) :
    F.IsRelNormal (W ⊔ Y) (X ⊔ Y) :=
  hWX.sup F hY

/-- `Lemma join nor` specialization: if `W ◁ X` and `Y ◁ X`, then `W ⊔ Y ◁ X`. -/
theorem lem_join_nor_of_le {G : 𝒞} {W X Y : Fiber F G}
    (hWX : F.IsRelNormal W X) (hYX : F.IsRelNormal Y X) :
    F.IsRelNormal (W ⊔ Y) X :=
  hWX.sup_of_le F hYX

/-- **Less Restricted Modular Law** (`Corollary RML2`, first half): if `Y ◁ S`, `Z ≤ S`, and `Z`
is conormal, then `X ≤ Z → (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z)`. -/
theorem rml2_left {G : 𝒞} {X Y Z S : Fiber F G}
    (hYS : F.IsRelNormal Y S) (hZS : Z ≤ S) (hZ : F.IsConormal Z) (hXZ : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) :=
  F.lessRestrictedModularLaw_left hYS hZS hZ hXZ

/-- **Less Restricted Modular Law** (`Corollary RML2`, second half): if `Y` is conormal, `Y ≤ S`,
`Z ≤ S`, and `X ◁ S`, then `X ≤ Z → (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z)`. -/
theorem rml2_right {G : 𝒞} {X Y Z S : Fiber F G}
    (hY : F.IsConormal Y) (hYS : Y ≤ S) (hZS : Z ≤ S) (hXS : F.IsRelNormal X S)
    (hXZ : X ≤ Z) : (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) :=
  F.lessRestrictedModularLaw_right hY hYS hZS hXS hXZ

end NoetherianFormSection

end Papers.arxiv_2408_05731

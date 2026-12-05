module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Linckelmann, "The operad of Latin
   hypercubes", arXiv:2402.19077 (v2), https://arxiv.org/abs/2402.19077v2, DOI:
   https://doi.org/10.1017/S0017089525000047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Papers.arxiv_2402_19077.Basic

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Graph Sections, Normalization of Latin Hypercubes, and Monoidal Slicing

Formalizes graph sections `prodGraph`, the Latin-hypercube endomorphism subset `latinHomSet`,
coordinate-dropping section normalization, the unique graph-section representation of Latin
hypercubes and equivalence between isomorphism classes and `latinHomSet`, and coordinate-slicing
via pullbacks in Cartesian monoidal categories (`arXiv:2402.19077v2`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2402_19077.prodGraph`, `Papers.arxiv_2402_19077.prodGraph_def`,
  `Papers.arxiv_2402_19077.prodGraph_comp_π_castSucc`,
  `Papers.arxiv_2402_19077.prodGraph_comp_π_last`,
  `Papers.arxiv_2402_19077.prodGraph_comp_dropProj_last`,
  `Papers.arxiv_2402_19077.latinHomSet`, `Papers.arxiv_2402_19077.latinHomSet_def`,
  `Papers.arxiv_2402_19077.mem_latinHomSet_iff`,
  `Papers.arxiv_2402_19077.latinHomSet_zero_eq_empty`: graph sections of morphisms
  `(∏ᶜ fun _ : Fin d ↦ X) ⟶ X` and the subset of Latin-hypercube morphisms.
- `Papers.arxiv_2402_19077.normalizeIso`,
  `Papers.arxiv_2402_19077.normalizeSection`,
  `Papers.arxiv_2402_19077.isLatinHypercube_normalizeSection`,
  `Papers.arxiv_2402_19077.normalizeSection_comp_dropProj`,
  `Papers.arxiv_2402_19077.normalizeIso_hom_comp_normalizeSection`,
  `Papers.arxiv_2402_19077.normalizeSection_comp_π_succAbove`,
  `Papers.arxiv_2402_19077.normalizeSection_comp_π_castSucc_of_lt`,
  `Papers.arxiv_2402_19077.normalizeSection_comp_π_succ_of_le`,
  `Papers.arxiv_2402_19077.existsUnique_section_dropProj`,
  `Papers.arxiv_2402_19077.normalizeSection_last_eq_prodGraph`,
  `Papers.arxiv_2402_19077.latinHypercubeClassEquivLatinHomSet`,
  `Papers.arxiv_2402_19077.existsUnique_prodGraph_of_isLatinHypercube`: unique section
  normalization of Latin hypercubes, graph-section representation, and bijection between
  isomorphism classes and `latinHomSet`.
- `Papers.arxiv_2402_19077.prodSnocConst`,
  `Papers.arxiv_2402_19077.isPullback_prodSnocConst_dropProj`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.slice_of_isPullback`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.slice_pullback`: pullback squares for
  appending a constant point `c : 𝟙_ C ⟶ X` and preservation of Latin hypercubes under slicing in
  Cartesian monoidal categories.
- `Papers.arxiv_2402_19077.permThreeMulHom`,
  `Papers.arxiv_2402_19077.permThreeMulHom_mem_latinHomSet`,
  `Papers.arxiv_2402_19077.latinHypercubeClassEquivLatinHomSet_symm_permThreeMulHom`,
  `Papers.arxiv_2402_19077.permThreeConstHom_not_mem_latinHomSet`,
  `Papers.arxiv_2402_19077.isLatinHypercube_finThreeAddSliceLam`,
  `Papers.arxiv_2402_19077.isLatinHypercube_pullback_finThreeAddSlice`: non-abelian
  `Equiv.Perm (Fin 3)` graph-section witnesses and a `d = 2` slicing witness on `Fin 3`.

## Source correspondence

Corresponds to `main.tex`:

- Definition `\label{CL-DEF}` (`lines 392-398`):
  `Papers.arxiv_2402_19077.prodGraph`, `Papers.arxiv_2402_19077.prodGraph_def`,
  `Papers.arxiv_2402_19077.prodGraph_comp_π_castSucc`,
  `Papers.arxiv_2402_19077.prodGraph_comp_π_last`,
  `Papers.arxiv_2402_19077.prodGraph_comp_dropProj_last`,
  `Papers.arxiv_2402_19077.latinHomSet`, `Papers.arxiv_2402_19077.latinHomSet_def`,
  `Papers.arxiv_2402_19077.mem_latinHomSet_iff`,
  `Papers.arxiv_2402_19077.latinHomSet_zero_eq_empty`.
- Proposition `\label{monoidalProp1}` (`lines 402-426`):
  `Papers.arxiv_2402_19077.normalizeIso`,
  `Papers.arxiv_2402_19077.normalizeSection`,
  `Papers.arxiv_2402_19077.isLatinHypercube_normalizeSection`,
  `Papers.arxiv_2402_19077.normalizeSection_comp_dropProj`,
  `Papers.arxiv_2402_19077.normalizeIso_hom_comp_normalizeSection`,
  `Papers.arxiv_2402_19077.normalizeSection_comp_π_succAbove`,
  `Papers.arxiv_2402_19077.normalizeSection_comp_π_castSucc_of_lt`,
  `Papers.arxiv_2402_19077.normalizeSection_comp_π_succ_of_le`,
  `Papers.arxiv_2402_19077.normalizeIso_eq_of_section_dropProj`,
  `Papers.arxiv_2402_19077.existsUnique_section_dropProj`.
- Corollary `\label{monoidalCor1}` (`lines 433-442`):
  `Papers.arxiv_2402_19077.existsUnique_section_dropProj`,
  `Papers.arxiv_2402_19077.section_last_eq_prodGraph`,
  `Papers.arxiv_2402_19077.prodGraph_injective`,
  `Papers.arxiv_2402_19077.normalizeSection_last_eq_prodGraph`,
  `Papers.arxiv_2402_19077.existsUnique_prodGraph_of_isLatinHypercube`,
  `Papers.arxiv_2402_19077.latinHypercubeClassEquivLatinHomSet`.
- Lemma `\label{monoidalLemma1}` (`lines 798-824`):
  `Papers.arxiv_2402_19077.prodSnocConst`,
  `Papers.arxiv_2402_19077.isPullback_prodSnocConst_dropProj`.
- Proposition `\label{monoidalProp2}` (`lines 828-856`):
  `Papers.arxiv_2402_19077.IsLatinHypercube.slice_of_isPullback`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.slice_pullback`.
-/

public section

namespace Papers.arxiv_2402_19077

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

section GraphSections

variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]

/-- The graph section `(∏ᶜ fun _ : Fin d ↦ X) ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X` associated to a
morphism `f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X`, acting as projections on the first `d` coordinates and
as `f` on the last coordinate. -/
noncomputable def prodGraph (X : C) {d : ℕ} (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    (∏ᶜ fun _ : Fin d ↦ X) ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X :=
  Pi.lift (Fin.lastCases f (Pi.π fun _ : Fin d ↦ X))

/-- Unfolding characterization of `prodGraph`. -/
lemma prodGraph_def (X : C) {d : ℕ} (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    prodGraph X f = Pi.lift (Fin.lastCases f (Pi.π fun _ : Fin d ↦ X)) := by
  rfl

/-- Projecting `prodGraph X f` onto coordinate `k.castSucc` recovers the `k`-th projection. -/
@[reassoc (attr := simp)]
lemma prodGraph_comp_π_castSucc (X : C) {d : ℕ} (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (k : Fin d) :
    prodGraph X f ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) k.castSucc = Pi.π (fun _ : Fin d ↦ X) k := by
  rw [prodGraph_def, Pi.lift_comp_π, Fin.lastCases_castSucc]

/-- Projecting `prodGraph X f` onto the last coordinate recovers `f`. -/
@[reassoc (attr := simp)]
lemma prodGraph_comp_π_last (X : C) {d : ℕ} (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    prodGraph X f ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d) = f := by
  rw [prodGraph_def, Pi.lift_comp_π, Fin.lastCases_last]

/-- `prodGraph X f` is a right inverse (section) of `dropProj X d (Fin.last d)`. -/
@[reassoc (attr := simp)]
lemma prodGraph_comp_dropProj_last (X : C) {d : ℕ} (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    prodGraph X f ≫ dropProj X d (Fin.last d) = 𝟙 (∏ᶜ fun _ : Fin d ↦ X) := by
  ext k
  rw [Category.assoc, dropProj_comp_π, Fin.succAbove_last_apply, prodGraph_comp_π_castSucc,
    Category.id_comp]

/-- `prodGraph X` is injective on morphisms `(∏ᶜ fun _ : Fin d ↦ X) ⟶ X`. -/
theorem prodGraph_injective (X : C) (d : ℕ) : Function.Injective (prodGraph X (d := d)) := by
  intro f g h
  have hlast := congrArg (· ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d)) h
  simpa only [prodGraph_comp_π_last] using hlast

/-- Two graph sections `prodGraph X f` and `prodGraph X g` coincide iff `f = g`. -/
@[simp]
theorem prodGraph_inj (X : C) {d : ℕ} (f g : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    prodGraph X f = prodGraph X g ↔ f = g :=
  (prodGraph_injective X d).eq_iff

/-- The subset `\CL_\CC(X^d, X)` of morphisms `f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X` whose graph
section `prodGraph X f` is a `d`-dimensional Latin hypercube over `X`. -/
def latinHomSet (X : C) (d : ℕ) : Set ((∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :=
  {f | IsLatinHypercube (prodGraph X f)}

/-- Unfolding characterization of `latinHomSet`. -/
lemma latinHomSet_def (X : C) (d : ℕ) :
    latinHomSet X d = {f | IsLatinHypercube (prodGraph X f)} := by
  rfl

/-- Membership characterization for `latinHomSet`. -/
@[simp, grind =]
theorem mem_latinHomSet_iff (X : C) (d : ℕ) (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    f ∈ latinHomSet X d ↔ IsLatinHypercube (prodGraph X f) := by
  rfl

/-- In dimension `0`, `latinHomSet X 0` is empty. -/
@[simp]
theorem latinHomSet_zero_eq_empty (X : C) : latinHomSet X 0 = ∅ := by
  ext f
  simp [not_isLatinHypercube_zero]

end GraphSections

section NormalizeSection

variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]

/-- The canonical isomorphism `L ≅ ∏ᶜ fun _ : Fin d ↦ X` induced by dropping coordinate `s` on a
Latin hypercube `lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X`. -/
noncomputable def normalizeIso {X L : C} {d : ℕ} {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (hlam : IsLatinHypercube lam) (s : Fin (d + 1)) : L ≅ ∏ᶜ fun _ : Fin d ↦ X :=
  have : IsIso (lam ≫ dropProj X d s) := hlam.isIso_dropProj s
  asIso (lam ≫ dropProj X d s)

/-- The forward morphism of `normalizeIso hlam s` is `lam ≫ dropProj X d s`. -/
lemma normalizeIso_hom {X L : C} {d : ℕ} {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (hlam : IsLatinHypercube lam) (s : Fin (d + 1)) :
    (normalizeIso hlam s).hom = lam ≫ dropProj X d s := by
  rfl

/-- The normalized section `(normalizeIso hlam s).inv ≫ lam` of `dropProj X d s` associated to a
Latin hypercube `lam` and coordinate `s`. -/
noncomputable def normalizeSection {X L : C} {d : ℕ} {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (hlam : IsLatinHypercube lam) (s : Fin (d + 1)) :
    (∏ᶜ fun _ : Fin d ↦ X) ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X :=
  (normalizeIso hlam s).inv ≫ lam

/-- Unfolding characterization of `normalizeSection`. -/
lemma normalizeSection_def {X L : C} {d : ℕ} {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (hlam : IsLatinHypercube lam) (s : Fin (d + 1)) :
    normalizeSection hlam s = (normalizeIso hlam s).inv ≫ lam := by
  rfl

/-- The normalized section `normalizeSection hlam s` is itself a Latin hypercube. -/
theorem isLatinHypercube_normalizeSection {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam) (s : Fin (d + 1)) :
    IsLatinHypercube (normalizeSection hlam s) :=
  hlam.comp_iso_left (normalizeIso hlam s).inv

/-- `normalizeSection hlam s` is a right inverse (section) of `dropProj X d s`. -/
@[reassoc (attr := simp)]
theorem normalizeSection_comp_dropProj {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam) (s : Fin (d + 1)) :
    normalizeSection hlam s ≫ dropProj X d s = 𝟙 (∏ᶜ fun _ : Fin d ↦ X) := by
  rw [normalizeSection_def, Category.assoc, ← normalizeIso_hom hlam s, Iso.inv_hom_id]

/-- `(normalizeIso hlam s).hom` witnesses an isomorphism from `lam` to `normalizeSection hlam s`. -/
@[reassoc (attr := simp)]
theorem normalizeIso_hom_comp_normalizeSection {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam) (s : Fin (d + 1)) :
    (normalizeIso hlam s).hom ≫ normalizeSection hlam s = lam := by
  rw [normalizeSection_def, Iso.hom_inv_id_assoc]

/-- Projecting `normalizeSection hlam s` onto `s.succAbove k` gives the `k`-th projection. -/
@[reassoc (attr := simp)]
theorem normalizeSection_comp_π_succAbove {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam)
    (s : Fin (d + 1)) (k : Fin d) :
    normalizeSection hlam s ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) (s.succAbove k) =
      Pi.π (fun _ : Fin d ↦ X) k := by
  rw [← dropProj_comp_π, normalizeSection_comp_dropProj_assoc]

/-- Below the dropped coordinate (`k.castSucc < s`), `normalizeSection hlam s` projects at
`k.castSucc` to `Pi.π _ k`. -/
@[reassoc]
theorem normalizeSection_comp_π_castSucc_of_lt {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam)
    {s : Fin (d + 1)} {k : Fin d} (h : k.castSucc < s) :
    normalizeSection hlam s ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) k.castSucc =
      Pi.π (fun _ : Fin d ↦ X) k := by
  rw [← Fin.succAbove_of_castSucc_lt s k h, normalizeSection_comp_π_succAbove]

/-- At or above the dropped coordinate (`s ≤ k.castSucc`), `normalizeSection hlam s` projects at
`k.succ` to `Pi.π _ k`. -/
@[reassoc]
theorem normalizeSection_comp_π_succ_of_le {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam)
    {s : Fin (d + 1)} {k : Fin d} (h : s ≤ k.castSucc) :
    normalizeSection hlam s ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) k.succ =
      Pi.π (fun _ : Fin d ↦ X) k := by
  rw [← Fin.succAbove_of_le_castSucc s k h, normalizeSection_comp_π_succAbove]

/-- Any section `iota` of `dropProj X d s` together with an isomorphism `alpha : L ≅ X^d`
satisfying `alpha.hom ≫ iota = lam` is necessarily given by `alpha = normalizeIso hlam s` and
`iota = normalizeSection hlam s`, with `alpha.hom = lam ≫ dropProj X d s`. -/
theorem normalizeIso_eq_of_section_dropProj {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam) (s : Fin (d + 1))
    {iota : (∏ᶜ fun _ : Fin d ↦ X) ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    {alpha : L ≅ ∏ᶜ fun _ : Fin d ↦ X}
    (hiota : iota ≫ dropProj X d s = 𝟙 (∏ᶜ fun _ : Fin d ↦ X))
    (hcomp : alpha.hom ≫ iota = lam) :
    alpha.hom = lam ≫ dropProj X d s ∧ alpha = normalizeIso hlam s ∧
      iota = normalizeSection hlam s := by
  have hhom : alpha.hom = lam ≫ dropProj X d s := by
    rw [← hcomp, Category.assoc, hiota, Category.comp_id]
  have hiso : alpha = normalizeIso hlam s := Iso.ext hhom
  refine ⟨hhom, hiso, ?_⟩
  rw [normalizeSection_def, ← hiso, ← hcomp, Iso.inv_hom_id_assoc]

/-- Existence and uniqueness of the normalized Latin hypercube section `iota` of `dropProj X d s`
and witnessing isomorphism `alpha : L ≅ ∏ᶜ fun _ : Fin d ↦ X` for `lam`. -/
theorem existsUnique_section_dropProj {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam) (s : Fin (d + 1)) :
    ∃! p : ((∏ᶜ fun _ : Fin d ↦ X) ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) ×
        (L ≅ ∏ᶜ fun _ : Fin d ↦ X),
      IsLatinHypercube p.1 ∧ p.1 ≫ dropProj X d s = 𝟙 _ ∧ p.2.hom ≫ p.1 = lam := by
  refine ⟨(normalizeSection hlam s, normalizeIso hlam s),
    ⟨isLatinHypercube_normalizeSection hlam s, normalizeSection_comp_dropProj hlam s,
      normalizeIso_hom_comp_normalizeSection hlam s⟩, ?_⟩
  rintro ⟨iota, alpha⟩ ⟨_, hiota, hcomp⟩
  obtain ⟨_, rfl, rfl⟩ := normalizeIso_eq_of_section_dropProj hlam s hiota hcomp
  rfl

/-- Any right inverse `iota` of `dropProj X d (Fin.last d)` is the graph section `prodGraph X` of
its last coordinate projection. -/
theorem section_last_eq_prodGraph {X : C} {d : ℕ}
    {iota : (∏ᶜ fun _ : Fin d ↦ X) ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (hiota : iota ≫ dropProj X d (Fin.last d) = 𝟙 (∏ᶜ fun _ : Fin d ↦ X)) :
    iota = prodGraph X (iota ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d)) := by
  ext i
  cases i using Fin.lastCases with
  | last => rw [prodGraph_comp_π_last]
  | cast k =>
    rw [prodGraph_comp_π_castSucc, ← Fin.succAbove_last_apply, ← dropProj_comp_π,
      reassoc_of% hiota]

/-- Specializing `normalizeSection` to the last coordinate `Fin.last d` yields a `prodGraph`
section. -/
theorem normalizeSection_last_eq_prodGraph {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam) :
    normalizeSection hlam (Fin.last d) =
      prodGraph X (normalizeSection hlam (Fin.last d) ≫
        Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d)) :=
  section_last_eq_prodGraph (normalizeSection_comp_dropProj hlam (Fin.last d))

/-- Isomorphic Latin hypercubes have identical normalized sections at every coordinate `s`. -/
theorem normalizeSection_eq_of_areIsomorphicHypercubes {X L L' : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} {lam' : L' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (hlam : IsLatinHypercube lam) (hlam' : IsLatinHypercube lam')
    (hiso : AreIsomorphicHypercubes lam lam') (s : Fin (d + 1)) :
    normalizeSection hlam s = normalizeSection hlam' s := by
  obtain ⟨⟨α, hα⟩⟩ := hiso
  refine (normalizeIso_eq_of_section_dropProj hlam s (alpha := α ≪≫ normalizeIso hlam' s)
    (normalizeSection_comp_dropProj hlam' s) ?_).2.2.symm
  rw [Iso.trans_hom, Category.assoc, normalizeIso_hom_comp_normalizeSection, hα]

/-- Canonical equivalence between `LatinHypercubeClass X d` and the graph-section subset
`latinHomSet X d` for all `d : ℕ`. -/
noncomputable def latinHypercubeClassEquivLatinHomSet (X : C) (d : ℕ) :
    LatinHypercubeClass X d ≃ latinHomSet X d where
  toFun := LatinHypercubeClass.lift
    (fun a ↦ ⟨normalizeSection a.isLatinHypercube (Fin.last d) ≫
        Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d), by
      rw [mem_latinHomSet_iff, ← normalizeSection_last_eq_prodGraph a.isLatinHypercube]
      exact isLatinHypercube_normalizeSection a.isLatinHypercube (Fin.last d)⟩)
    fun a b hab ↦ Subtype.ext <|
      congrArg (· ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d))
        (normalizeSection_eq_of_areIsomorphicHypercubes a.isLatinHypercube b.isLatinHypercube
          hab (Fin.last d))
  invFun f := LatinHypercubeClass.mk
    ⟨∏ᶜ fun _ : Fin d ↦ X, prodGraph X f.1, (mem_latinHomSet_iff X d f.1).mp f.2⟩
  left_inv q := by
    induction q using LatinHypercubeClass.ind with
    | h a =>
      rw [LatinHypercubeClass.lift_mk, LatinHypercubeClass.mk_eq_mk_iff,
        areIsomorphicHypercubes_iff]
      refine ⟨(normalizeIso a.isLatinHypercube (Fin.last d)).symm, ?_⟩
      change (normalizeIso a.isLatinHypercube (Fin.last d)).inv ≫ a.hom = prodGraph X _
      rw [← normalizeSection_def, ← normalizeSection_last_eq_prodGraph]
  right_inv f := by
    ext1
    rw [LatinHypercubeClass.lift_mk]
    dsimp only [Subtype.coe_mk]
    have hf : IsLatinHypercube (prodGraph X f.1) := (mem_latinHomSet_iff X d f.1).mp f.2
    have hsec : normalizeSection hf (Fin.last d) = prodGraph X f.1 :=
      (normalizeIso_eq_of_section_dropProj hf (Fin.last d) (alpha := Iso.refl _)
        (prodGraph_comp_dropProj_last X f.1) (Category.id_comp (prodGraph X f.1))).2.2.symm
    rw [hsec, prodGraph_comp_π_last]

/-- Evaluating `latinHypercubeClassEquivLatinHomSet X d` on a representative class
`LatinHypercubeClass.mk a`. -/
@[simp]
theorem latinHypercubeClassEquivLatinHomSet_apply (X : C) (d : ℕ)
    (a : LatinHypercubeObj X d) :
    latinHypercubeClassEquivLatinHomSet X d (LatinHypercubeClass.mk a) =
      ⟨normalizeSection a.isLatinHypercube (Fin.last d) ≫
          Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d), by
        rw [mem_latinHomSet_iff, ← normalizeSection_last_eq_prodGraph a.isLatinHypercube]
        exact isLatinHypercube_normalizeSection a.isLatinHypercube (Fin.last d)⟩ := by
  exact LatinHypercubeClass.lift_mk _ _ a

/-- Evaluating `(latinHypercubeClassEquivLatinHomSet X d).symm` on an element of `latinHomSet X d`
yields the class of its graph section. -/
@[simp]
theorem latinHypercubeClassEquivLatinHomSet_symm_apply (X : C) (d : ℕ) (f : latinHomSet X d) :
    (latinHypercubeClassEquivLatinHomSet X d).symm f =
      LatinHypercubeClass.mk
        ⟨∏ᶜ fun _ : Fin d ↦ X, prodGraph X f.1, (mem_latinHomSet_iff X d f.1).mp f.2⟩ := by
  rfl

/-- Corollary 3.3: every `d`-dimensional Latin hypercube `lam` over `X`
is uniquely isomorphic to a graph section `prodGraph X f` of `dropProj X d (Fin.last d)` for a
unique `f ∈ latinHomSet X d` (its last coordinate projection). -/
theorem existsUnique_prodGraph_of_isLatinHypercube {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam) :
    ∃! p : latinHomSet X d × (L ≅ ∏ᶜ fun _ : Fin d ↦ X),
      p.2.hom ≫ prodGraph X p.1.1 = lam := by
  refine ⟨(⟨normalizeSection hlam (Fin.last d) ≫
        Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d), by
      rw [mem_latinHomSet_iff, ← normalizeSection_last_eq_prodGraph hlam]
      exact isLatinHypercube_normalizeSection hlam (Fin.last d)⟩,
      normalizeIso hlam (Fin.last d)), ?_, ?_⟩
  · dsimp only
    rw [← normalizeSection_last_eq_prodGraph hlam, normalizeIso_hom_comp_normalizeSection]
  · rintro ⟨⟨f, hf⟩, alpha⟩ hcomp
    dsimp only at hcomp
    have hpair : (prodGraph X f, alpha) =
        (normalizeSection hlam (Fin.last d), normalizeIso hlam (Fin.last d)) :=
      (existsUnique_section_dropProj hlam (Fin.last d)).unique
        ⟨(mem_latinHomSet_iff X d f).mp hf, prodGraph_comp_dropProj_last X f, hcomp⟩
        ⟨isLatinHypercube_normalizeSection hlam (Fin.last d),
          normalizeSection_comp_dropProj hlam (Fin.last d),
          normalizeIso_hom_comp_normalizeSection hlam (Fin.last d)⟩
    have h1 : prodGraph X f = normalizeSection hlam (Fin.last d) :=
      congrArg _root_.Prod.fst hpair
    have h2 : alpha = normalizeIso hlam (Fin.last d) :=
      congrArg _root_.Prod.snd hpair
    rw [normalizeSection_last_eq_prodGraph hlam] at h1
    exact Prod.ext (Subtype.ext (prodGraph_injective X d h1)) h2

end NormalizeSection

section MonoidalSlicing

variable {C : Type u} [Category.{v, u} C] [CartesianMonoidalCategory C]

/-- Morphism `(∏ᶜ fun _ : Fin d ↦ X) ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X` inserting a constant point
`c : 𝟙_ C ⟶ X` into the last coordinate (`Id_{X^d} × c`). -/
noncomputable def prodSnocConst (X : C) (d : ℕ) (c : 𝟙_ C ⟶ X) :
    (∏ᶜ fun _ : Fin d ↦ X) ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X :=
  Pi.lift (Fin.lastCases (CartesianMonoidalCategory.toUnit _ ≫ c) (Pi.π fun _ : Fin d ↦ X))

/-- Unfolding characterization of `prodSnocConst`. -/
lemma prodSnocConst_def (X : C) (d : ℕ) (c : 𝟙_ C ⟶ X) :
    prodSnocConst X d c =
      Pi.lift (Fin.lastCases (CartesianMonoidalCategory.toUnit _ ≫ c) (Pi.π fun _ : Fin d ↦ X))
        := by
  rfl

/-- `prodSnocConst X d c` is the graph section `prodGraph X` of the constant morphism
`CartesianMonoidalCategory.toUnit _ ≫ c`. -/
lemma prodSnocConst_eq_prodGraph (X : C) (d : ℕ) (c : 𝟙_ C ⟶ X) :
    prodSnocConst X d c = prodGraph X (CartesianMonoidalCategory.toUnit _ ≫ c) := by
  rfl

/-- Projecting `prodSnocConst X d c` onto coordinate `k.castSucc` recovers `Pi.π _ k`. -/
@[reassoc (attr := simp)]
lemma prodSnocConst_comp_π_castSucc (X : C) (d : ℕ) (c : 𝟙_ C ⟶ X) (k : Fin d) :
    prodSnocConst X d c ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) k.castSucc =
      Pi.π (fun _ : Fin d ↦ X) k := by
  rw [prodSnocConst_eq_prodGraph, prodGraph_comp_π_castSucc]

/-- Projecting `prodSnocConst X d c` onto the last coordinate gives `toUnit _ ≫ c`. -/
@[reassoc (attr := simp)]
lemma prodSnocConst_comp_π_last (X : C) (d : ℕ) (c : 𝟙_ C ⟶ X) :
    prodSnocConst X d c ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d) =
      CartesianMonoidalCategory.toUnit _ ≫ c := by
  rw [prodSnocConst_eq_prodGraph, prodGraph_comp_π_last]

/-- Dropping the last coordinate after `prodSnocConst X d c` yields the identity. -/
@[reassoc (attr := simp)]
lemma prodSnocConst_comp_dropProj_last (X : C) (d : ℕ) (c : 𝟙_ C ⟶ X) :
    prodSnocConst X d c ≫ dropProj X d (Fin.last d) = 𝟙 (∏ᶜ fun _ : Fin d ↦ X) := by
  rw [prodSnocConst_eq_prodGraph, prodGraph_comp_dropProj_last]

private lemma succAbove_castSucc_last (d : ℕ) (s : Fin (d + 1)) :
    s.castSucc.succAbove (Fin.last d) = Fin.last (d + 1) := by
  have hle : s.castSucc ≤ (Fin.last d).castSucc := by
    rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_last]
    exact Nat.le_of_lt_succ s.isLt
  rw [Fin.succAbove_of_le_castSucc s.castSucc (Fin.last d) hle]
  exact Fin.ext rfl

private lemma succAbove_castSucc_castSucc {d : ℕ} (s : Fin (d + 1)) (k : Fin d) :
    s.castSucc.succAbove k.castSucc = (s.succAbove k).castSucc := by
  by_cases h : k.castSucc < s
  · have h' : k.castSucc.castSucc < s.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
    rw [Fin.succAbove_of_castSucc_lt s.castSucc k.castSucc h',
      Fin.succAbove_of_castSucc_lt s k h]
  · have hle : s ≤ k.castSucc := Fin.not_lt.mp h
    have hle' : s.castSucc ≤ k.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.mpr hle
    rw [Fin.succAbove_of_le_castSucc s.castSucc k.castSucc hle',
      Fin.succAbove_of_le_castSucc s k hle]
    exact Fin.ext rfl

/-- For any `d : ℕ`, `s : Fin (d + 1)`, and `c : 𝟙_ C ⟶ X`, dropping coordinate `s` commutes with
inserting `c` in the last coordinate to form a pullback square. -/
theorem isPullback_prodSnocConst_dropProj (X : C) (d : ℕ) (s : Fin (d + 1)) (c : 𝟙_ C ⟶ X) :
    IsPullback (dropProj X d s) (prodSnocConst X (d + 1) c)
      (prodSnocConst X d c) (dropProj X (d + 1) s.castSucc) := by
  have hw : dropProj X d s ≫ prodSnocConst X d c =
      prodSnocConst X (d + 1) c ≫ dropProj X (d + 1) s.castSucc := by
    ext i
    cases i using Fin.lastCases with
    | last =>
      rw [Category.assoc, prodSnocConst_comp_π_last, CartesianMonoidalCategory.comp_toUnit_assoc,
        Category.assoc, dropProj_comp_π, succAbove_castSucc_last, prodSnocConst_comp_π_last]
    | cast k =>
      rw [Category.assoc, prodSnocConst_comp_π_castSucc, dropProj_comp_π,
        Category.assoc, dropProj_comp_π, succAbove_castSucc_castSucc,
        prodSnocConst_comp_π_castSucc]
  refine IsPullback.mk' hw (fun T φ φ' _ h2 ↦ ?_) (fun T a b hab ↦ ?_)
  · have h2' := congrArg (· ≫ dropProj X (d + 1) (Fin.last (d + 1))) h2
    simpa only [Category.assoc, prodSnocConst_comp_dropProj_last, Category.comp_id] using h2'
  · refine ⟨b ≫ dropProj X (d + 1) (Fin.last (d + 1)), ?_, ?_⟩
    · ext k
      rw [Category.assoc, Category.assoc, dropProj_comp_π, dropProj_comp_π,
        Fin.succAbove_last_apply, ← succAbove_castSucc_castSucc, ← dropProj_comp_π,
        ← reassoc_of% hab, prodSnocConst_comp_π_castSucc]
    · ext j
      cases j using Fin.lastCases with
      | last =>
        have hlast := congrArg (· ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) (Fin.last d)) hab
        rw [Category.assoc, prodSnocConst_comp_π_last,
          CartesianMonoidalCategory.comp_toUnit_assoc, Category.assoc, dropProj_comp_π,
          succAbove_castSucc_last] at hlast
        rw [Category.assoc, prodSnocConst_comp_π_last,
          CartesianMonoidalCategory.comp_toUnit_assoc, hlast]
      | cast i =>
        rw [Category.assoc, prodSnocConst_comp_π_castSucc, Category.assoc, dropProj_comp_π,
          Fin.succAbove_last_apply]

/-- Pulling back a `(d + 1)`-dimensional Latin hypercube (`0 < d`, so `d + 1 ≥ 2`) along
`prodSnocConst X (d + 1) c` ensures `lam ≫ dropProj X (d + 1) (Fin.last (d + 1))` is an
isomorphism and yields a `d`-dimensional Latin hypercube `lamc`. -/
theorem IsLatinHypercube.slice_of_isPullback {X L Lc : C} {d : ℕ} (hd : 0 < d)
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 2) ↦ X} (hlam : IsLatinHypercube lam)
    (c : 𝟙_ C ⟶ X) {lamc : Lc ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} {k : Lc ⟶ L}
    (hs : IsPullback lamc k (prodSnocConst X (d + 1) c) lam) :
    IsIso (lam ≫ dropProj X (d + 1) (Fin.last (d + 1))) ∧ IsLatinHypercube lamc := by
  refine ⟨hlam.isIso_dropProj (Fin.last (d + 1)), hd, fun s ↦ ?_⟩
  have hp : IsPullback (lamc ≫ dropProj X d s) k (prodSnocConst X d c)
      (lam ≫ dropProj X (d + 1) s.castSucc) :=
    hs.paste_horiz (isPullback_prodSnocConst_dropProj X d s c)
  have : IsIso (lam ≫ dropProj X (d + 1) s.castSucc) := hlam.isIso_dropProj s.castSucc
  exact hp.isIso_fst_of_isIso

/-- In a Cartesian monoidal category with pullbacks, the canonical pullback slice
`pullback.snd lam (prodSnocConst X (d + 1) c)` of a `(d + 1)`-dimensional Latin hypercube (`0 < d`)
is a `d`-dimensional Latin hypercube. -/
theorem IsLatinHypercube.slice_pullback [HasPullbacks C] {X L : C} {d : ℕ} (hd : 0 < d)
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 2) ↦ X} (hlam : IsLatinHypercube lam) (c : 𝟙_ C ⟶ X) :
    IsLatinHypercube (pullback.snd lam (prodSnocConst X (d + 1) c)) :=
  (hlam.slice_of_isPullback hd c
    (IsPullback.of_hasPullback lam (prodSnocConst X (d + 1) c)).flip).2

end MonoidalSlicing

section Witnesses

/-- Group multiplication `(x, y) ↦ x * y` in `Equiv.Perm (Fin 3)` as a binary morphism out of
`∏ᶜ fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)`. -/
@[expose] noncomputable def permThreeMulHom :
    (∏ᶜ fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) ⟶ Equiv.Perm (Fin 3) :=
  ↾fun t ↦ Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 0 t *
    Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 1 t

private noncomputable def permThreePairIso :
    (∏ᶜ fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) ≅ Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) where
  hom := ↾fun t ↦ (Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 0 t,
    Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 1 t)
  inv := Pi.lift ![↾_root_.Prod.fst, ↾_root_.Prod.snd]
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    ext t
    fin_cases i <;> simp
  inv_hom_id := by
    ext p <;> simp

private lemma permThreePairIso_hom_comp_mul :
    permThreePairIso.hom ≫ permThreeMulHypercubeHom =
      prodGraph (Equiv.Perm (Fin 3)) permThreeMulHom := by
  have hm0 : permThreeMulHypercubeHom ≫ Pi.π (fun _ : Fin 3 ↦ Equiv.Perm (Fin 3)) 0 =
      ↾_root_.Prod.fst :=
    Pi.lift_comp_π _ 0
  have hm1 : permThreeMulHypercubeHom ≫ Pi.π (fun _ : Fin 3 ↦ Equiv.Perm (Fin 3)) 1 =
      ↾_root_.Prod.snd :=
    Pi.lift_comp_π _ 1
  have hm2 : permThreeMulHypercubeHom ≫ Pi.π (fun _ : Fin 3 ↦ Equiv.Perm (Fin 3)) (Fin.last 2) =
      ↾fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦ p.1 * p.2 :=
    Pi.lift_comp_π _ (Fin.last 2)
  apply Pi.hom_ext
  intro i
  cases i using Fin.lastCases with
  | last =>
    rw [prodGraph_comp_π_last, Category.assoc, hm2]
    ext t
    simp [permThreePairIso, permThreeMulHom]
  | cast j =>
    rw [prodGraph_comp_π_castSucc]
    cases j using Fin.cases with
    | zero =>
      change permThreePairIso.hom ≫
          (permThreeMulHypercubeHom ≫ Pi.π (fun _ : Fin 3 ↦ Equiv.Perm (Fin 3)) 0) = _
      rw [hm0]
      ext t
      simp [permThreePairIso]
    | succ j =>
      rw [Subsingleton.elim j 0]
      change permThreePairIso.hom ≫
          (permThreeMulHypercubeHom ≫ Pi.π (fun _ : Fin 3 ↦ Equiv.Perm (Fin 3)) 1) = _
      rw [hm1]
      ext t
      simp [permThreePairIso]

/-- Multiplication on the non-abelian group `Equiv.Perm (Fin 3)` belongs to
`latinHomSet (Equiv.Perm (Fin 3)) 2`. -/
theorem permThreeMulHom_mem_latinHomSet :
    permThreeMulHom ∈ latinHomSet (Equiv.Perm (Fin 3)) 2 := by
  rw [mem_latinHomSet_iff, ← permThreePairIso_hom_comp_mul]
  exact isLatinHypercube_permThreeMul.comp_iso_left permThreePairIso.hom

/-- Under `(latinHypercubeClassEquivLatinHomSet (Equiv.Perm (Fin 3)) 2).symm`, `permThreeMulHom`
maps back to the isomorphism class of `permThreeMulObj`. -/
theorem latinHypercubeClassEquivLatinHomSet_symm_permThreeMulHom :
    (latinHypercubeClassEquivLatinHomSet (Equiv.Perm (Fin 3)) 2).symm
        ⟨permThreeMulHom, permThreeMulHom_mem_latinHomSet⟩ =
      LatinHypercubeClass.mk permThreeMulObj := by
  rw [latinHypercubeClassEquivLatinHomSet_symm_apply, LatinHypercubeClass.mk_eq_mk_iff,
    areIsomorphicHypercubes_iff]
  refine ⟨permThreePairIso, ?_⟩
  exact permThreePairIso_hom_comp_mul

/-- Constant binary map `(x, y) ↦ 1` on `Equiv.Perm (Fin 3)`. -/
@[expose] noncomputable def permThreeConstHom :
    (∏ᶜ fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) ⟶ Equiv.Perm (Fin 3) :=
  ↾fun _ ↦ 1

/-- Negative separation witness: the constant map `permThreeConstHom` does not lie in
`latinHomSet (Equiv.Perm (Fin 3)) 2`. -/
theorem permThreeConstHom_not_mem_latinHomSet :
    permThreeConstHom ∉ latinHomSet (Equiv.Perm (Fin 3)) 2 := by
  intro hmem
  rw [mem_latinHomSet_iff] at hmem
  have : IsIso
      (prodGraph (Equiv.Perm (Fin 3)) permThreeConstHom ≫ dropProj (Equiv.Perm (Fin 3)) 2 0) :=
    hmem.isIso_dropProj 0
  let p₁ : PUnit ⟶ ∏ᶜ fun _ : Fin 2 ↦ Equiv.Perm (Fin 3) :=
    Pi.lift ![↾fun _ ↦ (1 : Equiv.Perm (Fin 3)), ↾fun _ ↦ 1]
  let p₂ : PUnit ⟶ ∏ᶜ fun _ : Fin 2 ↦ Equiv.Perm (Fin 3) :=
    Pi.lift ![↾fun _ ↦ Equiv.swap (0 : Fin 3) 1, ↾fun _ ↦ 1]
  have heq : p₁ ≫ prodGraph (Equiv.Perm (Fin 3)) permThreeConstHom ≫
      dropProj (Equiv.Perm (Fin 3)) 2 0 =
      p₂ ≫ prodGraph (Equiv.Perm (Fin 3)) permThreeConstHom ≫
      dropProj (Equiv.Perm (Fin 3)) 2 0 := by
    apply Pi.hom_ext
    intro k
    cases k using Fin.cases with
    | zero =>
      have hk : dropProj (Equiv.Perm (Fin 3)) 2 0 ≫
          Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 0 =
          Pi.π (fun _ : Fin 3 ↦ Equiv.Perm (Fin 3)) (1 : Fin 2).castSucc := by
        rw [dropProj_comp_π]
        rfl
      simp only [Category.assoc, hk, prodGraph_comp_π_castSucc]
      simp [p₁, p₂]
    | succ k =>
      rw [Subsingleton.elim k 0]
      have hk : dropProj (Equiv.Perm (Fin 3)) 2 0 ≫
          Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) (0 : Fin 1).succ =
          Pi.π (fun _ : Fin 3 ↦ Equiv.Perm (Fin 3)) (Fin.last 2) := by
        rw [dropProj_comp_π]
        rfl
      simp only [Category.assoc, hk, prodGraph_comp_π_last]
      rfl
  have hp := (cancel_mono (prodGraph (Equiv.Perm (Fin 3)) permThreeConstHom ≫
    dropProj (Equiv.Perm (Fin 3)) 2 0)).mp heq
  have hval := congrArg (fun f : PUnit ⟶ ∏ᶜ fun _ : Fin 2 ↦ Equiv.Perm (Fin 3) ↦
    (f ≫ Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 0) PUnit.unit) hp
  have hneq : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
  exact hneq (by simpa [p₁, p₂] using hval)

/-- Addition Latin square `(x, y) ↦ (x, x + y, y)` on `Fin 3` arranged with the second factor in
the last coordinate for slicing. -/
noncomputable def finThreeAddSliceLam :
    (Fin 3 × Fin 3) ⟶ ∏ᶜ fun _ : Fin 3 ↦ Fin 3 :=
  Pi.lift ![↾_root_.Prod.fst, ↾fun p : Fin 3 × Fin 3 ↦ p.1 + p.2, ↾_root_.Prod.snd]

private noncomputable def finThreeAddSliceDropInv :
    Fin 3 → ((∏ᶜ fun _ : Fin 2 ↦ Fin 3) ⟶ Fin 3 × Fin 3)
  | 0 => ↾fun t ↦
      (Pi.π (fun _ : Fin 2 ↦ Fin 3) 0 t - Pi.π (fun _ : Fin 2 ↦ Fin 3) 1 t,
        Pi.π (fun _ : Fin 2 ↦ Fin 3) 1 t)
  | 1 => ↾fun t ↦
      (Pi.π (fun _ : Fin 2 ↦ Fin 3) 0 t, Pi.π (fun _ : Fin 2 ↦ Fin 3) 1 t)
  | 2 => ↾fun t ↦
      (Pi.π (fun _ : Fin 2 ↦ Fin 3) 0 t,
        Pi.π (fun _ : Fin 2 ↦ Fin 3) 1 t - Pi.π (fun _ : Fin 2 ↦ Fin 3) 0 t)

/-- `finThreeAddSliceLam` is a `2`-dimensional Latin hypercube on `Fin 3`. -/
theorem isLatinHypercube_finThreeAddSliceLam : IsLatinHypercube finThreeAddSliceLam := by
  refine ⟨by decide, fun s ↦ ⟨⟨finThreeAddSliceDropInv s, ?_, ?_⟩⟩⟩
  · ext p
    · fin_cases s <;> simp [finThreeAddSliceDropInv, finThreeAddSliceLam, Fin.succAbove]
    · fin_cases s <;> simp [finThreeAddSliceDropInv, finThreeAddSliceLam, Fin.succAbove]
  · apply Pi.hom_ext
    intro k
    ext t
    fin_cases s <;> fin_cases k <;>
      simp [finThreeAddSliceDropInv, finThreeAddSliceLam, Fin.succAbove]

/-- The point `1 : Fin 3` as a morphism `𝟙_ (Type 0) ⟶ Fin 3`. -/
noncomputable def finThreeOnePoint : 𝟙_ (Type 0) ⟶ Fin 3 :=
  ↾fun _ ↦ (1 : Fin 3)

/-- Section `x ↦ (x, x + 1)` on `Fin 3` obtained by slicing `finThreeAddSliceLam` at `c = 1`. -/
noncomputable def finThreeAddOneSection : Fin 3 ⟶ ∏ᶜ fun _ : Fin 2 ↦ Fin 3 :=
  Pi.lift ![↾id, ↾fun x : Fin 3 ↦ x + 1]

/-- The square slicing `finThreeAddSliceLam` along `prodSnocConst (Fin 3) 2 finThreeOnePoint`
with top morphism `finThreeAddOneSection` is a pullback square in `Type 0`. -/
theorem isPullback_finThreeAddOneSection :
    IsPullback finThreeAddOneSection (↾fun x : Fin 3 ↦ (x, (1 : Fin 3)))
      (prodSnocConst (Fin 3) 2 finThreeOnePoint) finThreeAddSliceLam := by
  have hs0 : prodSnocConst (Fin 3) 2 finThreeOnePoint ≫ Pi.π (fun _ : Fin 3 ↦ Fin 3) 0 =
      Pi.π (fun _ : Fin 2 ↦ Fin 3) 0 :=
    prodSnocConst_comp_π_castSucc (Fin 3) 2 finThreeOnePoint 0
  have hs1 : prodSnocConst (Fin 3) 2 finThreeOnePoint ≫ Pi.π (fun _ : Fin 3 ↦ Fin 3) 1 =
      Pi.π (fun _ : Fin 2 ↦ Fin 3) 1 :=
    prodSnocConst_comp_π_castSucc (Fin 3) 2 finThreeOnePoint 1
  have hs2 : prodSnocConst (Fin 3) 2 finThreeOnePoint ≫ Pi.π (fun _ : Fin 3 ↦ Fin 3) 2 =
      CartesianMonoidalCategory.toUnit _ ≫ finThreeOnePoint :=
    prodSnocConst_comp_π_last (Fin 3) 2 finThreeOnePoint
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply Pi.hom_ext
    intro i
    cases i using Fin.lastCases with
    | last =>
      rw [Category.assoc, prodSnocConst_comp_π_last]
      ext x
      simp [finThreeAddSliceLam, finThreeOnePoint]
    | cast j =>
      rw [Category.assoc, prodSnocConst_comp_π_castSucc]
      cases j using Fin.cases with
      | zero =>
        change finThreeAddOneSection ≫ Pi.π (fun _ : Fin 2 ↦ Fin 3) 0 =
          (↾fun x : Fin 3 ↦ (x, (1 : Fin 3))) ≫
            (finThreeAddSliceLam ≫ Pi.π (fun _ : Fin 3 ↦ Fin 3) 0)
        ext x
        simp [finThreeAddOneSection, finThreeAddSliceLam]
      | succ j =>
        rw [Subsingleton.elim j 0]
        change finThreeAddOneSection ≫ Pi.π (fun _ : Fin 2 ↦ Fin 3) 1 =
          (↾fun x : Fin 3 ↦ (x, (1 : Fin 3))) ≫
            (finThreeAddSliceLam ≫ Pi.π (fun _ : Fin 3 ↦ Fin 3) 1)
        ext x
        simp [finThreeAddOneSection, finThreeAddSliceLam]
  · intro x₁ y₁ ⟨_, h2⟩
    exact congrArg _root_.Prod.fst h2
  · intro u p hu
    have h0 := congrArg (fun t ↦ Pi.π (fun _ : Fin 3 ↦ Fin 3) 0 t) hu
    have h1 := congrArg (fun t ↦ Pi.π (fun _ : Fin 3 ↦ Fin 3) 1 t) hu
    have h2 := congrArg (fun t ↦ Pi.π (fun _ : Fin 3 ↦ Fin 3) 2 t) hu
    change (prodSnocConst (Fin 3) 2 finThreeOnePoint ≫ Pi.π (fun _ : Fin 3 ↦ Fin 3) 0) u =
      (finThreeAddSliceLam ≫ Pi.π (fun _ : Fin 3 ↦ Fin 3) 0) p at h0
    change (prodSnocConst (Fin 3) 2 finThreeOnePoint ≫ Pi.π (fun _ : Fin 3 ↦ Fin 3) 1) u =
      (finThreeAddSliceLam ≫ Pi.π (fun _ : Fin 3 ↦ Fin 3) 1) p at h1
    change (prodSnocConst (Fin 3) 2 finThreeOnePoint ≫ Pi.π (fun _ : Fin 3 ↦ Fin 3) 2) u =
      (finThreeAddSliceLam ≫ Pi.π (fun _ : Fin 3 ↦ Fin 3) 2) p at h2
    rw [hs0] at h0
    rw [hs1] at h1
    rw [hs2] at h2
    have h0' : Pi.π (fun _ : Fin 2 ↦ Fin 3) 0 u = p.1 := by
      simpa [finThreeAddSliceLam] using h0
    have h1' : Pi.π (fun _ : Fin 2 ↦ Fin 3) 1 u = p.1 + p.2 := by
      simpa [finThreeAddSliceLam] using h1
    have h2' : (1 : Fin 3) = p.2 := by
      simpa [finThreeAddSliceLam, finThreeOnePoint] using h2
    refine ⟨p.1, ?_, ?_⟩
    · apply Limits.Types.limit_ext
      rintro ⟨k⟩
      change Pi.π (fun _ : Fin 2 ↦ Fin 3) k (finThreeAddOneSection p.1) =
        Pi.π (fun _ : Fin 2 ↦ Fin 3) k u
      cases k using Fin.cases with
      | zero => simp [finThreeAddOneSection, h0']
      | succ k =>
        rw [Subsingleton.elim k 0]
        simp [finThreeAddOneSection, h1', ← h2']
    · exact Prod.ext rfl (by simpa using h2')

/-- Slicing `finThreeAddSliceLam` at `c = 1` produces the `1`-dimensional Latin hypercube
`finThreeAddOneSection` (`x ↦ (x, x + 1)`). -/
theorem isLatinHypercube_finThreeAddOneSection : IsLatinHypercube finThreeAddOneSection :=
  (isLatinHypercube_finThreeAddSliceLam.slice_of_isPullback Nat.zero_lt_one finThreeOnePoint
    isPullback_finThreeAddOneSection).2

/-- The canonical categorical pullback slice of `finThreeAddSliceLam` at `c = 1` is a
`1`-dimensional Latin hypercube on `Fin 3`. -/
theorem isLatinHypercube_pullback_finThreeAddSlice :
    IsLatinHypercube
      (pullback.snd finThreeAddSliceLam (prodSnocConst (Fin 3) 2 finThreeOnePoint)) :=
  isLatinHypercube_finThreeAddSliceLam.slice_pullback Nat.zero_lt_one finThreeOnePoint

/-- The successor map `x ↦ x + 1` on `∏ᶜ fun _ : Fin 1 ↦ Fin 3`. -/
noncomputable def finThreeSuccHom : (∏ᶜ fun _ : Fin 1 ↦ Fin 3) ⟶ Fin 3 :=
  ↾fun t ↦ Pi.π (fun _ : Fin 1 ↦ Fin 3) 0 t + 1

private noncomputable def finThreeSingletonIso :
    (∏ᶜ fun _ : Fin 1 ↦ Fin 3) ≅ Fin 3 where
  hom := Pi.π (fun _ : Fin 1 ↦ Fin 3) 0
  inv := Pi.lift ![↾id]
  hom_inv_id := by
    apply Pi.hom_ext
    intro i
    fin_cases i
    ext t
    simp
  inv_hom_id := by
    ext x
    simp

private lemma finThreeSingletonIso_hom_comp_addOne :
    finThreeSingletonIso.hom ≫ finThreeAddOneSection = prodGraph (Fin 3) finThreeSuccHom := by
  apply Pi.hom_ext
  intro i
  cases i using Fin.lastCases with
  | last =>
    rw [prodGraph_comp_π_last]
    ext t
    simp [finThreeSingletonIso, finThreeAddOneSection, finThreeSuccHom]
  | cast k =>
    rw [prodGraph_comp_π_castSucc, Subsingleton.elim k 0]
    ext t
    simp [finThreeSingletonIso, finThreeAddOneSection]

/-- The successor map `finThreeSuccHom` lies in `latinHomSet (Fin 3) 1`. -/
theorem finThreeSuccHom_mem_latinHomSet : finThreeSuccHom ∈ latinHomSet (Fin 3) 1 := by
  rw [mem_latinHomSet_iff, ← finThreeSingletonIso_hom_comp_addOne]
  exact isLatinHypercube_finThreeAddOneSection.comp_iso_left finThreeSingletonIso.hom

/-- The categorical pullback slice of `finThreeAddSliceLam` at `c = 1` is isomorphic to the graph
section of `x ↦ x + 1`. -/
theorem areIsomorphicHypercubes_pullback_finThreeAddSlice_succ :
    AreIsomorphicHypercubes
      (pullback.snd finThreeAddSliceLam (prodSnocConst (Fin 3) 2 finThreeOnePoint))
      (prodGraph (Fin 3) finThreeSuccHom) := by
  rw [areIsomorphicHypercubes_iff]
  let hp := (IsPullback.of_hasPullback finThreeAddSliceLam
    (prodSnocConst (Fin 3) 2 finThreeOnePoint)).flip
  let e : pullback finThreeAddSliceLam (prodSnocConst (Fin 3) 2 finThreeOnePoint) ≅
      ∏ᶜ fun _ : Fin 1 ↦ Fin 3 :=
    (hp.isoIsPullback _ _ isPullback_finThreeAddOneSection) ≪≫ finThreeSingletonIso.symm
  refine ⟨e, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have h1 : finThreeSingletonIso.inv ≫ prodGraph (Fin 3) finThreeSuccHom =
      finThreeAddOneSection := by
    rw [← finThreeSingletonIso_hom_comp_addOne, Iso.inv_hom_id_assoc]
  rw [h1]
  exact hp.isoIsPullback_hom_fst _ _ isPullback_finThreeAddOneSection

/-- Under `latinHypercubeClassEquivLatinHomSet (Fin 3) 1`, the pullback slice of
`finThreeAddSliceLam` at `c = 1` maps to `finThreeSuccHom` (`x ↦ x + 1`). -/
theorem latinHypercubeClassEquivLatinHomSet_pullback_finThreeAddSlice :
    latinHypercubeClassEquivLatinHomSet (Fin 3) 1
        (LatinHypercubeClass.mk
          ⟨pullback finThreeAddSliceLam (prodSnocConst (Fin 3) 2 finThreeOnePoint),
            pullback.snd finThreeAddSliceLam (prodSnocConst (Fin 3) 2 finThreeOnePoint),
            isLatinHypercube_pullback_finThreeAddSlice⟩) =
      ⟨finThreeSuccHom, finThreeSuccHom_mem_latinHomSet⟩ := by
  rw [← Equiv.eq_symm_apply, latinHypercubeClassEquivLatinHomSet_symm_apply,
    LatinHypercubeClass.mk_eq_mk_iff]
  exact areIsomorphicHypercubes_pullback_finThreeAddSlice_succ

end Witnesses

end Papers.arxiv_2402_19077

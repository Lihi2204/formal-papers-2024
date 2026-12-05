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

public import PaperLib.CategoryTheory.Operad.Multicategory
public import Mathlib.CategoryTheory.Limits.Types.Products
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Categorical Latin Hypercubes, Isomorphisms, and Paratopism

Foundational categorical formalization of Linckelmann's *The operad of Latin hypercubes*
(`arXiv:2402.19077v2`, `main.tex`), developing the
coordinate-dropping projections `dropProj`, Latin hypercubes over an object in any category with
isomorphisms and isomorphism classes without smallness assumptions, diagonal sections and
unconditional split-epimorphism and epimorphism properties of projections, and the paratopism
action of `TauCeti.WreathProduct (Aut X) (Fin (d + 1))`.

## Main declarations

- `Papers.arxiv_2402_19077.dropProj`, `Papers.arxiv_2402_19077.dropProj_comp_π`,
  `Papers.arxiv_2402_19077.dropProj_comp_π_lt`,
  `Papers.arxiv_2402_19077.dropProj_comp_π_gt`,
  `Papers.arxiv_2402_19077.dropProj_type_piLift_apply`: coordinate-discarding projections
  on finite categorical powers and their `Type` evaluation.
- `Papers.arxiv_2402_19077.IsLatinHypercube`,
  `Papers.arxiv_2402_19077.isLatinHypercube_iff`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.mono`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.of_comp_iso_left`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.of_comp_iso_right`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.comp_iso_left_iff`,
  `Papers.arxiv_2402_19077.not_isLatinHypercube_zero`: Latin hypercubes of positive
  dimension `d` over an object `X` and their monomorphism and isomorphism invariance.
- `Papers.arxiv_2402_19077.IsHypercubeIso`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.iso_unique`,
  `Papers.arxiv_2402_19077.AreIsomorphicHypercubes`,
  `Papers.arxiv_2402_19077.LatinHypercubeObj`,
  `Papers.arxiv_2402_19077.LatinHypercubeClass`: isomorphisms of Latin hypercubes,
  uniqueness of witnessing isomorphisms, and the quotient type of isomorphism classes.
- `Papers.arxiv_2402_19077.diagMorph`, `Papers.arxiv_2402_19077.diagMorph_comp_π`,
  `Papers.arxiv_2402_19077.eq_diagMorph_of_comp_π`,
  `Papers.arxiv_2402_19077.splitEpi_pi`, `Papers.arxiv_2402_19077.isSplitEpi_pi`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.splitEpi_comp_π`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.isSplitEpi_comp_π`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.epi_comp_π_unconditional`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.epi_comp_π`,
  `Papers.arxiv_2402_19077.epi_π_type_of_nonempty`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.epi_comp_π_type`: diagonal morphisms, split
  epimorphism of canonical projections, and unconditional split-epimorphism and epimorphism
  results for Latin hypercube component projections (with conditional and `Type` variants).
- `Papers.arxiv_2402_19077.hatPerm`, `Papers.arxiv_2402_19077.baseTupleHom`,
  `Papers.arxiv_2402_19077.wreathToAut`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.comp_wreathToAut`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.comp_hatPerm`,
  `Papers.arxiv_2402_19077.instMulActionWreathProductLatinHypercubeClass`,
  `Papers.arxiv_2402_19077.AreParatopic`: coordinate-permutation and wreath-product
  actions on finite powers and isomorphism classes, defining paratopism.
- `Papers.arxiv_2402_19077.isLatinHypercube_permThreeMul`,
  `Papers.arxiv_2402_19077.areParatopic_permThreeMul_swapInv`,
  `Papers.arxiv_2402_19077.smul_permThreeMul_ne_self`,
  `Papers.arxiv_2402_19077.not_isLatinHypercube_permThree_zero`,
  `Papers.arxiv_2402_19077.not_isLatinHypercube_permThreeConstThird`: non-abelian `Type 0`
  witness from multiplication in `Equiv.Perm (Fin 3)` and negative separation witnesses.

## Source correspondence

Corresponds to `main.tex`:

- Introduction, coordinate-dropping projections `\tau^{d+1}_s` (`lines 159-182`):
  `Papers.arxiv_2402_19077.dropProj`, `Papers.arxiv_2402_19077.dropProj_def`,
  `Papers.arxiv_2402_19077.dropProj_comp_π`,
  `Papers.arxiv_2402_19077.dropProj_comp_π_castSucc`,
  `Papers.arxiv_2402_19077.dropProj_comp_π_succ`,
  `Papers.arxiv_2402_19077.dropProj_comp_π_lt`,
  `Papers.arxiv_2402_19077.dropProj_comp_π_gt`,
  `Papers.arxiv_2402_19077.dropProj_type_piLift_apply`.
- Definition `\label{hypercubeDef}` (`lines 184-196`):
  `Papers.arxiv_2402_19077.IsLatinHypercube`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.mono`,
  `Papers.arxiv_2402_19077.IsHypercubeIso`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.iso_unique`,
  `Papers.arxiv_2402_19077.AreIsomorphicHypercubes`,
  `Papers.arxiv_2402_19077.LatinHypercubeObj`,
  `Papers.arxiv_2402_19077.LatinHypercubeClass`.
- Remark `\label{AutLatinRemark}` (`lines 244-254`) and coordinate permutations `\hat{\sigma}`
  (`lines 384-388`):
  `Papers.arxiv_2402_19077.hatPerm`, `Papers.arxiv_2402_19077.baseTupleHom`,
  `Papers.arxiv_2402_19077.wreathToAut`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.comp_wreathToAut`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.comp_hatPerm`,
  `Papers.arxiv_2402_19077.instMulActionWreathProductLatinHypercubeClass`,
  `Papers.arxiv_2402_19077.AreParatopic`.
- Remark 1.5 (`lines 256-270`, unlabelled split-epimorphism remark):
  `Papers.arxiv_2402_19077.diagMorph`, `Papers.arxiv_2402_19077.diagMorph_comp_π`,
  `Papers.arxiv_2402_19077.eq_diagMorph_of_comp_π`,
  `Papers.arxiv_2402_19077.splitEpi_pi`, `Papers.arxiv_2402_19077.isSplitEpi_pi`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.splitEpi_comp_π`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.isSplitEpi_comp_π`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.epi_comp_π_unconditional`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.epi_comp_π`,
  `Papers.arxiv_2402_19077.epi_π_type_of_nonempty`,
  `Papers.arxiv_2402_19077.IsLatinHypercube.epi_comp_π_type`.
-/

public section

namespace Papers.arxiv_2402_19077

open CategoryTheory CategoryTheory.Limits

universe v u

section DropProj

variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]

/-- The canonical projection `∏ᶜ (fun _ : Fin (d + 1) ↦ X) ⟶ ∏ᶜ (fun _ : Fin d ↦ X)` obtained by
discarding coordinate `s : Fin (d + 1)`. -/
noncomputable def dropProj (X : C) (d : ℕ) (s : Fin (d + 1)) :
    (∏ᶜ fun _ : Fin (d + 1) ↦ X) ⟶ (∏ᶜ fun _ : Fin d ↦ X) :=
  Pi.lift fun k : Fin d ↦ Pi.π (fun _ : Fin (d + 1) ↦ X) (s.succAbove k)

/-- Unfolding characterization of `dropProj`. -/
lemma dropProj_def (X : C) (d : ℕ) (s : Fin (d + 1)) :
    dropProj X d s = Pi.lift fun k : Fin d ↦ Pi.π (fun _ : Fin (d + 1) ↦ X) (s.succAbove k) := by
  rfl

/-- Composing `dropProj X d s` with the `k`-th product projection recovers the `(s.succAbove k)`-th
projection on `∏ᶜ fun _ : Fin (d + 1) ↦ X`. -/
@[reassoc (attr := simp)]
lemma dropProj_comp_π (X : C) (d : ℕ) (s : Fin (d + 1)) (k : Fin d) :
    dropProj X d s ≫ Pi.π (fun _ : Fin d ↦ X) k =
      Pi.π (fun _ : Fin (d + 1) ↦ X) (s.succAbove k) :=
  Pi.lift_comp_π _ k

/-- Below the dropped coordinate (`k.castSucc < s`), `dropProj X d s` restricts to `k.castSucc`. -/
@[reassoc]
lemma dropProj_comp_π_castSucc {X : C} {d : ℕ} {s : Fin (d + 1)} {k : Fin d}
    (h : k.castSucc < s) :
    dropProj X d s ≫ Pi.π (fun _ : Fin d ↦ X) k =
      Pi.π (fun _ : Fin (d + 1) ↦ X) k.castSucc := by
  rw [dropProj_comp_π, Fin.succAbove_of_castSucc_lt s k h]

/-- At or above the dropped coordinate (`s ≤ k.castSucc`), `dropProj X d s` restricts to
`k.succ`. -/
@[reassoc]
lemma dropProj_comp_π_succ {X : C} {d : ℕ} {s : Fin (d + 1)} {k : Fin d}
    (h : s ≤ k.castSucc) :
    dropProj X d s ≫ Pi.π (fun _ : Fin d ↦ X) k =
      Pi.π (fun _ : Fin (d + 1) ↦ X) k.succ := by
  rw [dropProj_comp_π, Fin.succAbove_of_le_castSucc s k h]

/-- Index-splitting law for `i < s`: `dropProj X d s` followed by projection `i.castPred _`
equals the `i`-th projection from the `(d + 1)`-fold product. -/
@[reassoc]
lemma dropProj_comp_π_lt {X : C} {d : ℕ} {i s : Fin (d + 1)} (h : i < s) :
    dropProj X d s ≫ Pi.π (fun _ : Fin d ↦ X) (i.castPred (Fin.ne_last_of_lt h)) =
      Pi.π (fun _ : Fin (d + 1) ↦ X) i := by
  rw [dropProj_comp_π, Fin.succAbove_castPred_of_lt s i h]

/-- Index-splitting law for `s < i`: `dropProj X d s` followed by projection `i.pred _` equals
the `i`-th projection from the `(d + 1)`-fold product. -/
@[reassoc]
lemma dropProj_comp_π_gt {X : C} {d : ℕ} {i s : Fin (d + 1)} (h : s < i) :
    dropProj X d s ≫ Pi.π (fun _ : Fin d ↦ X) (i.pred (Fin.ne_zero_of_lt h)) =
      Pi.π (fun _ : Fin (d + 1) ↦ X) i := by
  rw [dropProj_comp_π, Fin.succAbove_pred_of_lt s i h]

/-- Composing a `Pi.lift` into `∏ᶜ fun _ : Fin (d + 1) ↦ X` with `dropProj X d s` drops the
`s`-th component map. -/
@[reassoc]
lemma dropProj_piLift (X : C) (d : ℕ) (s : Fin (d + 1)) {P : C}
    (f : Fin (d + 1) → (P ⟶ X)) :
    Pi.lift f ≫ dropProj X d s = Pi.lift fun k : Fin d ↦ f (s.succAbove k) := by
  ext k
  simp

end DropProj

/-- In `Type v`, applying `dropProj X d s` to a `Pi.lift` tuple evaluates at coordinate `k` to the
`(s.succAbove k)`-th component, discarding coordinate `s`. -/
@[simp]
lemma dropProj_type_piLift_apply {X : Type v} (d : ℕ) (s : Fin (d + 1)) {P : Type v}
    (f : Fin (d + 1) → (P ⟶ X)) (p : P) (k : Fin d) :
    Pi.π (fun _ : Fin d ↦ X) k (dropProj X d s (Pi.lift f p)) = f (s.succAbove k) p := by
  change (Pi.lift f ≫ dropProj X d s ≫ Pi.π (fun _ : Fin d ↦ X) k) p = f (s.succAbove k) p
  rw [dropProj_comp_π, Pi.lift_comp_π]

section LatinHypercube

variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]

/-- A `d`-dimensional Latin hypercube over an object `X : C` is a morphism
`lam : L ⟶ ∏ᶜ (fun _ : Fin (d + 1) ↦ X)` with `0 < d` such that composing with every
coordinate-dropping projection `dropProj X d s` yields an isomorphism. -/
structure IsLatinHypercube {X L : C} {d : ℕ}
    (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) : Prop where
  /-- The dimension `d` of a Latin hypercube is positive. -/
  pos : 0 < d
  /-- Every projection discarding one coordinate restricts along `lam` to an isomorphism. -/
  isIso_dropProj : ∀ s : Fin (d + 1), IsIso (lam ≫ dropProj X d s)

/-- Equivalence characterization of `IsLatinHypercube`. -/
@[grind =]
theorem isLatinHypercube_iff {X L : C} {d : ℕ} (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) :
    IsLatinHypercube lam ↔ 0 < d ∧ ∀ s : Fin (d + 1), IsIso (lam ≫ dropProj X d s) :=
  ⟨fun h ↦ ⟨h.pos, h.isIso_dropProj⟩, fun ⟨hpos, hiso⟩ ↦ ⟨hpos, hiso⟩⟩

/-- Every Latin hypercube morphism `lam : L ⟶ ∏ᶜ (fun _ : Fin (d + 1) ↦ X)` is a
monomorphism. -/
theorem IsLatinHypercube.mono {X L : C} {d : ℕ} {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (hlam : IsLatinHypercube lam) : Mono lam := by
  have : IsIso (lam ≫ dropProj X d 0) := hlam.isIso_dropProj 0
  exact mono_of_mono_fac (h := lam ≫ dropProj X d 0) rfl

/-- Precomposing a Latin hypercube with an isomorphism on the domain preserves
`IsLatinHypercube`. -/
theorem IsLatinHypercube.comp_iso_left {X L L' : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam)
    (e : L' ⟶ L) [IsIso e] : IsLatinHypercube (e ≫ lam) :=
  ⟨hlam.pos, fun s ↦ by
    have : IsIso (lam ≫ dropProj X d s) := hlam.isIso_dropProj s
    rw [Category.assoc]
    infer_instance⟩

/-- If `e ≫ lam` is a Latin hypercube and `e` is an isomorphism, then `lam` is a Latin
hypercube. -/
theorem IsLatinHypercube.of_comp_iso_left {X L L' : C} {d : ℕ} (e : L' ⟶ L) [IsIso e]
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (h : IsLatinHypercube (e ≫ lam)) :
    IsLatinHypercube lam :=
  ⟨h.pos, fun s ↦ by
    have : IsIso (e ≫ (lam ≫ dropProj X d s)) := by
      rw [← Category.assoc]
      exact h.isIso_dropProj s
    exact IsIso.of_isIso_comp_left e (lam ≫ dropProj X d s)⟩

/-- Precomposing with an isomorphism preserves and reflects `IsLatinHypercube`. -/
theorem IsLatinHypercube.comp_iso_left_iff {X L L' : C} {d : ℕ} (e : L' ⟶ L) [IsIso e]
    (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) :
    IsLatinHypercube (e ≫ lam) ↔ IsLatinHypercube lam :=
  ⟨fun h ↦ h.of_comp_iso_left e, fun h ↦ h.comp_iso_left e⟩

private lemma piMap_const_comp_dropProj {X Y : C} {d : ℕ} (f : X ⟶ Y) (s : Fin (d + 1)) :
    Limits.Pi.map (fun _ : Fin (d + 1) ↦ f) ≫ dropProj Y d s =
      dropProj X d s ≫ Limits.Pi.map (fun _ : Fin d ↦ f) := by
  ext k
  simp

/-- Postcomposing a Latin hypercube with `Limits.Pi.map (fun _ ↦ f)` for an isomorphism
`f : X ⟶ Y` produces a Latin hypercube over `Y`. -/
theorem IsLatinHypercube.comp_piMap {X Y L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam)
    (f : X ⟶ Y) [IsIso f] :
    IsLatinHypercube (lam ≫ Limits.Pi.map fun _ : Fin (d + 1) ↦ f) :=
  ⟨hlam.pos, fun s ↦ by
    have : IsIso (lam ≫ dropProj X d s) := hlam.isIso_dropProj s
    rw [Category.assoc, piMap_const_comp_dropProj, ← Category.assoc]
    infer_instance⟩

/-- If `lam ≫ Limits.Pi.map (fun _ ↦ f)` is a Latin hypercube and `f : X ⟶ Y` is an isomorphism,
then `lam` is a Latin hypercube over `X`. -/
theorem IsLatinHypercube.of_comp_iso_right {X Y L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (f : X ⟶ Y) [IsIso f]
    (h : IsLatinHypercube (lam ≫ Limits.Pi.map fun _ : Fin (d + 1) ↦ f)) :
    IsLatinHypercube lam :=
  ⟨h.pos, fun s ↦ by
    have : IsIso ((lam ≫ dropProj X d s) ≫ Limits.Pi.map fun _ : Fin d ↦ f) := by
      rw [Category.assoc, ← piMap_const_comp_dropProj, ← Category.assoc]
      exact h.isIso_dropProj s
    exact IsIso.of_isIso_comp_right (lam ≫ dropProj X d s) (Limits.Pi.map fun _ : Fin d ↦ f)⟩

/-- Postcomposing with `Limits.Pi.map (fun _ ↦ f)` for an isomorphism `f : X ⟶ Y` preserves and
reflects `IsLatinHypercube`. -/
theorem IsLatinHypercube.comp_piMap_iff {X Y L : C} {d : ℕ}
    (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) (f : X ⟶ Y) [IsIso f] :
    IsLatinHypercube (lam ≫ Limits.Pi.map fun _ : Fin (d + 1) ↦ f) ↔ IsLatinHypercube lam :=
  ⟨fun h ↦ h.of_comp_iso_right f, fun h ↦ h.comp_piMap f⟩

/-- No morphism into `∏ᶜ (fun _ : Fin 1 ↦ X)` is a Latin hypercube, since dimension `0` is
excluded. -/
theorem not_isLatinHypercube_zero {X L : C} (lam : L ⟶ ∏ᶜ fun _ : Fin 1 ↦ X) :
    ¬ IsLatinHypercube lam :=
  fun h ↦ Nat.lt_irrefl 0 h.pos

/-- An isomorphism between two candidate hypercubes `lam : L ⟶ ∏ᶜ (fun _ : Fin (d + 1) ↦ X)` and
`lam' : L' ⟶ ∏ᶜ (fun _ : Fin (d + 1) ↦ X)`, consisting of an isomorphism `iso : L ≅ L'`
satisfying `iso.hom ≫ lam' = lam`. -/
@[ext]
structure IsHypercubeIso {X L L' : C} {d : ℕ}
    (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X)
    (lam' : L' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) where
  /-- The underlying isomorphism between source objects. -/
  iso : L ≅ L'
  /-- Compatibility of the isomorphism with the hypercube morphisms. -/
  comp_eq : iso.hom ≫ lam' = lam

attribute [reassoc (attr := simp)] IsHypercubeIso.comp_eq

namespace IsHypercubeIso

/-- Composing the inverse of a hypercube isomorphism with `lam` recovers `lam'`. -/
@[reassoc (attr := simp)]
lemma inv_comp_eq {X L L' : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} {lam' : L' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (α : IsHypercubeIso lam lam') : α.iso.inv ≫ lam = lam' :=
  (α.iso.inv_comp_eq).mpr α.comp_eq.symm

/-- The identity isomorphism of a hypercube morphism. -/
@[expose, simps]
def refl {X L : C} {d : ℕ} (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) :
    IsHypercubeIso lam lam where
  iso := Iso.refl L
  comp_eq := Category.id_comp lam

/-- Symmetry of hypercube isomorphisms. -/
@[expose, simps]
def symm {X L L' : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} {lam' : L' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (α : IsHypercubeIso lam lam') : IsHypercubeIso lam' lam where
  iso := α.iso.symm
  comp_eq := α.inv_comp_eq

/-- Transitivity of hypercube isomorphisms. -/
@[expose, simps]
def trans {X L L' L'' : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} {lam' : L' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    {lam'' : L'' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (α : IsHypercubeIso lam lam') (β : IsHypercubeIso lam' lam'') :
    IsHypercubeIso lam lam'' where
  iso := α.iso ≪≫ β.iso
  comp_eq := by simp

end IsHypercubeIso

/-- If the target `lam'` is a Latin hypercube, any isomorphism from `lam` to `lam'` has a unique
underlying categorical isomorphism `α.iso`. -/
theorem IsLatinHypercube.iso_unique {X L L' : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} {lam' : L' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (hlam' : IsLatinHypercube lam') (α β : IsHypercubeIso lam lam') :
    α.iso = β.iso := by
  have : Mono lam' := hlam'.mono
  ext
  rw [← cancel_mono lam', α.comp_eq, β.comp_eq]

/-- Two morphisms into `∏ᶜ (fun _ : Fin (d + 1) ↦ X)` are isomorphic if there exists a
`IsHypercubeIso` between them. -/
@[expose] def AreIsomorphicHypercubes {X L L' : C} {d : ℕ}
    (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X)
    (lam' : L' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) : Prop :=
  Nonempty (IsHypercubeIso lam lam')

/-- Unfolding definition of `AreIsomorphicHypercubes`. -/
lemma areIsomorphicHypercubes_def {X L L' : C} {d : ℕ}
    (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X)
    (lam' : L' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) :
    AreIsomorphicHypercubes lam lam' = Nonempty (IsHypercubeIso lam lam') := by
  rfl

/-- Characterization of `AreIsomorphicHypercubes` in terms of an explicit isomorphism `L ≅ L'`. -/
theorem areIsomorphicHypercubes_iff {X L L' : C} {d : ℕ}
    (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X)
    (lam' : L' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) :
    AreIsomorphicHypercubes lam lam' ↔ ∃ α : L ≅ L', α.hom ≫ lam' = lam :=
  ⟨fun ⟨α⟩ ↦ ⟨α.iso, α.comp_eq⟩, fun ⟨α, hα⟩ ↦ ⟨⟨α, hα⟩⟩⟩

namespace AreIsomorphicHypercubes

/-- Reflexivity of `AreIsomorphicHypercubes`. -/
theorem refl {X L : C} {d : ℕ} (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) :
    AreIsomorphicHypercubes lam lam :=
  ⟨IsHypercubeIso.refl lam⟩

/-- Symmetry of `AreIsomorphicHypercubes`. -/
theorem symm {X L L' : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} {lam' : L' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (h : AreIsomorphicHypercubes lam lam') : AreIsomorphicHypercubes lam' lam :=
  let ⟨α⟩ := h
  ⟨α.symm⟩

/-- Transitivity of `AreIsomorphicHypercubes`. -/
theorem trans {X L L' L'' : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} {lam' : L' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    {lam'' : L'' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (h₁ : AreIsomorphicHypercubes lam lam') (h₂ : AreIsomorphicHypercubes lam' lam'') :
    AreIsomorphicHypercubes lam lam'' :=
  let ⟨α⟩ := h₁
  let ⟨β⟩ := h₂
  ⟨α.trans β⟩

/-- Isomorphic morphisms satisfy `IsLatinHypercube` simultaneously. -/
theorem isLatinHypercube_iff {X L L' : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} {lam' : L' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (h : AreIsomorphicHypercubes lam lam') :
    IsLatinHypercube lam ↔ IsLatinHypercube lam' := by
  obtain ⟨α⟩ := h
  rw [← α.comp_eq, IsLatinHypercube.comp_iso_left_iff]

end AreIsomorphicHypercubes

/-- Bundled `d`-dimensional Latin hypercube over an object `X : C`, pairing a source object `obj`
with a Latin hypercube morphism `hom : obj ⟶ ∏ᶜ (fun _ : Fin (d + 1) ↦ X)`. -/
@[ext]
structure LatinHypercubeObj (X : C) (d : ℕ) : Type (max u v) where
  /-- The domain object of the Latin hypercube. -/
  obj : C
  /-- The underlying morphism into the `(d + 1)`-fold product of `X`. -/
  hom : obj ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X
  /-- Witness that `hom` is a Latin hypercube of dimension `d`. -/
  isLatinHypercube : IsLatinHypercube hom

/-- `AreIsomorphicHypercubes` induces an equivalence relation on `LatinHypercubeObj X d`. -/
theorem AreIsomorphicHypercubes.equivalence (X : C) (d : ℕ) :
    _root_.Equivalence (fun a b : LatinHypercubeObj X d ↦ AreIsomorphicHypercubes a.hom b.hom) where
  refl a := AreIsomorphicHypercubes.refl a.hom
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The canonical setoid of isomorphism on `LatinHypercubeObj X d`. -/
instance instSetoidLatinHypercubeObj (X : C) (d : ℕ) : Setoid (LatinHypercubeObj X d) where
  r a b := AreIsomorphicHypercubes a.hom b.hom
  iseqv := AreIsomorphicHypercubes.equivalence X d

/-- Equivalence in `LatinHypercubeObj X d` is `AreIsomorphicHypercubes` on underlying morphisms. -/
@[simp]
lemma latinHypercubeObj_equiv_iff {X : C} {d : ℕ} (a b : LatinHypercubeObj X d) :
    a ≈ b ↔ AreIsomorphicHypercubes a.hom b.hom :=
  Iff.rfl

/-- Isomorphism classes of `d`-dimensional Latin hypercubes over `X : C`. -/
@[expose] def LatinHypercubeClass (X : C) (d : ℕ) : Type (max u v) :=
  Quotient (instSetoidLatinHypercubeObj X d)

/-- Unfolding definition of `LatinHypercubeClass`. -/
lemma latinHypercubeClass_def (X : C) (d : ℕ) :
    LatinHypercubeClass X d = Quotient (instSetoidLatinHypercubeObj X d) := by
  rfl

namespace LatinHypercubeClass

/-- Quotient map sending a bundled Latin hypercube `a : LatinHypercubeObj X d` to its isomorphism
class. -/
def mk {X : C} {d : ℕ} (a : LatinHypercubeObj X d) : LatinHypercubeClass X d :=
  Quotient.mk (instSetoidLatinHypercubeObj X d) a

/-- Unfolding definition of `LatinHypercubeClass.mk`. -/
lemma mk_def {X : C} {d : ℕ} (a : LatinHypercubeObj X d) :
    mk a = Quotient.mk (instSetoidLatinHypercubeObj X d) a := by
  rfl

/-- `LatinHypercubeClass.mk` is surjective. -/
theorem mk_surjective {X : C} {d : ℕ} : Function.Surjective (mk (X := X) (d := d)) :=
  Quotient.mk_surjective

/-- Every isomorphism class has a representative in `LatinHypercubeObj X d`. -/
theorem exists_rep {X : C} {d : ℕ} (q : LatinHypercubeClass X d) :
    ∃ a : LatinHypercubeObj X d, mk a = q :=
  Quotient.exists_rep q

/-- Induction principle for `LatinHypercubeClass X d`. -/
protected theorem ind {X : C} {d : ℕ} {P : LatinHypercubeClass X d → Prop}
    (h : ∀ a : LatinHypercubeObj X d, P (mk a)) (q : LatinHypercubeClass X d) : P q :=
  Quotient.ind h q

/-- Soundness for `LatinHypercubeClass.mk`. -/
theorem sound {X : C} {d : ℕ} {a b : LatinHypercubeObj X d}
    (h : AreIsomorphicHypercubes a.hom b.hom) : mk a = mk b :=
  Quotient.sound h

/-- Equality of isomorphism classes in terms of `AreIsomorphicHypercubes`. -/
@[simp]
theorem mk_eq_mk_iff {X : C} {d : ℕ} {a b : LatinHypercubeObj X d} :
    mk a = mk b ↔ AreIsomorphicHypercubes a.hom b.hom :=
  Quotient.eq

/-- Descent of invariant functions out of `LatinHypercubeClass X d`. -/
def lift {X : C} {d : ℕ} {β : Type*} (f : LatinHypercubeObj X d → β)
    (hf : ∀ a b : LatinHypercubeObj X d, AreIsomorphicHypercubes a.hom b.hom → f a = f b) :
    LatinHypercubeClass X d → β :=
  Quotient.lift f hf

/-- Evaluation of `LatinHypercubeClass.lift` on `LatinHypercubeClass.mk`. -/
@[simp]
lemma lift_mk {X : C} {d : ℕ} {β : Type*} (f : LatinHypercubeObj X d → β)
    (hf : ∀ a b : LatinHypercubeObj X d, AreIsomorphicHypercubes a.hom b.hom → f a = f b)
    (a : LatinHypercubeObj X d) : lift f hf (mk a) = f a := by
  rfl

end LatinHypercubeClass

end LatinHypercube

section Epimorphism

variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]

/-- All `(d + 1)` component morphisms `lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i` of a Latin
hypercube are epimorphisms whenever the canonical product projections are epimorphisms. -/
theorem IsLatinHypercube.epi_comp_π {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam)
    (hepi : ∀ i : Fin (d + 1), Epi (Pi.π (fun _ : Fin (d + 1) ↦ X) i)) :
    ∀ i : Fin (d + 1), Epi (lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i) := by
  intro i
  have : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.mpr (Nat.succ_le_succ hlam.pos)
  obtain ⟨s, hs⟩ := exists_ne i
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hs.symm
  have hpi : Epi (Pi.π (fun _ : Fin d ↦ X) k) := by
    refine epi_of_epi_fac (f := dropProj X d s) (g := Pi.π (fun _ : Fin d ↦ X) k)
      (h := Pi.π (fun _ : Fin (d + 1) ↦ X) i) ?_
    rw [dropProj_comp_π, hk]
  have hiso : IsIso (lam ≫ dropProj X d s) := hlam.isIso_dropProj s
  rw [← hk, ← dropProj_comp_π, ← Category.assoc]
  exact epi_comp (lam ≫ dropProj X d s) (Pi.π (fun _ : Fin d ↦ X) k)

/-- The diagonal morphism `X ⟶ ∏ᶜ (fun _ : Fin d ↦ X)` defined by `𝟙 X` on each coordinate. -/
noncomputable def diagMorph (X : C) (d : ℕ) : X ⟶ ∏ᶜ fun _ : Fin d ↦ X :=
  Pi.lift fun _ : Fin d ↦ 𝟙 X

/-- Composing the diagonal morphism `diagMorph X d` with any canonical projection gives `𝟙 X`. -/
@[reassoc (attr := simp)]
lemma diagMorph_comp_π (X : C) (d : ℕ) (i : Fin d) :
    diagMorph X d ≫ Pi.π (fun _ : Fin d ↦ X) i = 𝟙 X :=
  Pi.lift_comp_π _ i

/-- Uniqueness of the diagonal morphism: any morphism `δ : X ⟶ ∏ᶜ (fun _ : Fin d ↦ X)`
composing to `𝟙 X` with every canonical projection equals `diagMorph X d`. -/
theorem eq_diagMorph_of_comp_π {X : C} {d : ℕ} (δ : X ⟶ ∏ᶜ fun _ : Fin d ↦ X)
    (h : ∀ i : Fin d, δ ≫ Pi.π (fun _ : Fin d ↦ X) i = 𝟙 X) : δ = diagMorph X d := by
  apply Pi.hom_ext
  intro i
  rw [h i, diagMorph_comp_π]

/-- Every canonical projection `Pi.π (fun _ : Fin d ↦ X) i` is a split epimorphism with section
`diagMorph X d`. -/
noncomputable def splitEpi_pi (X : C) (d : ℕ) (i : Fin d) :
    SplitEpi (Pi.π (fun _ : Fin d ↦ X) i) where
  section_ := diagMorph X d
  id := diagMorph_comp_π X d i

/-- Every canonical projection `Pi.π (fun _ : Fin d ↦ X) i` is a split epimorphism. -/
theorem isSplitEpi_pi (X : C) (d : ℕ) (i : Fin d) :
    IsSplitEpi (Pi.π (fun _ : Fin d ↦ X) i) :=
  IsSplitEpi.mk' (splitEpi_pi X d i)

/-- Every `(d + 1)`-component morphism `lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i` of a Latin
hypercube is unconditionally a split epimorphism, with section obtained by picking `s ≠ i`,
factoring through `lam ≫ dropProj X d s`, and composing `diagMorph X d` with
`inv (lam ≫ dropProj X d s)`. -/
noncomputable def IsLatinHypercube.splitEpi_comp_π {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam) (i : Fin (d + 1)) :
    SplitEpi (lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i) :=
  have hne : ∃ s : Fin (d + 1), s ≠ i :=
    @exists_ne (Fin (d + 1)) (Fin.nontrivial_iff_two_le.mpr (Nat.succ_le_succ hlam.pos)) i
  let s : Fin (d + 1) := Classical.choose hne
  have hs : s ≠ i := Classical.choose_spec hne
  have hkex : ∃ k : Fin d, s.succAbove k = i := Fin.exists_succAbove_eq hs.symm
  let k : Fin d := Classical.choose hkex
  have hk : s.succAbove k = i := Classical.choose_spec hkex
  have : IsIso (lam ≫ dropProj X d s) := hlam.isIso_dropProj s
  have hfac : lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i =
      (lam ≫ dropProj X d s) ≫ Pi.π (fun _ : Fin d ↦ X) k := by
    rw [Category.assoc, dropProj_comp_π, hk]
  { section_ := diagMorph X d ≫ inv (lam ≫ dropProj X d s)
    id := by
      rw [hfac, Category.assoc, IsIso.inv_hom_id_assoc, diagMorph_comp_π] }

/-- Every `(d + 1)`-component morphism `lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i` of a Latin
hypercube is unconditionally a split epimorphism. -/
theorem IsLatinHypercube.isSplitEpi_comp_π {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam) (i : Fin (d + 1)) :
    IsSplitEpi (lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i) :=
  IsSplitEpi.mk' (hlam.splitEpi_comp_π i)

/-- Every `(d + 1)`-component morphism `lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i` of a Latin
hypercube is unconditionally an epimorphism. -/
theorem IsLatinHypercube.epi_comp_π_unconditional {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam) (i : Fin (d + 1)) :
    Epi (lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i) :=
  (hlam.isSplitEpi_comp_π i).epi

end Epimorphism

section EpimorphismType

/-- In `Type v`, every canonical product projection from a finite power of a nonempty type `X` is
an epimorphism. -/
theorem epi_π_type_of_nonempty {X : Type v} [Nonempty X] (n : ℕ) (i : Fin n) :
    Epi (Pi.π (fun _ : Fin n ↦ X) i) := by
  rw [CategoryTheory.epi_iff_surjective]
  intro x
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨Pi.lift (fun j : Fin n ↦ ↾fun y : X ↦ if j = i then y else x₀) x, ?_⟩
  simp

/-- Every component projection of a Latin hypercube over a nonempty type `X : Type v` is an
epimorphism. -/
theorem IsLatinHypercube.epi_comp_π_type {X L : Type v} [Nonempty X] {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam) :
    ∀ i : Fin (d + 1), Epi (lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i) :=
  hlam.epi_comp_π fun i ↦ epi_π_type_of_nonempty (d + 1) i

end EpimorphismType

section Paratopism

variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]

/-- Group homomorphism `Equiv.Perm (Fin n) →* Aut (∏ᶜ fun _ : Fin n ↦ X)` sending `σ` to the
coordinate-permuting automorphism `CartesianMulticat.piReindex (fun _ ↦ X) σ`. -/
noncomputable def hatPerm (X : C) (n : ℕ) :
    Equiv.Perm (Fin n) →* Aut (∏ᶜ fun _ : Fin n ↦ X) where
  toFun σ := Aut.of
    { hom := CartesianMulticat.piReindex (fun _ : Fin n ↦ X) σ
      inv := CartesianMulticat.piReindex (fun _ : Fin n ↦ X) σ⁻¹
      hom_inv_id := by
        rw [← CartesianMulticat.piReindex_trans (fun _ : Fin n ↦ X) σ σ⁻¹]
        have h : (σ.trans σ⁻¹ : Equiv.Perm (Fin n)) = Equiv.refl (Fin n) := by
          ext i; simp
        rw [h, CartesianMulticat.piReindex_refl]
      inv_hom_id := by
        rw [← CartesianMulticat.piReindex_trans (fun _ : Fin n ↦ X) σ⁻¹ σ]
        have h : (σ⁻¹.trans σ : Equiv.Perm (Fin n)) = Equiv.refl (Fin n) := by
          ext i; simp
        rw [h, CartesianMulticat.piReindex_refl] }
  map_one' := by
    apply Aut.ext; apply Iso.ext
    exact CartesianMulticat.piReindex_refl (fun _ : Fin n ↦ X)
  map_mul' σ τ := by
    apply Aut.ext; apply Iso.ext
    change CartesianMulticat.piReindex (fun _ : Fin n ↦ X) (τ.trans σ) =
      CartesianMulticat.piReindex (fun _ : Fin n ↦ X) τ ≫
        CartesianMulticat.piReindex (fun _ : Fin n ↦ X) σ
    exact CartesianMulticat.piReindex_trans (fun _ : Fin n ↦ X) τ σ

/-- The underlying morphism of `hatPerm X n σ` is `CartesianMulticat.piReindex (fun _ ↦ X) σ`. -/
lemma hatPerm_hom_eq_piReindex (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (hatPerm X n σ).asIso.hom = CartesianMulticat.piReindex (fun _ : Fin n ↦ X) σ := by
  rfl

/-- Composing `(hatPerm X n σ).asIso.hom` with the `i`-th projection recovers the `(σ⁻¹ i)`-th
projection. -/
@[reassoc (attr := simp)]
lemma hatPerm_hom_comp_π (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (hatPerm X n σ).asIso.hom ≫ Pi.π (fun _ : Fin n ↦ X) i =
      Pi.π (fun _ : Fin n ↦ X) (σ⁻¹ i) := by
  rw [hatPerm_hom_eq_piReindex]
  have h := CartesianMulticat.piReindex_π_apply (fun _ : Fin n ↦ X) σ (σ⁻¹ i)
  simpa using h

/-- Composing `(hatPerm X n σ).asIso.inv` with the `i`-th projection recovers the `(σ i)`-th
projection. -/
@[reassoc (attr := simp)]
lemma hatPerm_inv_comp_π (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (hatPerm X n σ).asIso.inv ≫ Pi.π (fun _ : Fin n ↦ X) i =
      Pi.π (fun _ : Fin n ↦ X) (σ i) := by
  rw [← Iso.symm_hom, ← Aut.inv_asIso, ← map_inv, hatPerm_hom_comp_π, inv_inv]

/-- Group homomorphism embedding the base group `Fin n → Aut X` into
`Aut (∏ᶜ fun _ : Fin n ↦ X)` by acting componentwise on factors. -/
noncomputable def baseTupleHom (X : C) (n : ℕ) :
    (Fin n → Aut X) →* Aut (∏ᶜ fun _ : Fin n ↦ X) where
  toFun a := Aut.of (Limits.Pi.mapIso fun i ↦ (a i).asIso)
  map_one' := by
    apply Aut.ext; apply Iso.ext
    change Limits.Pi.map (fun _ : Fin n ↦ 𝟙 X) = 𝟙 (∏ᶜ fun _ : Fin n ↦ X)
    exact Limits.Pi.map_id
  map_mul' a b := by
    apply Aut.ext; apply Iso.ext
    change Limits.Pi.map (fun i : Fin n ↦ (b i).asIso.hom ≫ (a i).asIso.hom) =
      Limits.Pi.map (fun i : Fin n ↦ (b i).asIso.hom) ≫
        Limits.Pi.map (fun i : Fin n ↦ (a i).asIso.hom)
    exact (Limits.Pi.map_comp_map (fun i ↦ (b i).asIso.hom) (fun i ↦ (a i).asIso.hom)).symm

/-- Composing `(baseTupleHom X n a).asIso.hom` with the `i`-th projection applies `(a i).asIso.hom`
to the `i`-th coordinate. -/
@[reassoc (attr := simp)]
lemma baseTupleHom_hom_comp_π (X : C) (n : ℕ) (a : Fin n → Aut X) (i : Fin n) :
    (baseTupleHom X n a).asIso.hom ≫ Pi.π (fun _ : Fin n ↦ X) i =
      Pi.π (fun _ : Fin n ↦ X) i ≫ (a i).asIso.hom :=
  Limits.Pi.mapIso_hom_π (fun i ↦ (a i).asIso) i

/-- Composing `(baseTupleHom X n a).asIso.inv` with the `i`-th projection applies `(a i).asIso.inv`
to the `i`-th coordinate. -/
@[reassoc (attr := simp)]
lemma baseTupleHom_inv_comp_π (X : C) (n : ℕ) (a : Fin n → Aut X) (i : Fin n) :
    (baseTupleHom X n a).asIso.inv ≫ Pi.π (fun _ : Fin n ↦ X) i =
      Pi.π (fun _ : Fin n ↦ X) i ≫ (a i).asIso.inv :=
  Limits.Pi.mapIso_inv_π (fun i ↦ (a i).asIso) i

/-- Group homomorphism `TauCeti.WreathProduct (Aut X) (Fin n) →* Aut (∏ᶜ fun _ : Fin n ↦ X)`
induced by componentwise automorphisms of `X` and coordinate permutations `hatPerm X n`. -/
noncomputable def wreathToAut (X : C) (n : ℕ) :
    TauCeti.WreathProduct (Aut X) (Fin n) →* Aut (∏ᶜ fun _ : Fin n ↦ X) :=
  SemidirectProduct.lift (baseTupleHom X n) (hatPerm X n) fun σ ↦ by
    ext1 a
    apply Aut.ext; apply Iso.ext
    dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    apply Pi.hom_ext
    intro i
    simp only [Aut.mul_asIso, Aut.inv_asIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      baseTupleHom_hom_comp_π, hatPerm_hom_comp_π, hatPerm_inv_comp_π_assoc,
      TauCeti.mulAutArrow_apply_apply_eq_apply_inv_smul, Equiv.Perm.smul_def]
    rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i]

/-- Unfolding characterization of `wreathToAut`. -/
lemma wreathToAut_def (X : C) (n : ℕ) (w : TauCeti.WreathProduct (Aut X) (Fin n)) :
    wreathToAut X n w = baseTupleHom X n w.left * hatPerm X n w.right := by
  rfl

/-- Evaluating `wreathToAut` on a base-group element `SemidirectProduct.inl a` gives
`baseTupleHom X n a`. -/
lemma wreathToAut_inl (X : C) (n : ℕ) (a : Fin n → Aut X) :
    wreathToAut X n (SemidirectProduct.inl a) = baseTupleHom X n a :=
  SemidirectProduct.lift_inl _ _ _ a

/-- Evaluating `wreathToAut` on a top-group permutation `SemidirectProduct.inr σ` gives
`hatPerm X n σ`. -/
lemma wreathToAut_inr (X : C) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    wreathToAut X n (SemidirectProduct.inr σ) = hatPerm X n σ :=
  SemidirectProduct.lift_inr _ _ _ σ

/-- Projection formula for `wreathToAut`: the `i`-th coordinate of `(wreathToAut X n w).asIso.hom`
pulls back to the `(w.right⁻¹ i)`-th coordinate followed by `(w.left i).asIso.hom`. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma wreathToAut_hom_comp_π (X : C) (n : ℕ) (w : TauCeti.WreathProduct (Aut X) (Fin n))
    (i : Fin n) :
    (wreathToAut X n w).asIso.hom ≫ Pi.π (fun _ : Fin n ↦ X) i =
      Pi.π (fun _ : Fin n ↦ X) (w.right⁻¹ i) ≫ (w.left i).asIso.hom := by
  rw [wreathToAut_def, Aut.mul_asIso, Iso.trans_hom, Category.assoc, baseTupleHom_hom_comp_π,
    hatPerm_hom_comp_π_assoc]

private def droppedIndexPerm {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) (s : Fin (d + 1)) :
    Equiv.Perm (Fin d) :=
  ((finSuccAboveEquiv s).trans
    ({ toFun := fun ⟨x, hx⟩ ↦ ⟨σ⁻¹ x, fun h ↦ hx (by simpa using congrArg (⇑σ) h)⟩
       invFun := fun ⟨y, hy⟩ ↦ ⟨σ y, fun h ↦ hy (by simpa using congrArg (⇑σ⁻¹) h)⟩
       left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (σ.apply_symm_apply x)
       right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (σ.symm_apply_apply y) } :
      { x : Fin (d + 1) // x ≠ s } ≃ { y : Fin (d + 1) // y ≠ σ⁻¹ s })).trans
    (finSuccAboveEquiv (σ⁻¹ s)).symm

private lemma droppedIndexPerm_spec {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) (s : Fin (d + 1))
    (k : Fin d) :
    (σ⁻¹ s).succAbove (droppedIndexPerm σ s k) = σ⁻¹ (s.succAbove k) := by
  have h := congrArg Subtype.val ((finSuccAboveEquiv (σ⁻¹ s)).apply_symm_apply
    ⟨σ⁻¹ (s.succAbove k), fun h ↦ s.succAbove_ne k (by simpa using congrArg (⇑σ) h)⟩)
  exact h

private lemma wreathToAut_comp_dropProj (X : C) (d : ℕ)
    (w : TauCeti.WreathProduct (Aut X) (Fin (d + 1))) (s : Fin (d + 1)) :
    (wreathToAut X (d + 1) w).asIso.hom ≫ dropProj X d s =
      dropProj X d (w.right⁻¹ s) ≫
        (wreathToAut X d
          ⟨fun k ↦ w.left (s.succAbove k), (droppedIndexPerm w.right s)⁻¹⟩).asIso.hom := by
  ext k
  rw [Category.assoc, dropProj_comp_π, wreathToAut_hom_comp_π, Category.assoc,
    wreathToAut_hom_comp_π, dropProj_comp_π_assoc, inv_inv, droppedIndexPerm_spec]

/-- Acting on a Latin hypercube on the right by `wreathToAut X (d + 1) w` preserves
`IsLatinHypercube`. -/
theorem IsLatinHypercube.comp_wreathToAut {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam)
    (w : TauCeti.WreathProduct (Aut X) (Fin (d + 1))) :
    IsLatinHypercube (lam ≫ (wreathToAut X (d + 1) w).asIso.hom) :=
  ⟨hlam.pos, fun s ↦ by
    have : IsIso (lam ≫ dropProj X d (w.right⁻¹ s)) := hlam.isIso_dropProj (w.right⁻¹ s)
    rw [Category.assoc, wreathToAut_comp_dropProj, ← Category.assoc]
    infer_instance⟩

/-- Acting on the right by `wreathToAut X (d + 1) w` preserves and reflects `IsLatinHypercube`. -/
theorem IsLatinHypercube.comp_wreathToAut_iff {X L : C} {d : ℕ}
    (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X)
    (w : TauCeti.WreathProduct (Aut X) (Fin (d + 1))) :
    IsLatinHypercube (lam ≫ (wreathToAut X (d + 1) w).asIso.hom) ↔ IsLatinHypercube lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_wreathToAut w⟩
  have h' := h.comp_wreathToAut w⁻¹
  have hid : (wreathToAut X (d + 1) w).asIso.hom ≫ (wreathToAut X (d + 1) w⁻¹).asIso.hom =
      𝟙 (∏ᶜ fun _ : Fin (d + 1) ↦ X) := by
    change (wreathToAut X (d + 1) w⁻¹ * wreathToAut X (d + 1) w).asIso.hom = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rwa [Category.assoc, hid, Category.comp_id] at h'

/-- Permuting coordinates by `hatPerm X (d + 1) σ` (`{^σ λ}`) preserves `IsLatinHypercube`. -/
theorem IsLatinHypercube.comp_hatPerm {X L : C} {d : ℕ}
    {lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam)
    (σ : Equiv.Perm (Fin (d + 1))) :
    IsLatinHypercube (lam ≫ (hatPerm X (d + 1) σ).asIso.hom) := by
  rw [← wreathToAut_inr]
  exact hlam.comp_wreathToAut (SemidirectProduct.inr σ)

/-- Permuting coordinates by `hatPerm X (d + 1) σ` preserves and reflects `IsLatinHypercube`. -/
theorem IsLatinHypercube.comp_hatPerm_iff {X L : C} {d : ℕ}
    (lam : L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X) (σ : Equiv.Perm (Fin (d + 1))) :
    IsLatinHypercube (lam ≫ (hatPerm X (d + 1) σ).asIso.hom) ↔ IsLatinHypercube lam := by
  rw [← wreathToAut_inr]
  exact IsLatinHypercube.comp_wreathToAut_iff lam (SemidirectProduct.inr σ)

/-- Scalar action of `TauCeti.WreathProduct (Aut X) (Fin (d + 1))` on `LatinHypercubeObj X d`. -/
noncomputable instance instSMulWreathProductLatinHypercubeObj (X : C) (d : ℕ) :
    SMul (TauCeti.WreathProduct (Aut X) (Fin (d + 1))) (LatinHypercubeObj X d) where
  smul w a :=
    ⟨a.obj, a.hom ≫ (wreathToAut X (d + 1) w).asIso.hom, a.isLatinHypercube.comp_wreathToAut w⟩

/-- Left `MulAction` of `TauCeti.WreathProduct (Aut X) (Fin (d + 1))` on
`LatinHypercubeObj X d`. -/
noncomputable instance instMulActionWreathProductLatinHypercubeObj (X : C) (d : ℕ) :
    MulAction (TauCeti.WreathProduct (Aut X) (Fin (d + 1))) (LatinHypercubeObj X d) where
  one_smul a := by
    refine LatinHypercubeObj.ext rfl (heq_of_eq ?_)
    simp [HSMul.hSMul, SMul.smul]
  mul_smul w₁ w₂ a := by
    refine LatinHypercubeObj.ext rfl (heq_of_eq ?_)
    change a.hom ≫ (wreathToAut X (d + 1) (w₁ * w₂)).asIso.hom =
      (a.hom ≫ (wreathToAut X (d + 1) w₂).asIso.hom) ≫ (wreathToAut X (d + 1) w₁).asIso.hom
    rw [map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc]

/-- The source object of `w • a` is `a.obj`. -/
@[simp]
lemma LatinHypercubeObj.smul_obj {X : C} {d : ℕ}
    (w : TauCeti.WreathProduct (Aut X) (Fin (d + 1))) (a : LatinHypercubeObj X d) :
    (w • a).obj = a.obj := by
  rfl

/-- The morphism of `w • a` is `a.hom ≫ (wreathToAut X (d + 1) w).asIso.hom`. -/
@[simp]
lemma LatinHypercubeObj.smul_hom {X : C} {d : ℕ}
    (w : TauCeti.WreathProduct (Aut X) (Fin (d + 1))) (a : LatinHypercubeObj X d) :
    (w • a).hom = a.hom ≫ (wreathToAut X (d + 1) w).asIso.hom := by
  rfl

/-- Scalar action of `TauCeti.WreathProduct (Aut X) (Fin (d + 1))` on
`LatinHypercubeClass X d`. -/
noncomputable instance instSMulWreathProductLatinHypercubeClass (X : C) (d : ℕ) :
    SMul (TauCeti.WreathProduct (Aut X) (Fin (d + 1))) (LatinHypercubeClass X d) where
  smul w := LatinHypercubeClass.lift (fun a ↦ LatinHypercubeClass.mk (w • a))
    fun _ _ ⟨α⟩ ↦ LatinHypercubeClass.sound ⟨⟨α.iso, by simp [← Category.assoc]⟩⟩

/-- Evaluating the wreath-product action on a representative class `LatinHypercubeClass.mk a`. -/
@[simp]
lemma LatinHypercubeClass.smul_mk {X : C} {d : ℕ}
    (w : TauCeti.WreathProduct (Aut X) (Fin (d + 1))) (a : LatinHypercubeObj X d) :
    w • LatinHypercubeClass.mk a = LatinHypercubeClass.mk (w • a) := by
  rfl

/-- Left `MulAction` of `TauCeti.WreathProduct (Aut X) (Fin (d + 1))` on
`LatinHypercubeClass X d`. -/
noncomputable instance instMulActionWreathProductLatinHypercubeClass (X : C) (d : ℕ) :
    MulAction (TauCeti.WreathProduct (Aut X) (Fin (d + 1))) (LatinHypercubeClass X d) where
  one_smul q := by
    induction q using LatinHypercubeClass.ind with
    | h a => rw [LatinHypercubeClass.smul_mk, one_smul]
  mul_smul w₁ w₂ q := by
    induction q using LatinHypercubeClass.ind with
    | h a => simp only [LatinHypercubeClass.smul_mk, mul_smul]

/-- Two isomorphism classes of `d`-dimensional Latin hypercubes over `X` are paratopic if one
lies in the `TauCeti.WreathProduct (Aut X) (Fin (d + 1))`-orbit of the other. -/
def AreParatopic {X : C} {d : ℕ} (c₁ c₂ : LatinHypercubeClass X d) : Prop :=
  ∃ w : TauCeti.WreathProduct (Aut X) (Fin (d + 1)), w • c₁ = c₂

/-- Unfolding definition of `AreParatopic`. -/
lemma areParatopic_def {X : C} {d : ℕ} (c₁ c₂ : LatinHypercubeClass X d) :
    AreParatopic c₁ c₂ = (∃ w : TauCeti.WreathProduct (Aut X) (Fin (d + 1)), w • c₁ = c₂) := by
  rfl

/-- Equivalence characterization of `AreParatopic`. -/
@[grind =]
theorem areParatopic_iff {X : C} {d : ℕ} (c₁ c₂ : LatinHypercubeClass X d) :
    AreParatopic c₁ c₂ ↔ ∃ w : TauCeti.WreathProduct (Aut X) (Fin (d + 1)), w • c₁ = c₂ :=
  Iff.rfl

/-- Characterization of `AreParatopic` on representative classes in terms of
`AreIsomorphicHypercubes`. -/
theorem areParatopic_mk_iff {X : C} {d : ℕ} (a b : LatinHypercubeObj X d) :
    AreParatopic (LatinHypercubeClass.mk a) (LatinHypercubeClass.mk b) ↔
      ∃ w : TauCeti.WreathProduct (Aut X) (Fin (d + 1)),
        AreIsomorphicHypercubes (a.hom ≫ (wreathToAut X (d + 1) w).asIso.hom) b.hom := by
  simp [areParatopic_iff]

namespace AreParatopic

/-- Reflexivity of `AreParatopic`. -/
theorem refl {X : C} {d : ℕ} (c : LatinHypercubeClass X d) : AreParatopic c c :=
  ⟨1, one_smul _ c⟩

/-- Symmetry of `AreParatopic`. -/
theorem symm {X : C} {d : ℕ} {c₁ c₂ : LatinHypercubeClass X d} (h : AreParatopic c₁ c₂) :
    AreParatopic c₂ c₁ := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w⁻¹, inv_smul_smul w c₁⟩

/-- Transitivity of `AreParatopic`. -/
theorem trans {X : C} {d : ℕ} {c₁ c₂ c₃ : LatinHypercubeClass X d}
    (h₁ : AreParatopic c₁ c₂) (h₂ : AreParatopic c₂ c₃) : AreParatopic c₁ c₃ := by
  obtain ⟨w₁, rfl⟩ := h₁
  obtain ⟨w₂, rfl⟩ := h₂
  exact ⟨w₂ * w₁, mul_smul w₂ w₁ c₁⟩

/-- `AreParatopic` is an equivalence relation on `LatinHypercubeClass X d`. -/
theorem equivalence (X : C) (d : ℕ) : _root_.Equivalence (AreParatopic (X := X) (d := d)) where
  refl := refl
  symm := symm
  trans := trans

end AreParatopic

end Paratopism

section Witnesses

/-- The Cayley table `(a, b) ↦ (a, b, a * b)` of the non-abelian symmetric group
`Equiv.Perm (Fin 3)` as a morphism in `Type 0`. -/
@[expose] noncomputable def permThreeMulHypercubeHom :
    (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ⟶ ∏ᶜ fun _ : Fin 3 ↦ Equiv.Perm (Fin 3) :=
  Pi.lift fun
    | 0 => ↾_root_.Prod.fst
    | 1 => ↾_root_.Prod.snd
    | 2 => ↾fun p ↦ p.1 * p.2

@[simp]
private lemma permThreeMulHypercubeHom_apply (p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))
    (i : Fin 3) :
    Pi.π (fun _ : Fin 3 ↦ Equiv.Perm (Fin 3)) i (permThreeMulHypercubeHom p) =
      match i with
      | 0 => p.1
      | 1 => p.2
      | 2 => p.1 * p.2 := by
  fin_cases i <;> simp [permThreeMulHypercubeHom]

private noncomputable def permThreeMulDropInv :
    Fin 3 → ((∏ᶜ fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) ⟶
      Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))
  | 0 => ↾fun t ↦
      (Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 1 t *
        (Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 0 t)⁻¹,
        Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 0 t)
  | 1 => ↾fun t ↦
      (Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 0 t,
        (Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 0 t)⁻¹ *
          Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 1 t)
  | 2 => ↾fun t ↦
      (Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 0 t,
        Pi.π (fun _ : Fin 2 ↦ Equiv.Perm (Fin 3)) 1 t)

/-- The multiplication table of `Equiv.Perm (Fin 3)` is a `2`-dimensional Latin hypercube in
`Type 0`. -/
theorem isLatinHypercube_permThreeMul : IsLatinHypercube permThreeMulHypercubeHom := by
  refine ⟨by decide, fun s ↦ ?_⟩
  refine ⟨⟨permThreeMulDropInv s, ?_, ?_⟩⟩
  · ext p
    · fin_cases s <;>
        simp [permThreeMulDropInv, permThreeMulHypercubeHom, Fin.succAbove]
    · fin_cases s <;>
        simp [permThreeMulDropInv, permThreeMulHypercubeHom, Fin.succAbove]
  · apply Pi.hom_ext
    intro k
    ext t
    fin_cases s <;> fin_cases k <;>
      simp [permThreeMulDropInv, permThreeMulHypercubeHom, Fin.succAbove]

/-- Bundled `2`-dimensional Latin hypercube on `Equiv.Perm (Fin 3)` given by group
multiplication. -/
@[expose] noncomputable def permThreeMulObj : LatinHypercubeObj (Equiv.Perm (Fin 3)) 2 :=
  ⟨Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3), permThreeMulHypercubeHom, isLatinHypercube_permThreeMul⟩

/-- All three coordinate projections of `permThreeMulHypercubeHom` are epimorphisms in `Type 0`. -/
theorem epi_permThreeMul_comp_π (i : Fin 3) :
    Epi (permThreeMulHypercubeHom ≫ Pi.π (fun _ : Fin 3 ↦ Equiv.Perm (Fin 3)) i) :=
  isLatinHypercube_permThreeMul.epi_comp_π_type i

/-- A nontrivial wreath-product element on `Fin 3` over `Equiv.Perm (Fin 3)`: inverting the third
coordinate via `Equiv.inv` while swapping the first two coordinates. -/
noncomputable def permThreeSwapInvWreath :
    TauCeti.WreathProduct (Aut (Equiv.Perm (Fin 3))) (Fin 3) :=
  ⟨Pi.mulSingle 2 (Aut.of (Equiv.inv (Equiv.Perm (Fin 3))).toIso), Equiv.swap 0 1⟩

/-- The Cayley table of `Equiv.Perm (Fin 3)` and its `permThreeSwapInvWreath`-image are
paratopic. -/
theorem areParatopic_permThreeMul_swapInv :
    AreParatopic (LatinHypercubeClass.mk permThreeMulObj)
      (permThreeSwapInvWreath • LatinHypercubeClass.mk permThreeMulObj) :=
  ⟨permThreeSwapInvWreath, rfl⟩

/-- `permThreeSwapInvWreath` acts nontrivially on `LatinHypercubeClass (Equiv.Perm (Fin 3)) 2`:
it moves `permThreeMulObj` to a strictly distinct isomorphism class. -/
theorem smul_permThreeMul_ne_self :
    permThreeSwapInvWreath • LatinHypercubeClass.mk permThreeMulObj ≠
      LatinHypercubeClass.mk permThreeMulObj := by
  intro heq
  rw [LatinHypercubeClass.smul_mk, LatinHypercubeClass.mk_eq_mk_iff,
    areIsomorphicHypercubes_iff] at heq
  obtain ⟨α, hα⟩ := heq
  dsimp only [LatinHypercubeObj.smul_obj, permThreeMulObj] at α hα
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let b : Equiv.Perm (Fin 3) := 1
  have h0 := congrArg (fun f ↦ (f ≫ Pi.π (fun _ : Fin 3 ↦ Equiv.Perm (Fin 3)) 0) (a, b)) hα
  have h1 := congrArg (fun f ↦ (f ≫ Pi.π (fun _ : Fin 3 ↦ Equiv.Perm (Fin 3)) 1) (a, b)) hα
  have h2 := congrArg (fun f ↦ (f ≫ Pi.π (fun _ : Fin 3 ↦ Equiv.Perm (Fin 3)) 2) (a, b)) hα
  have h0' : (α.hom (a, b)).1 = b := by
    simpa [permThreeMulObj, permThreeSwapInvWreath] using h0
  have h1' : (α.hom (a, b)).2 = a := by
    simpa [permThreeMulObj, permThreeSwapInvWreath] using h1
  have h2' : (α.hom (a, b)).1 * (α.hom (a, b)).2 = (a * b)⁻¹ := by
    simpa [permThreeMulObj, permThreeSwapInvWreath, Aut.of, Equiv.toIso,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0)
        (by decide : (2 : Fin 3) ≠ 1)] using h2
  rw [h0', h1'] at h2'
  have hval := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h2'
  have hne : (b * a) 0 ≠ (a * b)⁻¹ 0 := by decide
  exact hne hval

/-- Negative `d = 0` counterexample: the identity on the `1`-fold power of `Equiv.Perm (Fin 3)`
is not a Latin hypercube. -/
theorem not_isLatinHypercube_permThree_zero :
    ¬ IsLatinHypercube (𝟙 (∏ᶜ fun _ : Fin 1 ↦ Equiv.Perm (Fin 3))) :=
  not_isLatinHypercube_zero _

/-- Morphism `(a, b) ↦ (a, b, 1)` on `Equiv.Perm (Fin 3)` failing the Latin hypercube
bijectivity property at `d = 2`. -/
noncomputable def permThreeConstThirdHom :
    (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) ⟶ ∏ᶜ fun _ : Fin 3 ↦ Equiv.Perm (Fin 3) :=
  Pi.lift fun
    | 0 => ↾_root_.Prod.fst
    | 1 => ↾_root_.Prod.snd
    | 2 => ↾fun _ ↦ 1

/-- Negative `d = 2` counterexample: `permThreeConstThirdHom` fails `IsLatinHypercube` despite
having positive dimension `d = 2`. -/
theorem not_isLatinHypercube_permThreeConstThird :
    ¬ IsLatinHypercube permThreeConstThirdHom := by
  intro h
  have : IsIso (permThreeConstThirdHom ≫ dropProj (Equiv.Perm (Fin 3)) 2 0) :=
    h.isIso_dropProj 0
  have hinj : Function.Injective (permThreeConstThirdHom ≫ dropProj (Equiv.Perm (Fin 3)) 2 0) :=
    injective_of_mono _
  have heq : (permThreeConstThirdHom ≫ dropProj (Equiv.Perm (Fin 3)) 2 0) (1, 1) =
      (permThreeConstThirdHom ≫ dropProj (Equiv.Perm (Fin 3)) 2 0) (Equiv.swap 0 1, 1) := by
    apply Limits.Types.limit_ext
    rintro ⟨k⟩
    fin_cases k <;> simp [permThreeConstThirdHom, Fin.succAbove]
  have hpair := congrArg _root_.Prod.fst (hinj heq)
  exact (by decide : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1) hpair

end Witnesses

end Papers.arxiv_2402_19077

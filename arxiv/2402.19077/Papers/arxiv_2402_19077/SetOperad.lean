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

public import PaperLib.CategoryTheory.Operad.Suboperad
public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.Hypercube.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Papers.arxiv_2402_19077.Basic

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Set-Theoretic Operad of Latin Hypercubes and Pullback Composition

This module formalizes Sections 1–3 of Linckelmann's *The operad of Latin hypercubes*
(`arXiv:2402.19077v2`, `main.tex`) in the category `Type v`,
developing subset Latin hypercubes, unique subset realization of arbitrary `Type v` Latin
hypercubes, the graph characterization of Latin maps `IsLatinMap`, the positive-arity Latin
suboperad `setLatinSuboperad` of `Operad.typeEnd X` (`Theorem \ref{thm1}`), the `d = 1`
group identification with `Equiv.Perm X`, the pullback characterization of partial composition
(`Proposition \ref{iProp}`), and concrete non-abelian witnesses on `Equiv.Perm (Fin 3)`.
Note that `ℕ` is `0`-based in Lean (so `(setLatinSuboperad X).arity 0 = ∅` while matching
`1`-based `\mathbb{N}` for `0 < d`), all results hold without `[Nonempty X]`, and on `Fin 1`,
`partialCompFin` at `0` directly matches `Equiv.Perm` multiplication `(p * q) x = p (q x)`.

## Main declarations

- `Papers.arxiv_2402_19077.IsLatinHypercubeSubset`,
  `Papers.arxiv_2402_19077.subsetHypercubeHom`,
  `Papers.arxiv_2402_19077.isLatinHypercube_subsetHypercubeHom_iff`,
  `Papers.arxiv_2402_19077.isLatinHypercubeSubset_finThree_iff_isOrthogonalArray3`,
  `Papers.arxiv_2402_19077.existsUnique_subset_iso_of_isLatinHypercube`,
  `Papers.arxiv_2402_19077.isHypercubeIso_eq_of_isLatinHypercube`: subset Latin hypercubes,
  `d = 2` equivalence with `LatinSquare.IsOrthogonalArray3`, and unique canonical realization.
- `Papers.arxiv_2402_19077.IsLatinMap`, `Papers.arxiv_2402_19077.isLatinMap_fin_iff`,
  `Papers.arxiv_2402_19077.isLatinMap_fin_succAbove_iff`,
  `Papers.arxiv_2402_19077.IsLatinMap.reindex`,
  `Papers.arxiv_2402_19077.IsLatinMap.surjective`,
  `Papers.arxiv_2402_19077.graphSubset`,
  `Papers.arxiv_2402_19077.graphSubset_eq_hypercubeGraph`,
  `Papers.arxiv_2402_19077.isLatinMap_iff_isLatinHypercubeSubset_graphSubset`,
  `Papers.arxiv_2402_19077.isLatinMap_finTwo_iff_isLatinSquare`,
  `Papers.arxiv_2402_19077.isLatinMap_fin_iff_latinSquare_isLatinHypercube`,
  `Papers.arxiv_2402_19077.latinMapSet`,
  `Papers.arxiv_2402_19077.existsUnique_isLatinMap_graphSubset_eq`,
  `Papers.arxiv_2402_19077.existsUnique_latinMapSet_iso_of_isLatinHypercube`: Latin maps
  `(I → X) → X`, reindexing, surjectivity, graph correspondence, `d = 2` equivalence with
  `IsLatinSquare`, bridges to `LatinSquare.hypercubeGraph` and `LatinSquare.IsLatinHypercube`, and
  unique graph-map realization.
- `Papers.arxiv_2402_19077.isLatinMap_typeEnd_unit`,
  `Papers.arxiv_2402_19077.IsLatinMap.partialComp`,
  `Papers.arxiv_2402_19077.finGraftIndexEquiv`,
  `Papers.arxiv_2402_19077.partialCompFin`,
  `Papers.arxiv_2402_19077.partialCompFin_apply`,
  `Papers.arxiv_2402_19077.IsLatinMap.partialCompFin`,
  `Papers.arxiv_2402_19077.setLatinSuboperad`,
  `Papers.arxiv_2402_19077.latinMapFinOneEquivPerm`,
  `Papers.arxiv_2402_19077.mem_graphSubset_latinMapFinOneEquivPerm_symm`: identity and
  partial-composition closure, `setLatinSuboperad X`, and the `d = 1` equivalence with
  `Equiv.Perm X`.
- `Papers.arxiv_2402_19077.graftOuterVec`, `Papers.arxiv_2402_19077.graftInnerVec`,
  `Papers.arxiv_2402_19077.mem_graphSubset_partialCompFin_iff`,
  `Papers.arxiv_2402_19077.mem_graphSubset_partialCompFin_iff_existsUnique`,
  `Papers.arxiv_2402_19077.pullbackAlpha`, `Papers.arxiv_2402_19077.pullbackBeta`,
  `Papers.arxiv_2402_19077.graphProj`,
  `Papers.arxiv_2402_19077.isPullback_graphSubset_partialCompFin`,
  `Papers.arxiv_2402_19077.isLatinHypercubeSubset_graphSubset_partialCompFin`: pullback square
  characterization of partial composition on graph subsets.
- `Papers.arxiv_2402_19077.permThreeMulMap`,
  `Papers.arxiv_2402_19077.permThreeOppMulMap`,
  `Papers.arxiv_2402_19077.permThreeMulMap_mem_setLatinSuboperad`,
  `Papers.arxiv_2402_19077.partialCompFin_permThreeMul_zero_ne_one`,
  `Papers.arxiv_2402_19077.constOne_notMem_setLatinSuboperad`,
  `Papers.arxiv_2402_19077.setLatinSuboperad_permThree_arity_zero`: non-abelian witnesses on
  `Equiv.Perm (Fin 3)` and negative separation witnesses.

## Source correspondence

Corresponds to `main.tex` v2:

- Subset hypercubes and graph correspondence (`lines 184–215`): `IsLatinHypercubeSubset`,
  `subsetHypercubeHom`, `isLatinHypercube_subsetHypercubeHom_iff`,
  `isLatinHypercubeSubset_finThree_iff_isOrthogonalArray3`,
  `existsUnique_subset_iso_of_isLatinHypercube`, `isHypercubeIso_eq_of_isLatinHypercube`,
  `IsLatinMap`, `graphSubset`, `graphSubset_eq_hypercubeGraph`,
  `isLatinMap_iff_isLatinHypercubeSubset_graphSubset`, `isLatinMap_finTwo_iff_isLatinSquare`,
  `isLatinMap_fin_iff_latinSquare_isLatinHypercube`, `IsLatinMap.surjective`, `latinMapSet`,
  `existsUnique_isLatinMap_graphSubset_eq`, `existsUnique_latinMapSet_iso_of_isLatinHypercube`.
- Theorem `\label{thm1}` (`lines 217–220`, `230–232`) and Lemma `\label{Lem-closed}`
  (`lines 294–333`): `isLatinMap_typeEnd_unit`, `IsLatinMap.partialComp`, `finGraftIndexEquiv`,
  `partialCompFin`, `partialCompFin_apply`, `IsLatinMap.partialCompFin`, `setLatinSuboperad`,
  `setLatinSuboperad_arity_pos`, `setLatinSuboperad_arity_zero`.
- Unary group identification (`lines 235–242`): `latinMapFinOneEquivPerm`,
  `latinMapFinOneEquivPerm_partialCompFin`, `mem_graphSubset_latinMapFinOneEquivPerm_symm`.
- Proposition `\label{iProp}` (`lines 752–789`): `mem_graphSubset_partialCompFin_iff`,
  `mem_graphSubset_partialCompFin_iff_existsUnique`, `pullbackAlpha`, `pullbackBeta`, `graphProj`,
  `isPullback_graphSubset_partialCompFin`, `isLatinHypercubeSubset_graphSubset_partialCompFin`.
-/

public section

namespace Papers.arxiv_2402_19077

open CategoryTheory CategoryTheory.Limits

universe v

/-! ### Subset Latin hypercubes and canonical isomorphism -/

section SubsetHypercube

/-- A subset `L ⊆ (Fin (d + 1) → X)` is a Latin hypercube of dimension `d` over `X` when `0 < d`
and every choice of `d` coordinates (avoiding `s`) uniquely determines an element `x ∈ L`. -/
def IsLatinHypercubeSubset {X : Type v} {d : ℕ} (L : Set (Fin (d + 1) → X)) : Prop :=
  0 < d ∧ ∀ (s : Fin (d + 1)) (y : Fin d → X),
    ∃! x : Fin (d + 1) → X, x ∈ L ∧ ∀ k : Fin d, x (s.succAbove k) = y k

/-- Definitional unfolding of `IsLatinHypercubeSubset`. -/
lemma isLatinHypercubeSubset_def {X : Type v} {d : ℕ} (L : Set (Fin (d + 1) → X)) :
    IsLatinHypercubeSubset L = (0 < d ∧ ∀ (s : Fin (d + 1)) (y : Fin d → X),
      ∃! x : Fin (d + 1) → X, x ∈ L ∧ ∀ k : Fin d, x (s.succAbove k) = y k) := by rfl

/-- Characterization of `IsLatinHypercubeSubset L`. -/
@[grind =]
theorem isLatinHypercubeSubset_iff {X : Type v} {d : ℕ} (L : Set (Fin (d + 1) → X)) :
    IsLatinHypercubeSubset L ↔ 0 < d ∧ ∀ (s : Fin (d + 1)) (y : Fin d → X),
      ∃! x : Fin (d + 1) → X, x ∈ L ∧ ∀ k : Fin d, x (s.succAbove k) = y k := by rfl

/-- Canonical morphism `↥L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X` in `Type v`. -/
noncomputable def subsetHypercubeHom {X : Type v} {d : ℕ} (L : Set (Fin (d + 1) → X)) :
    ↥L ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X :=
  Pi.lift fun i ↦ ↾fun x : ↥L ↦ x.1 i

/-- Definitional unfolding of `subsetHypercubeHom`. -/
lemma subsetHypercubeHom_def {X : Type v} {d : ℕ} (L : Set (Fin (d + 1) → X)) :
    subsetHypercubeHom L = Pi.lift fun i ↦ ↾fun x : ↥L ↦ x.1 i := by rfl

/-- Composing `subsetHypercubeHom L` with the `i`-th product projection recovers `x ↦ x.1 i`. -/
@[reassoc (attr := simp)]
lemma subsetHypercubeHom_comp_π {X : Type v} {d : ℕ} (L : Set (Fin (d + 1) → X))
    (i : Fin (d + 1)) :
    subsetHypercubeHom L ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i = ↾fun x : ↥L ↦ x.1 i := by
  simp [subsetHypercubeHom]

/-- Pointwise evaluation of the `i`-th coordinate projection of `subsetHypercubeHom L x`. -/
lemma pi_subsetHypercubeHom_apply {X : Type v} {d : ℕ} (L : Set (Fin (d + 1) → X))
    (i : Fin (d + 1)) (x : ↥L) :
    Pi.π (fun _ : Fin (d + 1) ↦ X) i (subsetHypercubeHom L x) = x.1 i := by
  rw [subsetHypercubeHom_def]; simp

private lemma subtype_existsUnique_iff {α : Type v} {L : Set α} {P : α → Prop} :
    (∃! x : ↥L, P x.1) ↔ ∃! x : α, x ∈ L ∧ P x := by
  constructor
  · rintro ⟨⟨x, hx⟩, hPx, huniq⟩
    exact ⟨x, ⟨hx, hPx⟩, fun y ⟨hy, hPy⟩ ↦ congrArg Subtype.val (huniq ⟨y, hy⟩ hPy)⟩
  · rintro ⟨x, ⟨hx, hPx⟩, huniq⟩
    exact ⟨⟨x, hx⟩, hPx, fun ⟨y, hy⟩ hPy ↦ Subtype.ext (huniq y ⟨hy, hPy⟩)⟩

/-- A subset `L ⊆ (Fin (d + 1) → X)` satisfies `IsLatinHypercubeSubset L` if and only if
`subsetHypercubeHom L` is a categorical Latin hypercube in `Type v`. -/
theorem isLatinHypercube_subsetHypercubeHom_iff {X : Type v} {d : ℕ}
    (L : Set (Fin (d + 1) → X)) :
    IsLatinHypercube (subsetHypercubeHom L) ↔ IsLatinHypercubeSubset L := by
  rw [isLatinHypercube_iff, isLatinHypercubeSubset_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun s ↦ ?_
  rw [isIso_iff_bijective, Function.bijective_iff_existsUnique]
  let e : (∏ᶜ fun _ : Fin d ↦ X) ≃ (Fin d → X) :=
    (Types.productIso.{0, v} (fun _ : Fin d ↦ X)).toEquiv
  have he : ∀ (x : ↥L) (t : ∏ᶜ fun _ : Fin d ↦ X),
      (subsetHypercubeHom L ≫ dropProj X d s) x = t ↔
        ∀ k : Fin d, x.1 (s.succAbove k) = e t k := by
    intro x t
    have hcomp : ∀ k : Fin d,
        e ((subsetHypercubeHom L ≫ dropProj X d s) x) k = x.1 (s.succAbove k) := fun k ↦ by
      have hk := Types.productIso_hom_comp_eval_apply (fun _ : Fin d ↦ X) k
        ((subsetHypercubeHom L ≫ dropProj X d s) x)
      change e ((subsetHypercubeHom L ≫ dropProj X d s) x) k =
        Pi.π (fun _ : Fin d ↦ X) k ((subsetHypercubeHom L ≫ dropProj X d s) x) at hk
      rw [hk]
      change (subsetHypercubeHom L ≫ dropProj X d s ≫ Pi.π (fun _ : Fin d ↦ X) k) x = _
      rw [dropProj_comp_π, subsetHypercubeHom_comp_π]; rfl
    exact ⟨fun h k ↦ (hcomp k).symm.trans (congrArg (fun z ↦ e z k) h),
      fun h ↦ e.injective (funext fun k ↦ (hcomp k).trans (h k))⟩
  calc
    (∀ t : ∏ᶜ fun _ : Fin d ↦ X, ∃! x : ↥L, (subsetHypercubeHom L ≫ dropProj X d s) x = t)
      ↔ ∀ y : Fin d → X, ∃! x : ↥L, (subsetHypercubeHom L ≫ dropProj X d s) x = e.symm y :=
        ⟨fun h y ↦ h (e.symm y), fun h t ↦ e.symm_apply_apply t ▸ h (e t)⟩
    _ ↔ ∀ y : Fin d → X, ∃! x : ↥L, ∀ k : Fin d, x.1 (s.succAbove k) = y k :=
        forall_congr' fun y ↦ by simp only [he, e.apply_symm_apply]
    _ ↔ ∀ y : Fin d → X, ∃! x : Fin (d + 1) → X, x ∈ L ∧ ∀ k : Fin d, x (s.succAbove k) = y k :=
        forall_congr' fun y ↦
          subtype_existsUnique_iff (L := L) (P := fun x ↦ ∀ k : Fin d, x (s.succAbove k) = y k)

/-- At `d = 2`, `IsLatinHypercubeSubset L` is equivalent to `LatinSquare.IsOrthogonalArray3 L`. -/
theorem isLatinHypercubeSubset_finThree_iff_isOrthogonalArray3 {X : Type v}
    (L : Set (Fin 3 → X)) :
    IsLatinHypercubeSubset L ↔ LatinSquare.IsOrthogonalArray3 L := by
  rw [isLatinHypercubeSubset_iff, LatinSquare.isOrthogonalArray3_iff]
  constructor
  · rintro ⟨_, hL⟩ i j hij a b
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [Fin.forall_fin_two, Fin.succAbove] using hL 2 ![a, b]
    · simpa [Fin.forall_fin_two, Fin.succAbove] using hL 1 ![a, b]
    · convert hL 2 ![b, a] using 3; simp [Fin.forall_fin_two, Fin.succAbove]; tauto
    · exact (hij rfl).elim
    · simpa [Fin.forall_fin_two, Fin.succAbove] using hL 0 ![a, b]
    · convert hL 1 ![b, a] using 3; simp [Fin.forall_fin_two, Fin.succAbove]; tauto
    · convert hL 0 ![b, a] using 3; simp [Fin.forall_fin_two, Fin.succAbove]; tauto
    · exact (hij rfl).elim
  · intro hOA
    refine ⟨by decide, fun s y ↦ ?_⟩
    have hne : s.succAbove 0 ≠ s.succAbove 1 :=
      Fin.succAbove_right_injective.ne (by decide : (0 : Fin 2) ≠ 1)
    simpa [Fin.forall_fin_two] using hOA (s.succAbove 0) (s.succAbove 1) hne (y 0) (y 1)

/-- Every Latin hypercube `lam : A ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X` in `Type v` is isomorphic to
`subsetHypercubeHom L` for a unique subset `L : Set (Fin (d + 1) → X)` with
`IsLatinHypercubeSubset L`. -/
theorem existsUnique_subset_iso_of_isLatinHypercube {X A : Type v} {d : ℕ}
    {lam : A ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam) :
    ∃! L : Set (Fin (d + 1) → X),
      IsLatinHypercubeSubset L ∧ AreIsomorphicHypercubes lam (subsetHypercubeHom L) := by
  let coords : A → Fin (d + 1) → X := fun a i ↦ Pi.π (fun _ : Fin (d + 1) ↦ X) i (lam a)
  let L : Set (Fin (d + 1) → X) := Set.range coords
  have hinj_lam : Function.Injective lam := (mono_iff_injective lam).mp hlam.mono
  have hinj_coords : Function.Injective coords := fun a₁ a₂ ha ↦ hinj_lam <|
    (Types.productIso.{0, v} (fun _ : Fin (d + 1) ↦ X)).toEquiv.injective <| funext fun i ↦ by
      simpa [Types.productIso_hom_comp_eval_apply] using congrFun ha i
  let e : A ≃ ↥L := Equiv.ofInjective coords hinj_coords
  have hiso : IsHypercubeIso lam (subsetHypercubeHom L) :=
    { iso := e.toIso
      comp_eq := Pi.hom_ext _ _ fun i ↦ by
        ext a
        change Pi.π (fun _ : Fin (d + 1) ↦ X) i (subsetHypercubeHom L (e a)) = coords a i
        rw [pi_subsetHypercubeHom_apply]; rfl }
  have hsub : IsLatinHypercubeSubset L :=
    (isLatinHypercube_subsetHypercubeHom_iff L).mp
      ((AreIsomorphicHypercubes.isLatinHypercube_iff ⟨hiso⟩).mp hlam)
  refine ⟨L, ⟨hsub, ⟨hiso⟩⟩, fun L' ⟨_, ⟨α⟩⟩ ↦ ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨α.iso.inv ⟨x, hx⟩, funext fun i ↦ ?_⟩
    have hinv : α.iso.inv ≫ lam = subsetHypercubeHom L' := by
      calc α.iso.inv ≫ lam = α.iso.inv ≫ (α.iso.hom ≫ subsetHypercubeHom L') :=
            congrArg (α.iso.inv ≫ ·) α.comp_eq.symm
        _ = (α.iso.inv ≫ α.iso.hom) ≫ subsetHypercubeHom L' := (Category.assoc _ _ _).symm
        _ = subsetHypercubeHom L' := by rw [α.iso.inv_hom_id, Category.id_comp]
    have hcomp : coords (α.iso.inv ⟨x, hx⟩) i =
        Pi.π (fun _ : Fin (d + 1) ↦ X) i (subsetHypercubeHom L' ⟨x, hx⟩) :=
      congrArg (fun f ↦ Pi.π (fun _ : Fin (d + 1) ↦ X) i (f ⟨x, hx⟩)) hinv
    exact hcomp.trans (pi_subsetHypercubeHom_apply L' i ⟨x, hx⟩)
  · rintro ⟨a, rfl⟩
    let y : ↥L' := α.iso.hom a
    have hy : y.1 = coords a := funext fun i ↦ by
      have hcomp : (α.iso.hom ≫ subsetHypercubeHom L' ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i) a =
          (lam ≫ Pi.π (fun _ : Fin (d + 1) ↦ X) i) a := by rw [← Category.assoc, α.comp_eq]
      change Pi.π (fun _ : Fin (d + 1) ↦ X) i (subsetHypercubeHom L' y) = coords a i at hcomp
      simpa [pi_subsetHypercubeHom_apply] using hcomp
    exact hy ▸ y.2

/-- Any two `IsHypercubeIso` witnesses from a Latin hypercube `lam` to `lam'` are equal. -/
theorem isHypercubeIso_eq_of_isLatinHypercube {X A A' : Type v} {d : ℕ}
    {lam : A ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} {lam' : A' ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X}
    (hlam : IsLatinHypercube lam) (α β : IsHypercubeIso lam lam') : α = β :=
  IsHypercubeIso.ext (((AreIsomorphicHypercubes.isLatinHypercube_iff ⟨α⟩).mp hlam).iso_unique α β)

end SubsetHypercube

/-! ### Latin maps and graph correspondence -/

section LatinMaps

/-- A map `f : (I → X) → X` on a nonempty index set `I` is a Latin map when fixing any `c : X` and
all coordinates except `s : I` uniquely determines the `s`-th input coordinate. -/
def IsLatinMap {X : Type v} {I : Type} (f : (I → X) → X) : Prop :=
  Nonempty I ∧ ∀ (s : I) (y : {i : I // i ≠ s} → X) (c : X),
    ∃! a : X, f (fun i ↦ by classical exact if h : i = s then a else y ⟨i, h⟩) = c

/-- Definitional unfolding of `IsLatinMap`. -/
lemma isLatinMap_def {X : Type v} {I : Type} (f : (I → X) → X) :
    IsLatinMap f = (Nonempty I ∧ ∀ (s : I) (y : {i : I // i ≠ s} → X) (c : X),
      ∃! a : X, f (fun i ↦ by classical exact if h : i = s then a else y ⟨i, h⟩) = c) := by rfl

/-- Characterization of `IsLatinMap f` by nonemptiness of `I` and unique solvability in every
single input coordinate. -/
@[grind =]
theorem isLatinMap_iff {X : Type v} {I : Type} (f : (I → X) → X) :
    IsLatinMap f ↔ Nonempty I ∧ ∀ (s : I) (y : {i : I // i ≠ s} → X) (c : X),
      ∃! a : X, f (fun i ↦ by classical exact if h : i = s then a else y ⟨i, h⟩) = c := by rfl

/-- Characterization of `IsLatinMap f` for `f : (Fin (d + 1) → X) → X` using `Fin.insertNth`. -/
theorem isLatinMap_fin_iff {X : Type v} {d : ℕ} (f : (Fin (d + 1) → X) → X) :
    IsLatinMap f ↔
      ∀ (s : Fin (d + 1)) (y : Fin d → X) (c : X), ∃! a : X, f (s.insertNth a y) = c := by
  classical
  rw [isLatinMap_iff]
  constructor
  · rintro ⟨_, hf⟩ s y c
    let y' : {i : Fin (d + 1) // i ≠ s} → X := fun ⟨i, hi⟩ ↦
      if hlt : i < s then y (i.castPred (Fin.ne_last_of_lt hlt))
      else y (i.pred (Fin.ne_zero_of_lt ((Fin.lt_or_lt_of_ne hi).resolve_left hlt)))
    have heq : ∀ a : X, s.insertNth a y = fun i ↦ if h : i = s then a else y' ⟨i, h⟩ := by
      intro a
      rw [Fin.insertNth_eq_iff]
      refine ⟨by simp, funext fun k ↦ ?_⟩
      simp only [Fin.removeNth, Fin.succAbove_ne, ↓reduceDIte, y']
      split_ifs with hlt
      · rw [Fin.castPred_succAbove _ _ ((Fin.succAbove_lt_iff_castSucc_lt s k).mp hlt)]
      · rw [Fin.pred_succAbove _ _ (Fin.not_lt.mp
          ((Fin.succAbove_lt_iff_castSucc_lt s k).not.mp hlt))]
    simpa [heq] using hf s y' c
  · intro hf
    refine ⟨⟨0⟩, fun s y' c ↦ ?_⟩
    let y : Fin d → X := fun k ↦ y' ⟨s.succAbove k, Fin.succAbove_ne s k⟩
    have heq : ∀ a : X, (fun i ↦ if h : i = s then a else y' ⟨i, h⟩) = s.insertNth a y := by
      intro a
      rw [Fin.eq_insertNth_iff]
      exact ⟨by simp, funext fun k ↦ by simp [Fin.removeNth, Fin.succAbove_ne, y]⟩
    simpa [heq] using hf s y c

/-- Tuple-completion characterization of `IsLatinMap` on `Fin (d + 1)` using `s.succAbove`. -/
theorem isLatinMap_fin_succAbove_iff {X : Type v} {d : ℕ} (f : (Fin (d + 1) → X) → X) :
    IsLatinMap f ↔ ∀ (s : Fin (d + 1)) (y : Fin d → X) (c : X),
      ∃! x : Fin (d + 1) → X, f x = c ∧ ∀ k : Fin d, x (s.succAbove k) = y k := by
  rw [isLatinMap_fin_iff]
  refine forall_congr' fun s ↦ forall_congr' fun y ↦ forall_congr' fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha, huniq⟩
    refine ⟨s.insertNth a y, ⟨ha, fun k ↦ by simp⟩, fun x ⟨hx, hxk⟩ ↦ ?_⟩
    have heq : s.insertNth (x s) y = x :=
      Fin.insertNth_eq_iff.mpr ⟨rfl, funext fun k ↦ (hxk k).symm⟩
    have hsa : x s = a := huniq (x s) (by dsimp only; rw [heq]; exact hx)
    rw [← heq, hsa]
  · rintro ⟨x, ⟨hx, hxk⟩, huniq⟩
    refine ⟨x s, ?_, fun a ha ↦ ?_⟩
    · have heq : s.insertNth (x s) y = x :=
        Fin.insertNth_eq_iff.mpr ⟨rfl, funext fun k ↦ (hxk k).symm⟩
      dsimp only; rw [heq]; exact hx
    · simpa using congrFun (huniq (s.insertNth a y) ⟨ha, fun k ↦ by simp⟩) s

/-- Reindexing along a bijection of finite index sets preserves `IsLatinMap`. -/
theorem IsLatinMap.reindex {X : Type v} {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) {f : (I → X) → X} (hf : IsLatinMap f) :
    IsLatinMap ((Operad.typeEnd X).reindex e f) := by
  classical
  let f' : (Operad.typeEnd X).Op I := f
  change IsLatinMap ((Operad.typeEnd X).reindex e f')
  refine ⟨hf.1.map e.symm, fun s' y' c ↦ ?_⟩
  let s : I := e s'
  let y : {i : I // i ≠ s} → X :=
    fun ⟨i, hi⟩ ↦ y' ⟨e.symm i, fun h ↦ hi (e.symm_apply_eq.mp h)⟩
  have heq : ∀ a : X, ((fun i' ↦ if h' : i' = s' then a else y' ⟨i', h'⟩) ∘ e.symm) =
      fun i ↦ if h : i = s then a else y ⟨i, h⟩ := by
    intro a; funext i; dsimp only [Function.comp_apply]
    by_cases h : i = s
    · subst h; simp [s]
    · have h' : e.symm i ≠ s' := fun eq ↦ h (e.symm_apply_eq.mp eq)
      simp [h, h', y]
  simpa [Operad.typeEnd_reindex_apply, heq] using hf.2 s y c

/-- Reindexing along a bijection of finite index sets preserves and reflects `IsLatinMap`. -/
@[simp, grind =]
theorem isLatinMap_reindex_iff {X : Type v} {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (f : (Operad.typeEnd X).Op I) :
    IsLatinMap ((Operad.typeEnd X).reindex e f) ↔ IsLatinMap (f : (I → X) → X) :=
  ⟨fun h ↦ by simpa using h.reindex e.symm, IsLatinMap.reindex e⟩

/-- Every Latin map is surjective (without requiring `[Nonempty X]`). -/
theorem IsLatinMap.surjective {X : Type v} {I : Type}
    {f : (I → X) → X} (hf : IsLatinMap f) : Function.Surjective f := fun c ↦ by
  obtain ⟨s⟩ := hf.1
  obtain ⟨_, ha, _⟩ := hf.2 s (fun _ ↦ c) c
  exact ⟨_, ha⟩

/-- The graph subset `{t : Fin (d + 1) → X | f (t ∘ Fin.castSucc) = t (Fin.last d)}`. -/
def graphSubset {X : Type v} {d : ℕ} (f : (Fin d → X) → X) : Set (Fin (d + 1) → X) :=
  {t | f (t ∘ Fin.castSucc) = t (Fin.last d)}

/-- Definitional unfolding of `graphSubset`. -/
lemma graphSubset_def {X : Type v} {d : ℕ} (f : (Fin d → X) → X) :
    graphSubset f = {t | f (t ∘ Fin.castSucc) = t (Fin.last d)} := by rfl

/-- Membership characterization for `graphSubset f`. -/
@[simp, grind =]
lemma mem_graphSubset_iff {X : Type v} {d : ℕ} (f : (Fin d → X) → X) (t : Fin (d + 1) → X) :
    t ∈ graphSubset f ↔ f (t ∘ Fin.castSucc) = t (Fin.last d) := by rfl

/-- `graphSubset f` coincides with `LatinSquare.hypercubeGraph f`. -/
theorem graphSubset_eq_hypercubeGraph {X : Type v} {d : ℕ} (f : (Fin d → X) → X) :
    graphSubset f = LatinSquare.hypercubeGraph f := by
  ext t
  rw [mem_graphSubset_iff, LatinSquare.mem_hypercubeGraph]
  rfl

/-- For `0 < d`, `f : (Fin d → X) → X` is a Latin map if and only if `graphSubset f` is a Latin
hypercube subset of `Fin (d + 1) → X`. -/
theorem isLatinMap_iff_isLatinHypercubeSubset_graphSubset {X : Type v} {d : ℕ}
    (hd : 0 < d) (f : (Fin d → X) → X) :
    IsLatinMap f ↔ IsLatinHypercubeSubset (graphSubset f) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [isLatinHypercubeSubset_iff, isLatinMap_fin_succAbove_iff]
  refine ⟨fun hf ↦ ⟨Nat.succ_pos m, fun s y ↦ ?_⟩, fun ⟨_, hL⟩ i y c ↦ ?_⟩
  · cases s using Fin.lastCases with
    | last =>
      refine ⟨Fin.snoc y (f y), ⟨by simp, fun k ↦ by simp⟩, fun t ⟨ht, htk⟩ ↦ ?_⟩
      have htc : Fin.init t = y := funext fun k ↦ by simpa [Fin.init] using htk k
      have htl : t (Fin.last (m + 1)) = f y :=
        ((mem_graphSubset_iff f t).mp ht).symm.trans (congrArg f htc)
      simpa [htc, htl] using (Fin.snoc_init_self t).symm
    | cast i =>
      obtain ⟨x, ⟨hx, hxk⟩, huniq⟩ := hf i (y ∘ Fin.castSucc) (y (Fin.last m))
      have hne : i.castSucc ≠ Fin.last (m + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last i)
      refine ⟨Fin.snoc x (y (Fin.last m)), ⟨by simp [hx], ?_⟩, fun t ⟨ht, htk⟩ ↦ ?_⟩
      · rw [Fin.forall_iff_castSucc]
        exact ⟨by rw [Fin.succAbove_ne_last_last hne, Fin.snoc_last],
          fun k ↦ by rw [Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc]; exact hxk k⟩
      · have htl : t (Fin.last (m + 1)) = y (Fin.last m) := by
          simpa [Fin.succAbove_ne_last_last hne] using htk (Fin.last m)
        have htc : Fin.init t = x := huniq (t ∘ Fin.castSucc)
          ⟨by rw [mem_graphSubset_iff, htl] at ht; exact ht,
            fun k ↦ by simpa [Fin.castSucc_succAbove_castSucc] using htk k.castSucc⟩
        rw [← htc, ← htl]; exact (Fin.snoc_init_self t).symm
  · have hne : i.castSucc ≠ Fin.last (m + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last i)
    let yc : Fin (m + 1) → X := Fin.snoc y c
    obtain ⟨t, ⟨ht, htk⟩, huniq⟩ := hL i.castSucc yc
    refine ⟨t ∘ Fin.castSucc, ⟨?_, fun k ↦ ?_⟩, fun x ⟨hx, hxk⟩ ↦ ?_⟩
    · have htl : t (Fin.last (m + 1)) = c := by
        simpa [yc, Fin.succAbove_ne_last_last hne] using htk (Fin.last m)
      simpa [htl] using ht
    · simpa [yc, Fin.castSucc_succAbove_castSucc] using htk k.castSucc
    · let t' : Fin (m + 2) → X := Fin.snoc x c
      have htc : t' ∈ graphSubset f ∧
          ∀ k : Fin (m + 1), t' (i.castSucc.succAbove k) = yc k := by
        refine ⟨by simp [t', hx], fun k ↦ ?_⟩
        by_cases hk : k = Fin.last m
        · subst hk; simp [t', yc, Fin.succAbove_ne_last_last hne]
        · let k' := k.castPred hk
          have hk' : k = k'.castSucc := (Fin.castSucc_castPred k hk).symm
          rw [hk', Fin.castSucc_succAbove_castSucc]; simp [t', yc, hxk k']
      simpa [t'] using congrArg (· ∘ Fin.castSucc) (huniq t' htc)

/-- A binary operation `f : (Fin 2 → X) → X` is a Latin map iff `(a, b) ↦ f ![a, b]` is a
Latin square (`IsLatinSquare`). -/
theorem isLatinMap_finTwo_iff_isLatinSquare {X : Type v} (f : (Fin 2 → X) → X) :
    IsLatinMap f ↔ IsLatinSquare (fun a b ↦ f ![a, b]) := by
  rw [isLatinMap_fin_iff, isLatinSquare_iff]
  simp only [Function.bijective_iff_existsUnique]
  have h0 (a b : X) : (0 : Fin 2).insertNth a ![b] = ![a, b] := by ext i; fin_cases i <;> rfl
  have h1 (a b : X) : (1 : Fin 2).insertNth b ![a] = ![a, b] := by ext i; fin_cases i <;> rfl
  constructor
  · intro hf
    exact ⟨fun a c ↦ by simpa [h1] using hf 1 ![a] c, fun b c ↦ by simpa [h0] using hf 0 ![b] c⟩
  · rintro ⟨hrow, hcol⟩ s y c
    have hy : y = ![y 0] := by ext i; fin_cases i; rfl
    rw [hy]; fin_cases s
    · simpa [h0] using hcol (y 0) c
    · simpa [h1] using hrow (y 0) c

/-- For `0 < d`, `IsLatinMap f` is equivalent to `LatinSquare.IsLatinHypercube f`. -/
theorem isLatinMap_fin_iff_latinSquare_isLatinHypercube {X : Type v} {d : ℕ} (hd : 0 < d)
    (f : (Fin d → X) → X) : IsLatinMap f ↔ LatinSquare.IsLatinHypercube f := by
  classical
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [isLatinMap_iff, LatinSquare.isLatinHypercube_iff_existsUnique]
  constructor
  · rintro ⟨_, hf⟩ k x z
    let y : {i : Fin d // i ≠ k} → X := fun ⟨i, _⟩ ↦ x i
    have heq : ∀ a : X, Function.update x k a = fun i ↦ if h : i = k then a else y ⟨i, h⟩ := by
      intro a
      funext i
      by_cases hi : i = k <;> simp [hi, y]
    simpa [heq] using hf k y z
  · intro hf
    refine ⟨hne, fun s y c ↦ ?_⟩
    let x : Fin d → X := fun i ↦ if h : i = s then c else y ⟨i, h⟩
    have heq : ∀ a : X, (fun i ↦ if h : i = s then a else y ⟨i, h⟩) = Function.update x s a := by
      intro a
      funext i
      by_cases hi : i = s <;> simp [hi, x]
    simpa [heq] using hf s x c

/-- The set of `I`-ary Latin maps inside `(Operad.typeEnd X).Op I`. -/
def latinMapSet (X : Type v) (I : Type) [Finite I] :
    Set ((Operad.typeEnd X).Op I) :=
  {f | IsLatinMap f}

/-- Definitional unfolding of `latinMapSet`. -/
lemma latinMapSet_def (X : Type v) (I : Type) [Finite I] :
    latinMapSet X I = {f | IsLatinMap f} := by rfl

/-- Membership characterization for `latinMapSet X I`. -/
@[simp, grind =]
lemma mem_latinMapSet_iff (X : Type v) {I : Type} [Finite I]
    (f : (Operad.typeEnd X).Op I) :
    f ∈ latinMapSet X I ↔ IsLatinMap (f : (I → X) → X) := by rfl

/-- Every `d`-dimensional Latin hypercube subset `L : Set (Fin (d + 1) → X)` is the graph subset
of a unique Latin map `f : (Fin d → X) → X`. -/
theorem existsUnique_isLatinMap_graphSubset_eq {X : Type v} {d : ℕ}
    {L : Set (Fin (d + 1) → X)} (hL : IsLatinHypercubeSubset L) :
    ∃! f : (Fin d → X) → X, IsLatinMap f ∧ graphSubset f = L := by
  classical
  let x_y (y : Fin d → X) : Fin (d + 1) → X := Classical.choose (hL.2 (Fin.last d) y).exists
  have hx_y_spec (y : Fin d → X) :
      x_y y ∈ L ∧ ∀ k : Fin d, x_y y ((Fin.last d).succAbove k) = y k :=
    Classical.choose_spec (hL.2 (Fin.last d) y).exists
  let f : (Fin d → X) → X := fun y ↦ x_y y (Fin.last d)
  have hsnoc_eq (y : Fin d → X) : x_y y = Fin.snoc y (f y) := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [f]
    | cast k =>
      rw [Fin.snoc_castSucc, ← (hx_y_spec y).2 k, Fin.succAbove_last_apply]
  have hsnoc_mem (y : Fin d → X) : Fin.snoc y (f y) ∈ L := by
    rw [← hsnoc_eq y]; exact (hx_y_spec y).1
  have hgraph : graphSubset f = L := by
    ext t
    rw [mem_graphSubset_iff]
    constructor
    · intro ht
      have hts : t = Fin.snoc (t ∘ Fin.castSucc) (f (t ∘ Fin.castSucc)) := by
        rw [ht]; exact (Fin.snoc_init_self t).symm
      rw [hts]; exact hsnoc_mem _
    · intro ht
      have heq : t = x_y (t ∘ Fin.castSucc) :=
        (hL.2 (Fin.last d) (t ∘ Fin.castSucc)).unique
          ⟨ht, fun k ↦ by rw [Fin.succAbove_last_apply]; rfl⟩ (hx_y_spec _)
      exact (congrFun heq (Fin.last d)).symm
  have hf : IsLatinMap f :=
    (isLatinMap_iff_isLatinHypercubeSubset_graphSubset hL.1 f).mpr (by rwa [hgraph])
  refine ⟨f, ⟨hf, hgraph⟩, fun g ⟨_, hg⟩ ↦ funext fun y ↦ ?_⟩
  have hmem : Fin.snoc y (g y) ∈ L := by
    rw [← hg, mem_graphSubset_iff, Fin.snoc_last]
    congr 1; funext k; simp
  rw [← hgraph, mem_graphSubset_iff, Fin.snoc_last] at hmem
  have hinit : Fin.snoc y (g y) ∘ Fin.castSucc = y := funext fun k ↦ by simp
  rw [hinit] at hmem
  exact hmem.symm

/-- Every `d`-dimensional Latin hypercube `lam : A ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X` in `Type v` is
isomorphic to the graph subset `subsetHypercubeHom (graphSubset f.1)` of a unique element
`f : latinMapSet X (Fin d)`. -/
theorem existsUnique_latinMapSet_iso_of_isLatinHypercube {X A : Type v} {d : ℕ}
    {lam : A ⟶ ∏ᶜ fun _ : Fin (d + 1) ↦ X} (hlam : IsLatinHypercube lam) :
    ∃! f : latinMapSet X (Fin d),
      AreIsomorphicHypercubes lam (subsetHypercubeHom (graphSubset f.1)) := by
  obtain ⟨L, ⟨hL, hiso⟩, hLuniq⟩ := existsUnique_subset_iso_of_isLatinHypercube hlam
  obtain ⟨f, ⟨hf, hgraph⟩, hfuniq⟩ := existsUnique_isLatinMap_graphSubset_eq hL
  refine ⟨⟨f, hf⟩, ?_, fun ⟨g, hg⟩ hiso' ↦ Subtype.ext ?_⟩
  · dsimp only
    rwa [hgraph]
  · let g' : (Fin d → X) → X := g
    have hgsub : IsLatinHypercubeSubset (graphSubset g') :=
      (isLatinMap_iff_isLatinHypercubeSubset_graphSubset hlam.pos g').mp hg
    have hLg : graphSubset g' = L := hLuniq (graphSubset g') ⟨hgsub, hiso'⟩
    exact hfuniq g' ⟨hg, hLg⟩

end LatinMaps

/-! ### Suboperad of Latin maps and `d = 1` group identification -/

section Suboperad

/-- The unary unit operation `(Operad.typeEnd X).unit` is a Latin map. -/
theorem isLatinMap_typeEnd_unit (X : Type v) : IsLatinMap (Operad.typeEnd X).unit :=
  ⟨⟨PUnit.unit⟩, fun s _ c ↦ ⟨c, by simp [Operad.typeEnd_unit_apply], fun _ ha ↦ by
    simpa [Operad.typeEnd_unit_apply] using ha⟩⟩

/-- Coordinate-free closure of `IsLatinMap` under partial composition in `Operad.typeEnd X`
(`Lemma \ref{Lem-closed}`). -/
theorem IsLatinMap.partialComp {X : Type v} {I J : Type} [Finite I] [Finite J]
    {f : (Operad.typeEnd X).Op I} {g : (Operad.typeEnd X).Op J}
    (hf : IsLatinMap (f : (I → X) → X)) (i₀ : I) (hg : IsLatinMap (g : (J → X) → X)) :
    IsLatinMap ((Operad.typeEnd X).partialComp f i₀ g : _) := by
  classical
  refine ⟨hg.1.map Sum.inr, fun s y c ↦ ?_⟩
  rcases s with ⟨s₀, hs₀⟩ | j₀
  · let z₀ : X := g fun j ↦ y ⟨.inr j, Sum.inr_ne_inl⟩
    let yI : {i : I // i ≠ s₀} → X := fun ⟨i, hi⟩ ↦ if h : i = i₀ then z₀
      else y ⟨.inl ⟨i, h⟩, fun eq ↦ hi (congrArg Subtype.val (Sum.inl.inj eq))⟩
    have hcomp : ∀ a : X, ((Operad.typeEnd X).partialComp f i₀ g (fun k ↦
        @dite X (k = .inl ⟨s₀, hs₀⟩) (Classical.propDecidable _)
          (fun _ ↦ a) (fun hk ↦ y ⟨k, hk⟩)) = c) ↔
        ((f fun i ↦ @dite X (i = s₀) (Classical.propDecidable _)
          (fun _ ↦ a) (fun h ↦ yI ⟨i, h⟩)) = c) := fun a ↦ by
      rw [Operad.typeEnd_partialComp_apply]
      have harg : (fun i ↦ if h : i = i₀ then g ((fun k ↦
          @dite X (k = .inl ⟨s₀, hs₀⟩) (Classical.propDecidable _)
            (fun _ ↦ a) (fun hk ↦ y ⟨k, hk⟩)) ∘ Sum.inr)
          else @dite X ((.inl ⟨i, h⟩ : Operad.GraftIndex I i₀ J) = .inl ⟨s₀, hs₀⟩)
            (Classical.propDecidable _) (fun _ ↦ a) (fun hk ↦ y ⟨.inl ⟨i, h⟩, hk⟩)) =
          fun i ↦ @dite X (i = s₀) (Classical.propDecidable _)
            (fun _ ↦ a) (fun h ↦ yI ⟨i, h⟩) := by
        funext i
        by_cases hi₀ : i = i₀
        · subst hi₀; simp only [↓reduceDIte, hs₀.symm, yI]; congr 1; funext j; simp
        · by_cases his : i = s₀
          · subst his; simp [hi₀]
          · simp [hi₀, his, yI]
      rw [harg]
    exact (existsUnique_congr hcomp).mpr (hf.2 s₀ yI c)
  · let yI : {i : I // i ≠ i₀} → X := fun ⟨i, hi⟩ ↦ y ⟨.inl ⟨i, hi⟩, Sum.inl_ne_inr⟩
    let yJ : {j : J // j ≠ j₀} → X := fun ⟨j, hj⟩ ↦ y ⟨.inr j, fun eq ↦ hj (Sum.inr.inj eq)⟩
    have hcomp : ∀ a : X, ((Operad.typeEnd X).partialComp f i₀ g (fun k ↦
        @dite X (k = .inr j₀) (Classical.propDecidable _)
          (fun _ ↦ a) (fun hk ↦ y ⟨k, hk⟩)) = c) ↔
        ((f fun i ↦ @dite X (i = i₀) (Classical.propDecidable _) (fun _ ↦ g fun j ↦
          @dite X (j = j₀) (Classical.propDecidable _) (fun _ ↦ a) (fun hj ↦ yJ ⟨j, hj⟩))
          (fun h ↦ yI ⟨i, h⟩)) = c) := fun a ↦ by
      rw [Operad.typeEnd_partialComp_apply]
      have harg : (fun i ↦ if h : i = i₀ then g ((fun k ↦
          @dite X (k = .inr j₀) (Classical.propDecidable _)
            (fun _ ↦ a) (fun hk ↦ y ⟨k, hk⟩)) ∘ Sum.inr)
          else @dite X ((.inl ⟨i, h⟩ : Operad.GraftIndex I i₀ J) = .inr j₀)
            (Classical.propDecidable _) (fun _ ↦ a) (fun hk ↦ y ⟨.inl ⟨i, h⟩, hk⟩)) =
          fun i ↦ @dite X (i = i₀) (Classical.propDecidable _) (fun _ ↦ g fun j ↦
            @dite X (j = j₀) (Classical.propDecidable _) (fun _ ↦ a) (fun hj ↦ yJ ⟨j, hj⟩))
            (fun h ↦ yI ⟨i, h⟩) := by
        funext i
        by_cases hi₀ : i = i₀
        · simp only [hi₀, ↓reduceDIte]; congr 1; funext j
          by_cases hj : j = j₀ <;> simp [hj, yJ]
        · simp [hi₀, yI]
      rw [harg]
    obtain ⟨z, hz, hzuniq⟩ := hf.2 i₀ yI c
    obtain ⟨a, ha, hauniq⟩ := hg.2 j₀ yJ z
    refine (existsUnique_congr hcomp).mpr ⟨a, ?_, fun a' ha' ↦ hauniq a' (hzuniq _ ha')⟩
    have hz' : g (fun j ↦ @dite X (j = j₀) (Classical.propDecidable _)
        (fun _ ↦ a) (fun hj ↦ yJ ⟨j, hj⟩)) = z := ha
    simpa [hz'] using hz

/-- Canonical bijection identifying `Fin (d + e - 1)` with `Operad.GraftIndex (Fin d) i (Fin e)`
by inserting `Fin e` at position `i : Fin d`. -/
@[expose] def finGraftIndexEquiv (d e : ℕ) (i : Fin d) :
    Fin (d + e - 1) ≃ Operad.GraftIndex (Fin d) i (Fin e) where
  toFun k :=
    if hlt : k.1 < i.1 then .inl ⟨⟨k.1, by have := i.isLt; omega⟩, Fin.ne_of_lt hlt⟩
    else if hmid : k.1 < i.1 + e then .inr ⟨k.1 - i.1, by omega⟩
    else .inl ⟨⟨k.1 + 1 - e, by have := i.isLt; omega⟩,
      Fin.ne_of_gt (show i < ⟨k.1 + 1 - e, by have := i.isLt; omega⟩ by simp [Fin.lt_def]; omega)⟩
  invFun
    | .inl ⟨j, hj⟩ =>
      if hji : j < i then ⟨j.1, by have := i.isLt; have := j.isLt; have : j.1 < i.1 := hji; omega⟩
      else ⟨j.1 + e - 1, by
        have hij : i.1 < j.1 := (Fin.lt_or_lt_of_ne hj).resolve_left hji
        have := j.isLt; omega⟩
    | .inr m => ⟨i.1 + m.1, by have := i.isLt; have := m.isLt; omega⟩
  left_inv k := by
    dsimp only
    by_cases hlt : k.1 < i.1
    · have hj : (⟨k.1, by have := i.isLt; omega⟩ : Fin d) < i := hlt
      simp [hlt, hj]
    · by_cases hmid : k.1 < i.1 + e
      · simp only [hlt, ↓reduceDIte, hmid]; ext; dsimp only; omega
      · have hge : ¬ (⟨k.1 + 1 - e, by have := i.isLt; omega⟩ : Fin d) < i := by
          simp [Fin.lt_def]; omega
        simp only [hlt, ↓reduceDIte, hmid, hge, ↓reduceDIte]; ext; dsimp only; omega
  right_inv x := by
    rcases x with ⟨j, hj⟩ | m
    · dsimp only
      by_cases hji : j < i
      · have hlt : j.1 < i.1 := hji; simp [hji, hlt]
      · have hij : i.1 < j.1 := (Fin.lt_or_lt_of_ne hj).resolve_left hji
        have hlt : ¬ j.1 + e - 1 < i.1 := by omega
        have hmid : ¬ j.1 + e - 1 < i.1 + e := by omega
        simp only [hji, ↓reduceDIte, hlt, hmid]; congr 1; apply Subtype.ext; ext; dsimp only; omega
    · dsimp only
      have hlt : ¬ i.1 + m.1 < i.1 := by omega
      have hmid : i.1 + m.1 < i.1 + e := by have := m.isLt; omega
      simp only [hlt, ↓reduceDIte, hmid]; congr 1; ext; dsimp only; omega

/-- Evaluation of `(finGraftIndexEquiv d e i).symm` on an outer slot `j < i`. -/
@[simp, grind =]
lemma finGraftIndexEquiv_symm_inl_of_lt {d e : ℕ} {i j : Fin d} (hj : j < i) :
    (finGraftIndexEquiv d e i).symm (.inl ⟨j, Fin.ne_of_lt hj⟩) =
      ⟨j.1, by have := i.isLt; have : j.1 < i.1 := hj; omega⟩ := by
  simp [finGraftIndexEquiv, hj]

/-- Evaluation of `(finGraftIndexEquiv d e i).symm` on an outer slot `i < j`. -/
@[simp, grind =]
lemma finGraftIndexEquiv_symm_inl_of_gt {d e : ℕ} {i j : Fin d} (hj : i < j) :
    (finGraftIndexEquiv d e i).symm (.inl ⟨j, Fin.ne_of_gt hj⟩) =
      ⟨j.1 + e - 1, by have := i.isLt; have := j.isLt; omega⟩ := by
  have hnot : ¬ j < i := Fin.not_lt.mpr hj.le
  simp [finGraftIndexEquiv, hnot]

/-- Evaluation of `(finGraftIndexEquiv d e i).symm` on a grafted inner slot `m : Fin e`. -/
@[simp, grind =]
lemma finGraftIndexEquiv_symm_inr {d e : ℕ} (i : Fin d) (m : Fin e) :
    (finGraftIndexEquiv d e i).symm (.inr m) =
      ⟨i.1 + m.1, by have := i.isLt; have := m.isLt; omega⟩ := by rfl

/-- Standard finite-arity partial composition `f ∘_i g : (Fin (d + e - 1) → X) → X`. -/
noncomputable def partialCompFin {X : Type v} {d e : ℕ} (f : (Fin d → X) → X) (i : Fin d)
    (g : (Fin e → X) → X) : (Fin (d + e - 1) → X) → X :=
  (Operad.typeEnd X).reindex (finGraftIndexEquiv d e i) ((Operad.typeEnd X).partialComp f i g)

/-- Definitional unfolding of `partialCompFin`. -/
lemma partialCompFin_def {X : Type v} {d e : ℕ} (f : (Fin d → X) → X) (i : Fin d)
    (g : (Fin e → X) → X) :
    partialCompFin f i g =
      (Operad.typeEnd X).reindex (finGraftIndexEquiv d e i)
        ((Operad.typeEnd X).partialComp f i g) := by rfl

/-- Pointwise evaluation of `partialCompFin f i g` (`main.tex`, lines 280–284). -/
@[simp, grind =]
theorem partialCompFin_apply {X : Type v} {d e : ℕ} (f : (Fin d → X) → X) (i : Fin d)
    (g : (Fin e → X) → X) (x : Fin (d + e - 1) → X) :
    partialCompFin f i g x =
      f fun j : Fin d ↦
        if hj : j = i then g fun m : Fin e ↦ x ⟨i.1 + m.1, by have := i.isLt; have := m.isLt; omega⟩
        else if hlt : j < i then x ⟨j.1, by have := i.isLt; omega⟩
        else x ⟨j.1 + e - 1, by
          have hij : i.1 < j.1 := Fin.lt_def.mp ((Fin.lt_or_lt_of_ne hj).resolve_left hlt)
          have := j.isLt; omega⟩ := by
  let f' : (Operad.typeEnd X).Op (Fin d) := f
  let g' : (Operad.typeEnd X).Op (Fin e) := g
  change (Operad.typeEnd X).reindex (finGraftIndexEquiv d e i)
      ((Operad.typeEnd X).partialComp f' i g') x = _
  rw [Operad.typeEnd_reindex_apply, Operad.typeEnd_partialComp_apply]
  congr 1; funext j
  by_cases hj : j = i
  · subst hj; simp only [↓reduceDIte]; rfl
  · simp only [hj, ↓reduceDIte]
    by_cases hlt : j < i
    · have heq : (.inl ⟨j, hj⟩ : Operad.GraftIndex (Fin d) i (Fin e)) =
          .inl ⟨j, Fin.ne_of_lt hlt⟩ := rfl
      rw [Function.comp_apply, heq, finGraftIndexEquiv_symm_inl_of_lt hlt]; simp [hlt]
    · have hgt : i < j := (Fin.lt_or_lt_of_ne hj).resolve_left hlt
      have heq : (.inl ⟨j, hj⟩ : Operad.GraftIndex (Fin d) i (Fin e)) =
          .inl ⟨j, Fin.ne_of_gt hgt⟩ := rfl
      rw [Function.comp_apply, heq, finGraftIndexEquiv_symm_inl_of_gt hgt]; simp [hlt]

/-- Standard finite-arity closure of `IsLatinMap` under `partialCompFin`
(`Lemma \ref{Lem-closed}`). -/
theorem IsLatinMap.partialCompFin {X : Type v} {d e : ℕ} (i : Fin d)
    {f : (Fin d → X) → X} {g : (Fin e → X) → X} (hf : IsLatinMap f) (hg : IsLatinMap g) :
    IsLatinMap (partialCompFin f i g) := by
  let f' : (Operad.typeEnd X).Op (Fin d) := f
  let g' : (Operad.typeEnd X).Op (Fin e) := g
  change IsLatinMap ((Operad.typeEnd X).reindex (finGraftIndexEquiv d e i)
    ((Operad.typeEnd X).partialComp f' i g'))
  rw [isLatinMap_reindex_iff]
  exact IsLatinMap.partialComp hf i hg

/-- The positive-arity suboperad `setLatinSuboperad X` of `Operad.typeEnd X` formed by all Latin
maps (`Theorem \ref{thm1}`). -/
def setLatinSuboperad (X : Type v) : Operad.Suboperad (Operad.typeEnd X) :=
  Operad.Suboperad.ofPosPartialComp (fun I _ _ ↦ latinMapSet X I)
    ((mem_latinMapSet_iff X _).mpr (isLatinMap_typeEnd_unit X))
    (fun {_ _} _ _ _ _ e {_} hf ↦
      (mem_latinMapSet_iff X _).mpr (IsLatinMap.reindex e ((mem_latinMapSet_iff X _).mp hf)))
    (fun {_ _} _ _ _ _ {_ _} hf hg i₀ ↦
      (mem_latinMapSet_iff X _).mpr
        (IsLatinMap.partialComp ((mem_latinMapSet_iff X _).mp hf) i₀
          ((mem_latinMapSet_iff X _).mp hg)))

/-- Definitional unfolding of `setLatinSuboperad`. -/
lemma setLatinSuboperad_def (X : Type v) :
    setLatinSuboperad X = Operad.Suboperad.ofPosPartialComp (fun I _ _ ↦ latinMapSet X I)
      ((mem_latinMapSet_iff X _).mpr (isLatinMap_typeEnd_unit X))
      (fun {_ _} _ _ _ _ e {_} hf ↦
        (mem_latinMapSet_iff X _).mpr (IsLatinMap.reindex e ((mem_latinMapSet_iff X _).mp hf)))
      (fun {_ _} _ _ _ _ {_ _} hf hg i₀ ↦
        (mem_latinMapSet_iff X _).mpr
          (IsLatinMap.partialComp ((mem_latinMapSet_iff X _).mp hf) i₀
            ((mem_latinMapSet_iff X _).mp hg))) := by rfl

/-- On nonempty finite `I`, `(setLatinSuboperad X).carrier I` equals `latinMapSet X I`. -/
@[simp, grind =]
theorem setLatinSuboperad_carrier_of_nonempty (X : Type v) (I : Type) [Finite I] [Nonempty I] :
    (setLatinSuboperad X).carrier I = latinMapSet X I := by
  rw [setLatinSuboperad_def]
  exact Operad.Suboperad.ofPosPartialComp_carrier_of_nonempty _ _ _ _ I

/-- On empty `I`, `(setLatinSuboperad X).carrier I` is empty. -/
@[simp, grind =]
theorem setLatinSuboperad_carrier_empty (X : Type v) (I : Type) [Finite I] [IsEmpty I] :
    (setLatinSuboperad X).carrier I = ∅ := by
  rw [setLatinSuboperad_def]
  exact Operad.Suboperad.ofPosPartialComp_carrier_empty _ _ _ _ I

/-- Membership characterization for `(setLatinSuboperad X).carrier I` on nonempty finite `I`. -/
theorem mem_setLatinSuboperad_carrier_of_nonempty (X : Type v) {I : Type} [Finite I] [Nonempty I]
    (θ : (Operad.typeEnd X).Op I) :
    θ ∈ (setLatinSuboperad X).carrier I ↔ IsLatinMap (θ : (I → X) → X) := by
  rw [setLatinSuboperad_carrier_of_nonempty, mem_latinMapSet_iff]

/-- In arity `0`, `(setLatinSuboperad X).arity 0` is empty. -/
theorem setLatinSuboperad_arity_zero (X : Type v) :
    (setLatinSuboperad X).arity 0 = ∅ := by
  rw [Operad.Suboperad.arity_def, setLatinSuboperad_carrier_empty]

/-- For `0 < d`, `(setLatinSuboperad X).arity d` equals `latinMapSet X (Fin d)`
(`Theorem \ref{thm1}`). -/
theorem setLatinSuboperad_arity_pos (X : Type v) {d : ℕ} (hd : 0 < d) :
    (setLatinSuboperad X).arity d = latinMapSet X (Fin d) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Operad.Suboperad.arity_def, setLatinSuboperad_carrier_of_nonempty]

/-- Canonical bijection `latinMapSet X (Fin 1) ≃ Equiv.Perm X` identifying unary Latin maps with
permutations of `X`. -/
noncomputable def latinMapFinOneEquivPerm (X : Type v) :
    latinMapSet X (Fin 1) ≃ Equiv.Perm X where
  toFun f :=
    Equiv.ofBijective (fun x ↦ f.1 (fun _ ↦ x)) <| by
      rw [Function.bijective_iff_existsUnique]
      intro c
      have hf : IsLatinMap (f.1 : (Fin 1 → X) → X) := f.2
      have h := (isLatinMap_fin_iff f.1).mp hf 0 Fin.elim0 c
      have hcons : ∀ a : X, Fin.cons a (Fin.elim0 : Fin 0 → X) = fun _ ↦ a := fun a ↦
        funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl
      simpa [Fin.insertNth, hcons] using h
  invFun σ :=
    ⟨fun x ↦ σ (x 0), by
      change IsLatinMap (fun x : Fin 1 → X ↦ σ (x 0))
      rw [isLatinMap_fin_iff]
      intro s _ c
      fin_cases s
      exact ⟨σ.symm c, by simp, fun a ha ↦ σ.eq_symm_apply.mpr (by simpa using ha)⟩⟩
  left_inv f := by
    apply Subtype.ext; funext x
    have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]
    dsimp only; rw [Equiv.ofBijective_apply, hx]
  right_inv σ := Equiv.ext fun _ ↦ rfl

/-- Evaluation of `latinMapFinOneEquivPerm X f` at `x : X`. -/
@[simp, grind =]
lemma latinMapFinOneEquivPerm_apply (X : Type v) (f : latinMapSet X (Fin 1)) (x : X) :
    latinMapFinOneEquivPerm X f x = f.1 (fun _ ↦ x) := by rfl

/-- Evaluation of `(latinMapFinOneEquivPerm X).symm σ` on `x : Fin 1 → X`. -/
@[simp, grind =]
lemma latinMapFinOneEquivPerm_symm_apply (X : Type v) (σ : Equiv.Perm X) (x : Fin 1 → X) :
    ((latinMapFinOneEquivPerm X).symm σ).1 x = σ (x 0) := by rfl

/-- Partial composition at `0` on `Fin 1` corresponds to group multiplication in `Equiv.Perm X`. -/
theorem latinMapFinOneEquivPerm_partialCompFin (X : Type v) (f₁ f₂ : latinMapSet X (Fin 1)) :
    latinMapFinOneEquivPerm X
        ⟨partialCompFin f₁.1 0 f₂.1,
          (mem_latinMapSet_iff X (I := Fin 1) (partialCompFin f₁.1 0 f₂.1)).mpr
            (IsLatinMap.partialCompFin 0 ((mem_latinMapSet_iff X f₁.1).mp f₁.2)
              ((mem_latinMapSet_iff X f₂.1).mp f₂.2))⟩ =
      latinMapFinOneEquivPerm X f₁ * latinMapFinOneEquivPerm X f₂ := by
  ext x
  rw [latinMapFinOneEquivPerm_apply, Equiv.Perm.mul_apply, latinMapFinOneEquivPerm_apply,
    latinMapFinOneEquivPerm_apply]
  let g₁ : (Fin 1 → X) → X := f₁.1
  let g₂ : (Fin 1 → X) → X := f₂.1
  change partialCompFin g₁ 0 g₂ (fun _ ↦ x) = _
  rw [partialCompFin_apply]
  exact congrArg g₁ (funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; simp; rfl)

/-- Inverse form: `partialCompFin` of unary Latin maps induced by `σ₁, σ₂` agrees with `σ₁ * σ₂`. -/
theorem partialCompFin_latinMapFinOneEquivPerm_symm (X : Type v) (σ₁ σ₂ : Equiv.Perm X) :
    partialCompFin ((latinMapFinOneEquivPerm X).symm σ₁).1 0
        ((latinMapFinOneEquivPerm X).symm σ₂).1 =
      ((latinMapFinOneEquivPerm X).symm (σ₁ * σ₂)).1 := by
  ext x
  change partialCompFin (fun t : Fin 1 → X ↦ σ₁ (t 0)) 0 (fun t : Fin 1 → X ↦ σ₂ (t 0)) x =
    σ₁ (σ₂ (x 0))
  rw [partialCompFin_apply]; rfl

/-- Membership in the graph subset of `(latinMapFinOneEquivPerm X).symm σ` characterizes pairs
`(x, σ x)`. -/
theorem mem_graphSubset_latinMapFinOneEquivPerm_symm (X : Type v) (σ : Equiv.Perm X)
    (t : Fin 2 → X) :
    t ∈ graphSubset ((latinMapFinOneEquivPerm X).symm σ).1 ↔ t 1 = σ (t 0) := by
  let f : (Fin 1 → X) → X := ((latinMapFinOneEquivPerm X).symm σ).1
  change t ∈ graphSubset f ↔ t 1 = σ (t 0)
  rw [mem_graphSubset_iff]
  change σ (t ((0 : Fin 1).castSucc)) = t (Fin.last 1) ↔ t 1 = σ (t 0)
  exact eq_comm

end Suboperad

/-! ### Pullback characterization of partial composition (`Proposition \ref{iProp}`) -/

section Pullback

/-- Insert `z` at slot `i : Fin d` of `x : Fin (d + e - 1 + 1) → X`, discarding `x_{i..i+e-1}`
and keeping `x (Fin.last (d + e - 1))`. -/
def graftOuterVec {X : Type v} {d e : ℕ} (i : Fin d) (z : X)
    (x : Fin (d + e - 1 + 1) → X) : Fin (d + 1) → X :=
  Fin.snoc
    (fun j : Fin d ↦
      if hj : j = i then z
      else if hlt : j < i then x ⟨j.1, by have := i.isLt; omega⟩
      else x ⟨j.1 + e - 1, by
        have hij : i.1 < j.1 := Fin.lt_def.mp ((Fin.lt_or_lt_of_ne hj).resolve_left hlt)
        have := j.isLt; omega⟩)
    (x (Fin.last (d + e - 1)))

/-- Extract the contiguous `e`-slice `x_{i..i+e-1}` together with a terminal value `z : X`. -/
def graftInnerVec {X : Type v} {d e : ℕ} (i : Fin d) (z : X)
    (x : Fin (d + e - 1 + 1) → X) : Fin (e + 1) → X :=
  Fin.snoc (fun m : Fin e ↦ x ⟨i.1 + m.1, by have := i.isLt; omega⟩) z

/-- Coordinate evaluation of `graftOuterVec i z x` at `i.castSucc`. -/
@[simp, grind =]
lemma graftOuterVec_castSucc_self {X : Type v} {d e : ℕ} (i : Fin d) (z : X)
    (x : Fin (d + e - 1 + 1) → X) : graftOuterVec i z x i.castSucc = z := by
  simp [graftOuterVec]

/-- Coordinate evaluation of `graftOuterVec i z x` at `j.castSucc` for `j < i`. -/
@[simp, grind =]
lemma graftOuterVec_castSucc_of_lt {X : Type v} {d e : ℕ} {i j : Fin d} (hlt : j < i)
    (z : X) (x : Fin (d + e - 1 + 1) → X) :
    graftOuterVec i z x j.castSucc = x ⟨j.1, by have := i.isLt; omega⟩ := by
  simp [graftOuterVec, Fin.ne_of_lt hlt, hlt]

/-- Coordinate evaluation of `graftOuterVec i z x` at `j.castSucc` for `i < j`. -/
@[simp, grind =]
lemma graftOuterVec_castSucc_of_gt {X : Type v} {d e : ℕ} {i j : Fin d} (hgt : i < j)
    (z : X) (x : Fin (d + e - 1 + 1) → X) :
    graftOuterVec i z x j.castSucc =
      x ⟨j.1 + e - 1, by have := i.isLt; have := j.isLt; omega⟩ := by
  simp [graftOuterVec, Fin.ne_of_gt hgt, Fin.not_lt.mpr hgt.le]

/-- Coordinate evaluation of `graftOuterVec i z x` at `Fin.last d`. -/
@[simp, grind =]
lemma graftOuterVec_last {X : Type v} {d e : ℕ} (i : Fin d) (z : X)
    (x : Fin (d + e - 1 + 1) → X) :
    graftOuterVec i z x (Fin.last d) = x (Fin.last (d + e - 1)) := by
  simp [graftOuterVec]

/-- Coordinate evaluation of `graftInnerVec i z x` at `m.castSucc`. -/
@[simp, grind =]
lemma graftInnerVec_castSucc {X : Type v} {d e : ℕ} (i : Fin d) (z : X)
    (x : Fin (d + e - 1 + 1) → X) (m : Fin e) :
    graftInnerVec i z x m.castSucc = x ⟨i.1 + m.1, by have := i.isLt; omega⟩ := by
  simp [graftInnerVec]

/-- Coordinate evaluation of `graftInnerVec i z x` at `Fin.last e`. -/
@[simp, grind =]
lemma graftInnerVec_last {X : Type v} {d e : ℕ} (i : Fin d) (z : X)
    (x : Fin (d + e - 1 + 1) → X) : graftInnerVec i z x (Fin.last e) = z := by
  simp [graftInnerVec]

/-- Equivalence between membership of `graftOuterVec` at the inner evaluation and `graphSubset`
of `partialCompFin`. -/
lemma mem_graphSubset_graftOuterVec_self {X : Type v} {d e : ℕ} (i : Fin d)
    (f : (Fin d → X) → X) (g : (Fin e → X) → X) (x : Fin (d + e - 1 + 1) → X) :
    graftOuterVec i (g fun m : Fin e ↦ x ⟨i.1 + m.1, by have := i.isLt; omega⟩) x ∈
        graphSubset f ↔ x ∈ graphSubset (partialCompFin f i g) := by
  rw [mem_graphSubset_iff, mem_graphSubset_iff, partialCompFin_apply, graftOuterVec_last]
  have harg : (graftOuterVec i
        (g fun m : Fin e ↦ x ⟨i.1 + m.1, by have := i.isLt; omega⟩) x ∘ Fin.castSucc) =
      fun j : Fin d ↦
        if hj : j = i then
          g fun m : Fin e ↦ (x ∘ Fin.castSucc)
            ⟨i.1 + m.1, by have := i.isLt; have := m.isLt; omega⟩
        else if hlt : j < i then (x ∘ Fin.castSucc) ⟨j.1, by have := i.isLt; omega⟩
        else (x ∘ Fin.castSucc) ⟨j.1 + e - 1, by
          have hij : i.1 < j.1 := Fin.lt_def.mp ((Fin.lt_or_lt_of_ne hj).resolve_left hlt)
          have := j.isLt; omega⟩ := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · by_cases hlt : j < i
      · simp [hj, hlt]
      · simp [hj, hlt, graftOuterVec_castSucc_of_gt ((Fin.lt_or_lt_of_ne hj).resolve_left hlt)]
  rw [harg]

/-- Membership of `x` in `graphSubset (partialCompFin f i g)` holds if and only if there exists
`z : X` inserting into slot `i` of `graphSubset f` and completing the slice in `graphSubset g`
(`Proposition \ref{iProp}`). -/
theorem mem_graphSubset_partialCompFin_iff {X : Type v} {d e : ℕ}
    {i : Fin d} {f : (Fin d → X) → X} {g : (Fin e → X) → X} {x : Fin (d + e - 1 + 1) → X} :
    x ∈ graphSubset (partialCompFin f i g) ↔
      ∃ z : X, graftOuterVec i z x ∈ graphSubset f ∧ graftInnerVec i z x ∈ graphSubset g := by
  constructor
  · intro hx
    exact ⟨_, (mem_graphSubset_graftOuterVec_self i f g x).mpr hx,
      by simp [mem_graphSubset_iff, graftInnerVec]⟩
  · rintro ⟨z, hfmem, hgmem⟩
    have hz : (g fun m : Fin e ↦ x ⟨i.1 + m.1, by have := i.isLt; omega⟩) = z := by
      simpa [mem_graphSubset_iff, graftInnerVec] using hgmem
    rw [← hz] at hfmem
    exact (mem_graphSubset_graftOuterVec_self i f g x).mp hfmem

/-- Unique-witness refinement of `mem_graphSubset_partialCompFin_iff`
(`Proposition \ref{iProp}`). -/
theorem mem_graphSubset_partialCompFin_iff_existsUnique {X : Type v} {d e : ℕ}
    {i : Fin d} {f : (Fin d → X) → X} {g : (Fin e → X) → X} {x : Fin (d + e - 1 + 1) → X} :
    x ∈ graphSubset (partialCompFin f i g) ↔
      ∃! z : X, graftOuterVec i z x ∈ graphSubset f ∧ graftInnerVec i z x ∈ graphSubset g := by
  rw [mem_graphSubset_partialCompFin_iff]
  refine ⟨fun ⟨z, hzf, hzg⟩ ↦ ⟨z, ⟨hzf, hzg⟩, fun z' ⟨_, hz'g⟩ ↦ ?_⟩, fun ⟨z, h, _⟩ ↦ ⟨z, h⟩⟩
  have h1 : (g fun m : Fin e ↦ x ⟨i.1 + m.1, by have := i.isLt; omega⟩) = z := by
    simpa [mem_graphSubset_iff, graftInnerVec] using hzg
  have h2 : (g fun m : Fin e ↦ x ⟨i.1 + m.1, by have := i.isLt; omega⟩) = z' := by
    simpa [mem_graphSubset_iff, graftInnerVec] using hz'g
  exact h2.symm.trans h1

/-- Restriction of the `j`-th coordinate projection to a subset `L : Set (Fin (d + 1) → X)`. -/
def graphProj {X : Type v} {d : ℕ} (L : Set (Fin (d + 1) → X)) (j : Fin (d + 1)) : ↥L ⟶ X :=
  ↾fun x : ↥L ↦ x.1 j

/-- Definitional unfolding of `graphProj`. -/
lemma graphProj_def {X : Type v} {d : ℕ} (L : Set (Fin (d + 1) → X)) (j : Fin (d + 1)) :
    graphProj L j = ↾fun x : ↥L ↦ x.1 j := by rfl

/-- Evaluation of `graphProj L j` on `x : ↥L`. -/
@[simp, grind =]
lemma graphProj_apply {X : Type v} {d : ℕ} (L : Set (Fin (d + 1) → X)) (j : Fin (d + 1))
    (x : ↥L) : graphProj L j x = x.1 j := by rfl

/-- Left pullback projection `↥(graphSubset (partialCompFin f i g)) ⟶ ↥(graphSubset f)`. -/
def pullbackAlpha {X : Type v} {d e : ℕ} {i : Fin d} {f : (Fin d → X) → X}
    {g : (Fin e → X) → X} :
    ↥(graphSubset (partialCompFin f i g)) ⟶ ↥(graphSubset f) :=
  ↾fun x ↦
    ⟨graftOuterVec i (g fun m : Fin e ↦ x.1 ⟨i.1 + m.1, by have := i.isLt; omega⟩) x.1,
      (mem_graphSubset_graftOuterVec_self i f g x.1).mpr x.2⟩

/-- Definitional unfolding of `pullbackAlpha`. -/
lemma pullbackAlpha_def {X : Type v} {d e : ℕ} {i : Fin d} {f : (Fin d → X) → X}
    {g : (Fin e → X) → X} (x : ↥(graphSubset (partialCompFin f i g))) :
    (pullbackAlpha x : Fin (d + 1) → X) =
      graftOuterVec i (g fun m : Fin e ↦ x.1 ⟨i.1 + m.1, by have := i.isLt; omega⟩) x.1 := by
  rfl

/-- Evaluation of the underlying vector of `pullbackAlpha x`. -/
@[grind =]
lemma pullbackAlpha_apply_coe {X : Type v} {d e : ℕ} {i : Fin d} {f : (Fin d → X) → X}
    {g : (Fin e → X) → X} (x : ↥(graphSubset (partialCompFin f i g))) :
    ((pullbackAlpha x : ↥(graphSubset f)) : Fin (d + 1) → X) =
      graftOuterVec i (g fun m : Fin e ↦ x.1 ⟨i.1 + m.1, by have := i.isLt; omega⟩) x.1 := by
  rfl

/-- Right pullback projection `↥(graphSubset (partialCompFin f i g)) ⟶ ↥(graphSubset g)`. -/
def pullbackBeta {X : Type v} {d e : ℕ} {i : Fin d} {f : (Fin d → X) → X}
    {g : (Fin e → X) → X} :
    ↥(graphSubset (partialCompFin f i g)) ⟶ ↥(graphSubset g) :=
  ↾fun x ↦
    ⟨graftInnerVec i (g fun m : Fin e ↦ x.1 ⟨i.1 + m.1, by have := i.isLt; omega⟩) x.1, by
      simp [mem_graphSubset_iff, graftInnerVec]⟩

/-- Definitional unfolding of `pullbackBeta`. -/
lemma pullbackBeta_def {X : Type v} {d e : ℕ} {i : Fin d} {f : (Fin d → X) → X}
    {g : (Fin e → X) → X} (x : ↥(graphSubset (partialCompFin f i g))) :
    (pullbackBeta x : Fin (e + 1) → X) =
      graftInnerVec i (g fun m : Fin e ↦ x.1 ⟨i.1 + m.1, by have := i.isLt; omega⟩) x.1 := by
  rfl

/-- Evaluation of the underlying vector of `pullbackBeta x`. -/
@[grind =]
lemma pullbackBeta_apply_coe {X : Type v} {d e : ℕ} {i : Fin d} {f : (Fin d → X) → X}
    {g : (Fin e → X) → X} (x : ↥(graphSubset (partialCompFin f i g))) :
    ((pullbackBeta x : ↥(graphSubset g)) : Fin (e + 1) → X) =
      graftInnerVec i (g fun m : Fin e ↦ x.1 ⟨i.1 + m.1, by have := i.isLt; omega⟩) x.1 := by
  rfl

/-- Pullback square characterization of partial composition on graph subsets
(`Proposition \ref{iProp}`). -/
theorem isPullback_graphSubset_partialCompFin {X : Type v} {d e : ℕ} (i : Fin d)
    (f : (Fin d → X) → X) (g : (Fin e → X) → X) :
    IsPullback (pullbackAlpha (f := f) (i := i) (g := g)) pullbackBeta
      (graphProj (graphSubset f) i.castSucc) (graphProj (graphSubset g) (Fin.last e)) := by
  rw [Types.isPullback_iff]
  refine ⟨by ext x; simp [pullbackAlpha_apply_coe, pullbackBeta_apply_coe], ?_, ?_⟩
  · rintro x₁ x₂ ⟨hα, hβ⟩
    apply Subtype.ext; funext k
    cases k using Fin.lastCases with
    | last => simpa [pullbackAlpha_apply_coe] using
        congrArg (fun u : ↥(graphSubset f) ↦ u.1 (Fin.last d)) hα
    | cast k =>
      by_cases hlt : k.1 < i.1
      · have hj : (⟨k.1, by have := i.isLt; omega⟩ : Fin d) < i := hlt
        have hlt_eq := congrArg
          (fun u : ↥(graphSubset f) ↦ u.1 (⟨k.1, by have := i.isLt; omega⟩ : Fin d).castSucc) hα
        rw [pullbackAlpha_apply_coe, pullbackAlpha_apply_coe,
          graftOuterVec_castSucc_of_lt hj, graftOuterVec_castSucc_of_lt hj] at hlt_eq
        exact hlt_eq
      · by_cases hmid : k.1 < i.1 + e
        · let m : Fin e := ⟨k.1 - i.1, by omega⟩
          have hk : (⟨i.1 + m.1, by have := i.isLt; omega⟩ : Fin (d + e - 1 + 1)) =
              k.castSucc := by ext; dsimp only [m, Fin.val_castSucc]; omega
          simpa [pullbackBeta_apply_coe, hk] using
            congrArg (fun v : ↥(graphSubset g) ↦ v.1 m.castSucc) hβ
        · let j : Fin d := ⟨k.1 + 1 - e, by have := i.isLt; omega⟩
          have hj : i < j := by simp [Fin.lt_def, j]; omega
          have hgt_eq := congrArg (fun u : ↥(graphSubset f) ↦ u.1 j.castSucc) hα
          have hk : (⟨j.1 + e - 1, by have := i.isLt; have := j.isLt; omega⟩ :
              Fin (d + e - 1 + 1)) = k.castSucc := by
            ext; dsimp only [j, Fin.val_castSucc]; omega
          rw [pullbackAlpha_apply_coe, pullbackAlpha_apply_coe,
            graftOuterVec_castSucc_of_gt hj, graftOuterVec_castSucc_of_gt hj, hk] at hgt_eq
          exact hgt_eq
  · intro u v hmatch
    let x₀ : Fin (d + e - 1 + 1) → X :=
      Fin.lastCases (u.1 (Fin.last d)) fun k ↦
        match finGraftIndexEquiv d e i k with
        | .inl j => u.1 j.1.castSucc
        | .inr m => v.1 m.castSucc
    have hx₀_slice :
        (fun m : Fin e ↦ x₀ ⟨i.1 + m.1, by have := i.isLt; omega⟩) = v.1 ∘ Fin.castSucc := by
      funext m
      let k : Fin (d + e - 1) := ⟨i.1 + m.1, by have := i.isLt; have := m.isLt; omega⟩
      have hfg : finGraftIndexEquiv d e i k = .inr m :=
        (finGraftIndexEquiv d e i).eq_symm_apply.mp (finGraftIndexEquiv_symm_inr i m).symm
      change x₀ k.castSucc = _; simp [x₀, hfg]
    have hg_val :
        (g fun m : Fin e ↦ x₀ ⟨i.1 + m.1, by have := i.isLt; omega⟩) = u.1 i.castSucc := by
      rw [hx₀_slice]; exact ((mem_graphSubset_iff g v.1).mp v.2).trans hmatch.symm
    have houter : graftOuterVec i (u.1 i.castSucc) x₀ = u.1 := by
      funext j
      cases j using Fin.lastCases with
      | last => simp [x₀]
      | cast j =>
        by_cases hj : j = i
        · subst hj; simp
        · by_cases hlt : j < i
          · let k : Fin (d + e - 1) := ⟨j.1, by have := i.isLt; omega⟩
            have hfg : finGraftIndexEquiv d e i k = .inl ⟨j, Fin.ne_of_lt hlt⟩ :=
              (finGraftIndexEquiv d e i).eq_symm_apply.mp
                (finGraftIndexEquiv_symm_inl_of_lt hlt).symm
            change graftOuterVec i (u.1 i.castSucc) x₀ j.castSucc = u.1 j.castSucc
            rw [graftOuterVec_castSucc_of_lt hlt]
            change x₀ k.castSucc = _; simp [x₀, hfg]
          · have hgt : i < j := (Fin.lt_or_lt_of_ne hj).resolve_left hlt
            let k : Fin (d + e - 1) := ⟨j.1 + e - 1, by have := i.isLt; have := j.isLt; omega⟩
            have hfg : finGraftIndexEquiv d e i k = .inl ⟨j, Fin.ne_of_gt hgt⟩ :=
              (finGraftIndexEquiv d e i).eq_symm_apply.mp
                (finGraftIndexEquiv_symm_inl_of_gt hgt).symm
            change graftOuterVec i (u.1 i.castSucc) x₀ j.castSucc = u.1 j.castSucc
            rw [graftOuterVec_castSucc_of_gt hgt]
            change x₀ k.castSucc = _; simp [x₀, hfg]
    have hinner : graftInnerVec i (v.1 (Fin.last e)) x₀ = v.1 := by
      funext m; cases m using Fin.lastCases with
      | last => simp
      | cast m => simpa using congrFun hx₀_slice m
    have hmatch' : u.1 i.castSucc = v.1 (Fin.last e) := hmatch
    have hx₀_mem : x₀ ∈ graphSubset (partialCompFin f i g) := by
      rw [mem_graphSubset_partialCompFin_iff]
      exact ⟨u.1 i.castSucc, houter.symm ▸ u.2, by rw [hmatch']; exact hinner.symm ▸ v.2⟩
    refine ⟨⟨x₀, hx₀_mem⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · simpa [pullbackAlpha_apply_coe, hg_val] using houter
    · have hg_val' := hg_val.trans hmatch'
      simpa [pullbackBeta_apply_coe, hg_val'] using hinner

/-- When `f` and `g` are positive-arity Latin maps, `graphSubset (partialCompFin f i g)` is a
Latin hypercube subset (`Proposition \ref{iProp}`). -/
theorem isLatinHypercubeSubset_graphSubset_partialCompFin {X : Type v} {d e : ℕ}
    (i : Fin d) {f : (Fin d → X) → X} {g : (Fin e → X) → X} (hf : IsLatinMap f)
    (hg : IsLatinMap g) :
    IsLatinHypercubeSubset (graphSubset (partialCompFin f i g)) :=
  have hd : 0 < d := Fin.pos_iff_nonempty.mpr hf.1
  have he : 0 < e := Fin.pos_iff_nonempty.mpr hg.1
  (isLatinMap_iff_isLatinHypercubeSubset_graphSubset (by omega) (partialCompFin f i g)).mp
    (IsLatinMap.partialCompFin i hf hg)

end Pullback

/-! ### Non-triviality and negative witnesses -/

section Witnesses

/-- Binary group multiplication on `Equiv.Perm (Fin 3)` viewed as a `2`-ary operation. -/
@[expose] def permThreeMulMap : (Fin 2 → Equiv.Perm (Fin 3)) → Equiv.Perm (Fin 3) :=
  fun x ↦ x 0 * x 1

/-- Opposite binary group multiplication `(a, b) ↦ b * a` on `Equiv.Perm (Fin 3)`. -/
def permThreeOppMulMap : (Fin 2 → Equiv.Perm (Fin 3)) → Equiv.Perm (Fin 3) :=
  fun x ↦ x 1 * x 0

/-- Group multiplication on `Equiv.Perm (Fin 3)` is a Latin map. -/
theorem isLatinMap_permThreeMulMap : IsLatinMap permThreeMulMap :=
  (isLatinMap_finTwo_iff_isLatinSquare permThreeMulMap).mpr
    (LatinSquare.mul (Equiv.Perm (Fin 3))).isLatinSquare

/-- Opposite group multiplication on `Equiv.Perm (Fin 3)` is a Latin map. -/
theorem isLatinMap_permThreeOppMulMap : IsLatinMap permThreeOppMulMap :=
  (isLatinMap_finTwo_iff_isLatinSquare permThreeOppMulMap).mpr
    (LatinSquare.mul (Equiv.Perm (Fin 3))).transpose.isLatinSquare

/-- Group multiplication on `Equiv.Perm (Fin 3)` belongs to
`(setLatinSuboperad (Equiv.Perm (Fin 3))).arity 2`. -/
theorem permThreeMulMap_mem_setLatinSuboperad :
    permThreeMulMap ∈ (setLatinSuboperad (Equiv.Perm (Fin 3))).arity 2 := by
  rw [setLatinSuboperad_arity_pos _ (by decide)]
  exact isLatinMap_permThreeMulMap

/-- Opposite group multiplication on `Equiv.Perm (Fin 3)` belongs to
`(setLatinSuboperad (Equiv.Perm (Fin 3))).arity 2`. -/
theorem permThreeOppMulMap_mem_setLatinSuboperad :
    permThreeOppMulMap ∈ (setLatinSuboperad (Equiv.Perm (Fin 3))).arity 2 := by
  rw [setLatinSuboperad_arity_pos _ (by decide)]
  exact isLatinMap_permThreeOppMulMap

/-- The graph subset of `permThreeMulMap` is a `2`-dimensional Latin hypercube subset over
`Equiv.Perm (Fin 3)`. -/
theorem isLatinHypercubeSubset_graphSubset_permThreeMulMap :
    IsLatinHypercubeSubset (graphSubset permThreeMulMap) :=
  (isLatinMap_iff_isLatinHypercubeSubset_graphSubset (by decide : 0 < 2) permThreeMulMap).mp
    isLatinMap_permThreeMulMap

/-- Partial composition of `permThreeMulMap` and `permThreeOppMulMap` at slot `0` stays in
`(setLatinSuboperad (Equiv.Perm (Fin 3))).arity 3`. -/
theorem partialCompFin_permThreeMul_zero_mem_setLatinSuboperad :
    partialCompFin permThreeMulMap 0 permThreeOppMulMap ∈
      (setLatinSuboperad (Equiv.Perm (Fin 3))).arity 3 := by
  rw [setLatinSuboperad_arity_pos _ (by decide)]
  change IsLatinMap (partialCompFin permThreeMulMap 0 permThreeOppMulMap)
  exact IsLatinMap.partialCompFin 0 isLatinMap_permThreeMulMap isLatinMap_permThreeOppMulMap

/-- Partial composition of `permThreeMulMap` and `permThreeOppMulMap` at slot `1` stays in
`(setLatinSuboperad (Equiv.Perm (Fin 3))).arity 3`. -/
theorem partialCompFin_permThreeMul_one_mem_setLatinSuboperad :
    partialCompFin permThreeMulMap 1 permThreeOppMulMap ∈
      (setLatinSuboperad (Equiv.Perm (Fin 3))).arity 3 := by
  rw [setLatinSuboperad_arity_pos _ (by decide)]
  change IsLatinMap (partialCompFin permThreeMulMap 1 permThreeOppMulMap)
  exact IsLatinMap.partialCompFin 1 isLatinMap_permThreeMulMap isLatinMap_permThreeOppMulMap

/-- Non-abelian separation in `arity 3`: partial composition of `permThreeMulMap` with
`permThreeOppMulMap` at slot `0` vs slot `1` produces strictly distinct ternary Latin maps. -/
theorem partialCompFin_permThreeMul_zero_ne_one :
    partialCompFin permThreeMulMap 0 permThreeOppMulMap ≠
      partialCompFin permThreeMulMap 1 permThreeOppMulMap := by
  intro heq
  let triple : Fin 3 → Equiv.Perm (Fin 3) := ![1, Equiv.swap 0 1, Equiv.swap 1 2]
  have hval := congrArg (fun f ↦ (f triple) 0) heq
  have hL : (partialCompFin permThreeMulMap 0 permThreeOppMulMap triple) 0 = 1 := by
    rw [partialCompFin_apply]
    suffices h : (Equiv.swap (0 : Fin 3) 1) ((Equiv.swap (1 : Fin 3) 2) 0) = 1 by
      simpa [permThreeMulMap, permThreeOppMulMap, triple] using h
    decide
  have hR : (partialCompFin permThreeMulMap 1 permThreeOppMulMap triple) 0 = 2 := by
    rw [partialCompFin_apply]
    simp [permThreeMulMap, permThreeOppMulMap, triple]
  rw [hL, hR] at hval
  exact (by decide : (1 : Fin 3) ≠ 2) hval

/-- Negative witness: the constant map `1` on `Fin 2 → Equiv.Perm (Fin 3)` is not in
`(setLatinSuboperad (Equiv.Perm (Fin 3))).arity 2`. -/
theorem constOne_notMem_setLatinSuboperad :
    (fun _ : Fin 2 → Equiv.Perm (Fin 3) ↦ (1 : Equiv.Perm (Fin 3))) ∉
      (setLatinSuboperad (Equiv.Perm (Fin 3))).arity 2 := by
  rw [setLatinSuboperad_arity_pos _ (by decide)]
  change ¬ IsLatinMap (fun _ : Fin 2 → Equiv.Perm (Fin 3) ↦ (1 : Equiv.Perm (Fin 3)))
  intro h
  obtain ⟨_, hx⟩ := h.surjective (Equiv.swap 0 1)
  exact (by decide : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1) hx

/-- Negative `d = 0` witness: the nullary component of `setLatinSuboperad (Equiv.Perm (Fin 3))`
is empty. -/
theorem setLatinSuboperad_permThree_arity_zero :
    (setLatinSuboperad (Equiv.Perm (Fin 3))).arity 0 = ∅ :=
  setLatinSuboperad_arity_zero (Equiv.Perm (Fin 3))

end Witnesses

end Papers.arxiv_2402_19077

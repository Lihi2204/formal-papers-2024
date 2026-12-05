module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Homotopy.PointedHomotopySet
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Topology.WedgeSum

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Coherent Ensembles of Pointed Maps, Compositions, and Wedge-Cube Coherence

For based topological spaces `(X, x₀)` and `(Y, y₀)`, this module formalizes the free abelian
group `Ensemble X Y x₀ y₀ = (BasedMap X Y x₀ y₀ →₀ ℤ)` of formal `ℤ`-linear combinations
("ensembles") of pointed maps, the filtration of pointed finite subspaces `FinPointedSet r X x₀`
having at most `r` points outside `{x₀}`, the coherence subgroups `coherentSubgroup s X Y x₀ y₀`,
and the relations of `r`-coherence `IsCoherent` and `r`-similarity `IsMapSimilar` /
`IsHomotopySimilar` on pointed maps and pointed homotopy classes.

We establish functoriality of the coherence filtration and `r`-similarity under precomposition and
postcomposition with pointed maps, multiplicativity of the coherence filtration under joining
ensembles over binary wedge sums, and `(r + 1)`-coherence of alternating sums over the `(r + 1)`-
cube of summand projections on iterated wedge sums.

## Main declarations

* `Papers.arxiv_2406_02526.Ensemble`, `Papers.arxiv_2406_02526.singleMap`,
  `Papers.arxiv_2406_02526.liftEnsemble`: ensembles of pointed maps, basis elements, and
  additive extension of functions out of `S →₀ ℤ`.
* `Papers.arxiv_2406_02526.FinPointedSet`, `Papers.arxiv_2406_02526.restrictBasedMap`,
  `Papers.arxiv_2406_02526.restrictEnsemble`: pointed finite subspaces with at most `r`
  non-basepoint elements and ensemble restrictions.
* `Papers.arxiv_2406_02526.coherentSubgroup`, `Papers.arxiv_2406_02526.IsCoherent`,
  `Papers.arxiv_2406_02526.IsCoherentZero`, `Papers.arxiv_2406_02526.IsMapSimilar`,
  `Papers.arxiv_2406_02526.IsHomotopySimilar`: coherence filtration, `r`-coherence, and
  map-level / homotopy-class `r`-similarity.
* `Papers.arxiv_2406_02526.precompEnsemble`, `Papers.arxiv_2406_02526.postcompEnsemble`,
  `Papers.arxiv_2406_02526.precompEnsemble_mem_coherentSubgroup`,
  `Papers.arxiv_2406_02526.postcompEnsemble_mem_coherentSubgroup`,
  `Papers.arxiv_2406_02526.isMapSimilar_precomp`,
  `Papers.arxiv_2406_02526.isMapSimilar_postcomp`: induced composition homomorphisms and
  invariance of coherence and `r`-similarity.
* `Papers.arxiv_2406_02526.wedgeBasedMap`, `Papers.arxiv_2406_02526.wedgeEnsembleBilin`,
  `Papers.arxiv_2406_02526.wedgeEnsembleTensorHom`,
  `Papers.arxiv_2406_02526.wedgeEnsembleBilin_mem_coherentSubgroup`,
  `Papers.arxiv_2406_02526.wedgeEnsembleTensorHom_mem_coherentSubgroup`,
  `Papers.arxiv_2406_02526.wedgeEnsembleTensorHomBin_mem_coherentSubgroup`: joining maps and
  ensembles over wedge sums and filtration multiplicativity.
* `Papers.arxiv_2406_02526.wedgeCubeProj`,
  `Papers.arxiv_2406_02526.alternatingWedgeCubeEnsemble`,
  `Papers.arxiv_2406_02526.alternatingWedgeCube_mem_coherentSubgroup`: summand-projection cube
  maps on `(r + 1)`-fold wedge sums and vanishing of their alternating ensemble on `r`-point sets.

## Source correspondence

* Source file: `sim-1.tex` (`arXiv:2406.02526`)
* §1 (ensembles, coherence, and `r`-similarity setup): `Ensemble`, `singleMap`, `liftEnsemble`,
  `FinPointedSet`, `coherentSubgroup`, `IsCoherent`, `IsCoherentZero`, `IsMapSimilar`,
  `IsHomotopySimilar`.
* §2 (Lemma 2.1 and Corollary 2.2): `precompEnsemble`, `postcompEnsemble`,
  `precompEnsemble_mem_coherentSubgroup`, `postcompEnsemble_mem_coherentSubgroup`,
  `isMapSimilar_precomp`, `isMapSimilar_postcomp`.
* §3 (Lemma 3.1): `wedgeBasedMap`, `wedgeEnsembleBilin`, `wedgeEnsembleTensorHom`,
  `wedgeEnsembleBilin_mem_coherentSubgroup`, `wedgeEnsembleTensorHom_mem_coherentSubgroup`,
  `wedgeEnsembleTensorHomBin_mem_coherentSubgroup`.
* §12 (external reference `\cite[Lemma 3.1]{sim}` proved under standard Lean axioms):
  `wedgeCubeProj`, `alternatingWedgeCubeEnsemble`, `alternatingWedgeCube_mem_coherentSubgroup`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy TauCeti
open scoped TensorProduct

namespace Papers.arxiv_2406_02526

/-! ### 1. Pointed map operations, ensembles, and linear extension -/

/-- The constant pointed map `(X, x₀) → (Y, y₀)` sending every point of `X` to `y₀`. -/
def constBasedMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) : BasedMap X Y x₀ y₀ :=
  ⟨ContinuousMap.const X y₀, rfl⟩

/-- Definitional unfolding of `constBasedMap`. -/
theorem constBasedMap_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) : constBasedMap X Y x₀ y₀ = ⟨ContinuousMap.const X y₀, rfl⟩ := by
  rw [constBasedMap]

/-- The identity pointed map `(X, x₀) → (X, x₀)`. -/
def idBasedMap (X : Type*) [TopologicalSpace X] (x₀ : X) : BasedMap X X x₀ x₀ :=
  ⟨ContinuousMap.id X, rfl⟩

/-- Definitional unfolding of `idBasedMap`. -/
theorem idBasedMap_def (X : Type*) [TopologicalSpace X] (x₀ : X) :
    idBasedMap X x₀ = ⟨ContinuousMap.id X, rfl⟩ := by rw [idBasedMap]

section BasedMapOps
variable {X' X Y Y' : Type*} [TopologicalSpace X'] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Y']
  {x'₀ : X'} {x₀ : X} {y₀ : Y} {y'₀ : Y'}

@[simp, grind =]
theorem constBasedMap_apply (x : X) : (constBasedMap X Y x₀ y₀).1 x = y₀ := by
  rw [constBasedMap]; rfl

@[simp, grind =]
theorem idBasedMap_apply (x : X) : (idBasedMap X x₀).1 x = x := by rw [idBasedMap]; rfl

/-- Composition `g ∘ f` of pointed maps `f : (X', x'₀) → (X, x₀)` and `g : (X, x₀) → (Y, y₀)`. -/
def compBasedMap (g : BasedMap X Y x₀ y₀) (f : BasedMap X' X x'₀ x₀) : BasedMap X' Y x'₀ y₀ :=
  ⟨g.1.comp f.1, by rw [ContinuousMap.comp_apply, f.2, g.2]⟩

/-- Definitional unfolding of `compBasedMap`. -/
theorem compBasedMap_def (g : BasedMap X Y x₀ y₀) (f : BasedMap X' X x'₀ x₀) :
    (compBasedMap g f).1 = g.1.comp f.1 := by rw [compBasedMap]

@[simp, grind =]
theorem compBasedMap_apply (g : BasedMap X Y x₀ y₀) (f : BasedMap X' X x'₀ x₀) (x' : X') :
    (compBasedMap g f).1 x' = g.1 (f.1 x') := by rw [compBasedMap]; rfl

@[simp, grind =]
theorem compBasedMap_id_right (g : BasedMap X Y x₀ y₀) : compBasedMap g (idBasedMap X x₀) = g := by
  apply Subtype.ext; ext x; simp

@[simp, grind =]
theorem compBasedMap_id_left (f : BasedMap X Y x₀ y₀) : compBasedMap (idBasedMap Y y₀) f = f := by
  apply Subtype.ext; ext x; simp

theorem compBasedMap_assoc (h : BasedMap Y Y' y₀ y'₀) (g : BasedMap X Y x₀ y₀)
    (f : BasedMap X' X x'₀ x₀) :
    compBasedMap (compBasedMap h g) f = compBasedMap h (compBasedMap g f) := by
  apply Subtype.ext; ext x'; simp

@[simp, grind =]
theorem compBasedMap_const_left (f : BasedMap X' X x'₀ x₀) :
    compBasedMap (constBasedMap X Y x₀ y₀) f = constBasedMap X' Y x'₀ y₀ := by
  apply Subtype.ext; ext x'; simp

@[simp, grind =]
theorem compBasedMap_const_right (h : BasedMap Y Y' y₀ y'₀) :
    compBasedMap h (constBasedMap X Y x₀ y₀) = constBasedMap X Y' x₀ y'₀ := by
  apply Subtype.ext; ext x; simp [h.2]

/-- Precomposing pointed-homotopic maps `a₁, a₂` with a pointed map `k` preserves pointed
homotopy relative to the basepoint. -/
theorem homotopicRel_compBasedMap_right {a₁ a₂ : BasedMap X Y x₀ y₀}
    (ha : a₁.1.HomotopicRel a₂.1 {x₀}) (k : BasedMap X' X x'₀ x₀) :
    (compBasedMap a₁ k).1.HomotopicRel (compBasedMap a₂ k).1 {x'₀} := by
  rw [compBasedMap_def, compBasedMap_def]
  exact (ha.precomp k.1).mono fun x' hx' ↦ by rw [mem_singleton_iff.mp hx']; exact k.2

/-- Postcomposing pointed-homotopic maps `a₁, a₂` with a pointed map `h` preserves pointed
homotopy relative to the basepoint. -/
theorem homotopicRel_compBasedMap_left (h : BasedMap Y Y' y₀ y'₀)
    {a₁ a₂ : BasedMap X Y x₀ y₀} (ha : a₁.1.HomotopicRel a₂.1 {x₀}) :
    (compBasedMap h a₁).1.HomotopicRel (compBasedMap h a₂).1 {x₀} := by
  rw [compBasedMap_def, compBasedMap_def]; exact ha.comp_continuousMap h.1

@[simp, grind =]
theorem mk_constBasedMap :
    PointedHomotopySet.mk (constBasedMap X Y x₀ y₀) = PointedHomotopySet.const X x₀ Y y₀ := by
  rw [constBasedMap_def, PointedHomotopySet.const_def]

end BasedMapOps

/-- The free abelian group `⟨Y^X⟩` of formal `ℤ`-linear combinations ("ensembles") of pointed
continuous maps `(X, x₀) → (Y, y₀)`. -/
abbrev Ensemble (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y) :=
  BasedMap X Y x₀ y₀ →₀ ℤ

section LiftAndSingle
variable {S L : Type*} [AddCommGroup L]
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- Basis ensemble `\`a\'` corresponding to a single pointed map `a : BasedMap X Y x₀ y₀` with
coefficient `1 : ℤ`. -/
def singleMap (a : BasedMap X Y x₀ y₀) : Ensemble X Y x₀ y₀ := Finsupp.single a 1

/-- Definitional unfolding of `singleMap`. -/
theorem singleMap_def (a : BasedMap X Y x₀ y₀) : singleMap a = Finsupp.single a (1 : ℤ) := by
  rw [singleMap]

@[simp]
theorem singleMap_ne_zero (a : BasedMap X Y x₀ y₀) : singleMap a ≠ 0 :=
  Finsupp.single_ne_zero.mpr one_ne_zero

@[simp, grind =]
theorem support_singleMap (a : BasedMap X Y x₀ y₀) : (singleMap a).support = {a} := by
  classical
  ext b
  simp [singleMap, eq_comm]

/-- Unique `ℤ`-linear additive group homomorphism `(S →₀ ℤ) →+ L` extending a function
`f : S → L` on basis elements. -/
def liftEnsemble (f : S → L) : (S →₀ ℤ) →+ L :=
  Finsupp.liftAddHom fun s ↦ AddMonoidHom.mk' (fun n : ℤ ↦ n • f s) (fun a b ↦ add_zsmul (f s) a b)

/-- Definitional formula for `liftEnsemble` as a finitely supported sum. -/
theorem liftEnsemble_def (f : S → L) (A : S →₀ ℤ) :
    liftEnsemble f A = A.sum (fun s n ↦ n • f s) := Finsupp.liftAddHom_apply _ A

@[simp, grind =]
theorem liftEnsemble_single (f : S → L) (s : S) (n : ℤ) :
    liftEnsemble f (Finsupp.single s n) = n • f s := Finsupp.liftAddHom_apply_single _ s n

@[grind =]
theorem liftEnsemble_single_one (f : S → L) (s : S) :
    liftEnsemble f (Finsupp.single s 1) = f s := by rw [liftEnsemble_single, one_zsmul]

@[simp, grind =]
theorem liftEnsemble_singleMap (f : BasedMap X Y x₀ y₀ → L) (a : BasedMap X Y x₀ y₀) :
    liftEnsemble f (singleMap a) = f a := by rw [singleMap_def, liftEnsemble_single_one]

theorem liftEnsemble_comp_mapDomain {S' : Type*} (g : S' → S) (f : S → L) :
    (liftEnsemble f).comp (Finsupp.mapDomain.addMonoidHom g) = liftEnsemble (f ∘ g) := by
  ext s'; simp [liftEnsemble_single]

end LiftAndSingle

/-! ### 2. Pointed finite subspaces `FinPointedSet` and coherence filtration -/

/-- The type `ℱ_r(X)` of pointed subsets `T ⊆ X` containing `x₀` and having at most `r` elements
outside `{x₀}`. -/
@[ext]
structure FinPointedSet (r : ℕ) (X : Type*) (x₀ : X) where
  /-- Underlying subset `T ⊆ X`. -/
  carrier : Set X
  /-- Basepoint membership `x₀ ∈ T`. -/
  mem_base : x₀ ∈ carrier
  /-- Finiteness of the non-basepoint complement `T \ {x₀}`. -/
  finite_diff : (carrier \ {x₀}).Finite
  /-- Cardinality bound `|(T \ {x₀})| ≤ r`. -/
  ncard_diff_le : (carrier \ {x₀}).ncard ≤ r

namespace FinPointedSet

section API
variable {r s : ℕ} {X X' : Type*} {x₀ : X} {x'₀ : X'}

/-- Coercion from `FinPointedSet r X x₀` to `Set X`. -/
instance instSetLike : SetLike (FinPointedSet r X x₀) X where
  coe := carrier
  coe_injective T₁ T₂ h := by cases T₁; cases T₂; congr

@[simp, grind =]
theorem coe_mk (S : Set X) (hb : x₀ ∈ S) (hf : (S \ {x₀}).Finite) (hc : (S \ {x₀}).ncard ≤ r) :
    ((⟨S, hb, hf, hc⟩ : FinPointedSet r X x₀) : Set X) = S := by rfl

@[simp, grind =]
theorem mem_mk {S : Set X} {hb : x₀ ∈ S} {hf : (S \ {x₀}).Finite} {hc : (S \ {x₀}).ncard ≤ r}
    {x : X} : x ∈ (⟨S, hb, hf, hc⟩ : FinPointedSet r X x₀) ↔ x ∈ S := Iff.rfl

@[simp]
theorem base_mem (T : FinPointedSet r X x₀) : x₀ ∈ T := T.mem_base

/-- Every `T : FinPointedSet r X x₀` is a finite subset of `X`. -/
theorem finite_coe (T : FinPointedSet r X x₀) : (T : Set X).Finite := by
  have h : (T : Set X) = (T.carrier \ {x₀}) ∪ {x₀} := by
    ext x; simp only [mem_union, mem_sdiff, mem_singleton_iff]
    change x ∈ T.carrier ↔ (x ∈ T.carrier ∧ x ≠ x₀) ∨ x = x₀
    exact ⟨fun hx ↦ by by_cases h : x = x₀ <;> [exact .inr h; exact .inl ⟨hx, h⟩],
      fun h ↦ h.elim And.left (fun hx ↦ hx ▸ T.mem_base)⟩
  rw [h]; exact T.finite_diff.union (finite_singleton x₀)

/-- The singleton `{x₀}` as an element of `FinPointedSet r X x₀`. -/
def singleton (r : ℕ) (X : Type*) (x₀ : X) : FinPointedSet r X x₀ where
  carrier := {x₀}
  mem_base := mem_singleton x₀
  finite_diff := by simp
  ncard_diff_le := by simp

@[simp, grind =]
theorem coe_singleton : ((singleton r X x₀ : FinPointedSet r X x₀) : Set X) = {x₀} := by
  rw [singleton]; rfl

instance instInhabited : Inhabited (FinPointedSet r X x₀) := ⟨singleton r X x₀⟩

/-- Inclusion of `FinPointedSet r X x₀` into `FinPointedSet s X x₀` for `r ≤ s`. -/
def castLE (hrs : r ≤ s) (T : FinPointedSet r X x₀) : FinPointedSet s X x₀ :=
  ⟨T.carrier, T.mem_base, T.finite_diff, T.ncard_diff_le.trans hrs⟩

@[simp, grind =]
theorem coe_castLE (hrs : r ≤ s) (T : FinPointedSet r X x₀) :
    ((T.castLE hrs : FinPointedSet s X x₀) : Set X) = T := by rw [castLE]; rfl

/-- Construct a `FinPointedSet r X x₀` from any `Finset X` of cardinality at most `r` by adjoining
the basepoint `x₀`. -/
def ofFinset (F : Finset X) (hF : F.card ≤ r) (x₀ : X) : FinPointedSet r X x₀ where
  carrier := (F : Set X) ∪ {x₀}
  mem_base := mem_union_right _ (mem_singleton x₀)
  finite_diff := (F.finite_toSet.union (finite_singleton x₀)).sdiff
  ncard_diff_le := by
    have hsub : (((F : Set X) ∪ {x₀}) \ {x₀}) ⊆ (F : Set X) := by
      rintro x ⟨hxF | hxx₀, hne⟩; · exact hxF
      exact (hne hxx₀).elim
    exact (ncard_le_ncard hsub F.finite_toSet).trans (by simpa [ncard_coe_finset] using hF)

@[simp, grind =]
theorem coe_ofFinset (F : Finset X) (hF : F.card ≤ r) (x₀ : X) :
    ((ofFinset F hF x₀ : FinPointedSet r X x₀) : Set X) = (F : Set X) ∪ {x₀} := by
  rw [ofFinset]; rfl

/-- The non-basepoint `Finset X` associated to `T : FinPointedSet r X x₀`. -/
def toFinsetDiff (T : FinPointedSet r X x₀) : Finset X := T.finite_diff.toFinset

@[simp, grind =]
theorem mem_toFinsetDiff_iff (T : FinPointedSet r X x₀) {x : X} :
    x ∈ T.toFinsetDiff ↔ x ∈ T ∧ x ≠ x₀ := by
  rw [toFinsetDiff, Finite.mem_toFinset, mem_sdiff, mem_singleton_iff]; rfl

@[simp]
theorem card_toFinsetDiff_le (T : FinPointedSet r X x₀) : T.toFinsetDiff.card ≤ r := by
  have h := T.ncard_diff_le
  rwa [ncard_eq_toFinset_card _ T.finite_diff] at h

/-- Two-way characterization of pointed subsets belonging to `FinPointedSet r X x₀` in terms of
finite sets `F : Finset X` with `F.card ≤ r`. -/
@[simp]
theorem exists_coe_eq_iff {S : Set X} :
    (∃ T : FinPointedSet r X x₀, (T : Set X) = S) ↔
      ∃ F : Finset X, F.card ≤ r ∧ S = (F : Set X) ∪ {x₀} := by
  refine ⟨?_, fun ⟨F, hF, hS⟩ ↦ ⟨ofFinset F hF x₀, hS ▸ coe_ofFinset F hF x₀⟩⟩
  rintro ⟨T, rfl⟩
  refine ⟨T.toFinsetDiff, T.card_toFinsetDiff_le, ?_⟩
  ext x; simp only [mem_union, Finset.mem_coe, mem_toFinsetDiff_iff, mem_singleton_iff]
  exact ⟨fun hx ↦ by by_cases h : x = x₀ <;> [exact .inr h; exact .inl ⟨hx, h⟩],
    fun h ↦ h.elim And.left (fun hx ↦ hx ▸ T.base_mem)⟩

/-- Direct image of `T' : FinPointedSet r X' x'₀` under a pointed function `k : X' → X`
with `k x'₀ = x₀`. -/
def map (k : X' → X) (hk : k x'₀ = x₀) (T' : FinPointedSet r X' x'₀) : FinPointedSet r X x₀ where
  carrier := k '' T'.carrier
  mem_base := ⟨x'₀, T'.mem_base, hk⟩
  finite_diff := (T'.finite_coe.image k).sdiff
  ncard_diff_le := by
    have hsub : (k '' T'.carrier) \ {x₀} ⊆ k '' (T'.carrier \ {x'₀}) := by
      rintro y ⟨⟨x', hx', rfl⟩, hy⟩
      refine ⟨x', ⟨hx', fun hx'₀ ↦ hy ?_⟩, rfl⟩
      rw [mem_singleton_iff.mp hx'₀, hk]; exact mem_singleton x₀
    exact (ncard_le_ncard hsub (T'.finite_diff.image k)).trans
      ((ncard_image_le T'.finite_diff).trans T'.ncard_diff_le)

@[simp, grind =]
theorem coe_map (k : X' → X) (hk : k x'₀ = x₀) (T' : FinPointedSet r X' x'₀) :
    ((T'.map k hk : FinPointedSet r X x₀) : Set X) = k '' T' := by rw [map]; rfl

end API
end FinPointedSet

section RestrictionAndCoherence
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- Inclusion of a pointed subset `T ⊆ X` (`hx₀ : x₀ ∈ T`) as a pointed continuous map
`(T, ⟨x₀, hx₀⟩) → (X, x₀)`. -/
def subtypeBasedMap {T : Set X} (hx₀ : x₀ ∈ T) : BasedMap T X ⟨x₀, hx₀⟩ x₀ :=
  ⟨ContinuousMap.subtypeVal T, rfl⟩

@[simp, grind =]
theorem subtypeBasedMap_apply {T : Set X} (hx₀ : x₀ ∈ T) (t : T) :
    (subtypeBasedMap hx₀).1 t = t.1 := by rw [subtypeBasedMap]; rfl

/-- Restriction `a|_T` of a pointed map `a : BasedMap X Y x₀ y₀` to a pointed subset `T ⊆ X`. -/
def restrictBasedMap {T : Set X} (hx₀ : x₀ ∈ T) (a : BasedMap X Y x₀ y₀) :
    BasedMap T Y ⟨x₀, hx₀⟩ y₀ := compBasedMap a (subtypeBasedMap hx₀)

/-- Definitional unfolding of `restrictBasedMap`. -/
theorem restrictBasedMap_def {T : Set X} (hx₀ : x₀ ∈ T) (a : BasedMap X Y x₀ y₀) :
    restrictBasedMap hx₀ a = compBasedMap a (subtypeBasedMap hx₀) := by rw [restrictBasedMap]

@[simp, grind =]
theorem restrictBasedMap_apply {T : Set X} (hx₀ : x₀ ∈ T) (a : BasedMap X Y x₀ y₀) (t : T) :
    (restrictBasedMap hx₀ a).1 t = a.1 t.1 := by
  rw [restrictBasedMap, compBasedMap_apply, subtypeBasedMap_apply]

/-- Two restricted pointed maps `a|_T` and `b|_T` are equal if and only if `a` and `b` agree on
every point of `T`. -/
theorem restrictBasedMap_eq_iff {T : Set X} {hx₀ : x₀ ∈ T} {a b : BasedMap X Y x₀ y₀} :
    restrictBasedMap hx₀ a = restrictBasedMap hx₀ b ↔ ∀ x ∈ T, a.1 x = b.1 x := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ by apply Subtype.ext; ext t; simpa using h t.1 t.2⟩
  simpa only [restrictBasedMap_apply] using
    congrArg (fun f : BasedMap T Y ⟨x₀, hx₀⟩ y₀ ↦ f.1 ⟨x, hx⟩) h

/-- Induced additive group homomorphism `A ↦ A|_T` restricting ensembles on `(X, x₀)` to a
pointed subset `(T, ⟨x₀, hx₀⟩)`. -/
def restrictEnsemble {T : Set X} (hx₀ : x₀ ∈ T) :
    Ensemble X Y x₀ y₀ →+ Ensemble T Y ⟨x₀, hx₀⟩ y₀ :=
  Finsupp.mapDomain.addMonoidHom (restrictBasedMap hx₀)

/-- Definitional unfolding of `restrictEnsemble`. -/
theorem restrictEnsemble_def {T : Set X} (hx₀ : x₀ ∈ T) (A : Ensemble X Y x₀ y₀) :
    restrictEnsemble hx₀ A = Finsupp.mapDomain (restrictBasedMap hx₀) A := by
  rw [restrictEnsemble]; rfl

@[simp, grind =]
theorem restrictEnsemble_singleMap {T : Set X} (hx₀ : x₀ ∈ T) (a : BasedMap X Y x₀ y₀) :
    restrictEnsemble hx₀ (singleMap a) = singleMap (restrictBasedMap hx₀ a) := by
  rw [restrictEnsemble_def, singleMap_def, singleMap_def, Finsupp.mapDomain_single]

@[simp, grind =]
theorem restrictEnsemble_single {T : Set X} (hx₀ : x₀ ∈ T) (a : BasedMap X Y x₀ y₀) (n : ℤ) :
    restrictEnsemble hx₀ (Finsupp.single a n) = Finsupp.single (restrictBasedMap hx₀ a) n := by
  rw [restrictEnsemble_def, Finsupp.mapDomain_single]

/-- Evaluation of `restrictEnsemble hx₀ A` at a restricted map `c` is the sum of coefficients
`A a` over all `a ∈ A.support` restricting to `c` on `T`. -/
theorem restrictEnsemble_apply {T : Set X} (hx₀ : x₀ ∈ T) (A : Ensemble X Y x₀ y₀)
    (c : BasedMap T Y ⟨x₀, hx₀⟩ y₀) :
    restrictEnsemble hx₀ A c =
      A.sum (fun a n ↦ Finsupp.single (restrictBasedMap hx₀ a) n c) := by
  rw [restrictEnsemble_def, Finsupp.mapDomain_apply]

/-- The `s`-th coherence subgroup `⟨Y^X⟩^{(s)} ≤ Ensemble X Y x₀ y₀`:
for `s = 0` it is the whole group `⊤`; for `s = r + 1` it consists of ensembles `A` whose
restriction `A|_T` vanishes for every `T : FinPointedSet r X x₀`. -/
def coherentSubgroup : ℕ → ∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y), AddSubgroup (Ensemble X Y x₀ y₀)
  | 0, _, _, _, _, _, _ => ⊤
  | r + 1, X, Y, _, _, x₀, y₀ =>
      { carrier := {A | ∀ T : FinPointedSet r X x₀, restrictEnsemble T.mem_base A = 0}
        zero_mem' := fun T ↦ map_zero (restrictEnsemble T.mem_base)
        add_mem' := fun {A B} hA hB T ↦ by rw [map_add, hA T, hB T, add_zero]
        neg_mem' := fun {A} hA T ↦ by rw [map_neg, hA T, neg_zero] }

@[simp, grind =]
theorem coherentSubgroup_zero : coherentSubgroup 0 X Y x₀ y₀ = ⊤ := by rw [coherentSubgroup]

theorem mem_coherentSubgroup_zero (A : Ensemble X Y x₀ y₀) :
    A ∈ coherentSubgroup 0 X Y x₀ y₀ := by rw [coherentSubgroup_zero]; trivial

@[simp, grind =]
theorem mem_coherentSubgroup_succ_iff {r : ℕ} {A : Ensemble X Y x₀ y₀} :
    A ∈ coherentSubgroup (r + 1) X Y x₀ y₀ ↔
      ∀ T : FinPointedSet r X x₀, restrictEnsemble T.mem_base A = 0 := by
  rw [coherentSubgroup]; rfl

/-- Antitone monotonicity `⟨Y^X⟩^{(s₂)} ≤ ⟨Y^X⟩^{(s₁)}` for `s₁ ≤ s₂` of the coherence
filtration. -/
theorem coherentSubgroup_antitone : Antitone (fun s ↦ coherentSubgroup s X Y x₀ y₀) := by
  intro s₁ s₂ hs
  cases s₁ with
  | zero =>
    change coherentSubgroup s₂ X Y x₀ y₀ ≤ coherentSubgroup 0 X Y x₀ y₀
    rw [coherentSubgroup_zero]; exact le_top
  | succ r₁ =>
    cases s₂ with
    | zero => exact absurd hs (Nat.not_succ_le_zero r₁)
    | succ r₂ =>
      intro A hA; rw [mem_coherentSubgroup_succ_iff] at hA ⊢
      exact fun T ↦ hA (T.castLE (Nat.succ_le_succ_iff.mp hs))

/-- Two ensembles `A, B : Ensemble X Y x₀ y₀` are `r`-coherent (`A =_r B`) when their difference
lies in `coherentSubgroup (r + 1) X Y x₀ y₀`, i.e., `A|_T = B|_T` for all `T ∈ ℱ_r(X)`. -/
def IsCoherent (r : ℕ) (A B : Ensemble X Y x₀ y₀) : Prop :=
  A - B ∈ coherentSubgroup (r + 1) X Y x₀ y₀

/-- An ensemble `A : Ensemble X Y x₀ y₀` is `r`-coherent to zero (`A =_r 0`) when it belongs to
`coherentSubgroup (r + 1) X Y x₀ y₀`. -/
def IsCoherentZero (r : ℕ) (A : Ensemble X Y x₀ y₀) : Prop :=
  A ∈ coherentSubgroup (r + 1) X Y x₀ y₀

theorem isCoherent_def (r : ℕ) (A B : Ensemble X Y x₀ y₀) :
    IsCoherent r A B ↔ A - B ∈ coherentSubgroup (r + 1) X Y x₀ y₀ := by rw [IsCoherent]

theorem isCoherentZero_def (r : ℕ) (A : Ensemble X Y x₀ y₀) :
    IsCoherentZero r A ↔ A ∈ coherentSubgroup (r + 1) X Y x₀ y₀ := by rw [IsCoherentZero]

@[simp, grind =]
theorem isCoherent_iff_restrictEnsemble_eq {r : ℕ} {A B : Ensemble X Y x₀ y₀} :
    IsCoherent r A B ↔
      ∀ T : FinPointedSet r X x₀,
        restrictEnsemble T.mem_base A = restrictEnsemble T.mem_base B := by
  simp only [IsCoherent, mem_coherentSubgroup_succ_iff, map_sub, sub_eq_zero]

@[simp, grind =]
theorem isCoherentZero_iff_restrictEnsemble_eq_zero {r : ℕ} {A : Ensemble X Y x₀ y₀} :
    IsCoherentZero r A ↔ ∀ T : FinPointedSet r X x₀, restrictEnsemble T.mem_base A = 0 := by
  rw [isCoherentZero_def, mem_coherentSubgroup_succ_iff]

@[grind =]
theorem isCoherent_zero_right_iff {r : ℕ} {A : Ensemble X Y x₀ y₀} :
    IsCoherent r A 0 ↔ IsCoherentZero r A := by simp [IsCoherent, IsCoherentZero]

@[refl]
theorem IsCoherent.refl (r : ℕ) (A : Ensemble X Y x₀ y₀) : IsCoherent r A A := by simp [IsCoherent]

@[symm]
theorem IsCoherent.symm {r : ℕ} {A B : Ensemble X Y x₀ y₀} (h : IsCoherent r A B) :
    IsCoherent r B A := by rw [IsCoherent, ← neg_sub]; exact neg_mem h

@[trans]
theorem IsCoherent.trans {r : ℕ} {A B C : Ensemble X Y x₀ y₀}
    (hAB : IsCoherent r A B) (hBC : IsCoherent r B C) : IsCoherent r A C := by
  rw [IsCoherent, show A - C = (A - B) + (B - C) by abel]; exact add_mem hAB hBC

/-- `IsCoherent r` is an equivalence relation on `Ensemble X Y x₀ y₀`. -/
theorem isEquiv_isCoherent (r : ℕ) :
    Equivalence (IsCoherent r : Ensemble X Y x₀ y₀ → Ensemble X Y x₀ y₀ → Prop) :=
  ⟨IsCoherent.refl r, IsCoherent.symm, IsCoherent.trans⟩

theorem IsCoherent.add {r : ℕ} {A₁ B₁ A₂ B₂ : Ensemble X Y x₀ y₀}
    (h₁ : IsCoherent r A₁ B₁) (h₂ : IsCoherent r A₂ B₂) :
    IsCoherent r (A₁ + A₂) (B₁ + B₂) := by
  rw [IsCoherent, show (A₁ + A₂) - (B₁ + B₂) = (A₁ - B₁) + (A₂ - B₂) by abel]
  exact add_mem h₁ h₂

theorem IsCoherent.neg {r : ℕ} {A B : Ensemble X Y x₀ y₀} (h : IsCoherent r A B) :
    IsCoherent r (-A) (-B) := by
  rw [IsCoherent, show -A - -B = -(A - B) by abel]; exact neg_mem h

theorem IsCoherent.sub {r : ℕ} {A₁ B₁ A₂ B₂ : Ensemble X Y x₀ y₀}
    (h₁ : IsCoherent r A₁ B₁) (h₂ : IsCoherent r A₂ B₂) :
    IsCoherent r (A₁ - A₂) (B₁ - B₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

theorem IsCoherent.zsmul {r : ℕ} (n : ℤ) {A B : Ensemble X Y x₀ y₀}
    (h : IsCoherent r A B) : IsCoherent r (n • A) (n • B) := by
  rw [IsCoherent, ← zsmul_sub]; exact zsmul_mem h n

theorem IsCoherent.anti {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {A B : Ensemble X Y x₀ y₀}
    (h : IsCoherent r₂ A B) : IsCoherent r₁ A B :=
  coherentSubgroup_antitone (Nat.succ_le_succ hr) h

/-- Map-level `r`-similarity (`a ~_r b`) of pointed maps `a, b : BasedMap X Y x₀ y₀`: there exists
an ensemble `A` supported on pointed maps homotopic relative to `{x₀}` to `a` such that
`A` is `r`-coherent to `singleMap b`. -/
def IsMapSimilar (r : ℕ) (a b : BasedMap X Y x₀ y₀) : Prop :=
  ∃ A : Ensemble X Y x₀ y₀,
    (∀ c ∈ A.support, c.1.HomotopicRel a.1 {x₀}) ∧ IsCoherent r A (singleMap b)

theorem isMapSimilar_def (r : ℕ) (a b : BasedMap X Y x₀ y₀) :
    IsMapSimilar r a b ↔
      ∃ A : Ensemble X Y x₀ y₀,
        (∀ c ∈ A.support, c.1.HomotopicRel a.1 {x₀}) ∧ IsCoherent r A (singleMap b) := by
  rw [IsMapSimilar]

/-- Pointed-homotopic maps `a' ~ a rel {x₀}` are `r`-similar to the same target maps `b`:
left-hand homotopy invariance of `IsMapSimilar`. -/
theorem IsMapSimilar.of_homotopicRel_left {r : ℕ} {a' a b : BasedMap X Y x₀ y₀}
    (ha : a'.1.HomotopicRel a.1 {x₀}) (h : IsMapSimilar r a' b) : IsMapSimilar r a b := by
  rcases h with ⟨A, hsupp, hcoh⟩
  exact ⟨A, fun c hc ↦ (hsupp c hc).trans ha, hcoh⟩

/-- Every pointed homotopy `a ~ b rel {x₀}` implies `IsMapSimilar r a b` via `A = singleMap b`. -/
theorem isMapSimilar_of_homotopicRel (r : ℕ) {a b : BasedMap X Y x₀ y₀}
    (h : a.1.HomotopicRel b.1 {x₀}) : IsMapSimilar r a b := by
  refine ⟨singleMap b, fun c hc ↦ ?_, IsCoherent.refl r (singleMap b)⟩
  rw [support_singleMap, Finset.mem_singleton] at hc; subst hc; exact h.symm

@[refl, simp]
theorem IsMapSimilar.refl (r : ℕ) (a : BasedMap X Y x₀ y₀) : IsMapSimilar r a a :=
  isMapSimilar_of_homotopicRel r (.refl a.1)

theorem IsMapSimilar.anti {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {a b : BasedMap X Y x₀ y₀}
    (h : IsMapSimilar r₂ a b) : IsMapSimilar r₁ a b := by
  rcases h with ⟨A, hsupp, hcoh⟩; exact ⟨A, hsupp, hcoh.anti hr⟩

/-- Homotopy-class `r`-similarity (`α ~_r β`) on `PointedHomotopySet X x₀ Y y₀`: there exist
representative pointed maps `a` of `α` and `b` of `β` with `IsMapSimilar r a b`. -/
def IsHomotopySimilar (r : ℕ) (α β : PointedHomotopySet X x₀ Y y₀) : Prop :=
  ∃ a b : BasedMap X Y x₀ y₀,
    PointedHomotopySet.mk a = α ∧ PointedHomotopySet.mk b = β ∧ IsMapSimilar r a b

theorem isHomotopySimilar_def (r : ℕ) (α β : PointedHomotopySet X x₀ Y y₀) :
    IsHomotopySimilar r α β ↔
      ∃ a b : BasedMap X Y x₀ y₀,
        PointedHomotopySet.mk a = α ∧ PointedHomotopySet.mk b = β ∧ IsMapSimilar r a b := by
  rw [IsHomotopySimilar]

@[refl, simp]
theorem IsHomotopySimilar.refl (r : ℕ) (α : PointedHomotopySet X x₀ Y y₀) :
    IsHomotopySimilar r α α := by
  induction α with | hmk a => exact ⟨a, a, rfl, rfl, IsMapSimilar.refl r a⟩

theorem IsHomotopySimilar.anti {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {α β : PointedHomotopySet X x₀ Y y₀}
    (h : IsHomotopySimilar r₂ α β) : IsHomotopySimilar r₁ α β := by
  rcases h with ⟨a, b, ha, hb, hsim⟩; exact ⟨a, b, ha, hb, hsim.anti hr⟩

/-- Representative-free characterization of `IsHomotopySimilar r (mk a) β`: because `IsMapSimilar`
is invariant on the left under pointed homotopy, `a` itself can be used directly as the left
representative. -/
theorem isHomotopySimilar_mk_left_iff {r : ℕ} {a : BasedMap X Y x₀ y₀}
    {β : PointedHomotopySet X x₀ Y y₀} :
    IsHomotopySimilar r (PointedHomotopySet.mk a) β ↔
      ∃ b : BasedMap X Y x₀ y₀, PointedHomotopySet.mk b = β ∧ IsMapSimilar r a b :=
  ⟨fun ⟨_, b, ha', hb, hsim⟩ ↦ ⟨b, hb, hsim.of_homotopicRel_left
    (PointedHomotopySet.mk_eq_mk_iff.mp ha')⟩,
   fun ⟨b, hb, hsim⟩ ↦ ⟨a, b, rfl, hb, hsim⟩⟩

/-- In particular, `const ~_r β` in `[X, Y]_*` iff there exists a representative `b` of `β`
with `constBasedMap ~_r b`. -/
theorem isHomotopySimilar_const_left_iff {r : ℕ} {β : PointedHomotopySet X x₀ Y y₀} :
    IsHomotopySimilar r (PointedHomotopySet.const X x₀ Y y₀) β ↔
      ∃ b : BasedMap X Y x₀ y₀,
        PointedHomotopySet.mk b = β ∧ IsMapSimilar r (constBasedMap X Y x₀ y₀) b := by
  rw [← mk_constBasedMap, isHomotopySimilar_mk_left_iff]

end RestrictionAndCoherence

/-! ### 3. Compositions with pointed maps (§2, Lemma 2.1 and Corollary 2.2) -/

section Compositions
variable {X' X Y Y' : Type*} [TopologicalSpace X'] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Y']
  {x'₀ : X'} {x₀ : X} {y₀ : Y} {y'₀ : Y'}

/-- Contravariant precomposition homomorphism `k^\# : ⟨Y^X⟩ →+ ⟨Y^{X'}⟩` sending `\`a\'` to
`\`a ∘ k\'`. -/
def precompEnsemble (k : BasedMap X' X x'₀ x₀) : Ensemble X Y x₀ y₀ →+ Ensemble X' Y x'₀ y₀ :=
  Finsupp.mapDomain.addMonoidHom (fun a ↦ compBasedMap a k)

/-- Definitional unfolding of `precompEnsemble`. -/
theorem precompEnsemble_def (k : BasedMap X' X x'₀ x₀) (A : Ensemble X Y x₀ y₀) :
    precompEnsemble k A = Finsupp.mapDomain (fun a ↦ compBasedMap a k) A := by
  rw [precompEnsemble]; rfl

@[simp, grind =]
theorem precompEnsemble_singleMap (k : BasedMap X' X x'₀ x₀) (a : BasedMap X Y x₀ y₀) :
    precompEnsemble k (singleMap a) = singleMap (compBasedMap a k) := by
  rw [precompEnsemble_def, singleMap_def, singleMap_def, Finsupp.mapDomain_single]

@[simp, grind =]
theorem precompEnsemble_single (k : BasedMap X' X x'₀ x₀) (a : BasedMap X Y x₀ y₀) (n : ℤ) :
    precompEnsemble k (Finsupp.single a n) = Finsupp.single (compBasedMap a k) n := by
  rw [precompEnsemble_def, Finsupp.mapDomain_single]

@[simp, grind =]
theorem precompEnsemble_id (A : Ensemble X Y x₀ y₀) : precompEnsemble (idBasedMap X x₀) A = A := by
  simp [precompEnsemble_def]

theorem precompEnsemble_comp {X'' : Type*} [TopologicalSpace X''] {x''₀ : X''}
    (k₁ : BasedMap X' X x'₀ x₀) (k₂ : BasedMap X'' X' x''₀ x'₀) (A : Ensemble X Y x₀ y₀) :
    precompEnsemble k₂ (precompEnsemble k₁ A) = precompEnsemble (compBasedMap k₁ k₂) A := by
  rw [precompEnsemble_def, precompEnsemble_def, precompEnsemble_def, ← Finsupp.mapDomain_comp]
  have hfun : (fun a ↦ compBasedMap a k₂) ∘ (fun a : BasedMap X Y x₀ y₀ ↦ compBasedMap a k₁) =
      fun a : BasedMap X Y x₀ y₀ ↦ compBasedMap a (compBasedMap k₁ k₂) :=
    funext fun a ↦ compBasedMap_assoc a k₁ k₂
  rw [hfun]

/-- Covariant postcomposition homomorphism `h_\# : ⟨Y^X⟩ →+ ⟨{Y'}^X⟩` sending `\`a\'` to
`\`h ∘ a\'`. -/
def postcompEnsemble (h : BasedMap Y Y' y₀ y'₀) : Ensemble X Y x₀ y₀ →+ Ensemble X Y' x₀ y'₀ :=
  Finsupp.mapDomain.addMonoidHom (fun a ↦ compBasedMap h a)

/-- Definitional unfolding of `postcompEnsemble`. -/
theorem postcompEnsemble_def (h : BasedMap Y Y' y₀ y'₀) (A : Ensemble X Y x₀ y₀) :
    postcompEnsemble h A = Finsupp.mapDomain (fun a ↦ compBasedMap h a) A := by
  rw [postcompEnsemble]; rfl

@[simp, grind =]
theorem postcompEnsemble_singleMap (h : BasedMap Y Y' y₀ y'₀) (a : BasedMap X Y x₀ y₀) :
    postcompEnsemble h (singleMap a) = singleMap (compBasedMap h a) := by
  rw [postcompEnsemble_def, singleMap_def, singleMap_def, Finsupp.mapDomain_single]

@[simp, grind =]
theorem postcompEnsemble_single (h : BasedMap Y Y' y₀ y'₀) (a : BasedMap X Y x₀ y₀) (n : ℤ) :
    postcompEnsemble h (Finsupp.single a n) = Finsupp.single (compBasedMap h a) n := by
  rw [postcompEnsemble_def, Finsupp.mapDomain_single]

@[simp, grind =]
theorem postcompEnsemble_id (A : Ensemble X Y x₀ y₀) :
    postcompEnsemble (idBasedMap Y y₀) A = A := by simp [postcompEnsemble_def]

theorem postcompEnsemble_comp {Y'' : Type*} [TopologicalSpace Y''] {y''₀ : Y''}
    (h₂ : BasedMap Y' Y'' y'₀ y''₀) (h₁ : BasedMap Y Y' y₀ y'₀) (A : Ensemble X Y x₀ y₀) :
    postcompEnsemble h₂ (postcompEnsemble h₁ A) = postcompEnsemble (compBasedMap h₂ h₁) A := by
  rw [postcompEnsemble_def, postcompEnsemble_def, postcompEnsemble_def, ← Finsupp.mapDomain_comp]
  have hfun : (fun a ↦ compBasedMap h₂ a) ∘ (fun a : BasedMap X Y x₀ y₀ ↦ compBasedMap h₁ a) =
      fun a : BasedMap X Y x₀ y₀ ↦ compBasedMap (compBasedMap h₂ h₁) a :=
    funext fun a ↦ (compBasedMap_assoc h₂ h₁ a).symm
  rw [hfun]

/-- Precomposition `k^\#` preserves the coherence subgroup `coherentSubgroup s` for every `s : ℕ`.
-/
theorem precompEnsemble_mem_coherentSubgroup {s : ℕ} (k : BasedMap X' X x'₀ x₀)
    {A : Ensemble X Y x₀ y₀} (hA : A ∈ coherentSubgroup s X Y x₀ y₀) :
    precompEnsemble k A ∈ coherentSubgroup s X' Y x'₀ y₀ := by
  cases s with
  | zero => exact mem_coherentSubgroup_zero _
  | succ r =>
    rw [mem_coherentSubgroup_succ_iff] at hA ⊢
    intro T'
    let T : FinPointedSet r X x₀ := T'.map k.1 k.2
    let q : BasedMap T' T ⟨x'₀, T'.mem_base⟩ ⟨x₀, T.mem_base⟩ :=
      ⟨⟨fun t' ↦ ⟨k.1 t'.1, ⟨t'.1, t'.2, rfl⟩⟩,
        (k.1.continuous.comp continuous_subtype_val).subtype_mk _⟩, Subtype.ext k.2⟩
    have hcomm : restrictEnsemble T'.mem_base (precompEnsemble k A) =
        precompEnsemble q (restrictEnsemble T.mem_base A) := by
      rw [restrictEnsemble_def, precompEnsemble_def, precompEnsemble_def, restrictEnsemble_def,
        ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      have hfun :
          restrictBasedMap T'.mem_base ∘ (fun a : BasedMap X Y x₀ y₀ ↦ compBasedMap a k) =
            (fun a ↦ compBasedMap a q) ∘
              (restrictBasedMap T.mem_base : BasedMap X Y x₀ y₀ → _) := by
        ext a : 1; apply Subtype.ext; ext t'
        simp only [Function.comp_apply, restrictBasedMap_apply, compBasedMap_apply, q]
        rfl
      rw [hfun]
    rw [hcomm, hA T, map_zero]

/-- Postcomposition `h_\#` preserves the coherence subgroup `coherentSubgroup s` for every `s : ℕ`.
-/
theorem postcompEnsemble_mem_coherentSubgroup {s : ℕ} (h : BasedMap Y Y' y₀ y'₀)
    {A : Ensemble X Y x₀ y₀} (hA : A ∈ coherentSubgroup s X Y x₀ y₀) :
    postcompEnsemble h A ∈ coherentSubgroup s X Y' x₀ y'₀ := by
  cases s with
  | zero => exact mem_coherentSubgroup_zero _
  | succ r =>
    rw [mem_coherentSubgroup_succ_iff] at hA ⊢
    intro T
    have hcomm : restrictEnsemble T.mem_base (postcompEnsemble h A) =
        postcompEnsemble h (restrictEnsemble T.mem_base A) := by
      rw [restrictEnsemble_def, postcompEnsemble_def, postcompEnsemble_def, restrictEnsemble_def,
        ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      have hfun :
          restrictBasedMap T.mem_base ∘ (fun a : BasedMap X Y x₀ y₀ ↦ compBasedMap h a) =
            (fun a ↦ compBasedMap h a) ∘
              (restrictBasedMap T.mem_base : BasedMap X Y x₀ y₀ → _) := by
        ext a : 1; apply Subtype.ext; ext t; simp
      rw [hfun]
    rw [hcomm, hA T, map_zero]

theorem IsCoherent.precomp {r : ℕ} (k : BasedMap X' X x'₀ x₀)
    {A B : Ensemble X Y x₀ y₀} (h : IsCoherent r A B) :
    IsCoherent r (precompEnsemble k A) (precompEnsemble k B) := by
  rw [IsCoherent, ← map_sub]; exact precompEnsemble_mem_coherentSubgroup k h

theorem IsCoherent.postcomp {r : ℕ} (h : BasedMap Y Y' y₀ y'₀)
    {A B : Ensemble X Y x₀ y₀} (hAB : IsCoherent r A B) :
    IsCoherent r (postcompEnsemble h A) (postcompEnsemble h B) := by
  rw [IsCoherent, ← map_sub]; exact postcompEnsemble_mem_coherentSubgroup h hAB

/-- Map-level `r`-similarity is preserved by precomposition with any pointed map `k`:
`a ~_r b ⟹ a ∘ k ~_r b ∘ k`. -/
theorem isMapSimilar_precomp {r : ℕ} (k : BasedMap X' X x'₀ x₀)
    {a b : BasedMap X Y x₀ y₀} (hab : IsMapSimilar r a b) :
    IsMapSimilar r (compBasedMap a k) (compBasedMap b k) := by
  classical
  rcases hab with ⟨A, hsupp, hcoh⟩
  refine ⟨precompEnsemble k A, fun c' hc' ↦ ?_, by simpa using hcoh.precomp k⟩
  rw [precompEnsemble_def] at hc'
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hc') with ⟨c, hc, rfl⟩
  exact homotopicRel_compBasedMap_right (hsupp c hc) k

/-- Map-level `r`-similarity is preserved by postcomposition with any pointed map `h`:
`a ~_r b ⟹ h ∘ a ~_r h ∘ b`. -/
theorem isMapSimilar_postcomp {r : ℕ} (h : BasedMap Y Y' y₀ y'₀)
    {a b : BasedMap X Y x₀ y₀} (hab : IsMapSimilar r a b) :
    IsMapSimilar r (compBasedMap h a) (compBasedMap h b) := by
  classical
  rcases hab with ⟨A, hsupp, hcoh⟩
  refine ⟨postcompEnsemble h A, fun c' hc' ↦ ?_, by simpa using hcoh.postcomp h⟩
  rw [postcompEnsemble_def] at hc'
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hc') with ⟨c, hc, rfl⟩
  exact homotopicRel_compBasedMap_left h (hsupp c hc)

/-- Homotopy-class `r`-similarity is preserved under contravariant `PointedHomotopySet.mapLeft`. -/
theorem isHomotopySimilar_mapLeft {r : ℕ} (k : BasedMap X' X x'₀ x₀)
    {α β : PointedHomotopySet X x₀ Y y₀} (h : IsHomotopySimilar r α β) :
    IsHomotopySimilar r (PointedHomotopySet.mapLeft k.1 k.2 α)
      (PointedHomotopySet.mapLeft k.1 k.2 β) := by
  rcases h with ⟨a, b, rfl, rfl, hab⟩
  have hmk (u : BasedMap X Y x₀ y₀) :
      PointedHomotopySet.mk (compBasedMap u k) =
        PointedHomotopySet.mapLeft k.1 k.2 (PointedHomotopySet.mk u) := by
    rw [PointedHomotopySet.mapLeft_mk]
    exact congrArg PointedHomotopySet.mk (Subtype.ext (ContinuousMap.ext fun x' ↦ by simp))
  exact ⟨compBasedMap a k, compBasedMap b k, hmk a, hmk b, isMapSimilar_precomp k hab⟩

/-- Homotopy-class `r`-similarity is preserved under covariant `PointedHomotopySet.mapRight`. -/
theorem isHomotopySimilar_mapRight {r : ℕ} (h : BasedMap Y Y' y₀ y'₀)
    {α β : PointedHomotopySet X x₀ Y y₀} (hab : IsHomotopySimilar r α β) :
    IsHomotopySimilar r (PointedHomotopySet.mapRight h.1 h.2 α)
      (PointedHomotopySet.mapRight h.1 h.2 β) := by
  rcases hab with ⟨a, b, rfl, rfl, hsim⟩
  have hmk (u : BasedMap X Y x₀ y₀) :
      PointedHomotopySet.mk (compBasedMap h u) =
        PointedHomotopySet.mapRight h.1 h.2 (PointedHomotopySet.mk u) := by
    rw [PointedHomotopySet.mapRight_mk]
    exact congrArg PointedHomotopySet.mk (Subtype.ext (ContinuousMap.ext fun x ↦ by simp))
  exact ⟨compBasedMap h a, compBasedMap h b, hmk a, hmk b, isMapSimilar_postcomp h hsim⟩

end Compositions

/-! ### 4. Joining coherent ensembles over wedge sums (§3, Lemma 3.1) -/

section WedgeIndexed

/-- Inclusion of summand `i` into `WedgeSum x₀` as a pointed continuous map. -/
def wedgeInclBasedMap {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (x₀ : ∀ i, X i) (i : ι) : BasedMap (X i) (WedgeSum x₀) (x₀ i) (WedgeSum.base x₀) :=
  ⟨WedgeSum.incl x₀ i, WedgeSum.incl_apply_self i⟩

@[simp, grind =]
theorem wedgeInclBasedMap_apply {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (x₀ : ∀ i, X i) (i : ι) (x : X i) :
    (wedgeInclBasedMap x₀ i).1 x = WedgeSum.incl x₀ i x := by rw [wedgeInclBasedMap]

/-- Universal wedge-fold pointed map `⋁_i f_i : (WedgeSum x₀, base) → (Y, y₀)` assembled from a
family of pointed maps `f : ∀ i, BasedMap (X i) Y (x₀ i) y₀`. -/
def wedgeFoldBasedMap {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {Y : Type*} [TopologicalSpace Y] {x₀ : ∀ i, X i} {y₀ : Y}
    (f : ∀ i, BasedMap (X i) Y (x₀ i) y₀) : BasedMap (WedgeSum x₀) Y (WedgeSum.base x₀) y₀ :=
  ⟨WedgeSum.lift (fun i ↦ (f i).1) y₀ (fun i ↦ (f i).2), WedgeSum.lift_base _ _ _⟩

@[simp, grind =]
theorem wedgeFoldBasedMap_incl {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {Y : Type*} [TopologicalSpace Y] {x₀ : ∀ i, X i} {y₀ : Y}
    (f : ∀ i, BasedMap (X i) Y (x₀ i) y₀) (i : ι) (z : X i) :
    (wedgeFoldBasedMap f).1 (WedgeSum.incl x₀ i z) = (f i).1 z := by
  rw [wedgeFoldBasedMap]; exact WedgeSum.lift_incl _ _ _ i z

@[simp, grind =]
theorem wedgeFoldBasedMap_base {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {Y : Type*} [TopologicalSpace Y] {x₀ : ∀ i, X i} {y₀ : Y}
    (f : ∀ i, BasedMap (X i) Y (x₀ i) y₀) :
    (wedgeFoldBasedMap f).1 (WedgeSum.base x₀) = y₀ := by
  rw [wedgeFoldBasedMap]; exact WedgeSum.lift_base _ _ _

@[simp, grind =]
theorem compBasedMap_wedgeFoldBasedMap_incl {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {Y : Type*} [TopologicalSpace Y] {x₀ : ∀ i, X i} {y₀ : Y}
    (f : ∀ i, BasedMap (X i) Y (x₀ i) y₀) (i : ι) :
    compBasedMap (wedgeFoldBasedMap f) (wedgeInclBasedMap x₀ i) = f i := by
  apply Subtype.ext; ext z; simp

end WedgeIndexed

section BinaryWedge
universe u v
variable {X : Bool → Type u} [∀ b, TopologicalSpace (X b)] {x₀ : ∀ b : Bool, X b}
variable {Y : Type v} [TopologicalSpace Y] {y₀ : Y}

/-- Binary wedge join `a ∨̲̅ b : BasedMap (WedgeSum x₀) Y (WedgeSum.base x₀) y₀` of two pointed maps
`a : BasedMap (X false) Y (x₀ false) y₀` and `b : BasedMap (X true) Y (x₀ true) y₀`. -/
def wedgeBasedMap (a : BasedMap (X false) Y (x₀ false) y₀)
    (b : BasedMap (X true) Y (x₀ true) y₀) :
    BasedMap (WedgeSum x₀) Y (WedgeSum.base x₀) y₀ :=
  wedgeFoldBasedMap (fun i ↦ Bool.rec a b i)

/-- Definitional unfolding of `wedgeBasedMap`. -/
theorem wedgeBasedMap_def (a : BasedMap (X false) Y (x₀ false) y₀)
    (b : BasedMap (X true) Y (x₀ true) y₀) :
    (wedgeBasedMap a b).1 =
      WedgeSum.lift (fun i ↦ (Bool.rec (motive := fun i ↦ BasedMap (X i) Y (x₀ i) y₀) a b i).1)
        y₀ (fun i ↦ (Bool.rec (motive := fun i ↦ BasedMap (X i) Y (x₀ i) y₀) a b i).2) := by
  rw [wedgeBasedMap, wedgeFoldBasedMap]

@[simp, grind =]
theorem wedgeBasedMap_incl_false (a : BasedMap (X false) Y (x₀ false) y₀)
    (b : BasedMap (X true) Y (x₀ true) y₀) (z : X false) :
    (wedgeBasedMap a b).1 (WedgeSum.incl x₀ false z) = a.1 z := by
  rw [wedgeBasedMap, wedgeFoldBasedMap_incl]

@[simp, grind =]
theorem wedgeBasedMap_incl_true (a : BasedMap (X false) Y (x₀ false) y₀)
    (b : BasedMap (X true) Y (x₀ true) y₀) (z : X true) :
    (wedgeBasedMap a b).1 (WedgeSum.incl x₀ true z) = b.1 z := by
  rw [wedgeBasedMap, wedgeFoldBasedMap_incl]

@[simp, grind =]
theorem wedgeBasedMap_base (a : BasedMap (X false) Y (x₀ false) y₀)
    (b : BasedMap (X true) Y (x₀ true) y₀) :
    (wedgeBasedMap a b).1 (WedgeSum.base x₀) = y₀ := by
  rw [wedgeBasedMap, wedgeFoldBasedMap_base]

@[simp, grind =]
theorem wedgeBasedMap_const :
    wedgeBasedMap (constBasedMap (X false) Y (x₀ false) y₀)
      (constBasedMap (X true) Y (x₀ true) y₀) =
      constBasedMap (WedgeSum x₀) Y (WedgeSum.base x₀) y₀ := by
  apply Subtype.ext
  refine WedgeSum.hom_ext (by simp) fun i ↦ ?_
  ext z; cases i <;> simp

/-- Pointed homotopy compatibility of `wedgeBasedMap`: if `a₁ ~ a₂ rel {x₀ false}` and
`b₁ ~ b₂ rel {x₀ true}`, then `a₁ ∨̲̅ b₁ ~ a₂ ∨̲̅ b₂ rel {WedgeSum.base x₀}`. -/
theorem homotopicRel_wedgeBasedMap {a₁ a₂ : BasedMap (X false) Y (x₀ false) y₀}
    {b₁ b₂ : BasedMap (X true) Y (x₀ true) y₀}
    (ha : a₁.1.HomotopicRel a₂.1 {x₀ false})
    (hb : b₁.1.HomotopicRel b₂.1 {x₀ true}) :
    (wedgeBasedMap a₁ b₁).1.HomotopicRel (wedgeBasedMap a₂ b₂).1 {WedgeSum.base x₀} := by
  obtain ⟨Ha⟩ := ha; obtain ⟨Hb⟩ := hb
  let f : ∀ i : Bool, C(unitInterval × X i, Y) := fun i ↦
    Bool.rec Ha.toContinuousMap Hb.toContinuousMap i
  have hf : ∀ (i : Bool) (t : unitInterval), f i (t, x₀ i) = ContinuousMap.const _ y₀ t := by
    rintro (_ | _) t
    · change Ha (t, x₀ false) = y₀; rw [Ha.eq_fst t (mem_singleton (x₀ false)), a₁.2]
    · change Hb (t, x₀ true) = y₀; rw [Hb.eq_fst t (mem_singleton (x₀ true)), b₁.2]
  refine ⟨{
    toContinuousMap := WedgeSum.liftProd (x := x₀) f (ContinuousMap.const _ y₀) hf
    map_zero_left w := by
      change WedgeSum.liftProd f _ hf (0, w) = (wedgeBasedMap a₁ b₁).1 w
      induction w using WedgeSum.ind with
      | base => rw [WedgeSum.liftProd_base, ContinuousMap.const_apply, wedgeBasedMap_base]
      | incl i z =>
        cases i <;> [rw [WedgeSum.liftProd_incl, wedgeBasedMap_incl_false];
          rw [WedgeSum.liftProd_incl, wedgeBasedMap_incl_true]]
        · exact Ha.apply_zero z
        · exact Hb.apply_zero z
    map_one_left w := by
      change WedgeSum.liftProd f _ hf (1, w) = (wedgeBasedMap a₂ b₂).1 w
      induction w using WedgeSum.ind with
      | base => rw [WedgeSum.liftProd_base, ContinuousMap.const_apply, wedgeBasedMap_base]
      | incl i z =>
        cases i <;> [rw [WedgeSum.liftProd_incl, wedgeBasedMap_incl_false];
          rw [WedgeSum.liftProd_incl, wedgeBasedMap_incl_true]]
        · exact Ha.apply_one z
        · exact Hb.apply_one z
    prop' t w hw := by
      rw [mem_singleton_iff.mp hw]
      change WedgeSum.liftProd f _ hf (t, WedgeSum.base x₀) = _
      rw [WedgeSum.liftProd_base, ContinuousMap.const_apply, wedgeBasedMap_base] }⟩

/-- `ℤ`-bilinear map joining ensembles `A` on `X false` and `B` on `X true` into an ensemble on
`WedgeSum x₀`. -/
def wedgeEnsembleBilin :
    Ensemble (X false) Y (x₀ false) y₀ →ₗ[ℤ]
      Ensemble (X true) Y (x₀ true) y₀ →ₗ[ℤ]
        Ensemble (WedgeSum x₀) Y (WedgeSum.base x₀) y₀ :=
  Finsupp.lsum ℤ fun a ↦
    { toFun := fun n ↦ n • (Finsupp.lsum ℤ fun b ↦
        { toFun := fun m ↦ (m : ℤ) • singleMap (wedgeBasedMap a b)
          map_add' := fun m₁ m₂ ↦ add_smul m₁ m₂ _
          map_smul' := fun c m ↦ by simp [mul_smul] })
      map_add' := fun n₁ n₂ ↦ add_smul n₁ n₂ _
      map_smul' := fun c n ↦ by simp [mul_smul] }

@[simp, grind =]
theorem wedgeEnsembleBilin_singleMap
    (a : BasedMap (X false) Y (x₀ false) y₀) (b : BasedMap (X true) Y (x₀ true) y₀) :
    wedgeEnsembleBilin (singleMap a) (singleMap b) = singleMap (wedgeBasedMap a b) := by
  simp [wedgeEnsembleBilin, singleMap]

@[simp, grind =]
theorem wedgeEnsembleBilin_single
    (a : BasedMap (X false) Y (x₀ false) y₀) (n : ℤ)
    (b : BasedMap (X true) Y (x₀ true) y₀) (m : ℤ) :
    wedgeEnsembleBilin (Finsupp.single a n) (Finsupp.single b m) =
      (n * m) • singleMap (wedgeBasedMap a b) := by
  simp [wedgeEnsembleBilin, mul_smul]

theorem wedgeEnsembleBilin_singleMap_left
    (a : BasedMap (X false) Y (x₀ false) y₀) (B : Ensemble (X true) Y (x₀ true) y₀) :
    wedgeEnsembleBilin (singleMap a) B = Finsupp.mapDomain (fun b ↦ wedgeBasedMap a b) B := by
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add B₁ B₂ h₁ h₂ => rw [map_add, h₁, h₂, Finsupp.mapDomain_add]
  | single b m =>
    rw [singleMap_def, wedgeEnsembleBilin_single, one_mul, Finsupp.mapDomain_single,
      singleMap_def, Finsupp.smul_single_one]

theorem wedgeEnsembleBilin_singleMap_right
    (A : Ensemble (X false) Y (x₀ false) y₀) (b : BasedMap (X true) Y (x₀ true) y₀) :
    wedgeEnsembleBilin A (singleMap b) = Finsupp.mapDomain (fun a ↦ wedgeBasedMap a b) A := by
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add A₁ A₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, Finsupp.mapDomain_add]
  | single a n =>
    rw [singleMap_def, wedgeEnsembleBilin_single, mul_one, Finsupp.mapDomain_single,
      singleMap_def, Finsupp.smul_single_one]

/-- Every map in the support of `wedgeEnsembleBilin A B` has the form `wedgeBasedMap a b` for some
`a ∈ A.support` and `b ∈ B.support`. -/
theorem mem_support_wedgeEnsembleBilin
    {A : Ensemble (X false) Y (x₀ false) y₀} {B : Ensemble (X true) Y (x₀ true) y₀}
    {c : BasedMap (WedgeSum x₀) Y (WedgeSum.base x₀) y₀}
    (hc : c ∈ (wedgeEnsembleBilin A B).support) :
    ∃ a ∈ A.support, ∃ b ∈ B.support, wedgeBasedMap a b = c := by
  classical
  have hne : Finsupp.applyAddHom c (wedgeEnsembleBilin A B) ≠ 0 :=
    Finsupp.mem_support_iff.mp hc
  have hsum : wedgeEnsembleBilin A B =
      ∑ a ∈ A.support, ∑ b ∈ B.support, (A a * B b) • singleMap (wedgeBasedMap a b) := by
    have hA : A = ∑ a ∈ A.support, Finsupp.single a (A a) := A.sum_single.symm
    have hB : B = ∑ b ∈ B.support, Finsupp.single b (B b) := B.sum_single.symm
    conv_lhs => rw [hA]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_lhs => rw [hB]
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ wedgeEnsembleBilin_single a (A a) b (B b)
  rw [hsum, map_sum] at hne
  rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨a, ha, hne_a⟩
  rw [map_sum] at hne_a
  rcases Finset.exists_ne_zero_of_sum_ne_zero hne_a with ⟨b, hb, hne_b⟩
  have hmem : c ∈ (singleMap (wedgeBasedMap a b)).support :=
    Finsupp.support_smul (Finsupp.mem_support_iff.mpr hne_b)
  rw [support_singleMap, Finset.mem_singleton] at hmem
  exact ⟨a, ha, b, hb, hmem.symm⟩

/-- Tensor product homomorphism `(∨̲̅) : ⟨Y^{X₁}⟩ ⊗ ⟨Y^{X₂}⟩ →+ ⟨Y^{X₁ ∨ X₂}⟩` sending
`\`a\' ⊗ \`b\'` to `\`a ∨̲̅ b\'`. -/
def wedgeEnsembleTensorHom :
    (Ensemble (X false) Y (x₀ false) y₀ ⊗[ℤ] Ensemble (X true) Y (x₀ true) y₀) →+
      Ensemble (WedgeSum x₀) Y (WedgeSum.base x₀) y₀ :=
  (TensorProduct.lift wedgeEnsembleBilin).toAddMonoidHom

/-- Definitional unfolding of `wedgeEnsembleTensorHom`. -/
theorem wedgeEnsembleTensorHom_def :
    (wedgeEnsembleTensorHom (x₀ := x₀) (Y := Y) (y₀ := y₀)) =
      (TensorProduct.lift wedgeEnsembleBilin).toAddMonoidHom := by rw [wedgeEnsembleTensorHom]

@[simp, grind =]
theorem wedgeEnsembleTensorHom_tmul
    (A : Ensemble (X false) Y (x₀ false) y₀) (B : Ensemble (X true) Y (x₀ true) y₀) :
    wedgeEnsembleTensorHom (A ⊗ₜ[ℤ] B) = wedgeEnsembleBilin A B := by
  rw [wedgeEnsembleTensorHom]; rfl

@[grind =]
theorem wedgeEnsembleTensorHom_singleMap_tmul
    (a : BasedMap (X false) Y (x₀ false) y₀) (b : BasedMap (X true) Y (x₀ true) y₀) :
    wedgeEnsembleTensorHom (singleMap a ⊗ₜ[ℤ] singleMap b) = singleMap (wedgeBasedMap a b) := by
  rw [wedgeEnsembleTensorHom_tmul, wedgeEnsembleBilin_singleMap]

private lemma restrictBasedMap_wedgeBasedMap_eq_iff
    {T : Set (WedgeSum x₀)} (hbase : WedgeSum.base x₀ ∈ T)
    (h₀ : x₀ false ∈ WedgeSum.incl x₀ false ⁻¹' T)
    (h₁ : x₀ true ∈ WedgeSum.incl x₀ true ⁻¹' T)
    {a a' : BasedMap (X false) Y (x₀ false) y₀} {b b' : BasedMap (X true) Y (x₀ true) y₀} :
    restrictBasedMap hbase (wedgeBasedMap a b) =
        restrictBasedMap hbase (wedgeBasedMap a' b') ↔
      restrictBasedMap h₀ a = restrictBasedMap h₀ a' ∧
        restrictBasedMap h₁ b = restrictBasedMap h₁ b' := by
  simp only [restrictBasedMap_eq_iff, mem_preimage]
  refine ⟨fun h ↦ ⟨fun z hz ↦ by simpa using h (WedgeSum.incl x₀ false z) hz,
    fun z hz ↦ by simpa using h (WedgeSum.incl x₀ true z) hz⟩, ?_⟩
  rintro ⟨ha, hb⟩ w hw
  induction w using WedgeSum.ind with
  | base => simp
  | incl i z => cases i <;> [simpa using ha z hw; simpa using hb z hw]

private lemma restrictEnsemble_mapDomain_eq_zero {α : Type*}
    {T : Set (WedgeSum x₀)} (hbase : WedgeSum.base x₀ ∈ T)
    (g : α → BasedMap (WedgeSum x₀) Y (WedgeSum.base x₀) y₀) (F : α →₀ ℤ)
    (hvanish : ∀ a₀ ∈ F.support,
      F.sum (fun a n ↦
        Finsupp.single (restrictBasedMap hbase (g a)) n (restrictBasedMap hbase (g a₀))) = 0) :
    restrictEnsemble hbase (Finsupp.mapDomain g F) = 0 := by
  classical
  rw [restrictEnsemble_def, ← Finsupp.mapDomain_comp]
  ext c; rw [Finsupp.zero_apply, Finsupp.mapDomain_apply, Finsupp.sum]
  by_cases hc : ∃ a₀ ∈ F.support, restrictBasedMap hbase (g a₀) = c
  · rcases hc with ⟨a₀, ha₀, rfl⟩; exact hvanish a₀ ha₀
  · push Not at hc
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Function.comp_apply, Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun heq ↦ absurd heq (hc a ha)

private lemma restrictEnsemble_wedgeEnsembleBilin_eq_zero_left
    {T : Set (WedgeSum x₀)} (hbase : WedgeSum.base x₀ ∈ T)
    (h₀ : x₀ false ∈ WedgeSum.incl x₀ false ⁻¹' T)
    (A : Ensemble (X false) Y (x₀ false) y₀) (B : Ensemble (X true) Y (x₀ true) y₀)
    (hA : restrictEnsemble h₀ A = 0) :
    restrictEnsemble hbase (wedgeEnsembleBilin A B) = 0 := by
  classical
  induction B using Finsupp.induction_linear with
  | zero => simp
  | add B₁ B₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  | single b m =>
    rw [show Finsupp.single b m = m • singleMap b by rw [singleMap_def, Finsupp.smul_single_one],
      map_smul, map_zsmul, wedgeEnsembleBilin_singleMap_right]
    suffices h0 : restrictEnsemble hbase (Finsupp.mapDomain (fun a ↦ wedgeBasedMap a b) A) = 0 by
      rw [h0, smul_zero]
    refine restrictEnsemble_mapDomain_eq_zero hbase _ A fun a₀ _ ↦ ?_
    have h₁ : x₀ true ∈ WedgeSum.incl x₀ true ⁻¹' T := by
      change WedgeSum.incl x₀ true (x₀ true) ∈ T; simpa using hbase
    have hA₀ : restrictEnsemble h₀ A (restrictBasedMap h₀ a₀) = 0 := by rw [hA, Finsupp.zero_apply]
    rw [restrictEnsemble_def, Finsupp.mapDomain_apply] at hA₀; rw [← hA₀, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr
      ((restrictBasedMap_wedgeBasedMap_eq_iff hbase h₀ h₁).trans (and_iff_left rfl)) rfl rfl

private lemma restrictEnsemble_wedgeEnsembleBilin_eq_zero_right
    {T : Set (WedgeSum x₀)} (hbase : WedgeSum.base x₀ ∈ T)
    (h₁ : x₀ true ∈ WedgeSum.incl x₀ true ⁻¹' T)
    (A : Ensemble (X false) Y (x₀ false) y₀) (B : Ensemble (X true) Y (x₀ true) y₀)
    (hB : restrictEnsemble h₁ B = 0) :
    restrictEnsemble hbase (wedgeEnsembleBilin A B) = 0 := by
  classical
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add A₁ A₂ hA₁ hA₂ => rw [map_add, LinearMap.add_apply, map_add, hA₁, hA₂, add_zero]
  | single a n =>
    rw [show Finsupp.single a n = n • singleMap a by rw [singleMap_def, Finsupp.smul_single_one],
      map_smul, LinearMap.smul_apply, map_zsmul, wedgeEnsembleBilin_singleMap_left]
    suffices h0 : restrictEnsemble hbase (Finsupp.mapDomain (fun b ↦ wedgeBasedMap a b) B) = 0 by
      rw [h0, smul_zero]
    refine restrictEnsemble_mapDomain_eq_zero hbase _ B fun b₀ _ ↦ ?_
    have h₀ : x₀ false ∈ WedgeSum.incl x₀ false ⁻¹' T := by
      change WedgeSum.incl x₀ false (x₀ false) ∈ T; simpa using hbase
    have hB₀ : restrictEnsemble h₁ B (restrictBasedMap h₁ b₀) = 0 := by rw [hB, Finsupp.zero_apply]
    rw [restrictEnsemble_def, Finsupp.mapDomain_apply] at hB₀; rw [← hB₀, Finsupp.sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr
      ((restrictBasedMap_wedgeBasedMap_eq_iff hbase h₀ h₁).trans (and_iff_right rfl)) rfl rfl

private lemma wedge_summand_preimage_diff
    (b : Bool) {S : Set (WedgeSum x₀)} (hS : (S \ {WedgeSum.base x₀}).Finite) :
    let Sb := WedgeSum.incl x₀ b ⁻¹' S
    WedgeSum.incl x₀ b '' (Sb \ {x₀ b}) ⊆ S \ {WedgeSum.base x₀} ∧ (Sb \ {x₀ b}).Finite := by
  intro Sb
  have himg : WedgeSum.incl x₀ b '' (Sb \ {x₀ b}) ⊆ S \ {WedgeSum.base x₀} := by
    rintro _ ⟨z, ⟨hzS, hzne⟩, rfl⟩
    exact ⟨hzS, by simpa [WedgeSum.incl_eq_base_iff] using hzne⟩
  exact ⟨himg, (hS.subset himg).of_finite_image (WedgeSum.incl_injective (x := x₀) b).injOn⟩

/-- Multiplicativity of the coherence filtration under binary wedge sums of ensembles:
if `A ∈ ⟨Y^{X₁}⟩^{(p)}` and `B ∈ ⟨Y^{X₂}⟩^{(q)}`, then
`wedgeEnsembleBilin A B ∈ ⟨Y^{X₁ ∨ X₂}⟩^{(p + q)}`. -/
theorem wedgeEnsembleBilin_mem_coherentSubgroup {p q : ℕ}
    {A : Ensemble (X false) Y (x₀ false) y₀} {B : Ensemble (X true) Y (x₀ true) y₀}
    (hA : A ∈ coherentSubgroup p (X false) Y (x₀ false) y₀)
    (hB : B ∈ coherentSubgroup q (X true) Y (x₀ true) y₀) :
    wedgeEnsembleBilin A B ∈
      coherentSubgroup (p + q) (WedgeSum x₀) Y (WedgeSum.base x₀) y₀ := by
  rcases p with _ | p
  · rw [zero_add]
    rcases q with _ | q
    · exact mem_coherentSubgroup_zero _
    · rw [mem_coherentSubgroup_succ_iff] at hB ⊢
      intro T
      have h₁ : x₀ true ∈ WedgeSum.incl x₀ true ⁻¹' T.carrier := by
        change WedgeSum.incl x₀ true (x₀ true) ∈ T.carrier
        rw [WedgeSum.incl_apply_self]; exact T.mem_base
      rcases wedge_summand_preimage_diff true T.finite_diff with ⟨himg₁, hfin₁⟩
      have hcard₁ : ((WedgeSum.incl x₀ true ⁻¹' T.carrier) \ {x₀ true}).ncard ≤ q := by
        rw [← ncard_image_of_injective _ (WedgeSum.incl_injective (x := x₀) true)]
        exact (ncard_le_ncard himg₁ T.finite_diff).trans T.ncard_diff_le
      exact restrictEnsemble_wedgeEnsembleBilin_eq_zero_right T.mem_base h₁ A B
        (hB ⟨_, h₁, hfin₁, hcard₁⟩)
  · rcases q with _ | q
    · rw [add_zero, mem_coherentSubgroup_succ_iff]
      rw [mem_coherentSubgroup_succ_iff] at hA
      intro T
      have h₀ : x₀ false ∈ WedgeSum.incl x₀ false ⁻¹' T.carrier := by
        change WedgeSum.incl x₀ false (x₀ false) ∈ T.carrier
        rw [WedgeSum.incl_apply_self]; exact T.mem_base
      rcases wedge_summand_preimage_diff false T.finite_diff with ⟨himg₀, hfin₀⟩
      have hcard₀ : ((WedgeSum.incl x₀ false ⁻¹' T.carrier) \ {x₀ false}).ncard ≤ p := by
        rw [← ncard_image_of_injective _ (WedgeSum.incl_injective (x := x₀) false)]
        exact (ncard_le_ncard himg₀ T.finite_diff).trans T.ncard_diff_le
      exact restrictEnsemble_wedgeEnsembleBilin_eq_zero_left T.mem_base h₀ A B
        (hA ⟨_, h₀, hfin₀, hcard₀⟩)
    · rw [show p + 1 + (q + 1) = (p + q + 1) + 1 by omega, mem_coherentSubgroup_succ_iff]
      rw [mem_coherentSubgroup_succ_iff] at hA hB
      intro T
      have h₀ : x₀ false ∈ WedgeSum.incl x₀ false ⁻¹' T.carrier := by
        change WedgeSum.incl x₀ false (x₀ false) ∈ T.carrier
        rw [WedgeSum.incl_apply_self]; exact T.mem_base
      have h₁ : x₀ true ∈ WedgeSum.incl x₀ true ⁻¹' T.carrier := by
        change WedgeSum.incl x₀ true (x₀ true) ∈ T.carrier
        rw [WedgeSum.incl_apply_self]; exact T.mem_base
      rcases wedge_summand_preimage_diff false T.finite_diff with ⟨himg₀, hfin₀⟩
      rcases wedge_summand_preimage_diff true T.finite_diff with ⟨himg₁, hfin₁⟩
      have hdisj : Disjoint
          (WedgeSum.incl x₀ false '' ((WedgeSum.incl x₀ false ⁻¹' T.carrier) \ {x₀ false}))
          (WedgeSum.incl x₀ true '' ((WedgeSum.incl x₀ true ⁻¹' T.carrier) \ {x₀ true})) := by
        rw [Set.disjoint_left]
        rintro _ ⟨z₀, ⟨_, hz₀⟩, rfl⟩ ⟨_, ⟨_, _⟩, heq⟩
        rcases WedgeSum.incl_eq_incl_iff.mp heq with ⟨_, hfalse⟩ | hsig
        · exact hz₀ hfalse
        · exact Bool.noConfusion (Sigma.mk.inj hsig).1
      have hsum : ((WedgeSum.incl x₀ false ⁻¹' T.carrier) \ {x₀ false}).ncard +
          ((WedgeSum.incl x₀ true ⁻¹' T.carrier) \ {x₀ true}).ncard ≤ p + q + 1 := by
        rw [← ncard_image_of_injective _ (WedgeSum.incl_injective (x := x₀) false),
          ← ncard_image_of_injective _ (WedgeSum.incl_injective (x := x₀) true),
          ← ncard_union_eq hdisj (hfin₀.image _) (hfin₁.image _)]
        exact (ncard_le_ncard (union_subset himg₀ himg₁) T.finite_diff).trans T.ncard_diff_le
      rcases (by omega :
          ((WedgeSum.incl x₀ false ⁻¹' T.carrier) \ {x₀ false}).ncard ≤ p ∨
            ((WedgeSum.incl x₀ true ⁻¹' T.carrier) \ {x₀ true}).ncard ≤ q) with hp | hq
      · exact restrictEnsemble_wedgeEnsembleBilin_eq_zero_left T.mem_base h₀ A B
          (hA ⟨_, h₀, hfin₀, hp⟩)
      · exact restrictEnsemble_wedgeEnsembleBilin_eq_zero_right T.mem_base h₁ A B
          (hB ⟨_, h₁, hfin₁, hq⟩)

/-- Tensor-product multiplicativity of the coherence filtration: `(∨̲̅)` maps the image in
`⟨Y^{X₁}⟩ ⊗ ⟨Y^{X₂}⟩` of `⟨Y^{X₁}⟩^{(p)} ⊗ ⟨Y^{X₂}⟩^{(q)}` into `⟨Y^{X₁ ∨ X₂}⟩^{(p + q)}`. -/
theorem wedgeEnsembleTensorHom_mem_coherentSubgroup {p q : ℕ}
    {t : Ensemble (X false) Y (x₀ false) y₀ ⊗[ℤ] Ensemble (X true) Y (x₀ true) y₀}
    (ht : t ∈ Submodule.map₂ (TensorProduct.mk ℤ _ _)
      (coherentSubgroup p (X false) Y (x₀ false) y₀).toIntSubmodule
      (coherentSubgroup q (X true) Y (x₀ true) y₀).toIntSubmodule) :
    wedgeEnsembleTensorHom t ∈
      coherentSubgroup (p + q) (WedgeSum x₀) Y (WedgeSum.base x₀) y₀ := by
  have hle : Submodule.map₂ (TensorProduct.mk ℤ _ _)
      (coherentSubgroup p (X false) Y (x₀ false) y₀).toIntSubmodule
      (coherentSubgroup q (X true) Y (x₀ true) y₀).toIntSubmodule ≤
      ((coherentSubgroup (p + q) (WedgeSum x₀) Y (WedgeSum.base x₀) y₀).toIntSubmodule).comap
        (TensorProduct.lift wedgeEnsembleBilin) :=
    Submodule.map₂_le.mpr fun A hA B hB ↦ wedgeEnsembleBilin_mem_coherentSubgroup hA hB
  exact hle ht

end BinaryWedge

section BinaryWedgePair
universe u v
variable {X₁ X₂ : Type u} [TopologicalSpace X₁] [TopologicalSpace X₂] {x₁ : X₁} {x₂ : X₂}
variable {Y : Type v} [TopologicalSpace Y] {y₀ : Y}

/-- Explicit binary specialization `X₁ ∨ X₂` of `WedgeSum` for two pointed spaces `(X₁, x₁)` and
`(X₂, x₂)` in `Type u`. -/
@[expose]
def BinaryWedgeFamily (X₁ X₂ : Type u) : Bool → Type u := Bool.rec X₁ X₂

/-- `TopologicalSpace` instance on each summand of `BinaryWedgeFamily X₁ X₂`. -/
scoped instance instTopologicalSpaceBinaryWedgeFamily (b : Bool) :
    TopologicalSpace (BinaryWedgeFamily X₁ X₂ b) :=
  Bool.rec ‹TopologicalSpace X₁› ‹TopologicalSpace X₂› b

/-- Basepoint family on `BinaryWedgeFamily X₁ X₂`. -/
abbrev binaryWedgeBase (x₁ : X₁) (x₂ : X₂) : ∀ b : Bool, BinaryWedgeFamily X₁ X₂ b :=
  fun b ↦ Bool.rec x₁ x₂ b

/-- Binary wedge join `a ∨̲̅ b` specialized explicitly to two pointed spaces `(X₁, x₁)` and
`(X₂, x₂)`. -/
def wedgeBasedMapBin (a : BasedMap X₁ Y x₁ y₀) (b : BasedMap X₂ Y x₂ y₀) :
    BasedMap (WedgeSum (binaryWedgeBase x₁ x₂)) Y (WedgeSum.base _) y₀ :=
  wedgeBasedMap (X := BinaryWedgeFamily X₁ X₂) (x₀ := binaryWedgeBase x₁ x₂) a b

/-- Tensor product homomorphism `(∨̲̅) : ⟨Y^{X₁}⟩ ⊗ ⟨Y^{X₂}⟩ →+ ⟨Y^{X₁ ∨ X₂}⟩` for two explicit
pointed spaces `(X₁, x₁)` and `(X₂, x₂)`. -/
def wedgeEnsembleTensorHomBin :
    (Ensemble X₁ Y x₁ y₀ ⊗[ℤ] Ensemble X₂ Y x₂ y₀) →+
      Ensemble (WedgeSum (binaryWedgeBase x₁ x₂)) Y (WedgeSum.base _) y₀ :=
  wedgeEnsembleTensorHom (X := BinaryWedgeFamily X₁ X₂) (x₀ := binaryWedgeBase x₁ x₂)

@[simp, grind =]
theorem wedgeEnsembleTensorHomBin_singleMap_tmul
    (a : BasedMap X₁ Y x₁ y₀) (b : BasedMap X₂ Y x₂ y₀) :
    wedgeEnsembleTensorHomBin (singleMap a ⊗ₜ[ℤ] singleMap b) =
      singleMap (wedgeBasedMapBin a b) :=
  wedgeEnsembleTensorHom_singleMap_tmul
    (X := BinaryWedgeFamily X₁ X₂) (x₀ := binaryWedgeBase x₁ x₂) a b

/-- Binary specialization of coherence-filtration multiplicativity on `(X₁, x₁)` and `(X₂, x₂)`. -/
theorem wedgeEnsembleTensorHomBin_mem_coherentSubgroup {p q : ℕ}
    {t : Ensemble X₁ Y x₁ y₀ ⊗[ℤ] Ensemble X₂ Y x₂ y₀}
    (ht : t ∈ Submodule.map₂ (TensorProduct.mk ℤ _ _)
      (coherentSubgroup p X₁ Y x₁ y₀).toIntSubmodule
      (coherentSubgroup q X₂ Y x₂ y₀).toIntSubmodule) :
    wedgeEnsembleTensorHomBin t ∈
      coherentSubgroup (p + q) (WedgeSum (binaryWedgeBase x₁ x₂)) Y (WedgeSum.base _) y₀ :=
  wedgeEnsembleTensorHom_mem_coherentSubgroup
    (X := BinaryWedgeFamily X₁ X₂) (x₀ := binaryWedgeBase x₁ x₂) ht

end BinaryWedgePair

/-! ### 5. Alternating wedge-cube coherence (`\cite[Lemma 3.1]{sim}`, used in §12) -/

section AlternatingWedgeCube
universe u
variable {r : ℕ} {X : Fin (r + 1) → Type u} [∀ k, TopologicalSpace (X k)]

/-- Summand-selection collapse map `Λ_d : WedgeSum x₀ → WedgeSum x₀` for `d : Fin n → Bool`,
acting as `WedgeSum.incl x₀ k` on summand `k` when `d k = true` and collapsing summand `k` to
`WedgeSum.base x₀` when `d k = false`. -/
def wedgeCubeProj {n : ℕ} {X : Fin n → Type u} [∀ k, TopologicalSpace (X k)]
    (x₀ : ∀ k, X k) (d : Fin n → Bool) :
    BasedMap (WedgeSum x₀) (WedgeSum x₀) (WedgeSum.base x₀) (WedgeSum.base x₀) :=
  wedgeFoldBasedMap fun k ↦
    if d k = true then wedgeInclBasedMap x₀ k
    else constBasedMap (X k) (WedgeSum x₀) (x₀ k) (WedgeSum.base x₀)

@[simp, grind =]
theorem wedgeCubeProj_incl {n : ℕ} {X : Fin n → Type u} [∀ k, TopologicalSpace (X k)]
    (x₀ : ∀ k, X k) (d : Fin n → Bool) (k : Fin n) (z : X k) :
    (wedgeCubeProj x₀ d).1 (WedgeSum.incl x₀ k z) =
      if d k = true then WedgeSum.incl x₀ k z else WedgeSum.base x₀ := by
  rw [wedgeCubeProj, wedgeFoldBasedMap_incl]; split_ifs <;> simp

@[simp, grind =]
theorem wedgeCubeProj_base {n : ℕ} {X : Fin n → Type u} [∀ k, TopologicalSpace (X k)]
    (x₀ : ∀ k, X k) (d : Fin n → Bool) :
    (wedgeCubeProj x₀ d).1 (WedgeSum.base x₀) = WedgeSum.base x₀ := by
  rw [wedgeCubeProj, wedgeFoldBasedMap_base]

/-- Number `|d|` of `true` coordinates in `d : Fin n → Bool`. -/
def cubeWeight {n : ℕ} (d : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun k ↦ d k = true)).card

/-- Definitional unfolding of `cubeWeight`. -/
theorem cubeWeight_def {n : ℕ} (d : Fin n → Bool) :
    cubeWeight d = (Finset.univ.filter (fun k ↦ d k = true)).card := by rw [cubeWeight]

/-- Alternating `(r + 1)`-cube ensemble
`∑_{d : Fin (r + 1) → Bool} (-1)^{|d|} • \`q ∘ Λ_d ∘ p\'` in `Ensemble Z Y z₀ y₀`. -/
def alternatingWedgeCubeEnsemble {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {z₀ : Z} {y₀ : Y} (x₀ : ∀ k : Fin (r + 1), X k)
    (p : BasedMap Z (WedgeSum x₀) z₀ (WedgeSum.base x₀))
    (q : BasedMap (WedgeSum x₀) Y (WedgeSum.base x₀) y₀) : Ensemble Z Y z₀ y₀ :=
  ∑ d : Fin (r + 1) → Bool,
    (-1 : ℤ) ^ (Finset.univ.filter (fun k ↦ d k = true)).card •
      singleMap (compBasedMap q (compBasedMap (wedgeCubeProj x₀ d) p))

/-- Definitional unfolding of `alternatingWedgeCubeEnsemble`. -/
theorem alternatingWedgeCubeEnsemble_def {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {z₀ : Z} {y₀ : Y} (x₀ : ∀ k : Fin (r + 1), X k)
    (p : BasedMap Z (WedgeSum x₀) z₀ (WedgeSum.base x₀))
    (q : BasedMap (WedgeSum x₀) Y (WedgeSum.base x₀) y₀) :
    alternatingWedgeCubeEnsemble x₀ p q =
      ∑ d : Fin (r + 1) → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter (fun k ↦ d k = true)).card •
          singleMap (compBasedMap q (compBasedMap (wedgeCubeProj x₀ d) p)) := by
  rw [alternatingWedgeCubeEnsemble]

private lemma exists_unused_summand (x₀ : ∀ k : Fin (r + 1), X k)
    (T : FinPointedSet r (WedgeSum x₀) (WedgeSum.base x₀)) :
    ∃ k₀ : Fin (r + 1), ∀ z : X k₀, WedgeSum.incl x₀ k₀ z ∈ T → z = x₀ k₀ := by
  classical
  by_contra! h
  choose z hzT hzne using h
  let f : Fin (r + 1) → WedgeSum x₀ := fun k ↦ WedgeSum.incl x₀ k (z k)
  have hf_mem (k : Fin (r + 1)) : f k ∈ T.toFinsetDiff :=
    (FinPointedSet.mem_toFinsetDiff_iff T).mpr
      ⟨hzT k, by simpa [f, WedgeSum.incl_eq_base_iff] using hzne k⟩
  have hf_inj : Injective f := fun k₁ k₂ hk ↦
    (WedgeSum.incl_eq_incl_iff.mp hk).elim (fun ⟨hk₁, _⟩ ↦ (hzne k₁ hk₁).elim)
      (fun hsig ↦ (Sigma.mk.inj hsig).1)
  have hsub : Finset.univ.image f ⊆ T.toFinsetDiff := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩; exact hf_mem k
  have hcard1 : r + 1 ≤ T.toFinsetDiff.card := by
    calc r + 1 = (Finset.univ : Finset (Fin (r + 1))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ T.toFinsetDiff.card := Finset.card_le_card hsub
  exact Nat.not_succ_le_self r (hcard1.trans T.card_toFinsetDiff_le)

private lemma flip_cubeWeight_neg {n : ℕ} (k₀ : Fin n) (d : Fin n → Bool) :
    (-1 : ℤ) ^ (Finset.univ.filter (fun k ↦ Function.update d k₀ (!d k₀) k = true)).card =
      -((-1 : ℤ) ^ (Finset.univ.filter (fun k ↦ d k = true)).card) := by
  let S := Finset.univ.filter (fun k ↦ d k = true)
  let S' := Finset.univ.filter (fun k ↦ Function.update d k₀ (!d k₀) k = true)
  change (-1 : ℤ) ^ S'.card = -((-1 : ℤ) ^ S.card)
  cases hd : d k₀
  · have hk₀ : k₀ ∉ S := by simp [S, hd]
    have hS' : S' = insert k₀ S := by
      ext k; simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hk : k = k₀
      · subst hk; simp [hd]
      · rw [Function.update_of_ne hk]; simp [hk]
    rw [hS', Finset.card_insert_of_notMem hk₀, pow_succ]; ring
  · have hk₀ : k₀ ∈ S := by simp [S, hd]
    have hS' : S' = S.erase k₀ := by
      ext k; simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hk : k = k₀
      · subst hk; simp [hd]
      · rw [Function.update_of_ne hk]; simp [hk]
    rw [hS', (Finset.card_erase_add_one hk₀).symm, pow_succ]; ring

private lemma alternatingWedgeCube_id_mem_coherentSubgroup (x₀ : ∀ k : Fin (r + 1), X k) :
    (∑ d : Fin (r + 1) → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter (fun k ↦ d k = true)).card •
        singleMap (wedgeCubeProj x₀ d)) ∈
      coherentSubgroup (r + 1) (WedgeSum x₀) (WedgeSum x₀)
        (WedgeSum.base x₀) (WedgeSum.base x₀) := by
  rw [mem_coherentSubgroup_succ_iff]
  intro T
  rcases exists_unused_summand x₀ T with ⟨k₀, hk₀⟩
  rw [map_sum]
  let flip : (Fin (r + 1) → Bool) → (Fin (r + 1) → Bool) := fun d ↦ Function.update d k₀ (!d k₀)
  have hflip_inv (d : Fin (r + 1) → Bool) : flip (flip d) = d := by
    ext k
    by_cases hk : k = k₀
    · subst hk; simp [flip]
    · simp [flip, Function.update_of_ne hk]
  have hrestrict_eq (d : Fin (r + 1) → Bool) :
      restrictBasedMap T.mem_base (wedgeCubeProj x₀ (flip d)) =
        restrictBasedMap T.mem_base (wedgeCubeProj x₀ d) := by
    rw [restrictBasedMap_eq_iff]; intro w hw
    induction w using WedgeSum.ind with
    | base => simp
    | incl k z =>
      rw [wedgeCubeProj_incl, wedgeCubeProj_incl]
      by_cases hk : k = k₀
      · subst hk; rw [hk₀ z hw, WedgeSum.incl_apply_self]; split_ifs <;> rfl
      · simp [flip, Function.update_of_ne hk]
  let term : (Fin (r + 1) → Bool) →
      Ensemble T (WedgeSum x₀) ⟨WedgeSum.base x₀, T.mem_base⟩ (WedgeSum.base x₀) :=
    fun d ↦ restrictEnsemble T.mem_base
      ((-1 : ℤ) ^ (Finset.univ.filter (fun k ↦ d k = true)).card •
        singleMap (wedgeCubeProj x₀ d))
  change ∑ d : Fin (r + 1) → Bool, term d = 0
  have hterm_flip (d : Fin (r + 1) → Bool) : term (flip d) = -term d := by
    dsimp only [term]
    rw [map_zsmul, map_zsmul, restrictEnsemble_singleMap, restrictEnsemble_singleMap,
      hrestrict_eq d]
    have hw : (-1 : ℤ) ^ (Finset.univ.filter (fun k ↦ flip d k = true)).card =
        -((-1 : ℤ) ^ (Finset.univ.filter (fun k ↦ d k = true)).card) := flip_cubeWeight_neg k₀ d
    rw [hw, neg_smul]
  have hsum_eq : (∑ d : Fin (r + 1) → Bool, term d) =
      ∑ d ∈ Finset.univ.filter (fun d ↦ d k₀ = false), (term d + term (flip d)) := by
    rw [Finset.sum_add_distrib]
    have hpart : (Finset.univ : Finset (Fin (r + 1) → Bool)) =
        Finset.univ.filter (fun d ↦ d k₀ = false) ∪ Finset.univ.filter (fun d ↦ d k₀ = true) := by
      ext d; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      cases d k₀ <;> simp
    have hdisj : Disjoint (Finset.univ.filter (fun d : Fin (r + 1) → Bool ↦ d k₀ = false))
        (Finset.univ.filter (fun d : Fin (r + 1) → Bool ↦ d k₀ = true)) := by
      rw [Finset.disjoint_left]; intro d hd₀ hd₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₀ hd₁; rw [hd₀] at hd₁
      cases hd₁
    conv_lhs => rw [hpart, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_bij (fun d _ ↦ flip d) ?_ ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; simp [flip, hd]
    · intro d₁ _ d₂ _ h; have h' := congrArg flip h; rwa [hflip_inv, hflip_inv] at h'
    · intro d hd; refine ⟨flip d, ?_, hflip_inv d⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; simp [flip, hd]
    · intro d _; exact congrArg term (hflip_inv d).symm
  rw [hsum_eq]
  exact Finset.sum_eq_zero fun d _ ↦ by rw [hterm_flip d, add_neg_cancel]

/-- For any `(r + 1)`-fold wedge sum `W = WedgeSum x₀` and pointed maps `p : (Z, z₀) → (W, base)`
and `q : (W, base) → (Y, y₀)`, the alternating cube ensemble
`∑_{d : Fin (r + 1) → Bool} (-1)^{|d|} • \`q ∘ Λ_d ∘ p\'` belongs to
`coherentSubgroup (r + 1) Z Y z₀ y₀`. -/
theorem alternatingWedgeCube_mem_coherentSubgroup {Z Y : Type*}
    [TopologicalSpace Z] [TopologicalSpace Y] {z₀ : Z} {y₀ : Y}
    (x₀ : ∀ k : Fin (r + 1), X k)
    (p : BasedMap Z (WedgeSum x₀) z₀ (WedgeSum.base x₀))
    (q : BasedMap (WedgeSum x₀) Y (WedgeSum.base x₀) y₀) :
    (∑ d : Fin (r + 1) → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter (fun k ↦ d k = true)).card •
        singleMap (compBasedMap q (compBasedMap (wedgeCubeProj x₀ d) p))) ∈
      coherentSubgroup (r + 1) Z Y z₀ y₀ := by
  have hpq := postcompEnsemble_mem_coherentSubgroup q
    (precompEnsemble_mem_coherentSubgroup p (alternatingWedgeCube_id_mem_coherentSubgroup x₀))
  simpa only [map_sum, map_zsmul, precompEnsemble_singleMap, postcompEnsemble_singleMap] using hpq

/-- Equivalent bundled form of `alternatingWedgeCube_mem_coherentSubgroup` via
`alternatingWedgeCubeEnsemble`. -/
theorem alternatingWedgeCubeEnsemble_mem_coherentSubgroup {Z Y : Type*}
    [TopologicalSpace Z] [TopologicalSpace Y] {z₀ : Z} {y₀ : Y}
    (x₀ : ∀ k : Fin (r + 1), X k)
    (p : BasedMap Z (WedgeSum x₀) z₀ (WedgeSum.base x₀))
    (q : BasedMap (WedgeSum x₀) Y (WedgeSum.base x₀) y₀) :
    alternatingWedgeCubeEnsemble x₀ p q ∈ coherentSubgroup (r + 1) Z Y z₀ y₀ := by
  rw [alternatingWedgeCubeEnsemble_def]
  exact alternatingWedgeCube_mem_coherentSubgroup x₀ p q

end AlternatingWedgeCube

end Papers.arxiv_2406_02526

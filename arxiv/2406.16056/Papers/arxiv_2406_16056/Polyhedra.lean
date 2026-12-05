module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Laura Bussi, Vincenzo
   Ciancia, David Fernández-Duque, David Gabelaia, "Logics of polyhedral reachability",
   arXiv:2406.16056, https://arxiv.org/abs/2406.16056. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_16056.Semantics
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.Convex.Topology
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# Polyhedral Models, Kripke Companions, and Path Correspondence

This module formalizes geometric simplicial complexes in Euclidean space `ℝ^n`, relative interiors
of simplices, the simplicial partition lemma (`main.tex:276-278`), polyhedral models
(`PolyhedralModel`, `main.tex:340-343`), the Kripke companion `ℳ(𝒳)` and carrier map `ς : |K| → K`
(`main.tex:414-418`), the path-correspondence Lemma `lemmUDS` (`main.tex:428-452`) together with a
counterexample to its literal off-by-one wording, and the satisfaction equivalence
Lemma `lemmPoltoK` (`main.tex:456-459`).

## Main definitions

- `simplexRelInterior`: relative interior `σ°` of a simplex `σ`.
- `PolyhedralModel`: a finite simplicial complex `K` in `EuclideanSpace ℝ (Fin n)` equipped with a
  face-level propositional valuation.
- `PolyhedralModel.toTopModel`, `PolyhedralModel.Sat`, `PolyhedralModel.Valid`: topological
  semantics on the polyhedron `|K|`.
- `PolyhedralModel.kripkeCompanion` and `PolyhedralModel.faceMap`: the Kripke companion `ℳ(𝒳)` and
  carrier map `ς : |K| → K`.

## Main results

- `simplicial_partition`: every point of `|K|` belongs to the relative interior of a unique face.
- `PolyhedralModel.continuous_faceMap`: `ς : |K| → K` is continuous for the Alexandroff topology.
- `PolyhedralModel.traversedFaces_iff_exists_upDownPath`: sharp repaired Lemma `lemmUDS`
  (`main.tex:428-440`).
- `lemmUDS_literal_counterexample`: public counterexample showing the literal `{σ_1, ..., σ_n}`
  formulation in `main.tex:435-437` fails on the 1-simplex.
- `PolyhedralModel.sat_iff_kripkeCompanion`: Lemma `lemmPoltoK` (`main.tex:456-459`).
-/

public section

namespace Papers.arxiv_2406_16056

open Set Topology Filter

/-- Relative interior `σ°` of a simplex spanned by a finite set of vertices `s` in `ℝ^n`
(`main.tex:257-261`), defined canonically as the intrinsic interior of its convex hull. -/
noncomputable def simplexRelInterior {n : ℕ} (s : Finset (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  intrinsicInterior ℝ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n))))

/-- The relative interior of a simplex is contained in its convex hull. -/
theorem simplexRelInterior_subset_convexHull {n : ℕ} (s : Finset (EuclideanSpace ℝ (Fin n))) :
    simplexRelInterior s ⊆ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin n))) :=
  intrinsicInterior_subset

/-- Characterization of `simplexRelInterior` matching `main.tex:259`: affine combinations with all
barycentric weights in `(0, 1]` summing to `1`. -/
theorem mem_simplexRelInterior_iff {n : ℕ} {s : Finset (EuclideanSpace ℝ (Fin n))}
    (hind : AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ simplexRelInterior s ↔
      ∃ w : s → ℝ, (∀ i, w i ∈ Set.Ioc (0 : ℝ) 1) ∧ ∑ i, w i = 1 ∧
        Finset.univ.affineCombination ℝ ((↑) : s → EuclideanSpace ℝ (Fin n)) w = x := by
  have hrange : (s : Set (EuclideanSpace ℝ (Fin n))) =
      Set.range ((↑) : s → EuclideanSpace ℝ (Fin n)) := by
    ext y; simp
  rw [simplexRelInterior, hrange, hind.mem_intrinsicInterior_convexHull_iff]
  constructor
  · rintro ⟨w, hw0, hw1, hcomb⟩
    refine ⟨w, fun i => ⟨hw0 i, ?_⟩, hw1, hcomb⟩
    have hle : w i ≤ ∑ j : s, w j :=
      Finset.single_le_sum (fun j _ => (hw0 j).le) (Finset.mem_univ i)
    linarith
  · rintro ⟨w, hw, hw1, hcomb⟩
    exact ⟨w, fun i => (hw i).1, hw1, hcomb⟩

/-- Every nonempty affinely independent simplex has a nonempty relative interior (containing its
centroid). -/
theorem simplexRelInterior_nonempty {n : ℕ} {s : Finset (EuclideanSpace ℝ (Fin n))}
    (hne : s.Nonempty)
    (hind : AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin n))) :
    (simplexRelInterior s).Nonempty := by
  have : Nonempty s := hne.to_subtype
  have hrange : (s : Set (EuclideanSpace ℝ (Fin n))) =
      Set.range ((↑) : s → EuclideanSpace ℝ (Fin n)) := by
    ext y; simp
  rw [simplexRelInterior, hrange]
  exact ⟨_, hind.centroid_mem_intrinsicInterior_convexHull⟩

/-- **Simplicial Partition Lemma** (`main.tex:276-278`): each point of `|K|` lies in the relative
interior of a unique face of `K`, and distinct faces have disjoint relative interiors. -/
theorem simplicial_partition {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) :
    (∀ x ∈ K.space, ∃! s, s ∈ K.faces ∧ x ∈ simplexRelInterior s) ∧
    Pairwise fun s t : K.faces =>
      Disjoint (simplexRelInterior s.1) (simplexRelInterior t.1) :=
  ⟨fun _ hx => K.existsUnique_mem_intrinsicInterior hx, K.pairwise_disjoint_intrinsicInterior⟩

/-- A polyhedral model `𝒳 = (K, ⟦·⟧)` in `ℝ^n` (`main.tex:340-343`), consisting of a finite
geometric simplicial complex `K` in `EuclideanSpace ℝ (Fin n)` and a face valuation. -/
@[ext]
structure PolyhedralModel (n : ℕ) (α : Type*) where
  /-- Underlying geometric simplicial complex `K` in `ℝ^n`. -/
  complex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))
  /-- Finiteness of the simplicial complex (`main.tex:266`). -/
  finite_faces : complex.faces.Finite
  /-- Propositional valuation assigning subsets of faces of `K`. -/
  val : α → Set complex.faces

namespace PolyhedralModel

variable {n : ℕ} {α : Type*}

/-- The face poset of a polyhedral model is finite. -/
theorem finite_faceType (X : PolyhedralModel n α) : Finite X.complex.faces :=
  X.finite_faces.to_subtype

/-- The carrier map `ς : |K| → K` sending each point of `|K|` to the unique simplex of `K` whose
relative interior contains it (`main.tex:417`). -/
noncomputable def faceMap (X : PolyhedralModel n α) (x : X.complex.space) : X.complex.faces :=
  let h := X.complex.existsUnique_mem_intrinsicInterior x.2
  ⟨Classical.choose h, (Classical.choose_spec h).1.1⟩

/-- Every point `x ∈ |K|` lies in the relative interior of `ς(x)`. -/
theorem mem_relInterior_faceMap (X : PolyhedralModel n α) (x : X.complex.space) :
    (x : EuclideanSpace ℝ (Fin n)) ∈ simplexRelInterior (X.faceMap x).1 :=
  (Classical.choose_spec (X.complex.existsUnique_mem_intrinsicInterior x.2)).1.2

/-- Characterization of `ς(x)`: `ς(x) = σ` iff `x ∈ σ°`. -/
theorem faceMap_eq_iff (X : PolyhedralModel n α) (x : X.complex.space) (σ : X.complex.faces) :
    X.faceMap x = σ ↔ (x : EuclideanSpace ℝ (Fin n)) ∈ simplexRelInterior σ.1 := by
  constructor
  · rintro rfl
    exact X.mem_relInterior_faceMap x
  · intro hx
    have huniq := (Classical.choose_spec (X.complex.existsUnique_mem_intrinsicInterior x.2)).2
    exact Subtype.ext (huniq σ.1 ⟨σ.2, hx⟩).symm

/-- Every face `σ ∈ K` has a point `x ∈ |K|` with `ς(x) = σ`. -/
theorem faceMap_surjective (X : PolyhedralModel n α) : Function.Surjective X.faceMap := by
  intro σ
  obtain ⟨z, hz⟩ := simplexRelInterior_nonempty
    (X.complex.nonempty_of_mem_faces σ.2) (X.complex.indep σ.2)
  have hz_space : z ∈ X.complex.space :=
    X.complex.convexHull_subset_space σ.2 (intrinsicInterior_subset hz)
  exact ⟨⟨z, hz_space⟩, (X.faceMap_eq_iff ⟨z, hz_space⟩ σ).2 hz⟩

/-- The topological model `𝒳_top = (|K|, τ_K, ⟦·⟧_top)` induced by a polyhedral model
(`main.tex:341-342`). -/
def toTopModel (X : PolyhedralModel n α) : TopModel X.complex.space α where
  val p := {x : X.complex.space |
    ∃ σ ∈ X.val p, (x : EuclideanSpace ℝ (Fin n)) ∈ simplexRelInterior σ.1}

/-- Membership in the topological valuation `⟦p⟧_top` reduces to `ς(x) ∈ ⟦p⟧`. -/
theorem mem_toTopModel_val_iff (X : PolyhedralModel n α) (p : α) (x : X.complex.space) :
    x ∈ X.toTopModel.val p ↔ X.faceMap x ∈ X.val p := by
  constructor
  · rintro ⟨σ, hσ, hx⟩
    rwa [(X.faceMap_eq_iff x σ).2 hx]
  · intro hx
    exact ⟨X.faceMap x, hx, X.mem_relInterior_faceMap x⟩

/-- Satisfaction `𝒳, x ⊨ φ` in a polyhedral model (`main.tex:341-342`). -/
def Sat (X : PolyhedralModel n α) (x : X.complex.space) (φ : Formula α) : Prop :=
  X.toTopModel.Sat x φ

@[simp] theorem sat_neg (X : PolyhedralModel n α) (x : X.complex.space) (φ : Formula α) :
    X.Sat x (.neg φ) ↔ ¬ X.Sat x φ :=
  TopModel.sat_neg X.toTopModel x φ

/-- Validity of `φ` on a polyhedral model `𝒳`. -/
def Valid (X : PolyhedralModel n α) (φ : Formula α) : Prop :=
  ∀ x : X.complex.space, X.Sat x φ

theorem valid_iff (X : PolyhedralModel n α) (φ : Formula α) :
    X.Valid φ ↔ ∀ x : X.complex.space, X.Sat x φ := by rfl

/-- Independence of triangulation (`main.tex:346`): two polyhedral models with the same underlying
polyhedron `|K| = |K'|` and identical induced point valuations satisfy the same formulas. -/
theorem sat_congr_space {X X' : PolyhedralModel n α}
    (hspace : X.complex.space = X'.complex.space)
    (hval : ∀ (p : α) (x : X.complex.space),
      x ∈ X.toTopModel.val p ↔ (⟨x.1, hspace ▸ x.2⟩ : X'.complex.space) ∈ X'.toTopModel.val p)
    (x : X.complex.space) (φ : Formula α) :
    X.Sat x φ ↔ X'.Sat ⟨x.1, hspace ▸ x.2⟩ φ := by
  let e : X.complex.space ≃ₜ X'.complex.space := Homeomorph.setCongr hspace
  have he_val : ∀ y : X.complex.space, e y = ⟨y.1, hspace ▸ y.2⟩ := fun _ => rfl
  suffices h : ∀ ψ (y : X.complex.space), X.Sat y ψ ↔ X'.Sat (e y) ψ from h φ x
  intro ψ
  induction ψ with
  | atom p =>
    intro y
    change X.toTopModel.Sat y (.atom p) ↔ X'.toTopModel.Sat (e y) (.atom p)
    rw [TopModel.sat_atom, TopModel.sat_atom]
    exact hval p y
  | neg ψ ih =>
    intro y
    change X.toTopModel.Sat y (.neg ψ) ↔ X'.toTopModel.Sat (e y) (.neg ψ)
    rw [TopModel.sat_neg, TopModel.sat_neg]
    exact not_congr (ih y)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro y
    change X.toTopModel.Sat y (.and ψ₁ ψ₂) ↔ X'.toTopModel.Sat (e y) (.and ψ₁ ψ₂)
    rw [TopModel.sat_and, TopModel.sat_and]
    exact and_congr (ih₁ y) (ih₂ y)
  | box ψ ih =>
    intro y
    change X.toTopModel.Sat y (.box ψ) ↔ X'.toTopModel.Sat (e y) (.box ψ)
    rw [TopModel.sat_box, TopModel.sat_box]
    have hpre : e ⁻¹' X'.toTopModel.eval ψ = X.toTopModel.eval ψ := by
      ext z
      rw [Set.mem_preimage, TopModel.mem_eval, TopModel.mem_eval]
      exact (ih z).symm
    rw [← hpre, ← e.preimage_interior]
    rfl
  | reach ψ₁ ψ₂ ih₁ ih₂ =>
    intro y
    change X.toTopModel.Sat y (.reach ψ₁ ψ₂) ↔ X'.toTopModel.Sat (e y) (.reach ψ₁ ψ₂)
    rw [TopModel.sat_reach, TopModel.sat_reach]
    constructor
    · rintro ⟨z, π, hz, hπ⟩
      refine ⟨e z, π.map e.continuous, (ih₂ z).1 hz, fun t ht0 ht1 => ?_⟩
      exact (ih₁ (π t)).1 (hπ t ht0 ht1)
    · rintro ⟨z', π', hz', hπ'⟩
      refine ⟨e.symm z', (π'.map e.symm.continuous).cast (by simp) (by simp),
        (ih₂ (e.symm z')).2 (by simpa [Sat] using hz'), fun t ht0 ht1 => ?_⟩
      exact (ih₁ (e.symm (π' t))).2 (by simpa [Sat] using hπ' t ht0 ht1)

/-- The Kripke companion `ℳ(𝒳) = (K, ≼, ⟦·⟧)` of a polyhedral model `𝒳` (`main.tex:414-418`). -/
def kripkeCompanion (X : PolyhedralModel n α) : AlexandroffModel X.complex.faces α where
  val := X.val

theorem kripkeCompanion_val (X : PolyhedralModel n α) (p : α) :
    X.kripkeCompanion.val p = X.val p := by rfl

/-- The set of faces traversed by a topological path `π` in `|K|` (`main.tex:289`):
`σ` is traversed iff `∃ t ∈ (0, 1), π(t) ∈ σ°`. -/
def traversedFaces (X : PolyhedralModel n α) {x y : X.complex.space} (π : Path x y) :
    Set X.complex.faces :=
  {σ | ∃ t : unitInterval, (0 : ℝ) < t ∧ (t : ℝ) < 1 ∧ X.faceMap (π t) = σ}

theorem mem_traversedFaces_iff (X : PolyhedralModel n α) {x y : X.complex.space}
    (π : Path x y) (σ : X.complex.faces) :
    σ ∈ X.traversedFaces π ↔
      ∃ t : unitInterval, (0 : ℝ) < t ∧ (t : ℝ) < 1 ∧
        (π t : EuclideanSpace ℝ (Fin n)) ∈ simplexRelInterior σ.1 := by
  simp only [traversedFaces, Set.mem_ofPred_eq, X.faceMap_eq_iff]

/-- **Lemma `lemmUDS` (Part 1)** (`main.tex:428-448`): the carrier map `ς : |K| → K` is continuous
with respect to the Alexandroff (upper-set) topology on `K`. -/
theorem continuous_faceMap (X : PolyhedralModel n α) :
    Continuous (fun x : X.complex.space => WithUpperSet.toUpperSet (X.faceMap x)) := by
  rw [continuous_iff_isClosed]
  intro C hC
  rw [Topology.IsUpperSet.isClosed_iff_isLower] at hC
  let C' : Set X.complex.faces := WithUpperSet.ofUpperSet '' C
  have hC'_lower : IsLowerSet C' := by
    rintro a b hba ⟨x, hx, rfl⟩
    exact ⟨WithUpperSet.toUpperSet b, hC hba hx, rfl⟩
  have hpre : (fun x : X.complex.space => WithUpperSet.toUpperSet (X.faceMap x)) ⁻¹' C =
      Subtype.val ⁻¹' (⋃ σ ∈ C', convexHull ℝ (σ.1 : Set (EuclideanSpace ℝ (Fin n)))) := by
    ext x
    constructor
    · intro hx
      refine mem_iUnion₂.2 ⟨X.faceMap x, ⟨WithUpperSet.toUpperSet (X.faceMap x), hx, rfl⟩, ?_⟩
      exact intrinsicInterior_subset (X.mem_relInterior_faceMap x)
    · intro hx
      obtain ⟨σ, hσC', hxσ⟩ := mem_iUnion₂.1 hx
      obtain ⟨τ, hτK, hτσ, hxτ⟩ :=
        X.complex.exists_mem_faces_subset_mem_intrinsicInterior σ.2 hxσ
      have hface : X.faceMap x = ⟨τ, hτK⟩ := (X.faceMap_eq_iff x ⟨τ, hτK⟩).2 hxτ
      have hle : (⟨τ, hτK⟩ : X.complex.faces) ≤ σ := hτσ
      have hmemC' : X.faceMap x ∈ C' := hface ▸ hC'_lower hle hσC'
      rcases hmemC' with ⟨y, hy, hyx⟩
      have hEq : WithUpperSet.toUpperSet (X.faceMap x) = y := by
        rw [← hyx]; exact WithUpperSet.toUpperSet_ofUpperSet y
      change WithUpperSet.toUpperSet (X.faceMap x) ∈ C
      rwa [hEq]
  rw [hpre]
  have : Finite X.complex.faces := X.finite_faceType
  have hC'_fin : C'.Finite := Set.toFinite C'
  have hclosed : IsClosed (⋃ σ ∈ C', convexHull ℝ (σ.1 : Set (EuclideanSpace ℝ (Fin n)))) :=
    hC'_fin.isClosed_biUnion fun σ _ => σ.1.finite_toSet.isClosed_convexHull ℝ
  exact hclosed.preimage continuous_subtype_val

/-- Straight-line path in `|K|` from a point of a face `σ` to an interior point of a superface `τ`
staying in `τ°` for all `t ∈ (0, 1)`. -/
private noncomputable def linePathToInterior (X : PolyhedralModel n α)
    {σ τ : X.complex.faces} (hστ : σ ≤ τ)
    (x y : X.complex.space) (hx : X.faceMap x = σ) (hy : X.faceMap y = τ) :
    Path x y := by
  have hx_hull : (x : EuclideanSpace ℝ (Fin n)) ∈
      convexHull ℝ (τ.1 : Set (EuclideanSpace ℝ (Fin n))) :=
    convexHull_mono (Finset.coe_subset.2 hστ)
      (intrinsicInterior_subset ((X.faceMap_eq_iff x σ).1 hx))
  have hy_int : (y : EuclideanSpace ℝ (Fin n)) ∈ simplexRelInterior τ.1 :=
    (X.faceMap_eq_iff y τ).1 hy
  have hy_hull : (y : EuclideanSpace ℝ (Fin n)) ∈
      convexHull ℝ (τ.1 : Set (EuclideanSpace ℝ (Fin n))) :=
    intrinsicInterior_subset hy_int
  have hmem : ∀ t : unitInterval,
      AffineMap.lineMap (x : EuclideanSpace ℝ (Fin n)) y (t : ℝ) ∈ X.complex.space := by
    intro t
    have hconv := convex_convexHull ℝ (τ.1 : Set (EuclideanSpace ℝ (Fin n))) hx_hull hy_hull
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
    rw [← AffineMap.lineMap_apply_module] at hconv
    exact X.complex.convexHull_subset_space τ.2 hconv
  exact
    { toFun := fun t => ⟨AffineMap.lineMap (x : EuclideanSpace ℝ (Fin n)) y (t : ℝ), hmem t⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (AffineMap.lineMap_continuous (R := ℝ)).comp continuous_subtype_val
      source' := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
      target' := Subtype.ext (AffineMap.lineMap_apply_one _ _) }

private lemma linePathToInterior_interior (X : PolyhedralModel n α)
    {σ τ : X.complex.faces} (hστ : σ ≤ τ)
    (x y : X.complex.space) (hx : X.faceMap x = σ) (hy : X.faceMap y = τ)
    {t : unitInterval} (ht0 : (0 : ℝ) < t) (ht1 : (t : ℝ) < 1) :
    X.faceMap (linePathToInterior X hστ x y hx hy t) = τ := by
  rw [X.faceMap_eq_iff]
  have hx_cl : (x : EuclideanSpace ℝ (Fin n)) ∈
      intrinsicClosure ℝ (convexHull ℝ (τ.1 : Set (EuclideanSpace ℝ (Fin n)))) :=
    subset_intrinsicClosure (convexHull_mono (Finset.coe_subset.2 hστ)
      (intrinsicInterior_subset ((X.faceMap_eq_iff x σ).1 hx)))
  have hy_int : (y : EuclideanSpace ℝ (Fin n)) ∈ simplexRelInterior τ.1 :=
    (X.faceMap_eq_iff y τ).1 hy
  have hconv : Convex ℝ (convexHull ℝ (τ.1 : Set (EuclideanSpace ℝ (Fin n)))) :=
    convex_convexHull ℝ _
  have hopen := hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hy_int hx_cl
  rw [openSegment_symm] at hopen
  exact hopen ⟨1 - (t : ℝ), (t : ℝ), sub_pos.2 ht1, ht0, sub_add_cancel _ _,
    (AffineMap.lineMap_apply_module _ _ _).symm⟩

/-- Piecewise linear 2-segment path from `x ∈ σ₀°` through the centroid of `σ₁` to `y ∈ σ₂°`
when `σ₀ ≤ σ₁` and `σ₂ ≤ σ₁`, traversing solely `σ₁`. -/
private lemma exists_path_traversing_single (X : PolyhedralModel n α)
    {σ₀ σ₁ σ₂ : X.complex.faces} (h01 : σ₀ ≤ σ₁) (h21 : σ₂ ≤ σ₁)
    (x y : X.complex.space) (hx : X.faceMap x = σ₀) (hy : X.faceMap y = σ₂) :
    ∃ π : Path x y, ∀ t : unitInterval, (0 : ℝ) < t → (t : ℝ) < 1 → X.faceMap (π t) = σ₁ := by
  obtain ⟨z, hz⟩ := X.faceMap_surjective σ₁
  let π₁ : Path x z := linePathToInterior X h01 x z hx hz
  let π₂ : Path y z := linePathToInterior X h21 y z hy hz
  refine ⟨π₁.trans π₂.symm, fun t ht0 ht1 => ?_⟩
  rw [Path.trans_apply]
  split_ifs with hle
  · rcases eq_or_lt_of_le hle with heq | hlt
    · have h1 : (⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ :
          unitInterval) = 1 := Subtype.ext (by dsimp; linarith)
      rw [h1, π₁.target, hz]
    · exact linePathToInterior_interior X h01 x z hx hz (by dsimp; linarith) (by dsimp; linarith)
  · have hgt : (1 / 2 : ℝ) < t := not_le.1 hle
    rw [Path.symm_apply]
    exact linePathToInterior_interior X h21 y z hy hz
      (by simp [unitInterval.symm]; linarith) (by simp [unitInterval.symm]; linarith)

/-- Helper: strict peak-to-peak alternating walk inside a subset `N` of a poset. -/
private inductive PeakWalk {P : Type*} [PartialOrder P] (N : Set P) : P → P → List P → Prop where
  | nil {a : P} : a ∈ N → PeakWalk N a a [a]
  | step {a b c d : P} {l : List P} :
      a ∈ N → b ∈ N → b < a → b < c → PeakWalk N c d l → PeakWalk N a d (a :: b :: l)

private lemma PeakWalk.mem_all {P : Type*} [PartialOrder P] {N : Set P} {a d : P} {l : List P}
    (h : PeakWalk N a d l) : ∀ x ∈ l, x ∈ N := by
  induction h with
  | nil ha => simpa using ha
  | step ha hb _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · exact ih x hx

private lemma PeakWalk.end_mem {P : Type*} [PartialOrder P] {N : Set P} {a d : P} {l : List P}
    (h : PeakWalk N a d l) : d ∈ l := by
  induction h with
  | nil _ => simp
  | step _ _ _ _ _ ih => simp [ih]

private lemma PeakWalk.start_mem {P : Type*} [PartialOrder P] {N : Set P} {a d : P} {l : List P}
    (h : PeakWalk N a d l) : a ∈ l := by
  cases h <;> simp

private lemma PeakWalk.concat {P : Type*} [PartialOrder P] {N : Set P}
    {a b c : P} {l₁ l₂ : List P}
    (h₁ : PeakWalk N a b l₁) (h₂ : PeakWalk N b c l₂) :
    ∃ l, PeakWalk N a c l ∧ (∀ x, x ∈ l ↔ x ∈ l₁ ∨ x ∈ l₂) := by
  induction h₁ with
  | nil _ =>
    refine ⟨l₂, h₂, fun x => ?_⟩
    constructor
    · intro hx; exact Or.inr hx
    · rintro (hx | hx)
      · simp only [List.mem_singleton] at hx
        exact hx ▸ h₂.start_mem
      · exact hx
  | @step a' b' c' d' l' ha hb hba hbc _ ih =>
    obtain ⟨l, hl, hmem⟩ := ih h₂
    refine ⟨a' :: b' :: l, .step ha hb hba hbc hl, fun x => ?_⟩
    simp only [List.mem_cons, hmem]
    tauto

private lemma PeakWalk.symm {P : Type*} [PartialOrder P] {N : Set P} {a b : P} {l : List P}
    (h : PeakWalk N a b l) : ∃ l', PeakWalk N b a l' := by
  induction h with
  | @nil a ha => exact ⟨[a], .nil ha⟩
  | @step a b c d l ha hb hba hbc hrest ih =>
    obtain ⟨l', hl'⟩ := ih
    have hc : c ∈ N := hrest.mem_all c hrest.start_mem
    obtain ⟨l'', hl'', _⟩ := hl'.concat (.step hc hb hbc hba (.nil ha))
    exact ⟨l'', hl''⟩

/-- Convert a `PeakWalk N a b l` into an `UpDownPath w v` whenever `w ≤ a` and `v ≤ b`, with
`p.pts 1 = a` and `p.interiorSet = {x | x ∈ l}`. -/
private lemma exists_upDownPath_of_peakWalk {P : Type*} [PartialOrder P] {N : Set P}
    {w v a b : P} {l : List P}
    (hwa : w ≤ a) (hvb : v ≤ b) (hwalk : PeakWalk N a b l) :
    ∃ p : UpDownPath w v,
      p.pts ⟨1, by have := p.halfLen_pos; omega⟩ = a ∧
      p.interiorSet = {x | x ∈ l} := by
  induction hwalk generalizing w with
  | @nil a _ =>
    refine ⟨UpDownPath.single hwa hvb, UpDownPath.single_pts_one hwa hvb, ?_⟩
    rw [UpDownPath.interiorSet_single]
    ext x
    simp
  | @step a b c d l' ha hb hba hbc hrest ih =>
    obtain ⟨q, hq1, hq⟩ := ih (le_of_lt hbc) hvb
    let m : ℕ := q.halfLen + 1
    let pts : Fin (2 * m + 1) → P := fun i =>
      if h0 : i.1 = 0 then w
      else if h1 : i.1 = 1 then a
      else q.pts ⟨i.1 - 2, by omega⟩
    have hp0 : pts ⟨0, by omega⟩ = w := by simp [pts]
    have hp1 : pts ⟨1, by omega⟩ = a := by simp [pts]
    have hp2 : pts ⟨2, by omega⟩ = b := by
      simp only [pts, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceDIte]
      exact q.start_eq
    have hp_ge2 : ∀ (r : ℕ) (hr : 2 ≤ r) (hrb : r < 2 * m + 1),
        pts ⟨r, hrb⟩ = q.pts ⟨r - 2, by omega⟩ := fun r hr hrb => by
      simp only [pts, show r ≠ 0 by omega, show r ≠ 1 by omega, ↓reduceDIte]
    have hq_pos : 0 < q.halfLen := q.halfLen_pos
    refine ⟨{
      halfLen := m
      halfLen_pos := by omega
      pts := pts
      start_eq := hp0
      end_eq := by
        rw [hp_ge2 (2 * m) (by omega) (by omega)]
        convert q.end_eq using 2
        ext; dsimp; omega
      first_le := by rw [hp0, hp1]; exact hwa
      last_le := by
        rw [hp_ge2 (2 * m) (by omega) (by omega), hp_ge2 (2 * m - 1) (by omega) (by omega)]
        convert q.last_le using 2 <;> (ext; dsimp; omega)
      step_down := fun i hi0 hij => by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi0) with rfl | hi2
        · rw [hp2, hp1]; exact hba
        · rw [hp_ge2 (2 * i) (by omega) (by omega), hp_ge2 (2 * i - 1) (by omega) (by omega)]
          convert q.step_down (i - 1) (by omega) (by omega) using 2 <;> (ext; dsimp; omega)
      step_up := fun i hi0 hij => by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi0) with rfl | hi2
        · rw [hp2, hp_ge2 3 (by omega) (by omega)]
          exact hq1.symm ▸ hbc
        · rw [hp_ge2 (2 * i) (by omega) (by omega), hp_ge2 (2 * i + 1) (by omega) (by omega)]
          convert q.step_up (i - 1) (by omega) (by omega) using 2 <;> (ext; dsimp; omega) },
      hp1, ?_⟩
    ext x
    rw [UpDownPath.mem_interiorSet_iff]
    simp only [Set.mem_ofPred_eq, List.mem_cons]
    constructor
    · rintro ⟨⟨i, hi⟩, hi0, hi1, rfl⟩
      dsimp only at hi0 hi1 ⊢
      by_cases h1 : i = 1
      · left; subst h1; exact hp1
      · by_cases h2 : i = 2
        · right; left; subst h2; exact hp2
        · right; right
          have hx_q : q.pts ⟨i - 2, by omega⟩ ∈ q.interiorSet :=
            (q.mem_interiorSet_iff _).2 ⟨⟨i - 2, by omega⟩, by dsimp; omega, by dsimp; omega, rfl⟩
          rw [hq] at hx_q
          simpa [pts, show i ≠ 0 by omega, h1] using hx_q
    · rintro (rfl | rfl | hx)
      · exact ⟨⟨1, by omega⟩, by change 0 < 1; omega, by change 1 < 2 * m; omega, hp1⟩
      · exact ⟨⟨2, by omega⟩, by change 0 < 2; omega, by change 2 < 2 * m; omega, hp2⟩
      · have hx' : x ∈ q.interiorSet := by rw [hq]; exact hx
        rcases (q.mem_interiorSet_iff _).1 hx' with ⟨⟨r, hr⟩, hr0, hr1, rfl⟩
        dsimp only at hr0 hr1
        refine ⟨⟨r + 2, by omega⟩, by change 0 < r + 2; omega, by change r + 2 < 2 * m; omega, ?_⟩
        rw [hp_ge2 (r + 2) (by omega) (by omega)]
        rfl

/-- Given a finite nonempty connected set `N` in `WithUpperSet P` (with `P` a poset) and endpoints
`w, v` in the lower closure of `N`, there is an up-down path from `w` to `v` whose interior vertex
set is *exactly* `N`. -/
private lemma exists_upDownPath_exact_of_connected {P : Type*} [PartialOrder P]
    {N : Set P} (hN_fin : N.Finite) (hN_conn : IsPreconnected (WithUpperSet.toUpperSet '' N))
    {w v : P} {u₀ v₀ : P} (hu₀ : u₀ ∈ N) (hv₀ : v₀ ∈ N) (hwu : w ≤ u₀) (hvv : v ≤ v₀) :
    ∃ p : UpDownPath w v, p.interiorSet = N := by
  classical
  by_cases hsub : N.Subsingleton
  · have huv : u₀ = v₀ := hsub hu₀ hv₀
    subst huv
    refine ⟨UpDownPath.single hwu hvv, ?_⟩
    rw [UpDownPath.interiorSet_single]
    ext x
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hx => hx ▸ hu₀, fun hx => hsub hx hu₀⟩
  · have hneighbor : ∀ a ∈ N, ∃ b ∈ N, a < b ∨ b < a := by
      intro a ha
      by_contra hno
      push Not at hno
      let U₁ : Set (WithUpperSet P) := {y | a ≤ WithUpperSet.ofUpperSet y}
      let U₂ : Set (WithUpperSet P) := {y | ∃ b ∈ N, b ≠ a ∧ b ≤ WithUpperSet.ofUpperSet y}
      have hU₁ : IsOpen U₁ := by
        rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
        intro x y hxy hax; exact hax.trans hxy
      have hU₂ : IsOpen U₂ := by
        rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
        rintro x y hxy ⟨b, hbN, hba, hbx⟩
        exact ⟨b, hbN, hba, hbx.trans hxy⟩
      have hcov : WithUpperSet.toUpperSet '' N ⊆ U₁ ∪ U₂ := by
        rintro _ ⟨x, hxN, rfl⟩
        by_cases hxa : x = a
        · exact Or.inl (by simp [U₁, hxa])
        · exact Or.inr ⟨x, hxN, hxa, le_rfl⟩
      have hne₁ : (WithUpperSet.toUpperSet '' N ∩ U₁).Nonempty :=
        ⟨WithUpperSet.toUpperSet a, ⟨a, ha, rfl⟩, le_rfl⟩
      obtain ⟨b, hbN, hba⟩ : ∃ b ∈ N, b ≠ a := by
        rw [Set.not_subsingleton_iff] at hsub
        obtain ⟨x, hx, y, hy, hxy⟩ := hsub
        by_cases hxa : x = a
        · exact ⟨y, hy, fun hya => hxy (hxa.trans hya.symm)⟩
        · exact ⟨x, hx, hxa⟩
      have hne₂ : (WithUpperSet.toUpperSet '' N ∩ U₂).Nonempty :=
        ⟨WithUpperSet.toUpperSet b, ⟨b, hbN, rfl⟩, b, hbN, hba, le_rfl⟩
      obtain ⟨_, ⟨x, hxN, rfl⟩, hax, ⟨c, hcN, hca, hcx⟩⟩ :=
        hN_conn U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
      rcases eq_or_lt_of_le hax with rfl | hlt
      · rcases eq_or_lt_of_le hcx with rfl | hclt
        · exact hca rfl
        · exact (hno c hcN).2 hclt
      · exact (hno x hxN).1 hlt
    have hpk_ex : ∀ x ∈ N, ∃ p ∈ N, x ≤ p ∧ ∃ q ∈ N, q < p := by
      intro x hx
      obtain ⟨y, hy, hxy | hyx⟩ := hneighbor x hx
      · exact ⟨y, hy, hxy.le, x, hx, hxy⟩
      · exact ⟨x, hx, le_rfl, y, hy, hyx⟩
    let pk : P → P := fun x =>
      if hx : x ∈ N then Classical.choose (hpk_ex x hx) else x
    have hpk_mem : ∀ {x}, x ∈ N → pk x ∈ N := fun {x} hx => by
      simp only [pk, hx, ↓reduceDIte]
      exact (Classical.choose_spec (hpk_ex x hx)).1
    have hpk_ge : ∀ {x}, x ∈ N → x ≤ pk x := fun {x} hx => by
      simp only [pk, hx, ↓reduceDIte]
      exact (Classical.choose_spec (hpk_ex x hx)).2.1
    have hpk_lt : ∀ {x}, x ∈ N → ∃ q ∈ N, q < pk x := fun {x} hx => by
      simp only [pk, hx, ↓reduceDIte]
      exact (Classical.choose_spec (hpk_ex x hx)).2.2
    have hstep_le : ∀ {a b}, a ∈ N → b ∈ N → a ≤ b → ∃ l, PeakWalk N (pk a) (pk b) l := by
      intro a b ha hb hab
      obtain ⟨qa, hqaN, hqa_lt⟩ := hpk_lt ha
      obtain ⟨qb, hqbN, hqb_lt⟩ := hpk_lt hb
      rcases eq_or_lt_of_le (hpk_ge ha) with ha_eq | ha_lt
      · rcases eq_or_lt_of_le (hab.trans (hpk_ge hb)) with heq | hlt
        · rw [← ha_eq, heq]; exact ⟨[pk b], .nil (hpk_mem hb)⟩
        · have hqa_pkb : qa < pk b := lt_of_lt_of_le (ha_eq ▸ hqa_lt) (hab.trans (hpk_ge hb))
          exact ⟨_, .step (hpk_mem ha) hqaN hqa_lt hqa_pkb (.nil (hpk_mem hb))⟩
      · rcases eq_or_lt_of_le (hab.trans (hpk_ge hb)) with heq | hlt
        · have hqb_pka : qb < pk a := lt_trans hqb_lt (heq ▸ ha_lt)
          exact ⟨_, .step (hpk_mem ha) hqbN hqb_pka hqb_lt (.nil (hpk_mem hb))⟩
        · exact ⟨_, .step (hpk_mem ha) ha ha_lt hlt (.nil (hpk_mem hb))⟩
    have hall_conn : ∀ x ∈ N, ∃ l, PeakWalk N (pk u₀) (pk x) l := by
      let U₁ : Set (WithUpperSet P) :=
        {y | ∃ a ∈ N, (∃ l, PeakWalk N (pk u₀) (pk a) l) ∧ a ≤ WithUpperSet.ofUpperSet y}
      let U₂ : Set (WithUpperSet P) :=
        {y | ∃ a ∈ N, ¬ (∃ l, PeakWalk N (pk u₀) (pk a) l) ∧ a ≤ WithUpperSet.ofUpperSet y}
      have hU₁ : IsOpen U₁ := by
        rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
        rintro x y hxy ⟨a, haN, hw, hax⟩; exact ⟨a, haN, hw, hax.trans hxy⟩
      have hU₂ : IsOpen U₂ := by
        rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
        rintro x y hxy ⟨a, haN, hw, hax⟩; exact ⟨a, haN, hw, hax.trans hxy⟩
      have hcov : WithUpperSet.toUpperSet '' N ⊆ U₁ ∪ U₂ := by
        rintro _ ⟨x, hxN, rfl⟩
        by_cases hw : ∃ l, PeakWalk N (pk u₀) (pk x) l
        · exact Or.inl ⟨x, hxN, hw, le_rfl⟩
        · exact Or.inr ⟨x, hxN, hw, le_rfl⟩
      have hne₁ : (WithUpperSet.toUpperSet '' N ∩ U₁).Nonempty :=
        ⟨WithUpperSet.toUpperSet u₀, ⟨u₀, hu₀, rfl⟩, u₀, hu₀, ⟨_, .nil (hpk_mem hu₀)⟩, le_rfl⟩
      have hdisj : ¬ (WithUpperSet.toUpperSet '' N ∩ (U₁ ∩ U₂)).Nonempty := by
        rintro ⟨_, ⟨x, hxN, rfl⟩, ⟨a₁, ha₁, ⟨l₁, hl₁⟩, ha₁x⟩, ⟨a₂, ha₂, hno₂, ha₂x⟩⟩
        obtain ⟨l₂, hl₂⟩ := hstep_le ha₁ hxN ha₁x
        obtain ⟨l₃, hl₃⟩ := hstep_le ha₂ hxN ha₂x
        obtain ⟨l₃', hl₃'⟩ := hl₃.symm
        obtain ⟨l₁₂, hl₁₂, _⟩ := hl₁.concat hl₂
        obtain ⟨lfin, hlfin, _⟩ := hl₁₂.concat hl₃'
        exact hno₂ ⟨lfin, hlfin⟩
      intro x hxN
      by_contra hno
      have hne₂ : (WithUpperSet.toUpperSet '' N ∩ U₂).Nonempty :=
        ⟨WithUpperSet.toUpperSet x, ⟨x, hxN, rfl⟩, x, hxN, hno, le_rfl⟩
      exact hdisj (hN_conn U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂)
    have hvisit : ∀ z ∈ N, ∃ l, PeakWalk N (pk z) (pk z) l ∧ z ∈ l := by
      intro z hz
      rcases eq_or_lt_of_le (hpk_ge hz) with heq | hlt
      · exact ⟨[pk z], .nil (hpk_mem hz), List.mem_singleton.2 heq⟩
      · exact ⟨[pk z, z, pk z], .step (hpk_mem hz) hz hlt hlt (.nil (hpk_mem hz)), by simp⟩
    have htour : ∀ L : List P, (∀ z ∈ L, z ∈ N) →
        ∃ l, PeakWalk N (pk u₀) (pk u₀) l ∧ ∀ z ∈ L, z ∈ l := by
      intro L
      induction L with
      | nil => intro _; exact ⟨[pk u₀], .nil (hpk_mem hu₀), by simp⟩
      | cons z rest ih =>
        intro hL
        have hz : z ∈ N := hL z (by simp)
        obtain ⟨lrest, hlrest, hmem_rest⟩ := ih (fun x hx => hL x (by simp [hx]))
        obtain ⟨lgo, hlgo⟩ := hall_conn z hz
        obtain ⟨lback, hlback⟩ := hlgo.symm
        obtain ⟨lloop, hlloop, hzloop⟩ := hvisit z hz
        obtain ⟨l1, hl1, hm1⟩ := hlrest.concat hlgo
        obtain ⟨l2, hl2, hm2⟩ := hl1.concat hlloop
        obtain ⟨l3, hl3, hm3⟩ := hl2.concat hlback
        refine ⟨l3, hl3, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hxrest
        · exact (hm3 x).2 (Or.inl ((hm2 x).2 (Or.inr hzloop)))
        · exact (hm3 x).2 (Or.inl ((hm2 x).2 (Or.inl ((hm1 x).2 (Or.inl (hmem_rest x hxrest))))))
    let L : List P := hN_fin.toFinset.toList
    have hL_mem : ∀ z, z ∈ L ↔ z ∈ N := fun z => by
      simp [L, Set.Finite.mem_toFinset]
    obtain ⟨ltour, hltour, htour_cov⟩ := htour L (fun z hz => (hL_mem z).1 hz)
    obtain ⟨lend, hlend⟩ := hall_conn v₀ hv₀
    obtain ⟨lfull, hlfull, hfull_mem⟩ := hltour.concat hlend
    obtain ⟨p, -, hp_int⟩ :=
      exists_upDownPath_of_peakWalk (hwu.trans (hpk_ge hu₀)) (hvv.trans (hpk_ge hv₀)) hlfull
    refine ⟨p, ?_⟩
    rw [hp_int]
    ext z
    constructor
    · intro hz
      exact hlfull.mem_all z hz
    · intro hz
      exact (hfull_mem z).2 (Or.inl (htour_cov z ((hL_mem z).2 hz)))

/-- Construct a topological path in `|K|` realizing an up-down path `p` with the exact same set of
traversed faces `p.interiorSet`. -/
private lemma exists_path_of_upDownPath (X : PolyhedralModel n α)
    {x y : X.complex.space} (p : UpDownPath (X.faceMap x) (X.faceMap y)) :
    ∃ π : Path x y, X.traversedFaces π = p.interiorSet := by
  suffices ∀ (j : ℕ) (x y : X.complex.space) (p : UpDownPath (X.faceMap x) (X.faceMap y)),
      p.halfLen = j → ∃ π : Path x y, X.traversedFaces π = p.interiorSet from
    this p.halfLen x y p rfl
  intro j
  induction j with
  | zero => intro _ _ p hp; have := p.halfLen_pos; omega
  | succ k ih =>
    intro x y p hp
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have h01 : X.faceMap x ≤ p.pts ⟨1, by omega⟩ :=
        le_of_eq_of_le p.start_eq.symm p.first_le
      have h21 : X.faceMap y ≤ p.pts ⟨1, by omega⟩ := by
        have hend : p.pts ⟨2, by omega⟩ = X.faceMap y := by
          convert p.end_eq using 2; ext; dsimp; omega
        have hlast : p.pts ⟨2, by omega⟩ ≤ p.pts ⟨1, by omega⟩ := by
          convert p.last_le using 2 <;> (ext; dsimp; omega)
        exact le_of_eq_of_le hend.symm hlast
      obtain ⟨π, hπ⟩ := exists_path_traversing_single X h01 h21 x y rfl rfl
      refine ⟨π, ?_⟩
      ext σ
      rw [UpDownPath.mem_interiorSet_iff]
      simp only [traversedFaces, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, ht0, ht1, rfl⟩
        refine ⟨⟨1, by omega⟩, by dsimp; omega, by dsimp; omega, (hπ t ht0 ht1).symm⟩
      · rintro ⟨⟨i, hi⟩, hi0, hi1, rfl⟩
        dsimp only at hi0 hi1
        have hi_eq : i = 1 := by omega
        subst hi_eq
        let half : unitInterval := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
        exact ⟨half, by norm_num [half], by norm_num [half], hπ half (by norm_num [half])
          (by norm_num [half])⟩
    · let σ₂ : X.complex.faces := p.pts ⟨2, by omega⟩
      obtain ⟨m, hm⟩ := X.faceMap_surjective σ₂
      have h01 : X.faceMap x ≤ p.pts ⟨1, by omega⟩ :=
        le_of_eq_of_le p.start_eq.symm p.first_le
      have h21 : X.faceMap m ≤ p.pts ⟨1, by omega⟩ := by
        rw [hm]
        exact (p.step_down 1 (by omega) (by omega)).le
      obtain ⟨π₁, hπ₁⟩ := exists_path_traversing_single X h01 h21 x m rfl rfl
      let q : UpDownPath (X.faceMap m) (X.faceMap y) :=
        { halfLen := k
          halfLen_pos := hkpos
          pts := fun i => p.pts ⟨i.1 + 2, by omega⟩
          start_eq := by simpa [σ₂] using hm.symm
          end_eq := by
            convert p.end_eq using 2
            ext; dsimp; omega
          first_le := by
            convert (p.step_up 1 (by omega) (by omega)).le using 2
          last_le := by
            convert p.last_le using 2 <;> (ext; dsimp; omega)
          step_down := fun i hi0 hik => by
            convert p.step_down (i + 1) (by omega) (by omega) using 2; ext; dsimp; omega
          step_up := fun i hi0 hik => by
            convert p.step_up (i + 1) (by omega) (by omega) using 2 }
      obtain ⟨π₂, hπ₂⟩ := ih m y q rfl
      refine ⟨π₁.trans π₂, ?_⟩
      ext σ
      rw [UpDownPath.mem_interiorSet_iff]
      constructor
      · rintro ⟨t, ht0, ht1, hσ⟩
        rw [Path.trans_apply] at hσ
        split_ifs at hσ with hle
        · rcases eq_or_lt_of_le hle with heq | hlt
          · have h1 : (⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩ :
                unitInterval) = 1 := Subtype.ext (by dsimp; linarith)
            rw [h1, π₁.target, hm] at hσ
            exact ⟨⟨2, by omega⟩, by dsimp; omega, by dsimp; omega, hσ⟩
          · rw [hπ₁ ⟨2 * (t : ℝ), _⟩ (by dsimp; linarith) (by dsimp; linarith)] at hσ
            exact ⟨⟨1, by omega⟩, by dsimp; omega, by dsimp; omega, hσ⟩
        · have hgt : (1 / 2 : ℝ) < t := not_le.1 hle
          have hmem : σ ∈ X.traversedFaces π₂ :=
            ⟨⟨2 * (t : ℝ) - 1, _⟩, by dsimp; linarith, by dsimp; linarith, hσ⟩
          rw [hπ₂, UpDownPath.mem_interiorSet_iff] at hmem
          rcases hmem with ⟨⟨r, hr⟩, hr0, hr1, rfl⟩
          dsimp only [q] at hr0 hr1 ⊢
          exact ⟨⟨r + 2, by omega⟩, by dsimp; omega, by dsimp; omega, rfl⟩
      · rintro ⟨⟨i, hi⟩, hi0, hi1, rfl⟩
        dsimp only at hi0 hi1
        by_cases h1 : i = 1
        · subst h1
          let qtr : unitInterval := ⟨(1 / 4 : ℝ), by norm_num, by norm_num⟩
          refine ⟨qtr, by norm_num [qtr], by norm_num [qtr], ?_⟩
          rw [Path.trans_apply, dite_eq_left (by norm_num [qtr])]
          exact hπ₁ _ (by norm_num [qtr]) (by norm_num [qtr])
        · by_cases h2 : i = 2
          · subst h2
            let half : unitInterval := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
            refine ⟨half, by norm_num [half], by norm_num [half], ?_⟩
            rw [Path.trans_apply, dite_eq_left (by norm_num [half])]
            have h1' : (⟨2 * (half : ℝ), ⟨by norm_num [half], by norm_num [half]⟩⟩ :
                unitInterval) = 1 := Subtype.ext (by norm_num [half])
            rw [h1', π₁.target, hm]
          · have hmem : p.pts ⟨i, hi⟩ ∈ q.interiorSet := by
              rw [UpDownPath.mem_interiorSet_iff]
              refine ⟨⟨i - 2, by dsimp [q]; omega⟩, by dsimp [q]; omega, by dsimp [q]; omega, ?_⟩
              dsimp only [q]; congr 1; ext; dsimp; omega
            rw [← hπ₂] at hmem
            rcases hmem with ⟨s, hs0, hs1, hσ⟩
            let t : unitInterval := ⟨((s : ℝ) + 1) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
            refine ⟨t, by dsimp [t]; linarith, by dsimp [t]; linarith, ?_⟩
            rw [Path.trans_apply, dite_eq_right (by dsimp [t]; linarith)]
            have hs_eq : (⟨2 * (t : ℝ) - 1, ⟨by dsimp [t]; linarith [s.2.1],
                by dsimp [t]; linarith [s.2.2]⟩⟩ : unitInterval) = s :=
              Subtype.ext (by dsimp [t]; ring)
            rw [hs_eq, hσ]

/-- **Lemma `lemmUDS` (Part 2, sharp repaired formulation)** (`main.tex:428-452`): for points
`x, y ∈ |K|` and a set of faces `N ⊆ K`, there exists a topological path from `x` to `y` whose set
of traversed faces is `N` if and only if there exists an up-down path `(σ_0, ..., σ_n)` from `ς(x)`
to `ς(y)` in `K` whose interior vertex set `{σ_1, ..., σ_{n-1}}` is `N`. -/
theorem traversedFaces_iff_exists_upDownPath (X : PolyhedralModel n α)
    (x y : X.complex.space) (N : Set X.complex.faces) :
    (∃ π : Path x y, X.traversedFaces π = N) ↔
      ∃ p : UpDownPath (X.faceMap x) (X.faceMap y), p.interiorSet = N := by
  constructor
  · rintro ⟨π, rfl⟩
    let f : unitInterval → WithUpperSet X.complex.faces :=
      fun t => WithUpperSet.toUpperSet (X.faceMap (π t))
    have hf_cont : Continuous f := X.continuous_faceMap.comp π.continuous
    let I : Set unitInterval := Set.Ioo (0 : unitInterval) 1
    have hI_conn : IsPreconnected I := isPreconnected_Ioo
    have himg : f '' I = WithUpperSet.toUpperSet '' X.traversedFaces π := by
      ext z
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨X.faceMap (π t), ⟨t, Subtype.mk_lt_mk.1 ht0, Subtype.mk_lt_mk.1 ht1, rfl⟩, rfl⟩
      · rintro ⟨σ, ⟨t, ht0, ht1, rfl⟩, rfl⟩
        exact ⟨t, ⟨Subtype.mk_lt_mk.2 ht0, Subtype.mk_lt_mk.2 ht1⟩, rfl⟩
    have hconn : IsPreconnected (WithUpperSet.toUpperSet '' X.traversedFaces π) :=
      himg ▸ hI_conn.image f hf_cont.continuousOn
    have h0_cl : (0 : unitInterval) ∈ closure I := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r : ℝ := min (1 / 2) (ε / 2)
      have hr0 : 0 < r := lt_min (by norm_num) (half_pos hε)
      have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨⟨r, hr0.le, hr1.le⟩, ⟨Subtype.mk_lt_mk.2 hr0, Subtype.mk_lt_mk.2 hr1⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq]
      change |0 - r| < ε
      rw [zero_sub, abs_neg, abs_of_pos hr0]
      exact (min_le_right _ _).trans_lt (half_lt_self hε)
    have h1_cl : (1 : unitInterval) ∈ closure I := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r : ℝ := max (1 / 2) (1 - ε / 2)
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
      refine ⟨⟨r, hr0.le, hr1.le⟩, ⟨Subtype.mk_lt_mk.2 hr0, Subtype.mk_lt_mk.2 hr1⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq]
      change |1 - r| < ε
      rw [abs_of_pos (sub_pos.2 hr1)]
      have hge : 1 - ε / 2 ≤ r := le_max_right _ _
      linarith
    have hx_cl : WithUpperSet.toUpperSet (X.faceMap x) ∈ closure (f '' I) := by
      simpa [f, π.source] using image_closure_subset_closure_image hf_cont ⟨0, h0_cl, rfl⟩
    have hy_cl : WithUpperSet.toUpperSet (X.faceMap y) ∈ closure (f '' I) := by
      simpa [f, π.target] using image_closure_subset_closure_image hf_cont ⟨1, h1_cl, rfl⟩
    rw [himg, Topology.IsUpperSet.closure_eq_lowerClosure] at hx_cl hy_cl
    obtain ⟨_, ⟨u₀, hu₀, rfl⟩, hxu⟩ := hx_cl
    obtain ⟨_, ⟨v₀, hv₀, rfl⟩, hyv⟩ := hy_cl
    have : Finite X.complex.faces := X.finite_faceType
    have hN_fin : (X.traversedFaces π).Finite := Set.toFinite _
    exact exists_upDownPath_exact_of_connected hN_fin hconn hu₀ hv₀ hxu hyv
  · rintro ⟨p, rfl⟩
    exact exists_path_of_upDownPath X p

/-- **Lemma `lemmPoltoK`** (`main.tex:456-459`): for every polyhedral model `𝒳 = (K, ⟦·⟧)`,
point `x ∈ |K|`, and formula `φ ∈ ℒ_γ`, `𝒳, x ⊨ φ ↔ ℳ(𝒳), ς(x) ⊨ φ`. -/
theorem sat_iff_kripkeCompanion (X : PolyhedralModel n α) (x : X.complex.space) (φ : Formula α) :
    X.Sat x φ ↔ X.kripkeCompanion.Sat (X.faceMap x) φ := by
  induction φ generalizing x with
  | atom p =>
    change X.toTopModel.Sat x (.atom p) ↔ X.kripkeCompanion.Sat (X.faceMap x) (.atom p)
    rw [TopModel.sat_atom, AlexandroffModel.sat_atom]
    exact X.mem_toTopModel_val_iff p x
  | neg φ ih =>
    change X.toTopModel.Sat x (.neg φ) ↔ X.kripkeCompanion.Sat (X.faceMap x) (.neg φ)
    rw [TopModel.sat_neg, AlexandroffModel.sat_neg]
    exact not_congr (ih x)
  | and φ ψ ih₁ ih₂ =>
    change X.toTopModel.Sat x (.and φ ψ) ↔ X.kripkeCompanion.Sat (X.faceMap x) (.and φ ψ)
    rw [TopModel.sat_and, AlexandroffModel.sat_and]
    exact and_congr (ih₁ x) (ih₂ x)
  | box φ ih =>
    change X.toTopModel.Sat x (.box φ) ↔ X.kripkeCompanion.Sat (X.faceMap x) (.box φ)
    rw [TopModel.sat_box, AlexandroffModel.sat_box]
    have hset : X.toTopModel.eval φ =
        X.faceMap ⁻¹' {σ | X.kripkeCompanion.Sat σ φ} := by
      ext y
      rw [TopModel.mem_eval, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ih y
    rw [hset]
    constructor
    · intro hx τ hle
      obtain ⟨z, hz⟩ := X.faceMap_surjective τ
      let γ : Path x z := linePathToInterior X hle x z rfl hz
      have hnhds : X.faceMap ⁻¹' {σ | X.kripkeCompanion.Sat σ φ} ∈ 𝓝 x :=
        mem_interior_iff_mem_nhds.1 hx
      have hpre : γ ⁻¹' (X.faceMap ⁻¹' {σ | X.kripkeCompanion.Sat σ φ}) ∈ 𝓝 (0 : unitInterval) :=
        γ.continuous.continuousAt (by simpa [γ.source] using hnhds)
      rw [Metric.mem_nhds_iff] at hpre
      obtain ⟨ε, hε, hball⟩ := hpre
      let r : ℝ := min (1 / 2) (ε / 2)
      have hr0 : 0 < r := lt_min (by norm_num) (half_pos hε)
      have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let t : unitInterval := ⟨r, hr0.le, hr1.le⟩
      have ht_ball : t ∈ Metric.ball (0 : unitInterval) ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        change |r - 0| < ε
        rw [sub_zero, abs_of_pos hr0]
        exact (min_le_right _ _).trans_lt (half_lt_self hε)
      have hsat : X.kripkeCompanion.Sat (X.faceMap (γ t)) φ := hball ht_ball
      rwa [linePathToInterior_interior X hle x z rfl hz hr0 hr1] at hsat
    · intro h
      let U : Set (WithUpperSet X.complex.faces) :=
        Set.Ici (WithUpperSet.toUpperSet (X.faceMap x))
      have hU_open : IsOpen U := by
        rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
        intro _ _ hab ha
        exact ha.trans hab
      have hV_open : IsOpen ((fun y : X.complex.space =>
          WithUpperSet.toUpperSet (X.faceMap y)) ⁻¹' U) :=
        hU_open.preimage X.continuous_faceMap
      refine mem_interior.2 ⟨_, ?_, hV_open,
        show WithUpperSet.toUpperSet (X.faceMap x) ≤ _ from le_rfl⟩
      intro y hy
      exact h (X.faceMap y) hy
  | reach φ ψ ih₁ ih₂ =>
    change X.toTopModel.Sat x (.reach φ ψ) ↔ X.kripkeCompanion.Sat (X.faceMap x) (.reach φ ψ)
    rw [TopModel.sat_reach, AlexandroffModel.sat_reach]
    constructor
    · rintro ⟨y, π, hyψ, hπφ⟩
      refine ⟨X.faceMap y, ?_, (ih₂ y).1 hyψ⟩
      have hiff : X.kripkeCompanion.ReachRel φ (X.faceMap x) (X.faceMap y) ↔
          ∃ p : UpDownPath (X.faceMap x) (X.faceMap y),
            p.InteriorIn (X.kripkeCompanion.eval φ) :=
        (X.kripkeCompanion.reachRel_tfae (X.faceMap x) (X.faceMap y) φ).out 1 2
      rw [hiff]
      obtain ⟨p, hp⟩ := (X.traversedFaces_iff_exists_upDownPath x y (X.traversedFaces π)).1 ⟨π, rfl⟩
      refine ⟨p, (p.interiorIn_iff_subset _).2 ?_⟩
      rw [hp]
      rintro σ ⟨t, ht0, ht1, rfl⟩
      exact (AlexandroffModel.mem_eval _ _ _).2 ((ih₁ (π t)).1 (hπφ t ht0 ht1))
    · rintro ⟨τ, hrel, hτψ⟩
      obtain ⟨y, rfl⟩ := X.faceMap_surjective τ
      have hiff : X.kripkeCompanion.ReachRel φ (X.faceMap x) (X.faceMap y) ↔
          ∃ p : UpDownPath (X.faceMap x) (X.faceMap y),
            p.InteriorIn (X.kripkeCompanion.eval φ) :=
        (X.kripkeCompanion.reachRel_tfae (X.faceMap x) (X.faceMap y) φ).out 1 2
      obtain ⟨p, hp⟩ := hiff.1 hrel
      obtain ⟨π, hπ⟩ := (X.traversedFaces_iff_exists_upDownPath x y p.interiorSet).2 ⟨p, rfl⟩
      refine ⟨y, π, (ih₂ y).2 hτψ, fun t ht0 ht1 => (ih₁ (π t)).2 ?_⟩
      have hmem : X.faceMap (π t) ∈ p.interiorSet := by
        rw [← hπ]
        exact ⟨t, ht0, ht1, rfl⟩
      exact (AlexandroffModel.mem_eval _ _ _).1 ((p.interiorIn_iff_subset _).1 hp hmem)

end PolyhedralModel

/-! ### Counterexample to literal `{σ_1, ..., σ_n}` wording of Lemma `lemmUDS` (`main.tex:437`) -/

section CounterexampleAndWitness

/-- The unit 1-simplex in `ℝ¹` with vertices `0` and `(1)`, used both as a concrete non-vacuity
witness and as the counterexample to the literal `{σ_1, ..., σ_n}` indexing in `main.tex:437`. -/
noncomputable def unitIntervalComplex :
    Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 1)) := by
  let a : EuclideanSpace ℝ (Fin 1) := 0
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let abst : PreAbstractSimplicialComplex (EuclideanSpace ℝ (Fin 1)) :=
    { faces := {{a}, {b}, {a, b}}
      isRelLowerSet_faces := by
        intro s hs
        rcases hs with rfl | rfl | rfl
        · refine ⟨Finset.singleton_nonempty a, fun t ht hne => ?_⟩
          have : t = {a} := (Finset.subset_singleton_iff.1 ht).resolve_left hne.ne_empty
          exact Or.inl this
        · refine ⟨Finset.singleton_nonempty b, fun t ht hne => ?_⟩
          have : t = {b} := (Finset.subset_singleton_iff.1 ht).resolve_left hne.ne_empty
          exact Or.inr (Or.inl this)
        · refine ⟨⟨a, by simp⟩, fun t ht hne => ?_⟩
          have hmem : ∀ x ∈ t, x = a ∨ x = b := fun x hx => by
            simpa using ht hx
          by_cases ha : a ∈ t
          · by_cases hb : b ∈ t
            · right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨hmem x, by rintro (rfl | rfl) <;> assumption⟩
            · left; ext x; simp only [Finset.mem_singleton]
              exact ⟨fun hx => (hmem x hx).resolve_right (fun h => hb (h ▸ hx)),
                fun h => h ▸ ha⟩
          · right; left; ext x; simp only [Finset.mem_singleton]
            refine ⟨fun hx => (hmem x hx).resolve_left (fun h => ha (h ▸ hx)), fun h => ?_⟩
            obtain ⟨y, hy⟩ := hne
            have hyb : y = b := (hmem y hy).resolve_left (fun hya => ha (hya ▸ hy))
            exact h ▸ hyb ▸ hy }
  refine Geometry.SimplicialComplex.ofAffineIndependent abst ?_
  have hab : a ≠ b := by
    intro h
    have h0 : a 0 = b 0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => ⇑v) h) 0
    have : (0 : ℝ) = 1 := h0
    norm_num at this
  have hind2 : AffineIndependent ℝ (fun i : Fin 2 => if i = 0 then a else b) := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 2)]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi : i = ⟨1, by decide⟩ := by
      rcases i with ⟨⟨_ | _ | _⟩, hne⟩
      · exact absurd rfl hne
      · rfl
      · omega
    subst hi
    simp only [↓reduceIte] at hg
    have hsum : ∑ j : {x : Fin 2 // x ≠ 0}, g j • ((if j.1 = 0 then a else b) -ᵥ a) =
        g ⟨1, by decide⟩ • (b - a) := by
      rw [Finset.sum_eq_single ⟨1, by decide⟩]
      · simp [vsub_eq_sub]
      · intro j _ hj
        exfalso; apply hj
        rcases j with ⟨⟨_ | _ | _⟩, hne⟩
        · exact absurd rfl hne
        · rfl
        · omega
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, sub_zero] at hg
    have hba : b ≠ 0 := hab.symm
    exact (smul_eq_zero.1 hg).resolve_right hba
  have hsub : (⋃ s ∈ abst.faces, (s : Set (EuclideanSpace ℝ (Fin 1)))) ⊆
      Set.range (fun i : Fin 2 => if i = 0 then a else b) := by
    intro x hx
    simp only [abst, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_coe] at hx
    rcases hx with ⟨_, (rfl | rfl | rfl), hx⟩
    · simp only [Finset.mem_singleton] at hx; exact ⟨0, by simp [hx]⟩
    · simp only [Finset.mem_singleton] at hx; exact ⟨1, by simp [hx]⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  exact hind2.range.mono hsub

/-- **Counterexample to the literal `{σ_1, ..., σ_n}` wording of Lemma `lemmUDS`**
(`main.tex:435-437`): on the 1-simplex `e = {0, (1)}` in `ℝ¹` with endpoints `x = 0`, `y = (1)`,
and `N = {e}`, there is a topological path from `x` to `y` traversing precisely `N` (and in
particular traversing all elements of `N`), yet NO up-down path `(σ_0, ..., σ_n)` from `ς(x)` to
`ς(y)` satisfies `N = {σ_1, ..., σ_n}` (since `σ_n = ς(y) = {(1)} ∉ N`). -/
theorem lemmUDS_literal_counterexample :
    ∃ (X : PolyhedralModel 1 Unit) (x y : X.complex.space) (N : Set X.complex.faces),
      (∃ π : Path x y, X.traversedFaces π = N ∧ N ⊆ X.traversedFaces π) ∧
      ∀ p : UpDownPath (X.faceMap x) (X.faceMap y),
        {σ | ∃ i : Fin (2 * p.halfLen + 1), 0 < i.1 ∧ p.pts i = σ} ≠ N := by
  let a : EuclideanSpace ℝ (Fin 1) := 0
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hfin : unitIntervalComplex.faces.Finite :=
    ((Set.finite_singleton _).insert _).insert _
  let X : PolyhedralModel 1 Unit :=
    { complex := unitIntervalComplex
      finite_faces := hfin
      val := fun _ => Set.univ }
  have ha_face : ({a} : Finset _) ∈ X.complex.faces := Or.inl rfl
  have hb_face : ({b} : Finset _) ∈ X.complex.faces := Or.inr (Or.inl rfl)
  have hab_face : ({a, b} : Finset _) ∈ X.complex.faces := Or.inr (Or.inr rfl)
  have ha_sp : a ∈ X.complex.space :=
    X.complex.subset_space ha_face (by simp)
  have hb_sp : b ∈ X.complex.space :=
    X.complex.subset_space hb_face (by simp)
  let x : X.complex.space := ⟨a, ha_sp⟩
  let y : X.complex.space := ⟨b, hb_sp⟩
  let σa : X.complex.faces := ⟨{a}, ha_face⟩
  let σb : X.complex.faces := ⟨{b}, hb_face⟩
  let σab : X.complex.faces := ⟨{a, b}, hab_face⟩
  have hx : X.faceMap x = σa := by
    rw [X.faceMap_eq_iff, simplexRelInterior, Finset.coe_singleton, convexHull_singleton,
      intrinsicInterior_singleton]
    rfl
  have hy : X.faceMap y = σb := by
    rw [X.faceMap_eq_iff, simplexRelInterior, Finset.coe_singleton, convexHull_singleton,
      intrinsicInterior_singleton]
    rfl
  have hle_a : σa ≤ σab := by
    intro z hz
    simp only [σa, σab, Finset.mem_singleton] at hz ⊢
    exact Finset.mem_insert.2 (Or.inl hz)
  have hle_b : σb ≤ σab := by
    intro z hz
    simp only [σb, σab, Finset.mem_singleton] at hz ⊢
    exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 hz))
  refine ⟨X, x, y, {σab}, ?_, ?_⟩
  · have hup : ∃ p : UpDownPath (X.faceMap x) (X.faceMap y), p.interiorSet = {σab} :=
      ⟨UpDownPath.single (hx ▸ hle_a) (hy ▸ hle_b), UpDownPath.interiorSet_single _ _⟩
    obtain ⟨π, hπ⟩ := (X.traversedFaces_iff_exists_upDownPath x y {σab}).2 hup
    exact ⟨π, hπ, hπ.symm.subset⟩
  · intro p hEq
    have hmem : X.faceMap y ∈ {σ | ∃ i : Fin (2 * p.halfLen + 1), 0 < i.1 ∧ p.pts i = σ} :=
      ⟨⟨2 * p.halfLen, by omega⟩, by have := p.halfLen_pos; dsimp; omega, p.end_eq⟩
    rw [hEq, Set.mem_singleton_iff, hy] at hmem
    have hcard : ({b} : Finset (EuclideanSpace ℝ (Fin 1))).card = ({a, b} : Finset _).card :=
      congrArg Finset.card (congrArg Subtype.val hmem)
    have hab : a ≠ b := by
      intro h
      have h0 : a 0 = b 0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => ⇑v) h) 0
      have : (0 : ℝ) = 1 := h0
      norm_num at this
    simp [Finset.card_pair hab] at hcard

end CounterexampleAndWitness

end Papers.arxiv_2406_16056


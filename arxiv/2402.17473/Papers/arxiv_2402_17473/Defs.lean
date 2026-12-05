module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi, "A new class of
   bi-transversal matroids", arXiv:2402.17473, https://arxiv.org/abs/2402.17473. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.GenericMatrix
public import PaperLib.Combinatorics.Matroid.Intersection
public import Mathlib.Combinatorics.Graph.Delete

import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Graphical Bi-Transversal Matroids (`arXiv:2402.17473`)

Core objects, predicates, and API lemmas for Mahdi Ebrahimi, *A new class of bi-transversal
matroids* (`a-new-class.tex`, `arXiv:2402.17473`), built over
`Mathlib.Combinatorics.Graph`, `TauCeti.Combinatorics.Graph.Orientation`,
`PaperLib.Combinatorics.Graph.Degree`, and `PaperLib.Combinatorics.Matroid`.

## Main declarations

- `IsTransversalMatroid`, `IsBiTransversalMatroid`: transversal and bi-transversal matroids via
  `Matroid.transversalMatroid`, closed under deletion and matroid isomorphism.
- `groundSet`: ground set `S_G = {(v, i) ∈ V(G) × ℕ | 1 ≤ i ≤ G.degree v}`, with finiteness
  and `groundSet_ncard : (groundSet G).ncard = 2 * E(G).ncard`.
- `alphaVec`, `perfectSet`, `IsPerfectSubset`: `α`-vectors `α(X)` and perfect subsets `S_G(W)`.
- `IsLabeling`, `labelingHeight`, `maxLabelingHeight`: graph labelings `φ : E(G) → Option α`
  with respect to `m : α → ℕ`, height `Hei(φ)`, and maximum height `r_G(X)`.
- `edgeFamily`, `TM`, `TMDelete`, `restrictedEdgeFamily`, `IsGraphicalTransversal`: the
  transversal matroid `TM(G)`, deletions `TM(G, W)`, and graphical transversal matroids.
- `outdegreeRel`, `OutdegreeClass`, `OutdegreeClass.outdegree`, `outdegreeTuples`: orientation
  equivalence classes `D^+(G)` by outdegree sequence.

## Source correspondence

- Section 1 (`a-new-class.tex`, lines 49–95):
  - Transversal & bi-transversal matroids (`IsTransversalMatroid`, `IsBiTransversalMatroid`).
  - Labelings and heights (`IsLabeling`, `labelingHeight`).
  - Ground set `S`, `α`-vectors, and perfect subsets (`groundSet`, `alphaVec`, `perfectSet`,
    `IsPerfectSubset`).
  - Rank formula `r(X)` and notation `TM(G)`, `TM(G, W)`, graphical transversal matroids
    (`maxLabelingHeight`, `TM`, `TMDelete`, `IsGraphicalTransversal`).
  - Orientations, outdegrees, and `D^+(G)` (`OutdegreeClass`, `outdegreeTuples`).
-/

public section

open Set Function
open scoped Graph Matroid

namespace Papers.arxiv_2402_17473

/-! ### 1. Transversal and Bi-Transversal Matroids -/

section TransversalMatroids

variable {γ : Type*}

/-- A matroid `M : Matroid γ` is *transversal* if it admits a presentation by finitely many
subsets of its ambient type, i.e., `M = Matroid.transversalMatroid M.E A` for some `n : ℕ` and
`A : Fin n → Set γ`. -/
def IsTransversalMatroid (M : Matroid γ) : Prop :=
  ∃ (n : ℕ) (A : Fin n → Set γ), M = Matroid.transversalMatroid M.E A

/-- Unfolded definition of `IsTransversalMatroid`. -/
lemma isTransversalMatroid_def (M : Matroid γ) :
    IsTransversalMatroid M ↔ ∃ (n : ℕ) (A : Fin n → Set γ), M = Matroid.transversalMatroid M.E A :=
  Iff.rfl

/-- Any matroid presented by a family indexed over an arbitrary `[Finite ι]` type is
transversal. -/
lemma IsTransversalMatroid.of_family {ι : Type*} [Finite ι] {M : Matroid γ} (A : ι → Set γ)
    (h : M = Matroid.transversalMatroid M.E A) : IsTransversalMatroid M := by
  let e : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  refine ⟨Nat.card ι, A ∘ e, ?_⟩
  rw [h]
  refine Matroid.ext_indep rfl fun I _ ↦ ?_
  simp only [Matroid.transversalMatroid_indep_iff, Matroid.isPartialTransversal_def]
  constructor
  · rintro ⟨hIE, g, hg, hmem⟩
    exact ⟨hIE, e.symm ∘ g, e.symm.injective.comp hg, fun x ↦ by simpa [e] using hmem x⟩
  · rintro ⟨hIE, g, hg, hmem⟩
    exact ⟨hIE, e ∘ g, e.injective.comp hg, fun x ↦ hmem x⟩

/-- Deleting a subset `D` from a transversal matroid `Matroid.transversalMatroid E A` yields
`Matroid.transversalMatroid (E \ D) A`. -/
@[simp]
lemma transversalMatroid_delete {ι : Type*} [Finite ι] (E D : Set γ) (A : ι → Set γ) :
    (Matroid.transversalMatroid E A) ＼ D = Matroid.transversalMatroid (E \ D) A := by
  refine Matroid.ext_indep rfl fun I (hI : I ⊆ E \ D) ↦ ?_
  rw [Matroid.delete_indep_iff, Matroid.transversalMatroid_indep_iff,
    Matroid.transversalMatroid_indep_iff]
  have hIE : I ⊆ E := hI.trans sdiff_subset
  have hdisj : Disjoint I D := disjoint_sdiff_left.mono_left hI
  tauto

/-- Deletion preserves the property of being a transversal matroid. -/
lemma IsTransversalMatroid.delete {M : Matroid γ} (hM : IsTransversalMatroid M) (D : Set γ) :
    IsTransversalMatroid (M ＼ D) := by
  obtain ⟨n, A, hA⟩ := hM
  refine ⟨n, A, ?_⟩
  conv_lhs => rw [hA]
  rw [transversalMatroid_delete, Matroid.delete_ground]

private lemma mem_iso_image_iff {γ δ : Type*} {M : Matroid γ} {N : Matroid δ}
    (e : M.Iso N) (X : Set γ) (y : δ) :
    y ∈ e.image X ↔ ∃ hy : y ∈ N.E, (e.toEquiv.symm ⟨y, hy⟩).1 ∈ X := by
  rw [Matroid.Iso.image_def]
  refine ⟨?_, fun ⟨hy, hxX⟩ ↦ ⟨⟨y, hy⟩, ⟨e.toEquiv.symm ⟨y, hy⟩, hxX, by simp⟩, rfl⟩⟩
  rintro ⟨⟨y', hy'⟩, ⟨a, haX, hy'_eq⟩, rfl⟩
  refine ⟨hy', ?_⟩
  rw [← hy'_eq, e.toEquiv.symm_apply_apply]
  exact haX

/-- Matroid isomorphism preserves `IsTransversalMatroid`. -/
lemma IsTransversalMatroid.of_iso {δ : Type*} {M : Matroid γ} {N : Matroid δ}
    (e : M.Iso N) (hM : IsTransversalMatroid M) : IsTransversalMatroid N := by
  obtain ⟨n, A, hA⟩ := hM
  refine ⟨n, fun i ↦ e.image (A i), ?_⟩
  refine Matroid.ext_indep rfl fun I (hIN : I ⊆ N.E) ↦ ?_
  rw [Matroid.transversalMatroid_indep_iff, and_iff_right hIN]
  have hI_symm : e.symm.image I ⊆ M.E := e.symm.image_subset_ground I
  have hind : N.Indep I ↔ M.Indep (e.symm.image I) :=
    (e.symm.indep_image_iff hIN).symm
  have hM_ind : M.Indep (e.symm.image I) ↔ Matroid.IsPartialTransversal A (e.symm.image I) := by
    let J : Set γ := e.symm.image I
    change M.Indep J ↔ Matroid.IsPartialTransversal A J
    have hJE : J ⊆ M.E := hI_symm
    conv_lhs => rw [hA]
    rw [Matroid.transversalMatroid_indep_iff, and_iff_right hJE]
  rw [hind, hM_ind]
  simp only [Matroid.isPartialTransversal_def]
  constructor
  · rintro ⟨g, hg, hmem⟩
    let f : I → e.symm.image I := fun y ↦
      ⟨(e.toEquiv.symm ⟨y.1, hIN y.2⟩).1,
        (mem_iso_image_iff e.symm I _).mpr ⟨(e.toEquiv.symm ⟨y.1, hIN y.2⟩).2, by
          simp [Matroid.Iso.symm_toEquiv, y.2]⟩⟩
    have hf_inj : Injective f := fun y₁ y₂ h ↦ by
      have h1 : (f y₁ : γ) = (f y₂ : γ) := congr_arg Subtype.val h
      have h2 := e.toEquiv.symm.injective (Subtype.ext h1)
      have h3 : (⟨y₁.1, hIN y₁.2⟩ : N.E).1 = (⟨y₂.1, hIN y₂.2⟩ : N.E).1 :=
        congr_arg Subtype.val h2
      exact Subtype.ext h3
    refine ⟨g ∘ f, hg.comp hf_inj, fun y ↦ ?_⟩
    rw [mem_iso_image_iff]
    exact ⟨hIN y.2, hmem (f y)⟩
  · rintro ⟨g, hg, hmem⟩
    let f : e.symm.image I → I := fun x ↦
      ⟨(e.toEquiv ⟨x.1, hI_symm x.2⟩).1, by
        obtain ⟨hx, hxI⟩ := (mem_iso_image_iff e.symm I x.1).mp x.2
        simpa [Matroid.Iso.symm_toEquiv] using hxI⟩
    have hf_inj : Injective f := fun x₁ x₂ h ↦ by
      have h1 : (f x₁ : δ) = (f x₂ : δ) := congr_arg Subtype.val h
      have h2 := e.toEquiv.injective (Subtype.ext h1)
      have h3 : (⟨x₁.1, hI_symm x₁.2⟩ : M.E).1 = (⟨x₂.1, hI_symm x₂.2⟩ : M.E).1 :=
        congr_arg Subtype.val h2
      exact Subtype.ext h3
    refine ⟨g ∘ f, hg.comp hf_inj, fun x ↦ ?_⟩
    obtain ⟨hy, hxA⟩ := (mem_iso_image_iff e (A (g (f x))) (f x).1).mp (hmem (f x))
    have hsub : (⟨(f x).1, hy⟩ : N.E) = e.toEquiv ⟨x.1, hI_symm x.2⟩ := Subtype.ext rfl
    simpa [hsub] using hxA

/-- A matroid `M` is *bi-transversal* if both `M` and its dual `M✶` are transversal. -/
def IsBiTransversalMatroid (M : Matroid γ) : Prop :=
  IsTransversalMatroid M ∧ IsTransversalMatroid M✶

/-- Logical characterization of `IsBiTransversalMatroid`. -/
@[simp, grind =]
lemma isBiTransversalMatroid_iff (M : Matroid γ) :
    IsBiTransversalMatroid M ↔ IsTransversalMatroid M ∧ IsTransversalMatroid M✶ :=
  Iff.rfl

/-- Duality preserves `IsBiTransversalMatroid`. -/
lemma IsBiTransversalMatroid.dual {M : Matroid γ} (hM : IsBiTransversalMatroid M) :
    IsBiTransversalMatroid M✶ :=
  ⟨hM.2, by simpa using hM.1⟩

/-- Matroid isomorphism preserves `IsBiTransversalMatroid`. -/
lemma IsBiTransversalMatroid.of_iso {δ : Type*} {M : Matroid γ} {N : Matroid δ}
    (e : M.Iso N) (hM : IsBiTransversalMatroid M) : IsBiTransversalMatroid N :=
  ⟨hM.1.of_iso e, hM.2.of_iso e.dual⟩

end TransversalMatroids

/-! ### 2. Ground Set `S_G`, `α`-Vectors, and Perfect Subsets -/

section GroundSetAndAlpha

variable {α : Type*} {β : Type*}

/-- The ground set `S_G = {(v, i) ∈ V(G) × ℕ | 1 ≤ i ≤ G.degree v}` associated to a
multigraph `G`. -/
def groundSet (G : Graph α β) : Set (α × ℕ) :=
  {p | p.1 ∈ V(G) ∧ 1 ≤ p.2 ∧ p.2 ≤ G.degree p.1}

/-- Unfolded membership in `groundSet G`. -/
@[simp, grind =]
lemma mem_groundSet (G : Graph α β) (p : α × ℕ) :
    p ∈ groundSet G ↔ p.1 ∈ V(G) ∧ 1 ≤ p.2 ∧ p.2 ≤ G.degree p.1 :=
  Iff.rfl

/-- For a vertex `v`, the second-coordinate fiber of `groundSet G` over `v`. -/
private lemma groundSet_fiber_eq (G : Graph α β) {v : α} (hv : v ∈ V(G)) :
    {i : ℕ | (v, i) ∈ groundSet G} = Set.Icc 1 (G.degree v) := by
  ext i
  simp [hv]

/-- When `V(G)` is finite, `groundSet G` is finite. -/
lemma groundSet_finite (G : Graph α β) [Finite V(G)] :
    (groundSet G).Finite := by
  have hsub : groundSet G ⊆
      ⋃ (v : V(G)), (fun i ↦ (v.1, i)) '' Set.Icc 1 (G.degree v.1) := by
    rintro ⟨v, i⟩ ⟨hv, h1, h2⟩
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, i, ⟨h1, h2⟩, rfl⟩
  exact (finite_iUnion fun (v : V(G)) ↦ (Set.finite_Icc 1 (G.degree v.1)).image _).subset hsub

/-- When `V(G)` and `E(G)` are finite, `(groundSet G).ncard = 2 * E(G).ncard`. -/
lemma groundSet_ncard (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    (groundSet G).ncard = 2 * E(G).ncard := by
  classical
  cases nonempty_fintype V(G)
  have hEq : groundSet G =
      ((Finset.univ.sigma fun v : V(G) ↦ Finset.Icc 1 (G.degree v.1)).image
        (fun x : Σ _ : V(G), ℕ ↦ (x.1.1, x.2)) : Set (α × ℕ)) := by
    ext ⟨v, i⟩
    simp only [mem_groundSet, Finset.mem_coe, Finset.mem_image, Finset.mem_sigma,
      Finset.mem_univ, Finset.mem_Icc, true_and, Sigma.exists]
    exact ⟨fun ⟨hv, h1, h2⟩ ↦ ⟨⟨v, hv⟩, i, ⟨h1, h2⟩, rfl⟩,
      fun ⟨⟨u, hu⟩, j, ⟨h1, h2⟩, heq⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hu, h1, h2⟩⟩
  have hinj : Injective (fun x : Σ _ : V(G), ℕ ↦ (x.1.1, x.2)) := by
    rintro ⟨⟨u, hu⟩, i⟩ ⟨⟨w, hw⟩, j⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  rw [hEq, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_sigma]
  simp only [Nat.card_Icc, add_tsub_cancel_right]
  exact G.sum_degree_eq_two_mul_ncard_edgeSet

/-- The `α`-vector `α(X)` of a subset `X ⊆ S_G`, sending `v` to `|{i | (v, i) ∈ X}|`. -/
noncomputable def alphaVec (X : Set (α × ℕ)) (v : α) : ℕ :=
  {i : ℕ | (v, i) ∈ X}.ncard

/-- Definitional unfolding of `alphaVec`. -/
lemma alphaVec_def (X : Set (α × ℕ)) (v : α) :
    alphaVec X v = {i : ℕ | (v, i) ∈ X}.ncard :=
  (rfl)

/-- For any `X ⊆ groundSet G`, the fiber `{i | (v, i) ∈ X}` is finite. -/
lemma finite_fiber_of_subset_groundSet {G : Graph α β} {X : Set (α × ℕ)}
    (hX : X ⊆ groundSet G) (v : α) : {i : ℕ | (v, i) ∈ X}.Finite := by
  refine (Set.finite_Icc 1 (G.degree v)).subset fun i hi ↦ ?_
  have hmem := hX hi
  exact ⟨hmem.2.1, hmem.2.2⟩

/-- For `X ⊆ groundSet G`, `alphaVec X v ≤ G.degree v`, and `alphaVec X v = 0` off `V(G)`. -/
lemma alphaVec_le_degree {G : Graph α β} {X : Set (α × ℕ)} (hX : X ⊆ groundSet G) (v : α) :
    alphaVec X v ≤ G.degree v := by
  rw [alphaVec_def]
  have hsub : {i : ℕ | (v, i) ∈ X} ⊆ Set.Icc 1 (G.degree v) := fun i hi ↦
    ⟨(hX hi).2.1, (hX hi).2.2⟩
  exact (Set.ncard_le_ncard hsub (Set.finite_Icc 1 (G.degree v))).trans_eq
    (by simp [Set.ncard_eq_toFinset_card'])

/-- `alphaVec (groundSet G) v = G.degree v` for every `v ∈ V(G)`. -/
@[simp]
lemma alphaVec_groundSet (G : Graph α β) {v : α} (hv : v ∈ V(G)) :
    alphaVec (groundSet G) v = G.degree v := by
  rw [alphaVec_def, groundSet_fiber_eq G hv]
  simp [Set.ncard_eq_toFinset_card']

/-- For `B ⊆ groundSet G`, `alphaVec (groundSet G \ B) v + alphaVec B v = G.degree v` at
`v ∈ V(G)`. -/
lemma alphaVec_sdiff_add_alphaVec {G : Graph α β} {B : Set (α × ℕ)} (hB : B ⊆ groundSet G)
    {v : α} (hv : v ∈ V(G)) :
    alphaVec (groundSet G \ B) v + alphaVec B v = G.degree v := by
  have hdisj : Disjoint {i : ℕ | (v, i) ∈ groundSet G \ B} {i : ℕ | (v, i) ∈ B} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2
  have hunion : {i : ℕ | (v, i) ∈ groundSet G \ B} ∪ {i : ℕ | (v, i) ∈ B} =
      Set.Icc 1 (G.degree v) := by
    ext i
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, mem_groundSet, Set.mem_Icc]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rintro (⟨⟨_, h1, h2⟩, _⟩ | hiB)
      · exact ⟨h1, h2⟩
      · exact ⟨(hB hiB).2.1, (hB hiB).2.2⟩
    · by_cases hiB : (v, i) ∈ B
      · exact Or.inr hiB
      · exact Or.inl ⟨⟨hv, h1, h2⟩, hiB⟩
  rw [alphaVec_def, alphaVec_def,
    ← Set.ncard_union_eq hdisj (finite_fiber_of_subset_groundSet Set.sdiff_subset v)
      (finite_fiber_of_subset_groundSet hB v),
    hunion]
  simp [Set.ncard_eq_toFinset_card']

/-- The perfect subset `S_G(W) = {(v, i) ∈ (V(G) ∩ W) × ℕ | 1 ≤ i ≤ G.degree v}`. -/
def perfectSet (G : Graph α β) (W : Set α) : Set (α × ℕ) :=
  {p | p.1 ∈ V(G) ∧ p.1 ∈ W ∧ 1 ≤ p.2 ∧ p.2 ≤ G.degree p.1}

/-- Membership characterization for `perfectSet G W`. -/
@[simp, grind =]
lemma mem_perfectSet (G : Graph α β) (W : Set α) (p : α × ℕ) :
    p ∈ perfectSet G W ↔ p.1 ∈ V(G) ∧ p.1 ∈ W ∧ 1 ≤ p.2 ∧ p.2 ≤ G.degree p.1 :=
  Iff.rfl

/-- Every perfect subset `perfectSet G W` is contained in `groundSet G`. -/
lemma perfectSet_subset_groundSet (G : Graph α β) (W : Set α) :
    perfectSet G W ⊆ groundSet G := fun _ h ↦
  ⟨h.1, h.2.2⟩

/-- `perfectSet G ∅ = ∅`. -/
@[simp]
lemma perfectSet_empty (G : Graph α β) : perfectSet G ∅ = ∅ := by
  ext p
  simp

/-- `perfectSet G V(G) = groundSet G`. -/
@[simp]
lemma perfectSet_vertexSet (G : Graph α β) : perfectSet G V(G) = groundSet G := by
  ext p
  simp [and_self_left]

/-- `groundSet G \ perfectSet G W = perfectSet G (V(G) \ W)`. -/
lemma groundSet_sdiff_perfectSet (G : Graph α β) (W : Set α) :
    groundSet G \ perfectSet G W = perfectSet G (V(G) \ W) := by
  ext p
  simp only [Set.mem_sdiff, mem_groundSet, mem_perfectSet]
  tauto

/-- Value of `alphaVec (perfectSet G W) v` when `v ∈ V(G)` and `v ∈ W`. -/
@[simp]
lemma alphaVec_perfectSet_of_mem {G : Graph α β} {W : Set α} {v : α}
    (hv : v ∈ V(G)) (hw : v ∈ W) :
    alphaVec (perfectSet G W) v = G.degree v := by
  rw [alphaVec_def]
  have hfib : {i : ℕ | (v, i) ∈ perfectSet G W} = Set.Icc 1 (G.degree v) := by
    ext i
    simp [hv, hw]
  rw [hfib]
  simp [Set.ncard_eq_toFinset_card']

/-- Value of `alphaVec (perfectSet G W) v` when `v ∉ V(G) ∩ W`. -/
lemma alphaVec_perfectSet_of_notMem {G : Graph α β} {W : Set α} {v : α}
    (h : ¬ (v ∈ V(G) ∧ v ∈ W)) :
    alphaVec (perfectSet G W) v = 0 := by
  rw [alphaVec_def]
  have hfib : {i : ℕ | (v, i) ∈ perfectSet G W} = ∅ := by
    ext i
    simp only [Set.mem_ofPred_eq, mem_perfectSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro hv hw
    exact (h ⟨hv, hw⟩).elim
  rw [hfib, Set.ncard_empty]

/-- A subset `X ⊆ S_G` is a *perfect subset* if `X = S_G(W)` for some `W ⊆ V(G)`. -/
def IsPerfectSubset (G : Graph α β) (X : Set (α × ℕ)) : Prop :=
  ∃ W ⊆ V(G), X = perfectSet G W

/-- Unfolded definition of `IsPerfectSubset`. -/
lemma isPerfectSubset_def (G : Graph α β) (X : Set (α × ℕ)) :
    IsPerfectSubset G X ↔ ∃ W ⊆ V(G), X = perfectSet G W :=
  Iff.rfl

/-- Every `perfectSet G W` is a perfect subset (represented by `W ∩ V(G) ⊆ V(G)`). -/
lemma isPerfectSubset_perfectSet (G : Graph α β) (W : Set α) :
    IsPerfectSubset G (perfectSet G W) :=
  ⟨W ∩ V(G), inter_subset_right, by ext p; simp; tauto⟩

end GroundSetAndAlpha

/-! ### 3. Labelings, Heights, and `r_G(X)` -/

section Labeling

variable {α : Type*} {β : Type*}

/-- A map `φ : E(G) → Option α` is a *labeling of `G` with respect to `m : α → ℕ`* if every
assigned vertex `v` (`φ e = some v`) is incident to `e`, and each vertex `v ∈ V(G)` is assigned
to at most `m v` edges (`encard`-bounded). -/
def IsLabeling (G : Graph α β) (m : α → ℕ) (φ : E(G) → Option α) : Prop :=
  (∀ e v, φ e = some v → G.Inc e.1 v) ∧
    (∀ v ∈ V(G), {e : E(G) | φ e = some v}.encard ≤ m v)

/-- Unfolded characterization of `IsLabeling`. -/
lemma isLabeling_def (G : Graph α β) (m : α → ℕ) (φ : E(G) → Option α) :
    IsLabeling G m φ ↔
      (∀ e v, φ e = some v → G.Inc e.1 v) ∧
        (∀ v ∈ V(G), {e : E(G) | φ e = some v}.encard ≤ m v) :=
  Iff.rfl

/-- Characterization of `IsLabeling` in terms of `Set.ncard` when `E(G)` is finite. -/
lemma isLabeling_iff_ncard {G : Graph α β} [Finite E(G)] {m : α → ℕ} {φ : E(G) → Option α} :
    IsLabeling G m φ ↔
      (∀ e v, φ e = some v → G.Inc e.1 v) ∧
        (∀ v ∈ V(G), {e : E(G) | φ e = some v}.ncard ≤ m v) := by
  rw [isLabeling_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [← (Set.toFinite {e : E(G) | φ e = some v}).cast_ncard_eq, Nat.cast_le]

/-- The constant-`none` (`∞`) map is always a labeling with respect to any `m`. -/
@[simp]
lemma isLabeling_none (G : Graph α β) (m : α → ℕ) :
    IsLabeling G m (fun _ ↦ none) :=
  ⟨fun _ _ h ↦ by simp at h, fun _ _ ↦ by simp⟩

/-- The *height* `Hei(φ)` of a labeling `φ : E(G) → Option α` is the number of edges not mapped
to `none` (`∞`). -/
noncomputable def labelingHeight (G : Graph α β) (φ : E(G) → Option α) : ℕ :=
  {e : E(G) | (φ e).isSome}.ncard

/-- Definitional unfolding of `labelingHeight`. -/
lemma labelingHeight_def (G : Graph α β) (φ : E(G) → Option α) :
    labelingHeight G φ = {e : E(G) | (φ e).isSome}.ncard :=
  (rfl)

/-- The constant-`none` labeling has height `0`. -/
@[simp]
lemma labelingHeight_none (G : Graph α β) : labelingHeight G (fun _ ↦ none) = 0 := by
  simp [labelingHeight_def]

/-- When `E(G)` is finite, `labelingHeight G φ ≤ E(G).ncard`. -/
lemma labelingHeight_le_ncard {G : Graph α β} [Finite E(G)] (φ : E(G) → Option α) :
    labelingHeight G φ ≤ E(G).ncard := by
  cases nonempty_fintype E(G)
  rw [labelingHeight_def]
  calc
    {e : E(G) | (φ e).isSome}.ncard ≤ (Set.univ : Set E(G)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = E(G).ncard := by simp [Set.fintypeCard_eq_ncard]

/-- Summing fiber sizes over `v : V(G)` recovers `labelingHeight G φ` for any labeling `φ`. -/
lemma sum_fiber_ncard_eq_labelingHeight {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {m : α → ℕ} {φ : E(G) → Option α} (hφ : IsLabeling G m φ) :
    ∑ v ∈ (Set.toFinite (Set.univ : Set V(G))).toFinset,
      {e : E(G) | φ e = some v.1}.ncard = labelingHeight G φ := by
  classical
  cases nonempty_fintype E(G)
  rw [labelingHeight_def, Set.ncard_eq_toFinset_card']
  have hpart : ∀ e : E(G), (φ e).isSome ↔
      ∃ v ∈ (Set.toFinite (Set.univ : Set V(G))).toFinset, φ e = some v.1 := by
    intro e
    constructor
    · intro h
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
      exact ⟨⟨v, (hφ.1 e v hv).vertex_mem⟩, by simp, hv⟩
    · rintro ⟨v, -, hv⟩
      simp [hv]
  have hcard : ({e : E(G) | (φ e).isSome} : Set E(G)).toFinset =
      (Set.toFinite (Set.univ : Set V(G))).toFinset.biUnion
        fun v : V(G) ↦ Finset.univ.filter fun e : E(G) ↦ φ e = some v.1 := by
    ext e
    simp [hpart e]
  rw [hcard, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext e
    simp
  · intro u _ w _ huw
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e heu hew
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heu hew
    exact huw (Subtype.ext (Option.some.inj (heu.symm.trans hew)))

/-- The maximum-height function `r_G(X) := max {Hei(φ) | φ is a labeling of G wrt α(X)}`. -/
noncomputable def maxLabelingHeight (G : Graph α β) (X : Set (α × ℕ)) : ℕ :=
  sSup {h : ℕ | ∃ φ, IsLabeling G (alphaVec X) φ ∧ labelingHeight G φ = h}

/-- Definitional unfolding of `maxLabelingHeight`. -/
lemma maxLabelingHeight_def (G : Graph α β) (X : Set (α × ℕ)) :
    maxLabelingHeight G X =
      sSup {h : ℕ | ∃ φ, IsLabeling G (alphaVec X) φ ∧ labelingHeight G φ = h} :=
  (rfl)

/-- Every labeling wrt `alphaVec X` has height at most `maxLabelingHeight G X` when `E(G)` is
finite. -/
lemma labelingHeight_le_maxLabelingHeight {G : Graph α β} [Finite E(G)] (X : Set (α × ℕ))
    {φ : E(G) → Option α} (hφ : IsLabeling G (alphaVec X) φ) :
    labelingHeight G φ ≤ maxLabelingHeight G X := by
  rw [maxLabelingHeight_def]
  refine le_csSup ⟨E(G).ncard, ?_⟩ ⟨φ, hφ, rfl⟩
  rintro h ⟨ψ, -, rfl⟩
  exact labelingHeight_le_ncard ψ

/-- When `E(G)` is finite, `maxLabelingHeight G X` is attained by some labeling wrt `alphaVec X`. -/
lemma exists_isLabeling_height_eq_maxLabelingHeight (G : Graph α β) [Finite E(G)]
    (X : Set (α × ℕ)) :
    ∃ φ : E(G) → Option α,
      IsLabeling G (alphaVec X) φ ∧ labelingHeight G φ = maxLabelingHeight G X := by
  let S : Set ℕ := {h : ℕ | ∃ φ, IsLabeling G (alphaVec X) φ ∧ labelingHeight G φ = h}
  have hne : S.Nonempty := ⟨0, ⟨fun _ ↦ none, isLabeling_none G _, labelingHeight_none G⟩⟩
  have hbdd : BddAbove S := ⟨E(G).ncard, fun h ⟨ψ, _, hψ⟩ ↦ hψ ▸ labelingHeight_le_ncard ψ⟩
  exact Nat.sSup_mem hne hbdd

end Labeling

/-! ### 4. The Matroids `TM(G)` and `TM(G, W)` -/

section GraphicalTransversal

variable {α : Type*} {β : Type*}

/-- The edge family `A(e) = {(x, i) ∈ S_G | G.Inc e x}` for `e ∈ E(G)`. -/
def edgeFamily (G : Graph α β) (e : E(G)) : Set (α × ℕ) :=
  {p ∈ groundSet G | G.Inc e.1 p.1}

/-- Membership characterization for `edgeFamily G e`. -/
@[simp, grind =]
lemma mem_edgeFamily (G : Graph α β) (e : E(G)) (p : α × ℕ) :
    p ∈ edgeFamily G e ↔ p ∈ groundSet G ∧ G.Inc e.1 p.1 :=
  Iff.rfl

/-- Every `edgeFamily G e` is contained in `groundSet G`. -/
lemma edgeFamily_subset_groundSet (G : Graph α β) (e : E(G)) :
    edgeFamily G e ⊆ groundSet G := fun _ h ↦ h.1

/-- The transversal matroid `TM(G)` on ground set `S_G` presented by `(A(e), e ∈ E(G))`. -/
def TM (G : Graph α β) [Finite E(G)] : Matroid (α × ℕ) :=
  Matroid.transversalMatroid (groundSet G) (edgeFamily G)

/-- Definitional unfolding of `TM G`. -/
lemma TM_def (G : Graph α β) [Finite E(G)] :
    TM G = Matroid.transversalMatroid (groundSet G) (edgeFamily G) :=
  (rfl)

/-- Ground set of `TM G`. -/
@[simp, grind =]
lemma TM_ground (G : Graph α β) [Finite E(G)] : (TM G).E = groundSet G :=
  Matroid.transversalMatroid_ground _ _

/-- Independence characterization of `TM G`. -/
@[simp, grind =]
lemma TM_indep_iff (G : Graph α β) [Finite E(G)] {I : Set (α × ℕ)} :
    (TM G).Indep I ↔ I ⊆ groundSet G ∧ Matroid.IsPartialTransversal (edgeFamily G) I :=
  Matroid.transversalMatroid_indep_iff

/-- Every `TM G` on a finite-edge multigraph has finite rank. -/
instance instRankFiniteTM (G : Graph α β) [Finite E(G)] : (TM G).RankFinite := by
  rw [TM_def]
  infer_instance

/-- Every `TM G` on a finite multigraph is finite. -/
lemma TM_finite (G : Graph α β) [Finite V(G)] [Finite E(G)] : (TM G).Finite :=
  ⟨groundSet_finite G⟩

/-- Every `TM G` on a finite multigraph has finite ground set. -/
instance instFiniteTM (G : Graph α β) [Finite V(G)] [Finite E(G)] : (TM G).Finite :=
  TM_finite G

/-- The deleted matroid `TM(G, W) = TM(G) ＼ S_G(W)`. -/
def TMDelete (G : Graph α β) [Finite E(G)] (W : Set α) : Matroid (α × ℕ) :=
  TM G ＼ perfectSet G W

/-- Definitional unfolding of `TMDelete G W`. -/
lemma TMDelete_def (G : Graph α β) [Finite E(G)] (W : Set α) :
    TMDelete G W = TM G ＼ perfectSet G W :=
  (rfl)

/-- Every `TMDelete G W` on a finite-edge multigraph has finite rank. -/
instance instRankFiniteTMDelete (G : Graph α β) [Finite E(G)] (W : Set α) :
    (TMDelete G W).RankFinite := by
  rw [TMDelete_def]
  infer_instance

/-- Every `TMDelete G W` on a finite multigraph is finite. -/
instance instFiniteTMDelete (G : Graph α β) [Finite V(G)] [Finite E(G)] (W : Set α) :
    (TMDelete G W).Finite := by
  rw [TMDelete_def]
  infer_instance

/-- Ground set of `TMDelete G W`. -/
@[simp, grind =]
lemma TMDelete_ground (G : Graph α β) [Finite E(G)] (W : Set α) :
    (TMDelete G W).E = groundSet G \ perfectSet G W := by
  simp [TMDelete_def]

/-- `TMDelete G ∅ = TM G`. -/
@[simp]
lemma TMDelete_empty (G : Graph α β) [Finite E(G)] : TMDelete G ∅ = TM G := by
  simp [TMDelete_def]

/-- The restricted edge family `(A(e), e ∈ E(G[V \ W]))` for `G.deleteVerts W`. -/
def restrictedEdgeFamily (G : Graph α β) (W : Set α) (e : E(G.deleteVerts W)) : Set (α × ℕ) :=
  edgeFamily G ⟨e.1, (G.deleteVerts_le (X := W)).edgeSet_mono e.2⟩

/-- Every `restrictedEdgeFamily G W e` is contained in `groundSet G \ perfectSet G W`. -/
lemma restrictedEdgeFamily_subset_ground (G : Graph α β) (W : Set α)
    (e : E(G.deleteVerts W)) :
    restrictedEdgeFamily G W e ⊆ groundSet G \ perfectSet G W := by
  intro p hp
  refine ⟨hp.1, fun hW ↦ ?_⟩
  obtain ⟨y, hy⟩ := hp.2
  have hlink : G.IsLink e.1 p.1 y := hy
  obtain ⟨u, v, huv⟩ := (G.deleteVerts W).exists_isLink_of_mem_edgeSet e.2
  have huv' := (G.deleteVerts_isLink W).mp huv
  rcases hlink.left_eq_or_eq huv'.1 with rfl | rfl
  · exact huv'.2.1 hW.2.1
  · exact huv'.2.2 hW.2.1

/-- Membership characterization for `restrictedEdgeFamily G W e`. -/
@[simp]
lemma mem_restrictedEdgeFamily (G : Graph α β) (W : Set α) (e : E(G.deleteVerts W))
    (p : α × ℕ) :
    p ∈ restrictedEdgeFamily G W e ↔ p ∈ groundSet G ∧ (G.deleteVerts W).Inc e.1 p.1 := by
  simp only [restrictedEdgeFamily, mem_edgeFamily, and_congr_right_iff]
  intro _
  constructor
  · intro hinc
    obtain ⟨u, v, huv⟩ := (G.deleteVerts W).exists_isLink_of_mem_edgeSet e.2
    have huv' := (G.deleteVerts_isLink W).mp huv
    obtain ⟨y, hpy⟩ := hinc
    rcases hpy.eq_and_eq_or_eq_and_eq huv'.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv.inc_left
    · exact huv.inc_right
  · intro hinc
    exact hinc.mono (G.deleteVerts_le (X := W))

/-- A matroid `M : Matroid γ` is a *graphical transversal matroid* if there exist a finite
undirected multigraph `G` and `W ⊆ V(G)` such that `M ≅ TM(G, W)` or `M ≅ TM(G, W)✶`. -/
def IsGraphicalTransversal {γ : Type*} (M : Matroid γ) : Prop :=
  ∃ (α β : Type) (G : Graph α β) (_ : Finite V(G)) (_ : Finite E(G)) (W : Set α),
    W ⊆ V(G) ∧ (M.IsIso (TMDelete G W) ∨ M.IsIso (TMDelete G W)✶)

/-- Unfolded characterization of `IsGraphicalTransversal`. -/
lemma isGraphicalTransversal_def {γ : Type*} (M : Matroid γ) :
    IsGraphicalTransversal M ↔
      ∃ (α β : Type) (G : Graph α β) (_ : Finite V(G)) (_ : Finite E(G)) (W : Set α),
        W ⊆ V(G) ∧ (M.IsIso (TMDelete G W) ∨ M.IsIso (TMDelete G W)✶) :=
  Iff.rfl

end GraphicalTransversal

/-! ### 5. Orientations and Outdegree Equivalence Classes `D^+(G)` -/

section OutdegreeClasses

variable {α : Type*} {β : Type*}

/-- Outdegree of a vertex `v : V(G)` under an orientation `o : G.Orientation`, counted via
`Set.ncard` so no `Fintype` instance is required in the signature. -/
noncomputable def orientationOutdeg {G : Graph α β} (o : G.Orientation) (v : V(G)) : ℕ :=
  {e : E(G) | o.tail e = v}.ncard

/-- Definitional unfolding of `orientationOutdeg`. -/
lemma orientationOutdeg_def {G : Graph α β} (o : G.Orientation) (v : V(G)) :
    orientationOutdeg o v = {e : E(G) | o.tail e = v}.ncard :=
  (rfl)

/-- When `E(G)` has a `Fintype` instance, `orientationOutdeg o v` agrees with `TauCeti`'s
`o.outdegree v`. -/
@[simp]
lemma orientationOutdeg_eq_outdegree {G : Graph α β} (o : G.Orientation) [Fintype E(G)]
    (v : V(G)) : orientationOutdeg o v = o.outdegree v := by
  classical
  rw [orientationOutdeg, o.outdegree_def, Set.ncard_eq_toFinset_card']
  congr 1
  ext e
  simp

/-- Summing `orientationOutdeg o v` over `v : V(G)` equals `E(G).ncard` when `V(G)` and `E(G)`
are finite. -/
lemma sum_orientationOutdeg {G : Graph α β} (o : G.Orientation) [Finite V(G)] [Finite E(G)] :
    ∑ v ∈ (Set.toFinite (Set.univ : Set V(G))).toFinset, orientationOutdeg o v = E(G).ncard := by
  classical
  cases nonempty_fintype V(G)
  cases nonempty_fintype E(G)
  have hsum : ∑ v ∈ (Set.toFinite (Set.univ : Set V(G))).toFinset, orientationOutdeg o v =
      ∑ v : V(G), o.outdegree v := by
    refine Finset.sum_bij (fun v _ ↦ v) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ h) (fun v _ ↦ ⟨v, by simp, rfl⟩) (fun v _ ↦ ?_)
    exact orientationOutdeg_eq_outdegree o v
  rw [hsum, o.sum_outdegree, Set.fintypeCard_eq_ncard]

/-- For `[Finite E(G)]`, `orientationOutdeg o v ≤ G.degree v.1`. -/
lemma orientationOutdeg_le_degree {G : Graph α β} (o : G.Orientation) [Finite E(G)] (v : V(G)) :
    orientationOutdeg o v ≤ G.degree v.1 := by
  classical
  cases nonempty_fintype E(G)
  rw [orientationOutdeg_eq_outdegree, ← o.indegree_add_outdegree_eq_degree v]
  exact Nat.le_add_left _ _

/-- Equivalence relation `o₁ ~ o₂` on `G.Orientation` by agreement of `orientationOutdeg`. -/
noncomputable def outdegreeRel (G : Graph α β) : Setoid G.Orientation where
  r o₁ o₂ := ∀ v : V(G), orientationOutdeg o₁ v = orientationOutdeg o₂ v
  iseqv :=
    ⟨fun _ _ ↦ rfl, fun h v ↦ (h v).symm, fun h₁ h₂ v ↦ (h₁ v).trans (h₂ v)⟩

/-- Equivalence of orientations in `outdegreeRel G`. -/
@[simp]
lemma outdegreeRel_iff {G : Graph α β} (o₁ o₂ : G.Orientation) :
    outdegreeRel G o₁ o₂ ↔ ∀ v : V(G), orientationOutdeg o₁ v = orientationOutdeg o₂ v :=
  Iff.rfl

/-- The set `D^+(G)` of outdegree equivalence classes of orientations of `G`. -/
abbrev OutdegreeClass (G : Graph α β) := Quotient (outdegreeRel G)

/-- The outdegree function associated to an equivalence class `q : OutdegreeClass G`. -/
noncomputable def OutdegreeClass.outdegree {G : Graph α β} (q : OutdegreeClass G) : V(G) → ℕ :=
  Quotient.lift orientationOutdeg (fun _ _ h ↦ funext h) q

/-- Value of `OutdegreeClass.outdegree` on a quotient representative `o : G.Orientation`. -/
@[simp]
lemma OutdegreeClass.outdegree_mk {G : Graph α β} (o : G.Orientation) (v : V(G)) :
    OutdegreeClass.outdegree (Quotient.mk (outdegreeRel G) o) v = orientationOutdeg o v :=
  (rfl)

/-- `G.Orientation` is finite whenever `V(G)` and `E(G)` are finite. -/
private lemma finite_orientation (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    Finite G.Orientation :=
  Finite.of_injective Graph.Orientation.tail fun _ _ h ↦ Graph.Orientation.ext (congr_fun h)

/-- `OutdegreeClass G` (`D^+(G)`) is finite whenever `V(G)` and `E(G)` are finite. -/
lemma finite_outdegreeClass (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    Finite (OutdegreeClass G) := by
  have := finite_orientation G
  exact Quotient.finite (outdegreeRel G)

private lemma finite_outdegreeTuples_set {n : ℕ} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (enum : Fin n ≃ V(G)) :
    ({a : Fin n → ℕ | ∃ o : G.Orientation, ∀ i, a i = orientationOutdeg o (enum i)}).Finite := by
  have := finite_orientation G
  have hEq : {a : Fin n → ℕ | ∃ o : G.Orientation, ∀ i, a i = orientationOutdeg o (enum i)} =
      Set.range (fun (o : G.Orientation) (i : Fin n) ↦ orientationOutdeg o (enum i)) := by
    ext a
    exact ⟨fun ⟨o, ho⟩ ↦ ⟨o, funext (fun i ↦ (ho i).symm)⟩,
      fun ⟨o, ho⟩ ↦ ⟨o, fun i ↦ congr_fun ho.symm i⟩⟩
  rw [hEq]
  exact Set.finite_range _

/-- Given an enumeration `enum : Fin n ≃ V(G)`, the `Finset` of realized outdegree tuples
`D^+(G)` as elements of `Fin n → ℕ`. -/
noncomputable def outdegreeTuples {n : ℕ} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (enum : Fin n ≃ V(G)) : Finset (Fin n → ℕ) :=
  (finite_outdegreeTuples_set G enum).toFinset

/-- Membership characterization for `outdegreeTuples G enum`. -/
@[simp]
lemma mem_outdegreeTuples {n : ℕ} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (enum : Fin n ≃ V(G)) (a : Fin n → ℕ) :
    a ∈ outdegreeTuples G enum ↔ ∃ o : G.Orientation, ∀ i, a i = orientationOutdeg o (enum i) := by
  rw [outdegreeTuples, Set.Finite.mem_toFinset]
  rfl

/-- Bijection between `OutdegreeClass G` (`D^+(G)`) and `outdegreeTuples G enum`. -/
noncomputable def outdegreeClassEquivTuples {n : ℕ} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (enum : Fin n ≃ V(G)) : OutdegreeClass G ≃ outdegreeTuples G enum where
  toFun q := ⟨fun i ↦ OutdegreeClass.outdegree q (enum i), (mem_outdegreeTuples G enum _).mpr <|
    Quotient.inductionOn q fun o ↦ ⟨o, fun _ ↦ rfl⟩⟩
  invFun a :=
    have ha := (mem_outdegreeTuples G enum a.1).mp a.2
    Quotient.mk (outdegreeRel G) ha.choose
  left_inv q := by
    refine Quotient.inductionOn q fun o ↦ Quotient.sound fun v ↦ ?_
    let a : outdegreeTuples G enum :=
      ⟨fun i ↦ orientationOutdeg o (enum i), (mem_outdegreeTuples G enum _).mpr ⟨o, fun _ ↦ rfl⟩⟩
    have ha_spec := ((mem_outdegreeTuples G enum a.1).mp a.2).choose_spec
    have hinv := ha_spec (enum.symm v)
    simp only [a, Equiv.apply_symm_apply] at hinv
    exact hinv.symm
  right_inv a := by
    ext i
    have ha_spec := ((mem_outdegreeTuples G enum a.1).mp a.2).choose_spec
    exact (ha_spec i).symm

end OutdegreeClasses

end Papers.arxiv_2402_17473

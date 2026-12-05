module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Prince, "The Birational Geometry of
   Ceva's Theorem", arXiv:2406.08378, https://arxiv.org/abs/2406.08378. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# Projective Simplices, Coordinate Subspaces, and Coordinate Projections

Formalization of the higher-dimensional projective simplex preliminaries from Section "Higher
dimensions: preliminaries" of Thomas Prince's *The Birational Geometry of Ceva's Theorem*
(`arXiv:2406.08378`).

Working over an arbitrary field `K` on `ℙ K (Fin (n + 1) → K)` and
`Projectivization.Subspace K (Fin (n + 1) → K)`, we develop:

- **Coordinate subspaces** `⟨I⟩` (`coordSubmodule`, `coordSubspace`), their membership criteria,
  standard coordinate vertices `stdVertex`, vertex-span characterization, and lattice calculus;
- **Opposite coordinate faces** `⟨Iᶜ⟩` (`oppositeCoordSubspace`), complementarity with `⟨I⟩`, and
  the join `facePointSpan K n I P` of a point with a coordinate face;
- **Rational coordinate projections** `π_I : ℙⁿ ⇢ ℙᵏ` (`coordProj`, `coordProjDomain`) and
  canonical coordinate embeddings `ℙᵏ ↪ ℙⁿ` (`coordEmbed`), proving that the domain of `π_I` is
  the complement of `⟨Iᶜ⟩`, that `coordEmbed` parameterizes `⟨I⟩` as a section of `π_I`, the
  incidence characterization of `π_I(P)` as `⟨P, Iᶜ⟩ ⊓ ⟨I⟩`, and restriction compatibility across
  nested subsets `J ⊆ I`;
- **Three-dimensional projection example** (`projThreeToOneExample`): projecting `ℙ³ ⇢ ℙ¹` from
  the coordinate line `x₂ = x₃ = 0` onto `x₀ = x₁ = 0`.

## Main declarations

- `Papers.arxiv_2406_08378.coordSubmodule`, `Papers.arxiv_2406_08378.coordSubspace`,
  `Papers.arxiv_2406_08378.stdVertex`,
  `Papers.arxiv_2406_08378.coordSubspace_eq_span_vertices`
- `Papers.arxiv_2406_08378.oppositeCoordSubspace`,
  `Papers.arxiv_2406_08378.coordSubspace_inf_opposite`,
  `Papers.arxiv_2406_08378.coordSubspace_sup_opposite`,
  `Papers.arxiv_2406_08378.facePointSpan`,
  `Papers.arxiv_2406_08378.facePointSpan_eq_span_insert`
- `Papers.arxiv_2406_08378.coordProjLinearMap`,
  `Papers.arxiv_2406_08378.coordProjDomain`,
  `Papers.arxiv_2406_08378.coordProj`,
  `Papers.arxiv_2406_08378.coordProjDomain_eq_compl_opposite`
- `Papers.arxiv_2406_08378.coordEmbedLinearMap`,
  `Papers.arxiv_2406_08378.coordEmbed`,
  `Papers.arxiv_2406_08378.range_coordEmbed`,
  `Papers.arxiv_2406_08378.coordProj_coordEmbed`
- `Papers.arxiv_2406_08378.facePointSpan_opposite_inf_coordSubspace`,
  `Papers.arxiv_2406_08378.mem_facePointSpan_opposite_iff_coordProj_eq`,
  `Papers.arxiv_2406_08378.coordProj_comp_subset`
- `Papers.arxiv_2406_08378.projThreeToOneExample`

## Source correspondence

Formalizes Section "Higher dimensions: preliminaries" of `arXiv:2406.08378` (Thomas Prince, *The
Birational Geometry of Ceva's Theorem*):

- Coordinate subspaces `⟨I⟩` and standard vertices: `coordSubmodule`, `coordSubspace`,
  `mem_coordSubspace_iff`, `mk_mem_coordSubspace_iff`, `stdVertex`,
  `coordSubspace_eq_span_vertices`, and the lattice laws `coordSubspace_mono`,
  `coordSubspace_inf`, `coordSubspace_sup`, `coordSubspace_empty`, `coordSubspace_univ`.
- Opposite faces and spans of faces with points: `oppositeCoordSubspace`,
  `coordSubspace_inf_opposite`, `coordSubspace_sup_opposite`, `facePointSpan`,
  `facePointSpan_eq_span_insert`.
- Coordinate projections `π_I : ℙⁿ ⇢ ℙᵏ`, coordinate embeddings `ℙᵏ ↪ ℙⁿ`, geometric projection
  characterization, and nested subset compatibility: `coordProjLinearMap`, `coordProjDomain`,
  `coordProj`, `coordProjDomain_eq_compl_opposite`, `coordEmbedLinearMap`, `coordEmbed`,
  `range_coordEmbed`, `coordProj_coordEmbed`, `facePointSpan_opposite_inf_coordSubspace`,
  `mem_facePointSpan_opposite_iff_coordProj_eq`, `coordProj_comp_subset`.
- Projection from a coordinate line in `ℙ³` onto `ℙ¹`: `projThreeToOneExample`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2406_08378

/-! ### Coordinate Subspaces and Standard Vertices -/

section CoordinateSubspaces

/-- The linear subspace of `Fin (n + 1) → K` consisting of vectors whose coordinates outside
`I` vanish. -/
def coordSubmodule (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1))) :
    Submodule K (Fin (n + 1) → K) where
  carrier := { v : Fin (n + 1) → K | ∀ j ∉ I, v j = 0 }
  add_mem' {u v} hu hv j hj := by simp [hu j hj, hv j hj]
  zero_mem' _ _ := rfl
  smul_mem' c {v} hv j hj := by simp [hv j hj]

/-- Definitional unfolding of `coordSubmodule`. -/
theorem coordSubmodule_def (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1))) :
    (coordSubmodule K n I : Set (Fin (n + 1) → K)) =
      { v : Fin (n + 1) → K | ∀ j ∉ I, v j = 0 } :=
  rfl

/-- A vector lies in `coordSubmodule K n I` iff all its coordinates outside `I` vanish. -/
@[simp]
theorem mem_coordSubmodule_iff {K : Type*} [Field K] {n : ℕ} {I : Finset (Fin (n + 1))}
    {v : Fin (n + 1) → K} :
    v ∈ coordSubmodule K n I ↔ ∀ j ∉ I, v j = 0 :=
  Iff.rfl

/-- The coordinate projective subspace `⟨I⟩` in `ℙ K (Fin (n + 1) → K)` formed by the vanishing
of all homogeneous coordinates outside `I`. -/
def coordSubspace (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1))) :
    Projectivization.Subspace K (Fin (n + 1) → K) :=
  (coordSubmodule K n I).projectivization

/-- Definitional unfolding of `coordSubspace`. -/
theorem coordSubspace_def (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1))) :
    coordSubspace K n I = (coordSubmodule K n I).projectivization :=
  rfl

/-- The underlying `K`-submodule of `coordSubspace K n I` is `coordSubmodule K n I`. -/
@[simp]
theorem submodule_coordSubspace (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1))) :
    (coordSubspace K n I).submodule = coordSubmodule K n I :=
  Projectivization.Subspace.submodule.apply_symm_apply _

/-- A point `[v]` lies in `coordSubspace K n I` iff all coordinates of `v` outside `I` vanish. -/
@[simp]
theorem mk_mem_coordSubspace_iff {K : Type*} [Field K] {n : ℕ} {I : Finset (Fin (n + 1))}
    {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ coordSubspace K n I ↔ ∀ j ∉ I, v j = 0 := by
  rw [coordSubspace_def, Submodule.mk_mem_projectivization_iff, mem_coordSubmodule_iff]

/-- A point `P` lies in `coordSubspace K n I` iff all coordinates of `P.rep` outside `I` vanish.
-/
theorem mem_coordSubspace_iff {K : Type*} [Field K] {n : ℕ} {I : Finset (Fin (n + 1))}
    {P : ℙ K (Fin (n + 1) → K)} :
    P ∈ coordSubspace K n I ↔ ∀ j ∉ I, P.rep j = 0 := by
  simpa only [Projectivization.mk_rep] using
    mk_mem_coordSubspace_iff (I := I) P.rep_ne_zero

/-- The `i`-th standard coordinate vertex `[0 : ⋯ : 1 : ⋯ : 0]` of the reference `n`-simplex
in `ℙ K (Fin (n + 1) → K)`. -/
def stdVertex (K : Type*) [Field K] (n : ℕ) (i : Fin (n + 1)) : ℙ K (Fin (n + 1) → K) :=
  Projectivization.mk K (Pi.single i 1) (by simp)

/-- Definitional unfolding of `stdVertex`. -/
theorem stdVertex_def (K : Type*) [Field K] (n : ℕ) (i : Fin (n + 1)) :
    stdVertex K n i = Projectivization.mk K (Pi.single i 1) (by simp) :=
  rfl

/-- The `i`-th standard vertex belongs to `coordSubspace K n I` iff `i ∈ I`. -/
@[simp]
theorem stdVertex_mem_coordSubspace_iff {K : Type*} [Field K] {n : ℕ}
    {I : Finset (Fin (n + 1))} {i : Fin (n + 1)} :
    stdVertex K n i ∈ coordSubspace K n I ↔ i ∈ I := by
  rw [stdVertex_def, mk_mem_coordSubspace_iff]
  refine ⟨fun h ↦ by_contra fun hi ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using h i hi),
    fun hi j hj ↦ Pi.single_eq_of_ne (fun hji : j = i ↦ hj (hji ▸ hi)) 1⟩

/-- Every coordinate subspace `⟨I⟩` equals the projective span of the standard coordinate
vertices indexed by `I`. -/
theorem coordSubspace_eq_span_vertices (K : Type*) [Field K] (n : ℕ)
    (I : Finset (Fin (n + 1))) :
    coordSubspace K n I =
      Projectivization.Subspace.span
        ((fun i ↦ stdVertex K n i) '' (I : Set (Fin (n + 1)))) := by
  apply le_antisymm
  · rw [← Projectivization.Subspace.submodule.map_rel_iff, submodule_coordSubspace,
      Projectivization.Subspace.submodule_span, iSup_image]
    intro v hv
    have hv_sum : v = ∑ i ∈ I, v i • Pi.single i (1 : K) := by
      ext j
      rw [Finset.sum_apply]
      by_cases hj : j ∈ I
      · rw [Finset.sum_eq_single j
          (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm])
          (fun hjI ↦ absurd hj hjI)]
        simp
      · rw [Finset.sum_eq_zero (fun i hi ↦ by
          simp [Pi.single_eq_of_ne (fun hji : j = i ↦ hj (hji ▸ hi))])]
        exact (mem_coordSubmodule_iff.mp hv) j hj
    rw [hv_sum]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ?_)
    rw [stdVertex_def, Projectivization.submodule_mk]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Projectivization.Subspace.span_le_subspace_iff]
    rintro P ⟨i, hi, rfl⟩
    exact stdVertex_mem_coordSubspace_iff.mpr hi

/-- Coordinate subspaces are monotone under inclusion of coordinate index sets. -/
theorem coordSubspace_mono {K : Type*} [Field K] {n : ℕ} {I J : Finset (Fin (n + 1))}
    (hIJ : I ⊆ J) :
    coordSubspace K n I ≤ coordSubspace K n J := by
  rw [← Projectivization.Subspace.submodule.map_rel_iff,
    submodule_coordSubspace, submodule_coordSubspace]
  exact fun v hv j hj ↦ hv j (fun hjI ↦ hj (hIJ hjI))

/-- The meet `⟨I⟩ ⊓ ⟨J⟩` of two coordinate subspaces is `⟨I ∩ J⟩`. -/
@[simp]
theorem coordSubspace_inf (K : Type*) [Field K] (n : ℕ) (I J : Finset (Fin (n + 1))) :
    coordSubspace K n (I ∩ J) = coordSubspace K n I ⊓ coordSubspace K n J := by
  apply Projectivization.Subspace.submodule.injective
  rw [Projectivization.Subspace.submodule_inf, submodule_coordSubspace,
    submodule_coordSubspace, submodule_coordSubspace]
  ext v
  simp only [Submodule.mem_inf, mem_coordSubmodule_iff, Finset.mem_inter, not_and_or]
  exact ⟨fun h ↦ ⟨fun j hj ↦ h j (Or.inl hj), fun j hj ↦ h j (Or.inr hj)⟩,
    fun ⟨h1, h2⟩ j hj ↦ hj.elim (h1 j) (h2 j)⟩

/-- The join `⟨I⟩ ⊔ ⟨J⟩` of two coordinate subspaces is `⟨I ∪ J⟩`. -/
@[simp]
theorem coordSubspace_sup (K : Type*) [Field K] (n : ℕ) (I J : Finset (Fin (n + 1))) :
    coordSubspace K n (I ∪ J) = coordSubspace K n I ⊔ coordSubspace K n J := by
  apply le_antisymm
  · rw [← Projectivization.Subspace.submodule.map_rel_iff,
      map_sup Projectivization.Subspace.submodule,
      submodule_coordSubspace, submodule_coordSubspace, submodule_coordSubspace]
    intro v hv
    refine Submodule.mem_sup.mpr ⟨fun j ↦ if j ∈ I then v j else 0, ?_,
      fun j ↦ if j ∈ I then 0 else v j, ?_, ?_⟩
    · intro j hj
      simp [hj]
    · intro j hj
      by_cases hjI : j ∈ I
      · simp [hjI]
      · simp [hjI, (mem_coordSubmodule_iff.mp hv) j (by simp [hjI, hj])]
    · ext j
      by_cases hjI : j ∈ I <;> simp [hjI]
  · exact sup_le (coordSubspace_mono Finset.subset_union_left)
      (coordSubspace_mono Finset.subset_union_right)

/-- The coordinate subspace indexed by the empty set is `⊥`. -/
@[simp]
theorem coordSubspace_empty (K : Type*) [Field K] (n : ℕ) :
    coordSubspace K n ∅ = ⊥ := by
  apply Projectivization.Subspace.submodule.injective
  rw [submodule_coordSubspace, Projectivization.Subspace.submodule.map_bot]
  ext v
  simp [funext_iff]

/-- The coordinate subspace indexed by all coordinates is `⊤`. -/
@[simp]
theorem coordSubspace_univ (K : Type*) [Field K] (n : ℕ) :
    coordSubspace K n Finset.univ = ⊤ := by
  apply Projectivization.Subspace.submodule.injective
  rw [submodule_coordSubspace, Projectivization.Subspace.submodule.map_top]
  ext v
  simp

end CoordinateSubspaces

/-! ### Opposite Faces and Spans of Faces with Points -/

section OppositeAndFaceSpan

/-- The coordinate subspace `⟨Iᶜ⟩` opposite to the face indexed by `I`. -/
def oppositeCoordSubspace (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1))) :
    Projectivization.Subspace K (Fin (n + 1) → K) :=
  coordSubspace K n Iᶜ

/-- Definitional unfolding of `oppositeCoordSubspace`. -/
theorem oppositeCoordSubspace_def (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1))) :
    oppositeCoordSubspace K n I = coordSubspace K n Iᶜ :=
  rfl

/-- A point `[v]` belongs to `oppositeCoordSubspace K n I` iff all coordinates of `v` indexed
by `I` vanish. -/
@[simp]
theorem mk_mem_oppositeCoordSubspace_iff {K : Type*} [Field K] {n : ℕ}
    {I : Finset (Fin (n + 1))} {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ oppositeCoordSubspace K n I ↔ ∀ j ∈ I, v j = 0 := by
  rw [oppositeCoordSubspace_def, mk_mem_coordSubspace_iff]
  simp

/-- A point `P` belongs to `oppositeCoordSubspace K n I` iff all coordinates of `P.rep` indexed
by `I` vanish. -/
theorem mem_oppositeCoordSubspace_iff {K : Type*} [Field K] {n : ℕ}
    {I : Finset (Fin (n + 1))} {P : ℙ K (Fin (n + 1) → K)} :
    P ∈ oppositeCoordSubspace K n I ↔ ∀ j ∈ I, P.rep j = 0 := by
  rw [oppositeCoordSubspace_def, mem_coordSubspace_iff]
  simp

/-- A coordinate subspace `⟨I⟩` and its opposite coordinate subspace `⟨Iᶜ⟩` meet in `⊥`. -/
@[simp]
theorem coordSubspace_inf_opposite (K : Type*) [Field K] (n : ℕ)
    (I : Finset (Fin (n + 1))) :
    coordSubspace K n I ⊓ oppositeCoordSubspace K n I = ⊥ := by
  rw [oppositeCoordSubspace_def, ← coordSubspace_inf]
  simp

/-- A coordinate subspace `⟨I⟩` and its opposite coordinate subspace `⟨Iᶜ⟩` join to `⊤`. -/
@[simp]
theorem coordSubspace_sup_opposite (K : Type*) [Field K] (n : ℕ)
    (I : Finset (Fin (n + 1))) :
    coordSubspace K n I ⊔ oppositeCoordSubspace K n I = ⊤ := by
  rw [oppositeCoordSubspace_def, ← coordSubspace_sup]
  simp

/-- The projective subspace spanned by a point `P` and the coordinate face `⟨I⟩`. -/
def facePointSpan (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1)))
    (P : ℙ K (Fin (n + 1) → K)) : Projectivization.Subspace K (Fin (n + 1) → K) :=
  Projectivization.Subspace.span {P} ⊔ coordSubspace K n I

/-- Definitional unfolding of `facePointSpan`. -/
theorem facePointSpan_def (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1)))
    (P : ℙ K (Fin (n + 1) → K)) :
    facePointSpan K n I P = Projectivization.Subspace.span {P} ⊔ coordSubspace K n I :=
  rfl

/-- The underlying `K`-submodule of `facePointSpan K n I P` is
`P.submodule ⊔ coordSubmodule K n I`. -/
@[simp]
theorem submodule_facePointSpan (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1)))
    (P : ℙ K (Fin (n + 1) → K)) :
    (facePointSpan K n I P).submodule = P.submodule ⊔ coordSubmodule K n I := by
  rw [facePointSpan_def, map_sup Projectivization.Subspace.submodule,
    Projectivization.Subspace.submodule_span_singleton, submodule_coordSubspace]

/-- The span of `P` and the coordinate face `⟨I⟩` equals the projective span of `P` together
with the standard coordinate vertices indexed by `I`. -/
theorem facePointSpan_eq_span_insert (K : Type*) [Field K] (n : ℕ)
    (I : Finset (Fin (n + 1))) (P : ℙ K (Fin (n + 1) → K)) :
    facePointSpan K n I P =
      Projectivization.Subspace.span
        (insert P ((fun i ↦ stdVertex K n i) '' (I : Set (Fin (n + 1))))) := by
  rw [facePointSpan_def, coordSubspace_eq_span_vertices,
    ← Projectivization.Subspace.span_union, Set.singleton_union]

end OppositeAndFaceSpan

/-! ### Coordinate Projections and Embeddings -/

section CoordinateProjections

/-- The linear coordinate-restriction map `(Fin (n + 1) → K) →ₗ[K] (Fin (k + 1) → K)`
retaining the coordinates indexed by `I` in increasing order. -/
def coordProjLinearMap (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1))) {k : ℕ}
    (hI : I.card = k + 1) : (Fin (n + 1) → K) →ₗ[K] (Fin (k + 1) → K) where
  toFun v r := v (I.orderIsoOfFin hI r).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `coordProjLinearMap K n I hI` on `v` at `r` returns `v (I.orderIsoOfFin hI r)`.
-/
@[simp]
theorem coordProjLinearMap_apply (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1)))
    {k : ℕ} (hI : I.card = k + 1) (v : Fin (n + 1) → K) (r : Fin (k + 1)) :
    coordProjLinearMap K n I hI v r = v (I.orderIsoOfFin hI r).1 :=
  rfl

/-- The kernel of `coordProjLinearMap K n I hI` is `coordSubmodule K n Iᶜ`. -/
theorem ker_coordProjLinearMap (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1)))
    {k : ℕ} (hI : I.card = k + 1) :
    LinearMap.ker (coordProjLinearMap K n I hI) = coordSubmodule K n Iᶜ := by
  ext v
  rw [LinearMap.mem_ker, mem_coordSubmodule_iff, funext_iff]
  simp only [coordProjLinearMap_apply, Pi.zero_apply, Finset.notMem_compl]
  refine ⟨fun h j hj ↦ ?_, fun h r ↦ h _ (I.orderIsoOfFin hI r).2⟩
  simpa using h ((I.orderIsoOfFin hI).symm ⟨j, hj⟩)

/-- The domain of the rational coordinate projection `π_I : ℙⁿ ⇢ ℙᵏ`, consisting of points
where not all coordinates indexed by `I` vanish. -/
def coordProjDomain (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1))) {k : ℕ}
    (hI : I.card = k + 1) : Set (ℙ K (Fin (n + 1) → K)) :=
  Projectivization.linearProjectionDomain (coordProjLinearMap K n I hI)

/-- Definitional unfolding of `coordProjDomain`. -/
theorem coordProjDomain_def (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1)))
    {k : ℕ} (hI : I.card = k + 1) :
    coordProjDomain K n I hI =
      Projectivization.linearProjectionDomain (coordProjLinearMap K n I hI) :=
  rfl

/-- The rational coordinate projection `π_I : ℙⁿ ⇢ ℙᵏ` sending `[x₀ : ⋯ : xₙ]` to
`[x_{i₀} : ⋯ : x_{i_k}]` for `I = {i₀ < ⋯ < i_k}`. -/
noncomputable def coordProj (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1))) {k : ℕ}
    (hI : I.card = k + 1) : ℙ K (Fin (n + 1) → K) → ℙ K (Fin (k + 1) → K) :=
  Projectivization.linearProjection (coordProjLinearMap K n I hI)

/-- Definitional unfolding of `coordProj`. -/
theorem coordProj_def (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1)))
    {k : ℕ} (hI : I.card = k + 1) :
    coordProj K n I hI =
      Projectivization.linearProjection (coordProjLinearMap K n I hI) :=
  rfl

/-- A point `[v]` belongs to `coordProjDomain K n I hI` iff `coordProjLinearMap K n I hI v ≠ 0`.
-/
@[simp]
theorem mk_mem_coordProjDomain_iff {K : Type*} [Field K] {n : ℕ}
    {I : Finset (Fin (n + 1))} {k : ℕ} (hI : I.card = k + 1)
    {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ coordProjDomain K n I hI ↔
      coordProjLinearMap K n I hI v ≠ 0 := by
  rw [coordProjDomain_def, Projectivization.mk_mem_linearProjectionDomain_iff]

/-- A point `P` belongs to `coordProjDomain K n I hI` iff
`coordProjLinearMap K n I hI P.rep ≠ 0`. -/
theorem mem_coordProjDomain_iff {K : Type*} [Field K] {n : ℕ}
    {I : Finset (Fin (n + 1))} {k : ℕ} (hI : I.card = k + 1)
    {P : ℙ K (Fin (n + 1) → K)} :
    P ∈ coordProjDomain K n I hI ↔ coordProjLinearMap K n I hI P.rep ≠ 0 := by
  rw [coordProjDomain_def, Projectivization.mem_linearProjectionDomain_iff]

/-- Evaluating `coordProj K n I hI` on homogeneous coordinates `[v]` in its domain. -/
theorem coordProj_mk {K : Type*} [Field K] {n : ℕ}
    {I : Finset (Fin (n + 1))} {k : ℕ} (hI : I.card = k + 1)
    {v : Fin (n + 1) → K} (hv : v ≠ 0) (hvI : coordProjLinearMap K n I hI v ≠ 0) :
    coordProj K n I hI (Projectivization.mk K v hv) =
      Projectivization.mk K (coordProjLinearMap K n I hI v) hvI := by
  rw [coordProj_def, Projectivization.linearProjection_mk]

/-- The domain of `coordProj K n I hI` is the complement of the opposite coordinate subspace
`⟨Iᶜ⟩`. -/
theorem coordProjDomain_eq_compl_opposite (K : Type*) [Field K] (n : ℕ)
    (I : Finset (Fin (n + 1))) {k : ℕ} (hI : I.card = k + 1) :
    coordProjDomain K n I hI =
      (oppositeCoordSubspace K n I : Set (ℙ K (Fin (n + 1) → K)))ᶜ := by
  ext P
  induction P using Projectivization.ind with | h v hv =>
  rw [Set.mem_compl_iff, SetLike.mem_coe, mk_mem_coordProjDomain_iff,
    mk_mem_oppositeCoordSubspace_iff]
  push Not
  refine ⟨fun h ↦ ?_, fun ⟨j, hj, hvj⟩ h ↦ hvj ?_⟩
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp h
    exact ⟨(I.orderIsoOfFin hI r).1, (I.orderIsoOfFin hI r).2, hr⟩
  · have h0 := congr_fun h ((I.orderIsoOfFin hI).symm ⟨j, hj⟩)
    simpa using h0

/-- The linear coordinate-inclusion map `(Fin (k + 1) → K) →ₗ[K] (Fin (n + 1) → K)` placing
coordinates into the indices of `I` in increasing order and `0` elsewhere. -/
def coordEmbedLinearMap (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1))) {k : ℕ}
    (hI : I.card = k + 1) : (Fin (k + 1) → K) →ₗ[K] (Fin (n + 1) → K) where
  toFun w j := if hj : j ∈ I then w ((I.orderIsoOfFin hI).symm ⟨j, hj⟩) else 0
  map_add' u v := by
    ext j
    by_cases hj : j ∈ I <;> simp [hj]
  map_smul' c v := by
    ext j
    by_cases hj : j ∈ I <;> simp [hj]

/-- Evaluating `coordEmbedLinearMap K n I hI w` at an index `j ∈ I`. -/
@[simp]
theorem coordEmbedLinearMap_apply_mem (K : Type*) [Field K] (n : ℕ)
    (I : Finset (Fin (n + 1))) {k : ℕ} (hI : I.card = k + 1)
    (w : Fin (k + 1) → K) {j : Fin (n + 1)} (hj : j ∈ I) :
    coordEmbedLinearMap K n I hI w j = w ((I.orderIsoOfFin hI).symm ⟨j, hj⟩) := by
  simp [coordEmbedLinearMap, hj]

/-- Evaluating `coordEmbedLinearMap K n I hI w` at an index `j ∉ I` yields `0`. -/
@[simp]
theorem coordEmbedLinearMap_apply_notMem (K : Type*) [Field K] (n : ℕ)
    (I : Finset (Fin (n + 1))) {k : ℕ} (hI : I.card = k + 1)
    (w : Fin (k + 1) → K) {j : Fin (n + 1)} (hj : j ∉ I) :
    coordEmbedLinearMap K n I hI w j = 0 := by
  simp [coordEmbedLinearMap, hj]

/-- Composing `coordProjLinearMap` with `coordEmbedLinearMap` is the identity on
`Fin (k + 1) → K`. -/
@[simp]
theorem coordProjLinearMap_coordEmbedLinearMap (K : Type*) [Field K] (n : ℕ)
    (I : Finset (Fin (n + 1))) {k : ℕ} (hI : I.card = k + 1) (w : Fin (k + 1) → K) :
    coordProjLinearMap K n I hI (coordEmbedLinearMap K n I hI w) = w := by
  ext r
  rw [coordProjLinearMap_apply,
    coordEmbedLinearMap_apply_mem _ _ _ _ _ (I.orderIsoOfFin hI r).2,
    OrderIso.symm_apply_apply]

private lemma coordEmbedLinearMap_coordProjLinearMap_of_mem {K : Type*} [Field K] {n : ℕ}
    (I : Finset (Fin (n + 1))) {k : ℕ} (hI : I.card = k + 1)
    (v : Fin (n + 1) → K) {j : Fin (n + 1)} (hj : j ∈ I) :
    coordEmbedLinearMap K n I hI (coordProjLinearMap K n I hI v) j = v j := by
  rw [coordEmbedLinearMap_apply_mem _ _ _ _ _ hj, coordProjLinearMap_apply]
  simp

/-- The coordinate-inclusion linear map `coordEmbedLinearMap K n I hI` is injective. -/
theorem coordEmbedLinearMap_injective (K : Type*) [Field K] (n : ℕ)
    (I : Finset (Fin (n + 1))) {k : ℕ} (hI : I.card = k + 1) :
    Function.Injective (coordEmbedLinearMap K n I hI) := by
  intro u v huv
  have h := congr_arg (coordProjLinearMap K n I hI) huv
  simpa using h

/-- The canonical projective embedding `ℙ K (Fin (k + 1) → K) ↪ ℙ K (Fin (n + 1) → K)`
identifying `ℙᵏ` with the coordinate subspace `⟨I⟩`. -/
def coordEmbed (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1))) {k : ℕ}
    (hI : I.card = k + 1) : ℙ K (Fin (k + 1) → K) → ℙ K (Fin (n + 1) → K) :=
  Projectivization.map (coordEmbedLinearMap K n I hI)
    (coordEmbedLinearMap_injective K n I hI)

/-- Definitional unfolding of `coordEmbed`. -/
theorem coordEmbed_def (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1)))
    {k : ℕ} (hI : I.card = k + 1) :
    coordEmbed K n I hI =
      Projectivization.map (coordEmbedLinearMap K n I hI)
        (coordEmbedLinearMap_injective K n I hI) :=
  rfl

/-- Evaluating `coordEmbed K n I hI` on homogeneous coordinates `[w]`. -/
theorem coordEmbed_mk {K : Type*} [Field K] {n : ℕ} (I : Finset (Fin (n + 1)))
    {k : ℕ} (hI : I.card = k + 1) {w : Fin (k + 1) → K} (hw : w ≠ 0) :
    coordEmbed K n I hI (Projectivization.mk K w hw) =
      Projectivization.mk K (coordEmbedLinearMap K n I hI w)
        (map_zero (coordEmbedLinearMap K n I hI) ▸
          (coordEmbedLinearMap_injective K n I hI).ne hw) :=
  rfl

/-- `coordEmbed K n I hI` is injective. -/
theorem coordEmbed_injective (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1)))
    {k : ℕ} (hI : I.card = k + 1) :
    Function.Injective (coordEmbed K n I hI) :=
  Projectivization.map_injective (coordEmbedLinearMap K n I hI)
    (coordEmbedLinearMap_injective K n I hI)

/-- Every point in the image of `coordEmbed K n I hI` belongs to `coordSubspace K n I`. -/
@[simp]
theorem coordEmbed_mem_coordSubspace {K : Type*} [Field K] {n : ℕ}
    (I : Finset (Fin (n + 1))) {k : ℕ} (hI : I.card = k + 1)
    (Q : ℙ K (Fin (k + 1) → K)) :
    coordEmbed K n I hI Q ∈ coordSubspace K n I := by
  induction Q using Projectivization.ind with | h w hw =>
  rw [coordEmbed_def, Projectivization.map_mk, mk_mem_coordSubspace_iff]
  intro j hj
  exact coordEmbedLinearMap_apply_notMem K n I hI w hj

/-- Every point in the image of `coordEmbed K n I hI` lies in `coordProjDomain K n I hI`. -/
@[simp]
theorem coordEmbed_mem_coordProjDomain {K : Type*} [Field K] {n : ℕ}
    (I : Finset (Fin (n + 1))) {k : ℕ} (hI : I.card = k + 1)
    (Q : ℙ K (Fin (k + 1) → K)) :
    coordEmbed K n I hI Q ∈ coordProjDomain K n I hI := by
  induction Q using Projectivization.ind with | h w hw =>
  rw [coordEmbed_def, Projectivization.map_mk, mk_mem_coordProjDomain_iff]
  simpa using hw

/-- The range of `coordEmbed K n I hI` is precisely the coordinate subspace `⟨I⟩`. -/
theorem range_coordEmbed (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1)))
    {k : ℕ} (hI : I.card = k + 1) :
    Set.range (coordEmbed K n I hI) =
      (coordSubspace K n I : Set (ℙ K (Fin (n + 1) → K))) := by
  ext P
  refine ⟨?_, fun hP ↦ ?_⟩
  · rintro ⟨Q, rfl⟩
    exact coordEmbed_mem_coordSubspace I hI Q
  · induction P using Projectivization.ind with | h v hv =>
    have hvI : ∀ j ∉ I, v j = 0 := (mk_mem_coordSubspace_iff hv).mp hP
    have heq : coordEmbedLinearMap K n I hI (coordProjLinearMap K n I hI v) = v := by
      ext j
      by_cases hj : j ∈ I
      · exact coordEmbedLinearMap_coordProjLinearMap_of_mem I hI v hj
      · rw [coordEmbedLinearMap_apply_notMem _ _ _ _ _ hj, hvI j hj]
    have hw : coordProjLinearMap K n I hI v ≠ 0 := by
      intro h0
      apply hv
      rw [← heq, h0, map_zero]
    refine ⟨Projectivization.mk K (coordProjLinearMap K n I hI v) hw, ?_⟩
    rw [coordEmbed_def, Projectivization.map_mk]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ hv).mpr ⟨1, by rw [one_smul, heq]⟩

/-- Composing `coordProj K n I hI` with `coordEmbed K n I hI` is the identity on
`ℙ K (Fin (k + 1) → K)`. -/
@[simp]
theorem coordProj_coordEmbed (K : Type*) [Field K] (n : ℕ) (I : Finset (Fin (n + 1)))
    {k : ℕ} (hI : I.card = k + 1) (Q : ℙ K (Fin (k + 1) → K)) :
    coordProj K n I hI (coordEmbed K n I hI Q) = Q := by
  induction Q using Projectivization.ind with | h w hw =>
  have hew : coordEmbedLinearMap K n I hI w ≠ 0 :=
    map_zero (coordEmbedLinearMap K n I hI) ▸ (coordEmbedLinearMap_injective K n I hI).ne hw
  have hproj : coordProjLinearMap K n I hI (coordEmbedLinearMap K n I hI w) ≠ 0 := by
    simpa using hw
  rw [coordEmbed_def, Projectivization.map_mk, coordProj_mk hI hew hproj]
  exact (Projectivization.mk_eq_mk_iff' K _ _ _ hw).mpr ⟨1, by simp⟩

/-- On the coordinate subspace `⟨I⟩`, `coordEmbed K n I hI` is a left inverse to
`coordProj K n I hI`. -/
theorem coordEmbed_coordProj_of_mem {K : Type*} [Field K] {n : ℕ}
    {I : Finset (Fin (n + 1))} {k : ℕ} (hI : I.card = k + 1)
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∈ coordSubspace K n I) :
    coordEmbed K n I hI (coordProj K n I hI P) = P := by
  obtain ⟨Q, rfl⟩ := (range_coordEmbed K n I hI).ge hP
  rw [coordProj_coordEmbed]

private lemma mk_mem_facePointSpan_iff {K : Type*} [Field K] {n : ℕ}
    (I : Finset (Fin (n + 1))) (P : ℙ K (Fin (n + 1) → K))
    {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ facePointSpan K n I P ↔
      v ∈ P.submodule ⊔ coordSubmodule K n I := by
  rw [← Projectivization.Subspace.submodule.symm_apply_apply (facePointSpan K n I P),
    submodule_facePointSpan]
  exact Submodule.mk_mem_projectivization_iff _ hv

/-- For `P ∈ coordProjDomain K n I hI` and `Q : ℙ K (Fin (k + 1) → K)`, `P` belongs to the
span of the opposite face `⟨Iᶜ⟩` and `coordEmbed K n I hI Q` iff `coordProj K n I hI P = Q`. -/
theorem mem_facePointSpan_opposite_iff_coordProj_eq {K : Type*} [Field K] {n : ℕ}
    {I : Finset (Fin (n + 1))} {k : ℕ} (hI : I.card = k + 1)
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∈ coordProjDomain K n I hI)
    (Q : ℙ K (Fin (k + 1) → K)) :
    P ∈ facePointSpan K n Iᶜ (coordEmbed K n I hI Q) ↔ coordProj K n I hI P = Q := by
  induction P using Projectivization.ind with | h v hv =>
  induction Q using Projectivization.ind with | h w hw =>
  have hvI : coordProjLinearMap K n I hI v ≠ 0 := (mk_mem_coordProjDomain_iff hI hv).mp hP
  rw [coordProj_mk hI hv hvI, coordEmbed_def, Projectivization.map_mk,
    mk_mem_facePointSpan_iff _ _ hv, Projectivization.submodule_mk, Submodule.mem_sup]
  refine ⟨?_, fun hPQ ↦ ?_⟩
  · rintro ⟨x, hx, u, hu, hvu⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hproj_eq : coordProjLinearMap K n I hI v = c • w := by
      ext r
      have hr := congr_fun hvu (I.orderIsoOfFin hI r).1
      have hu0 : u (I.orderIsoOfFin hI r).1 = 0 :=
        (mem_coordSubmodule_iff.mp hu) _ (Finset.notMem_compl.mpr (I.orderIsoOfFin hI r).2)
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        coordEmbedLinearMap_apply_mem _ _ _ _ _ (I.orderIsoOfFin hI r).2,
        OrderIso.symm_apply_apply, hu0, add_zero] at hr
      simpa [coordProjLinearMap_apply] using hr.symm
    exact (Projectivization.mk_eq_mk_iff' K _ _ hvI hw).mpr ⟨c, hproj_eq.symm⟩
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ hvI hw).mp hPQ
    refine ⟨c • coordEmbedLinearMap K n I hI w,
      Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _),
      v - c • coordEmbedLinearMap K n I hI w, ?_, add_sub_cancel _ _⟩
    rw [mem_coordSubmodule_iff]
    intro j hj
    have hjI : j ∈ I := Finset.notMem_compl.mp hj
    have hcr := congr_fun hc ((I.orderIsoOfFin hI).symm ⟨j, hjI⟩)
    simp only [Pi.smul_apply, smul_eq_mul, coordProjLinearMap_apply, OrderIso.apply_symm_apply]
      at hcr
    simp [coordEmbedLinearMap_apply_mem _ _ _ _ _ hjI, hcr]

private lemma facePointSpan_opposite_embed_coordProj {K : Type*} [Field K] {n : ℕ}
    {I : Finset (Fin (n + 1))} {k : ℕ} (hI : I.card = k + 1)
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∈ coordProjDomain K n I hI) :
    facePointSpan K n Iᶜ (coordEmbed K n I hI (coordProj K n I hI P)) =
      facePointSpan K n Iᶜ P := by
  set R := coordEmbed K n I hI (coordProj K n I hI P)
  have hR_dom : R ∈ coordProjDomain K n I hI := coordEmbed_mem_coordProjDomain I hI _
  have hproj_eq :
      Projectivization.linearProjection (coordProjLinearMap K n I hI) R =
        Projectivization.linearProjection (coordProjLinearMap K n I hI) P := by
    rw [← coordProj_def]
    dsimp only [R]
    rw [coordProj_coordEmbed]
  rw [Projectivization.linearProjection_eq_iff_span_sup_eq hR_dom hP,
    ker_coordProjLinearMap K n I hI, ← coordSubspace_def] at hproj_eq
  simpa only [facePointSpan_def] using hproj_eq

private lemma coordProjLinearMap_eq_smul_of_mem_sup_compl {K : Type*} [Field K] {n : ℕ}
    (I : Finset (Fin (n + 1))) {k : ℕ} (hI : I.card = k + 1)
    {v : Fin (n + 1) → K} {w : Fin (k + 1) → K}
    (hmem : coordEmbedLinearMap K n I hI w ∈
      (K ∙ v) ⊔ coordSubmodule K n Iᶜ) :
    ∃ c : K, w = c • coordProjLinearMap K n I hI v := by
  obtain ⟨x, hx, u, hu, hxu⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  refine ⟨c, ?_⟩
  ext r
  have hr := congr_fun hxu (I.orderIsoOfFin hI r).1
  have hu0 : u (I.orderIsoOfFin hI r).1 = 0 :=
    (mem_coordSubmodule_iff.mp hu) _ (Finset.notMem_compl.mpr (I.orderIsoOfFin hI r).2)
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    coordEmbedLinearMap_apply_mem _ _ _ _ _ (I.orderIsoOfFin hI r).2,
    OrderIso.symm_apply_apply, hu0, add_zero] at hr
  rw [Pi.smul_apply, smul_eq_mul, coordProjLinearMap_apply]
  exact hr.symm

/-- Geometric characterization of coordinate projection: for `P ∈ coordProjDomain K n I hI`, the
span of `P` and the opposite face `⟨Iᶜ⟩` intersects `⟨I⟩` in the single point
`coordEmbed K n I hI (coordProj K n I hI P)`. -/
theorem facePointSpan_opposite_inf_coordSubspace {K : Type*} [Field K] {n : ℕ}
    {I : Finset (Fin (n + 1))} {k : ℕ} (hI : I.card = k + 1)
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∈ coordProjDomain K n I hI) :
    (facePointSpan K n Iᶜ P ⊓ coordSubspace K n I : Set (ℙ K (Fin (n + 1) → K))) =
      {coordEmbed K n I hI (coordProj K n I hI P)} := by
  ext X
  rw [Set.mem_singleton_iff, Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe]
  refine ⟨fun ⟨hX_span, hX_sub⟩ ↦ ?_, ?_⟩
  · obtain ⟨Q, rfl⟩ := (range_coordEmbed K n I hI).ge hX_sub
    have hQ : Q = coordProj K n I hI P := by
      induction P using Projectivization.ind with | h v hv =>
      induction Q using Projectivization.ind with | h w hw =>
      have hvI : coordProjLinearMap K n I hI v ≠ 0 := (mk_mem_coordProjDomain_iff hI hv).mp hP
      have hew : coordEmbedLinearMap K n I hI w ≠ 0 :=
        map_zero (coordEmbedLinearMap K n I hI) ▸
          (coordEmbedLinearMap_injective K n I hI).ne hw
      rw [coordProj_mk hI hv hvI]
      rw [coordEmbed_def, Projectivization.map_mk, mk_mem_facePointSpan_iff _ _ hew,
        Projectivization.submodule_mk] at hX_span
      obtain ⟨c, hweq⟩ := coordProjLinearMap_eq_smul_of_mem_sup_compl I hI hX_span
      exact (Projectivization.mk_eq_mk_iff' K _ _ hw hvI).mpr ⟨c, hweq.symm⟩
    rw [hQ]
  · rintro rfl
    refine ⟨?_, coordEmbed_mem_coordSubspace I hI _⟩
    rw [← facePointSpan_opposite_embed_coordProj hI hP, facePointSpan_def]
    exact (le_sup_left : Projectivization.Subspace.span {_} ≤ _)
      (Projectivization.Subspace.subset_span _ rfl)

/-- If `J ⊆ I`, then the domain of `π_J` is contained in the domain of `π_I`. -/
theorem coordProjDomain_mono {K : Type*} [Field K] {n m k : ℕ}
    {I J : Finset (Fin (n + 1))} (hJI : J ⊆ I) (hJ : J.card = m + 1) (hI : I.card = k + 1) :
    coordProjDomain K n J hJ ⊆ coordProjDomain K n I hI := by
  rw [coordProjDomain_eq_compl_opposite, coordProjDomain_eq_compl_opposite,
    Set.compl_subset_compl]
  exact coordSubspace_mono (Finset.compl_subset_compl.mpr hJI)

/-- If `J ⊆ I` and `P` lies in the domain of `π_J`, then the embedded point
`coordEmbed K n I hI (coordProj K n I hI P)` also lies in the domain of `π_J`. -/
theorem coordEmbed_coordProj_mem_coordProjDomain {K : Type*} [Field K] {n m k : ℕ}
    {I J : Finset (Fin (n + 1))} (hJI : J ⊆ I) (hJ : J.card = m + 1) (hI : I.card = k + 1)
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∈ coordProjDomain K n J hJ) :
    coordEmbed K n I hI (coordProj K n I hI P) ∈ coordProjDomain K n J hJ := by
  induction P using Projectivization.ind with | h v hv =>
  have hPI : Projectivization.mk K v hv ∈ coordProjDomain K n I hI :=
    coordProjDomain_mono hJI hJ hI hP
  have hvJ : coordProjLinearMap K n J hJ v ≠ 0 := (mk_mem_coordProjDomain_iff hJ hv).mp hP
  have hvI : coordProjLinearMap K n I hI v ≠ 0 := (mk_mem_coordProjDomain_iff hI hv).mp hPI
  rw [coordProj_mk hI hv hvI, coordEmbed_def, Projectivization.map_mk,
    mk_mem_coordProjDomain_iff hJ]
  intro h0
  apply hvJ
  ext r
  have hr := congr_fun h0 r
  rw [coordProjLinearMap_apply,
    coordEmbedLinearMap_coordProjLinearMap_of_mem I hI v (hJI (J.orderIsoOfFin hJ r).2)] at hr
  exact hr

/-- Restriction compatibility of coordinate projections: when `J ⊆ I` and `P` lies in the
domain of `π_J`, projecting `P` along `J` coincides with projecting
`coordEmbed K n I hI (coordProj K n I hI P)` along `J`. -/
theorem coordProj_comp_subset {K : Type*} [Field K] {n m k : ℕ}
    {I J : Finset (Fin (n + 1))} (hJI : J ⊆ I) (hJ : J.card = m + 1) (hI : I.card = k + 1)
    {P : ℙ K (Fin (n + 1) → K)} (hP : P ∈ coordProjDomain K n J hJ) :
    coordProj K n J hJ (coordEmbed K n I hI (coordProj K n I hI P)) = coordProj K n J hJ P := by
  induction P using Projectivization.ind with | h v hv =>
  have hPI : Projectivization.mk K v hv ∈ coordProjDomain K n I hI :=
    coordProjDomain_mono hJI hJ hI hP
  have hvJ : coordProjLinearMap K n J hJ v ≠ 0 := (mk_mem_coordProjDomain_iff hJ hv).mp hP
  have hvI : coordProjLinearMap K n I hI v ≠ 0 := (mk_mem_coordProjDomain_iff hI hv).mp hPI
  set v' : Fin (n + 1) → K := coordEmbedLinearMap K n I hI (coordProjLinearMap K n I hI v)
  have hv' : v' ≠ 0 :=
    map_zero (coordEmbedLinearMap K n I hI) ▸ (coordEmbedLinearMap_injective K n I hI).ne hvI
  have hv'J_eq : coordProjLinearMap K n J hJ v' = coordProjLinearMap K n J hJ v := by
    ext r
    rw [coordProjLinearMap_apply, coordProjLinearMap_apply]
    exact coordEmbedLinearMap_coordProjLinearMap_of_mem I hI v (hJI (J.orderIsoOfFin hJ r).2)
  have hv'J : coordProjLinearMap K n J hJ v' ≠ 0 := hv'J_eq ▸ hvJ
  rw [coordProj_mk hI hv hvI, coordEmbed_def, Projectivization.map_mk, coordProj_mk hJ hv' hv'J,
    coordProj_mk hJ hv hvJ]
  exact (Projectivization.mk_eq_mk_iff' K _ _ hv'J hvJ).mpr ⟨1, by rw [one_smul, hv'J_eq]⟩

/-- If `J ⊆ I` and all homogeneous coordinates of `Q : ℙ K (Fin (k + 1) → K)` are nonzero,
then `coordEmbed K n I hI Q` lies in `coordProjDomain K n J hJ`. -/
theorem coordEmbed_mem_coordProjDomain_of_forall_ne_zero {K : Type*} [Field K] {n m k : ℕ}
    {I J : Finset (Fin (n + 1))} (hJI : J ⊆ I) (hJ : J.card = m + 1) (hI : I.card = k + 1)
    {Q : ℙ K (Fin (k + 1) → K)} (hQ : ∀ r, Q.rep r ≠ 0) :
    coordEmbed K n I hI Q ∈ coordProjDomain K n J hJ := by
  induction Q using Projectivization.ind with | h w hw =>
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K w hw
  have hw_ne : ∀ r, w r ≠ 0 := fun r hr ↦ by
    have hrep := congr_fun ha r
    rw [Pi.smul_apply, hr, smul_zero] at hrep
    exact hQ r hrep.symm
  rw [coordEmbed_def, Projectivization.map_mk, mk_mem_coordProjDomain_iff hJ]
  intro h0
  have hr0 := congr_fun h0 0
  have h0I : (J.orderIsoOfFin hJ 0).1 ∈ I := hJI (J.orderIsoOfFin hJ 0).2
  rw [Pi.zero_apply, coordProjLinearMap_apply,
    coordEmbedLinearMap_apply_mem _ _ _ _ _ h0I] at hr0
  exact hw_ne _ hr0

end CoordinateProjections

/-! ### Projection from a Coordinate Line in `ℙ³` onto `ℙ¹` -/

section ExampleThreeToOne

private lemma compl_two_three_fin_four : ({2, 3} : Finset (Fin 4))ᶜ = {0, 1} := by
  decide

private lemma orderIsoOfFin_two_three (hI : ({2, 3} : Finset (Fin 4)).card = 1 + 1) :
    (({2, 3} : Finset (Fin 4)).orderIsoOfFin hI 0).1 = 2 ∧
      (({2, 3} : Finset (Fin 4)).orderIsoOfFin hI 1).1 = 3 := by
  set e := ({2, 3} : Finset (Fin 4)).orderIsoOfFin hI
  have h0 : (e 0).1 ∈ ({2, 3} : Finset (Fin 4)) := (e 0).2
  have h1 : (e 1).1 ∈ ({2, 3} : Finset (Fin 4)) := (e 1).2
  have hlt : (e 0).1 < (e 1).1 := e.strictMono (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  omega

private lemma coordProjLinearMap_three_two_three (K : Type*) [Field K]
    (hI : ({2, 3} : Finset (Fin 4)).card = 1 + 1) (x₀ x₁ x₂ x₃ : K) :
    coordProjLinearMap K 3 {2, 3} hI ![x₀, x₁, x₂, x₃] = ![x₂, x₃] := by
  obtain ⟨h0, h1⟩ := orderIsoOfFin_two_three hI
  ext r
  fin_cases r
  · change coordProjLinearMap K 3 {2, 3} hI ![x₀, x₁, x₂, x₃] 0 = x₂
    rw [coordProjLinearMap_apply, h0]; rfl
  · change coordProjLinearMap K 3 {2, 3} hI ![x₀, x₁, x₂, x₃] 1 = x₃
    rw [coordProjLinearMap_apply, h1]; rfl

private lemma coordEmbedLinearMap_apply_eq {K : Type*} [Field K] {n : ℕ}
    (I : Finset (Fin (n + 1))) {k : ℕ} (hI : I.card = k + 1)
    (w : Fin (k + 1) → K) {j : Fin (n + 1)} {r : Fin (k + 1)}
    (hjr : (I.orderIsoOfFin hI r).1 = j) :
    coordEmbedLinearMap K n I hI w j = w r := by
  have hj : j ∈ I := hjr ▸ (I.orderIsoOfFin hI r).2
  rw [coordEmbedLinearMap_apply_mem _ _ _ _ _ hj]
  congr 1
  exact (I.orderIsoOfFin hI).symm_apply_eq.mpr (Subtype.ext hjr.symm)

private lemma coordEmbedLinearMap_three_two_three (K : Type*) [Field K]
    (hI : ({2, 3} : Finset (Fin 4)).card = 1 + 1) (x₂ x₃ : K) :
    coordEmbedLinearMap K 3 {2, 3} hI ![x₂, x₃] = ![0, 0, x₂, x₃] := by
  obtain ⟨h0, h1⟩ := orderIsoOfFin_two_three hI
  ext j
  fin_cases j
  · exact coordEmbedLinearMap_apply_notMem K 3 {2, 3} hI ![x₂, x₃] (by decide)
  · exact coordEmbedLinearMap_apply_notMem K 3 {2, 3} hI ![x₂, x₃] (by decide)
  · exact coordEmbedLinearMap_apply_eq {2, 3} hI ![x₂, x₃] h0
  · exact coordEmbedLinearMap_apply_eq {2, 3} hI ![x₂, x₃] h1

/-- A point `[x₀ : x₁ : x₂ : x₃]` in `ℙ K (Fin 4 → K)` lies on `coordSubspace K 3 {0, 1}` iff
`x₂ = 0 ∧ x₃ = 0`. -/
theorem mk_mem_coordSubspace_three_zero_one_iff {K : Type*} [Field K]
    (x₀ x₁ x₂ x₃ : K) (hv : (![x₀, x₁, x₂, x₃] : Fin 4 → K) ≠ 0) :
    Projectivization.mk K ![x₀, x₁, x₂, x₃] hv ∈ coordSubspace K 3 {0, 1} ↔
      x₂ = 0 ∧ x₃ = 0 := by
  rw [mk_mem_coordSubspace_iff]
  refine ⟨fun h ↦ ⟨h 2 (by decide), h 3 (by decide)⟩, fun ⟨h2, h3⟩ j hj ↦ ?_⟩
  fin_cases j <;> simp_all

/-- Rational projection `ℙ³ ⇢ ℙ¹` from the coordinate line `x₂ = x₃ = 0` onto `⟨2, 3⟩`:
its domain is the complement of `coordSubspace K 3 {0, 1}`, it maps `[x₀ : x₁ : x₂ : x₃]` to
`[x₂ : x₃]`, and the plane spanned by `[x₀ : x₁ : x₂ : x₃]` and the line `x₂ = x₃ = 0` meets
the opposite line `x₀ = x₁ = 0` in the single point `[0 : 0 : x₂ : x₃]`. -/
theorem projThreeToOneExample (K : Type*) [Field K]
    (hI : ({2, 3} : Finset (Fin 4)).card = 1 + 1 := by decide) :
    coordProjDomain K 3 {2, 3} hI =
        (coordSubspace K 3 {0, 1} : Set (ℙ K (Fin 4 → K)))ᶜ ∧
      ∀ (x₀ x₁ x₂ x₃ : K) (hv : (![x₀, x₁, x₂, x₃] : Fin 4 → K) ≠ 0)
        (h23 : (![x₂, x₃] : Fin 2 → K) ≠ 0)
        (h0023 : (![0, 0, x₂, x₃] : Fin 4 → K) ≠ 0),
        coordProj K 3 {2, 3} hI (Projectivization.mk K ![x₀, x₁, x₂, x₃] hv) =
          Projectivization.mk K ![x₂, x₃] h23 ∧
        (facePointSpan K 3 {0, 1} (Projectivization.mk K ![x₀, x₁, x₂, x₃] hv) ⊓
            coordSubspace K 3 {2, 3} : Set (ℙ K (Fin 4 → K))) =
          {Projectivization.mk K ![0, 0, x₂, x₃] h0023} := by
  refine ⟨?_, fun x₀ x₁ x₂ x₃ hv h23 h0023 ↦ ?_⟩
  · rw [coordProjDomain_eq_compl_opposite, oppositeCoordSubspace_def, compl_two_three_fin_four]
  · have hvI : coordProjLinearMap K 3 {2, 3} hI ![x₀, x₁, x₂, x₃] ≠ 0 := by
      rw [coordProjLinearMap_three_two_three]
      exact h23
    have hP_dom : Projectivization.mk K ![x₀, x₁, x₂, x₃] hv ∈ coordProjDomain K 3 {2, 3} hI :=
      (mk_mem_coordProjDomain_iff hI hv).mpr hvI
    have hproj :
        coordProj K 3 {2, 3} hI (Projectivization.mk K ![x₀, x₁, x₂, x₃] hv) =
          Projectivization.mk K ![x₂, x₃] h23 := by
      rw [coordProj_mk hI hv hvI]
      exact (Projectivization.mk_eq_mk_iff' K _ _ hvI h23).mpr
        ⟨1, by rw [one_smul, coordProjLinearMap_three_two_three]⟩
    refine ⟨hproj, ?_⟩
    rw [← compl_two_three_fin_four, facePointSpan_opposite_inf_coordSubspace hI hP_dom, hproj,
      coordEmbed_def, Projectivization.map_mk]
    congr 1
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ h0023).mpr
      ⟨1, by rw [one_smul, coordEmbedLinearMap_three_two_three]⟩

/-- Concrete rational witness for the projection `ℙ³ ⇢ ℙ¹` from `x₂ = x₃ = 0` onto `⟨2, 3⟩`,
sending `[1 : 2 : 3 : 5]` to `[3 : 5]`. -/
theorem projThreeToOneExample_rat_witness
    (hI : ({2, 3} : Finset (Fin 4)).card = 1 + 1 := by decide) :
    let hv : (![1, 2, 3, 5] : Fin 4 → ℚ) ≠ 0 := by decide
    let h23 : (![3, 5] : Fin 2 → ℚ) ≠ 0 := by decide
    let h0023 : (![0, 0, 3, 5] : Fin 4 → ℚ) ≠ 0 := by decide
    coordProj ℚ 3 {2, 3} hI (Projectivization.mk ℚ ![1, 2, 3, 5] hv) =
        Projectivization.mk ℚ ![3, 5] h23 ∧
      (facePointSpan ℚ 3 {0, 1} (Projectivization.mk ℚ ![1, 2, 3, 5] hv) ⊓
          coordSubspace ℚ 3 {2, 3} : Set (ℙ ℚ (Fin 4 → ℚ))) =
        {Projectivization.mk ℚ ![0, 0, 3, 5] h0023} :=
  (projThreeToOneExample ℚ hI).2 1 2 3 5 (by decide) (by decide) (by decide)

end ExampleThreeToOne

end Papers.arxiv_2406_08378

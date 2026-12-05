module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Grošelj, Hendrik Speleers, "Using
   Geometric Symmetries to Achieve Super-Smoothness for Cubic Powell-Sabin Splines",
   arXiv:2411.05170 (v1), https://arxiv.org/abs/2411.05170. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05170.SymmetricTriBasis

/-!
# The Reduced Cubic Powell--Sabin Spline Space (Basis and Smoothness)

This module formalizes Section 5.1 (`lines 672--707`) of Grošelj and Speleers
(`arXiv:2411.05170v1`): the reduced B-spline basis set $\mathcal{S}_{\mathrm{R}}$
(`ReducedDualIdx`, `reducedBasis`, `reducedBasisVertex`, `reducedBasisSymTri`,
`reducedBasisNonSymEdge`, `reducedBasisBdryEdge`), its cardinality (`card_reducedDualIdx`), the
spanned subspace $\mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}})$ (`ReducedSplineSpace`),
Theorem 15 (`reducedSplineSpace_le_c1`), and Theorem 16 (`reducedSpline_c2_smoothness`).

## Main declarations (`namespace Papers.arxiv_2411_05170`)

- **Index types & cardinality**: `SymTriIdx`, `NonSymEdgeIdx`, `MacroBdryEdgeIdx`,
  `ReducedDualIdx`, `nonSymEdgeIdxEquiv`, `card_nonSymEdgeIdx`, `card_reducedDualIdx`.
- **Reduced basis functions (Section 5.1)**: `reducedBasisVertex`, `reducedBasisSymTri`,
  `reducedBasisNonSymEdge`, `reducedBasisBdryEdge`, `reducedBasis`.
- **Subspace & $C^2$ smoothness (Theorems 15--16)**: `ReducedSplineSpace`,
  `reducedSplineSubspace`, `reducedSplineSpace_le_c1`, `reducedSpline_c2_smoothness`.

## Source correspondence

- `ps3_symmetries.tex` (`arXiv:2411.05170v1`), Section 5.1
  (`lines 672--707`).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2411_05170

private lemma psPt0_def {ι : Type*} (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a : ι × SubTriIdx) :
    psPt0 F a = (F a.1).points a.2.1.1 := rfl
private lemma psPt1_def {ι : Type*} (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a : ι × SubTriIdx) :
    psPt1 F a = (F a.1).points a.2.1.2 := rfl
private lemma psEdge_def {ι : Type*} (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a : ι × SubTriIdx) :
    psEdge F a = s(psPt0 F a, psPt1 F a) := rfl
private lemma subTriSwap_def (p : SubTriIdx) : subTriSwap p = ⟨(p.1.2, p.1.1), p.2.symm⟩ := rfl

section IndexAndBasis

/-- Canonical unordered edge slot in a macro-triangle indexed by the opposite vertex `k : Fin 3`,
mapping `k ↦ (k + 1, k + 2)` (i.e. `0 ↦ (1, 2)`, `1 ↦ (2, 0)`, `2 ↦ (0, 1)`). -/
@[expose] def macroEdgeSlot (k : Fin 3) : SubTriIdx :=
  ⟨(k + 1, k + 2), by fin_cases k <;> decide⟩

lemma otherIdx_macroEdgeSlot (k : Fin 3) : otherIdx (macroEdgeSlot k) = k := by
  fin_cases k <;> decide

lemma macroEdgeSlot_otherIdx_edge {ι : Type*}
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (t : ι) (p : SubTriIdx) :
    s((F t).points (macroEdgeSlot (otherIdx p)).1.1,
      (F t).points (macroEdgeSlot (otherIdx p)).1.2) =
      s((F t).points p.1.1, (F t).points p.1.2) := by
  have h : (otherIdx p + 1 = p.1.1 ∧ otherIdx p + 2 = p.1.2) ∨
      (otherIdx p + 1 = p.1.2 ∧ otherIdx p + 2 = p.1.1) := by
    have hij := p.2
    have hki := otherIdx_ne_fst p
    have hkj := otherIdx_ne_snd p
    generalize p.1.1 = i at *; generalize p.1.2 = j at *; generalize otherIdx p = k at *
    revert hij hki hkj; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · change s((F t).points (otherIdx p + 1), (F t).points (otherIdx p + 2)) = _
    rw [h1, h2]
  · change s((F t).points (otherIdx p + 1), (F t).points (otherIdx p + 2)) = _
    rw [h1, h2, Sym2.eq_swap]

lemma exists_otherIdx_of_edge {ι : Type*}
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (t : ι)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ SimplexSpline.triEdgeSet (F t)) :
    ∃ p : SubTriIdx, s((F t).points p.1.1, (F t).points p.1.2) = e := by
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨p, ⟨hp1, hp2⟩, _⟩ := PowellSabinRefinement.existsUnique_subTriIdx_eq (F := F) t he
    exact ⟨p, by rw [hp1, hp2]⟩

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

/-- Macro-triangles in $T_{\mathrm{S}}$. -/
abbrev SymTriIdx := {t : ι // t ∈ Δ.symTriangles}

/-- Macro-edges paired with an attached non-symmetric macro-triangle $t_{ijk} \in T_{ij}^e
\setminus T_{\mathrm{S}}$ (Section 5.1, line 685). -/
abbrev NonSymEdgeIdx := {x : ι × SimplexSpline.triEdges F //
  x.1 ∉ Δ.symTriangles ∧ x.2.1 ∈ SimplexSpline.triEdgeSet (F x.1)}

noncomputable instance instFintypeNonSymEdgeIdx : Fintype (NonSymEdgeIdx Δ) := by
  classical exact Fintype.ofFinite _

/-- Macro-boundary edges $e_{ij} \in E^b$. -/
abbrev MacroBdryEdgeIdx (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :=
  {e : Sym2 (EuclideanSpace ℝ (Fin 2)) // e ∈ boundaryEdges F}

lemma existsUnique_boundaryTri_of_mem (Δ : PowellSabinRefinement F)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ boundaryEdges F) :
    ∃! t : ι, e ∈ SimplexSpline.triEdgeSet (F t) := by
  obtain ⟨t, ht_set, _⟩ := existsUnique_attachedTriangle_of_mem_boundaryEdges Δ.conformal he
  refine ⟨t, mem_attachedTriangles_iff.mp (ht_set ▸ Finset.mem_singleton_self t), fun s hs ↦ ?_⟩
  have hm : s ∈ attachedTriangles F e := mem_attachedTriangles_iff.mpr hs
  rw [ht_set, Finset.mem_singleton] at hm
  exact hm

/-- Equivalence between `NonSymEdgeIdx Δ` and `{t : ι // t ∉ Δ.symTriangles} × Fin 3`. -/
noncomputable def nonSymEdgeIdxEquiv :
    NonSymEdgeIdx Δ ≃ {t : ι // t ∉ Δ.symTriangles} × Fin 3 where
  toFun x := by
    classical
    let p := Classical.choose (exists_otherIdx_of_edge x.1.1 x.2.2)
    exact ⟨⟨x.1.1, x.2.1⟩, otherIdx p⟩
  invFun y :=
    let t := y.1.1
    let p := macroEdgeSlot y.2
    ⟨(t, ⟨s((F t).points p.1.1, (F t).points p.1.2),
      (SimplexSpline.mem_triEdges_iff F).mpr
        ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2⟩⟩),
      ⟨y.1.2, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2⟩⟩
  left_inv x := by
    classical
    rcases x with ⟨⟨t, ⟨e, he_tri⟩⟩, ⟨ht_ns, ht_edge⟩⟩
    dsimp only
    set p := Classical.choose (exists_otherIdx_of_edge t ht_edge)
    have hp : s((F t).points p.1.1, (F t).points p.1.2) = e :=
      Classical.choose_spec (exists_otherIdx_of_edge t ht_edge)
    have hslot_eq := macroEdgeSlot_otherIdx_edge (F := F) t p
    ext1; ext1
    · rfl
    · exact Subtype.ext (hslot_eq.trans hp)
  right_inv y := by
    classical
    rcases y with ⟨⟨t, ht_ns⟩, m⟩
    dsimp only
    set p := Classical.choose (exists_otherIdx_of_edge t
      (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (macroEdgeSlot m).2))
    have hp : s((F t).points p.1.1, (F t).points p.1.2) =
        s((F t).points (macroEdgeSlot m).1.1, (F t).points (macroEdgeSlot m).1.2) :=
      Classical.choose_spec (exists_otherIdx_of_edge t
        (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) (macroEdgeSlot m).2))
    have hother : otherIdx p = otherIdx (macroEdgeSlot m) := by
      rw [Sym2.eq_iff] at hp
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hp' : p = macroEdgeSlot m := Subtype.ext (Prod.ext
          ((F t).independent.injective h1) ((F t).independent.injective h2))
        rw [hp']
      · have hp' : p = subTriSwap (macroEdgeSlot m) := Subtype.ext (Prod.ext
          ((F t).independent.injective h1) ((F t).independent.injective h2))
        rw [hp', subTriSwap_def, otherIdx_swap]
    congr 1; exact hother.trans (otherIdx_macroEdgeSlot m)

/-- Cardinality of `NonSymEdgeIdx Δ` equals `3 * |T \ T_{\mathrm{S}}|`. -/
theorem card_nonSymEdgeIdx [DecidableEq ι] :
    Fintype.card (NonSymEdgeIdx Δ) = 3 * (Finset.univ \ Δ.symTriangles).card := by
  classical
  rw [Fintype.card_congr (nonSymEdgeIdxEquiv Δ), Fintype.card_prod, Fintype.card_fin,
    mul_comm _ 3, Fintype.card_subtype]
  congr 2
  ext t; simp

/-- Indexing type for the reduced super-smooth B-spline basis $\mathcal{S}_{\mathrm{R}}$
(Section 5.1, `lines 680--688`). -/
inductive ReducedDualIdx
    (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (Δ : PowellSabinRefinement F)
  | vertex (v : SimplexSpline.triVertices F) (r : Fin 3)
  | symTri (t : SymTriIdx Δ)
  | nonSymEdge (x : NonSymEdgeIdx Δ)
  | bdryEdge (e : MacroBdryEdgeIdx F)

/-- Sum decomposition equivalence for `ReducedDualIdx F Δ`. -/
def reducedDualIdxEquiv :
    ReducedDualIdx F Δ ≃
      (SimplexSpline.triVertices F × Fin 3) ⊕ SymTriIdx Δ ⊕ NonSymEdgeIdx Δ ⊕
        MacroBdryEdgeIdx F where
  toFun
    | .vertex v r => Sum.inl (v, r)
    | .symTri t => Sum.inr (Sum.inl t)
    | .nonSymEdge x => Sum.inr (Sum.inr (Sum.inl x))
    | .bdryEdge e => Sum.inr (Sum.inr (Sum.inr e))
  invFun
    | Sum.inl (v, r) => .vertex v r
    | Sum.inr (Sum.inl t) => .symTri t
    | Sum.inr (Sum.inr (Sum.inl x)) => .nonSymEdge x
    | Sum.inr (Sum.inr (Sum.inr e)) => .bdryEdge e
  left_inv d := by cases d <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | t | x | e <;> rfl

noncomputable instance instFintypeReducedDualIdx : Fintype (ReducedDualIdx F Δ) := by
  classical
  exact Fintype.ofEquiv _ (reducedDualIdxEquiv Δ).symm

/-- **Basis count (line 679)**:
$|\mathcal{S}_{\mathrm{R}}| = 3|V| + |T_{\mathrm{S}}| + 3|T \setminus T_{\mathrm{S}}| + |E^b|$. -/
theorem card_reducedDualIdx [DecidableEq ι] :
    Fintype.card (ReducedDualIdx F Δ) =
      3 * (SimplexSpline.triVertices F).card + Δ.symTriangles.card +
        3 * (Finset.univ \ Δ.symTriangles).card + (boundaryEdges F).card := by
  classical
  rw [Fintype.card_congr (reducedDualIdxEquiv Δ), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm _ 3,
    card_nonSymEdgeIdx Δ]
  have hsym : Fintype.card (SymTriIdx Δ) = Δ.symTriangles.card := Fintype.card_coe Δ.symTriangles
  have hbd : Fintype.card (MacroBdryEdgeIdx F) = (boundaryEdges F).card := by
    simp [MacroBdryEdgeIdx]
  have hv : Fintype.card (SimplexSpline.triVertices F) = (SimplexSpline.triVertices F).card :=
    Fintype.card_coe _
  rw [hsym, hbd, hv]
  omega

/-- Vertex basis function in $\mathcal{S}_{\mathrm{R}}$ (`reducedBasisVertex = c1BasisVertex`). -/
@[expose] noncomputable def reducedBasisVertex (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) : C1SplineSpace Δ :=
  c1BasisVertex Δ q v r

/-- Symmetric-triangle basis function $B_{ijk}^t \in \mathcal{S}_{\mathrm{R}}$
(`\eqref{eq:basis_t}`). -/
@[expose] noncomputable def reducedBasisSymTri (q : VertexTriangles Δ) (t : SymTriIdx Δ) :
    C1SplineSpace Δ :=
  ssBasisSymTri Δ q t.1

/-- Non-symmetric edge basis function $B_{ij,k}^e \in \mathcal{S}_{\mathrm{R}}$ for
`x : NonSymEdgeIdx Δ` (edge $e_{ij} \in E$, triangle
$t_{ijk} \in T_{ij}^e \setminus T_{\mathrm{S}}$). -/
@[expose] noncomputable def reducedBasisNonSymEdge (q : VertexTriangles Δ)
    (x : NonSymEdgeIdx Δ) : C1SplineSpace Δ := by
  classical
  let p := Classical.choose (exists_otherIdx_of_edge x.1.1 x.2.2)
  exact ssBasisEdge Δ q x.1.1 p

/-- Boundary-edge basis function $B_{ij}^e \in \mathcal{S}_{\mathrm{R}}$ for
`e : MacroBdryEdgeIdx F` (`\eqref{eq:basis_e_boundary_e}`). -/
@[expose] noncomputable def reducedBasisBdryEdge (q : VertexTriangles Δ)
    (e : MacroBdryEdgeIdx F) : C1SplineSpace Δ := by
  classical
  let hex := existsUnique_boundaryTri_of_mem Δ e.2
  let t := Classical.choose hex
  have ht : e.1 ∈ SimplexSpline.triEdgeSet (F t) := (Classical.choose_spec hex).1
  let p := Classical.choose (exists_otherIdx_of_edge t ht)
  let k := otherIdx p
  have hp_eq : s((F t).points p.1.1, (F t).points p.1.2) ∈ boundaryEdges F := by
    rw [Classical.choose_spec (exists_otherIdx_of_edge t ht)]
    exact e.2
  exact ssBasisEdgeBoundary Δ q t p.1.1 p.1.2 k p.2 hp_eq

/-- Unified super-smooth B-spline basis family $\mathcal{S}_{\mathrm{R}}$ indexed by
`ReducedDualIdx F Δ`. -/
@[expose] noncomputable def reducedBasis (q : VertexTriangles Δ) (d : ReducedDualIdx F Δ) :
    C1SplineSpace Δ :=
  match d with
  | .vertex v r => reducedBasisVertex Δ q v r
  | .symTri t => reducedBasisSymTri Δ q t
  | .nonSymEdge x => reducedBasisNonSymEdge Δ q x
  | .bdryEdge e => reducedBasisBdryEdge Δ q e

@[simp]
theorem reducedBasis_vertex (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) :
    reducedBasis Δ q (.vertex v r) = reducedBasisVertex Δ q v r := rfl

@[simp]
theorem reducedBasis_symTri (q : VertexTriangles Δ) (t : SymTriIdx Δ) :
    reducedBasis Δ q (.symTri t) = reducedBasisSymTri Δ q t := rfl

@[simp]
theorem reducedBasis_nonSymEdge (q : VertexTriangles Δ) (x : NonSymEdgeIdx Δ) :
    reducedBasis Δ q (.nonSymEdge x) = reducedBasisNonSymEdge Δ q x := rfl

@[simp]
theorem reducedBasis_bdryEdge (q : VertexTriangles Δ) (e : MacroBdryEdgeIdx F) :
    reducedBasis Δ q (.bdryEdge e) = reducedBasisBdryEdge Δ q e := rfl

theorem reducedBasisVertex_def (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) :
    reducedBasisVertex Δ q v r = c1BasisVertex Δ q v r := rfl

theorem reducedBasisSymTri_def (q : VertexTriangles Δ) (t : SymTriIdx Δ) :
    reducedBasisSymTri Δ q t = ssBasisSymTri Δ q t.1 := rfl

/-- Unfolding `reducedBasisNonSymEdge` on concrete vertex indices `(i, j)` of triangle `x.1.1`. -/
theorem reducedBasisNonSymEdge_eq (q : VertexTriangles Δ) (x : NonSymEdgeIdx Δ)
    {i j : Fin 3} (hij : i ≠ j)
    (he : s((F x.1.1).points i, (F x.1.1).points j) = x.1.2.1) :
    reducedBasisNonSymEdge Δ q x = ssBasisEdge Δ q x.1.1 ⟨(i, j), hij⟩ := by
  classical
  dsimp only [reducedBasisNonSymEdge]
  set p := Classical.choose (exists_otherIdx_of_edge x.1.1 x.2.2)
  have hp : s((F x.1.1).points p.1.1, (F x.1.1).points p.1.2) =
      s((F x.1.1).points i, (F x.1.1).points j) :=
    (Classical.choose_spec (exists_otherIdx_of_edge x.1.1 x.2.2)).trans he.symm
  rw [Sym2.eq_iff] at hp
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp_eq : p = ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext
      ((F x.1.1).independent.injective h1) ((F x.1.1).independent.injective h2))
    rw [hp_eq]
  · have hp_eq : p = subTriSwap ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext
      ((F x.1.1).independent.injective h1) ((F x.1.1).independent.injective h2))
    rw [hp_eq, ssBasisEdge_swap]

private lemma ssBasisEdgeBoundary_congr_idx (q : VertexTriangles Δ) (t : ι)
    {i₁ j₁ k₁ i₂ j₂ k₂ : Fin 3} (hi : i₁ = i₂) (hj : j₁ = j₂) (hk : k₁ = k₂)
    (hij₁ : i₁ ≠ j₁) (hij₂ : i₂ ≠ j₂)
    (he₁ : s((F t).points i₁, (F t).points j₁) ∈ boundaryEdges F)
    (he₂ : s((F t).points i₂, (F t).points j₂) ∈ boundaryEdges F) :
    ssBasisEdgeBoundary Δ q t i₁ j₁ k₁ hij₁ he₁ =
      ssBasisEdgeBoundary Δ q t i₂ j₂ k₂ hij₂ he₂ := by
  subst hi hj hk; rfl

private lemma ssBasisEdgeBoundary_swap (q : VertexTriangles Δ) (t : ι)
    (i j k : Fin 3) (hij : i ≠ j)
    (he₁ : s((F t).points j, (F t).points i) ∈ boundaryEdges F)
    (he₂ : s((F t).points i, (F t).points j) ∈ boundaryEdges F) :
    ssBasisEdgeBoundary Δ q t j i k hij.symm he₁ =
      ssBasisEdgeBoundary Δ q t i j k hij he₂ := by
  rw [ssBasisEdgeBoundary_def, ssBasisEdgeBoundary_def]
  exact congrArg₂ (· + ·) (add_comm _ _)
    (congrArg (omegaWeightBoundary Δ t k • ·) (add_comm _ _))

/-- Unfolding `reducedBasisBdryEdge` on the unique triangle `t` containing boundary edge `e`. -/
theorem reducedBasisBdryEdge_eq (q : VertexTriangles Δ) (e : MacroBdryEdgeIdx F)
    {t : ι} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he_eq : s((F t).points i, (F t).points j) = e.1) :
    reducedBasisBdryEdge Δ q e =
      ssBasisEdgeBoundary Δ q t i j k hij (he_eq.symm ▸ e.2) := by
  classical
  dsimp only [reducedBasisBdryEdge]
  set hex := existsUnique_boundaryTri_of_mem Δ e.2
  set t₀ := Classical.choose hex
  have ht₀_spec := Classical.choose_spec hex
  have ht_eq : t₀ = t := (ht₀_spec.2 t
    (he_eq.symm ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij)).symm
  set p := Classical.choose (exists_otherIdx_of_edge t₀ ht₀_spec.1)
  have hp_eq : s((F t₀).points p.1.1, (F t₀).points p.1.2) =
      s((F t₀).points i, (F t₀).points j) := by
    rw [Classical.choose_spec (exists_otherIdx_of_edge t₀ ht₀_spec.1), ← he_eq, ht_eq]
  rw [Sym2.eq_iff] at hp_eq
  rcases hp_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hp' : p = ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext
      ((F t₀).independent.injective h1) ((F t₀).independent.injective h2))
    have hk' : otherIdx p = k := hp' ▸ (otherIdx_eq_iff ⟨(i, j), hij⟩).mpr ⟨hik.symm, hjk.symm⟩
    have h1' : p.1.1 = i := (F t₀).independent.injective h1
    have h2' : p.1.2 = j := (F t₀).independent.injective h2
    subst ht_eq
    exact ssBasisEdgeBoundary_congr_idx Δ q t₀ h1' h2' hk' p.2 hij _ _
  · have hp' : p = ⟨(j, i), hij.symm⟩ := Subtype.ext (Prod.ext
      ((F t₀).independent.injective h1) ((F t₀).independent.injective h2))
    have hk' : otherIdx p = k :=
      hp' ▸ (otherIdx_eq_iff ⟨(j, i), hij.symm⟩).mpr ⟨hjk.symm, hik.symm⟩
    have h1' : p.1.1 = j := (F t₀).independent.injective h1
    have h2' : p.1.2 = i := (F t₀).independent.injective h2
    subst ht_eq
    exact (ssBasisEdgeBoundary_congr_idx Δ q t₀ h1' h2' hk' p.2 hij.symm _
      (by rw [Sym2.eq_swap, he_eq]; exact e.2)).trans
      (ssBasisEdgeBoundary_swap Δ q t₀ i j k hij _ _)

/-- **The reduced cubic spline space $\mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}})$**:
the span of the super-smooth B-spline basis functions $\mathcal{S}_{\mathrm{R}}$ inside
$\mathbb{S}_3^1(\Delta_{\mathrm{PS}})$. -/
@[expose] noncomputable def ReducedSplineSpace (q : VertexTriangles Δ) :
    Submodule ℝ (C1SplineSpace Δ) :=
  Submodule.span ℝ (Set.range (reducedBasis Δ q))

/-- Membership characterization for `ReducedSplineSpace Δ q`. -/
theorem mem_reducedSplineSpace_iff (q : VertexTriangles Δ) (S : C1SplineSpace Δ) :
    S ∈ ReducedSplineSpace Δ q ↔ S ∈ Submodule.span ℝ (Set.range (reducedBasis Δ q)) :=
  Iff.rfl

/-- Embedding `ReducedSplineSpace Δ q` into `SimplexSpline.triDomain F → ℝ`. -/
@[expose] noncomputable def reducedSplineSubspace (q : VertexTriangles Δ) :
    Submodule ℝ (SimplexSpline.triDomain F → ℝ) :=
  (ReducedSplineSpace Δ q).map (C1SplineSpace Δ).subtype

/-- **Theorem 15 (Section 5.1, lines 691--696)**:
$\mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}})$ is a linear subspace of
$\mathbb{S}_3^1(\Delta_{\mathrm{PS}})$. -/
theorem reducedSplineSpace_le_c1 (q : VertexTriangles Δ) :
    reducedSplineSubspace Δ q ≤ C1SplineSpace Δ := by
  rintro S ⟨S', _, rfl⟩
  exact S'.2

private lemma c2_smoothness_zero_on_closedSimplex (B : C1SplineSpace Δ) (t : ι)
    (hzero : Set.EqOn (extendDomain B.1) 0 (F t).closedSimplex) :
    (t ∈ Δ.symTriangles → ContDiffOn ℝ 2 (extendDomain B.1) (F t).closedSimplex) ∧
    ((∀ p : SubTriIdx, IsSmoothAcrossEdge 2
        (Δ.subTriangle t (psPt0 F (t, p)) (psPt1 F (t, p)) (psEdge_mem_triEdgeSet' t p))
        (Δ.subTriangle t (psPt1 F (t, p)) (psPt0 F (t, p))
          (psEdge_mem_triEdgeSet' t (subTriSwap p)))
        (extendDomain B.1)) ∧
      DifferentiableAt ℝ (fderiv ℝ (extendDomain B.1)) (Δ.triSplit t)) := by
  have hopen : extendDomain B.1 =ᶠ[𝓝 (Δ.triSplit t)] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(F t).openSimplex, (F t).isOpen_openSimplex.mem_nhds (Δ.triSplit_mem_openSimplex t),
        fun y hy ↦ hzero ((F t).openSimplex_subset_closedSimplex hy)⟩
  refine ⟨fun _ ↦ contDiffOn_const.congr fun y hy ↦ hzero hy, ⟨fun p ↦ ?_, ?_⟩⟩
  · rw [isSmoothAcrossEdge_iff]
    refine contDiffOn_const.congr fun y hy ↦ hzero ?_
    rcases interior_subset hy with h1 | h2
    · exact Δ.subTriangle_closedSimplex_subset t (psEdge_mem_triEdgeSet' t p) h1
    · exact Δ.subTriangle_closedSimplex_subset t (psEdge_mem_triEdgeSet' t (subTriSwap p)) h2
  · have hdiff0 : DifferentiableAt ℝ (fderiv ℝ (0 : EuclideanSpace ℝ (Fin 2) → ℝ))
        (Δ.triSplit t) := by simp
    exact hdiff0.congr_of_eventuallyEq hopen.fderiv

private lemma c2_smoothness_reducedBasis (q : VertexTriangles Δ) (d : ReducedDualIdx F Δ) (t : ι) :
    (t ∈ Δ.symTriangles →
      ContDiffOn ℝ 2 (extendDomain (reducedBasis Δ q d).1) (F t).closedSimplex) ∧
    ((∀ p : SubTriIdx, IsSmoothAcrossEdge 2
        (Δ.subTriangle t (psPt0 F (t, p)) (psPt1 F (t, p)) (psEdge_mem_triEdgeSet' t p))
        (Δ.subTriangle t (psPt1 F (t, p)) (psPt0 F (t, p))
          (psEdge_mem_triEdgeSet' t (subTriSwap p)))
        (extendDomain (reducedBasis Δ q d).1)) ∧
      DifferentiableAt ℝ (fderiv ℝ (extendDomain (reducedBasis Δ q d).1)) (Δ.triSplit t)) := by
  classical
  cases d with
  | vertex v r =>
    exact pro_c2_smoothness_bv Δ q v r t
  | symTri s =>
    by_cases hst : t = s.1
    · rcases s with ⟨s₀, hs₀⟩
      dsimp only at hst
      subst hst
      change (t ∈ Δ.symTriangles → ContDiffOn ℝ 2 (extendDomain (ssBasisSymTri Δ q t).1)
          (F t).closedSimplex) ∧ _
      have hcd := pro_c2_smoothness_t_bt Δ q hs₀
      have hsm : ∀ p : SubTriIdx, IsSmoothAcrossEdge 2
          (Δ.subTriangle t (psPt0 F (t, p)) (psPt1 F (t, p)) (psEdge_mem_triEdgeSet' t p))
          (Δ.subTriangle t (psPt1 F (t, p)) (psPt0 F (t, p))
            (psEdge_mem_triEdgeSet' t (subTriSwap p)))
          (extendDomain (ssBasisSymTri Δ q t).1) := fun p ↦ by
        rw [isSmoothAcrossEdge_iff]
        refine hcd.mono (interior_subset.trans (Set.union_subset ?_ ?_))
        · exact Δ.subTriangle_closedSimplex_subset t (psEdge_mem_triEdgeSet' t p)
        · exact Δ.subTriangle_closedSimplex_subset t (psEdge_mem_triEdgeSet' t (subTriSwap p))
      refine ⟨fun _ ↦ hcd, hsm, (rem_c2_smoothness_et Δ _ t (hsm ⟨(0, 1), by decide⟩)
        (hsm ⟨(1, 2), by decide⟩) (hsm ⟨(2, 0), by decide⟩)).2⟩
    · by_cases hsh : ∃ p : SubTriIdx,
          s((F s.1).points p.1.1, (F s.1).points p.1.2) ∈ SimplexSpline.triEdgeSet (F t)
      · obtain ⟨p, hp⟩ := hsh
        rcases p with ⟨⟨i, j⟩, hij⟩
        have hk_ex : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
          fin_cases i <;> fin_cases j <;> simp at hij
          exacts [⟨2, by decide, by decide⟩, ⟨1, by decide, by decide⟩,
            ⟨2, by decide, by decide⟩, ⟨0, by decide, by decide⟩,
            ⟨1, by decide, by decide⟩, ⟨0, by decide, by decide⟩]
        obtain ⟨k, hik, hjk⟩ := hk_ex
        obtain ⟨i', j', k', hij', hik', hjk', hi', hj'⟩ := exists_perm_of_mem_triEdgeSet (F t) hp
        have hnt := pro_c2_smoothness_nt_bt Δ q (t := s.1) (t' := t) (Ne.symm hst)
          hij hik hjk hij' hik' hjk' (by rw [hi', hj'])
        exact ⟨hnt.2, hnt.1⟩
      · push Not at hsh
        exact c2_smoothness_zero_on_closedSimplex Δ (reducedBasisSymTri Δ q s) t fun y hy ↦ by
          rw [extendDomain_apply_mem _ (Set.mem_iUnion.mpr ⟨t, hy⟩)]
          exact ssBasisSymTri_eq_zero_of_notMem Δ q hsh hy
  | nonSymEdge x =>
    rcases x with ⟨⟨s, ⟨e, he_tri⟩⟩, ⟨hs_ns, hs_edge⟩⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ := exists_perm_of_mem_triEdgeSet (F s) hs_edge
      have hred_eq : reducedBasis Δ q (.nonSymEdge ⟨(s, ⟨s(u, v), he_tri⟩), ⟨hs_ns, hs_edge⟩⟩) =
          ssBasisEdge Δ q s ⟨(i, j), hij⟩ := by
        dsimp only [reducedBasis]
        exact reducedBasisNonSymEdge_eq Δ q ⟨(s, ⟨s(u, v), he_tri⟩), ⟨hs_ns, hs_edge⟩⟩
          hij (by rw [hi, hj])
      rw [hred_eq]
      by_cases hbd : s(u, v) ∈ boundaryEdges F
      · have he_ij : s((F s).points i, (F s).points j) ∈ boundaryEdges F := by
          rw [hi, hj]; exact hbd
        rw [ssBasisEdge_eq_boundary Δ q hij hik hjk he_ij]
        by_cases hts : t = s
        · subst hts
          exact ⟨fun hts_mem ↦ absurd hts_mem hs_ns,
            (pro_c2_smoothness_bbe Δ q hij hik hjk he_ij).1⟩
        · exact c2_smoothness_zero_on_closedSimplex Δ (ssBasisEdgeBoundaryInner Δ q s i j k hij)
            t fun y hy ↦ by
              rw [extendDomain_apply_mem _ (Set.mem_iUnion.mpr ⟨t, hy⟩)]
              exact ssBasisEdgeBoundaryInner_eq_zero_of_notMem Δ q i j k hij he_ij hts hy
      · have hint : s(u, v) ∈ interiorEdges F := mem_interiorEdges_iff.mpr ⟨he_tri, hbd⟩
        obtain ⟨s', ⟨hs'ne, hs'e⟩, _⟩ := existsUnique_other_attachedTriangle_of_mem_interiorEdges
          Δ.conformal hint (mem_attachedTriangles_iff.mpr hs_edge)
        obtain ⟨i', j', k', hij', hik', hjk', hi', hj'⟩ :=
          exists_perm_of_mem_triEdgeSet (F s') hs'e
        have he_eq : s((F s').points i', (F s').points j') = s((F s).points i, (F s).points j) :=
          by rw [hi', hj', hi, hj]
        rw [ssBasisEdge_eq_interior Δ q hs'ne.symm hij hik hjk hij' hik' hjk' he_eq]
        by_cases hts : t = s
        · subst hts
          exact ⟨fun htm ↦ absurd htm hs_ns,
            (pro_c2_smoothness_be Δ q hs'ne.symm hij hik hjk hij' hik' hjk' he_eq).1⟩
        · by_cases hts' : t = s'
          · subst hts'
            have hbe := pro_c2_smoothness_be Δ q hs'ne hij' hik' hjk' hij hik hjk he_eq.symm
            exact ⟨hbe.2.2, hbe.2.1⟩
          · exact c2_smoothness_zero_on_closedSimplex Δ
              (ssBasisEdgeInterior Δ q s s' i j k i' j' k' hij hij') t fun y hy ↦ by
                rw [extendDomain_apply_mem _ (Set.mem_iUnion.mpr ⟨t, hy⟩)]
                exact ssBasisEdgeInterior_eq_zero_of_notMem Δ q hs'ne.symm hij hij' he_eq hts
                  hts' hy
  | bdryEdge e =>
    rcases e with ⟨e, he_bd⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨s, hs_edge, _⟩ := existsUnique_attachedTriangle_of_mem_boundaryEdges Δ.conformal he_bd
      obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ :=
        exists_perm_of_mem_triEdgeSet (F s) (mem_attachedTriangles_iff.mp (hs_edge ▸
          Finset.mem_singleton_self s))
      have hred_eq : reducedBasis Δ q (.bdryEdge ⟨s(u, v), he_bd⟩) =
          ssBasisEdgeBoundary Δ q s i j k hij (by rw [hi, hj]; exact he_bd) := by
        dsimp only [reducedBasis]
        exact reducedBasisBdryEdge_eq Δ q ⟨s(u, v), he_bd⟩ hij hik hjk (by rw [hi, hj])
      rw [hred_eq]
      by_cases hts : t = s
      · subst hts
        have hbe := pro_c2_smoothness_bbe Δ q hij hik hjk (by rw [hi, hj]; exact he_bd)
        exact ⟨hbe.2.2, hbe.2.1⟩
      · exact c2_smoothness_zero_on_closedSimplex Δ
          (ssBasisEdgeBoundary Δ q s i j k hij (by rw [hi, hj]; exact he_bd)) t fun y hy ↦ by
            rw [extendDomain_apply_mem _ (Set.mem_iUnion.mpr ⟨t, hy⟩)]
            exact ssBasisEdgeBoundary_eq_zero_of_notMem Δ q i j k hij
              (by rw [hi, hj]; exact he_bd) hts hy

/-- **Theorem 16 (Section 5.1, lines 698--707)**:
Every spline $S \in \mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}})$ satisfies:
- on every $t_{ijk} \in T_{\mathrm{S}}$, the restriction of $S$ to $t_{ijk}$ is $C^2$ smooth;
- on every $t_{ijk} \in T \setminus T_{\mathrm{S}}$, the restriction of $S$ to $t_{ijk}$ is $C^2$
  smooth across $[v_{ij}, v_{ijk}]$, $[v_{jk}, v_{ijk}]$, $[v_{ki}, v_{ijk}]$ and at $v_{ijk}$. -/
theorem reducedSpline_c2_smoothness (q : VertexTriangles Δ) {S : C1SplineSpace Δ}
    (hS : S ∈ ReducedSplineSpace Δ q) (t : ι) :
    (t ∈ Δ.symTriangles → ContDiffOn ℝ 2 (extendDomain S.1) (F t).closedSimplex) ∧
    ((∀ p : SubTriIdx, IsSmoothAcrossEdge 2
        (Δ.subTriangle t (psPt0 F (t, p)) (psPt1 F (t, p)) (psEdge_mem_triEdgeSet' t p))
        (Δ.subTriangle t (psPt1 F (t, p)) (psPt0 F (t, p))
          (psEdge_mem_triEdgeSet' t (subTriSwap p)))
        (extendDomain S.1)) ∧
      DifferentiableAt ℝ (fderiv ℝ (extendDomain S.1)) (Δ.triSplit t)) := by
  induction hS using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨d, rfl⟩ := hB
    exact c2_smoothness_reducedBasis Δ q d t
  | zero =>
    have h0 : extendDomain ((0 : C1SplineSpace Δ).1) = 0 := extendDomain_zero
    refine ⟨fun _ ↦ by rw [h0]; exact contDiffOn_const, ⟨fun p ↦ ?_, ?_⟩⟩
    · rw [isSmoothAcrossEdge_iff, h0]; exact contDiffOn_const
    · rw [h0]; simp
  | add S₁ S₂ _ _ ih₁ ih₂ =>
    have hadd : extendDomain ((S₁ + S₂).1) = extendDomain S₁.1 + extendDomain S₂.1 :=
      extendDomain_add S₁.1 S₂.1
    refine ⟨fun hts ↦ ?_, ⟨fun p ↦ ?_, ?_⟩⟩
    · rw [hadd]; exact (ih₁.1 hts).add (ih₂.1 hts)
    · rw [isSmoothAcrossEdge_iff, hadd]; exact (ih₁.2.1 p).add (ih₂.2.1 p)
    · have hopen : (F t).openSimplex ∈ 𝓝 (Δ.triSplit t) :=
        (F t).isOpen_openSimplex.mem_nhds (Δ.triSplit_mem_openSimplex t)
      have hsum_fd : fderiv ℝ (extendDomain S₁.1 + extendDomain S₂.1) =ᶠ[𝓝 (Δ.triSplit t)]
          fun y ↦ fderiv ℝ (extendDomain S₁.1) y + fderiv ℝ (extendDomain S₂.1) y := by
        filter_upwards [hopen] with y hy
        have hsub : (F t).openSimplex ⊆ SimplexSpline.triDomain F := fun z hz ↦
          Set.mem_iUnion.mpr ⟨t, (F t).openSimplex_subset_closedSimplex hz⟩
        have hd₁ : DifferentiableAt ℝ (extendDomain S₁.1) y :=
          ((S₁.2.1.mono hsub).differentiableOn one_ne_zero y hy).differentiableAt
            ((F t).isOpen_openSimplex.mem_nhds hy)
        have hd₂ : DifferentiableAt ℝ (extendDomain S₂.1) y :=
          ((S₂.2.1.mono hsub).differentiableOn one_ne_zero y hy).differentiableAt
            ((F t).isOpen_openSimplex.mem_nhds hy)
        exact fderiv_add hd₁ hd₂
      rw [hadd]
      exact (ih₁.2.2.add ih₂.2.2).congr_of_eventuallyEq hsum_fd
  | smul c S₁ _ ih₁ =>
    have hsm : extendDomain ((c • S₁).1) = c • extendDomain S₁.1 :=
      extendDomain_smul c S₁.1
    refine ⟨fun hts ↦ ?_, ⟨fun p ↦ ?_, ?_⟩⟩
    · rw [hsm]; exact (ih₁.1 hts).const_smul c
    · rw [isSmoothAcrossEdge_iff, hsm]; exact (ih₁.2.1 p).const_smul c
    · have hopen : (F t).openSimplex ∈ 𝓝 (Δ.triSplit t) :=
        (F t).isOpen_openSimplex.mem_nhds (Δ.triSplit_mem_openSimplex t)
      have hsm_fd : fderiv ℝ (c • extendDomain S₁.1) =ᶠ[𝓝 (Δ.triSplit t)]
          fun y ↦ c • fderiv ℝ (extendDomain S₁.1) y := by
        filter_upwards [hopen] with y hy
        have hsub : (F t).openSimplex ⊆ SimplexSpline.triDomain F := fun z hz ↦
          Set.mem_iUnion.mpr ⟨t, (F t).openSimplex_subset_closedSimplex hz⟩
        have hd₁ : DifferentiableAt ℝ (extendDomain S₁.1) y :=
          ((S₁.2.1.mono hsub).differentiableOn one_ne_zero y hy).differentiableAt
            ((F t).isOpen_openSimplex.mem_nhds hy)
        exact fderiv_const_smul hd₁ c
      rw [hsm]
      exact (ih₁.2.2.const_smul c).congr_of_eventuallyEq hsm_fd

end IndexAndBasis

end Papers.arxiv_2411_05170

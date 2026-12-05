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

public import Papers.arxiv_2411_05170.ReducedDualBasis

/-!
# Properties of the Reduced B-Spline Basis and Dimension Comparisons

This module formalizes Sections 5.3 and 5.4 (`lines 808--891`) of Grošelj and Speleers
(`arXiv:2411.05170v1`):
- cubic polynomial reproduction (`polyToC1Spline`, `th_poly_reproduction`, Theorem 22);
- local support, nonnegativity, partition of unity, and linear coordinate reproduction with
  Greville points (`redGrevilleVertex`, `redGrevilleSymTri`, `redGrevilleNonSymEdge`,
  `redGrevilleBdryEdge`, `reducedBasis_nonneg`, `sum_reducedBasis_eq_one`,
  `sum_redGreville_smul_reducedBasis_eq`, `th_red_basis_properties`, Theorem 23);
- exact degree-of-freedom specialization and comparison with $\mathbb{S}_3^1(\Delta_{\mathrm{PS}})$
  (`finrank_reducedSplineSpace_empty_sym`, `finrank_reducedSplineSpace_all_sym`,
  `finrank_reducedSplineSpace_le_c1`);
- explicit non-vacuity and strict-reduction evaluation on `mixedRefinement`
  (`finrank_c1SplineSpace_mixedRefinement`, `finrank_reducedSplineSpace_mixedRefinement`,
  `finrank_reducedSplineSpace_lt_c1_mixedRefinement`).

## Main declarations (`namespace Papers.arxiv_2411_05170`)

- **Cubic reproduction (Theorem 22)**: `polyToC1Spline`, `th_poly_reproduction`.
- **Greville points & basis properties (Theorem 23)**: `redGrevilleVertex`,
  `redGrevilleSymTri`, `redGrevilleNonSymEdge`, `redGrevilleBdryEdge`,
  `reducedBasisVertex_eq_zero_of_notMem`, `reducedBasisSymTri_eq_zero_of_notMem`,
  `reducedBasisNonSymEdge_eq_zero_of_notMem`, `reducedBasisBdryEdge_eq_zero_of_notMem`,
  `reducedBasis_nonneg`, `sum_reducedBasis_eq_one`, `sum_redGreville_smul_reducedBasis_eq`,
  `th_red_basis_properties`.
- **Dimension comparisons & mixed witness (Section 5.4)**: `finrank_reducedSplineSpace_empty_sym`,
  `finrank_reducedSplineSpace_all_sym`, `finrank_reducedSplineSpace_le_c1`,
  `finrank_c1SplineSpace_mixedRefinement`, `finrank_reducedSplineSpace_mixedRefinement`,
  `finrank_reducedSplineSpace_lt_c1_mixedRefinement`.

## Source correspondence

- `ps3_symmetries.tex` (`arXiv:2411.05170v1`), Sections 5.3--5.4
  (`lines 808--891`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05170

private lemma psPt0_def'' {ι : Type*} (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a : ι × SubTriIdx) : psPt0 F a = (F a.1).points a.2.1.1 := rfl
private lemma psPt1_def'' {ι : Type*} (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a : ι × SubTriIdx) : psPt1 F a = (F a.1).points a.2.1.2 := rfl
private lemma psEdge_def'' {ι : Type*} (F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (a : ι × SubTriIdx) : psEdge F a = s(psPt0 F a, psPt1 F a) := rfl
private lemma psMid_def'' {ι : Type*} [Fintype ι]
    {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (Δ : PowellSabinRefinement F) (a : ι × SubTriIdx) :
    psMid Δ a = Δ.edgeSplit (psEdge F a) := rfl
private lemma subTriSwap_def'' (p : SubTriIdx) : subTriSwap p = ⟨(p.1.2, p.1.1), p.2.symm⟩ := rfl
private lemma fin3_mem_perm'' {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (m : Fin 3) : m = i ∨ m = j ∨ m = k := by
  revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide

section PolynomialReproduction

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

/-- Canonical embedding of a bivariate cubic polynomial $P \in \mathbb{P}_3$ into the $C^1$ cubic
Powell--Sabin spline space $\mathbb{S}_3^1(\Delta_{\mathrm{PS}})$ by domain restriction. -/
@[expose] noncomputable def polyToC1Spline : SimplexSpline.polyFun2 3 →ₗ[ℝ] C1SplineSpace Δ where
  toFun P :=
    ⟨fun y ↦ P.1 y.1,
      ⟨(SimplexSpline.contDiff_of_mem_polyFun2 P.2).of_le le_top |>.contDiffOn.congr
        (fun _ hy ↦ extendDomain_apply_mem (fun z : SimplexSpline.triDomain F ↦ P.1 z.1) hy),
       fun _ ↦ ⟨P, fun _ _ ↦ rfl⟩⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem polyToC1Spline_apply (P : SimplexSpline.polyFun2 3) (x : SimplexSpline.triDomain F) :
    (polyToC1Spline Δ P).1 x = P.1 x.1 := rfl

@[simp]
theorem piecePoly_polyToC1Spline (P : SimplexSpline.polyFun2 3) (a : ι × SubTriIdx) :
    piecePoly Δ (polyToC1Spline Δ P) a = P :=
  eq_piecePoly_of_eq_on_closedSimplex Δ (polyToC1Spline Δ P) a fun _ _ ↦ rfl

@[simp]
theorem subTriPoly_polyToC1Spline (P : SimplexSpline.polyFun2 3) (t : ι)
    {vi vj : EuclideanSpace ℝ (Fin 2)} (h : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t)) :
    subTriPoly Δ (polyToC1Spline Δ P) t vi vj h = P := by
  obtain ⟨p, ⟨hp1, hp2⟩, _⟩ := PowellSabinRefinement.existsUnique_subTriIdx_eq t h
  rw [subTriPoly_eq_piecePoly Δ _ t h hp1 hp2, piecePoly_polyToC1Spline]

private lemma betaSubTri_polyToC1Spline (P : SimplexSpline.polyFun2 3) (t : ι) (p : SubTriIdx) :
    betaSubTri Δ (t, p) (polyToC1Spline Δ P) =
      cubicBlossom P ((F t).points p.1.1) ((F t).points p.1.2) (Δ.triSplit t) := by
  have ht := SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2
  rw [betaSubTri_eq_subTriPoly Δ _ t ht rfl rfl, subTriPoly_polyToC1Spline]

private lemma betaBdryEdge_polyToC1Spline (P : SimplexSpline.polyFun2 3)
    (e' : Δ.psBoundaryEdges) {t : ι} {vi vj : EuclideanSpace ℝ (Fin 2)}
    (ht : s(vi, vj) ∈ SimplexSpline.triEdgeSet (F t))
    (heq : e'.1 = s(vi, Δ.edgeSplit s(vi, vj))) :
    betaBdryEdge Δ e' (polyToC1Spline Δ P) =
      cubicBlossom P vi vj (Δ.edgeSplit s(vi, vj)) := by
  rw [betaBdryEdge_eq_subTriPoly Δ _ e' ht heq, subTriPoly_polyToC1Spline]

private lemma sum_subTriIdx_pairs {M : Type*} [AddCommMonoid M] (g : SubTriIdx → M)
    (hswap : ∀ p : SubTriIdx, g (subTriSwap p) = g p) :
    ∑ p : SubTriIdx, g p =
      (2 : ℕ) • (g (macroEdgeSlot 0) + g (macroEdgeSlot 1) + g (macroEdgeSlot 2)) := by
  have huniv : (Finset.univ : Finset SubTriIdx) =
      {macroEdgeSlot 0, subTriSwap (macroEdgeSlot 0),
       macroEdgeSlot 1, subTriSwap (macroEdgeSlot 1),
       macroEdgeSlot 2, subTriSwap (macroEdgeSlot 2)} := by
    ext ⟨⟨i, j⟩, hij⟩
    revert hij; fin_cases i <;> fin_cases j <;> decide
  rw [huniv,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide),
    hswap (macroEdgeSlot 0), hswap (macroEdgeSlot 1), hswap (macroEdgeSlot 2),
    two_nsmul]
  abel

private noncomputable def macroEdgeContribution (P : SimplexSpline.polyFun2 3)
    (q : VertexTriangles Δ) (t : ι) (k : Fin 3) : C1SplineSpace Δ :=
  let p := macroEdgeSlot k
  cubicBlossom P ((F t).points p.1.1) ((F t).points p.1.2)
    (omegaPointInterior Δ t ((F t).points k)) • ssBasisEdge Δ q t p

private lemma macroEdgeContribution_eq_of_perm (P : SimplexSpline.polyFun2 3)
    (q : VertexTriangles Δ) (t : ι) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    macroEdgeContribution Δ P q t k =
      cubicBlossom P ((F t).points i) ((F t).points j)
        (omegaPointInterior Δ t ((F t).points k)) • ssBasisEdge Δ q t ⟨(i, j), hij⟩ := by
  dsimp only [macroEdgeContribution]
  have hslot : macroEdgeSlot k = ⟨(i, j), hij⟩ ∨ macroEdgeSlot k = subTriSwap ⟨(i, j), hij⟩ := by
    have hcases : (macroEdgeSlot k).1 = (i, j) ∨ (macroEdgeSlot k).1 = (j, i) := by
      revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
    rcases hcases with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  rcases hslot with h | h
  · rw [h]
  · rw [h, ssBasisEdge_swap, subTriSwap_def'', cubicBlossom_comm12]

private lemma omegaPointInterior_eq_of_mem {t : ι} (ht : t ∈ Δ.symTriangles)
    (vk : EuclideanSpace ℝ (Fin 2)) : omegaPointInterior Δ t vk = vk := by
  classical rw [omegaPointInterior_def, ite_eq_left ht]

private lemma omegaPointBoundary_eq_interior {t : ι} (k : Fin 3) :
    omegaPointBoundary Δ t k = omegaPointInterior Δ t ((F t).points k) := by
  classical rw [omegaPointBoundary_def, omegaPointInterior_def]

private lemma cubicBlossom_fin3_perm (P : SimplexSpline.polyFun2 3)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cubicBlossom P (v i) (v j) (v k) = cubicBlossom P (v 0) (v 1) (v 2) := by
  have hcases :
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
    revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · exact cubicBlossom_comm23 P (v 0) (v 2) (v 1)
  · exact cubicBlossom_comm12 P (v 1) (v 0) (v 2)
  · exact (cubicBlossom_comm23 P (v 1) (v 2) (v 0)).trans (cubicBlossom_comm12 P (v 1) (v 0) (v 2))
  · exact (cubicBlossom_comm12 P (v 2) (v 0) (v 1)).trans (cubicBlossom_comm23 P (v 0) (v 2) (v 1))
  · exact cubicBlossom_comm13 P (v 2) (v 1) (v 0)

private lemma sum_macroEdges_tri (P : SimplexSpline.polyFun2 3) (q : VertexTriangles Δ)
    (t : ι) :
    ∑ k : Fin 3, macroEdgeContribution Δ P q t k ∈ ReducedSplineSpace Δ q := by
  classical
  by_cases hts : t ∈ Δ.symTriangles
  · let t₀ : SymTriIdx Δ := ⟨t, hts⟩
    have hom : ∀ (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
        cubicBlossom P ((F t).points i) ((F t).points j)
          (omegaPointInterior Δ t ((F t).points k)) =
        cubicBlossom P ((F t).points 0) ((F t).points 1) ((F t).points 2) := by
      intro i j k hij hik hjk
      rw [omegaPointInterior_eq_of_mem Δ hts]
      exact cubicBlossom_fin3_perm P (F t).points hij hik hjk
    have hsum : ∑ k : Fin 3, macroEdgeContribution Δ P q t k =
        cubicBlossom P ((F t).points 0) ((F t).points 1) ((F t).points 2) •
          reducedBasisSymTri Δ q t₀ := by
      rw [Fin.sum_univ_three,
        macroEdgeContribution_eq_of_perm Δ P q t (by decide : (1 : Fin 3) ≠ 2) (by decide)
          (by decide),
        macroEdgeContribution_eq_of_perm Δ P q t (by decide : (2 : Fin 3) ≠ 0) (by decide)
          (by decide),
        macroEdgeContribution_eq_of_perm Δ P q t (by decide : (0 : Fin 3) ≠ 1) (by decide)
          (by decide),
        hom 1 2 0 (by decide) (by decide) (by decide),
        hom 2 0 1 (by decide) (by decide) (by decide),
        hom 0 1 2 (by decide) (by decide) (by decide),
        ← smul_add, ← smul_add, reducedBasisSymTri_def, ssBasisSymTri_def]
      ac_rfl
    rw [hsum]
    exact Submodule.smul_mem _ _ (reducedBasis_mem Δ q (.symTri t₀))
  · refine Submodule.sum_mem _ fun k _ ↦ ?_
    let p := macroEdgeSlot k
    let e : SimplexSpline.triEdges F :=
      ⟨s((F t).points p.1.1, (F t).points p.1.2),
        (SimplexSpline.mem_triEdges_iff F).mpr
          ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2⟩⟩
    let x : NonSymEdgeIdx Δ := ⟨(t, e), ⟨hts, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) p.2⟩⟩
    have hred : ssBasisEdge Δ q t p = reducedBasisNonSymEdge Δ q x :=
      (reducedBasisNonSymEdge_eq Δ q x p.2 rfl).symm
    dsimp only [macroEdgeContribution]
    rw [hred]
    exact Submodule.smul_mem _ _ (reducedBasis_mem Δ q (.nonSymEdge x))

private noncomputable def psBdryOfMacro (e : MacroBdryEdgeIdx F) :
    Finset Δ.psBoundaryEdges := by
  classical
  exact Finset.univ.filter fun e' ↦ ∃ (t : ι) (i j : Fin 3), i ≠ j ∧
    s((F t).points i, (F t).points j) = e.1 ∧
    (e'.1 = s((F t).points i, Δ.edgeSplit e.1) ∨
     e'.1 = s((F t).points j, Δ.edgeSplit e.1))

private lemma psBdryOfMacro_mem_iff (e : MacroBdryEdgeIdx F) (e' : Δ.psBoundaryEdges) :
    e' ∈ psBdryOfMacro Δ e ↔ ∃ (t : ι) (i j : Fin 3), i ≠ j ∧
      s((F t).points i, (F t).points j) = e.1 ∧
      (e'.1 = s((F t).points i, Δ.edgeSplit e.1) ∨
       e'.1 = s((F t).points j, Δ.edgeSplit e.1)) := by
  classical simp [psBdryOfMacro]

private lemma psBdryOfMacro_eq_pair (e : MacroBdryEdgeIdx F)
    {t : ι} {i j : Fin 3} (hij : i ≠ j)
    (he_eq : s((F t).points i, (F t).points j) = e.1) :
    ∃ (h1 : psEdge F (t, ⟨(i, j), hij⟩) ∈ boundaryEdges F)
      (h2 : psEdge F (t, ⟨(j, i), hij.symm⟩) ∈ boundaryEdges F),
      mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩ h1 ≠ mkPsBoundaryEdge Δ t ⟨(j, i), hij.symm⟩ h2 ∧
      psBdryOfMacro Δ e =
        {mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩ h1,
         mkPsBoundaryEdge Δ t ⟨(j, i), hij.symm⟩ h2} := by
  have h1 : psEdge F (t, ⟨(i, j), hij⟩) ∈ boundaryEdges F := by
    rw [psEdge_def'', psPt0_def'', psPt1_def'', he_eq]; exact e.2
  have h2 : psEdge F (t, ⟨(j, i), hij.symm⟩) ∈ boundaryEdges F := by
    rw [psEdge_def'', psPt0_def'', psPt1_def'', Sym2.eq_swap, he_eq]; exact e.2
  refine ⟨h1, h2, ?_, ?_⟩
  · intro heq
    have hval := congrArg Subtype.val heq
    rw [mkPsBoundaryEdge_coe, mkPsBoundaryEdge_coe, psMid_def'', psMid_def'', psPt0_def'',
      psPt0_def'', psEdge_def'', psEdge_def'', psPt0_def'', psPt1_def'', psPt0_def'', psPt1_def'',
      Sym2.eq_swap (a := (F t).points j) (b := (F t).points i), Sym2.eq_iff] at hval
    dsimp only at hval
    rcases hval with ⟨hpts, _⟩ | ⟨hpts, _⟩
    · exact hij ((F t).independent.injective hpts)
    · have htri : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdges F :=
        (SimplexSpline.mem_triEdges_iff F).mpr
          ⟨t, SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij⟩
      exact Δ.edgeSplit_notMem_triVertices htri
        (hpts ▸ SimplexSpline.point_mem_triVertices F t i)
  · ext e'
    rw [psBdryOfMacro_mem_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t', i', j', hij', he'_eq, he'_or⟩
      have ht_uniq := existsUnique_boundaryTri_of_mem Δ e.2
      have ht' : t' = t :=
        ht_uniq.unique (he'_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t') hij')
          (he_eq ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij)
      subst ht'
      have hpair : s((F t').points i', (F t').points j') =
          s((F t').points i, (F t').points j) := he'_eq.trans he_eq.symm
      rw [Sym2.eq_iff] at hpair
      have hpts : (F t').points i' = (F t').points i ∧ (F t').points j' = (F t').points j ∨
          (F t').points i' = (F t').points j ∧ (F t').points j' = (F t').points i := hpair
      have he'val : e'.1 = s((F t').points i, Δ.edgeSplit e.1) ∨
          e'.1 = s((F t').points j, Δ.edgeSplit e.1) := by
        rcases hpts with ⟨hi', hj'⟩ | ⟨hi', hj'⟩
        · rcases he'_or with h | h <;> [left; right] <;> simpa [hi', hj'] using h
        · rcases he'_or with h | h <;> [right; left] <;> simpa [hi', hj'] using h
      rcases he'val with h | h
      · left; apply Subtype.ext
        rw [h, mkPsBoundaryEdge_coe, psPt0_def'', psMid_def'', psEdge_def'', psPt0_def'',
          psPt1_def'', he_eq]
      · right; apply Subtype.ext
        rw [h, mkPsBoundaryEdge_coe, psPt0_def'', psMid_def'', psEdge_def'', psPt0_def'',
          psPt1_def'', Sym2.eq_swap (a := (F t').points j) (b := (F t').points i), he_eq]
    · rintro (rfl | rfl)
      · refine ⟨t, i, j, hij, he_eq, Or.inl ?_⟩
        rw [mkPsBoundaryEdge_coe, psPt0_def'', psMid_def'', psEdge_def'', psPt0_def'', psPt1_def'',
          he_eq]
      · refine ⟨t, i, j, hij, he_eq, Or.inr ?_⟩
        rw [mkPsBoundaryEdge_coe, psPt0_def'', psMid_def'', psEdge_def'', psPt0_def'', psPt1_def'',
          Sym2.eq_swap (a := (F t).points j) (b := (F t).points i), he_eq]

private lemma psBdryOfMacro_disjoint :
    ((Finset.univ : Finset (MacroBdryEdgeIdx F)) : Set (MacroBdryEdgeIdx F)).PairwiseDisjoint
      (psBdryOfMacro Δ) := by
  classical
  intro e₁ _ e₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e' he'1 he'2
  rw [psBdryOfMacro_mem_iff] at he'1 he'2
  rcases he'1 with ⟨t₁, i₁, j₁, hij₁, he₁_eq, he'1_or⟩
  rcases he'2 with ⟨t₂, i₂, j₂, hij₂, he₂_eq, he'2_or⟩
  have h1_tri : e₁.1 ∈ SimplexSpline.triEdges F := boundaryEdges_subset_triEdges F e₁.2
  have h2_tri : e₂.1 ∈ SimplexSpline.triEdges F := boundaryEdges_subset_triEdges F e₂.2
  have hne_m := Δ.edgeSplit_notMem_triVertices h1_tri
  have chk : ∀ {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}, v₁ ∈ SimplexSpline.triVertices F →
      v₂ ∈ SimplexSpline.triVertices F →
      s(v₁, Δ.edgeSplit e₁.1) = s(v₂, Δ.edgeSplit e₂.1) → False := fun hv₁ hv₂ heq ↦ by
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hm⟩ | ⟨_, hm⟩
    · exact hne (Subtype.ext (Δ.edgeSplit_injOn_triEdges h1_tri h2_tri hm))
    · exact hne_m (hm ▸ hv₂)
  rcases he'1_or with h₁ | h₁ <;> rcases he'2_or with h₂ | h₂ <;>
    exact chk (by first | exact SimplexSpline.point_mem_triVertices F t₁ i₁ |
        exact SimplexSpline.point_mem_triVertices F t₁ j₁)
      (by first | exact SimplexSpline.point_mem_triVertices F t₂ i₂ |
        exact SimplexSpline.point_mem_triVertices F t₂ j₂)
      (h₁.symm.trans h₂)

private lemma psBdryOfMacro_biUnion :
    (Finset.univ : Finset (MacroBdryEdgeIdx F)).biUnion (psBdryOfMacro Δ) = Finset.univ := by
  classical
  ext e'
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, psBdryOfMacro_mem_iff]
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨e, he, v, hv, he'_eq⟩ := (Δ.mem_psBoundaryEdges_iff).mp e'.2
  obtain ⟨t, ht_set, _⟩ := existsUnique_attachedTriangle_of_mem_boundaryEdges Δ.conformal he
  have hte : e ∈ SimplexSpline.triEdgeSet (F t) :=
    mem_attachedTriangles_iff.mp (ht_set ▸ Finset.mem_singleton_self t)
  induction e using Sym2.ind with
  | _ u w =>
    obtain ⟨i, j, _, hij, _, _, hi, hj⟩ := exists_perm_of_mem_triEdgeSet (F t) hte
    refine ⟨⟨s(u, w), he⟩, t, i, j, hij, by rw [hi, hj], ?_⟩
    rcases Sym2.mem_iff.mp hv with h | h
    · left; rw [he'_eq, h, hi]
    · right; rw [he'_eq, h, hj]

/-- **Theorem 22**:
Every bivariate cubic polynomial $P \in \mathbb{P}_3$ (embedded via `polyToC1Spline Δ P`) belongs to
the reduced cubic spline space $\mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}})$. -/
theorem th_poly_reproduction (q : VertexTriangles Δ) (P : SimplexSpline.polyFun2 3) :
    polyToC1Spline Δ P ∈ ReducedSplineSpace Δ q := by
  classical
  let S := polyToC1Spline Δ P
  have hc1 : polyToC1Spline Δ P =
      (∑ v : SimplexSpline.triVertices F, ∑ r : Fin 3,
        betaVertex Δ q v r S • c1BasisVertex Δ q v r) +
      (∑ a : ι × SubTriIdx, betaSubTri Δ a S • c1BasisSubTri Δ q a) +
      (∑ e' : Δ.psBoundaryEdges, betaBdryEdge Δ e' S • c1BasisBdryEdge Δ q e') :=
    th_c1_basis Δ q S
  change S ∈ ReducedSplineSpace Δ q
  rw [show S =
      (∑ v : SimplexSpline.triVertices F, ∑ r : Fin 3,
        betaVertex Δ q v r S • c1BasisVertex Δ q v r) +
      (∑ a : ι × SubTriIdx, betaSubTri Δ a S • c1BasisSubTri Δ q a) +
      (∑ e' : Δ.psBoundaryEdges, betaBdryEdge Δ e' S • c1BasisBdryEdge Δ q e') from hc1]
  have hV : ∑ v : SimplexSpline.triVertices F, ∑ r : Fin 3,
      betaVertex Δ q v r S • c1BasisVertex Δ q v r ∈ ReducedSplineSpace Δ q := by
    refine Submodule.sum_mem _ fun v _ ↦ Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ ?_
    rw [← reducedBasisVertex_def Δ q v r]
    exact reducedBasis_mem Δ q (.vertex v r)
  rw [add_assoc]
  refine Submodule.add_mem _ hV ?_
  let pairSum (t : ι) (p : SubTriIdx) : C1SplineSpace Δ :=
    cubicBlossom P ((F t).points p.1.1) ((F t).points p.1.2) (Δ.triSplit t) •
      (c1BasisSubTri Δ q (t, p) + c1BasisSubTri Δ q (t, subTriSwap p))
  have hpairSwap : ∀ (t : ι) (p : SubTriIdx), pairSum t (subTriSwap p) = pairSum t p := by
    intro t p
    dsimp only [pairSum]
    have hsw : subTriSwap (subTriSwap p) = p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl
    rw [hsw, subTriSwap_def'', cubicBlossom_comm12, add_comm]
  have hsubSum : (∑ a : ι × SubTriIdx, betaSubTri Δ a S • c1BasisSubTri Δ q a) =
      ∑ t : ι, ∑ k : Fin 3, pairSum t (macroEdgeSlot k) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h1 : ∑ p : SubTriIdx, betaSubTri Δ (t, p) S • c1BasisSubTri Δ q (t, p) =
        ∑ p : SubTriIdx, (1 / 2 : ℝ) • pairSum t p := by
      have hhalf : ∑ p : SubTriIdx, betaSubTri Δ (t, p) S • c1BasisSubTri Δ q (t, p) =
          ∑ p : SubTriIdx, betaSubTri Δ (t, subTriSwap p) S •
            c1BasisSubTri Δ q (t, subTriSwap p) :=
        (Equiv.sum_comp (Equiv.mk subTriSwap subTriSwap
          (fun p ↦ by rcases p with ⟨⟨_, _⟩, _⟩; rfl)
          (fun p ↦ by rcases p with ⟨⟨_, _⟩, _⟩; rfl))
          (fun p ↦ betaSubTri Δ (t, p) S • c1BasisSubTri Δ q (t, p))).symm
      apply smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0)
      dsimp only
      rw [two_smul]
      conv_lhs =>
        arg 2
        rw [hhalf]
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hsw_b : betaSubTri Δ (t, subTriSwap p) S = betaSubTri Δ (t, p) S := by
        rw [betaSubTri_polyToC1Spline, betaSubTri_polyToC1Spline, subTriSwap_def'']
        exact cubicBlossom_comm12 P _ _ _
      rw [hsw_b, betaSubTri_polyToC1Spline]
      dsimp only [pairSum]
      rw [← smul_add, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
    rw [h1, ← Finset.smul_sum, sum_subTriIdx_pairs _ (hpairSwap t), two_nsmul, ← two_smul ℝ,
      smul_smul, show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, one_smul, Fin.sum_univ_three]
  let triEdgeVal (t : ι) (e : Sym2 (EuclideanSpace ℝ (Fin 2))) : C1SplineSpace Δ :=
    if h : e ∈ SimplexSpline.triEdgeSet (F t) then
      pairSum t ⟨(Classical.choose (exists_otherIdx_of_edge t h)).1,
        (Classical.choose (exists_otherIdx_of_edge t h)).2⟩
    else 0
  have htriEdgeVal_eq : ∀ {t : ι} {i j : Fin 3} (hij : i ≠ j),
      triEdgeVal t s((F t).points i, (F t).points j) = pairSum t ⟨(i, j), hij⟩ := by
    intro t i j hij
    have he : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t) :=
      SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
    dsimp only [triEdgeVal]
    rw [dite_eq_left he]
    set p := Classical.choose (exists_otherIdx_of_edge t he)
    have hp : s((F t).points p.1.1, (F t).points p.1.2) =
        s((F t).points i, (F t).points j) := Classical.choose_spec (exists_otherIdx_of_edge t he)
    rw [Sym2.eq_iff] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp_eq : p = ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext
        ((F t).independent.injective h1) ((F t).independent.injective h2))
      rw [show (⟨p.1, p.2⟩ : SubTriIdx) = p from rfl, hp_eq]
    · have hp_eq : p = subTriSwap ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext
        ((F t).independent.injective h1) ((F t).independent.injective h2))
      rw [show (⟨p.1, p.2⟩ : SubTriIdx) = p from rfl, hp_eq, hpairSwap]
  have htriToEdge : (∑ t : ι, ∑ k : Fin 3, pairSum t (macroEdgeSlot k)) =
      ∑ e ∈ SimplexSpline.triEdges F, ∑ t : ι, triEdgeVal t e := by
    have hrow : ∀ t : ι, (∑ k : Fin 3, pairSum t (macroEdgeSlot k)) =
        ∑ e ∈ SimplexSpline.triEdges F, triEdgeVal t e := by
      intro t
      have hsub : SimplexSpline.triEdgeSet (F t) ⊆ SimplexSpline.triEdges F := fun e he ↦
        (SimplexSpline.mem_triEdges_iff F).mpr ⟨t, he⟩
      rw [← Finset.sum_subset hsub (fun e _ hne ↦ by
        dsimp only [triEdgeVal]; rw [dite_eq_right hne])]
      have hset : SimplexSpline.triEdgeSet (F t) =
          {s((F t).points 1, (F t).points 2),
           s((F t).points 2, (F t).points 0),
           s((F t).points 0, (F t).points 1)} := by
        ext e; simp only [SimplexSpline.mem_triEdgeSet_iff_exists, Fin.exists_fin_succ,
          Fin.exists_fin_zero, Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hne12_20 : s((F t).points 1, (F t).points 2) ≠
          s((F t).points 2, (F t).points 0) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd ((F t).independent.injective h1) (by decide)
        · exact absurd ((F t).independent.injective h1) (by decide)
      have hne12_01 : s((F t).points 1, (F t).points 2) ≠
          s((F t).points 0, (F t).points 1) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd ((F t).independent.injective h1) (by decide)
        · exact absurd ((F t).independent.injective h2) (by decide)
      have hne20_01 : s((F t).points 2, (F t).points 0) ≠
          s((F t).points 0, (F t).points 1) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd ((F t).independent.injective h1) (by decide)
        · exact absurd ((F t).independent.injective h1) (by decide)
      rw [hset, Finset.sum_insert (by simp [hne12_20, hne12_01]), Finset.sum_pair hne20_01,
        htriEdgeVal_eq (by decide : (1 : Fin 3) ≠ 2),
        htriEdgeVal_eq (by decide : (2 : Fin 3) ≠ 0),
        htriEdgeVal_eq (by decide : (0 : Fin 3) ≠ 1),
        Fin.sum_univ_three, add_assoc]
      rfl
    rw [Finset.sum_congr rfl fun t _ ↦ hrow t, Finset.sum_comm]
  have hbdSum : (∑ e' : Δ.psBoundaryEdges, betaBdryEdge Δ e' S • c1BasisBdryEdge Δ q e') =
      ∑ e : MacroBdryEdgeIdx F, ∑ e' ∈ psBdryOfMacro Δ e,
        betaBdryEdge Δ e' S • c1BasisBdryEdge Δ q e' := by
    let g : Δ.psBoundaryEdges → C1SplineSpace Δ :=
      fun e' ↦ betaBdryEdge Δ e' S • c1BasisBdryEdge Δ q e'
    have h1 : (∑ e' : Δ.psBoundaryEdges, g e') = ∑ e' ∈ Finset.univ, g e' := rfl
    rw [h1, ← psBdryOfMacro_biUnion Δ, Finset.sum_biUnion (psBdryOfMacro_disjoint Δ),
      ← Finset.sum_coe_sort Finset.univ]
  rw [hsubSum, htriToEdge, hbdSum, ← interiorEdges_union_boundaryEdges F,
    Finset.sum_union (disjoint_interiorEdges_boundaryEdges F)]
  let macroContribEdge (e : Sym2 (EuclideanSpace ℝ (Fin 2))) (t : ι) : C1SplineSpace Δ :=
    if h : e ∈ SimplexSpline.triEdgeSet (F t) then
      let p := Classical.choose (exists_otherIdx_of_edge t h)
      macroEdgeContribution Δ P q t (otherIdx p)
    else 0
  have hmacroContribEdge_eq : ∀ {t : ι} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
      macroContribEdge s((F t).points i, (F t).points j) t = macroEdgeContribution Δ P q t k := by
    intro t i j k hij hik hjk
    have he : s((F t).points i, (F t).points j) ∈ SimplexSpline.triEdgeSet (F t) :=
      SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij
    dsimp only [macroContribEdge]
    rw [dite_eq_left he]
    set p := Classical.choose (exists_otherIdx_of_edge t he)
    have hp : s((F t).points p.1.1, (F t).points p.1.2) =
        s((F t).points i, (F t).points j) := Classical.choose_spec (exists_otherIdx_of_edge t he)
    have hk_eq : otherIdx p = k := by
      rw [Sym2.eq_iff] at hp
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hp' : p = ⟨(i, j), hij⟩ := Subtype.ext (Prod.ext
          ((F t).independent.injective h1) ((F t).independent.injective h2))
        exact hp' ▸ (otherIdx_eq_iff ⟨(i, j), hij⟩).mpr ⟨hik.symm, hjk.symm⟩
      · have hp' : p = ⟨(j, i), hij.symm⟩ := Subtype.ext (Prod.ext
          ((F t).independent.injective h1) ((F t).independent.injective h2))
        exact hp' ▸ (otherIdx_eq_iff ⟨(j, i), hij.symm⟩).mpr ⟨hjk.symm, hik.symm⟩
    rw [hk_eq]
  have hint_eq : (∑ e ∈ interiorEdges F, ∑ t : ι, triEdgeVal t e) =
      ∑ e ∈ interiorEdges F, ∑ t : ι, macroContribEdge e t := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨t₁, ht₁_mem⟩ :=
      (SimplexSpline.mem_triEdges_iff F).mp (interiorEdges_subset_triEdges F he)
    obtain ⟨t₂, ⟨hne, ht₂_mem⟩, _⟩ := existsUnique_other_attachedTriangle_of_mem_interiorEdges
      Δ.conformal he (mem_attachedTriangles_iff.mpr ht₁_mem)
    have hatt : attachedTriangles F e = {t₁, t₂} :=
      attachedTriangles_eq_pair_of_mem_interiorEdges Δ.conformal he hne.symm ht₁_mem ht₂_mem
    have hzeroL : ∀ t ∉ ({t₁, t₂} : Finset ι), triEdgeVal t e = 0 := fun t ht ↦ by
      have hne_mem : e ∉ SimplexSpline.triEdgeSet (F t) := fun hmem ↦
        ht (hatt ▸ mem_attachedTriangles_iff.mpr hmem)
      dsimp only [triEdgeVal]; rw [dite_eq_right hne_mem]
    have hzeroR : ∀ t ∉ ({t₁, t₂} : Finset ι), macroContribEdge e t = 0 := fun t ht ↦ by
      have hne_mem : e ∉ SimplexSpline.triEdgeSet (F t) := fun hmem ↦
        ht (hatt ▸ mem_attachedTriangles_iff.mpr hmem)
      dsimp only [macroContribEdge]; rw [dite_eq_right hne_mem]
    rw [← Finset.sum_subset (Finset.subset_univ ({t₁, t₂} : Finset ι))
        (fun t _ ht ↦ hzeroL t ht),
      ← Finset.sum_subset (Finset.subset_univ ({t₁, t₂} : Finset ι))
        (fun t _ ht ↦ hzeroR t ht),
      Finset.sum_pair hne.symm, Finset.sum_pair hne.symm]
    induction e using Sym2.ind with
    | _ u w =>
      obtain ⟨i₁, j₁, k₁, hij₁, hik₁, hjk₁, hu₁, hv₁⟩ :=
        exists_perm_of_mem_triEdgeSet (F t₁) ht₁_mem
      obtain ⟨i₂, j₂, k₂, hij₂, hik₂, hjk₂, hu₂, hv₂⟩ :=
        exists_perm_of_mem_triEdgeSet (F t₂) ht₂_mem
      have he₁ : s((F t₁).points i₁, (F t₁).points j₁) = s(u, w) := by rw [hu₁, hv₁]
      have he₂ : s((F t₂).points i₂, (F t₂).points j₂) = s(u, w) := by rw [hu₂, hv₂]
      have he_eq : s((F t₂).points i₂, (F t₂).points j₂) =
          s((F t₁).points i₁, (F t₁).points j₁) := he₂.trans he₁.symm
      rw [← he₁, htriEdgeVal_eq hij₁, hmacroContribEdge_eq hij₁ hik₁ hjk₁,
        ← he_eq, htriEdgeVal_eq hij₂, hmacroContribEdge_eq hij₂ hik₂ hjk₂,
        macroEdgeContribution_eq_of_perm Δ P q t₁ hij₁ hik₁ hjk₁,
        macroEdgeContribution_eq_of_perm Δ P q t₂ hij₂ hik₂ hjk₂,
        ssBasisEdge_eq_interior Δ q hne.symm hij₁ hik₁ hjk₁ hij₂ hik₂ hjk₂ he_eq,
        ssBasisEdge_eq_interior Δ q hne hij₂ hik₂ hjk₂ hij₁ hik₁ hjk₁ he_eq.symm]
      have hw₁ := omegaPointInterior_spec Δ hne.symm hij₁ hik₁ hjk₁ hij₂ hik₂ hjk₂ he_eq
      have hw₂ := omegaPointInterior_spec Δ hne hij₂ hik₂ hjk₂ hij₁ hik₁ hjk₁ he_eq.symm
      have hsw2 : cubicBlossom P ((F t₂).points i₂) ((F t₂).points j₂) =
          cubicBlossom P ((F t₁).points i₁) ((F t₁).points j₁) := by
        ext z; rw [Sym2.eq_iff] at he_eq
        rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; exact cubicBlossom_comm12 P _ _ z
      have hb₁ : cubicBlossom P ((F t₁).points i₁) ((F t₁).points j₁) (Δ.triSplit t₁) =
          (1 - omegaWeightInterior Δ t₁ t₂ s((F t₁).points i₁, (F t₁).points j₁) k₁ k₂) *
            cubicBlossom P ((F t₁).points i₁) ((F t₁).points j₁)
              (omegaPointInterior Δ t₁ ((F t₁).points k₁)) +
          omegaWeightInterior Δ t₁ t₂ s((F t₁).points i₁, (F t₁).points j₁) k₁ k₂ *
            cubicBlossom P ((F t₁).points i₁) ((F t₁).points j₁)
              (omegaPointInterior Δ t₂ ((F t₂).points k₂)) := by
        conv_lhs => rw [hw₁]
        exact cubicBlossom_affine_thd P _ _ _ _ _
      have hb₂ : cubicBlossom P ((F t₂).points i₂) ((F t₂).points j₂) (Δ.triSplit t₂) =
          (1 - omegaWeightInterior Δ t₂ t₁ s((F t₁).points i₁, (F t₁).points j₁) k₂ k₁) *
            cubicBlossom P ((F t₁).points i₁) ((F t₁).points j₁)
              (omegaPointInterior Δ t₂ ((F t₂).points k₂)) +
          omegaWeightInterior Δ t₂ t₁ s((F t₁).points i₁, (F t₁).points j₁) k₂ k₁ *
            cubicBlossom P ((F t₁).points i₁) ((F t₁).points j₁)
              (omegaPointInterior Δ t₁ ((F t₁).points k₁)) := by
        conv_lhs => rw [hw₂]
        rw [cubicBlossom_affine_thd P ((F t₂).points i₂) ((F t₂).points j₂), hsw2, he_eq]
      dsimp only [pairSum]
      rw [subTriSwap_def'', subTriSwap_def'', ssBasisEdgeInterior_def, ssBasisEdgeInterior_def,
        he_eq, hb₁, hb₂, hsw2]
      module
  have hbd_eq : (∑ e ∈ boundaryEdges F, ∑ t : ι, triEdgeVal t e) +
      (∑ e : MacroBdryEdgeIdx F, ∑ e' ∈ psBdryOfMacro Δ e,
        betaBdryEdge Δ e' S • c1BasisBdryEdge Δ q e') =
      (∑ e ∈ boundaryEdges F, ∑ t : ι, macroContribEdge e t) +
      ∑ e : MacroBdryEdgeIdx F,
        redBetaBdryEdge Δ e S • reducedBasisBdryEdge Δ q e := by
    rw [← Finset.sum_coe_sort (boundaryEdges F) (fun e ↦ ∑ t : ι, triEdgeVal t e),
      ← Finset.sum_coe_sort (boundaryEdges F) (fun e ↦ ∑ t : ι, macroContribEdge e t),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    obtain ⟨t, ht_set, _⟩ := existsUnique_attachedTriangle_of_mem_boundaryEdges Δ.conformal e.2
    have ht_mem : e.1 ∈ SimplexSpline.triEdgeSet (F t) :=
      mem_attachedTriangles_iff.mp (ht_set ▸ Finset.mem_singleton_self t)
    have hzeroL : ∀ s ≠ t, triEdgeVal s e.1 = 0 := fun s hs ↦ by
      have hns : e.1 ∉ SimplexSpline.triEdgeSet (F s) := fun hmem ↦
        hs (by have := ht_set ▸ mem_attachedTriangles_iff.mpr hmem; simpa using this)
      dsimp only [triEdgeVal]; rw [dite_eq_right hns]
    have hzeroR : ∀ s ≠ t, macroContribEdge e.1 s = 0 := fun s hs ↦ by
      have hns : e.1 ∉ SimplexSpline.triEdgeSet (F s) := fun hmem ↦
        hs (by have := ht_set ▸ mem_attachedTriangles_iff.mpr hmem; simpa using this)
      dsimp only [macroContribEdge]; rw [dite_eq_right hns]
    rw [Fintype.sum_eq_single t hzeroL, Fintype.sum_eq_single t hzeroR]
    rcases e with ⟨e', he_bd⟩
    induction e' using Sym2.ind with
    | _ u w =>
      obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ := exists_perm_of_mem_triEdgeSet (F t) ht_mem
      have he_eq : s((F t).points i, (F t).points j) = s(u, w) := by rw [hi, hj]
      obtain ⟨hbd1, hbd2, hne_p, hpair_p⟩ := psBdryOfMacro_eq_pair Δ ⟨s(u, w), he_bd⟩ hij he_eq
      rw [hpair_p, Finset.sum_pair hne_p,
        show (⟨s(u, w), he_bd⟩ : MacroBdryEdgeIdx F).1 = s((F t).points i, (F t).points j) from
          he_eq.symm,
        htriEdgeVal_eq hij, hmacroContribEdge_eq hij hik hjk,
        macroEdgeContribution_eq_of_perm Δ P q t hij hik hjk,
        ssBasisEdge_eq_boundary Δ q hij hik hjk (he_eq.symm ▸ he_bd),
        reducedBasisBdryEdge_eq Δ q ⟨s(u, w), he_bd⟩ hij hik hjk he_eq]
      have hw := omegaPointBoundary_spec Δ (t := t) hij hik hjk
      have hb : cubicBlossom P ((F t).points i) ((F t).points j) (Δ.triSplit t) =
          (1 - omegaWeightBoundary Δ t k) *
            cubicBlossom P ((F t).points i) ((F t).points j)
              (omegaPointInterior Δ t ((F t).points k)) +
          omegaWeightBoundary Δ t k *
            cubicBlossom P ((F t).points i) ((F t).points j)
              (Δ.edgeSplit s((F t).points i, (F t).points j)) := by
        conv_lhs => rw [hw, omegaPointBoundary_eq_interior]
        exact cubicBlossom_affine_thd P _ _ _ _ _
      have hb1 : betaBdryEdge Δ (mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩ hbd1) S =
          cubicBlossom P ((F t).points i) ((F t).points j)
            (Δ.edgeSplit s((F t).points i, (F t).points j)) :=
        betaBdryEdge_polyToC1Spline Δ P _ (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij) rfl
      have hb2 : betaBdryEdge Δ (mkPsBoundaryEdge Δ t ⟨(j, i), hij.symm⟩ hbd2) S =
          cubicBlossom P ((F t).points i) ((F t).points j)
            (Δ.edgeSplit s((F t).points i, (F t).points j)) := by
        rw [betaBdryEdge_polyToC1Spline Δ P _
            (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij.symm) (by
          rw [mkPsBoundaryEdge_coe, psPt0_def'', psMid_def'', psEdge_def'', psPt0_def'',
            psPt1_def'']),
          Sym2.eq_swap, cubicBlossom_comm12]
      have hred_b : redBetaBdryEdge Δ ⟨s(u, w), he_bd⟩ S =
          cubicBlossom P ((F t).points i) ((F t).points j)
            (Δ.edgeSplit s((F t).points i, (F t).points j)) := by
        let hex := existsUnique_boundaryTri_of_mem Δ he_bd
        let t₀ := Classical.choose hex
        have ht₀_spec := Classical.choose_spec hex
        let p := Classical.choose (exists_otherIdx_of_edge t₀ ht₀_spec.1)
        have hp_spec : s((F t₀).points p.1.1, (F t₀).points p.1.2) = s(u, w) :=
          Classical.choose_spec (exists_otherIdx_of_edge t₀ ht₀_spec.1)
        have hmk : redBetaBdryEdge Δ ⟨s(u, w), he_bd⟩ S =
            betaBdryEdge Δ (mkPsBoundaryEdge Δ t₀ p (by
              rw [psEdge_def'', psPt0_def'', psPt1_def'', hp_spec]; exact he_bd)) S := rfl
        rw [hmk, betaBdryEdge_polyToC1Spline Δ P _
          (SimplexSpline.edge_mem_triEdgeSet_of_ne (F t₀) p.2) (by
          rw [mkPsBoundaryEdge_coe, psPt0_def'', psMid_def'', psEdge_def'', psPt0_def'',
            psPt1_def''])]
        have hp_eq : s((F t₀).points p.1.1, (F t₀).points p.1.2) =
            s((F t).points i, (F t).points j) := hp_spec.trans he_eq.symm
        rw [Sym2.eq_iff] at hp_eq
        rcases hp_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap, cubicBlossom_comm12]
      dsimp only [pairSum]
      rw [subTriSwap_def'', ssBasisEdgeBoundaryInner_def, ssBasisEdgeBoundary_def,
        hb1, hb2, hred_b, hb]
      have hc1_eq : (c1BasisBdryEdge Δ q (mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩ hbd1) :
            C1SplineSpace Δ) =
          c1BasisBdryEdge Δ q (mkPsBoundaryEdge Δ t ⟨(i, j), hij⟩
            (psEdge_def'' F (t, ⟨(i, j), hij⟩) ▸ psPt0_def'' F (t, ⟨(i, j), hij⟩) ▸
              psPt1_def'' F (t, ⟨(i, j), hij⟩) ▸ (he_eq.symm ▸ he_bd))) := rfl
      have hc2_eq : (c1BasisBdryEdge Δ q (mkPsBoundaryEdge Δ t ⟨(j, i), hij.symm⟩ hbd2) :
            C1SplineSpace Δ) =
          c1BasisBdryEdge Δ q (mkPsBoundaryEdge Δ t ⟨(j, i), hij.symm⟩
            (psEdge_def'' F (t, ⟨(j, i), hij.symm⟩) ▸
              psPt0_def'' F (t, ⟨(j, i), hij.symm⟩) ▸
              psPt1_def'' F (t, ⟨(j, i), hij.symm⟩) ▸ (Sym2.eq_swap ▸ he_eq.symm ▸ he_bd))) := rfl
      rw [hc1_eq, hc2_eq]
      module
  have hrecomb : (∑ e ∈ interiorEdges F, ∑ t : ι, macroContribEdge e t) +
      (∑ e ∈ boundaryEdges F, ∑ t : ι, macroContribEdge e t) =
      ∑ t : ι, ∑ k : Fin 3, macroEdgeContribution Δ P q t k := by
    rw [← Finset.sum_union (disjoint_interiorEdges_boundaryEdges F),
      interiorEdges_union_boundaryEdges F, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsub : SimplexSpline.triEdgeSet (F t) ⊆ SimplexSpline.triEdges F := fun e he ↦
      (SimplexSpline.mem_triEdges_iff F).mpr ⟨t, he⟩
    rw [← Finset.sum_subset hsub (fun e _ hne ↦ by
      dsimp only [macroContribEdge]; rw [dite_eq_right hne])]
    have hset : SimplexSpline.triEdgeSet (F t) =
        {s((F t).points 1, (F t).points 2),
         s((F t).points 2, (F t).points 0),
         s((F t).points 0, (F t).points 1)} := by
      ext e; simp only [SimplexSpline.mem_triEdgeSet_iff_exists, Fin.exists_fin_succ,
        Fin.exists_fin_zero, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hne12_20 : s((F t).points 1, (F t).points 2) ≠
        s((F t).points 2, (F t).points 0) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd ((F t).independent.injective h1) (by decide)
      · exact absurd ((F t).independent.injective h1) (by decide)
    have hne12_01 : s((F t).points 1, (F t).points 2) ≠
        s((F t).points 0, (F t).points 1) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd ((F t).independent.injective h1) (by decide)
      · exact absurd ((F t).independent.injective h2) (by decide)
    have hne20_01 : s((F t).points 2, (F t).points 0) ≠
        s((F t).points 0, (F t).points 1) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd ((F t).independent.injective h1) (by decide)
      · exact absurd ((F t).independent.injective h1) (by decide)
    rw [hset, Finset.sum_insert (by simp [hne12_20, hne12_01]), Finset.sum_pair hne20_01,
      hmacroContribEdge_eq (t := t) (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide),
      hmacroContribEdge_eq (t := t) (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide),
      hmacroContribEdge_eq (t := t) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
      Fin.sum_univ_three, add_assoc]
  rw [add_assoc, hint_eq, ← add_assoc, add_assoc _ (∑ e ∈ boundaryEdges F, _), hbd_eq,
    ← add_assoc, hrecomb]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun t _ ↦ sum_macroEdges_tri Δ P q t) ?_
  refine Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (reducedBasis_mem Δ q (.bdryEdge e))

/-- Subspace formulation of Theorem 22: every cubic polynomial restricted to `triDomain F` lies in
`reducedSplineSubspace Δ q`. -/
theorem polyFun2_subset_reducedSplineSubspace (q : VertexTriangles Δ)
    (P : SimplexSpline.polyFun2 3) :
    (fun y : SimplexSpline.triDomain F ↦ P.1 y.1) ∈ reducedSplineSubspace Δ q :=
  ⟨polyToC1Spline Δ P, th_poly_reproduction Δ q P, by ext y; exact polyToC1Spline_apply Δ P y⟩

end PolynomialReproduction

section BasisPropertiesAndDimensions

variable {ι : Type*} [Fintype ι]
variable {F : ι → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
variable (Δ : PowellSabinRefinement F)

/-- Greville point associated with vertex `v` and index `r : Fin 3`: $q_{i,r}^v$. -/
@[expose] noncomputable def redGrevilleVertex (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  (q.tri v).points r

/-- Greville point associated with symmetric macro-triangle `t`:
$q_{ijk}^t = \frac{1}{3}(v_i + v_j + v_k)$. -/
@[expose] noncomputable def redGrevilleSymTri (t : SymTriIdx Δ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 3 : ℝ) • ((F t.1).points 0 + (F t.1).points 1 + (F t.1).points 2)

/-- Greville point associated with non-symmetric macro-edge `x`:
$q_{ij,k}^e = \frac{1}{3}(v_i + v_j + v_{ijk})$. -/
@[expose] noncomputable def redGrevilleNonSymEdge (x : NonSymEdgeIdx Δ) :
    EuclideanSpace ℝ (Fin 2) := by
  classical
  let p := Classical.choose (exists_otherIdx_of_edge x.1.1 x.2.2)
  exact (1 / 3 : ℝ) • ((F x.1.1).points p.1.1 + (F x.1.1).points p.1.2 + Δ.triSplit x.1.1)

/-- Greville point associated with macro-boundary edge `e`:
$q_{ij}^e = \frac{1}{3}(v_i + v_j + v_{ij})$. -/
@[expose] noncomputable def redGrevilleBdryEdge (e : MacroBdryEdgeIdx F) :
    EuclideanSpace ℝ (Fin 2) := by
  classical
  let hex := existsUnique_boundaryTri_of_mem Δ e.2
  let t := Classical.choose hex
  have ht : e.1 ∈ SimplexSpline.triEdgeSet (F t) := (Classical.choose_spec hex).1
  let p := Classical.choose (exists_otherIdx_of_edge t ht)
  exact (1 / 3 : ℝ) • ((F t).points p.1.1 + (F t).points p.1.2 + Δ.edgeSplit e.1)

/-- Unified Greville point family for `ReducedDualIdx F Δ` (Theorem 23). -/
@[expose] noncomputable def redGreville (q : VertexTriangles Δ) (d : ReducedDualIdx F Δ) :
    EuclideanSpace ℝ (Fin 2) :=
  match d with
  | .vertex v r => redGrevilleVertex Δ q v r
  | .symTri t => redGrevilleSymTri Δ t
  | .nonSymEdge x => redGrevilleNonSymEdge Δ x
  | .bdryEdge e => redGrevilleBdryEdge Δ e

@[simp]
theorem redGreville_vertex (q : VertexTriangles Δ) (v : SimplexSpline.triVertices F)
    (r : Fin 3) : redGreville Δ q (.vertex v r) = redGrevilleVertex Δ q v r := rfl

@[simp]
theorem redGreville_symTri (q : VertexTriangles Δ) (t : SymTriIdx Δ) :
    redGreville Δ q (.symTri t) = redGrevilleSymTri Δ t := rfl

@[simp]
theorem redGreville_nonSymEdge (q : VertexTriangles Δ) (x : NonSymEdgeIdx Δ) :
    redGreville Δ q (.nonSymEdge x) = redGrevilleNonSymEdge Δ x := rfl

@[simp]
theorem redGreville_bdryEdge (q : VertexTriangles Δ) (e : MacroBdryEdgeIdx F) :
    redGreville Δ q (.bdryEdge e) = redGrevilleBdryEdge Δ e := rfl

theorem redGrevilleVertex_def (q : VertexTriangles Δ) (v : SimplexSpline.triVertices F)
    (r : Fin 3) : redGrevilleVertex Δ q v r = (q.tri v).points r := rfl

theorem redGrevilleSymTri_eq_perm (t : SymTriIdx Δ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    redGrevilleSymTri Δ t =
      (1 / 3 : ℝ) • ((F t.1).points i + (F t.1).points j + (F t.1).points k) := by
  dsimp only [redGrevilleSymTri]
  congr 1
  have h1 : (F t.1).points 0 + (F t.1).points 1 + (F t.1).points 2 =
      ∑ m : Fin 3, (F t.1).points m := (Fin.sum_univ_three _).symm
  have h2 : (F t.1).points i + (F t.1).points j + (F t.1).points k =
      ∑ m : Fin 3, (F t.1).points m := by
    have hk : Finset.erase (Finset.erase Finset.univ i) j = {k} := by
      ext m; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true]
      revert hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;> decide
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      hk, Finset.sum_singleton, add_assoc]
  exact h1.trans h2.symm

theorem redGrevilleNonSymEdge_eq (x : NonSymEdgeIdx Δ) {i j : Fin 3}
    (he : s((F x.1.1).points i, (F x.1.1).points j) = x.1.2.1) :
    redGrevilleNonSymEdge Δ x =
      (1 / 3 : ℝ) • ((F x.1.1).points i + (F x.1.1).points j + Δ.triSplit x.1.1) := by
  classical
  dsimp only [redGrevilleNonSymEdge]
  set p := Classical.choose (exists_otherIdx_of_edge x.1.1 x.2.2)
  have hp : s((F x.1.1).points p.1.1, (F x.1.1).points p.1.2) =
      s((F x.1.1).points i, (F x.1.1).points j) :=
    (Classical.choose_spec (exists_otherIdx_of_edge x.1.1 x.2.2)).trans he.symm
  rw [Sym2.eq_iff] at hp
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm ((F x.1.1).points j) ((F x.1.1).points i)]

theorem redGrevilleBdryEdge_eq (e : MacroBdryEdgeIdx F) {t : ι} {i j : Fin 3} (hij : i ≠ j)
    (he_eq : s((F t).points i, (F t).points j) = e.1) :
    redGrevilleBdryEdge Δ e =
      (1 / 3 : ℝ) • ((F t).points i + (F t).points j + Δ.edgeSplit e.1) := by
  classical
  dsimp only [redGrevilleBdryEdge]
  set hex := existsUnique_boundaryTri_of_mem Δ e.2
  set t₀ := Classical.choose hex
  have ht₀_spec := Classical.choose_spec hex
  have ht_eq : t₀ = t :=
    (ht₀_spec.2 t (he_eq.symm ▸ SimplexSpline.edge_mem_triEdgeSet_of_ne (F t) hij)).symm
  set p := Classical.choose (exists_otherIdx_of_edge t₀ ht₀_spec.1)
  have hp : s((F t₀).points p.1.1, (F t₀).points p.1.2) =
      s((F t).points i, (F t).points j) :=
    (Classical.choose_spec (exists_otherIdx_of_edge t₀ ht₀_spec.1)).trans he_eq.symm
  subst ht_eq
  rw [Sym2.eq_iff] at hp
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm ((F t₀).points j) ((F t₀).points i)]

private lemma reducedDualFunctional_constCubic (q : VertexTriangles Δ)
    (d : ReducedDualIdx F Δ) :
    reducedDualFunctional Δ q d (polyToC1Spline Δ (constCubic 1)) = 1 := by
  classical
  let S := polyToC1Spline Δ (constCubic 1)
  cases d with
  | vertex v r =>
    rw [reducedDualFunctional_vertex, redBetaVertex_def]
    obtain ⟨t, ht⟩ := exists_incident_tri v
    obtain ⟨j, hj⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t)).mp ht
    rw [betaVertex_eq_of_subTri Δ q v r S (p := ⟨(j, j + 1), by fin_cases j <;> decide⟩) hj,
      piecePoly_polyToC1Spline, cubicBlossom_constCubic]
  | symTri t =>
    rw [reducedDualFunctional_symTri, redBetaSymTri_def, subTriPoly_polyToC1Spline,
      cubicBlossom_constCubic]
  | nonSymEdge x =>
    rw [reducedDualFunctional_nonSymEdge, redBetaNonSymEdge_def, betaSubTri_polyToC1Spline,
      cubicBlossom_constCubic]
  | bdryEdge e =>
    rw [reducedDualFunctional_bdryEdge, redBetaBdryEdge_def]
    set hex := existsUnique_boundaryTri_of_mem Δ e.2
    set t := Classical.choose hex
    have ht : e.1 ∈ SimplexSpline.triEdgeSet (F t) := (Classical.choose_spec hex).1
    set p := Classical.choose (exists_otherIdx_of_edge t ht)
    have hpt : s((F t).points p.1.1, (F t).points p.1.2) ∈ SimplexSpline.triEdgeSet (F t) :=
      (Classical.choose_spec (exists_otherIdx_of_edge t ht)).symm ▸ ht
    rw [betaBdryEdge_polyToC1Spline Δ (constCubic 1) _ hpt (by
      rw [mkPsBoundaryEdge_coe, psPt0_def'', psMid_def'', psEdge_def'', psPt0_def'', psPt1_def'']),
      cubicBlossom_constCubic]

private lemma reducedDualFunctional_coordCubic (q : VertexTriangles Δ)
    (d : ReducedDualIdx F Δ) (m : Fin 2) :
    reducedDualFunctional Δ q d (polyToC1Spline Δ (coordCubic m)) = redGreville Δ q d m := by
  classical
  let S := polyToC1Spline Δ (coordCubic m)
  cases d with
  | vertex v r =>
    rw [reducedDualFunctional_vertex, redBetaVertex_def, redGreville_vertex,
      redGrevilleVertex_def]
    obtain ⟨t, ht⟩ := exists_incident_tri v
    obtain ⟨j, hj⟩ := (SimplexSpline.mem_triVertexSet_iff_exists (F t)).mp ht
    rw [betaVertex_eq_of_subTri Δ q v r S (p := ⟨(j, j + 1), by fin_cases j <;> decide⟩) hj,
      piecePoly_polyToC1Spline, cubicBlossom_coordCubic]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    ring
  | symTri t =>
    rw [reducedDualFunctional_symTri, redBetaSymTri_def, subTriPoly_polyToC1Spline,
      cubicBlossom_coordCubic, redGreville_symTri]
    dsimp only [redGrevilleSymTri]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  | nonSymEdge x =>
    rw [reducedDualFunctional_nonSymEdge, redBetaNonSymEdge_def, betaSubTri_polyToC1Spline,
      cubicBlossom_coordCubic, redGreville_nonSymEdge]
    dsimp only [redGrevilleNonSymEdge]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  | bdryEdge e =>
    rw [reducedDualFunctional_bdryEdge, redBetaBdryEdge_def, redGreville_bdryEdge]
    set hex := existsUnique_boundaryTri_of_mem Δ e.2
    set t := Classical.choose hex
    have ht : e.1 ∈ SimplexSpline.triEdgeSet (F t) := (Classical.choose_spec hex).1
    set p := Classical.choose (exists_otherIdx_of_edge t ht)
    have hpt : s((F t).points p.1.1, (F t).points p.1.2) ∈ SimplexSpline.triEdgeSet (F t) :=
      (Classical.choose_spec (exists_otherIdx_of_edge t ht)).symm ▸ ht
    rw [betaBdryEdge_polyToC1Spline Δ (coordCubic m) _ hpt (by
      rw [mkPsBoundaryEdge_coe, psPt0_def'', psMid_def'', psEdge_def'', psPt0_def'', psPt1_def'']),
      cubicBlossom_coordCubic, Classical.choose_spec (exists_otherIdx_of_edge t ht)]
    dsimp only [redGrevilleBdryEdge]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring

/-- **Local support of $B_{i,r}^v$ (Theorem 23)**: vanishes on macro-triangles not incident to
$v_i$. -/
theorem reducedBasisVertex_eq_zero_of_notMem (q : VertexTriangles Δ)
    (v : SimplexSpline.triVertices F) (r : Fin 3) {s : ι}
    (hv : v.1 ∉ SimplexSpline.triVertexSet (F s))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (F s).closedSimplex) :
    (reducedBasisVertex Δ q v r).1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0 := by
  rw [reducedBasisVertex_def]
  exact c1BasisVertex_eq_zero_of_notMem Δ q v r hv hx

/-- **Local support of $B_{ijk}^t$ (Theorem 23)**: vanishes on macro-triangles `s` sharing no
macro-edge with `t`. -/
theorem reducedBasisSymTri_eq_zero_of_notMem (q : VertexTriangles Δ) (t : SymTriIdx Δ) {s : ι}
    (hs : ∀ p : SubTriIdx,
      s((F t.1).points p.1.1, (F t.1).points p.1.2) ∉ SimplexSpline.triEdgeSet (F s))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (F s).closedSimplex) :
    (reducedBasisSymTri Δ q t).1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0 := by
  rw [reducedBasisSymTri_def]
  exact ssBasisSymTri_eq_zero_of_notMem Δ q hs hx

/-- **Local support of $B_{ij,k}^e$ (Theorem 23)**: vanishes on macro-triangles `s` not containing
edge `x.1.2`. -/
theorem reducedBasisNonSymEdge_eq_zero_of_notMem (q : VertexTriangles Δ) (x : NonSymEdgeIdx Δ)
    {s : ι} (hs : x.1.2.1 ∉ SimplexSpline.triEdgeSet (F s))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ (F s).closedSimplex) :
    (reducedBasisNonSymEdge Δ q x).1 ⟨y, Set.mem_iUnion.mpr ⟨s, hy⟩⟩ = 0 := by
  classical
  rcases x with ⟨⟨t, ⟨e, he_tri⟩⟩, ⟨ht_ns, ht_edge⟩⟩
  induction e using Sym2.ind with
  | _ u w =>
    obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ := exists_perm_of_mem_triEdgeSet (F t) ht_edge
    have he_eq : s((F t).points i, (F t).points j) = s(u, w) := by rw [hi, hj]
    rw [reducedBasisNonSymEdge_eq Δ q ⟨(t, ⟨s(u, w), he_tri⟩), ⟨ht_ns, ht_edge⟩⟩
      hij he_eq]
    exact ssBasisEdge_eq_zero_of_notMem Δ q t ⟨(i, j), hij⟩ (by simpa [he_eq] using hs) hy

/-- **Local support of $B_{ij}^e$ (Theorem 23)**: vanishes on every macro-triangle `s` not
containing boundary edge `e`. -/
theorem reducedBasisBdryEdge_eq_zero_of_notMem (q : VertexTriangles Δ) (e : MacroBdryEdgeIdx F)
    {s : ι} (hs : e.1 ∉ SimplexSpline.triEdgeSet (F s))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ (F s).closedSimplex) :
    (reducedBasisBdryEdge Δ q e).1 ⟨y, Set.mem_iUnion.mpr ⟨s, hy⟩⟩ = 0 := by
  classical
  rcases e with ⟨e, he_bd⟩
  induction e using Sym2.ind with
  | _ u w =>
    obtain ⟨t, ht_set, _⟩ := existsUnique_attachedTriangle_of_mem_boundaryEdges Δ.conformal he_bd
    have ht_mem : s(u, w) ∈ SimplexSpline.triEdgeSet (F t) :=
      mem_attachedTriangles_iff.mp (ht_set ▸ Finset.mem_singleton_self t)
    obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ := exists_perm_of_mem_triEdgeSet (F t) ht_mem
    have he_eq : s((F t).points i, (F t).points j) = s(u, w) := by rw [hi, hj]
    have hst : s ≠ t := fun h ↦ hs (h ▸ ht_mem)
    rw [reducedBasisBdryEdge_eq Δ q ⟨s(u, w), he_bd⟩ hij hik hjk he_eq]
    exact ssBasisEdgeBoundary_eq_zero_of_notMem Δ q i j k hij (he_eq.symm ▸ he_bd) hst hy

/-- **Nonnegativity (Theorem 23)**: every basis function in $\mathcal{S}_{\mathrm{R}}$ is
pointwise nonnegative on $\Omega$. -/
theorem reducedBasis_nonneg (q : VertexTriangles Δ) (d : ReducedDualIdx F Δ)
    (x : SimplexSpline.triDomain F) : 0 ≤ (reducedBasis Δ q d).1 x := by
  classical
  cases d with
  | vertex v r =>
    rw [reducedBasis_vertex, reducedBasisVertex_def]
    exact c1BasisVertex_nonneg Δ q v r x
  | symTri t =>
    rw [reducedBasis_symTri, reducedBasisSymTri_def]
    exact ssBasisSymTri_nonneg Δ q t.1 x
  | nonSymEdge e =>
    rcases e with ⟨⟨t, ⟨e, he_tri⟩⟩, ⟨ht_ns, ht_edge⟩⟩
    induction e using Sym2.ind with
    | _ u w =>
      obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ := exists_perm_of_mem_triEdgeSet (F t) ht_edge
      rw [reducedBasis_nonSymEdge, reducedBasisNonSymEdge_eq Δ q _ hij (by rw [hi, hj])]
      exact ssBasisEdge_nonneg Δ q t ⟨(i, j), hij⟩ x
  | bdryEdge e =>
    rcases e with ⟨e, he_bd⟩
    induction e using Sym2.ind with
    | _ u w =>
      obtain ⟨t, ht_set, _⟩ := existsUnique_attachedTriangle_of_mem_boundaryEdges Δ.conformal he_bd
      have ht_mem : s(u, w) ∈ SimplexSpline.triEdgeSet (F t) :=
        mem_attachedTriangles_iff.mp (ht_set ▸ Finset.mem_singleton_self t)
      obtain ⟨i, j, k, hij, hik, hjk, hi, hj⟩ := exists_perm_of_mem_triEdgeSet (F t) ht_mem
      rw [reducedBasis_bdryEdge, reducedBasisBdryEdge_eq Δ q _ hij hik hjk (by rw [hi, hj])]
      exact ssBasisEdgeBoundary_nonneg Δ q t i j k hij (by rw [hi, hj]; exact he_bd) x

/-- **Partition of unity (Theorem 23)**: the reduced B-spline basis functions sum to `1` on
$\Omega$. -/
theorem sum_reducedBasis_eq_one (q : VertexTriangles Δ) (x : SimplexSpline.triDomain F) :
    ∑ d : ReducedDualIdx F Δ, (reducedBasis Δ q d).1 x = 1 := by
  have hmem : polyToC1Spline Δ (constCubic 1) ∈ ReducedSplineSpace Δ q :=
    th_poly_reproduction Δ q (constCubic 1)
  have hrepr := (reducedBasisModuleBasis Δ q).sum_repr ⟨polyToC1Spline Δ (constCubic 1), hmem⟩
  have hval := congrArg (fun S : ReducedSplineSpace Δ q ↦ (S : C1SplineSpace Δ).1 x) hrepr
  simp only [reducedBasisModuleBasis_repr, Submodule.coe_sum,
    reducedBasisModuleBasis_apply, reducedDualFunctional_constCubic, one_smul,
    Finset.sum_apply, polyToC1Spline_apply, constCubic_apply] at hval
  exact hval

/-- **Linear coordinate reproduction (Theorem 23)**:
$(x, y) = \sum_{B \in \mathcal{S}_{\mathrm{R}}} q_B B(x, y)$ on $\Omega$. -/
theorem sum_redGreville_smul_reducedBasis_eq (q : VertexTriangles Δ)
    (x : SimplexSpline.triDomain F) :
    x.1 = (∑ v : SimplexSpline.triVertices F, ∑ r : Fin 3,
          (reducedBasisVertex Δ q v r).1 x • redGrevilleVertex Δ q v r) +
        (∑ t : SymTriIdx Δ, (reducedBasisSymTri Δ q t).1 x • redGrevilleSymTri Δ t) +
        (∑ e : NonSymEdgeIdx Δ, (reducedBasisNonSymEdge Δ q e).1 x • redGrevilleNonSymEdge Δ e) +
        (∑ b : MacroBdryEdgeIdx F, (reducedBasisBdryEdge Δ q b).1 x • redGrevilleBdryEdge Δ b) := by
  have hcoord : ∀ m : Fin 2,
      x.1 m = ∑ d : ReducedDualIdx F Δ,
        redGreville Δ q d m * (reducedBasis Δ q d).1 x := fun m ↦ by
    have hmem : polyToC1Spline Δ (coordCubic m) ∈ ReducedSplineSpace Δ q :=
      th_poly_reproduction Δ q (coordCubic m)
    have hrepr := (reducedBasisModuleBasis Δ q).sum_repr ⟨polyToC1Spline Δ (coordCubic m), hmem⟩
    have hval := congrArg (fun S : ReducedSplineSpace Δ q ↦ (S : C1SplineSpace Δ).1 x) hrepr
    simp only [reducedBasisModuleBasis_repr, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      reducedBasisModuleBasis_apply, reducedDualFunctional_coordCubic, Finset.sum_apply,
      polyToC1Spline_apply, coordCubic_apply] at hval
    exact hval.symm
  have hvec : x.1 = ∑ d : ReducedDualIdx F Δ, (reducedBasis Δ q d).1 x • redGreville Δ q d := by
    ext m
    rw [hcoord m]
    have hsum : (∑ d : ReducedDualIdx F Δ, (reducedBasis Δ q d).1 x • redGreville Δ q d) m =
        ∑ d : ReducedDualIdx F Δ, ((reducedBasis Δ q d).1 x • redGreville Δ q d) m := by
      induction (Finset.univ : Finset (ReducedDualIdx F Δ)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp [Finset.sum_cons, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
  let f : (SimplexSpline.triVertices F × Fin 3) ⊕ SymTriIdx Δ ⊕ NonSymEdgeIdx Δ ⊕
      MacroBdryEdgeIdx F → ReducedDualIdx F Δ :=
    Sum.elim (fun p ↦ .vertex p.1 p.2) (Sum.elim .symTri (Sum.elim .nonSymEdge .bdryEdge))
  have hsplit := Fintype.sum_bijective f
    ⟨by rintro (⟨_, _⟩ | t | e | b) (⟨_, _⟩ | t' | e' | b') h <;> cases h <;> rfl,
     by rintro (⟨v, r⟩ | t | e | b)
        exacts [⟨Sum.inl (v, r), rfl⟩, ⟨Sum.inr (Sum.inl t), rfl⟩,
          ⟨Sum.inr (Sum.inr (Sum.inl e)), rfl⟩, ⟨Sum.inr (Sum.inr (Sum.inr b)), rfl⟩]⟩
    _ (fun d ↦ (reducedBasis Δ q d).1 x • redGreville Δ q d) (fun _ ↦ rfl)
  rw [← hsplit, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type] at hvec
  simp only [f, Sum.elim_inl, Sum.elim_inr, reducedBasis_vertex, reducedBasis_symTri,
    reducedBasis_nonSymEdge, reducedBasis_bdryEdge, redGreville_vertex, redGreville_symTri,
    redGreville_nonSymEdge, redGreville_bdryEdge] at hvec
  rw [hvec, add_assoc, add_assoc]

/-- **Theorem 23 (`lines 854--869`)**: bundled statement of local support, nonnegativity,
partition of unity, and linear coordinate reproduction for $\mathcal{S}_{\mathrm{R}}$. -/
theorem th_red_basis_properties (q : VertexTriangles Δ) :
    (∀ v r {s : ι}, v.1 ∉ SimplexSpline.triVertexSet (F s) →
      ∀ x (hx : x ∈ (F s).closedSimplex),
        (reducedBasisVertex Δ q v r).1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0) ∧
    (∀ t {s : ι}, (∀ p : SubTriIdx,
      s((F t.1).points p.1.1, (F t.1).points p.1.2) ∉ SimplexSpline.triEdgeSet (F s)) →
      ∀ x (hx : x ∈ (F s).closedSimplex),
        (reducedBasisSymTri Δ q t).1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0) ∧
    (∀ e {s : ι}, e.1.2.1 ∉ SimplexSpline.triEdgeSet (F s) →
      ∀ x (hx : x ∈ (F s).closedSimplex),
        (reducedBasisNonSymEdge Δ q e).1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0) ∧
    (∀ b {s : ι}, b.1 ∉ SimplexSpline.triEdgeSet (F s) →
      ∀ x (hx : x ∈ (F s).closedSimplex),
        (reducedBasisBdryEdge Δ q b).1 ⟨x, Set.mem_iUnion.mpr ⟨s, hx⟩⟩ = 0) ∧
    (∀ d x, 0 ≤ (reducedBasis Δ q d).1 x) ∧
    (∀ x, ∑ d : ReducedDualIdx F Δ, (reducedBasis Δ q d).1 x = 1) ∧
    (∀ x, x.1 = (∑ v : SimplexSpline.triVertices F, ∑ r : Fin 3,
          (reducedBasisVertex Δ q v r).1 x • redGrevilleVertex Δ q v r) +
        (∑ t : SymTriIdx Δ, (reducedBasisSymTri Δ q t).1 x • redGrevilleSymTri Δ t) +
        (∑ e : NonSymEdgeIdx Δ, (reducedBasisNonSymEdge Δ q e).1 x • redGrevilleNonSymEdge Δ e) +
        (∑ b : MacroBdryEdgeIdx F,
          (reducedBasisBdryEdge Δ q b).1 x • redGrevilleBdryEdge Δ b)) :=
   ⟨fun v r _ hv _ hx ↦ reducedBasisVertex_eq_zero_of_notMem Δ q v r hv hx,
    fun t _ hs _ hx ↦ reducedBasisSymTri_eq_zero_of_notMem Δ q t hs hx,
    fun e _ hs _ hx ↦ reducedBasisNonSymEdge_eq_zero_of_notMem Δ q e hs hx,
    fun b _ hs _ hx ↦ reducedBasisBdryEdge_eq_zero_of_notMem Δ q b hs hx,
   reducedBasis_nonneg Δ q,
   sum_reducedBasis_eq_one Δ q,
   sum_redGreville_smul_reducedBasis_eq Δ q⟩

/-- **Section 5.4 (`line 875`, unsymmetric case)**:
when $T_{\mathrm{S}} = \emptyset$, $\dim \mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}}) =
3|V| + 2|E|$. -/
theorem finrank_reducedSplineSpace_empty_sym (q : VertexTriangles Δ)
    (hempty : Δ.symTriangles = ∅) :
    Module.finrank ℝ (ReducedSplineSpace Δ q) =
      3 * (SimplexSpline.triVertices F).card + 2 * (SimplexSpline.triEdges F).card := by
  classical
  have h1 := finrank_reducedSplineSpace Δ q
  have h2 := three_mul_card_add_boundaryEdges_eq_two_mul_triEdges Δ.conformal
  rw [hempty, Finset.card_empty, Finset.sdiff_empty, Finset.card_univ] at h1
  omega

/-- **Section 5.4 (`line 875`, fully symmetric case)**:
when $T_{\mathrm{S}} = T$, $\dim \mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}}) =
3|V| + |T| + |E^b|$. -/
theorem finrank_reducedSplineSpace_all_sym (q : VertexTriangles Δ)
    (hall : Δ.symTriangles = Finset.univ) :
    Module.finrank ℝ (ReducedSplineSpace Δ q) =
      3 * (SimplexSpline.triVertices F).card + Fintype.card ι + (boundaryEdges F).card := by
  classical
  have h1 := finrank_reducedSplineSpace Δ q
  rw [hall, Finset.card_univ, Finset.sdiff_self, Finset.card_empty] at h1
  omega

/-- **Section 5.4 (`line 873--875`)**: for every Powell--Sabin refinement,
$\dim \mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}}) \le
\dim \mathbb{S}_3^1(\Delta_{\mathrm{PS}})$ (with $3|V| + |T_{\mathrm{S}}| +
3|T \setminus T_{\mathrm{S}}| + |E^b| \le 3|V| + 4|E|$). -/
theorem finrank_reducedSplineSpace_le_c1 (q : VertexTriangles Δ) :
    Module.finrank ℝ (ReducedSplineSpace Δ q) ≤ Module.finrank ℝ (C1SplineSpace Δ) := by
  classical
  rw [finrank_reducedSplineSpace Δ q, finrank_c1SplineSpace Δ]
  have h1 := three_mul_card_add_boundaryEdges_eq_two_mul_triEdges Δ.conformal
  have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Δ.symTriangles)
  rw [Finset.card_univ] at hsub
  omega

end BasisPropertiesAndDimensions

section MixedWitnessVerification

private lemma card_triVertices_mixedTriangulation :
    (SimplexSpline.triVertices mixedTriangulation).card = 4 := by
  classical
  have hset : SimplexSpline.triVertices mixedTriangulation =
      {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![6, 0],
       WithLp.toLp 2 ![0, 6], WithLp.toLp 2 ![3, -6]} := by
    ext x
    simp only [SimplexSpline.mem_triVertices_iff, SimplexSpline.mem_triVertexSet_iff_exists,
      Fin.exists_fin_two, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;>
        simp [mixedTriangulation_zero_points, mixedTriangulation_one_points]
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl ⟨0, by simp [mixedTriangulation_zero_points]⟩
      · exact Or.inl ⟨1, by simp [mixedTriangulation_zero_points]⟩
      · exact Or.inl ⟨2, by simp [mixedTriangulation_zero_points]⟩
      · exact Or.inr ⟨2, by simp [mixedTriangulation_one_points]⟩
  have hne01 : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![6, 0] := by
    intro h; have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp at h0
  have hne02 : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![0, 6] := by
    intro h; have h1 := congrFun (congrArg WithLp.ofLp h) 1; simp at h1
  have hne03 : (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![3, -6] := by
    intro h; have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp at h0
  have hne12 : (WithLp.toLp 2 ![6, 0] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![0, 6] := by
    intro h; have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp at h0
  have hne13 : (WithLp.toLp 2 ![6, 0] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![3, -6] := by
    intro h; have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp at h0
  have hne23 : (WithLp.toLp 2 ![0, 6] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![3, -6] := by
    intro h; have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp at h0
  rw [hset,
    Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
    Finset.card_insert_of_notMem (by simp [hne12, hne13]),
    Finset.card_pair hne23]

private lemma card_triEdges_mixedTriangulation :
    (SimplexSpline.triEdges mixedTriangulation).card = 5 := by
  classical
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 6]
  let p3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -6]
  have hset : SimplexSpline.triEdges mixedTriangulation =
      {s(p0, p1), s(p1, p2), s(p2, p0), s(p1, p3), s(p3, p0)} := by
    ext e
    simp only [SimplexSpline.mem_triEdges_iff, SimplexSpline.mem_triEdgeSet_iff_exists,
      Fin.exists_fin_two, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;>
        simp [mixedTriangulation_zero_points, mixedTriangulation_one_points,
          p0, p1, p2, p3, Sym2.eq_swap]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl ⟨0, by simp [mixedTriangulation_zero_points, p0, p1]⟩
      · exact Or.inl ⟨1, by simp [mixedTriangulation_zero_points, p1, p2]⟩
      · exact Or.inl ⟨2, by simp [mixedTriangulation_zero_points, p2, p0]⟩
      · exact Or.inr ⟨1, by simp [mixedTriangulation_one_points, p1, p3]⟩
      · exact Or.inr ⟨2, by simp [mixedTriangulation_one_points, p3, p0]⟩
  have hp01 : p0 ≠ p1 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [p0, p1] at this
  have hp02 : p0 ≠ p2 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 1; simp [p0, p2] at this
  have hp03 : p0 ≠ p3 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [p0, p3] at this
  have hp12 : p1 ≠ p2 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [p1, p2] at this
  have hp13 : p1 ≠ p3 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [p1, p3] at this
  have hp23 : p2 ≠ p3 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [p2, p3] at this
  have he_ne1 : s(p0, p1) ≠ s(p1, p2) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hp01 h1; exact hp02 h1]
  have he_ne2 : s(p0, p1) ≠ s(p2, p0) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hp02 h1; exact hp12 h2]
  have he_ne3 : s(p0, p1) ≠ s(p1, p3) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hp01 h1; exact hp03 h1]
  have he_ne4 : s(p0, p1) ≠ s(p3, p0) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hp03 h1; exact hp13 h2]
  have he_ne5 : s(p1, p2) ≠ s(p2, p0) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hp12 h1; exact hp01 h1.symm]
  have he_ne6 : s(p1, p2) ≠ s(p1, p3) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hp23 h2; exact hp13 h1]
  have he_ne7 : s(p1, p2) ≠ s(p3, p0) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hp13 h1; exact hp01 h1.symm]
  have he_ne8 : s(p2, p0) ≠ s(p1, p3) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hp12 h1.symm; exact hp23 h1]
  have he_ne9 : s(p2, p0) ≠ s(p3, p0) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hp23 h1; exact hp02 h1.symm]
  have he_ne10 : s(p1, p3) ≠ s(p3, p0) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hp13 h1; exact hp01 h1.symm]
  rw [hset,
    Finset.card_insert_of_notMem (by simp [he_ne1, he_ne2, he_ne3, he_ne4]),
    Finset.card_insert_of_notMem (by simp [he_ne5, he_ne6, he_ne7]),
    Finset.card_insert_of_notMem (by simp [he_ne8, he_ne9]),
    Finset.card_pair he_ne10]

private lemma card_boundaryEdges_mixedTriangulation :
    (boundaryEdges mixedTriangulation).card = 4 := by
  have h1 := three_mul_card_add_boundaryEdges_eq_two_mul_triEdges
    isConformalTriangulation_mixedTriangulation
  rw [Fintype.card_fin, card_triEdges_mixedTriangulation] at h1
  omega

private lemma card_symTriangles_mixedRefinement :
    mixedRefinement.symTriangles.card = 1 ∧
      (Finset.univ \ mixedRefinement.symTriangles).card = 1 := by
  have hset : mixedRefinement.symTriangles = {(0 : Fin 2)} := by
    ext t
    simp only [Finset.mem_singleton]
    fin_cases t
    · exact iff_of_true zero_mem_symTriangles_mixedRefinement rfl
    · exact iff_of_false one_notMem_symTriangles_mixedRefinement (by decide)
  have hdiff : Finset.univ \ mixedRefinement.symTriangles = {(1 : Fin 2)} := by
    rw [hset]
    ext t
    fin_cases t <;> decide
  rw [hdiff, hset, Finset.card_singleton, Finset.card_singleton]
  exact ⟨rfl, rfl⟩

/-- Exact dimension of the full $C^1$ Powell--Sabin spline space on `mixedRefinement`:
$\dim \mathbb{S}_3^1(\Delta_{\mathrm{PS}}) = 3 \cdot 4 + 4 \cdot 5 = 32$. -/
theorem finrank_c1SplineSpace_mixedRefinement :
    Module.finrank ℝ (C1SplineSpace mixedRefinement) = 32 := by
  rw [finrank_c1SplineSpace mixedRefinement, card_triVertices_mixedTriangulation,
    card_triEdges_mixedTriangulation]

/-- Exact dimension of the reduced super-smooth Powell--Sabin spline space on `mixedRefinement`:
$\dim \mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}}) = 3 \cdot 4 + 1 + 3 \cdot 1 + 4 = 20$. -/
theorem finrank_reducedSplineSpace_mixedRefinement
    (q : VertexTriangles mixedRefinement) :
    Module.finrank ℝ (ReducedSplineSpace mixedRefinement q) = 20 := by
  rw [finrank_reducedSplineSpace mixedRefinement q, card_triVertices_mixedTriangulation,
    card_symTriangles_mixedRefinement.1, card_symTriangles_mixedRefinement.2,
    card_boundaryEdges_mixedTriangulation]

/-- Non-vacuity and strict dimension reduction on the concrete mixed refinement `mixedRefinement`:
there exists `q : VertexTriangles mixedRefinement` such that
$\dim \mathbb{S}_3^{\mathrm{R}}(\Delta_{\mathrm{PS}}) = 20 < 32 =
\dim \mathbb{S}_3^1(\Delta_{\mathrm{PS}})$. -/
theorem finrank_reducedSplineSpace_lt_c1_mixedRefinement :
    ∃ q : VertexTriangles mixedRefinement,
      Module.finrank ℝ (ReducedSplineSpace mixedRefinement q) <
        Module.finrank ℝ (C1SplineSpace mixedRefinement) := by
  obtain ⟨q⟩ := nonempty_vertexTriangles mixedRefinement
  refine ⟨q, ?_⟩
  rw [finrank_reducedSplineSpace_mixedRefinement, finrank_c1SplineSpace_mixedRefinement]
  decide

end MixedWitnessVerification

end Papers.arxiv_2411_05170

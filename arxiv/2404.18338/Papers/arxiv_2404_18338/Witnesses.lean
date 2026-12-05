module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyao Xu, Dennis Gläser, "An extension of
   the box method discrete fracture model (Box-DFM) to include low-permeable barriers with
   minimal additional degrees of freedom", arXiv:2404.18338 (v1),
   https://arxiv.org/abs/2404.18338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.UniformPlanar
public import Papers.arxiv_2404_18338.StiffnessSPD

/-!
# Intended-Domain Witnesses, Tip Undividedness, and Sharpness Counterexample

Instantiates the extended Box-DFM spaces, barrier jump operators, and symmetric positive-definite
stiffness matrices on concrete conforming triangulations `uniformTriMesh` of the open unit square
`unitSquareOpen = (0, 1)²` from Xu and Gläser (`arXiv:2404.18338v1`, Section 3.2, Section 4, and
Appendix A), proved entirely under standard Lean axioms:

1. **Full vertical barrier witness (`N = 2`, Example 1 geometry)**: the vertical interface
   `x = 1/2` splits `unitSquareOpen` into two subdomains, duplicates extended dual nodes across
   `(1/2, 1/2)` (`witnessFullBarrier_discontinuous`), admits a genuine broken `P¹` pressure with
   nonzero jump, and yields strictly SPD reduced stiffness matrices for both `\eqref{eq:BoxB}` and
   `\eqref{eq:BoxFB}` (`witnessFullBarrier_reduced_posDef`,
   `witnessFullBarrier_boxFB_reduced_posDef`).
2. **Interior barrier-tip witness (`N = 2`, Example 2(a) geometry)**: the upper half-barrier from
   `(1/2, 1/2)` to `(1/2, 1)` leaves the interior tip `(1/2, 1/2)` undivided
   (`witnessTipBarrier_tip_undivided`), reduces the `\eqref{eq:BoxB}` equation at the tip to
   `\eqref{eq:Box0}` (`witnessTipBarrier_tip_eq_box0`), and yields a strictly SPD reduced
   stiffness matrix (`witnessTipBarrier_reduced_posDef`).
3. **Sharpness counterexample for the non-enclosure hypothesis in Appendix A**: when a closed loop
   of impermeable (`κ = 0`) interior barrier facets encloses the center square
   `[1/3, 2/3]²` inside `uniformTriMesh 3` (disjoint from `unitSquareBoundary`), the indicator of
   the enclosed region defines a nonconstant, nonzero nodal vector vanishing on all boundary
   Dirichlet nodes whose `boxBStiffness` quadratic form equals `0`, refuting `Matrix.PosDef`
   without the non-enclosure assumption (`enclosedImpermeableBarrier_not_posDef`).

## Main declarations

* `mesh2Conforming`, `vertLower00`, `vertUpper10`, `vertLower01`, `vertUpper11`,
  `fullVertBarriers`, `isBarrierSet_fullVertBarriers`, `fullBarrierStepFun`,
  `fullBarrierStepFun_mem_brokenP1`, `witnessFullBarrier_discontinuous`,
  `witnessFullBarrier_reduced_posDef`, `horizFrac2`, `isBarrierSet_horizFrac2`,
  `witnessFullBarrier_boxFB_reduced_posDef`.
* `tipVertBarriers`, `isBarrierSet_tipVertBarriers`, `vertLower01_mem_interior`,
  `witnessTipBarrier_tip_undivided`, `witnessTipBarrier_tip_eq_box0`,
  `witnessTipBarrier_reduced_posDef`.
* `mesh3Conforming`, `enclosedLoopBarriers`, `isBarrierSet_enclosedLoopBarriers`,
  `enclosedStepFun`, `enclosedStepFun_mem_brokenP1`,
  `enclosedImpermeableBarrier_not_posDef`.

## Source correspondence

* `main.tex` (`arXiv:2404.18338v1`): Section 3.2
  (barrier-tip undividedness), Section 4, and
  Appendix A (`\label{app:SPD}`, Theorem A.1 and sharpness of the impermeable-enclosure guard).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_18338

open FiniteElement FiniteElement.TaylorHood PaperLib.FiniteElement.TaylorHood Metric Set
open scoped InnerProductSpace Matrix

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))

/-! ### 1. Interior Facet Helpers on `uniformTriMesh` -/

private lemma interiorFacet_vert (N : ℕ) (hN : 0 < N) (i : Fin N) (hi : i.val + 1 < N)
    (j : Fin N) :
    let hmesh := isConformingMesh_uniformTriMesh N hN
    let i' : Fin N := ⟨i.val + 1, hi⟩
    (lowerTri N hN i j, (0 : Fin 3)) ∈ interiorMeshFacets unitSquareOpen (uniformTriMesh N hN) ∧
    (upperTri N hN i' j, (1 : Fin 3)) ∈ interiorMeshFacets unitSquareOpen (uniformTriMesh N hN) ∧
    hmesh.interiorPartner (lowerTri N hN i j, (0 : Fin 3)) = (upperTri N hN i' j, (1 : Fin 3)) ∧
    hmesh.interiorPartner (upperTri N hN i' j, (1 : Fin 3)) = (lowerTri N hN i j, (0 : Fin 3)) ∧
    simplexFace (lowerTri N hN i j) 0 =
      segment ℝ (gridPoint N (i.val + 1) j.val) (gridPoint N (i.val + 1) (j.val + 1)) ∧
    simplexFace (upperTri N hN i' j) 1 =
      segment ℝ (gridPoint N (i.val + 1) j.val) (gridPoint N (i.val + 1) (j.val + 1)) := by
  intro hmesh i'
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT₁ : lowerTri N hN i j ∈ uniformTriMesh N hN := lowerTri_mem_uniformTriMesh hN i j
  have hT₂ : upperTri N hN i' j ∈ uniformTriMesh N hN := upperTri_mem_uniformTriMesh hN i' j
  have hface1 : simplexFace (lowerTri N hN i j) 0 =
      segment ℝ (gridPoint N (i.val + 1) j.val) (gridPoint N (i.val + 1) (j.val + 1)) := by
    rw [simplexFace_eq_segment]; rfl
  have hface2 : simplexFace (upperTri N hN i' j) 1 =
      segment ℝ (gridPoint N (i.val + 1) j.val) (gridPoint N (i.val + 1) (j.val + 1)) := by
    rw [simplexFace_eq_segment, edgeStart_one, edgeEnd_one, upperTri_points_two,
      upperTri_points_zero, segment_symm]
  have hmid_mem : midpoint ℝ (gridPoint N (i.val + 1) j.val)
      (gridPoint N (i.val + 1) (j.val + 1)) ∈ unitSquareOpen := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, mem_unitSquareOpen_iff]
    have hx0_pos : (0 : ℝ) < ((i.val : ℝ) + 1) / N := by positivity
    have hx0_lt : ((i.val : ℝ) + 1) / N < 1 :=
      (div_lt_one hNpos).mpr (by exact_mod_cast hi)
    have hy0 : 0 ≤ (j.val : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
    have hy1_pos : 0 < ((j.val : ℝ) + 1) / N := by positivity
    have hy1_le : ((j.val : ℝ) + 1) / N ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast j.isLt)
    have hy0_lt : (j.val : ℝ) / N < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast j.isLt)
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, gridPoint_zero, gridPoint_one,
      Nat.cast_add, Nat.cast_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmid_seg : midpoint ℝ (gridPoint N (i.val + 1) j.val)
      (gridPoint N (i.val + 1) (j.val + 1)) ∈
      segment ℝ (gridPoint N (i.val + 1) j.val) (gridPoint N (i.val + 1) (j.val + 1)) :=
    midpoint_mem_segment _ _
  have hint1 : (lowerTri N hN i j, (0 : Fin 3)) ∈
      interiorMeshFacets unitSquareOpen (uniformTriMesh N hN) := by
    refine mem_interiorMeshFacets_iff.mpr ⟨hT₁, fun hsub ↦ ?_⟩
    have hfr := hsub (hface1.symm ▸ hmid_seg)
    rw [isOpen_unitSquareOpen.frontier_eq] at hfr
    exact hfr.2 hmid_mem
  have hint2 : (upperTri N hN i' j, (1 : Fin 3)) ∈
      interiorMeshFacets unitSquareOpen (uniformTriMesh N hN) := by
    refine mem_interiorMeshFacets_iff.mpr ⟨hT₂, fun hsub ↦ ?_⟩
    have hfr := hsub (hface2.symm ▸ hmid_seg)
    rw [isOpen_unitSquareOpen.frontier_eq] at hfr
    exact hfr.2 hmid_mem
  have hne_pair : (upperTri N hN i' j, (1 : Fin 3)) ≠ (lowerTri N hN i j, (0 : Fin 3)) :=
    fun h ↦ by injection h with _ hf; exact (by decide : (1 : Fin 3) ≠ 0) hf
  have hpart1 : hmesh.interiorPartner (lowerTri N hN i j, (0 : Fin 3)) =
      (upperTri N hN i' j, (1 : Fin 3)) := by
    rcases eq_or_eq_partner_of_simplexFace_eq hmesh hint1 hint2 (hface2.trans hface1.symm) with
      heq | heq
    · exact (hne_pair heq).elim
    · exact heq.symm
  have hpart2 : hmesh.interiorPartner (upperTri N hN i' j, (1 : Fin 3)) =
      (lowerTri N hN i j, (0 : Fin 3)) := by
    rw [← hpart1, hmesh.interiorPartner_interiorPartner hint1]
  exact ⟨hint1, hint2, hpart1, hpart2, hface1, hface2⟩

private lemma interiorFacet_horiz (N : ℕ) (hN : 0 < N) (i : Fin N) (j : Fin N)
    (hj : j.val + 1 < N) :
    let hmesh := isConformingMesh_uniformTriMesh N hN
    let j' : Fin N := ⟨j.val + 1, hj⟩
    (upperTri N hN i j, (0 : Fin 3)) ∈ interiorMeshFacets unitSquareOpen (uniformTriMesh N hN) ∧
    (lowerTri N hN i j', (2 : Fin 3)) ∈ interiorMeshFacets unitSquareOpen (uniformTriMesh N hN) ∧
    hmesh.interiorPartner (upperTri N hN i j, (0 : Fin 3)) = (lowerTri N hN i j', (2 : Fin 3)) ∧
    hmesh.interiorPartner (lowerTri N hN i j', (2 : Fin 3)) = (upperTri N hN i j, (0 : Fin 3)) ∧
    simplexFace (upperTri N hN i j) 0 =
      segment ℝ (gridPoint N i.val (j.val + 1)) (gridPoint N (i.val + 1) (j.val + 1)) ∧
    simplexFace (lowerTri N hN i j') 2 =
      segment ℝ (gridPoint N i.val (j.val + 1)) (gridPoint N (i.val + 1) (j.val + 1)) := by
  intro hmesh j'
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT₁ : upperTri N hN i j ∈ uniformTriMesh N hN := upperTri_mem_uniformTriMesh hN i j
  have hT₂ : lowerTri N hN i j' ∈ uniformTriMesh N hN := lowerTri_mem_uniformTriMesh hN i j'
  have hface1 : simplexFace (upperTri N hN i j) 0 =
      segment ℝ (gridPoint N i.val (j.val + 1)) (gridPoint N (i.val + 1) (j.val + 1)) := by
    rw [simplexFace_eq_segment, edgeStart_zero, edgeEnd_zero, upperTri_points_one,
      upperTri_points_two, segment_symm]
  have hface2 : simplexFace (lowerTri N hN i j') 2 =
      segment ℝ (gridPoint N i.val (j.val + 1)) (gridPoint N (i.val + 1) (j.val + 1)) := by
    rw [simplexFace_eq_segment]; rfl
  have hmid_mem : midpoint ℝ (gridPoint N i.val (j.val + 1))
      (gridPoint N (i.val + 1) (j.val + 1)) ∈ unitSquareOpen := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, mem_unitSquareOpen_iff]
    have hy0_pos : (0 : ℝ) < ((j.val : ℝ) + 1) / N := by positivity
    have hy0_lt : ((j.val : ℝ) + 1) / N < 1 :=
      (div_lt_one hNpos).mpr (by exact_mod_cast hj)
    have hx0 : 0 ≤ (i.val : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
    have hx1_pos : 0 < ((i.val : ℝ) + 1) / N := by positivity
    have hx1_le : ((i.val : ℝ) + 1) / N ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast i.isLt)
    have hx0_lt : (i.val : ℝ) / N < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast i.isLt)
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, gridPoint_zero, gridPoint_one,
      Nat.cast_add, Nat.cast_one]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmid_seg : midpoint ℝ (gridPoint N i.val (j.val + 1))
      (gridPoint N (i.val + 1) (j.val + 1)) ∈
      segment ℝ (gridPoint N i.val (j.val + 1)) (gridPoint N (i.val + 1) (j.val + 1)) :=
    midpoint_mem_segment _ _
  have hint1 : (upperTri N hN i j, (0 : Fin 3)) ∈
      interiorMeshFacets unitSquareOpen (uniformTriMesh N hN) := by
    refine mem_interiorMeshFacets_iff.mpr ⟨hT₁, fun hsub ↦ ?_⟩
    have hfr := hsub (hface1.symm ▸ hmid_seg)
    rw [isOpen_unitSquareOpen.frontier_eq] at hfr
    exact hfr.2 hmid_mem
  have hint2 : (lowerTri N hN i j', (2 : Fin 3)) ∈
      interiorMeshFacets unitSquareOpen (uniformTriMesh N hN) := by
    refine mem_interiorMeshFacets_iff.mpr ⟨hT₂, fun hsub ↦ ?_⟩
    have hfr := hsub (hface2.symm ▸ hmid_seg)
    rw [isOpen_unitSquareOpen.frontier_eq] at hfr
    exact hfr.2 hmid_mem
  have hne_pair : (lowerTri N hN i j', (2 : Fin 3)) ≠ (upperTri N hN i j, (0 : Fin 3)) :=
    fun h ↦ by injection h with _ hf; exact (by decide : (2 : Fin 3) ≠ 0) hf
  have hpart1 : hmesh.interiorPartner (upperTri N hN i j, (0 : Fin 3)) =
      (lowerTri N hN i j', (2 : Fin 3)) := by
    rcases eq_or_eq_partner_of_simplexFace_eq hmesh hint1 hint2 (hface2.trans hface1.symm) with
      heq | heq
    · exact (hne_pair heq).elim
    · exact heq.symm
  have hpart2 : hmesh.interiorPartner (lowerTri N hN i j', (2 : Fin 3)) =
      (upperTri N hN i j, (0 : Fin 3)) := by
    rw [← hpart1, hmesh.interiorPartner_interiorPartner hint1]
  exact ⟨hint1, hint2, hpart1, hpart2, hface1, hface2⟩

private lemma eval_nodal_at_corner {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (barriers : Finset (Tri2 × Fin 3))
    (hbar : IsBarrierSet hmesh barriers)
    {f : Vec2 → ℝ} (hf : f ∈ brokenP1Submodule Ω mesh barriers)
    {T : Tri2} (hT : T ∈ mesh) (k : Fin 3) {val : ℝ}
    (hval : ∀ x ∈ interior T.closedInterior, f x = val) :
    (brokenP1Equiv hmesh barriers hbar).symm ⟨f, hf⟩ (cornerNode hmesh barriers ⟨(T, k), hT⟩) =
      val := by
  set u := (brokenP1Equiv hmesh barriers hbar).symm ⟨f, hf⟩
  have heval : ∀ x : Vec2, nodalEval hmesh barriers u x = f x := fun x ↦ by
    have h1 : brokenP1Equiv hmesh barriers hbar u = ⟨f, hf⟩ :=
      (brokenP1Equiv hmesh barriers hbar).apply_symm_apply ⟨f, hf⟩
    have h2 : (brokenP1Equiv hmesh barriers hbar u : Vec2 → ℝ) x = f x :=
      congrArg (fun g : brokenP1Submodule Ω mesh barriers ↦ (g : Vec2 → ℝ) x) h1
    rwa [brokenP1Equiv_apply, nodalToBrokenP1_apply] at h2
  have hsub : interior T.closedInterior ⊆ { x | cellAffine hmesh barriers u T hT x = val } := by
    intro x hx
    have hxU := interior_closedInterior_subset_diff_barrierUnion hmesh barriers hbar hT hx
    have h1 := (nodalEval_eq_cellAffine hmesh barriers u hT hxU (interior_subset hx)).symm
    rw [heval x] at h1
    exact h1.trans (hval x hx)
  have hcl : IsClosed { x | cellAffine hmesh barriers u T hT x = val } :=
    isClosed_eq (cellAffine hmesh barriers u T hT).continuous_of_finiteDimensional continuous_const
  have hvk : T.points k ∈ closure (interior T.closedInterior) := by
    rw [closure_interior_closedInterior]
    exact (mem_closedInterior_iff_barycentricCoord_nonneg T _).mpr fun j ↦ by
      rw [barycentricCoord_apply_vertex]; split_ifs <;> norm_num
  have hpt : cellAffine hmesh barriers u T hT (T.points k) = val :=
    (hcl.closure_subset_iff.mpr hsub) hvk
  rwa [cellAffine_apply_vertex] at hpt

/-! ### 2. Full Vertical Barrier Witness on `uniformTriMesh 2` (Example 1 Geometry) -/

/-- Canonical conforming mesh on `(0, 1)²` with `N = 2` (`8` triangles). -/
theorem mesh2Conforming :
    IsConformingMesh unitSquareOpen (uniformTriMesh 2 (by norm_num)) (2 + 2 * Real.sqrt 2) 1 :=
  isConformingMesh_uniformTriMesh 2 (by norm_num)

/-- Lower vertical barrier facet `[(1/2, 0), (1/2, 1/2)]` from the left cell `(0, 0)`. -/
def vertLower00 : Tri2 × Fin 3 := (lowerTri 2 (by norm_num) 0 0, 0)

/-- Lower vertical barrier facet `[(1/2, 0), (1/2, 1/2)]` from the right cell `(1, 0)`. -/
def vertUpper10 : Tri2 × Fin 3 := (upperTri 2 (by norm_num) 1 0, 1)

/-- Upper vertical barrier facet `[(1/2, 1/2), (1/2, 1)]` from the left cell `(0, 1)`. -/
def vertLower01 : Tri2 × Fin 3 := (lowerTri 2 (by norm_num) 0 1, 0)

/-- Upper vertical barrier facet `[(1/2, 1/2), (1/2, 1)]` from the right cell `(1, 1)`. -/
def vertUpper11 : Tri2 × Fin 3 := (upperTri 2 (by norm_num) 1 1, 1)

/-- Full vertical barrier `x = 1/2` on `uniformTriMesh 2` (two undirected interior edges). -/
def fullVertBarriers : Finset (Tri2 × Fin 3) := by
  classical
  exact [vertLower00, vertUpper10, vertLower01, vertUpper11].toFinset

@[simp]
private lemma mem_fullVertBarriers_iff (p : Tri2 × Fin 3) :
    p ∈ fullVertBarriers ↔
      p = vertLower00 ∨ p = vertUpper10 ∨ p = vertLower01 ∨ p = vertUpper11 := by
  classical simp [fullVertBarriers]

/-- The full vertical barrier set on `uniformTriMesh 2` is a valid symmetric barrier set. -/
theorem isBarrierSet_fullVertBarriers : IsBarrierSet mesh2Conforming fullVertBarriers := by
  have hv0 := interiorFacet_vert 2 (by norm_num) 0 (by decide) 0
  have hv1 := interiorFacet_vert 2 (by norm_num) 0 (by decide) 1
  refine ⟨fun p hp ↦ ?_, fun {p} hp ↦ ?_⟩
  · rw [mem_fullVertBarriers_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hv0.1
    · exact hv0.2.1
    · exact hv1.1
    · exact hv1.2.1
  · rw [mem_fullVertBarriers_iff] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl hv0.2.2.1)
    · exact Or.inl hv0.2.2.2.1
    · exact Or.inr (Or.inr (Or.inr hv1.2.2.1))
    · exact Or.inr (Or.inr (Or.inl hv1.2.2.2.1))

private lemma xcoord_le_half_or_ge_half_of_mem_mesh2 {T : Tri2}
    (hT : T ∈ uniformTriMesh 2 (by norm_num)) :
    (∀ x ∈ T.closedInterior, x 0 ≤ 1 / 2) ∨ (∀ x ∈ T.closedInterior, 1 / 2 ≤ x 0) := by
  obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff (by norm_num : 0 < 2)).mp hT
  · fin_cases i
    · refine Or.inl fun x hx ↦ ?_
      have h := (mem_lowerTri_closedInterior_iff (by norm_num) 0 j x).mp hx
      norm_num at h; exact h.2.1
    · refine Or.inr fun x hx ↦ ?_
      have h := (mem_lowerTri_closedInterior_iff (by norm_num) 1 j x).mp hx
      norm_num at h; exact h.1
  · fin_cases i
    · refine Or.inl fun x hx ↦ ?_
      have h := (mem_upperTri_closedInterior_iff (by norm_num) 0 j x).mp hx
      norm_num at h; exact h.2.1
    · refine Or.inr fun x hx ↦ ?_
      have h := (mem_upperTri_closedInterior_iff (by norm_num) 1 j x).mp hx
      norm_num at h; exact h.1

private lemma xcoord_ne_half_of_notMem_fullVertBarriers {x : Vec2}
    (hx : x ∈ unitSquareOpen \ barrierUnion fullVertBarriers) : x 0 ≠ 1 / 2 := by
  intro hx0
  have hy := (mem_unitSquareOpen_iff x).mp hx.1 |>.2
  have hv0 := interiorFacet_vert 2 (by norm_num) 0 (by decide) 0
  have hv1 := interiorFacet_vert 2 (by norm_num) 0 (by decide) 1
  by_cases hyle : x 1 ≤ 1 / 2
  · apply hx.2
    refine mem_barrierUnion_iff.mpr ⟨vertLower00, by simp, ?_⟩
    change x ∈ simplexFace (lowerTri 2 (by norm_num) 0 0) 0
    rw [hv0.2.2.2.2.1, segment_eq_image]
    refine ⟨2 * x 1, ⟨by linarith [hy.1], by linarith⟩, ?_⟩
    ext k; fin_cases k <;> simp [gridPoint_zero, gridPoint_one, hx0] <;> ring
  · apply hx.2
    refine mem_barrierUnion_iff.mpr ⟨vertLower01, by simp, ?_⟩
    change x ∈ simplexFace (lowerTri 2 (by norm_num) 0 1) 0
    rw [hv1.2.2.2.2.1, segment_eq_image]
    refine ⟨2 * x 1 - 1, ⟨by linarith, by linarith [hy.2]⟩, ?_⟩
    ext k; fin_cases k <;> simp [gridPoint_zero, gridPoint_one, hx0] <;> ring

/-- Step function `0` on `{x < 1/2}` and `1` on `{x > 1/2}` inside `unitSquareOpen \ Γ`, belonging
to `brokenP1Submodule` for `fullVertBarriers`. -/
def fullBarrierStepFun (x : Vec2) : ℝ := by
  classical
  exact if x ∈ unitSquareOpen \ barrierUnion fullVertBarriers then
    if x 0 < 1 / 2 then 0 else 1
  else 0

private lemma fullBarrierStepFun_eq_zero {x : Vec2}
    (hx : x ∈ unitSquareOpen \ barrierUnion fullVertBarriers) (hlt : x 0 < 1 / 2) :
    fullBarrierStepFun x = 0 := by
  simp only [fullBarrierStepFun, hx, hlt, ↓reduceIte]

private lemma fullBarrierStepFun_eq_one {x : Vec2}
    (hx : x ∈ unitSquareOpen \ barrierUnion fullVertBarriers) (hge : 1 / 2 ≤ x 0) :
    fullBarrierStepFun x = 1 := by
  have hnot : ¬ x 0 < 1 / 2 := not_lt.mpr hge
  simp only [fullBarrierStepFun, hx, hnot, ↓reduceIte]

private lemma fullBarrierStepFun_eq_zero_of_notMem {x : Vec2}
    (hx : x ∉ unitSquareOpen \ barrierUnion fullVertBarriers) :
    fullBarrierStepFun x = 0 := by
  simp only [fullBarrierStepFun, hx, ↓reduceIte]

/-- The step function `fullBarrierStepFun` belongs to `brokenP1Submodule` on `fullVertBarriers`,
demonstrating genuine discontinuous broken `P¹` trial functions across the barrier. -/
theorem fullBarrierStepFun_mem_brokenP1 :
    fullBarrierStepFun ∈ brokenP1Submodule unitSquareOpen
      (uniformTriMesh 2 (by norm_num)) fullVertBarriers := by
  rw [mem_brokenP1Submodule_iff]
  refine ⟨?_, fun _ hx ↦ fullBarrierStepFun_eq_zero_of_notMem hx, fun T hT ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let Uleft : Set ↥(unitSquareOpen \ barrierUnion fullVertBarriers) := { y | y.1 0 < 1 / 2 }
    let Uright : Set ↥(unitSquareOpen \ barrierUnion fullVertBarriers) := { y | 1 / 2 < y.1 0 }
    have hopenL : IsOpen Uleft :=
      isOpen_lt ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_subtype_val)
        continuous_const
    have hopenR : IsOpen Uright :=
      isOpen_lt continuous_const
        ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_subtype_val)
    rw [continuous_iff_continuousAt]
    intro y
    rcases lt_or_gt_of_ne (xcoord_ne_half_of_notMem_fullVertBarriers y.2) with hlt | hgt
    · refine ContinuousAt.congr (f := fun _ ↦ (0 : ℝ)) continuousAt_const ?_
      filter_upwards [hopenL.mem_nhds hlt] with z hz
      exact (fullBarrierStepFun_eq_zero z.2 hz).symm
    · refine ContinuousAt.congr (f := fun _ ↦ (1 : ℝ)) continuousAt_const ?_
      filter_upwards [hopenR.mem_nhds hgt] with z hz
      exact (fullBarrierStepFun_eq_one z.2 (le_of_lt hz)).symm
  · rcases xcoord_le_half_or_ge_half_of_mem_mesh2 hT with hleft | hright
    · refine ⟨0, fun x ⟨hxT, hxU⟩ ↦ ?_⟩
      exact fullBarrierStepFun_eq_zero hxU
        (lt_of_le_of_ne (hleft x hxT) (xcoord_ne_half_of_notMem_fullVertBarriers hxU))
    · refine ⟨AffineMap.const ℝ Vec2 1, fun x ⟨hxT, hxU⟩ ↦ ?_⟩
      exact fullBarrierStepFun_eq_one hxU (hright x hxT)

/-- At the interior barrier vertex `(1/2, 1/2)` of `fullVertBarriers`, the left and right corners
define distinct extended dual nodes at the same geometric location, and the step function in
`brokenP1Submodule` exhibits nodal jump `1 ≠ 0` across the barrier. -/
theorem witnessFullBarrier_discontinuous :
    let cL : MeshCorner (uniformTriMesh 2 (by norm_num)) :=
      ⟨(lowerTri 2 (by norm_num) 0 0, 2), lowerTri_mem_uniformTriMesh (by norm_num) 0 0⟩
    let cR : MeshCorner (uniformTriMesh 2 (by norm_num)) :=
      ⟨(upperTri 2 (by norm_num) 1 0, 2), upperTri_mem_uniformTriMesh (by norm_num) 1 0⟩
    let iL := cornerNode mesh2Conforming fullVertBarriers cL
    let iR := cornerNode mesh2Conforming fullVertBarriers cR
    let u := (brokenP1Equiv mesh2Conforming fullVertBarriers isBarrierSet_fullVertBarriers).symm
      ⟨fullBarrierStepFun, fullBarrierStepFun_mem_brokenP1⟩
    nodePoint mesh2Conforming fullVertBarriers iL = vec2 (1 / 2) (1 / 2) ∧
    nodePoint mesh2Conforming fullVertBarriers iR = vec2 (1 / 2) (1 / 2) ∧
    iL ≠ iR ∧ u iL = 0 ∧ u iR = 1 := by
  intro cL cR iL iR u
  have hptL : nodePoint mesh2Conforming fullVertBarriers iL = vec2 (1 / 2) (1 / 2) := by
    ext k; fin_cases k <;> simp [iL, cL, gridPoint_zero, gridPoint_one]
  have hptR : nodePoint mesh2Conforming fullVertBarriers iR = vec2 (1 / 2) (1 / 2) := by
    ext k; fin_cases k <;> simp [iR, cR, gridPoint_zero, gridPoint_one]
  have huL : u iL = 0 := by
    refine eval_nodal_at_corner mesh2Conforming fullVertBarriers isBarrierSet_fullVertBarriers
      fullBarrierStepFun_mem_brokenP1 (lowerTri_mem_uniformTriMesh (by norm_num) 0 0) 2 ?_
    intro x hx
    have hxU := interior_closedInterior_subset_diff_barrierUnion mesh2Conforming
      fullVertBarriers isBarrierSet_fullVertBarriers
      (lowerTri_mem_uniformTriMesh (by norm_num) 0 0) hx
    have hle : x 0 ≤ 1 / 2 := by
      have h := (mem_lowerTri_closedInterior_iff (by norm_num) 0 0 x).mp (interior_subset hx)
      norm_num at h; exact h.2.1
    exact fullBarrierStepFun_eq_zero hxU
      (lt_of_le_of_ne hle (xcoord_ne_half_of_notMem_fullVertBarriers hxU))
  have huR : u iR = 1 := by
    refine eval_nodal_at_corner mesh2Conforming fullVertBarriers isBarrierSet_fullVertBarriers
      fullBarrierStepFun_mem_brokenP1 (upperTri_mem_uniformTriMesh (by norm_num) 1 0) 2 ?_
    intro x hx
    have hxU := interior_closedInterior_subset_diff_barrierUnion mesh2Conforming
      fullVertBarriers isBarrierSet_fullVertBarriers
      (upperTri_mem_uniformTriMesh (by norm_num) 1 0) hx
    have hge : 1 / 2 ≤ x 0 := by
      have h := (mem_upperTri_closedInterior_iff (by norm_num) 1 0 x).mp (interior_subset hx)
      norm_num at h; exact h.1
    exact fullBarrierStepFun_eq_one hxU hge
  refine ⟨hptL, hptR, fun heq ↦ ?_, huL, huR⟩
  have := congrArg u heq; linarith

/-- Joint non-vacuity witness for Theorem A.1 on `uniformTriMesh 2` with the full vertical barrier
(Example 1 geometry) and Dirichlet boundary condition on `leftEdge ∪ rightEdge`. -/
theorem witnessFullBarrier_reduced_posDef :
    let dirNodes := dirichletNodeFinset mesh2Conforming fullVertBarriers (leftEdge ∪ rightEdge)
    Nonempty { i : ExtendedNode mesh2Conforming fullVertBarriers // i ∉ dirNodes } ∧
    (reducedStiffness mesh2Conforming fullVertBarriers
      (boxBStiffness mesh2Conforming fullVertBarriers isBarrierSet_fullVertBarriers
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (1 : ℝ)))
      dirNodes).PosDef := by
  intro dirNodes
  have hdir : dirNodes.Nonempty :=
    dirichletNodeFinset_nonempty_of_vertex mesh2Conforming fullVertBarriers
      (lowerTri_mem_uniformTriMesh (by norm_num) 0 0)
      (Or.inl ⟨by simp [gridPoint_zero], by simp [gridPoint_one]⟩ :
        (lowerTri 2 (by norm_num) 0 0).points 0 ∈ leftEdge ∪ rightEdge)
  have hfree : Nonempty { i : ExtendedNode mesh2Conforming fullVertBarriers // i ∉ dirNodes } := by
    let cL : MeshCorner (uniformTriMesh 2 (by norm_num)) :=
      ⟨(lowerTri 2 (by norm_num) 0 0, 2), lowerTri_mem_uniformTriMesh (by norm_num) 0 0⟩
    refine ⟨⟨cornerNode mesh2Conforming fullVertBarriers cL, fun hmem ↦ ?_⟩⟩
    rw [mem_dirichletNodeFinset_iff] at hmem
    rcases hmem with ⟨hx0, _⟩ | ⟨hx0, _⟩ <;> simp [cL, gridPoint_zero] at hx0
  exact ⟨hfree, boxBStiffness_reduced_posDef mesh2Conforming fullVertBarriers
    isBarrierSet_fullVertBarriers Matrix.PosDef.one one_pos isPreconnected_unitSquareOpen hdir⟩

/-- Horizontal interior fracture `y = 1/2` on cell column `0` of `uniformTriMesh 2`. -/
def horizFrac2 : Finset (Tri2 × Fin 3) := by
  classical
  exact [(upperTri 2 (by norm_num) 0 0, (0 : Fin 3)),
         (lowerTri 2 (by norm_num) 0 1, (2 : Fin 3))].toFinset

@[simp]
private lemma mem_horizFrac2_iff (p : Tri2 × Fin 3) :
    p ∈ horizFrac2 ↔
      p = (upperTri 2 (by norm_num) 0 0, 0) ∨ p = (lowerTri 2 (by norm_num) 0 1, 2) := by
  classical simp [horizFrac2]

/-- `horizFrac2` is a valid symmetric interior facet set on `uniformTriMesh 2`. -/
theorem isBarrierSet_horizFrac2 : IsBarrierSet mesh2Conforming horizFrac2 := by
  have hh0 := interiorFacet_horiz 2 (by norm_num) 0 0 (by decide)
  refine ⟨fun p hp ↦ ?_, fun {p} hp ↦ ?_⟩
  · rw [mem_horizFrac2_iff] at hp
    rcases hp with rfl | rfl <;> [exact hh0.1; exact hh0.2.1]
  · rw [mem_horizFrac2_iff] at hp ⊢
    rcases hp with rfl | rfl <;> [exact Or.inr hh0.2.2.1; exact Or.inl hh0.2.2.2.1]

/-- Joint non-vacuity witness for the combined fracture + barrier scheme `\eqref{eq:BoxFB}` on
`uniformTriMesh 2` with horizontal interior fracture `horizFrac2` and vertical barrier `x = 1/2`. -/
theorem witnessFullBarrier_boxFB_reduced_posDef :
    let dirNodes := dirichletNodeFinset mesh2Conforming fullVertBarriers (leftEdge ∪ rightEdge)
    (reducedStiffness mesh2Conforming fullVertBarriers
      (boxFBStiffness mesh2Conforming fullVertBarriers isBarrierSet_fullVertBarriers
        horizFrac2 isBarrierSet_horizFrac2 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)))
      dirNodes).PosDef := by
  intro dirNodes
  have hdir : dirNodes.Nonempty :=
    dirichletNodeFinset_nonempty_of_vertex mesh2Conforming fullVertBarriers
      (lowerTri_mem_uniformTriMesh (by norm_num) 0 0)
      (Or.inl ⟨by simp [gridPoint_zero], by simp [gridPoint_one]⟩ :
        (lowerTri 2 (by norm_num) 0 0).points 0 ∈ leftEdge ∪ rightEdge)
  exact boxFBStiffness_reduced_posDef mesh2Conforming fullVertBarriers
    isBarrierSet_fullVertBarriers horizFrac2 isBarrierSet_horizFrac2 Matrix.PosDef.one zero_le_one
    one_pos isPreconnected_unitSquareOpen hdir

/-! ### 3. Interior Barrier-Tip Witness on `uniformTriMesh 2` (Example 2(a) Geometry) -/

/-- Single interior-tip vertical barrier `[(1/2, 1/2), (1/2, 1)]` on `uniformTriMesh 2`
(Example 2(a) geometry). -/
def tipVertBarriers : Finset (Tri2 × Fin 3) := by
  classical
  exact [vertLower01, vertUpper11].toFinset

@[simp]
private lemma mem_tipVertBarriers_iff (p : Tri2 × Fin 3) :
    p ∈ tipVertBarriers ↔ p = vertLower01 ∨ p = vertUpper11 := by
  classical simp [tipVertBarriers]

/-- `tipVertBarriers` is a valid symmetric barrier set on `uniformTriMesh 2`. -/
theorem isBarrierSet_tipVertBarriers : IsBarrierSet mesh2Conforming tipVertBarriers := by
  have hv1 := interiorFacet_vert 2 (by norm_num) 0 (by decide) 1
  refine ⟨fun p hp ↦ ?_, fun {p} hp ↦ ?_⟩
  · rw [mem_tipVertBarriers_iff] at hp
    rcases hp with rfl | rfl
    · exact hv1.1
    · exact hv1.2.1
  · rw [mem_tipVertBarriers_iff] at hp ⊢
    rcases hp with rfl | rfl
    · exact Or.inr hv1.2.2.1
    · exact Or.inl hv1.2.2.2.1

/-- `vertLower01` is an interior facet of `uniformTriMesh 2`. -/
theorem vertLower01_mem_interior :
    vertLower01 ∈ interiorMeshFacets unitSquareOpen (uniformTriMesh 2 (by norm_num)) :=
  isBarrierSet_tipVertBarriers.subset_interior (mem_tipVertBarriers_iff vertLower01 |>.mpr
    (Or.inl rfl))

/-- Barrier-tip undividedness on `uniformTriMesh 2` (Section 3.2): at the interior tip `(1/2, 1/2)`
of `tipVertBarriers`, the two sides of the barrier belong to the **same** extended dual node
(`insideStartNode = outsideStartNode`), because the tip is circumnavigated inside `(0, 1)²`
across five consecutive non-barrier interior facets sharing `(1/2, 1/2)`. -/
theorem witnessTipBarrier_tip_undivided :
    insideStartNode mesh2Conforming tipVertBarriers vertLower01 vertLower01_mem_interior =
      outsideStartNode mesh2Conforming tipVertBarriers vertLower01 vertLower01_mem_interior := by
  have hv1 := interiorFacet_vert 2 (by norm_num) 0 (by decide) 1
  have hh0 := interiorFacet_horiz 2 (by norm_num) 0 0 (by decide)
  have hv0 := interiorFacet_vert 2 (by norm_num) 0 (by decide) 0
  have hh1 := interiorFacet_horiz 2 (by norm_num) 1 0 (by decide)
  have hdiag : ∀ (i j : Fin 2),
      let hmesh := isConformingMesh_uniformTriMesh 2 (by norm_num)
      (lowerTri 2 (by norm_num) i j, (1 : Fin 3)) ∈
        interiorMeshFacets unitSquareOpen (uniformTriMesh 2 (by norm_num)) ∧
      hmesh.interiorPartner (lowerTri 2 (by norm_num) i j, (1 : Fin 3)) =
        (upperTri 2 (by norm_num) i j, (2 : Fin 3)) := fun i j ↦ by
    intro hmesh
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hT1 := lowerTri_mem_uniformTriMesh (by norm_num : 0 < 2) i j
    have hT2 := upperTri_mem_uniformTriMesh (by norm_num : 0 < 2) i j
    have hmid_mem : midpoint ℝ (gridPoint 2 i.val j.val)
        (gridPoint 2 (i.val + 1) (j.val + 1)) ∈ unitSquareOpen := by
      rw [midpoint_eq_smul_add, invOf_eq_inv, mem_unitSquareOpen_iff]
      have hx0 : 0 ≤ (i.val : ℝ) / 2 := div_nonneg (Nat.cast_nonneg _) h2pos.le
      have hx1_pos : 0 < ((i.val : ℝ) + 1) / 2 := by positivity
      have hx1_le : ((i.val : ℝ) + 1) / 2 ≤ 1 := (div_le_one h2pos).mpr (by exact_mod_cast i.isLt)
      have hx0_lt : (i.val : ℝ) / 2 < 1 := (div_lt_one h2pos).mpr (by exact_mod_cast i.isLt)
      have hy0 : 0 ≤ (j.val : ℝ) / 2 := div_nonneg (Nat.cast_nonneg _) h2pos.le
      have hy1_pos : 0 < ((j.val : ℝ) + 1) / 2 := by positivity
      have hy1_le : ((j.val : ℝ) + 1) / 2 ≤ 1 := (div_le_one h2pos).mpr (by exact_mod_cast j.isLt)
      have hy0_lt : (j.val : ℝ) / 2 < 1 := (div_lt_one h2pos).mpr (by exact_mod_cast j.isLt)
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, gridPoint_zero, gridPoint_one,
        Nat.cast_add, Nat.cast_one]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hsf1 : simplexFace (lowerTri 2 (by norm_num) i j) 1 =
        segment ℝ (gridPoint 2 i.val j.val) (gridPoint 2 (i.val + 1) (j.val + 1)) := by
      rw [simplexFace_eq_segment, edgeStart_one, edgeEnd_one, lowerTri_points_two,
        lowerTri_points_zero, segment_symm]
    have hsf2 : simplexFace (upperTri 2 (by norm_num) i j) 2 =
        segment ℝ (gridPoint 2 i.val j.val) (gridPoint 2 (i.val + 1) (j.val + 1)) := by
      rw [simplexFace_eq_segment]; rfl
    have hi1 : (lowerTri 2 (by norm_num) i j, (1 : Fin 3)) ∈
        interiorMeshFacets unitSquareOpen (uniformTriMesh 2 (by norm_num)) := by
      refine mem_interiorMeshFacets_iff.mpr ⟨hT1, fun hsub ↦ ?_⟩
      have hfr := hsub (hsf1.symm ▸ midpoint_mem_segment _ _)
      rw [isOpen_unitSquareOpen.frontier_eq] at hfr
      exact hfr.2 hmid_mem
    have hi2 : (upperTri 2 (by norm_num) i j, (2 : Fin 3)) ∈
        interiorMeshFacets unitSquareOpen (uniformTriMesh 2 (by norm_num)) := by
      refine mem_interiorMeshFacets_iff.mpr ⟨hT2, fun hsub ↦ ?_⟩
      have hfr := hsub (hsf2.symm ▸ midpoint_mem_segment _ _)
      rw [isOpen_unitSquareOpen.frontier_eq] at hfr
      exact hfr.2 hmid_mem
    rcases eq_or_eq_partner_of_simplexFace_eq hmesh hi1 hi2 (hsf2.trans hsf1.symm) with
      heq | heq
    · injection heq with _ hf; exact ((by decide : (2 : Fin 3) ≠ 1) hf).elim
    · exact ⟨hi1, heq.symm⟩
  have hnb_f2 : ∀ T : Tri2, (T, (2 : Fin 3)) ∉ tipVertBarriers := by
    intro T; rw [mem_tipVertBarriers_iff, not_or]
    exact ⟨fun h ↦ by injection h with _ hf; exact (by decide : (2 : Fin 3) ≠ 0) hf,
      fun h ↦ by injection h with _ hf; exact (by decide : (2 : Fin 3) ≠ 1) hf⟩
  have hnb_l1 : ∀ i j : Fin 2, (lowerTri 2 (by norm_num) i j, (1 : Fin 3)) ∉ tipVertBarriers := by
    intro i j; rw [mem_tipVertBarriers_iff, not_or]
    refine ⟨fun h ↦ by injection h with _ hf; exact (by decide : (1 : Fin 3) ≠ 0) hf, fun h ↦ ?_⟩
    injection h with hT _
    have := congrArg (fun S : Tri2 ↦ (S.points 1) 1) hT
    fin_cases j <;> simp [gridPoint_one] at this
  have hnb_v0 : (lowerTri 2 (by norm_num) 0 0, (0 : Fin 3)) ∉ tipVertBarriers := by
    rw [mem_tipVertBarriers_iff, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ by injection h with _ hf; exact (by decide : (0 : Fin 3) ≠ 1) hf⟩
    injection h with hT _
    have := congrArg (fun S : Tri2 ↦ (S.points 0) 1) hT
    simp [gridPoint_one] at this
  have hnb_u0 : (upperTri 2 (by norm_num) 1 0, (0 : Fin 3)) ∉ tipVertBarriers := by
    rw [mem_tipVertBarriers_iff, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ by injection h with _ hf; exact (by decide : (0 : Fin 3) ≠ 1) hf⟩
    injection h with hT _
    have := congrArg (fun S : Tri2 ↦ (S.points 0) 0) hT
    simp [gridPoint_zero] at this
  let c0 : MeshCorner (uniformTriMesh 2 (by norm_num)) :=
    ⟨(lowerTri 2 (by norm_num) 0 1, 1), lowerTri_mem_uniformTriMesh (by norm_num) 0 1⟩
  let c1 : MeshCorner (uniformTriMesh 2 (by norm_num)) :=
    ⟨(upperTri 2 (by norm_num) 0 0, 1), upperTri_mem_uniformTriMesh (by norm_num) 0 0⟩
  let c2 : MeshCorner (uniformTriMesh 2 (by norm_num)) :=
    ⟨(lowerTri 2 (by norm_num) 0 0, 2), lowerTri_mem_uniformTriMesh (by norm_num) 0 0⟩
  let c3 : MeshCorner (uniformTriMesh 2 (by norm_num)) :=
    ⟨(upperTri 2 (by norm_num) 1 0, 2), upperTri_mem_uniformTriMesh (by norm_num) 1 0⟩
  let c4 : MeshCorner (uniformTriMesh 2 (by norm_num)) :=
    ⟨(lowerTri 2 (by norm_num) 1 1, 0), lowerTri_mem_uniformTriMesh (by norm_num) 1 1⟩
  let c5 : MeshCorner (uniformTriMesh 2 (by norm_num)) :=
    ⟨(upperTri 2 (by norm_num) 1 1, 0), upperTri_mem_uniformTriMesh (by norm_num) 1 1⟩
  have heq01 : cornerNode mesh2Conforming tipVertBarriers c0 =
      cornerNode mesh2Conforming tipVertBarriers c1 := by
    apply cornerNode_eq_of_directAdj mesh2Conforming tipVertBarriers
    rw [directNonBarrierAdj_iff]
    refine ⟨by ext k; fin_cases k <;> simp [c0, c1, gridPoint_zero, gridPoint_one],
      2, by decide, hh0.2.1, hnb_f2 _, ?_⟩
    have hp_eq : mesh2Conforming.interiorPartner (lowerTri 2 (by norm_num) 0 1, (2 : Fin 3)) =
        (upperTri 2 (by norm_num) 0 0, (0 : Fin 3)) := hh0.2.2.2.1
    dsimp [c0, c1]; rw [hp_eq]
  have heq12 : cornerNode mesh2Conforming tipVertBarriers c1 =
      cornerNode mesh2Conforming tipVertBarriers c2 := by
    symm
    apply cornerNode_eq_of_directAdj mesh2Conforming tipVertBarriers
    rw [directNonBarrierAdj_iff]
    refine ⟨by ext k; fin_cases k <;> simp [c1, c2, gridPoint_zero, gridPoint_one],
      1, by decide, (hdiag 0 0).1, hnb_l1 0 0, ?_⟩
    have hp_eq : mesh2Conforming.interiorPartner (lowerTri 2 (by norm_num) 0 0, (1 : Fin 3)) =
        (upperTri 2 (by norm_num) 0 0, (2 : Fin 3)) := (hdiag 0 0).2
    dsimp [c1, c2]; rw [hp_eq]
  have heq23 : cornerNode mesh2Conforming tipVertBarriers c2 =
      cornerNode mesh2Conforming tipVertBarriers c3 := by
    apply cornerNode_eq_of_directAdj mesh2Conforming tipVertBarriers
    rw [directNonBarrierAdj_iff]
    refine ⟨by ext k; fin_cases k <;> simp [c2, c3, gridPoint_zero, gridPoint_one],
      0, by decide, hv0.1, hnb_v0, ?_⟩
    have hp_eq : mesh2Conforming.interiorPartner (lowerTri 2 (by norm_num) 0 0, (0 : Fin 3)) =
        (upperTri 2 (by norm_num) 1 0, (1 : Fin 3)) := hv0.2.2.1
    dsimp [c2, c3]; rw [hp_eq]
  have heq34 : cornerNode mesh2Conforming tipVertBarriers c3 =
      cornerNode mesh2Conforming tipVertBarriers c4 := by
    apply cornerNode_eq_of_directAdj mesh2Conforming tipVertBarriers
    rw [directNonBarrierAdj_iff]
    refine ⟨by ext k; fin_cases k <;> simp [c3, c4, gridPoint_zero, gridPoint_one],
      0, by decide, hh1.1, hnb_u0, ?_⟩
    have hp_eq : mesh2Conforming.interiorPartner (upperTri 2 (by norm_num) 1 0, (0 : Fin 3)) =
        (lowerTri 2 (by norm_num) 1 1, (2 : Fin 3)) := hh1.2.2.1
    dsimp [c3, c4]; rw [hp_eq]
  have heq45 : cornerNode mesh2Conforming tipVertBarriers c4 =
      cornerNode mesh2Conforming tipVertBarriers c5 := by
    apply cornerNode_eq_of_directAdj mesh2Conforming tipVertBarriers
    rw [directNonBarrierAdj_iff]
    refine ⟨by ext k; fin_cases k <;> simp [c4, c5, gridPoint_zero, gridPoint_one],
      1, by decide, (hdiag 1 1).1, hnb_l1 1 1, ?_⟩
    have hp_eq : mesh2Conforming.interiorPartner (lowerTri 2 (by norm_num) 1 1, (1 : Fin 3)) =
        (upperTri 2 (by norm_num) 1 1, (2 : Fin 3)) := (hdiag 1 1).2
    dsimp [c4, c5]; rw [hp_eq]
  have his_c0 : insideStartNode mesh2Conforming tipVertBarriers vertLower01
      vertLower01_mem_interior = cornerNode mesh2Conforming tipVertBarriers c0 := by
    rw [insideStartNode_def]
    congr 1
    exact Subtype.ext (Prod.ext rfl (by rw [startIdx_def]; decide))
  have hpart_v01 : mesh2Conforming.interiorPartner vertLower01 =
      (upperTri 2 (by norm_num) 1 1, (1 : Fin 3)) := hv1.2.2.1
  have hos_c5 : outsideStartNode mesh2Conforming tipVertBarriers vertLower01
      vertLower01_mem_interior = cornerNode mesh2Conforming tipVertBarriers c5 := by
    rw [outsideStartNode_def]
    congr 1
    apply Subtype.ext
    have hpv : partnerVertex mesh2Conforming vertLower01_mem_interior (startIdx vertLower01.2)
        (startIdx_ne vertLower01.2) = 0 := by
      apply partnerVertex_eq_of_point mesh2Conforming vertLower01_mem_interior
        (startIdx_ne vertLower01.2)
      · rw [hpart_v01]; decide
      · have hpt : (mesh2Conforming.interiorPartner vertLower01).1.points 0 =
            (upperTri 2 (by norm_num) 1 1).points 0 := by rw [hpart_v01]
        rw [hpt]
        ext m; fin_cases m <;> simp [vertLower01, startIdx_def, gridPoint_zero, gridPoint_one]
    have hT_v01 : (mesh2Conforming.interiorPartner vertLower01).1 =
        upperTri 2 (by norm_num) 1 1 := by rw [hpart_v01]
    exact Prod.ext hT_v01 hpv
  exact his_c0.trans (heq01.trans (heq12.trans (heq23.trans (heq34.trans
    (heq45.trans hos_c5.symm)))))

/-- At the interior barrier tip `(1/2, 1/2)` of `tipVertBarriers`, the `\eqref{eq:BoxB}` equation
is identical to the unfractured box equation `bulkBoxFlux = rhs` (Section 3.2). -/
theorem witnessTipBarrier_tip_eq_box0
    (K : Tri2 → Matrix (Fin 2) (Fin 2) ℝ) {κ : Tri2 × Fin 3 → ℝ}
    (hκ : ∀ p ∈ tipVertBarriers, κ (mesh2Conforming.interiorPartner p) = κ p)
    {rhs p : ExtendedNode mesh2Conforming tipVertBarriers → ℝ}
    (hsol : SatisfiesBoxB mesh2Conforming tipVertBarriers isBarrierSet_tipVertBarriers K κ rhs p) :
    let iTip := insideStartNode mesh2Conforming tipVertBarriers vertLower01
      vertLower01_mem_interior
    bulkBoxFlux mesh2Conforming tipVertBarriers K iTip p = rhs iTip := by
  intro iTip
  have hv1 := interiorFacet_vert 2 (by norm_num) 0 (by decide) 1
  have htip := witnessTipBarrier_tip_undivided
  have htip_pt : nodePoint mesh2Conforming tipVertBarriers iTip = vec2 (1 / 2) (1 / 2) := by
    rw [nodePoint_insideStartNode]
    ext m; fin_cases m <;> simp [vertLower01, edgeStart_zero, gridPoint_zero, gridPoint_one]
  refine boxB_eq_box0_at_undivided mesh2Conforming tipVertBarriers isBarrierSet_tipVertBarriers
    K hκ hsol ?_
  intro q hq
  rw [mem_tipVertBarriers_iff] at hq
  rcases hq with rfl | rfl
  · refine ⟨⟨fun h ↦ h ▸ htip.symm, fun h ↦ h ▸ htip⟩, ?_⟩
    have hni : insideEndNode mesh2Conforming tipVertBarriers vertLower01
        vertLower01_mem_interior ≠ iTip := fun h ↦ by
      have hp1 := congrArg (fun a ↦ (nodePoint mesh2Conforming tipVertBarriers a) 1) h
      rw [nodePoint_insideEndNode, htip_pt] at hp1
      simp [vertLower01, edgeEnd_zero, gridPoint_one] at hp1
    have hno : outsideEndNode mesh2Conforming tipVertBarriers vertLower01
        vertLower01_mem_interior ≠ iTip := fun h ↦ by
      have hp1 := congrArg (fun a ↦ (nodePoint mesh2Conforming tipVertBarriers a) 1) h
      rw [nodePoint_outsideEndNode, htip_pt] at hp1
      simp [vertLower01, edgeEnd_zero, gridPoint_one] at hp1
    exact ⟨fun h ↦ (hni h).elim, fun h ↦ (hno h).elim⟩
  · have hq_mem : vertUpper11 ∈ tipVertBarriers :=
      mem_tipVertBarriers_iff vertUpper11 |>.mpr (Or.inr rfl)
    set hq_int := isBarrierSet_tipVertBarriers.subset_interior hq_mem
    have hns : insideStartNode mesh2Conforming tipVertBarriers vertUpper11 hq_int ≠ iTip :=
      fun h ↦ by
        have hp1 := congrArg (fun a ↦ (nodePoint mesh2Conforming tipVertBarriers a) 1) h
        rw [nodePoint_insideStartNode, htip_pt] at hp1
        simp [vertUpper11, edgeStart_one, gridPoint_one] at hp1
    have hnos : outsideStartNode mesh2Conforming tipVertBarriers vertUpper11 hq_int ≠ iTip :=
      fun h ↦ by
        have hp1 := congrArg (fun a ↦ (nodePoint mesh2Conforming tipVertBarriers a) 1) h
        rw [nodePoint_outsideStartNode, htip_pt] at hp1
        simp [vertUpper11, edgeStart_one, gridPoint_one] at hp1
    have hie : insideEndNode mesh2Conforming tipVertBarriers vertUpper11 hq_int =
        outsideStartNode mesh2Conforming tipVertBarriers vertLower01 vertLower01_mem_interior := by
      have hpart := partner_start_end_cases mesh2Conforming tipVertBarriers vertLower01_mem_interior
      have hq_eq : mesh2Conforming.interiorPartner vertLower01 = vertUpper11 := hv1.2.2.1
      rcases hpart with ⟨h1, _, _, _⟩ | ⟨_, h2, _, _⟩
      · exfalso
        have hp1 := congrArg (fun a ↦ (nodePoint mesh2Conforming tipVertBarriers a) 1) h1
        rw [nodePoint_insideStartNode, nodePoint_outsideStartNode, hq_eq] at hp1
        simp [vertUpper11, vertLower01, edgeStart_one, edgeStart_zero, gridPoint_one] at hp1
      · simpa [hq_eq] using h2
    have hoe : outsideEndNode mesh2Conforming tipVertBarriers vertUpper11 hq_int =
        insideStartNode mesh2Conforming tipVertBarriers vertLower01 vertLower01_mem_interior := by
      have hpart := partner_start_end_cases mesh2Conforming tipVertBarriers vertLower01_mem_interior
      have hq_eq : mesh2Conforming.interiorPartner vertLower01 = vertUpper11 := hv1.2.2.1
      rcases hpart with ⟨h1, _, _, _⟩ | ⟨_, _, _, h4⟩
      · exfalso
        have hp1 := congrArg (fun a ↦ (nodePoint mesh2Conforming tipVertBarriers a) 1) h1
        rw [nodePoint_insideStartNode, nodePoint_outsideStartNode, hq_eq] at hp1
        simp [vertUpper11, vertLower01, edgeStart_one, edgeStart_zero, gridPoint_one] at hp1
      · simpa [hq_eq] using h4
    exact ⟨⟨fun h ↦ (hns h).elim, fun h ↦ (hnos h).elim⟩,
      ⟨fun h ↦ hoe.trans (htip.trans (hie ▸ h)), fun h ↦ hie.trans (htip.symm.trans (hoe ▸ h))⟩⟩

/-- Joint non-vacuity witness for Theorem A.1 on `uniformTriMesh 2` with the interior-tip barrier
`tipVertBarriers` (Example 2(a) geometry) and Dirichlet boundary condition on
`leftEdge ∪ rightEdge`. -/
theorem witnessTipBarrier_reduced_posDef :
    let dirNodes := dirichletNodeFinset mesh2Conforming tipVertBarriers (leftEdge ∪ rightEdge)
    Nonempty { i : ExtendedNode mesh2Conforming tipVertBarriers // i ∉ dirNodes } ∧
    (reducedStiffness mesh2Conforming tipVertBarriers
      (boxBStiffness mesh2Conforming tipVertBarriers isBarrierSet_tipVertBarriers
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (10 ^ (-5 : ℤ) : ℝ)))
      dirNodes).PosDef := by
  intro dirNodes
  have hdir : dirNodes.Nonempty :=
    dirichletNodeFinset_nonempty_of_vertex mesh2Conforming tipVertBarriers
      (lowerTri_mem_uniformTriMesh (by norm_num) 0 0)
      (Or.inl ⟨by simp [gridPoint_zero], by simp [gridPoint_one]⟩ :
        (lowerTri 2 (by norm_num) 0 0).points 0 ∈ leftEdge ∪ rightEdge)
  have hfree : Nonempty { i : ExtendedNode mesh2Conforming tipVertBarriers // i ∉ dirNodes } := by
    let cTip : MeshCorner (uniformTriMesh 2 (by norm_num)) :=
      ⟨(lowerTri 2 (by norm_num) 0 1, 1), lowerTri_mem_uniformTriMesh (by norm_num) 0 1⟩
    refine ⟨⟨cornerNode mesh2Conforming tipVertBarriers cTip, fun hmem ↦ ?_⟩⟩
    rw [mem_dirichletNodeFinset_iff] at hmem
    rcases hmem with ⟨hx0, _⟩ | ⟨hx0, _⟩ <;> simp [cTip, gridPoint_zero] at hx0
  exact ⟨hfree, boxBStiffness_reduced_posDef mesh2Conforming tipVertBarriers
    isBarrierSet_tipVertBarriers Matrix.PosDef.one (by norm_num) isPreconnected_unitSquareOpen
    hdir⟩

/-! ### 4. Sharpness Counterexample for Impermeable Barrier Enclosure (Appendix A) -/

/-- Canonical conforming mesh on `(0, 1)²` with `N = 3` (`18` triangles). -/
theorem mesh3Conforming :
    IsConformingMesh unitSquareOpen (uniformTriMesh 3 (by norm_num)) (2 + 2 * Real.sqrt 2) 1 :=
  isConformingMesh_uniformTriMesh 3 (by norm_num)

/-- Closed loop of `8` oriented interior facets (the `4` sides of the interior square
`[1/3, 2/3]²`) enclosing cell `(1, 1)` inside `uniformTriMesh 3`. -/
def enclosedLoopBarriers : Finset (Tri2 × Fin 3) := by
  classical
  exact [(lowerTri 3 (by norm_num) 0 1, (0 : Fin 3)),
         (upperTri 3 (by norm_num) 1 1, (1 : Fin 3)),
         (lowerTri 3 (by norm_num) 1 1, (0 : Fin 3)),
         (upperTri 3 (by norm_num) 2 1, (1 : Fin 3)),
         (upperTri 3 (by norm_num) 1 0, (0 : Fin 3)),
         (lowerTri 3 (by norm_num) 1 1, (2 : Fin 3)),
         (upperTri 3 (by norm_num) 1 1, (0 : Fin 3)),
         (lowerTri 3 (by norm_num) 1 2, (2 : Fin 3))].toFinset

@[simp]
private lemma mem_enclosedLoopBarriers_iff (p : Tri2 × Fin 3) :
    p ∈ enclosedLoopBarriers ↔
      p = (lowerTri 3 (by norm_num) 0 1, 0) ∨
      p = (upperTri 3 (by norm_num) 1 1, 1) ∨
      p = (lowerTri 3 (by norm_num) 1 1, 0) ∨
      p = (upperTri 3 (by norm_num) 2 1, 1) ∨
      p = (upperTri 3 (by norm_num) 1 0, 0) ∨
      p = (lowerTri 3 (by norm_num) 1 1, 2) ∨
      p = (upperTri 3 (by norm_num) 1 1, 0) ∨
      p = (lowerTri 3 (by norm_num) 1 2, 2) := by
  classical simp [enclosedLoopBarriers]

/-- `enclosedLoopBarriers` is a valid symmetric barrier set on `uniformTriMesh 3`. -/
theorem isBarrierSet_enclosedLoopBarriers : IsBarrierSet mesh3Conforming enclosedLoopBarriers := by
  have hvL := interiorFacet_vert 3 (by norm_num) 0 (by decide) 1
  have hvR := interiorFacet_vert 3 (by norm_num) 1 (by decide) 1
  have hhB := interiorFacet_horiz 3 (by norm_num) 1 0 (by decide)
  have hhT := interiorFacet_horiz 3 (by norm_num) 1 1 (by decide)
  refine ⟨fun p hp ↦ ?_, fun {p} hp ↦ ?_⟩
  · rw [mem_enclosedLoopBarriers_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hvL.1
    · exact hvL.2.1
    · exact hvR.1
    · exact hvR.2.1
    · exact hhB.1
    · exact hhB.2.1
    · exact hhT.1
    · exact hhT.2.1
  · rw [mem_enclosedLoopBarriers_iff] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl hvL.2.2.1)
    · exact Or.inl hvL.2.2.2.1
    · exact Or.inr (Or.inr (Or.inr (Or.inl hvR.2.2.1)))
    · exact Or.inr (Or.inr (Or.inl hvR.2.2.2.1))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hhB.2.2.1)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hhB.2.2.2.1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hhT.2.2.1))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hhT.2.2.2.1))))))

/-- Indicator function of the enclosed open square `(1/3, 2/3)²` inside `unitSquareOpen \ Γ`. -/
def enclosedStepFun (x : Vec2) : ℝ := by
  classical
  exact if x ∈ unitSquareOpen \ barrierUnion enclosedLoopBarriers then
    if x 0 ∈ Ioo (1 / 3 : ℝ) (2 / 3) ∧ x 1 ∈ Ioo (1 / 3 : ℝ) (2 / 3) then 1 else 0
  else 0

private lemma enclosedStepFun_eq_one {x : Vec2}
    (hx : x ∈ unitSquareOpen \ barrierUnion enclosedLoopBarriers)
    (hIoo : x 0 ∈ Ioo (1 / 3 : ℝ) (2 / 3) ∧ x 1 ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
    enclosedStepFun x = 1 := by
  simp only [enclosedStepFun, hx, hIoo.1, hIoo.2, and_self, ↓reduceIte]

private lemma enclosedStepFun_eq_zero {x : Vec2}
    (hx : x ∈ unitSquareOpen \ barrierUnion enclosedLoopBarriers)
    (hnot : ¬ (x 0 ∈ Ioo (1 / 3 : ℝ) (2 / 3) ∧ x 1 ∈ Ioo (1 / 3 : ℝ) (2 / 3))) :
    enclosedStepFun x = 0 := by
  simp only [enclosedStepFun, hx, hnot, ↓reduceIte]

private lemma enclosedStepFun_eq_zero_of_notMem {x : Vec2}
    (hx : x ∉ unitSquareOpen \ barrierUnion enclosedLoopBarriers) :
    enclosedStepFun x = 0 := by
  simp only [enclosedStepFun, hx, ↓reduceIte]

private lemma not_on_loop_boundary_of_mem_diff {x : Vec2}
    (hx : x ∈ unitSquareOpen \ barrierUnion enclosedLoopBarriers)
    (hx0 : x 0 ∈ Icc (1 / 3 : ℝ) (2 / 3)) (hx1 : x 1 ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    x 0 ∈ Ioo (1 / 3 : ℝ) (2 / 3) ∧ x 1 ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
  have hvL := interiorFacet_vert 3 (by norm_num) 0 (by decide) 1
  have hvR := interiorFacet_vert 3 (by norm_num) 1 (by decide) 1
  have hhB := interiorFacet_horiz 3 (by norm_num) 1 0 (by decide)
  have hhT := interiorFacet_horiz 3 (by norm_num) 1 1 (by decide)
  have hne_xL : x 0 ≠ 1 / 3 := fun heq ↦ hx.2 (mem_barrierUnion_iff.mpr
    ⟨(lowerTri 3 (by norm_num) 0 1, 0), by simp, by
      rw [hvL.2.2.2.2.1, segment_eq_image]
      refine ⟨3 * x 1 - 1, ⟨by linarith [hx1.1], by linarith [hx1.2]⟩, ?_⟩
      ext k; fin_cases k <;> simp [gridPoint_zero, gridPoint_one, heq] <;> ring⟩)
  have hne_xR : x 0 ≠ 2 / 3 := fun heq ↦ hx.2 (mem_barrierUnion_iff.mpr
    ⟨(lowerTri 3 (by norm_num) 1 1, 0), by simp, by
      rw [hvR.2.2.2.2.1, segment_eq_image]
      refine ⟨3 * x 1 - 1, ⟨by linarith [hx1.1], by linarith [hx1.2]⟩, ?_⟩
      ext k; fin_cases k <;> simp [gridPoint_zero, gridPoint_one, heq] <;> ring⟩)
  have hne_yB : x 1 ≠ 1 / 3 := fun heq ↦ hx.2 (mem_barrierUnion_iff.mpr
    ⟨(upperTri 3 (by norm_num) 1 0, 0), by simp, by
      rw [hhB.2.2.2.2.1, segment_eq_image]
      refine ⟨3 * x 0 - 1, ⟨by linarith [hx0.1], by linarith [hx0.2]⟩, ?_⟩
      ext k; fin_cases k <;> simp [gridPoint_zero, gridPoint_one, heq] <;> ring⟩)
  have hne_yT : x 1 ≠ 2 / 3 := fun heq ↦ hx.2 (mem_barrierUnion_iff.mpr
    ⟨(upperTri 3 (by norm_num) 1 1, 0), by simp, by
      rw [hhT.2.2.2.2.1, segment_eq_image]
      refine ⟨3 * x 0 - 1, ⟨by linarith [hx0.1], by linarith [hx0.2]⟩, ?_⟩
      ext k; fin_cases k <;> simp [gridPoint_zero, gridPoint_one, heq] <;> ring⟩)
  exact ⟨⟨lt_of_le_of_ne hx0.1 hne_xL.symm, lt_of_le_of_ne hx0.2 hne_xR⟩,
    ⟨lt_of_le_of_ne hx1.1 hne_yB.symm, lt_of_le_of_ne hx1.2 hne_yT⟩⟩

private lemma not_in_center_box_of_ne_one_one {i j : Fin 3} (hij : ¬ (i = 1 ∧ j = 1)) {x : Vec2}
    (hx0 : (i.val : ℝ) / 3 ≤ x 0 ∧ x 0 ≤ ((i.val : ℝ) + 1) / 3)
    (hx1 : (j.val : ℝ) / 3 ≤ x 1 ∧ x 1 ≤ ((j.val : ℝ) + 1) / 3) :
    ¬ (x 0 ∈ Ioo (1 / 3 : ℝ) (2 / 3) ∧ x 1 ∈ Ioo (1 / 3 : ℝ) (2 / 3)) := by
  rintro ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩
  apply hij
  fin_cases i <;> fin_cases j <;> norm_num at hx0 hx1
  · linarith
  · linarith
  · linarith
  · linarith
  · exact ⟨rfl, rfl⟩
  · linarith
  · linarith
  · linarith
  · linarith

/-- `enclosedStepFun` belongs to `brokenP1Submodule` on `uniformTriMesh 3` with
`enclosedLoopBarriers`. -/
theorem enclosedStepFun_mem_brokenP1 :
    enclosedStepFun ∈ brokenP1Submodule unitSquareOpen
      (uniformTriMesh 3 (by norm_num)) enclosedLoopBarriers := by
  rw [mem_brokenP1Submodule_iff]
  refine ⟨?_, fun _ hx ↦ enclosedStepFun_eq_zero_of_notMem hx, fun T hT ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro y
    let BoxOpen : Set Vec2 := { z | z 0 ∈ Ioo (1 / 3 : ℝ) (2 / 3) ∧ z 1 ∈ Ioo (1 / 3 : ℝ) (2 / 3) }
    let BoxClosed : Set Vec2 :=
      { z | z 0 ∈ Icc (1 / 3 : ℝ) (2 / 3) ∧ z 1 ∈ Icc (1 / 3 : ℝ) (2 / 3) }
    have hBoxOpen : IsOpen BoxOpen :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (0 : Fin 2)) |>.inter
        (isOpen_lt (PiLp.continuous_apply 2 _ (0 : Fin 2)) continuous_const)).inter
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (1 : Fin 2)) |>.inter
        (isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 2)) continuous_const))
    have hBoxClosed : IsClosed BoxClosed :=
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (0 : Fin 2)) |>.inter
        (isClosed_le (PiLp.continuous_apply 2 _ (0 : Fin 2)) continuous_const)).inter
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ (1 : Fin 2)) |>.inter
        (isClosed_le (PiLp.continuous_apply 2 _ (1 : Fin 2)) continuous_const))
    by_cases hyBox : y.1 ∈ BoxClosed
    · have hyOpen : y.1 ∈ BoxOpen := not_on_loop_boundary_of_mem_diff y.2 hyBox.1 hyBox.2
      refine ContinuousAt.congr (f := fun _ ↦ (1 : ℝ)) continuousAt_const ?_
      filter_upwards [(hBoxOpen.preimage continuous_subtype_val).mem_nhds hyOpen] with z hz
      exact (enclosedStepFun_eq_one z.2 hz).symm
    · refine ContinuousAt.congr (f := fun _ ↦ (0 : ℝ)) continuousAt_const ?_
      filter_upwards [(hBoxClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hyBox]
        with z hz
      exact (enclosedStepFun_eq_zero z.2
        (fun h ↦ hz ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩)).symm
  · obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff (by norm_num : 0 < 3)).mp hT
    · by_cases hij : i = 1 ∧ j = 1
      · rcases hij with ⟨rfl, rfl⟩
        refine ⟨AffineMap.const ℝ Vec2 1, fun x ⟨hxT, hxU⟩ ↦ ?_⟩
        have h := (mem_lowerTri_closedInterior_iff (by norm_num) 1 1 x).mp hxT
        have hIoo := not_on_loop_boundary_of_mem_diff hxU
          ⟨by norm_num at h; exact h.1, by norm_num at h; exact h.2.1⟩
          ⟨by norm_num at h; exact h.2.2.1, by norm_num at h; exact h.2.2.2.1⟩
        exact enclosedStepFun_eq_one hxU hIoo
      · refine ⟨0, fun x ⟨hxT, hxU⟩ ↦ ?_⟩
        have h := (mem_lowerTri_closedInterior_iff (by norm_num) i j x).mp hxT
        exact enclosedStepFun_eq_zero hxU
          (not_in_center_box_of_ne_one_one hij ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2.1⟩)
    · by_cases hij : i = 1 ∧ j = 1
      · rcases hij with ⟨rfl, rfl⟩
        refine ⟨AffineMap.const ℝ Vec2 1, fun x ⟨hxT, hxU⟩ ↦ ?_⟩
        have h := (mem_upperTri_closedInterior_iff (by norm_num) 1 1 x).mp hxT
        have hIoo := not_on_loop_boundary_of_mem_diff hxU
          ⟨by norm_num at h; exact h.1, by norm_num at h; exact h.2.1⟩
          ⟨by norm_num at h; exact h.2.2.1, by norm_num at h; exact h.2.2.2.1⟩
        exact enclosedStepFun_eq_one hxU hIoo
      · refine ⟨0, fun x ⟨hxT, hxU⟩ ↦ ?_⟩
        have h := (mem_upperTri_closedInterior_iff (by norm_num) i j x).mp hxT
        exact enclosedStepFun_eq_zero hxU
          (not_in_center_box_of_ne_one_one hij ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2.1⟩)

/-- Sharpness counterexample for Appendix A: when `enclosedLoopBarriers` has impermeable
transmissibility `κ = 0` (enclosing the interior square `[1/3, 2/3]²` inside `uniformTriMesh 3`),
even with full Dirichlet boundary conditions on `unitSquareBoundary`, the reduced `boxBStiffness`
matrix is **not** positive-definite (`¬ PosDef`). -/
theorem enclosedImpermeableBarrier_not_posDef :
    let dirNodes := dirichletNodeFinset mesh3Conforming enclosedLoopBarriers unitSquareBoundary
    ¬ (reducedStiffness mesh3Conforming enclosedLoopBarriers
        (boxBStiffness mesh3Conforming enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers
          (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (0 : ℝ)))
        dirNodes).PosDef := by
  intro dirNodes hPD
  let u := (brokenP1Equiv mesh3Conforming enclosedLoopBarriers
    isBarrierSet_enclosedLoopBarriers).symm ⟨enclosedStepFun, enclosedStepFun_mem_brokenP1⟩
  have hu_cell : ∀ (T : Tri2) (hT : T ∈ uniformTriMesh 3 (by norm_num)),
      (∃ c : ℝ, ∀ k : Fin 3,
        u (cornerNode mesh3Conforming enclosedLoopBarriers ⟨(T, k), hT⟩) = c) := by
    intro T hT
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff (by norm_num : 0 < 3)).mp hT
    · by_cases hij : i = 1 ∧ j = 1
      · rcases hij with ⟨rfl, rfl⟩
        refine ⟨1, fun k ↦ eval_nodal_at_corner mesh3Conforming enclosedLoopBarriers
          isBarrierSet_enclosedLoopBarriers enclosedStepFun_mem_brokenP1 hT k fun x hx ↦ ?_⟩
        have hxU := interior_closedInterior_subset_diff_barrierUnion mesh3Conforming
          enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers hT hx
        have h := (mem_lowerTri_closedInterior_iff (by norm_num) 1 1 x).mp (interior_subset hx)
        have hIoo := not_on_loop_boundary_of_mem_diff hxU
          ⟨by norm_num at h; exact h.1, by norm_num at h; exact h.2.1⟩
          ⟨by norm_num at h; exact h.2.2.1, by norm_num at h; exact h.2.2.2.1⟩
        exact enclosedStepFun_eq_one hxU hIoo
      · refine ⟨0, fun k ↦ eval_nodal_at_corner mesh3Conforming enclosedLoopBarriers
          isBarrierSet_enclosedLoopBarriers enclosedStepFun_mem_brokenP1 hT k fun x hx ↦ ?_⟩
        have hxU := interior_closedInterior_subset_diff_barrierUnion mesh3Conforming
          enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers hT hx
        have h := (mem_lowerTri_closedInterior_iff (by norm_num) i j x).mp (interior_subset hx)
        exact enclosedStepFun_eq_zero hxU
          (not_in_center_box_of_ne_one_one hij ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2.1⟩)
    · by_cases hij : i = 1 ∧ j = 1
      · rcases hij with ⟨rfl, rfl⟩
        refine ⟨1, fun k ↦ eval_nodal_at_corner mesh3Conforming enclosedLoopBarriers
          isBarrierSet_enclosedLoopBarriers enclosedStepFun_mem_brokenP1 hT k fun x hx ↦ ?_⟩
        have hxU := interior_closedInterior_subset_diff_barrierUnion mesh3Conforming
          enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers hT hx
        have h := (mem_upperTri_closedInterior_iff (by norm_num) 1 1 x).mp (interior_subset hx)
        have hIoo := not_on_loop_boundary_of_mem_diff hxU
          ⟨by norm_num at h; exact h.1, by norm_num at h; exact h.2.1⟩
          ⟨by norm_num at h; exact h.2.2.1, by norm_num at h; exact h.2.2.2.1⟩
        exact enclosedStepFun_eq_one hxU hIoo
      · refine ⟨0, fun k ↦ eval_nodal_at_corner mesh3Conforming enclosedLoopBarriers
          isBarrierSet_enclosedLoopBarriers enclosedStepFun_mem_brokenP1 hT k fun x hx ↦ ?_⟩
        have hxU := interior_closedInterior_subset_diff_barrierUnion mesh3Conforming
          enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers hT hx
        have h := (mem_upperTri_closedInterior_iff (by norm_num) i j x).mp (interior_subset hx)
        exact enclosedStepFun_eq_zero hxU
          (not_in_center_box_of_ne_one_one hij ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2.1⟩)
  have hu_dir : ∀ n ∈ dirNodes, u n = 0 := by
    intro n hn
    rw [mem_dirichletNodeFinset_iff] at hn
    obtain ⟨⟨⟨T, k⟩, hT⟩, rfl⟩ := cornerNode_surjective mesh3Conforming enclosedLoopBarriers n
    rw [nodePoint_cornerNode] at hn
    obtain ⟨i, j, rfl | rfl⟩ := (mem_uniformTriMesh_iff (by norm_num : 0 < 3)).mp hT
    · have hij : ¬ (i = 1 ∧ j = 1) := by
        rintro ⟨rfl, rfl⟩
        rw [unitSquareBoundary_def, isOpen_unitSquareOpen.frontier_eq] at hn
        refine hn.2 ?_
        rw [mem_unitSquareOpen_iff]
        fin_cases k <;> simp [gridPoint_zero, gridPoint_one] <;> norm_num
      refine eval_nodal_at_corner mesh3Conforming enclosedLoopBarriers
        isBarrierSet_enclosedLoopBarriers enclosedStepFun_mem_brokenP1 hT k fun x hx ↦ ?_
      have hxU := interior_closedInterior_subset_diff_barrierUnion mesh3Conforming
        enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers hT hx
      have h := (mem_lowerTri_closedInterior_iff (by norm_num) i j x).mp (interior_subset hx)
      exact enclosedStepFun_eq_zero hxU
        (not_in_center_box_of_ne_one_one hij ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2.1⟩)
    · have hij : ¬ (i = 1 ∧ j = 1) := by
        rintro ⟨rfl, rfl⟩
        rw [unitSquareBoundary_def, isOpen_unitSquareOpen.frontier_eq] at hn
        refine hn.2 ?_
        rw [mem_unitSquareOpen_iff]
        fin_cases k <;> simp [gridPoint_zero, gridPoint_one] <;> norm_num
      refine eval_nodal_at_corner mesh3Conforming enclosedLoopBarriers
        isBarrierSet_enclosedLoopBarriers enclosedStepFun_mem_brokenP1 hT k fun x hx ↦ ?_
      have hxU := interior_closedInterior_subset_diff_barrierUnion mesh3Conforming
        enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers hT hx
      have h := (mem_upperTri_closedInterior_iff (by norm_num) i j x).mp (interior_subset hx)
      exact enclosedStepFun_eq_zero hxU
        (not_in_center_box_of_ne_one_one hij ⟨h.1, h.2.1⟩ ⟨h.2.2.1, h.2.2.2.1⟩)
  let cIn : MeshCorner (uniformTriMesh 3 (by norm_num)) :=
    ⟨(lowerTri 3 (by norm_num) 1 1, 0), lowerTri_mem_uniformTriMesh (by norm_num) 1 1⟩
  let iIn := cornerNode mesh3Conforming enclosedLoopBarriers cIn
  have hiIn_ndir : iIn ∉ dirNodes := by
    rw [mem_dirichletNodeFinset_iff, unitSquareBoundary_def, isOpen_unitSquareOpen.frontier_eq]
    intro hfr
    refine hfr.2 ?_
    rw [mem_unitSquareOpen_iff]
    simp [iIn, cIn, gridPoint_zero, gridPoint_one]; norm_num
  have hu_iIn : u iIn = 1 := by
    refine eval_nodal_at_corner mesh3Conforming enclosedLoopBarriers
      isBarrierSet_enclosedLoopBarriers enclosedStepFun_mem_brokenP1
      (lowerTri_mem_uniformTriMesh (by norm_num) 1 1) 0 fun x hx ↦ ?_
    have hxU := interior_closedInterior_subset_diff_barrierUnion mesh3Conforming
      enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers
      (lowerTri_mem_uniformTriMesh (by norm_num) 1 1) hx
    have h := (mem_lowerTri_closedInterior_iff (by norm_num) 1 1 x).mp (interior_subset hx)
    have hIoo := not_on_loop_boundary_of_mem_diff hxU
      ⟨by norm_num at h; exact h.1, by norm_num at h; exact h.2.1⟩
      ⟨by norm_num at h; exact h.2.2.1, by norm_num at h; exact h.2.2.2.1⟩
    exact enclosedStepFun_eq_one hxU hIoo
  let xFree : { n : ExtendedNode mesh3Conforming enclosedLoopBarriers // n ∉ dirNodes } → ℝ :=
    fun n ↦ u n.1
  have hxFree_ne : xFree ≠ 0 := fun h0 ↦ by
    have := congrFun h0 ⟨iIn, hiIn_ndir⟩
    dsimp [xFree] at this
    linarith
  have hpos : 0 < dotProduct xFree
      (reducedStiffness mesh3Conforming enclosedLoopBarriers
        (boxBStiffness mesh3Conforming enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers
          (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (0 : ℝ)))
        dirNodes *ᵥ xFree) := by
    simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 hxFree_ne
  have hflux0 : ∀ n : ExtendedNode mesh3Conforming enclosedLoopBarriers,
      (boxBStiffness mesh3Conforming enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (0 : ℝ)) *ᵥ u) n = 0 := by
    intro n
    rw [mulVec_boxBStiffness_apply mesh3Conforming enclosedLoopBarriers
      isBarrierSet_enclosedLoopBarriers _ (fun _ _ ↦ rfl),
      bulkBoxFlux_eq_bulkFEMForm, bulkFEMForm_eq_sum_triArea, barrierBoxFlux_def]
    have hb : (∑ T ∈ (uniformTriMesh 3 (by norm_num)).attach,
        triArea T.1 * ⟪Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (cellGrad mesh3Conforming enclosedLoopBarriers u T.1 T.2),
          cellGrad mesh3Conforming enclosedLoopBarriers
            (lagrangeBasisVec mesh3Conforming enclosedLoopBarriers n) T.1 T.2⟫_ℝ) = 0 := by
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      have hg0 : cellGrad mesh3Conforming enclosedLoopBarriers u T.1 T.2 = 0 :=
        (cellGrad_eq_zero_iff_const_corners mesh3Conforming enclosedLoopBarriers u T.1 T.2).mpr
          (hu_cell T.1 T.2)
      simp [hg0]
    rw [hb]; simp
  have hquad0 : dotProduct xFree
      (reducedStiffness mesh3Conforming enclosedLoopBarriers
        (boxBStiffness mesh3Conforming enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers
          (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (0 : ℝ)))
        dirNodes *ᵥ xFree) = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hrow : (reducedStiffness mesh3Conforming enclosedLoopBarriers
        (boxBStiffness mesh3Conforming enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers
          (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (0 : ℝ)))
        dirNodes *ᵥ xFree) i =
        (boxBStiffness mesh3Conforming enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers
          (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ (0 : ℝ)) *ᵥ u) i.1 := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      have hsplit : ∑ j : ExtendedNode mesh3Conforming enclosedLoopBarriers,
          boxBStiffness mesh3Conforming enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers
            (fun _ ↦ 1) (fun _ ↦ 0) i.1 j * u j =
          ∑ j ∈ Finset.univ.filter (· ∉ dirNodes),
            boxBStiffness mesh3Conforming enclosedLoopBarriers isBarrierSet_enclosedLoopBarriers
              (fun _ ↦ 1) (fun _ ↦ 0) i.1 j * u j := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        simp [hu_dir j hj]
      rw [hsplit]
      exact (Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun j _ ↦ by simp [reducedStiffness_apply, xFree])).symm
    rw [hrow, hflux0 i.1, mul_zero]
  linarith

end Papers.arxiv_2404_18338

end

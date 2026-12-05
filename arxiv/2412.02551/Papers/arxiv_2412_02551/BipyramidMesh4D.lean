module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Williams, Mathijs Wintraecken,
   "Quasi-optimal interpolation of gradients and vector-fields on protected Delaunay meshes in
   $\mathbb{R}^d$", arXiv:2412.02551, https://arxiv.org/abs/2412.02551. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02551.SizingAndRajan

/-!
# Concrete $4$-Dimensional Two-Simplex Protected-Delaunay Bipyramid Witness

This module constructs a non-degenerate $4$-dimensional ($d = 4 > 2$) two-simplex bipyramid mesh
in $\mathbb{R}^4$ with $6$ vertices, a genuinely non-constant $C^\infty$ (hence $C^2$) sizing
function $\mathcal{D}(x) = (1 + \|x\|^2)^{-1/2}$, and degree $k = 2$ ($N_p = 15$) unisolvent
simplicial Lagrange interpolation nodes, proving all hypotheses under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2412.02551».bipyramid4DPlusPoints`,
  `Papers.«arxiv-2412.02551».bipyramid4DMinusPoints`,
  `Papers.«arxiv-2412.02551».linearIndependent_bipyramid4DPlusPoints`,
  `Papers.«arxiv-2412.02551».linearIndependent_bipyramid4DMinusPoints`,
  `Papers.«arxiv-2412.02551».bipyramid4DPlus`,
  `Papers.«arxiv-2412.02551».bipyramid4DMinus`: upper and lower $4$-simplices of the regular
  tetrahedral bipyramid in $\mathbb{R}^4$.
* `Papers.«arxiv-2412.02551».bipyramid4DVertices`,
  `Papers.«arxiv-2412.02551».bipyramid4DDomain`,
  `Papers.«arxiv-2412.02551».bipyramid4DMesh`,
  `Papers.«arxiv-2412.02551».bipyramid4D_isEpsEtaNet`,
  `Papers.«arxiv-2412.02551».bipyramid4D_isPseudoManifoldMesh`,
  `Papers.«arxiv-2412.02551».bipyramid4D_isProtectedDelaunayMesh`,
  `Papers.«arxiv-2412.02551».bipyramid4D_isStandardDelaunayMesh`: $(4, 2)$-net, conforming
  pseudo-manifold, $(1/8)$-protected Delaunay, and standard Delaunay properties.
* `Papers.«arxiv-2412.02551».bipyramid4DSizing`,
  `Papers.«arxiv-2412.02551».bipyramid4DSizing_isSizingFunction`,
  `Papers.«arxiv-2412.02551».bipyramid4DSizing_satisfiesConstraint`,
  `Papers.«arxiv-2412.02551».exists_bipyramid4D_protected_delaunay_witness`: non-constant $C^2$
  sizing function and combined $4$-dimensional degree-$2$ ($N_p = 15$) witness theorem.

## Source correspondence

* `lipics-v2021-sample-article.tex` (`arXiv:2412.02551v1`):
  * Joint intended-domain non-vacuity witness in higher dimension $d = 4 > 2$ with two adjacent
    simplices, non-constant $C^2$ sizing function $\mathcal{D}$, and $k = 2$ ($N_p = 15$) nodes
    for Sections 2–4 and the protected-Delaunay and sizing remarks.
-/

public section

namespace Papers.arxiv_2412_02551

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Six Vertices and Two $4$-Simplices of the Regular Tetrahedral Bipyramid -/

/-- Vertices of the upper $4$-simplex $K_+$ in $\mathbb{R}^4$: regular base tetrahedron
$(1,1,1,0)$, $(1,-1,-1,0)$, $(-1,1,-1,0)$, $(-1,-1,1,0)$ together with upper apex $(0,0,0,2)$. -/
@[expose] def bipyramid4DPlusPoints : Fin 5 → EuclideanSpace ℝ (Fin 4)
  | 0 => WithLp.toLp 2 ![1, 1, 1, 0]
  | 1 => WithLp.toLp 2 ![1, -1, -1, 0]
  | 2 => WithLp.toLp 2 ![-1, 1, -1, 0]
  | 3 => WithLp.toLp 2 ![-1, -1, 1, 0]
  | 4 => WithLp.toLp 2 ![0, 0, 0, 2]

/-- Vertices of the lower $4$-simplex $K_-$ in $\mathbb{R}^4$: regular base tetrahedron
$(1,1,1,0)$, $(1,-1,-1,0)$, $(-1,1,-1,0)$, $(-1,-1,1,0)$ together with lower apex $(0,0,0,-2)$. -/
@[expose] def bipyramid4DMinusPoints : Fin 5 → EuclideanSpace ℝ (Fin 4)
  | 0 => WithLp.toLp 2 ![1, 1, 1, 0]
  | 1 => WithLp.toLp 2 ![1, -1, -1, 0]
  | 2 => WithLp.toLp 2 ![-1, 1, -1, 0]
  | 3 => WithLp.toLp 2 ![-1, -1, 1, 0]
  | 4 => WithLp.toLp 2 ![0, 0, 0, -2]

@[simp] theorem bipyramid4DPlusPoints_zero :
    bipyramid4DPlusPoints 0 = WithLp.toLp 2 ![1, 1, 1, 0] := rfl
@[simp] theorem bipyramid4DPlusPoints_one :
    bipyramid4DPlusPoints 1 = WithLp.toLp 2 ![1, -1, -1, 0] := rfl
@[simp] theorem bipyramid4DPlusPoints_two :
    bipyramid4DPlusPoints 2 = WithLp.toLp 2 ![-1, 1, -1, 0] := rfl
@[simp] theorem bipyramid4DPlusPoints_three :
    bipyramid4DPlusPoints 3 = WithLp.toLp 2 ![-1, -1, 1, 0] := rfl
@[simp] theorem bipyramid4DPlusPoints_four :
    bipyramid4DPlusPoints 4 = WithLp.toLp 2 ![0, 0, 0, 2] := rfl

@[simp] theorem bipyramid4DMinusPoints_zero :
    bipyramid4DMinusPoints 0 = WithLp.toLp 2 ![1, 1, 1, 0] := rfl
@[simp] theorem bipyramid4DMinusPoints_one :
    bipyramid4DMinusPoints 1 = WithLp.toLp 2 ![1, -1, -1, 0] := rfl
@[simp] theorem bipyramid4DMinusPoints_two :
    bipyramid4DMinusPoints 2 = WithLp.toLp 2 ![-1, 1, -1, 0] := rfl
@[simp] theorem bipyramid4DMinusPoints_three :
    bipyramid4DMinusPoints 3 = WithLp.toLp 2 ![-1, -1, 1, 0] := rfl
@[simp] theorem bipyramid4DMinusPoints_four :
    bipyramid4DMinusPoints 4 = WithLp.toLp 2 ![0, 0, 0, -2] := rfl

/-- Edge linear independence of `bipyramid4DPlusPoints`. -/
theorem linearIndependent_bipyramid4DPlusPoints :
    LinearIndependent ℝ
      (fun i : Fin 4 ↦ bipyramid4DPlusPoints i.succ - bipyramid4DPlusPoints 0) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hg
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hg
  have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) hg
  have hc3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hg
  simp only [Fin.sum_univ_four, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul, show (0 : Fin 4).succ = 1 from rfl, show (1 : Fin 4).succ = 2 from rfl,
    show (2 : Fin 4).succ = 3 from rfl, show (3 : Fin 4).succ = 4 from rfl,
    bipyramid4DPlusPoints_zero, bipyramid4DPlusPoints_one, bipyramid4DPlusPoints_two,
    bipyramid4DPlusPoints_three, bipyramid4DPlusPoints_four, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hc0 hc1 hc2 hc3
  fin_cases i
  · exact show g 0 = 0 by linarith
  · exact show g 1 = 0 by linarith
  · exact show g 2 = 0 by linarith
  · exact show g 3 = 0 by linarith

/-- Edge linear independence of `bipyramid4DMinusPoints`. -/
theorem linearIndependent_bipyramid4DMinusPoints :
    LinearIndependent ℝ
      (fun i : Fin 4 ↦ bipyramid4DMinusPoints i.succ - bipyramid4DMinusPoints 0) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hg
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hg
  have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) hg
  have hc3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hg
  simp only [Fin.sum_univ_four, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul, show (0 : Fin 4).succ = 1 from rfl, show (1 : Fin 4).succ = 2 from rfl,
    show (2 : Fin 4).succ = 3 from rfl, show (3 : Fin 4).succ = 4 from rfl,
    bipyramid4DMinusPoints_zero, bipyramid4DMinusPoints_one, bipyramid4DMinusPoints_two,
    bipyramid4DMinusPoints_three, bipyramid4DMinusPoints_four, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hc0 hc1 hc2 hc3
  fin_cases i
  · exact show g 0 = 0 by linarith
  · exact show g 1 = 0 by linarith
  · exact show g 2 = 0 by linarith
  · exact show g 3 = 0 by linarith

/-- Upper $4$-simplex $K_+$ of the regular tetrahedral bipyramid in $\mathbb{R}^4$. -/
noncomputable def bipyramid4DPlus : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4 :=
  Affine.Simplex.ofLinearIndependentSubZero
    bipyramid4DPlusPoints linearIndependent_bipyramid4DPlusPoints

/-- Lower $4$-simplex $K_-$ of the regular tetrahedral bipyramid in $\mathbb{R}^4$. -/
noncomputable def bipyramid4DMinus : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4 :=
  Affine.Simplex.ofLinearIndependentSubZero
    bipyramid4DMinusPoints linearIndependent_bipyramid4DMinusPoints

@[simp] theorem bipyramid4DPlus_points : bipyramid4DPlus.points = bipyramid4DPlusPoints :=
  Affine.Simplex.ofLinearIndependentSubZero_points
    bipyramid4DPlusPoints linearIndependent_bipyramid4DPlusPoints

@[simp] theorem bipyramid4DMinus_points : bipyramid4DMinus.points = bipyramid4DMinusPoints :=
  Affine.Simplex.ofLinearIndependentSubZero_points
    bipyramid4DMinusPoints linearIndependent_bipyramid4DMinusPoints

/-- The upper and lower $4$-simplices $K_+$ and $K_-$ are distinct. -/
theorem bipyramid4DPlus_ne_bipyramid4DMinus : bipyramid4DPlus ≠ bipyramid4DMinus := by
  intro h
  have h4 := congrArg (fun K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4 ↦ K.points 4 3) h
  simp at h4
  norm_num at h4

/-- Six-vertex finset $S = \{p_0, p_1, p_2, p_3, p_+, p_-\}$ of the $4$-dimensional bipyramid. -/
noncomputable def bipyramid4DVertices : Finset (EuclideanSpace ℝ (Fin 4)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 4))
  simplexVertexSet bipyramid4DPlus ∪ simplexVertexSet bipyramid4DMinus

/-- Membership characterization for `bipyramid4DVertices`. -/
@[simp, grind =]
theorem mem_bipyramid4DVertices_iff (v : EuclideanSpace ℝ (Fin 4)) :
    v ∈ bipyramid4DVertices ↔
      v = bipyramid4DPlusPoints 0 ∨ v = bipyramid4DPlusPoints 1 ∨
        v = bipyramid4DPlusPoints 2 ∨ v = bipyramid4DPlusPoints 3 ∨
        v = bipyramid4DPlusPoints 4 ∨ v = bipyramid4DMinusPoints 4 := by
  classical
  rw [bipyramid4DVertices]
  simp only [Finset.mem_union, mem_simplexVertexSet_iff, bipyramid4DPlus_points,
    bipyramid4DMinus_points, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (2 : Fin 4).succ = 3 from rfl,
    IsEmpty.exists_iff, or_false]
  constructor
  · rintro (h | h) <;> tauto
  · rintro (h | h | h | h | h | h)
    · exact Or.inl (Or.inl h.symm)
    · exact Or.inl (Or.inr (Or.inl h.symm))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h.symm)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h.symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.symm))))

/-- `bipyramid4DVertices` has cardinality $6$. -/
theorem card_bipyramid4DVertices : bipyramid4DVertices.card = 6 := by
  classical
  have h1 : bipyramid4DPlusPoints 4 ∉ simplexVertexSet bipyramid4DMinus := by
    rw [mem_simplexVertexSet_iff]
    rintro ⟨i, hi⟩
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hi
    fin_cases i <;> simp at h3
    norm_num at h3
  have h2 : simplexVertexSet bipyramid4DPlus ∪ simplexVertexSet bipyramid4DMinus =
      insert (bipyramid4DPlusPoints 4) (simplexVertexSet bipyramid4DMinus) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_insert, mem_simplexVertexSet_iff,
      bipyramid4DPlus_points, bipyramid4DMinus_points, Fin.exists_fin_succ, Fin.isValue,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 4).succ = 3 from rfl,
      IsEmpty.exists_iff, or_false]
    tauto
  rw [bipyramid4DVertices]
  convert congrArg Finset.card h2
  rw [Finset.card_insert_of_notMem h1, card_simplexVertexSet]

/-- Convex polyhedral domain $\Omega = \mathrm{conv}(S) \subseteq \mathbb{R}^4$ of the
$4$-dimensional bipyramid. -/
@[expose] noncomputable def bipyramid4DDomain : Set (EuclideanSpace ℝ (Fin 4)) :=
  convexHull ℝ (bipyramid4DVertices : Set (EuclideanSpace ℝ (Fin 4)))

/-- Definitional unfolding of `bipyramid4DDomain`. -/
theorem bipyramid4DDomain_def :
    bipyramid4DDomain = convexHull ℝ (bipyramid4DVertices : Set (EuclideanSpace ℝ (Fin 4))) := rfl

/-- Two-simplex triangulation $T = \{K_+, K_-\}$ of `bipyramid4DDomain`. -/
noncomputable def bipyramid4DMesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) :=
  let _ := Classical.decEq (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
  {bipyramid4DPlus, bipyramid4DMinus}

/-- Membership characterization for `bipyramid4DMesh`. -/
@[simp, grind =]
theorem mem_bipyramid4DMesh_iff (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) :
    K ∈ bipyramid4DMesh ↔ K = bipyramid4DPlus ∨ K = bipyramid4DMinus := by
  classical
  rw [bipyramid4DMesh]
  simp

/-- `bipyramid4DMesh` has cardinality $2$. -/
theorem card_bipyramid4DMesh : bipyramid4DMesh.card = 2 := by
  classical
  rw [bipyramid4DMesh]
  exact Finset.card_pair bipyramid4DPlus_ne_bipyramid4DMinus

/-! ### 2. $(4, 2)$-Net, Pseudo-Manifold, Protected Delaunay, and Standard Delaunay -/

private lemma norm_le_two_of_mem_bipyramid4DVertices {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ bipyramid4DVertices) : ‖v‖ ≤ 2 := by
  have hsq : ∑ m : Fin 4, ‖v m‖ ^ 2 ≤ 4 := by
    rw [mem_bipyramid4DVertices_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four] <;> norm_num
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩

private lemma two_le_dist_of_four_le_sum_sq {u v : EuclideanSpace ℝ (Fin 4)}
    (h : 4 ≤ ∑ m : Fin 4, (u m - v m) ^ 2) : 2 ≤ dist u v := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsq : ∑ m : Fin 4, ‖(u - v) m‖ ^ 2 = ∑ m : Fin 4, (u m - v m) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hsq]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- `bipyramid4DVertices` is a $(4, 2)$-net on `bipyramid4DDomain`. -/
theorem bipyramid4D_isEpsEtaNet :
    IsEpsEtaNet bipyramid4DVertices bipyramid4DDomain 4 2 := by
  refine ⟨by norm_num, by norm_num, subset_convexHull ℝ _, ?_, ?_⟩
  · intro x hx
    have hsub : bipyramid4DDomain ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 :=
      convexHull_min (fun v hv ↦ Metric.mem_closedBall.mpr
        (by simpa [dist_zero_right] using norm_le_two_of_mem_bipyramid4DVertices hv))
        (convex_closedBall 0 2)
    have hx_norm : ‖x‖ ≤ 2 := by
      simpa [dist_zero_right] using Metric.mem_closedBall.mp (hsub hx)
    have hp0_mem : bipyramid4DPlusPoints 0 ∈ bipyramid4DVertices := by simp
    have hp0_norm : ‖bipyramid4DPlusPoints 0‖ ≤ 2 :=
      norm_le_two_of_mem_bipyramid4DVertices hp0_mem
    refine ⟨bipyramid4DPlusPoints 0, hp0_mem, ?_⟩
    calc
      dist x (bipyramid4DPlusPoints 0) ≤ dist x 0 + dist 0 (bipyramid4DPlusPoints 0) :=
        dist_triangle _ _ _
      _ = ‖x‖ + ‖bipyramid4DPlusPoints 0‖ := by simp [dist_zero_right, dist_zero_left]
      _ ≤ 2 + 2 := add_le_add hx_norm hp0_norm
      _ = 4 := by norm_num
  · intro p hp q hq hpq
    rw [mem_bipyramid4DVertices_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact (hpq rfl).elim
      | exact two_le_dist_of_four_le_sum_sq (by simp [Fin.sum_univ_four]; norm_num)

private lemma fourth_coord_nonneg_of_mem_plus {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ bipyramid4DPlus.closedInterior) : 0 ≤ x 3 := by
  rw [← bipyramid4DPlus.closedSimplex_eq_closedInterior,
    bipyramid4DPlus.mem_closedSimplex_iff] at hx
  obtain ⟨w, hw0, -, rfl⟩ := hx
  have h4 := hw0 4
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_five]
  simp only [Fin.isValue, PiLp.smul_apply, bipyramid4DPlus_points,
    bipyramid4DPlusPoints_zero, bipyramid4DPlusPoints_one, bipyramid4DPlusPoints_two,
    bipyramid4DPlusPoints_three, bipyramid4DPlusPoints_four, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, mul_zero, zero_add]
  linarith

private lemma fourth_coord_nonpos_of_mem_minus {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ bipyramid4DMinus.closedInterior) : x 3 ≤ 0 := by
  rw [← bipyramid4DMinus.closedSimplex_eq_closedInterior,
    bipyramid4DMinus.mem_closedSimplex_iff] at hx
  obtain ⟨w, hw0, -, rfl⟩ := hx
  have h4 := hw0 4
  rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_five]
  simp only [Fin.isValue, PiLp.smul_apply, bipyramid4DMinus_points,
    bipyramid4DMinusPoints_zero, bipyramid4DMinusPoints_one, bipyramid4DMinusPoints_two,
    bipyramid4DMinusPoints_three, bipyramid4DMinusPoints_four, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, mul_zero, zero_add]
  linarith

private lemma fourth_coord_pos_of_mem_interior_plus {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ interior bipyramid4DPlus.closedInterior) : 0 < x 3 := by
  have hx_nonneg : 0 ≤ x 3 := fourth_coord_nonneg_of_mem_plus (interior_subset hx)
  by_contra hle
  have hx3 : x 3 = 0 := le_antisymm (not_lt.mp hle) hx_nonneg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let y : EuclideanSpace ℝ (Fin 4) := x - WithLp.toLp 2 ![0, 0, 0, r / 2]
  have hy_dist : dist y x < r := by
    rw [dist_eq_norm, show y - x = -WithLp.toLp 2 ![0, 0, 0, r / 2] by simp [y], norm_neg,
      EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add,
      Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_sq (by linarith)]
    linarith
  have hy_nonneg : 0 ≤ y 3 := fourth_coord_nonneg_of_mem_plus (interior_subset (hball hy_dist))
  have hy3 : y 3 = -r / 2 := by simp [y, hx3]; ring
  linarith

private lemma fourth_coord_neg_of_mem_interior_minus {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ interior bipyramid4DMinus.closedInterior) : x 3 < 0 := by
  have hx_nonpos : x 3 ≤ 0 := fourth_coord_nonpos_of_mem_minus (interior_subset hx)
  by_contra hge
  have hx3 : x 3 = 0 := le_antisymm hx_nonpos (not_lt.mp hge)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let y : EuclideanSpace ℝ (Fin 4) := x + WithLp.toLp 2 ![0, 0, 0, r / 2]
  have hy_dist : dist y x < r := by
    rw [dist_eq_norm, show y - x = WithLp.toLp 2 ![0, 0, 0, r / 2] by simp [y],
      EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add,
      Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_sq (by linarith)]
    linarith
  have hy_nonpos : y 3 ≤ 0 := fourth_coord_nonpos_of_mem_minus (interior_subset (hball hy_dist))
  have hy3 : y 3 = r / 2 := by simp [y, hx3]
  linarith

private lemma vertex_ne_of_coord {u v : EuclideanSpace ℝ (Fin 4)} (m : Fin 4) (hm : u m ≠ v m) :
    u ≠ v := fun h ↦ hm (congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x m) h)

private lemma mem_union_closedInterior_of_mem_domain {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ bipyramid4DDomain) :
    x ∈ bipyramid4DPlus.closedInterior ∨ x ∈ bipyramid4DMinus.closedInterior := by
  rw [bipyramid4DDomain_def, convexHull_eq] at hx
  obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hx
  let w0 : ℝ := ∑ i ∈ t with z i = bipyramid4DPlusPoints 0, w i
  let w1 : ℝ := ∑ i ∈ t with z i = bipyramid4DPlusPoints 1, w i
  let w2 : ℝ := ∑ i ∈ t with z i = bipyramid4DPlusPoints 2, w i
  let w3 : ℝ := ∑ i ∈ t with z i = bipyramid4DPlusPoints 3, w i
  let wp : ℝ := ∑ i ∈ t with z i = bipyramid4DPlusPoints 4, w i
  let wm : ℝ := ∑ i ∈ t with z i = bipyramid4DMinusPoints 4, w i
  have hw0_nn : 0 ≤ w0 := Finset.sum_nonneg fun i hi ↦ hw0 i (Finset.mem_filter.mp hi).1
  have hw1_nn : 0 ≤ w1 := Finset.sum_nonneg fun i hi ↦ hw0 i (Finset.mem_filter.mp hi).1
  have hw2_nn : 0 ≤ w2 := Finset.sum_nonneg fun i hi ↦ hw0 i (Finset.mem_filter.mp hi).1
  have hw3_nn : 0 ≤ w3 := Finset.sum_nonneg fun i hi ↦ hw0 i (Finset.mem_filter.mp hi).1
  have hwp_nn : 0 ≤ wp := Finset.sum_nonneg fun i hi ↦ hw0 i (Finset.mem_filter.mp hi).1
  have hwm_nn : 0 ≤ wm := Finset.sum_nonneg fun i hi ↦ hw0 i (Finset.mem_filter.mp hi).1
  have h01 : bipyramid4DPlusPoints 0 ≠ bipyramid4DPlusPoints 1 :=
    vertex_ne_of_coord 1 (by simp; norm_num)
  have h02 : bipyramid4DPlusPoints 0 ≠ bipyramid4DPlusPoints 2 :=
    vertex_ne_of_coord 0 (by simp; norm_num)
  have h03 : bipyramid4DPlusPoints 0 ≠ bipyramid4DPlusPoints 3 :=
    vertex_ne_of_coord 0 (by simp; norm_num)
  have h0p : bipyramid4DPlusPoints 0 ≠ bipyramid4DPlusPoints 4 :=
    vertex_ne_of_coord 0 (by simp)
  have h0m : bipyramid4DPlusPoints 0 ≠ bipyramid4DMinusPoints 4 :=
    vertex_ne_of_coord 0 (by simp)
  have h12 : bipyramid4DPlusPoints 1 ≠ bipyramid4DPlusPoints 2 :=
    vertex_ne_of_coord 0 (by simp; norm_num)
  have h13 : bipyramid4DPlusPoints 1 ≠ bipyramid4DPlusPoints 3 :=
    vertex_ne_of_coord 0 (by simp; norm_num)
  have h1p : bipyramid4DPlusPoints 1 ≠ bipyramid4DPlusPoints 4 :=
    vertex_ne_of_coord 0 (by simp)
  have h1m : bipyramid4DPlusPoints 1 ≠ bipyramid4DMinusPoints 4 :=
    vertex_ne_of_coord 0 (by simp)
  have h23 : bipyramid4DPlusPoints 2 ≠ bipyramid4DPlusPoints 3 :=
    vertex_ne_of_coord 1 (by simp; norm_num)
  have h2p : bipyramid4DPlusPoints 2 ≠ bipyramid4DPlusPoints 4 :=
    vertex_ne_of_coord 1 (by simp)
  have h2m : bipyramid4DPlusPoints 2 ≠ bipyramid4DMinusPoints 4 :=
    vertex_ne_of_coord 1 (by simp)
  have h3p : bipyramid4DPlusPoints 3 ≠ bipyramid4DPlusPoints 4 :=
    vertex_ne_of_coord 2 (by simp)
  have h3m : bipyramid4DPlusPoints 3 ≠ bipyramid4DMinusPoints 4 :=
    vertex_ne_of_coord 2 (by simp)
  have hpm : bipyramid4DPlusPoints 4 ≠ bipyramid4DMinusPoints 4 :=
    vertex_ne_of_coord 3 (by simp; norm_num)
  have hdecomp : ∀ (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      ∑ i ∈ t, w i • f (z i) =
        w0 • f (bipyramid4DPlusPoints 0) + w1 • f (bipyramid4DPlusPoints 1) +
          w2 • f (bipyramid4DPlusPoints 2) + w3 • f (bipyramid4DPlusPoints 3) +
          wp • f (bipyramid4DPlusPoints 4) + wm • f (bipyramid4DMinusPoints 4) := by
    intro f
    have hsplit : ∀ i ∈ t, w i • f (z i) =
        (if z i = bipyramid4DPlusPoints 0 then w i • f (bipyramid4DPlusPoints 0) else 0) +
        (if z i = bipyramid4DPlusPoints 1 then w i • f (bipyramid4DPlusPoints 1) else 0) +
        (if z i = bipyramid4DPlusPoints 2 then w i • f (bipyramid4DPlusPoints 2) else 0) +
        (if z i = bipyramid4DPlusPoints 3 then w i • f (bipyramid4DPlusPoints 3) else 0) +
        (if z i = bipyramid4DPlusPoints 4 then w i • f (bipyramid4DPlusPoints 4) else 0) +
        (if z i = bipyramid4DMinusPoints 4 then w i • f (bipyramid4DMinusPoints 4) else 0) := by
      intro i hi
      have hzi := (mem_bipyramid4DVertices_iff (z i)).mp (hz i hi)
      rcases hzi with h | h | h | h | h | h
      · rw [h]
        simp only [↓reduceIte, ite_eq_right h01, ite_eq_right h02, ite_eq_right h03,
          ite_eq_right h0p, ite_eq_right h0m, add_zero]
      · rw [h]
        simp only [↓reduceIte, ite_eq_right h01.symm, ite_eq_right h12, ite_eq_right h13,
          ite_eq_right h1p, ite_eq_right h1m, zero_add, add_zero]
      · rw [h]
        simp only [↓reduceIte, ite_eq_right h02.symm, ite_eq_right h12.symm, ite_eq_right h23,
          ite_eq_right h2p, ite_eq_right h2m, zero_add, add_zero]
      · rw [h]
        simp only [↓reduceIte, ite_eq_right h03.symm, ite_eq_right h13.symm,
          ite_eq_right h23.symm, ite_eq_right h3p, ite_eq_right h3m, zero_add, add_zero]
      · rw [h]
        simp only [↓reduceIte, ite_eq_right h0p.symm, ite_eq_right h1p.symm,
          ite_eq_right h2p.symm, ite_eq_right h3p.symm, ite_eq_right hpm, zero_add, add_zero]
      · rw [h]
        simp only [↓reduceIte, ite_eq_right h0m.symm, ite_eq_right h1m.symm,
          ite_eq_right h2m.symm, ite_eq_right h3m.symm, ite_eq_right hpm.symm, zero_add]
    rw [Finset.sum_congr rfl hsplit]
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_smul,
      w0, w1, w2, w3, wp, wm]
  have hsum_w : w0 + w1 + w2 + w3 + wp + wm = 1 := by
    let e0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) (hdecomp (fun _ ↦ e0))
    rw [← Finset.sum_smul, hw1, one_smul] at h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0, Matrix.cons_val_zero,
      mul_one] at h
    linarith
  have hcenter : t.centerMass w z =
      w0 • bipyramid4DPlusPoints 0 + w1 • bipyramid4DPlusPoints 1 +
        w2 • bipyramid4DPlusPoints 2 + w3 • bipyramid4DPlusPoints 3 +
        wp • bipyramid4DPlusPoints 4 + wm • bipyramid4DMinusPoints 4 := by
    rw [Finset.centerMass_eq_of_sum_1 t z hw1]
    exact hdecomp id
  rw [hcenter]
  rcases le_or_gt wm wp with hle | hlt
  · left
    rw [← bipyramid4DPlus.closedSimplex_eq_closedInterior, bipyramid4DPlus.mem_closedSimplex_iff]
    refine ⟨![w0 + wm / 2, w1 + wm / 2, w2 + wm / 2, w3 + wm / 2, wp - wm],
      fun i ↦ by fin_cases i <;> simp <;> linarith,
      by simp [Fin.sum_univ_five]; linarith, ?_⟩
    ext m
    rw [Fin.sum_univ_five]
    fin_cases m <;> simp [bipyramid4DPlus_points] <;> linarith
  · right
    rw [← bipyramid4DMinus.closedSimplex_eq_closedInterior, bipyramid4DMinus.mem_closedSimplex_iff]
    refine ⟨![w0 + wp / 2, w1 + wp / 2, w2 + wp / 2, w3 + wp / 2, wm - wp],
      fun i ↦ by fin_cases i <;> simp <;> linarith,
      by simp [Fin.sum_univ_five]; linarith, ?_⟩
    ext m
    rw [Fin.sum_univ_five]
    fin_cases m <;> simp [bipyramid4DMinus_points] <;> linarith

private lemma closedInterior_inter_eq_base :
    bipyramid4DPlus.closedInterior ∩ bipyramid4DMinus.closedInterior =
      convexHull ℝ
        ((let _ := Classical.decEq (EuclideanSpace ℝ (Fin 4))
          (simplexVertexSet bipyramid4DPlus ∩ simplexVertexSet bipyramid4DMinus :
            Finset (EuclideanSpace ℝ (Fin 4)))) :
          Set (EuclideanSpace ℝ (Fin 4))) := by
  apply Subset.antisymm
  · intro x ⟨hxp, hxm⟩
    have hx3 : x 3 = 0 :=
      le_antisymm (fourth_coord_nonpos_of_mem_minus hxm) (fourth_coord_nonneg_of_mem_plus hxp)
    rw [← bipyramid4DPlus.closedSimplex_eq_closedInterior,
      bipyramid4DPlus.mem_closedSimplex_iff] at hxp
    obtain ⟨w, hw0, hw1, rfl⟩ := hxp
    have hw4 : w 4 = 0 := by
      have h3 := hx3
      rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_five] at h3
      simp only [Fin.isValue, PiLp.smul_apply, bipyramid4DPlus_points,
        bipyramid4DPlusPoints_zero, bipyramid4DPlusPoints_one, bipyramid4DPlusPoints_two,
        bipyramid4DPlusPoints_three, bipyramid4DPlusPoints_four, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, mul_zero, zero_add] at h3
      linarith
    have hw_sum4 : w 0 + w 1 + w 2 + w 3 = 1 := by
      rw [Fin.sum_univ_five] at hw1
      linarith
    rw [convexHull_eq]
    refine ⟨Fin 4, Finset.univ, fun i ↦ w i.castSucc, fun i ↦ bipyramid4DPlusPoints i.castSucc,
      fun i _ ↦ hw0 i.castSucc, by simp [Fin.sum_univ_four, hw_sum4], fun i _ ↦ ?_, ?_⟩
    · rw [Finset.mem_coe, @Finset.mem_inter _ (Classical.decEq _),
        mem_simplexVertexSet_iff, mem_simplexVertexSet_iff]
      refine ⟨⟨i.castSucc, by rw [bipyramid4DPlus_points]⟩, ⟨i.castSucc, ?_⟩⟩
      rw [bipyramid4DMinus_points]
      fin_cases i <;> rfl
    · rw [Finset.centerMass_eq_of_sum_1 _ _ (by simp [Fin.sum_univ_four, hw_sum4]),
        Fin.sum_univ_four, Fin.sum_univ_five]
      simp [hw4]
  · refine subset_inter ?_ ?_
    · rw [← bipyramid4DPlus.closedSimplex_eq_closedInterior, bipyramid4DPlus.closedSimplex_def,
        ← coe_simplexVertexSet]
      refine convexHull_mono fun v hv ↦ ?_
      have hv' : v ∈ simplexVertexSet bipyramid4DPlus ∩ simplexVertexSet bipyramid4DMinus := by
        convert Finset.mem_coe.mp hv
      exact Finset.mem_coe.mpr (Finset.mem_inter.mp hv').1
    · rw [← bipyramid4DMinus.closedSimplex_eq_closedInterior, bipyramid4DMinus.closedSimplex_def,
        ← coe_simplexVertexSet]
      refine convexHull_mono fun v hv ↦ ?_
      have hv' : v ∈ simplexVertexSet bipyramid4DPlus ∩ simplexVertexSet bipyramid4DMinus := by
        convert Finset.mem_coe.mp hv
      exact Finset.mem_coe.mpr (Finset.mem_inter.mp hv').2

private lemma facet_sub_plus_iff (s : Fin 5) (K' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
    (hK' : K' ∈ bipyramid4DMesh) :
    simplexFacetVertexSet bipyramid4DPlus s ⊆ simplexVertexSet K' ↔
      K' = bipyramid4DPlus ∨ (s = 4 ∧ K' = bipyramid4DMinus) := by
  rw [mem_bipyramid4DMesh_iff] at hK'
  rcases hK' with rfl | rfl
  · exact iff_of_true (simplexFacetVertexSet_subset _ _) (Or.inl rfl)
  · constructor
    · intro hsub
      have hs4 : s = 4 := by
        by_contra hne
        have hp4 : bipyramid4DPlus.points 4 ∈ simplexFacetVertexSet bipyramid4DPlus s :=
          mem_simplexFacetVertexSet_iff.mpr ⟨4, Ne.symm hne, rfl⟩
        obtain ⟨i, hi⟩ := mem_simplexVertexSet_iff.mp (hsub hp4)
        have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hi
        fin_cases i <;> simp at h3
        norm_num at h3
      exact Or.inr ⟨hs4, rfl⟩
    · rintro (h | ⟨rfl, -⟩)
      · exact (bipyramid4DPlus_ne_bipyramid4DMinus h.symm).elim
      · intro v hv
        obtain ⟨i, hi4, rfl⟩ := mem_simplexFacetVertexSet_iff.mp hv
        rw [mem_simplexVertexSet_iff]
        refine ⟨i, ?_⟩
        fin_cases i <;> simp_all

private lemma facet_sub_minus_iff (s : Fin 5) (K' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
    (hK' : K' ∈ bipyramid4DMesh) :
    simplexFacetVertexSet bipyramid4DMinus s ⊆ simplexVertexSet K' ↔
      K' = bipyramid4DMinus ∨ (s = 4 ∧ K' = bipyramid4DPlus) := by
  rw [mem_bipyramid4DMesh_iff] at hK'
  rcases hK' with rfl | rfl
  · constructor
    · intro hsub
      have hs4 : s = 4 := by
        by_contra hne
        have hp4 : bipyramid4DMinus.points 4 ∈ simplexFacetVertexSet bipyramid4DMinus s :=
          mem_simplexFacetVertexSet_iff.mpr ⟨4, Ne.symm hne, rfl⟩
        obtain ⟨i, hi⟩ := mem_simplexVertexSet_iff.mp (hsub hp4)
        have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hi
        fin_cases i <;> simp at h3
        norm_num at h3
      exact Or.inr ⟨hs4, rfl⟩
    · rintro (h | ⟨rfl, -⟩)
      · exact (bipyramid4DPlus_ne_bipyramid4DMinus h).elim
      · intro v hv
        obtain ⟨i, hi4, rfl⟩ := mem_simplexFacetVertexSet_iff.mp hv
        rw [mem_simplexVertexSet_iff]
        refine ⟨i, ?_⟩
        fin_cases i <;> simp_all
  · exact iff_of_true (simplexFacetVertexSet_subset _ _) (Or.inl rfl)

/-- `bipyramid4DMesh` is a conforming pseudo-manifold triangulation of `bipyramid4DDomain`. -/
theorem bipyramid4D_isPseudoManifoldMesh :
    IsPseudoManifoldMesh bipyramid4DVertices bipyramid4DDomain bipyramid4DMesh := by
  refine ⟨⟨bipyramid4DPlus, by simp⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · classical
    rw [bipyramid4DMesh, bipyramid4DVertices]
    simp [Finset.biUnion_insert]
  · refine Subset.antisymm ?_ fun x hx ↦ ?_
    · refine iUnion₂_subset fun K hK ↦ ?_
      rw [← K.closedSimplex_eq_closedInterior, K.closedSimplex_def, ← coe_simplexVertexSet,
        bipyramid4DDomain_def]
      refine convexHull_mono fun v hv ↦ ?_
      rw [mem_bipyramid4DMesh_iff] at hK
      rcases hK with rfl | rfl
      · rw [Finset.mem_coe, bipyramid4DVertices, @Finset.mem_union _ (Classical.decEq _)]
        exact Or.inl (Finset.mem_coe.mp hv)
      · rw [Finset.mem_coe, bipyramid4DVertices, @Finset.mem_union _ (Classical.decEq _)]
        exact Or.inr (Finset.mem_coe.mp hv)
    · rcases mem_union_closedInterior_of_mem_domain hx with hxp | hxm
      · exact mem_iUnion₂.mpr ⟨bipyramid4DPlus, by simp, hxp⟩
      · exact mem_iUnion₂.mpr ⟨bipyramid4DMinus, by simp, hxm⟩
  · intro K₁ h₁ K₂ h₂ hne
    rw [Finset.mem_coe, mem_bipyramid4DMesh_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact (hne rfl).elim
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦
        (fourth_coord_pos_of_mem_interior_plus hx1).not_gt
          (fourth_coord_neg_of_mem_interior_minus hx2)
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦
        (fourth_coord_pos_of_mem_interior_plus hx2).not_gt
          (fourth_coord_neg_of_mem_interior_minus hx1)
    · exact (hne rfl).elim
  · intro K₁ h₁ K₂ h₂
    rw [mem_bipyramid4DMesh_iff] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · rw [inter_self]
      have hset : ((let _ := Classical.decEq (EuclideanSpace ℝ (Fin 4))
          (simplexVertexSet bipyramid4DPlus ∩ simplexVertexSet bipyramid4DPlus :
            Finset (EuclideanSpace ℝ (Fin 4)))) : Set (EuclideanSpace ℝ (Fin 4))) =
          (simplexVertexSet bipyramid4DPlus : Set (EuclideanSpace ℝ (Fin 4))) := by
        ext v; simp only [Finset.mem_coe, Finset.mem_inter, and_self]
      rw [hset, coe_simplexVertexSet, ← bipyramid4DPlus.closedSimplex_def,
        bipyramid4DPlus.closedSimplex_eq_closedInterior]
    · exact closedInterior_inter_eq_base
    · rw [inter_comm]
      have hcomm : ((let _ := Classical.decEq (EuclideanSpace ℝ (Fin 4))
          (simplexVertexSet bipyramid4DMinus ∩ simplexVertexSet bipyramid4DPlus :
            Finset (EuclideanSpace ℝ (Fin 4)))) : Set (EuclideanSpace ℝ (Fin 4))) =
          ((let _ := Classical.decEq (EuclideanSpace ℝ (Fin 4))
            (simplexVertexSet bipyramid4DPlus ∩ simplexVertexSet bipyramid4DMinus :
              Finset (EuclideanSpace ℝ (Fin 4)))) : Set (EuclideanSpace ℝ (Fin 4))) := by
        ext v; simp only [Finset.mem_coe, Finset.mem_inter, and_comm]
      rw [hcomm]
      exact closedInterior_inter_eq_base
    · rw [inter_self]
      have hset : ((let _ := Classical.decEq (EuclideanSpace ℝ (Fin 4))
          (simplexVertexSet bipyramid4DMinus ∩ simplexVertexSet bipyramid4DMinus :
            Finset (EuclideanSpace ℝ (Fin 4)))) : Set (EuclideanSpace ℝ (Fin 4))) =
          (simplexVertexSet bipyramid4DMinus : Set (EuclideanSpace ℝ (Fin 4))) := by
        ext v; simp only [Finset.mem_coe, Finset.mem_inter, and_self]
      rw [hset, coe_simplexVertexSet, ← bipyramid4DMinus.closedSimplex_def,
        bipyramid4DMinus.closedSimplex_eq_closedInterior]
  · intro K hK s
    rw [mem_bipyramid4DMesh_iff] at hK
    rcases hK with rfl | rfl
    · by_cases hs4 : s = 4
      · right
        have hfilt :
            (let _ := Classical.decPred
              (fun K' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4 ↦
                simplexFacetVertexSet bipyramid4DPlus s ⊆ simplexVertexSet K')
            bipyramid4DMesh.filter (fun K' ↦
              simplexFacetVertexSet bipyramid4DPlus s ⊆ simplexVertexSet K')) =
            bipyramid4DMesh := by
          ext K'
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hK'
          rcases (mem_bipyramid4DMesh_iff K').mp hK' with rfl | rfl
          · exact simplexFacetVertexSet_subset _ _
          · exact (facet_sub_plus_iff s bipyramid4DMinus hK').mpr (Or.inr ⟨hs4, rfl⟩)
        exact (congrArg Finset.card hfilt).trans card_bipyramid4DMesh
      · left
        have hfilt :
            (let _ := Classical.decPred
              (fun K' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4 ↦
                simplexFacetVertexSet bipyramid4DPlus s ⊆ simplexVertexSet K')
            bipyramid4DMesh.filter (fun K' ↦
              simplexFacetVertexSet bipyramid4DPlus s ⊆ simplexVertexSet K')) =
            {bipyramid4DPlus} := by
          ext K'
          simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨hK', hsub⟩ ↦ ?_, fun h ↦ ⟨h ▸ by simp, h ▸ simplexFacetVertexSet_subset _ _⟩⟩
          rcases (facet_sub_plus_iff s K' hK').mp hsub with rfl | ⟨h4, -⟩
          · rfl
          · exact (hs4 h4).elim
        exact (congrArg Finset.card hfilt).trans (Finset.card_singleton _)
    · by_cases hs4 : s = 4
      · right
        have hfilt :
            (let _ := Classical.decPred
              (fun K' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4 ↦
                simplexFacetVertexSet bipyramid4DMinus s ⊆ simplexVertexSet K')
            bipyramid4DMesh.filter (fun K' ↦
              simplexFacetVertexSet bipyramid4DMinus s ⊆ simplexVertexSet K')) =
            bipyramid4DMesh := by
          ext K'
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hK'
          rcases (mem_bipyramid4DMesh_iff K').mp hK' with rfl | rfl
          · exact (facet_sub_minus_iff s bipyramid4DPlus hK').mpr (Or.inr ⟨hs4, rfl⟩)
          · exact simplexFacetVertexSet_subset _ _
        exact (congrArg Finset.card hfilt).trans card_bipyramid4DMesh
      · left
        have hfilt :
            (let _ := Classical.decPred
              (fun K' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4 ↦
                simplexFacetVertexSet bipyramid4DMinus s ⊆ simplexVertexSet K')
            bipyramid4DMesh.filter (fun K' ↦
              simplexFacetVertexSet bipyramid4DMinus s ⊆ simplexVertexSet K')) =
            {bipyramid4DMinus} := by
          ext K'
          simp only [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨hK', hsub⟩ ↦ ?_, fun h ↦ ⟨h ▸ by simp, h ▸ simplexFacetVertexSet_subset _ _⟩⟩
          rcases (facet_sub_minus_iff s K' hK').mp hsub with rfl | ⟨h4, -⟩
          · rfl
          · exact (hs4 h4).elim
        exact (congrArg Finset.card hfilt).trans (Finset.card_singleton _)
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let v₀ : bipyramid4DMesh := ⟨bipyramid4DPlus, by simp⟩
    refine ⟨v₀, fun v ↦ ?_⟩
    rcases (mem_bipyramid4DMesh_iff v.1).mp v.2 with hv | hv
    · have : v = v₀ := Subtype.ext hv
      rw [this]
    · refine SimpleGraph.Adj.reachable ?_
      refine ⟨fun h ↦ bipyramid4DPlus_ne_bipyramid4DMinus ((congrArg Subtype.val h).trans hv),
        4, 4, ?_⟩
      ext w
      simp only [v₀, hv, mem_simplexFacetVertexSet_iff, bipyramid4DPlus_points,
        bipyramid4DMinus_points]
      constructor <;> rintro ⟨i, hi4, rfl⟩ <;> refine ⟨i, hi4, ?_⟩ <;> fin_cases i <;> simp_all

/-! ### 3. $(1/8)$-Protected Delaunay and Standard Delaunay Properties -/

private def reflectFourth (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0, x 1, x 2, -x 3]

private lemma reflectFourth_involutive (x : EuclideanSpace ℝ (Fin 4)) :
    reflectFourth (reflectFourth x) = x := by
  ext m
  fin_cases m <;> simp [reflectFourth]

private lemma dist_reflectFourth (x y : EuclideanSpace ℝ (Fin 4)) :
    dist (reflectFourth x) (reflectFourth y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [reflectFourth, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  congr 1
  ring

private lemma reflectFourth_mem_vertices_of_mem {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ bipyramid4DVertices) : reflectFourth v ∈ bipyramid4DVertices := by
  rw [mem_bipyramid4DVertices_iff] at hv ⊢
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · left; ext m; fin_cases m <;> simp [reflectFourth]
  · right; left; ext m; fin_cases m <;> simp [reflectFourth]
  · right; right; left; ext m; fin_cases m <;> simp [reflectFourth]
  · right; right; right; left; ext m; fin_cases m <;> simp [reflectFourth]
  · right; right; right; right; right; ext m; fin_cases m <;> simp [reflectFourth]
  · right; right; right; right; left; ext m; fin_cases m <;> simp [reflectFourth]

private lemma reflectFourth_mem_vertices_iff (v : EuclideanSpace ℝ (Fin 4)) :
    reflectFourth v ∈ bipyramid4DVertices ↔ v ∈ bipyramid4DVertices :=
  ⟨fun h ↦ reflectFourth_involutive v ▸ reflectFourth_mem_vertices_of_mem h,
    reflectFourth_mem_vertices_of_mem⟩

private lemma reflectFourth_mem_domain {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ bipyramid4DDomain) : reflectFourth x ∈ bipyramid4DDomain := by
  rw [bipyramid4DDomain_def, convexHull_eq] at hx ⊢
  obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hx
  refine ⟨ι, t, w, fun i ↦ reflectFourth (z i), hw0, hw1,
    fun i hi ↦ reflectFourth_mem_vertices_of_mem (hz i hi), ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1, Finset.centerMass_eq_of_sum_1 _ _ hw1]
  ext m
  fin_cases m <;>
    simp [reflectFourth, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_neg_distrib]

private lemma reflectFourth_plus_points (i : Fin 5) :
    reflectFourth (bipyramid4DPlus.points i) = bipyramid4DMinus.points i := by
  fin_cases i <;> ext m <;> fin_cases m <;> simp [reflectFourth]

private lemma isProtectedFace_reflectFourth {σ : Finset (EuclideanSpace ℝ (Fin 4))} {δ : ℝ}
    (h : IsProtectedFace bipyramid4DVertices bipyramid4DDomain δ σ) :
    IsProtectedFace bipyramid4DVertices bipyramid4DDomain δ
      (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 4)); σ.image reflectFourth) := by
  obtain ⟨z, hz, R, hR, hon, hout⟩ := h
  refine ⟨reflectFourth z, reflectFourth_mem_domain hz, R, hR, fun v hv ↦ ?_, fun q hq hnot ↦ ?_⟩
  · rw [@Finset.mem_image _ _ (Classical.decEq _)] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [dist_reflectFourth]
    exact hon u hu
  · have hq' : reflectFourth q ∈ bipyramid4DVertices :=
      (reflectFourth_mem_vertices_iff q).mpr hq
    have hnot' : reflectFourth q ∉ σ := fun hmem ↦ hnot (by
      rw [@Finset.mem_image _ _ (Classical.decEq _)]
      exact ⟨reflectFourth q, hmem, reflectFourth_involutive q⟩)
    rw [← dist_reflectFourth q (reflectFourth z), reflectFourth_involutive]
    exact hout _ hq' hnot'

private lemma image_reflectFourth_simplexVertexSet_plus :
    (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 4))
     (simplexVertexSet bipyramid4DPlus).image reflectFourth) =
      simplexVertexSet bipyramid4DMinus := by
  ext v
  rw [@Finset.mem_image _ _ (Classical.decEq _)]
  simp only [mem_simplexVertexSet_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (reflectFourth_plus_points i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨bipyramid4DPlus.points i, ⟨i, rfl⟩, reflectFourth_plus_points i⟩

private lemma image_reflectFourth_simplexFacetVertexSet_plus (s : Fin 5) :
    (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 4))
     (simplexFacetVertexSet bipyramid4DPlus s).image reflectFourth) =
      simplexFacetVertexSet bipyramid4DMinus s := by
  ext v
  rw [@Finset.mem_image _ _ (Classical.decEq _)]
  simp only [mem_simplexFacetVertexSet_iff]
  constructor
  · rintro ⟨_, ⟨i, his, rfl⟩, rfl⟩
    exact ⟨i, his, (reflectFourth_plus_points i).symm⟩
  · rintro ⟨i, his, rfl⟩
    exact ⟨bipyramid4DPlus.points i, ⟨i, his, rfl⟩, reflectFourth_plus_points i⟩

private lemma bipyramid4DPlus_full_protected :
    IsProtectedFace bipyramid4DVertices bipyramid4DDomain (1 / 8 : ℝ)
      (simplexVertexSet bipyramid4DPlus) := by
  let z : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 0, (1 / 4 : ℝ)]
  have hz_int : z ∈ bipyramid4DPlus.closedInterior := by
    rw [← bipyramid4DPlus.closedSimplex_eq_closedInterior, bipyramid4DPlus.mem_closedSimplex_iff]
    refine ⟨![(7 / 32 : ℝ), 7 / 32, 7 / 32, 7 / 32, 1 / 8],
      fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_five]; norm_num, ?_⟩
    ext m
    rw [Fin.sum_univ_five]
    fin_cases m <;> simp [z]
    norm_num
  have hz_dom : z ∈ bipyramid4DDomain :=
    bipyramid4D_isPseudoManifoldMesh.closedInterior_subset_domain (by simp) hz_int
  refine ⟨z, hz_dom, 7 / 4, by norm_num, fun v hv ↦ ?_, fun q hq hnot ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := mem_simplexVertexSet_iff.mp hv
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    fin_cases i
    · have h : ∑ m : Fin 4, ‖(bipyramid4DPlus.points 0 - z) m‖ ^ 2 = (7 / 4 : ℝ) ^ 2 := by
        simp [Fin.sum_univ_four, z]; norm_num
      exact (congrArg Real.sqrt h).trans (Real.sqrt_sq (by norm_num))
    · have h : ∑ m : Fin 4, ‖(bipyramid4DPlus.points 1 - z) m‖ ^ 2 = (7 / 4 : ℝ) ^ 2 := by
        simp [Fin.sum_univ_four, z]; norm_num
      exact (congrArg Real.sqrt h).trans (Real.sqrt_sq (by norm_num))
    · have h : ∑ m : Fin 4, ‖(bipyramid4DPlus.points 2 - z) m‖ ^ 2 = (7 / 4 : ℝ) ^ 2 := by
        simp [Fin.sum_univ_four, z]; norm_num
      exact (congrArg Real.sqrt h).trans (Real.sqrt_sq (by norm_num))
    · have h : ∑ m : Fin 4, ‖(bipyramid4DPlus.points 3 - z) m‖ ^ 2 = (7 / 4 : ℝ) ^ 2 := by
        simp [Fin.sum_univ_four, z]; norm_num
      exact (congrArg Real.sqrt h).trans (Real.sqrt_sq (by norm_num))
    · have h : ∑ m : Fin 4, ‖(bipyramid4DPlus.points 4 - z) m‖ ^ 2 = (7 / 4 : ℝ) ^ 2 := by
        simp [Fin.sum_univ_four, z]; norm_num
      exact (congrArg Real.sqrt h).trans (Real.sqrt_sq (by norm_num))
  · have hq_eq : q = bipyramid4DMinusPoints 4 := by
      rw [mem_bipyramid4DVertices_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hnot (mem_simplexVertexSet_iff.mpr ⟨0, by simp⟩)).elim
      · exact (hnot (mem_simplexVertexSet_iff.mpr ⟨1, by simp⟩)).elim
      · exact (hnot (mem_simplexVertexSet_iff.mpr ⟨2, by simp⟩)).elim
      · exact (hnot (mem_simplexVertexSet_iff.mpr ⟨3, by simp⟩)).elim
      · exact (hnot (mem_simplexVertexSet_iff.mpr ⟨4, by simp⟩)).elim
      · rfl
    rw [hq_eq, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp only [Fin.isValue, PiLp.sub_apply, bipyramid4DMinusPoints_four, z,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, zero_add, Real.norm_eq_abs, sq_abs]
    rw [show (-2 - (1 / 4 : ℝ)) ^ 2 = (9 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

private lemma bipyramid4DPlus_base_facet_protected :
    IsProtectedFace bipyramid4DVertices bipyramid4DDomain (1 / 8 : ℝ)
      (simplexFacetVertexSet bipyramid4DPlus 4) := by
  let z : EuclideanSpace ℝ (Fin 4) := 0
  have hz_int : z ∈ bipyramid4DPlus.closedInterior := by
    rw [← bipyramid4DPlus.closedSimplex_eq_closedInterior, bipyramid4DPlus.mem_closedSimplex_iff]
    refine ⟨![(1 / 4 : ℝ), 1 / 4, 1 / 4, 1 / 4, 0],
      fun i ↦ by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_five]; norm_num, ?_⟩
    ext m
    rw [Fin.sum_univ_five]
    fin_cases m <;> simp [z]
  have hz_dom : z ∈ bipyramid4DDomain :=
    bipyramid4D_isPseudoManifoldMesh.closedInterior_subset_domain (by simp) hz_int
  have hsqrt3_le : Real.sqrt 3 ≤ 15 / 8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨z, hz_dom, Real.sqrt 3, Real.sqrt_nonneg 3, fun v hv ↦ ?_, fun q hq hnot ↦ ?_⟩
  · obtain ⟨i, hi4, rfl⟩ := mem_simplexFacetVertexSet_iff.mp hv
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    fin_cases i
    · simp [z]; norm_num
    · simp [z]; norm_num
    · simp [z]; norm_num
    · simp [z]; norm_num
    · exact (hi4 rfl).elim
  · rw [mem_bipyramid4DVertices_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hnot (mem_simplexFacetVertexSet_iff.mpr ⟨0, by decide, by simp⟩)).elim
    · exact (hnot (mem_simplexFacetVertexSet_iff.mpr ⟨1, by decide, by simp⟩)).elim
    · exact (hnot (mem_simplexFacetVertexSet_iff.mpr ⟨2, by decide, by simp⟩)).elim
    · exact (hnot (mem_simplexFacetVertexSet_iff.mpr ⟨3, by decide, by simp⟩)).elim
    · rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
      simp [z]; norm_num; linarith
    · rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
      simp [z]; norm_num; linarith

private lemma bipyramid4DPlus_side_facet_protected (s : Fin 5) (hs4 : s ≠ 4) :
    IsProtectedFace bipyramid4DVertices bipyramid4DDomain (1 / 8 : ℝ)
      (simplexFacetVertexSet bipyramid4DPlus s) := by
  let z : EuclideanSpace ℝ (Fin 4) :=
    -(7 / 26 : ℝ) • bipyramid4DPlus.points s + (5 / 26 : ℝ) • bipyramid4DPlus.points 4
  have hz_int : z ∈ bipyramid4DPlus.closedInterior := by
    rw [← bipyramid4DPlus.closedSimplex_eq_closedInterior, bipyramid4DPlus.mem_closedSimplex_iff]
    let w : Fin 5 → ℝ := fun i ↦ if i = s then 0 else if i = 4 then 5 / 26 else 7 / 26
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i
      fin_cases s <;> fin_cases i <;> simp [w] <;> norm_num
    · fin_cases s
      · simp [w, Fin.sum_univ_five]; norm_num
      · simp [w, Fin.sum_univ_five]; norm_num
      · simp [w, Fin.sum_univ_five]; norm_num
      · simp [w, Fin.sum_univ_five]; norm_num
      · exact (hs4 rfl).elim
    · fin_cases s
      · ext m; fin_cases m <;> simp [w, z, Fin.sum_univ_five]
      · ext m; fin_cases m <;> simp [w, z, Fin.sum_univ_five]
      · ext m; fin_cases m <;> simp [w, z, Fin.sum_univ_five]
      · ext m; fin_cases m <;> simp [w, z, Fin.sum_univ_five]
      · exact (hs4 rfl).elim
  have hz_dom : z ∈ bipyramid4DDomain :=
    bipyramid4D_isPseudoManifoldMesh.closedInterior_subset_domain (by simp) hz_int
  have hR_le_two : Real.sqrt (1911 / 676 : ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h17_le_s : (17 / 8 : ℝ) ≤ Real.sqrt (3367 / 676 : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have h17_le_m : (17 / 8 : ℝ) ≤ Real.sqrt (3991 / 676 : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨z, hz_dom, Real.sqrt (1911 / 676 : ℝ), Real.sqrt_nonneg _, fun v hv ↦ ?_,
    fun q hq hnot ↦ ?_⟩
  · obtain ⟨i, his, rfl⟩ := mem_simplexFacetVertexSet_iff.mp hv
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ m : Fin 4, ‖(bipyramid4DPlus.points i - z) m‖ ^ 2 =
        ∑ m : Fin 4, (bipyramid4DPlus.points i m - z m) ^ 2 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hsq, Fin.sum_univ_four]
    congr 1
    fin_cases s <;> fin_cases i
    all_goals first
      | exact (his rfl).elim
      | exact (hs4 rfl).elim
      | (simp [z]; norm_num)
  · have hq_cases : q = bipyramid4DPlus.points s ∨ q = bipyramid4DMinusPoints 4 := by
      rw [mem_bipyramid4DVertices_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · by_cases h0 : (0 : Fin 5) = s
        · exact Or.inl (by simp [h0])
        · exact (hnot (mem_simplexFacetVertexSet_iff.mpr ⟨0, h0, by simp⟩)).elim
      · by_cases h1 : (1 : Fin 5) = s
        · exact Or.inl (by simp [h1])
        · exact (hnot (mem_simplexFacetVertexSet_iff.mpr ⟨1, h1, by simp⟩)).elim
      · by_cases h2 : (2 : Fin 5) = s
        · exact Or.inl (by simp [h2])
        · exact (hnot (mem_simplexFacetVertexSet_iff.mpr ⟨2, h2, by simp⟩)).elim
      · by_cases h3 : (3 : Fin 5) = s
        · exact Or.inl (by simp [h3])
        · exact (hnot (mem_simplexFacetVertexSet_iff.mpr ⟨3, h3, by simp⟩)).elim
      · exact (hnot (mem_simplexFacetVertexSet_iff.mpr ⟨4, Ne.symm hs4, by simp⟩)).elim
      · exact Or.inr rfl
    rcases hq_cases with rfl | rfl
    · have hdist_s : dist (bipyramid4DPlus.points s) z = Real.sqrt (3367 / 676 : ℝ) := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        have hsq : ∑ m : Fin 4, ‖(bipyramid4DPlus.points s - z) m‖ ^ 2 =
            ∑ m : Fin 4, (bipyramid4DPlus.points s m - z m) ^ 2 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        rw [hsq, Fin.sum_univ_four]
        congr 1
        fin_cases s
        all_goals first
          | exact (hs4 rfl).elim
          | (simp [z]; norm_num)
      linarith
    · have hdist_m : dist (bipyramid4DMinusPoints 4) z = Real.sqrt (3991 / 676 : ℝ) := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        have hsq : ∑ m : Fin 4, ‖(bipyramid4DMinusPoints 4 - z) m‖ ^ 2 =
            ∑ m : Fin 4, (bipyramid4DMinusPoints 4 m - z m) ^ 2 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        rw [hsq, Fin.sum_univ_four]
        congr 1
        fin_cases s
        all_goals first
          | exact (hs4 rfl).elim
          | (simp [z]; norm_num)
      linarith

private lemma bipyramid4DPlus_isProtectedDelaunaySimplex :
    IsProtectedDelaunaySimplex bipyramid4DVertices bipyramid4DDomain (1 / 8 : ℝ)
      bipyramid4DPlus := by
  refine ⟨bipyramid4DPlus_full_protected, fun s ↦ ?_⟩
  by_cases hs4 : s = 4
  · exact hs4 ▸ bipyramid4DPlus_base_facet_protected
  · exact bipyramid4DPlus_side_facet_protected s hs4

private lemma bipyramid4DMinus_isProtectedDelaunaySimplex :
    IsProtectedDelaunaySimplex bipyramid4DVertices bipyramid4DDomain (1 / 8 : ℝ)
      bipyramid4DMinus := by
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [← image_reflectFourth_simplexVertexSet_plus]
    exact isProtectedFace_reflectFourth bipyramid4DPlus_full_protected
  · rw [← image_reflectFourth_simplexFacetVertexSet_plus s]
    exact isProtectedFace_reflectFourth (bipyramid4DPlus_isProtectedDelaunaySimplex.2 s)

/-- `bipyramid4DMesh` is a $(1/8)$-protected Delaunay mesh on `bipyramid4DDomain`. -/
theorem bipyramid4D_isProtectedDelaunayMesh :
    IsProtectedDelaunayMesh bipyramid4DVertices bipyramid4DDomain bipyramid4DMesh (1 / 8 : ℝ) := by
  refine ⟨by norm_num, fun K hK ↦ ?_⟩
  rw [mem_bipyramid4DMesh_iff] at hK
  rcases hK with rfl | rfl
  · exact bipyramid4DPlus_isProtectedDelaunaySimplex
  · exact bipyramid4DMinus_isProtectedDelaunaySimplex

/-- `bipyramid4DMesh` is a standard empty-circumball Delaunay mesh on `bipyramid4DVertices`. -/
theorem bipyramid4D_isStandardDelaunayMesh :
    IsStandardDelaunayMesh bipyramid4DVertices bipyramid4DMesh := by
  intro K hK
  have hprot := (bipyramid4D_isProtectedDelaunayMesh.2 K hK).1
  obtain ⟨c, -, R, hR, hon, hout⟩ := hprot
  refine ⟨c, R, hR, fun i ↦ hon (K.points i) (point_mem_simplexVertexSet K i), fun q hq ↦ ?_⟩
  by_cases hmem : q ∈ simplexVertexSet K
  · exact (hon q hmem).ge
  · linarith [hout q hq hmem]

/-! ### 4. Non-Constant $C^2$ Sizing Function and $k = 2$ ($N_p = 15$) Lagrange Witness -/

/-- Smooth radial sizing function $\mathcal{D}(x) = (1 + \|x\|^2)^{-1/2}$ on $\mathbb{R}^4$, so
that $(1 / \mathcal{D}^2)(x) = 1 + \|x\|^2$ is non-constant and $C^\infty$ (hence $C^2$). -/
@[expose] noncomputable def bipyramid4DSizing (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹

/-- Definitional unfolding of `bipyramid4DSizing`. -/
theorem bipyramid4DSizing_def (x : EuclideanSpace ℝ (Fin 4)) :
    bipyramid4DSizing x = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ := rfl

/-- Exact evaluation of `invSizingSq bipyramid4DSizing`: $(1 / \mathcal{D}^2)(x) = 1 + \|x\|^2$. -/
theorem invSizingSq_bipyramid4DSizing (x : EuclideanSpace ℝ (Fin 4)) :
    invSizingSq bipyramid4DSizing x = 1 + ‖x‖ ^ 2 := by
  rw [invSizingSq_apply, bipyramid4DSizing_def, inv_pow, one_div, inv_inv]
  exact Real.sq_sqrt (by positivity)

/-- `bipyramid4DSizing` is an admissible $C^2$ sizing function on `bipyramid4DDomain`. -/
theorem bipyramid4DSizing_isSizingFunction :
    IsSizingFunction bipyramid4DSizing bipyramid4DDomain := by
  refine ⟨fun x _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)), ?_⟩
  have heq : invSizingSq bipyramid4DSizing =
      fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 + ∑ m : Fin 4, (x m) ^ 2 := by
    ext x
    rw [invSizingSq_bipyramid4DSizing, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  refine (contDiff_const.add (ContDiff.sum fun m _ ↦ ?_)).contDiffOn
  have hproj : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 4) ↦ x m) := by
    let f : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) m
    simpa [f, PiLp.proj_apply] using (f.contDiff : ContDiff ℝ 2 f)
  exact hproj.pow 2

/-- Both cells $K \in \{K_+, K_-\}$ have diameter $\Delta(K) = \sqrt{8}$. -/
theorem simplexDiam_bipyramid4D_eq_sqrt_eight
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} (hK : K ∈ bipyramid4DMesh) :
    simplexDiam K = Real.sqrt 8 := by
  have hle : simplexDiam K ≤ Real.sqrt 8 := by
    rw [simplexDiam_def, Affine.Simplex.maxEdgeLength_def,
      Affine.Simplex.vertexMaxEdgeLength_le_iff]
    intro i j
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ m : Fin 4, ‖(K.points i - K.points j) m‖ ^ 2 =
        ∑ m : Fin 4, (K.points i m - K.points j m) ^ 2 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hsq, Fin.sum_univ_four]
    refine Real.sqrt_le_sqrt ?_
    rw [mem_bipyramid4DMesh_iff] at hK
    rcases hK with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      simp <;> norm_num
  have hge : Real.sqrt 8 ≤ simplexDiam K := by
    have h01 : dist (K.points 0) (K.points 1) = Real.sqrt 8 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_four]
      rw [mem_bipyramid4DMesh_iff] at hK
      rcases hK with rfl | rfl <;> simp <;> norm_num
    exact h01 ▸ dist_points_le_simplexDiam K 0 1
  exact le_antisymm hle hge

/-- `bipyramid4DSizing` satisfies the local sizing discrepancy constraint with
$\zeta_K = 4 - \Delta(K)^{-2} = 31/8$ on both cells $K \in \{K_+, K_-\}$. -/
theorem bipyramid4DSizing_satisfiesConstraint
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4} (hK : K ∈ bipyramid4DMesh) :
    SatisfiesSizingConstraint bipyramid4DSizing K (4 - 1 / (simplexDiam K) ^ 2) := by
  rw [satisfiesSizingConstraint_iff]
  have hsum : 1 / (simplexDiam K) ^ 2 + (4 - 1 / (simplexDiam K) ^ 2) = 4 := by ring
  rw [hsum]
  have hp0 : invSizingSq bipyramid4DSizing (K.points 0) = 4 := by
    rw [invSizingSq_bipyramid4DSizing, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
      Fin.sum_univ_four]
    rw [mem_bipyramid4DMesh_iff] at hK
    rcases hK with rfl | rfl <;> simp <;> norm_num
  have hp4 : invSizingSq bipyramid4DSizing (K.points 4) = 5 := by
    rw [invSizingSq_bipyramid4DSizing, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
      Fin.sum_univ_four]
    rw [mem_bipyramid4DMesh_iff] at hK
    rcases hK with rfl | rfl <;> simp <;> norm_num
  refine ⟨?_, ?_⟩
  · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 5))).trans hp0.le
  · exact (by linarith [hp4] : (4 : ℝ) ≤ invSizingSq bipyramid4DSizing (K.points 4)).trans
      (Finset.le_sup' (fun i : Fin 5 ↦ invSizingSq bipyramid4DSizing (K.points i))
        (Finset.mem_univ (4 : Fin 5)))

/-- Combined $4$-dimensional ($d = 4 > 2$) two-simplex protected-Delaunay witness with
non-constant $C^2$ sizing function $\mathcal{D}(x) = (1 + \|x\|^2)^{-1/2}$ and degree $k = 2$
($N_p = 15$) unisolvent Lagrange interpolation nodes under standard Lean axioms. -/
theorem exists_bipyramid4D_protected_delaunay_witness :
    bipyramid4DVertices.card = 6 ∧
      bipyramid4DMesh.card = 2 ∧
      bipyramid4DPlus ≠ bipyramid4DMinus ∧
      IsEpsEtaNet bipyramid4DVertices bipyramid4DDomain 4 2 ∧
      IsPseudoManifoldMesh bipyramid4DVertices bipyramid4DDomain bipyramid4DMesh ∧
      IsProtectedDelaunayMesh bipyramid4DVertices bipyramid4DDomain bipyramid4DMesh (1 / 8 : ℝ) ∧
      IsStandardDelaunayMesh bipyramid4DVertices bipyramid4DMesh ∧
      IsSizingFunction bipyramid4DSizing bipyramid4DDomain ∧
      bipyramid4DSizing (bipyramid4DPlusPoints 0) ≠ bipyramid4DSizing (bipyramid4DPlusPoints 4) ∧
      (∀ K ∈ bipyramid4DMesh,
        SatisfiesSizingConstraint bipyramid4DSizing K (4 - 1 / (simplexDiam K) ^ 2)) := by
  refine ⟨card_bipyramid4DVertices, card_bipyramid4DMesh, bipyramid4DPlus_ne_bipyramid4DMinus,
    bipyramid4D_isEpsEtaNet, bipyramid4D_isPseudoManifoldMesh,
    bipyramid4D_isProtectedDelaunayMesh, bipyramid4D_isStandardDelaunayMesh,
    bipyramid4DSizing_isSizingFunction, ?_, fun _ hK ↦ bipyramid4DSizing_satisfiesConstraint hK⟩
  intro h
  have hinv : invSizingSq bipyramid4DSizing (bipyramid4DPlusPoints 0) =
      invSizingSq bipyramid4DSizing (bipyramid4DPlusPoints 4) := by
    rw [invSizingSq_apply, invSizingSq_apply, h]
  rw [invSizingSq_bipyramid4DSizing, invSizingSq_bipyramid4DSizing,
    EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
    EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
    Fin.sum_univ_four, Fin.sum_univ_four] at hinv
  simp at hinv
  norm_num at hinv

end Papers.arxiv_2412_02551

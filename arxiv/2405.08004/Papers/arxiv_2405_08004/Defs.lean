module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios N. Zachos, "A class of explicit
   solutions for the Fermat problem for tetrahedra", arXiv:2405.08004 (v1),
   https://arxiv.org/abs/2405.08004. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.FermatTorricelli
public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.LinearAlgebra.AffineSpace.SimplexFace

/-!
# Core Definitions and Classical Characterization Theorems for Tetrahedra

This module formalizes the setup and introductory characterization theorems of Anastasios N.
Zachos, *A class of explicit solutions for the Fermat problem for tetrahedra*
(`arXiv:2405.08004v1`):

* **Problem 1 & Definition 1**: the Fermat objective `fermatObjective3` on non-degenerate
  tetrahedra `Tetrahedron3` in $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), its unique minimizer
  `fermatPoint3`, the interior Fermat--Torricelli case (`IsFermatTorricelliPoint`), the vertex
  Fermat--Cavalieri case (`IsFermatCavalieriPoint`), and their dichotomy
  (`fermatPoint3_torricelli_or_cavalieri`).
* **Theorems 1--3**: Thurston's convexity and
  strict convexity of Euclidean distance (`thurston_convexOn_dist`,
  `thurston_strictConvexOn_dist_lineMap`), the Sturm--Lindelöf unit-vector equilibrium and vertex
  criteria (`sturm_lindelof_torricelli`, `sturm_lindelof_cavalieri`), and the four Spira--Synge
  cosine relations (`spira_synge_cos_01_eq_23`, `spira_synge_cos_12_eq_03`,
  `spira_synge_cos_02_eq_13`, `spira_synge_one_add_cos_sum`).
* **Definitions 2--4**: Platonic (`IsPlatonicTetrahedron`), isosceles (`IsIsoscelesTetrahedron`),
  and almost Platonic (`IsAlmostPlatonicTetrahedron`) tetrahedra, together with concrete
  non-vacuity instantiations (`isPlatonicTetrahedron_regularTetrahedron`,
  `exists_fermatCavalieriPoint_tetrahedron`).
-/

public section

open PaperLib
open scoped EuclideanGeometry RealInnerProductSpace Matrix

namespace Papers.arxiv_2405_08004

/-- A non-degenerate tetrahedron $A_1 A_2 A_3 A_4$ in $\mathbb{R}^3$, indexed by `Fin 4`
($0, 1, 2, 3$ corresponding to $A_1, A_2, A_3, A_4$). -/
abbrev Tetrahedron3 := Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3

/-- **Problem 1**: the Fermat--Weber objective function
$f(X) = \sum_{i=1}^4 \|X - A_i\|$ of a tetrahedron `T` at $X \in \mathbb{R}^3$. -/
noncomputable def fermatObjective3 (T : Tetrahedron3) (X : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  EuclideanGeometry.fermatObjective T.points X

/-- Definitional unfolding of `fermatObjective3`. -/
theorem fermatObjective3_def (T : Tetrahedron3) (X : EuclideanSpace ℝ (Fin 3)) :
    fermatObjective3 T X = EuclideanGeometry.fermatObjective T.points X := by
  unfold fermatObjective3
  rfl

/-- Coordinate expansion of `fermatObjective3` matching equation (`\ref{objectivewfrn}`):
$f(x, y, z) = \sum_{i=1}^4 \sqrt{(x - x_i)^2 + (y - y_i)^2 + (z - z_i)^2}$. -/
theorem fermatObjective3_eq_sum_sqrt (T : Tetrahedron3) (X : EuclideanSpace ℝ (Fin 3)) :
    fermatObjective3 T X =
      ∑ i : Fin 4,
        Real.sqrt
          ((X 0 - T.points i 0) ^ 2 + (X 1 - T.points i 1) ^ 2 + (X 2 - T.points i 2) ^ 2) := by
  rw [fermatObjective3_def, EuclideanGeometry.fermatObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

/-- `fermatObjective3` coincides with the canonical normed-space Fermat--Torricelli objective
`NormedSpace.fermatTorricelliObjective`. -/
theorem fermatObjective3_eq_fermatTorricelliObjective
    (T : Tetrahedron3) (X : EuclideanSpace ℝ (Fin 3)) :
    fermatObjective3 T X = NormedSpace.fermatTorricelliObjective T.points X := by
  rw [fermatObjective3_def]
  exact EuclideanGeometry.fermatObjective_eq_fermatTorricelliObjective T.points X

/-- The four vertices of a non-degenerate tetrahedron are not collinear. -/
theorem not_collinear_points (T : Tetrahedron3) :
    ¬ Collinear ℝ (Set.range T.points) := by
  intro hcol
  have hcard : 2 < Fintype.card (Fin 4) := by simp
  obtain ⟨i, j, k, hij, hik, hjk⟩ := Fintype.two_lt_card_iff.mp hcard
  have hlin : AffineIndependent ℝ ![T.points i, T.points j, T.points k] := by
    have hinj : Function.Injective ![i, j, k] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have hcomp : AffineIndependent ℝ (T.points ∘ ![i, j, k]) :=
      T.independent.comp_embedding ⟨![i, j, k], hinj⟩
    have heq : (T.points ∘ ![i, j, k]) = ![T.points i, T.points j, T.points k] := by
      ext m
      fin_cases m <;> rfl
    rwa [heq] at hcomp
  have hcol3 :
      Collinear ℝ ({T.points i, T.points j, T.points k} : Set (EuclideanSpace ℝ (Fin 3))) :=
    hcol.subset (by
      rintro x (rfl | rfl | rfl)
      · exact Set.mem_range_self i
      · exact Set.mem_range_self j
      · exact Set.mem_range_self k)
  exact (affineIndependent_iff_not_collinear_set.mp hlin) hcol3

/-- **Definition 1**: the unique Fermat point $A_0$ of a tetrahedron `T` in $\mathbb{R}^3$. -/
noncomputable def fermatPoint3 (T : Tetrahedron3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanGeometry.fermatPoint T.points (not_collinear_points T)

/-- Definitional unfolding of `fermatPoint3`. -/
theorem fermatPoint3_def (T : Tetrahedron3) :
    fermatPoint3 T = EuclideanGeometry.fermatPoint T.points (not_collinear_points T) := by
  unfold fermatPoint3
  rfl

/-- `fermatPoint3 T` globally minimizes `fermatObjective3 T`. -/
theorem fermatPoint3_spec (T : Tetrahedron3) :
    EuclideanGeometry.IsFermatPoint T.points (fermatPoint3 T) := by
  rw [fermatPoint3_def]
  exact EuclideanGeometry.fermatPoint_spec T.points (not_collinear_points T)

/-- Uniqueness of the Fermat point of a tetrahedron `T`. -/
theorem fermatPoint3_eq (T : Tetrahedron3) {X : EuclideanSpace ℝ (Fin 3)}
    (hX : EuclideanGeometry.IsFermatPoint T.points X) :
    X = fermatPoint3 T := by
  rw [fermatPoint3_def]
  exact EuclideanGeometry.fermatPoint_eq (not_collinear_points T) hX

/-- Characterization of `fermatPoint3 T` as the unique minimizer of `fermatObjective3 T`. -/
theorem isFermatPoint_iff_eq_fermatPoint3 (T : Tetrahedron3) (X : EuclideanSpace ℝ (Fin 3)) :
    EuclideanGeometry.IsFermatPoint T.points X ↔ X = fermatPoint3 T := by
  rw [fermatPoint3_def]
  exact EuclideanGeometry.isFermatPoint_iff_eq_fermatPoint T.points (not_collinear_points T) X

/-- Membership in `NormedSpace.fermatTorricelliSet T.points` characterizes `fermatPoint3 T`. -/
theorem mem_fermatTorricelliSet_iff_eq_fermatPoint3
    (T : Tetrahedron3) (X : EuclideanSpace ℝ (Fin 3)) :
    X ∈ NormedSpace.fermatTorricelliSet T.points ↔ X = fermatPoint3 T := by
  rw [← EuclideanGeometry.isFermatPoint_iff_mem_fermatTorricelliSet]
  exact isFermatPoint_iff_eq_fermatPoint3 T X

/-- The canonical solution locus `NormedSpace.fermatTorricelliSet T.points` is the singleton
`{fermatPoint3 T}`. -/
theorem fermatTorricelliSet_eq_singleton_fermatPoint3 (T : Tetrahedron3) :
    NormedSpace.fermatTorricelliSet T.points = {fermatPoint3 T} := by
  rw [fermatPoint3_def]
  exact EuclideanGeometry.fermatTorricelliSet_eq_singleton_fermatPoint
    T.points (not_collinear_points T)

/-- **Definition 1 (Case 1)**: $A_0$ is a *Fermat--Torricelli point* of `T` if it is a Fermat point
lying strictly in the open interior of `T`. -/
def IsFermatTorricelliPoint (T : Tetrahedron3) (A₀ : EuclideanSpace ℝ (Fin 3)) : Prop :=
  EuclideanGeometry.IsFermatPoint T.points A₀ ∧ A₀ ∈ T.interior

/-- Unfolding characterization of `IsFermatTorricelliPoint`. -/
@[simp]
theorem isFermatTorricelliPoint_iff (T : Tetrahedron3) (A₀ : EuclideanSpace ℝ (Fin 3)) :
    IsFermatTorricelliPoint T A₀ ↔
      EuclideanGeometry.IsFermatPoint T.points A₀ ∧ A₀ ∈ T.interior :=
  Iff.rfl

/-- **Definition 1 (Case 2)**: $A_0$ is a *Fermat--Cavalieri point* of `T` if it is a Fermat point
coinciding with one of the four vertices of `T`. -/
def IsFermatCavalieriPoint (T : Tetrahedron3) (A₀ : EuclideanSpace ℝ (Fin 3)) : Prop :=
  EuclideanGeometry.IsFermatPoint T.points A₀ ∧ A₀ ∈ Set.range T.points

/-- Unfolding characterization of `IsFermatCavalieriPoint`. -/
@[simp]
theorem isFermatCavalieriPoint_iff (T : Tetrahedron3) (A₀ : EuclideanSpace ℝ (Fin 3)) :
    IsFermatCavalieriPoint T A₀ ↔
      EuclideanGeometry.IsFermatPoint T.points A₀ ∧ A₀ ∈ Set.range T.points :=
  Iff.rfl

/-- Dichotomy of Definition 1: the Fermat point of any non-degenerate tetrahedron is either an
interior Fermat--Torricelli point or a vertex Fermat--Cavalieri point. -/
theorem fermatPoint3_torricelli_or_cavalieri (T : Tetrahedron3) :
    IsFermatTorricelliPoint T (fermatPoint3 T) ∨ IsFermatCavalieriPoint T (fermatPoint3 T) := by
  by_cases hmem : fermatPoint3 T ∈ Set.range T.points
  · exact Or.inr ⟨fermatPoint3_spec T, hmem⟩
  · exact Or.inl ⟨fermatPoint3_spec T,
      Affine.Simplex.isFermatPoint_mem_interior T hmem (fermatPoint3_spec T)⟩

/-- **Theorem 1 (`\label{thm1}`, part 1)**: Euclidean distance on $\mathbb{R}^3 \times \mathbb{R}^3$
is convex. -/
theorem thurston_convexOn_dist :
    ConvexOn ℝ Set.univ
      (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ dist q.1 q.2) :=
  EuclideanGeometry.convexOn_dist_prod

/-- **Theorem 1 (`\label{thm1}`, part 2)**: composing Euclidean distance with a line in
$\mathbb{R}^3 \times \mathbb{R}^3$ whose factor projections have distinct velocities and do not
trace the same affine line yields a strictly convex function on $\mathbb{R}$. -/
theorem thurston_strictConvexOn_dist_lineMap
    {x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin 3)}
    (hv_ne : (x₂ - x₁) - (y₂ - y₁) ≠ 0)
    (hnot_line : ∀ c : ℝ, (x₁ - y₁) + c • ((x₂ - x₁) - (y₂ - y₁)) ≠ 0) :
    StrictConvexOn ℝ Set.univ
      (fun t : ℝ ↦ dist (AffineMap.lineMap x₁ x₂ t) (AffineMap.lineMap y₁ y₂ t)) :=
  EuclideanGeometry.strictConvexOn_dist_lineMap hv_ne hnot_line

/-- **Theorem 2(I) (`\label{thm2}`, Fermat--Torricelli case)**: if at every vertex $A_i$ the
resultant of unit vectors from the other three vertices has norm $> 1$, then
$A_0 = \mathrm{fermatPoint3}(T)$ lies strictly inside `T` and satisfies
$\sum_{i=1}^4 \vec{u}(A_0, A_i) = 0$. -/
theorem sturm_lindelof_torricelli (T : Tetrahedron3)
    (hgt : ∀ i : Fin 4,
      1 < ‖∑ j ∈ Finset.univ.erase i, EuclideanGeometry.unitVec (T.points j) (T.points i)‖) :
    IsFermatTorricelliPoint T (fermatPoint3 T) ∧
      ∑ i : Fin 4, EuclideanGeometry.unitVec (fermatPoint3 T) (T.points i) = 0 := by
  have hnot_vertex : fermatPoint3 T ∉ Set.range T.points := by
    rintro ⟨i, hi⟩
    have hneg : ∀ j ∈ Finset.univ.erase i,
        EuclideanGeometry.unitVec (T.points i) (T.points j) =
          -EuclideanGeometry.unitVec (T.points j) (T.points i) := by
      intro j _
      rw [EuclideanGeometry.unitVec_def, EuclideanGeometry.unitVec_def, dist_comm,
        ← neg_vsub_eq_vsub_rev, smul_neg]
    have hsum_eq :
        ∑ j ∈ Finset.univ.erase i, EuclideanGeometry.unitVec (T.points i) (T.points j) =
          -(∑ j ∈ Finset.univ.erase i, EuclideanGeometry.unitVec (T.points j) (T.points i)) := by
      rw [Finset.sum_congr rfl fun j hj ↦ hneg j hj, Finset.sum_neg_distrib]
    have hgt' :
        1 < ‖∑ j ∈ Finset.univ.erase i, EuclideanGeometry.unitVec (T.points i) (T.points j)‖ := by
      rw [hsum_eq, norm_neg]
      exact hgt i
    have hdist : ∀ j ∈ Finset.univ.erase i, T.points i ≠ T.points j := by
      intro j hj
      exact T.independent.injective.ne (Finset.ne_of_mem_erase hj).symm
    exact EuclideanGeometry.not_isFermatPoint_of_one_lt_norm_sum_unitVec T.points i hdist hgt'
      (hi ▸ fermatPoint3_spec T)
  have hint : fermatPoint3 T ∈ T.interior :=
    Affine.Simplex.isFermatPoint_mem_interior T hnot_vertex (fermatPoint3_spec T)
  have hsum : ∑ i : Fin 4, EuclideanGeometry.unitVec (fermatPoint3 T) (T.points i) = 0 :=
    (EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hnot_vertex).mp (fermatPoint3_spec T)
  exact ⟨⟨fermatPoint3_spec T, hint⟩, hsum⟩

/-- **Theorem 2(II) (`\label{thm2}`, Fermat--Cavalieri case)**: if at some vertex $A_i$ the
resultant of unit vectors from the other three vertices has norm $\le 1$, then $A_0 = A_i$. -/
theorem sturm_lindelof_cavalieri (T : Tetrahedron3) (i : Fin 4)
    (hle : ‖∑ j ∈ Finset.univ.erase i, EuclideanGeometry.unitVec (T.points j) (T.points i)‖ ≤ 1) :
    fermatPoint3 T = T.points i ∧ IsFermatCavalieriPoint T (T.points i) := by
  have hneg : ∀ j ∈ Finset.univ.erase i,
      EuclideanGeometry.unitVec (T.points i) (T.points j) =
        -EuclideanGeometry.unitVec (T.points j) (T.points i) := by
    intro j _
    rw [EuclideanGeometry.unitVec_def, EuclideanGeometry.unitVec_def, dist_comm,
      ← neg_vsub_eq_vsub_rev, smul_neg]
  have hsum_eq :
      ∑ j ∈ Finset.univ.erase i, EuclideanGeometry.unitVec (T.points i) (T.points j) =
        -(∑ j ∈ Finset.univ.erase i, EuclideanGeometry.unitVec (T.points j) (T.points i)) := by
    rw [Finset.sum_congr rfl fun j hj ↦ hneg j hj, Finset.sum_neg_distrib]
  have hle' :
      ‖∑ j ∈ Finset.univ.erase i, EuclideanGeometry.unitVec (T.points i) (T.points j)‖ ≤ 1 := by
    rw [hsum_eq, norm_neg]
    exact hle
  have hmin : EuclideanGeometry.IsFermatPoint T.points (T.points i) :=
    EuclideanGeometry.isFermatPoint_of_norm_sum_unitVec_le_one T.points i hle'
  have heq : T.points i = fermatPoint3 T := fermatPoint3_eq T hmin
  exact ⟨heq.symm, hmin, Set.mem_range_self i⟩

/-- **Theorem 3 (`\label{thm3}`, equation `\ref{coseq1}`)**: Spira--Synge opposite angle
relation $\cos \angle A_1 A_0 A_2 = \cos \angle A_3 A_0 A_4$. -/
theorem spira_synge_cos_01_eq_23 (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points) :
    Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) =
      Real.cos (∠ (T.points 2) (fermatPoint3 T) (T.points 3)) :=
  EuclideanGeometry.cos_angle_zero_one_eq_two_three hnot
    ((EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hnot).mp (fermatPoint3_spec T))

/-- **Theorem 3 (`\label{thm3}`, equation `\ref{coseq2}`)**: Spira--Synge opposite angle
relation $\cos \angle A_2 A_0 A_3 = \cos \angle A_1 A_0 A_4$. -/
theorem spira_synge_cos_12_eq_03 (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points) :
    Real.cos (∠ (T.points 1) (fermatPoint3 T) (T.points 2)) =
      Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 3)) :=
  EuclideanGeometry.cos_angle_one_two_eq_zero_three hnot
    ((EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hnot).mp (fermatPoint3_spec T))

/-- **Theorem 3 (`\label{thm3}`, equation `\ref{coseq3}`)**: Spira--Synge opposite angle
relation $\cos \angle A_1 A_0 A_3 = \cos \angle A_2 A_0 A_4$. -/
theorem spira_synge_cos_02_eq_13 (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points) :
    Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 2)) =
      Real.cos (∠ (T.points 1) (fermatPoint3 T) (T.points 3)) :=
  EuclideanGeometry.cos_angle_zero_two_eq_one_three hnot
    ((EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hnot).mp (fermatPoint3_spec T))

/-- **Theorem 3 (`\label{thm3}`, equation `\ref{coseq4}` repaired)**: Spira--Synge cosine sum
identity $1 + \cos \angle A_1 A_0 A_2 + \cos \angle A_1 A_0 A_3 + \cos \angle A_2 A_0 A_3 = 0$. -/
theorem spira_synge_one_add_cos_sum (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points) :
    1 + Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) +
      Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 2)) +
      Real.cos (∠ (T.points 1) (fermatPoint3 T) (T.points 2)) = 0 :=
  EuclideanGeometry.one_add_cos_angle_sum_eq_zero hnot
    ((EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hnot).mp (fermatPoint3_spec T))

/-- **Definition 2**: a *Platonic tetrahedron* is a regular tetrahedron in which all six edges
have equal length. -/
def IsPlatonicTetrahedron (T : Tetrahedron3) : Prop :=
  ∀ i j : Fin 4, i ≠ j → dist (T.points i) (T.points j) = dist (T.points 0) (T.points 1)

/-- Characterization of `IsPlatonicTetrahedron`. -/
@[simp]
theorem isPlatonicTetrahedron_iff (T : Tetrahedron3) :
    IsPlatonicTetrahedron T ↔
      ∀ i j : Fin 4, i ≠ j →
        dist (T.points i) (T.points j) = dist (T.points 0) (T.points 1) :=
  Iff.rfl

/-- **Definition 3**: an *isosceles tetrahedron* (disphenoid) is a tetrahedron in which each pair
of opposite edges has equal length: $A_1 A_2 = A_3 A_4$, $A_1 A_3 = A_2 A_4$,
$A_1 A_4 = A_2 A_3$. -/
def IsIsoscelesTetrahedron (T : Tetrahedron3) : Prop :=
  T.IsDisphenoid

/-- Characterization of `IsIsoscelesTetrahedron` via `Affine.Simplex.IsDisphenoid`. -/
@[simp]
theorem isIsoscelesTetrahedron_iff (T : Tetrahedron3) :
    IsIsoscelesTetrahedron T ↔ T.IsDisphenoid :=
  Iff.rfl

/-- Edge-length characterization of `IsIsoscelesTetrahedron`. -/
theorem isIsoscelesTetrahedron_iff_edges (T : Tetrahedron3) :
    IsIsoscelesTetrahedron T ↔
      dist (T.points 0) (T.points 1) = dist (T.points 2) (T.points 3) ∧
      dist (T.points 0) (T.points 2) = dist (T.points 1) (T.points 3) ∧
      dist (T.points 0) (T.points 3) = dist (T.points 1) (T.points 2) :=
  T.isDisphenoid_iff

/-- **Definition 4**: an *almost Platonic tetrahedron* is an isosceles tetrahedron having four
equal edges and a pair of equal opposite edges (so at least two of the three opposite-edge pair
lengths coincide). -/
def IsAlmostPlatonicTetrahedron (T : Tetrahedron3) : Prop :=
  IsIsoscelesTetrahedron T ∧
    (dist (T.points 0) (T.points 1) = dist (T.points 0) (T.points 2) ∨
     dist (T.points 0) (T.points 1) = dist (T.points 0) (T.points 3) ∨
     dist (T.points 0) (T.points 2) = dist (T.points 0) (T.points 3))

/-- Characterization of `IsAlmostPlatonicTetrahedron`. -/
@[simp]
theorem isAlmostPlatonicTetrahedron_iff (T : Tetrahedron3) :
    IsAlmostPlatonicTetrahedron T ↔
      IsIsoscelesTetrahedron T ∧
        (dist (T.points 0) (T.points 1) = dist (T.points 0) (T.points 2) ∨
         dist (T.points 0) (T.points 1) = dist (T.points 0) (T.points 3) ∨
         dist (T.points 0) (T.points 2) = dist (T.points 0) (T.points 3)) :=
  Iff.rfl

/-- Every almost Platonic tetrahedron is an isosceles tetrahedron. -/
theorem IsAlmostPlatonicTetrahedron.isIsosceles {T : Tetrahedron3}
    (hT : IsAlmostPlatonicTetrahedron T) : IsIsoscelesTetrahedron T :=
  hT.1

/-- Every Platonic tetrahedron is almost Platonic. -/
theorem IsPlatonicTetrahedron.isAlmostPlatonic {T : Tetrahedron3}
    (hT : IsPlatonicTetrahedron T) : IsAlmostPlatonicTetrahedron T := by
  refine ⟨?_, Or.inl (hT 0 2 (by decide)).symm⟩
  rw [isIsoscelesTetrahedron_iff_edges]
  refine ⟨?_, ?_, ?_⟩
  · exact (hT 2 3 (by decide)).symm
  · rw [hT 0 2 (by decide), hT 1 3 (by decide)]
  · rw [hT 0 3 (by decide), hT 1 2 (by decide)]

/-- Non-vacuity witness: `EuclideanGeometry.regularTetrahedron` is a Platonic tetrahedron. -/
theorem isPlatonicTetrahedron_regularTetrahedron :
    IsPlatonicTetrahedron EuclideanGeometry.regularTetrahedron := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals
    simp only [EuclideanGeometry.regularTetrahedron_points,
      EuclideanGeometry.regularTetrahedronVertices_def, EuclideanSpace.dist_eq,
      Fin.sum_univ_three, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    norm_num

/-- Non-vacuity witness for Fermat--Cavalieri vertex optimality: a non-degenerate tetrahedron with
an obtuse apex at the origin whose Fermat point is that apex. -/
theorem exists_fermatCavalieriPoint_tetrahedron :
    ∃ T : Tetrahedron3, IsFermatCavalieriPoint T (T.points 0) := by
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![!₂[0, 0, 0], !₂[1, 1, 0], !₂[-1, 1, 0], !₂[0, -1, 1]]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_sub_zero, Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
    rw [Fin.sum_univ_three] at h0 h1 h2
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 h1 h2
    have h0' : g 0 * 1 + g 1 * (-1) + g 2 * 0 = 0 := by simpa [pts] using h0
    have h1' : g 0 * 1 + g 1 * 1 + g 2 * (-1) = 0 := by simpa [pts] using h1
    have h2' : g 0 * 0 + g 1 * 0 + g 2 * 1 = 0 := by simpa [pts] using h2
    intro i
    fin_cases i <;> simp <;> linarith
  let T : Tetrahedron3 := ⟨pts, hind⟩
  refine ⟨T, ?_, Set.mem_range_self 0⟩
  apply EuclideanGeometry.isFermatPoint_of_norm_sum_unitVec_le_one
  have herase : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  rw [herase]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  have h1 : EuclideanGeometry.unitVec (T.points 0) (T.points 1) =
      (Real.sqrt 2)⁻¹ • (!₂[1, 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [EuclideanGeometry.unitVec_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
    have hd :
        Real.sqrt
            (dist (T.points 0 0) (T.points 1 0) ^ 2 +
              dist (T.points 0 1) (T.points 1 1) ^ 2 +
              dist (T.points 0 2) (T.points 1 2) ^ 2) = Real.sqrt 2 := by
      simp [T, pts]; norm_num
    rw [hd]
    congr 1
    ext k
    fin_cases k <;> simp [T, pts]
  have h2 : EuclideanGeometry.unitVec (T.points 0) (T.points 2) =
      (Real.sqrt 2)⁻¹ • (!₂[-1, 1, 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [EuclideanGeometry.unitVec_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
    have hd :
        Real.sqrt
            (dist (T.points 0 0) (T.points 2 0) ^ 2 +
              dist (T.points 0 1) (T.points 2 1) ^ 2 +
              dist (T.points 0 2) (T.points 2 2) ^ 2) = Real.sqrt 2 := by
      simp [T, pts]; norm_num
    rw [hd]
    congr 1
    ext k
    fin_cases k <;> simp [T, pts]
  have h3 : EuclideanGeometry.unitVec (T.points 0) (T.points 3) =
      (Real.sqrt 2)⁻¹ • (!₂[0, -1, 1] : EuclideanSpace ℝ (Fin 3)) := by
    rw [EuclideanGeometry.unitVec_def, EuclideanSpace.dist_eq, Fin.sum_univ_three]
    have hd :
        Real.sqrt
            (dist (T.points 0 0) (T.points 3 0) ^ 2 +
              dist (T.points 0 1) (T.points 3 1) ^ 2 +
              dist (T.points 0 2) (T.points 3 2) ^ 2) = Real.sqrt 2 := by
      simp [T, pts]; norm_num
    rw [hd]
    congr 1
    ext k
    fin_cases k <;> simp [T, pts]
  rw [h1, h2, h3]
  have hsum_vec :
      (Real.sqrt 2)⁻¹ • (!₂[1, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
        ((Real.sqrt 2)⁻¹ • (!₂[-1, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
          (Real.sqrt 2)⁻¹ • (!₂[0, -1, 1] : EuclideanSpace ℝ (Fin 3))) =
        (Real.sqrt 2)⁻¹ • (!₂[0, 1, 1] : EuclideanSpace ℝ (Fin 3)) := by
    ext k
    fin_cases k <;> simp
  rw [hsum_vec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hsq :
      Real.sqrt
          (‖(!₂[0, 1, 1] : EuclideanSpace ℝ (Fin 3)) 0‖ ^ 2 +
            ‖(!₂[0, 1, 1] : EuclideanSpace ℝ (Fin 3)) 1‖ ^ 2 +
            ‖(!₂[0, 1, 1] : EuclideanSpace ℝ (Fin 3)) 2‖ ^ 2) = Real.sqrt 2 := by
    simp; norm_num
  rw [hsq, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

end Papers.arxiv_2405_08004

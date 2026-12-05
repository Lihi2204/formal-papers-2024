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

public import Papers.arxiv_2405_08004.Defs

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Isosceles, Natural, and Radially Scaled Tetrahedra (Section 2)

This module formalizes Section 2 of Anastasios N. Zachos, *A class of explicit solutions for the
Fermat problem for tetrahedra* (`arXiv:2405.08004v1`):

* **Opposite-angle cosine identities at the circumcenter (equations `\ref{eqqq1}`--`\ref{eqqq6}`)**:
  `cos_angle_circumcenter_01_eq_23`, `cos_angle_circumcenter_02_eq_13`,
  `cos_angle_circumcenter_12_eq_03`, and `one_add_cos_angle_circumcenter_sum_eq_zero` for isosceles
  tetrahedra (`IsIsoscelesTetrahedron`).
* **Proposition 1, Corollary 2, and Corollary 3**: for every isosceles, almost Platonic, or
  Platonic tetrahedron $T$, the unique Fermat point coincides with the circumcenter
  (`fermatPoint3_eq_circumcenter_of_isIsosceles`,
  `isFermatTorricelliPoint_circumcenter_of_isIsosceles`,
  `fermatPoint3_eq_circumcenter_of_isAlmostPlatonic`,
  `fermatPoint3_eq_circumcenter_of_isPlatonic`).
* **Definition 5, Proposition 2, and Figure 1**: the
  natural Fermat--Torricelli configuration in $\mathbb{R}^3$ (`IsNaturalFermatTorricelliSetup`,
  `IsNaturalFermatTorricelliPoint`), non-vacuity construction for every circumradius $a > 0$
  (`exists_naturalFermatTorricelliSetup`), and the exact central angles $\pi/2, \pi/2, 2\pi/3,
  2\pi/3, 2\pi/3, 2\pi/3$ (`naturalFermatTorricelliPoint_angles`).
* **Remark 1 and Figure 2**: the planar Torricelli equiangular property
  (`planar_torricelli_equiangular`), where the two right angles disappear and all three ray angles
  equal $2\pi/3$.
* **Proposition 3 (`\label{nonregulartetrahedraft}`, geometric plasticity)**: invariance of the
  Fermat--Torricelli point under arbitrary positive radial scaling along the rays from $A_0$
  (`fermatPoint3_ray_plasticity`, `fermatPoint3_ray_plasticity'`), together with a non-isosceles
  instantiation (`exists_nonIsosceles_ray_plasticity`).
-/

public section

open PaperLib
open scoped EuclideanGeometry RealInnerProductSpace Matrix

namespace Papers.arxiv_2405_08004

/-! ### Circumcenter Cosine Relations, Proposition 1, and Corollaries 2--3 -/

/-- Law of cosines in $\triangle A_i O A_j$ where $O = T.\mathrm{circumcenter}$ and
$R = T.\mathrm{circumradius}$: $A_i A_j^2 = 2R^2 - 2R^2 \cos \angle A_i O A_j$. -/
private lemma dist_sq_eq_two_mul_circumradius_sq_sub (T : Tetrahedron3) (i j : Fin 4) :
    dist (T.points i) (T.points j) ^ 2 =
      2 * T.circumradius ^ 2 -
        2 * T.circumradius ^ 2 * Real.cos (∠ (T.points i) T.circumcenter (T.points j)) := by
  have hlaw := EuclideanGeometry.law_cos (T.points i) T.circumcenter (T.points j)
  rw [T.dist_circumcenter_eq_circumradius i, T.dist_circumcenter_eq_circumradius j] at hlaw
  calc
    dist (T.points i) (T.points j) ^ 2
        = dist (T.points i) (T.points j) * dist (T.points i) (T.points j) := sq _
    _ = T.circumradius * T.circumradius + T.circumradius * T.circumradius -
          2 * T.circumradius * T.circumradius *
            Real.cos (∠ (T.points i) T.circumcenter (T.points j)) := hlaw
    _ = 2 * T.circumradius ^ 2 -
          2 * T.circumradius ^ 2 *
            Real.cos (∠ (T.points i) T.circumcenter (T.points j)) := by ring

/-- **Equations (`\ref{eqqq1}`)--(`\ref{eqqq2}`)**: in an isosceles tetrahedron,
$\cos \angle A_1 O A_2 = \cos \angle A_3 O A_4$. -/
theorem cos_angle_circumcenter_01_eq_23 {T : Tetrahedron3} (hT : IsIsoscelesTetrahedron T) :
    Real.cos (∠ (T.points 0) T.circumcenter (T.points 1)) =
      Real.cos (∠ (T.points 2) T.circumcenter (T.points 3)) := by
  obtain ⟨h01, _, _⟩ := (isIsoscelesTetrahedron_iff_edges T).mp hT
  have hsq : dist (T.points 0) (T.points 1) ^ 2 = dist (T.points 2) (T.points 3) ^ 2 :=
    congrArg (· ^ 2) h01
  rw [dist_sq_eq_two_mul_circumradius_sq_sub T 0 1,
    dist_sq_eq_two_mul_circumradius_sq_sub T 2 3] at hsq
  have hR2 : 2 * T.circumradius ^ 2 ≠ 0 := by
    have hR : 0 < T.circumradius := T.circumradius_pos
    positivity
  exact mul_left_cancel₀ hR2 (by linarith)

/-- **Equations (`\ref{eqqq3}`)--(`\ref{eqqq4}`)**: in an isosceles tetrahedron,
$\cos \angle A_1 O A_3 = \cos \angle A_2 O A_4$. -/
theorem cos_angle_circumcenter_02_eq_13 {T : Tetrahedron3} (hT : IsIsoscelesTetrahedron T) :
    Real.cos (∠ (T.points 0) T.circumcenter (T.points 2)) =
      Real.cos (∠ (T.points 1) T.circumcenter (T.points 3)) := by
  obtain ⟨_, h02, _⟩ := (isIsoscelesTetrahedron_iff_edges T).mp hT
  have hsq : dist (T.points 0) (T.points 2) ^ 2 = dist (T.points 1) (T.points 3) ^ 2 :=
    congrArg (· ^ 2) h02
  rw [dist_sq_eq_two_mul_circumradius_sq_sub T 0 2,
    dist_sq_eq_two_mul_circumradius_sq_sub T 1 3] at hsq
  have hR2 : 2 * T.circumradius ^ 2 ≠ 0 := by
    have hR : 0 < T.circumradius := T.circumradius_pos
    positivity
  exact mul_left_cancel₀ hR2 (by linarith)

/-- **Equations (`\ref{eqqq5}`)--(`\ref{eqqq6}`)**: in an isosceles tetrahedron,
$\cos \angle A_2 O A_3 = \cos \angle A_1 O A_4$. -/
theorem cos_angle_circumcenter_12_eq_03 {T : Tetrahedron3} (hT : IsIsoscelesTetrahedron T) :
    Real.cos (∠ (T.points 1) T.circumcenter (T.points 2)) =
      Real.cos (∠ (T.points 0) T.circumcenter (T.points 3)) := by
  obtain ⟨_, _, h03⟩ := (isIsoscelesTetrahedron_iff_edges T).mp hT
  have hsq : dist (T.points 1) (T.points 2) ^ 2 = dist (T.points 0) (T.points 3) ^ 2 :=
    congrArg (· ^ 2) h03.symm
  rw [dist_sq_eq_two_mul_circumradius_sq_sub T 1 2,
    dist_sq_eq_two_mul_circumradius_sq_sub T 0 3] at hsq
  have hR2 : 2 * T.circumradius ^ 2 ≠ 0 := by
    have hR : 0 < T.circumradius := T.circumradius_pos
    positivity
  exact mul_left_cancel₀ hR2 (by linarith)

/-- The circumcenter of any non-degenerate tetrahedron is distinct from all four vertices. -/
theorem circumcenter_not_mem_range (T : Tetrahedron3) :
    T.circumcenter ∉ Set.range T.points := by
  rintro ⟨i, hi⟩
  have h0 : dist T.circumcenter (T.points i) = 0 := dist_eq_zero.mpr hi.symm
  rw [T.dist_circumcenter_eq_circumradius' i] at h0
  linarith [T.circumradius_pos]

/-- In an isosceles tetrahedron, the unit direction vectors from the circumcenter to the four
vertices sum to zero. -/
theorem sum_unitVec_circumcenter_eq_zero {T : Tetrahedron3} (hT : IsIsoscelesTetrahedron T) :
    ∑ i : Fin 4, EuclideanGeometry.unitVec T.circumcenter (T.points i) = 0 := by
  have hdisp : T.IsDisphenoid := (isIsoscelesTetrahedron_iff T).mp hT
  have hcent : T.circumcenter = (4 : ℝ)⁻¹ • ∑ i : Fin 4, T.points i := by
    rw [← hdisp.centroid_eq_circumcenter, T.centroid_eq_smul_sum]
    norm_num
  have h4 : (4 : ℝ) • T.circumcenter = ∑ i : Fin 4, T.points i := by
    rw [hcent, smul_smul]
    norm_num
  have hsum_sub : ∑ i : Fin 4, (T.points i - T.circumcenter) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, ← h4, sub_self]
  have hunit : ∀ i : Fin 4,
      EuclideanGeometry.unitVec T.circumcenter (T.points i) =
        T.circumradius⁻¹ • (T.points i - T.circumcenter) := by
    intro i
    rw [EuclideanGeometry.unitVec_def, T.dist_circumcenter_eq_circumradius' i, vsub_eq_sub]
  simp_rw [hunit, ← Finset.smul_sum, hsum_sub, smul_zero]

/-- Cosine sum identity at the circumcenter of an isosceles tetrahedron:
$1 + \cos \angle A_1 O A_2 + \cos \angle A_1 O A_3 + \cos \angle A_2 O A_3 = 0$. -/
theorem one_add_cos_angle_circumcenter_sum_eq_zero {T : Tetrahedron3}
    (hT : IsIsoscelesTetrahedron T) :
    1 + Real.cos (∠ (T.points 0) T.circumcenter (T.points 1)) +
      Real.cos (∠ (T.points 0) T.circumcenter (T.points 2)) +
      Real.cos (∠ (T.points 1) T.circumcenter (T.points 2)) = 0 :=
  EuclideanGeometry.one_add_cos_angle_sum_eq_zero
    (circumcenter_not_mem_range T) (sum_unitVec_circumcenter_eq_zero hT)

/-- **Proposition 1**: if $T = A_1 A_2 A_3 A_4$ is an isosceles tetrahedron,
then its unique Fermat point $A_0$ coincides with its circumcenter $O$. -/
theorem fermatPoint3_eq_circumcenter_of_isIsosceles {T : Tetrahedron3}
    (hT : IsIsoscelesTetrahedron T) :
    fermatPoint3 T = T.circumcenter := by
  have hmin : EuclideanGeometry.IsFermatPoint T.points T.circumcenter :=
    (EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero (circumcenter_not_mem_range T)).mpr
      (sum_unitVec_circumcenter_eq_zero hT)
  exact (fermatPoint3_eq T hmin).symm

/-- **Proposition 1 (`\label{prop1}`, interior Fermat--Torricelli form)**: the circumcenter of an
isosceles tetrahedron is an interior Fermat--Torricelli point. -/
theorem isFermatTorricelliPoint_circumcenter_of_isIsosceles {T : Tetrahedron3}
    (hT : IsIsoscelesTetrahedron T) :
    IsFermatTorricelliPoint T T.circumcenter := by
  have hmin : EuclideanGeometry.IsFermatPoint T.points T.circumcenter :=
    (EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero (circumcenter_not_mem_range T)).mpr
      (sum_unitVec_circumcenter_eq_zero hT)
  rw [isFermatTorricelliPoint_iff]
  exact ⟨hmin,
    Affine.Simplex.isFermatPoint_mem_interior T (circumcenter_not_mem_range T) hmin⟩

/-- **Corollary 2**: if $T$ is an almost Platonic tetrahedron, then its Fermat
point coincides with its circumcenter. -/
theorem fermatPoint3_eq_circumcenter_of_isAlmostPlatonic {T : Tetrahedron3}
    (hT : IsAlmostPlatonicTetrahedron T) :
    fermatPoint3 T = T.circumcenter :=
  fermatPoint3_eq_circumcenter_of_isIsosceles hT.isIsosceles

/-- **Corollary 3**: if $T$ is a Platonic tetrahedron, then its Fermat point
coincides with its circumcenter. -/
theorem fermatPoint3_eq_circumcenter_of_isPlatonic {T : Tetrahedron3}
    (hT : IsPlatonicTetrahedron T) :
    fermatPoint3 T = T.circumcenter :=
  fermatPoint3_eq_circumcenter_of_isAlmostPlatonic hT.isAlmostPlatonic

/-! ### Definition 5, Proposition 2 (Natural Fermat--Torricelli Point), and Remark 1 -/

/-- **Definition 5 (configuration)**: a tetrahedron $T = A_1 A_2 A_3 A_4$ with circumradius
$a > 0$ has four equal edges $A_1 A_3 = A_2 A_4 = A_1 A_4 = A_2 A_3 = a\sqrt{3}$ and two opposite
equal edges $A_1 A_2 = A_3 A_4 = a\sqrt{2}$. -/
def IsNaturalFermatTorricelliSetup (T : Tetrahedron3) (a : ℝ) : Prop :=
  0 < a ∧ T.circumradius = a ∧
    dist (T.points 0) (T.points 1) = a * Real.sqrt 2 ∧
    dist (T.points 2) (T.points 3) = a * Real.sqrt 2 ∧
    dist (T.points 0) (T.points 2) = a * Real.sqrt 3 ∧
    dist (T.points 1) (T.points 3) = a * Real.sqrt 3 ∧
    dist (T.points 0) (T.points 3) = a * Real.sqrt 3 ∧
    dist (T.points 1) (T.points 2) = a * Real.sqrt 3

/-- Unfolding characterization of `IsNaturalFermatTorricelliSetup`. -/
@[simp]
theorem isNaturalFermatTorricelliSetup_iff (T : Tetrahedron3) (a : ℝ) :
    IsNaturalFermatTorricelliSetup T a ↔
      0 < a ∧ T.circumradius = a ∧
        dist (T.points 0) (T.points 1) = a * Real.sqrt 2 ∧
        dist (T.points 2) (T.points 3) = a * Real.sqrt 2 ∧
        dist (T.points 0) (T.points 2) = a * Real.sqrt 3 ∧
        dist (T.points 1) (T.points 3) = a * Real.sqrt 3 ∧
        dist (T.points 0) (T.points 3) = a * Real.sqrt 3 ∧
        dist (T.points 1) (T.points 2) = a * Real.sqrt 3 :=
  Iff.rfl

/-- Every natural Fermat--Torricelli tetrahedron is almost Platonic. -/
theorem IsNaturalFermatTorricelliSetup.isAlmostPlatonic {T : Tetrahedron3} {a : ℝ}
    (h : IsNaturalFermatTorricelliSetup T a) :
    IsAlmostPlatonicTetrahedron T := by
  obtain ⟨_, _, h01, h23, h02, h13, h03, h12⟩ := h
  rw [isAlmostPlatonicTetrahedron_iff, isIsoscelesTetrahedron_iff_edges]
  exact ⟨⟨h01.trans h23.symm, h02.trans h13.symm, h03.trans h12.symm⟩,
    Or.inr (Or.inr (h02.trans h03.symm))⟩

/-- **Definition 5**: $A_0$ is the *natural Fermat--Torricelli point* in $\mathbb{R}^3$ of $T$
if $A_0 = \mathrm{fermatPoint3}(T)$ for a natural Fermat--Torricelli configuration
`IsNaturalFermatTorricelliSetup T a`. -/
def IsNaturalFermatTorricelliPoint (T : Tetrahedron3) (A₀ : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ a : ℝ, IsNaturalFermatTorricelliSetup T a ∧ A₀ = fermatPoint3 T

/-- Unfolding characterization of `IsNaturalFermatTorricelliPoint`. -/
@[simp]
theorem isNaturalFermatTorricelliPoint_iff (T : Tetrahedron3) (A₀ : EuclideanSpace ℝ (Fin 3)) :
    IsNaturalFermatTorricelliPoint T A₀ ↔
      ∃ a : ℝ, IsNaturalFermatTorricelliSetup T a ∧ A₀ = fermatPoint3 T :=
  Iff.rfl

/-- Non-vacuity witness for Definition 5: for every $a > 0$, there exists a tetrahedron $T$ in
$\mathbb{R}^3$ satisfying `IsNaturalFermatTorricelliSetup T a`. -/
theorem exists_naturalFermatTorricelliSetup {a : ℝ} (ha : 0 < a) :
    ∃ T : Tetrahedron3, IsNaturalFermatTorricelliSetup T a := by
  let u : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[-1 / 2, -1 / 2, 1 / Real.sqrt 2],
      !₂[-1 / 2, -1 / 2, -1 / Real.sqrt 2]]
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ a • u i
  have hsqrt2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hinv_sqrt2_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, hsqrt2_sq]
    norm_num
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_sub_zero, Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
    rw [Fin.sum_univ_three] at h0 h1 h2
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 h1 h2
    have h0' : a * (-g 0 - 3 / 2 * g 1 - 3 / 2 * g 2) = 0 := by
      have : g 0 * (a * 0 - a * 1) + g 1 * (a * (-1 / 2) - a * 1) +
          g 2 * (a * (-1 / 2) - a * 1) = 0 := by
        simpa [pts, u] using h0
      linarith
    have h1' : a * (g 0 - 1 / 2 * g 1 - 1 / 2 * g 2) = 0 := by
      have : g 0 * (a * 1 - a * 0) + g 1 * (a * (-1 / 2) - a * 0) +
          g 2 * (a * (-1 / 2) - a * 0) = 0 := by
        simpa [pts, u] using h1
      linarith
    have h2' : (a / Real.sqrt 2) * (g 1 - g 2) = 0 := by
      have h2_eval : g 0 * (a * 0 - a * 0) + g 1 * (a * (1 / Real.sqrt 2) - a * 0) +
          g 2 * (a * (-1 / Real.sqrt 2) - a * 0) = 0 := by
        simpa [pts, u] using h2
      calc
        (a / Real.sqrt 2) * (g 1 - g 2)
            = g 0 * (a * 0 - a * 0) + g 1 * (a * (1 / Real.sqrt 2) - a * 0) +
                g 2 * (a * (-1 / Real.sqrt 2) - a * 0) := by ring
        _ = 0 := h2_eval
    have h2'' : g 1 - g 2 = 0 := (mul_eq_zero.mp h2').resolve_left (div_ne_zero ha.ne' hsqrt2)
    have h0'' : -g 0 - 3 / 2 * g 1 - 3 / 2 * g 2 = 0 :=
      (mul_eq_zero.mp h0').resolve_left ha.ne'
    have h1'' : g 0 - 1 / 2 * g 1 - 1 / 2 * g 2 = 0 :=
      (mul_eq_zero.mp h1').resolve_left ha.ne'
    intro i
    fin_cases i <;> simp <;> linarith
  let T : Tetrahedron3 := ⟨pts, hind⟩
  have hdist0 : ∀ i : Fin 4, dist (T.points i) 0 = a := by
    intro i
    have hsq : dist (T.points i) 0 ^ 2 = a ^ 2 := by
      have hcoord : dist (T.points i) 0 ^ 2 =
          a ^ 2 * (u i 0 ^ 2 + u i 1 ^ 2 + u i 2 ^ 2) := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
        simp only [T, pts, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, Real.dist_eq, sub_zero,
          sq_abs]
        ring
      rw [hcoord]
      fin_cases i <;> simp [u] <;> field_simp [hsqrt2] <;> norm_num
    exact (sq_eq_sq₀ dist_nonneg ha.le).mp hsq
  have hcent0 : T.centroid = 0 := by
    rw [T.centroid_eq_smul_sum, Fin.sum_univ_four]
    have hsum : T.points 0 + T.points 1 + T.points 2 + T.points 3 = 0 := by
      ext k
      fin_cases k <;> simp [T, pts, u] <;> ring
    rw [hsum, smul_zero]
  have hrad : T.circumradius = a := by
    have hmem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ affineSpan ℝ (Set.range T.points) := by
      rw [← hcent0]
      exact T.centroid_mem_affineSpan
    exact (T.eq_circumradius_of_dist_eq hmem hdist0).symm
  have hdist_u : ∀ i j : Fin 4, dist (T.points i) (T.points j) ^ 2 =
      a ^ 2 * ((u i 0 - u j 0) ^ 2 + (u i 1 - u j 1) ^ 2 + (u i 2 - u j 2) ^ 2) := by
    intro i j
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp only [T, pts, PiLp.smul_apply, smul_eq_mul, Real.dist_eq, sq_abs]
    ring
  have hdist_pair : ∀ (i j : Fin 4) (c : ℝ), 0 ≤ c →
      (u i 0 - u j 0) ^ 2 + (u i 1 - u j 1) ^ 2 + (u i 2 - u j 2) ^ 2 = c →
      dist (T.points i) (T.points j) = a * Real.sqrt c := by
    intro i j c hc hcoeff
    have hsq : dist (T.points i) (T.points j) ^ 2 = (a * Real.sqrt c) ^ 2 := by
      rw [hdist_u, hcoeff, mul_pow, Real.sq_sqrt hc]
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  refine ⟨T, ha, hrad, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hdist_pair 0 1 2 (by positivity) ?_
    simp [u]; norm_num
  · refine hdist_pair 2 3 2 (by positivity) ?_
    simp [u]; field_simp [hsqrt2]; norm_num
  · refine hdist_pair 0 2 3 (by positivity) ?_
    simp [u]; field_simp [hsqrt2]; norm_num
  · refine hdist_pair 1 3 3 (by positivity) ?_
    simp [u]; field_simp [hsqrt2]; norm_num
  · refine hdist_pair 0 3 3 (by positivity) ?_
    simp [u]; field_simp [hsqrt2]; norm_num
  · refine hdist_pair 1 2 3 (by positivity) ?_
    simp [u]; field_simp [hsqrt2]; norm_num

/-- **Proposition 2 and Figure 1**: at the natural
Fermat--Torricelli point $A_0$ of $T$, two opposite central angles are right angles ($\pi/2$) and
the remaining four central angles equal $2\pi/3$ ($120^\circ$). -/
theorem naturalFermatTorricelliPoint_angles {T : Tetrahedron3}
    {A₀ : EuclideanSpace ℝ (Fin 3)} (hA₀ : IsNaturalFermatTorricelliPoint T A₀) :
    ∠ (T.points 0) A₀ (T.points 1) = Real.pi / 2 ∧
      ∠ (T.points 2) A₀ (T.points 3) = Real.pi / 2 ∧
      ∠ (T.points 0) A₀ (T.points 2) = 2 * Real.pi / 3 ∧
      ∠ (T.points 1) A₀ (T.points 3) = 2 * Real.pi / 3 ∧
      ∠ (T.points 0) A₀ (T.points 3) = 2 * Real.pi / 3 ∧
      ∠ (T.points 1) A₀ (T.points 2) = 2 * Real.pi / 3 := by
  obtain ⟨a, hsetup, rfl⟩ := hA₀
  rw [fermatPoint3_eq_circumcenter_of_isAlmostPlatonic hsetup.isAlmostPlatonic]
  obtain ⟨ha, hR, h01, h23, h02, h13, h03, h12⟩ := hsetup
  have ha2 : 2 * a ^ 2 ≠ 0 := by positivity
  have hright : ∀ i j : Fin 4,
      dist (T.points i) (T.points j) = a * Real.sqrt 2 →
      ∠ (T.points i) T.circumcenter (T.points j) = Real.pi / 2 := by
    intro i j hij
    have hlaw := dist_sq_eq_two_mul_circumradius_sq_sub T i j
    rw [hij, hR, mul_pow, Real.sq_sqrt (by positivity)] at hlaw
    have hcos : Real.cos (∠ (T.points i) T.circumcenter (T.points j)) =
        Real.cos (Real.pi / 2) := by
      rw [Real.cos_pi_div_two]
      exact mul_left_cancel₀ ha2 (by linarith)
    exact Real.injOn_cos
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos
  have htwo_thirds : ∀ i j : Fin 4,
      dist (T.points i) (T.points j) = a * Real.sqrt 3 →
      ∠ (T.points i) T.circumcenter (T.points j) = 2 * Real.pi / 3 := by
    intro i j hij
    have hlaw := dist_sq_eq_two_mul_circumradius_sq_sub T i j
    rw [hij, hR, mul_pow, Real.sq_sqrt (by positivity)] at hlaw
    have hcos_val : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hcos : Real.cos (∠ (T.points i) T.circumcenter (T.points j)) =
        Real.cos (2 * Real.pi / 3) := by
      rw [hcos_val]
      exact mul_left_cancel₀ ha2 (by linarith)
    exact Real.injOn_cos
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos
  exact ⟨hright 0 1 h01, hright 2 3 h23, htwo_thirds 0 2 h02, htwo_thirds 1 3 h13,
    htwo_thirds 0 3 h03, htwo_thirds 1 2 h12⟩

/-- **Remark 1 and Figure 2**: in the planar Fermat--Torricelli problem for
three points $p_0, p_1, p_2 \in \mathbb{R}^2$, any interior Fermat point $A_0 \notin \{p_0, p_1,
p_2\}$ satisfies the classical Torricelli equiangular condition
$\angle p_0 A_0 p_1 = \angle p_1 A_0 p_2 = \angle p_0 A_0 p_2 = 2\pi/3$. -/
theorem planar_torricelli_equiangular
    (p : Fin 3 → EuclideanSpace ℝ (Fin 2)) (A₀ : EuclideanSpace ℝ (Fin 2))
    (hnot : A₀ ∉ Set.range p) (hmin : EuclideanGeometry.IsFermatPoint p A₀) :
    ∠ (p 0) A₀ (p 1) = 2 * Real.pi / 3 ∧
      ∠ (p 1) A₀ (p 2) = 2 * Real.pi / 3 ∧
      ∠ (p 0) A₀ (p 2) = 2 * Real.pi / 3 :=
  EuclideanGeometry.angle_eq_two_pi_div_three_of_sum_unitVec_eq_zero hnot
    ((EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hnot).mp hmin)

/-- The three vertices of a non-degenerate triangle in $\mathbb{R}^2$ are not collinear. -/
theorem not_collinear_triangle (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ¬ Collinear ℝ (Set.range T.points) := by
  intro hcol
  have heq : Set.range T.points = {T.points 0, T.points 1, T.points 2} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hlin : AffineIndependent ℝ ![T.points 0, T.points 1, T.points 2] := by
    have hcomp : T.points = ![T.points 0, T.points 1, T.points 2] := by
      ext i
      fin_cases i <;> rfl
    exact hcomp ▸ T.independent
  rw [heq] at hcol
  exact (affineIndependent_iff_not_collinear_set.mp hlin) hcol

/-- **Remark 1 and Figure 2 (`\label{figg2}`, corner-angle condition)**: for any non-degenerate
triangle $T$ in $\mathbb{R}^2$ whose three corner angles are strictly less than $2\pi / 3$
($120^\circ$), the unique Fermat point $A_0$ lies strictly in the interior $T.\mathrm{interior}$
and sees every edge of $T$ under the angle $2\pi / 3$. -/
theorem planar_torricelli_of_corner_angles_lt
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (h0 : ∠ (T.points 1) (T.points 0) (T.points 2) < 2 * Real.pi / 3)
    (h1 : ∠ (T.points 0) (T.points 1) (T.points 2) < 2 * Real.pi / 3)
    (h2 : ∠ (T.points 0) (T.points 2) (T.points 1) < 2 * Real.pi / 3) :
    let A₀ := EuclideanGeometry.fermatPoint T.points (not_collinear_triangle T)
    EuclideanGeometry.IsFermatPoint T.points A₀ ∧
      A₀ ∈ T.interior ∧
      A₀ ∉ Set.range T.points ∧
      ∠ (T.points 0) A₀ (T.points 1) = 2 * Real.pi / 3 ∧
      ∠ (T.points 1) A₀ (T.points 2) = 2 * Real.pi / 3 ∧
      ∠ (T.points 0) A₀ (T.points 2) = 2 * Real.pi / 3 := by
  dsimp only
  set A₀ := EuclideanGeometry.fermatPoint T.points (not_collinear_triangle T)
  have hmin : EuclideanGeometry.IsFermatPoint T.points A₀ :=
    EuclideanGeometry.fermatPoint_spec T.points (not_collinear_triangle T)
  have hcos_gt : ∀ {a b c : Fin 3}, a ≠ b → a ≠ c →
      ∠ (T.points b) (T.points a) (T.points c) < 2 * Real.pi / 3 →
      1 < ‖EuclideanGeometry.unitVec (T.points a) (T.points b) +
        EuclideanGeometry.unitVec (T.points a) (T.points c)‖ := by
    intro a b c hab hac hang
    have hpab : T.points a ≠ T.points b := T.independent.injective.ne hab
    have hpac : T.points a ≠ T.points c := T.independent.injective.ne hac
    have hcos_lt : Real.cos (2 * Real.pi / 3) <
        Real.cos (∠ (T.points b) (T.points a) (T.points c)) :=
      Real.strictAntiOn_cos
        ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hang
    have hcos_val : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsq : 1 < ‖EuclideanGeometry.unitVec (T.points a) (T.points b) +
        EuclideanGeometry.unitVec (T.points a) (T.points c)‖ ^ 2 := by
      rw [norm_add_sq_real, EuclideanGeometry.norm_unitVec hpab,
        EuclideanGeometry.norm_unitVec hpac,
        EuclideanGeometry.inner_unitVec_eq_cos_angle hpab hpac]
      linarith [hcos_val, hcos_lt]
    exact (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp (by simpa using hsq)
  have hnot : A₀ ∉ Set.range T.points := by
    rintro ⟨i, hi⟩
    have hdist : ∀ j ∈ Finset.univ.erase i, T.points i ≠ T.points j := fun j hj ↦
      T.independent.injective.ne (Finset.ne_of_mem_erase hj).symm
    have hgt : 1 < ‖∑ j ∈ Finset.univ.erase i,
        EuclideanGeometry.unitVec (T.points i) (T.points j)‖ := by
      fin_cases i
      · change 1 < ‖∑ j ∈ Finset.univ.erase (0 : Fin 3),
            EuclideanGeometry.unitVec (T.points 0) (T.points j)‖
        have her : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
        rw [her, Finset.sum_pair (by decide)]
        exact hcos_gt (by decide) (by decide) h0
      · change 1 < ‖∑ j ∈ Finset.univ.erase (1 : Fin 3),
            EuclideanGeometry.unitVec (T.points 1) (T.points j)‖
        have her : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
        rw [her, Finset.sum_pair (by decide)]
        exact hcos_gt (by decide) (by decide) h1
      · change 1 < ‖∑ j ∈ Finset.univ.erase (2 : Fin 3),
            EuclideanGeometry.unitVec (T.points 2) (T.points j)‖
        have her : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
        rw [her, Finset.sum_pair (by decide)]
        exact hcos_gt (by decide) (by decide) h2
    exact EuclideanGeometry.not_isFermatPoint_of_one_lt_norm_sum_unitVec
      T.points i hdist hgt (hi ▸ hmin)
  have hint : A₀ ∈ T.interior :=
    Affine.Simplex.isFermatPoint_mem_interior T hnot hmin
  obtain ⟨ha01, ha12, ha02⟩ := planar_torricelli_equiangular T.points A₀ hnot hmin
  exact ⟨hmin, hint, hnot, ha01, ha12, ha02⟩

/-! ### Proposition 3 (Geometric Plasticity Under Positive Ray Scaling) -/

/-- **Proposition 3**: if $T = A_1 A_2 A_3 A_4$ is an
isosceles tetrahedron with Fermat point $A_0$, and each vertex $A_i'$ of $T'$ lies on the open
ray from $A_0$ through $A_i$ ($A_i' - A_0 = t_i (A_i - A_0)$ with $t_i > 0$), then under the
Sturm--Lindelöf interior condition at the vertices of $T'$, the Fermat point of $T'$ remains
unchanged: $A_0' = A_0$. -/
theorem fermatPoint3_ray_plasticity {T T' : Tetrahedron3} (hT : IsIsoscelesTetrahedron T)
    {A₀ : EuclideanSpace ℝ (Fin 3)} (hA₀ : A₀ = fermatPoint3 T)
    {t : Fin 4 → ℝ} (ht : ∀ i : Fin 4, 0 < t i)
    (hray : ∀ i : Fin 4, T'.points i - A₀ = t i • (T.points i - A₀))
    (hgt : ∀ i : Fin 4,
      1 < ‖∑ j ∈ Finset.univ.erase i, EuclideanGeometry.unitVec (T'.points j) (T'.points i)‖) :
    fermatPoint3 T' = A₀ := by
  have hA₀_circ : A₀ = T.circumcenter := hA₀.trans (fermatPoint3_eq_circumcenter_of_isIsosceles hT)
  have hnot : A₀ ∉ Set.range T.points := hA₀_circ ▸ circumcenter_not_mem_range T
  have hnot' : A₀ ∉ Set.range T'.points := by
    rintro ⟨i, hi⟩
    have h0 : t i • (T.points i - A₀) = 0 := by rw [← hray i, hi, sub_self]
    rcases smul_eq_zero.mp h0 with hti | hpi
    · exact (ht i).ne' hti
    · exact hnot ⟨i, sub_eq_zero.mp hpi⟩
  have hunit_eq : ∀ i : Fin 4,
      EuclideanGeometry.unitVec A₀ (T'.points i) = EuclideanGeometry.unitVec A₀ (T.points i) := by
    intro i
    rw [EuclideanGeometry.unitVec_def, EuclideanGeometry.unitVec_def, vsub_eq_sub, vsub_eq_sub,
      hray i, dist_eq_norm_vsub' _ A₀ (T'.points i), dist_eq_norm_vsub' _ A₀ (T.points i),
      vsub_eq_sub, vsub_eq_sub, hray i, norm_smul, Real.norm_of_nonneg (ht i).le,
      mul_inv, smul_smul]
    congr 1
    have hti : t i ≠ 0 := (ht i).ne'
    field_simp [hti]
  have hsum_T : ∑ i : Fin 4, EuclideanGeometry.unitVec A₀ (T.points i) = 0 :=
    hA₀_circ ▸ sum_unitVec_circumcenter_eq_zero hT
  have hsum_T' : ∑ i : Fin 4, EuclideanGeometry.unitVec A₀ (T'.points i) = 0 := by
    simp_rw [hunit_eq]
    exact hsum_T
  have hmin' : EuclideanGeometry.IsFermatPoint T'.points A₀ :=
    (EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hnot').mpr hsum_T'
  have hmin_sl : EuclideanGeometry.IsFermatPoint T'.points (fermatPoint3 T') :=
    ((isFermatTorricelliPoint_iff T' (fermatPoint3 T')).mp
      (sturm_lindelof_torricelli T' hgt).1).1
  exact (EuclideanGeometry.existsUnique_isFermatPoint T'.points (not_collinear_points T')).unique
    hmin_sl hmin'

/-- **Proposition 3 (`\label{nonregulartetrahedraft}`, unconditional ray-scaling form)**: without
requiring the extra vertex-norm hypothesis `hgt`, positive radial scaling of an isosceles
tetrahedron $T$ from its Fermat point $A_0$ preserves the Fermat point ($A_0' = A_0$) directly
by `EuclideanGeometry.isFermatPoint_of_ray_scale`. -/
theorem fermatPoint3_ray_plasticity' {T T' : Tetrahedron3} (hT : IsIsoscelesTetrahedron T)
    {A₀ : EuclideanSpace ℝ (Fin 3)} (hA₀ : A₀ = fermatPoint3 T)
    {t : Fin 4 → ℝ} (ht : ∀ i : Fin 4, 0 < t i)
    (hray : ∀ i : Fin 4, T'.points i - A₀ = t i • (T.points i - A₀)) :
    fermatPoint3 T' = A₀ := by
  have hA₀_circ : A₀ = T.circumcenter := hA₀.trans (fermatPoint3_eq_circumcenter_of_isIsosceles hT)
  have hnot : A₀ ∉ Set.range T.points := hA₀_circ ▸ circumcenter_not_mem_range T
  have hmin : EuclideanGeometry.IsFermatPoint T.points A₀ := hA₀ ▸ fermatPoint3_spec T
  have hmin' : EuclideanGeometry.IsFermatPoint T'.points A₀ :=
    EuclideanGeometry.isFermatPoint_of_ray_scale hnot hmin ht (by
      intro i
      simpa only [vsub_eq_sub] using hray i)
  exact (fermatPoint3_eq T' hmin').symm

/-- Concrete non-isosceles plasticity witness: radially scaling one vertex of the regular
tetrahedron by $2$ along the ray from the origin yields a non-isosceles tetrahedron whose Fermat
point remains at the origin. -/
theorem exists_nonIsosceles_ray_plasticity :
    ∃ (T T' : Tetrahedron3), IsIsoscelesTetrahedron T ∧ ¬ IsIsoscelesTetrahedron T' ∧
      fermatPoint3 T' = fermatPoint3 T := by
  let T : Tetrahedron3 := EuclideanGeometry.regularTetrahedron
  have hT : IsIsoscelesTetrahedron T :=
    (isIsoscelesTetrahedron_iff T).mpr EuclideanGeometry.isDisphenoid_regularTetrahedron
  have hcent0 : T.centroid = 0 := by
    rw [T.centroid_eq_smul_sum, Fin.sum_univ_four]
    have hsum : T.points 0 + T.points 1 + T.points 2 + T.points 3 = 0 := by
      ext k
      fin_cases k <;>
        simp [T, EuclideanGeometry.regularTetrahedron_points,
          EuclideanGeometry.regularTetrahedronVertices_def]
    rw [hsum, smul_zero]
  have hA₀ : (0 : EuclideanSpace ℝ (Fin 3)) = fermatPoint3 T := by
    rw [fermatPoint3_eq_circumcenter_of_isIsosceles hT,
      ← ((isIsoscelesTetrahedron_iff T).mp hT).centroid_eq_circumcenter, hcent0]
  let t : Fin 4 → ℝ := ![2, 1, 1, 1]
  have ht : ∀ i : Fin 4, 0 < t i := by
    intro i
    fin_cases i <;> simp [t]
  let pts' : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦ t i • T.points i
  have hind' : AffineIndependent ℝ pts' := by
    rw [affineIndependent_iff_linearIndependent_sub_zero, Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
    rw [Fin.sum_univ_three] at h0 h1 h2
    simp [pts', t, T, EuclideanGeometry.regularTetrahedron_points,
      EuclideanGeometry.regularTetrahedronVertices_def] at h0 h1 h2
    intro i
    fin_cases i <;> simp <;> linarith
  let T' : Tetrahedron3 := ⟨pts', hind'⟩
  have hray : ∀ i : Fin 4, T'.points i - 0 = t i • (T.points i - 0) := by
    intro i
    simp [T', pts']
  have hnot_iso : ¬ IsIsoscelesTetrahedron T' := by
    rw [isIsoscelesTetrahedron_iff_edges]
    rintro ⟨h01, _, _⟩
    have hsq : dist (T'.points 0) (T'.points 1) ^ 2 = dist (T'.points 2) (T'.points 3) ^ 2 :=
      congrArg (· ^ 2) h01
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three] at hsq
    simp [T', pts', t, T, EuclideanGeometry.regularTetrahedron_points,
      EuclideanGeometry.regularTetrahedronVertices_def, Real.dist_eq] at hsq
    norm_num at hsq
  exact ⟨T, T', hT, hnot_iso, (fermatPoint3_ray_plasticity' hT hA₀ ht hray).trans hA₀⟩

end Papers.arxiv_2405_08004

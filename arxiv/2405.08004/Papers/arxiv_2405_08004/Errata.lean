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

public import Papers.arxiv_2405_08004.QuadraticExplicit

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Compiled-Source Discrepancy Counterexamples (`arXiv:2405.08004v1`)

This module provides formal standard-Lean-axioms disproofs on genuine Euclidean spaces and
3-simplices for every localized mathematical discrepancy in Anastasios N. Zachos, *A class of
explicit solutions for the Fermat problem for tetrahedra* (`arXiv:2405.08004v1`):

* `erratum_thm1_distinct_lines_false`: refutes the literal *"distinct lines"* condition of
  Theorem 1 (`\label{thm1}`, lines 218--219) on both parallel distinct lines and intersecting
  non-parallel distinct lines.
* `erratum_coseq4_printed_false`: refutes the printed index typo $\cos \angle A_2 A_0 A_4$ in
  Theorem 3 equation (`\ref{coseq4}`, line 262) on an interior Fermat--Torricelli tetrahedron.
* `erratum_eq10_printed_false`: refutes the omitted square root in equation (`\ref{eq10fund1}`,
  line 571) on `EuclideanGeometry.regularTetrahedron`.
* `erratum_a13_upper_bound_false`: proves $x(a_{12}, \omega) < a_{13}$ under Theorem 4's
  hypotheses, refuting the printed upper bound $a_{13} < x$ at lines 560 and 643.
* `erratum_a34_bounds_false`: refutes the vacuous double inequality
  $z \sin\omega < a_{34} < z \sin\omega$ (line 564) and shows $z < a_{34}$ on
  `EuclideanGeometry.regularTetrahedron` ($\cos\omega = -1/3 \le 0$), refuting line 659.
* `erratum_eq17_eq18_acute_false`: refutes the $\cos\omega > 0$ branch of Theorem 4
  (`\ref{eq17fund3}`, `\ref{eq18fund4}`, and line 659's $z \sin\omega < a_{34} < z$) on an explicit
  acute $3$-simplex with $\omega = \pi/3$, $x = y = 1$, $z = 4$, $d = 1$.
* `theorem4_acute_sharp_branch_example`: exhibits an acute $3$-simplex ($\omega = \pi/3$,
  $x = y = 1$, $z = 4$, $d = 3$) satisfying $z \cos\omega \le d < z$, showing why
  $z \cos\omega \le d$ is strictly sharper than $\cos\omega \le 0 \lor z \le d$.
-/

public section

open PaperLib
open scoped EuclideanGeometry RealInnerProductSpace Matrix

namespace Papers.arxiv_2405_08004

/-! ### Theorem 1 (`\label{thm1}`, lines 218--219): distinct projections counterexamples -/

/-- **Erratum (Theorem 1, lines 218--219)**: Euclidean distance along a line in
$\mathbb{R}^3 \times \mathbb{R}^3$ whose projections onto the two factors are distinct affine lines
need not be strictly convex: it fails both for parallel distinct lines moved at equal velocity
(constant distance $1$) and for non-parallel intersecting distinct lines meeting simultaneously at
the origin ($d(t) = |t|\sqrt{2}$, linear on $[0, \infty)$). -/
theorem erratum_thm1_distinct_lines_false :
    (∃ x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin 3),
      x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧
      Set.range (AffineMap.lineMap (k := ℝ) x₁ x₂) ≠
        Set.range (AffineMap.lineMap (k := ℝ) y₁ y₂) ∧
      ¬ StrictConvexOn ℝ Set.univ
        (fun t : ℝ ↦ dist (AffineMap.lineMap x₁ x₂ t) (AffineMap.lineMap y₁ y₂ t))) ∧
    (∃ x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin 3),
      x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧
      (∃ p : EuclideanSpace ℝ (Fin 3),
        p ∈ Set.range (AffineMap.lineMap (k := ℝ) x₁ x₂) ∩
          Set.range (AffineMap.lineMap (k := ℝ) y₁ y₂)) ∧
      Set.range (AffineMap.lineMap (k := ℝ) x₁ x₂) ≠
        Set.range (AffineMap.lineMap (k := ℝ) y₁ y₂) ∧
      ¬ StrictConvexOn ℝ Set.univ
        (fun t : ℝ ↦ dist (AffineMap.lineMap x₁ x₂ t) (AffineMap.lineMap y₁ y₂ t))) := by
  refine ⟨?_, ?_⟩
  · let x₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let x₂ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let y₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    let y₂ : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
    refine ⟨x₁, x₂, y₁, y₂, ?_, ?_, ?_, ?_⟩
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simp [x₁, x₂] at h0
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simp [y₁, y₂] at h0
    · intro hr
      have hmem : x₁ ∈ Set.range (AffineMap.lineMap (k := ℝ) y₁ y₂) := by
        rw [← hr]
        exact ⟨0, by simp⟩
      obtain ⟨t, ht⟩ := hmem
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ht
      simp [AffineMap.lineMap_apply_module, x₁, y₁, y₂] at h1
    · intro hsc
      have hconst : ∀ t : ℝ,
          dist (AffineMap.lineMap x₁ x₂ t) (AffineMap.lineMap y₁ y₂ t) = 1 := by
        intro t
        have hsq : dist (AffineMap.lineMap x₁ x₂ t) (AffineMap.lineMap y₁ y₂ t) ^ 2 = 1 := by
          rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
          simp [AffineMap.lineMap_apply_module, x₁, x₂, y₁, y₂, Real.dist_eq]
        exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by simpa using hsq)
      have hlt := hsc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (by norm_num)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hlt
      rw [hconst (1 / 2), hconst 0, hconst 1] at hlt
      norm_num at hlt
  · let x₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let x₂ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let y₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let y₂ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    refine ⟨x₁, x₂, y₁, y₂, ?_, ?_, ⟨0, ⟨0, by simp [x₁]⟩, ⟨0, by simp [y₁]⟩⟩, ?_, ?_⟩
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simp [x₁, x₂] at h0
    · intro h
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
      simp [y₁, y₂] at h1
    · intro hr
      have hmem : x₂ ∈ Set.range (AffineMap.lineMap (k := ℝ) y₁ y₂) := by
        rw [← hr]
        exact ⟨1, by simp⟩
      obtain ⟨t, ht⟩ := hmem
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) ht
      simp [AffineMap.lineMap_apply_module, x₂, y₁, y₂] at h0
    · intro hsc
      have hval : ∀ t : ℝ, 0 ≤ t →
          dist (AffineMap.lineMap x₁ x₂ t) (AffineMap.lineMap y₁ y₂ t) = t * Real.sqrt 2 := by
        intro t ht
        have hsq :
            dist (AffineMap.lineMap x₁ x₂ t) (AffineMap.lineMap y₁ y₂ t) ^ 2 =
              (t * Real.sqrt 2) ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by positivity)]
          simp [AffineMap.lineMap_apply_module, x₁, x₂, y₁, y₂, Real.dist_eq]
          ring
        exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
      have hlt := hsc.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (3 : ℝ)) (by norm_num)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hlt
      have h2 : (1 / 2 : ℝ) * 1 + 1 / 2 * 3 = 2 := by norm_num
      rw [h2, hval 2 (by norm_num), hval 1 (by norm_num), hval 3 (by norm_num)] at hlt
      linarith

/-! ### Theorem 3 (`\label{coseq4}`, line 262): printed index typo counterexample -/

/-- **Erratum (`\ref{coseq4}` index typo)**: on the concrete unit-ray tetrahedron
$A_1 = (3/5, 4/5, 0)$, $A_2 = (3/5, -4/5, 0)$, $A_3 = (-3/5, 12/25, 16/25)$,
$A_4 = (-3/5, -12/25, -16/25)$, $A_0 = 0$ is an interior Fermat--Torricelli point, yet the
printed sum $1 + \cos \angle A_1 A_0 A_2 + \cos \angle A_1 A_0 A_3 + \cos \angle A_2 A_0 A_4$
equals $96/125 \ne 0$. -/
theorem erratum_coseq4_printed_false :
    ∃ T : Tetrahedron3,
      fermatPoint3 T = 0 ∧
        IsFermatTorricelliPoint T 0 ∧
        (0 : EuclideanSpace ℝ (Fin 3)) ∉ Set.range T.points ∧
        1 + Real.cos (∠ (T.points 0) 0 (T.points 1)) +
          Real.cos (∠ (T.points 0) 0 (T.points 2)) +
          Real.cos (∠ (T.points 1) 0 (T.points 3)) = 96 / 125 ∧
        1 + Real.cos (∠ (T.points 0) 0 (T.points 1)) +
          Real.cos (∠ (T.points 0) 0 (T.points 2)) +
          Real.cos (∠ (T.points 1) 0 (T.points 3)) ≠ 0 := by
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![!₂[3 / 5, 4 / 5, 0], !₂[3 / 5, -4 / 5, 0],
      !₂[-3 / 5, 12 / 25, 16 / 25], !₂[-3 / 5, -12 / 25, -16 / 25]]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_sub_zero, Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
    rw [Fin.sum_univ_three] at h0 h1 h2
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 h1 h2
    have h0' : g 0 * (3 / 5 - 3 / 5) + g 1 * (-3 / 5 - 3 / 5) +
        g 2 * (-3 / 5 - 3 / 5) = 0 := by simpa [pts] using h0
    have h1' : g 0 * (-4 / 5 - 4 / 5) + g 1 * (12 / 25 - 4 / 5) +
        g 2 * (-12 / 25 - 4 / 5) = 0 := by simpa [pts] using h1
    have h2' : g 0 * (0 - 0) + g 1 * (16 / 25 - 0) + g 2 * (-16 / 25 - 0) = 0 := by
      simpa [pts] using h2
    intro i
    fin_cases i <;> simp <;> linarith
  let T : Tetrahedron3 := ⟨pts, hind⟩
  have hdist1 : ∀ i : Fin 4, dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points i) = 1 := by
    intro i
    have hsq : dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points i) ^ 2 = 1 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      fin_cases i <;> simp [T, pts] <;> norm_num
    exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by simpa using hsq)
  have hnot0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ Set.range T.points := by
    rintro ⟨i, hi⟩
    have hd := hdist1 i
    rw [hi, dist_self] at hd
    norm_num at hd
  have hfp : fermatPoint3 T = 0 := by
    symm
    apply fermatPoint3_eq
    rw [EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hnot0, Fin.sum_univ_four]
    simp only [EuclideanGeometry.unitVec_def, hdist1, inv_one, one_smul, vsub_eq_sub, sub_zero]
    ext k
    fin_cases k <;> simp [T, pts] <;> norm_num
  have hft : IsFermatTorricelliPoint T 0 := by
    have hmin : EuclideanGeometry.IsFermatPoint T.points 0 := hfp ▸ fermatPoint3_spec T
    exact (isFermatTorricelliPoint_iff T 0).mpr
      ⟨hmin, Affine.Simplex.isFermatPoint_mem_interior T hnot0 hmin⟩
  have hcos_pair : ∀ i j : Fin 4,
      Real.cos (∠ (T.points i) 0 (T.points j)) = ⟪T.points i, T.points j⟫ := by
    intro i j
    have hi : (0 : EuclideanSpace ℝ (Fin 3)) ≠ T.points i := fun h ↦ hnot0 ⟨i, h.symm⟩
    have hj : (0 : EuclideanSpace ℝ (Fin 3)) ≠ T.points j := fun h ↦ hnot0 ⟨j, h.symm⟩
    rw [← EuclideanGeometry.inner_unitVec_eq_cos_angle hi hj,
      EuclideanGeometry.unitVec_def, EuclideanGeometry.unitVec_def,
      hdist1, hdist1, inv_one, one_smul, one_smul, vsub_eq_sub, sub_zero, vsub_eq_sub, sub_zero]
  have h01 : Real.cos (∠ (T.points 0) 0 (T.points 1)) = -7 / 25 := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [T, pts]; norm_num
  have h02 : Real.cos (∠ (T.points 0) 0 (T.points 2)) = 3 / 125 := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [T, pts]; norm_num
  have h13 : Real.cos (∠ (T.points 1) 0 (T.points 3)) = 3 / 125 := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [T, pts]; norm_num
  refine ⟨T, hfp, hft, hnot0, ?_, ?_⟩ <;> linarith

/-! ### Regular-tetrahedron and general Section 3 errata (`\ref{eq10fund1}`, lines 560--659) -/

private lemma dist_zero_regularTetrahedron (i : Fin 4) :
    dist (0 : EuclideanSpace ℝ (Fin 3)) (EuclideanGeometry.regularTetrahedron.points i) =
      Real.sqrt 3 := by
  have hsq :
      dist (0 : EuclideanSpace ℝ (Fin 3)) (EuclideanGeometry.regularTetrahedron.points i) ^ 2 =
        Real.sqrt 3 ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    fin_cases i <;>
      simp [EuclideanGeometry.regularTetrahedron_points,
        EuclideanGeometry.regularTetrahedronVertices_def] <;>
      norm_num
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp hsq

private lemma fermatPoint3_regularTetrahedron :
    fermatPoint3 EuclideanGeometry.regularTetrahedron = 0 := by
  symm
  apply fermatPoint3_eq
  have hnot :
      (0 : EuclideanSpace ℝ (Fin 3)) ∉ Set.range EuclideanGeometry.regularTetrahedron.points := by
    rintro ⟨i, hi⟩
    have h0 := dist_zero_regularTetrahedron i
    rw [hi, dist_self] at h0
    have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  rw [EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hnot, Fin.sum_univ_four]
  simp only [EuclideanGeometry.unitVec_def, dist_zero_regularTetrahedron, vsub_eq_sub, sub_zero,
    ← smul_add]
  have hsum : EuclideanGeometry.regularTetrahedron.points 0 +
      EuclideanGeometry.regularTetrahedron.points 1 +
      EuclideanGeometry.regularTetrahedron.points 2 +
      EuclideanGeometry.regularTetrahedron.points 3 = 0 := by
    ext k
    fin_cases k <;>
      simp [EuclideanGeometry.regularTetrahedron_points,
        EuclideanGeometry.regularTetrahedronVertices_def]
  rw [hsum, smul_zero]

private lemma dist_regularTetrahedron {i j : Fin 4} (hij : i ≠ j) :
    dist (EuclideanGeometry.regularTetrahedron.points i)
      (EuclideanGeometry.regularTetrahedron.points j) = 2 * Real.sqrt 2 := by
  have hsq :
      dist (EuclideanGeometry.regularTetrahedron.points i)
        (EuclideanGeometry.regularTetrahedron.points j) ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by positivity)]
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      simp [Real.dist_eq, EuclideanGeometry.regularTetrahedron_points,
        EuclideanGeometry.regularTetrahedronVertices_def]
      norm_num
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

private lemma cos_angle_zero_regularTetrahedron {i j : Fin 4} (hij : i ≠ j) :
    Real.cos (∠ (EuclideanGeometry.regularTetrahedron.points i)
      (fermatPoint3 EuclideanGeometry.regularTetrahedron)
      (EuclideanGeometry.regularTetrahedron.points j)) = -(1 / 3 : ℝ) := by
  rw [fermatPoint3_regularTetrahedron]
  have hi : (0 : EuclideanSpace ℝ (Fin 3)) ≠ EuclideanGeometry.regularTetrahedron.points i := by
    intro h
    have hd := dist_zero_regularTetrahedron i
    rw [h, dist_self] at hd
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hj : (0 : EuclideanSpace ℝ (Fin 3)) ≠ EuclideanGeometry.regularTetrahedron.points j := by
    intro h
    have hd := dist_zero_regularTetrahedron j
    rw [h, dist_self] at hd
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  rw [← EuclideanGeometry.inner_unitVec_eq_cos_angle hi hj,
    EuclideanGeometry.unitVec_def, EuclideanGeometry.unitVec_def,
    dist_zero_regularTetrahedron, dist_zero_regularTetrahedron,
    real_inner_smul_left, real_inner_smul_right, vsub_eq_sub, sub_zero, vsub_eq_sub, sub_zero]
  have hinner : ⟪EuclideanGeometry.regularTetrahedron.points i,
      EuclideanGeometry.regularTetrahedron.points j⟫ = -1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      simp [EuclideanGeometry.regularTetrahedron_points,
        EuclideanGeometry.regularTetrahedronVertices_def]
  rw [hinner]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  calc
    (Real.sqrt 3)⁻¹ * ((Real.sqrt 3)⁻¹ * -1) = -((Real.sqrt 3 * Real.sqrt 3)⁻¹) := by
      rw [mul_inv]; ring
    _ = -(1 / 3 : ℝ) := by rw [h3]; norm_num

/-- **Erratum (`\ref{eq10fund1}`)**: on `EuclideanGeometry.regularTetrahedron`, the repaired
formula `xExplicit` equals the true distance $a_{01} = \sqrt{3}$, whereas the printed expression
`xPrinted` (which omitted the square root on $1 - \cos \omega$) evaluates to $3/2 \ne \sqrt{3}$. -/
theorem erratum_eq10_printed_false :
    let T := EuclideanGeometry.regularTetrahedron
    let A₀ := fermatPoint3 T
    let ω := ∠ (T.points 0) A₀ (T.points 1)
    let a₁₂ := dist (T.points 0) (T.points 1)
    xExplicit a₁₂ ω = dist A₀ (T.points 0) ∧
      dist A₀ (T.points 0) = Real.sqrt 3 ∧
      xPrinted a₁₂ ω = 3 / 2 ∧
      xPrinted a₁₂ ω ≠ dist A₀ (T.points 0) := by
  dsimp only
  set T := EuclideanGeometry.regularTetrahedron
  have hdist0 : dist (fermatPoint3 T) (T.points 0) = Real.sqrt 3 := by
    rw [fermatPoint3_regularTetrahedron, dist_zero_regularTetrahedron]
  have ha12 : dist (T.points 0) (T.points 1) = 2 * Real.sqrt 2 :=
    dist_regularTetrahedron (by decide)
  have hcos : Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) = -(1 / 3 : ℝ) :=
    cos_angle_zero_regularTetrahedron (by decide)
  have h43 : (1 - -(1 / 3 : ℝ)) = 4 / 3 := by norm_num
  have hx_exp : xExplicit (dist (T.points 0) (T.points 1))
      (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) = Real.sqrt 3 := by
    rw [xExplicit_def, ha12, hcos, h43]
    have hsq : (Real.sqrt 2 * (2 * Real.sqrt 2) / (2 * Real.sqrt (4 / 3))) ^ 2 =
        Real.sqrt 3 ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      norm_num
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hx_pr : xPrinted (dist (T.points 0) (T.points 1))
      (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) = 3 / 2 := by
    rw [xPrinted_def, ha12, hcos]
    have h2 : Real.sqrt 2 * (2 * Real.sqrt 2) = 4 := by
      calc
        Real.sqrt 2 * (2 * Real.sqrt 2) = 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = 2 * 2 := by rw [Real.mul_self_sqrt (by positivity)]
        _ = 4 := by norm_num
    rw [h2]
    norm_num
  have hne : (3 / 2 : ℝ) ≠ Real.sqrt 3 := by
    intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    rw [Real.sq_sqrt (by positivity)] at hsq
    norm_num at hsq
  exact ⟨hx_exp.trans hdist0.symm, hdist0, hx_pr, by rw [hx_pr, hdist0]; exact hne⟩

/-- **Erratum (line 560 / line 643 upper bound on $a_{13}$)**: for every tetrahedron satisfying
Theorem 4's hypotheses, $x(a_{12}, \omega) < a_{13}$ holds (the opposite of the printed upper bound
$a_{13} < x$), and when $\cos \omega < 0$ we also have $\neg(a_{13} < \mathrm{xPrinted}(a_{12},
\omega))$. -/
theorem erratum_a13_upper_bound_false (T : Tetrahedron3)
    (hnot : fermatPoint3 T ∉ Set.range T.points)
    (hω : ∠ (T.points 2) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 0) (fermatPoint3 T) (T.points 1))
    (hφ₁ : ∠ (T.points 0) (fermatPoint3 T) (T.points 2) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₂ : ∠ (T.points 0) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (hφ₃ : ∠ (T.points 1) (fermatPoint3 T) (T.points 3) =
      ∠ (T.points 1) (fermatPoint3 T) (T.points 2))
    (ha23 : dist (T.points 1) (T.points 2) = dist (T.points 0) (T.points 2)) :
    let ω := ∠ (T.points 0) (fermatPoint3 T) (T.points 1)
    let a₁₂ := dist (T.points 0) (T.points 1)
    let a₁₃ := dist (T.points 0) (T.points 2)
    xExplicit a₁₂ ω < a₁₃ ∧
      ¬ (a₁₃ < xExplicit a₁₂ ω) ∧
      (Real.cos ω < 0 → ¬ (a₁₃ < xPrinted a₁₂ ω)) := by
  dsimp only
  obtain ⟨_, hx_lt, _⟩ := z_quadratic_and_eq_zExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  obtain ⟨_, ha12_pos, _⟩ := dist_zero_eq_xExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  refine ⟨hx_lt, not_lt_of_gt hx_lt, fun hcos_neg ↦ ?_⟩
  have h1c_gt : 1 < 1 - Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) := by linarith
  have hsqrt_lt : Real.sqrt (1 - Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1))) <
      1 - Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) := by
    have hsq : Real.sqrt (1 - Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1))) ^ 2 <
        (1 - Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1))) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (1 - Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)))]
  have hxpr_lt : xPrinted (dist (T.points 0) (T.points 1))
      (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) <
      xExplicit (dist (T.points 0) (T.points 1))
        (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) := by
    rw [xPrinted_def, xExplicit_def]
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (mul_lt_mul_of_pos_left hsqrt_lt (by norm_num))
  exact not_lt_of_gt (hxpr_lt.trans hx_lt)

/-- **Erratum (line 564 and line 659 bounds on $a_{34}$, obtuse regular case)**: the strict double
inequality $z \sin \omega < a_{34} < z \sin \omega$ is vacuous for all real numbers, and on
`EuclideanGeometry.regularTetrahedron` ($\cos \omega = -1/3 \le 0$) we have $z < a_{34}$, refuting
$a_{34} < z$. -/
theorem erratum_a34_bounds_false :
    (∀ u v : ℝ, ¬ (u < v ∧ v < u)) ∧
      let T := EuclideanGeometry.regularTetrahedron
      let A₀ := fermatPoint3 T
      let ω := ∠ (T.points 0) A₀ (T.points 1)
      let a₁₂ := dist (T.points 0) (T.points 1)
      let a₁₃ := dist (T.points 0) (T.points 2)
      let a₃₄ := dist (T.points 2) (T.points 3)
      Real.cos ω ≤ 0 ∧ zExplicit a₁₂ ω a₁₃ < a₃₄ ∧ ¬ (a₃₄ < zExplicit a₁₂ ω a₁₃) := by
  refine ⟨fun u v ⟨h1, h2⟩ ↦ lt_asymm h1 h2, ?_⟩
  dsimp only
  set T := EuclideanGeometry.regularTetrahedron
  have hnot : fermatPoint3 T ∉ Set.range T.points := by
    rw [fermatPoint3_regularTetrahedron]
    rintro ⟨i, hi⟩
    have hd := dist_zero_regularTetrahedron i
    rw [hi, dist_self] at hd
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hang : ∀ i j : Fin 4, i ≠ j →
      ∠ (T.points i) (fermatPoint3 T) (T.points j) =
        ∠ (T.points 0) (fermatPoint3 T) (T.points 1) := by
    intro i j hij
    exact Real.injOn_cos
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ((cos_angle_zero_regularTetrahedron hij).trans
        (cos_angle_zero_regularTetrahedron (by decide)).symm)
  obtain ⟨_, _, hz_eq⟩ := z_quadratic_and_eq_zExplicit T hnot
    (hang 2 3 (by decide))
    ((hang 0 2 (by decide)).trans (hang 1 2 (by decide)).symm)
    ((hang 0 3 (by decide)).trans (hang 1 2 (by decide)).symm)
    ((hang 1 3 (by decide)).trans (hang 1 2 (by decide)).symm)
    ((dist_regularTetrahedron (by decide)).trans (dist_regularTetrahedron (by decide)).symm)
  have hdist2 : dist (fermatPoint3 T) (T.points 2) = Real.sqrt 3 := by
    rw [fermatPoint3_regularTetrahedron, dist_zero_regularTetrahedron]
  have ha34 : dist (T.points 2) (T.points 3) = 2 * Real.sqrt 2 :=
    dist_regularTetrahedron (by decide)
  have hcos : Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) = -(1 / 3 : ℝ) :=
    cos_angle_zero_regularTetrahedron (by decide)
  have hlt : zExplicit (dist (T.points 0) (T.points 1))
      (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) (dist (T.points 0) (T.points 2)) <
      dist (T.points 2) (T.points 3) := by
    rw [← hz_eq, hdist2, ha34]
    have hsq : Real.sqrt 3 ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]
  exact ⟨by rw [hcos]; norm_num, hlt, not_lt_of_gt hlt⟩

/-! ### Acute Theorem 4 family (`\ref{eq17fund3}`, `\ref{eq18fund4}`, line 659) and sharpness -/

private noncomputable def acuteUnitRays : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[Real.sqrt 3 / 2, 1 / 2, 0], !₂[Real.sqrt 3 / 2, -(1 / 2), 0],
    !₂[-(Real.sqrt 3 / 2), 0, 1 / 2], !₂[-(Real.sqrt 3 / 2), 0, -(1 / 2)]]

private noncomputable def acuteSymmetricTet (x z d : ℝ) (hx : 0 < x) (hz : 0 < z) (hd : 0 < d) :
    Tetrahedron3 :=
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    ![x • acuteUnitRays 0, x • acuteUnitRays 1, z • acuteUnitRays 2, d • acuteUnitRays 3]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_sub_zero, Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
    rw [Fin.sum_univ_three] at h0 h1 h2
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 h1 h2
    have h0' : -(Real.sqrt 3 / 2) * (g 1 * (z + x) + g 2 * (d + x)) = 0 := by
      have ht : g 0 * (x * (Real.sqrt 3 / 2) - x * (Real.sqrt 3 / 2)) +
          g 1 * (z * -(Real.sqrt 3 / 2) - x * (Real.sqrt 3 / 2)) +
          g 2 * (d * -(Real.sqrt 3 / 2) - x * (Real.sqrt 3 / 2)) = 0 := by
        simpa [pts, acuteUnitRays] using h0
      linarith
    have h1' : -(x * g 0) - 1 / 2 * x * (g 1 + g 2) = 0 := by
      have ht : g 0 * (x * -(1 / 2) - x * (1 / 2)) + g 1 * (0 - x * (1 / 2)) +
          g 2 * (0 - x * (1 / 2)) = 0 := by
        simpa [pts, acuteUnitRays] using h1
      linarith
    have h2' : 1 / 2 * (g 1 * z - g 2 * d) = 0 := by
      have ht : g 0 * 0 + g 1 * (z * (1 / 2) - 0) + g 2 * (d * -(1 / 2) - 0) = 0 := by
        simpa [pts, acuteUnitRays] using h2
      linarith
    have hsr3 : -(Real.sqrt 3 / 2) ≠ 0 := neg_ne_zero.mpr (by positivity)
    have hcomb1 : g 1 * (z + x) + g 2 * (d + x) = 0 := (mul_eq_zero.mp h0').resolve_left hsr3
    have hcomb2 : g 1 * z - g 2 * d = 0 := (mul_eq_zero.mp h2').resolve_left (by norm_num)
    have hg1 : g 1 * (z * (d + x) + d * (z + x)) = 0 := by nlinarith
    have hpos_det : 0 < z * (d + x) + d * (z + x) := by nlinarith
    have hg1_zero : g 1 = 0 := (mul_eq_zero.mp hg1).resolve_right hpos_det.ne'
    have hg2_zero : g 2 = 0 := by
      rw [hg1_zero, zero_mul, zero_sub, neg_eq_zero] at hcomb2
      exact (mul_eq_zero.mp hcomb2).resolve_right hd.ne'
    have hg0_zero : g 0 = 0 := by
      rw [hg1_zero, hg2_zero, add_zero, mul_zero, sub_zero, neg_eq_zero] at h1'
      exact (mul_eq_zero.mp h1').resolve_left hx.ne'
    intro i
    fin_cases i <;> simp [hg0_zero, hg1_zero, hg2_zero]
  ⟨pts, hind⟩

private lemma acuteSymmetricTet_props (x z d : ℝ) (hx : 0 < x) (hz : 0 < z) (hd : 0 < d) :
    let T := acuteSymmetricTet x z d hx hz hd
    let A₀ := fermatPoint3 T
    let ω := ∠ (T.points 0) A₀ (T.points 1)
    let φ := ∠ (T.points 1) A₀ (T.points 2)
    A₀ = 0 ∧ IsFermatTorricelliPoint T A₀ ∧ A₀ ∉ Set.range T.points ∧
      dist A₀ (T.points 0) = x ∧ dist A₀ (T.points 1) = x ∧
      dist A₀ (T.points 2) = z ∧ dist A₀ (T.points 3) = d ∧
      Real.cos ω = 1 / 2 ∧ Real.sin ω = Real.sqrt 3 / 2 ∧
      Real.cos φ = -(3 / 4 : ℝ) ∧
      ∠ (T.points 2) A₀ (T.points 3) = ω ∧
      ∠ (T.points 0) A₀ (T.points 2) = φ ∧
      ∠ (T.points 0) A₀ (T.points 3) = φ ∧
      ∠ (T.points 1) A₀ (T.points 3) = φ ∧
      dist (T.points 1) (T.points 2) = dist (T.points 0) (T.points 2) := by
  dsimp only
  set T := acuteSymmetricTet x z d hx hz hd
  have hu_norm : ∀ i : Fin 4, dist (0 : EuclideanSpace ℝ (Fin 3)) (acuteUnitRays i) = 1 := by
    intro i
    have hsq : dist (0 : EuclideanSpace ℝ (Fin 3)) (acuteUnitRays i) ^ 2 = 1 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      fin_cases i <;>
        simp [acuteUnitRays, Real.dist_eq] <;>
        ring_nf <;>
        linarith
    exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by simpa using hsq)
  have hu_norm' : ∀ i : Fin 4, ‖acuteUnitRays i‖ = 1 := fun i ↦ by
    simpa [dist_zero_left] using hu_norm i
  have hdist0 : dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 0) = x := by
    change dist 0 (x • acuteUnitRays 0) = x
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hx.le, hu_norm' 0, mul_one]
  have hdist1 : dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 1) = x := by
    change dist 0 (x • acuteUnitRays 1) = x
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hx.le, hu_norm' 1, mul_one]
  have hdist2 : dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 2) = z := by
    change dist 0 (z • acuteUnitRays 2) = z
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hz.le, hu_norm' 2, mul_one]
  have hdist3 : dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 3) = d := by
    change dist 0 (d • acuteUnitRays 3) = d
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hd.le, hu_norm' 3, mul_one]
  have hnot0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ Set.range T.points := by
    rintro ⟨i, hi⟩
    have hdi := congrArg (dist (0 : EuclideanSpace ℝ (Fin 3))) hi
    rw [dist_self] at hdi
    have hpos : 0 < dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points i) := by
      fin_cases i
      · change 0 < dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 0); linarith [hdist0]
      · change 0 < dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 1); linarith [hdist1]
      · change 0 < dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 2); linarith [hdist2]
      · change 0 < dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 3); linarith [hdist3]
    linarith
  have hunit : ∀ i : Fin 4,
      EuclideanGeometry.unitVec (0 : EuclideanSpace ℝ (Fin 3)) (T.points i) =
        acuteUnitRays i := by
    intro i
    rw [EuclideanGeometry.unitVec_def, vsub_eq_sub, sub_zero]
    fin_cases i
    · change (dist 0 (T.points 0))⁻¹ • (x • acuteUnitRays 0) = acuteUnitRays 0
      rw [hdist0, smul_smul, inv_mul_cancel₀ hx.ne', one_smul]
    · change (dist 0 (T.points 1))⁻¹ • (x • acuteUnitRays 1) = acuteUnitRays 1
      rw [hdist1, smul_smul, inv_mul_cancel₀ hx.ne', one_smul]
    · change (dist 0 (T.points 2))⁻¹ • (z • acuteUnitRays 2) = acuteUnitRays 2
      rw [hdist2, smul_smul, inv_mul_cancel₀ hz.ne', one_smul]
    · change (dist 0 (T.points 3))⁻¹ • (d • acuteUnitRays 3) = acuteUnitRays 3
      rw [hdist3, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
  have hsum_u : ∑ i : Fin 4, acuteUnitRays i = 0 := by
    rw [Fin.sum_univ_four]
    ext k
    fin_cases k
    · simp [acuteUnitRays]; ring
    · simp [acuteUnitRays]
    · simp [acuteUnitRays]
  have hfp : fermatPoint3 T = 0 := by
    symm
    apply fermatPoint3_eq
    rw [EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hnot0]
    simpa [hunit] using hsum_u
  have hft : IsFermatTorricelliPoint T 0 := by
    have hmin : EuclideanGeometry.IsFermatPoint T.points 0 := hfp ▸ fermatPoint3_spec T
    exact (isFermatTorricelliPoint_iff T 0).mpr
      ⟨hmin, Affine.Simplex.isFermatPoint_mem_interior T hnot0 hmin⟩
  have hcos_pair : ∀ i j : Fin 4,
      Real.cos (∠ (T.points i) 0 (T.points j)) = ⟪acuteUnitRays i, acuteUnitRays j⟫ := by
    intro i j
    have hi : (0 : EuclideanSpace ℝ (Fin 3)) ≠ T.points i := fun h ↦ hnot0 ⟨i, h.symm⟩
    have hj : (0 : EuclideanSpace ℝ (Fin 3)) ≠ T.points j := fun h ↦ hnot0 ⟨j, h.symm⟩
    rw [← EuclideanGeometry.inner_unitVec_eq_cos_angle hi hj, hunit i, hunit j]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcos01 : Real.cos (∠ (T.points 0) 0 (T.points 1)) = 1 / 2 := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [acuteUnitRays]; ring_nf; linarith
  have hcos23 : Real.cos (∠ (T.points 2) 0 (T.points 3)) = 1 / 2 := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [acuteUnitRays]; ring_nf; linarith
  have hcos12 : Real.cos (∠ (T.points 1) 0 (T.points 2)) = -(3 / 4 : ℝ) := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [acuteUnitRays]; ring_nf; linarith
  have hcos02 : Real.cos (∠ (T.points 0) 0 (T.points 2)) = -(3 / 4 : ℝ) := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [acuteUnitRays]; ring_nf; linarith
  have hcos03 : Real.cos (∠ (T.points 0) 0 (T.points 3)) = -(3 / 4 : ℝ) := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [acuteUnitRays]; ring_nf; linarith
  have hcos13 : Real.cos (∠ (T.points 1) 0 (T.points 3)) = -(3 / 4 : ℝ) := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [acuteUnitRays]; ring_nf; linarith
  have hang_eq : ∀ i j k l : Fin 4,
      Real.cos (∠ (T.points i) 0 (T.points j)) = Real.cos (∠ (T.points k) 0 (T.points l)) →
      ∠ (T.points i) 0 (T.points j) = ∠ (T.points k) 0 (T.points l) :=
    fun _ _ _ _ h ↦ Real.injOn_cos
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ h
  have hsin01 : Real.sin (∠ (T.points 0) 0 (T.points 1)) = Real.sqrt 3 / 2 := by
    have hsq : Real.sin (∠ (T.points 0) 0 (T.points 1)) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      have h1 := Real.sin_sq_add_cos_sq (∠ (T.points 0) 0 (T.points 1))
      rw [hcos01] at h1
      linarith
    exact (sq_eq_sq₀ (Real.sin_nonneg_of_nonneg_of_le_pi
      (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _))
      (by positivity)).mp hsq
  have ha23 : dist (T.points 1) (T.points 2) = dist (T.points 0) (T.points 2) := by
    have hsq : dist (T.points 1) (T.points 2) ^ 2 = dist (T.points 0) (T.points 2) ^ 2 := by
      rw [sq, sq, EuclideanGeometry.law_cos (T.points 1) 0 (T.points 2),
        EuclideanGeometry.law_cos (T.points 0) 0 (T.points 2),
        dist_comm (T.points 1) 0, dist_comm (T.points 0) 0, dist_comm (T.points 2) 0,
        hdist0, hdist1, hdist2, hcos12, hcos02]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  refine ⟨hfp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ha23⟩
  · simpa [hfp] using hft
  · simpa [hfp] using hnot0
  · simpa [hfp] using hdist0
  · simpa [hfp] using hdist1
  · simpa [hfp] using hdist2
  · simpa [hfp] using hdist3
  · simpa [hfp] using hcos01
  · simpa [hfp] using hsin01
  · simpa [hfp] using hcos12
  · simpa [hfp] using hang_eq 2 3 0 1 (hcos23.trans hcos01.symm)
  · simpa [hfp] using hang_eq 0 2 1 2 (hcos02.trans hcos12.symm)
  · simpa [hfp] using hang_eq 0 3 1 2 (hcos03.trans hcos12.symm)
  · simpa [hfp] using hang_eq 1 3 1 2 (hcos13.trans hcos12.symm)

/-- **Erratum (line 659 and Theorem 4 `\ref{eq17fund3}`/`\ref{eq18fund4}`, acute counterexample)**:
when $\cos\omega > 0$, even a genuine `Tetrahedron3` satisfying all standing hypotheses of
Theorem 4 together with line 659's double inequality $z \sin\omega < a_{34} < z$ can fail both
`\ref{eq17fund3}` ($d = d_{\mathrm{explicit}}$) and `\ref{eq18fund4}`
($a_{14} = a_{14,\mathrm{explicit}}$). Specifically, taking $\omega = \pi/3$ ($\cos\omega = 1/2$),
$x = y = 1$, $z = 4$, and $d = 1$ gives $a_{34} = \sqrt{13} \in (2\sqrt{3}, 4) = (z\sin\omega, z)$,
yet $d = 1 \ne 3 = d_{\mathrm{explicit}}$ and $a_{14} = \sqrt{7/2} \ne \sqrt{29/2}$. -/
theorem erratum_eq17_eq18_acute_false :
    ∃ T : Tetrahedron3,
      let A₀ := fermatPoint3 T
      let ω := ∠ (T.points 0) A₀ (T.points 1)
      let φ := ∠ (T.points 1) A₀ (T.points 2)
      let a₁₂ := dist (T.points 0) (T.points 1)
      let a₁₃ := dist (T.points 0) (T.points 2)
      let a₃₄ := dist (T.points 2) (T.points 3)
      A₀ = 0 ∧ IsFermatTorricelliPoint T A₀ ∧ A₀ ∉ Set.range T.points ∧
        ∠ (T.points 2) A₀ (T.points 3) = ω ∧
        ∠ (T.points 0) A₀ (T.points 2) = φ ∧
        ∠ (T.points 0) A₀ (T.points 3) = φ ∧
        ∠ (T.points 1) A₀ (T.points 3) = φ ∧
        dist (T.points 1) (T.points 2) = a₁₃ ∧
        0 < Real.cos ω ∧
        zExplicit a₁₂ ω a₁₃ * Real.sin ω < a₃₄ ∧
        a₃₄ < zExplicit a₁₂ ω a₁₃ ∧
        dist A₀ (T.points 3) ≠ dExplicit a₁₂ ω a₁₃ a₃₄ ∧
        dist (T.points 0) (T.points 3) ≠ a14Explicit a₁₂ ω a₁₃ a₃₄ := by
  let T := acuteSymmetricTet 1 4 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hfp, hft, hnot, hd0, _, hd2, hd3, hcosω, hsinω, hcosφ,
    hω, hφ₁, hφ₂, hφ₃, ha23⟩ :=
    acuteSymmetricTet_props 1 4 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hx_eq, _, _⟩ := dist_zero_eq_xExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  obtain ⟨_, _, hz_eq⟩ := z_quadratic_and_eq_zExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  obtain ⟨_, hd_iff⟩ := d_quadratic_and_eq_dExplicit T hnot hω hφ₁ hφ₂ hφ₃ ha23
  obtain ⟨hcos_eq, _⟩ := cos_phi_eq_phiCos T hnot hφ₁
  have ha34_sq : dist (T.points 2) (T.points 3) ^ 2 = 13 := by
    have hlaw := EuclideanGeometry.law_cos (T.points 2) (fermatPoint3 T) (T.points 3)
    rw [dist_comm (T.points 2) (fermatPoint3 T), dist_comm (T.points 3) (fermatPoint3 T),
      hω, hd2, hd3, hcosω, ← sq] at hlaw
    linarith only [hlaw]
  have ha34_pos : 0 < dist (T.points 2) (T.points 3) :=
    dist_pos.mpr (T.independent.injective.ne (by decide))
  have hz_exp : zExplicit (dist (T.points 0) (T.points 1))
      (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) (dist (T.points 0) (T.points 2)) = 4 := by
    rw [← hz_eq, hd2]
  have hlow : zExplicit (dist (T.points 0) (T.points 1))
      (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) (dist (T.points 0) (T.points 2)) *
      Real.sin (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) <
      dist (T.points 2) (T.points 3) := by
    rw [hz_exp, hsinω]
    have hsq : (4 * (Real.sqrt 3 / 2)) ^ 2 < dist (T.points 2) (T.points 3) ^ 2 := by
      rw [ha34_sq, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (sq_lt_sq₀ (by positivity) ha34_pos.le).mp hsq
  have hupp : dist (T.points 2) (T.points 3) <
      zExplicit (dist (T.points 0) (T.points 1))
        (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) (dist (T.points 0) (T.points 2)) := by
    rw [hz_exp]
    have hsq : dist (T.points 2) (T.points 3) ^ 2 < 4 ^ 2 := by rw [ha34_sq]; norm_num
    exact (sq_lt_sq₀ ha34_pos.le (by norm_num)).mp hsq
  have hd_ne : dist (fermatPoint3 T) (T.points 3) ≠
      dExplicit (dist (T.points 0) (T.points 1))
        (∠ (T.points 0) (fermatPoint3 T) (T.points 1))
        (dist (T.points 0) (T.points 2)) (dist (T.points 2) (T.points 3)) := by
    intro heq
    have hle := hd_iff.mp heq
    rw [hz_exp, hd3, hcosω] at hle
    norm_num at hle
  have hd_exp_val : dExplicit (dist (T.points 0) (T.points 1))
      (∠ (T.points 0) (fermatPoint3 T) (T.points 1))
      (dist (T.points 0) (T.points 2)) (dist (T.points 2) (T.points 3)) = 3 := by
    rw [dExplicit_def]
    dsimp only
    rw [hz_exp, hcosω, hsinω, ha34_sq]
    have hrad : (13 : ℝ) - 4 ^ 2 * (Real.sqrt 3 / 2) ^ 2 = 1 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hrad, Real.sqrt_one]
    norm_num
  have ha14_ne : dist (T.points 0) (T.points 3) ≠
      a14Explicit (dist (T.points 0) (T.points 1))
        (∠ (T.points 0) (fermatPoint3 T) (T.points 1))
        (dist (T.points 0) (T.points 2)) (dist (T.points 2) (T.points 3)) := by
    have ha14_sq : dist (T.points 0) (T.points 3) ^ 2 = 7 / 2 := by
      have hlaw := EuclideanGeometry.law_cos (T.points 0) (fermatPoint3 T) (T.points 3)
      rw [dist_comm (T.points 0) (fermatPoint3 T), dist_comm (T.points 3) (fermatPoint3 T),
        hφ₂, hd0, hd3, hcosφ, ← sq] at hlaw
      linarith only [hlaw]
    have ha14exp_sq : a14Explicit (dist (T.points 0) (T.points 1))
        (∠ (T.points 0) (fermatPoint3 T) (T.points 1))
        (dist (T.points 0) (T.points 2)) (dist (T.points 2) (T.points 3)) ^ 2 = 29 / 2 := by
      rw [a14Explicit_def]
      dsimp only
      rw [← hx_eq, hd0, hd_exp_val, ← hcos_eq, hcosφ, Real.sq_sqrt (by norm_num)]
      norm_num
    intro heq
    have hsq := congrArg (· ^ 2) heq
    rw [ha14_sq, ha14exp_sq] at hsq
    norm_num at hsq
  exact ⟨T, hfp, hft, hnot, hω, hφ₁, hφ₂, hφ₃, ha23, by linarith, hlow, hupp, hd_ne, ha14_ne⟩

/-- **Sharpness witness for $z \cos \omega \le d$**: an acute $3$-simplex ($\omega = \pi/3$,
$\cos\omega = 1/2 > 0$, $x = y = 1$, $z = 4$, $d = 3$) satisfying $\neg(\cos\omega \le 0 \lor z \le
d)$, yet obeying $z \cos\omega = 2 \le 3 = d$ and Theorem 4's closed forms `dExplicit` and
`a14Explicit`. -/
theorem theorem4_acute_sharp_branch_example :
    ∃ T : Tetrahedron3,
      let A₀ := fermatPoint3 T
      let ω := ∠ (T.points 0) A₀ (T.points 1)
      let φ := ∠ (T.points 1) A₀ (T.points 2)
      let a₁₂ := dist (T.points 0) (T.points 1)
      let a₁₃ := dist (T.points 0) (T.points 2)
      let a₃₄ := dist (T.points 2) (T.points 3)
      IsFermatTorricelliPoint T A₀ ∧
        ∠ (T.points 2) A₀ (T.points 3) = ω ∧
        ∠ (T.points 0) A₀ (T.points 2) = φ ∧
        ∠ (T.points 0) A₀ (T.points 3) = φ ∧
        ∠ (T.points 1) A₀ (T.points 3) = φ ∧
        dist (T.points 1) (T.points 2) = a₁₃ ∧
        0 < Real.cos ω ∧
        dist A₀ (T.points 3) < dist A₀ (T.points 2) ∧
        ¬ (Real.cos ω ≤ 0 ∨ dist A₀ (T.points 2) ≤ dist A₀ (T.points 3)) ∧
        dist A₀ (T.points 2) * Real.cos ω ≤ dist A₀ (T.points 3) ∧
        dist A₀ (T.points 3) = dExplicit a₁₂ ω a₁₃ a₃₄ ∧
        dist (T.points 0) (T.points 3) = a14Explicit a₁₂ ω a₁₃ a₃₄ := by
  let T := acuteSymmetricTet 1 4 3 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hft, hnot, _, _, hd2, hd3, hcosω, _, _, hω, hφ₁, hφ₂, hφ₃, ha23⟩ :=
    acuteSymmetricTet_props 1 4 3 (by norm_num) (by norm_num) (by norm_num)
  have hbranch : dist (fermatPoint3 T) (T.points 2) *
      Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) ≤
      dist (fermatPoint3 T) (T.points 3) := by
    rw [hd2, hd3, hcosω]
    norm_num
  obtain ⟨_, _, _, hd_eq, ha14_eq, _⟩ :=
    explicit_solution_theorem T hnot hω hφ₁ hφ₂ hφ₃ ha23 hbranch
  have hlt : dist (fermatPoint3 T) (T.points 3) < dist (fermatPoint3 T) (T.points 2) := by
    rw [hd2, hd3]
    norm_num
  have hcos_pos : 0 < Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) := by
    rw [hcosω]
    norm_num
  have hnot_old : ¬ (Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) ≤ 0 ∨
      dist (fermatPoint3 T) (T.points 2) ≤ dist (fermatPoint3 T) (T.points 3)) := by
    rintro (h | h) <;> linarith
  exact ⟨T, hft, hω, hφ₁, hφ₂, hφ₃, ha23, hcos_pos, hlt, hnot_old, hbranch, hd_eq, ha14_eq⟩

end Papers.arxiv_2405_08004

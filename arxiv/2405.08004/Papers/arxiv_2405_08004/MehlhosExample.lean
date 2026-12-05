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
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 3, Example 2: Mehlhos's Non-Isogonal Tetrahedron

This module formalizes Example 2 from Section 3 (together with the introduction's description at
lines 136, 164, and 187--192) of Anastasios N. Zachos, *A class of explicit solutions for the
Fermat problem for tetrahedra* (`arXiv:2405.08004v1`):

* `mehlhosVertices`, `mehlhosTetrahedron`, `mehlhosTetrahedron_edges`: constructs Mehlhos's
  non-isogonal tetrahedron ($a_{12} = 2$, $a_{13} = a_{23} = \sqrt{2}$, $a_{34} = 1$,
  $a_{14} = a_{24} = \sqrt{3}$).
* `mehlhosTetrahedron_fermatPoint3`: determines its unique Fermat--Torricelli point via the cubic
  $8s^3 - 4s^2 - 3s + 1 = 0$ ($s \in (0, 1/2)$).
* `example2_mehlhos_explicit_solution`: recovers all four radial distances and $a_{14} = \sqrt{3}$
  from Theorem 4 (`explicit_solution_theorem`).
-/

public section

open PaperLib
open scoped EuclideanGeometry RealInnerProductSpace Matrix

namespace Papers.arxiv_2405_08004

/-! ### Example 2: Mehlhos's non-isogonal tetrahedron and explicit solution -/

/-- Vertices $A_1 = (0, -1, 0)$, $A_2 = (0, 1, 0)$, $A_3 = (1, 0, 0)$, $A_4 = (1, 0, 1)$ of
Mehlhos's non-isogonal tetrahedron (lines 164 and 681--686). -/
noncomputable def mehlhosVertices : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, -1, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[1, 0, 1]]

/-- Definitional unfolding of `mehlhosVertices`. -/
theorem mehlhosVertices_def :
    mehlhosVertices = ![!₂[0, -1, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[1, 0, 1]] := by
  unfold mehlhosVertices
  rfl

/-- Affine independence of `mehlhosVertices`. -/
theorem affineIndependent_mehlhosVertices : AffineIndependent ℝ mehlhosVertices := by
  rw [affineIndependent_iff_linearIndependent_sub_zero, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
  rw [Fin.sum_univ_three] at h0 h1 h2
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 h1 h2
  have h0' : g 0 * (0 - 0) + g 1 * (1 - 0) + g 2 * (1 - 0) = 0 := by
    simpa [mehlhosVertices_def] using h0
  have h1' : g 0 * (1 - -1) + g 1 * (0 - -1) + g 2 * (0 - -1) = 0 := by
    simpa [mehlhosVertices_def] using h1
  have h2' : g 0 * (0 - 0) + g 1 * (0 - 0) + g 2 * (1 - 0) = 0 := by
    simpa [mehlhosVertices_def] using h2
  intro i
  fin_cases i <;> simp <;> linarith

/-- Mehlhos's tetrahedron $A_1 A_2 A_3 A_4$ in $\mathbb{R}^3$. -/
noncomputable def mehlhosTetrahedron : Tetrahedron3 :=
  ⟨mehlhosVertices, affineIndependent_mehlhosVertices⟩

/-- Definitional unfolding of `mehlhosTetrahedron`. -/
theorem mehlhosTetrahedron_def :
    mehlhosTetrahedron = ⟨mehlhosVertices, affineIndependent_mehlhosVertices⟩ := by
  unfold mehlhosTetrahedron
  rfl

/-- The six edge lengths of `mehlhosTetrahedron`: $a_{12} = 2$, $a_{13} = a_{23} = \sqrt{2}$,
$a_{34} = 1$, and $a_{14} = a_{24} = \sqrt{3}$. -/
theorem mehlhosTetrahedron_edges :
    dist (mehlhosTetrahedron.points 0) (mehlhosTetrahedron.points 1) = 2 ∧
      dist (mehlhosTetrahedron.points 0) (mehlhosTetrahedron.points 2) = Real.sqrt 2 ∧
      dist (mehlhosTetrahedron.points 1) (mehlhosTetrahedron.points 2) = Real.sqrt 2 ∧
      dist (mehlhosTetrahedron.points 2) (mehlhosTetrahedron.points 3) = 1 ∧
      dist (mehlhosTetrahedron.points 0) (mehlhosTetrahedron.points 3) = Real.sqrt 3 ∧
      dist (mehlhosTetrahedron.points 1) (mehlhosTetrahedron.points 3) = Real.sqrt 3 := by
  have hsq : ∀ (i j : Fin 4) (r : ℝ), 0 ≤ r →
      dist (mehlhosTetrahedron.points i) (mehlhosTetrahedron.points j) ^ 2 = r ^ 2 →
      dist (mehlhosTetrahedron.points i) (mehlhosTetrahedron.points j) = r :=
    fun _ _ _ hr h ↦ (sq_eq_sq₀ dist_nonneg hr).mp h
  refine ⟨hsq 0 1 2 (by norm_num) ?_, hsq 0 2 (Real.sqrt 2) (by positivity) ?_,
    hsq 1 2 (Real.sqrt 2) (by positivity) ?_, hsq 2 3 1 (by norm_num) ?_,
    hsq 0 3 (Real.sqrt 3) (by positivity) ?_, hsq 1 3 (Real.sqrt 3) (by positivity) ?_⟩
  · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp [Real.dist_eq, mehlhosTetrahedron_def, mehlhosVertices_def]; norm_num
  · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    simp [Real.dist_eq, mehlhosTetrahedron_def, mehlhosVertices_def]; norm_num
  · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    simp [Real.dist_eq, mehlhosTetrahedron_def, mehlhosVertices_def]; norm_num
  · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
    simp [Real.dist_eq, mehlhosTetrahedron_def, mehlhosVertices_def]
  · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    simp [Real.dist_eq, mehlhosTetrahedron_def, mehlhosVertices_def]; norm_num
  · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    simp [Real.dist_eq, mehlhosTetrahedron_def, mehlhosVertices_def]; norm_num

/-- **Mehlhos's explicit Fermat--Torricelli point**: for the unique real root $s \in (0, 1/2)$ of
$8 s^3 - 4 s^2 - 3 s + 1 = 0$ ($s = -\sin \phi$ in Mehlhos's notation), the Fermat--Torricelli
point of `mehlhosTetrahedron` is
$A_0 = \bigl(\frac{1 - s^2}{1 + s},\, 0,\, \frac{\sqrt{1 - s^2}\, s}{1 + s}\bigr)$. -/
theorem mehlhosTetrahedron_fermatPoint3 :
    ∃ s : ℝ, 0 < s ∧ s < 1 / 2 ∧
      8 * s ^ 3 - 4 * s ^ 2 - 3 * s + 1 = 0 ∧
      fermatPoint3 mehlhosTetrahedron =
        !₂[(1 - s ^ 2) / (1 + s), 0, Real.sqrt (1 - s ^ 2) * s / (1 + s)] := by
  let P : ℝ → ℝ := fun t ↦ 8 * t ^ 3 - 4 * t ^ 2 - 3 * t + 1
  have hP0 : P 0 = 1 := by simp [P]
  have hPhalf : P (1 / 2) = -(1 / 2 : ℝ) := by simp [P]; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (P (1 / 2)) (P 0) := by
    rw [hP0, hPhalf]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨s, hsIcc, hPs⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by fun_prop : Continuous P).continuousOn hmem
  have hs_pos : 0 < s := by
    refine lt_of_le_of_ne hsIcc.1 ?_
    intro h0
    rw [← h0, hP0] at hPs
    norm_num at hPs
  have hs_lt : s < 1 / 2 := by
    refine lt_of_le_of_ne hsIcc.2 ?_
    intro hhalf
    rw [hhalf, hPhalf] at hPs
    norm_num at hPs
  have hcubic : 8 * s ^ 3 - 4 * s ^ 2 - 3 * s + 1 = 0 := hPs
  let p : ℝ := 1 + s
  let c : ℝ := Real.sqrt (1 - s ^ 2)
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hc_sq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have h12s_pos : 0 < 1 - 2 * s := by linarith
  have h2cs : 2 * c * s = p * (1 - 2 * s) := by
    have hsq : (2 * c * s) ^ 2 = (p * (1 - 2 * s)) ^ 2 := by
      calc
        (2 * c * s) ^ 2 = 4 * c ^ 2 * s ^ 2 := by ring
        _ = 4 * (1 - s ^ 2) * s ^ 2 := by rw [hc_sq]
        _ = (1 + s) ^ 2 * (1 - 2 * s) ^ 2 - (1 + s) * (8 * s ^ 3 - 4 * s ^ 2 - 3 * s + 1) := by
            ring
        _ = (p * (1 - 2 * s)) ^ 2 := by rw [hcubic]; dsimp [p]; ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  let A₀ : EuclideanSpace ℝ (Fin 3) :=
    !₂[(1 - s ^ 2) / (1 + s), 0, Real.sqrt (1 - s ^ 2) * s / (1 + s)]
  have hA₀_0 : A₀ 0 = (1 - s ^ 2) / p := by simp [A₀, p]
  have hA₀_1 : A₀ 1 = 0 := by simp [A₀]
  have hA₀_2 : A₀ 2 = c * s / p := by simp [A₀, c, p]
  have hd0 : dist A₀ (mehlhosTetrahedron.points 0) = Real.sqrt (2 * p) / p := by
    have hsq : dist A₀ (mehlhosTetrahedron.points 0) ^ 2 = (Real.sqrt (2 * p) / p) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, div_pow, Real.sq_sqrt (by positivity)]
      simp only [Real.dist_eq, sq_abs, hA₀_0, hA₀_1, hA₀_2]
      have hpt : mehlhosTetrahedron.points 0 0 = 0 ∧
          mehlhosTetrahedron.points 0 1 = -1 ∧ mehlhosTetrahedron.points 0 2 = 0 := by
        simp [mehlhosTetrahedron_def, mehlhosVertices_def]
      rw [hpt.1, hpt.2.1, hpt.2.2]
      have hne : p ≠ 0 := hp_pos.ne'
      field_simp [hne]
      ring_nf
      rw [hc_sq]
      ring
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hd1 : dist A₀ (mehlhosTetrahedron.points 1) = Real.sqrt (2 * p) / p := by
    have hsq : dist A₀ (mehlhosTetrahedron.points 1) ^ 2 = (Real.sqrt (2 * p) / p) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, div_pow, Real.sq_sqrt (by positivity)]
      simp only [Real.dist_eq, sq_abs, hA₀_0, hA₀_1, hA₀_2]
      have hpt : mehlhosTetrahedron.points 1 0 = 0 ∧
          mehlhosTetrahedron.points 1 1 = 1 ∧ mehlhosTetrahedron.points 1 2 = 0 := by
        simp [mehlhosTetrahedron_def, mehlhosVertices_def]
      rw [hpt.1, hpt.2.1, hpt.2.2]
      have hne : p ≠ 0 := hp_pos.ne'
      field_simp [hne]
      ring_nf
      rw [hc_sq]
      ring
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hd2 : dist A₀ (mehlhosTetrahedron.points 2) = s * Real.sqrt (2 * p) / p := by
    have hsq : dist A₀ (mehlhosTetrahedron.points 2) ^ 2 = (s * Real.sqrt (2 * p) / p) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, div_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
      simp only [Real.dist_eq, sq_abs, hA₀_0, hA₀_1, hA₀_2]
      have hpt : mehlhosTetrahedron.points 2 0 = 1 ∧
          mehlhosTetrahedron.points 2 1 = 0 ∧ mehlhosTetrahedron.points 2 2 = 0 := by
        simp [mehlhosTetrahedron_def, mehlhosVertices_def]
      rw [hpt.1, hpt.2.1, hpt.2.2]
      have hne : p ≠ 0 := hp_pos.ne'
      field_simp [hne]
      dsimp [p]
      linear_combination s ^ 2 * hc_sq
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hd3 : dist A₀ (mehlhosTetrahedron.points 3) =
      s * Real.sqrt (2 * p) / (p * (1 - 2 * s)) := by
    have hsq : dist A₀ (mehlhosTetrahedron.points 3) ^ 2 =
        (s * Real.sqrt (2 * p) / (p * (1 - 2 * s))) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity)]
      simp only [Real.dist_eq, sq_abs, hA₀_0, hA₀_1, hA₀_2]
      have hpt : mehlhosTetrahedron.points 3 0 = 1 ∧
          mehlhosTetrahedron.points 3 1 = 0 ∧ mehlhosTetrahedron.points 3 2 = 1 := by
        simp [mehlhosTetrahedron_def, mehlhosVertices_def]
      rw [hpt.1, hpt.2.1, hpt.2.2]
      have hne : p ≠ 0 := hp_pos.ne'
      have hne2 : 1 - 2 * s ≠ 0 := h12s_pos.ne'
      have hz_num : (p - c * s) ^ 2 = 2 * s * p ^ 2 + s ^ 2 * (1 - s ^ 2) := by
        calc
          (p - c * s) ^ 2 = p ^ 2 - (2 * c * s) * p + c ^ 2 * s ^ 2 := by ring
          _ = p ^ 2 - (p * (1 - 2 * s)) * p + (1 - s ^ 2) * s ^ 2 := by rw [h2cs, hc_sq]
          _ = 2 * s * p ^ 2 + s ^ 2 * (1 - s ^ 2) := by ring
      have hdiff_x : ((1 - s ^ 2) / p - 1) ^ 2 = s ^ 2 := by
        dsimp [p]
        field_simp [hp_pos.ne']
        ring
      have hdiff_z : (c * s / p - 1) ^ 2 = (p - c * s) ^ 2 / p ^ 2 := by
        field_simp [hne]
        ring
      have hlhs : s ^ 2 + (2 * s * p ^ 2 + s ^ 2 * (1 - s ^ 2)) / p ^ 2 =
          (s ^ 2 * p ^ 2 + (2 * s * p ^ 2 + s ^ 2 * (1 - s ^ 2))) / p ^ 2 := by
        rw [add_div' _ _ _ (pow_ne_zero 2 hne), mul_comm (s ^ 2)]
      rw [hdiff_x, sub_zero, zero_pow (by norm_num), add_zero, hdiff_z, hz_num, hlhs,
        div_eq_div_iff (pow_ne_zero 2 hne)
          (mul_ne_zero (pow_ne_zero 2 hne) (pow_ne_zero 2 hne2))]
      dsimp [p]
      calc
        (s ^ 2 * (1 + s) ^ 2 + (2 * s * (1 + s) ^ 2 + s ^ 2 * (1 - s ^ 2))) *
            ((1 + s) ^ 2 * (1 - 2 * s) ^ 2)
            = 2 * s * (1 + s) ^ 3 * ((1 - 2 * s) ^ 2 * (1 + 2 * s)) := by ring
        _ = 2 * s * (1 + s) ^ 3 * (s + (8 * s ^ 3 - 4 * s ^ 2 - 3 * s + 1)) := by ring
        _ = s ^ 2 * (2 * (1 + s)) * (1 + s) ^ 2 := by rw [hcubic]; ring
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hnotA0 : A₀ ∉ Set.range mehlhosTetrahedron.points := by
    rintro ⟨i, hi⟩
    have hdi := congrArg (dist A₀) hi
    rw [dist_self] at hdi
    fin_cases i
    · change dist A₀ (mehlhosTetrahedron.points 0) = 0 at hdi
      rw [hd0] at hdi; exact (div_pos (by positivity) hp_pos).ne' hdi
    · change dist A₀ (mehlhosTetrahedron.points 1) = 0 at hdi
      rw [hd1] at hdi; exact (div_pos (by positivity) hp_pos).ne' hdi
    · change dist A₀ (mehlhosTetrahedron.points 2) = 0 at hdi
      rw [hd2] at hdi; exact (div_pos (by positivity) hp_pos).ne' hdi
    · change dist A₀ (mehlhosTetrahedron.points 3) = 0 at hdi
      rw [hd3] at hdi; exact (div_pos (by positivity) (by positivity)).ne' hdi
  refine ⟨s, hs_pos, hs_lt, hcubic, ?_⟩
  symm
  apply fermatPoint3_eq
  rw [EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hnotA0, Fin.sum_univ_four]
  simp only [EuclideanGeometry.unitVec_def, hd0, hd1, hd2, hd3, vsub_eq_sub]
  have h2p_ne : Real.sqrt (2 * p) ≠ 0 := by positivity
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have h12s_ne : 1 - 2 * s ≠ 0 := h12s_pos.ne'
  ext k
  fin_cases k
  · change (Real.sqrt (2 * p) / p)⁻¹ * (mehlhosTetrahedron.points 0 0 - A₀ 0) +
        (Real.sqrt (2 * p) / p)⁻¹ * (mehlhosTetrahedron.points 1 0 - A₀ 0) +
        (s * Real.sqrt (2 * p) / p)⁻¹ * (mehlhosTetrahedron.points 2 0 - A₀ 0) +
        (s * Real.sqrt (2 * p) / (p * (1 - 2 * s)))⁻¹ *
          (mehlhosTetrahedron.points 3 0 - A₀ 0) = 0
    have hpts0 : mehlhosTetrahedron.points 0 0 = 0 ∧
        mehlhosTetrahedron.points 1 0 = 0 ∧
        mehlhosTetrahedron.points 2 0 = 1 ∧
        mehlhosTetrahedron.points 3 0 = 1 := by
      simp [mehlhosTetrahedron_def, mehlhosVertices_def]
    rw [hA₀_0, hpts0.1, hpts0.2.1, hpts0.2.2.1, hpts0.2.2.2]
    field_simp [h2p_ne, hp_ne, hs_ne, h12s_ne]
    dsimp [p]
    ring
  · change (Real.sqrt (2 * p) / p)⁻¹ * (mehlhosTetrahedron.points 0 1 - A₀ 1) +
        (Real.sqrt (2 * p) / p)⁻¹ * (mehlhosTetrahedron.points 1 1 - A₀ 1) +
        (s * Real.sqrt (2 * p) / p)⁻¹ * (mehlhosTetrahedron.points 2 1 - A₀ 1) +
        (s * Real.sqrt (2 * p) / (p * (1 - 2 * s)))⁻¹ *
          (mehlhosTetrahedron.points 3 1 - A₀ 1) = 0
    have hpts1 : mehlhosTetrahedron.points 0 1 = -1 ∧
        mehlhosTetrahedron.points 1 1 = 1 ∧
        mehlhosTetrahedron.points 2 1 = 0 ∧
        mehlhosTetrahedron.points 3 1 = 0 := by
      simp [mehlhosTetrahedron_def, mehlhosVertices_def]
    rw [hA₀_1, hpts1.1, hpts1.2.1, hpts1.2.2.1, hpts1.2.2.2]
    ring
  · change (Real.sqrt (2 * p) / p)⁻¹ * (mehlhosTetrahedron.points 0 2 - A₀ 2) +
        (Real.sqrt (2 * p) / p)⁻¹ * (mehlhosTetrahedron.points 1 2 - A₀ 2) +
        (s * Real.sqrt (2 * p) / p)⁻¹ * (mehlhosTetrahedron.points 2 2 - A₀ 2) +
        (s * Real.sqrt (2 * p) / (p * (1 - 2 * s)))⁻¹ *
          (mehlhosTetrahedron.points 3 2 - A₀ 2) = 0
    have hpts2 : mehlhosTetrahedron.points 0 2 = 0 ∧
        mehlhosTetrahedron.points 1 2 = 0 ∧
        mehlhosTetrahedron.points 2 2 = 0 ∧
        mehlhosTetrahedron.points 3 2 = 1 := by
      simp [mehlhosTetrahedron_def, mehlhosVertices_def]
    rw [hA₀_2, hpts2.1, hpts2.2.1, hpts2.2.2.1, hpts2.2.2.2]
    field_simp [h2p_ne, hp_ne, hs_ne, h12s_ne]
    dsimp [p] at h2cs
    linarith [h2cs]

/-- **Example 2 (Mehlhos's explicit solution via Theorem 4)**: applying `explicit_solution_theorem`
to `mehlhosTetrahedron` ($a_{12} = 2$, $a_{13} = a_{23} = \sqrt{2}$, $a_{34} = 1$) recovers all
four radial distances from $A_0$ and $a_{14} = a_{24} = \sqrt{3}$. -/
theorem example2_mehlhos_explicit_solution :
    let T := mehlhosTetrahedron
    let A₀ := fermatPoint3 T
    let ω := ∠ (T.points 0) A₀ (T.points 1)
    dist A₀ (T.points 0) = xExplicit 2 ω ∧
      dist A₀ (T.points 1) = xExplicit 2 ω ∧
      dist A₀ (T.points 2) = zExplicit 2 ω (Real.sqrt 2) ∧
      dist A₀ (T.points 3) = dExplicit 2 ω (Real.sqrt 2) 1 ∧
      a14Explicit 2 ω (Real.sqrt 2) 1 = Real.sqrt 3 := by
  dsimp only
  obtain ⟨s, hs_pos, hs_lt, _, hfp⟩ := mehlhosTetrahedron_fermatPoint3
  obtain ⟨ha12, ha13, ha23, ha34, ha14, _⟩ := mehlhosTetrahedron_edges
  set T := mehlhosTetrahedron
  set A₀ := fermatPoint3 T
  have hnot : A₀ ∉ Set.range T.points := by
    rintro ⟨i, hi⟩
    fin_cases i
    · have h1 : (0 : ℝ) = -1 := by
        simpa [A₀, hfp, T, mehlhosTetrahedron_def, mehlhosVertices_def] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hi.symm
      norm_num at h1
    · have h1 : (0 : ℝ) = 1 := by
        simpa [A₀, hfp, T, mehlhosTetrahedron_def, mehlhosVertices_def] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hi.symm
      norm_num at h1
    · have h0 : (1 - s ^ 2) / (1 + s) = 1 := by
        simpa [A₀, hfp, T, mehlhosTetrahedron_def, mehlhosVertices_def] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hi.symm
      have hpos1 : (0 : ℝ) < 1 + s := by linarith
      rw [div_eq_one_iff_eq hpos1.ne'] at h0
      nlinarith
    · have h0 : (1 - s ^ 2) / (1 + s) = 1 := by
        simpa [A₀, hfp, T, mehlhosTetrahedron_def, mehlhosVertices_def] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hi.symm
      have hpos1 : (0 : ℝ) < 1 + s := by linarith
      rw [div_eq_one_iff_eq hpos1.ne'] at h0
      nlinarith
  have hAi : ∀ i : Fin 4, A₀ ≠ T.points i := fun i h ↦ hnot ⟨i, h.symm⟩
  have hsym01 : dist A₀ (T.points 0) = dist A₀ (T.points 1) := by
    have hsq : dist A₀ (T.points 0) ^ 2 = dist A₀ (T.points 1) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp [A₀, hfp, T, mehlhosTetrahedron_def, mehlhosVertices_def]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hcos_12_02 : Real.cos (∠ (T.points 1) A₀ (T.points 2)) =
      Real.cos (∠ (T.points 0) A₀ (T.points 2)) := by
    rw [← EuclideanGeometry.inner_unitVec_eq_cos_angle (hAi 1) (hAi 2),
      ← EuclideanGeometry.inner_unitVec_eq_cos_angle (hAi 0) (hAi 2)]
    simp only [EuclideanGeometry.unitVec_def, real_inner_smul_left, real_inner_smul_right,
      hsym01]
    congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [A₀, hfp, T, mehlhosTetrahedron_def, mehlhosVertices_def]
  have hang_eq : ∀ i j k l : Fin 4,
      Real.cos (∠ (T.points i) A₀ (T.points j)) = Real.cos (∠ (T.points k) A₀ (T.points l)) →
      ∠ (T.points i) A₀ (T.points j) = ∠ (T.points k) A₀ (T.points l) :=
    fun _ _ _ _ h ↦ Real.injOn_cos
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ h
  have hω : ∠ (T.points 2) A₀ (T.points 3) = ∠ (T.points 0) A₀ (T.points 1) :=
    hang_eq 2 3 0 1 (spira_synge_cos_01_eq_23 T hnot).symm
  have hφ₁ : ∠ (T.points 0) A₀ (T.points 2) = ∠ (T.points 1) A₀ (T.points 2) :=
    hang_eq 0 2 1 2 hcos_12_02.symm
  have hφ₂ : ∠ (T.points 0) A₀ (T.points 3) = ∠ (T.points 1) A₀ (T.points 2) :=
    hang_eq 0 3 1 2 (spira_synge_cos_12_eq_03 T hnot).symm
  have hφ₃ : ∠ (T.points 1) A₀ (T.points 3) = ∠ (T.points 1) A₀ (T.points 2) :=
    hang_eq 1 3 1 2 ((spira_synge_cos_02_eq_13 T hnot).symm.trans hcos_12_02.symm)
  have hcosω_neg : Real.cos (∠ (T.points 0) A₀ (T.points 1)) ≤ 0 := by
    rw [← EuclideanGeometry.inner_unitVec_eq_cos_angle (hAi 0) (hAi 1),
      EuclideanGeometry.unitVec_def, EuclideanGeometry.unitVec_def,
      real_inner_smul_left, real_inner_smul_right]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr dist_nonneg)
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr dist_nonneg) ?_)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [A₀, hfp, T, mehlhosTetrahedron_def, mehlhosVertices_def, vsub_eq_sub,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, star_trivial, Function.comp_apply, Fin.succ_zero_eq_one]
    have h1s : 1 - s ^ 2 ≤ 1 := by nlinarith
    have hsqrt_le : Real.sqrt (1 - s ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt h1s).trans (by norm_num)
    have hpos1 : 0 < 1 + s := by linarith
    set q1 : ℝ := (1 - s ^ 2) / (1 + s)
    set q2 : ℝ := Real.sqrt (1 - s ^ 2) * s / (1 + s)
    have hq1_eq : q1 = 1 - s := by
      dsimp [q1]
      field_simp [hpos1.ne']
      ring
    have hq2_nonneg : 0 ≤ q2 := div_nonneg (by positivity) hpos1.le
    have hq2_le_s : q2 ≤ s := by
      dsimp [q2]
      rw [div_le_iff₀ hpos1]
      nlinarith
    nlinarith [sq_nonneg q2, sq_nonneg s]
  have hbranch : dist A₀ (T.points 2) * Real.cos (∠ (T.points 0) A₀ (T.points 1)) ≤
      dist A₀ (T.points 3) :=
    (mul_nonpos_of_nonneg_of_nonpos dist_nonneg hcosω_neg).trans dist_nonneg
  obtain ⟨hx, hy, hz, hd, ha14_eq, _⟩ := explicit_solution_theorem T hnot hω hφ₁ hφ₂ hφ₃
    (ha23.trans ha13.symm) hbranch
  rw [ha12] at hx hy
  rw [ha12, ha13] at hz
  rw [ha12, ha13, ha34] at hd ha14_eq
  rw [ha14] at ha14_eq
  exact ⟨hx, hy, hz, hd, ha14_eq.symm⟩

end Papers.arxiv_2405_08004

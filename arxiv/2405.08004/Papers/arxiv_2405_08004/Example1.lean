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

public import Papers.arxiv_2405_08004.IsoscelesAndNatural
public import Papers.arxiv_2405_08004.QuadraticExplicit

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Section 3, Example 1: Explicit Ray-Scaled Solution and Numerical Bounds

This module formalizes Example 1 from Section 3 of Anastasios N. Zachos, *A class of explicit
solutions for the Fermat problem for tetrahedra* (`arXiv:2405.08004v1`):

* `example1AlmostPlatonic`: the unit-circumradius almost Platonic tetrahedron with central angle
  $\omega = 105^\circ$.
* `example1Tetrahedron`: the radially scaled realizing tetrahedron ($a_{12} = 3$,
  $a_{13} = a_{23} = 4$, $a_{34} = 9/2$).
* `example1_explicit_values`: rigorous interval bounds on $x, z, d, a_{14}$ and
  $\phi \in (111.751^\circ, 111.753^\circ)$, together with refutations of the misprinted decimals
  $d = 2.85566$ and $a_{14} = 3.96628$.
* `example1_tetrahedron_explicit_solution`: verifies $A_0 = 0$ is the Fermat--Torricelli point of
  `example1Tetrahedron` via Proposition 3 and recovers all closed-form quantities from Theorem 4.
-/

public section

open PaperLib
open scoped EuclideanGeometry RealInnerProductSpace Matrix

namespace Papers.arxiv_2405_08004

/-! ### Example 1: Construction, ray scaling from an almost Platonic tetrahedron, and bounds -/

private lemma sqrt_between (y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : a ^ 2 < y) (hhi : y < b ^ 2) :
    a < Real.sqrt y ∧ Real.sqrt y < b := by
  have hy_pos : 0 < y := lt_of_le_of_lt (sq_nonneg a) hlo
  refine ⟨?_, ?_⟩
  · have hsq : a ^ 2 < Real.sqrt y ^ 2 := by rwa [Real.sq_sqrt hy_pos.le]
    nlinarith [Real.sqrt_nonneg y]
  · have hsq : Real.sqrt y ^ 2 < b ^ 2 := by rwa [Real.sq_sqrt hy_pos.le]
    nlinarith [Real.sqrt_nonneg y]

private lemma example1_cos_omega_eq :
    Real.cos (105 * Real.pi / 180) = (Real.sqrt 2 - Real.sqrt 6) / 4 := by
  have hω_split : (105 : ℝ) * Real.pi / 180 = Real.pi / 3 + Real.pi / 4 := by ring
  rw [hω_split, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h6 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  calc
    1 / 2 * (Real.sqrt 2 / 2) - Real.sqrt 3 / 2 * (Real.sqrt 2 / 2)
        = (Real.sqrt 2 - Real.sqrt 3 * Real.sqrt 2) / 4 := by ring
    _ = (Real.sqrt 2 - Real.sqrt 6) / 4 := by rw [h6]

private lemma example1_cos_omega_bounds :
    -(0.25882 : ℝ) < Real.cos (105 * Real.pi / 180) ∧
      Real.cos (105 * Real.pi / 180) < -0.258818 := by
  obtain ⟨h2_lo, h2_hi⟩ := sqrt_between 2 1.414213 1.414214
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h6_lo, h6_hi⟩ := sqrt_between 6 2.449489 2.449490
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [example1_cos_omega_eq]
  exact ⟨by linarith, by linarith⟩

private lemma example1_values_and_radicands :
    let ω := 105 * Real.pi / 180
    let x := xExplicit 3 ω
    let z := zExplicit 3 ω 4
    let d := dExplicit 3 ω 4 (9 / 2)
    let a₁₄ := a14Explicit 3 ω 4 (9 / 2)
    0 < x ∧ 0 < z ∧ 0 < d ∧ 0 < a₁₄ ∧
      0 < 4 ^ 2 - x ^ 2 * (1 - phiCos ω ^ 2) ∧
      0 < (9 / 2 : ℝ) ^ 2 - z ^ 2 * Real.sin ω ^ 2 ∧
      (1.89 < x ∧ x < 1.90) ∧
      (2.89 < z ∧ z < 2.90) ∧
      (2.77 < d ∧ d < 2.78) ∧
      (3.89 < a₁₄ ∧ a₁₄ < 3.90) := by
  dsimp only
  set ω := 105 * Real.pi / 180
  obtain ⟨hcw_lo, hcw_hi⟩ := example1_cos_omega_bounds
  set cw := Real.cos ω
  have h1c_pos : 0 < 1 - cw := by linarith only [hcw_hi]
  obtain ⟨x, hx_def⟩ : ∃ r : ℝ, r = xExplicit 3 ω := ⟨_, rfl⟩
  have hx_pos : 0 < x := by
    rw [hx_def, xExplicit_def]
    positivity
  have hx_sq : x ^ 2 = 9 / (2 * (1 - cw)) := by
    rw [hx_def, xExplicit_def, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt h1c_pos.le]
    field_simp
    ring
  have hx_sq_lo : (3.5747 : ℝ) < x ^ 2 := by
    rw [hx_sq, lt_div_iff₀ (by positivity)]
    linarith only [hcw_lo]
  have hx_sq_hi : x ^ 2 < 3.5750 := by
    rw [hx_sq, div_lt_iff₀ (by positivity)]
    linarith only [hcw_hi]
  have hx_sq_b1 : (1.8906 : ℝ) ^ 2 < 3.5747 := by norm_num
  have hx_sq_b2 : (3.5750 : ℝ) < 1.8908 ^ 2 := by norm_num
  obtain ⟨hx_lo, hx_hi⟩ := sqrt_between (x ^ 2) 1.8906 1.8908
    (by norm_num) (by norm_num)
    (by linarith only [hx_sq_b1, hx_sq_lo]) (by linarith only [hx_sq_hi, hx_sq_b2])
  rw [Real.sqrt_sq hx_pos.le] at hx_lo hx_hi
  obtain ⟨cφ, hcφ_def⟩ : ∃ r : ℝ, r = phiCos ω := ⟨_, rfl⟩
  have hcφ_lo : (-0.3707 : ℝ) < cφ := by
    rw [hcφ_def, phiCos_def]; linarith only [hcw_hi]
  have hcφ_hi : cφ < -0.3705 := by
    rw [hcφ_def, phiCos_def]; linarith only [hcw_lo]
  have hcφ_sq_lo : (0.1372 : ℝ) < cφ ^ 2 := by nlinarith only [hcφ_lo, hcφ_hi]
  have hcφ_sq_hi : cφ ^ 2 < 0.1375 := by nlinarith only [hcφ_lo, hcφ_hi]
  have hz_rad_lo : (12.915 : ℝ) < 4 ^ 2 - x ^ 2 * (1 - cφ ^ 2) := by
    nlinarith only [hx_sq_lo, hx_sq_hi, hcφ_sq_lo, hcφ_sq_hi]
  have hz_rad_hi : 4 ^ 2 - x ^ 2 * (1 - cφ ^ 2) < 12.917 := by
    nlinarith only [hx_sq_lo, hx_sq_hi, hcφ_sq_lo, hcφ_sq_hi]
  have hz_sq_b1 : (3.5937 : ℝ) ^ 2 < 12.915 := by norm_num
  have hz_sq_b2 : (12.917 : ℝ) < 3.5941 ^ 2 := by norm_num
  obtain ⟨hz_sqrt_lo, hz_sqrt_hi⟩ := sqrt_between (4 ^ 2 - x ^ 2 * (1 - cφ ^ 2)) 3.5937 3.5941
    (by norm_num) (by norm_num)
    (by linarith only [hz_sq_b1, hz_rad_lo]) (by linarith only [hz_rad_hi, hz_sq_b2])
  obtain ⟨z, hz_def⟩ : ∃ r : ℝ, r = zExplicit 3 ω 4 := ⟨_, rfl⟩
  have hz_eq : z = x * cφ + Real.sqrt (4 ^ 2 - x ^ 2 * (1 - cφ ^ 2)) := by
    rw [hz_def, zExplicit_def, ← hx_def, ← hcφ_def]
  have hz_lo : (2.892 : ℝ) < z := by
    rw [hz_eq]; nlinarith only [hx_lo, hx_hi, hcφ_lo, hcφ_hi, hz_sqrt_lo]
  have hz_hi : z < 2.894 := by
    rw [hz_eq]; nlinarith only [hx_lo, hx_hi, hcφ_lo, hcφ_hi, hz_sqrt_hi]
  have hz_pos : 0 < z := by linarith only [hz_lo]
  have hz_sq_lo : (8.363 : ℝ) < z ^ 2 := by nlinarith only [hz_lo, hz_hi]
  have hz_sq_hi : z ^ 2 < 8.376 := by nlinarith only [hz_lo, hz_hi]
  obtain ⟨sw2, hsw2_def⟩ : ∃ r : ℝ, r = Real.sin ω ^ 2 := ⟨_, rfl⟩
  have hsin_sq : sw2 = 1 - cw ^ 2 := by
    rw [hsw2_def]
    linarith only [Real.sin_sq_add_cos_sq ω]
  have hsin_sq_lo : (0.9330 : ℝ) < sw2 := by rw [hsin_sq]; nlinarith only [hcw_lo, hcw_hi]
  have hsin_sq_hi : sw2 < 0.9331 := by rw [hsin_sq]; nlinarith only [hcw_lo, hcw_hi]
  have hd_rad_lo : (12.434 : ℝ) < (9 / 2 : ℝ) ^ 2 - z ^ 2 * sw2 := by
    nlinarith only [hz_sq_lo, hz_sq_hi, hsin_sq_lo, hsin_sq_hi]
  have hd_rad_hi : (9 / 2 : ℝ) ^ 2 - z ^ 2 * sw2 < 12.448 := by
    nlinarith only [hz_sq_lo, hz_sq_hi, hsin_sq_lo, hsin_sq_hi]
  have hd_sq_b1 : (3.5261 : ℝ) ^ 2 < 12.434 := by norm_num
  have hd_sq_b2 : (12.448 : ℝ) < 3.5282 ^ 2 := by norm_num
  obtain ⟨hd_sqrt_lo, hd_sqrt_hi⟩ :=
    sqrt_between ((9 / 2 : ℝ) ^ 2 - z ^ 2 * sw2) 3.5261 3.5282
      (by norm_num) (by norm_num)
      (by linarith only [hd_sq_b1, hd_rad_lo]) (by linarith only [hd_rad_hi, hd_sq_b2])
  obtain ⟨d, hd_def⟩ : ∃ r : ℝ, r = dExplicit 3 ω 4 (9 / 2) := ⟨_, rfl⟩
  have hd_eq : d = z * cw + Real.sqrt ((9 / 2 : ℝ) ^ 2 - z ^ 2 * sw2) := by
    rw [hd_def, dExplicit_def, ← hz_def, ← hsw2_def]
  have hd_lo : (2.777 : ℝ) < d := by
    rw [hd_eq]; nlinarith only [hz_lo, hz_hi, hcw_lo, hcw_hi, hd_sqrt_lo]
  have hd_hi : d < 2.780 := by
    rw [hd_eq]; nlinarith only [hz_lo, hz_hi, hcw_lo, hcw_hi, hd_sqrt_hi]
  have hd_pos : 0 < d := by linarith only [hd_lo]
  have hd_sq_lo : (7.711 : ℝ) < d ^ 2 := by nlinarith only [hd_lo, hd_hi]
  have hd_sq_hi : d ^ 2 < 7.729 := by nlinarith only [hd_lo, hd_hi]
  have hxd_lo : (5.25 : ℝ) < x * d := by nlinarith only [hx_lo, hx_hi, hd_lo, hd_hi]
  have hxd_hi : x * d < 5.257 := by nlinarith only [hx_lo, hx_hi, hd_lo, hd_hi]
  have hxd_cφ_lo : (-1.949 : ℝ) < x * d * cφ := by
    nlinarith only [hxd_lo, hxd_hi, hcφ_lo, hcφ_hi]
  have hxd_cφ_hi : x * d * cφ < -1.945 := by
    nlinarith only [hxd_lo, hxd_hi, hcφ_lo, hcφ_hi]
  have ha14_rad_lo : (15.175 : ℝ) < x ^ 2 + d ^ 2 - 2 * x * d * cφ := by
    linarith only [hx_sq_lo, hd_sq_lo, hxd_cφ_hi]
  have ha14_rad_hi : x ^ 2 + d ^ 2 - 2 * x * d * cφ < 15.203 := by
    linarith only [hx_sq_hi, hd_sq_hi, hxd_cφ_lo]
  have ha14_sq_b1 : (3.895 : ℝ) ^ 2 < 15.175 := by norm_num
  have ha14_sq_b2 : (15.203 : ℝ) < 3.8992 ^ 2 := by norm_num
  obtain ⟨ha14_lo, ha14_hi⟩ := sqrt_between (x ^ 2 + d ^ 2 - 2 * x * d * cφ) 3.895 3.8992
    (by norm_num) (by norm_num)
    (by linarith only [ha14_sq_b1, ha14_rad_lo]) (by linarith only [ha14_rad_hi, ha14_sq_b2])
  obtain ⟨a₁₄, ha14_def⟩ : ∃ r : ℝ, r = a14Explicit 3 ω 4 (9 / 2) := ⟨_, rfl⟩
  have ha14_eq : a₁₄ = Real.sqrt (x ^ 2 + d ^ 2 - 2 * x * d * cφ) := by
    rw [ha14_def, a14Explicit_def, ← hx_def, ← hd_def, ← hcφ_def]
  rw [← hx_def, ← hz_def, ← hd_def, ← ha14_def]
  exact ⟨hx_pos, hz_pos, hd_pos, by linarith only [ha14_eq, ha14_lo],
    by rw [← hcφ_def]; linarith only [hz_rad_lo],
    by rw [← hsw2_def]; linarith only [hd_rad_lo],
    ⟨by linarith only [hx_lo], by linarith only [hx_hi]⟩,
    ⟨by linarith only [hz_lo], by linarith only [hz_hi]⟩,
    ⟨by linarith only [hd_lo], by linarith only [hd_hi]⟩,
    ⟨by linarith only [ha14_eq, ha14_lo], by linarith only [ha14_eq, ha14_hi]⟩⟩

private noncomputable def ex1C : ℝ := Real.sqrt ((1 + Real.cos (105 * Real.pi / 180)) / 2)

private noncomputable def ex1S : ℝ := Real.sqrt ((1 - Real.cos (105 * Real.pi / 180)) / 2)

private noncomputable def example1UnitRays : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[ex1C, ex1S, 0], !₂[ex1C, -ex1S, 0], !₂[-ex1C, 0, ex1S], !₂[-ex1C, 0, -ex1S]]

private lemma example1_c_s_pos : 0 < ex1C ∧ 0 < ex1S := by
  obtain ⟨hcw_lo, hcw_hi⟩ := example1_cos_omega_bounds
  exact ⟨Real.sqrt_pos.mpr (by linarith), Real.sqrt_pos.mpr (by linarith)⟩

private lemma example1_family_affineIndependent {a b e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : 0 < e) :
    AffineIndependent ℝ ![a • example1UnitRays 0, a • example1UnitRays 1,
      b • example1UnitRays 2, e • example1UnitRays 3] := by
  obtain ⟨hc_pos, hs_pos⟩ := example1_c_s_pos
  rw [affineIndependent_iff_linearIndependent_sub_zero, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
  rw [Fin.sum_univ_three] at h0 h1 h2
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0 h1 h2
  have h0' : -ex1C * (g 1 * (b + a) + g 2 * (e + a)) = 0 := by
    have ht : g 0 * (a * ex1C - a * ex1C) + g 1 * (b * -ex1C - a * ex1C) +
        g 2 * (e * -ex1C - a * ex1C) = 0 := by
      simpa [example1UnitRays] using h0
    linarith
  have h1' : -2 * a * ex1S * g 0 - a * ex1S * (g 1 + g 2) = 0 := by
    have ht : g 0 * (a * -ex1S - a * ex1S) + g 1 * (0 - a * ex1S) +
        g 2 * (0 - a * ex1S) = 0 := by
      simpa [example1UnitRays] using h1
    linarith
  have h2' : ex1S * (g 1 * b - g 2 * e) = 0 := by
    have ht : g 0 * 0 + g 1 * (b * ex1S - 0) + g 2 * (e * -ex1S - 0) = 0 := by
      simpa [example1UnitRays] using h2
    linarith
  have hcomb1 : g 1 * (b + a) + g 2 * (e + a) = 0 :=
    (mul_eq_zero.mp h0').resolve_left (neg_ne_zero.mpr hc_pos.ne')
  have hcomb2 : g 1 * b - g 2 * e = 0 :=
    (mul_eq_zero.mp h2').resolve_left hs_pos.ne'
  have hg1 : g 1 * (b * (e + a) + e * (b + a)) = 0 := by nlinarith
  have hdet_pos : 0 < b * (e + a) + e * (b + a) := by nlinarith
  have hg1_zero : g 1 = 0 := (mul_eq_zero.mp hg1).resolve_right hdet_pos.ne'
  have hg2_zero : g 2 = 0 := by
    rw [hg1_zero, zero_mul, zero_sub, neg_eq_zero] at hcomb2
    exact (mul_eq_zero.mp hcomb2).resolve_right he.ne'
  have hg0_zero : g 0 = 0 := by
    rw [hg1_zero, hg2_zero, add_zero, mul_zero, sub_zero] at h1'
    exact (mul_eq_zero.mp h1').resolve_left (by nlinarith)
  intro i
  fin_cases i <;> simp [hg0_zero, hg1_zero, hg2_zero]

/-- Unit-circumradius almost Platonic tetrahedron with central angle $\omega = 105^\circ$ used to
generate Example 1 by positive radial scaling (`\ref{nonregulartetrahedraft}`). -/
noncomputable def example1AlmostPlatonic : Tetrahedron3 :=
  ⟨![1 • example1UnitRays 0, 1 • example1UnitRays 1, 1 • example1UnitRays 2,
      1 • example1UnitRays 3],
    example1_family_affineIndependent one_pos one_pos one_pos⟩

/-- Definitional unfolding of `example1AlmostPlatonic`. -/
private lemma example1AlmostPlatonic_def :
    example1AlmostPlatonic =
      ⟨![1 • example1UnitRays 0, 1 • example1UnitRays 1, 1 • example1UnitRays 2,
          1 • example1UnitRays 3],
        example1_family_affineIndependent one_pos one_pos one_pos⟩ := by
  unfold example1AlmostPlatonic
  rfl

/-- Concrete realizing $3$-simplex for Example 1 obtained by scaling `example1AlmostPlatonic` along
the rays from the origin by `(x, x, z, d)`. -/
noncomputable def example1Tetrahedron : Tetrahedron3 :=
  let ω := 105 * Real.pi / 180
  let x := xExplicit 3 ω
  let z := zExplicit 3 ω 4
  let d := dExplicit 3 ω 4 (9 / 2)
  let h := example1_values_and_radicands
  ⟨![x • example1UnitRays 0, x • example1UnitRays 1, z • example1UnitRays 2,
      d • example1UnitRays 3],
    example1_family_affineIndependent h.1 h.2.1 h.2.2.1⟩

/-- Definitional unfolding of `example1Tetrahedron`. -/
private lemma example1Tetrahedron_def :
    example1Tetrahedron =
      ⟨![xExplicit 3 (105 * Real.pi / 180) • example1UnitRays 0,
          xExplicit 3 (105 * Real.pi / 180) • example1UnitRays 1,
          zExplicit 3 (105 * Real.pi / 180) 4 • example1UnitRays 2,
          dExplicit 3 (105 * Real.pi / 180) 4 (9 / 2) • example1UnitRays 3],
        example1_family_affineIndependent example1_values_and_radicands.1
          example1_values_and_radicands.2.1 example1_values_and_radicands.2.2.1⟩ := by
  unfold example1Tetrahedron
  rfl

private lemma example1_cos_angle_interval {φ : ℝ}
    (hφ₀ : 0 ≤ φ) (hφπ : φ ≤ Real.pi)
    (hcosφ : Real.cos φ = phiCos (105 * Real.pi / 180)) :
    111.751 < φ * 180 / Real.pi ∧ φ * 180 / Real.pi < 111.753 := by
  have h58_cos : Real.cos (5 * Real.pi / 8) = -Real.sqrt (2 - Real.sqrt 2) / 2 := by
    have hpi54 : 5 * Real.pi / 4 = Real.pi + Real.pi / 4 := by ring
    have hcos54 : Real.cos (5 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
      rw [hpi54, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_four]
      ring
    have hsq : (2 * Real.cos (5 * Real.pi / 8)) ^ 2 = Real.sqrt (2 - Real.sqrt 2) ^ 2 := by
      have h2m := Real.cos_two_mul (5 * Real.pi / 8)
      have harg : 2 * (5 * Real.pi / 8) = 5 * Real.pi / 4 := by ring
      rw [harg, hcos54] at h2m
      have hs2_le : Real.sqrt 2 ≤ 2 := by
        have hsq2 : Real.sqrt 2 ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by positivity)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      rw [Real.sq_sqrt (by linarith)]
      linarith
    have hneg : Real.cos (5 * Real.pi / 8) ≤ 0 := by
      refine (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_).le
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
    have hlin : -2 * Real.cos (5 * Real.pi / 8) = Real.sqrt (2 - Real.sqrt 2) :=
      (sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg _)).mp (by linear_combination hsq)
    linarith
  have h58_sin : Real.sin (5 * Real.pi / 8) = Real.sqrt (2 + Real.sqrt 2) / 2 := by
    have hpi54 : 5 * Real.pi / 4 = Real.pi + Real.pi / 4 := by ring
    have hcos54 : Real.cos (5 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
      rw [hpi54, Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_four]
      ring
    have hsq : (2 * Real.sin (5 * Real.pi / 8)) ^ 2 = Real.sqrt (2 + Real.sqrt 2) ^ 2 := by
      have h2m := Real.cos_two_mul' (5 * Real.pi / 8)
      have harg : 2 * (5 * Real.pi / 8) = 5 * Real.pi / 4 := by ring
      rw [harg, hcos54] at h2m
      rw [Real.sq_sqrt (by positivity)]
      linarith [h2m, Real.sin_sq_add_cos_sq (5 * Real.pi / 8)]
    have hpos : 0 ≤ Real.sin (5 * Real.pi / 8) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hlin : 2 * Real.sin (5 * Real.pi / 8) = Real.sqrt (2 + Real.sqrt 2) :=
      (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq
    linarith
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_between 2 1.414213 1.414214
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hm_lo, hm_hi⟩ := sqrt_between (2 - Real.sqrt 2) 0.765366 0.765368
    (by norm_num) (by norm_num) (by linarith only [hs2_hi]) (by linarith only [hs2_lo])
  obtain ⟨hp_lo, hp_hi⟩ := sqrt_between (2 + Real.sqrt 2) 1.847758 1.847760
    (by norm_num) (by norm_num) (by linarith only [hs2_lo]) (by linarith only [hs2_hi])
  have hc58_lo : (-0.382684 : ℝ) < Real.cos (5 * Real.pi / 8) := by rw [h58_cos]; linarith
  have hc58_hi : Real.cos (5 * Real.pi / 8) < -0.382683 := by rw [h58_cos]; linarith
  have hs58_lo : (0.923879 : ℝ) < Real.sin (5 * Real.pi / 8) := by rw [h58_sin]; linarith
  have hs58_hi : Real.sin (5 * Real.pi / 8) < 0.923880 := by rw [h58_sin]; linarith
  have hcos_shift : ∀ {δ dlo dhi : ℝ}, 0.01 < dlo → dlo < δ → δ < dhi → dhi < 0.02 →
      (-0.382684 : ℝ) * (1 - 2 * (dlo / 2 - dhi ^ 3 / 48) ^ 2) +
        0.923879 * (dlo - dhi ^ 3 / 6) <
        Real.cos (5 * Real.pi / 8 - δ) ∧
      Real.cos (5 * Real.pi / 8 - δ) <
        (-0.382683 : ℝ) * (1 - dhi ^ 2 / 2) + 0.923880 * dhi := by
    intro δ dlo dhi hdlo_gt hlo hhi hdhi_lt
    have hdlo_pos : 0 < dlo := by linarith only [hdlo_gt]
    have hδ_pos : 0 < δ := lt_trans hdlo_pos hlo
    have hpow3 : δ ^ 3 < dhi ^ 3 :=
      pow_lt_pow_left₀ hhi hδ_pos.le (by norm_num : 3 ≠ 0)
    have hdhi_cub : dhi ^ 3 < 0.02 ^ 3 :=
      pow_lt_pow_left₀ hdhi_lt (by linarith only [hdlo_pos, hlo, hhi]) (by norm_num : 3 ≠ 0)
    have hdhi_sq : dhi ^ 2 < 0.02 ^ 2 :=
      pow_lt_pow_left₀ hdhi_lt (by linarith only [hdlo_pos, hlo, hhi]) (by norm_num : 2 ≠ 0)
    have hsin_lo : dlo - dhi ^ 3 / 6 < Real.sin δ := by
      have h1 := Real.sin_gt_sub_cube hδ_pos
      linarith only [h1, hlo, hpow3]
    have hsin_hi : Real.sin δ < dhi := lt_trans (Real.sin_lt hδ_pos) hhi
    have hcos_lo : 1 - dhi ^ 2 / 2 ≤ Real.cos δ := by
      have h1 : 1 - δ ^ 2 / 2 ≤ Real.cos δ := Real.one_sub_sq_div_two_le_cos
      have hsq : δ ^ 2 ≤ dhi ^ 2 := by nlinarith only [hlo, hhi, hdlo_pos]
      linarith only [h1, hsq]
    have hcos_hi : Real.cos δ < 1 - 2 * (dlo / 2 - dhi ^ 3 / 48) ^ 2 := by
      have hhalf_pos : 0 < δ / 2 := by positivity
      have hsh := Real.sin_gt_sub_cube hhalf_pos
      have hsh' : dlo / 2 - dhi ^ 3 / 48 < Real.sin (δ / 2) := by
        have hpow_half : (δ / 2) ^ 3 / 6 < dhi ^ 3 / 48 := by linarith only [hpow3]
        linarith only [hsh, hlo, hpow_half]
      have hnonneg : 0 ≤ dlo / 2 - dhi ^ 3 / 48 := by linarith only [hdlo_gt, hdhi_cub]
      have hsq : (dlo / 2 - dhi ^ 3 / 48) ^ 2 < Real.sin (δ / 2) ^ 2 := by
        nlinarith only [hsh', hnonneg]
      have hce : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
        have h1 := Real.cos_two_mul' (δ / 2)
        have h2 := Real.sin_sq_add_cos_sq (δ / 2)
        have harg : 2 * (δ / 2) = δ := by ring
        rw [harg] at h1
        linarith only [h1, h2]
      linarith only [hce, hsq]
    rw [Real.cos_sub]
    have hc_nonneg : 0 ≤ Real.cos δ := by linarith only [hcos_lo, hdhi_sq]
    have hs_nonneg : 0 ≤ Real.sin δ := by linarith only [hsin_lo, hdlo_gt, hdhi_cub]
    refine ⟨?_, ?_⟩
    · nlinarith only [hc58_lo, hs58_lo, hcos_hi, hsin_lo, hc_nonneg, hs_nonneg]
    · nlinarith only [hc58_hi, hs58_hi, hcos_lo, hsin_hi, hc_nonneg, hs_nonneg]
  obtain ⟨hcw_lo, hcw_hi⟩ := example1_cos_omega_bounds
  have hcosφ_lo : (-0.370591 : ℝ) < Real.cos φ := by
    rw [hcosφ, phiCos_def]; linarith only [hcw_hi]
  have hcosφ_hi : Real.cos φ < -0.370590 := by
    rw [hcosφ, phiCos_def]; linarith only [hcw_lo]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < 3.141593 := Real.pi_lt_d6
  let a₁ : ℝ := 111.751 * Real.pi / 180
  let a₂ : ℝ := 111.753 * Real.pi / 180
  let δ₁ : ℝ := 749 * Real.pi / 180000
  let δ₂ : ℝ := 747 * Real.pi / 180000
  have ha₁_eq : a₁ = 5 * Real.pi / 8 - δ₁ := by dsimp [a₁, δ₁]; ring
  have ha₂_eq : a₂ = 5 * Real.pi / 8 - δ₂ := by dsimp [a₂, δ₂]; ring
  have hδ₁_lo : (0.013072 : ℝ) < δ₁ := by dsimp [δ₁]; linarith only [hpi_lo]
  have hδ₁_hi : δ₁ < 0.013073 := by dsimp [δ₁]; linarith only [hpi_hi]
  have hδ₂_lo : (0.013037 : ℝ) < δ₂ := by dsimp [δ₂]; linarith only [hpi_lo]
  have hδ₂_hi : δ₂ < 0.013038 := by dsimp [δ₂]; linarith only [hpi_hi]
  have ⟨hcos_a₁_lo, _⟩ := hcos_shift (by norm_num) hδ₁_lo hδ₁_hi (by norm_num)
  have ⟨_, hcos_a₂_hi⟩ := hcos_shift (by norm_num) hδ₂_lo hδ₂_hi (by norm_num)
  have hcos_lt_a₁ : Real.cos φ < Real.cos a₁ := by
    rw [ha₁_eq]
    have hnum : (-0.370590 : ℝ) <
        (-0.382684 : ℝ) * (1 - 2 * (0.013072 / 2 - 0.013073 ^ 3 / 48) ^ 2) +
          0.923879 * (0.013072 - 0.013073 ^ 3 / 6) := by norm_num
    linarith only [hcosφ_hi, hnum, hcos_a₁_lo]
  have hcos_a₂_lt : Real.cos a₂ < Real.cos φ := by
    rw [ha₂_eq]
    have hnum : (-0.382683 : ℝ) * (1 - 0.013038 ^ 2 / 2) + 0.923880 * 0.013038 <
        (-0.370591 : ℝ) := by norm_num
    linarith only [hcosφ_lo, hnum, hcos_a₂_hi]
  have ha₁_lt : a₁ < φ := by
    by_contra hle
    push Not at hle
    have := Real.strictAntiOn_cos.antitoneOn
      ⟨hφ₀, hφπ⟩ ⟨by dsimp [a₁]; positivity, by dsimp [a₁]; linarith [Real.pi_pos]⟩ hle
    linarith only [this, hcos_lt_a₁]
  have hlt_a₂ : φ < a₂ := by
    by_contra hle
    push Not at hle
    have := Real.strictAntiOn_cos.antitoneOn
      ⟨by dsimp [a₂]; positivity, by dsimp [a₂]; linarith [Real.pi_pos]⟩ ⟨hφ₀, hφπ⟩ hle
    linarith only [this, hcos_a₂_lt]
  have hpi_pos := Real.pi_pos
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hpi_pos]
    dsimp [a₁] at ha₁_lt
    linarith
  · rw [div_lt_iff₀ hpi_pos]
    dsimp [a₂] at hlt_a₂
    linarith

/-- **Example 1 (lines 673--679, numerical bounds and printed-value refutations)**: for
$\omega = 105^\circ = 7\pi/12$, $a_{12} = 3$, $a_{13} = 4$, and $a_{34} = 9/2$, all four closed-form
outputs are strictly positive and satisfy $x \in (1.89, 1.90)$, $z \in (2.89, 2.90)$,
$d \in (2.77, 2.78)$, and $a_{14} \in (3.89, 3.90)$, refuting the printed values $2.85566$ and
$3.96628$. Moreover $\phi = \arccos(\mathrm{phiCos}\,\omega)$ satisfies
$111.751 < \phi \cdot 180 / \pi < 111.753$. -/
theorem example1_explicit_values :
    let ω := 105 * Real.pi / 180
    let x := xExplicit 3 ω
    let z := zExplicit 3 ω 4
    let d := dExplicit 3 ω 4 (9 / 2)
    let a₁₄ := a14Explicit 3 ω 4 (9 / 2)
    let φ := Real.arccos (phiCos ω)
    0 < x ∧ 0 < z ∧ 0 < d ∧ 0 < a₁₄ ∧
      (1.89 < x ∧ x < 1.90) ∧
      (2.89 < z ∧ z < 2.90) ∧
      (2.77 < d ∧ d < 2.78) ∧
      (3.89 < a₁₄ ∧ a₁₄ < 3.90) ∧
      d ≠ 2.85566 ∧
      a₁₄ ≠ 3.96628 ∧
      (111.751 < φ * 180 / Real.pi ∧ φ * 180 / Real.pi < 111.753) := by
  dsimp only
  obtain ⟨hx_pos, hz_pos, hd_pos, ha14_pos, _, _, hx, hz, hd, ha14⟩ :=
    example1_values_and_radicands
  obtain ⟨hcw_lo, hcw_hi⟩ := example1_cos_omega_bounds
  have hcos_bounds : -1 ≤ phiCos (105 * Real.pi / 180) ∧
      phiCos (105 * Real.pi / 180) ≤ 1 := by
    rw [phiCos_def]
    exact ⟨by linarith, by linarith⟩
  have hφ_ang := example1_cos_angle_interval
    (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    (Real.cos_arccos hcos_bounds.1 hcos_bounds.2)
  exact ⟨hx_pos, hz_pos, hd_pos, ha14_pos, hx, hz, hd, ha14,
    by linarith only [hd.2], by linarith only [ha14.2], hφ_ang⟩

/-- **Example 1 (lines 673--679, geometric construction via Proposition 3 and Theorem 4)**:
`example1Tetrahedron` is obtained from the almost Platonic tetrahedron `example1AlmostPlatonic` by
positive radial scaling along the rays from $A_0 = 0$, has interior Fermat--Torricelli point $A_0$,
realizes $a_{12} = 3$, $a_{13} = a_{23} = 4$, $a_{34} = 9/2$, central angles $\omega = 105^\circ$
and $\phi \in (111.751^\circ, 111.753^\circ)$, and matches Theorem 4's closed-form solution. -/
theorem example1_tetrahedron_explicit_solution :
    let T' := example1AlmostPlatonic
    let T := example1Tetrahedron
    let ω := 105 * Real.pi / 180
    let φ := ∠ (T.points 1) 0 (T.points 2)
    IsAlmostPlatonicTetrahedron T' ∧
      fermatPoint3 T' = 0 ∧
      fermatPoint3 T = 0 ∧
      IsFermatTorricelliPoint T 0 ∧
      (∃ t : Fin 4 → ℝ, (∀ i : Fin 4, 0 < t i) ∧
        ∀ i : Fin 4, T.points i - 0 = t i • (T'.points i - 0)) ∧
      dist (T.points 0) (T.points 1) = 3 ∧
      dist (T.points 0) (T.points 2) = 4 ∧
      dist (T.points 1) (T.points 2) = 4 ∧
      dist (T.points 2) (T.points 3) = 9 / 2 ∧
      ∠ (T.points 0) 0 (T.points 1) = ω ∧
      ∠ (T.points 2) 0 (T.points 3) = ω ∧
      ∠ (T.points 0) 0 (T.points 2) = φ ∧
      ∠ (T.points 0) 0 (T.points 3) = φ ∧
      ∠ (T.points 1) 0 (T.points 3) = φ ∧
      (111.751 < φ * 180 / Real.pi ∧ φ * 180 / Real.pi < 111.753) ∧
      dist 0 (T.points 0) = xExplicit 3 ω ∧
      dist 0 (T.points 1) = xExplicit 3 ω ∧
      dist 0 (T.points 2) = zExplicit 3 ω 4 ∧
      dist 0 (T.points 3) = dExplicit 3 ω 4 (9 / 2) ∧
      dist (T.points 0) (T.points 3) = a14Explicit 3 ω 4 (9 / 2) ∧
      dist (T.points 1) (T.points 3) = a14Explicit 3 ω 4 (9 / 2) := by
  dsimp only
  set T' := example1AlmostPlatonic
  set T := example1Tetrahedron
  set ω := 105 * Real.pi / 180
  set x := xExplicit 3 ω
  set z := zExplicit 3 ω 4
  set d := dExplicit 3 ω 4 (9 / 2)
  obtain ⟨hcw_lo, hcw_hi⟩ := example1_cos_omega_bounds
  obtain ⟨hx_pos, hz_pos, hd_pos, _, hz_rad_pos, hd_rad_pos, _, _, _, _⟩ :=
    example1_values_and_radicands
  have hc_sq : ex1C ^ 2 = (1 + Real.cos ω) / 2 := Real.sq_sqrt (by linarith)
  have hs_sq : ex1S ^ 2 = (1 - Real.cos ω) / 2 := Real.sq_sqrt (by linarith)
  have hcs_sq : ex1C ^ 2 + ex1S ^ 2 = 1 := by linarith
  have hcs_diff : ex1C ^ 2 - ex1S ^ 2 = Real.cos ω := by linarith
  have hc_neg : -ex1C ^ 2 = phiCos ω := by rw [phiCos_def]; linarith
  have hu_norm : ∀ i : Fin 4, ‖example1UnitRays i‖ = 1 := by
    intro i
    have hsq : ‖example1UnitRays i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      fin_cases i <;> simp [example1UnitRays] <;> linarith [hcs_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hu_sum : ∑ i : Fin 4, example1UnitRays i = 0 := by
    rw [Fin.sum_univ_four]
    ext k
    fin_cases k <;> simp [example1UnitRays]
  have hT'_pts : ∀ i : Fin 4, T'.points i = example1UnitRays i := by
    intro i
    fin_cases i <;> simp [T', example1AlmostPlatonic_def, Fin.isValue]
  have hT'_not0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ Set.range T'.points := by
    rintro ⟨i, hi⟩
    have hn := congrArg norm hi
    rw [norm_zero, hT'_pts i, hu_norm i] at hn
    norm_num at hn
  have hT'_fp : fermatPoint3 T' = 0 := by
    symm
    apply fermatPoint3_eq
    rw [EuclideanGeometry.isFermatPoint_iff_sum_unitVec_eq_zero hT'_not0]
    have hunit' : ∀ i : Fin 4,
        EuclideanGeometry.unitVec (0 : EuclideanSpace ℝ (Fin 3)) (T'.points i) =
          example1UnitRays i := by
      intro i
      rw [EuclideanGeometry.unitVec_def, dist_zero_left, hT'_pts i, hu_norm i, inv_one, one_smul,
        vsub_eq_sub, sub_zero]
    simp_rw [hunit']
    exact hu_sum
  have hT'_dist : ∀ i j : Fin 4,
      dist (T'.points i) (T'.points j) ^ 2 =
        ‖example1UnitRays i - example1UnitRays j‖ ^ 2 := by
    intro i j
    rw [hT'_pts i, hT'_pts j, dist_eq_norm]
  have h01' : dist (T'.points 0) (T'.points 1) = 2 * ex1S := by
    have hsq : dist (T'.points 0) (T'.points 1) ^ 2 = (2 * ex1S) ^ 2 := by
      rw [hT'_dist, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [example1UnitRays]
      ring
    exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) example1_c_s_pos.2.le)).mp hsq
  have h23' : dist (T'.points 2) (T'.points 3) = 2 * ex1S := by
    have hsq : dist (T'.points 2) (T'.points 3) ^ 2 = (2 * ex1S) ^ 2 := by
      rw [hT'_dist, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [example1UnitRays]
      ring
    exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) example1_c_s_pos.2.le)).mp hsq
  have h_lat_sq : ∀ i ∈ ({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)),
      dist (T'.points i.1) (T'.points i.2) ^ 2 = 3 + Real.cos ω := by
    rintro ⟨a, b⟩ hab
    fin_cases hab <;>
      · rw [hT'_dist, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [example1UnitRays]
        ring_nf
        linarith [hc_sq, hs_sq]
  have h_lat_eq : ∀ p q : Fin 4 × Fin 4,
      dist (T'.points p.1) (T'.points p.2) ^ 2 = dist (T'.points q.1) (T'.points q.2) ^ 2 →
      dist (T'.points p.1) (T'.points p.2) = dist (T'.points q.1) (T'.points q.2) :=
    fun _ _ h ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h
  have hT'_almost : IsAlmostPlatonicTetrahedron T' := by
    rw [isAlmostPlatonicTetrahedron_iff, isIsoscelesTetrahedron_iff_edges]
    refine ⟨⟨h01'.trans h23'.symm, ?_, ?_⟩, Or.inr (Or.inr ?_)⟩
    · exact h_lat_eq (0, 2) (1, 3) ((h_lat_sq _ (by decide)).trans (h_lat_sq _ (by decide)).symm)
    · exact h_lat_eq (0, 3) (1, 2) ((h_lat_sq _ (by decide)).trans (h_lat_sq _ (by decide)).symm)
    · exact h_lat_eq (0, 2) (0, 3) ((h_lat_sq _ (by decide)).trans (h_lat_sq _ (by decide)).symm)
  let t : Fin 4 → ℝ := ![x, x, z, d]
  have ht_pos : ∀ i : Fin 4, 0 < t i := by
    intro i
    fin_cases i
    · exact hx_pos
    · exact hx_pos
    · exact hz_pos
    · exact hd_pos
  have hray : ∀ i : Fin 4, T.points i - 0 = t i • (T'.points i - 0) := by
    intro i
    fin_cases i <;>
      simp [T, T', example1Tetrahedron_def, example1AlmostPlatonic_def, t, x, z, d, ω, Fin.isValue]
  have hT_fp : fermatPoint3 T = 0 :=
    fermatPoint3_ray_plasticity' hT'_almost.isIsosceles hT'_fp.symm ht_pos hray
  have hT_dist_0 : dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 0) = x := by
    change dist 0 (x • example1UnitRays 0) = x
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hx_pos.le, hu_norm 0, mul_one]
  have hT_dist_1 : dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 1) = x := by
    change dist 0 (x • example1UnitRays 1) = x
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hx_pos.le, hu_norm 1, mul_one]
  have hT_dist_2 : dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 2) = z := by
    change dist 0 (z • example1UnitRays 2) = z
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hz_pos.le, hu_norm 2, mul_one]
  have hT_dist_3 : dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 3) = d := by
    change dist 0 (d • example1UnitRays 3) = d
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hd_pos.le, hu_norm 3, mul_one]
  have hT_not0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ Set.range T.points := by
    rintro ⟨i, hi⟩
    have hdi := congrArg (dist (0 : EuclideanSpace ℝ (Fin 3))) hi
    rw [dist_self] at hdi
    have hpos : 0 < dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points i) := by
      fin_cases i
      · change 0 < dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 0); linarith [hT_dist_0]
      · change 0 < dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 1); linarith [hT_dist_1]
      · change 0 < dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 2); linarith [hT_dist_2]
      · change 0 < dist (0 : EuclideanSpace ℝ (Fin 3)) (T.points 3); linarith [hT_dist_3]
    linarith
  have hT_ft : IsFermatTorricelliPoint T 0 := by
    have hmin : EuclideanGeometry.IsFermatPoint T.points 0 := hT_fp ▸ fermatPoint3_spec T
    exact (isFermatTorricelliPoint_iff T 0).mpr
      ⟨hmin, Affine.Simplex.isFermatPoint_mem_interior T hT_not0 hmin⟩
  have hunit_T : ∀ i : Fin 4,
      EuclideanGeometry.unitVec (0 : EuclideanSpace ℝ (Fin 3)) (T.points i) =
        example1UnitRays i := by
    intro i
    rw [EuclideanGeometry.unitVec_def, vsub_eq_sub, sub_zero]
    fin_cases i
    · change (dist 0 (T.points 0))⁻¹ • (x • example1UnitRays 0) = example1UnitRays 0
      rw [hT_dist_0, smul_smul, inv_mul_cancel₀ hx_pos.ne', one_smul]
    · change (dist 0 (T.points 1))⁻¹ • (x • example1UnitRays 1) = example1UnitRays 1
      rw [hT_dist_1, smul_smul, inv_mul_cancel₀ hx_pos.ne', one_smul]
    · change (dist 0 (T.points 2))⁻¹ • (z • example1UnitRays 2) = example1UnitRays 2
      rw [hT_dist_2, smul_smul, inv_mul_cancel₀ hz_pos.ne', one_smul]
    · change (dist 0 (T.points 3))⁻¹ • (d • example1UnitRays 3) = example1UnitRays 3
      rw [hT_dist_3, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul]
  have hcos_pair : ∀ i j : Fin 4,
      Real.cos (∠ (T.points i) 0 (T.points j)) = ⟪example1UnitRays i, example1UnitRays j⟫ := by
    intro i j
    have hi : (0 : EuclideanSpace ℝ (Fin 3)) ≠ T.points i := fun h ↦ hT_not0 ⟨i, h.symm⟩
    have hj : (0 : EuclideanSpace ℝ (Fin 3)) ≠ T.points j := fun h ↦ hT_not0 ⟨j, h.symm⟩
    rw [← EuclideanGeometry.inner_unitVec_eq_cos_angle hi hj, hunit_T i, hunit_T j]
  have hcos01 : Real.cos (∠ (T.points 0) 0 (T.points 1)) = Real.cos ω := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [example1UnitRays]; ring_nf; linarith [hcs_diff]
  have hcos23 : Real.cos (∠ (T.points 2) 0 (T.points 3)) = Real.cos ω := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [example1UnitRays]; ring_nf; linarith [hcs_diff]
  have hcos12 : Real.cos (∠ (T.points 1) 0 (T.points 2)) = phiCos ω := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [example1UnitRays]; ring_nf; linarith [hc_neg]
  have hcos02 : Real.cos (∠ (T.points 0) 0 (T.points 2)) = phiCos ω := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [example1UnitRays]; ring_nf; linarith [hc_neg]
  have hcos03 : Real.cos (∠ (T.points 0) 0 (T.points 3)) = phiCos ω := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [example1UnitRays]; ring_nf; linarith [hc_neg]
  have hcos13 : Real.cos (∠ (T.points 1) 0 (T.points 3)) = phiCos ω := by
    rw [hcos_pair, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [example1UnitRays]; ring_nf; linarith [hc_neg]
  have hω_Icc : ω ∈ Set.Icc 0 Real.pi :=
    ⟨by dsimp [ω]; positivity, by dsimp [ω]; linarith [Real.pi_pos]⟩
  have hω01 : ∠ (T.points 0) 0 (T.points 1) = ω := Real.injOn_cos
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ hω_Icc hcos01
  have hω23 : ∠ (T.points 2) 0 (T.points 3) = ω := Real.injOn_cos
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ hω_Icc hcos23
  have hang_eq : ∀ i j k l : Fin 4,
      Real.cos (∠ (T.points i) 0 (T.points j)) = Real.cos (∠ (T.points k) 0 (T.points l)) →
      ∠ (T.points i) 0 (T.points j) = ∠ (T.points k) 0 (T.points l) :=
    fun _ _ _ _ h ↦ Real.injOn_cos
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ h
  have hφ₁ : ∠ (T.points 0) 0 (T.points 2) = ∠ (T.points 1) 0 (T.points 2) :=
    hang_eq 0 2 1 2 (hcos02.trans hcos12.symm)
  have hφ₂ : ∠ (T.points 0) 0 (T.points 3) = ∠ (T.points 1) 0 (T.points 2) :=
    hang_eq 0 3 1 2 (hcos03.trans hcos12.symm)
  have hφ₃ : ∠ (T.points 1) 0 (T.points 3) = ∠ (T.points 1) 0 (T.points 2) :=
    hang_eq 1 3 1 2 (hcos13.trans hcos12.symm)
  have hφ_bounds := example1_cos_angle_interval
    (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _) hcos12
  have ha12_eq : dist (T.points 0) (T.points 1) = 3 := by
    have hx_sq : x ^ 2 = 9 / (2 * (1 - Real.cos ω)) := by
      have h1c_pos : 0 < 1 - Real.cos ω := by linarith only [hcw_hi]
      rw [show x = xExplicit 3 ω from rfl, xExplicit_def, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt h1c_pos.le]
      field_simp
      ring
    have hsq : dist (T.points 0) (T.points 1) ^ 2 = 3 ^ 2 := by
      rw [sq, EuclideanGeometry.law_cos (T.points 0) 0 (T.points 1),
        dist_comm (T.points 0) 0, dist_comm (T.points 1) 0,
        hT_dist_0, hT_dist_1, hcos01]
      have h1c_ne : 1 - Real.cos ω ≠ 0 := by linarith only [hcw_hi]
      calc
        x * x + x * x - 2 * x * x * Real.cos ω = 2 * x ^ 2 * (1 - Real.cos ω) := by ring
        _ = 2 * (9 / (2 * (1 - Real.cos ω))) * (1 - Real.cos ω) := by rw [hx_sq]
        _ = 3 ^ 2 := by field_simp [h1c_ne]; ring
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hz_quad : z ^ 2 - 2 * x * phiCos ω * z + x ^ 2 = 4 ^ 2 := by
    have hsq : (z - x * phiCos ω) ^ 2 = 4 ^ 2 - x ^ 2 * (1 - phiCos ω ^ 2) := by
      have hz_un : z = x * phiCos ω + Real.sqrt (4 ^ 2 - x ^ 2 * (1 - phiCos ω ^ 2)) := by
        rw [show z = zExplicit 3 ω 4 from rfl, zExplicit_def]
      have hsub : z - x * phiCos ω = Real.sqrt (4 ^ 2 - x ^ 2 * (1 - phiCos ω ^ 2)) := by
        linarith only [hz_un]
      rw [hsub, Real.sq_sqrt hz_rad_pos.le]
    linear_combination hsq
  have ha13_eq : dist (T.points 0) (T.points 2) = 4 := by
    have hsq : dist (T.points 0) (T.points 2) ^ 2 = 4 ^ 2 := by
      rw [sq, EuclideanGeometry.law_cos (T.points 0) 0 (T.points 2),
        dist_comm (T.points 0) 0, dist_comm (T.points 2) 0,
        hT_dist_0, hT_dist_2, hcos02, ← sq, ← sq]
      linarith only [hz_quad]
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have ha23_eq : dist (T.points 1) (T.points 2) = 4 := by
    have hsq : dist (T.points 1) (T.points 2) ^ 2 = 4 ^ 2 := by
      rw [sq, EuclideanGeometry.law_cos (T.points 1) 0 (T.points 2),
        dist_comm (T.points 1) 0, dist_comm (T.points 2) 0,
        hT_dist_1, hT_dist_2, hcos12, ← sq, ← sq]
      linarith only [hz_quad]
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hd_quad : d ^ 2 - 2 * z * Real.cos ω * d + z ^ 2 = (9 / 2 : ℝ) ^ 2 := by
    have hsq : (d - z * Real.cos ω) ^ 2 = (9 / 2 : ℝ) ^ 2 - z ^ 2 * Real.sin ω ^ 2 := by
      have hd_un : d = z * Real.cos ω + Real.sqrt ((9 / 2 : ℝ) ^ 2 - z ^ 2 * Real.sin ω ^ 2) := by
        rw [show d = dExplicit 3 ω 4 (9 / 2) from rfl, dExplicit_def]
      have hsub : d - z * Real.cos ω =
          Real.sqrt ((9 / 2 : ℝ) ^ 2 - z ^ 2 * Real.sin ω ^ 2) := by
        linarith only [hd_un]
      rw [hsub, Real.sq_sqrt hd_rad_pos.le]
    have htrig := Real.sin_sq_add_cos_sq ω
    linear_combination hsq - z ^ 2 * htrig
  have ha34_eq : dist (T.points 2) (T.points 3) = 9 / 2 := by
    have hsq : dist (T.points 2) (T.points 3) ^ 2 = (9 / 2 : ℝ) ^ 2 := by
      rw [sq, EuclideanGeometry.law_cos (T.points 2) 0 (T.points 3),
        dist_comm (T.points 2) 0, dist_comm (T.points 3) 0,
        hT_dist_2, hT_dist_3, hcos23, ← sq, ← sq]
      linarith only [hd_quad]
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hbranch : dist (fermatPoint3 T) (T.points 2) *
      Real.cos (∠ (T.points 0) (fermatPoint3 T) (T.points 1)) ≤
      dist (fermatPoint3 T) (T.points 3) := by
    rw [hT_fp, hT_dist_2, hT_dist_3, hω01]
    have hmul_neg : z * Real.cos ω ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hz_pos.le (by linarith only [hcw_hi])
    linarith only [hmul_neg, hd_pos]
  obtain ⟨hx0, hx1, hz2, hd3, ha14_eq, ha24_eq⟩ := explicit_solution_theorem T
    (by simpa [hT_fp] using hT_not0) (by simpa [hT_fp] using hω23.trans hω01.symm)
    (by simpa [hT_fp] using hφ₁) (by simpa [hT_fp] using hφ₂) (by simpa [hT_fp] using hφ₃)
    (ha23_eq.trans ha13_eq.symm) hbranch
  rw [hT_fp, ha12_eq, hω01] at hx0 hx1
  rw [hT_fp, ha12_eq, ha13_eq, hω01] at hz2
  rw [hT_fp, ha12_eq, ha13_eq, ha34_eq, hω01] at hd3 ha14_eq ha24_eq
  exact ⟨hT'_almost, hT'_fp, hT_fp, hT_ft, ⟨t, ht_pos, hray⟩, ha12_eq, ha13_eq, ha23_eq,
    ha34_eq, hω01, hω23, hφ₁, hφ₂, hφ₃, hφ_bounds, hx0, hx1, hz2, hd3, ha14_eq, ha24_eq⟩

end Papers.arxiv_2405_08004

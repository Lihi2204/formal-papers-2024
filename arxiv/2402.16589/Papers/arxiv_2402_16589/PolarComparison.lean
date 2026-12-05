module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2402_16589.DiskEquivalence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Polar-to-NURBS Comparison and General Polar Bézier Elements

Formalization of Appendix B of Thomas Apel and Philipp Zilk, *Isogeometric analysis of the Laplace
eigenvalue problem on circular sectors: Regularity properties, graded meshes & variational crimes*
(`arXiv:2402.16589`): exact interpolation of trigonometric coordinates `(cos(2πφ), sin(2πφ))` by
the rational NURBS angular maps `(g₁(φ), g₂(φ))` at the eighths `i / 8` (`i : Fin 9`), uniform
deviation bounds on `[0, 1]`, unification of the classic polar map `polarParam` with `polarPoint`,
equality of radial components `r = ζ₁`, the strictly monotone surjective angular transfer map
`nurbsPolarAngle : [0, 1] → [0, 2π]`, and the exact polar-sector representation
`F(Q) = \mathring{F}(\mathring{Q})` for arbitrary rectangular parametric subcells `Q ⊆ (0, 1)²`.

## Main declarations

* Rational-trigonometric interpolation and bounds: `quarterCos_zero`, `quarterSin_zero`,
  `quarterCos_one`, `quarterSin_one`, `quarterCos_half`, `quarterSin_half`, `g_at_eighths`,
  `abs_g_sub_trig_le`, `exists_uniform_bound_g_sub_trig`.
* Polar map, angular transfer, and rectangular subcell images: `polarParam`,
  `polarParam_eq_polarPoint`, `norm_polarParam`, `radial_eq_of_polarParam_eq_diskParam`,
  `nurbsPolarAngle`, `nurbsPolarAngle_quarter`, `nurbsPolarAngle_zero`, `nurbsPolarAngle_one`,
  `strictMonoOn_nurbsPolarAngle`, `nurbsPolarAngle_mem_Icc`, `nurbsPolarAngle_mem_Ioo`,
  `cos_sin_nurbsPolarAngle`, `polarParam_nurbsPolarAngle`, `surjOn_nurbsPolarAngle`,
  `diskParam_image_rect_eq_polar`.

## Source correspondence

`2024_ApelZilk_CAMWA_preprint.tex` (`arXiv:2402.16589`):
* Appendix B (`\label{sec: appendix comparison}`,
  `\label{eq: equality polar and NURBS coordinates}`, lines 2020–2069): `g_at_eighths`,
  `exists_uniform_bound_g_sub_trig`, `polarParam`, `polarParam_eq_polarPoint`,
  `radial_eq_of_polarParam_eq_diskParam`, `nurbsPolarAngle`, `polarParam_nurbsPolarAngle`,
  `diskParam_image_rect_eq_polar`.
-/

public section

namespace Papers.arxiv_2402_16589

/-! ### 1. Endpoint/Midpoint Values and Trigonometric Comparison -/

/-- Endpoint value `quarterCos 0 = 1`. -/
theorem quarterCos_zero : quarterCos 0 = 1 := by simp [quarterCos_apply]

/-- Endpoint value `quarterSin 0 = 0`. -/
theorem quarterSin_zero : quarterSin 0 = 0 := by simp [quarterSin_apply]

/-- Endpoint value `quarterCos 1 = 0`. -/
theorem quarterCos_one : quarterCos 1 = 0 := by simp [quarterCos_apply]

/-- Endpoint value `quarterSin 1 = 1`. -/
theorem quarterSin_one : quarterSin 1 = 1 := by simp [quarterSin_apply]

/-- Midpoint value `quarterCos (1 / 2) = 1 / √2`. -/
theorem quarterCos_half : quarterCos (1 / 2) = 1 / Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  rw [quarterCos_apply, div_eq_div_iff (quarterDenom_pos _).ne' hs]
  nlinarith [hsq]

/-- Midpoint value `quarterSin (1 / 2) = 1 / √2`. -/
theorem quarterSin_half : quarterSin (1 / 2) = 1 / Real.sqrt 2 := by
  rw [quarterSin_eq_quarterCos_one_sub, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, quarterCos_half]

private lemma inv_sqrt_two_eq : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  nlinarith [hsq]

private lemma g_at_quarter_zero (q : Fin 4) :
    g1 ((q : ℝ) / 4) = Real.cos ((q : ℝ) * Real.pi / 2) ∧
      g2 ((q : ℝ) / 4) = Real.sin ((q : ℝ) * Real.pi / 2) := by
  have hgp := g_quarter_param q (t := 0) ⟨le_rfl, zero_le_one⟩
  rw [add_zero, quarterCos_zero, quarterSin_zero] at hgp
  have htrig := polar_quadrant_trig q 0
  rw [add_zero, Real.cos_zero, Real.sin_zero] at htrig
  rw [hgp.1, hgp.2, htrig.1, htrig.2]
  exact ⟨rfl, rfl⟩

private lemma g_at_quarter_half (q : Fin 4) :
    g1 (((q : ℝ) + 1 / 2) / 4) = Real.cos (((q : ℝ) + 1 / 2) * Real.pi / 2) ∧
      g2 (((q : ℝ) + 1 / 2) / 4) = Real.sin (((q : ℝ) + 1 / 2) * Real.pi / 2) := by
  have hgp := g_quarter_param q (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [quarterCos_half, quarterSin_half, inv_sqrt_two_eq] at hgp
  have htrig := polar_quadrant_trig q (Real.pi / 4)
  rw [show (q : ℝ) * Real.pi / 2 + Real.pi / 4 = ((q : ℝ) + 1 / 2) * Real.pi / 2 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four] at htrig
  rw [hgp.1, hgp.2, htrig.1, htrig.2]
  exact ⟨rfl, rfl⟩

/-- Exact equality `g₁(i / 8) = cos(2π i / 8)` and `g₂(i / 8) = sin(2π i / 8)` for `i : Fin 9`. -/
theorem g_at_eighths (i : Fin 9) :
    g1 ((i : ℝ) / 8) = Real.cos (2 * Real.pi * ((i : ℝ) / 8)) ∧
      g2 ((i : ℝ) / 8) = Real.sin (2 * Real.pi * ((i : ℝ) / 8)) := by
  by_cases hi8 : i.1 = 8
  · have hgp := g_quarter_param 3 (t := 1) ⟨zero_le_one, le_rfl⟩
    rw [show (((3 : Fin 4) : ℝ) + 1) / 4 = (i : ℝ) / 8 by rw [hi8]; norm_num,
      quarterCos_one, quarterSin_one] at hgp
    have htrig : 2 * Real.pi * ((i : ℝ) / 8) = 2 * Real.pi := by rw [hi8]; norm_num
    rw [hgp.1, hgp.2, htrig, Real.cos_two_pi, Real.sin_two_pi]
    norm_num
  · let q : Fin 4 := ⟨i.1 / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one i.1 with heven | hodd
    · have hiq : (i : ℝ) / 8 = (q : ℝ) / 4 := by
        have : (i.1 : ℝ) = 2 * (q.1 : ℝ) := by exact_mod_cast (by omega : i.1 = 2 * (i.1 / 2))
        linarith
      have harg : 2 * Real.pi * ((i : ℝ) / 8) = (q : ℝ) * Real.pi / 2 := by rw [hiq]; ring
      rw [harg, hiq]
      exact g_at_quarter_zero q
    · have hiq : (i : ℝ) / 8 = ((q : ℝ) + 1 / 2) / 4 := by
        have : (i.1 : ℝ) = 2 * (q.1 : ℝ) + 1 := by
          exact_mod_cast (by omega : i.1 = 2 * (i.1 / 2) + 1)
        linarith
      have harg : 2 * Real.pi * ((i : ℝ) / 8) = ((q : ℝ) + 1 / 2) * Real.pi / 2 := by
        rw [hiq]; ring
      rw [harg, hiq]
      exact g_at_quarter_half q

private lemma quarterCos_le_one (t : ℝ) : quarterCos t ≤ 1 := by
  have hsq : quarterCos t ^ 2 ≤ 1 := by
    nlinarith [quarterCos_sq_add_quarterSin_sq t, sq_nonneg (quarterSin t)]
  nlinarith

private lemma cos_le_deg4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f (t : ℝ) : ℝ := (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    have hd : deriv f t = Real.sin t - (t - t ^ 3 / 6) := by
      have h := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      have hhas : HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t :=
        (h.congr_deriv (by norm_num; ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact hhas.deriv
    rw [hd]; linarith [Real.sin_ge_sub_cube ht0]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp only [f] at h0; norm_num [Real.cos_zero] at h0; linarith

private lemma sin_le_deg5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f (t : ℝ) : ℝ := (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    have hd : deriv f t = (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
      have h := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      have hhas : HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t :=
        (h.congr_deriv (by norm_num; ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp [f])
      exact hhas.deriv
    rw [hd]; linarith [cos_le_deg4 ht0]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp only [f] at h0; norm_num [Real.sin_zero] at h0; linarith

private lemma cos_ge_deg6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let f (t : ℝ) : ℝ := Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    have hd : deriv f t = (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by
      have h := (Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))
      have hhas : HasDerivAt f ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t :=
        (h.congr_deriv (by norm_num; ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact hhas.deriv
    rw [hd]; linarith [sin_le_deg5 ht0]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp only [f] at h0; norm_num [Real.cos_zero] at h0; linarith

private lemma sin_ge_deg7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  let f (t : ℝ) : ℝ := Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    have hd : deriv f t = Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
      have h := (Real.hasDerivAt_sin t).sub
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))
      have hhas : HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t :=
        (h.congr_deriv (by norm_num; ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp [f])
      exact hhas.deriv
    rw [hd]; linarith [cos_ge_deg6 ht0]
  have h0 := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp only [f] at h0; norm_num [Real.sin_zero] at h0; linarith

private lemma abs_cos_sub_poly_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 / 720 :=
  abs_sub_le_iff.mpr ⟨by linarith [cos_le_deg4 hx, pow_nonneg hx 6], by linarith [cos_ge_deg6 hx]⟩

private lemma abs_sin_sub_poly_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)| ≤ x ^ 7 / 5040 :=
  abs_sub_le_iff.mpr ⟨by linarith [sin_le_deg5 hx, pow_nonneg hx 7], by linarith [sin_ge_deg7 hx]⟩

private lemma sum_bernstein_nonneg {d : ℕ} (b : Fin (d + 1) → ℝ) (hb : ∀ k, 0 ≤ b k)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ∑ k : Fin (d + 1), b k * (u ^ k.1 * (1 - u) ^ (d - k.1)) :=
  Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hb k) (mul_nonneg (pow_nonneg hu.1 _) (pow_nonneg (sub_nonneg.mpr hu.2) _))

private lemma quarterDenom_ge_four_fifths {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (4 / 5 : ℝ) ≤ 1 - (2 - Real.sqrt 2) * t * (1 - t) := by
  have hsq : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hprod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

private lemma quarterApproxDenom_ge_four_fifths (t : ℝ) :
    (4 / 5 : ℝ) ≤ 1 - (2 - (99 / 70 : ℝ)) * t * (1 - t) := by
  have hprod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  nlinarith

private lemma abs_sqrt_two_sub_approx_le : |Real.sqrt 2 - (99 / 70 : ℝ)| ≤ 1 / 10000 := by
  have hlo : (99 / 70 : ℝ) - 1 / 10000 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 2 < (99 / 70 : ℝ) := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma abs_pi_sub_approx_le : |Real.pi - (355 / 113 : ℝ)| ≤ 1 / 10000 := by
  have hgt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hlt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma quarterCos_approx_err {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |quarterCos t - (((1 - t) ^ 2 + (99 / 70 : ℝ) * t * (1 - t)) /
      (1 - (2 - (99 / 70 : ℝ)) * t * (1 - t)))| ≤ 1 / 20000 := by
  set D := 1 - (2 - Real.sqrt 2) * t * (1 - t)
  set D0 := 1 - (2 - (99 / 70 : ℝ)) * t * (1 - t)
  have hD : (4 / 5 : ℝ) ≤ D := quarterDenom_ge_four_fifths ht
  have hD0 : (4 / 5 : ℝ) ≤ D0 := quarterApproxDenom_ge_four_fifths t
  have hDpos : 0 < D := by linarith
  have hD0pos : 0 < D0 := by linarith
  have hq : quarterCos t = ((1 - t) ^ 2 + Real.sqrt 2 * t * (1 - t)) / D := quarterCos_apply t
  have heq : quarterCos t - (((1 - t) ^ 2 + (99 / 70 : ℝ) * t * (1 - t)) / D0) =
      (Real.sqrt 2 - 99 / 70) * (t ^ 3 * (1 - t)) / (D * D0) := by
    rw [hq, div_sub_div _ _ hDpos.ne' hD0pos.ne', div_eq_div_iff (mul_ne_zero hDpos.ne' hD0pos.ne')
      (mul_ne_zero hDpos.ne' hD0pos.ne')]
    dsimp only [D, D0]; ring
  rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos hDpos hD0pos)]
  have ht3 : |t ^ 3 * (1 - t)| ≤ 1 / 4 := by
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg ht.1 3) (sub_nonneg.mpr ht.2))]
    have htp : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    nlinarith [pow_le_one₀ ht.1 ht.2 (n := 2)]
  have hnum : |Real.sqrt 2 - 99 / 70| * |t ^ 3 * (1 - t)| ≤ (1 / 10000) * (1 / 4) :=
    mul_le_mul abs_sqrt_two_sub_approx_le ht3 (abs_nonneg _) (by positivity)
  have hden : (16 / 25 : ℝ) ≤ D * D0 := by nlinarith
  exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans (by norm_num)

private lemma quarterSin_approx_err {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |quarterSin t - (((99 / 70 : ℝ) * t * (1 - t) + t ^ 2) /
      (1 - (2 - (99 / 70 : ℝ)) * t * (1 - t)))| ≤ 1 / 20000 := by
  have heq : (((99 / 70 : ℝ) * t * (1 - t) + t ^ 2) /
        (1 - (2 - (99 / 70 : ℝ)) * t * (1 - t))) =
      (((1 - (1 - t)) ^ 2 + (99 / 70 : ℝ) * (1 - t) * (1 - (1 - t))) /
        (1 - (2 - (99 / 70 : ℝ)) * (1 - t) * (1 - (1 - t)))) := by ring_nf
  rw [quarterSin_eq_quarterCos_one_sub, heq]
  exact quarterCos_approx_err ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩

private lemma quarterCos_poly_approx_err {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let D0 := 1 - (2 - (99 / 70 : ℝ)) * t * (1 - t)
    let N0 := (1 - t) ^ 2 + (99 / 70 : ℝ) * t * (1 - t)
    let x0 := (355 / 113 : ℝ) * t / 2
    |N0 / D0 - (1 - x0 ^ 2 / 2 + x0 ^ 4 / 24)| ≤ 161 / 10000 := by
  intro D0 N0 x0
  have hD0 : 0 < D0 := by dsimp only [D0]; linarith [quarterApproxDenom_ge_four_fifths t]
  set u : ℝ := 2 * t
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htu : t = u / 2 := by dsimp [u]; ring
  let bPos : Fin 7 → ℝ :=
    ![161 / 10000, 18377 / 200000, 1423527397 / 5107600000, 15290079071 / 35753200000,
      6954938100412933 / 21913565318400000, 9505322769855313 / 87654261273600000,
      2361863371445521 / 175308522547200000]
  let bNeg : Fin 7 → ℝ :=
    ![161 / 10000, 18377 / 200000, 826702397 / 5107600000, 5037760321 / 35753200000,
      2182799501706683 / 21913565318400000, 4949741456774063 / 87654261273600000,
      2456491370764271 / 175308522547200000]
  have hPos_ge : 0 ≤ (161 / 10000 : ℝ) * D0 + (N0 - D0 * (1 - x0 ^ 2 / 2 + x0 ^ 4 / 24)) := by
    have heq : (161 / 10000 : ℝ) * D0 + (N0 - D0 * (1 - x0 ^ 2 / 2 + x0 ^ 4 / 24)) =
        ∑ k : Fin 7, bPos k * (u ^ k.1 * (1 - u) ^ (6 - k.1)) := by
      dsimp only [D0, N0, x0]; rw [htu]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, bPos,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
    rw [heq]
    exact sum_bernstein_nonneg bPos (fun k ↦ by fin_cases k <;> norm_num [bPos]) hu
  have hNeg_ge : 0 ≤ (161 / 10000 : ℝ) * D0 - (N0 - D0 * (1 - x0 ^ 2 / 2 + x0 ^ 4 / 24)) := by
    have heq : (161 / 10000 : ℝ) * D0 - (N0 - D0 * (1 - x0 ^ 2 / 2 + x0 ^ 4 / 24)) =
        ∑ k : Fin 7, bNeg k * (u ^ k.1 * (1 - u) ^ (6 - k.1)) := by
      dsimp only [D0, N0, x0]; rw [htu]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, bNeg,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
    rw [heq]
    exact sum_bernstein_nonneg bNeg (fun k ↦ by fin_cases k <;> norm_num [bNeg]) hu
  have hdiv : N0 / D0 - (1 - x0 ^ 2 / 2 + x0 ^ 4 / 24) =
      (N0 - D0 * (1 - x0 ^ 2 / 2 + x0 ^ 4 / 24)) / D0 := by
    field_simp [hD0.ne']
  rw [hdiv, abs_div, abs_of_pos hD0, div_le_iff₀ hD0, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma quarterSin_poly_approx_err {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let D0 := 1 - (2 - (99 / 70 : ℝ)) * t * (1 - t)
    let N0 := (99 / 70 : ℝ) * t * (1 - t) + t ^ 2
    let x0 := (355 / 113 : ℝ) * t / 2
    |N0 / D0 - (x0 - x0 ^ 3 / 6 + x0 ^ 5 / 120)| ≤ 161 / 10000 := by
  intro D0 N0 x0
  have hD0 : 0 < D0 := by dsimp only [D0]; linarith [quarterApproxDenom_ge_four_fifths t]
  have hbounds : 0 ≤ (161 / 10000 : ℝ) * D0 + (N0 - D0 * (x0 - x0 ^ 3 / 6 + x0 ^ 5 / 120)) ∧
      0 ≤ (161 / 10000 : ℝ) * D0 - (N0 - D0 * (x0 - x0 ^ 3 / 6 + x0 ^ 5 / 120)) := by
    rcases le_or_gt t (1 / 4) with hlo | hhi
    · set u : ℝ := 4 * t
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have htu : t = u / 4 := by dsimp [u]; ring
      let bPos : Fin 8 → ℝ :=
        ![161 / 10000, 22532367 / 316400000, 153628361 / 1265600000,
          1899193306903 / 19392535680000, 5767746209881 / 155140285440000,
          168506239888811469 / 21130520584355840000,
          1381804006028544377 / 362237495731814400000,
          13728827640382178237 / 10142649880490803200000]
      let bNeg : Fin 8 → ℝ :=
        ![161 / 10000, 47292367 / 316400000, 667858361 / 1265600000,
          18698952075653 / 19392535680000, 156274342678631 / 155140285440000,
          12874571722312135219 / 21130520584355840000,
          72153766018138773127 / 362237495731814400000,
          276997552871536081987 / 10142649880490803200000]
      constructor
      · have heq : (161 / 10000 : ℝ) * D0 + (N0 - D0 * (x0 - x0 ^ 3 / 6 + x0 ^ 5 / 120)) =
            ∑ k : Fin 8, bPos k * (u ^ k.1 * (1 - u) ^ (7 - k.1)) := by
          dsimp only [D0, N0, x0]; rw [htu]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, bPos,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
          ring
        rw [heq]
        exact sum_bernstein_nonneg bPos (fun k ↦ by fin_cases k <;> norm_num [bPos]) hu
      · have heq : (161 / 10000 : ℝ) * D0 - (N0 - D0 * (x0 - x0 ^ 3 / 6 + x0 ^ 5 / 120)) =
            ∑ k : Fin 8, bNeg k * (u ^ k.1 * (1 - u) ^ (7 - k.1)) := by
          dsimp only [D0, N0, x0]; rw [htu]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, bNeg,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
          ring
        rw [heq]
        exact sum_bernstein_nonneg bNeg (fun k ↦ by fin_cases k <;> norm_num [bNeg]) hu
    · set u : ℝ := 4 * t - 1
      have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      have htu : t = (1 + u) / 4 := by dsimp [u]; ring
      let cPos : Fin 8 → ℝ :=
        ![13728827640382178237 / 10142649880490803200000,
          10965219628325089483 / 724474991463628800000,
          64151530909428463863 / 845220823374233600000,
          16286595014275179171 / 84522082337423360000,
          33870720085110961123 / 126783123506135040000,
          3109318825564122931 / 15093228988825600000,
          13176803142694721263 / 158478904382668800000,
          1086910807386717367 / 79239452191334400000]
      let cNeg : Fin 8 → ℝ :=
        ![276997552871536081987 / 10142649880490803200000,
          132690020835258535733 / 724474991463628800000,
          433660290485352335113 / 845220823374233600000,
          66017839187820035421 / 84522082337423360000,
          88838703183867577373 / 126783123506135040000,
          5620057692021759181 / 15093228988825600000,
          17313745666008842513 / 158478904382668800000,
          1090985536092108617 / 79239452191334400000]
      constructor
      · have heq : (161 / 10000 : ℝ) * D0 + (N0 - D0 * (x0 - x0 ^ 3 / 6 + x0 ^ 5 / 120)) =
            ∑ k : Fin 8, cPos k * (u ^ k.1 * (1 - u) ^ (7 - k.1)) := by
          dsimp only [D0, N0, x0]; rw [htu]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, cPos,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
          ring
        rw [heq]
        exact sum_bernstein_nonneg cPos (fun k ↦ by fin_cases k <;> norm_num [cPos]) hu
      · have heq : (161 / 10000 : ℝ) * D0 - (N0 - D0 * (x0 - x0 ^ 3 / 6 + x0 ^ 5 / 120)) =
            ∑ k : Fin 8, cNeg k * (u ^ k.1 * (1 - u) ^ (7 - k.1)) := by
          dsimp only [D0, N0, x0]; rw [htu]
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, cNeg,
            Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
          ring
        rw [heq]
        exact sum_bernstein_nonneg cNeg (fun k ↦ by fin_cases k <;> norm_num [cNeg]) hu
  have hdiv : N0 / D0 - (x0 - x0 ^ 3 / 6 + x0 ^ 5 / 120) =
      (N0 - D0 * (x0 - x0 ^ 3 / 6 + x0 ^ 5 / 120)) / D0 := by
    field_simp [hD0.ne']
  rw [hdiv, abs_div, abs_of_pos hD0, div_le_iff₀ hD0, abs_le]
  exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩

private lemma quarterCos_Sin_sub_trig_le_of_half {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |quarterCos t - Real.cos (Real.pi * t / 2)| ≤ 1 / 60 ∧
      |quarterSin t - Real.sin (Real.pi * t / 2)| ≤ 1 / 60 := by
  have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  set x0 : ℝ := (355 / 113 : ℝ) * t / 2
  have hx0 : 0 ≤ x0 := by dsimp [x0]; linarith [ht.1]
  have hx0_hi : x0 ≤ 4 / 5 := by dsimp [x0]; linarith [ht.2]
  have harg : |Real.pi * t / 2 - x0| ≤ 1 / 40000 := by
    have ht2 : 0 ≤ t / 2 := by linarith [ht.1]
    have ht4 : t / 2 ≤ 1 / 4 := by linarith [ht.2]
    rw [show Real.pi * t / 2 - x0 = (Real.pi - 355 / 113) * (t / 2) by dsimp [x0]; ring,
      abs_mul, abs_of_nonneg ht2]
    exact (mul_le_mul abs_pi_sub_approx_le ht4 ht2 (by norm_num)).trans (by norm_num)
  have hc_approx := quarterCos_approx_err ht01
  have hs_approx := quarterSin_approx_err ht01
  have hc_poly := quarterCos_poly_approx_err ht
  have hs_poly := quarterSin_poly_approx_err ht
  have hc_tay : |1 - x0 ^ 2 / 2 + x0 ^ 4 / 24 - Real.cos x0| ≤ 4 / 10000 := by
    rw [abs_sub_comm]
    exact (abs_cos_sub_poly_le hx0).trans
      ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hx0_hi 6) (by norm_num)).trans
        (by norm_num))
  have hs_tay : |x0 - x0 ^ 3 / 6 + x0 ^ 5 / 120 - Real.sin x0| ≤ 1 / 20000 := by
    rw [abs_sub_comm]
    exact (abs_sin_sub_poly_le hx0).trans
      ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hx0_hi 7) (by norm_num)).trans
        (by norm_num))
  have hc_trig : |Real.cos x0 - Real.cos (Real.pi * t / 2)| ≤ 1 / 40000 :=
    (Real.abs_cos_sub_cos_le _ _).trans (by simpa only [abs_sub_comm] using harg)
  have hs_trig : |Real.sin x0 - Real.sin (Real.pi * t / 2)| ≤ 1 / 40000 :=
    (Real.abs_sin_sub_sin_le _ _).trans (by simpa only [abs_sub_comm] using harg)
  constructor
  · linarith [abs_sub_le (quarterCos t) (((1 - t) ^ 2 + (99 / 70 : ℝ) * t * (1 - t)) /
        (1 - (2 - (99 / 70 : ℝ)) * t * (1 - t))) (Real.cos (Real.pi * t / 2)),
      abs_sub_le (((1 - t) ^ 2 + (99 / 70 : ℝ) * t * (1 - t)) /
        (1 - (2 - (99 / 70 : ℝ)) * t * (1 - t))) (1 - x0 ^ 2 / 2 + x0 ^ 4 / 24)
        (Real.cos (Real.pi * t / 2)),
      abs_sub_le (1 - x0 ^ 2 / 2 + x0 ^ 4 / 24) (Real.cos x0) (Real.cos (Real.pi * t / 2))]
  · linarith [abs_sub_le (quarterSin t) (((99 / 70 : ℝ) * t * (1 - t) + t ^ 2) /
        (1 - (2 - (99 / 70 : ℝ)) * t * (1 - t))) (Real.sin (Real.pi * t / 2)),
      abs_sub_le (((99 / 70 : ℝ) * t * (1 - t) + t ^ 2) /
        (1 - (2 - (99 / 70 : ℝ)) * t * (1 - t))) (x0 - x0 ^ 3 / 6 + x0 ^ 5 / 120)
        (Real.sin (Real.pi * t / 2)),
      abs_sub_le (x0 - x0 ^ 3 / 6 + x0 ^ 5 / 120) (Real.sin x0) (Real.sin (Real.pi * t / 2))]

private lemma quarterCos_Sin_sub_trig_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |quarterCos t - Real.cos (Real.pi * t / 2)| ≤ 1 / 60 ∧
      |quarterSin t - Real.sin (Real.pi * t / 2)| ≤ 1 / 60 := by
  rcases le_or_gt t (1 / 2) with hlo | hhi
  · exact quarterCos_Sin_sub_trig_le_of_half ⟨ht.1, hlo⟩
  · have hu : 1 - t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨sub_nonneg.mpr ht.2, by linarith⟩
    have hhalf := quarterCos_Sin_sub_trig_le_of_half hu
    have hc : Real.cos (Real.pi * t / 2) = Real.sin (Real.pi * (1 - t) / 2) := by
      rw [show Real.pi * t / 2 = Real.pi / 2 - Real.pi * (1 - t) / 2 by ring,
        Real.cos_pi_div_two_sub]
    have hs : Real.sin (Real.pi * t / 2) = Real.cos (Real.pi * (1 - t) / 2) := by
      rw [show Real.pi * t / 2 = Real.pi / 2 - Real.pi * (1 - t) / 2 by ring,
        Real.sin_pi_div_two_sub]
    have hc' : |quarterCos t - Real.cos (Real.pi * t / 2)| =
        |quarterSin (1 - t) - Real.sin (Real.pi * (1 - t) / 2)| := by
      rw [hc, quarterSin_eq_quarterCos_one_sub, show 1 - (1 - t) = t by ring]
    have hs' : |quarterSin t - Real.sin (Real.pi * t / 2)| =
        |quarterCos (1 - t) - Real.cos (Real.pi * (1 - t) / 2)| := by
      rw [hs, quarterSin_eq_quarterCos_one_sub]
    exact ⟨hc' ▸ hhalf.2, hs' ▸ hhalf.1⟩

/-- Tight uniform proximity bound `|g₁(φ) - cos(2πφ)| ≤ 1 / 60` and `|g₂(φ) - sin(2πφ)| ≤ 1 / 60`
over `φ ∈ [0, 1]` (Appendix B, Figure 12(b), where maximal difference is `≈ 0.01521`). -/
theorem abs_g_sub_trig_le {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    |g1 φ - Real.cos (2 * Real.pi * φ)| ≤ 1 / 60 ∧
      |g2 φ - Real.sin (2 * Real.pi * φ)| ≤ 1 / 60 := by
  obtain ⟨q, hq⟩ := quarter_of_mem_Icc hφ
  set t := 4 * φ - (q : ℝ)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have harg : 2 * Real.pi * φ = (q : ℝ) * Real.pi / 2 + Real.pi * t / 2 := by dsimp [t]; ring
  have htrig := polar_quadrant_trig q (Real.pi * t / 2)
  have hb := quarterCos_Sin_sub_trig_le ht
  rw [g1_quarter q hq, g2_quarter q hq, harg, htrig.1, htrig.2]
  fin_cases q <;> dsimp only
  · exact hb
  · rw [show -quarterSin t - (-Real.sin (Real.pi * t / 2)) =
      -(quarterSin t - Real.sin (Real.pi * t / 2)) by ring, abs_neg]
    exact ⟨hb.2, hb.1⟩
  · rw [show -quarterCos t - (-Real.cos (Real.pi * t / 2)) =
      -(quarterCos t - Real.cos (Real.pi * t / 2)) by ring, abs_neg,
      show -quarterSin t - (-Real.sin (Real.pi * t / 2)) =
        -(quarterSin t - Real.sin (Real.pi * t / 2)) by ring, abs_neg]
    exact hb
  · rw [show -quarterCos t - (-Real.cos (Real.pi * t / 2)) =
      -(quarterCos t - Real.cos (Real.pi * t / 2)) by ring, abs_neg]
    exact ⟨hb.2, hb.1⟩

/-- Existence of a positive uniform constant `C ≤ 1 / 60` bounding `|g₁(φ) - cos(2πφ)|` and
`|g₂(φ) - sin(2πφ)|` on `[0, 1]` (Appendix B, `C ≈ 0.015`). -/
theorem exists_uniform_bound_g_sub_trig :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 / 60 ∧ ∀ φ ∈ Set.Icc (0 : ℝ) 1,
      |g1 φ - Real.cos (2 * Real.pi * φ)| ≤ C ∧ |g2 φ - Real.sin (2 * Real.pi * φ)| ≤ C :=
  ⟨1 / 60, by norm_num, le_rfl, fun _ hφ ↦ abs_g_sub_trig_le hφ⟩

/-! ### 2. Polar Parameterization, Angular Transfer Map, and Rectangular Subcells -/

/-- Classic polar-to-Cartesian parameterization `\mathring{F}(r, φ) = (r cos φ, r sin φ)`. -/
noncomputable def polarParam (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2]
theorem polarParam_def :
    polarParam = fun p ↦ !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] := by rfl
@[simp, grind =] theorem polarParam_apply (p : ℝ × ℝ) :
    polarParam p = !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] := by rfl

/-- Exact identification of `polarParam (r, φ)` with `polarPoint r φ` from `SectorGeometry`. -/
theorem polarParam_eq_polarPoint (r φ : ℝ) : polarParam (r, φ) = polarPoint r φ := by
  rw [polarParam_apply, polarPoint_def]

/-- Norm identity `‖polarParam (r, φ)‖ = |r|`. -/
theorem norm_polarParam (r φ : ℝ) : ‖polarParam (r, φ)‖ = |r| := by
  rw [polarParam_eq_polarPoint, norm_polarPoint]

/-- Equality of radial components `r = ζ₁` whenever `\mathring{F}(r, φ) = F(ζ₁, ζ₂)` on
`[0, 1]²`. -/
theorem radial_eq_of_polarParam_eq_diskParam {r φ : ℝ} (hr : 0 ≤ r) {ζ : ℝ × ℝ}
    (hζ : ζ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (heq : polarParam (r, φ) = diskParam ζ) :
    r = ζ.1 := by
  have hnorm := congrArg norm heq
  rwa [norm_polarParam, abs_of_nonneg hr, norm_diskParam_eq hζ.1 hζ.2] at hnorm

/-- Strictly monotone angular transfer map `nurbsPolarAngle : ℝ → ℝ` sending `[0, 1]` onto `[0, 2π]`
and `(0, 1)` onto `(0, 2π)` such that `diskParam (r, ζ₂) = polarParam (r, nurbsPolarAngle ζ₂)`. -/
noncomputable def nurbsPolarAngle (ζ₂ : ℝ) : ℝ :=
  if ζ₂ ≤ 1 / 4 then Real.arccos (quarterCos (4 * ζ₂))
  else if ζ₂ ≤ 1 / 2 then Real.pi / 2 + Real.arccos (quarterCos (4 * ζ₂ - 1))
  else if ζ₂ ≤ 3 / 4 then Real.pi + Real.arccos (quarterCos (4 * ζ₂ - 2))
  else 3 * Real.pi / 2 + Real.arccos (quarterCos (4 * ζ₂ - 3))
theorem nurbsPolarAngle_def : nurbsPolarAngle = fun ζ₂ ↦
    if ζ₂ ≤ 1 / 4 then Real.arccos (quarterCos (4 * ζ₂))
    else if ζ₂ ≤ 1 / 2 then Real.pi / 2 + Real.arccos (quarterCos (4 * ζ₂ - 1))
    else if ζ₂ ≤ 3 / 4 then Real.pi + Real.arccos (quarterCos (4 * ζ₂ - 2))
    else 3 * Real.pi / 2 + Real.arccos (quarterCos (4 * ζ₂ - 3)) := by rfl
@[simp, grind =] theorem nurbsPolarAngle_apply (ζ₂ : ℝ) : nurbsPolarAngle ζ₂ =
    if ζ₂ ≤ 1 / 4 then Real.arccos (quarterCos (4 * ζ₂))
    else if ζ₂ ≤ 1 / 2 then Real.pi / 2 + Real.arccos (quarterCos (4 * ζ₂ - 1))
    else if ζ₂ ≤ 3 / 4 then Real.pi + Real.arccos (quarterCos (4 * ζ₂ - 2))
    else 3 * Real.pi / 2 + Real.arccos (quarterCos (4 * ζ₂ - 3)) := by rfl

/-- Quarter-wise representation of `nurbsPolarAngle` on `[q / 4, (q + 1) / 4]` (`q : Fin 4`). -/
theorem nurbsPolarAngle_quarter (q : Fin 4) {ζ₂ : ℝ}
    (hζ₂ : ζ₂ ∈ Set.Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4)) :
    nurbsPolarAngle ζ₂ = (q : ℝ) * Real.pi / 2 + Real.arccos (quarterCos (4 * ζ₂ - (q : ℝ))) := by
  rw [nurbsPolarAngle_apply]
  fin_cases q <;> dsimp only at hζ₂ ⊢
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hζ₂.2]) h]
    ring_nf
  · rcases eq_or_lt_of_le hζ₂.1 with rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h]
      norm_num [quarterCos_one, Real.arccos_zero, quarterCos_zero, Real.arccos_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith)),
        ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hζ₂.2]) h]
      ring_nf
  · rcases eq_or_lt_of_le hζ₂.1 with rfl | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
        ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h]
      norm_num [quarterCos_one, Real.arccos_zero, quarterCos_zero, Real.arccos_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith)),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith)),
        ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hζ₂.2]) h]
      ring_nf
  · rcases eq_or_lt_of_le hζ₂.1 with rfl | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
        ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h]
      norm_num [quarterCos_one, Real.arccos_zero, quarterCos_zero, Real.arccos_one]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith)),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith)),
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith))]
      ring_nf

/-- Endpoint evaluation `nurbsPolarAngle 0 = 0`. -/
theorem nurbsPolarAngle_zero : nurbsPolarAngle 0 = 0 := by
  simp [Real.arccos_one]

/-- Endpoint evaluation `nurbsPolarAngle 1 = 2π`. -/
theorem nurbsPolarAngle_one : nurbsPolarAngle 1 = 2 * Real.pi := by
  rw [nurbsPolarAngle_apply]
  norm_num [quarterCos_apply, Real.arccos_zero]
  ring

private lemma quarterCos_mem_Icc_neg_one_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    quarterCos t ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [quarterCos_nonneg_of_mem_Icc ht], quarterCos_le_one t⟩

/-- Strict monotonicity of `nurbsPolarAngle` on `[0, 1]`. -/
theorem strictMonoOn_nurbsPolarAngle : StrictMonoOn nurbsPolarAngle (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  obtain ⟨qx, hqx⟩ := quarter_of_mem_Icc hx
  obtain ⟨qy, hqy⟩ := quarter_of_mem_Icc hy
  rw [nurbsPolarAngle_quarter qx hqx, nurbsPolarAngle_quarter qy hqy]
  have htx : 4 * x - (qx : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hqx.1], by linarith [hqx.2]⟩
  have hty : 4 * y - (qy : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hqy.1], by linarith [hqy.2]⟩
  have hq_nat : qx.1 ≤ qy.1 := by
    have hlt_nat : qx.1 < qy.1 + 1 := by
      exact_mod_cast (by linarith [hqx.1, hqy.2] : (qx : ℝ) < (qy : ℝ) + 1)
    omega
  rcases eq_or_lt_of_le hq_nat with hqeq | hqlt
  · have hqf : qx = qy := Fin.ext hqeq
    subst hqf
    have hlt_c := strictAntitoneOn_quarterCos htx hty (by linarith)
    have hlt_a := Real.strictAntiOn_arccos (quarterCos_mem_Icc_neg_one_one hty)
      (quarterCos_mem_Icc_neg_one_one htx) hlt_c
    linarith
  · have hle1 : Real.arccos (quarterCos (4 * x - (qx : ℝ))) ≤ Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_le_arccos (quarterCos_nonneg_of_mem_Icc htx)
    have hge0 : 0 ≤ Real.arccos (quarterCos (4 * y - (qy : ℝ))) := Real.arccos_nonneg _
    rcases Nat.eq_or_lt_of_le hqlt with hq_adj | hq_far
    · have hq1 : (qy : ℝ) = (qx : ℝ) + 1 := by exact_mod_cast hq_adj.symm
      rcases lt_or_eq_of_le hqx.2 with hx_lt | hx_eq
      · have hlt_c := strictAntitoneOn_quarterCos htx ⟨zero_le_one, le_rfl⟩ (by linarith)
        have hlt_a : Real.arccos (quarterCos (4 * x - (qx : ℝ))) < Real.pi / 2 := by
          rw [← Real.arccos_zero, ← quarterCos_one]
          exact Real.strictAntiOn_arccos (quarterCos_mem_Icc_neg_one_one ⟨zero_le_one, le_rfl⟩)
            (quarterCos_mem_Icc_neg_one_one htx) hlt_c
        nlinarith [Real.pi_pos]
      · have hy_gt : (qy : ℝ) / 4 < y := by linarith
        have hlt_c := strictAntitoneOn_quarterCos ⟨le_rfl, zero_le_one⟩ hty (by linarith)
        have hpos_a : 0 < Real.arccos (quarterCos (4 * y - (qy : ℝ))) := by
          rw [← Real.arccos_one, ← quarterCos_zero]
          exact Real.strictAntiOn_arccos (quarterCos_mem_Icc_neg_one_one hty)
            (quarterCos_mem_Icc_neg_one_one ⟨le_rfl, zero_le_one⟩) hlt_c
        nlinarith [Real.pi_pos]
    · have hq2 : (qx : ℝ) + 2 ≤ (qy : ℝ) := by exact_mod_cast hq_far
      nlinarith [Real.pi_pos]

/-- Range containment `nurbsPolarAngle ζ₂ ∈ [0, 2π]` for `ζ₂ ∈ [0, 1]`. -/
theorem nurbsPolarAngle_mem_Icc {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Set.Icc (0 : ℝ) 1) :
    nurbsPolarAngle ζ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
  ⟨nurbsPolarAngle_zero ▸ strictMonoOn_nurbsPolarAngle.monotoneOn ⟨le_rfl, zero_le_one⟩ hζ₂ hζ₂.1,
    nurbsPolarAngle_one ▸ strictMonoOn_nurbsPolarAngle.monotoneOn hζ₂ ⟨zero_le_one, le_rfl⟩ hζ₂.2⟩

/-- Range containment `nurbsPolarAngle ζ₂ ∈ (0, 2π)` for `ζ₂ ∈ (0, 1)`. -/
theorem nurbsPolarAngle_mem_Ioo {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Set.Ioo (0 : ℝ) 1) :
    nurbsPolarAngle ζ₂ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
  ⟨nurbsPolarAngle_zero ▸ strictMonoOn_nurbsPolarAngle ⟨le_rfl, zero_le_one⟩
      (Set.Ioo_subset_Icc_self hζ₂) hζ₂.1,
    nurbsPolarAngle_one ▸ strictMonoOn_nurbsPolarAngle (Set.Ioo_subset_Icc_self hζ₂)
      ⟨zero_le_one, le_rfl⟩ hζ₂.2⟩

/-- Cosine and sine identities `cos (nurbsPolarAngle ζ₂) = g₁(ζ₂)` and
`sin (nurbsPolarAngle ζ₂) = g₂(ζ₂)` on `[0, 1]`. -/
theorem cos_sin_nurbsPolarAngle {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Set.Icc (0 : ℝ) 1) :
    Real.cos (nurbsPolarAngle ζ₂) = g1 ζ₂ ∧ Real.sin (nurbsPolarAngle ζ₂) = g2 ζ₂ := by
  obtain ⟨q, hq⟩ := quarter_of_mem_Icc hζ₂
  set t := 4 * ζ₂ - (q : ℝ)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hqcm := quarterCos_mem_Icc_neg_one_one ht
  have hcos : Real.cos (Real.arccos (quarterCos t)) = quarterCos t :=
    Real.cos_arccos hqcm.1 hqcm.2
  have hsin : Real.sin (Real.arccos (quarterCos t)) = quarterSin t := by
    rw [Real.sin_arccos, show 1 - quarterCos t ^ 2 = quarterSin t ^ 2 by
      linarith [quarterCos_sq_add_quarterSin_sq t],
      Real.sqrt_sq (quarterSin_nonneg_of_mem_Icc ht)]
  have htrig := polar_quadrant_trig q (Real.arccos (quarterCos t))
  rw [nurbsPolarAngle_quarter q hq, g1_quarter q hq, g2_quarter q hq]
  dsimp only [t] at htrig hcos hsin ⊢
  rw [hcos, hsin] at htrig
  fin_cases q <;> exact htrig

/-- Pointwise coincidence `polarParam (ζ.1, nurbsPolarAngle ζ.2) = diskParam ζ` on `[0, 1]²`. -/
theorem polarParam_nurbsPolarAngle {ζ : ℝ × ℝ} (hζ : ζ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    polarParam (ζ.1, nurbsPolarAngle ζ.2) = diskParam ζ := by
  have hcs := cos_sin_nurbsPolarAngle hζ.2
  rw [diskParam_eq_radial_mul_g hζ, polarParam_apply, hcs.1, hcs.2]
  ext k; fin_cases k <;> rfl

/-- Surjectivity of `nurbsPolarAngle` from `[0, 1]` onto `[0, 2π]`. -/
theorem surjOn_nurbsPolarAngle : Set.SurjOn nurbsPolarAngle (Set.Icc (0 : ℝ) 1)
    (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  intro φ hφ
  have hq : ∃ q : Fin 4, φ ∈ Set.Icc ((q : ℝ) * Real.pi / 2) (((q : ℝ) + 1) * Real.pi / 2) := by
    by_cases h1 : φ ≤ Real.pi / 2
    · exact ⟨0, by simpa using hφ.1, by simpa using h1⟩
    · by_cases h2 : φ ≤ Real.pi
      · exact ⟨1, by norm_num; linarith, by norm_num; linarith⟩
      · by_cases h3 : φ ≤ 3 * Real.pi / 2
        · exact ⟨2, by norm_num; linarith, by norm_num; linarith⟩
        · exact ⟨3, by norm_num; linarith, by norm_num; linarith [hφ.2]⟩
  obtain ⟨q, hqp⟩ := hq
  set α := φ - (q : ℝ) * Real.pi / 2
  have hα : α ∈ Set.Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨by dsimp only [α]; linarith [hqp.1], by dsimp only [α]; linarith [hqp.2]⟩
  have hc0 : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
  have hs0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc ⟨hα.1, by linarith [hα.2, Real.pi_pos]⟩
  set t := quarterInv (Real.cos α) (Real.sin α)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    rcases eq_or_lt_of_le hc0 with hc_eq | hc_pos
    · have ha_eq : α = Real.pi / 2 := by
        have h := congrArg Real.arccos hc_eq.symm
        rwa [Real.arccos_cos hα.1 (by linarith [hα.2, Real.pi_pos]), Real.arccos_zero] at h
      rw [show t = 1 by
        rw [show t = quarterInv (Real.cos (Real.pi / 2)) (Real.sin (Real.pi / 2)) by
          simp [t, ha_eq]]
        rw [Real.cos_pi_div_two, Real.sin_pi_div_two, quarterInv_apply]
        have : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [this]; ring]
      exact ⟨zero_le_one, le_rfl⟩
    · exact Set.Ico_subset_Icc_self (quarterInv_mem_Ico hc_pos hs0 (Real.sin_le_one α))
  set ζ₂ := ((q : ℝ) + t) / 4
  have hζ₂q : ζ₂ ∈ Set.Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4) :=
    ⟨by dsimp only [ζ₂]; linarith [ht.1], by dsimp only [ζ₂]; linarith [ht.2]⟩
  have hζ₂ : ζ₂ ∈ Set.Icc (0 : ℝ) 1 := by
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q.1
    have hq1 : (q : ℝ) + 1 ≤ 4 := by exact_mod_cast q.2
    exact ⟨by dsimp only [ζ₂]; linarith [ht.1], by linarith [hζ₂q.2]⟩
  refine ⟨ζ₂, hζ₂, ?_⟩
  rw [nurbsPolarAngle_quarter q hζ₂q, show 4 * ζ₂ - (q : ℝ) = t by dsimp only [ζ₂]; ring,
    quarterCos_quarterInv hc0 hs0 (Real.cos_sq_add_sin_sq α),
    Real.arccos_cos hα.1 (by linarith [hα.2, Real.pi_pos])]
  dsimp only [α]
  ring

/-- General polar-element correspondence `F(Q) = \mathring{F}(\mathring{Q})` for any rectangular
subcell `Q = (r₀, r₁) × (ζ₂₀, ζ₂₁)` with `0 ≤ r₀`, `r₁ ≤ 1`, and `ζ₂₀, ζ₂₁ ∈ [0, 1]`. -/
theorem diskParam_image_rect_eq_polar {r₀ r₁ ζ₂₀ ζ₂₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : r₁ ≤ 1)
    (hz₀ : ζ₂₀ ∈ Set.Icc (0 : ℝ) 1) (hz₁ : ζ₂₁ ∈ Set.Icc (0 : ℝ) 1) :
    let φ₀ := nurbsPolarAngle ζ₂₀
    let φ₁ := nurbsPolarAngle ζ₂₁
    diskParam '' (Set.Ioo r₀ r₁ ×ˢ Set.Ioo ζ₂₀ ζ₂₁) =
      polarParam '' (Set.Ioo r₀ r₁ ×ˢ Set.Ioo φ₀ φ₁) := by
  intro φ₀ φ₁
  rcases le_or_gt ζ₂₁ ζ₂₀ with hle | hlt
  · have he1 : Set.Ioo ζ₂₀ ζ₂₁ = ∅ := Set.Ioo_eq_empty (not_lt.mpr hle)
    have hφle : φ₁ ≤ φ₀ := by
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact le_rfl
      · exact (strictMonoOn_nurbsPolarAngle hz₁ hz₀ hlt').le
    have he2 : Set.Ioo φ₀ φ₁ = ∅ := Set.Ioo_eq_empty (not_lt.mpr hφle)
    simp only [he1, he2, Set.prod_empty, Set.image_empty]
  · ext x; constructor
    · rintro ⟨⟨r, ζ₂⟩, ⟨hr, hζ₂⟩, rfl⟩
      have hζ₂_Icc : ζ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hz₀.1.trans hζ₂.1.le, hζ₂.2.le.trans hz₁.2⟩
      have hr_Icc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr₀.trans hr.1.le, hr.2.le.trans hr₁⟩
      refine ⟨(r, nurbsPolarAngle ζ₂), ⟨hr,
        strictMonoOn_nurbsPolarAngle hz₀ hζ₂_Icc hζ₂.1,
        strictMonoOn_nurbsPolarAngle hζ₂_Icc hz₁ hζ₂.2⟩, ?_⟩
      exact polarParam_nurbsPolarAngle (ζ := (r, ζ₂)) ⟨hr_Icc, hζ₂_Icc⟩
    · rintro ⟨⟨r, φ⟩, ⟨hr, hφ⟩, rfl⟩
      have hφ_Icc : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        ⟨(nurbsPolarAngle_mem_Icc hz₀).1.trans hφ.1.le,
          hφ.2.le.trans (nurbsPolarAngle_mem_Icc hz₁).2⟩
      obtain ⟨ζ₂, hζ₂, hζ₂_eq⟩ := surjOn_nurbsPolarAngle hφ_Icc
      have hζ₂_mem : ζ₂ ∈ Set.Ioo ζ₂₀ ζ₂₁ := by
        constructor <;> by_contra hnot <;> push Not at hnot
        · have hle := strictMonoOn_nurbsPolarAngle.monotoneOn hζ₂ hz₀ hnot
          linarith [hφ.1]
        · have hle := strictMonoOn_nurbsPolarAngle.monotoneOn hz₁ hζ₂ hnot
          linarith [hφ.2]
      have hr_Icc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr₀.trans hr.1.le, hr.2.le.trans hr₁⟩
      exact ⟨(r, ζ₂), ⟨hr, hζ₂_mem⟩,
        (polarParam_nurbsPolarAngle (ζ := (r, ζ₂)) ⟨hr_Icc, hζ₂⟩).symm.trans (by rw [hζ₂_eq])⟩

end Papers.arxiv_2402_16589

end

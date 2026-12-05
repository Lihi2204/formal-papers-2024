module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_01586.BarycenterConstrained

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Three-Gaussian 3D Euclidean and Cylindrical Surface Benchmarks

Formalizes the three-Gaussian 3D Euclidean and cylindrical surface benchmark configurations from
`arXiv:2404.01586v1`, Sections 4.1 and 4.3, including the whole-space displacement-interpolation
continuity equation and bounded-cube `[0, 1]^3` total-mass incompatibility results. All
declarations depend only on standard Lean axioms.

## Main declarations

* `gaussian3DCenter`, `gaussian3DBarycenter_is_barycenter_center`, `gaussian3DInit`,
  `gaussian3DBarycenter`: 3D initial Gaussian densities `(4.1a)`–`(4.1c)` and target `(4.2)`.
* `gaussian3DDispDensity`, `gaussian3DDispFlux`, `gaussian3DDisp_continuity_eq`: whole-space
  displacement interpolation solving `∂_t ρ_i + ∇ · m_i = 0` on `ℝ × ℝ^3`.
* `integral_gaussian3DInit_lt_barycenter`, `integral_gaussian3DInit_zero_lt_barycenter`,
  `not_exists_zero_reaction_neumann_curve_gaussian3D`,
  `not_exists_mfcBarycenterCurveBox_gaussian3D`: bounded-cube mass gap on `[0, 1]^3` precluding
  any `C¹` Neumann or `IsMFCBarycenterCurveBox` trajectory between `(4.1)` and `(4.2)`.
* `cylinderSurface3D`, `cylinderSurface3D_eq_param`, `cylinderGaussianInit`,
  `cylinderGaussianInit_mem_densityCone`: cylindrical surface `C × [-1, 1]` and initial densities
  `(4.3a)`–`(4.3c)`.

## Source correspondence

* `arXiv:2404.01586v1`, Sections 4.1 and 4.3 (`(4.1)`–`(4.3)`): `gaussian3DCenter`,
  `gaussian3DInit`, `gaussian3DBarycenter`, `gaussian3DDispDensity`, `gaussian3DDispFlux`,
  `cylinderSurface3D`, `cylinderGaussianInit`.

## Formalization Notes

* `arXiv:2404.01586v1`, Section 4.1, eqs. `(4.1a)`–`(4.1c)` and `(4.2)`: Equation `(4.1c)` labels
  the third initial Gaussian as `\rho_2` rather than `\rho_3`. Furthermore, on whole space
  `\mathbb{R}^3`, displacement interpolation transports the three unnormalized Gaussians `(4.1)`
  with equal total masses `(\pi / 50)^{3/2}` to `(4.2)` (`gaussian3DDisp_continuity_eq`), whereas
  restricting the unnormalized formulas verbatim to the bounded cube `\Omega = [0, 1]^3` with
  homogeneous Neumann boundary conditions (`\boldsymbol{m}_i \cdot \boldsymbol{\nu} = 0`) and zero
  reaction (`\alpha = 0`) yields `\int_{[0,1]^3} \rho_i^0 < \int_{[0,1]^3} \rho_T`
  (`integral_gaussian3DInit_lt_barycenter`, `integral_gaussian3DInit_zero_lt_barycenter`), so no
  `C¹` zero-reaction Neumann trajectory (`not_exists_zero_reaction_neumann_curve_gaussian3D`) and
  no `IsMFCBarycenterCurveBox` trajectory (`not_exists_mfcBarycenterCurveBox_gaussian3D`) on
  `[0, 1]^3` connects `(4.1)` to `(4.2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped InnerProductSpace Topology

/-- Centers `c₁ = (0.8, 0.5, 0.5)`, `c₂ = (0.35, 0.5 + 0.15√3, 0.5)`,
`c₃ = (0.35, 0.5 - 0.15√3, 0.5)` of the three 3D Gaussians in Section 4.1 (`(4.1a)`–`(4.1c)`). -/
def gaussian3DCenter : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | ⟨0, _⟩ => WithLp.toLp 2 ![4 / 5, 1 / 2, 1 / 2]
  | ⟨1, _⟩ => WithLp.toLp 2 ![7 / 20, 1 / 2 + (3 / 20) * Real.sqrt 3, 1 / 2]
  | ⟨2, _⟩ => WithLp.toLp 2 ![7 / 20, 1 / 2 - (3 / 20) * Real.sqrt 3, 1 / 2]

/-- The Euclidean barycenter `(1/3)(c₁ + c₂ + c₃)` of the three Gaussian centers in Section 4.1
is `(0.5, 0.5, 0.5)`. -/
theorem gaussian3DBarycenter_is_barycenter_center :
    (1 / (3 : ℝ)) • ∑ i : Fin 3, gaussian3DCenter i = WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2] := by
  ext j; fin_cases j <;> simp [Fin.sum_univ_three, gaussian3DCenter] <;> ring

/-- Three initial unnormalized 3D Gaussian densities `(4.1a)`–`(4.1c)` on `unitCube3D`. -/
def gaussian3DInit (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-50 * ‖x - gaussian3DCenter i‖ ^ 2)

/-- Target unnormalized 3D Gaussian Wasserstein barycenter `(4.2)` centered at `(0.5, 0.5, 0.5)`. -/
def gaussian3DBarycenter (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-50 * ‖x - WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]‖ ^ 2)

/-- Whole-space displacement-interpolation density connecting `gaussian3DInit i` at `t = 0` to
`gaussian3DBarycenter` at `t = 1`. -/
def gaussian3DDispDensity (i : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.exp (-50 * ‖x - ((1 - t) • gaussian3DCenter i +
    t • WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2])‖ ^ 2)

/-- Associated constant-velocity displacement flux `ρ_i(t, x) • (c_bar - c_i)`. -/
def gaussian3DDispFlux (i : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  gaussian3DDispDensity i t x • (WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2] - gaussian3DCenter i)

/-- The displacement interpolation `(gaussian3DDispDensity, gaussian3DDispFlux)` satisfies the
zero-reaction continuity equation `∂_t ρ_i + ∇ · m_i = 0` everywhere on `ℝ × ℝ^3`, with initial
values `gaussian3DInit i` and common terminal value `gaussian3DBarycenter`. -/
theorem gaussian3DDisp_continuity_eq :
    (∀ i : Fin 3, ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3),
      deriv (fun τ ↦ gaussian3DDispDensity i τ x) t + euclidDiv (gaussian3DDispFlux i t) x = 0) ∧
    (∀ i : Fin 3, ∀ x : EuclideanSpace ℝ (Fin 3),
      gaussian3DDispDensity i 0 x = gaussian3DInit i x ∧
      gaussian3DDispDensity i 1 x = gaussian3DBarycenter x) := by
  refine ⟨fun i t x ↦ ?_, fun i x ↦ ⟨by simp [gaussian3DDispDensity, gaussian3DInit],
    by simp [gaussian3DDispDensity, gaussian3DBarycenter]⟩⟩
  let v := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2] - gaussian3DCenter i
  let c (τ : ℝ) := (1 - τ) • gaussian3DCenter i + τ • WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]
  have hc_d (τ : ℝ) : HasDerivAt (fun s ↦ x - c s) (-v) τ := by
    have hpt : (fun s : ℝ ↦ x - c s) = fun s ↦ (x - gaussian3DCenter i) + s • (-v) := by
      ext s j
      simp only [c, v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul]; ring
    rw [hpt]
    simpa using ((hasDerivAt_id τ).smul_const (-v)).const_add (x - gaussian3DCenter i)
  have hdt : deriv (fun τ ↦ gaussian3DDispDensity i τ x) t =
      gaussian3DDispDensity i t x * (-50 * (2 * ⟪x - c t, -v⟫_ℝ)) := by
    have hd := (((hc_d t).norm_sq).const_mul (-50 : ℝ)).exp
    exact hd.deriv
  have hgrad : euclidGrad (gaussian3DDispDensity i t) x =
      (gaussian3DDispDensity i t x * (-100 : ℝ)) • (x - c t) := by
    ext j
    rw [euclidGrad_apply, PiLp.smul_apply, smul_eq_mul]
    have hnorm := ((hasFDerivAt_id x).sub_const (c t)).norm_sq
    have hf := ((hnorm.const_mul (-50 : ℝ)).exp).fderiv
    have happ := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single j 1)) hf
    simp only [smul_apply, id_eq, two_smul, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', coe_innerSL_apply,
      smul_eq_mul, EuclideanSpace.inner_single_right, conj_trivial] at happ
    rw [show (gaussian3DDispDensity i t) = fun y ↦ Real.exp (-50 * ‖y - c t‖ ^ 2) from rfl]
    rw [happ]; ring
  have hdiv : euclidDiv (gaussian3DDispFlux i t) x =
      ⟪v, euclidGrad (gaussian3DDispDensity i t) x⟫_ℝ := by
    have hcd : ContDiff ℝ 1 (gaussian3DDispDensity i t) := by
      have hsub : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - c t‖ ^ 2) :=
        (contDiff_id.sub contDiff_const).norm_sq ℝ
      exact (contDiff_const.mul hsub).exp
    have heq : gaussian3DDispFlux i t = fun y ↦ gaussian3DDispDensity i t y • v := rfl
    rw [heq, euclidDiv_smul (hcd.differentiable one_ne_zero x) (differentiableAt_const v),
      euclidDiv_const, mul_zero, zero_add]
  rw [hdt, hdiv, hgrad, real_inner_smul_right, inner_neg_right, real_inner_comm v (x - c t)]
  ring

private lemma integral_Icc_unit_exp_neg_sq_lt {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hne : c ≠ 1 / 2) :
    ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-50 * (x - c) ^ 2) <
      ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-50 * (x - 1 / 2) ^ 2) := by
  have hgt : ∀ c' : ℝ, 1 / 2 < c' → c' ≤ 1 →
      ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-50 * (x - c') ^ 2) <
        ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-50 * (x - 1 / 2) ^ 2) := by
    intro c' hc'_low hc'_hi
    let g (y : ℝ) : ℝ := Real.exp (-50 * y ^ 2)
    have hg_cont : Continuous g := by fun_prop
    have hg_even (y : ℝ) : g (-y) = g y := by simp [g]
    have hshift (a : ℝ) : (∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-50 * (x - a) ^ 2)) =
        ∫ y in (-a)..(1 - a), g y := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
      have hs := intervalIntegral.integral_comp_sub_right g a (a := (0 : ℝ)) (b := 1)
      simpa [g] using hs
    rw [hshift c', hshift (1 / 2)]
    have hL : ∫ y in (-c')..(1 - c'), g y =
        (∫ y in (-c')..(-(1 / 2 : ℝ)), g y) + ∫ y in (-(1 / 2 : ℝ))..(1 - c'), g y :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)).symm
    have hR : ∫ y in (-(1 / 2 : ℝ))..(1 - 1 / 2), g y =
        (∫ y in (-(1 / 2 : ℝ))..(1 - c'), g y) + ∫ y in (1 - c')..(1 / 2), g y := by
      have h := (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (1 - c'))
        (hg_cont.intervalIntegrable (μ := volume) (1 - c') (1 / 2 : ℝ))).symm
      rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
    have href : (∫ y in (-c')..(-(1 / 2 : ℝ)), g y) = ∫ y in (1 / 2 : ℝ)..c', g y := by
      have h := intervalIntegral.integral_comp_neg g (a := (1 / 2 : ℝ)) (b := c')
      simp_rw [hg_even] at h
      exact h.symm
    have htr1 : (∫ y in (1 / 2 : ℝ)..c', g y) =
        ∫ u in (0 : ℝ)..(c' - 1 / 2), g (1 / 2 + u) := by
      have h := intervalIntegral.integral_comp_add_left g (1 / 2 : ℝ) (a := (0 : ℝ))
        (b := c' - 1 / 2)
      rw [add_zero, show (1 / 2 : ℝ) + (c' - 1 / 2) = c' by ring] at h
      exact h.symm
    have htr2 : (∫ y in (1 - c')..(1 / 2 : ℝ), g y) =
        ∫ u in (0 : ℝ)..(c' - 1 / 2), g ((1 - c') + u) := by
      have h := intervalIntegral.integral_comp_add_left g (1 - c') (a := (0 : ℝ))
        (b := c' - 1 / 2)
      rw [add_zero, show (1 - c') + (c' - 1 / 2) = (1 / 2 : ℝ) by ring] at h
      exact h.symm
    rw [hL, hR, href, htr1, htr2]
    suffices hlt : (∫ u in (0 : ℝ)..(c' - 1 / 2), g (1 / 2 + u)) <
        ∫ u in (0 : ℝ)..(c' - 1 / 2), g ((1 - c') + u) by linarith
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (sub_pos.mpr hc'_low) (hg_cont.comp (continuous_const.add continuous_id)).continuousOn
      (hg_cont.comp (continuous_const.add continuous_id)).continuousOn (fun u hu ↦ ?_)
      ⟨0, Set.left_mem_Icc.mpr (sub_pos.mpr hc'_low).le, ?_⟩
    · have hu_nn : 0 ≤ u := hu.1.le
      have h1 : 0 ≤ (1 - c') + u := by linarith
      have h2 : (1 - c') + u < 1 / 2 + u := by linarith
      have hsq : ((1 - c') + u) ^ 2 ≤ (1 / 2 + u) ^ 2 := by nlinarith
      exact Real.exp_le_exp.mpr (by linarith)
    · have h1 : 0 ≤ 1 - c' := by linarith
      have h2 : 1 - c' < 1 / 2 := by linarith
      have hsq : (1 - c') ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
      exact Real.exp_lt_exp.mpr (by simp only [add_zero]; linarith)
  rcases lt_trichotomy c (1 / 2) with hlt | heq | hgt_c
  · have href : (∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-50 * (x - c) ^ 2)) =
        ∫ x in Set.Icc (0 : ℝ) 1, Real.exp (-50 * (x - (1 - c)) ^ 2) := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_of_le zero_le_one]
      have h := intervalIntegral.integral_comp_sub_left
        (fun y ↦ Real.exp (-50 * (y - c) ^ 2)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      have heq_f : (fun y : ℝ ↦ Real.exp (-50 * (1 - y - c) ^ 2)) =
          fun y : ℝ ↦ Real.exp (-50 * (y - (1 - c)) ^ 2) := by
        ext y; congr 1; ring
      rw [heq_f] at h; simpa using h.symm
    rw [href]; exact hgt (1 - c) (by linarith) (by linarith)
  · exact absurd heq hne
  · exact hgt c hgt_c hc1

private lemma integral_unitCube3D_gaussian_prod (c : EuclideanSpace ℝ (Fin 3)) :
    (∫ x in unitCube3D, Real.exp (-50 * ‖x - c‖ ^ 2)) =
      ∏ j : Fin 3, ∫ s in Set.Icc (0 : ℝ) 1, Real.exp (-50 * (s - c j) ^ 2) := by
  let eemb := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  have hvol := PiLp.volume_preserving_toLp (Fin 3)
  have hpre : (@WithLp.toLp 2 (Fin 3 → ℝ)) ⁻¹' unitCube3D = Set.Icc (0 : Fin 3 → ℝ) 1 := by
    ext y; rw [unitCube3D_def]
    simp [mem_boxDomain_iff, Set.mem_Icc, Pi.le_def, forall_and]
  rw [← hvol.setIntegral_preimage_emb eemb, hpre]
  have hnorm (y : Fin 3 → ℝ) :
      Real.exp (-50 * ‖WithLp.toLp 2 y - c‖ ^ 2) =
        ∏ j : Fin 3, Real.exp (-50 * (y j - c j) ^ 2) := by
    have hsq : ‖WithLp.toLp 2 y - c‖ ^ 2 = ∑ j : Fin 3, (y j - c j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, Finset.mul_sum, Real.exp_sum]
  simp_rw [hnorm,
    ← integral_indicator (measurableSet_Icc : MeasurableSet (Set.Icc (0 : Fin 3 → ℝ) 1))]
  have hind (y : Fin 3 → ℝ) :
      (Set.Icc (0 : Fin 3 → ℝ) 1).indicator
          (fun z ↦ ∏ j : Fin 3, Real.exp (-50 * (z j - c j) ^ 2)) y =
        ∏ j : Fin 3,
          (Set.Icc (0 : ℝ) 1).indicator (fun s ↦ Real.exp (-50 * (s - c j) ^ 2)) (y j) := by
    by_cases hy : y ∈ Set.Icc (0 : Fin 3 → ℝ) 1
    · rw [Set.indicator_of_mem hy]
      exact Finset.prod_congr rfl fun j _ ↦
        (Set.indicator_of_mem (show y j ∈ Set.Icc (0 : ℝ) 1 from ⟨hy.1 j, hy.2 j⟩)
          (fun s ↦ Real.exp (-50 * (s - c j) ^ 2))).symm
    · rw [Set.indicator_of_notMem hy]
      have hnot : ∃ j : Fin 3, y j ∉ Set.Icc (0 : ℝ) 1 := by
        by_contra hall; push Not at hall
        exact hy ⟨fun j ↦ (hall j).1, fun j ↦ (hall j).2⟩
      rcases hnot with ⟨j₀, hj₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)).symm
  simp_rw [hind, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun j _ ↦ integral_indicator measurableSet_Icc

/-- On the bounded unit cube `[0, 1]^3`, every one of the three initial Gaussians `(4.1a)`–`(4.1c)`
has strictly smaller total mass than the centered target Gaussian `(4.2)`. -/
theorem integral_gaussian3DInit_lt_barycenter (i : Fin 3) :
    ∫ x in unitCube3D, gaussian3DInit i x < ∫ x in unitCube3D, gaussian3DBarycenter x := by
  simp only [gaussian3DInit, gaussian3DBarycenter, integral_unitCube3D_gaussian_prod]
  let f (a : ℝ) : ℝ := ∫ s in Set.Icc (0 : ℝ) 1, Real.exp (-50 * (s - a) ^ 2)
  have hf_pos (a : ℝ) : 0 < f a := by
    dsimp only [f]
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_pos zero_lt_one (by fun_prop)
      (fun x _ ↦ (Real.exp_pos _).le) ⟨0, Set.left_mem_Icc.mpr zero_le_one, Real.exp_pos _⟩
  have hf_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : f a ≤ f (1 / 2) := by
    by_cases heq : a = 1 / 2
    · rw [heq]
    · exact (integral_Icc_unit_exp_neg_sq_lt ha0 ha1 heq).le
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  fin_cases i
  · simp only [Fin.prod_univ_three, gaussian3DCenter, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    have h0 : f (4 / 5) < f (1 / 2) :=
      integral_Icc_unit_exp_neg_sq_lt (by norm_num) (by norm_num) (by norm_num)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h0 (hf_pos (1 / 2))) (hf_pos (1 / 2))
  · simp only [Fin.prod_univ_three, gaussian3DCenter, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    have h0 : f (7 / 20) < f (1 / 2) :=
      integral_Icc_unit_exp_neg_sq_lt (by norm_num) (by norm_num) (by norm_num)
    have h1 : f (1 / 2 + 3 / 20 * Real.sqrt 3) ≤ f (1 / 2) :=
      hf_le _ (by linarith) (by linarith)
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul h0 h1 (hf_pos _) (hf_pos (1 / 2)).le) (hf_pos (1 / 2))
  · simp only [Fin.prod_univ_three, gaussian3DCenter, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    have h0 : f (7 / 20) < f (1 / 2) :=
      integral_Icc_unit_exp_neg_sq_lt (by norm_num) (by norm_num) (by norm_num)
    have h1 : f (1 / 2 - 3 / 20 * Real.sqrt 3) ≤ f (1 / 2) :=
      hf_le _ (by linarith) (by linarith)
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul h0 h1 (hf_pos _) (hf_pos (1 / 2)).le) (hf_pos (1 / 2))

/-- On `unitCube3D`, the first unnormalized Gaussian `(4.1a)` has strictly smaller total mass than
`(4.2)`. -/
theorem integral_gaussian3DInit_zero_lt_barycenter :
    ∫ x in unitCube3D, gaussian3DInit 0 x < ∫ x in unitCube3D, gaussian3DBarycenter x :=
  integral_gaussian3DInit_lt_barycenter 0

/-- **Zero-Reaction Bounded-Cube Incompatibility (`(4.1a)`–`(4.2)`)**: no `C¹` zero-reaction
continuity trajectory on `[0, 1] × unitCube3D` with homogeneous Neumann boundary conditions can
transport `gaussian3DInit 0` to `gaussian3DBarycenter`. -/
theorem not_exists_zero_reaction_neumann_curve_gaussian3D :
    ¬ ∃ (ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
        (m : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ 1 (Function.uncurry ρ) ∧ ContDiff ℝ 1 (Function.uncurry m) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsHomogeneousNeumannBox 0 1 (m t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ unitCube3D,
        deriv (fun τ ↦ ρ τ x) t + euclidDiv (m t) x = 0) ∧
      (∀ x ∈ unitCube3D, ρ 0 x = gaussian3DInit 0 x ∧ ρ 1 x = gaussian3DBarycenter x) := by
  rintro ⟨ρ, m, hρ, hm, hbc, hpde, hend⟩
  have hibp := spacetimeBoxIntegral_ibp (T := 1) (a := 0) (b := 1) (φ := fun _ _ ↦ (1 : ℝ))
    zero_le_one (fun _ ↦ zero_le_one) hρ hm contDiff_const hbc
  simp only [deriv_const, mul_zero, euclidGrad_const, inner_zero_right, mul_one,
    spacetimeBoxIntegral_def, sliceBoxPairing_def, integral_zero, sub_zero] at hibp
  have hbulk : (∫ t in Set.Icc (0 : ℝ) 1, ∫ x in boxDomain 0 1,
      (deriv (fun τ ↦ ρ τ x) t + euclidDiv (m t) x)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hpde t ht x (unitCube3D_def ▸ hx)
  have h0 : (∫ x in boxDomain 0 1, ρ 0 x) = ∫ x in unitCube3D, gaussian3DInit 0 x := by
    rw [unitCube3D_def]
    exact setIntegral_congr_fun (measurableSet_boxDomain 0 1) fun x hx ↦
      (hend x (unitCube3D_def ▸ hx)).1
  have h1 : (∫ x in boxDomain 0 1, ρ 1 x) = ∫ x in unitCube3D, gaussian3DBarycenter x := by
    rw [unitCube3D_def]
    exact setIntegral_congr_fun (measurableSet_boxDomain 0 1) fun x hx ↦
      (hend x (unitCube3D_def ▸ hx)).2
  have heq : (∫ x in unitCube3D, gaussian3DInit 0 x) = ∫ x in unitCube3D, gaussian3DBarycenter x :=
    by linarith
  exact integral_gaussian3DInit_zero_lt_barycenter.ne heq

/-- **Full Reaction-Diffusion Bounded-Cube Incompatibility (`(4.1)`–`(4.2)`)**: by the barycenter
mass-average law `mfcBarycenter_mass_eq_avg`, no `IsMFCBarycenterCurveBox` (even with nonzero
cyclic reaction `s`) on `[0, 1] × unitCube3D` connects `gaussian3DInit` to
`gaussian3DBarycenter`. -/
theorem not_exists_mfcBarycenterCurveBox_gaussian3D :
    ¬ ∃ (ρ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
        (m : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (s : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsMFCBarycenterCurveBox 1 (0 : Fin 3 → ℝ) 1 gaussian3DInit ρ m s gaussian3DBarycenter := by
  rintro ⟨ρ, m, s, hcurve⟩
  have havg := mfcBarycenter_mass_eq_avg (N := 3) (by norm_num) zero_le_one (fun _ ↦ zero_le_one)
    hcurve
  have hsum_lt : ∑ i : Fin 3, ∫ x in unitCube3D, gaussian3DInit i x <
      ∑ _i : Fin 3, ∫ x in unitCube3D, gaussian3DBarycenter x :=
    Finset.sum_lt_sum (fun i _ ↦ (integral_gaussian3DInit_lt_barycenter i).le)
      ⟨0, Finset.mem_univ 0, integral_gaussian3DInit_zero_lt_barycenter⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum_lt
  erw [← unitCube3D_def] at havg
  linarith

/-- Cylindrical surface `C × [-1, 1]` embedded in `ℝ^3` from Section 4.3, where
`C = {(cos θ, sin θ) : θ ∈ [0, 2π]}`. -/
def cylinderSurface3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (p 0) ^ 2 + (p 1) ^ 2 = 1 ∧ p 2 ∈ Set.Icc (-1 : ℝ) 1}

theorem cylinderSurface3D_def :
    cylinderSurface3D = {p : EuclideanSpace ℝ (Fin 3) |
      (p 0) ^ 2 + (p 1) ^ 2 = 1 ∧ p 2 ∈ Set.Icc (-1 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_cylinderSurface3D_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ cylinderSurface3D ↔ (p 0) ^ 2 + (p 1) ^ 2 = 1 ∧ p 2 ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Parametric characterization of `cylinderSurface3D` by `(cos θ, sin θ, z)` for `θ ∈ [0, 2π]` and
`z ∈ [-1, 1]`. -/
theorem cylinderSurface3D_eq_param :
    cylinderSurface3D = {p : EuclideanSpace ℝ (Fin 3) |
      ∃ θ ∈ Set.Icc 0 (2 * Real.pi), ∃ z ∈ Set.Icc (-1 : ℝ) 1,
        p = WithLp.toLp 2 ![Real.cos θ, Real.sin θ, z]} := by
  ext p; constructor
  · rintro ⟨hcirc, hz⟩
    have hp0_ge : -1 ≤ p 0 := by nlinarith [sq_nonneg (p 1)]
    have hp0_le : p 0 ≤ 1 := by nlinarith [sq_nonneg (p 1)]
    have hcos_a : Real.cos (Real.arccos (p 0)) = p 0 := Real.cos_arccos hp0_ge hp0_le
    have hsin_a : Real.sin (Real.arccos (p 0)) = |p 1| := by
      rw [Real.sin_arccos, show 1 - p 0 ^ 2 = p 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have hθ_ex : ∃ θ ∈ Set.Icc 0 (2 * Real.pi), Real.cos θ = p 0 ∧ Real.sin θ = p 1 := by
      by_cases hp1 : 0 ≤ p 1
      · refine ⟨Real.arccos (p 0), ⟨Real.arccos_nonneg _,
          (Real.arccos_le_pi _).trans (by linarith [Real.pi_pos])⟩, hcos_a, ?_⟩
        rw [hsin_a, abs_of_nonneg hp1]
      · have hp1_neg : p 1 < 0 := lt_of_not_ge hp1
        refine ⟨2 * Real.pi - Real.arccos (p 0),
          ⟨by linarith [Real.pi_pos, Real.arccos_le_pi (p 0)],
           by linarith [Real.arccos_nonneg (p 0)]⟩, ?_, ?_⟩
        · rw [Real.cos_two_pi_sub, hcos_a]
        · rw [Real.sin_two_pi_sub, hsin_a, abs_of_neg hp1_neg]; ring
    obtain ⟨θ, hθ_mem, hcos, hsin⟩ := hθ_ex
    refine ⟨θ, hθ_mem, p 2, hz, ?_⟩
    ext j; fin_cases j <;> simp [hcos, hsin]
  · rintro ⟨θ, _, z, hz, rfl⟩
    exact ⟨by simp [Real.cos_sq_add_sin_sq], hz⟩

/-- Three initial Gaussian densities `(4.3a)`–`(4.3c)` on `cylinderSurface3D` in Section 4.3. -/
def cylinderGaussianInit (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  match i with
  | ⟨0, _⟩ => Real.exp (-20 * (p 0 ^ 2 + (p 1 + 1) ^ 2 + 2 * p 2 ^ 2 + 2 * p 0 * p 2))
  | ⟨1, _⟩ => Real.exp (-20 * ((p 0 - 1) ^ 2 + 2 * p 1 ^ 2 + p 2 ^ 2))
  | ⟨2, _⟩ => Real.exp (-20 * (2 * p 0 ^ 2 + (p 1 - 1) ^ 2 + p 2 ^ 2 - 2 * p 0 * p 2))

/-- Strict positivity of `cylinderGaussianInit` everywhere on `ℝ^3`. -/
theorem cylinderGaussianInit_pos (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < cylinderGaussianInit i p := by
  fin_cases i <;> exact Real.exp_pos _

/-- Continuity of `cylinderGaussianInit i` on `ℝ^3`. -/
theorem continuous_cylinderGaussianInit (i : Fin 3) : Continuous (cylinderGaussianInit i) := by
  fin_cases i
  all_goals
    dsimp [cylinderGaussianInit]
    exact Real.continuous_exp.comp (continuous_const.mul (by fun_prop))

/-- Each cylindrical initial Gaussian `(4.3a)`–`(4.3c)` belongs to
`densityCone cylinderSurface3D`. -/
theorem cylinderGaussianInit_mem_densityCone (i : Fin 3) :
    cylinderGaussianInit i ∈ densityCone cylinderSurface3D := by
  rw [mem_densityCone_iff]
  exact ⟨(continuous_cylinderGaussianInit i).continuousOn,
    fun p _ ↦ (cylinderGaussianInit_pos i p).le⟩

end Papers.arxiv_2404_01586
end
end

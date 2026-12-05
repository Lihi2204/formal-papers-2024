module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Application of Meyer's
   theorem on quasicrystals to exponential polynomials and Dirichlet series", arXiv:2411.07190,
   https://arxiv.org/abs/2411.07190, DOI: https://doi.org/10.1007/s00013-025-02140-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07190/README.md.
-/

public import Papers.arxiv_2411_07190.Defs
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Entire Zero-Free Logarithms, Exponential-Type Factorization, and Sine Products

This module formalizes the entire-function factorization step in S. Yu. Favorov,
*Application of Meyer's theorem on quasicrystals to exponential polynomials and Dirichlet series*
(`arXiv:2411.07190`, lines 307–316):

1. **Zero-free entire logarithms** (`exists_cexp_eq_of_differentiable_ne_zero`): every nowhere-zero
   entire function `D : ℂ → ℂ` admits an entire logarithm `g : ℂ → ℂ` with `exp (g z) = D z`,
   constructed via rectangular contour integration of `D' / D`.
2. **Entire functions of exponential type bounded on a horizontal line**
   (`exists_const_mul_cexp_of_expBound_stripBounded`, lines 311–316): a nowhere-zero entire
   function `D` satisfying `‖D z‖ ≤ B * exp (A * ‖z‖)` and bounded on `{t + i : t ∈ ℝ}` has the
   form `D z = C * exp (i * a * z)` with `C : ℂ` and `a : ℝ`, proved via the Borel–Carathéodory
   inequality and Cauchy's derivative bounds.
3. **Quotient by a matching finite sine product** (`isFiniteProductOfSines_of_order_eq_sinProd`,
   lines 307–316): a real-rooted `DirichletSeries` whose real-zero multiplicities match those of
   a finite product of sines `∏ j, sin (α_j z + β_j)` (`α_j > 0`) belongs to
   `IsFiniteProductOfSines`.

## Main declarations

* `Papers.arxiv_2411_07190.exists_cexp_eq_of_differentiable_ne_zero`
* `Papers.arxiv_2411_07190.exists_const_mul_cexp_of_expBound_stripBounded`
* `Papers.arxiv_2411_07190.isFiniteProductOfSines_of_order_eq_sinProd`

## Source correspondence

From `main.tex` (`arXiv:2411.07190`):
* Lines 307–311: `exists_cexp_eq_of_differentiable_ne_zero` and local analytic division in
  `isFiniteProductOfSines_of_order_eq_sinProd`
* Lines 311–316: `exists_const_mul_cexp_of_expBound_stripBounded` and
  `isFiniteProductOfSines_of_order_eq_sinProd`

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2411_07190

/-! ### 1. Zero-Free Entire Logarithm -/

private lemma rect_path_integral_eq {L : ℂ → ℂ} (hL : Differentiable ℂ L) (z : ℂ) :
    (∫ x : ℝ in (0 : ℝ)..z.re, L (x : ℂ)) +
      Complex.I * (∫ y : ℝ in (0 : ℝ)..z.im, L ((z.re : ℂ) + (y : ℂ) * Complex.I)) =
    (∫ y : ℝ in (0 : ℝ)..z.im, Complex.I * L ((y : ℂ) * Complex.I)) +
      (∫ x : ℝ in (0 : ℝ)..z.re, L ((x : ℂ) + (z.im : ℂ) * Complex.I)) := by
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn L 0 z hL.differentiableOn
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero, zero_add,
    smul_eq_mul] at hrect
  have hmul : Complex.I * (∫ y : ℝ in (0 : ℝ)..z.im, L ((y : ℂ) * Complex.I)) =
      ∫ y : ℝ in (0 : ℝ)..z.im, Complex.I * L ((y : ℂ) * Complex.I) :=
    (intervalIntegral.integral_const_mul Complex.I _).symm
  linear_combination hrect + hmul

private lemma hasDerivAt_vertical_primitive {L : ℂ → ℂ} (hL : Differentiable ℂ L) (x y₀ : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ Complex.I * ∫ s : ℝ in (0 : ℝ)..y, L ((x : ℂ) + (s : ℂ) * Complex.I))
      (Complex.I * L ((x : ℂ) + (y₀ : ℂ) * Complex.I)) y₀ := by
  have hcont : Continuous fun s : ℝ ↦ L ((x : ℂ) + (s : ℂ) * Complex.I) := by
    refine hL.continuous.comp ?_
    fun_prop
  have hint : IntervalIntegrable (fun s : ℝ ↦ L ((x : ℂ) + (s : ℂ) * Complex.I))
      MeasureTheory.volume 0 y₀ :=
    hcont.intervalIntegrable 0 y₀
  have hftc := intervalIntegral.integral_hasDerivAt_right hint
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  exact hftc.const_mul Complex.I

private lemma hasDerivAt_horizontal_primitive {L : ℂ → ℂ} (hL : Differentiable ℂ L) (x₀ y : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ t : ℝ in (0 : ℝ)..x, L ((t : ℂ) + (y : ℂ) * Complex.I))
      (L ((x₀ : ℂ) + (y : ℂ) * Complex.I)) x₀ := by
  have hcont : Continuous fun t : ℝ ↦ L ((t : ℂ) + (y : ℂ) * Complex.I) := by
    refine hL.continuous.comp ?_
    fun_prop
  have hint : IntervalIntegrable (fun t : ℝ ↦ L ((t : ℂ) + (y : ℂ) * Complex.I))
      MeasureTheory.volume 0 x₀ :=
    hcont.intervalIntegrable 0 x₀
  exact intervalIntegral.integral_hasDerivAt_right hint
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

private lemma hasDerivAt_lPathPrimitive {L : ℂ → ℂ} (hL : Differentiable ℂ L) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦
        (∫ x : ℝ in (0 : ℝ)..w.re, L (x : ℂ)) +
          Complex.I * ∫ y : ℝ in (0 : ℝ)..w.im, L ((w.re : ℂ) + (y : ℂ) * Complex.I))
      (L z) z := by
  set F : ℂ → ℂ := fun w ↦
    (∫ x : ℝ in (0 : ℝ)..w.re, L (x : ℂ)) +
      Complex.I * ∫ y : ℝ in (0 : ℝ)..w.im, L ((w.re : ℂ) + (y : ℂ) * Complex.I)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ₁, hδ₁, hLcont⟩ :=
    Metric.continuousAt_iff.mp (hL.continuous.tendsto z) (ε / 2) hε2
  have hhoriz : HasDerivAt
      (fun t : ℝ ↦ F ((t : ℂ) + (z.im : ℂ) * Complex.I)) (L z) z.re := by
    have heq : (fun t : ℝ ↦ F ((t : ℂ) + (z.im : ℂ) * Complex.I)) =
        fun t : ℝ ↦
          (∫ y : ℝ in (0 : ℝ)..z.im, Complex.I * L ((y : ℂ) * Complex.I)) +
            (∫ x : ℝ in (0 : ℝ)..t, L ((x : ℂ) + (z.im : ℂ) * Complex.I)) := by
      ext t
      simpa [F] using rect_path_integral_eq hL ((t : ℂ) + (z.im : ℂ) * Complex.I)
    rw [heq]
    have h1 := (hasDerivAt_horizontal_primitive hL z.re z.im).const_add
      (∫ y : ℝ in (0 : ℝ)..z.im, Complex.I * L ((y : ℂ) * Complex.I))
    have hz : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z := Complex.re_add_im z
    simpa [hz] using h1
  have hhoriz_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp hhoriz).def hε2
  obtain ⟨δ₂, hδ₂, hhoriz_ball⟩ := Metric.eventually_nhds_iff.mp hhoriz_o
  refine Metric.eventually_nhds_iff.mpr ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ < δ₁ / 2 := lt_of_lt_of_le hh (min_le_left _ _)
  have hh2 : ‖h‖ < δ₂ := lt_of_lt_of_le hh (min_le_right _ _)
  have hre_lt : dist h.re 0 < δ₂ := by
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm h).trans_lt hh2
  have hterm1 :
      ‖F (((z.re + h.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) - F z - L z * (h.re : ℂ)‖ ≤
        ε / 2 * ‖h‖ := by
    have hb := hhoriz_ball hre_lt
    have hz0 : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z := Complex.re_add_im z
    simp only [hz0, Real.norm_eq_abs, Complex.real_smul] at hb
    calc ‖F (((z.re + h.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) - F z - L z * (h.re : ℂ)‖
        = ‖F (((z.re + h.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) - F z - (h.re : ℂ) * L z‖ := by
          ring_nf
      _ ≤ ε / 2 * |h.re| := hb
      _ ≤ ε / 2 * ‖h‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm h) hε2.le
  set ψ : ℝ → ℂ := fun s ↦
    F (((z.re + h.re : ℝ) : ℂ) + ((z.im + s : ℝ) : ℂ) * Complex.I) -
      Complex.I * L z * (s : ℂ)
  have hψ_deriv : ∀ s : ℝ,
      HasDerivAt ψ
        (Complex.I * (L (((z.re + h.re : ℝ) : ℂ) + ((z.im + s : ℝ) : ℂ) * Complex.I) - L z))
        s := by
    intro s
    have hF_s : HasDerivAt
        (fun t : ℝ ↦ F (((z.re + h.re : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        (Complex.I * L (((z.re + h.re : ℝ) : ℂ) + ((z.im + s : ℝ) : ℂ) * Complex.I))
        (z.im + s) := by
      simpa [F] using
        (hasDerivAt_vertical_primitive hL (z.re + h.re) (z.im + s)).const_add
          (∫ x : ℝ in (0 : ℝ)..(z.re + h.re), L (x : ℂ))
    have hshift : HasDerivAt (fun r : ℝ ↦ z.im + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add z.im
    have hcomp : HasDerivAt
        (fun r : ℝ ↦ F (((z.re + h.re : ℝ) : ℂ) + ((z.im + r : ℝ) : ℂ) * Complex.I))
        (Complex.I * L (((z.re + h.re : ℝ) : ℂ) + ((z.im + s : ℝ) : ℂ) * Complex.I)) s := by
      convert hF_s.scomp s hshift using 1
      · ext r; simp
      · simp
    have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * L z * (r : ℂ)) (Complex.I * L z) s := by
      have hid : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      simpa using hid.const_mul (Complex.I * L z)
    convert hcomp.sub hlin using 1
    ring
  have hψ_bound : ∀ s ∈ uIcc (0 : ℝ) h.im, ‖deriv ψ s‖ ≤ ε / 2 := by
    intro s hs
    rw [(hψ_deriv s).deriv, norm_mul, Complex.norm_I, one_mul]
    rw [← dist_eq_norm]
    refine (hLcont ?_).le
    rw [dist_eq_norm]
    have hdiff : ((z.re + h.re : ℝ) : ℂ) + ((z.im + s : ℝ) : ℂ) * Complex.I - z =
        (h.re : ℂ) + (s : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hdiff]
    have hs_abs : |s| ≤ |h.im| := by
      rcases le_total 0 h.im with him | him
      · rw [uIcc_of_le him] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg him]
        exact hs.2
      · rw [uIcc_of_ge him] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos him]
        linarith [hs.1]
    calc ‖(h.re : ℂ) + (s : ℂ) * Complex.I‖
        ≤ ‖(h.re : ℂ)‖ + ‖(s : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |h.re| + |s| := by simp [Complex.norm_real]
      _ ≤ ‖h‖ + |h.im| := add_le_add (Complex.abs_re_le_norm h) hs_abs
      _ ≤ ‖h‖ + ‖h‖ := add_le_add_right (Complex.abs_im_le_norm h) ‖h‖
      _ < δ₁ / 2 + δ₁ / 2 := add_lt_add hh1 hh1
      _ = δ₁ := add_halves δ₁
  have hmvt := (convex_uIcc (0 : ℝ) h.im).norm_image_sub_le_of_norm_deriv_le
    (fun s _ ↦ (hψ_deriv s).differentiableAt) hψ_bound
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, sub_zero] at hmvt
  have hterm2 :
      ‖F (z + h) - F (((z.re + h.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) -
        Complex.I * L z * (h.im : ℂ)‖ ≤ ε / 2 * ‖h‖ := by
    have hzh : ((z.re + h.re : ℝ) : ℂ) + ((z.im + h.im : ℝ) : ℂ) * Complex.I = z + h := by
      apply Complex.ext <;> simp
    have hψ_diff : ψ h.im - ψ 0 =
        F (z + h) - F (((z.re + h.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) -
          Complex.I * L z * (h.im : ℂ) := by
      simp only [ψ, hzh, add_zero, Complex.ofReal_zero, mul_zero, sub_zero]
      ring
    rw [← hψ_diff]
    exact hmvt.trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm h) hε2.le)
  have hsum_id : F (z + h) - F z - h * L z =
      (F (z + h) - F (((z.re + h.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) -
        Complex.I * L z * (h.im : ℂ)) +
      (F (((z.re + h.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) - F z - L z * (h.re : ℂ)) := by
    calc F (z + h) - F z - h * L z
        = F (z + h) - F z - ((h.re : ℂ) + (h.im : ℂ) * Complex.I) * L z := by
            conv_lhs => arg 2; rw [← Complex.re_add_im h]
      _ = (F (z + h) - F (((z.re + h.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) -
            Complex.I * L z * (h.im : ℂ)) +
          (F (((z.re + h.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) - F z - L z * (h.re : ℂ)) := by
            ring
  rw [smul_eq_mul, hsum_id]
  calc ‖(F (z + h) - F (((z.re + h.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) -
          Complex.I * L z * (h.im : ℂ)) +
        (F (((z.re + h.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) - F z - L z * (h.re : ℂ))‖
      ≤ ‖F (z + h) - F (((z.re + h.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) -
          Complex.I * L z * (h.im : ℂ)‖ +
        ‖F (((z.re + h.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) - F z - L z * (h.re : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ ε / 2 * ‖h‖ + ε / 2 * ‖h‖ := add_le_add hterm2 hterm1
    _ = ε * ‖h‖ := by ring

/-- Every nowhere-zero entire function `D : ℂ → ℂ` admits an entire logarithm `g : ℂ → ℂ` with
`Complex.exp (g z) = D z` for all `z : ℂ`. -/
theorem exists_cexp_eq_of_differentiable_ne_zero {D : ℂ → ℂ}
    (hD : Differentiable ℂ D) (hD0 : ∀ z : ℂ, D z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, Complex.exp (g z) = D z := by
  let L : ℂ → ℂ := fun z ↦ deriv D z / D z
  have hL : Differentiable ℂ L := hD.deriv.div hD hD0
  let g : ℂ → ℂ := fun z ↦
    Complex.log (D 0) +
      ((∫ x : ℝ in (0 : ℝ)..z.re, L (x : ℂ)) +
        Complex.I * ∫ y : ℝ in (0 : ℝ)..z.im, L ((z.re : ℂ) + (y : ℂ) * Complex.I))
  have hg_deriv : ∀ z : ℂ, HasDerivAt g (L z) z := fun z ↦
    (hasDerivAt_lPathPrimitive hL z).const_add (Complex.log (D 0))
  refine ⟨g, fun z ↦ (hg_deriv z).differentiableAt, fun z ↦ ?_⟩
  let q : ℂ → ℂ := fun w ↦ D w * Complex.exp (-g w)
  have hq_deriv : ∀ w : ℂ, HasDerivAt q 0 w := by
    intro w
    have hexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (-g u))
        (Complex.exp (-g w) * -L w) w :=
      (Complex.hasDerivAt_exp (-g w)).comp w (hg_deriv w).neg
    have hmul := (hD w).hasDerivAt.mul hexp
    convert hmul using 1
    simp only [L]
    field_simp [hD0 w]
    ring
  have hq_const : q z = q 0 :=
    is_const_of_deriv_eq_zero (fun w ↦ (hq_deriv w).differentiableAt)
      (fun w ↦ (hq_deriv w).deriv) z 0
  have hg0 : g 0 = Complex.log (D 0) := by
    simp [g]
  have hq0 : q 0 = 1 := by
    simp only [q, hg0, Complex.exp_neg, Complex.exp_log (hD0 0)]
    exact mul_inv_cancel₀ (hD0 0)
  have hqz : D z * Complex.exp (-g z) = 1 := hq_const.trans hq0
  calc Complex.exp (g z)
      = (D z * Complex.exp (-g z)) * Complex.exp (g z) := by rw [hqz, one_mul]
    _ = D z * (Complex.exp (-g z) * Complex.exp (g z)) := by ring
    _ = D z := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-! ### 2. Exponential-Type Zero-Free Entire Functions Bounded on a Line -/

private lemma affine_of_re_linear_growth {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {K A : ℝ} (hre : ∀ z : ℂ, (g z).re ≤ K + A * ‖z‖) :
    ∃ c₁ : ℂ, ∀ z : ℂ, g z = g 0 + c₁ * z := by
  let h : ℂ → ℂ := fun z ↦ g z - g 0
  have hh : Differentiable ℂ h := hg.sub_const (g 0)
  have hh0 : h 0 = 0 := sub_self (g 0)
  let C₀ : ℝ := |K - (g 0).re| + |A| + 1
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hh_re : ∀ z : ℂ, (h z).re ≤ C₀ * (‖z‖ + 1) := by
    intro z
    have h1 : (h z).re = (g z).re - (g 0).re := sub_re (g z) (g 0)
    have h2 : K - (g 0).re ≤ |K - (g 0).re| := le_abs_self _
    have h3 : A * ‖z‖ ≤ |A| * ‖z‖ := mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg z)
    have h4 : |A| * ‖z‖ ≤ C₀ * ‖z‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
      dsimp [C₀]
      linarith [abs_nonneg (K - (g 0).re)]
    have h5 : |K - (g 0).re| ≤ C₀ := by
      dsimp [C₀]
      linarith [abs_nonneg A]
    linarith [hre z]
  have hh_norm : ∀ w : ℂ, ‖h w‖ ≤ 4 * C₀ * (‖w‖ + 2) := by
    intro w
    let R₁ : ℝ := 2 * ‖w‖ + 2
    let M₁ : ℝ := C₀ * (2 * ‖w‖ + 3)
    have hR₁ : 0 < R₁ := by dsimp [R₁]; positivity
    have hM₁ : 0 < M₁ := by dsimp [M₁]; positivity
    have hmaps : Set.MapsTo h (Metric.ball 0 R₁) {z | z.re ≤ M₁} := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hle : ‖z‖ + 1 ≤ 2 * ‖w‖ + 3 := by dsimp [R₁] at hz; linarith
      exact (hh_re z).trans (mul_le_mul_of_nonneg_left hle hC₀.le)
    have hw_mem : w ∈ Metric.ball (0 : ℂ) R₁ := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [R₁]
      linarith [norm_nonneg w]
    have hbc := Complex.borelCaratheodory_zero hM₁ hh.differentiableOn hmaps hR₁ hw_mem hh0
    have hden : R₁ - ‖w‖ = ‖w‖ + 2 := by dsimp [R₁]; ring
    rw [hden] at hbc
    have hw_pos : 0 < ‖w‖ + 2 := by positivity
    calc ‖h w‖
        ≤ 2 * M₁ * ‖w‖ / (‖w‖ + 2) := hbc
      _ ≤ 2 * (C₀ * (2 * (‖w‖ + 2))) * (‖w‖ + 2) / (‖w‖ + 2) := by
          refine div_le_div_of_nonneg_right ?_ hw_pos.le
          have hM₁_le : M₁ ≤ C₀ * (2 * (‖w‖ + 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hC₀.le
            linarith
          have hw_le : ‖w‖ ≤ ‖w‖ + 2 := by linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left hM₁_le zero_le_two) hw_le
            (norm_nonneg w) (by positivity)
      _ = 4 * C₀ * (‖w‖ + 2) := by
          field_simp [hw_pos.ne']
          ring
  have hderiv_bound : ∀ c : ℂ, ‖deriv h c‖ ≤ 8 * C₀ := by
    intro c
    let R : ℝ := ‖c‖ + 2
    have hR : 0 < R := by dsimp [R]; positivity
    have hsphere : ∀ z ∈ Metric.sphere c R, ‖h z‖ ≤ 8 * C₀ * R := by
      intro z hz
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      have hz_norm : ‖z‖ ≤ ‖c‖ + R := by
        calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ = R + ‖c‖ := by rw [hz]
          _ = ‖c‖ + R := add_comm _ _
      have hle : ‖z‖ + 2 ≤ 2 * R := by dsimp [R] at hz_norm ⊢; linarith
      calc ‖h z‖
          ≤ 4 * C₀ * (‖z‖ + 2) := hh_norm z
        _ ≤ 4 * C₀ * (2 * R) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 8 * C₀ * R := by ring
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hh.diffContOnCl hsphere
    calc ‖deriv h c‖
        ≤ 8 * C₀ * R / R := hcauchy
      _ = 8 * C₀ := mul_div_cancel_right₀ _ hR.ne'
  have hderiv2_zero : ∀ w : ℂ, deriv (deriv h) w = 0 := by
    intro w
    refine norm_le_zero_iff.mp (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_)
    let R : ℝ := max 1 (8 * C₀ / ε + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR : 0 < R := zero_lt_one.trans_le hR1
    have hR2 : 8 * C₀ / ε < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) hR
      hh.deriv.diffContOnCl (fun c _ ↦ hderiv_bound c)
    calc ‖deriv (deriv h) w‖
        ≤ 8 * C₀ / R := hcauchy
      _ ≤ ε := by
          rw [div_le_iff₀ hR]
          have hmul := (div_lt_iff₀ hε).mp hR2
          linarith
  let c₁ : ℂ := deriv h 0
  have hderiv_const : ∀ z : ℂ, deriv h z = c₁ := fun z ↦
    is_const_of_deriv_eq_zero hh.deriv hderiv2_zero z 0
  let r : ℂ → ℂ := fun z ↦ h z - c₁ * z
  have hr_deriv : ∀ z : ℂ, HasDerivAt r 0 z := by
    intro z
    have hlin : HasDerivAt (fun w : ℂ ↦ c₁ * w) c₁ z := by
      simpa using (hasDerivAt_id z).const_mul c₁
    convert (hh z).hasDerivAt.sub hlin using 1
    rw [hderiv_const z, sub_self]
  refine ⟨c₁, fun z ↦ ?_⟩
  have hr_const : r z = r 0 :=
    is_const_of_deriv_eq_zero (fun w ↦ (hr_deriv w).differentiableAt)
      (fun w ↦ (hr_deriv w).deriv) z 0
  have hr0 : r 0 = 0 := by simp [r, hh0]
  have hrz : h z - c₁ * z = 0 := hr_const.trans hr0
  have hgz : g z - g 0 = c₁ * z := sub_eq_zero.mp hrz
  linear_combination hgz

/-- A nowhere-zero entire function `D : ℂ → ℂ` of exponential type that is bounded on the
horizontal line `{t + i : t ∈ ℝ}` has the form `D z = C * Complex.exp (Complex.I * a * z)` with
`C : ℂ` and `a : ℝ` (lines 311–316 of `main.tex`). -/
theorem exists_const_mul_cexp_of_expBound_stripBounded {D : ℂ → ℂ}
    (hD : Differentiable ℂ D) (hD0 : ∀ z : ℂ, D z ≠ 0)
    (hexp : ∃ A B : ℝ, 0 < B ∧ ∀ z : ℂ, ‖D z‖ ≤ B * Real.exp (A * ‖z‖))
    (hstrip : ∃ M : ℝ, ∀ t : ℝ, ‖D ((t : ℂ) + Complex.I)‖ ≤ M) :
    ∃ (C : ℂ) (a : ℝ), ∀ z : ℂ, D z = C * Complex.exp (Complex.I * (a : ℂ) * z) := by
  obtain ⟨g, hg, hcexp⟩ := exists_cexp_eq_of_differentiable_ne_zero hD hD0
  obtain ⟨A, B, hB, hbound⟩ := hexp
  have hre : ∀ z : ℂ, (g z).re ≤ Real.log B + A * ‖z‖ := by
    intro z
    have h1 : Real.exp (g z).re ≤ B * Real.exp (A * ‖z‖) := by
      rw [← Complex.norm_exp, hcexp z]
      exact hbound z
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, Real.log_mul hB.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    exact h2
  obtain ⟨c₁, hg_aff⟩ := affine_of_re_linear_growth hg hre
  obtain ⟨M, hM⟩ := hstrip
  have hc₁_re : c₁.re = 0 := by
    by_contra hne
    let K₀ : ℝ := Real.exp (g 0 + c₁ * Complex.I).re
    have hK₀ : 0 < K₀ := Real.exp_pos _
    let T : ℝ := (max (M / K₀) 1) / c₁.re
    have hT_prod : c₁.re * T = max (M / K₀) 1 := mul_div_cancel₀ _ hne
    have hstrip_T := hM T
    rw [← hcexp ((T : ℂ) + Complex.I), Complex.norm_exp, hg_aff] at hstrip_T
    have hre_T : (g 0 + c₁ * ((T : ℂ) + Complex.I)).re =
        (g 0 + c₁ * Complex.I).re + c₁.re * T := by
      have hid : g 0 + c₁ * ((T : ℂ) + Complex.I) = (g 0 + c₁ * Complex.I) + c₁ * (T : ℂ) := by
        ring
      rw [hid, add_re, mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre_T, Real.exp_add] at hstrip_T
    have hexp_ge : 1 + max (M / K₀) 1 ≤ Real.exp (c₁.re * T) := by
      rw [hT_prod]
      linarith [Real.add_one_le_exp (max (M / K₀) 1)]
    have hmul_le : K₀ * (1 + max (M / K₀) 1) ≤ M :=
      (mul_le_mul_of_nonneg_left hexp_ge hK₀.le).trans hstrip_T
    have hMK : M / K₀ ≤ max (M / K₀) 1 := le_max_left _ _
    have hK_mul : M ≤ K₀ * max (M / K₀) 1 := by
      have h1 := mul_le_mul_of_nonneg_left hMK hK₀.le
      rwa [mul_div_cancel₀ _ hK₀.ne'] at h1
    linarith
  have hc₁ : c₁ = Complex.I * (c₁.im : ℂ) := by
    apply Complex.ext
    · simp [hc₁_re]
    · simp
  refine ⟨Complex.exp (g 0), c₁.im, fun z ↦ ?_⟩
  rw [← hcexp z, hg_aff z]
  conv_lhs => rw [hc₁]
  rw [Complex.exp_add]

/-! ### 3. Quotient of a Real-Rooted Dirichlet Series by a Matching Sine Product -/

private def sinFactor (α β : ℝ) (z : ℂ) : ℂ :=
  Complex.sin ((α : ℂ) * z + (β : ℂ))

private lemma differentiable_sinFactor (α β : ℝ) : Differentiable ℂ (sinFactor α β) := by
  unfold sinFactor
  fun_prop

private lemma sinFactor_ne_zero_of_im_ne_zero {α β : ℝ} (hα : 0 < α) {z : ℂ} (hz : z.im ≠ 0) :
    sinFactor α β z ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
  have him := congr_arg Complex.im hk
  simp only [add_im, mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    intCast_im, mul_zero, mul_eq_zero] at him
  rcases him with hα0 | hzim0
  · linarith
  · exact hz hzim0

private lemma analyticOrderNatAt_sinFactor_real {α β : ℝ} (hα : 0 < α) (t : ℝ) :
    analyticOrderNatAt (sinFactor α β) (t : ℂ) =
      if sinFactor α β (t : ℂ) = 0 then 1 else 0 := by
  have han : AnalyticAt ℂ (sinFactor α β) (t : ℂ) :=
    (differentiable_sinFactor α β).analyticAt (t : ℂ)
  split_ifs with h0
  · have hlin : HasDerivAt (fun z : ℂ ↦ (α : ℂ) * z + (β : ℂ)) (α : ℂ) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul (α : ℂ)).add_const (β : ℂ)
    have hderiv_at : HasDerivAt (sinFactor α β)
        (Complex.cos ((α : ℂ) * (t : ℂ) + (β : ℂ)) * (α : ℂ)) (t : ℂ) :=
      (Complex.hasDerivAt_sin _).comp (t : ℂ) hlin
    have hcos_ne : Complex.cos ((α : ℂ) * (t : ℂ) + (β : ℂ)) ≠ 0 := by
      rcases Complex.sin_eq_zero_iff_cos_eq.mp h0 with h1 | hm1
      · simp [h1]
      · simp [hm1]
    have hderiv_ne : deriv (sinFactor α β) (t : ℂ) ≠ 0 := by
      rw [hderiv_at.deriv]
      exact mul_ne_zero hcos_ne (Complex.ofReal_ne_zero.mpr hα.ne')
    have hord := han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hderiv_ne
    simp [analyticOrderNatAt, hord]
  · have hord := han.analyticOrderAt_eq_zero.mpr h0
    simp [analyticOrderNatAt, hord]

private def sinProd (N : ℕ) (α β : Fin N → ℝ) (z : ℂ) : ℂ :=
  ∏ j : Fin N, sinFactor (α j) (β j) z

private lemma differentiable_sinProd_finset {N : ℕ} (α β : Fin N → ℝ) (s : Finset (Fin N)) :
    Differentiable ℂ (fun z : ℂ ↦ ∏ j ∈ s, sinFactor (α j) (β j) z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have heq : (fun z : ℂ ↦ ∏ j ∈ insert a s, sinFactor (α j) (β j) z) =
        fun z : ℂ ↦ sinFactor (α a) (β a) z * ∏ j ∈ s, sinFactor (α j) (β j) z := by
      ext z
      simp [Finset.prod_insert ha]
    rw [heq]
    exact (differentiable_sinFactor (α a) (β a)).mul ih

private lemma differentiable_sinProd (N : ℕ) (α β : Fin N → ℝ) :
    Differentiable ℂ (sinProd N α β) :=
  differentiable_sinProd_finset α β Finset.univ

private lemma hasOnlyRealZeros_sinProd {N : ℕ} {α β : Fin N → ℝ} (hα : ∀ j : Fin N, 0 < α j) :
    HasOnlyRealZeros (sinProd N α β) := by
  intro z hz
  by_contra hzim
  rw [sinProd, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, _, hj⟩ := hz
  exact sinFactor_ne_zero_of_im_ne_zero (hα j) hzim hj

private lemma analyticOrderAt_ne_top_of_differentiable_ne_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {w : ℂ} (hw : f w ≠ 0) (z₀ : ℂ) :
    analyticOrderAt f z₀ ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hne_w : analyticOrderAt f w ≠ ⊤ := by
    rw [ne_eq, (hf.analyticAt w).analyticOrderAt_eq_zero.mpr hw]
    exact WithTop.zero_ne_top
  exact (han.exists_analyticOrderAt_ne_top_iff_forall isConnected_univ).mp
    ⟨⟨w, trivial⟩, hne_w⟩ ⟨z₀, trivial⟩

private lemma analyticOrderNatAt_sinProd_real {N : ℕ} {α β : Fin N → ℝ}
    (hα : ∀ j : Fin N, 0 < α j) (t : ℝ) :
    analyticOrderNatAt (sinProd N α β) (t : ℂ) =
      ∑ j : Fin N, if Complex.sin ((α j : ℂ) * (t : ℂ) + (β j : ℂ)) = 0 then 1 else 0 := by
  have hfin : ∀ s : Finset (Fin N),
      analyticOrderNatAt (fun z : ℂ ↦ ∏ j ∈ s, sinFactor (α j) (β j) z) (t : ℂ) =
        ∑ j ∈ s, analyticOrderNatAt (sinFactor (α j) (β j)) (t : ℂ) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : analyticOrderAt (fun _ : ℂ ↦ (1 : ℂ)) (t : ℂ) = 0 :=
        analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
      simp [analyticOrderNatAt, h1]
    | @insert a s ha ih =>
      have heq : (fun z : ℂ ↦ ∏ j ∈ insert a s, sinFactor (α j) (β j) z) =
          sinFactor (α a) (β a) * (fun z : ℂ ↦ ∏ j ∈ s, sinFactor (α j) (β j) z) := by
        ext z
        simp [Finset.prod_insert ha]
      have hdiff_s := differentiable_sinProd_finset α β s
      have hne_Ia : sinFactor (α a) (β a) Complex.I ≠ 0 :=
        sinFactor_ne_zero_of_im_ne_zero (hα a) (by simp)
      have hne_I : (∏ j ∈ s, sinFactor (α j) (β j) Complex.I) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦
          sinFactor_ne_zero_of_im_ne_zero (hα j) (by simp)
      have hmul := analyticOrderNatAt_mul
        ((differentiable_sinFactor (α a) (β a)).analyticAt (t : ℂ))
        (hdiff_s.analyticAt (t : ℂ))
        (analyticOrderAt_ne_top_of_differentiable_ne_zero
          (differentiable_sinFactor (α a) (β a)) hne_Ia (t : ℂ))
        (analyticOrderAt_ne_top_of_differentiable_ne_zero hdiff_s hne_I (t : ℂ))
      rw [heq, hmul, ih, Finset.sum_insert ha]
  rw [show sinProd N α β = fun z ↦ ∏ j ∈ Finset.univ, sinFactor (α j) (β j) z from rfl, hfin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [analyticOrderNatAt_sinFactor_real (hα j) t]
  rfl

private lemma exists_entire_quotient_of_order_eq {Q S : ℂ → ℂ}
    (hQ : Differentiable ℂ Q) (hS : Differentiable ℂ S)
    (hQ_I : Q Complex.I ≠ 0) (hS_real : HasOnlyRealZeros S)
    (hord : ∀ z₀ : ℂ, analyticOrderNatAt Q z₀ = analyticOrderNatAt S z₀) :
    ∃ D : ℂ → ℂ, Differentiable ℂ D ∧ (∀ z : ℂ, D z ≠ 0) ∧ ∀ z : ℂ, Q z = D z * S z := by
  have hQ_ne_top : ∀ z₀ : ℂ, analyticOrderAt Q z₀ ≠ ⊤ :=
    analyticOrderAt_ne_top_of_differentiable_ne_zero hQ hQ_I
  have hS_ne_top : ∀ z₀ : ℂ, analyticOrderAt S z₀ ≠ ⊤ :=
    analyticOrderAt_ne_top_of_differentiable_ne_zero hS hS_real.apply_I_ne_zero
  have hex_loc : ∀ z₀ : ℂ,
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h z₀ ∧ h z₀ ≠ 0 ∧ ∀ᶠ z in 𝓝 z₀, Q z = h z * S z := by
    intro z₀
    obtain ⟨gQ, hgQ, hgQ0, hQ_ev⟩ :=
      ((hQ.analyticAt z₀).analyticOrderNatAt_eq_iff (hQ_ne_top z₀)).mp rfl
    obtain ⟨gS, hgS, hgS0, hS_ev⟩ :=
      ((hS.analyticAt z₀).analyticOrderNatAt_eq_iff (hS_ne_top z₀)).mp (hord z₀).symm
    refine ⟨fun z ↦ gQ z / gS z, hgQ.div hgS hgS0, div_ne_zero hgQ0 hgS0, ?_⟩
    have hgS_ne_ev : ∀ᶠ z in 𝓝 z₀, gS z ≠ 0 := hgS.continuousAt.eventually_ne hgS0
    filter_upwards [hQ_ev, hS_ev, hgS_ne_ev] with z hQz hSz hgSz
    simp only [smul_eq_mul] at hQz hSz
    rw [hQz, hSz]
    field_simp [hgSz]
  choose locQuot hloc_an hloc_ne hloc_eq using hex_loc
  let D : ℂ → ℂ := fun z₀ ↦ locQuot z₀ z₀
  have hD_loc : ∀ z₀ : ℂ, ∀ᶠ z in 𝓝 z₀, D z = locQuot z₀ z := by
    intro z₀
    obtain ⟨U, hU_sub, hU_open, hz₀_U⟩ := _root_.eventually_nhds_iff.mp
      ((hloc_eq z₀).and (hloc_an z₀).eventually_analyticAt)
    refine _root_.eventually_nhds_iff.mpr ⟨U, fun z hz ↦ ?_, hU_open, hz₀_U⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z hz
    obtain ⟨V, hV_sub, hV_open, hz_V⟩ := _root_.eventually_nhds_iff.mp (hloc_eq z)
    obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.mp hV_open z hz_V
    let ρ : ℝ := min r r'
    have hρ : 0 < ρ := lt_min hr hr'
    let w : ℕ → ℂ := fun k ↦ z + ((ρ / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) * Complex.I
    have hw_tendsto : Tendsto w atTop (𝓝 z) := by
      have h1 : Tendsto (fun k : ℕ ↦ ρ / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
            zero_lt_two)
      have h2 : Tendsto (fun k : ℕ ↦ ((ρ / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ))
          atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h1
      have h3 : Tendsto (fun k : ℕ ↦ z + ((ρ / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) * Complex.I)
          atTop (𝓝 (z + ((0 : ℝ) : ℂ) * Complex.I)) :=
        tendsto_const_nhds.add (h2.mul tendsto_const_nhds)
      simpa [w] using h3
    have hw_mem_ball : ∀ k : ℕ, w k ∈ Metric.ball z ρ := by
      intro k
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w k - z = ((ρ / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) * Complex.I := by ring
      rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hk_pos : (1 : ℝ) < 2 * ((k : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      exact div_lt_self hρ hk_pos
    have hw_im_ne : ∀ᶠ k : ℕ in atTop, (w k).im ≠ 0 := by
      by_cases hzim : z.im = 0
      · refine Eventually.of_forall fun k ↦ ?_
        simp only [w, add_im, hzim, zero_add, mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        positivity
      · have him_lim : Tendsto (fun k : ℕ ↦ (w k).im) atTop (𝓝 z.im) :=
          (Complex.continuous_im.tendsto z).comp hw_tendsto
        exact him_lim.eventually_ne hzim
    have hw_eq : ∀ᶠ k : ℕ in atTop, locQuot z (w k) = locQuot z₀ (w k) := by
      filter_upwards [hw_im_ne] with k hkim
      have hwU : w k ∈ U := hball (Metric.ball_subset_ball (min_le_left _ _) (hw_mem_ball k))
      have hwV : w k ∈ V := hball' (Metric.ball_subset_ball (min_le_right _ _) (hw_mem_ball k))
      have hprod_eq : locQuot z (w k) * S (w k) = locQuot z₀ (w k) * S (w k) := by
        rw [← hV_sub (w k) hwV, ← (hU_sub (w k) hwU).1]
      exact mul_right_cancel₀ (fun hS0 ↦ hkim (hS_real (w k) hS0)) hprod_eq
    have hlim1 : Tendsto (fun k : ℕ ↦ locQuot z (w k)) atTop (𝓝 (locQuot z z)) :=
      (hloc_an z).continuousAt.tendsto.comp hw_tendsto
    have hlim2 : Tendsto (fun k : ℕ ↦ locQuot z₀ (w k)) atTop (𝓝 (locQuot z₀ z)) :=
      (hU_sub z hz).2.continuousAt.tendsto.comp hw_tendsto
    exact tendsto_nhds_unique (hlim1.congr' hw_eq) hlim2
  refine ⟨D, fun z₀ ↦ ?_, fun z₀ ↦ hloc_ne z₀, fun z₀ ↦ ?_⟩
  · exact ((hloc_an z₀).differentiableAt).congr_of_eventuallyEq (hD_loc z₀)
  · exact (hloc_eq z₀).self_of_nhds

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  linarith

private lemma sinh_mono_le {x y : ℝ} (hxy : x ≤ y) : Real.sinh x ≤ Real.sinh y := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  have h2 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma abs_sinh_im_le_norm_sin (w : ℂ) : |Real.sinh w.im| ≤ ‖Complex.sin w‖ := by
  have hsin_def : 2 * ‖Complex.sin w‖ =
      ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ := by
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    ring
  have hre1 : (-w * Complex.I).re = w.im := by simp
  have hre2 : (w * Complex.I).re = -w.im := by simp
  have h1 : 2 * Real.sinh w.im ≤ 2 * ‖Complex.sin w‖ := by
    rw [hsin_def, Real.sinh_eq]
    have htri := norm_sub_norm_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
    rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2] at htri
    linarith
  have h2 : -(2 * Real.sinh w.im) ≤ 2 * ‖Complex.sin w‖ := by
    rw [hsin_def, Real.sinh_eq, norm_sub_rev]
    have htri := norm_sub_norm_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))
    rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2] at htri
    linarith
  have habs : |2 * Real.sinh w.im| ≤ 2 * ‖Complex.sin w‖ := abs_le.mpr ⟨by linarith, h1⟩
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
  linarith

private lemma abs_sin_re_le_norm_sin (w : ℂ) : |Real.sin w.re| ≤ ‖Complex.sin w‖ := by
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  have hsin_re : (Complex.sin w).re = Real.sin w.re * Real.cosh w.im := by
    conv_lhs => rw [hw]
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have hcosh1 : 1 ≤ Real.cosh w.im := by
    have hsq := Real.cosh_sq_sub_sinh_sq w.im
    have hpos := Real.cosh_pos w.im
    nlinarith [sq_nonneg (Real.sinh w.im)]
  calc |Real.sin w.re|
      ≤ |Real.sin w.re| * Real.cosh w.im :=
        le_mul_of_one_le_right (abs_nonneg _) hcosh1
    _ = |Real.sin w.re * Real.cosh w.im| := by
        rw [abs_mul, abs_of_pos (Real.cosh_pos w.im)]
    _ = |(Complex.sin w).re| := by rw [hsin_re]
    _ ≤ ‖Complex.sin w‖ := Complex.abs_re_le_norm (Complex.sin w)

private lemma abs_real_sin_ge_of_dist_pi_mul {θ η : ℝ} (hη0 : 0 < η) (hηpi : η ≤ Real.pi / 2)
    (hdist : ∀ k : ℤ, η ≤ |θ - (k : ℝ) * Real.pi|) :
    Real.sin η ≤ |Real.sin θ| := by
  let k : ℤ := round (θ / Real.pi)
  let u : ℝ := θ - (k : ℝ) * Real.pi
  have hu_le : |u| ≤ Real.pi / 2 := by
    have hround : |θ / Real.pi - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (θ / Real.pi)
    have hsub : (θ / Real.pi - (k : ℝ)) * Real.pi = u := by
      dsimp [u]
      rw [sub_mul, div_mul_cancel₀ _ Real.pi_pos.ne']
    calc |u|
        = |(θ / Real.pi - (k : ℝ)) * Real.pi| := by rw [hsub]
      _ = |θ / Real.pi - (k : ℝ)| * |Real.pi| := abs_mul _ _
      _ = |θ / Real.pi - (k : ℝ)| * Real.pi := by rw [abs_of_pos Real.pi_pos]
      _ ≤ 1 / 2 * Real.pi := mul_le_mul_of_nonneg_right hround Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hu_ge : η ≤ |u| := hdist k
  have hsin_eq : |Real.sin θ| = |Real.sin u| := by
    have hshift : ∀ m : ℤ, |Real.sin (u + (m : ℝ) * Real.pi)| = |Real.sin u| := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have hstep : u + (((n : ℤ) + 1 : ℤ) : ℝ) * Real.pi =
            (u + ((n : ℤ) : ℝ) * Real.pi) + Real.pi := by
          push_cast; ring
        rw [hstep, Real.sin_add_pi, abs_neg, ih]
      | pred n ih =>
        have hstep : u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi =
            (u + ((-(n : ℤ) : ℤ) : ℝ) * Real.pi) - Real.pi := by
          push_cast; ring
        rw [hstep, Real.sin_sub_pi, abs_neg, ih]
    have hθ : θ = u + (k : ℝ) * Real.pi := by dsimp [u]; ring
    rw [hθ]
    exact hshift k
  rw [hsin_eq]
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu_le hu_ge
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith))]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu_le hu_ge
  · rw [abs_of_nonpos hu0] at hu_le hu_ge
    have hsin_neg := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu_le hu_ge
    rw [Real.sin_neg] at hsin_neg
    have hsin_le0 : Real.sin u ≤ 0 := by linarith [Real.sin_pos_of_pos_of_lt_pi hη0 (by linarith)]
    rw [abs_of_nonpos hsin_le0]
    exact hsin_neg

private lemma exists_radius_avoiding_finset (S : Finset ℝ) (n : ℕ) :
    ∃ R : ℝ, (n : ℝ) < R ∧ R < (n : ℝ) + 1 ∧
      ∀ p ∈ S, 1 / (2 * ((S.card : ℝ) + 1)) ≤ |R - p| := by
  let M : ℕ := S.card + 1
  have hM : 0 < M := Nat.succ_pos S.card
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let I : Fin M → Set ℝ := fun m ↦
    Set.Ioo ((n : ℝ) + (m : ℝ) / (M : ℝ)) ((n : ℝ) + ((m : ℝ) + 1) / (M : ℝ))
  have hex : ∃ m : Fin M, ∀ p ∈ S, p ∉ I m := by
    by_contra hall
    push Not at hall
    choose f hfS hfI using hall
    let f' : Fin M → S := fun m ↦ ⟨f m, hfS m⟩
    have hlt : Fintype.card S < Fintype.card (Fin M) := by
      simp [M]
    obtain ⟨m₁, m₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f' hlt
    have hf_eq : f m₁ = f m₂ := congr_arg Subtype.val heq
    have hm1 : f m₁ ∈ I m₁ := hfI m₁
    have hm2 : f m₁ ∈ I m₂ := hf_eq ▸ hfI m₂
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h12 | h21
    · have hle : ((m₁ : ℝ) + 1) ≤ (m₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h12
      have hdiv : ((m₁ : ℝ) + 1) / (M : ℝ) ≤ (m₂ : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right hle hM_real.le
      linarith [hm1.2, hm2.1]
    · have hle : ((m₂ : ℝ) + 1) ≤ (m₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h21
      have hdiv : ((m₂ : ℝ) + 1) / (M : ℝ) ≤ (m₁ : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right hle hM_real.le
      linarith [hm2.2, hm1.1]
  obtain ⟨m, hm⟩ := hex
  let R : ℝ := (n : ℝ) + (2 * (m : ℝ) + 1) / (2 * (M : ℝ))
  refine ⟨R, ?_, ?_, fun p hp ↦ ?_⟩
  · have : 0 < (2 * (m : ℝ) + 1) / (2 * (M : ℝ)) := by positivity
    dsimp [R]; linarith
  · have hm_lt : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.isLt
    have hdiv : (2 * (m : ℝ) + 1) / (2 * (M : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    dsimp [R]; linarith
  · have hp_not := hm p hp
    simp only [I, Set.mem_Ioo, not_and_or, not_lt] at hp_not
    have hM_cast : ((S.card : ℝ) + 1) = (M : ℝ) := by simp [M]
    rw [hM_cast]
    rcases hp_not with hleft | hright
    · have hdiff : 1 / (2 * (M : ℝ)) ≤ R - p := by
        dsimp [R]
        have : (2 * (m : ℝ) + 1) / (2 * (M : ℝ)) - (m : ℝ) / (M : ℝ) = 1 / (2 * (M : ℝ)) := by
          field_simp [hM_real.ne']
          ring
        linarith
      exact hdiff.trans (le_abs_self _)
    · have hdiff : 1 / (2 * (M : ℝ)) ≤ p - R := by
        dsimp [R]
        have : ((m : ℝ) + 1) / (M : ℝ) - (2 * (m : ℝ) + 1) / (2 * (M : ℝ)) = 1 / (2 * (M : ℝ)) := by
          field_simp [hM_real.ne']
          ring
        linarith
      linarith [neg_le_abs (R - p)]

private lemma card_Icc_floor_ceil_le (a b : ℝ) :
    (Finset.Icc ⌊a⌋ ⌈b⌉).card ≤ ⌈max (b - a) 0⌉.toNat + 3 := by
  rw [Int.card_Icc]
  have h1 : ⌈b⌉ + 1 - ⌊a⌋ ≤ ⌈max (b - a) 0⌉ + 3 := by
    have ha : a - 1 < (⌊a⌋ : ℝ) := Int.sub_one_lt_floor a
    have hb : (⌈b⌉ : ℝ) < b + 1 := Int.ceil_lt_add_one b
    have hba : b - a ≤ (⌈max (b - a) 0⌉ : ℝ) :=
      (le_max_left _ _).trans (Int.le_ceil _)
    have hreal : ((⌈b⌉ + 1 - ⌊a⌋ : ℤ) : ℝ) < ((⌈max (b - a) 0⌉ + 3 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal.le
  omega

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma exists_square_sequence_sinProd_lower_bound {N : ℕ} {α β : Fin N → ℝ}
    (hα : ∀ j : Fin N, 0 < α j) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 1 ≤ n → ∃ R : ℝ, (n : ℝ) < R ∧ R < (n : ℝ) + 1 ∧
      ∀ z ∈ frontier (Set.Ioo (-R) R ×ℂ Set.Ioo (-R) R), c₀ ≤ ‖sinProd N α β z‖ := by
  let C_card : ℕ := ∑ j : Fin N, 2 * (⌈max (α j / Real.pi) 0⌉.toNat + 3)
  let δ : Fin N → ℝ := fun j ↦ min (Real.pi / 2) (α j / (2 * ((C_card : ℝ) + 1)))
  have hδ_pos : ∀ j : Fin N, 0 < δ j := fun j ↦
    lt_min (half_pos Real.pi_pos) (div_pos (hα j) (by positivity))
  let factorBound : Fin N → ℝ := fun j ↦
    min (Real.sinh (α j)) (Real.sin (δ j))
  have hfactor_pos : ∀ j : Fin N, 0 < factorBound j := by
    intro j
    refine lt_min ?_ ?_
    · exact sinh_pos_of_pos (hα j)
    · refine Real.sin_pos_of_pos_of_lt_pi (hδ_pos j) ?_
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self Real.pi_pos)
  refine ⟨∏ j : Fin N, factorBound j, Finset.prod_pos fun j _ ↦ hfactor_pos j, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  let K₁ : Fin N → Finset ℤ := fun j ↦
    Finset.Icc ⌊(α j * (n : ℝ) + β j) / Real.pi⌋ ⌈(α j * ((n : ℝ) + 1) + β j) / Real.pi⌉
  let K₂ : Fin N → Finset ℤ := fun j ↦
    Finset.Icc ⌊(α j * (-((n : ℝ) + 1)) + β j) / Real.pi⌋ ⌈(α j * (-(n : ℝ)) + β j) / Real.pi⌉
  let S : Finset ℝ := Finset.univ.biUnion fun j ↦
    (K₁ j).image (fun k : ℤ ↦ ((k : ℝ) * Real.pi - β j) / α j) ∪
    (K₂ j).image (fun k : ℤ ↦ -(((k : ℝ) * Real.pi - β j) / α j))
  have hS_card : S.card ≤ C_card := by
    calc S.card
        ≤ ∑ j : Fin N,
            ((K₁ j).image (fun k : ℤ ↦ ((k : ℝ) * Real.pi - β j) / α j) ∪
              (K₂ j).image (fun k : ℤ ↦ -(((k : ℝ) * Real.pi - β j) / α j))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j : Fin N, ((K₁ j).card + (K₂ j).card) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact (Finset.card_union_le _ _).trans
            (add_le_add Finset.card_image_le Finset.card_image_le)
      _ ≤ C_card := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : (K₁ j).card ≤ ⌈max (α j / Real.pi) 0⌉.toNat + 3 := by
            have h := card_Icc_floor_ceil_le
              ((α j * (n : ℝ) + β j) / Real.pi) ((α j * ((n : ℝ) + 1) + β j) / Real.pi)
            have hdiff : (α j * ((n : ℝ) + 1) + β j) / Real.pi -
                (α j * (n : ℝ) + β j) / Real.pi = α j / Real.pi := by ring
            rwa [hdiff] at h
          have h2 : (K₂ j).card ≤ ⌈max (α j / Real.pi) 0⌉.toNat + 3 := by
            have h := card_Icc_floor_ceil_le
              ((α j * (-((n : ℝ) + 1)) + β j) / Real.pi) ((α j * (-(n : ℝ)) + β j) / Real.pi)
            have hdiff : (α j * (-(n : ℝ)) + β j) / Real.pi -
                (α j * (-((n : ℝ) + 1)) + β j) / Real.pi = α j / Real.pi := by ring
            rwa [hdiff] at h
          omega
  obtain ⟨R, hRn, hRn1, hR_avoid⟩ := exists_radius_avoiding_finset S n
  have hR_ge_one : (1 : ℝ) ≤ R := hn1.trans hRn.le
  have hbdry_cases : ∀ z ∈ frontier (Set.Ioo (-R) R ×ℂ Set.Ioo (-R) R),
      z.re = -R ∨ z.re = R ∨ z.im = -R ∨ z.im = R := by
    intro z hz
    have hcl : closure (Set.Ioo (-R) R ×ℂ Set.Ioo (-R) R) =
        Set.Icc (-R) R ×ℂ Set.Icc (-R) R := by
      rw [closure_reProdIm, closure_Ioo (by linarith)]
    have hopen : IsOpen (Set.Ioo (-R) R ×ℂ Set.Ioo (-R) R) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    have hz1 : z ∈ closure (Set.Ioo (-R) R ×ℂ Set.Ioo (-R) R) := hz.1
    have hz2 : z ∉ interior (Set.Ioo (-R) R ×ℂ Set.Ioo (-R) R) := hz.2
    rw [hcl] at hz1
    rw [hopen.interior_eq] at hz2
    have hz_re : -R ≤ z.re ∧ z.re ≤ R := hz1.1
    have hz_im : -R ≤ z.im ∧ z.im ≤ R := hz1.2
    have hz_not : ¬((-R < z.re ∧ z.re < R) ∧ (-R < z.im ∧ z.im < R)) := hz2
    simp only [not_and_or, not_lt] at hz_not
    rcases hz_not with (hre1 | hre2) | (him1 | him2)
    · exact Or.inl (le_antisymm hre1 hz_re.1)
    · exact Or.inr (Or.inl (le_antisymm hz_re.2 hre2))
    · exact Or.inr (Or.inr (Or.inl (le_antisymm him1 hz_im.1)))
    · exact Or.inr (Or.inr (Or.inr (le_antisymm hz_im.2 him2)))
  refine ⟨R, hRn, hRn1, fun z hz ↦ ?_⟩
  have hbdry := hbdry_cases z hz
  dsimp only [sinProd]
  rw [norm_prod]
  refine finset_prod_le_prod_of_nonneg Finset.univ (fun j _ ↦ (hfactor_pos j).le) fun j _ ↦ ?_
  let w : ℂ := (α j : ℂ) * z + (β j : ℂ)
  have hw_re : w.re = α j * z.re + β j := by simp [w]
  have hw_im : w.im = α j * z.im := by simp [w]
  have hdist_sign : ∀ sgn : ℝ, sgn = R ∨ sgn = -R →
      ∀ k : ℤ, δ j ≤ |α j * sgn + β j - (k : ℝ) * Real.pi| := by
    intro sgn hsgn k
    have hstep : 1 / (2 * ((C_card : ℝ) + 1)) ≤ 1 / (2 * ((S.card : ℝ) + 1)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (S.card : ℝ) ≤ (C_card : ℝ) := Nat.cast_le.mpr hS_card
      linarith
    rcases hsgn with hR_eq | hR_eq
    · rw [hR_eq]
      by_cases hk : k ∈ K₁ j
      · have hp : ((k : ℝ) * Real.pi - β j) / α j ∈ S := by
          refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_left _ ?_⟩
          exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
        have hRp := hstep.trans (hR_avoid _ hp)
        have hmul := mul_le_mul_of_nonneg_left hRp (hα j).le
        have hid : α j * |R - ((k : ℝ) * Real.pi - β j) / α j| =
            |α j * R + β j - (k : ℝ) * Real.pi| := by
          calc α j * |R - ((k : ℝ) * Real.pi - β j) / α j|
              = |α j| * |R - ((k : ℝ) * Real.pi - β j) / α j| := by rw [abs_of_pos (hα j)]
            _ = |α j * (R - ((k : ℝ) * Real.pi - β j) / α j)| := (abs_mul _ _).symm
            _ = |α j * R + β j - (k : ℝ) * Real.pi| := by
                congr 1
                field_simp [(hα j).ne']
                ring
        rw [hid, mul_one_div] at hmul
        exact (min_le_right _ _).trans hmul
      · simp only [K₁, Finset.mem_Icc, not_and_or, not_le] at hk
        have hpi_le : Real.pi ≤ |α j * R + β j - (k : ℝ) * Real.pi| := by
          rcases hk with hlow | hhigh
          · have hk_int : (k + 1 : ℤ) ≤ ⌊(α j * (n : ℝ) + β j) / Real.pi⌋ :=
              Int.add_one_le_iff.mpr hlow
            have hk_real : ((k + 1 : ℤ) : ℝ) ≤ (⌊(α j * (n : ℝ) + β j) / Real.pi⌋ : ℝ) :=
              Int.cast_le.mpr hk_int
            push_cast at hk_real
            have hk1 : (k : ℝ) + 1 ≤ (α j * (n : ℝ) + β j) / Real.pi :=
              hk_real.trans (Int.floor_le _)
            have hmul := (le_div_iff₀ Real.pi_pos).mp hk1
            have hlt : α j * (n : ℝ) < α j * R := mul_lt_mul_of_pos_left hRn (hα j)
            linarith [le_abs_self (α j * R + β j - (k : ℝ) * Real.pi)]
          · have hk_int : ⌈(α j * ((n : ℝ) + 1) + β j) / Real.pi⌉ ≤ k - 1 :=
              Int.le_sub_one_iff.mpr hhigh
            have hk_real : (⌈(α j * ((n : ℝ) + 1) + β j) / Real.pi⌉ : ℝ) ≤ ((k - 1 : ℤ) : ℝ) :=
              Int.cast_le.mpr hk_int
            push_cast at hk_real
            have hk1 : (α j * ((n : ℝ) + 1) + β j) / Real.pi ≤ (k : ℝ) - 1 :=
              (Int.le_ceil _).trans hk_real
            have hmul := (div_le_iff₀ Real.pi_pos).mp hk1
            have hlt : α j * R < α j * ((n : ℝ) + 1) := mul_lt_mul_of_pos_left hRn1 (hα j)
            linarith [neg_le_abs (α j * R + β j - (k : ℝ) * Real.pi)]
        exact (min_le_left _ _).trans ((half_le_self Real.pi_pos.le).trans hpi_le)
    · rw [hR_eq]
      by_cases hk : k ∈ K₂ j
      · have hp : -(((k : ℝ) * Real.pi - β j) / α j) ∈ S := by
          refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_union_right _ ?_⟩
          exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
        have hRp := hstep.trans (hR_avoid _ hp)
        have hmul := mul_le_mul_of_nonneg_left hRp (hα j).le
        have hid : α j * |R - -(((k : ℝ) * Real.pi - β j) / α j)| =
            |α j * (-R) + β j - (k : ℝ) * Real.pi| := by
          calc α j * |R - -(((k : ℝ) * Real.pi - β j) / α j)|
              = |α j| * |R - -(((k : ℝ) * Real.pi - β j) / α j)| := by rw [abs_of_pos (hα j)]
            _ = |α j * (R - -(((k : ℝ) * Real.pi - β j) / α j))| := (abs_mul _ _).symm
            _ = |-(α j * (R - -(((k : ℝ) * Real.pi - β j) / α j)))| := (abs_neg _).symm
            _ = |α j * (-R) + β j - (k : ℝ) * Real.pi| := by
                congr 1
                field_simp [(hα j).ne']
                ring
        rw [hid, mul_one_div] at hmul
        exact (min_le_right _ _).trans hmul
      · simp only [K₂, Finset.mem_Icc, not_and_or, not_le] at hk
        have hpi_le : Real.pi ≤ |α j * (-R) + β j - (k : ℝ) * Real.pi| := by
          rcases hk with hlow | hhigh
          · have hk_int : (k + 1 : ℤ) ≤ ⌊(α j * (-((n : ℝ) + 1)) + β j) / Real.pi⌋ :=
              Int.add_one_le_iff.mpr hlow
            have hk_real :
                ((k + 1 : ℤ) : ℝ) ≤ (⌊(α j * (-((n : ℝ) + 1)) + β j) / Real.pi⌋ : ℝ) :=
              Int.cast_le.mpr hk_int
            push_cast at hk_real
            have hk1 : (k : ℝ) + 1 ≤ (α j * (-((n : ℝ) + 1)) + β j) / Real.pi :=
              hk_real.trans (Int.floor_le _)
            have hmul := (le_div_iff₀ Real.pi_pos).mp hk1
            have hlt : α j * (-((n : ℝ) + 1)) < α j * (-R) :=
              mul_lt_mul_of_pos_left (by linarith) (hα j)
            linarith [le_abs_self (α j * (-R) + β j - (k : ℝ) * Real.pi)]
          · have hk_int : ⌈(α j * (-(n : ℝ)) + β j) / Real.pi⌉ ≤ k - 1 :=
              Int.le_sub_one_iff.mpr hhigh
            have hk_real : (⌈(α j * (-(n : ℝ)) + β j) / Real.pi⌉ : ℝ) ≤ ((k - 1 : ℤ) : ℝ) :=
              Int.cast_le.mpr hk_int
            push_cast at hk_real
            have hk1 : (α j * (-(n : ℝ)) + β j) / Real.pi ≤ (k : ℝ) - 1 :=
              (Int.le_ceil _).trans hk_real
            have hmul := (div_le_iff₀ Real.pi_pos).mp hk1
            have hlt : α j * (-R) < α j * (-(n : ℝ)) :=
              mul_lt_mul_of_pos_left (by linarith) (hα j)
            linarith [neg_le_abs (α j * (-R) + β j - (k : ℝ) * Real.pi)]
        exact (min_le_left _ _).trans ((half_le_self Real.pi_pos.le).trans hpi_le)
  rcases hbdry with hre_neg | hre_pos | him_neg | him_pos
  · calc factorBound j
        ≤ Real.sin (δ j) := min_le_right _ _
      _ ≤ |Real.sin w.re| := by
          rw [hw_re, hre_neg]
          exact abs_real_sin_ge_of_dist_pi_mul (hδ_pos j) (min_le_left _ _)
            (hdist_sign (-R) (Or.inr rfl))
      _ ≤ ‖sinFactor (α j) (β j) z‖ := abs_sin_re_le_norm_sin w
  · calc factorBound j
        ≤ Real.sin (δ j) := min_le_right _ _
      _ ≤ |Real.sin w.re| := by
          rw [hw_re, hre_pos]
          exact abs_real_sin_ge_of_dist_pi_mul (hδ_pos j) (min_le_left _ _)
            (hdist_sign R (Or.inl rfl))
      _ ≤ ‖sinFactor (α j) (β j) z‖ := abs_sin_re_le_norm_sin w
  · calc factorBound j
        ≤ Real.sinh (α j) := min_le_left _ _
      _ ≤ Real.sinh (α j * R) :=
          sinh_mono_le (le_mul_of_one_le_right (hα j).le hR_ge_one)
      _ = |Real.sinh w.im| := by
          rw [hw_im, him_neg, mul_neg, Real.sinh_neg, abs_neg,
            abs_of_pos (sinh_pos_of_pos (mul_pos (hα j) (by linarith)))]
      _ ≤ ‖sinFactor (α j) (β j) z‖ := abs_sinh_im_le_norm_sin w
  · calc factorBound j
        ≤ Real.sinh (α j) := min_le_left _ _
      _ ≤ Real.sinh (α j * R) :=
          sinh_mono_le (le_mul_of_one_le_right (hα j).le hR_ge_one)
      _ = |Real.sinh w.im| := by
          rw [hw_im, him_pos,
            abs_of_pos (sinh_pos_of_pos (mul_pos (hα j) (by linarith)))]
      _ ≤ ‖sinFactor (α j) (β j) z‖ := abs_sinh_im_le_norm_sin w

/-- If a real-rooted `DirichletSeries` `Q` has the same real-zero multiplicities as a finite
product of sines `∏ j : Fin N, Complex.sin (α j * z + β j)` (`α j > 0`), then `Q` belongs to
`IsFiniteProductOfSines` (lines 307–316 of `main.tex`). -/
theorem isFiniteProductOfSines_of_order_eq_sinProd {Q : DirichletSeries}
    (hreal : HasOnlyRealZeros (Q : ℂ → ℂ)) {N : ℕ} {α β : Fin N → ℝ}
    (hα : ∀ j : Fin N, 0 < α j)
    (hord : ∀ t : ℝ,
      analyticOrderNatAt (Q : ℂ → ℂ) (t : ℂ) =
        ∑ j : Fin N, if Complex.sin ((α j : ℂ) * (t : ℂ) + (β j : ℂ)) = 0 then 1 else 0) :
    IsFiniteProductOfSines (Q : ℂ → ℂ) := by
  let S : ℂ → ℂ := sinProd N α β
  have hS_diff : Differentiable ℂ S := differentiable_sinProd N α β
  have hS_real : HasOnlyRealZeros S := hasOnlyRealZeros_sinProd hα
  have hord_all : ∀ z₀ : ℂ, analyticOrderNatAt (Q : ℂ → ℂ) z₀ = analyticOrderNatAt S z₀ := by
    intro z₀
    by_cases hzim : z₀.im = 0
    · have hz₀ : z₀ = (z₀.re : ℂ) := Complex.ext rfl (by simpa using hzim)
      rw [hz₀, hord z₀.re, analyticOrderNatAt_sinProd_real hα z₀.re]
    · have hQ_nz : (Q : ℂ → ℂ) z₀ ≠ 0 := fun h0 ↦ hzim (hreal z₀ h0)
      have hS_nz : S z₀ ≠ 0 := fun h0 ↦ hzim (hS_real z₀ h0)
      have hQ0 : analyticOrderAt (Q : ℂ → ℂ) z₀ = 0 :=
        (Q.differentiable.analyticAt z₀).analyticOrderAt_eq_zero.mpr hQ_nz
      have hS0 : analyticOrderAt S z₀ = 0 :=
        (hS_diff.analyticAt z₀).analyticOrderAt_eq_zero.mpr hS_nz
      simp [analyticOrderNatAt, hQ0, hS0]
  obtain ⟨D, hD_diff, hD_nz, hQ_factor⟩ := exists_entire_quotient_of_order_eq
    Q.differentiable hS_diff hreal.apply_I_ne_zero hS_real hord_all
  obtain ⟨c₀, hc₀_pos, hsq⟩ := exists_square_sequence_sinProd_lower_bound hα
  obtain ⟨M_Q, hMQ0, hMQ⟩ := Q.exists_freq_bound
  let C_Q : ℝ := ∑' ω : ℝ, ‖Q.coeff ω‖
  have hCQ0 : 0 ≤ C_Q := tsum_nonneg fun _ ↦ norm_nonneg _
  have hQ_growth : ∀ z : ℂ, ‖(Q : ℂ → ℂ) z‖ ≤ C_Q * Real.exp (2 * Real.pi * M_Q * |z.im|) := by
    intro z
    rw [DirichletSeries.eval_def]
    calc ‖∑' ω : ℝ, Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z)‖
        ≤ ∑' ω : ℝ, ‖Q.coeff ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z)‖ :=
          norm_tsum_le_tsum_norm (Q.summable_norm_term z)
      _ ≤ ∑' ω : ℝ, ‖Q.coeff ω‖ * Real.exp (2 * Real.pi * M_Q * |z.im|) := by
          refine (Q.summable_norm_term z).tsum_le_tsum (fun ω ↦ ?_)
            (Q.summable_norm_coeff.mul_right _)
          by_cases hω : Q.coeff ω = 0
          · simp [hω]
          · have hre : (2 * Real.pi * Complex.I * (ω : ℂ) * z).re = -2 * Real.pi * ω * z.im := by
              simp [Complex.mul_re, Complex.mul_im]
            rw [norm_mul, Complex.norm_exp, hre]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
            have hprod : -ω * z.im ≤ M_Q * |z.im| := by
              calc -ω * z.im ≤ |-ω * z.im| := le_abs_self _
                _ = |ω| * |z.im| := by rw [abs_mul, abs_neg]
                _ ≤ M_Q * |z.im| := mul_le_mul_of_nonneg_right (hMQ ω hω) (abs_nonneg z.im)
            nlinarith [Real.pi_pos]
      _ = C_Q * Real.exp (2 * Real.pi * M_Q * |z.im|) := tsum_mul_right
  have hexp : ∃ A B : ℝ, 0 < B ∧ ∀ z : ℂ, ‖D z‖ ≤ B * Real.exp (A * ‖z‖) := by
    refine ⟨2 * Real.pi * M_Q, (C_Q / c₀) * Real.exp (4 * Real.pi * M_Q) + 1, by positivity, ?_⟩
    intro z
    let n : ℕ := Nat.floor ‖z‖ + 1
    have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
    obtain ⟨R, hRn, hRn1, hR_sin⟩ := hsq n hn1
    have hR_pos : 0 < R := lt_of_le_of_lt (Nat.cast_nonneg n) hRn
    let U : Set ℂ := Set.Ioo (-R) R ×ℂ Set.Ioo (-R) R
    have hU_bdd : Bornology.IsBounded U :=
      (Metric.isBounded_Ioo (-R) R).reProdIm (Metric.isBounded_Ioo (-R) R)
    have hcl : closure U = Set.Icc (-R) R ×ℂ Set.Icc (-R) R := by
      rw [closure_reProdIm, closure_Ioo (by linarith)]
    have hz_cl : z ∈ closure U := by
      rw [hcl]
      have hz_lt_n : ‖z‖ < (n : ℝ) := by
        dsimp [n]
        push_cast
        exact Nat.lt_floor_add_one ‖z‖
      have hz_lt_R : ‖z‖ < R := hz_lt_n.trans hRn
      have hre_abs : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz_lt_R.le
      have him_abs : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz_lt_R.le
      exact ⟨abs_le.mp hre_abs, abs_le.mp him_abs⟩
    have hcoeff_nn : 0 ≤ 2 * Real.pi * M_Q := by positivity
    have hfrontier_bound : ∀ w ∈ frontier U,
        ‖D w‖ ≤ (C_Q / c₀) * Real.exp (2 * Real.pi * M_Q * R) := by
      intro w hw
      have hw_cl : w ∈ Set.Icc (-R) R ×ℂ Set.Icc (-R) R := hcl ▸ hw.1
      have hw_im : |w.im| ≤ R := abs_le.mpr hw_cl.2
      have hQw : ‖(Q : ℂ → ℂ) w‖ ≤ C_Q * Real.exp (2 * Real.pi * M_Q * R) := by
        refine (hQ_growth w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCQ0)
        exact mul_le_mul_of_nonneg_left hw_im hcoeff_nn
      have hSw : c₀ ≤ ‖S w‖ := hR_sin w hw
      have hQ_eq : ‖(Q : ℂ → ℂ) w‖ = ‖D w‖ * ‖S w‖ := by
        rw [hQ_factor w, norm_mul]
      calc ‖D w‖
          = ‖D w‖ * ‖S w‖ / ‖S w‖ := (mul_div_cancel_right₀ _ (by linarith)).symm
        _ = ‖(Q : ℂ → ℂ) w‖ / ‖S w‖ := by rw [← hQ_eq]
        _ ≤ (C_Q * Real.exp (2 * Real.pi * M_Q * R)) / c₀ :=
            div_le_div₀ (by positivity) hQw hc₀_pos hSw
        _ = (C_Q / c₀) * Real.exp (2 * Real.pi * M_Q * R) := by ring
    have hDz_le : ‖D z‖ ≤ (C_Q / c₀) * Real.exp (2 * Real.pi * M_Q * R) :=
      Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hD_diff.diffContOnCl
        hfrontier_bound hz_cl
    have hR_le_z2 : R ≤ ‖z‖ + 2 := by
      have hn_le : (n : ℝ) ≤ ‖z‖ + 1 := by
        dsimp [n]
        push_cast
        linarith [Nat.floor_le (norm_nonneg z)]
      linarith
    calc ‖D z‖
        ≤ (C_Q / c₀) * Real.exp (2 * Real.pi * M_Q * R) := hDz_le
      _ ≤ (C_Q / c₀) * Real.exp (2 * Real.pi * M_Q * (‖z‖ + 2)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hR_le_z2 hcoeff_nn
      _ = ((C_Q / c₀) * Real.exp (4 * Real.pi * M_Q)) *
            Real.exp (2 * Real.pi * M_Q * ‖z‖) := by
          have harg : 2 * Real.pi * M_Q * (‖z‖ + 2) =
              4 * Real.pi * M_Q + 2 * Real.pi * M_Q * ‖z‖ := by ring
          rw [harg, Real.exp_add]
          ring
      _ ≤ ((C_Q / c₀) * Real.exp (4 * Real.pi * M_Q) + 1) *
            Real.exp (2 * Real.pi * M_Q * ‖z‖) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hstrip : ∃ M : ℝ, ∀ t : ℝ, ‖D ((t : ℂ) + Complex.I)‖ ≤ M := by
    obtain ⟨M₁, hM₁0, hM₁⟩ := Q.norm_le_on_strip 1
    let c₁ : ℝ := ∏ j : Fin N, Real.sinh (α j)
    have hc₁_pos : 0 < c₁ := Finset.prod_pos fun j _ ↦ sinh_pos_of_pos (hα j)
    refine ⟨M₁ / c₁, fun t ↦ ?_⟩
    have hQt : ‖(Q : ℂ → ℂ) ((t : ℂ) + Complex.I)‖ ≤ M₁ := by
      refine hM₁ ((t : ℂ) + Complex.I) ?_
      simp
    have hSt : c₁ ≤ ‖S ((t : ℂ) + Complex.I)‖ := by
      dsimp only [S, sinProd, c₁]
      rw [norm_prod]
      refine finset_prod_le_prod_of_nonneg Finset.univ
        (fun j _ ↦ (sinh_pos_of_pos (hα j)).le) fun j _ ↦ ?_
      let w : ℂ := (α j : ℂ) * ((t : ℂ) + Complex.I) + (β j : ℂ)
      have hw_im : w.im = α j := by simp [w]
      calc Real.sinh (α j)
          = |Real.sinh w.im| := by
            rw [hw_im, abs_of_pos (sinh_pos_of_pos (hα j))]
        _ ≤ ‖sinFactor (α j) (β j) ((t : ℂ) + Complex.I)‖ := abs_sinh_im_le_norm_sin w
    have hQ_eq : ‖(Q : ℂ → ℂ) ((t : ℂ) + Complex.I)‖ =
        ‖D ((t : ℂ) + Complex.I)‖ * ‖S ((t : ℂ) + Complex.I)‖ := by
      rw [hQ_factor ((t : ℂ) + Complex.I), norm_mul]
    calc ‖D ((t : ℂ) + Complex.I)‖
        = ‖D ((t : ℂ) + Complex.I)‖ * ‖S ((t : ℂ) + Complex.I)‖ /
            ‖S ((t : ℂ) + Complex.I)‖ := (mul_div_cancel_right₀ _ (by linarith)).symm
      _ = ‖(Q : ℂ → ℂ) ((t : ℂ) + Complex.I)‖ / ‖S ((t : ℂ) + Complex.I)‖ := by rw [← hQ_eq]
      _ ≤ M₁ / c₁ := div_le_div₀ hM₁0 hQt hc₁_pos hSt
  obtain ⟨C, a, hD_repr⟩ :=
    exists_const_mul_cexp_of_expBound_stripBounded hD_diff hD_nz hexp hstrip
  refine ⟨C, a, N, α, β, fun z ↦ ?_⟩
  rw [hQ_factor z, hD_repr z]
  rfl

end Papers.arxiv_2411_07190

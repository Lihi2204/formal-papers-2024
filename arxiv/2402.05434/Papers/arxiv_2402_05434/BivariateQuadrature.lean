module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparna M. P., P. Paramanathan, "Bivariate
   Bernstein Fractal Interpolation and Numerical Integration on Triangular Domains",
   arXiv:2402.05434 (v1), https://arxiv.org/abs/2402.05434. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05434.TriangularPartition
public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Integral
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Bivariate Bernstein Fractal Interpolation Quadrature and Test Examples

Formalizes Sections 7 and 8 of Aparna M. P. and P. Paramanathan, *"Bivariate Bernstein Fractal
Interpolation and Numerical Integration on Triangular Domains"* (`arXiv:2402.05434v1`) under
standard Lean axioms:

1. **Affine triangle pullback and exact monomial integrals**:
   - Defines the standard right unit triangle `stdUnitTriangle` with vertices `(0, 0)`, `(1, 0)`,
     `(0, 1)`, establishes the Haar affine change-of-variables pullback
     `setIntegral_closedTriangle_affine_pullback` onto `stdUnitTriangle`, proves positivity of
     planar triangle area `volume_closedTriangle_pos`, and computes exact monomial double
     integrals on `stdUnitTriangle` via Fubini reduction.

2. **General `m`-th degree bivariate Bernstein FIF quadrature** (`Paper.tex`, Section 7):
   - Defines `bivBernsteinIntegral` and proves `setIntegral_bivFIF_eq_bivBernsteinIntegral`,
     expressing the double integral over `closedTriangle D` of any continuous bivariate fractal
     interpolation function satisfying the `m`-th degree Bernstein IFS recursion via
     `Dynamics.setIntegral_eq_div_of_functional_eq`.

3. **First- and second-degree closed-form bivariate quadrature formulas** (`Paper.tex`, Section 7,
   equations (26)–(27)):
   - Defines `bivBern1Integral` and proves `bivBernsteinIntegral_one_eq`.
   - Defines the repaired second-degree bivariate quadrature formula `bivBern2Integral`, proves
     `bivBernsteinIntegral_two_eq`, and refutes the printed minus signs on the `y^2` and `x y`
     terms in `printedBivBern2Integral` via `counterexample_printedBivBern2Integral`.

4. **Section 8 bivariate benchmark test functions and domains** (`Paper.tex`, Examples 8.1–8.4):
   - Defines `expBivEx1`, `trigCbrtBivEx2`, `matyasBivEx3`, and `himmelblauBivEx4` on their
     respective triangular domains, proves continuity (and positivity of `x^3 + y^3` on
     `trigCbrtBivTriangle2`), and proves the exact double integral evaluation
     `∫ p in closedTriangle matyasBivTriangle3, matyasBivEx3 p = 2600` (`integral_matyasBivEx3_eq`).

## Main declarations

- `Papers.arxiv_2402_05434.stdUnitTriangle`,
  `Papers.arxiv_2402_05434.setIntegral_closedTriangle_affine_pullback`,
  `Papers.arxiv_2402_05434.volume_closedTriangle_pos`
- `Papers.arxiv_2402_05434.bivBernsteinIntegral`,
  `Papers.arxiv_2402_05434.setIntegral_bivFIF_eq_bivBernsteinIntegral`
- `Papers.arxiv_2402_05434.bivBern1Integral`,
  `Papers.arxiv_2402_05434.bivBernsteinIntegral_one_eq`
- `Papers.arxiv_2402_05434.bivBern2Integral`,
  `Papers.arxiv_2402_05434.bivBernsteinIntegral_two_eq`,
  `Papers.arxiv_2402_05434.printedBivBern2Integral`,
  `Papers.arxiv_2402_05434.counterexample_printedBivBern2Integral`
- `Papers.arxiv_2402_05434.expBivEx1`, `Papers.arxiv_2402_05434.expBivTriangle1`,
  `Papers.arxiv_2402_05434.trigCbrtBivEx2`, `Papers.arxiv_2402_05434.trigCbrtBivTriangle2`,
  `Papers.arxiv_2402_05434.matyasBivEx3`, `Papers.arxiv_2402_05434.matyasBivTriangle3`,
  `Papers.arxiv_2402_05434.integral_matyasBivEx3_eq`,
  `Papers.arxiv_2402_05434.himmelblauBivEx4`, `Papers.arxiv_2402_05434.himmelblauBivTriangle4`

## Source correspondence

- `Paper.tex` (`arXiv:2402.05434v1`):
  - Section 7 `\label{M2}` (lines 644–666): `bivBernsteinIntegral`,
    `setIntegral_bivFIF_eq_bivBernsteinIntegral`
  - Section 7 equation (26) (lines 668–671): `bivBern1Integral`, `bivBernsteinIntegral_one_eq`
  - Section 7 equation (27) (lines 672–675): `bivBern2Integral`, `bivBernsteinIntegral_two_eq`,
    `printedBivBern2Integral`, `counterexample_printedBivBern2Integral`
  - Section 8 Example 8.1 (lines 678–724): `expBivEx1`, `expBivTriangle1`, `continuous_expBivEx1`
  - Section 8 Example 8.2 (lines 776–821): `trigCbrtBivEx2`, `trigCbrtBivTriangle2`,
    `continuousOn_trigCbrtBivEx2`
  - Section 8 Example 8.3 (lines 874–919): `matyasBivEx3`, `matyasBivTriangle3`,
    `continuous_matyasBivEx3`, `integral_matyasBivEx3_eq`
  - Section 8 Example 8.4 (lines 921–973): `himmelblauBivEx4`, `himmelblauBivTriangle4`,
    `continuous_himmelblauBivEx4`

## Formalization Notes

In `Paper.tex` line 675 (equation (27), `arXiv:2402.05434v1`), the subtracted quadratic integral is
printed as `-\sum_{n=1}^N \delta_n \iint_D [\alpha_{n7} K_n x^2 - \alpha_{n7} M_n y^2 -
\alpha_{n7} O_n x y]\,dx\,dy / (1 - \sum_{n=1}^N \delta_n \alpha_{n7})`, with minus signs instead
of plus signs on `\alpha_{n7} M_n y^2` and `\alpha_{n7} O_n x y` inside the subtracted bracket,
contradicting the subtraction of `\sum_{n=1}^N \delta_n \alpha_{n7} \iint_D B_2(h, u, v)\,du\,dv`
in `\label{M2}` (line 665). Disproved in `counterexample_printedBivBern2Integral` and repaired in
`bivBern2Integral`.
-/

public section

namespace Papers.arxiv_2402_05434

open Set Finset Dynamics MeasureTheory
open scoped BigOperators

/-! ### Part 1: Affine Triangle Pullback and Exact Monomial Integrals -/

section TriangleIntegrals

/-- Standard right unit triangle with vertices `(0, 0)`, `(1, 0)`, and `(0, 1)`. -/
noncomputable def stdUnitTriangle : Affine.Triangle ℝ (ℝ × ℝ) :=
  mkPlanarTriangle (0, 0) (1, 0) (0, 1) (by norm_num)

lemma stdUnitTriangle_def :
    stdUnitTriangle = mkPlanarTriangle (0, 0) (1, 0) (0, 1) (by norm_num) := by rfl

@[simp] lemma triangleDet_stdUnitTriangle : triangleDet stdUnitTriangle = 1 := by
  rw [triangleDet_eq]
  simp [stdUnitTriangle_def, mkPlanarTriangle_points]

private noncomputable def triAffineLinearMap (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun v :=
    (triAffineA11 D T * v.1 + triAffineA12 D T * v.2,
     triAffineA21 D T * v.1 + triAffineA22 D T * v.2)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

private noncomputable def triAffineCLM (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (triAffineLinearMap D T).toContinuousLinearMap

private noncomputable def triAffineShift (D T : Affine.Triangle ℝ (ℝ × ℝ)) : ℝ × ℝ :=
  (triAffineB1 D T, triAffineB2 D T)

private lemma triangleAffineEquiv_eq_clm_add (D T : Affine.Triangle ℝ (ℝ × ℝ)) (u : ℝ × ℝ) :
    triangleAffineEquiv D T u = triAffineCLM D T u + triAffineShift D T := by
  rw [triangleAffineEquiv_apply_eq_matrix]
  ext <;> simp [triAffineCLM, triAffineLinearMap, triAffineShift]

private lemma triAffineCLM_det (D T : Affine.Triangle ℝ (ℝ × ℝ)) :
    (triAffineCLM D T).det = triAffineDet D T := by
  have hmat := LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) (triAffineLinearMap D T)
  change LinearMap.det (triAffineLinearMap D T) = triAffineDet D T
  rw [← hmat, Matrix.det_fin_two, triAffineDet_def]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, triAffineLinearMap]

/-- Haar change-of-variables pullback of any set integral over `closedTriangle T` onto
`closedTriangle stdUnitTriangle`. -/
theorem setIntegral_closedTriangle_affine_pullback (T : Affine.Triangle ℝ (ℝ × ℝ))
    (g : ℝ × ℝ → ℝ) :
    ∫ p in closedTriangle T, g p =
      |triangleDet T| *
        ∫ q in closedTriangle stdUnitTriangle, g (triangleAffineEquiv stdUnitTriangle T q) := by
  have himg : (fun q ↦ triAffineCLM stdUnitTriangle T q + triAffineShift stdUnitTriangle T) ''
      closedTriangle stdUnitTriangle = closedTriangle T := by
    have hcongr : (fun q ↦ triAffineCLM stdUnitTriangle T q + triAffineShift stdUnitTriangle T) =
        triangleAffineEquiv stdUnitTriangle T :=
      funext fun q ↦ (triangleAffineEquiv_eq_clm_add stdUnitTriangle T q).symm
    rw [hcongr, image_triangleAffineEquiv_closedTriangle]
  have hinj : InjOn (fun q ↦ triAffineCLM stdUnitTriangle T q + triAffineShift stdUnitTriangle T)
      (closedTriangle stdUnitTriangle) := by
    intro x _ y _ hxy
    dsimp only at hxy
    rw [← triangleAffineEquiv_eq_clm_add, ← triangleAffineEquiv_eq_clm_add] at hxy
    exact (triangleAffineEquiv stdUnitTriangle T).injective hxy
  have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [← himg,
    setIntegral_image_affine_eq volume (isClosed_closedTriangle stdUnitTriangle).measurableSet
      (triAffineCLM stdUnitTriangle T) (triAffineShift stdUnitTriangle T) hinj g,
    triAffineCLM_det, triAffineDet_eq, triangleDet_stdUnitTriangle, div_one]
  simp_rw [← triangleAffineEquiv_eq_clm_add]

private lemma mem_closedTriangle_stdUnitTriangle_iff (q : ℝ × ℝ) :
    q ∈ closedTriangle stdUnitTriangle ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1 := by
  rw [mem_closedTriangle_iff]
  simp_rw [barycentricCoord_eq_det_div, triangleDet_stdUnitTriangle, div_one]
  obtain ⟨hb0, hb1, hb2⟩ := barycentricNumDet_eq stdUnitTriangle q
  have hp0 : stdUnitTriangle.points 0 = (0, 0) := by
    simp [stdUnitTriangle_def, mkPlanarTriangle_points]
  have hp1 : stdUnitTriangle.points 1 = (1, 0) := by
    simp [stdUnitTriangle_def, mkPlanarTriangle_points]
  have hp2 : stdUnitTriangle.points 2 = (0, 1) := by
    simp [stdUnitTriangle_def, mkPlanarTriangle_points]
  have hb0' : barycentricNumDet stdUnitTriangle q 0 = 1 - q.1 - q.2 := by
    rw [hb0, hp1, hp2]; ring
  have hb1' : barycentricNumDet stdUnitTriangle q 1 = q.1 := by
    rw [hb1, hp0, hp2]; ring
  have hb2' : barycentricNumDet stdUnitTriangle q 2 = q.2 := by
    rw [hb2, hp0, hp1]; ring
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rw [hb0'] at h0; rw [hb1'] at h1; rw [hb2'] at h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hq1, hq2, hq12⟩ j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hb0']; linarith
    · rw [hb1']; linarith
    · rw [hb2']; linarith

/-- Every nondegenerate planar triangle has strictly positive Lebesgue measure. -/
theorem volume_closedTriangle_pos (T : Affine.Triangle ℝ (ℝ × ℝ)) :
    0 < volume (closedTriangle T) := by
  have hunit_pos : 0 < volume (closedTriangle stdUnitTriangle) := by
    have hsub : Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (0 : ℝ) (1 / 3) ⊆ closedTriangle stdUnitTriangle := by
      intro q hq
      rw [mem_closedTriangle_stdUnitTriangle_iff]
      simp only [Set.mem_prod, Set.mem_Ioo] at hq
      exact ⟨hq.1.1.le, hq.2.1.le, by linarith [hq.1.2, hq.2.2]⟩
    have hopen : IsOpen (Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (0 : ℝ) (1 / 3)) :=
      isOpen_Ioo.prod isOpen_Ioo
    have hne : (Ioo (0 : ℝ) (1 / 3) ×ˢ Ioo (0 : ℝ) (1 / 3)).Nonempty :=
      ⟨(1 / 6, 1 / 6), by simp only [Set.mem_prod, Set.mem_Ioo]; norm_num⟩
    exact lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono hsub)
  have hunit_ne_top : volume (closedTriangle stdUnitTriangle) ≠ ⊤ :=
    (isCompact_closedTriangle stdUnitTriangle).measure_lt_top.ne
  have hunit_real_pos : 0 < volume.real (closedTriangle stdUnitTriangle) :=
    ENNReal.toReal_pos hunit_pos.ne' hunit_ne_top
  have hpull := setIntegral_closedTriangle_affine_pullback T (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hpull
  have hdet_pos : 0 < |triangleDet T| := abs_pos.mpr (triangleDet_ne_zero T)
  have hT_real_pos : 0 < volume.real (closedTriangle T) := by
    rw [hpull]
    exact mul_pos hdet_pos hunit_real_pos
  exact pos_iff_ne_zero.mpr fun hzero ↦ by
    simp [Measure.real, hzero] at hT_real_pos

private lemma integral_stdUnitTriangle_eq_iterated {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∫ q in closedTriangle stdUnitTriangle, g q =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..(1 - s), g (s, t) := by
  let S := closedTriangle stdUnitTriangle
  let B : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hS_meas : MeasurableSet S := (isClosed_closedTriangle stdUnitTriangle).measurableSet
  have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hsub : S ⊆ B := by
    intro q hq
    rw [mem_closedTriangle_stdUnitTriangle_iff] at hq
    exact ⟨⟨hq.1, by linarith⟩, ⟨hq.2.1, by linarith⟩⟩
  have h1 : ∫ q in S, g q = ∫ q in B, S.indicator g q := by
    rw [setIntegral_indicator hS_meas, inter_eq_self_of_subset_right hsub]
  have hint_B : IntegrableOn (S.indicator g) B (volume.prod volume) := by
    have hgB : IntegrableOn g B (volume.prod volume) := hg.continuousOn.integrableOn_compact hB_comp
    exact hgB.indicator hS_meas
  have h2 : ∫ q in B, S.indicator g q =
      ∫ s in Icc (0 : ℝ) 1, ∫ t in Icc (0 : ℝ) 1, S.indicator g (s, t) :=
    setIntegral_prod (S.indicator g) hint_B
  have hinner : ∀ s ∈ Icc (0 : ℝ) 1,
      (∫ t in Icc (0 : ℝ) 1, S.indicator g (s, t)) = ∫ t in (0 : ℝ)..(1 - s), g (s, t) := by
    intro s hs
    have hslice : {t : ℝ | (s, t) ∈ S} = Icc (0 : ℝ) (1 - s) := by
      ext t
      simp only [S, Set.mem_ofPred_eq, mem_closedTriangle_stdUnitTriangle_iff, Set.mem_Icc]
      constructor
      · intro h; exact ⟨h.2.1, by linarith⟩
      · intro h; exact ⟨hs.1, h.1, by linarith [hs.1, hs.2, h.1, h.2]⟩
    have hpre : (fun t : ℝ ↦ S.indicator g (s, t)) =
        (Icc (0 : ℝ) (1 - s)).indicator (fun t ↦ g (s, t)) := by
      ext t
      by_cases ht : t ∈ Icc (0 : ℝ) (1 - s)
      · have hst : (s, t) ∈ S := by rw [← hslice] at ht; exact ht
        simp [ht, hst]
      · have hst : (s, t) ∉ S := by rw [← hslice] at ht; exact ht
        simp [ht, hst]
    have hinter : Icc (0 : ℝ) 1 ∩ Icc (0 : ℝ) (1 - s) = Icc (0 : ℝ) (1 - s) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨⟨h.1, by linarith [hs.1, hs.2, h.1, h.2]⟩, h⟩
    rw [hpre, setIntegral_indicator measurableSet_Icc, hinter, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hs.2])]
  rw [h1, h2, setIntegral_congr_fun measurableSet_Icc hinner, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma integral_poly_one_sub (a b c d : ℝ) :
    ∫ s in (0 : ℝ)..1, (a + b * s + c * s ^ 2 + d * s ^ 3) =
      a + b / 2 + c / 3 + d / 4 := by
  have ha : IntervalIntegrable (fun _ : ℝ ↦ a) volume 0 1 := continuous_const.intervalIntegrable _ _
  have hb : IntervalIntegrable (fun s : ℝ ↦ b * s) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun s : ℝ ↦ c * s ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  have hd : IntervalIntegrable (fun s : ℝ ↦ d * s ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable _ _
  have h2 := integral_pow (a := (0 : ℝ)) (b := 1) 2
  have h3 := integral_pow (a := (0 : ℝ)) (b := 1) 3
  rw [intervalIntegral.integral_add ((ha.add hb).add hc) hd,
    intervalIntegral.integral_add (ha.add hb) hc,
    intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const_mul, h2,
    intervalIntegral.integral_const_mul, h3]
  norm_num
  ring

private lemma integral_inner_pow (s : ℝ) (k : ℕ) :
    ∫ t in (0 : ℝ)..(1 - s), t ^ k = (1 - s) ^ (k + 1) / (k + 1 : ℝ) := by
  have h := integral_pow (a := (0 : ℝ)) (b := 1 - s) k
  simp

/-- Exact area `∬_{Δ₀} 1 dx dy = 1 / 2` of `stdUnitTriangle`. -/
theorem integral_stdUnitTriangle_one :
    ∫ _ in closedTriangle stdUnitTriangle, (1 : ℝ) = 1 / 2 := by
  rw [integral_stdUnitTriangle_eq_iterated continuous_const]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have heq : (fun s : ℝ ↦ 1 - s) = fun s ↦ 1 + (-1) * s + 0 * s ^ 2 + 0 * s ^ 3 := by
    ext s; ring
  rw [heq, integral_poly_one_sub]
  norm_num

/-- Exact first-coordinate integral `∬_{Δ₀} x dx dy = 1 / 6` on `stdUnitTriangle`. -/
theorem integral_stdUnitTriangle_fst :
    ∫ q in closedTriangle stdUnitTriangle, q.1 = 1 / 6 := by
  rw [integral_stdUnitTriangle_eq_iterated continuous_fst]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have heq : (fun s : ℝ ↦ (1 - s) * s) = fun s ↦ 0 + 1 * s + (-1) * s ^ 2 + 0 * s ^ 3 := by
    ext s; ring
  rw [heq, integral_poly_one_sub]
  norm_num

/-- Exact second-coordinate integral `∬_{Δ₀} y dx dy = 1 / 6` on `stdUnitTriangle`. -/
theorem integral_stdUnitTriangle_snd :
    ∫ q in closedTriangle stdUnitTriangle, q.2 = 1 / 6 := by
  rw [integral_stdUnitTriangle_eq_iterated continuous_snd]
  simp only [integral_id, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have heq : (fun s : ℝ ↦ (1 - s) ^ 2 / 2) =
      fun s ↦ (1 / 2) + (-1) * s + (1 / 2) * s ^ 2 + 0 * s ^ 3 := by
    ext s; ring
  rw [heq, integral_poly_one_sub]
  norm_num

/-- Exact second-moment integral `∬_{Δ₀} x^2 dx dy = 1 / 12` on `stdUnitTriangle`. -/
theorem integral_stdUnitTriangle_fst_sq :
    ∫ q in closedTriangle stdUnitTriangle, q.1 ^ 2 = 1 / 12 := by
  have hcont : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2) := by fun_prop
  rw [integral_stdUnitTriangle_eq_iterated hcont]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have heq : (fun s : ℝ ↦ (1 - s) * s ^ 2) =
      fun s ↦ 0 + 0 * s + 1 * s ^ 2 + (-1) * s ^ 3 := by
    ext s; ring
  rw [heq, integral_poly_one_sub]
  norm_num

/-- Exact second-moment integral `∬_{Δ₀} y^2 dx dy = 1 / 12` on `stdUnitTriangle`. -/
theorem integral_stdUnitTriangle_snd_sq :
    ∫ q in closedTriangle stdUnitTriangle, q.2 ^ 2 = 1 / 12 := by
  have hcont : Continuous (fun q : ℝ × ℝ ↦ q.2 ^ 2) := by fun_prop
  rw [integral_stdUnitTriangle_eq_iterated hcont]
  have hinner : ∀ s : ℝ, (∫ t in (0 : ℝ)..(1 - s), t ^ 2) = (1 - s) ^ 3 / 3 := by
    intro s
    rw [integral_inner_pow s 2]
    norm_num
  simp_rw [hinner]
  have heq : (fun s : ℝ ↦ (1 - s) ^ 3 / 3) =
      fun s ↦ (1 / 3) + (-1) * s + 1 * s ^ 2 + (-1 / 3) * s ^ 3 := by
    ext s; ring
  rw [heq, integral_poly_one_sub]
  norm_num

/-- Exact mixed-moment integral `∬_{Δ₀} x y dx dy = 1 / 24` on `stdUnitTriangle`. -/
theorem integral_stdUnitTriangle_fst_mul_snd :
    ∫ q in closedTriangle stdUnitTriangle, q.1 * q.2 = 1 / 24 := by
  have hcont : Continuous (fun q : ℝ × ℝ ↦ q.1 * q.2) := by fun_prop
  rw [integral_stdUnitTriangle_eq_iterated hcont]
  have hinner : ∀ s : ℝ, (∫ t in (0 : ℝ)..(1 - s), s * t) = s * ((1 - s) ^ 2 / 2) := by
    intro s
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simp_rw [hinner]
  have heq : (fun s : ℝ ↦ s * ((1 - s) ^ 2 / 2)) =
      fun s ↦ 0 + (1 / 2) * s + (-1) * s ^ 2 + (1 / 2) * s ^ 3 := by
    ext s; ring
  rw [heq, integral_poly_one_sub]
  norm_num

private lemma integral_stdUnitTriangle_quad (a b c d e f : ℝ) :
    ∫ q in closedTriangle stdUnitTriangle,
      (a * q.1 ^ 2 + b * q.2 ^ 2 + c * q.1 * q.2 + d * q.1 + e * q.2 + f) =
      a * (1 / 12) + b * (1 / 12) + c * (1 / 24) + d * (1 / 6) + e * (1 / 6) + f * (1 / 2) := by
  let S := closedTriangle stdUnitTriangle
  have hcomp : IsCompact S := isCompact_closedTriangle stdUnitTriangle
  have ha : IntegrableOn (fun q : ℝ × ℝ ↦ a * q.1 ^ 2) S :=
    (continuous_const.mul (continuous_fst.pow 2)).continuousOn.integrableOn_compact hcomp
  have hb : IntegrableOn (fun q : ℝ × ℝ ↦ b * q.2 ^ 2) S :=
    (continuous_const.mul (continuous_snd.pow 2)).continuousOn.integrableOn_compact hcomp
  have hc : IntegrableOn (fun q : ℝ × ℝ ↦ c * (q.1 * q.2)) S :=
    (continuous_const.mul (continuous_fst.mul continuous_snd)).continuousOn.integrableOn_compact
      hcomp
  have hd : IntegrableOn (fun q : ℝ × ℝ ↦ d * q.1) S :=
    (continuous_const.mul continuous_fst).continuousOn.integrableOn_compact hcomp
  have he : IntegrableOn (fun q : ℝ × ℝ ↦ e * q.2) S :=
    (continuous_const.mul continuous_snd).continuousOn.integrableOn_compact hcomp
  have hf : IntegrableOn (fun _ : ℝ × ℝ ↦ f) S :=
    continuous_const.continuousOn.integrableOn_compact hcomp
  have h12 := integral_add ha hb
  have h123 := integral_add (ha.add hb) hc
  have h1234 := integral_add ((ha.add hb).add hc) hd
  have h12345 := integral_add (((ha.add hb).add hc).add hd) he
  have h123456 := integral_add ((((ha.add hb).add hc).add hd).add he) hf
  simp only [Pi.add_apply] at h12 h123 h1234 h12345 h123456
  have heq :
      (fun q : ℝ × ℝ ↦ a * q.1 ^ 2 + b * q.2 ^ 2 + c * q.1 * q.2 + d * q.1 + e * q.2 + f) =
      fun q ↦ ((((a * q.1 ^ 2 + b * q.2 ^ 2) + c * (q.1 * q.2)) + d * q.1) + e * q.2) + f := by
    ext q; ring
  rw [heq, h123456, h12345, h1234, h123, h12,
    integral_const_mul, integral_stdUnitTriangle_fst_sq,
    integral_const_mul, integral_stdUnitTriangle_snd_sq,
    integral_const_mul, integral_stdUnitTriangle_fst_mul_snd,
    integral_const_mul, integral_stdUnitTriangle_fst,
    integral_const_mul, integral_stdUnitTriangle_snd,
    setIntegral_const, smul_eq_mul]
  have h1 := integral_stdUnitTriangle_one
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [h1]
  ring

end TriangleIntegrals

/-! ### Part 2: General `m`-th Degree Bivariate Bernstein FIF Quadrature -/

section GeneralBivariateQuadrature

/-- Closed-form double integral `M₂` over `closedTriangle D` of the bivariate fractal
interpolation function constructed with the `m`-th degree Bernstein polynomial `B_m(h, u, v)`
in the IFS, matching equation `\label{M2}` in Section 7. -/
noncomputable def bivBernsteinIntegral {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (m : ℕ) : ℝ :=
  ((∑ n : Fin P.N,
      |P.subDetRatio n| * ∫ u in closedTriangle D, P.piecewiseAffine z (P.subAffineEquiv n u)) -
    ∑ n : Fin P.N,
      |P.subDetRatio n| * α n *
        ∫ u in closedTriangle D, triangleBernsteinApprox D m (P.piecewiseAffine z) u) /
    (1 - ∑ n : Fin P.N, |P.subDetRatio n| * α n)

lemma bivBernsteinIntegral_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (m : ℕ) :
    bivBernsteinIntegral P z α m =
      ((∑ n : Fin P.N,
          |P.subDetRatio n| *
            ∫ u in closedTriangle D, P.piecewiseAffine z (P.subAffineEquiv n u)) -
        ∑ n : Fin P.N,
          |P.subDetRatio n| * α n *
            ∫ u in closedTriangle D, triangleBernsteinApprox D m (P.piecewiseAffine z) u) /
        (1 - ∑ n : Fin P.N, |P.subDetRatio n| * α n) := by rfl

private lemma volume_inter_sub_eq_zero {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (hsub : Function.Injective P.sub) {n m : Fin P.N} (hnm : n ≠ m) :
    volume (closedTriangle (P.sub n) ∩ closedTriangle (P.sub m)) = 0 := by
  have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hex : ∃ j : Fin 3, (P.sub n).points j ≠ (P.sub m).points j := by
    by_contra! hall
    apply hsub.ne hnm
    exact Affine.Simplex.ext hall
  rcases hex with ⟨j, hj⟩
  have hrange_sub : ∃ a b : ℝ × ℝ,
      Set.range (P.sub n).points ∩ Set.range (P.sub m).points ⊆ Set.range ![a, b] := by
    have hpt : ∀ x ∈ Set.range (P.sub n).points ∩ Set.range (P.sub m).points,
        ∃ k : Fin 3, k ≠ j ∧ x = (P.sub n).points k := by
      rintro x ⟨⟨k, rfl⟩, ⟨l, hl⟩⟩
      have hkl : k = l := by
        have h1 := P.color_sub_points n k
        have h2 := P.color_sub_points m l
        rw [hl] at h2
        exact h1.symm.trans h2
      subst hkl
      refine ⟨k, ?_, rfl⟩
      intro hkj
      subst hkj
      exact hj hl.symm
    fin_cases j
    · refine ⟨(P.sub n).points 1, (P.sub n).points 2, fun x hx ↦ ?_⟩
      rcases hpt x hx with ⟨k, hkj, rfl⟩
      fin_cases k
      · exact absurd rfl hkj
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · refine ⟨(P.sub n).points 0, (P.sub n).points 2, fun x hx ↦ ?_⟩
      rcases hpt x hx with ⟨k, hkj, rfl⟩
      fin_cases k
      · exact ⟨0, rfl⟩
      · exact absurd rfl hkj
      · exact ⟨1, rfl⟩
    · refine ⟨(P.sub n).points 0, (P.sub n).points 1, fun x hx ↦ ?_⟩
      rcases hpt x hx with ⟨k, hkj, rfl⟩
      fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact absurd rfl hkj
  rcases hrange_sub with ⟨a, b, hab⟩
  let L : AffineSubspace ℝ (ℝ × ℝ) := affineSpan ℝ (Set.range ![a, b])
  have hsub_L : closedTriangle (P.sub n) ∩ closedTriangle (P.sub m) ⊆ (L : Set (ℝ × ℝ)) := by
    intro x hx
    have h1 := convexHull_mono hab (P.inter_sub_subset_convexHull n m hx)
    exact convexHull_subset_affineSpan (Set.range ![a, b]) h1
  have hL_ne_top : L ≠ ⊤ := by
    intro htop
    have hdir : L.direction = ⊤ := by rw [htop, AffineSubspace.direction_top]
    have hfin1 : Module.finrank ℝ L.direction ≤ 1 := by
      rw [direction_affineSpan]
      exact finrank_vectorSpan_range_le ℝ ![a, b] (by simp)
    have hfin2 : Module.finrank ℝ (⊤ : Submodule ℝ (ℝ × ℝ)) = 2 := by simp
    rw [hdir, hfin2] at hfin1
    omega
  exact measure_mono_null hsub_L (Measure.addHaar_affineSubspace volume L hL_ne_top)

/-- Exact double integral over `closedTriangle D` of any continuous bivariate fractal
interpolation function `f` satisfying the `m`-th degree Bernstein IFS recursion
`f(L_n(u)) = α_n f(u) + h(L_n(u)) - α_n B_m(h, u)` on `closedTriangle D`, matching `\label{M2}`
in Section 7. -/
theorem setIntegral_bivFIF_eq_bivBernsteinIntegral {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (hsub : Function.Injective P.sub) (z : (ℝ × ℝ) → ℝ)
    {α : Fin P.N → ℝ} (hα : IsRBVerticallyContractive α) (m : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (closedTriangle D))
    (hfunc : ∀ (n : Fin P.N), ∀ u ∈ closedTriangle D,
      f (P.subAffineEquiv n u) =
        α n * f u + P.piecewiseAffine z (P.subAffineEquiv n u) -
          α n * triangleBernsteinApprox D m (P.piecewiseAffine z) u) :
    ∫ x in closedTriangle D, f x = bivBernsteinIntegral P z α m := by
  have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let h := P.piecewiseAffine z
  let Bm := triangleBernsteinApprox D m h
  let A : Fin P.N → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun n ↦ triAffineCLM D (P.sub n)
  let b : Fin P.N → ℝ × ℝ := fun n ↦ triAffineShift D (P.sub n)
  let Q : Fin P.N → ℝ × ℝ → ℝ := fun n u ↦ h (P.subAffineEquiv n u) - α n * Bm u
  have hmap : ∀ n : Fin P.N,
      (fun u ↦ A n u + b n) = (P.subAffineEquiv n : ℝ × ℝ → ℝ × ℝ) := fun n ↦
    funext fun u ↦ by
      dsimp [A, b]
      rw [P.subAffineEquiv_def n]
      exact (triangleAffineEquiv_eq_clm_add D (P.sub n) u).symm
  have himg : ∀ n : Fin P.N,
      (fun u ↦ A n u + b n) '' closedTriangle D = closedTriangle (P.sub n) := by
    intro n
    rw [hmap n, P.image_subAffineEquiv_closedTriangle n]
  have hL_cont : ∀ n : Fin P.N, Continuous (P.subAffineEquiv n : ℝ × ℝ → ℝ × ℝ) := fun n ↦ by
    rw [← hmap n]
    exact (A n).continuous.add continuous_const
  have hL_maps : ∀ n : Fin P.N, MapsTo (P.subAffineEquiv n) (closedTriangle D) (closedTriangle D) :=
    fun n u hu ↦ by
      have hmem : P.subAffineEquiv n u ∈ closedTriangle (P.sub n) := by
        rw [← P.image_subAffineEquiv_closedTriangle n]
        exact mem_image_of_mem _ hu
      rw [← P.iUnion_sub]
      exact mem_iUnion.mpr ⟨n, hmem⟩
  have hQ_cont : ∀ n : Fin P.N, ContinuousOn (Q n) (closedTriangle D) := fun n ↦
    ((P.continuousOn_piecewiseAffine z).comp (hL_cont n).continuousOn (hL_maps n)).sub
      (continuous_const.mul (continuous_triangleBernsteinApprox D m h)).continuousOn
  have hdiv := setIntegral_eq_div_of_functional_eq volume
    (isClosed_closedTriangle D).measurableSet (volume_closedTriangle_pos D)
    (isCompact_closedTriangle D).measure_lt_top.ne
    A b
    (fun n x _ y _ hxy ↦ by rw [hmap n] at hxy; exact (P.subAffineEquiv n).injective hxy)
    (fun n ↦ by
      rw [himg n]
      exact (isClosed_closedTriangle (P.sub n)).measurableSet.nullMeasurableSet)
    (by simp_rw [himg]; exact P.iUnion_sub)
    (fun n k hnk ↦ by
      change AEDisjoint volume ((fun u ↦ A n u + b n) '' closedTriangle D)
        ((fun u ↦ A k u + b k) '' closedTriangle D)
      rw [himg n, himg k, AEDisjoint]
      exact volume_inter_sub_eq_zero P hsub hnk)
    hα.abs_lt_one
    (hf.integrableOn_compact (isCompact_closedTriangle D))
    (fun n ↦ (hQ_cont n).integrableOn_compact (isCompact_closedTriangle D))
    (fun n u hu ↦ by
      rw [show A n u + b n = P.subAffineEquiv n u from congrFun (hmap n) u]
      dsimp [Q, h, Bm]
      linarith [hfunc n u hu])
  rw [hdiv, bivBernsteinIntegral_def]
  have hdet_eq : ∀ n : Fin P.N, |(A n).det| = |P.subDetRatio n| := fun n ↦ by
    dsimp [A]
    rw [triAffineCLM_det, P.abs_triAffineDet_eq_abs_subDetRatio n]
  have hterm : ∀ n : Fin P.N,
      |(A n).det| * (∫ u in closedTriangle D, Q n u) =
        |P.subDetRatio n| * (∫ u in closedTriangle D, h (P.subAffineEquiv n u)) -
          |P.subDetRatio n| * α n * (∫ u in closedTriangle D, Bm u) := by
    intro n
    rw [hdet_eq n]
    have hint1 : IntegrableOn (fun u ↦ h (P.subAffineEquiv n u)) (closedTriangle D) :=
      ((P.continuousOn_piecewiseAffine z).comp (hL_cont n).continuousOn
        (hL_maps n)).integrableOn_compact (isCompact_closedTriangle D)
    have hint2 : IntegrableOn (fun u ↦ α n * Bm u) (closedTriangle D) :=
      (continuous_const.mul (continuous_triangleBernsteinApprox D m h)).continuousOn
        |>.integrableOn_compact (isCompact_closedTriangle D)
    dsimp [Q]
    rw [integral_sub hint1 hint2, integral_const_mul]
    ring
  simp_rw [hterm, hdet_eq, sum_sub_distrib]
  rfl

end GeneralBivariateQuadrature

/-! ### Part 3: Degree-1 and Degree-2 Closed-Form Bivariate Quadrature Formulas -/

section DegreeOneTwoBivariateQuadrature

/-- Closed-form double integral formula using the first-degree Bernstein polynomial in the
bivariate IFS over `closedTriangle D`, matching equation (26) in Section 7. -/
noncomputable def bivBern1Integral {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) : ℝ :=
  let hz := fun j : Fin 3 ↦ P.piecewiseAffine z (D.points j)
  let E := triBern1CoeffX D hz
  let G := triBern1CoeffY D hz
  let H := triBern1Const D hz
  (∑ n : Fin P.N, |P.subDetRatio n| *
    ∫ u in closedTriangle D,
      ((P.subInterpCoeffX z n - α n * E) * u.1 +
        (P.subInterpCoeffY z n - α n * G) * u.2 +
        (P.subInterpConst z n - α n * H))) /
    (1 - ∑ n : Fin P.N, |P.subDetRatio n| * α n)

lemma bivBern1Integral_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) :
    bivBern1Integral P z α =
      let hz := fun j : Fin 3 ↦ P.piecewiseAffine z (D.points j)
      let E := triBern1CoeffX D hz
      let G := triBern1CoeffY D hz
      let H := triBern1Const D hz
      (∑ n : Fin P.N, |P.subDetRatio n| *
        ∫ u in closedTriangle D,
          ((P.subInterpCoeffX z n - α n * E) * u.1 +
            (P.subInterpCoeffY z n - α n * G) * u.2 +
            (P.subInterpConst z n - α n * H))) /
        (1 - ∑ n : Fin P.N, |P.subDetRatio n| * α n) := by rfl

/-- Specialization of `bivBernsteinIntegral` to `m = 1`, proving equation (26) in Section 7. -/
theorem bivBernsteinIntegral_one_eq {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) :
    bivBernsteinIntegral P z α 1 = bivBern1Integral P z α := by
  rw [bivBernsteinIntegral_def, bivBern1Integral_def]
  dsimp only
  let hz := fun j : Fin 3 ↦ P.piecewiseAffine z (D.points j)
  let E := triBern1CoeffX D hz
  let G := triBern1CoeffY D hz
  let H := triBern1Const D hz
  have hS : MeasurableSet (closedTriangle D) := (isClosed_closedTriangle D).measurableSet
  have hcomp : IsCompact (closedTriangle D) := isCompact_closedTriangle D
  have hterm : ∀ n : Fin P.N,
      |P.subDetRatio n| * (∫ u in closedTriangle D, P.piecewiseAffine z (P.subAffineEquiv n u)) -
        |P.subDetRatio n| * α n *
          (∫ u in closedTriangle D, triangleBernsteinApprox D 1 (P.piecewiseAffine z) u) =
      |P.subDetRatio n| *
        ∫ u in closedTriangle D,
          ((P.subInterpCoeffX z n - α n * E) * u.1 +
            (P.subInterpCoeffY z n - α n * G) * u.2 +
            (P.subInterpConst z n - α n * H)) := by
    intro n
    let g₁ : ℝ × ℝ → ℝ := fun u ↦
      P.subInterpCoeffX z n * u.1 + P.subInterpCoeffY z n * u.2 + P.subInterpConst z n
    let g₂ : ℝ × ℝ → ℝ := fun u ↦ E * u.1 + G * u.2 + H
    have hcongr1 :
        (∫ u in closedTriangle D, P.piecewiseAffine z (P.subAffineEquiv n u)) =
          ∫ u in closedTriangle D, g₁ u :=
      setIntegral_congr_fun hS fun u hu ↦ P.piecewiseAffine_comp_subAffineEquiv z n hu
    have hcongr2 :
        (∫ u in closedTriangle D, triangleBernsteinApprox D 1 (P.piecewiseAffine z) u) =
          ∫ u in closedTriangle D, g₂ u := by
      refine setIntegral_congr_fun hS fun u _ ↦ ?_
      exact triangleBernsteinApprox_one_eq D (P.piecewiseAffine z) u
    have hint1 : IntegrableOn g₁ (closedTriangle D) :=
      (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
        continuous_const).continuousOn.integrableOn_compact hcomp
    have hint2 : IntegrableOn (fun u ↦ α n * g₂ u) (closedTriangle D) :=
      (continuous_const.mul
        (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
          continuous_const)).continuousOn.integrableOn_compact hcomp
    rw [hcongr1, hcongr2, mul_assoc |P.subDetRatio n| (α n), ← integral_const_mul (α n),
      ← mul_sub, ← integral_sub hint1 hint2]
    congr 1
    refine setIntegral_congr_fun hS fun u _ ↦ ?_
    dsimp [g₁, g₂]
    ring
  rw [← sum_sub_distrib]
  simp_rw [hterm]
  dsimp only

/-- Parameterized degree-2 bivariate quadrature combination with quadratic signs `sY` and `sXY`. -/
noncomputable def bivBern2QuadAux {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (sY sXY : ℝ) : ℝ :=
  let h := P.piecewiseAffine z
  let hz := fun j : Fin 3 ↦ h (D.points j)
  let hm := triMidpointWeights D h
  let K := triBern2CoeffXX D hz hm
  let M := triBern2CoeffYY D hz hm
  let O := triBern2CoeffXY D hz hm
  let Pc := triBern2CoeffX D hz hm
  let Tc := triBern2CoeffY D hz hm
  let U := triBern2Const D hz hm
  ((∑ n : Fin P.N, |P.subDetRatio n| *
      ∫ u in closedTriangle D,
        ((P.subInterpCoeffX z n - α n * Pc) * u.1 +
          (P.subInterpCoeffY z n - α n * Tc) * u.2 +
          (P.subInterpConst z n - α n * U))) -
    ∑ n : Fin P.N, |P.subDetRatio n| *
      ∫ u in closedTriangle D,
        (α n * K * u.1 ^ 2 + sY * (α n * M * u.2 ^ 2) + sXY * (α n * O * u.1 * u.2))) /
    (1 - ∑ n : Fin P.N, |P.subDetRatio n| * α n)

lemma bivBern2QuadAux_def {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) (sY sXY : ℝ) :
    bivBern2QuadAux P z α sY sXY =
      let h := P.piecewiseAffine z
      let hz := fun j : Fin 3 ↦ h (D.points j)
      let hm := triMidpointWeights D h
      let K := triBern2CoeffXX D hz hm
      let M := triBern2CoeffYY D hz hm
      let O := triBern2CoeffXY D hz hm
      let Pc := triBern2CoeffX D hz hm
      let Tc := triBern2CoeffY D hz hm
      let U := triBern2Const D hz hm
      ((∑ n : Fin P.N, |P.subDetRatio n| *
          ∫ u in closedTriangle D,
            ((P.subInterpCoeffX z n - α n * Pc) * u.1 +
              (P.subInterpCoeffY z n - α n * Tc) * u.2 +
              (P.subInterpConst z n - α n * U))) -
        ∑ n : Fin P.N, |P.subDetRatio n| *
          ∫ u in closedTriangle D,
            (α n * K * u.1 ^ 2 + sY * (α n * M * u.2 ^ 2) + sXY * (α n * O * u.1 * u.2))) /
        (1 - ∑ n : Fin P.N, |P.subDetRatio n| * α n) := by rfl

/-- Repaired closed-form double integral formula using the second-degree Bernstein polynomial in
the bivariate IFS over `closedTriangle D`, correcting the signs on the `y^2` and `x y` terms in
equation (27) of Section 7. -/
noncomputable def bivBern2Integral {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) : ℝ :=
  bivBern2QuadAux P z α 1 1

lemma bivBern2Integral_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) :
    bivBern2Integral P z α = bivBern2QuadAux P z α 1 1 := by rfl

/-- Specialization of `bivBernsteinIntegral` to `m = 2`, establishing the repaired second-degree
bivariate quadrature identity `bivBern2Integral`. -/
theorem bivBernsteinIntegral_two_eq {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) :
    bivBernsteinIntegral P z α 2 = bivBern2Integral P z α := by
  rw [bivBernsteinIntegral_def, bivBern2Integral_def, bivBern2QuadAux_def]
  dsimp only
  let h := P.piecewiseAffine z
  let hz := fun j : Fin 3 ↦ h (D.points j)
  let hm := triMidpointWeights D h
  let K := triBern2CoeffXX D hz hm
  let M := triBern2CoeffYY D hz hm
  let O := triBern2CoeffXY D hz hm
  let Pc := triBern2CoeffX D hz hm
  let Tc := triBern2CoeffY D hz hm
  let U := triBern2Const D hz hm
  have hS : MeasurableSet (closedTriangle D) := (isClosed_closedTriangle D).measurableSet
  have hcomp : IsCompact (closedTriangle D) := isCompact_closedTriangle D
  have hterm : ∀ n : Fin P.N,
      |P.subDetRatio n| * (∫ u in closedTriangle D, P.piecewiseAffine z (P.subAffineEquiv n u)) -
        |P.subDetRatio n| * α n *
          (∫ u in closedTriangle D, triangleBernsteinApprox D 2 (P.piecewiseAffine z) u) =
      |P.subDetRatio n| *
          (∫ u in closedTriangle D,
            ((P.subInterpCoeffX z n - α n * Pc) * u.1 +
              (P.subInterpCoeffY z n - α n * Tc) * u.2 +
              (P.subInterpConst z n - α n * U))) -
        |P.subDetRatio n| *
          (∫ u in closedTriangle D,
            (α n * K * u.1 ^ 2 + 1 * (α n * M * u.2 ^ 2) + 1 * (α n * O * u.1 * u.2))) := by
    intro n
    let g₁ : ℝ × ℝ → ℝ := fun u ↦
      P.subInterpCoeffX z n * u.1 + P.subInterpCoeffY z n * u.2 + P.subInterpConst z n
    let g₂ : ℝ × ℝ → ℝ := fun u ↦
      K * u.1 ^ 2 + M * u.2 ^ 2 + O * u.1 * u.2 + Pc * u.1 + Tc * u.2 + U
    let gL : ℝ × ℝ → ℝ := fun u ↦
      (P.subInterpCoeffX z n - α n * Pc) * u.1 +
        (P.subInterpCoeffY z n - α n * Tc) * u.2 +
        (P.subInterpConst z n - α n * U)
    let gQ : ℝ × ℝ → ℝ := fun u ↦
      α n * K * u.1 ^ 2 + 1 * (α n * M * u.2 ^ 2) + 1 * (α n * O * u.1 * u.2)
    have hcongr1 :
        (∫ u in closedTriangle D, P.piecewiseAffine z (P.subAffineEquiv n u)) =
          ∫ u in closedTriangle D, g₁ u :=
      setIntegral_congr_fun hS fun u hu ↦ P.piecewiseAffine_comp_subAffineEquiv z n hu
    have hcongr2 :
        (∫ u in closedTriangle D, triangleBernsteinApprox D 2 (P.piecewiseAffine z) u) =
          ∫ u in closedTriangle D, g₂ u :=
      setIntegral_congr_fun hS fun u _ ↦ triangleBernsteinApprox_two_eq D h u
    have hint1 : IntegrableOn g₁ (closedTriangle D) :=
      (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
        continuous_const).continuousOn.integrableOn_compact hcomp
    have hint2 : IntegrableOn (fun u ↦ α n * g₂ u) (closedTriangle D) := by
      have hg2 : Continuous g₂ := by dsimp [g₂]; fun_prop
      exact (continuous_const.mul hg2).continuousOn.integrableOn_compact hcomp
    have hintL : IntegrableOn gL (closedTriangle D) := by
      have hgL : Continuous gL := by dsimp [gL]; fun_prop
      exact hgL.continuousOn.integrableOn_compact hcomp
    have hintQ : IntegrableOn gQ (closedTriangle D) := by
      have hgQ : Continuous gQ := by dsimp [gQ]; fun_prop
      exact hgQ.continuousOn.integrableOn_compact hcomp
    have hpt : ∀ u : ℝ × ℝ, g₁ u - α n * g₂ u = gL u - gQ u := by
      intro u; dsimp [g₁, g₂, gL, gQ]; ring
    rw [hcongr1, hcongr2, mul_assoc |P.subDetRatio n| (α n), ← integral_const_mul (α n),
      ← mul_sub, ← integral_sub hint1 hint2,
      setIntegral_congr_fun hS (fun u _ ↦ hpt u),
      integral_sub hintL hintQ, mul_sub]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  simp_rw [hterm]
  dsimp only

/-- Literal printed second-degree bivariate quadrature formula from `Paper.tex` line 675
(equation (27)), which prints `- \alpha_{n7} M_n y^2 - \alpha_{n7} O_n x y` inside the subtracted
quadratic integral. -/
noncomputable def printedBivBern2Integral {D : Affine.Triangle ℝ (ℝ × ℝ)}
    (P : TriangularPartition D) (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) : ℝ :=
  bivBern2QuadAux P z α (-1) (-1)

lemma printedBivBern2Integral_def {D : Affine.Triangle ℝ (ℝ × ℝ)} (P : TriangularPartition D)
    (z : (ℝ × ℝ) → ℝ) (α : Fin P.N → ℝ) :
    printedBivBern2Integral P z α = bivBern2QuadAux P z α (-1) (-1) := by rfl

private noncomputable def stdUnitSubTriangles : Fin 4 → Affine.Triangle ℝ (ℝ × ℝ)
  | 0 => mkPlanarTriangle (0, 0) (0, 1 / 2) (1 / 2, 0) (by norm_num)
  | 1 => mkPlanarTriangle (1 / 2, 1 / 2) (1, 0) (1 / 2, 0) (by norm_num)
  | 2 => mkPlanarTriangle (1 / 2, 1 / 2) (0, 1 / 2) (0, 1) (by norm_num)
  | 3 => mkPlanarTriangle (1 / 2, 1 / 2) (0, 1 / 2) (1 / 2, 0) (by norm_num)

private lemma stdUnitSubTriangles_0 :
    stdUnitSubTriangles 0 = mkPlanarTriangle (0, 0) (0, 1 / 2) (1 / 2, 0) (by norm_num) := rfl

private lemma stdUnitSubTriangles_1 :
    stdUnitSubTriangles 1 = mkPlanarTriangle (1 / 2, 1 / 2) (1, 0) (1 / 2, 0) (by norm_num) := rfl

private lemma stdUnitSubTriangles_2 :
    stdUnitSubTriangles 2 = mkPlanarTriangle (1 / 2, 1 / 2) (0, 1 / 2) (0, 1) (by norm_num) := rfl

private lemma stdUnitSubTriangles_3 :
    stdUnitSubTriangles 3 =
      mkPlanarTriangle (1 / 2, 1 / 2) (0, 1 / 2) (1 / 2, 0) (by norm_num) := rfl

private noncomputable def stdUnitColor (p : ℝ × ℝ) : Fin 3 :=
  if p = (0, 0) ∨ p = (1 / 2, 1 / 2) then 0
  else if p = (1, 0) ∨ p = (0, 1 / 2) then 1
  else 2

private lemma mem_closedTriangle_stdUnitSub_iff (q : ℝ × ℝ) :
    (q ∈ closedTriangle (stdUnitSubTriangles 0) ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1 / 2) ∧
    (q ∈ closedTriangle (stdUnitSubTriangles 1) ↔ 1 / 2 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1) ∧
    (q ∈ closedTriangle (stdUnitSubTriangles 2) ↔ 0 ≤ q.1 ∧ 1 / 2 ≤ q.2 ∧ q.1 + q.2 ≤ 1) ∧
    (q ∈ closedTriangle (stdUnitSubTriangles 3) ↔
      q.1 ≤ 1 / 2 ∧ q.2 ≤ 1 / 2 ∧ 1 / 2 ≤ q.1 + q.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_closedTriangle_iff]
    simp_rw [barycentricCoord_eq_det_div]
    obtain ⟨hb0, hb1, hb2⟩ := barycentricNumDet_eq (stdUnitSubTriangles 0) q
    have hdet : triangleDet (stdUnitSubTriangles 0) = -(1 / 4) := by
      rw [triangleDet_eq]; norm_num [stdUnitSubTriangles_0, mkPlanarTriangle_points]
    have hp0 : (stdUnitSubTriangles 0).points 0 = (0, 0) := by
      simp [stdUnitSubTriangles_0, mkPlanarTriangle_points]
    have hp1 : (stdUnitSubTriangles 0).points 1 = (0, 1 / 2) := by
      simp [stdUnitSubTriangles_0, mkPlanarTriangle_points]
    have hp2 : (stdUnitSubTriangles 0).points 2 = (1 / 2, 0) := by
      simp [stdUnitSubTriangles_0, mkPlanarTriangle_points]
    have hb0' : barycentricNumDet (stdUnitSubTriangles 0) q 0 =
        -(1 / 4) * (1 - 2 * q.1 - 2 * q.2) := by rw [hb0, hp1, hp2]; ring
    have hb1' : barycentricNumDet (stdUnitSubTriangles 0) q 1 = -(1 / 4) * (2 * q.2) := by
      rw [hb1, hp0, hp2]; ring
    have hb2' : barycentricNumDet (stdUnitSubTriangles 0) q 2 = -(1 / 4) * (2 * q.1) := by
      rw [hb2, hp0, hp1]; ring
    refine ⟨fun h ↦ ?_, fun ⟨hq1, hq2, hq12⟩ j ↦ ?_⟩
    · have h0 := h 0; have h1 := h 1; have h2 := h 2
      rw [hdet, hb0'] at h0; rw [hdet, hb1'] at h1; rw [hdet, hb2'] at h2
      exact ⟨by linarith, by linarith, by linarith⟩
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [hdet, hb0']; linarith
      · rw [hdet, hb1']; linarith
      · rw [hdet, hb2']; linarith
  · rw [mem_closedTriangle_iff]
    simp_rw [barycentricCoord_eq_det_div]
    obtain ⟨hb0, hb1, hb2⟩ := barycentricNumDet_eq (stdUnitSubTriangles 1) q
    have hdet : triangleDet (stdUnitSubTriangles 1) = -(1 / 4) := by
      rw [triangleDet_eq]; norm_num [stdUnitSubTriangles_1, mkPlanarTriangle_points]
    have hp0 : (stdUnitSubTriangles 1).points 0 = (1 / 2, 1 / 2) := by
      simp [stdUnitSubTriangles_1, mkPlanarTriangle_points]
    have hp1 : (stdUnitSubTriangles 1).points 1 = (1, 0) := by
      simp [stdUnitSubTriangles_1, mkPlanarTriangle_points]
    have hp2 : (stdUnitSubTriangles 1).points 2 = (1 / 2, 0) := by
      simp [stdUnitSubTriangles_1, mkPlanarTriangle_points]
    have hb0' : barycentricNumDet (stdUnitSubTriangles 1) q 0 = -(1 / 4) * (2 * q.2) := by
      rw [hb0, hp1, hp2]; ring
    have hb1' : barycentricNumDet (stdUnitSubTriangles 1) q 1 = -(1 / 4) * (2 * q.1 - 1) := by
      rw [hb1, hp0, hp2]; ring
    have hb2' : barycentricNumDet (stdUnitSubTriangles 1) q 2 =
        -(1 / 4) * (2 - 2 * q.1 - 2 * q.2) := by rw [hb2, hp0, hp1]; ring
    refine ⟨fun h ↦ ?_, fun ⟨hq1, hq2, hq12⟩ j ↦ ?_⟩
    · have h0 := h 0; have h1 := h 1; have h2 := h 2
      rw [hdet, hb0'] at h0; rw [hdet, hb1'] at h1; rw [hdet, hb2'] at h2
      exact ⟨by linarith, by linarith, by linarith⟩
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [hdet, hb0']; linarith
      · rw [hdet, hb1']; linarith
      · rw [hdet, hb2']; linarith
  · rw [mem_closedTriangle_iff]
    simp_rw [barycentricCoord_eq_det_div]
    obtain ⟨hb0, hb1, hb2⟩ := barycentricNumDet_eq (stdUnitSubTriangles 2) q
    have hdet : triangleDet (stdUnitSubTriangles 2) = -(1 / 4) := by
      rw [triangleDet_eq]; norm_num [stdUnitSubTriangles_2, mkPlanarTriangle_points]
    have hp0 : (stdUnitSubTriangles 2).points 0 = (1 / 2, 1 / 2) := by
      simp [stdUnitSubTriangles_2, mkPlanarTriangle_points]
    have hp1 : (stdUnitSubTriangles 2).points 1 = (0, 1 / 2) := by
      simp [stdUnitSubTriangles_2, mkPlanarTriangle_points]
    have hp2 : (stdUnitSubTriangles 2).points 2 = (0, 1) := by
      simp [stdUnitSubTriangles_2, mkPlanarTriangle_points]
    have hb0' : barycentricNumDet (stdUnitSubTriangles 2) q 0 = -(1 / 4) * (2 * q.1) := by
      rw [hb0, hp1, hp2]; ring
    have hb1' : barycentricNumDet (stdUnitSubTriangles 2) q 1 =
        -(1 / 4) * (2 - 2 * q.1 - 2 * q.2) := by rw [hb1, hp0, hp2]; ring
    have hb2' : barycentricNumDet (stdUnitSubTriangles 2) q 2 = -(1 / 4) * (2 * q.2 - 1) := by
      rw [hb2, hp0, hp1]; ring
    refine ⟨fun h ↦ ?_, fun ⟨hq1, hq2, hq12⟩ j ↦ ?_⟩
    · have h0 := h 0; have h1 := h 1; have h2 := h 2
      rw [hdet, hb0'] at h0; rw [hdet, hb1'] at h1; rw [hdet, hb2'] at h2
      exact ⟨by linarith, by linarith, by linarith⟩
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [hdet, hb0']; linarith
      · rw [hdet, hb1']; linarith
      · rw [hdet, hb2']; linarith
  · rw [mem_closedTriangle_iff]
    simp_rw [barycentricCoord_eq_det_div]
    obtain ⟨hb0, hb1, hb2⟩ := barycentricNumDet_eq (stdUnitSubTriangles 3) q
    have hdet : triangleDet (stdUnitSubTriangles 3) = 1 / 4 := by
      rw [triangleDet_eq]; norm_num [stdUnitSubTriangles_3, mkPlanarTriangle_points]
    have hp0 : (stdUnitSubTriangles 3).points 0 = (1 / 2, 1 / 2) := by
      simp [stdUnitSubTriangles_3, mkPlanarTriangle_points]
    have hp1 : (stdUnitSubTriangles 3).points 1 = (0, 1 / 2) := by
      simp [stdUnitSubTriangles_3, mkPlanarTriangle_points]
    have hp2 : (stdUnitSubTriangles 3).points 2 = (1 / 2, 0) := by
      simp [stdUnitSubTriangles_3, mkPlanarTriangle_points]
    have hb0' : barycentricNumDet (stdUnitSubTriangles 3) q 0 =
        (1 / 4) * (2 * q.1 + 2 * q.2 - 1) := by rw [hb0, hp1, hp2]; ring
    have hb1' : barycentricNumDet (stdUnitSubTriangles 3) q 1 = (1 / 4) * (1 - 2 * q.1) := by
      rw [hb1, hp0, hp2]; ring
    have hb2' : barycentricNumDet (stdUnitSubTriangles 3) q 2 = (1 / 4) * (1 - 2 * q.2) := by
      rw [hb2, hp0, hp1]; ring
    refine ⟨fun h ↦ ?_, fun ⟨hq1, hq2, hq12⟩ j ↦ ?_⟩
    · have h0 := h 0; have h1 := h 1; have h2 := h 2
      rw [hdet, hb0'] at h0; rw [hdet, hb1'] at h1; rw [hdet, hb2'] at h2
      exact ⟨by linarith, by linarith, by linarith⟩
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [hdet, hb0']; linarith
      · rw [hdet, hb1']; linarith
      · rw [hdet, hb2']; linarith

private lemma stdUnit_seg_mem_convexHull {a b x : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (ha : a ∈ S) (hb : b ∈ S) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (hx : w₁ • a + w₂ • b = x) :
    x ∈ convexHull ℝ S := by
  rw [← hx]
  exact convex_convexHull ℝ S (subset_convexHull ℝ S ha) (subset_convexHull ℝ S hb) hw₁ hw₂ hw

private noncomputable def stdUnitMidpointPartition : TriangularPartition stdUnitTriangle where
  N := 4
  hn := by omega
  sub := stdUnitSubTriangles
  color := stdUnitColor
  color_domain_points j := by
    fin_cases j <;> simp [stdUnitColor, stdUnitTriangle_def, mkPlanarTriangle_points]
  color_sub_points n j := by
    fin_cases n <;> fin_cases j <;>
      simp [stdUnitColor, stdUnitSubTriangles, mkPlanarTriangle_points]
  iUnion_sub := by
    ext x
    have hex4 : (∃ n : Fin 4, x ∈ closedTriangle (stdUnitSubTriangles n)) ↔
        x ∈ closedTriangle (stdUnitSubTriangles 0) ∨
        x ∈ closedTriangle (stdUnitSubTriangles 1) ∨
        x ∈ closedTriangle (stdUnitSubTriangles 2) ∨
        x ∈ closedTriangle (stdUnitSubTriangles 3) := by
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ ?_⟩
      · fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hn <;> simp [hn]
      · rcases h with h | h | h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
    rw [Set.mem_iUnion, hex4, mem_closedTriangle_stdUnitTriangle_iff]
    obtain ⟨hm0, hm1, hm2, hm3⟩ := mem_closedTriangle_stdUnitSub_iff x
    refine ⟨?_, ?_⟩
    · rintro (h0 | h1 | h2 | h3)
      · obtain ⟨a, b, c⟩ := hm0.mp h0; exact ⟨a, b, by linarith⟩
      · obtain ⟨a, b, c⟩ := hm1.mp h1; exact ⟨by linarith, b, c⟩
      · obtain ⟨a, b, c⟩ := hm2.mp h2; exact ⟨a, by linarith, c⟩
      · obtain ⟨a, b, c⟩ := hm3.mp h3; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hx1, hx2, hx12⟩
      by_cases h0 : x.1 + x.2 ≤ 1 / 2
      · exact Or.inl (hm0.mpr ⟨hx1, hx2, h0⟩)
      · by_cases h1 : 1 / 2 ≤ x.1
        · exact Or.inr (Or.inl (hm1.mpr ⟨h1, hx2, hx12⟩))
        · by_cases h2 : 1 / 2 ≤ x.2
          · exact Or.inr (Or.inr (Or.inl (hm2.mpr ⟨hx1, h2, hx12⟩)))
          · exact Or.inr (Or.inr (Or.inr (hm3.mpr ⟨by linarith, by linarith, by linarith⟩)))
  inter_sub_subset_convexHull n m x hx := by
    obtain ⟨hm0, hm1, hm2, hm3⟩ := mem_closedTriangle_stdUnitSub_iff x
    have hp02_0 : ((1 / 2 : ℝ), (0 : ℝ)) ∈ Set.range (stdUnitSubTriangles 0).points :=
      ⟨2, by simp [stdUnitSubTriangles_0, mkPlanarTriangle_points]⟩
    have hp01_0 : ((0 : ℝ), (1 / 2 : ℝ)) ∈ Set.range (stdUnitSubTriangles 0).points :=
      ⟨1, by simp [stdUnitSubTriangles_0, mkPlanarTriangle_points]⟩
    have hp12_1 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ Set.range (stdUnitSubTriangles 1).points :=
      ⟨0, by simp [stdUnitSubTriangles_1, mkPlanarTriangle_points]⟩
    have hp01_1 : ((1 / 2 : ℝ), (0 : ℝ)) ∈ Set.range (stdUnitSubTriangles 1).points :=
      ⟨2, by simp [stdUnitSubTriangles_1, mkPlanarTriangle_points]⟩
    have hp12_2 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ Set.range (stdUnitSubTriangles 2).points :=
      ⟨0, by simp [stdUnitSubTriangles_2, mkPlanarTriangle_points]⟩
    have hp02_2 : ((0 : ℝ), (1 / 2 : ℝ)) ∈ Set.range (stdUnitSubTriangles 2).points :=
      ⟨1, by simp [stdUnitSubTriangles_2, mkPlanarTriangle_points]⟩
    have hp12_3 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ Set.range (stdUnitSubTriangles 3).points :=
      ⟨0, by simp [stdUnitSubTriangles_3, mkPlanarTriangle_points]⟩
    have hp02_3 : ((0 : ℝ), (1 / 2 : ℝ)) ∈ Set.range (stdUnitSubTriangles 3).points :=
      ⟨1, by simp [stdUnitSubTriangles_3, mkPlanarTriangle_points]⟩
    have hp01_3 : ((1 / 2 : ℝ), (0 : ℝ)) ∈ Set.range (stdUnitSubTriangles 3).points :=
      ⟨2, by simp [stdUnitSubTriangles_3, mkPlanarTriangle_points]⟩
    rcases hx with ⟨hxn, hxm⟩
    fin_cases n <;> fin_cases m
    · rw [Set.inter_self, ← closedTriangle_eq_convexHull]; exact hxn
    · obtain ⟨a0, b0, c0⟩ := hm0.mp hxn; obtain ⟨a1, b1, c1⟩ := hm1.mp hxm
      have hx_eq : x = (1 / 2, 0) := Prod.ext (by linarith) (by linarith)
      rw [hx_eq]; exact subset_convexHull ℝ _ ⟨hp02_0, hp01_1⟩
    · obtain ⟨a0, b0, c0⟩ := hm0.mp hxn; obtain ⟨a2, b2, c2⟩ := hm2.mp hxm
      have hx_eq : x = (0, 1 / 2) := Prod.ext (by linarith) (by linarith)
      rw [hx_eq]; exact subset_convexHull ℝ _ ⟨hp01_0, hp02_2⟩
    · obtain ⟨a0, b0, c0⟩ := hm0.mp hxn; obtain ⟨a3, b3, c3⟩ := hm3.mp hxm
      refine stdUnit_seg_mem_convexHull ⟨hp01_0, hp02_3⟩ ⟨hp02_0, hp01_3⟩
        (w₁ := 2 * x.2) (w₂ := 2 * x.1) (by linarith) (by linarith) (by linarith) ?_
      ext <;> simp <;> linarith
    · obtain ⟨a1, b1, c1⟩ := hm1.mp hxn; obtain ⟨a0, b0, c0⟩ := hm0.mp hxm
      have hx_eq : x = (1 / 2, 0) := Prod.ext (by linarith) (by linarith)
      rw [hx_eq]; exact subset_convexHull ℝ _ ⟨hp01_1, hp02_0⟩
    · rw [Set.inter_self, ← closedTriangle_eq_convexHull]; exact hxn
    · obtain ⟨a1, b1, c1⟩ := hm1.mp hxn; obtain ⟨a2, b2, c2⟩ := hm2.mp hxm
      have hx_eq : x = (1 / 2, 1 / 2) := Prod.ext (by linarith) (by linarith)
      rw [hx_eq]; exact subset_convexHull ℝ _ ⟨hp12_1, hp12_2⟩
    · obtain ⟨a1, b1, c1⟩ := hm1.mp hxn; obtain ⟨a3, b3, c3⟩ := hm3.mp hxm
      refine stdUnit_seg_mem_convexHull ⟨hp12_1, hp12_3⟩ ⟨hp01_1, hp01_3⟩
        (w₁ := 2 * x.2) (w₂ := 1 - 2 * x.2) (by linarith) (by linarith) (by linarith) ?_
      ext <;> simp <;> linarith
    · obtain ⟨a2, b2, c2⟩ := hm2.mp hxn; obtain ⟨a0, b0, c0⟩ := hm0.mp hxm
      have hx_eq : x = (0, 1 / 2) := Prod.ext (by linarith) (by linarith)
      rw [hx_eq]; exact subset_convexHull ℝ _ ⟨hp02_2, hp01_0⟩
    · obtain ⟨a2, b2, c2⟩ := hm2.mp hxn; obtain ⟨a1, b1, c1⟩ := hm1.mp hxm
      have hx_eq : x = (1 / 2, 1 / 2) := Prod.ext (by linarith) (by linarith)
      rw [hx_eq]; exact subset_convexHull ℝ _ ⟨hp12_2, hp12_1⟩
    · rw [Set.inter_self, ← closedTriangle_eq_convexHull]; exact hxn
    · obtain ⟨a2, b2, c2⟩ := hm2.mp hxn; obtain ⟨a3, b3, c3⟩ := hm3.mp hxm
      refine stdUnit_seg_mem_convexHull ⟨hp12_2, hp12_3⟩ ⟨hp02_2, hp02_3⟩
        (w₁ := 2 * x.1) (w₂ := 1 - 2 * x.1) (by linarith) (by linarith) (by linarith) ?_
      ext <;> simp <;> linarith
    · obtain ⟨a3, b3, c3⟩ := hm3.mp hxn; obtain ⟨a0, b0, c0⟩ := hm0.mp hxm
      refine stdUnit_seg_mem_convexHull ⟨hp02_3, hp01_0⟩ ⟨hp01_3, hp02_0⟩
        (w₁ := 2 * x.2) (w₂ := 2 * x.1) (by linarith) (by linarith) (by linarith) ?_
      ext <;> simp <;> linarith
    · obtain ⟨a3, b3, c3⟩ := hm3.mp hxn; obtain ⟨a1, b1, c1⟩ := hm1.mp hxm
      refine stdUnit_seg_mem_convexHull ⟨hp12_3, hp12_1⟩ ⟨hp01_3, hp01_1⟩
        (w₁ := 2 * x.2) (w₂ := 1 - 2 * x.2) (by linarith) (by linarith) (by linarith) ?_
      ext <;> simp <;> linarith
    · obtain ⟨a3, b3, c3⟩ := hm3.mp hxn; obtain ⟨a2, b2, c2⟩ := hm2.mp hxm
      refine stdUnit_seg_mem_convexHull ⟨hp12_3, hp12_2⟩ ⟨hp02_3, hp02_2⟩
        (w₁ := 2 * x.1) (w₂ := 1 - 2 * x.1) (by linarith) (by linarith) (by linarith) ?_
      ext <;> simp <;> linarith
    · rw [Set.inter_self, ← closedTriangle_eq_convexHull]; exact hxn

private lemma stdUnitMidpointPartition_eval :
    let z : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2
    let α : Fin stdUnitMidpointPartition.N → ℝ := fun _ ↦ 1 / 2
    IsRBVerticallyContractive α ∧
      bivBernsteinIntegral stdUnitMidpointPartition z α 2 = 1 / 12 ∧
      printedBivBern2Integral stdUnitMidpointPartition z α = 1 / 6 ∧
      printedBivBern2Integral stdUnitMidpointPartition z α ≠
        bivBernsteinIntegral stdUnitMidpointPartition z α 2 := by
  intro z α
  have hα : IsRBVerticallyContractive α :=
    isRBVerticallyContractive_iff.mpr fun _ ↦ by norm_num [α]
  have hval_m01 : stdUnitMidpointPartition.piecewiseAffine z
      ((1 / 2 : ℝ) • (stdUnitTriangle.points 0 + stdUnitTriangle.points 1)) = 0 := by
    have hm : ((1 / 2 : ℝ) • (stdUnitTriangle.points 0 + stdUnitTriangle.points 1)) =
        (stdUnitMidpointPartition.sub 0).points 2 := by
      change ((1 / 2 : ℝ) • (stdUnitTriangle.points 0 + stdUnitTriangle.points 1)) =
        (stdUnitSubTriangles 0).points 2
      simp only [stdUnitTriangle_def, stdUnitSubTriangles_0, mkPlanarTriangle_points,
        Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
      ext <;> norm_num
    rw [hm, stdUnitMidpointPartition.piecewiseAffine_vertex]
    change z ((stdUnitSubTriangles 0).points 2) = 0
    simp only [stdUnitSubTriangles_0, mkPlanarTriangle_points, Function.comp_apply,
      Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, z]
    norm_num
  have hval_m02 : stdUnitMidpointPartition.piecewiseAffine z
      ((1 / 2 : ℝ) • (stdUnitTriangle.points 0 + stdUnitTriangle.points 2)) = 1 / 4 := by
    have hm : ((1 / 2 : ℝ) • (stdUnitTriangle.points 0 + stdUnitTriangle.points 2)) =
        (stdUnitMidpointPartition.sub 0).points 1 := by
      change ((1 / 2 : ℝ) • (stdUnitTriangle.points 0 + stdUnitTriangle.points 2)) =
        (stdUnitSubTriangles 0).points 1
      simp only [stdUnitTriangle_def, stdUnitSubTriangles_0, mkPlanarTriangle_points,
        Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail]
      ext <;> norm_num
    rw [hm, stdUnitMidpointPartition.piecewiseAffine_vertex]
    change z ((stdUnitSubTriangles 0).points 1) = 1 / 4
    simp only [stdUnitSubTriangles_0, mkPlanarTriangle_points, Matrix.cons_val_zero,
      Matrix.cons_val_one, z]
    norm_num
  have hval_m12 : stdUnitMidpointPartition.piecewiseAffine z
      ((1 / 2 : ℝ) • (stdUnitTriangle.points 1 + stdUnitTriangle.points 2)) = 1 / 4 := by
    have hm : ((1 / 2 : ℝ) • (stdUnitTriangle.points 1 + stdUnitTriangle.points 2)) =
        (stdUnitMidpointPartition.sub 1).points 0 := by
      change ((1 / 2 : ℝ) • (stdUnitTriangle.points 1 + stdUnitTriangle.points 2)) =
        (stdUnitSubTriangles 1).points 0
      simp only [stdUnitTriangle_def, stdUnitSubTriangles_1, mkPlanarTriangle_points,
        Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
      ext <;> norm_num
    rw [hm, stdUnitMidpointPartition.piecewiseAffine_vertex]
    change z ((stdUnitSubTriangles 1).points 0) = 1 / 4
    simp only [stdUnitSubTriangles_1, mkPlanarTriangle_points, Matrix.cons_val_zero, z]
    norm_num
  have hdet_sub : ∀ k : Fin stdUnitMidpointPartition.N,
      |stdUnitMidpointPartition.subDetRatio k| = 1 / 4 := by
    intro k
    rw [TriangularPartition.subDetRatio_def, triangleDet_eq]
    dsimp only [stdUnitMidpointPartition]
    fin_cases k <;>
      simp [stdUnitSubTriangles, mkPlanarTriangle_points] <;>
      norm_num
  have hcoeff0 : stdUnitMidpointPartition.subInterpCoeffX z 0 = 1 / 4 ∧
      stdUnitMidpointPartition.subInterpCoeffY z 0 = 0 ∧
      stdUnitMidpointPartition.subInterpConst z 0 = 0 := by
    rw [TriangularPartition.subInterpCoeffX_def, TriangularPartition.subInterpCoeffY_def,
      TriangularPartition.subInterpConst_def, triBern1CoeffX_def, triBern1CoeffY_def,
      triBern1Const_def, triangleDet_eq]
    have hs : stdUnitMidpointPartition.sub 0 = stdUnitSubTriangles 0 := rfl
    rw [hs, stdUnitSubTriangles_0]
    refine ⟨?_, ?_, ?_⟩ <;> simp [stdUnitTriangle_def, mkPlanarTriangle_points, z]; norm_num
  have hcoeff1 : stdUnitMidpointPartition.subInterpCoeffX z 1 = -1 / 4 ∧
      stdUnitMidpointPartition.subInterpCoeffY z 1 = -1 / 4 ∧
      stdUnitMidpointPartition.subInterpConst z 1 = 1 / 4 := by
    rw [TriangularPartition.subInterpCoeffX_def, TriangularPartition.subInterpCoeffY_def,
      TriangularPartition.subInterpConst_def, triBern1CoeffX_def, triBern1CoeffY_def,
      triBern1Const_def, triangleDet_eq]
    have hs : stdUnitMidpointPartition.sub 1 = stdUnitSubTriangles 1 := rfl
    rw [hs, stdUnitSubTriangles_1]
    refine ⟨?_, ?_, ?_⟩ <;> simp [stdUnitTriangle_def, mkPlanarTriangle_points, z] <;> norm_num
  have hcoeff2 : stdUnitMidpointPartition.subInterpCoeffX z 2 = 0 ∧
      stdUnitMidpointPartition.subInterpCoeffY z 2 = 3 / 4 ∧
      stdUnitMidpointPartition.subInterpConst z 2 = 1 / 4 := by
    rw [TriangularPartition.subInterpCoeffX_def, TriangularPartition.subInterpCoeffY_def,
      TriangularPartition.subInterpConst_def, triBern1CoeffX_def, triBern1CoeffY_def,
      triBern1Const_def, triangleDet_eq]
    have hs : stdUnitMidpointPartition.sub 2 = stdUnitSubTriangles 2 := rfl
    rw [hs, stdUnitSubTriangles_2]
    refine ⟨?_, ?_, ?_⟩ <;> simp [stdUnitTriangle_def, mkPlanarTriangle_points, z] <;> norm_num
  have hcoeff3 : stdUnitMidpointPartition.subInterpCoeffX z 3 = 0 ∧
      stdUnitMidpointPartition.subInterpCoeffY z 3 = -1 / 4 ∧
      stdUnitMidpointPartition.subInterpConst z 3 = 1 / 4 := by
    rw [TriangularPartition.subInterpCoeffX_def, TriangularPartition.subInterpCoeffY_def,
      TriangularPartition.subInterpConst_def, triBern1CoeffX_def, triBern1CoeffY_def,
      triBern1Const_def, triangleDet_eq]
    have hs : stdUnitMidpointPartition.sub 3 = stdUnitSubTriangles 3 := rfl
    rw [hs, stdUnitSubTriangles_3]
    refine ⟨?_, ?_, ?_⟩ <;> simp [stdUnitTriangle_def, mkPlanarTriangle_points, z] <;> norm_num
  have hsum4 : ∀ f : Fin stdUnitMidpointPartition.N → ℝ,
      (∑ n, f n) = f 0 + f 1 + f 2 + f 3 :=
    fun f ↦ Fin.sum_univ_four (fun i : Fin 4 ↦ f i)
  have hKMO :
      let h := stdUnitMidpointPartition.piecewiseAffine z
      let hz := fun j : Fin 3 ↦ h (stdUnitTriangle.points j)
      let hm := triMidpointWeights stdUnitTriangle h
      triBern2CoeffXX stdUnitTriangle hz hm = 0 ∧
      triBern2CoeffYY stdUnitTriangle hz hm = 1 / 2 ∧
      triBern2CoeffXY stdUnitTriangle hz hm = 0 ∧
      triBern2CoeffX stdUnitTriangle hz hm = 0 ∧
      triBern2CoeffY stdUnitTriangle hz hm = 1 / 2 ∧
      triBern2Const stdUnitTriangle hz hm = 0 := by
    dsimp only
    have hv :
        (fun j : Fin 3 ↦ stdUnitMidpointPartition.piecewiseAffine z (stdUnitTriangle.points j)) =
        fun j : Fin 3 ↦ z (stdUnitTriangle.points j) := by
      ext j; exact stdUnitMidpointPartition.piecewiseAffine_domain_vertex z j
    have hm_eq : triMidpointWeights stdUnitTriangle (stdUnitMidpointPartition.piecewiseAffine z) =
        ![0, 1 / 2, 1 / 2] := by
      rw [triMidpointWeights_def, hval_m01, hval_m02, hval_m12]; norm_num
    rw [hv, hm_eq]
    simp only [triBern2CoeffXX_def, triBern2CoeffYY_def, triBern2CoeffXY_def,
      triBern2CoeffX_def, triBern2CoeffY_def, triBern2Const_def, triangleDet_stdUnitTriangle]
    simp only [z, stdUnitTriangle_def, mkPlanarTriangle_points, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨hK, hM, hO, hPc, hTc, hU⟩ := hKMO
  have hlin_sum :
      (∑ n : Fin stdUnitMidpointPartition.N, |stdUnitMidpointPartition.subDetRatio n| *
        ∫ u in closedTriangle stdUnitTriangle,
          ((stdUnitMidpointPartition.subInterpCoeffX z n - α n *
              triBern2CoeffX stdUnitTriangle
                (fun j ↦ stdUnitMidpointPartition.piecewiseAffine z (stdUnitTriangle.points j))
                (triMidpointWeights stdUnitTriangle
                  (stdUnitMidpointPartition.piecewiseAffine z))) * u.1 +
            (stdUnitMidpointPartition.subInterpCoeffY z n - α n *
              triBern2CoeffY stdUnitTriangle
                (fun j ↦ stdUnitMidpointPartition.piecewiseAffine z (stdUnitTriangle.points j))
                (triMidpointWeights stdUnitTriangle
                  (stdUnitMidpointPartition.piecewiseAffine z))) * u.2 +
            (stdUnitMidpointPartition.subInterpConst z n - α n *
              triBern2Const stdUnitTriangle
                (fun j ↦ stdUnitMidpointPartition.piecewiseAffine z (stdUnitTriangle.points j))
                (triMidpointWeights stdUnitTriangle
                  (stdUnitMidpointPartition.piecewiseAffine z))))) = 1 / 16 := by
    rw [hPc, hTc, hU, hsum4]
    have hint_lin : ∀ a b c : ℝ,
        (∫ u in closedTriangle stdUnitTriangle, a * u.1 + b * u.2 + c) = a / 6 + b / 6 + c / 2 := by
      intro a b c
      have hq := integral_stdUnitTriangle_quad 0 0 0 a b c
      have heq : (fun u : ℝ × ℝ ↦ a * u.1 + b * u.2 + c) =
          fun u ↦ 0 * u.1 ^ 2 + 0 * u.2 ^ 2 + 0 * u.1 * u.2 + a * u.1 + b * u.2 + c := by
        ext u; ring
      rw [heq, hq]; ring
    simp only [hdet_sub, hcoeff0.1, hcoeff0.2.1, hcoeff0.2.2,
      hcoeff1.1, hcoeff1.2.1, hcoeff1.2.2, hcoeff2.1, hcoeff2.2.1, hcoeff2.2.2,
      hcoeff3.1, hcoeff3.2.1, hcoeff3.2.2, α]
    norm_num only
    rw [hint_lin, hint_lin, hint_lin, hint_lin]
    norm_num
  have hden : (1 - ∑ n : Fin stdUnitMidpointPartition.N,
      |stdUnitMidpointPartition.subDetRatio n| * α n) = 1 / 2 := by
    rw [hsum4]
    simp only [hdet_sub, α]
    norm_num
  have haux_eval : ∀ s : ℝ,
      bivBern2QuadAux stdUnitMidpointPartition z α s s = (1 / 16 - s * (1 / 48)) / (1 / 2) := by
    intro s
    rw [bivBern2QuadAux_def]
    dsimp only
    rw [hlin_sum, hden, hK, hM, hO, hsum4]
    have hq_int : ∀ n : Fin stdUnitMidpointPartition.N,
        (∫ u in closedTriangle stdUnitTriangle,
          (α n * 0 * u.1 ^ 2 + s * (α n * (1 / 2) * u.2 ^ 2) +
            s * (α n * 0 * u.1 * u.2))) = s * (1 / 48) := by
      intro n
      have hq := integral_stdUnitTriangle_quad 0 (s * (1 / 4)) 0 0 0 0
      have heq : (fun u : ℝ × ℝ ↦
          α n * 0 * u.1 ^ 2 + s * (α n * (1 / 2) * u.2 ^ 2) +
            s * (α n * 0 * u.1 * u.2)) =
          fun u ↦
            0 * u.1 ^ 2 + (s * (1 / 4)) * u.2 ^ 2 + 0 * u.1 * u.2 + 0 * u.1 + 0 * u.2 + 0 := by
        ext u; dsimp [α]; ring
      rw [heq, hq]; ring
    simp only [hdet_sub, hq_int]
    ring
  have hval2 : bivBernsteinIntegral stdUnitMidpointPartition z α 2 = 1 / 12 := by
    rw [bivBernsteinIntegral_two_eq, bivBern2Integral_def, haux_eval]
    norm_num
  have hvalp : printedBivBern2Integral stdUnitMidpointPartition z α = 1 / 6 := by
    rw [printedBivBern2Integral_def, haux_eval]
    norm_num
  exact ⟨hα, hval2, hvalp, by rw [hval2, hvalp]; norm_num⟩

/-- Counterexample refuting the literal printed sign on the `y^2` term in equation (27)
(`Paper.tex` line 675): on `stdUnitTriangle` with the 4-subtriangle 3-colored midpoint partition
`P`, `z (x, y) = y^2`, and `α_n = 1 / 2`, `bivBernsteinIntegral P z α 2 = 1 / 12`, whereas
`printedBivBern2Integral P z α = 1 / 6`. -/
theorem counterexample_printedBivBern2Integral :
    ∃ (D : Affine.Triangle ℝ (ℝ × ℝ)) (P : TriangularPartition D)
      (z : ℝ × ℝ → ℝ) (α : Fin P.N → ℝ),
      IsRBVerticallyContractive α ∧
        bivBernsteinIntegral P z α 2 = 1 / 12 ∧
        printedBivBern2Integral P z α = 1 / 6 ∧
        printedBivBern2Integral P z α ≠ bivBernsteinIntegral P z α 2 := by
  obtain ⟨hα, hval2, hvalp, hne⟩ := stdUnitMidpointPartition_eval
  exact ⟨stdUnitTriangle, stdUnitMidpointPartition, fun p ↦ p.2 ^ 2, fun _ ↦ 1 / 2,
    hα, hval2, hvalp, hne⟩

end DegreeOneTwoBivariateQuadrature

/-! ### Part 4: Section 8 Benchmark Test Functions and Domains -/

section BenchmarkExamples

/-- Exponential benchmark test function `f(x, y) = y e^{2.5 x + 0.6 y}` from Section 8,
Example 8.1 (`Paper.tex` line 679). -/
noncomputable def expBivEx1 (p : ℝ × ℝ) : ℝ :=
  p.2 * Real.exp ((5 / 2 : ℝ) * p.1 + (3 / 5 : ℝ) * p.2)

lemma expBivEx1_def :
    expBivEx1 = fun p : ℝ × ℝ ↦ p.2 * Real.exp ((5 / 2 : ℝ) * p.1 + (3 / 5 : ℝ) * p.2) := by rfl

@[simp] lemma expBivEx1_apply (p : ℝ × ℝ) :
    expBivEx1 p = p.2 * Real.exp ((5 / 2 : ℝ) * p.1 + (3 / 5 : ℝ) * p.2) := by rfl

/-- Triangular domain with vertices `(0, 0)`, `(1, 0)`, `(0.5, 1)` for Example 8.1 (`Paper.tex`
line 679). -/
noncomputable def expBivTriangle1 : Affine.Triangle ℝ (ℝ × ℝ) :=
  mkPlanarTriangle (0, 0) (1, 0) (1 / 2, 1) (by norm_num)

lemma expBivTriangle1_def :
    expBivTriangle1 = mkPlanarTriangle (0, 0) (1, 0) (1 / 2, 1) (by norm_num) := by rfl

/-- Global continuity of `expBivEx1`. -/
@[fun_prop] theorem continuous_expBivEx1 : Continuous expBivEx1 := by
  rw [expBivEx1_def]
  fun_prop

/-- Trigonometric-cube-root benchmark test function
`f(x, y) = (cos(π x / 4) + sin(π y / 4)) / (x^3 + y^3)^{1/3}` from Section 8, Example 8.2
(`Paper.tex` line 777). -/
noncomputable def trigCbrtBivEx2 (p : ℝ × ℝ) : ℝ :=
  (Real.cos (Real.pi * p.1 / 4) + Real.sin (Real.pi * p.2 / 4)) /
    Real.rpow (p.1 ^ 3 + p.2 ^ 3) (1 / 3)

lemma trigCbrtBivEx2_def :
    trigCbrtBivEx2 = fun p : ℝ × ℝ ↦
      (Real.cos (Real.pi * p.1 / 4) + Real.sin (Real.pi * p.2 / 4)) /
        Real.rpow (p.1 ^ 3 + p.2 ^ 3) (1 / 3) := by rfl

@[simp] lemma trigCbrtBivEx2_apply (p : ℝ × ℝ) :
    trigCbrtBivEx2 p =
      (Real.cos (Real.pi * p.1 / 4) + Real.sin (Real.pi * p.2 / 4)) /
        Real.rpow (p.1 ^ 3 + p.2 ^ 3) (1 / 3) := by rfl

/-- Triangular domain with vertices `(1.5, 1.5)`, `(2, 1.5)`, `(1.75, 2)` for Example 8.2
(`Paper.tex` line 777). -/
noncomputable def trigCbrtBivTriangle2 : Affine.Triangle ℝ (ℝ × ℝ) :=
  mkPlanarTriangle (3 / 2, 3 / 2) (2, 3 / 2) (7 / 4, 2) (by norm_num)

lemma trigCbrtBivTriangle2_def :
    trigCbrtBivTriangle2 =
      mkPlanarTriangle (3 / 2, 3 / 2) (2, 3 / 2) (7 / 4, 2) (by norm_num) := by rfl

/-- Strict positivity `0 < p.1 ^ 3 + p.2 ^ 3` on `closedTriangle trigCbrtBivTriangle2`. -/
theorem pos_cube_sum_on_trigCbrtBivTriangle2 {p : ℝ × ℝ}
    (hp : p ∈ closedTriangle trigCbrtBivTriangle2) :
    0 < p.1 ^ 3 + p.2 ^ 3 := by
  rw [mem_closedTriangle_iff] at hp
  have hsum : trigCbrtBivTriangle2.barycentricCoord p 0 +
      trigCbrtBivTriangle2.barycentricCoord p 1 +
      trigCbrtBivTriangle2.barycentricCoord p 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_barycentricCoord_triangle trigCbrtBivTriangle2 p
  have hrecon :
      trigCbrtBivTriangle2.barycentricCoord p 0 • trigCbrtBivTriangle2.points 0 +
        trigCbrtBivTriangle2.barycentricCoord p 1 • trigCbrtBivTriangle2.points 1 +
        trigCbrtBivTriangle2.barycentricCoord p 2 • trigCbrtBivTriangle2.points 2 = p := by
    simpa [Fin.sum_univ_three, add_assoc] using
      sum_barycentricCoord_smul_points trigCbrtBivTriangle2 p
  have hp1 : p.1 =
      trigCbrtBivTriangle2.barycentricCoord p 0 * (3 / 2) +
        trigCbrtBivTriangle2.barycentricCoord p 1 * 2 +
        trigCbrtBivTriangle2.barycentricCoord p 2 * (7 / 4) := by
    have h := congrArg Prod.fst hrecon
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, trigCbrtBivTriangle2_def,
      mkPlanarTriangle_points, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at h
    exact h.symm
  have hp2 : p.2 =
      trigCbrtBivTriangle2.barycentricCoord p 0 * (3 / 2) +
        trigCbrtBivTriangle2.barycentricCoord p 1 * (3 / 2) +
        trigCbrtBivTriangle2.barycentricCoord p 2 * 2 := by
    have h := congrArg Prod.snd hrecon
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, trigCbrtBivTriangle2_def,
      mkPlanarTriangle_points, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at h
    exact h.symm
  have hx_pos : 0 < p.1 := by linarith [hp 0, hp 1, hp 2]
  have hy_pos : 0 < p.2 := by linarith [hp 0, hp 1, hp 2]
  positivity

/-- Continuity of `trigCbrtBivEx2` on `closedTriangle trigCbrtBivTriangle2`. -/
theorem continuousOn_trigCbrtBivEx2 :
    ContinuousOn trigCbrtBivEx2 (closedTriangle trigCbrtBivTriangle2) := by
  intro p hp
  have hnum : ContinuousAt
      (fun q : ℝ × ℝ ↦ Real.cos (Real.pi * q.1 / 4) + Real.sin (Real.pi * q.2 / 4)) p := by
    fun_prop
  have hbase : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 ^ 3 + q.2 ^ 3) p := by fun_prop
  have hden : ContinuousAt (fun q : ℝ × ℝ ↦ Real.rpow (q.1 ^ 3 + q.2 ^ 3) (1 / 3)) p :=
    hbase.rpow_const (Or.inl (pos_cube_sum_on_trigCbrtBivTriangle2 hp).ne')
  have hden_ne : Real.rpow (p.1 ^ 3 + p.2 ^ 3) (1 / 3) ≠ 0 :=
    (Real.rpow_pos_of_pos (pos_cube_sum_on_trigCbrtBivTriangle2 hp) _).ne'
  exact (hnum.div hden hden_ne).continuousWithinAt

/-- Matyas quadratic benchmark test function `f(x, y) = 0.26 (x^2 + y^2) - 0.48 x y` from
Section 8, Example 8.3 (`Paper.tex` line 876). -/
noncomputable def matyasBivEx3 (p : ℝ × ℝ) : ℝ :=
  (13 / 50 : ℝ) * (p.1 ^ 2 + p.2 ^ 2) - (12 / 25 : ℝ) * p.1 * p.2

lemma matyasBivEx3_def :
    matyasBivEx3 = fun p : ℝ × ℝ ↦
      (13 / 50 : ℝ) * (p.1 ^ 2 + p.2 ^ 2) - (12 / 25 : ℝ) * p.1 * p.2 := by rfl

@[simp] lemma matyasBivEx3_apply (p : ℝ × ℝ) :
    matyasBivEx3 p = (13 / 50 : ℝ) * (p.1 ^ 2 + p.2 ^ 2) - (12 / 25 : ℝ) * p.1 * p.2 := by rfl

/-- Triangular domain with vertices `(-10, -10)`, `(10, -10)`, `(0, 10)` for Example 8.3
(`Paper.tex` line 877). -/
def matyasBivTriangle3 : Affine.Triangle ℝ (ℝ × ℝ) :=
  mkPlanarTriangle (-10, -10) (10, -10) (0, 10) (by norm_num)

lemma matyasBivTriangle3_def :
    matyasBivTriangle3 = mkPlanarTriangle (-10, -10) (10, -10) (0, 10) (by norm_num) := by rfl

/-- Global continuity of `matyasBivEx3`. -/
@[fun_prop] theorem continuous_matyasBivEx3 : Continuous matyasBivEx3 := by
  rw [matyasBivEx3_def]
  fun_prop

/-- Exact analytical double integral `∬_D (0.26 (x^2 + y^2) - 0.48 x y) dx dy = 2600` for
Example 8.3 (`Paper.tex` Table 3, line 896). -/
theorem integral_matyasBivEx3_eq :
    ∫ p in closedTriangle matyasBivTriangle3, matyasBivEx3 p = 2600 := by
  rw [setIntegral_closedTriangle_affine_pullback matyasBivTriangle3 matyasBivEx3]
  have hdet : |triangleDet matyasBivTriangle3| = 400 := by
    rw [triangleDet_eq]
    norm_num [matyasBivTriangle3_def, mkPlanarTriangle_points]
  have hpull_eq :
      (fun q : ℝ × ℝ ↦ matyasBivEx3 (triangleAffineEquiv stdUnitTriangle matyasBivTriangle3 q)) =
      fun q ↦ 104 * q.1 ^ 2 + 34 * q.2 ^ 2 + (-88) * q.1 * q.2 + (-8) * q.1 + (-12) * q.2 + 4 := by
    ext q
    rw [triangleAffineEquiv_apply_eq_matrix, matyasBivEx3_apply]
    simp only [triAffineA11_def, triAffineA12_def, triAffineA21_def, triAffineA22_def,
      triAffineB1_def, triAffineB2_def, triBern1CoeffX_def, triBern1CoeffY_def,
      triBern1Const_def, triangleDet_stdUnitTriangle, div_one]
    simp only [stdUnitTriangle_def, matyasBivTriangle3_def, mkPlanarTriangle_points,
      Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    ring
  rw [hdet, hpull_eq, integral_stdUnitTriangle_quad]
  norm_num

/-- Himmelblau quartic benchmark test function `f(x, y) = (x^2 + y - 11)^2 + (x + y^2 - 7)^2`
from Section 8, Example 8.4 (`Paper.tex` line 923). -/
def himmelblauBivEx4 (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 + p.2 - 11) ^ 2 + (p.1 + p.2 ^ 2 - 7) ^ 2

lemma himmelblauBivEx4_def :
    himmelblauBivEx4 = fun p : ℝ × ℝ ↦
      (p.1 ^ 2 + p.2 - 11) ^ 2 + (p.1 + p.2 ^ 2 - 7) ^ 2 := by rfl

@[simp] lemma himmelblauBivEx4_apply (p : ℝ × ℝ) :
    himmelblauBivEx4 p = (p.1 ^ 2 + p.2 - 11) ^ 2 + (p.1 + p.2 ^ 2 - 7) ^ 2 := by rfl

/-- Triangular domain with vertices `(-5, -5)`, `(5, -5)`, `(0, 5)` for Example 8.4
(`Paper.tex` line 924). -/
def himmelblauBivTriangle4 : Affine.Triangle ℝ (ℝ × ℝ) :=
  mkPlanarTriangle (-5, -5) (5, -5) (0, 5) (by norm_num)

lemma himmelblauBivTriangle4_def :
    himmelblauBivTriangle4 = mkPlanarTriangle (-5, -5) (5, -5) (0, 5) (by norm_num) := by rfl

/-- Global continuity of `himmelblauBivEx4`. -/
@[fun_prop] theorem continuous_himmelblauBivEx4 : Continuous himmelblauBivEx4 := by
  rw [himmelblauBivEx4_def]
  fun_prop

end BenchmarkExamples

end Papers.arxiv_2402_05434

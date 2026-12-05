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

public import Papers.arxiv_2402_05434.BernsteinApproximation
public import PaperLib.Dynamics.IteratedFunctionSystem.FractalInterpolation.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Univariate Bernstein Fractal Interpolation Quadrature and Test Examples

Formalizes Sections 4 and 5 of Aparna M. P. and P. Paramanathan, *"Bivariate Bernstein Fractal
Interpolation and Numerical Integration on Triangular Domains"* (`arXiv:2402.05434v1`) under
standard Lean axioms:

1. **General `m`-th degree Bernstein FIF quadrature** (`Paper.tex`, Section 4):
   - Defines `univBernsteinIntegral` and proves
     `intervalIntegral_univariateFIF_eq_univBernsteinIntegral`,
     expressing the definite integral over `[p₀, p_M]` of any continuous univariate fractal
     interpolation function satisfying the `m`-th degree Bernstein IFS recursion via
     `Dynamics.intervalIntegral_eq_div_of_functional_eq`.

2. **First- and second-degree closed-form quadrature formulas** (`Paper.tex`, Section 4,
   `\label{Intbern1}` and `\label{Intbern2}`):
   - Defines `univBern1Integral` and proves `univBernsteinIntegral_one_eq`.
   - Defines the repaired second-degree quadrature formula `univBern2Integral`, proves
     `univBernsteinIntegral_two_eq`, and refutes the printed positive sign on the cubic term in
     `printedUnivBern2Integral` via `counterexample_printedUnivBern2Integral`.

3. **Weierstrass-type oscillatory test functions** (`Paper.tex`, Section 5, Examples 5.1–5.3):
   - Defines `weierstrassEx1`, `weierstrassEx2`, and `weierstrassEx3`, proves geometric series
     summability (`summable_weierstrassEx1_series`, `summable_weierstrassEx2_series`,
     `summable_weierstrassEx3_series`) and continuity, evaluates the exact integrals
     `∫ t in (-1)..1, weierstrassEx2 t = 17 / 5` (`integral_weierstrassEx2_eq`) and
     `∫ t in (-1)..1, weierstrassEx3 t = 17 / 5` (`integral_weierstrassEx3_eq`) by oddness of the
     sine series, and establishes exact closed-form quadrature identities on the `M = 5` uniform
     partition of `[-1, 1]` (`example_5_2_5_3_quadrature`).

## Main declarations

- `Papers.arxiv_2402_05434.univBernsteinIntegral`,
  `Papers.arxiv_2402_05434.intervalIntegral_univariateFIF_eq_univBernsteinIntegral`
- `Papers.arxiv_2402_05434.univBern1Integral`,
  `Papers.arxiv_2402_05434.univBernsteinIntegral_one_eq`
- `Papers.arxiv_2402_05434.univBern2Integral`,
  `Papers.arxiv_2402_05434.univBernsteinIntegral_two_eq`,
  `Papers.arxiv_2402_05434.printedUnivBern2Integral`,
  `Papers.arxiv_2402_05434.counterexample_printedUnivBern2Integral`
- `Papers.arxiv_2402_05434.weierstrassEx1`,
  `Papers.arxiv_2402_05434.weierstrassEx2`,
  `Papers.arxiv_2402_05434.weierstrassEx3`,
  `Papers.arxiv_2402_05434.integral_weierstrassEx2_eq`,
  `Papers.arxiv_2402_05434.integral_weierstrassEx3_eq`,
  `Papers.arxiv_2402_05434.example_5_2_5_3_quadrature`

## Source correspondence

- `Paper.tex` (`arXiv:2402.05434v1`):
  - `\label{integral1}` (lines 394–416): `univBernsteinIntegral`,
    `intervalIntegral_univariateFIF_eq_univBernsteinIntegral`
  - `\label{Intbern1}` (lines 418–422): `univBern1Integral`, `univBernsteinIntegral_one_eq`
  - `\label{Intbern2}` (lines 424–435): `univBern2Integral`, `univBernsteinIntegral_two_eq`,
    `printedUnivBern2Integral`, `counterexample_printedUnivBern2Integral`
  - Section 5 Examples 5.1–5.3 (lines 439–453): `weierstrassEx1`, `weierstrassEx2`,
    `weierstrassEx3`, `summable_weierstrassEx1_series`, `summable_weierstrassEx2_series`,
    `summable_weierstrassEx3_series`, `integral_weierstrassEx2_eq`, `integral_weierstrassEx3_eq`,
    `example_5_2_5_3_quadrature`

## Formalization Notes

In `Paper.tex` line 434 (`\label{Intbern2}`, `arXiv:2402.05434v1`), the cubic term
`((p_N^3 - p_1^3)/3) ∑ α_i a_i c_i / (1 - ∑ a_i α_i)` is printed with a `+` sign rather than `-`,
contradicting the subtraction of `∑ α_i a_i ∫_{p_1}^{p_N} B_2(g, p) dp` in `\label{integral1}`
(line 415). Disproved in `counterexample_printedUnivBern2Integral` and repaired in
`univBern2Integral`.
-/

public section

namespace Papers.arxiv_2402_05434

open Set Finset Polynomial Dynamics MeasureTheory
open scoped BigOperators

/-! ### Part 1: General `m`-th degree univariate Bernstein FIF quadrature -/

section GeneralQuadrature

/-- Closed-form definite integral `M₁` over `[p₀, p_M]` of the univariate fractal interpolation
function generated with the `m`-th degree Bernstein polynomial `B_m(g, t)` in the IFS,
corresponding to equation `integral1` in Section 4. -/
noncomputable def univBernsteinIntegral {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) : ℝ :=
  ((∑ i : Fin M, fifScaleCoeff p i *
      ∫ t in p 0..p (Fin.last M), piecewiseLinearInterp hp q (fifSubMap p i t)) -
    ∑ i : Fin M, α i * fifScaleCoeff p i *
      ∫ t in p 0..p (Fin.last M),
        intervalBernsteinApprox (p 0) (p (Fin.last M)) m (piecewiseLinearInterp hp q) t) /
    (1 - ∑ i : Fin M, α i * fifScaleCoeff p i)

lemma univBernsteinIntegral_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) (m : ℕ) :
    univBernsteinIntegral hp q α m =
      ((∑ i : Fin M, fifScaleCoeff p i *
          ∫ t in p 0..p (Fin.last M), piecewiseLinearInterp hp q (fifSubMap p i t)) -
        ∑ i : Fin M, α i * fifScaleCoeff p i *
          ∫ t in p 0..p (Fin.last M),
            intervalBernsteinApprox (p 0) (p (Fin.last M)) m (piecewiseLinearInterp hp q) t) /
        (1 - ∑ i : Fin M, α i * fifScaleCoeff p i) := by rfl

private lemma continuous_intervalBernsteinApprox_aux (a b : ℝ) (m : ℕ) (f : ℝ → ℝ) :
    Continuous (intervalBernsteinApprox a b m f) := by
  have heq : intervalBernsteinApprox a b m f =
      fun x ↦ ∑ ν ∈ range (m + 1),
        f (if m = 0 then a else a + (ν : ℝ) / m * (b - a)) * intervalBernstein a b m ν x :=
    funext fun x ↦ intervalBernsteinApprox_apply a b m f x
  rw [heq]
  induction range (m + 1) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert ν s hν ih =>
    simp_rw [sum_insert hν]
    exact (continuous_const.mul (continuous_intervalBernstein a b m ν)).add ih

/-- Exact definite integral over `[p₀, p_M]` of any continuous univariate fractal interpolation
function `ψ` satisfying the `m`-th degree Bernstein IFS recursion
`ψ(S_i(t)) = α_i ψ(t) + g(S_i(t)) - α_i B_m(g, t)` on `[p₀, p_M]`, matching equation `integral1`
in Section 4. -/
theorem intervalIntegral_univariateFIF_eq_univBernsteinIntegral {M : ℕ} [NeZero M]
    {p : Fin (M + 1) → ℝ} (hp : StrictMono p) (q : Fin (M + 1) → ℝ) {α : Fin M → ℝ}
    (hα : IsRBVerticallyContractive α) (m : ℕ) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc (p 0) (p (Fin.last M))))
    (hfunc : ∀ i : Fin M, ∀ t ∈ Icc (p 0) (p (Fin.last M)),
      ψ (fifSubMap p i t) = α i * ψ t + piecewiseLinearInterp hp q (fifSubMap p i t) -
        α i * intervalBernsteinApprox (p 0) (p (Fin.last M)) m (piecewiseLinearInterp hp q) t) :
    ∫ t in p 0..p (Fin.last M), ψ t = univBernsteinIntegral hp q α m := by
  have hle : p 0 ≤ p (Fin.last M) := hp.monotone (Fin.zero_le _)
  let g := piecewiseLinearInterp hp q
  let Bm := intervalBernsteinApprox (p 0) (p (Fin.last M)) m g
  let V : Fin M → ℝ → ℝ := fun i t ↦ g (fifSubMap p i t) - α i * Bm t
  have hg_cont : Continuous g := continuous_piecewiseLinearInterp hp q
  have hBm_cont : Continuous Bm := continuous_intervalBernsteinApprox_aux (p 0) (p (Fin.last M)) m g
  have hV_cont : ∀ i : Fin M, ContinuousOn (V i) (Icc (p 0) (p (Fin.last M))) := fun i ↦
    ((hg_cont.comp (continuous_fifSubMap p i)).sub (continuous_const.mul hBm_cont)).continuousOn
  have hdiv := intervalIntegral_eq_div_of_functional_eq hp hα hV_cont hψ fun i t ht ↦ by
    dsimp [V, g, Bm]
    linarith [hfunc i t ht]
  rw [hdiv, univBernsteinIntegral_def]
  have hterm : ∀ i : Fin M,
      fifScaleCoeff p i * (∫ t in p 0..p (Fin.last M), V i t) =
        fifScaleCoeff p i * (∫ t in p 0..p (Fin.last M), g (fifSubMap p i t)) -
          α i * fifScaleCoeff p i * (∫ t in p 0..p (Fin.last M), Bm t) := by
    intro i
    have hint1 : IntervalIntegrable (fun t ↦ g (fifSubMap p i t)) volume (p 0) (p (Fin.last M)) :=
      (hg_cont.comp (continuous_fifSubMap p i)).continuousOn.intervalIntegrable_of_Icc hle
    have hint2 : IntervalIntegrable (fun t ↦ α i * Bm t) volume (p 0) (p (Fin.last M)) :=
      (continuous_const.mul hBm_cont).continuousOn.intervalIntegrable_of_Icc hle
    dsimp [V]
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul]
    ring
  simp_rw [hterm, sum_sub_distrib, mul_comm (fifScaleCoeff p _) (α _)]
  dsimp only [g, Bm]

end GeneralQuadrature

/-! ### Part 2: First- and second-degree closed-form quadrature formulas -/

section DegreeOneTwoQuadrature

/-- Closed-form quadrature formula using the first-degree Bernstein polynomial in the univariate
IFS over `[p₀, p_M]`, matching equation `Intbern1` in Section 4. -/
noncomputable def univBern1Integral {M : ℕ} {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) : ℝ :=
  let _ := hp
  (((p (Fin.last M) ^ 2 - p 0 ^ 2) / 2) * (∑ i : Fin M, fifScaleCoeff p i * subAffineSlope p q i) +
    (p (Fin.last M) - p 0) * (∑ i : Fin M, fifScaleCoeff p i * subAffineIntercept p q i) -
    ∑ i : Fin M, α i * fifScaleCoeff p i *
      (((p (Fin.last M) + p 0) * (q (Fin.last M) - q 0)) / 2 +
        p (Fin.last M) * q 0 - p 0 * q (Fin.last M))) /
    (1 - ∑ i : Fin M, fifScaleCoeff p i * α i)

lemma univBern1Integral_def {M : ℕ} {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) :
    univBern1Integral hp q α =
      (((p (Fin.last M) ^ 2 - p 0 ^ 2) / 2) *
          (∑ i : Fin M, fifScaleCoeff p i * subAffineSlope p q i) +
        (p (Fin.last M) - p 0) * (∑ i : Fin M, fifScaleCoeff p i * subAffineIntercept p q i) -
        ∑ i : Fin M, α i * fifScaleCoeff p i *
          (((p (Fin.last M) + p 0) * (q (Fin.last M) - q 0)) / 2 +
            p (Fin.last M) * q 0 - p 0 * q (Fin.last M))) /
        (1 - ∑ i : Fin M, fifScaleCoeff p i * α i) := by rfl

private lemma integral_affine_eq (a b m c : ℝ) :
    ∫ t in a..b, (m * t + c) = m * ((b ^ 2 - a ^ 2) / 2) + c * (b - a) := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ m * t) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b :=
    continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a) c]

private lemma integral_sq_eq (a b : ℝ) :
    ∫ t in a..b, t ^ 2 = (b ^ 3 - a ^ 3) / 3 := by
  rw [integral_pow]
  norm_num

/-- Specialization of `univBernsteinIntegral` to `m = 1`, proving equation `Intbern1` in
Section 4. -/
theorem univBernsteinIntegral_one_eq {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) :
    univBernsteinIntegral hp q α 1 = univBern1Integral hp q α := by
  have hab : p 0 < p (Fin.last M) := hp (Fin.lt_def.mpr (NeZero.pos M))
  have hne : p (Fin.last M) - p 0 ≠ 0 := (sub_pos.mpr hab).ne'
  rw [univBernsteinIntegral_def, univBern1Integral_def]
  have hsum1 :
      (∑ i : Fin M, fifScaleCoeff p i *
        ∫ t in p 0..p (Fin.last M), piecewiseLinearInterp hp q (fifSubMap p i t)) =
      ((p (Fin.last M) ^ 2 - p 0 ^ 2) / 2) *
          (∑ i : Fin M, fifScaleCoeff p i * subAffineSlope p q i) +
        (p (Fin.last M) - p 0) * (∑ i : Fin M, fifScaleCoeff p i * subAffineIntercept p q i) := by
    have hcongr : ∀ i : Fin M,
        (∫ t in p 0..p (Fin.last M), piecewiseLinearInterp hp q (fifSubMap p i t)) =
          subAffineSlope p q i * ((p (Fin.last M) ^ 2 - p 0 ^ 2) / 2) +
            subAffineIntercept p q i * (p (Fin.last M) - p 0) := by
      intro i
      have hcongr' :
          (∫ t in p 0..p (Fin.last M), piecewiseLinearInterp hp q (fifSubMap p i t)) =
            ∫ t in p 0..p (Fin.last M), (subAffineSlope p q i * t + subAffineIntercept p q i) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hab.le] at ht
        exact piecewiseLinearInterp_fifSubMap hp q i ht
      rw [hcongr', integral_affine_eq]
    have h1 : ∀ i : Fin M,
        fifScaleCoeff p i * (subAffineSlope p q i * ((p (Fin.last M) ^ 2 - p 0 ^ 2) / 2) +
          subAffineIntercept p q i * (p (Fin.last M) - p 0)) =
        ((p (Fin.last M) ^ 2 - p 0 ^ 2) / 2) * (fifScaleCoeff p i * subAffineSlope p q i) +
          (p (Fin.last M) - p 0) * (fifScaleCoeff p i * subAffineIntercept p q i) := fun _ ↦ by
      ring
    simp_rw [hcongr, h1, sum_add_distrib, ← mul_sum]
  have hbern1 :
      (∫ t in p 0..p (Fin.last M),
        intervalBernsteinApprox (p 0) (p (Fin.last M)) 1 (piecewiseLinearInterp hp q) t) =
      ((p (Fin.last M) + p 0) * (q (Fin.last M) - q 0)) / 2 +
        p (Fin.last M) * q 0 - p 0 * q (Fin.last M) := by
    simp_rw [intervalBernsteinApprox_one_eq hab, piecewiseLinearInterp_node]
    rw [integral_affine_eq, bern1Slope_apply, bern1Intercept_apply]
    field_simp
    ring
  rw [hsum1, hbern1]
  simp_rw [mul_comm (α _) (fifScaleCoeff p _)]

/-- Repaired closed-form quadrature formula using the second-degree Bernstein polynomial in the
univariate IFS over `[p₀, p_M]`, correcting the sign on the cubic term in equation `Intbern2`
in Section 4. -/
noncomputable def univBern2Integral {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) : ℝ :=
  let a := p 0
  let b := p (Fin.last M)
  let fm := piecewiseLinearInterp hp q ((a + b) / 2)
  let c := bern2QuadCoeff a b (q 0) (q (Fin.last M)) fm
  let d := bern2LinCoeff a b (q 0) (q (Fin.last M)) fm
  let e := bern2ConstCoeff a b (q 0) (q (Fin.last M)) fm
  (-((b ^ 3 - a ^ 3) / 3) * (∑ i : Fin M, α i * fifScaleCoeff p i * c) +
    ((b ^ 2 - a ^ 2) / 2) * (∑ i : Fin M, fifScaleCoeff p i * (subAffineSlope p q i - α i * d)) +
    (b - a) * (∑ i : Fin M, fifScaleCoeff p i * (subAffineIntercept p q i - α i * e))) /
    (1 - ∑ i : Fin M, fifScaleCoeff p i * α i)

lemma univBern2Integral_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) :
    univBern2Integral hp q α =
      let a := p 0
      let b := p (Fin.last M)
      let fm := piecewiseLinearInterp hp q ((a + b) / 2)
      let c := bern2QuadCoeff a b (q 0) (q (Fin.last M)) fm
      let d := bern2LinCoeff a b (q 0) (q (Fin.last M)) fm
      let e := bern2ConstCoeff a b (q 0) (q (Fin.last M)) fm
      (-((b ^ 3 - a ^ 3) / 3) * (∑ i : Fin M, α i * fifScaleCoeff p i * c) +
        ((b ^ 2 - a ^ 2) / 2) *
          (∑ i : Fin M, fifScaleCoeff p i * (subAffineSlope p q i - α i * d)) +
        (b - a) * (∑ i : Fin M, fifScaleCoeff p i * (subAffineIntercept p q i - α i * e))) /
        (1 - ∑ i : Fin M, fifScaleCoeff p i * α i) := by rfl

/-- Specialization of `univBernsteinIntegral` to `m = 2`, establishing the repaired second-degree
quadrature identity `univBern2Integral`. -/
theorem univBernsteinIntegral_two_eq {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) :
    univBernsteinIntegral hp q α 2 = univBern2Integral hp q α := by
  have hab : p 0 < p (Fin.last M) := hp (Fin.lt_def.mpr (NeZero.pos M))
  rw [univBernsteinIntegral_def, univBern2Integral_def]
  dsimp only
  have hsum1 :
      (∑ i : Fin M, fifScaleCoeff p i *
        ∫ t in p 0..p (Fin.last M), piecewiseLinearInterp hp q (fifSubMap p i t)) =
      ((p (Fin.last M) ^ 2 - p 0 ^ 2) / 2) *
          (∑ i : Fin M, fifScaleCoeff p i * subAffineSlope p q i) +
        (p (Fin.last M) - p 0) * (∑ i : Fin M, fifScaleCoeff p i * subAffineIntercept p q i) := by
    have hcongr : ∀ i : Fin M,
        (∫ t in p 0..p (Fin.last M), piecewiseLinearInterp hp q (fifSubMap p i t)) =
          subAffineSlope p q i * ((p (Fin.last M) ^ 2 - p 0 ^ 2) / 2) +
            subAffineIntercept p q i * (p (Fin.last M) - p 0) := by
      intro i
      have hcongr' :
          (∫ t in p 0..p (Fin.last M), piecewiseLinearInterp hp q (fifSubMap p i t)) =
            ∫ t in p 0..p (Fin.last M), (subAffineSlope p q i * t + subAffineIntercept p q i) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hab.le] at ht
        exact piecewiseLinearInterp_fifSubMap hp q i ht
      rw [hcongr', integral_affine_eq]
    have h1 : ∀ i : Fin M,
        fifScaleCoeff p i * (subAffineSlope p q i * ((p (Fin.last M) ^ 2 - p 0 ^ 2) / 2) +
          subAffineIntercept p q i * (p (Fin.last M) - p 0)) =
        ((p (Fin.last M) ^ 2 - p 0 ^ 2) / 2) * (fifScaleCoeff p i * subAffineSlope p q i) +
          (p (Fin.last M) - p 0) * (fifScaleCoeff p i * subAffineIntercept p q i) := fun _ ↦ by
      ring
    simp_rw [hcongr, h1, sum_add_distrib, ← mul_sum]
  set fm := piecewiseLinearInterp hp q ((p 0 + p (Fin.last M)) / 2)
  set c := bern2QuadCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M)) fm
  set d := bern2LinCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M)) fm
  set e := bern2ConstCoeff (p 0) (p (Fin.last M)) (q 0) (q (Fin.last M)) fm
  have hbern2 :
      (∫ t in p 0..p (Fin.last M),
        intervalBernsteinApprox (p 0) (p (Fin.last M)) 2 (piecewiseLinearInterp hp q) t) =
      c * ((p (Fin.last M) ^ 3 - p 0 ^ 3) / 3) +
        d * ((p (Fin.last M) ^ 2 - p 0 ^ 2) / 2) +
        e * (p (Fin.last M) - p 0) := by
    have hfn :
        (fun t ↦ intervalBernsteinApprox (p 0) (p (Fin.last M)) 2 (piecewiseLinearInterp hp q) t) =
          fun t ↦ c * t ^ 2 + (d * t + e) := by
      ext t
      rw [intervalBernsteinApprox_two_eq hab, piecewiseLinearInterp_node,
        piecewiseLinearInterp_node]
      dsimp [c, d, e, fm]
      ring
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ c * t ^ 2) volume (p 0) (p (Fin.last M)) :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ d * t + e) volume (p 0) (p (Fin.last M)) :=
      ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      integral_sq_eq, integral_affine_eq]
    ring
  rw [hsum1, hbern2]
  simp_rw [mul_sum, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [sub_add_eq_sub_sub]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Literal printed second-degree quadrature formula from `Paper.tex` line 434,
which prints a `+` sign on the cubic term `((p_N^3 - p_1^3)/3) ∑ α_i a_i c`. -/
noncomputable def printedUnivBern2Integral {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) : ℝ :=
  let a := p 0
  let b := p (Fin.last M)
  let fm := piecewiseLinearInterp hp q ((a + b) / 2)
  let c := bern2QuadCoeff a b (q 0) (q (Fin.last M)) fm
  let d := bern2LinCoeff a b (q 0) (q (Fin.last M)) fm
  let e := bern2ConstCoeff a b (q 0) (q (Fin.last M)) fm
  (((b ^ 3 - a ^ 3) / 3) * (∑ i : Fin M, α i * fifScaleCoeff p i * c) +
    ((b ^ 2 - a ^ 2) / 2) * (∑ i : Fin M, fifScaleCoeff p i * (subAffineSlope p q i - α i * d)) +
    (b - a) * (∑ i : Fin M, fifScaleCoeff p i * (subAffineIntercept p q i - α i * e))) /
    (1 - ∑ i : Fin M, fifScaleCoeff p i * α i)

lemma printedUnivBern2Integral_def {M : ℕ} [NeZero M] {p : Fin (M + 1) → ℝ}
    (hp : StrictMono p) (q : Fin (M + 1) → ℝ) (α : Fin M → ℝ) :
    printedUnivBern2Integral hp q α =
      let a := p 0
      let b := p (Fin.last M)
      let fm := piecewiseLinearInterp hp q ((a + b) / 2)
      let c := bern2QuadCoeff a b (q 0) (q (Fin.last M)) fm
      let d := bern2LinCoeff a b (q 0) (q (Fin.last M)) fm
      let e := bern2ConstCoeff a b (q 0) (q (Fin.last M)) fm
      (((b ^ 3 - a ^ 3) / 3) * (∑ i : Fin M, α i * fifScaleCoeff p i * c) +
        ((b ^ 2 - a ^ 2) / 2) *
          (∑ i : Fin M, fifScaleCoeff p i * (subAffineSlope p q i - α i * d)) +
        (b - a) * (∑ i : Fin M, fifScaleCoeff p i * (subAffineIntercept p q i - α i * e))) /
        (1 - ∑ i : Fin M, fifScaleCoeff p i * α i) := by rfl

/-- Counterexample refuting the literal printed sign on the cubic term in `\label{Intbern2}`
(`Paper.tex` line 434) on `M = 2`, `p = ![0, 1/2, 1]`, `q = ![0, 1, 0]`, `α = ![1/2, 1/2]`:
`univBernsteinIntegral hp q α 2 = 2 / 3`, whereas `printedUnivBern2Integral hp q α = -2 / 3`. -/
theorem counterexample_printedUnivBern2Integral :
    let p : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let q : Fin 3 → ℝ := ![0, 1, 0]
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    have hp : StrictMono p := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [p]
    IsRBVerticallyContractive α ∧
      univBernsteinIntegral hp q α 2 = 2 / 3 ∧
      printedUnivBern2Integral hp q α = -2 / 3 ∧
      univBernsteinIntegral hp q α 2 ≠ printedUnivBern2Integral hp q α := by
  intro p q α hp
  have hα : IsRBVerticallyContractive α := by
    rw [isRBVerticallyContractive_iff]
    intro i
    fin_cases i <;> norm_num [α]
  have hp0 : p 0 = 0 := rfl
  have hp1 : p 1 = 1 / 2 := rfl
  have hplast : p (Fin.last 2) = 1 := rfl
  have hq0 : q 0 = 0 := rfl
  have hq1 : q 1 = 1 := rfl
  have hqlast : q (Fin.last 2) = 0 := rfl
  have hmid : ((p 0 + p (Fin.last 2)) / 2 : ℝ) = p 1 := by
    rw [hp0, hplast, hp1]
    norm_num
  have hfm : piecewiseLinearInterp hp q ((p 0 + p (Fin.last 2)) / 2) = 1 := by
    rw [hmid, piecewiseLinearInterp_node]
    exact hq1
  have hval2 : univBernsteinIntegral hp q α 2 = 2 / 3 := by
    rw [univBernsteinIntegral_two_eq, univBern2Integral_def]
    dsimp only
    rw [hfm, hp0, hplast, hq0, hqlast, bern2QuadCoeff_apply, bern2LinCoeff_apply,
      bern2ConstCoeff_apply]
    simp only [Fin.sum_univ_two, fifScaleCoeff_apply, subAffineSlope_apply,
      subAffineIntercept_apply, hp0, hplast]
    dsimp [p, q, α, Fin.last]
    norm_num
  have hvalp : printedUnivBern2Integral hp q α = -2 / 3 := by
    rw [printedUnivBern2Integral_def]
    dsimp only
    rw [hfm, hp0, hplast, hq0, hqlast, bern2QuadCoeff_apply, bern2LinCoeff_apply,
      bern2ConstCoeff_apply]
    simp only [Fin.sum_univ_two, fifScaleCoeff_apply, subAffineSlope_apply,
      subAffineIntercept_apply, hp0, hplast]
    dsimp [p, q, α, Fin.last]
    norm_num
  exact ⟨hα, hval2, hvalp, by rw [hval2, hvalp]; norm_num⟩

end DegreeOneTwoQuadrature

/-! ### Part 3: Section 5 Weierstrass test functions and quadrature evaluations -/

section WeierstrassExamples

/-- Weierstrass-type oscillatory test function from Section 5, Example 5.1:
`y(t) = 1 + (3 t^3 + 2 t^2 - 0.7) ∑_{k=1}^∞ cos(10^k π t) / 2^k`. -/
noncomputable def weierstrassEx1 (t : ℝ) : ℝ :=
  1 + (3 * t ^ 3 + 2 * t ^ 2 - 7 / 10) *
    ∑' k : ℕ, Real.cos ((10 : ℝ) ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1)

lemma weierstrassEx1_def :
    weierstrassEx1 = fun t ↦ 1 + (3 * t ^ 3 + 2 * t ^ 2 - 7 / 10) *
      ∑' k : ℕ, Real.cos ((10 : ℝ) ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1) := by rfl

@[simp] lemma weierstrassEx1_apply (t : ℝ) :
    weierstrassEx1 t = 1 + (3 * t ^ 3 + 2 * t ^ 2 - 7 / 10) *
      ∑' k : ℕ, Real.cos ((10 : ℝ) ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1) := by rfl

/-- Weierstrass-type oscillatory test function from Section 5, Example 5.2:
`y(t) = 3 t^2 + 2 t + 0.7 - 5 ∑_{k=1}^∞ sin(6^k π t) / 2^k`. -/
noncomputable def weierstrassEx2 (t : ℝ) : ℝ :=
  3 * t ^ 2 + 2 * t + 7 / 10 -
    5 * ∑' k : ℕ, Real.sin ((6 : ℝ) ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1)

lemma weierstrassEx2_def :
    weierstrassEx2 = fun t ↦ 3 * t ^ 2 + 2 * t + 7 / 10 -
      5 * ∑' k : ℕ, Real.sin ((6 : ℝ) ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1) := by rfl

@[simp] lemma weierstrassEx2_apply (t : ℝ) :
    weierstrassEx2 t = 3 * t ^ 2 + 2 * t + 7 / 10 -
      5 * ∑' k : ℕ, Real.sin ((6 : ℝ) ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1) := by rfl

/-- Weierstrass-type oscillatory test function from Section 5, Example 5.3:
`y(t) = 3 t^2 + 2 t + 0.7 - 5 ∑_{k=1}^∞ sin(8^k π t) / 2^k`. -/
noncomputable def weierstrassEx3 (t : ℝ) : ℝ :=
  3 * t ^ 2 + 2 * t + 7 / 10 -
    5 * ∑' k : ℕ, Real.sin ((8 : ℝ) ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1)

lemma weierstrassEx3_def :
    weierstrassEx3 = fun t ↦ 3 * t ^ 2 + 2 * t + 7 / 10 -
      5 * ∑' k : ℕ, Real.sin ((8 : ℝ) ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1) := by rfl

@[simp] lemma weierstrassEx3_apply (t : ℝ) :
    weierstrassEx3 t = 3 * t ^ 2 + 2 * t + 7 / 10 -
      5 * ∑' k : ℕ, Real.sin ((8 : ℝ) ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1) := by rfl

private lemma summable_half_pow_succ : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
    (add_left_injective 1)

private lemma norm_cos_div_two_pow_le (x : ℝ) (k : ℕ) :
    ‖Real.cos x / (2 : ℝ) ^ (k + 1)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
  have h2 : |Real.cos x| / (2 : ℝ) ^ (k + 1) ≤ 1 / (2 : ℝ) ^ (k + 1) :=
    div_le_div_of_nonneg_right h1 (by positivity)
  simpa only [one_div, inv_pow] using h2

private lemma norm_sin_div_two_pow_le (x : ℝ) (k : ℕ) :
    ‖Real.sin x / (2 : ℝ) ^ (k + 1)‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
  have h2 : |Real.sin x| / (2 : ℝ) ^ (k + 1) ≤ 1 / (2 : ℝ) ^ (k + 1) :=
    div_le_div_of_nonneg_right h1 (by positivity)
  simpa only [one_div, inv_pow] using h2

/-- Geometric majorant summability of the cosine series in `weierstrassEx1`. -/
theorem summable_weierstrassEx1_series (t : ℝ) :
    Summable (fun k : ℕ ↦ Real.cos ((10 : ℝ) ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1)) :=
  Summable.of_norm_bounded summable_half_pow_succ fun k ↦ norm_cos_div_two_pow_le _ k

/-- Geometric majorant summability of the sine series in `weierstrassEx2`. -/
theorem summable_weierstrassEx2_series (t : ℝ) :
    Summable (fun k : ℕ ↦ Real.sin ((6 : ℝ) ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1)) :=
  Summable.of_norm_bounded summable_half_pow_succ fun k ↦ norm_sin_div_two_pow_le _ k

/-- Geometric majorant summability of the sine series in `weierstrassEx3`. -/
theorem summable_weierstrassEx3_series (t : ℝ) :
    Summable (fun k : ℕ ↦ Real.sin ((8 : ℝ) ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1)) :=
  Summable.of_norm_bounded summable_half_pow_succ fun k ↦ norm_sin_div_two_pow_le _ k

private noncomputable def weierstrassSinSeries (b t : ℝ) : ℝ :=
  ∑' k : ℕ, Real.sin (b ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1)

private lemma continuous_weierstrassSinSeries (b : ℝ) :
    Continuous (weierstrassSinSeries b) := by
  refine continuous_tsum (fun k ↦ ?_) summable_half_pow_succ (fun k t ↦ norm_sin_div_two_pow_le _ k)
  fun_prop

private lemma weierstrassSinSeries_neg (b t : ℝ) :
    weierstrassSinSeries b (-t) = -weierstrassSinSeries b t := by
  unfold weierstrassSinSeries
  have hterm :
      (fun k : ℕ ↦ Real.sin (b ^ (k + 1) * Real.pi * (-t)) / (2 : ℝ) ^ (k + 1)) =
        fun k : ℕ ↦ -(Real.sin (b ^ (k + 1) * Real.pi * t) / (2 : ℝ) ^ (k + 1)) := by
    ext k
    have harg : b ^ (k + 1) * Real.pi * (-t) = -(b ^ (k + 1) * Real.pi * t) := by ring
    rw [harg, Real.sin_neg, neg_div]
  rw [hterm, tsum_neg]

private lemma integral_weierstrassSinSeries_eq_zero (b : ℝ) :
    ∫ t in (-1 : ℝ)..1, weierstrassSinSeries b t = 0 := by
  have hcomp : (∫ t in (-1 : ℝ)..1, weierstrassSinSeries b (-t)) =
      ∫ t in (-1 : ℝ)..1, weierstrassSinSeries b t := by
    simp [intervalIntegral.integral_comp_neg]
  have hneg : (∫ t in (-1 : ℝ)..1, weierstrassSinSeries b (-t)) =
      -(∫ t in (-1 : ℝ)..1, weierstrassSinSeries b t) := by
    simp_rw [weierstrassSinSeries_neg, intervalIntegral.integral_neg]
  linarith

private lemma integral_quad_poly_eq :
    ∫ t in (-1 : ℝ)..1, (3 * t ^ 2 + 2 * t + 7 / 10 : ℝ) = 17 / 5 := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ 3 * t ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable (fun t : ℝ ↦ 2 * t + 7 / 10) volume (-1) 1 :=
    ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable (-1) 1
  have heq : (fun t : ℝ ↦ 3 * t ^ 2 + 2 * t + 7 / 10) =
      fun t : ℝ ↦ 3 * t ^ 2 + (2 * t + 7 / 10) := by ext t; ring
  rw [heq, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_sq_eq, integral_affine_eq]
  norm_num

/-- Exact analytical integral `∫_{-1}^1 y(t) dt = 17 / 5` (`3.4`) for Example 5.2. -/
theorem integral_weierstrassEx2_eq :
    ∫ t in (-1 : ℝ)..1, weierstrassEx2 t = 17 / 5 := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ 3 * t ^ 2 + 2 * t + 7 / 10) volume (-1) 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ 3 * t ^ 2 + 2 * t + 7 / 10).intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable (fun t : ℝ ↦ 5 * weierstrassSinSeries 6 t) volume (-1) 1 :=
    (continuous_const.mul (continuous_weierstrassSinSeries 6)).intervalIntegrable (-1) 1
  have heq : weierstrassEx2 = fun t ↦ (3 * t ^ 2 + 2 * t + 7 / 10) - 5 * weierstrassSinSeries 6 t :=
    rfl
  rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_quad_poly_eq, integral_weierstrassSinSeries_eq_zero]
  norm_num

/-- Exact analytical integral `∫_{-1}^1 y(t) dt = 17 / 5` (`3.4`) for Example 5.3. -/
theorem integral_weierstrassEx3_eq :
    ∫ t in (-1 : ℝ)..1, weierstrassEx3 t = 17 / 5 := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ 3 * t ^ 2 + 2 * t + 7 / 10) volume (-1) 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ 3 * t ^ 2 + 2 * t + 7 / 10).intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable (fun t : ℝ ↦ 5 * weierstrassSinSeries 8 t) volume (-1) 1 :=
    (continuous_const.mul (continuous_weierstrassSinSeries 8)).intervalIntegrable (-1) 1
  have heq : weierstrassEx3 = fun t ↦ (3 * t ^ 2 + 2 * t + 7 / 10) - 5 * weierstrassSinSeries 8 t :=
    rfl
  rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_quad_poly_eq, integral_weierstrassSinSeries_eq_zero]
  norm_num

private lemma weierstrassSinSeries_nat_eq_zero (n : ℕ) :
    weierstrassSinSeries (n : ℝ) 1 = 0 := by
  unfold weierstrassSinSeries
  have hterm :
      (fun k : ℕ ↦ Real.sin ((n : ℝ) ^ (k + 1) * Real.pi * 1) / (2 : ℝ) ^ (k + 1)) =
        fun _ : ℕ ↦ 0 := by
    ext k
    have hsin : Real.sin ((n : ℝ) ^ (k + 1) * Real.pi * 1) = 0 := by
      rw [mul_one]
      exact_mod_cast Real.sin_nat_mul_pi (n ^ (k + 1))
    rw [hsin, zero_div]
  rw [hterm, tsum_zero]

private lemma weierstrassSinSeries_nat_neg_one_eq_zero (n : ℕ) :
    weierstrassSinSeries (n : ℝ) (-1) = 0 := by
  rw [weierstrassSinSeries_neg, weierstrassSinSeries_nat_eq_zero, neg_zero]

/-- Exact closed-form quadrature evaluations for Examples 5.2 and 5.3 on the `M = 5` uniform
partition `p_j = -1 + 2 j / 5` (`j = 0, ..., 5`) of `[-1, 1]` with constant vertical scaling
`α_i = α` (`|α| < 1`): because the Weierstrass sine series is odd and vanishes at `±1`, it cancels
identically in all symmetric node pairs, yielding identical quadrature values for both examples,
with `univBern1Integral = 17 / 5` (`3.4`, exact) at `α = 1 / 25` (`0.04`). -/
theorem example_5_2_5_3_quadrature (α : ℝ) (hα : |α| < 1) :
    let p : Fin 6 → ℝ := fun j ↦ -1 + 2 * (j : ℝ) / 5
    have hp : StrictMono p := fun i j hij ↦ by
      have hcast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      dsimp [p]
      linarith
    let q2 : Fin 6 → ℝ := fun j ↦ weierstrassEx2 (p j)
    let q3 : Fin 6 → ℝ := fun j ↦ weierstrassEx3 (p j)
    IsRBVerticallyContractive (fun _ : Fin 5 ↦ α) ∧
      univBern1Integral hp q2 (fun _ : Fin 5 ↦ α) = (89 / 25 - 37 / 5 * α) / (1 - α) ∧
      univBern1Integral hp q3 (fun _ : Fin 5 ↦ α) = (89 / 25 - 37 / 5 * α) / (1 - α) ∧
      univBern1Integral hp q2 (fun _ : Fin 5 ↦ (1 / 25 : ℝ)) = 17 / 5 ∧
      univBern2Integral hp q2 (fun _ : Fin 5 ↦ α) = (89 / 25 - 137 / 25 * α) / (1 - α) ∧
      univBern2Integral hp q3 (fun _ : Fin 5 ↦ α) = (89 / 25 - 137 / 25 * α) / (1 - α) := by
  intro p hp q2 q3
  have hrb : IsRBVerticallyContractive (fun _ : Fin 5 ↦ α) :=
    isRBVerticallyContractive_iff.mpr fun _ ↦ hα
  have hmid_eq : ((p 0 + p (Fin.last 5)) / 2 : ℝ) = 0 := by
    dsimp [p, Fin.last]
    norm_num
  have hmid_val : ∀ (n : ℕ),
      let qn : Fin 6 → ℝ := fun j ↦
        3 * (p j) ^ 2 + 2 * (p j) + 7 / 10 - 5 * weierstrassSinSeries (n : ℝ) (p j)
      piecewiseLinearInterp hp qn ((p 0 + p (Fin.last 5)) / 2) = 41 / 50 := by
    intro n qn
    rw [hmid_eq]
    have hx : (0 : ℝ) ∈ Icc (p (2 : Fin 5).castSucc) (p (2 : Fin 5).succ) := by
      dsimp [p]
      constructor <;> norm_num
    rw [piecewiseLinearInterp_eq_on_Icc hp qn 2 hx]
    have hp2 : p 2 = -1 / 5 := by dsimp [p]; norm_num
    have hp3 : p 3 = 1 / 5 := by dsimp [p]; norm_num
    have hneg2 : p 2 = -p 3 := by rw [hp2, hp3]; ring
    dsimp [qn]
    rw [hneg2, weierstrassSinSeries_neg, hp3]
    ring
  have hbern1_gen : ∀ (β : ℝ) (n : ℕ),
      let qn : Fin 6 → ℝ := fun j ↦
        3 * (p j) ^ 2 + 2 * (p j) + 7 / 10 - 5 * weierstrassSinSeries (n : ℝ) (p j)
      univBern1Integral hp qn (fun _ : Fin 5 ↦ β) = (89 / 25 - 37 / 5 * β) / (1 - β) := by
    intro β n qn
    rw [univBern1Integral_def]
    simp only [Fin.sum_univ_five, fifScaleCoeff_apply, subAffineSlope_apply,
      subAffineIntercept_apply]
    have hp0 : p 0 = -1 := by dsimp [p]; norm_num
    have hp1 : p 1 = -3 / 5 := by dsimp [p]; norm_num
    have hp2 : p 2 = -1 / 5 := by dsimp [p]; norm_num
    have hp3 : p 3 = 1 / 5 := by dsimp [p]; norm_num
    have hp4 : p 4 = 3 / 5 := by dsimp [p]; norm_num
    have hp5 : p (Fin.last 5) = 1 := by dsimp [p, Fin.last]; norm_num
    have hp5' : p 5 = 1 := by dsimp [p]; norm_num
    have hq0 : qn 0 = 17 / 10 := by
      dsimp [qn]
      rw [hp0, weierstrassSinSeries_nat_neg_one_eq_zero]
      norm_num
    have hq5' : qn 5 = 57 / 10 := by
      dsimp [qn]
      rw [hp5', weierstrassSinSeries_nat_eq_zero]
      norm_num
    have hq5 : qn (Fin.last 5) = 57 / 10 := hq5'
    have hs1 : weierstrassSinSeries (n : ℝ) (-3 / 5) = -weierstrassSinSeries (n : ℝ) (3 / 5) := by
      have h : (-3 / 5 : ℝ) = -(3 / 5) := by ring
      rw [h, weierstrassSinSeries_neg]
    have hs2 : weierstrassSinSeries (n : ℝ) (-1 / 5) = -weierstrassSinSeries (n : ℝ) (1 / 5) := by
      have h : (-1 / 5 : ℝ) = -(1 / 5) := by ring
      rw [h, weierstrassSinSeries_neg]
    have hq1 : qn 1 = 3 * (-3 / 5) ^ 2 + 2 * (-3 / 5) + 7 / 10 -
        5 * weierstrassSinSeries (n : ℝ) (-3 / 5) := by dsimp [qn]; rw [hp1]
    have hq2 : qn 2 = 3 * (-1 / 5) ^ 2 + 2 * (-1 / 5) + 7 / 10 -
        5 * weierstrassSinSeries (n : ℝ) (-1 / 5) := by dsimp [qn]; rw [hp2]
    have hq3 : qn 3 = 3 * (1 / 5) ^ 2 + 2 * (1 / 5) + 7 / 10 -
        5 * weierstrassSinSeries (n : ℝ) (1 / 5) := by dsimp [qn]; rw [hp3]
    have hq4 : qn 4 = 3 * (3 / 5) ^ 2 + 2 * (3 / 5) + 7 / 10 -
        5 * weierstrassSinSeries (n : ℝ) (3 / 5) := by dsimp [qn]; rw [hp4]
    have hc0 : (0 : Fin 5).castSucc = 0 := rfl
    have hs0 : (0 : Fin 5).succ = 1 := rfl
    have hc1 : (1 : Fin 5).castSucc = 1 := rfl
    have hs1' : (1 : Fin 5).succ = 2 := rfl
    have hc2 : (2 : Fin 5).castSucc = 2 := rfl
    have hs2' : (2 : Fin 5).succ = 3 := rfl
    have hc3 : (3 : Fin 5).castSucc = 3 := rfl
    have hs3 : (3 : Fin 5).succ = 4 := rfl
    have hc4 : (4 : Fin 5).castSucc = 4 := rfl
    have hs4 : (4 : Fin 5).succ = 5 := rfl
    rw [hc0, hs0, hc1, hs1', hc2, hs2', hc3, hs3, hc4, hs4, hp0, hp1, hp2, hp3, hp4, hp5, hp5',
      hq0, hq1, hq2, hq3, hq4, hq5, hq5', hs1, hs2]
    ring
  have hbern2_gen : ∀ (n : ℕ),
      let qn : Fin 6 → ℝ := fun j ↦
        3 * (p j) ^ 2 + 2 * (p j) + 7 / 10 - 5 * weierstrassSinSeries (n : ℝ) (p j)
      univBern2Integral hp qn (fun _ : Fin 5 ↦ α) = (89 / 25 - 137 / 25 * α) / (1 - α) := by
    intro n qn
    rw [univBern2Integral_def]
    dsimp only
    rw [hmid_val n, bern2QuadCoeff_apply, bern2LinCoeff_apply, bern2ConstCoeff_apply]
    simp only [Fin.sum_univ_five, fifScaleCoeff_apply, subAffineSlope_apply,
      subAffineIntercept_apply]
    have hp0 : p 0 = -1 := by dsimp [p]; norm_num
    have hp1 : p 1 = -3 / 5 := by dsimp [p]; norm_num
    have hp2 : p 2 = -1 / 5 := by dsimp [p]; norm_num
    have hp3 : p 3 = 1 / 5 := by dsimp [p]; norm_num
    have hp4 : p 4 = 3 / 5 := by dsimp [p]; norm_num
    have hp5 : p (Fin.last 5) = 1 := by dsimp [p, Fin.last]; norm_num
    have hp5' : p 5 = 1 := by dsimp [p]; norm_num
    have hq0 : qn 0 = 17 / 10 := by
      dsimp [qn]
      rw [hp0, weierstrassSinSeries_nat_neg_one_eq_zero]
      norm_num
    have hq5' : qn 5 = 57 / 10 := by
      dsimp [qn]
      rw [hp5', weierstrassSinSeries_nat_eq_zero]
      norm_num
    have hq5 : qn (Fin.last 5) = 57 / 10 := hq5'
    have hs1 : weierstrassSinSeries (n : ℝ) (-3 / 5) = -weierstrassSinSeries (n : ℝ) (3 / 5) := by
      have h : (-3 / 5 : ℝ) = -(3 / 5) := by ring
      rw [h, weierstrassSinSeries_neg]
    have hs2 : weierstrassSinSeries (n : ℝ) (-1 / 5) = -weierstrassSinSeries (n : ℝ) (1 / 5) := by
      have h : (-1 / 5 : ℝ) = -(1 / 5) := by ring
      rw [h, weierstrassSinSeries_neg]
    have hq1 : qn 1 = 3 * (-3 / 5) ^ 2 + 2 * (-3 / 5) + 7 / 10 -
        5 * weierstrassSinSeries (n : ℝ) (-3 / 5) := by dsimp [qn]; rw [hp1]
    have hq2 : qn 2 = 3 * (-1 / 5) ^ 2 + 2 * (-1 / 5) + 7 / 10 -
        5 * weierstrassSinSeries (n : ℝ) (-1 / 5) := by dsimp [qn]; rw [hp2]
    have hq3 : qn 3 = 3 * (1 / 5) ^ 2 + 2 * (1 / 5) + 7 / 10 -
        5 * weierstrassSinSeries (n : ℝ) (1 / 5) := by dsimp [qn]; rw [hp3]
    have hq4 : qn 4 = 3 * (3 / 5) ^ 2 + 2 * (3 / 5) + 7 / 10 -
        5 * weierstrassSinSeries (n : ℝ) (3 / 5) := by dsimp [qn]; rw [hp4]
    have hc0 : (0 : Fin 5).castSucc = 0 := rfl
    have hs0 : (0 : Fin 5).succ = 1 := rfl
    have hc1 : (1 : Fin 5).castSucc = 1 := rfl
    have hs1' : (1 : Fin 5).succ = 2 := rfl
    have hc2 : (2 : Fin 5).castSucc = 2 := rfl
    have hs2' : (2 : Fin 5).succ = 3 := rfl
    have hc3 : (3 : Fin 5).castSucc = 3 := rfl
    have hs3 : (3 : Fin 5).succ = 4 := rfl
    have hc4 : (4 : Fin 5).castSucc = 4 := rfl
    have hs4 : (4 : Fin 5).succ = 5 := rfl
    rw [hc0, hs0, hc1, hs1', hc2, hs2', hc3, hs3, hc4, hs4, hp0, hp1, hp2, hp3, hp4, hp5, hp5',
      hq0, hq1, hq2, hq3, hq4, hq5, hq5', hs1, hs2]
    ring
  have hq2_eq : q2 = fun j ↦
      3 * (p j) ^ 2 + 2 * (p j) + 7 / 10 - 5 * weierstrassSinSeries ((6 : ℕ) : ℝ) (p j) := by
    ext j
    simp [q2, weierstrassEx2_apply, weierstrassSinSeries]
  have hq3_eq : q3 = fun j ↦
      3 * (p j) ^ 2 + 2 * (p j) + 7 / 10 - 5 * weierstrassSinSeries ((8 : ℕ) : ℝ) (p j) := by
    ext j
    simp [q3, weierstrassEx3_apply, weierstrassSinSeries]
  have hb1_2 : univBern1Integral hp q2 (fun _ : Fin 5 ↦ α) = (89 / 25 - 37 / 5 * α) / (1 - α) := by
    rw [hq2_eq]
    exact hbern1_gen α 6
  have hb1_3 : univBern1Integral hp q3 (fun _ : Fin 5 ↦ α) = (89 / 25 - 37 / 5 * α) / (1 - α) := by
    rw [hq3_eq]
    exact hbern1_gen α 8
  have hb1_exact : univBern1Integral hp q2 (fun _ : Fin 5 ↦ (1 / 25 : ℝ)) = 17 / 5 := by
    rw [hq2_eq, hbern1_gen (1 / 25) 6]
    norm_num
  have hb2_2 :
      univBern2Integral hp q2 (fun _ : Fin 5 ↦ α) = (89 / 25 - 137 / 25 * α) / (1 - α) := by
    rw [hq2_eq]
    exact hbern2_gen 6
  have hb2_3 :
      univBern2Integral hp q3 (fun _ : Fin 5 ↦ α) = (89 / 25 - 137 / 25 * α) / (1 - α) := by
    rw [hq3_eq]
    exact hbern2_gen 8
  exact ⟨hrb, hb1_2, hb1_3, hb1_exact, hb2_2, hb2_3⟩

end WeierstrassExamples

end Papers.arxiv_2402_05434

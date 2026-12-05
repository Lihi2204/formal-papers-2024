module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekun Ke, Xiaoyu Li, Yingyu Liang, Zhenmei
   Shi, Zhao Song, "Advancing the Understanding of Fixed Point Iterations in Deep Neural
   Networks: A Detailed Analytical Study", arXiv:2410.11279 (v1),
   https://arxiv.org/abs/2410.11279. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11279.LoopedNN

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial Activation Case Study for Looped Neural Networks

Formalizes the quartic polynomial activation construction, 1D fixed-point analysis, 3D dummy and
dummy-free constructions, and $d$-dimensional ($2^d$ fixed points) and 3D robust fixed-point
theorems from Section 5 (`6_case.tex`) and Appendix B (`12_app_poly.tex`) of `arXiv:2410.11279v1`.

## Main declarations

- `Papers.«arxiv-2410.11279».polyC`, `Papers.«arxiv-2410.11279».polyAct`,
  `Papers.«arxiv-2410.11279».polyActDeriv`, `Papers.«arxiv-2410.11279».polyReduced`,
  `Papers.«arxiv-2410.11279».polyReducedDeriv`:
  shift constant $C = \sqrt{(15 + \sqrt{65})/8}$, shifted quartic activation $g$, reduced quartic
  $f(x) = -\frac{2}{5}x^4 + \frac{3}{2}x^2$, and shift/derivative identities.
- `Papers.«arxiv-2410.11279».polyReduced_two_fixed_points`:
  existence, local attraction, and geometric convergence rates for two distinct fixed points of
  `polyReduced`.
- `Papers.«arxiv-2410.11279».poly_act_3d_representation`,
  `Papers.«arxiv-2410.11279».poly_dummy_reduction`,
  `Papers.«arxiv-2410.11279».poly_nn_3d_two_fixed_points`,
  `Papers.«arxiv-2410.11279».poly_nn_3d_without_dummy`:
  3D polynomial looped neural network constructions with and without dummy coordinates.
- `Papers.«arxiv-2410.11279».coupledWeight`, `Papers.«arxiv-2410.11279».constBias`,
  `Papers.«arxiv-2410.11279».poly_loopedNN_exp_many_robust_fixedPoints`,
  `Papers.«arxiv-2410.11279».poly_nn_3d_robust_fixed_points`:
  existence of $2^d$ distinct robust fixed points for coupled $d$-dimensional looped neural networks
  and the 3D specialization.

## Source correspondence

- `\label{lem:1d_fixed_point_polynomial}` (`12_app_poly.tex`): `polyReduced`, `polyReducedDeriv`,
  `hasDerivAt_polyReduced`, `polyReduced_two_fixed_points`.
- `\label{lem:f_poly_act}` (`12_app_poly.tex`): `polyC`, `polyAct`, `polyActDeriv`,
  `hasDerivAt_polyAct`, `poly_act_3d_representation`.
- `\label{lem:f1_dummy}` (`12_app_poly.tex`): `poly_dummy_reduction`.
- `\label{lem:poly_nn}` (`12_app_poly.tex`): `poly_nn_3d_two_fixed_points`.
- `\label{lem:without_dummy_origin_version}` (`12_app_poly.tex`): `poly_nn_3d_without_dummy`.
- `\label{thm:poly}` (`6_case.tex`): `coupledWeight`, `constBias`,
  `poly_loopedNN_exp_many_robust_fixedPoints`.
- `\label{lem:robust_fixed_point_3d}` (`12_app_poly.tex`): `poly_nn_3d_robust_fixed_points`.
-/

open Filter Function Metric Set
open scoped NNReal Topology

@[expose] public section

namespace Papers.arxiv_2410_11279

/-! ### Polynomial Activation and Shift Identity -/

section PolyDefinitions

/-- Shift constant $C = \sqrt{(15 + \sqrt{65}) / 8}$ used to center the quartic polynomial
activation function. -/
noncomputable def polyC : ℝ :=
  Real.sqrt ((15 + Real.sqrt 65) / 8)

lemma polyC_pos : 0 < polyC :=
  Real.sqrt_pos.mpr (by positivity)

lemma polyC_sq : polyC ^ 2 = (15 + Real.sqrt 65) / 8 :=
  Real.sq_sqrt (by positivity)

lemma polyC_quartic : 4 * polyC ^ 4 - 15 * polyC ^ 2 + 10 = 0 := by
  calc 4 * polyC ^ 4 - 15 * polyC ^ 2 + 10
      = 4 * (polyC ^ 2) ^ 2 - 15 * polyC ^ 2 + 10 := by ring
    _ = 4 * ((15 + Real.sqrt 65) / 8) ^ 2 - 15 * ((15 + Real.sqrt 65) / 8) + 10 := by
        rw [polyC_sq]
    _ = (Real.sqrt 65 ^ 2 - 65) / 16 := by ring
    _ = 0 := by
        rw [Real.sq_sqrt (by norm_num)]
        ring

/-- Shifted quartic polynomial activation function
$g(z) = -\frac{2}{5}z^4 + \frac{8}{5}Cz^3 + (\frac{3}{2} - \frac{12}{5}C^2)z^2 +
(\frac{8}{5}C^3 - 3C)z + 1$. -/
noncomputable def polyAct (z : ℝ) : ℝ :=
  -(2 / 5) * z ^ 4 + (8 / 5) * polyC * z ^ 3 + (3 / 2 - (12 / 5) * polyC ^ 2) * z ^ 2 +
    ((8 / 5) * polyC ^ 3 - 3 * polyC) * z + 1

/-- Explicit derivative of `polyAct` at `z`. -/
noncomputable def polyActDeriv (z : ℝ) : ℝ :=
  -(8 / 5) * z ^ 3 + (24 / 5) * polyC * z ^ 2 + 2 * (3 / 2 - (12 / 5) * polyC ^ 2) * z +
    ((8 / 5) * polyC ^ 3 - 3 * polyC)

/-- Centered quartic polynomial $f(x) = -\frac{2}{5}x^4 + \frac{3}{2}x^2$. -/
noncomputable def polyReduced (x : ℝ) : ℝ :=
  -(2 / 5) * x ^ 4 + (3 / 2) * x ^ 2

/-- Explicit derivative $f'(x) = -\frac{8}{5}x^3 + 3x$ of `polyReduced`. -/
noncomputable def polyReducedDeriv (x : ℝ) : ℝ :=
  -(8 / 5) * x ^ 3 + 3 * x

@[simp]
lemma polyAct_zero : polyAct 0 = 1 := by
  simp [polyAct]

lemma polyAct_shift (x : ℝ) : polyAct (x + polyC) = polyReduced x := by
  have hdiff : polyAct (x + polyC) - polyReduced x =
      (4 * polyC ^ 4 - 15 * polyC ^ 2 + 10) / 10 := by
    dsimp [polyAct, polyReduced]
    ring
  rw [polyC_quartic, zero_div, sub_eq_zero] at hdiff
  exact hdiff

lemma polyActDeriv_shift (x : ℝ) : polyActDeriv (x + polyC) = polyReducedDeriv x := by
  dsimp [polyActDeriv, polyReducedDeriv]
  ring

/-- `polyAct` has derivative `polyActDeriv z` at every `z : ℝ`. -/
theorem hasDerivAt_polyAct (z : ℝ) : HasDerivAt polyAct (polyActDeriv z) z := by
  have h4 := (hasDerivAt_pow 4 z).const_mul (-(2 / 5) : ℝ)
  have h3 := (hasDerivAt_pow 3 z).const_mul ((8 / 5) * polyC)
  have h2 := (hasDerivAt_pow 2 z).const_mul (3 / 2 - (12 / 5) * polyC ^ 2)
  have h1 := (hasDerivAt_id z).const_mul ((8 / 5) * polyC ^ 3 - 3 * polyC)
  have hsum := (((h4.add h3).add h2).add h1).add_const (1 : ℝ)
  have hval : -(2 / 5) * ((4 : ℕ) * z ^ (4 - 1)) +
      (8 / 5) * polyC * ((3 : ℕ) * z ^ (3 - 1)) +
      (3 / 2 - (12 / 5) * polyC ^ 2) * ((2 : ℕ) * z ^ (2 - 1)) +
      ((8 / 5) * polyC ^ 3 - 3 * polyC) * 1 = polyActDeriv z := by
    dsimp [polyActDeriv]
    ring
  refine (hsum.congr_deriv hval).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  simp [polyAct]

private lemma continuous_polyAct : Continuous polyAct :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_polyAct z).continuousAt

/-- `polyReduced` has derivative `polyReducedDeriv x` at every `x : ℝ`. -/
theorem hasDerivAt_polyReduced (x : ℝ) : HasDerivAt polyReduced (polyReducedDeriv x) x := by
  have h4 := (hasDerivAt_pow 4 x).const_mul (-(2 / 5) : ℝ)
  have h2 := (hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ)
  have hsum := h4.add h2
  have hval : -(2 / 5) * ((4 : ℕ) * x ^ (4 - 1)) +
      (3 / 2) * ((2 : ℕ) * x ^ (2 - 1)) = polyReducedDeriv x := by
    dsimp [polyReducedDeriv]
    ring
  refine (hsum.congr_deriv hval).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  simp [polyReduced]

private lemma continuous_polyReduced : Continuous polyReduced :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_polyReduced x).continuousAt

end PolyDefinitions

/-! ### One-Dimensional Fixed-Point Analysis -/

section OneDimPolynomial

private lemma polyReduced_neg_box_bounds (x : ℝ)
    (hx₁ : -(11 / 40 : ℝ) ≤ x) (hx₂ : x ≤ 11 / 40) :
    0 ≤ polyReduced x ∧ polyReduced x ≤ 1 / 8 ∧ |polyReducedDeriv x| ≤ 86 / 100 := by
  have hx_abs : |x| ≤ 11 / 40 := abs_le.mpr ⟨hx₁, hx₂⟩
  have hx_sq : x ^ 2 ≤ 121 / 1600 := by nlinarith
  have hx_cube : |x ^ 3| ≤ 1331 / 64000 := by
    calc |x ^ 3| = |x ^ 2 * x| := by ring_nf
      _ = |x ^ 2| * |x| := abs_mul _ _
      _ = x ^ 2 * |x| := by rw [abs_sq]
      _ ≤ (121 / 1600) * (11 / 40) := mul_le_mul hx_sq hx_abs (abs_nonneg x) (by norm_num)
      _ = 1331 / 64000 := by ring
  have hval : polyReduced x = x ^ 2 * (3 / 2 - (2 / 5) * x ^ 2) := by
    dsimp [polyReduced]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hval]
    exact mul_nonneg (sq_nonneg x) (by linarith)
  · dsimp [polyReduced]
    linarith [sq_nonneg (x ^ 2)]
  · dsimp [polyReducedDeriv]
    calc |-(8 / 5) * x ^ 3 + 3 * x|
        ≤ |-(8 / 5) * x ^ 3| + |3 * x| := abs_add_le _ _
      _ = (8 / 5) * |x ^ 3| + 3 * |x| := by
          rw [abs_mul, abs_mul]
          norm_num
      _ ≤ (8 / 5) * (1331 / 64000) + 3 * (11 / 40) := by linarith
      _ ≤ 86 / 100 := by norm_num

private lemma polyReduced_pos_box_bounds (x : ℝ)
    (hx₁ : (134 / 100 : ℝ) ≤ x) (hx₂ : x ≤ 146 / 100) :
    (137 / 100 : ℝ) ≤ polyReduced x ∧ polyReduced x ≤ 45 / 32 ∧
      |polyReducedDeriv x| ≤ 18 / 25 := by
  have hsq_lo : (134 / 100 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
  have hsq_hi : x ^ 2 ≤ (146 / 100 : ℝ) ^ 2 := by nlinarith
  have hu_abs : |x ^ 2 - 15 / 8| ≤ 3 / 10 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hu_sq : (x ^ 2 - 15 / 8) ^ 2 ≤ 9 / 100 := by nlinarith
  have hval : polyReduced x = 45 / 32 - (2 / 5) * (x ^ 2 - 15 / 8) ^ 2 := by
    dsimp [polyReduced]
    ring
  have hderiv : polyReducedDeriv x = -(8 / 5) * x * (x ^ 2 - 15 / 8) := by
    dsimp [polyReducedDeriv]
    ring
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith [sq_nonneg (x ^ 2 - 15 / 8)]
  · rw [hderiv, abs_mul, abs_mul]
    have h1 : |-(8 / 5 : ℝ)| = 8 / 5 := by norm_num
    have h2 : |x| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [h1]
    calc (8 / 5 : ℝ) * |x| * |x ^ 2 - 15 / 8|
        ≤ (8 / 5) * (3 / 2) * (3 / 10) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) hu_abs
            (abs_nonneg _) (by norm_num)
      _ = 18 / 25 := by ring

private lemma polyReduced_exists_pos_fixedPt :
    ∃ p₁ ∈ Icc (140 / 100 : ℝ) (141 / 100), IsFixedPt polyReduced p₁ := by
  have hle : (140 / 100 : ℝ) ≤ 141 / 100 := by norm_num
  have ha : (140 / 100 : ℝ) ∈ Icc (140 / 100 : ℝ) (141 / 100) := left_mem_Icc.mpr hle
  have hb : (141 / 100 : ℝ) ∈ Icc (140 / 100 : ℝ) (141 / 100) := right_mem_Icc.mpr hle
  have hfa : (140 / 100 : ℝ) ≤ polyReduced (140 / 100) := by
    dsimp [polyReduced]
    norm_num
  have hfb : polyReduced (141 / 100) ≤ 141 / 100 := by
    dsimp [polyReduced]
    norm_num
  have hCont : ContinuousOn (fun x ↦ polyReduced x - x) (Icc (140 / 100 : ℝ) (141 / 100)) :=
    (continuous_polyReduced.sub continuous_id).continuousOn
  have hZero : (0 : ℝ) ∈
      Icc (polyReduced (141 / 100) - 141 / 100) (polyReduced (140 / 100) - 140 / 100) :=
    ⟨sub_nonpos.mpr hfb, sub_nonneg.mpr hfa⟩
  obtain ⟨p₁, hp₁, hp₁Eq⟩ :=
    isPreconnected_Icc.intermediate_value hb ha hCont hZero
  exact ⟨p₁, hp₁, sub_eq_zero.mp hp₁Eq⟩

private lemma scalar_banach_rate_of_Icc {p ε K : ℝ}
    (hε : 0 < ε) (hK₀ : 0 ≤ K) (hK₁ : K < 1)
    {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hpFix : IsFixedPt f p)
    (hMap : MapsTo f (Icc (p - ε) (p + ε)) (Icc (p - ε) (p + ε)))
    (hBound : ∀ x ∈ Icc (p - ε) (p + ε), |f' x| ≤ K) :
    ∃ c > (0 : ℝ), ∀ x₀ ∈ Icc (p - ε) (p + ε),
      Tendsto (fun t ↦ f^[t] x₀) atTop (𝓝 p) ∧
      ∀ t : ℕ, 2 ≤ t → |f^[t] x₀ - p| ≤ K ^ t * (c * ε) := by
  let D : Set ℝ := Icc (p - ε) (p + ε)
  have hDne : D.Nonempty := ⟨p, by constructor <;> linarith⟩
  have hDcl : IsClosed D := isClosed_Icc
  have hDconv : Convex ℝ D := convex_Icc (p - ε) (p + ε)
  obtain ⟨_, hBanach⟩ :=
    scalar_banach_fixed_point hDne hDcl hDconv (fun x _ ↦ (hf x).hasDerivWithinAt)
      hMap hK₁ hBound
  have hpMem : p ∈ D := by constructor <;> linarith
  have h1K : 0 < 1 - K := sub_pos.mpr hK₁
  refine ⟨2 / (1 - K), div_pos two_pos h1K, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨_, hTendsto, hApriori, _, _⟩ :=
    hBanach p ((isFixedPtOn_iff D f p).mpr ⟨hpMem, hpFix⟩) x₀ hx₀
  refine ⟨hTendsto, fun t _ ↦ ?_⟩
  have hfx₀ : f x₀ ∈ D := hMap hx₀
  have hdiff : |f x₀ - x₀| ≤ 2 * ε := by
    rw [abs_le]
    constructor <;> linarith [hx₀.1, hx₀.2, hfx₀.1, hfx₀.2]
  calc |f^[t] x₀ - p|
      ≤ K ^ t / (1 - K) * |f x₀ - x₀| := hApriori t
    _ ≤ K ^ t / (1 - K) * (2 * ε) :=
        mul_le_mul_of_nonneg_left hdiff (div_nonneg (pow_nonneg hK₀ t) h1K.le)
    _ = K ^ t * (2 / (1 - K) * ε) := by ring

/-- The centered quartic `polyReduced x = -(2 / 5) * x ^ 4 + (3 / 2) * x ^ 2` admits two distinct
attracting fixed points `p 0` and `p 1` with local geometric convergence rates `< 9 / 10`. -/
theorem polyReduced_two_fixed_points :
    ∃ p : Fin 2 → ℝ, p 0 ≠ p 1 ∧
      (∀ i : Fin 2, IsFixedPt polyReduced (p i)) ∧
      ∀ i : Fin 2, ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∃ K ∈ Ico (0 : ℝ) (9 / 10),
        ∀ x₀ ∈ Icc (p i - ε) (p i + ε),
          Tendsto (fun t ↦ polyReduced^[t] x₀) atTop (𝓝 (p i)) ∧
          ∀ t : ℕ, 2 ≤ t → |polyReduced^[t] x₀ - p i| ≤ K ^ t * (c * ε) := by
  obtain ⟨p₁, hp₁Mem, hp₁Fix⟩ := polyReduced_exists_pos_fixedPt
  let p : Fin 2 → ℝ := ![0, p₁]
  have hp₀Fix : IsFixedPt polyReduced (p 0) := by
    simp [p, IsFixedPt, polyReduced]
  have hne : p 0 ≠ p 1 := by
    have hp0 : p 0 = 0 := rfl
    have hp1 : p 1 = p₁ := rfl
    have hlt : p 0 < p 1 := by
      have : (0 : ℝ) < 140 / 100 := by norm_num
      linarith [hp₁Mem.1]
    exact hlt.ne
  refine ⟨p, hne, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact hp₀Fix
    · exact hp₁Fix
  · fin_cases i
    · have hMap₀ : MapsTo polyReduced (Icc (p 0 - 1 / 4) (p 0 + 1 / 4))
          (Icc (p 0 - 1 / 4) (p 0 + 1 / 4)) := by
        intro x hx
        simp only [p, Matrix.cons_val_zero, zero_sub, zero_add, mem_Icc] at hx ⊢
        obtain ⟨hlo, hhi, _⟩ :=
          polyReduced_neg_box_bounds x (by linarith [hx.1]) (by linarith [hx.2])
        exact ⟨by linarith, by linarith⟩
      have hBound₀ : ∀ x ∈ Icc (p 0 - 1 / 4) (p 0 + 1 / 4),
          |polyReducedDeriv x| ≤ 86 / 100 := by
        intro x hx
        simp only [p, Matrix.cons_val_zero, zero_sub, zero_add, mem_Icc] at hx
        exact (polyReduced_neg_box_bounds x (by linarith [hx.1]) (by linarith [hx.2])).2.2
      obtain ⟨c₀, hc₀, hRate₀⟩ :=
        scalar_banach_rate_of_Icc (p := p 0) (ε := 1 / 4) (K := 86 / 100)
          (by norm_num) (by norm_num) (by norm_num)
          hasDerivAt_polyReduced hp₀Fix hMap₀ hBound₀
      exact ⟨1 / 4, by norm_num, c₀, hc₀, 86 / 100, ⟨by norm_num, by norm_num⟩, hRate₀⟩
    · have hMap₁ : MapsTo polyReduced (Icc (p 1 - 1 / 25) (p 1 + 1 / 25))
          (Icc (p 1 - 1 / 25) (p 1 + 1 / 25)) := by
        intro x hx
        simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero, mem_Icc] at hx ⊢
        obtain ⟨hlo, hhi, _⟩ := polyReduced_pos_box_bounds x
          (by linarith [hx.1, hp₁Mem.1]) (by linarith [hx.2, hp₁Mem.2])
        exact ⟨by linarith [hp₁Mem.2], by linarith [hp₁Mem.1]⟩
      have hBound₁ : ∀ x ∈ Icc (p 1 - 1 / 25) (p 1 + 1 / 25),
          |polyReducedDeriv x| ≤ 18 / 25 := by
        intro x hx
        simp only [p, Matrix.cons_val_one, Matrix.cons_val_zero, mem_Icc] at hx
        exact (polyReduced_pos_box_bounds x
          (by linarith [hx.1, hp₁Mem.1]) (by linarith [hx.2, hp₁Mem.2])).2.2
      obtain ⟨c₁, hc₁, hRate₁⟩ :=
        scalar_banach_rate_of_Icc (p := p 1) (ε := 1 / 25) (K := 18 / 25)
          (by norm_num) (by norm_num) (by norm_num)
          hasDerivAt_polyReduced hp₁Fix hMap₁ hBound₁
      exact ⟨1 / 25, by norm_num, c₁, hc₁, 18 / 25, ⟨by norm_num, by norm_num⟩, hRate₁⟩

end OneDimPolynomial

/-! ### Three-Dimensional Representation and Dummy-Coordinate Reduction -/

section ThreeDimConstruction

/-- Representation of the three coordinate functions `(f₁, f₂, f₃)` on `ℝ^3` via a single
quartic polynomial activation `polyAct` applied to inner products with `w 0, w 1, w 2`. -/
theorem poly_act_3d_representation :
    let u : Fin 3 → ℝ := ![1, 1, polyC - 1]
    let f₁ : (Fin 3 → ℝ) → ℝ := fun x ↦ polyAct (dotProduct u x)
    let f₂ : (Fin 3 → ℝ) → ℝ := fun _ ↦ 1
    let f₃ : (Fin 3 → ℝ) → ℝ := fun _ ↦ 1
    ∃ (a₀ a₁ a₂ a₃ a₄ : ℝ) (w : Fin 3 → Fin 3 → ℝ),
      (∀ z : ℝ, polyAct z = a₄ * z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀) ∧
      (∀ x : Fin 3 → ℝ, polyAct (dotProduct (w 0) x) = f₁ x) ∧
      (∀ x : Fin 3 → ℝ, polyAct (dotProduct (w 1) x) = f₂ x) ∧
      (∀ x : Fin 3 → ℝ, polyAct (dotProduct (w 2) x) = f₃ x) ∧
      w 0 = ![1, 1, polyC - 1] ∧ w 1 = 0 ∧ w 2 = 0 := by
  intro u f₁ f₂ f₃
  refine ⟨1, (8 / 5) * polyC ^ 3 - 3 * polyC, 3 / 2 - (12 / 5) * polyC ^ 2,
    (8 / 5) * polyC, -(2 / 5), ![u, 0, 0], fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, rfl, rfl, rfl⟩
  · intro x
    simp [f₂]
  · intro x
    simp [f₃]

/-- Evaluating the first coordinate `f₁` on `[x₁, 1, 1]ᵀ` reduces `polyAct (dotProduct u x)` to
`polyReduced x₁ = -(2 / 5) * x₁ ^ 4 + (3 / 2) * x₁ ^ 2`. -/
theorem poly_dummy_reduction (x₁ : ℝ) :
    let u : Fin 3 → ℝ := ![1, 1, polyC - 1]
    polyAct (dotProduct u ![x₁, 1, 1]) = -(2 / 5) * x₁ ^ 4 + (3 / 2) * x₁ ^ 2 := by
  intro u
  have hdot : dotProduct u ![x₁, 1, 1] = x₁ + polyC := by
    simp [u, dotProduct, Fin.sum_univ_three]
  rw [hdot, polyAct_shift]
  rfl

/-- Three-dimensional looped neural network with bias `0` and activation `polyAct` possessing two
distinct fixed points with local geometric convergence on `[p_i,1 - ε, p_i,1 + ε] × {1} × {1}`. -/
theorem poly_nn_3d_two_fixed_points :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 2 → Fin 3 → ℝ),
      p 0 ≠ p 1 ∧
      (∀ i : Fin 2, IsFixedPt (loopLayer W 0 polyAct) (p i)) ∧
      ∀ i : Fin 2, ∃ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∃ K ∈ Ico (0 : ℝ) 1,
        ∀ x₀ : Fin 3 → ℝ, x₀ 0 ∈ Icc (p i 0 - ε) (p i 0 + ε) → x₀ 1 = 1 → x₀ 2 = 1 →
          Tendsto (fun t ↦ loopedNN W 0 polyAct t x₀) atTop (𝓝 (p i)) ∧
          ∀ t : ℕ, 2 ≤ t → ‖loopedNN W 0 polyAct t x₀ - p i‖ ≤ K ^ t * (c * ε) := by
  let W : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 1, polyC - 1], (0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)]
  have hstep : ∀ x₁ : ℝ, loopLayer W 0 polyAct ![x₁, 1, 1] = ![polyReduced x₁, 1, 1] := by
    intro x₁
    ext j
    fin_cases j
    · rw [loopLayer_apply]
      simpa [W, Matrix.mulVec, polyReduced] using poly_dummy_reduction x₁
    · rw [loopLayer_apply]
      simp [W, Matrix.mulVec, dotProduct]
    · rw [loopLayer_apply]
      simp [W, Matrix.mulVec, dotProduct]
  have hiter : ∀ (t : ℕ) (x₁ : ℝ),
      loopedNN W 0 polyAct t ![x₁, 1, 1] = ![polyReduced^[t] x₁, 1, 1] := by
    intro t
    induction t with
    | zero =>
      intro x₁
      simp
    | succ t ih =>
      intro x₁
      rw [loopedNN_succ, ih x₁, hstep, iterate_succ_apply']
  obtain ⟨q, hqne, hqfix, hqconv⟩ := polyReduced_two_fixed_points
  let p : Fin 2 → Fin 3 → ℝ := fun i ↦ ![q i, 1, 1]
  refine ⟨W, p, ?_, ?_, fun i ↦ ?_⟩
  · intro heq
    apply hqne
    have h0 : p 0 0 = p 1 0 := congrArg (fun v : Fin 3 → ℝ ↦ v 0) heq
    simpa [p] using h0
  · intro i
    change loopLayer W 0 polyAct ![q i, 1, 1] = ![q i, 1, 1]
    rw [hstep (q i), hqfix i]
  · obtain ⟨ε, hε, c, hc, K, hK, hRate⟩ := hqconv i
    refine ⟨ε, hε, c, hc, K, ⟨hK.1, lt_trans hK.2 (by norm_num)⟩,
      fun x₀ hx₀ hx1 hx2 ↦ ?_⟩
    have hx₀_vec : x₀ = ![x₀ 0, 1, 1] := by
      ext j
      fin_cases j <;> simp [hx1, hx2]
    have hx₀_mem : x₀ 0 ∈ Icc (q i - ε) (q i + ε) := by
      simpa [p] using hx₀
    obtain ⟨hTend, hErr⟩ := hRate (x₀ 0) hx₀_mem
    refine ⟨?_, fun t ht ↦ ?_⟩
    · have hfn : (fun t ↦ loopedNN W 0 polyAct t x₀) =
          fun t ↦ ![polyReduced^[t] (x₀ 0), (1 : ℝ), 1] := by
        ext t j
        conv_lhs => rw [hx₀_vec, hiter t (x₀ 0)]
      rw [hfn]
      refine tendsto_pi_nhds.mpr fun j ↦ ?_
      fin_cases j
      · simpa [p] using hTend
      · simp [p]
      · simp [p]
    · conv_lhs => rw [hx₀_vec, hiter t (x₀ 0)]
      have hle : (0 : ℝ) ≤ K ^ t * (c * ε) :=
        mul_nonneg (pow_nonneg hK.1 t) (mul_pos hc hε).le
      refine (pi_norm_le_iff_of_nonneg hle).mpr fun j ↦ ?_
      fin_cases j
      · simpa [p, Real.norm_eq_abs] using hErr t ht
      · simpa [p] using hle
      · simpa [p] using hle

/-- Three-dimensional looped neural network without dummy variables (`W = I`, `b = [C, C, C]ᵀ`)
possessing two distinct fixed points with full 3D neighborhoods of geometric convergence. -/
theorem poly_nn_3d_without_dummy :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (p : Fin 2 → Fin 3 → ℝ),
      p 0 ≠ p 1 ∧
      (∀ i : Fin 2, IsFixedPt (loopLayer W b polyAct) (p i)) ∧
      ∀ i : Fin 2, ∃ ε : Fin 3 → ℝ, (∀ j : Fin 3, 0 < ε j) ∧
        ∃ c > (0 : ℝ), ∃ K ∈ Ico (0 : ℝ) 1,
          ∀ x₀ : Fin 3 → ℝ, (∀ j : Fin 3, x₀ j ∈ Icc (p i j - ε j) (p i j + ε j)) →
            Tendsto (fun t ↦ loopedNN W b polyAct t x₀) atTop (𝓝 (p i)) ∧
            ∀ t : ℕ, 2 ≤ t → ‖loopedNN W b polyAct t x₀ - p i‖ ≤ K ^ t * (c * ‖ε‖) := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := 1
  let b : Fin 3 → ℝ := fun _ ↦ polyC
  have hstep : ∀ (x : Fin 3 → ℝ) (j : Fin 3),
      loopLayer W b polyAct x j = polyReduced (x j) := by
    intro x j
    rw [loopLayer_apply]
    simp [W, b, polyAct_shift]
  have hiter : ∀ (t : ℕ) (x : Fin 3 → ℝ) (j : Fin 3),
      loopedNN W b polyAct t x j = polyReduced^[t] (x j) := by
    intro t
    induction t with
    | zero =>
      intro x j
      simp
    | succ t ih =>
      intro x j
      rw [loopedNN_succ, hstep, ih x j, iterate_succ_apply']
  obtain ⟨q, hqne, hqfix, hqconv⟩ := polyReduced_two_fixed_points
  let p : Fin 2 → Fin 3 → ℝ := fun i _ ↦ q i
  refine ⟨W, b, p, ?_, ?_, fun i ↦ ?_⟩
  · intro heq
    apply hqne
    exact congrArg (fun v : Fin 3 → ℝ ↦ v 0) heq
  · intro i
    ext j
    rw [hstep (p i) j]
    exact hqfix i
  · obtain ⟨ε₀, hε₀, c, hc, K, hK, hRate⟩ := hqconv i
    let ε : Fin 3 → ℝ := fun _ ↦ ε₀
    have hnorm_ε : ‖ε‖ = ε₀ := by
      refine le_antisymm ?_ ?_
      · exact (pi_norm_le_iff_of_nonneg hε₀.le).mpr fun _ ↦ by
          simp [ε, abs_of_pos hε₀]
      · simp [ε, abs_of_pos hε₀]
    refine ⟨ε, fun _ ↦ hε₀, c, hc, K, ⟨hK.1, lt_trans hK.2 (by norm_num)⟩,
      fun x₀ hx₀ ↦ ?_⟩
    refine ⟨tendsto_pi_nhds.mpr fun j ↦ ?_, fun t ht ↦ ?_⟩
    · have hfn : (fun t ↦ loopedNN W b polyAct t x₀ j) =
          fun t ↦ polyReduced^[t] (x₀ j) := by
        ext t
        exact hiter t x₀ j
      rw [hfn]
      exact (hRate (x₀ j) (hx₀ j)).1
    · refine (pi_norm_le_iff_of_nonneg
        (mul_nonneg (pow_nonneg hK.1 t) (mul_nonneg hc.le (norm_nonneg ε)))).mpr fun j ↦ ?_
      rw [Pi.sub_apply, hiter t x₀ j, Real.norm_eq_abs, hnorm_ε]
      exact (hRate (x₀ j) (hx₀ j)).2 t ht

end ThreeDimConstruction

/-! ### Exponentially Many Robust Fixed Points in Higher Dimensions -/

section CoupledHigherDim

/-- Coupled `d × d` weight matrix with `1` on the diagonal and `1 / m ^ 2` off the diagonal. -/
noncomputable def coupledWeight (d : ℕ) (m : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k ↦ if j = k then 1 else 1 / m ^ 2

@[simp, grind =]
lemma coupledWeight_apply (d : ℕ) (m : ℝ) (j k : Fin d) :
    coupledWeight d m j k = if j = k then 1 else 1 / m ^ 2 :=
  rfl

/-- Constant bias vector `fun _ ↦ C` in `ℝ^d`. -/
def constBias (d : ℕ) (C : ℝ) : Fin d → ℝ :=
  fun _ ↦ C

@[simp, grind =]
lemma constBias_apply (d : ℕ) (C : ℝ) (j : Fin d) :
    constBias d C j = C :=
  rfl

private noncomputable def offDiagShift {d : ℕ} (m : ℝ) (j : Fin d) (x : Fin d → ℝ) : ℝ :=
  (1 / m ^ 2) * ∑ k : Fin d, if j = k then 0 else x k

private lemma coupledWeight_mulVec_add_bias {d : ℕ} (m : ℝ) (x : Fin d → ℝ) (j : Fin d) :
    ((coupledWeight d m).mulVec x) j + constBias d polyC j =
      (x j + offDiagShift m j x) + polyC := by
  have hterm : ∀ k : Fin d,
      (if j = k then (1 : ℝ) else 1 / m ^ 2) * x k =
        (if j = k then x k else 0) + (1 / m ^ 2) * (if j = k then 0 else x k) := by
    intro k
    by_cases h : j = k <;> simp [h]
  have hsum : ((coupledWeight d m).mulVec x) j = x j + offDiagShift m j x := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [coupledWeight_apply, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiag : (∑ k : Fin d, if j = k then x k else 0) = x j := by
      simp
    rw [hdiag, offDiagShift]
  rw [hsum, constBias_apply]

private lemma abs_offDiagShift_le {d : ℕ} {m : ℝ} (hdm : (d : ℝ) / m ^ 2 ≤ 1 / 20000)
    {x : Fin d → ℝ} (hx : ∀ k : Fin d, |x k| ≤ 3 / 2) (j : Fin d) :
    |offDiagShift m j x| ≤ 1 / 1000 := by
  have hsum : |∑ k : Fin d, if j = k then (0 : ℝ) else x k| ≤ (d : ℝ) * (3 / 2) := by
    calc |∑ k : Fin d, if j = k then (0 : ℝ) else x k|
        ≤ ∑ k : Fin d, |if j = k then (0 : ℝ) else x k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, (3 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          split_ifs
          · norm_num
          · exact hx k
      _ = (d : ℝ) * (3 / 2) := by simp [nsmul_eq_mul]
  calc |offDiagShift m j x|
      = (1 / m ^ 2) * |∑ k : Fin d, if j = k then (0 : ℝ) else x k| := by
          rw [offDiagShift, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (1 / m ^ 2) * ((d : ℝ) * (3 / 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (3 / 2) * ((d : ℝ) / m ^ 2) := by ring
    _ ≤ (3 / 2) * (1 / 20000) := by linarith
    _ ≤ 1 / 1000 := by norm_num

private lemma coupledWeight_row_abs_sum_le {d : ℕ} {m : ℝ}
    (hdm : (d : ℝ) / m ^ 2 ≤ 1 / 20000) (j : Fin d) :
    ∑ k : Fin d, |coupledWeight d m j k| ≤ 101 / 100 := by
  have hterm : ∀ k : Fin d,
      |coupledWeight d m j k| ≤ (if j = k then (1 : ℝ) else 0) + 1 / m ^ 2 := by
    intro k
    by_cases h : j = k
    · simp [h, sq_nonneg m]
    · simp [h]
  calc ∑ k : Fin d, |coupledWeight d m j k|
      ≤ ∑ k : Fin d, ((if j = k then (1 : ℝ) else 0) + 1 / m ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (∑ k : Fin d, if j = k then (1 : ℝ) else 0) + ∑ _k : Fin d, (1 / m ^ 2) :=
        Finset.sum_add_distrib
    _ = 1 + (d : ℝ) / m ^ 2 := by
        simp [nsmul_eq_mul, div_eq_mul_inv, mul_comm]
    _ ≤ 1 + 1 / 20000 := by linarith
    _ ≤ 101 / 100 := by norm_num

private lemma iterate_norm_sub_le_pow {V : Type*} [NormedAddCommGroup V]
    {f : V → V} {p x₀ : V} {K : ℝ} (hK₀ : 0 ≤ K)
    (hStep : ∀ L : ℕ, 1 ≤ L → ‖f^[L] x₀ - p‖ ≤ K * ‖f^[L - 1] x₀ - p‖) :
    ∀ L : ℕ, ‖f^[L] x₀ - p‖ ≤ K ^ L * ‖x₀ - p‖ := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    calc ‖f^[L + 1] x₀ - p‖
        ≤ K * ‖f^[L] x₀ - p‖ := by simpa using hStep (L + 1) (Nat.succ_pos L)
      _ ≤ K * (K ^ L * ‖x₀ - p‖) := mul_le_mul_of_nonneg_left ih hK₀
      _ = K ^ (L + 1) * ‖x₀ - p‖ := by ring

private noncomputable def boxLo (d : ℕ) (σ : Fin d → Bool) (j : Fin d) : ℝ :=
  if σ j then 135 / 100 else -(1 / 4)

private noncomputable def boxHi (d : ℕ) (σ : Fin d → Bool) (j : Fin d) : ℝ :=
  if σ j then 145 / 100 else 1 / 4

private lemma boxLo_le_boxHi {d : ℕ} (σ : Fin d → Bool) (j : Fin d) :
    boxLo d σ j ≤ boxHi d σ j := by
  cases h : σ j
  · simp [boxLo, boxHi, h]
  · simp [boxLo, boxHi, h]
    norm_num

private lemma coupled_box_coord_bounds {d : ℕ} {m : ℝ}
    (hdm : (d : ℝ) / m ^ 2 ≤ 1 / 20000)
    (σ : Fin d → Bool)
    {x : Fin d → ℝ}
    (hx : x ∈ Set.pi univ fun j : Fin d ↦ Icc (boxLo d σ j) (boxHi d σ j))
    (j : Fin d) :
    (if σ j then (137 / 100 : ℝ) ≤ loopLayer (coupledWeight d m) (constBias d polyC) polyAct x j ∧
        loopLayer (coupledWeight d m) (constBias d polyC) polyAct x j ≤ 45 / 32
      else (0 : ℝ) ≤ loopLayer (coupledWeight d m) (constBias d polyC) polyAct x j ∧
        loopLayer (coupledWeight d m) (constBias d polyC) polyAct x j ≤ 1 / 8) ∧
    |polyActDeriv (((coupledWeight d m).mulVec x) j + constBias d polyC j)| *
      (∑ k : Fin d, |coupledWeight d m j k|) ≤ 89 / 100 := by
  have hxk : ∀ k : Fin d, |x k| ≤ 3 / 2 := by
    intro k
    have hk := hx k (mem_univ k)
    cases hσ : σ k <;> simp [boxLo, boxHi, hσ] at hk <;> rw [abs_le] <;>
      constructor <;> linarith
  have hδ : |offDiagShift m j x| ≤ 1 / 1000 := abs_offDiagShift_le hdm hxk j
  have hδ_bounds := abs_le.mp hδ
  have hW : ∑ k : Fin d, |coupledWeight d m j k| ≤ 101 / 100 :=
    coupledWeight_row_abs_sum_le hdm j
  have hLayer : loopLayer (coupledWeight d m) (constBias d polyC) polyAct x j =
      polyReduced (x j + offDiagShift m j x) := by
    rw [loopLayer_apply, coupledWeight_mulVec_add_bias, polyAct_shift]
  have hDeriv : polyActDeriv (((coupledWeight d m).mulVec x) j + constBias d polyC j) =
      polyReducedDeriv (x j + offDiagShift m j x) := by
    rw [coupledWeight_mulVec_add_bias, polyActDeriv_shift]
  have hxj := hx j (mem_univ j)
  rw [hLayer, hDeriv]
  cases hσ : σ j
  · simp only [boxLo, boxHi, hσ, Bool.false_eq_true, ↓reduceIte, mem_Icc] at hxj ⊢
    obtain ⟨hlo, hhi, hd⟩ :=
      polyReduced_neg_box_bounds (x j + offDiagShift m j x)
        (by linarith [hxj.1, hδ_bounds.1]) (by linarith [hxj.2, hδ_bounds.2])
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    calc |polyReducedDeriv (x j + offDiagShift m j x)| * ∑ k : Fin d, |coupledWeight d m j k|
        ≤ (86 / 100) * (101 / 100) :=
          mul_le_mul hd hW (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
      _ ≤ 89 / 100 := by norm_num
  · simp only [boxLo, boxHi, hσ, ↓reduceIte, mem_Icc] at hxj ⊢
    obtain ⟨hlo, hhi, hd⟩ :=
      polyReduced_pos_box_bounds (x j + offDiagShift m j x)
        (by linarith [hxj.1, hδ_bounds.1]) (by linarith [hxj.2, hδ_bounds.2])
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    calc |polyReducedDeriv (x j + offDiagShift m j x)| * ∑ k : Fin d, |coupledWeight d m j k|
        ≤ (18 / 25) * (101 / 100) :=
          mul_le_mul hd hW (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
      _ ≤ 89 / 100 := by norm_num

private lemma coupled_box_mapsTo {d : ℕ} {m : ℝ}
    (hdm : (d : ℝ) / m ^ 2 ≤ 1 / 20000)
    (σ : Fin d → Bool) :
    MapsTo (loopLayer (coupledWeight d m) (constBias d polyC) polyAct)
      (Set.pi univ fun j : Fin d ↦ Icc (boxLo d σ j) (boxHi d σ j))
      (Set.pi univ fun j : Fin d ↦ Icc (boxLo d σ j) (boxHi d σ j)) := by
  intro x hx j _
  obtain ⟨hcoord, _⟩ := coupled_box_coord_bounds hdm σ hx j
  cases hσ : σ j
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hcoord
    simp only [boxLo, boxHi, hσ, Bool.false_eq_true, ↓reduceIte, mem_Icc]
    exact ⟨by linarith [hcoord.1], by linarith [hcoord.2]⟩
  · simp only [hσ, ↓reduceIte] at hcoord
    simp only [boxLo, boxHi, hσ, ↓reduceIte, mem_Icc]
    exact ⟨by linarith [hcoord.1], by linarith [hcoord.2]⟩

private lemma coupled_box_perturbed_mapsTo {d : ℕ} {m : ℝ}
    (hm : 100 ≤ m) (hdm : (d : ℝ) / m ^ 2 ≤ 1 / 20000)
    (σ : Fin d → Bool)
    {h : (Fin d → ℝ) → (Fin d → ℝ)}
    (hh : ∀ x ∈ Set.pi univ (fun j : Fin d ↦ Icc (boxLo d σ j) (boxHi d σ j)),
      ‖h x‖ ≤ 1 / m) :
    ∀ x ∈ Set.pi univ (fun j : Fin d ↦ Icc (boxLo d σ j) (boxHi d σ j)),
      loopLayer (coupledWeight d m) (constBias d polyC) polyAct x + h x ∈
        Set.pi univ (fun j : Fin d ↦ Icc (boxLo d σ j) (boxHi d σ j)) := by
  intro x hx j _
  obtain ⟨hcoord, _⟩ := coupled_box_coord_bounds hdm σ hx j
  have hhj : |h x j| ≤ 1 / 100 := by
    have h1 : |h x j| ≤ ‖h x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (h x) j
    have hm_pos : (0 : ℝ) < 100 := by norm_num
    have h2 : 1 / m ≤ 1 / 100 := one_div_le_one_div_of_le hm_pos hm
    linarith [hh x hx]
  have hhj_bounds := abs_le.mp hhj
  rw [Pi.add_apply]
  cases hσ : σ j
  · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hcoord
    simp only [boxLo, boxHi, hσ, Bool.false_eq_true, ↓reduceIte, mem_Icc]
    exact ⟨by linarith [hcoord.1, hhj_bounds.1], by linarith [hcoord.2, hhj_bounds.2]⟩
  · simp only [hσ, ↓reduceIte] at hcoord
    simp only [boxLo, boxHi, hσ, ↓reduceIte, mem_Icc]
    exact ⟨by linarith [hcoord.1, hhj_bounds.1], by linarith [hcoord.2, hhj_bounds.2]⟩

private lemma coupled_fixedPoints_aux {d : ℕ} (hd : 1 ≤ d) :
    ∃ M₀ : ℝ, (d : ℝ) < M₀ ∧ ∀ m : ℝ, M₀ ≤ m →
      let W := coupledWeight d m
      let b := constBias d polyC
      let ε : Fin d → ℝ := fun _ ↦ 1 / 50
      ∃ p : (Fin d → Bool) → (Fin d → ℝ),
        (∀ σ : Fin d → Bool, IsFixedPt (loopLayer W b polyAct) (p σ)) ∧
        Pairwise (fun σ₁ σ₂ : Fin d → Bool ↦ p σ₁ ≠ p σ₂) ∧
        ∀ σ : Fin d → Bool,
          ∃ K ∈ Ico (0 : ℝ) (9 / 10),
            ∀ x₀ : Fin d → ℝ, ‖x₀ - p σ‖ ≤ ‖ε‖ →
              Tendsto (fun L ↦ loopedNN W b polyAct L x₀) atTop (𝓝 (p σ)) ∧
              (∀ L : ℕ, ‖loopedNN W b polyAct L x₀ - p σ‖ ≤ K ^ L * ‖ε‖) ∧
              ∀ h : (Fin d → ℝ) → (Fin d → ℝ), (∀ x, ‖h x‖ ≤ 1 / m) →
                ∀ seq : ℕ → Fin d → ℝ, seq 0 = x₀ →
                  (∀ t : ℕ, seq (t + 1) = loopLayer W b polyAct (seq t) + h (seq t)) →
                  ∀ t : ℕ, ‖seq t - p σ‖ ≤ K ^ t * ‖ε‖ + 10 / m := by
  refine ⟨100 * (d : ℝ) + 100, by linarith, fun m hm_ge ↦ ?_⟩
  intro W b ε
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_100 : (100 : ℝ) ≤ m := by linarith
  have hm_pos : (0 : ℝ) < m := by linarith
  have hdm : (d : ℝ) / m ^ 2 ≤ 1 / 20000 := by
    have hmul : 20000 * (d : ℝ) ≤ m ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) (by norm_num)]
    linarith
  let B : (Fin d → Bool) → Set (Fin d → ℝ) :=
    fun σ ↦ Set.pi univ fun j : Fin d ↦ Icc (boxLo d σ j) (boxHi d σ j)
  have hZeroBox : ∀ σ : Fin d → Bool,
      ∃! q, IsFixedPtOn (B σ) (loopLayer W b polyAct) q := by
    intro σ
    refine (loopedNN_box_contraction_and_perturbation W b hasDerivAt_polyAct
      (boxLo d σ) (boxHi d σ) (boxLo_le_boxHi σ)
      (coupled_box_mapsTo hdm σ) (K := 89 / 100) (by norm_num) (by norm_num)
      (fun x hx j ↦ (coupled_box_coord_bounds hdm σ hx j).2)
      (h := fun _ ↦ 0) hm_pos
      (fun _ _ ↦ by simpa using div_nonneg zero_le_one hm_pos.le)
      (fun x hx ↦ by simpa using coupled_box_mapsTo hdm σ hx)).1
  let p : (Fin d → Bool) → (Fin d → ℝ) := fun σ ↦ (hZeroBox σ).exists.choose
  have hpOn : ∀ σ : Fin d → Bool, IsFixedPtOn (B σ) (loopLayer W b polyAct) (p σ) :=
    fun σ ↦ (hZeroBox σ).exists.choose_spec
  have hε_le : ‖ε‖ ≤ 1 / 50 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by simp [ε]
  refine ⟨p, fun σ ↦ (hpOn σ).eq, fun σ₁ σ₂ hne heq ↦ ?_, fun σ ↦ ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have h1 := (hpOn σ₁).mem j (mem_univ j)
    have h2 := (hpOn σ₂).mem j (mem_univ j)
    have hpj : p σ₁ j = p σ₂ j := congrArg (fun v : Fin d → ℝ ↦ v j) heq
    cases hσ₁ : σ₁ j <;> cases hσ₂ : σ₂ j
    · exact hj (hσ₁.trans hσ₂.symm)
    · simp only [boxLo, boxHi, hσ₁, Bool.false_eq_true, ↓reduceIte, mem_Icc] at h1
      simp only [boxLo, boxHi, hσ₂, ↓reduceIte, mem_Icc] at h2
      linarith
    · simp only [boxLo, boxHi, hσ₁, ↓reduceIte, mem_Icc] at h1
      simp only [boxLo, boxHi, hσ₂, Bool.false_eq_true, ↓reduceIte, mem_Icc] at h2
      linarith
    · exact hj (hσ₁.trans hσ₂.symm)
  · refine ⟨89 / 100, ⟨by norm_num, by norm_num⟩, fun x₀ hx₀ ↦ ?_⟩
    have hx₀_box : x₀ ∈ B σ := by
      intro j _
      have hcoord := (coupled_box_coord_bounds hdm σ (hpOn σ).mem j).1
      rw [(hpOn σ).eq] at hcoord
      have hdiff : |x₀ j - p σ j| ≤ 1 / 50 := by
        have h1 : |x₀ j - p σ j| ≤ ‖x₀ - p σ‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₀ - p σ) j
        linarith
      have hdiff_bounds := abs_le.mp hdiff
      cases hσ : σ j
      · simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hcoord
        simp only [boxLo, boxHi, hσ, Bool.false_eq_true, ↓reduceIte, mem_Icc]
        exact ⟨by linarith [hcoord.1, hdiff_bounds.1], by linarith [hcoord.2, hdiff_bounds.2]⟩
      · simp only [hσ, ↓reduceIte] at hcoord
        simp only [boxLo, boxHi, hσ, ↓reduceIte, mem_Icc]
        exact ⟨by linarith [hcoord.1, hdiff_bounds.1], by linarith [hcoord.2, hdiff_bounds.2]⟩
    have hBconv : Convex ℝ (B σ) := convex_pi fun j _ ↦ convex_Icc (boxLo d σ j) (boxHi d σ j)
    have hfWithin : ∀ x ∈ B σ,
        HasFDerivWithinAt (loopLayer W b polyAct) (loopLayerFDeriv W b polyActDeriv x) (B σ) x :=
      fun x _ ↦ (hasFDerivAt_loopLayer W b hasDerivAt_polyAct x).hasFDerivWithinAt
    have hRowSum : ∀ x ∈ B σ, ∀ j : Fin d,
        ∑ k : Fin d, |(loopLayerFDeriv W b polyActDeriv x (Pi.single k 1)) j| ≤ 89 / 100 := by
      intro x hx j
      calc ∑ k : Fin d, |(loopLayerFDeriv W b polyActDeriv x (Pi.single k 1)) j|
          = ∑ k : Fin d, |polyActDeriv ((W.mulVec x) j + b j)| * |W j k| := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [loopLayerFDeriv_single_apply, abs_mul]
        _ = |polyActDeriv ((W.mulVec x) j + b j)| * ∑ k : Fin d, |W j k| := by
              rw [← Finset.mul_sum]
        _ ≤ 89 / 100 := (coupled_box_coord_bounds hdm σ hx j).2
    have hfCon : IsContractiveOn (B σ) (89 / 100) (loopLayer W b polyAct) :=
      vector_isContractiveOn_of_row_sum_le hBconv hfWithin (by norm_num) (by norm_num) hRowSum
    obtain ⟨_, hVec₀⟩ := loopedNN_box_contraction_and_perturbation W b hasDerivAt_polyAct
      (boxLo d σ) (boxHi d σ) (boxLo_le_boxHi σ)
      (coupled_box_mapsTo hdm σ) (K := 89 / 100) (by norm_num) (by norm_num)
      (fun x hx j ↦ (coupled_box_coord_bounds hdm σ hx j).2)
      (h := fun _ ↦ 0) hm_pos
      (fun _ _ ↦ by simpa using div_nonneg zero_le_one hm_pos.le)
      (fun x hx ↦ by simpa using coupled_box_mapsTo hdm σ hx)
    obtain ⟨_, hTendsto, _, _, hStep, _⟩ := hVec₀ (p σ) (hpOn σ) x₀ hx₀_box
    refine ⟨hTendsto, fun L ↦ ?_, fun h hh seq hseq₀ hseqSucc t ↦ ?_⟩
    · have hpow : ‖loopedNN W b polyAct L x₀ - p σ‖ ≤ (89 / 100 : ℝ) ^ L * ‖x₀ - p σ‖ :=
        iterate_norm_sub_le_pow (by norm_num) hStep L
      have hmul : (89 / 100 : ℝ) ^ L * ‖x₀ - p σ‖ ≤ (89 / 100 : ℝ) ^ L * ‖ε‖ :=
        mul_le_mul_of_nonneg_left hx₀ (pow_nonneg (by norm_num) L)
      exact hpow.trans hmul
    · obtain ⟨_, _, hGeom⟩ := perturbed_contraction_error_bounds hfCon (hpOn σ) hm_pos
        (fun x _ ↦ hh x) (coupled_box_perturbed_mapsTo hm_100 hdm σ fun x _ ↦ hh x)
        hx₀_box hseq₀ hseqSucc
      have hm10_pos : (0 : ℝ) < m / 10 := by positivity
      have hm10_le : m / 10 ≤ (1 - (89 / 100 : ℝ)) * m := by nlinarith
      have hdiv : 1 / ((1 - (89 / 100 : ℝ)) * m) ≤ 10 / m := by
        calc 1 / ((1 - (89 / 100 : ℝ)) * m)
            ≤ 1 / (m / 10) := one_div_le_one_div_of_le hm10_pos hm10_le
          _ = 10 / m := by ring
      have hmul : (89 / 100 : ℝ) ^ t * ‖x₀ - p σ‖ ≤ (89 / 100 : ℝ) ^ t * ‖ε‖ :=
        mul_le_mul_of_nonneg_left hx₀ (pow_nonneg (by norm_num) t)
      linarith [hGeom t]

/-- Exponentially many (`2^d`) distinct robust fixed points for a coupled `d`-dimensional looped
neural network with activation `polyAct`, weight `coupledWeight d m`, and bias `constBias d polyC`,
converging at rate `K < 9 / 10` and remaining within `K ^ t * ‖ε‖ + 20 / m` under perturbations of
sup-norm `≤ 1 / m`. -/
theorem poly_loopedNN_exp_many_robust_fixedPoints {d : ℕ} (hd : 1 ≤ d) :
    ∃ M₀ : ℝ, (d : ℝ) < M₀ ∧ ∀ m : ℝ, M₀ ≤ m →
      let W := coupledWeight d m
      let b := constBias d polyC
      ∃ p : (Fin d → Bool) → (Fin d → ℝ),
        (∀ σ : Fin d → Bool, IsFixedPt (loopLayer W b polyAct) (p σ)) ∧
        Pairwise (fun σ₁ σ₂ : Fin d → Bool ↦ p σ₁ ≠ p σ₂) ∧
        ∀ σ : Fin d → Bool, ∃ ε : Fin d → ℝ, 0 < ‖ε‖ ∧
          ∃ c > (0 : ℝ), ∃ K ∈ Ico (0 : ℝ) (9 / 10),
            ∀ x₀ : Fin d → ℝ, ‖x₀ - p σ‖ ≤ ‖ε‖ →
              Tendsto (fun L ↦ loopedNN W b polyAct L x₀) atTop (𝓝 (p σ)) ∧
              (∀ L : ℕ, 2 ≤ L →
                ‖loopedNN W b polyAct L x₀ - p σ‖ ≤ K ^ L * ‖ε‖ + 20 / m ∧
                ‖loopedNN W b polyAct L x₀ - p σ‖ ≤ K ^ L * (c * ‖ε‖)) ∧
              ∀ h : (Fin d → ℝ) → (Fin d → ℝ), (∀ x, ‖h x‖ ≤ 1 / m) →
                ∀ seq : ℕ → Fin d → ℝ, seq 0 = x₀ →
                  (∀ t : ℕ, seq (t + 1) = loopLayer W b polyAct (seq t) + h (seq t)) →
                  ∀ t : ℕ, ‖seq t - p σ‖ ≤ K ^ t * ‖ε‖ + 20 / m := by
  obtain ⟨M₀, hM₀, hMain⟩ := coupled_fixedPoints_aux hd
  refine ⟨M₀, hM₀, fun m hm_ge ↦ ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le (lt_trans (Nat.cast_pos.mpr hd) hM₀) hm_ge
  obtain ⟨p, hpFix, hpPair, hpConv⟩ := hMain m hm_ge
  let ε : Fin d → ℝ := fun _ ↦ 1 / 50
  have hε_pos : 0 < ‖ε‖ := by
    have h1 : (1 / 50 : ℝ) ≤ ‖ε‖ := by
      simpa [ε, Real.norm_eq_abs] using norm_le_pi_norm ε ⟨0, hd⟩
    linarith
  refine ⟨p, hpFix, hpPair, fun σ ↦ ?_⟩
  obtain ⟨K, hK, hIter⟩ := hpConv σ
  refine ⟨ε, hε_pos, 1, zero_lt_one, K, hK, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hTend, hUnpert, hPert⟩ := hIter x₀ hx₀
  have h10_le_20 : 10 / m ≤ 20 / m :=
    div_le_div_of_nonneg_right (by norm_num) hm_pos.le
  refine ⟨hTend, fun L _ ↦ ⟨?_, ?_⟩, fun h hh seq hseq₀ hseqSucc t ↦ ?_⟩
  · have h20_nonneg : 0 ≤ 20 / m := div_nonneg (by norm_num) hm_pos.le
    have hL : ‖loopedNN (coupledWeight d m) (constBias d polyC) polyAct L x₀ - p σ‖ ≤
        K ^ L * ‖ε‖ := hUnpert L
    linarith
  · simpa [ε] using hUnpert L
  · have ht : ‖seq t - p σ‖ ≤ K ^ t * ‖ε‖ + 10 / m := hPert h hh seq hseq₀ hseqSucc t
    linarith

/-- Three-dimensional specialization of `poly_loopedNN_exp_many_robust_fixedPoints` yielding two
distinct robust fixed points `p 0, p 1` with `+ 10 / m` perturbation error bounds. -/
theorem poly_nn_3d_robust_fixed_points :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (m : ℝ) (p : Fin 2 → Fin 3 → ℝ),
      0 < m ∧ p 0 ≠ p 1 ∧
      (∀ i : Fin 2, IsFixedPt (loopLayer W b polyAct) (p i)) ∧
      ∀ i : Fin 2, ∃ ε : Fin 3 → ℝ, (∀ j : Fin 3, 0 < ε j) ∧
        ∃ K ∈ Icc (0 : ℝ) (9 / 10),
          ∀ x₀ : Fin 3 → ℝ, (∀ j : Fin 3, x₀ j ∈ Icc (p i j - ε j) (p i j + ε j)) →
            Tendsto (fun t ↦ loopedNN W b polyAct t x₀) atTop (𝓝 (p i)) ∧
            (∀ t : ℕ, 2 ≤ t →
              ‖loopedNN W b polyAct t x₀ - p i‖ ≤ K ^ t * ‖ε‖ + 10 / m) ∧
            ∀ h : (Fin 3 → ℝ) → (Fin 3 → ℝ), (∀ x, ‖h x‖ ≤ 1 / m) →
              ∀ seq : ℕ → Fin 3 → ℝ, seq 0 = x₀ →
                (∀ t : ℕ, seq (t + 1) = loopLayer W b polyAct (seq t) + h (seq t)) →
                ∀ t : ℕ, ‖seq t - p i‖ ≤ K ^ t * ‖ε‖ + 10 / m := by
  obtain ⟨M₀, hM₀, hMain⟩ := coupled_fixedPoints_aux (d := 3) (by norm_num)
  have hm_pos : 0 < M₀ := lt_trans (by norm_num) hM₀
  obtain ⟨pBool, hpFix, hpPair, hpConv⟩ := hMain M₀ le_rfl
  let σ₀ : Fin 3 → Bool := fun _ ↦ true
  let σ₁ : Fin 3 → Bool := fun _ ↦ false
  have hσ_ne : σ₀ ≠ σ₁ := by
    intro heq
    have h0 : σ₀ 0 = σ₁ 0 := congrArg (fun f : Fin 3 → Bool ↦ f 0) heq
    simp [σ₀, σ₁] at h0
  let p : Fin 2 → Fin 3 → ℝ := ![pBool σ₀, pBool σ₁]
  let ε : Fin 3 → ℝ := fun _ ↦ 1 / 50
  have hε_norm : ‖ε‖ = 1 / 50 := by
    refine le_antisymm ?_ ?_
    · exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by
        simp [ε]
    · simp [ε]
  refine ⟨coupledWeight 3 M₀, constBias 3 polyC, M₀, p, hm_pos, hpPair hσ_ne, ?_, fun i ↦ ?_⟩
  · intro i
    fin_cases i
    · exact hpFix σ₀
    · exact hpFix σ₁
  · have hσ : ∀ i : Fin 2, ∃ σ : Fin 3 → Bool, p i = pBool σ := by
      intro i
      fin_cases i
      · exact ⟨σ₀, rfl⟩
      · exact ⟨σ₁, rfl⟩
    obtain ⟨σ, hp_eq⟩ := hσ i
    obtain ⟨K, hK, hIter⟩ := hpConv σ
    refine ⟨ε, fun _ ↦ by norm_num, K, ⟨hK.1, hK.2.le⟩, fun x₀ hx₀ ↦ ?_⟩
    have hx₀_norm : ‖x₀ - pBool σ‖ ≤ ‖ε‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg ε)).mpr fun j ↦ ?_
      have hj := hx₀ j
      simp only [ε, mem_Icc] at hj
      rw [Pi.sub_apply, Real.norm_eq_abs, hε_norm, ← hp_eq, abs_le]
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    obtain ⟨hTend, hUnpert, hPert⟩ := hIter x₀ hx₀_norm
    have h10_pos : 0 < 10 / M₀ := div_pos (by norm_num) hm_pos
    rw [hp_eq]
    refine ⟨hTend, fun t _ ↦ ?_, fun h hh seq hseq₀ hseqSucc t ↦ ?_⟩
    · have ht : ‖loopedNN (coupledWeight 3 M₀) (constBias 3 polyC) polyAct t x₀ - pBool σ‖ ≤
          K ^ t * ‖ε‖ := hUnpert t
      linarith
    · exact hPert h hh seq hseq₀ hseqSucc t

end CoupledHigherDim

end Papers.arxiv_2410_11279

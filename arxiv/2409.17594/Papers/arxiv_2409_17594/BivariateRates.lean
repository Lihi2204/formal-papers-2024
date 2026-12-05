module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaspreet Kaur, Meenu Goyal, Khursheed J.
   Ansari, "Fractional $\alpha$-Bernstein-Kantorovich operators of order $\beta$: A new
   construction and approximation results", arXiv:2409.17594, https://arxiv.org/abs/2409.17594.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17594.AffineAndConvergence
public import PaperLib.NumericalAnalysis.PeetreKFunctional.BivariatePeetre
public import PaperLib.NumericalAnalysis.PeetreKFunctional.BivariateSteklov

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Voronovskaya Asymptotics, Second-Order Smoothness Rates, and Examples

Formalizes Section 3 (Theorems 5, 7, 8) and Section 4 (Examples 1–3) of Kaur, Goyal, and Ansari
(`arXiv:2409.17594v1`): bivariate Voronovskaya asymptotics, the affine-reproducing auxiliary
operator $\hat{K}_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}$, Peetre $K_2$-functional and
$\omega_2$ convergence rates, the product Voronovskaya identity, and non-vacuity witnesses on $I^2$.
-/

@[expose] public section

namespace Papers.arxiv_2409_17594

open Filter Set Topology
open scoped unitInterval

private lemma abs_add6_le (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  linarith [abs_add_le (a + b + c + d + e) f, abs_add_le (a + b + c + d) e,
    abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

/-! ### Section 3, Theorem 5: Bivariate Voronovskaya Asymptotic Formula -/

private lemma abs_bivariateFracKantorovichOp_le_norm {n m : ℕ} {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p| ≤ ‖f‖ := by
  let K := bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
  have hb : |f| ≤ ‖f‖ • (1 : C(unitInterval × unitInterval, ℝ)) := ContinuousMap.le_def.mpr
    fun q ↦ by simpa [Real.norm_eq_abs, smul_eq_mul] using f.norm_coe_le_norm q
  calc |K f p| ≤ K |f| p := K.abs_apply_le_apply_abs f p
    _ ≤ K (‖f‖ • 1) p := K.monotone hb p
    _ = ‖f‖ := by rw [map_smul, bivariateFracKantorovichOp_one]; simp

private lemma bivariateFracKantorovichOp_sub_coords {n m : ℕ} {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        ⟨fun q ↦ (q.1 : ℝ) - (p.1 : ℝ), by fun_prop⟩ p =
      (-(p.1 : ℝ) + 1 / (β₁ + 1)) / ((n : ℝ) + 1) ∧
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        ⟨fun q ↦ (q.2 : ℝ) - (p.2 : ℝ), by fun_prop⟩ p =
      (-(p.2 : ℝ) + 1 / (β₂ + 1)) / ((m : ℝ) + 1) := by
  refine ⟨?_, ?_⟩
  · rw [show (⟨fun q : unitInterval × unitInterval ↦ (q.1 : ℝ) - (p.1 : ℝ), by fun_prop⟩ :
        C(unitInterval × unitInterval, ℝ)) = ⟨fun q ↦ ((ContinuousMap.restrict unitInterval (.id ℝ)
          - ContinuousMap.const unitInterval (p.1 : ℝ)) ^ 1) q.1 * (1 : C(unitInterval, ℝ)) q.2,
          by fun_prop⟩ by ext q; simp,
      bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one,
      ContinuousMap.one_apply, mul_one, ← PositiveLinearMap.centralMoment_def,
      fracAlphaBernsteinKantorovichOp_centralMoment_one]
  · rw [show (⟨fun q : unitInterval × unitInterval ↦ (q.2 : ℝ) - (p.2 : ℝ), by fun_prop⟩ :
        C(unitInterval × unitInterval, ℝ)) = ⟨fun q ↦ (1 : C(unitInterval, ℝ)) q.1 *
          ((ContinuousMap.restrict unitInterval (.id ℝ) -
            ContinuousMap.const unitInterval (p.2 : ℝ)) ^ 1) q.2, by fun_prop⟩ by ext q; simp,
      bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one,
      ContinuousMap.one_apply, one_mul, ← PositiveLinearMap.centralMoment_def,
      fracAlphaBernsteinKantorovichOp_centralMoment_one]

private lemma bivariateFracKantorovichOp_sub_coord_fourth_le {n m : ℕ} {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (p : unitInterval × unitInterval) :
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        ⟨fun q ↦ ((q.1 : ℝ) - (p.1 : ℝ)) ^ 4, by fun_prop⟩ p ≤ 600 / ((n : ℝ) + 1) ^ 2 ∧
      bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        ⟨fun q ↦ ((q.2 : ℝ) - (p.2 : ℝ)) ^ 4, by fun_prop⟩ p ≤ 600 / ((m : ℝ) + 1) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [show (⟨fun q : unitInterval × unitInterval ↦ ((q.1 : ℝ) - (p.1 : ℝ)) ^ 4, by fun_prop⟩ :
        C(unitInterval × unitInterval, ℝ)) = ⟨fun q ↦ ((ContinuousMap.restrict unitInterval (.id ℝ)
          - ContinuousMap.const unitInterval (p.1 : ℝ)) ^ 4) q.1 * (1 : C(unitInterval, ℝ)) q.2,
          by fun_prop⟩ by ext q; simp,
      bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one,
      ContinuousMap.one_apply, mul_one, ← PositiveLinearMap.centralMoment_def]
    exact fracAlphaBernsteinKantorovichOp_centralMoment_four_le n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1
  · rw [show (⟨fun q : unitInterval × unitInterval ↦ ((q.2 : ℝ) - (p.2 : ℝ)) ^ 4, by fun_prop⟩ :
        C(unitInterval × unitInterval, ℝ)) = ⟨fun q ↦ (1 : C(unitInterval, ℝ)) q.1 *
          ((ContinuousMap.restrict unitInterval (.id ℝ) -
            ContinuousMap.const unitInterval (p.2 : ℝ)) ^ 4) q.2, by fun_prop⟩ by ext q; simp,
      bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one,
      ContinuousMap.one_apply, one_mul, ← PositiveLinearMap.centralMoment_def]
    exact fracAlphaBernsteinKantorovichOp_centralMoment_four_le m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2

private lemma mul_bivariateDeltaSqX_bounds {n : ℕ} (hn : 2 ≤ n) {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 < β) (x : unitInterval) :
    (n : ℝ) * bivariateDeltaSqX n α β hα0 hα1 hβ x ≤ 2 ∧
      |(n : ℝ) * bivariateDeltaSqX n α β hα0 hα1 hβ x - (x : ℝ) * (1 - (x : ℝ))| ≤
        4 / ((n : ℝ) + 1) := by
  have hdel : bivariateDeltaSqX n α β hα0 hα1 hβ x =
      (fracAlphaBernsteinKantorovichOp n α β hα0 hα1 hβ).centralMoment 2 x := by
    rw [← bivariateFracKantorovichOp_sub_coordX_sq n 0 α 0 β 1 hα0 hα1 le_rfl zero_le_one hβ
      one_pos (x, 0), show (⟨fun q : unitInterval × unitInterval ↦ ((q.1 : ℝ) - (x : ℝ)) ^ 2,
        by fun_prop⟩ : C(unitInterval × unitInterval, ℝ)) = ⟨fun q ↦
        ((ContinuousMap.restrict unitInterval (.id ℝ) - ContinuousMap.const unitInterval (x : ℝ))
          ^ 2) q.1 * (1 : C(unitInterval, ℝ)) q.2, by fun_prop⟩ by ext q; simp,
      bivariateFracKantorovichOp_tensor, fracAlphaBernsteinKantorovichOp_one,
      ContinuousMap.one_apply, mul_one, ← PositiveLinearMap.centralMoment_def]
  rw [hdel, fracAlphaBernsteinKantorovichOp_centralMoment_two hn]
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hprod_nn : 0 ≤ (x : ℝ) * (1 - (x : ℝ)) := mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)
  have hprod_le : (x : ℝ) * (1 - (x : ℝ)) ≤ 1 := by nlinarith [x.2.1, x.2.2]
  let C₀ : ℝ := (x : ℝ) ^ 2 - 2 * (x : ℝ) / (β + 1) + 2 / ((2 + β) * (1 + β))
  have hC_up : C₀ ≤ 2 := by
    have ht4 : 2 / ((2 + β) * (1 + β)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have ht3 : 0 ≤ 2 * (x : ℝ) / (β + 1) := by have := x.2.1; positivity
    dsimp [C₀]; nlinarith
  have hC_lo : -2 ≤ C₀ := by
    have ht3 : 2 * (x : ℝ) / (β + 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith [x.2.2]
    dsimp [C₀]; nlinarith [sq_nonneg (x : ℝ), (by positivity : 0 ≤ 2 / ((2 + β) * (1 + β)))]
  refine ⟨?_, ?_⟩
  · have hnum : ((n : ℝ) + 2 * (1 - α)) * (x : ℝ) * (1 - (x : ℝ)) +
        (x : ℝ) ^ 2 - 2 * (x : ℝ) / (β + 1) + 2 / ((2 + β) * (1 + β)) ≤ (n : ℝ) + 4 := by
      dsimp [C₀] at hC_up; nlinarith
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (by positivity))
      hn_nn).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (n : ℝ)]
  · rw [show (n : ℝ) * ((((n : ℝ) + 2 * (1 - α)) * (x : ℝ) * (1 - (x : ℝ)) + (x : ℝ) ^ 2 -
        2 * (x : ℝ) / (β + 1) + 2 / ((2 + β) * (1 + β))) / ((n : ℝ) + 1) ^ 2) -
        (x : ℝ) * (1 - (x : ℝ)) = ((-2 * α * (n : ℝ) - 1) * ((x : ℝ) * (1 - (x : ℝ))) +
          (n : ℝ) * C₀) / ((n : ℝ) + 1) ^ 2 by dsimp [C₀]; field_simp [hn1.ne']; ring,
      abs_div, abs_of_pos (sq_pos_of_pos hn1)]
    have ha : |(-2 * α * (n : ℝ) - 1) * ((x : ℝ) * (1 - (x : ℝ)))| ≤ 2 * (n : ℝ) + 1 := by
      rw [abs_mul, abs_of_nonneg hprod_nn,
        show -2 * α * (n : ℝ) - 1 = -(2 * α * (n : ℝ) + 1) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) hprod_le).trans
        (by linarith [mul_le_mul_of_nonneg_right hα1 hn_nn])
    have hb : |(n : ℝ) * C₀| ≤ 2 * (n : ℝ) := by
      rw [abs_mul, abs_of_nonneg hn_nn]; nlinarith [abs_le.mpr ⟨hC_lo, hC_up⟩]
    have hnum_abs :
        |(-2 * α * (n : ℝ) - 1) * ((x : ℝ) * (1 - (x : ℝ))) + (n : ℝ) * C₀| ≤ 4 * ((n : ℝ) + 1) :=
      by linarith [abs_add_le ((-2 * α * (n : ℝ) - 1) * ((x : ℝ) * (1 - (x : ℝ)))) ((n : ℝ) * C₀)]
    exact (div_le_div_of_nonneg_right hnum_abs (sq_pos_of_pos hn1).le).trans_eq
      (by field_simp [hn1.ne'])

/-- **Theorem 5** (Section 3, `main.tex` L419–459, Bivariate Voronovskaya Asymptotic Formula):
For $f \in C^2(I^2)$, $\alpha_1, \alpha_2 \in [0, 1]$, $\beta_1, \beta_2 > 0$, and $p \in I^2$,
$n (K_{n, n}(f; x, y) - f(x, y)) \to (-x + \frac{1}{\beta_1 + 1}) f_x +
(-y + \frac{1}{\beta_2 + 1}) f_y + \frac{1}{2}[x(1 - x) f_{xx} + y(1 - y) f_{yy}]$. -/
theorem tendsto_bivariateFracKantorovichOp_voronovskaya (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f ContinuousMap.unitSquare)
    (p : unitInterval × unitInterval) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
        (bivariateFracKantorovichOp n n α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
          (ContinuousMap.restrictUnitSquare f hf.continuousOn) p - f (p.1, p.2))) atTop
      (𝓝 ((-(p.1 : ℝ) + 1 / (β₁ + 1)) * ContinuousMap.bivariatePartialX f (p.1, p.2) +
          (-(p.2 : ℝ) + 1 / (β₂ + 1)) * ContinuousMap.bivariatePartialY f (p.1, p.2) +
          (1 / 2 : ℝ) * ((p.1 : ℝ) * (1 - (p.1 : ℝ)) *
              ContinuousMap.bivariatePartialXX f (p.1, p.2) +
            (p.2 : ℝ) * (1 - (p.2 : ℝ)) * ContinuousMap.bivariatePartialYY f (p.1, p.2)))) := by
  let fx := ContinuousMap.bivariatePartialX f (p.1, p.2)
  let fy := ContinuousMap.bivariatePartialY f (p.1, p.2)
  let fxx := ContinuousMap.bivariatePartialXX f (p.1, p.2)
  let fxy := ContinuousMap.bivariatePartialXY f (p.1, p.2)
  let fyy := ContinuousMap.bivariatePartialYY f (p.1, p.2)
  let fI := ContinuousMap.restrictUnitSquare f hf.continuousOn
  let eX : C(unitInterval × unitInterval, ℝ) := ⟨fun q ↦ (q.1 : ℝ) - (p.1 : ℝ), by fun_prop⟩
  let eY : C(unitInterval × unitInterval, ℝ) := ⟨fun q ↦ (q.2 : ℝ) - (p.2 : ℝ), by fun_prop⟩
  let eX2 : C(unitInterval × unitInterval, ℝ) := ⟨fun q ↦ ((q.1 : ℝ) - (p.1 : ℝ)) ^ 2, by fun_prop⟩
  let eY2 : C(unitInterval × unitInterval, ℝ) := ⟨fun q ↦ ((q.2 : ℝ) - (p.2 : ℝ)) ^ 2, by fun_prop⟩
  let eXY : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun q ↦ ((q.1 : ℝ) - (p.1 : ℝ)) * ((q.2 : ℝ) - (p.2 : ℝ)), by fun_prop⟩
  let eX4 : C(unitInterval × unitInterval, ℝ) := ⟨fun q ↦ ((q.1 : ℝ) - (p.1 : ℝ)) ^ 4, by fun_prop⟩
  let eY4 : C(unitInterval × unitInterval, ℝ) := ⟨fun q ↦ ((q.2 : ℝ) - (p.2 : ℝ)) ^ 4, by fun_prop⟩
  let T₂ : C(unitInterval × unitInterval, ℝ) := f (p.1, p.2) • 1 + fx • eX + fy • eY +
    ((1 / 2 : ℝ) * fxx) • eX2 + fxy • eXY + ((1 / 2 : ℝ) * fyy) • eY2
  let R : C(unitInterval × unitInterval, ℝ) := fI - T₂
  let dx : ℝ := -(p.1 : ℝ) + 1 / (β₁ + 1); let dy : ℝ := -(p.2 : ℝ) + 1 / (β₂ + 1)
  let ux : ℝ := (p.1 : ℝ) * (1 - (p.1 : ℝ)); let uy : ℝ := (p.2 : ℝ) * (1 - (p.2 : ℝ))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM0, hpeano⟩ :=
    ContinuousMap.abs_sub_bivariateTaylor_peano_le hf p (by positivity : 0 < ε / 8)
  let A : ℝ := |fx| + |fy| + 2 * |fxx| + |fxy| + 2 * |fyy| + 1200 * M
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * A / ε); refine ⟨max 2 N₀, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left 2 N₀).trans hn; have hnN : N₀ ≤ n := (le_max_right 2 N₀).trans hn
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hA_lt : A / ((n : ℝ) + 1) < ε / 2 := by
    rw [div_lt_iff₀ hn1_pos]
    have h1 : 2 * A / ε < (n : ℝ) + 1 :=
      hN₀.trans_le (by linarith [show (N₀ : ℝ) ≤ n from Nat.cast_le.mpr hnN])
    have hmul := mul_lt_mul_of_pos_right h1 hε; rw [div_mul_cancel₀ _ hε.ne'] at hmul; linarith
  have hdx : |dx| ≤ 1 := abs_le.mpr
    ⟨by dsimp [dx]; linarith [p.1.2.2, (by positivity : 0 < 1 / (β₁ + 1))],
     by dsimp [dx]; linarith [p.1.2.1,
       div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ β₁ + 1) (by positivity)]⟩
  have hdy : |dy| ≤ 1 := abs_le.mpr
    ⟨by dsimp [dy]; linarith [p.2.2.2, (by positivity : 0 < 1 / (β₂ + 1))],
     by dsimp [dy]; linarith [p.2.2.1,
       div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ β₂ + 1) (by positivity)]⟩
  set Kn := bivariateFracKantorovichOp n n α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
  have hK1 : Kn 1 = 1 := bivariateFracKantorovichOp_one n n α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
  have hmXY_1 : Kn eX p = dx / ((n : ℝ) + 1) ∧ Kn eY p = dy / ((n : ℝ) + 1) :=
    bivariateFracKantorovichOp_sub_coords hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p
  have hd2x : (n : ℝ) * Kn eX2 p ≤ 2 ∧ |(n : ℝ) * Kn eX2 p - ux| ≤ 4 / ((n : ℝ) + 1) := by
    rw [bivariateFracKantorovichOp_sub_coordX_sq]
    exact mul_bivariateDeltaSqX_bounds hn2 hα₁0 hα₁1 hβ₁ p.1
  have hd2y : (n : ℝ) * Kn eY2 p ≤ 2 ∧ |(n : ℝ) * Kn eY2 p - uy| ≤ 4 / ((n : ℝ) + 1) := by
    rw [bivariateFracKantorovichOp_sub_coordY_sq]
    exact mul_bivariateDeltaSqX_bounds hn2 hα₂0 hα₂1 hβ₂ p.2
  have hmXY : Kn eXY p = (dx / ((n : ℝ) + 1)) * (dy / ((n : ℝ) + 1)) :=
    bivariateFracKantorovichOp_mixed_centralMoment n n α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p
  have hb4 : Kn eX4 p ≤ 600 / ((n : ℝ) + 1) ^ 2 ∧ Kn eY4 p ≤ 600 / ((n : ℝ) + 1) ^ 2 :=
    bivariateFracKantorovichOp_sub_coord_fourth_le hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p
  rw [Real.dist_eq]; change |(n : ℝ) * (Kn fI p - f (p.1, p.2)) -
    (dx * fx + dy * fy + (1 / 2 : ℝ) * (ux * fxx + uy * fyy))| < ε; clear_value Kn
  have h1st : ∀ (c d : ℝ), |d| ≤ 1 →
      |(n : ℝ) * (c * (d / ((n : ℝ) + 1))) - d * c| ≤ |c| / ((n : ℝ) + 1) := fun c d hd ↦ by
    rw [show (n : ℝ) * (c * (d / ((n : ℝ) + 1))) - d * c = -(c * d) / ((n : ℝ) + 1) by
        field_simp [hn1_pos.ne']; ring, abs_div, abs_neg, abs_mul, abs_of_pos hn1_pos]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg c) hd) hn1_pos.le
  have h2nd : ∀ (c d u : ℝ), |(n : ℝ) * d - u| ≤ 4 / ((n : ℝ) + 1) →
      |(n : ℝ) * (((1 / 2 : ℝ) * c) * d) - (1 / 2 : ℝ) * (u * c)| ≤ 2 * |c| / ((n : ℝ) + 1) :=
    fun c d u hdu ↦ by
      rw [show (n : ℝ) * (((1 / 2 : ℝ) * c) * d) - (1 / 2 : ℝ) * (u * c) =
          ((1 / 2 : ℝ) * c) * ((n : ℝ) * d - u) by ring,
        abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact (mul_le_mul_of_nonneg_left hdu (by positivity)).trans_eq (by ring)
  have herr1 := hmXY_1.1 ▸ h1st fx dx hdx; have herr2 := hmXY_1.2 ▸ h1st fy dy hdy
  have herr3 := h2nd fxx (Kn eX2 p) ux hd2x.2; have herr4 := h2nd fyy (Kn eY2 p) uy hd2y.2
  have herr_xy : |(n : ℝ) * (fxy * Kn eXY p)| ≤ |fxy| / ((n : ℝ) + 1) := by
    rw [hmXY, show (n : ℝ) * (fxy * ((dx / ((n : ℝ) + 1)) * (dy / ((n : ℝ) + 1)))) =
        fxy * (dx * dy) * ((n : ℝ) / ((n : ℝ) + 1) ^ 2) by field_simp [hn1_pos.ne'],
      abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) ^ 2)]
    have hn_le : (n : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hn1_pos) hn1_pos]; nlinarith
    have hdxy : |dx| * |dy| ≤ 1 := (mul_le_mul hdx hdy (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hdxy (abs_nonneg fxy)) hn_le
      (by positivity) (by positivity)).trans_eq (by ring)
  have hR_dom : |R| ≤ (ε / 8) • (eX2 + eY2) + M • (eX4 + eY4) := ContinuousMap.le_def.mpr fun q ↦ by
    have hRq : R q = f (q.1, q.2) - f (p.1, p.2) - fx * ((q.1 : ℝ) - (p.1 : ℝ)) -
        fy * ((q.2 : ℝ) - (p.2 : ℝ)) - (1 / 2 : ℝ) * (fxx * ((q.1 : ℝ) - (p.1 : ℝ)) ^ 2 +
          2 * fxy * ((q.1 : ℝ) - (p.1 : ℝ)) * ((q.2 : ℝ) - (p.2 : ℝ)) +
          fyy * ((q.2 : ℝ) - (p.2 : ℝ)) ^ 2) := by dsimp [R, fI, T₂, eX, eY, eX2, eY2, eXY]; ring
    change |R q| ≤ _; rw [hRq]; exact hpeano q
  have herr_R : |(n : ℝ) * Kn R p| ≤ ε / 2 + (1200 * M) / ((n : ℝ) + 1) := by
    rw [abs_mul, abs_of_nonneg hn_nn]
    have hKR : |Kn R p| ≤ (ε / 8) * (Kn eX2 p + Kn eY2 p) + M * (Kn eX4 p + Kn eY4 p) := by
      calc |Kn R p| ≤ Kn |R| p := Kn.abs_apply_le_apply_abs R p
        _ ≤ Kn ((ε / 8) • (eX2 + eY2) + M • (eX4 + eY4)) p := Kn.monotone hR_dom p
        _ = (ε / 8) * (Kn eX2 p + Kn eY2 p) + M * (Kn eX4 p + Kn eY4 p) := by
            simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
              smul_eq_mul]
    have hsum4 : Kn eX4 p + Kn eY4 p ≤ 1200 / ((n : ℝ) + 1) ^ 2 :=
      (add_le_add hb4.1 hb4.2).trans_eq (by ring)
    have hd4 : (n : ℝ) * (Kn eX4 p + Kn eY4 p) ≤ 1200 / ((n : ℝ) + 1) := by
      refine (mul_le_mul_of_nonneg_left hsum4 hn_nn).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (sq_pos_of_pos hn1_pos) hn1_pos]
      nlinarith [sq_nonneg (n : ℝ)]
    have hd2_sum : (n : ℝ) * (Kn eX2 p + Kn eY2 p) ≤ 4 := by rw [mul_add]; linarith [hd2x.1, hd2y.1]
    calc (n : ℝ) * |Kn R p|
        ≤ (ε / 8) * ((n : ℝ) * (Kn eX2 p + Kn eY2 p)) + M * ((n : ℝ) * (Kn eX4 p + Kn eY4 p)) := by
          linarith [mul_le_mul_of_nonneg_left hKR hn_nn]
      _ ≤ (ε / 8) * 4 + M * (1200 / ((n : ℝ) + 1)) := add_le_add
          (mul_le_mul_of_nonneg_left hd2_sum (by positivity)) (mul_le_mul_of_nonneg_left hd4 hM0)
      _ = ε / 2 + (1200 * M) / ((n : ℝ) + 1) := by ring
  have hKf : Kn fI p - f (p.1, p.2) = fx * Kn eX p + fy * Kn eY p + ((1 / 2 : ℝ) * fxx) * Kn eX2 p +
      fxy * Kn eXY p + ((1 / 2 : ℝ) * fyy) * Kn eY2 p + Kn R p := by
    rw [show fI = T₂ + R by dsimp [R]; abel]; dsimp [T₂]
    simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, hK1, ContinuousMap.one_apply, mul_one]; ring
  rw [show (n : ℝ) * (Kn fI p - f (p.1, p.2)) -
      (dx * fx + dy * fy + (1 / 2 : ℝ) * (ux * fxx + uy * fyy)) =
      ((n : ℝ) * (fx * Kn eX p) - dx * fx) + ((n : ℝ) * (fy * Kn eY p) - dy * fy) +
      ((n : ℝ) * (((1 / 2 : ℝ) * fxx) * Kn eX2 p) - (1 / 2 : ℝ) * (ux * fxx)) +
      ((n : ℝ) * (((1 / 2 : ℝ) * fyy) * Kn eY2 p) - (1 / 2 : ℝ) * (uy * fyy)) +
      ((n : ℝ) * (fxy * Kn eXY p)) + ((n : ℝ) * Kn R p) by rw [hKf]; ring]
  have hsum_A : |fx| / ((n : ℝ) + 1) + |fy| / ((n : ℝ) + 1) + 2 * |fxx| / ((n : ℝ) + 1) +
      2 * |fyy| / ((n : ℝ) + 1) + |fxy| / ((n : ℝ) + 1) + (1200 * M) / ((n : ℝ) + 1) =
      A / ((n : ℝ) + 1) := by dsimp [A]; ring
  exact (abs_add6_le _ _ _ _ _ _).trans_lt (by linarith)

/-! ### Section 3, Theorem 7: Auxiliary Operator and Second-Order Smoothness Rate -/

/-- Auxiliary first-moment point $\bigl(\frac{n x}{n + 1} + \frac{1}{(\beta_1 + 1)(n + 1)},\,
\frac{m y}{m + 1} + \frac{1}{(\beta_2 + 1)(m + 1)}\bigr) \in I^2$ (`main.tex` L508–510). -/
noncomputable def bivariateFirstMomentPt (n m : ℕ) (β₁ β₂ : ℝ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (p : unitInterval × unitInterval) : unitInterval × unitInterval :=
  have hmem : ∀ (k : ℕ) {β : ℝ}, 0 < β → ∀ x : unitInterval,
      (k : ℝ) * (x : ℝ) / ((k : ℝ) + 1) + 1 / ((β + 1) * ((k : ℝ) + 1)) ∈ I :=
    fun k {β} hβ x ↦ by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hx0 : 0 ≤ (x : ℝ) := x.2.1
      refine ⟨by positivity, ?_⟩
      rw [show (k : ℝ) * (x : ℝ) / ((k : ℝ) + 1) + 1 / ((β + 1) * ((k : ℝ) + 1)) =
          ((k : ℝ) * (x : ℝ) + 1 / (β + 1)) / ((k : ℝ) + 1) by
        field_simp [hk1.ne', (show β + 1 ≠ 0 by linarith)], div_le_one hk1]
      nlinarith [x.2.2, Nat.cast_nonneg (α := ℝ) k,
        div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ β + 1) (by positivity)]
  (⟨(n : ℝ) * (p.1 : ℝ) / ((n : ℝ) + 1) + 1 / ((β₁ + 1) * ((n : ℝ) + 1)), hmem n hβ₁ p.1⟩,
   ⟨(m : ℝ) * (p.2 : ℝ) / ((m : ℝ) + 1) + 1 / ((β₂ + 1) * ((m : ℝ) + 1)), hmem m hβ₂ p.2⟩)

/-- First coordinate of `bivariateFirstMomentPt`. -/
@[simp, grind =]
lemma coe_fst_bivariateFirstMomentPt (n m : ℕ) (β₁ β₂ : ℝ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (p : unitInterval × unitInterval) : ((bivariateFirstMomentPt n m β₁ β₂ hβ₁ hβ₂ p).1 : ℝ) =
      (n : ℝ) * (p.1 : ℝ) / ((n : ℝ) + 1) + 1 / ((β₁ + 1) * ((n : ℝ) + 1)) := rfl

/-- Second coordinate of `bivariateFirstMomentPt`. -/
@[simp, grind =]
lemma coe_snd_bivariateFirstMomentPt (n m : ℕ) (β₁ β₂ : ℝ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (p : unitInterval × unitInterval) : ((bivariateFirstMomentPt n m β₁ β₂ hβ₁ hβ₂ p).2 : ℝ) =
      (m : ℝ) * (p.2 : ℝ) / ((m : ℝ) + 1) + 1 / ((β₂ + 1) * ((m : ℝ) + 1)) := rfl

/-- Auxiliary affine-reproducing operator $\hat{K}_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}$
(Section 3, `main.tex` L508–510). -/
noncomputable def auxBivariateFracKantorovichOp (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    C(unitInterval × unitInterval, ℝ) →ₗ[ℝ] C(unitInterval × unitInterval, ℝ) where
  toFun f := bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f + f -
    f.comp ⟨bivariateFirstMomentPt n m β₁ β₂ hβ₁ hβ₂, by
      unfold bivariateFirstMomentPt
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _) <;>
        fun_prop⟩
  map_add' f g := by ext p; simp; ring
  map_smul' c f := by ext p; simp [smul_eq_mul]; ring

/-- Pointwise evaluation of `auxBivariateFracKantorovichOp` (`main.tex` L508–510). -/
lemma auxBivariateFracKantorovichOp_apply (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p =
      bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p + f p -
        f (bivariateFirstMomentPt n m β₁ β₂ hβ₁ hβ₂ p) := rfl

/-- Constant reproduction $\hat{K}_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(1) = 1$. -/
@[simp]
theorem auxBivariateFracKantorovichOp_one (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ 1 = 1 := by
  ext p; simp [auxBivariateFracKantorovichOp_apply]

/-- First-variable central moment $\hat{K}(t - x; x, y) = 0$ (`main.tex` L513). -/
theorem auxBivariateFracKantorovichOp_sub_coordX (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (p : unitInterval × unitInterval) :
    auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        ⟨fun q ↦ (q.1 : ℝ) - (p.1 : ℝ), by fun_prop⟩ p = 0 := by
  rw [auxBivariateFracKantorovichOp_apply,
    (bivariateFracKantorovichOp_sub_coords hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p).1]
  simp only [ContinuousMap.coe_mk, sub_self, coe_fst_bivariateFirstMomentPt]
  field_simp [(show ((n : ℝ) + 1) ≠ 0 by positivity), (show β₁ + 1 ≠ 0 by linarith)]; ring

/-- Second-variable central moment $\hat{K}(s - y; x, y) = 0$ (`main.tex` L514). -/
theorem auxBivariateFracKantorovichOp_sub_coordY (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (p : unitInterval × unitInterval) :
    auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        ⟨fun q ↦ (q.2 : ℝ) - (p.2 : ℝ), by fun_prop⟩ p = 0 := by
  rw [auxBivariateFracKantorovichOp_apply,
    (bivariateFracKantorovichOp_sub_coords hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p).2]
  simp only [ContinuousMap.coe_mk, sub_self, coe_snd_bivariateFirstMomentPt]
  field_simp [(show ((m : ℝ) + 1) ≠ 0 by positivity), (show β₂ + 1 ≠ 0 by linarith)]; ring

/-- Exact reproduction of bivariate affine functions $\hat{K}(a t + b s + c; p) = a x + b y + c$. -/
theorem auxBivariateFracKantorovichOp_affine (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (a b c : ℝ) (p : unitInterval × unitInterval) :
    auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        ⟨fun q ↦ a * (q.1 : ℝ) + b * (q.2 : ℝ) + c, by fun_prop⟩ p =
      a * (p.1 : ℝ) + b * (p.2 : ℝ) + c := by
  rw [show (⟨fun q : unitInterval × unitInterval ↦ a * (q.1 : ℝ) + b * (q.2 : ℝ) + c, by fun_prop⟩ :
      C(unitInterval × unitInterval, ℝ)) = (a * (p.1 : ℝ) + b * (p.2 : ℝ) + c) • 1 +
        a • ⟨fun q ↦ (q.1 : ℝ) - (p.1 : ℝ), by fun_prop⟩ +
        b • ⟨fun q ↦ (q.2 : ℝ) - (p.2 : ℝ), by fun_prop⟩ by ext q; simp [smul_eq_mul]; ring,
    map_add, map_add, map_smul, map_smul, map_smul, ContinuousMap.add_apply,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, auxBivariateFracKantorovichOp_one,
    auxBivariateFracKantorovichOp_sub_coordX, auxBivariateFracKantorovichOp_sub_coordY]
  simp [smul_eq_mul]

/-- Uniform norm bound $|\hat{K}(f; x, y)| \le 3 \|f\|_{C(I^2)}$ (`main.tex` L542). -/
theorem abs_auxBivariateFracKantorovichOp_le (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    |auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p| ≤ 3 * ‖f‖ := by
  rw [auxBivariateFracKantorovichOp_apply]
  have b1 := abs_bivariateFracKantorovichOp_le_norm (n := n) (m := m)
    hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p
  have b2 : |f p| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm p
  have b3 : |f (bivariateFirstMomentPt n m β₁ β₂ hβ₁ hβ₂ p)| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
  have t1 := abs_sub_le
    (bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p + f p) 0
    (f (bivariateFirstMomentPt n m β₁ β₂ hβ₁ hβ₂ p))
  rw [sub_zero, zero_sub, abs_neg] at t1
  linarith [abs_add_le
    (bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p) (f p)]

/-- Second-order scale $\Theta_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(x, y)$ (`L498–500`). -/
noncomputable def bivariateTheta (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (p : unitInterval × unitInterval) : ℝ :=
  bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
      ⟨fun q ↦ ((q.1 : ℝ) - (p.1 : ℝ)) ^ 2, by fun_prop⟩ p +
    ((n : ℝ) * (p.1 : ℝ) / ((n : ℝ) + 1) + 1 / ((β₁ + 1) * ((n : ℝ) + 1))) ^ 2 +
    bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
      ⟨fun q ↦ ((q.2 : ℝ) - (p.2 : ℝ)) ^ 2, by fun_prop⟩ p +
    ((m : ℝ) * (p.2 : ℝ) / ((m : ℝ) + 1) + 1 / ((β₂ + 1) * ((m : ℝ) + 1))) ^ 2

/-- Expression of `bivariateTheta` in terms of `bivariateDeltaSqX` and `bivariateDeltaSqY`. -/
theorem bivariateTheta_eq_deltaSq (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (p : unitInterval × unitInterval) :
    bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p =
      bivariateDeltaSqX n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1 +
        ((n : ℝ) * (p.1 : ℝ) / ((n : ℝ) + 1) + 1 / ((β₁ + 1) * ((n : ℝ) + 1))) ^ 2 +
        bivariateDeltaSqY m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2 +
        ((m : ℝ) * (p.2 : ℝ) / ((m : ℝ) + 1) + 1 / ((β₂ + 1) * ((m : ℝ) + 1))) ^ 2 := by
  rw [bivariateTheta, bivariateFracKantorovichOp_sub_coordX_sq,
    bivariateFracKantorovichOp_sub_coordY_sq]

/-- Strict positivity $\Theta_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(x, y) > 0$ on $I^2$. -/
theorem bivariateTheta_pos (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (p : unitInterval × unitInterval) :
    0 < bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p := by
  rw [bivariateTheta_eq_deltaSq]
  have hx := bivariateDeltaSqX_pos n α₁ β₁ hα₁0 hα₁1 hβ₁ p.1
  have hy := bivariateDeltaSqY_pos m α₂ β₂ hα₂0 hα₂1 hβ₂ p.2; positivity

/-- First-moment shift distance $\mu_{n, m}^{\beta_1, \beta_2}(x, y)$ (`main.tex` L501). -/
noncomputable def bivariateMu (n m : ℕ) (β₁ β₂ : ℝ) (p : unitInterval × unitInterval) : ℝ :=
  Real.sqrt
    (((n : ℝ) * (p.1 : ℝ) / ((n : ℝ) + 1) + 1 / ((β₁ + 1) * ((n : ℝ) + 1)) - (p.1 : ℝ)) ^ 2 +
      ((m : ℝ) * (p.2 : ℝ) / ((m : ℝ) + 1) + 1 / ((β₂ + 1) * ((m : ℝ) + 1)) - (p.2 : ℝ)) ^ 2)

private lemma firstMomentShift_sq_le (n : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (x : unitInterval) :
    ((n : ℝ) * (x : ℝ) / ((n : ℝ) + 1) + 1 / ((β + 1) * ((n : ℝ) + 1)) - (x : ℝ)) ^ 2 ≤
      ((n : ℝ) * (x : ℝ) / ((n : ℝ) + 1) + 1 / ((β + 1) * ((n : ℝ) + 1))) ^ 2 := by
  let u : ℝ := (n : ℝ) * (x : ℝ) / ((n : ℝ) + 1) + 1 / ((β + 1) * ((n : ℝ) + 1))
  change (u - (x : ℝ)) ^ 2 ≤ u ^ 2; have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hprod_nn : 0 ≤ ((n : ℝ) + 1) * (2 * u - (x : ℝ)) := by
    rw [show ((n : ℝ) + 1) * (2 * u - (x : ℝ)) = ((n : ℝ) - 1) * (x : ℝ) + 2 / (β + 1) by
      dsimp [u]; field_simp [hn1.ne', (show β + 1 ≠ 0 by linarith)]; ring]
    rcases eq_or_ne n 0 with rfl | hn0
    · have h2b : 1 ≤ 2 / (β + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
      simp only [CharP.cast_eq_zero, zero_sub, neg_one_mul]; linarith [x.2.2]
    · have hn1_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      have h1 : 0 ≤ ((n : ℝ) - 1) * (x : ℝ) := mul_nonneg (by linarith) x.2.1; positivity
  nlinarith [mul_nonneg x.2.1 (nonneg_of_mul_nonneg_right hprod_nn hn1)]

/-- Quadratic $C^2(I^2)$ bound $|\hat{K}(g; x, y) - g(x, y)| \le \Theta(x, y) \|g\|_{C^2(I^2)}$
for $\beta_1, \beta_2 \in (0, 1]$ (`main.tex` L530–539). -/
theorem abs_auxBivariateFracKantorovichOp_sub_c2_le (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g ContinuousMap.unitSquare)
    (p : unitInterval × unitInterval) :
    |auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        (ContinuousMap.restrictUnitSquare g hg.continuousOn) p - g (p.1, p.2)| ≤
      bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p *
        ContinuousMap.bivariateC2Norm g hg := by
  let gI := ContinuousMap.restrictUnitSquare g hg.continuousOn
  let gx := ContinuousMap.bivariatePartialX g (p.1, p.2)
  let gy := ContinuousMap.bivariatePartialY g (p.1, p.2)
  let eX2 : C(unitInterval × unitInterval, ℝ) := ⟨fun q ↦ ((q.1 : ℝ) - (p.1 : ℝ)) ^ 2, by fun_prop⟩
  let eY2 : C(unitInterval × unitInterval, ℝ) := ⟨fun q ↦ ((q.2 : ℝ) - (p.2 : ℝ)) ^ 2, by fun_prop⟩
  let L_aff : C(unitInterval × unitInterval, ℝ) := ⟨fun q ↦ gx * (q.1 : ℝ) + gy * (q.2 : ℝ) +
    (g (p.1, p.2) - gx * (p.1 : ℝ) - gy * (p.2 : ℝ)), by fun_prop⟩
  let R : C(unitInterval × unitInterval, ℝ) := gI - L_aff
  let K := bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
  have haux_eq : auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
      gI p - g (p.1, p.2) = K R p - R (bivariateFirstMomentPt n m β₁ β₂ hβ₁ hβ₂ p) := by
    rw [show gI = L_aff + R by dsimp [R]; abel, map_add, ContinuousMap.add_apply,
      show auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ L_aff p =
        g (p.1, p.2) by rw [auxBivariateFracKantorovichOp_affine]; ring,
      auxBivariateFracKantorovichOp_apply, show R p = 0 by simp [R, gI, L_aff]]; dsimp [K]; ring
  rw [haux_eq]
  have hR_bound : ∀ q : unitInterval × unitInterval, |R q| ≤ ContinuousMap.bivariateC2Norm g hg *
      (((q.1 : ℝ) - (p.1 : ℝ)) ^ 2 + ((q.2 : ℝ) - (p.2 : ℝ)) ^ 2) := fun q ↦ by
    rw [show R q = g (q.1, q.2) - g (p.1, p.2) - gx * ((q.1 : ℝ) - (p.1 : ℝ)) -
      gy * ((q.2 : ℝ) - (p.2 : ℝ)) by simp [R, gI, L_aff]; ring]
    exact ContinuousMap.abs_sub_bivariateTaylor_le hg q p
  have hKR : |K R p| ≤ ContinuousMap.bivariateC2Norm g hg * (K eX2 p + K eY2 p) := by
    calc |K R p| ≤ K |R| p := K.abs_apply_le_apply_abs R p
      _ ≤ K (ContinuousMap.bivariateC2Norm g hg • (eX2 + eY2)) p :=
          K.monotone (ContinuousMap.le_def.mpr hR_bound) p
      _ = ContinuousMap.bivariateC2Norm g hg * (K eX2 p + K eY2 p) := by
          simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
            smul_eq_mul]
  have hRbar : |R (bivariateFirstMomentPt n m β₁ β₂ hβ₁ hβ₂ p)| ≤
      ContinuousMap.bivariateC2Norm g hg *
        (((n : ℝ) * (p.1 : ℝ) / ((n : ℝ) + 1) + 1 / ((β₁ + 1) * ((n : ℝ) + 1))) ^ 2 +
          ((m : ℝ) * (p.2 : ℝ) / ((m : ℝ) + 1) + 1 / ((β₂ + 1) * ((m : ℝ) + 1))) ^ 2) :=
    (hR_bound _).trans (mul_le_mul_of_nonneg_left
      (by rw [coe_fst_bivariateFirstMomentPt, coe_snd_bivariateFirstMomentPt]
          exact add_le_add (firstMomentShift_sq_le n hβ₁ hβ₁1 p.1)
            (firstMomentShift_sq_le m hβ₂ hβ₂1 p.2)) (ContinuousMap.bivariateC2Norm_nonneg g hg))
  have htri := abs_sub_le (K R p) 0 (R (bivariateFirstMomentPt n m β₁ β₂ hβ₁ hβ₂ p))
  rw [sub_zero, zero_sub, abs_neg] at htri; rw [bivariateTheta]
  change |K R p - R (bivariateFirstMomentPt n m β₁ β₂ hβ₁ hβ₂ p)| ≤
    (K eX2 p + ((n : ℝ) * (p.1 : ℝ) / ((n : ℝ) + 1) + 1 / ((β₁ + 1) * ((n : ℝ) + 1))) ^ 2 +
      K eY2 p + ((m : ℝ) * (p.2 : ℝ) / ((m : ℝ) + 1) + 1 / ((β₂ + 1) * ((m : ℝ) + 1))) ^ 2) *
      ContinuousMap.bivariateC2Norm g hg; linarith

private lemma abs_kantorovich_sub_le_four_peetreTerm {n m : ℕ} {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (f h : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval)
    (hrepro : auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p -
      f p = auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ h p - h p)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g ContinuousMap.unitSquare) :
    |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
      4 * (‖h - ContinuousMap.restrictUnitSquare g hg.continuousOn‖ +
        (bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p / 4) *
          ContinuousMap.bivariateC2Norm g hg) +
      f.bivariateEuclideanModulus (bivariateMu n m β₁ β₂ p) := by
  let Khat := auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
  let gI := ContinuousMap.restrictUnitSquare g hg.continuousOn
  let pbar := bivariateFirstMomentPt n m β₁ β₂ hβ₁ hβ₂ p
  have hmod : |f pbar - f p| ≤ f.bivariateEuclideanModulus (bivariateMu n m β₁ β₂ p) :=
    f.abs_sub_le_bivariateEuclideanModulus
      (by rw [coe_fst_bivariateFirstMomentPt, coe_snd_bivariateFirstMomentPt]; exact le_rfl)
  have hsplit : bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p =
      (f pbar - f p) + Khat (h - gI) p + (Khat gI p - g (p.1, p.2)) + (gI p - h p) := by
    have hK : bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p =
        (f pbar - f p) + (Khat f p - f p) := by
      dsimp [Khat, pbar]; rw [auxBivariateFracKantorovichOp_apply]; ring
    rw [hK, hrepro, show Khat h p - h p = Khat (h - gI) p + (Khat gI p - g (p.1, p.2)) +
        (gI p - h p) by
      rw [Khat.map_sub h gI, ContinuousMap.sub_apply]
      simp only [gI, ContinuousMap.restrictUnitSquare_apply]; ring]; ring
  have b1 := abs_auxBivariateFracKantorovichOp_le n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
    (h - gI) p
  have b2 := abs_auxBivariateFracKantorovichOp_sub_c2_le n m α₁ α₂ β₁ β₂
    hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₁1 hβ₂ hβ₂1 hg p
  have b3 : |gI p - h p| ≤ ‖h - gI‖ := by
    rw [abs_sub_comm]; simpa [Real.norm_eq_abs] using (h - gI).norm_coe_le_norm p
  rw [hsplit]
  linarith [abs_add_le ((f pbar - f p) + Khat (h - gI) p + (Khat gI p - g (p.1, p.2))) (gI p - h p),
    abs_add_le ((f pbar - f p) + Khat (h - gI) p) (Khat gI p - g (p.1, p.2)),
    abs_add_le (f pbar - f p) (Khat (h - gI) p)]

/-- Peetre $K_2$-functional rate $|K(f; p) - f(p)| \le 4 K_2(f, \Theta/4) + \omega(f; \mu)$
(`main.tex` L546–550). -/
theorem abs_bivariateFracKantorovichOp_sub_le_peetreK2 (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
      4 * f.bivariatePeetreK2Functional
          (bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p / 4) +
        f.bivariateEuclideanModulus (bivariateMu n m β₁ β₂ p) := by
  have hinf : (|bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| -
      f.bivariateEuclideanModulus (bivariateMu n m β₁ β₂ p)) / 4 ≤
      f.bivariatePeetreK2Functional
        (bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p / 4) := by
    rw [ContinuousMap.bivariatePeetreK2Functional_def]
    refine le_csInf ⟨_, 0, contDiffOn_const, rfl⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    linarith [abs_kantorovich_sub_le_four_peetreTerm (n := n) (m := m)
      hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₁1 hβ₂ hβ₂1 f f p rfl hg]
  linarith

/-- Butzer–Berens upper bound between Peetre's $K_2$-functional and the second-order modulus of
smoothness (`main.tex:489-492`, Eq. (3.4)):
$$K_2(f; \delta) \le 58254\,\bigl[\omega_2(f; \sqrt{\delta}) + \min(1, \delta)\,\|f\|_{C(I^2)}
\bigr].$$ -/
theorem bivariatePeetreK2Functional_le_omega2_add_min_norm
    (f : C(unitInterval × unitInterval, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    f.bivariatePeetreK2Functional δ ≤
      58254 * (f.bivariateSecondModulus (Real.sqrt δ) + min 1 δ * ‖f‖) :=
  f.bivariatePeetreK2Functional_le_butzerBerens hδ

/-- **Theorem 7 (Pure Second-Modulus Form)** (`\label{thm6}`, Section 3, `main.tex:493-550`):
$|K(f; p) - f(p)| \le 4 \cdot 70422\, \omega_2(f; \sqrt{\Theta}/2) + \omega(f; \mu)$ via exact
affine reproduction of $\hat{K}$ and `exists_affine_bivariatePeetreK2Functional_le`. -/
theorem abs_bivariateFracKantorovichOp_sub_le_secondModulus_pure (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
      4 * 70422 * f.bivariateSecondModulus
          (Real.sqrt (bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p) / 2) +
        f.bivariateEuclideanModulus (bivariateMu n m β₁ β₂ p) := by
  let Θ := bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p
  have hΘ_pos : 0 < Θ := bivariateTheta_pos n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p
  obtain ⟨a, b, c, g, hg, hbound⟩ :=
    ContinuousMap.exists_affine_bivariatePeetreK2Functional_le f (by positivity : 0 < Θ / 4)
  let L_aff : C(unitInterval × unitInterval, ℝ) :=
    ⟨fun q ↦ a * (q.1 : ℝ) + b * (q.2 : ℝ) + c, by fun_prop⟩
  let f₀ : C(unitInterval × unitInterval, ℝ) := f - L_aff
  have hrepro : auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p -
      f p = auxBivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f₀ p -
      f₀ p := by
    have hL := auxBivariateFracKantorovichOp_affine n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
      a b c p
    rw [show f₀ = f - L_aff from rfl, map_sub, ContinuousMap.sub_apply, ContinuousMap.sub_apply,
      hL]; dsimp [L_aff]; ring
  have hnorm_le : ‖f₀ - ContinuousMap.restrictUnitSquare g hg.continuousOn‖ ≤
      70422 * f.bivariateSecondModulus (Real.sqrt Θ / 2) -
        (Θ / 4) * ContinuousMap.bivariateC2Norm g hg := by
    rw [← show Real.sqrt (Θ / 4) = Real.sqrt Θ / 2 by
      rw [Real.sqrt_div hΘ_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    refine (ContinuousMap.norm_le _ ?_).mpr fun q ↦ ?_
    · linarith [hbound p, abs_nonneg (f p - (a * (p.1 : ℝ) + b * (p.2 : ℝ) + c) - g (p.1, p.2))]
    · rw [Real.norm_eq_abs]
      change |f q - (a * (q.1 : ℝ) + b * (q.2 : ℝ) + c) - g (q.1, q.2)| ≤ _; linarith [hbound q]
  have b_main := abs_kantorovich_sub_le_four_peetreTerm (n := n) (m := m)
    hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₁1 hβ₂ hβ₂1 f f₀ p hrepro hg
  dsimp [Θ] at hnorm_le ⊢; linarith

/-- **Theorem 7** (`\label{thm6}`, Section 3, `main.tex` L493–504): quantitative error bound on
$C(I^2)$ with explicit universal constant $C = 70422 > 0$. -/
theorem abs_bivariateFracKantorovichOp_sub_le_thm7 (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
      4 * 70422 * (f.bivariateSecondModulus ((1 / 2 : ℝ) * Real.sqrt
          (bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p)) +
        min 1 ((1 / 4 : ℝ) * bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p)) +
      f.bivariateEuclideanModulus (bivariateMu n m β₁ β₂ p) := by
  have hpure := abs_bivariateFracKantorovichOp_sub_le_secondModulus_pure n m α₁ α₂ β₁ β₂
    hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₁1 hβ₂ hβ₂1 f p
  have hΘ_pos := bivariateTheta_pos n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p
  have hmin_nn : 0 ≤ min 1 ((1 / 4 : ℝ) *
      bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p) :=
    le_min zero_le_one (by positivity)
  rw [show (1 / 2 : ℝ) * Real.sqrt
        (bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p) =
      Real.sqrt (bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p) / 2 by ring]
  linarith

/-- Diagonal $m = n$ specialization of **Theorem 7** (`\label{thm6}`, `main.tex` L496–497). -/
theorem abs_bivariateFracKantorovichOp_diag_sub_le_thm7 (n : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    |bivariateFracKantorovichOp n n α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
      4 * 70422 * (f.bivariateSecondModulus ((1 / 2 : ℝ) * Real.sqrt
          (bivariateTheta n n α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p)) +
        min 1 ((1 / 4 : ℝ) * bivariateTheta n n α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p)) +
      f.bivariateEuclideanModulus (bivariateMu n n β₁ β₂ p) :=
  abs_bivariateFracKantorovichOp_sub_le_thm7 n n α₁ α₂ β₁ β₂
    hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₁1 hβ₂ hβ₂1 f p

/-- Existential universal-constant formulation of **Theorem 7** (`main.tex` L493–504). -/
theorem exists_const_abs_bivariateFracKantorovichOp_sub_le_thm7 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
      (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
      (hβ₁ : 0 < β₁), β₁ ≤ 1 → ∀ (hβ₂ : 0 < β₂), β₂ ≤ 1 →
      ∀ (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval),
      |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
        4 * C * (f.bivariateSecondModulus ((1 / 2 : ℝ) * Real.sqrt
            (bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p)) +
          min 1 ((1 / 4 : ℝ) * bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p)) +
        f.bivariateEuclideanModulus (bivariateMu n m β₁ β₂ p) :=
  ⟨70422, by norm_num, fun n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₁1 hβ₂ hβ₂1 f p ↦
    abs_bivariateFracKantorovichOp_sub_le_thm7 n m α₁ α₂ β₁ β₂
      hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₁1 hβ₂ hβ₂1 f p⟩

/-- Norm-weighted **Theorem 7** bound obtained by substituting Eq. (3.4) (`main.tex:491`,
`bivariatePeetreK2Functional_le_omega2_add_min_norm`) directly into
`abs_bivariateFracKantorovichOp_sub_le_peetreK2`. -/
theorem abs_bivariateFracKantorovichOp_sub_le_thm7_norm (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) :
    |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p| ≤
      4 * 58254 * (f.bivariateSecondModulus ((1 / 2 : ℝ) * Real.sqrt
          (bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p)) +
        min 1 ((1 / 4 : ℝ) * bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p) *
          ‖f‖) +
      f.bivariateEuclideanModulus (bivariateMu n m β₁ β₂ p) := by
  let Θ := bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p
  have hΘ_pos : 0 < Θ := bivariateTheta_pos n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p
  have hk2 := abs_bivariateFracKantorovichOp_sub_le_peetreK2 n m α₁ α₂ β₁ β₂
    hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₁1 hβ₂ hβ₂1 f p
  have hbb := bivariatePeetreK2Functional_le_omega2_add_min_norm f (by positivity : 0 ≤ Θ / 4)
  have hsqrt : Real.sqrt (Θ / 4) = (1 / 2 : ℝ) * Real.sqrt Θ := by
    rw [Real.sqrt_div hΘ_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    ring
  have hdiv : (1 / 4 : ℝ) * Θ = Θ / 4 := by ring
  rw [hsqrt] at hbb
  dsimp [Θ] at hdiv hbb
  rw [hdiv]
  linarith

/-! ### Section 3, Theorem 8: Product Voronovskaya Identity -/

private lemma bivariatePartials_mul {f g : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f ContinuousMap.unitSquare)
    (hg : ContDiffOn ℝ 2 g ContinuousMap.unitSquare)
    {q : ℝ × ℝ} (hq : q ∈ ContinuousMap.unitSquare) :
    ContinuousMap.bivariatePartialX (f * g) q =
      ContinuousMap.bivariatePartialX f q * g q + f q * ContinuousMap.bivariatePartialX g q ∧
    ContinuousMap.bivariatePartialY (f * g) q =
      ContinuousMap.bivariatePartialY f q * g q + f q * ContinuousMap.bivariatePartialY g q ∧
    ContinuousMap.bivariatePartialXX (f * g) q = ContinuousMap.bivariatePartialXX f q * g q +
      2 * ContinuousMap.bivariatePartialX f q * ContinuousMap.bivariatePartialX g q +
      f q * ContinuousMap.bivariatePartialXX g q ∧
    ContinuousMap.bivariatePartialYY (f * g) q = ContinuousMap.bivariatePartialYY f q * g q +
      2 * ContinuousMap.bivariatePartialY f q * ContinuousMap.bivariatePartialY g q +
      f q * ContinuousMap.bivariatePartialYY g q := by
  have hmul_dir : ∀ {r : ℝ × ℝ}, r ∈ ContinuousMap.unitSquare → ∀ v : ℝ × ℝ,
      fderivWithin ℝ (f * g) ContinuousMap.unitSquare r v =
        fderivWithin ℝ f ContinuousMap.unitSquare r v * g r +
          f r * fderivWithin ℝ g ContinuousMap.unitSquare r v := fun {r} hr v ↦ by
    rw [(((hf.differentiableOn (by norm_num) r hr).hasFDerivWithinAt).mul
      ((hg.differentiableOn (by norm_num) r hr).hasFDerivWithinAt)).fderivWithin
      (ContinuousMap.uniqueDiffOn_unitSquare r hr)]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hx_all : ∀ {r : ℝ × ℝ}, r ∈ ContinuousMap.unitSquare →
      ContinuousMap.bivariatePartialX (f * g) r =
        ContinuousMap.bivariatePartialX f r * g r + f r * ContinuousMap.bivariatePartialX g r :=
    fun hr ↦ by simp only [ContinuousMap.bivariatePartialX_def, hmul_dir hr]
  have hy_all : ∀ {r : ℝ × ℝ}, r ∈ ContinuousMap.unitSquare →
      ContinuousMap.bivariatePartialY (f * g) r =
        ContinuousMap.bivariatePartialY f r * g r + f r * ContinuousMap.bivariatePartialY g r :=
    fun hr ↦ by simp only [ContinuousMap.bivariatePartialY_def, hmul_dir hr]
  have hdf := (hf.differentiableOn (by norm_num) q hq).hasFDerivWithinAt
  have hdg := (hg.differentiableOn (by norm_num) q hq).hasFDerivWithinAt
  have hdfx := ((ContinuousMap.contDiffOn_bivariatePartialX hf).differentiableOn
    one_ne_zero q hq).hasFDerivWithinAt
  have hdgx := ((ContinuousMap.contDiffOn_bivariatePartialX hg).differentiableOn
    one_ne_zero q hq).hasFDerivWithinAt
  have hdfy := ((ContinuousMap.contDiffOn_bivariatePartialY hf).differentiableOn
    one_ne_zero q hq).hasFDerivWithinAt
  have hdgy := ((ContinuousMap.contDiffOn_bivariatePartialY hg).differentiableOn
    one_ne_zero q hq).hasFDerivWithinAt
  have huq := ContinuousMap.uniqueDiffOn_unitSquare q hq
  refine ⟨hx_all hq, hy_all hq, ?_, ?_⟩
  · rw [ContinuousMap.bivariatePartialXX_def, fderivWithin_congr (fun _ hr ↦ hx_all hr) (hx_all hq)]
    erw [((hdfx.mul hdg).add (hdf.mul hdgx)).fderivWithin huq]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousMap.bivariatePartialX_def, ContinuousMap.bivariatePartialXX_def]; ring
  · rw [ContinuousMap.bivariatePartialYY_def, fderivWithin_congr (fun _ hr ↦ hy_all hr) (hy_all hq)]
    erw [((hdfy.mul hdg).add (hdf.mul hdgy)).fderivWithin huq]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousMap.bivariatePartialY_def, ContinuousMap.bivariatePartialYY_def]; ring

private lemma tendsto_bivariateFracKantorovichOp_pt_of_c2
    {α₁ α₂ β₁ β₂ : ℝ} (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g ContinuousMap.unitSquare)
    (p : unitInterval × unitInterval) :
    Tendsto (fun n : ℕ ↦ bivariateFracKantorovichOp n n α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
      (ContinuousMap.restrictUnitSquare g hg.continuousOn) p) atTop (𝓝 (g (p.1, p.2))) := by
  have hprod := tendsto_one_div_atTop_nhds_zero_nat.mul
    (tendsto_bivariateFracKantorovichOp_voronovskaya α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ hg p)
  rw [zero_mul] at hprod
  have hdiff : Tendsto (fun n : ℕ ↦
      bivariateFracKantorovichOp n n α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        (ContinuousMap.restrictUnitSquare g hg.continuousOn) p - g (p.1, p.2)) atTop (𝓝 0) :=
    hprod.congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  simpa using hdiff.add_const (g (p.1, p.2))

/-- **Theorem 8** (Section 3, `main.tex` L552–586, Product Voronovskaya Identity):
For $f, g \in C^2(I^2)$, $n[K_{n, n}(f g; x, y) - K_{n, n}(f; x, y) K_{n, n}(g; x, y)] \to
x(1 - x) f_x(x, y) g_x(x, y) + y(1 - y) f_y(x, y) g_y(x, y)$. -/
theorem tendsto_bivariateFracKantorovichOp_mul_voronovskaya (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f ContinuousMap.unitSquare)
    (hg : ContDiffOn ℝ 2 g ContinuousMap.unitSquare) (p : unitInterval × unitInterval) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
        (bivariateFracKantorovichOp n n α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
            (ContinuousMap.restrictUnitSquare f hf.continuousOn *
              ContinuousMap.restrictUnitSquare g hg.continuousOn) p -
          bivariateFracKantorovichOp n n α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
            (ContinuousMap.restrictUnitSquare f hf.continuousOn) p *
          bivariateFracKantorovichOp n n α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
            (ContinuousMap.restrictUnitSquare g hg.continuousOn) p)) atTop
      (𝓝 ((p.1 : ℝ) * (1 - (p.1 : ℝ)) * ContinuousMap.bivariatePartialX f (p.1, p.2) *
            ContinuousMap.bivariatePartialX g (p.1, p.2) +
          (p.2 : ℝ) * (1 - (p.2 : ℝ)) * ContinuousMap.bivariatePartialY f (p.1, p.2) *
            ContinuousMap.bivariatePartialY g (p.1, p.2))) := by
  have hfg : ContDiffOn ℝ 2 (f * g) ContinuousMap.unitSquare := hf.mul hg
  have hmul_eq : ContinuousMap.restrictUnitSquare f hf.continuousOn *
      ContinuousMap.restrictUnitSquare g hg.continuousOn =
      ContinuousMap.restrictUnitSquare (f * g) hfg.continuousOn := by ext q; rfl
  have hvor_fg := tendsto_bivariateFracKantorovichOp_voronovskaya
    α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ hfg p
  have hvor_f := tendsto_bivariateFracKantorovichOp_voronovskaya
    α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ hf p
  have hvor_g := tendsto_bivariateFracKantorovichOp_voronovskaya
    α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ hg p
  have hpt_g := tendsto_bivariateFracKantorovichOp_pt_of_c2 hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ hg p
  have hcomb := (hvor_fg.sub (hvor_g.const_mul (f (p.1, p.2)))).sub (hpt_g.mul hvor_f)
  obtain ⟨pmx, pmy, pmxx, pmyy⟩ := bivariatePartials_mul hf hg (q := (p.1, p.2)) ⟨p.1.2, p.2.2⟩
  rw [pmx, pmy, pmxx, pmyy] at hcomb
  refine Filter.Tendsto.congr (fun n ↦ ?_) (hcomb.mono_right (le_of_eq (congrArg 𝓝 (by ring))))
  rw [← hmul_eq]; simp only [Pi.mul_apply]; ring

/-! ### Section 4: Numerical Examples 1–3 and Joint Non-Vacuity Witnesses -/

/-- Asymptotic differential operator $L^{\beta_1, \beta_2} f(x, y)$ in Theorem 5 (`L422–423`). -/
noncomputable def bivariateVoronovskayaLimit (β₁ β₂ : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (-p.1 + 1 / (β₁ + 1)) * ContinuousMap.bivariatePartialX f p +
    (-p.2 + 1 / (β₂ + 1)) * ContinuousMap.bivariatePartialY f p +
    (1 / 2 : ℝ) * (p.1 * (1 - p.1) * ContinuousMap.bivariatePartialXX f p +
      p.2 * (1 - p.2) * ContinuousMap.bivariatePartialYY f p)

/-- Pointwise approximation error $|K_{n, m}(f; x, y) - f(x, y)|$ (`main.tex` L591). -/
noncomputable def bivariateApproxError (n m : ℕ) (α₁ α₂ β₁ β₂ : ℝ)
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (f : C(unitInterval × unitInterval, ℝ)) (p : unitInterval × unitInterval) : ℝ :=
  |bivariateFracKantorovichOp n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ f p - f p|

private lemma voronovskaya_and_rate_of_contDiff {α₁ α₂ β₁ β₂ : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hβ₁ : 0 < β₁) (hβ₁1 : β₁ ≤ 1) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ ≤ 1)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : unitInterval × unitInterval) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (bivariateFracKantorovichOp n n α₁ α₂ β₁ β₂
        hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ (ContinuousMap.restrictUnitSquare f hf.contDiffOn.continuousOn)
        p - f (p.1, p.2))) atTop (𝓝 (bivariateVoronovskayaLimit β₁ β₂ f (p.1, p.2))) ∧
    ∀ n m : ℕ, bivariateApproxError n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
        (ContinuousMap.restrictUnitSquare f hf.contDiffOn.continuousOn) p ≤
      4 * 70422 * (ContinuousMap.restrictUnitSquare f
          hf.contDiffOn.continuousOn).bivariateSecondModulus
        (Real.sqrt (bivariateTheta n m α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂ p) / 2) +
      (ContinuousMap.restrictUnitSquare f hf.contDiffOn.continuousOn).bivariateEuclideanModulus
        (bivariateMu n m β₁ β₂ p) :=
  ⟨tendsto_bivariateFracKantorovichOp_voronovskaya α₁ α₂ β₁ β₂ hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₂
      hf.contDiffOn p,
   fun n m ↦ abs_bivariateFracKantorovichOp_sub_le_secondModulus_pure n m α₁ α₂ β₁ β₂
      hα₁0 hα₁1 hα₂0 hα₂1 hβ₁ hβ₁1 hβ₂ hβ₂1 _ p⟩

/-- **Example 1** test function $f(x, y) = e^{-x} \sin^2(x y)$ (`main.tex` L591). -/
noncomputable def example1Raw (q : ℝ × ℝ) : ℝ := Real.exp (-q.1) * Real.sin (q.1 * q.2) ^ 2

/-- Global $C^2(\mathbb{R}^2)$ regularity of `example1Raw`. -/
theorem contDiff_example1Raw : ContDiff ℝ 2 example1Raw := by unfold example1Raw; fun_prop

/-- **Example 1** restricted to `C(unitInterval × unitInterval, ℝ)` (`main.tex` L591). -/
noncomputable def example1Fn : C(unitInterval × unitInterval, ℝ) :=
  ContinuousMap.restrictUnitSquare example1Raw contDiff_example1Raw.contDiffOn.continuousOn

/-- Pointwise evaluation of `example1Fn`. -/
@[simp, grind =]
lemma example1Fn_apply (p : unitInterval × unitInterval) :
    example1Fn p = Real.exp (-(p.1 : ℝ)) * Real.sin ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 := rfl

/-- **Example 1** Voronovskaya limit and Theorem 7 error bound for the blue parameter set
($\alpha_1 = \alpha_2 = 4/5, \beta_1 = \beta_2 = 1/2$, `main.tex:591`). -/
theorem example1_voronovskaya_and_rate (p : unitInterval × unitInterval) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (bivariateFracKantorovichOp n n (4 / 5) (4 / 5) (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        example1Fn p - example1Raw (p.1, p.2)))
      atTop (𝓝 (bivariateVoronovskayaLimit (1 / 2) (1 / 2) example1Raw (p.1, p.2))) ∧
    ∀ n m : ℕ, bivariateApproxError n m (4 / 5) (4 / 5) (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        example1Fn p ≤
      4 * 70422 * example1Fn.bivariateSecondModulus (Real.sqrt (bivariateTheta n m (4 / 5) (4 / 5)
          (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) p) / 2) +
        example1Fn.bivariateEuclideanModulus (bivariateMu n m (1 / 2) (1 / 2) p) :=
  voronovskaya_and_rate_of_contDiff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) contDiff_example1Raw p

/-- **Example 1** Voronovskaya limit and Theorem 7 error bound for the green parameter set
($\alpha_1 = 3/10, \alpha_2 = 2/5, \beta_1 = \beta_2 = 1/2$, `main.tex:591`), together with
uniform convergence $K_{n, m, \alpha_1, \alpha_2}^{\beta_1, \beta_2}(f) \to f$ on $I^2$. -/
theorem example1_green_voronovskaya_and_rate (p : unitInterval × unitInterval) :
    Tendsto (fun nm : ℕ × ℕ ↦ bivariateFracKantorovichOp nm.1 nm.2 (3 / 10) (2 / 5) (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        example1Fn) (atTop ×ˢ atTop) (𝓝 example1Fn) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (bivariateFracKantorovichOp n n (3 / 10) (2 / 5) (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        example1Fn p - example1Raw (p.1, p.2)))
      atTop (𝓝 (bivariateVoronovskayaLimit (1 / 2) (1 / 2) example1Raw (p.1, p.2))) ∧
    ∀ n m : ℕ, bivariateApproxError n m (3 / 10) (2 / 5) (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        example1Fn p ≤
      4 * 70422 * example1Fn.bivariateSecondModulus (Real.sqrt (bivariateTheta n m (3 / 10) (2 / 5)
          (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) p) / 2) +
        example1Fn.bivariateEuclideanModulus (bivariateMu n m (1 / 2) (1 / 2) p) :=
  ⟨tendsto_bivariateFracKantorovichOp (3 / 10) (2 / 5) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      example1Fn,
   voronovskaya_and_rate_of_contDiff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) contDiff_example1Raw p⟩

/-- **Example 2** test function $f(x, y) = x^4 y^2 - 2 x^2 y^3 + x y^2$ (`main.tex:604`). -/
def example2Raw (q : ℝ × ℝ) : ℝ := q.1 ^ 4 * q.2 ^ 2 - 2 * q.1 ^ 2 * q.2 ^ 3 + q.1 * q.2 ^ 2

/-- Global $C^2(\mathbb{R}^2)$ regularity of `example2Raw`. -/
theorem contDiff_example2Raw : ContDiff ℝ 2 example2Raw := by unfold example2Raw; fun_prop

/-- **Example 2** restricted to `C(unitInterval × unitInterval, ℝ)` (`main.tex:604`). -/
def example2Fn : C(unitInterval × unitInterval, ℝ) :=
  ContinuousMap.restrictUnitSquare example2Raw contDiff_example2Raw.contDiffOn.continuousOn

/-- Pointwise evaluation of `example2Fn`. -/
@[simp, grind =]
lemma example2Fn_apply (p : unitInterval × unitInterval) : example2Fn p =
    (p.1 : ℝ) ^ 4 * (p.2 : ℝ) ^ 2 - 2 * (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 3 +
      (p.1 : ℝ) * (p.2 : ℝ) ^ 2 := rfl

/-- **Example 2** Voronovskaya limit and Theorem 7 error bound ($\alpha_1 = 1/2, \alpha_2 = 2/5,
\beta_i = 4/5$, `main.tex:604`). -/
theorem example2_voronovskaya_and_rate (p : unitInterval × unitInterval) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (bivariateFracKantorovichOp n n (1 / 2) (2 / 5) (4 / 5) (4 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        example2Fn p - example2Raw (p.1, p.2)))
      atTop (𝓝 (bivariateVoronovskayaLimit (4 / 5) (4 / 5) example2Raw (p.1, p.2))) ∧
    ∀ n m : ℕ, bivariateApproxError n m (1 / 2) (2 / 5) (4 / 5) (4 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        example2Fn p ≤
      4 * 70422 * example2Fn.bivariateSecondModulus (Real.sqrt (bivariateTheta n m (1 / 2) (2 / 5)
          (4 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) p) / 2) +
        example2Fn.bivariateEuclideanModulus (bivariateMu n m (4 / 5) (4 / 5) p) :=
  voronovskaya_and_rate_of_contDiff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) contDiff_example2Raw p

/-- **Example 2** uniform convergence and strict step-scale reduction between $n = m = 30$ (green)
and $n = m = 20$ (blue) at the midpoint $p_0 = (1/2, 1/2) \in I^2$ (`main.tex:604, 610`). -/
theorem example2_step_thirty_lt_twenty :
    let p₀ : unitInterval × unitInterval :=
      (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)
    Tendsto (fun nm : ℕ × ℕ ↦ bivariateFracKantorovichOp nm.1 nm.2 (1 / 2) (2 / 5) (4 / 5) (4 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        example2Fn) (atTop ×ˢ atTop) (𝓝 example2Fn) ∧
    bivariateDeltaSqX 30 (1 / 2) (4 / 5) (by norm_num) (by norm_num) (by norm_num) p₀.1 <
      bivariateDeltaSqX 20 (1 / 2) (4 / 5) (by norm_num) (by norm_num) (by norm_num) p₀.1 ∧
    bivariateDeltaSqY 30 (2 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num) p₀.2 <
      bivariateDeltaSqY 20 (2 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num) p₀.2 ∧
    bivariateMu 30 30 (4 / 5) (4 / 5) p₀ < bivariateMu 20 20 (4 / 5) (4 / 5) p₀ := by
  intro p₀
  refine ⟨tendsto_bivariateFracKantorovichOp (1 / 2) (2 / 5) (4 / 5) (4 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    example2Fn, ?_, ?_, ?_⟩
  · rw [bivariateDeltaSqX_def, bivariateDeltaSqX_def,
      fracAlphaBernsteinKantorovichOp_centralMoment_two (by omega : 2 ≤ 30),
      fracAlphaBernsteinKantorovichOp_centralMoment_two (by omega : 2 ≤ 20)]
    norm_num [p₀]
  · rw [bivariateDeltaSqY_def, bivariateDeltaSqY_def,
      fracAlphaBernsteinKantorovichOp_centralMoment_two (by omega : 2 ≤ 30),
      fracAlphaBernsteinKantorovichOp_centralMoment_two (by omega : 2 ≤ 20)]
    norm_num [p₀]
  · unfold bivariateMu
    exact Real.sqrt_lt_sqrt (by norm_num [p₀]) (by norm_num [p₀])

/-- **Example 3** test function $f(x, y) = y^2 \cos x$ on $\mathbb{R}^2$ (`main.tex:620`). -/
noncomputable def example3Raw (q : ℝ × ℝ) : ℝ := q.2 ^ 2 * Real.cos q.1

/-- Global $C^2(\mathbb{R}^2)$ regularity of `example3Raw`. -/
theorem contDiff_example3Raw : ContDiff ℝ 2 example3Raw := by unfold example3Raw; fun_prop

/-- **Example 3** restricted to `C(unitInterval × unitInterval, ℝ)` (`main.tex:620`). -/
noncomputable def example3Fn : C(unitInterval × unitInterval, ℝ) :=
  ContinuousMap.restrictUnitSquare example3Raw contDiff_example3Raw.contDiffOn.continuousOn

/-- Pointwise evaluation of `example3Fn`. -/
@[simp, grind =]
lemma example3Fn_apply (p : unitInterval × unitInterval) :
    example3Fn p = (p.2 : ℝ) ^ 2 * Real.cos (p.1 : ℝ) := rfl

/-- **Example 3** Voronovskaya limit and Theorem 7 error bound for the blue parameter set
($\alpha_1 = 9/10, \alpha_2 = 4/5, \beta_1 = 1/2, \beta_2 = 2/5$, `main.tex:620`). -/
theorem example3_voronovskaya_and_rate (p : unitInterval × unitInterval) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (bivariateFracKantorovichOp n n (9 / 10) (4 / 5) (1 / 2) (2 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        example3Fn p - example3Raw (p.1, p.2)))
      atTop (𝓝 (bivariateVoronovskayaLimit (1 / 2) (2 / 5) example3Raw (p.1, p.2))) ∧
    ∀ n m : ℕ, bivariateApproxError n m (9 / 10) (4 / 5) (1 / 2) (2 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        example3Fn p ≤
      4 * 70422 * example3Fn.bivariateSecondModulus (Real.sqrt (bivariateTheta n m (9 / 10) (4 / 5)
          (1 / 2) (2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) p) / 2) +
        example3Fn.bivariateEuclideanModulus (bivariateMu n m (1 / 2) (2 / 5) p) :=
  voronovskaya_and_rate_of_contDiff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) contDiff_example3Raw p

/-- **Example 3** Voronovskaya limit, Theorem 7 error bound, and uniform convergence for the green
parameter set ($\alpha_1 = 9/10, \alpha_2 = 4/5, \beta_1 = \beta_2 = 3/10$, `main.tex:620`). -/
theorem example3_green_voronovskaya_and_rate (p : unitInterval × unitInterval) :
    Tendsto (fun nm : ℕ × ℕ ↦
        bivariateFracKantorovichOp nm.1 nm.2 (9 / 10) (4 / 5) (3 / 10) (3 / 10)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          example3Fn) (atTop ×ˢ atTop) (𝓝 example3Fn) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
        (bivariateFracKantorovichOp n n (9 / 10) (4 / 5) (3 / 10) (3 / 10)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          example3Fn p - example3Raw (p.1, p.2)))
      atTop (𝓝 (bivariateVoronovskayaLimit (3 / 10) (3 / 10) example3Raw (p.1, p.2))) ∧
    ∀ n m : ℕ, bivariateApproxError n m (9 / 10) (4 / 5) (3 / 10) (3 / 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        example3Fn p ≤
      4 * 70422 * example3Fn.bivariateSecondModulus (Real.sqrt (bivariateTheta n m (9 / 10) (4 / 5)
          (3 / 10) (3 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) p) / 2) +
        example3Fn.bivariateEuclideanModulus (bivariateMu n m (3 / 10) (3 / 10) p) :=
  ⟨tendsto_bivariateFracKantorovichOp (9 / 10) (4 / 5) (3 / 10) (3 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      example3Fn,
   voronovskaya_and_rate_of_contDiff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) contDiff_example3Raw p⟩

private lemma partials_example2Raw {q : ℝ × ℝ} (hq : q ∈ ContinuousMap.unitSquare) :
    ContinuousMap.bivariatePartialX example2Raw q =
      4 * q.1 ^ 3 * q.2 ^ 2 - 4 * q.1 * q.2 ^ 3 + q.2 ^ 2 ∧
    ContinuousMap.bivariatePartialY example2Raw q =
      2 * q.1 ^ 4 * q.2 - 6 * q.1 ^ 2 * q.2 ^ 2 + 2 * q.1 * q.2 ∧
    ContinuousMap.bivariatePartialXX example2Raw q = 12 * q.1 ^ 2 * q.2 ^ 2 - 4 * q.2 ^ 3 ∧
    ContinuousMap.bivariatePartialYY example2Raw q =
      2 * q.1 ^ 4 - 12 * q.1 ^ 2 * q.2 + 2 * q.1 := by
  let gx : ℝ × ℝ → ℝ := fun r ↦ 4 * r.1 ^ 3 * r.2 ^ 2 - 4 * r.1 * r.2 ^ 3 + r.2 ^ 2
  let gy : ℝ × ℝ → ℝ := fun r ↦ 2 * r.1 ^ 4 * r.2 - 6 * r.1 ^ 2 * r.2 ^ 2 + 2 * r.1 * r.2
  have hfd : ∀ r : ℝ × ℝ, HasFDerivAt example2Raw
      (gx r • ContinuousLinearMap.fst ℝ ℝ ℝ + gy r • ContinuousLinearMap.snd ℝ ℝ ℝ) r := fun r ↦ by
    have hx : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) r := hasFDerivAt_fst
    have hy : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) r := hasFDerivAt_snd
    refine (HasFDerivAt.congr_of_eventuallyEq
      ((((hx.pow 4).mul (hy.pow 2)).sub (((hx.pow 2).mul (hy.pow 3)).const_mul 2)).add
        (hx.mul (hy.pow 2)))
      (Eventually.of_forall fun z ↦ by dsimp [example2Raw]; ring)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [gx, gy, smul_eq_mul]
    ring
  have hgx_eq : (fun r ↦ fderiv ℝ example2Raw r (1, 0)) = gx :=
    funext fun r ↦ by rw [(hfd r).fderiv]; simp
  have hgy_eq : (fun r ↦ fderiv ℝ example2Raw r (0, 1)) = gy :=
    funext fun r ↦ by rw [(hfd r).fderiv]; simp
  have hx : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have hy : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  have hfd_x : HasFDerivAt gx
      ((12 * q.1 ^ 2 * q.2 ^ 2 - 4 * q.2 ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (8 * q.1 ^ 3 * q.2 - 12 * q.1 * q.2 ^ 2 + 2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    refine (HasFDerivAt.congr_of_eventuallyEq
      (((((hx.pow 3).const_mul 4).mul (hy.pow 2)).sub ((hx.const_mul 4).mul (hy.pow 3))).add
        (hy.pow 2)) (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [smul_eq_mul]
    ring
  have hfd_y : HasFDerivAt gy
      ((8 * q.1 ^ 3 * q.2 - 12 * q.1 * q.2 ^ 2 + 2 * q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * q.1 ^ 4 - 12 * q.1 ^ 2 * q.2 + 2 * q.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    refine (HasFDerivAt.congr_of_eventuallyEq
      (((((hx.pow 4).const_mul 2).mul hy).sub (((hx.pow 2).const_mul 6).mul (hy.pow 2))).add
        ((hx.const_mul 2).mul hy)) (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [smul_eq_mul]
    ring
  obtain ⟨px, py, pxx, _, pyy⟩ :=
    ContinuousMap.partial_eq_of_contDiff_two contDiff_example2Raw hq
  rw [px, py, pxx, pyy, hgx_eq, hgy_eq, (hfd q).fderiv, hfd_x.fderiv, hfd_y.fderiv]
  simp [gx, gy]

/-- Joint non-vacuity witness on the interior midpoint $p_0 = (1/2, 1/2) \in I^2$ for **Example 2**
($\alpha_1 = 1/2, \alpha_2 = 2/5, \beta_1 = \beta_2 = 4/5$): the Theorem 5 Voronovskaya limit equals
$1 / 576 > 0$ and the Theorem 8 product Voronovskaya limit equals $13 / 1024 > 0$. -/
theorem example2_midpoint_voronovskaya_pos :
    let p₀ : unitInterval × unitInterval :=
      (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)
    (0 : ℝ) < 1 / 576 ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (bivariateFracKantorovichOp n n (1 / 2) (2 / 5) (4 / 5) (4 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        example2Fn p₀ - example2Raw (1 / 2, 1 / 2))) atTop (𝓝 (1 / 576 : ℝ)) ∧
    (0 : ℝ) < 13 / 1024 ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
        (bivariateFracKantorovichOp n n (1 / 2) (2 / 5) (4 / 5) (4 / 5)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (example2Fn * example2Fn) p₀ -
          bivariateFracKantorovichOp n n (1 / 2) (2 / 5) (4 / 5) (4 / 5)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            example2Fn p₀ ^ 2)) atTop (𝓝 (13 / 1024 : ℝ)) := by
  intro p₀
  obtain ⟨hx, hy, hxx, hyy⟩ := partials_example2Raw (q := (1 / 2, 1 / 2))
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hvor := (example2_voronovskaya_and_rate p₀).1
  have hmul := tendsto_bivariateFracKantorovichOp_mul_voronovskaya (1 / 2) (2 / 5) (4 / 5) (4 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    contDiff_example2Raw.contDiffOn contDiff_example2Raw.contDiffOn p₀
  change Tendsto _ atTop (𝓝 _) at hvor hmul
  simp only [bivariateVoronovskayaLimit, p₀, hx, hy, hxx, hyy] at hvor hmul
  norm_num at hvor hmul
  exact ⟨by norm_num, hvor, by norm_num, hmul.congr fun _ ↦ by rw [sq]; rfl⟩

end Papers.arxiv_2409_17594

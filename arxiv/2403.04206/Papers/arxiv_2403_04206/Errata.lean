module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Dimlioglu, Anna Choromanska, "GRAWA:
   Gradient-based Weighted Averaging for Distributed Training of Deep Learning Models",
   arXiv:2403.04206 (v1), https://arxiv.org/abs/2403.04206. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2403_04206.Weights

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Counterexamples and Domain Consistency Checks

Explicit counterexamples and domain-consistency proofs for mathematical statement discrepancies in
`arXiv:2403.04206v1` (see `README.md#formalization-notes`).

## Main declarations

* **Quadratic counterexample function**:
  `Papers.«arxiv-2403.04206».quadHalf`, `Papers.«arxiv-2403.04206».quadHalfGrad`,
  `Papers.«arxiv-2403.04206».quadHalf_hasLipschitzGrad`,
  `Papers.«arxiv-2403.04206».quadHalf_strongConvexOn`,
  `Papers.«arxiv-2403.04206».quadHalf_convexOn`,
  `Papers.«arxiv-2403.04206».quadHalf_isMinOn`,
  `Papers.«arxiv-2403.04206».quadHalf_sPL_on_Icc`,
  `Papers.«arxiv-2403.04206».quadHalf_cone_on_Icc`.
* **Counterexample 1 (Appendix E.2, Theorem 5, center gradient-norm bound)**:
  `Papers.«arxiv-2403.04206».grawaCenter_quadHalf_witness`,
  `Papers.«arxiv-2403.04206».counterexample_theorem_grad_center_leq`.
* **Counterexample 2 (Section 3.3.2 Theorem 1 & Appendix E.2 Theorem 6, center loss bound and
  pointwise `k * mu ≤ L` impossibility for `M ≥ 2`)**:
  `Papers.«arxiv-2403.04206».cone_mul_sPL_le_lipschitz_at_point`,
  `Papers.«arxiv-2403.04206».not_lipschitz_mul_sqrt_card_le_cone_mul_sPL`,
  `Papers.«arxiv-2403.04206».counterexample_center_smaller_loss`.
* **Counterexample 3 (Section 3.3.3 Theorem 3 & Appendix E.3 Theorem 8, `M * N * eta` denominator
  and omitted heterogeneity floor)**:
  `Papers.«arxiv-2403.04206».counterexample_nonconvex_mn_denominator`,
  `Papers.«arxiv-2403.04206».counterexample_nonconvex_omitted_constant_floor`.
* **Counterexample 4 (Appendix E.4, consensus variance bound & inner-product equality collapse)**:
  `Papers.«arxiv-2403.04206».counterexample_appendix_consensus_bound`,
  `Papers.«arxiv-2403.04206».consensus_inner_ge_implies_norm_sub_sq_eq_zero`.
* **Domain consistency and non-vacuity**:
  `Papers.«arxiv-2403.04206».not_exists_hasLipschitzGrad_and_cone_of_nontrivial`,
  `Papers.«arxiv-2403.04206».apply_eq_of_lipschitz_le_cone_mul_sPL`,
  `Papers.«arxiv-2403.04206».exists_joint_convex_assumptions_zero_dim`.

## Source correspondence

* Appendix E.2 (Theorem 5, `\label{theorem:grad_center_leq}`, `appendix.tex:499-552`):
  `quadHalf`, `quadHalfGrad`, `grawaCenter_quadHalf_witness`,
  `counterexample_theorem_grad_center_leq`.
* Section 3.3.2 (Theorem 1, `\label{main_body:smaller_th}`, `main.tex:199-202`) &
  Appendix E.2 (Theorem 6, `\label{appendix:final_leq}`, `appendix.tex:555-582`):
  `cone_mul_sPL_le_lipschitz_at_point`, `not_lipschitz_mul_sqrt_card_le_cone_mul_sPL`,
  `counterexample_center_smaller_loss`.
* Section 3.3.3 (Theorem 3, `main.tex:223-234`) &
  Appendix E.3 (Theorem 8, `\label{appendix:nonconvex}`, `appendix.tex:697-814`):
  `counterexample_nonconvex_mn_denominator`, `counterexample_nonconvex_omitted_constant_floor`.
* Appendix E.4 (`appendix.tex:816-857`): `counterexample_appendix_consensus_bound`,
  `consensus_inner_ge_implies_norm_sub_sq_eq_zero`.
* Appendix E.2 (standing assumptions & Theorem 4 `\label{theorem:aleqb}`, `appendix.tex:402-445`):
  `not_exists_hasLipschitzGrad_and_cone_of_nontrivial`,
  `apply_eq_of_lipschitz_le_cone_mul_sPL`,
  `exists_joint_convex_assumptions_zero_dim`.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_04206

/-! ### Counterexample 1: Center Gradient-Norm Bound -/

section CounterexampleGradCenterLeq

/-- Scalar quadratic objective `f(x) = (1 / 2) * x ^ 2` on `ℝ`. -/
def quadHalf (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ 2

/-- Gradient `∇f(x) = x` of `quadHalf`. -/
def quadHalfGrad (x : ℝ) : ℝ :=
  x

/-- Definitional formula for `quadHalf`. -/
theorem quadHalf_def (x : ℝ) : quadHalf x = (1 / 2 : ℝ) * x ^ 2 := by
  unfold quadHalf
  rfl

/-- Definitional formula for `quadHalfGrad`. -/
theorem quadHalfGrad_def (x : ℝ) : quadHalfGrad x = x := by
  unfold quadHalfGrad
  rfl

/-- Evaluation of `quadHalf` at `0`. -/
@[simp, grind =]
theorem quadHalf_zero : quadHalf 0 = 0 := by
  simp [quadHalf_def]

/-- Evaluation of `quadHalfGrad` at `x`. -/
@[simp, grind =]
theorem quadHalfGrad_apply (x : ℝ) : quadHalfGrad x = x := by
  unfold quadHalfGrad
  rfl

/-- `quadHalf` has `1`-Lipschitz gradient `quadHalfGrad` on `ℝ`. -/
theorem quadHalf_hasLipschitzGrad : TauCeti.HasLipschitzGrad 1 quadHalf quadHalfGrad := by
  have h : TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) id :=
    TauCeti.hasLipschitzGrad_half_norm_sq
  have hfun : (fun x : ℝ ↦ ‖x‖ ^ 2 / 2) = quadHalf := by
    ext x
    rw [quadHalf_def, Real.norm_eq_abs, sq_abs]
    ring
  rw [hfun] at h
  exact h

/-- `quadHalf` is `1`-strongly convex on `Set.univ`. -/
theorem quadHalf_strongConvexOn : StrongConvexOn univ 1 quadHalf := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [quadHalf_def, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hid :
      a * ((1 / 2 : ℝ) * x ^ 2) + b * ((1 / 2 : ℝ) * y ^ 2) -
        1 / 2 * a * b * (x - y) ^ 2 -
        (1 / 2 : ℝ) * (a * x + b * y) ^ 2 =
      (1 / 2 : ℝ) * a * x ^ 2 * (1 - a - b) +
        (1 / 2 : ℝ) * b * y ^ 2 * (1 - a - b) := by
    ring
  have hzero : (1 : ℝ) - a - b = 0 := by linarith
  rw [hzero] at hid
  linarith

/-- `quadHalf` is globally convex on `Set.univ`. -/
theorem quadHalf_convexOn : ConvexOn ℝ univ quadHalf :=
  strongConvexOn_zero.mp (quadHalf_strongConvexOn.mono zero_le_one)

/-- `0` is a global minimizer of `quadHalf` on `Set.univ`. -/
theorem quadHalf_isMinOn : IsMinOn quadHalf univ 0 := by
  rw [isMinOn_univ_iff]
  intro x
  rw [quadHalf_zero, quadHalf_def]
  positivity

/-- On the convex interval `[-1, 1]`, `quadHalf` satisfies the `2`-sPL growth bound
`2 * (quadHalf x - quadHalf 0) ≤ ‖quadHalfGrad x‖`. -/
theorem quadHalf_sPL_on_Icc {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    2 * (quadHalf x - quadHalf 0) ≤ ‖quadHalfGrad x‖ := by
  rw [quadHalf_zero, sub_zero, quadHalf_def, quadHalfGrad_apply, Real.norm_eq_abs]
  have habs : |x| ≤ 1 := abs_le.mpr hx
  calc 2 * ((1 / 2 : ℝ) * x ^ 2)
      = |x| * |x| := by rw [← sq, sq_abs]; ring
    _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right habs (abs_nonneg x)
    _ = |x| := one_mul |x|

/-- On the compact convex interval `[1 / 10, 1]`, `quadHalf` satisfies `(1 / 20)`-cone lower
growth `(1 / 20) * ‖x - 0‖ ≤ |quadHalf x - quadHalf 0|`. -/
theorem quadHalf_cone_on_Icc {x : ℝ} (hx : x ∈ Icc (1 / 10 : ℝ) 1) :
    (1 / 20 : ℝ) * ‖x - 0‖ ≤ |quadHalf x - quadHalf 0| := by
  have hx_nonneg : 0 ≤ x := by linarith [hx.1]
  rw [sub_zero, quadHalf_zero, sub_zero, quadHalf_def, Real.norm_eq_abs, abs_of_nonneg hx_nonneg,
    abs_of_nonneg (by positivity)]
  nlinarith [hx.1]

/-- Exact evaluation of the GRAWA consensus point `grawaCenter quadHalfGrad ![(1 / 10 : ℝ), 1] =
2 / 11` for two workers at `x₀ = 1 / 10` and `x₁ = 1`. -/
theorem grawaCenter_quadHalf_witness :
    grawaCenter quadHalfGrad ![(1 / 10 : ℝ), 1] = 2 / 11 := by
  let x : Fin 2 → ℝ := ![(1 / 10 : ℝ), 1]
  have hn0 : ‖quadHalfGrad (x 0)‖ = 1 / 10 := by
    simp [x, quadHalfGrad_apply]
  have hn1 : ‖quadHalfGrad (x 1)‖ = 1 := by
    simp [x, quadHalfGrad_apply]
  have htheta : grawaTheta quadHalfGrad x = 1 / 11 := by
    rw [grawaTheta_def, invNormTheta_def, Fin.prod_univ_two, Fin.sum_univ_two, hn0, hn1]
    norm_num
  have hw0 : grawaWeight quadHalfGrad x 0 = 10 / 11 := by
    rw [grawaWeight_def, invNormWeight_def, ← grawaTheta_def, htheta, hn0]
    norm_num
  have hw1 : grawaWeight quadHalfGrad x 1 = 1 / 11 := by
    rw [grawaWeight_def, invNormWeight_def, ← grawaTheta_def, htheta, hn1]
    norm_num
  rw [grawaCenter_def, Fin.sum_univ_two, hw0, hw1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  norm_num

/-- Counterexample to the `√M` center-gradient bound (`appendix.tex:499-552`, Theorem 5): for
`f(x) = (1 / 2) * x ^ 2` on `ℝ` (`L = 1`-smooth, `1`-strongly convex, convex, minimized at `0`,
and `2`-sPL on `[-1, 1]`) and two workers `x = ![1 / 10, 1]` in `[-1, 1]` with nonzero gradients,
the GRAWA consensus point `x_C = 2 / 11` satisfies
`√M * ‖∇f(x₀)‖ = √2 / 10 < 2 / 11 = ‖∇f(x_C)‖`, refuting `‖∇f(x_C)‖ ≤ √M * ‖∇f(x_m)‖`. -/
theorem counterexample_theorem_grad_center_leq :
    let x : Fin 2 → ℝ := ![(1 / 10 : ℝ), 1]
    TauCeti.HasLipschitzGrad 1 quadHalf quadHalfGrad ∧
      ConvexOn ℝ univ quadHalf ∧
      StrongConvexOn univ 1 quadHalf ∧
      IsMinOn quadHalf univ 0 ∧
      (∀ z ∈ Icc (-1 : ℝ) 1, 2 * (quadHalf z - quadHalf 0) ≤ ‖quadHalfGrad z‖) ∧
      (∀ i : Fin 2, x i ∈ Icc (-1 : ℝ) 1) ∧
      (∀ i : Fin 2, quadHalfGrad (x i) ≠ 0) ∧
      √(Fintype.card (Fin 2) : ℝ) * ‖quadHalfGrad (x 0)‖ <
        ‖quadHalfGrad (grawaCenter quadHalfGrad x)‖ := by
  intro x
  refine ⟨quadHalf_hasLipschitzGrad, quadHalf_convexOn, quadHalf_strongConvexOn, quadHalf_isMinOn,
    fun z hz ↦ quadHalf_sPL_on_Icc hz, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [x]; norm_num
  · intro i
    fin_cases i <;> simp [x, quadHalfGrad_apply]
  · have hcenter : grawaCenter quadHalfGrad x = 2 / 11 := grawaCenter_quadHalf_witness
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    have hlhs : √(Fintype.card (Fin 2) : ℝ) * ‖quadHalfGrad (x 0)‖ = √2 / 10 := by
      rw [hcard]
      simp [x, quadHalfGrad_apply]
      norm_num
      ring
    have hrhs : ‖quadHalfGrad (grawaCenter quadHalfGrad x)‖ = 2 / 11 := by
      rw [hcenter, quadHalfGrad_apply, Real.norm_eq_abs]
      norm_num
    rw [hlhs, hrhs]
    have hsqrt2 : √2 < 20 / 11 := by
      have hpos : (0 : ℝ) < 20 / 11 := by norm_num
      rw [Real.sqrt_lt' hpos]
      norm_num
    linarith

end CounterexampleGradCenterLeq

/-! ### Counterexample 2: Center Objective Bound and Pointwise `k * mu ≤ L` Impossibility -/

section CounterexampleCenterSmallerLoss

/-- **Pointwise `k * mu ≤ L` bound**: at any single point `z ≠ xStar`, combining `f xStar ≤ f z`,
cone lower growth `k * ‖z - xStar‖ ≤ |f z - f xStar|`, `mu`-sPL growth
`mu * (f z - f xStar) ≤ ‖g z‖` (`0 ≤ mu`), and gradient Lipschitzness from `xStar`
(`‖g z‖ ≤ L * ‖z - xStar‖`) forces `k * mu ≤ L`. -/
theorem cone_mul_sPL_le_lipschitz_at_point {E : Type*} [NormedAddCommGroup E]
    {L k mu : ℝ} {f : E → ℝ} {g : E → E} {xStar z : E}
    (hz : z ≠ xStar) (hmin : f xStar ≤ f z) (hmu : 0 ≤ mu)
    (hcone : k * ‖z - xStar‖ ≤ |f z - f xStar|)
    (hspl : mu * (f z - f xStar) ≤ ‖g z‖)
    (hlip : ‖g z‖ ≤ L * ‖z - xStar‖) :
    k * mu ≤ L := by
  have hnorm_pos : 0 < ‖z - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hcone' : k * ‖z - xStar‖ ≤ f z - f xStar := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hmin)] using hcone
  have hchain : (k * mu) * ‖z - xStar‖ ≤ L * ‖z - xStar‖ := by
    calc (k * mu) * ‖z - xStar‖
        = mu * (k * ‖z - xStar‖) := by ring
      _ ≤ mu * (f z - f xStar) := mul_le_mul_of_nonneg_left hcone' hmu
      _ ≤ ‖g z‖ := hspl
      _ ≤ L * ‖z - xStar‖ := hlip
  exact le_of_mul_le_mul_right hchain hnorm_pos

/-- **Impossibility of `L * √M ≤ k * mu` and `L * M ≤ k * mu` for `M ≥ 2` on any domain `D`**:
whenever `2 ≤ Fintype.card ι`, `0 < L`, `0 ≤ mu`, `g xStar = 0`, and at least one worker `x i ∈ D`
has `g (x i) ≠ 0` (which is required for all workers in GRAWA), any domain `D` satisfying
`f xStar ≤ f z`, `‖g z - g xStar‖ ≤ L * ‖z - xStar‖`, `k`-cone growth, and `mu`-sPL growth on `D`
forces `k * mu ≤ L < L * √M ≤ L * M`, refuting both `L * √M ≤ k * mu` (`main.tex:201`,
`appendix.tex:557`) and `L * M ≤ k * mu`. -/
theorem not_lipschitz_mul_sqrt_card_le_cone_mul_sPL {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] {D : Set E} {L k mu : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hcard : 2 ≤ Fintype.card ι) (hL : 0 < L) (hmu : 0 ≤ mu) (hg0 : g xStar = 0)
    (hmin : ∀ z ∈ D, f xStar ≤ f z)
    (hlip : ∀ z ∈ D, ‖g z - g xStar‖ ≤ L * ‖z - xStar‖)
    (hcone : ∀ z ∈ D, k * ‖z - xStar‖ ≤ |f z - f xStar|)
    (hspl : ∀ z ∈ D, mu * (f z - f xStar) ≤ ‖g z‖)
    {x : ι → E} (hx : ∃ i : ι, x i ∈ D ∧ g (x i) ≠ 0) :
    ¬ (L * √(Fintype.card ι : ℝ) ≤ k * mu) ∧ ¬ (L * (Fintype.card ι : ℝ) ≤ k * mu) := by
  obtain ⟨i, hxi, hgi⟩ := hx
  have hne : x i ≠ xStar := fun h ↦ hgi (by rw [h, hg0])
  have hlip_i : ‖g (x i)‖ ≤ L * ‖x i - xStar‖ := by
    simpa only [hg0, sub_zero] using hlip (x i) hxi
  have hkm_le : k * mu ≤ L :=
    cone_mul_sPL_le_lipschitz_at_point hne (hmin (x i) hxi) hmu
      (hcone (x i) hxi) (hspl (x i) hxi) hlip_i
  have htwo_le : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hcard
  have hgt_one_sqrt : 1 < √(Fintype.card ι : ℝ) := by
    have h12 : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    exact h12.trans_le (Real.sqrt_le_sqrt htwo_le)
  have hgt_one_card : (1 : ℝ) < Fintype.card ι := by linarith
  refine ⟨?_, ?_⟩
  · intro h
    have hlt : L < L * √(Fintype.card ι : ℝ) := lt_mul_of_one_lt_right hL hgt_one_sqrt
    linarith
  · intro h
    have hlt : L < L * (Fintype.card ι : ℝ) := lt_mul_of_one_lt_right hL hgt_one_card
    linarith

/-- Counterexample to the universal center-loss claim `∀ i, f(x_C) ≤ f(x_i)` in Section 3.3.2
Theorem 1 (`\label{main_body:smaller_th}`) and Appendix E.2 Theorem 6
(`\label{appendix:final_leq}`): on the compact convex domain `[1 / 10, 1]`, `quadHalf` is
`1`-smooth, `1`-strongly convex, convex, minimized at `0`, `2`-sPL, and `(1 / 20)`-cone, yet for
workers `x = ![1 / 10, 1]` with nonzero gradients,
`quadHalf (x 0) = 1 / 200 < 2 / 121 = quadHalf (grawaCenter quadHalfGrad x)`. -/
theorem counterexample_center_smaller_loss :
    let x : Fin 2 → ℝ := ![(1 / 10 : ℝ), 1]
    TauCeti.HasLipschitzGrad 1 quadHalf quadHalfGrad ∧
      ConvexOn ℝ univ quadHalf ∧
      StrongConvexOn univ 1 quadHalf ∧
      IsMinOn quadHalf univ 0 ∧
      (∀ z ∈ Icc (1 / 10 : ℝ) 1, 2 * (quadHalf z - quadHalf 0) ≤ ‖quadHalfGrad z‖) ∧
      (∀ z ∈ Icc (1 / 10 : ℝ) 1, (1 / 20 : ℝ) * ‖z - 0‖ ≤ |quadHalf z - quadHalf 0|) ∧
      (∀ i : Fin 2, x i ∈ Icc (1 / 10 : ℝ) 1) ∧
      (∀ i : Fin 2, quadHalfGrad (x i) ≠ 0) ∧
      quadHalf (x 0) < quadHalf (grawaCenter quadHalfGrad x) := by
  intro x
  refine ⟨quadHalf_hasLipschitzGrad, quadHalf_convexOn, quadHalf_strongConvexOn, quadHalf_isMinOn,
    fun z hz ↦ quadHalf_sPL_on_Icc ⟨by linarith [hz.1], hz.2⟩,
    fun z hz ↦ quadHalf_cone_on_Icc hz, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [x] <;> norm_num
  · intro i
    fin_cases i <;> simp [x, quadHalfGrad_apply]
  · rw [grawaCenter_quadHalf_witness]
    simp [x, quadHalf_def]
    norm_num

end CounterexampleCenterSmallerLoss

/-! ### Counterexample 3: Non-Convex `M * N * eta` Denominator and Omitted Constant Floor -/

section CounterexampleNonconvexRate

/-- Counterexample to the `M * N * eta` denominator in `appendix.tex:807` (Appendix E.3 Theorem 8)
and `main.tex:229` (Section 3.3.3 Theorem 3): for `M = 5` (`ι = Fin 5`), `N = 1`, deterministic
measure `P = Measure.dirac ()`, `F = quadHalf` (`L = 1`, `FStar = 0`), `x₀ = 1`, `eta = 1 / 3 ≤
(1 / 3 - lam) / L`, and `sigma = zeta = lam = rho = 0` with identical noiseless trajectories
`x 0 m () = 1`, `x 1 m () = 2 / 3`, and `xc t () = grawaCenter quadHalfGrad (fun m ↦ x t m ())`,
every standing assumption holds while the `appendix.tex:807` right-hand side equals `9 / 10 < 1`,
strictly smaller than the ergodic squared-gradient average `1`. -/
theorem counterexample_nonconvex_mn_denominator :
    let P : Measure Unit := Measure.dirac ()
    let x : ℕ → Fin 5 → Unit → ℝ := fun t _ _ ↦ if t = 0 then 1 else 2 / 3
    let xc : ℕ → Unit → ℝ := fun t ω ↦ grawaCenter quadHalfGrad (fun m ↦ x t m ω)
    let gStoc : ℕ → Fin 5 → Unit → ℝ := fun t m ω ↦ quadHalfGrad (x t m ω)
    let L : ℝ := 1
    let eta : ℝ := 1 / 3
    let lam : ℝ := 0
    let sigma : ℝ := 0
    let zeta : ℝ := 0
    let rho : ℝ := 0
    let x₀ : ℝ := 1
    let FStar : ℝ := 0
    TauCeti.HasLipschitzGrad L quadHalf quadHalfGrad ∧
      0 < eta ∧ eta ≤ (1 / 3 - lam) / L ∧
      (∀ m, ∀ t ∈ range 1, ∀ ω,
        x (t + 1) m ω = x t m ω - eta • gStoc t m ω - (eta * lam) • (x t m ω - xc t ω)) ∧
      (∀ m, ∫ ω, quadHalf (x 0 m ω) ∂P ≤ quadHalf x₀) ∧
      (∀ y, FStar ≤ quadHalf y) ∧
      (∀ m, ∀ t ∈ range 1, ∫ ω, ‖gStoc t m ω - quadHalfGrad (x t m ω)‖ ^ 2 ∂P ≤ sigma ^ 2) ∧
      (∀ m, ∀ t ∈ range 1, ∫ ω, ‖x t m ω - xc t ω‖ ^ 2 ∂P ≤ rho ^ 2) ∧
      (3 * (quadHalf x₀ - FStar)) / ((Fintype.card (Fin 5) : ℝ) * (1 : ℝ) * eta) +
          (3 / 2) * (zeta ^ 2 + lam * rho ^ 2) +
          (3 / 2) * (2 * L * zeta ^ 2 + L * sigma ^ 2 + lam ^ 2 * rho ^ 2 * L) * eta <
        (1 / ((Fintype.card (Fin 5) : ℝ) * (1 : ℝ))) *
          ∑ m : Fin 5, ∑ t ∈ range 1, ∫ ω, ‖quadHalfGrad (x t m ω)‖ ^ 2 ∂P := by
  intro P x xc gStoc L eta lam sigma zeta rho x₀ FStar
  have hxc0 : xc 0 () = 1 := by
    have hg0 : ∀ i : Fin 5, quadHalfGrad (x 0 i ()) ≠ 0 := by
      intro i; simp [x, quadHalfGrad_apply]
    have hsum : ∑ m : Fin 5, grawaWeight quadHalfGrad (fun j ↦ x 0 j ()) m = 1 :=
      sum_grawaWeight_eq_one hg0
    dsimp only [xc]
    rw [grawaCenter_def]
    have hpt : ∀ m : Fin 5,
        grawaWeight quadHalfGrad (fun j ↦ x 0 j ()) m • x 0 m () =
          grawaWeight quadHalfGrad (fun j ↦ x 0 j ()) m := by
      intro m; simp [x]
    simp_rw [hpt]
    exact hsum
  refine ⟨quadHalf_hasLipschitzGrad, by norm_num [eta], by norm_num [eta, lam, L], ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro m t ht ω
    have ht_lt : t < 1 := Finset.mem_range.mp ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp [x, gStoc, eta, lam, quadHalfGrad_apply]
    norm_num
  · intro m
    rw [integral_dirac]
    simp [x, x₀]
  · intro y
    dsimp only [FStar]
    rw [quadHalf_def]
    positivity
  · intro m t _
    rw [integral_dirac]
    simp [gStoc, sigma]
  · intro m t ht
    have ht_lt : t < 1 := Finset.mem_range.mp ht
    have ht0 : t = 0 := by omega
    subst ht0
    rw [integral_dirac, hxc0]
    simp [x, rho]
  · have hcard : (Fintype.card (Fin 5) : ℝ) = 5 := by norm_num
    rw [hcard]
    simp [P, x, x₀, FStar, eta, lam, sigma, zeta, rho, L, quadHalf_def, quadHalfGrad_apply]
    norm_num

private lemma one_sub_pow_le_half {eta : ℝ} (heta_pos : 0 < eta) (heta_le : eta ≤ 1)
    {t : ℕ} (ht : 1 ≤ (t : ℝ) * eta) :
    (1 - eta) ^ t ≤ 1 / 2 := by
  have h1_nonneg : 0 ≤ 1 - eta := by linarith
  have hpow_nonneg : 0 ≤ (1 - eta) ^ t := pow_nonneg h1_nonneg t
  have hprod : (1 - eta) ^ t * (1 + eta) ^ t ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg h1_nonneg (by linarith)) (by nlinarith)
  have hbern : 2 ≤ (1 + eta) ^ t := by
    have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ eta) t
    linarith
  have hmul : (1 - eta) ^ t * 2 ≤ (1 - eta) ^ t * (1 + eta) ^ t :=
    mul_le_mul_of_nonneg_left hbern hpow_nonneg
  linarith

/-- Counterexample to the omitted `(3 / 2) * (zeta ^ 2 + lam * rho ^ 2)` constant floor in Section
3.3.3 Theorem 3 (`main.tex:229`): for EVERY Big-`O` constant `K > 0`, on `M = 2` (`ι = Fin 2`),
`F = quadHalf` (`L = 1`, `FStar = 0`) with local objectives `f₀(z) = z ^ 2 / 2 - z` and
`f₁(z) = z ^ 2 / 2 + z` (`sigma = 0`, `zeta = 1`), pulling strength `lam = 0`, consensus bound
`rho = 1`, and common initialization `x₀ = 0` (`F(x₀) - FStar = 0`), there exist `N ≥ 1`, step size
`0 < eta ≤ (1 / 3 - lam) / (2 * L)`, and deterministic GRAWA iterates `x` such that every standing
assumption of Theorem 3 holds while `K * ((F(x₀) - FStar) / (M * N * eta) + (2 * L * zeta ^ 2 +
L * sigma ^ 2 + lam ^ 2 * rho ^ 2 * L) * eta)` is strictly smaller than the ergodic gradient norm
squared average. -/
theorem counterexample_nonconvex_omitted_constant_floor (K : ℝ) (hK : 0 < K) :
    let P : Measure Unit := Measure.dirac ()
    let L : ℝ := 1
    let lam : ℝ := 0
    let sigma : ℝ := 0
    let zeta : ℝ := 1
    let rho : ℝ := 1
    let x₀ : ℝ := 0
    let FStar : ℝ := 0
    let gradLocal : Fin 2 → ℝ → ℝ := fun m z ↦ if m = 0 then z - 1 else z + 1
    ∃ (N : ℕ) (eta : ℝ) (x : ℕ → Fin 2 → Unit → ℝ) (xc : ℕ → Unit → ℝ),
      0 < N ∧ 0 < eta ∧ eta ≤ (1 / 3 - lam) / (2 * L) ∧
      (∀ z : ℝ, (1 / 2 : ℝ) * ∑ m : Fin 2, gradLocal m z = quadHalfGrad z) ∧
      (∀ m z, ‖gradLocal m z - quadHalfGrad z‖ ^ 2 ≤ zeta ^ 2) ∧
      (∀ m, x 0 m () = x₀) ∧
      (∀ m, ∀ t ∈ range N, ∀ ω,
        x (t + 1) m ω = x t m ω - eta • gradLocal m (x t m ω) -
          (eta * lam) • (x t m ω - xc t ω)) ∧
      (∀ m, ∀ t ∈ range N, ∫ ω, ‖x t m ω - xc t ω‖ ^ 2 ∂P ≤ rho ^ 2) ∧
      K * ((quadHalf x₀ - FStar) / ((Fintype.card (Fin 2) : ℝ) * (N : ℝ) * eta) +
          (2 * L * zeta ^ 2 + L * sigma ^ 2 + lam ^ 2 * rho ^ 2 * L) * eta) <
        (1 / ((Fintype.card (Fin 2) : ℝ) * (N : ℝ))) *
          ∑ m : Fin 2, ∑ t ∈ range N, ∫ ω, ‖quadHalfGrad (x t m ω)‖ ^ 2 ∂P := by
  intro P L lam sigma zeta rho x₀ FStar gradLocal
  let eta : ℝ := 1 / (16 * K + 6)
  have heta_pos : 0 < eta := by positivity
  have heta_le_sixth : eta ≤ 1 / 6 := by
    dsimp only [eta]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let T₀ : ℕ := Nat.ceil (1 / eta) + 1
  have hT₀_pos : 0 < T₀ := Nat.succ_pos _
  let N : ℕ := 2 * T₀
  have hN_pos : 0 < N := by omega
  let x : ℕ → Fin 2 → Unit → ℝ := fun t m _ ↦
    if m = 0 then 1 - (1 - eta) ^ t else -(1 - (1 - eta) ^ t)
  let xc : ℕ → Unit → ℝ := fun _ _ ↦ 0
  refine ⟨N, eta, x, xc, hN_pos, heta_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [lam, L]
    linarith
  · intro z
    rw [Fin.sum_univ_two, quadHalfGrad_apply]
    simp only [gradLocal, Fin.isValue, ↓reduceIte, one_ne_zero]
    ring
  · intro m z
    rw [quadHalfGrad_apply, Real.norm_eq_abs, sq_abs]
    fin_cases m <;> simp [gradLocal, zeta]
  · intro m
    fin_cases m <;> simp [x, x₀]
  · intro m t _ ω
    fin_cases m <;> (simp [x, gradLocal, lam, pow_succ']; ring)
  · intro m t _
    rw [integral_dirac]
    have hpow0 : 0 ≤ (1 - eta) ^ t := pow_nonneg (by linarith) t
    have hpow1 : (1 - eta) ^ t ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [Real.norm_eq_abs, sq_abs]
    dsimp only [x, xc, rho]
    split_ifs <;> nlinarith
  · have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    rw [hcard]
    have hlhs : K * ((quadHalf x₀ - FStar) / (2 * (N : ℝ) * eta) +
        (2 * L * zeta ^ 2 + L * sigma ^ 2 + lam ^ 2 * rho ^ 2 * L) * eta) < 1 / 8 := by
      simp only [x₀, FStar, quadHalf_zero, sub_self, zero_div, zero_add, L, zeta, sigma, lam, rho]
      have hden : 0 < 16 * K + 6 := by positivity
      dsimp only [eta]
      rw [show (2 * 1 * 1 ^ 2 + 1 * 0 ^ 2 + 0 ^ 2 * 1 ^ 2 * 1) * (1 / (16 * K + 6)) =
        2 / (16 * K + 6) by ring, mul_div_assoc', div_lt_iff₀ hden]
      linarith
    have hworker_sum : ∀ m : Fin 2,
        (T₀ : ℝ) * (1 / 4) ≤ ∑ t ∈ range N, ∫ ω, ‖quadHalfGrad (x t m ω)‖ ^ 2 ∂P := by
      intro m
      have hterm : ∀ t : ℕ, ∫ ω, ‖quadHalfGrad (x t m ω)‖ ^ 2 ∂P = (1 - (1 - eta) ^ t) ^ 2 := by
        intro t
        rw [integral_dirac, quadHalfGrad_apply, Real.norm_eq_abs, sq_abs]
        dsimp only [x]
        split_ifs <;> ring
      simp_rw [hterm]
      have hsub : Finset.Ico T₀ N ⊆ range N :=
        fun t ht ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
      have hge : ∀ t ∈ Finset.Ico T₀ N, (1 / 4 : ℝ) ≤ (1 - (1 - eta) ^ t) ^ 2 := by
        intro t ht
        have ht_ge : T₀ ≤ t := (Finset.mem_Ico.mp ht).1
        have ht_eta : 1 ≤ (t : ℝ) * eta := by
          have hceil : 1 / eta ≤ (T₀ : ℝ) := by
            dsimp only [T₀]
            have hc := Nat.le_ceil (1 / eta)
            push_cast
            linarith
          have h1 : 1 ≤ (T₀ : ℝ) * eta := (div_le_iff₀ heta_pos).mp hceil
          have h2 : (T₀ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht_ge
          exact h1.trans (mul_le_mul_of_nonneg_right h2 heta_pos.le)
        have hhalf : (1 - eta) ^ t ≤ 1 / 2 :=
          one_sub_pow_le_half heta_pos (by linarith) ht_eta
        nlinarith
      calc (T₀ : ℝ) * (1 / 4)
          = ∑ _t ∈ Finset.Ico T₀ N, (1 / 4 : ℝ) := by
              rw [sum_const, Nat.card_Ico, show N - T₀ = T₀ by dsimp only [N]; omega, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.Ico T₀ N, (1 - (1 - eta) ^ t) ^ 2 := sum_le_sum hge
        _ ≤ ∑ t ∈ range N, (1 - (1 - eta) ^ t) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
    have hrhs : (1 / 8 : ℝ) ≤ (1 / (2 * (N : ℝ))) *
        ∑ m : Fin 2, ∑ t ∈ range N, ∫ ω, ‖quadHalfGrad (x t m ω)‖ ^ 2 ∂P := by
      have hsum2 : 2 * ((T₀ : ℝ) * (1 / 4)) ≤
          ∑ m : Fin 2, ∑ t ∈ range N, ∫ ω, ‖quadHalfGrad (x t m ω)‖ ^ 2 ∂P := by
        rw [Fin.sum_univ_two]
        linarith [hworker_sum 0, hworker_sum 1]
      have hT₀_pos_r : (0 : ℝ) < T₀ := Nat.cast_pos.mpr hT₀_pos
      have hN_eq : (N : ℝ) = 2 * (T₀ : ℝ) := by dsimp only [N]; push_cast; ring
      rw [hN_eq]
      have hdiv := mul_le_mul_of_nonneg_left hsum2
        (by positivity : (0 : ℝ) ≤ 1 / (2 * (2 * (T₀ : ℝ))))
      have heq : (1 / (2 * (2 * (T₀ : ℝ)))) * (2 * ((T₀ : ℝ) * (1 / 4))) = 1 / 8 := by
        field_simp [hT₀_pos_r.ne']
        ring
      linarith
    exact hlhs.trans_le hrhs

end CounterexampleNonconvexRate

/-! ### Counterexample 4: Consensus Variance Bound and Inner-Product Collapse -/

section CounterexampleAppendixConsensusBound

/-- Counterexample to the unguarded consensus second-moment bound (`appendix.tex:816-857`): taking
`Ω = Unit` with `P = Measure.dirac ()`, `M = 2` (`ι = Fin 2`), `E = ℝ`, constant iterates
`x _ = ![1, -1]`, deterministic uniform weights `beta _ = ![1 / 2, 1 / 2]`, `y = 1`, and `rho = 0`,
all pairwise inner products satisfy `𝔼[⟪xᵢ, xⱼ⟫] ≤ y ^ 2`, weight products satisfy
`𝔼[βᵢ * βⱼ] ≤ (rho ^ 2 + y ^ 2) / (y ^ 2 * M ^ 2)`, weights lie in the simplex and are
independent of iterates, yet `𝔼[‖x₀ - ∑ i, βᵢ • xᵢ‖ ^ 2] = 1 > 0 = rho ^ 2`. -/
theorem counterexample_appendix_consensus_bound :
    let P : Measure Unit := Measure.dirac ()
    let x : Unit → Fin 2 → ℝ := fun _ ↦ ![(1 : ℝ), (-1 : ℝ)]
    let beta : Unit → Fin 2 → ℝ := fun _ ↦ ![(1 / 2 : ℝ), (1 / 2 : ℝ)]
    let y : ℝ := 1
    let rho : ℝ := 0
    (∀ i j, ∫ ω, ⟪x ω i, x ω j⟫ ∂P ≤ y ^ 2) ∧
      (∀ i j, ∫ ω, beta ω i * beta ω j ∂P ≤
        (rho ^ 2 + y ^ 2) / (y ^ 2 * (Fintype.card (Fin 2) : ℝ) ^ 2)) ∧
      (∀ ω i, 0 ≤ beta ω i) ∧
      (∀ ω, ∑ i, beta ω i = 1) ∧
      (∀ m i, ∫ ω, beta ω i * ⟪x ω m, x ω i⟫ ∂P =
        (∫ ω, beta ω i ∂P) * (∫ ω, ⟪x ω m, x ω i⟫ ∂P)) ∧
      rho ^ 2 < ∫ ω, ‖x ω 0 - ∑ i, beta ω i • x ω i‖ ^ 2 ∂P := by
  intro P x beta y rho
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [integral_dirac]
    fin_cases i <;> fin_cases j <;> simp [x, y]
  · intro i j
    rw [integral_dirac]
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    rw [hcard]
    fin_cases i <;> fin_cases j <;> (simp [beta, y, rho]; norm_num)
  · intro _ i
    fin_cases i <;> simp [beta]
  · intro _
    rw [Fin.sum_univ_two]
    simp [beta]
    norm_num
  · intro m i
    simp [P]
  · rw [integral_dirac, Fin.sum_univ_two]
    simp [x, beta, rho]

/-- Degeneracy of combining `∀ i j, 𝔼[⟪xᵢ, xⱼ⟫] ≤ y ^ 2` with `∀ i, y ^ 2 ≤ 𝔼[⟪xₘ, xᵢ⟫]`:
expanding `‖xₘ - xᵢ‖ ^ 2 = ‖xₘ‖ ^ 2 - 2 * ⟪xₘ, xᵢ⟫ + ‖xᵢ‖ ^ 2` forces
`∫ ω, ‖x ω m - x ω i‖ ^ 2 ∂ℙ = 0` for every worker `i`, collapsing all workers to `x ω m` in `L²`.
Hence repairing Appendix E.4 requires either the unconditional `-y ^ 2` lower bound
(`≤ rho ^ 2 + 4 * y ^ 2`) or a strict `c < y ^ 2` lower bound (`≤ rho ^ 2 + 2 * (y ^ 2 - c)`). -/
theorem consensus_inner_ge_implies_norm_sub_sq_eq_zero
    {ι Ω E : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y : ℝ} {x : Ω → ι → E} (m i : ι)
    (hint_m : Integrable (fun ω ↦ ‖x ω m‖ ^ 2) ℙ)
    (hint_i : Integrable (fun ω ↦ ‖x ω i‖ ^ 2) ℙ)
    (hint_mi : Integrable (fun ω ↦ ⟪x ω m, x ω i⟫) ℙ)
    (hupper_m : ∫ ω, ⟪x ω m, x ω m⟫ ∂ℙ ≤ y ^ 2)
    (hupper_i : ∫ ω, ⟪x ω i, x ω i⟫ ∂ℙ ≤ y ^ 2)
    (hlower_mi : y ^ 2 ≤ ∫ ω, ⟪x ω m, x ω i⟫ ∂ℙ) :
    ∫ ω, ‖x ω m - x ω i‖ ^ 2 ∂ℙ = 0 := by
  have hnonneg : 0 ≤ ∫ ω, ‖x ω m - x ω i‖ ^ 2 ∂ℙ := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : (fun ω ↦ ‖x ω m - x ω i‖ ^ 2) =
      fun ω ↦ (‖x ω m‖ ^ 2 - 2 * ⟪x ω m, x ω i⟫) + ‖x ω i‖ ^ 2 := by
    ext ω
    exact norm_sub_sq_real (x ω m) (x ω i)
  have hint_2mi : Integrable (fun ω ↦ 2 * ⟪x ω m, x ω i⟫) ℙ := hint_mi.const_mul 2
  have hint_sub : Integrable (fun ω ↦ ‖x ω m‖ ^ 2 - 2 * ⟪x ω m, x ω i⟫) ℙ :=
    hint_m.sub hint_2mi
  have hexp : ∫ ω, ‖x ω m - x ω i‖ ^ 2 ∂ℙ =
      ∫ ω, ‖x ω m‖ ^ 2 ∂ℙ - 2 * ∫ ω, ⟪x ω m, x ω i⟫ ∂ℙ + ∫ ω, ‖x ω i‖ ^ 2 ∂ℙ := by
    rw [hpt, integral_add hint_sub hint_i, integral_sub hint_m hint_2mi, integral_const_mul]
  have hm : ∫ ω, ‖x ω m‖ ^ 2 ∂ℙ ≤ y ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hupper_m
  have hi : ∫ ω, ‖x ω i‖ ^ 2 ∂ℙ ≤ y ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hupper_i
  linarith

end CounterexampleAppendixConsensusBound

/-! ### Domain Consistency and Non-Vacuity Checks -/

section DomainConsistency

/-- **Inconsistency of global `L`-smoothness with global linear cone growth (`p = 1` sPL)**:
on any nontrivial real inner product space `E`, if `0 < L` and `0 < k`, no pair `(f, g)` with global
minimizer `xStar` can simultaneously satisfy `TauCeti.HasLipschitzGrad L f g` and
`∀ x, k * ‖x - xStar‖ ≤ |f x - f xStar|`. -/
theorem not_exists_hasLipschitzGrad_and_cone_of_nontrivial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {L k : ℝ} (hL : 0 < L) (hk : 0 < k) :
    ¬ ∃ (f : E → ℝ) (g : E → E) (xStar : E),
      TauCeti.HasLipschitzGrad L f g ∧
      IsMinOn f univ xStar ∧
      ∀ x : E, k * ‖x - xStar‖ ≤ |f x - f xStar| := by
  rintro ⟨f, g, xStar, hsmooth, hmin, hcone⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := k / (L * ‖v‖)
  have ht_pos : 0 < t := div_pos hk (mul_pos hL hv_pos)
  let x : E := xStar + t • v
  have hdiff : x - xStar = t • v := add_sub_cancel_left xStar (t • v)
  have hnorm : ‖x - xStar‖ = k / L := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp only [t]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hv_pos.ne']
  have hnonneg : 0 ≤ f x - f xStar := sub_nonneg.mpr (hmin (mem_univ x))
  have hlow : k * (k / L) ≤ f x - f xStar := by
    have hc := hcone x
    rw [abs_of_nonneg hnonneg, hnorm] at hc
    exact hc
  have hupp : f x - f xStar ≤ L / 2 * (k / L) ^ 2 := by
    have hs := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin x
    rw [hnorm] at hs
    exact hs
  have hquad : L / 2 * (k / L) ^ 2 = k ^ 2 / (2 * L) := by
    field_simp [hL.ne']
  have hlin : k * (k / L) = k ^ 2 / L := by
    ring
  rw [hlin] at hlow
  rw [hquad] at hupp
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hstrict : k ^ 2 / (2 * L) < k ^ 2 / L := by
    rw [div_lt_div_iff₀ (mul_pos two_pos hL) hL]
    nlinarith
  linarith

/-- **Single-sphere rigidity of `L ≤ k * mu` (`appendix.tex:415`)**: even pointwise for an
`L`-smooth function `f` with unconstrained global minimizer `xStar` (`0 < L`, `0 < mu`), any
non-minimizer point `z ≠ xStar` satisfying `k * ‖z - xStar‖ ≤ |f z - f xStar|`,
`mu * (f z - f xStar) ≤ ‖g z‖`, and `L ≤ k * mu` must satisfy `‖z - xStar‖ = 2 / mu` and
`f z - f xStar = 2 * L / mu ^ 2`. In particular, no two non-minimizer points `a, b` on any domain
`D` can satisfy `f a < f b` under `L ≤ k * mu`. -/
theorem apply_eq_of_lipschitz_le_cone_mul_sPL
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L k mu : ℝ} {f : E → ℝ} {g : E → E} {xStar z : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hL : 0 < L) (hmu : 0 < mu) (hLkm : L ≤ k * mu)
    (hz : z ≠ xStar)
    (hcone : k * ‖z - xStar‖ ≤ |f z - f xStar|)
    (hspl : mu * (f z - f xStar) ≤ ‖g z‖) :
    ‖z - xStar‖ = 2 / mu ∧ f z - f xStar = 2 * L / mu ^ 2 := by
  have hg0 : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hlip_z : ‖g z‖ ≤ L * ‖z - xStar‖ := by
    simpa only [hg0, sub_zero] using hsmooth.lipschitz z xStar
  have hkm_le : k * mu ≤ L :=
    cone_mul_sPL_le_lipschitz_at_point hz (hmin (mem_univ z)) hmu.le hcone hspl hlip_z
  have hkmu : k * mu = L := le_antisymm hkm_le hLkm
  have hcone' : k * ‖z - xStar‖ ≤ f z - f xStar := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr (hmin (mem_univ z)))] using hcone
  have hmuk : L * ‖z - xStar‖ ≤ mu * (f z - f xStar) := by
    calc L * ‖z - xStar‖
        = mu * (k * ‖z - xStar‖) := by rw [← hkmu]; ring
      _ ≤ mu * (f z - f xStar) := mul_le_mul_of_nonneg_left hcone' hmu.le
  have hgz_eq : ‖g z‖ = L * ‖z - xStar‖ := le_antisymm hlip_z (hmuk.trans hspl)
  have hmuf_eq : mu * (f z - f xStar) = L * ‖z - xStar‖ := le_antisymm (hspl.trans hlip_z) hmuk
  have hupp : f z - f xStar ≤ L / 2 * ‖z - xStar‖ ^ 2 :=
    hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin z
  have hlow : L / 2 * ‖z - xStar‖ ^ 2 ≤ f z - f xStar := by
    have hstep := hsmooth.apply_le_add_inner_add_div_norm_sq z (z - L⁻¹ • g z)
    have hdiff : z - L⁻¹ • g z - z = -(L⁻¹ • g z) := by abel
    have hmin_step : f xStar ≤ f (z - L⁻¹ • g z) := hmin (mem_univ _)
    rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), hgz_eq] at hstep
    have halg : L⁻¹ * (L * ‖z - xStar‖) ^ 2 - L / 2 * (L⁻¹ * (L * ‖z - xStar‖)) ^ 2 =
        L / 2 * ‖z - xStar‖ ^ 2 := by
      field_simp [hL.ne']
      ring
    linarith
  have hf_quad : f z - f xStar = L / 2 * ‖z - xStar‖ ^ 2 := le_antisymm hupp hlow
  have hnorm_pos : 0 < ‖z - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hnorm_eq : ‖z - xStar‖ = 2 / mu := by
    rw [hf_quad] at hmuf_eq
    have hprod : L * ‖z - xStar‖ * (mu * ‖z - xStar‖ - 2) = 0 := by linarith
    have hLP : L * ‖z - xStar‖ ≠ 0 := (mul_pos hL hnorm_pos).ne'
    have hmu_norm : mu * ‖z - xStar‖ = 2 := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact absurd h hLP
      · linarith
    rw [eq_div_iff hmu.ne']
    linarith
  refine ⟨hnorm_eq, ?_⟩
  rw [hf_quad, hnorm_eq]
  field_simp [hmu.ne']

/-- **Zero-dimensional joint inhabitation**: on the zero-dimensional Euclidean space
`E = EuclideanSpace ℝ (Fin 0)` with `L = 0`, `k = 0`, and `mu = 0`, the standing smoothness,
convexity, strong convexity, global minimizer, and `p = 1` sPL assumptions are jointly
satisfied by the zero function. -/
theorem exists_joint_convex_assumptions_zero_dim :
    let E := EuclideanSpace ℝ (Fin 0)
    ∃ (f : E → ℝ) (g : E → E) (xStar : E),
      TauCeti.HasLipschitzGrad 0 f g ∧
      ConvexOn ℝ univ f ∧
      StrongConvexOn univ 0 f ∧
      IsMinOn f univ xStar ∧
      ∀ x : E, 0 * ‖x - xStar‖ ≤ |f x - f xStar| := by
  intro E
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, 0, ?_, convexOn_const 0 convex_univ, ?_, ?_, ?_⟩
  · refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have h0 : innerSL ℝ (0 : E) = (0 : E →L[ℝ] ℝ) := map_zero (innerSL ℝ)
      rw [h0, hasFDerivAt_iff_tendsto]
      simp
    · simp
  · rw [strongConvexOn_zero]
    exact convexOn_const 0 convex_univ
  · intro x _
    exact le_rfl
  · intro x
    simp

end DomainConsistency

end Papers.arxiv_2403_04206

end

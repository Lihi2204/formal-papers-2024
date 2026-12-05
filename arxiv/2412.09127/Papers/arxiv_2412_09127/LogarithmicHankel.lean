module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Coefficient bounds for starlike functions associated with Gregory coefficients",
   arXiv:2412.09127v1, https://arxiv.org/abs/2412.09127. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09127.GregoryStarlike

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Papers.arxiv_2412_09127.DiscQuadraticBound
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Second Hankel Determinant of Logarithmic Coefficients for $\mathcal{S}^*_G$

This module formalizes Section 2 of Ahamed and Mandal (`arXiv:2412.09127v1`):
- the expressions for the first three logarithmic coefficients $\gamma_1, \gamma_2, \gamma_3$ of a
  normalized analytic function $f \in \mathcal{A}$ in terms of its Taylor coefficients
  $a_2, a_3, a_4$;
- the second Hankel determinant of logarithmic coefficients
  $H_{2,1}(F_f/2) = \gamma_1 \gamma_3 - \gamma_2^2 = (a_2^4 - 12 a_3^2 + 12 a_2 a_4) / 48$ and
  its rotation covariance $H_{2,1}(F_{f_\theta}/2) = e^{4i\theta} H_{2,1}(F_f/2)$;
- the Libera–Złotkiewicz coefficient parameterization of $\mathcal{P}$ for $c_1 \ge 0$ together
  with all three boundary extremal uniqueness characterizations (orders 1, 2, and 3);
- the sharp bound $|H_{2,1}(F_f/2)| \le 1/64$ on the Gregory starlike class $\mathcal{S}^*_G$,
  attained by the second extremal function `gregoryExtremal 2`.

All results are proved under standard Lean axioms.

## Main declarations

- `logCoeff_one_eq_taylorCoeffZero`, `logCoeff_two_eq_taylorCoeffZero`,
  `logCoeff_three_eq_taylorCoeffZero`: formulas for $\gamma_1, \gamma_2, \gamma_3$ in terms of
  $a_2, a_3, a_4$.
- `logHankel21`, `logHankel21_def`, `logHankel21_apply`, `logHankel21_eq_taylorCoeffZero`,
  `isNormalizedAnalytic_rotateFun`, `logHankel21_rotateFun`, `norm_logHankel21_rotateFun`:
  second Hankel determinant $H_{2,1}(F_f/2)$, Taylor expression, and rotational invariance.
- `exists_liberaZlotkiewicz_tau_repr`: Libera–Złotkiewicz $(\tau_1, \tau_2, \tau_3)$
  parameterization of $(c_1, c_2, c_3)$ for normalized Carathéodory functions with $c_1 \ge 0$.
- `caratheodoryExtremalThree`, `isNormalizedCaratheodory_caratheodoryExtremalThree`,
  `deriv_caratheodoryExtremalThree_zero`,
  `iteratedDeriv_two_caratheodoryExtremalThree_zero_div_two`,
  `iteratedDeriv_three_caratheodoryExtremalThree_zero_div_six`,
  `eqOn_caratheodoryExtremalThree_of_coeff`,
  `isNormalizedCaratheodory_and_eqOn_caratheodoryExtremalOne`,
  `isNormalizedCaratheodory_and_eqOn_caratheodoryExtremalTwo`,
  `isNormalizedCaratheodory_and_eqOn_caratheodoryExtremalThree`: third-order Carathéodory
  extremal family and uniqueness clauses of all three orders.
- `logHankel21_eq_caratheodoryCoeff`, `logHankel21_eq_liberaZlotkiewicz_tau`,
  `norm_logHankel21_le`, `logHankel21_gregoryExtremal_two`,
  `norm_logHankel21_gregoryExtremal_two`, `exists_isGregoryStarlike_norm_logHankel21_eq`:
  Carathéodory/Libera–Złotkiewicz reductions, sharp bound $|H_{2,1}(F_f/2)| \le 1/64$, and
  extremal attainment on $\mathcal{S}^*_G$.

## Source correspondence

In `San-Aha-25-04-2024.tex` (`arXiv:2412.09127v1`):
- Section 2: `logCoeff_one_eq_taylorCoeffZero`,
  `logCoeff_two_eq_taylorCoeffZero`, `logCoeff_three_eq_taylorCoeffZero`.
- Section 2 (`\label{eq-2.2}` and rotation covariance): `logHankel21`,
  `logHankel21_eq_taylorCoeffZero`, `logHankel21_rotateFun`, `norm_logHankel21_rotateFun`.
- Section 2 (`\label{lem-2.1}`, `\label{eq-2.4}`–`\label{eq-2.6}` and extremal uniqueness):
  `exists_liberaZlotkiewicz_tau_repr`, `caratheodoryExtremalThree`,
  `eqOn_caratheodoryExtremalThree_of_coeff`,
  `isNormalizedCaratheodory_and_eqOn_caratheodoryExtremalOne`,
  `isNormalizedCaratheodory_and_eqOn_caratheodoryExtremalTwo`,
  `isNormalizedCaratheodory_and_eqOn_caratheodoryExtremalThree`.
- Section 2 (`\label{Th-2.1}`, sharpness):
  `logHankel21_eq_caratheodoryCoeff`, `logHankel21_eq_liberaZlotkiewicz_tau`,
  `norm_logHankel21_le`, `norm_logHankel21_gregoryExtremal_two`,
  `exists_isGregoryStarlike_norm_logHankel21_eq`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2412_09127

open Complex (taylorCoeffZero taylorCoeffZero_def taylorCoeffZero_zero taylorCoeffZero_one)

/-! ### Private Taylor-coefficient calculus helpers -/

section TaylorHelpers


private lemma taylorCoeffZero_two (f : ℂ → ℂ) :
    taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  simp [taylorCoeffZero_def, Nat.factorial]

private lemma taylorCoeffZero_three (f : ℂ → ℂ) :
    taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6 := by
  simp [taylorCoeffZero_def, Nat.factorial]

private lemma taylorCoeffZero_congr_nhds {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 (0 : ℂ)] g) (n : ℕ) :
    taylorCoeffZero f n = taylorCoeffZero g n := by
  simp only [taylorCoeffZero_def, h.iteratedDeriv_eq n]

private lemma taylorCoeffZero_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (deriv f) n = (n + 1 : ℂ) * taylorCoeffZero f (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add_one]
  field_simp

private lemma taylorCoeffZero_mul {f g : ℂ → ℂ} {n : ℕ} (hf : ContDiffAt ℂ n f 0)
    (hg : ContDiffAt ℂ n g 0) :
    taylorCoeffZero (fun z ↦ f z * g z) n =
      ∑ i ∈ Finset.range (n + 1), taylorCoeffZero f i * taylorCoeffZero g (n - i) := by
  have hmul : (fun z ↦ f z * g z) = f * g := rfl
  rw [taylorCoeffZero_def, hmul, iteratedDeriv_mul hf hg, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hfac : (n.factorial : ℂ) =
      (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
  have hne : (n.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  rw [hfac, taylorCoeffZero_def, taylorCoeffZero_def]
  field_simp [hne]

private lemma taylorCoeffZero_dslope_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0)
    (n : ℕ) : taylorCoeffZero (dslope f 0) n = taylorCoeffZero f (n + 1) := by
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 r) := fun _ hz ↦
    (hball (Metric.mem_ball.mp hz)).differentiableAt.differentiableWithinAt
  have hq_an : AnalyticAt ℂ (dslope f 0) 0 :=
    ((Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self hr0))).mpr hdiff).analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self hr0))
  have hmul : f = fun z ↦ z * dslope f 0 z := funext fun z ↦ by
    have h := sub_smul_dslope f 0 z
    rw [sub_zero, smul_eq_mul, hf0, sub_zero] at h
    exact h.symm
  have hid : ∀ k : ℕ, taylorCoeffZero (fun z : ℂ ↦ z) k = if k = 1 then 1 else 0 := fun k ↦ by
    rw [taylorCoeffZero_def]
    have h := iteratedDeriv_fun_pow_zero (𝕜 := ℂ) (n := k) (m := 1)
    simp only [pow_one, Nat.factorial_one] at h
    rw [h]
    split_ifs with hk1 <;> simp [hk1]
  calc taylorCoeffZero (dslope f 0) n
      = ∑ i ∈ Finset.range (n + 2),
          taylorCoeffZero (fun z : ℂ ↦ z) i * taylorCoeffZero (dslope f 0) (n + 1 - i) := by
        rw [Finset.sum_eq_single 1]
        · simp [hid]
        · intro i _ hi
          simp [hid i, hi]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (by omega)) hmem
    _ = taylorCoeffZero (fun z ↦ z * dslope f 0 z) (n + 1) :=
        (taylorCoeffZero_mul (analyticAt_id.contDiffAt) hq_an.contDiffAt).symm
    _ = taylorCoeffZero f (n + 1) := by rw [← hmul]

private lemma taylorCoeffZero_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (fun z ↦ c * f z) n = c * taylorCoeffZero f n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma taylorCoeffZero_cubic (c₀ c₁ c₂ c₃ : ℂ) :
    let P : ℂ → ℂ := fun z ↦ c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3
    taylorCoeffZero P 0 = c₀ ∧ taylorCoeffZero P 1 = c₁ ∧
      taylorCoeffZero P 2 = c₂ ∧ taylorCoeffZero P 3 = c₃ := by
  intro P
  have hP_an : ∀ m : ℕ, AnalyticAt ℂ (fun z : ℂ ↦ z ^ m) 0 := fun m ↦ analyticAt_id.pow m
  have hadd : ∀ {f g : ℂ → ℂ} {n : ℕ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
      taylorCoeffZero (fun z ↦ f z + g z) n = taylorCoeffZero f n + taylorCoeffZero g n := by
    intro f g n hf hg
    rw [taylorCoeffZero_def, show (fun z ↦ f z + g z) = f + g from rfl,
      iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div, taylorCoeffZero_def,
      taylorCoeffZero_def]
  have hpow : ∀ n m : ℕ, taylorCoeffZero (fun z : ℂ ↦ z ^ m) n = if n = m then 1 else 0 := by
    intro n m
    rw [taylorCoeffZero_def, iteratedDeriv_fun_pow_zero]
    split_ifs with h
    · subst h; simp [Nat.factorial_ne_zero]
    · simp
  have hconst : ∀ n : ℕ, taylorCoeffZero (fun _ : ℂ ↦ c₀) n = if n = 0 then c₀ else 0 := by
    intro n
    cases n with
    | zero => simp
    | succ k => simp [taylorCoeffZero_def, iteratedDeriv_const]
  have hterm : ∀ n : ℕ, taylorCoeffZero P n =
      (if n = 0 then c₀ else 0) + c₁ * (if n = 1 then 1 else 0) +
        c₂ * (if n = 2 then 1 else 0) + c₃ * (if n = 3 then 1 else 0) := by
    intro n
    let f₀ : ℂ → ℂ := fun _ ↦ c₀
    let f₁ : ℂ → ℂ := fun z ↦ c₁ * z
    let f₂ : ℂ → ℂ := fun z ↦ c₂ * z ^ 2
    let f₃ : ℂ → ℂ := fun z ↦ c₃ * z ^ 3
    have ha0 : AnalyticAt ℂ f₀ 0 := analyticAt_const
    have ha1 : AnalyticAt ℂ f₁ 0 := analyticAt_const.mul analyticAt_id
    have ha2 : AnalyticAt ℂ f₂ 0 := analyticAt_const.mul (hP_an 2)
    have ha3 : AnalyticAt ℂ f₃ 0 := analyticAt_const.mul (hP_an 3)
    have ha01 : AnalyticAt ℂ (fun z ↦ f₀ z + f₁ z) 0 := ha0.add ha1
    have ha012 : AnalyticAt ℂ (fun z ↦ (f₀ z + f₁ z) + f₂ z) 0 := ha01.add ha2
    have hP_eq : P = fun z ↦ ((f₀ z + f₁ z) + f₂ z) + f₃ z := rfl
    rw [hP_eq, hadd ha012 ha3, hadd ha01 ha2, hadd ha0 ha1, hconst,
      taylorCoeffZero_const_mul, taylorCoeffZero_const_mul, taylorCoeffZero_const_mul,
      show (fun z : ℂ ↦ z) = fun z ↦ z ^ 1 from funext fun z ↦ (pow_one z).symm,
      hpow, hpow, hpow]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hterm]

end TaylorHelpers

/-! ### Logarithmic coefficients $\gamma_1, \gamma_2, \gamma_3$ and $H_{2,1}(F_f/2)$ -/

section LogarithmicHankelDef

/-- First logarithmic coefficient $\gamma_1 = a_2 / 2$ of a normalized analytic function. -/
theorem logCoeff_one_eq_taylorCoeffZero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.logCoeff f 1 = taylorCoeffZero f 2 / 2 := by
  rw [hf.logCoeff_one, taylorCoeffZero_two]

/-- Second logarithmic coefficient $\gamma_2 = (a_3 - a_2^2 / 2) / 2$ of a normalized analytic
function. -/
theorem logCoeff_two_eq_taylorCoeffZero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.logCoeff f 2 = (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 / 2) / 2 := by
  rw [hf.logCoeff_two, taylorCoeffZero_two, taylorCoeffZero_three]
  ring

/-- Third logarithmic coefficient $\gamma_3 = (a_4 - a_2 a_3 + a_2^3 / 3) / 2$ of a normalized
analytic function. -/
theorem logCoeff_three_eq_taylorCoeffZero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.logCoeff f 3 =
      (taylorCoeffZero f 4 - taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        taylorCoeffZero f 2 ^ 3 / 3) / 2 := by
  let q : ℂ → ℂ := dslope f 0
  let L : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.log (q z)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_an : AnalyticAt ℂ f 0 := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hf.differentiableOn_dslope
  have hq_an : AnalyticAt ℂ q 0 := hq_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hq0 : q 0 = 1 := hf.dslope_zero
  have hslit_ev : ∀ᶠ z in 𝓝 (0 : ℂ), q z ∈ Complex.slitPlane :=
    (hq_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)).eventually
      (Complex.isOpen_slitPlane.mem_nhds (by rw [hq0]; exact Complex.one_mem_slitPlane))
  have hboth_ev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 ∧ q z ∈ Complex.slitPlane :=
    Filter.Eventually.and (isOpen_ball.mem_nhds h0) hslit_ev
  obtain ⟨U, hU_sub, hU_open, h0U⟩ := _root_.eventually_nhds_iff.mp hboth_ev
  have hL_hasDeriv : ∀ z ∈ U, HasDerivAt L ((1 / 2 : ℂ) * (deriv q z / q z)) z := by
    intro z hz
    have hqd : HasDerivAt q (deriv q z) z :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds (hU_sub z hz).1)).hasDerivAt
    have hc := ((Complex.hasDerivAt_log (hU_sub z hz).2).comp z hqd).const_mul (1 / 2 : ℂ)
    exact hc.congr_deriv (by simp [div_eq_mul_inv, mul_comm, mul_assoc])
  have hL_diff : DifferentiableOn ℂ L U := fun z hz ↦
    (hL_hasDeriv z hz).differentiableAt.differentiableWithinAt
  have hL_an : AnalyticAt ℂ L 0 := hL_diff.analyticAt (hU_open.mem_nhds h0U)
  have hrel : (fun z ↦ (2 * deriv L z) * q z) =ᶠ[𝓝 (0 : ℂ)] deriv q := by
    filter_upwards [hU_open.mem_nhds h0U] with z hz
    rw [(hL_hasDeriv z hz).deriv]
    have hqne : q z ≠ 0 := Complex.slitPlane_ne_zero (hU_sub z hz).2
    field_simp [hqne]
  have hL_coeff : ∀ k : ℕ, taylorCoeffZero L k = Complex.logCoeff f k := fun k ↦ by
    rw [taylorCoeffZero_def, Complex.logCoeff_def]
  have hq_shift : ∀ k : ℕ, taylorCoeffZero q k = taylorCoeffZero f (k + 1) :=
    taylorCoeffZero_dslope_zero hf_an hf.map_zero
  have hq_c0 : taylorCoeffZero q 0 = 1 := by simp [hq0]
  have h2L_an : AnalyticAt ℂ (fun z ↦ 2 * deriv L z) 0 := analyticAt_const.mul hL_an.deriv
  have he2 := taylorCoeffZero_congr_nhds hrel 2
  rw [taylorCoeffZero_mul h2L_an.contDiffAt hq_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at he2
  simp only [Nat.sub_zero, show 2 - 1 = 1 by rfl, Nat.sub_self, taylorCoeffZero_const_mul,
    taylorCoeffZero_deriv, hL_coeff, hq_c0, hq_shift, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_add, one_add_one_eq_two, show (2 : ℂ) + 1 = 3 by norm_num,
    logCoeff_one_eq_taylorCoeffZero hf, logCoeff_two_eq_taylorCoeffZero hf] at he2
  linear_combination he2 / 6

/-- The second Hankel determinant of logarithmic coefficients
$H_{2,1}(F_f/2) = \gamma_1(f) \gamma_3(f) - \gamma_2(f)^2$. -/
noncomputable def logHankel21 (f : ℂ → ℂ) : ℂ :=
  Complex.logCoeff f 1 * Complex.logCoeff f 3 - Complex.logCoeff f 2 ^ 2

/-- Definitional formula for `logHankel21`. -/
theorem logHankel21_def :
    logHankel21 = fun f ↦
      Complex.logCoeff f 1 * Complex.logCoeff f 3 - Complex.logCoeff f 2 ^ 2 := by
  ext f
  rw [logHankel21]

/-- Pointwise evaluation formula for `logHankel21`. -/
@[simp, grind =]
theorem logHankel21_apply (f : ℂ → ℂ) :
    logHankel21 f =
      Complex.logCoeff f 1 * Complex.logCoeff f 3 - Complex.logCoeff f 2 ^ 2 := by
  rw [logHankel21]

/-- Taylor-coefficient expression for `logHankel21 f` on `Complex.IsNormalizedAnalytic`. -/
theorem logHankel21_eq_taylorCoeffZero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    logHankel21 f =
      (taylorCoeffZero f 2 ^ 4 - 12 * taylorCoeffZero f 3 ^ 2 +
        12 * taylorCoeffZero f 2 * taylorCoeffZero f 4) / 48 := by
  rw [logHankel21_apply, logCoeff_one_eq_taylorCoeffZero hf, logCoeff_two_eq_taylorCoeffZero hf,
    logCoeff_three_eq_taylorCoeffZero hf]
  ring

/-- Rotation `rotateFun θ f` preserves `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_rotateFun {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (θ : ℝ) : Complex.IsNormalizedAnalytic (rotateFun θ f) := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hu_inv : Complex.exp (-(θ : ℂ) * Complex.I) = u⁻¹ := by
    rw [neg_mul, Complex.exp_neg]
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hfun : rotateFun θ f = fun z ↦ u⁻¹ * f (u * z) := funext fun z ↦ by
    rw [rotateFun_apply, hu_inv]
  have hd_rot : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (rotateFun θ f) (deriv f (u * z)) z := by
    intro z hz
    have hfd : HasDerivAt f (deriv f (u * z)) (u * z) :=
      (hf.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hc := (hfd.comp z ((hasDerivAt_id z).const_mul u)).const_mul u⁻¹
    rw [hfun]
    refine hc.congr_deriv ?_
    simp [mul_left_comm, inv_mul_cancel₀ hu_ne]
  exact Complex.isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hd_rot z hz).differentiableAt.differentiableWithinAt,
      by simp [rotateFun_apply, hf.map_zero],
      by simpa [hf.deriv_zero] using (hd_rot 0 (mem_ball_self one_pos)).deriv⟩

/-- Rotation covariance of `logHankel21`:
$H_{2,1}(F_{f_\theta}/2) = e^{4 i \theta} H_{2,1}(F_f/2)$. -/
theorem logHankel21_rotateFun {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) (θ : ℝ) :
    logHankel21 (rotateFun θ f) = Complex.exp (4 * (θ : ℂ) * Complex.I) * logHankel21 f := by
  rw [logHankel21_eq_taylorCoeffZero (isNormalizedAnalytic_rotateFun hf θ),
    logHankel21_eq_taylorCoeffZero hf, taylorCoeffZero_rotateFun, taylorCoeffZero_rotateFun,
    taylorCoeffZero_rotateFun]
  have he1 : Complex.exp (((2 : ℕ) - 1 : ℂ) * (θ : ℂ) * Complex.I) ^ 4 =
      Complex.exp (4 * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have he2 : Complex.exp (((3 : ℕ) - 1 : ℂ) * (θ : ℂ) * Complex.I) ^ 2 =
      Complex.exp (4 * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have he3 : Complex.exp (((2 : ℕ) - 1 : ℂ) * (θ : ℂ) * Complex.I) *
      Complex.exp (((4 : ℕ) - 1 : ℂ) * (θ : ℂ) * Complex.I) =
      Complex.exp (4 * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [mul_pow, mul_pow, he1, he2]
  linear_combination (taylorCoeffZero f 2 * taylorCoeffZero f 4 / 4) * he3

/-- Rotational invariance of the modulus `‖logHankel21 f‖` on `Complex.IsNormalizedAnalytic`. -/
theorem norm_logHankel21_rotateFun {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) (θ : ℝ) :
    ‖logHankel21 (rotateFun θ f)‖ = ‖logHankel21 f‖ := by
  rw [logHankel21_rotateFun hf θ, norm_mul,
    show 4 * (θ : ℂ) * Complex.I = ((4 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

end LogarithmicHankelDef

/-! ### Libera–Złotkiewicz parameterization and Carathéodory extremal uniqueness -/

section LiberaZlotkiewicz

/-- **Libera–Złotkiewicz coefficient parameterization on $\mathcal{P}$ with $c_1 \ge 0$.**
For every normalized Carathéodory function `p` whose first Taylor coefficient `deriv p 0` is real
and nonnegative, there exist `τ₁ ∈ [0, 1]` and `τ₂, τ₃ ∈ closedBall 0 1` expressing the first
three Taylor coefficients of `p` at `0`. -/
theorem exists_liberaZlotkiewicz_tau_repr {p : ℂ → ℂ} (hp : Complex.IsNormalizedCaratheodory p)
    (him : (deriv p 0).im = 0) (hre : 0 ≤ (deriv p 0).re) :
    ∃ (τ₁ : ℝ) (τ₂ τ₃ : ℂ), τ₁ ∈ Set.Icc (0 : ℝ) 1 ∧
      τ₂ ∈ Metric.closedBall (0 : ℂ) 1 ∧ τ₃ ∈ Metric.closedBall (0 : ℂ) 1 ∧
      deriv p 0 = 2 * (τ₁ : ℂ) ∧
      iteratedDeriv 2 p 0 / 2 =
        2 * (τ₁ : ℂ) ^ 2 + 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * τ₂ ∧
      iteratedDeriv 3 p 0 / 6 =
        2 * (τ₁ : ℂ) ^ 3 + 4 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ -
          2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * (τ₁ : ℂ) * τ₂ ^ 2 +
          2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, hc1, hc2, hc3⟩ := hp.exists_coeff_one_two_three_repr
  have ht₁_im : t₁.im = 0 := by
    have h := congrArg Complex.im hc1
    simp only [him, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero] at h
    linarith
  have ht₁_re : 0 ≤ t₁.re := by
    have h := congrArg Complex.re hc1
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h
    linarith
  let τ₁ : ℝ := t₁.re
  have ht₁_eq : t₁ = (τ₁ : ℂ) := Complex.ext rfl (by simp [ht₁_im])
  have hτ₁_norm : ‖t₁‖ = τ₁ := by
    rw [ht₁_eq, Complex.norm_real, Real.norm_of_nonneg ht₁_re]
  have hτ₁_mem : τ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₁_re, hτ₁_norm ▸ ht₁⟩
  have hconj : starRingEnd ℂ t₁ = (τ₁ : ℂ) := by
    rw [ht₁_eq, Complex.conj_ofReal]
  refine ⟨τ₁, t₂, t₃, hτ₁_mem, mem_closedBall_zero_iff.mpr ht₂, mem_closedBall_zero_iff.mpr ht₃,
    ?_, ?_, ?_⟩
  · rwa [ht₁_eq] at hc1
  · rwa [hτ₁_norm, ht₁_eq] at hc2
  · rwa [hτ₁_norm, hconj, ht₁_eq] at hc3

/-- Third-order extremal Carathéodory rational function on `ℂ` with parameters
`τ₁, τ₂, τ₃ : ℂ`. -/
noncomputable def caratheodoryExtremalThree (τ₁ τ₂ τ₃ z : ℂ) : ℂ :=
  (1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ + τ₁) * z +
      (starRingEnd ℂ τ₁ * τ₃ + τ₁ * starRingEnd ℂ τ₂ * τ₃ + τ₂) * z ^ 2 + τ₃ * z ^ 3) /
    (1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ - τ₁) * z +
      (starRingEnd ℂ τ₁ * τ₃ - τ₁ * starRingEnd ℂ τ₂ * τ₃ - τ₂) * z ^ 2 - τ₃ * z ^ 3)

/-- Definitional formula for `caratheodoryExtremalThree τ₁ τ₂ τ₃` as a function `ℂ → ℂ`. -/
theorem caratheodoryExtremalThree_def (τ₁ τ₂ τ₃ : ℂ) :
    caratheodoryExtremalThree τ₁ τ₂ τ₃ = fun z ↦
      (1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ + τ₁) * z +
          (starRingEnd ℂ τ₁ * τ₃ + τ₁ * starRingEnd ℂ τ₂ * τ₃ + τ₂) * z ^ 2 + τ₃ * z ^ 3) /
        (1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ - τ₁) * z +
          (starRingEnd ℂ τ₁ * τ₃ - τ₁ * starRingEnd ℂ τ₂ * τ₃ - τ₂) * z ^ 2 - τ₃ * z ^ 3) := by
  ext z
  rw [caratheodoryExtremalThree]

/-- Pointwise evaluation formula for `caratheodoryExtremalThree`. -/
@[simp, grind =]
theorem caratheodoryExtremalThree_apply (τ₁ τ₂ τ₃ z : ℂ) :
    caratheodoryExtremalThree τ₁ τ₂ τ₃ z =
      (1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ + τ₁) * z +
          (starRingEnd ℂ τ₁ * τ₃ + τ₁ * starRingEnd ℂ τ₂ * τ₃ + τ₂) * z ^ 2 + τ₃ * z ^ 3) /
        (1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ - τ₁) * z +
          (starRingEnd ℂ τ₁ * τ₃ - τ₁ * starRingEnd ℂ τ₂ * τ₃ - τ₂) * z ^ 2 - τ₃ * z ^ 3) := by
  rw [caratheodoryExtremalThree]

/-- Every third-order extremal Carathéodory function evaluates to `1` at `0`. -/
theorem caratheodoryExtremalThree_zero (τ₁ τ₂ τ₃ : ℂ) :
    caratheodoryExtremalThree τ₁ τ₂ τ₃ 0 = 1 := by
  simp

private lemma one_add_div_one_sub_eq_caratheodoryExtremalThree {τ₁ τ₂ τ₃ z : ℂ}
    (hD2 : 1 + starRingEnd ℂ τ₂ * τ₃ * z ≠ 0)
    (hD1 : 1 + starRingEnd ℂ τ₁ * (z * ((τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z))) ≠ 0) :
    let g := z * ((τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z))
    let w := z * ((τ₁ + g) / (1 + starRingEnd ℂ τ₁ * g))
    (1 + w) / (1 - w) = caratheodoryExtremalThree τ₁ τ₂ τ₃ z := by
  intro g w
  rw [caratheodoryExtremalThree_apply]
  let D₂ : ℂ := 1 + starRingEnd ℂ τ₂ * τ₃ * z
  let Nψ : ℂ := τ₁ + (τ₁ * starRingEnd ℂ τ₂ * τ₃ + τ₂) * z + τ₃ * z ^ 2
  let Dψ : ℂ := 1 + (starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂) * z +
    starRingEnd ℂ τ₁ * τ₃ * z ^ 2
  have hg_mul : g * D₂ = z * (τ₂ + τ₃ * z) := by
    dsimp only [g, D₂]
    rw [mul_assoc, div_mul_cancel₀ _ hD2]
  have hDψ_eq : (1 + starRingEnd ℂ τ₁ * g) * D₂ = Dψ := by
    dsimp only [Dψ]
    linear_combination starRingEnd ℂ τ₁ * hg_mul
  have hNψ_eq : (τ₁ + g) * D₂ = Nψ := by
    dsimp only [Nψ]
    linear_combination hg_mul
  have hDψ_ne : Dψ ≠ 0 := hDψ_eq ▸ mul_ne_zero hD1 hD2
  have hw_eq : w = z * Nψ / Dψ := by
    dsimp only [w]
    rw [← hNψ_eq, ← hDψ_eq, mul_div_assoc, mul_div_mul_right _ _ hD2]
  have h1 : 1 + w = (Dψ + z * Nψ) / Dψ := by
    rw [hw_eq, eq_div_iff hDψ_ne, add_mul, one_mul, div_mul_cancel₀ _ hDψ_ne]
  have h2 : 1 - w = (Dψ - z * Nψ) / Dψ := by
    rw [hw_eq, eq_div_iff hDψ_ne, sub_mul, one_mul, div_mul_cancel₀ _ hDψ_ne]
  rw [h1, h2, div_div_div_cancel_right₀ hDψ_ne]
  dsimp only [Dψ, Nψ]
  congr 1 <;> ring

/-- For every `τ₁, τ₂, τ₃ : ℂ` with `‖τ₁‖ < 1`, `‖τ₂‖ < 1`, and `‖τ₃‖ ≤ 1`,
`caratheodoryExtremalThree τ₁ τ₂ τ₃` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_caratheodoryExtremalThree {τ₁ τ₂ τ₃ : ℂ}
    (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ < 1) (hτ₃ : ‖τ₃‖ ≤ 1) :
    Complex.IsNormalizedCaratheodory (caratheodoryExtremalThree τ₁ τ₂ τ₃) := by
  let h : ℂ → ℂ := fun z ↦ (τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z)
  let g : ℂ → ℂ := fun z ↦ z * h z
  let ψ : ℂ → ℂ := fun z ↦ (τ₁ + g z) / (1 + starRingEnd ℂ τ₁ * g z)
  let ω : ℂ → ℂ := fun z ↦ z * ψ z
  have hneg₁ : ‖-τ₁‖ < 1 := by simpa using hτ₁
  have hneg₂ : ‖-τ₂‖ < 1 := by simpa using hτ₂
  have hlin_maps : MapsTo (fun z : ℂ ↦ τ₃ * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul]
    calc ‖τ₃‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hτ₃ (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hh_eq : h = (fun w : ℂ ↦ (w - (-τ₂)) / (1 - starRingEnd ℂ (-τ₂) * w)) ∘
      fun z : ℂ ↦ τ₃ * z := by
    ext z
    simp only [h, Function.comp_apply, sub_neg_eq_add, map_neg, neg_mul, add_comm τ₂ (τ₃ * z),
      mul_assoc]
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) := by
    rw [hh_eq]
    exact (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg₂).comp
      ((differentiableOn_const τ₃).mul differentiableOn_id) hlin_maps
  have hh_maps : MapsTo h (ball 0 1) (ball 0 1) := by
    rw [hh_eq]
    exact (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg₂).comp hlin_maps
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := differentiableOn_id.mul hh_diff
  have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, show g z = z * h z from rfl, norm_mul]
    have hhz : ‖h z‖ < 1 := mem_ball_zero_iff.mp (hh_maps hz)
    have hzz : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    calc ‖z‖ * ‖h z‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hhz.le (norm_nonneg z)
      _ < 1 := by simpa using hzz
  have hψ_eq : ψ = (fun w : ℂ ↦ (w - (-τ₁)) / (1 - starRingEnd ℂ (-τ₁) * w)) ∘ g := by
    ext z
    simp only [ψ, Function.comp_apply, sub_neg_eq_add, map_neg, neg_mul, add_comm τ₁ (g z)]
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := by
    rw [hψ_eq]
    exact (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg₁).comp
      hg_diff hg_maps
  have hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1) := by
    rw [hψ_eq]
    exact (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg₁).comp hg_maps
  refine Complex.isNormalizedCaratheodory_iff_exists_schwarz.mpr
    ⟨ω, differentiableOn_id.mul hψ_diff, by simp [ω], fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [show ω z = z * ψ z from rfl, norm_mul]
    have hlt : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
    calc ‖z‖ * ‖ψ z‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hlt.le (norm_nonneg z)
      _ = ‖z‖ := mul_one _
  · have hD2 : 1 + starRingEnd ℂ τ₂ * τ₃ * z ≠ 0 := by
      have hprod : ‖starRingEnd ℂ τ₂ * τ₃ * z‖ < 1 := by
        rw [norm_mul, norm_mul, Complex.norm_conj]
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have h23 : ‖τ₂‖ * ‖τ₃‖ < 1 :=
          (mul_le_mul_of_nonneg_left hτ₃ (norm_nonneg τ₂)).trans_lt (by simpa using hτ₂)
        exact (mul_le_mul_of_nonneg_left hz1.le
          (mul_nonneg (norm_nonneg τ₂) (norm_nonneg τ₃))).trans_lt (by simpa using h23)
      intro h0
      have heq : -(starRingEnd ℂ τ₂ * τ₃ * z) = 1 := by linear_combination -h0
      have hnorm : ‖starRingEnd ℂ τ₂ * τ₃ * z‖ = 1 := by
        simpa [norm_neg] using congrArg norm heq
      linarith
    have hD1 : 1 + starRingEnd ℂ τ₁ * g z ≠ 0 := by
      have hprod : ‖starRingEnd ℂ τ₁ * g z‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        have hgz : ‖g z‖ < 1 := mem_ball_zero_iff.mp (hg_maps hz)
        exact (mul_le_mul_of_nonneg_left hgz.le (norm_nonneg τ₁)).trans_lt (by simpa using hτ₁)
      intro h0
      have heq : -(starRingEnd ℂ τ₁ * g z) = 1 := by linear_combination -h0
      have hnorm : ‖starRingEnd ℂ τ₁ * g z‖ = 1 := by
        simpa [norm_neg] using congrArg norm heq
      linarith
    exact (one_add_div_one_sub_eq_caratheodoryExtremalThree hD2 hD1).symm

private lemma taylorCoeffZero_caratheodoryExtremalThree_one_to_three (τ₁ τ₂ τ₃ : ℂ) :
    let p := caratheodoryExtremalThree τ₁ τ₂ τ₃
    deriv p 0 = 2 * τ₁ ∧
      iteratedDeriv 2 p 0 / 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ ∧
      iteratedDeriv 3 p 0 / 6 =
        2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
          2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
          2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
  intro p
  let a₁ : ℂ := starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ + τ₁
  let a₂ : ℂ := starRingEnd ℂ τ₁ * τ₃ + τ₁ * starRingEnd ℂ τ₂ * τ₃ + τ₂
  let b₁ : ℂ := starRingEnd ℂ τ₂ * τ₃ + starRingEnd ℂ τ₁ * τ₂ - τ₁
  let b₂ : ℂ := starRingEnd ℂ τ₁ * τ₃ - τ₁ * starRingEnd ℂ τ₂ * τ₃ - τ₂
  let N : ℂ → ℂ := fun z ↦ 1 + a₁ * z + a₂ * z ^ 2 + τ₃ * z ^ 3
  let D : ℂ → ℂ := fun z ↦ 1 + b₁ * z + b₂ * z ^ 2 + (-τ₃) * z ^ 3
  have hN_an : AnalyticAt ℂ N 0 :=
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add
      (analyticAt_const.mul (analyticAt_id.pow 2))).add
      (analyticAt_const.mul (analyticAt_id.pow 3))
  have hD_an : AnalyticAt ℂ D 0 :=
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).add
      (analyticAt_const.mul (analyticAt_id.pow 2))).add
      (analyticAt_const.mul (analyticAt_id.pow 3))
  have hD0 : D 0 = 1 := by simp [D]
  have hp_eq : p = fun z ↦ N z / D z := funext fun z ↦ by
    simp only [p, N, D, a₁, a₂, b₁, b₂, caratheodoryExtremalThree_apply, neg_mul, sub_eq_add_neg]
  have hp_an : AnalyticAt ℂ p 0 := by
    rw [hp_eq]
    exact hN_an.div hD_an (by simp [hD0])
  have hrel : (fun z ↦ p z * D z) =ᶠ[𝓝 (0 : ℂ)] N := by
    filter_upwards [hD_an.continuousAt.eventually_ne (by rw [hD0]; exact one_ne_zero)] with z hz
    rw [hp_eq, div_mul_cancel₀ _ hz]
  obtain ⟨hN0, hN1, hN2, hN3⟩ := taylorCoeffZero_cubic 1 a₁ a₂ τ₃
  obtain ⟨hD_c0, hD_c1, hD_c2, hD_c3⟩ := taylorCoeffZero_cubic 1 b₁ b₂ (-τ₃)
  have hp0 : taylorCoeffZero p 0 = 1 := by simp [p]
  have hm1 := taylorCoeffZero_congr_nhds hrel 1
  rw [taylorCoeffZero_mul hp_an.contDiffAt hD_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_one] at hm1
  dsimp only [N, D] at hm1
  simp only [Nat.sub_zero, Nat.sub_self, hp0, hD_c0, hD_c1, hN1] at hm1
  have hc1 : taylorCoeffZero p 1 = 2 * τ₁ := by
    dsimp only [a₁, b₁] at hm1
    linear_combination hm1
  have hconj1 : starRingEnd ℂ τ₁ * τ₁ = ((‖τ₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hconj2 : starRingEnd ℂ τ₂ * τ₂ = ((‖τ₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have h1t1 : ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) = 1 - starRingEnd ℂ τ₁ * τ₁ := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, hconj1]
  have h1t2 : ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) = 1 - starRingEnd ℂ τ₂ * τ₂ := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, hconj2]
  have hm2 := taylorCoeffZero_congr_nhds hrel 2
  rw [taylorCoeffZero_mul hp_an.contDiffAt hD_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hm2
  dsimp only [N, D] at hm2
  simp only [Nat.sub_zero, show 2 - 1 = 1 by rfl, Nat.sub_self, hp0, hc1, hD_c0, hD_c1, hD_c2,
    hN2] at hm2
  have hc2 : taylorCoeffZero p 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ := by
    rw [h1t1]
    dsimp only [a₂, b₁, b₂] at hm2
    linear_combination hm2
  have hm3 := taylorCoeffZero_congr_nhds hrel 3
  rw [taylorCoeffZero_mul hp_an.contDiffAt hD_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hm3
  dsimp only [N, D] at hm3
  simp only [Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, hp0, hc1,
    hc2, hD_c0, hD_c1, hD_c2, hD_c3, hN3] at hm3
  have hc3 : taylorCoeffZero p 3 =
      2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
    rw [h1t1] at hm3
    rw [h1t1, h1t2]
    dsimp only [b₁, b₂] at hm3
    linear_combination hm3
  exact ⟨by rwa [taylorCoeffZero_one] at hc1, by rwa [taylorCoeffZero_two] at hc2,
    by rwa [taylorCoeffZero_three] at hc3⟩

/-- First Taylor coefficient of `caratheodoryExtremalThree τ₁ τ₂ τ₃` at `0`. -/
theorem deriv_caratheodoryExtremalThree_zero (τ₁ τ₂ τ₃ : ℂ) :
    deriv (caratheodoryExtremalThree τ₁ τ₂ τ₃) 0 = 2 * τ₁ :=
  (taylorCoeffZero_caratheodoryExtremalThree_one_to_three τ₁ τ₂ τ₃).1

/-- Second Taylor coefficient of `caratheodoryExtremalThree τ₁ τ₂ τ₃` at `0`. -/
theorem iteratedDeriv_two_caratheodoryExtremalThree_zero_div_two (τ₁ τ₂ τ₃ : ℂ) :
    iteratedDeriv 2 (caratheodoryExtremalThree τ₁ τ₂ τ₃) 0 / 2 =
      2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ :=
  (taylorCoeffZero_caratheodoryExtremalThree_one_to_three τ₁ τ₂ τ₃).2.1

/-- Third Taylor coefficient of `caratheodoryExtremalThree τ₁ τ₂ τ₃` at `0`. -/
theorem iteratedDeriv_three_caratheodoryExtremalThree_zero_div_six (τ₁ τ₂ τ₃ : ℂ) :
    iteratedDeriv 3 (caratheodoryExtremalThree τ₁ τ₂ τ₃) 0 / 6 =
      2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ :=
  (taylorCoeffZero_caratheodoryExtremalThree_one_to_three τ₁ τ₂ τ₃).2.2

private lemma cayleySchwarzMap_taylorCoeffZero_one_to_three {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    let ω := Complex.cayleySchwarzMap p
    Complex.IsSchwarzMap ω ∧
      taylorCoeffZero p 1 = 2 * taylorCoeffZero ω 1 ∧
      taylorCoeffZero p 2 = 2 * taylorCoeffZero ω 1 ^ 2 + 2 * taylorCoeffZero ω 2 ∧
      taylorCoeffZero p 3 =
        2 * (taylorCoeffZero ω 3 + 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
          taylorCoeffZero ω 1 ^ 3) := by
  intro ω
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hω : Complex.IsSchwarzMap ω := Complex.isSchwarzMap_iff.mpr
    ⟨hω_diff,
      fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)), hω0⟩
  have hp_an : AnalyticAt ℂ p 0 :=
    (Complex.isCaratheodoryOnDisc_iff.mp
      (Complex.isNormalizedCaratheodory_iff.mp hp).1).1.analyticAt (isOpen_ball.mem_nhds h0)
  have hω_an : AnalyticAt ℂ ω 0 := hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hrel : (fun z ↦ p z * (1 - ω z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h1ω : 1 - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    rw [hp_eq z hz, div_mul_cancel₀ _ h1ω]
  have h1ω_an : AnalyticAt ℂ (fun z ↦ 1 - ω z) 0 := analyticAt_const.sub hω_an
  have hp0 : taylorCoeffZero p 0 = 1 := by simp [(Complex.isNormalizedCaratheodory_iff.mp hp).2]
  have h1ω0 : taylorCoeffZero (fun z ↦ 1 - ω z) 0 = 1 := by simp [show ω 0 = 0 from hω0]
  have h1ω_c : ∀ k ≥ 1, taylorCoeffZero (fun z ↦ 1 - ω z) k = -taylorCoeffZero ω k := fun k hk ↦ by
    cases k with
    | zero => omega
    | succ m =>
      rw [taylorCoeffZero_def, show (fun z ↦ 1 - ω z) = (fun _ ↦ (1 : ℂ)) - ω from rfl,
        iteratedDeriv_sub analyticAt_const.contDiffAt hω_an.contDiffAt, iteratedDeriv_const]
      simp [taylorCoeffZero_def, neg_div]
  have h1p_c : ∀ k ≥ 1, taylorCoeffZero (fun z ↦ 1 + ω z) k = taylorCoeffZero ω k := fun k hk ↦ by
    cases k with
    | zero => omega
    | succ m =>
      rw [taylorCoeffZero_def, show (fun z ↦ 1 + ω z) = (fun _ ↦ (1 : ℂ)) + ω from rfl,
        iteratedDeriv_add analyticAt_const.contDiffAt hω_an.contDiffAt, iteratedDeriv_const]
      simp [taylorCoeffZero_def]
  have hm1 := taylorCoeffZero_congr_nhds hrel 1
  rw [taylorCoeffZero_mul hp_an.contDiffAt h1ω_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_one] at hm1
  simp only [Nat.sub_zero, Nat.sub_self, hp0, h1ω0, h1ω_c 1 le_rfl, h1p_c 1 le_rfl] at hm1
  have hc1 : taylorCoeffZero p 1 = 2 * taylorCoeffZero ω 1 := by linear_combination hm1
  have hm2 := taylorCoeffZero_congr_nhds hrel 2
  rw [taylorCoeffZero_mul hp_an.contDiffAt h1ω_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hm2
  simp only [Nat.sub_zero, show 2 - 1 = 1 by rfl, Nat.sub_self, hp0, hc1, h1ω0,
    h1ω_c 1 le_rfl, h1ω_c 2 (by decide), h1p_c 2 (by decide)] at hm2
  have hc2 : taylorCoeffZero p 2 = 2 * taylorCoeffZero ω 1 ^ 2 + 2 * taylorCoeffZero ω 2 := by
    linear_combination hm2
  have hm3 := taylorCoeffZero_congr_nhds hrel 3
  rw [taylorCoeffZero_mul hp_an.contDiffAt h1ω_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hm3
  simp only [Nat.sub_zero, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, Nat.sub_self, hp0, hc1,
    hc2, h1ω0, h1ω_c 1 le_rfl, h1ω_c 2 (by decide), h1ω_c 3 (by decide), h1p_c 3 (by decide)]
    at hm3
  have hc3 : taylorCoeffZero p 3 =
      2 * (taylorCoeffZero ω 3 + 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
        taylorCoeffZero ω 1 ^ 3) := by
    linear_combination hm3
  exact ⟨hω, hc1, hc2, hc3⟩

private lemma isSchwarzMap_moebius_step {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω)
    {t : ℂ} (ht_eq : deriv ω 0 = t) (ht_lt : ‖t‖ < 1) :
    let ψ := dslope ω 0
    let g : ℂ → ℂ := fun z ↦ (ψ z - t) / (1 - starRingEnd ℂ t * ψ z)
    MapsTo ψ (ball 0 1) (ball 0 1) ∧ Complex.IsSchwarzMap g ∧
      taylorCoeffZero ω 2 = ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * taylorCoeffZero g 1 ∧
      taylorCoeffZero ω 3 =
        ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * taylorCoeffZero g 2 -
          ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ t * taylorCoeffZero g 1 ^ 2 := by
  intro ψ g
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
  have hψ0 : ψ 0 = t := by rw [show ψ 0 = deriv ω 0 from dslope_same ω 0, ht_eq]
  have hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
    have hismax : IsMaxOn (norm ∘ ψ) (ball 0 1) z := fun w hw ↦ by
      simp only [Function.comp_apply, hmax]
      exact hω.norm_dslope_le_one hw
    have hconst : EqOn ψ (Function.const ℂ (ψ z)) (ball 0 1) :=
      Complex.eq_const_of_exists_max hψ_diff hz hismax
    have h0norm : ‖t‖ = 1 := by rw [← hψ0, hconst h0]; exact hmax
    linarith
  have hg : Complex.IsSchwarzMap g := Complex.isSchwarzMap_iff.mpr
    ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ht_lt).comp hψ_diff hψ_maps,
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ht_lt).comp hψ_maps, by
        dsimp only [g]
        rw [hψ0]
        simp⟩
  let c : ℂ := starRingEnd ℂ t
  have hω_an : AnalyticAt ℂ ω 0 := hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hψ_an : AnalyticAt ℂ ψ 0 := hψ_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hg_an : AnalyticAt ℂ g 0 := hg.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have h1cg_an : AnalyticAt ℂ (fun z ↦ 1 + c * g z) 0 :=
    analyticAt_const.add (analyticAt_const.mul hg_an)
  have hbilin : (fun z ↦ ψ z * (1 + c * g z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ t + g z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hψz_lt : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
    have hcψ_lt : ‖c * ψ z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul_of_nonneg_left hψz_lt.le (norm_nonneg t)).trans_lt (by simpa using ht_lt)
    have hden_ne : 1 - c * ψ z ≠ 0 := by
      intro hzero
      have heq : c * ψ z = 1 := by linear_combination -hzero
      have hn : ‖c * ψ z‖ = 1 := by simpa using congrArg norm heq
      linarith
    have hmul : g z * (1 - c * ψ z) = ψ z - t := div_mul_cancel₀ (ψ z - t) hden_ne
    linear_combination -hmul
  have hψ_shift : ∀ k : ℕ, taylorCoeffZero ψ k = taylorCoeffZero ω (k + 1) :=
    taylorCoeffZero_dslope_zero hω_an hω.map_zero
  have h1cg0 : taylorCoeffZero (fun z ↦ 1 + c * g z) 0 = 1 := by simp [hg.map_zero]
  have h1cg_c : ∀ k ≥ 1, taylorCoeffZero (fun z ↦ 1 + c * g z) k = c * taylorCoeffZero g k :=
    fun k hk ↦ by
      cases k with
      | zero => omega
      | succ m =>
        have h1_an : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) 0 := analyticAt_const
        have hcg_an : AnalyticAt ℂ (fun z ↦ c * g z) 0 := analyticAt_const.mul hg_an
        rw [taylorCoeffZero_def, show (fun z ↦ 1 + c * g z) = (fun _ ↦ (1 : ℂ)) + fun z ↦ c * g z
            from rfl,
          iteratedDeriv_add h1_an.contDiffAt hcg_an.contDiffAt, iteratedDeriv_const,
          iteratedDeriv_const_mul_field]
        simp [taylorCoeffZero_def, mul_div_assoc]
  have htg_c : ∀ k ≥ 1, taylorCoeffZero (fun z ↦ t + g z) k = taylorCoeffZero g k := fun k hk ↦ by
    cases k with
    | zero => omega
    | succ m =>
      rw [taylorCoeffZero_def, show (fun z ↦ t + g z) = (fun _ ↦ t) + g from rfl,
        iteratedDeriv_add analyticAt_const.contDiffAt hg_an.contDiffAt, iteratedDeriv_const]
      simp [taylorCoeffZero_def]
  have h1t : 1 - c * t = ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [c]
    rw [Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hm1 := taylorCoeffZero_congr_nhds hbilin 1
  rw [taylorCoeffZero_mul hψ_an.contDiffAt h1cg_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_one] at hm1
  simp only [Nat.sub_zero, Nat.sub_self, taylorCoeffZero_zero, hψ0, h1cg0, h1cg_c 1 le_rfl,
    htg_c 1 le_rfl, hψ_shift 1] at hm1
  have hw2 : taylorCoeffZero ω 2 = ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * taylorCoeffZero g 1 := by
    rw [← h1t]
    linear_combination hm1
  have hm2 := taylorCoeffZero_congr_nhds hbilin 2
  rw [taylorCoeffZero_mul hψ_an.contDiffAt h1cg_an.contDiffAt, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hm2
  simp only [Nat.sub_zero, show 2 - 1 = 1 by rfl, Nat.sub_self, taylorCoeffZero_zero, hψ0, h1cg0,
    h1cg_c 1 le_rfl, h1cg_c 2 (by decide), htg_c 2 (by decide),
    hψ_shift 1, hψ_shift 2, hw2] at hm2
  have hw3 : taylorCoeffZero ω 3 =
      ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * taylorCoeffZero g 2 -
        ((1 - ‖t‖ ^ 2 : ℝ) : ℂ) * c * taylorCoeffZero g 1 ^ 2 := by
    rw [← h1t] at hm2 ⊢
    linear_combination hm2
  exact ⟨hψ_maps, hg, hw2, hw3⟩

private lemma isSchwarzMap_eqOn_mul_of_norm_deriv_eq_one {ω : ℂ → ℂ}
    (hω : Complex.IsSchwarzMap ω) {u : ℂ} (hu_eq : deriv ω 0 = u) (hu_norm : ‖u‖ = 1) :
    EqOn ω (fun z ↦ u * z) (ball 0 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ (dslope ω 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hω.differentiableOn
  have hismax : IsMaxOn (norm ∘ dslope ω 0) (ball 0 1) 0 := fun z hz ↦ by
    simp only [Function.comp_apply, dslope_same, hu_eq, hu_norm]
    exact hω.norm_dslope_le_one hz
  have hconst : EqOn (dslope ω 0) (Function.const ℂ u) (ball 0 1) := by
    simpa [dslope_same, hu_eq] using Complex.eq_const_of_exists_max hψ_diff h0 hismax
  intro z hz
  have hmul := sub_smul_dslope ω 0 z
  rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero, hconst hz, Function.const_apply] at hmul
  exact hmul.symm.trans (mul_comm z u)

/-- **Third-order extremal uniqueness for $\mathcal{P}$.** Any normalized Carathéodory
function `p` matching the first three Taylor coefficients of `caratheodoryExtremalThree τ₁ τ₂ τ₃`
for `‖τ₁‖ < 1`, `‖τ₂‖ < 1`, and `‖τ₃‖ = 1` agrees with `caratheodoryExtremalThree τ₁ τ₂ τ₃` on
`Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_caratheodoryExtremalThree_of_coeff {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {τ₁ τ₂ τ₃ : ℂ}
    (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ < 1) (hτ₃ : ‖τ₃‖ = 1)
    (hp₁ : deriv p 0 = 2 * τ₁)
    (hp₂ : iteratedDeriv 2 p 0 / 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂)
    (hp₃ : iteratedDeriv 3 p 0 / 6 =
      2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
        2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) :
    EqOn p (caratheodoryExtremalThree τ₁ τ₂ τ₃) (ball 0 1) := by
  obtain ⟨hω, hc1, hc2, hc3⟩ := cayleySchwarzMap_taylorCoeffZero_one_to_three hp
  set ω : ℂ → ℂ := Complex.cayleySchwarzMap p
  have hw1 : taylorCoeffZero ω 1 = τ₁ := by
    rw [taylorCoeffZero_one] at hc1
    linear_combination -(hp₁.symm.trans hc1) / 2
  have hdω : deriv ω 0 = τ₁ := by rwa [taylorCoeffZero_one] at hw1
  have h1t1_ne : ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg τ₁])
  have h1t2_ne : ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by nlinarith [norm_nonneg τ₂])
  have hw2 : taylorCoeffZero ω 2 = ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ := by
    rw [taylorCoeffZero_two] at hc2
    have h := hp₂.symm.trans hc2
    rw [hw1] at h
    linear_combination -h / 2
  have hw3 : taylorCoeffZero ω 3 =
      -((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
        ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
    rw [taylorCoeffZero_three] at hc3
    have h := hp₃.symm.trans hc3
    rw [hw1, hw2] at h
    linear_combination -h / 2
  obtain ⟨hψ_maps, hg, hg_w2, hg_w3⟩ := isSchwarzMap_moebius_step hω hdω hτ₁
  let g : ℂ → ℂ := fun z ↦ (dslope ω 0 z - τ₁) / (1 - starRingEnd ℂ τ₁ * dslope ω 0 z)
  have hg1 : taylorCoeffZero g 1 = τ₂ := by
    have h : ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * taylorCoeffZero g 1 = ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ :=
      hg_w2.symm.trans hw2
    exact mul_left_cancel₀ h1t1_ne h
  have hdg : deriv g 0 = τ₂ := by rwa [taylorCoeffZero_one] at hg1
  have hg2 : taylorCoeffZero g 2 = ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ := by
    have h : ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * taylorCoeffZero g 2 =
        ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * (((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃) := by
      have heq := hg_w3.symm.trans hw3
      rw [hg1] at heq
      linear_combination heq
    exact mul_left_cancel₀ h1t1_ne h
  obtain ⟨hφ_maps, hq, hq_g2, _⟩ := isSchwarzMap_moebius_step hg hdg hτ₂
  let q : ℂ → ℂ := fun z ↦ (dslope g 0 z - τ₂) / (1 - starRingEnd ℂ τ₂ * dslope g 0 z)
  have hq1 : taylorCoeffZero q 1 = τ₃ := by
    have h : ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * taylorCoeffZero q 1 = ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ :=
      hq_g2.symm.trans hg2
    exact mul_left_cancel₀ h1t2_ne h
  have hdq : deriv q 0 = τ₃ := by rwa [taylorCoeffZero_one] at hq1
  have hq_eq : EqOn q (fun z ↦ τ₃ * z) (ball 0 1) :=
    isSchwarzMap_eqOn_mul_of_norm_deriv_eq_one hq hdq hτ₃
  have hp_rep := hp.cayleySchwarzMap_spec.2.2.2
  have hg0 : g 0 = 0 := hg.map_zero
  intro z hz
  have hinv2 := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hτ₂ (hφ_maps hz)
  have hφ_z : dslope g 0 z = (τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z) := by
    have hqz : (dslope g 0 z - τ₂) / (1 - starRingEnd ℂ τ₂ * dslope g 0 z) = τ₃ * z := hq_eq hz
    dsimp only at hinv2
    rw [hqz] at hinv2
    simpa only [sub_neg_eq_add, map_neg, neg_mul, add_comm (τ₃ * z) τ₂, mul_assoc] using
      hinv2.symm
  have hgz : g z = z * ((τ₂ + τ₃ * z) / (1 + starRingEnd ℂ τ₂ * τ₃ * z)) := by
    have h := sub_smul_dslope g 0 z
    rw [sub_zero, smul_eq_mul, hg0, sub_zero, hφ_z] at h
    exact h.symm
  have hinv1 := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hτ₁ (hψ_maps hz)
  have hψ_z : dslope ω 0 z = (τ₁ + g z) / (1 + starRingEnd ℂ τ₁ * g z) := by
    have hgz' : (dslope ω 0 z - τ₁) / (1 - starRingEnd ℂ τ₁ * dslope ω 0 z) = g z := rfl
    dsimp only at hinv1
    rw [hgz'] at hinv1
    simpa only [sub_neg_eq_add, map_neg, neg_mul, add_comm (g z) τ₁] using hinv1.symm
  have hωz : ω z = z * ((τ₁ + g z) / (1 + starRingEnd ℂ τ₁ * g z)) := by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero, hψ_z] at h
    exact h.symm
  have hD2 : 1 + starRingEnd ℂ τ₂ * τ₃ * z ≠ 0 := by
    have hprod : ‖starRingEnd ℂ τ₂ * τ₃ * z‖ < 1 := by
      rw [norm_mul, norm_mul, Complex.norm_conj, hτ₃, mul_one]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      exact (mul_le_mul_of_nonneg_left hz1.le (norm_nonneg τ₂)).trans_lt (by simpa using hτ₂)
    intro hzero
    have heq : -(starRingEnd ℂ τ₂ * τ₃ * z) = 1 := by linear_combination -hzero
    have hnorm : ‖starRingEnd ℂ τ₂ * τ₃ * z‖ = 1 := by simpa [norm_neg] using congrArg norm heq
    linarith
  have hD1 : 1 + starRingEnd ℂ τ₁ * g z ≠ 0 := by
    have hprod : ‖starRingEnd ℂ τ₁ * g z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      have hgz1 : ‖g z‖ < 1 := mem_ball_zero_iff.mp (hg.mapsTo hz)
      exact (mul_le_mul_of_nonneg_left hgz1.le (norm_nonneg τ₁)).trans_lt (by simpa using hτ₁)
    intro hzero
    have heq : -(starRingEnd ℂ τ₁ * g z) = 1 := by linear_combination -hzero
    have hnorm : ‖starRingEnd ℂ τ₁ * g z‖ = 1 := by simpa [norm_neg] using congrArg norm heq
    linarith
  rw [hp_rep z hz, show Complex.cayleySchwarzMap p z = ω z from rfl, hωz, hgz]
  exact one_add_div_one_sub_eq_caratheodoryExtremalThree hD2 (by rwa [← hgz])

/-- First-order extremal existence and uniqueness on $\mathcal{P}$ for `‖τ₁‖ = 1`. -/
theorem isNormalizedCaratheodory_and_eqOn_caratheodoryExtremalOne {τ₁ : ℂ} (hτ₁ : ‖τ₁‖ = 1) :
    Complex.IsNormalizedCaratheodory (Complex.caratheodoryExtremalOne τ₁) ∧
      deriv (Complex.caratheodoryExtremalOne τ₁) 0 = 2 * τ₁ ∧
      ∀ {p : ℂ → ℂ}, Complex.IsNormalizedCaratheodory p → deriv p 0 = 2 * τ₁ →
        EqOn p (Complex.caratheodoryExtremalOne τ₁) (ball 0 1) :=
  ⟨Complex.isNormalizedCaratheodory_caratheodoryExtremalOne hτ₁.le,
    Complex.deriv_caratheodoryExtremalOne_zero τ₁,
    fun hp hp₁ ↦ hp.eqOn_caratheodoryExtremalOne_of_deriv_zero hτ₁ hp₁⟩

/-- Second-order extremal existence and uniqueness on $\mathcal{P}$ for `‖τ₁‖ < 1` and
`‖τ₂‖ = 1`. -/
theorem isNormalizedCaratheodory_and_eqOn_caratheodoryExtremalTwo {τ₁ τ₂ : ℂ}
    (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ = 1) :
    Complex.IsNormalizedCaratheodory (Complex.caratheodoryExtremalTwo τ₁ τ₂) ∧
      deriv (Complex.caratheodoryExtremalTwo τ₁ τ₂) 0 = 2 * τ₁ ∧
      iteratedDeriv 2 (Complex.caratheodoryExtremalTwo τ₁ τ₂) 0 / 2 =
        2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ ∧
      ∀ {p : ℂ → ℂ}, Complex.IsNormalizedCaratheodory p →
        deriv p 0 = 2 * τ₁ →
        iteratedDeriv 2 p 0 / 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ →
        EqOn p (Complex.caratheodoryExtremalTwo τ₁ τ₂) (ball 0 1) :=
  ⟨Complex.isNormalizedCaratheodory_caratheodoryExtremalTwo hτ₁ hτ₂.le,
    Complex.deriv_caratheodoryExtremalTwo_zero τ₁ τ₂,
    Complex.iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two τ₁ τ₂,
    fun hp hp₁ hp₂ ↦ hp.eqOn_caratheodoryExtremalTwo_of_coeff hτ₁ hτ₂ hp₁ hp₂⟩

/-- Third-order extremal existence and uniqueness on $\mathcal{P}$ for `‖τ₁‖ < 1`, `‖τ₂‖ < 1`,
and `‖τ₃‖ = 1`. -/
theorem isNormalizedCaratheodory_and_eqOn_caratheodoryExtremalThree {τ₁ τ₂ τ₃ : ℂ}
    (hτ₁ : ‖τ₁‖ < 1) (hτ₂ : ‖τ₂‖ < 1) (hτ₃ : ‖τ₃‖ = 1) :
    Complex.IsNormalizedCaratheodory (caratheodoryExtremalThree τ₁ τ₂ τ₃) ∧
      deriv (caratheodoryExtremalThree τ₁ τ₂ τ₃) 0 = 2 * τ₁ ∧
      iteratedDeriv 2 (caratheodoryExtremalThree τ₁ τ₂ τ₃) 0 / 2 =
        2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ ∧
      iteratedDeriv 3 (caratheodoryExtremalThree τ₁ τ₂ τ₃) 0 / 6 =
        2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
          2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
          2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ ∧
      ∀ {p : ℂ → ℂ}, Complex.IsNormalizedCaratheodory p →
        deriv p 0 = 2 * τ₁ →
        iteratedDeriv 2 p 0 / 2 = 2 * τ₁ ^ 2 + 2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₂ →
        iteratedDeriv 3 p 0 / 6 =
          2 * τ₁ ^ 3 + 4 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * τ₁ * τ₂ -
            2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ τ₁ * τ₂ ^ 2 +
            2 * ((1 - ‖τ₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ) * τ₃ →
        EqOn p (caratheodoryExtremalThree τ₁ τ₂ τ₃) (ball 0 1) :=
  ⟨isNormalizedCaratheodory_caratheodoryExtremalThree hτ₁ hτ₂ hτ₃.le,
    deriv_caratheodoryExtremalThree_zero τ₁ τ₂ τ₃,
    iteratedDeriv_two_caratheodoryExtremalThree_zero_div_two τ₁ τ₂ τ₃,
    iteratedDeriv_three_caratheodoryExtremalThree_zero_div_six τ₁ τ₂ τ₃,
    fun hp hp₁ hp₂ hp₃ ↦ eqOn_caratheodoryExtremalThree_of_coeff hp hτ₁ hτ₂ hτ₃ hp₁ hp₂ hp₃⟩

end LiberaZlotkiewicz

/-! ### Sharp upper bound $|H_{2,1}(F_f/2)| \le 1/64$ on $\mathcal{S}^*_G$ -/

section SharpBound

/-- Carathéodory-coefficient expression for `logHankel21 f` when `f` has Taylor coefficients
matching a Carathéodory function `p` in the Gregory starlike parameterization. -/
theorem logHankel21_eq_caratheodoryCoeff {f p : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f)
    (ha₂ : taylorCoeffZero f 2 = taylorCoeffZero p 1 / 4)
    (ha₃ : taylorCoeffZero f 3 = (3 * taylorCoeffZero p 2 - taylorCoeffZero p 1 ^ 2) / 24)
    (ha₄ : taylorCoeffZero f 4 =
      (4 * taylorCoeffZero p 1 ^ 3 - 19 * taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        24 * taylorCoeffZero p 3) / 288) :
    logHankel21 f =
      (19 * taylorCoeffZero p 1 ^ 4 - 56 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
        144 * taylorCoeffZero p 2 ^ 2 +
        192 * taylorCoeffZero p 1 * taylorCoeffZero p 3) / 36864 := by
  rw [logHankel21_eq_taylorCoeffZero hf, ha₂, ha₃, ha₄]
  ring

/-- Libera–Złotkiewicz $(\tau_1, \tau_2, \tau_3)$ representation of `logHankel21 f` for
`f ∈ IsGregoryStarlike` with real nonnegative second Taylor coefficient `a₂`. -/
theorem logHankel21_eq_liberaZlotkiewicz_tau {f : ℂ → ℂ} (hf : IsGregoryStarlike f)
    (him : (taylorCoeffZero f 2).im = 0) (hre : 0 ≤ (taylorCoeffZero f 2).re) :
    ∃ (τ₁ : ℝ) (τ₂ τ₃ : ℂ), τ₁ ∈ Set.Icc (0 : ℝ) 1 ∧
      τ₂ ∈ Metric.closedBall (0 : ℂ) 1 ∧ τ₃ ∈ Metric.closedBall (0 : ℂ) 1 ∧
      logHankel21 f =
        (3 * (τ₁ : ℂ) ^ 4 - 4 * (τ₁ : ℂ) ^ 2 * τ₂ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) -
          12 * τ₂ ^ 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((3 + τ₁ ^ 2 : ℝ) : ℂ) +
          48 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)) / 2304 := by
  obtain ⟨p, hp, ha₂, ha₃, ha₄, _⟩ := hf.exists_isNormalizedCaratheodory_taylorCoeffZero
  have hc1_im : (deriv p 0).im = 0 := by
    have h : taylorCoeffZero p 1 = 4 * taylorCoeffZero f 2 := by linear_combination -4 * ha₂
    rw [← taylorCoeffZero_one, h]
    simp [him]
  have hc1_re : 0 ≤ (deriv p 0).re := by
    have h : taylorCoeffZero p 1 = 4 * taylorCoeffZero f 2 := by linear_combination -4 * ha₂
    rw [← taylorCoeffZero_one, h]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  obtain ⟨τ₁, τ₂, τ₃, hτ₁, hτ₂, hτ₃, hc1, hc2, hc3⟩ :=
    exists_liberaZlotkiewicz_tau_repr hp hc1_im hc1_re
  refine ⟨τ₁, τ₂, τ₃, hτ₁, hτ₂, hτ₃, ?_⟩
  rw [logHankel21_eq_caratheodoryCoeff hf.isNormalizedAnalytic ha₂ ha₃ ha₄,
    taylorCoeffZero_one, taylorCoeffZero_two, taylorCoeffZero_three, hc1, hc2, hc3]
  push_cast
  ring

private lemma branch_three_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hpoly : 0 < 17 * t ^ 4 + 44 * t ^ 2 - 12) :
    (12 - 8 * t ^ 2 - 3 * t ^ 4) / 1152 * Real.sqrt ((7 + 2 * t ^ 2) / (3 + t ^ 2)) ≤
      (-137 + 62 * Real.sqrt 43) / 20808 := by
  let s : ℝ := t ^ 2
  let s₀ : ℝ := (-22 + 4 * Real.sqrt 43) / 17
  have hs_pos : 0 < s := sq_pos_of_pos ht0
  have hs_lt1 : s < 1 := by
    dsimp only [s]
    have h := mul_lt_mul_of_pos_right ht1 ht0
    linarith [show t * t = t ^ 2 by ring]
  have hsqrt43_sq : Real.sqrt 43 ^ 2 = 43 := Real.sq_sqrt (by norm_num)
  have hsqrt43_gt : 22 < 4 * Real.sqrt 43 := by
    have hsq : (22 : ℝ) ^ 2 < (4 * Real.sqrt 43) ^ 2 := by
      rw [mul_pow, hsqrt43_sq]
      norm_num
    nlinarith [Real.sqrt_nonneg 43]
  have hs₀_pos : 0 < s₀ := by
    dsimp only [s₀]
    linarith
  have hfact : 17 * s ^ 2 + 44 * s - 12 =
      17 * (s - s₀) * (s + (22 + 4 * Real.sqrt 43) / 17) := by
    dsimp only [s₀]
    ring_nf
    rw [hsqrt43_sq]
    ring
  have hpoly_s : 0 < 17 * s ^ 2 + 44 * s - 12 := by
    dsimp only [s]
    linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring]
  have hpos_rhs : 0 < s + (22 + 4 * Real.sqrt 43) / 17 := by
    have := Real.sqrt_nonneg 43
    linarith
  have hs₀_lt_s : s₀ < s := by
    by_contra hle
    push Not at hle
    have hnp : 17 * (s - s₀) * (s + (22 + 4 * Real.sqrt 43) / 17) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos_rhs.le
    linarith
  have hpoly_nn : 0 ≤ 12 - 8 * s - 3 * s ^ 2 := by
    have h1 : 0 ≤ (1 - s) * (12 + 4 * s) := mul_nonneg (by linarith) (by linarith)
    linarith [show (1 - s) * (12 + 4 * s) = 12 - 8 * s - 4 * s ^ 2 by ring, sq_nonneg s]
  have hpoly_le : 12 - 8 * s - 3 * s ^ 2 ≤ 12 - 8 * s₀ - 3 * s₀ ^ 2 := by
    have hnn := mul_nonneg (show 0 ≤ s - s₀ by linarith) (show 0 ≤ 8 + 3 * (s + s₀) by linarith)
    linarith [show (12 - 8 * s₀ - 3 * s₀ ^ 2) - (12 - 8 * s - 3 * s ^ 2) =
      (s - s₀) * (8 + 3 * (s + s₀)) by ring]
  have hfrac_le : (7 + 2 * s) / (3 + s) ≤ (7 + 2 * s₀) / (3 + s₀) := by
    have hden1 : 0 < 3 + s := by linarith
    have hden0 : 0 < 3 + s₀ := by linarith
    have hdiff : (7 + 2 * s₀) / (3 + s₀) - (7 + 2 * s) / (3 + s) =
        (s - s₀) / ((3 + s₀) * (3 + s)) := by
      field_simp [hden0.ne', hden1.ne']
      ring
    have hnn : 0 ≤ (s - s₀) / ((3 + s₀) * (3 + s)) := div_nonneg (by linarith) (by positivity)
    linarith
  have hsqrt_le : Real.sqrt ((7 + 2 * s) / (3 + s)) ≤ Real.sqrt ((7 + 2 * s₀) / (3 + s₀)) :=
    Real.sqrt_le_sqrt hfrac_le
  have hpoly_s₀ : 12 - 8 * s₀ - 3 * s₀ ^ 2 = 16 * (184 - Real.sqrt 43) / 289 := by
    dsimp only [s₀]
    ring_nf
    rw [hsqrt43_sq]
    ring
  have hfrac_s₀ : (7 + 2 * s₀) / (3 + s₀) = ((Real.sqrt 43 - 2) / 3) ^ 2 := by
    have hden0 : 3 + s₀ ≠ 0 := by linarith
    rw [div_eq_iff hden0]
    dsimp only [s₀]
    ring_nf
    rw [show Real.sqrt 43 ^ 3 = Real.sqrt 43 ^ 2 * Real.sqrt 43 by ring, hsqrt43_sq]
    ring
  have hsqrt_s₀ : Real.sqrt ((7 + 2 * s₀) / (3 + s₀)) = (Real.sqrt 43 - 2) / 3 := by
    rw [hfrac_s₀, Real.sqrt_sq (by linarith)]
  have hprod_le : (12 - 8 * s - 3 * s ^ 2) * Real.sqrt ((7 + 2 * s) / (3 + s)) ≤
      (12 - 8 * s₀ - 3 * s₀ ^ 2) * Real.sqrt ((7 + 2 * s₀) / (3 + s₀)) :=
    mul_le_mul hpoly_le hsqrt_le (Real.sqrt_nonneg _) (hpoly_nn.trans hpoly_le)
  have heval : (12 - 8 * s₀ - 3 * s₀ ^ 2) * Real.sqrt ((7 + 2 * s₀) / (3 + s₀)) / 1152 =
      (-137 + 62 * Real.sqrt 43) / 20808 := by
    rw [hpoly_s₀, hsqrt_s₀]
    ring_nf
    rw [hsqrt43_sq]
    ring
  have hstep : (12 - 8 * t ^ 2 - 3 * t ^ 4) / 1152 * Real.sqrt ((7 + 2 * t ^ 2) / (3 + t ^ 2)) =
      (12 - 8 * s - 3 * s ^ 2) * Real.sqrt ((7 + 2 * s) / (3 + s)) / 1152 := by
    dsimp only [s]
    ring
  rw [hstep, ← heval]
  exact div_le_div_of_nonneg_right hprod_le (by norm_num)

private lemma case_three_bound {τ₁ : ℝ} (h0 : 0 < τ₁) (h1 : τ₁ < 1) {τ₂ : ℂ}
    (hτ₂ : τ₂ ∈ Metric.closedBall (0 : ℂ) 1) :
    (‖3 * (τ₁ : ℂ) ^ 4 - 4 * (τ₁ : ℂ) ^ 2 * τ₂ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) -
        12 * τ₂ ^ 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((3 + τ₁ ^ 2 : ℝ) : ℂ)‖ +
      48 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2)) / 2304 ≤ 1 / 64 := by
  have h1m : 0 < 1 - τ₁ ^ 2 := by
    have := mul_pos (show 0 < 1 - τ₁ by linarith) (show 0 < 1 + τ₁ by linarith)
    linarith [show (1 - τ₁) * (1 + τ₁) = 1 - τ₁ ^ 2 by ring]
  have h3p : 0 < 3 + τ₁ ^ 2 := by positivity
  let A : ℝ := τ₁ ^ 3 / (16 * (1 - τ₁ ^ 2))
  let B : ℝ := -(τ₁ / 12)
  let C : ℝ := -((3 + τ₁ ^ 2) / (4 * τ₁))
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hB_neg : B < 0 := by dsimp only [B]; linarith
  have hC_neg : C < 0 := by
    dsimp only [C]
    have hpos : 0 < (3 + τ₁ ^ 2) / (4 * τ₁) := by positivity
    linarith
  have hAC : A * C < 0 := mul_neg_of_pos_of_neg hA_pos hC_neg
  have hA_abs : |A| = τ₁ ^ 3 / (16 * (1 - τ₁ ^ 2)) := abs_of_pos hA_pos
  have hB_abs : |B| = τ₁ / 12 := by dsimp only [B]; rw [abs_neg, abs_of_pos (by positivity)]
  have hC_abs : |C| = (3 + τ₁ ^ 2) / (4 * τ₁) := by
    dsimp only [C]; rw [abs_neg, abs_of_pos (by positivity)]
  have hfactor : (‖3 * (τ₁ : ℂ) ^ 4 - 4 * (τ₁ : ℂ) ^ 2 * τ₂ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) -
        12 * τ₂ ^ 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((3 + τ₁ ^ 2 : ℝ) : ℂ)‖ +
      48 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2)) / 2304 =
      (τ₁ * (1 - τ₁ ^ 2) / 48) *
        (‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ + 1 - ‖τ₂‖ ^ 2) := by
    have hscale : (3 * (τ₁ : ℂ) ^ 4 - 4 * (τ₁ : ℂ) ^ 2 * τ₂ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) -
        12 * τ₂ ^ 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((3 + τ₁ ^ 2 : ℝ) : ℂ)) =
        ((48 * τ₁ * (1 - τ₁ ^ 2) : ℝ) : ℂ) * ((A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2) := by
      dsimp only [A, B, C]
      push_cast
      have ht_ne : (τ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
      have h1m_ne : (1 - (τ₁ : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast h1m.ne'
      field_simp [ht_ne, h1m_ne]
      ring
    rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  rw [hfactor]
  have hY_le : (τ₁ * (1 - τ₁ ^ 2) / 48) *
      (‖(A : ℂ) + (B : ℂ) * τ₂ + (C : ℂ) * τ₂ ^ 2‖ + 1 - ‖τ₂‖ ^ 2) ≤
      (τ₁ * (1 - τ₁ ^ 2) / 48) * choKimSugawaY A B C :=
    mul_le_mul_of_nonneg_left
      (norm_add_mul_add_mul_sq_add_one_sub_norm_sq_le_choKimSugawaY hτ₂) (by positivity)
  refine hY_le.trans ?_
  rw [choKimSugawaY_of_mul_neg hAC]
  have hC_gt_one : 1 < |C| := by
    rw [hC_abs, one_lt_div (by positivity)]
    have hpos := mul_pos (show 0 < 1 - τ₁ by linarith) (show 0 < 3 - τ₁ by linarith)
    linarith [show (1 - τ₁) * (3 - τ₁) = 3 + τ₁ ^ 2 - 4 * τ₁ by ring]
  have hnot1 : ¬(-4 * A * C * (C⁻¹ ^ 2 - 1) ≤ B ^ 2 ∧ |B| < 2 * (1 - |C|)) := by
    intro ⟨_, hB⟩
    linarith [abs_nonneg B]
  have hnot2 : ¬B ^ 2 < min (4 * (1 + |C|) ^ 2) (-4 * A * C * (C⁻¹ ^ 2 - 1)) := by
    intro hlt
    have hlt2 : B ^ 2 < -4 * A * C * (C⁻¹ ^ 2 - 1) := lt_of_lt_of_le hlt (min_le_right _ _)
    have hC2_gt : 1 < C ^ 2 := by
      rw [← sq_abs]
      have h := mul_lt_mul_of_pos_right hC_gt_one (by linarith : 0 < |C|)
      linarith [show |C| * |C| = |C| ^ 2 by ring]
    have hinv_neg : C⁻¹ ^ 2 - 1 < 0 := by
      rw [inv_pow]
      have : (C ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hC2_gt
      linarith
    have hprod_neg : -4 * A * C * (C⁻¹ ^ 2 - 1) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hinv_neg
    linarith [sq_nonneg B]
  have hnotR1 : ¬|C| * (|B| + 4 * |A|) ≤ |A * B| := by
    rw [abs_mul, hA_abs, hB_abs, hC_abs]
    have hdiff : (3 + τ₁ ^ 2) / (4 * τ₁) * (τ₁ / 12 + 4 * (τ₁ ^ 3 / (16 * (1 - τ₁ ^ 2)))) -
        τ₁ ^ 3 / (16 * (1 - τ₁ ^ 2)) * (τ₁ / 12) =
        (7 * τ₁ ^ 4 + 28 * τ₁ ^ 2 + 12) / (192 * (1 - τ₁ ^ 2)) := by
      field_simp [h0.ne', h1m.ne']
      ring
    have hpos : 0 < (7 * τ₁ ^ 4 + 28 * τ₁ ^ 2 + 12) / (192 * (1 - τ₁ ^ 2)) := by positivity
    linarith
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
    choKimSugawaR_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hnotR1)]
  split_ifs with hR2
  · rw [hA_abs, hB_abs, hC_abs]
    have hid : (τ₁ * (1 - τ₁ ^ 2) / 48) *
        (-(τ₁ ^ 3 / (16 * (1 - τ₁ ^ 2))) + τ₁ / 12 + (3 + τ₁ ^ 2) / (4 * τ₁)) =
        (36 - 20 * τ₁ ^ 2 - 19 * τ₁ ^ 4) / 2304 := by
      field_simp [h0.ne', h1m.ne']
      ring
    rw [hid]
    have hnn : 0 ≤ 20 * τ₁ ^ 2 + 19 * τ₁ ^ 4 := by positivity
    linarith
  · push Not at hR2
    have hpoly : 0 < 17 * τ₁ ^ 4 + 44 * τ₁ ^ 2 - 12 := by
      rw [abs_mul, hA_abs, hB_abs, hC_abs] at hR2
      have hdiff : τ₁ ^ 3 / (16 * (1 - τ₁ ^ 2)) * (τ₁ / 12) -
          (3 + τ₁ ^ 2) / (4 * τ₁) * (τ₁ / 12 - 4 * (τ₁ ^ 3 / (16 * (1 - τ₁ ^ 2)))) =
          (17 * τ₁ ^ 4 + 44 * τ₁ ^ 2 - 12) / (192 * (1 - τ₁ ^ 2)) := by
        field_simp [h0.ne', h1m.ne']
        ring
      have hdiv_pos : 0 < (17 * τ₁ ^ 4 + 44 * τ₁ ^ 2 - 12) / (192 * (1 - τ₁ ^ 2)) := by
        linarith
      exact (div_pos_iff_of_pos_right (by positivity)).mp hdiv_pos
    have hrad : 1 - B ^ 2 / (4 * A * C) = (2 / 3) ^ 2 * ((7 + 2 * τ₁ ^ 2) / (3 + τ₁ ^ 2)) := by
      dsimp only [A, B, C]
      field_simp [h0.ne', h1m.ne', h3p.ne']
      ring
    have hsqrt_rad : Real.sqrt (1 - B ^ 2 / (4 * A * C)) =
        (2 / 3) * Real.sqrt ((7 + 2 * τ₁ ^ 2) / (3 + τ₁ ^ 2)) := by
      rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hcoeff : (τ₁ * (1 - τ₁ ^ 2) / 48) * (|C| + |A|) * (2 / 3) =
        (12 - 8 * τ₁ ^ 2 - 3 * τ₁ ^ 4) / 1152 := by
      rw [hC_abs, hA_abs]
      field_simp [h0.ne', h1m.ne']
      ring
    have hrewrite :
        (τ₁ * (1 - τ₁ ^ 2) / 48) * ((|C| + |A|) * Real.sqrt (1 - B ^ 2 / (4 * A * C))) =
        (12 - 8 * τ₁ ^ 2 - 3 * τ₁ ^ 4) / 1152 * Real.sqrt ((7 + 2 * τ₁ ^ 2) / (3 + τ₁ ^ 2)) := by
      rw [hsqrt_rad, ← mul_assoc, ← mul_assoc, hcoeff]
    rw [hrewrite]
    refine (branch_three_bound h0 h1 hpoly).trans ?_
    have hsqrt43_le : 62 * Real.sqrt 43 ≤ 462 := by
      have hsq : (62 * Real.sqrt 43) ^ 2 ≤ (462 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact (sq_le_sq₀ (by positivity) (by norm_num)).mp hsq
    linarith

/-- **Sharp upper bound on the second logarithmic Hankel determinant for $\mathcal{S}^*_G$.**
Every function `f ∈ IsGregoryStarlike` satisfies `‖logHankel21 f‖ ≤ 1 / 64`. -/
theorem norm_logHankel21_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖logHankel21 f‖ ≤ 1 / 64 := by
  obtain ⟨θ, hfθ, him, hre⟩ := hf.exists_rotate_nonneg_taylorCoeffZero_two
  rw [← norm_logHankel21_rotateFun hf.isNormalizedAnalytic θ]
  obtain ⟨τ₁, τ₂, τ₃, hτ₁, hτ₂, hτ₃, hH⟩ := logHankel21_eq_liberaZlotkiewicz_tau hfθ him hre
  rw [hH]
  rcases hτ₁.2.eq_or_lt with h1 | h1
  · subst h1
    norm_num
  · rcases hτ₁.1.eq_or_lt with h0 | h0
    · rw [← h0]
      have hsimp : (3 * ((0 : ℝ) : ℂ) ^ 4 -
          4 * ((0 : ℝ) : ℂ) ^ 2 * τ₂ * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) -
          12 * τ₂ ^ 2 * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((3 + (0 : ℝ) ^ 2 : ℝ) : ℂ) +
          48 * ((0 : ℝ) : ℂ) * τ₃ * ((1 - (0 : ℝ) ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)) /
          2304 = -(τ₂ ^ 2) / 64 := by
        push_cast
        ring
      rw [hsimp, norm_div, norm_neg, norm_pow, Complex.norm_ofNat]
      have hτ₂_le : ‖τ₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hτ₂
      have hsq : ‖τ₂‖ ^ 2 ≤ 1 := by
        have := mul_le_mul hτ₂_le hτ₂_le (norm_nonneg τ₂) zero_le_one
        linarith [show ‖τ₂‖ * ‖τ₂‖ = ‖τ₂‖ ^ 2 by ring]
      linarith
    · have h1m : 0 ≤ 1 - τ₁ ^ 2 := by
        have := mul_nonneg (show 0 ≤ 1 - τ₁ by linarith) (show 0 ≤ 1 + τ₁ by linarith)
        linarith [show (1 - τ₁) * (1 + τ₁) = 1 - τ₁ ^ 2 by ring]
      have hτ₂_le : ‖τ₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hτ₂
      have hτ₃_le : ‖τ₃‖ ≤ 1 := mem_closedBall_zero_iff.mp hτ₃
      have h1τ₂ : 0 ≤ 1 - ‖τ₂‖ ^ 2 := by
        have hnn := norm_nonneg τ₂
        have := mul_nonneg (show 0 ≤ 1 - ‖τ₂‖ by linarith) (show 0 ≤ 1 + ‖τ₂‖ by linarith)
        linarith [show (1 - ‖τ₂‖) * (1 + ‖τ₂‖) = 1 - ‖τ₂‖ ^ 2 by ring]
      have htri : ‖(3 * (τ₁ : ℂ) ^ 4 - 4 * (τ₁ : ℂ) ^ 2 * τ₂ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) -
            12 * τ₂ ^ 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((3 + τ₁ ^ 2 : ℝ) : ℂ) +
            48 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)) / 2304‖ ≤
          (‖3 * (τ₁ : ℂ) ^ 4 - 4 * (τ₁ : ℂ) ^ 2 * τ₂ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) -
              12 * τ₂ ^ 2 * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((3 + τ₁ ^ 2 : ℝ) : ℂ)‖ +
            48 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2)) / 2304 := by
        rw [norm_div, Complex.norm_ofNat]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        refine (norm_add_le _ _).trans ?_
        refine add_le_add le_rfl ?_
        have htail : ‖48 * (τ₁ : ℂ) * τ₃ * ((1 - τ₁ ^ 2 : ℝ) : ℂ) * ((1 - ‖τ₂‖ ^ 2 : ℝ) : ℂ)‖ =
            48 * τ₁ * (1 - τ₁ ^ 2) * (1 - ‖τ₂‖ ^ 2) * ‖τ₃‖ := by
          simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg h0.le, Real.norm_of_nonneg h1m, Real.norm_of_nonneg h1τ₂]
          ring
        rw [htail]
        exact mul_le_of_le_one_right (by positivity) hτ₃_le
      exact htri.trans (case_three_bound h0 h1 hτ₂)

/-- Exact value of `logHankel21` on the second Gregory extremal function `gregoryExtremal 2`. -/
theorem logHankel21_gregoryExtremal_two :
    logHankel21 (gregoryExtremal 2 (by decide)) = -1 / 64 := by
  have hnorm : Complex.IsNormalizedAnalytic (gregoryExtremal 2 (by decide)) :=
    (isGregoryStarlike_gregoryExtremal 2 (by decide)).isNormalizedAnalytic
  rw [logHankel21_eq_taylorCoeffZero hnorm,
    taylorCoeffZero_gregoryExtremal_two_two, taylorCoeffZero_gregoryExtremal_two_three,
    taylorCoeffZero_gregoryExtremal_two_four]
  norm_num

/-- Sharpness attainment on the second Gregory extremal function:
`‖logHankel21 (gregoryExtremal 2 _)‖ = 1 / 64`. -/
theorem norm_logHankel21_gregoryExtremal_two :
    ‖logHankel21 (gregoryExtremal 2 (by decide))‖ = 1 / 64 := by
  rw [logHankel21_gregoryExtremal_two]
  norm_num

/-- Sharpness of the upper bound `1 / 64` for `‖logHankel21 f‖` on `IsGregoryStarlike`. -/
theorem exists_isGregoryStarlike_norm_logHankel21_eq :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧ ‖logHankel21 f‖ = 1 / 64 :=
  ⟨gregoryExtremal 2 (by decide), isGregoryStarlike_gregoryExtremal 2 (by decide),
    norm_logHankel21_gregoryExtremal_two⟩

end SharpBound

end Papers.arxiv_2412_09127
